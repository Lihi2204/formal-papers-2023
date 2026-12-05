module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L-E. Persson, V. Tsagareishvili, G.
   Tutberidze, "Properties of sequence of linear functionals on $BV$ with applications",
   arXiv:2308.04403 (v1), https://arxiv.org/abs/2308.04403v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Summability.BanachOrthogonalDivergence
public import PaperLib.Analysis.Fourier.Summability.MenshovRademacher
public import Papers.arxiv_2308_04403.MainBounds

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Applications to Convergence of General Fourier Series and Trigonometric Systems

Formalization of Section 4 (`Applications concerning convergence of general Fourier series`) of
`main.tex` (`arXiv:2308.04403v1`), covering:

- Converse Cauchy–Schwarz / Landau duality on `ℓ^2` (`summable_sq_of_forall_isInLittleL2_bddAbove`).
- `Theorem 3.3` (`theorem_3_3`, `main.tex:283-288`): square-summability of
  `d_k C_k(f) log k` for every `f ∈ BV([0, 1])` under `B_n(d, a) = O(1)`.
- `Corollary 1` (`corollary_3_4`, `main.tex:317-322`) and `Remark` (`remark_unit_weights`,
  `main.tex:325-329`): almost-everywhere convergence of `∑_{k=1}^∞ d_k C_k(f) φ_k(x)` and
  `∑_{k=1}^∞ C_k(f) φ_k(x)` via the Menshov–Rademacher theorem.
- `Theorem 3.5` (`theorem_3_5`, `main.tex:333-339`): sharpness on `AbsContUnitSpace` (`A`) via
  Banach's almost-everywhere divergence theorem for general orthonormal systems.
- `Theorem 4.1` (`theorem_4_1_bound`, `theorem_4_1`, `main.tex:367-378`) and the trigonometric
  orthonormal system witness (`trigSystem`, `isOrthonormalSystemOnUnit_trigSystem`,
  `trigSystem_antideriv_bound`, `theorem_4_1_trigSystem`, `isBoundedFunctionalSeq_trigSystem`,
  `main.tex:393`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_04403

open MeasureTheory
open scoped Interval

/-! ### Definitional bridges and interval-sum helpers -/

private lemma fourierCoeff_eq (φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (k : ℕ) :
    fourierCoeff φ f k = ∫ x in (0 : ℝ)..1, f x * φ k x := rfl

private lemma kernelQ_eq (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    kernelQ φ d a n x = ∑ k ∈ Finset.Icc 1 n, d k * a k * Real.log k * φ k x := rfl

private lemma functionalU_eq (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    functionalU φ d a n f = ∫ x in (0 : ℝ)..1, f x * kernelQ φ d a n x := rfl

private lemma supPartialKernelIntegral_of_two_le (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) {n : ℕ}
    (hn : 2 ≤ n) :
    supPartialKernelIntegral φ d a n =
      (Finset.Ico 1 n).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
        (fun i : ℕ => |∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d a n x|) := dite_eq_left hn

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (intervalIntegral.integral_add
      (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj))).trans
      (congr_arg _ (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-! ### Converse Cauchy–Schwarz / Landau duality on `ℓ^2` -/

private abbrev LittleL2 := lp (fun _ : ℕ => ℝ) 2

private lemma isInLittleL2_of_lp (x : LittleL2) : IsInLittleL2 (fun k : ℕ => x k) := by
  have hsum := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsum
  exact hsum

private lemma lp_norm_sq_eq_tsum (x : LittleL2) : ‖x‖ ^ 2 = ∑' k : ℕ, x k ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

private noncomputable def truncLp (w : ℕ → ℝ) (N : ℕ) : LittleL2 :=
  ⟨fun k => if k ∈ Finset.Icc 1 N then w k else 0, by
    change Memℓp (fun k => if k ∈ Finset.Icc 1 N then w k else 0) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun k hk => by simp [hk]⟩

private lemma truncLp_apply (w : ℕ → ℝ) (N k : ℕ) :
    truncLp w N k = if k ∈ Finset.Icc 1 N then w k else 0 := rfl

private lemma truncLp_norm_sq (w : ℕ → ℝ) (N : ℕ) :
    ‖truncLp w N‖ ^ 2 = ∑ k ∈ Finset.Icc 1 N, w k ^ 2 := by
  rw [lp_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.Icc 1 N)]
  · exact Finset.sum_congr rfl fun k hk => by simp only [truncLp_apply, hk, ↓reduceIte]
  · intro k hk; simp only [truncLp_apply, hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]

private noncomputable def partialDotCLM (w : ℕ → ℝ) (n : ℕ) : LittleL2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑ k ∈ Finset.Icc 1 n, x k * w k
      map_add' := fun x y => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
    (∑ k ∈ Finset.Icc 1 n, |w k|)
    (fun x => by
      rw [Real.norm_eq_abs]
      calc |∑ k ∈ Finset.Icc 1 n, x k * w k|
          ≤ ∑ k ∈ Finset.Icc 1 n, |x k * w k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖x‖ * |w k| := Finset.sum_le_sum fun k _ => by
            rw [abs_mul, ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x k) (abs_nonneg _)
        _ = (∑ k ∈ Finset.Icc 1 n, |w k|) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm])

private lemma partialDotCLM_apply (w : ℕ → ℝ) (n : ℕ) (x : LittleL2) :
    partialDotCLM w n x = ∑ k ∈ Finset.Icc 1 n, x k * w k :=
  LinearMap.mkContinuous_apply _ _ _ x

/-- Converse Cauchy–Schwarz / Landau duality on `ℓ^2`: if `∑_{k=1}^n a_k w_k` is bounded in
absolute value for every `a ∈ ℓ^2`, then `∑_{k=0}^∞ w_k^2 < ∞`. -/
theorem summable_sq_of_forall_isInLittleL2_bddAbove {w : ℕ → ℝ}
    (hw : ∀ a : ℕ → ℝ, IsInLittleL2 a →
      BddAbove (Set.range (fun n : ℕ => |∑ k ∈ Finset.Icc 1 n, a k * w k|))) :
    Summable (fun k : ℕ => w k ^ 2) := by
  have hpt : ∀ x : LittleL2, ∃ C : ℝ, ∀ n : ℕ, ‖partialDotCLM w n x‖ ≤ C := fun x =>
    let ⟨C, hC⟩ := hw (fun k => x k) (isInLittleL2_of_lp x)
    ⟨C, fun n => by rw [Real.norm_eq_abs, partialDotCLM_apply]; exact hC ⟨n, rfl⟩⟩
  rcases banach_steinhaus hpt with ⟨C₀, hC₀⟩
  let C : ℝ := max 0 C₀
  have hC0 : 0 ≤ C := le_max_left _ _
  have hCn : ∀ n : ℕ, ‖partialDotCLM w n‖ ≤ C := fun n => le_trans (hC₀ n) (le_max_right _ _)
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, w k ^ 2 ≤ C ^ 2 := by
    intro N; let y := truncLp w N
    have hdot : partialDotCLM w N y = ∑ k ∈ Finset.Icc 1 N, w k ^ 2 := by
      rw [partialDotCLM_apply]
      exact Finset.sum_congr rfl fun k hk => by simp only [y, truncLp_apply, hk, ↓reduceIte, sq]
    have hle : ‖y‖ ^ 2 ≤ C * ‖y‖ := by
      calc ‖y‖ ^ 2 = partialDotCLM w N y := by rw [truncLp_norm_sq, hdot]
        _ ≤ |partialDotCLM w N y| := le_abs_self _
        _ = ‖partialDotCLM w N y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖partialDotCLM w N‖ * ‖y‖ := (partialDotCLM w N).le_opNorm y
        _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right (hCn N) (norm_nonneg y)
    have hyn : ‖y‖ ≤ C := by
      rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
      · rw [← hy0]; exact hC0
      · exact le_of_mul_le_mul_right (by linarith [sq ‖y‖]) hypos
    rw [← truncLp_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg y) hyn 2
  have hshift : Summable (fun k : ℕ => w (k + 1) ^ 2) := by
    refine summable_of_sum_range_le (fun _ => sq_nonneg _) (c := C ^ 2) fun M => ?_
    have hbij : ∑ k ∈ Finset.range M, w (k + 1) ^ 2 = ∑ k ∈ Finset.Icc 1 M, w k ^ 2 :=
      Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => by
          rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ => rfl)
    rw [hbij]; exact hpart M
  exact (summable_nat_add_iff 1).mp hshift

/-! ### Theorem 3.3, Corollary 1 (`theorem3.4`), and Unit-Weight Remark (`main.tex:283-329`) -/

private lemma functionalU_eq_sum_fourierCoeff {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    (d a : ℕ → ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    functionalU φ d a n f =
      ∑ k ∈ Finset.Icc 1 n, a k * (d k * fourierCoeff φ f k * Real.log k) := by
  have hint : ∀ k ∈ Finset.Icc 1 n,
      IntervalIntegrable (fun x => (d k * a k * Real.log k) * (f x * φ k x)) volume 0 1 :=
    fun k hk =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (((boundedVariationOn_unit_memLp hf).integrable_mul
          (hφ.memLp (Finset.mem_Icc.mp hk).1)).const_mul _)
  have hfun : (fun x => f x * kernelQ φ d a n x) =
      fun x => ∑ k ∈ Finset.Icc 1 n, (d k * a k * Real.log k) * (f x * φ k x) := by
    ext x; simp only [kernelQ_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [functionalU_eq, hfun, intervalIntegral_finset_sum (Finset.Icc 1 n) _ hint]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, fourierCoeff_eq]; ring

/-- **Theorem 3.3 (`theorem3.3`, `main.tex:283-288`)**: if `{φ_k}` is an orthonormal system on
`[0, 1]`, `d_n = O(√n / log^2(n + 1))`, and `B_n(d, a) = O(1)` for every `a ∈ ℓ^2`, then
`∑_{k=1}^∞ d_k^2 C_k^2(f) log^2 k < +∞` for every `f ∈ BV([0, 1])`. -/
theorem theorem_3_3 {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d : ℕ → ℝ} (hd : HasWeightGrowth d)
    (hB : ∀ a : ℕ → ℝ, IsInLittleL2 a →
      BddAbove (Set.range (fun n => supPartialKernelIntegral φ d a n)))
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    Summable (fun k : ℕ => d k ^ 2 * fourierCoeff φ f k ^ 2 * (Real.log k) ^ 2) := by
  have hsq := summable_sq_of_forall_isInLittleL2_bddAbove
    (w := fun k => d k * fourierCoeff φ f k * Real.log k) fun a ha => by
      simpa only [functionalU_eq_sum_fourierCoeff hφ d a _ hf] using theorem_3_1 hφ hd hB hf a ha
  exact hsq.congr fun k => by ring

/-- **Corollary 1 (`theorem3.4`, `main.tex:317-322`)**: under the hypotheses of Theorem 3.3, the
weighted Fourier series `∑_{k=1}^∞ d_k C_k(f) φ_k(x)` converges almost everywhere on `(0, 1]`
for every `f ∈ BV([0, 1])`. -/
theorem corollary_3_4 {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d : ℕ → ℝ} (hd : HasWeightGrowth d)
    (hB : ∀ a : ℕ → ℝ, IsInLittleL2 a →
      BddAbove (Set.range (fun n => supPartialKernelIntegral φ d a n)))
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ x ∂unitIntervalMeasure, ∃ s : ℝ,
      Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, d k * fourierCoeff φ f k * φ k x)
        Filter.atTop (nhds s) :=
  MeasureTheory.tendsto_sum_ae_of_summable_sq_mul_log_sq unitIntervalMeasure
    hφ.toMeasureTheory.1 hφ.toMeasureTheory.2
    ((theorem_3_3 hφ hd hB hf).congr fun k => by ring)

/-- **Remark (`main.tex:325-329`)**: specializing Corollary 1 to unit weights `d_k = 1`, the
Fourier series `∑_{k=1}^∞ C_k(f) φ_k(x)` converges almost everywhere on `(0, 1]` for every
`f ∈ BV([0, 1])` whenever `B_n(1, a) = O(1)` for all `a ∈ ℓ^2`. -/
theorem remark_unit_weights {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    (hB : ∀ a : ℕ → ℝ, IsInLittleL2 a →
      BddAbove (Set.range (fun n => supPartialKernelIntegral φ (fun _ => 1) a n)))
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ x ∂unitIntervalMeasure, ∃ s : ℝ,
      Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, fourierCoeff φ f k * φ k x)
        Filter.atTop (nhds s) := by
  simpa only [one_mul] using corollary_3_4 hφ hasWeightGrowth_one hB hf

/-! ### Sharpness on `AbsContUnitSpace` (`Theorem 3.5`, `main.tex:333-339`) -/

private lemma ae_eq_zero_of_forall_intervalIntegral_zero {h : ℝ → ℝ}
    (hint : Integrable h unitIntervalMeasure)
    (hzero : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, h t = 0) :
    h =ᵐ[unitIntervalMeasure] 0 := by
  let hp : ℝ → ℝ := fun x => max (h x) 0
  let hm : ℝ → ℝ := fun x => max (-h x) 0
  have hp_int : Integrable hp unitIntervalMeasure := hint.pos_part
  have hm_int : Integrable hm unitIntervalMeasure := hint.neg_part
  let μ₁ : Measure ℝ := unitIntervalMeasure.withDensity (fun x => ENNReal.ofReal (hp x))
  let μ₂ : Measure ℝ := unitIntervalMeasure.withDensity (fun x => ENNReal.ofReal (hm x))
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hp_int.2
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal hm_int.2
  have hmeas_eq : μ₁ = μ₂ := by
    refine Measure.ext_of_Ioc μ₁ μ₂ fun a b _ => ?_
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
        (ae_of_all _ fun _ => le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hm_int.integrableOn
        (ae_of_all _ fun _ => le_max_right _ _)]
    congr 1
    have hsub_eq : ∫ t in Set.Ioc a b, (hp t - hm t) ∂unitIntervalMeasure = 0 := by
      have hdecomp : (fun t => hp t - hm t) = h := by
        ext t; dsimp [hp, hm]; rcases le_total 0 (h t) with ht | ht <;> simp [ht]
      rw [hdecomp]
      change ∫ t in Set.Ioc a b, h t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) = 0
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc]
      change ∫ t in Set.Ioc (max a 0) (min b 1), h t = 0
      by_cases hle : max a 0 ≤ min b 1
      · have ha0 : 0 ≤ max a 0 := le_max_right a 0
        have hb1 : min b 1 ≤ 1 := min_le_right b 1
        have ha1 : max a 0 ≤ 1 := hle.trans hb1
        have hb0 : 0 ≤ min b 1 := ha0.trans hle
        have hint_all : IntervalIntegrable h volume 0 1 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le ha0, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc le_rfl ha1))
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc ha0 hb1))
        rw [← intervalIntegral.integral_of_le hle]
        linarith [hzero (max a 0) ⟨ha0, ha1⟩, hzero (min b 1) ⟨hb0, hb1⟩]
      · push Not at hle; rw [Set.Ioc_eq_empty_of_le hle.le]; simp
    rwa [integral_sub hp_int.integrableOn hm_int.integrableOn, sub_eq_zero] at hsub_eq
  have hae_dens :
      (fun x => ENNReal.ofReal (hp x)) =ᵐ[unitIntervalMeasure] (fun x => ENNReal.ofReal (hm x)) :=
    (withDensity_eq_iff_of_sigmaFinite hp_int.aemeasurable.ennreal_ofReal
      hm_int.aemeasurable.ennreal_ofReal).mp hmeas_eq
  filter_upwards [hae_dens] with x hx
  have hpm : hp x = hm x :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hx
  dsimp [hp, hm] at hpm; simp only [Pi.zero_apply]
  rcases le_total 0 (h x) with ht | ht
  · have h1 : max (h x) 0 = h x := max_eq_left ht
    have h2 : max (-h x) 0 = 0 := max_eq_right (neg_nonpos.mpr ht)
    linarith
  · have h1 : max (h x) 0 = 0 := max_eq_right ht
    have h2 : max (-h x) 0 = -h x := max_eq_left (neg_nonneg.mpr ht)
    linarith

private lemma integral_sq_toFun_ne_zero_of_ne_zero {g : AbsContUnitSpace} (hg : g ≠ 0) :
    (∫ x in (0 : ℝ)..1, AbsContUnitSpace.toFun g x ^ 2) ≠ 0 := by
  intro hsq0
  have hzero_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, AbsContUnitSpace.toFun g x = 0 := by
    intro x hx; by_contra hne
    have hpos := intervalIntegral.integral_pos zero_lt_one
      ((AbsContUnitSpace.continuousOn_toFun g).pow 2) (fun _ _ => sq_nonneg _)
      ⟨x, hx, sq_pos_of_ne_zero hne⟩
    dsimp only [Pi.pow_apply] at hpos
    linarith
  have hfst : g.1.ofLp.1 = 0 := by
    ext y; simpa [AbsContUnitSpace.toFun_of_mem_Icc g y.2] using hzero_Icc y y.2
  have hsnd : g.1.ofLp.2 = 0 := by
    apply Lp.ext
    refine (ae_eq_zero_of_forall_intervalIntegral_zero
      ((Lp.memLp g.1.ofLp.2).integrable le_rfl) fun x hx => ?_).trans
      (Lp.coeFn_zero ℝ 1 unitIntervalMeasure).symm
    have h2 := (mem_absContUnitSubmodule_iff g.1).mp g.2 ⟨x, hx⟩
    rw [hfst] at h2; simpa using h2.symm
  apply hg; apply Subtype.ext; apply WithLp.ofLp_injective
  ext1; · exact hfst
  · exact hsnd

private lemma not_bddAbove_Icc_of_not_summable_nonneg {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hnot : ¬ Summable u) :
    ¬ BddAbove (Set.range (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, u k)) := by
  intro ⟨B₀, hB₀⟩; apply hnot
  have hshift : Summable (fun k : ℕ => u (k + 1)) := by
    refine summable_of_sum_range_le (fun k => hu (k + 1)) (c := max 0 B₀) fun M => ?_
    have hbij : ∑ k ∈ Finset.range M, u (k + 1) = ∑ k ∈ Finset.Icc 1 M, u k :=
      Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => by
          rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ => rfl)
    rw [hbij]; exact le_trans (hB₀ ⟨M, rfl⟩) (le_max_right _ _)
  exact (summable_nat_add_iff 1).mp hshift

/-- **Theorem 3.5 (`theorem3.5`, `main.tex:333-339`)**: for every non-zero function `g ∈ A`
(`AbsContUnitSpace`), there exist an orthonormal system `{φ_k}` on `[0, 1]` and a sequence
`a ∈ ℓ^2` such that for `d_k = 1`, both `∑_{k=1}^N C_k^2(g) log^2 k` and `|U_n(g)|` are
unbounded above (`limsup = +∞`). -/
theorem theorem_3_5 {g : AbsContUnitSpace} (hg : g ≠ 0) :
    ∃ (φ : ℕ → ℝ → ℝ) (a : ℕ → ℝ),
      IsOrthonormalSystemOnUnit φ ∧
      IsInLittleL2 a ∧
      (¬ BddAbove (Set.range (fun N : ℕ =>
        ∑ k ∈ Finset.Icc 1 N,
          fourierCoeff φ (AbsContUnitSpace.toFun g) k ^ 2 * (Real.log k) ^ 2))) ∧
      (¬ BddAbove (Set.range (fun n : ℕ =>
        |functionalU φ (fun _ => 1) a n (AbsContUnitSpace.toFun g)|))) := by
  have hg_bv := AbsContUnitSpace.boundedVariationOn_toFun g
  obtain ⟨φ, hφ_mem, hφ_orth, hdiv⟩ :=
    MeasureTheory.exists_orthonormal_limsup_fourierPartialSum_eq_top
      (boundedVariationOn_unit_memLp hg_bv) (integral_sq_toFun_ne_zero_of_ne_zero hg)
  have hφ : IsOrthonormalSystemOnUnit φ := ⟨hφ_mem, hφ_orth⟩
  have hnot_tendsto : ¬ ∀ᵐ x ∂unitIntervalMeasure, ∃ s : ℝ,
      Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, fourierCoeff φ (AbsContUnitSpace.toFun g) k * φ k x)
        Filter.atTop (nhds s) := by
    intro hconv
    have hae_false : ∀ᵐ x ∂unitIntervalMeasure, False := by
      filter_upwards [hdiv, hconv] with x hx_unbdd ⟨s, hs⟩
      apply hx_unbdd; simpa only [fourierCoeff_eq, Real.norm_eq_abs] using hs.norm.bddAbove_range
    exact Filter.Eventually.exists hae_false |>.choose_spec
  have hnot_sum : ¬ Summable
      (fun k : ℕ => fourierCoeff φ (AbsContUnitSpace.toFun g) k ^ 2 * (Real.log k) ^ 2) :=
    MeasureTheory.not_summable_sq_mul_log_sq_of_not_tendsto_ae
      unitIntervalMeasure hφ.toMeasureTheory.1 hφ.toMeasureTheory.2 hnot_tendsto
  have hex_a : ∃ a : ℕ → ℝ, IsInLittleL2 a ∧
      ¬ BddAbove (Set.range (fun n : ℕ =>
        |functionalU φ (fun _ => 1) a n (AbsContUnitSpace.toFun g)|)) := by
    by_contra hall; push Not at hall; apply hnot_sum
    have hsum_w := summable_sq_of_forall_isInLittleL2_bddAbove
      (w := fun k => 1 * fourierCoeff φ (AbsContUnitSpace.toFun g) k * Real.log k) fun a ha => by
        simpa only [functionalU_eq_sum_fourierCoeff hφ (fun _ => 1) a _ hg_bv] using hall a ha
    exact hsum_w.congr fun k => by ring
  rcases hex_a with ⟨a, ha, hnot_bdd_U⟩
  exact ⟨φ, a, hφ, ha, not_bddAbove_Icc_of_not_summable_nonneg (fun _ => by positivity) hnot_sum,
    hnot_bdd_U⟩

/-! ### Efficiency Criterion (`Theorem 4.1`, `main.tex:367-378`) -/

private lemma summable_one_div_mul_log_sq :
    Summable (fun k : ℕ => if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp2 : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) := by
    simpa only [one_div] using (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  let C : ℝ := (1 / (Real.log 2) ^ 2) * ∑' m : ℕ, 1 / (m : ℝ) ^ 2
  let blk : ℕ → Finset ℕ := fun m => Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1))
  refine summable_of_sum_range_le (fun k => by split_ifs <;> positivity) (c := C) fun N => ?_
  have hsub : (Finset.range N).filter (fun k => 2 ≤ k) ⊆ (Finset.Icc 1 (N + 1)).biUnion blk := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [blk, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
    have : Nat.log 2 k < k := Nat.log_lt_self 2 (by omega)
    exact ⟨Nat.log 2 k, ⟨Nat.le_log_of_pow_le one_lt_two (by simpa using hk.2), by omega⟩,
      Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two k⟩
  have hdisj : (Finset.Icc 1 (N + 1) : Set ℕ).PairwiseDisjoint blk := by
    intro m₁ _ m₂ _ hm12; change Disjoint (blk m₁) (blk m₂); rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [blk, Finset.mem_Ico] at hk1 hk2
    rcases lt_or_gt_of_ne hm12 with hlt | hgt
    · have := Nat.pow_le_pow_right zero_lt_two (Nat.succ_le_of_lt hlt); omega
    · have := Nat.pow_le_pow_right zero_lt_two (Nat.succ_le_of_lt hgt); omega
  have hblock : ∀ m ∈ Finset.Icc 1 (N + 1),
      ∑ k ∈ blk m, (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0) ≤
        (1 / (Real.log 2) ^ 2) * (1 / (m : ℝ) ^ 2) := by
    intro m hm; rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2m_le : 2 ≤ (2 : ℕ) ^ m := by simpa using Nat.pow_le_pow_right zero_lt_two hm.1
    have hterm : ∀ k ∈ blk m,
        (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0) ≤
          1 / ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) ^ 2) := by
      intro k hk; simp only [blk, Finset.mem_Ico] at hk
      have hk2 : 2 ≤ k := le_trans h2m_le hk.1; simp only [hk2, ↓reduceIte]
      have h2m_le_k : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hlog_le : (m : ℝ) * Real.log 2 ≤ Real.log ((k : ℝ) + 1) := by
        rw [← Real.log_pow]; exact Real.log_le_log h2m_pos (by linarith)
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul h2m_le_k (pow_le_pow_left₀ (by positivity) hlog_le 2)
        (by positivity) (by positivity)
    calc ∑ k ∈ blk m, (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0)
        ≤ ∑ _k ∈ blk m, (1 / ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (((2 : ℕ) ^ (m + 1) - (2 : ℕ) ^ m : ℕ) : ℝ) *
            (1 / ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = (2 : ℝ) ^ m * (1 / ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) ^ 2)) := by
          have hdiff : (2 : ℕ) ^ (m + 1) - (2 : ℕ) ^ m = (2 : ℕ) ^ m := by rw [pow_succ]; omega
          rw [hdiff]; push_cast; ring
      _ = (1 / (Real.log 2) ^ 2) * (1 / (m : ℝ) ^ 2) := by
          field_simp [h2m_pos.ne', hm_pos.ne', hlog2.ne']
  calc ∑ k ∈ Finset.range N,
        (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0)
      = ∑ k ∈ (Finset.range N).filter (fun k => 2 ≤ k),
          (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0) :=
          (Finset.sum_filter _ _).symm.trans
            (Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2])
    _ ≤ ∑ k ∈ (Finset.Icc 1 (N + 1)).biUnion blk,
          (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
    _ = ∑ m ∈ Finset.Icc 1 (N + 1), ∑ k ∈ blk m,
          (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0) :=
          Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ Finset.Icc 1 (N + 1), (1 / (Real.log 2) ^ 2) * (1 / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum hblock
    _ = (1 / (Real.log 2) ^ 2) * ∑ m ∈ Finset.Icc 1 (N + 1), 1 / (m : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
    _ ≤ C := by
          dsimp only [C]; gcongr
          exact hp2.sum_le_tsum (Finset.Icc 1 (N + 1)) (fun _ _ => by positivity)

/-- Explicit uniform upper bound for `B_n(d, a)` (`eq. (**)`) under `∫_0^x φ_n(u) du = O(1/n)`,
`HasWeightGrowth d`, and `a ∈ ℓ^2`. -/
theorem theorem_4_1_bound {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    (hant : ∃ M > 0, ∀ n ≥ 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, |∫ u in (0 : ℝ)..x, φ n u| ≤ M / (n : ℝ))
    {d : ℕ → ℝ} (hd : HasWeightGrowth d) {a : ℕ → ℝ} (ha : IsInLittleL2 a) :
    ∃ C > 0, ∀ n ≥ 1, supPartialKernelIntegral φ d a n ≤ C := by
  rcases hant with ⟨M, hM_pos, hM⟩; rcases hd with ⟨Cd, hCd_pos, hCd⟩
  let S_a : ℝ := ∑' k : ℕ, a k ^ 2
  let S_w : ℝ := ∑' k : ℕ,
    (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0)
  let K : ℝ := max 1 (Cd * M * Real.sqrt (S_a * S_w))
  refine ⟨K, by positivity, fun n hn => ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h0 : supPartialKernelIntegral φ d a 1 = 0 := by
      change (if h : 2 ≤ (1 : ℕ) then _ else 0) = 0; simp
    rw [h0]; positivity
  rw [supPartialKernelIntegral_of_two_le φ d a hn2]
  refine (Finset.sup'_le_iff _ _).mpr fun i hi => ?_; rw [Finset.mem_Ico] at hi
  let x : ℝ := (i : ℝ) / n
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg i) (by positivity),
      (div_le_one (by positivity : (0 : ℝ) < n)).mpr (Nat.cast_le.mpr hi.2.le)⟩
  have hint_φ : ∀ k ∈ Finset.Icc 1 n,
      IntervalIntegrable (fun u => (d k * a k * Real.log k) * φ k u) volume 0 x := fun k hk =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx_mem.1).mpr
      ((IntegrableOn.mono_set (((hφ.memLp (Finset.mem_Icc.mp hk).1).mono_exponent
        one_le_two).integrable le_rfl) (Set.Ioc_subset_Ioc_right hx_mem.2)).const_mul _)
  have hint_eq : ∫ u in (0 : ℝ)..x, kernelQ φ d a n u =
      ∑ k ∈ Finset.Icc 2 n, (d k * a k * Real.log k) * ∫ u in (0 : ℝ)..x, φ k u := by
    simp_rw [kernelQ_eq]; rw [intervalIntegral_finset_sum (Finset.Icc 1 n) _ hint_φ]
    have h1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _, h1,
      Finset.sum_insert (by simp)]
    simp
  let b : ℕ → ℝ := fun k => (Real.sqrt k / (k : ℝ)) * (1 / Real.log ((k : ℝ) + 1))
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      |(d k * a k * Real.log k) * ∫ u in (0 : ℝ)..x, φ k u| ≤ (Cd * M) * (|a k| * b k) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have hlog_le : Real.log k ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
    have hlog_div : Real.log k / (Real.log ((k : ℝ) + 1)) ^ 2 ≤ 1 / Real.log ((k : ℝ) + 1) := by
      calc Real.log k / (Real.log ((k : ℝ) + 1)) ^ 2
          ≤ Real.log ((k : ℝ) + 1) / (Real.log ((k : ℝ) + 1)) ^ 2 := by gcongr
        _ = 1 / Real.log ((k : ℝ) + 1) := by rw [sq, div_mul_cancel_left₀ hlogk1_pos.ne', one_div]
    calc |(d k * a k * Real.log k) * ∫ u in (0 : ℝ)..x, φ k u|
        = |d k| * |a k| * Real.log k * |∫ u in (0 : ℝ)..x, φ k u| := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))]
      _ ≤ (Cd * (Real.sqrt k / (Real.log ((k : ℝ) + 1)) ^ 2)) * |a k| *
            Real.log k * (M / (k : ℝ)) := by
          gcongr; · exact hCd k (by omega)
          · exact hM k (by omega) x hx_mem
      _ = (Cd * M) * (|a k| * ((Real.sqrt k / (k : ℝ)) *
            (Real.log k / (Real.log ((k : ℝ) + 1)) ^ 2))) := by ring
      _ ≤ (Cd * M) * (|a k| * b k) := by dsimp only [b]; gcongr
  have hcs_sq : (∑ k ∈ Finset.Icc 2 n, |a k| * b k) ^ 2 ≤ S_a * S_w := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 n) (fun k => |a k|) b
    have h2 : ∑ k ∈ Finset.Icc 2 n, |a k| ^ 2 ≤ S_a := by
      simp_rw [sq_abs]; exact ha.sum_le_tsum (Finset.Icc 2 n) (fun _ _ => sq_nonneg _)
    have h3 : ∑ k ∈ Finset.Icc 2 n, b k ^ 2 ≤ S_w := by
      have heq : ∑ k ∈ Finset.Icc 2 n, b k ^ 2 = ∑ k ∈ Finset.Icc 2 n,
          (if 2 ≤ k then 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        simp only [b, hk2, ↓reduceIte]
        rw [mul_pow, div_pow, Real.sq_sqrt hk_pos.le, one_div, inv_pow, sq (k : ℝ)]
        field_simp [hk_pos.ne']
      rw [heq]; exact summable_one_div_mul_log_sq.sum_le_tsum (Finset.Icc 2 n)
        (fun _ _ => by split_ifs <;> positivity)
    exact h1.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _))
  have hnonneg_sum : 0 ≤ ∑ k ∈ Finset.Icc 2 n, |a k| * b k := by
    refine Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg k))
        (one_div_nonneg.mpr
          (Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))))
  calc |∫ u in (0 : ℝ)..x, kernelQ φ d a n u|
      = |∑ k ∈ Finset.Icc 2 n, (d k * a k * Real.log k) * ∫ u in (0 : ℝ)..x, φ k u| := by
        rw [hint_eq]
    _ ≤ ∑ k ∈ Finset.Icc 2 n, |(d k * a k * Real.log k) * ∫ u in (0 : ℝ)..x, φ k u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 2 n, (Cd * M) * (|a k| * b k) := Finset.sum_le_sum hterm
    _ = (Cd * M) * ∑ k ∈ Finset.Icc 2 n, |a k| * b k := by rw [← Finset.mul_sum]
    _ = (Cd * M) * Real.sqrt ((∑ k ∈ Finset.Icc 2 n, |a k| * b k) ^ 2) := by
        rw [Real.sqrt_sq hnonneg_sum]
    _ ≤ (Cd * M) * Real.sqrt (S_a * S_w) := by gcongr
    _ ≤ K := le_max_right _ _

/-- **Theorem 4.1 (`theorem4.1`, `main.tex:367-378`)**: if `{φ_n}` is an orthonormal system on
`[0, 1]` satisfying `∫_0^x φ_n(u) du = O(1/n)` uniformly in `x ∈ [0, 1]` and
`d_n = O(√n / log^2(n + 1))`, then `B_n(d, a) = O(1)` for every `a ∈ ℓ^2`. -/
theorem theorem_4_1 {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    (hant : ∃ M > 0, ∀ n ≥ 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, |∫ u in (0 : ℝ)..x, φ n u| ≤ M / (n : ℝ))
    {d : ℕ → ℝ} (hd : HasWeightGrowth d) {a : ℕ → ℝ} (ha : IsInLittleL2 a) :
    BddAbove (Set.range (fun n => supPartialKernelIntegral φ d a n)) := by
  rcases theorem_4_1_bound hφ hant hd ha with ⟨C, hC_pos, hC⟩
  refine ⟨C, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : supPartialKernelIntegral φ d a 0 = 0 := by
      change (if h : 2 ≤ (0 : ℕ) then _ else 0) = 0; simp
    rw [h0]; exact hC_pos.le
  · exact hC n hn

/-! ### Classical Trigonometric Orthonormal System Witness (`main.tex:393`) -/

/-- The `1`-indexed classical real trigonometric orthonormal system on `[0, 1]`:
`φ_1(x) = 1`, `φ_{2m}(x) = √2 cos(2π m x)`, and `φ_{2m+1}(x) = √2 sin(2π m x)` for `m ≥ 1`. -/
noncomputable def trigSystem (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if Even n then Real.sqrt 2 * Real.cos (2 * Real.pi * ((n / 2 : ℕ) : ℝ) * x)
  else Real.sqrt 2 * Real.sin (2 * Real.pi * ((n / 2 : ℕ) : ℝ) * x)

/-- At index `0`, `trigSystem 0` is identically `0`. -/
@[simp]
theorem trigSystem_zero (x : ℝ) : trigSystem 0 x = 0 := by simp [trigSystem]

/-- At index `1`, `trigSystem 1` is identically `1`. -/
@[simp]
theorem trigSystem_one (x : ℝ) : trigSystem 1 x = 1 := by simp [trigSystem]

private lemma trigSystem_of_two_le_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) (x : ℝ) :
    trigSystem n x = Real.sqrt 2 * Real.cos (2 * Real.pi * ((n / 2 : ℕ) : ℝ) * x) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [trigSystem, h0, h1, he]

private lemma trigSystem_of_two_le_odd {n : ℕ} (hn : 2 ≤ n) (ho : ¬ Even n) (x : ℝ) :
    trigSystem n x = Real.sqrt 2 * Real.sin (2 * Real.pi * ((n / 2 : ℕ) : ℝ) * x) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [trigSystem, h0, h1, ho]

private lemma integral_cos_mul_zero_to {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, Real.cos (ω * u) = Real.sin (ω * x) / ω := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ => Real.sin (ω * t) / ω) (Real.cos (ω * u)) u := fun u _ =>
    ((((Real.hasDerivAt_sin (ω * u)).comp u
      (by simpa using (hasDerivAt_id u).const_mul ω)).div_const ω)).congr_deriv
        (mul_div_cancel_right₀ _ hω)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x)

private lemma integral_sin_mul_zero_to {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, Real.sin (ω * u) = (1 - Real.cos (ω * x)) / ω := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ => -(Real.cos (ω * t) / ω)) (Real.sin (ω * u)) u := fun u _ =>
    ((((Real.hasDerivAt_cos (ω * u)).comp u
      (by simpa using (hasDerivAt_id u).const_mul ω)).div_const ω).neg).congr_deriv
        (by field_simp [hω])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x)]
  simp only [mul_zero, Real.cos_zero]; ring

private lemma integral_cos_two_pi_nat (m : ℕ) (hm : 1 ≤ m) :
    ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * u) = 0 := by
  have hω : 2 * Real.pi * (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  have hsin : Real.sin (2 * Real.pi * (m : ℝ) * 1) = 0 := by
    rw [show 2 * Real.pi * (m : ℝ) * 1 = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  rw [integral_cos_mul_zero_to hω 1, hsin, zero_div]

private lemma integral_sin_two_pi_nat (m : ℕ) (hm : 1 ≤ m) :
    ∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * (m : ℝ) * u) = 0 := by
  have hω : 2 * Real.pi * (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  have hcos : Real.cos (2 * Real.pi * (m : ℝ) * 1) = 1 := by
    rw [show 2 * Real.pi * (m : ℝ) * 1 = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_nat_mul_pi]
    simp
  rw [integral_sin_mul_zero_to hω 1, hcos, sub_self, zero_div]

private lemma intervalIntegrable_cos_two_pi (m : ℕ) :
    IntervalIntegrable (fun x => Real.cos (2 * Real.pi * (m : ℝ) * x)) volume 0 1 :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1

private lemma intervalIntegrable_sin_two_pi (m : ℕ) :
    IntervalIntegrable (fun x => Real.sin (2 * Real.pi * (m : ℝ) * x)) volume 0 1 :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1

private lemma integral_cos_mul_cos_two_pi {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ∫ x in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * x)) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₂ : ℝ) * x)) =
      if m₁ = m₂ then 1 else 0 := by
  wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
  · simp_rw [mul_comm (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * _))]
    rw [this hm₂ hm₁ (le_of_not_ge hle)]; by_cases h : m₁ = m₂ <;> simp [h, eq_comm]
  have hprod : ∀ x, (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * x)) *
      (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₂ : ℝ) * x)) =
      Real.cos (2 * Real.pi * ((m₁ + m₂ : ℕ) : ℝ) * x) +
        Real.cos (2 * Real.pi * ((m₂ - m₁ : ℕ) : ℝ) * x) := by
    intro x; have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsub : ((m₂ - m₁ : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := Nat.cast_sub hle
    have h1 : Real.cos (2 * Real.pi * ((m₁ + m₂ : ℕ) : ℝ) * x) =
        Real.cos (2 * Real.pi * (m₁ : ℝ) * x + 2 * Real.pi * (m₂ : ℝ) * x) := by
      push_cast; congr 1; ring
    have h2 : Real.cos (2 * Real.pi * ((m₂ - m₁ : ℕ) : ℝ) * x) =
        Real.cos (2 * Real.pi * (m₁ : ℝ) * x - 2 * Real.pi * (m₂ : ℝ) * x) := by
      rw [hsub, ← Real.cos_neg]; congr 1; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    calc (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * x)) *
          (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₂ : ℝ) * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.cos (2 * Real.pi * (m₁ : ℝ) * x) * Real.cos (2 * Real.pi * (m₂ : ℝ) * x)) := by
          ring
      _ = _ := by rw [hsq2]; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_add (intervalIntegrable_cos_two_pi _)
    (intervalIntegrable_cos_two_pi _), integral_cos_two_pi_nat (m₁ + m₂) (by omega), zero_add]
  by_cases h12 : m₁ = m₂
  · subst h12; simp
  · simp only [h12, ↓reduceIte]; exact integral_cos_two_pi_nat (m₂ - m₁) (by omega)

private lemma integral_sin_mul_sin_two_pi {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ∫ x in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₁ : ℝ) * x)) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₂ : ℝ) * x)) =
      if m₁ = m₂ then 1 else 0 := by
  wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
  · simp_rw [mul_comm (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₁ : ℝ) * _))]
    rw [this hm₂ hm₁ (le_of_not_ge hle)]; by_cases h : m₁ = m₂ <;> simp [h, eq_comm]
  have hprod : ∀ x, (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₁ : ℝ) * x)) *
      (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₂ : ℝ) * x)) =
      Real.cos (2 * Real.pi * ((m₂ - m₁ : ℕ) : ℝ) * x) -
        Real.cos (2 * Real.pi * ((m₁ + m₂ : ℕ) : ℝ) * x) := by
    intro x; have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsub : ((m₂ - m₁ : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := Nat.cast_sub hle
    have h1 : Real.cos (2 * Real.pi * ((m₁ + m₂ : ℕ) : ℝ) * x) =
        Real.cos (2 * Real.pi * (m₁ : ℝ) * x + 2 * Real.pi * (m₂ : ℝ) * x) := by
      push_cast; congr 1; ring
    have h2 : Real.cos (2 * Real.pi * ((m₂ - m₁ : ℕ) : ℝ) * x) =
        Real.cos (2 * Real.pi * (m₁ : ℝ) * x - 2 * Real.pi * (m₂ : ℝ) * x) := by
      rw [hsub, ← Real.cos_neg]; congr 1; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    calc (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₁ : ℝ) * x)) *
          (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₂ : ℝ) * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin (2 * Real.pi * (m₁ : ℝ) * x) * Real.sin (2 * Real.pi * (m₂ : ℝ) * x)) := by
          ring
      _ = _ := by rw [hsq2]; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub (intervalIntegrable_cos_two_pi _)
    (intervalIntegrable_cos_two_pi _), integral_cos_two_pi_nat (m₁ + m₂) (by omega), sub_zero]
  by_cases h12 : m₁ = m₂
  · subst h12; simp
  · simp only [h12, ↓reduceIte]; exact integral_cos_two_pi_nat (m₂ - m₁) (by omega)

private lemma integral_cos_mul_sin_two_pi {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ∫ x in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * x)) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₂ : ℝ) * x)) = 0 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  rcases le_total m₁ m₂ with hle | hge
  · have hprod : ∀ x, (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * x)) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₂ : ℝ) * x)) =
        Real.sin (2 * Real.pi * ((m₁ + m₂ : ℕ) : ℝ) * x) +
          Real.sin (2 * Real.pi * ((m₂ - m₁ : ℕ) : ℝ) * x) := by
      intro x; have hsub : ((m₂ - m₁ : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := Nat.cast_sub hle
      have h1 : Real.sin (2 * Real.pi * ((m₁ + m₂ : ℕ) : ℝ) * x) =
          Real.sin (2 * Real.pi * (m₁ : ℝ) * x + 2 * Real.pi * (m₂ : ℝ) * x) := by
        push_cast; congr 1; ring
      have h2 : Real.sin (2 * Real.pi * ((m₂ - m₁ : ℕ) : ℝ) * x) =
          Real.sin (2 * Real.pi * (m₂ : ℝ) * x - 2 * Real.pi * (m₁ : ℝ) * x) := by
        rw [hsub]; congr 1; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      calc (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * x)) *
            (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₂ : ℝ) * x))
          = (Real.sqrt 2 * Real.sqrt 2) *
              (Real.cos (2 * Real.pi * (m₁ : ℝ) * x) *
                Real.sin (2 * Real.pi * (m₂ : ℝ) * x)) := by ring
        _ = _ := by rw [hsq2]; ring
    simp_rw [hprod]
    rw [intervalIntegral.integral_add (intervalIntegrable_sin_two_pi _)
      (intervalIntegrable_sin_two_pi _), integral_sin_two_pi_nat (m₁ + m₂) (by omega), zero_add]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · exact integral_sin_two_pi_nat (m₂ - m₁) (by omega)
  · have hprod : ∀ x, (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * x)) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₂ : ℝ) * x)) =
        Real.sin (2 * Real.pi * ((m₁ + m₂ : ℕ) : ℝ) * x) -
          Real.sin (2 * Real.pi * ((m₁ - m₂ : ℕ) : ℝ) * x) := by
      intro x; have hsub : ((m₁ - m₂ : ℕ) : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := Nat.cast_sub hge
      have h1 : Real.sin (2 * Real.pi * ((m₁ + m₂ : ℕ) : ℝ) * x) =
          Real.sin (2 * Real.pi * (m₁ : ℝ) * x + 2 * Real.pi * (m₂ : ℝ) * x) := by
        push_cast; congr 1; ring
      have h2 : Real.sin (2 * Real.pi * ((m₁ - m₂ : ℕ) : ℝ) * x) =
          Real.sin (2 * Real.pi * (m₁ : ℝ) * x - 2 * Real.pi * (m₂ : ℝ) * x) := by
        rw [hsub]; congr 1; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      calc (Real.sqrt 2 * Real.cos (2 * Real.pi * (m₁ : ℝ) * x)) *
            (Real.sqrt 2 * Real.sin (2 * Real.pi * (m₂ : ℝ) * x))
          = (Real.sqrt 2 * Real.sqrt 2) *
              (Real.cos (2 * Real.pi * (m₁ : ℝ) * x) *
                Real.sin (2 * Real.pi * (m₂ : ℝ) * x)) := by ring
        _ = _ := by rw [hsq2]; ring
    simp_rw [hprod]
    rw [intervalIntegral.integral_sub (intervalIntegrable_sin_two_pi _)
      (intervalIntegrable_sin_two_pi _), integral_sin_two_pi_nat (m₁ + m₂) (by omega), zero_sub]
    rcases eq_or_lt_of_le hge with rfl | hlt
    · simp
    · rw [integral_sin_two_pi_nat (m₁ - m₂) (by omega), neg_zero]

private lemma integral_trigSystem_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in (0 : ℝ)..1, trigSystem k x = 0 := by
  by_cases he : Even k
  · simp_rw [trigSystem_of_two_le_even hk he]
    rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_nat (k / 2) (by omega), mul_zero]
  · simp_rw [trigSystem_of_two_le_odd hk he]
    rw [intervalIntegral.integral_const_mul, integral_sin_two_pi_nat (k / 2) (by omega), mul_zero]

/-- The classical real trigonometric system `trigSystem` is an orthonormal system on `[0, 1]`. -/
theorem isOrthonormalSystemOnUnit_trigSystem : IsOrthonormalSystemOnUnit trigSystem := by
  refine ⟨fun k _ => ?_, fun j hj k hk => ?_⟩
  · have hcont : Continuous (trigSystem k) := by
      unfold trigSystem; split_ifs
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      · exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
      ((hcont.pow 2).integrableOn_Ioc)
  · rcases eq_or_lt_of_le hj with rfl | hj2
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · simp
      · have hne : (1 : ℕ) ≠ k := by omega
        simp only [trigSystem_one, one_mul, hne, ↓reduceIte]
        exact integral_trigSystem_of_two_le hk2
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · have hne : j ≠ 1 := by omega
        simp only [trigSystem_one, mul_one, hne, ↓reduceIte]
        exact integral_trigSystem_of_two_le hj2
      · by_cases hej : Even j <;> by_cases hek : Even k
        · simp_rw [trigSystem_of_two_le_even hj2 hej, trigSystem_of_two_le_even hk2 hek]
          rw [integral_cos_mul_cos_two_pi (by omega) (by omega)]
          have hiff : j / 2 = k / 2 ↔ j = k := by
            rcases hej with ⟨a, rfl⟩; rcases hek with ⟨b, rfl⟩; omega
          simp [hiff]
        · simp_rw [trigSystem_of_two_le_even hj2 hej, trigSystem_of_two_le_odd hk2 hek]
          rw [integral_cos_mul_sin_two_pi (by omega) (by omega)]
          have hne : j ≠ k := fun h => hek (h ▸ hej)
          simp [hne]
        · have hne : j ≠ k := fun h => hej (h ▸ hek)
          simp_rw [mul_comm (trigSystem j _), trigSystem_of_two_le_even hk2 hek,
            trigSystem_of_two_le_odd hj2 hej]
          rw [integral_cos_mul_sin_two_pi (by omega) (by omega)]; simp [hne]
        · simp_rw [trigSystem_of_two_le_odd hj2 hej, trigSystem_of_two_le_odd hk2 hek]
          rw [integral_sin_mul_sin_two_pi (by omega) (by omega)]
          have hiff : j / 2 = k / 2 ↔ j = k := by
            have hoj : j % 2 = 1 := Nat.not_even_iff.mp hej
            have hok : k % 2 = 1 := Nat.not_even_iff.mp hek
            omega
          simp [hiff]

/-- Uniform antiderivative decay `|∫_0^x trigSystem n u du| ≤ (3√2) / n` for `n ≥ 1` and
`x ∈ [0, 1]`. -/
theorem trigSystem_antideriv_bound :
    ∃ M > 0, ∀ n ≥ 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∫ u in (0 : ℝ)..x, trigSystem n u| ≤ M / (n : ℝ) := by
  refine ⟨3 * Real.sqrt 2, by positivity, fun n hn x hx => ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [trigSystem_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      Nat.cast_one, div_one]
    rw [abs_of_nonneg hx.1]
    have hsqrt1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith [hx.2]
  · let m : ℕ := n / 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hω_pos : 0 < 2 * Real.pi * (m : ℝ) := by positivity
    have hnm : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show n ≤ 3 * m by dsimp [m]; omega)
    have h2pi : 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    by_cases he : Even n
    · simp_rw [trigSystem_of_two_le_even hn2 he]
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_zero_to hω_pos.ne' x, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_pos hω_pos]
      calc Real.sqrt 2 * (|Real.sin (2 * Real.pi * (m : ℝ) * x)| / (2 * Real.pi * (m : ℝ)))
          ≤ Real.sqrt 2 * (1 / (2 * Real.pi * (m : ℝ))) := by
            gcongr; exact Real.abs_sin_le_one _
        _ ≤ Real.sqrt 2 * (1 / (1 * (m : ℝ))) := by gcongr; linarith
        _ = Real.sqrt 2 / (m : ℝ) := by ring
        _ ≤ (3 * Real.sqrt 2) / (n : ℝ) := by
            rw [div_le_div_iff₀ hm_pos hn_pos]; nlinarith [Real.sqrt_nonneg 2]
    · simp_rw [trigSystem_of_two_le_odd hn2 he]
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_zero_to hω_pos.ne' x, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_pos hω_pos]
      have habs_num : |1 - Real.cos (2 * Real.pi * (m : ℝ) * x)| ≤ 2 := by
        have hcos := Real.abs_cos_le_one (2 * Real.pi * (m : ℝ) * x)
        rw [abs_le] at hcos ⊢; constructor <;> linarith
      calc Real.sqrt 2 * (|1 - Real.cos (2 * Real.pi * (m : ℝ) * x)| / (2 * Real.pi * (m : ℝ)))
          ≤ Real.sqrt 2 * (2 / (2 * Real.pi * (m : ℝ))) := by gcongr
        _ ≤ Real.sqrt 2 * (2 / (2 * (m : ℝ))) := by gcongr
        _ = Real.sqrt 2 / (m : ℝ) := by field_simp [hm_pos.ne']
        _ ≤ (3 * Real.sqrt 2) / (n : ℝ) := by
            rw [div_le_div_iff₀ hm_pos hn_pos]; nlinarith [Real.sqrt_nonneg 2]

/-- Specialization of Theorem 4.1 (`main.tex:393`) to the classical trigonometric orthonormal
system `trigSystem`: `B_n(d, a) = O(1)` for any weight sequence `d` satisfying `HasWeightGrowth d`
and any `a ∈ ℓ^2`. -/
theorem theorem_4_1_trigSystem {d : ℕ → ℝ} (hd : HasWeightGrowth d)
    {a : ℕ → ℝ} (ha : IsInLittleL2 a) :
    BddAbove (Set.range (fun n => supPartialKernelIntegral trigSystem d a n)) :=
  theorem_4_1 isOrthonormalSystemOnUnit_trigSystem trigSystem_antideriv_bound hd ha

/-- **Remark (`main.tex:393`)**: for the classical trigonometric orthonormal system `trigSystem`
and any weight sequence `d` satisfying `HasWeightGrowth d`, the sequence of functionals `{U_n(f)}`
is bounded for every `f ∈ BV([0, 1])` and `a ∈ ℓ^2`. -/
theorem isBoundedFunctionalSeq_trigSystem {d : ℕ → ℝ} (hd : HasWeightGrowth d)
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    IsBoundedFunctionalSeq trigSystem d f :=
  theorem_3_1 isOrthonormalSystemOnUnit_trigSystem hd
    (fun _ ha => theorem_4_1_trigSystem hd ha) hf

end Papers.arxiv_2308_04403
