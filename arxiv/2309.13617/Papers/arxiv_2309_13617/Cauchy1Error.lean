module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy1Core
public import PaperLib.Analysis.InnerProductSpace.SpectralScale

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Problem 1 Error Decomposition and `eqn:totalerror1` Repair (`arXiv:2309.13617v1`)

Formalizes the factorised-Laplacian trajectory `facLapTraj`, error decomposition (`eqn:totalerror`,
`eqn:approxerr`, `eqn:propnoise`), the `√\bar l` factor repair for `eqn:totalerror1`
(`fracCauchy.tex:308–350, 405–412`), and shared Hilbert-scale exponent helpers (`rpow_half_sq`,
`rpow_half_mul_sqrt`, `rpow_half_mul_sqrt_rpow`).

All declarations live in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section` and use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Set
open scoped InnerProductSpace Real Topology

/-! ### 1. Hilbert-Scale Helpers, `facLapTraj`, and Error Decomposition -/

section Helpers

lemma rpow_half_sq {a s : ℝ} (ha : 0 ≤ a) : (a ^ (s / 2)) ^ 2 = a ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]

lemma rpow_half_mul_sqrt {a σ : ℝ} (ha : 0 < a) :
    a ^ (σ / 2) * √a = a ^ ((σ + 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]; congr 1; ring

lemma rpow_half_mul_sqrt_rpow {a σ q : ℝ} (ha : 0 < a) :
    a ^ (σ / 2) * (√a) ^ q = a ^ ((σ + q) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]; congr 1; ring

lemma mlOne_neg_pos {α llam y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hllam : 0 ≤ llam) (hy : 0 ≤ y) : 0 < Real.mittagLefflerOne α (-llam * y ^ α) := by
  rw [Real.mittagLefflerOne_def, show -llam * y ^ α = -(llam * y ^ α) by ring]
  exact Real.mittagLeffler_neg_pos hα0 hα1.le hα1.le (mul_nonneg hllam (Real.rpow_nonneg hy _))

lemma continuousOn_mlOne_neg_sqrt_rpow {α llam : ℝ} (hα : 0 < α) (s : Set ℝ) :
    ContinuousOn (fun y : ℝ ↦ Real.mittagLefflerOne α (-llam * y ^ α)) s := by
  rw [show (fun y : ℝ ↦ Real.mittagLefflerOne α (-llam * y ^ α)) =
      fun y ↦ Real.mittagLeffler α 1 (-llam * y ^ α) by
    ext y; rw [Real.mittagLefflerOne_def]]
  exact ((Real.contDiff_mittagLeffler hα 1).continuous.comp_continuousOn
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun _ _ ↦ Or.inr hα.le))).congr (fun _ _ ↦ rfl)

lemma eLpNorm_two_eq_ofReal_sqrt {u : ℝ → ℝ} {μ : Measure ℝ}
    (hu : AEStronglyMeasurable u μ) (hu2 : Integrable (fun x ↦ (u x) ^ 2) μ) :
    eLpNorm u 2 μ = ENNReal.ofReal √(∫ x, (u x) ^ 2 ∂μ) := by
  have hr : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [hr, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top hu,
    ENNReal.toReal_ofReal (by norm_num), Real.sqrt_eq_rpow, one_div]
  have hlin : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, (u x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hu2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]

lemma sqrt_integral_sq_mono_add_le {s : Set ℝ} {h f g : ℝ → ℝ}
    (hs : MeasurableSet s)
    (hh_nn : ∀ y ∈ s, 0 ≤ h y) (hf_nn : ∀ y ∈ s, 0 ≤ f y) (hg_nn : ∀ y ∈ s, 0 ≤ g y)
    (h_le : ∀ y ∈ s, h y ≤ f y + g y)
    (hh_meas : AEStronglyMeasurable h (volume.restrict s))
    (hf_meas : AEStronglyMeasurable f (volume.restrict s))
    (hg_meas : AEStronglyMeasurable g (volume.restrict s))
    (hf2 : IntegrableOn (fun y ↦ (f y) ^ 2) s)
    (hg2 : IntegrableOn (fun y ↦ (g y) ^ 2) s) :
    IntegrableOn (fun y ↦ (h y) ^ 2) s ∧
      √(∫ y in s, (h y) ^ 2) ≤ √(∫ y in s, (f y) ^ 2) + √(∫ y in s, (g y) ^ 2) := by
  have hh2 : IntegrableOn (fun y ↦ (h y) ^ 2) s := by
    refine ((hf2.const_mul 2).add (hg2.const_mul 2)).mono' (hh_meas.pow 2) ?_
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := (sq_le_sq₀ (hh_nn y hy) (add_nonneg (hf_nn y hy) (hg_nn y hy))).mpr (h_le y hy)
    change h y ^ 2 ≤ 2 * f y ^ 2 + 2 * g y ^ 2
    nlinarith [sq_nonneg (f y - g y)]
  refine ⟨hh2, ?_⟩
  have hmono : eLpNorm h 2 (volume.restrict s) ≤ eLpNorm (f + g) 2 (volume.restrict s) := by
    refine eLpNorm_mono_ae hh_meas ?_
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [Pi.add_apply, Real.norm_of_nonneg (hh_nn y hy),
      Real.norm_of_nonneg (add_nonneg (hf_nn y hy) (hg_nn y hy))]
    exact h_le y hy
  have htri := hmono.trans (eLpNorm_add_le (one_le_two : (1 : ENNReal) ≤ 2))
  rw [eLpNorm_two_eq_ofReal_sqrt hh_meas hh2, eLpNorm_two_eq_ofReal_sqrt hf_meas hf2,
    eLpNorm_two_eq_ofReal_sqrt hg_meas hg2,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    htri

lemma countable_support_repr {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (v : H) :
    (Function.support fun j ↦ b.repr v j).Countable := by
  have hs : Summable fun j ↦ (b.repr v j) ^ 2 := by
    simpa [b.memHilbertScale_def] using b.memHilbertScale_zero_exp (fun _ ↦ (1 : ℝ)) v
  exact hs.countable_support.mono fun j hj ↦ by simpa using hj

lemma aestronglyMeasurable_sqrt_tsum_of_countable {ι : Type*} {s : Set ℝ}
    (hs : MeasurableSet s) {S : Set ι} (hS : S.Countable) {term : ι → ℝ → ℝ}
    (hcont : ∀ j ∈ S, ContinuousOn (term j) s) (hsupp : ∀ y ∈ s, ∀ j ∉ S, term j y = 0) :
    AEStronglyMeasurable (fun y ↦ √(∑' j, term j y)) (volume.restrict s) := by
  have : Countable S := hS.to_subtype
  have hmeas : AEStronglyMeasurable (fun y ↦ √(∑' j : S, term j.1 y)) (volume.restrict s) :=
    (AEMeasurable.tsum (fun j : S ↦ (hcont j.1 j.2).aemeasurable hs)).sqrt.aestronglyMeasurable
  refine hmeas.congr ?_
  filter_upwards [ae_restrict_mem hs] with y hy
  exact congrArg Real.sqrt
    (tsum_subtype_eq_of_support_subset fun j hj ↦ by_contra fun hnot ↦ hj (hsupp y hy j hnot))

end Helpers

lemma memHilbertScale_eigSqrt_iff {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ) (v : H) :
    b.MemHilbertScale (eigSqrt lam) σ v ↔ Summable fun j ↦ (lam j) ^ σ * (b.repr v j) ^ 2 := by
  rw [b.memHilbertScale_def]
  exact summable_congr fun j ↦ by simp only [eigSqrt_rpow_two_mul (hlam j) σ]

lemma hilbertScaleNorm_eigSqrt_sq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ) (v : H) :
    (b.hilbertScaleNorm (eigSqrt lam) σ v) ^ 2 = ∑' j, (lam j) ^ σ * (b.repr v j) ^ 2 := by
  rw [b.hilbertScaleNorm_def, Real.sq_sqrt (tsum_nonneg fun j ↦
    mul_nonneg (Real.rpow_nonneg (by simp only [eigSqrt_apply]; exact Real.sqrt_nonneg _) _)
      (sq_nonneg _))]
  exact tsum_congr fun j ↦ by simp only [eigSqrt_rpow_two_mul (hlam j) σ]

private lemma hilbertScaleNorm_eigSqrt_add_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {σ : ℝ} {u v : H} (hu : b.MemHilbertScale (eigSqrt lam) σ u)
    (hv : b.MemHilbertScale (eigSqrt lam) σ v) :
    b.hilbertScaleNorm (eigSqrt lam) σ (u + v) ≤
      b.hilbertScaleNorm (eigSqrt lam) σ u + b.hilbertScaleNorm (eigSqrt lam) σ v := by
  have he : ∀ j, 0 < eigSqrt lam j := fun j ↦ eigSqrt_pos hlam j
  simpa [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm] using
    norm_add_le (⟨u, hu⟩ : b.HilbertScale (eigSqrt lam) he σ) ⟨v, hv⟩

lemma hilbertScaleNorm_le_add_of_repr_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {σ q₁ q₂ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {z x₁ x₂ : H}
    (hx₁ : b.MemHilbertScale (eigSqrt lam) q₁ x₁)
    (hx₂ : b.MemHilbertScale (eigSqrt lam) q₂ x₂)
    (hle : ∀ j, (lam j) ^ (σ / 2) * |b.repr z j| ≤
      c₁ * ((lam j) ^ (q₁ / 2) * |b.repr x₁ j|) + c₂ * ((lam j) ^ (q₂ / 2) * |b.repr x₂ j|)) :
    b.MemHilbertScale (eigSqrt lam) σ z ∧
      b.hilbertScaleNorm (eigSqrt lam) σ z ≤
        c₁ * b.hilbertScaleNorm (eigSqrt lam) q₁ x₁ +
          c₂ * b.hilbertScaleNorm (eigSqrt lam) q₂ x₂ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have lp_sq : ∀ l : lp (fun _ : ι ↦ ℝ) 2, ‖l‖ ^ 2 = ∑' j, (l j) ^ 2 := fun l ↦ by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      lp.norm_rpow_eq_tsum h2 l
  have mem2 : ∀ {f : ι → ℝ}, (Summable fun j ↦ (f j) ^ 2) → Memℓp f 2 := fun hf ↦
    (memℓp_gen_iff h2).mpr (by simpa [Real.norm_eq_abs, sq_abs] using hf)
  have hs : ∀ {q k : ℝ} {x : H}, b.MemHilbertScale (eigSqrt lam) q x →
      Summable fun j ↦ (k * ((lam j) ^ (q / 2) * |b.repr x j|)) ^ 2 := fun {q k x} hx ↦
    (((memHilbertScale_eigSqrt_iff b hlam q x).mp hx).mul_left (k ^ 2)).congr fun j ↦ by
      rw [mul_pow, mul_pow, rpow_half_sq (hlam j), sq_abs]
  have hs1 := hs (k := c₁) hx₁; have hs2 := hs (k := c₂) hx₂
  let f1 : ι → ℝ := fun j ↦ c₁ * ((lam j) ^ (q₁ / 2) * |b.repr x₁ j|)
  let f2 : ι → ℝ := fun j ↦ c₂ * ((lam j) ^ (q₂ / 2) * |b.repr x₂ j|)
  let fz : ι → ℝ := fun j ↦ (lam j) ^ (σ / 2) * |b.repr z j|
  have hadd_sum : Summable fun j ↦ (f1 j + f2 j) ^ 2 := Summable.of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) (fun j ↦ by nlinarith [sq_nonneg (f1 j - f2 j)])
    ((hs1.mul_left 2).add (hs2.mul_left 2))
  have hfz_nn : ∀ j, 0 ≤ fz j := fun j ↦ mul_nonneg (Real.rpow_nonneg (hlam j) _) (abs_nonneg _)
  have hf12_nn : ∀ j, 0 ≤ f1 j + f2 j := fun j ↦
    add_nonneg (mul_nonneg hc₁ (mul_nonneg (Real.rpow_nonneg (hlam j) _) (abs_nonneg _)))
      (mul_nonneg hc₂ (mul_nonneg (Real.rpow_nonneg (hlam j) _) (abs_nonneg _)))
  have hz_sum : Summable fun j ↦ (fz j) ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun j ↦ (sq_le_sq₀ (hfz_nn j) (hf12_nn j)).mpr (hle j)) hadd_sum
  have hmem : b.MemHilbertScale (eigSqrt lam) σ z :=
    (memHilbertScale_eigSqrt_iff b hlam σ z).mpr
      (hz_sum.congr fun j ↦ by dsimp only [fz]; rw [mul_pow, rpow_half_sq (hlam j), sq_abs])
  let lz : lp (fun _ : ι ↦ ℝ) 2 := ⟨fz, mem2 hz_sum⟩
  let l1 : lp (fun _ : ι ↦ ℝ) 2 := ⟨f1, mem2 hs1⟩
  let l2 : lp (fun _ : ι ↦ ℝ) 2 := ⟨f2, mem2 hs2⟩
  have hnorm_eq : ∀ {q k : ℝ} {x : H} (hk : 0 ≤ k) (hx : b.MemHilbertScale (eigSqrt lam) q x)
      (l : lp (fun _ : ι ↦ ℝ) 2), (∀ j, l j = k * ((lam j) ^ (q / 2) * |b.repr x j|)) →
      ‖l‖ = k * b.hilbertScaleNorm (eigSqrt lam) q x := fun {q k x} hk _ l hl ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hk (b.hilbertScaleNorm_nonneg _ _ _))).mp ?_
    rw [lp_sq l, mul_pow, hilbertScaleNorm_eigSqrt_sq b hlam, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [hl j, mul_pow, mul_pow, rpow_half_sq (hlam j), sq_abs]
  have hlz_eq : ‖lz‖ = b.hilbertScaleNorm (eigSqrt lam) σ z := by
    simpa [one_mul] using hnorm_eq zero_le_one hmem lz fun j ↦ by simp [lz, fz]
  have hzl : ‖lz‖ ≤ ‖l1 + l2‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [lp_sq lz, lp_sq (l1 + l2)]
    exact hz_sum.tsum_le_tsum (fun j ↦ by
      change (fz j) ^ 2 ≤ (f1 j + f2 j) ^ 2
      exact (sq_le_sq₀ (hfz_nn j) (hf12_nn j)).mpr (hle j)) hadd_sum
  exact ⟨hmem, hlz_eq ▸ (hzl.trans (norm_add_le l1 l2)).trans_eq
    (by rw [hnorm_eq hc₁ hx₁ l1 (fun _ ↦ rfl), hnorm_eq hc₂ hx₂ l2 (fun _ ↦ rfl)])⟩

/-- Factorised-Laplacian regularised Hilbert-space trajectory
`u^{(α)}(y) = ∑_j (u_{+0,j} / E_{α,1}(-√λ_j y^α) + u_{-0,j} exp(-√λ_j y)) φ_j` (`eqn:facLap`).
Totalized to `0` if the modal coefficient sequence fails to lie in `ℓ²`. -/
def facLapTraj {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (α : ℝ) (uPlus0 uMinus0 : H) (y : ℝ) : H := by
  classical
  let c : ι → ℝ := fun j ↦
    facLapModeCoeff α (lam j) (b.repr uPlus0 j) (b.repr uMinus0 j) y
  exact if hc : Memℓp c 2 then b.repr.symm ⟨c, hc⟩ else 0

theorem facLapTraj_def {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (α : ℝ) (uPlus0 uMinus0 : H) (y : ℝ) :
    facLapTraj b lam α uPlus0 uMinus0 y = by
      classical
      let c : ι → ℝ := fun j ↦
        facLapModeCoeff α (lam j) (b.repr uPlus0 j) (b.repr uMinus0 j) y
      exact if hc : Memℓp c 2 then b.repr.symm ⟨c, hc⟩ else 0 := by rfl

lemma memℓp_facLapModeCoeff {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y)
    {uPlus0 : H} (huPlus : b.MemHilbertScale (eigSqrt lam) 1 uPlus0) (uMinus0 : H) :
    Memℓp (fun j ↦ facLapModeCoeff α (lam j) (b.repr uPlus0 j) (b.repr uMinus0 j) y) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hs0 : Summable fun j ↦ (b.repr uPlus0 j) ^ 2 := by
    simpa [one_mul] using (memHilbertScale_eigSqrt_iff b hlam 0 uPlus0).mp
      (b.memHilbertScale_zero_exp (eigSqrt lam) uPlus0)
  have hs1 : Summable fun j ↦ lam j * (b.repr uPlus0 j) ^ 2 := by
    simpa [Real.rpow_one] using (memHilbertScale_eigSqrt_iff b hlam 1 uPlus0).mp huPlus
  have hsm : Summable fun j ↦ (b.repr uMinus0 j) ^ 2 := by
    simpa [one_mul] using (memHilbertScale_eigSqrt_iff b hlam 0 uMinus0).mp
      (b.memHilbertScale_zero_exp (eigSqrt lam) uMinus0)
  let c : ℝ := Real.Gamma (1 - α) * y ^ α
  have hc0 : 0 ≤ c := mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
    (Real.rpow_nonneg hy _)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (((hs0.mul_left 4).add (hs1.mul_left (4 * c ^ 2))).add (hsm.mul_left 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, facLapModeCoeff_def]
  have hpos := mlOne_neg_pos hα0 hα1 (Real.sqrt_nonneg (lam j)) hy
  have habs : |b.repr uPlus0 j / Real.mittagLefflerOne α (-√(lam j) * y ^ α)| ≤
      |b.repr uPlus0 j| + c * √(lam j) * |b.repr uPlus0 j| := by
    rw [abs_div, abs_of_pos hpos, div_eq_mul_inv, ← one_div]
    refine (mul_le_mul_of_nonneg_left (mlf_stability_est hα0 hα1 (Real.sqrt_nonneg (lam j)) hy)
      (abs_nonneg _)).trans_eq (by dsimp only [c]; ring)
  have hsq : (b.repr uPlus0 j / Real.mittagLefflerOne α (-√(lam j) * y ^ α)) ^ 2 ≤
      2 * (b.repr uPlus0 j) ^ 2 + 2 * c ^ 2 * (lam j * (b.repr uPlus0 j) ^ 2) := by
    have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs
    have hcsq :
        (c * √(lam j) * |b.repr uPlus0 j|) ^ 2 = c ^ 2 * (lam j * (b.repr uPlus0 j) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hlam j), sq_abs]; ring
    rw [sq_abs] at h1
    nlinarith [sq_nonneg (|b.repr uPlus0 j| - c * √(lam j) * |b.repr uPlus0 j|),
      sq_abs (b.repr uPlus0 j)]
  have hexp : (b.repr uMinus0 j * Real.exp (-√(lam j) * y)) ^ 2 ≤ (b.repr uMinus0 j) ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (lam j), hy])))
  nlinarith [sq_nonneg (b.repr uPlus0 j / Real.mittagLefflerOne α (-√(lam j) * y ^ α) -
    b.repr uMinus0 j * Real.exp (-√(lam j) * y))]

@[simp]
lemma repr_facLapTraj_of_memℓp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (α : ℝ) (uPlus0 uMinus0 : H) (y : ℝ)
    (hc : Memℓp (fun j ↦ facLapModeCoeff α (lam j) (b.repr uPlus0 j) (b.repr uMinus0 j) y) 2)
    (j : ι) :
    b.repr (facLapTraj b lam α uPlus0 uMinus0 y) j =
      facLapModeCoeff α (lam j) (b.repr uPlus0 j) (b.repr uMinus0 j) y := by
  classical rw [facLapTraj_def, dite_eq_left hc]; simp

lemma repr_facLapTraj {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y)
    {uPlus0 : H} (huPlus : b.MemHilbertScale (eigSqrt lam) 1 uPlus0) (uMinus0 : H) (j : ι) :
    b.repr (facLapTraj b lam α uPlus0 uMinus0 y) j =
      facLapModeCoeff α (lam j) (b.repr uPlus0 j) (b.repr uMinus0 j) y :=
  repr_facLapTraj_of_memℓp b lam α uPlus0 uMinus0 y
    (memℓp_facLapModeCoeff b hlam hα0 hα1 hy huPlus uMinus0) j

private lemma u_sub_facLapTraj_mode_eq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) {lbar α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {u uPlus : ℝ → H} {v uMinus0 : H}
    (hv : b.MemHilbertScale (eigSqrt lam) 1 v)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    {y : ℝ} (hy : y ∈ Ioo 0 lbar) (j : ι) :
    b.repr (u y - facLapTraj b lam α v uMinus0 y) j =
      b.repr (uPlus y) j - b.repr v j / Real.mittagLefflerOne α (-√(lam j) * y ^ α) := by
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply,
    repr_facLapTraj b hlam hα0 hα1 hy.1.le hv uMinus0 j, facLapModeCoeff_def, hu y hy j]
  ring

lemma u_sub_facLapTraj_exact_mode_eq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {lbar α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u uPlus : ℝ → H} {uPlus0 uMinus0 : H}
    (hu0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y))
    {y : ℝ} (hy : y ∈ Ioo 0 lbar) (j : ι) :
    b.repr (u y - facLapTraj b lam α uPlus0 uMinus0 y) j =
      b.repr (uPlus y) j *
        (mlExpDiff α √(lam j) y / Real.mittagLefflerOne α (-√(lam j) * y ^ α)) := by
  rw [u_sub_facLapTraj_mode_eq b hlam hα0 hα1 hu0 hu hy j, mlExpDiff_def, huP y hy j,
    show Real.exp (-√(lam j) * y) = (Real.exp (√(lam j) * y))⁻¹ by rw [neg_mul, Real.exp_neg]]
  have hne : Real.mittagLefflerOne α (-√(lam j) * y ^ α) ≠ 0 :=
    (mlOne_neg_pos hα0 hα1 (Real.sqrt_nonneg (lam j)) hy.1.le).ne'
  have hexp : Real.exp (√(lam j) * y) ≠ 0 := Real.exp_ne_zero _
  simp only [neg_mul] at hne ⊢
  field_simp [hne, hexp]

lemma aestronglyMeasurable_u_sub_facLapTraj {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (σ lbar α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (u uPlus : ℝ → H) (uPlus0 v uMinus0 : H)
    (hv : b.MemHilbertScale (eigSqrt lam) 1 v)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y)) :
    AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ
      (u y - facLapTraj b lam α v uMinus0 y)) (volume.restrict (Ioo 0 lbar)) := by
  let S : Set ι := (Function.support fun j ↦ b.repr uPlus0 j) ∪
    (Function.support fun j ↦ b.repr v j)
  let term : ι → ℝ → ℝ := fun j y ↦ (lam j) ^ σ *
    (b.repr uPlus0 j * Real.exp (√(lam j) * y) -
      b.repr v j / Real.mittagLefflerOne α (-√(lam j) * y ^ α)) ^ 2
  have hcont : ∀ j ∈ S, ContinuousOn (term j) (Ioo 0 lbar) := fun j _ ↦
    ContinuousOn.mul continuousOn_const ((ContinuousOn.sub (Continuous.continuousOn (by fun_prop))
      (ContinuousOn.div continuousOn_const (continuousOn_mlOne_neg_sqrt_rpow hα0 (Ioo 0 lbar))
        fun y hy ↦ (mlOne_neg_pos hα0 hα1 (Real.sqrt_nonneg _) hy.1.le).ne')).pow 2)
  have hsupp : ∀ y ∈ Ioo 0 lbar, ∀ j ∉ S, term j y = 0 := fun y _ j hj ↦ by
    have h1 : b.repr uPlus0 j = 0 := by
      simpa [Function.mem_support] using fun h ↦ hj (Or.inl h)
    have h2 : b.repr v j = 0 := by
      simpa [Function.mem_support] using fun h ↦ hj (Or.inr h)
    dsimp only [term]; rw [h1, h2]; norm_num
  refine (aestronglyMeasurable_sqrt_tsum_of_countable measurableSet_Ioo
    ((countable_support_repr b uPlus0).union (countable_support_repr b v)) hcont hsupp).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [← Real.sqrt_sq (b.hilbertScaleNorm_nonneg _ _ _), hilbertScaleNorm_eigSqrt_sq b hlam]
  refine congrArg Real.sqrt (tsum_congr fun j ↦ ?_)
  rw [u_sub_facLapTraj_mode_eq b hlam hα0 hα1 hv hu hy j, huP y hy j]

/-- **Error decomposition (`eqn:totalerror`, `fracCauchy.tex:312–314`):** triangle inequality in
`L^2(0, \bar l; H^σ(Ω))` decomposing `‖u - u^{α,δ}‖` into approximation error plus propagated
noise. -/
theorem cylinderScaleNorm_sub_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) (σ lbar : ℝ)
    (u₁ u₂ u₃ : ℝ → H)
    (hm12 : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) σ (u₁ y - u₂ y))
    (hm23 : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) σ (u₂ y - u₃ y))
    (haes13 : AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ (u₁ y - u₃ y))
      (volume.restrict (Ioo 0 lbar)))
    (haes12 : AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ (u₁ y - u₂ y))
      (volume.restrict (Ioo 0 lbar)))
    (haes23 : AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ (u₂ y - u₃ y))
      (volume.restrict (Ioo 0 lbar)))
    (hint12 : IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) σ (u₁ y - u₂ y)) ^ 2)
      (Ioo 0 lbar))
    (hint23 : IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) σ (u₂ y - u₃ y)) ^ 2)
      (Ioo 0 lbar)) :
    cylinderScaleNorm b lam σ lbar (fun y ↦ u₁ y - u₃ y) ≤
      cylinderScaleNorm b lam σ lbar (fun y ↦ u₁ y - u₂ y) +
        cylinderScaleNorm b lam σ lbar (fun y ↦ u₂ y - u₃ y) := by
  simp only [cylinderScaleNorm_def, cylinderScaleNormSq_def]
  refine (sqrt_integral_sq_mono_add_le measurableSet_Ioo
    (fun _ _ ↦ b.hilbertScaleNorm_nonneg _ _ _) (fun _ _ ↦ b.hilbertScaleNorm_nonneg _ _ _)
    (fun _ _ ↦ b.hilbertScaleNorm_nonneg _ _ _) (fun y hy ↦ ?_) haes13 haes12 haes23
    hint12 hint23).2
  rw [show u₁ y - u₃ y = (u₁ y - u₂ y) + (u₂ y - u₃ y) by abel]
  exact hilbertScaleNorm_eigSqrt_add_le b hlam (hm12 y hy) (hm23 y hy)

/-- **Modal approximation error (`eqn:approxerr`, `fracCauchy.tex:321–329`):** exact `L^2(0, \bar l;
H^σ(Ω))` representation of `u - u^{(α)}` in terms of `u_+` and `mlExpDiff`. -/
theorem approxError_modal_eq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ lbar α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (u uPlus : ℝ → H) (uPlus0 uMinus0 : H)
    (huPlus0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y)) :
    cylinderScaleNorm b lam σ lbar (fun y ↦ u y - facLapTraj b lam α uPlus0 uMinus0 y) =
      √(∫ y in Ioo 0 lbar, ∑' j, (b.repr (uPlus y) j) ^ 2 * (lam j) ^ σ *
        (1 / (Real.mittagLefflerOne α (-√(lam j) * y ^ α)) ^ 2) *
          |mlExpDiff α √(lam j) y| ^ 2) := by
  rw [cylinderScaleNorm_def, cylinderScaleNormSq_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  rw [hilbertScaleNorm_eigSqrt_sq b hlam]
  refine tsum_congr fun j ↦ ?_
  rw [u_sub_facLapTraj_exact_mode_eq b hlam hα0 hα1 huPlus0 hu huP hy j, sq_abs, mul_pow, div_pow]
  ring

/-- **Modal propagated noise (`eqn:propnoise`, `fracCauchy.tex:332–338`):** exact `L^2(0, \bar l;
H^σ(Ω))` representation of `u^{(α)} - u^{α,δ}`. -/
theorem propNoise_modal_eq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ lbar α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (uPlus0 uPlus0Delta uMinus0 : H)
    (hu0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (huδ : b.MemHilbertScale (eigSqrt lam) 1 uPlus0Delta) :
    cylinderScaleNorm b lam σ lbar
        (fun y ↦ facLapTraj b lam α uPlus0 uMinus0 y -
          facLapTraj b lam α uPlus0Delta uMinus0 y) =
      √(∫ y in Ioo 0 lbar, ∑' j, (b.repr uPlus0 j - b.repr uPlus0Delta j) ^ 2 * (lam j) ^ σ *
        (1 / (Real.mittagLefflerOne α (-√(lam j) * y ^ α)) ^ 2)) := by
  rw [cylinderScaleNorm_def, cylinderScaleNormSq_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  rw [hilbertScaleNorm_eigSqrt_sq b hlam]
  refine tsum_congr fun j ↦ ?_
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply,
    repr_facLapTraj b hlam hα0 hα1 hy.1.le hu0 uMinus0 j,
    repr_facLapTraj b hlam hα0 hα1 hy.1.le huδ uMinus0 j,
    facLapModeCoeff_def, facLapModeCoeff_def]
  ring

/-! ### 2. Counterexample and Repaired `eqn:totalerror1` (`fracCauchy.tex:405–425`) -/

/-- **Missing factor (`eqn:totalerror1`, `fracCauchy.tex:405–412`):** omitting `√\bar l` in front
of `‖u_{+0}^δ - u_{+0}‖_{H^σ}` makes literal `eqn:totalerror1` false. Witness: `\bar l = 4`,
`σ = 0`, `α = 1 / 2`, constant mode eigenvalue `λ = 1 / 100`, `u = 0`, and
`u_{+0}^δ - u_{+0} = δ φ₀` (`δ > 0`), where `LHS ≥ 2 δ > (1 + 4 / 5) δ > RHS`. -/
theorem erratum_totalerror1_missing_sqrt_lbar (δ : ℝ) (hδ : 0 < δ) :
    let b := HilbertBasis.stdL2Basis
    let lam : ℕ → ℝ := fun _ ↦ 1 / 100
    let uPlus0Delta := δ • b 0
    cylinderScaleNorm b lam 0 4 (fun y ↦ 0 - facLapTraj b lam (1 / 2) uPlus0Delta 0 y) >
      cylinderScaleNorm b lam 0 4 (fun y ↦ 0 - facLapTraj b lam (1 / 2) 0 0 y) +
        b.hilbertScaleNorm (eigSqrt lam) 0 (uPlus0Delta - 0) +
        ((4 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) / √(2 * (1 / 2 : ℝ) + 1)) *
          Real.Gamma (1 - 1 / 2) *
          b.hilbertScaleNorm (eigSqrt lam) (0 + 1) (uPlus0Delta - 0) := by
  classical
  dsimp only
  set b := HilbertBasis.stdL2Basis
  set lam : ℕ → ℝ := fun _ ↦ 1 / 100
  have hlam : ∀ j, 0 ≤ lam j := fun _ ↦ by norm_num
  have hterm0 : cylinderScaleNorm b lam 0 4 (fun y ↦ 0 - facLapTraj b lam (1 / 2) 0 0 y) = 0 := by
    rw [cylinderScaleNorm_def, cylinderScaleNormSq_def]
    have hcon : ∫ y in Ioo (0 : ℝ) 4,
        (b.hilbertScaleNorm (eigSqrt lam) 0 (0 - facLapTraj b lam (1 / 2) 0 0 y)) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hz : facLapTraj b lam (1 / 2) 0 0 y = 0 := b.repr.injective <| by
        ext j
        rw [repr_facLapTraj b hlam (by norm_num) (by norm_num) hy.1.le
          (b.memHilbertScale_zero _ _) 0 j]
        simp [facLapModeCoeff_def]
      rw [hz, sub_zero, b.hilbertScaleNorm_zero, zero_pow two_ne_zero, Pi.zero_apply]
    rw [hcon, Real.sqrt_zero]
  have hnorm0 : b.hilbertScaleNorm (eigSqrt lam) 0 (δ • b 0 - 0) = δ := by
    rw [sub_zero, b.hilbertScaleNorm_smul, b.hilbertScaleNorm_basis (by simp : 0 ≤ eigSqrt lam 0),
      Real.rpow_zero, mul_one, abs_of_pos hδ]
  have hnorm1 : b.hilbertScaleNorm (eigSqrt lam) (0 + 1) (δ • b 0 - 0) = δ / 10 := by
    rw [sub_zero, zero_add, b.hilbertScaleNorm_smul,
      b.hilbertScaleNorm_basis (by simp : 0 ≤ eigSqrt lam 0), Real.rpow_one, abs_of_pos hδ,
      eigSqrt_apply, show √(1 / 100 : ℝ) = 1 / 10 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num]
    ring
  have hrhs_lt : ((4 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) / √(2 * (1 / 2 : ℝ) + 1)) *
      Real.Gamma (1 - 1 / 2) * (δ / 10) < (4 / 5 : ℝ) * δ := by
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
      show 2 * (1 / 2 : ℝ) + 1 = 2 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq]
    have hrt2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hrtpi : √Real.pi < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.pi_lt_four])
    have h1 : (4 / √2) * √Real.pi < 4 * 2 :=
      mul_lt_mul' ((div_lt_iff₀ (by positivity)).mpr (by linarith)).le hrtpi
        (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hlhs_ge : 2 * δ ≤
      cylinderScaleNorm b lam 0 4 (fun y ↦ 0 - facLapTraj b lam (1 / 2) (δ • b 0) 0 y) := by
    rw [cylinderScaleNorm_def, cylinderScaleNormSq_def]
    have huδ : b.MemHilbertScale (eigSqrt lam) 1 (δ • b 0) :=
      b.memHilbertScale_smul _ _ _ (b.memHilbertScale_basis _ _ 0)
    have hmode0 : ∀ y ∈ Ioo (0 : ℝ) 4, (b.hilbertScaleNorm (eigSqrt lam) 0
          (0 - facLapTraj b lam (1 / 2) (δ • b 0) 0 y)) ^ 2 =
          (δ / Real.mittagLefflerOne (1 / 2) (-√(1 / 100 : ℝ) * y ^ (1 / 2 : ℝ))) ^ 2 := by
      intro y hy
      rw [hilbertScaleNorm_eigSqrt_sq b hlam, tsum_eq_single 0]
      · rw [Real.rpow_zero, one_mul, zero_sub, map_neg, lp.coeFn_neg, Pi.neg_apply, neg_sq,
          repr_facLapTraj b hlam (by norm_num) (by norm_num) hy.1.le huδ 0 0, facLapModeCoeff_def,
          map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply_self,
          mul_one, map_zero, lp.coeFn_zero, Pi.zero_apply, zero_mul, add_zero]
      · intro j hj
        rw [zero_sub, map_neg, lp.coeFn_neg, Pi.neg_apply, neg_sq,
          repr_facLapTraj b hlam (by norm_num) (by norm_num) hy.1.le huδ 0 j, facLapModeCoeff_def,
          map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply,
          Pi.single_eq_of_ne hj, map_zero, lp.coeFn_zero, Pi.zero_apply]; simp
    have hpt : ∀ y ∈ Ioo (0 : ℝ) 4, δ ^ 2 ≤ (b.hilbertScaleNorm (eigSqrt lam) 0
        (0 - facLapTraj b lam (1 / 2) (δ • b 0) 0 y)) ^ 2 := fun y hy ↦ by
      rw [hmode0 y hy]
      have hml_pos := mlOne_neg_pos (α := 1 / 2) (llam := √(1 / 100 : ℝ))
        (by norm_num) (by norm_num) (by positivity) hy.1.le
      have hml_le : Real.mittagLefflerOne (1 / 2) (-√(1 / 100 : ℝ) * y ^ (1 / 2 : ℝ)) ≤ 1 := by
        have h := Real.mittagLeffler_neg_le_inv_Gamma (α := 1 / 2) (β := 1)
          (by norm_num) (by norm_num) (by norm_num)
          (mul_nonneg (Real.sqrt_nonneg (1 / 100 : ℝ)) (Real.rpow_nonneg hy.1.le (1 / 2)))
        rwa [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def, neg_mul_eq_neg_mul] at h
      exact (sq_le_sq₀ hδ.le (div_nonneg hδ.le hml_pos.le)).mpr
        ((le_div_iff₀ hml_pos).mpr (mul_le_of_le_one_right hδ.le hml_le))
    have hint_f : IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) 0
        (0 - facLapTraj b lam (1 / 2) (δ • b 0) 0 y)) ^ 2) (Ioo 0 4) :=
      IntegrableOn.congr_fun (((ContinuousOn.div continuousOn_const
        (continuousOn_mlOne_neg_sqrt_rpow (by norm_num) (Icc 0 4))
        fun y hy ↦ (mlOne_neg_pos (α := 1 / 2) (llam := √(1 / 100 : ℝ))
          (by norm_num) (by norm_num) (by positivity) hy.1).ne').pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) (fun y hy ↦ (hmode0 y hy).symm) measurableSet_Ioo
    have hint_le : 4 * δ ^ 2 ≤ ∫ y in Ioo (0 : ℝ) 4,
        (b.hilbertScaleNorm (eigSqrt lam) 0 (0 - facLapTraj b lam (1 / 2) (δ • b 0) 0 y)) ^ 2 := by
      have hc : ∫ _ in Ioo (0 : ℝ) 4, δ ^ 2 = 4 * δ ^ 2 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      exact hc ▸ setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hint_f
        measurableSet_Ioo hpt
    calc 2 * δ = √(4 * δ ^ 2) := by
          rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      _ ≤ _ := Real.sqrt_le_sqrt hint_le
  rw [hterm0, hnorm0, hnorm1]; linarith

private lemma facLapTraj_sub_repr {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y)
    {uPlus0 uPlus0Delta : H} (hu0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (huδ : b.MemHilbertScale (eigSqrt lam) 1 uPlus0Delta) (uMinus0 : H) (j : ι) :
    b.repr (facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y) j =
      -(b.repr (uPlus0Delta - uPlus0) j) / Real.mittagLefflerOne α (-√(lam j) * y ^ α) := by
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_facLapTraj b hlam hα0 hα1 hy hu0 uMinus0 j,
    repr_facLapTraj b hlam hα0 hα1 hy huδ uMinus0 j, facLapModeCoeff_def, facLapModeCoeff_def,
    map_sub, lp.coeFn_sub, Pi.sub_apply]
  ring

/-- **Propagated noise bound (`fracCauchy.tex:405–412`):** `L^2(0, \bar l; H^σ)` regularity and
bound for `u^{(α)} - u^{α,δ}`. -/
theorem propNoise_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) (σ lbar α : ℝ)
    (hl : 0 < lbar) (hα0 : 0 < α) (hα1 : α < 1) (uPlus0 uPlus0Delta uMinus0 : H)
    (hu0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (huδ : b.MemHilbertScale (eigSqrt lam) 1 uPlus0Delta)
    (hdiff_sig : b.MemHilbertScale (eigSqrt lam) σ (uPlus0Delta - uPlus0))
    (hdiff_sig1 : b.MemHilbertScale (eigSqrt lam) (σ + 1) (uPlus0Delta - uPlus0)) :
    (∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) σ
      (facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y)) ∧
    AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ
      (facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y))
      (volume.restrict (Ioo 0 lbar)) ∧
    IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) σ
      (facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y)) ^ 2)
      (Ioo 0 lbar) ∧
    cylinderScaleNorm b lam σ lbar
      (fun y ↦ facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y) ≤
      √lbar * b.hilbertScaleNorm (eigSqrt lam) σ (uPlus0Delta - uPlus0) +
        (lbar ^ (α + 1 / 2) / √(2 * α + 1)) * Real.Gamma (1 - α) *
          b.hilbertScaleNorm (eigSqrt lam) (σ + 1) (uPlus0Delta - uPlus0) := by
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ (hlam j).le
  have hpt : ∀ y ∈ Ioo 0 lbar,
      b.MemHilbertScale (eigSqrt lam) σ
        (facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y) ∧
      b.hilbertScaleNorm (eigSqrt lam) σ
        (facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y) ≤
        b.hilbertScaleNorm (eigSqrt lam) σ (uPlus0Delta - uPlus0) +
          (Real.Gamma (1 - α) * y ^ α) *
            b.hilbertScaleNorm (eigSqrt lam) (σ + 1) (uPlus0Delta - uPlus0) := fun y hy ↦ by
    have hΓy : 0 ≤ Real.Gamma (1 - α) * y ^ α :=
      mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le (Real.rpow_nonneg hy.1.le _)
    simpa only [one_mul] using hilbertScaleNorm_le_add_of_repr_le b hlam_nn zero_le_one hΓy
      hdiff_sig hdiff_sig1
      (z := facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y)
      fun j ↦ by
        rw [facLapTraj_sub_repr b hlam_nn hα0 hα1 hy.1.le hu0 huδ uMinus0 j, abs_div, abs_neg,
          abs_of_pos (mlOne_neg_pos hα0 hα1 (Real.sqrt_nonneg (lam j)) hy.1.le)]
        have hml : |b.repr (uPlus0Delta - uPlus0) j| /
              Real.mittagLefflerOne α (-√(lam j) * y ^ α) ≤
            |b.repr (uPlus0Delta - uPlus0) j| *
              (1 + Real.Gamma (1 - α) * √(lam j) * y ^ α) := by
          rw [div_eq_mul_inv, ← one_div]
          exact mul_le_mul_of_nonneg_left
            (mlf_stability_est hα0 hα1 (Real.sqrt_nonneg (lam j)) hy.1.le) (abs_nonneg _)
        calc (lam j) ^ (σ / 2) * (|b.repr (uPlus0Delta - uPlus0) j| /
              Real.mittagLefflerOne α (-√(lam j) * y ^ α))
            ≤ (lam j) ^ (σ / 2) * (|b.repr (uPlus0Delta - uPlus0) j| *
                (1 + Real.Gamma (1 - α) * √(lam j) * y ^ α)) :=
              mul_le_mul_of_nonneg_left hml (Real.rpow_nonneg (hlam_nn j) _)
          _ = 1 * ((lam j) ^ (σ / 2) * |b.repr (uPlus0Delta - uPlus0) j|) +
                Real.Gamma (1 - α) * y ^ α *
                  ((lam j) ^ ((σ + 1) / 2) * |b.repr (uPlus0Delta - uPlus0) j|) := by
              rw [← rpow_half_mul_sqrt (hlam j)]; ring
  have haes_h : AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ
      (facLapTraj b lam α uPlus0 uMinus0 y - facLapTraj b lam α uPlus0Delta uMinus0 y))
      (volume.restrict (Ioo 0 lbar)) := by
    let S : Set ι := Function.support fun j ↦ b.repr (uPlus0Delta - uPlus0) j
    let term : ι → ℝ → ℝ := fun j y ↦ (lam j) ^ σ * (b.repr (uPlus0Delta - uPlus0) j) ^ 2 *
      (1 / (Real.mittagLefflerOne α (-√(lam j) * y ^ α)) ^ 2)
    refine (aestronglyMeasurable_sqrt_tsum_of_countable measurableSet_Ioo (S := S)
      (countable_support_repr b _) (term := term)
      (fun j _ ↦ ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_const
        ((continuousOn_mlOne_neg_sqrt_rpow hα0 (Ioo 0 lbar)).pow 2)
        fun y hy ↦ pow_ne_zero 2 (mlOne_neg_pos hα0 hα1 (Real.sqrt_nonneg _) hy.1.le).ne'))
      fun y _ j hj ↦ by
        have h0 : b.repr (uPlus0Delta - uPlus0) j = 0 := by simpa [S, Function.mem_support] using hj
        dsimp only [term]; rw [h0]; norm_num).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [← Real.sqrt_sq (b.hilbertScaleNorm_nonneg _ _ _), hilbertScaleNorm_eigSqrt_sq b hlam_nn]
    exact congrArg Real.sqrt (tsum_congr fun j ↦ by
      rw [facLapTraj_sub_repr b hlam_nn hα0 hα1 hy.1.le hu0 huδ uMinus0 j]; dsimp only [term]; ring)
  let N0 : ℝ := b.hilbertScaleNorm (eigSqrt lam) σ (uPlus0Delta - uPlus0)
  let N1 : ℝ := b.hilbertScaleNorm (eigSqrt lam) (σ + 1) (uPlus0Delta - uPlus0)
  let f : ℝ → ℝ := fun _ ↦ N0
  let g : ℝ → ℝ := fun y ↦ (Real.Gamma (1 - α) * N1) * y ^ α
  have hg_sq : EqOn (fun y ↦ (g y) ^ 2)
      (fun y ↦ (Real.Gamma (1 - α) * N1) ^ 2 * y ^ (2 * α)) (Ioo 0 lbar) := fun y hy ↦ by
    dsimp only [g]
    rw [mul_pow, ← Real.rpow_natCast (y ^ α) 2, ← Real.rpow_mul hy.1.le, Nat.cast_ofNat,
      mul_comm α 2]
  have hg_int : IntegrableOn (fun y ↦ (g y) ^ 2) (Ioo 0 lbar) := IntegrableOn.congr_fun
    (((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)).const_mul
      _).integrableOn_Icc.mono_set Ioo_subset_Icc_self) hg_sq.symm measurableSet_Ioo
  have hsq := sqrt_integral_sq_mono_add_le measurableSet_Ioo
    (fun _ _ ↦ b.hilbertScaleNorm_nonneg _ _ _) (fun _ _ ↦ b.hilbertScaleNorm_nonneg _ _ _)
    (fun y hy ↦ mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
      (b.hilbertScaleNorm_nonneg _ _ _)) (Real.rpow_nonneg hy.1.le _))
    (fun y hy ↦ (hpt y hy).2.trans_eq (by ring)) haes_h aestronglyMeasurable_const
    ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le).const_mul _
      |>.aestronglyMeasurable measurableSet_Ioo) (integrableOn_const measure_Ioo_lt_top.ne) hg_int
  have hIf : √(∫ y in Ioo 0 lbar, (f y) ^ 2) = √lbar * N0 := by
    dsimp only [f]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hl.le, smul_eq_mul, Real.sqrt_mul hl.le,
      Real.sqrt_sq (b.hilbertScaleNorm_nonneg _ _ _)]
  have hIg : √(∫ y in Ioo 0 lbar, (g y) ^ 2) =
      (lbar ^ (α + 1 / 2) / √(2 * α + 1)) * Real.Gamma (1 - α) * N1 := by
    have hrpow_int : ∫ y in Ioo 0 lbar, y ^ (2 * α) = lbar ^ (2 * α + 1) / (2 * α + 1) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le,
        integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow (by linarith : 2 * α + 1 ≠ 0)]
    rw [setIntegral_congr_fun measurableSet_Ioo hg_sq, integral_const_mul, hrpow_int,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg
        (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le (b.hilbertScaleNorm_nonneg _ _ _)),
      Real.sqrt_div (Real.rpow_nonneg hl.le _), Real.sqrt_eq_rpow (lbar ^ (2 * α + 1)),
      ← Real.rpow_mul hl.le, show (2 * α + 1) * (1 / 2 : ℝ) = α + 1 / 2 by ring]
    ring
  refine ⟨fun y hy ↦ (hpt y hy).1, haes_h, hsq.1, ?_⟩
  rw [cylinderScaleNorm_def, cylinderScaleNormSq_def]
  exact hsq.2.trans_eq (by rw [hIf, hIg])

/-- **Repaired `eqn:totalerror1` (`fracCauchy.tex:405–412`):** includes the missing `√\bar l` factor
in front of `‖u_{+0}^δ - u_{+0}‖_{H^σ}`. -/
theorem repaired_totalerror1 {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) (σ lbar α : ℝ)
    (hl : 0 < lbar) (hα0 : 0 < α) (hα1 : α < 1) (u : ℝ → H) (uPlus0 uPlus0Delta uMinus0 : H)
    (hu0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (huδ : b.MemHilbertScale (eigSqrt lam) 1 uPlus0Delta)
    (hdiff_sig : b.MemHilbertScale (eigSqrt lam) σ (uPlus0Delta - uPlus0))
    (hdiff_sig1 : b.MemHilbertScale (eigSqrt lam) (σ + 1) (uPlus0Delta - uPlus0))
    (hm12 : ∀ y ∈ Ioo 0 lbar,
      b.MemHilbertScale (eigSqrt lam) σ (u y - facLapTraj b lam α uPlus0 uMinus0 y))
    (haes13 : AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ
      (u y - facLapTraj b lam α uPlus0Delta uMinus0 y)) (volume.restrict (Ioo 0 lbar)))
    (haes12 : AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ
      (u y - facLapTraj b lam α uPlus0 uMinus0 y)) (volume.restrict (Ioo 0 lbar)))
    (hint12 : IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) σ
      (u y - facLapTraj b lam α uPlus0 uMinus0 y)) ^ 2) (Ioo 0 lbar)) :
    cylinderScaleNorm b lam σ lbar (fun y ↦ u y - facLapTraj b lam α uPlus0Delta uMinus0 y) ≤
      cylinderScaleNorm b lam σ lbar (fun y ↦ u y - facLapTraj b lam α uPlus0 uMinus0 y) +
        √lbar * b.hilbertScaleNorm (eigSqrt lam) σ (uPlus0Delta - uPlus0) +
        (lbar ^ (α + 1 / 2) / √(2 * α + 1)) * Real.Gamma (1 - α) *
          b.hilbertScaleNorm (eigSqrt lam) (σ + 1) (uPlus0Delta - uPlus0) := by
  obtain ⟨hm23, haes23, hint23, hnoise⟩ := propNoise_le b hlam σ lbar α hl hα0 hα1
    uPlus0 uPlus0Delta uMinus0 hu0 huδ hdiff_sig hdiff_sig1
  linarith [cylinderScaleNorm_sub_le b hlam σ lbar u (facLapTraj b lam α uPlus0 uMinus0)
    (facLapTraj b lam α uPlus0Delta uMinus0) hm12 hm23 haes13 haes12 haes23 hint12 hint23]


end Papers.arxiv_2309_13617
