module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04604.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Compactness.Compact
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Csiszár $f$-Divergence, Mutual Information, and RDPF Convexity for `arXiv:2305.04604v1`

Foundational identities and inequalities on `PMF X` and discrete transition kernels `X → PMF Y`
for Giuseppe Serra, Photios A. Stavrou, and Marios Kountouris, *Computation of
Rate-Distortion-Perception Function under $f$-Divergence Perception Constraints*
(`arXiv:2305.04604v1`), proved under standard Lean axioms:

1. Csiszár $f$-divergence identities (`pmfCsiszarFDiv_self`, KL, $\chi^2$, TV, squared Hellinger,
   finite-sum and perspective representations).
2. Joint convexity of `pmfCsiszarFDiv` and global Bregman non-negativity without strict positivity
   of the second argument.
3. Channel, expected distortion, mutual information, joint KL decomposition, log-sum convexity,
   KL data-processing, and Pinsker's inequality.
4. Remark 1 convexity of `rdpf` / `fRdpf`, interior right-continuity `rdpf_tendsto_add_right`, and
   general nonempty right-continuity `fRdpf_tendsto_add_right_of_nonempty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Filter InformationTheory MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Csiszár $f$-divergence identities on `PMF` -/

section CsiszarFDivAPI

private lemma pmf_ac_iff_support_subset {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢
    intro hqx; apply hx
    have hq0 : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
    have hp0 := hac hq0
    rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
  · rw [p.toMeasure_apply hs]; rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hqs x
      have hpx : p x = 0 := by
        by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma pmf_toMeasure_ac_count {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) : p.toMeasure ≪ Measure.count := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hs_empty : s = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h1 : (1 : ℝ≥0∞) ≤ Measure.count s := by
      simpa [Measure.count_singleton] using
        (measure_mono (μ := (Measure.count : Measure X)) (Set.singleton_subset_iff.mpr hx))
    rw [hs] at h1; exact absurd h1 (by norm_num)
  simp [hs_empty]

private lemma pmf_rnDeriv_count_toReal {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite X] (p : PMF X) (x : X) :
    (p.toMeasure.rnDeriv Measure.count x).toReal = (p x).toReal := by
  have h := Measure.setLIntegral_rnDeriv (pmf_toMeasure_ac_count p) ({x} : Set X)
  rw [lintegral_singleton, Measure.count_singleton, mul_one,
    p.toMeasure_apply_singleton x (measurableSet_singleton x)] at h
  exact congrArg ENNReal.toReal h

/-- Self-divergence vanishes whenever `f 1 = 0`. -/
@[simp]
theorem pmfCsiszarFDiv_self {X : Type*} {f : ℝ → ℝ} (hf1 : f 1 = 0) (p : PMF X) :
    pmfCsiszarFDiv f p p = 0 := by
  let _ : MeasurableSpace X := ⊤
  rw [pmfCsiszarFDiv_def]; exact csiszarFDiv_self hf1 p.toMeasure

/-- Specialization of `pmfCsiszarFDiv` to $f(t) = t \log t$ gives `pmfKL`. -/
theorem pmfCsiszarFDiv_mul_log_eq_pmfKL {X : Type*} (p q : PMF X) :
    pmfCsiszarFDiv (fun t ↦ t * Real.log t) p q = pmfKL p q := by
  let _ : MeasurableSpace X := ⊤
  rw [pmfCsiszarFDiv_def, pmfKL_def]; exact csiszarFDiv_mul_log p.toMeasure q.toMeasure

/-- Specialization of `pmfCsiszarFDiv` to $f(t) = (t - 1)^2$ gives `pmfChiSq`. -/
theorem pmfCsiszarFDiv_sub_one_sq_eq_pmfChiSq {X : Type*} (p q : PMF X) :
    pmfCsiszarFDiv (fun t ↦ (t - 1) ^ 2) p q = pmfChiSq p q := by
  let _ : MeasurableSpace X := ⊤
  rw [pmfCsiszarFDiv_def, pmfChiSq_def]; exact csiszarFDiv_sub_one_sq p.toMeasure q.toMeasure

/-- Specialization of `pmfCsiszarFDiv` to $f(t) = |t - 1| / 2$ gives `pmfTV`. -/
theorem pmfCsiszarFDiv_abs_sub_one_div_two_eq_pmfTV {X : Type*} (p q : PMF X) :
    pmfCsiszarFDiv (fun t ↦ |t - 1| / 2) p q = pmfTV p q := by
  let _ : MeasurableSpace X := ⊤
  rw [pmfCsiszarFDiv_def, pmfTV_def]; exact csiszarFDiv_abs_sub_one_div_two p.toMeasure q.toMeasure

/-- Perspective-sum representation of `pmfCsiszarFDiv` on a finite alphabet. -/
theorem pmfCsiszarFDiv_eq_sum_perspective {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (p q : PMF X) :
    pmfCsiszarFDiv f p q = ∑ x : X, csiszarPerspective f (p x).toReal (q x).toReal := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [pmfCsiszarFDiv_def,
    csiszarFDiv_eq_lintegral_of_ac hf (pmf_toMeasure_ac_count p) (pmf_toMeasure_ac_count q),
    lintegral_count, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [pmf_rnDeriv_count_toReal p x, pmf_rnDeriv_count_toReal q x]

/-- Specialization of `pmfCsiszarFDiv` to $f(t) = (\sqrt{t} - 1)^2$ gives the finite squared
Hellinger sum. -/
theorem pmfCsiszarFDiv_sqrt_sub_one_sq {X : Type*} [Fintype X] (p q : PMF X) :
    pmfCsiszarFDiv (fun t ↦ (Real.sqrt t - 1) ^ 2) p q =
      ENNReal.ofReal (∑ x : X, (Real.sqrt (p x).toReal - Real.sqrt (q x).toReal) ^ 2) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [pmfCsiszarFDiv_def, csiszarFDiv_sqrt_sub_one_sq p.toMeasure q.toMeasure,
    hellingerSq_eq_integral_of_ac (pmf_toMeasure_ac_count p) (pmf_toMeasure_ac_count q)]
  congr 1
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmf_rnDeriv_count_toReal p x, pmf_rnDeriv_count_toReal q x, measureReal_def,
    Measure.count_singleton, ENNReal.toReal_one, one_smul]

private lemma fDivSubgrad_abs_sub_one_div_two :
    fDivSubgrad (fun t : ℝ ↦ |t - 1| / 2) = -(1 / 2 : ℝ) := by
  rw [fDivSubgrad_def]
  have himg : ((fun t : ℝ ↦ (|(1 : ℝ) - 1| / 2 - |t - 1| / 2) / (1 - t)) '' Set.Ioo (0 : ℝ) 1) =
      {-(1 / 2 : ℝ)} := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
    rintro ⟨t, ⟨_, ht1⟩, rfl⟩
    rw [sub_self, abs_zero, zero_div, zero_sub, abs_of_neg (sub_neg.mpr ht1)]
    field_simp [(sub_pos.mpr ht1).ne']; ring
  rw [himg, csSup_singleton]

private lemma fDivRecession_abs_sub_one_div_two :
    fDivRecession (fun t : ℝ ↦ |t - 1| / 2) = 1 := by
  rw [fDivRecession_def, fDivSubgrad_abs_sub_one_div_two]
  have hterm : ∀ t : Set.Ioi (1 : ℝ),
      ENNReal.ofReal ((|(t : ℝ) - 1| / 2 - -(1 / 2 : ℝ) * ((t : ℝ) - 1)) / ((t : ℝ) - 1)) = 1 := by
    rintro ⟨t, ht⟩
    rw [abs_of_pos (sub_pos.mpr ht),
      show ((t - 1) / 2 - -(1 / 2 : ℝ) * (t - 1)) / (t - 1) = 1 by
        field_simp [(sub_pos.mpr ht).ne']; ring,
      ENNReal.ofReal_one]
  simp_rw [hterm]
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, by norm_num⟩⟩
  exact ciSup_const

private lemma csiszarPerspective_abs_sub_one_div_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    csiszarPerspective (fun t : ℝ ↦ |t - 1| / 2) u v =
      ENNReal.ofReal ((|u - v| + (u - v)) / 2) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [csiszarPerspective_of_nonpos _ u le_rfl, fDivRecession_abs_sub_one_div_two, mul_one,
      sub_zero, abs_of_nonneg hu]; congr 1; ring
  · rw [csiszarPerspective_of_pos _ u hv_pos, fDivIntegrand_def, fDivSubgrad_abs_sub_one_div_two]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [zero_div, fDivShifted_of_nonpos _ _ le_rfl]
      have hzero : ∀ s : Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (|(s : ℝ) - 1| / 2 - -(1 / 2 : ℝ) * ((s : ℝ) - 1)) = 0 := by
        rintro ⟨s, _, hs1⟩
        rw [abs_of_neg (sub_neg.mpr hs1),
          show -(s - 1) / 2 - -(1 / 2 : ℝ) * (s - 1) = 0 by ring, ENNReal.ofReal_zero]
      have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
      rw [show (⨆ s : Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (|(s : ℝ) - 1| / 2 - -(1 / 2 : ℝ) * ((s : ℝ) - 1))) = 0 by
          simp_rw [hzero]; exact ciSup_const, mul_zero]
      rw [zero_sub, abs_neg, abs_of_pos hv_pos, show (v + -v) / 2 = 0 by ring, ENNReal.ofReal_zero]
    · rw [fDivShifted_of_pos _ _ (div_pos hu_pos hv_pos), ← ENNReal.ofReal_mul hv_pos.le]
      congr 1
      have h1 : v * |u / v - 1| = |u - v| := by
        rw [show u / v - 1 = (u - v) / v by field_simp [hv_pos.ne'], abs_div, abs_of_pos hv_pos,
          mul_div_cancel₀ _ hv_pos.ne']
      have h2 : v * (u / v - 1) = u - v := by field_simp [hv_pos.ne']
      linarith

/-- Finite $\ell_1$ formula for total variation distance on `PMF X`. -/
theorem pmfTV_eq_ofReal_sum {X : Type*} [Fintype X] (p q : PMF X) :
    pmfTV p q = ENNReal.ofReal ((1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal|) := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ |t - 1| / 2) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [show a * x + b * y - 1 = a * (x - 1) + b * (y - 1) by linear_combination hab]
    have h := (abs_add_le (a * (x - 1)) (b * (y - 1))).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith
  rw [← pmfCsiszarFDiv_abs_sub_one_div_two_eq_pmfTV, pmfCsiszarFDiv_eq_sum_perspective hcvx]
  simp_rw [csiszarPerspective_abs_sub_one_div_two ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by linarith [neg_abs_le ((p x).toReal -
    (q x).toReal)]]
  congr 1
  have hsub : ∑ x : X, ((p x).toReal - (q x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one p, PMF.sum_toReal_eq_one q, sub_self]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsub, add_zero]; ring

/-- Finite-sum representation of `pmfCsiszarFDiv` under support dominance
`p.support ⊆ q.support`. -/
theorem pmfCsiszarFDiv_eq_ofReal_sum_of_support {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    pmfCsiszarFDiv f p q =
      ENNReal.ofReal
        (∑ x : X, if q x = 0 then 0 else (q x).toReal * f ((p x).toReal / (q x).toReal)) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [pmfCsiszarFDiv_def, csiszarFDiv_of_ac f ((pmf_ac_iff_support_subset p q).2 hsupp),
    ← pmfFDiv_def, pmfFDiv_eq_ofReal_sum hf hf1 hcont0 hsupp]

/-- Finiteness of `pmfCsiszarFDiv` under support dominance and right-continuity at `0`. -/
theorem pmfCsiszarFDiv_ne_top_of_support {X : Type*} [Finite X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    pmfCsiszarFDiv f p q ≠ ⊤ := by
  have : Fintype X := Fintype.ofFinite X
  rw [pmfCsiszarFDiv_eq_ofReal_sum_of_support hf hf1 hcont0 hsupp]
  exact ENNReal.ofReal_ne_top

/-- Finiteness of `pmfCsiszarFDiv` when the second argument is strictly positive. -/
theorem pmfCsiszarFDiv_ne_top_of_pos {X : Type*} [Finite X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF X} (hq : IsStrictlyPositive q) :
    pmfCsiszarFDiv f p q ≠ ⊤ :=
  pmfCsiszarFDiv_ne_top_of_support hf hf1 hcont0 fun x _ ↦ (q.mem_support_iff x).2 (hq.ne_zero x)

/-- Real finite-sum formula for `pmfCsiszarFDiv` when the second argument is strictly positive. -/
theorem toReal_pmfCsiszarFDiv_of_pos {X : Type*} [Fintype X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF X} (hq : IsStrictlyPositive q) :
    (pmfCsiszarFDiv f p q).toReal =
      ∑ x : X, (q x).toReal * f ((p x).toReal / (q x).toReal) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hsupp : p.support ⊆ q.support := fun x _ ↦ (q.mem_support_iff x).2 (hq.ne_zero x)
  rw [pmfCsiszarFDiv_def, csiszarFDiv_of_ac f ((pmf_ac_iff_support_subset p q).2 hsupp),
    ← pmfFDiv_def, toReal_pmfFDiv_eq_sum hf hf1 hcont0 hsupp]
  exact Finset.sum_congr rfl fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hq.ne_zero x)

end CsiszarFDivAPI

/-! ### Section 2: Joint convexity of `pmfCsiszarFDiv` and global Bregman non-negativity -/

section ConvexityAndBregman

private lemma csiszarPerspective_add_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    csiszarPerspective f (u₀ + u₁) (v₀ + v₁) ≤
      csiszarPerspective f u₀ v₀ + csiszarPerspective f u₁ v₁ := by
  let Φ : ℝ → ℝ → {q : ℚ // (0 : ℝ) < q} → ℝ≥0∞ := fun u v q ↦
    ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) q * u +
      (f q - fDivSubgrad f * ((q : ℝ) - 1) - fDivRightSlope f (fDivSubgrad f) q * q) * v))
  rw [csiszarPerspective_eq_iSup_affine hf hf1 (add_nonneg hu₀ hu₁) (add_nonneg hv₀ hv₁),
    csiszarPerspective_eq_iSup_affine hf hf1 hu₀ hv₀,
    csiszarPerspective_eq_iSup_affine hf hf1 hu₁ hv₁]
  refine iSup_le fun q ↦ ?_
  set α := fDivRightSlope f (fDivSubgrad f) q
  set β := f q - fDivSubgrad f * ((q : ℝ) - 1) - α * q
  have hmax : max 0 (α * (u₀ + u₁) + β * (v₀ + v₁)) ≤
      max 0 (α * u₀ + β * v₀) + max 0 (α * u₁ + β * v₁) := by
    rw [show α * (u₀ + u₁) + β * (v₀ + v₁) = (α * u₀ + β * v₀) + (α * u₁ + β * v₁) by ring]
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  calc Φ (u₀ + u₁) (v₀ + v₁) q
      ≤ ENNReal.ofReal (max 0 (α * u₀ + β * v₀) + max 0 (α * u₁ + β * v₁)) :=
        ENNReal.ofReal_le_ofReal hmax
    _ = Φ u₀ v₀ q + Φ u₁ v₁ q := ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)
    _ ≤ (⨆ r, Φ u₀ v₀ r) + (⨆ r, Φ u₁ v₁ r) :=
      add_le_add (le_iSup (Φ u₀ v₀) q) (le_iSup (Φ u₁ v₁) q)

private lemma toReal_mix_apply {X : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p₀ p₁ : PMF X) (x : X) :
    (p₀.mix hab p₁ x).toReal = (a : ℝ) * (p₀ x).toReal + (b : ℝ) * (p₁ x).toReal := by
  rw [PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₀.apply_ne_top x))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top x)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- **Joint convexity of Csiszár $f$-divergence** on finite alphabets (Csiszár Lemma 4.1). -/
theorem pmfCsiszarFDiv_mix_le {X : Type*} [Finite X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {a b : ℝ≥0} (hab : a + b = 1)
    (p₀ p₁ q₀ q₁ : PMF X) :
    pmfCsiszarFDiv f (p₀.mix hab p₁) (q₀.mix hab q₁) ≤
      (a : ℝ≥0∞) * pmfCsiszarFDiv f p₀ q₀ + (b : ℝ≥0∞) * pmfCsiszarFDiv f p₁ q₁ := by
  have : Fintype X := Fintype.ofFinite X
  rw [pmfCsiszarFDiv_eq_sum_perspective hf, pmfCsiszarFDiv_eq_sum_perspective hf,
    pmfCsiszarFDiv_eq_sum_perspective hf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [toReal_mix_apply, toReal_mix_apply]
  have ha : (0 : ℝ) ≤ (a : ℝ) := a.coe_nonneg
  have hb : (0 : ℝ) ≤ (b : ℝ) := b.coe_nonneg
  calc csiszarPerspective f ((a : ℝ) * (p₀ x).toReal + (b : ℝ) * (p₁ x).toReal)
        ((a : ℝ) * (q₀ x).toReal + (b : ℝ) * (q₁ x).toReal)
      ≤ csiszarPerspective f ((a : ℝ) * (p₀ x).toReal) ((a : ℝ) * (q₀ x).toReal) +
          csiszarPerspective f ((b : ℝ) * (p₁ x).toReal) ((b : ℝ) * (q₁ x).toReal) :=
        csiszarPerspective_add_le hf hf1
          (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg)
          (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg)
    _ = (a : ℝ≥0∞) * csiszarPerspective f (p₀ x).toReal (q₀ x).toReal +
          (b : ℝ≥0∞) * csiszarPerspective f (p₁ x).toReal (q₁ x).toReal := by
        rw [csiszarPerspective_smul f ha, csiszarPerspective_smul f hb,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- Convexity of `pmfCsiszarFDiv` in its second argument. -/
theorem pmfCsiszarFDiv_mix_right_le {X : Type*} [Finite X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {a b : ℝ≥0} (hab : a + b = 1)
    (p q₀ q₁ : PMF X) :
    pmfCsiszarFDiv f p (q₀.mix hab q₁) ≤
      (a : ℝ≥0∞) * pmfCsiszarFDiv f p q₀ + (b : ℝ≥0∞) * pmfCsiszarFDiv f p q₁ := by
  have hmix : p.mix hab p = p := by
    ext x; rw [PMF.mix_apply, ← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  simpa only [hmix] using pmfCsiszarFDiv_mix_le hf hf1 hab p p q₀ q₁

/-- Subgradient verification for the KL generator $f(t) = t \log t$. -/
theorem isGeneratorSubgrad_kl :
    IsGeneratorSubgrad (fun t ↦ t * Real.log t) (fun t ↦ Real.log t + 1) := by
  rw [isGeneratorSubgrad_iff]
  intro u hu v hv
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hu.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hu.ne', mul_one] at hmul
  linarith

/-- Subgradient verification for the Pearson $\chi^2$ generator $f(t) = (t - 1)^2$. -/
theorem isGeneratorSubgrad_chiSq :
    IsGeneratorSubgrad (fun t ↦ (t - 1) ^ 2) (fun t ↦ 2 * (t - 1)) := by
  rw [isGeneratorSubgrad_iff]
  intro u _ v _; nlinarith [sq_nonneg (u - v)]

/-- Any generator admitting a global subgradient on $(0, \infty)$ is convex on $(0, \infty)$. -/
theorem convexOn_Ioi_of_isGeneratorSubgrad {f df : ℝ → ℝ} (hsub : IsGeneratorSubgrad f df) :
    ConvexOn ℝ (Set.Ioi 0) f := by
  rw [isGeneratorSubgrad_iff] at hsub
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy; simp only [smul_eq_mul]
  have hz : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  set z := a * x + b * y
  have hadd := add_le_add (mul_le_mul_of_nonneg_left (hsub x hx z hz) ha)
    (mul_le_mul_of_nonneg_left (hsub y hy z hz) hb)
  have hcancel : a * (f z + df z * (x - z)) + b * (f z + df z * (y - z)) = f z := by
    linear_combination (f z - df z * z) * hab
  linarith

/-- Conjugate gradient identity
$D_f(p \Vert v) - \sum_{\hat{x}} v(\hat{x}) g(p, v, \hat{x}) = \sum_{\hat{x}} p(\hat{x})
\partial f(p(\hat{x}) / v(\hat{x}))$ for strictly positive `v`. -/
theorem fDivergence_sub_sum_perceptionGradTerm {X : Type*} [Fintype X] {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p v : PMF X) (hv : IsStrictlyPositive v) :
    (pmfCsiszarFDiv f p v).toReal -
        ∑ xh : X, (v xh).toReal * perceptionGradTerm f df p v xh =
      ∑ xh : X, (p xh).toReal * df ((p xh).toReal / (v xh).toReal) := by
  rw [toReal_pmfCsiszarFDiv_of_pos hf hf1 hcont0 hv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun xh _ ↦ ?_
  rw [perceptionGradTerm_def]
  field_simp [hv.toReal_ne_zero xh]; ring

/-- Rewritten Bregman divergence identity for strictly positive `v`. -/
theorem fBregmanDiv_eq_fDivergence_sub {X : Type*} [Fintype X] {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p q v : PMF X) (hv : IsStrictlyPositive v) :
    fBregmanDiv f df p q v =
      (pmfCsiszarFDiv f p q).toReal -
        ∑ xh : X, (q xh).toReal * perceptionGradTerm f df p v xh -
        ∑ xh : X, (p xh).toReal * df ((p xh).toReal / (v xh).toReal) := by
  rw [fBregmanDiv_def, ← fDivergence_sub_sum_perceptionGradTerm hf hf1 hcont0 p v hv]
  have hsplit : ∑ xh : X, ((q xh).toReal - (v xh).toReal) * perceptionGradTerm f df p v xh =
      ∑ xh : X, (q xh).toReal * perceptionGradTerm f df p v xh -
        ∑ xh : X, (v xh).toReal * perceptionGradTerm f df p v xh := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma ofReal_subgrad_le_fDivRecession {f df : ℝ → ℝ} (hsub : IsGeneratorSubgrad f df)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (df r - fDivSubgrad f) ≤ fDivRecession f := by
  rw [isGeneratorSubgrad_iff] at hsub
  set a := fDivSubgrad f
  rcases eq_or_ne (fDivRecession f) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hfin]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c := |f r + df r * (1 - r)|
  set t := 1 + (c + 1) / ε
  have ht1 : 1 < t := by have : 0 < (c + 1) / ε := div_pos (by positivity) hε; linarith
  have htm1 : 0 < t - 1 := sub_pos.mpr ht1
  have hrec_le : (f t - a * (t - 1)) / (t - 1) ≤ (fDivRecession f).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 (by
      rw [fDivRecession_def]
      exact le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ ENNReal.ofReal ((f s - a * (s - 1)) / (s - 1)))
        ⟨t, ht1⟩)
  have hdiv_ge : -ε ≤ (f r + df r * (1 - r)) / (t - 1) := by
    rw [show t - 1 = (c + 1) / ε by simp [t], le_div_iff₀ (div_pos (by positivity) hε),
      show -ε * ((c + 1) / ε) = -(c + 1) by field_simp [hε.ne']]
    linarith [neg_abs_le (f r + df r * (1 - r))]
  have hfrac : df r - a + (f r + df r * (1 - r)) / (t - 1) ≤ (f t - a * (t - 1)) / (t - 1) := by
    rw [le_div_iff₀ htm1,
      show (df r - a + (f r + df r * (1 - r)) / (t - 1)) * (t - 1) =
        (df r - a) * (t - 1) + (f r + df r * (1 - r)) by field_simp [htm1.ne']]
    linarith [hsub t (by linarith) r hr]
  linarith

/-- **Global Bregman non-negativity** without assuming strict positivity of `q`, valid whenever
`pmfCsiszarFDiv f p q ≠ ⊤`. -/
theorem fBregmanDiv_nonneg {X : Type*} [Fintype X] {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p q v : PMF X) (hp : IsStrictlyPositive p) (hv : IsStrictlyPositive v)
    (hfin : pmfCsiszarFDiv f p q ≠ ⊤) :
    0 ≤ fBregmanDiv f df p q v := by
  have hf : ConvexOn ℝ (Set.Ioi 0) f := convexOn_Ioi_of_isGeneratorSubgrad hsub
  rw [fBregmanDiv_eq_fDivergence_sub hf hf1 hcont0 p q v hv]
  have hpersp := pmfCsiszarFDiv_eq_sum_perspective hf p q
  have hterm_ne_top : ∀ x : X, csiszarPerspective f (p x).toReal (q x).toReal ≠ ⊤ := by
    intro x htop; apply hfin; rw [hpersp]
    exact eq_top_iff.mpr (htop ▸ Finset.single_le_sum
      (f := fun y ↦ csiszarPerspective f (p y).toReal (q y).toReal)
      (fun _ _ ↦ bot_le) (Finset.mem_univ x))
  have hdiv_toReal : (pmfCsiszarFDiv f p q).toReal =
      ∑ x : X, (csiszarPerspective f (p x).toReal (q x).toReal).toReal := by
    rw [hpersp, ENNReal.toReal_sum fun x _ ↦ hterm_ne_top x]
  set a := fDivSubgrad f
  have hshift_zero : ∑ x : X, a * ((p x).toReal - (q x).toReal) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one p,
      PMF.sum_toReal_eq_one q, sub_self, mul_zero]
  suffices hle :
      ∑ x : X, ((q x).toReal * perceptionGradTerm f df p v x +
          (p x).toReal * df ((p x).toReal / (v x).toReal) - a * ((p x).toReal - (q x).toReal)) ≤
        ∑ x : X, (csiszarPerspective f (p x).toReal (q x).toReal).toReal by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift_zero, sub_zero] at hle; linarith
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hpx : 0 < (p x).toReal := hp.toReal_pos x
  set r := (p x).toReal / (v x).toReal
  have hr : 0 < r := div_pos hpx (hv.toReal_pos x)
  by_cases hqx : q x = 0
  · have hq0 : (q x).toReal = 0 := by simp [hqx]
    rw [hq0, zero_mul, zero_add, sub_zero, csiszarPerspective_of_nonpos f _ le_rfl]
    have hrec_ne_top : fDivRecession f ≠ ⊤ := by
      intro htop; apply hterm_ne_top x
      rw [csiszarPerspective_of_nonpos f _ (by rw [hq0]), htop,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpx).ne']
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpx.le]
    have hle_rec := (ENNReal.ofReal_le_iff_le_toReal hrec_ne_top).1
      (ofReal_subgrad_le_fDivRecession hsub hr)
    linarith [mul_le_mul_of_nonneg_left hle_rec hpx.le]
  · have hqpos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    set u := (p x).toReal / (q x).toReal
    have hu : 0 < u := div_pos hpx hqpos
    rw [csiszarPerspective_of_pos f _ hqpos, fDivIntegrand_def, fDivShifted_of_pos f a hu,
      ← ENNReal.ofReal_mul hqpos.le,
      ENNReal.toReal_ofReal (mul_nonneg hqpos.le (sub_nonneg.mpr (fDivSubgrad_spec hf hf1 hu))),
      perceptionGradTerm_def]
    have hmul := mul_le_mul_of_nonneg_left
      ((isGeneratorSubgrad_iff f df).mp hsub u hu r hr) hqpos.le
    have hpu : (q x).toReal * u = (p x).toReal := mul_div_cancel₀ _ hqpos.ne'
    have h1 : (q x).toReal * (f u - a * (u - 1)) =
        (q x).toReal * f u - a * ((p x).toReal - (q x).toReal) := by linear_combination -a * hpu
    have h2 : (q x).toReal * (f r + df r * (u - r)) =
        (q x).toReal * (f r - r * df r) + (p x).toReal * df r := by linear_combination df r * hpu
    linarith

/-- Global subgradient lower bound for `pmfCsiszarFDiv` at a strictly positive reference `v`. -/
theorem fDivergence_subgrad_le {X : Type*} [Fintype X] {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p q v : PMF X) (hp : IsStrictlyPositive p) (hv : IsStrictlyPositive v)
    (hfin : pmfCsiszarFDiv f p q ≠ ⊤) :
    (pmfCsiszarFDiv f p v).toReal +
        ∑ xh : X, ((q xh).toReal - (v xh).toReal) * perceptionGradTerm f df p v xh ≤
      (pmfCsiszarFDiv f p q).toReal := by
  have h := fBregmanDiv_nonneg hsub hf1 hcont0 p q v hp hv hfin
  rw [fBregmanDiv_def] at h; linarith

end ConvexityAndBregman

/-! ### Section 3: Channel, mutual information, KL decomposition, and Pinsker's inequality -/

section ChannelAndMutualInfo

/-- The marginal induced by a constant channel `fun _ ↦ q` is `q`. -/
@[simp]
theorem inducedMarginal_constChannel {X Y : Type*} (p : PMF X) (q : PMF Y) :
    inducedMarginal p (fun _ ↦ q) = q := by
  rw [inducedMarginal_def]; exact PMF.bind_const p q

/-- The marginal induced by the identity channel `PMF.pure` is `p`. -/
@[simp]
theorem inducedMarginal_pureChannel {X : Type*} (p : PMF X) :
    inducedMarginal p PMF.pure = p := by
  rw [inducedMarginal_def]; exact PMF.bind_pure p

/-- Induced output marginal is affine in the transition kernel. -/
theorem inducedMarginal_channelMix {X Y : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p : PMF X)
    (Q₀ Q₁ : X → PMF Y) :
    inducedMarginal p (channelMix hab Q₀ Q₁) =
      (inducedMarginal p Q₀).mix hab (inducedMarginal p Q₁) := by
  ext y
  rw [inducedMarginal_def, PMF.bind_apply, PMF.mix_apply, inducedMarginal_def,
    inducedMarginal_def, PMF.bind_apply, PMF.bind_apply]
  have h1 : ∀ x : X, p x * channelMix hab Q₀ Q₁ x y =
      (a : ℝ≥0∞) * (p x * Q₀ x y) + (b : ℝ≥0∞) * (p x * Q₁ x y) := fun x ↦ by
    rw [channelMix_apply, PMF.mix_apply, mul_add]; ring
  simp_rw [h1, tsum_add, ENNReal.tsum_mul_left]

/-- Expected distortion is non-negative when the distortion function is non-negative. -/
theorem expectedDistortion_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X)
    (Q : X → PMF Y) {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ expectedDistortion p Q d := by
  rw [expectedDistortion_def]
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd x y)

/-- Expected distortion is affine in the transition kernel. -/
theorem expectedDistortion_channelMix {X Y : Type*} [Fintype X] [Fintype Y] {a b : ℝ≥0}
    (hab : a + b = 1) (p : PMF X) (Q₀ Q₁ : X → PMF Y) (d : X → Y → ℝ) :
    expectedDistortion p (channelMix hab Q₀ Q₁) d =
      (a : ℝ) * expectedDistortion p Q₀ d + (b : ℝ) * expectedDistortion p Q₁ d := by
  simp only [expectedDistortion_def, channelMix_apply, toReal_mix_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma toReal_inducedMarginal_pos_of_pos {X Y : Type*} [Finite X] {p : PMF X}
    {Q : X → PMF Y} {x : X} {y : Y} (hp : 0 < (p x).toReal) (hQ : 0 < (Q x y).toReal) :
    0 < (inducedMarginal p Q y).toReal := by
  have : Fintype X := Fintype.ofFinite X
  rw [toReal_inducedMarginal_apply]
  exact lt_of_lt_of_le (mul_pos hp hQ)
    (Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (Q x' y).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))

/-- Mutual information is non-negative. -/
theorem mutualInfo_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) (Q : X → PMF Y) :
    0 ≤ mutualInfo p Q := by
  let Pjoint : X × Y → ℝ := fun xy ↦ (p xy.1).toReal * (Q xy.1 xy.2).toReal
  let Pprod : X × Y → ℝ := fun xy ↦ (p xy.1).toReal * (inducedMarginal p Q xy.2).toReal
  have heq : mutualInfo p Q = discreteKLDiv Pjoint Pprod := by
    rw [mutualInfo_def, discreteKLDiv_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Pjoint, Pprod]
    by_cases hp0 : (p x).toReal = 0
    · simp [hp0]
    · rw [mul_div_mul_left _ _ hp0]
  rw [heq]
  refine discreteKLDiv_nonneg
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ ?_ ?_
  · rw [Fintype.sum_prod_type]
    simp_rw [Pjoint, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
  · rw [Fintype.sum_prod_type]
    simp_rw [Pprod, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
  · rintro ⟨x, y⟩ h0
    simp only [Pjoint, Pprod, mul_eq_zero] at h0 ⊢
    rcases h0 with hp0 | hm0
    · exact Or.inl hp0
    · by_contra hne; push Not at hne
      exact (toReal_inducedMarginal_pos_of_pos
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne.1))
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne.2))).ne' hm0

/-- A constant channel has zero mutual information. -/
@[simp]
theorem mutualInfo_constChannel {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) (q : PMF Y) :
    mutualInfo p (fun _ ↦ q) = 0 := by
  rw [mutualInfo_def, inducedMarginal_constChannel]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hq0 : (q y).toReal = 0
  · simp [hq0]
  · simp [div_self hq0]

/-- A deterministic (point-mass) source has zero mutual information with any channel. -/
@[simp]
theorem mutualInfo_pure_source {X Y : Type*} [Fintype X] [Fintype Y] (x₀ : X) (Q : X → PMF Y) :
    mutualInfo (PMF.pure x₀) Q = 0 := by
  rw [mutualInfo_def, inducedMarginal_def, PMF.pure_bind]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hx : x = x₀
  · subst hx
    by_cases hQ0 : (Q x y).toReal = 0
    · simp [hQ0]
    · simp [div_self hQ0]
  · simp [PMF.pure_apply, hx]

/-- Decomposition of joint KL divergence into mutual information plus marginal KL divergence
under support dominance `(inducedMarginal p Q).support ⊆ q.support`. -/
theorem jointKLDivergence_eq_mutualInfo_add_discreteKLDiv_of_dom {X Y : Type*} [Fintype X]
    [Fintype Y] (p : PMF X) (Q : X → PMF Y) (q : PMF Y)
    (hdom : (inducedMarginal p Q).support ⊆ q.support) :
    jointKLDivergence p Q q =
      mutualInfo p Q +
        discreteKLDiv (fun y ↦ (inducedMarginal p Q y).toReal) (fun y ↦ (q y).toReal) := by
  rw [jointKLDivergence_def, mutualInfo_def, discreteKLDiv_eq_sum]
  have hmarg : ∑ y : Y, (inducedMarginal p Q y).toReal *
        Real.log ((inducedMarginal p Q y).toReal / (q y).toReal) =
      ∑ x : X, ∑ y : Y, (p x).toReal * (Q x y).toReal *
        Real.log ((inducedMarginal p Q y).toReal / (q y).toReal) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [toReal_inducedMarginal_apply, Finset.sum_mul]
  rw [hmarg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hp0 : (p x).toReal = 0
  · simp [hp0]
  by_cases hQ0 : (Q x y).toReal = 0
  · simp [hQ0]
  have hm_pos : 0 < (inducedMarginal p Q y).toReal := toReal_inducedMarginal_pos_of_pos
    (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0))
    (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ0))
  have hQ_pos : 0 < (Q x y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ0)
  have hq_ne0 : q y ≠ 0 :=
    (q.mem_support_iff y).1 (hdom (((inducedMarginal p Q).mem_support_iff y).2 fun h ↦ by
      simp [h] at hm_pos))
  have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hq_ne0 (q.apply_ne_top y)
  have hlog : Real.log ((Q x y).toReal / (q y).toReal) =
      Real.log ((Q x y).toReal / (inducedMarginal p Q y).toReal) +
        Real.log ((inducedMarginal p Q y).toReal / (q y).toReal) := by
    rw [← Real.log_mul (div_pos hQ_pos hm_pos).ne' (div_pos hm_pos hq_pos).ne',
      div_mul_div_cancel₀ hm_pos.ne']
  rw [hlog]; ring

/-- Decomposition of joint KL divergence for strictly positive `q`. -/
theorem jointKLDivergence_eq_mutualInfo_add_discreteKLDiv_of_pos {X Y : Type*} [Fintype X]
    [Fintype Y] (p : PMF X) (Q : X → PMF Y) (q : PMF Y) (hq : IsStrictlyPositive q) :
    jointKLDivergence p Q q =
      mutualInfo p Q +
        discreteKLDiv (fun y ↦ (inducedMarginal p Q y).toReal) (fun y ↦ (q y).toReal) :=
  jointKLDivergence_eq_mutualInfo_add_discreteKLDiv_of_dom p Q q fun y _ ↦
    (q.mem_support_iff y).2 (hq.ne_zero y)

private lemma discreteKLDiv_pmf_nonneg {Y : Type*} [Fintype Y] {r q : PMF Y}
    (hdom : r.support ⊆ q.support) :
    0 ≤ discreteKLDiv (fun y ↦ (r y).toReal) (fun y ↦ (q y).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one r) (PMF.sum_toReal_eq_one q) fun y hq0 ↦ by
      have hq_eq0 : q y = 0 := by
        by_contra hne; exact (ENNReal.toReal_pos hne (q.apply_ne_top y)).ne' hq0
      have hr_eq0 : r y = 0 := by
        by_contra hne; exact hdom ((r.mem_support_iff y).2 hne) hq_eq0
      simp [hr_eq0]

private lemma pmfFDiv_mul_log_eq_ofReal_discreteKLDiv {Y : Type*} [Fintype Y] {r q : PMF Y}
    (hdom : r.support ⊆ q.support) :
    pmfFDiv (fun t ↦ t * Real.log t) r q =
      ENNReal.ofReal (discreteKLDiv (fun y ↦ (r y).toReal) (fun y ↦ (q y).toReal)) := by
  have hcont0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 ((0 : ℝ) * Real.log 0)) := by
    simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [pmfFDiv_eq_ofReal_sum (convexOn_Ioi_of_isGeneratorSubgrad isGeneratorSubgrad_kl)
    (by simp) hcont0 hdom, discreteKLDiv_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hqy : q y = 0
  · have hry : r y = 0 := by by_contra hne; exact hdom ((r.mem_support_iff y).2 hne) hqy
    simp [hqy, hry]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqy]
    field_simp [(ENNReal.toReal_pos hqy (q.apply_ne_top y)).ne']

/-- Mutual information is bounded above by the joint KL divergence against any dominating `q`. -/
theorem mutualInfo_le_jointKLDivergence {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X)
    (Q : X → PMF Y) (q : PMF Y) (hdom : (inducedMarginal p Q).support ⊆ q.support) :
    mutualInfo p Q ≤ jointKLDivergence p Q q := by
  rw [jointKLDivergence_eq_mutualInfo_add_discreteKLDiv_of_dom p Q q hdom]
  linarith [discreteKLDiv_pmf_nonneg hdom]

/-- Joint KL divergence attains `mutualInfo p Q` if and only if `q = inducedMarginal p Q`. -/
theorem jointKLDivergence_eq_mutualInfo_iff {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X)
    (Q : X → PMF Y) (q : PMF Y) (hdom : (inducedMarginal p Q).support ⊆ q.support) :
    jointKLDivergence p Q q = mutualInfo p Q ↔ q = inducedMarginal p Q := by
  rw [jointKLDivergence_eq_mutualInfo_add_discreteKLDiv_of_dom p Q q hdom, add_eq_left]
  have hnn := discreteKLDiv_pmf_nonneg hdom
  have hiff : discreteKLDiv (fun y ↦ (inducedMarginal p Q y).toReal) (fun y ↦ (q y).toReal) = 0 ↔
      ENNReal.ofReal
        (discreteKLDiv (fun y ↦ (inducedMarginal p Q y).toReal) (fun y ↦ (q y).toReal)) = 0 := by
    rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hnn⟩
  rw [hiff, ← pmfFDiv_mul_log_eq_ofReal_discreteKLDiv hdom,
    pmfFDiv_eq_zero_iff (convexOn_Ioi_of_isGeneratorSubgrad isGeneratorSubgrad_kl) (by simp)
      hasStrictSupportingLineAtOne_mul_log, eq_comm]

private lemma log_sum_ineq {ι : Type*} (s : Finset ι) {u v : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) (hsupp : ∀ i ∈ s, v i = 0 → u i = 0) :
    (∑ i ∈ s, u i) * Real.log ((∑ i ∈ s, u i) / (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, u i * Real.log (u i / v i) := by
  set U := ∑ i ∈ s, u i
  set V := ∑ i ∈ s, v i
  rcases eq_or_lt_of_le (show 0 ≤ U from Finset.sum_nonneg hu) with hU0 | hU_pos
  · have hui0 := (Finset.sum_eq_zero_iff_of_nonneg hu).mp hU0.symm
    rw [← hU0, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i hi ↦ by rw [hui0 i hi, zero_mul]).symm
  · have hV_pos : 0 < V := by
      by_contra hVle
      have hvi0 := (Finset.sum_eq_zero_iff_of_nonneg hv).mp
        (le_antisymm (not_lt.mp hVle) (Finset.sum_nonneg hv))
      exact hU_pos.ne' (Finset.sum_eq_zero fun i hi ↦ hsupp i hi (hvi0 i hi))
    have hterm : ∀ i ∈ s,
        u i - (U / V) * v i ≤ u i * Real.log (u i / v i) - u i * Real.log (U / V) := by
      intro i hi
      rcases eq_or_lt_of_le (hu i hi) with hui0 | hui_pos
      · rw [← hui0, zero_mul, zero_mul, sub_self, zero_sub]
        linarith [mul_nonneg (div_pos hU_pos hV_pos).le (hv i hi)]
      · have hvi_pos : 0 < v i := lt_of_le_of_ne (hv i hi) fun h0 ↦ hui_pos.ne' (hsupp i hi h0.symm)
        have hmul := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (mul_pos hU_pos hvi_pos) (mul_pos hV_pos hui_pos)))
          hui_pos.le
        have hlog_eq : Real.log ((U * v i) / (V * u i)) =
            Real.log (U / V) - Real.log (u i / v i) := by
          rw [Real.log_div (mul_pos hU_pos hvi_pos).ne' (mul_pos hV_pos hui_pos).ne',
            Real.log_mul hU_pos.ne' hvi_pos.ne', Real.log_mul hV_pos.ne' hui_pos.ne',
            Real.log_div hU_pos.ne' hV_pos.ne', Real.log_div hui_pos.ne' hvi_pos.ne']; ring
        have hrhs : u i * ((U * v i) / (V * u i) - 1) = (U / V) * v i - u i := by
          field_simp [hV_pos.ne', hui_pos.ne']
        rw [hlog_eq, hrhs] at hmul; linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    have hcancel : U - (U / V) * V = 0 := by field_simp [hV_pos.ne']; ring
    linarith

/-- Convexity of mutual information in the transition kernel `Q` (via the log-sum inequality). -/
theorem mutualInfo_channelMix_le {X Y : Type*} [Fintype X] [Fintype Y] {a b : ℝ≥0}
    (hab : a + b = 1) (p : PMF X) (Q₀ Q₁ : X → PMF Y) :
    mutualInfo p (channelMix hab Q₀ Q₁) ≤
      (a : ℝ) * mutualInfo p Q₀ + (b : ℝ) * mutualInfo p Q₁ := by
  simp only [mutualInfo_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hp0 : (p x).toReal = 0
  · simp [hp0]
  have hp_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
  let u : Bool → ℝ := fun c ↦ if c then (a : ℝ) * (p x).toReal * (Q₀ x y).toReal
    else (b : ℝ) * (p x).toReal * (Q₁ x y).toReal
  let v : Bool → ℝ := fun c ↦ if c then (a : ℝ) * (p x).toReal * (inducedMarginal p Q₀ y).toReal
    else (b : ℝ) * (p x).toReal * (inducedMarginal p Q₁ y).toReal
  have hls := log_sum_ineq (Finset.univ : Finset Bool) (u := u) (v := v)
    (fun c _ ↦ by
      cases c <;> exact mul_nonneg (mul_nonneg (by positivity) hp_pos.le) ENNReal.toReal_nonneg)
    (fun c _ ↦ by
      cases c <;> exact mul_nonneg (mul_nonneg (by positivity) hp_pos.le) ENNReal.toReal_nonneg)
    (fun c _ hv0 ↦ by
      cases c <;> simp only [u, v, ↓reduceIte, Bool.false_eq_true, mul_eq_zero] at hv0 ⊢
      · rcases hv0 with (hb0 | hp0') | hm0
        · exact Or.inl (Or.inl hb0)
        · exact Or.inl (Or.inr hp0')
        · refine Or.inr ?_; by_contra hQ1
          exact (toReal_inducedMarginal_pos_of_pos hp_pos
            (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ1))).ne' hm0
      · rcases hv0 with (ha0 | hp0') | hm0
        · exact Or.inl (Or.inl ha0)
        · exact Or.inl (Or.inr hp0')
        · refine Or.inr ?_; by_contra hQ0
          exact (toReal_inducedMarginal_pos_of_pos hp_pos
            (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ0))).ne' hm0)
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hls
  simp only [u, v, ↓reduceIte, Bool.false_eq_true] at hls
  have hu_sum : (a : ℝ) * (p x).toReal * (Q₀ x y).toReal +
      (b : ℝ) * (p x).toReal * (Q₁ x y).toReal =
      (p x).toReal * (channelMix hab Q₀ Q₁ x y).toReal := by
    rw [channelMix_apply, toReal_mix_apply]; ring
  have hv_sum : (a : ℝ) * (p x).toReal * (inducedMarginal p Q₀ y).toReal +
      (b : ℝ) * (p x).toReal * (inducedMarginal p Q₁ y).toReal =
      (p x).toReal * (inducedMarginal p (channelMix hab Q₀ Q₁) y).toReal := by
    rw [inducedMarginal_channelMix, toReal_mix_apply]; ring
  rw [hu_sum, hv_sum, mul_div_mul_left _ _ hp_pos.ne'] at hls
  have hscale : ∀ (c : ℝ) (Q : X → PMF Y),
      c * (p x).toReal * (Q x y).toReal *
        Real.log (c * (p x).toReal * (Q x y).toReal /
          (c * (p x).toReal * (inducedMarginal p Q y).toReal)) =
      c * ((p x).toReal * (Q x y).toReal *
        Real.log ((Q x y).toReal / (inducedMarginal p Q y).toReal)) := fun c Q ↦ by
    by_cases hc : c = 0
    · simp [hc]
    · rw [mul_div_mul_left _ _ (mul_ne_zero hc hp_pos.ne')]; ring
  rw [hscale (a : ℝ) Q₀, hscale (b : ℝ) Q₁] at hls
  linarith

/-- KL data-processing inequality: divergence between induced output marginals is bounded by the
source-weighted average row divergence. -/
theorem discreteKLDiv_inducedMarginal_le_sum_row {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (Q₀ Q₁ : X → PMF Y) (hsupp : ∀ x : X, (Q₀ x).support ⊆ (Q₁ x).support) :
    discreteKLDiv (fun y ↦ (inducedMarginal p Q₀ y).toReal)
        (fun y ↦ (inducedMarginal p Q₁ y).toReal) ≤
      ∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (Q₀ x y).toReal) (fun y ↦ (Q₁ x y).toReal) := by
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hls := log_sum_ineq (Finset.univ : Finset X)
    (u := fun x ↦ (p x).toReal * (Q₀ x y).toReal)
    (v := fun x ↦ (p x).toReal * (Q₁ x y).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun x _ hv0 ↦ by
      rcases mul_eq_zero.mp hv0 with hp0 | hQ10
      · exact mul_eq_zero.mpr (Or.inl hp0)
      · refine mul_eq_zero.mpr (Or.inr ?_)
        have hQ1_eq0 : Q₁ x y = 0 := by
          by_contra hne; exact (ENNReal.toReal_pos hne ((Q₁ x).apply_ne_top y)).ne' hQ10
        have hQ0_eq0 : Q₀ x y = 0 := by
          by_contra hne; exact hsupp x (((Q₀ x).mem_support_iff y).2 hne) hQ1_eq0
        simp [hQ0_eq0])
  rw [← toReal_inducedMarginal_apply p Q₀ y, ← toReal_inducedMarginal_apply p Q₁ y] at hls
  refine hls.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  by_cases hp0 : (p x).toReal = 0
  · simp [hp0]
  · rw [mul_div_mul_left _ _ hp0]; ring

/-- Pinsker's inequality for finite probability mass functions:
$\|p - q\|_1^2 \le 2 D_{\mathrm{KL}}(p \Vert q)$. -/
theorem l1_sq_le_two_mul_discreteKLDiv {X : Type*} [Fintype X] {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    (∑ x : X, |(p x).toReal - (q x).toReal|) ^ 2 ≤
      2 * discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hpinsker : etvDist p.toMeasure q.toMeasure ^ 2 ≤ 2 * klDiv p.toMeasure q.toMeasure :=
    TauCeti.etvDist_sq_le_two_mul_klDiv
  have hetv : etvDist p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ x : X, |(p x).toReal - (q x).toReal|) := by
    have htv := pmfTV_eq_ofReal_sum p q
    rw [pmfTV_def] at htv
    rw [← show (2 : ℝ≥0∞) * (etvDist p.toMeasure q.toMeasure / 2) =
        etvDist p.toMeasure q.toMeasure by
          rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)],
      htv, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hkl : klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) := by
    rw [← pmfFDiv_mul_log_eq_klDiv p q, pmfFDiv_mul_log_eq_ofReal_discreteKLDiv hsupp]
  have h2nn : 0 ≤ 2 * discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) :=
    mul_nonneg (by norm_num) (discreteKLDiv_pmf_nonneg hsupp)
  rw [hetv, hkl, sq, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff h2nn] at hpinsker
  linarith [sq (∑ x : X, |(p x).toReal - (q x).toReal|)]

end ChannelAndMutualInfo

/-! ### Section 4: Remark 1 convexity and interior right-continuity of `rdpf` -/

section RDPFConvexityAndContinuity

/-- Convexity of a divergence functional `D_div p ·` in its second argument. -/
def IsConvexInSecondArg {X : Type*} (D_div : PMF X → PMF X → ℝ≥0∞) (p : PMF X) : Prop :=
  ∀ (q₀ q₁ : PMF X) {a b : ℝ≥0} (hab : a + b = 1),
    D_div p (q₀.mix hab q₁) ≤ (a : ℝ≥0∞) * D_div p q₀ + (b : ℝ≥0∞) * D_div p q₁

theorem isConvexInSecondArg_def {X : Type*} (D_div : PMF X → PMF X → ℝ≥0∞) (p : PMF X) :
    IsConvexInSecondArg D_div p =
      ∀ (q₀ q₁ : PMF X) {a b : ℝ≥0} (hab : a + b = 1),
        D_div p (q₀.mix hab q₁) ≤ (a : ℝ≥0∞) * D_div p q₀ + (b : ℝ≥0∞) * D_div p q₁ := by rfl

@[simp]
theorem isConvexInSecondArg_iff {X : Type*} (D_div : PMF X → PMF X → ℝ≥0∞) (p : PMF X) :
    IsConvexInSecondArg D_div p ↔
      ∀ (q₀ q₁ : PMF X) {a b : ℝ≥0} (hab : a + b = 1),
        D_div p (q₀.mix hab q₁) ≤ (a : ℝ≥0∞) * D_div p q₀ + (b : ℝ≥0∞) * D_div p q₁ := by rfl

/-- Every Csiszár $f$-divergence with `f` convex on $(0, \infty)$ and `f 1 = 0` is convex in its
second argument. -/
theorem pmfCsiszarFDiv_isConvexInSecondArg {X : Type*} [Finite X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (p : PMF X) :
    IsConvexInSecondArg (pmfCsiszarFDiv f) p :=
  fun q₀ q₁ _ _ hab ↦ pmfCsiszarFDiv_mix_right_le hf hf1 hab p q₀ q₁

/-- The image of `mutualInfo p` on any channel set is bounded below by `0`. -/
theorem bddBelow_image_mutualInfo {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X)
    (S : Set (X → PMF Y)) : BddBelow (mutualInfo p '' S) :=
  ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact mutualInfo_nonneg p Q⟩

/-- Any feasible channel upper-bounds `rdpf`. -/
theorem rdpf_le_of_mem_feasibleSet {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} {D P : ℝ} {Q : X → PMF X}
    (hQ : Q ∈ feasibleSet p d D_div D P) :
    rdpf p d D_div D P ≤ mutualInfo p Q := by
  rw [rdpf_def]; exact csInf_le (bddBelow_image_mutualInfo p _) ⟨Q, hQ, rfl⟩

/-- `rdpf` is always non-negative. -/
theorem rdpf_nonneg {X : Type*} [Fintype X] (p : PMF X) (d : X → X → ℝ)
    (D_div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    0 ≤ rdpf p d D_div D P := by
  rw [rdpf_def]; exact Real.sInf_nonneg fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ mutualInfo_nonneg p Q

/-- Monotonicity of the feasible channel set in `(D, P)`. -/
theorem feasibleSet_mono {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} {D₁ D₂ P₁ P₂ : ℝ} (hD : D₁ ≤ D₂) (hP : P₁ ≤ P₂) :
    feasibleSet p d D_div D₁ P₁ ⊆ feasibleSet p d D_div D₂ P₂ := fun Q hQ ↦ by
  rw [mem_feasibleSet_iff] at hQ ⊢
  exact ⟨hQ.1.trans hD, hQ.2.trans (ENNReal.ofReal_le_ofReal hP)⟩

/-- Antitonicity of `rdpf` in `(D, P)` on nonempty feasible sets. -/
theorem rdpf_mono {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} {D₁ D₂ P₁ P₂ : ℝ} (hD : D₁ ≤ D₂) (hP : P₁ ≤ P₂)
    (hne : (feasibleSet p d D_div D₁ P₁).Nonempty) :
    rdpf p d D_div D₂ P₂ ≤ rdpf p d D_div D₁ P₁ := by
  rw [rdpf_def, rdpf_def]
  exact csInf_le_csInf (bddBelow_image_mutualInfo p _) (hne.image _)
    (Set.image_mono (feasibleSet_mono hD hP))

/-- Convex combinations of feasible channels remain feasible when `D_div` is convex in its second
argument and `0 ≤ P₀`, `0 ≤ P₁`. -/
theorem mix_mem_feasibleSet {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} (hconv : IsConvexInSecondArg D_div p)
    {D₀ D₁ P₀ P₁ : ℝ} (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) {a b : ℝ≥0} (hab : a + b = 1)
    {Q₀ Q₁ : X → PMF X} (hQ₀ : Q₀ ∈ feasibleSet p d D_div D₀ P₀)
    (hQ₁ : Q₁ ∈ feasibleSet p d D_div D₁ P₁) :
    channelMix hab Q₀ Q₁ ∈
      feasibleSet p d D_div ((a : ℝ) * D₀ + (b : ℝ) * D₁) ((a : ℝ) * P₀ + (b : ℝ) * P₁) := by
  rw [mem_feasibleSet_iff] at hQ₀ hQ₁ ⊢
  refine ⟨?_, ?_⟩
  · rw [expectedDistortion_channelMix]
    exact add_le_add (mul_le_mul_of_nonneg_left hQ₀.1 a.coe_nonneg)
      (mul_le_mul_of_nonneg_left hQ₁.1 b.coe_nonneg)
  · rw [inducedMarginal_channelMix]
    calc D_div p ((inducedMarginal p Q₀).mix hab (inducedMarginal p Q₁))
        ≤ (a : ℝ≥0∞) * D_div p (inducedMarginal p Q₀) +
            (b : ℝ≥0∞) * D_div p (inducedMarginal p Q₁) := hconv _ _ hab
      _ ≤ (a : ℝ≥0∞) * ENNReal.ofReal P₀ + (b : ℝ≥0∞) * ENNReal.ofReal P₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hQ₀.2 bot_le)
            (mul_le_mul_of_nonneg_left hQ₁.2 bot_le)
      _ = ENNReal.ofReal ((a : ℝ) * P₀ + (b : ℝ) * P₁) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
            ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg hP₀) (mul_nonneg b.coe_nonneg hP₁)]

/-- Pointwise convexity inequality for `rdpf` (Remark 1). -/
theorem rdpf_convex_step {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} (hconv : IsConvexInSecondArg D_div p)
    {D₀ D₁ P₀ P₁ : ℝ} (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁)
    (hne₀ : (feasibleSet p d D_div D₀ P₀).Nonempty)
    (hne₁ : (feasibleSet p d D_div D₁ P₁).Nonempty) {a b : ℝ≥0} (hab : a + b = 1) :
    rdpf p d D_div ((a : ℝ) * D₀ + (b : ℝ) * D₁) ((a : ℝ) * P₀ + (b : ℝ) * P₁) ≤
      (a : ℝ) * rdpf p d D_div D₀ P₀ + (b : ℝ) * rdpf p d D_div D₁ P₁ := by
  have hle : ∀ Q₀ ∈ feasibleSet p d D_div D₀ P₀, ∀ Q₁ ∈ feasibleSet p d D_div D₁ P₁,
      rdpf p d D_div ((a : ℝ) * D₀ + (b : ℝ) * D₁) ((a : ℝ) * P₀ + (b : ℝ) * P₁) ≤
        (a : ℝ) * mutualInfo p Q₀ + (b : ℝ) * mutualInfo p Q₁ := fun Q₀ hQ₀ Q₁ hQ₁ ↦
    (rdpf_le_of_mem_feasibleSet (mix_mem_feasibleSet hconv hP₀ hP₁ hab hQ₀ hQ₁)).trans
      (mutualInfo_channelMix_le hab p Q₀ Q₁)
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rcases eq_or_lt_of_le a.coe_nonneg with ha0 | ha_pos
  · have hb1 : (b : ℝ) = 1 := by linarith
    rw [← ha0, hb1, zero_mul, zero_add, one_mul, zero_mul, zero_add, one_mul,
      zero_mul, zero_add, one_mul]
  rcases eq_or_lt_of_le b.coe_nonneg with hb0 | hb_pos
  · have ha1 : (a : ℝ) = 1 := by linarith
    rw [← hb0, ha1, zero_mul, add_zero, one_mul, zero_mul, add_zero, one_mul,
      zero_mul, add_zero, one_mul]
  have hstep1 : ∀ Q₁ ∈ feasibleSet p d D_div D₁ P₁,
      rdpf p d D_div ((a : ℝ) * D₀ + (b : ℝ) * D₁) ((a : ℝ) * P₀ + (b : ℝ) * P₁) -
          (b : ℝ) * mutualInfo p Q₁ ≤ (a : ℝ) * rdpf p d D_div D₀ P₀ := by
    intro Q₁ hQ₁
    rw [← div_le_iff₀' ha_pos]
    conv_rhs => rw [rdpf_def]
    refine le_csInf (hne₀.image _) ?_
    rintro _ ⟨Q₀, hQ₀, rfl⟩
    rw [div_le_iff₀' ha_pos]; linarith [hle Q₀ hQ₀ Q₁ hQ₁]
  have hstep2 :
      (rdpf p d D_div ((a : ℝ) * D₀ + (b : ℝ) * D₁) ((a : ℝ) * P₀ + (b : ℝ) * P₁) -
        (a : ℝ) * rdpf p d D_div D₀ P₀) / (b : ℝ) ≤ rdpf p d D_div D₁ P₁ := by
    conv_rhs => rw [rdpf_def]
    refine le_csInf (hne₁.image _) ?_
    rintro _ ⟨Q₁, hQ₁, rfl⟩
    rw [div_le_iff₀ hb_pos]; linarith [hstep1 Q₁ hQ₁]
  rw [div_le_iff₀ hb_pos] at hstep2; linarith

/-- **Remark 1**: `rdpf p d D_div` is jointly convex in `(D, P)` on the feasible half-plane
`P ≥ 0` whenever `D_div p ·` is convex in its second argument. -/
theorem rdpf_convex {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} (hconv : IsConvexInSecondArg D_div p) :
    ConvexOn ℝ {dp : ℝ × ℝ | 0 ≤ dp.2 ∧ (feasibleSet p d D_div dp.1 dp.2).Nonempty}
      (fun dp ↦ rdpf p d D_div dp.1 dp.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨D₀, P₀⟩ ⟨hP₀, ⟨Q₀, hQ₀⟩⟩ ⟨D₁, P₁⟩ ⟨hP₁, ⟨Q₁, hQ₁⟩⟩ a b ha hb hab
    set a' : ℝ≥0 := ⟨a, ha⟩; set b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    exact ⟨add_nonneg (mul_nonneg ha hP₀) (mul_nonneg hb hP₁),
      ⟨channelMix hab' Q₀ Q₁, mix_mem_feasibleSet hconv hP₀ hP₁ hab' hQ₀ hQ₁⟩⟩
  · rintro ⟨D₀, P₀⟩ ⟨hP₀, hne₀⟩ ⟨D₁, P₁⟩ ⟨hP₁, hne₁⟩ a b ha hb hab
    set a' : ℝ≥0 := ⟨a, ha⟩; set b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    exact rdpf_convex_step hconv hP₀ hP₁ hne₀ hne₁ hab'

/-- Specialization of Remark 1 to Csiszár $f$-divergences `fRdpf`. -/
theorem fRdpf_convex {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    ConvexOn ℝ {dp : ℝ × ℝ | 0 ≤ dp.2 ∧ (fFeasibleSet p d f dp.1 dp.2).Nonempty}
      (fun dp ↦ fRdpf p d f dp.1 dp.2) := by
  simp only [fFeasibleSet_def, fRdpf_def]
  exact rdpf_convex (pmfCsiszarFDiv_isConvexInSecondArg hf hf1 p)

/-- Interior right-continuity of `rdpf` along `(D + ε, P + ε)` as `ε → 0⁺` for `0 < P` (or
equivalently at any interior point `(D, P)` of the feasible region with `0 ≤ P₀ < P`). -/
theorem rdpf_tendsto_add_right {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} (hconv : IsConvexInSecondArg D_div p)
    {D₀ P₀ D P : ℝ} (hne₀ : (feasibleSet p d D_div D₀ P₀).Nonempty)
    (hD : D₀ < D) (hP : P₀ < P) (hPpos : 0 < P) :
    Tendsto (fun ε : ℝ ↦ rdpf p d D_div (D + ε) (P + ε)) (𝓝[>] 0) (𝓝 (rdpf p d D_div D P)) := by
  set P₀' := max 0 P₀
  have hP₀'_nn : 0 ≤ P₀' := le_max_left 0 P₀
  have hP₀'_lt : P₀' < P := max_lt hPpos hP
  have hofReal_eq : ENNReal.ofReal P₀' = ENNReal.ofReal P₀ := by
    rcases le_or_gt P₀ 0 with hle | hgt
    · rw [show P₀' = 0 from max_eq_left hle, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle]
    · rw [show P₀' = P₀ from max_eq_right hgt.le]
  have hne₀' : (feasibleSet p d D_div D₀ P₀').Nonempty := by
    simpa only [feasibleSet_def, hofReal_eq] using hne₀
  have hneDP : (feasibleSet p d D_div D P).Nonempty :=
    hne₀'.mono (feasibleSet_mono hD.le hP₀'_lt.le)
  set δ := min (D - D₀) (P - P₀')
  have hδ : 0 < δ := lt_min (sub_pos.mpr hD) (sub_pos.mpr hP₀'_lt)
  have hlower : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      rdpf p d D_div D P - (ε / (δ + ε)) * rdpf p d D_div D₀ P₀' ≤
        rdpf p d D_div (D + ε) (P + ε) := by
    refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    simp only [Set.mem_Ioi] at hε
    have hden : 0 < δ + ε := add_pos hδ hε
    set a : ℝ≥0 := ⟨δ / (δ + ε), div_nonneg hδ.le hden.le⟩
    set b : ℝ≥0 := ⟨ε / (δ + ε), div_nonneg hε.le hden.le⟩
    have hab : a + b = 1 := NNReal.eq (by
      change δ / (δ + ε) + ε / (δ + ε) = 1; rw [← add_div, div_self hden.ne'])
    have hD_mix : (a : ℝ) * (D + ε) + (b : ℝ) * D₀ ≤ D := by
      change (δ / (δ + ε)) * (D + ε) + (ε / (δ + ε)) * D₀ ≤ D
      rw [show (δ / (δ + ε)) * (D + ε) + (ε / (δ + ε)) * D₀ =
          D + ε * (δ - (D - D₀)) / (δ + ε) by field_simp [hden.ne']; ring]
      have hδD : δ ≤ D - D₀ := min_le_left (D - D₀) (P - P₀')
      linarith [div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr hδD)) hden.le]
    have hP_mix : (a : ℝ) * (P + ε) + (b : ℝ) * P₀' ≤ P := by
      change (δ / (δ + ε)) * (P + ε) + (ε / (δ + ε)) * P₀' ≤ P
      rw [show (δ / (δ + ε)) * (P + ε) + (ε / (δ + ε)) * P₀' =
          P + ε * (δ - (P - P₀')) / (δ + ε) by field_simp [hden.ne']; ring]
      have hδP : δ ≤ P - P₀' := min_le_right (D - D₀) (P - P₀')
      linarith [div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr hδP)) hden.le]
    have hne_eps : (feasibleSet p d D_div (D + ε) (P + ε)).Nonempty :=
      hneDP.mono (feasibleSet_mono (by linarith) (by linarith))
    have ⟨Q₁, hQ₁⟩ := hne_eps
    have ⟨Q₀, hQ₀⟩ := hne₀'
    have hcomb := (rdpf_mono hD_mix hP_mix ⟨channelMix hab Q₁ Q₀,
      mix_mem_feasibleSet hconv (by linarith) hP₀'_nn hab hQ₁ hQ₀⟩).trans
      (rdpf_convex_step hconv (by linarith) hP₀'_nn hne_eps hne₀' hab)
    have ha1 : (a : ℝ) ≤ 1 := by change δ / (δ + ε) ≤ 1; rw [div_le_one hden]; linarith
    have hle1 : (a : ℝ) * rdpf p d D_div (D + ε) (P + ε) ≤ rdpf p d D_div (D + ε) (P + ε) := by
      nlinarith [rdpf_nonneg p d D_div (D + ε) (P + ε)]
    change rdpf p d D_div D P ≤
      (a : ℝ) * rdpf p d D_div (D + ε) (P + ε) +
        (ε / (δ + ε)) * rdpf p d D_div D₀ P₀' at hcomb
    linarith
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      rdpf p d D_div (D + ε) (P + ε) ≤ rdpf p d D_div D P :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ by
      simp only [Set.mem_Ioi] at hε; exact rdpf_mono (by linarith) (by linarith) hneDP
  have htend_low : Tendsto (fun ε : ℝ ↦ rdpf p d D_div D P - (ε / (δ + ε)) * rdpf p d D_div D₀ P₀')
      (𝓝[>] 0) (𝓝 (rdpf p d D_div D P)) := by
    have hdiv : Tendsto (fun ε : ℝ ↦ ε / (δ + ε)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε / (δ + ε)) (𝓝 0) (𝓝 (0 / (δ + 0))) :=
        Tendsto.div (f := fun ε : ℝ ↦ ε) (g := fun ε : ℝ ↦ δ + ε)
          tendsto_id (tendsto_const_nhds.add tendsto_id) (by linarith)
      simpa only [add_zero, zero_div] using h0.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,
      sub_zero] using tendsto_const_nhds.sub (hdiv.mul_const (rdpf p d D_div D₀ P₀'))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlower hupper

private lemma mutualInfo_eq_sum_mul_log_sub {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (Q : X → PMF Y) :
    mutualInfo p Q =
      (∑ x : X, (p x).toReal * ∑ y : Y, (Q x y).toReal * Real.log (Q x y).toReal) -
        ∑ y : Y, (inducedMarginal p Q y).toReal * Real.log (inducedMarginal p Q y).toReal := by
  rw [mutualInfo_def]
  have hterm : ∀ x : X, ∀ y : Y,
      (p x).toReal * (Q x y).toReal *
          Real.log ((Q x y).toReal / (inducedMarginal p Q y).toReal) =
        (p x).toReal * ((Q x y).toReal * Real.log (Q x y).toReal) -
          (p x).toReal * (Q x y).toReal * Real.log (inducedMarginal p Q y).toReal := by
    intro x y
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p x).toReal) with hpx | hpx
    · simp [← hpx]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (Q x y).toReal) with hQ | hQ
    · simp [← hQ]
    have hm : 0 < (inducedMarginal p Q y).toReal := toReal_inducedMarginal_pos_of_pos hpx hQ
    rw [Real.log_div hQ.ne' hm.ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, ← toReal_inducedMarginal_apply]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma sum_iSup_le_iSup_choice {ι α : Type*} [Nonempty α] (s : Finset ι)
    (g : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ⨆ a : α, g i a) ≤ ⨆ r : ι → α, ∑ i ∈ s, g i (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_iSup_of_le (fun _ ↦ Classical.arbitrary α) le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ENNReal.iSup_add]
    refine iSup_le fun a ↦ ?_
    refine (add_le_add_right ih _).trans ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun r ↦ ?_
    refine le_iSup_of_le (Function.update r i a) ?_
    rw [Finset.sum_insert hi, Function.update_self]
    gcongr with j hj
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

private lemma pmfCsiszarFDiv_le_of_tendsto_bound {X : Type*} [Finite X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (p : PMF X) {qSeq : ℕ → PMF X}
    {qBar : PMF X} (hq : ∀ x : X, Tendsto (fun n ↦ (qSeq n x).toReal) atTop (𝓝 (qBar x).toReal))
    {b : ℕ → ℝ} {P : ℝ} (hb : Tendsto b atTop (𝓝 P))
    (hbound : ∀ n, pmfCsiszarFDiv f p (qSeq n) ≤ ENNReal.ofReal (b n)) :
    pmfCsiszarFDiv f p qBar ≤ ENNReal.ofReal P := by
  have : Fintype X := Fintype.ofFinite X
  rw [pmfCsiszarFDiv_eq_sum_perspective hf]
  let Qrat := {q : ℚ // (0 : ℝ) < q}
  let term : X → Qrat → ℝ → ℝ≥0∞ := fun x q v ↦
    ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) q * (p x).toReal +
      (f q - fDivSubgrad f * ((q : ℝ) - 1) - fDivRightSlope f (fDivSubgrad f) q * q) * v))
  have hpersp : ∀ (q : PMF X) (x : X),
      csiszarPerspective f (p x).toReal (q x).toReal = ⨆ r : Qrat, term x r (q x).toReal :=
    fun q x ↦ csiszarPerspective_eq_iSup_affine hf hf1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp_rw [hpersp qBar]
  have : Nonempty Qrat := ⟨⟨(1 : ℚ), by norm_num⟩⟩
  refine (sum_iSup_le_iSup_choice Finset.univ (fun x r ↦ term x r (qBar x).toReal)).trans
    (iSup_le fun r ↦ ?_)
  have hlim_lhs : Tendsto (fun n ↦ ∑ x : X, term x (r x) (qSeq n x).toReal) atTop
      (𝓝 (∑ x : X, term x (r x) (qBar x).toReal)) := by
    let termR : X → ℝ → ℝ := fun x v ↦
      max 0 (fDivRightSlope f (fDivSubgrad f) (r x) * (p x).toReal +
        (f (r x) - fDivSubgrad f * (((r x : ℚ) : ℝ) - 1) -
          fDivRightSlope f (fDivSubgrad f) (r x) * (r x)) * v)
    have hsumR : Tendsto (fun n ↦ ∑ x : X, termR x (qSeq n x).toReal) atTop
        (𝓝 (∑ x : X, termR x (qBar x).toReal)) :=
      tendsto_finset_sum_nhds Finset.univ fun x _ ↦
        (continuous_zero.max (continuous_const.add (continuous_const.mul continuous_id)))
          |>.continuousAt.tendsto.comp (hq x)
    have hlim_ofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsumR
    have hnonneg : ∀ (q : PMF X),
        ENNReal.ofReal (∑ x : X, termR x (q x).toReal) = ∑ x : X, term x (r x) (q x).toReal :=
      fun q ↦ ENNReal.ofReal_sum_of_nonneg fun x _ ↦ le_max_left 0 _
    simpa only [Function.comp_def, hnonneg] using hlim_ofReal
  have hlim_rhs : Tendsto (fun n ↦ ENNReal.ofReal (b n)) atTop (𝓝 (ENNReal.ofReal P)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
  calc ∑ x : X, term x (r x) (qSeq n x).toReal
      ≤ ∑ x : X, csiszarPerspective f (p x).toReal (qSeq n x).toReal := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [hpersp]
        exact le_iSup (fun q : Qrat ↦ term x q (qSeq n x).toReal) (r x)
    _ = pmfCsiszarFDiv f p (qSeq n) := (pmfCsiszarFDiv_eq_sum_perspective hf p (qSeq n)).symm
    _ ≤ ENNReal.ofReal (b n) := hbound n

/-- General right-continuity of `fRdpf` along `(D + ε, P + ε)` as `ε → 0⁺` whenever
`fFeasibleSet p d f D P` is nonempty and `0 ≤ P`, with no interior-feasibility assumption. -/
theorem fRdpf_tendsto_add_right_of_nonempty {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {D P : ℝ} (_hP : 0 ≤ P)
    (hne : (fFeasibleSet p d f D P).Nonempty) :
    Tendsto (fun ε : ℝ ↦ fRdpf p d f (D + ε) (P + ε)) (𝓝[>] 0) (𝓝 (fRdpf p d f D P)) := by
  have hne' : (feasibleSet p d (pmfCsiszarFDiv f) D P).Nonempty := by
    simpa only [fFeasibleSet_def] using hne
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0, fRdpf p d f (D + ε) (P + ε) ≤ fRdpf p d f D P :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ by
      simp only [Set.mem_Ioi] at hε
      rw [fRdpf_def, fRdpf_def]
      exact rdpf_mono (by linarith) (by linarith) hne'
  have hlower : ∀ δ > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      fRdpf p d f D P - δ ≤ fRdpf p d f (D + ε) (P + ε) := by
    intro δ hδ
    by_contra hnot
    have hnot' : ∀ N : ℕ, ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / ((N : ℝ) + 1)),
        fRdpf p d f (D + ε) (P + ε) < fRdpf p d f D P - δ := by
      intro N
      have hmem : Set.Ioo (0 : ℝ) (1 / ((N : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by positivity)
      by_contra hnone
      push Not at hnone
      exact hnot (Filter.mem_of_superset hmem hnone)
    choose eps heps_mem heps_lt using hnot'
    have hQ_ex : ∀ n : ℕ, ∃ Q ∈ fFeasibleSet p d f (D + eps n) (P + eps n),
        mutualInfo p Q < fRdpf p d f D P - δ := fun n ↦ by
      have hne_n : (fFeasibleSet p d f (D + eps n) (P + eps n)).Nonempty := by
        rw [fFeasibleSet_def]
        exact hne'.mono
          (feasibleSet_mono (by linarith [(heps_mem n).1]) (by linarith [(heps_mem n).1]))
      have hlt_n : sInf (mutualInfo p '' fFeasibleSet p d f (D + eps n) (P + eps n)) <
          fRdpf p d f D P - δ := by
        have h := heps_lt n
        rwa [fRdpf_def, rdpf_def, ← fFeasibleSet_def] at h
      have hlt := exists_lt_of_csInf_lt (hne_n.image _) hlt_n
      rcases hlt with ⟨_, ⟨Q, hQ, rfl⟩, hlt⟩
      exact ⟨Q, hQ, hlt⟩
    choose QSeq hQSeq_feas hQSeq_lt using hQ_ex
    obtain ⟨MBar, _, φ, hφ, hMBar⟩ := (isCompact_univ_pi fun (_ : X × X) ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
        (x := fun n (xy : X × X) ↦ (QSeq n xy.1 xy.2).toReal) fun n xy _ ↦
          ⟨ENNReal.toReal_nonneg, by
            simpa only [ENNReal.toReal_one] using
              ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (QSeq n xy.1) xy.2)⟩
    have hMBar_pt : ∀ x y : X, Tendsto (fun k ↦ (QSeq (φ k) x y).toReal) atTop
        (𝓝 (MBar (x, y))) := fun x y ↦ (tendsto_pi_nhds.mp hMBar) (x, y)
    have hMBar_nn : ∀ x y : X, 0 ≤ MBar (x, y) := fun x y ↦
      ge_of_tendsto (hMBar_pt x y) (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hMBar_sum : ∀ x : X, ∑ y : X, MBar (x, y) = 1 := fun x ↦ by
      have hsum := tendsto_finset_sum_nhds (Finset.univ : Finset X) fun y _ ↦ hMBar_pt x y
      simp_rw [PMF.sum_toReal_eq_one] at hsum
      exact tendsto_nhds_unique hsum tendsto_const_nhds
    let QBar : X → PMF X := fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (MBar (x, y))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hMBar_nn x y, hMBar_sum x, ENNReal.ofReal_one])
    have hQBar_tend : ∀ x y : X, Tendsto (fun k ↦ (QSeq (φ k) x y).toReal) atTop
        (𝓝 (QBar x y).toReal) := fun x y ↦ by
      simpa only [QBar, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hMBar_nn x y)] using
        hMBar_pt x y
    have heps_tend : Tendsto (fun k ↦ eps (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (heps_mem (φ k)).1.le) (fun k ↦ (heps_mem (φ k)).2.le) ?_
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h0.comp hφ.tendsto_atTop
    have hD_le : expectedDistortion p QBar d ≤ D := by
      have hdist_tend : Tendsto (fun k ↦ expectedDistortion p (QSeq (φ k)) d) atTop
          (𝓝 (expectedDistortion p QBar d)) := by
        simp_rw [expectedDistortion_def]
        exact tendsto_finset_sum_nhds Finset.univ fun x _ ↦
          tendsto_finset_sum_nhds Finset.univ fun y _ ↦
            (tendsto_const_nhds.mul (hQBar_tend x y)).mul tendsto_const_nhds
      have hD_tend : Tendsto (fun k ↦ D + eps (φ k)) atTop (𝓝 D) := by
        simpa only [add_zero] using tendsto_const_nhds.add heps_tend
      exact le_of_tendsto_of_tendsto hdist_tend hD_tend
        (Eventually.of_forall fun k ↦ ((mem_fFeasibleSet_iff ..).mp (hQSeq_feas (φ k))).1)
    have hP_le : pmfCsiszarFDiv f p (inducedMarginal p QBar) ≤ ENNReal.ofReal P := by
      have hm_tend : ∀ y : X, Tendsto (fun k ↦ (inducedMarginal p (QSeq (φ k)) y).toReal) atTop
          (𝓝 (inducedMarginal p QBar y).toReal) := fun y ↦ by
        simp_rw [toReal_inducedMarginal_apply]
        exact tendsto_finset_sum_nhds Finset.univ fun x _ ↦ tendsto_const_nhds.mul (hQBar_tend x y)
      exact pmfCsiszarFDiv_le_of_tendsto_bound hf hf1 p hm_tend
        (by simpa only [add_zero] using tendsto_const_nhds.add heps_tend)
        fun k ↦ ((mem_fFeasibleSet_iff ..).mp (hQSeq_feas (φ k))).2
    have hQBar_feas : QBar ∈ fFeasibleSet p d f D P :=
      (mem_fFeasibleSet_iff ..).mpr ⟨hD_le, hP_le⟩
    have hMI_tend : Tendsto (fun k ↦ mutualInfo p (QSeq (φ k))) atTop (𝓝 (mutualInfo p QBar)) := by
      simp_rw [mutualInfo_eq_sum_mul_log_sub]
      refine Tendsto.sub ?_ ?_
      · refine tendsto_finset_sum_nhds Finset.univ fun x _ ↦ tendsto_const_nhds.mul ?_
        refine tendsto_finset_sum_nhds Finset.univ fun y _ ↦ ?_
        exact Real.continuous_mul_log.continuousAt.tendsto.comp (hQBar_tend x y)
      · refine tendsto_finset_sum_nhds Finset.univ fun y _ ↦ ?_
        refine Real.continuous_mul_log.continuousAt.tendsto.comp ?_
        simp_rw [toReal_inducedMarginal_apply]
        exact tendsto_finset_sum_nhds Finset.univ fun x _ ↦ tendsto_const_nhds.mul (hQBar_tend x y)
    have hMI_le : mutualInfo p QBar ≤ fRdpf p d f D P - δ :=
      le_of_tendsto hMI_tend (Eventually.of_forall fun k ↦ (hQSeq_lt (φ k)).le)
    have hrdpf_le : fRdpf p d f D P ≤ mutualInfo p QBar := by
      rw [fRdpf_def]
      exact rdpf_le_of_mem_feasibleSet (by simpa only [fFeasibleSet_def] using hQBar_feas)
    linarith
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hδ : 0 < (fRdpf p d f D P - a) / 2 := by linarith
    exact (hlower ((fRdpf p d f D P - a) / 2) hδ).mono fun ε hε ↦ by linarith
  · exact hupper.mono fun ε hε ↦ hε.trans_lt hb

end RDPFConvexityAndContinuity

end Papers.arxiv_2305_04604
end
