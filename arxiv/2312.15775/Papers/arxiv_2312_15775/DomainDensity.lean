module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.SobolevGreen

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Distribution.TestFunction.Approximation

/-!
# Trace-Zero Sobolev Domain Density and Abstract `2×2` Boundary-Coupling Criterion

Density of zero-trace subspaces of `H¹(ℝ)`, `H¹(ℝ \ {0})`, and `H¹(0, 1)` in their
corresponding `L²` spaces via compactly supported smooth approximations, together with the
abstract `2×2` dual-bump density criterion for bounded-functional-coupled domains.

## Main declarations

* `Papers.«arxiv-2312.15775».dense_h1RealSubmodule_zero_at_zero`,
  `Papers.«arxiv-2312.15775».dense_h1RealSubmodule`,
  `Papers.«arxiv-2312.15775».dense_h1SplitSubmodule_trace_zero`,
  `Papers.«arxiv-2312.15775».dense_h1UnitSubmodule_trace_zero`: density of zero-trace Sobolev
  subspaces on `ℝ`, `ℝ \ {0}`, and `(0, 1)`.
* `Papers.«arxiv-2312.15775».dense_ker_two_trace_sub`: abstract `2×2` dual-bump density
  criterion for bounded-functional-coupled domains.

## Source correspondence

* Supports `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, minimal
  domain density in Section 2, Lemma `thm2.2`, and Section 5).
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology Distributions LinearPMap

private lemma memLp_two_unit_to_volume_indicator {f : ℝ → ℂ} (hf : MemLp f 2 unitMeasure) :
    MemLp ((Ioo (0 : ℝ) 1).indicator f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hf

/-! ### Density of trace-zero Sobolev domains -/

section TraceZeroDensity

private lemma continuous_cutoffSplit (δ : ℝ) :
    Continuous (fun x : ℝ ↦ max (0 : ℝ) (min 1 (2 * |x| / δ - 1))) := by
  fun_prop

private lemma cutoffSplit_bounds {δ : ℝ} (x : ℝ) :
    0 ≤ max (0 : ℝ) (min 1 (2 * |x| / δ - 1)) ∧
      max (0 : ℝ) (min 1 (2 * |x| / δ - 1)) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma cutoffSplit_zero_of_abs_le {δ x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ δ / 2) :
    max (0 : ℝ) (min 1 (2 * |x| / δ - 1)) = 0 := by
  have h1 : 2 * |x| / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
  exact max_eq_left (min_le_of_right_le (by linarith))

private lemma cutoffSplit_one_of_le_abs {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) :
    max (0 : ℝ) (min 1 (2 * |x| / δ - 1)) = 1 := by
  have h1 : 1 ≤ 2 * |x| / δ - 1 := by
    have : 2 ≤ 2 * |x| / δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma eLpNorm_sub_le_norm_mul_sqrt_measure {μ : Measure ℝ} {f g : ℝ → ℂ}
    {s : Set ℝ} {C : ℝ} (hC : 0 ≤ C) (hs_meas : MeasurableSet s)
    (hm : AEStronglyMeasurable (fun x ↦ f x - g x) μ)
    (hvanish : ∀ x ∉ s, f x = g x) (hbdd : ∀ x ∈ s, ‖f x - g x‖ ≤ C) :
    eLpNorm (f - g) 2 μ ≤ ENNReal.ofReal C * (μ s) ^ (1 / 2 : ℝ) := by
  have hind : s.indicator (f - g) = f - g := by
    ext x
    by_cases hxs : x ∈ s
    · simp [hxs]
    · simp [hxs, hvanish x hxs]
  rw [← hind]
  refine (eLpNorm_indicator_sub_le_of_dist_bdd μ (by norm_num) hs_meas.nullMeasurableSet hC
    (by rw [hind]; exact hm) fun x hxs ↦ ?_).trans (by norm_num)
  simpa [dist_eq_norm] using hbdd x hxs

private lemma eLpNorm_sub_le_three {μ : Measure ℝ} {f g h k : ℝ → ℂ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : eLpNorm (f - g) 2 μ ≤ ENNReal.ofReal a)
    (h2 : eLpNorm (g - h) 2 μ ≤ ENNReal.ofReal b)
    (h3 : eLpNorm (h - k) 2 μ ≤ ENNReal.ofReal c) :
    eLpNorm (f - k) 2 μ ≤ ENNReal.ofReal (a + b + c) := by
  have hsub : f - k = (f - g) + (g - h) + (h - k) := by abel
  rw [hsub, ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
  exact ((eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)).trans
    (add_le_add (eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)) le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)

private lemma exists_testFunction_splitOpens_eLpNorm_sub_le (f : L2Real) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(splitOpens, ℂ),
      eLpNorm (⇑f - (φ : ℝ → ℂ)) 2 volume ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hg_supp, hfg, hg_cont, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 3)).ne'
  obtain ⟨C, hC_pos, hCg⟩ : ∃ C > 0, ∀ x : ℝ, ‖g x‖ ≤ C := by
    obtain ⟨C₀, hC₀⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max C₀ 1, by linarith [le_max_right C₀ 1], fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact (hC₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      linarith [le_max_right C₀ 1]
  obtain ⟨R₀, hR₀⟩ := hg_supp.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  set R : ℝ := max R₀ 1
  have hts_sub : tsupport g ⊆ Icc (-R) R := fun x hx ↦ by
    have hxn := hR₀ x hx
    dsimp only [id_eq] at hxn
    rw [Real.norm_eq_abs, abs_le] at hxn
    exact ⟨by linarith [le_max_left R₀ 1], by linarith [le_max_left R₀ 1]⟩
  set δ : ℝ := min 1 ((ε / (6 * C)) ^ 2)
  have hδ : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (2 * |x| / δ - 1))
  let gδ : ℝ → ℂ := fun x ↦ (χ x : ℂ) * g x
  have hgδ_cont : Continuous gδ :=
    (Complex.continuous_ofReal.comp (continuous_cutoffSplit δ)).mul hg_cont
  let K : Set ℝ := Icc (-R) (-δ / 2) ∪ Icc (δ / 2) R
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_tsupp : tsupport gδ ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    rw [Function.mem_support] at hx
    have hgx : g x ≠ 0 := fun h ↦ hx (by simp [gδ, h])
    have hxR : x ∈ Icc (-R) R := hts_sub (subset_tsupport g hgx)
    have hx_abs : δ / 2 < |x| := by
      by_contra hle
      push Not at hle
      exact hx (by simp [gδ, χ, cutoffSplit_zero_of_abs_le hδ hle])
    rcases lt_or_ge x 0 with hlt | hge
    · left; refine ⟨hxR.1, ?_⟩; rw [abs_of_neg hlt] at hx_abs; linarith
    · right; refine ⟨?_, hxR.2⟩; rw [abs_of_nonneg hge] at hx_abs; linarith
  have hthick : cthickening (δ / 8) K ⊆ (splitOpens : Set ℝ) := by
    intro y hy
    rw [coe_splitOpens, mem_compl_iff, mem_singleton_iff]
    rintro rfl
    have hinf : ENNReal.ofReal (δ / 2) ≤ infEDist (0 : ℝ) K := le_infEDist.2 fun x hx ↦ by
      have hxabs : δ / 2 ≤ |x| := by
        rcases hx with ⟨_, hxr⟩ | ⟨hxl, _⟩
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; exact hxl
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg]; exact ENNReal.ofReal_le_ofReal hxabs
    have hle := hinf.trans (mem_cthickening_iff.1 hy)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    linarith
  have hthick_sub : cthickening (δ / 8) K ⊆ Icc (-R - δ / 4) (R + δ / 4) := by
    intro y hy
    have hlt : infEDist y K < ENNReal.ofReal (δ / 4) :=
      (mem_cthickening_iff.1 hy).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    obtain ⟨x, hxK, hdist⟩ := infEDist_lt_iff.1 hlt
    have hdy : dist y x < δ / 4 := by
      rw [edist_dist] at hdist
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hdist
    have hxIcc : x ∈ Icc (-R) R := by
      rcases hxK with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
    rw [Real.dist_eq, abs_lt] at hdy
    exact ⟨by linarith [hxIcc.1, hdy.1], by linarith [hxIcc.2, hdy.2]⟩
  have hM_pos : 0 < 2 * R + δ / 2 := by positivity
  set η : ℝ := ε / (3 * Real.sqrt (2 * R + δ / 2))
  have hη : 0 < η := by positivity
  obtain ⟨φ, hφ_supp, hφ_dist⟩ :=
    hgδ_cont.exists_testFunction_dist_le hK hK_tsupp (by positivity : 0 < δ / 8) hthick hη
  refine ⟨φ, ?_⟩
  have h_e2 : eLpNorm (g - gδ) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    have hm : AEStronglyMeasurable (fun x ↦ g x - gδ x) volume :=
      (hg_cont.sub hgδ_cont).aestronglyMeasurable
    have hvanish : ∀ x ∉ Icc (-δ) δ, g x = gδ x := fun x hx ↦ by
      have hgt : δ < |x| := by
        by_contra hle; push Not at hle; exact hx (abs_le.1 hle)
      simp [gδ, χ, cutoffSplit_one_of_le_abs hδ hgt.le]
    have hbdd : ∀ x ∈ Icc (-δ) δ, ‖g x - gδ x‖ ≤ C := fun x _ ↦ by
      have hxb := cutoffSplit_bounds (δ := δ) x
      have hc1 : ‖(1 - (χ x : ℂ))‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_le]
        exact ⟨by linarith [hxb.2], by linarith [hxb.1]⟩
      calc ‖g x - gδ x‖ = ‖(1 - (χ x : ℂ)) * g x‖ := by congr 1; dsimp [gδ]; ring
        _ = ‖(1 - (χ x : ℂ))‖ * ‖g x‖ := norm_mul _ _
        _ ≤ 1 * C := mul_le_mul hc1 (hCg x) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    refine (eLpNorm_sub_le_norm_mul_sqrt_measure hC_pos.le measurableSet_Icc hm hvanish
      hbdd).trans ?_
    rw [Real.volume_Icc, ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num),
      ← ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have h2d : δ - -δ = 2 * δ := by ring
    rw [h2d, show (2 * δ) ^ (1 / 2 : ℝ) = Real.sqrt (2 * δ) from (Real.sqrt_eq_rpow _).symm]
    have hδ_le : δ ≤ (ε / (6 * C)) ^ 2 := min_le_right _ _
    calc C * Real.sqrt (2 * δ) ≤ C * Real.sqrt (4 * (ε / (6 * C)) ^ 2) := by
          gcongr; nlinarith [hδ_le]
      _ = C * (2 * (ε / (6 * C))) := by
          rw [show 4 * (ε / (6 * C)) ^ 2 = (2 * (ε / (6 * C))) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
      _ = ε / 3 := by have hCne : C ≠ 0 := hC_pos.ne'; field_simp [hCne]; ring
  have h_e3 : eLpNorm (gδ - (φ : ℝ → ℂ)) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    have hm : AEStronglyMeasurable (fun x ↦ gδ x - (φ : ℝ → ℂ) x) volume :=
      (hgδ_cont.sub φ.continuous).aestronglyMeasurable
    have hvanish : ∀ x ∉ Icc (-R - δ / 4) (R + δ / 4), gδ x = (φ : ℝ → ℂ) x := fun x hx ↦ by
      have hx1 : x ∉ tsupport gδ :=
        fun h ↦ hx (hthick_sub (self_subset_cthickening K (hK_tsupp h)))
      have hx2 : x ∉ tsupport (φ : ℝ → ℂ) := fun h ↦ hx (hthick_sub (hφ_supp h))
      rw [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2]
    have hbdd : ∀ x ∈ Icc (-R - δ / 4) (R + δ / 4), ‖gδ x - (φ : ℝ → ℂ) x‖ ≤ η := fun x _ ↦ by
      rw [← dist_eq_norm, dist_comm]; exact hφ_dist x
    refine (eLpNorm_sub_le_norm_mul_sqrt_measure hη.le measurableSet_Icc hm hvanish
      hbdd).trans ?_
    rw [Real.volume_Icc, ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num),
      ← ENNReal.ofReal_mul hη.le, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have hlen : R + δ / 4 - (-R - δ / 4) = 2 * R + δ / 2 := by ring
    rw [hlen, ← Real.sqrt_eq_rpow]
    have hmul : η * Real.sqrt (2 * R + δ / 2) = ε / 3 := by
      have hM_ne : Real.sqrt (2 * R + δ / 2) ≠ 0 := (Real.sqrt_pos.2 hM_pos).ne'
      dsimp only [η]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM_ne]
    exact hmul.le
  exact (eLpNorm_sub_le_three (by positivity) (by positivity) (by positivity)
    hfg h_e2 h_e3).trans_eq (by congr 1; ring)

private lemma testFunction_splitOpens_mem_h1Real (φ : 𝓓(splitOpens, ℂ)) :
    (φ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) φ.hasCompactSupport).toLp
      (φ : ℝ → ℂ) ∈ h1RealSubmodule :=
  isInH1Real_of_hasDerivAt_off_countable _
    ((φ.contDiff.continuous_deriv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.deriv))
    φ.continuous countable_empty fun t _ ↦ (φ.contDiff.differentiable (by simp) t).hasDerivAt

private lemma testFunction_splitOpens_realRep_zero (φ : 𝓓(splitOpens, ℂ)) :
    realRep ⟨(φ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
        φ.hasCompactSupport).toLp (φ : ℝ → ℂ), testFunction_splitOpens_mem_h1Real φ⟩ 0 = 0 := by
  have h0 : (φ : ℝ → ℂ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ absurd (φ.tsupport_subset h) (by simp)
  rw [realRep_eq_of_continuous_ae_eq _ φ.continuous
    (φ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      φ.hasCompactSupport).coeFn_toLp 0, h0]

/-- Test functions vanishing near `0` make `{ψ ∈ H¹(ℝ) | ψ(0) = 0}` dense in `L²(ℝ; ℂ)`. -/
theorem dense_h1RealSubmodule_zero_at_zero :
    Dense {ψ : L2Real | ∃ h : ψ ∈ h1RealSubmodule, realRep ⟨ψ, h⟩ 0 = 0} := by
  refine Metric.dense_iff.2 fun f ε hε ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_testFunction_splitOpens_eLpNorm_sub_le f (half_pos hε)
  have hmem := φ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) φ.hasCompactSupport
  refine ⟨hmem.toLp (φ : ℝ → ℂ), Metric.mem_ball.2 ?_,
    ⟨testFunction_splitOpens_mem_h1Real φ, testFunction_splitOpens_realRep_zero φ⟩⟩
  rw [dist_comm, dist_eq_norm, Lp.norm_def]
  have hae : (⇑(f - hmem.toLp (φ : ℝ → ℂ)) : ℝ → ℂ) =ᵐ[volume] (⇑f : ℝ → ℂ) - (φ : ℝ → ℂ) := by
    filter_upwards [Lp.coeFn_sub f (hmem.toLp (φ : ℝ → ℂ)), hmem.coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
  rw [eLpNorm_congr_ae hae]
  have hlt : eLpNorm (⇑f - (φ : ℝ → ℂ)) 2 volume < ENNReal.ofReal ε :=
    hφ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt).trans_eq
    (ENNReal.toReal_ofReal hε.le)

/-- `H¹(ℝ)` is dense in `L²(ℝ; ℂ)`. -/
theorem dense_h1RealSubmodule : Dense (h1RealSubmodule : Set L2Real) :=
  dense_h1RealSubmodule_zero_at_zero.mono (by rintro _ ⟨h, _⟩; exact h)

/-- The minimal domain `{ψ ∈ H¹(ℝ \ {0}) | ψ(-0) = 0 ∧ ψ(+0) = 0}` is dense in `L²(ℝ; ℂ)`. -/
theorem dense_h1SplitSubmodule_trace_zero :
    Dense {ψ : L2Real | ∃ h : ψ ∈ h1SplitSubmodule,
      splitTraceMinus ⟨ψ, h⟩ = 0 ∧ splitTracePlus ⟨ψ, h⟩ = 0} := by
  refine dense_h1RealSubmodule_zero_at_zero.mono ?_
  rintro ψ ⟨hψ, h0⟩
  exact ⟨h1RealSubmodule_le_h1SplitSubmodule hψ,
    (splitTraceMinus_eq_realRep_zero ⟨ψ, hψ⟩).trans h0,
    (splitTracePlus_eq_realRep_zero ⟨ψ, hψ⟩).trans h0⟩

private lemma continuous_cutoffUnit (δ : ℝ) :
    Continuous (fun x : ℝ ↦ max (0 : ℝ) (min 1 (min ((x - δ) / δ) ((1 - δ - x) / δ)))) := by
  fun_prop

private lemma cutoffUnit_bounds (δ x : ℝ) :
    0 ≤ max (0 : ℝ) (min 1 (min ((x - δ) / δ) ((1 - δ - x) / δ))) ∧
      max (0 : ℝ) (min 1 (min ((x - δ) / δ) ((1 - δ - x) / δ))) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma cutoffUnit_zero_of_notMem {δ x : ℝ} (hδ : 0 < δ) (hx : x ∉ Ioo δ (1 - δ)) :
    max (0 : ℝ) (min 1 (min ((x - δ) / δ) ((1 - δ - x) / δ))) = 0 := by
  have hle : min ((x - δ) / δ) ((1 - δ - x) / δ) ≤ 0 := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h1 | h2
    · exact min_le_of_left_le ((div_nonpos_iff).2 (Or.inr ⟨by linarith, hδ.le⟩))
    · exact min_le_of_right_le ((div_nonpos_iff).2 (Or.inr ⟨by linarith, hδ.le⟩))
  exact max_eq_left (min_le_of_right_le hle)

private lemma cutoffUnit_one_of_mem {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (2 * δ) (1 - 2 * δ)) :
    max (0 : ℝ) (min 1 (min ((x - δ) / δ) ((1 - δ - x) / δ))) = 1 := by
  have h1 : 1 ≤ (x - δ) / δ := (one_le_div hδ).2 (by linarith [hx.1])
  have h2 : 1 ≤ (1 - δ - x) / δ := (one_le_div hδ).2 (by linarith [hx.2])
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

/-- The minimal unit-interval domain `{ψ ∈ H¹(0, 1) | ψ(0) = 0 ∧ ψ(1) = 0}` is dense in
`L²((0, 1); ℂ)`. -/
theorem dense_h1UnitSubmodule_trace_zero :
    Dense {ψ : L2Unit | ∃ h : ψ ∈ h1UnitSubmodule,
      unitTrace0 ⟨ψ, h⟩ = 0 ∧ unitTrace1 ⟨ψ, h⟩ = 0} := by
  refine Metric.dense_iff.2 fun f ε hε ↦ ?_
  have hf_ext : MemLp ((Ioo (0 : ℝ) 1).indicator (⇑f : ℝ → ℂ)) 2 volume :=
    memLp_two_unit_to_volume_indicator (Lp.memLp f)
  obtain ⟨g, hg_supp, hfg, hg_cont, _⟩ :=
    hf_ext.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 6)).ne'
  obtain ⟨C, hC_pos, hCg⟩ : ∃ C > 0, ∀ x : ℝ, ‖g x‖ ≤ C := by
    obtain ⟨C₀, hC₀⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max C₀ 1, by linarith [le_max_right C₀ 1], fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact (hC₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; linarith [le_max_right C₀ 1]
  set δ : ℝ := min (1 / 8) ((ε / (12 * C)) ^ 2)
  have hδ : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (min ((x - δ) / δ) ((1 - δ - x) / δ)))
  let gδ : ℝ → ℂ := fun x ↦ (χ x : ℂ) * g x
  have hgδ_cont : Continuous gδ :=
    (Complex.continuous_ofReal.comp (continuous_cutoffUnit δ)).mul hg_cont
  let K : Set ℝ := Icc δ (1 - δ)
  have hK : IsCompact K := isCompact_Icc
  have hK_tsupp : tsupport gδ ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    rw [Function.mem_support] at hx
    by_contra hnot
    have hnot_oo : x ∉ Ioo δ (1 - δ) := fun h ↦ hnot (Ioo_subset_Icc_self h)
    exact hx (by simp [gδ, χ, cutoffUnit_zero_of_notMem hδ hnot_oo])
  have hthick : cthickening (δ / 2) K ⊆ (unitOpens : Set ℝ) := fun y hy ↦ by
    have hed := mem_cthickening_iff.1 hy
    have hgt : 0 < y := by
      by_contra hy0; push Not at hy0
      have hle : ENNReal.ofReal δ ≤ infEDist y K := le_infEDist.2 fun x hx ↦ by
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (le_trans (by linarith [hx.1]) (neg_le_abs _))
      have hle' := hle.trans hed
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
      linarith
    have hlt : y < 1 := by
      by_contra hy1; push Not at hy1
      have hle : ENNReal.ofReal δ ≤ infEDist y K := le_infEDist.2 fun x hx ↦ by
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (le_trans (by linarith [hx.2]) (le_abs_self _))
      have hle' := hle.trans hed
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
      linarith
    exact ⟨hgt, hlt⟩
  obtain ⟨φ, hφ_supp, hφ_dist⟩ :=
    hgδ_cont.exists_testFunction_dist_le hK hK_tsupp (by positivity : 0 < δ / 2) hthick
      (by positivity : 0 < ε / 6)
  have hφ_memLp : MemLp (φ : ℝ → ℂ) 2 unitMeasure :=
    unitMemLp_of_continuousOn φ.continuous.continuousOn
  have hφ_h1int : TauCeti.IsInH1Interval 0 1 (φ : ℝ → ℂ) :=
    TauCeti.isInH1Interval_of_contDiff (φ.contDiff.of_le (by simp))
  have hφ0 : (φ : ℝ → ℂ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ absurd (φ.tsupport_subset h) (by simp)
  have hφ1 : (φ : ℝ → ℂ) 1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ absurd (φ.tsupport_subset h) (by simp)
  have h_e1 : eLpNorm (⇑f - g) 2 unitMeasure ≤ ENNReal.ofReal (ε / 6) := by
    have hcongr : eLpNorm ((Ioo (0 : ℝ) 1).indicator (⇑f : ℝ → ℂ) - g) 2 unitMeasure =
        eLpNorm (⇑f - g) 2 unitMeasure := by
      refine eLpNorm_congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦ by simp [indicator_of_mem hx]
    rw [← hcongr]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hfg
  have h_e2 : eLpNorm (g - gδ) 2 unitMeasure ≤ ENNReal.ofReal (ε / 6) := by
    let S : Set ℝ := Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1
    have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
    have hvanish : ∀ᵐ x ∂unitMeasure, x ∉ S → g x = gδ x := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun x hxIoo hxS ↦ ?_
      have hx_in : x ∈ Icc (2 * δ) (1 - 2 * δ) := by
        by_contra hnot
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · exact hxS (Or.inl ⟨hxIoo.1.le, h1.le⟩)
        · exact hxS (Or.inr ⟨h2.le, hxIoo.2.le⟩)
      simp [gδ, χ, cutoffUnit_one_of_mem hδ hx_in]
    have hle_S : eLpNorm (g - gδ) 2 unitMeasure ≤
        eLpNorm (S.indicator fun x ↦ g x - gδ x) 2 unitMeasure := by
      refine eLpNorm_mono_ae (hg_cont.sub hgδ_cont).aestronglyMeasurable ?_
      filter_upwards [hvanish] with x hx
      by_cases hxs : x ∈ S
      · simp [indicator_of_mem hxs]
      · simp [indicator_of_notMem hxs, hx hxs]
    have h_ind : eLpNorm (S.indicator fun x ↦ g x - gδ x) 2 unitMeasure ≤
        ENNReal.ofReal C * (unitMeasure S) ^ (1 / 2 : ℝ) := by
      have h_b : ∀ x ∈ S, ‖g x - gδ x‖ ≤ C := fun x _ ↦ by
        have hxb := cutoffUnit_bounds δ x
        have hc1 : ‖1 - (χ x : ℂ)‖ ≤ 1 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_le]
          exact ⟨by linarith [hxb.2], by linarith [hxb.1]⟩
        calc ‖g x - gδ x‖ = ‖(1 - (χ x : ℂ)) * g x‖ := by congr 1; dsimp [gδ]; ring
          _ = ‖1 - (χ x : ℂ)‖ * ‖g x‖ := norm_mul _ _
          _ ≤ 1 * C := mul_le_mul hc1 (hCg x) (norm_nonneg _) zero_le_one
          _ = C := one_mul C
      have hconst : eLpNorm (S.indicator fun _ : ℝ ↦ C) 2 unitMeasure ≤
          ENNReal.ofReal C * (unitMeasure S) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_indicator_const hS_meas.nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top]
        simp [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal hC_pos.le, one_div]
      refine (eLpNorm_mono ((hg_cont.sub hgδ_cont).aestronglyMeasurable.indicator hS_meas)
        fun x ↦ ?_).trans hconst
      by_cases hxs : x ∈ S
      · simp only [indicator_of_mem hxs, Real.norm_of_nonneg hC_pos.le]; exact h_b x hxs
      · simp [indicator_of_notMem hxs]
    have hμS : unitMeasure S ≤ ENNReal.ofReal (4 * δ) := by
      refine (Measure.restrict_le_self S).trans ((measure_union_le _ _).trans ?_)
      have h3 : volume (Icc (0 : ℝ) (2 * δ)) = ENNReal.ofReal (2 * δ) := by
        rw [Real.volume_Icc]; congr 1; ring
      have h4 : volume (Icc (1 - 2 * δ) 1) = ENNReal.ofReal (2 * δ) := by
        rw [Real.volume_Icc]; congr 1; ring
      rw [h3, h4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (hle_S.trans h_ind).trans ?_
    calc ENNReal.ofReal C * (unitMeasure S) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal C * (ENNReal.ofReal (4 * δ)) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (C * Real.sqrt (4 * δ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul hC_pos.le, ← Real.sqrt_eq_rpow]
      _ ≤ ENNReal.ofReal (ε / 6) := by
          rw [ENNReal.ofReal_le_ofReal_iff (by positivity)]
          have hδ_le : δ ≤ (ε / (12 * C)) ^ 2 := min_le_right _ _
          calc C * Real.sqrt (4 * δ) ≤ C * Real.sqrt (4 * (ε / (12 * C)) ^ 2) := by gcongr
            _ = C * (2 * (ε / (12 * C))) := by
                rw [show 4 * (ε / (12 * C)) ^ 2 = (2 * (ε / (12 * C))) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)]
            _ = ε / 6 := by have hCne : C ≠ 0 := hC_pos.ne'; field_simp [hCne]; ring
  have h_e3 : eLpNorm (gδ - (φ : ℝ → ℂ)) 2 unitMeasure ≤ ENNReal.ofReal (ε / 6) := by
    have hconst : eLpNorm (fun _ : ℝ ↦ (ε / 6 : ℝ)) 2 unitMeasure ≤ ENNReal.ofReal (ε / 6) := by
      have hm : (unitMeasure univ) = 1 := by simp
      rw [eLpNorm_const' (ε / 6 : ℝ) (by norm_num) ENNReal.ofNat_ne_top, hm,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (by positivity)]
    refine (eLpNorm_mono (hgδ_cont.sub φ.continuous).aestronglyMeasurable fun x ↦ ?_).trans hconst
    rw [Real.norm_of_nonneg (by positivity), Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact hφ_dist x
  have hnorm_le : ‖hφ_memLp.toLp (φ : ℝ → ℂ) - f‖ ≤ ε / 2 := by
    rw [norm_sub_rev, Lp.norm_def]
    have hae : (⇑(f - hφ_memLp.toLp (φ : ℝ → ℂ)) : ℝ → ℂ) =ᵐ[unitMeasure]
        (⇑f : ℝ → ℂ) - (φ : ℝ → ℂ) := by
      filter_upwards [Lp.coeFn_sub f (hφ_memLp.toLp (φ : ℝ → ℂ)), hφ_memLp.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae hae]
    have hsum : eLpNorm (⇑f - (φ : ℝ → ℂ)) 2 unitMeasure ≤ ENNReal.ofReal (ε / 2) :=
      (eLpNorm_sub_le_three (by positivity) (by positivity) (by positivity) h_e1 h_e2 h_e3).trans_eq
        (by congr 1; ring)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ⟨hφ_memLp.toLp (φ : ℝ → ℂ), Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith),
    ⟨isInH1Unit_of_isInH1Interval hφ_h1int,
      (unitTrace0_of_isInH1Interval hφ_h1int).trans hφ0,
      (unitTrace1_of_isInH1Interval hφ_h1int).trans hφ1⟩⟩

/-- **2×2 dual-bump domain density criterion**: given a subspace `V ≤ H`, two linear functionals
`t₁, t₂ : V →ₗ[ℂ] ℂ` whose common kernel is dense in `H`, and dual sequences `d₁, d₂ : ℕ → V`
tending to `0` in `H`, the boundary-coupled subspace `{x ∈ V | t₁ x = f₁ x ∧ t₂ x = f₂ x}` is
dense in `H` for any bounded linear functionals `f₁, f₂ : H →L[ℂ] ℂ`. -/
theorem dense_ker_two_trace_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (t₁ t₂ : V →ₗ[ℂ] ℂ) (f₁ f₂ : H →L[ℂ] ℂ)
    (h0 : Dense {x : H | ∃ hx : x ∈ V, t₁ ⟨x, hx⟩ = 0 ∧ t₂ ⟨x, hx⟩ = 0})
    (hd₁ : ∃ d : ℕ → V, Tendsto (fun n ↦ (d n : H)) atTop (𝓝 0) ∧
      ∀ n, t₁ (d n) = 1 ∧ t₂ (d n) = 0)
    (hd₂ : ∃ d : ℕ → V, Tendsto (fun n ↦ (d n : H)) atTop (𝓝 0) ∧
      ∀ n, t₁ (d n) = 0 ∧ t₂ (d n) = 1) :
    Dense {x : H | ∃ hx : x ∈ V, t₁ ⟨x, hx⟩ = f₁ x ∧ t₂ ⟨x, hx⟩ = f₂ x} := by
  obtain ⟨d₁, hd₁_lim, hd₁_val⟩ := hd₁
  obtain ⟨d₂, hd₂_lim, hd₂_val⟩ := hd₂
  refine Metric.dense_iff.2 fun y ε hε ↦ ?_
  obtain ⟨z₀, hz₀_dist, ⟨hz₀V, hz₀1, hz₀2⟩⟩ :=
    Metric.dense_iff.1 h0 y (ε / 2) (half_pos hε)
  rw [Metric.mem_ball] at hz₀_dist
  let c₁ : ℂ := f₁ z₀
  let c₂ : ℂ := f₂ z₀
  let m₁₁ : ℕ → ℂ := fun n ↦ 1 - f₁ (d₁ n : H)
  let m₁₂ : ℕ → ℂ := fun n ↦ -f₁ (d₂ n : H)
  let m₂₁ : ℕ → ℂ := fun n ↦ -f₂ (d₁ n : H)
  let m₂₂ : ℕ → ℂ := fun n ↦ 1 - f₂ (d₂ n : H)
  let det : ℕ → ℂ := fun n ↦ m₁₁ n * m₂₂ n - m₁₂ n * m₂₁ n
  have hm₁₁ : Tendsto m₁₁ atTop (𝓝 1) := by
    simpa [m₁₁] using tendsto_const_nhds.sub (f₁.continuous.tendsto 0 |>.comp hd₁_lim)
  have hm₁₂ : Tendsto m₁₂ atTop (𝓝 0) := by
    simpa [m₁₂] using (f₁.continuous.tendsto 0 |>.comp hd₂_lim).neg
  have hm₂₁ : Tendsto m₂₁ atTop (𝓝 0) := by
    simpa [m₂₁] using (f₂.continuous.tendsto 0 |>.comp hd₁_lim).neg
  have hm₂₂ : Tendsto m₂₂ atTop (𝓝 1) := by
    simpa [m₂₂] using tendsto_const_nhds.sub (f₂.continuous.tendsto 0 |>.comp hd₂_lim)
  have hdet : Tendsto det atTop (𝓝 1) := by
    simpa [det] using (hm₁₁.mul hm₂₂).sub (hm₁₂.mul hm₂₁)
  let a : ℕ → ℂ := fun n ↦ (m₂₂ n * c₁ - m₁₂ n * c₂) / det n
  let b : ℕ → ℂ := fun n ↦ (m₁₁ n * c₂ - m₂₁ n * c₁) / det n
  have ha : Tendsto a atTop (𝓝 c₁) := by
    have hnum : Tendsto (fun n ↦ m₂₂ n * c₁ - m₁₂ n * c₂) atTop (𝓝 c₁) := by
      simpa using (hm₂₂.mul tendsto_const_nhds).sub (hm₁₂.mul tendsto_const_nhds)
    have ha' : Tendsto (fun n ↦ (m₂₂ n * c₁ - m₁₂ n * c₂) / det n) atTop (𝓝 (c₁ / 1)) :=
      hnum.div hdet one_ne_zero
    simpa [a] using ha'
  have hb : Tendsto b atTop (𝓝 c₂) := by
    have hnum : Tendsto (fun n ↦ m₁₁ n * c₂ - m₂₁ n * c₁) atTop (𝓝 c₂) := by
      simpa using (hm₁₁.mul tendsto_const_nhds).sub (hm₂₁.mul tendsto_const_nhds)
    have hb' : Tendsto (fun n ↦ (m₁₁ n * c₂ - m₂₁ n * c₁) / det n) atTop (𝓝 (c₂ / 1)) :=
      hnum.div hdet one_ne_zero
    simpa [b] using hb'
  let z : ℕ → V := fun n ↦ ⟨z₀, hz₀V⟩ + a n • d₁ n + b n • d₂ n
  have hz_lim : Tendsto (fun n ↦ (z n : H)) atTop (𝓝 z₀) := by
    have h1 : Tendsto (fun n ↦ a n • (d₁ n : H)) atTop (𝓝 0) := by
      simpa using ha.smul hd₁_lim
    have h2 : Tendsto (fun n ↦ b n • (d₂ n : H)) atTop (𝓝 0) := by
      simpa using hb.smul hd₂_lim
    simpa [z] using (tendsto_const_nhds.add h1).add h2
  have hev_det : ∀ᶠ n in atTop, det n ≠ 0 := hdet.eventually_ne one_ne_zero
  have hev_dist : ∀ᶠ n in atTop, dist (z n : H) z₀ < ε / 2 :=
    hz_lim.eventually (ball_mem_nhds z₀ (half_pos hε))
  obtain ⟨N, hdetN, hdistN⟩ := (hev_det.and hev_dist).exists
  refine ⟨(z N : H), Metric.mem_ball.2 ((dist_triangle (z N : H) z₀ y).trans_lt (by linarith)),
    ⟨(z N).2, ?_, ?_⟩⟩
  · have hdt1 : t₁ (z N) = a N := by
      simp only [z, map_add, map_smul, smul_eq_mul, hz₀1, (hd₁_val N).1, (hd₂_val N).1]
      ring
    have hf1 : f₁ (z N : H) = c₁ + a N * f₁ (d₁ N : H) + b N * f₁ (d₂ N : H) := by
      simp only [z, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul, c₁]
    rw [hdt1, hf1]
    have hs1 : m₁₁ N * a N + m₁₂ N * b N = c₁ := by
      dsimp only [a, b]; field_simp [hdetN]; dsimp only [det]; ring
    dsimp only [m₁₁, m₁₂] at hs1; linear_combination hs1
  · have hdt2 : t₂ (z N) = b N := by
      simp only [z, map_add, map_smul, smul_eq_mul, hz₀2, (hd₁_val N).2, (hd₂_val N).2]
      ring
    have hf2 : f₂ (z N : H) = c₂ + a N * f₂ (d₁ N : H) + b N * f₂ (d₂ N : H) := by
      simp only [z, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul, c₂]
    rw [hdt2, hf2]
    have hs2 : m₂₁ N * a N + m₂₂ N * b N = c₂ := by
      dsimp only [a, b]; field_simp [hdetN]; dsimp only [det]; ring
    dsimp only [m₂₁, m₂₂] at hs2; linear_combination hs2

end TraceZeroDensity

end

end Papers.arxiv_2312_15775
