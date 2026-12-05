module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Konstantinos Metaxas, Lampros Flokas, Georgios Piliouras, "Chaos persists in large-scale
   multi-agent learning despite adaptive learning rates", arXiv:2306.01032 (v2),
   https://arxiv.org/abs/2306.01032. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01032.MwuCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fixed-Rate MWU Dynamics: Structure, Perpetual Sets, Absorption, and Volume Expansion

Formalization of Section 3 (`Body/FixedRate.tex`) and Appendix A
(`Appendix/OmittedProofsFixedRate.tex`, lines 39--409) of `arXiv:2306.01032v2` under standard
Lean axioms:

1. **Structural ordering and limits (`lemma:structure`)**: derivatives, strict monotonicity,
   and limits of `xMax`, `xMin`, `fMin`, `fMax`, plus `aThreshold b` and `mwuMap_structure`.
2. **Perpetual and absorbing sets (`lemma:perpetual`, `lemma:absorbption`)**: surjectivity of
   `mwuMap a b` on `perpetualSet a b` for $a > a_b$ and uniform finite-time absorption of
   compact $[\gamma, \zeta] \subset (0, 1)$ into `perpetualSet a b` for $a > s_b$.
3. **Period-two dichotomy and exclusion (`app:claim:period-two`,
   `app:lemma:period-two-trajectory`)**: orbits of continuous antitone maps on `[u, v]` converge
   to a fixed point or a 2-cycle (`antitoneOn_orbit_fixedPt_or_periodTwo`), and for $a > l_b$ no
   2-cycle lies inside `decreasingInterval a` (`no_periodTwo_in_decreasingInterval`).
4. **Instability and volume expansion (`app:lemma:instability_of_b`, `lemma:basis-expansion`,
   `thm:volume-expansion`)**: repelling derivative and countable fibers give a.e. escape
   (`instability_of_b`), finite-time escape from `decreasingInterval a`, expansion onto
   `perpetualSet a b` (`volume_expansion`), and a one-sided counterexample.

## Main declarations

- `Papers.«arxiv-2306.01032».aThreshold`, `mwuMap_structure`, `lemma_structure`,
  `mwuMap_perpetual`, `mwuMap_absorption_uniform`, `mwuMap_absorption`
- `Papers.«arxiv-2306.01032».antitoneOn_orbit_fixedPt_or_periodTwo`, `lThreshold`,
  `no_periodTwo_in_decreasingInterval`
- `Papers.«arxiv-2306.01032».kThreshold`, `exists_nhd_escapes_and_tendsto_b_imp`,
  `instability_of_b`, `zThreshold`, `vThreshold`, `volume_expansion_decreasingInterval`,
  `volume_expansion`, `counterexample_volume_expansion_oneSided`

## Source correspondence

- `Body/FixedRate.tex` (`arXiv:2306.01032v2`):
  `lemma:structure` (18--24), `lemma:perpetual` (47--52), `lemma:absorbption` (59--63),
  `thm:volume-expansion` (98--104).
- `Appendix/OmittedProofsFixedRate.tex`:
  `app:lemma:structure` (39--76), `app:lemma:perpetual` (121--129),
  `app:lemma:absorbption` (134--169), `app:claim:period-two` (173--199),
  `app:lemma:period-two-trajectory` (202--323), `app:lemma:instability_of_b` (326--338),
  `lemma:basis-expansion` (342--389), `app:thm:volume-expansion` (392--409).

## Formalization notes

In `Body/FixedRate.tex` Theorem `thm:volume-expansion` (line 100) and
`Appendix/OmittedProofsFixedRate.tex` Theorem `app:thm:volume-expansion` (line 394), the
inclusion $\{b\} \subset [\gamma, \delta]$ must mean $b \in (\gamma, \delta)$ rather than a
one-sided interval $[b, \delta]$; `counterexample_volume_expansion_oneSided` witnesses failure
for $[1/2, x_{\min}(a)]$ at $b = 1/2$.
-/

public section

namespace Papers.arxiv_2306_01032

open Set Function Filter Topology MeasureTheory

/-! ### 1. Structure, monotonicity, and limits of critical points and extrema -/

section StructureLemma

private lemma hasDerivAt_sqrt_disc {a : ℝ} (ha : 4 < a) :
    HasDerivAt (fun α : ℝ ↦ Real.sqrt (1 / 4 - 1 / α))
      (1 / (2 * a ^ 2 * Real.sqrt (1 / 4 - 1 / a))) a := by
  have hdisc : HasDerivAt (fun α : ℝ ↦ 1 / 4 - 1 / α) (1 / a ^ 2) a := by
    convert (hasDerivAt_const a (1 / 4 : ℝ)).sub ((hasDerivAt_id' a).inv (by linarith)) using 1
    · ext α; simp [one_div]
    · ring
  have hpos : 0 < 1 / 4 - 1 / a := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) ha)
  convert (Real.hasDerivAt_sqrt hpos.ne').comp a hdisc using 1
  · ext α; rfl
  · ring

theorem hasDerivAt_xMax {a : ℝ} (ha : 4 < a) :
    HasDerivAt xMax (-(1 / (2 * a ^ 2 * Real.sqrt (1 / 4 - 1 / a)))) a := by
  convert (hasDerivAt_const a (1 / 2 : ℝ)).sub (hasDerivAt_sqrt_disc ha) using 1
  · ext α; simp [xMax_def]
  · simp

theorem hasDerivAt_xMin {a : ℝ} (ha : 4 < a) :
    HasDerivAt xMin (1 / (2 * a ^ 2 * Real.sqrt (1 / 4 - 1 / a))) a := by
  convert (hasDerivAt_const a (1 / 2 : ℝ)).add (hasDerivAt_sqrt_disc ha) using 1
  · ext α; simp [xMin_def]
  · simp

theorem strictAntiOn_xMax_Ioi_four : StrictAntiOn xMax (Ioi 4) := fun a₁ ha₁ a₂ ha₂ hlt ↦ by
  have hlt1 : 1 / a₂ < 1 / a₁ := one_div_lt_one_div_of_lt (by linarith [mem_Ioi.mp ha₁]) hlt
  have hnonneg : 0 ≤ 1 / 4 - 1 / a₁ :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) (mem_Ioi.mp ha₁).le)
  simp only [xMax_def]; linarith [Real.sqrt_lt_sqrt hnonneg (by linarith :
    1 / 4 - 1 / a₁ < 1 / 4 - 1 / a₂)]

theorem strictMonoOn_xMin_Ioi_four : StrictMonoOn xMin (Ioi 4) := fun a₁ ha₁ a₂ ha₂ hlt ↦
  by linarith [strictAntiOn_xMax_Ioi_four ha₁ ha₂ hlt, xMax_add_xMin a₁, xMax_add_xMin a₂]

theorem tendsto_xMax_zero : Tendsto xMax atTop (𝓝 0) := by
  have hdisc : Tendsto (fun a : ℝ ↦ (1 / 4 : ℝ) - 1 / a) atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsqrt : Tendsto (fun a : ℝ ↦ Real.sqrt ((1 / 4 : ℝ) - 1 / a)) atTop (𝓝 (1 / 2 : ℝ)) :=
    hs ▸ (Real.continuous_sqrt.tendsto (1 / 4 : ℝ)).comp hdisc
  have hsub : Tendsto (fun a ↦ (1 / 2 : ℝ) - Real.sqrt ((1 / 4 : ℝ) - 1 / a)) atTop (𝓝 0) :=
    by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hsqrt
  exact hsub.congr fun a ↦ (xMax_def a).symm

theorem tendsto_xMin_one : Tendsto xMin atTop (𝓝 1) := by
  simpa [one_sub_xMax] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_xMax_zero

private lemma hasDerivAt_mwuMap_critical {a b : ℝ} (c : ℝ → ℝ) {dc : ℝ}
    (hc_deriv : HasDerivAt c dc a) (hc_mem : c a ∈ Icc (0 : ℝ) 1)
    (hc_crit : a * (c a) ^ 2 - a * (c a) + 1 = 0) :
    HasDerivAt (fun α ↦ mwuMap α b (c α))
      ((-c a * (1 - c a) * (c a - b) * Real.exp (a * (c a - b))) /
        (c a + (1 - c a) * Real.exp (a * (c a - b))) ^ 2) a := by
  have hexp : HasDerivAt (fun α ↦ α * (c α - b)) ((c a - b) + a * dc) a := by
    convert (hasDerivAt_id' a).mul (hc_deriv.sub_const b) using 1; ring
  have h1sub : HasDerivAt (fun α ↦ 1 - c α) (-dc) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub hc_deriv using 1; simp
  convert hc_deriv.div (hc_deriv.add (h1sub.mul hexp.exp))
      (mwuMap_denom_pos hc_mem a b).ne' using 1
  · ext α; simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply]; exact mwuMap_def α b (c α)
  · dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [show dc * (c a + (1 - c a) * Real.exp (a * (c a - b))) -
        c a * (dc + (-dc * Real.exp (a * (c a - b)) +
          (1 - c a) * (Real.exp (a * (c a - b)) * ((c a - b) + a * dc)))) =
        (-c a * (1 - c a) * (c a - b) * Real.exp (a * (c a - b))) +
          dc * Real.exp (a * (c a - b)) * (a * (c a) ^ 2 - a * c a + 1) by ring, hc_crit]
    ring

theorem hasDerivAt_fMin {a b : ℝ} (ha : 4 < a) :
    HasDerivAt (fun α ↦ fMin α b)
      ((-xMin a * (1 - xMin a) * (xMin a - b) * Real.exp (a * (xMin a - b))) /
        (xMin a + (1 - xMin a) * Real.exp (a * (xMin a - b))) ^ 2) a := by
  obtain ⟨_, _, _, hxm_one⟩ := xMax_bounds ha
  simpa [fMin_def] using hasDerivAt_mwuMap_critical xMin (hasDerivAt_xMin ha)
    ⟨by linarith [(xMax_bounds ha).2.2.1], hxm_one.le⟩
    (by rw [quad_eq_mul_xMax_xMin ha (xMin a), sub_self, mul_zero])

theorem hasDerivAt_fMax {a b : ℝ} (ha : 4 < a) :
    HasDerivAt (fun α ↦ fMax α b)
      ((-xMax a * (1 - xMax a) * (xMax a - b) * Real.exp (a * (xMax a - b))) /
        (xMax a + (1 - xMax a) * Real.exp (a * (xMax a - b))) ^ 2) a := by
  obtain ⟨hxM_pos, hxM_half, _, _⟩ := xMax_bounds ha
  simpa [fMax_def] using hasDerivAt_mwuMap_critical xMax (hasDerivAt_xMax ha)
    ⟨hxM_pos.le, by linarith⟩
    (by rw [quad_eq_mul_xMax_xMin ha (xMax a), sub_self, mul_zero, zero_mul])

theorem continuousOn_fMin_Ioi_four (b : ℝ) : ContinuousOn (fun a ↦ fMin a b) (Ioi 4) :=
  fun _ ha ↦ (hasDerivAt_fMin (mem_Ioi.mp ha)).continuousAt.continuousWithinAt

theorem continuousOn_fMax_Ioi_four (b : ℝ) : ContinuousOn (fun a ↦ fMax a b) (Ioi 4) :=
  fun _ ha ↦ (hasDerivAt_fMax (mem_Ioi.mp ha)).continuousAt.continuousWithinAt

theorem strictAntiOn_fMin {b : ℝ} (hb : b ∈ Ioo 0 1) :
    StrictAntiOn (fun a ↦ fMin a b) (Ioi (sThreshold b)) := by
  have hs4 : 4 < sThreshold b := four_lt_sThreshold hb
  refine strictAntiOn_of_deriv_neg (convex_Ioi (sThreshold b))
    ((continuousOn_fMin_Ioi_four b).mono (Ioi_subset_Ioi hs4.le)) fun a ha ↦ ?_
  rw [interior_Ioi, mem_Ioi] at ha
  have ha4 : 4 < a := hs4.trans ha
  obtain ⟨_, _, hxm_half, hxm_one⟩ := xMax_bounds ha4
  obtain ⟨_, hbxm⟩ := xMax_lt_and_lt_xMin hb ha
  rw [(hasDerivAt_fMin ha4).deriv]
  have hnum : 0 < xMin a * (1 - xMin a) * (xMin a - b) * Real.exp (a * (xMin a - b)) :=
    mul_pos (mul_pos (mul_pos (by linarith) (sub_pos.mpr hxm_one)) (sub_pos.mpr hbxm))
      (Real.exp_pos _)
  exact div_neg_of_neg_of_pos (by linarith)
    (sq_pos_of_pos (mwuMap_denom_pos ⟨by linarith, hxm_one.le⟩ a b))

private lemma sThreshold_one_sub (b : ℝ) : sThreshold (1 - b) = sThreshold b := by
  simp only [sThreshold_def]; ring_nf

theorem strictMonoOn_fMax {b : ℝ} (hb : b ∈ Ioo 0 1) :
    StrictMonoOn (fun a ↦ fMax a b) (Ioi (sThreshold b)) := by
  have hanti := strictAntiOn_fMin ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩
  rw [sThreshold_one_sub] at hanti
  have hfn : ∀ a > sThreshold b, fMax a b = 1 - fMin a (1 - b) := fun a ha ↦ by
    simpa [sub_sub_cancel] using fMax_one_sub ((four_lt_sThreshold hb).trans ha) (1 - b)
  intro a₁ ha₁ a₂ ha₂ hlt
  linarith [hfn a₁ ha₁, hfn a₂ ha₂, hanti ha₁ ha₂ hlt]

private lemma tendsto_pow_mul_exp_neg_const {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun a : ℝ ↦ a ^ n * Real.exp (-c * a)) atTop (𝓝 0) := by
  rw [show (fun a : ℝ ↦ a ^ n * Real.exp (-c * a)) =
      fun a : ℝ ↦ (1 / c ^ n) * ((c * a) ^ n * Real.exp (-(c * a))) by
    ext a; rw [mul_pow]; field_simp [hc.ne']]
  simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hc)).const_mul (1 / c ^ n)

private lemma eventually_fMin_lt_inv {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∀ᶠ a in atTop, fMin a b < 1 / a := by
  let c : ℝ := (1 - b) / 2
  have hc : 0 < c := by simp only [c]; linarith [hb.2]
  filter_upwards [eventually_gt_atTop (4 : ℝ),
    tendsto_xMin_one.eventually (Ioi_mem_nhds (by linarith [hb.2] : (1 + b) / 2 < 1)),
    (tendsto_pow_mul_exp_neg_const hc 2).eventually (Iio_mem_nhds zero_lt_one)] with a ha4 hxm ha2
  obtain ⟨hxM_pos, _, _, hxm_one⟩ := xMax_bounds ha4
  have h1m : 1 - xMin a = xMax a := one_sub_xMin a
  have ha_pos : 0 < a := by linarith
  have hrem : 0 < (1 - xMin a) * Real.exp (a * (xMin a - b)) :=
    mul_pos (by rw [h1m]; exact hxM_pos) (Real.exp_pos _)
  have hstep1 : fMin a b < (xMin a / xMax a) * Real.exp (-(a * (xMin a - b))) := by
    rw [fMin_def, mwuMap_def]
    refine (div_lt_div_of_pos_left (by linarith) hrem
      (lt_add_of_pos_left _ (by linarith))).trans_eq ?_
    rw [h1m, Real.exp_neg]; field_simp [hxM_pos.ne', (Real.exp_pos _).ne']
  have hratio : xMin a / xMax a < a := by
    rw [div_lt_iff₀ hxM_pos]
    exact hxm_one.trans ((by field_simp [ha_pos.ne'] : (1 : ℝ) = a * (1 / a)).trans_lt
      (mul_lt_mul_of_pos_left (inv_lt_xMax_and_xMax_lt_two_div ha4).1 ha_pos))
  have hstep3 : (xMin a / xMax a) * Real.exp (-(a * (xMin a - b))) < a * Real.exp (-c * a) :=
    (mul_lt_mul_of_pos_right hratio (Real.exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp only [c]; nlinarith)) ha_pos.le)
  have hstep4 : a * Real.exp (-c * a) < 1 / a := (lt_div_iff₀ ha_pos).mpr <| by
    linarith [show a * Real.exp (-c * a) * a = a ^ 2 * Real.exp (-c * a) by ring]
  linarith

private lemma exists_aThreshold (b : ℝ) :
    ∃ A > sThreshold b, b ∈ Ioo (0 : ℝ) 1 →
      ∀ a > A, fMin a b < xMax a ∧ xMin a < fMax a b := by
  by_cases hb : b ∈ Ioo (0 : ℝ) 1
  · have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩
    obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (sThreshold b)).and
      ((eventually_fMin_lt_inv hb).and (eventually_fMin_lt_inv hb')))
    refine ⟨max A₀ (sThreshold b) + 1, by linarith [le_max_right A₀ (sThreshold b)],
      fun _ a ha ↦ ?_⟩
    obtain ⟨has, hf1, hf2⟩ := hA₀ a (by linarith [le_max_left A₀ (sThreshold b)])
    have ha4 : 4 < a := (four_lt_sThreshold hb).trans has
    have hxM_inv := (inv_lt_xMax_and_xMax_lt_two_div ha4).1
    have hfmax_eq : fMax a b = 1 - fMin a (1 - b) := by
      simpa [sub_sub_cancel] using fMax_one_sub ha4 (1 - b)
    exact ⟨hf1.trans hxM_inv, by rw [hfmax_eq, ← one_sub_xMax a]; linarith [hf2.trans hxM_inv]⟩
  · exact ⟨sThreshold b + 1, by linarith, fun h ↦ absurd h hb⟩

/-- Critical threshold $a_b > s_b$ (`Body/FixedRate.tex`, line 19). -/
noncomputable def aThreshold (b : ℝ) : ℝ := Classical.choose (exists_aThreshold b)

theorem sThreshold_lt_aThreshold {b : ℝ} (_hb : b ∈ Ioo 0 1) : sThreshold b < aThreshold b :=
  (Classical.choose_spec (exists_aThreshold b)).1

theorem mwuMap_structure {b : ℝ} (hb : b ∈ Ioo 0 1) {a : ℝ} (ha : aThreshold b < a) :
    fMin a b < xMax a ∧ xMax a < b ∧ b < xMin a ∧ xMin a < fMax a b := by
  have hspec := (Classical.choose_spec (exists_aThreshold b)).2 hb a ha
  obtain ⟨hxMb, hbxm⟩ := xMax_lt_and_lt_xMin hb ((sThreshold_lt_aThreshold hb).trans ha)
  exact ⟨hspec.1, hxMb, hbxm, hspec.2⟩

/-- **Lemma 3.1** (`lemma:structure`, `app:lemma:structure`). -/
theorem lemma_structure {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∃ a_b > sThreshold b,
      (∀ a > a_b, fMin a b < xMax a ∧ xMax a < b ∧ b < xMin a ∧ xMin a < fMax a b) ∧
      StrictAntiOn (fun a ↦ fMin a b) (Ioi a_b) ∧
      StrictMonoOn (fun a ↦ fMax a b) (Ioi a_b) :=
  ⟨aThreshold b, sThreshold_lt_aThreshold hb, fun _ ha ↦ mwuMap_structure hb ha,
    (strictAntiOn_fMin hb).mono (Ioi_subset_Ioi (sThreshold_lt_aThreshold hb).le),
    (strictMonoOn_fMax hb).mono (Ioi_subset_Ioi (sThreshold_lt_aThreshold hb).le)⟩

theorem tendsto_fMin_zero {b : ℝ} (hb : b ∈ Ioo 0 1) :
    Tendsto (fun a ↦ fMin a b) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_xMax_zero
    ((eventually_gt_atTop (4 : ℝ)).mono fun _ ha4 ↦ (fMin_pos_and_fMax_lt_one ha4 b).1.le)
    ((eventually_gt_atTop (aThreshold b)).mono fun _ ha ↦ (mwuMap_structure hb ha).1.le)

theorem tendsto_fMax_one {b : ℝ} (hb : b ∈ Ioo 0 1) :
    Tendsto (fun a ↦ fMax a b) atTop (𝓝 1) := by
  have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩
  have ht : Tendsto (fun a ↦ 1 - fMin a (1 - b)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_fMin_zero hb')
  exact ht.congr' ((eventually_gt_atTop (4 : ℝ)).mono fun _ ha4 ↦ by
    simpa [sub_sub_cancel] using (fMax_one_sub ha4 (1 - b)).symm)

end StructureLemma

/-! ### 2. Perpetual and absorbing sets (`lemma:perpetual`, `lemma:absorbption`) -/

section PerpetualAndAbsorption

/-- **Lemma 3.3** (`lemma:perpetual`, `app:lemma:perpetual`): for $a > a_b$,
$f(\mathcal{F}(a), a, b) = \mathcal{F}(a)$. -/
theorem mwuMap_perpetual {a b : ℝ} (hb : b ∈ Ioo 0 1) (ha : aThreshold b < a) :
    (mwuMap a b) '' perpetualSet a b = perpetualSet a b := by
  have has : sThreshold b < a := (sThreshold_lt_aThreshold hb).trans ha
  refine subset_antisymm (mapsTo_iff_image_subset.mp (mapsTo_perpetualSet hb has)) ?_
  obtain ⟨hfM, _, _, hxm⟩ := mwuMap_structure hb ha
  obtain ⟨hxM0, _, _, hxm1⟩ := xMax_bounds ((four_lt_sThreshold hb).trans has)
  have hiv := intermediate_value_Icc' (by linarith : xMax a ≤ xMin a)
    ((continuousOn_mwuMap a b).mono (Icc_subset_Icc hxM0.le hxm1.le))
  rw [← fMin_def a b, ← fMax_def a b, ← perpetualSet_def a b] at hiv
  exact hiv.trans (image_mono ((perpetualSet_def a b).symm ▸ Icc_subset_Icc hfM.le hxm.le))

private lemma mwuMap_absorption_left {a b γ : ℝ} (hb : b ∈ Ioo 0 1) (ha : sThreshold b < a)
    (hγ0 : 0 < γ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ x₀ ∈ Icc γ (fMax a b), (mwuMap a b)^[n] x₀ ∈ perpetualSet a b := by
  obtain ⟨hfMin_b, _⟩ := fMin_lt_and_lt_fMax hb ha
  by_cases hγf : fMin a b ≤ γ
  · exact ⟨0, fun n _ x₀ hx₀ ↦ (mapsTo_perpetualSet hb ha).iterate n
      (mem_perpetualSet_iff.mpr ⟨hγf.trans hx₀.1, hx₀.2⟩)⟩
  · push Not at hγf
    obtain ⟨x_min, hx_min, h_isMin⟩ := isCompact_Icc.exists_isMinOn ⟨γ, le_rfl, hγf.le⟩
      (((continuousOn_mwuMap a b).mono
        (Icc_subset_Icc hγ0.le (hfMin_b.le.trans hb.2.le))).sub continuousOn_id)
    let ξ : ℝ := mwuMap a b x_min - x_min
    have hξ_pos : 0 < ξ := sub_pos.mpr (lt_mwuMap_of_lt
      (by linarith [four_lt_sThreshold hb]) (hγ0.trans_le hx_min.1)
      (hx_min.2.trans_lt hfMin_b) ((hx_min.2.trans_lt hfMin_b).trans hb.2))
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((fMin a b - γ) / ξ)
    have hn₁_gt : fMin a b < γ + (n₁ : ℝ) * ξ := by linarith [(div_lt_iff₀ hξ_pos).mp hn₁]
    refine ⟨n₁, fun n hn x₀ hx₀ ↦ ?_⟩
    have h_step : ∀ k : ℕ, (mwuMap a b)^[k] x₀ ∈ perpetualSet a b ∨
        (mwuMap a b)^[k] x₀ ∈ Ico (γ + (k : ℝ) * ξ) (fMin a b) := by
      intro k; induction k with
      | zero =>
        rcases le_or_gt (fMin a b) x₀ with h | h
        · exact Or.inl (mem_perpetualSet_iff.mpr ⟨h, hx₀.2⟩)
        · simpa using Or.inr ⟨hx₀.1, h⟩
      | succ k ih =>
        rcases ih with hperp | hk
        · exact Or.inl (Function.iterate_succ_apply' (mwuMap a b) k x₀ ▸
            mapsTo_perpetualSet hb ha hperp)
        · have hlo : γ ≤ (mwuMap a b)^[k] x₀ :=
            le_trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg hξ_pos.le)) hk.1
          have hnext := mwuMap_mem_Ioc_of_lt_fMin hb ha ⟨hγ0.trans_le hlo, hk.2⟩
          have hgain : ξ ≤ mwuMap a b ((mwuMap a b)^[k] x₀) - (mwuMap a b)^[k] x₀ :=
            h_isMin ⟨hlo, hk.2.le⟩
          rw [Function.iterate_succ_apply']
          rcases le_or_gt (fMin a b) (mwuMap a b ((mwuMap a b)^[k] x₀)) with h | h
          · exact Or.inl (mem_perpetualSet_iff.mpr ⟨h, hnext.2⟩)
          · exact Or.inr ⟨by push_cast; linarith [hk.1, hgain], h⟩
    have h_n1 : (mwuMap a b)^[n₁] x₀ ∈ perpetualSet a b :=
      (h_step n₁).elim id fun hk ↦ absurd (hk.1.trans_lt hk.2) (not_lt.mpr hn₁_gt.le)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, Function.iterate_add_apply]; exact (mapsTo_perpetualSet hb ha).iterate m h_n1

/-- **Lemma 3.4 (uniform version)** (`lemma:absorbption`, `app:lemma:absorbption`). -/
theorem mwuMap_absorption_uniform {a b γ ζ : ℝ} (hb : b ∈ Ioo 0 1) (ha : sThreshold b < a)
    (hsub : Icc γ ζ ⊆ Ioo 0 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x₀ ∈ Icc γ ζ, (mwuMap a b)^[n] x₀ ∈ perpetualSet a b := by
  by_cases hne : γ ≤ ζ
  · have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha
    obtain ⟨n₁, hn₁⟩ := mwuMap_absorption_left hb ha (hsub ⟨le_rfl, hne⟩).1
    obtain ⟨n₂, hn₂⟩ := mwuMap_absorption_left ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩
      (by rwa [sThreshold_one_sub]) (sub_pos.mpr (hsub ⟨hne, le_rfl⟩).2)
    refine ⟨max n₁ n₂, fun n hn x₀ hx₀ ↦ ?_⟩
    rcases le_or_gt x₀ (fMax a b) with hx_le | hx_gt
    · exact hn₁ n ((le_max_left n₁ n₂).trans hn) x₀ ⟨hx₀.1, hx_le⟩
    · have hx_sub : 1 - x₀ ∈ Icc (1 - ζ) (fMax a (1 - b)) :=
        ⟨by linarith [hx₀.2], by rw [fMax_one_sub ha4]; linarith [(fMin_lt_fMax ha4 b).le]⟩
      have hperp := hn₂ n ((le_max_right n₁ n₂).trans hn) (1 - x₀) hx_sub
      rw [mem_perpetualSet_iff, fMin_one_sub ha4, fMax_one_sub ha4,
        iterate_mwuMap_one_sub (Ioo_subset_Icc_self (hsub hx₀)) a b n] at hperp
      exact mem_perpetualSet_iff.mpr ⟨by linarith [hperp.2], by linarith [hperp.1]⟩
  · exact ⟨0, fun _ _ _ hx₀ ↦ absurd (hx₀.1.trans hx₀.2) hne⟩

/-- **Lemma 3.4 (pointwise version)** (`lemma:absorbption`, `app:lemma:absorbption`). -/
theorem mwuMap_absorption {a b γ ζ : ℝ} (hb : b ∈ Ioo 0 1) (ha : sThreshold b < a)
    (hsub : Icc γ ζ ⊆ Ioo 0 1) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc γ ζ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (mwuMap a b)^[n] x₀ ∈ perpetualSet a b := by
  obtain ⟨n₀, hn₀⟩ := mwuMap_absorption_uniform hb ha hsub; exact ⟨n₀, fun n hn ↦ hn₀ n hn x₀ hx₀⟩

end PerpetualAndAbsorption

/-! ### 3. Period-two dichotomy and exclusion in `decreasingInterval` -/

section PeriodTwoExclusion

private lemma even_odd_mono_of_le {g : ℝ → ℝ} {u v x₀ : ℝ} (hg_anti : AntitoneOn g (Icc u v))
    (hx₀ : ∀ n : ℕ, g^[n] x₀ ∈ Icc u v) (h02 : x₀ ≤ g^[2] x₀) :
    Monotone (fun m ↦ g^[2 * m] x₀) := by
  have hstep : ∀ m : ℕ,
      g^[2 * m] x₀ ≤ g^[2 * (m + 1)] x₀ ∧ g^[2 * (m + 1) + 1] x₀ ≤ g^[2 * m + 1] x₀ :=
    fun m ↦ by induction m with
    | zero => exact ⟨h02, by simpa using hg_anti (hx₀ 0) (hx₀ 2) h02⟩
    | succ m ih =>
      have h_even : g^[2 * (m + 1)] x₀ ≤ g^[2 * (m + 2)] x₀ := by
        simpa [Nat.mul_add, Nat.add_assoc, Function.iterate_succ_apply'] using
          hg_anti (hx₀ (2 * (m + 1) + 1)) (hx₀ (2 * m + 1)) ih.2
      exact ⟨h_even, by
        simpa [Nat.mul_add, Nat.add_assoc, Function.iterate_succ_apply'] using
          hg_anti (hx₀ (2 * (m + 1))) (hx₀ (2 * (m + 2))) h_even⟩
  exact monotone_nat_of_le_succ fun m ↦ (hstep m).1

private lemma even_anti_of_ge {g : ℝ → ℝ} {u v x₀ : ℝ} (hg_anti : AntitoneOn g (Icc u v))
    (hx₀ : ∀ n : ℕ, g^[n] x₀ ∈ Icc u v) (h20 : g^[2] x₀ ≤ x₀) :
    Antitone (fun m ↦ g^[2 * m] x₀) := by
  have hstep : ∀ m : ℕ,
      g^[2 * (m + 1)] x₀ ≤ g^[2 * m] x₀ ∧ g^[2 * m + 1] x₀ ≤ g^[2 * (m + 1) + 1] x₀ :=
    fun m ↦ by induction m with
    | zero => exact ⟨h20, by simpa using hg_anti (hx₀ 2) (hx₀ 0) h20⟩
    | succ m ih =>
      have h_even : g^[2 * (m + 2)] x₀ ≤ g^[2 * (m + 1)] x₀ := by
        simpa [Nat.mul_add, Nat.add_assoc, Function.iterate_succ_apply'] using
          hg_anti (hx₀ (2 * m + 1)) (hx₀ (2 * (m + 1) + 1)) ih.2
      exact ⟨h_even, by
        simpa [Nat.mul_add, Nat.add_assoc, Function.iterate_succ_apply'] using
          hg_anti (hx₀ (2 * (m + 2))) (hx₀ (2 * (m + 1))) h_even⟩
  exact antitone_nat_of_succ_le fun m ↦ (hstep m).1

/-- **Claim A.9** (`app:claim:period-two`): any orbit of a continuous antitone map remaining in
a compact interval `[u, v]` converges to a fixed point or splits into even/odd subsequences
converging to a period-two cycle. -/
theorem antitoneOn_orbit_fixedPt_or_periodTwo {g : ℝ → ℝ} {u v x₀ : ℝ}
    (hg_cont : ContinuousOn g (Icc u v)) (hg_anti : AntitoneOn g (Icc u v))
    (hx₀ : ∀ n : ℕ, g^[n] x₀ ∈ Icc u v) :
    (∃ xStar ∈ Icc u v, g xStar = xStar ∧ Tendsto (fun n ↦ g^[n] x₀) atTop (𝓝 xStar)) ∨
    (∃ x₁ x₂ : ℝ, x₁ ∈ Icc u v ∧ x₂ ∈ Icc u v ∧ x₁ ≠ x₂ ∧ g x₁ = x₂ ∧ g x₂ = x₁ ∧
      Tendsto (fun n ↦ g^[2 * n] x₀) atTop (𝓝 x₁) ∧
      Tendsto (fun n ↦ g^[2 * n + 1] x₀) atTop (𝓝 x₂)) := by
  obtain ⟨x₁, hx₁_tend⟩ : ∃ x₁ : ℝ, Tendsto (fun m ↦ g^[2 * m] x₀) atTop (𝓝 x₁) := by
    rcases le_total x₀ (g^[2] x₀) with hle | hge
    · exact ⟨_, tendsto_atTop_ciSup (even_odd_mono_of_le hg_anti hx₀ hle)
        ⟨v, by rintro _ ⟨m, rfl⟩; exact (hx₀ (2 * m)).2⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (even_anti_of_ge hg_anti hx₀ hge)
        ⟨u, by rintro _ ⟨m, rfl⟩; exact (hx₀ (2 * m)).1⟩⟩
  have hstep_lim : ∀ (fseq : ℕ → ℝ) (L : ℝ), (∀ m, fseq m ∈ Icc u v) →
      Tendsto fseq atTop (𝓝 L) → L ∈ Icc u v ∧ Tendsto (fun m ↦ g (fseq m)) atTop (𝓝 (g L)) :=
    fun _ L hmem ht ↦ let hL := isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hmem)
      ⟨hL, (hg_cont.continuousWithinAt hL).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
          (Eventually.of_forall hmem))⟩
  obtain ⟨hx₁_mem, hx₂_tend'⟩ := hstep_lim _ x₁ (fun m ↦ hx₀ (2 * m)) hx₁_tend
  let x₂ : ℝ := g x₁
  have hx₂_tend : Tendsto (fun m ↦ g^[2 * m + 1] x₀) atTop (𝓝 x₂) := by
    simpa [Function.iterate_succ_apply'] using hx₂_tend'
  obtain ⟨hx₂_mem, hgx₂_tend'⟩ := hstep_lim _ x₂ (fun m ↦ hx₀ (2 * m + 1)) hx₂_tend
  have hgx₂_tend : Tendsto (fun m ↦ g^[2 * (m + 1)] x₀) atTop (𝓝 (g x₂)) := by
    simpa [Nat.mul_add, Nat.add_assoc, Function.iterate_succ_apply'] using hgx₂_tend'
  have hgx₂_eq : g x₂ = x₁ :=
    tendsto_nhds_unique hgx₂_tend (hx₁_tend.comp (tendsto_add_atTop_nat 1))
  by_cases h12 : x₁ = x₂
  · refine Or.inl ⟨x₁, hx₁_mem, h12 ▸ hgx₂_eq, ?_⟩
    rw [Metric.tendsto_atTop] at hx₁_tend hx₂_tend ⊢; intro ε hε
    obtain ⟨N₁, hN₁⟩ := hx₁_tend ε hε; obtain ⟨N₂, hN₂⟩ := hx₂_tend ε hε
    refine ⟨2 * N₁ + 2 * N₂ + 2, fun n hn ↦ ?_⟩
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact hN₁ m (by omega)
    · simpa [← h12] using hN₂ m (by omega)
  · exact Or.inr ⟨x₁, x₂, hx₁_mem, hx₂_mem, h12, rfl, hgx₂_eq, hx₁_tend, hx₂_tend⟩

private noncomputable def periodTwoGamma (a b x : ℝ) : ℝ :=
  (2 * b - x - 1) * x + (2 * b - x) * (1 - x) * Real.exp (a * (x - b))

private lemma periodTwoGamma_self (a b : ℝ) : periodTwoGamma a b b = 0 := by
  simp only [periodTwoGamma, sub_self, mul_zero, Real.exp_zero, mul_one]; ring

private noncomputable def periodTwoGamma' (a b x : ℝ) : ℝ :=
  2 * b - 2 * x - 1 +
    Real.exp (a * (x - b)) * (2 * x - 2 * b - 1 + a * (2 * b - x) * (1 - x))

private noncomputable def periodTwoGamma'' (a b x : ℝ) : ℝ :=
  -2 + Real.exp (a * (x - b)) *
    (a ^ 2 * (2 * b - x) * (1 - x) + 2 * a * (2 * x - 2 * b - 1) + 2)

private noncomputable def periodTwoGamma''' (a b x : ℝ) : ℝ :=
  a * Real.exp (a * (x - b)) *
    (a ^ 2 * (2 * b - x) * (1 - x) + 3 * a * (2 * x - 2 * b - 1) + 6)

private lemma hasDerivAt_exp_sub (a b x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (a * (t - b))) (Real.exp (a * (x - b)) * a) x := by
  simpa using (((hasDerivAt_id' x).sub_const b).const_mul a).exp

private lemma hasDerivAt_quad (b x : ℝ) :
    HasDerivAt (fun t ↦ (2 * b - t) * (1 - t)) (2 * x - 2 * b - 1) x := by
  convert ((hasDerivAt_id' x).const_sub (2 * b)).mul ((hasDerivAt_id' x).const_sub 1) using 1
  ring

private lemma hasDerivAt_periodTwoGamma (a b x : ℝ) :
    HasDerivAt (periodTwoGamma a b) (periodTwoGamma' a b x) x := by
  have h1 := (((hasDerivAt_id' x).const_sub (2 * b)).sub_const 1).mul (hasDerivAt_id' x)
  convert h1.add ((hasDerivAt_quad b x).mul (hasDerivAt_exp_sub a b x)) using 1
  · ext t; simp [periodTwoGamma]
  · simp only [periodTwoGamma']; ring

private lemma hasDerivAt_periodTwoGamma' (a b x : ℝ) :
    HasDerivAt (periodTwoGamma' a b) (periodTwoGamma'' a b x) x := by
  have h1 := (((hasDerivAt_id' x).const_mul 2).const_sub (2 * b)).sub_const 1
  have hbr := (((hasDerivAt_id' x).const_mul 2).sub_const (2 * b + 1)).add
    ((hasDerivAt_quad b x).const_mul a)
  convert h1.add ((hasDerivAt_exp_sub a b x).mul hbr) using 1
  · ext t; simp [periodTwoGamma']; ring
  · simp only [periodTwoGamma'']; dsimp; ring

private lemma hasDerivAt_periodTwoGamma'' (a b x : ℝ) :
    HasDerivAt (periodTwoGamma'' a b) (periodTwoGamma''' a b x) x := by
  have hl := ((hasDerivAt_id' x).const_mul 2).sub_const (2 * b + 1)
  have hbr := (((hasDerivAt_quad b x).const_mul (a ^ 2)).add
    (hl.const_mul (2 * a))).add_const 2
  convert (hasDerivAt_const x (-2 : ℝ)).add ((hasDerivAt_exp_sub a b x).mul hbr) using 1
  · ext t; simp [periodTwoGamma'']; ring
  · simp only [periodTwoGamma''']; dsimp; ring

private lemma periodTwoGamma_eq_zero_of_iterate_two {a b x : ℝ} (ha : 0 < a)
    (hx : x ∈ Ioo (0 : ℝ) 1) (_hne : mwuMap a b x ≠ x) (hper2 : (mwuMap a b)^[2] x = x) :
    x + mwuMap a b x = 2 * b ∧ periodTwoGamma a b x = 0 := by
  let y := mwuMap a b x
  have hy : y ∈ Ioo (0 : ℝ) 1 := mwuMap_mem_Ioo hx a b
  have hfy : mwuMap a b y = x := by simpa [Function.iterate_succ_apply'] using hper2
  have h1 := one_sub_mwuMap_div_mwuMap hx a b
  have h2 := one_sub_mwuMap_div_mwuMap hy a b
  rw [hfy] at h2; change (1 - y) / y = (1 - x) / x * Real.exp (a * (x - b)) at h1
  rw [h1] at h2
  have hexp : Real.exp (a * (x - b) + a * (y - b)) = 1 := by
    rw [Real.exp_add]
    exact (mul_left_cancel₀ (div_pos (sub_pos.mpr hx.2) hx.1).ne' (by linarith [h2] :
      (1 - x) / x * 1 = (1 - x) / x * (Real.exp (a * (x - b)) * Real.exp (a * (y - b))))).symm
  have hsum : x + y = 2 * b := by
    have := Real.exp_injective (by simpa [Real.exp_zero] using hexp); nlinarith
  have hden := (mwuMap_denom_pos (Ioo_subset_Icc_self hx) a b).ne'
  have hfrac : x / (x + (1 - x) * Real.exp (a * (x - b))) = 2 * b - x := by
    rw [← mwuMap_def a b x]; linarith
  exact ⟨hsum, by simp only [periodTwoGamma]; linarith [(div_eq_iff hden).mp hfrac]⟩

private lemma periodTwoGamma_half_neg {a x : ℝ} (ha : 400 < a)
    (hx : x ∈ Ico (xMax a) (1 / 2 : ℝ)) : periodTwoGamma a (1 / 2) x < 0 := by
  have ha4 : 4 < a := by linarith
  obtain ⟨_, hxM_half, _, _⟩ := xMax_bounds ha4
  have h_end_neg : periodTwoGamma a (1 / 2) (xMax a) < 0 := by
    have hexp_inv : Real.exp (-(a / 4)) < 1 / a ^ 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_lt_one_div_of_lt (by positivity)
        ((by nlinarith [sq_nonneg a] : a ^ 2 < (a / 4) ^ 3 / 6).trans_le ?_)
      simpa [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] using
        Real.pow_div_factorial_le_exp (a / 4) (by linarith) 3
    have hsq_inv : 1 / a ^ 2 < (xMax a) ^ 2 := by
      simpa [div_pow] using sq_lt_sq' (by linarith [one_div_pos.mpr (by linarith : 0 < a)])
        (inv_lt_xMax_and_xMax_lt_two_div ha4).1
    have hxM_lt : xMax a < 1 / 4 := (inv_lt_xMax_and_xMax_lt_two_div ha4).2.trans
      (by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have hprod_lt : (1 - xMax a) ^ 2 * Real.exp (a * (xMax a - 1 / 2)) < (xMax a) ^ 2 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith)).trans_lt
        ((Real.exp_lt_exp.mpr (by nlinarith)).trans (hexp_inv.trans hsq_inv))
    simp only [periodTwoGamma]; nlinarith
  by_contra! hnonneg
  let ψ : ℝ → ℝ := fun u ↦ 2 * Real.log (1 / 2 + u) - 2 * Real.log (1 / 2 - u) - a * u
  let ψ' : ℝ → ℝ := fun u ↦ 2 / (1 / 2 + u) + 2 / (1 / 2 - u) - a
  let T : ℝ := 1 / 2 - xMax a; let t : ℝ := 1 / 2 - x
  have hT_half : T < 1 / 2 := by simp only [T]; linarith
  have ht_pos : 0 < t := by simp only [t]; linarith [hx.2]
  have ht_le_T : t ≤ T := by simp only [t, T]; linarith [hx.1]
  have hψ_deriv : ∀ u ∈ Icc (0 : ℝ) T, HasDerivAt ψ (ψ' u) u := fun u hu ↦ by
    have d1 := ((hasDerivAt_const u (1 / 2 : ℝ)).add (hasDerivAt_id' u)).log
      (by dsimp; linarith [hu.1])
    have d2 := ((hasDerivAt_const u (1 / 2 : ℝ)).sub (hasDerivAt_id' u)).log
      (by dsimp; linarith [hu.2, hT_half])
    convert ((d1.const_mul 2).sub (d2.const_mul 2)).sub ((hasDerivAt_id' u).const_mul a) using 1
    simp only [ψ']; dsimp; ring
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    fun u hu ↦ (hψ_deriv u hu).continuousAt.continuousWithinAt
  have hψ_log_iff : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
      0 ≤ periodTwoGamma a (1 / 2) (1 / 2 - u) ↔ 0 ≤ ψ u := fun u hu ↦ by
    have h1 : 0 < 1 / 2 - u := by linarith [hu.2]
    have h2 : 0 < 1 / 2 + u := by linarith [hu.1]
    rw [show periodTwoGamma a (1 / 2) (1 / 2 - u) =
        (1 / 2 + u) ^ 2 * Real.exp (-(a * u)) - (1 / 2 - u) ^ 2 by
        simp only [periodTwoGamma]; ring_nf,
      sub_nonneg, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm,
      ← le_div_iff₀ (sq_pos_of_pos h1), ← div_pow,
      ← Real.le_log_iff_exp_le (sq_pos_of_pos (div_pos h2 h1)),
      Real.log_pow, Real.log_div h2.ne' h1.ne']
    simp only [ψ, Nat.cast_ofNat]; constructor <;> intro h <;> linarith
  have hψ_t : 0 ≤ ψ t := (hψ_log_iff t ⟨ht_pos, ht_le_T.trans_lt hT_half⟩).mp
    (by simpa [t] using hnonneg)
  have hψ_T : ψ T < 0 := by
    by_contra! hle
    linarith [(hψ_log_iff T ⟨by simp only [T]; linarith [hxM_half], hT_half⟩).mpr hle,
      show periodTwoGamma a (1 / 2) (xMax a) = periodTwoGamma a (1 / 2) (1 / 2 - T) by simp [T]]
  have ht_lt_T : t < T := lt_of_le_of_ne ht_le_T (fun heq ↦ by rw [heq] at hψ_t; linarith)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht_pos
    (hψ_cont.mono (Icc_subset_Icc_right ht_le_T))
    fun u hu ↦ hψ_deriv u ⟨hu.1.le, hu.2.le.trans ht_le_T⟩
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht_lt_T
    (hψ_cont.mono (Icc_subset_Icc_left ht_pos.le))
    fun u hu ↦ hψ_deriv u ⟨ht_pos.le.trans hu.1.le, hu.2.le⟩
  have hψ'_1 : 0 ≤ ψ' c₁ := by
    rw [hslope₁, show ψ 0 = 0 by simp [ψ], sub_zero, sub_zero]; exact div_nonneg hψ_t ht_pos.le
  have hψ'_2 : ψ' c₂ < 0 := by
    rw [hslope₂]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht_lt_T)
  have hsum_inv : ∀ u : ℝ, 1 / 2 + u ≠ 0 → 1 / 2 - u ≠ 0 → ψ' u = 2 / (1 / 4 - u ^ 2) - a :=
    fun u h1 h2 ↦ by
      simp only [ψ']; rw [div_add_div _ _ h1 h2, show 2 * (1 / 2 - u) + (1 / 2 + u) * 2 = 2
        by ring, show (1 / 2 + u) * (1 / 2 - u) = 1 / 4 - u ^ 2 by ring]
  have hd2 : 0 < 1 / 4 - c₂ ^ 2 := by nlinarith [hc₁.1, hc₁.2, hc₂.1, hc₂.2, hT_half]
  rw [hsum_inv c₁ (by linarith [hc₁.1]) (by linarith [hc₁.2, ht_lt_T, hT_half])] at hψ'_1
  rw [hsum_inv c₂ (by linarith [hc₁.1, hc₁.2, hc₂.1]) (by linarith [hc₂.2, hT_half])] at hψ'_2
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hd2
    (by nlinarith [hc₁.1, hc₁.2, hc₂.1] : 1 / 4 - c₂ ^ 2 < 1 / 4 - c₁ ^ 2)]

private lemma exists_lThreshold_lt_half {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ L > sThreshold b, ∀ a > L, ∀ x ∈ Ico (xMax a) b, periodTwoGamma a b x < 0 := by
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, hb.2.trans (by norm_num)⟩
  let μ : ℝ := 3 * (2 * b + 1) / (b * (1 - b))
  have h2bm : 2 * b - 1 < 0 := by linarith [hb.2]
  have htend_g'0 : Tendsto (fun a : ℝ ↦ periodTwoGamma' a b 0) atTop (𝓝 (2 * b - 1)) := by
    rw [show (fun a : ℝ ↦ periodTwoGamma' a b 0) = fun a : ℝ ↦ 2 * b - 1 +
        ((-2 * b - 1) * Real.exp (-b * a) + 2 * b * (a * Real.exp (-b * a))) by
      ext a; simp only [periodTwoGamma']; ring_nf]
    simpa using tendsto_const_nhds.add (((tendsto_pow_mul_exp_neg_const hb.1 0).const_mul
      (-2 * b - 1)).add ((tendsto_pow_mul_exp_neg_const hb.1 1).const_mul (2 * b)))
  have htend_rhs : Tendsto (fun a : ℝ ↦ (2 * b - 1) + 2 * b * (a * Real.exp (-(b / 2) * a)))
      atTop (𝓝 (2 * b - 1)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_mul_exp_neg_const (half_pos hb.1) 1).const_mul (2 * b))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (sThreshold b)).and
    ((eventually_gt_atTop μ).and ((htend_g'0.eventually (Iio_mem_nhds h2bm)).and
      ((tendsto_xMax_zero.eventually (Iio_mem_nhds (half_pos hb.1))).and
        (htend_rhs.eventually (Iio_mem_nhds h2bm))))))
  refine ⟨max L₀ (sThreshold b) + 1, by linarith [le_max_right L₀ (sThreshold b)],
    fun a haL x hx ↦ ?_⟩
  obtain ⟨has, haμ, hg'0, hxM_half_b, hrhs⟩ :=
    hL₀ a (by linarith [le_max_left L₀ (sThreshold b)])
  have ha4 : 4 < a := (four_lt_sThreshold hb01).trans has
  have hxM_pos := (xMax_bounds ha4).1; have ha_pos : 0 < a := by linarith
  have hgam_xM : periodTwoGamma a b (xMax a) < 0 := by
    have h1 : (2 * b - xMax a - 1) * xMax a < (2 * b - 1) * (1 / a) :=
      (by nlinarith : (2 * b - xMax a - 1) * xMax a ≤ (2 * b - 1) * xMax a).trans_lt
        (mul_lt_mul_of_neg_left (inv_lt_xMax_and_xMax_lt_two_div ha4).1 h2bm)
    have h2 : (2 * b - xMax a) * (1 - xMax a) * Real.exp (a * (xMax a - b)) ≤
        2 * b * Real.exp (-(b / 2) * a) :=
      mul_le_mul (by have := (xMax_bounds ha4).2.1; nlinarith [hb.1])
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by linarith [hb.1])
    have h1a : a * ((2 * b - xMax a - 1) * xMax a) < 2 * b - 1 :=
      (mul_lt_mul_of_pos_left h1 ha_pos).trans_eq (by field_simp [ha_pos.ne'])
    have h2a := mul_le_mul_of_nonneg_left h2 ha_pos.le; rw [mul_left_comm a (2 * b)] at h2a
    exact neg_of_mul_neg_right (by simp only [periodTwoGamma, mul_add]; linarith) ha_pos.le
  have hg''_strictMono : StrictMonoOn (periodTwoGamma'' a b) (Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b)
      (fun t _ ↦ (hasDerivAt_periodTwoGamma'' a b t).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_periodTwoGamma'' a b t).deriv]; simp only [periodTwoGamma''']
    have h1 : 3 * (2 * b + 1) < a * ((2 * b - t) * (1 - t)) := by
      have hbt : b * (1 - b) ≤ (2 * b - t) * (1 - t) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le)
          (by linarith [hb01.1, ht.2] : 0 ≤ 1 + b - t)]
      exact ((div_lt_iff₀ (mul_pos hb01.1 (sub_pos.mpr hb01.2))).mp haμ).trans_le
        (mul_le_mul_of_nonneg_left hbt ha_pos.le)
    exact mul_pos (mul_pos ha_pos (Real.exp_pos _)) (by nlinarith [ht.1])
  by_contra! hx_nonneg
  have hxM_lt_x : xMax a < x := lt_of_le_of_ne hx.1 fun heq ↦ by rw [← heq] at hx_nonneg; linarith
  have hgam_cont : ContinuousOn (periodTwoGamma a b) (Icc 0 b) :=
    fun t _ ↦ (hasDerivAt_periodTwoGamma a b t).continuousAt.continuousWithinAt
  have hgam'_cont : ContinuousOn (periodTwoGamma' a b) (Icc 0 b) :=
    fun t _ ↦ (hasDerivAt_periodTwoGamma' a b t).continuousAt.continuousWithinAt
  obtain ⟨t₁, ht₁, hst₁⟩ := exists_hasDerivAt_eq_slope (periodTwoGamma a b) (periodTwoGamma' a b)
    hxM_lt_x (hgam_cont.mono (Icc_subset_Icc hxM_pos.le hx.2.le))
    fun t _ ↦ hasDerivAt_periodTwoGamma a b t
  obtain ⟨t₂, ht₂, hst₂⟩ := exists_hasDerivAt_eq_slope (periodTwoGamma a b) (periodTwoGamma' a b)
    hx.2 (hgam_cont.mono (Icc_subset_Icc (hxM_pos.le.trans hx.1) le_rfl))
    fun t _ ↦ hasDerivAt_periodTwoGamma a b t
  have hg'_t₁ : 0 < periodTwoGamma' a b t₁ := by
    rw [hst₁]; exact div_pos (by linarith) (sub_pos.mpr hxM_lt_x)
  have hg'_t₂ : periodTwoGamma' a b t₂ ≤ 0 := by
    rw [hst₂, periodTwoGamma_self a b]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hx.2).le
  have ht₁_pos : 0 < t₁ := hxM_pos.trans ht₁.1; have ht₁_lt_t₂ : t₁ < t₂ := ht₁.2.trans ht₂.1
  obtain ⟨c₁, hc₁, hsc₁⟩ := exists_hasDerivAt_eq_slope (periodTwoGamma' a b)
    (periodTwoGamma'' a b) ht₁_pos
    (hgam'_cont.mono (Icc_subset_Icc_right (ht₁.2.trans hx.2).le))
    fun t _ ↦ hasDerivAt_periodTwoGamma' a b t
  obtain ⟨c₂, hc₂, hsc₂⟩ := exists_hasDerivAt_eq_slope (periodTwoGamma' a b)
    (periodTwoGamma'' a b) ht₁_lt_t₂ (hgam'_cont.mono (Icc_subset_Icc ht₁_pos.le ht₂.2.le))
    fun t _ ↦ hasDerivAt_periodTwoGamma' a b t
  have hg''_c₁ : 0 < periodTwoGamma'' a b c₁ := by
    rw [hsc₁]; exact div_pos (by linarith) (sub_pos.mpr ht₁_pos)
  have hg''_c₂ : periodTwoGamma'' a b c₂ < 0 := by
    rw [hsc₂]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht₁_lt_t₂)
  linarith [hg''_strictMono ⟨hc₁.1.le, hc₁.2.le.trans (ht₁.2.trans hx.2).le⟩
    ⟨ht₁_pos.le.trans hc₂.1.le, hc₂.2.le.trans ht₂.2.le⟩ (hc₁.2.trans hc₂.1)]

private lemma exists_lThreshold (b : ℝ) :
    ∃ L > sThreshold b, b ∈ Ioo (0 : ℝ) 1 →
      ∀ a > L, ∀ x ∈ decreasingInterval a, mwuMap a b x ∈ decreasingInterval a →
        (mwuMap a b)^[2] x = x → mwuMap a b x = x := by
  have hhalf_case : ∀ {c : ℝ}, c ∈ Ioo (0 : ℝ) 1 → c ≤ 1 / 2 →
      ∃ L > sThreshold c, ∀ a > L, ∀ x ∈ decreasingInterval a,
        mwuMap a c x ∈ decreasingInterval a → (mwuMap a c)^[2] x = x → mwuMap a c x = x := by
    intro c hc01 hc_le
    obtain ⟨L, hLs, hLneg⟩ : ∃ L > sThreshold c,
        ∀ a > L, ∀ x ∈ Ico (xMax a) c, periodTwoGamma a c x < 0 := by
      rcases eq_or_lt_of_le hc_le with rfl | hlt
      · exact ⟨400, by simp only [sThreshold_def]; norm_num,
          fun _ ha _ hx ↦ periodTwoGamma_half_neg ha hx⟩
      · exact exists_lThreshold_lt_half ⟨hc01.1, hlt⟩
    refine ⟨L, hLs, fun a ha x hx hfx hper2 ↦ ?_⟩; by_contra hne
    have hx' := mem_decreasingInterval_iff.mp hx; have hfx' := mem_decreasingInterval_iff.mp hfx
    obtain ⟨hxM0, _, _, hxm1⟩ := xMax_bounds ((four_lt_sThreshold hc01).trans (hLs.trans ha))
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hxM0.trans_le hx'.1, hx'.2.trans_lt hxm1⟩
    obtain ⟨hsum, hgam_x⟩ := periodTwoGamma_eq_zero_of_iterate_two
      (by linarith [four_lt_sThreshold hc01]) hx01 hne hper2
    have hx_ne : x ≠ c := fun heq ↦ hne (by rw [heq, mwuMap_self])
    rcases lt_or_gt_of_ne hx_ne with hxc | hcx
    · exact absurd hgam_x (hLneg a ha x ⟨hx'.1, hxc⟩).ne
    · let y := mwuMap a c x
      have hfy : mwuMap a c y = x := by simpa [Function.iterate_succ_apply'] using hper2
      have hgam_y := (@periodTwoGamma_eq_zero_of_iterate_two a c y
        (by linarith [four_lt_sThreshold hc01]) (mwuMap_mem_Ioo hx01 a c)
        (by rw [hfy]; exact Ne.symm hne)
        (by change mwuMap a c (mwuMap a c y) = y; rw [hfy])).2
      exact absurd hgam_y (hLneg a ha y ⟨hfx'.1, by change mwuMap a c x < c; linarith⟩).ne
  by_cases hb : b ∈ Ioo (0 : ℝ) 1
  · rcases le_or_gt b (1 / 2) with hble | hbgt
    · obtain ⟨L, hLs, hL⟩ := hhalf_case hb hble; exact ⟨L, hLs, fun _ ↦ hL⟩
    · obtain ⟨L, hLs, hL⟩ := hhalf_case ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩ (by linarith)
      rw [sThreshold_one_sub] at hLs
      refine ⟨L, hLs, fun _ a ha x hx hfx hper2 ↦ ?_⟩
      have hx' := mem_decreasingInterval_iff.mp hx; have hfx' := mem_decreasingInterval_iff.mp hfx
      obtain ⟨hxM0, _, _, hxm1⟩ := xMax_bounds ((four_lt_sThreshold hb).trans (hLs.trans ha))
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hxM0.le.trans hx'.1, hx'.2.trans hxm1.le⟩
      have hsum := xMax_add_xMin a
      have hfix := hL a ha (1 - x)
        (mem_decreasingInterval_iff.mpr ⟨by linarith [hx'.2], by linarith [hx'.1]⟩)
        (by rw [mwuMap_one_sub hx01 a b]
            exact mem_decreasingInterval_iff.mpr
              ⟨by linarith [hfx'.2], by linarith [hfx'.1]⟩)
        (by rw [iterate_mwuMap_one_sub hx01 a b 2, hper2])
      rw [mwuMap_one_sub hx01 a b] at hfix; linarith
  · exact ⟨sThreshold b + 1, by linarith, fun h ↦ absurd h hb⟩

/-- Threshold $\ell_b > s_b$ above which `mwuMap a b` has no period-two orbit inside
`decreasingInterval a` (`app:lemma:period-two-trajectory`). -/
noncomputable def lThreshold (b : ℝ) : ℝ := Classical.choose (exists_lThreshold b)

theorem sThreshold_lt_lThreshold (b : ℝ) : sThreshold b < lThreshold b :=
  (Classical.choose_spec (exists_lThreshold b)).1

/-- **Lemma A.10** (`app:lemma:period-two-trajectory`): for $a > \ell_b$, any period-two point in
`decreasingInterval a` whose image also lies in `decreasingInterval a` is a fixed point. -/
theorem no_periodTwo_in_decreasingInterval {b a : ℝ} (hb : b ∈ Ioo 0 1) (ha : lThreshold b < a)
    {x : ℝ} (hx : x ∈ decreasingInterval a) (hfx : mwuMap a b x ∈ decreasingInterval a)
    (hper2 : (mwuMap a b)^[2] x = x) : mwuMap a b x = x :=
  (Classical.choose_spec (exists_lThreshold b)).2 hb a ha x hx hfx hper2

theorem exists_threshold_no_periodTwo_in_decreasingInterval {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∃ l_b > sThreshold b, ∀ a > l_b, ∀ x ∈ decreasingInterval a,
      mwuMap a b x ∈ decreasingInterval a → (mwuMap a b)^[2] x = x → mwuMap a b x = x :=
  ⟨lThreshold b, sThreshold_lt_lThreshold b,
    fun _ ha _ hx hfx hper2 ↦ no_periodTwo_in_decreasingInterval hb ha hx hfx hper2⟩

end PeriodTwoExclusion

/-! ### 4. Instability of $b$, volume expansion, and one-sided counterexample -/

section InstabilityAndVolumeExpansion

/-- Instability threshold $k_b = \max(s_b, \frac{2}{b(1 - b)})$ (`app:lemma:instability_of_b`). -/
noncomputable def kThreshold (b : ℝ) : ℝ := max (sThreshold b) (2 / (b * (1 - b)))

lemma kThreshold_def (b : ℝ) : kThreshold b = max (sThreshold b) (2 / (b * (1 - b))) := by rfl

lemma sThreshold_le_kThreshold (b : ℝ) : sThreshold b ≤ kThreshold b := le_max_left _ _

/-- Repelling neighborhood around $b$: for $a > k_b$, no point $x \neq b$ stays in
$(b - \delta, b + \delta)$ forever, and any orbit converging to $b$ eventually lands on $b$. -/
theorem exists_nhd_escapes_and_tendsto_b_imp {b a : ℝ} (hb : b ∈ Ioo 0 1)
    (ha : kThreshold b < a) :
    ∃ δ > 0, Icc (b - δ) (b + δ) ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ Ioo (b - δ) (b + δ), x ≠ b → ¬ ∀ n : ℕ, (mwuMap a b)^[n] x ∈ Ioo (b - δ) (b + δ)) ∧
      ∀ x : ℝ, Tendsto (fun n ↦ (mwuMap a b)^[n] x) atTop (𝓝 b) →
        ∃ n : ℕ, (mwuMap a b)^[n] x = b := by
  let g : ℝ → ℝ := fun x ↦ ((a * x ^ 2 - a * x + 1) * Real.exp (a * (x - b))) /
    (x + (1 - x) * Real.exp (a * (x - b))) ^ 2
  have hg_at_b : g b = 1 - a * b * (1 - b) := by
    simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one]; ring
  have h2_lt : 2 < a * b * (1 - b) := by linarith
    [(div_lt_iff₀ (mul_pos hb.1 (sub_pos.mpr hb.2))).mp ((le_max_right _ _).trans_lt ha)]
  let c : ℝ := (-g b - 1) / 2
  have hc_pos : 0 < c := by simp only [c]; linarith
  have hg_cont : ContinuousAt g b := ContinuousAt.div (by fun_prop) (by fun_prop)
    (pow_ne_zero 2 (mwuMap_denom_pos (Ioo_subset_Icc_self hb) a b).ne')
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hg_cont.eventually (Iio_mem_nhds (by simp only [c]; linarith : g b < -(1 + c)))).and
      (isOpen_Ioo.mem_nhds hb))
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hsub : Icc (b - δ) (b + δ) ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦ (hball y (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [δ] at hy
    constructor <;> linarith [hy.1, hy.2])).2
  have h_expand : ∀ x ∈ Icc (b - δ) (b + δ), (1 + c) * |x - b| ≤ |mwuMap a b x - b| := by
    have hslope : ∀ {u v : ℝ}, u < v → u ∈ Icc (b - δ) (b + δ) → v ∈ Icc (b - δ) (b + δ) →
        (1 + c) * (v - u) ≤ |mwuMap a b v - mwuMap a b u| := fun {u v} huv hu hv ↦ by
      obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (mwuMap a b) g huv
        ((continuousOn_mwuMap a b).mono ((Icc_subset_Icc hu.1 hv.2).trans
          (hsub.trans Ioo_subset_Icc_self)))
        fun t ht ↦ hasDerivAt_mwuMap (Ioo_subset_Icc_self (hsub ⟨hu.1.trans ht.1.le,
          ht.2.le.trans hv.2⟩)) a b
      have hgξ : g ξ < -(1 + c) := (hball ξ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [δ] at hu hv
        exact ⟨by linarith [hu.1, hξ.1], by linarith [hξ.2, hv.2]⟩)).1
      rw [eq_div_iff (sub_ne_zero.mpr huv.ne')] at hsl
      rw [← hsl, abs_mul, abs_of_pos (sub_pos.mpr huv), abs_of_neg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr huv).le
    intro x hx; rcases lt_trichotomy x b with hxb | rfl | hbx
    · have h := hslope hxb hx ⟨by linarith, by linarith⟩
      rw [mwuMap_self, abs_sub_comm] at h; rwa [abs_of_neg (sub_neg.mpr hxb), neg_sub]
    · simp
    · have h := hslope hbx ⟨by linarith, by linarith⟩ hx
      rw [mwuMap_self] at h; rwa [abs_of_pos (sub_pos.mpr hbx)]
  have h_no_stay : ∀ y : ℝ, (∀ k : ℕ, (mwuMap a b)^[k] y ∈ Icc (b - δ) (b + δ)) → y = b := by
    intro y hy; by_contra hne
    have hpow : ∀ k : ℕ, (1 + c) ^ k * |y - b| ≤ |(mwuMap a b)^[k] y - b| := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (h_expand _ (hy k))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + c)).atTop_mul_const
        (abs_pos.mpr (sub_ne_zero.mpr hne))) (δ + 1))
    have hbd : |(mwuMap a b)^[K] y - b| ≤ δ :=
      abs_le.mpr ⟨by linarith [(hy K).1], by linarith [(hy K).2]⟩
    linarith [hK K le_rfl, hpow K]
  refine ⟨δ, hδ, hsub,
    fun x _ hne hstay ↦ hne (h_no_stay x fun k ↦ Ioo_subset_Icc_self (hstay k)),
    fun x htend ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually (Icc_mem_nhds (sub_lt_self b hδ) (lt_add_of_pos_right b hδ)))
  exact ⟨N, h_no_stay ((mwuMap a b)^[N] x) fun k ↦ by
    rw [← Function.iterate_add_apply]; exact hN (k + N) (Nat.le_add_left N k)⟩

/-- For $a > 4$ and any $y \in \mathbb{R}$, $\{x \in [0, 1] \mid \exists n,\ f^n(x, a, b) = y\}$
is countable. -/
theorem countable_iterate_mwuMap_eq {b a y : ℝ} (ha : 4 < a) :
    {x ∈ Icc (0 : ℝ) 1 | ∃ n : ℕ, (mwuMap a b)^[n] x = y}.Countable := by
  have hpiece : ∀ z : ℝ, {x ∈ Icc (0 : ℝ) 1 | mwuMap a b x = z}.Countable := fun z ↦ by
    have hsub : ∀ {s : Set ℝ}, InjOn (mwuMap a b) s → (s ∩ (mwuMap a b) ⁻¹' {z}).Countable :=
      fun hinj ↦ Subsingleton.countable fun _ hu _ hv ↦ hinj hu.1 hv.1 (hu.2.trans hv.2.symm)
    refine ((hsub (strictMonoOn_mwuMap_Icc_xMax ha b).injOn).union
      (hsub (strictAntiOn_mwuMap_decreasingInterval ha b).injOn)).union
      (hsub (strictMonoOn_mwuMap_xMin_Icc ha b).injOn) |>.mono fun x hx ↦ ?_
    rcases le_or_gt x (xMax a) with hle1 | hgt1
    · exact Or.inl (Or.inl ⟨⟨hx.1.1, hle1⟩, hx.2⟩)
    · rcases le_or_gt x (xMin a) with hle2 | hgt2
      · exact Or.inl (Or.inr ⟨mem_decreasingInterval_iff.mpr ⟨hgt1.le, hle2⟩, hx.2⟩)
      · exact Or.inr ⟨⟨hgt2.le, hx.1.2⟩, hx.2⟩
  have hlevel : ∀ n : ℕ, {x ∈ Icc (0 : ℝ) 1 | (mwuMap a b)^[n] x = y}.Countable := by
    intro n; induction n with
    | zero => exact (subsingleton_singleton (a := y)).countable.mono fun _ hx ↦ hx.2
    | succ n ih =>
      refine (ih.biUnion fun z _ ↦ hpiece z).mono fun x hx ↦ ?_
      refine mem_iUnion₂.mpr ⟨mwuMap a b x, ⟨mapsTo_mwuMap_Icc a b hx.1, ?_⟩, hx.1, rfl⟩
      simpa [Function.iterate_succ_apply] using hx.2
  rw [show {x ∈ Icc (0 : ℝ) 1 | ∃ n : ℕ, (mwuMap a b)^[n] x = y} =
      ⋃ n : ℕ, {x ∈ Icc (0 : ℝ) 1 | (mwuMap a b)^[n] x = y} by ext x; simp]
  exact countable_iUnion hlevel

/-- **Lemma A.11** (`app:lemma:instability_of_b`): for $a > k_b$, almost all initializations in
some neighborhood $(b - \delta, b + \delta)$ do not converge to $b$. -/
theorem instability_of_b {b a : ℝ} (hb : b ∈ Ioo 0 1) (ha : kThreshold b < a) :
    ∃ δ > 0, ∀ᵐ x ∂(volume.restrict (Ioo (b - δ) (b + δ))),
      ¬ Tendsto (fun n ↦ (mwuMap a b)^[n] x) atTop (𝓝 b) := by
  obtain ⟨δ, hδ, hsub, _, himp⟩ := exists_nhd_escapes_and_tendsto_b_imp hb ha
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ((sThreshold_le_kThreshold b).trans_lt ha)
  let S : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | ∃ n : ℕ, (mwuMap a b)^[n] x = b}
  have hae_not_S : ∀ᵐ x ∂(volume.restrict (Ioo (b - δ) (b + δ))), x ∉ S := by
    rw [ae_iff, show {a_1 | ¬ a_1 ∉ S} = S by ext; exact not_not]
    exact le_antisymm ((Measure.restrict_le_self S).trans
      ((countable_iterate_mwuMap_eq ha4).measure_zero volume).le) bot_le
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_not_S] with x hx_mem hx_not_S htend
  exact hx_not_S ⟨Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hx_mem)), himp x htend⟩

/-- Existence of an escaping point in `(b, min (f(γ)) δ)` used in `volume_expansion` and
`DynamicExpansion.lean`. -/
theorem exists_escape_of_decreasingInterval {b a γ δ : ℝ} (hb : b ∈ Ioo 0 1)
    (ha : max (lThreshold b) (kThreshold b) < a) (hgb : γ < b) (hbd : b < δ)
    (hsub : Icc γ δ ⊆ decreasingInterval a) :
    ∃ x' ∈ Ioo b (min (mwuMap a b γ) δ), ∃ n₀ : ℕ,
      (∀ k < n₀, (mwuMap a b)^[k] x' ∈ decreasingInterval a) ∧
      (mwuMap a b)^[n₀] x' ∉ decreasingInterval a := by
  have ha_l : lThreshold b < a := (le_max_left _ _).trans_lt ha
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ((sThreshold_lt_lThreshold b).trans ha_l)
  obtain ⟨δ₁, hδ₁, hae⟩ := instability_of_b hb ((le_max_right _ _).trans_lt ha)
  have hb_lt_fgam : b < mwuMap a b γ := by
    simpa [mwuMap_self] using strictAntiOn_mwuMap_decreasingInterval ha4 b
      (hsub ⟨le_rfl, hgb.le.trans hbd.le⟩) (hsub ⟨hgb.le, hbd.le⟩) hgb
  let r : ℝ := min (min (mwuMap a b γ) δ) (b + δ₁)
  have hvol : volume.restrict (Ioo (b - δ₁) (b + δ₁)) (Ioo b r) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo (by linarith) (min_le_right _ _)),
      Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact sub_pos.mpr (lt_min (lt_min hb_lt_fgam hbd) (by linarith))
  obtain ⟨x', hx', hx'_not⟩ :
      ∃ x' ∈ Ioo b r, ¬ Tendsto (fun n ↦ (mwuMap a b)^[n] x') atTop (𝓝 b) := by
    by_contra! hall
    exact hvol (measure_mono_null (fun x hx ↦ not_not.mpr (hall x hx)) (ae_iff.mp hae))
  have hnot_stay : ¬ ∀ n : ℕ, (mwuMap a b)^[n] x' ∈ decreasingInterval a := by
    intro hstay
    obtain ⟨hxM0, _, _, hxm1⟩ := xMax_bounds ha4
    have hsub01 : decreasingInterval a ⊆ Icc (0 : ℝ) 1 := by
      rw [decreasingInterval_def]; exact Icc_subset_Icc hxM0.le hxm1.le
    rcases antitoneOn_orbit_fixedPt_or_periodTwo
      ((continuousOn_mwuMap a b).mono (by simpa [decreasingInterval_def] using hsub01))
      (by simpa [decreasingInterval_def] using
        (strictAntiOn_mwuMap_decreasingInterval ha4 b).antitoneOn)
      (fun n ↦ by simpa [decreasingInterval_def] using hstay n) with
      ⟨xStar, hxStar_mem, hfix, htend⟩ | ⟨x₁, x₂, hx₁, hx₂, hne, hgx₁, hgx₂, _, _⟩
    · have hxStar' : xStar ∈ Icc (0 : ℝ) 1 :=
        hsub01 (mem_decreasingInterval_iff.mpr hxStar_mem)
      rcases (mwuMap_eq_self_iff (by linarith) hb hxStar').mp hfix with rfl | rfl | rfl
      · linarith [hxM0, hxStar_mem.1]
      · exact hx'_not htend
      · linarith [hxm1, hxStar_mem.2]
    · exact hne (hgx₁.symm.trans (no_periodTwo_in_decreasingInterval hb ha_l
        (mem_decreasingInterval_iff.mpr hx₁) (hgx₁.symm ▸ mem_decreasingInterval_iff.mpr hx₂)
        (by change mwuMap a b (mwuMap a b x₁) = x₁; rw [hgx₁, hgx₂]))).symm
  classical
  have hex := not_forall.mp hnot_stay
  exact ⟨x', ⟨hx'.1, hx'.2.trans_le (min_le_left _ _)⟩, Nat.find hex,
    fun k hk ↦ not_not.mp (Nat.find_min hex hk), Nat.find_spec hex⟩

/-- Volume expansion threshold inside `decreasingInterval a`:
$z_b = \max(a_b, \max(\ell_b, k_b))$ (`lemma:basis-expansion`). -/
noncomputable def zThreshold (b : ℝ) : ℝ :=
  max (aThreshold b) (max (lThreshold b) (kThreshold b))

lemma zThreshold_def (b : ℝ) :
    zThreshold b = max (aThreshold b) (max (lThreshold b) (kThreshold b)) := by rfl

/-- **Lemma A.12** (`lemma:basis-expansion`): for $a > z_b$, any closed interval
$[\gamma, \delta] \subseteq \mathcal{D}(a)$ with $\gamma < b < \delta$ eventually expands to cover
$\mathcal{F}(a)$. -/
theorem volume_expansion_decreasingInterval {b a γ δ : ℝ} (hb : b ∈ Ioo 0 1)
    (ha : zThreshold b < a) (hgb : γ < b) (hbd : b < δ)
    (hsub : Icc γ δ ⊆ decreasingInterval a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (mwuMap a b)^[n] '' Icc γ δ = perpetualSet a b := by
  have ha_a : aThreshold b < a := (le_max_left _ _).trans_lt ha
  have ha_s : sThreshold b < a := (sThreshold_lt_aThreshold hb).trans ha_a
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha_s
  obtain ⟨hfM, hxMb, hbxm, hxm_f⟩ := mwuMap_structure hb ha_a
  obtain ⟨hxM0, _, _, hxm1⟩ := xMax_bounds ha4
  have hsub01 : Icc γ δ ⊆ Ioo (0 : ℝ) 1 :=
    hsub.trans (by rw [decreasingInterval_def]; exact Icc_subset_Ioo hxM0 hxm1)
  obtain ⟨x', hx', nStar, _, hnot⟩ :=
    exists_escape_of_decreasingInterval hb ((le_max_right _ _).trans_lt ha) hgb hbd hsub
  obtain ⟨x₁, hx₁, hfx₁⟩ : ∃ x₁ ∈ Icc γ b, mwuMap a b x₁ = x' := by
    have hiv := intermediate_value_Icc' hgb.le ((continuousOn_mwuMap a b).mono
      ((Icc_subset_Icc_right hbd.le).trans (hsub01.trans Ioo_subset_Icc_self)))
    rw [mwuMap_self] at hiv; exact hiv ⟨hx'.1.le, (hx'.2.trans_le (min_le_left _ _)).le⟩
  have hbx'_sub : Icc b x' ⊆ Icc γ δ :=
    Icc_subset_Icc hgb.le (hx'.2.trans_le (min_le_right _ _)).le
  have hxStar_mem : (mwuMap a b)^[nStar] x' ∈ (mwuMap a b)^[nStar + 1] '' Icc γ δ :=
    ⟨x₁, ⟨hx₁.1, hx₁.2.trans hbd.le⟩, by rw [Function.iterate_succ_apply, hfx₁]⟩
  have hcont_n : ContinuousOn ((mwuMap a b)^[nStar]) (Icc b x') :=
    (continuousOn_iterate_mwuMap a b nStar).mono
      (hbx'_sub.trans (hsub01.trans Ioo_subset_Icc_self))
  have hb_fix : (mwuMap a b)^[nStar] b = b := Function.iterate_fixed (mwuMap_self a b) nStar
  have hdec_sub : Icc (xMax a) (xMin a) ⊆ (mwuMap a b)^[nStar + 1] '' Icc γ δ := by
    have hord : ((mwuMap a b)^[nStar + 1] '' Icc γ δ).OrdConnected :=
      (isPreconnected_Icc.image ((mwuMap a b)^[nStar + 1])
        ((continuousOn_iterate_mwuMap a b (nStar + 1)).mono
          (hsub01.trans Ioo_subset_Icc_self))).ordConnected
    rw [mem_decreasingInterval_iff, not_and_or, not_le, not_le] at hnot
    rcases hnot with hxStar_lt | hxMin_lt
    · have hiv := intermediate_value_Icc' hx'.1.le hcont_n; rw [hb_fix] at hiv
      obtain ⟨y, hy, rfl_y⟩ := (hiv.trans (image_mono hbx'_sub)) ⟨hxStar_lt.le, hxMb.le⟩
      exact (Icc_subset_Icc hxStar_lt.le hxm_f.le).trans
        (hord.out hxStar_mem ⟨y, hy, by rw [Function.iterate_succ_apply', rfl_y, fMax_def]⟩)
    · have hiv := intermediate_value_Icc hx'.1.le hcont_n; rw [hb_fix] at hiv
      obtain ⟨y, hy, rfl_y⟩ := (hiv.trans (image_mono hbx'_sub)) ⟨hbxm.le, hxMin_lt.le⟩
      exact (Icc_subset_Icc hfM.le hxMin_lt.le).trans
        (hord.out ⟨y, hy, by rw [Function.iterate_succ_apply', rfl_y, fMin_def]⟩ hxStar_mem)
  have hperp_sub : ∀ k : ℕ, perpetualSet a b ⊆ (mwuMap a b)^[nStar + 2 + k] '' Icc γ δ :=
    fun k ↦ by induction k with
    | zero =>
      have hiv := intermediate_value_Icc' (hxMb.trans hbxm).le
        ((continuousOn_mwuMap a b).mono (Icc_subset_Icc hxM0.le hxm1.le))
      rw [← fMin_def a b, ← fMax_def a b, ← perpetualSet_def a b] at hiv
      rw [add_zero, show nStar + 2 = (nStar + 1) + 1 by rfl,
        Function.iterate_succ', Set.image_comp]
      exact hiv.trans (image_mono hdec_sub)
    | succ k ih =>
      rw [← add_assoc, Function.iterate_succ', Set.image_comp, ← mwuMap_perpetual hb ha_a]
      exact image_mono ih
  obtain ⟨n₁, hn₁⟩ := mwuMap_absorption_uniform hb ha_s hsub01
  refine ⟨max (nStar + 2) n₁, fun n hn ↦ subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hn₁ n ((le_max_right _ _).trans hn) x hx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_left (nStar + 2) n₁).trans hn)
    exact hperp_sub k

/-- Volume expansion threshold $v_b = z_b$ (`thm:volume-expansion`). -/
noncomputable def vThreshold (b : ℝ) : ℝ := zThreshold b

lemma vThreshold_def (b : ℝ) : vThreshold b = zThreshold b := by rfl

/-- **Theorem 3.5** (`thm:volume-expansion`, `app:thm:volume-expansion`): for $b \in (0, 1)$,
$a > v_b$, and closed $[\gamma, \delta] \subset (0, 1)$ containing $b$ in its interior,
$f^n([\gamma, \delta], a, b) = \mathcal{F}(a)$ for all sufficiently large $n$. -/
theorem volume_expansion {b a γ δ : ℝ} (hb : b ∈ Ioo 0 1) (ha : vThreshold b < a)
    (hgb : γ < b) (hbd : b < δ) (hsub : Icc γ δ ⊆ Ioo 0 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (mwuMap a b)^[n] '' Icc γ δ = perpetualSet a b := by
  rw [vThreshold_def] at ha
  have ha_s : sThreshold b < a :=
    (sThreshold_lt_aThreshold hb).trans ((le_max_left _ _).trans_lt ha)
  obtain ⟨hxMb, hbxm⟩ := xMax_lt_and_lt_xMin hb ha_s
  have hsub_dec : Icc (max γ (xMax a)) (min δ (xMin a)) ⊆ decreasingInterval a := by
    rw [decreasingInterval_def]; exact Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  obtain ⟨n₁, hn₁⟩ := volume_expansion_decreasingInterval hb ha
    (max_lt hgb hxMb) (lt_min hbd hbxm) hsub_dec
  obtain ⟨n₂, hn₂⟩ := mwuMap_absorption_uniform hb ha_s hsub
  refine ⟨max n₁ n₂, fun n hn ↦ subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hn₂ n ((le_max_right _ _).trans hn) x hx
  · rw [← hn₁ n ((le_max_left _ _).trans hn)]
    exact image_mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))

/-- **Errata 1 Counterexample**: at $b = 1/2$, Theorem `thm:volume-expansion` fails for one-sided
intervals $[1/2, \delta] \subset (0, 1)$ regardless of how large $a$ is chosen. -/
theorem counterexample_volume_expansion_oneSided :
    ∀ v : ℝ, ∃ a > v, ∃ δ : ℝ, (1 / 2 : ℝ) < δ ∧
      Icc (1 / 2 : ℝ) δ ⊆ decreasingInterval a ∧
      Icc (1 / 2 : ℝ) δ ⊆ Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ, (mwuMap a (1 / 2))^[n] '' Icc (1 / 2 : ℝ) δ ≠ perpetualSet a (1 / 2) := by
  intro v
  have hb : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let a : ℝ := max v (aThreshold (1 / 2)) + 1
  have ha_a : aThreshold (1 / 2) < a := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have ha_s : sThreshold (1 / 2) < a := (sThreshold_lt_aThreshold hb).trans ha_a
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha_s
  obtain ⟨hfM, hxMb, hbxm, hxm_f⟩ := mwuMap_structure hb ha_a
  obtain ⟨_, _, _, hxm1⟩ := xMax_bounds ha4
  have hfMin01 : fMin a (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(fMin_pos_and_fMax_lt_one ha4 (1 / 2)).1,
      (fMin_lt_and_lt_fMax hb ha_s).1.trans (by norm_num)⟩
  have h_ffMin_gt : (1 / 2 : ℝ) < mwuMap a (1 / 2) (fMin a (1 / 2)) := by
    have h1 := one_sub_mwuMap_div_mwuMap hfMin01 a (1 / 2)
    have h2 := one_sub_mwuMap_div_mwuMap ⟨by linarith, hxm1⟩ a (1 / 2)
    rw [← fMin_def a (1 / 2)] at h2; rw [h2, mul_assoc, ← Real.exp_add] at h1
    rw [show a * (xMin a - 1 / 2) + a * (fMin a (1 / 2) - 1 / 2) =
      a * (fMin a (1 / 2) - xMax a) by rw [← one_sub_xMin a]; ring] at h1
    have hratio : (1 - xMin a) / xMin a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hexp : Real.exp (a * (fMin a (1 / 2) - xMax a)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hfM))
    have hprod := (mul_lt_mul_of_pos_right hratio (Real.exp_pos _)).trans (by rwa [one_mul])
    rw [← h1, div_lt_one (mwuMap_mem_Ioo hfMin01 a (1 / 2)).1] at hprod; linarith
  have hmaps_left : MapsTo (mwuMap a (1 / 2)) (Icc (fMin a (1 / 2)) (1 / 2))
      (Icc (1 / 2) (fMax a (1 / 2))) := fun x hx ↦ by
    refine ⟨?_, (mem_perpetualSet_iff.mp (mapsTo_perpetualSet hb ha_s
      (mem_perpetualSet_iff.mpr ⟨hx.1, hx.2.trans (fMin_lt_and_lt_fMax hb ha_s).2.le⟩))).2⟩
    rcases le_or_gt x (xMax a) with hle | hgt
    · exact h_ffMin_gt.le.trans ((strictMonoOn_mwuMap_Icc_xMax ha4 (1 / 2)).monotoneOn
        ⟨hfMin01.1.le, hfM.le⟩ ⟨hfMin01.1.le.trans hx.1, hle⟩ hx.1)
    · simpa [mwuMap_self] using (strictAntiOn_mwuMap_decreasingInterval ha4 (1 / 2)).antitoneOn
        (mem_decreasingInterval_iff.mpr ⟨hgt.le, hx.2.trans hbxm.le⟩)
        (mem_decreasingInterval_iff.mpr ⟨hxMb.le, hbxm.le⟩) hx.2
  have hfmax_eq : fMax a (1 / 2) = 1 - fMin a (1 / 2) := by
    convert fMax_one_sub ha4 (1 / 2) using 2; norm_num
  have hmaps_right : MapsTo (mwuMap a (1 / 2)) (Icc (1 / 2) (fMax a (1 / 2)))
      (Icc (fMin a (1 / 2)) (1 / 2)) := fun x hx ↦ by
    have hx01 : x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], hx.2.trans (fMin_pos_and_fMax_lt_one ha4 (1 / 2)).2.le⟩
    have hy := hmaps_left (x := 1 - x) ⟨by linarith [hx.2, hfmax_eq], by linarith [hx.1]⟩
    have hmwu : mwuMap a (1 / 2) (1 - x) = 1 - mwuMap a (1 / 2) x := by
      convert mwuMap_one_sub hx01 a (1 / 2) using 2; norm_num
    rw [hmwu, hfmax_eq] at hy; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨a, lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one, xMin a, hbxm,
    by rw [decreasingInterval_def]; exact Icc_subset_Icc hxMb.le le_rfl,
    Icc_subset_Ioo (by norm_num) hxm1, fun n heq ↦ ?_⟩
  have hparity : ∀ k : ℕ,
      (Even k → (mwuMap a (1 / 2))^[k] '' Icc (1 / 2) (xMin a) ⊆
        Icc (1 / 2) (fMax a (1 / 2))) ∧
      (Odd k → (mwuMap a (1 / 2))^[k] '' Icc (1 / 2) (xMin a) ⊆
        Icc (fMin a (1 / 2)) (1 / 2)) := fun k ↦ by
    induction k with
    | zero => exact ⟨fun _ ↦ by simpa using Icc_subset_Icc le_rfl hxm_f.le,
        fun h ↦ absurd h (by decide)⟩
    | succ k ih =>
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · rw [Function.iterate_succ', Set.image_comp]
        exact (image_mono (ih.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)))).trans
          (mapsTo_iff_image_subset.mp hmaps_left)
      · rw [Function.iterate_succ', Set.image_comp]
        exact (image_mono (ih.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)))).trans
          (mapsTo_iff_image_subset.mp hmaps_right)
  rcases Nat.even_or_odd n with hev | hodd
  · have hmem := heq ▸ mem_perpetualSet_iff.mpr ⟨le_rfl, (fMin_lt_fMax ha4 (1 / 2)).le⟩
    linarith [((hparity n).1 hev hmem).1, (fMin_lt_and_lt_fMax hb ha_s).1]
  · have hmem := heq ▸ mem_perpetualSet_iff.mpr ⟨(fMin_lt_fMax ha4 (1 / 2)).le, le_rfl⟩
    linarith [((hparity n).2 hodd hmem).2, (fMin_lt_and_lt_fMax hb ha_s).2]

end InstabilityAndVolumeExpansion

end Papers.arxiv_2306_01032
