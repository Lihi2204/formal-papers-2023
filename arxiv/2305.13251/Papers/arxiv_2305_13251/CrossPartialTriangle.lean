module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13251.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Cross-Partial Triangle Lemmas and Reduction to Strict Triples

Formalization of Section 4.1 of `arXiv:2305.13251v1` (`DR.tex` lines 1440–1529):
reduction of the metric axioms to strict triples `x < y < z`, off-diagonal horizontal and
vertical path integral calculus, and the cross-partial triangle lemmas (`lem3`, `lem4`).

## Main declarations

- `nonneg_of_posDefOffDiag`: global non-negativity on `ℝ²` from `PosDefOffDiag`.
- `isDistance_of_strictMono_triangle`: reduction of `IsDistance` to strict triples `x < y < z`.
- `horizIntegral_eq_sub`, `contDiffOn_swap_comp`, `vertIntegral_eq_horizIntegral_swap`:
  off-diagonal path integral FTC and coordinate-swap identities.
- `triangle_mid_of_continuous`: Lemma `lem3` (`C²` off `Δ` and continuous on `ℝ²`).
- `horizIntegral_monotoneOn_Iic`, `horizIntegral_monotoneOn_Ici`,
  `vertIntegral_monotoneOn_Iic`, `vertIntegral_monotoneOn_Ici`, `triangle_mid`,
  `horizIntegral_monotoneOn_and_triangle`: Lemma `lem4` without continuity on `Δ`.

## Source correspondence

- `DR.tex` lines 1444–1451: reduction to strict triples `x < y < z`.
- `DR.tex` lines 1461–1517: Lemma `lem3`.
- `DR.tex` lines 1521–1529: Lemma `lem4`.
-/

public section

namespace Papers.arxiv_2305_13251

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Triangle reduction to strict triples (`DR.tex:1444–1451`) -/

/-- Non-negativity of `d` on all of `ℝ²` from positive definiteness off the diagonal (`H1`). -/
theorem nonneg_of_posDefOffDiag {d : ℝ × ℝ → ℝ} (hpos : PosDefOffDiag d) :
    ∀ p : ℝ × ℝ, 0 ≤ d p := by
  have ⟨hpos_gt, hpos_diag⟩ := (posDefOffDiag_iff d).mp hpos
  intro ⟨x, y⟩
  by_cases h : x = y
  · subst h; exact (hpos_diag x).ge
  · exact (hpos_gt x y h).le

/-- Reduction of `IsDistance` to strict triples `x < y < z` under `PosDefOffDiag` and
`IsSymmetricDist` (`DR.tex` lines 1444–1451). -/
theorem isDistance_of_strictMono_triangle {d : ℝ × ℝ → ℝ}
    (hpos : PosDefOffDiag d) (hsymm : IsSymmetricDist d)
    (h1 : ∀ x y z : ℝ, x < y → y < z → d (x, z) ≤ d (x, y) + d (y, z))
    (h2 : ∀ x y z : ℝ, x < y → y < z → d (x, y) ≤ d (x, z) + d (y, z))
    (h3 : ∀ x y z : ℝ, x < y → y < z → d (y, z) ≤ d (x, y) + d (x, z)) :
    IsDistance d := by
  have ⟨hpos_gt, hpos_diag⟩ := (posDefOffDiag_iff d).mp hpos
  have hsymm' : ∀ x y, d (x, y) = d (y, x) := (isSymmetricDist_iff d).mp hsymm
  have hnonneg : ∀ a b : ℝ, 0 ≤ d (a, b) := fun a b ↦ nonneg_of_posDefOffDiag hpos (a, b)
  refine isDistance_of_axioms hpos_diag (fun x y h ↦ by_contra fun hne ↦ (hpos_gt x y hne).ne' h)
    hsymm' fun x y z ↦ ?_
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact h1 x y z hxy hyz
    · rw [hpos_diag y, add_zero]
    · rcases lt_trichotomy x z with hxz | rfl | hzx
      · calc d (x, z) ≤ d (x, y) + d (z, y) := h2 x z y hxz hzy
          _ = d (x, y) + d (y, z) := by rw [hsymm' z y]
      · rw [hpos_diag x]; exact add_nonneg (hnonneg x y) (hnonneg y x)
      · calc d (x, z) = d (z, x) := hsymm' x z
          _ ≤ d (z, y) + d (x, y) := h2 z x y hzx hxy
          _ = d (x, y) + d (y, z) := by rw [hsymm' z y, add_comm]
  · rw [hpos_diag x, zero_add]
  · rcases lt_trichotomy y z with hyz | rfl | hzy
    · rcases lt_trichotomy x z with hxz | rfl | hzx
      · calc d (x, z) ≤ d (y, x) + d (y, z) := h3 y x z hyx hxz
          _ = d (x, y) + d (y, z) := by rw [hsymm' y x]
      · rw [hpos_diag x]; exact add_nonneg (hnonneg x y) (hnonneg y x)
      · calc d (x, z) = d (z, x) := hsymm' x z
          _ ≤ d (y, z) + d (y, x) := h3 y z x hyz hzx
          _ = d (x, y) + d (y, z) := by rw [hsymm' y x, add_comm]
    · rw [hpos_diag y, add_zero]
    · calc d (x, z) = d (z, x) := hsymm' x z
        _ ≤ d (z, y) + d (y, x) := h1 z y x hzy hyx
        _ = d (x, y) + d (y, z) := by rw [hsymm' z y, hsymm' y x, add_comm]

/-! ### Off-diagonal calculus helpers -/

private theorem hasDerivAt_fst_of_contDiffOn {d : ℝ × ℝ → ℝ} (hd : ContDiffOn ℝ 2 d diagSetᶜ)
    {s t : ℝ} (hst : s ≠ t) :
    HasDerivAt (fun u ↦ d (u, t)) (partial1 d (s, t)) s := by
  have hd_at : ContDiffAt ℝ 2 d (s, t) :=
    hd.contDiffAt (isOpen_compl_diagSet.mem_nhds (mem_compl_diagSet.mpr hst))
  have hdiff : DifferentiableAt ℝ d (s, t) := hd_at.differentiableAt (by norm_num)
  have hline : HasDerivAt (fun u : ℝ ↦ (u, t)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hcomp : HasDerivAt (fun u ↦ d (u, t)) (fderiv ℝ d (s, t) (1, 0)) s :=
    hdiff.hasFDerivAt.comp_hasDerivAt s hline
  rwa [← partial1_eq_fderiv hdiff] at hcomp

private theorem continuousOn_partial1_of_contDiffOn {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) {S : Set ℝ} {lam : ℝ}
    (hmem : ∀ s ∈ S, s ≠ lam) :
    ContinuousOn (fun s ↦ partial1 d (s, lam)) S := by
  intro s hs
  have hd_at : ContDiffAt ℝ 2 d (s, lam) :=
    hd.contDiffAt (isOpen_compl_diagSet.mem_nhds (mem_compl_diagSet.mpr (hmem s hs)))
  have hp1 : ContinuousAt (partial1 d) (s, lam) :=
    (contDiffAt_one_partial1 hd_at).continuousAt
  have hline : ContinuousAt (fun u : ℝ ↦ (u, lam)) s :=
    continuousAt_id.prodMk continuousAt_const
  exact (ContinuousAt.comp (g := partial1 d) (f := fun u : ℝ ↦ (u, lam))
    hp1 hline).continuousWithinAt

/-- Fundamental theorem of calculus along a horizontal segment off the diagonal `Δ`. -/
theorem horizIntegral_eq_sub {d : ℝ × ℝ → ℝ} (hd : ContDiffOn ℝ 2 d diagSetᶜ)
    {a b lam : ℝ} (hmem : ∀ s ∈ uIcc a b, s ≠ lam) :
    horizIntegral d a b lam = d (b, lam) - d (a, lam) := by
  rw [horizIntegral_def]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs; exact hasDerivAt_fst_of_contDiffOn hd (hmem s hs)
  · exact (continuousOn_partial1_of_contDiffOn hd hmem).intervalIntegrable

private theorem partial1_mono_snd_of_crossPartialNonnegOn {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hcross : CrossPartialNonnegOn d diagSetᶜ)
    {s t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (hmem : ∀ t ∈ Icc t₁ t₂, s ≠ t) :
    partial1 d (s, t₁) ≤ partial1 d (s, t₂) := by
  have hcross' := (crossPartialNonnegOn_iff d diagSetᶜ).mp hcross
  have hmono : MonotoneOn (fun t ↦ partial1 d (s, t)) (Icc t₁ t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) ?_ ?_ ?_
    · intro t htm
      have hd_at : ContDiffAt ℝ 2 d (s, t) :=
        hd.contDiffAt (isOpen_compl_diagSet.mem_nhds (mem_compl_diagSet.mpr (hmem t htm)))
      have hp1 : ContinuousAt (partial1 d) (s, t) :=
        (contDiffAt_one_partial1 hd_at).continuousAt
      exact (ContinuousAt.comp (g := partial1 d) (f := fun u : ℝ ↦ (s, u))
        hp1 (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro t htm
      have hd_at : ContDiffAt ℝ 2 d (s, t) :=
        hd.contDiffAt (isOpen_compl_diagSet.mem_nhds
          (mem_compl_diagSet.mpr (hmem t (interior_subset htm))))
      have hp1 : DifferentiableAt ℝ (partial1 d) (s, t) :=
        (contDiffAt_one_partial1 hd_at).differentiableAt (by norm_num)
      exact (DifferentiableAt.comp t hp1
        ((differentiableAt_const s).prodMk differentiableAt_id)).differentiableWithinAt
    · intro t htm
      have hne : (s, t) ∈ diagSetᶜ := mem_compl_diagSet.mpr (hmem t (interior_subset htm))
      have hderiv : deriv (fun u ↦ partial1 d (s, u)) t = crossPartial12 d (s, t) := by
        rw [crossPartial12_def, partial2_def]
      rw [hderiv]
      exact hcross' (s, t) hne
  exact hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

private theorem triangle_mid_approx {d : ℝ × ℝ → ℝ} (hd : ContDiffOn ℝ 2 d diagSetᶜ)
    (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p) (hcross : CrossPartialNonnegOn d diagSetᶜ)
    {x x' y' z : ℝ} (hxx' : x < x') (hx'y' : x' < y') (hy'z : y' < z) :
    d (x, z) ≤ d (x, y') + d (x', z) := by
  have hmem_y' : ∀ s ∈ uIcc x x', s ≠ y' := fun s hs ↦ by
    rw [uIcc_of_le hxx'.le] at hs; exact (hs.2.trans_lt hx'y').ne
  have hmem_z : ∀ s ∈ uIcc x x', s ≠ z := fun s hs ↦ by
    rw [uIcc_of_le hxx'.le] at hs; exact (hs.2.trans_lt (hx'y'.trans hy'z)).ne
  have hint_y' : IntervalIntegrable (fun s ↦ partial1 d (s, y')) volume x x' :=
    (continuousOn_partial1_of_contDiffOn hd hmem_y').intervalIntegrable
  have hint_z : IntervalIntegrable (fun s ↦ partial1 d (s, z)) volume x x' :=
    (continuousOn_partial1_of_contDiffOn hd hmem_z).intervalIntegrable
  have hmono_int : horizIntegral d x x' y' ≤ horizIntegral d x x' z := by
    rw [horizIntegral_def, horizIntegral_def]
    refine intervalIntegral.integral_mono_on hxx'.le hint_y' hint_z fun s hs ↦ ?_
    refine partial1_mono_snd_of_crossPartialNonnegOn hd hcross hy'z.le fun t ht ↦ ?_
    exact (hs.2.trans_lt (hx'y'.trans_le ht.1)).ne
  rw [horizIntegral_eq_sub hd hmem_y', horizIntegral_eq_sub hd hmem_z] at hmono_int
  have hx'y'_nonneg : 0 ≤ d (x', y') := hnonneg (x', y') (mem_compl_diagSet.mpr hx'y'.ne)
  linarith

/-! ### Lemmas `lem3` and `lem4` (`DR.tex:1461–1529`) -/

/-- Lemma `lem3` (`DR.tex` lines 1461–1517): if `d` is `C²` off `Δ`, continuous and non-negative
on `ℝ²`, and satisfies `∂₁₂ d ≥ 0` off `Δ`, then `d(x, z) ≤ d(x, y) + d(y, z)` for `x < y < z`.
-/
theorem triangle_mid_of_continuous {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hcont : Continuous d)
    (hnonneg : ∀ p : ℝ × ℝ, 0 ≤ d p) (hcross : CrossPartialNonnegOn d diagSetᶜ)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    d (x, z) ≤ d (x, y) + d (y, z) := by
  have step1 : ∀ y' ∈ Ioo y z, d (x, z) ≤ d (x, y') + d (y, z) := by
    intro y' hy'
    have htend :
        Tendsto (fun x' ↦ d (x, y') + d (x', z)) (𝓝[<] y) (𝓝 (d (x, y') + d (y, z))) :=
      tendsto_const_nhds.add
        ((hcont.continuousAt.tendsto.comp
          (continuousAt_id.prodMk continuousAt_const)).mono_left nhdsWithin_le_nhds)
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hxy] with x' hx'
    exact triangle_mid_approx hd (fun p _ ↦ hnonneg p) hcross hx'.1 (hx'.2.trans hy'.1) hy'.2
  have htend2 :
      Tendsto (fun y' ↦ d (x, y') + d (y, z)) (𝓝[>] y) (𝓝 (d (x, y) + d (y, z))) :=
    ((hcont.continuousAt.tendsto.comp
      (continuousAt_const.prodMk continuousAt_id)).mono_left nhdsWithin_le_nhds).add
      tendsto_const_nhds
  refine ge_of_tendsto htend2 ?_
  filter_upwards [Ioo_mem_nhdsGT hyz] with y' hy'
  exact step1 y' hy'

private theorem intervalIntegrable_partial1_left {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {y z : ℝ} (hyz : y < z) :
    IntervalIntegrable (fun s ↦ partial1 d (s, y)) volume y z := by
  have hg_cont : ContinuousOn (fun s ↦ partial1 d (s, y - 1)) (Icc y z) :=
    continuousOn_partial1_of_contDiffOn hd fun s hs ↦ by linarith [hs.1]
  obtain ⟨m₀, hm₀⟩ := isCompact_Icc.bddBelow_image hg_cont
  let M : ℝ := max (-m₀) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hpos_f : ∀ s ∈ Ioc y z, 0 ≤ partial1 d (s, y) + M := fun s hs ↦ by
    have hle_m₀ : m₀ ≤ partial1 d (s, y - 1) := hm₀ (mem_image_of_mem _ (Ioc_subset_Icc_self hs))
    have hmono : partial1 d (s, y - 1) ≤ partial1 d (s, y) := by
      refine partial1_mono_snd_of_crossPartialNonnegOn hd hcross (by linarith) fun t ht ↦ ?_
      linarith [hs.1, ht.2]
    linarith [le_max_left (-m₀) 0]
  let a : ℕ → ℝ := fun n ↦ y + (z - y) / ((n : ℝ) + 2)
  have ha_mem : ∀ n : ℕ, y < a n ∧ a n < z := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 0 < (z - y) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hyz) (by linarith)
    have h2 : (z - y) / ((n : ℝ) + 2) < z - y := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha_tend : Tendsto a atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ ↦ (z - y) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a] using tendsto_const_nhds.add h0
  have hint_shift : IntegrableOn (fun s ↦ partial1 d (s, y) + M) (Ioc y z) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (a := a)
      (I := d (z, y) + M * (z - y)) (fun n ↦ ?_) ha_tend (Filter.Eventually.of_forall fun n ↦ ?_)
    · have hcont_p1 : ContinuousOn (fun s ↦ partial1 d (s, y)) (Icc (a n) z) :=
        continuousOn_partial1_of_contDiffOn hd fun s hs ↦ ((ha_mem n).1.trans_le hs.1).ne'
      exact (hcont_p1.add continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hle_n : a n ≤ z := (ha_mem n).2.le
      have hcongr : EqOn (fun s ↦ ‖partial1 d (s, y) + M‖)
          (fun s ↦ partial1 d (s, y) + M) (Ioc (a n) z) := fun s hs ↦
        Real.norm_of_nonneg (hpos_f s ⟨(ha_mem n).1.trans hs.1, hs.2⟩)
      have hmem_n : ∀ s ∈ uIcc (a n) z, s ≠ y := fun s hs ↦ by
        rw [uIcc_of_le hle_n] at hs; exact ((ha_mem n).1.trans_le hs.1).ne'
      have hint_f : IntervalIntegrable (fun s ↦ partial1 d (s, y)) volume (a n) z :=
        (continuousOn_partial1_of_contDiffOn hd hmem_n).intervalIntegrable
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hle_n,
        intervalIntegral.integral_add hint_f intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, ← horizIntegral_def,
        horizIntegral_eq_sub hd hmem_n]
      have hda_nonneg : 0 ≤ d (a n, y) :=
        hnonneg (a n, y) (mem_compl_diagSet.mpr (ha_mem n).1.ne')
      have hmul : (z - a n) * M ≤ M * (z - y) := by
        rw [mul_comm (z - a n) M]
        exact mul_le_mul_of_nonneg_left (by linarith [(ha_mem n).1]) hM_nonneg
      linarith
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioc y z) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hyz.le).2
    ((hint_shift.sub hconst).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioc)

private theorem intervalIntegrable_partial1_right {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {y z : ℝ} (hyz : y < z) :
    IntervalIntegrable (fun s ↦ partial1 d (s, z)) volume y z := by
  have hg_cont : ContinuousOn (fun s ↦ partial1 d (s, z + 1)) (Icc y z) :=
    continuousOn_partial1_of_contDiffOn hd fun s hs ↦ by linarith [hs.2]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hg_cont
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hpos_f : ∀ s ∈ Ico y z, 0 ≤ M - partial1 d (s, z) := fun s hs ↦ by
    have hle_M₀ : partial1 d (s, z + 1) ≤ M₀ := hM₀ (mem_image_of_mem _ (Ico_subset_Icc_self hs))
    have hmono : partial1 d (s, z) ≤ partial1 d (s, z + 1) := by
      refine partial1_mono_snd_of_crossPartialNonnegOn hd hcross (by linarith) fun t ht ↦ ?_
      linarith [hs.2, ht.1]
    linarith [le_max_left M₀ 0]
  let b : ℕ → ℝ := fun n ↦ z - (z - y) / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, y < b n ∧ b n < z := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 0 < (z - y) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hyz) (by linarith)
    have h2 : (z - y) / ((n : ℝ) + 2) < z - y := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hb_tend : Tendsto b atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ ↦ (z - y) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b] using tendsto_const_nhds.sub h0
  have hint_shift : IntegrableOn (fun s ↦ M - partial1 d (s, z)) (Ioc y z) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (b := b)
      (I := M * (z - y) + d (y, z)) (fun n ↦ ?_) hb_tend (Filter.Eventually.of_forall fun n ↦ ?_)
    · have hcont_n : ContinuousOn (fun s ↦ M - partial1 d (s, z)) (Icc y (b n)) :=
        continuousOn_const.sub (continuousOn_partial1_of_contDiffOn hd fun s hs ↦
          (hs.2.trans_lt (hb_mem n).2).ne)
      exact hcont_n.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hle_n : y ≤ b n := (hb_mem n).1.le
      have hcongr : EqOn (fun s ↦ ‖M - partial1 d (s, z)‖)
          (fun s ↦ M - partial1 d (s, z)) (Ioc y (b n)) := fun s hs ↦
        Real.norm_of_nonneg (hpos_f s ⟨hs.1.le, hs.2.trans_lt (hb_mem n).2⟩)
      have hmem_n : ∀ s ∈ uIcc y (b n), s ≠ z := fun s hs ↦ by
        rw [uIcc_of_le hle_n] at hs; exact (hs.2.trans_lt (hb_mem n).2).ne
      have hint_f : IntervalIntegrable (fun s ↦ partial1 d (s, z)) volume y (b n) :=
        (continuousOn_partial1_of_contDiffOn hd hmem_n).intervalIntegrable
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hle_n,
        intervalIntegral.integral_sub intervalIntegrable_const hint_f,
        intervalIntegral.integral_const, smul_eq_mul, ← horizIntegral_def,
        horizIntegral_eq_sub hd hmem_n]
      have hdb_nonneg : 0 ≤ d (b n, z) :=
        hnonneg (b n, z) (mem_compl_diagSet.mpr (hb_mem n).2.ne)
      have hmul : (b n - y) * M ≤ M * (z - y) := by
        rw [mul_comm (b n - y) M]
        exact mul_le_mul_of_nonneg_left (by linarith [(hb_mem n).2]) hM_nonneg
      linarith
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioc y z) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hyz.le).2
    ((hconst.sub hint_shift).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioc)

private theorem intervalIntegrable_partial1_of_le {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {y z lam : ℝ} (hyz : y < z) (hlam : lam ≤ y) :
    IntervalIntegrable (fun s ↦ partial1 d (s, lam)) volume y z := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact intervalIntegrable_partial1_left hd hnonneg hcross hyz
  · refine (continuousOn_partial1_of_contDiffOn hd fun s hs ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hyz.le] at hs
    exact (hlt.trans_le hs.1).ne'

private theorem intervalIntegrable_partial1_of_ge {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {y z lam : ℝ} (hyz : y < z) (hlam : z ≤ lam) :
    IntervalIntegrable (fun s ↦ partial1 d (s, lam)) volume y z := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact intervalIntegrable_partial1_right hd hnonneg hcross hyz
  · refine (continuousOn_partial1_of_contDiffOn hd fun s hs ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hyz.le] at hs
    exact (hs.2.trans_lt hlt).ne

/-- Monotonicity of `horizIntegral d y z` on `(-∞, y]` (`DR.tex` lines 1521–1529, Lemma `lem4`).
-/
theorem horizIntegral_monotoneOn_Iic {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {y z : ℝ} (hyz : y < z) :
    MonotoneOn (horizIntegral d y z) (Iic y) := by
  intro lam₁ h₁ lam₂ h₂ hle
  have hint₁ := intervalIntegrable_partial1_of_le hd hnonneg hcross hyz h₁
  have hint₂ := intervalIntegrable_partial1_of_le hd hnonneg hcross hyz h₂
  rw [horizIntegral_def, horizIntegral_def]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hyz.le hint₁ hint₂ fun s hs ↦ ?_
  refine partial1_mono_snd_of_crossPartialNonnegOn hd hcross hle fun t ht ↦ ?_
  have hty : t ≤ y := le_trans ht.2 h₂
  exact (hty.trans_lt hs.1).ne'

/-- Monotonicity of `horizIntegral d y z` on `[z, ∞)` (`DR.tex` lines 1521–1529, Lemma `lem4`). -/
theorem horizIntegral_monotoneOn_Ici {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {y z : ℝ} (hyz : y < z) :
    MonotoneOn (horizIntegral d y z) (Ici z) := by
  intro lam₁ h₁ lam₂ h₂ hle
  have hint₁ := intervalIntegrable_partial1_of_ge hd hnonneg hcross hyz h₁
  have hint₂ := intervalIntegrable_partial1_of_ge hd hnonneg hcross hyz h₂
  rw [horizIntegral_def, horizIntegral_def]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hyz.le hint₁ hint₂ fun s hs ↦ ?_
  refine partial1_mono_snd_of_crossPartialNonnegOn hd hcross hle fun t ht ↦ ?_
  have hzt : z ≤ t := le_trans h₁ ht.1
  exact (hs.2.trans_le hzt).ne

private theorem partial1_swap (d : ℝ × ℝ → ℝ) (s lam : ℝ) :
    partial1 (d ∘ Prod.swap) (s, lam) = partial2 d (lam, s) := by
  rw [partial1_def, partial2_def]
  rfl

/-- `C²` regularity off the diagonal `Δ` is preserved under coordinate swap `Prod.swap`. -/
theorem contDiffOn_swap_comp {d : ℝ × ℝ → ℝ} (hd : ContDiffOn ℝ 2 d diagSetᶜ) :
    ContDiffOn ℝ 2 (d ∘ Prod.swap) diagSetᶜ :=
  hd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦
    mem_compl_diagSet.mpr (mem_compl_diagSet.mp hp).symm

private theorem crossPartialNonnegOn_swap_comp {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hcross : CrossPartialNonnegOn d diagSetᶜ) :
    CrossPartialNonnegOn (d ∘ Prod.swap) diagSetᶜ := by
  rw [crossPartialNonnegOn_iff]
  intro p hp
  have hp' : p.swap ∈ diagSetᶜ := mem_compl_diagSet.mpr (mem_compl_diagSet.mp hp).symm
  have hcp : crossPartial12 (d ∘ Prod.swap) p = crossPartial21 d p.swap := by
    rw [crossPartial12_def, partial2_def, crossPartial21_def, partial1_def]
    simp only [partial1_swap]
    rfl
  rw [hcp, ← crossPartial12_eq_crossPartial21 (hd.contDiffAt (isOpen_compl_diagSet.mem_nhds hp'))]
  exact (crossPartialNonnegOn_iff d diagSetᶜ).mp hcross p.swap hp'

/-- Expressing the vertical path integral `G_{x,V}^y` as the horizontal path integral of
`d ∘ Prod.swap`. -/
theorem vertIntegral_eq_horizIntegral_swap (d : ℝ × ℝ → ℝ) (x y lam : ℝ) :
    vertIntegral d x y lam = horizIntegral (d ∘ Prod.swap) x y lam := by
  rw [vertIntegral_def, horizIntegral_def]
  simp only [partial1_swap]

/-- Monotonicity of `vertIntegral d x y` on `(-∞, x]` (`DR.tex` lines 1521–1529, Lemma `lem4`). -/
theorem vertIntegral_monotoneOn_Iic {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {x y : ℝ} (hxy : x < y) :
    MonotoneOn (vertIntegral d x y) (Iic x) := by
  have h := horizIntegral_monotoneOn_Iic (contDiffOn_swap_comp hd)
    (fun p hp ↦ hnonneg p.swap (mem_compl_diagSet.mpr (mem_compl_diagSet.mp hp).symm))
    (crossPartialNonnegOn_swap_comp hd hcross) hxy
  simpa only [funext (vertIntegral_eq_horizIntegral_swap d x y)] using h

/-- Monotonicity of `vertIntegral d x y` on `[y, ∞)` (`DR.tex` lines 1521–1529, Lemma `lem4`). -/
theorem vertIntegral_monotoneOn_Ici {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {x y : ℝ} (hxy : x < y) :
    MonotoneOn (vertIntegral d x y) (Ici y) := by
  have h := horizIntegral_monotoneOn_Ici (contDiffOn_swap_comp hd)
    (fun p hp ↦ hnonneg p.swap (mem_compl_diagSet.mpr (mem_compl_diagSet.mp hp).symm))
    (crossPartialNonnegOn_swap_comp hd hcross) hxy
  simpa only [funext (vertIntegral_eq_horizIntegral_swap d x y)] using h

/-- Triangle inequality at intermediate point `x < y < z` without assuming continuity of `d` on
the diagonal `Δ` (`DR.tex` lines 1521–1529, Lemma `lem4`). -/
theorem triangle_mid {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    d (x, z) ≤ d (x, y) + d (y, z) := by
  have hcont_yz : ContinuousAt d (y, z) :=
    hd.continuousOn.continuousAt (isOpen_compl_diagSet.mem_nhds (mem_compl_diagSet.mpr hyz.ne))
  have hcont_xy : ContinuousAt d (x, y) :=
    hd.continuousOn.continuousAt (isOpen_compl_diagSet.mem_nhds (mem_compl_diagSet.mpr hxy.ne))
  have step1 : ∀ y' ∈ Ioo y z, d (x, z) ≤ d (x, y') + d (y, z) := by
    intro y' hy'
    have htend :
        Tendsto (fun x' ↦ d (x, y') + d (x', z)) (𝓝[<] y) (𝓝 (d (x, y') + d (y, z))) :=
      tendsto_const_nhds.add
        ((hcont_yz.tendsto.comp
          (continuousAt_id.prodMk continuousAt_const)).mono_left nhdsWithin_le_nhds)
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hxy] with x' hx'
    exact triangle_mid_approx hd hnonneg hcross hx'.1 (hx'.2.trans hy'.1) hy'.2
  have htend2 :
      Tendsto (fun y' ↦ d (x, y') + d (y, z)) (𝓝[>] y) (𝓝 (d (x, y) + d (y, z))) :=
    ((hcont_xy.tendsto.comp
      (continuousAt_const.prodMk continuousAt_id)).mono_left nhdsWithin_le_nhds).add
      tendsto_const_nhds
  refine ge_of_tendsto htend2 ?_
  filter_upwards [Ioo_mem_nhdsGT hyz] with y' hy'
  exact step1 y' hy'

/-- Combined statement of Lemma `lem4` (`DR.tex` lines 1521–1529). -/
theorem horizIntegral_monotoneOn_and_triangle {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hnonneg : ∀ p ∈ diagSetᶜ, 0 ≤ d p)
    (hcross : CrossPartialNonnegOn d diagSetᶜ) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    MonotoneOn (horizIntegral d y z) (Iic y) ∧
    MonotoneOn (horizIntegral d y z) (Ici z) ∧
    MonotoneOn (vertIntegral d x y) (Iic x) ∧
    MonotoneOn (vertIntegral d x y) (Ici y) ∧
    d (x, z) ≤ d (x, y) + d (y, z) :=
  ⟨horizIntegral_monotoneOn_Iic hd hnonneg hcross hyz,
   horizIntegral_monotoneOn_Ici hd hnonneg hcross hyz,
   vertIntegral_monotoneOn_Iic hd hnonneg hcross hxy,
   vertIntegral_monotoneOn_Ici hd hnonneg hcross hxy,
   triangle_mid hd hnonneg hcross hxy hyz⟩

end Papers.arxiv_2305_13251

end
