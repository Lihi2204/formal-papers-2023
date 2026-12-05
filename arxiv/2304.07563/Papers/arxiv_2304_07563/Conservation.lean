module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhimin Zhang,
   "Error estimates of invariant-preserving difference schemes for the rotation-two-component
   Camassa--Holm system with small energy", arXiv:2304.07563 (v1),
   https://arxiv.org/abs/2304.07563v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_07563/README.md.
-/

public import Papers.arxiv_2304_07563.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2304_07563.GridLemmas
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Continuous and Discrete Conservation Laws and A Priori Bounds

Continuous and discrete invariant-preservation laws and uniform a priori norm bounds for the
periodic rotation-two-component Camassa--Holm (R2CH) system and its two-level coupled nonlinear
difference scheme in `arXiv:2304.07563v1` (Section 1, Section 3.2, and Section 4.2):

1. Continuous conservation of mass, momentum, and energy for classical $L$-periodic solutions of
   the R2CH system, nonnegativity of the continuous energy, and the small-energy velocity amplitude
   bound $c_{\max} \le c_{10}$.
2. Exact discrete conservation of energy $E^n$, momentum $H^n$, and mass $I^n$ for the two-level
   coupled nonlinear difference scheme, resulting discrete $H^1$, $L^2$, and $L^\infty$ bounds,
   and shifted $(\rho^n - 1)$ invariant identities matching the analytical invariants.

## Main declarations

- `Papers.arxiv_2304_07563.contMass_conserved`,
  `Papers.arxiv_2304_07563.contMomentum_conserved`,
  `Papers.arxiv_2304_07563.contEnergy_conserved`,
  `Papers.arxiv_2304_07563.contEnergy_nonneg`,
  `Papers.arxiv_2304_07563.cMaxVal_le_c10Val`
- `Papers.arxiv_2304_07563.discreteEnergy_step_eq`,
  `Papers.arxiv_2304_07563.discreteMomentum_step_eq`,
  `Papers.arxiv_2304_07563.discreteMass_step_eq`,
  `Papers.arxiv_2304_07563.discreteEnergy_conserved`,
  `Papers.arxiv_2304_07563.discreteMomentum_conserved`,
  `Papers.arxiv_2304_07563.discreteMass_conserved`,
  `Papers.arxiv_2304_07563.theorem1_1_invariants_conserved`
- `Papers.arxiv_2304_07563.remark3_2_h1_bound`,
  `Papers.arxiv_2304_07563.remark3_2_rho_bound`,
  `Papers.arxiv_2304_07563.remark3_2_sup_bound`,
  `Papers.arxiv_2304_07563.remark3_3_shifted_mass`,
  `Papers.arxiv_2304_07563.remark3_3_shifted_energy`,
  `Papers.arxiv_2304_07563.remark3_3_shifted_momentum`,
  `Papers.arxiv_2304_07563.not_remark3_3_literal_shifted_energy`

## Source correspondence

- Source file: `Manuscript.tex` (`arXiv:2304.07563v1`)
- , , , :
  `contMass_conserved`, `contMomentum_conserved`, `contEnergy_conserved`, `contEnergy_nonneg`,
  `cMaxVal_le_c10Val`
- , , , :
  `discreteEnergy_step_eq`, `discreteMomentum_step_eq`, `discreteMass_step_eq`,
  `discreteEnergy_conserved`, `discreteMomentum_conserved`, `discreteMass_conserved`,
  `theorem1_1_invariants_conserved`
- , , :
  `remark3_2_h1_bound`, `remark3_2_rho_bound`, `remark3_2_sup_bound`,
  `remark3_3_shifted_mass`, `remark3_3_shifted_energy`, `remark3_3_shifted_momentum`,
  `not_remark3_3_literal_shifted_energy`

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on level-0 superscripts in
Section 3.2 (`remark3_3_shifted_*`, `not_remark3_3_literal_shifted_energy`).
-/

public section

namespace Papers.arxiv_2304_07563

open NumericalAnalysis

noncomputable section

/-! ### 1. Continuous Conservation Laws and Velocity Amplitude Bound -/

private lemma hasDerivAt_iteratedDeriv_of_contDiff {n k : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) (hk : k + 1 ≤ n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
  rw [iteratedDeriv_succ]
  exact ((hg.differentiable_iteratedDeriv k (by norm_cast)) x).hasDerivAt

private lemma hasDerivAt_partialT_of_contDiffOn {T : ℝ} (hT : 0 < T) {q : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (q + 1 : ℕ) φ (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    HasDerivAt φ (iteratedDerivWithin 1 φ (Set.Icc 0 T) s) s := by
  have hd : DifferentiableOn ℝ φ (Set.Icc 0 T) := by
    simpa only [iteratedDerivWithin_zero] using
      hφ.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) (uniqueDiffOn_Icc hT)
  rw [iteratedDerivWithin_one]
  exact (hd s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)

private lemma integral_eq_zero_of_hasDerivAt_periodic {L : ℝ} {Φ φ : ℝ → ℝ}
    (hder : ∀ x : ℝ, HasDerivAt Φ (φ x) x) (hcont : Continuous φ) (hper : Function.Periodic Φ L) :
    (∫ x in (0 : ℝ)..L, φ x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
    (hcont.intervalIntegrable 0 L)]
  have hp := hper 0
  rw [zero_add] at hp
  linarith

private lemma integral_conserved_of_zero_spatial_int {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {F G : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hftc : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ F x τ) (G x s) s)
    (hzero : ∀ s ∈ Set.Icc 0 T, (∫ x in (0 : ℝ)..L, G x s) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ x in (0 : ℝ)..L, F x t) = ∫ x in (0 : ℝ)..L, F x 0 := by
  have hFt : ContinuousOn (fun x ↦ F x t) (Set.Icc 0 L) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hF0 : ContinuousOn (fun x ↦ F x 0) (Set.Icc 0 L) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ⟨le_rfl, hT.le⟩⟩
  have hIt : IntervalIntegrable (fun x ↦ F x t) MeasureTheory.volume 0 L :=
    (hFt.mono (by rw [Set.uIcc_of_le hL.le])).intervalIntegrable
  have hI0 : IntervalIntegrable (fun x ↦ F x 0) MeasureTheory.volume 0 L :=
    (hF0.mono (by rw [Set.uIcc_of_le hL.le])).intervalIntegrable
  have hpt : ∀ x ∈ Set.uIcc 0 L, F x t - F x 0 = ∫ s in (0 : ℝ)..t, G x s := by
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    have hFx : ContinuousOn (fun s ↦ F x s) (Set.Icc 0 t) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hx, ⟨hs.1, hs.2.trans ht.2⟩⟩
    have hGx : ContinuousOn (fun s ↦ G x s) (Set.Icc 0 t) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hx, ⟨hs.1, hs.2.trans ht.2⟩⟩
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hFx
      (fun s hs ↦ hftc x hx s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((hGx.mono (by rw [Set.uIcc_of_le ht.1])).intervalIntegrable)).symm
  have hprod_int : MeasureTheory.IntegrableOn (Function.uncurry G)
      (Set.uIoc 0 L ×ˢ Set.uIoc 0 t) := by
    have hcomp : IsCompact (Set.Icc 0 L ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
    refine (hG.integrableOn_compact hcomp).mono_set ?_
    rw [Set.uIoc_of_le hL.le, Set.uIoc_of_le ht.1]
    exact Set.prod_mono Set.Ioc_subset_Icc_self
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
  have hdiff : (∫ x in (0 : ℝ)..L, F x t) - (∫ x in (0 : ℝ)..L, F x 0) = 0 := by
    calc (∫ x in (0 : ℝ)..L, F x t) - (∫ x in (0 : ℝ)..L, F x 0)
        = ∫ x in (0 : ℝ)..L, (F x t - F x 0) := (intervalIntegral.integral_sub hIt hI0).symm
      _ = ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, G x s := intervalIntegral.integral_congr hpt
      _ = ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, G x s :=
          MeasureTheory.intervalIntegral_intervalIntegral_swap hprod_int
      _ = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le ht.1] at hs
          exact hzero s ⟨hs.1, hs.2.trans ht.2⟩
      _ = 0 := intervalIntegral.integral_zero
  linarith

private lemma partialX_one_mul_rho_u {T : ℝ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 3 1 T u) (hρ : IsMixedContDiff 1 1 T ρ)
    (x : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    partialX 1 (fun xt ↦ ρ xt * u xt) x s =
      partialX 1 ρ x s * u (x, s) + ρ (x, s) * partialX 1 u x s := by
  rw [isMixedContDiff_def] at hu hρ
  have hdu : HasDerivAt (fun y ↦ u (y, s)) (iteratedDeriv 1 (fun y ↦ u (y, s)) x) x := by
    simpa only [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_of_contDiff (hu.1 s hs) (by decide : 0 + 1 ≤ 3) x
  have hdρ : HasDerivAt (fun y ↦ ρ (y, s)) (iteratedDeriv 1 (fun y ↦ ρ (y, s)) x) x := by
    simpa only [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_of_contDiff (hρ.1 s hs) (by decide : 0 + 1 ≤ 1) x
  have hmul : HasDerivAt (fun y ↦ ρ (y, s) * u (y, s))
      (iteratedDeriv 1 (fun y ↦ ρ (y, s)) x * u (x, s) +
        ρ (x, s) * iteratedDeriv 1 (fun y ↦ u (y, s)) x) x := hdρ.mul hdu
  simpa only [partialX_apply, iteratedDeriv_one] using hmul.deriv

/-- Conservation of continuous mass $\int_0^L (\rho(x, t) - 1)\,\mathrm{d}x$ for classical
$L$-periodic solutions of the R2CH system on $[0, T]$. -/
theorem contMass_conserved
    {L T κ σ μ Ω : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 3 1 T u) (hρ : IsMixedContDiff 1 1 T ρ)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    contMass L (fun x ↦ ρ (x, t)) = contMass L ρ0 := by
  have hu_raw := hu; have hρ_raw := hρ
  rw [isMixedContDiff_def] at hu hρ
  rw [isExactR2CHSolution_def] at hsol
  rcases hsol with ⟨_, hcont_eq, hinit, hper⟩
  have hbox_sub : Set.Icc 0 L ×ˢ Set.Icc 0 T ⊆ Set.univ ×ˢ Set.Icc 0 T :=
    Set.prod_mono (Set.subset_univ _) subset_rfl
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialT_zero, partialX_zero] using (hρ.2.2.2.2 0 (by decide) 0 (by decide)).mono
      hbox_sub
  have hρt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialT 1 T ρ p.1 p.2)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialX_zero] using (hρ.2.2.2.2 0 (by decide) 1 le_rfl).mono hbox_sub
  have hcons := integral_conserved_of_zero_spatial_int hL hT
    (F := fun x s ↦ ρ (x, s) - 1) (G := fun x s ↦ partialT 1 T ρ x s)
    (hρ_cont.sub continuousOn_const) hρt_cont
    (fun x _ s hs ↦ by
      have hd := hasDerivAt_partialT_of_contDiffOn hT
        (by simpa only [partialX_zero] using hρ.2.1 0 (by decide) x) hs
      simpa only [partialT_apply, sub_zero] using hd.sub_const (1 : ℝ))
    (fun s hs ↦ by
      refine integral_eq_zero_of_hasDerivAt_periodic (Φ := fun y ↦ -(ρ (y, s) * u (y, s)))
        (fun y ↦ ?_) ((hρ.2.2.1 1 le_rfl s hs).continuous)
        (fun y ↦ by
          have hpρ : ρ (y + L, s) = ρ (y, s) := (hper s hs).2 y
          have hpu : u (y + L, s) = u (y, s) := (hper s hs).1 y
          dsimp only; rw [hpρ, hpu])
      have hdu : HasDerivAt (fun z ↦ u (z, s)) (iteratedDeriv 1 (fun z ↦ u (z, s)) y) y := by
        simpa only [iteratedDeriv_zero] using
          hasDerivAt_iteratedDeriv_of_contDiff (hu.1 s hs) (by decide : 0 + 1 ≤ 3) y
      have hdρ : HasDerivAt (fun z ↦ ρ (z, s)) (iteratedDeriv 1 (fun z ↦ ρ (z, s)) y) y := by
        simpa only [iteratedDeriv_zero] using
          hasDerivAt_iteratedDeriv_of_contDiff (hρ.1 s hs) (by decide : 0 + 1 ≤ 1) y
      have hneg : HasDerivAt (fun z ↦ -(ρ (z, s) * u (z, s)))
          (-(iteratedDeriv 1 (fun z ↦ ρ (z, s)) y * u (y, s) +
            ρ (y, s) * iteratedDeriv 1 (fun z ↦ u (z, s)) y)) y := (hdρ.mul hdu).neg
      have hflux := partialX_one_mul_rho_u hu_raw hρ_raw y hs
      have hpde := hcont_eq y s hs
      rw [hflux] at hpde
      convert hneg using 1
      simp only [partialX_apply] at hpde
      linarith)
    ht
  rw [contMass_def, contMass_def, hcons]
  simp_rw [(hinit _).2]

/-- Conservation of continuous momentum $\int_0^L [u(x, t) + \Omega(\rho(x, t) - 1)^2]\,\mathrm{d}x$
for classical $L$-periodic solutions of the R2CH system on $[0, T]$. -/
theorem contMomentum_conserved
    {L T κ σ μ Ω : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 3 1 T u) (hρ : IsMixedContDiff 1 1 T ρ)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    contMomentum L Ω (fun x ↦ u (x, t)) (fun x ↦ ρ (x, t)) = contMomentum L Ω u0 ρ0 := by
  have hu_raw := hu; have hρ_raw := hρ
  rw [isMixedContDiff_def] at hu hρ
  rw [isExactR2CHSolution_def] at hsol
  rcases hsol with ⟨hmom_eq, hcont_eq, hinit, hper⟩
  have hbox_sub : Set.Icc 0 L ×ˢ Set.Icc 0 T ⊆ Set.univ ×ˢ Set.Icc 0 T :=
    Set.prod_mono (Set.subset_univ _) subset_rfl
  have hu_cont : ContinuousOn u (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialT_zero, partialX_zero] using
      (hu.2.2.2.2 0 (by decide) 0 (by decide)).mono hbox_sub
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialT 1 T u p.1 p.2)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialX_zero] using (hu.2.2.2.2 0 (by decide) 1 le_rfl).mono hbox_sub
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialT_zero, partialX_zero] using
      (hρ.2.2.2.2 0 (by decide) 0 (by decide)).mono hbox_sub
  have hρt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialT 1 T ρ p.1 p.2)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialX_zero] using (hρ.2.2.2.2 0 (by decide) 1 le_rfl).mono hbox_sub
  set F : ℝ → ℝ → ℝ := fun x s ↦ u (x, s) + Ω * (ρ (x, s) - 1) ^ 2
  set G : ℝ → ℝ → ℝ := fun x s ↦
    partialT 1 T u x s + 2 * Ω * (ρ (x, s) - 1) * partialT 1 T ρ x s
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    hu_cont.add (continuousOn_const.mul ((hρ_cont.sub continuousOn_const).pow 2))
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    hut_cont.add ((continuousOn_const.mul (hρ_cont.sub continuousOn_const)).mul hρt_cont)
  have hftc : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ F x τ) (G x s) s := by
    intro x _ s hs
    have hdu := hasDerivAt_partialT_of_contDiffOn hT
      (by simpa only [partialX_zero] using hu.2.1 0 (by decide) x) hs
    have hdρ := hasDerivAt_partialT_of_contDiffOn hT
      (by simpa only [partialX_zero] using hρ.2.1 0 (by decide) x) hs
    dsimp only [F, G]
    convert hdu.add (((hdρ.sub_const 1).pow 2).const_mul Ω) using 1
    simp only [partialT_apply]; ring
  have hzero : ∀ s ∈ Set.Icc 0 T, (∫ x in (0 : ℝ)..L, G x s) = 0 := by
    intro s hs
    set U : ℝ → ℝ := fun y ↦ u (y, s)
    set U₁ : ℝ → ℝ := iteratedDeriv 1 U
    set U₂ : ℝ → ℝ := iteratedDeriv 2 U
    set Ut : ℝ → ℝ := fun y ↦ partialT 1 T u y s
    set Uxt : ℝ → ℝ := iteratedDeriv 1 Ut
    set R : ℝ → ℝ := fun y ↦ ρ (y, s)
    set Φ : ℝ → ℝ := fun y ↦
      Uxt y + κ * U y - (3 / 2 : ℝ) * U y ^ 2 +
        σ * (U y * U₂ y + (1 / 2 : ℝ) * U₁ y ^ 2) - μ * U₂ y -
        ((1 - 2 * Ω * κ) / 2) * R y ^ 2 + 2 * Ω * (R y * U y)
    have hU_per : Function.Periodic U L := (hper s hs).1
    have hR_per : Function.Periodic R L := (hper s hs).2
    have hUt_per : Function.Periodic Ut L := fun y ↦ by
      simp only [Ut, partialT_apply]
      exact iteratedDerivWithin_congr (fun τ hτ ↦ (hper τ hτ).1 y) hs
    have hΦ_per : Function.Periodic Φ L := fun y ↦ by
      dsimp only [Φ, U₁, U₂, Uxt]
      rw [hUt_per.iteratedDeriv 1 y, hU_per y, hU_per.iteratedDeriv 2 y,
        hU_per.iteratedDeriv 1 y, hR_per y]
    have hGs_cont : Continuous (fun y ↦ G y s) := by
      dsimp only [G]
      exact (hu.2.2.1 1 le_rfl s hs).continuous.add
        ((continuous_const.mul ((hρ.1 s hs).continuous.sub continuous_const)).mul
          (hρ.2.2.1 1 le_rfl s hs).continuous)
    refine integral_eq_zero_of_hasDerivAt_periodic (Φ := Φ) (fun y ↦ ?_) hGs_cont hΦ_per
    have hdU0 := hasDerivAt_iteratedDeriv_of_contDiff (hu.1 s hs) (by decide : 0 + 1 ≤ 3) y
    have hdU1 := hasDerivAt_iteratedDeriv_of_contDiff (hu.1 s hs) (by decide : 1 + 1 ≤ 3) y
    have hdU2 := hasDerivAt_iteratedDeriv_of_contDiff (hu.1 s hs) (by decide : 2 + 1 ≤ 3) y
    have hdUxt := hasDerivAt_iteratedDeriv_of_contDiff (hu.2.2.1 1 le_rfl s hs)
      (by decide : 1 + 1 ≤ 3) y
    have hdR0 := hasDerivAt_iteratedDeriv_of_contDiff (hρ.1 s hs) (by decide : 0 + 1 ≤ 1) y
    simp only [iteratedDeriv_zero] at hdU0 hdR0
    have hdΦ := ((((((hdUxt.add (hdU0.const_mul κ)).sub
      ((hdU0.pow 2).const_mul (3 / 2 : ℝ))).add
      (((hdU0.mul hdU2).add ((hdU1.pow 2).const_mul (1 / 2 : ℝ))).const_mul σ)).sub
      (hdU2.const_mul μ)).sub ((hdR0.pow 2).const_mul ((1 - 2 * Ω * κ) / 2))).add
      ((hdR0.mul hdU0).const_mul (2 * Ω)))
    convert hdΦ using 1
    have hpde1 := hmom_eq y s hs
    have hpde2 := hcont_eq y s hs
    have hflux := partialX_one_mul_rho_u hu_raw hρ_raw y hs
    rw [hflux] at hpde1 hpde2
    dsimp only [G, U, U₁, U₂, Ut, Uxt, R] at hpde1 hpde2 ⊢
    simp only [partialX_apply, Nat.cast_ofNat] at hpde1 hpde2 ⊢
    linear_combination hpde1 + (2 * Ω * (ρ (y, s) - 1)) * hpde2
  have hcons := integral_conserved_of_zero_spatial_int hL hT hF_cont hG_cont hftc hzero ht
  dsimp only [F] at hcons
  rw [contMomentum_def, contMomentum_def, hcons]; simp_rw [(hinit _).1, (hinit _).2]

/-- Conservation of continuous energy $\frac{1}{2}\int_0^L [u^2 + u_x^2 + (1 - 2\Omega\kappa)
(\rho - 1)^2]\,\mathrm{d}x$ for classical $L$-periodic solutions of the R2CH system on $[0, T]$. -/
theorem contEnergy_conserved
    {L T κ σ μ Ω : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 3 1 T u) (hρ : IsMixedContDiff 1 1 T ρ)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    contEnergy L Ω κ (fun x ↦ u (x, t)) (fun x ↦ ρ (x, t)) = contEnergy L Ω κ u0 ρ0 := by
  have hu_raw := hu; have hρ_raw := hρ
  rw [isMixedContDiff_def] at hu hρ
  rw [isExactR2CHSolution_def] at hsol
  rcases hsol with ⟨hmom_eq, hcont_eq, hinit, hper⟩
  have hbox_sub : Set.Icc 0 L ×ˢ Set.Icc 0 T ⊆ Set.univ ×ˢ Set.Icc 0 T :=
    Set.prod_mono (Set.subset_univ _) subset_rfl
  have hu_cont : ContinuousOn u (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialT_zero, partialX_zero] using
      (hu.2.2.2.2 0 (by decide) 0 (by decide)).mono hbox_sub
  have hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u (y, p.2)) p.1)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialT_zero, partialX_apply, iteratedDeriv_one] using
      (hu.2.2.2.2 1 (by decide) 0 (by decide)).mono hbox_sub
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialT 1 T u p.1 p.2)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialX_zero] using (hu.2.2.2.2 0 (by decide) 1 le_rfl).mono hbox_sub
  have huxt_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ partialX 1 (fun xt ↦ partialT 1 T u xt.1 xt.2) p.1 p.2)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    ((hu.2.2.2.2 1 (by decide) 1 le_rfl).mono hbox_sub).congr fun p hp ↦
      hu.2.2.2.1 1 (by decide) 1 le_rfl p.1 p.2 hp.2
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialT_zero, partialX_zero] using
      (hρ.2.2.2.2 0 (by decide) 0 (by decide)).mono hbox_sub
  have hρt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialT 1 T ρ p.1 p.2)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
    simpa only [partialX_zero] using (hρ.2.2.2.2 0 (by decide) 1 le_rfl).mono hbox_sub
  set F : ℝ → ℝ → ℝ := fun x s ↦
    u (x, s) ^ 2 + deriv (fun y ↦ u (y, s)) x ^ 2 + (1 - 2 * Ω * κ) * (ρ (x, s) - 1) ^ 2
  set G : ℝ → ℝ → ℝ := fun x s ↦
    2 * u (x, s) * partialT 1 T u x s +
      2 * deriv (fun y ↦ u (y, s)) x *
        partialX 1 (fun xt ↦ partialT 1 T u xt.1 xt.2) x s +
      2 * (1 - 2 * Ω * κ) * (ρ (x, s) - 1) * partialT 1 T ρ x s
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    ((hu_cont.pow 2).add (hux_cont.pow 2)).add
      (continuousOn_const.mul ((hρ_cont.sub continuousOn_const).pow 2))
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    (((continuousOn_const.mul hu_cont).mul hut_cont).add
      ((continuousOn_const.mul hux_cont).mul huxt_cont)).add
      ((continuousOn_const.mul (hρ_cont.sub continuousOn_const)).mul hρt_cont)
  have hftc : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ F x τ) (G x s) s := by
    intro x _ s hs
    have hdu := hasDerivAt_partialT_of_contDiffOn hT
      (by simpa only [partialX_zero] using hu.2.1 0 (by decide) x) hs
    have hdux : HasDerivAt (fun τ ↦ deriv (fun y ↦ u (y, τ)) x)
        (partialX 1 (fun xt ↦ partialT 1 T u xt.1 xt.2) x s) s := by
      have hd := hasDerivAt_partialT_of_contDiffOn hT (hu.2.1 1 (by decide) x) hs
      have hcomm := hu.2.2.2.1 1 (by decide) 1 le_rfl x s ⟨hs.1.le, hs.2.le⟩
      have hpt : partialT 1 T (fun xt ↦ partialX 1 u xt.1 xt.2) x s =
          iteratedDerivWithin 1 (fun t ↦ partialX 1 u x t) (Set.Icc 0 T) s :=
        partialT_apply 1 T (fun xt ↦ partialX 1 u xt.1 xt.2) x s
      rw [← hpt, ← hcomm] at hd
      simpa only [partialX_apply, iteratedDeriv_one] using hd
    have hdρ := hasDerivAt_partialT_of_contDiffOn hT
      (by simpa only [partialX_zero] using hρ.2.1 0 (by decide) x) hs
    dsimp only [F, G]
    convert ((hdu.pow 2).add (hdux.pow 2)).add
      (((hdρ.sub_const 1).pow 2).const_mul (1 - 2 * Ω * κ)) using 1
    simp only [partialT_apply]; ring
  have hzero : ∀ s ∈ Set.Icc 0 T, (∫ x in (0 : ℝ)..L, G x s) = 0 := by
    intro s hs
    set U : ℝ → ℝ := fun y ↦ u (y, s)
    set U₁ : ℝ → ℝ := iteratedDeriv 1 U
    set U₂ : ℝ → ℝ := iteratedDeriv 2 U
    set Ut : ℝ → ℝ := fun y ↦ partialT 1 T u y s
    set Uxt : ℝ → ℝ := iteratedDeriv 1 Ut
    set R : ℝ → ℝ := fun y ↦ ρ (y, s)
    set Φ : ℝ → ℝ := fun y ↦
      2 * (U y * Uxt y + (κ / 2) * U y ^ 2 - U y ^ 3 + σ * (U y ^ 2 * U₂ y) -
        μ * (U y * U₂ y - (1 / 2 : ℝ) * U₁ y ^ 2) + Ω * (R y * U y) ^ 2 -
        (1 - 2 * Ω * κ) * (R y ^ 2 * U y - R y * U y))
    have hU_per : Function.Periodic U L := (hper s hs).1
    have hR_per : Function.Periodic R L := (hper s hs).2
    have hUt_per : Function.Periodic Ut L := fun y ↦ by
      simp only [Ut, partialT_apply]
      exact iteratedDerivWithin_congr (fun τ hτ ↦ (hper τ hτ).1 y) hs
    have hΦ_per : Function.Periodic Φ L := fun y ↦ by
      dsimp only [Φ, U₁, U₂, Uxt]
      rw [hU_per y, hUt_per.iteratedDeriv 1 y, hU_per.iteratedDeriv 2 y,
        hU_per.iteratedDeriv 1 y, hR_per y]
    have hGs_cont : Continuous (fun y ↦ G y s) := by
      dsimp only [G]
      have hc1 : Continuous (fun y ↦ deriv (fun z ↦ u (z, s)) y) :=
        (hu.1 s hs).continuous_deriv (by norm_num)
      have hc2 : Continuous (fun y ↦ partialX 1 (fun xt ↦ partialT 1 T u xt.1 xt.2) y s) := by
        simpa only [partialX_apply, iteratedDeriv_one] using
          (hu.2.2.1 1 le_rfl s hs).continuous_deriv (by norm_num)
      exact (((continuous_const.mul (hu.1 s hs).continuous).mul
        (hu.2.2.1 1 le_rfl s hs).continuous).add
        ((continuous_const.mul hc1).mul hc2)).add
        ((continuous_const.mul ((hρ.1 s hs).continuous.sub continuous_const)).mul
          (hρ.2.2.1 1 le_rfl s hs).continuous)
    refine integral_eq_zero_of_hasDerivAt_periodic (Φ := Φ) (fun y ↦ ?_) hGs_cont hΦ_per
    have hdU0 := hasDerivAt_iteratedDeriv_of_contDiff (hu.1 s hs) (by decide : 0 + 1 ≤ 3) y
    have hdU1 := hasDerivAt_iteratedDeriv_of_contDiff (hu.1 s hs) (by decide : 1 + 1 ≤ 3) y
    have hdU2 := hasDerivAt_iteratedDeriv_of_contDiff (hu.1 s hs) (by decide : 2 + 1 ≤ 3) y
    have hdUxt := hasDerivAt_iteratedDeriv_of_contDiff (hu.2.2.1 1 le_rfl s hs)
      (by decide : 1 + 1 ≤ 3) y
    have hdR0 := hasDerivAt_iteratedDeriv_of_contDiff (hρ.1 s hs) (by decide : 0 + 1 ≤ 1) y
    simp only [iteratedDeriv_zero] at hdU0 hdR0
    have hdΦ := (((((((hdU0.mul hdUxt).add ((hdU0.pow 2).const_mul (κ / 2))).sub
      (hdU0.pow 3)).add (((hdU0.pow 2).mul hdU2).const_mul σ)).sub
      (((hdU0.mul hdU2).sub ((hdU1.pow 2).const_mul (1 / 2 : ℝ))).const_mul μ)).add
      (((hdR0.mul hdU0).pow 2).const_mul Ω)).sub
      ((((hdR0.pow 2).mul hdU0).sub (hdR0.mul hdU0)).const_mul (1 - 2 * Ω * κ))).const_mul 2
    convert hdΦ using 1
    have hpde1 := hmom_eq y s hs
    have hpde2 := hcont_eq y s hs
    have hflux := partialX_one_mul_rho_u hu_raw hρ_raw y hs
    rw [hflux] at hpde1 hpde2
    dsimp only [G, U, U₁, U₂, Ut, Uxt, R] at hpde1 hpde2 ⊢
    simp only [partialX_apply, ← iteratedDeriv_one (f := fun z ↦ u (z, s)),
      Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat] at hpde1 hpde2 ⊢
    linear_combination (2 * u (y, s)) * hpde1 +
      (2 * (1 - 2 * Ω * κ) * (ρ (y, s) - 1)) * hpde2
  have hcons := integral_conserved_of_zero_spatial_int hL hT hF_cont hG_cont hftc hzero ht
  have hu0_eq : (fun x ↦ u (x, 0)) = u0 := funext fun x ↦ (hinit x).1
  dsimp only [F] at hcons
  rw [contEnergy_def, contEnergy_def, hcons, hu0_eq]; simp_rw [(hinit _).1, (hinit _).2]

/-- Nonnegativity of the continuous energy functional when $L \ge 0$ and $1 - 2\Omega\kappa \ge
0$. -/
theorem contEnergy_nonneg {L Ω κ : ℝ} (hL : 0 ≤ L) (hΩκ : 0 ≤ 1 - 2 * Ω * κ) (u ρ : ℝ → ℝ) :
    0 ≤ contEnergy L Ω κ u ρ := by
  rw [contEnergy_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun x _ ↦ ?_)
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hΩκ (sq_nonneg _))

private lemma opt_sobolev_eps_inv_add {L : ℝ} (hL : 0 < L) :
    1 / ((1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L)) + 1 / L =
      (1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L) := by
  set S : ℝ := Real.sqrt (1 + 4 * L ^ 2)
  have hS_pos : 0 < 1 + S := by positivity
  have hS_sq : S ^ 2 = 1 + 4 * L ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hL.ne', hS_pos.ne']
  linear_combination -hS_sq

/-- Velocity amplitude bound $c_{\max} \le c_{10}$ for classical $L$-periodic solutions of the R2CH
system when $1 - 2\Omega\kappa \ge 0$. -/
theorem cMaxVal_le_c10Val
    {L T κ σ μ Ω : ℝ} (hL : 0 < L) (hT : 0 < T) (hΩκ : 0 ≤ 1 - 2 * Ω * κ)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 3 1 T u) (hρ : IsMixedContDiff 1 1 T ρ)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ) :
    cMaxVal L T u ≤ c10Val L Ω κ u0 ρ0 := by
  set ε : ℝ := (1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε_eq : 1 / ε + 1 / L = ε := opt_sobolev_eps_inv_add hL
  have hc10_nn : 0 ≤ c10Val L Ω κ u0 ρ0 := by rw [c10Val_def]; exact Real.sqrt_nonneg _
  have hc10_sq : c10Val L Ω κ u0 ρ0 ^ 2 = 2 * ε * contEnergy L Ω κ u0 ρ0 := by
    have hE0_nn := contEnergy_nonneg hL.le hΩκ u0 ρ0
    rw [c10Val_def, Real.sq_sqrt (mul_nonneg (by positivity) hE0_nn)]
    dsimp only [ε]; field_simp [hL.ne']
  rw [cMaxVal_def, supOnBox_def]
  have hne : ((fun xt ↦ |u xt|) '' boxLT L T).Nonempty :=
    ⟨|u (0, 0)|, (0, 0), mem_boxLT.mpr ⟨⟨le_rfl, hL.le⟩, ⟨le_rfl, hT.le⟩⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
  have ht : t ∈ Set.Icc 0 T := (mem_boxLT.mp hxt).2
  have hu_t : ContDiff ℝ 1 (fun y ↦ u (y, t)) :=
    (((isMixedContDiff_def _ _ _ _).mp hu).1 t ht).of_le (by decide)
  have hρ_t : ContDiff ℝ 1 (fun y ↦ ρ (y, t)) := ((isMixedContDiff_def _ _ _ _).mp hρ).1 t ht
  have hper_t : Function.Periodic (fun y ↦ u (y, t)) L :=
    (((isExactR2CHSolution_def _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2 t ht).1
  have hsob := cont_periodic_sq_le hL hε hu_t hper_t x
  rw [hε_eq] at hsob
  have hiu2 : IntervalIntegrable (fun y ↦ u (y, t) ^ 2) MeasureTheory.volume 0 L :=
    (hu_t.continuous.pow 2).intervalIntegrable 0 L
  have hid2 : IntervalIntegrable (fun y ↦ deriv (fun z ↦ u (z, t)) y ^ 2)
      MeasureTheory.volume 0 L :=
    ((hu_t.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 L
  have hiρ2 : IntervalIntegrable (fun y ↦ (1 - 2 * Ω * κ) * (ρ (y, t) - 1) ^ 2)
      MeasureTheory.volume 0 L :=
    (continuous_const.mul ((hρ_t.continuous.sub continuous_const).pow 2)).intervalIntegrable 0 L
  have hint_le : (∫ y in (0 : ℝ)..L, u (y, t) ^ 2) +
        (∫ y in (0 : ℝ)..L, deriv (fun z ↦ u (z, t)) y ^ 2) ≤
      2 * contEnergy L Ω κ (fun y ↦ u (y, t)) (fun y ↦ ρ (y, t)) := by
    rw [← intervalIntegral.integral_add hiu2 hid2, contEnergy_def]
    have hmono := intervalIntegral.integral_mono_on hL.le (hiu2.add hid2) ((hiu2.add hid2).add hiρ2)
      fun y _ ↦ le_add_of_nonneg_right (mul_nonneg hΩκ (sq_nonneg _))
    linarith
  have hE_eq := contEnergy_conserved hL hT hu hρ hsol ht
  have hsq : u (x, t) ^ 2 ≤ c10Val L Ω κ u0 ρ0 ^ 2 := by
    rw [hc10_sq, ← hE_eq]
    nlinarith
  exact abs_le_of_sq_le_sq hsq hc10_nn

/-! ### 2. Discrete Conservation Laws and A Priori Bounds -/

private lemma gridInner_eq_zero_of_spatialIdx {M : ℕ} (h : ℝ) {f : ℤ → ℝ}
    (hf : ∀ i ∈ spatialIdx M, f i = 0) (v : ℤ → ℝ) :
    gridInner M h f v = 0 := by
  rw [gridInner_def, Finset.sum_eq_zero fun i hi ↦ by rw [hf i hi, zero_mul], mul_zero]

private lemma gridInner_centralSecondDiff_centralFirstDiff {M : ℕ} (h : ℝ) {u : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) :
    gridInner M h (centralSecondDiff h u) (centralFirstDiff h u) = 0 := by
  have hu2 : Function.Periodic (fun i ↦ u i ^ 2) (M : ℤ) := fun i ↦ by dsimp only; rw [hu i]
  have hum : Function.Periodic (fun i ↦ u i * u (i - 1)) (M : ℤ) := fun i ↦ by
    dsimp only; rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring, hu i, hu (i - 1)]
  have hs1 := sum_spatialIdx_shift_add_one hu2
  have hs2 := sum_spatialIdx_shift_sub_one hu2
  have hs3 : (∑ i ∈ spatialIdx M, u (i + 1) * u i) = ∑ i ∈ spatialIdx M, u i * u (i - 1) := by
    simpa only [add_sub_cancel_right] using sum_spatialIdx_shift_add_one hum
  rw [gridInner_def]
  have hsum : (∑ i ∈ spatialIdx M, centralSecondDiff h u i * centralFirstDiff h u i) =
      (h ^ 2)⁻¹ * (2 * h)⁻¹ *
        (((∑ i ∈ spatialIdx M, u (i + 1) ^ 2) - ∑ i ∈ spatialIdx M, u (i - 1) ^ 2) -
          2 * ((∑ i ∈ spatialIdx M, u (i + 1) * u i) - ∑ i ∈ spatialIdx M, u i * u (i - 1))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centralSecondDiff_def, centralFirstDiff_def]; simp only [smul_eq_mul]; ring
  rw [hsum, hs1, hs2, hs3]; ring

private lemma gridInner_spatialMomOp_self {M : ℕ} (h κ σ μ Ω : ℝ) {um ρm : ℤ → ℝ}
    (hum : Function.Periodic um (M : ℤ)) (hρm : Function.Periodic ρm (M : ℤ)) :
    gridInner M h (spatialMomOp h κ σ μ Ω um ρm) um =
      -(1 - 2 * Ω * κ) * gridInner M h ρm (centralFirstDiff h (fun j ↦ ρm j * um j)) := by
  have hprod : Function.Periodic (fun j ↦ ρm j * um j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hρm j, hum j]
  have hmul1 : gridInner M h (fun i ↦ (1 - 2 * Ω * κ) * ρm i * centralFirstDiff h ρm i) um =
      (1 - 2 * Ω * κ) * gridInner M h (centralFirstDiff h ρm) (fun j ↦ ρm j * um j) := by
    rw [gridInner_def, gridInner_def, mul_left_comm (1 - 2 * Ω * κ) h]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmul2 : gridInner M h
        (fun i ↦ 2 * Ω * ρm i * centralFirstDiff h (fun j ↦ ρm j * um j) i) um =
      2 * Ω * gridInner M h (centralFirstDiff h (fun j ↦ ρm j * um j)) (fun j ↦ ρm j * um j) := by
    rw [gridInner_def, gridInner_def, mul_left_comm (2 * Ω) h]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [spatialMomOp_def, gridInner_sub_left, gridInner_add_left, gridInner_add_left,
    gridInner_sub_left, gridInner_add_left,
    gridInner_smul_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left,
    gridInner_centralFirstDiff_self h hum, gridInner_psiOp_self h hum hum,
    gridInner_psiOp_self h (periodic_centralSecondDiff h hum) hum,
    gridInner_centralFirstDiff_centralSecondDiff_self h hum,
    hmul1, gridInner_centralFirstDiff_skew h hρm hprod,
    hmul2, gridInner_centralFirstDiff_self h hprod]
  ring

private lemma gridInner_spatialMomOp_one {M : ℕ} (h κ σ μ Ω : ℝ) {um ρm : ℤ → ℝ}
    (hum : Function.Periodic um (M : ℤ)) (hρm : Function.Periodic ρm (M : ℤ)) :
    gridInner M h (spatialMomOp h κ σ μ Ω um ρm) (fun _ ↦ 1) =
      -2 * Ω * gridInner M h (centralFirstDiff h (fun j ↦ ρm j * um j)) ρm := by
  have hd2 := periodic_centralSecondDiff h hum
  have hprod_u : Function.Periodic (fun j ↦ um j * um j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hum j]
  have hprod_d2 : Function.Periodic (fun j ↦ centralSecondDiff h um j * um j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hd2 j, hum j]
  have hpsi1 : gridInner M h (psiOp h um um) (fun _ ↦ 1) = 0 := by
    have hexp : psiOp h um um = fun i ↦
        (1 / 3 : ℝ) * (um i * centralFirstDiff h um i) +
          (1 / 3 : ℝ) * centralFirstDiff h (fun j ↦ um j * um j) i :=
      funext fun i ↦ by simp only [psiOp_apply]; ring
    have hm : gridInner M h (fun i ↦ um i * centralFirstDiff h um i) (fun _ ↦ 1) =
        gridInner M h (centralFirstDiff h um) um := by
      rw [gridInner_def, gridInner_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, gridInner_add_left, gridInner_smul_left, gridInner_smul_left, hm,
      gridInner_centralFirstDiff_self h hum, gridInner_centralFirstDiff_one h hprod_u]; ring
  have hpsi2 : gridInner M h (psiOp h (centralSecondDiff h um) um) (fun _ ↦ 1) = 0 := by
    have hexp : psiOp h (centralSecondDiff h um) um = fun i ↦
        (1 / 3 : ℝ) * (centralSecondDiff h um i * centralFirstDiff h um i) +
          (1 / 3 : ℝ) * centralFirstDiff h (fun j ↦ centralSecondDiff h um j * um j) i :=
      funext fun i ↦ by simp only [psiOp_apply]; ring
    have hm : gridInner M h (fun i ↦ centralSecondDiff h um i * centralFirstDiff h um i)
          (fun _ ↦ 1) =
        gridInner M h (centralSecondDiff h um) (centralFirstDiff h um) := by
      rw [gridInner_def, gridInner_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, gridInner_add_left, gridInner_smul_left, gridInner_smul_left, hm,
      gridInner_centralSecondDiff_centralFirstDiff h hum,
      gridInner_centralFirstDiff_one h hprod_d2]; ring
  have hm_rho : gridInner M h (fun i ↦ (1 - 2 * Ω * κ) * ρm i * centralFirstDiff h ρm i)
        (fun _ ↦ 1) =
      (1 - 2 * Ω * κ) * gridInner M h (centralFirstDiff h ρm) ρm := by
    rw [gridInner_def, gridInner_def, mul_left_comm (1 - 2 * Ω * κ) h]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hm_rot : gridInner M h
        (fun i ↦ 2 * Ω * ρm i * centralFirstDiff h (fun j ↦ ρm j * um j) i) (fun _ ↦ 1) =
      2 * Ω * gridInner M h (centralFirstDiff h (fun j ↦ ρm j * um j)) ρm := by
    rw [gridInner_def, gridInner_def, mul_left_comm (2 * Ω) h]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [spatialMomOp_def, gridInner_sub_left, gridInner_add_left, gridInner_add_left,
    gridInner_sub_left, gridInner_add_left,
    gridInner_smul_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left,
    gridInner_centralFirstDiff_one h hum, hpsi1, hpsi2,
    gridInner_centralFirstDiff_one h hd2, hm_rho, gridInner_centralFirstDiff_self h hρm, hm_rot]
  ring

/-- Single-step discrete energy conservation $E^{n+1} = E^n$ across one step of the nonlinear
difference scheme. -/
theorem discreteEnergy_step_eq
    {M : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0) {u ρ : ℕ → ℤ → ℝ} {n : ℕ}
    (hstep : IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n)
    (hun : Function.Periodic (u n) (M : ℤ)) (hun1 : Function.Periodic (u (n + 1)) (M : ℤ))
    (hρn : Function.Periodic (ρ n) (M : ℤ)) (hρn1 : Function.Periodic (ρ (n + 1)) (M : ℤ)) :
    discreteEnergy M h Ω κ (u (n + 1)) (ρ (n + 1)) = discreteEnergy M h Ω κ (u n) (ρ n) := by
  rw [isDifferenceSchemeStep_def] at hstep
  have hum := periodic_timeAvg hun hun1
  have hρm := periodic_timeAvg hρn hρn1
  have hdut := periodic_timeDiff τ hun hun1
  have heq1 := gridInner_eq_zero_of_spatialIdx h hstep.1 (timeAvg u n)
  have heq2 := gridInner_eq_zero_of_spatialIdx h hstep.2 (timeAvg ρ n)
  rw [gridInner_add_left, gridInner_sub_left,
    gridInner_timeDiff_timeAvg hh τ u n,
    gridInner_centralSecondDiff_eq_neg_gradInner h hdut hum,
    gradInner_timeDiff_timeAvg hh τ u n,
    gridInner_spatialMomOp_self h κ σ μ Ω hum hρm] at heq1
  rw [gridInner_add_left, gridInner_timeDiff_timeAvg hh τ ρ n,
    gridInner_comm M h _ (timeAvg ρ n)] at heq2
  have hcomb : (1 / τ) *
      (discreteEnergy M h Ω κ (u (n + 1)) (ρ (n + 1)) -
        discreteEnergy M h Ω κ (u n) (ρ n)) = 0 := by
    rw [discreteEnergy_def, discreteEnergy_def]
    linear_combination heq1 + (1 - 2 * Ω * κ) * heq2
  have hzero : discreteEnergy M h Ω κ (u (n + 1)) (ρ (n + 1)) -
      discreteEnergy M h Ω κ (u n) (ρ n) = 0 := by
    have := congrArg (τ * ·) hcomb
    field_simp [hτ] at this
    linarith
  linarith

/-- Single-step discrete momentum conservation $H^{n+1} = H^n$ across one step of the nonlinear
difference scheme. -/
theorem discreteMomentum_step_eq
    {M : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0) {u ρ : ℕ → ℤ → ℝ} {n : ℕ}
    (hstep : IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n)
    (hun : Function.Periodic (u n) (M : ℤ)) (hun1 : Function.Periodic (u (n + 1)) (M : ℤ))
    (hρn : Function.Periodic (ρ n) (M : ℤ)) (hρn1 : Function.Periodic (ρ (n + 1)) (M : ℤ)) :
    discreteMomentum M h Ω (u (n + 1)) (ρ (n + 1)) = discreteMomentum M h Ω (u n) (ρ n) := by
  rw [isDifferenceSchemeStep_def] at hstep
  have hum := periodic_timeAvg hun hun1
  have hρm := periodic_timeAvg hρn hρn1
  have hdut := periodic_timeDiff τ hun hun1
  have heq1 := gridInner_eq_zero_of_spatialIdx h hstep.1 (fun _ ↦ 1)
  have heq2 := gridInner_eq_zero_of_spatialIdx h hstep.2 (timeAvg ρ n)
  have htd1 : gridInner M h (timeDiff τ u n) (fun _ ↦ 1) =
      (1 / τ) * (gridInner M h (u (n + 1)) (fun _ ↦ 1) - gridInner M h (u n) (fun _ ↦ 1)) := by
    have hrew : timeDiff τ u n = fun i ↦ (1 / τ) * (u (n + 1) i - u n i) := funext fun i ↦ by
      simp only [timeDiff_apply]; ring
    rw [hrew, gridInner_smul_left, gridInner_sub_left]
  rw [gridInner_add_left, gridInner_sub_left, htd1,
    gridInner_centralSecondDiff_one h hdut,
    gridInner_spatialMomOp_one h κ σ μ Ω hum hρm] at heq1
  rw [gridInner_add_left, gridInner_timeDiff_timeAvg hh τ ρ n] at heq2
  have hcomb : (1 / τ) *
      (discreteMomentum M h Ω (u (n + 1)) (ρ (n + 1)) -
        discreteMomentum M h Ω (u n) (ρ n)) = 0 := by
    rw [discreteMomentum_def, discreteMomentum_def]
    linear_combination heq1 + 2 * Ω * heq2
  have hzero : discreteMomentum M h Ω (u (n + 1)) (ρ (n + 1)) -
      discreteMomentum M h Ω (u n) (ρ n) = 0 := by
    have := congrArg (τ * ·) hcomb
    field_simp [hτ] at this
    linarith
  linarith

/-- Single-step discrete mass conservation $I^{n+1} = I^n$ across one step of the nonlinear
difference scheme. -/
theorem discreteMass_step_eq
    {M : ℕ} {h τ κ σ μ Ω : ℝ} (hτ : τ ≠ 0) {u ρ : ℕ → ℤ → ℝ} {n : ℕ}
    (hstep : IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n)
    (hun : Function.Periodic (u n) (M : ℤ)) (hun1 : Function.Periodic (u (n + 1)) (M : ℤ))
    (hρn : Function.Periodic (ρ n) (M : ℤ)) (hρn1 : Function.Periodic (ρ (n + 1)) (M : ℤ)) :
    discreteMass M h (ρ (n + 1)) = discreteMass M h (ρ n) := by
  rw [isDifferenceSchemeStep_def] at hstep
  have hum := periodic_timeAvg hun hun1
  have hρm := periodic_timeAvg hρn hρn1
  have hprod : Function.Periodic (fun j ↦ timeAvg ρ n j * timeAvg u n j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hρm j, hum j]
  have heq := gridInner_eq_zero_of_spatialIdx h hstep.2 (fun _ ↦ 1)
  have htd : gridInner M h (timeDiff τ ρ n) (fun _ ↦ 1) =
      (1 / τ) * (discreteMass M h (ρ (n + 1)) - discreteMass M h (ρ n)) := by
    have hrew : timeDiff τ ρ n = fun i ↦ (1 / τ) * (ρ (n + 1) i - ρ n i) := funext fun i ↦ by
      simp only [timeDiff_apply]; ring
    rw [discreteMass_def, discreteMass_def, hrew, gridInner_smul_left, gridInner_sub_left]
  rw [gridInner_add_left, htd, gridInner_centralFirstDiff_one h hprod, add_zero] at heq
  have hzero : discreteMass M h (ρ (n + 1)) - discreteMass M h (ρ n) = 0 := by
    have := congrArg (τ * ·) heq
    field_simp [hτ] at this
    linarith
  linarith

/-- Conservation of discrete energy $E^n = E^0$ for all $n \le N$ along any solution of the
invariant-preserving difference scheme. -/
theorem discreteEnergy_conserved
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    discreteEnergy M h Ω κ (u n) (ρ n) = discreteEnergy M h Ω κ (u 0) (ρ 0) := by
  rw [isDifferenceSchemeSolution_def] at hsol
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hn
    exact (discreteEnergy_step_eq hh hτ (hsol.1 k hk)
      (hsol.2.2 k hk.le).1 (hsol.2.2 (k + 1) hn).1
      (hsol.2.2 k hk.le).2 (hsol.2.2 (k + 1) hn).2).trans (ih hk.le)

/-- Conservation of discrete momentum $H^n = H^0$ for all $n \le N$ along any solution of the
invariant-preserving difference scheme. -/
theorem discreteMomentum_conserved
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    discreteMomentum M h Ω (u n) (ρ n) = discreteMomentum M h Ω (u 0) (ρ 0) := by
  rw [isDifferenceSchemeSolution_def] at hsol
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hn
    exact (discreteMomentum_step_eq hh hτ (hsol.1 k hk)
      (hsol.2.2 k hk.le).1 (hsol.2.2 (k + 1) hn).1
      (hsol.2.2 k hk.le).2 (hsol.2.2 (k + 1) hn).2).trans (ih hk.le)

/-- Conservation of discrete mass $I^n = I^0$ for all $n \le N$ along any solution of the
invariant-preserving difference scheme. -/
theorem discreteMass_conserved
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hτ : τ ≠ 0)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    discreteMass M h (ρ n) = discreteMass M h (ρ 0) := by
  rw [isDifferenceSchemeSolution_def] at hsol
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hn
    exact (discreteMass_step_eq hτ (hsol.1 k hk)
      (hsol.2.2 k hk.le).1 (hsol.2.2 (k + 1) hn).1
      (hsol.2.2 k hk.le).2 (hsol.2.2 (k + 1) hn).2).trans (ih hk.le)

/-- Bundled conservation of discrete energy, momentum, and mass for all $n \le N$ along any
solution of the invariant-preserving difference scheme. -/
theorem theorem1_1_invariants_conserved
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    discreteEnergy M h Ω κ (u n) (ρ n) = discreteEnergy M h Ω κ (u 0) (ρ 0) ∧
      discreteMomentum M h Ω (u n) (ρ n) = discreteMomentum M h Ω (u 0) (ρ 0) ∧
      discreteMass M h (ρ n) = discreteMass M h (ρ 0) :=
  ⟨discreteEnergy_conserved hh hτ hsol hn,
    discreteMomentum_conserved hh hτ hsol hn,
    discreteMass_conserved hτ hsol hn⟩

/-- Discrete $H^1$ velocity bound $\|u^n\|^2 + |u^n|_1^2 \le \|u^0\|^2 + |u^0|_1^2 +
(1 - 2\Omega\kappa)\|\rho^0\|^2$ for all $n \le N$ when $1 - 2\Omega\kappa \ge 0$. -/
theorem remark3_2_h1_bound
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0) (hΩκ : 0 ≤ 1 - 2 * Ω * κ)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    gridNorm M h (u n) ^ 2 + gridSeminorm1 M h (u n) ^ 2 ≤
      gridNorm M h (u 0) ^ 2 + gridSeminorm1 M h (u 0) ^ 2 +
        (1 - 2 * Ω * κ) * gridNorm M h (ρ 0) ^ 2 := by
  have hE := discreteEnergy_conserved hh hτ hsol hn
  rw [discreteEnergy_def, discreteEnergy_def] at hE
  have hnn : 0 ≤ (1 - 2 * Ω * κ) * gridNorm M h (ρ n) ^ 2 := mul_nonneg hΩκ (sq_nonneg _)
  linarith

/-- Discrete $L^2$ elevation bound $\|\rho^n\|^2 \le \frac{1}{1 - 2\Omega\kappa}(\|u^0\|^2 +
|u^0|_1^2 + (1 - 2\Omega\kappa)\|\rho^0\|^2)$ for all $n \le N$ when $1 - 2\Omega\kappa > 0$. -/
theorem remark3_2_rho_bound
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0) (hΩκ : 0 < 1 - 2 * Ω * κ)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    gridNorm M h (ρ n) ^ 2 ≤
      (1 / (1 - 2 * Ω * κ)) *
        (gridNorm M h (u 0) ^ 2 + gridSeminorm1 M h (u 0) ^ 2 +
          (1 - 2 * Ω * κ) * gridNorm M h (ρ 0) ^ 2) := by
  have hE := discreteEnergy_conserved hh hτ hsol hn
  rw [discreteEnergy_def, discreteEnergy_def] at hE
  have hnn : 0 ≤ gridNorm M h (u n) ^ 2 + gridSeminorm1 M h (u n) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [one_div_mul_eq_div, le_div_iff₀ hΩκ]
  nlinarith

/-- Uniform discrete $L^\infty$ velocity bound $\|u^n\|_\infty^2 \le \frac{1 + \sqrt{1 + 4L^2}}{2L}
(\|u^0\|^2 + |u^0|_1^2 + (1 - 2\Omega\kappa)\|\rho^0\|^2)$ for all $n \le N$. -/
theorem remark3_2_sup_bound
    {M N : ℕ} {L τ κ σ μ Ω : ℝ} (hM : 0 < M) (hL : 0 < L) (hτ : τ ≠ 0)
    (hΩκ : 0 ≤ 1 - 2 * Ω * κ) {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N (gridStep L M) τ κ σ μ Ω u0 ρ0 u ρ)
    {n : ℕ} (hn : n ≤ N) :
    gridSupNorm M (u n) ^ 2 ≤
      ((1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L)) *
        (gridNorm M (gridStep L M) (u 0) ^ 2 +
          gridSeminorm1 M (gridStep L M) (u 0) ^ 2 +
          (1 - 2 * Ω * κ) * gridNorm M (gridStep L M) (ρ 0) ^ 2) := by
  set ε : ℝ := (1 + Real.sqrt (1 + 4 * L ^ 2)) / (2 * L)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε_eq : 1 / ε + 1 / L = ε := opt_sobolev_eps_inv_add hL
  have hun_per := (((isDifferenceSchemeSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hsol).2.2 n hn).1
  have hsob := lemma2_2_gridSupNorm_sq_le hM hL hε hun_per
  rw [hε_eq] at hsob
  have hh1 := remark3_2_h1_bound (gridStep_pos hL hM).le hτ hΩκ hsol hn
  nlinarith

private lemma gridNorm_sub_one_sq {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : ℤ → ℝ) :
    gridNorm M h (fun i ↦ v i - 1) ^ 2 =
      gridNorm M h v ^ 2 - 2 * discreteMass M h v + gridInner M h (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [gridNorm_sq hh, gridNorm_sq hh, discreteMass_def,
    gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
    gridInner_comm M h (fun _ ↦ 1) v]
  ring

/-- Shifted discrete mass conservation $(\rho^n - 1, 1) = (\rho^0 - 1, 1)$ for all $n \le N$. -/
theorem remark3_3_shifted_mass
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hτ : τ ≠ 0)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    gridInner M h (fun i ↦ ρ n i - 1) (fun _ ↦ 1) =
      gridInner M h (fun i ↦ ρ 0 i - 1) (fun _ ↦ 1) := by
  have hm := discreteMass_conserved hτ hsol hn
  rw [discreteMass_def, discreteMass_def] at hm
  rw [gridInner_sub_left, gridInner_sub_left, hm]

/-- Shifted discrete energy conservation $\frac{1}{2}[\|u^n\|^2 + |u^n|_1^2 +
(1 - 2\Omega\kappa)\|\rho^n - 1\|^2] = \frac{1}{2}[\|u^0\|^2 + |u^0|_1^2 +
(1 - 2\Omega\kappa)\|\rho^0 - 1\|^2]$ for all $n \le N$. -/
theorem remark3_3_shifted_energy
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    (1 / 2 : ℝ) * (gridNorm M h (u n) ^ 2 + gridSeminorm1 M h (u n) ^ 2 +
        (1 - 2 * Ω * κ) * gridNorm M h (fun i ↦ ρ n i - 1) ^ 2) =
      (1 / 2 : ℝ) * (gridNorm M h (u 0) ^ 2 + gridSeminorm1 M h (u 0) ^ 2 +
        (1 - 2 * Ω * κ) * gridNorm M h (fun i ↦ ρ 0 i - 1) ^ 2) := by
  have hE := discreteEnergy_conserved hh hτ hsol hn
  have hI := discreteMass_conserved hτ hsol hn
  rw [discreteEnergy_def, discreteEnergy_def] at hE
  rw [gridNorm_sub_one_sq hh (ρ n), gridNorm_sub_one_sq hh (ρ 0), hI]
  linarith

/-- Shifted discrete momentum conservation $(u^n, 1) + \Omega\|\rho^n - 1\|^2 =
(u^0, 1) + \Omega\|\rho^0 - 1\|^2$ for all $n \le N$. -/
theorem remark3_3_shifted_momentum
    {M N : ℕ} {h τ κ σ μ Ω : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℕ → ℤ → ℝ}
    (hsol : IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ) {n : ℕ} (hn : n ≤ N) :
    gridInner M h (u n) (fun _ ↦ 1) + Ω * gridNorm M h (fun i ↦ ρ n i - 1) ^ 2 =
      gridInner M h (u 0) (fun _ ↦ 1) + Ω * gridNorm M h (fun i ↦ ρ 0 i - 1) ^ 2 := by
  have hH := discreteMomentum_conserved hh hτ hsol hn
  have hI := discreteMass_conserved hτ hsol hn
  rw [discreteMomentum_def, discreteMomentum_def] at hH
  rw [gridNorm_sub_one_sq hh (ρ n), gridNorm_sub_one_sq hh (ρ 0), hI]
  linarith

/-- Explicit single-step counterexample on $M = 4$ showing that the shifted discrete energy
equation printed literally in Remark 3.3 (`\rho^n - 1` on the right-hand side instead of
`\rho^0 - 1`) fails even along an exact solution of the difference scheme. -/
theorem not_remark3_3_literal_shifted_energy :
    let u0Val : ℤ → ℝ := fun i ↦
      if i % 4 = 1 then 7 / 30 else if i % 4 = 2 then 14 / 15
      else if i % 4 = 3 then -11 / 60 else 1 / 60
    let u1Val : ℤ → ℝ := fun i ↦
      if i % 4 = 1 then -7 / 30 else if i % 4 = 2 then 16 / 15
      else if i % 4 = 3 then 11 / 60 else -1 / 60
    let ρ0Val : ℤ → ℝ := fun i ↦
      if i % 4 = 1 then 5 / 4 else if i % 4 = 2 then 1
      else if i % 4 = 3 then -1 / 4 else 0
    let ρ1Val : ℤ → ℝ := fun i ↦
      if i % 4 = 1 then 3 / 4 else if i % 4 = 2 then 1
      else if i % 4 = 3 then 1 / 4 else 0
    let u : ℕ → ℤ → ℝ := fun n ↦ if n = 0 then u0Val else u1Val
    let ρ : ℕ → ℤ → ℝ := fun n ↦ if n = 0 then ρ0Val else ρ1Val
    let u0 : ℝ → ℝ := fun x ↦
      if x = 1 then 7 / 30 else if x = 2 then 14 / 15
      else if x = 3 then -11 / 60 else 1 / 60
    let ρ0 : ℝ → ℝ := fun x ↦
      if x = 1 then 5 / 4 else if x = 2 then 1
      else if x = 3 then -1 / 4 else 0
    IsDifferenceSchemeSolution 4 1 (gridStep 4 4) (timeStep 1 1) 0 1 0 0 u0 ρ0 u ρ ∧
      (1 / 2 : ℝ) * (gridNorm 4 1 (u 1) ^ 2 + gridSeminorm1 4 1 (u 1) ^ 2 +
          (1 - 2 * 0 * 0) * gridNorm 4 1 (fun i ↦ ρ 1 i - 1) ^ 2) ≠
        (1 / 2 : ℝ) * (gridNorm 4 1 (u 0) ^ 2 + gridSeminorm1 4 1 (u 0) ^ 2 +
          (1 - 2 * 0 * 0) * gridNorm 4 1 (fun i ↦ ρ 1 i - 1) ^ 2) := by
  intro u0Val u1Val ρ0Val ρ1Val u ρ u0 ρ0
  have hper_mod : ∀ (f : ℤ → ℝ) (a b c d : ℝ),
      (∀ i, f i = if i % 4 = 1 then a else if i % 4 = 2 then b
        else if i % 4 = 3 then c else d) →
      Function.Periodic f 4 := fun f a b c d hf i ↦ by
    rw [hf (i + 4), hf i]
    have hm : (i + 4) % 4 = i % 4 := by omega
    rw [hm]
  have hu0_per : Function.Periodic u0Val 4 := hper_mod _ _ _ _ _ fun _ ↦ rfl
  have hu1_per : Function.Periodic u1Val 4 := hper_mod _ _ _ _ _ fun _ ↦ rfl
  have hρ0_per : Function.Periodic ρ0Val 4 := hper_mod _ _ _ _ _ fun _ ↦ rfl
  have hρ1_per : Function.Periodic ρ1Val 4 := hper_mod _ _ _ _ _ fun _ ↦ rfl
  have hgrid : gridStep 4 4 = 1 := by rw [gridStep_def]; norm_num
  have htime : timeStep 1 1 = 1 := by rw [timeStep_def]; norm_num
  refine ⟨?_, ?_⟩
  · rw [isDifferenceSchemeSolution_def, hgrid, htime]
    refine ⟨fun n hn ↦ ?_, fun i hi ↦ ?_, fun n _ ↦ ?_⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [isDifferenceSchemeStep_def]
      constructor
      · intro i hi
        rw [mem_spatialIdx] at hi
        rw [spatialMomOp_apply]
        simp only [timeDiff_apply, timeAvg_apply, u, ρ, ↓reduceIte, Nat.add_eq_zero_iff,
          one_ne_zero, psiOp_apply, centralFirstDiff_def, centralSecondDiff_def, smul_eq_mul]
        rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
          norm_num [u0Val, u1Val, ρ0Val, ρ1Val]
      · intro i hi
        rw [mem_spatialIdx] at hi
        simp only [timeDiff_apply, timeAvg_apply, u, ρ, ↓reduceIte, Nat.add_eq_zero_iff,
          one_ne_zero, centralFirstDiff_def, smul_eq_mul]
        rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
          norm_num [u0Val, u1Val, ρ0Val, ρ1Val]
    · rw [mem_spatialIdx] at hi
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
        simp [u, ρ, u0Val, ρ0Val, u0, ρ0, gridNode_apply]
    · by_cases hn : n = 0
      · subst hn; exact ⟨hu0_per, hρ0_per⟩
      · simp only [u, ρ, hn, ↓reduceIte]; exact ⟨hu1_per, hρ1_per⟩
  · have hIcc : Finset.Icc (1 : ℤ) (4 : ℕ) = {1, 2, 3, 4} := by decide
    have hsum4 : ∀ g : ℤ → ℝ, (∑ i ∈ spatialIdx 4, g i) = g 1 + g 2 + g 3 + g 4 := fun g ↦ by
      rw [spatialIdx_def, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have hgn : ∀ v : ℤ → ℝ, gridNorm 4 1 v ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 :=
      fun v ↦ by
        rw [gridNorm_sq zero_le_one, gridInner_def, one_mul, hsum4]
        ring
    have hgs : ∀ v : ℤ → ℝ, gridSeminorm1 4 1 v ^ 2 =
        (v 1 - v 0) ^ 2 + (v 2 - v 1) ^ 2 + (v 3 - v 2) ^ 2 + (v 4 - v 3) ^ 2 := fun v ↦ by
      rw [gridSeminorm1_sq zero_le_one, gradInner_def, one_mul, hsum4]
      simp only [backwardDiff_def, inv_one, smul_eq_mul, one_mul, sq]; norm_num
    have hu0_eq : u 0 = u0Val := rfl
    have hu1_eq : u 1 = u1Val := rfl
    simp only [hu0_eq, hu1_eq, hgn, hgs]
    norm_num [u0Val, u1Val, ρ1Val]

end

end Papers.arxiv_2304_07563
