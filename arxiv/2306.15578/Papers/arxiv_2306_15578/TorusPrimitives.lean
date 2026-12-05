module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15578.SchwartzOperators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.CoordinateDeriv

/-!
# Multipliers, Integration by Parts, and Torus Primitives on $\mathbb{T}^m \times \mathbb{R}^n$

This module extends `Papers.«arxiv-2306.15578».SchwartzOperators` with:

1. **Integration by parts on $\mathbb{T}^m \times \mathbb{R}^n$**:
   `integral_pderivT_eq_zero`, `integral_pderivT_mul`, `integral_pderivX_eq_zero`,
   `integral_pderivX_mul`, and higher-order `integral_partialDerivTorusEuclid_mul` against smooth
   multipliers of uniform polynomial growth (`IsUniformTempGrowthSmooth`).
2. **Canonical smooth multipliers of uniform polynomial growth**:
   smooth torus functions, Euclidean coordinates and monomials $(-ix)^\gamma$, torus characters,
   the phase multiplier $e^{i\xi A(t)}$ (`phaseMultiplier`, `phaseMultiplierCLE`), and the torus
   exponential multiplier $e^{Q(t)}$ (`expTorusMultiplier`, `expTorusMultiplierCLE`), together with
   derivative conjugation formulas.
3. **Smooth zero-mean torus primitives on $\mathbb{T}^1$**:
   `IsSmoothTorusReal`, `torusMeanReal`, `torusPrimitiveReal`, `torusMeanComplex`,
   `torusPrimitiveComplex`, and the explicit `torusSin` calculation for $a(\sin t + 1)$.

## Main declarations

* `Papers.«arxiv-2306.15578».integral_pderivT_mul`,
  `Papers.«arxiv-2306.15578».integral_pderivX_mul`,
  `Papers.«arxiv-2306.15578».integral_partialDerivTorusEuclid_mul`
* `Papers.«arxiv-2306.15578».isUniformTempGrowthSmooth_of_smoothTorus`,
  `Papers.«arxiv-2306.15578».isUniformTempGrowthSmooth_euclidMonomial`,
  `Papers.«arxiv-2306.15578».isUniformTempGrowthSmooth_torusChar`
* `Papers.«arxiv-2306.15578».phaseMultiplier`, `Papers.«arxiv-2306.15578».phaseMultiplierCLE`,
  `Papers.«arxiv-2306.15578».expTorusMultiplier`, `Papers.«arxiv-2306.15578».expTorusMultiplierCLE`
* `Papers.«arxiv-2306.15578».IsSmoothTorusReal`, `Papers.«arxiv-2306.15578».torusMeanReal`,
  `Papers.«arxiv-2306.15578».torusPrimitiveReal`, `Papers.«arxiv-2306.15578».torusMeanComplex`,
  `Papers.«arxiv-2306.15578».torusPrimitiveComplex`, `Papers.«arxiv-2306.15578».torusSin`

## Source correspondence

* Section 2, lines 390–395 of `main_atual.tex`:
  smooth multipliers of uniform polynomial growth (monomials, torus characters, and integration
  by parts).
* Section 3.2, lines 634–702 and 741–747:
  smooth zero-mean primitives $A(t)$, $Q(t)$, unitary/invertible multipliers $e^{i\xi A(t)}$ and
  $e^{Q(t)}$, derivative conjugation formulas, and mean computation for $a(\sin t + 1)$.
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal Manifold NNReal Real
open scoped Papers.arxiv_2306_15578

/-! ### Section 1: Integration by Parts on $\mathbb{T}^m \times \mathbb{R}^n$ -/

private lemma integrable_torusEuclidSchwartz_mul {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) (f : TorusEuclidSchwartz m n) :
    Integrable (fun p : Torus m × Euclid n ↦ g p * f p) volume := by
  have hint := integrable_torusEuclidSchwartz (mulTempGrowthCLM g hg f)
  exact hint.congr (ae_of_all _ fun p ↦ (mulTempGrowthCLM_apply g hg f p).symm)

private lemma pderivT_integral_torus_zero_aux {m : ℕ} (h : Torus m → ℂ)
    (hh : ContDiff ℝ ∞ (h ∘ torusMk)) (i : Fin m) :
    ∫ t : Torus m, pderivT (m := m) (n := 0) i
      (fun p : Torus m × Euclid 0 ↦ h p.1) (t, 0) = 0 := by
  rcases m with _ | m'
  · exact i.elim0
  · let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ AddCircle (2 * Real.pi)) i)
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove _ i
    let F : AddCircle (2 * Real.pi) × (Fin m' → AddCircle (2 * Real.pi)) → ℂ := fun q ↦
      pderivT (m := m' + 1) (n := 0) i (fun p : Torus (m' + 1) × Euclid 0 ↦ h p.1) (e.symm q, 0)
    have hF_comp : ∫ q, F q = ∫ t : Torus (m' + 1),
        pderivT (m := m' + 1) (n := 0) i (fun p ↦ h p.1) (t, 0) :=
      hmp.symm.integral_comp' (fun t : Torus (m' + 1) ↦
        pderivT (m := m' + 1) (n := 0) i (fun p ↦ h p.1) (t, 0))
    rw [← hF_comp]
    have hsmooth : IsSmoothTorusEuclid (m := m' + 1) (n := 0)
        (fun p : Torus (m' + 1) × Euclid 0 ↦ h p.1) := hh.comp contDiff_fst
    have hcont : Continuous (fun t : Torus (m' + 1) ↦
        pderivT (m := m' + 1) (n := 0) i (fun p ↦ h p.1) (t, 0)) := by
      have hlift : Continuous (fun τ : Fin (m' + 1) → ℝ ↦
          pderivT (m := m' + 1) (n := 0) i (fun p ↦ h p.1) (torusMk τ, 0)) := by
        have hev : (fun τ : Fin (m' + 1) → ℝ ↦
            pderivT (m := m' + 1) (n := 0) i (fun p ↦ h p.1) (torusMk τ, 0)) =
            fun τ ↦ fderiv ℝ (liftTorusEuclid (fun p : Torus (m' + 1) × Euclid 0 ↦ h p.1))
              (τ, 0) (torusCoverBasis i) := by
          ext τ
          have h1 := liftTorusEuclid_pderivT_eq_fderiv hsmooth i (τ, 0)
          rw [liftTorusEuclid_apply] at h1
          exact h1
        rw [hev]
        have hfderiv : Continuous (fderiv ℝ
            (liftTorusEuclid (fun p : Torus (m' + 1) × Euclid 0 ↦ h p.1))) :=
          hsmooth.continuous_fderiv (by simp)
        exact (hfderiv.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
      exact (isOpenQuotientMap_torusMk (m := m' + 1)).isQuotientMap.continuous_iff.mpr hlift
    have hint_prod : Integrable F (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t' ↦ ?_)
    dsimp only [F]
    have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ : AddCircle (2 * Real.pi) ↦
        pderivT (m := m' + 1) (n := 0) i
          (fun p : Torus (m' + 1) × Euclid 0 ↦ h p.1) (e.symm (θ, t'), 0))
    rw [← hpre]
    obtain ⟨τ', ht'⟩ : ∃ τ' : Fin m' → ℝ, torusMk τ' = t' := surjective_torusMk t'
    let τ₀ : Fin (m' + 1) → ℝ := i.insertNth 0 τ'
    have hderiv_at : ∀ s : ℝ,
        HasDerivAt (fun u : ℝ ↦ h (torusMk (Function.update τ₀ i u)))
          (pderivT (m := m' + 1) (n := 0) i (fun p : Torus (m' + 1) × Euclid 0 ↦ h p.1)
            (e.symm (↑s, t'), 0)) s := by
      intro s
      have he_eq : e.symm (↑s, t') = torusMk (Function.update τ₀ i s) := by
        ext k
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, torusMk_apply]
        rcases eq_or_ne k i with rfl | hk
        · simp [Function.update_self]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          rw [Function.update_of_ne hk]
          simp [τ₀, ← ht']
      rw [he_eq]
      let τs := Function.update τ₀ i s
      have hd := hasDerivAt_pderivT_cover hsmooth i τs 0
      have hupd : (fun u : ℝ ↦ h (torusMk (Function.update τ₀ i u))) =
          (fun w : ℝ ↦ liftTorusEuclid (fun p : Torus (m' + 1) × Euclid 0 ↦ h p.1)
            ((τs, 0) + w • torusCoverBasis i)) ∘ fun u ↦ u - s := by
        ext u
        dsimp only [Function.comp_apply]
        rw [liftTorusEuclid_apply]
        congr 1; ext k
        by_cases hk : k = i
        · subst hk; simp [τs, Function.update_self, torusCoverBasis_def]
        · simp [τs, torusCoverBasis_def, hk]
      have hsub : HasDerivAt (fun u : ℝ ↦ u - s) 1 s := by
        simpa using (hasDerivAt_id s).sub_const s
      rw [hupd]
      simpa using hd.scomp_of_eq s hsub (by simp)
    have hcont_deriv : Continuous (fun s : ℝ ↦
        pderivT (m := m' + 1) (n := 0) i (fun p : Torus (m' + 1) × Euclid 0 ↦ h p.1)
          (e.symm (↑s, t'), 0)) := by
      have hlift : Continuous (fun u : ℝ ↦ fderiv ℝ (h ∘ torusMk) (Function.update τ₀ i u)
          (Pi.single i 1)) := by
        have hcd : Continuous (fderiv ℝ (h ∘ torusMk)) := hh.continuous_fderiv (by simp)
        have hupd_cont : Continuous (fun u : ℝ ↦ Function.update τ₀ i u) := by
          rw [continuous_pi_iff]
          intro k
          by_cases hk : k = i
          · subst hk; simpa using continuous_id'
          · simp only [Function.update_of_ne hk]; exact continuous_const
        exact (hcd.comp hupd_cont).clm_apply continuous_const
      refine hlift.congr fun s ↦ ?_
      have hd1 := hderiv_at s
      have hcomp : HasDerivAt (fun u : ℝ ↦ (h ∘ torusMk) (Function.update τ₀ i u))
          (fderiv ℝ (h ∘ torusMk) (Function.update τ₀ i s) (Pi.single i 1)) s := by
        have hupd_eq : (fun u : ℝ ↦ Function.update τ₀ i u) =
            fun u : ℝ ↦ Function.update τ₀ i s + (u - s) • Pi.single i 1 := by
          ext u k
          by_cases hk : k = i
          · subst hk; simp [Function.update_self]
          · simp [hk]
        have hfun_eq : (fun u : ℝ ↦ (h ∘ torusMk) (Function.update τ₀ i u)) =
            (h ∘ torusMk) ∘ fun u : ℝ ↦ Function.update τ₀ i s + (u - s) • Pi.single i 1 := by
          ext u; exact congr_arg (h ∘ torusMk) (congrFun hupd_eq u)
        rw [hfun_eq]
        have hf1 : HasFDerivAt (h ∘ torusMk) (fderiv ℝ (h ∘ torusMk) (Function.update τ₀ i s))
            (Function.update τ₀ i s + (s - s) • Pi.single i 1) := by
          simpa using ((hh.differentiable (by simp)) _).hasFDerivAt
        have hf2 : HasDerivAt (fun u : ℝ ↦ Function.update τ₀ i s + (u - s) • Pi.single i 1)
            (Pi.single i 1) s := by
          simpa using (((hasDerivAt_id s).sub_const s).smul_const (Pi.single i 1)).const_add
            (Function.update τ₀ i s)
        exact hf1.comp_hasDerivAt s hf2
      exact (hd1.unique hcomp).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 0 + 2 * Real.pi)
      (fun s _ ↦ hderiv_at s) (hcont_deriv.intervalIntegrable 0 (0 + 2 * Real.pi))
    have hper : Function.update τ₀ i (0 + 2 * Real.pi) =
        Function.update τ₀ i 0 + Pi.single i (2 * Real.pi) := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [Function.update_self]
      · simp [hk]
    have hmk_per : torusMk (Function.update τ₀ i (0 + 2 * Real.pi)) =
        torusMk (Function.update τ₀ i 0) := by
      have hadd := torusMk_add_int_mul_two_pi (Function.update τ₀ i 0) (Pi.single i 1)
      have hpi : (fun k : Fin (m' + 1) ↦
            ((Pi.single (M := fun _ ↦ ℤ) i 1 k : ℤ) : ℝ) * (2 * Real.pi)) =
          Pi.single i (2 * Real.pi) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      rw [hper, ← hpi]
      exact hadd
    rw [hmk_per, sub_self] at hftc
    simpa only [zero_add, Pi.zero_apply] using hftc

theorem integral_pderivT_eq_zero {m n : ℕ} (i : Fin m) (f : TorusEuclidSchwartz m n) :
    ∫ p : Torus m × Euclid n, pderivT i f p = 0 := by
  have hint : Integrable (fun p : Torus m × Euclid n ↦ pderivT i f p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_torusEuclidSchwartz (pderivTCLM m n i f)).congr
      (ae_of_all _ fun p ↦ (pderivTCLM_apply m n i f p))
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  let h : Torus m → ℂ := fun t ↦ f (t, x)
  have hh : ContDiff ℝ ∞ (h ∘ torusMk) :=
    f.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hsm_h : IsSmoothTorusEuclid (m := m) (n := 0) (fun p : Torus m × Euclid 0 ↦ h p.1) :=
    hh.comp contDiff_fst
  have heq : (fun t : Torus m ↦ pderivT i f (t, x)) =
      fun t : Torus m ↦ pderivT (m := m) (n := 0) i
        (fun p : Torus m × Euclid 0 ↦ h p.1) (t, 0) := by
    ext t
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    have hd1 := hasDerivAt_pderivT_cover f.smooth i τ x
    have hd2 := hasDerivAt_pderivT_cover hsm_h i τ 0
    have hfun : (fun s : ℝ ↦ liftTorusEuclid f ((τ, x) + s • torusCoverBasis i)) =
        fun s : ℝ ↦ liftTorusEuclid (fun p : Torus m × Euclid 0 ↦ h p.1)
          ((τ, 0) + s • torusCoverBasis i) := by
      ext s
      simp [liftTorusEuclid_apply, h, torusCoverBasis_def]
    rw [hfun] at hd1
    exact hd1.unique hd2
  rw [heq]
  exact pderivT_integral_torus_zero_aux h hh i

/-- Integration by parts in a torus coordinate $t_i$ against a smooth polynomial-growth
multiplier $g$:
$$\int_{\mathbb{T}^m \times \mathbb{R}^n} g(t, x) \, \partial_{t_i} f(t, x) \, dt \, dx
  = -\int_{\mathbb{T}^m \times \mathbb{R}^n} (\partial_{t_i} g)(t, x) \, f(t, x) \, dt \, dx.$$ -/
theorem integral_pderivT_mul {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) (i : Fin m) (f : TorusEuclidSchwartz m n) :
    ∫ p : Torus m × Euclid n, g p * pderivT i f p =
      -∫ p : Torus m × Euclid n, pderivT i g p * f p := by
  have hprod : pderivTCLM m n i (mulTempGrowthCLM g hg f) =
      mulTempGrowthCLM (pderivT i g) (hg.pderivT i) f +
        mulTempGrowthCLM g hg (pderivTCLM m n i f) :=
    pderivT_mulTempGrowthCLM hg i f
  have hzero : ∫ p : Torus m × Euclid n, pderivT i (mulTempGrowthCLM g hg f) p = 0 :=
    integral_pderivT_eq_zero i (mulTempGrowthCLM g hg f)
  have heq : ∫ p : Torus m × Euclid n,
      (pderivT i g p * f p + g p * pderivT i f p) = 0 := by
    have hfun : (fun p : Torus m × Euclid n ↦ pderivT i g p * f p + g p * pderivT i f p) =
        fun p ↦ pderivT i (mulTempGrowthCLM g hg f) p := by
      ext p
      have hpt := congr_arg (fun φ : TorusEuclidSchwartz m n ↦ φ p) hprod
      simpa [pderivTCLM_apply, mulTempGrowthCLM_apply] using hpt.symm
    rw [hfun]
    exact hzero
  have hint1 : Integrable (fun p : Torus m × Euclid n ↦ pderivT i g p * f p) volume :=
    integrable_torusEuclidSchwartz_mul (pderivT i g) (hg.pderivT i) f
  have hint2 : Integrable (fun p : Torus m × Euclid n ↦ g p * pderivT i f p) volume := by
    simpa [pderivTCLM_apply] using integrable_torusEuclidSchwartz_mul g hg (pderivTCLM m n i f)
  rw [integral_add hint1 hint2] at heq
  exact eq_neg_of_add_eq_zero_right heq

theorem integral_pderivX_eq_zero {m n : ℕ} (j : Fin n) (f : TorusEuclidSchwartz m n) :
    ∫ p : Torus m × Euclid n, pderivX j f p = 0 := by
  have hint : Integrable (fun p : Torus m × Euclid n ↦ pderivX j f p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_torusEuclidSchwartz (pderivXCLM m n j f)).congr
      (ae_of_all _ fun p ↦ (pderivXCLM_apply m n j f p))
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  let φ : SchwartzMap (Euclid n) ℂ := sliceSchwartz f t
  have heq : (fun x : Euclid n ↦ pderivX j f (t, x)) =
      fun x : Euclid n ↦ (1 : ℂ) * fderiv ℝ (φ : Euclid n → ℂ) x (EuclideanSpace.single j 1) := by
    ext x
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    rw [one_mul]
    have hd1 := hasDerivAt_pderivX_cover f.smooth j τ x
    have hd2 : HasDerivAt (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single j 1))
        (fderiv ℝ (φ : Euclid n → ℂ) x (EuclideanSpace.single j 1)) 0 := by
      have hg1 : HasFDerivAt (φ : Euclid n → ℂ) (fderiv ℝ (φ : Euclid n → ℂ) x)
          (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
        simpa using (φ.differentiableAt (x := x)).hasFDerivAt
      have hg2 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
      exact hg1.comp_hasDerivAt 0 hg2
    have hfun : (fun s : ℝ ↦ liftTorusEuclid f ((τ, x) + s • euclidCoverBasis j)) =
        fun s : ℝ ↦ φ (x + s • EuclideanSpace.single j 1) := by
      ext s
      simp [φ, sliceSchwartz_apply, liftTorusEuclid_apply, euclidCoverBasis_def]
    rw [hfun] at hd1
    exact hd1.unique hd2
  rw [heq]
  have hf_int : Integrable (fun x : Euclid n ↦ fderiv ℝ (φ : Euclid n → ℂ) x
      (EuclideanSpace.single j (1 : ℝ))) volume := by
    have hline : (fun x : Euclid n ↦ fderiv ℝ (φ : Euclid n → ℂ) x
        (EuclideanSpace.single j (1 : ℝ))) =
        fun x ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ) x := by
      ext x
      exact (SchwartzMap.lineDerivOp_apply_eq_fderiv (EuclideanSpace.single j (1 : ℝ)) φ x).symm
    rw [hline]
    exact (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ).integrable
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (E := Euclid n) (F := ℂ) (G := ℂ) (W := ℂ) (μ := volume)
    (f := fun _ : Euclid n ↦ (1 : ℂ)) (g := (φ : Euclid n → ℂ))
    (v := EuclideanSpace.single j 1) (B := ContinuousLinearMap.mul ℝ ℂ)
    (by simp)
    (by simpa using hf_int)
    (by simpa using φ.integrable)
    (fun x _ ↦ differentiableAt_const _)
    (fun x _ ↦ φ.differentiableAt)
  simpa [fderiv_const] using hibp

/-- Integration by parts in a Euclidean coordinate $x_j$ against a smooth polynomial-growth
multiplier $g$:
$$\int_{\mathbb{T}^m \times \mathbb{R}^n} g(t, x) \, \partial_{x_j} f(t, x) \, dt \, dx
  = -\int_{\mathbb{T}^m \times \mathbb{R}^n} (\partial_{x_j} g)(t, x) \, f(t, x) \, dt \, dx.$$ -/
theorem integral_pderivX_mul {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) (j : Fin n) (f : TorusEuclidSchwartz m n) :
    ∫ p : Torus m × Euclid n, g p * pderivX j f p =
      -∫ p : Torus m × Euclid n, pderivX j g p * f p := by
  have hprod : pderivXCLM m n j (mulTempGrowthCLM g hg f) =
      mulTempGrowthCLM (pderivX j g) (hg.pderivX j) f +
        mulTempGrowthCLM g hg (pderivXCLM m n j f) :=
    pderivX_mulTempGrowthCLM hg j f
  have hzero : ∫ p : Torus m × Euclid n, pderivX j (mulTempGrowthCLM g hg f) p = 0 :=
    integral_pderivX_eq_zero j (mulTempGrowthCLM g hg f)
  have heq : ∫ p : Torus m × Euclid n,
      (pderivX j g p * f p + g p * pderivX j f p) = 0 := by
    have hfun : (fun p : Torus m × Euclid n ↦ pderivX j g p * f p + g p * pderivX j f p) =
        fun p ↦ pderivX j (mulTempGrowthCLM g hg f) p := by
      ext p
      have hpt := congr_arg (fun φ : TorusEuclidSchwartz m n ↦ φ p) hprod
      simpa [pderivXCLM_apply, mulTempGrowthCLM_apply] using hpt.symm
    rw [hfun]
    exact hzero
  have hint1 : Integrable (fun p : Torus m × Euclid n ↦ pderivX j g p * f p) volume :=
    integrable_torusEuclidSchwartz_mul (pderivX j g) (hg.pderivX j) f
  have hint2 : Integrable (fun p : Torus m × Euclid n ↦ g p * pderivX j f p) volume := by
    simpa [pderivXCLM_apply] using integrable_torusEuclidSchwartz_mul g hg (pderivXCLM m n j f)
  rw [integral_add hint1 hint2] at heq
  exact eq_neg_of_add_eq_zero_right heq

private lemma partialDerivTorusEuclid_add_single_left {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g)
    (α : Fin m → ℕ) (β : Fin n → ℕ) (i : Fin m) :
    partialDerivTorusEuclid (α + Pi.single i 1) β g =
      pderivT i (partialDerivTorusEuclid α β g) := by
  have h := partialDerivTorusEuclid_comp hg (Pi.single i 1) α 0 β
  rw [zero_add, add_comm (Pi.single i 1) α] at h
  rw [← h, ← pderivT_eq_partialDerivTorusEuclid (hg.partialDerivTorusEuclid α β) i]

private lemma partialDerivTorusEuclid_add_single_right {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g)
    (α : Fin m → ℕ) (β : Fin n → ℕ) (j : Fin n) :
    partialDerivTorusEuclid α (β + Pi.single j 1) g =
      pderivX j (partialDerivTorusEuclid α β g) := by
  have h := partialDerivTorusEuclid_comp hg 0 α (Pi.single j 1) β
  rw [zero_add, add_comm (Pi.single j 1) β] at h
  rw [← h, ← pderivX_eq_partialDerivTorusEuclid (hg.partialDerivTorusEuclid α β) j]

/-- Higher-order integration by parts on $\mathbb{T}^m \times \mathbb{R}^n$:
$$\int_{\mathbb{T}^m \times \mathbb{R}^n} g \, \partial_t^\alpha \partial_x^\beta f
  = (-1)^{|\alpha| + |\beta|}
    \int_{\mathbb{T}^m \times \mathbb{R}^n} (\partial_t^\alpha \partial_x^\beta g) \, f.$$ -/
theorem integral_partialDerivTorusEuclid_mul {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) (α : Fin m → ℕ) (β : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) :
    ∫ p : Torus m × Euclid n, g p * partialDerivTorusEuclid α β f p =
      (-1 : ℂ) ^ (multiIndexLen α + multiIndexLen β) *
        ∫ p : Torus m × Euclid n, partialDerivTorusEuclid α β g p * f p := by
  have haux : ∀ (d : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ)
      (hd : multiIndexLen α + multiIndexLen β = d) (g : Torus m × Euclid n → ℂ)
      (hg : IsUniformTempGrowthSmooth g) (f : TorusEuclidSchwartz m n),
      ∫ p : Torus m × Euclid n, g p * partialDerivTorusEuclid α β f p =
        (-1 : ℂ) ^ d *
          ∫ p : Torus m × Euclid n, partialDerivTorusEuclid α β g p * f p := by
    intro d
    induction d with
    | zero =>
      intro α β hd g hg f
      have hα : α = 0 := by
        ext i
        have hi : α i ≤ multiIndexLen α :=
          Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        change α i = 0; omega
      have hβ : β = 0 := by
        ext j
        have hj : β j ≤ multiIndexLen β :=
          Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        change β j = 0; omega
      subst hα; subst hβ
      simp [partialDerivTorusEuclid_zero_zero]
    | succ d ih =>
      intro α β hd g hg f
      by_cases hα0 : ∃ i : Fin m, 0 < α i
      · obtain ⟨i, hi⟩ := hα0
        let α' : Fin m → ℕ := Function.update α i (α i - 1)
        have hα_eq : α = α' + Pi.single i 1 := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [α', Function.update_self]; omega
          · simp [α', Function.update_of_ne hk, Pi.single_eq_of_ne hk]
        have hlen' : multiIndexLen α' + multiIndexLen β = d := by
          have h1 : multiIndexLen α = multiIndexLen α' + 1 := by
            rw [hα_eq, multiIndexLen_add, multiIndexLen_single]
          omega
        have hf_step : partialDerivTorusEuclid α β f =
            partialDerivTorusEuclid α' β (pderivTCLM m n i f) := by
          have hc := partialDerivTorusEuclid_comp f.smooth α' (Pi.single i 1) β 0
          rw [add_zero] at hc
          rw [hα_eq, ← hc]
          congr 1
        have hg_step : partialDerivTorusEuclid α β g =
            pderivT i (partialDerivTorusEuclid α' β g) := by
          rw [hα_eq]
          exact partialDerivTorusEuclid_add_single_left hg.smooth α' β i
        rw [hf_step, ih α' β hlen' g hg (pderivTCLM m n i f)]
        simp_rw [pderivTCLM_apply]
        rw [integral_pderivT_mul (partialDerivTorusEuclid α' β g)
          (hg.partialDerivTorusEuclid α' β) i f, hg_step]
        ring
      · push Not at hα0
        have hαz : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hα0 i)
        have hβpos : ∃ j : Fin n, 0 < β j := by
          by_contra hnone
          push Not at hnone
          have hβz : β = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (hnone j)
          rw [hαz, hβz, multiIndexLen_zero, multiIndexLen_zero] at hd
          omega
        obtain ⟨j, hj⟩ := hβpos
        let β' : Fin n → ℕ := Function.update β j (β j - 1)
        have hβ_eq : β = β' + Pi.single j 1 := by
          ext k
          by_cases hk : k = j
          · subst hk; simp [β', Function.update_self]; omega
          · simp [β', Function.update_of_ne hk, Pi.single_eq_of_ne hk]
        have hlen' : multiIndexLen α + multiIndexLen β' = d := by
          have h1 : multiIndexLen β = multiIndexLen β' + 1 := by
            rw [hβ_eq, multiIndexLen_add, multiIndexLen_single]
          omega
        have hf_step : partialDerivTorusEuclid α β f =
            partialDerivTorusEuclid α β' (pderivXCLM m n j f) := by
          have hc := partialDerivTorusEuclid_comp f.smooth α 0 β' (Pi.single j 1)
          rw [add_zero] at hc
          rw [hβ_eq, ← hc]
          congr 1
        have hg_step : partialDerivTorusEuclid α β g =
            pderivX j (partialDerivTorusEuclid α β' g) := by
          rw [hβ_eq]
          exact partialDerivTorusEuclid_add_single_right hg.smooth α β' j
        rw [hf_step, ih α β' hlen' g hg (pderivXCLM m n j f)]
        simp_rw [pderivXCLM_apply]
        rw [integral_pderivX_mul (partialDerivTorusEuclid α β' g)
          (hg.partialDerivTorusEuclid α β') j f, hg_step]
        ring
  exact haux (multiIndexLen α + multiIndexLen β) α β rfl g hg f

/-! ### Section 2: Canonical Smooth Multipliers of Uniform Polynomial Growth -/

theorem isUniformTempGrowthSmooth_of_smoothTorus {m n : ℕ} (a : Torus m → ℂ)
    (ha : IsSmoothTorus a) :
    IsUniformTempGrowthSmooth (fun p : Torus m × Euclid n ↦ a p.1) := by
  have hsmooth : IsSmoothTorusEuclid (fun p : Torus m × Euclid n ↦ a p.1) :=
    ha.comp contDiff_fst
  refine ⟨hsmooth, fun α β ↦ ?_⟩
  by_cases hβ : β = 0
  · subst hβ
    have hcont : Continuous (fun t : Torus m ↦
        ‖partialDerivTorusEuclid α (0 : Fin n → ℕ)
          (fun p : Torus m × Euclid n ↦ a p.1) (t, 0)‖) := by
      have hlift : Continuous (fun τ : Fin m → ℝ ↦
          ‖partialDerivTorusEuclid α (0 : Fin n → ℕ)
            (fun p : Torus m × Euclid n ↦ a p.1) (torusMk τ, 0)‖) := by
        have heq := liftTorusEuclid_partialDerivTorusEuclid hsmooth α 0
        have hcomp_cont : Continuous (fun τ : Fin m → ℝ ↦
            ‖TauCeti.iteratedFDerivAlong ℝ (coverDirList α (0 : Fin n → ℕ))
              (liftTorusEuclid (fun p : Torus m × Euclid n ↦ a p.1)) (τ, 0)‖) := by
          refine Continuous.norm ?_
          have hcd : ContDiff ℝ 0 (TauCeti.iteratedFDerivAlong ℝ (coverDirList α (0 : Fin n → ℕ))
              (liftTorusEuclid (fun p : Torus m × Euclid n ↦ a p.1))) :=
            hsmooth.iteratedFDerivAlong (m := (0 : WithTop ℕ∞)) (coverDirList α 0) (by simp)
          exact hcd.continuous.comp (continuous_id.prodMk continuous_const)
        refine hcomp_cont.congr fun τ ↦ ?_
        have hpt := congr_fun heq (τ, 0)
        rw [liftTorusEuclid_apply] at hpt
        rw [hpt]
      exact (isOpenQuotientMap_torusMk (m := m)).isQuotientMap.continuous_iff.mpr hlift
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hcont.continuousOn
    let C := ‖partialDerivTorusEuclid α (0 : Fin n → ℕ)
      (fun p : Torus m × Euclid n ↦ a p.1) (t₀, 0)‖
    refine ⟨C, 0, norm_nonneg _, fun t x ↦ ?_⟩
    rw [pow_zero, mul_one]
    have hconst_x : partialDerivTorusEuclid α (0 : Fin n → ℕ)
        (fun p : Torus m × Euclid n ↦ a p.1) (t, x) =
        partialDerivTorusEuclid α (0 : Fin n → ℕ)
          (fun p : Torus m × Euclid n ↦ a p.1) (t, 0) := by
      obtain ⟨τ, rfl⟩ := surjective_torusMk t
      have heq := liftTorusEuclid_partialDerivTorusEuclid hsmooth α 0
      have h1 := congr_fun heq (τ, x)
      have h2 := congr_fun heq (τ, 0)
      rw [liftTorusEuclid_apply] at h1 h2
      rw [h1, h2]
      have hconst_list : ∀ (L : List ((Fin m → ℝ) × Euclid n)),
          (∀ w ∈ L, w.2 = 0) →
          ∀ (σ : Fin m → ℝ) (y : Euclid n),
            TauCeti.iteratedFDerivAlong ℝ L
              (liftTorusEuclid (fun p : Torus m × Euclid n ↦ a p.1)) (σ, y) =
            TauCeti.iteratedFDerivAlong ℝ L
              (liftTorusEuclid (fun p : Torus m × Euclid n ↦ a p.1)) (σ, 0) := by
        intro L hL
        induction L with
        | nil =>
          intro σ y
          simp [TauCeti.iteratedFDerivAlong_nil, liftTorusEuclid_apply]
        | cons w ws ih =>
          intro σ y
          have hw0 : w.2 = 0 := hL w (by simp)
          have hws : ∀ u ∈ ws, u.2 = 0 := fun u hu ↦ hL u (by simp [hu])
          rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply]
          have hsm_ws : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ ws
              (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1))) :=
            hsmooth.iteratedFDerivAlong (m := ∞) ws (by simp)
          have hderiv_1 : HasDerivAt
              (fun s : ℝ ↦ TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1)) ((σ, y) + s • w))
              (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1))) (σ, y) w) 0 := by
            have hf1 : HasFDerivAt (TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1)))
                (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ ws
                  (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1))) (σ, y))
                ((σ, y) + (0 : ℝ) • w) := by
              simpa using ((hsm_ws.differentiable (by simp)) (σ, y)).hasFDerivAt
            have hf2 : HasDerivAt (fun s : ℝ ↦ (σ, y) + s • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (σ, y)
            exact hf1.comp_hasDerivAt 0 hf2
          have hderiv_2 : HasDerivAt
              (fun s : ℝ ↦ TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1)) ((σ, 0) + s • w))
              (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1))) (σ, 0) w) 0 := by
            have hf1 : HasFDerivAt (TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1)))
                (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ ws
                  (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1))) (σ, 0))
                ((σ, 0) + (0 : ℝ) • w) := by
              simpa using ((hsm_ws.differentiable (by simp)) (σ, 0)).hasFDerivAt
            have hf2 : HasDerivAt (fun s : ℝ ↦ (σ, 0) + s • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (σ, 0)
            exact hf1.comp_hasDerivAt 0 hf2
          have heq_s : (fun s : ℝ ↦ TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1)) ((σ, y) + s • w)) =
              fun s : ℝ ↦ TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1)) ((σ, 0) + s • w) := by
            ext s
            change TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1))
                (σ + s • w.1, y + s • w.2) =
              TauCeti.iteratedFDerivAlong ℝ ws
                (liftTorusEuclid (fun q : Torus m × Euclid n ↦ a q.1))
                (σ + s • w.1, 0 + s • w.2)
            rw [ih hws (σ + s • w.1) (y + s • w.2), ih hws (σ + s • w.1) (0 + s • w.2)]
          rw [heq_s] at hderiv_1
          exact hderiv_1.unique hderiv_2
      refine hconst_list (coverDirList α (0 : Fin n → ℕ)) (fun w hw ↦ ?_) τ x
      have hc : 0 < (coverDirList α (0 : Fin n → ℕ)).count w := List.count_pos_iff.mpr hw
      rw [coverDirList_count] at hc
      have h0 : ∑ j : Fin n,
          (if euclidCoverBasis (m := m) j = w then (0 : Fin n → ℕ) j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp only [Pi.zero_apply]; split_ifs <;> rfl
      rw [h0, add_zero] at hc
      have hex : ∃ i ∈ Finset.univ,
          (if torusCoverBasis (n := n) i = w then α i else 0) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hs : ∑ i : Fin m, (if torusCoverBasis (n := n) i = w then α i else 0) = 0 :=
          Finset.sum_eq_zero hnone
        omega
      obtain ⟨i, _, hi⟩ := hex
      split_ifs at hi with hwi
      · subst hwi; rfl
      · exact (hi rfl).elim
    rw [hconst_x]
    exact ht₀ (Set.mem_univ t)
  · have hex : ∃ j : Fin n, 0 < β j := by
      by_contra hnone
      push Not at hnone
      exact hβ (funext fun j ↦ Nat.eq_zero_of_le_zero (hnone j))
    obtain ⟨j, hj⟩ := hex
    let β' : Fin n → ℕ := Function.update β j (β j - 1)
    have hβ_eq : β = β' + Pi.single j 1 := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [β', Function.update_self]; omega
      · simp [β', Function.update_of_ne hk, Pi.single_eq_of_ne hk]
    have hzero : partialDerivTorusEuclid α β (fun p : Torus m × Euclid n ↦ a p.1) = 0 := by
      have hc := partialDerivTorusEuclid_comp hsmooth α 0 β' (Pi.single j 1)
      rw [add_zero] at hc
      rw [hβ_eq, ← hc]
      have h0 : partialDerivTorusEuclid (0 : Fin m → ℕ) (Pi.single j 1)
          (fun p : Torus m × Euclid n ↦ a p.1) = 0 := by
        rw [← pderivX_eq_partialDerivTorusEuclid hsmooth j]
        ext ⟨t, x⟩
        obtain ⟨τ, rfl⟩ := surjective_torusMk t
        have hconst : HasDerivAt
            (fun s : ℝ ↦ liftTorusEuclid (fun p : Torus m × Euclid n ↦ a p.1)
              ((τ, x) + s • euclidCoverBasis j)) 0 0 := by
          have heq : (fun s : ℝ ↦ liftTorusEuclid (fun p : Torus m × Euclid n ↦ a p.1)
              ((τ, x) + s • euclidCoverBasis j)) = fun _ ↦ a (torusMk τ) := by
            ext s; simp [liftTorusEuclid_apply, euclidCoverBasis_def]
          rw [heq]; exact hasDerivAt_const 0 _
        exact (hasDerivAt_pderivX_cover hsmooth j τ x).unique hconst
      rw [h0]
      exact partialDerivTorusEuclid_zero_fun α β'
    refine ⟨0, 0, le_rfl, fun t x ↦ ?_⟩
    rw [hzero, Pi.zero_apply, norm_zero, zero_mul]

theorem isUniformTempGrowthSmooth_euclidCoord {m n : ℕ} (j : Fin n) :
    IsUniformTempGrowthSmooth (fun p : Torus m × Euclid n ↦ (p.2 j : ℂ)) := by
  let L : ((Fin m → ℝ) × Euclid n) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ _ _))
  have hsmooth : IsSmoothTorusEuclid (fun p : Torus m × Euclid n ↦ (p.2 j : ℂ)) := L.contDiff
  refine isUniformTempGrowthSmooth_of_iteratedFDeriv hsmooth fun d ↦ ?_
  have hL : liftTorusEuclid (fun p : Torus m × Euclid n ↦ (p.2 j : ℂ)) = L := rfl
  rw [hL]
  cases d with
  | zero =>
    refine ⟨1, 1, zero_le_one, fun τ x ↦ ?_⟩
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
      one_mul, pow_one]
    change ‖(x j : ℂ)‖ ≤ 1 + ‖x‖ ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hx : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
    nlinarith [norm_nonneg x]
  | succ d =>
    cases d with
    | zero =>
      refine ⟨‖L‖, 0, norm_nonneg L, fun τ x ↦ ?_⟩
      rw [pow_zero, mul_one]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun v ↦ ?_
      rw [iteratedFDeriv_one_apply, L.fderiv]
      simpa [mul_comm] using L.le_opNorm (v 0)
    | succ d' =>
      refine ⟨0, 0, le_rfl, fun τ x ↦ ?_⟩
      have hzero : iteratedFDeriv ℝ (d' + 2) L (τ, x) = 0 := by
        rw [iteratedFDeriv_succ_eq_comp_right]
        have hf : (fun y : (Fin m → ℝ) × Euclid n ↦ fderiv ℝ (L : _ → ℂ) y) = fun _ ↦ L :=
          funext fun _ ↦ L.fderiv
        have hconst : ∀ k ≥ 1,
            iteratedFDeriv ℝ k (fun _ : (Fin m → ℝ) × Euclid n ↦ L) (τ, x) = 0 := by
          intro k hk
          rcases k with _ | k'
          · omega
          · rw [iteratedFDeriv_succ_const]; rfl
        have h1 : iteratedFDeriv ℝ (d' + 1)
            (fun y : (Fin m → ℝ) × Euclid n ↦ fderiv ℝ (L : _ → ℂ) y) (τ, x) = 0 := by
          rw [hf]; exact hconst (d' + 1) (by omega)
        dsimp only [Function.comp_apply]
        rw [h1]
        exact LinearIsometryEquiv.map_zero _
      rw [hzero, norm_zero, zero_mul]

theorem isUniformTempGrowthSmooth_euclidMonomial {m n : ℕ} (γ : Fin n → ℕ) :
    IsUniformTempGrowthSmooth (fun p : Torus m × Euclid n ↦ (euclidMonomial γ p.2 : ℂ)) := by
  have heq : (fun p : Torus m × Euclid n ↦ (euclidMonomial γ p.2 : ℂ)) =
      ∏ j : Fin n, (fun p : Torus m × Euclid n ↦ (p.2 j : ℂ)) ^ γ j := by
    ext ⟨t, x⟩
    simp [euclidMonomial_def, Finset.prod_apply]
  rw [heq]
  have hprod : ∀ s : Finset (Fin n),
      IsUniformTempGrowthSmooth (∏ j ∈ s, (fun p : Torus m × Euclid n ↦ (p.2 j : ℂ)) ^ γ j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      change IsUniformTempGrowthSmooth (fun _ : Torus m × Euclid n ↦ (1 : ℂ))
      exact isUniformTempGrowthSmooth_const 1
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      have hpow : ∀ k : ℕ,
          IsUniformTempGrowthSmooth ((fun p : Torus m × Euclid n ↦ (p.2 j : ℂ)) ^ k) := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero]
          change IsUniformTempGrowthSmooth (fun _ : Torus m × Euclid n ↦ (1 : ℂ))
          exact isUniformTempGrowthSmooth_const 1
        | succ k ihk =>
          rw [pow_succ]
          exact ihk.mul (isUniformTempGrowthSmooth_euclidCoord j)
      exact (hpow (γ j)).mul ih
  exact hprod Finset.univ

theorem isUniformTempGrowthSmooth_negI_euclidMonomial {m n : ℕ} (γ : Fin n → ℕ) :
    IsUniformTempGrowthSmooth
      (fun p : Torus m × Euclid n ↦ ((-Complex.I) ^ multiIndexLen γ) *
        (euclidMonomial γ p.2 : ℂ)) :=
  (isUniformTempGrowthSmooth_euclidMonomial γ).smul ((-Complex.I) ^ multiIndexLen γ)

theorem isUniformTempGrowthSmooth_torusChar {m n : ℕ} (k : Fin m → ℤ) :
    IsUniformTempGrowthSmooth (fun p : Torus m × Euclid n ↦ torusChar k p.1) := by
  refine isUniformTempGrowthSmooth_of_smoothTorus (torusChar k) ?_
  have hlift : (fun τ : Fin m → ℝ ↦ torusChar k (torusMk τ)) =
      fun τ : Fin m → ℝ ↦ Complex.exp (Complex.I * ∑ i : Fin m, (k i : ℂ) * (τ i : ℂ)) := by
    ext τ; exact torusChar_torusMk k τ
  change ContDiff ℝ ∞ (fun τ : Fin m → ℝ ↦ torusChar k (torusMk τ))
  rw [hlift]
  refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
  refine ContDiff.sum fun i _ ↦ ?_
  let coord : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp coord.contDiff)

/-! #### Section 2.2: Phase multiplier $e^{i \xi A(t)}$ and torus multiplier $e^{Q(t)}$ -/

/-- Phase multiplier $M_{\mathrm{phase}}(A)(t, \xi) := e^{i \xi A(t)}$ on
$\mathbb{T}^1 \times \mathbb{R}^1$ from Section 3.2 of the paper. -/
@[expose] def phaseMultiplier (A : Torus 1 → ℝ) : Torus 1 × Euclid 1 → ℂ :=
  fun p ↦ Complex.exp (Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ))

theorem phaseMultiplier_def (A : Torus 1 → ℝ) (t : Torus 1) (x : Euclid 1) :
    phaseMultiplier A (t, x) = Complex.exp (Complex.I * (x 0 : ℂ) * (A t : ℂ)) := rfl

@[simp, grind =]
theorem phaseMultiplier_apply (A : Torus 1 → ℝ) (t : Torus 1) (x : Euclid 1) :
    phaseMultiplier A (t, x) = Complex.exp (Complex.I * (x 0 : ℂ) * (A t : ℂ)) := rfl

theorem phaseMultiplier_mul (A : Torus 1 → ℝ) :
    phaseMultiplier A * phaseMultiplier (-A) = 1 := by
  ext ⟨t, x⟩
  simp only [Pi.mul_apply, Pi.one_apply, phaseMultiplier_apply, Pi.neg_apply, Complex.ofReal_neg,
    mul_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem phaseMultiplier_neg_mul (A : Torus 1 → ℝ) :
    phaseMultiplier (-A) * phaseMultiplier A = 1 := by
  rw [mul_comm, phaseMultiplier_mul]

private lemma isSmoothTorus_of_real {m : ℕ} {A : Torus m → ℝ}
    (hA : ContDiff ℝ ∞ (A ∘ torusMk)) :
    IsSmoothTorus (fun t : Torus m ↦ (A t : ℂ)) := by
  change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ (A ∘ torusMk))
  exact Complex.ofRealCLM.contDiff.comp hA

theorem isUniformTempGrowthSmooth_phaseMultiplier {A : Torus 1 → ℝ}
    (hA : ContDiff ℝ ∞ (A ∘ torusMk)) :
    IsUniformTempGrowthSmooth (phaseMultiplier A) := by
  have hsmoothA : IsSmoothTorusEuclid (m := 1) (n := 1)
      (fun p : Torus 1 × Euclid 1 ↦ (A p.1 : ℂ)) :=
    (isSmoothTorus_of_real hA).comp contDiff_fst
  have hsmoothArg : IsSmoothTorusEuclid (m := 1) (n := 1)
      (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)) := by
    let coord : (Fin 1 → ℝ) × Euclid 1 → ℂ :=
      Complex.ofRealCLM.comp
        ((EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _))
    have hc : ContDiff ℝ ∞ coord := ContinuousLinearMap.contDiff _
    exact (contDiff_const.mul hc).mul hsmoothA
  have hsmooth : IsSmoothTorusEuclid (phaseMultiplier A) := Complex.contDiff_exp.comp hsmoothArg
  have hA_unif : IsUniformTempGrowthSmooth (m := 1) (n := 1)
      (fun p : Torus 1 × Euclid 1 ↦ (A p.1 : ℂ)) :=
    isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (A t : ℂ)) (isSmoothTorus_of_real hA)
  have harg_unif : IsUniformTempGrowthSmooth (m := 1) (n := 1)
      (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)) :=
    ((isUniformTempGrowthSmooth_euclidCoord (m := 1) (n := 1) 0).smul Complex.I).mul hA_unif
  have hiter_of_pd : ∀ (g : Torus 1 × Euclid 1 → ℂ) (hg : IsSmoothTorusEuclid g)
      (k : ℕ) (C : ℝ) (N : ℕ) (hC0 : 0 ≤ C)
      (hbd : ∀ (τ : Fin 1 → ℝ) (x : Euclid 1) (α : Fin 1 → ℕ) (β : Fin 1 → ℕ),
        multiIndexLen α + multiIndexLen β ≤ k →
        ‖partialDerivTorusEuclid α β g (torusMk τ, x)‖ ≤ C * (1 + ‖x‖ ^ 2) ^ N),
      ∀ (τ : Fin 1 → ℝ) (x : Euclid 1),
        ‖iteratedFDeriv ℝ k (liftTorusEuclid g) (τ, x)‖ ≤
          (((Finset.univ : Finset (Fin k → Fin 1 ⊕ Fin 1)).card : ℝ) * C) *
            (1 + ‖x‖ ^ 2) ^ N := by
    intro g hg k C N hC0 hbd τ x
    let dirOf : Fin 1 ⊕ Fin 1 → (Fin 1 → ℝ) × Euclid 1 :=
      Sum.elim torusCoverBasis euclidCoverBasis
    let coordOf : Fin 1 ⊕ Fin 1 → (Fin 1 → ℝ) × Euclid 1 → ℝ :=
      Sum.elim (fun i v ↦ v.1 i) (fun j v ↦ v.2 j)
    let M := iteratedFDeriv ℝ k (liftTorusEuclid g) (τ, x)
    refine M.opNorm_le_bound (mul_nonneg (by positivity) (by positivity)) fun v ↦ ?_
    have hv : v = fun u : Fin k ↦ ∑ s : Fin 1 ⊕ Fin 1, coordOf s (v u) • dirOf s :=
      funext fun u ↦ cover_sum_elim_decomp (v u)
    conv_lhs => rw [hv, M.map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r : Fin k → Fin 1 ⊕ Fin 1, ‖M (fun u ↦ coordOf (r u) (v u) • dirOf (r u))‖
        = ∑ r : Fin k → Fin 1 ⊕ Fin 1,
            ‖M (fun u ↦ dirOf (r u))‖ * ∏ u : Fin k, |coordOf (r u) (v u)| := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
      _ ≤ ∑ _r : Fin k → Fin 1 ⊕ Fin 1, (C * (1 + ‖x‖ ^ 2) ^ N) * ∏ u : Fin k, ‖v u‖ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          let αr : Fin 1 → ℕ := fun i ↦ (Finset.univ.filter fun u ↦ r u = Sum.inl i).card
          let βr : Fin 1 → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = Sum.inr j).card
          have hperm : (List.ofFn fun u ↦ dirOf (r u)).Perm (coverDirList αr βr) :=
            coverDirList_perm_ofFn r
          have hlen_r : multiIndexLen αr + multiIndexLen βr = k := by
            have hl := hperm.length_eq
            rw [List.length_ofFn, coverDirList_length] at hl
            exact hl.symm
          have hm_val : M (fun u ↦ dirOf (r u)) =
              partialDerivTorusEuclid αr βr g (torusMk τ, x) := by
            have h1 := (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
              (ContDiff.of_le hg (by simp)) (fun u ↦ dirOf (r u)) (τ, x)).symm
            have h2 := congr_fun (hperm.iteratedFDerivAlong_eq
              (ContDiff.of_le hg le_rfl) (by simp)) (τ, x)
            have h3 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hg αr βr) (τ, x)
            rw [liftTorusEuclid_apply] at h3
            exact h1.trans (h2.trans h3.symm)
          have hval : ‖M (fun u ↦ dirOf (r u))‖ ≤ C * (1 + ‖x‖ ^ 2) ^ N := by
            rw [hm_val]; exact hbd τ x αr βr (by omega)
          have hcoord : ∏ u : Fin k, |coordOf (r u) (v u)| ≤ ∏ u : Fin k, ‖v u‖ :=
            coordOf_abs_prod_le r v
          exact mul_le_mul hval hcoord (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg hC0 (by positivity))
      _ = (((Finset.univ : Finset (Fin k → Fin 1 ⊕ Fin 1)).card : ℝ) * C) *
            (1 + ‖x‖ ^ 2) ^ N * ∏ u : Fin k, ‖v u‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hT_step : ∀ (t : Torus 1) (x : Euclid 1),
      partialDerivTorusEuclid (Pi.single 0 1) 0 (phaseMultiplier A) (t, x) =
        (pderivT 0 (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ))) (t, x) *
          phaseMultiplier A (t, x) := by
    intro t x
    rw [← pderivT_eq_partialDerivTorusEuclid hsmooth 0]
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    have hd_arg := hasDerivAt_pderivT_cover hsmoothArg 0 τ x
    have hd_M := hasDerivAt_pderivT_cover hsmooth 0 τ x
    have hcexp := hd_arg.cexp
    have hfun : (fun s : ℝ ↦ Complex.exp (liftTorusEuclid
          (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ))
          ((τ, x) + s • torusCoverBasis 0))) =
        fun s : ℝ ↦ liftTorusEuclid (phaseMultiplier A) ((τ, x) + s • torusCoverBasis 0) := rfl
    rw [hfun] at hcexp
    simpa [liftTorusEuclid_apply, phaseMultiplier_apply, mul_comm] using hd_M.unique hcexp
  have hX_step : ∀ (t : Torus 1) (x : Euclid 1),
      partialDerivTorusEuclid 0 (Pi.single 0 1) (phaseMultiplier A) (t, x) =
        (pderivX 0 (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ))) (t, x) *
          phaseMultiplier A (t, x) := by
    intro t x
    rw [← pderivX_eq_partialDerivTorusEuclid hsmooth 0]
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    have hd_arg := hasDerivAt_pderivX_cover hsmoothArg 0 τ x
    have hd_M := hasDerivAt_pderivX_cover hsmooth 0 τ x
    have hcexp := hd_arg.cexp
    have hfun : (fun s : ℝ ↦ Complex.exp (liftTorusEuclid
          (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ))
          ((τ, x) + s • euclidCoverBasis 0))) =
        fun s : ℝ ↦ liftTorusEuclid (phaseMultiplier A) ((τ, x) + s • euclidCoverBasis 0) := rfl
    rw [hfun] at hcexp
    simpa [liftTorusEuclid_apply, phaseMultiplier_apply, mul_comm] using hd_M.unique hcexp
  have hT_fun : partialDerivTorusEuclid (Pi.single 0 1) 0 (phaseMultiplier A) =
      pderivT 0 (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)) *
        phaseMultiplier A := by
    ext p; exact hT_step p.1 p.2
  have hX_fun : partialDerivTorusEuclid 0 (Pi.single 0 1) (phaseMultiplier A) =
      pderivX 0 (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)) *
        phaseMultiplier A := by
    ext p; exact hX_step p.1 p.2
  have hleib_mul : ∀ (P : Torus 1 × Euclid 1 → ℂ) (hP : IsUniformTempGrowthSmooth P)
      (d : ℕ) (Cd : ℝ) (Nd : ℕ) (hCd0 : 0 ≤ Cd)
      (hCd : ∀ (τ : Fin 1 → ℝ) (x : Euclid 1) (α : Fin 1 → ℕ) (β : Fin 1 → ℕ),
        multiIndexLen α + multiIndexLen β ≤ d →
        ‖partialDerivTorusEuclid α β (phaseMultiplier A) (torusMk τ, x)‖ ≤
          Cd * (1 + ‖x‖ ^ 2) ^ Nd),
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
        ∀ (τ : Fin 1 → ℝ) (x : Euclid 1) (α : Fin 1 → ℕ) (β : Fin 1 → ℕ),
          multiIndexLen α + multiIndexLen β ≤ d →
          ‖partialDerivTorusEuclid α β (P * phaseMultiplier A) (torusMk τ, x)‖ ≤
            C * (1 + ‖x‖ ^ 2) ^ N := by
    intro P hP d Cd Nd hCd0 hCd
    have hP_bd := fun k ↦ norm_iteratedFDeriv_le_of_uniformTempGrowth hP k
    let C₁ : ℕ → ℝ := fun k ↦ (hP_bd k).choose
    let N₁ : ℕ → ℕ := fun k ↦ (hP_bd k).choose_spec.choose
    let Nmax : ℕ := Nd + (Finset.range (d + 1)).sup N₁
    let g_sum : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * C₁ k *
      (((Finset.univ : Finset (Fin (m - k) → Fin 1 ⊕ Fin 1)).card : ℝ) * Cd)
    refine ⟨∑ m ∈ Finset.range (d + 1), g_sum m, Nmax,
      Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦ by
        have h10 := (hP_bd k).choose_spec.choose_spec.1
        positivity, fun τ x α' β' hl ↦ ?_⟩
    set l := multiIndexLen α' + multiIndexLen β'
    have hle_sum : ‖partialDerivTorusEuclid α' β' (P * phaseMultiplier A) (torusMk τ, x)‖ ≤
        g_sum l * (1 + ‖x‖ ^ 2) ^ Nmax := by
      refine (norm_partialDerivTorusEuclid_le_iteratedFDeriv
        (hP.smooth.mul hsmooth) α' β' τ x).trans ?_
      refine (cover_iteratedFDeriv_mul_le hP.smooth hsmooth τ x (d := l)).trans ?_
      dsimp only [g_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 := (hP_bd k).choose_spec.choose_spec.2 τ x
      have h10 := (hP_bd k).choose_spec.choose_spec.1
      have hkl : l - k ≤ d := by omega
      have hk2 := hiter_of_pd (phaseMultiplier A) hsmooth (l - k) Cd Nd hCd0
        (fun τ' x' αr βr hr ↦ hCd τ' x' αr βr (hr.trans hkl)) τ x
      have hk_le_d : k ∈ Finset.range (d + 1) := by
        rw [Finset.mem_range] at hk ⊢; omega
      have hpow_le : (1 + ‖x‖ ^ 2) ^ N₁ k * (1 + ‖x‖ ^ 2) ^ Nd ≤ (1 + ‖x‖ ^ 2) ^ Nmax := by
        rw [← pow_add]
        refine pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖]) ?_
        have hsup := Finset.le_sup (f := N₁) hk_le_d
        omega
      calc (l.choose k : ℝ) * ‖iteratedFDeriv ℝ k (liftTorusEuclid P) (τ, x)‖ *
              ‖iteratedFDeriv ℝ (l - k) (liftTorusEuclid (phaseMultiplier A)) (τ, x)‖
          ≤ (l.choose k : ℝ) * (C₁ k * (1 + ‖x‖ ^ 2) ^ N₁ k) *
              ((((Finset.univ : Finset (Fin (l - k) → Fin 1 ⊕ Fin 1)).card : ℝ) * Cd) *
                (1 + ‖x‖ ^ 2) ^ Nd) := by gcongr
        _ = ((l.choose k : ℝ) * C₁ k *
              (((Finset.univ : Finset (Fin (l - k) → Fin 1 ⊕ Fin 1)).card : ℝ) * Cd)) *
              ((1 + ‖x‖ ^ 2) ^ N₁ k * (1 + ‖x‖ ^ 2) ^ Nd) := by ring
        _ ≤ ((l.choose k : ℝ) * C₁ k *
              (((Finset.univ : Finset (Fin (l - k) → Fin 1 ⊕ Fin 1)).card : ℝ) * Cd)) *
              (1 + ‖x‖ ^ 2) ^ Nmax := by gcongr
    have hl_mem : l ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hcoeff_le : g_sum l ≤ ∑ m ∈ Finset.range (d + 1), g_sum m :=
      Finset.single_le_sum (f := g_sum) (fun m _ ↦ Finset.sum_nonneg fun k _ ↦ by
        have h10 := (hP_bd k).choose_spec.choose_spec.1; positivity) hl_mem
    exact hle_sum.trans (mul_le_mul_of_nonneg_right hcoeff_le (by positivity))
  have h_bound_strong : ∀ d : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (τ : Fin 1 → ℝ) (x : Euclid 1) (α : Fin 1 → ℕ) (β : Fin 1 → ℕ),
        multiIndexLen α + multiIndexLen β ≤ d →
        ‖partialDerivTorusEuclid α β (phaseMultiplier A) (torusMk τ, x)‖ ≤
          C * (1 + ‖x‖ ^ 2) ^ N := by
    intro d
    induction d with
    | zero =>
      refine ⟨1, 0, zero_le_one, fun τ x α β hle ↦ ?_⟩
      rw [multiIndexLen_def, multiIndexLen_def] at hle
      have hα : α = 0 := by
        ext i
        have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        change α i = 0; omega
      have hβ : β = 0 := by
        ext j
        have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        change β j = 0; omega
      subst hα; subst hβ
      rw [partialDerivTorusEuclid_zero_zero, pow_zero, mul_one, phaseMultiplier_apply]
      have hre : (Complex.I * (x 0 : ℂ) * (A (torusMk τ) : ℂ)).re = 0 := by simp [mul_assoc]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    | succ d ih =>
      obtain ⟨Cd, Nd, hCd0, hCd⟩ := ih
      obtain ⟨CT, NT, hCT0, hCT⟩ := hleib_mul
        (pderivT 0 (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)))
        (harg_unif.pderivT 0) d Cd Nd hCd0 hCd
      obtain ⟨CX, NX, hCX0, hCX⟩ := hleib_mul
        (pderivX 0 (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)))
        (harg_unif.pderivX 0) d Cd Nd hCd0 hCd
      refine ⟨max Cd (max CT CX), max Nd (max NT NX),
        le_trans hCd0 (le_max_left _ _), fun τ x α β hlen ↦ ?_⟩
      by_cases hlen_le : multiIndexLen α + multiIndexLen β ≤ d
      · calc ‖partialDerivTorusEuclid α β (phaseMultiplier A) (torusMk τ, x)‖
            ≤ Cd * (1 + ‖x‖ ^ 2) ^ Nd := hCd τ x α β hlen_le
          _ ≤ max Cd (max CT CX) * (1 + ‖x‖ ^ 2) ^ max Nd (max NT NX) := by
              refine mul_le_mul (le_max_left _ _)
                (pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖]) (le_max_left _ _))
                (by positivity) (le_trans hCd0 (le_max_left _ _))
      · have hlen_eq : multiIndexLen α + multiIndexLen β = d + 1 := by omega
        by_cases hα0 : 0 < α 0
        · let α' : Fin 1 → ℕ := Function.update α 0 (α 0 - 1)
          have hα_eq : α = α' + Pi.single 0 1 := by
            ext k; fin_cases k; simp [α', Function.update_self]; omega
          have hlen' : multiIndexLen α' + multiIndexLen β ≤ d := by
            have : multiIndexLen α = multiIndexLen α' + 1 := by
              rw [hα_eq, multiIndexLen_add, multiIndexLen_single]
            omega
          have hstep : partialDerivTorusEuclid α β (phaseMultiplier A) =
              partialDerivTorusEuclid α' β
                (pderivT 0 (fun p : Torus 1 × Euclid 1 ↦
                  Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)) * phaseMultiplier A) := by
            have hc := partialDerivTorusEuclid_comp hsmooth α' (Pi.single 0 1) β 0
            rw [add_zero] at hc
            rw [hα_eq, ← hc, hT_fun]
          rw [hstep]
          calc ‖partialDerivTorusEuclid α' β _ (torusMk τ, x)‖
              ≤ CT * (1 + ‖x‖ ^ 2) ^ NT := hCT τ x α' β hlen'
            _ ≤ max Cd (max CT CX) * (1 + ‖x‖ ^ 2) ^ max Nd (max NT NX) := by
                refine mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
                  (pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖])
                    (le_trans (le_max_left _ _) (le_max_right _ _)))
                  (by positivity) (le_trans hCd0 (le_max_left _ _))
        · have hαz : α = 0 := by ext k; fin_cases k; change α 0 = 0; omega
          have hβ0 : 0 < β 0 := by
            rw [hαz, multiIndexLen_zero, zero_add] at hlen_eq
            have h1 : multiIndexLen β = β 0 := by simp [multiIndexLen_def]
            omega
          let β' : Fin 1 → ℕ := Function.update β 0 (β 0 - 1)
          have hβ_eq : β = β' + Pi.single 0 1 := by
            ext k; fin_cases k; simp [β', Function.update_self]; omega
          have hlen' : multiIndexLen α + multiIndexLen β' ≤ d := by
            have : multiIndexLen β = multiIndexLen β' + 1 := by
              rw [hβ_eq, multiIndexLen_add, multiIndexLen_single]
            omega
          have hstep : partialDerivTorusEuclid α β (phaseMultiplier A) =
              partialDerivTorusEuclid α β'
                (pderivX 0 (fun p : Torus 1 × Euclid 1 ↦
                  Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)) * phaseMultiplier A) := by
            have hc := partialDerivTorusEuclid_comp hsmooth α 0 β' (Pi.single 0 1)
            rw [add_zero] at hc
            rw [hβ_eq, ← hc, hX_fun]
          rw [hstep]
          calc ‖partialDerivTorusEuclid α β' _ (torusMk τ, x)‖
              ≤ CX * (1 + ‖x‖ ^ 2) ^ NX := hCX τ x α β' hlen'
            _ ≤ max Cd (max CT CX) * (1 + ‖x‖ ^ 2) ^ max Nd (max NT NX) := by
                refine mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
                  (pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖])
                    (le_trans (le_max_right _ _) (le_max_right _ _)))
                  (by positivity) (le_trans hCd0 (le_max_left _ _))
  exact ⟨hsmooth, fun α β ↦ by
    obtain ⟨C, N, hC0, hC⟩ := h_bound_strong (multiIndexLen α + multiIndexLen β)
    refine ⟨C, N, hC0, fun t x ↦ ?_⟩
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    exact hC τ x α β le_rfl⟩

/-- Continuous linear automorphism $f \mapsto e^{i \xi A(t)} f$ on
$\mathcal{S}(\mathbb{T}^1 \times \mathbb{R}^1)$ for smooth $A : \mathbb{T}^1 \to \mathbb{R}$. -/
@[expose] def phaseMultiplierCLE (A : Torus 1 → ℝ) (hA : ContDiff ℝ ∞ (A ∘ torusMk)) :
    TorusEuclidSchwartz 1 1 ≃L[ℂ] TorusEuclidSchwartz 1 1 :=
  ContinuousLinearEquiv.equivOfInverse
    (mulTempGrowthCLM (phaseMultiplier A) (isUniformTempGrowthSmooth_phaseMultiplier hA))
    (mulTempGrowthCLM (phaseMultiplier (-A)) (isUniformTempGrowthSmooth_phaseMultiplier hA.neg))
    (fun f ↦ by
      ext p
      have hmul := congr_fun (phaseMultiplier_neg_mul A) p
      simp only [Pi.mul_apply, Pi.one_apply] at hmul
      simp only [mulTempGrowthCLM_apply]
      rw [← mul_assoc, hmul, one_mul])
    (fun f ↦ by
      ext p
      have hmul := congr_fun (phaseMultiplier_mul A) p
      simp only [Pi.mul_apply, Pi.one_apply] at hmul
      simp only [mulTempGrowthCLM_apply]
      rw [← mul_assoc, hmul, one_mul])

@[simp, grind =]
theorem phaseMultiplierCLE_apply (A : Torus 1 → ℝ) (hA : ContDiff ℝ ∞ (A ∘ torusMk))
    (f : TorusEuclidSchwartz 1 1) (p : Torus 1 × Euclid 1) :
    phaseMultiplierCLE A hA f p = Complex.exp (Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ)) * f p := rfl

@[simp, grind =]
theorem phaseMultiplierCLE_symm_apply (A : Torus 1 → ℝ) (hA : ContDiff ℝ ∞ (A ∘ torusMk))
    (f : TorusEuclidSchwartz 1 1) (p : Torus 1 × Euclid 1) :
    (phaseMultiplierCLE A hA).symm f p =
      Complex.exp (-(Complex.I * (p.2 0 : ℂ) * (A p.1 : ℂ))) * f p := by
  change phaseMultiplier (-A) p * f p = _
  dsimp only [phaseMultiplier]
  simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg]

theorem pderivT_phaseMultiplier (A : Torus 1 → ℝ) (hA : ContDiff ℝ ∞ (A ∘ torusMk))
    (p : Torus 1 × Euclid 1) :
    pderivT 0 (phaseMultiplier A) p =
      Complex.I * (p.2 0 : ℂ) *
        (pderivT 0 (fun q : Torus 1 × Euclid 1 ↦ (A q.1 : ℂ)) p) *
        phaseMultiplier A p := by
  rcases p with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hsmoothA : IsSmoothTorusEuclid (m := 1) (n := 1)
      (fun q : Torus 1 × Euclid 1 ↦ (A q.1 : ℂ)) :=
    (isSmoothTorus_of_real hA).comp contDiff_fst
  have hsmoothM : IsSmoothTorusEuclid (phaseMultiplier A) :=
    (isUniformTempGrowthSmooth_phaseMultiplier hA).smooth
  have hdA := hasDerivAt_pderivT_cover hsmoothA 0 τ x
  have hdExp : HasDerivAt
      (fun s : ℝ ↦ liftTorusEuclid (phaseMultiplier A) ((τ, x) + s • torusCoverBasis 0))
      (Complex.I * (x 0 : ℂ) *
        (pderivT 0 (fun q : Torus 1 × Euclid 1 ↦ (A q.1 : ℂ)) (torusMk τ, x)) *
        phaseMultiplier A (torusMk τ, x)) 0 := by
    have hfun : (fun s : ℝ ↦ liftTorusEuclid (phaseMultiplier A)
          ((τ, x) + s • torusCoverBasis 0)) =
        fun s : ℝ ↦ Complex.exp ((Complex.I * (x 0 : ℂ)) *
          liftTorusEuclid (fun q : Torus 1 × Euclid 1 ↦ (A q.1 : ℂ))
            ((τ, x) + s • torusCoverBasis 0)) := by
      ext s
      simp [liftTorusEuclid_apply, torusCoverBasis_def, mul_assoc]
    rw [hfun]
    have hm := (hdA.const_mul (Complex.I * (x 0 : ℂ))).cexp
    simpa [liftTorusEuclid_apply, phaseMultiplier_apply, mul_assoc, mul_left_comm, mul_comm]
      using hm
  exact (hasDerivAt_pderivT_cover hsmoothM 0 τ x).unique hdExp

theorem pderivT_phaseMultiplierCLE (A : Torus 1 → ℝ) (hA : ContDiff ℝ ∞ (A ∘ torusMk))
    (f : TorusEuclidSchwartz 1 1) (t : Torus 1) (x : Euclid 1) :
    pderivT 0 (phaseMultiplierCLE A hA f) (t, x) =
      phaseMultiplier A (t, x) *
        (pderivT 0 f (t, x) +
          Complex.I * (x 0 : ℂ) *
            (pderivT 0 (fun q : Torus 1 × Euclid 1 ↦ (A q.1 : ℂ)) (t, x)) * f (t, x)) := by
  change pderivT 0 (mulTempGrowthCLM (phaseMultiplier A)
    (isUniformTempGrowthSmooth_phaseMultiplier hA) f) (t, x) = _
  have h1 := congr_arg (fun φ : TorusEuclidSchwartz 1 1 ↦ φ (t, x))
    (pderivT_mulTempGrowthCLM (isUniformTempGrowthSmooth_phaseMultiplier hA) 0 f)
  simp only [pderivTCLM_apply, mulTempGrowthCLM_apply, add_apply] at h1
  rw [h1, pderivT_phaseMultiplier A hA (t, x)]
  ring

/-- Exponential torus multiplier $e^{Q(t)}$ on $\mathbb{T}^1 \times \mathbb{R}^n$ from
Section 3.2 of the paper. -/
@[expose] def expTorusMultiplier {n : ℕ} (Q : Torus 1 → ℂ) : Torus 1 × Euclid n → ℂ :=
  fun p ↦ Complex.exp (Q p.1)

theorem expTorusMultiplier_def {n : ℕ} (Q : Torus 1 → ℂ) (t : Torus 1) (x : Euclid n) :
    expTorusMultiplier Q (t, x) = Complex.exp (Q t) := rfl

@[simp, grind =]
theorem expTorusMultiplier_apply {n : ℕ} (Q : Torus 1 → ℂ) (t : Torus 1) (x : Euclid n) :
    expTorusMultiplier Q (t, x) = Complex.exp (Q t) := rfl

theorem isUniformTempGrowthSmooth_expTorusMultiplier {n : ℕ} {Q : Torus 1 → ℂ}
    (hQ : IsSmoothTorus Q) :
    IsUniformTempGrowthSmooth (expTorusMultiplier (n := n) Q) := by
  refine isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ Complex.exp (Q t)) ?_
  exact Complex.contDiff_exp.comp hQ

/-- Continuous linear automorphism $f \mapsto e^{Q(t)} f$ on
$\mathcal{S}(\mathbb{T}^1 \times \mathbb{R}^n)$ for smooth $Q : \mathbb{T}^1 \to \mathbb{C}$. -/
@[expose] def expTorusMultiplierCLE {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q) :
    TorusEuclidSchwartz 1 n ≃L[ℂ] TorusEuclidSchwartz 1 n :=
  ContinuousLinearEquiv.equivOfInverse
    (mulTempGrowthCLM (expTorusMultiplier Q) (isUniformTempGrowthSmooth_expTorusMultiplier hQ))
    (mulTempGrowthCLM (expTorusMultiplier (-Q))
      (isUniformTempGrowthSmooth_expTorusMultiplier hQ.neg))
    (fun f ↦ by
      ext ⟨t, x⟩
      simp only [mulTempGrowthCLM_apply, expTorusMultiplier_apply, Pi.neg_apply,
        ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul])
    (fun f ↦ by
      ext ⟨t, x⟩
      simp only [mulTempGrowthCLM_apply, expTorusMultiplier_apply, Pi.neg_apply,
        ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul])

@[simp, grind =]
theorem expTorusMultiplierCLE_apply {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (f : TorusEuclidSchwartz 1 n) (t : Torus 1) (x : Euclid n) :
    expTorusMultiplierCLE Q hQ f (t, x) = Complex.exp (Q t) * f (t, x) := rfl

@[simp, grind =]
theorem expTorusMultiplierCLE_symm_apply {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (f : TorusEuclidSchwartz 1 n) (t : Torus 1) (x : Euclid n) :
    (expTorusMultiplierCLE Q hQ).symm f (t, x) = Complex.exp (-Q t) * f (t, x) := rfl

theorem pderivT_expTorusMultiplier {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (p : Torus 1 × Euclid n) :
    pderivT 0 (expTorusMultiplier (n := n) Q) p =
      pderivT 0 (fun q : Torus 1 × Euclid n ↦ Q q.1) p * expTorusMultiplier Q p := by
  rcases p with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hsmoothQ : IsSmoothTorusEuclid (m := 1) (n := n)
      (fun q : Torus 1 × Euclid n ↦ Q q.1) := hQ.comp contDiff_fst
  have hsmoothM : IsSmoothTorusEuclid (expTorusMultiplier (n := n) Q) :=
    (isUniformTempGrowthSmooth_expTorusMultiplier hQ).smooth
  have hdQ := hasDerivAt_pderivT_cover hsmoothQ 0 τ x
  have hdExp : HasDerivAt
      (fun s : ℝ ↦ liftTorusEuclid (expTorusMultiplier (n := n) Q)
        ((τ, x) + s • torusCoverBasis 0))
      (pderivT 0 (fun q : Torus 1 × Euclid n ↦ Q q.1) (torusMk τ, x) *
        expTorusMultiplier Q (torusMk τ, x)) 0 := by
    have hfun : (fun s : ℝ ↦ liftTorusEuclid (expTorusMultiplier (n := n) Q)
          ((τ, x) + s • torusCoverBasis 0)) =
        fun s : ℝ ↦ Complex.exp (liftTorusEuclid (fun q : Torus 1 × Euclid n ↦ Q q.1)
          ((τ, x) + s • torusCoverBasis 0)) := by
      ext s
      simp [liftTorusEuclid_apply, expTorusMultiplier_apply, torusCoverBasis_def]
    rw [hfun]
    simpa [liftTorusEuclid_apply, expTorusMultiplier_apply, mul_comm] using hdQ.cexp
  exact (hasDerivAt_pderivT_cover hsmoothM 0 τ x).unique hdExp

theorem pderivT_expTorusMultiplierCLE {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (f : TorusEuclidSchwartz 1 n) (t : Torus 1) (x : Euclid n) :
    pderivT 0 (expTorusMultiplierCLE Q hQ f) (t, x) =
      expTorusMultiplier Q (t, x) *
        (pderivT 0 f (t, x) +
          pderivT 0 (fun q : Torus 1 × Euclid n ↦ Q q.1) (t, x) * f (t, x)) := by
  change pderivT 0 (mulTempGrowthCLM (expTorusMultiplier Q)
    (isUniformTempGrowthSmooth_expTorusMultiplier hQ) f) (t, x) = _
  have h1 := congr_arg (fun φ : TorusEuclidSchwartz 1 n ↦ φ (t, x))
    (pderivT_mulTempGrowthCLM (isUniformTempGrowthSmooth_expTorusMultiplier hQ) 0 f)
  simp only [pderivTCLM_apply, mulTempGrowthCLM_apply, add_apply] at h1
  rw [h1, pderivT_expTorusMultiplier Q hQ (t, x)]
  ring

/-! ### Section 3: Smooth Zero-Mean Torus Primitives on $\mathbb{T}^1$ -/

/-- Smoothness of a real-valued function $a : \mathbb{T}^1 \to \mathbb{R}$: its lift
$a \circ \mathrm{torusMk} : \mathbb{R}^1 \to \mathbb{R}$ is $C^\infty$. -/
@[expose] def IsSmoothTorusReal (a : Torus 1 → ℝ) : Prop :=
  ContDiff ℝ ∞ (a ∘ torusMk)

theorem isSmoothTorusReal_def (a : Torus 1 → ℝ) :
    IsSmoothTorusReal a ↔ ContDiff ℝ ∞ (a ∘ torusMk) := Iff.rfl

@[simp, grind =]
theorem isSmoothTorusReal_iff {a : Torus 1 → ℝ} :
    IsSmoothTorusReal a ↔ ContDiff ℝ ∞ (a ∘ torusMk) := Iff.rfl

theorem IsSmoothTorusReal.continuous {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a) :
    Continuous a :=
  (isOpenQuotientMap_torusMk (m := 1)).isQuotientMap.continuous_iff.mpr (ContDiff.continuous ha)

theorem IsSmoothTorusReal.toComplex {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a) :
    IsSmoothTorus (fun t : Torus 1 ↦ (a t : ℂ)) :=
  isSmoothTorus_of_real ha

/-- Torus average of a real-valued function $a : \mathbb{T}^1 \to \mathbb{R}$:
$$a_0 := \frac{1}{2\pi} \int_0^{2\pi} a(t) \, dt.$$ -/
@[expose] def torusMeanReal (a : Torus 1 → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t : Torus 1, a t

theorem torusMeanReal_def (a : Torus 1 → ℝ) :
    torusMeanReal a = (2 * Real.pi)⁻¹ * ∫ t : Torus 1, a t := rfl

theorem torusMeanReal_eq_intervalIntegral (a : Torus 1 → ℝ) :
    torusMeanReal a = (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi),
      a (torusMk (fun _ ↦ s)) := by
  rw [torusMeanReal]
  congr 1
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (2 * Real.pi)))
      volume volume :=
    volume_preserving_funUnique (Fin 1) (AddCircle (2 * Real.pi))
  have h1 : ∫ t : Torus 1, a t = ∫ θ : AddCircle (2 * Real.pi), a (fun _ : Fin 1 ↦ θ) :=
    (hmp.symm.integral_comp' (g := a)).symm
  rw [h1]
  have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun θ : AddCircle (2 * Real.pi) ↦ a (fun _ : Fin 1 ↦ θ))
  rw [← hpre, zero_add]
  rfl

/-- Smooth periodic zero-mean primitive $A : \mathbb{T}^1 \to \mathbb{R}$ of $a - a_0$:
$$A(t) := \int_0^t (a(s) - a_0) \, ds, \qquad \partial_t A = a - a_0.$$
Because $\int_0^{2\pi} (a(s) - a_0)\,ds = 0$, the integral over $[0, \tau]$ descends well-definedly
to $\mathbb{T}^1$ as a smooth periodic function. -/
@[expose] def torusPrimitiveReal (a : Torus 1 → ℝ) : Torus 1 → ℝ := fun t ↦
  let τ := (AddCircle.equivIoc (2 * Real.pi) 0 (t 0)).1
  ∫ s in (0 : ℝ)..τ, (a (torusMk (fun _ ↦ s)) - torusMeanReal a)

private lemma torusPrimitiveReal_lift (a : Torus 1 → ℝ) (ha : IsSmoothTorusReal a) (s : ℝ) :
    torusPrimitiveReal a (torusMk (fun _ ↦ s)) =
      ∫ u in (0 : ℝ)..s, (a (torusMk (fun _ ↦ u)) - torusMeanReal a) := by
  let g : ℝ → ℝ := fun u ↦ a (torusMk (fun _ ↦ u)) - torusMeanReal a
  have ha_lift_cont : Continuous (fun u : ℝ ↦ a (torusMk (fun _ ↦ u))) :=
    ha.continuous.comp (continuous_torusMk.comp (continuous_pi fun _ ↦ continuous_id))
  have hg_cont : Continuous g := ha_lift_cont.sub continuous_const
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp only [g]
    have hmk : torusMk (fun _ : Fin 1 ↦ u + 2 * Real.pi) = torusMk (fun _ : Fin 1 ↦ u) := by
      have h := torusMk_add_int_mul_two_pi (fun _ : Fin 1 ↦ u) (fun _ ↦ 1)
      convert h using 2
      ext i; simp
    rw [hmk]
  have hg_zero : ∫ u in (0 : ℝ)..(2 * Real.pi), g u = 0 := by
    have hmean := torusMeanReal_eq_intervalIntegral a
    have hsub : ∫ u in (0 : ℝ)..(2 * Real.pi), g u =
        (∫ u in (0 : ℝ)..(2 * Real.pi), a (torusMk (fun _ ↦ u))) -
        2 * Real.pi * torusMeanReal a := by
      dsimp only [g]
      rw [intervalIntegral.integral_sub (ha_lift_cont.intervalIntegrable _ _)
        intervalIntegrable_const]
      simp [sub_zero, mul_comm]
    rw [hsub, hmean]
    field_simp [Real.two_pi_pos.ne']
    ring
  let e := AddCircle.equivIoc (2 * Real.pi) 0
  let τ : ℝ := (e (torusMk (fun _ : Fin 1 ↦ s) 0)).1
  have hmod : (τ : AddCircle (2 * Real.pi)) = (s : AddCircle (2 * Real.pi)) :=
    e.symm_apply_apply (s : AddCircle (2 * Real.pi))
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp hmod.symm
  have hs_eq : τ = s + (n : ℝ) * (2 * Real.pi) := by
    have hn' : n • (2 * Real.pi) = -s + τ := hn
    rw [zsmul_eq_mul] at hn'
    linarith
  change ∫ u in (0 : ℝ)..τ, g u = ∫ u in (0 : ℝ)..s, g u
  rw [hs_eq]
  have hshift : ∀ k : ℤ, ∫ u in (0 : ℝ)..(s + (k : ℝ) * (2 * Real.pi)), g u =
      ∫ u in (0 : ℝ)..s, g u := by
    intro k
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 s)
      (hg_cont.intervalIntegrable (μ := volume) s (s + (k : ℝ) * (2 * Real.pi)))
    rw [← hsplit]
    have hper_int : ∫ u in s..(s + (k : ℝ) * (2 * Real.pi)), g u = 0 := by
      have hmul := hg_per.intervalIntegral_add_zsmul_eq k s
        (fun t₁ t₂ ↦ hg_cont.intervalIntegrable t₁ t₂)
      have heq0 : ∫ u in s..(s + (2 * Real.pi)), g u = 0 := by
        rw [hg_per.intervalIntegral_add_eq s 0, zero_add]
        exact hg_zero
      simpa [zsmul_eq_mul, heq0] using hmul
    rw [hper_int, add_zero]
  exact hshift n

theorem torusPrimitiveReal_smooth {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a) :
    IsSmoothTorusReal (torusPrimitiveReal a) := by
  let g : ℝ → ℝ := fun u ↦ a (torusMk (fun _ ↦ u)) - torusMeanReal a
  have hg_smooth : ContDiff ℝ ∞ g :=
    (ha.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).sub contDiff_const
  let G : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g u
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg_smooth.continuous.intervalIntegrable 0 s)
      (hg_smooth.continuous.stronglyMeasurableAtFilter _ _)
      hg_smooth.continuous.continuousAt
  have hG_smooth : ContDiff ℝ ∞ G := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s ↦ (hG_deriv s).differentiableAt, ?_⟩
    have hd : deriv G = g := funext fun s ↦ (hG_deriv s).deriv
    rwa [hd]
  have hcomp : (torusPrimitiveReal a ∘ torusMk) = G ∘ (fun τ : Fin 1 → ℝ ↦ τ 0) := by
    ext τ
    have hτ : τ = fun _ : Fin 1 ↦ τ 0 := funext fun i ↦ by fin_cases i; rfl
    change torusPrimitiveReal a (torusMk τ) = G (τ 0)
    rw [hτ]
    exact torusPrimitiveReal_lift a ha (τ 0)
  rw [IsSmoothTorusReal, hcomp]
  exact hG_smooth.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff

theorem pderivT_torusPrimitiveReal {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    (t : Torus 1) (x : Euclid 1) :
    pderivT 0 (fun q : Torus 1 × Euclid 1 ↦ (torusPrimitiveReal a q.1 : ℂ)) (t, x) =
      (a t : ℂ) - (torusMeanReal a : ℂ) := by
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hsm : IsSmoothTorusEuclid (m := 1) (n := 1)
      (fun q : Torus 1 × Euclid 1 ↦ (torusPrimitiveReal a q.1 : ℂ)) :=
    (torusPrimitiveReal_smooth ha).toComplex.comp contDiff_fst
  have hd_lift : HasDerivAt
      (fun s : ℝ ↦ liftTorusEuclid
        (fun q : Torus 1 × Euclid 1 ↦ (torusPrimitiveReal a q.1 : ℂ))
        ((τ, x) + s • torusCoverBasis 0))
      ((a (torusMk τ) : ℂ) - (torusMeanReal a : ℂ)) 0 := by
    have hfun : (fun s : ℝ ↦ liftTorusEuclid
          (fun q : Torus 1 × Euclid 1 ↦ (torusPrimitiveReal a q.1 : ℂ))
          ((τ, x) + s • torusCoverBasis 0)) =
        fun s : ℝ ↦ ((∫ u in (0 : ℝ)..(τ 0 + s),
          (a (torusMk (fun _ ↦ u)) - torusMeanReal a) : ℝ) : ℂ) := by
      ext s
      have hτs : (τ + s • Pi.single 0 (1 : ℝ)) = fun _ : Fin 1 ↦ τ 0 + s := by
        ext k; fin_cases k; simp
      change ((torusPrimitiveReal a (torusMk (τ + s • Pi.single 0 (1 : ℝ))) : ℝ) : ℂ) = _
      rw [hτs, torusPrimitiveReal_lift a ha (τ 0 + s)]
    rw [hfun]
    let g : ℝ → ℝ := fun u ↦ a (torusMk (fun _ ↦ u)) - torusMeanReal a
    have hg_cont : Continuous g :=
      (ha.continuous.comp (continuous_torusMk.comp (continuous_pi fun _ ↦ continuous_id))).sub
        continuous_const
    have hd_real : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(τ 0 + s), g u)
        (g (τ 0 + 0)) 0 := by
      have hd_base : HasDerivAt (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, g u) (g (τ 0 + 0)) (τ 0 + 0) :=
        intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable 0 _) (hg_cont.stronglyMeasurableAtFilter _ _)
          hg_cont.continuousAt
      have hadd : HasDerivAt (fun s : ℝ ↦ τ 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (τ 0)
      simpa only [Function.comp_def, smul_eq_mul, one_mul] using hd_base.scomp 0 hadd
    have hτ_eq : (fun _ : Fin 1 ↦ τ 0) = τ := funext fun k ↦ by fin_cases k; rfl
    have hval : g (τ 0 + 0) = a (torusMk τ) - torusMeanReal a := by
      simp [g, hτ_eq]
    rw [hval] at hd_real
    simpa only [Complex.ofReal_sub] using hd_real.ofReal_comp
  exact (hasDerivAt_pderivT_cover hsm 0 τ x).unique hd_lift

/-- Complex-valued torus average $\frac{1}{2\pi} \int_{\mathbb{T}^1} q(t) \, dt$. -/
@[expose] def torusMeanComplex (q : Torus 1 → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : Torus 1, q t

theorem torusMeanComplex_def (q : Torus 1 → ℂ) :
    torusMeanComplex q = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : Torus 1, q t := rfl

/-- Smooth periodic zero-mean complex primitive $Q : \mathbb{T}^1 \to \mathbb{C}$ of
$q - q_0$, so $\partial_t Q = q - q_0$. -/
@[expose] def torusPrimitiveComplex (q : Torus 1 → ℂ) : Torus 1 → ℂ := fun t ↦
  (torusPrimitiveReal (fun s ↦ (q s).re) t : ℂ) +
    Complex.I * (torusPrimitiveReal (fun s ↦ (q s).im) t : ℂ)

theorem torusPrimitiveComplex_smooth {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) :
    IsSmoothTorus (torusPrimitiveComplex q) := by
  have hre : IsSmoothTorusReal (fun t ↦ (q t).re) := Complex.reCLM.contDiff.comp hq
  have him : IsSmoothTorusReal (fun t ↦ (q t).im) := Complex.imCLM.contDiff.comp hq
  exact (torusPrimitiveReal_smooth hre).toComplex.add
    (contDiff_const.mul (torusPrimitiveReal_smooth him).toComplex)

theorem pderivT_torusPrimitiveComplex {q : Torus 1 → ℂ} (hq : IsSmoothTorus q)
    (t : Torus 1) (x : Euclid 1) :
    pderivT 0 (fun p : Torus 1 × Euclid 1 ↦ torusPrimitiveComplex q p.1) (t, x) =
      q t - torusMeanComplex q := by
  have hre : IsSmoothTorusReal (fun s ↦ (q s).re) := Complex.reCLM.contDiff.comp hq
  have him : IsSmoothTorusReal (fun s ↦ (q s).im) := Complex.imCLM.contDiff.comp hq
  have hd_re := pderivT_torusPrimitiveReal hre t x
  have hd_im := pderivT_torusPrimitiveReal him t x
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hsm_re : IsSmoothTorusEuclid (m := 1) (n := 1)
      (fun p : Torus 1 × Euclid 1 ↦ (torusPrimitiveReal (fun s ↦ (q s).re) p.1 : ℂ)) :=
    (torusPrimitiveReal_smooth hre).toComplex.comp contDiff_fst
  have hsm_im : IsSmoothTorusEuclid (m := 1) (n := 1)
      (fun p : Torus 1 × Euclid 1 ↦ (torusPrimitiveReal (fun s ↦ (q s).im) p.1 : ℂ)) :=
    (torusPrimitiveReal_smooth him).toComplex.comp contDiff_fst
  have hsm_c : IsSmoothTorusEuclid (m := 1) (n := 1)
      (fun p : Torus 1 × Euclid 1 ↦ torusPrimitiveComplex q p.1) :=
    (torusPrimitiveComplex_smooth hq).comp contDiff_fst
  have hd1 := hasDerivAt_pderivT_cover hsm_re 0 τ x
  have hd2 := hasDerivAt_pderivT_cover hsm_im 0 τ x
  have hd_comb : HasDerivAt
      (fun s : ℝ ↦ liftTorusEuclid (fun p : Torus 1 × Euclid 1 ↦ torusPrimitiveComplex q p.1)
        ((τ, x) + s • torusCoverBasis 0))
      (pderivT 0 (fun p : Torus 1 × Euclid 1 ↦ (torusPrimitiveReal (fun s ↦ (q s).re) p.1 : ℂ))
          (torusMk τ, x) +
        Complex.I * pderivT 0
          (fun p : Torus 1 × Euclid 1 ↦ (torusPrimitiveReal (fun s ↦ (q s).im) p.1 : ℂ))
          (torusMk τ, x)) 0 :=
    hd1.add (hd2.const_mul Complex.I)
  have hval := (hasDerivAt_pderivT_cover hsm_c 0 τ x).unique hd_comb
  rw [hval, hd_re, hd_im]
  have hmean_eq : ((torusMeanReal (fun s ↦ (q s).re) : ℝ) : ℂ) +
      Complex.I * ((torusMeanReal (fun s ↦ (q s).im) : ℝ) : ℂ) = torusMeanComplex q := by
    have hq_cont : Continuous q :=
      (isOpenQuotientMap_torusMk (m := 1)).isQuotientMap.continuous_iff.mpr (ContDiff.continuous hq)
    have hq_int : Integrable q volume :=
      hq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre_int : ∫ s : Torus 1, (q s).re = (∫ s : Torus 1, q s).re := by
      simpa using Complex.reCLM.integral_comp_comm hq_int
    have him_int : ∫ s : Torus 1, (q s).im = (∫ s : Torus 1, q s).im := by
      simpa using Complex.imCLM.integral_comp_comm hq_int
    rw [torusMeanReal, torusMeanReal, hre_int, him_int, torusMeanComplex]
    apply Complex.ext <;> simp
  rw [← hmean_eq]
  apply Complex.ext <;> simp

/-- Benchmark smooth real-valued torus function $t \mapsto \sin(t_0)$ on $\mathbb{T}^1$, used for
constructing non-degenerate operators and counterexamples. -/
@[expose] def torusSin (t : Torus 1) : ℝ :=
  Real.sin (AddCircle.equivIoc (2 * Real.pi) 0 (t 0)).1

theorem torusSin_torusMk (s : ℝ) : torusSin (torusMk (fun _ : Fin 1 ↦ s)) = Real.sin s := by
  let e := AddCircle.equivIoc (2 * Real.pi) 0
  let τ : ℝ := (e (torusMk (fun _ : Fin 1 ↦ s) 0)).1
  have hmod : (τ : AddCircle (2 * Real.pi)) = (s : AddCircle (2 * Real.pi)) :=
    e.symm_apply_apply (s : AddCircle (2 * Real.pi))
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp hmod.symm
  have hs_eq : τ = s + (n : ℝ) * (2 * Real.pi) := by
    have hn' : n • (2 * Real.pi) = -s + τ := hn
    rw [zsmul_eq_mul] at hn'
    linarith
  change Real.sin τ = Real.sin s
  rw [hs_eq]
  exact Real.sin_add_int_mul_two_pi s n

theorem torusSin_smooth : IsSmoothTorusReal torusSin := by
  have hcomp : (torusSin ∘ torusMk) = fun τ : Fin 1 → ℝ ↦ Real.sin (τ 0) := by
    ext τ
    have hτ : τ = fun _ : Fin 1 ↦ τ 0 := funext fun i ↦ by fin_cases i; rfl
    change torusSin (torusMk τ) = Real.sin (τ 0)
    rw [hτ]
    exact torusSin_torusMk (τ 0)
  rw [IsSmoothTorusReal, hcomp]
  exact Real.contDiff_sin.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff

theorem torusMeanReal_torusSin : torusMeanReal torusSin = 0 := by
  rw [torusMeanReal_eq_intervalIntegral]
  have hfun : (fun s : ℝ ↦ torusSin (torusMk fun _ : Fin 1 ↦ s)) = Real.sin := by
    ext s; exact torusSin_torusMk s
  rw [hfun, integral_sin, Real.cos_two_pi, Real.cos_zero]
  ring

end

end Papers.arxiv_2306_15578
