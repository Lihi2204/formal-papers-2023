module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicStokesConvection
public import Papers.arxiv_2306_10685.Defs

import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Distributional Weak Solutions and Leray-Hopf Energy Inequality (`arXiv:2306.10685`)

This module formalizes Definition 2.2 (`lop83.tex:598-614`) of `arXiv:2306.10685`: smooth
divergence-free test fields `IsSmoothDivFreeTestField`, distributional weak Navier-Stokes
solutions `IsWeakNS`, the Hilbert-space Stokes-convective equivalence
`isWeakNS_iff_stokesForm`, the literal energy inequality `IsEnergyInequalityLiteral` (`∫_0^T`
in `lop83.tex:612`), and the repaired Leray-Hopf energy inequality `IsEnergyInequality` (`∫_0^t`)
defining `IsLerayHopfWeakSol`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

section WeakSolutions

private def periodicSobolevOfContDiffOne {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {g : UnitAddTorus (Fin d) → ℝ} (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) :
    UnitAddTorus.PeriodicSobolev d L 1 :=
  let μ := UnitAddTorus.periodicBoxMeasure d L
  have hg_cont : Continuous g := TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift hg
  have hg_mem : MemLp g 2 μ := hg_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  let gLp : Lp ℝ 2 μ := hg_mem.toLp g
  have hLdn : (L ^ d : ℝ) ≠ 0 := (pow_pos hL.out d).ne'
  have hsum0 : Summable fun k : Fin d → ℤ ↦
      UnitAddTorus.torusCosCoeff gLp k ^ 2 + UnitAddTorus.torusSinCoeff gLp k ^ 2 := by
    have h0 := (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure hL.out gLp).summable
    refine (h0.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
    simp [hLdn]
  have hsum_j (j : Fin d) : Summable fun k : Fin d → ℤ ↦
      (2 * Real.pi * (k j : ℝ) / L) ^ 2 *
        (UnitAddTorus.torusCosCoeff gLp k ^ 2 + UnitAddTorus.torusSinCoeff gLp k ^ 2) := by
    have hd_cont := UnitAddTorus.continuous_scaledTorusPartDeriv L hg j
    have hd_mem : MemLp (UnitAddTorus.scaledTorusPartDeriv d L g j) 2 μ :=
      hd_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
    let djLp := hd_mem.toLp (UnitAddTorus.scaledTorusPartDeriv d L g j)
    have hd0 := ((UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure hL.out djLp).summable.mul_left
      (L ^ d)⁻¹)
    refine hd0.congr fun k ↦ ?_
    have hae_g : (gLp : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] g :=
      (UnitAddTorus.ae_periodicBoxMeasure_iff hL.out).1 hg_mem.coeFn_toLp
    have hae_d : (djLp : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
        UnitAddTorus.scaledTorusPartDeriv d L g j :=
      (UnitAddTorus.ae_periodicBoxMeasure_iff hL.out).1 hd_mem.coeFn_toLp
    have hcos :
        UnitAddTorus.torusCosCoeff djLp k =
          -(2 * Real.pi * (k j : ℝ) / L) * UnitAddTorus.torusSinCoeff gLp k := by
      rw [UnitAddTorus.torusCosCoeff_congr_ae hae_d,
        UnitAddTorus.torusCosCoeff_scaledTorusPartDeriv L hg j k,
        UnitAddTorus.torusSinCoeff_congr_ae hae_g]
    have hsin :
        UnitAddTorus.torusSinCoeff djLp k =
          (2 * Real.pi * (k j : ℝ) / L) * UnitAddTorus.torusCosCoeff gLp k := by
      rw [UnitAddTorus.torusSinCoeff_congr_ae hae_d,
        UnitAddTorus.torusSinCoeff_scaledTorusPartDeriv L hg j k,
        UnitAddTorus.torusCosCoeff_congr_ae hae_g]
    rw [hcos, hsin, inv_mul_cancel_left₀ hLdn]; ring
  have hmem : UnitAddTorus.MemPeriodicSobolev L 1 gLp := by
    rw [UnitAddTorus.memPeriodicSobolev_iff]
    have hsum_all : Summable fun k : Fin d → ℤ ↦
        (UnitAddTorus.torusCosCoeff gLp k ^ 2 + UnitAddTorus.torusSinCoeff gLp k ^ 2) +
          ∑ j : Fin d, (2 * Real.pi * (k j : ℝ) / L) ^ 2 *
            (UnitAddTorus.torusCosCoeff gLp k ^ 2 + UnitAddTorus.torusSinCoeff gLp k ^ 2) :=
      hsum0.add (summable_sum (s := Finset.univ) fun j _ ↦ hsum_j j)
    refine hsum_all.congr fun k ↦ ?_
    simp only [pow_one, UnitAddTorus.periodicFreqSq_def, add_mul, one_mul, Finset.sum_mul]
  ⟨gLp, hmem⟩

private theorem periodicSobolevOfContDiffOne_ae_eq {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {g : UnitAddTorus (Fin d) → ℝ} (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) :
    ((periodicSobolevOfContDiffOne (L := L) hg).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[
        UnitAddTorus.periodicBoxMeasure d L] g :=
  ((TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift hg).memLp_of_hasCompactSupport
    (.of_compactSpace _)).coeFn_toLp

/-- Lift a smooth $2\pi$-periodic divergence-free zero-mean field `f` into `V d`. -/
def smoothPeriodicDivFreeToV (d : ℕ) (f : UnitAddTorus (Fin d) → Fin d → ℝ)
    (hf_smooth : ∀ i : Fin d,
      UnitAddTorus.IsSmoothPeriodicTorus d (2 * Real.pi) (fun z ↦ f z i))
    (hf_div : ∀ z, UnitAddTorus.smoothPeriodicDiv d (2 * Real.pi) f z = 0)
    (hf_mean : ∀ i : Fin d,
      ∫ z, f z i ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) = 0) : V d :=
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let fS (i : Fin d) : UnitAddTorus.PeriodicSobolev d (2 * Real.pi) 1 :=
    periodicSobolevOfContDiffOne ((hf_smooth i).contDiff_one_torusLift hpi)
  have hrep (i : Fin d) :
      ((UnitAddTorus.periodicVecSobolevToL2 (WithLp.toLp 2 fS)).ofLp i :
        UnitAddTorus (Fin d) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)]
        fun z ↦ f z i := by
    rw [UnitAddTorus.periodicVecSobolevToL2_apply, WithLp.ofLp_toLp,
      UnitAddTorus.PeriodicSobolev.toL2_apply]
    exact periodicSobolevOfContDiffOne_ae_eq ((hf_smooth i).contDiff_one_torusLift hpi)
  have hdiv : UnitAddTorus.IsPeriodicDivFree d
      (UnitAddTorus.periodicVecSobolevToL2 (WithLp.toLp 2 fS)) :=
    (UnitAddTorus.isPeriodicDivFree_iff_smoothPeriodicDiv_eq_zero Real.two_pi_pos f
      (fun i ↦ (hf_smooth i).contDiff_one_torusLift hpi) hrep).2 ⟨hf_mean, hf_div⟩
  ⟨WithLp.toLp 2 fS, hdiv⟩

/-- Almost-everywhere component representative of `smoothPeriodicDivFreeToV`. -/
theorem smoothPeriodicDivFreeToV_toL2_comp_ae_eq (d : ℕ)
    (f : UnitAddTorus (Fin d) → Fin d → ℝ)
    (hf_smooth : ∀ i : Fin d,
      UnitAddTorus.IsSmoothPeriodicTorus d (2 * Real.pi) (fun z ↦ f z i))
    (hf_div : ∀ z, UnitAddTorus.smoothPeriodicDiv d (2 * Real.pi) f z = 0)
    (hf_mean : ∀ i : Fin d,
      ∫ z, f z i ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) = 0)
    (i : Fin d) :
    ((smoothPeriodicDivFreeToV d f hf_smooth hf_div hf_mean).toL2.comp i :
      UnitAddTorus (Fin d) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)]
      fun z ↦ f z i := by
  rw [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp, UnitAddTorus.PeriodicSobolev.toL2_apply,
    UnitAddTorus.PeriodicSolenoidalH1.comp_def]
  dsimp only [smoothPeriodicDivFreeToV]
  exact periodicSobolevOfContDiffOne_ae_eq (L := 2 * Real.pi)
    ((hf_smooth i).contDiff_one_torusLift (by positivity))

private theorem smoothPeriodicDivFreeToV_comp_val_ae_eq (d : ℕ)
    (f : UnitAddTorus (Fin d) → Fin d → ℝ)
    (hf_smooth : ∀ i : Fin d,
      UnitAddTorus.IsSmoothPeriodicTorus d (2 * Real.pi) (fun z ↦ f z i))
    (hf_div : ∀ z, UnitAddTorus.smoothPeriodicDiv d (2 * Real.pi) f z = 0)
    (hf_mean : ∀ i : Fin d,
      ∫ z, f z i ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) = 0)
    (i : Fin d) :
    (((smoothPeriodicDivFreeToV d f hf_smooth hf_div hf_mean).comp i).val :
      UnitAddTorus (Fin d) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)]
      fun z ↦ f z i := by
  have h := smoothPeriodicDivFreeToV_toL2_comp_ae_eq d f hf_smooth hf_div hf_mean i
  rwa [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp, UnitAddTorus.PeriodicSobolev.toL2_apply] at h

private theorem scaledTorusPartDeriv_periodic_eq_fderiv {d : ℕ} {L : ℝ} (hL : L ≠ 0)
    {g : UnitAddTorus (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ g (UnitAddTorus.toScaledTorus d L y)))
    (i : Fin d) (x : Fin d → ℝ) :
    UnitAddTorus.scaledTorusPartDeriv d L g i (UnitAddTorus.toScaledTorus d L x) =
      fderiv ℝ (fun y : Fin d → ℝ ↦ g (UnitAddTorus.toScaledTorus d L y)) x (Pi.single i 1) := by
  rw [UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
  have hEq :
      (fun s : ℝ ↦ g (UnitAddTorus.toScaledTorus d L x + Pi.single i (s : UnitAddCircle))) =
      fun s : ℝ ↦ g (UnitAddTorus.toScaledTorus d L (x + Pi.single i (L * s))) := by
    ext s; congr 1; funext j
    rw [Pi.add_apply, UnitAddTorus.toScaledTorus_apply, UnitAddTorus.toScaledTorus_apply]
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Pi.single_eq_same, add_div, mul_div_cancel_left₀ _ hL,
        QuotientAddGroup.mk_add]
    · simp [hj]
  let he : Fin d → ℝ := Pi.single i (1 : ℝ)
  have hpath : (fun s : ℝ ↦ x + Pi.single i (L * s)) = fun s : ℝ ↦ x + (L * s) • he := by
    ext s j; simp only [he]; by_cases hj : j = i <;> simp [hj]
  have hmul : HasDerivAt (fun s : ℝ ↦ L * s) L 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul L
  have hlin0 : HasDerivAt (fun s : ℝ ↦ x + (L * s) • he) (0 + L • he) 0 :=
    (hasDerivAt_const (0 : ℝ) x).add (hmul.smul_const he)
  rw [zero_add] at hlin0
  have hlin : HasDerivAt (fun s : ℝ ↦ x + Pi.single i (L * s)) (L • he) 0 := by
    rwa [hpath]
  have hdiff : DifferentiableAt ℝ
      (fun y : Fin d → ℝ ↦ g (UnitAddTorus.toScaledTorus d L y)) (x + Pi.single i (L * 0)) := by
    simpa only [mul_zero, Pi.single_zero, add_zero] using (hg.differentiable (by simp)) x
  have hd := (hdiff.hasFDerivAt.comp_hasDerivAt 0 hlin).deriv
  simp only [mul_zero, Pi.single_zero, add_zero] at hd
  change deriv (fun s : ℝ ↦ g (UnitAddTorus.toScaledTorus d L (x + Pi.single i (L * s)))) 0 = _
    at hd
  rw [hEq, hd, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hL]

private theorem toScaledTorus_surjective (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    Function.Surjective (UnitAddTorus.toScaledTorus d L) := fun z ↦ by
  refine ⟨fun i ↦ L * Quotient.out (z i), funext fun i ↦ ?_⟩
  rw [UnitAddTorus.toScaledTorus_apply, mul_div_cancel_left₀ _ hL]
  exact Quotient.out_eq (z i)

private theorem scaledTorusPartDeriv_sub_const {d : ℕ} (L : ℝ) (g : UnitAddTorus (Fin d) → ℝ)
    (c : ℝ) (i : Fin d) (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.scaledTorusPartDeriv d L (fun w ↦ g w - c) i z =
      UnitAddTorus.scaledTorusPartDeriv d L g i z := by
  simp only [UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply,
    deriv_sub_const]

private theorem integral_sub_volume_mean {d : ℕ} (hL : 0 ≤ 2 * Real.pi)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : Continuous g) :
    ∫ z, (g z - ∫ w, g w) ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) = 0 := by
  rw [UnitAddTorus.integral_periodicBoxMeasure_real hL]
  have hint : Integrable g (volume : Measure (UnitAddTorus (Fin d))) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub hint (integrable_const _), integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul, sub_self, mul_zero]

/-- Smooth divergence-free test fields $\varphi \in C_c^\infty(\mathbb{T}^d \times [0, T))$ with
$\mathrm{div}\,\varphi = 0$, vanishing for $t \ge T - \delta$ (`lop83.tex`, Def. 2.2 eq. (3)). -/
def IsSmoothDivFreeTestField (d : ℕ) (T : ℝ)
    (φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  (∀ i : Fin d, ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) ↦
    φ p.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) p.2) i)) ∧
  (∃ δ > 0, ∀ t ≥ T - δ, ∀ z, φ t z = 0) ∧
  (∀ t z, UnitAddTorus.smoothPeriodicDiv d (2 * Real.pi) (φ t) z = 0)

/-- Definitional unfolding of `IsSmoothDivFreeTestField`. -/
theorem isSmoothDivFreeTestField_def (d : ℕ) (T : ℝ)
    (φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) :
    IsSmoothDivFreeTestField d T φ ↔
      (∀ i : Fin d, ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) ↦
        φ p.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) p.2) i)) ∧
      (∃ δ > 0, ∀ t ≥ T - δ, ∀ z, φ t z = 0) ∧
      (∀ t z, UnitAddTorus.smoothPeriodicDiv d (2 * Real.pi) (φ t) z = 0) := by
  rfl

/-- Mean-subtracted spatial fluctuation of `φ` at time `t`, lifting cleanly into `V d`. -/
def IsSmoothDivFreeTestField.fluctSlice {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (_ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (z : UnitAddTorus (Fin d)) (i : Fin d) : ℝ :=
  φ t z i - ∫ w, φ t w i

/-- Definitional unfolding of `IsSmoothDivFreeTestField.fluctSlice`. -/
theorem IsSmoothDivFreeTestField.fluctSlice_def {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (z : UnitAddTorus (Fin d)) (i : Fin d) :
    hφ.fluctSlice t z i = φ t z i - ∫ w, φ t w i := by rfl

private theorem isSmoothPeriodicTorus_slice {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (i : Fin d) :
    UnitAddTorus.IsSmoothPeriodicTorus d (2 * Real.pi) (fun z ↦ φ t z i) := by
  rw [UnitAddTorus.isSmoothPeriodicTorus_iff]
  exact (hφ.1 i).comp (contDiff_const.prodMk contDiff_id)

/-- Mean-subtracted spatial slice of `φ t` in `V d`. -/
def IsSmoothDivFreeTestField.fluctSliceV {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) : V d :=
  smoothPeriodicDivFreeToV d (hφ.fluctSlice t)
    (fun i ↦ by
      rw [UnitAddTorus.isSmoothPeriodicTorus_iff]
      have hsm := (UnitAddTorus.isSmoothPeriodicTorus_iff _ _ _).1
        (isSmoothPeriodicTorus_slice hφ t i)
      exact hsm.sub contDiff_const)
    (fun z ↦ by
      have hd := hφ.2.2 t z
      rw [UnitAddTorus.smoothPeriodicDiv_apply] at hd ⊢
      simpa only [IsSmoothDivFreeTestField.fluctSlice, scaledTorusPartDeriv_sub_const] using hd)
    (fun i ↦ integral_sub_volume_mean Real.two_pi_pos.le
      ((isSmoothPeriodicTorus_slice hφ t i).continuous Real.two_pi_pos.ne'))

private theorem fluctSliceV_toL2_comp_ae_eq {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (i : Fin d) :
    (((hφ.fluctSliceV t).toL2.comp i :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) :
      UnitAddTorus (Fin d) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)]
      fun z ↦ hφ.fluctSlice t z i := by
  dsimp only [IsSmoothDivFreeTestField.fluctSliceV]
  exact smoothPeriodicDivFreeToV_toL2_comp_ae_eq d _ _ _ _ i

private theorem fluctSliceV_comp_val_ae_eq {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (i : Fin d) :
    (((hφ.fluctSliceV t).comp i).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)] fun z ↦ hφ.fluctSlice t z i := by
  have h := fluctSliceV_toL2_comp_ae_eq hφ t i
  rwa [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp,
    UnitAddTorus.PeriodicSobolev.toL2_apply] at h

/-- Spatial slice of the time derivative `∂_t φ(t, ·)`. -/
def IsSmoothDivFreeTestField.dtSlice {d : ℕ} (φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (t : ℝ) (z : UnitAddTorus (Fin d)) (i : Fin d) : ℝ :=
  deriv (fun r ↦ φ r z i) t

/-- Definitional unfolding of `IsSmoothDivFreeTestField.dtSlice`. -/
theorem IsSmoothDivFreeTestField.dtSlice_def {d : ℕ}
    (φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) (t : ℝ) (z : UnitAddTorus (Fin d))
    (i : Fin d) :
    IsSmoothDivFreeTestField.dtSlice φ t z i = deriv (fun r ↦ φ r z i) t := by rfl

private theorem dtSlice_toScaledTorus_eq {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    IsSmoothDivFreeTestField.dtSlice φ t (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) i =
      fderiv ℝ (fun p : ℝ × (Fin d → ℝ) ↦
        φ p.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) p.2) i) (t, x) (1, 0) := by
  have hf := ((hφ.1 i).differentiable (by simp) (t, x)).hasFDerivAt
  have hpath : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hf.comp_hasDerivAt t hpath).deriv

private theorem smoothPeriodicDiv_dtSlice {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.smoothPeriodicDiv d (2 * Real.pi) (IsSmoothDivFreeTestField.dtSlice φ t) z =
      0 := by
  rcases toScaledTorus_surjective d Real.two_pi_pos.ne' z with ⟨x, rfl⟩
  rw [UnitAddTorus.smoothPeriodicDiv_apply]
  have hterm (i : Fin d) :
      HasDerivAt (fun s : ℝ ↦ UnitAddTorus.scaledTorusPartDeriv d (2 * Real.pi)
          (fun w ↦ φ s w i) i (UnitAddTorus.toScaledTorus d (2 * Real.pi) x))
        (UnitAddTorus.scaledTorusPartDeriv d (2 * Real.pi)
          (fun w ↦ IsSmoothDivFreeTestField.dtSlice φ t w i) i
          (UnitAddTorus.toScaledTorus d (2 * Real.pi) x)) t := by
    let g : ℝ × (Fin d → ℝ) → ℝ :=
      fun p ↦ φ p.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) p.2) i
    have hg : ContDiff ℝ ∞ g := hφ.1 i
    have hL : (fun y : Fin d → ℝ ↦
        IsSmoothDivFreeTestField.dtSlice φ t (UnitAddTorus.toScaledTorus d (2 * Real.pi) y) i) =
        fun y ↦ fderiv ℝ g (t, y) (1, 0) :=
      funext fun y ↦ dtSlice_toScaledTorus_eq hφ t y i
    have hcd_inf : ContDiff ℝ ∞ (fun y : Fin d → ℝ ↦
        IsSmoothDivFreeTestField.dtSlice φ t
          (UnitAddTorus.toScaledTorus d (2 * Real.pi) y) i) := by
      rw [hL]
      exact (((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).comp
        (contDiff_const.prodMk contDiff_id))
    have hcd1 : ContDiff ℝ 1 (fun y : Fin d → ℝ ↦
        IsSmoothDivFreeTestField.dtSlice φ t
          (UnitAddTorus.toScaledTorus d (2 * Real.pi) y) i) :=
      hcd_inf.of_le (by simp)
    rw [scaledTorusPartDeriv_periodic_eq_fderiv Real.two_pi_pos.ne' hcd1 i x]
    have hF : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (t, x)) (t, x) :=
      (((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp))
        (t, x)).hasFDerivAt
    have hApp1 : HasFDerivAt (fun y : Fin d → ℝ ↦ fderiv ℝ g (t, y) (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).comp
          ((fderiv ℝ (fderiv ℝ g) (t, x)).comp
            (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Fin d → ℝ))))) x := by
      have hin : HasFDerivAt (fun y : Fin d → ℝ ↦ (t, y))
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Fin d → ℝ))) x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).hasFDerivAt.comp x
        (hF.comp x hin)
    have hderiv_lhs : fderiv ℝ (fun y : Fin d → ℝ ↦
        IsSmoothDivFreeTestField.dtSlice φ t (UnitAddTorus.toScaledTorus d (2 * Real.pi) y) i)
        x (Pi.single i 1) =
        fderiv ℝ (fderiv ℝ g) (t, x) (0, Pi.single i 1) (1, 0) := by
      rw [hL, hApp1.fderiv]; rfl
    have hApp2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (s, x) (0, Pi.single i 1))
        (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, Pi.single i 1)) t := by
      have hin : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact (ContinuousLinearMap.apply ℝ ℝ
        ((0 : ℝ), Pi.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t (hF.comp_hasDerivAt t hin)
    have hsym : fderiv ℝ (fderiv ℝ g) (t, x) (0, Pi.single i 1) (1, 0) =
        fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, Pi.single i 1) :=
      (hg.contDiffAt.isSymmSndFDerivAt (by simp)) (0, Pi.single i 1) (1, 0)
    have hR : ∀ s : ℝ, UnitAddTorus.scaledTorusPartDeriv d (2 * Real.pi)
          (fun w ↦ φ s w i) i (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) =
        fderiv ℝ g (s, x) (0, Pi.single i 1) := fun s ↦ by
      have hcds : ContDiff ℝ 1
          (fun y : Fin d → ℝ ↦ φ s (UnitAddTorus.toScaledTorus d (2 * Real.pi) y) i) :=
        ((hφ.1 i).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      rw [scaledTorusPartDeriv_periodic_eq_fderiv Real.two_pi_pos.ne' hcds i x]
      have hg_s : HasFDerivAt (fun y : Fin d → ℝ ↦ g (s, y))
          ((fderiv ℝ g (s, x)).comp
            (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Fin d → ℝ)))) x :=
        ((hg.differentiable (by simp) (s, x)).hasFDerivAt).comp x
          ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
      change fderiv ℝ (fun y : Fin d → ℝ ↦ g (s, y)) x (Pi.single i 1) = _
      rw [hg_s.fderiv]; rfl
    rw [hderiv_lhs, hsym]
    exact hApp2.congr_of_eventuallyEq (Filter.Eventually.of_forall hR)
  have hsum0 := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦ hterm i
  have hsum : HasDerivAt (fun s : ℝ ↦
      UnitAddTorus.smoothPeriodicDiv d (2 * Real.pi) (φ s)
        (UnitAddTorus.toScaledTorus d (2 * Real.pi) x))
      (∑ i : Fin d, UnitAddTorus.scaledTorusPartDeriv d (2 * Real.pi)
        (fun w ↦ IsSmoothDivFreeTestField.dtSlice φ t w i) i
        (UnitAddTorus.toScaledTorus d (2 * Real.pi) x)) t := by
    refine hsum0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [UnitAddTorus.smoothPeriodicDiv_apply, Finset.sum_apply]
  have hzero : (fun s : ℝ ↦ UnitAddTorus.smoothPeriodicDiv d (2 * Real.pi) (φ s)
      (UnitAddTorus.toScaledTorus d (2 * Real.pi) x)) = fun _ ↦ 0 :=
    funext fun s ↦ hφ.2.2 s _
  rw [hzero] at hsum
  exact (hsum.deriv.symm.trans (deriv_const t (0 : ℝ)))

/-- Mean-subtracted time-derivative slice `∂_t φ(t, ·)` of `φ` in `V d`. -/
def IsSmoothDivFreeTestField.fluctDtSliceV {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) : V d :=
  let dtFluct : UnitAddTorus (Fin d) → Fin d → ℝ :=
    fun z i ↦ IsSmoothDivFreeTestField.dtSlice φ t z i -
      ∫ w, IsSmoothDivFreeTestField.dtSlice φ t w i
  have hdt_sm (i : Fin d) : UnitAddTorus.IsSmoothPeriodicTorus d (2 * Real.pi)
      (fun z ↦ IsSmoothDivFreeTestField.dtSlice φ t z i) := by
    rw [UnitAddTorus.isSmoothPeriodicTorus_iff]
    have hdt : (fun x : Fin d → ℝ ↦ IsSmoothDivFreeTestField.dtSlice φ t
          (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) i) =
        fun x ↦ fderiv ℝ (fun p : ℝ × (Fin d → ℝ) ↦
          φ p.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) p.2) i) (t, x) (1, 0) :=
      funext fun x ↦ dtSlice_toScaledTorus_eq hφ t x i
    rw [hdt]
    exact (((hφ.1 i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  have hsmooth (i : Fin d) :
      UnitAddTorus.IsSmoothPeriodicTorus d (2 * Real.pi) (fun z ↦ dtFluct z i) := by
    rw [UnitAddTorus.isSmoothPeriodicTorus_iff]
    have hsm := (UnitAddTorus.isSmoothPeriodicTorus_iff _ _ _).1 (hdt_sm i)
    exact hsm.sub contDiff_const
  smoothPeriodicDivFreeToV d dtFluct hsmooth
    (fun z ↦ by
      have hd := smoothPeriodicDiv_dtSlice hφ t z
      rw [UnitAddTorus.smoothPeriodicDiv_apply] at hd ⊢
      simpa only [dtFluct, scaledTorusPartDeriv_sub_const] using hd)
    (fun i ↦ integral_sub_volume_mean Real.two_pi_pos.le
      ((hdt_sm i).continuous Real.two_pi_pos.ne'))

private theorem fluctDtSliceV_toL2_comp_ae_eq {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (i : Fin d) :
    (((hφ.fluctDtSliceV t).toL2.comp i :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) :
      UnitAddTorus (Fin d) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)]
      fun z ↦ IsSmoothDivFreeTestField.dtSlice φ t z i -
        ∫ w, IsSmoothDivFreeTestField.dtSlice φ t w i := by
  dsimp only [IsSmoothDivFreeTestField.fluctDtSliceV]
  exact smoothPeriodicDivFreeToV_toL2_comp_ae_eq d _ _ _ _ i

private theorem integral_eq_zero_of_isPeriodicZeroMean {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d L)} (hu : UnitAddTorus.IsPeriodicZeroMean u) :
    ∫ z, u z ∂(UnitAddTorus.periodicBoxMeasure d L) = 0 := by
  have hcos : UnitAddTorus.torusCosCoeff (u : UnitAddTorus (Fin d) → ℝ) 0 = 0 :=
    (UnitAddTorus.isPeriodicZeroMean_iff u).1 hu
  rw [UnitAddTorus.torusCosCoeff_def, neg_zero, UnitAddTorus.mFourier_zero] at hcos
  have hvol : ∫ z, (u : UnitAddTorus (Fin d) → ℝ) z = 0 := by
    simpa using hcos
  rw [UnitAddTorus.integral_periodicBoxMeasure_real hL, hvol, mul_zero]

private theorem inner_zeroMean_sub_const {d : ℕ} {μ : Measure (UnitAddTorus (Fin d))}
    [IsFiniteMeasure μ] {u : Lp ℝ 2 μ} (hu : ∫ z, u z ∂μ = 0)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : Continuous g) (c : ℝ) :
    ∫ z, u z * (g z - c) ∂μ = ∫ z, u z * g z ∂μ := by
  have hint_u : Integrable (fun z ↦ u z) μ := (Lp.memLp u).integrable one_le_two
  have hbdd : Integrable (fun z ↦ u z * g z) μ :=
    ((hg.memLp_of_hasCompactSupport (.of_compactSpace _) : MemLp g 2 μ).integrable_mul
      (Lp.memLp u)).congr (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
  have hsub : (fun z ↦ u z * (g z - c)) = fun z ↦ u z * g z - c * u z := by
    ext z; ring
  rw [hsub, integral_sub hbdd (hint_u.const_mul c), integral_const_mul, hu, mul_zero, sub_zero]

/-- Testing against `fluctDtSliceV` equals the literal time-derivative pairing. -/
theorem IsSmoothDivFreeTestField.inner_fluctDtSliceV_eq {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (u : V d) (t : ℝ) :
    ⟪u.toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ =
      ∑ i : Fin d, ∫ z, (u.toL2.comp i : UnitAddTorus (Fin d) → ℝ) z *
        deriv (fun r ↦ φ r z i) t ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) := by
  rw [UnitAddTorus.PeriodicSolenoidalL2.inner_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def]
  have hae := fluctDtSliceV_toL2_comp_ae_eq hφ t i
  have hint_eq : ∫ z, ⟪(u.toL2.comp i : UnitAddTorus (Fin d) → ℝ) z,
      ((hφ.fluctDtSliceV t).toL2.comp i : UnitAddTorus (Fin d) → ℝ) z⟫_ℝ
      ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) =
      ∫ z, (u.toL2.comp i : UnitAddTorus (Fin d) → ℝ) z *
        (IsSmoothDivFreeTestField.dtSlice φ t z i -
          ∫ w, IsSmoothDivFreeTestField.dtSlice φ t w i)
        ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) := by
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    dsimp only; rw [hz]; simp [RCLike.inner_apply, mul_comm]
  rw [hint_eq]
  have hdt_cont : Continuous (fun z ↦ IsSmoothDivFreeTestField.dtSlice φ t z i) := by
    refine TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift ?_
    refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
    rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
      UnitAddTorus.isSmoothPeriodicTorus_iff]
    have hdt : (fun x : Fin d → ℝ ↦ IsSmoothDivFreeTestField.dtSlice φ t
          (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) i) =
        fun x ↦ fderiv ℝ (fun p : ℝ × (Fin d → ℝ) ↦
          φ p.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) p.2) i) (t, x) (1, 0) :=
      funext fun x ↦ dtSlice_toScaledTorus_eq hφ t x i
    rw [hdt]
    exact (((hφ.1 i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  have hu0 : UnitAddTorus.IsPeriodicZeroMean (u.toL2.comp i) := by
    rw [UnitAddTorus.PeriodicSolenoidalL2.comp_def]
    exact ((UnitAddTorus.isPeriodicDivFree_iff d _).1
      ((UnitAddTorus.mem_periodicSolenoidalL2Submodule_iff _).1 u.toL2.2)).1 i
  have hint0 := integral_eq_zero_of_isPeriodicZeroMean Real.two_pi_pos.le hu0
  simpa only [IsSmoothDivFreeTestField.dtSlice] using inner_zeroMean_sub_const hint0 hdt_cont _

/-- Testing `u₀ : H d` against `fluctSliceV t` equals the literal pairing with `φ t`. -/
theorem IsSmoothDivFreeTestField.inner_fluctSliceV_L2_eq {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (u₀ : H d) (t : ℝ) :
    ⟪u₀, (hφ.fluctSliceV t).toL2⟫_ℝ =
      ∑ i : Fin d, ∫ z, (u₀.comp i : UnitAddTorus (Fin d) → ℝ) z *
        φ t z i ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) := by
  rw [UnitAddTorus.PeriodicSolenoidalL2.inner_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def]
  have hae := fluctSliceV_toL2_comp_ae_eq hφ t i
  have hint_eq : ∫ z, ⟪(u₀.comp i : UnitAddTorus (Fin d) → ℝ) z,
      ((hφ.fluctSliceV t).toL2.comp i : UnitAddTorus (Fin d) → ℝ) z⟫_ℝ
      ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) =
      ∫ z, (u₀.comp i : UnitAddTorus (Fin d) → ℝ) z * (φ t z i - ∫ w, φ t w i)
        ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) := by
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    dsimp only; rw [hz]
    simp [RCLike.inner_apply, mul_comm, IsSmoothDivFreeTestField.fluctSlice]
  rw [hint_eq]
  have hu0 : UnitAddTorus.IsPeriodicZeroMean (u₀.comp i) := by
    rw [UnitAddTorus.PeriodicSolenoidalL2.comp_def]
    exact ((UnitAddTorus.isPeriodicDivFree_iff d _).1
      ((UnitAddTorus.mem_periodicSolenoidalL2Submodule_iff _).1 u₀.2)).1 i
  exact inner_zeroMean_sub_const
    (integral_eq_zero_of_isPeriodicZeroMean Real.two_pi_pos.le hu0)
    ((isSmoothPeriodicTorus_slice hφ t i).continuous Real.two_pi_pos.ne') _

/-- Vanishing of `φ` at time `t` implies `hφ.fluctSliceV t = 0`. -/
theorem IsSmoothDivFreeTestField.fluctSliceV_eq_zero_of_forall {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    {t : ℝ} (ht : ∀ z, φ t z = 0) :
    hφ.fluctSliceV t = 0 := by
  refine UnitAddTorus.PeriodicSolenoidalH1.toL2_injective ?_
  refine UnitAddTorus.PeriodicSolenoidalL2.ext_comp fun i ↦ ?_
  rw [map_zero, UnitAddTorus.PeriodicSolenoidalL2.comp_zero]
  have hae := fluctSliceV_toL2_comp_ae_eq hφ t i
  refine Lp.ext (Filter.EventuallyEq.trans hae ?_)
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero (ℝ) 2 _).symm
  exact ae_of_all (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) fun z ↦ by
    simp [IsSmoothDivFreeTestField.fluctSlice, ht]

private theorem sum_integral_comp_mul_partDeriv_eq_zero {d : ℕ} (u : V d) (j : Fin d) :
    ∑ i : Fin d, ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
      (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z
      ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) = 0 := by
  have hpi := Real.two_pi_pos
  have hpd (i : Fin d) (g : UnitAddTorus.PeriodicSobolev d (2 * Real.pi) 1) :
      UnitAddTorus.periodicPartialDerivL2 d (2 * Real.pi) i g =
        UnitAddTorus.periodicPartDeriv i g := by
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic hpi (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [UnitAddTorus.torusCosCoeff_periodicPartialDerivL2,
        UnitAddTorus.torusCosCoeff_periodicPartDeriv]; ring
    · rw [UnitAddTorus.torusSinCoeff_periodicPartialDerivL2,
        UnitAddTorus.torusSinCoeff_periodicPartDeriv]
  have hdiv : ∑ i : Fin d, UnitAddTorus.periodicPartDeriv i (u.comp i) = 0 := by
    have hdiv_mem := (UnitAddTorus.isPeriodicDivFree_iff d _).1 u.mem
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic hpi (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [UnitAddTorus.torusCosCoeff_zero_periodic hpi]
      have hsc : ∀ s : Finset (Fin d), UnitAddTorus.torusCosCoeff
          ((∑ i ∈ s, UnitAddTorus.periodicPartDeriv i (u.comp i) :
            Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) :
            UnitAddTorus (Fin d) → ℝ) k =
          ∑ i ∈ s, UnitAddTorus.torusCosCoeff (UnitAddTorus.periodicPartDeriv i (u.comp i)) k :=
        fun s ↦ Finset.induction_on s (UnitAddTorus.torusCosCoeff_zero_periodic hpi k)
          fun a s ha ih ↦ by
            rw [Finset.sum_insert ha, Finset.sum_insert ha,
              UnitAddTorus.torusCosCoeff_add_periodic hpi, ih]
      rw [hsc Finset.univ]
      simp_rw [UnitAddTorus.torusCosCoeff_periodicPartDeriv]
      have hsin := (hdiv_mem.2 k).2
      simp only [UnitAddTorus.periodicVecSobolevToL2_apply,
        UnitAddTorus.PeriodicSobolev.toL2_apply] at hsin
      calc ∑ i : Fin d, -(2 * Real.pi * (k i : ℝ) / (2 * Real.pi)) *
            UnitAddTorus.torusSinCoeff (u.comp i).val k
          = -(∑ i : Fin d, (k i : ℝ) * UnitAddTorus.torusSinCoeff (u.val.ofLp i).val k) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
              UnitAddTorus.PeriodicSolenoidalH1.comp_def]
            ring
        _ = 0 := by rw [hsin, neg_zero]
    · rw [UnitAddTorus.torusSinCoeff_zero_periodic hpi]
      have hsc : ∀ s : Finset (Fin d), UnitAddTorus.torusSinCoeff
          ((∑ i ∈ s, UnitAddTorus.periodicPartDeriv i (u.comp i) :
            Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) :
            UnitAddTorus (Fin d) → ℝ) k =
          ∑ i ∈ s, UnitAddTorus.torusSinCoeff (UnitAddTorus.periodicPartDeriv i (u.comp i)) k :=
        fun s ↦ Finset.induction_on s (UnitAddTorus.torusSinCoeff_zero_periodic hpi k)
          fun a s ha ih ↦ by
            rw [Finset.sum_insert ha, Finset.sum_insert ha,
              UnitAddTorus.torusSinCoeff_add_periodic hpi, ih]
      rw [hsc Finset.univ]
      simp_rw [UnitAddTorus.torusSinCoeff_periodicPartDeriv]
      have hcos := (hdiv_mem.2 k).1
      simp only [UnitAddTorus.periodicVecSobolevToL2_apply,
        UnitAddTorus.PeriodicSobolev.toL2_apply] at hcos
      calc ∑ i : Fin d, (2 * Real.pi * (k i : ℝ) / (2 * Real.pi)) *
            UnitAddTorus.torusCosCoeff (u.comp i).val k
          = ∑ i : Fin d, (k i : ℝ) * UnitAddTorus.torusCosCoeff (u.val.ofLp i).val k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
              UnitAddTorus.PeriodicSolenoidalH1.comp_def]
        _ = 0 := hcos
  calc ∑ i : Fin d, ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
        (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z
        ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))
      = ∑ i : Fin d, ⟪(u.comp i).val, UnitAddTorus.periodicPartialDerivL2 d (2 * Real.pi) i
          (u.comp j)⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpd i (u.comp j), L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp [RCLike.inner_apply, mul_comm]
    _ = ∑ i : Fin d, -⟪UnitAddTorus.periodicPartialDerivL2 d (2 * Real.pi) i (u.comp i),
          (u.comp j).val⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h := UnitAddTorus.inner_periodicPartialDerivL2_eq_neg i (u.comp i) (u.comp j)
        rw [UnitAddTorus.PeriodicSobolev.toL2_apply,
          UnitAddTorus.PeriodicSobolev.toL2_apply] at h
        linarith [real_inner_comm (u.comp i).val
          (UnitAddTorus.periodicPartialDerivL2 d (2 * Real.pi) i (u.comp j))]
    _ = -⟪∑ i : Fin d, UnitAddTorus.periodicPartDeriv i (u.comp i), (u.comp j).val⟫_ℝ := by
        simp_rw [hpd]
        rw [Finset.sum_neg_distrib, sum_inner]
    _ = 0 := by rw [hdiv, inner_zero_left, neg_zero]

/-- Testing `stokesConvective u u` against `fluctSliceV t` equals the literal convective
pairing with `φ t`. -/
theorem IsSmoothDivFreeTestField.stokesConvective_fluctSliceV_eq {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (u : V d) (t : ℝ) :
    UnitAddTorus.stokesConvective u u (hφ.fluctSliceV t) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ z,
        ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
          φ t z j ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) := by
  rw [UnitAddTorus.stokesConvective_def]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let μ := UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)
  let c := ∫ w, φ t w j
  have hc_cont := (isSmoothPeriodicTorus_slice hφ t j).continuous Real.two_pi_pos.ne'
  have hint_prod (i : Fin d) : Integrable (fun z ↦
      ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
        (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z) μ :=
    ((Lp.memLp (UnitAddTorus.periodicPartDeriv i (u.comp j))).integrable_mul
      (Lp.memLp (u.comp i).val)).congr (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
  have hint_phi (i : Fin d) : Integrable (fun z ↦
      ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
        (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
        φ t z j) μ := by
    have hbdd : ∃ C, ∀ z, ‖φ t z j‖ ≤ C := by
      rcases IsCompact.exists_bound_of_continuousOn isCompact_univ hc_cont.continuousOn with
        ⟨C, hC⟩
      exact ⟨C, fun z ↦ hC z (mem_univ z)⟩
    rcases hbdd with ⟨C, hC⟩
    exact (hint_prod i).bdd_mul hc_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hC) |>.congr
      (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
  have hterm (i : Fin d) : ∫ z,
      ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
        (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
        (((hφ.fluctSliceV t).comp j).val : UnitAddTorus (Fin d) → ℝ) z ∂μ =
      (∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
        (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
        φ t z j ∂μ) -
      c * ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
        (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z ∂μ := by
    have hae := fluctSliceV_comp_val_ae_eq hφ t j
    calc ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
          (((hφ.fluctSliceV t).comp j).val : UnitAddTorus (Fin d) → ℝ) z ∂μ
        = ∫ z, (((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
            (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
            φ t z j -
            c * (((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
              (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z)) ∂μ := by
          refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
          dsimp only; rw [hz]; simp only [IsSmoothDivFreeTestField.fluctSlice, c]; ring
      _ = _ := by
          rw [integral_sub (hint_phi i) ((hint_prod i).const_mul c), integral_const_mul]
  calc ∑ i : Fin d, ∫ z,
        ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
          (((hφ.fluctSliceV t).comp j).val : UnitAddTorus (Fin d) → ℝ) z ∂μ
      = ∑ i : Fin d, ((∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
          φ t z j ∂μ) -
        c * ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z ∂μ) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : Fin d, ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
          φ t z j ∂μ) -
        c * ∑ i : Fin d, ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z ∂μ := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ i : Fin d, ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i (u.comp j) : UnitAddTorus (Fin d) → ℝ) z *
          φ t z j ∂μ := by
        rw [sum_integral_comp_mul_partDeriv_eq_zero u j, mul_zero, sub_zero]

/-- Testing `⟪u, fluctSliceV t⟫_ℝ` in `V d` equals the literal gradient pairing `∇u : ∇φ`. -/
theorem IsSmoothDivFreeTestField.inner_fluctSliceV_eq {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (u : V d) (t : ℝ) :
    ⟪u, hφ.fluctSliceV t⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, ∫ z,
        (UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin d) → ℝ) z *
          UnitAddTorus.scaledTorusPartDeriv d (2 * Real.pi) (fun w ↦ φ t w i) j z
          ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) := by
  rw [UnitAddTorus.PeriodicSolenoidalH1.inner_eq_periodicVecGradInner,
    UnitAddTorus.periodicVecGradInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← UnitAddTorus.sum_inner_periodicPartialDerivL2_eq_periodicGradInner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpd (g : UnitAddTorus.PeriodicSobolev d (2 * Real.pi) 1) :
      UnitAddTorus.periodicPartialDerivL2 d (2 * Real.pi) j g =
        UnitAddTorus.periodicPartDeriv j g := by
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [UnitAddTorus.torusCosCoeff_periodicPartialDerivL2,
        UnitAddTorus.torusCosCoeff_periodicPartDeriv]; ring
    · rw [UnitAddTorus.torusSinCoeff_periodicPartialDerivL2,
        UnitAddTorus.torusSinCoeff_periodicPartDeriv]
  rw [hpd, hpd, L2.inner_def]
  have hcd : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun w ↦ hφ.fluctSlice t w i) := by
    refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
    rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
      UnitAddTorus.isSmoothPeriodicTorus_iff]
    have hsm := (UnitAddTorus.isSmoothPeriodicTorus_iff _ _ _).1
      (isSmoothPeriodicTorus_slice hφ t i)
    exact hsm.sub contDiff_const
  have hae := UnitAddTorus.periodicPartDeriv_ae_eq_scaledTorusPartDeriv hcd
    ((hφ.fluctSliceV t).comp i) (fluctSliceV_comp_val_ae_eq hφ t i) j
  refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
  dsimp only
  simp only [← UnitAddTorus.PeriodicSolenoidalH1.comp_def]
  rw [hz]
  simp only [RCLike.inner_apply, conj_trivial, IsSmoothDivFreeTestField.fluctSlice,
    scaledTorusPartDeriv_sub_const, mul_comm]

/-- Weak incompressible Navier-Stokes equations (Definition 2.2, eq. (3)):
$u \in L^2(0, T; V) \cap L^\infty(0, T; H)$ satisfies the distributional weak identity against
every smooth divergence-free test field $\varphi \in C_c^\infty(\mathbb{T}^d \times [0, T))$. -/
def IsWeakNS (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) : Prop :=
  MemLp u 2 (timeMeasure T) ∧
  MemLp (fun t ↦ (u t).toL2) ∞ (timeMeasure T) ∧
  ∀ φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ, IsSmoothDivFreeTestField d T φ →
    -(∫ t in (0 : ℝ)..T, ∑ i : Fin d,
        ∫ z, ((u t).toL2.comp i : UnitAddTorus (Fin d) → ℝ) z *
          deriv (fun r ↦ φ r z i) t ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) +
    (∫ t in (0 : ℝ)..T, ∑ i : Fin d, ∑ j : Fin d,
        ∫ z, (((u t).comp i).val : UnitAddTorus (Fin d) → ℝ) z *
          (UnitAddTorus.periodicPartDeriv i ((u t).comp j) : UnitAddTorus (Fin d) → ℝ) z *
          φ t z j ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) +
    ν * (∫ t in (0 : ℝ)..T, ∑ i : Fin d, ∑ j : Fin d,
        ∫ z, (UnitAddTorus.periodicPartDeriv j ((u t).comp i) : UnitAddTorus (Fin d) → ℝ) z *
          UnitAddTorus.scaledTorusPartDeriv d (2 * Real.pi) (fun w ↦ φ t w i) j z
          ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) =
    ∑ i : Fin d, ∫ z, (u₀.comp i : UnitAddTorus (Fin d) → ℝ) z *
      φ 0 z i ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))

/-- Definitional unfolding of `IsWeakNS`. -/
theorem isWeakNS_def (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) :
    IsWeakNS d ν T u₀ u ↔
      MemLp u 2 (timeMeasure T) ∧
      MemLp (fun t ↦ (u t).toL2) ∞ (timeMeasure T) ∧
      ∀ φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ, IsSmoothDivFreeTestField d T φ →
        -(∫ t in (0 : ℝ)..T, ∑ i : Fin d,
            ∫ z, ((u t).toL2.comp i : UnitAddTorus (Fin d) → ℝ) z *
              deriv (fun r ↦ φ r z i) t ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) +
        (∫ t in (0 : ℝ)..T, ∑ i : Fin d, ∑ j : Fin d,
            ∫ z, (((u t).comp i).val : UnitAddTorus (Fin d) → ℝ) z *
              (UnitAddTorus.periodicPartDeriv i ((u t).comp j) : UnitAddTorus (Fin d) → ℝ) z *
              φ t z j ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) +
        ν * (∫ t in (0 : ℝ)..T, ∑ i : Fin d, ∑ j : Fin d,
            ∫ z, (UnitAddTorus.periodicPartDeriv j ((u t).comp i) : UnitAddTorus (Fin d) → ℝ) z *
              UnitAddTorus.scaledTorusPartDeriv d (2 * Real.pi) (fun w ↦ φ t w i) j z
              ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) =
        ∑ i : Fin d, ∫ z, (u₀.comp i : UnitAddTorus (Fin d) → ℝ) z *
          φ 0 z i ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) := by
  rfl

/-- Hilbert-space Stokes-convective formulation of `IsWeakNS`. -/
theorem isWeakNS_iff_stokesForm (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) :
    IsWeakNS d ν T u₀ u ↔
      MemLp u 2 (timeMeasure T) ∧
      MemLp (fun t ↦ (u t).toL2) ∞ (timeMeasure T) ∧
      ∀ (φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
        (hφ : IsSmoothDivFreeTestField d T φ),
        -(∫ t in (0 : ℝ)..T, ⟪(u t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, UnitAddTorus.stokesConvective (u t) (u t) (hφ.fluctSliceV t)) +
        ν * (∫ t in (0 : ℝ)..T, ⟪u t, hφ.fluctSliceV t⟫_ℝ) =
        ⟪u₀, (hφ.fluctSliceV 0).toL2⟫_ℝ := by
  simp only [isWeakNS_def, and_congr_right_iff]
  intro _ _
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hEq := h φ hφ
    simp_rw [← hφ.inner_fluctDtSliceV_eq (u _), ← hφ.stokesConvective_fluctSliceV_eq (u _),
      ← hφ.inner_fluctSliceV_eq (u _), ← hφ.inner_fluctSliceV_L2_eq u₀ 0] at hEq
    exact hEq
  · have hEq := h φ hφ
    simp_rw [hφ.inner_fluctDtSliceV_eq (u _), hφ.stokesConvective_fluctSliceV_eq (u _),
      hφ.inner_fluctSliceV_eq (u _), hφ.inner_fluctSliceV_L2_eq u₀ 0] at hEq
    exact hEq

/-- Literal energy inequality printed in `lop83.tex:612` (eq. (4)) with upper time limit `T`. -/
def IsEnergyInequalityLiteral (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    (1 / 2 : ℝ) * ‖(u t).toL2‖ ^ 2 + ν * ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2

/-- Definitional unfolding of `IsEnergyInequalityLiteral`. -/
theorem isEnergyInequalityLiteral_def (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) :
    IsEnergyInequalityLiteral d ν T u₀ u ↔
      ∀ t ∈ Set.Icc 0 T,
        (1 / 2 : ℝ) * ‖(u t).toL2‖ ^ 2 + ν * ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
  rfl

/-- Repaired Leray-Hopf energy inequality on `[0, T]` with upper time limit `t`. -/
def IsEnergyInequality (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    (1 / 2 : ℝ) * ‖(u t).toL2‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2

/-- Definitional unfolding of `IsEnergyInequality`. -/
theorem isEnergyInequality_def (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) :
    IsEnergyInequality d ν T u₀ u ↔
      ∀ t ∈ Set.Icc 0 T,
        (1 / 2 : ℝ) * ‖(u t).toL2‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
  rfl

/-- Repaired Leray-Hopf weak solution of the incompressible Navier-Stokes equations (Def. 2.2). -/
def IsLerayHopfWeakSol (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) : Prop :=
  IsWeakNS d ν T u₀ u ∧ IsEnergyInequality d ν T u₀ u

/-- Definitional unfolding of `IsLerayHopfWeakSol`. -/
theorem isLerayHopfWeakSol_def (d : ℕ) (ν T : ℝ) (u₀ : H d) (u : ℝ → V d) :
    IsLerayHopfWeakSol d ν T u₀ u ↔
      IsWeakNS d ν T u₀ u ∧ IsEnergyInequality d ν T u₀ u := by
  rfl

end WeakSolutions

end Papers.arxiv_2306_10685
