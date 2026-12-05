module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00824.MBEEnergy

import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Concrete Molecular Beam Epitaxy Variational Derivatives, Chemical Potentials, and Monotonicity

This module constructs the concrete parameter-free $L^2$ nonlinear variational derivatives
$f_{M,\mathrm{slope}}(\nabla\phi)$ and $f_{M,\mathrm{noSlope}}(\nabla\phi)$ on
`UnitAddTorus.PeriodicSobolev d L 4` ($d \le 3$) and proves their pointwise PDE formulas, weak
gradient integration-by-parts identities, zero spatial mean, Fréchet Riesz differentiability of
`mbeFreeEnergy`, continuous $L^2$ energy dissipation laws, and global one-sided monotonicity bounds
from Section 3.1 of Dianming Hou, Lili Ju, and Zhonghua Qiao, *Energy-Dissipative Spectral
Renormalization Exponential Integrator Method for Gradient Flow Problems* (`arXiv:2310.00824`,
`ETD-TDSR.tex`, lines 463--488).

## Main declarations

* **Concrete variational derivatives on `PeriodicSobolev d L 4` ($d \le 3$)**:
  `mbeSlopeVarDerivL2`, `coeFn_mbeSlopeVarDerivL2`, `mbeSlopeVarDerivL2_const`,
  `inner_mbeSlopeVarDerivL2_toL2`, `periodicMean_mbeSlopeVarDerivL2`,
  `mbeNoSlopeVarDerivL2`, `coeFn_mbeNoSlopeVarDerivL2`, `mbeNoSlopeVarDerivL2_const`,
  `inner_mbeNoSlopeVarDerivL2_toL2`, `periodicMean_mbeNoSlopeVarDerivL2`.
* **Chemical potentials, Fréchet Riesz derivatives, dissipation, and one-sided monotonicity**:
  `mbeChemicalPotentialL2`, `mbeSlopeChemPotL2`, `mbeNoSlopeChemPotL2`,
  `inner_mbeSlopeChemPotL2_toL2`, `inner_mbeNoSlopeChemPotL2_toL2`,
  `integrable_inner_flux_periodicGradVec`, `hasFDerivAt_mbeSlopeFreeEnergy`,
  `hasFDerivAt_mbeNoSlopeFreeEnergy`, `mbe_hasDerivAt_slopeFreeEnergy_of_flow`,
  `mbe_hasDerivAt_noSlopeFreeEnergy_of_flow`, `mbeSlopeChemPotL2_oneSidedLipschitz`,
  `mbeNoSlopeChemPotL2_oneSidedLipschitz`.

## Source correspondence

* `ETD-TDSR.tex`:
  * Section 3.1, `\label{prob12-1}` (lines 463--486):
    `mbeSlopeVarDerivL2`, `mbeNoSlopeVarDerivL2`, `mbeChemicalPotentialL2`,
    `mbeSlopeChemPotL2`, `mbeNoSlopeChemPotL2`, `inner_mbeSlopeVarDerivL2_toL2`,
    `inner_mbeNoSlopeVarDerivL2_toL2`, `hasFDerivAt_mbeSlopeFreeEnergy`,
    `hasFDerivAt_mbeNoSlopeFreeEnergy`, `mbe_hasDerivAt_slopeFreeEnergy_of_flow`,
    `mbe_hasDerivAt_noSlopeFreeEnergy_of_flow`, `mbeSlopeChemPotL2_oneSidedLipschitz`,
    `mbeNoSlopeChemPotL2_oneSidedLipschitz`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_00824

open Asymptotics Filter MeasureTheory Metric NumericalAnalysis Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Concrete MBE Variational Derivatives on `PeriodicSobolev d L 4` ($d \le 3$) -/

section ConcreteVariationalDerivatives

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

private theorem cont_eq_of_ae_volume {f g : C(UnitAddTorus (Fin d), ℝ)}
    (h : (f : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] g) : f = g := by
  have : (volume : Measure (UnitAddTorus (Fin d))).IsOpenPosMeasure := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  ext x; by_contra hne
  exact ((isOpen_ne_fun f.continuous g.continuous).measure_pos volume ⟨x, hne⟩).ne' h

private def contRepCLM (hd : d ≤ 3) : PeriodicSobolev d L 2 →L[ℝ] C(UnitAddTorus (Fin d), ℝ) :=
  let hEmb :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_continuous_rep_and_sup_bound
      (m := 2) (by omega) L
  let f : PeriodicSobolev d L 2 → C(UnitAddTorus (Fin d), ℝ) :=
    fun u ↦ (hEmb.choose_spec.2 u).choose
  have hf_ae : ∀ u, (u.val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] f u :=
    fun u ↦ (hEmb.choose_spec.2 u).choose_spec.1
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ cont_eq_of_ae_volume <| (ae_periodicBoxMeasure_iff hL.out).1 <| by
        filter_upwards [hf_ae (u + v), hf_ae u, hf_ae v,
          PeriodicSobolev.val_add u v ▸ Lp.coeFn_add u.val v.val] with x h1 h2 h3 h4
        dsimp only [ContinuousMap.coe_add, Pi.add_apply] at *; linarith
      map_smul' := fun r u ↦ cont_eq_of_ae_volume <| (ae_periodicBoxMeasure_iff hL.out).1 <| by
        filter_upwards [hf_ae (r • u), hf_ae u,
          PeriodicSobolev.val_smul r u ▸ Lp.coeFn_smul r u.val] with x h1 h2 h3
        dsimp only [RingHom.id_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] at *
        rw [← h1, h3, h2] }
    hEmb.choose fun u ↦ (ContinuousMap.norm_le _
      (mul_nonneg hEmb.choose_spec.1.le (norm_nonneg u))).2 fun x ↦ by
      rw [Real.norm_eq_abs]; exact (hEmb.choose_spec.2 u).choose_spec.2 x

private theorem coeFn_contRepCLM (hd : d ≤ 3) (u : PeriodicSobolev d L 2) :
    (u.val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] contRepCLM hd u :=
  ((PaperLib.UnitAddTorus.PeriodicSobolev.exists_continuous_rep_and_sup_bound
    (m := 2) (by omega) L).choose_spec.2 u).choose_spec.1

omit hL in
private theorem contMemLp (g : C(UnitAddTorus (Fin d), ℝ)) : MemLp g 2 (periodicBoxMeasure d L) :=
  g.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)

omit hL in
private theorem contIntegrable (g : C(UnitAddTorus (Fin d), ℝ)) :
    Integrable g (periodicBoxMeasure d L) :=
  g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private def contToL2 : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  let m : C(UnitAddTorus (Fin d), ℝ) → Lp ℝ 2 (periodicBoxMeasure d L) :=
    fun g ↦ (contMemLp g).toLp g
  LinearMap.mkContinuous
    { toFun := m
      map_add' := fun f g ↦ Lp.ext_iff.2 <| by
        filter_upwards [(contMemLp (d := d) (L := L) f).coeFn_toLp,
          (contMemLp (d := d) (L := L) g).coeFn_toLp,
          (contMemLp (d := d) (L := L) (f + g)).coeFn_toLp,
          Lp.coeFn_add (m f) (m g)] with x hf hg hfg hadd
        dsimp only [m] at hadd ⊢; rw [hadd, Pi.add_apply, hf, hg]; exact hfg
      map_smul' := fun r f ↦ Lp.ext_iff.2 <| by
        filter_upwards [(contMemLp (d := d) (L := L) f).coeFn_toLp,
          (contMemLp (d := d) (L := L) (r • f)).coeFn_toLp,
          Lp.coeFn_smul r (m f)] with x hf hrf hsmul
        dsimp only [m, RingHom.id_apply] at hsmul ⊢; rw [hsmul, Pi.smul_apply, smul_eq_mul, hf]
        exact hrf }
    (Real.sqrt (L ^ d)) fun g ↦ by
      change ‖m g‖ ≤ Real.sqrt (L ^ d) * ‖g‖
      have hsq : ‖m g‖ ^ 2 ≤ (Real.sqrt (L ^ d) * ‖g‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow,
          Real.sq_sqrt (pow_nonneg hL.out.le d),
          integral_congr_ae ((contMemLp (d := d) (L := L) g).coeFn_toLp.mono fun x hx ↦ by
            simp only [RCLike.inner_apply, conj_trivial]; exact congr_arg (fun y ↦ y * y) hx)]
        calc ∫ x, g x * g x ∂(periodicBoxMeasure d L)
            ≤ ∫ _x : UnitAddTorus (Fin d), ‖g‖ ^ 2 ∂(periodicBoxMeasure d L) :=
              integral_mono (contIntegrable (g * g)) (integrable_const _) fun x ↦ by
                have := ContinuousMap.norm_coe_le_norm g x; rw [Real.norm_eq_abs] at this
                nlinarith [abs_nonneg (g x), norm_nonneg g, sq_abs (g x)]
          _ = L ^ d * ‖g‖ ^ 2 := by
              rw [integral_const, periodicBoxMeasure_real_univ d hL.out.le, smul_eq_mul]
      nlinarith [norm_nonneg (m g), mul_nonneg (Real.sqrt_nonneg (L ^ d)) (norm_nonneg g)]

private theorem coeFn_contToL2 (g : C(UnitAddTorus (Fin d), ℝ)) :
    (contToL2 (d := d) (L := L) g : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] g :=
  (contMemLp g).coeFn_toLp

private noncomputable def noSlopeAlpha (s : ℝ) : ℝ := -(1 + max s 0)⁻¹

private noncomputable def noSlopeAlphaDeriv (s : ℝ) : ℝ := ((1 + max s 0) ^ 2)⁻¹

private theorem continuous_noSlopeAlpha : Continuous noSlopeAlpha := by
  have hpos : ∀ s : ℝ, 1 + max s 0 ≠ 0 := fun s ↦ by linarith [le_max_right s 0]
  unfold noSlopeAlpha; fun_prop (disch := assumption)

private theorem continuous_noSlopeAlphaDeriv : Continuous noSlopeAlphaDeriv := by
  have hpos : ∀ s : ℝ, (1 + max s 0) ^ 2 ≠ 0 :=
    fun s ↦ pow_ne_zero 2 (by linarith [le_max_right s 0])
  unfold noSlopeAlphaDeriv; fun_prop (disch := assumption)

private theorem hasDerivAt_noSlopeAlpha_comp_nonneg {f : ℝ → ℝ} {f' : ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t ↦ noSlopeAlpha (f t)) (noSlopeAlphaDeriv (f 0) * f') 0 := by
  have heq : (fun t ↦ noSlopeAlpha (f t)) = fun t ↦ -(1 + f t)⁻¹ :=
    funext fun t ↦ by simp [noSlopeAlpha, max_eq_left (hf_nn t)]
  have hpos : 1 + f 0 ≠ 0 := by linarith [hf_nn 0]
  rw [heq, noSlopeAlphaDeriv, max_eq_left (hf_nn 0)]
  exact ((hf.const_add 1).inv hpos).neg.congr_deriv (by field_simp [hpos])

private def mbeRadialVarDerivCont (hd : d ≤ 3) (α α' : ℝ → ℝ) (hα : Continuous α)
    (hα' : Continuous α') (φ : PeriodicSobolev d L 4) : C(UnitAddTorus (Fin d), ℝ) :=
  let p : Fin d → C(UnitAddTorus (Fin d), ℝ) := fun i ↦
    contRepCLM hd (periodicPartialDerivL d L 2 i (PeriodicSobolev.toLower (by omega) φ))
  let H : Fin d → Fin d → C(UnitAddTorus (Fin d), ℝ) := fun i j ↦
    contRepCLM hd (periodicHessianEntry d L i j φ)
  let lap : C(UnitAddTorus (Fin d), ℝ) := contRepCLM hd (periodicLaplacianL d L 2 φ)
  ⟨fun x ↦ -(α (∑ i : Fin d, (p i x) ^ 2)) * lap x -
    2 * α' (∑ i : Fin d, (p i x) ^ 2) * ∑ i : Fin d, ∑ j : Fin d, p i x * p j x * H i j x,
    by fun_prop⟩

/-- Concrete parameter-free slope-selection nonlinear variational derivative
$f_{M,\mathrm{slope}}(\nabla\phi) = -\nabla \cdot ((|\nabla\phi|^2 - 1)\nabla\phi) \in
L^2([0, L]^d)$ for $\phi \in H^4_{\mathrm{per}}([0, L]^d)$ ($d \le 3$). -/
def mbeSlopeVarDerivL2 (hd : d ≤ 3) (φ : PeriodicSobolev d L 4) :
    Lp ℝ 2 (periodicBoxMeasure d L) :=
  contToL2 (mbeRadialVarDerivCont hd (fun s ↦ s - 1) (fun _ ↦ 1) (by fun_prop) (by fun_prop) φ)

/-- Concrete parameter-free without-slope-selection nonlinear variational derivative
$f_{M,\mathrm{noSlope}}(\nabla\phi) = \nabla \cdot \bigl(\frac{\nabla\phi}{1 + |\nabla\phi|^2}\bigr)
\in L^2([0, L]^d)$ for $\phi \in H^4_{\mathrm{per}}([0, L]^d)$ ($d \le 3$). -/
def mbeNoSlopeVarDerivL2 (hd : d ≤ 3) (φ : PeriodicSobolev d L 4) :
    Lp ℝ 2 (periodicBoxMeasure d L) :=
  contToL2 (mbeRadialVarDerivCont hd noSlopeAlpha noSlopeAlphaDeriv
    continuous_noSlopeAlpha continuous_noSlopeAlphaDeriv φ)

private theorem mbe_partialDeriv_ae_cont (hd : d ≤ 3) (φ : PeriodicSobolev d L 4) (i : Fin d) :
    ((periodicPartialDerivL d L 0 i (PeriodicSobolev.toLower (by omega) φ)).val :
        UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      contRepCLM hd (periodicPartialDerivL d L 2 i (PeriodicSobolev.toLower (by omega) φ)) := by
  have heq : (periodicPartialDerivL d L 0 i (PeriodicSobolev.toLower (by omega) φ)).val =
      (periodicPartialDerivL d L 2 i (PeriodicSobolev.toLower (by omega) φ)).val := by
    rw [← PeriodicSobolev.val_toLower (m₁ := 0) (m₂ := 2) (by omega),
      ← periodicPartialDerivL_toLower (Nat.zero_le 2) i, PeriodicSobolev.toLower_toLower]
  rw [heq]; exact coeFn_contRepCLM hd _

private theorem mbe_laplacian_ae_cont (hd : d ≤ 3) (φ : PeriodicSobolev d L 4) :
    ((periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ)).val :
        UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      contRepCLM hd (periodicLaplacianL d L 2 φ) := by
  have heq : (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ)).val =
      (periodicLaplacianL d L 2 φ).val :=
    eq_of_torusCoeff_eq_periodic hL.out (fun _ ↦ by simp) (fun _ ↦ by simp)
  rw [heq]; exact coeFn_contRepCLM hd _

private theorem coeFn_mbeRadialVarDerivL2 (hd : d ≤ 3) {α α' : ℝ → ℝ}
    (hα : Continuous α) (hα' : Continuous α') (φ : PeriodicSobolev d L 4) :
    (contToL2 (d := d) (L := L) (mbeRadialVarDerivCont hd α α' hα hα' φ) :
        UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ -(α (‖periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x‖ ^ 2)) *
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ)).val x -
        2 * α' (‖periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x‖ ^ 2) *
          ∑ i : Fin d, ∑ j : Fin d,
            (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x).ofLp i *
              (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x).ofLp j *
              (periodicHessianEntry d L i j φ).val x := by
  filter_upwards [coeFn_contToL2 (d := d) (L := L) (mbeRadialVarDerivCont hd α α' hα hα' φ),
    eventually_all.2 (mbe_partialDeriv_ae_cont hd φ),
    eventually_all.2 fun p : Fin d × Fin d ↦
      coeFn_contRepCLM hd (periodicHessianEntry d L p.1 p.2 φ),
    mbe_laplacian_ae_cont hd φ] with x hx hpx hHx hlapx
  rw [hx, norm_sq_periodicGradVec]; dsimp only [mbeRadialVarDerivCont, ContinuousMap.coe_mk]
  have hsq : (∑ i : Fin d,
      (contRepCLM hd (periodicPartialDerivL d L 2 i (PeriodicSobolev.toLower (by omega) φ)) x) ^
        2) = ∑ i : Fin d, ((periodicPartialDerivL d L 0 i
          (PeriodicSobolev.toLower (by omega) φ)).val x) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← hpx i]
  have hsum2 : (∑ i : Fin d, ∑ j : Fin d,
      contRepCLM hd (periodicPartialDerivL d L 2 i (PeriodicSobolev.toLower (by omega) φ)) x *
        contRepCLM hd (periodicPartialDerivL d L 2 j (PeriodicSobolev.toLower (by omega) φ)) x *
        contRepCLM hd (periodicHessianEntry d L i j φ) x) =
      ∑ i : Fin d, ∑ j : Fin d,
        (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x).ofLp i *
          (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x).ofLp j *
          (periodicHessianEntry d L i j φ).val x :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← hpx i, ← hpx j, ← hHx (i, j)]; rfl
  rw [hsq, ← hlapx, hsum2]

/-- Almost-everywhere explicit PDE evaluation of `mbeSlopeVarDerivL2 hd φ`:
$-(|\nabla\phi|^2 - 1)\Delta\phi - 2\sum_{i, j} (\partial_i\phi)(\partial_j\phi)
(\partial_i\partial_j\phi)$. -/
theorem coeFn_mbeSlopeVarDerivL2 (hd : d ≤ 3) (φ : PeriodicSobolev d L 4) :
    (mbeSlopeVarDerivL2 hd φ : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ -(‖periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x‖ ^ 2 - 1) *
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ)).val x -
        2 * ∑ i : Fin d, ∑ j : Fin d,
          (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x).ofLp i *
            (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x).ofLp j *
            (periodicHessianEntry d L i j φ).val x :=
  (coeFn_mbeRadialVarDerivL2 hd (α := fun s ↦ s - 1) (α' := fun _ ↦ 1) (by fun_prop) (by fun_prop)
    φ).mono fun _ hx ↦ by dsimp only [mbeSlopeVarDerivL2]; rw [hx]; ring

/-- Almost-everywhere explicit PDE evaluation of `mbeNoSlopeVarDerivL2 hd φ`:
$\frac{\Delta\phi}{1 + |\nabla\phi|^2} - \frac{2\sum_{i, j} (\partial_i\phi)(\partial_j\phi)
(\partial_i\partial_j\phi)}{(1 + |\nabla\phi|^2)^2}$. -/
theorem coeFn_mbeNoSlopeVarDerivL2 (hd : d ≤ 3) (φ : PeriodicSobolev d L 4) :
    (mbeNoSlopeVarDerivL2 hd φ : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ)).val x /
          (1 + ‖periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x‖ ^ 2) -
        (2 * ∑ i : Fin d, ∑ j : Fin d,
          (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x).ofLp i *
            (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x).ofLp j *
            (periodicHessianEntry d L i j φ).val x) /
          (1 + ‖periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x‖ ^ 2) ^ 2 :=
  (coeFn_mbeRadialVarDerivL2 hd continuous_noSlopeAlpha continuous_noSlopeAlphaDeriv φ).mono
    fun _ hx ↦ by
      dsimp only [mbeNoSlopeVarDerivL2]; rw [hx]
      simp only [noSlopeAlpha, noSlopeAlphaDeriv, max_eq_left (sq_nonneg _), div_eq_inv_mul]; ring

private lemma periodicLaplacianL_const_two (c : ℝ) :
    periodicLaplacianL d L 2 (periodicConstSobolev d L 4 c) = 0 := by
  rw [← sum_periodicPartialDerivL_self_eq_periodicLaplacianL]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [periodicPartialDerivL_const, map_zero]

/-- `mbeSlopeVarDerivL2` vanishes on spatially constant Sobolev states. -/
@[simp, grind =] theorem mbeSlopeVarDerivL2_const (hd : d ≤ 3) (c : ℝ) :
    mbeSlopeVarDerivL2 hd (periodicConstSobolev d L 4 c) = 0 := by
  have h0 : mbeRadialVarDerivCont hd (fun s ↦ s - 1) (fun _ ↦ 1) (by fun_prop) (by fun_prop)
      (periodicConstSobolev d L 4 c) = 0 := by
    ext x; simp [mbeRadialVarDerivCont, periodicLaplacianL_const_two]
  rw [mbeSlopeVarDerivL2, h0, map_zero]

/-- `mbeNoSlopeVarDerivL2` vanishes on spatially constant Sobolev states. -/
@[simp, grind =] theorem mbeNoSlopeVarDerivL2_const (hd : d ≤ 3) (c : ℝ) :
    mbeNoSlopeVarDerivL2 hd (periodicConstSobolev d L 4 c) = 0 := by
  have h0 : mbeRadialVarDerivCont hd noSlopeAlpha noSlopeAlphaDeriv continuous_noSlopeAlpha
      continuous_noSlopeAlphaDeriv (periodicConstSobolev d L 4 c) = 0 := by
    ext x; simp [mbeRadialVarDerivCont, periodicLaplacianL_const_two]
  rw [mbeNoSlopeVarDerivL2, h0, map_zero]

private def torusCoordShift (L : ℝ) (j : Fin d) (h : ℝ) : UnitAddTorus (Fin d) :=
  fun i ↦ (((if i = j then h / L else 0) : ℝ) : UnitAddCircle)

omit hL in
private theorem torusCoordShift_zero (j : Fin d) : torusCoordShift (d := d) L j 0 = 0 := by
  ext i; simp [torusCoordShift]

omit hL in
private theorem torusCoordShift_neg (j : Fin d) (h : ℝ) :
    torusCoordShift (d := d) L j (-h) = -torusCoordShift L j h := by
  ext i; by_cases hij : i = j <;> simp [torusCoordShift, hij, neg_div]

omit hL in
private theorem torusCoeff_shift_cont (g : C(UnitAddTorus (Fin d), ℝ)) (j : Fin d) (h : ℝ)
    (k : Fin d → ℤ) :
    let θ := h * periodicFreqCoord L j k
    torusCosCoeff (fun z ↦ g (z + torusCoordShift L j h)) k =
        Real.cos θ * torusCosCoeff g k - Real.sin θ * torusSinCoeff g k ∧
      torusSinCoeff (fun z ↦ g (z + torusCoordShift L j h)) k =
        Real.sin θ * torusCosCoeff g k + Real.cos θ * torusSinCoeff g k := by
  intro θ
  have : (volume : Measure (UnitAddTorus (Fin d))).IsAddRightInvariant := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let a := torusCoordShift (d := d) L j h
  have hma : (mFourier (-k) (-a)).re = Real.cos θ ∧ (mFourier (-k) (-a)).im = Real.sin θ := by
    have harg : (2 * ↑Real.pi * Complex.I *
        ∑ i : Fin d, ((-k) i : ℂ) * ((if i = j then (-h) / L else 0 : ℝ) : ℂ)) =
        ((θ : ℝ) : ℂ) * Complex.I := by
      rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp only [↓reduceIte, Pi.neg_apply, Int.cast_neg, θ, periodicFreqCoord_def]
      push_cast; ring
    rw [(torusCoordShift_neg (d := d) (L := L) j h).symm]; unfold torusCoordShift
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply, harg, Complex.exp_mul_I]
    exact ⟨by simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im],
      by simp [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]⟩
  have hsub (z : UnitAddTorus (Fin d)) :
      (mFourier (-k) (z - a)).re = Real.cos θ * (mFourier (-k) z).re -
          Real.sin θ * (mFourier (-k) z).im ∧
        (mFourier (-k) (z - a)).im = Real.sin θ * (mFourier (-k) z).re +
          Real.cos θ * (mFourier (-k) z).im := by
    rw [sub_eq_add_neg, mFourier_apply_add]
    exact ⟨by simp [Complex.mul_re, hma.1, hma.2]; ring,
      by simp [Complex.mul_im, hma.1, hma.2]; ring⟩
  have hint_c : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k) z).re * g z) :=
    ((Complex.continuous_re.comp (mFourier (-k)).continuous).mul
      g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_s : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k) z).im * g z) :=
    ((Complex.continuous_im.comp (mFourier (-k)).continuous).mul
      g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨?_, ?_⟩
  · rw [torusCosCoeff_def, show ∫ z, (mFourier (-k) z).re • g (z + a) =
        ∫ z, (mFourier (-k) (z - a)).re • g z from by
      simpa only [add_sub_cancel_right] using integral_add_right_eq_self (μ := volume)
        (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k) (z - a)).re • g z) a]
    simp_rw [smul_eq_mul, (hsub _).1, sub_mul, mul_assoc]
    rw [integral_sub (hint_c.const_mul _) (hint_s.const_mul _), integral_const_mul,
      integral_const_mul, torusCosCoeff_def, torusSinCoeff_def]; simp only [smul_eq_mul]
  · rw [torusSinCoeff_def, show ∫ z, (mFourier (-k) z).im • g (z + a) =
        ∫ z, (mFourier (-k) (z - a)).im • g z from by
      simpa only [add_sub_cancel_right] using integral_add_right_eq_self (μ := volume)
        (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k) (z - a)).im • g z) a]
    simp_rw [smul_eq_mul, (hsub _).2, add_mul, mul_assoc]
    rw [integral_add (hint_c.const_mul _) (hint_s.const_mul _), integral_const_mul,
      integral_const_mul, torusCosCoeff_def, torusSinCoeff_def]; simp only [smul_eq_mul]

private theorem abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ |t| := by
  simpa only [Real.cos_zero, Real.norm_eq_abs, sub_zero] using
    (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cos) (s := Set.univ)
      (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one x)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)).trans_eq (one_mul _)

private theorem abs_sin_le_abs' (t : ℝ) : |Real.sin t| ≤ |t| := by
  simpa only [Real.sin_zero, Real.norm_eq_abs, sub_zero] using
    (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sin) (s := Set.univ)
      (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)).trans_eq (one_mul _)

private theorem hasDerivAt_contRepCLM_shift (hd : d ≤ 3) (u : PeriodicSobolev d L 3) (j : Fin d)
    (z : UnitAddTorus (Fin d)) :
    HasDerivAt (fun h : ℝ ↦ contRepCLM hd (PeriodicSobolev.toLower (by omega) u)
        (z + torusCoordShift L j h)) (contRepCLM hd (periodicPartialDerivL d L 2 j u) z) 0 := by
  let u₂ := PeriodicSobolev.toLower (m₁ := 2) (by omega) u
  let g := contRepCLM hd u₂; let ξ := periodicFreqCoord L j
  have hg_cos (k : Fin d → ℤ) : torusCosCoeff g k = torusCosCoeff u.val k :=
    (torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_contRepCLM hd u₂))
      k).symm.trans (by rw [PeriodicSobolev.val_toLower])
  have hg_sin (k : Fin d → ℤ) : torusSinCoeff g k = torusSinCoeff u.val k :=
    (torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_contRepCLM hd u₂))
      k).symm.trans (by rw [PeriodicSobolev.val_toLower])
  let uShift : ℝ → PeriodicSobolev d L 2 := fun h ↦
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ Real.cos (h * ξ k) * torusCosCoeff u.val k -
        Real.sin (h * ξ k) * torusSinCoeff u.val k)
      (fun k ↦ Real.sin (h * ξ k) * torusCosCoeff u.val k +
        Real.cos (h * ξ k) * torusSinCoeff u.val k)
      (fun k ↦ by simp [ξ, Real.cos_neg, Real.sin_neg])
      (fun k ↦ by simp [ξ, Real.cos_neg, Real.sin_neg]; ring)
      (((memPeriodicSobolev_iff L 2 u₂.val).1 u₂.mem).of_nonneg_of_le
        (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L 2 k).le (by positivity))
        fun k ↦ le_of_eq <| by
          rw [PeriodicSobolev.val_toLower]
          linear_combination (1 + periodicFreqSq L k) ^ 2 *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) *
            Real.cos_sq_add_sin_sq (h * ξ k))
  have hcont_shift (h : ℝ) :
      contRepCLM hd (uShift h) = ⟨fun x ↦ g (x + torusCoordShift L j h), by fun_prop⟩ := by
    let gs : C(UnitAddTorus (Fin d), ℝ) := ⟨fun x ↦ g (x + torusCoordShift L j h), by fun_prop⟩
    have hgs_eq : (uShift h).val = contToL2 gs := eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ by
        rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_contToL2 gs))]
        exact ((torusCoeff_shift_cont g j h k).1.trans (by rw [hg_cos, hg_sin])).symm) (fun k ↦ by
        rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
          torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_contToL2 gs))]
        exact ((torusCoeff_shift_cont g j h k).2.trans (by rw [hg_cos, hg_sin])).symm)
    exact cont_eq_of_ae_volume ((ae_periodicBoxMeasure_iff hL.out).1
      ((coeFn_contRepCLM hd (uShift h)).symm.trans (hgs_eq ▸ coeFn_contToL2 gs)))
  let f_k : (Fin d → ℤ) → ℝ → ℝ := fun k h ↦ (1 + periodicFreqSq L k) ^ 2 *
    ((((Real.cos (h * ξ k) - 1) / h) ^ 2 + (Real.sin (h * ξ k) / h - ξ k) ^ 2) *
      (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
  have htsum_zero : Tendsto (fun h : ℝ ↦ ∑' k : Fin d → ℤ, f_k k h) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (f := fun h k ↦ f_k k h)
      (g := fun _ ↦ (0 : ℝ)) (((memPeriodicSobolev_iff L 3 u.val).1 u.mem).mul_left 5)
      (fun k ↦ by
        have hc : Tendsto (fun h : ℝ ↦ (Real.cos (h * ξ k) - 1) / h) (𝓝[≠] 0) (𝓝 0) := by
          simpa [slope_def_field, div_eq_inv_mul] using ((Real.hasDerivAt_cos (0 * ξ k)).comp 0
            ((hasDerivAt_id 0).mul_const (ξ k))).tendsto_slope_zero
        have hs : Tendsto (fun h : ℝ ↦ Real.sin (h * ξ k) / h - ξ k) (𝓝[≠] 0) (𝓝 0) := by
          simpa [slope_def_field, div_eq_inv_mul] using (((Real.hasDerivAt_sin (0 * ξ k)).comp 0
            ((hasDerivAt_id 0).mul_const (ξ k))).tendsto_slope_zero).sub_const (ξ k)
        simpa [f_k] using (((hc.pow 2).add (hs.pow 2)).mul_const _).const_mul _)
      (eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun h hh k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f_k]; positivity)]
        have hc_le : |(Real.cos (h * ξ k) - 1) / h| ≤ |ξ k| := by
          rw [abs_div, div_le_iff₀ (abs_pos.2 hh)]
          exact (abs_cos_sub_one_le _).trans_eq (by rw [abs_mul, mul_comm])
        have hs_le : |Real.sin (h * ξ k) / h - ξ k| ≤ 2 * |ξ k| := by
          have hs_div : |Real.sin (h * ξ k) / h| ≤ |ξ k| := by
            rw [abs_div, div_le_iff₀ (abs_pos.2 hh)]
            exact (abs_sin_le_abs' _).trans_eq (by rw [abs_mul, mul_comm])
          linarith [abs_sub (Real.sin (h * ξ k) / h) (ξ k)]
        have h1 : ((Real.cos (h * ξ k) - 1) / h) ^ 2 ≤ ξ k ^ 2 := by
          rw [← sq_abs ((Real.cos _ - 1) / h), ← sq_abs (ξ k)]
          exact pow_le_pow_left₀ (abs_nonneg _) hc_le 2
        have h2 : (Real.sin (h * ξ k) / h - ξ k) ^ 2 ≤ 4 * ξ k ^ 2 := by
          have hp := pow_le_pow_left₀ (abs_nonneg _) hs_le 2
          rwa [mul_pow, sq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
        have hsq5 : ((Real.cos (h * ξ k) - 1) / h) ^ 2 + (Real.sin (h * ξ k) / h - ξ k) ^ 2 ≤
            5 * (1 + periodicFreqSq L k) := by
          linarith [periodicFreqCoord_sq_le_periodicFreqSq L j k, periodicFreqSq_nonneg L k]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq5 (by positivity))
          (one_add_periodicFreqSq_pow_pos L 2 k).le).trans_eq (by ring))
  have hsob_tend : Tendsto
      (fun h : ℝ ↦ h⁻¹ • (uShift h - u₂)) (𝓝[≠] 0) (𝓝 (periodicPartialDerivL d L 2 j u)) := by
    rw [Metric.tendsto_nhds]
    have hnorm_sq (h : ℝ) : ‖h⁻¹ • (uShift h - u₂) - periodicPartialDerivL d L 2 j u‖ ^ 2 =
          L ^ d * ∑' k : Fin d → ℤ, f_k k h := by
      rw [PeriodicSobolev.norm_sq_eq_tsum]; congr 1; refine tsum_congr fun k ↦ ?_
      dsimp only [uShift, u₂, f_k, ξ]
      simp only [PeriodicSobolev.val_sub, PeriodicSobolev.val_smul, PeriodicSobolev.val_toLower,
        torusCosCoeff_sub_periodic hL.out, torusCosCoeff_smul_periodic hL.out,
        torusSinCoeff_sub_periodic hL.out, torusSinCoeff_smul_periodic hL.out,
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
        torusCosCoeff_periodicPartialDerivL, torusSinCoeff_periodicPartialDerivL, div_eq_inv_mul]
      ring
    have hnorm_zero : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (uShift h - u₂) -
        periodicPartialDerivL d L 2 j u‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero,
        show ∀ h, Real.sqrt (L ^ d * ∑' k : Fin d → ℤ, f_k k h) =
          ‖h⁻¹ • (uShift h - u₂) - periodicPartialDerivL d L 2 j u‖ from fun h ↦ by
            rw [← hnorm_sq h, Real.sqrt_sq (norm_nonneg _)]] using
        (htsum_zero.const_mul (L ^ d)).sqrt
    intro ε hε; filter_upwards [Metric.tendsto_nhds.1 hnorm_zero ε hε] with h hh
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm] at hh
  let ev : PeriodicSobolev d L 2 →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ z).comp (contRepCLM hd)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((ev.continuous.tendsto _).comp hsob_tend).congr'
    (eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun h _ ↦ ?_)
  dsimp only [Function.comp_apply, ev, ContinuousLinearMap.comp_apply]
  rw [map_smul, map_sub, hcont_shift h]
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, ContinuousMap.coe_sub,
    Pi.smul_apply, Pi.sub_apply, ContinuousMap.coe_mk, torusCoordShift_zero, add_zero, zero_add,
    smul_eq_mul]; dsimp only [g, u₂]

private theorem integral_directional_deriv_eq_zero {F G : C(UnitAddTorus (Fin d), ℝ)} (j : Fin d)
    (hderiv : ∀ z : UnitAddTorus (Fin d),
      HasDerivAt (fun h : ℝ ↦ F (z + torusCoordShift L j h)) (G z) 0) :
    ∫ z : UnitAddTorus (Fin d), G z ∂(periodicBoxMeasure d L) = 0 := by
  have : (volume : Measure (UnitAddTorus (Fin d))).IsAddRightInvariant := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let I : ℝ → ℝ := fun h ↦ ∫ z : UnitAddTorus (Fin d), F (z + torusCoordShift L j h)
  have hI_const (h : ℝ) : I h = I 0 := by
    dsimp only [I]
    rw [integral_add_right_eq_self (μ := volume) (fun z ↦ F z) (torusCoordShift L j h),
      torusCoordShift_zero, integral_add_right_eq_self (μ := volume) (fun z ↦ F z) 0]
  have hI_tend : Tendsto (fun h : ℝ ↦ h⁻¹ * (I h - I 0)) (𝓝[≠] 0)
      (𝓝 (∫ z : UnitAddTorus (Fin d), G z)) := by
    let ψ : ℝ → UnitAddTorus (Fin d) → ℝ := fun h z ↦ h⁻¹ * (F (z + torusCoordShift L j h) - F z)
    have hderiv_all (z : UnitAddTorus (Fin d)) (h : ℝ) :
        HasDerivAt (fun t : ℝ ↦ F (z + torusCoordShift L j t))
          (G (z + torusCoordShift L j h)) h := by
      have h0 := (hderiv (z + torusCoordShift L j h)).comp_of_eq h
        ((hasDerivAt_id h).sub_const h) (sub_self h).symm
      convert h0 using 1
      · funext t; simp only [Function.comp_def]; congr 1
        ext i; by_cases hij : i = j <;> simp [torusCoordShift, hij, sub_div]
      · exact (mul_one _).symm
    have hψ_eq (h : ℝ) : ∫ z : UnitAddTorus (Fin d), ψ h z = h⁻¹ * (I h - I 0) := by
      have hint_s : Integrable (fun z : UnitAddTorus (Fin d) ↦ F (z + torusCoordShift L j h)) :=
        (by fun_prop : Continuous fun z : UnitAddTorus (Fin d) ↦
          F (z + torusCoordShift L j h)).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hint_0 : Integrable (fun z : UnitAddTorus (Fin d) ↦ F z) :=
        F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      dsimp only [ψ, I]; rw [torusCoordShift_zero]; simp only [add_zero]
      rw [integral_const_mul, integral_sub hint_s hint_0]
    simp_rw [← hψ_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖G‖)
      (Eventually.of_forall fun h ↦ (((F.continuous.comp (continuous_id.add continuous_const)).sub
        F.continuous).const_mul h⁻¹).aestronglyMeasurable)
      (eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun h hh ↦
        Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hh)]
          simpa only [torusCoordShift_zero, add_zero, Real.norm_eq_abs, sub_zero, mul_comm ‖G‖]
            using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := fun t : ℝ ↦ F (z + torusCoordShift L j t)) (s := Set.univ)
              (fun t _ ↦ (hderiv_all z t).hasDerivWithinAt)
              (fun _ _ ↦ ContinuousMap.norm_coe_le_norm G _) (mem_univ 0) (mem_univ h))
      (integrable_const ‖G‖) (Eventually.of_forall fun z ↦ by
        simpa [slope_def_field, torusCoordShift_zero, ψ] using (hderiv z).tendsto_slope_zero)
  have hzero : Tendsto (fun h : ℝ ↦ h⁻¹ * (I h - I 0)) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun h _ ↦ by
      dsimp only; rw [hI_const h, sub_self, mul_zero])
  rw [integral_periodicBoxMeasure_real hL.out.le, tendsto_nhds_unique hI_tend hzero, mul_zero]

private theorem inner_mbeRadialVarDerivL2_toL2 (hd : d ≤ 3) {α α' : ℝ → ℝ}
    (hα : Continuous α) (hα' : Continuous α')
    (hderiv_α : ∀ (f : ℝ → ℝ) {f' : ℝ}, (∀ t, 0 ≤ f t) → HasDerivAt f f' 0 →
      HasDerivAt (fun t ↦ α (f t)) (α' (f 0) * f') 0)
    (φ : PeriodicSobolev d L 4) (v : PeriodicSobolev d L 3) :
    ⟪contToL2 (mbeRadialVarDerivCont hd α α' hα hα' φ), PeriodicSobolev.toL2 v⟫_ℝ =
      ∫ x, ⟪(α (‖periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x‖ ^ 2)) •
          periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x,
        periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ ∂(periodicBoxMeasure d L) := by
  let p (i : Fin d) := contRepCLM hd (periodicPartialDerivL d L 2 i
    (PeriodicSobolev.toLower (by omega) φ))
  let H (i j : Fin d) := contRepCLM hd (periodicHessianEntry d L i j φ)
  let F_j (j : Fin d) : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨fun x ↦ α (∑ i : Fin d, (p i x) ^ 2) * p j x, by fun_prop⟩
  let G_j (j : Fin d) : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨fun x ↦ α (∑ i : Fin d, (p i x) ^ 2) * H j j x +
      2 * α' (∑ i : Fin d, (p i x) ^ 2) * ∑ i : Fin d, p i x * p j x * H j i x, by fun_prop⟩
  have hderiv_p (i j : Fin d) (z : UnitAddTorus (Fin d)) :
      HasDerivAt (fun h : ℝ ↦ p i (z + torusCoordShift L j h)) (H j i z) 0 := by
    dsimp only [p, H]
    rw [periodicHessianEntry_apply,
      show periodicPartialDerivL d L 2 i (PeriodicSobolev.toLower (by omega) φ) =
        PeriodicSobolev.toLower (m₁ := 2) (by omega) (periodicPartialDerivL d L 3 i φ) from
      PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out (by simp) (by simp)]
    exact hasDerivAt_contRepCLM_shift hd (periodicPartialDerivL d L 3 i φ) j z
  let vCont := contRepCLM hd (PeriodicSobolev.toLower (by omega) v)
  have hsplit (j : Fin d) : ∫ z, (G_j j * vCont) z ∂(periodicBoxMeasure d L) =
      -∫ z, (F_j j * contRepCLM hd (periodicPartialDerivL d L 2 j v)) z
        ∂(periodicBoxMeasure d L) := by
    have hderiv_F (z : UnitAddTorus (Fin d)) :
        HasDerivAt (fun h : ℝ ↦ F_j j (z + torusCoordShift L j h)) (G_j j z) 0 := by
      have hnorm : HasDerivAt (fun h : ℝ ↦ ∑ i : Fin d, (p i (z + torusCoordShift L j h)) ^ 2)
          (∑ i : Fin d, 2 * p i z * H j i z) 0 := HasDerivAt.fun_sum fun i _ ↦ by
        have hsqi := (hderiv_p i j z).pow 2; simp only [torusCoordShift_zero, add_zero] at hsqi
        exact hsqi.congr_deriv (by ring)
      have hα_c : HasDerivAt (fun h : ℝ ↦ α (∑ i : Fin d, (p i (z + torusCoordShift L j h)) ^ 2))
          (α' (∑ i : Fin d, (p i z) ^ 2) * ∑ i : Fin d, 2 * p i z * H j i z) 0 := by
        simpa only [torusCoordShift_zero, add_zero] using
          hderiv_α _ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hnorm
      exact (hα_c.fun_mul (hderiv_p j j z)).congr_deriv (by
        simp only [torusCoordShift_zero, add_zero]; dsimp only [G_j, ContinuousMap.coe_mk]
        rw [add_comm]; refine congr_arg _ ?_; simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have h0 := integral_directional_deriv_eq_zero (L := L) (F := F_j j * vCont)
      (G := G_j j * vCont + F_j j * contRepCLM hd (periodicPartialDerivL d L 2 j v)) j fun z ↦ by
      simpa only [torusCoordShift_zero, add_zero, ContinuousMap.add_apply,
        ContinuousMap.mul_apply] using (hderiv_F z).fun_mul (hasDerivAt_contRepCLM_shift hd v j z)
    have hsum := integral_add (contIntegrable (L := L) (G_j j * vCont))
      (contIntegrable (L := L) (F_j j * contRepCLM hd (periodicPartialDerivL d L 2 j v)))
    simp only [ContinuousMap.add_apply] at h0; linarith
  have hdiv (z : UnitAddTorus (Fin d)) :
      (-mbeRadialVarDerivCont hd α α' hα hα' φ) z = ∑ j : Fin d, G_j j z := by
    have htrace : contRepCLM hd (periodicLaplacianL d L 2 φ) z = ∑ j : Fin d, H j j z := by
      simp_rw [H, ← ContinuousMap.sum_apply, ← map_sum, sum_diag_periodicHessianEntry]
    have hswap : (∑ j : Fin d, 2 * α' (∑ i : Fin d, (p i z) ^ 2) *
          ∑ i : Fin d, p i z * p j z * H j i z) =
        2 * α' (∑ i : Fin d, (p i z) ^ 2) * ∑ i : Fin d, ∑ j : Fin d, p i z * p j z * H i j z := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [H, periodicHessianEntry_symm j i]
    have hrhs : (∑ j : Fin d, G_j j z) =
        α (∑ i : Fin d, (p i z) ^ 2) * (∑ j : Fin d, H j j z) +
          ∑ j : Fin d, 2 * α' (∑ i : Fin d, (p i z) ^ 2) *
            ∑ i : Fin d, p i z * p j z * H j i z := by
      simp only [G_j, ContinuousMap.coe_mk, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hrhs, hswap, ← htrace]
    simp only [mbeRadialVarDerivCont, ContinuousMap.coe_neg, Pi.neg_apply, ContinuousMap.coe_mk]
    dsimp only [p, H]; ring
  have hv_ae : (v.val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] vCont :=
    (PeriodicSobolev.val_toLower (m₁ := 2) (by omega) v) ▸ coeFn_contRepCLM hd _
  have hLHS : ⟪contToL2 (mbeRadialVarDerivCont hd α α' hα hα' φ), PeriodicSobolev.toL2 v⟫_ℝ =
      ∑ j : Fin d, ∫ z, (F_j j * contRepCLM hd (periodicPartialDerivL d L 2 j v)) z
        ∂(periodicBoxMeasure d L) := by
    have hneg : ⟪contToL2 (-mbeRadialVarDerivCont hd α α' hα hα' φ), PeriodicSobolev.toL2 v⟫_ℝ =
        ∑ j : Fin d, ∫ z, (G_j j * vCont) z ∂(periodicBoxMeasure d L) := by
      rw [L2.inner_def, PeriodicSobolev.toL2_apply, integral_congr_ae ((coeFn_contToL2 (d := d)
        (L := L) (-mbeRadialVarDerivCont hd α α' hα hα' φ)).mp (hv_ae.mono fun z hvz hdivz ↦ by
          simp only [RCLike.inner_apply, conj_trivial]
          rw [hdivz, hvz, hdiv z, mul_comm (vCont z) (∑ j, G_j j z), Finset.sum_mul]))]
      exact integral_finsetSum Finset.univ fun j _ ↦ contIntegrable (G_j j * vCont)
    rw [show ⟪contToL2 (mbeRadialVarDerivCont hd α α' hα hα' φ), PeriodicSobolev.toL2 v⟫_ℝ =
      -⟪contToL2 (-mbeRadialVarDerivCont hd α α' hα hα' φ), PeriodicSobolev.toL2 v⟫_ℝ by
        rw [map_neg, inner_neg_left, neg_neg], hneg]
    simp_rw [hsplit, Finset.sum_neg_distrib, neg_neg]
  have hdv_ae (j : Fin d) : ((periodicPartialDerivL d L 2 j v).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[
        periodicBoxMeasure d L]
      (periodicPartialDerivL d L 0 j (PeriodicSobolev.toLower (by omega) v)).val := by
    rw [show (periodicPartialDerivL d L 2 j v).val =
        (periodicPartialDerivL d L 0 j (PeriodicSobolev.toLower (by omega) v)).val from
      eq_of_torusCoeff_eq_periodic hL.out (by simp) (by simp)]
  have hint_comp (j : Fin d) : Integrable (fun x ↦ F_j j x *
        (periodicPartialDerivL d L 0 j (PeriodicSobolev.toLower (by omega) v)).val x)
      (periodicBoxMeasure d L) :=
    ((Lp.memLp (contToL2 (d := d) (L := L) (F_j j))).integrable_mul
      (Lp.memLp (periodicPartialDerivL d L 2 j v).val)).congr
      ((coeFn_contToL2 (d := d) (L := L) (F_j j)).mp ((hdv_ae j).mono fun _ hdx hfx ↦ by
        simp [hfx, hdx]))
  have hcongr (j : Fin d) :
      ∫ z, (F_j j * contRepCLM hd (periodicPartialDerivL d L 2 j v)) z ∂(periodicBoxMeasure d L) =
        ∫ x, F_j j x * (periodicPartialDerivL d L 0 j (PeriodicSobolev.toLower (by omega) v)).val x
          ∂(periodicBoxMeasure d L) :=
    integral_congr_ae ((coeFn_contRepCLM hd (periodicPartialDerivL d L 2 j v)).mp
      ((hdv_ae j).mono fun _ hdx hcx ↦ by
        dsimp only [ContinuousMap.coe_mul, Pi.mul_apply]; rw [← hcx, hdx]))
  rw [hLHS]; simp_rw [hcongr, ← integral_finsetSum Finset.univ fun j _ ↦ hint_comp j]
  refine integral_congr_ae ((eventually_all.2 (mbe_partialDeriv_ae_cont hd φ)).mono fun x hpx ↦ ?_)
  dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, norm_sq_periodicGradVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [F_j, ContinuousMap.coe_mk]
  simp only [PiLp.smul_apply, smul_eq_mul, star_trivial, periodicGradVec_apply]
  rw [show ∑ i : Fin d, (p i x) ^ 2 = ∑ i : Fin d, ((periodicPartialDerivL d L 0 i
      (PeriodicSobolev.toLower (by omega) φ)).val x) ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ by rw [← hpx i], ← hpx j]; ring

/-- Weak $L^2$ variational pairing identity for `mbeSlopeVarDerivL2`:
$\langle f_{M,\mathrm{slope}}(\nabla\phi), v \rangle_{L^2} =
\int_{[0, L]^d} \langle \nabla F_{\mathrm{slope}}(\nabla\phi), \nabla v \rangle\,dx$ for every
`v : PeriodicSobolev d L 3`. -/
theorem inner_mbeSlopeVarDerivL2_toL2 (hd : d ≤ 3) (φ : PeriodicSobolev d L 4)
    (v : PeriodicSobolev d L 3) :
    ⟪mbeSlopeVarDerivL2 hd φ, PeriodicSobolev.toL2 v⟫_ℝ =
      ∫ x, ⟪mbeSlopeFlux (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x),
        periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ ∂(periodicBoxMeasure d L) := by
  rw [mbeSlopeVarDerivL2, inner_mbeRadialVarDerivL2_toL2 hd (α := fun s ↦ s - 1)
    (α' := fun _ ↦ 1) (by fun_prop) (by fun_prop)
    (fun _ {_} _ hf ↦ (hf.sub_const 1).congr_deriv (by ring)) φ v]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [mbeSlopeFlux_def])

/-- Weak $L^2$ variational pairing identity for `mbeNoSlopeVarDerivL2`:
$\langle f_{M,\mathrm{noSlope}}(\nabla\phi), v \rangle_{L^2} =
\int_{[0, L]^d} \langle \nabla F_{\mathrm{noSlope}}(\nabla\phi), \nabla v \rangle\,dx$ for every
`v : PeriodicSobolev d L 3`. -/
theorem inner_mbeNoSlopeVarDerivL2_toL2 (hd : d ≤ 3) (φ : PeriodicSobolev d L 4)
    (v : PeriodicSobolev d L 3) :
    ⟪mbeNoSlopeVarDerivL2 hd φ, PeriodicSobolev.toL2 v⟫_ℝ =
      ∫ x, ⟪mbeNoSlopeFlux (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x),
        periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ ∂(periodicBoxMeasure d L) := by
  rw [mbeNoSlopeVarDerivL2, inner_mbeRadialVarDerivL2_toL2 hd continuous_noSlopeAlpha
    continuous_noSlopeAlphaDeriv (fun _ {_} hnn hf ↦ hasDerivAt_noSlopeAlpha_comp_nonneg hnn hf) φ
    v]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; simp only [noSlopeAlpha, max_eq_left (sq_nonneg _), mbeNoSlopeFlux_def])

private theorem periodicMean_eq_zero_of_inner_gradVec {f : Lp ℝ 2 (periodicBoxMeasure d L)}
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hinner : ⟪f, PeriodicSobolev.toL2 (periodicConstSobolev d L 3 1)⟫_ℝ =
      ∫ x, ⟪g x, periodicGradVec (PeriodicSobolev.toLower (by omega)
          (periodicConstSobolev d L 3 1)) x⟫_ℝ ∂(periodicBoxMeasure d L)) :
    periodicMean f = 0 := by
  rw [periodicMean_eq_inv_mul_integral hL.out]
  have hrhs : ∫ x, ⟪g x, periodicGradVec (PeriodicSobolev.toLower (by omega)
        (periodicConstSobolev d L 3 1)) x⟫_ℝ ∂(periodicBoxMeasure d L) = 0 := by
    rw [periodicConstSobolev_toLower,
      integral_congr_ae ((periodicGradVec_const_ae (d := d) (L := L) 1).mono fun x hx ↦ by
        rw [show periodicGradVec (periodicConstSobolev d L 1 1) x = 0 from hx, inner_zero_right])]
    simp
  rw [hrhs, L2.inner_def, PeriodicSobolev.toL2_apply] at hinner
  rw [show ∫ x, (f : UnitAddTorus (Fin d) → ℝ) x ∂(periodicBoxMeasure d L) = 0 from by
    rw [← hinner]
    exact integral_congr_ae ((coeFn_val_periodicConstSobolev (d := d) (L := L) (m := 3) 1).mono
      fun _ hx ↦ by simp [RCLike.inner_apply, conj_trivial, hx]), mul_zero]

/-- Zero spatial mean of `mbeSlopeVarDerivL2 hd φ` on `[0, L]^d`. -/
@[simp] theorem periodicMean_mbeSlopeVarDerivL2 (hd : d ≤ 3) (φ : PeriodicSobolev d L 4) :
    periodicMean (mbeSlopeVarDerivL2 hd φ) = 0 :=
  periodicMean_eq_zero_of_inner_gradVec _
    (inner_mbeSlopeVarDerivL2_toL2 hd φ (periodicConstSobolev d L 3 1))

/-- Zero spatial mean of `mbeNoSlopeVarDerivL2 hd φ` on `[0, L]^d`. -/
@[simp] theorem periodicMean_mbeNoSlopeVarDerivL2 (hd : d ≤ 3) (φ : PeriodicSobolev d L 4) :
    periodicMean (mbeNoSlopeVarDerivL2 hd φ) = 0 :=
  periodicMean_eq_zero_of_inner_gradVec _
    (inner_mbeNoSlopeVarDerivL2_toL2 hd φ (periodicConstSobolev d L 3 1))

end ConcreteVariationalDerivatives

/-! ### 2. Chemical Potentials, Fréchet Derivatives, Dissipation, and One-Sided Monotonicity -/

/-- General $L^2$ MBE chemical potential $\mu_M(\phi) = \varepsilon^2 \Delta^2\phi + f_M$. -/
def mbeChemicalPotentialL2 (d : ℕ) (L ε : ℝ) [Fact (0 < L)] (φ : PeriodicSobolev d L 4)
    (fM : Lp ℝ 2 (periodicBoxMeasure d L)) : Lp ℝ 2 (periodicBoxMeasure d L) :=
  (ε ^ 2) • PeriodicSobolev.toL2 (periodicBiharmonicL d L 0 φ) + fM

section ChemicalPotentialsAndDissipation
variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Concrete slope-selection MBE chemical potential
$\mu_{M,\mathrm{slope}}(\phi) = \varepsilon^2\Delta^2\phi + f_{M,\mathrm{slope}}(\nabla\phi)$. -/
def mbeSlopeChemPotL2 (hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 4) :
    Lp ℝ 2 (periodicBoxMeasure d L) :=
  mbeChemicalPotentialL2 d L ε φ (mbeSlopeVarDerivL2 hd φ)

/-- Concrete without-slope-selection MBE chemical potential
$\mu_{M,\mathrm{noSlope}}(\phi) = \varepsilon^2\Delta^2\phi + f_{M,\mathrm{noSlope}}(\nabla\phi)$.
-/
def mbeNoSlopeChemPotL2 (hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 4) :
    Lp ℝ 2 (periodicBoxMeasure d L) :=
  mbeChemicalPotentialL2 d L ε φ (mbeNoSlopeVarDerivL2 hd φ)

/-- Definitional unfolding of `mbeChemicalPotentialL2`. -/
theorem mbeChemicalPotentialL2_def (ε : ℝ) (φ : PeriodicSobolev d L 4)
    (fM : Lp ℝ 2 (periodicBoxMeasure d L)) : mbeChemicalPotentialL2 d L ε φ fM =
      (ε ^ 2) • PeriodicSobolev.toL2 (periodicBiharmonicL d L 0 φ) + fM := by rfl

/-- Definitional unfolding of `mbeSlopeChemPotL2`. -/
theorem mbeSlopeChemPotL2_def (hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 4) :
    mbeSlopeChemPotL2 (d := d) (L := L) hd ε φ =
      mbeChemicalPotentialL2 d L ε φ (mbeSlopeVarDerivL2 hd φ) := by rfl

/-- Definitional unfolding of `mbeNoSlopeChemPotL2`. -/
theorem mbeNoSlopeChemPotL2_def (hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 4) :
    mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε φ =
      mbeChemicalPotentialL2 d L ε φ (mbeNoSlopeVarDerivL2 hd φ) := by rfl

/-- Whenever `periodicMean fM = 0`, `mbeChemicalPotentialL2 d L ε φ fM` has zero spatial mean. -/
theorem mbe_periodicMean_chemicalPotentialL2 {ε : ℝ} (φ : PeriodicSobolev d L 4)
    {fM : Lp ℝ 2 (periodicBoxMeasure d L)} (hfM : periodicMean fM = 0) :
    periodicMean (mbeChemicalPotentialL2 d L ε φ fM) = 0 := by
  rw [mbeChemicalPotentialL2_def, periodicMean_def, torusCosCoeff_add_periodic hL.out,
    torusCosCoeff_smul_periodic hL.out, PeriodicSobolev.toL2_apply, ← periodicMean_def,
    periodicMean_val_periodicBiharmonicL, ← periodicMean_def, hfM, mul_zero, add_zero]

/-- Exact $L^2$ variational pairing identity for `mbeSlopeChemPotL2`. -/
theorem inner_mbeSlopeChemPotL2_toL2 (hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 4)
    (v : PeriodicSobolev d L 3) :
    ⟪mbeSlopeChemPotL2 (d := d) (L := L) hd ε φ, PeriodicSobolev.toL2 v⟫_ℝ =
      ε ^ 2 * ⟪PeriodicSobolev.toL2
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ)),
        PeriodicSobolev.toL2 (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) v))⟫_ℝ +
      ∫ x, ⟪mbeSlopeFlux (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x),
        periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ ∂(periodicBoxMeasure d L) := by
  rw [mbeSlopeChemPotL2, mbeChemicalPotentialL2_def, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, ← PeriodicSobolev.toL2_toLower (m₁ := 2) (by omega) v,
    inner_toL2_periodicBiharmonicL_eq_inner_periodicLaplacianL,
    PeriodicSobolev.toL2_toLower (m₁ := 2) (by omega) v, inner_mbeSlopeVarDerivL2_toL2]

/-- Exact $L^2$ variational pairing identity for `mbeNoSlopeChemPotL2`. -/
theorem inner_mbeNoSlopeChemPotL2_toL2 (hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 4)
    (v : PeriodicSobolev d L 3) :
    ⟪mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε φ, PeriodicSobolev.toL2 v⟫_ℝ =
      ε ^ 2 * ⟪PeriodicSobolev.toL2
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) φ)),
        PeriodicSobolev.toL2 (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) v))⟫_ℝ +
      ∫ x, ⟪mbeNoSlopeFlux (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x),
        periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ ∂(periodicBoxMeasure d L) := by
  rw [mbeNoSlopeChemPotL2, mbeChemicalPotentialL2_def, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, ← PeriodicSobolev.toL2_toLower (m₁ := 2) (by omega) v,
    inner_toL2_periodicBiharmonicL_eq_inner_periodicLaplacianL,
    PeriodicSobolev.toL2_toLower (m₁ := 2) (by omega) v, inner_mbeNoSlopeVarDerivL2_toL2]

/-- Integrability of the pointwise Euclidean inner product $\langle \mathrm{flux}(\nabla u),
\nabla v \rangle$ on `[0, L]^d` for `d ≤ 3`, `u : PeriodicSobolev d L 4`, and
`v : PeriodicSobolev d L 3`. -/
theorem integrable_inner_flux_periodicGradVec (hd : d ≤ 3)
    {flux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hflux : Continuous flux)
    (u : PeriodicSobolev d L 4) (v : PeriodicSobolev d L 3) :
    Integrable (fun x ↦ ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega) u) x),
        periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ) (periodicBoxMeasure d L) := by
  let gu : C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ WithLp.toLp 2 fun i : Fin d ↦ contRepCLM hd
      (periodicPartialDerivL d L 2 i (PeriodicSobolev.toLower (by omega) u)) x, by fun_prop⟩
  let gv : C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ WithLp.toLp 2 fun i : Fin d ↦ contRepCLM hd (periodicPartialDerivL d L 2 i v) x,
      by fun_prop⟩
  have hgu : (fun x ↦ periodicGradVec (PeriodicSobolev.toLower (by omega) u) x) =ᵐ[
      periodicBoxMeasure d L] gu :=
    (eventually_all.2 (mbe_partialDeriv_ae_cont hd u)).mono fun x hx ↦ PiLp.ext fun i ↦ hx i
  have hgv : (fun x ↦ periodicGradVec (PeriodicSobolev.toLower (by omega) v) x) =ᵐ[
      periodicBoxMeasure d L] gv := by
    refine (eventually_all.2 fun i : Fin d ↦
      coeFn_contRepCLM hd (periodicPartialDerivL d L 2 i v)).mono fun x hx ↦ PiLp.ext fun i ↦ ?_
    change (periodicPartialDerivL d L 0 i (PeriodicSobolev.toLower (by omega) v)).val x = _
    rw [show (periodicPartialDerivL d L 0 i (PeriodicSobolev.toLower (by omega) v)).val =
        (periodicPartialDerivL d L 2 i v).val from
      eq_of_torusCoeff_eq_periodic hL.out (by simp) (by simp)]; exact hx i
  exact (contIntegrable (L := L) ⟨fun x ↦ ⟪flux (gu x), gv x⟫_ℝ, by fun_prop⟩).congr
    (hgu.mp (hgv.mono fun _ hvx hux ↦ by
      dsimp only [ContinuousMap.coe_mk] at hvx hux ⊢; rw [← hux, ← hvx]))

private theorem hasFDerivAt_norm_sq_real' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) :
    HasFDerivAt (fun q : E ↦ ‖q‖ ^ 2) (innerSL ℝ ((2 : ℝ) • p)) p := by
  have h := (hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)
  rw [show (fun q : E ↦ ⟪id q, id q⟫_ℝ) = fun q ↦ ‖q‖ ^ 2 from funext real_inner_self_eq_norm_sq]
    at h
  refine h.congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm v p]; ring

private theorem hasFDerivAt_integral_comp_contMap {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {DF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hFDeriv : ∀ p, HasFDerivAt F (innerSL ℝ (DF p)) p) (hDF_cont : Continuous DF)
    (g : C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d))) :
    HasFDerivAt (fun f : C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d)) ↦
        ∫ x, F (f x) ∂(periodicBoxMeasure d L))
      (LinearMap.mkContinuous
        ({ toFun := fun h ↦ ∫ x, ⟪DF (g x), h x⟫_ℝ ∂(periodicBoxMeasure d L)
           map_add' := fun h₁ h₂ ↦ by
             simp_rw [ContinuousMap.add_apply, inner_add_right]
             exact integral_add (contIntegrable ⟨fun x ↦ ⟪DF (g x), h₁ x⟫_ℝ, by fun_prop⟩)
               (contIntegrable ⟨fun x ↦ ⟪DF (g x), h₂ x⟫_ℝ, by fun_prop⟩)
           map_smul' := fun r h ↦ by
             simp_rw [ContinuousMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
             exact integral_const_mul r _ } :
          C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ)
        (L ^ d * ‖(⟨DF, hDF_cont⟩ : C(_, _)).comp g‖) fun h ↦ by
          let DFg : C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d)) :=
            (⟨DF, hDF_cont⟩ : C(_, _)).comp g
          exact (norm_integral_le_integral_norm _).trans ((integral_mono
            (contIntegrable ⟨fun x ↦ ‖⟪DF (g x), h x⟫_ℝ‖, by fun_prop⟩) (integrable_const _)
            fun x ↦ by
              dsimp only [ContinuousMap.coe_mk]
              exact (norm_inner_le_norm (DF (g x)) (h x)).trans (mul_le_mul
                (ContinuousMap.norm_coe_le_norm DFg x) (ContinuousMap.norm_coe_le_norm h x)
                (norm_nonneg _) (norm_nonneg _))).trans_eq
            (by rw [integral_const, periodicBoxMeasure_real_univ d hL.out.le, smul_eq_mul,
              mul_assoc]))) g := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]; intro c hc
  have huc : UniformContinuousOn DF (closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖g‖ + 1)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hDF_cont.continuousOn
  have hLd1 : 0 < L ^ d + 1 := add_pos_of_nonneg_of_pos (pow_nonneg hL.out.le d) zero_lt_one
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (c / (L ^ d + 1)) (div_pos hc hLd1)
  refine Metric.eventually_nhds_iff.2 ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < 1 := hh.trans_le (min_le_left _ _)
  have hhδ : ‖h‖ < δ := hh.trans_le (min_le_right _ _)
  have hF_cont : Continuous F := continuous_iff_continuousAt.2 fun p ↦ (hFDeriv p).continuousAt
  have h_gh : Integrable (fun x ↦ F ((g + h) x)) (periodicBoxMeasure d L) :=
    contIntegrable (L := L) ⟨fun x ↦ F ((g + h) x), by fun_prop⟩
  have h_g : Integrable (fun x ↦ F (g x)) (periodicBoxMeasure d L) :=
    contIntegrable (L := L) ⟨fun x ↦ F (g x), by fun_prop⟩
  have h_lin : Integrable (fun x ↦ ⟪DF (g x), h x⟫_ℝ) (periodicBoxMeasure d L) :=
    contIntegrable (L := L) ⟨fun x ↦ ⟪DF (g x), h x⟫_ℝ, by fun_prop⟩
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hsub2 := integral_sub (h_gh.sub h_g) h_lin; simp only [Pi.sub_apply] at hsub2
  rw [← integral_sub h_gh h_g, ← hsub2]
  have hpt (x : UnitAddTorus (Fin d)) :
      ‖F ((g + h) x) - F (g x) - ⟪DF (g x), h x⟫_ℝ‖ ≤ (c / (L ^ d + 1)) * ‖h‖ := by
    let γ : ℝ → ℝ := fun t ↦ F (g x + t • h x) - t * ⟪DF (g x), h x⟫_ℝ
    simpa [γ, one_smul, zero_smul, sub_right_comm] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ) (f' := fun t ↦ ⟪DF (g x + t • h x) - DF (g x), h x⟫_ℝ)
        (fun t _ ↦ by
          have hline : HasDerivAt (fun s : ℝ ↦ g x + s • h x) (h x) t := by
            simpa using ((hasDerivAt_id t).smul_const (h x)).const_add (g x)
          exact (((hFDeriv (g x + t • h x)).comp_hasDerivAt t hline).fun_sub
            ((hasDerivAt_id t).mul_const ⟪DF (g x), h x⟫_ℝ)).hasDerivWithinAt.congr_deriv
            (by simp [inner_sub_left]))
        (fun t ht ↦ by
          have htx : ‖t • h x‖ ≤ ‖h‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact ((mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h x) ht.1).trans
              (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h))).trans_eq (one_mul _)
          have hDF_lt := hδ (g x + t • h x)
            (by rw [mem_closedBall, dist_zero_right]
                linarith [norm_add_le (g x) (t • h x), ContinuousMap.norm_coe_le_norm g x])
            (g x) (by rw [mem_closedBall, dist_zero_right]
                      linarith [ContinuousMap.norm_coe_le_norm g x])
            (by rw [dist_eq_norm, add_sub_cancel_left]; exact lt_of_le_of_lt htx hhδ)
          rw [dist_eq_norm] at hDF_lt
          exact (norm_inner_le_norm _ _).trans (mul_le_mul hDF_lt.le
            (ContinuousMap.norm_coe_le_norm h x) (norm_nonneg _) (by positivity)))
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hfrac : L ^ d * (c / (L ^ d + 1)) ≤ c := by
    rw [← mul_div_assoc, div_le_iff₀ hLd1]; nlinarith [pow_pos hL.out d]
  exact (norm_integral_le_integral_norm _).trans (((integral_mono ((h_gh.sub h_g).sub h_lin).norm
    (integrable_const _) hpt).trans_eq (by
      rw [integral_const, periodicBoxMeasure_real_univ d hL.out.le, smul_eq_mul])).trans
    (by nlinarith [norm_nonneg h]))

private theorem norm_toLower_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PeriodicSobolev d L m₂) :
    ‖PeriodicSobolev.toLower hm u‖ ≤ ‖u‖ := by
  have hsq : ‖PeriodicSobolev.toLower hm u‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ by
      rw [PeriodicSobolev.val_toLower]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [periodicFreqSq_nonneg L k]) hm) (pow_nonneg hL.out.le d))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (PeriodicSobolev.hasSum_norm_sq _) (PeriodicSobolev.hasSum_norm_sq u)
  nlinarith [norm_nonneg (PeriodicSobolev.toLower hm u), norm_nonneg u]

private def periodicGradContCLM (hd : d ≤ 3) :
    PeriodicSobolev d L 4 →L[ℝ] C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d)) :=
  let coord (j : Fin d) := (contRepCLM hd).comp
    ((periodicPartialDerivL d L 2 j).comp (PeriodicSobolev.toLower (m₁ := 3) (by omega)))
  let g (φ : PeriodicSobolev d L 4) : C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ WithLp.toLp 2 fun j : Fin d ↦ coord j φ x, by fun_prop⟩
  LinearMap.mkContinuous
    { toFun := g
      map_add' := fun φ ψ ↦ by
        ext x j; dsimp only [g, ContinuousMap.coe_mk, ContinuousMap.coe_add, Pi.add_apply]
        rw [map_add]; rfl
      map_smul' := fun r φ ↦ by
        ext x j; dsimp only [g, ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply,
          RingHom.id_apply]; rw [map_smul]; rfl }
    (Real.sqrt (Fintype.card (Fin d)) * ‖contRepCLM (d := d) (L := L) hd‖) fun φ ↦
      (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ by
        change ‖g φ x‖ ≤ _; dsimp only [g, ContinuousMap.coe_mk]
        have hcoord (j : Fin d) : ‖coord j φ x‖ ≤ ‖contRepCLM (d := d) (L := L) hd‖ * ‖φ‖ :=
          ((ContinuousMap.norm_coe_le_norm _ x).trans ((contRepCLM hd).le_opNorm _)).trans
            (mul_le_mul_of_nonneg_left ((norm_periodicPartialDerivL_le L 2 j _).trans
              (norm_toLower_le (by omega) φ)) (norm_nonneg _))
        have hsq : ‖WithLp.toLp 2 (fun j : Fin d ↦ coord j φ x)‖ ^ 2 ≤
            (Real.sqrt (Fintype.card (Fin d)) * ‖contRepCLM (d := d) (L := L) hd‖ * ‖φ‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2).trans_eq
            (by simp [mul_pow, mul_assoc])
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin d ↦ coord j φ x)),
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg (Fintype.card (Fin d)))
            (norm_nonneg (contRepCLM (d := d) (L := L) hd))) (norm_nonneg φ)]

private theorem hasFDerivAt_mbeFreeEnergy_of_flux (hd : d ≤ 3) (ε : ℝ)
    {F_M : EuclideanSpace ℝ (Fin d) → ℝ}
    {flux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hFDeriv : ∀ p, HasFDerivAt F_M (innerSL ℝ (flux p)) p) (hflux_cont : Continuous flux)
    {mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L)}
    (hmu_inner : ∀ (u : PeriodicSobolev d L 4) (v : PeriodicSobolev d L 3),
      ⟪mu u, PeriodicSobolev.toL2 v⟫_ℝ =
        ε ^ 2 * ⟪PeriodicSobolev.toL2
            (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) u)),
          PeriodicSobolev.toL2
            (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) v))⟫_ℝ +
        ∫ x, ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega) u) x),
          periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ ∂(periodicBoxMeasure d L))
    (φ : PeriodicSobolev d L 4) :
    HasFDerivAt (fun u : PeriodicSobolev d L 4 ↦
        mbeFreeEnergy d L ε F_M (PeriodicSobolev.toLower (by omega) u))
      ((innerSL ℝ (mu φ)).comp PeriodicSobolev.toL2) φ := by
  let lapOp : PeriodicSobolev d L 4 →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
    PeriodicSobolev.toL2.comp ((periodicLaplacianL d L 0).comp (PeriodicSobolev.toLower (by omega)))
  have h1 : HasFDerivAt (fun u : PeriodicSobolev d L 4 ↦ (ε ^ 2 / 2) * ‖lapOp u‖ ^ 2)
      ((ε ^ 2 / 2) • ((innerSL ℝ ((2 : ℝ) • lapOp φ)).comp lapOp)) φ :=
    ((hasFDerivAt_norm_sq_real' (lapOp φ)).comp φ lapOp.hasFDerivAt).const_mul _
  have h2_int : (fun u : PeriodicSobolev d L 4 ↦
      ∫ x, F_M (periodicGradVec (PeriodicSobolev.toLower (by omega) u) x)
        ∂(periodicBoxMeasure d L)) =
      fun u ↦ ∫ x, F_M (periodicGradContCLM hd u x) ∂(periodicBoxMeasure d L) :=
    funext fun u ↦ integral_congr_ae ((eventually_all.2 (mbe_partialDeriv_ae_cont hd u)).mono
      fun _ hx ↦ by dsimp only; congr 1; apply PiLp.ext; intro j; exact hx j)
  have h2 := (hasFDerivAt_integral_comp_contMap (L := L) hFDeriv hflux_cont
    (periodicGradContCLM hd φ)).comp φ (periodicGradContCLM hd).hasFDerivAt
  rw [Function.comp_def, ← h2_int] at h2
  rw [funext fun u ↦ mbeFreeEnergy_def (d := d) (L := L) ε F_M
    (PeriodicSobolev.toLower (by omega) u)]
  simp_rw [PeriodicSobolev.toLower_toLower]
  dsimp only [lapOp, ContinuousLinearMap.comp_apply] at h1
  refine (h1.fun_add h2).congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  rw [← PeriodicSobolev.toL2_toLower (m₁ := 3) (by omega) v,
    hmu_inner φ (PeriodicSobolev.toLower (by omega) v)]; simp_rw [PeriodicSobolev.toLower_toLower]
  have hflux_ae : (fun x ↦ ⟪flux (periodicGradContCLM hd φ x), periodicGradContCLM hd v x⟫_ℝ) =ᵐ[
      periodicBoxMeasure d L] fun x ↦ ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega)
        φ) x), periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ := by
    filter_upwards [eventually_all.2 (mbe_partialDeriv_ae_cont hd φ),
      eventually_all.2 (mbe_partialDeriv_ae_cont hd v)] with x hpφ hpv
    rw [show periodicGradContCLM hd φ x = periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x
        by apply PiLp.ext; intro j; exact (hpφ j).symm,
      show periodicGradContCLM hd v x = periodicGradVec (PeriodicSobolev.toLower (by omega) v) x
        by apply PiLp.ext; intro j; exact (hpv j).symm]
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [integral_congr_ae hflux_ae]; ring

/-- Fréchet Riesz differentiability of the MBE slope-selection free energy on
`PeriodicSobolev d L 4` ($d \le 3$) with $L^2$ gradient `mbeSlopeChemPotL2 hd ε φ`. -/
theorem hasFDerivAt_mbeSlopeFreeEnergy (hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 4) :
    HasFDerivAt (fun u : PeriodicSobolev d L 4 ↦
        mbeFreeEnergy d L ε mbeSlopePotential (PeriodicSobolev.toLower (by omega) u))
      ((innerSL ℝ (mbeSlopeChemPotL2 (d := d) (L := L) hd ε φ)).comp PeriodicSobolev.toL2) φ :=
  hasFDerivAt_mbeFreeEnergy_of_flux hd ε hasFDerivAt_mbeSlopePotential continuous_mbeSlopeFlux
    (inner_mbeSlopeChemPotL2_toL2 hd ε) φ

/-- Fréchet Riesz differentiability of the MBE without-slope-selection free energy on
`PeriodicSobolev d L 4` ($d \le 3$) with $L^2$ gradient `mbeNoSlopeChemPotL2 hd ε φ`. -/
theorem hasFDerivAt_mbeNoSlopeFreeEnergy (hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 4) :
    HasFDerivAt (fun u : PeriodicSobolev d L 4 ↦
        mbeFreeEnergy d L ε mbeNoSlopePotential (PeriodicSobolev.toLower (by omega) u))
      ((innerSL ℝ (mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε φ)).comp PeriodicSobolev.toL2) φ :=
  hasFDerivAt_mbeFreeEnergy_of_flux hd ε hasFDerivAt_mbeNoSlopePotential continuous_mbeNoSlopeFlux
    (inner_mbeNoSlopeChemPotL2_toL2 hd ε) φ

/-- Continuous MBE slope-selection energy dissipation law:
$\frac{d}{dt} E_{M,\mathrm{slope}}[\phi(t)] = -\|\mu_{M,\mathrm{slope}}(\phi(t))\|_{L^2}^2$. -/
theorem mbe_hasDerivAt_slopeFreeEnergy_of_flow (hd : d ≤ 3) {ε t : ℝ}
    {φ : ℝ → PeriodicSobolev d L 4} {v : PeriodicSobolev d L 4} (hderiv : HasDerivAt φ v t)
    (hflow : PeriodicSobolev.toL2 v = -mbeSlopeChemPotL2 (d := d) (L := L) hd ε (φ t)) :
    HasDerivAt
      (fun s ↦ mbeFreeEnergy d L ε mbeSlopePotential (PeriodicSobolev.toLower (by omega) (φ s)))
      (-‖mbeSlopeChemPotL2 (d := d) (L := L) hd ε (φ t)‖ ^ 2) t := by
  have h := (hasFDerivAt_mbeSlopeFreeEnergy hd ε (φ t)).comp_hasDerivAt t hderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hflow,
    inner_neg_right, real_inner_self_eq_norm_sq] using h

/-- Continuous MBE without-slope-selection energy dissipation law:
$\frac{d}{dt} E_{M,\mathrm{noSlope}}[\phi(t)] = -\|\mu_{M,\mathrm{noSlope}}(\phi(t))\|_{L^2}^2$. -/
theorem mbe_hasDerivAt_noSlopeFreeEnergy_of_flow (hd : d ≤ 3) {ε t : ℝ}
    {φ : ℝ → PeriodicSobolev d L 4} {v : PeriodicSobolev d L 4} (hderiv : HasDerivAt φ v t)
    (hflow : PeriodicSobolev.toL2 v = -mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε (φ t)) :
    HasDerivAt
      (fun s ↦ mbeFreeEnergy d L ε mbeNoSlopePotential (PeriodicSobolev.toLower (by omega) (φ s)))
      (-‖mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε (φ t)‖ ^ 2) t := by
  have h := (hasFDerivAt_mbeNoSlopeFreeEnergy hd ε (φ t)).comp_hasDerivAt t hderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hflow,
    inner_neg_right, real_inner_self_eq_norm_sq] using h

private theorem mbeChemPotL2_oneSidedLipschitz_of_flux (hd : d ≤ 3) {ε : ℝ} (hε : ε ≠ 0)
    {flux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hflux_cont : Continuous flux)
    (hflux_lip : ∀ p q : EuclideanSpace ℝ (Fin d),
      -‖p - q‖ ^ 2 ≤ ⟪flux p - flux q, p - q⟫_ℝ)
    {mu : PeriodicSobolev d L 4 → Lp ℝ 2 (periodicBoxMeasure d L)}
    (hmu_inner : ∀ (u : PeriodicSobolev d L 4) (v : PeriodicSobolev d L 3),
      ⟪mu u, PeriodicSobolev.toL2 v⟫_ℝ =
        ε ^ 2 * ⟪PeriodicSobolev.toL2
            (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) u)),
          PeriodicSobolev.toL2
            (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) v))⟫_ℝ +
        ∫ x, ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega) u) x),
          periodicGradVec (PeriodicSobolev.toLower (by omega) v) x⟫_ℝ ∂(periodicBoxMeasure d L))
    (u v : PeriodicSobolev d L 4) :
    -(4 * ε ^ 2)⁻¹ * ‖PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v‖ ^ 2 ≤
      ⟪mu u - mu v, PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v⟫_ℝ := by
  let w : PeriodicSobolev d L 4 := u - v
  let w₃ : PeriodicSobolev d L 3 := PeriodicSobolev.toLower (by omega) w
  let w₂ : PeriodicSobolev d L 2 := PeriodicSobolev.toLower (by omega) w
  let w₁ : PeriodicSobolev d L 1 := PeriodicSobolev.toLower (by omega) w
  have hwL2 : PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v = PeriodicSobolev.toL2 w :=
    (map_sub PeriodicSobolev.toL2 u v).symm
  have hw3_eq : PeriodicSobolev.toL2 w = PeriodicSobolev.toL2 w₃ :=
    (PeriodicSobolev.toL2_toLower (m₁ := 3) (by omega) w).symm
  have hint_u := integrable_inner_flux_periodicGradVec (L := L) hd hflux_cont u w₃
  have hint_v := integrable_inner_flux_periodicGradVec (L := L) hd hflux_cont v w₃
  have hpair : ⟪mu u - mu v, PeriodicSobolev.toL2 w₃⟫_ℝ =
      ε ^ 2 * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 w₂)‖ ^ 2 +
        ∫ x, ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega) u) x) -
            flux (periodicGradVec (PeriodicSobolev.toLower (by omega) v) x),
          periodicGradVec w₁ x⟫_ℝ ∂(periodicBoxMeasure d L) := by
    rw [inner_sub_left, hmu_inner u w₃, hmu_inner v w₃]
    have hlap : ⟪PeriodicSobolev.toL2
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) u)),
        PeriodicSobolev.toL2 (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) w₃))⟫_ℝ -
      ⟪PeriodicSobolev.toL2
          (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) v)),
        PeriodicSobolev.toL2 (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) w₃))⟫_ℝ =
      ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 w₂)‖ ^ 2 := by
      have hw32 : PeriodicSobolev.toLower (m₁ := 2) (by omega) w₃ = w₂ :=
        PeriodicSobolev.toLower_toLower _ _ w
      have huv2 : PeriodicSobolev.toLower (m₁ := 2) (by omega) u -
          PeriodicSobolev.toLower (m₁ := 2) (by omega) v = w₂ :=
        (map_sub (PeriodicSobolev.toLower (m₁ := 2) (by omega)) u v).symm
      rw [hw32, ← inner_sub_left, ← map_sub, ← map_sub, huv2, real_inner_self_eq_norm_sq]
    have hw31 : PeriodicSobolev.toLower (m₁ := 1) (by omega) w₃ = w₁ :=
      PeriodicSobolev.toLower_toLower _ _ w
    have hint_diff : (∫ x, ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega) u) x),
          periodicGradVec (PeriodicSobolev.toLower (by omega) w₃) x⟫_ℝ
          ∂(periodicBoxMeasure d L)) -
        (∫ x, ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega) v) x),
          periodicGradVec (PeriodicSobolev.toLower (by omega) w₃) x⟫_ℝ
          ∂(periodicBoxMeasure d L)) =
        ∫ x, ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega) u) x) -
            flux (periodicGradVec (PeriodicSobolev.toLower (by omega) v) x),
          periodicGradVec w₁ x⟫_ℝ ∂(periodicBoxMeasure d L) := by
      rw [← integral_sub hint_u hint_v]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hw31, inner_sub_left])
    linarith [congr_arg (ε ^ 2 * ·) hlap]
  have hflux_lb : -periodicGradEnergy d L w₁ ≤
      ∫ x, ⟪flux (periodicGradVec (PeriodicSobolev.toLower (by omega) u) x) -
          flux (periodicGradVec (PeriodicSobolev.toLower (by omega) v) x),
        periodicGradVec w₁ x⟫_ℝ ∂(periodicBoxMeasure d L) := by
    have hae_sub : (fun x ↦ periodicGradVec w₁ x) =ᵐ[periodicBoxMeasure d L]
        fun x ↦ periodicGradVec (PeriodicSobolev.toLower (by omega) u) x -
          periodicGradVec (PeriodicSobolev.toLower (by omega) v) x := by
      have huv1 : w₁ = PeriodicSobolev.toLower (m₁ := 1) (by omega) u -
          PeriodicSobolev.toLower (m₁ := 1) (by omega) v :=
        map_sub (PeriodicSobolev.toLower (m₁ := 1) (by omega)) u v
      rw [huv1]; exact periodicGradVec_sub_ae _ _
    have hw31 : PeriodicSobolev.toLower (m₁ := 1) (by omega) w₃ = w₁ :=
      PeriodicSobolev.toLower_toLower _ _ w
    have hint_rhs : Integrable (fun x ↦ ⟪flux (periodicGradVec
          (PeriodicSobolev.toLower (by omega) u) x) -
        flux (periodicGradVec (PeriodicSobolev.toLower (by omega) v) x),
        periodicGradVec w₁ x⟫_ℝ) (periodicBoxMeasure d L) := by
      refine (hint_u.sub hint_v).congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, hw31, inner_sub_left]
    have hmono := integral_mono_ae (integrable_norm_sq_periodicGradVec w₁).neg hint_rhs
      (hae_sub.mono fun x hx ↦ by
        dsimp only [Pi.neg_apply] at hx ⊢; rw [hx]; exact hflux_lip _ _)
    simp only [Pi.neg_apply] at hmono
    rwa [integral_neg, integral_norm_sq_periodicGradVec_eq_periodicGradEnergy] at hmono
  have hgrad_le : periodicGradEnergy d L w₁ ≤
      ‖PeriodicSobolev.toL2 w‖ * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 w₂)‖ := by
    have hibp := inner_toL2_periodicLaplacianL_eq_neg_periodicGradEnergy d L w₂
    have hw21 : PeriodicSobolev.toLower (m₁ := 1) (by omega) w₂ = w₁ :=
      PeriodicSobolev.toLower_toLower _ _ w
    have hw20 : PeriodicSobolev.toL2 w₂ = PeriodicSobolev.toL2 w :=
      PeriodicSobolev.toL2_toLower (m₁ := 2) (by omega) w
    rw [hw21, hw20] at hibp
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (PeriodicSobolev.toL2 w)
      (PeriodicSobolev.toL2 (periodicLaplacianL d L 0 w₂)))
    linarith
  rw [hwL2]; nth_rw 2 [hw3_eq]; rw [hpair]
  have h4pos : 0 < 4 * ε ^ 2 := by positivity
  refine le_of_mul_le_mul_left (a := 4 * ε ^ 2) ?_ h4pos
  have hlhs : (4 * ε ^ 2) * (-(4 * ε ^ 2)⁻¹ * ‖PeriodicSobolev.toL2 w‖ ^ 2) =
      -‖PeriodicSobolev.toL2 w‖ ^ 2 := by field_simp [hε]
  rw [hlhs]
  nlinarith [sq_nonneg (2 * ε ^ 2 * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 w₂)‖ -
    ‖PeriodicSobolev.toL2 w‖), hflux_lb, hgrad_le]

/-- Global one-sided monotonicity lower bound for `mbeSlopeChemPotL2` on `PeriodicSobolev d L 4`
($d \le 3$, $\varepsilon \ne 0$):
$-\frac{1}{4\varepsilon^2}\|u - v\|_{L^2}^2 \le \langle \mu_{M,\mathrm{slope}}(u) -
\mu_{M,\mathrm{slope}}(v), u - v \rangle_{L^2}$. -/
theorem mbeSlopeChemPotL2_oneSidedLipschitz (hd : d ≤ 3) {ε : ℝ} (hε : ε ≠ 0)
    (u v : PeriodicSobolev d L 4) :
    -(4 * ε ^ 2)⁻¹ * ‖PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v‖ ^ 2 ≤
      ⟪mbeSlopeChemPotL2 (d := d) (L := L) hd ε u -
          mbeSlopeChemPotL2 (d := d) (L := L) hd ε v,
        PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v⟫_ℝ :=
  mbeChemPotL2_oneSidedLipschitz_of_flux hd hε continuous_mbeSlopeFlux
    mbeSlopeFlux_oneSidedLipschitz (inner_mbeSlopeChemPotL2_toL2 hd ε) u v

/-- Global one-sided monotonicity lower bound for `mbeNoSlopeChemPotL2` on `PeriodicSobolev d L 4`
($d \le 3$, $\varepsilon \ne 0$):
$-\frac{1}{4\varepsilon^2}\|u - v\|_{L^2}^2 \le \langle \mu_{M,\mathrm{noSlope}}(u) -
\mu_{M,\mathrm{noSlope}}(v), u - v \rangle_{L^2}$. -/
theorem mbeNoSlopeChemPotL2_oneSidedLipschitz (hd : d ≤ 3) {ε : ℝ} (hε : ε ≠ 0)
    (u v : PeriodicSobolev d L 4) :
    -(4 * ε ^ 2)⁻¹ * ‖PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v‖ ^ 2 ≤
      ⟪mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε u -
          mbeNoSlopeChemPotL2 (d := d) (L := L) hd ε v,
        PeriodicSobolev.toL2 u - PeriodicSobolev.toL2 v⟫_ℝ :=
  mbeChemPotL2_oneSidedLipschitz_of_flux hd hε continuous_mbeNoSlopeFlux
    mbeNoSlopeFlux_oneSidedLipschitz (inner_mbeNoSlopeChemPotL2_toL2 hd ε) u v

end ChemicalPotentialsAndDissipation

end Papers.arxiv_2310_00824
