module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stepien, Krzysztof Pomorski,
   "Bogomolny approach in description of superconducting structures", arXiv:2308.09172 (v1),
   https://arxiv.org/abs/2308.09172v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# 2D Static Gauged Ginzburg–Landau Bogomolny Bound and Abrikosov Radial ODE

This module formalizes the two-dimensional static gauged Ginzburg–Landau (Abelian Higgs)
Bogomolny analysis of Łukasz T. Stępień and Krzysztof Pomorski (*Bogomolny approach in
description of superconducting structures*):

1. Coordinate partial derivatives, magnetic field $B_z = \partial_x A_y - \partial_y A_x$,
   charge-$2e$ gauge-covariant derivatives $D_x \psi, D_y \psi$, and the static 2D
   Ginzburg–Landau Hamiltonian density $\mathcal{H}$.
2. Pointwise 2D Bogomolny identities for both signs ($\pm$), the first-order Bogomolny
   equations, the topological energy lower bound $H \ge 2 e \eta^2 |\int B_z\,d^2x|$ at
   critical coupling $\beta = 8 e^2$ with saturation characterization, and the magnetic
   flux-quantization corollary $H \ge 2 \pi |n| \eta^2$.
3. The radially symmetric Abrikosov vortex ansatz, reduction of the 2D Bogomolny equations
   to the coupled radial first-order ODE system for $(f(r), \alpha(r))$, and verification
   of the small-$r$ leading magnetic field value $B_z(0) = 1 / (4 e \lambda^2)$.

All declarations live in `Papers.arxiv_2308_09172` and use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2308_09172

open MeasureTheory Filter
open scoped Topology

/-! ### 1. 2D Partial Derivatives, Covariant Derivatives, and Static Hamiltonian -/

/-- Partial derivative along the first coordinate on `ℝ × ℝ` for complex-valued fields. -/
noncomputable def partialX (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun t ↦ f (t, p.2)) p.1

/-- Unapplied definitional unfolding for `partialX`. -/
theorem partialX_def :
    partialX = fun (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦ deriv (fun t ↦ f (t, p.2)) p.1 := by
  unfold partialX; rfl

/-- Evaluation formula for `partialX`. -/
@[simp] theorem partialX_apply (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX f p = deriv (fun t ↦ f (t, p.2)) p.1 := by
  unfold partialX; rfl

/-- Partial derivative along the second coordinate on `ℝ × ℝ` for complex-valued fields. -/
noncomputable def partialY (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun t ↦ f (p.1, t)) p.2

/-- Unapplied definitional unfolding for `partialY`. -/
theorem partialY_def :
    partialY = fun (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦ deriv (fun t ↦ f (p.1, t)) p.2 := by
  unfold partialY; rfl

/-- Evaluation formula for `partialY`. -/
@[simp] theorem partialY_apply (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialY f p = deriv (fun t ↦ f (p.1, t)) p.2 := by
  unfold partialY; rfl

/-- Partial derivative along the first coordinate on `ℝ × ℝ` for real-valued fields. -/
noncomputable def partialRealX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ f (t, p.2)) p.1

/-- Unapplied definitional unfolding for `partialRealX`. -/
theorem partialRealX_def :
    partialRealX = fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦ deriv (fun t ↦ f (t, p.2)) p.1 := by
  unfold partialRealX; rfl

/-- Evaluation formula for `partialRealX`. -/
@[simp] theorem partialRealX_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRealX f p = deriv (fun t ↦ f (t, p.2)) p.1 := by
  unfold partialRealX; rfl

/-- Partial derivative along the second coordinate on `ℝ × ℝ` for real-valued fields. -/
noncomputable def partialRealY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ f (p.1, t)) p.2

/-- Unapplied definitional unfolding for `partialRealY`. -/
theorem partialRealY_def :
    partialRealY = fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦ deriv (fun t ↦ f (p.1, t)) p.2 := by
  unfold partialRealY; rfl

/-- Evaluation formula for `partialRealY`. -/
@[simp] theorem partialRealY_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRealY f p = deriv (fun t ↦ f (p.1, t)) p.2 := by
  unfold partialRealY; rfl

/-- Out-of-plane magnetic field $B_z = \partial_x A_y - \partial_y A_x$ in two dimensions. -/
noncomputable def magFieldZ (Ax Ay : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRealX Ay p - partialRealY Ax p

/-- Unapplied definitional unfolding for `magFieldZ`. -/
theorem magFieldZ_def :
    magFieldZ = fun (Ax Ay : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦ partialRealX Ay p - partialRealY Ax p := by
  unfold magFieldZ; rfl

/-- Evaluation formula for `magFieldZ`. -/
@[simp] theorem magFieldZ_apply (Ax Ay : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    magFieldZ Ax Ay p = partialRealX Ay p - partialRealY Ax p := by
  unfold magFieldZ; rfl

/-- Charge-$2e$ gauge-covariant derivative along the $x$-axis:
$D_x \psi = \partial_x \psi - 2 i e A_x \psi$. -/
noncomputable def covDerivX (e : ℝ) (Ax : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialX psi p - 2 * Complex.I * (e : ℂ) * (Ax p : ℂ) * psi p

/-- Unapplied definitional unfolding for `covDerivX`. -/
theorem covDerivX_def :
    covDerivX = fun (e : ℝ) (Ax : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦
      partialX psi p - 2 * Complex.I * (e : ℂ) * (Ax p : ℂ) * psi p := by
  unfold covDerivX; rfl

/-- Evaluation formula for `covDerivX`. -/
@[simp] theorem covDerivX_apply (e : ℝ) (Ax : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    covDerivX e Ax psi p = partialX psi p - 2 * Complex.I * (e : ℂ) * (Ax p : ℂ) * psi p := by
  unfold covDerivX; rfl

/-- Charge-$2e$ gauge-covariant derivative along the $y$-axis:
$D_y \psi = \partial_y \psi - 2 i e A_y \psi$. -/
noncomputable def covDerivY (e : ℝ) (Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialY psi p - 2 * Complex.I * (e : ℂ) * (Ay p : ℂ) * psi p

/-- Unapplied definitional unfolding for `covDerivY`. -/
theorem covDerivY_def :
    covDerivY = fun (e : ℝ) (Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦
      partialY psi p - 2 * Complex.I * (e : ℂ) * (Ay p : ℂ) * psi p := by
  unfold covDerivY; rfl

/-- Evaluation formula for `covDerivY`. -/
@[simp] theorem covDerivY_apply (e : ℝ) (Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    covDerivY e Ay psi p = partialY psi p - 2 * Complex.I * (e : ℂ) * (Ay p : ℂ) * psi p := by
  unfold covDerivY; rfl

/-- Static 2D gauged Ginzburg–Landau Hamiltonian density:
$\mathcal{H} = |D_x \psi|^2 + |D_y \psi|^2 + \frac{1}{2} B_z^2
+ \frac{\beta}{4}(|\psi|^2 - \eta^2)^2$. -/
noncomputable def glHamiltonian2D (e beta eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖covDerivX e Ax psi p‖ ^ 2 + ‖covDerivY e Ay psi p‖ ^ 2 +
    (1 / 2 : ℝ) * (magFieldZ Ax Ay p) ^ 2 + (beta / 4 : ℝ) * (‖psi p‖ ^ 2 - eta ^ 2) ^ 2

/-- Unapplied definitional unfolding for `glHamiltonian2D`. -/
theorem glHamiltonian2D_def :
    glHamiltonian2D = fun (e beta eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦
      ‖covDerivX e Ax psi p‖ ^ 2 + ‖covDerivY e Ay psi p‖ ^ 2 +
        (1 / 2 : ℝ) * (magFieldZ Ax Ay p) ^ 2 + (beta / 4 : ℝ) * (‖psi p‖ ^ 2 - eta ^ 2) ^ 2 := by
  unfold glHamiltonian2D; rfl

/-- Evaluation formula for `glHamiltonian2D`. -/
@[simp] theorem glHamiltonian2D_apply (e beta eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    glHamiltonian2D e beta eta Ax Ay psi p =
      ‖covDerivX e Ax psi p‖ ^ 2 + ‖covDerivY e Ay psi p‖ ^ 2 +
        (1 / 2 : ℝ) * (magFieldZ Ax Ay p) ^ 2 + (beta / 4 : ℝ) * (‖psi p‖ ^ 2 - eta ^ 2) ^ 2 := by
  unfold glHamiltonian2D; rfl

/-! ### 2. 2D Bogomolny Identity and Topological Energy Bound -/

/-- Out-of-plane curl of the gauge-invariant supercurrent density:
$\mathrm{Re}(i(\partial_y(\overline{\psi} D_x \psi)
- \partial_x(\overline{\psi} D_y \psi)))$. -/
noncomputable def supercurrentCurl2D (e : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (Complex.I * (partialY (fun q ↦ star (psi q) * covDerivX e Ax psi q) p -
    partialX (fun q ↦ star (psi q) * covDerivY e Ay psi q) p)).re

/-- Unapplied definitional unfolding for `supercurrentCurl2D`. -/
theorem supercurrentCurl2D_def :
    supercurrentCurl2D = fun (e : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦
      (Complex.I * (partialY (fun q ↦ star (psi q) * covDerivX e Ax psi q) p -
        partialX (fun q ↦ star (psi q) * covDerivY e Ay psi q) p)).re := by
  unfold supercurrentCurl2D; rfl

/-- Evaluation formula for `supercurrentCurl2D`. -/
@[simp] theorem supercurrentCurl2D_apply (e : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    supercurrentCurl2D e Ax Ay psi p =
      (Complex.I * (partialY (fun q ↦ star (psi q) * covDerivX e Ax psi q) p -
        partialX (fun q ↦ star (psi q) * covDerivY e Ay psi q) p)).re := by
  unfold supercurrentCurl2D; rfl

section CalculusHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_sliceX {g : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hg : HasFDerivAt g f' p) : HasDerivAt (fun t ↦ g (t, p.2)) (f' (1, 0)) p.1 := by
  have hcurve : HasFDerivAt (fun t : ℝ ↦ (t, p.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  simpa [Function.comp_def] using (hg.comp p.1 hcurve).hasDerivAt

private lemma hasDerivAt_sliceY {g : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hg : HasFDerivAt g f' p) : HasDerivAt (fun t ↦ g (p.1, t)) (f' (0, 1)) p.2 := by
  have hcurve : HasFDerivAt (fun t : ℝ ↦ (p.1, t))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  simpa [Function.comp_def] using (hg.comp p.2 hcurve).hasDerivAt

private lemma partial_second_info {g : ℝ × ℝ → E} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    DifferentiableAt ℝ (fun q ↦ deriv (fun t ↦ g (t, q.2)) q.1) p ∧
      DifferentiableAt ℝ (fun q ↦ deriv (fun t ↦ g (q.1, t)) q.2) p ∧
      deriv (fun t ↦ deriv (fun s ↦ g (s, t)) p.1) p.2 =
        fderiv ℝ (fderiv ℝ g) p (0, 1) (1, 0) ∧
      deriv (fun t ↦ deriv (fun s ↦ g (t, s)) p.2) p.1 =
        fderiv ℝ (fderiv ℝ g) p (1, 0) (0, 1) := by
  have hg' : ContDiffAt ℝ ((1 : ℕ) + 1) g p := hg
  rw [contDiffAt_succ_iff_hasFDerivAt] at hg'
  rcases hg' with ⟨f', ⟨u, hu, hfu⟩, hf'1⟩
  have hf' : ∀ᶠ q in 𝓝 p, HasFDerivAt g (f' q) q := Filter.eventually_of_mem hu hfu
  have hf'd : DifferentiableAt ℝ f' p := hf'1.differentiableAt (by norm_num)
  have heqX : (fun q ↦ deriv (fun t ↦ g (t, q.2)) q.1) =ᶠ[𝓝 p] fun q ↦ f' q (1, 0) :=
    hf'.mono fun q hq ↦ (hasDerivAt_sliceX hq).deriv
  have heqY : (fun q ↦ deriv (fun t ↦ g (q.1, t)) q.2) =ᶠ[𝓝 p] fun q ↦ f' q (0, 1) :=
    hf'.mono fun q hq ↦ (hasDerivAt_sliceY hq).deriv
  have happX : DifferentiableAt ℝ (fun q ↦ f' q (1, 0)) p := by
    change DifferentiableAt ℝ ((ContinuousLinearMap.apply ℝ E (1, 0)) ∘ f') p
    exact ((ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp p
      hf'd.hasFDerivAt).differentiableAt
  have happY : DifferentiableAt ℝ (fun q ↦ f' q (0, 1)) p := by
    change DifferentiableAt ℝ ((ContinuousLinearMap.apply ℝ E (0, 1)) ∘ f') p
    exact ((ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp p
      hf'd.hasFDerivAt).differentiableAt
  have hclmX : fderiv ℝ (fun q ↦ f' q (1, 0)) p =
      (ContinuousLinearMap.apply ℝ E (1, 0)).comp (fderiv ℝ f' p) := by
    have h1 := ((ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp p hf'd.hasFDerivAt)
    simpa [Function.comp_def] using h1.fderiv
  have hclmY : fderiv ℝ (fun q ↦ f' q (0, 1)) p =
      (ContinuousLinearMap.apply ℝ E (0, 1)).comp (fderiv ℝ f' p) := by
    have h1 := ((ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp p hf'd.hasFDerivAt)
    simpa [Function.comp_def] using h1.fderiv
  have hYX : deriv (fun t ↦ deriv (fun s ↦ g (s, t)) p.1) p.2 =
      fderiv ℝ f' p (0, 1) (1, 0) := by
    have h1 : (fun t ↦ deriv (fun s ↦ g (s, t)) p.1) =ᶠ[𝓝 p.2] fun t ↦ f' (p.1, t) (1, 0) :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually heqX).mono fun _ h ↦ h
    rw [h1.deriv_eq, (hasDerivAt_sliceY happX.hasFDerivAt).deriv, hclmX]
    rfl
  have hXY : deriv (fun t ↦ deriv (fun s ↦ g (t, s)) p.2) p.1 =
      fderiv ℝ f' p (1, 0) (0, 1) := by
    have h1 : (fun t ↦ deriv (fun s ↦ g (t, s)) p.2) =ᶠ[𝓝 p.1] fun t ↦ f' (t, p.2) (0, 1) :=
      ((continuous_id.prodMk continuous_const).continuousAt.eventually heqY).mono fun _ h ↦ h
    rw [h1.deriv_eq, (hasDerivAt_sliceX happY.hasFDerivAt).deriv, hclmY]
    rfl
  have hfeq : fderiv ℝ g =ᶠ[𝓝 p] f' := hf'.mono fun q hq ↦ hq.fderiv
  rw [hfeq.fderiv_eq]
  exact ⟨happX.congr_of_eventuallyEq heqX, happY.congr_of_eventuallyEq heqY, hYX, hXY⟩

private lemma mixed_partial_eq {g : ℝ × ℝ → E} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    deriv (fun t ↦ deriv (fun s ↦ g (t, s)) p.2) p.1 =
      deriv (fun t ↦ deriv (fun s ↦ g (s, t)) p.1) p.2 := by
  rcases partial_second_info hg with ⟨_, _, h1, h2⟩
  rw [h2, h1, (hg.isSymmSndFDerivAt (by norm_num)).eq]

end CalculusHelpers

private lemma hasDerivAt_ofReal {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (g t : ℂ)) (g' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg

private lemma hasDerivAt_partialX {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hpsi : DifferentiableAt ℝ psi p) :
    HasDerivAt (fun t ↦ psi (t, p.2)) (partialX psi p) p.1 := by
  have h := hasDerivAt_sliceX hpsi.hasFDerivAt
  rwa [partialX_apply, h.deriv]

private lemma hasDerivAt_partialY {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hpsi : DifferentiableAt ℝ psi p) :
    HasDerivAt (fun t ↦ psi (p.1, t)) (partialY psi p) p.2 := by
  have h := hasDerivAt_sliceY hpsi.hasFDerivAt
  rwa [partialY_apply, h.deriv]

private lemma hasDerivAt_partialRealX {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t ↦ f (t, p.2)) (partialRealX f p) p.1 := by
  have h := hasDerivAt_sliceX hf.hasFDerivAt
  rwa [partialRealX_apply, h.deriv]

private lemma hasDerivAt_partialRealY {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t ↦ f (p.1, t)) (partialRealY f p) p.2 := by
  have h := hasDerivAt_sliceY hf.hasFDerivAt
  rwa [partialRealY_apply, h.deriv]

private lemma hasDerivAt_star_sliceX {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hpsi : DifferentiableAt ℝ psi p) :
    HasDerivAt (fun t ↦ star (psi (t, p.2))) (star (partialX psi p)) p.1 := by
  convert Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_partialX hpsi) using 2
  · rfl
  · rfl

private lemma hasDerivAt_star_sliceY {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hpsi : DifferentiableAt ℝ psi p) :
    HasDerivAt (fun t ↦ star (psi (p.1, t))) (star (partialY psi p)) p.2 := by
  convert Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_partialY hpsi) using 2
  · rfl
  · rfl

private lemma supercurrentCurl2D_expand {e : ℝ} {Ax Ay : ℝ × ℝ → ℝ} {psi : ℝ × ℝ → ℂ}
    {p : ℝ × ℝ} (hpsi : ContDiffAt ℝ 2 psi p) (hAx : ContDiffAt ℝ 2 Ax p)
    (hAy : ContDiffAt ℝ 2 Ay p) :
    supercurrentCurl2D e Ax Ay psi p =
      (Complex.I * (star (partialY psi p) * covDerivX e Ax psi p -
        star (partialX psi p) * covDerivY e Ay psi p +
        star (psi p) * (2 * Complex.I * (e : ℂ) * ((magFieldZ Ax Ay p : ℂ) * psi p +
          (Ay p : ℂ) * partialX psi p - (Ax p : ℂ) * partialY psi p)))).re := by
  have hpsi1 : DifferentiableAt ℝ psi p := hpsi.differentiableAt (by norm_num)
  have hAx1 : DifferentiableAt ℝ Ax p := hAx.differentiableAt (by norm_num)
  have hAy1 : DifferentiableAt ℝ Ay p := hAy.differentiableAt (by norm_num)
  have hpx_psi := hasDerivAt_partialX hpsi1
  have hpy_psi := hasDerivAt_partialY hpsi1
  have hpx_Ay := hasDerivAt_ofReal (hasDerivAt_partialRealX hAy1)
  have hpy_Ax := hasDerivAt_ofReal (hasDerivAt_partialRealY hAx1)
  have hpx_dY := hasDerivAt_partialX (partial_second_info hpsi).2.1
  have hpy_dX := hasDerivAt_partialY (partial_second_info hpsi).1
  have hcovY_x : HasDerivAt (fun t ↦ covDerivY e Ay psi (t, p.2))
      (partialX (partialY psi) p - 2 * Complex.I * (e : ℂ) *
        ((partialRealX Ay p : ℂ) * psi p + (Ay p : ℂ) * partialX psi p)) p.1 := by
    convert hpx_dY.sub ((hpx_Ay.mul hpx_psi).const_mul (2 * Complex.I * (e : ℂ))) using 2
    · simp [covDerivY, partialY_apply]; ring
    · rw [partialY_def]
  have hcovX_y : HasDerivAt (fun t ↦ covDerivX e Ax psi (p.1, t))
      (partialY (partialX psi) p - 2 * Complex.I * (e : ℂ) *
        ((partialRealY Ax p : ℂ) * psi p + (Ax p : ℂ) * partialY psi p)) p.2 := by
    convert hpy_dX.sub ((hpy_Ax.mul hpy_psi).const_mul (2 * Complex.I * (e : ℂ))) using 2
    · simp [covDerivX, partialX_apply]; ring
    · rw [partialX_def]
  have hd1 : partialY (fun q ↦ star (psi q) * covDerivX e Ax psi q) p =
      star (partialY psi p) * covDerivX e Ax psi p +
        star (psi p) * (partialY (partialX psi) p - 2 * Complex.I * (e : ℂ) *
          ((partialRealY Ax p : ℂ) * psi p + (Ax p : ℂ) * partialY psi p)) :=
    ((hasDerivAt_star_sliceY hpsi1).mul hcovX_y).deriv
  have hd2 : partialX (fun q ↦ star (psi q) * covDerivY e Ay psi q) p =
      star (partialX psi p) * covDerivY e Ay psi p +
        star (psi p) * (partialX (partialY psi) p - 2 * Complex.I * (e : ℂ) *
          ((partialRealX Ay p : ℂ) * psi p + (Ay p : ℂ) * partialX psi p)) :=
    ((hasDerivAt_star_sliceX hpsi1).mul hcovY_x).deriv
  have hmix : partialX (partialY psi) p = partialY (partialX psi) p := mixed_partial_eq hpsi
  simp only [supercurrentCurl2D_apply, hd1, hd2, magFieldZ_apply, hmix, Complex.ofReal_sub]
  congr 2
  ring

private lemma complex_norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Pointwise 2D Bogomolny identity (`+` branch) for the static gauged Ginzburg–Landau
Hamiltonian density. -/
theorem bogomolnyIdentity2DPos (e beta eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) (hpsi : ContDiffAt ℝ 2 psi p) (hAx : ContDiffAt ℝ 2 Ax p)
    (hAy : ContDiffAt ℝ 2 Ay p) :
    glHamiltonian2D e beta eta Ax Ay psi p =
      ‖covDerivX e Ax psi p + Complex.I * covDerivY e Ay psi p‖ ^ 2 +
        (1 / 2 : ℝ) * (magFieldZ Ax Ay p + 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 +
        2 * e * eta ^ 2 * magFieldZ Ax Ay p +
        ((beta - 8 * e ^ 2) / 4) * (‖psi p‖ ^ 2 - eta ^ 2) ^ 2 +
        supercurrentCurl2D e Ax Ay psi p := by
  rw [supercurrentCurl2D_expand hpsi hAx hAy]
  simp only [glHamiltonian2D_apply, covDerivX_apply, covDerivY_apply, magFieldZ_apply,
    complex_norm_sq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Pointwise 2D Bogomolny identity (`-` branch) for the static gauged Ginzburg–Landau
Hamiltonian density. -/
theorem bogomolnyIdentity2DNeg (e beta eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) (hpsi : ContDiffAt ℝ 2 psi p) (hAx : ContDiffAt ℝ 2 Ax p)
    (hAy : ContDiffAt ℝ 2 Ay p) :
    glHamiltonian2D e beta eta Ax Ay psi p =
      ‖covDerivX e Ax psi p - Complex.I * covDerivY e Ay psi p‖ ^ 2 +
        (1 / 2 : ℝ) * (magFieldZ Ax Ay p - 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 -
        2 * e * eta ^ 2 * magFieldZ Ax Ay p +
        ((beta - 8 * e ^ 2) / 4) * (‖psi p‖ ^ 2 - eta ^ 2) ^ 2 -
        supercurrentCurl2D e Ax Ay psi p := by
  rw [supercurrentCurl2D_expand hpsi hAx hAy]
  simp only [glHamiltonian2D_apply, covDerivX_apply, covDerivY_apply, magFieldZ_apply,
    complex_norm_sq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- First-order 2D Bogomolny (BPS) equations (`+` sign branch) at a point `p : ℝ × ℝ`. -/
def IsBogomolny2DPos (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  covDerivX e Ax psi p + Complex.I * covDerivY e Ay psi p = 0 ∧
    magFieldZ Ax Ay p = -2 * e * (‖psi p‖ ^ 2 - eta ^ 2)

/-- Unapplied definitional unfolding for `IsBogomolny2DPos`. -/
theorem isBogomolny2DPos_def :
    IsBogomolny2DPos = fun (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦
      covDerivX e Ax psi p + Complex.I * covDerivY e Ay psi p = 0 ∧
        magFieldZ Ax Ay p = -2 * e * (‖psi p‖ ^ 2 - eta ^ 2) := by
  unfold IsBogomolny2DPos; rfl

/-- Characterization lemma for `IsBogomolny2DPos`. -/
@[simp] theorem isBogomolny2DPos_iff (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    IsBogomolny2DPos e eta Ax Ay psi p ↔
      covDerivX e Ax psi p + Complex.I * covDerivY e Ay psi p = 0 ∧
        magFieldZ Ax Ay p = -2 * e * (‖psi p‖ ^ 2 - eta ^ 2) := by
  unfold IsBogomolny2DPos; rfl

/-- First-order 2D Bogomolny (BPS) equations (`-` sign branch) at a point `p : ℝ × ℝ`. -/
def IsBogomolny2DNeg (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  covDerivX e Ax psi p - Complex.I * covDerivY e Ay psi p = 0 ∧
    magFieldZ Ax Ay p = 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)

/-- Unapplied definitional unfolding for `IsBogomolny2DNeg`. -/
theorem isBogomolny2DNeg_def :
    IsBogomolny2DNeg = fun (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦
      covDerivX e Ax psi p - Complex.I * covDerivY e Ay psi p = 0 ∧
        magFieldZ Ax Ay p = 2 * e * (‖psi p‖ ^ 2 - eta ^ 2) := by
  unfold IsBogomolny2DNeg; rfl

/-- Characterization lemma for `IsBogomolny2DNeg`. -/
@[simp] theorem isBogomolny2DNeg_iff (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    IsBogomolny2DNeg e eta Ax Ay psi p ↔
      covDerivX e Ax psi p - Complex.I * covDerivY e Ay psi p = 0 ∧
        magFieldZ Ax Ay p = 2 * e * (‖psi p‖ ^ 2 - eta ^ 2) := by
  unfold IsBogomolny2DNeg; rfl

private noncomputable def bogomolnyResidualPos (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖covDerivX e Ax psi p + Complex.I * covDerivY e Ay psi p‖ ^ 2 +
    (1 / 2 : ℝ) * (magFieldZ Ax Ay p + 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2

private noncomputable def bogomolnyResidualNeg (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖covDerivX e Ax psi p - Complex.I * covDerivY e Ay psi p‖ ^ 2 +
    (1 / 2 : ℝ) * (magFieldZ Ax Ay p - 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2

private lemma bogomolnyResidualPos_nonneg (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : 0 ≤ bogomolnyResidualPos e eta Ax Ay psi p := by
  unfold bogomolnyResidualPos; positivity

private lemma bogomolnyResidualNeg_nonneg (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : 0 ≤ bogomolnyResidualNeg e eta Ax Ay psi p := by
  unfold bogomolnyResidualNeg; positivity

private lemma bogomolnyResidualPos_eq_zero_iff (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    bogomolnyResidualPos e eta Ax Ay psi p = 0 ↔ IsBogomolny2DPos e eta Ax Ay psi p := by
  unfold bogomolnyResidualPos
  rw [isBogomolny2DPos_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num⟩
  have h1 : ‖covDerivX e Ax psi p + Complex.I * covDerivY e Ay psi p‖ ^ 2 ≤ 0 := by
    have : 0 ≤ (1 / 2 : ℝ) * (magFieldZ Ax Ay p + 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 := by
      positivity
    linarith
  have h2 : (magFieldZ Ax Ay p + 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 ≤ 0 := by
    have : 0 ≤ ‖covDerivX e Ax psi p + Complex.I * covDerivY e Ay psi p‖ ^ 2 := by positivity
    linarith
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))),
    by linarith [sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))]⟩

private lemma bogomolnyResidualNeg_eq_zero_iff (e eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    bogomolnyResidualNeg e eta Ax Ay psi p = 0 ↔ IsBogomolny2DNeg e eta Ax Ay psi p := by
  unfold bogomolnyResidualNeg
  rw [isBogomolny2DNeg_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num⟩
  have h1 : ‖covDerivX e Ax psi p - Complex.I * covDerivY e Ay psi p‖ ^ 2 ≤ 0 := by
    have : 0 ≤ (1 / 2 : ℝ) * (magFieldZ Ax Ay p - 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 := by
      positivity
    linarith
  have h2 : (magFieldZ Ax Ay p - 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 ≤ 0 := by
    have : 0 ≤ ‖covDerivX e Ax psi p - Complex.I * covDerivY e Ay psi p‖ ^ 2 := by positivity
    linarith
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))),
    by linarith [sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))]⟩

private lemma bogomolnyResidualPos_continuous {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ}
    {psi : ℝ × ℝ → ℂ} (hpsi : ContDiff ℝ 2 psi) (hAx : ContDiff ℝ 2 Ax)
    (hAy : ContDiff ℝ 2 Ay) : Continuous (bogomolnyResidualPos e eta Ax Ay psi) := by
  have hpx : Continuous (partialX psi) := by
    rw [partialX_def]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (partial_second_info hpsi.contDiffAt).1.continuousAt
  have hpy : Continuous (partialY psi) := by
    rw [partialY_def]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (partial_second_info hpsi.contDiffAt).2.1.continuousAt
  have hpAy : Continuous (partialRealX Ay) := by
    rw [partialRealX_def]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (partial_second_info hAy.contDiffAt).1.continuousAt
  have hpAx : Continuous (partialRealY Ax) := by
    rw [partialRealY_def]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (partial_second_info hAx.contDiffAt).2.1.continuousAt
  have h1 := hpsi.continuous; have h2 := hAx.continuous; have h3 := hAy.continuous
  have heq : bogomolnyResidualPos e eta Ax Ay psi = fun p ↦
      ‖partialX psi p - 2 * Complex.I * (e : ℂ) * (Ax p : ℂ) * psi p +
        Complex.I * (partialY psi p - 2 * Complex.I * (e : ℂ) * (Ay p : ℂ) * psi p)‖ ^ 2 +
      (1 / 2 : ℝ) * (partialRealX Ay p - partialRealY Ax p +
        2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 := by
    funext p; unfold bogomolnyResidualPos
    simp only [covDerivX_apply, covDerivY_apply, magFieldZ_apply]
  rw [heq]; fun_prop

private lemma bogomolnyResidualNeg_continuous {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ}
    {psi : ℝ × ℝ → ℂ} (hpsi : ContDiff ℝ 2 psi) (hAx : ContDiff ℝ 2 Ax)
    (hAy : ContDiff ℝ 2 Ay) : Continuous (bogomolnyResidualNeg e eta Ax Ay psi) := by
  have hpx : Continuous (partialX psi) := by
    rw [partialX_def]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (partial_second_info hpsi.contDiffAt).1.continuousAt
  have hpy : Continuous (partialY psi) := by
    rw [partialY_def]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (partial_second_info hpsi.contDiffAt).2.1.continuousAt
  have hpAy : Continuous (partialRealX Ay) := by
    rw [partialRealX_def]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (partial_second_info hAy.contDiffAt).1.continuousAt
  have hpAx : Continuous (partialRealY Ax) := by
    rw [partialRealY_def]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (partial_second_info hAx.contDiffAt).2.1.continuousAt
  have h1 := hpsi.continuous; have h2 := hAx.continuous; have h3 := hAy.continuous
  have heq : bogomolnyResidualNeg e eta Ax Ay psi = fun p ↦
      ‖partialX psi p - 2 * Complex.I * (e : ℂ) * (Ax p : ℂ) * psi p -
        Complex.I * (partialY psi p - 2 * Complex.I * (e : ℂ) * (Ay p : ℂ) * psi p)‖ ^ 2 +
      (1 / 2 : ℝ) * (partialRealX Ay p - partialRealY Ax p -
        2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 := by
    funext p; unfold bogomolnyResidualNeg
    simp only [covDerivX_apply, covDerivY_apply, magFieldZ_apply]
  rw [heq]; fun_prop

private lemma bogomolnyResidualPos_eq_sub {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ}
    {psi : ℝ × ℝ → ℂ} (hpsi : ContDiff ℝ 2 psi) (hAx : ContDiff ℝ 2 Ax)
    (hAy : ContDiff ℝ 2 Ay) (p : ℝ × ℝ) :
    bogomolnyResidualPos e eta Ax Ay psi p =
      glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p -
        2 * e * eta ^ 2 * magFieldZ Ax Ay p - supercurrentCurl2D e Ax Ay psi p := by
  have hid := bogomolnyIdentity2DPos e (8 * e ^ 2) eta Ax Ay psi p
    hpsi.contDiffAt hAx.contDiffAt hAy.contDiffAt
  unfold bogomolnyResidualPos; linarith

private lemma bogomolnyResidualNeg_eq_sub {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ}
    {psi : ℝ × ℝ → ℂ} (hpsi : ContDiff ℝ 2 psi) (hAx : ContDiff ℝ 2 Ax)
    (hAy : ContDiff ℝ 2 Ay) (p : ℝ × ℝ) :
    bogomolnyResidualNeg e eta Ax Ay psi p =
      glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p +
        2 * e * eta ^ 2 * magFieldZ Ax Ay p + supercurrentCurl2D e Ax Ay psi p := by
  have hid := bogomolnyIdentity2DNeg e (8 * e ^ 2) eta Ax Ay psi p
    hpsi.contDiffAt hAx.contDiffAt hAy.contDiffAt
  unfold bogomolnyResidualNeg; linarith

/-- Topological Bogomolny energy lower bound at critical coupling $\beta = 8 e^2$:
$H = \int_{\mathbb{R}^2} \mathcal{H}\,d^2x
  \ge 2 e \eta^2 \left|\int_{\mathbb{R}^2} B_z\,d^2x\right|$
whenever the boundary supercurrent curl integrates to zero. -/
theorem bogomolnyEnergyBound2D {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ} {psi : ℝ × ℝ → ℂ}
    (he : 0 ≤ e) (hpsi : ContDiff ℝ 2 psi) (hAx : ContDiff ℝ 2 Ax) (hAy : ContDiff ℝ 2 Ay)
    (hH_int : Integrable (glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi))
    (hB_int : Integrable (magFieldZ Ax Ay))
    (hJ_int : Integrable (supercurrentCurl2D e Ax Ay psi))
    (hJ_zero : ∫ p : ℝ × ℝ, supercurrentCurl2D e Ax Ay psi p = 0) :
    2 * e * eta ^ 2 * |∫ p : ℝ × ℝ, magFieldZ Ax Ay p| ≤
      ∫ p : ℝ × ℝ, glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p := by
  have hle_pos : 2 * e * eta ^ 2 * ∫ p : ℝ × ℝ, magFieldZ Ax Ay p ≤
      ∫ p : ℝ × ℝ, glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p := by
    have hmono := integral_mono
      (f := fun p ↦ 2 * e * eta ^ 2 * magFieldZ Ax Ay p + supercurrentCurl2D e Ax Ay psi p)
      (g := glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi)
      ((hB_int.const_mul (2 * e * eta ^ 2)).add hJ_int) hH_int
      fun p ↦ by
        have hres := bogomolnyResidualPos_nonneg e eta Ax Ay psi p
        rw [bogomolnyResidualPos_eq_sub hpsi hAx hAy p] at hres; linarith
    have hlhs : ∫ p : ℝ × ℝ, (2 * e * eta ^ 2 * magFieldZ Ax Ay p +
        supercurrentCurl2D e Ax Ay psi p) =
        2 * e * eta ^ 2 * ∫ p : ℝ × ℝ, magFieldZ Ax Ay p := by
      rw [integral_add (f := fun p ↦ 2 * e * eta ^ 2 * magFieldZ Ax Ay p)
        (g := supercurrentCurl2D e Ax Ay psi) (hB_int.const_mul _) hJ_int,
        integral_const_mul, hJ_zero, add_zero]
    linarith [hmono, hlhs]
  have hle_neg : -(2 * e * eta ^ 2 * ∫ p : ℝ × ℝ, magFieldZ Ax Ay p) ≤
      ∫ p : ℝ × ℝ, glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p := by
    have hmono := integral_mono
      (f := fun p ↦ -(2 * e * eta ^ 2 * magFieldZ Ax Ay p) - supercurrentCurl2D e Ax Ay psi p)
      (g := glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi)
      ((hB_int.const_mul (2 * e * eta ^ 2)).neg.sub hJ_int) hH_int
      fun p ↦ by
        have hres := bogomolnyResidualNeg_nonneg e eta Ax Ay psi p
        rw [bogomolnyResidualNeg_eq_sub hpsi hAx hAy p] at hres; linarith
    have hlhs : ∫ p : ℝ × ℝ, (-(2 * e * eta ^ 2 * magFieldZ Ax Ay p) -
        supercurrentCurl2D e Ax Ay psi p) =
        -(2 * e * eta ^ 2 * ∫ p : ℝ × ℝ, magFieldZ Ax Ay p) := by
      rw [integral_sub (f := fun p ↦ -(2 * e * eta ^ 2 * magFieldZ Ax Ay p))
        (g := supercurrentCurl2D e Ax Ay psi) (hB_int.const_mul _).neg hJ_int,
        integral_neg, integral_const_mul, hJ_zero, sub_zero]
    linarith [hmono, hlhs]
  have hc : 0 ≤ 2 * e * eta ^ 2 := by positivity
  rw [← abs_of_nonneg hc, ← abs_mul]
  exact abs_le.mpr ⟨by linarith, hle_pos⟩

/-- Saturation characterization (`+` branch, non-negative magnetic flux): at $\beta = 8 e^2$,
the Bogomolny energy bound is saturated iff `IsBogomolny2DPos` holds everywhere. -/
theorem bogomolnyEnergySaturationPos2D {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ} {psi : ℝ × ℝ → ℂ}
    (hpsi : ContDiff ℝ 2 psi) (hAx : ContDiff ℝ 2 Ax) (hAy : ContDiff ℝ 2 Ay)
    (hH_int : Integrable (glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi))
    (hB_int : Integrable (magFieldZ Ax Ay))
    (hJ_int : Integrable (supercurrentCurl2D e Ax Ay psi))
    (hJ_zero : ∫ p : ℝ × ℝ, supercurrentCurl2D e Ax Ay psi p = 0)
    (hflux : 0 ≤ ∫ p : ℝ × ℝ, magFieldZ Ax Ay p) :
    ∫ p : ℝ × ℝ, glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p =
      2 * e * eta ^ 2 * |∫ p : ℝ × ℝ, magFieldZ Ax Ay p| ↔
        ∀ p : ℝ × ℝ, IsBogomolny2DPos e eta Ax Ay psi p := by
  have heq : bogomolnyResidualPos e eta Ax Ay psi =
      fun p ↦ glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p -
        2 * e * eta ^ 2 * magFieldZ Ax Ay p - supercurrentCurl2D e Ax Ay psi p :=
    funext (bogomolnyResidualPos_eq_sub hpsi hAx hAy)
  have hres_int : Integrable (bogomolnyResidualPos e eta Ax Ay psi) := by
    rw [heq]; exact (hH_int.sub (hB_int.const_mul _)).sub hJ_int
  have hres_val : ∫ p : ℝ × ℝ, bogomolnyResidualPos e eta Ax Ay psi p =
      (∫ p : ℝ × ℝ, glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p) -
        2 * e * eta ^ 2 * ∫ p : ℝ × ℝ, magFieldZ Ax Ay p := by
    rw [heq,
      integral_sub
        (f := fun p ↦ glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p -
          2 * e * eta ^ 2 * magFieldZ Ax Ay p)
        (g := supercurrentCurl2D e Ax Ay psi) (hH_int.sub (hB_int.const_mul _)) hJ_int,
      integral_sub (f := glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi)
        (g := fun p ↦ 2 * e * eta ^ 2 * magFieldZ Ax Ay p) hH_int (hB_int.const_mul _),
      integral_const_mul, hJ_zero, sub_zero]
  have hae : (bogomolnyResidualPos e eta Ax Ay psi =ᵐ[volume] 0) ↔
      bogomolnyResidualPos e eta Ax Ay psi = 0 :=
    (bogomolnyResidualPos_continuous hpsi hAx hAy).ae_eq_iff_eq (μ := volume) continuous_const
  rw [abs_of_nonneg hflux, ← sub_eq_zero, ← hres_val,
    integral_eq_zero_iff_of_nonneg (bogomolnyResidualPos_nonneg e eta Ax Ay psi) hres_int,
    hae, funext_iff]
  exact forall_congr' fun p ↦ bogomolnyResidualPos_eq_zero_iff e eta Ax Ay psi p

/-- Saturation characterization (`-` branch, non-positive magnetic flux): at $\beta = 8 e^2$,
the Bogomolny energy bound is saturated iff `IsBogomolny2DNeg` holds everywhere. -/
theorem bogomolnyEnergySaturationNeg2D {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ} {psi : ℝ × ℝ → ℂ}
    (hpsi : ContDiff ℝ 2 psi) (hAx : ContDiff ℝ 2 Ax) (hAy : ContDiff ℝ 2 Ay)
    (hH_int : Integrable (glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi))
    (hB_int : Integrable (magFieldZ Ax Ay))
    (hJ_int : Integrable (supercurrentCurl2D e Ax Ay psi))
    (hJ_zero : ∫ p : ℝ × ℝ, supercurrentCurl2D e Ax Ay psi p = 0)
    (hflux : ∫ p : ℝ × ℝ, magFieldZ Ax Ay p ≤ 0) :
    ∫ p : ℝ × ℝ, glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p =
      2 * e * eta ^ 2 * |∫ p : ℝ × ℝ, magFieldZ Ax Ay p| ↔
        ∀ p : ℝ × ℝ, IsBogomolny2DNeg e eta Ax Ay psi p := by
  have heq : bogomolnyResidualNeg e eta Ax Ay psi =
      fun p ↦ glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p +
        2 * e * eta ^ 2 * magFieldZ Ax Ay p + supercurrentCurl2D e Ax Ay psi p :=
    funext (bogomolnyResidualNeg_eq_sub hpsi hAx hAy)
  have hres_int : Integrable (bogomolnyResidualNeg e eta Ax Ay psi) := by
    rw [heq]; exact (hH_int.add (hB_int.const_mul _)).add hJ_int
  have hres_val : ∫ p : ℝ × ℝ, bogomolnyResidualNeg e eta Ax Ay psi p =
      (∫ p : ℝ × ℝ, glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p) +
        2 * e * eta ^ 2 * ∫ p : ℝ × ℝ, magFieldZ Ax Ay p := by
    rw [heq,
      integral_add
        (f := fun p ↦ glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p +
          2 * e * eta ^ 2 * magFieldZ Ax Ay p)
        (g := supercurrentCurl2D e Ax Ay psi) (hH_int.add (hB_int.const_mul _)) hJ_int,
      integral_add (f := glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi)
        (g := fun p ↦ 2 * e * eta ^ 2 * magFieldZ Ax Ay p) hH_int (hB_int.const_mul _),
      integral_const_mul, hJ_zero, add_zero]
  have habs : 2 * e * eta ^ 2 * |∫ p : ℝ × ℝ, magFieldZ Ax Ay p| =
      -(2 * e * eta ^ 2 * ∫ p : ℝ × ℝ, magFieldZ Ax Ay p) := by
    rw [abs_of_nonpos hflux]; ring
  have hae : (bogomolnyResidualNeg e eta Ax Ay psi =ᵐ[volume] 0) ↔
      bogomolnyResidualNeg e eta Ax Ay psi = 0 :=
    (bogomolnyResidualNeg_continuous hpsi hAx hAy).ae_eq_iff_eq (μ := volume) continuous_const
  rw [habs, ← sub_eq_zero, sub_neg_eq_add, ← hres_val,
    integral_eq_zero_iff_of_nonneg (bogomolnyResidualNeg_nonneg e eta Ax Ay psi) hres_int,
    hae, funext_iff]
  exact forall_congr' fun p ↦ bogomolnyResidualNeg_eq_zero_iff e eta Ax Ay psi p

/-- Magnetic flux quantization algebra: when $\Phi = \int B_z\,d^2x = n \pi / e$ with $e > 0$,
the Bogomolny lower bound simplifies to $2 \pi |n| \eta^2$. -/
theorem bogomolnyFluxQuantization2D {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ} {n : ℤ}
    (he : 0 < e) (hflux : ∫ p : ℝ × ℝ, magFieldZ Ax Ay p = (n : ℝ) * Real.pi / e) :
    2 * e * eta ^ 2 * |∫ p : ℝ × ℝ, magFieldZ Ax Ay p| = 2 * Real.pi * |(n : ℝ)| * eta ^ 2 := by
  rw [hflux, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos he]
  have he_ne : e ≠ 0 := he.ne'
  field_simp

/-- Quantized Bogomolny energy lower bound $H \ge 2 \pi |n| \eta^2$ at critical coupling
$\beta = 8 e^2$ for quantized magnetic flux $\Phi = n \pi / e$. -/
theorem bogomolnyQuantizedEnergyBound2D {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ}
    {psi : ℝ × ℝ → ℂ} {n : ℤ} (he : 0 < e)
    (hpsi : ContDiff ℝ 2 psi) (hAx : ContDiff ℝ 2 Ax) (hAy : ContDiff ℝ 2 Ay)
    (hH_int : Integrable (glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi))
    (hB_int : Integrable (magFieldZ Ax Ay))
    (hJ_int : Integrable (supercurrentCurl2D e Ax Ay psi))
    (hJ_zero : ∫ p : ℝ × ℝ, supercurrentCurl2D e Ax Ay psi p = 0)
    (hflux : ∫ p : ℝ × ℝ, magFieldZ Ax Ay p = (n : ℝ) * Real.pi / e) :
    2 * Real.pi * |(n : ℝ)| * eta ^ 2 ≤
      ∫ p : ℝ × ℝ, glHamiltonian2D e (8 * e ^ 2) eta Ax Ay psi p := by
  rw [← bogomolnyFluxQuantization2D he hflux]
  exact bogomolnyEnergyBound2D he.le hpsi hAx hAy hH_int hB_int hJ_int hJ_zero

/-! ### 3. Abrikosov Radially Symmetric Vortex Ansatz and Radial ODE Reduction -/

/-- Euclidean radial distance $r(x, y) = \sqrt{x^2 + y^2}$ in two dimensions. -/
noncomputable def rad2D (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- Unapplied definitional unfolding for `rad2D`. -/
theorem rad2D_def : rad2D = fun (p : ℝ × ℝ) ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  unfold rad2D; rfl

/-- Evaluation formula for `rad2D`. -/
@[simp] theorem rad2D_apply (p : ℝ × ℝ) : rad2D p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  unfold rad2D; rfl

/-- Unit azimuthal phase factor $e^{i\theta} = (x + i y) / r$ on $\mathbb{R}^2 \setminus \{0\}$. -/
noncomputable def unitPhase2D (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / (rad2D p : ℂ)

/-- Unapplied definitional unfolding for `unitPhase2D`. -/
theorem unitPhase2D_def :
    unitPhase2D = fun (p : ℝ × ℝ) ↦ ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / (rad2D p : ℂ) := by
  unfold unitPhase2D; rfl

/-- Evaluation formula for `unitPhase2D`. -/
@[simp] theorem unitPhase2D_apply (p : ℝ × ℝ) :
    unitPhase2D p = ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / (rad2D p : ℂ) := by
  unfold unitPhase2D; rfl

/-- Radially symmetric Abrikosov vortex order parameter ansatz:
$\psi(x, y) = \eta e^{i n \theta} (1 + f(r))$. -/
noncomputable def abrikosovPsi (eta : ℝ) (n : ℕ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (eta : ℂ) * (unitPhase2D p) ^ n * (1 + (f (rad2D p) : ℂ))

/-- Unapplied definitional unfolding for `abrikosovPsi`. -/
theorem abrikosovPsi_def :
    abrikosovPsi = fun (eta : ℝ) (n : ℕ) (f : ℝ → ℝ) (p : ℝ × ℝ) ↦
      (eta : ℂ) * (unitPhase2D p) ^ n * (1 + (f (rad2D p) : ℂ)) := by
  unfold abrikosovPsi; rfl

/-- Evaluation formula for `abrikosovPsi`. -/
@[simp] theorem abrikosovPsi_apply (eta : ℝ) (n : ℕ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    abrikosovPsi eta n f p = (eta : ℂ) * (unitPhase2D p) ^ n * (1 + (f (rad2D p) : ℂ)) := by
  unfold abrikosovPsi; rfl

/-- Radially symmetric Abrikosov vortex vector potential $x$-component:
$A_x(x, y) = -\frac{n}{2 e} \frac{y}{r^2} (1 + \alpha(r))$. -/
noncomputable def abrikosovAx (e : ℝ) (n : ℕ) (alpha : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -((n : ℝ) / (2 * e)) * (p.2 / (rad2D p) ^ 2) * (1 + alpha (rad2D p))

/-- Unapplied definitional unfolding for `abrikosovAx`. -/
theorem abrikosovAx_def :
    abrikosovAx = fun (e : ℝ) (n : ℕ) (alpha : ℝ → ℝ) (p : ℝ × ℝ) ↦
      -((n : ℝ) / (2 * e)) * (p.2 / (rad2D p) ^ 2) * (1 + alpha (rad2D p)) := by
  unfold abrikosovAx; rfl

/-- Evaluation formula for `abrikosovAx`. -/
@[simp] theorem abrikosovAx_apply (e : ℝ) (n : ℕ) (alpha : ℝ → ℝ) (p : ℝ × ℝ) :
    abrikosovAx e n alpha p =
      -((n : ℝ) / (2 * e)) * (p.2 / (rad2D p) ^ 2) * (1 + alpha (rad2D p)) := by
  unfold abrikosovAx; rfl

/-- Radially symmetric Abrikosov vortex vector potential $y$-component:
$A_y(x, y) = \frac{n}{2 e} \frac{x}{r^2} (1 + \alpha(r))$. -/
noncomputable def abrikosovAy (e : ℝ) (n : ℕ) (alpha : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((n : ℝ) / (2 * e)) * (p.1 / (rad2D p) ^ 2) * (1 + alpha (rad2D p))

/-- Unapplied definitional unfolding for `abrikosovAy`. -/
theorem abrikosovAy_def :
    abrikosovAy = fun (e : ℝ) (n : ℕ) (alpha : ℝ → ℝ) (p : ℝ × ℝ) ↦
      ((n : ℝ) / (2 * e)) * (p.1 / (rad2D p) ^ 2) * (1 + alpha (rad2D p)) := by
  unfold abrikosovAy; rfl

/-- Evaluation formula for `abrikosovAy`. -/
@[simp] theorem abrikosovAy_apply (e : ℝ) (n : ℕ) (alpha : ℝ → ℝ) (p : ℝ × ℝ) :
    abrikosovAy e n alpha p =
      ((n : ℝ) / (2 * e)) * (p.1 / (rad2D p) ^ 2) * (1 + alpha (rad2D p)) := by
  unfold abrikosovAy; rfl

private lemma rad2D_sq_pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra! h
  exact hp (Prod.ext (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))

private lemma rad2D_pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < rad2D p :=
  Real.sqrt_pos.mpr (rad2D_sq_pos hp)

private lemma rad2D_sq {p : ℝ × ℝ} : (rad2D p) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma hasDerivAt_rad2D_x {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    HasDerivAt (fun t ↦ rad2D (t, p.2)) (p.1 / rad2D p) p.1 := by
  have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + p.2 ^ 2) (2 * p.1) p.1 := by
    simpa using ((hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2))
  have hr : rad2D p ≠ 0 := (rad2D_pos hp).ne'
  have hval : (2 * p.1) / (2 * rad2D p) = p.1 / rad2D p := by field_simp
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + p.2 ^ 2)) (p.1 / rad2D p) p.1 := by
    rw [← hval]
    exact hinner.sqrt (rad2D_sq_pos hp).ne'
  simpa only [rad2D_apply] using hd

private lemma hasDerivAt_rad2D_y {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    HasDerivAt (fun t ↦ rad2D (p.1, t)) (p.2 / rad2D p) p.2 := by
  have hinner : HasDerivAt (fun t : ℝ ↦ p.1 ^ 2 + t ^ 2) (2 * p.2) p.2 := by
    simpa using ((hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2))
  have hr : rad2D p ≠ 0 := (rad2D_pos hp).ne'
  have hval : (2 * p.2) / (2 * rad2D p) = p.2 / rad2D p := by field_simp
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (p.1 ^ 2 + t ^ 2)) (p.2 / rad2D p) p.2 := by
    rw [← hval]
    exact hinner.sqrt (rad2D_sq_pos hp).ne'
  simpa only [rad2D_apply] using hd

private lemma hasDerivAt_unitPhase2D_x {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    HasDerivAt (fun t ↦ unitPhase2D (t, p.2))
      (-Complex.I * (p.2 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p) p.1 := by
  have hrc_ne : (rad2D p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rad2D_pos hp).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (p.2 : ℂ)) 1 p.1 := by
    simpa using (hasDerivAt_ofReal (hasDerivAt_id p.1)).add_const (Complex.I * (p.2 : ℂ))
  have hden := hasDerivAt_ofReal (hasDerivAt_rad2D_x hp)
  have hval :
      (1 * (rad2D p : ℂ) - ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * ((p.1 / rad2D p : ℝ) : ℂ)) /
        (rad2D p : ℂ) ^ 2 =
      -Complex.I * (p.2 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p := by
    have hsqc : (rad2D p : ℂ) ^ 2 = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
      exact_mod_cast (rad2D_sq (p := p))
    rw [unitPhase2D_apply, Complex.ofReal_div]
    field_simp
    rw [hsqc]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) + Complex.I * (p.2 : ℂ)) / (rad2D (t, p.2) : ℂ))
      (-Complex.I * (p.2 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p) p.1 := by
    rw [← hval]
    exact hnum.fun_div hden hrc_ne
  simpa only [unitPhase2D_apply] using hd

private lemma hasDerivAt_unitPhase2D_y {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    HasDerivAt (fun t ↦ unitPhase2D (p.1, t))
      (Complex.I * (p.1 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p) p.2 := by
  have hrc_ne : (rad2D p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rad2D_pos hp).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ (p.1 : ℂ) + Complex.I * (t : ℂ)) Complex.I p.2 := by
    simpa using ((hasDerivAt_ofReal (hasDerivAt_id p.2)).const_mul Complex.I).const_add (p.1 : ℂ)
  have hden := hasDerivAt_ofReal (hasDerivAt_rad2D_y hp)
  have hval :
      (Complex.I * (rad2D p : ℂ) -
        ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * ((p.2 / rad2D p : ℝ) : ℂ)) /
        (rad2D p : ℂ) ^ 2 =
      Complex.I * (p.1 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p := by
    have hsqc : (rad2D p : ℂ) ^ 2 = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
      exact_mod_cast (rad2D_sq (p := p))
    rw [unitPhase2D_apply, Complex.ofReal_div]
    field_simp
    rw [hsqc]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ ((p.1 : ℂ) + Complex.I * (t : ℂ)) / (rad2D (p.1, t) : ℂ))
      (Complex.I * (p.1 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p) p.2 := by
    rw [← hval]
    exact hnum.fun_div hden hrc_ne
  simpa only [unitPhase2D_apply] using hd

/-- Magnetic field $B_z = \frac{n \alpha'(r)}{2 e r}$ of the radially symmetric Abrikosov
vortex ansatz on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem abrikosovMagFieldZ {e : ℝ} {n : ℕ} {alpha : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ≠ (0, 0)) (he : e ≠ 0) (halpha : DifferentiableAt ℝ alpha (rad2D p)) :
    magFieldZ (abrikosovAx e n alpha) (abrikosovAy e n alpha) p =
      ((n : ℝ) * deriv alpha (rad2D p)) / (2 * e * rad2D p) := by
  have hr : rad2D p ≠ 0 := (rad2D_pos hp).ne'
  have hr2 : (rad2D p) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hrx := hasDerivAt_rad2D_x hp
  have hry := hasDerivAt_rad2D_y hp
  have hrx2 : HasDerivAt (fun t : ℝ ↦ (rad2D (t, p.2)) ^ 2)
      (2 * rad2D p * (p.1 / rad2D p)) p.1 := by
    convert hrx.fun_pow 2 using 1
    ring
  have hry2 : HasDerivAt (fun t : ℝ ↦ (rad2D (p.1, t)) ^ 2)
      (2 * rad2D p * (p.2 / rad2D p)) p.2 := by
    convert hry.fun_pow 2 using 1
    ring
  have hqx : HasDerivAt (fun t : ℝ ↦ t / (rad2D (t, p.2)) ^ 2)
      ((1 * (rad2D p) ^ 2 - p.1 * (2 * rad2D p * (p.1 / rad2D p))) / ((rad2D p) ^ 2) ^ 2) p.1 :=
    (hasDerivAt_id p.1).fun_div hrx2 hr2
  have hqy : HasDerivAt (fun t : ℝ ↦ t / (rad2D (p.1, t)) ^ 2)
      ((1 * (rad2D p) ^ 2 - p.2 * (2 * rad2D p * (p.2 / rad2D p))) / ((rad2D p) ^ 2) ^ 2) p.2 :=
    (hasDerivAt_id p.2).fun_div hry2 hr2
  have hax : HasDerivAt (fun t : ℝ ↦ 1 + alpha (rad2D (t, p.2)))
      (deriv alpha (rad2D p) * (p.1 / rad2D p)) p.1 :=
    ((halpha.hasDerivAt.comp p.1 hrx).const_add 1)
  have hay : HasDerivAt (fun t : ℝ ↦ 1 + alpha (rad2D (p.1, t)))
      (deriv alpha (rad2D p) * (p.2 / rad2D p)) p.2 :=
    ((halpha.hasDerivAt.comp p.2 hry).const_add 1)
  have hdAy : partialRealX (abrikosovAy e n alpha) p =
      ((n : ℝ) / (2 * e)) *
        (((1 * (rad2D p) ^ 2 - p.1 * (2 * rad2D p * (p.1 / rad2D p))) / ((rad2D p) ^ 2) ^ 2) *
            (1 + alpha (rad2D p)) +
          (p.1 / (rad2D p) ^ 2) * (deriv alpha (rad2D p) * (p.1 / rad2D p))) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) / (2 * e)) *
        (t / (rad2D (t, p.2)) ^ 2) * (1 + alpha (rad2D (t, p.2))))
        (((n : ℝ) / (2 * e)) *
          (((1 * (rad2D p) ^ 2 - p.1 * (2 * rad2D p * (p.1 / rad2D p))) / ((rad2D p) ^ 2) ^ 2) *
              (1 + alpha (rad2D p)) +
            (p.1 / (rad2D p) ^ 2) * (deriv alpha (rad2D p) * (p.1 / rad2D p)))) p.1 := by
      simpa only [Pi.mul_apply, mul_assoc] using (hqx.mul hax).const_mul ((n : ℝ) / (2 * e))
    simpa only [partialRealX_apply, abrikosovAy_apply] using hmul.deriv
  have hdAx : partialRealY (abrikosovAx e n alpha) p =
      -((n : ℝ) / (2 * e)) *
        (((1 * (rad2D p) ^ 2 - p.2 * (2 * rad2D p * (p.2 / rad2D p))) / ((rad2D p) ^ 2) ^ 2) *
            (1 + alpha (rad2D p)) +
          (p.2 / (rad2D p) ^ 2) * (deriv alpha (rad2D p) * (p.2 / rad2D p))) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ -((n : ℝ) / (2 * e)) *
        (t / (rad2D (p.1, t)) ^ 2) * (1 + alpha (rad2D (p.1, t))))
        (-((n : ℝ) / (2 * e)) *
          (((1 * (rad2D p) ^ 2 - p.2 * (2 * rad2D p * (p.2 / rad2D p))) / ((rad2D p) ^ 2) ^ 2) *
              (1 + alpha (rad2D p)) +
            (p.2 / (rad2D p) ^ 2) * (deriv alpha (rad2D p) * (p.2 / rad2D p)))) p.2 := by
      simpa only [Pi.mul_apply, mul_assoc] using (hqy.mul hay).const_mul (-((n : ℝ) / (2 * e)))
    simpa only [partialRealY_apply, abrikosovAx_apply] using hmul.deriv
  have hsq : (rad2D p) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := rad2D_sq
  rw [magFieldZ_apply, hdAy, hdAx]
  field_simp
  rw [show rad2D p ^ 3 = rad2D p ^ 2 * rad2D p by ring, hsq]
  ring

/-- Complex Bogomolny covariant derivative $D_x \psi + i D_y \psi$ for the radially symmetric
Abrikosov vortex ansatz on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem abrikosovCovDerivPos {e eta : ℝ} {n : ℕ} {f alpha : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ≠ (0, 0)) (he : e ≠ 0) (hf : DifferentiableAt ℝ f (rad2D p)) :
    covDerivX e (abrikosovAx e n alpha) (abrikosovPsi eta n f) p +
        Complex.I * covDerivY e (abrikosovAy e n alpha) (abrikosovPsi eta n f) p =
      (eta : ℂ) * (unitPhase2D p) ^ (n + 1) *
        ((deriv f (rad2D p) +
          (n : ℝ) * alpha (rad2D p) * (1 + f (rad2D p)) / rad2D p : ℝ) : ℂ) := by
  have hr : rad2D p ≠ 0 := (rad2D_pos hp).ne'
  have hrc : (rad2D p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hec : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  have hfx := (hasDerivAt_ofReal (hf.hasDerivAt.comp p.1 (hasDerivAt_rad2D_x hp))).const_add 1
  have hfy := (hasDerivAt_ofReal (hf.hasDerivAt.comp p.2 (hasDerivAt_rad2D_y hp))).const_add 1
  have hdX : partialX (abrikosovPsi eta n f) p =
      (eta : ℂ) * (((n : ℂ) * (unitPhase2D p) ^ (n - 1) *
          (-Complex.I * (p.2 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p)) *
          (1 + (f (rad2D p) : ℂ)) +
        (unitPhase2D p) ^ n * ((deriv f (rad2D p) * (p.1 / rad2D p) : ℝ) : ℂ)) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (eta : ℂ) * (unitPhase2D (t, p.2)) ^ n *
        (1 + (f (rad2D (t, p.2)) : ℂ)))
        ((eta : ℂ) * (((n : ℂ) * (unitPhase2D p) ^ (n - 1) *
            (-Complex.I * (p.2 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p)) *
            (1 + (f (rad2D p) : ℂ)) +
          (unitPhase2D p) ^ n * ((deriv f (rad2D p) * (p.1 / rad2D p) : ℝ) : ℂ))) p.1 := by
      simpa only [Pi.mul_apply, Pi.pow_apply, mul_assoc, Function.comp_def] using
        (((hasDerivAt_unitPhase2D_x hp).pow n).mul hfx).const_mul (eta : ℂ)
    simpa only [partialX_apply, abrikosovPsi_apply] using hmul.deriv
  have hdY : partialY (abrikosovPsi eta n f) p =
      (eta : ℂ) * (((n : ℂ) * (unitPhase2D p) ^ (n - 1) *
          (Complex.I * (p.1 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p)) *
          (1 + (f (rad2D p) : ℂ)) +
        (unitPhase2D p) ^ n * ((deriv f (rad2D p) * (p.2 / rad2D p) : ℝ) : ℂ)) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (eta : ℂ) * (unitPhase2D (p.1, t)) ^ n *
        (1 + (f (rad2D (p.1, t)) : ℂ)))
        ((eta : ℂ) * (((n : ℂ) * (unitPhase2D p) ^ (n - 1) *
            (Complex.I * (p.1 : ℂ) / ((rad2D p : ℂ) ^ 2) * unitPhase2D p)) *
            (1 + (f (rad2D p) : ℂ)) +
          (unitPhase2D p) ^ n * ((deriv f (rad2D p) * (p.2 / rad2D p) : ℝ) : ℂ))) p.2 := by
      simpa only [Pi.mul_apply, Pi.pow_apply, mul_assoc, Function.comp_def] using
        (((hasDerivAt_unitPhase2D_y hp).pow n).mul hfy).const_mul (eta : ℂ)
    simpa only [partialY_apply, abrikosovPsi_apply] using hmul.deriv
  have hpow : (n : ℂ) * (unitPhase2D p) ^ (n - 1) * unitPhase2D p =
      (n : ℂ) * (unitPhase2D p) ^ n := by
    cases n with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hsqc : (rad2D p : ℂ) ^ 2 = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
    exact_mod_cast (rad2D_sq (p := p))
  simp only [covDerivX_apply, covDerivY_apply, hdX, hdY, abrikosovPsi_apply,
    abrikosovAx_apply, abrikosovAy_apply,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_pow]
  rw [show (unitPhase2D p) ^ (n + 1) = unitPhase2D p * (unitPhase2D p) ^ n by ring,
    show (n : ℂ) * (unitPhase2D p) ^ (n - 1) *
      (-Complex.I * (p.2 : ℂ) / (rad2D p : ℂ) ^ 2 * unitPhase2D p) =
      -Complex.I * (p.2 : ℂ) / (rad2D p : ℂ) ^ 2 *
        ((n : ℂ) * (unitPhase2D p) ^ (n - 1) * unitPhase2D p) by ring,
    show (n : ℂ) * (unitPhase2D p) ^ (n - 1) *
      (Complex.I * (p.1 : ℂ) / (rad2D p : ℂ) ^ 2 * unitPhase2D p) =
      Complex.I * (p.1 : ℂ) / (rad2D p : ℂ) ^ 2 *
        ((n : ℂ) * (unitPhase2D p) ^ (n - 1) * unitPhase2D p) by ring,
    hpow, unitPhase2D_apply]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  push_cast
  ring

/-- Coupled first-order radial Bogomolny ODE system for the Abrikosov vortex profiles
$(f(r), \alpha(r))$:
$f'(r) = -\frac{n \alpha(r)(1 + f(r))}{r}$ and
$\alpha'(r) = -\frac{r}{2 n \lambda^2}(2 f(r) + f(r)^2)$. -/
def IsAbrikosovRadialBogomolny (n : ℕ) (lam : ℝ) (f alpha : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv f r = -((n : ℝ) * alpha r * (1 + f r)) / r ∧
    deriv alpha r = -(r / (2 * (n : ℝ) * lam ^ 2)) * (2 * f r + (f r) ^ 2)

/-- Unapplied definitional unfolding for `IsAbrikosovRadialBogomolny`. -/
theorem isAbrikosovRadialBogomolny_def :
    IsAbrikosovRadialBogomolny = fun (n : ℕ) (lam : ℝ) (f alpha : ℝ → ℝ) (r : ℝ) ↦
      deriv f r = -((n : ℝ) * alpha r * (1 + f r)) / r ∧
        deriv alpha r = -(r / (2 * (n : ℝ) * lam ^ 2)) * (2 * f r + (f r) ^ 2) := by
  unfold IsAbrikosovRadialBogomolny; rfl

/-- Characterization lemma for `IsAbrikosovRadialBogomolny`. -/
@[simp] theorem isAbrikosovRadialBogomolny_iff (n : ℕ) (lam : ℝ)
    (f alpha : ℝ → ℝ) (r : ℝ) :
    IsAbrikosovRadialBogomolny n lam f alpha r ↔
      deriv f r = -((n : ℝ) * alpha r * (1 + f r)) / r ∧
        deriv alpha r = -(r / (2 * (n : ℝ) * lam ^ 2)) * (2 * f r + (f r) ^ 2) := by
  unfold IsAbrikosovRadialBogomolny; rfl

private lemma unitPhase2D_ne_zero {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : unitPhase2D p ≠ 0 := by
  rw [unitPhase2D_apply]
  refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (rad2D_pos hp).ne')
  intro h
  exact hp (Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))

private lemma abrikosovPsi_norm_sq {eta : ℝ} {n : ℕ} {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ≠ (0, 0)) :
    ‖abrikosovPsi eta n f p‖ ^ 2 = eta ^ 2 * (1 + f (rad2D p)) ^ 2 := by
  have hu : ‖unitPhase2D p‖ = 1 := by
    rw [unitPhase2D_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (rad2D_pos hp).le]
    have hnorm : ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ = rad2D p := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (rad2D_pos hp).le, complex_norm_sq_re_im,
        rad2D_apply, Real.sq_sqrt (by positivity)]
      simp
    rw [hnorm, div_self (rad2D_pos hp).ne']
  rw [abrikosovPsi_apply, norm_mul, norm_mul, norm_pow, hu, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]

/-- Reduction of the 2D Bogomolny equations (`+` branch) to the coupled radial ODE system
for the Abrikosov vortex ansatz when $\eta^2 = 1 / (8 e^2 \lambda^2)$. -/
theorem abrikosovBogomolny2DPos_iff {e eta lam : ℝ} {n : ℕ} {f alpha : ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ≠ (0, 0)) (he : e ≠ 0) (hn : n ≠ 0) (heta : eta ≠ 0)
    (hlam : lam ≠ 0) (heta_lam : eta ^ 2 = 1 / (8 * e ^ 2 * lam ^ 2))
    (hf : DifferentiableAt ℝ f (rad2D p)) (halpha : DifferentiableAt ℝ alpha (rad2D p)) :
    IsBogomolny2DPos e eta (abrikosovAx e n alpha) (abrikosovAy e n alpha)
      (abrikosovPsi eta n f) p ↔
        IsAbrikosovRadialBogomolny n lam f alpha (rad2D p) := by
  have hr : rad2D p ≠ 0 := (rad2D_pos hp).ne'
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpre : (eta : ℂ) * (unitPhase2D p) ^ (n + 1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr heta) (pow_ne_zero _ (unitPhase2D_ne_zero hp))
  rw [isBogomolny2DPos_iff, isAbrikosovRadialBogomolny_iff,
    abrikosovCovDerivPos hp he hf, abrikosovMagFieldZ hp he halpha, abrikosovPsi_norm_sq hp]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : deriv f (rad2D p) +
        (n : ℝ) * alpha (rad2D p) * (1 + f (rad2D p)) / rad2D p = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpre)
    refine ⟨by rw [neg_div]; linarith, ?_⟩
    rw [heta_lam] at h2; field_simp at h2 ⊢; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' : deriv f (rad2D p) +
          (n : ℝ) * alpha (rad2D p) * (1 + f (rad2D p)) / rad2D p = 0 := by
        rw [neg_div] at h1; linarith
      rw [h1', Complex.ofReal_zero, mul_zero]
    · rw [heta_lam]; field_simp at h2 ⊢; linarith

/-- Small-$r$ leading asymptotic profile
$\alpha_{\mathrm{lead}}(r) = -1 + \frac{r^2}{4 n \lambda^2}$ of the Abrikosov gauge
function near the vortex core. -/
noncomputable def alphaLead (n : ℕ) (lam r : ℝ) : ℝ :=
  -1 + r ^ 2 / (4 * (n : ℝ) * lam ^ 2)

/-- Unapplied definitional unfolding for `alphaLead`. -/
theorem alphaLead_def :
    alphaLead = fun (n : ℕ) (lam r : ℝ) ↦ -1 + r ^ 2 / (4 * (n : ℝ) * lam ^ 2) := by
  unfold alphaLead; rfl

/-- Evaluation formula for `alphaLead`. -/
@[simp] theorem alphaLead_apply (n : ℕ) (lam r : ℝ) :
    alphaLead n lam r = -1 + r ^ 2 / (4 * (n : ℝ) * lam ^ 2) := by
  unfold alphaLead; rfl

/-- Radial derivative of the small-$r$ leading profile `alphaLead`. -/
theorem deriv_alphaLead (n : ℕ) (lam r : ℝ) :
    deriv (alphaLead n lam) r = r / (2 * (n : ℝ) * lam ^ 2) := by
  have hd : HasDerivAt (fun t : ℝ ↦ -1 + t ^ 2 / (4 * (n : ℝ) * lam ^ 2))
      ((2 * r) / (4 * (n : ℝ) * lam ^ 2)) r := by
    simpa using ((hasDerivAt_pow 2 r).div_const (4 * (n : ℝ) * lam ^ 2)).const_add (-1)
  have hval : (2 * r) / (4 * (n : ℝ) * lam ^ 2) = r / (2 * (n : ℝ) * lam ^ 2) := by ring
  rw [alphaLead_def, hd.deriv, hval]

/-- Leading small-$r$ magnetic field $B_z(0) = \frac{1}{4 e \lambda^2}$ at the Abrikosov
vortex core from the asymptotic profile `alphaLead`. -/
theorem abrikosovMagFieldZ_alphaLead {n : ℕ} {lam e r : ℝ}
    (hn : n ≠ 0) (hlam : lam ≠ 0) (he : e ≠ 0) (hr : 0 < r) :
    ((n : ℝ) * deriv (alphaLead n lam) r) / (2 * e * r) = 1 / (4 * e * lam ^ 2) := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr_ne : r ≠ 0 := hr.ne'
  rw [deriv_alphaLead]; field_simp; ring

end Papers.arxiv_2308_09172

end
