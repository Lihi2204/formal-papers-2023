module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.AcousticMetricAndNullFrame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Acoustic Wave System, Dynamical Metric Pullback, and Transport Equations

Formalization of the Section 4 wave-system, coordinate-pullback, and transport derivations from
Yannis Angelopoulos, *Supersonic flow past an airfoil* (`arXiv:2312.17408`,
`supersonic.tex`):

1. **Wave system for $(\Phi_1, \Phi_2) = (\partial_y \varphi, \partial_x \varphi)$**
   (Subsection 4.1, `\eqref{eq:Phi}`, lines 264–302):
   Volume factor `acousticVolFactor`, Lorentzian Laplace–Beltrami operator `acousticWaveOp` in
   $(y, x)$ coordinates, exact nonlinearities `waveNonlinearity1` and `waveNonlinearity2`, and
   derivations `acousticWaveOp_Phi1_eq_waveNonlinearity1` and
   `acousticWaveOp_Phi2_eq_waveNonlinearity2` for $C^3$ supersonic potential solutions.
2. **Coordinate pullback of the acoustic metric and covariant Laplace–Beltrami operator**
   (Subsections 4.2–4.3, `\eqref{jacobian}`, `\eqref{eq:Phi_null}`, lines 343, 385):
   Exact metric pullback `dynamicalJacobian_pullback_acousticMetric`, inverse-metric pushforward
   `invDynamicalJacobian_pushforward_acousticInvMetric`, and equivalence
   `dynWaveOp_eq_covariant_laplaceBeltrami` identifying `dynWaveOp` with the covariant
   Laplace–Beltrami operator of `dynMetric`.
3. **Null-frame transport equation for $L^1$** (Subsection 4.3, `\eqref{eq:l1}`, line 407):
   Pairing identity `lorentzInner_acousticMetric_nullL_XRaw` and chain-rule derivation
   `transport_L1_eq_transportL1RHS` along any differentiable curve on which $L = (1, L^1)$ is null.
4. **Repaired Riccati transport equation for $\mu$** (Subsection 4.3, `\eqref{eq:mu}`, line 403):
   Derivation `transport_mu_eq_omega1True_add_mu_omega2True` of
   $L\mu = \omega_1^{\mathrm{true}} + \mu \omega_2^{\mathrm{true}}$ from nullity of $L$ and the
   dynamical coordinate commutation relation $L(\mu X_{\mathrm{raw}}^1) = X(L^1)$.

All results are proved under standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2312_17408.acousticVolFactor`, `acousticWaveOp`, `waveNonlinearity1`,
  `waveNonlinearity2`, `acousticWaveOp_Phi1_eq_waveNonlinearity1`,
  `acousticWaveOp_Phi2_eq_waveNonlinearity2`.
- `Papers.arxiv_2312_17408.dynamicalJacobian_pullback_acousticMetric`,
  `invDynamicalJacobian_pushforward_acousticInvMetric`,
  `dynWaveOp_eq_covariant_laplaceBeltrami`.
- `Papers.arxiv_2312_17408.lorentzInner_acousticMetric_nullL_XRaw`,
  `transport_L1_eq_transportL1RHS`.
- `Papers.arxiv_2312_17408.transport_mu_eq_omega1True_add_mu_omega2True`.

## Source correspondence

Corresponds to `supersonic.tex` (`arXiv:2312.17408`):
- Subsection 4.1 (`\eqref{eq:Phi}`, lines 264–302): `acousticVolFactor`, `acousticWaveOp`,
  `waveNonlinearity1`, `waveNonlinearity2`, `acousticWaveOp_Phi1_eq_waveNonlinearity1`,
  `acousticWaveOp_Phi2_eq_waveNonlinearity2`.
- Subsections 4.2–4.3 (`\eqref{jacobian}`, `\eqref{eq:Phi_null}`, lines 343, 385):
  `dynamicalJacobian_pullback_acousticMetric`,
  `invDynamicalJacobian_pushforward_acousticInvMetric`,
  `dynWaveOp_eq_covariant_laplaceBeltrami`.
- Subsection 4.3 (`\eqref{eq:l1}`, line 407): `lorentzInner_acousticMetric_nullL_XRaw`,
  `transport_L1_eq_transportL1RHS`.
- Subsection 4.3 (`\eqref{eq:mu}`, line 403): `transport_mu_eq_omega1True_add_mu_omega2True`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Matrix
open scoped Topology

/-! ### 1. Section 4.1 Acoustic Wave System for $(\Phi_1, \Phi_2)$ -/

section WaveSystem

/-- Lorentzian volume density $\sqrt{-\det g(\Phi)}$ of the acoustic metric associated with a
velocity potential $\varphi$ and equation of state `eos`. -/
def acousticVolFactor (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt
    (-(acousticMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p)).det)

theorem acousticVolFactor_def (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    acousticVolFactor eos φ p =
      Real.sqrt
        (-(acousticMetric (eos.soundSpeed (potentialSpeed φ p))
          (partialY φ p) (partialX φ p)).det) := by
  rfl

/-- Lorentzian Laplace–Beltrami wave operator $\Box_{g(\Phi)} \psi$ in coordinates
$(x^0, x^1) = (y, x)$:
$$\Box_{g(\Phi)}\psi = \frac{1}{\sqrt{-\det g}} \Bigl[
\partial_y\bigl(\sqrt{-\det g}(g^{00}\partial_y\psi + g^{01}\partial_x\psi)\bigr) +
\partial_x\bigl(\sqrt{-\det g}(g^{10}\partial_y\psi + g^{11}\partial_x\psi)\bigr) \Bigr].$$ -/
def acousticWaveOp (eos : BernoulliEOS) (φ ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / acousticVolFactor eos φ p) *
    (partialY (fun q ↦ acousticVolFactor eos φ q *
      (acousticInvMetric (eos.soundSpeed (potentialSpeed φ q)) (partialY φ q) (partialX φ q) 0 0 *
        partialY ψ q +
       acousticInvMetric (eos.soundSpeed (potentialSpeed φ q)) (partialY φ q) (partialX φ q) 0 1 *
        partialX ψ q)) p +
     partialX (fun q ↦ acousticVolFactor eos φ q *
      (acousticInvMetric (eos.soundSpeed (potentialSpeed φ q)) (partialY φ q) (partialX φ q) 1 0 *
        partialY ψ q +
       acousticInvMetric (eos.soundSpeed (potentialSpeed φ q)) (partialY φ q) (partialX φ q) 1 1 *
        partialX ψ q)) p)

theorem acousticWaveOp_def (eos : BernoulliEOS) (φ ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    acousticWaveOp eos φ ψ p =
      (1 / acousticVolFactor eos φ p) *
        (partialY (fun q ↦ acousticVolFactor eos φ q *
          (acousticInvMetric (eos.soundSpeed (potentialSpeed φ q))
              (partialY φ q) (partialX φ q) 0 0 * partialY ψ q +
           acousticInvMetric (eos.soundSpeed (potentialSpeed φ q))
              (partialY φ q) (partialX φ q) 0 1 * partialX ψ q)) p +
         partialX (fun q ↦ acousticVolFactor eos φ q *
          (acousticInvMetric (eos.soundSpeed (potentialSpeed φ q))
              (partialY φ q) (partialX φ q) 1 0 * partialY ψ q +
           acousticInvMetric (eos.soundSpeed (potentialSpeed φ q))
              (partialY φ q) (partialX φ q) 1 1 * partialX ψ q)) p) := by
  rfl

private def invMetricA (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialY φ q * partialX φ q /
    (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)

private def invMetricB (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialX φ q ^ 2) /
    (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)

private lemma invMetricA_eq (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) :
    invMetricA eos φ = fun q ↦
      partialY φ q * partialX φ q /
        (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2) := rfl

private lemma invMetricB_eq (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) :
    invMetricB eos φ = fun q ↦
      (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialX φ q ^ 2) /
        (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2) := rfl

/-- First wave-system nonlinearity $\mathcal{N}_1(\Phi_1, \Phi_2)$ for
$\Box_{g(\Phi)} \Phi_1 = \mathcal{N}_1(\Phi_1, \Phi_2)$ with
$(\Phi_1, \Phi_2) = (\partial_y \varphi, \partial_x \varphi)$. -/
def waveNonlinearity1 (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let a : ℝ × ℝ → ℝ := fun q ↦
    partialY φ q * partialX φ q /
      (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)
  let b : ℝ × ℝ → ℝ := fun q ↦
    (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialX φ q ^ 2) /
      (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)
  let gInv :=
    acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p)
  partialX a p * partialY (partialY φ) p - partialY a p * partialX (partialY φ) p +
    partialY b p * partialX (partialX φ) p - partialX b p * partialX (partialY φ) p +
    (1 / acousticVolFactor eos φ p) *
      (partialY (acousticVolFactor eos φ) p *
          (gInv 0 0 * partialY (partialY φ) p + gInv 0 1 * partialX (partialY φ) p) +
        partialX (acousticVolFactor eos φ) p *
          (gInv 1 0 * partialY (partialY φ) p + gInv 1 1 * partialX (partialY φ) p))

theorem waveNonlinearity1_def (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    waveNonlinearity1 eos φ p =
      let a : ℝ × ℝ → ℝ := fun q ↦
        partialY φ q * partialX φ q /
          (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)
      let b : ℝ × ℝ → ℝ := fun q ↦
        (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialX φ q ^ 2) /
          (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)
      let gInv :=
        acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p)
      partialX a p * partialY (partialY φ) p - partialY a p * partialX (partialY φ) p +
        partialY b p * partialX (partialX φ) p - partialX b p * partialX (partialY φ) p +
        (1 / acousticVolFactor eos φ p) *
          (partialY (acousticVolFactor eos φ) p *
              (gInv 0 0 * partialY (partialY φ) p + gInv 0 1 * partialX (partialY φ) p) +
            partialX (acousticVolFactor eos φ) p *
              (gInv 1 0 * partialY (partialY φ) p + gInv 1 1 * partialX (partialY φ) p)) := by
  rfl

/-- Second wave-system nonlinearity $\mathcal{N}_2(\Phi_1, \Phi_2)$ for
$\Box_{g(\Phi)} \Phi_2 = \mathcal{N}_2(\Phi_1, \Phi_2)$ with
$(\Phi_1, \Phi_2) = (\partial_y \varphi, \partial_x \varphi)$. -/
def waveNonlinearity2 (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let a : ℝ × ℝ → ℝ := fun q ↦
    partialY φ q * partialX φ q /
      (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)
  let gInv :=
    acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p)
  partialY a p * partialX (partialX φ) p - partialX a p * partialY (partialX φ) p +
    (1 / acousticVolFactor eos φ p) *
      (partialY (acousticVolFactor eos φ) p *
          (gInv 0 0 * partialY (partialX φ) p + gInv 0 1 * partialX (partialX φ) p) +
        partialX (acousticVolFactor eos φ) p *
          (gInv 1 0 * partialY (partialX φ) p + gInv 1 1 * partialX (partialX φ) p))

theorem waveNonlinearity2_def (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    waveNonlinearity2 eos φ p =
      let a : ℝ × ℝ → ℝ := fun q ↦
        partialY φ q * partialX φ q /
          (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)
      let gInv :=
        acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p)
      partialY a p * partialX (partialX φ) p - partialX a p * partialY (partialX φ) p +
        (1 / acousticVolFactor eos φ p) *
          (partialY (acousticVolFactor eos φ) p *
              (gInv 0 0 * partialY (partialX φ) p + gInv 0 1 * partialX (partialX φ) p) +
            partialX (acousticVolFactor eos φ) p *
              (gInv 1 0 * partialY (partialX φ) p + gInv 1 1 * partialX (partialX φ) p)) := by
  rfl

private lemma partialX_eq_fderiv_at {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) : partialX φ p = fderiv ℝ φ p (1, 0) := by
  have h := (hφ.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt
  simpa [partialX_def, Function.comp_def] using h.deriv

private lemma partialY_eq_fderiv_at {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) : partialY φ p = fderiv ℝ φ p (0, 1) := by
  have h := (hφ.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt
  simpa [partialY_def, Function.comp_def] using h.deriv

private lemma contDiffAt_partialX_two {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 3 φ p) : ContDiffAt ℝ 2 (partialX φ) p := by
  have hfd : ContDiffAt ℝ 2 (fderiv ℝ φ) p := hφ.fderiv_right (m := 2) (by norm_num)
  have hcomp : ContDiffAt ℝ 2 (fun q ↦ fderiv ℝ φ q (1, 0)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp p hfd
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hφ.eventually (by simp)] with q hq
  exact partialX_eq_fderiv_at (hq.differentiableAt (by norm_num))

private lemma contDiffAt_partialY_two {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 3 φ p) : ContDiffAt ℝ 2 (partialY φ) p := by
  have hfd : ContDiffAt ℝ 2 (fderiv ℝ φ) p := hφ.fderiv_right (m := 2) (by norm_num)
  have hcomp : ContDiffAt ℝ 2 (fun q ↦ fderiv ℝ φ q (0, 1)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp p hfd
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hφ.eventually (by simp)] with q hq
  exact partialY_eq_fderiv_at (hq.differentiableAt (by norm_num))

private lemma differentiableAt_div_plane {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ f q / g q) p :=
  (hf.fun_mul (hg.fun_inv hne)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)

private lemma supersonic_sq_sub_neg (eos : BernoulliEOS) {Φ₁ Φ₂ : ℝ}
    (hq : flowSpeed Φ₁ Φ₂ ∈ Set.Ioo eos.qCr eos.qMax) :
    eos.soundSpeed (flowSpeed Φ₁ Φ₂) ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 < 0 := by
  have hqIoo : flowSpeed Φ₁ Φ₂ ∈ Set.Ioo 0 eos.qMax := ⟨eos.qCr_pos.trans hq.1, hq.2⟩
  have hc : 0 < eos.soundSpeed (flowSpeed Φ₁ Φ₂) := eos.soundSpeed_pos _ hqIoo
  have hM : 1 < flowSpeed Φ₁ Φ₂ / eos.soundSpeed (flowSpeed Φ₁ Φ₂) :=
    (eos.supersonic_iff _ hqIoo).mpr hq.1
  have hclt : eos.soundSpeed (flowSpeed Φ₁ Φ₂) < flowSpeed Φ₁ Φ₂ := (one_lt_div hc).mp hM
  have hsq : eos.soundSpeed (flowSpeed Φ₁ Φ₂) ^ 2 < flowSpeed Φ₁ Φ₂ ^ 2 :=
    sq_lt_sq' (by linarith) hclt
  rw [flowSpeed_sq] at hsq
  linarith

private lemma differentiableAt_soundSpeed_flowSpeed (eos : BernoulliEOS) {Φ : ℝ × ℝ}
    (hq : flowSpeed Φ.1 Φ.2 ∈ Set.Ioo 0 eos.qMax) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ eos.soundSpeed (flowSpeed w.1 w.2)) Φ := by
  have hsq_ne : Φ.1 ^ 2 + Φ.2 ^ 2 ≠ 0 := by
    rw [← flowSpeed_sq]; exact (sq_pos_of_pos hq.1).ne'
  have hfs : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ flowSpeed w.1 w.2) Φ := by
    have hsum : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ w.1 ^ 2 + w.2 ^ 2) Φ :=
      (differentiableAt_fst.pow 2).add (differentiableAt_snd.pow 2)
    simpa [flowSpeed_def] using hsum.sqrt hsq_ne
  have hc : DifferentiableAt ℝ eos.soundSpeed (flowSpeed Φ.1 Φ.2) :=
    (eos.contDiffOn_soundSpeed.contDiffAt (isOpen_Ioo.mem_nhds hq)).differentiableAt (by simp)
  exact hc.comp Φ hfs

private lemma differentiableAt_acousticMetricOfPhi (eos : BernoulliEOS) {Φ : ℝ × ℝ}
    (hq : flowSpeed Φ.1 Φ.2 ∈ Set.Ioo eos.qCr eos.qMax) (α β : Fin 2) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ acousticMetricOfPhi eos w α β) Φ := by
  have hqIoo : flowSpeed Φ.1 Φ.2 ∈ Set.Ioo 0 eos.qMax := ⟨eos.qCr_pos.trans hq.1, hq.2⟩
  have hc_diff : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ eos.soundSpeed (flowSpeed w.1 w.2)) Φ :=
    differentiableAt_soundSpeed_flowSpeed eos hqIoo
  have hc_pos : 0 < eos.soundSpeed (flowSpeed Φ.1 Φ.2) := eos.soundSpeed_pos _ hqIoo
  have hsup_ne : eos.soundSpeed (flowSpeed Φ.1 Φ.2) ^ 2 - Φ.1 ^ 2 - Φ.2 ^ 2 ≠ 0 :=
    (supersonic_sq_sub_neg eos hq).ne
  have hden_ne :
      eos.soundSpeed (flowSpeed Φ.1 Φ.2) ^ 2 *
        (eos.soundSpeed (flowSpeed Φ.1 Φ.2) ^ 2 - Φ.1 ^ 2 - Φ.2 ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc_pos.ne') hsup_ne
  have hden_diff :
      DifferentiableAt ℝ (fun w : ℝ × ℝ ↦
        eos.soundSpeed (flowSpeed w.1 w.2) ^ 2 *
          (eos.soundSpeed (flowSpeed w.1 w.2) ^ 2 - w.1 ^ 2 - w.2 ^ 2)) Φ :=
    (hc_diff.pow 2).mul (((hc_diff.pow 2).sub (differentiableAt_fst.pow 2)).sub
      (differentiableAt_snd.pow 2))
  have hc1_diff :
      DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ eos.soundSpeed (flowSpeed w.1 w.2) ^ 2 - w.1 ^ 2) Φ :=
    (hc_diff.pow 2).sub (differentiableAt_fst.pow 2)
  have hc2_diff :
      DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ eos.soundSpeed (flowSpeed w.1 w.2) ^ 2 - w.2 ^ 2) Φ :=
    (hc_diff.pow 2).sub (differentiableAt_snd.pow 2)
  fin_cases α <;> fin_cases β <;>
    simp only [acousticMetricOfPhi_def, acousticMetric_def, Fin.zero_eta, Fin.mk_one,
      mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
  · exact differentiableAt_div_plane ((hc1_diff.neg).mul hc2_diff) hden_diff hden_ne
  · exact differentiableAt_div_plane
      (((hc1_diff.neg).mul differentiableAt_fst).mul differentiableAt_snd) hden_diff hden_ne
  · exact differentiableAt_div_plane
      (((hc1_diff.neg).mul differentiableAt_fst).mul differentiableAt_snd) hden_diff hden_ne
  · exact differentiableAt_div_plane ((hc1_diff.pow 2).neg) hden_diff hden_ne

private lemma differentiableAt_acousticVolFactor {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 3 φ p)
    (hq : potentialSpeed φ p ∈ Set.Ioo eos.qCr eos.qMax)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0) :
    DifferentiableAt ℝ (acousticVolFactor eos φ) p ∧ 0 < acousticVolFactor eos φ p := by
  have hqIoo : potentialSpeed φ p ∈ Set.Ioo 0 eos.qMax := ⟨eos.qCr_pos.trans hq.1, hq.2⟩
  have hPhi1 : DifferentiableAt ℝ (partialY φ) p :=
    (contDiffAt_partialY_two hφ).differentiableAt (by norm_num)
  have hPhi2 : DifferentiableAt ℝ (partialX φ) p :=
    (contDiffAt_partialX_two hφ).differentiableAt (by norm_num)
  have hmap : DifferentiableAt ℝ (fun q ↦ (partialY φ q, partialX φ q)) p := hPhi1.prodMk hPhi2
  have hspd_eq : flowSpeed (partialY φ p) (partialX φ p) = potentialSpeed φ p := by
    rw [potentialSpeed_def, flowSpeed_def, flowSpeed_def, add_comm]
  have hq' : flowSpeed (partialY φ p) (partialX φ p) ∈ Set.Ioo eos.qCr eos.qMax := by
    rwa [hspd_eq]
  have h00 := (differentiableAt_acousticMetricOfPhi eos hq' 0 0).comp p hmap
  have h01 := (differentiableAt_acousticMetricOfPhi eos hq' 0 1).comp p hmap
  have h10 := (differentiableAt_acousticMetricOfPhi eos hq' 1 0).comp p hmap
  have h11 := (differentiableAt_acousticMetricOfPhi eos hq' 1 1).comp p hmap
  have hdet_diff : DifferentiableAt ℝ (fun q ↦
      -(acousticMetric (eos.soundSpeed (potentialSpeed φ q))
        (partialY φ q) (partialX φ q)).det) p := by
    have hfun : (fun q ↦ -(acousticMetric (eos.soundSpeed (potentialSpeed φ q))
        (partialY φ q) (partialX φ q)).det) =
      fun q ↦ -((acousticMetricOfPhi eos (partialY φ q, partialX φ q) 0 0 *
          acousticMetricOfPhi eos (partialY φ q, partialX φ q) 1 1) -
        (acousticMetricOfPhi eos (partialY φ q, partialX φ q) 0 1 *
          acousticMetricOfPhi eos (partialY φ q, partialX φ q) 1 0)) := by
      ext q
      rw [Matrix.det_fin_two]
      simp only [acousticMetricOfPhi_def, potentialSpeed_def, flowSpeed_def, add_comm]
    rw [hfun]
    exact ((h00.mul h11).sub (h01.mul h10)).neg
  have hc_pos : 0 < eos.soundSpeed (potentialSpeed φ p) := eos.soundSpeed_pos _ hqIoo
  have hsup : eos.soundSpeed (potentialSpeed φ p) ^ 2 < partialY φ p ^ 2 + partialX φ p ^ 2 := by
    have hneg := supersonic_sq_sub_neg eos hq'
    rw [hspd_eq] at hneg
    linarith
  have hdet_pos :
      0 < -(acousticMetric (eos.soundSpeed (potentialSpeed φ p))
        (partialY φ p) (partialX φ p)).det :=
    neg_pos.mpr (det_acousticMetric_neg hc_pos hy hsup)
  exact ⟨hdet_diff.sqrt hdet_pos.ne', Real.sqrt_pos.mpr hdet_pos⟩

private lemma differentiableAt_invMetric_coeffs {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 3 φ p)
    (hq : potentialSpeed φ p ∈ Set.Ioo eos.qCr eos.qMax)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0) :
    DifferentiableAt ℝ (invMetricA eos φ) p ∧
      DifferentiableAt ℝ (invMetricB eos φ) p ∧
      DifferentiableAt ℝ
        (fun q ↦ eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2) p := by
  have hPhi1 : DifferentiableAt ℝ (partialY φ) p :=
    (contDiffAt_partialY_two hφ).differentiableAt (by norm_num)
  have hPhi2 : DifferentiableAt ℝ (partialX φ) p :=
    (contDiffAt_partialX_two hφ).differentiableAt (by norm_num)
  have hspd_eq : flowSpeed (partialY φ p) (partialX φ p) = potentialSpeed φ p := by
    rw [potentialSpeed_def, flowSpeed_def, flowSpeed_def, add_comm]
  have hqIoo : flowSpeed (partialY φ p) (partialX φ p) ∈ Set.Ioo 0 eos.qMax := by
    rw [hspd_eq]; exact ⟨eos.qCr_pos.trans hq.1, hq.2⟩
  have hc_diff : DifferentiableAt ℝ (fun q ↦ eos.soundSpeed (potentialSpeed φ q)) p := by
    have hcomp := (differentiableAt_soundSpeed_flowSpeed eos hqIoo).comp p
      (hPhi1.prodMk hPhi2)
    convert hcomp using 1
    ext q; simp only [Function.comp_apply, potentialSpeed_def, flowSpeed_def, add_comm]
  have hden_diff :
      DifferentiableAt ℝ
        (fun q ↦ eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2) p :=
    (hc_diff.pow 2).sub (hPhi1.pow 2)
  exact ⟨differentiableAt_div_plane (hPhi1.mul hPhi2) hden_diff hy,
    differentiableAt_div_plane ((hc_diff.pow 2).sub (hPhi2.pow 2)) hden_diff hy, hden_diff⟩

private lemma acousticWaveOp_expand {eos : BernoulliEOS} {φ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 3 φ p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hq : potentialSpeed φ p ∈ Set.Ioo eos.qCr eos.qMax)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0) :
    let a := invMetricA eos φ
    let b := invMetricB eos φ
    let gInv :=
      acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p)
    acousticWaveOp eos φ ψ p =
      (-partialYY ψ p + 2 * a p * partialXY ψ p - b p * partialXX ψ p) +
        partialY a p * partialX ψ p + partialX a p * partialY ψ p -
        partialX b p * partialX ψ p +
        (1 / acousticVolFactor eos φ p) *
          (partialY (acousticVolFactor eos φ) p *
              (gInv 0 0 * partialY ψ p + gInv 0 1 * partialX ψ p) +
            partialX (acousticVolFactor eos φ) p *
              (gInv 1 0 * partialY ψ p + gInv 1 1 * partialX ψ p)) := by
  intro a b gInv
  obtain ⟨ha_diff, hb_diff, _⟩ := differentiableAt_invMetric_coeffs hφ hq hy
  obtain ⟨hV_diff, hV_pos⟩ := differentiableAt_acousticVolFactor hφ hq hy
  have hVy := hasDerivAt_partialY_of_differentiableAt hV_diff
  have hVx := hasDerivAt_partialX_of_differentiableAt hV_diff
  have hay := hasDerivAt_partialY_of_differentiableAt ha_diff
  have hax := hasDerivAt_partialX_of_differentiableAt ha_diff
  have hbx := hasDerivAt_partialX_of_differentiableAt hb_diff
  have hψyy := hasDerivAt_partialY_y hψ
  have hψxy := hasDerivAt_partialY_x hψ
  have hψyx := hasDerivAt_partialX_y hψ
  have hψxx := hasDerivAt_partialX_x hψ
  have hsymm : partialYX ψ p = partialXY ψ p := partialYX_eq_partialXY hψ
  have hF0y : HasDerivAt
      (fun y ↦ acousticVolFactor eos φ (p.1, y) *
        ((-1) * partialY ψ (p.1, y) + a (p.1, y) * partialX ψ (p.1, y)))
      (partialY (acousticVolFactor eos φ) p * ((-1) * partialY ψ p + a p * partialX ψ p) +
        acousticVolFactor eos φ p *
          ((-1) * partialYY ψ p + (partialY a p * partialX ψ p + a p * partialYX ψ p))) p.2 := by
    have h1 : HasDerivAt (fun y ↦ (-1 : ℝ) * partialY ψ (p.1, y)) ((-1) * partialYY ψ p) p.2 :=
      hψyy.const_mul (-1)
    have h2 : HasDerivAt (fun y ↦ a (p.1, y) * partialX ψ (p.1, y))
        (partialY a p * partialX ψ p + a p * partialYX ψ p) p.2 := hay.mul hψyx
    exact hVy.mul (h1.add h2)
  have hF1x : HasDerivAt
      (fun x ↦ acousticVolFactor eos φ (x, p.2) *
        (a (x, p.2) * partialY ψ (x, p.2) + (-b (x, p.2)) * partialX ψ (x, p.2)))
      (partialX (acousticVolFactor eos φ) p * (a p * partialY ψ p + (-b p) * partialX ψ p) +
        acousticVolFactor eos φ p *
          ((partialX a p * partialY ψ p + a p * partialXY ψ p) +
            ((-partialX b p) * partialX ψ p + (-b p) * partialXX ψ p))) p.1 := by
    have h1 : HasDerivAt (fun x ↦ a (x, p.2) * partialY ψ (x, p.2))
        (partialX a p * partialY ψ p + a p * partialXY ψ p) p.1 := hax.mul hψxy
    have h2 : HasDerivAt (fun x ↦ (-b (x, p.2)) * partialX ψ (x, p.2))
        ((-partialX b p) * partialX ψ p + (-b p) * partialXX ψ p) p.1 := (hbx.neg).mul hψxx
    exact hVx.mul (h1.add h2)
  rw [acousticWaveOp_def]
  have heq0 : (fun q ↦ acousticVolFactor eos φ q *
      (acousticInvMetric (eos.soundSpeed (potentialSpeed φ q)) (partialY φ q) (partialX φ q) 0 0 *
        partialY ψ q +
       acousticInvMetric (eos.soundSpeed (potentialSpeed φ q)) (partialY φ q) (partialX φ q) 0 1 *
        partialX ψ q)) =
    fun q ↦ acousticVolFactor eos φ q * ((-1) * partialY ψ q + a q * partialX ψ q) := by
    ext q
    simp only [a, invMetricA, acousticInvMetric_def, mat2_zero_zero, mat2_zero_one]
  have heq1 : (fun q ↦ acousticVolFactor eos φ q *
      (acousticInvMetric (eos.soundSpeed (potentialSpeed φ q)) (partialY φ q) (partialX φ q) 1 0 *
        partialY ψ q +
       acousticInvMetric (eos.soundSpeed (potentialSpeed φ q)) (partialY φ q) (partialX φ q) 1 1 *
        partialX ψ q)) =
    fun q ↦ acousticVolFactor eos φ q * (a q * partialY ψ q + (-b q) * partialX ψ q) := by
    ext q
    simp only [a, b, invMetricA, invMetricB, acousticInvMetric_def,
      mat2_one_zero, mat2_one_one, neg_div]
  rw [heq0, heq1,
    partialY_def (fun q ↦ acousticVolFactor eos φ q * ((-1) * partialY ψ q + a q * partialX ψ q)),
    hF0y.deriv,
    partialX_def (fun q ↦ acousticVolFactor eos φ q * (a q * partialY ψ q + (-b q) * partialX ψ q)),
    hF1x.deriv, hsymm]
  have hg00 : gInv 0 0 = -1 := rfl
  have hg01 : gInv 0 1 = a p := rfl
  have hg10 : gInv 1 0 = a p := rfl
  have hg11 : gInv 1 1 = -b p := by
    simp only [gInv, b, invMetricB, acousticInvMetric_def, mat2_one_one, neg_div]
  rw [hg00, hg01, hg10, hg11]
  have hVne : acousticVolFactor eos φ p ≠ 0 := hV_pos.ne'
  field_simp [hVne]
  ring

private lemma principalOp_derivs_zero {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (hφ : ContDiffOn ℝ 3 φ U)
    (hq : potentialSpeed φ p ∈ Set.Ioo eos.qCr eos.qMax)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0)
    (hsol : ∀ q ∈ U, steadyPotentialOp eos φ q = 0) :
    let a := invMetricA eos φ
    let b := invMetricB eos φ
    (-partialYY (partialY φ) p + 2 * a p * partialXY (partialY φ) p -
        b p * partialXX (partialY φ) p =
      -2 * partialY a p * partialX (partialY φ) p + partialY b p * partialX (partialX φ) p) ∧
    (-partialYY (partialX φ) p + 2 * a p * partialXY (partialX φ) p -
        b p * partialXX (partialX φ) p =
      -2 * partialX a p * partialY (partialX φ) p + partialX b p * partialX (partialX φ) p) := by
  intro a b
  have hφ_at : ContDiffAt ℝ 3 φ p := hφ.contDiffAt (hU.mem_nhds hp)
  have hPhi1_c2 : ContDiffAt ℝ 2 (partialY φ) p := contDiffAt_partialY_two hφ_at
  have hPhi2_c2 : ContDiffAt ℝ 2 (partialX φ) p := contDiffAt_partialX_two hφ_at
  have hPhi1_d : DifferentiableAt ℝ (partialY φ) p := hPhi1_c2.differentiableAt (by norm_num)
  have hPhi2_d : DifferentiableAt ℝ (partialX φ) p := hPhi2_c2.differentiableAt (by norm_num)
  have hqIoo : potentialSpeed φ p ∈ Set.Ioo 0 eos.qMax := ⟨eos.qCr_pos.trans hq.1, hq.2⟩
  obtain ⟨ha_diff, hb_diff, hden_diff⟩ := differentiableAt_invMetric_coeffs hφ_at hq hy
  -- Show `acousticPrincipalOp eos φ` vanishes on a neighborhood of `p`.
  have hspd_cont : ContinuousAt (potentialSpeed φ) p := by
    have h1 : ContinuousAt (fun q ↦ partialX φ q ^ 2 + partialY φ q ^ 2) p :=
      (hPhi2_d.continuousAt.pow 2).add (hPhi1_d.continuousAt.pow 2)
    exact Real.continuous_sqrt.continuousAt.comp h1
  have hprin_zero : ∀ᶠ q in 𝓝 p, acousticPrincipalOp eos φ q = 0 := by
    have hU_ev : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
    have hq_ev : ∀ᶠ q in 𝓝 p, potentialSpeed φ q ∈ Set.Ioo 0 eos.qMax :=
      hspd_cont.eventually (isOpen_Ioo.mem_nhds hqIoo)
    have hy_ev : ∀ᶠ q in 𝓝 p,
        eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2 ≠ 0 :=
      hden_diff.continuousAt.eventually (isOpen_ne.mem_nhds hy)
    filter_upwards [hU_ev, hq_ev, hy_ev] with q hqU hqI hqy
    exact (acousticPrincipalOp_eq_zero_iff eos φ q (eos.soundSpeed_pos _ hqI).ne' hqy).mpr
      (hsol q hqU)
  have hprin_eq : acousticPrincipalOp eos φ =
      fun q ↦ -partialYY φ q + 2 * a q * partialXY φ q - b q * partialXX φ q := by
    ext q
    simp only [acousticPrincipalOp_def, acousticInvMetric_def, a, b, invMetricA, invMetricB,
      mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
    ring
  -- Express 3rd partials cleanly using `ContDiffAt ℝ 2` of `partialY φ` and `partialX φ`.
  have h3_yy_y : HasDerivAt (fun y ↦ partialYY φ (p.1, y)) (partialYY (partialY φ) p) p.2 :=
    hasDerivAt_partialY_y hPhi1_c2
  have h3_yy_x : HasDerivAt (fun x ↦ partialYY φ (x, p.2)) (partialXY (partialY φ) p) p.1 :=
    hasDerivAt_partialY_x hPhi1_c2
  have h3_xy_y : HasDerivAt (fun y ↦ partialXY φ (p.1, y)) (partialYX (partialY φ) p) p.2 :=
    hasDerivAt_partialX_y hPhi1_c2
  have h3_xy_x : HasDerivAt (fun x ↦ partialXY φ (x, p.2)) (partialXX (partialY φ) p) p.1 :=
    hasDerivAt_partialX_x hPhi1_c2
  have h3_xx_y : HasDerivAt (fun y ↦ partialXX φ (p.1, y)) (partialYX (partialX φ) p) p.2 :=
    hasDerivAt_partialX_y hPhi2_c2
  have h3_xx_x : HasDerivAt (fun x ↦ partialXX φ (x, p.2)) (partialXX (partialX φ) p) p.1 :=
    hasDerivAt_partialX_x hPhi2_c2
  -- Symmetry of mixed 2nd and 3rd partials.
  have h2_symm : partialYX φ p = partialXY φ p :=
    partialYX_eq_partialXY (hφ_at.of_le (by norm_num))
  have h3_symm1 : partialYX (partialY φ) p = partialXY (partialY φ) p :=
    partialYX_eq_partialXY hPhi1_c2
  have h3_symm2 : partialYX (partialX φ) p = partialXY (partialX φ) p :=
    partialYX_eq_partialXY hPhi2_c2
  have h_xy_ev : ∀ᶠ q in 𝓝 p, partialY (partialX φ) q = partialX (partialY φ) q := by
    filter_upwards [hφ_at.eventually (by simp)] with q hq
    exact partialYX_eq_partialXY (hq.of_le (by norm_num))
  have h3_xy_Phi2 : partialXY (partialX φ) p = partialXX (partialY φ) p := by
    have h1 := hasDerivAt_partialY_x hPhi2_c2
    have h2 := hasDerivAt_partialX_x hPhi1_c2
    have hev : (fun x ↦ partialY (partialX φ) (x, p.2)) =ᶠ[𝓝 p.1]
        (fun x ↦ partialX (partialY φ) (x, p.2)) :=
      (show ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1 by fun_prop).eventually h_xy_ev
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have h3_yy_Phi2 : partialYY (partialX φ) p = partialYX (partialY φ) p := by
    have h1 := hasDerivAt_partialY_y hPhi2_c2
    have h2 := hasDerivAt_partialX_y hPhi1_c2
    have hev : (fun y ↦ partialY (partialX φ) (p.1, y)) =ᶠ[𝓝 p.2]
        (fun y ↦ partialX (partialY φ) (p.1, y)) :=
      (show ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 by fun_prop).eventually h_xy_ev
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hay := hasDerivAt_partialY_of_differentiableAt ha_diff
  have hax := hasDerivAt_partialX_of_differentiableAt ha_diff
  have hby := hasDerivAt_partialY_of_differentiableAt hb_diff
  have hbx := hasDerivAt_partialX_of_differentiableAt hb_diff
  constructor
  · have hdy : HasDerivAt (fun y ↦ acousticPrincipalOp eos φ (p.1, y))
        (-partialYY (partialY φ) p +
          ((2 * partialY a p) * partialXY φ p + 2 * a p * partialYX (partialY φ) p) -
          (partialY b p * partialXX φ p + b p * partialYX (partialX φ) p)) p.2 := by
      rw [hprin_eq]
      exact (h3_yy_y.neg.add ((hay.const_mul 2).mul h3_xy_y)).sub (hby.mul h3_xx_y)
    have hdy0 : HasDerivAt (fun y ↦ acousticPrincipalOp eos φ (p.1, y)) 0 p.2 := by
      refine (hasDerivAt_const p.2 (0 : ℝ)).congr_of_eventuallyEq ?_
      exact (show ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 by fun_prop).eventually hprin_zero
    have heq := hdy.unique hdy0
    rw [h3_symm1, h3_symm2, h3_xy_Phi2] at heq
    change -partialYY (partialY φ) p + 2 * a p * partialXY (partialY φ) p -
        b p * partialXX (partialY φ) p =
      -2 * partialY a p * partialXY φ p + partialY b p * partialXX φ p
    linarith
  · have hdx : HasDerivAt (fun x ↦ acousticPrincipalOp eos φ (x, p.2))
        (-partialXY (partialY φ) p +
          ((2 * partialX a p) * partialXY φ p + 2 * a p * partialXX (partialY φ) p) -
          (partialX b p * partialXX φ p + b p * partialXX (partialX φ) p)) p.1 := by
      rw [hprin_eq]
      exact (h3_yy_x.neg.add ((hax.const_mul 2).mul h3_xy_x)).sub (hbx.mul h3_xx_x)
    have hdx0 : HasDerivAt (fun x ↦ acousticPrincipalOp eos φ (x, p.2)) 0 p.1 := by
      refine (hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq ?_
      exact (show ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1 by fun_prop).eventually hprin_zero
    have heq := hdx.unique hdx0
    rw [← h3_symm1, ← h3_yy_Phi2, ← h3_xy_Phi2, ← h2_symm] at heq
    change -partialYY (partialX φ) p + 2 * a p * partialXY (partialX φ) p -
        b p * partialXX (partialX φ) p =
      -2 * partialX a p * partialYX φ p + partialX b p * partialXX φ p
    linarith

/-- **First acoustic wave equation (`\eqref{eq:Phi}`)** for $\Phi_1 = \partial_y \varphi$:
every $C^3$ supersonic solution of `steadyPotentialOp eos φ = 0` on an open set $U$ with
$c^2 - (\partial_y\varphi)^2 \ne 0$ at $p \in U$ satisfies
$\Box_{g(\Phi)} \Phi_1(p) = \mathcal{N}_1(\Phi_1, \Phi_2)(p)$. -/
theorem acousticWaveOp_Phi1_eq_waveNonlinearity1 {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (hφ : ContDiffOn ℝ 3 φ U)
    (hq : potentialSpeed φ p ∈ Set.Ioo eos.qCr eos.qMax)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0)
    (hsol : ∀ q ∈ U, steadyPotentialOp eos φ q = 0) :
    acousticWaveOp eos φ (partialY φ) p = waveNonlinearity1 eos φ p := by
  have hφ_at : ContDiffAt ℝ 3 φ p := hφ.contDiffAt (hU.mem_nhds hp)
  have hexp := acousticWaveOp_expand hφ_at (contDiffAt_partialY_two hφ_at) hq hy
  have hprin := (principalOp_derivs_zero hU hp hφ hq hy hsol).1
  rw [waveNonlinearity1_def]
  rw [invMetricA_eq, invMetricB_eq] at hexp hprin
  dsimp only at hexp hprin ⊢
  rw [hexp, hprin]
  ring

/-- **Second acoustic wave equation (`\eqref{eq:Phi}`)** for $\Phi_2 = \partial_x \varphi$:
every $C^3$ supersonic solution of `steadyPotentialOp eos φ = 0` on an open set $U$ with
$c^2 - (\partial_y\varphi)^2 \ne 0$ at $p \in U$ satisfies
$\Box_{g(\Phi)} \Phi_2(p) = \mathcal{N}_2(\Phi_1, \Phi_2)(p)$. -/
theorem acousticWaveOp_Phi2_eq_waveNonlinearity2 {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (hφ : ContDiffOn ℝ 3 φ U)
    (hq : potentialSpeed φ p ∈ Set.Ioo eos.qCr eos.qMax)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0)
    (hsol : ∀ q ∈ U, steadyPotentialOp eos φ q = 0) :
    acousticWaveOp eos φ (partialX φ) p = waveNonlinearity2 eos φ p := by
  have hφ_at : ContDiffAt ℝ 3 φ p := hφ.contDiffAt (hU.mem_nhds hp)
  have hexp := acousticWaveOp_expand hφ_at (contDiffAt_partialX_two hφ_at) hq hy
  have hprin := (principalOp_derivs_zero hU hp hφ hq hy hsol).2
  rw [waveNonlinearity2_def]
  rw [invMetricA_eq, invMetricB_eq] at hexp hprin
  dsimp only at hexp hprin ⊢
  rw [hexp, hprin]
  ring

end WaveSystem

/-! ### 2. Dynamical Coordinate Pullback of the Acoustic Metric -/

section DynamicalPullback

private lemma lorentzInner_acousticMetric_XRaw_relations {c Φ₁ Φ₂ : ℝ} {L : Fin 2 → ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0)
    (hL0 : L 0 = 1) (hnull : lorentzInner (acousticMetric c Φ₁ Φ₂) L L = 0) :
    let XRaw := radialXRaw (acousticInvMetric c Φ₁ Φ₂) L
    XRaw 0 = 0 ∧
      lorentzInner (acousticMetric c Φ₁ Φ₂) L XRaw = -1 ∧
      lorentzInner (acousticMetric c Φ₁ Φ₂) XRaw XRaw = 1 := by
  intro XRaw
  obtain ⟨hX0, _, hLLBar, hLBarLBar⟩ := acousticMetric_nullLBar_relations hc h1 hsup hL0 hnull
  have hlin1 :
      lorentzInner (acousticMetric c Φ₁ Φ₂) L (nullLBar L XRaw) =
        lorentzInner (acousticMetric c Φ₁ Φ₂) L L +
          2 * lorentzInner (acousticMetric c Φ₁ Φ₂) L XRaw := by
    simp only [lorentzInner_def, nullLBar_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hLX : lorentzInner (acousticMetric c Φ₁ Φ₂) L XRaw = -1 := by linarith
  have hgsymm : acousticMetric c Φ₁ Φ₂ 0 1 = acousticMetric c Φ₁ Φ₂ 1 0 := rfl
  have hlin2 :
      lorentzInner (acousticMetric c Φ₁ Φ₂) (nullLBar L XRaw) (nullLBar L XRaw) =
        lorentzInner (acousticMetric c Φ₁ Φ₂) L L +
          4 * lorentzInner (acousticMetric c Φ₁ Φ₂) L XRaw +
          4 * lorentzInner (acousticMetric c Φ₁ Φ₂) XRaw XRaw := by
    simp only [lorentzInner_def, nullLBar_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgsymm]
    ring
  have hXX : lorentzInner (acousticMetric c Φ₁ Φ₂) XRaw XRaw = 1 := by linarith
  exact ⟨hX0, hLX, hXX⟩

/-- **Metric pullback into dynamical coordinates $(t, u)$**:
for any null vector $L = (1, L^1)$ of `acousticMetric c Φ₁ Φ₂`, pulling back the acoustic metric
by the dynamical Jacobian $J = \begin{pmatrix} 1 & 0 \\ L^1 & \mu X_{\mathrm{raw}}^1 \end{pmatrix}$
gives $J^{\mathsf{T}} g(\Phi) J = \begin{pmatrix} 0 & -\mu \\ -\mu & \mu^2 \end{pmatrix}$. -/
theorem dynamicalJacobian_pullback_acousticMetric {c Φ₁ Φ₂ μ : ℝ} {L : Fin 2 → ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0)
    (hL0 : L 0 = 1) (hnull : lorentzInner (acousticMetric c Φ₁ Φ₂) L L = 0) :
    let XRaw := radialXRaw (acousticInvMetric c Φ₁ Φ₂) L
    let J := dynamicalJacobian (L 1) (μ * XRaw 1)
    Jᵀ * acousticMetric c Φ₁ Φ₂ * J = dynMetric μ := by
  intro XRaw J
  obtain ⟨hX0, hLX, hXX⟩ := lorentzInner_acousticMetric_XRaw_relations hc h1 hsup hL0 hnull
  have hgsymm : acousticMetric c Φ₁ Φ₂ 1 0 = acousticMetric c Φ₁ Φ₂ 0 1 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, J, XRaw, dynamicalJacobian_def, dynMetric_def, mat2_zero_zero, mat2_zero_one,
      mat2_one_zero, mat2_one_one]
  · simp only [lorentzInner_def, hL0] at hnull
    linarith
  · simp only [lorentzInner_def, hL0, hX0] at hLX
    linear_combination μ * hLX
  · simp only [lorentzInner_def, hL0, hX0, hgsymm] at hLX
    rw [hgsymm]
    linear_combination μ * hLX
  · simp only [lorentzInner_def, hX0] at hXX
    linear_combination μ ^ 2 * hXX

/-- **Inverse-metric pushforward into dynamical coordinates $(t, u)$**:
under the nullity hypotheses and $\mu \ne 0$, $X_{\mathrm{raw}}^1 \ne 0$, pushing forward
`acousticInvMetric c Φ₁ Φ₂` by $J^{-1}$ yields `dynInvMetric μ`. -/
theorem invDynamicalJacobian_pushforward_acousticInvMetric {c Φ₁ Φ₂ μ : ℝ} {L : Fin 2 → ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0)
    (hL0 : L 0 = 1) (hnull : lorentzInner (acousticMetric c Φ₁ Φ₂) L L = 0)
    (hμ : μ ≠ 0)
    (hXRaw : radialXRaw (acousticInvMetric c Φ₁ Φ₂) L 1 ≠ 0) :
    let XRaw := radialXRaw (acousticInvMetric c Φ₁ Φ₂) L
    let JInv := invDynamicalJacobian (L 1) (μ * XRaw 1)
    JInv * acousticInvMetric c Φ₁ Φ₂ * JInvᵀ = dynInvMetric μ := by
  intro XRaw JInv
  set J := dynamicalJacobian (L 1) (μ * XRaw 1)
  have hXRaw' : XRaw 1 ≠ 0 := hXRaw
  have hμX : μ * XRaw 1 ≠ 0 := mul_ne_zero hμ hXRaw'
  have hJ_mul : J * JInv = 1 := dynamicalJacobian_mul_inv hμX
  have hJInv_mul : JInv * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, J, JInv,
        dynamicalJacobian_def, invDynamicalJacobian_def, mat2_zero_zero, mat2_zero_one,
        mat2_one_zero, mat2_one_one, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
    · ring
    · ring
    · field_simp [hμ, hXRaw']; ring
    · field_simp [hμ, hXRaw']; ring
  have hdyn_mul : dynMetric μ * dynInvMetric μ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, dynMetric_def,
        dynInvMetric_def, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one,
        Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
    · field_simp [hμ]; ring
    · ring
    · field_simp [hμ]; ring
    · field_simp [hμ]; ring
  have hpull : Jᵀ * acousticMetric c Φ₁ Φ₂ * J = dynMetric μ :=
    dynamicalJacobian_pullback_acousticMetric hc h1 hsup hL0 hnull
  have hgInv_g : acousticInvMetric c Φ₁ Φ₂ * acousticMetric c Φ₁ Φ₂ = 1 :=
    acousticInvMetric_mul_acousticMetric hc h1 hsup
  have hprod : (JInv * acousticInvMetric c Φ₁ Φ₂ * JInvᵀ) * dynMetric μ = 1 := by
    rw [← hpull]
    calc (JInv * acousticInvMetric c Φ₁ Φ₂ * JInvᵀ) * (Jᵀ * acousticMetric c Φ₁ Φ₂ * J)
        = JInv * acousticInvMetric c Φ₁ Φ₂ * (JInvᵀ * Jᵀ) * acousticMetric c Φ₁ Φ₂ * J := by
            simp only [Matrix.mul_assoc]
      _ = JInv * acousticInvMetric c Φ₁ Φ₂ * (J * JInv)ᵀ * acousticMetric c Φ₁ Φ₂ * J := by
            rw [Matrix.transpose_mul]
      _ = JInv * (acousticInvMetric c Φ₁ Φ₂ * acousticMetric c Φ₁ Φ₂) * J := by
            rw [hJ_mul, Matrix.transpose_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = JInv * J := by rw [hgInv_g, Matrix.mul_one]
      _ = 1 := hJInv_mul
  calc JInv * acousticInvMetric c Φ₁ Φ₂ * JInvᵀ
      = (JInv * acousticInvMetric c Φ₁ Φ₂ * JInvᵀ) * (dynMetric μ * dynInvMetric μ) := by
          rw [hdyn_mul, Matrix.mul_one]
    _ = ((JInv * acousticInvMetric c Φ₁ Φ₂ * JInvᵀ) * dynMetric μ) * dynInvMetric μ := by
          simp only [Matrix.mul_assoc]
    _ = dynInvMetric μ := by rw [hprod, Matrix.one_mul]

/-- **Covariant Laplace–Beltrami identification in dynamical coordinates $(t, u)$**:
when $\mu(p) > 0$ with $\mu$ differentiable at $p$ and $\psi$ $C^2$ at $p$, `dynWaveOp μ ψ p`
equals the exact covariant Laplace–Beltrami operator of `dynMetric (μ ·)` and
`dynInvMetric (μ ·)` with volume factor $\sqrt{-\det g_{\mathrm{dyn}}(\mu)} = \mu$. -/
theorem dynWaveOp_eq_covariant_laplaceBeltrami {μ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hμpos : 0 < μ p) (hμ : DifferentiableAt ℝ μ p) (hψ : ContDiffAt ℝ 2 ψ p) :
    dynWaveOp μ ψ p =
      (1 / Real.sqrt (-(dynMetric (μ p)).det)) *
        (partialX (fun q ↦ Real.sqrt (-(dynMetric (μ q)).det) *
            (dynInvMetric (μ q) 0 0 * partialX ψ q +
              dynInvMetric (μ q) 0 1 * partialY ψ q)) p +
          partialY (fun q ↦ Real.sqrt (-(dynMetric (μ q)).det) *
            (dynInvMetric (μ q) 1 0 * partialX ψ q +
              dynInvMetric (μ q) 1 1 * partialY ψ q)) p) := by
  have hvol_pos : ∀ {m : ℝ}, 0 < m → Real.sqrt (-(dynMetric m).det) = m := by
    intro m hm
    rw [Matrix.det_fin_two, dynMetric_def]
    simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
    have hsq : -(0 * m ^ 2 - (-m) * (-m)) = m ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hm.le]
  have hμ_ev : ∀ᶠ q in 𝓝 p, 0 < μ q := hμ.continuousAt.eventually (isOpen_Ioi.mem_nhds hμpos)
  have hdμ := hasDerivAt_partialX_of_differentiableAt hμ
  have hdψx := hasDerivAt_partialX_x hψ
  have hdψy := hasDerivAt_partialY_x hψ
  have hdψxy := hasDerivAt_partialX_y hψ
  have hd_inner : HasDerivAt (fun t ↦ μ (t, p.2) * partialX ψ (t, p.2) + partialY ψ (t, p.2))
      ((partialX μ p * partialX ψ p + μ p * partialXX ψ p) + partialXY ψ p) p.1 :=
    (hdμ.mul hdψx).add hdψy
  have hd0 : HasDerivAt
      (fun t ↦ Real.sqrt (-(dynMetric (μ (t, p.2))).det) *
        (dynInvMetric (μ (t, p.2)) 0 0 * partialX ψ (t, p.2) +
          dynInvMetric (μ (t, p.2)) 0 1 * partialY ψ (t, p.2)))
      (-((partialX μ p * partialX ψ p + μ p * partialXX ψ p) + partialXY ψ p)) p.1 := by
    refine hd_inner.neg.congr_of_eventuallyEq ?_
    filter_upwards [(show ContinuousAt (fun t : ℝ ↦ (t, p.2)) p.1 by fun_prop).eventually hμ_ev]
      with t ht
    rw [hvol_pos ht]
    simp only [dynInvMetric_def, mat2_zero_zero, mat2_zero_one, Pi.neg_apply]
    field_simp [ht.ne']
    ring
  have hd1 : HasDerivAt
      (fun u ↦ Real.sqrt (-(dynMetric (μ (p.1, u))).det) *
        (dynInvMetric (μ (p.1, u)) 1 0 * partialX ψ (p.1, u) +
          dynInvMetric (μ (p.1, u)) 1 1 * partialY ψ (p.1, u)))
      (-partialYX ψ p) p.2 := by
    refine hdψxy.neg.congr_of_eventuallyEq ?_
    filter_upwards [(show ContinuousAt (fun u : ℝ ↦ (p.1, u)) p.2 by fun_prop).eventually hμ_ev]
      with u hu
    rw [hvol_pos hu]
    simp only [dynInvMetric_def, mat2_one_zero, mat2_one_one, Pi.neg_apply]
    field_simp [hu.ne']
    ring
  rw [dynWaveOp_def, hvol_pos hμpos]
  rw [partialX_def (fun q ↦ μ q * partialX ψ q + partialY ψ q), hd_inner.deriv]
  rw [partialX_def (fun q ↦ Real.sqrt (-(dynMetric (μ q)).det) *
    (dynInvMetric (μ q) 0 0 * partialX ψ q + dynInvMetric (μ q) 0 1 * partialY ψ q)), hd0.deriv]
  rw [partialY_def (fun q ↦ Real.sqrt (-(dynMetric (μ q)).det) *
    (dynInvMetric (μ q) 1 0 * partialX ψ q + dynInvMetric (μ q) 1 1 * partialY ψ q)), hd1.deriv]
  change -(1 / μ p) * (((partialX μ p * partialX ψ p + μ p * partialXX ψ p) + partialXY ψ p) +
      partialYX ψ p) =
    1 / μ p * (-((partialX μ p * partialX ψ p + μ p * partialXX ψ p) + partialXY ψ p) +
      -partialYX ψ p)
  ring

end DynamicalPullback

/-! ### 3. Section 4.3 Transport Equation for $L^1$ -/

section TransportL1

/-- **Null-radial pairing identity**:
for any null vector $L = (1, L^1)$ of `acousticMetric c Φ₁ Φ₂`,
$L_1 X_{\mathrm{raw}}^1 = -1$, where $L_1 = \sum_\beta g_{1\beta} L^\beta$. -/
theorem lorentzInner_acousticMetric_nullL_XRaw {c Φ₁ Φ₂ : ℝ} {L : Fin 2 → ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0)
    (hL0 : L 0 = 1) (hnull : lorentzInner (acousticMetric c Φ₁ Φ₂) L L = 0) :
    lowerIndex (acousticMetric c Φ₁ Φ₂) L 1 *
      radialXRaw (acousticInvMetric c Φ₁ Φ₂) L 1 = -1 := by
  obtain ⟨hX0, hLX, _⟩ := lorentzInner_acousticMetric_XRaw_relations hc h1 hsup hL0 hnull
  have hgsymm : acousticMetric c Φ₁ Φ₂ 0 1 = acousticMetric c Φ₁ Φ₂ 1 0 := rfl
  have hpair :
      lowerIndex (acousticMetric c Φ₁ Φ₂) L 1 * radialXRaw (acousticInvMetric c Φ₁ Φ₂) L 1 =
        lorentzInner (acousticMetric c Φ₁ Φ₂) L (radialXRaw (acousticInvMetric c Φ₁ Φ₂) L) := by
    simp only [lowerIndex_def, lorentzInner_def, Fin.sum_univ_two, hX0, hgsymm]
    ring
  rw [hpair, hLX]

private lemma hasDerivAt_acousticMetricOfPhi_comp {eos : BernoulliEOS} {Φ₁ Φ₂ : ℝ → ℝ} {s₀ : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ s₀) (hΦ₂ : DifferentiableAt ℝ Φ₂ s₀)
    (hq : flowSpeed (Φ₁ s₀) (Φ₂ s₀) ∈ Set.Ioo eos.qCr eos.qMax) (α β : Fin 2) :
    HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) α β)
      (∑ lam : Fin 2,
        acousticMetricDeriv eos (Φ₁ s₀, Φ₂ s₀) lam α β *
          (if lam = 0 then deriv Φ₁ s₀ else deriv Φ₂ s₀)) s₀ := by
  set f : ℝ × ℝ → ℝ := fun w ↦ acousticMetricOfPhi eos w α β
  have hf : DifferentiableAt ℝ f (Φ₁ s₀, Φ₂ s₀) :=
    differentiableAt_acousticMetricOfPhi eos hq α β
  have hpair : HasDerivAt (fun s ↦ (Φ₁ s, Φ₂ s)) (deriv Φ₁ s₀, deriv Φ₂ s₀) s₀ :=
    HasDerivAt.prodMk hΦ₁.hasDerivAt hΦ₂.hasDerivAt
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt s₀ hpair
  refine hcomp.congr_deriv ?_
  have hv : (deriv Φ₁ s₀, deriv Φ₂ s₀) =
      deriv Φ₁ s₀ • ((1 : ℝ), (0 : ℝ)) + deriv Φ₂ s₀ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv_at hf, ← partialY_eq_fderiv_at hf]
  simp only [Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte, acousticMetricDeriv_def]
  ring

/-- **Null-frame transport equation `\eqref{eq:l1}` for $L^1$**:
along any curve $s \mapsto (\Phi_1(s), \Phi_2(s), L^1(s))$ differentiable at $s_0$ in the
supersonic regime with $c^2 - \Phi_1^2 \ne 0$ and $g(\Phi(s))(L(s), L(s)) = 0$ near $s_0$
(where $L(s) = (1, L^1(s))$),
$$(L^1)'(s_0) = \frac{1}{2} \Bigl(\sum_{\lambda,\alpha,\beta}
H^\lambda_{\alpha\beta} L^\alpha L^\beta \Phi'_\lambda(s_0)\Bigr)
\left(-L^1(s_0) - \frac{\Phi_1(s_0)\Phi_2(s_0)}{c^2 - \Phi_1(s_0)^2}\right).$$ -/
theorem transport_L1_eq_transportL1RHS {eos : BernoulliEOS} {Φ₁ Φ₂ L1 : ℝ → ℝ} {s₀ : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ s₀) (hΦ₂ : DifferentiableAt ℝ Φ₂ s₀)
    (hL1 : DifferentiableAt ℝ L1 s₀)
    (hq : flowSpeed (Φ₁ s₀) (Φ₂ s₀) ∈ Set.Ioo eos.qCr eos.qMax)
    (h1 : eos.soundSpeed (flowSpeed (Φ₁ s₀) (Φ₂ s₀)) ^ 2 - Φ₁ s₀ ^ 2 ≠ 0)
    (hnull : ∀ᶠ s in 𝓝 s₀,
      lorentzInner (acousticMetricOfPhi eos (Φ₁ s, Φ₂ s))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 s)
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 s) = 0) :
    deriv L1 s₀ =
      transportL1RHS (eos.soundSpeed (flowSpeed (Φ₁ s₀) (Φ₂ s₀))) (Φ₁ s₀) (Φ₂ s₀) (L1 s₀)
        (acousticMetricDeriv eos (Φ₁ s₀, Φ₂ s₀))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 s₀)
        (fun i : Fin 2 ↦ if i = 0 then deriv Φ₁ s₀ else deriv Φ₂ s₀) := by
  set c := eos.soundSpeed (flowSpeed (Φ₁ s₀) (Φ₂ s₀))
  set g := acousticMetric c (Φ₁ s₀) (Φ₂ s₀)
  set H := acousticMetricDeriv eos (Φ₁ s₀, Φ₂ s₀)
  set L : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else L1 s₀
  set dΦ : Fin 2 → ℝ := fun i ↦ if i = 0 then deriv Φ₁ s₀ else deriv Φ₂ s₀
  set dg : Fin 2 → Fin 2 → ℝ := fun α β ↦ ∑ lam : Fin 2, H lam α β * dΦ lam
  have hqIoo : flowSpeed (Φ₁ s₀) (Φ₂ s₀) ∈ Set.Ioo 0 eos.qMax := ⟨eos.qCr_pos.trans hq.1, hq.2⟩
  have hc : c ≠ 0 := (eos.soundSpeed_pos _ hqIoo).ne'
  have hsup : c ^ 2 - Φ₁ s₀ ^ 2 - Φ₂ s₀ ^ 2 ≠ 0 := (supersonic_sq_sub_neg eos hq).ne
  have hnull0 : lorentzInner g L L = 0 := hnull.self_of_nhds
  have hpair := lorentzInner_acousticMetric_nullL_XRaw hc h1 hsup (by simp [L]) hnull0
  have hd00 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 0 0) (dg 0 0) s₀ :=
    hasDerivAt_acousticMetricOfPhi_comp hΦ₁ hΦ₂ hq 0 0
  have hd01 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 0 1) (dg 0 1) s₀ :=
    hasDerivAt_acousticMetricOfPhi_comp hΦ₁ hΦ₂ hq 0 1
  have hd10 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 1 0) (dg 1 0) s₀ :=
    hasDerivAt_acousticMetricOfPhi_comp hΦ₁ hΦ₂ hq 1 0
  have hd11 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 1 1) (dg 1 1) s₀ :=
    hasDerivAt_acousticMetricOfPhi_comp hΦ₁ hΦ₂ hq 1 1
  have hL1d : HasDerivAt L1 (deriv L1 s₀) s₀ := hL1.hasDerivAt
  have hterm00 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 0 0 * 1 * 1)
      (dg 0 0) s₀ := by
    simpa using hd00
  have hterm01 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 0 1 * 1 * L1 s)
      (dg 0 1 * L1 s₀ + g 0 1 * deriv L1 s₀) s₀ := by
    refine ((hd01.fun_mul hL1d).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun s ↦ by ring
    · simp only [g, c, acousticMetricOfPhi_def]
  have hterm10 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 1 0 * L1 s * 1)
      (dg 1 0 * L1 s₀ + g 1 0 * deriv L1 s₀) s₀ := by
    refine ((hd10.fun_mul hL1d).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun s ↦ by ring
    · simp only [g, c, acousticMetricOfPhi_def]
  have hterm11 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 1 1 * L1 s * L1 s)
      (dg 1 1 * L1 s₀ * L1 s₀ + g 1 1 * (2 * L1 s₀ * deriv L1 s₀)) s₀ := by
    have hLsq : HasDerivAt (fun s ↦ L1 s * L1 s) (2 * L1 s₀ * deriv L1 s₀) s₀ :=
      (hL1d.fun_mul hL1d).congr_deriv (by ring)
    have hprod := hd11.fun_mul hLsq
    refine (hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring)).congr_deriv ?_
    simp only [g, c, acousticMetricOfPhi_def]
    ring
  have hd_inner : HasDerivAt
      (fun s ↦ lorentzInner (acousticMetricOfPhi eos (Φ₁ s, Φ₂ s))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 s)
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 s))
      (dg 0 0 + (dg 0 1 * L1 s₀ + g 0 1 * deriv L1 s₀) +
        (dg 1 0 * L1 s₀ + g 1 0 * deriv L1 s₀) +
        (dg 1 1 * L1 s₀ * L1 s₀ + g 1 1 * (2 * L1 s₀ * deriv L1 s₀))) s₀ := by
    refine (((hterm00.fun_add hterm01).fun_add hterm10).fun_add hterm11).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun s ↦ by
      simp only [lorentzInner_def, Fin.reduceEq, ↓reduceIte]
  have hd_zero : HasDerivAt
      (fun s ↦ lorentzInner (acousticMetricOfPhi eos (Φ₁ s, Φ₂ s))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 s)
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 s)) 0 s₀ :=
    (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hnull
  have heq0 := hd_inner.unique hd_zero
  have hgsymm : g 0 1 = g 1 0 := rfl
  have hsum_eq :
      ∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * dΦ lam =
        dg 0 0 + dg 0 1 * L1 s₀ + dg 1 0 * L1 s₀ + dg 1 1 * L1 s₀ * L1 s₀ := by
    simp only [dg, L, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]
    ring
  have hlow_eq : lowerIndex g L 1 = g 1 0 + g 1 1 * L1 s₀ := by
    simp only [lowerIndex_def, L, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]
    ring
  have hX1_eq : radialXRaw (acousticInvMetric c (Φ₁ s₀) (Φ₂ s₀)) L 1 =
      -L1 s₀ - Φ₁ s₀ * Φ₂ s₀ / (c ^ 2 - Φ₁ s₀ ^ 2) := by
    simp only [radialXRaw_def, L, acousticInvMetric_def, mat2_zero_one, Fin.reduceEq, ↓reduceIte]
  rw [transportL1RHS_def, hsum_eq, ← hX1_eq]
  rw [hlow_eq] at hpair
  have hlin : (dg 0 0 + dg 0 1 * L1 s₀ + dg 1 0 * L1 s₀ + dg 1 1 * L1 s₀ * L1 s₀) +
      2 * (g 1 0 + g 1 1 * L1 s₀) * deriv L1 s₀ = 0 := by
    rw [hgsymm] at heq0
    linarith
  linear_combination
    -(1 / 2 * radialXRaw (acousticInvMetric c (Φ₁ s₀) (Φ₂ s₀)) L 1) * hlin +
      deriv L1 s₀ * hpair

end TransportL1

/-! ### 4. Section 4.3 Repaired Riccati Transport Equation for $\mu$ -/

section TransportMu

private lemma deriv_gInv01_eq_contraction {eos : BernoulliEOS} {Φ₁ Φ₂ : ℝ → ℝ} {s₀ : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ s₀) (hΦ₂ : DifferentiableAt ℝ Φ₂ s₀)
    (hq : flowSpeed (Φ₁ s₀) (Φ₂ s₀) ∈ Set.Ioo eos.qCr eos.qMax)
    (h1 : eos.soundSpeed (flowSpeed (Φ₁ s₀) (Φ₂ s₀)) ^ 2 - Φ₁ s₀ ^ 2 ≠ 0)
    {L1 : ℝ}
    (hnull : lorentzInner (acousticMetricOfPhi eos (Φ₁ s₀, Φ₂ s₀))
      (fun i : Fin 2 ↦ if i = 0 then 1 else L1)
      (fun i : Fin 2 ↦ if i = 0 then 1 else L1) = 0) :
    let c := eos.soundSpeed (flowSpeed (Φ₁ s₀) (Φ₂ s₀))
    let gInv := acousticInvMetric c (Φ₁ s₀) (Φ₂ s₀)
    let H := acousticMetricDeriv eos (Φ₁ s₀, Φ₂ s₀)
    let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else L1
    let XRaw := radialXRaw gInv L
    let dΦ : Fin 2 → ℝ := fun i ↦ if i = 0 then deriv Φ₁ s₀ else deriv Φ₂ s₀
    HasDerivAt
      (fun s ↦ Φ₁ s * Φ₂ s / (eos.soundSpeed (flowSpeed (Φ₁ s) (Φ₂ s)) ^ 2 - Φ₁ s ^ 2))
      (-XRaw 1 *
        ((∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * dΦ lam) +
          (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * XRaw α * L β * dΦ lam))) s₀ := by
  intro c gInv H L XRaw dΦ
  set a : ℝ → ℝ := fun s ↦
    Φ₁ s * Φ₂ s / (eos.soundSpeed (flowSpeed (Φ₁ s) (Φ₂ s)) ^ 2 - Φ₁ s ^ 2)
  set g := acousticMetric c (Φ₁ s₀) (Φ₂ s₀)
  set dg : Fin 2 → Fin 2 → ℝ := fun α β ↦ ∑ lam : Fin 2, H lam α β * dΦ lam
  have hqIoo : flowSpeed (Φ₁ s₀) (Φ₂ s₀) ∈ Set.Ioo 0 eos.qMax := ⟨eos.qCr_pos.trans hq.1, hq.2⟩
  have hc : c ≠ 0 := (eos.soundSpeed_pos _ hqIoo).ne'
  have hsup : c ^ 2 - Φ₁ s₀ ^ 2 - Φ₂ s₀ ^ 2 ≠ 0 := (supersonic_sq_sub_neg eos hq).ne
  have hc_diff : DifferentiableAt ℝ (fun s ↦ eos.soundSpeed (flowSpeed (Φ₁ s) (Φ₂ s))) s₀ :=
    (differentiableAt_soundSpeed_flowSpeed eos hqIoo).comp s₀ (hΦ₁.prodMk hΦ₂)
  have hden_diff :
      DifferentiableAt ℝ (fun s ↦ eos.soundSpeed (flowSpeed (Φ₁ s) (Φ₂ s)) ^ 2 - Φ₁ s ^ 2) s₀ :=
    (hc_diff.pow 2).sub (hΦ₁.pow 2)
  have ha_diff : DifferentiableAt ℝ a s₀ := DifferentiableAt.div (hΦ₁.mul hΦ₂) hden_diff h1
  have had : HasDerivAt a (deriv a s₀) s₀ := ha_diff.hasDerivAt
  -- Differentiate the 0th row of `gInv(Φ(s)) * g(Φ(s)) = 1` near `s₀`.
  have hspd_cont : ContinuousAt (fun s ↦ flowSpeed (Φ₁ s) (Φ₂ s)) s₀ := by
    have hsum : ContinuousAt (fun s ↦ Φ₁ s ^ 2 + Φ₂ s ^ 2) s₀ :=
      (hΦ₁.continuousAt.pow 2).add (hΦ₂.continuousAt.pow 2)
    exact Real.continuous_sqrt.continuousAt.comp hsum
  have hinv_ev : ∀ᶠ s in 𝓝 s₀,
      acousticInvMetric (eos.soundSpeed (flowSpeed (Φ₁ s) (Φ₂ s))) (Φ₁ s) (Φ₂ s) *
        acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) = 1 := by
    have hq_ev : ∀ᶠ s in 𝓝 s₀, flowSpeed (Φ₁ s) (Φ₂ s) ∈ Set.Ioo eos.qCr eos.qMax :=
      hspd_cont.eventually (isOpen_Ioo.mem_nhds hq)
    have h1_ev : ∀ᶠ s in 𝓝 s₀,
        eos.soundSpeed (flowSpeed (Φ₁ s) (Φ₂ s)) ^ 2 - Φ₁ s ^ 2 ≠ 0 :=
      hden_diff.continuousAt.eventually (isOpen_ne.mem_nhds h1)
    filter_upwards [hq_ev, h1_ev] with s hqs h1s
    have hqsIoo : flowSpeed (Φ₁ s) (Φ₂ s) ∈ Set.Ioo 0 eos.qMax := ⟨eos.qCr_pos.trans hqs.1, hqs.2⟩
    exact acousticInvMetric_mul_acousticMetric
      (eos.soundSpeed_pos _ hqsIoo).ne' h1s (supersonic_sq_sub_neg eos hqs).ne
  have hrow : ∀ β : Fin 2,
      -dg 0 β + (deriv a s₀ * g 1 β + a s₀ * dg 1 β) = 0 := by
    intro β
    have hd0 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 0 β) (dg 0 β) s₀ :=
      hasDerivAt_acousticMetricOfPhi_comp hΦ₁ hΦ₂ hq 0 β
    have hd1 : HasDerivAt (fun s ↦ acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 1 β) (dg 1 β) s₀ :=
      hasDerivAt_acousticMetricOfPhi_comp hΦ₁ hΦ₂ hq 1 β
    have hd_lhs : HasDerivAt
        (fun s ↦ (-1) * acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 0 β +
          a s * acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 1 β)
        (-dg 0 β + (deriv a s₀ * g 1 β + a s₀ * dg 1 β)) s₀ := by
      have h1' : HasDerivAt (fun s ↦ (-1 : ℝ) * acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 0 β)
          (-dg 0 β) s₀ := (hd0.const_mul (-1)).congr_deriv (by ring)
      exact h1'.add (had.mul hd1)
    have hconst : ∀ᶠ s in 𝓝 s₀,
        (-1 : ℝ) * acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 0 β +
          a s * acousticMetricOfPhi eos (Φ₁ s, Φ₂ s) 1 β =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 β := by
      filter_upwards [hinv_ev] with s hs
      have h := congrFun (congrFun hs 0) β
      simpa [Matrix.mul_apply, Fin.sum_univ_two, acousticInvMetric_def, mat2_zero_zero,
        mat2_zero_one, a] using h
    have hd_zero := (hasDerivAt_const s₀ ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 β)).congr_of_eventuallyEq
      hconst
    exact hd_lhs.unique hd_zero
  have hrow0 := hrow 0
  have hrow1 := hrow 1
  -- Contract with `gInv` using `g * gInv = 1`.
  have hggInv := acousticMetric_mul_acousticInvMetric hc h1 hsup
  have h10 : g 1 0 * gInv 0 0 + g 1 1 * gInv 1 0 = 0 := by
    have h := congrFun (congrFun hggInv 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, g, gInv] using h
  have h11 : g 1 0 * gInv 0 1 + g 1 1 * gInv 1 1 = 1 := by
    have h := congrFun (congrFun hggInv 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, g, gInv] using h
  have hg00 : gInv 0 0 = -1 := rfl
  have hg01 : gInv 0 1 = a s₀ := rfl
  have hg10 : gInv 1 0 = a s₀ := rfl
  have hzero_contr :
      (-1 * dg 0 0 + a s₀ * dg 1 0) * -1 + (-1 * dg 0 1 + a s₀ * dg 1 1) * a s₀ = 0 := by
    rw [hg00, hg10] at h10
    have halg : ∀ a₀ da₀ g10 g11 d00 d01 d10 d11 : ℝ,
        -d00 + (da₀ * g10 + a₀ * d10) = 0 →
        -d01 + (da₀ * g11 + a₀ * d11) = 0 →
        g10 * -1 + g11 * a₀ = 0 →
        (-1 * d00 + a₀ * d10) * -1 + (-1 * d01 + a₀ * d11) * a₀ = 0 := by
      intro a₀ da₀ g10 g11 d00 d01 d10 d11 hr0 hr1 h_10
      linear_combination -1 * hr0 + a₀ * hr1 - da₀ * h_10
    exact halg _ _ _ _ _ _ _ _ hrow0 hrow1 h10
  have hda_contr :
      deriv a s₀ =
        -((-1 * dg 0 0 + a s₀ * dg 1 0) * a s₀ + (-1 * dg 0 1 + a s₀ * dg 1 1) * gInv 1 1) := by
    rw [hg01] at h11
    have halg : ∀ a₀ da₀ g10 g11 gInv11 d00 d01 d10 d11 : ℝ,
        -d00 + (da₀ * g10 + a₀ * d10) = 0 →
        -d01 + (da₀ * g11 + a₀ * d11) = 0 →
        g10 * a₀ + g11 * gInv11 = 1 →
        da₀ = -((-1 * d00 + a₀ * d10) * a₀ + (-1 * d01 + a₀ * d11) * gInv11) := by
      intro a₀ da₀ g10 g11 gInv11 d00 d01 d10 d11 hr0 hr1 h_11
      linear_combination a₀ * hr0 + gInv11 * hr1 - da₀ * h_11
    exact halg _ _ _ _ _ _ _ _ _ hrow0 hrow1 h11
  -- Nullity gives `gInv 1 1 = L1 ^ 2 + 2 * a s₀ * L1`.
  have hgInv11 : gInv 1 1 = L1 ^ 2 + 2 * a s₀ * L1 := by
    simp only [lorentzInner_def, acousticMetricOfPhi_def, acousticMetric_def, mat2_zero_zero,
      mat2_zero_one, mat2_one_zero, mat2_one_one, Fin.reduceEq, ↓reduceIte] at hnull
    have hden_ne : c ^ 2 * (c ^ 2 - Φ₁ s₀ ^ 2 - Φ₂ s₀ ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hc) hsup
    have hnum_zero :
        -(c ^ 2 - Φ₁ s₀ ^ 2) * (c ^ 2 - Φ₂ s₀ ^ 2) +
          (-(c ^ 2 - Φ₁ s₀ ^ 2) * Φ₁ s₀ * Φ₂ s₀) * L1 +
          (-(c ^ 2 - Φ₁ s₀ ^ 2) * Φ₁ s₀ * Φ₂ s₀) * L1 +
          (-(c ^ 2 - Φ₁ s₀ ^ 2) ^ 2) * L1 * L1 = 0 := by
      have hmul : (-(c ^ 2 - Φ₁ s₀ ^ 2) * (c ^ 2 - Φ₂ s₀ ^ 2) /
            (c ^ 2 * (c ^ 2 - Φ₁ s₀ ^ 2 - Φ₂ s₀ ^ 2)) * 1 * 1 +
          -(c ^ 2 - Φ₁ s₀ ^ 2) * Φ₁ s₀ * Φ₂ s₀ /
            (c ^ 2 * (c ^ 2 - Φ₁ s₀ ^ 2 - Φ₂ s₀ ^ 2)) * 1 * L1 +
          -(c ^ 2 - Φ₁ s₀ ^ 2) * Φ₁ s₀ * Φ₂ s₀ /
            (c ^ 2 * (c ^ 2 - Φ₁ s₀ ^ 2 - Φ₂ s₀ ^ 2)) * L1 * 1 +
          -(c ^ 2 - Φ₁ s₀ ^ 2) ^ 2 /
            (c ^ 2 * (c ^ 2 - Φ₁ s₀ ^ 2 - Φ₂ s₀ ^ 2)) * L1 * L1) *
          (c ^ 2 * (c ^ 2 - Φ₁ s₀ ^ 2 - Φ₂ s₀ ^ 2)) = 0 := by
        rw [hnull, zero_mul]
      field_simp [hden_ne] at hmul
      linarith
    have hfac : -(c ^ 2 - Φ₁ s₀ ^ 2) *
        ((c ^ 2 - Φ₂ s₀ ^ 2) + 2 * Φ₁ s₀ * Φ₂ s₀ * L1 + (c ^ 2 - Φ₁ s₀ ^ 2) * L1 ^ 2) = 0 := by
      linarith
    have hbr : (c ^ 2 - Φ₂ s₀ ^ 2) + 2 * Φ₁ s₀ * Φ₂ s₀ * L1 + (c ^ 2 - Φ₁ s₀ ^ 2) * L1 ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr h1)
    have h1c : c ^ 2 - Φ₁ s₀ ^ 2 ≠ 0 := h1
    change -(c ^ 2 - Φ₂ s₀ ^ 2) / (c ^ 2 - Φ₁ s₀ ^ 2) =
      L1 ^ 2 + 2 * (Φ₁ s₀ * Φ₂ s₀ / (c ^ 2 - Φ₁ s₀ ^ 2)) * L1
    field_simp [h1c]
    linarith
  -- Conclude via `gInv 0 · = -(L + XRaw)` and `gInv · 1 = -XRaw 1 * L - L1 * (L + XRaw)`.
  refine had.congr_deriv ?_
  have hX0 : XRaw 0 = 0 := by
    simp only [XRaw, radialXRaw_def, L, gInv, acousticInvMetric_def, mat2_zero_zero, ↓reduceIte]
    ring
  have hX1 : XRaw 1 = -L1 - a s₀ := by
    change -L1 - Φ₁ s₀ * Φ₂ s₀ / (c ^ 2 - Φ₁ s₀ ^ 2) = -L1 - a s₀
    rfl
  have hdg01 : dg 0 1 = dg 1 0 := by
    simp only [dg, H, acousticMetricDeriv_def]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have hfun : (fun w ↦ acousticMetricOfPhi eos w 0 1) =
        (fun w ↦ acousticMetricOfPhi eos w 1 0) := by
      ext w
      simp only [acousticMetricOfPhi_def, acousticMetric_def, mat2_zero_one, mat2_one_zero]
    split_ifs <;> rw [hfun]
  have hsumLL :
      ∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * dΦ lam =
        dg 0 0 + dg 0 1 * L1 + dg 1 0 * L1 + dg 1 1 * L1 * L1 := by
    simp only [dg, L, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]
    ring
  have hsumXL :
      ∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * XRaw α * L β * dΦ lam =
        XRaw 1 * (dg 1 0 + dg 1 1 * L1) := by
    simp only [dg, L, hX0, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]
    ring
  rw [hda_contr, hgInv11, hsumLL, hsumXL, hX1, hdg01]
  rw [hdg01] at hzero_contr
  have hfinal : ∀ a₀ d00 d10 d11 : ℝ,
      (-1 * d00 + a₀ * d10) * -1 + (-1 * d10 + a₀ * d11) * a₀ = 0 →
      -((-1 * d00 + a₀ * d10) * a₀ + (-1 * d10 + a₀ * d11) * (L1 ^ 2 + 2 * a₀ * L1)) =
        -(-L1 - a₀) *
          ((d00 + d10 * L1 + d10 * L1 + d11 * L1 * L1) +
            (-L1 - a₀) * (d10 + d11 * L1)) := by
    intro a₀ d00 d10 d11 hz
    linear_combination -L1 * hz
  exact hfinal (a s₀) (dg 0 0) (dg 1 0) (dg 1 1) hzero_contr

/-- **Repaired Riccati transport equation `\eqref{eq:mu}` for $\mu$**:
for planar $(t, u)$ fields $\Phi_1, \Phi_2, \mu, L^1$ differentiable at $p$ in the supersonic
regime with $c^2 - \Phi_1(p)^2 \ne 0$, nullity $g(\Phi)(L, L) = 0$ near $p$, and the dynamical
coordinate commutation relation $L(\mu X_{\mathrm{raw}}^1)(p) = X(L^1)(p)$,
$$L\mu(p) = \omega_1^{\mathrm{true}} + \mu(p)\,\omega_2^{\mathrm{true}}.$$ -/
theorem transport_mu_eq_omega1True_add_mu_omega2True {eos : BernoulliEOS}
    {Φ₁ Φ₂ μ L1 : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ p) (hΦ₂ : DifferentiableAt ℝ Φ₂ p)
    (hμ : DifferentiableAt ℝ μ p) (hL1 : DifferentiableAt ℝ L1 p)
    (hq : flowSpeed (Φ₁ p) (Φ₂ p) ∈ Set.Ioo eos.qCr eos.qMax)
    (h1 : eos.soundSpeed (flowSpeed (Φ₁ p) (Φ₂ p)) ^ 2 - Φ₁ p ^ 2 ≠ 0)
    (hnull : ∀ᶠ q in 𝓝 p,
      lorentzInner (acousticMetricOfPhi eos (Φ₁ q, Φ₂ q))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 q)
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 q) = 0)
    (hcomm : dynL (fun q ↦ μ q *
        (-L1 q - Φ₁ q * Φ₂ q / (eos.soundSpeed (flowSpeed (Φ₁ q) (Φ₂ q)) ^ 2 - Φ₁ q ^ 2))) p =
      dynX L1 p) :
    let c := eos.soundSpeed (flowSpeed (Φ₁ p) (Φ₂ p))
    let gInv := acousticInvMetric c (Φ₁ p) (Φ₂ p)
    let H := acousticMetricDeriv eos (Φ₁ p, Φ₂ p)
    let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else L1 p
    let XRaw := radialXRaw gInv L
    let LΦ : Fin 2 → ℝ := fun i ↦ if i = 0 then dynL Φ₁ p else dynL Φ₂ p
    let XΦ : Fin 2 → ℝ := fun i ↦ if i = 0 then dynX Φ₁ p else dynX Φ₂ p
    dynL μ p = riccatiMuRHS (μ p) (omega1True H L XΦ) (omega2True H L XRaw LΦ) := by
  rcases p with ⟨t₀, u₀⟩
  intro c gInv H L XRaw LΦ XΦ
  have hqIoo : flowSpeed (Φ₁ (t₀, u₀)) (Φ₂ (t₀, u₀)) ∈ Set.Ioo 0 eos.qMax :=
    ⟨eos.qCr_pos.trans hq.1, hq.2⟩
  have hc : c ≠ 0 := (eos.soundSpeed_pos _ hqIoo).ne'
  have hsup : c ^ 2 - Φ₁ (t₀, u₀) ^ 2 - Φ₂ (t₀, u₀) ^ 2 ≠ 0 := (supersonic_sq_sub_neg eos hq).ne
  have hnull0 : lorentzInner (acousticMetric c (Φ₁ (t₀, u₀)) (Φ₂ (t₀, u₀))) L L = 0 :=
    hnull.self_of_nhds
  have hpair : lowerIndex (acousticMetric c (Φ₁ (t₀, u₀)) (Φ₂ (t₀, u₀))) L 1 * XRaw 1 = -1 :=
    lorentzInner_acousticMetric_nullL_XRaw hc h1 hsup (by simp [L]) hnull0
  have hXRaw_ne : XRaw 1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpair; norm_num at hpair
  -- Apply `transport_L1_eq_transportL1RHS` along the `t`-slice (`dynL`) and `u`-slice (`dynX`).
  have hΦ₁_t : DifferentiableAt ℝ (fun t ↦ Φ₁ (t, u₀)) t₀ :=
    (hasDerivAt_partialX_of_differentiableAt hΦ₁).differentiableAt
  have hΦ₂_t : DifferentiableAt ℝ (fun t ↦ Φ₂ (t, u₀)) t₀ :=
    (hasDerivAt_partialX_of_differentiableAt hΦ₂).differentiableAt
  have hL1_t : DifferentiableAt ℝ (fun t ↦ L1 (t, u₀)) t₀ :=
    (hasDerivAt_partialX_of_differentiableAt hL1).differentiableAt
  have hnull_t : ∀ᶠ t in 𝓝 t₀,
      lorentzInner (acousticMetricOfPhi eos (Φ₁ (t, u₀), Φ₂ (t, u₀)))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 (t, u₀))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 (t, u₀)) = 0 :=
    (show ContinuousAt (fun t : ℝ ↦ (t, u₀)) t₀ by fun_prop).eventually hnull
  have hLL1 : dynL L1 (t₀, u₀) = transportL1RHS c (Φ₁ (t₀, u₀)) (Φ₂ (t₀, u₀))
      (L1 (t₀, u₀)) H L LΦ := by
    have h := transport_L1_eq_transportL1RHS hΦ₁_t hΦ₂_t hL1_t hq h1 hnull_t
    have hdΦ : (fun i : Fin 2 ↦
        if i = 0 then deriv (fun t ↦ Φ₁ (t, u₀)) t₀
        else deriv (fun t ↦ Φ₂ (t, u₀)) t₀) = LΦ := by
      ext i; fin_cases i <;> simp only [LΦ, dynL_def, partialX_def]
    rw [hdΦ] at h
    rw [dynL_def, partialX_def]
    exact h
  have hΦ₁_u : DifferentiableAt ℝ (fun u ↦ Φ₁ (t₀, u)) u₀ :=
    (hasDerivAt_partialY_of_differentiableAt hΦ₁).differentiableAt
  have hΦ₂_u : DifferentiableAt ℝ (fun u ↦ Φ₂ (t₀, u)) u₀ :=
    (hasDerivAt_partialY_of_differentiableAt hΦ₂).differentiableAt
  have hL1_u : DifferentiableAt ℝ (fun u ↦ L1 (t₀, u)) u₀ :=
    (hasDerivAt_partialY_of_differentiableAt hL1).differentiableAt
  have hnull_u : ∀ᶠ u in 𝓝 u₀,
      lorentzInner (acousticMetricOfPhi eos (Φ₁ (t₀, u), Φ₂ (t₀, u)))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 (t₀, u))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 (t₀, u)) = 0 :=
    (show ContinuousAt (fun u : ℝ ↦ (t₀, u)) u₀ by fun_prop).eventually hnull
  have hXL1 : dynX L1 (t₀, u₀) = transportL1RHS c (Φ₁ (t₀, u₀)) (Φ₂ (t₀, u₀))
      (L1 (t₀, u₀)) H L XΦ := by
    have h := transport_L1_eq_transportL1RHS hΦ₁_u hΦ₂_u hL1_u hq h1 hnull_u
    have hdΦ : (fun i : Fin 2 ↦
        if i = 0 then deriv (fun u ↦ Φ₁ (t₀, u)) u₀
        else deriv (fun u ↦ Φ₂ (t₀, u)) u₀) = XΦ := by
      ext i; fin_cases i <;> simp only [XΦ, dynX_def, partialY_def]
    rw [hdΦ] at h
    rw [dynX_def, partialY_def]
    exact h
  -- Differentiate `μ(t, u₀) * XRaw^1(t, u₀)` along the `t`-slice.
  have hd_a : HasDerivAt
      (fun t ↦ Φ₁ (t, u₀) * Φ₂ (t, u₀) /
        (eos.soundSpeed (flowSpeed (Φ₁ (t, u₀)) (Φ₂ (t, u₀))) ^ 2 - Φ₁ (t, u₀) ^ 2))
      (-XRaw 1 *
        ((∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam) +
          (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
            H lam α β * XRaw α * L β * LΦ lam))) t₀ := by
    have hnull0' : lorentzInner (acousticMetricOfPhi eos (Φ₁ (t₀, u₀), Φ₂ (t₀, u₀)))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 (t₀, u₀))
        (fun i : Fin 2 ↦ if i = 0 then 1 else L1 (t₀, u₀)) = 0 := by
      simpa only [acousticMetricOfPhi_def] using hnull0
    refine (deriv_gInv01_eq_contraction hΦ₁_t hΦ₂_t hq h1 hnull0').congr_deriv ?_
    have hdΦ : ∀ lam : Fin 2,
        (if lam = 0 then deriv (fun t ↦ Φ₁ (t, u₀)) t₀ else deriv (fun t ↦ Φ₂ (t, u₀)) t₀) =
          LΦ lam := by
      intro lam; fin_cases lam <;> simp only [LΦ, dynL_def, partialX_def]
    dsimp only [c, gInv, H, L, XRaw]
    simp only [hdΦ]
  have hd_L1 : HasDerivAt (fun t ↦ L1 (t, u₀)) (dynL L1 (t₀, u₀)) t₀ :=
    hasDerivAt_partialX_of_differentiableAt hL1
  have hd_μ : HasDerivAt (fun t ↦ μ (t, u₀)) (dynL μ (t₀, u₀)) t₀ :=
    hasDerivAt_partialX_of_differentiableAt hμ
  have hX1_val :
      -L1 (t₀, u₀) - Φ₁ (t₀, u₀) * Φ₂ (t₀, u₀) / (c ^ 2 - Φ₁ (t₀, u₀) ^ 2) = XRaw 1 := by
    simp only [XRaw, radialXRaw_def, L, gInv, acousticInvMetric_def, mat2_zero_one,
      Fin.reduceEq, ↓reduceIte]
  have hd_prod := hd_μ.fun_mul (hd_L1.fun_neg.fun_sub hd_a)
  have hcomm_exp :
      dynL μ (t₀, u₀) * XRaw 1 +
        μ (t₀, u₀) * (-dynL L1 (t₀, u₀) -
          (-XRaw 1 *
            ((∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam) +
              (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
                H lam α β * XRaw α * L β * LΦ lam)))) =
        dynX L1 (t₀, u₀) := by
    have hcomm' := hcomm
    rw [dynL_def, partialX_def, hd_prod.deriv, hX1_val] at hcomm'
    exact hcomm'
  rw [hLL1, hXL1, transportL1RHS_def, transportL1RHS_def, hX1_val] at hcomm_exp
  apply mul_right_cancel₀ hXRaw_ne
  rw [riccatiMuRHS_def, omega1True_def, omega2True_def]
  generalize (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
    H lam α β * L α * L β * LΦ lam) = sLL_L at hcomm_exp ⊢
  generalize (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
    H lam α β * XRaw α * L β * LΦ lam) = sXL_L at hcomm_exp ⊢
  generalize (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
    H lam α β * L α * L β * XΦ lam) = sLL_X at hcomm_exp ⊢
  generalize XRaw 1 = x1 at hcomm_exp ⊢
  generalize dynL μ (t₀, u₀) = dLμ at hcomm_exp ⊢
  generalize μ (t₀, u₀) = μ0 at hcomm_exp ⊢
  linarith

end TransportMu

end Papers.arxiv_2312_17408
