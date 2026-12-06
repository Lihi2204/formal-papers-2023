module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07509.AiryOdeIntegration

import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Relative Integrating/Symmetrizing Factors and Solvable Structure for Example 5.2

This module formalizes the concluding part of Example 5.2 (`\label{f3X3}`--`\label{solvable_ex3}`,
lines 1526--1614) of Pan-Collantes, Muriel, Ruiz, and Romero (`arXiv:2305.07509v1`, *Phys. Scr.*
**98** (2023) 085222):
- relative integrating factors $\mu_3, \mu_2, \mu_1 = 1$ for
  $\mathcal{S}(\Lambda_3), \mathcal{S}(\Lambda_2), \mathcal{S}(\Lambda_1)$ on $U_{\mathrm{solv}}$,
- relative symmetrizing factors $f_3 = 1/\mu_3$, $f_2 = -1/\mu_2$, $f_1 = 1$
  (`\label{f3X3}`--`\label{f2X2}`) via Theorem 4.1
  (`isSymmetrizingFactor_iff_isRelativeIntegratingFactor`),
- non-symmetry proofs showing $Y_3$ is neither a symmetry of $\mathcal{S}(\{A, X_1\})$ nor of
  $\mathcal{S}(\{A\})$ and $Y_2$ is not a symmetry of $\mathcal{S}(\{A\})$,
- verification that $\langle Y_1, Y_2, Y_3 \rangle = \langle f_1 X_1, f_2 X_2, f_3 X_3 \rangle$
  is a solvable structure for $\mathcal{Z} = \mathcal{S}(\{A\})$ on
  $U_{\mathrm{solv}}$.

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 5, Example 5.2 (`\label{f3X3}`--`\label{solvable_ex3}`, lines 1526--1614).

## Formalization Notes

None in this section.
-/

@[expose] public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

/-! ### 4. Relative Integrating/Symmetrizing Factors & Solvable Structure -/

/-- $\mathcal{S}(\Lambda_2)$-integrating factor
$\mu_2(x, u, u_1, u_2) = -\frac{2 u_1 \phi_1'(x) - (2 u_2 + u_1 + 2 x)\phi_1(x)}
{2 u_1 e^{-x/2}(\phi_1'(x)\phi_2(x) - \phi_1(x)\phi_2'(x))}$ (line 1536). -/
def mu2_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯ :=
  opensScalar U_solv
    (fun p : Fin 4 → ℝ ↦ -(airyDenom p) / (2 * p 2 * Real.exp (-p 0 / 2) *
      (deriv phi1 (p 0) * phi2 (p 0) - phi1 (p 0) * deriv phi2 (p 0))))
    (contDiff_airyDenom.neg.contDiffOn.div
      (((contDiffOn_const.mul (contDiffOn_coord U_solv 2)).mul
          (Real.contDiff_exp.contDiffOn.comp ((contDiffOn_coord U_solv 0).neg.div_const 2)
            fun _ _ ↦ Set.mem_univ _)).mul
        (((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_deriv_phi1).mul
            (contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi2)).sub
          ((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi1).mul
            (contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_deriv_phi2))))
      fun _ hp ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp.1)
        (Real.exp_ne_zero _)) (wronskian_phi1_phi2_ne_zero _))

/-- $\mathcal{S}(\Lambda_1)$-integrating factor $\mu_1 = 1$ (line 1540). -/
def mu1_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯ := 1

/-- Nowhere-vanishing of `mu2_airy` on `U_solv`. -/
theorem mu2_airy_ne_zero (p : U_solv) : mu2_airy p ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr p.2.2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) p.2.1)
    (Real.exp_ne_zero _)) (wronskian_phi1_phi2_ne_zero _))

/-- Symmetrizing factor $f_3 = 1 / \mu_3$ of $X_3$ w.r.t. $\mathcal{S}(\{A, X_1, X_2\})$. -/
def f3_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯ :=
  ⟨fun p ↦ (mu3_airy p)⁻¹, mu3_airy.contMDiff.inv₀ mu3_airy_ne_zero⟩

/-- Symmetrizing factor $f_2 = -1 / \mu_2$ of $X_2$ w.r.t. $\mathcal{S}(\{A, X_1\})$. -/
def f2_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯ :=
  ⟨fun p ↦ -(mu2_airy p)⁻¹, (mu2_airy.contMDiff.inv₀ mu2_airy_ne_zero).neg⟩

/-- Symmetrizing factor $f_1 = 1$ of $X_1$ w.r.t. $\mathcal{S}(\{A\})$ (line 1540). -/
def f1_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯ := 1

/-- Nowhere-vanishing of `f3_airy` on `U_solv`. -/
theorem f3_airy_ne_zero (p : U_solv) : f3_airy p ≠ 0 := inv_ne_zero (mu3_airy_ne_zero p)

/-- Nowhere-vanishing of `f2_airy` on `U_solv`. -/
theorem f2_airy_ne_zero (p : U_solv) : f2_airy p ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero (mu2_airy_ne_zero p))

/-- Nowhere-vanishing of `f1_airy` on `U_solv`. -/
theorem f1_airy_ne_zero (p : U_solv) : f1_airy p ≠ 0 := one_ne_zero

/-- Explicit Airy formula `\label{f3X3}` for `f3_airy`. -/
theorem f3_airy_apply (p : U_solv) :
    f3_airy p = (airyDenom p.1) ^ 2 /
      (4 * p.1 2 * (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0))) := by
  change (4 * p.1 2 * (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0)) /
    (airyDenom p.1) ^ 2)⁻¹ = _; rw [inv_div]

/-- Explicit Airy formula `\label{f2X2}` for `f2_airy`. -/
theorem f2_airy_apply (p : U_solv) :
    f2_airy p = 2 * p.1 2 * Real.exp (-p.1 0 / 2) *
      (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0)) / airyDenom p.1 := by
  change -(-(airyDenom p.1) / (2 * p.1 2 * Real.exp (-p.1 0 / 2) *
    (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0))))⁻¹ = _
  rw [neg_div, inv_neg, neg_neg, inv_div]

/-- First vector field $Y_1 := f_1 X_1 = \partial_u$. -/
def Y1_airy : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv := f1_airy • X1_solv

/-- Second vector field $Y_2 := f_2 X_2$. -/
def Y2_airy : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv := f2_airy • X2_solv

/-- Third vector field $Y_3 := f_3 X_3$. -/
def Y3_airy : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv := f3_airy • X3_solv

private theorem mlieBracket_inclusion_eq {n : ℕ} {U₁ U₂ : TopologicalSpace.Opens (Fin n → ℝ)}
    (h : U₁ ≤ U₂) {F₁ F₂ : (Fin n → ℝ) → (Fin n → ℝ)} (hF₁ : ContDiffOn ℝ ∞ F₁ U₂)
    (hF₂ : ContDiffOn ℝ ∞ F₂ U₂) (p : U₁) :
    mlieBracket 𝓘(ℝ, Fin n → ℝ) (opensVF U₁ F₁ (hF₁.mono h)) (opensVF U₁ F₂ (hF₂.mono h)) p =
      mlieBracket 𝓘(ℝ, Fin n → ℝ) (opensVF U₂ F₁ hF₁) (opensVF U₂ F₂ hF₂)
        (TopologicalSpace.Opens.inclusion h p) := by
  rw [mlieBracket_opensVF_apply, mlieBracket_opensVF_apply]

private theorem mlieBracket_X1_A_solv (p : U_solv) : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X1_solv A_solv p =
  0 := by
  have h : mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
      (opensVF U_solv X1_airy_raw (contDiffOn_X1_airy_raw.mono U_solv_le_U_airy))
      (opensVF U_solv A_airy_raw (contDiffOn_A_airy_raw.mono U_solv_le_U_airy)) p = 0 := by
    rw [mlieBracket_inclusion_eq U_solv_le_U_airy]; exact mlieBracket_X1_A_airy _
  exact h

private theorem mlieBracket_X2_A_solv (p : U_solv) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X2_solv A_solv p =
      X1_solv p + ((p.1 3 + p.1 0) / p.1 2) • X2_solv p := by
  have h : mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
      (opensVF U_solv X2_airy_raw (contDiffOn_X2_airy_raw.mono U_solv_le_U_airy))
      (opensVF U_solv A_airy_raw (contDiffOn_A_airy_raw.mono U_solv_le_U_airy)) p =
      X1_solv p + ((p.1 3 + p.1 0) / p.1 2) • X2_solv p := by
    rw [mlieBracket_inclusion_eq U_solv_le_U_airy]; exact mlieBracket_X2_A_airy _
  exact h

private theorem mlieBracket_X2_X1_solv (p : U_solv) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X2_solv X1_solv p = 0 := by
  have h : mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
      (opensVF U_solv X2_airy_raw (contDiffOn_X2_airy_raw.mono U_solv_le_U_airy))
      (opensVF U_solv X1_airy_raw (contDiffOn_X1_airy_raw.mono U_solv_le_U_airy)) p = 0 := by
    rw [mlieBracket_inclusion_eq U_solv_le_U_airy]; exact mlieBracket_X2_X1_airy _
  exact h

private theorem mpullback_inclusion_form2_apply {n : ℕ} {U₁ U₂ : TopologicalSpace.Opens (Fin n → ℝ)}
    (h : U₁ ≤ U₂) (γ : SmoothForm 𝓘(ℝ, Fin n → ℝ) U₂ ℝ 2) (p : U₁)
    (u : Fin 2 → TangentSpace 𝓘(ℝ, Fin n → ℝ) p) :
    (SmoothForm.mpullback (TopologicalSpace.Opens.inclusion h) (contMDiff_inclusion h) γ).1 p u =
      γ.1 (TopologicalSpace.Opens.inclusion h p) u := by
  rw [SmoothForm.mpullback_apply]; congr 1; ext i; exact Manifold.mfderiv_inclusion_apply h p (u i)

/-- Restricted $\mathcal{Z}$-relatedness on `U_solv`. -/
theorem areZRelated_solv :
    AreZRelated (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv]
      ![omega1_solv, omega2_solv, omega3_solv] := by
  let ι := TopologicalSpace.Opens.inclusion U_solv_le_U_airy
  have hι : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ ι := contMDiff_inclusion U_solv_le_U_airy
  obtain ⟨_, hForms_airy, hchar_airy⟩ := areZRelated_airy
  have hli_solv : ∀ p : U_solv, LinearIndependent ℝ ![A_solv p, X1_solv p, X2_solv p, X3_solv p] :=
    fun p ↦ by
      have heq : (![A_solv p, X1_solv p, X2_solv p, X3_solv p] :
          Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) =
          ![A_airy (ι p), X1_airy (ι p), X2_airy (ι p), X3_airy (ι p)] := by
        funext j; fin_cases j <;> rfl
      rw [heq]; exact linearIndependent_frame_airy (ι p)
  have hCInf_solv : IsCInfStructure (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] :=
    isCInfStructure_of_airy_brackets hli_solv mlieBracket_X1_A_solv mlieBracket_X2_A_solv
      mlieBracket_X2_X1_solv (fun p ↦ p.2.1)
  have hchar_solv : ∀ k : Fin 3, ∀ p : U_solv,
      characteristicDistribution (tailForms ![omega1_solv, omega2_solv, omega3_solv] k.castSucc) p =
      spanDistribution
        (partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] k.castSucc) p := by
    intro k p; ext v; let v' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (ι p) := v
    have hv_iff : v ∈ characteristicDistribution
        (tailForms ![omega1_solv, omega2_solv, omega3_solv] k.castSucc) p ↔
        v' ∈ characteristicDistribution
          (tailForms ![omega1_airy, omega2_airy, omega3_airy] k.castSucc) (ι p) := by
      simp only [mem_characteristicDistribution_iff]; refine forall_congr' fun j ↦ ?_
      rw [airy_tailForms_apply_def, airy_tailForms_apply_def]
      have hform : (![omega1_solv, omega2_solv, omega3_solv] ⟨k.castSucc.1 + j.1, by omega⟩) =
          SmoothForm.mpullback ι hι
            (![omega1_airy, omega2_airy, omega3_airy] ⟨k.castSucc.1 + j.1, by omega⟩) := by
        fin_cases k <;> fin_cases j <;> rfl
      rw [hform, mpullback_inclusion_form_apply]
    have hpf : ∀ a : Fin (1 + k.castSucc.1),
        (partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] k.castSucc a) p =
          (partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy] k.castSucc a)
            (ι p) := Fin.addCases
      (fun i ↦ by
        rw [airy_partialFrame_apply_def, airy_partialFrame_apply_def, Fin.append_left,
          Fin.append_left]; rfl)
      (fun j ↦ by
        rw [airy_partialFrame_apply_def, airy_partialFrame_apply_def, Fin.append_right,
          Fin.append_right]
        fin_cases k <;> fin_cases j <;> rfl)
    rw [hv_iff.trans (by rw [hchar_airy k (ι p)]), mem_spanDistribution_iff,
      mem_spanDistribution_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · exact (Finset.sum_congr rfl fun a _ ↦ congrArg (c a • ·) (hpf a)).trans hc
    · exact (Finset.sum_congr rfl fun a _ ↦ congrArg (c a • ·) (hpf a).symm).trans hc
  refine ⟨hCInf_solv, ⟨fun p ↦ ?_,
    fun p ↦ (hchar_solv 0 p).trans (by congr 1; ext i; fin_cases i; rfl), fun k i ↦ ?_⟩,
    hchar_solv⟩
  · have hli := hForms_airy.1 (ι p); rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc; apply hli c; ext u; rw [show u = ![u 0] by ext j; fin_cases j; rfl]
    let v0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p := u 0
    have h0 := congrArg (fun φ ↦ φ ![v0]) hc
    have h1 : (omega1_solv.1 p) ![v0] = (omega1_airy.1 (ι p)) ![u 0] :=
      mpullback_inclusion_form_apply U_solv_le_U_airy omega1_airy p v0
    have h2 : (omega2_solv.1 p) ![v0] = (omega2_airy.1 (ι p)) ![u 0] :=
      mpullback_inclusion_form_apply U_solv_le_U_airy omega2_airy p v0
    have h3 : (omega3_solv.1 p) ![v0] = (omega3_airy.1 (ι p)) ![u 0] :=
      mpullback_inclusion_form_apply U_solv_le_U_airy omega3_airy p v0
    have hsum0 : c 0 * (omega1_solv.1 p) ![v0] + c 1 * (omega2_solv.1 p) ![v0] +
        c 2 * (omega3_solv.1 p) ![v0] = 0 := by
      simpa [Fin.sum_univ_three] using h0
    have hsum1 : (∑ i : Fin 3, c i • (![omega1_airy, omega2_airy, omega3_airy] i).1 (ι p)) ![u 0] =
        c 0 * (omega1_airy.1 (ι p)) ![u 0] + c 1 * (omega2_airy.1 (ι p)) ![u 0] +
          c 2 * (omega3_airy.1 (ι p)) ![u 0] := by simp [Fin.sum_univ_three]
    rw [hsum1, ← h1, ← h2, ← h3]; exact hsum0
  · obtain ⟨theta, htheta⟩ := hForms_airy.2.2 k i
    refine ⟨fun b ↦ SmoothForm.mpullback ι hι (theta b), fun p ↦ ?_⟩
    have htail : tailForms ![omega1_solv, omega2_solv, omega3_solv] k.castSucc i =
        SmoothForm.mpullback ι hι
          (tailForms ![omega1_airy, omega2_airy, omega3_airy] k.castSucc i) := by
      rw [airy_tailForms_apply_def, airy_tailForms_apply_def]; fin_cases k <;> fin_cases i <;> rfl
    rw [htail, ← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback]; ext u
    let u' : Fin 2 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (ι p) := u
    rw [mpullback_inclusion_form2_apply, mextDerivₗ_apply]
    have hth : (mextDeriv (tailForms ![omega1_airy, omega2_airy, omega3_airy] k.castSucc i).1
        (ι p)) u' = (∑ b, RoughForm.wedge (theta b).1
          (tailForms ![omega1_airy, omega2_airy, omega3_airy] k.castSucc b).1 (ι p)) u' :=
      congrArg (fun φ ↦ φ u') (htheta (ι p))
    rw [hth, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have htail_b : tailForms ![omega1_solv, omega2_solv, omega3_solv] k.castSucc b =
        SmoothForm.mpullback ι hι
          (tailForms ![omega1_airy, omega2_airy, omega3_airy] k.castSucc b) := by
      rw [airy_tailForms_apply_def, airy_tailForms_apply_def]; fin_cases k <;> fin_cases b <;> rfl
    have hpb : (SmoothForm.mpullback ι hι (SmoothForm.wedge (theta b)
        (tailForms ![omega1_airy, omega2_airy, omega3_airy] k.castSucc b))).1 p u =
        (SmoothForm.wedge (theta b)
          (tailForms ![omega1_airy, omega2_airy, omega3_airy] k.castSucc b)).1 (ι p) u :=
      mpullback_inclusion_form2_apply U_solv_le_U_airy _ p u
    rw [SmoothForm.mpullback_wedge, SmoothForm.coe_wedge, SmoothForm.coe_wedge] at hpb
    dsimp only [u']; rw [htail_b]; exact hpb.symm

/-- $\mu_3$ is a relative integrating factor of $\omega_3$ w.r.t. $\mathcal{S}(\Lambda_3)$
on `U_solv`. -/
theorem isRelativeIntegratingFactor_mu3_airy :
    IsRelativeIntegratingFactor ![omega1_solv, omega2_solv, omega3_solv] 2 mu3_airy := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl,
    isRelativeIntegratingFactor_last_iff_isIntegratingFactor]
  refine ⟨mu3_airy_ne_zero, ?_⟩
  rw [show (![omega1_solv, omega2_solv, omega3_solv] : Fin 3 → _) (Fin.last 2) = omega3_solv from
    rfl,
    ← mextDeriv_I3_airy]
  ext p u; rw [mextDerivₗ_apply, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]; rfl

private theorem mextDeriv_omega2_solv_apply (p : U_solv) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    mextDeriv omega2_solv.1 p ![v, w] = v 3 * w 0 - w 3 * v 0 := by
  let v' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) := v
  let w' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) := w
  rw [← mextDerivₗ_apply, omega2_solv_def]
  rw [SmoothForm.mextDerivₗ_mpullback, mpullback_inclusion_form2_apply, mextDerivₗ_apply]
  exact mextDeriv_omega2_airy_apply (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) v' w'

/-- $\mu_2$ is a relative integrating factor of $\omega_2$ w.r.t. $\mathcal{S}(\Lambda_2)$
on `U_solv`. -/
theorem isRelativeIntegratingFactor_mu2_airy :
    IsRelativeIntegratingFactor ![omega1_solv, omega2_solv, omega3_solv] 1 mu2_airy := by
  refine ⟨mu2_airy_ne_zero, ?_⟩
  let a2 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯ :=
    opensScalar U_solv
      (fun p : Fin 4 → ℝ ↦ -(phi1 (p 0) / (p 2 * Real.exp (-p 0 / 2) *
        (deriv phi1 (p 0) * phi2 (p 0) - phi1 (p 0) * deriv phi2 (p 0)))))
      (((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi1).div
        (((contDiffOn_coord U_solv 2).mul
          (Real.contDiff_exp.contDiffOn.comp ((contDiffOn_coord U_solv 0).neg.div_const 2)
            fun _ _ ↦ Set.mem_univ _)).mul
          (((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_deriv_phi1).mul
              (contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi2)).sub
            ((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi1).mul
              (contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_deriv_phi2))))
        fun _ hp ↦ mul_ne_zero (mul_ne_zero hp.1 (Real.exp_ne_zero _))
          (wronskian_phi1_phi2_ne_zero _)).neg)
  let dxS : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_solv ℝ 1 := opensCoordForm U_solv 0
  refine ⟨fun _ ↦ a2 • omega2_solv - mu2_airy • dxS, fun p ↦ ?_⟩
  ext u; rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl]
  rw [ContinuousAlternatingMap.sum_apply]
  change mextDeriv (mu2_airy • omega2_solv).1 p ![u 0, u 1] =
    ∑ j : Fin 1, (RoughForm.wedge ((fun _ : Fin 1 ↦ a2 • omega2_solv - mu2_airy • dxS) j).1
      (tailForms ![omega1_solv, omega2_solv, omega3_solv] (Fin.succ 1) j).1 p) ![u 0, u 1]
  rw [Fin.sum_univ_one]
  change mextDeriv (mu2_airy • omega2_solv).1 p ![u 0, u 1] =
    RoughForm.wedge (a2 • omega2_solv - mu2_airy • dxS).1 omega3_solv.1 p ![u 0, u 1]
  rw [show (mu2_airy • omega2_solv).1 = fun y : U_solv ↦ mu2_airy y • omega2_solv.1 y from
      funext fun y ↦ by ext v; exact SmoothForm.smul_contMDiffMap_apply _ _ y v,
    mextDeriv_fun_smul_apply (mu2_airy.contMDiff.mdifferentiableAt (by simp))
      (omega2_solv.mdifferentiableAt p) (u 0) (u 1), RoughForm.wedge_apply_one_one,
    mextDeriv_omega2_solv_apply, form_sub_smul_apply, form_sub_smul_apply]
  dsimp only [dxS]
  simp only [SmoothForm.smul_contMDiffMap_apply, opensCoordForm_apply_vec, omega2_solv_apply,
    omega3_solv_apply]
  let mu2_fn (q : Fin 4 → ℝ) : ℝ := -(airyDenom q) / (2 * q 2 * Real.exp (-q 0 / 2) *
    (deriv phi1 (q 0) * phi2 (q 0) - phi1 (q 0) * deriv phi2 (q 0)))
  have hp2_ne : p.1 2 ≠ 0 := p.2.1; have hD_ne : airyDenom p.1 ≠ 0 := p.2.2
  have hexp_ne : Real.exp (-p.1 0 / 2) ≠ 0 := Real.exp_ne_zero _
  have hW_ne := wronskian_phi1_phi2_ne_zero (p.1 0)
  have hden_ne : 2 * p.1 2 * Real.exp (-p.1 0 / 2) *
      (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp2_ne) hexp_ne) hW_ne
  have hmu2_diff : DifferentiableAt ℝ mu2_fn p.1 := by
    have hcd : ContDiffOn ℝ ∞ mu2_fn U_solv := contDiff_airyDenom.neg.contDiffOn.div
      (((contDiffOn_const.mul (contDiffOn_coord U_solv 2)).mul
          (Real.contDiff_exp.contDiffOn.comp ((contDiffOn_coord U_solv 0).neg.div_const 2)
            fun _ _ ↦ Set.mem_univ _)).mul
        (((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_deriv_phi1).mul
            (contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi2)).sub
          ((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi1).mul
            (contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_deriv_phi2))))
      fun _ hp ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp.1)
        (Real.exp_ne_zero _)) (wronskian_phi1_phi2_ne_zero _)
    exact (hcd.differentiableOn (by simp) p.1 p.2).differentiableAt (U_solv.isOpen.mem_nhds p.2)
  have hmu2_deriv (dir : Fin 4 → ℝ) :
      HasDerivAt (fun t : ℝ ↦ mu2_fn (p.1 + t • dir))
        ((-(((2 * p.1 2 * (p.1 0 + 1 / 4) - 2) * phi1 (p.1 0) -
              (2 * p.1 3 + p.1 2 + 2 * p.1 0) * deriv phi1 (p.1 0)) * dir 0 +
            (2 * deriv phi1 (p.1 0) - phi1 (p.1 0)) * dir 2 + (-2 * phi1 (p.1 0)) * dir 3) *
            (2 * p.1 2 * Real.exp (-p.1 0 / 2) *
              (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0))) -
          -(airyDenom p.1) * ((2 * dir 2 * Real.exp (-p.1 0 / 2) +
              2 * p.1 2 * (Real.exp (-p.1 0 / 2) * (-dir 0 / 2))) *
              (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0)))) /
          (2 * p.1 2 * Real.exp (-p.1 0 / 2) *
            (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0))) ^ 2) 0 := by
    dsimp [mu2_fn]
    have hc0 := hasDerivAt_coord_line p.1 dir 0; have hc2 := hasDerivAt_coord_line p.1 dir 2
    have hD := hasDerivAt_airyLinComb_line differentiable_phi1 differentiable_deriv_phi1
      deriv_deriv_phi1 p.1 dir
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-((p.1 + t • dir) 0) / 2))
        (Real.exp (-p.1 0 / 2) * (-dir 0 / 2)) 0 := by
      simpa only [Pi.neg_apply, zero_smul, add_zero] using (hc0.neg.div_const 2).exp
    have hW : HasDerivAt (fun t : ℝ ↦
        deriv phi1 ((p.1 + t • dir) 0) * phi2 ((p.1 + t • dir) 0) -
          phi1 ((p.1 + t • dir) 0) * deriv phi2 ((p.1 + t • dir) 0)) 0 0 := by
      rw [show (fun t : ℝ ↦ deriv phi1 ((p.1 + t • dir) 0) * phi2 ((p.1 + t • dir) 0) -
          phi1 ((p.1 + t • dir) 0) * deriv phi2 ((p.1 + t • dir) 0)) = fun _ : ℝ ↦ -(Real.pi)⁻¹ from
        funext fun t ↦ wronskian_phi1_phi2 ((p.1 + t • dir) 0)]; exact hasDerivAt_const _ _
    refine (hD.neg.div (((hc2.const_mul 2).fun_mul hexp).fun_mul hW)
      (by simpa using hden_ne)).congr_deriv ?_
    simp only [Pi.neg_apply, zero_smul, add_zero]; ring
  have hmu2_eq : (⇑mu2_airy : U_solv → ℝ) = fun y ↦ mu2_fn y.1 := rfl
  rw [hmu2_eq, airy_mvfderiv_opens_apply_of_hasDerivAt U_solv hmu2_diff (u 0) _ (hmu2_deriv (u 0)),
    airy_mvfderiv_opens_apply_of_hasDerivAt U_solv hmu2_diff (u 1) _ (hmu2_deriv (u 1))]
  dsimp only [mu2_airy, mu2_fn, a2]; simp only [opensScalar_apply]
  generalize hD_eq : airyDenom p.1 = D at hD_ne ⊢
  generalize deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0) = W at hW_ne ⊢
  generalize Real.exp (-p.1 0 / 2) = E at hexp_ne ⊢
  generalize hx2_eq : p.1 2 = x2 at hp2_ne ⊢
  have h_om3 (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
      ((p.1 3 + p.1 0) ^ 2 / x2 + p.1 3 + p.1 0 + 1 - p.1 0 * x2) * v 0 -
        (p.1 3 + p.1 0) / x2 * v 2 + v 3 =
      (((p.1 3 + p.1 0) ^ 2 + (p.1 3 + p.1 0 + 1 - p.1 0 * x2) * x2) * v 0 -
        (p.1 3 + p.1 0) * v 2 + v 3 * x2) / x2 := by
    field_simp [hp2_ne]; ring
  rw [h_om3 (u 0), h_om3 (u 1), smul_eq_mul, smul_eq_mul]
  field_simp [hp2_ne, hD_ne, hexp_ne, hW_ne]
  rw [← hD_eq, ← hx2_eq, airyDenom_apply]; ring

/-- Via Theorem 4.1, `f3_airy` is a symmetrizing factor of `X3_solv` w.r.t.
$\mathcal{S}(\{A, X_1, X_2\})$. -/
theorem isSymmetrizingFactor_f3_airy :
    IsSymmetrizingFactor
      (partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] (2 : Fin 3).castSucc)
      X3_solv f3_airy := by
  change IsSymmetrizingFactor
    (partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] (2 : Fin 3).castSucc)
    (![X1_solv, X2_solv, X3_solv] 2) f3_airy
  rw [isSymmetrizingFactor_iff_isRelativeIntegratingFactor areZRelated_solv 2 f3_airy_ne_zero]
  have hdiag : ∀ p : U_solv, contractOneForm X3_solv omega3_solv p = 1 := fun p ↦ by
    rw [contractOneForm_apply, omega3_solv_apply]
    change ((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * 0 -
      ((p.1 3 + p.1 0) / p.1 2) * 0 + 1 = 1; ring
  have hmu_eq : (⟨fun p : U_solv ↦ (f3_airy p * contractOneForm X3_solv omega3_solv p)⁻¹,
      (f3_airy.contMDiff.mul (contractOneForm X3_solv omega3_solv).contMDiff).inv₀ fun p ↦
        mul_ne_zero (f3_airy_ne_zero p) (by rw [hdiag]; exact one_ne_zero)⟩ :
      C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯) = mu3_airy := by
    ext p; change (f3_airy p * contractOneForm X3_solv omega3_solv p)⁻¹ = mu3_airy p
    rw [hdiag, mul_one]; exact inv_inv (mu3_airy p)
  have hidx : (![X1_solv, X2_solv, X3_solv] : Fin 3 → SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv) 2 =
      X3_solv := rfl
  have hoidx : (![omega1_solv, omega2_solv, omega3_solv] : Fin 3 →
      SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_solv ℝ 1) 2 = omega3_solv := rfl
  simp only [hidx, hoidx]; rw [hmu_eq]; exact isRelativeIntegratingFactor_mu3_airy

/-- Via Theorem 4.1, `f2_airy` is a symmetrizing factor of `X2_solv` w.r.t.
$\mathcal{S}(\{A, X_1\})$. -/
theorem isSymmetrizingFactor_f2_airy :
    IsSymmetrizingFactor
      (partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] (1 : Fin 3).castSucc)
      X2_solv f2_airy := by
  change IsSymmetrizingFactor
    (partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] (1 : Fin 3).castSucc)
    (![X1_solv, X2_solv, X3_solv] 1) f2_airy
  rw [isSymmetrizingFactor_iff_isRelativeIntegratingFactor areZRelated_solv 1 f2_airy_ne_zero]
  have hdiag : ∀ p : U_solv, contractOneForm X2_solv omega2_solv p = -1 := fun p ↦ by
    rw [contractOneForm_apply, omega2_solv_apply]
    change p.1 3 * 0 - 1 = -1; ring
  have hmu_eq : (⟨fun p : U_solv ↦ (f2_airy p * contractOneForm X2_solv omega2_solv p)⁻¹,
      (f2_airy.contMDiff.mul (contractOneForm X2_solv omega2_solv).contMDiff).inv₀ fun p ↦
        mul_ne_zero (f2_airy_ne_zero p) (by rw [hdiag]; norm_num)⟩ :
      C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯) = mu2_airy := by
    ext p; change (f2_airy p * contractOneForm X2_solv omega2_solv p)⁻¹ = mu2_airy p
    rw [hdiag]; change (-(mu2_airy p)⁻¹ * -1)⁻¹ = mu2_airy p; rw [neg_mul_neg, mul_one, inv_inv]
  have hidx : (![X1_solv, X2_solv, X3_solv] : Fin 3 → SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv) 1 =
      X2_solv := rfl
  have hoidx : (![omega1_solv, omega2_solv, omega3_solv] : Fin 3 →
      SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_solv ℝ 1) 1 = omega2_solv := rfl
  simp only [hidx, hoidx]; rw [hmu_eq]; exact isRelativeIntegratingFactor_mu2_airy

/-- `f1_airy = 1` is a symmetrizing factor of `X1_solv` w.r.t. $\mathcal{S}(\{A\})$ (line 1540). -/
theorem isSymmetrizingFactor_f1_airy :
    IsSymmetrizingFactor
      (partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] (0 : Fin 3).castSucc)
      X1_solv f1_airy := by
  refine ⟨f1_airy_ne_zero, fun i p ↦ ?_⟩; fin_cases i; dsimp only
  change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (f1_airy • X1_solv)
      (partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv] (0 : Fin 3).castSucc 0)
      p ∈ _
  rw [show partialFrame (fun _ : Fin 1 ↦ A_solv) ![X1_solv, X2_solv, X3_solv]
      (0 : Fin 3).castSucc 0 = A_solv from rfl,
    show f1_airy • X1_solv = X1_solv from one_smul _ _, mlieBracket_X1_A_solv]
  exact Submodule.zero_mem _

private theorem mlieBracket_X3_A_solv_apply (p₀ : U_solv) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X3_solv A_solv p₀ =
      ![0, 0, 1, -(p₀.1 2 + p₀.1 0) / p₀.1 2] := by
  have h : mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
      (opensVF U_solv X3_airy_raw (contDiffOn_X3_airy_raw.mono U_solv_le_U_airy))
      (opensVF U_solv A_airy_raw (contDiffOn_A_airy_raw.mono U_solv_le_U_airy)) p₀ =
      ![0, 0, 1, -(p₀.1 2 + p₀.1 0) / p₀.1 2] := by
    rw [mlieBracket_opensVF_apply]
    change fderiv ℝ A_airy_raw p₀.1 (X3_airy_raw p₀.1) -
      fderiv ℝ X3_airy_raw p₀.1 (A_airy_raw p₀.1) = _
    have hfX3 : fderiv ℝ X3_airy_raw p₀.1 (A_airy_raw p₀.1) = 0 := by
      change fderiv ℝ (fun _ : Fin 4 → ℝ ↦ ![0, 0, 0, 1]) _ _ = 0
      rw [fderiv_const_apply]; rfl
    rw [fderiv_A_airy_raw_apply p₀.2.1, hfX3, sub_zero]
    have hp2 : p₀.1 2 ≠ 0 := p₀.2.1
    have hx0 : X3_airy_raw p₀.1 0 = 0 := rfl
    have hx2 : X3_airy_raw p₀.1 2 = 0 := rfl
    have hx3 : X3_airy_raw p₀.1 3 = 1 := rfl
    rw [hx0, hx2, hx3]
    funext i; fin_cases i
    · simp
    · simp
    · simp
    · change (((0 * (p₀.1 0 * p₀.1 2 - p₀.1 0 - 1) +
          p₀.1 2 * ((0 * p₀.1 2 + p₀.1 0 * 0) - 0)) -
          (1 * (p₀.1 2 + p₀.1 0) + p₀.1 3 * (0 + 0)) - 2 * p₀.1 0 * 0) * p₀.1 2 -
          (p₀.1 2 * (p₀.1 0 * p₀.1 2 - p₀.1 0 - 1) -
            p₀.1 3 * (p₀.1 2 + p₀.1 0) - (p₀.1 0) ^ 2) * 0) / (p₀.1 2) ^ 2 =
        -(p₀.1 2 + p₀.1 0) / p₀.1 2
      field_simp [hp2]; ring
  exact h

/-- $Y_3$ is **not** a symmetry of $\mathcal{X}_1 = \mathcal{S}(\{A, X_1\})$ (line 1533). -/
theorem not_isDistributionSymmetry_Y3_X1_airy :
    ¬ IsDistributionSymmetry ![A_solv, X1_solv] Y3_airy := by
  intro hsym; let p₀ : U_solv := ⟨![-1 / 4, 0, 1, 0], mem_U_solv_example⟩
  obtain ⟨c, hc⟩ := (mem_spanDistribution_iff _ _ _).mp (hsym 0 p₀)
  have hc2 := congrFun hc.symm 2; dsimp only [Y3_airy] at hc2
  change (mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (f3_airy • X3_solv) A_solv p₀ : Fin 4 → ℝ) 2 = _ at hc2
  rw [mlieBracket_smul_left_apply, mlieBracket_X3_A_solv_apply, Fin.sum_univ_two] at hc2
  change -(vfDeriv A_solv f3_airy p₀) * (X3_solv p₀ : Fin 4 → ℝ) 2 + f3_airy p₀ * 1 =
    c 0 * (A_solv p₀ : Fin 4 → ℝ) 2 + c 1 * (X1_solv p₀ : Fin 4 → ℝ) 2 at hc2
  have ha2 : (A_solv p₀ : Fin 4 → ℝ) 2 = 0 := rfl
  have hx12 : (X1_solv p₀ : Fin 4 → ℝ) 2 = 0 := rfl
  have hx32 : (X3_solv p₀ : Fin 4 → ℝ) 2 = 0 := rfl
  rw [ha2, hx12, hx32] at hc2
  exact f3_airy_ne_zero p₀ (by linarith)

/-- $Y_3$ is **not** a symmetry of $\mathcal{Z} = \mathcal{S}(\{A\})$ (line 1533). -/
theorem not_isDistributionSymmetry_Y3_A_airy :
    ¬ IsDistributionSymmetry (fun _ : Fin 1 ↦ A_solv) Y3_airy := by
  intro hsym; let p₀ : U_solv := ⟨![-1 / 4, 0, 1, 0], mem_U_solv_example⟩
  obtain ⟨c, hc⟩ := (mem_spanDistribution_iff _ _ _).mp (hsym 0 p₀)
  have hc2 := congrFun hc.symm 2; dsimp only [Y3_airy] at hc2
  change (mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (f3_airy • X3_solv) A_solv p₀ : Fin 4 → ℝ) 2 = _ at hc2
  rw [mlieBracket_smul_left_apply, mlieBracket_X3_A_solv_apply, Fin.sum_univ_one] at hc2
  change -(vfDeriv A_solv f3_airy p₀) * (X3_solv p₀ : Fin 4 → ℝ) 2 + f3_airy p₀ * 1 =
    c 0 * (A_solv p₀ : Fin 4 → ℝ) 2 at hc2
  have ha2 : (A_solv p₀ : Fin 4 → ℝ) 2 = 0 := rfl
  have hx32 : (X3_solv p₀ : Fin 4 → ℝ) 2 = 0 := rfl
  rw [ha2, hx32] at hc2
  exact f3_airy_ne_zero p₀ (by linarith)

/-- $Y_2$ is **not** a symmetry of $\mathcal{Z} = \mathcal{S}(\{A\})$ (line 1539). -/
theorem not_isDistributionSymmetry_Y2_A_airy :
    ¬ IsDistributionSymmetry (fun _ : Fin 1 ↦ A_solv) Y2_airy := by
  intro hsym; let p₀ : U_solv := ⟨![-1 / 4, 0, 1, 0], mem_U_solv_example⟩
  obtain ⟨c, hc⟩ := (mem_spanDistribution_iff _ _ _).mp (hsym 0 p₀)
  have hc0 := congrFun hc.symm 0; have hc1 := congrFun hc.symm 1; dsimp only [Y2_airy] at hc0 hc1
  change (mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (f2_airy • X2_solv) A_solv p₀ : Fin 4 → ℝ) 0 = _ at hc0
  change (mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (f2_airy • X2_solv) A_solv p₀ : Fin 4 → ℝ) 1 = _ at hc1
  rw [mlieBracket_smul_left_apply, mlieBracket_X2_A_solv, Fin.sum_univ_one] at hc0 hc1
  change -(vfDeriv A_solv f2_airy p₀) * (X2_solv p₀ : Fin 4 → ℝ) 0 +
      f2_airy p₀ * ((X1_solv p₀ : Fin 4 → ℝ) 0 +
        ((p₀.1 3 + p₀.1 0) / p₀.1 2) * (X2_solv p₀ : Fin 4 → ℝ) 0) =
    c 0 * (A_solv p₀ : Fin 4 → ℝ) 0 at hc0
  change -(vfDeriv A_solv f2_airy p₀) * (X2_solv p₀ : Fin 4 → ℝ) 1 +
      f2_airy p₀ * ((X1_solv p₀ : Fin 4 → ℝ) 1 +
        ((p₀.1 3 + p₀.1 0) / p₀.1 2) * (X2_solv p₀ : Fin 4 → ℝ) 1) =
    c 0 * (A_solv p₀ : Fin 4 → ℝ) 1 at hc1
  have ha0 : (A_solv p₀ : Fin 4 → ℝ) 0 = 1 := rfl
  have ha1 : (A_solv p₀ : Fin 4 → ℝ) 1 = 1 := rfl
  have hx10 : (X1_solv p₀ : Fin 4 → ℝ) 0 = 0 := rfl
  have hx11 : (X1_solv p₀ : Fin 4 → ℝ) 1 = 1 := rfl
  have hx20 : (X2_solv p₀ : Fin 4 → ℝ) 0 = 0 := rfl
  have hx21 : (X2_solv p₀ : Fin 4 → ℝ) 1 = 0 := rfl
  rw [ha0, hx10, hx20] at hc0; rw [ha1, hx11, hx21] at hc1
  exact f2_airy_ne_zero p₀ (by linarith)

/-- **Main solvable-structure theorem**: $\langle Y_1, Y_2, Y_3 \rangle =
\langle f_1 X_1, f_2 X_2, f_3 X_3 \rangle$ is a solvable structure for
$\mathcal{Z} = \mathcal{S}(\{A\})$ on $U_{\mathrm{solv}}$. -/
theorem isSolvableStructure_Y_airy :
    IsSolvableStructure (fun _ : Fin 1 ↦ A_solv) ![Y1_airy, Y2_airy, Y3_airy] := by
  have heq : (![Y1_airy, Y2_airy, Y3_airy] : Fin 3 → SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv) =
      fun k : Fin 3 ↦ ![f1_airy, f2_airy, f3_airy] k • ![X1_solv, X2_solv, X3_solv] k := by
    ext k; fin_cases k <;> rfl
  rw [heq]; refine isSolvableStructure_of_symmetrizingFactors areZRelated_solv.1 fun k ↦ ?_
  fin_cases k
  · exact isSymmetrizingFactor_f1_airy
  · exact isSymmetrizingFactor_f2_airy
  · exact isSymmetrizingFactor_f3_airy

end Papers.arxiv_2305_07509
