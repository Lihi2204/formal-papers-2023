module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Niklas Kolbe, Siegfried
   Müller, "A central scheme for coupled hyperbolic systems", arXiv:2304.13946,
   https://arxiv.org/abs/2304.13946v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13946.LinearCoupling

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Asymptotic-Preserving Relaxation Scheme and Relaxed Central Scheme

Formalizes Section 4 of Herty, Kolbe, and Müller (`arXiv:2304.13946v1`):

- **Relaxation scheme (`\eqref{eq:relscheme11}`–`\eqref{eq:vflux}`)**: first-order upwind + IMEX
  discretization, equivalence between unsplit (`\eqref{eq:relscheme11}`) and flux-form
  (`\eqref{eq:relaxationschemeu}`–`\eqref{eq:vflux}`) updates
  (`relaxationSchemeUpdateU_eq_unsplit`, `isImplicitRelaxationStepV_iff_unsplit`), and explicit
  IMEX $V$-update `relaxationSchemeUpdateV` (`isImplicitRelaxationStepV_iff_eq_updateV`).
- **Zero-relaxation expansion (`\label{sec:relaxedscheme}`,
  `\eqref{eq:expansion}`–`\eqref{eq:vlimitpre}`)**: Taylor expansion
  (`implicitRelaxationStepV_expansion_isBigO`, using future $V_j^{n+1,1}$ where
  `\eqref{eq:vexpansion}` prints $V_j^{n,1}$; see `Papers/arxiv_2304_13946/README.md`), weight
  expansion (`inv_one_add_div_isBigO`), and equilibrium limit `\eqref{eq:vlimitpre}`
  (`implicitRelaxationStepV_sub_flux_isBigO`).
- **Central scheme limit (`\eqref{eq:asymptoticlimitscheme}`–`\eqref{eq:RSlimit}`)**:
  $\mathcal{O}(\varepsilon)$ flux
  and $U$-update convergence (`relaxationFluxUMinus_sub_centralSchemeFluxMinus_isBigO`,
  `relaxationFluxUPlus_sub_centralSchemeFluxPlus_isBigO`,
  `relaxationSchemeUpdateU_sub_centralSchemeUpdate_isBigO`,
  `tendsto_relaxationSchemeUpdateU_centralSchemeUpdate`), unsplit central form
  (`centralSchemeUpdate_eq_unsplit`), and `\label{rmk:limitrs}` limit Riemann solvers
  (`limitRS_of_local_implicit`, `limitRS_of_global_implicit`).
- **Kirchhoff conservation**: unified flux `kirchhoffCentralFlux`
  (`kirchhoffCentralScheme_flux_eq`), discrete conservation (`kirchhoffCentralScheme_conservative`),
  and non-vacuity witness `centralScheme_nonvacuity_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2304_13946

open Filter Topology

/-! ### 1. Relaxation Scheme Fluxes and Upwind-to-Flux Equivalence (Section 4.1) -/

section RelaxationScheme

variable {n : ℕ}

/-- Auxiliary half-axis selector: $a_1$ for $j < 0$ and $a_2$ for $j \ge 0$. -/
def halfAxisSpeed (a₁ a₂ : Fin n → ℝ) (j : ℤ) : Fin n → ℝ :=
  if j < 0 then a₁ else a₂

@[simp]
theorem halfAxisSpeed_of_neg (a₁ a₂ : Fin n → ℝ) {j : ℤ} (hj : j < 0) :
    halfAxisSpeed a₁ a₂ j = a₁ := ite_eq_left_iff.mpr fun h ↦ (h hj).elim

@[simp]
theorem halfAxisSpeed_of_nonneg (a₁ a₂ : Fin n → ℝ) {j : ℤ} (hj : 0 ≤ j) :
    halfAxisSpeed a₁ a₂ j = a₂ := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hj h).elim

/-- Auxiliary half-axis flux selector: $F_1$ for $j < 0$ and $F_2$ for $j \ge 0$. -/
def halfAxisFlux (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : ℤ) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  if j < 0 then F₁ else F₂

@[simp]
theorem halfAxisFlux_of_neg (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {j : ℤ} (hj : j < 0) : halfAxisFlux F₁ F₂ j = F₁ :=
  ite_eq_left_iff.mpr fun h ↦ (h hj).elim

@[simp]
theorem halfAxisFlux_of_nonneg (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {j : ℤ} (hj : 0 ≤ j) : halfAxisFlux F₁ F₂ j = F₂ :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hj h).elim

/-- Outgoing numerical flux $F_{j-1/2}^{n,-}$ for the $U$-equation (`\eqref{eq:vflux}`). -/
noncomputable def relaxationFluxUMinus (a₁ a₂ : Fin n → ℝ)
    (U V : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  if j = 0 then
    (1 / 2 : ℝ) • (V (-1) + VR) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a₁ k)) (UR - U (-1))
  else
    (1 / 2 : ℝ) • (V (j - 1) + V j) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)) (U j - U (j - 1))

/-- Incoming numerical flux $F_{j-1/2}^{n,+}$ for the $U$-equation (`\eqref{eq:vflux}`). -/
noncomputable def relaxationFluxUPlus (a₁ a₂ : Fin n → ℝ)
    (U V : ℤ → EuclideanSpace ℝ (Fin n))
    (UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  if j = 0 then
    (1 / 2 : ℝ) • (VL + V 0) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a₂ k)) (U 0 - UL)
  else
    (1 / 2 : ℝ) • (V (j - 1) + V j) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)) (U j - U (j - 1))

/-- Outgoing numerical flux $G_{j-1/2}^{n,-}$ for the $V$-equation (`\eqref{eq:vflux}`). -/
noncomputable def relaxationFluxVMinus (a₁ a₂ : Fin n → ℝ)
    (U V : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  if j = 0 then
    (1 / 2 : ℝ) • mulDiagVec a₁ (U (-1) + UR) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a₁ k)) (VR - V (-1))
  else
    (1 / 2 : ℝ) • mulDiagVec (halfAxisSpeed a₁ a₂ j) (U (j - 1) + U j) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)) (V j - V (j - 1))

/-- Incoming numerical flux $G_{j-1/2}^{n,+}$ for the $V$-equation (`\eqref{eq:vflux}`). -/
noncomputable def relaxationFluxVPlus (a₁ a₂ : Fin n → ℝ)
    (U V : ℤ → EuclideanSpace ℝ (Fin n))
    (UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  if j = 0 then
    (1 / 2 : ℝ) • mulDiagVec a₂ (UL + U 0) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a₂ k)) (V 0 - VL)
  else
    (1 / 2 : ℝ) • mulDiagVec (halfAxisSpeed a₁ a₂ j) (U (j - 1) + U j) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)) (V j - V (j - 1))

/-- Conservative/flux-form explicit update $U_j^{n+1}$ (`\eqref{eq:relaxationschemeu}`). -/
noncomputable def relaxationSchemeUpdateU (a₁ a₂ : Fin n → ℝ) (dt dx : ℝ)
    (U V : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  U j - (dt / dx) •
    (relaxationFluxUMinus a₁ a₂ U V UR VR (j + 1) - relaxationFluxUPlus a₁ a₂ U V UL VL j)

/-- Unsplit upwind update $U_j^{n+1}$ (`\eqref{eq:relscheme11}`). -/
noncomputable def unsplitRelaxationUpdateU (a₁ a₂ : Fin n → ℝ) (dt dx : ℝ)
    (U V : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  if j = -1 then
    U (-1) - (dt / (2 * dx)) • (VR - V (-2)) +
      (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₁ k)) (UR - (2 : ℝ) • U (-1) + U (-2))
  else if j = 0 then
    U 0 - (dt / (2 * dx)) • (V 1 - VL) +
      (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₂ k)) (U 1 - (2 : ℝ) • U 0 + UL)
  else
    U j - (dt / (2 * dx)) • (V (j + 1) - V (j - 1)) +
      (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k))
        (U (j + 1) - (2 : ℝ) • U j + U (j - 1))

/-- **Algebraic equivalence of flux-form and unsplit $U$-updates**
(`\eqref{eq:relaxationschemeu}` and `\eqref{eq:relscheme11}`) for all cells $j \in \mathbb{Z}$. -/
theorem relaxationSchemeUpdateU_eq_unsplit (a₁ a₂ : Fin n → ℝ) (dt dx : ℝ)
    (U V : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    relaxationSchemeUpdateU a₁ a₂ dt dx U V UR VR UL VL j =
      unsplitRelaxationUpdateU a₁ a₂ dt dx U V UR VR UL VL j := by
  by_cases hj1 : j = -1
  · subst hj1; ext k; simp [relaxationSchemeUpdateU, unsplitRelaxationUpdateU,
      relaxationFluxUMinus, relaxationFluxUPlus, halfAxisSpeed, mulDiagVec_apply]; ring
  · by_cases hj0 : j = 0
    · subst hj0; ext k; simp [relaxationSchemeUpdateU, unsplitRelaxationUpdateU,
        relaxationFluxUMinus, relaxationFluxUPlus, halfAxisSpeed, mulDiagVec_apply]; ring
    · have hj_plus : j + 1 ≠ 0 := by omega
      have hsign : halfAxisSpeed a₁ a₂ (j + 1) = halfAxisSpeed a₁ a₂ j := by
        unfold halfAxisSpeed; split_ifs <;> first | rfl | omega
      ext k; simp [relaxationSchemeUpdateU, unsplitRelaxationUpdateU, relaxationFluxUMinus,
        relaxationFluxUPlus, hj0, hj1, hj_plus, hsign, mulDiagVec_apply]; ring

/-- Flux-form implicit-explicit $V$-update relation (`\eqref{eq:relaxationschemev}`). -/
def IsImplicitRelaxationStepV (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dt dx eps : ℝ) (U V UNext VNext : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) : Prop :=
  VNext j = V j - (dt / dx) •
    (relaxationFluxVMinus a₁ a₂ U V UR VR (j + 1) - relaxationFluxVPlus a₁ a₂ U V UL VL j) +
    (dt / eps) • (halfAxisFlux F₁ F₂ j (UNext j) - VNext j)

/-- Unsplit implicit-explicit $V$-update relation
(`\eqref{eq:unsplitv0}`–`\eqref{eq:unsplitv2}`). -/
def IsUnsplitImplicitStepV (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dt dx eps : ℝ) (U V UNext VNext : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) : Prop :=
  VNext j =
    if j = -1 then
      V (-1) - (dt / (2 * dx)) • mulDiagVec a₁ (UR - U (-2)) +
        (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₁ k))
          (VR - (2 : ℝ) • V (-1) + V (-2)) +
        (dt / eps) • (F₁ (UNext (-1)) - VNext (-1))
    else if j = 0 then
      V 0 - (dt / (2 * dx)) • mulDiagVec a₂ (U 1 - UL) +
        (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₂ k)) (V 1 - (2 : ℝ) • V 0 + VL) +
        (dt / eps) • (F₂ (UNext 0) - VNext 0)
    else
      V j - (dt / (2 * dx)) • mulDiagVec (halfAxisSpeed a₁ a₂ j) (U (j + 1) - U (j - 1)) +
        (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k))
          (V (j + 1) - (2 : ℝ) • V j + V (j - 1)) +
        (dt / eps) • (halfAxisFlux F₁ F₂ j (UNext j) - VNext j)

/-- **Algebraic equivalence of flux-form and unsplit implicit $V$-steps**
(`\eqref{eq:relaxationschemev}` and `\eqref{eq:unsplitv0}`–`\eqref{eq:unsplitv2}`) for all cells
$j \in \mathbb{Z}$. -/
theorem isImplicitRelaxationStepV_iff_unsplit (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dt dx eps : ℝ) (U V UNext VNext : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    IsImplicitRelaxationStepV a₁ a₂ F₁ F₂ dt dx eps U V UNext VNext UR VR UL VL j ↔
      IsUnsplitImplicitStepV a₁ a₂ F₁ F₂ dt dx eps U V UNext VNext UR VR UL VL j := by
  simp only [IsImplicitRelaxationStepV, IsUnsplitImplicitStepV]
  by_cases hj1 : j = -1
  · subst hj1
    have h1 : V (-1) - (dt / dx) • (relaxationFluxVMinus a₁ a₂ U V UR VR (-1 + 1) -
          relaxationFluxVPlus a₁ a₂ U V UL VL (-1)) =
        V (-1) - (dt / (2 * dx)) • mulDiagVec a₁ (UR - U (-2)) +
          (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₁ k))
            (VR - (2 : ℝ) • V (-1) + V (-2)) := by
      ext k; simp [relaxationFluxVMinus, relaxationFluxVPlus, halfAxisSpeed, mulDiagVec_apply]; ring
    rw [h1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    simp only [halfAxisFlux, Int.reduceNeg, Left.neg_neg_iff, zero_lt_one, ↓reduceIte]
  · by_cases hj0 : j = 0
    · subst hj0
      have h1 : V 0 - (dt / dx) • (relaxationFluxVMinus a₁ a₂ U V UR VR (0 + 1) -
            relaxationFluxVPlus a₁ a₂ U V UL VL 0) =
          V 0 - (dt / (2 * dx)) • mulDiagVec a₂ (U 1 - UL) +
            (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₂ k))
              (V 1 - (2 : ℝ) • V 0 + VL) := by
        ext k; simp [relaxationFluxVMinus, relaxationFluxVPlus, halfAxisSpeed, mulDiagVec_apply]
        ring
      rw [h1, ite_eq_right_iff.mpr fun h ↦ (hj1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      simp only [halfAxisFlux, lt_self_iff_false, ↓reduceIte]
    · have hj_plus : j + 1 ≠ 0 := by omega
      have hsign : halfAxisSpeed a₁ a₂ (j + 1) = halfAxisSpeed a₁ a₂ j := by
        unfold halfAxisSpeed; split_ifs <;> first | rfl | omega
      have h1 : V j - (dt / dx) • (relaxationFluxVMinus a₁ a₂ U V UR VR (j + 1) -
            relaxationFluxVPlus a₁ a₂ U V UL VL j) =
          V j - (dt / (2 * dx)) • mulDiagVec (halfAxisSpeed a₁ a₂ j) (U (j + 1) - U (j - 1)) +
            (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k))
              (V (j + 1) - (2 : ℝ) • V j + V (j - 1)) := by
        ext k
        simp [relaxationFluxVMinus, relaxationFluxVPlus, hj0, hj_plus, hsign, mulDiagVec_apply]
        ring
      rw [h1, ite_eq_right_iff.mpr fun h ↦ (hj1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim]

/-- Closed-form explicit solution of the IMEX $V$-update (`\eqref{eq:relaxationschemev}`). -/
noncomputable def relaxationSchemeUpdateV (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dt dx eps : ℝ) (U V UNext : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  (eps / (eps + dt)) • (V j - (dt / dx) •
    (relaxationFluxVMinus a₁ a₂ U V UR VR (j + 1) -
      relaxationFluxVPlus a₁ a₂ U V UL VL j)) +
    (dt / (eps + dt)) • halfAxisFlux F₁ F₂ j (UNext j)

/-- For $\varepsilon > 0$ and $\Delta t > 0$, `IsImplicitRelaxationStepV` holds iff $V_j^{n+1}$
equals `relaxationSchemeUpdateV`. -/
theorem isImplicitRelaxationStepV_iff_eq_updateV (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps) (dx : ℝ)
    (U V UNext VNext : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    IsImplicitRelaxationStepV a₁ a₂ F₁ F₂ dt dx eps U V UNext VNext UR VR UL VL j ↔
      VNext j = relaxationSchemeUpdateV a₁ a₂ F₁ F₂ dt dx eps U V UNext UR VR UL VL j := by
  set R := V j - (dt / dx) •
    (relaxationFluxVMinus a₁ a₂ U V UR VR (j + 1) - relaxationFluxVPlus a₁ a₂ U V UL VL j)
  set Fval := halfAxisFlux F₁ F₂ j (UNext j)
  have hden : eps + dt ≠ 0 := (add_pos heps hdt).ne'
  change VNext j = R + (dt / eps) • (Fval - VNext j) ↔
    VNext j = (eps / (eps + dt)) • R + (dt / (eps + dt)) • Fval
  constructor
  · intro heq
    have h1 : (1 + dt / eps) • VNext j = R + (dt / eps) • Fval := by
      rw [add_smul, one_smul]; nth_rw 1 [heq]; rw [smul_sub, ← add_sub_assoc, sub_add_cancel]
    calc
      VNext j = (eps / (eps + dt)) • ((1 + dt / eps) • VNext j) := by
        rw [smul_smul, show (eps / (eps + dt)) * (1 + dt / eps) = 1 from by
          field_simp [heps.ne', hden], one_smul]
      _ = (eps / (eps + dt)) • R + (dt / (eps + dt)) • Fval := by
        rw [h1, smul_add, smul_smul,
          show (eps / (eps + dt)) * (dt / eps) =
            dt / (eps + dt) from by field_simp [heps.ne', hden]]
  · intro heq
    have h1 : VNext j + (dt / eps) • VNext j = R + (dt / eps) • Fval := by
      calc
        VNext j + (dt / eps) • VNext j = (1 + dt / eps) • VNext j := by rw [add_smul, one_smul]
        _ = R + (dt / eps) • Fval := by
          rw [heq, smul_add, smul_smul, smul_smul,
            show (1 + dt / eps) * (eps / (eps + dt)) = 1 from by field_simp [heps.ne', hden],
            show (1 + dt / eps) * (dt / (eps + dt)) = dt / eps from by field_simp [heps.ne', hden],
            one_smul]
    simpa only [add_sub_cancel_right, smul_sub, add_sub_assoc] using
      congrArg (fun x ↦ x - (dt / eps) • VNext j) h1

end RelaxationScheme

/-! ### 2. Asymptotic Expansion and Zero-Relaxation Equilibrium Limit (Section 4.2) -/

section AsymptoticHelpers

variable {n : ℕ}

private noncomputable def mulDiagVecCLM (d : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := mulDiagVec d
  map_add' := mulDiagVec_add d
  map_smul' := mulDiagVec_smul d
  cont := by rw [funext (mulDiagVec_def d)]; fun_prop

private theorem tendsto_of_sub_isBigO_id {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {x₀ : E} (hf : (fun eps ↦ f eps - x₀) =O[𝓝[>] (0 : ℝ)] id) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
  have h1 := (hf.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add
    (tendsto_const_nhds (x := x₀))
  simpa only [sub_add_cancel, zero_add] using h1

private theorem isBigO_one_of_sub_isBigO_id {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {x₀ : E} (hf : (fun eps ↦ f eps - x₀) =O[𝓝[>] (0 : ℝ)] id) :
    f =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hid1 : (id : ℝ → ℝ) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps heps
    simp only [id_eq, Real.norm_eq_abs, abs_one, mul_one, abs_of_pos heps.1, heps.2.le]
  have hconst : (fun _ : ℝ ↦ x₀) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    Asymptotics.IsBigO.of_bound ‖x₀‖ <| Eventually.of_forall fun _ ↦ by simp
  simpa only [sub_add_cancel] using (hf.trans hid1).add hconst

private theorem smul_vec_isBigO_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    (fun eps : ℝ ↦ eps • v) =O[𝓝[>] (0 : ℝ)] id :=
  Asymptotics.IsBigO.of_bound ‖v‖ <| Eventually.of_forall fun eps ↦ by
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, id_eq, mul_comm]

private theorem div_add_self_isBigO_id {dt : ℝ} (hdt : 0 < dt) :
    (fun eps : ℝ ↦ eps / (eps + dt)) =O[𝓝[>] (0 : ℝ)] id := by
  rw [Asymptotics.isBigO_iff]; refine ⟨dt⁻¹, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hdt] with eps heps
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq,
    abs_of_pos (div_pos heps.1 (add_pos heps.1 hdt)), abs_of_pos heps.1]
  exact (div_le_div_of_nonneg_left heps.1.le hdt (by linarith [heps.1])).trans_eq (by ring)

private theorem clm_sub_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {f : ℝ → E} {x₀ : E} (hf : (fun eps ↦ f eps - x₀) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦ L (f eps) - L x₀) =O[𝓝[>] (0 : ℝ)] id :=
  ((L.isBigO_comp (fun eps ↦ f eps - x₀) (𝓝[>] (0 : ℝ))).trans hf).congr'
    (Eventually.of_forall fun eps ↦ map_sub L (f eps) x₀) (Eventually.of_forall fun _ ↦ rfl)

private theorem centralLaxFlux_sub_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {A₁ A₂ B₁ B₂ : ℝ → E} {A₁₀ A₂₀ B₁₀ B₂₀ : E}
    (hA₁ : (fun eps ↦ A₁ eps - A₁₀) =O[𝓝[>] (0 : ℝ)] id)
    (hA₂ : (fun eps ↦ A₂ eps - A₂₀) =O[𝓝[>] (0 : ℝ)] id)
    (hB₁ : (fun eps ↦ B₁ eps - B₁₀) =O[𝓝[>] (0 : ℝ)] id)
    (hB₂ : (fun eps ↦ B₂ eps - B₂₀) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦
      ((1 / 2 : ℝ) • (A₁ eps + A₂ eps) - (1 / 2 : ℝ) • L (B₂ eps - B₁ eps)) -
      ((1 / 2 : ℝ) • (A₁₀ + A₂₀) - (1 / 2 : ℝ) • L (B₂₀ - B₁₀))) =O[𝓝[>] (0 : ℝ)] id := by
  have hA : (fun eps ↦ (A₁ eps + A₂ eps) - (A₁₀ + A₂₀)) =O[𝓝[>] (0 : ℝ)] id :=
    (hA₁.add hA₂).congr' (Eventually.of_forall fun _ ↦ by abel) (Eventually.of_forall fun _ ↦ rfl)
  have hB : (fun eps ↦ (B₂ eps - B₁ eps) - (B₂₀ - B₁₀)) =O[𝓝[>] (0 : ℝ)] id :=
    (hB₂.sub hB₁).congr' (Eventually.of_forall fun _ ↦ by abel) (Eventually.of_forall fun _ ↦ rfl)
  exact ((hA.const_smul_left (1 / 2 : ℝ)).sub
    ((clm_sub_isBigO L hB).const_smul_left (1 / 2 : ℝ))).congr'
    (Eventually.of_forall fun _ ↦ by simp only [Pi.smul_apply, smul_sub]; abel)
    (Eventually.of_forall fun _ ↦ rfl)

private theorem relaxationFluxVMinus_sub_isBigO (a₁ a₂ : Fin n → ℝ)
    {U V : ℝ → ℤ → EuclideanSpace ℝ (Fin n)} {U₀ V₀ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UR VR : ℝ → EuclideanSpace ℝ (Fin n)} {UR₀ VR₀ : EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU_prev : (fun eps ↦ U eps (j - 1) - U₀ (j - 1)) =O[𝓝[>] (0 : ℝ)] id)
    (hU_curr : (fun eps ↦ U eps j - U₀ j) =O[𝓝[>] (0 : ℝ)] id)
    (hV_prev : (fun eps ↦ V eps (j - 1) - V₀ (j - 1)) =O[𝓝[>] (0 : ℝ)] id)
    (hV_curr : (fun eps ↦ V eps j - V₀ j) =O[𝓝[>] (0 : ℝ)] id)
    (hUR : j = 0 → (fun eps ↦ UR eps - UR₀) =O[𝓝[>] (0 : ℝ)] id)
    (hVR : j = 0 → (fun eps ↦ VR eps - VR₀) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦ relaxationFluxVMinus a₁ a₂ (U eps) (V eps) (UR eps) (VR eps) j -
      relaxationFluxVMinus a₁ a₂ U₀ V₀ UR₀ VR₀ j) =O[𝓝[>] (0 : ℝ)] id := by
  by_cases hj : j = 0
  · subst hj; simp only [relaxationFluxVMinus, ↓reduceIte, mulDiagVec_add]
    exact centralLaxFlux_sub_isBigO (mulDiagVecCLM (fun k ↦ Real.sqrt (a₁ k)))
      (clm_sub_isBigO (mulDiagVecCLM a₁) (by simpa using hU_prev))
      (clm_sub_isBigO (mulDiagVecCLM a₁) (hUR rfl)) (by simpa using hV_prev) (hVR rfl)
  · simp only [relaxationFluxVMinus, hj, ↓reduceIte, mulDiagVec_add]
    exact centralLaxFlux_sub_isBigO (mulDiagVecCLM (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)))
      (clm_sub_isBigO (mulDiagVecCLM (halfAxisSpeed a₁ a₂ j)) hU_prev)
      (clm_sub_isBigO (mulDiagVecCLM (halfAxisSpeed a₁ a₂ j)) hU_curr) hV_prev hV_curr

private theorem relaxationFluxVPlus_sub_isBigO (a₁ a₂ : Fin n → ℝ)
    {U V : ℝ → ℤ → EuclideanSpace ℝ (Fin n)} {U₀ V₀ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UL VL : ℝ → EuclideanSpace ℝ (Fin n)} {UL₀ VL₀ : EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU_prev : (fun eps ↦ U eps (j - 1) - U₀ (j - 1)) =O[𝓝[>] (0 : ℝ)] id)
    (hU_curr : (fun eps ↦ U eps j - U₀ j) =O[𝓝[>] (0 : ℝ)] id)
    (hV_prev : (fun eps ↦ V eps (j - 1) - V₀ (j - 1)) =O[𝓝[>] (0 : ℝ)] id)
    (hV_curr : (fun eps ↦ V eps j - V₀ j) =O[𝓝[>] (0 : ℝ)] id)
    (hUL : j = 0 → (fun eps ↦ UL eps - UL₀) =O[𝓝[>] (0 : ℝ)] id)
    (hVL : j = 0 → (fun eps ↦ VL eps - VL₀) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦ relaxationFluxVPlus a₁ a₂ (U eps) (V eps) (UL eps) (VL eps) j -
      relaxationFluxVPlus a₁ a₂ U₀ V₀ UL₀ VL₀ j) =O[𝓝[>] (0 : ℝ)] id := by
  by_cases hj : j = 0
  · subst hj; simp only [relaxationFluxVPlus, ↓reduceIte, mulDiagVec_add]
    exact centralLaxFlux_sub_isBigO (mulDiagVecCLM (fun k ↦ Real.sqrt (a₂ k)))
      (clm_sub_isBigO (mulDiagVecCLM a₂) (hUL rfl))
      (clm_sub_isBigO (mulDiagVecCLM a₂) (by simpa using hU_curr))
      (hVL rfl) (by simpa using hV_curr)
  · simp only [relaxationFluxVPlus, hj, ↓reduceIte, mulDiagVec_add]
    exact centralLaxFlux_sub_isBigO (mulDiagVecCLM (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)))
      (clm_sub_isBigO (mulDiagVecCLM (halfAxisSpeed a₁ a₂ j)) hU_prev)
      (clm_sub_isBigO (mulDiagVecCLM (halfAxisSpeed a₁ a₂ j)) hU_curr) hV_prev hV_curr

private theorem taylor_order2_isBigO_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ 2 f x₀) :
    (fun x ↦ f x - f x₀ - fderiv ℝ f x₀ (x - x₀)) =O[𝓝 x₀] (fun x ↦ ‖x - x₀‖ ^ 2) := by
  obtain ⟨u, hu_mem, hf_on⟩ := hf.contDiffOn (m := 2) (by norm_num) (by simp)
  have hdiff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y := by
    obtain ⟨v, hv_sub, hv_open, hx₀_v⟩ := mem_nhds_iff.mp hu_mem
    exact Filter.eventually_of_mem (hv_open.mem_nhds hx₀_v) fun y hy ↦
      ((hf_on.mono hv_sub).differentiableOn (by norm_num)).differentiableAt (hv_open.mem_nhds hy)
  obtain ⟨C, hC_ev⟩ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero |>.hasFDerivAt.isBigO_sub.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff_ev.and hC_ev)
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0, Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun x hx ↦ ?_⟩⟩
  have hs_sub : Metric.closedBall x₀ ‖x - x₀‖ ⊆ Metric.ball x₀ r := fun y hy ↦ by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm] at hy hx ⊢
    exact hy.trans_lt hx
  have hmvt := (convex_closedBall x₀ ‖x - x₀‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy ↦ (hball y (hs_sub hy)).1)
    (fun y hy ↦ by
      have hy_ball := (hball y (hs_sub hy)).2
      have hy_norm : ‖y - x₀‖ ≤ ‖x - x₀‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      calc
        ‖fderiv ℝ f y - fderiv ℝ f x₀‖ ≤ C * ‖y - x₀‖ := by
          simpa [Real.norm_eq_abs] using hy_ball
        _ ≤ max C 0 * ‖y - x₀‖ := mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
        _ ≤ max C 0 * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hy_norm (le_max_right C 0))
    (Metric.mem_closedBall_self (norm_nonneg _)) (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  exact hmvt

private theorem prod_fst_sub_isBigO {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → E × F} {p₀ : E × F} {g : ℝ → ℝ}
    (hf : (fun eps ↦ f eps - p₀) =O[𝓝[>] (0 : ℝ)] g) :
    (fun eps ↦ (f eps).1 - p₀.1) =O[𝓝[>] (0 : ℝ)] g :=
  let ⟨C, hC⟩ := hf.bound
  Asymptotics.IsBigO.of_bound C (hC.mono fun _ h ↦ (le_max_left _ _).trans h)

private theorem prod_snd_sub_isBigO {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → E × F} {p₀ : E × F} {g : ℝ → ℝ}
    (hf : (fun eps ↦ f eps - p₀) =O[𝓝[>] (0 : ℝ)] g) :
    (fun eps ↦ (f eps).2 - p₀.2) =O[𝓝[>] (0 : ℝ)] g :=
  let ⟨C, hC⟩ := hf.bound
  Asymptotics.IsBigO.of_bound C (hC.mono fun _ h ↦ (le_max_right _ _).trans h)

private theorem bigO_three_unpack {E : Type*} [NormedAddCommGroup E]
    {W : ℝ → ℤ → E} {W₀ : ℤ → E} {j : ℤ}
    (hW : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), (fun eps ↦ W eps k - W₀ k) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦ W eps (j - 1) - W₀ (j - 1)) =O[𝓝[>] (0 : ℝ)] id ∧
    (fun eps ↦ W eps j - W₀ j) =O[𝓝[>] (0 : ℝ)] id ∧
    (fun eps ↦ W eps (j + 1) - W₀ (j + 1)) =O[𝓝[>] (0 : ℝ)] id :=
  ⟨hW (j - 1) (by simp), hW j (by simp), hW (j + 1) (by simp)⟩

private theorem bigO_coup_unpack {E : Type*} [NormedAddCommGroup E]
    {UR VR UL VL : ℝ → E} {UR₀ VR₀ UL₀ VL₀ : E}
    (hCoup : (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
      ((UR₀, VR₀), (UL₀, VL₀))) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦ UR eps - UR₀) =O[𝓝[>] (0 : ℝ)] id ∧
    (fun eps ↦ VR eps - VR₀) =O[𝓝[>] (0 : ℝ)] id ∧
    (fun eps ↦ UL eps - UL₀) =O[𝓝[>] (0 : ℝ)] id ∧
    (fun eps ↦ VL eps - VL₀) =O[𝓝[>] (0 : ℝ)] id :=
  ⟨prod_fst_sub_isBigO (prod_fst_sub_isBigO hCoup),
   prod_snd_sub_isBigO (prod_fst_sub_isBigO hCoup),
   prod_fst_sub_isBigO (prod_snd_sub_isBigO hCoup),
   prod_snd_sub_isBigO (prod_snd_sub_isBigO hCoup)⟩

private theorem relaxationVStep_rhs_sub_isBigO (a₁ a₂ : Fin n → ℝ) (dt dx : ℝ)
    {U V : ℝ → ℤ → EuclideanSpace ℝ (Fin n)} {U₀ V₀ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UR VR UL VL : ℝ → EuclideanSpace ℝ (Fin n)}
    {UR₀ VR₀ UL₀ VL₀ : EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hV : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), (fun eps ↦ V eps k - V₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hCoup : (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
      ((UR₀, VR₀), (UL₀, VL₀))) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦
      (V eps j - (dt / dx) •
        (relaxationFluxVMinus a₁ a₂ (U eps) (V eps) (UR eps) (VR eps) (j + 1) -
          relaxationFluxVPlus a₁ a₂ (U eps) (V eps) (UL eps) (VL eps) j)) -
      (V₀ j - (dt / dx) •
        (relaxationFluxVMinus a₁ a₂ U₀ V₀ UR₀ VR₀ (j + 1) -
          relaxationFluxVPlus a₁ a₂ U₀ V₀ UL₀ VL₀ j))) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨hU_prev, hU_curr, hU_next⟩ := bigO_three_unpack hU
  obtain ⟨hV_prev, hV_curr, hV_next⟩ := bigO_three_unpack hV
  obtain ⟨hUR, hVR, hUL, hVL⟩ := bigO_coup_unpack hCoup
  have hGminus := relaxationFluxVMinus_sub_isBigO a₁ a₂
    (by simpa [add_sub_cancel_right] using hU_curr) hU_next
    (by simpa [add_sub_cancel_right] using hV_curr) hV_next (fun _ ↦ hUR) (fun _ ↦ hVR)
  have hGplus := relaxationFluxVPlus_sub_isBigO a₁ a₂ hU_prev hU_curr hV_prev hV_curr
    (fun _ ↦ hUL) (fun _ ↦ hVL)
  have hdiffG := (hGminus.sub hGplus).congr'
    (Eventually.of_forall fun _ ↦ by abel) (Eventually.of_forall fun _ ↦ rfl)
  exact (hV_curr.sub (hdiffG.const_smul_left (dt / dx))).congr'
    (Eventually.of_forall fun _ ↦ by simp only [Pi.smul_apply, smul_sub]; abel)
    (Eventually.of_forall fun _ ↦ rfl)

end AsymptoticHelpers

section EquilibriumLimit

variable {n : ℕ}

/-- Asymptotic identity (`(1 + dt / eps)⁻¹ = eps / dt + O(eps²)` as `eps → 0⁺`). -/
theorem inv_one_add_div_isBigO {dt : ℝ} (hdt : 0 < dt) :
    (fun eps : ℝ ↦ (1 + dt / eps)⁻¹ - eps / dt) =O[𝓝[>] (0 : ℝ)] (fun eps ↦ eps ^ 2) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨dt⁻¹ ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hdt] with eps heps
  have h1 : (1 + dt / eps)⁻¹ = eps / (eps + dt) := by field_simp [heps.1.ne']
  have hdiff : (1 + dt / eps)⁻¹ - eps / dt = -(eps ^ 2 / (dt * (eps + dt))) := by
    rw [h1]; field_simp [heps.1.ne', hdt.ne', (add_pos heps.1 hdt).ne']; ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_div,
    abs_of_pos (sq_pos_of_pos heps.1), abs_of_pos (mul_pos hdt (add_pos heps.1 hdt))]
  exact (div_le_div_of_nonneg_left (sq_nonneg eps) (sq_pos_of_pos hdt)
    (by nlinarith [heps.1])).trans_eq (by ring)

/-- **Zero-relaxation equilibrium limit**. -/
theorem implicit_relaxation_eq_flux_of_tendsto {dt : ℝ} (hdt : 0 < dt)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {UNext VNext R : ℝ → EuclideanSpace ℝ (Fin n)}
    {U₀ V₀ : EuclideanSpace ℝ (Fin n)}
    (hU : Tendsto UNext (𝓝[>] (0 : ℝ)) (𝓝 U₀))
    (hV : Tendsto VNext (𝓝[>] (0 : ℝ)) (𝓝 V₀))
    (hF : ContinuousAt F U₀)
    (hR : R =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hstep : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      VNext eps = R eps + (dt / eps) • (F (UNext eps) - VNext eps)) :
    V₀ = F U₀ := by
  have hsolve : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      VNext eps = (eps / (eps + dt)) • R eps + (dt / (eps + dt)) • F (UNext eps) := by
    filter_upwards [hstep, Ioo_mem_nhdsGT hdt] with eps heq heps
    have hden : eps + dt ≠ 0 := (add_pos heps.1 hdt).ne'
    have h1 : (1 + dt / eps) • VNext eps = R eps + (dt / eps) • F (UNext eps) := by
      rw [add_smul, one_smul]; nth_rw 1 [heq]; rw [smul_sub, ← add_sub_assoc, sub_add_cancel]
    calc
      VNext eps = (eps / (eps + dt)) • ((1 + dt / eps) • VNext eps) := by
        rw [smul_smul, show (eps / (eps + dt)) * (1 + dt / eps) = 1 from by
          field_simp [heps.1.ne', hden], one_smul]
      _ = (eps / (eps + dt)) • R eps + (dt / (eps + dt)) • F (UNext eps) := by
        rw [h1, smul_add, smul_smul,
          show (eps / (eps + dt)) * (dt / eps) = dt / (eps + dt) from by
            field_simp [heps.1.ne', hden]]
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hden_tendsto : Tendsto (fun eps : ℝ ↦ eps + dt) (𝓝[>] (0 : ℝ)) (𝓝 (0 + dt)) :=
    hid.add tendsto_const_nhds
  rw [zero_add] at hden_tendsto
  have hc1_tendsto : Tendsto (fun eps : ℝ ↦ eps / (eps + dt)) (𝓝[>] (0 : ℝ)) (𝓝 (0 / dt)) :=
    hid.div hden_tendsto hdt.ne'
  rw [zero_div] at hc1_tendsto
  have hc2_tendsto : Tendsto (fun eps : ℝ ↦ dt / (eps + dt)) (𝓝[>] (0 : ℝ)) (𝓝 (dt / dt)) :=
    tendsto_const_nhds.div hden_tendsto hdt.ne'
  rw [div_self hdt.ne'] at hc2_tendsto
  have hterm1 : Tendsto (fun eps : ℝ ↦ (eps / (eps + dt)) • R eps) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, hC⟩ := hR.bound
    have hlim : Tendsto (fun x : ℝ ↦ ‖x / (x + dt)‖ * C) (𝓝[>] (0 : ℝ)) (𝓝 (‖(0 : ℝ)‖ * C)) :=
      hc1_tendsto.norm.mul_const C
    rw [norm_zero, zero_mul] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hC.mono fun eps heps ↦ ?_) hlim
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs, abs_one, mul_one] using heps) (norm_nonneg _)
  have hterm2 : Tendsto (fun eps : ℝ ↦ (dt / (eps + dt)) • F (UNext eps))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) • F U₀)) :=
    hc2_tendsto.smul (hF.tendsto.comp hU)
  rw [one_smul] at hterm2
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  exact tendsto_nhds_unique hV (hsum.congr' (hsolve.mono fun _ h ↦ h.symm))

/-- **$\mathcal{O}(\varepsilon)$ equilibrium limit (`\eqref{eq:vlimitpre}`)**:
yields $V_j^{n+1,0} = F_i(U_j^{n+1,0})$, $V_j^{n+1}(\varepsilon) - F_i(U_j^{n+1}(\varepsilon)) =
\mathcal{O}(\varepsilon)$, and $V_j^{n+1}(\varepsilon) - F_i(U_j^{n+1,0}) =
\mathcal{O}(\varepsilon)$. -/
theorem implicitRelaxationStepV_sub_flux_isBigO (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {dt : ℝ} (hdt : 0 < dt) (dx : ℝ)
    {U V UNext VNext : ℝ → ℤ → EuclideanSpace ℝ (Fin n)}
    {U₀ V₀ UNext₀ VNext₀ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UR VR UL VL : ℝ → EuclideanSpace ℝ (Fin n)}
    {UR₀ VR₀ UL₀ VL₀ : EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ),
      (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hV : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ),
      (fun eps ↦ V eps k - V₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hCoup : (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
      ((UR₀, VR₀), (UL₀, VL₀))) =O[𝓝[>] (0 : ℝ)] id)
    (hUNext : (fun eps ↦ UNext eps j - UNext₀ j) =O[𝓝[>] (0 : ℝ)] id)
    (hVNext : (fun eps ↦ VNext eps j - VNext₀ j) =O[𝓝[>] (0 : ℝ)] id)
    (hF : DifferentiableAt ℝ (halfAxisFlux F₁ F₂ j) (UNext₀ j))
    (hstep : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      IsImplicitRelaxationStepV a₁ a₂ F₁ F₂ dt dx eps
        (U eps) (V eps) (UNext eps) (VNext eps) (UR eps) (VR eps) (UL eps) (VL eps) j) :
    VNext₀ j = halfAxisFlux F₁ F₂ j (UNext₀ j) ∧
    (fun eps ↦ VNext eps j - halfAxisFlux F₁ F₂ j (UNext eps j)) =O[𝓝[>] (0 : ℝ)] id ∧
    (fun eps ↦ VNext eps j - halfAxisFlux F₁ F₂ j (UNext₀ j)) =O[𝓝[>] (0 : ℝ)] id := by
  let R : ℝ → EuclideanSpace ℝ (Fin n) := fun eps ↦
    V eps j - (dt / dx) •
      (relaxationFluxVMinus a₁ a₂ (U eps) (V eps) (UR eps) (VR eps) (j + 1) -
        relaxationFluxVPlus a₁ a₂ (U eps) (V eps) (UL eps) (VL eps) j)
  have hR_sub := relaxationVStep_rhs_sub_isBigO a₁ a₂ dt dx hU hV hCoup
  have hF_sub : (fun eps ↦ halfAxisFlux F₁ F₂ j (UNext eps j) -
      halfAxisFlux F₁ F₂ j (UNext₀ j)) =O[𝓝[>] (0 : ℝ)] id :=
    (hF.hasFDerivAt.isBigO_sub.comp_tendsto (tendsto_of_sub_isBigO_id hUNext)).trans hUNext
  have hdiff_id : (fun eps ↦ VNext eps j - halfAxisFlux F₁ F₂ j (UNext eps j)) =O[𝓝[>] (0 : ℝ)]
      id := by
    refine ((div_add_self_isBigO_id hdt).smul
      ((isBigO_one_of_sub_isBigO_id hR_sub).sub (isBigO_one_of_sub_isBigO_id hF_sub))).congr'
      ?_ (Eventually.of_forall fun _ ↦ by simp)
    filter_upwards [hstep, Ioo_mem_nhdsGT hdt] with eps hs heps
    have hs' := (isImplicitRelaxationStepV_iff_eq_updateV a₁ a₂ F₁ F₂ hdt heps.1 dx
      (U eps) (V eps) (UNext eps) (VNext eps) (UR eps) (VR eps) (UL eps) (VL eps) j).mp hs
    rw [hs', relaxationSchemeUpdateV]
    have hc : 1 - eps / (eps + dt) = dt / (eps + dt) := by
      have hsum : eps / (eps + dt) + dt / (eps + dt) = 1 := by
        field_simp [(add_pos heps.1 hdt).ne']
      linarith
    rw [smul_sub, ← hc, sub_smul, one_smul]; abel
  have hdiff_zero : (fun eps ↦ VNext eps j - halfAxisFlux F₁ F₂ j (UNext₀ j)) =O[𝓝[>] (0 : ℝ)]
      id := (hdiff_id.add hF_sub).congr'
    (Eventually.of_forall fun _ ↦ by abel) (Eventually.of_forall fun _ ↦ rfl)
  exact ⟨tendsto_nhds_unique (tendsto_of_sub_isBigO_id hVNext)
    (tendsto_of_sub_isBigO_id hdiff_zero), hdiff_id, hdiff_zero⟩

/-- **First-order Taylor expansion (`\eqref{eq:vexpansion}`)**:
Under $\Delta t > 0$, $\mathcal{O}(\varepsilon)$ cell/coupling bounds, second-order expansions
for $U_j^{n+1}(\varepsilon)$ and $V_j^{n+1}(\varepsilon)$, and $C^2$ regularity of $F_i$,
the IMEX step expands up to $\mathcal{O}(\varepsilon)$ (using $V_j^{n+1,1}$ where
`\eqref{eq:vexpansion}` prints $V_j^{n,1}$; see `Papers/arxiv_2304_13946/README.md`). -/
theorem implicitRelaxationStepV_expansion_isBigO (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {dt : ℝ} (hdt : 0 < dt) (dx : ℝ)
    {U V UNext VNext : ℝ → ℤ → EuclideanSpace ℝ (Fin n)}
    {U₀ V₀ UNext₀ UNext₁ VNext₀ VNext₁ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UR VR UL VL : ℝ → EuclideanSpace ℝ (Fin n)}
    {UR₀ VR₀ UL₀ VL₀ : EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ),
      (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hV : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ),
      (fun eps ↦ V eps k - V₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hCoup : (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
      ((UR₀, VR₀), (UL₀, VL₀))) =O[𝓝[>] (0 : ℝ)] id)
    (hUNext_exp : (fun eps ↦ UNext eps j - (UNext₀ j + eps • UNext₁ j)) =O[𝓝[>] (0 : ℝ)]
      (fun eps ↦ eps ^ 2))
    (hVNext_exp : (fun eps ↦ VNext eps j - (VNext₀ j + eps • VNext₁ j)) =O[𝓝[>] (0 : ℝ)]
      (fun eps ↦ eps ^ 2))
    (hF : ContDiffAt ℝ 2 (halfAxisFlux F₁ F₂ j) (UNext₀ j))
    (hstep : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      IsImplicitRelaxationStepV a₁ a₂ F₁ F₂ dt dx eps
        (U eps) (V eps) (UNext eps) (VNext eps) (UR eps) (VR eps) (UL eps) (VL eps) j) :
    let R₀ := V₀ j - (dt / dx) •
      (relaxationFluxVMinus a₁ a₂ U₀ V₀ UR₀ VR₀ (j + 1) -
        relaxationFluxVPlus a₁ a₂ U₀ V₀ UL₀ VL₀ j)
    let DF := fderiv ℝ (halfAxisFlux F₁ F₂ j) (UNext₀ j)
    (fun eps : ℝ ↦ (1 + dt / eps) • VNext₀ j -
      (R₀ + (dt / eps) • (halfAxisFlux F₁ F₂ j (UNext₀ j) + eps • DF (UNext₁ j) -
        eps • VNext₁ j))) =O[𝓝[>] (0 : ℝ)] id := by
  dsimp only
  let R : ℝ → EuclideanSpace ℝ (Fin n) := fun eps ↦
    V eps j - (dt / dx) •
      (relaxationFluxVMinus a₁ a₂ (U eps) (V eps) (UR eps) (VR eps) (j + 1) -
        relaxationFluxVPlus a₁ a₂ (U eps) (V eps) (UL eps) (VL eps) j)
  let R₀ : EuclideanSpace ℝ (Fin n) :=
    V₀ j - (dt / dx) •
      (relaxationFluxVMinus a₁ a₂ U₀ V₀ UR₀ VR₀ (j + 1) -
        relaxationFluxVPlus a₁ a₂ U₀ V₀ UL₀ VL₀ j)
  let F := halfAxisFlux F₁ F₂ j
  let DF := fderiv ℝ F (UNext₀ j)
  let rU : ℝ → EuclideanSpace ℝ (Fin n) := fun eps ↦ UNext eps j - (UNext₀ j + eps • UNext₁ j)
  let rV : ℝ → EuclideanSpace ℝ (Fin n) := fun eps ↦ VNext eps j - (VNext₀ j + eps • VNext₁ j)
  have hR_sub := relaxationVStep_rhs_sub_isBigO a₁ a₂ dt dx hU hV hCoup
  have hsq_id : (fun eps : ℝ ↦ eps ^ 2) =O[𝓝[>] (0 : ℝ)] id := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps heps
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg _),
      abs_of_pos heps.1, one_mul, sq]
    exact mul_le_of_le_one_left heps.1.le heps.2.le
  have hUNext_id : (fun eps ↦ UNext eps j - UNext₀ j) =O[𝓝[>] (0 : ℝ)] id :=
    ((hUNext_exp.trans hsq_id).add (smul_vec_isBigO_id (UNext₁ j))).congr'
      (Eventually.of_forall fun _ ↦ by abel) (Eventually.of_forall fun _ ↦ rfl)
  have hU_sq : (fun eps ↦ ‖UNext eps j - UNext₀ j‖ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun eps ↦ eps ^ 2) := by
    obtain ⟨C, hC⟩ := hUNext_id.bound
    rw [Asymptotics.isBigO_iff]; refine ⟨C ^ 2, ?_⟩
    filter_upwards [hC] with eps heps
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [Real.norm_eq_abs, id_eq] using heps) 2).trans_eq (by rw [mul_pow, sq_abs])
  have hF_rem : (fun eps ↦ F (UNext eps j) - F (UNext₀ j) - eps • DF (UNext₁ j))
      =O[𝓝[>] (0 : ℝ)] (fun eps ↦ eps ^ 2) := by
    have h1 := ((taylor_order2_isBigO_at hF).comp_tendsto
      (tendsto_of_sub_isBigO_id hUNext_id)).trans hU_sq |>.add
      ((DF.isBigO_comp rU (𝓝[>] (0 : ℝ))).trans hUNext_exp)
    refine h1.congr' (Eventually.of_forall fun eps ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have hsplit : UNext eps j - UNext₀ j = eps • UNext₁ j + rU eps := by simp only [rU]; abel
    change F (UNext eps j) - F (UNext₀ j) - DF (UNext eps j - UNext₀ j) + DF (rU eps) =
      F (UNext eps j) - F (UNext₀ j) - eps • DF (UNext₁ j)
    rw [hsplit, map_add, map_smul]; abel
  have hdt_inv : (fun eps : ℝ ↦ dt / eps) =O[𝓝[>] (0 : ℝ)] (fun eps : ℝ ↦ eps⁻¹) :=
    Asymptotics.IsBigO.of_bound dt <| Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_of_pos hdt]
  have hinv_sq : (fun eps : ℝ ↦ eps⁻¹ * eps ^ 2) =O[𝓝[>] (0 : ℝ)] id := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hdt] with eps heps
    rw [show eps⁻¹ * eps ^ 2 = eps from by field_simp [heps.1.ne'], one_mul, id_eq]
  have hone_plus : (fun eps : ℝ ↦ 1 + dt / eps) =O[𝓝[>] (0 : ℝ)] (fun eps : ℝ ↦ eps⁻¹) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1 + dt, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps heps
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (add_pos zero_lt_one (div_pos hdt heps.1)), abs_of_pos (inv_pos.mpr heps.1)]
    exact (show 1 + dt / eps = (eps + dt) * eps⁻¹ from by field_simp [heps.1.ne']).symm ▸
      mul_le_mul_of_nonneg_right (by linarith [heps.2]) (inv_nonneg.mpr heps.1.le)
  have hcomb := ((hR_sub.sub (smul_vec_isBigO_id (VNext₁ j))).sub
    ((hone_plus.smul hVNext_exp).trans hinv_sq)).add ((hdt_inv.smul hF_rem).trans hinv_sq)
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hstep, Ioo_mem_nhdsGT hdt] with eps hs heps
  have hs' : (1 + dt / eps) • VNext eps j = R eps + (dt / eps) • F (UNext eps j) := by
    change VNext eps j = R eps + (dt / eps) • (F (UNext eps j) - VNext eps j) at hs
    rw [add_smul, one_smul]; nth_rw 1 [hs]; rw [smul_sub, ← add_sub_assoc, sub_add_cancel]
  have h1VNext : (1 + dt / eps) • VNext₀ j =
      R eps + (dt / eps) • F (UNext eps j) - eps • VNext₁ j - dt • VNext₁ j -
        (1 + dt / eps) • rV eps := by
    rw [show VNext₀ j = VNext eps j - eps • VNext₁ j - rV eps from by simp only [rV]; abel,
      smul_sub, smul_sub, hs', add_smul, one_smul, smul_smul, div_mul_cancel₀ _ heps.1.ne']; abel
  have hdt_split : (dt / eps) • F (UNext eps j) =
      (dt / eps) • F (UNext₀ j) + dt • DF (UNext₁ j) +
        (dt / eps) • (F (UNext eps j) - F (UNext₀ j) - eps • DF (UNext₁ j)) := by
    nth_rw 1 [show F (UNext eps j) = F (UNext₀ j) + eps • DF (UNext₁ j) +
      (F (UNext eps j) - F (UNext₀ j) - eps • DF (UNext₁ j)) from by abel]
    rw [smul_add, smul_add, smul_smul, div_mul_cancel₀ _ heps.1.ne']
  have hrhs_split : (dt / eps) • (F (UNext₀ j) + eps • DF (UNext₁ j) - eps • VNext₁ j) =
      (dt / eps) • F (UNext₀ j) + dt • DF (UNext₁ j) - dt • VNext₁ j := by
    rw [smul_sub, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ heps.1.ne']
  change R eps - R₀ - eps • VNext₁ j - (1 + dt / eps) • rV eps +
      (dt / eps) • (F (UNext eps j) - F (UNext₀ j) - eps • DF (UNext₁ j)) =
    (1 + dt / eps) • VNext₀ j -
      (R₀ + (dt / eps) • (F (UNext₀ j) + eps • DF (UNext₁ j) - eps • VNext₁ j))
  rw [h1VNext, hdt_split, hrhs_split]; abel

/-- Counterexample showing that the printed expansion (`\eqref{eq:vexpansion}`), using $V_j^{n,1}$
at time $t^n$ in place of $V_j^{n+1,1}$ at time $t^{n+1}$, fails to leave an
$\mathcal{O}(\varepsilon)$ remainder in general even when all hypotheses of
`implicitRelaxationStepV_expansion_isBigO` and the Taylor expansion of $V_j^n$ hold:
taking $n = 1$, $a_1 = a_2 = 1$, $F_1 = F_2 = 0$, $\Delta t = \Delta x = 1$, $j = 1$,
$U = U^{\mathrm{next}} = 0$, $V(\varepsilon) \equiv e_1$ ($V_0 \equiv e_1$, $V_1 \equiv 0$),
and $V^{\mathrm{next}}(\varepsilon) \equiv \frac{\varepsilon}{1 + \varepsilon} e_1$
($V^{\mathrm{next}}_0 \equiv 0$, $V^{\mathrm{next}}_1 \equiv e_1$), the printed expansion
(`\eqref{eq:vexpansion}`) leaves a residual $-e_1 \neq \mathcal{O}(\varepsilon)$. -/
theorem vexpansion_printed_formula_counterexample :
    let a₁ : Fin 1 → ℝ := fun _ ↦ 1
    let a₂ : Fin 1 → ℝ := fun _ ↦ 1
    let F₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let F₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let dt : ℝ := 1
    let dx : ℝ := 1
    let j : ℤ := 1
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let U : ℝ → ℤ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let V : ℝ → ℤ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e₁
    let U₀ : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let V₀ : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₁
    let V₁ : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let UNext : ℝ → ℤ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let VNext : ℝ → ℤ → EuclideanSpace ℝ (Fin 1) := fun eps _ ↦ (eps / (1 + eps)) • e₁
    let UNext₀ : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let UNext₁ : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let VNext₀ : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let VNext₁ : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₁
    let UR : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let VR : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let UL : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let VL : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let UR₀ : EuclideanSpace ℝ (Fin 1) := 0
    let VR₀ : EuclideanSpace ℝ (Fin 1) := 0
    let UL₀ : EuclideanSpace ℝ (Fin 1) := 0
    let VL₀ : EuclideanSpace ℝ (Fin 1) := 0
    let R₀ := V₀ j - (dt / dx) •
      (relaxationFluxVMinus a₁ a₂ U₀ V₀ UR₀ VR₀ (j + 1) -
        relaxationFluxVPlus a₁ a₂ U₀ V₀ UL₀ VL₀ j)
    let DF := fderiv ℝ (halfAxisFlux F₁ F₂ j) (UNext₀ j)
    0 < dt ∧
    (∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id) ∧
    (∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), (fun eps ↦ V eps k - V₀ k) =O[𝓝[>] (0 : ℝ)] id) ∧
    (fun eps ↦ V eps j - (V₀ j + eps • V₁ j)) =O[𝓝[>] (0 : ℝ)] (fun eps ↦ eps ^ 2) ∧
    (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
      ((UR₀, VR₀), (UL₀, VL₀))) =O[𝓝[>] (0 : ℝ)] id ∧
    (fun eps ↦ UNext eps j - (UNext₀ j + eps • UNext₁ j)) =O[𝓝[>] (0 : ℝ)]
      (fun eps ↦ eps ^ 2) ∧
    (fun eps ↦ VNext eps j - (VNext₀ j + eps • VNext₁ j)) =O[𝓝[>] (0 : ℝ)]
      (fun eps ↦ eps ^ 2) ∧
    ContDiffAt ℝ 2 (halfAxisFlux F₁ F₂ j) (UNext₀ j) ∧
    (∀ᶠ eps in 𝓝[>] (0 : ℝ),
      IsImplicitRelaxationStepV a₁ a₂ F₁ F₂ dt dx eps
        (U eps) (V eps) (UNext eps) (VNext eps) (UR eps) (VR eps) (UL eps) (VL eps) j) ∧
    ¬ ((fun eps : ℝ ↦ (1 + dt / eps) • VNext₀ j -
      (R₀ + (dt / eps) • (halfAxisFlux F₁ F₂ j (UNext₀ j) + eps • DF (UNext₁ j) -
        eps • V₁ j))) =O[𝓝[>] (0 : ℝ)] id) := by
  dsimp only
  let a₁ : Fin 1 → ℝ := fun _ ↦ 1
  let a₂ : Fin 1 → ℝ := fun _ ↦ 1
  let F₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let F₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hVNext_exp : (fun eps : ℝ ↦ (eps / (1 + eps)) • e₁ - (0 + eps • e₁)) =O[𝓝[>] (0 : ℝ)]
      (fun eps ↦ eps ^ 2) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨‖e₁‖, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps heps
    have hden : 0 < 1 + eps := by linarith [heps.1]
    have hdiff : (eps / (1 + eps)) • e₁ - (0 + eps • e₁) =
        (-(eps ^ 2 / (1 + eps))) • e₁ := by
      rw [zero_add, ← sub_smul]
      congr 1; field_simp [hden.ne']; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le), abs_of_nonneg (sq_nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_self (sq_nonneg _) (by linarith [heps.1])
  have hstep : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      IsImplicitRelaxationStepV a₁ a₂ F₁ F₂ 1 1 eps
        (fun _ ↦ 0) (fun _ ↦ e₁) (fun _ ↦ 0) (fun _ ↦ (eps / (1 + eps)) • e₁)
        0 0 0 0 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps heps
    have hden : (1 + eps) ≠ 0 := by linarith [heps.1]
    simp only [IsImplicitRelaxationStepV, relaxationFluxVMinus, relaxationFluxVPlus,
      halfAxisSpeed, halfAxisFlux, mulDiagVec_def]
    ext i
    simp [a₁, a₂, F₁, F₂]
    field_simp [heps.1.ne', hden]
    ring
  have hnot : ¬ ((fun eps : ℝ ↦ (1 + (1 : ℝ) / eps) • (0 : EuclideanSpace ℝ (Fin 1)) -
      ((e₁ - ((1 : ℝ) / 1) •
        (relaxationFluxVMinus a₁ a₂ (fun _ ↦ 0) (fun _ ↦ e₁) 0 0 (1 + 1) -
          relaxationFluxVPlus a₁ a₂ (fun _ ↦ 0) (fun _ ↦ e₁) 0 0 1)) +
        ((1 : ℝ) / eps) • (halfAxisFlux F₁ F₂ 1 0 +
          eps • (fderiv ℝ (halfAxisFlux F₁ F₂ 1) 0) 0 - eps • (0 : EuclideanSpace ℝ (Fin 1)))))
        =O[𝓝[>] (0 : ℝ)] id) := by
    intro hO
    have hconst : (fun eps : ℝ ↦ (1 + (1 : ℝ) / eps) • (0 : EuclideanSpace ℝ (Fin 1)) -
        ((e₁ - ((1 : ℝ) / 1) •
          (relaxationFluxVMinus a₁ a₂ (fun _ ↦ 0) (fun _ ↦ e₁) 0 0 (1 + 1) -
            relaxationFluxVPlus a₁ a₂ (fun _ ↦ 0) (fun _ ↦ e₁) 0 0 1)) +
          ((1 : ℝ) / eps) • (halfAxisFlux F₁ F₂ 1 0 +
            eps • (fderiv ℝ (halfAxisFlux F₁ F₂ 1) 0) 0 - eps • (0 : EuclideanSpace ℝ (Fin 1)))))
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ -e₁ := by
      refine Eventually.of_forall fun _ ↦ ?_
      simp only [relaxationFluxVMinus, relaxationFluxVPlus, halfAxisFlux, F₁, F₂]
      norm_num [mulDiagVec_def]
    have htend0 := hO.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    have htend1 : Tendsto (fun eps : ℝ ↦ (1 + (1 : ℝ) / eps) • (0 : EuclideanSpace ℝ (Fin 1)) -
        ((e₁ - ((1 : ℝ) / 1) •
          (relaxationFluxVMinus a₁ a₂ (fun _ ↦ 0) (fun _ ↦ e₁) 0 0 (1 + 1) -
            relaxationFluxVPlus a₁ a₂ (fun _ ↦ 0) (fun _ ↦ e₁) 0 0 1)) +
          ((1 : ℝ) / eps) • (halfAxisFlux F₁ F₂ 1 0 +
            eps • (fderiv ℝ (halfAxisFlux F₁ F₂ 1) 0) 0 - eps • (0 : EuclideanSpace ℝ (Fin 1)))))
        (𝓝[>] (0 : ℝ)) (𝓝 (-e₁)) :=
      tendsto_const_nhds.congr' hconst.symm
    have heq : (0 : EuclideanSpace ℝ (Fin 1)) = -e₁ := tendsto_nhds_unique htend0 htend1
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    norm_num [e₁] at h0
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_, ?_, hVNext_exp, ?_, hstep, ?_⟩
  · intro _ _; simpa using Asymptotics.isBigO_zero id (𝓝[>] (0 : ℝ))
  · intro _ _; simpa using Asymptotics.isBigO_zero id (𝓝[>] (0 : ℝ))
  · simpa using Asymptotics.isBigO_zero (fun eps : ℝ ↦ eps ^ 2) (𝓝[>] (0 : ℝ))
  · simpa using Asymptotics.isBigO_zero id (𝓝[>] (0 : ℝ))
  · simpa using Asymptotics.isBigO_zero (fun eps : ℝ ↦ eps ^ 2) (𝓝[>] (0 : ℝ))
  · simp only [halfAxisFlux]; exact contDiffAt_const
  · simpa [F₁, F₂] using hnot

end EquilibriumLimit

/-! ### 3. Relaxed Central Scheme and Asymptotic Limit (Section 4.2, Remark 3) -/

section CentralScheme

variable {n : ℕ}

/-- Outgoing numerical flux $H_{j-1/2}^{n,-}$ of the limit central / relaxed scheme
(`\eqref{eq:relaxedscheme}`). -/
noncomputable def centralSchemeFluxMinus (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : ℤ → EuclideanSpace ℝ (Fin n))
    (UR VR : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  if j = 0 then
    (1 / 2 : ℝ) • (F₁ (U (-1)) + VR) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a₁ k)) (UR - U (-1))
  else
    (1 / 2 : ℝ) • (halfAxisFlux F₁ F₂ j (U (j - 1)) + halfAxisFlux F₁ F₂ j (U j)) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)) (U j - U (j - 1))

/-- Incoming numerical flux $H_{j-1/2}^{n,+}$ of the limit central / relaxed scheme
(`\eqref{eq:relaxedscheme}`). -/
noncomputable def centralSchemeFluxPlus (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : ℤ → EuclideanSpace ℝ (Fin n))
    (UL VL : EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  if j = 0 then
    (1 / 2 : ℝ) • (VL + F₂ (U 0)) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a₂ k)) (U 0 - UL)
  else
    (1 / 2 : ℝ) • (halfAxisFlux F₁ F₂ j (U (j - 1)) + halfAxisFlux F₁ F₂ j (U j)) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)) (U j - U (j - 1))

/-- Limit central / relaxed scheme update (`\eqref{eq:conservativeform}`). -/
noncomputable def centralSchemeUpdate (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (RS₀ : StatePair n → StatePair n)
    (dt dx : ℝ) (U : ℤ → EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  let cdata := RS₀ ((U (-1), F₁ (U (-1))), (U 0, F₂ (U 0)))
  U j - (dt / dx) •
    (centralSchemeFluxMinus a₁ a₂ F₁ F₂ U cdata.1.1 cdata.1.2 (j + 1) -
     centralSchemeFluxPlus a₁ a₂ F₁ F₂ U cdata.2.1 cdata.2.2 j)

/-- Explicit unsplit form of the limit central scheme. -/
noncomputable def unsplitCentralUpdate (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (RS₀ : StatePair n → StatePair n)
    (dt dx : ℝ) (U : ℤ → EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  let cdata := RS₀ ((U (-1), F₁ (U (-1))), (U 0, F₂ (U 0)))
  if j < -1 then
    U j - (dt / (2 * dx)) • (F₁ (U (j + 1)) - F₁ (U (j - 1))) +
      (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₁ k))
        (U (j + 1) - (2 : ℝ) • U j + U (j - 1))
  else if j = -1 then
    U (-1) - (dt / (2 * dx)) • (cdata.1.2 - F₁ (U (-2))) +
      (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₁ k))
        (cdata.1.1 - (2 : ℝ) • U (-1) + U (-2))
  else if j = 0 then
    U 0 - (dt / (2 * dx)) • (F₂ (U 1) - cdata.2.2) +
      (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₂ k))
        (U 1 - (2 : ℝ) • U 0 + cdata.2.1)
  else
    U j - (dt / (2 * dx)) • (F₂ (U (j + 1)) - F₂ (U (j - 1))) +
      (dt / (2 * dx)) • mulDiagVec (fun k ↦ Real.sqrt (a₂ k))
        (U (j + 1) - (2 : ℝ) • U j + U (j - 1))

/-- **Algebraic equivalence of flux-form and unsplit central scheme updates**
across all four regions $j < -1$, $j = -1$, $j = 0$, and $j > 0$. -/
theorem centralSchemeUpdate_eq_unsplit (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (RS₀ : StatePair n → StatePair n)
    (dt dx : ℝ) (U : ℤ → EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    centralSchemeUpdate a₁ a₂ F₁ F₂ RS₀ dt dx U j =
      unsplitCentralUpdate a₁ a₂ F₁ F₂ RS₀ dt dx U j := by
  by_cases hj_lt : j < -1
  · have hj0 : j ≠ 0 := by omega
    have hj_plus0 : j + 1 ≠ 0 := by omega
    have hj_neg : j < 0 := by omega
    have hj_plus_neg : j + 1 < 0 := by omega
    ext k; simp [centralSchemeUpdate, unsplitCentralUpdate, centralSchemeFluxMinus,
      centralSchemeFluxPlus, hj_lt, hj0, hj_plus0, hj_neg, hj_plus_neg, mulDiagVec_apply]; ring
  · by_cases hj1 : j = -1
    · subst hj1; ext k; simp [centralSchemeUpdate, unsplitCentralUpdate, centralSchemeFluxMinus,
        centralSchemeFluxPlus, mulDiagVec_apply]; ring
    · by_cases hj0 : j = 0
      · subst hj0; ext k; simp [centralSchemeUpdate, unsplitCentralUpdate, centralSchemeFluxMinus,
          centralSchemeFluxPlus, mulDiagVec_apply]; ring
      · have hj_nonneg : 0 ≤ j := by omega
        have hj_plus_nonneg : 0 ≤ j + 1 := by omega
        have hj_plus0 : j + 1 ≠ 0 := by omega
        ext k; simp [centralSchemeUpdate, unsplitCentralUpdate, centralSchemeFluxMinus,
          centralSchemeFluxPlus, hj_lt, hj1, hj0, hj_plus0, hj_nonneg, hj_plus_nonneg,
          mulDiagVec_apply]; ring

/-- **$\mathcal{O}(\varepsilon)$ flux limit for $F_{j-1/2}^{n,-}$**. -/
theorem relaxationFluxUMinus_sub_centralSchemeFluxMinus_isBigO (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (RS₀ : StatePair n → StatePair n)
    {U V : ℝ → ℤ → EuclideanSpace ℝ (Fin n)} {U₀ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UR VR UL VL : ℝ → EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU : ∀ k ∈ ({j - 1, j} : Finset ℤ), (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hV : ∀ k ∈ ({j - 1, j} : Finset ℤ),
      (fun eps ↦ V eps k - halfAxisFlux F₁ F₂ k (U₀ k)) =O[𝓝[>] (0 : ℝ)] id)
    (hRS : j = 0 →
      (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
        RS₀ ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))) =O[𝓝[>] (0 : ℝ)] id) :
    let cdata₀ := RS₀ ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))
    (fun eps ↦ relaxationFluxUMinus a₁ a₂ (U eps) (V eps) (UR eps) (VR eps) j -
      centralSchemeFluxMinus a₁ a₂ F₁ F₂ U₀ cdata₀.1.1 cdata₀.1.2 j) =O[𝓝[>] (0 : ℝ)] id := by
  dsimp only
  have hU_prev := hU (j - 1) (by simp); have hU_curr := hU j (by simp)
  have hV_prev := hV (j - 1) (by simp); have hV_curr := hV j (by simp)
  by_cases hj : j = 0
  · subst hj; simp only [relaxationFluxUMinus, centralSchemeFluxMinus, ↓reduceIte]
    obtain ⟨hUR, hVR, _, _⟩ := bigO_coup_unpack (hRS rfl)
    exact centralLaxFlux_sub_isBigO (mulDiagVecCLM (fun k ↦ Real.sqrt (a₁ k)))
      (by simpa [halfAxisFlux] using hV_prev) hVR (by simpa using hU_prev) hUR
  · simp only [relaxationFluxUMinus, centralSchemeFluxMinus, hj, ↓reduceIte]
    have hflux_prev : halfAxisFlux F₁ F₂ (j - 1) = halfAxisFlux F₁ F₂ j := by
      unfold halfAxisFlux; split_ifs <;> first | rfl | omega
    rw [hflux_prev] at hV_prev
    exact centralLaxFlux_sub_isBigO
      (mulDiagVecCLM (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)))
      hV_prev hV_curr hU_prev hU_curr

/-- **$\mathcal{O}(\varepsilon)$ flux limit for $F_{j-1/2}^{n,+}$**. -/
theorem relaxationFluxUPlus_sub_centralSchemeFluxPlus_isBigO (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (RS₀ : StatePair n → StatePair n)
    {U V : ℝ → ℤ → EuclideanSpace ℝ (Fin n)} {U₀ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UR VR UL VL : ℝ → EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU : ∀ k ∈ ({j - 1, j} : Finset ℤ), (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hV : ∀ k ∈ ({j - 1, j} : Finset ℤ),
      (fun eps ↦ V eps k - halfAxisFlux F₁ F₂ k (U₀ k)) =O[𝓝[>] (0 : ℝ)] id)
    (hRS : j = 0 →
      (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
        RS₀ ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))) =O[𝓝[>] (0 : ℝ)] id) :
    let cdata₀ := RS₀ ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))
    (fun eps ↦ relaxationFluxUPlus a₁ a₂ (U eps) (V eps) (UL eps) (VL eps) j -
      centralSchemeFluxPlus a₁ a₂ F₁ F₂ U₀ cdata₀.2.1 cdata₀.2.2 j) =O[𝓝[>] (0 : ℝ)] id := by
  dsimp only
  have hU_prev := hU (j - 1) (by simp); have hU_curr := hU j (by simp)
  have hV_prev := hV (j - 1) (by simp); have hV_curr := hV j (by simp)
  by_cases hj : j = 0
  · subst hj; simp only [relaxationFluxUPlus, centralSchemeFluxPlus, ↓reduceIte]
    obtain ⟨_, _, hUL, hVL⟩ := bigO_coup_unpack (hRS rfl)
    exact centralLaxFlux_sub_isBigO (mulDiagVecCLM (fun k ↦ Real.sqrt (a₂ k)))
      hVL (by simpa [halfAxisFlux] using hV_curr) hUL (by simpa using hU_curr)
  · simp only [relaxationFluxUPlus, centralSchemeFluxPlus, hj, ↓reduceIte]
    have hflux_prev : halfAxisFlux F₁ F₂ (j - 1) = halfAxisFlux F₁ F₂ j := by
      unfold halfAxisFlux; split_ifs <;> first | rfl | omega
    rw [hflux_prev] at hV_prev
    exact centralLaxFlux_sub_isBigO
      (mulDiagVecCLM (fun k ↦ Real.sqrt (halfAxisSpeed a₁ a₂ j k)))
      hV_prev hV_curr hU_prev hU_curr

/-- **Full $\mathcal{O}(\varepsilon)$ scheme limit (`\eqref{eq:asymptoticlimitscheme}`)**:
the relaxation scheme update `relaxationSchemeUpdateU` agrees with `centralSchemeUpdate` up to
$\mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem relaxationSchemeUpdateU_sub_centralSchemeUpdate_isBigO (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (RS₀ : StatePair n → StatePair n) (dt dx : ℝ)
    {U V : ℝ → ℤ → EuclideanSpace ℝ (Fin n)} {U₀ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UR VR UL VL : ℝ → EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hV : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ),
      (fun eps ↦ V eps k - halfAxisFlux F₁ F₂ k (U₀ k)) =O[𝓝[>] (0 : ℝ)] id)
    (hRS : (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
      RS₀ ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦
      relaxationSchemeUpdateU a₁ a₂ dt dx (U eps) (V eps) (UR eps) (VR eps) (UL eps) (VL eps) j -
      centralSchemeUpdate a₁ a₂ F₁ F₂ RS₀ dt dx U₀ j) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨hU_prev, hU_curr, hU_next⟩ := bigO_three_unpack hU
  obtain ⟨hV_prev, hV_curr, hV_next⟩ := bigO_three_unpack hV
  have hFminus := relaxationFluxUMinus_sub_centralSchemeFluxMinus_isBigO a₁ a₂ F₁ F₂ RS₀
    (UR := UR) (VR := VR) (UL := UL) (VL := VL) (j := j + 1)
    (fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simpa only [add_sub_cancel_right] using hU_curr
      · rw [Finset.mem_singleton.mp hk']; exact hU_next)
    (fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simpa only [add_sub_cancel_right] using hV_curr
      · rw [Finset.mem_singleton.mp hk']; exact hV_next)
    (fun _ ↦ hRS)
  have hFplus := relaxationFluxUPlus_sub_centralSchemeFluxPlus_isBigO a₁ a₂ F₁ F₂ RS₀
    (UR := UR) (VR := VR) (UL := UL) (VL := VL) (j := j)
    (fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hU_prev
      · rw [Finset.mem_singleton.mp hk']; exact hU_curr)
    (fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hV_prev
      · rw [Finset.mem_singleton.mp hk']; exact hV_curr)
    (fun _ ↦ hRS)
  have hdiffF := (hFminus.sub hFplus).congr'
    (Eventually.of_forall fun _ ↦ by abel) (Eventually.of_forall fun _ ↦ rfl)
  exact (hU_curr.sub (hdiffF.const_smul_left (dt / dx))).congr'
    (Eventually.of_forall fun _ ↦ by
      simp only [relaxationSchemeUpdateU, centralSchemeUpdate, Pi.smul_apply, smul_sub]; abel)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Convergence as $\varepsilon \to 0^+$ of the relaxation scheme $U$-update to the limit
central scheme update `centralSchemeUpdate`. -/
theorem tendsto_relaxationSchemeUpdateU_centralSchemeUpdate (a₁ a₂ : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (RS₀ : StatePair n → StatePair n) (dt dx : ℝ)
    {U V : ℝ → ℤ → EuclideanSpace ℝ (Fin n)} {U₀ : ℤ → EuclideanSpace ℝ (Fin n)}
    {UR VR UL VL : ℝ → EuclideanSpace ℝ (Fin n)} {j : ℤ}
    (hU : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id)
    (hV : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ),
      (fun eps ↦ V eps k - halfAxisFlux F₁ F₂ k (U₀ k)) =O[𝓝[>] (0 : ℝ)] id)
    (hRS : (fun eps ↦ ((UR eps, VR eps), (UL eps, VL eps)) -
      RS₀ ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))) =O[𝓝[>] (0 : ℝ)] id) :
    Tendsto
      (fun eps ↦
        relaxationSchemeUpdateU a₁ a₂ dt dx (U eps) (V eps) (UR eps) (VR eps) (UL eps) (VL eps) j)
      (𝓝[>] (0 : ℝ)) (𝓝 (centralSchemeUpdate a₁ a₂ F₁ F₂ RS₀ dt dx U₀ j)) :=
  tendsto_of_sub_isBigO_id
    (relaxationSchemeUpdateU_sub_centralSchemeUpdate_isBigO a₁ a₂ F₁ F₂ RS₀ dt dx hU hV hRS)

/-- **`\label{rmk:limitrs}`, local version**:
Under the local implicit-function hypotheses, the local
Riemann solver $\mathcal{RS}$ is $C^1$ on $B_{Q_0^*}$ and satisfies
`\eqref{eq:RSlimitassumption}`. -/
theorem limitRS_of_local_implicit (a₁ a₂ : Fin n → ℝ)
    {psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin (2 * n))}
    (hpsi : ContDiff ℝ 1 (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ psiQ p.1 p.2))
    {Q₀ : StatePair n} {σ₀ : WaveParam n}
    (hroot : paramCoupling a₁ a₂ psiQ σ₀ Q₀ = 0)
    {Dσ : WaveParam n ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n))}
    (hDσ : HasFDerivAt (fun σ ↦ paramCoupling a₁ a₂ psiQ σ Q₀) (Dσ : WaveParam n →L[ℝ] _) σ₀) :
    ∃ (rQ : ℝ) (RS : StatePair n → StatePair n),
      0 < rQ ∧
      (∀ q ∈ Metric.ball Q₀ rQ,
        IsHalfRiemannSolution a₁ a₂ psiQ q.1 q.2 (RS q).1 (RS q).2) ∧
      (∀ q₀ ∈ Metric.ball Q₀ rQ, ∀ Qₜ : ℝ → StatePair n,
        (fun eps ↦ Qₜ eps - q₀) =O[𝓝[>] (0 : ℝ)] id →
        (fun eps ↦ RS (Qₜ eps) - RS q₀) =O[𝓝[>] (0 : ℝ)] id) := by
  obtain ⟨rQ, _, _, RS, hrQ, _, _, hRS_cd, _, _, hRS_sol⟩ :=
    exists_local_riemannSolver_of_contDiff a₁ a₂ hpsi hroot hDσ
  refine ⟨rQ, RS, hrQ, fun q hq ↦ (hRS_sol q hq).2, fun q₀ hq₀ Qₜ hexp ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ RS q₀ :=
    (hRS_cd.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hq₀)
  exact (hdiff.hasFDerivAt.isBigO_sub.comp_tendsto (tendsto_of_sub_isBigO_id hexp)).trans hexp

/-- **`\label{rmk:limitrs}`, global version**:
Under global uniqueness and invertibility of $D_\sigma \tilde{\Psi}_Q(\sigma; q)$, there exists
a global $C^1$ Riemann solver $\mathcal{RS}$ satisfying `\eqref{eq:RSlimitassumption}` and driving
`relaxationSchemeUpdateU` to `centralSchemeUpdate` with $\mathcal{O}(\varepsilon)$ error. -/
theorem limitRS_of_global_implicit (a₁ a₂ : Fin n → ℝ)
    {l : ℕ}
    {psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l)}
    (hpsi : ContDiff ℝ 1 (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ psiQ p.1 p.2))
    (huniq : ∀ q : StatePair n, ∃! σ : WaveParam n, paramCoupling a₁ a₂ psiQ σ q = 0)
    (hinv : ∀ q : StatePair n, ∀ σ : WaveParam n, paramCoupling a₁ a₂ psiQ σ q = 0 →
      ∃ Dσ : WaveParam n ≃L[ℝ] EuclideanSpace ℝ (Fin l),
        HasFDerivAt (fun σ' ↦ paramCoupling a₁ a₂ psiQ σ' q) (Dσ : WaveParam n →L[ℝ] _) σ) :
    ∃ RS : StatePair n → StatePair n,
      ContDiff ℝ 1 RS ∧
      (∀ q : StatePair n, IsHalfRiemannSolution a₁ a₂ psiQ q.1 q.2 (RS q).1 (RS q).2) ∧
      (∀ (q₀ : StatePair n) (Qₜ : ℝ → StatePair n),
        (fun eps ↦ Qₜ eps - q₀) =O[𝓝[>] (0 : ℝ)] id →
          (fun eps ↦ RS (Qₜ eps) - RS q₀) =O[𝓝[>] (0 : ℝ)] id ∧
          psiQ (RS q₀).1 (RS q₀).2 = 0) ∧
      (∀ (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (dt dx : ℝ)
        (U V : ℝ → ℤ → EuclideanSpace ℝ (Fin n)) (U₀ : ℤ → EuclideanSpace ℝ (Fin n)),
        (∀ k : ℤ, (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id) →
        (∀ k : ℤ,
          (fun eps ↦ V eps k - halfAxisFlux F₁ F₂ k (U₀ k)) =O[𝓝[>] (0 : ℝ)] id) →
        ∀ j : ℤ,
          let cdata := fun eps ↦ RS ((U eps (-1), V eps (-1)), (U eps 0, V eps 0))
          (fun eps ↦
            relaxationSchemeUpdateU a₁ a₂ dt dx (U eps) (V eps)
              (cdata eps).1.1 (cdata eps).1.2 (cdata eps).2.1 (cdata eps).2.2 j -
            centralSchemeUpdate a₁ a₂ F₁ F₂ RS dt dx U₀ j) =O[𝓝[>] (0 : ℝ)] id) := by
  obtain ⟨_, RS, _, hRS_cd, hRS_prop, hRS_lim⟩ :=
    discrete_relaxation_limit_of_global_implicit a₁ a₂ hpsi huniq hinv
  refine ⟨RS, hRS_cd, fun q ↦ (hRS_prop q).2.1,
    fun q₀ Qₜ hQ ↦ ⟨(hRS_lim q₀ Qₜ hQ).2.1, (hRS_lim q₀ Qₜ hQ).2.2.2⟩, ?_⟩
  intro F₁ F₂ dt dx U V U₀ hU hV j cdata
  let Qₜ : ℝ → StatePair n := fun eps ↦ ((U eps (-1), V eps (-1)), (U eps 0, V eps 0))
  let q₀ : StatePair n := ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))
  have hQ : (fun eps ↦ Qₜ eps - q₀) =O[𝓝[>] (0 : ℝ)] id := by
    obtain ⟨c₁, hc₁⟩ := (hU (-1)).bound
    obtain ⟨c₂, hc₂⟩ := (by simpa [halfAxisFlux] using hV (-1) :
      (fun eps ↦ V eps (-1) - F₁ (U₀ (-1))) =O[𝓝[>] (0 : ℝ)] id).bound
    obtain ⟨c₃, hc₃⟩ := (hU 0).bound
    obtain ⟨c₄, hc₄⟩ := (by simpa [halfAxisFlux] using hV 0 :
      (fun eps ↦ V eps 0 - F₂ (U₀ 0)) =O[𝓝[>] (0 : ℝ)] id).bound
    refine Asymptotics.IsBigO.of_bound (max (max c₁ c₂) (max c₃ c₄)) ?_
    filter_upwards [hc₁, hc₂, hc₃, hc₄] with eps h1 h2 h3 h4
    have hnn : 0 ≤ ‖id eps‖ := norm_nonneg _
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left c₁ c₂).trans (le_max_left _ _)) hnn)
    · exact h2.trans (mul_le_mul_of_nonneg_right
        ((le_max_right c₁ c₂).trans (le_max_left _ _)) hnn)
    · exact h3.trans (mul_le_mul_of_nonneg_right
        ((le_max_left c₃ c₄).trans (le_max_right _ _)) hnn)
    · exact h4.trans (mul_le_mul_of_nonneg_right
        ((le_max_right c₃ c₄).trans (le_max_right _ _)) hnn)
  exact relaxationSchemeUpdateU_sub_centralSchemeUpdate_isBigO a₁ a₂ F₁ F₂ RS dt dx
    (fun k _ ↦ hU k) (fun k _ ↦ hV k) (hRS_lim q₀ Qₜ hQ).2.1

end CentralScheme

/-! ### 4. Example 2: Kirchhoff Coupling and Global Discrete Conservation -/

section KirchhoffCentralScheme

variable {n : ℕ}

/-- Unified numerical flux of the Kirchhoff central scheme across $j < 0$, $j = 0$, and
$j > 0$. -/
noncomputable def kirchhoffCentralFlux (a : Fin n → ℝ)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : ℤ → EuclideanSpace ℝ (Fin n)) (j : ℤ) : EuclideanSpace ℝ (Fin n) :=
  if j < 0 then
    (1 / 2 : ℝ) • (F₁ (U (j - 1)) + F₁ (U j)) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a k)) (U j - U (j - 1))
  else if j = 0 then
    (1 / 2 : ℝ) • (F₁ (U (-1)) + F₂ (U 0)) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a k)) (U 0 - U (-1))
  else
    (1 / 2 : ℝ) • (F₂ (U (j - 1)) + F₂ (U j)) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a k)) (U j - U (j - 1))

/-- **`\label{ex:kirchhoffscheme}`**:
Under simplified Kirchhoff coupling $Q_R = Q_L$ with $A_1 = A_2 = A$ ($a_k > 0$), the incoming and
outgoing interface fluxes coincide with $H_{-1/2}^{n,\pm} = \frac{1}{2}(F_1(U_{-1}^n) + F_2(U_0^n))
- \frac{1}{2}\sqrt{A}(U_0^n - U_{-1}^n)$. -/
theorem kirchhoffCentralFlux_interface_eq {a : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : ℤ → EuclideanSpace ℝ (Fin n)) :
    let cdata := kirchhoffRiemannSolver a ((U (-1), F₁ (U (-1))), (U 0, F₂ (U 0)))
    let Hstar := (1 / 2 : ℝ) • (F₁ (U (-1)) + F₂ (U 0)) -
      (1 / 2 : ℝ) • mulDiagVec (fun k ↦ Real.sqrt (a k)) (U 0 - U (-1))
    centralSchemeFluxMinus a a F₁ F₂ U cdata.1.1 cdata.1.2 0 = Hstar ∧
    centralSchemeFluxPlus a a F₁ F₂ U cdata.2.1 cdata.2.2 0 = Hstar := by
  dsimp only
  set Q₀ : StatePair n := ((U (-1), F₁ (U (-1))), (U 0, F₂ (U 0)))
  obtain ⟨h1, h2, _⟩ := kirchhoff_couplingData_eq ha Q₀
  constructor
  · rw [h1]; ext k
    simp only [centralSchemeFluxMinus, ↓reduceIte, Q₀, mulDiagVec_apply,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (a k) * (Real.sqrt (a k))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha k))
    calc
      1 / 2 * (F₁ (U (-1)) k + (1 / 2 * (F₁ (U (-1)) k + F₂ (U 0) k) +
          1 / 2 * (Real.sqrt (a k) * (U (-1) k - U 0 k)))) -
        1 / 2 * (Real.sqrt (a k) * (1 / 2 * (U (-1) k + U 0 k) +
          1 / 2 * ((Real.sqrt (a k))⁻¹ * (F₁ (U (-1)) k - F₂ (U 0) k)) - U (-1) k))
        = 1 / 2 * (F₁ (U (-1)) k + F₂ (U 0) k) - 1 / 2 * (Real.sqrt (a k) * (U 0 k - U (-1) k)) +
            1 / 4 * (1 - Real.sqrt (a k) * (Real.sqrt (a k))⁻¹) *
              (F₁ (U (-1)) k - F₂ (U 0) k) := by ring
      _ = 1 / 2 * (F₁ (U (-1)) k + F₂ (U 0) k) -
            1 / 2 * (Real.sqrt (a k) * (U 0 k - U (-1) k)) := by rw [hsq]; ring
  · rw [h2, h1]; ext k
    simp only [centralSchemeFluxPlus, ↓reduceIte, Q₀, mulDiagVec_apply,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (a k) * (Real.sqrt (a k))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha k))
    calc
      1 / 2 * (1 / 2 * (F₁ (U (-1)) k + F₂ (U 0) k) +
          1 / 2 * (Real.sqrt (a k) * (U (-1) k - U 0 k)) + F₂ (U 0) k) -
        1 / 2 * (Real.sqrt (a k) * (U 0 k - (1 / 2 * (U (-1) k + U 0 k) +
          1 / 2 * ((Real.sqrt (a k))⁻¹ * (F₁ (U (-1)) k - F₂ (U 0) k)))))
        = 1 / 2 * (F₁ (U (-1)) k + F₂ (U 0) k) - 1 / 2 * (Real.sqrt (a k) * (U 0 k - U (-1) k)) -
            1 / 4 * (1 - Real.sqrt (a k) * (Real.sqrt (a k))⁻¹) *
              (F₁ (U (-1)) k - F₂ (U 0) k) := by ring
      _ = 1 / 2 * (F₁ (U (-1)) k + F₂ (U 0) k) -
            1 / 2 * (Real.sqrt (a k) * (U 0 k - U (-1) k)) := by rw [hsq]; ring

/-- **`\label{ex:kirchhoffscheme}`**:
For every cell interface $j \in \mathbb{Z}$, both `centralSchemeFluxMinus` and
`centralSchemeFluxPlus` with `kirchhoffRiemannSolver a` coincide with `kirchhoffCentralFlux`. -/
theorem kirchhoffCentralScheme_flux_eq {a : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : ℤ → EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    let cdata := kirchhoffRiemannSolver a ((U (-1), F₁ (U (-1))), (U 0, F₂ (U 0)))
    centralSchemeFluxMinus a a F₁ F₂ U cdata.1.1 cdata.1.2 j =
      kirchhoffCentralFlux a F₁ F₂ U j ∧
    centralSchemeFluxPlus a a F₁ F₂ U cdata.2.1 cdata.2.2 j =
      kirchhoffCentralFlux a F₁ F₂ U j := by
  by_cases hj0 : j = 0
  · subst hj0; simpa [kirchhoffCentralFlux] using kirchhoffCentralFlux_interface_eq ha F₁ F₂ U
  · by_cases hj_neg : j < 0 <;>
      simp [centralSchemeFluxMinus, centralSchemeFluxPlus, kirchhoffCentralFlux,
        hj0, hj_neg, halfAxisSpeed, halfAxisFlux]

private theorem sum_Icc_sub_succ {E : Type*} [AddCommGroup E] (H : ℤ → E) {M N : ℤ}
    (hMN : M ≤ N) :
    ∑ j ∈ Finset.Icc M N, (H (j + 1) - H j) = H (N + 1) - H M := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hMN)
  have hN : N = M + k := by omega
  subst hN; clear hMN hk
  induction k with
  | zero => simp
  | succ m ih =>
    have hm1 : M + (m + 1 : ℕ) ∉ Finset.Icc M (M + m) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    have hIcc : Finset.Icc M (M + (m + 1 : ℕ)) =
        insert (M + (m + 1 : ℕ)) (Finset.Icc M (M + m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hm1, ih,
      show M + (m : ℤ) + 1 = M + ((m + 1 : ℕ) : ℤ) from by push_cast; ring]
    abel

/-- **Global discrete conservation**:
For every cell interval $[M, N] \subset \mathbb{Z}$ ($M \le N$) and positive speeds $a_k > 0$,
the Kirchhoff central scheme update `centralSchemeUpdate` telescopes exactly across $[M, N]$. -/
theorem kirchhoffCentralScheme_conservative {a : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dt dx : ℝ) (U : ℤ → EuclideanSpace ℝ (Fin n)) {M N : ℤ} (hMN : M ≤ N) :
    ∑ j ∈ Finset.Icc M N,
      centralSchemeUpdate a a F₁ F₂ (kirchhoffRiemannSolver a) dt dx U j =
      (∑ j ∈ Finset.Icc M N, U j) - (dt / dx) •
        (kirchhoffCentralFlux a F₁ F₂ U (N + 1) - kirchhoffCentralFlux a F₁ F₂ U M) := by
  have hpoint : ∀ j : ℤ,
      centralSchemeUpdate a a F₁ F₂ (kirchhoffRiemannSolver a) dt dx U j =
        U j - (dt / dx) •
          (kirchhoffCentralFlux a F₁ F₂ U (j + 1) - kirchhoffCentralFlux a F₁ F₂ U j) := fun j ↦ by
    simp only [centralSchemeUpdate, (kirchhoffCentralScheme_flux_eq ha F₁ F₂ U (j + 1)).1,
      (kirchhoffCentralScheme_flux_eq ha F₁ F₂ U j).2]
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sum_Icc_sub_succ (kirchhoffCentralFlux a F₁ F₂ U) hMN]

/-- Non-degenerate non-vacuity witness for Section 4 (`centralScheme_nonvacuity_witness`). -/
theorem centralScheme_nonvacuity_witness :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let F₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦ (1 / 2 : ℝ) • u
    let F₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦ (1 / 3 : ℝ) • u
    let U₀ : ℤ → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ WithLp.toLp 2 ![if j < 0 then (1 : ℝ) else (2 : ℝ)]
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let U : ℝ → ℤ → EuclideanSpace ℝ (Fin 1) := fun eps j ↦ U₀ j + eps • e₁
    let V : ℝ → ℤ → EuclideanSpace ℝ (Fin 1) :=
      fun eps j ↦ halfAxisFlux F₁ F₂ j (U₀ j) + eps • e₁
    let RS₀ := kirchhoffRiemannSolver a
    let cdata : ℝ → StatePair 1 :=
      fun eps ↦ RS₀ ((U eps (-1), V eps (-1)), (U eps 0, V eps 0))
    U₀ (-1) ≠ U₀ 0 ∧
    kirchhoffCentralFlux a F₁ F₂ U₀ 1 - kirchhoffCentralFlux a F₁ F₂ U₀ (-1) ≠ 0 ∧
    (∀ j : ℤ,
      (fun eps ↦
        relaxationSchemeUpdateU a a 1 1 (U eps) (V eps)
          (cdata eps).1.1 (cdata eps).1.2 (cdata eps).2.1 (cdata eps).2.2 j -
        centralSchemeUpdate a a F₁ F₂ RS₀ 1 1 U₀ j) =O[𝓝[>] (0 : ℝ)] id) ∧
    (∑ j ∈ Finset.Icc (-1 : ℤ) 0, centralSchemeUpdate a a F₁ F₂ RS₀ 1 1 U₀ j =
      (∑ j ∈ Finset.Icc (-1 : ℤ) 0, U₀ j) - (1 / 1 : ℝ) •
        (kirchhoffCentralFlux a F₁ F₂ U₀ (0 + 1) - kirchhoffCentralFlux a F₁ F₂ U₀ (-1))) := by
  dsimp only
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let F₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦ (1 / 2 : ℝ) • u
  let F₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦ (1 / 3 : ℝ) • u
  let U₀ : ℤ → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ WithLp.toLp 2 ![if j < 0 then (1 : ℝ) else (2 : ℝ)]
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let U : ℝ → ℤ → EuclideanSpace ℝ (Fin 1) := fun eps j ↦ U₀ j + eps • e₁
  let V : ℝ → ℤ → EuclideanSpace ℝ (Fin 1) :=
    fun eps j ↦ halfAxisFlux F₁ F₂ j (U₀ j) + eps • e₁
  let RS₀ := kirchhoffRiemannSolver a
  let cdata : ℝ → StatePair 1 :=
    fun eps ↦ RS₀ ((U eps (-1), V eps (-1)), (U eps 0, V eps 0))
  have ha : ∀ k : Fin 1, 0 < a k := fun _ ↦ zero_lt_one
  have hUne : U₀ (-1) ≠ U₀ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num [U₀] at h0
  have hFluxNe : kirchhoffCentralFlux a F₁ F₂ U₀ 1 - kirchhoffCentralFlux a F₁ F₂ U₀ (-1) ≠ 0 :=
    fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      simp only [kirchhoffCentralFlux, U₀, F₁, F₂, PiLp.sub_apply, PiLp.zero_apply] at h0
      norm_num [a] at h0
  have hU_bigO : ∀ k : ℤ, (fun eps ↦ U eps k - U₀ k) =O[𝓝[>] (0 : ℝ)] id := fun k ↦ by
    simpa [U] using smul_vec_isBigO_id e₁
  have hV_bigO : ∀ k : ℤ,
      (fun eps ↦ V eps k - halfAxisFlux F₁ F₂ k (U₀ k)) =O[𝓝[>] (0 : ℝ)] id := fun k ↦ by
    simpa [V] using smul_vec_isBigO_id e₁
  have hcdata_bigO : (fun eps ↦ cdata eps -
      RS₀ ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))) =O[𝓝[>] (0 : ℝ)] id := by
    let Q₀ : StatePair 1 := ((U₀ (-1), F₁ (U₀ (-1))), (U₀ 0, F₂ (U₀ 0)))
    have hc1 : ∀ eps : ℝ, (cdata eps).1 = (RS₀ Q₀).1 + (eps • e₁, eps • e₁) := fun eps ↦ by
      have hL := (kirchhoff_couplingData_eq ha ((U eps (-1), V eps (-1)), (U eps 0, V eps 0))).1
      have hR := (kirchhoff_couplingData_eq ha Q₀).1
      simp only [cdata, RS₀]; rw [hL, hR]
      ext1 <;> ext k <;> fin_cases k <;>
        · simp [U, V, Q₀, a, halfAxisFlux, mulDiagVec_apply]; ring
    have hc2 : ∀ eps : ℝ, (cdata eps).2 = (cdata eps).1 := fun eps ↦
      (kirchhoff_couplingData_eq ha ((U eps (-1), V eps (-1)), (U eps 0, V eps 0))).2.1
    have hc2₀ : (RS₀ Q₀).2 = (RS₀ Q₀).1 := (kirchhoff_couplingData_eq ha Q₀).2.1
    refine Asymptotics.IsBigO.of_bound ‖e₁‖ <| Eventually.of_forall fun eps ↦ ?_
    have hdiff : cdata eps - RS₀ Q₀ = ((eps • e₁, eps • e₁), (eps • e₁, eps • e₁)) := by
      ext1
      · change (cdata eps).1 - (RS₀ Q₀).1 = (eps • e₁, eps • e₁); rw [hc1]; ext1 <;> simp
      · change (cdata eps).2 - (RS₀ Q₀).2 = (eps • e₁, eps • e₁); rw [hc2, hc2₀, hc1]; ext1 <;> simp
    rw [hdiff, Prod.norm_def, Prod.norm_def, max_self, max_self, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, id_eq, mul_comm]
  exact ⟨hUne, hFluxNe,
    fun j ↦ relaxationSchemeUpdateU_sub_centralSchemeUpdate_isBigO a a F₁ F₂ RS₀ 1 1
      (fun k _ ↦ hU_bigO k) (fun k _ ↦ hV_bigO k) hcdata_bigO,
    kirchhoffCentralScheme_conservative ha F₁ F₂ 1 1 U₀ (by norm_num)⟩

end KirchhoffCentralScheme

end Papers.arxiv_2304_13946

