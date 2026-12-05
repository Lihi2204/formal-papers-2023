module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rasoul Narimani,
   Daniel K. Molzahn, Katherine R. Davis, and Mariesa L. Crow, "Tightening QC
   Relaxations of AC Optimal Power Flow through Improved Linear Convex Envelopes",
   arXiv:2310.14463, https://arxiv.org/abs/2310.14463. Original paper copyright (c)
   2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14463.NetworkAndACOPF

/-!
# Bus-Specific Rotated AC Optimal Power Flow (`arXiv:2310.14463`, Section IV.A)

This module formalizes the bus-specific complex power-flow rotation transformation and rotated
polar AC OPF equivalence from Narimani et al., Section IV (`(6)`–`(9)`):

- Single-angle complex phasor rotation identities (`rotated_send_complex_eq`,
  `rotated_recv_complex_eq`, eqs. `(6a)`–`(6b)`).
- Orthogonal nodal power rotation maps (`rotP`, `rotQ`, `unrotP`, `unrotQ`), inverse identities
  (`unrotP_rot`, `unrotQ_rot`, `rotP_unrot`, `rotQ_unrot`), and apparent-power norm invariance
  (`rotP_sq_add_rotQ_sq`, `unrotP_sq_add_unrotQ_sq`).
- Multi-angle rotated operating-point equivalence (`rotateACPoint`, `unrotateACPoint`), repaired
  bus-specific rotated AC OPF feasibility (`IsRotatedACLineFlowEquations`,
  `IsRotatedACPowerFlowBalance`, `IsRotatedACOPFFeasible`), exact equivalence theorem
  `isRotatedACOPFFeasible_rotateACPoint_iff`, exact rotated sending-end current-magnitude identity
  `rotated_ac_current_sq_eq`, and a non-vacuity witness with distinct bus rotation angles.

## Main declarations

- `rotP`, `rotQ`, `unrotP`, `unrotQ`, `unrotP_rot`, `unrotQ_rot`, `rotP_unrot`, `rotQ_unrot`,
  `rotP_sq_add_rotQ_sq`, `unrotP_sq_add_unrotQ_sq`.
- `rotated_send_complex_eq`, `rotated_recv_complex_eq`.
- `rotateACPoint`, `unrotateACPoint`, `rotatedACObjective`, `IsRotatedACLineFlowEquations`,
  `IsRotatedACPowerFlowBalance`, `IsRotatedACOPFFeasible`,
  `isRotatedACOPFFeasible_rotateACPoint_iff`, `rotated_ac_current_sq_eq`,
  `exampleTwoBusRotatedAC_feasible`.

## Source correspondence

- `main2.tex`, Section IV (`\label{Rotated_OPF}`,
  eqs. `(6)`–`(9)`).

## Formalization Notes

In `arXiv:2310.14463`, receiving-end rotated equations `(9c)`–`(9d)` and the display preceding
`(7)` write `\psi_l` instead of the receiving bus's rotation angle `\psi_m`, which breaks KCL
equivalence when `\psi_l \ne \psi_m`. This module repairs `(9c)`–`(9d)` to use `\psi_m`; a
compiling counterexample to the literal `\psi_l` formula is given in
`Papers/arxiv_2310_14463/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2310_14463

/-! ### Complex phasor rotation identities and orthogonal nodal rotation maps -/

section RotationMaps

/-- Orthogonal clockwise rotation $P \cos\psi + Q \sin\psi$ (`\Re((P + j Q) / e^{j\psi})`). -/
noncomputable def rotP (ψ p q : ℝ) : ℝ := Real.cos ψ * p + Real.sin ψ * q

/-- Definitional equality for `rotP`. -/
lemma rotP_def (ψ p q : ℝ) : rotP ψ p q = Real.cos ψ * p + Real.sin ψ * q := rfl

/-- Evaluation formula for `rotP`. -/
@[simp, grind =] lemma rotP_apply (ψ p q : ℝ) :
    rotP ψ p q = Real.cos ψ * p + Real.sin ψ * q := rfl

/-- Orthogonal clockwise rotation $-P \sin\psi + Q \cos\psi$ (`\Im((P + j Q) / e^{j\psi})`). -/
noncomputable def rotQ (ψ p q : ℝ) : ℝ := -Real.sin ψ * p + Real.cos ψ * q

/-- Definitional equality for `rotQ`. -/
lemma rotQ_def (ψ p q : ℝ) : rotQ ψ p q = -Real.sin ψ * p + Real.cos ψ * q := rfl

/-- Evaluation formula for `rotQ`. -/
@[simp, grind =] lemma rotQ_apply (ψ p q : ℝ) :
    rotQ ψ p q = -Real.sin ψ * p + Real.cos ψ * q := rfl

/-- Inverse rotation active component $\tilde{P} \cos\psi - \tilde{Q} \sin\psi$. -/
noncomputable def unrotP (ψ pT qT : ℝ) : ℝ := Real.cos ψ * pT - Real.sin ψ * qT

/-- Definitional equality for `unrotP`. -/
lemma unrotP_def (ψ pT qT : ℝ) : unrotP ψ pT qT = Real.cos ψ * pT - Real.sin ψ * qT := rfl

/-- Evaluation formula for `unrotP`. -/
@[simp, grind =] lemma unrotP_apply (ψ pT qT : ℝ) :
    unrotP ψ pT qT = Real.cos ψ * pT - Real.sin ψ * qT := rfl

/-- Inverse rotation reactive component $\tilde{P} \sin\psi + \tilde{Q} \cos\psi$. -/
noncomputable def unrotQ (ψ pT qT : ℝ) : ℝ := Real.sin ψ * pT + Real.cos ψ * qT

/-- Definitional equality for `unrotQ`. -/
lemma unrotQ_def (ψ pT qT : ℝ) : unrotQ ψ pT qT = Real.sin ψ * pT + Real.cos ψ * qT := rfl

/-- Evaluation formula for `unrotQ`. -/
@[simp, grind =] lemma unrotQ_apply (ψ pT qT : ℝ) :
    unrotQ ψ pT qT = Real.sin ψ * pT + Real.cos ψ * qT := rfl

/-- Recovering active power from rotated flows `(rotP, rotQ)` via `unrotP`. -/
lemma unrotP_rot (ψ p q : ℝ) : unrotP ψ (rotP ψ p q) (rotQ ψ p q) = p := by
  have h := Real.cos_sq_add_sin_sq ψ
  simp only [unrotP_apply, rotP_apply, rotQ_apply]
  linear_combination p * h

/-- Recovering reactive power from rotated flows `(rotP, rotQ)` via `unrotQ`. -/
lemma unrotQ_rot (ψ p q : ℝ) : unrotQ ψ (rotP ψ p q) (rotQ ψ p q) = q := by
  have h := Real.cos_sq_add_sin_sq ψ
  simp only [unrotQ_apply, rotP_apply, rotQ_apply]
  linear_combination q * h

/-- Recovering rotated active power from unrotated flows `(unrotP, unrotQ)` via `rotP`. -/
lemma rotP_unrot (ψ pT qT : ℝ) : rotP ψ (unrotP ψ pT qT) (unrotQ ψ pT qT) = pT := by
  have h := Real.cos_sq_add_sin_sq ψ
  simp only [rotP_apply, unrotP_apply, unrotQ_apply]
  linear_combination pT * h

/-- Recovering rotated reactive power from unrotated flows `(unrotP, unrotQ)` via `rotQ`. -/
lemma rotQ_unrot (ψ pT qT : ℝ) : rotQ ψ (unrotP ψ pT qT) (unrotQ ψ pT qT) = qT := by
  have h := Real.cos_sq_add_sin_sq ψ
  simp only [rotQ_apply, unrotP_apply, unrotQ_apply]
  linear_combination qT * h

/-- Orthogonal invariance of squared apparent power under `rotP`/`rotQ`. -/
lemma rotP_sq_add_rotQ_sq (ψ p q : ℝ) :
    rotP ψ p q ^ 2 + rotQ ψ p q ^ 2 = p ^ 2 + q ^ 2 := by
  have h := Real.cos_sq_add_sin_sq ψ
  simp only [rotP_apply, rotQ_apply]
  linear_combination (p ^ 2 + q ^ 2) * h

/-- Orthogonal invariance of squared apparent power under `unrotP`/`unrotQ`. -/
lemma unrotP_sq_add_unrotQ_sq (ψ pT qT : ℝ) :
    unrotP ψ pT qT ^ 2 + unrotQ ψ pT qT ^ 2 = pT ^ 2 + qT ^ 2 := by
  have h := Real.cos_sq_add_sin_sq ψ
  simp only [unrotP_apply, unrotQ_apply]
  linear_combination (pT ^ 2 + qT ^ 2) * h

/-- Single-angle rotated sending complex power flow `(6a)` for any rotation angle `ψ`. -/
theorem rotated_send_complex_eq {Bus Gen Line : Type*} {net : PowerNetwork Bus Gen Line}
    (hwf : net.IsWellFormed) {pt : ACOperatingPoint Bus Gen Line}
    (hflow : IsACLineFlowEquations net pt) (ψ : ℝ) (e : Line) :
    let vL := pt.v (net.fromBus e)
    let vM := pt.v (net.toBus e)
    let θ := acThetaDiff net pt e
    (⟨pt.pSend e, pt.qSend e⟩ : ℂ) / Complex.exp (↑ψ * Complex.I) =
      (↑(net.yMag e) * Complex.exp (-(↑(net.delta e + ψ) * Complex.I)) +
          ↑(net.bcLine e / 2) * Complex.exp (-(↑(Real.pi / 2 + ψ) * Complex.I))) * ↑(vL ^ 2) -
        ↑(net.yMag e * vL * vM) * Complex.exp (↑(-net.delta e + θ - ψ) * Complex.I) := by
  dsimp only
  have hexp_ne : Complex.exp (↑ψ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [div_eq_iff hexp_ne, polar_send_complex_eq hwf hflow e]
  have h1 : Complex.exp (-(↑(net.delta e + ψ) * Complex.I)) * Complex.exp (↑ψ * Complex.I) =
      Complex.exp (-(↑(net.delta e) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (-(↑(Real.pi / 2 + ψ) * Complex.I)) * Complex.exp (↑ψ * Complex.I) =
      Complex.exp (-(↑(Real.pi / 2) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (↑(-net.delta e + acThetaDiff net pt e - ψ) * Complex.I) *
        Complex.exp (↑ψ * Complex.I) =
      Complex.exp (↑(acThetaDiff net pt e - net.delta e) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (↑(net.yMag e) * Complex.exp (-(↑(net.delta e) * Complex.I)) +
          ↑(net.bcLine e / 2) * Complex.exp (-(↑(Real.pi / 2) * Complex.I))) *
        ↑(pt.v (net.fromBus e) ^ 2) -
        ↑(net.yMag e * pt.v (net.fromBus e) * pt.v (net.toBus e)) *
          Complex.exp (↑(acThetaDiff net pt e - net.delta e) * Complex.I)
      = (↑(net.yMag e) *
            (Complex.exp (-(↑(net.delta e + ψ) * Complex.I)) * Complex.exp (↑ψ * Complex.I)) +
          ↑(net.bcLine e / 2) *
            (Complex.exp (-(↑(Real.pi / 2 + ψ) * Complex.I)) * Complex.exp (↑ψ * Complex.I))) *
          ↑(pt.v (net.fromBus e) ^ 2) -
        ↑(net.yMag e * pt.v (net.fromBus e) * pt.v (net.toBus e)) *
          (Complex.exp (↑(-net.delta e + acThetaDiff net pt e - ψ) * Complex.I) *
            Complex.exp (↑ψ * Complex.I)) := by
        rw [h1, h2, h3]
    _ = ((↑(net.yMag e) * Complex.exp (-(↑(net.delta e + ψ) * Complex.I)) +
            ↑(net.bcLine e / 2) * Complex.exp (-(↑(Real.pi / 2 + ψ) * Complex.I))) *
          ↑(pt.v (net.fromBus e) ^ 2) -
          ↑(net.yMag e * pt.v (net.fromBus e) * pt.v (net.toBus e)) *
            Complex.exp (↑(-net.delta e + acThetaDiff net pt e - ψ) * Complex.I)) *
          Complex.exp (↑ψ * Complex.I) := by
        ring

/-- Single-angle rotated receiving complex power flow `(6b)` for any rotation angle `ψ`. -/
theorem rotated_recv_complex_eq {Bus Gen Line : Type*} {net : PowerNetwork Bus Gen Line}
    (hwf : net.IsWellFormed) {pt : ACOperatingPoint Bus Gen Line}
    (hflow : IsACLineFlowEquations net pt) (ψ : ℝ) (e : Line) :
    let vL := pt.v (net.fromBus e)
    let vM := pt.v (net.toBus e)
    let θ := acThetaDiff net pt e
    (⟨pt.pRecv e, pt.qRecv e⟩ : ℂ) / Complex.exp (↑ψ * Complex.I) =
      (↑(net.yMag e) * Complex.exp (-(↑(net.delta e + ψ) * Complex.I)) +
          ↑(net.bcLine e / 2) * Complex.exp (-(↑(Real.pi / 2 + ψ) * Complex.I))) * ↑(vM ^ 2) -
        ↑(net.yMag e * vM * vL) * Complex.exp (-(↑(net.delta e + θ + ψ) * Complex.I)) := by
  dsimp only
  have hexp_ne : Complex.exp (↑ψ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [div_eq_iff hexp_ne, polar_recv_complex_eq hwf hflow e]
  have h1 : Complex.exp (-(↑(net.delta e + ψ) * Complex.I)) * Complex.exp (↑ψ * Complex.I) =
      Complex.exp (-(↑(net.delta e) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (-(↑(Real.pi / 2 + ψ) * Complex.I)) * Complex.exp (↑ψ * Complex.I) =
      Complex.exp (-(↑(Real.pi / 2) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (-(↑(net.delta e + acThetaDiff net pt e + ψ) * Complex.I)) *
        Complex.exp (↑ψ * Complex.I) =
      Complex.exp (-(↑(net.delta e + acThetaDiff net pt e) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (↑(net.yMag e) * Complex.exp (-(↑(net.delta e) * Complex.I)) +
          ↑(net.bcLine e / 2) * Complex.exp (-(↑(Real.pi / 2) * Complex.I))) *
        ↑(pt.v (net.toBus e) ^ 2) -
        ↑(net.yMag e * pt.v (net.toBus e) * pt.v (net.fromBus e)) *
          Complex.exp (-(↑(net.delta e + acThetaDiff net pt e) * Complex.I))
      = (↑(net.yMag e) *
            (Complex.exp (-(↑(net.delta e + ψ) * Complex.I)) * Complex.exp (↑ψ * Complex.I)) +
          ↑(net.bcLine e / 2) *
            (Complex.exp (-(↑(Real.pi / 2 + ψ) * Complex.I)) * Complex.exp (↑ψ * Complex.I))) *
          ↑(pt.v (net.toBus e) ^ 2) -
        ↑(net.yMag e * pt.v (net.toBus e) * pt.v (net.fromBus e)) *
          (Complex.exp (-(↑(net.delta e + acThetaDiff net pt e + ψ) * Complex.I)) *
            Complex.exp (↑ψ * Complex.I)) := by
        rw [h1, h2, h3]
    _ = ((↑(net.yMag e) * Complex.exp (-(↑(net.delta e + ψ) * Complex.I)) +
            ↑(net.bcLine e / 2) * Complex.exp (-(↑(Real.pi / 2 + ψ) * Complex.I))) *
          ↑(pt.v (net.toBus e) ^ 2) -
          ↑(net.yMag e * pt.v (net.toBus e) * pt.v (net.fromBus e)) *
            Complex.exp (-(↑(net.delta e + acThetaDiff net pt e + ψ) * Complex.I))) *
          Complex.exp (↑ψ * Complex.I) := by
        ring

end RotationMaps

/-! ### Bus-specific rotated AC OPF and exact feasibility equivalence -/

section RotatedACOPF

variable {Bus Gen Line : Type*}

/-- Multi-angle rotation of an `ACOperatingPoint`, rotating each generator `(P_k^g, Q_k^g)` by
`\psi_{\mathrm{bus}(k)}`, each sending flow `(P_{lm}, Q_{lm})` by `\psi_l`, and each receiving
flow `(P_{ml}, Q_{ml})` by `\psi_m` (repairing the source's receiving-end `\psi_l` typo). -/
noncomputable def rotateACPoint (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) : ACOperatingPoint Bus Gen Line where
  pg := fun k ↦ rotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)
  qg := fun k ↦ rotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k)
  v := pt.v
  θ := pt.θ
  pSend := fun e ↦ rotP (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e)
  qSend := fun e ↦ rotQ (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e)
  pRecv := fun e ↦ rotP (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e)
  qRecv := fun e ↦ rotQ (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e)

@[simp, grind =] lemma rotateACPoint_pg (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (k : Gen) :
    (rotateACPoint net ψ pt).pg k = rotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) := rfl
@[simp, grind =] lemma rotateACPoint_qg (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (k : Gen) :
    (rotateACPoint net ψ pt).qg k = rotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) := rfl
@[simp, grind =] lemma rotateACPoint_v (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (rotateACPoint net ψ pt).v i = pt.v i := rfl
@[simp, grind =] lemma rotateACPoint_θ (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (rotateACPoint net ψ pt).θ i = pt.θ i := rfl
@[simp, grind =] lemma rotateACPoint_pSend (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (rotateACPoint net ψ pt).pSend e = rotP (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e) := rfl
@[simp, grind =] lemma rotateACPoint_qSend (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (rotateACPoint net ψ pt).qSend e = rotQ (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e) := rfl
@[simp, grind =] lemma rotateACPoint_pRecv (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (rotateACPoint net ψ pt).pRecv e = rotP (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e) := rfl
@[simp, grind =] lemma rotateACPoint_qRecv (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (rotateACPoint net ψ pt).qRecv e = rotQ (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e) := rfl

/-- Inverse multi-angle rotation mapping a rotated `ACOperatingPoint` back to original AC
coordinates. -/
noncomputable def unrotateACPoint (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) : ACOperatingPoint Bus Gen Line where
  pg := fun k ↦ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)
  qg := fun k ↦ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k)
  v := pt.v
  θ := pt.θ
  pSend := fun e ↦ unrotP (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e)
  qSend := fun e ↦ unrotQ (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e)
  pRecv := fun e ↦ unrotP (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e)
  qRecv := fun e ↦ unrotQ (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e)

@[simp] lemma unrotateACPoint_rotateACPoint (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    unrotateACPoint net ψ (rotateACPoint net ψ pt) = pt := by
  ext <;> simp only [unrotateACPoint, rotateACPoint_pg, rotateACPoint_qg, rotateACPoint_pSend,
    rotateACPoint_qSend, rotateACPoint_pRecv, rotateACPoint_qRecv, unrotP_rot, unrotQ_rot] <;>
    rfl

@[simp] lemma rotateACPoint_unrotateACPoint (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    rotateACPoint net ψ (unrotateACPoint net ψ pt) = pt := by
  ext <;> simp only [rotateACPoint, unrotateACPoint, rotP_unrot, rotQ_unrot]

/-- Repaired multi-angle rotated AC branch power flow equations (`(9a)`–`(9d)` using `\psi_l` at
sending terminal `l` and `\psi_m` at receiving terminal `m`). -/
def IsRotatedACLineFlowEquations (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    let δθ := acThetaDiff net pt e
    pt.pSend e = (net.yMag e * Real.cos (net.delta e + ψ l) -
        (net.bcLine e / 2) * Real.sin (ψ l)) * (pt.v l) ^ 2 -
      net.yMag e * pt.v l * pt.v m * Real.cos (δθ - net.delta e - ψ l) ∧
    pt.qSend e = -(net.yMag e * Real.sin (net.delta e + ψ l) +
        (net.bcLine e / 2) * Real.cos (ψ l)) * (pt.v l) ^ 2 -
      net.yMag e * pt.v l * pt.v m * Real.sin (δθ - net.delta e - ψ l) ∧
    pt.pRecv e = (net.yMag e * Real.cos (net.delta e + ψ m) -
        (net.bcLine e / 2) * Real.sin (ψ m)) * (pt.v m) ^ 2 -
      net.yMag e * pt.v m * pt.v l * Real.cos (δθ + net.delta e + ψ m) ∧
    pt.qRecv e = -(net.yMag e * Real.sin (net.delta e + ψ m) +
        (net.bcLine e / 2) * Real.cos (ψ m)) * (pt.v m) ^ 2 +
      net.yMag e * pt.v m * pt.v l * Real.sin (δθ + net.delta e + ψ m)

/-- Definitional equality for `IsRotatedACLineFlowEquations`. -/
lemma isRotatedACLineFlowEquations_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsRotatedACLineFlowEquations net ψ pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let δθ := acThetaDiff net pt e
        pt.pSend e = (net.yMag e * Real.cos (net.delta e + ψ l) -
            (net.bcLine e / 2) * Real.sin (ψ l)) * (pt.v l) ^ 2 -
          net.yMag e * pt.v l * pt.v m * Real.cos (δθ - net.delta e - ψ l) ∧
        pt.qSend e = -(net.yMag e * Real.sin (net.delta e + ψ l) +
            (net.bcLine e / 2) * Real.cos (ψ l)) * (pt.v l) ^ 2 -
          net.yMag e * pt.v l * pt.v m * Real.sin (δθ - net.delta e - ψ l) ∧
        pt.pRecv e = (net.yMag e * Real.cos (net.delta e + ψ m) -
            (net.bcLine e / 2) * Real.sin (ψ m)) * (pt.v m) ^ 2 -
          net.yMag e * pt.v m * pt.v l * Real.cos (δθ + net.delta e + ψ m) ∧
        pt.qRecv e = -(net.yMag e * Real.sin (net.delta e + ψ m) +
            (net.bcLine e / 2) * Real.cos (ψ m)) * (pt.v m) ^ 2 +
          net.yMag e * pt.v m * pt.v l * Real.sin (δθ + net.delta e + ψ m)) := rfl

/-- Logical equivalence unfolding `IsRotatedACLineFlowEquations`. -/
@[simp, grind =] lemma isRotatedACLineFlowEquations_iff (net : PowerNetwork Bus Gen Line)
    (ψ : Bus → ℝ) (pt : ACOperatingPoint Bus Gen Line) :
    IsRotatedACLineFlowEquations net ψ pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let δθ := acThetaDiff net pt e
        pt.pSend e = (net.yMag e * Real.cos (net.delta e + ψ l) -
            (net.bcLine e / 2) * Real.sin (ψ l)) * (pt.v l) ^ 2 -
          net.yMag e * pt.v l * pt.v m * Real.cos (δθ - net.delta e - ψ l) ∧
        pt.qSend e = -(net.yMag e * Real.sin (net.delta e + ψ l) +
            (net.bcLine e / 2) * Real.cos (ψ l)) * (pt.v l) ^ 2 -
          net.yMag e * pt.v l * pt.v m * Real.sin (δθ - net.delta e - ψ l) ∧
        pt.pRecv e = (net.yMag e * Real.cos (net.delta e + ψ m) -
            (net.bcLine e / 2) * Real.sin (ψ m)) * (pt.v m) ^ 2 -
          net.yMag e * pt.v m * pt.v l * Real.cos (δθ + net.delta e + ψ m) ∧
        pt.qRecv e = -(net.yMag e * Real.sin (net.delta e + ψ m) +
            (net.bcLine e / 2) * Real.cos (ψ m)) * (pt.v m) ^ 2 +
          net.yMag e * pt.v m * pt.v l * Real.sin (δθ + net.delta e + ψ m) :=
  Iff.rfl

section RotatedGenObjective

variable [Fintype Gen]

/-- Quadratic generation cost objective evaluated on unrotated generator powers (`(1a)` via `(7)`,
matching `(10a)`). -/
noncomputable def rotatedACObjective (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) : ℝ :=
  ∑ k : Gen,
    (net.c2 k * (unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)) ^ 2 +
      net.c1 k * unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) + net.c0 k)

/-- Definitional equality for `rotatedACObjective`. -/
lemma rotatedACObjective_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    rotatedACObjective net ψ pt =
      ∑ k : Gen,
        (net.c2 k * (unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)) ^ 2 +
          net.c1 k * unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) + net.c0 k) := rfl

/-- Evaluating `rotatedACObjective` on `rotateACPoint net ψ pt` recovers `acObjective net pt`. -/
@[simp] lemma rotatedACObjective_rotateACPoint (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    rotatedACObjective net ψ (rotateACPoint net ψ pt) = acObjective net pt := by
  simp only [rotatedACObjective_def, acObjective_def, rotateACPoint_pg, rotateACPoint_qg,
    unrotP_rot]

end RotatedGenObjective

section RotatedFiniteAC

variable [DecidableEq Bus] [Fintype Gen] [Fintype Line]

/-- Nodal active and reactive power balance rotated by bus angle `\psi i` (from `(1b)`–`(1c)` and
`(7)`–`(8)`, lifting to `(10b)`–`(10c)`). -/
def IsRotatedACPowerFlowBalance (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) : Prop :=
  ∀ i : Bus,
    busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
      (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * (pt.v i) ^ 2 +
        busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
    busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
      -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * (pt.v i) ^ 2 +
        busSendSum net pt.qSend i + busRecvSum net pt.qRecv i

/-- Definitional equality for `IsRotatedACPowerFlowBalance`. -/
lemma isRotatedACPowerFlowBalance_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsRotatedACPowerFlowBalance net ψ pt =
      (∀ i : Bus,
        busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
          (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * (pt.v i) ^ 2 +
            busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
          -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * (pt.v i) ^ 2 +
            busSendSum net pt.qSend i + busRecvSum net pt.qRecv i) := rfl

/-- Logical equivalence unfolding `IsRotatedACPowerFlowBalance`. -/
@[simp, grind =] lemma isRotatedACPowerFlowBalance_iff (net : PowerNetwork Bus Gen Line)
    (ψ : Bus → ℝ) (pt : ACOperatingPoint Bus Gen Line) :
    IsRotatedACPowerFlowBalance net ψ pt ↔
      ∀ i : Bus,
        busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
          (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * (pt.v i) ^ 2 +
            busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
          -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * (pt.v i) ^ 2 +
            busSendSum net pt.qSend i + busRecvSum net pt.qRecv i :=
  Iff.rfl

/-- Full repaired multi-angle rotated AC OPF feasibility predicate (`(7)`–`(9)`). -/
def IsRotatedACOPFFeasible (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) : Prop :=
  IsRotatedACPowerFlowBalance net ψ pt ∧
  (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
  (∀ k : Gen,
    net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
    unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
    net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
    unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
  (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
  (∀ e : Line, net.thetaMin e ≤ acThetaDiff net pt e ∧ acThetaDiff net pt e ≤ net.thetaMax e) ∧
  IsRotatedACLineFlowEquations net ψ pt ∧
  (∀ e : Line, (pt.pSend e) ^ 2 + (pt.qSend e) ^ 2 ≤ (net.sMax e) ^ 2 ∧
    (pt.pRecv e) ^ 2 + (pt.qRecv e) ^ 2 ≤ (net.sMax e) ^ 2)

/-- Definitional equality for `IsRotatedACOPFFeasible`. -/
lemma isRotatedACOPFFeasible_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsRotatedACOPFFeasible net ψ pt =
      (IsRotatedACPowerFlowBalance net ψ pt ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen,
        net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
        net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ acThetaDiff net pt e ∧
        acThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsRotatedACLineFlowEquations net ψ pt ∧
      (∀ e : Line, (pt.pSend e) ^ 2 + (pt.qSend e) ^ 2 ≤ (net.sMax e) ^ 2 ∧
        (pt.pRecv e) ^ 2 + (pt.qRecv e) ^ 2 ≤ (net.sMax e) ^ 2)) := rfl

/-- Logical equivalence unfolding `IsRotatedACOPFFeasible`. -/
@[simp, grind =] lemma isRotatedACOPFFeasible_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsRotatedACOPFFeasible net ψ pt ↔
      IsRotatedACPowerFlowBalance net ψ pt ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen,
        net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
        net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ acThetaDiff net pt e ∧
        acThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsRotatedACLineFlowEquations net ψ pt ∧
      (∀ e : Line, (pt.pSend e) ^ 2 + (pt.qSend e) ^ 2 ≤ (net.sMax e) ^ 2 ∧
        (pt.pRecv e) ^ 2 + (pt.qRecv e) ^ 2 ≤ (net.sMax e) ^ 2) :=
  Iff.rfl

end RotatedFiniteAC

private lemma rot_busGenSum_eq [DecidableEq Bus] [Fintype Gen]
    (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    busGenSum net (rotateACPoint net ψ pt).pg i =
      Real.cos (ψ i) * busGenSum net pt.pg i + Real.sin (ψ i) * busGenSum net pt.qg i ∧
    busGenSum net (rotateACPoint net ψ pt).qg i =
      -Real.sin (ψ i) * busGenSum net pt.pg i + Real.cos (ψ i) * busGenSum net pt.qg i := by
  simp only [busGenSum_def, rotateACPoint_pg, rotateACPoint_qg, rotP_apply, rotQ_apply]
  have hp : ∀ k ∈ Finset.univ.filter (fun k ↦ net.genBus k = i),
      Real.cos (ψ (net.genBus k)) * pt.pg k + Real.sin (ψ (net.genBus k)) * pt.qg k =
        Real.cos (ψ i) * pt.pg k + Real.sin (ψ i) * pt.qg k := by
    intro k hk; rw [(Finset.mem_filter.mp hk).2]
  have hq : ∀ k ∈ Finset.univ.filter (fun k ↦ net.genBus k = i),
      -Real.sin (ψ (net.genBus k)) * pt.pg k + Real.cos (ψ (net.genBus k)) * pt.qg k =
        -Real.sin (ψ i) * pt.pg k + Real.cos (ψ i) * pt.qg k := by
    intro k hk; rw [(Finset.mem_filter.mp hk).2]
  constructor
  · rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · rw [Finset.sum_congr rfl hq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma rot_busSendRecvSum_eq [DecidableEq Bus] [Fintype Line]
    (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (busSendSum net (rotateACPoint net ψ pt).pSend i =
      Real.cos (ψ i) * busSendSum net pt.pSend i + Real.sin (ψ i) * busSendSum net pt.qSend i ∧
    busSendSum net (rotateACPoint net ψ pt).qSend i =
      -Real.sin (ψ i) * busSendSum net pt.pSend i + Real.cos (ψ i) * busSendSum net pt.qSend i) ∧
    (busRecvSum net (rotateACPoint net ψ pt).pRecv i =
      Real.cos (ψ i) * busRecvSum net pt.pRecv i + Real.sin (ψ i) * busRecvSum net pt.qRecv i ∧
    busRecvSum net (rotateACPoint net ψ pt).qRecv i =
      -Real.sin (ψ i) * busRecvSum net pt.pRecv i +
        Real.cos (ψ i) * busRecvSum net pt.qRecv i) := by
  simp only [busSendSum_def, busRecvSum_def, rotateACPoint_pSend, rotateACPoint_qSend,
    rotateACPoint_pRecv, rotateACPoint_qRecv, rotP_apply, rotQ_apply]
  have hsP : ∀ e ∈ Finset.univ.filter (fun e ↦ net.fromBus e = i),
      Real.cos (ψ (net.fromBus e)) * pt.pSend e + Real.sin (ψ (net.fromBus e)) * pt.qSend e =
        Real.cos (ψ i) * pt.pSend e + Real.sin (ψ i) * pt.qSend e := by
    intro e he; rw [(Finset.mem_filter.mp he).2]
  have hsQ : ∀ e ∈ Finset.univ.filter (fun e ↦ net.fromBus e = i),
      -Real.sin (ψ (net.fromBus e)) * pt.pSend e + Real.cos (ψ (net.fromBus e)) * pt.qSend e =
        -Real.sin (ψ i) * pt.pSend e + Real.cos (ψ i) * pt.qSend e := by
    intro e he; rw [(Finset.mem_filter.mp he).2]
  have hrP : ∀ e ∈ Finset.univ.filter (fun e ↦ net.toBus e = i),
      Real.cos (ψ (net.toBus e)) * pt.pRecv e + Real.sin (ψ (net.toBus e)) * pt.qRecv e =
        Real.cos (ψ i) * pt.pRecv e + Real.sin (ψ i) * pt.qRecv e := by
    intro e he; rw [(Finset.mem_filter.mp he).2]
  have hrQ : ∀ e ∈ Finset.univ.filter (fun e ↦ net.toBus e = i),
      -Real.sin (ψ (net.toBus e)) * pt.pRecv e + Real.cos (ψ (net.toBus e)) * pt.qRecv e =
        -Real.sin (ψ i) * pt.pRecv e + Real.cos (ψ i) * pt.qRecv e := by
    intro e he; rw [(Finset.mem_filter.mp he).2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Finset.sum_congr rfl hsP, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · rw [Finset.sum_congr rfl hsQ, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · rw [Finset.sum_congr rfl hrP, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · rw [Finset.sum_congr rfl hrQ, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Branchwise equivalence between rotated and unrotated AC power flow equations. -/
theorem isRotatedACLineFlowEquations_rotateACPoint_iff
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsRotatedACLineFlowEquations net ψ (rotateACPoint net ψ pt) ↔
      IsACLineFlowEquations net pt := by
  rw [isRotatedACLineFlowEquations_iff, isACLineFlowEquations_iff]
  refine forall_congr' fun e ↦ ?_
  dsimp only
  set l := net.fromBus e
  set m := net.toBus e
  set δθ := acThetaDiff net pt e
  have hθ_eq : acThetaDiff net (rotateACPoint net ψ pt) e = δθ := rfl
  have hδ : pt.θ l - pt.θ m = δθ := rfl
  have hp := polar_pSend_eq hwf (pt.v l) (pt.v m) (pt.θ l) (pt.θ m) e
  have hq := polar_qSend_eq hwf (pt.v l) (pt.v m) (pt.θ l) (pt.θ m) e
  have hpR := polar_pRecv_eq hwf (pt.v l) (pt.v m) (pt.θ l) (pt.θ m) e
  have hqR := polar_qRecv_eq hwf (pt.v l) (pt.v m) (pt.θ l) (pt.θ m) e
  rw [hδ] at hp hq hpR hqR
  have hrotS_P :
      rotP (ψ l)
          (net.yMag e * Real.cos (net.delta e) * pt.v l ^ 2 -
            net.yMag e * pt.v l * pt.v m * Real.cos (δθ - net.delta e))
          (-(net.yMag e * Real.sin (net.delta e) + net.bcLine e / 2) * pt.v l ^ 2 -
            net.yMag e * pt.v l * pt.v m * Real.sin (δθ - net.delta e)) =
        (net.yMag e * Real.cos (net.delta e + ψ l) - (net.bcLine e / 2) * Real.sin (ψ l)) *
            pt.v l ^ 2 -
          net.yMag e * pt.v l * pt.v m * Real.cos (δθ - net.delta e - ψ l) := by
    rw [rotP_apply, Real.cos_add (net.delta e) (ψ l), Real.cos_sub (δθ - net.delta e) (ψ l)]; ring
  have hrotS_Q :
      rotQ (ψ l)
          (net.yMag e * Real.cos (net.delta e) * pt.v l ^ 2 -
            net.yMag e * pt.v l * pt.v m * Real.cos (δθ - net.delta e))
          (-(net.yMag e * Real.sin (net.delta e) + net.bcLine e / 2) * pt.v l ^ 2 -
            net.yMag e * pt.v l * pt.v m * Real.sin (δθ - net.delta e)) =
        -(net.yMag e * Real.sin (net.delta e + ψ l) + (net.bcLine e / 2) * Real.cos (ψ l)) *
            pt.v l ^ 2 -
          net.yMag e * pt.v l * pt.v m * Real.sin (δθ - net.delta e - ψ l) := by
    rw [rotQ_apply, Real.sin_add (net.delta e) (ψ l), Real.sin_sub (δθ - net.delta e) (ψ l)]; ring
  have hrotR_P :
      rotP (ψ m)
          (net.yMag e * Real.cos (net.delta e) * pt.v m ^ 2 -
            net.yMag e * pt.v m * pt.v l * Real.cos (δθ + net.delta e))
          (-(net.yMag e * Real.sin (net.delta e) + net.bcLine e / 2) * pt.v m ^ 2 +
            net.yMag e * pt.v m * pt.v l * Real.sin (δθ + net.delta e)) =
        (net.yMag e * Real.cos (net.delta e + ψ m) - (net.bcLine e / 2) * Real.sin (ψ m)) *
            pt.v m ^ 2 -
          net.yMag e * pt.v m * pt.v l * Real.cos (δθ + net.delta e + ψ m) := by
    rw [rotP_apply, Real.cos_add (net.delta e) (ψ m), Real.cos_add (δθ + net.delta e) (ψ m)]; ring
  have hrotR_Q :
      rotQ (ψ m)
          (net.yMag e * Real.cos (net.delta e) * pt.v m ^ 2 -
            net.yMag e * pt.v m * pt.v l * Real.cos (δθ + net.delta e))
          (-(net.yMag e * Real.sin (net.delta e) + net.bcLine e / 2) * pt.v m ^ 2 +
            net.yMag e * pt.v m * pt.v l * Real.sin (δθ + net.delta e)) =
        -(net.yMag e * Real.sin (net.delta e + ψ m) + (net.bcLine e / 2) * Real.cos (ψ m)) *
            pt.v m ^ 2 +
          net.yMag e * pt.v m * pt.v l * Real.sin (δθ + net.delta e + ψ m) := by
    rw [rotQ_apply, Real.sin_add (net.delta e) (ψ m), Real.sin_add (δθ + net.delta e) (ψ m)]; ring
  simp only [rotateACPoint_pSend, rotateACPoint_qSend, rotateACPoint_pRecv, rotateACPoint_qRecv,
    rotateACPoint_v, hθ_eq]
  rw [hp, hq, hpR, hqR, ← hrotS_P, ← hrotS_Q, ← hrotR_P, ← hrotR_Q]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hpS := congrArg₂ (unrotP (ψ l)) h1 h2
    have hqS := congrArg₂ (unrotQ (ψ l)) h1 h2
    have hpR' := congrArg₂ (unrotP (ψ m)) h3 h4
    have hqR' := congrArg₂ (unrotQ (ψ m)) h3 h4
    simp only [l, m, unrotP_rot, unrotQ_rot] at hpS hqS hpR' hqR'
    exact ⟨hpS, hqS, hpR', hqR'⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨congrArg₂ (rotP (ψ l)) h1 h2, congrArg₂ (rotQ (ψ l)) h1 h2,
      congrArg₂ (rotP (ψ m)) h3 h4, congrArg₂ (rotQ (ψ m)) h3 h4⟩

/-- **Exact equivalence of rotated AC OPF**: under `net.IsWellFormed`, a point `pt` is AC OPF
feasible if and only if its bus-specific rotation `rotateACPoint net ψ pt` is rotated AC OPF
feasible (for any assignment of bus rotation angles `ψ : Bus → ℝ`). -/
theorem isRotatedACOPFFeasible_rotateACPoint_iff [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsRotatedACOPFFeasible net ψ (rotateACPoint net ψ pt) ↔ IsACOPFFeasible net pt := by
  rw [isRotatedACOPFFeasible_iff, isACOPFFeasible_iff,
    isRotatedACLineFlowEquations_rotateACPoint_iff hwf]
  have hbal_iff : IsRotatedACPowerFlowBalance net ψ (rotateACPoint net ψ pt) ↔
      IsACPowerFlowBalance net pt := by
    rw [isRotatedACPowerFlowBalance_iff, isACPowerFlowBalance_iff]
    refine forall_congr' fun i ↦ ?_
    obtain ⟨hgenP, hgenQ⟩ := rot_busGenSum_eq net ψ pt i
    obtain ⟨⟨hsendP, hsendQ⟩, ⟨hrecvP, hrecvQ⟩⟩ := rot_busSendRecvSum_eq net ψ pt i
    rw [hgenP, hgenQ, hsendP, hsendQ, hrecvP, hrecvQ, rotateACPoint_v, rotP_apply, rotQ_apply]
    constructor
    · rintro ⟨hP, hQ⟩
      have hcos := Real.cos_sq_add_sin_sq (ψ i)
      constructor
      · linear_combination Real.cos (ψ i) * hP - Real.sin (ψ i) * hQ -
          (busGenSum net pt.pg i - net.pd i - net.gSh i * pt.v i ^ 2 -
            busSendSum net pt.pSend i - busRecvSum net pt.pRecv i) * hcos
      · linear_combination Real.sin (ψ i) * hP + Real.cos (ψ i) * hQ -
          (busGenSum net pt.qg i - net.qd i + net.bSh i * pt.v i ^ 2 -
            busSendSum net pt.qSend i - busRecvSum net pt.qRecv i) * hcos
    · rintro ⟨hP, hQ⟩
      constructor
      · linear_combination Real.cos (ψ i) * hP + Real.sin (ψ i) * hQ
      · linear_combination -Real.sin (ψ i) * hP + Real.cos (ψ i) * hQ
  have hgen_iff :
      (∀ k : Gen,
        net.pgMin k ≤ unrotP (ψ (net.genBus k)) ((rotateACPoint net ψ pt).pg k)
            ((rotateACPoint net ψ pt).qg k) ∧
        unrotP (ψ (net.genBus k)) ((rotateACPoint net ψ pt).pg k)
            ((rotateACPoint net ψ pt).qg k) ≤ net.pgMax k ∧
        net.qgMin k ≤ unrotQ (ψ (net.genBus k)) ((rotateACPoint net ψ pt).pg k)
            ((rotateACPoint net ψ pt).qg k) ∧
        unrotQ (ψ (net.genBus k)) ((rotateACPoint net ψ pt).pg k)
            ((rotateACPoint net ψ pt).qg k) ≤ net.qgMax k) ↔
      (∀ k : Gen, net.pgMin k ≤ pt.pg k ∧ pt.pg k ≤ net.pgMax k ∧
        net.qgMin k ≤ pt.qg k ∧ pt.qg k ≤ net.qgMax k) := by
    simp only [rotateACPoint_pg, rotateACPoint_qg, unrotP_rot, unrotQ_rot]
  have hthm_iff :
      (∀ e : Line,
        (rotateACPoint net ψ pt).pSend e ^ 2 + (rotateACPoint net ψ pt).qSend e ^ 2 ≤
          net.sMax e ^ 2 ∧
        (rotateACPoint net ψ pt).pRecv e ^ 2 + (rotateACPoint net ψ pt).qRecv e ^ 2 ≤
          net.sMax e ^ 2) ↔
      (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
        pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) := by
    simp only [rotateACPoint_pSend, rotateACPoint_qSend, rotateACPoint_pRecv, rotateACPoint_qRecv,
      rotP_sq_add_rotQ_sq]
  simp only [hbal_iff, rotateACPoint_θ, hgen_iff, rotateACPoint_v, acThetaDiff_apply, hthm_iff]

private lemma cos_sin_linear_identities_for_current (net : PowerNetwork Bus Gen Line)
    (ψ : Bus → ℝ) (e : Line) (x : ℝ) :
    let l := net.fromBus e
    let δ := net.delta e
    let ψL := ψ l
    let cT := Real.cos (x - δ - ψL)
    let sT := Real.sin (x - δ - ψL)
    (-2 * net.yMag e ^ 2 * Real.cos (δ + ψL) + net.yMag e * net.bcLine e * Real.sin ψL) * cT +
      (2 * net.yMag e ^ 2 * Real.sin (δ + ψL) + net.yMag e * net.bcLine e * Real.cos ψL) * sT =
      -2 * net.yMag e ^ 2 * Real.cos x +
        net.bcLine e * (net.yMag e * Real.sin (x - δ)) := by
  dsimp only
  set δ := net.delta e
  set ψL := ψ (net.fromBus e)
  have h1 : Real.cos (δ + ψL) * Real.cos (x - δ - ψL) -
      Real.sin (δ + ψL) * Real.sin (x - δ - ψL) = Real.cos x := by
    rw [← Real.cos_add]
    congr 1
    ring
  have h2 : Real.sin ψL * Real.cos (x - δ - ψL) + Real.cos ψL * Real.sin (x - δ - ψL) =
      Real.sin (x - δ) := by
    rw [← Real.sin_add]
    congr 1
    ring
  linear_combination (-2 * net.yMag e ^ 2) * h1 + (net.yMag e * net.bcLine e) * h2

/-- **Exact rotated sending-end current-squared identity (`(10n)`–`(10o)` exactness)**: at every
rotated AC branch flow solution, `\tilde{P}_{lm}^2 + \tilde{Q}_{lm}^2 = V_l^2 \tilde{\ell}_{lm}`.
-/
theorem rotated_ac_current_sq_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    {ψ : Bus → ℝ} {pt : ACOperatingPoint Bus Gen Line}
    (hflow : IsRotatedACLineFlowEquations net ψ pt) (e : Line) :
    let l := net.fromBus e
    let m := net.toBus e
    let vL := pt.v l
    let vM := pt.v m
    let cT := vL * vM * Real.cos (acThetaDiff net pt e - net.delta e - ψ l)
    let sT := vL * vM * Real.sin (acThetaDiff net pt e - net.delta e - ψ l)
    let ellT :=
      (net.bcLine e ^ 2 / 4 + net.yMag e ^ 2 -
        net.yMag e * net.bcLine e * Real.cos (net.delta e + ψ l) * Real.sin (ψ l) +
        net.yMag e * net.bcLine e * Real.sin (net.delta e + ψ l) * Real.cos (ψ l)) * vL ^ 2 +
      net.yMag e ^ 2 * vM ^ 2 +
      (-2 * net.yMag e ^ 2 * Real.cos (net.delta e + ψ l) +
        net.yMag e * net.bcLine e * Real.sin (ψ l)) * cT +
      (2 * net.yMag e ^ 2 * Real.sin (net.delta e + ψ l) +
        net.yMag e * net.bcLine e * Real.cos (ψ l)) * sT
    pt.pSend e ^ 2 + pt.qSend e ^ 2 = vL ^ 2 * ellT := by
  dsimp only
  set l := net.fromBus e
  set m := net.toBus e
  set δθ := acThetaDiff net pt e
  set ptOrig := unrotateACPoint net ψ pt
  have hflow_orig : IsACLineFlowEquations net ptOrig := by
    rw [← isRotatedACLineFlowEquations_rotateACPoint_iff hwf ψ ptOrig,
      rotateACPoint_unrotateACPoint]
    exact hflow
  have hsq_eq : pt.pSend e ^ 2 + pt.qSend e ^ 2 =
      ptOrig.pSend e ^ 2 + ptOrig.qSend e ^ 2 := by
    simp only [ptOrig, unrotateACPoint, unrotP_sq_add_unrotQ_sq]
  have hid_orig := ac_current_sq_eq hwf hflow_orig e
  dsimp only at hid_orig
  have hptOrig_v : ∀ i, ptOrig.v i = pt.v i := fun _ ↦ rfl
  have hptOrig_θ : acThetaDiff net ptOrig e = δθ := rfl
  have hqSend_orig : ptOrig.qSend e =
      -(net.yMag e * Real.sin (net.delta e) + net.bcLine e / 2) * pt.v l ^ 2 -
        net.yMag e * pt.v l * pt.v m * Real.sin (δθ - net.delta e) := by
    have hq_polar := polar_qSend_eq hwf (pt.v l) (pt.v m) (pt.θ l) (pt.θ m) e
    rw [show pt.θ l - pt.θ m = δθ from rfl] at hq_polar
    rw [(hflow_orig e).2.1, hptOrig_θ, hptOrig_v, hptOrig_v, hq_polar]
  rw [hsq_eq, hid_orig, hptOrig_v, hptOrig_v, hptOrig_θ, hqSend_orig]
  have hsin_diff : Real.sin (net.delta e + ψ l) * Real.cos (ψ l) -
      Real.cos (net.delta e + ψ l) * Real.sin (ψ l) = Real.sin (net.delta e) := by
    rw [← Real.sin_sub]
    congr 1
    ring
  have htrig := cos_sin_linear_identities_for_current net ψ e δθ
  dsimp only at htrig
  have htrig_mul := congrArg (fun z ↦ pt.v l * pt.v m * z) htrig.symm
  rw [← hsin_diff]
  linear_combination pt.v l ^ 2 * htrig_mul

/-- Non-vacuity witness for bus-specific rotated AC OPF on `exampleTwoBusInductiveNetwork`
with distinct bus rotation angles `\psi_0 = \pi / 2` and `\psi_1 = \pi / 6`. -/
theorem exampleTwoBusRotatedAC_feasible :
    let ψ : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.pi / 2 else Real.pi / 6
    let ptRot := rotateACPoint exampleTwoBusInductiveNetwork ψ exampleTwoBusACPoint
    IsRotatedACOPFFeasible exampleTwoBusInductiveNetwork ψ ptRot ∧
    rotatedACObjective exampleTwoBusInductiveNetwork ψ ptRot =
      acObjective exampleTwoBusInductiveNetwork exampleTwoBusACPoint :=
  ⟨(isRotatedACOPFFeasible_rotateACPoint_iff exampleTwoBusInductiveNetwork_isWellFormed
      (fun i ↦ if i = 0 then Real.pi / 2 else Real.pi / 6) exampleTwoBusACPoint).2
    exampleTwoBusACPoint_isACOPFFeasible,
   rotatedACObjective_rotateACPoint exampleTwoBusInductiveNetwork _ exampleTwoBusACPoint⟩

end RotatedACOPF

end Papers.arxiv_2310_14463
