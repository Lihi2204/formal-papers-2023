module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Wong, "Edge modes, extended TQFT,
   and measurement based quantum computation", arXiv:2312.00605 (v1),
   https://arxiv.org/abs/2312.00605v1, DOI: https://doi.org/10.1007/JHEP06(2025)205. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00605.LocalClusterGates
public import Papers.arxiv_2312_00605.OpenClosedMPS
public import Papers.arxiv_2312_00605.QubitClusterCircuit
public import Papers.arxiv_2312_00605.TuraevAlgebra

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Appendix A: Superdense Coding and Closed-Loop Teleportation on 6 Qubits

Formalization of Appendix A (`superdense` / `sec:telecircle`) of Gabriel Wong's *"Edge modes,
extended TQFT, and measurement based quantum computation"* (`arXiv:2312.00605v1`) under standard
Lean axioms:
1. **Superdense coding (`main.tex:1487–1495`, Fig. `superdense1.pdf`)**:
   - Alice's wire-1 encoding `aliceEncodeOp` and full two-qubit circuit `superdenseCircuit`,
     proving `aliceEncodeOp_bellKet200`, `superdenseCircuit_xPlusPlus`, and deterministic recovery
     `superdense_bornProb_eq_one`, `superdense_deterministic_decode`, and
     `superdense_bornProb_hadamard_eq`.
2. **Closed-loop teleportation on 6 qubits (`main.tex:1496–1525`, Figs. `IDloopcirc.pdf`,
   `loopcircuit2.pdf`, Eq. 1516–1524)**:
   - Wire-1 embedding `wire1Op`, matrix action `wire1MatrixOp`, single-qubit Pauli operators
     `pauliGate`, `bellKet2_eq_bellKet`, and the general Bell-trace formula
     `inner_bellKet2_wire1MatrixOp` / `inner_bellKet2_wire1Op`.
   - Exact equivalence between the 6-qubit (`N = 3`) cluster-ring amplitude `clusterRingState 3`
     and the closed-loop teleportation amplitude (`clusterRingState_three_eq_bellLoop`),
     nonvanishing parity rule (`bellLoop_ne_zero_iff`, Eq. 1516), gate synthesis
     (`mpsGateOp_comp_of_xor`, Eq. 1520), and the twisted holonomy law
     (`loop_twisted_holonomy_eq`, `loop_twisted_holonomy_left_eq`, `loop_twisted_gate_eq`,
     Eq. 1524).
-/

public section

namespace Papers.arxiv_2312_00605

open scoped InnerProductSpace Matrix
open QuantumInformation TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

/-! ### 1. Superdense Coding Protocol (Fig. `superdense1.pdf`) -/

section SuperdenseCoding

/-- Alice's local encoding gate $V_g = X_1^{g_1} Z_1^{g_2}$ on wire `1` of a two-qubit Bell
pair (`superdense1.pdf`). -/
def aliceEncodeOp (g : KleinFour) : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
  (if g.toAdd.1 = 1 then pauliXOp 1 else LinearMap.id) ∘ₗ
    (if g.toAdd.2 = 1 then pauliZOp 1 else LinearMap.id)

theorem aliceEncodeOp_def (g : KleinFour) :
    aliceEncodeOp g = (if g.toAdd.1 = 1 then pauliXOp 1 else LinearMap.id) ∘ₗ
      (if g.toAdd.2 = 1 then pauliZOp 1 else LinearMap.id) := by rfl

@[simp] theorem aliceEncodeOp_apply (g : KleinFour) (ψ : QubitSpace 2) :
    aliceEncodeOp g ψ =
      (if g.toAdd.1 = 1 then pauliXOp 1 else LinearMap.id)
        ((if g.toAdd.2 = 1 then pauliZOp 1 else LinearMap.id) ψ) := by rfl

@[simp] theorem aliceEncodeOp_one : aliceEncodeOp 1 = LinearMap.id := by
  simp [aliceEncodeOp_def]

/-- Two-qubit superdense coding circuit from $|+\rangle_0 \otimes |+\rangle_1$ through
Alice's encoding $V_g$ and Bob's Bell-basis unentangling step (`superdense1.pdf`). -/
noncomputable def superdenseCircuit (g : KleinFour) : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
  cphaseOp 0 1 ∘ₗ hadamardOp 0 ∘ₗ aliceEncodeOp g ∘ₗ hadamardOp 0 ∘ₗ cphaseOp 0 1

theorem superdenseCircuit_def (g : KleinFour) :
    superdenseCircuit g =
      cphaseOp 0 1 ∘ₗ hadamardOp 0 ∘ₗ aliceEncodeOp g ∘ₗ hadamardOp 0 ∘ₗ cphaseOp 0 1 := by
  rfl

@[simp] theorem superdenseCircuit_apply (g : KleinFour) (ψ : QubitSpace 2) :
    superdenseCircuit g ψ =
      cphaseOp 0 1 (hadamardOp 0 (aliceEncodeOp g (hadamardOp 0 (cphaseOp 0 1 ψ)))) := by
  rfl

private lemma pauliZOp_one_bellKet200 :
    pauliZOp 1 (bellKet2 (false, false)) = pauliZOp 0 (bellKet2 (false, false)) := by
  ext z
  have hz : z = ![z 0, z 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hz, bellKet2_false_false]
  cases z 0 <;> cases z 1 <;> simp [ket_apply]

private lemma pauliXOp_one_bellKet200 :
    pauliXOp 1 (bellKet2 (false, false)) = pauliXOp 0 (bellKet2 (false, false)) := by
  ext z
  have hz : z = ![z 0, z 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hz, bellKet2_false_false]
  cases z 0 <;> cases z 1 <;>
    simp [ket_apply, bitFlip_apply, funext_iff, Fin.forall_fin_two]

private lemma pauliXOp_one_pauliZOp_zero_bellKet200 :
    pauliXOp 1 (pauliZOp 0 (bellKet2 (false, false))) =
      -(pauliXOp 0 (pauliZOp 0 (bellKet2 (false, false)))) := by
  have hanti : pauliZOp (0 : Fin 2) ∘ₗ pauliXOp (0 : Fin 2) =
      -(pauliXOp (0 : Fin 2) ∘ₗ pauliZOp (0 : Fin 2)) := by
    calc pauliZOp (0 : Fin 2) ∘ₗ pauliXOp (0 : Fin 2)
        = -(-(pauliZOp 0 ∘ₗ pauliXOp 0)) := (neg_neg _).symm
      _ = -(pauliXOp 0 ∘ₗ pauliZOp 0) := by rw [pauliX_comp_pauliZ_same 0]
  rw [← LinearMap.comp_apply (pauliXOp 1) (pauliZOp 0),
    ← pauliZ_comp_pauliX_of_ne (by decide : (0 : Fin 2) ≠ 1),
    LinearMap.comp_apply, pauliXOp_one_bellKet200,
    ← LinearMap.comp_apply (pauliZOp 0) (pauliXOp 0), hanti, LinearMap.neg_apply,
    LinearMap.comp_apply]

theorem aliceEncodeOp_bellKet200 (g : KleinFour) :
    aliceEncodeOp g (bellKet2 (false, false)) =
      (kleinFourCocycle ℂ g g : ℂ) •
        bellKet2 (decide (g.toAdd.2 = 1), decide (g.toAdd.1 = 1)) := by
  induction g using kleinFour_cases
  · simp [aliceEncodeOp_def, kleinFourCocycle_def]
  · conv_rhs => rw [bellKet2_def]
    simp [aliceEncodeOp_def, kleinFourCocycle_def, pauliXOp_one_bellKet200]
  · conv_rhs => rw [bellKet2_def]
    simp [aliceEncodeOp_def, kleinFourCocycle_def, pauliZOp_one_bellKet200]
  · conv_rhs => rw [bellKet2_def]
    simp [aliceEncodeOp_def, kleinFourCocycle_def, pauliZOp_one_bellKet200,
      pauliXOp_one_pauliZOp_zero_bellKet200]

theorem superdenseCircuit_xPlusPlus (g : KleinFour) :
    superdenseCircuit g (xBasisKet ![false, false]) =
      (kleinFourCocycle ℂ g g : ℂ) •
        xBasisKet ![decide (g.toAdd.1 = 1), decide (g.toAdd.2 = 1)] := by
  rw [superdenseCircuit_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, bellPrep_eq, aliceEncodeOp_bellKet200,
    map_smul, map_smul, ← LinearMap.comp_apply (cphaseOp 0 1) (hadamardOp 0), bellMeas_eq]

private lemma kleinFourCocycle_self_norm_sq (g : KleinFour) :
    ‖(kleinFourCocycle ℂ g g : ℂ)‖ ^ 2 = 1 := by
  rw [kleinFourCocycle_def]
  split_ifs <;> simp

theorem superdense_deterministic_decode (g : KleinFour) (s₁ s₂ : Bool) :
    ‖⟪xBasisKet ![s₁, s₂], superdenseCircuit g (xBasisKet ![false, false])⟫_ℂ‖ ^ 2 =
      if s₁ = decide (g.toAdd.1 = 1) ∧ s₂ = decide (g.toAdd.2 = 1) then 1 else 0 := by
  rw [superdenseCircuit_xPlusPlus, inner_smul_right, xBasisKet_orthonormal]
  have hvec : (![s₁, s₂] = ![decide (g.toAdd.1 = 1), decide (g.toAdd.2 = 1)]) ↔
      (s₁ = decide (g.toAdd.1 = 1) ∧ s₂ = decide (g.toAdd.2 = 1)) := by
    constructor
    · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> simp [h1, h2]
  simp_rw [hvec]
  split_ifs with h
  · simp [kleinFourCocycle_self_norm_sq]
  · simp

theorem superdense_bornProb_eq_one (g : KleinFour) :
    ‖⟪xBasisKet ![decide (g.toAdd.1 = 1), decide (g.toAdd.2 = 1)],
        superdenseCircuit g (xBasisKet ![false, false])⟫_ℂ‖ ^ 2 = 1 := by
  rw [superdense_deterministic_decode]
  simp

theorem superdense_recover_bits {g : KleinFour} {s₁ s₂ : Bool}
    (hne : ⟪xBasisKet ![s₁, s₂], superdenseCircuit g (xBasisKet ![false, false])⟫_ℂ ≠ 0) :
    Multiplicative.ofAdd (boolToZMod2 s₁, boolToZMod2 s₂) = g := by
  have hprob :
      ‖⟪xBasisKet ![s₁, s₂], superdenseCircuit g (xBasisKet ![false, false])⟫_ℂ‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  rw [superdense_deterministic_decode] at hprob
  have hs : s₁ = decide (g.toAdd.1 = 1) ∧ s₂ = decide (g.toAdd.2 = 1) := by
    by_contra hc
    exact hprob (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
  rcases hs with ⟨rfl, rfl⟩
  induction g using kleinFour_cases <;> simp

private lemma hadamard_both_xBasisKet (a b : Bool) :
    hadamardOp 0 (hadamardOp 1 (xBasisKet ![a, b])) = ket ![a, b] := by
  apply PiLp.ext; intro z
  have hz : z = ![z 0, z 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hz]
  simp only [hadamardOp_apply, pauliXOp_apply, pauliZOp_apply, xBasisKet_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, Fin.prod_univ_two, ket_apply, bitFlip_apply]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_inv]
    exact ofReal_sqrt_two_inv_sq.trans (by norm_num)
  cases a <;> cases b <;> cases z 0 <;> cases z 1 <;>
    simp [funext_iff, Fin.forall_fin_two] <;>
    ring_nf <;> simp [hsq]

theorem superdense_bornProb_hadamard_eq (g : KleinFour) (s₁ s₂ : Bool) :
    bornProb ((hadamardOp 0 ∘ₗ hadamardOp 1)
        (superdenseCircuit g (xBasisKet ![false, false]))) ![s₁, s₂] =
      if s₁ = decide (g.toAdd.1 = 1) ∧ s₂ = decide (g.toAdd.2 = 1) then 1 else 0 := by
  rw [LinearMap.comp_apply, superdenseCircuit_xPlusPlus, map_smul, map_smul,
    hadamard_both_xBasisKet, bornProb_apply, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    kleinFourCocycle_self_norm_sq, one_mul, ← bornProb_apply, bornProb_ket]
  have hvec : (![s₁, s₂] = ![decide (g.toAdd.1 = 1), decide (g.toAdd.2 = 1)]) ↔
      (s₁ = decide (g.toAdd.1 = 1) ∧ s₂ = decide (g.toAdd.2 = 1)) := by
    constructor
    · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> simp [h1, h2]
  simp_rw [hvec]

end SuperdenseCoding

/-! ### 2. Closed-Loop Teleportation on 6 Qubits (Eq. 1516–1524) -/

section ClosedLoopTeleportation

theorem bellKet2_eq_bellKet (s₁ s₂ : Bool) : bellKet2 (s₁, s₂) = bellKet s₁ s₂ := by
  have h00 : bellKet2 (false, false) = bellKet00 := by
    rw [bellKet2_false_false, bellKet00_def, Complex.ofReal_inv]
  rw [bellKet2_def, bellKet_def, h00]

/-- Single-qubit Pauli gate $V_g = X^{g_1} Z^{g_2}$ acting on `QubitSpace 1`. -/
def pauliGate (g : KleinFour) : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
  (if g.toAdd.1 = 1 then pauliXOp 0 else LinearMap.id) ∘ₗ
    (if g.toAdd.2 = 1 then pauliZOp 0 else LinearMap.id)

theorem pauliGate_def (g : KleinFour) :
    pauliGate g = (if g.toAdd.1 = 1 then pauliXOp 0 else LinearMap.id) ∘ₗ
      (if g.toAdd.2 = 1 then pauliZOp 0 else LinearMap.id) := by rfl

@[simp] theorem pauliGate_apply (g : KleinFour) (ψ : QubitSpace 1) :
    pauliGate g ψ =
      (if g.toAdd.1 = 1 then pauliXOp 0 else LinearMap.id)
        ((if g.toAdd.2 = 1 then pauliZOp 0 else LinearMap.id) ψ) := by rfl

@[simp] theorem pauliGate_one : pauliGate 1 = LinearMap.id := by
  simp [pauliGate_def]

theorem pauliGate_eq_mpsGateOp (g : KleinFour) :
    pauliGate g = mpsGateOp (zmod2ToBool g.toAdd.2) (zmod2ToBool g.toAdd.1) := by
  induction g using kleinFour_cases <;> simp [pauliGate_def, mpsGateOp_def]

theorem mpsGateOp_eq_pauliGate (s₁ s₂ : Bool) :
    mpsGateOp s₁ s₂ = pauliGate (Multiplicative.ofAdd (boolToZMod2 s₂, boolToZMod2 s₁)) := by
  rw [pauliGate_eq_mpsGateOp]; simp

theorem pauliGate_eq_pauliBasisMat (g : KleinFour) :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliGate g ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin (pauliBasisMat g) := by
  rw [pauliGate_eq_mpsGateOp, mpsGateOp_eq_pauliBasisMat, boolToZMod2_zmod2ToBool,
    boolToZMod2_zmod2ToBool]
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  rfl

theorem openHomMatrixEquiv_pauliGate (g : KleinFour) :
    openHomMatrixEquiv qubitBoundary qubitBoundary
        (singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliGate g ∘ₗ
          singleQubitSpaceEquiv.symm.toLinearMap) =
      pauliBasisMat g := by
  rw [pauliGate_eq_pauliBasisMat, openHomMatrixEquiv_def, Matrix.toEuclideanLin.symm_apply_apply]

theorem openHomMatrixEquiv_mpsGateOp (s₁ s₂ : Bool) :
    openHomMatrixEquiv qubitBoundary qubitBoundary
        (singleQubitSpaceEquiv.toLinearMap ∘ₗ mpsGateOp s₁ s₂ ∘ₗ
          singleQubitSpaceEquiv.symm.toLinearMap) =
      pauliBasisMat (Multiplicative.ofAdd (boolToZMod2 s₂, boolToZMod2 s₁)) := by
  rw [mpsGateOp_eq_pauliGate, openHomMatrixEquiv_pauliGate]

theorem pauliGate_comp (g₁ g₂ : KleinFour) :
    pauliGate g₁ ∘ₗ pauliGate g₂ = (kleinFourCocycle ℂ g₁ g₂ : ℂ) • pauliGate (g₁ * g₂) := by
  have hlin : singleQubitSpaceEquiv.toLinearMap ∘ₗ (pauliGate g₁ ∘ₗ pauliGate g₂) ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap =
      singleQubitSpaceEquiv.toLinearMap ∘ₗ
        ((kleinFourCocycle ℂ g₁ g₂ : ℂ) • pauliGate (g₁ * g₂)) ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap := by
    calc singleQubitSpaceEquiv.toLinearMap ∘ₗ (pauliGate g₁ ∘ₗ pauliGate g₂) ∘ₗ
          singleQubitSpaceEquiv.symm.toLinearMap
        = (singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliGate g₁ ∘ₗ
            singleQubitSpaceEquiv.symm.toLinearMap) ∘ₗ
          (singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliGate g₂ ∘ₗ
            singleQubitSpaceEquiv.symm.toLinearMap) := by
            ext ψ a; simp [LinearMap.comp_apply]
      _ = Matrix.toEuclideanLin (pauliBasisMat g₁) ∘ₗ
            Matrix.toEuclideanLin (pauliBasisMat g₂) := by
            rw [pauliGate_eq_pauliBasisMat, pauliGate_eq_pauliBasisMat]
      _ = Matrix.toEuclideanLin (pauliBasisMat g₁ * pauliBasisMat g₂) := by
            rw [Matrix.toLpLin_mul 2 2 2]
      _ = (kleinFourCocycle ℂ g₁ g₂ : ℂ) •
            Matrix.toEuclideanLin (pauliBasisMat (g₁ * g₂)) := by
            rw [pauliBasisMat_mul, map_smul]
      _ = singleQubitSpaceEquiv.toLinearMap ∘ₗ
            ((kleinFourCocycle ℂ g₁ g₂ : ℂ) • pauliGate (g₁ * g₂)) ∘ₗ
            singleQubitSpaceEquiv.symm.toLinearMap := by
            rw [← pauliGate_eq_pauliBasisMat, LinearMap.smul_comp, LinearMap.comp_smul]
  refine LinearMap.ext fun ψ ↦ ?_
  have h := LinearMap.congr_fun hlin (singleQubitSpaceEquiv ψ)
  change singleQubitSpaceEquiv ((pauliGate g₁ ∘ₗ pauliGate g₂)
      (singleQubitSpaceEquiv.symm (singleQubitSpaceEquiv ψ))) =
    singleQubitSpaceEquiv (((kleinFourCocycle ℂ g₁ g₂ : ℂ) • pauliGate (g₁ * g₂))
      (singleQubitSpaceEquiv.symm (singleQubitSpaceEquiv ψ))) at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact singleQubitSpaceEquiv.injective h

/-- Embed a single-qubit linear operator `T` onto wire `1` (Bob's qubit) as $I_0 \otimes T_1$
on `QubitSpace 2`. -/
noncomputable def wire1Op (T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) :
    QubitSpace 2 →ₗ[ℂ] QubitSpace 2 where
  toFun ψ := WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
    (T (WithLp.toLp 2 (fun b : Fin 1 → Bool ↦ ψ.ofLp ![x 0, b 0]))).ofLp (fun _ ↦ x 1))
  map_add' ψ₁ ψ₂ := by
    refine PiLp.ext fun x ↦ ?_
    have hadd : (WithLp.toLp 2 fun b : Fin 1 → Bool ↦ (ψ₁ + ψ₂).ofLp ![x 0, b 0]) =
        (WithLp.toLp 2 fun b : Fin 1 → Bool ↦ ψ₁.ofLp ![x 0, b 0]) +
          (WithLp.toLp 2 fun b : Fin 1 → Bool ↦ ψ₂.ofLp ![x 0, b 0]) :=
      PiLp.ext fun _ ↦ rfl
    change (T (WithLp.toLp 2 fun b ↦ (ψ₁ + ψ₂).ofLp ![x 0, b 0])).ofLp (fun _ ↦ x 1) =
      (T (WithLp.toLp 2 fun b ↦ ψ₁.ofLp ![x 0, b 0])).ofLp (fun _ ↦ x 1) +
        (T (WithLp.toLp 2 fun b ↦ ψ₂.ofLp ![x 0, b 0])).ofLp (fun _ ↦ x 1)
    rw [hadd, map_add, PiLp.add_apply]
  map_smul' c ψ := by
    refine PiLp.ext fun x ↦ ?_
    have hsmul : (WithLp.toLp 2 fun b : Fin 1 → Bool ↦ (c • ψ).ofLp ![x 0, b 0]) =
        c • (WithLp.toLp 2 fun b : Fin 1 → Bool ↦ ψ.ofLp ![x 0, b 0]) :=
      PiLp.ext fun _ ↦ rfl
    change (T (WithLp.toLp 2 fun b ↦ (c • ψ).ofLp ![x 0, b 0])).ofLp (fun _ ↦ x 1) =
      c * (T (WithLp.toLp 2 fun b ↦ ψ.ofLp ![x 0, b 0])).ofLp (fun _ ↦ x 1)
    rw [hsmul, map_smul, PiLp.smul_apply, smul_eq_mul]

theorem wire1Op_def (T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) (ψ : QubitSpace 2) :
    wire1Op T ψ = WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
      (T (WithLp.toLp 2 (fun b : Fin 1 → Bool ↦ ψ.ofLp ![x 0, b 0]))).ofLp (fun _ ↦ x 1)) := by
  rfl

@[simp] theorem wire1Op_apply (T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) (ψ : QubitSpace 2)
    (x : Fin 2 → Bool) :
    (wire1Op T ψ).ofLp x =
      (T (WithLp.toLp 2 (fun b : Fin 1 → Bool ↦ ψ.ofLp ![x 0, b 0]))).ofLp (fun _ ↦ x 1) := by
  rfl

theorem wire1Op_ket (T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) (a b a' b' : Bool) :
    (wire1Op T (ket ![a, b])).ofLp ![a', b'] =
      if a' = a then (T (ket (fun _ ↦ b))).ofLp (fun _ ↦ b') else 0 := by
  rw [wire1Op_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs with ha
  · subst ha
    have hket : (WithLp.toLp 2 fun c : Fin 1 → Bool ↦ (ket ![a', b]).ofLp ![a', c 0]) =
        ket (fun _ ↦ b) := by
      refine PiLp.ext fun c ↦ ?_
      have hc : c = fun _ ↦ c 0 := funext fun i ↦ congrArg c (Subsingleton.elim i 0)
      have hiff : (![a', c 0] = ![a', b]) ↔ c = fun _ ↦ b := by
        constructor
        · intro h; rw [hc]; ext _; simpa using congrFun h 1
        · intro h; subst h; rfl
      simp [ket_apply, hiff]
    rw [hket]
  · have hzero : (WithLp.toLp 2 fun c : Fin 1 → Bool ↦ (ket ![a, b]).ofLp ![a', c 0]) = 0 := by
      refine PiLp.ext fun c ↦ ?_
      have hne : ![a', c 0] ≠ ![a, b] := fun h ↦ ha (by simpa using congrFun h 0)
      simp [ket_apply, hne]
    rw [hzero, map_zero, PiLp.zero_apply]

@[simp] theorem wire1Op_id : wire1Op LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
  simp only [wire1Op_apply, LinearMap.id_apply, WithLp.ofLp_toLp]
  exact congrArg ψ.ofLp (funext fun i ↦ by fin_cases i <;> rfl)

theorem wire1Op_comp (T₁ T₂ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) :
    wire1Op (T₁ ∘ₗ T₂) = wire1Op T₁ ∘ₗ wire1Op T₂ := by
  refine LinearMap.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
  simp only [wire1Op_apply, LinearMap.comp_apply]
  have hslice : (WithLp.toLp 2 fun b : Fin 1 → Bool ↦ (wire1Op T₂ ψ).ofLp ![x 0, b 0]) =
      T₂ (WithLp.toLp 2 fun c : Fin 1 → Bool ↦ ψ.ofLp ![x 0, c 0]) := by
    refine PiLp.ext fun b ↦ ?_
    have hb : b = fun _ ↦ b 0 := funext fun i ↦ congrArg b (Subsingleton.elim i 0)
    have harg : (WithLp.toLp 2 fun b₁ : Fin 1 → Bool ↦ ψ.ofLp ![![x 0, b 0] 0, b₁ 0]) =
        WithLp.toLp 2 fun c : Fin 1 → Bool ↦ ψ.ofLp ![x 0, c 0] := rfl
    rw [WithLp.ofLp_toLp, wire1Op_apply, harg]
    exact congrArg (T₂ _).ofLp hb.symm
  exact congrArg (fun u : QubitSpace 1 ↦ (T₁ u).ofLp (fun _ ↦ x 1)) hslice.symm

theorem wire1Op_pauliGate (g : KleinFour) : wire1Op (pauliGate g) = aliceEncodeOp g := by
  have hx : wire1Op (pauliXOp 0) = pauliXOp 1 := by
    refine LinearMap.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
    simp only [wire1Op_apply, pauliXOp_apply]
    have hflip : bitFlip (0 : Fin 1) (fun _ ↦ x 1) 0 = !x 1 := by simp
    rw [WithLp.ofLp_toLp, hflip]
    exact congrArg ψ.ofLp (funext fun i ↦ by fin_cases i <;> simp [bitFlip_apply])
  have hz : wire1Op (pauliZOp 0) = pauliZOp 1 := by
    refine LinearMap.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
    simp only [wire1Op_apply, pauliZOp_apply]
    have hvec : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    rw [WithLp.ofLp_toLp, hvec]
  induction g using kleinFour_cases <;>
    simp [pauliGate_def, aliceEncodeOp_def, wire1Op_comp, hx, hz]

/-- Action of a $2 \times 2$ matrix `M` on wire `1` of `QubitSpace 2` via
`singleQubitSpaceEquiv`. -/
noncomputable def wire1MatrixOp (M : Matrix (Fin 2) (Fin 2) ℂ) :
    QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
  wire1Op (singleQubitSpaceEquiv.symm.toLinearMap ∘ₗ M.toEuclideanLin ∘ₗ
    singleQubitSpaceEquiv.toLinearMap)

theorem wire1MatrixOp_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    wire1MatrixOp M = wire1Op (singleQubitSpaceEquiv.symm.toLinearMap ∘ₗ M.toEuclideanLin ∘ₗ
      singleQubitSpaceEquiv.toLinearMap) := by rfl

theorem wire1Op_eq_wire1MatrixOp (T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) :
    wire1Op T = wire1MatrixOp (openHomMatrixEquiv qubitBoundary qubitBoundary
      (singleQubitSpaceEquiv.toLinearMap ∘ₗ T ∘ₗ singleQubitSpaceEquiv.symm.toLinearMap)) := by
  rw [wire1MatrixOp_def, openHomMatrixEquiv_def, LinearEquiv.apply_symm_apply]
  ext ψ x
  simp [LinearMap.comp_apply]

theorem inner_bellKet2_wire1MatrixOp (s₅ s₆ : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪bellKet2 (s₅, s₆), wire1MatrixOp M (bellKet2 (false, false))⟫_ℂ =
      (1 / 2 : ℂ) *
        (pauliBasisMat (Multiplicative.ofAdd (boolToZMod2 s₆, boolToZMod2 s₅)) * M).trace := by
  have hentry : ∀ a b : Bool,
      (wire1MatrixOp M (bellKet2 (false, false))).ofLp ![a, b] =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * M (finTwoEquiv.symm b) (finTwoEquiv.symm a) := by
    intro a b
    rw [wire1MatrixOp_def, wire1Op_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change (singleQubitSpaceEquiv.symm (M.toEuclideanLin (singleQubitSpaceEquiv
      (WithLp.toLp 2 fun d : Fin 1 → Bool ↦
        (bellKet2 (false, false)).ofLp ![a, d 0])))).ofLp (fun _ ↦ b) = _
    rw [singleQubitSpaceEquiv_symm_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      singleQubitIndexEquiv_apply, Matrix.mulVec, dotProduct]
    have hslice : ∀ c : Fin 2, (singleQubitSpaceEquiv (WithLp.toLp 2 fun d : Fin 1 → Bool ↦
        (bellKet2 (false, false)).ofLp ![a, d 0])).ofLp c =
        if c = finTwoEquiv.symm a then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := fun c ↦ by
      rw [singleQubitSpaceEquiv_apply, WithLp.ofLp_toLp, singleQubitIndexEquiv_symm_apply,
        bellKet2_false_false]
      cases a <;> fin_cases c <;>
        simp [ket_apply, finTwoEquiv, funext_iff, Fin.forall_fin_two]
    simp_rw [hslice, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_comm _ _
  have hsum : ∀ f : (Fin 2 → Bool) → ℂ, ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [funext_iff, Fin.forall_fin_two, hx0, hx1]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]
  rw [PiLp.inner_apply, hsum]
  simp only [RCLike.inner_apply, hentry]
  conv_lhs =>
    simp only [bellKet2_eq_bellKet, bellKet_apply, bitSpin_def]
  have hterm : ∀ x : ℂ,
      (Real.sqrt 2 : ℂ)⁻¹ * x * (Real.sqrt 2 : ℂ)⁻¹ = (2⁻¹ : ℂ) * x := fun x ↦ by
    rw [mul_right_comm, ← Complex.ofReal_inv, ofReal_sqrt_two_inv_sq]
  cases s₅ <;> cases s₆ <;>
    · simp [pauliBasisMat_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, finTwoEquiv,
        mul_neg, neg_mul, hterm]
      ring

theorem inner_bellKet2_wire1Op (s₅ s₆ : Bool) (T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) :
    ⟪bellKet2 (s₅, s₆), wire1Op T (bellKet2 (false, false))⟫_ℂ =
      (1 / 2 : ℂ) *
        (pauliBasisMat (Multiplicative.ofAdd (boolToZMod2 s₆, boolToZMod2 s₅)) *
          openHomMatrixEquiv qubitBoundary qubitBoundary
            (singleQubitSpaceEquiv.toLinearMap ∘ₗ T ∘ₗ
              singleQubitSpaceEquiv.symm.toLinearMap)).trace := by
  rw [wire1Op_eq_wire1MatrixOp T, inner_bellKet2_wire1MatrixOp]

private lemma prod_list_ofFn_three {α : Type*} [Monoid α] (f : Fin 3 → α) :
    (List.ofFn f).prod = f 0 * f 1 * f 2 := by
  simp [List.ofFn_succ, mul_assoc]

private lemma fin_rev_three_zero : Fin.rev (0 : Fin 3) = 2 := rfl
private lemma fin_rev_three_one : Fin.rev (1 : Fin 3) = 1 := rfl
private lemma fin_rev_three_two : Fin.rev (2 : Fin 3) = 0 := rfl

private lemma openHomMatrixEquiv_comp_singleQubit (T₁ T₂ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) :
    openHomMatrixEquiv qubitBoundary qubitBoundary
        (singleQubitSpaceEquiv.toLinearMap ∘ₗ (T₁ ∘ₗ T₂) ∘ₗ
          singleQubitSpaceEquiv.symm.toLinearMap) =
      openHomMatrixEquiv qubitBoundary qubitBoundary
          (singleQubitSpaceEquiv.toLinearMap ∘ₗ T₁ ∘ₗ
            singleQubitSpaceEquiv.symm.toLinearMap) *
        openHomMatrixEquiv qubitBoundary qubitBoundary
          (singleQubitSpaceEquiv.toLinearMap ∘ₗ T₂ ∘ₗ
            singleQubitSpaceEquiv.symm.toLinearMap) := by
  rw [← openHomMatrixEquiv_comp]
  congr 1
  ext ψ a
  simp [boundarySpace_comp_def, LinearMap.comp_apply]

private lemma kleinFour_ofAdd_zmod2ToBool (g : KleinFour) :
    Multiplicative.ofAdd (boolToZMod2 (zmod2ToBool g.toAdd.1),
      boolToZMod2 (zmod2ToBool g.toAdd.2)) = g := by
  induction g using kleinFour_cases <;> simp

theorem clusterRingState_three_eq_bellLoop (hs : Fin 3 → KleinFour) :
    ⟪latticeBasisKet hs, clusterRingState 3⟫_ℂ =
      (1 / 4 : ℂ) *
        ⟪bellKet2 (zmod2ToBool (hs 2).toAdd.2, zmod2ToBool (hs 2).toAdd.1),
          wire1Op (mpsGateOp (zmod2ToBool (hs 1).toAdd.2) (zmod2ToBool (hs 1).toAdd.1) ∘ₗ
            mpsGateOp (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 0).toAdd.1))
            (bellKet2 (false, false))⟫_ℂ := by
  rw [inner_latticeBasisKet_clusterRingState, prod_list_ofFn_three,
    fin_rev_three_zero, fin_rev_three_one, fin_rev_three_two,
    inner_bellKet2_wire1Op, openHomMatrixEquiv_comp_singleQubit,
    openHomMatrixEquiv_mpsGateOp, openHomMatrixEquiv_mpsGateOp,
    kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_assoc]
  ring

private lemma trace_pauliBasisMat_mul_four_ne_zero_iff (a b c d : KleinFour) :
    (pauliBasisMat a * (pauliBasisMat b * pauliBasisMat c * pauliBasisMat d)).trace ≠ 0 ↔
      a * b * c * d = 1 := by
  rw [pauliBasisMat_mul b c, Matrix.smul_mul, pauliBasisMat_mul (b * c) d,
    Matrix.mul_smul, Matrix.mul_smul, pauliBasisMat_mul a (b * c * d),
    smul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hunit : ((kleinFourCocycle ℂ b c : ℂ) * (kleinFourCocycle ℂ (b * c) d : ℂ) *
      (kleinFourCocycle ℂ a (b * c * d) : ℂ)) ≠ 0 := by
    simp [Units.ne_zero]
  rw [mul_ne_zero_iff, and_iff_right hunit, ← mul_assoc a (b * c) d, ← mul_assoc a b c]
  have htr : (pauliBasisMat (a * b * c * d)).trace ≠ 0 ↔ a * b * c * d = 1 := by
    induction (a * b * c * d) using kleinFour_cases with
    | h00 => simp [Matrix.trace]
    | h10 => simp [Matrix.trace, Fin.sum_univ_two]
    | h01 => simp [Matrix.trace, Fin.sum_univ_two]
    | h11 => simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  exact htr

theorem inner_bellKet2_mpsGateOp_ne_zero_iff (s₁ s₂ s₃ s₄ s₅ s₆ : Bool) :
    ⟪bellKet2 (s₅, s₆),
        wire1Op (mpsGateOp s₃ s₄ ∘ₗ mpsGateOp s₁ s₂) (bellKet2 (false, false))⟫_ℂ ≠ 0 ↔
      s₅ = xor s₁ s₃ ∧ s₆ = xor s₂ s₄ := by
  rw [inner_bellKet2_wire1Op, openHomMatrixEquiv_comp_singleQubit,
    openHomMatrixEquiv_mpsGateOp, openHomMatrixEquiv_mpsGateOp,
    mul_ne_zero_iff, and_iff_right (by norm_num)]
  have hmul := trace_pauliBasisMat_mul_four_ne_zero_iff 1
    (Multiplicative.ofAdd (boolToZMod2 s₆, boolToZMod2 s₅))
    (Multiplicative.ofAdd (boolToZMod2 s₄, boolToZMod2 s₃))
    (Multiplicative.ofAdd (boolToZMod2 s₂, boolToZMod2 s₁))
  simp only [pauliBasisMat_one, one_mul, mul_assoc] at hmul
  rw [hmul]
  cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> cases s₅ <;> cases s₆ <;>
    simp [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide]

theorem bellLoop_ne_zero_iff (hs : Fin 3 → KleinFour) :
    ⟪bellKet2 (zmod2ToBool (hs 2).toAdd.2, zmod2ToBool (hs 2).toAdd.1),
        wire1Op (mpsGateOp (zmod2ToBool (hs 1).toAdd.2) (zmod2ToBool (hs 1).toAdd.1) ∘ₗ
          mpsGateOp (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 0).toAdd.1))
          (bellKet2 (false, false))⟫_ℂ ≠ 0 ↔
      zmod2ToBool (hs 2).toAdd.2 =
        xor (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 1).toAdd.2) ∧
      zmod2ToBool (hs 2).toAdd.1 =
        xor (zmod2ToBool (hs 0).toAdd.1) (zmod2ToBool (hs 1).toAdd.1) :=
  inner_bellKet2_mpsGateOp_ne_zero_iff _ _ _ _ _ _

theorem clusterRingState_three_ne_zero_iff (hs : Fin 3 → KleinFour) :
    ⟪latticeBasisKet hs, clusterRingState 3⟫_ℂ ≠ 0 ↔
      zmod2ToBool (hs 2).toAdd.2 =
        xor (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 1).toAdd.2) ∧
      zmod2ToBool (hs 2).toAdd.1 =
        xor (zmod2ToBool (hs 0).toAdd.1) (zmod2ToBool (hs 1).toAdd.1) := by
  rw [clusterRingState_three_eq_bellLoop, mul_ne_zero_iff, and_iff_right (by norm_num)]
  exact bellLoop_ne_zero_iff hs

theorem mpsGateOp_comp_of_xor {s₁ s₂ s₃ s₄ s₅ s₆ : Bool}
    (h₅ : s₅ = xor s₁ s₃) (h₆ : s₆ = xor s₂ s₄) :
    mpsGateOp s₃ s₄ ∘ₗ mpsGateOp s₁ s₂ =
      (if s₃ && s₂ then (-1 : ℂ) else 1) • mpsGateOp s₅ s₆ := by
  subst h₅; subst h₆
  rw [mpsGateOp_eq_pauliGate, mpsGateOp_eq_pauliGate, mpsGateOp_eq_pauliGate, pauliGate_comp]
  have hmul : Multiplicative.ofAdd (boolToZMod2 s₄, boolToZMod2 s₃) *
      Multiplicative.ofAdd (boolToZMod2 s₂, boolToZMod2 s₁) =
      Multiplicative.ofAdd (boolToZMod2 (xor s₂ s₄), boolToZMod2 (xor s₁ s₃)) := by
    cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;>
      simp [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide]
  have hsgn : (kleinFourCocycle ℂ (Multiplicative.ofAdd (boolToZMod2 s₄, boolToZMod2 s₃))
      (Multiplicative.ofAdd (boolToZMod2 s₂, boolToZMod2 s₁)) : ℂ) =
      if s₃ && s₂ then -1 else 1 := by
    cases s₂ <;> cases s₃ <;> simp [kleinFourCocycle_ofAdd]
  rw [hmul, hsgn]

theorem mpsGateOp_eq_smul_z_comp_x (s₅ s₆ : Bool) :
    mpsGateOp s₅ s₆ =
      (if s₅ && s₆ then (-1 : ℂ) else 1) •
        ((if s₅ then pauliZOp 0 else LinearMap.id) ∘ₗ
          (if s₆ then pauliXOp 0 else LinearMap.id)) := by
  rw [mpsGateOp_def]
  cases s₅ <;> cases s₆
  · simp
  · simp
  · simp
  · simp [pauliX_comp_pauliZ_same 0]

theorem loop_twisted_holonomy_eq (g : KleinFour) (hs : Fin 3 → KleinFour) :
    (pauliBasisMat g * (List.ofFn fun k : Fin 3 ↦ mpsMat (hs (Fin.rev k))).prod).trace =
      (1 / 4 : ℂ) *
        ⟪bellKet2 (zmod2ToBool (hs 2).toAdd.2, zmod2ToBool (hs 2).toAdd.1),
          wire1Op (mpsGateOp (zmod2ToBool (hs 1).toAdd.2) (zmod2ToBool (hs 1).toAdd.1) ∘ₗ
            mpsGateOp (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 0).toAdd.1) ∘ₗ
            pauliGate g) (bellKet2 (false, false))⟫_ℂ := by
  rw [prod_list_ofFn_three, fin_rev_three_zero, fin_rev_three_one, fin_rev_three_two,
    inner_bellKet2_wire1Op, openHomMatrixEquiv_comp_singleQubit,
    openHomMatrixEquiv_comp_singleQubit, openHomMatrixEquiv_mpsGateOp,
    openHomMatrixEquiv_mpsGateOp, openHomMatrixEquiv_pauliGate,
    kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool]
  simp only [mpsMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  rw [Matrix.trace_mul_comm (pauliBasisMat g)]
  simp only [mul_assoc]
  ring

theorem loop_twisted_holonomy_left_eq (g : KleinFour) (hs : Fin 3 → KleinFour) :
    (pauliBasisMat g * (List.ofFn fun k : Fin 3 ↦ mpsMat (hs (Fin.rev k))).prod).trace =
      (discreteTorsion (kleinFourCocycle ℂ) g (hs 2) / 4 : ℂ) *
        ⟪bellKet2 (zmod2ToBool (hs 2).toAdd.2, zmod2ToBool (hs 2).toAdd.1),
          wire1Op (pauliGate g ∘ₗ
            mpsGateOp (zmod2ToBool (hs 1).toAdd.2) (zmod2ToBool (hs 1).toAdd.1) ∘ₗ
            mpsGateOp (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 0).toAdd.1))
            (bellKet2 (false, false))⟫_ℂ := by
  rw [prod_list_ofFn_three, fin_rev_three_zero, fin_rev_three_one, fin_rev_three_two,
    inner_bellKet2_wire1Op, openHomMatrixEquiv_comp_singleQubit,
    openHomMatrixEquiv_comp_singleQubit, openHomMatrixEquiv_pauliGate,
    openHomMatrixEquiv_mpsGateOp, openHomMatrixEquiv_mpsGateOp,
    kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool]
  simp only [mpsMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, mul_assoc]
  rw [← mul_assoc (pauliBasisMat g) (pauliBasisMat (hs 2)),
    pauliBasisMat_mul_comm g (hs 2), Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  ring

theorem loop_twisted_holonomy_ne_zero_iff (g : KleinFour) (hs : Fin 3 → KleinFour) :
    ⟪bellKet2 (zmod2ToBool (hs 2).toAdd.2, zmod2ToBool (hs 2).toAdd.1),
        wire1Op (mpsGateOp (zmod2ToBool (hs 1).toAdd.2) (zmod2ToBool (hs 1).toAdd.1) ∘ₗ
          mpsGateOp (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 0).toAdd.1) ∘ₗ
          pauliGate g) (bellKet2 (false, false))⟫_ℂ ≠ 0 ↔
      hs 0 * hs 1 * hs 2 = g := by
  rw [inner_bellKet2_wire1Op, openHomMatrixEquiv_comp_singleQubit,
    openHomMatrixEquiv_comp_singleQubit, openHomMatrixEquiv_mpsGateOp,
    openHomMatrixEquiv_mpsGateOp, openHomMatrixEquiv_pauliGate,
    kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool,
    mul_ne_zero_iff, and_iff_right (by norm_num),
    ← mul_assoc (pauliBasisMat (hs 1)) (pauliBasisMat (hs 0)) (pauliBasisMat g),
    trace_pauliBasisMat_mul_four_ne_zero_iff]
  have hmul : hs 2 * hs 1 * hs 0 * g = 1 ↔ hs 0 * hs 1 * hs 2 = g := by
    induction (hs 0) using kleinFour_cases <;> induction (hs 1) using kleinFour_cases <;>
      induction (hs 2) using kleinFour_cases <;> induction g using kleinFour_cases <;> decide
  exact hmul

theorem loop_twisted_holonomy_left_ne_zero_iff (g : KleinFour) (hs : Fin 3 → KleinFour) :
    ⟪bellKet2 (zmod2ToBool (hs 2).toAdd.2, zmod2ToBool (hs 2).toAdd.1),
        wire1Op (pauliGate g ∘ₗ
          mpsGateOp (zmod2ToBool (hs 1).toAdd.2) (zmod2ToBool (hs 1).toAdd.1) ∘ₗ
          mpsGateOp (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 0).toAdd.1))
          (bellKet2 (false, false))⟫_ℂ ≠ 0 ↔
      hs 0 * hs 1 * hs 2 = g := by
  rw [inner_bellKet2_wire1Op, openHomMatrixEquiv_comp_singleQubit,
    openHomMatrixEquiv_comp_singleQubit, openHomMatrixEquiv_pauliGate,
    openHomMatrixEquiv_mpsGateOp, openHomMatrixEquiv_mpsGateOp,
    kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool,
    mul_ne_zero_iff, and_iff_right (by norm_num),
    ← mul_assoc (pauliBasisMat g) (pauliBasisMat (hs 1)) (pauliBasisMat (hs 0)),
    trace_pauliBasisMat_mul_four_ne_zero_iff]
  have hmul : hs 2 * g * hs 1 * hs 0 = 1 ↔ hs 0 * hs 1 * hs 2 = g := by
    induction (hs 0) using kleinFour_cases <;> induction (hs 1) using kleinFour_cases <;>
      induction (hs 2) using kleinFour_cases <;> induction g using kleinFour_cases <;> decide
  exact hmul

private lemma kleinFour_prod_cancel {g : KleinFour} {hs : Fin 3 → KleinFour}
    (hflux : hs 0 * hs 1 * hs 2 = g) :
    hs 1 * (hs 0 * g) = hs 2 ∧ g * (hs 1 * hs 0) = hs 2 := by
  have h00 : hs 0 * hs 0 = 1 := by induction (hs 0) using kleinFour_cases <;> decide
  have h11 : hs 1 * hs 1 = 1 := by induction (hs 1) using kleinFour_cases <;> decide
  have hcomm : hs 0 * hs 1 = hs 1 * hs 0 := mul_comm _ _
  refine ⟨?_, ?_⟩
  · calc hs 1 * (hs 0 * g)
        = hs 1 * (hs 0 * (hs 0 * hs 1 * hs 2)) := by rw [← hflux]
      _ = (hs 1 * hs 1) * hs 2 := by
          simp only [mul_assoc]
          rw [← mul_assoc (hs 0), h00, one_mul, ← mul_assoc]
      _ = hs 2 := by simp [h11]
  · calc g * (hs 1 * hs 0)
        = (hs 0 * hs 1 * hs 2) * (hs 1 * hs 0) := by rw [← hflux]
      _ = (hs 1 * hs 0 * hs 2) * (hs 1 * hs 0) := by rw [hcomm]
      _ = (hs 1 * hs 0) * (hs 1 * hs 0) * hs 2 := by rw [mul_comm (hs 1 * hs 0 * hs 2),
          mul_assoc (hs 1 * hs 0) (hs 1 * hs 0)]
      _ = hs 2 := by
          have hsq : (hs 1 * hs 0) * (hs 1 * hs 0) = 1 := by
            rw [mul_assoc, ← mul_assoc (hs 0), hcomm, mul_assoc (hs 1), h00, mul_one, h11]
          rw [hsq, one_mul]

theorem loop_twisted_gate_eq {g : KleinFour} {hs : Fin 3 → KleinFour}
    (hflux : hs 0 * hs 1 * hs 2 = g) :
    mpsGateOp (zmod2ToBool (hs 1).toAdd.2) (zmod2ToBool (hs 1).toAdd.1) ∘ₗ
        mpsGateOp (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 0).toAdd.1) ∘ₗ
        pauliGate g =
      ((kleinFourCocycle ℂ (hs 0) g * kleinFourCocycle ℂ (hs 1) (hs 0 * g) : ℂˣ) : ℂ) •
        mpsGateOp (zmod2ToBool (hs 2).toAdd.2) (zmod2ToBool (hs 2).toAdd.1) := by
  rw [mpsGateOp_eq_pauliGate, mpsGateOp_eq_pauliGate, mpsGateOp_eq_pauliGate,
    kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool,
    pauliGate_comp, LinearMap.comp_smul, pauliGate_comp, smul_smul,
    (kleinFour_prod_cancel hflux).1, ← Units.val_mul]

theorem loop_twisted_gate_left_eq {g : KleinFour} {hs : Fin 3 → KleinFour}
    (hflux : hs 0 * hs 1 * hs 2 = g) :
    pauliGate g ∘ₗ
        mpsGateOp (zmod2ToBool (hs 1).toAdd.2) (zmod2ToBool (hs 1).toAdd.1) ∘ₗ
        mpsGateOp (zmod2ToBool (hs 0).toAdd.2) (zmod2ToBool (hs 0).toAdd.1) =
      ((kleinFourCocycle ℂ (hs 1) (hs 0) * kleinFourCocycle ℂ g (hs 1 * hs 0) : ℂˣ) : ℂ) •
        mpsGateOp (zmod2ToBool (hs 2).toAdd.2) (zmod2ToBool (hs 2).toAdd.1) := by
  rw [mpsGateOp_eq_pauliGate, mpsGateOp_eq_pauliGate, mpsGateOp_eq_pauliGate,
    kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool, kleinFour_ofAdd_zmod2ToBool,
    pauliGate_comp, LinearMap.comp_smul, pauliGate_comp, smul_smul,
    (kleinFour_prod_cancel hflux).2, ← Units.val_mul]

end ClosedLoopTeleportation

end Papers.arxiv_2312_00605
