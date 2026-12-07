module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Wong, "Edge modes, extended TQFT,
   and measurement based quantum computation", arXiv:2312.00605 (v4),
   https://arxiv.org/abs/2312.00605v4, DOI: https://doi.org/10.1007/JHEP06(2025)205. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.RepresentationTheory.SU2.EulerDecomposition
public import Papers.arxiv_2312_00605.LocalClusterGates
public import Papers.arxiv_2312_00605.OpenClosedMPS
public import Papers.arxiv_2312_00605.TuraevAlgebra

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup

/-!
# Sections 2.1, 7.2, and Appendix B: Adaptive XY Measurement Basis and MBQC Gauge Action

Formalization of Section 2.1 (Eq. 469–488), Section 7.2 (Eq. 1310–1366), and Appendix B
(Eq. 1531–1599, Fig. `adaptskn.pdf`) of Gabriel Wong's *"Edge modes, extended TQFT, and
measurement based quantum computation"* (`arXiv:2312.00605v4`) under standard Lean axioms:
1. `eulerZXProd`, `exists_eulerZXProd_eq`: alternating `rotX * rotZ` `SU(2)` products (`N ≥ 2`).
2. `xyObs`, `xyKet`, `xyObs_xyKet`: XY-plane observable, rotated basis, and Pauli commutation.
3. `xyProjWires01`, `xyBlockGate_eq`, `xyAdaptedKet2`, `mpsBraEval_xyRef`: gate teleportation.
4. `blockAdjointRep`, `cumFlux`, `adaptedBlockKet`, `adaptedBlockMPSMat_eq`, `adaptedBasis`,
   `eq_sum_inner_adaptedBasis`, `adaptedBasis_stabilizerGauge`: adapted basis and gauge action.
-/

public section

namespace Papers.arxiv_2312_00605

open scoped InnerProductSpace Matrix
open QuantumInformation TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra
open TauCeti hiding SU2

/-! ### 1. Alternating Euler `ZX` Chain Product -/

section EulerZXChain

/-- Alternating `ZX` rotation product of `N` layers `α : Fin (2 * N) → ℝ`, ordered right-to-left:
`rotX (α (2 * N - 1)) * rotZ (α (2 * N - 2)) * ... * rotX (α 1) * rotZ (α 0)`. -/
noncomputable def eulerZXProd : (N : ℕ) → (Fin (2 * N) → ℝ) → TauCeti.SU2
  | 0, _ => 1
  | N + 1, α =>
    SU2.rotX (α ⟨2 * N + 1, by omega⟩) * SU2.rotZ (α ⟨2 * N, by omega⟩) *
      eulerZXProd N (fun i ↦ α ⟨i.1, by omega⟩)

/-- Base case `N = 0` of `eulerZXProd`. -/
@[simp] theorem eulerZXProd_zero (α : Fin 0 → ℝ) : eulerZXProd 0 α = 1 := by rfl

/-- Inductive step of `eulerZXProd`. -/
theorem eulerZXProd_succ (N : ℕ) (α : Fin (2 * (N + 1)) → ℝ) :
    eulerZXProd (N + 1) α =
      SU2.rotX (α ⟨2 * N + 1, by omega⟩) * SU2.rotZ (α ⟨2 * N, by omega⟩) *
        eulerZXProd N (fun i ↦ α ⟨i.1, by omega⟩) := by rfl

/-- Characterization of `eulerZXProd N α` as an explicit ordered `List.prod`. -/
theorem eulerZXProd_eq_listProd (N : ℕ) (α : Fin (2 * N) → ℝ) :
    eulerZXProd N α =
      ((List.finRange N).reverse.map fun k ↦
        SU2.rotX (α ⟨2 * k.1 + 1, by omega⟩) *
          SU2.rotZ (α ⟨2 * k.1, by omega⟩)).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [eulerZXProd_succ, List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, ih (fun i ↦ α ⟨i.1, by omega⟩)]
    congr 1; simp only [List.map_reverse, List.map_map]; rfl

private lemma hadamardSU2_conj_eulerXZProd :
    ∀ (N : ℕ) (α : Fin (2 * N) → ℝ),
      SU2.hadamardSU2 * SU2.eulerXZProd N α * SU2.hadamardSU2⁻¹ =
        eulerZXProd N α
  | 0, _ => by simp
  | N + 1, α => by
    rw [SU2.eulerXZProd_succ, eulerZXProd_succ, show ∀ x y z : TauCeti.SU2,
        SU2.hadamardSU2 * (x * y * z) * SU2.hadamardSU2⁻¹ =
          (SU2.hadamardSU2 * x * SU2.hadamardSU2⁻¹) *
            (SU2.hadamardSU2 * y * SU2.hadamardSU2⁻¹) *
            (SU2.hadamardSU2 * z * SU2.hadamardSU2⁻¹) by intros; group,
      SU2.hadamardSU2_conj_rotZ, SU2.hadamardSU2_conj_rotX,
      hadamardSU2_conj_eulerXZProd]

/-- Every `U ∈ SU(2)` factors as an alternating `ZX` chain `eulerZXProd N α` for `N ≥ 2`
(Eq. 469). -/
theorem exists_eulerZXProd_eq (U : TauCeti.SU2) {N : ℕ} (hN : 2 ≤ N) :
    ∃ α : Fin (2 * N) → ℝ, U = eulerZXProd N α := by
  obtain ⟨α, hα⟩ := SU2.exists_eulerXZProd_eq
    (SU2.hadamardSU2⁻¹ * U * SU2.hadamardSU2) hN
  exact ⟨α, by rw [← hadamardSU2_conj_eulerXZProd N α, ← hα]; group⟩

end EulerZXChain

/-! ### 2. XY-Plane Observable and Rotated Eigenbasis -/

section XYBasis

/-- Single-qubit $XY$-plane spin observable $O(\alpha) = \cos(\alpha) X + \sin(\alpha) Y$ on
`QubitSpace 1` (Eq. 480). -/
noncomputable def xyObs (α : ℝ) : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
  (Real.cos α : ℂ) • pauliXOp 0 + (Real.sin α : ℂ) • pauliYOp 0

theorem xyObs_def (α : ℝ) :
    xyObs α = (Real.cos α : ℂ) • pauliXOp 0 + (Real.sin α : ℂ) • pauliYOp 0 := by rfl

@[simp] theorem xyObs_apply (α : ℝ) (ψ : QubitSpace 1) (x : Fin 1 → Bool) :
    (xyObs α ψ).ofLp x = ((Real.cos α : ℂ) -
      Complex.I * (Real.sin α : ℂ) * (bitSpin (x 0) : ℂ)) * ψ.ofLp (bitFlip 0 x) := by
  rw [xyObs_def]; simp only [LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, pauliXOp_apply, pauliYOp_apply]; ring

/-- Single-qubit $XY$-plane eigenstate
$|s\rangle_\alpha = \exp(-i \frac{\alpha}{2} Z) |s\rangle_X$ on `QubitSpace 1`. -/
noncomputable def xyKet (α : ℝ) (s : Bool) : QubitSpace 1 :=
  diagPhaseUnitary (α / 2) (fun x ↦ bitSpin (x 0)) (xKet s)

theorem xyKet_def (α : ℝ) (s : Bool) :
    xyKet α s = diagPhaseUnitary (α / 2) (fun x ↦ bitSpin (x 0)) (xKet s) := by rfl

@[simp] theorem xyKet_zero (s : Bool) : xyKet 0 s = xKet s := by
  rw [xyKet_def, zero_div, diagPhaseUnitary_zero_left, LinearMap.id_apply]

@[simp] theorem xyKet_apply (α : ℝ) (s : Bool) (z : Fin 1 → Bool) :
    (xyKet α s).ofLp z =
      Complex.exp (-Complex.I * ((α : ℂ) / 2) * (bitSpin (z 0) : ℂ)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (bitSpin (s && z 0) : ℂ)) := by
  rw [xyKet_def, diagPhaseUnitary_apply, xKet_apply]; push_cast; rfl

private lemma exp_I_mul_ofReal (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) =
    (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm _ Complex.I]

private lemma exp_neg_I_mul_ofReal (x : ℝ) : Complex.exp (-Complex.I * (x : ℂ)) =
    (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  simpa [neg_mul, ← mul_neg, sub_eq_add_neg] using exp_I_mul_ofReal (-x)

private lemma exp_I_div2 (α : ℝ) : Complex.exp (Complex.I * ((α : ℂ) / 2)) =
    (Real.cos (α / 2) : ℂ) + Complex.I * (Real.sin (α / 2) : ℂ) := by
  simpa [Complex.ofReal_div] using exp_I_mul_ofReal (α / 2)

private lemma exp_neg_I_div2 (α : ℝ) : Complex.exp (-Complex.I * ((α : ℂ) / 2)) =
    (Real.cos (α / 2) : ℂ) - Complex.I * (Real.sin (α / 2) : ℂ) := by
  simpa [Complex.ofReal_div] using exp_neg_I_mul_ofReal (α / 2)

theorem xyObs_xyKet (α : ℝ) (s : Bool) :
    xyObs α (xyKet α s) = (bitSpin s : ℂ) • xyKet α s := by
  ext z; simp only [xyObs_apply, xyKet_apply, bitFlip_same, PiLp.smul_apply, smul_eq_mul]
  have hcs : ((Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) * (bitSpin (z 0) : ℂ)) =
      Complex.exp (-Complex.I * (α : ℂ) * (bitSpin (z 0) : ℂ)) := by
    cases z 0
    · simp only [bitSpin_false, Complex.ofReal_one, mul_one]; exact (exp_neg_I_mul_ofReal α).symm
    · simp only [bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
        sub_neg_eq_add, show -(-Complex.I * (α : ℂ)) = Complex.I * (α : ℂ) by ring]
      exact (exp_I_mul_ofReal α).symm
  rw [hcs]; cases z 0 <;> cases s <;> simp only [bitSpin_false, bitSpin_true, Bool.false_and,
      Bool.true_and, Bool.not_false, Bool.not_true, Complex.ofReal_one, Complex.ofReal_neg] <;>
    (rw [← mul_assoc, ← Complex.exp_add]; first
      | (rw [show -Complex.I * (α : ℂ) * 1 + -Complex.I * ((α : ℂ) / 2) * -1 =
          -Complex.I * ((α : ℂ) / 2) * 1 by ring]; ring)
      | (rw [show -Complex.I * (α : ℂ) * -1 + -Complex.I * ((α : ℂ) / 2) * 1 =
          -Complex.I * ((α : ℂ) / 2) * -1 by ring]; ring))

@[simp] theorem xyKet_orthonormal (α : ℝ) (s₁ s₂ : Bool) :
    ⟪xyKet α s₁, xyKet α s₂⟫_ℂ = if s₁ = s₂ then 1 else 0 := by
  rw [xyKet_def, xyKet_def, inner_diagPhaseUnitary, xKet_orthonormal]

theorem pauliXOp_xyKet (α : ℝ) (s : Bool) :
    pauliXOp 0 (xyKet α s) = (bitSpin s : ℂ) • xyKet (-α) s := by
  ext z; simp only [pauliXOp_apply, xyKet_apply, bitFlip_same, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_neg]; cases z 0 <;> cases s <;> simp <;> ring_nf

theorem pauliZOp_xyKet (α : ℝ) (s : Bool) : pauliZOp 0 (xyKet α s) = xyKet α (!s) := by
  ext z; simp only [pauliZOp_apply, xyKet_apply]; cases z 0 <;> cases s <;> simp

/-- Commutation law $X O(\alpha) = O(-\alpha) X$ (Eq. 1335). -/
theorem pauliXOp_comp_xyObs (α : ℝ) : pauliXOp 0 ∘ₗ xyObs α = xyObs (-α) ∘ₗ pauliXOp 0 := by
  ext ψ x; simp only [LinearMap.comp_apply, pauliXOp_apply, xyObs_apply, bitFlip_same,
    bitFlip_bitFlip, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; cases x 0 <;> simp

/-- Anticommutation law $Z O(\alpha) = -O(\alpha) Z$ (Eq. 1336). -/
theorem pauliZOp_comp_xyObs (α : ℝ) : pauliZOp 0 ∘ₗ xyObs α = -(xyObs α ∘ₗ pauliZOp 0) := by
  ext ψ x; simp only [LinearMap.comp_apply, LinearMap.neg_apply, PiLp.neg_apply, pauliZOp_apply,
    xyObs_apply, bitFlip_same, bitSpin_not, Complex.ofReal_neg]; ring

end XYBasis

/-! ### 3. Single-Block Gate Teleportation and Reference States -/

section SingleBlockTeleportation

/-- Project wires `0` and `1` of a 3-qubit state onto
$\langle s_1|_{\alpha_1, 0} \otimes \langle s_2|_{(-1)^{s_1}\alpha_2, 1}$, leaving wire `2`. -/
noncomputable def xyProjWires01 (α₁ α₂ : ℝ) (s₁ s₂ : Bool) : QubitSpace 3 →ₗ[ℂ] QubitSpace 1 where
  toFun Φ := WithLp.toLp 2 (fun z₂ : Fin 1 → Bool ↦ ∑ b₀ : Bool, ∑ b₁ : Bool,
    starRingEnd ℂ ((xyKet α₁ s₁).ofLp (fun _ ↦ b₀)) *
      starRingEnd ℂ ((xyKet (bitSpin s₁ * α₂) s₂).ofLp (fun _ ↦ b₁)) * Φ.ofLp ![b₀, b₁, z₂ 0])
  map_add' _ _ := by ext z₂; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c Φ := by
    ext z₂; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem xyProjWires01_def (α₁ α₂ : ℝ) (s₁ s₂ : Bool) (Φ : QubitSpace 3) :
    xyProjWires01 α₁ α₂ s₁ s₂ Φ = WithLp.toLp 2 (fun z₂ : Fin 1 → Bool ↦ ∑ b₀ : Bool, ∑ b₁ : Bool,
      starRingEnd ℂ ((xyKet α₁ s₁).ofLp (fun _ ↦ b₀)) *
        starRingEnd ℂ ((xyKet (bitSpin s₁ * α₂) s₂).ofLp (fun _ ↦ b₁)) *
        Φ.ofLp ![b₀, b₁, z₂ 0]) := by rfl

private lemma star_exp_neg_I_div2 (γ : ℝ) (b : Bool) :
    starRingEnd ℂ (Complex.exp (-Complex.I * ((γ : ℂ) / 2) * (bitSpin b : ℂ))) =
      Complex.exp (Complex.I * ((γ : ℂ) / 2) * (bitSpin b : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1; simp [map_div₀, Complex.conj_ofReal, map_ofNat]

@[simp] theorem xyProjWires01_apply (α₁ α₂ : ℝ) (s₁ s₂ : Bool) (Φ : QubitSpace 3)
    (z₂ : Fin 1 → Bool) : (xyProjWires01 α₁ α₂ s₁ s₂ Φ).ofLp z₂ =
      (2⁻¹ : ℂ) * ∑ b₀ : Bool, ∑ b₁ : Bool,
        Complex.exp (Complex.I * ((α₁ : ℂ) / 2) * (bitSpin b₀ : ℂ)) *
          Complex.exp (Complex.I * (((bitSpin s₁ * α₂ : ℝ) : ℂ) / 2) * (bitSpin b₁ : ℂ)) *
          (bitSpin (s₁ && b₀) : ℂ) * (bitSpin (s₂ && b₁) : ℂ) * Φ.ofLp ![b₀, b₁, z₂ 0] := by
  rw [xyProjWires01_def]; dsimp only; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
  simp only [xyKet_apply, map_mul, star_exp_neg_I_div2, Complex.conj_ofReal]
  ring_nf; rw [sq, ofReal_sqrt_two_inv_sq]; ring

/-- Single-block $XY$-measurement gate teleportation identity (Eq. 1319–1329): projecting wires
`(0, 1)` of $\mathrm{CZ}_{1,2}\mathrm{CZ}_{0,1}(|\psi\rangle \otimes |+\rangle \otimes |+\rangle)$
onto $|s_1\rangle_{\alpha_1} \otimes |s_2\rangle_{(-1)^{s_1}\alpha_2}$ simulates
`rotX (-α₂) * rotZ (-α₁)` up to the random Pauli byproduct `mpsGateOp s₁ s₂`. -/
theorem xyBlockGate_eq (α₁ α₂ : ℝ) (s₁ s₂ : Bool) (ψ : QubitSpace 1) :
    let uBlock : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
      singleQubitSpaceEquiv.symm.toLinearMap ∘ₗ Matrix.toEuclideanLin
        ((SU2.rotX (-α₂) * SU2.rotZ (-α₁) : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ singleQubitSpaceEquiv.toLinearMap
    xyProjWires01 α₁ α₂ s₁ s₂ (cphaseOp 1 2 (cphaseOp 0 1 (embedInPlusPlus ψ))) =
      (1 / 2 : ℂ) • mpsGateOp s₁ s₂ (uBlock ψ) := by
  intro uBlock
  have hu (c : Bool) : (uBlock ψ).ofLp (fun _ ↦ c) =
      (Real.cos (α₂ / 2) : ℂ) * Complex.exp (Complex.I * ((α₁ : ℂ) / 2) * (bitSpin c : ℂ)) *
          ψ.ofLp (fun _ ↦ c) + Complex.I * (Real.sin (α₂ / 2) : ℂ) *
        Complex.exp (Complex.I * ((α₁ : ℂ) / 2) * (bitSpin (!c) : ℂ)) * ψ.ofLp (fun _ ↦ !c) := by
    have hf0 : singleQubitIndexEquiv.symm 0 = fun _ ↦ false := by ext i; simp [finTwoEquiv]
    have hf1 : singleQubitIndexEquiv.symm 1 = fun _ ↦ true := by ext i; simp [finTwoEquiv]
    change (singleQubitSpaceEquiv.symm (Matrix.toEuclideanLin
      ((SU2.rotX (-α₂) * SU2.rotZ (-α₁) : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ) (singleQubitSpaceEquiv ψ))).ofLp (fun _ ↦ c) = _
    rw [singleQubitSpaceEquiv_symm_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Matrix.row_apply,
      Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      SU2.coe_rotX, SU2.coe_rotZ]
    cases c <;> simp [finTwoEquiv, singleQubitSpaceEquiv_apply, hf0, hf1, neg_div,
      Real.cos_neg, Real.sin_neg] <;>
      simp only [show (α₁ : ℂ) * Complex.I / 2 = Complex.I * ((α₁ : ℂ) / 2) by ring]; ring
  ext z₂; simp only [xyProjWires01_apply, cphaseOp_apply, embedInPlusPlus_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, PiLp.smul_apply, mpsGateOp_apply, smul_eq_mul, hu,
    Fintype.sum_bool]
  cases s₁ <;> cases s₂ <;> cases z₂ 0 <;>
    simp only [bitSpin_false, bitSpin_true, Bool.and_false, Bool.and_true, Bool.not_false,
      Bool.not_true, Bool.xor_false, Bool.xor_true, Complex.ofReal_one, Complex.ofReal_neg,
      mul_one, mul_neg, neg_mul, one_mul, neg_div, neg_neg] <;>
    simp only [← neg_mul, exp_I_div2 α₂, exp_neg_I_div2 α₂] <;> ring

/-- Two-qubit adapted block ket $|s_1\rangle_{\alpha_1} \otimes |s_2\rangle_{(-1)^{s_1}\alpha_2}$
on `QubitSpace 2` (Eq. 1342). -/
noncomputable def xyAdaptedKet2 (α₁ α₂ : ℝ) (s₁ s₂ : Bool) : QubitSpace 2 :=
  WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
    (xyKet α₁ s₁).ofLp (fun _ ↦ x 0) * (xyKet (bitSpin s₁ * α₂) s₂).ofLp (fun _ ↦ x 1))

theorem xyAdaptedKet2_def (α₁ α₂ : ℝ) (s₁ s₂ : Bool) :
    xyAdaptedKet2 α₁ α₂ s₁ s₂ = WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
      (xyKet α₁ s₁).ofLp (fun _ ↦ x 0) *
        (xyKet (bitSpin s₁ * α₂) s₂).ofLp (fun _ ↦ x 1)) := by rfl

@[simp] theorem xyAdaptedKet2_apply (α₁ α₂ : ℝ) (s₁ s₂ : Bool) (x : Fin 2 → Bool) :
    (xyAdaptedKet2 α₁ α₂ s₁ s₂).ofLp x =
      (Complex.exp (-Complex.I * ((α₁ : ℂ) / 2) * (bitSpin (x 0) : ℂ)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (bitSpin (s₁ && x 0) : ℂ))) *
        (Complex.exp (-Complex.I * (((bitSpin s₁ * α₂ : ℝ) : ℂ) / 2) * (bitSpin (x 1) : ℂ)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (bitSpin (s₂ && x 1) : ℂ))) := by
  rw [xyAdaptedKet2_def, WithLp.ofLp_toLp, xyKet_apply, xyKet_apply]

private lemma inner_qubitSpace1_eq (u v : QubitSpace 1) :
    ⟪u, v⟫_ℂ = ∑ b : Bool, starRingEnd ℂ (u.ofLp (fun _ ↦ b)) * v.ofLp (fun _ ↦ b) := by
  rw [PiLp.inner_apply, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
    (fun b ↦ starRingEnd ℂ (u.ofLp (fun _ ↦ b)) * v.ofLp (fun _ ↦ b))
    (fun x ↦ inner ℂ (u.ofLp x) (v.ofLp x)) fun b ↦ by rw [RCLike.inner_apply, mul_comm]; rfl]

private lemma inner_qubitSpace2_factor (u₀ v₀ u₁ v₁ : QubitSpace 1) :
    ⟪WithLp.toLp 2 (fun x : Fin 2 → Bool ↦ u₀.ofLp (fun _ ↦ x 0) * u₁.ofLp (fun _ ↦ x 1)),
      WithLp.toLp 2 (fun x : Fin 2 → Bool ↦ v₀.ofLp (fun _ ↦ x 0) * v₁.ofLp (fun _ ↦ x 1))⟫_ℂ =
      ⟪u₀, v₀⟫_ℂ * ⟪u₁, v₁⟫_ℂ := by
  let e₂ : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun x ↦ (x 0, x 1),
      left_inv := fun _ ↦ rfl, right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [PiLp.inner_apply, ← Fintype.sum_equiv e₂
      (fun p ↦ inner ℂ (u₀.ofLp (fun _ ↦ p.1) * u₁.ofLp (fun _ ↦ p.2))
        (v₀.ofLp (fun _ ↦ p.1) * v₁.ofLp (fun _ ↦ p.2))) _ fun _ ↦ rfl,
    Fintype.sum_prod_type, inner_qubitSpace1_eq u₀ v₀, inner_qubitSpace1_eq u₁ v₁,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [RCLike.inner_apply, map_mul]; ring

@[simp] theorem xyAdaptedKet2_orthonormal (α₁ α₂ : ℝ) (s₁ s₂ t₁ t₂ : Bool) :
    ⟪xyAdaptedKet2 α₁ α₂ s₁ s₂, xyAdaptedKet2 α₁ α₂ t₁ t₂⟫_ℂ =
      if s₁ = t₁ ∧ s₂ = t₂ then 1 else 0 := by
  rw [xyAdaptedKet2_def, xyAdaptedKet2_def, inner_qubitSpace2_factor, xyKet_orthonormal]
  by_cases h1 : s₁ = t₁ <;> simp [h1, xyKet_orthonormal]

private lemma evenSite_zero : evenSite (0 : Fin 1) = (0 : Fin 2) := Fin.ext (by simp)
private lemma oddSite_zero : oddSite (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp)

/-- Action of `blockLeftRep h` on `xyAdaptedKet2 α₁ α₂ false false` yields
`|s₁⟩_{α₁} ⊗ |s₂⟩_{(-1)^{s₁} α₂}` (Eq. 1342). -/
theorem blockLeftRep_xyRef (α₁ α₂ : ℝ) (h : KleinFour) :
    blockLeftRep h (xyAdaptedKet2 α₁ α₂ false false) =
      xyAdaptedKet2 α₁ α₂ (zmod2ToBool h.toAdd.2) (zmod2ToBool h.toAdd.1) := by
  ext x; rw [blockLeftRep_def, siteBlockLeftRep_def]
  induction h using kleinFour_cases <;>
    simp [evenSite_zero, oddSite_zero, bitFlip_apply, neg_div] <;> ring

private lemma inner_xyKet_false_xKet (α : ℝ) (s : Bool) : ⟪xyKet α false, xKet s⟫_ℂ =
    if s then Complex.I * (Real.sin (α / 2) : ℂ) else (Real.cos (α / 2) : ℂ) := by
  rw [inner_qubitSpace1_eq, Fintype.sum_bool]
  simp only [xyKet_apply, xKet_apply, map_mul, Complex.conj_ofReal, star_exp_neg_I_div2]
  cases s <;> simp only [bitSpin_false, bitSpin_true, Bool.and_false, Bool.and_true,
    Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, ↓reduceIte, Bool.false_eq_true,
    exp_I_div2, ← neg_mul, exp_neg_I_div2] <;> (ring_nf; rw [sq, ofReal_sqrt_two_inv_sq]; ring)

private lemma coeff_kleinLatEquiv_symm (ϕ : QubitSpace 2) (g : KleinFour) :
    coeff (kleinLatEquiv.symm ϕ) g = ⟪xBasisKet (kleinToBits g), ϕ⟫_ℂ := by
  let ψ := kleinLatEquiv.symm ϕ
  have hϕ : ϕ = ∑ h : KleinFour, coeff ψ h • xBasisKet (kleinToBits h) := by
    have hrepr : ψ = ∑ h : KleinFour, coeff ψ h • of h := by
      conv_lhs => rw [← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr ψ]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [← coeff_def, basis_apply]
    simpa [kleinLatEquiv_of, ψ] using congrArg kleinLatEquiv.toLinearMap hrepr
  conv_rhs => rw [hϕ, inner_sum]
  simp_rw [inner_smul_right, xBasisKet_orthonormal, ← kleinToBitsEquiv_apply,
    Equiv.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single g] <;> simp +contextual [eq_comm, ψ]

private lemma kleinLatEquiv_symm_blockLeftRep (h : KleinFour) (ϕ : QubitSpace 2) :
    kleinLatEquiv.symm (blockLeftRep h ϕ) =
      leftMul ℂ KleinFour (kleinFourCocycle ℂ) h (kleinLatEquiv.symm ϕ) := by
  apply kleinLatEquiv.injective
  simpa using (LinearMap.congr_fun (kleinLatEquiv_comp_leftMul h) (kleinLatEquiv.symm ϕ)).symm

private lemma kleinLatEquiv_symm_blockRightRep (h : KleinFour) (ϕ : QubitSpace 2) :
    kleinLatEquiv.symm (blockRightRep h ϕ) =
      rightInvMul ℂ KleinFour (kleinFourCocycle ℂ) h (kleinLatEquiv.symm ϕ) := by
  apply kleinLatEquiv.injective
  simpa using (LinearMap.congr_fun (kleinLatEquiv_comp_rightInvMul h) (kleinLatEquiv.symm ϕ)).symm

private lemma mpsBraEval_xyRef_one (α₁ α₂ : ℝ) :
    mpsBraEval (kleinLatEquiv.symm (xyAdaptedKet2 α₁ α₂ false false)) = (1 / 2 : ℂ) •
      ((SU2.rotX (-α₂) * SU2.rotZ (-α₁) : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [mpsBraEval_def, show (∑ g : KleinFour,
      starRingEnd ℂ (coeff (kleinLatEquiv.symm (xyAdaptedKet2 α₁ α₂ false false)) g) • mpsMat g) =
      (1 / 2 : ℂ) • ∑ g : KleinFour,
        ⟪xyAdaptedKet2 α₁ α₂ false false, xBasisKet (kleinToBits g)⟫_ℂ • pauliBasisMat g by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [coeff_kleinLatEquiv_symm, inner_conj_symm, mpsMat_def, smul_smul, smul_smul, mul_comm]]
  congr 1
  have hk (g : KleinFour) : ⟪xyAdaptedKet2 α₁ α₂ false false, xBasisKet (kleinToBits g)⟫_ℂ =
      ⟪xyKet α₁ false, xKet (zmod2ToBool g.toAdd.2)⟫_ℂ *
        ⟪xyKet α₂ false, xKet (zmod2ToBool g.toAdd.1)⟫_ℂ := by
    have hx : xBasisKet (kleinToBits g) = WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
        (xKet (zmod2ToBool g.toAdd.2)).ofLp (fun _ ↦ x 0) *
          (xKet (zmod2ToBool g.toAdd.1)).ofLp (fun _ ↦ x 1)) := by
      ext x; simp only [xBasisKet_apply, Fin.prod_univ_two, kleinToBits_zero, kleinToBits_one,
        xKet_apply, Complex.ofReal_pow]
      rw [sq, ofReal_sqrt_two_inv_sq]; ring_nf; rw [sq, ofReal_sqrt_two_inv_sq]; ring
    rw [xyAdaptedKet2_def, hx, inner_qubitSpace2_factor]; simp
  simp_rw [hk, inner_xyKet_false_xKet]
  rw [show (Finset.univ : Finset KleinFour) = {1, Multiplicative.ofAdd (1, 0),
      Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [toAdd_one, Prod.snd_zero, Prod.fst_zero, zmod2ToBool_zero, Bool.false_eq_true,
    ↓reduceIte, pauliBasisMat_one, toAdd_ofAdd, zmod2ToBool_one, pauliBasisMat_X, pauliBasisMat_Z,
    pauliBasisMat_XZ]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, SU2.coe_rotX,
    SU2.coe_rotZ, pauliXMatC_apply, pauliZMatC_apply, Complex.ofReal_neg]
  rw [show -(-↑α₁ * Complex.I / 2) = Complex.I * ((α₁ : ℂ) / 2) by ring,
    show -↑α₁ * Complex.I / 2 = -Complex.I * ((α₁ : ℂ) / 2) by ring,
    exp_I_div2 α₁, exp_neg_I_div2 α₁]
  fin_cases i <;> fin_cases j <;> simp [neg_div, Real.cos_neg, Real.sin_neg] <;> ring

/-- Exact MPS matrix evaluation in the single-block adapted basis (Eq. 1348):
`mpsBraEval` evaluates `(h ↦ |s₁⟩_{α₁} ⊗ |s₂⟩_{(-1)^{s₁} α₂})` to
`mpsMat h * (rotX (-α₂) * rotZ (-α₁))`. -/
theorem mpsBraEval_xyRef (α₁ α₂ : ℝ) (h : KleinFour) :
    mpsBraEval (kleinLatEquiv.symm
        (xyAdaptedKet2 α₁ α₂ (zmod2ToBool h.toAdd.2) (zmod2ToBool h.toAdd.1))) =
      mpsMat h * ((SU2.rotX (-α₂) * SU2.rotZ (-α₁) : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← blockLeftRep_xyRef α₁ α₂ h, kleinLatEquiv_symm_blockLeftRep, mpsBraEval_leftMul,
    mpsBraEval_xyRef_one, Matrix.mul_smul, mpsMat_def, Matrix.smul_mul]

end SingleBlockTeleportation

/-! ### 4. Adjoint Feedforward, Adapted Lattice Basis, and Gauge Action -/

section AdaptedLatticeBasis

/-- Single-block adjoint representation `u(g) = l̃(g) r̃(g)` on `QubitSpace 2` (Eq. 1531). -/
def blockAdjointRep (g : KleinFour) : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
  blockLeftRep g ∘ₗ blockRightRep g

theorem blockAdjointRep_def (g : KleinFour) :
    blockAdjointRep g = blockLeftRep g ∘ₗ blockRightRep g := by rfl

/-- Sitewise 2-qubit adjoint representation `u_k(g) = l̃_k(g) r̃_k(g)` acting on block `k`
(`evenSite k`, `oddSite k`). -/
def siteBlockAdjointRep {N : ℕ} (k : Fin N) (g : KleinFour) :
    QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  siteBlockLeftRep k g ∘ₗ siteBlockRightRep k g

theorem siteBlockAdjointRep_def {N : ℕ} (k : Fin N) (g : KleinFour) :
    siteBlockAdjointRep k g = siteBlockLeftRep k g ∘ₗ siteBlockRightRep k g := by rfl

private lemma bitFlip_comm_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    bitFlip i (bitFlip j x) = bitFlip j (bitFlip i x) := by
  ext a; by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [bitFlip_eval, hai, haj, hij, hij.symm]

theorem siteBlockAdjointRep_eq {N : ℕ} (k : Fin N) (g : KleinFour) :
    siteBlockAdjointRep k g = (if g.toAdd.1 = 1 then pauliXOp (evenSite k) else LinearMap.id) ∘ₗ
      (if g.toAdd.2 = 1 then pauliXOp (oddSite k) else LinearMap.id) := by
  have hne := evenSite_ne_oddSite k k; ext ψ x
  rw [siteBlockAdjointRep_def, LinearMap.comp_apply, siteBlockLeftRep_def, siteBlockRightRep_def]
  induction g using kleinFour_cases <;>
    simp [bitFlip_comm_of_ne hne, bitFlip_ne _ hne, bitFlip_ne _ hne.symm, bitFlip_same] <;>
    ring_nf <;> cases x (evenSite k) <;> cases x (oddSite k) <;> simp

theorem blockAdjointRep_eq (g : KleinFour) : blockAdjointRep g =
    (if g.toAdd.1 = 1 then pauliXOp 0 else LinearMap.id) ∘ₗ
      (if g.toAdd.2 = 1 then pauliXOp 1 else LinearMap.id) := by
  rw [blockAdjointRep_def, blockLeftRep_def, blockRightRep_def, ← siteBlockAdjointRep_def,
    siteBlockAdjointRep_eq, evenSite_zero, oddSite_zero]

@[simp] theorem siteBlockAdjointRep_one {N : ℕ} (k : Fin N) :
    siteBlockAdjointRep k 1 = LinearMap.id := by simp [siteBlockAdjointRep_def]

@[simp] theorem blockAdjointRep_one : blockAdjointRep 1 = LinearMap.id := by
  simp [blockAdjointRep_def, blockLeftRep_def, blockRightRep_def]

theorem siteBlockAdjointRep_comp {N : ℕ} (k : Fin N) (g₁ g₂ : KleinFour) :
    siteBlockAdjointRep k g₁ ∘ₗ siteBlockAdjointRep k g₂ = siteBlockAdjointRep k (g₁ * g₂) := by
  have hRL (a b : KleinFour) (ϕ : QubitSpace (2 * N)) : siteBlockRightRep k a
      (siteBlockLeftRep k b ϕ) = siteBlockLeftRep k b (siteBlockRightRep k a ϕ) :=
    (LinearMap.congr_fun (siteBlockLeftRep_comm_siteBlockRightRep k k b a) ϕ).symm
  ext ψ; simp only [siteBlockAdjointRep_def, LinearMap.comp_apply]
  rw [hRL, ← LinearMap.comp_apply (siteBlockLeftRep k g₁), siteBlockLeftRep_comp,
    LinearMap.smul_apply, ← LinearMap.comp_apply (siteBlockRightRep k g₁), siteBlockRightRep_comp,
    LinearMap.smul_apply, map_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_smul]

theorem blockAdjointRep_comp (g₁ g₂ : KleinFour) :
    blockAdjointRep g₁ ∘ₗ blockAdjointRep g₂ = blockAdjointRep (g₁ * g₂) := by
  simpa [blockAdjointRep_def, blockLeftRep_def, blockRightRep_def, siteBlockAdjointRep_def] using
    siteBlockAdjointRep_comp (0 : Fin 1) g₁ g₂

/-- Action of `blockAdjointRep g` on `xyAdaptedKet2 α₁ α₂ false false` adapts both angles
`(α₁, α₂) ↦ ((-1)^{g₁} α₁, (-1)^{g₂} α₂)` (Eq. 1548–1554). -/
theorem blockAdjointRep_xyRef (α₁ α₂ : ℝ) (g : KleinFour) :
    blockAdjointRep g (xyAdaptedKet2 α₁ α₂ false false) =
      xyAdaptedKet2 (bitSpin (zmod2ToBool g.toAdd.1) * α₁)
        (bitSpin (zmod2ToBool g.toAdd.2) * α₂) false false := by
  ext x; rw [blockAdjointRep_eq]
  induction g using kleinFour_cases <;> simp [bitFlip_apply, neg_div]

/-- Cumulative feedforward group element $g_{\prec j} = \prod_{r < j} h_r$ (Eq. 1544). -/
def cumFlux {N : ℕ} (hs : Fin N → KleinFour) (j : Fin N) : KleinFour :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ r < j), hs r

theorem cumFlux_def {N : ℕ} (hs : Fin N → KleinFour) (j : Fin N) :
    cumFlux hs j = ∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ r < j), hs r := by rfl

@[simp] theorem cumFlux_zero {N : ℕ} [NeZero N] (hs : Fin N → KleinFour) : cumFlux hs 0 = 1 := by
  simp [cumFlux_def]

theorem cumFlux_succ {N : ℕ} (hs : Fin (N + 1) → KleinFour) (j : Fin N) :
    cumFlux hs j.succ = cumFlux hs j.castSucc * hs j.castSucc := by
  have hflt : Finset.univ.filter (fun r : Fin (N + 1) ↦ r < j.succ) =
      insert j.castSucc (Finset.univ.filter (fun r : Fin (N + 1) ↦ r < j.castSucc)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  rw [cumFlux_def, cumFlux_def, hflt, Finset.prod_insert (by simp), mul_comm]

/-- Adapted single-block measurement ket
$|h\rangle_{U, g_{\prec}} = \tilde{l}(h) u(g_{\prec}) |+_{\alpha_1}, +_{\alpha_2}\rangle$
on `QubitSpace 2` (Eq. 1570). -/
noncomputable def adaptedBlockKet (α₁ α₂ : ℝ) (g_prec h : KleinFour) : QubitSpace 2 :=
  blockLeftRep h (blockAdjointRep g_prec (xyAdaptedKet2 α₁ α₂ false false))

theorem adaptedBlockKet_def (α₁ α₂ : ℝ) (g_prec h : KleinFour) :
    adaptedBlockKet α₁ α₂ g_prec h =
      blockLeftRep h (blockAdjointRep g_prec (xyAdaptedKet2 α₁ α₂ false false)) := by rfl

theorem adaptedBlockKet_eq_xyAdaptedKet2 (α₁ α₂ : ℝ) (g_prec h : KleinFour) :
    adaptedBlockKet α₁ α₂ g_prec h =
      xyAdaptedKet2 (bitSpin (zmod2ToBool g_prec.toAdd.1) * α₁)
        (bitSpin (zmod2ToBool g_prec.toAdd.2) * α₂)
        (zmod2ToBool h.toAdd.2) (zmod2ToBool h.toAdd.1) := by
  rw [adaptedBlockKet_def, blockAdjointRep_xyRef, blockLeftRep_xyRef]

@[simp] theorem adaptedBlockKet_apply (α₁ α₂ : ℝ) (g_prec h : KleinFour) (x : Fin 2 → Bool) :
    (adaptedBlockKet α₁ α₂ g_prec h).ofLp x =
      (xyKet (bitSpin (zmod2ToBool g_prec.toAdd.1) * α₁) (zmod2ToBool h.toAdd.2)).ofLp
          (fun _ ↦ x 0) *
        (xyKet (bitSpin (zmod2ToBool h.toAdd.2) * (bitSpin (zmod2ToBool g_prec.toAdd.2) * α₂))
          (zmod2ToBool h.toAdd.1)).ofLp (fun _ ↦ x 1) := by
  rw [adaptedBlockKet_eq_xyAdaptedKet2, xyAdaptedKet2_def, WithLp.ofLp_toLp]

@[simp] theorem adaptedBlockKet_orthonormal (α₁ α₂ : ℝ) (g_prec h₁ h₂ : KleinFour) :
    ⟪adaptedBlockKet α₁ α₂ g_prec h₁, adaptedBlockKet α₁ α₂ g_prec h₂⟫_ℂ =
      if h₁ = h₂ then 1 else 0 := by
  rw [adaptedBlockKet_eq_xyAdaptedKet2, adaptedBlockKet_eq_xyAdaptedKet2, xyAdaptedKet2_orthonormal]
  simp [← kleinToBitsEquiv.apply_eq_iff_eq, funext_iff, Fin.forall_fin_two]

/-- MPS matrix evaluation associated with an adapted block ket `adaptedBlockKet` (Eq. 1589). -/
noncomputable def adaptedBlockMPSMat (α₁ α₂ : ℝ) (g_prec h : KleinFour) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  mpsBraEval (kleinLatEquiv.symm (adaptedBlockKet α₁ α₂ g_prec h))

theorem adaptedBlockMPSMat_def (α₁ α₂ : ℝ) (g_prec h : KleinFour) :
    adaptedBlockMPSMat α₁ α₂ g_prec h =
      mpsBraEval (kleinLatEquiv.symm (adaptedBlockKet α₁ α₂ g_prec h)) := by rfl

/-- Conjugated MPS matrix formula in the adapted basis (Eq. 1589, repairing index `i → j`):
`adaptedBlockMPSMat α₁ α₂ g_prec h = ε(h, g_prec) • (V_{g_prec} * (A_h * U) * V_{g_prec}⁻¹)`. -/
theorem adaptedBlockMPSMat_eq (α₁ α₂ : ℝ) (g_prec h : KleinFour) :
    adaptedBlockMPSMat α₁ α₂ g_prec h = discreteTorsion (kleinFourCocycle ℂ) h g_prec •
      (pauliBasisMat g_prec * (mpsMat h *
        ((SU2.rotX (-α₂) * SU2.rotZ (-α₁) : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ)) * (pauliBasisMat g_prec)⁻¹) := by
  rw [adaptedBlockMPSMat_def, adaptedBlockKet_def, blockAdjointRep_def, LinearMap.comp_apply,
    kleinLatEquiv_symm_blockLeftRep, kleinLatEquiv_symm_blockLeftRep,
    kleinLatEquiv_symm_blockRightRep, mpsBraEval_leftMul, mpsBraEval_leftMul,
    mpsBraEval_rightInvMul, mpsBraEval_xyRef_one, mpsMat_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc]
  rw [pauliBasisMat_mul_comm h g_prec]
  simp only [Matrix.smul_mul, mul_assoc, smul_comm (1 / 2 : ℂ)]

/-- Global multi-block adapted product basis state
$|\vec{h}\rangle_U = \bigotimes_{j=0}^{N-1} |h_j\rangle_{U, g_{\prec j}}$ in
`QubitSpace (2 * N)` (Eq. 1356, 1570). -/
noncomputable def adaptedBasis {N : ℕ} (α : Fin (2 * N) → ℝ) (hs : Fin N → KleinFour) :
    QubitSpace (2 * N) :=
  WithLp.toLp 2 (fun x : Fin (2 * N) → Bool ↦ ∏ j : Fin N,
    (adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
      (cumFlux hs j) (hs j)).ofLp ![x (evenSite j), x (oddSite j)])

theorem adaptedBasis_def {N : ℕ} (α : Fin (2 * N) → ℝ) (hs : Fin N → KleinFour) :
    adaptedBasis α hs = WithLp.toLp 2 (fun x : Fin (2 * N) → Bool ↦ ∏ j : Fin N,
      (adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
        (cumFlux hs j) (hs j)).ofLp ![x (evenSite j), x (oddSite j)]) := by rfl

@[simp] theorem adaptedBasis_apply {N : ℕ} (α : Fin (2 * N) → ℝ) (hs : Fin N → KleinFour)
    (x : Fin (2 * N) → Bool) :
    (adaptedBasis α hs).ofLp x = ∏ j : Fin N,
      (adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
        (cumFlux hs j) (hs j)).ofLp ![x (evenSite j), x (oddSite j)] := by rfl

private lemma splitQubit2Prod_sum {N : ℕ} (f : (Fin N → (Fin 2 → Bool)) → ℂ) :
    ∑ x : Fin (2 * N) → Bool, f (fun j ↦ ![x (evenSite j), x (oddSite j)]) =
      ∑ y : Fin N → (Fin 2 → Bool), f y := by
  let e : (Fin (2 * N) → Bool) ≃ (Fin N → (Fin 2 → Bool)) :=
    { toFun := fun x j ↦ ![x (evenSite j), x (oddSite j)]
      invFun := fun y a ↦
        y ⟨a.1 / 2, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.1 % 2, Nat.mod_lt _ (by decide)⟩
      left_inv := fun x ↦ funext fun a ↦ by
        rcases Nat.mod_two_eq_zero_or_one a.1 with hm | hm
        · simp [hm, show evenSite ⟨a.1 / 2, Nat.div_lt_of_lt_mul a.isLt⟩ = a by
            ext; simp [evenSite_val]; omega]
        · simp [hm, show oddSite ⟨a.1 / 2, Nat.div_lt_of_lt_mul a.isLt⟩ = a by
            ext; simp [oddSite_val]; omega]
      right_inv := fun y ↦ funext fun j ↦ funext fun i ↦ by
        fin_cases i <;> simp [evenSite_val, oddSite_val, Nat.mul_add_div] }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma inner_adaptedBasis_eq_prod {N : ℕ} (α : Fin (2 * N) → ℝ)
    (hs₁ hs₂ : Fin N → KleinFour) :
    ⟪adaptedBasis α hs₁, adaptedBasis α hs₂⟫_ℂ = ∏ j : Fin N,
      ⟪adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
          (cumFlux hs₁ j) (hs₁ j),
        adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
          (cumFlux hs₂ j) (hs₂ j)⟫_ℂ := by
  let bk (hs : Fin N → KleinFour) (j : Fin N) :=
    adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩) (cumFlux hs j) (hs j)
  rw [PiLp.inner_apply]; simp_rw [show ∀ x : Fin (2 * N) → Bool,
      inner ℂ ((adaptedBasis α hs₁).ofLp x) ((adaptedBasis α hs₂).ofLp x) =
        ∏ j : Fin N, inner ℂ ((bk hs₁ j).ofLp ![x (evenSite j), x (oddSite j)])
          ((bk hs₂ j).ofLp ![x (evenSite j), x (oddSite j)]) from fun x ↦ by
    simp only [RCLike.inner_apply, adaptedBasis_apply, map_prod, ← Finset.prod_mul_distrib, bk]]
  rw [splitQubit2Prod_sum (fun y ↦ ∏ j : Fin N, inner ℂ ((bk hs₁ j).ofLp (y j))
      ((bk hs₂ j).ofLp (y j))),
    ← Fintype.prod_sum (fun j z ↦ inner ℂ ((bk hs₁ j).ofLp z) ((bk hs₂ j).ofLp z))]
  exact Finset.prod_congr rfl fun j _ ↦ (PiLp.inner_apply _ _).symm

/-- Orthonormality of the global adapted basis `adaptedBasis` on `QubitSpace (2 * N)`:
if `hs₁ ≠ hs₂`, the first differing block has matching `cumFlux`, yielding orthogonality. -/
@[simp] theorem adaptedBasis_orthonormal {N : ℕ} (α : Fin (2 * N) → ℝ)
    (hs₁ hs₂ : Fin N → KleinFour) :
    ⟪adaptedBasis α hs₁, adaptedBasis α hs₂⟫_ℂ = if hs₁ = hs₂ then 1 else 0 := by
  rw [inner_adaptedBasis_eq_prod]; by_cases heq : hs₁ = hs₂
  · subst heq; simp only [↓reduceIte]
    exact Finset.prod_eq_one fun j _ ↦ by simp only [adaptedBlockKet_orthonormal, ↓reduceIte]
  · simp only [heq, ↓reduceIte]
    let S : Finset (Fin N) := Finset.univ.filter (fun j ↦ hs₁ j ≠ hs₂ j)
    have hSne : S.Nonempty := let ⟨j, hj⟩ := Function.ne_iff.mp heq; ⟨j, by simp [S, hj]⟩
    have hcum : cumFlux hs₁ (S.min' hSne) = cumFlux hs₂ (S.min' hSne) :=
      Finset.prod_congr rfl fun r hr ↦ by_contra fun hne ↦ absurd (Finset.mem_filter.mp hr).2
        (not_lt_of_ge (S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)))
    refine Finset.prod_eq_zero (Finset.mem_univ (S.min' hSne)) ?_
    rw [hcum, adaptedBlockKet_orthonormal,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp (S.min'_mem hSne)).2]

/-- Completeness of the adapted measurement basis `adaptedBasis α` on `QubitSpace (2 * N)`. -/
theorem eq_sum_inner_adaptedBasis {N : ℕ} (α : Fin (2 * N) → ℝ) (ψ : QubitSpace (2 * N)) :
    ψ = ∑ hs : Fin N → KleinFour, ⟪adaptedBasis α hs, ψ⟫_ℂ • adaptedBasis α hs := by
  have hcard : Fintype.card (Fin N → KleinFour) = Module.finrank ℂ (QubitSpace (2 * N)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool, show Fintype.card KleinFour = 4 by decide,
      show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  let b := basisOfOrthonormalOfCardEqFinrank
    (orthonormal_iff_ite.mpr (adaptedBasis_orthonormal α)) hcard
  have hcoeff (hs₀ : Fin N → KleinFour) : ⟪adaptedBasis α hs₀, ψ⟫_ℂ = b.repr ψ hs₀ := by
    conv_lhs => rw [← b.sum_repr ψ]
    simp only [b, coe_basisOfOrthonormalOfCardEqFinrank, inner_sum, inner_smul_right,
      adaptedBasis_orthonormal, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single hs₀] <;> simp +contextual [eq_comm]
  simp_rw [hcoeff]; simpa [b] using (b.sum_repr ψ).symm

private noncomputable def blockProd {N : ℕ} (f : Fin N → QubitSpace 2) : QubitSpace (2 * N) :=
  WithLp.toLp 2 fun x ↦ ∏ j : Fin N, (f j).ofLp ![x (evenSite j), x (oddSite j)]

private def blockSite {N : ℕ} (k : Fin N) : Fin 2 → Fin (2 * N)
  | 0 => evenSite k
  | 1 => oddSite k

private lemma blockProd_eval_erase {N : ℕ} (f : Fin N → QubitSpace 2) (k : Fin N)
    (x : Fin (2 * N) → Bool) : (blockProd f).ofLp x = (f k).ofLp ![x (evenSite k), x (oddSite k)] *
      ∏ j ∈ Finset.univ.erase k, (f j).ofLp ![x (evenSite j), x (oddSite j)] :=
  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm

private lemma blockProd_update_eval {N : ℕ} (f : Fin N → QubitSpace 2) (k : Fin N)
    (v : QubitSpace 2) (x : Fin (2 * N) → Bool) :
    (blockProd (Function.update f k v)).ofLp x = v.ofLp ![x (evenSite k), x (oddSite k)] *
      ∏ j ∈ Finset.univ.erase k, (f j).ofLp ![x (evenSite j), x (oddSite j)] := by
  rw [blockProd_eval_erase _ k, Function.update_self]; exact congrArg _ (Finset.prod_congr rfl
    fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

private lemma pauliZOp_blockProd {N : ℕ} (f : Fin N → QubitSpace 2) (k : Fin N) (i : Fin 2) :
    pauliZOp (blockSite k i) (blockProd f) =
      blockProd (Function.update f k (pauliZOp i (f k))) := by
  ext x; rw [pauliZOp_apply, blockProd_eval_erase f k, blockProd_update_eval, pauliZOp_apply,
    show ![x (evenSite k), x (oddSite k)] i = x (blockSite k i) by fin_cases i <;> rfl, mul_assoc]

private lemma pauliXOp_blockProd {N : ℕ} (f : Fin N → QubitSpace 2) (k : Fin N) (i : Fin 2) :
    pauliXOp (blockSite k i) (blockProd f) =
      blockProd (Function.update f k (pauliXOp i (f k))) := by
  ext x; rw [pauliXOp_apply, blockProd_eval_erase f k, blockProd_update_eval, pauliXOp_apply]
  have hk : ![bitFlip (blockSite k i) x (evenSite k), bitFlip (blockSite k i) x (oddSite k)] =
      bitFlip i ![x (evenSite k), x (oddSite k)] := by
    fin_cases i <;> ext a <;> fin_cases a <;> simp [blockSite, bitFlip_same,
      bitFlip_ne _ (evenSite_ne_oddSite k k), bitFlip_ne _ (evenSite_ne_oddSite k k).symm,
      bitFlip_ne _ (by decide : (0 : Fin 2) ≠ 1), bitFlip_ne _ (by decide : (1 : Fin 2) ≠ 0)]
  rw [hk]; congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hne : j ≠ k := (Finset.mem_erase.mp hj).1
  fin_cases i <;> simp [blockSite, bitFlip_ne _ (fun h ↦ hne (evenSite_injective h)),
    bitFlip_ne _ (fun h ↦ hne (oddSite_injective h)),
    bitFlip_ne _ (evenSite_ne_oddSite k j).symm, bitFlip_ne _ (evenSite_ne_oddSite j k)]

private lemma siteBlockLeftRep_blockProd {N : ℕ} (f : Fin N → QubitSpace 2)
    (k : Fin N) (g : KleinFour) : siteBlockLeftRep k g (blockProd f) =
      blockProd (Function.update f k (blockLeftRep g (f k))) := by
  rw [siteBlockLeftRep_def, blockLeftRep_def, siteBlockLeftRep_def, evenSite_zero, oddSite_zero]
  simp only [LinearMap.comp_apply]; split_ifs <;> simp [show evenSite k = blockSite k 0 from rfl,
    show oddSite k = blockSite k 1 from rfl, pauliZOp_blockProd, pauliXOp_blockProd]

private lemma siteBlockRightRep_blockProd {N : ℕ} (f : Fin N → QubitSpace 2)
    (k : Fin N) (g : KleinFour) : siteBlockRightRep k g (blockProd f) =
      blockProd (Function.update f k (blockRightRep g (f k))) := by
  rw [siteBlockRightRep_def, blockRightRep_def, siteBlockRightRep_def, evenSite_zero, oddSite_zero]
  simp only [LinearMap.comp_apply]; split_ifs <;> simp [show evenSite k = blockSite k 0 from rfl,
    show oddSite k = blockSite k 1 from rfl, pauliZOp_blockProd, pauliXOp_blockProd]

private lemma blockProd_smul_update {N : ℕ} (f : Fin N → QubitSpace 2) (k : Fin N)
    (c : ℂ) (v : QubitSpace 2) :
    blockProd (Function.update f k (c • v)) = c • blockProd (Function.update f k v) := by
  ext x; simp only [PiLp.smul_apply, smul_eq_mul, blockProd_update_eval]; ring

private lemma block_gauge_local (g h₂ c : KleinFour) (ψ₀ : QubitSpace 2) :
    blockRightRep g (blockLeftRep h₂ (blockAdjointRep c ψ₀)) =
      (((kleinFourCocycle ℂ (h₂ * g⁻¹) g)⁻¹ : ℂˣ) : ℂ) •
        blockLeftRep (h₂ * g⁻¹) (blockAdjointRep (c * g) ψ₀) := by
  have hRL (a b : KleinFour) (ϕ : QubitSpace 2) : blockRightRep a (blockLeftRep b ϕ) =
      blockLeftRep b (blockRightRep a ϕ) :=
    (LinearMap.congr_fun (blockLeftRep_comm_blockRightRep b a) ϕ).symm
  rw [blockAdjointRep_def, blockAdjointRep_def, LinearMap.comp_apply, LinearMap.comp_apply,
    hRL g h₂, hRL g c, ← LinearMap.comp_apply (blockRightRep g), blockRightRep_comp,
    LinearMap.smul_apply, map_smul, map_smul, mul_comm g c]
  have h1 := LinearMap.congr_fun (blockLeftRep_comp (h₂ * g⁻¹) g)
    (blockLeftRep c (blockRightRep (c * g) ψ₀))
  rw [inv_mul_cancel_right, LinearMap.smul_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (blockLeftRep g), blockLeftRep_comp, LinearMap.smul_apply, map_smul,
    mul_comm g c] at h1
  have h2 := congrArg ((((kleinFourCocycle ℂ (h₂ * g⁻¹) g)⁻¹ : ℂˣ) : ℂ) • ·) h1.symm
  rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_smul] at h2
  rw [h2, smul_smul, ← Units.val_mul, ← Units.val_mul, mul_left_comm, inv_mul_cancel, mul_one]

private lemma prod_update_two {N : ℕ} (k : Fin N) (g : KleinFour) (hs : Fin (N + 1) → KleinFour)
    (s : Finset (Fin (N + 1))) (hiff : k.castSucc ∈ s ↔ k.succ ∈ s) :
    ∏ j ∈ s, Function.update (Function.update hs k.castSucc (g * hs k.castSucc))
        k.succ (hs k.succ * g⁻¹) j = ∏ j ∈ s, hs j := by
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  by_cases hmem : k.succ ∈ s
  · have hmem0 : k.castSucc ∈ s.erase k.succ := Finset.mem_erase.mpr ⟨hne, hiff.mpr hmem⟩
    rw [← Finset.mul_prod_erase s _ hmem, ← Finset.mul_prod_erase s _ hmem,
      ← Finset.mul_prod_erase (s.erase k.succ) _ hmem0,
      ← Finset.mul_prod_erase (s.erase k.succ) _ hmem0]
    simp only [Function.update_self, Function.update_of_ne hne, ← mul_assoc]
    refine congrArg₂ (· * ·) (by group) (Finset.prod_congr rfl fun j hj ↦ ?_)
    simp only [Finset.mem_erase] at hj
    rw [Function.update_of_ne hj.2.1, Function.update_of_ne hj.1]
  · exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (fun h : j = k.succ ↦ hmem (h ▸ hj)),
        Function.update_of_ne (fun h : j = k.castSucc ↦ hmem (hiff.mp (h ▸ hj)))]

/-- Stabilizer gauge transformation on the global adapted basis (App. B.1, Eq. 1594–1599,
repairing `h'_{i-1} = g h_i`): applying `siteBlockLeftRep k.castSucc g ∘ siteBlockRightRep k.succ g`
updates `(hs k.castSucc, hs k.succ)` to `(g * hs k.castSucc, hs k.succ * g⁻¹)` up to a unit sign
while preserving total flux. -/
theorem adaptedBasis_stabilizerGauge {N : ℕ} (k : Fin N) (g : KleinFour)
    (α : Fin (2 * (N + 1)) → ℝ) (hs : Fin (N + 1) → KleinFour) :
    let hs' := Function.update (Function.update hs k.castSucc (g * hs k.castSucc))
      k.succ (hs k.succ * g⁻¹)
    siteBlockLeftRep k.castSucc g (siteBlockRightRep k.succ g (adaptedBasis α hs)) =
      ((kleinFourCocycle ℂ g (hs k.castSucc) *
          (kleinFourCocycle ℂ (hs k.succ * g⁻¹) g)⁻¹ : ℂˣ) : ℂ) •
        adaptedBasis α hs' ∧ (∏ j : Fin (N + 1), hs' j) = ∏ j : Fin (N + 1), hs j := by
  intro hs'; have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  have hcum_ne (j : Fin (N + 1)) (hj : j ≠ k.succ) : cumFlux hs' j = cumFlux hs j :=
    prod_update_two k g hs _ (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
        Fin.val_succ]; have hjv : j.1 ≠ k.1 + 1 := fun h ↦ hj (Fin.ext h); omega)
  have hcum_succ : cumFlux hs' k.succ = cumFlux hs k.succ * g := by
    rw [cumFlux_succ, cumFlux_succ, hcum_ne k.castSucc hne]
    simp only [hs', Function.update_of_ne hne, Function.update_self]
    rw [mul_assoc, mul_comm g (hs k.castSucc), ← mul_assoc]
  let f₀ : Fin (N + 1) → QubitSpace 2 := fun j ↦
    adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩) (cumFlux hs j) (hs j)
  let f₁ : Fin (N + 1) → QubitSpace 2 := fun j ↦
    adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩) (cumFlux hs' j) (hs' j)
  have hL : blockLeftRep g (f₀ k.castSucc) = (kleinFourCocycle ℂ g (hs k.castSucc) : ℂ) •
      f₁ k.castSucc := by
    simp only [f₀, f₁, adaptedBlockKet_def]; rw [hcum_ne k.castSucc hne,
      ← LinearMap.comp_apply (blockLeftRep g), blockLeftRep_comp, LinearMap.smul_apply]
    congr 2; simp [hs', Function.update_of_ne hne]
  have hR : blockRightRep g (f₀ k.succ) =
      (((kleinFourCocycle ℂ (hs k.succ * g⁻¹) g)⁻¹ : ℂˣ) : ℂ) • f₁ k.succ := by
    simp only [f₀, f₁, adaptedBlockKet_def]; rw [hcum_succ, block_gauge_local]; congr 2; simp [hs']
  have hother : Function.update (Function.update f₀ k.succ (f₁ k.succ)) k.castSucc
      (f₁ k.castSucc) = f₁ := by
    ext1 j; rcases eq_or_ne j k.castSucc with rfl | hj0; · simp
    rcases eq_or_ne j k.succ with rfl | hj1; · simp [hj0]
    simp [Function.update_of_ne hj0, Function.update_of_ne hj1, f₀, f₁, hs', hcum_ne j hj1]
  refine ⟨?_, prod_update_two k g hs Finset.univ (by simp)⟩
  rw [show adaptedBasis α hs = blockProd f₀ from rfl,
    show adaptedBasis α hs' = blockProd f₁ from rfl, siteBlockRightRep_blockProd,
    siteBlockLeftRep_blockProd, Function.update_of_ne hne, hL, hR, blockProd_smul_update,
    Function.update_comm hne.symm, blockProd_smul_update, Function.update_comm hne, hother,
    smul_smul, Units.val_mul]

end AdaptedLatticeBasis

end Papers.arxiv_2312_00605
