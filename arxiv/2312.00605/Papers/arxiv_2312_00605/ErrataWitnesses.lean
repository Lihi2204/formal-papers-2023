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

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.TwistedFrobeniusCoproduct
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import Papers.arxiv_2312_00605.AdaptiveBasis
public import Papers.arxiv_2312_00605.AppendixTeleportation
public import Papers.arxiv_2312_00605.GaugeHolonomy
public import Papers.arxiv_2312_00605.LocalClusterGates
public import Papers.arxiv_2312_00605.QubitClusterCircuit
public import Papers.arxiv_2312_00605.TuraevAlgebra

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Source Discrepancy Witnesses for `arXiv:2312.00605v1`

Formal counterexamples on genuine mathematical carriers documenting six minor typographical or
normalization slips recorded under `## Formalization Notes` in `Papers/arxiv_2312_00605/README.md`
relative to the compiled LaTeX source of Gabriel Wong's *"Edge modes, extended TQFT, and
measurement based quantum computation"* (`arXiv:2312.00605v1`):
1. **Note 1 (`main.tex:612`)**: `naiveMatterComul 3` (`|q⟩ ↦ ∑ r, |q + r⟩ ⊗ |r⟩`) violates both
   the counit axiom and the Frobenius relation on `AddMonoidAlgebra ℂ (ZMod 3)`.
2. **Note 2 (`main.tex:672`, Eq. 672)**: Repeating the first subscript in
   $V_{g_1} V_{g_1} = b(g_1, g_2) V_{g_1 g_2}$ fails for $g_1 = (1, 0), g_2 = (0, 1)$.
3. **Note 3 (`main.tex:1163–1164`, Eq. 1163–1164)**: Truncating $Q_1$ to $N - 1$ even sites
   fails to commute with the boundary cluster stabilizer $K_3$ at $N = 2$ and fails to act as
   $-1$ on the $(0, 1)$ flux sector at $N = 1$.
4. **Note 4 (`main.tex:938` & `main.tex:1206`, Eq. 938, 1206)**: Omitting the inverse cocycle
   normalization $b(h, h^{-1})^{-1}$ flips the sign of $\Delta(1)$ under the two-site bond action
   at $h = (1, 1) \in \mathrm{KleinFour}$.
5. **Note 5 (`main.tex:1520`, Eq. 1520)**: Omitting the projective Pauli sign in
   $X^{s_4} Z^{s_3} X^{s_2} Z^{s_1} = Z^{s_5} X^{s_6}$ fails at $(s_1, s_2, s_3, s_4) =
   (\mathrm{true}, \mathrm{false}, \mathrm{false}, \mathrm{true})$.
6. **Note 6 (`main.tex:1599`, Eq. 1599)**: Writing $h'_{i-1} = g h_i$ instead of $g h_{i-1}$
   fails to preserve the local pair product $h'_i h'_{i-1}$.
-/

public section

open scoped TensorProduct Matrix InnerProductSpace
open QuantumInformation TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

namespace Papers.arxiv_2312_00605

/-! ### 1. $\mathbb{Z}_3$ Matter Frobenius Comultiplication Sign (`main.tex:612`) -/

/-- Counterexample to the literal `+` comultiplication formula at `main.tex:612` on
`AddMonoidAlgebra ℂ (ZMod 3)`, violating both the counit axiom and the Frobenius identity. -/
theorem erratum_eq612_naive_matterComul :
    (matterCounit 3).rTensor (AddMonoidAlgebra ℂ (ZMod 3))
        (naiveMatterComul 3 (matterKet 3 1)) ≠ 1 ⊗ₜ[ℂ] matterKet 3 1 ∧
      (LinearMap.lTensor (AddMonoidAlgebra ℂ (ZMod 3)) (matterMul 3) ∘ₗ
          (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ
            (naiveMatterComul 3).rTensor (AddMonoidAlgebra ℂ (ZMod 3)))
          (matterKet 3 0 ⊗ₜ[ℂ] matterKet 3 1) ≠
        naiveMatterComul 3 (matterMul 3 (matterKet 3 0 ⊗ₜ[ℂ] matterKet 3 1)) :=
  naiveMatterComul_three_fails_counit_and_frobenius

/-! ### 2. Repeated-Subscript Typo in Projective Law (`main.tex:672`, Eq. 672) -/

/-- Counterexample to the literal repeated-subscript identity
$V_{g_1} V_{g_1} = b(g_1, g_2) V_{g_1 g_2}$ in Eq. (672) at $g_1 = (1, 0), g_2 = (0, 1)$. -/
theorem erratum_eq672_repeated_subscript :
    let g₁ : KleinFour := Multiplicative.ofAdd (1, 0)
    let g₂ : KleinFour := Multiplicative.ofAdd (0, 1)
    pauliBasisMat g₁ * pauliBasisMat g₁ ≠
      (kleinFourCocycle ℂ g₁ g₂ : ℂ) • pauliBasisMat (g₁ * g₂) := by
  dsimp only
  intro h
  have hprod : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) *
      Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) =
      Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) := by
    decide
  have hcoc : kleinFourCocycle ℂ (Multiplicative.ofAdd (1, 0))
      (Multiplicative.ofAdd (0, 1)) = 1 := by
    simp [kleinFourCocycle_def]
  rw [hprod, hcoc] at h
  have h01 := congrFun (congrFun h 0) 1
  simp only [pauliBasisMat_X, pauliBasisMat_XZ, Units.val_one, one_smul,
    Matrix.mul_apply, Fin.sum_univ_two, pauliXMatC_apply, pauliZMatC_apply,
    pauliXMat_apply_zero_zero, pauliXMat_apply_zero_one, pauliXMat_apply_one_one,
    pauliZMat_apply_zero_one, pauliZMat_apply_one_one] at h01
  norm_num at h01

/-! ### 3. Truncated Global SPT Symmetry Charge $Q_1$ (`main.tex:1163–1164`, Eq. 1163–1164) -/

/-- Literal Eq. (1163) truncated symmetry charge $\prod_{k=0}^{N-2} X_{2k}$ omitting the
boundary even qubit $2N - 2$. -/
def truncatedChargeQ1 (N : ℕ) : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  (Finset.univ.filter (fun k : Fin N ↦ k.val < N - 1)).noncommProd
    (fun k ↦ pauliXOp (evenSite k)) (fun _ _ _ _ _ ↦ commute_pauliXOp _ _)

/-- Definitional expansion of `truncatedChargeQ1`. -/
theorem truncatedChargeQ1_def (N : ℕ) :
    truncatedChargeQ1 N =
      (Finset.univ.filter (fun k : Fin N ↦ k.val < N - 1)).noncommProd
        (fun k ↦ pauliXOp (evenSite k)) (fun _ _ _ _ _ ↦ commute_pauliXOp _ _) := by
  unfold truncatedChargeQ1
  rfl

/-- On a 2-qubit ($N = 1$) ring, the empty product `truncatedChargeQ1 1` is the identity map. -/
@[simp] theorem truncatedChargeQ1_one : truncatedChargeQ1 1 = LinearMap.id := by
  have hempty : Finset.univ.filter (fun k : Fin 1 ↦ k.val < 1 - 1) = ∅ := by decide
  rw [truncatedChargeQ1_def]
  simp only [hempty, Finset.noncommProd_empty]
  rfl

private lemma truncatedChargeQ1_two : truncatedChargeQ1 2 = pauliXOp (evenSite (0 : Fin 2)) := by
  have hsing : Finset.univ.filter (fun k : Fin 2 ↦ k.val < 2 - 1) = {(0 : Fin 2)} := by decide
  rw [truncatedChargeQ1_def]
  simp only [hsing, Finset.noncommProd_singleton]

/-- Counterexample to the truncated Eq. (1163) charge $Q_1$: at $N = 2$ it fails to commute
with the boundary stabilizer $K_3$, and at $N = 1$ it fails to give eigenvalue $-1$ on the
$(0, 1)$ flux sector. -/
theorem erratum_eq1163_truncated_chargeQ1 :
    truncatedChargeQ1 2 ∘ₗ clusterStabilizer 2 ⟨3, by decide⟩ ≠
      clusterStabilizer 2 ⟨3, by decide⟩ ∘ₗ truncatedChargeQ1 2 ∧
    truncatedChargeQ1 1 (qubitFluxState 1 (Multiplicative.ofAdd (0, 1))) ≠
      (-1 : ℂ) • qubitFluxState 1 (Multiplicative.ofAdd (0, 1)) := by
  constructor
  · intro h
    have heven : evenSite (0 : Fin 2) = (0 : Fin 4) := by
      ext; simp [evenSite_val]
    have hval := congrArg
      (fun ψ : QubitSpace (2 * 2) ↦ ψ.ofLp ![true, false, false, true])
      (LinearMap.congr_fun h (ket (fun _ : Fin (2 * 2) ↦ false)))
    simp only [truncatedChargeQ1_two, heven, LinearMap.comp_apply, pauliXOp_apply,
      clusterStabilizer_apply, ket_apply] at hval
    have hlhs :
        bitFlip ⟨3, by decide⟩ (bitFlip (0 : Fin 4) ![true, false, false, true]) =
          fun _ : Fin (2 * 2) ↦ false := by
      ext i; fin_cases i <;> decide
    have hrhs :
        bitFlip (0 : Fin 4) (bitFlip ⟨3, by decide⟩ ![true, false, false, true]) =
          fun _ : Fin (2 * 2) ↦ false := by
      ext i; fin_cases i <;> decide
    have hidx1 : (![true, false, false, true] : Fin 4 → Bool) (⟨3, by decide⟩ - 1) = false := by
      decide
    have hidx2 : (![true, false, false, true] : Fin 4 → Bool) (⟨3, by decide⟩ + 1) = true := by
      decide
    have hidx3 :
        bitFlip (0 : Fin 4) ![true, false, false, true] (⟨3, by decide⟩ - 1) = false := by
      decide
    have hidx4 :
        bitFlip (0 : Fin 4) ![true, false, false, true] (⟨3, by decide⟩ + 1) = false := by
      decide
    rw [hlhs, hrhs, hidx1, hidx2, hidx3, hidx4] at hval
    simp only [↓reduceIte, bitSpin_false, bitSpin_true] at hval
    norm_num at hval
  · intro h
    rw [truncatedChargeQ1_one, LinearMap.id_apply] at h
    have hzero : (2 : ℂ) • qubitFluxState 1 (Multiplicative.ofAdd (0, 1)) = 0 := by
      calc (2 : ℂ) • qubitFluxState 1 (Multiplicative.ofAdd (0, 1))
          = qubitFluxState 1 (Multiplicative.ofAdd (0, 1)) +
              qubitFluxState 1 (Multiplicative.ofAdd (0, 1)) := two_smul ℂ _
        _ = qubitFluxState 1 (Multiplicative.ofAdd (0, 1)) +
              (-1 : ℂ) • qubitFluxState 1 (Multiplicative.ofAdd (0, 1)) := by
            conv_lhs => rhs; rw [h]
        _ = 0 := by simp
    have hne := (isNormalizedState_qubitFluxState 1 (Multiplicative.ofAdd (0, 1))).ne_zero
    rcases smul_eq_zero.mp hzero with h2 | hψ
    · norm_num at h2
    · exact hne hψ

/-! ### 4. Unnormalized Right Regular & Bond Gauge Action (`main.tex:938` & `1206`) -/

/-- Unnormalized right action $r_{\mathrm{naive}}(h)(|g\rangle) = b(g, h) |g h^{-1}\rangle$
from Eq. (938), omitting the normalization factor $b(h, h^{-1})^{-1}$. -/
noncomputable def naiveRightAction (h : KleinFour) :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) →ₗ[ℂ]
      twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) :=
  (basis ℂ KleinFour (kleinFourCocycle ℂ)).constr ℂ fun g ↦
    (kleinFourCocycle ℂ g h : ℂ) • of (g * h⁻¹)

/-- Definitional expansion of `naiveRightAction`. -/
theorem naiveRightAction_def (h : KleinFour) :
    naiveRightAction h =
      (basis ℂ KleinFour (kleinFourCocycle ℂ)).constr ℂ fun g ↦
        (kleinFourCocycle ℂ g h : ℂ) • of (g * h⁻¹) := by
  unfold naiveRightAction
  rfl

/-- Basis evaluation of `naiveRightAction`. -/
@[simp] theorem naiveRightAction_of (g h : KleinFour) :
    naiveRightAction h (of g) = (kleinFourCocycle ℂ g h : ℂ) • of (g * h⁻¹) := by
  rw [naiveRightAction_def, ← basis_apply, Module.Basis.constr_basis]

/-- Unnormalized two-site bond gauge action from Eq. (1206). -/
noncomputable def naiveBondAction (h : KleinFour) :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) ⊗[ℂ]
        twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) →ₗ[ℂ]
      twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) ⊗[ℂ]
        twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) :=
  TensorProduct.map (naiveRightAction h) (leftMul ℂ KleinFour (kleinFourCocycle ℂ) h)

/-- Definitional expansion of `naiveBondAction`. -/
theorem naiveBondAction_def (h : KleinFour) :
    naiveBondAction h =
      TensorProduct.map (naiveRightAction h) (leftMul ℂ KleinFour (kleinFourCocycle ℂ) h) := by
  unfold naiveBondAction
  rfl

/-- Pure-tensor evaluation of `naiveBondAction`. -/
@[simp] theorem naiveBondAction_tmul (h : KleinFour)
    (x y : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    naiveBondAction h (x ⊗ₜ[ℂ] y) = naiveRightAction h x ⊗ₜ[ℂ] (of h * y) := by
  rw [naiveBondAction_def, TensorProduct.map_tmul, leftMul_apply]

private lemma naiveRightAction_11_eq_neg_rightInvMul :
    naiveRightAction (Multiplicative.ofAdd (1, 1)) =
      -rightInvMul ℂ KleinFour (kleinFourCocycle ℂ) (Multiplicative.ofAdd (1, 1)) := by
  refine (basis ℂ KleinFour (kleinFourCocycle ℂ)).ext fun g ↦ ?_
  simp only [basis_apply, naiveRightAction_of, LinearMap.neg_apply,
    rightInvMul_of_eq ℂ KleinFour (kleinFourCocycle ℂ)]
  have hinv : (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)))⁻¹ =
      Multiplicative.ofAdd (1, 1) := by
    decide
  have hcoc : kleinFourCocycle ℂ (Multiplicative.ofAdd (1, 1))
      (Multiplicative.ofAdd (1, 1)) = -1 := by
    simp [kleinFourCocycle_def]
  rw [hinv, hcoc]
  simp

private lemma naiveBondAction_11_eq_neg_gaugeAction :
    naiveBondAction (Multiplicative.ofAdd (1, 1)) =
      -gaugeAction ℂ KleinFour (kleinFourCocycle ℂ) (Multiplicative.ofAdd (1, 1)) := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [naiveBondAction_tmul, gaugeAction_tmul, naiveRightAction_11_eq_neg_rightInvMul,
    TensorProduct.neg_tmul]

/-- Counterexample to the unnormalized Eq. (938) & Eq. (1206) gauge action: at
$h = (1, 1) \in \mathrm{KleinFour}$, `naiveBondAction h (coproduct 1) =
  -coproduct 1 ≠ coproduct 1`. -/
theorem erratum_eq1206_unnormalized_right_action :
    let h : KleinFour := Multiplicative.ofAdd (1, 1)
    let Δ1 := coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1
    naiveBondAction h Δ1 = -Δ1 ∧ naiveBondAction h Δ1 ≠ Δ1 := by
  dsimp only
  have hact : naiveBondAction (Multiplicative.ofAdd (1, 1))
      (coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1) =
      -coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1 := by
    rw [naiveBondAction_11_eq_neg_gaugeAction, LinearMap.neg_apply,
      gaugeAction_coproduct ℂ KleinFour (kleinFourCocycle ℂ)]
  refine ⟨hact, fun heq ↦ ?_⟩
  rw [hact] at heq
  have hΔ0 : coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1 = 0 := by
    have h2 : (2 : ℂ) • coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1 = 0 := by
      calc (2 : ℂ) • coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1
          = coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1 +
              coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1 := two_smul ℂ _
        _ = -coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1 +
              coproduct ℂ KleinFour (kleinFourCocycle ℂ) 1 := by conv_lhs => lhs; rw [← heq]
        _ = 0 := neg_add_cancel _
    rcases smul_eq_zero.mp h2 with h20 | h0
    · norm_num at h20
    · exact h0
  have h1 := mul'_comp_coproduct_apply ℂ KleinFour (kleinFourCocycle ℂ)
    (1 : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ))
  rw [hΔ0, map_zero] at h1
  exact one_ne_zero h1.symm

/-! ### 5. Omitted Overall Pauli Sign in Closed-Loop Teleportation (`main.tex:1520`, Eq. 1520) -/

/-- Counterexample to the literal sign-free operator identity
$U_{s_4 s_3 s_2 s_1} = Z^{s_5} X^{s_6}$ in Eq. (1520) at
$(s_1, s_2, s_3, s_4) = (\mathrm{true}, \mathrm{false}, \mathrm{false}, \mathrm{true})$. -/
theorem erratum_eq1520_omitted_pauli_sign :
    let s₁ : Bool := true
    let s₂ : Bool := false
    let s₃ : Bool := false
    let s₄ : Bool := true
    let s₅ : Bool := xor s₁ s₃
    let s₆ : Bool := xor s₂ s₄
    mpsGateOp s₃ s₄ ∘ₗ mpsGateOp s₁ s₂ ≠
      (if s₅ then pauliZOp 0 else LinearMap.id) ∘ₗ
        (if s₆ then pauliXOp 0 else LinearMap.id) := by
  dsimp only
  intro h
  have hs₅ : (true ^^ false) = true := rfl
  have hs₆ : (false ^^ true) = true := rfl
  rw [hs₅, hs₆] at h
  have hval := congrArg
    (fun ψ : QubitSpace 1 ↦ ψ.ofLp (fun _ : Fin 1 ↦ true))
    (LinearMap.congr_fun h (ket (fun _ : Fin 1 ↦ false)))
  simp only [↓reduceIte, LinearMap.comp_apply, mpsGateOp_apply, pauliZOp_apply,
    pauliXOp_apply, ket_apply] at hval
  have hflip : bitFlip (0 : Fin 1) (fun _ : Fin 1 ↦ true) = fun _ : Fin 1 ↦ false := by
    ext i; rw [Subsingleton.elim i 0, bitFlip_same]; rfl
  rw [hflip] at hval
  simp only [Bool.false_and, Bool.true_and, ↓reduceIte, bitSpin_false, bitSpin_true] at hval
  norm_num at hval

/-! ### 6. Stabilizer Update Index Typo in Adapted Basis (`main.tex:1599`, Eq. 1599) -/

/-- Counterexample to the Eq. (1599) stabilizer update index typo $h'_{i-1} = g h_i$, which
fails to preserve the local pair product $h'_i h'_{i-1}$. -/
theorem erratum_eq1599_stabilizer_index_typo :
    let h_prev : KleinFour := 1
    let h_curr : KleinFour := Multiplicative.ofAdd (1, 0)
    let g : KleinFour := Multiplicative.ofAdd (0, 1)
    let h'_curr : KleinFour := h_curr * g⁻¹
    let h'_prev_typo : KleinFour := g * h_curr
    h'_curr * h'_prev_typo ≠ h_curr * h_prev := by
  decide

end Papers.arxiv_2312_00605
