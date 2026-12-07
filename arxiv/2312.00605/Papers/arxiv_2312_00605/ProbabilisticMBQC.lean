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
public import PaperLib.RepresentationTheory.SU2.EulerDecomposition
public import Papers.arxiv_2312_00605.AdaptiveBasis
public import Papers.arxiv_2312_00605.AppendixTeleportation
public import Papers.arxiv_2312_00605.GaugeHolonomy
public import Papers.arxiv_2312_00605.LocalClusterGates
public import Papers.arxiv_2312_00605.OpenClosedMPS
public import Papers.arxiv_2312_00605.QubitClusterCircuit
public import Papers.arxiv_2312_00605.TuraevAlgebra

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup

/-!
# Sections 2.1, 7.1–7.2, and Appendix B.1: Probabilistic MBQC and Generalized Fluxes

Formalization of Section 2.1 (`Eq. 480–497`), Section 7.1 (`Eq. 1273–1288`), Section 7.2
(`Eq. 1295–1427`), and Appendix B.1 (`Eq. 1548–1554`) of Gabriel Wong's *"Edge modes, extended
TQFT, and measurement based quantum computation"* (`arXiv:2312.00605v4`) under standard Lean axioms:
1. **Sec. 7.1**: Programmed lattice resource states `programmedLatticeState`, MPS trace expansion,
   and symmetry-basis flux probabilities `symmetryBasisFluxProb` (`Eq. 1273–1288`).
2. **Sec. 7.2 (Part A)**: $U$-rotated twisted states `rotatedLatticeFluxState`, orthonormality,
   and cluster ring decomposition (`Eq. 1295–1302`).
3. **Sec. 2.1 & Sec. 7.2 (Part B)**: Temporally ordered open-chain measurement output
   `openChainMeasOut`, gate simulation `openChainMeasOut_eq`, and open-chain Born extraction
   `openClusterChain_bornProb_eq` (`Eq. 480–497`, `Eq. 1369–1386`, `Eq. 1548–1554`).
4. **Sec. 7.2 (Part C)**: Closed-circle adapted MPS product `adaptedChainMPSProd`, adapted flux
   sectors `adaptedFluxSectorSubmodule`, and probabilistic MBQC Born extraction
   `adaptedFluxProb_clusterRingState` (`Eq. 1363–1365`, `Eq. 1393–1427`).
5. **Non-vacuity**: Explicit unconditional witness `probabilisticMBQC_nonvacuity` at `N = 2`.
-/

public section

namespace Papers.arxiv_2312_00605

open scoped InnerProductSpace Matrix
open QuantumInformation TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra
open TauCeti hiding SU2

private def kleinSignUnit (u v : KleinFour) : ℤˣ :=
  if u.toAdd.2 = 1 ∧ v.toAdd.1 = 1 then -1 else 1

private lemma kleinFourCocycle_eq_kleinSignUnit (u v : KleinFour) :
    (kleinFourCocycle ℂ u v : ℂ) = ((kleinSignUnit u v : ℤˣ) : ℂ) := by
  rw [kleinFourCocycle_def, kleinSignUnit]; split_ifs <;> simp

private lemma pauliBasisMat_eq_conjTranspose (g : KleinFour) :
    pauliBasisMat g = (kleinFourCocycle ℂ g g : ℂ) • (pauliBasisMat g)ᴴ := by
  rw [pauliBasisMat_conjTranspose, smul_smul, ← Units.val_mul, ← sq, kleinFourCocycle_sq,
    Units.val_one, one_smul]

private lemma norm_intUnit_eq_one (s : ℤˣ) : ‖(s : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-! ### 1. Programming by State Preparation (Sec. 7.1, Eq. 1273–1288) -/

section StatePreparation

/-- $U$-programmed lattice resource state $|U\rangle_{\mathrm{lat}} = \sum_g c_g(U)
|V_g\rangle_{\mathrm{lat}}$ in `QubitSpace (2 * N)` (Eq. 1273–1274). -/
noncomputable def programmedLatticeState (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    QubitSpace (2 * N) :=
  ∑ g : KleinFour, pauliCoeff U g • qubitFluxState N g

theorem programmedLatticeState_def (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    programmedLatticeState N U = ∑ g : KleinFour, pauliCoeff U g • qubitFluxState N g := by rfl

@[simp] theorem programmedLatticeState_pauliBasisMat (N : ℕ) (g : KleinFour) :
    programmedLatticeState N (pauliBasisMat g) = qubitFluxState N g := by
  rw [programmedLatticeState_def]
  simp [pauliCoeff_pauliBasisMat]

@[simp] theorem programmedLatticeState_one (N : ℕ) [NeZero N] :
    programmedLatticeState N 1 = clusterRingState N := by
  rw [← pauliBasisMat_one, programmedLatticeState_pauliBasisMat, qubitFluxState_one]

/-- MPS trace expansion of $|U\rangle_{\mathrm{lat}}$ (Eq. 1275–1277). -/
theorem programmedLatticeState_eq_sum_mpsTrace (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    programmedLatticeState N U = ∑ hs : Fin N → KleinFour,
      (U * (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace •
        latticeBasisKet hs := by
  rw [programmedLatticeState_def]
  simp_rw [qubitFluxState_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun hs _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  have htr : (∑ g : KleinFour, pauliCoeff U g *
      (pauliBasisMat g * (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace) =
      ((∑ g : KleinFour, pauliCoeff U g • pauliBasisMat g) *
        (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htr, ← matrix_eq_sum_pauliCoeff U]

theorem inner_latticeBasisKet_programmedLatticeState (N : ℕ) [NeZero N]
    (hs : Fin N → KleinFour) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ s : ℤˣ, ⟪latticeBasisKet hs, programmedLatticeState N U⟫_ℂ =
      (s : ℂ) * (1 / 2 : ℂ) ^ (N - 1) * pauliCoeff U (latticeFlux hs) := by
  obtain ⟨s, hs_eq⟩ := inner_latticeBasisKet_qubitFluxState_eq N hs (latticeFlux hs)
  simp only [↓reduceIte] at hs_eq
  refine ⟨s, ?_⟩
  rw [programmedLatticeState_def, inner_sum]
  simp_rw [inner_smul_right]
  rw [Finset.sum_eq_single (latticeFlux hs)]
  · rw [hs_eq]; ring
  · intro g _ hg
    rw [inner_latticeBasisKet_qubitFluxState_eq_zero_of_ne (Ne.symm hg), mul_zero]
  · simp

theorem normSq_inner_latticeBasisKet_programmedLatticeState (N : ℕ) [NeZero N]
    (hs : Fin N → KleinFour) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖⟪latticeBasisKet hs, programmedLatticeState N U⟫_ℂ‖ ^ 2 =
      (1 / 4 : ℝ) ^ (N - 1) * ‖pauliCoeff U (latticeFlux hs)‖ ^ 2 := by
  obtain ⟨s, heq⟩ := inner_latticeBasisKet_programmedLatticeState N hs U
  rw [heq, norm_mul, norm_mul, norm_pow, norm_intUnit_eq_one, one_mul, norm_div, norm_one,
    Complex.norm_ofNat, mul_pow, ← pow_mul, mul_comm (N - 1) 2, pow_mul]
  norm_num

theorem isNormalizedState_programmedLatticeState (N : ℕ) [NeZero N]
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    IsNormalizedState (programmedLatticeState N U) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), programmedLatticeState_def, inner_sum]
  simp_rw [sum_inner, inner_smul_left, inner_smul_right, qubitFluxState_orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_comm (starRingEnd ℂ _), Complex.mul_conj']
  have hsum : (∑ g : KleinFour, ((‖pauliCoeff U g‖ : ℂ) ^ 2)) =
      ((∑ g : KleinFour, ‖pauliCoeff U g‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum, sum_normSq_pauliCoeff_eq_one_of_mem_unitaryGroup hU, Complex.ofReal_one]

/-- Symmetry-basis probability of measuring total Klein-four flux `g` on state `ψ`. -/
noncomputable def symmetryBasisFluxProb (N : ℕ) (g : KleinFour) (ψ : QubitSpace (2 * N)) : ℝ :=
  ∑ hs ∈ Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g),
    ‖⟪latticeBasisKet hs, ψ⟫_ℂ‖ ^ 2

theorem symmetryBasisFluxProb_def (N : ℕ) (g : KleinFour) (ψ : QubitSpace (2 * N)) :
    symmetryBasisFluxProb N g ψ =
      ∑ hs ∈ Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g),
        ‖⟪latticeBasisKet hs, ψ⟫_ℂ‖ ^ 2 := by rfl

private def fluxFiberEquiv (N : ℕ) [NeZero N] (g : KleinFour) :
    {hs : Fin N → KleinFour // latticeFlux hs = g} ≃ (Fin (N - 1) → KleinFour) where
  toFun p k := p.1 (k.succ.cast (Nat.sub_add_cancel (NeZero.pos N)))
  invFun ys :=
    ⟨fun j ↦ if hj : j = (0 : Fin N) then g * (∏ k : Fin (N - 1), ys k)⁻¹
      else ys ⟨j.1 - 1, by have := j.isLt; have := Fin.val_ne_of_ne hj; omega⟩, by
      have hN := Nat.sub_add_cancel (NeZero.pos N)
      rw [latticeFlux_def, ← Fintype.prod_equiv (finCongr hN)
        (fun i : Fin ((N - 1) + 1) ↦ if hi : i.cast hN = (0 : Fin N)
          then g * (∏ k : Fin (N - 1), ys k)⁻¹
          else ys ⟨(i.cast hN).1 - 1, by
            have := (i.cast hN).isLt; have := Fin.val_ne_of_ne hi; omega⟩)
        _ (fun _ ↦ rfl), Fin.prod_univ_succ]
      have h0 : ((0 : Fin ((N - 1) + 1)).cast hN : Fin N) = 0 := Fin.ext rfl
      simp only [h0, ↓reduceDIte]
      have hrest : (∏ k : Fin (N - 1), if hk : (k.succ.cast hN : Fin N) = 0
          then g * (∏ r : Fin (N - 1), ys r)⁻¹
          else ys ⟨(k.succ.cast hN).1 - 1, by
            have := (k.succ.cast hN).isLt; have := Fin.val_ne_of_ne hk; omega⟩) =
          ∏ k : Fin (N - 1), ys k :=
        Finset.prod_congr rfl fun k _ ↦ by
          have hne : (k.succ.cast hN : Fin N) ≠ 0 := Fin.ne_of_val_ne (by simp)
          simp only [hne, ↓reduceDIte]; exact congrArg ys (Fin.ext (by simp))
      rw [hrest, mul_assoc, inv_mul_cancel, mul_one]⟩
  left_inv p := Subtype.ext (funext fun j ↦ by
    have hN := Nat.sub_add_cancel (NeZero.pos N)
    by_cases hj : j = (0 : Fin N)
    · subst hj; have hfl := p.2
      rw [latticeFlux_def, ← Fintype.prod_equiv (finCongr hN)
        (fun i : Fin ((N - 1) + 1) ↦ p.1 (i.cast hN)) p.1 (fun _ ↦ rfl),
        Fin.prod_univ_succ] at hfl
      have h0 : ((0 : Fin ((N - 1) + 1)).cast hN : Fin N) = 0 := Fin.ext rfl
      rw [h0] at hfl; simp only [↓reduceDIte]; exact (eq_mul_inv_of_mul_eq hfl).symm
    · simp only [hj, ↓reduceDIte]
      have hne0 : j.1 ≠ 0 := by simpa using Fin.val_ne_of_ne hj
      exact congrArg p.1 (Fin.ext (by simp; omega)))
  right_inv ys := funext fun k ↦ by
    have hN := Nat.sub_add_cancel (NeZero.pos N)
    have hne : (k.succ.cast hN : Fin N) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simp only [hne, ↓reduceDIte]; exact congrArg ys (Fin.ext (by simp))

/-- Cardinality of each Klein-four flux sector on `N ≥ 1` blocks is `4 ^ (N - 1)`. -/
theorem card_filter_latticeFlux_eq (N : ℕ) [NeZero N] (g : KleinFour) :
    (Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g)).card = 4 ^ (N - 1) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fluxFiberEquiv N g),
    Fintype.card_fun, Fintype.card_fin, show Fintype.card KleinFour = 4 by decide]

/-- Born flux distribution of $|U\rangle_{\mathrm{lat}}$ in the symmetry basis (Eq. 1280–1283). -/
theorem symmetryBasisFluxProb_programmedLatticeState (N : ℕ) [NeZero N]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) :
    symmetryBasisFluxProb N g (programmedLatticeState N U) = ‖pauliCoeff U g‖ ^ 2 := by
  rw [symmetryBasisFluxProb_def]
  have hterm : ∑ hs ∈ Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g),
      ‖⟪latticeBasisKet hs, programmedLatticeState N U⟫_ℂ‖ ^ 2 =
      ∑ _hs ∈ Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g),
        (1 / 4 : ℝ) ^ (N - 1) * ‖pauliCoeff U g‖ ^ 2 :=
    Finset.sum_congr rfl fun hs hhs ↦ by
      rw [normSq_inner_latticeBasisKet_programmedLatticeState, (Finset.mem_filter.mp hhs).2]
  rw [hterm, Finset.sum_const, card_filter_latticeFlux_eq, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
  norm_num

/-- Measuring $|\mathcal{C}_{2N}\rangle$ in the symmetry basis yields trivial flux `1` with
probability `1` (`main.tex:1307`). -/
theorem symmetryBasisFluxProb_clusterRingState (N : ℕ) [NeZero N] (g : KleinFour) :
    symmetryBasisFluxProb N g (clusterRingState N) = if g = 1 then 1 else 0 := by
  rw [← programmedLatticeState_one N, symmetryBasisFluxProb_programmedLatticeState,
    ← pauliBasisMat_one, pauliCoeff_pauliBasisMat]
  split_ifs <;> norm_num

end StatePreparation

/-! ### 2. $U$-Rotated Twisted States and Code Subspace (Sec. 7.2 Part A, Eq. 1295–1302) -/

section RotatedTwistedStates

/-- $U$-rotated twisted state $|U^\dagger V_g\rangle_{\mathrm{lat}}$ spanning the code subspace
$\mathcal{H}_{\mathrm{code}}(U)$ (Eq. 1295). -/
noncomputable def rotatedLatticeFluxState (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (g : KleinFour) : QubitSpace (2 * N) :=
  programmedLatticeState N (Uᴴ * pauliBasisMat g)

theorem rotatedLatticeFluxState_def (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) :
    rotatedLatticeFluxState N U g = programmedLatticeState N (Uᴴ * pauliBasisMat g) := by rfl

theorem rotatedLatticeFluxState_eq_sum_mpsTrace (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (g : KleinFour) :
    rotatedLatticeFluxState N U g = ∑ hs : Fin N → KleinFour,
      (Uᴴ * pauliBasisMat g *
        (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace •
          latticeBasisKet hs :=
  programmedLatticeState_eq_sum_mpsTrace N (Uᴴ * pauliBasisMat g)

@[simp] theorem rotatedLatticeFluxState_orthonormal (N : ℕ) [NeZero N]
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (g₁ g₂ : KleinFour) :
    ⟪rotatedLatticeFluxState N U g₁, rotatedLatticeFluxState N U g₂⟫_ℂ =
      if g₁ = g₂ then 1 else 0 := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [rotatedLatticeFluxState_def, rotatedLatticeFluxState_def, programmedLatticeState_def,
    programmedLatticeState_def, inner_sum]
  simp_rw [sum_inner, inner_smul_left, inner_smul_right, qubitFluxState_orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hinner : (∑ h : KleinFour,
      starRingEnd ℂ (pauliCoeff (Uᴴ * pauliBasisMat g₁) h) *
        pauliCoeff (Uᴴ * pauliBasisMat g₂) h) =
      turaevInner (capState (Uᴴ * pauliBasisMat g₁)) (capState (Uᴴ * pauliBasisMat g₂)) := by
    rw [turaevInner_def]
    exact Finset.sum_congr rfl fun h _ ↦ by
      simp_rw [capState_def, pauliCoeff_eq_coeff_symm]
  rw [hinner, turaevInner_capState, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    mul_assoc, ← mul_assoc U, hUU, one_mul, pauliBasisMat_trace_conjTranspose_mul]
  split_ifs <;> norm_num

/-- Expansion of the cluster ring state in the $U$-rotated twisted basis (Eq. 1301). -/
theorem clusterRingState_eq_sum_rotatedLatticeFluxState (N : ℕ) [NeZero N]
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    clusterRingState N = ∑ g : KleinFour, pauliCoeff U g • rotatedLatticeFluxState N U g := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  simp_rw [rotatedLatticeFluxState_def, programmedLatticeState_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hsum : (∑ h : KleinFour, ∑ g : KleinFour,
      pauliCoeff U g • (pauliCoeff (Uᴴ * pauliBasisMat g) h • qubitFluxState N h)) =
      ∑ h : KleinFour, pauliCoeff 1 h • qubitFluxState N h := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    have hpull : (∑ g : KleinFour, pauliCoeff U g * pauliCoeff (Uᴴ * pauliBasisMat g) h) =
        (1 / 2 : ℂ) * ((pauliBasisMat h)ᴴ *
          (Uᴴ * ∑ g : KleinFour, pauliCoeff U g • pauliBasisMat g)).trace := by
      simp_rw [pauliCoeff_def]
      rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
    rw [hpull, ← matrix_eq_sum_pauliCoeff U, hUU, pauliCoeff_def]
  rw [hsum, ← programmedLatticeState_def, programmedLatticeState_one]

theorem inner_rotatedLatticeFluxState_clusterRingState (N : ℕ) [NeZero N]
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (g : KleinFour) :
    ⟪rotatedLatticeFluxState N U g, clusterRingState N⟫_ℂ = pauliCoeff U g := by
  conv_lhs => rw [clusterRingState_eq_sum_rotatedLatticeFluxState N hU]
  rw [inner_sum]
  simp_rw [inner_smul_right, rotatedLatticeFluxState_orthonormal N hU, mul_ite, mul_one, mul_zero]
  simp

end RotatedTwistedStates

/-! ### 3. Temporally Ordered Reference States and Open-Chain Universality (Sec. 2.1, Sec. 7.2) -/

section OpenChainMBQC

/-- Single-qubit unitary operator on `QubitSpace 1` induced by `U : TauCeti.SU2`. -/
noncomputable def su2Op (U : TauCeti.SU2) : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
  singleQubitSpaceEquiv.symm.toLinearMap ∘ₗ
    Matrix.toEuclideanLin (U : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
    singleQubitSpaceEquiv.toLinearMap

theorem su2Op_def (U : TauCeti.SU2) :
    su2Op U = singleQubitSpaceEquiv.symm.toLinearMap ∘ₗ
      Matrix.toEuclideanLin (U : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
      singleQubitSpaceEquiv.toLinearMap := by rfl

@[simp] theorem su2Op_one : su2Op 1 = LinearMap.id := by
  ext ψ i; simp [su2Op_def, Matrix.toLpLin_one]

theorem su2Op_mul (U V : TauCeti.SU2) : su2Op (U * V) = su2Op U ∘ₗ su2Op V := by
  ext ψ i; simp [su2Op_def, Submonoid.coe_mul, Matrix.toLpLin_mul 2 2 2]

private lemma sum_zmod2_pair_fst {ι : Type*} (s : Finset ι) (f : ι → ZMod 2 × ZMod 2) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical induction s using Finset.induction_on <;> simp [*]

private lemma sum_zmod2_pair_snd {ι : Type*} (s : Finset ι) (f : ι → ZMod 2 × ZMod 2) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 := by
  classical induction s using Finset.induction_on <;> simp [*]

/-- Cumulative-flux expansion of `adaptedBlockKet` in terms of `xyAdaptedKet2` and cumulative
ZMod-2 outcome parities (Eq. 486, Eq. 1548–1554). -/
theorem adaptedBlockKet_cumFlux_eq {N : ℕ} (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (j : Fin N) :
    adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
        (cumFlux hs j) (hs j) =
      xyAdaptedKet2
        (bitSpin (zmod2ToBool (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r < j),
          (hs r).toAdd.1)) * α ⟨2 * j.1, by omega⟩)
        (bitSpin (zmod2ToBool (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r < j),
          (hs r).toAdd.2)) * α ⟨2 * j.1 + 1, by omega⟩)
        (zmod2ToBool (hs j).toAdd.2) (zmod2ToBool (hs j).toAdd.1) := by
  rw [adaptedBlockKet_eq_xyAdaptedKet2]
  have h1 : (cumFlux hs j).toAdd.1 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r < j), (hs r).toAdd.1 := by
    rw [cumFlux_def, toAdd_prod, sum_zmod2_pair_fst]
  have h2 : (cumFlux hs j).toAdd.2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r < j), (hs r).toAdd.2 := by
    rw [cumFlux_def, toAdd_prod, sum_zmod2_pair_snd]
  rw [h1, h2]

/-- Open `(2 * N + 1)`-qubit cluster chain state prepared from input state `ψ₀` on wire `0` and
`|+⟩` on wires `1, ..., 2 * N` entangled by nearest-neighbor `CZ` gates. -/
noncomputable def openClusterChainState (N : ℕ) (ψ₀ : QubitSpace 1) : QubitSpace (2 * N + 1) :=
  WithLp.toLp 2 (fun z : Fin (2 * N + 1) → Bool ↦
    (∏ a : Fin (2 * N), (bitSpin (z a.castSucc && z a.succ) : ℂ)) *
      (((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ) * ψ₀.ofLp (fun _ ↦ z 0))

theorem openClusterChainState_def (N : ℕ) (ψ₀ : QubitSpace 1) :
    openClusterChainState N ψ₀ = WithLp.toLp 2 (fun z : Fin (2 * N + 1) → Bool ↦
      (∏ a : Fin (2 * N), (bitSpin (z a.castSucc && z a.succ) : ℂ)) *
        (((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ) * ψ₀.ofLp (fun _ ↦ z 0)) := by rfl

@[simp] theorem openClusterChainState_zero (ψ₀ : QubitSpace 1) :
    openClusterChainState 0 ψ₀ = ψ₀ := by
  ext z
  have hz : (fun _ : Fin 1 ↦ z 0) = z := funext fun i ↦ congrArg z (Subsingleton.elim 0 i)
  simp [openClusterChainState_def, hz]

theorem openClusterChainState_one_eq (ψ₀ : QubitSpace 1) :
    openClusterChainState 1 ψ₀ = cphaseOp 1 2 (cphaseOp 0 1 (embedInPlusPlus ψ₀)) := by
  ext z
  simp only [openClusterChainState_def, WithLp.ofLp_toLp, ofReal_sqrt_two_inv_pow_two_mul,
    pow_one, cphaseOp_apply, embedInPlusPlus_apply]
  rw [Fin.prod_univ_two]; simp; ring

/-- Post-measurement output state on wire `2 * N` after measuring wires `0, ..., 2 * N - 1` of
`openClusterChainState N ψ₀` in `adaptedBasis α hs` (Eq. 1369). -/
noncomputable def openChainMeasOut (N : ℕ) (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (ψ₀ : QubitSpace 1) : QubitSpace 1 :=
  WithLp.toLp 2 (fun z_out : Fin 1 → Bool ↦
    ∑ x : Fin (2 * N) → Bool,
      starRingEnd ℂ ((adaptedBasis α hs).ofLp x) *
        (openClusterChainState N ψ₀).ofLp (Fin.snoc x (z_out 0)))

theorem openChainMeasOut_def (N : ℕ) (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (ψ₀ : QubitSpace 1) :
    openChainMeasOut N α hs ψ₀ = WithLp.toLp 2 (fun z_out : Fin 1 → Bool ↦
      ∑ x : Fin (2 * N) → Bool,
        starRingEnd ℂ ((adaptedBasis α hs).ofLp x) *
          (openClusterChainState N ψ₀).ofLp (Fin.snoc x (z_out 0))) := by rfl

private lemma pauliXMatC_mul_coe_rotX (θ : ℝ) :
    pauliXMatC * (SU2.rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (SU2.rotX θ : Matrix (Fin 2) (Fin 2) ℂ) * pauliXMatC := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliXMatC_apply, SU2.coe_rotX,
      Matrix.of_apply]; norm_num)

private lemma pauliZMatC_mul_coe_rotZ (θ : ℝ) :
    pauliZMatC * (SU2.rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (SU2.rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) * pauliZMatC := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZMatC_apply, SU2.coe_rotZ,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num)

private lemma pauliXMatC_mul_coe_rotZ (θ : ℝ) :
    pauliXMatC * (SU2.rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (SU2.rotZ (-θ) : Matrix (Fin 2) (Fin 2) ℂ) * pauliXMatC := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliXMatC_apply, SU2.coe_rotZ,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Complex.ofReal_neg]
  · norm_num
  · norm_num; congr 1; ring
  · norm_num; congr 1; ring
  · norm_num

private lemma pauliZMatC_mul_coe_rotX (θ : ℝ) :
    pauliZMatC * (SU2.rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (SU2.rotX (-θ) : Matrix (Fin 2) (Fin 2) ℂ) * pauliZMatC := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZMatC_apply, SU2.coe_rotX,
      Matrix.of_apply, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; norm_num)

private lemma adaptedBlockSU2_mul_pauliBasisMat (g : KleinFour) (α₁ α₂ : ℝ) :
    ((SU2.rotX (-(bitSpin (zmod2ToBool g.toAdd.2) * α₂)) *
        SU2.rotZ (-(bitSpin (zmod2ToBool g.toAdd.1) * α₁)) : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) * pauliBasisMat g =
      pauliBasisMat g *
        ((SU2.rotX (-α₂) * SU2.rotZ (-α₁) : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  induction g using kleinFour_cases <;>
    simp only [toAdd_one, toAdd_ofAdd, Prod.fst_zero, Prod.snd_zero, zmod2ToBool_zero,
      zmod2ToBool_one, bitSpin_false, bitSpin_true, one_mul, neg_one_mul, neg_neg,
      pauliBasisMat_one, pauliBasisMat_X, pauliBasisMat_Z, pauliBasisMat_XZ,
      one_mul, mul_one]
  · have h1 : α₁ = -(-α₁) := (neg_neg α₁).symm
    rw [mul_assoc, h1, ← pauliXMatC_mul_coe_rotZ (-α₁), ← mul_assoc,
      ← pauliXMatC_mul_coe_rotX, mul_assoc, neg_neg]
  · have h2 : α₂ = -(-α₂) := (neg_neg α₂).symm
    rw [mul_assoc, ← pauliZMatC_mul_coe_rotZ, ← mul_assoc, h2,
      ← pauliZMatC_mul_coe_rotX (-α₂), mul_assoc, neg_neg]
  · calc ((SU2.rotX α₂ : Matrix (Fin 2) (Fin 2) ℂ) *
          (SU2.rotZ α₁ : Matrix (Fin 2) (Fin 2) ℂ)) * (pauliXMatC * pauliZMatC)
        = (SU2.rotX α₂ : Matrix (Fin 2) (Fin 2) ℂ) *
            ((SU2.rotZ (-(-α₁)) : Matrix (Fin 2) (Fin 2) ℂ) * pauliXMatC) *
            pauliZMatC := by
          rw [neg_neg]; simp only [mul_assoc]
      _ = ((SU2.rotX α₂ : Matrix (Fin 2) (Fin 2) ℂ) * pauliXMatC) *
            ((SU2.rotZ (-α₁) : Matrix (Fin 2) (Fin 2) ℂ) * pauliZMatC) := by
          rw [← pauliXMatC_mul_coe_rotZ (-α₁)]; simp only [mul_assoc]
      _ = pauliXMatC * ((SU2.rotX (-(-α₂)) : Matrix (Fin 2) (Fin 2) ℂ) * pauliZMatC) *
            (SU2.rotZ (-α₁) : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [← pauliXMatC_mul_coe_rotX, ← pauliZMatC_mul_coe_rotZ, neg_neg]
          simp only [mul_assoc]
      _ = (pauliXMatC * pauliZMatC) *
            ((SU2.rotX (-α₂) : Matrix (Fin 2) (Fin 2) ℂ) *
              (SU2.rotZ (-α₁) : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [← pauliZMatC_mul_coe_rotX (-α₂)]; simp only [mul_assoc]

private lemma su2Op_adaptedBlock_comp_pauliGate (g : KleinFour) (α₁ α₂ : ℝ) :
    su2Op (SU2.rotX (-(bitSpin (zmod2ToBool g.toAdd.2) * α₂)) *
        SU2.rotZ (-(bitSpin (zmod2ToBool g.toAdd.1) * α₁))) ∘ₗ pauliGate g =
      pauliGate g ∘ₗ su2Op (SU2.rotX (-α₂) * SU2.rotZ (-α₁)) := by
  have hconj : singleQubitSpaceEquiv.toLinearMap ∘ₗ
      (su2Op (SU2.rotX (-(bitSpin (zmod2ToBool g.toAdd.2) * α₂)) *
          SU2.rotZ (-(bitSpin (zmod2ToBool g.toAdd.1) * α₁))) ∘ₗ pauliGate g) ∘ₗ
      singleQubitSpaceEquiv.symm.toLinearMap =
      singleQubitSpaceEquiv.toLinearMap ∘ₗ
        (pauliGate g ∘ₗ su2Op (SU2.rotX (-α₂) * SU2.rotZ (-α₁))) ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap := by
    have h1 : singleQubitSpaceEquiv.toLinearMap ∘ₗ
        (su2Op (SU2.rotX (-(bitSpin (zmod2ToBool g.toAdd.2) * α₂)) *
            SU2.rotZ (-(bitSpin (zmod2ToBool g.toAdd.1) * α₁))) ∘ₗ pauliGate g) ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap =
        Matrix.toEuclideanLin (((SU2.rotX (-(bitSpin (zmod2ToBool g.toAdd.2) * α₂)) *
            SU2.rotZ (-(bitSpin (zmod2ToBool g.toAdd.1) * α₁)) : TauCeti.SU2) :
              Matrix (Fin 2) (Fin 2) ℂ) * pauliBasisMat g) := by
      ext ψ a
      have hpg := LinearMap.congr_fun (pauliGate_eq_pauliBasisMat g) ψ
      simp only [LinearMap.comp_apply, su2Op_def, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply] at hpg ⊢
      rw [hpg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2]
    have h2 : singleQubitSpaceEquiv.toLinearMap ∘ₗ
        (pauliGate g ∘ₗ su2Op (SU2.rotX (-α₂) * SU2.rotZ (-α₁))) ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap =
        Matrix.toEuclideanLin (pauliBasisMat g *
          ((SU2.rotX (-α₂) * SU2.rotZ (-α₁) : TauCeti.SU2) :
            Matrix (Fin 2) (Fin 2) ℂ)) := by
      ext ψ a
      have hpg := LinearMap.congr_fun (pauliGate_eq_pauliBasisMat g)
        (Matrix.toEuclideanLin ((SU2.rotX (-α₂) * SU2.rotZ (-α₁) : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) ψ)
      simp only [LinearMap.comp_apply, su2Op_def, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply] at hpg ⊢
      rw [hpg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2]
    rw [h1, h2, adaptedBlockSU2_mul_pauliBasisMat]
  refine LinearMap.ext fun ψ ↦ ?_
  have h := LinearMap.congr_fun hconj (singleQubitSpaceEquiv ψ)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply] at h
  exact singleQubitSpaceEquiv.injective h

private lemma cumFlux_castSucc_eq {N : ℕ} (hs : Fin (N + 1) → KleinFour) (r : Fin N) :
    cumFlux hs r.castSucc = cumFlux (fun j : Fin N ↦ hs j.castSucc) r := by
  rw [cumFlux_def, cumFlux_def]
  refine Finset.prod_nbij' (Fin.lastCases ⟨0, Nat.zero_lt_of_lt r.isLt⟩ fun i : Fin N ↦ i)
    (fun i : Fin N ↦ i.castSucc) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    cases j using Fin.lastCases with
    | last => simp [Fin.lt_def] at hj; omega
    | cast i =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.val_castSucc] at hj ⊢
      simpa using hj
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      Fin.val_castSucc] at hi ⊢
    exact hi
  · intro j hj
    cases j using Fin.lastCases with
    | last => simp [Fin.lt_def] at hj; omega
    | cast i => simp
  · intro i _; simp
  · intro j hj
    cases j using Fin.lastCases with
    | last => simp [Fin.lt_def] at hj; omega
    | cast i => simp

private lemma cumFlux_last_eq {N : ℕ} (hs : Fin (N + 1) → KleinFour) :
    cumFlux hs (Fin.last N) = latticeFlux (fun j : Fin N ↦ hs j.castSucc) := by
  cases N with
  | zero => simp [cumFlux_def, latticeFlux_def]
  | succ m =>
    rw [cumFlux_def, latticeFlux_def]
    refine Finset.prod_nbij' (Fin.lastCases (0 : Fin (m + 1)) fun i : Fin (m + 1) ↦ i)
      (fun i : Fin (m + 1) ↦ i.castSucc) ?_ ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro i _; simp
    · intro j hj
      cases j using Fin.lastCases with
      | last => simp [Fin.lt_def] at hj
      | cast i => simp
    · intro i _; simp
    · intro j hj
      cases j using Fin.lastCases with
      | last => simp [Fin.lt_def] at hj
      | cast i => simp

private def snocTwoEquiv (m : ℕ) :
    (Fin m → Bool) × Bool × Bool ≃ (Fin (m + 2) → Bool) where
  toFun p := Fin.snoc (Fin.snoc p.1 p.2.1) p.2.2
  invFun x := (fun i ↦ x i.castSucc.castSucc, x (Fin.last m).castSucc, x (Fin.last (m + 1)))
  left_inv p := by
    rcases p with ⟨x, b₀, b₁⟩
    exact Prod.ext (funext fun i ↦ by simp) (Prod.ext (by simp) (by simp))
  right_inv x := by
    ext i; cases i using Fin.lastCases with
    | last => simp
    | cast j => cases j using Fin.lastCases with | last => simp | cast r => simp

private lemma openChainMeasOut_succ (N : ℕ) (α : Fin (2 * (N + 1)) → ℝ)
    (hs : Fin (N + 1) → KleinFour) (ψ₀ : QubitSpace 1) :
    let α' : Fin (2 * N) → ℝ := fun i ↦ α ⟨i.1, by omega⟩
    let hs' : Fin N → KleinFour := fun j ↦ hs j.castSucc
    let g_prec := latticeFlux hs'
    let h_last := hs (Fin.last N)
    openChainMeasOut (N + 1) α hs ψ₀ =
      xyProjWires01
        (bitSpin (zmod2ToBool g_prec.toAdd.1) * α ⟨2 * N, by omega⟩)
        (bitSpin (zmod2ToBool g_prec.toAdd.2) * α ⟨2 * N + 1, by omega⟩)
        (zmod2ToBool h_last.toAdd.2) (zmod2ToBool h_last.toAdd.1)
        (cphaseOp 1 2 (cphaseOp 0 1 (embedInPlusPlus (openChainMeasOut N α' hs' ψ₀)))) := by
  intro α' hs' g_prec h_last
  ext z_out
  rw [openChainMeasOut_def, WithLp.ofLp_toLp]
  have hsum_eq : (∑ x : Fin (2 * (N + 1)) → Bool,
      starRingEnd ℂ ((adaptedBasis α hs).ofLp x) *
        (openClusterChainState (N + 1) ψ₀).ofLp (Fin.snoc x (z_out 0))) =
      ∑ p : (Fin (2 * N) → Bool) × Bool × Bool,
        starRingEnd ℂ ((adaptedBasis α hs).ofLp (snocTwoEquiv (2 * N) p)) *
          (openClusterChainState (N + 1) ψ₀).ofLp
            (Fin.snoc (snocTwoEquiv (2 * N) p) (z_out 0)) :=
    (Fintype.sum_equiv (snocTwoEquiv (2 * N)) _ _ (fun _ ↦ rfl)).symm
  rw [hsum_eq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b₀; rw [Finset.sum_comm]
  rw [xyProjWires01_apply]
  simp only [cphaseOp_apply, embedInPlusPlus_apply, openChainMeasOut_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
  refine Finset.sum_congr rfl fun x_pre _ ↦ ?_
  have hab : (adaptedBasis α hs).ofLp (snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) =
      (adaptedBasis α' hs').ofLp x_pre *
        (xyAdaptedKet2
          (bitSpin (zmod2ToBool g_prec.toAdd.1) * α ⟨2 * N, by omega⟩)
          (bitSpin (zmod2ToBool g_prec.toAdd.2) * α ⟨2 * N + 1, by omega⟩)
          (zmod2ToBool h_last.toAdd.2) (zmod2ToBool h_last.toAdd.1)).ofLp ![b₀, b₁] := by
    rw [adaptedBasis_apply, Fin.prod_univ_castSucc]
    have hpre : (∏ r : Fin N, (adaptedBlockKet (α ⟨2 * r.castSucc.1, by omega⟩)
        (α ⟨2 * r.castSucc.1 + 1, by omega⟩) (cumFlux hs r.castSucc) (hs r.castSucc)).ofLp
          ![(snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) (evenSite r.castSucc),
            (snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) (oddSite r.castSucc)]) =
        (adaptedBasis α' hs').ofLp x_pre := by
      rw [adaptedBasis_apply]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hev : (snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) (evenSite r.castSucc) =
          x_pre (evenSite r) := by
        rw [show (evenSite r.castSucc : Fin (2 * (N + 1))) =
          (evenSite r).castSucc.castSucc from Fin.ext (by simp [evenSite_val])]
        simp [snocTwoEquiv]
      have hodd : (snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) (oddSite r.castSucc) =
          x_pre (oddSite r) := by
        rw [show (oddSite r.castSucc : Fin (2 * (N + 1))) =
          (oddSite r).castSucc.castSucc from Fin.ext (by simp [oddSite_val])]
        simp [snocTwoEquiv]
      rw [cumFlux_castSucc_eq, hev, hodd]; rfl
    have hevL : (snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) (evenSite (Fin.last N)) = b₀ := by
      rw [show (evenSite (Fin.last N) : Fin (2 * (N + 1))) = (Fin.last (2 * N)).castSucc from
        Fin.ext (by simp)]; simp [snocTwoEquiv]
    have hoddL : (snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) (oddSite (Fin.last N)) = b₁ := by
      rw [show (oddSite (Fin.last N) : Fin (2 * (N + 1))) = Fin.last (2 * N + 1) from
        Fin.ext (by simp)]; simp [snocTwoEquiv]
    rw [hpre, cumFlux_last_eq, hevL, hoddL, adaptedBlockKet_eq_xyAdaptedKet2]; rfl
  let z_pre : Fin (2 * N + 1) → Bool := Fin.snoc x_pre b₀
  have hst : (openClusterChainState (N + 1) ψ₀).ofLp
      (Fin.snoc (snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) (z_out 0)) =
      (bitSpin (b₀ && b₁) : ℂ) * (bitSpin (b₁ && z_out 0) : ℂ) * (2⁻¹ : ℂ) *
        (openClusterChainState N ψ₀).ofLp z_pre := by
    rw [openClusterChainState_def, openClusterChainState_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    let z_full : Fin (2 * (N + 1) + 1) → Bool :=
      Fin.snoc (snocTwoEquiv (2 * N) (x_pre, b₀, b₁)) (z_out 0)
    have hprod_split : (∏ a : Fin (2 * (N + 1)),
        (bitSpin (z_full a.castSucc && z_full a.succ) : ℂ)) =
        (∏ a : Fin (2 * N), (bitSpin (z_pre a.castSucc && z_pre a.succ) : ℂ)) *
          (bitSpin (b₀ && b₁) : ℂ) * (bitSpin (b₁ && z_out 0) : ℂ) := by
      have h2N : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [Fintype.prod_equiv (finCongr h2N)
          (fun a : Fin (2 * (N + 1)) ↦
            (bitSpin (z_full a.castSucc && z_full a.succ) : ℂ))
          (fun a : Fin ((2 * N + 1) + 1) ↦
            (bitSpin (z_full (a.cast h2N).castSucc && z_full (a.cast h2N).succ) : ℂ))
          (fun _ ↦ rfl),
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have h0 : z_full (((Fin.last (2 * N)).castSucc.cast h2N).castSucc) = b₀ := by
        rw [show (((Fin.last (2 * N)).castSucc.cast h2N).castSucc : Fin (2 * (N + 1) + 1)) =
          (Fin.last (2 * N)).castSucc.castSucc from Fin.ext (by simp)]
        simp [z_full, snocTwoEquiv]
      have h1 : z_full (((Fin.last (2 * N)).castSucc.cast h2N).succ) = b₁ := by
        rw [show (((Fin.last (2 * N)).castSucc.cast h2N).succ : Fin (2 * (N + 1) + 1)) =
          (Fin.last (2 * N + 1)).castSucc from Fin.ext (by simp)]
        simp [z_full, snocTwoEquiv]
      have h2 : z_full (((Fin.last (2 * N + 1)).cast h2N).castSucc) = b₁ := by
        rw [show (((Fin.last (2 * N + 1)).cast h2N).castSucc : Fin (2 * (N + 1) + 1)) =
          (Fin.last (2 * N + 1)).castSucc from Fin.ext (by simp)]
        simp [z_full, snocTwoEquiv]
      have h3 : z_full (((Fin.last (2 * N + 1)).cast h2N).succ) = z_out 0 := by
        rw [show (((Fin.last (2 * N + 1)).cast h2N).succ : Fin (2 * (N + 1) + 1)) =
          Fin.last (2 * (N + 1)) from Fin.ext (by simp; omega)]
        simp [z_full]
      have hpre_prod : (∏ a : Fin (2 * N),
          (bitSpin (z_full ((a.castSucc.castSucc.cast h2N).castSucc) &&
            z_full ((a.castSucc.castSucc.cast h2N).succ)) : ℂ)) =
          ∏ a : Fin (2 * N), (bitSpin (z_pre a.castSucc && z_pre a.succ) : ℂ) := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        have ha1 : z_full ((a.castSucc.castSucc.cast h2N).castSucc) = z_pre a.castSucc := by
          rw [show ((a.castSucc.castSucc.cast h2N).castSucc : Fin (2 * (N + 1) + 1)) =
            a.castSucc.castSucc.castSucc from Fin.ext (by simp)]
          simp [z_full, z_pre, snocTwoEquiv, Fin.snoc_castSucc]
        have ha2 : z_full ((a.castSucc.castSucc.cast h2N).succ) = z_pre a.succ := by
          by_cases ha : a.1 + 1 = 2 * N
          · have hL1 : ((a.castSucc.castSucc.cast h2N).succ : Fin (2 * (N + 1) + 1)) =
              (Fin.last (2 * N)).castSucc.castSucc := Fin.ext (by simp; omega)
            have hL2 : a.succ = Fin.last (2 * N) := Fin.ext (by simp; omega)
            rw [hL1, hL2]; simp [z_full, z_pre, snocTwoEquiv]
          · let b : Fin (2 * N) := ⟨a.1 + 1, by omega⟩
            have hC1 : ((a.castSucc.castSucc.cast h2N).succ : Fin (2 * (N + 1) + 1)) =
              b.castSucc.castSucc.castSucc := Fin.ext (by simp [b])
            have hC2 : a.succ = b.castSucc := Fin.ext (by simp [b])
            rw [hC1, hC2]; simp [z_full, z_pre, snocTwoEquiv, Fin.snoc_castSucc]
        rw [ha1, ha2]
      rw [h0, h1, h2, h3, hpre_prod]
    have hpow : (((Real.sqrt 2)⁻¹ ^ (2 * (N + 1)) : ℝ) : ℂ) =
        (((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ) * (2⁻¹ : ℂ) := by
      rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add, sq, Complex.ofReal_mul,
        Complex.ofReal_mul, ofReal_sqrt_two_inv_sq]
    have hinit : ψ₀.ofLp (fun _ ↦ z_full 0) = ψ₀.ofLp (fun _ ↦ z_pre 0) :=
      congrArg ψ₀.ofLp (funext fun _ ↦ by
        rw [← Fin.castSucc_zero]; simp [z_full, z_pre, snocTwoEquiv])
    rw [hprod_split, hpow, hinit]; ring
  rw [hab, hst, map_mul, xyAdaptedKet2_apply, map_mul, map_mul, map_mul, map_mul,
    ← Complex.exp_conj, ← Complex.exp_conj]
  simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
    neg_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf; rw [sq, ofReal_sqrt_two_inv_sq]; ring

/-- Open-chain gate teleportation theorem (Eq. 1369): measuring the first `2 * N` qubits of the
open cluster chain in the adapted basis implements `eulerZXProd N (-α)` up to the Pauli byproduct
`pauliGate (latticeFlux hs)` and a `±1` sign. -/
theorem openChainMeasOut_eq (N : ℕ) (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (ψ₀ : QubitSpace 1) :
    ∃ s : ℤˣ, openChainMeasOut N α hs ψ₀ =
      (s : ℂ) • (1 / 2 : ℂ) ^ N • pauliGate (latticeFlux hs) (su2Op (eulerZXProd N (-α)) ψ₀) := by
  induction N with
  | zero =>
    refine ⟨1, ?_⟩
    ext z_out
    have h0 : (Finset.univ : Finset (Fin (2 * 0) → Bool)) = {fun _ ↦ false} := by
      ext x; simp [funext_iff]
    have hsnoc : Fin.snoc (fun _ : Fin (2 * 0) ↦ false) (z_out 0) = z_out :=
      funext fun i ↦ by fin_cases i; rfl
    have hfl : latticeFlux hs = 1 := by simp [latticeFlux_def]
    rw [openChainMeasOut_def, WithLp.ofLp_toLp, h0, Finset.sum_singleton, adaptedBasis_def,
      hsnoc, hfl]
    simp
  | succ N ih =>
    let α' : Fin (2 * N) → ℝ := fun i ↦ α ⟨i.1, by omega⟩
    let hs' : Fin N → KleinFour := fun j ↦ hs j.castSucc
    let g_prec := latticeFlux hs'
    let h_last := hs (Fin.last N)
    obtain ⟨s_ih, hs_ih⟩ := ih α' hs'
    have hstep := openChainMeasOut_succ N α hs ψ₀
    dsimp only at hstep
    rw [hstep, xyBlockGate_eq, hs_ih, mpsGateOp_eq_pauliGate,
      boolToZMod2_zmod2ToBool, boolToZMod2_zmod2ToBool]
    have hkl : Multiplicative.ofAdd (h_last.toAdd.1, h_last.toAdd.2) = h_last :=
      Multiplicative.toAdd.injective rfl
    rw [hkl, map_smul, map_smul, map_smul, map_smul]
    have hcomm := LinearMap.congr_fun
      (su2Op_adaptedBlock_comp_pauliGate g_prec (α ⟨2 * N, by omega⟩) (α ⟨2 * N + 1, by omega⟩))
      (su2Op (eulerZXProd N (-α')) ψ₀)
    dsimp only [g_prec, hs'] at hcomm
    simp only [LinearMap.comp_apply] at hcomm
    rw [← su2Op_def, hcomm, ← LinearMap.comp_apply (pauliGate h_last), pauliGate_comp,
      LinearMap.smul_apply, ← LinearMap.comp_apply (su2Op _), ← su2Op_mul]
    have heul : (SU2.rotX (-α ⟨2 * N + 1, by omega⟩) *
        SU2.rotZ (-α ⟨2 * N, by omega⟩)) * eulerZXProd N (-α') =
        eulerZXProd (N + 1) (-α) := by rw [eulerZXProd_succ]; rfl
    have hflux : h_last * g_prec = latticeFlux hs := by
      dsimp only [g_prec, h_last, hs']
      rw [latticeFlux_def, latticeFlux_def, Fin.prod_univ_castSucc, mul_comm]
    rw [heul, hflux, kleinFourCocycle_eq_kleinSignUnit]
    refine ⟨s_ih * kleinSignUnit h_last g_prec, ?_⟩
    rw [smul_smul, smul_smul, smul_smul, smul_smul, Units.val_mul, Int.cast_mul, pow_succ]
    congr 1; ring

/-- Full `(2 * N + 1)`-qubit adapted measurement ket $|\vec{h}\rangle_U \otimes
|s_{\mathrm{out}}\rangle_X$. -/
noncomputable def adaptedChainFullKet (N : ℕ) (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (s_out : Bool) : QubitSpace (2 * N + 1) :=
  WithLp.toLp 2 (fun z : Fin (2 * N + 1) → Bool ↦
    (adaptedBasis α hs).ofLp (fun a : Fin (2 * N) ↦ z a.castSucc) *
      (xKet s_out).ofLp (fun _ ↦ z (Fin.last (2 * N))))

theorem adaptedChainFullKet_def (N : ℕ) (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (s_out : Bool) :
    adaptedChainFullKet N α hs s_out = WithLp.toLp 2 (fun z : Fin (2 * N + 1) → Bool ↦
      (adaptedBasis α hs).ofLp (fun a : Fin (2 * N) ↦ z a.castSucc) *
        (xKet s_out).ofLp (fun _ ↦ z (Fin.last (2 * N)))) := by rfl

/-- Classical side-processed open-chain output bit $\mathbf{a} = s_{2N+1} \oplus
\sum_{j} h_{j, 2}$ (Eq. 1373). -/
def openChainOutputBit {N : ℕ} (hs : Fin N → KleinFour) (s_out : Bool) : Bool :=
  xor s_out (zmod2ToBool (latticeFlux hs).toAdd.2)

private lemma inner_xKet_pauliXOp (s : Bool) (ψ : QubitSpace 1) :
    ⟪xKet s, pauliXOp 0 ψ⟫_ℂ = (bitSpin s : ℂ) * ⟪xKet s, ψ⟫_ℂ := by
  let eFlip : (Fin 1 → Bool) ≃ (Fin 1 → Bool) :=
    { toFun := bitFlip 0
      invFun := bitFlip 0
      left_inv := bitFlip_involutive 0
      right_inv := bitFlip_involutive 0 }
  have heFlip : ∀ z, eFlip z = bitFlip 0 z := fun _ ↦ rfl
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Fintype.sum_equiv eFlip _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hfl : bitFlip (0 : Fin 1) z = fun _ ↦ !z 0 :=
    funext fun i ↦ by rw [Subsingleton.elim i 0, bitFlip_same]
  simp only [heFlip, RCLike.inner_apply, pauliXOp_apply, bitFlip_involutive 0 z]
  simp only [hfl, xKet_apply, map_mul, Complex.conj_ofReal]
  cases s <;> cases z 0 <;> simp

private lemma inner_xKet_pauliZOp (s : Bool) (ψ : QubitSpace 1) :
    ⟪xKet s, pauliZOp 0 ψ⟫_ℂ = ⟪xKet (!s), ψ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [RCLike.inner_apply, pauliZOp_apply, xKet_apply, map_mul, Complex.conj_ofReal]
  cases s <;> cases z 0 <;> simp

private lemma inner_xKet_pauliGate (s_out : Bool) (g : KleinFour) (ϕ : QubitSpace 1) :
    ∃ s : ℤˣ, ⟪xKet s_out, pauliGate g ϕ⟫_ℂ =
      (s : ℂ) * ⟪xKet (xor s_out (zmod2ToBool g.toAdd.2)), ϕ⟫_ℂ := by
  rw [pauliGate_def, LinearMap.comp_apply]
  have h1 : ∀ ψ : QubitSpace 1, ⟪xKet s_out, (if g.toAdd.1 =
      1 then pauliXOp 0 else LinearMap.id) ψ⟫_ℂ =
      ((if g.toAdd.1 = 1 then (if s_out then (-1 : ℤˣ) else 1) else 1 : ℤˣ) : ℂ) *
        ⟪xKet s_out, ψ⟫_ℂ := by
    intro ψ; split_ifs with hg1 hs1
    · rw [inner_xKet_pauliXOp, hs1]; simp
    · rw [inner_xKet_pauliXOp, Bool.eq_false_of_ne_true hs1]; simp
    · simp
  refine ⟨if g.toAdd.1 = 1 then (if s_out then (-1 : ℤˣ) else 1) else 1, ?_⟩
  rw [h1]
  congr 1
  induction hg2 : g.toAdd.2 using zmod2_cases
  · simp
  · simp only [↓reduceIte, zmod2ToBool_one, Bool.xor_true, inner_xKet_pauliZOp]

/-- Single-trajectory Born amplitude squared in open-chain MBQC (Eq. 1383–1386). -/
theorem normSq_inner_adaptedChainFullKet_openClusterChainState (N : ℕ) (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (s_out : Bool) (ψ₀ : QubitSpace 1) :
    ‖⟪adaptedChainFullKet N α hs s_out, openClusterChainState N ψ₀⟫_ℂ‖ ^ 2 =
      (1 / 4 : ℝ) ^ N *
        ‖⟪xKet (openChainOutputBit hs s_out), su2Op (eulerZXProd N (-α)) ψ₀⟫_ℂ‖ ^ 2 := by
  let eSnoc : (Fin (2 * N) → Bool) × Bool ≃ (Fin (2 * N + 1) → Bool) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun z ↦ (fun a ↦ z a.castSucc, z (Fin.last (2 * N)))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun z ↦ by
        ext i; cases i using Fin.lastCases with | last => simp | cast a => simp }
  have hinner : ⟪adaptedChainFullKet N α hs s_out, openClusterChainState N ψ₀⟫_ℂ =
      ⟪xKet s_out, openChainMeasOut N α hs ψ₀⟫_ℂ := by
    rw [PiLp.inner_apply, ← Fintype.sum_equiv eSnoc
      (fun p : (Fin (2 * N) → Bool) × Bool ↦
        inner ℂ ((adaptedChainFullKet N α hs s_out).ofLp (eSnoc p))
          ((openClusterChainState N ψ₀).ofLp (eSnoc p)))
      _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm, PiLp.inner_apply,
      ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
        (fun b : Bool ↦ inner ℂ ((xKet s_out).ofLp (fun _ ↦ b))
          ((openChainMeasOut N α hs ψ₀).ofLp (fun _ ↦ b)))
        _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [RCLike.inner_apply, adaptedChainFullKet_def, openChainMeasOut_def,
      WithLp.ofLp_toLp, eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, map_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  obtain ⟨s₁, hs₁⟩ := openChainMeasOut_eq N α hs ψ₀
  obtain ⟨s₂, hs₂⟩ := inner_xKet_pauliGate s_out (latticeFlux hs) (su2Op (eulerZXProd N (-α)) ψ₀)
  rw [hinner, hs₁, inner_smul_right, inner_smul_right, hs₂]
  have hval : (s₁ : ℂ) * ((1 / 2 : ℂ) ^ N *
      ((s₂ : ℂ) * ⟪xKet (xor s_out (zmod2ToBool (latticeFlux hs).toAdd.2)),
        su2Op (eulerZXProd N (-α)) ψ₀⟫_ℂ)) =
      ((s₁ * s₂ : ℤˣ) : ℂ) * (1 / 2 : ℂ) ^ N *
        ⟪xKet (openChainOutputBit hs s_out), su2Op (eulerZXProd N (-α)) ψ₀⟫_ℂ := by
    rw [openChainOutputBit, Units.val_mul, Int.cast_mul]; ring
  rw [hval, norm_mul, norm_mul, norm_pow, norm_intUnit_eq_one, one_mul, norm_div, norm_one,
    Complex.norm_ofNat, mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
  norm_num

/-- Open-chain MBQC Born rule (Eq. 496, Eq. 1377): summing over all measurement trajectories with
classical output bit `a` reproduces `‖⟪xKet a, su2Op (eulerZXProd N (-α)) ψ₀⟫_ℂ‖ ^ 2`. -/
theorem openClusterChain_bornProb_eq (N : ℕ) (α : Fin (2 * N) → ℝ)
    (ψ₀ : QubitSpace 1) (a : Bool) :
    (∑ p ∈ (Finset.univ : Finset ((Fin N → KleinFour) × Bool)).filter
        (fun p ↦ openChainOutputBit p.1 p.2 = a),
      ‖⟪adaptedChainFullKet N α p.1 p.2, openClusterChainState N ψ₀⟫_ℂ‖ ^ 2) =
      ‖⟪xKet a, su2Op (eulerZXProd N (-α)) ψ₀⟫_ℂ‖ ^ 2 := by
  have hsum : (∑ p ∈ (Finset.univ : Finset ((Fin N → KleinFour) × Bool)).filter
      (fun p ↦ openChainOutputBit p.1 p.2 = a),
      ‖⟪adaptedChainFullKet N α p.1 p.2, openClusterChainState N ψ₀⟫_ℂ‖ ^ 2) =
      ∑ hs : Fin N → KleinFour,
        (1 / 4 : ℝ) ^ N * ‖⟪xKet a, su2Op (eulerZXProd N (-α)) ψ₀⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_nbij' (fun p ↦ p.1)
      (fun hs ↦ (hs, xor a (zmod2ToBool (latticeFlux hs).toAdd.2))) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro hs _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [openChainOutputBit]
    · intro p hp
      have hbit := (Finset.mem_filter.mp hp).2
      rw [openChainOutputBit] at hbit
      exact Prod.ext rfl (by rw [← hbit]; simp)
    · intro _ _; rfl
    · intro p hp
      rw [normSq_inner_adaptedChainFullKet_openClusterChainState, (Finset.mem_filter.mp hp).2]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card KleinFour = 4 by decide, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow]
  norm_num

/-- Universality of open-chain 1D MBQC for arbitrary `U : TauCeti.SU2` at depth `N ≥ 2`. -/
theorem exists_openClusterChain_angles_simulating_su2 (U : TauCeti.SU2) {N : ℕ} (hN : 2 ≤ N) :
    ∃ α : Fin (2 * N) → ℝ, ∀ (ψ₀ : QubitSpace 1) (a : Bool),
      (∑ p ∈ (Finset.univ : Finset ((Fin N → KleinFour) × Bool)).filter
          (fun p ↦ openChainOutputBit p.1 p.2 = a),
        ‖⟪adaptedChainFullKet N α p.1 p.2, openClusterChainState N ψ₀⟫_ℂ‖ ^ 2) =
        ‖⟪xKet a, su2Op U ψ₀⟫_ℂ‖ ^ 2 := by
  obtain ⟨β, hβ⟩ := exists_eulerZXProd_eq U hN
  refine ⟨-β, fun ψ₀ a ↦ ?_⟩
  simp only [neg_neg, ← hβ, openClusterChain_bornProb_eq]

end OpenChainMBQC

/-! ### 4. Closed-Circle Adapted MPS Product, Flux Sectors, and Born Extraction (Sec. 7.2 Part C) -/

section ClosedCircleProbabilisticMBQC

/-- Ordered product of adapted MPS matrices $\mathbf{A}_{h_{N-1}} \cdots \mathbf{A}_{h_0}$
along a closed ring (Eq. 1363, 1393). -/
noncomputable def adaptedChainMPSProd {N : ℕ} (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun k : Fin N ↦
    adaptedBlockMPSMat (α ⟨2 * (Fin.rev k).1, by omega⟩) (α ⟨2 * (Fin.rev k).1 + 1, by omega⟩)
      (cumFlux hs (Fin.rev k)) (hs (Fin.rev k))).prod

theorem adaptedChainMPSProd_def {N : ℕ} (α : Fin (2 * N) → ℝ) (hs : Fin N → KleinFour) :
    adaptedChainMPSProd α hs = (List.ofFn fun k : Fin N ↦
      adaptedBlockMPSMat (α ⟨2 * (Fin.rev k).1, by omega⟩) (α ⟨2 * (Fin.rev k).1 + 1, by omega⟩)
        (cumFlux hs (Fin.rev k)) (hs (Fin.rev k))).prod := by rfl

/-- Factorization of the closed-circle adapted MPS product into the byproduct Pauli operator
`pauliBasisMat (latticeFlux hs)` and `eulerZXProd N (-α)` (Eq. 1363–1365). -/
theorem adaptedChainMPSProd_eq {N : ℕ} (α : Fin (2 * N) → ℝ) (hs : Fin N → KleinFour) :
    ∃ s : ℤˣ, adaptedChainMPSProd α hs =
      ((1 / 2 : ℂ) ^ N * (s : ℂ)) •
        (pauliBasisMat (latticeFlux hs) *
          ((eulerZXProd N (-α) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  induction N with
  | zero => refine ⟨1, by simp [adaptedChainMPSProd_def, latticeFlux_def]⟩
  | succ N ih =>
    let α' : Fin (2 * N) → ℝ := fun i ↦ α ⟨i.1, by omega⟩
    let hs' : Fin N → KleinFour := fun j ↦ hs j.castSucc
    let g_prec := latticeFlux hs'
    let h_last := hs (Fin.last N)
    obtain ⟨s_ih, hs_ih⟩ := ih α' hs'
    have hsplit : adaptedChainMPSProd α hs =
        adaptedBlockMPSMat (α ⟨2 * N, by omega⟩) (α ⟨2 * N + 1, by omega⟩)
          g_prec h_last * adaptedChainMPSProd α' hs' := by
      rw [adaptedChainMPSProd_def, adaptedChainMPSProd_def, List.ofFn_succ, List.prod_cons]
      have hhead : adaptedBlockMPSMat (α ⟨2 * (Fin.rev (0 : Fin (N + 1))).1, by omega⟩)
          (α ⟨2 * (Fin.rev (0 : Fin (N + 1))).1 + 1, by omega⟩)
          (cumFlux hs (Fin.rev (0 : Fin (N + 1)))) (hs (Fin.rev (0 : Fin (N + 1)))) =
          adaptedBlockMPSMat (α ⟨2 * N, by omega⟩) (α ⟨2 * N + 1, by omega⟩) g_prec h_last := by
        have hrev0 : Fin.rev (0 : Fin (N + 1)) = Fin.last N := Fin.rev_zero N
        simp only [hrev0, cumFlux_last_eq]; rfl
      rw [hhead]; congr 1
      refine congrArg List.prod (List.ofFn_inj.mpr (funext fun k ↦ ?_))
      have hrevk : Fin.rev k.succ = (Fin.rev k).castSucc := Fin.rev_succ k
      simp only [hrevk, cumFlux_castSucc_eq]; rfl
    rw [hsplit, adaptedBlockMPSMat_eq, hs_ih, mpsMat_def, smul_mul_smul_comm]
    have hinv : (pauliBasisMat g_prec)⁻¹ * pauliBasisMat g_prec = 1 := by
      rw [Matrix.inv_eq_left_inv (pauliBasisMat_conjTranspose_mul_self g_prec),
        pauliBasisMat_conjTranspose_mul_self]
    have hassoc : (pauliBasisMat g_prec *
        (((1 / 2 : ℂ) • pauliBasisMat h_last) *
          ((SU2.rotX (-α ⟨2 * N + 1, by omega⟩) *
            SU2.rotZ (-α ⟨2 * N, by omega⟩) : TauCeti.SU2) :
              Matrix (Fin 2) (Fin 2) ℂ)) * (pauliBasisMat g_prec)⁻¹) *
        (pauliBasisMat g_prec *
          ((eulerZXProd N (-α') : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) =
        (1 / 2 : ℂ) • ((pauliBasisMat g_prec * pauliBasisMat h_last) *
          (((SU2.rotX (-α ⟨2 * N + 1, by omega⟩) *
            SU2.rotZ (-α ⟨2 * N, by omega⟩) : TauCeti.SU2) :
              Matrix (Fin 2) (Fin 2) ℂ) *
            ((eulerZXProd N (-α') : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ))) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc (pauliBasisMat g_prec)⁻¹, hinv, one_mul]
    have hflux : g_prec * h_last = latticeFlux hs := by
      dsimp only [g_prec, h_last, hs']; rw [latticeFlux_def, latticeFlux_def,
        Fin.prod_univ_castSucc]
    have heul : ((SU2.rotX (-α ⟨2 * N + 1, by omega⟩) *
        SU2.rotZ (-α ⟨2 * N, by omega⟩) : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) *
        ((eulerZXProd N (-α') : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((eulerZXProd (N + 1) (-α) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← Submonoid.coe_mul, eulerZXProd_succ]; rfl
    have hcoc_inv : (kleinFourCocycle ℂ h_last g_prec)⁻¹ = kleinFourCocycle ℂ h_last g_prec :=
      inv_eq_of_mul_eq_one_left (by rw [← sq, kleinFourCocycle_sq])
    rw [hassoc, pauliBasisMat_mul, hflux, heul, Matrix.smul_mul, smul_smul, smul_smul,
      discreteTorsion_def, Units.val_mul, hcoc_inv, kleinFourCocycle_eq_kleinSignUnit,
      kleinFourCocycle_eq_kleinSignUnit]
    refine ⟨kleinSignUnit g_prec h_last * kleinSignUnit h_last g_prec * s_ih *
      kleinSignUnit g_prec h_last, ?_⟩
    congr 1; push_cast; rw [pow_succ]; ring

private def blockBitsEquiv (N : ℕ) : (Fin (2 * N) → Bool) ≃ (Fin N → (Fin 2 → Bool)) where
  toFun x j := ![x (evenSite j), x (oddSite j)]
  invFun y a := y ⟨a.1 / 2, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.1 % 2, Nat.mod_lt _ (by decide)⟩
  left_inv x := funext fun a ↦ by
    rcases Nat.mod_two_eq_zero_or_one a.1 with hm | hm
    · simp [hm, show evenSite ⟨a.1 / 2, Nat.div_lt_of_lt_mul a.isLt⟩ = a by
        ext; simp [evenSite_val]; omega]
    · simp [hm, show oddSite ⟨a.1 / 2, Nat.div_lt_of_lt_mul a.isLt⟩ = a by
        ext; simp [oddSite_val]; omega]
  right_inv y := funext fun j ↦ funext fun i ↦ by
    fin_cases i <;> simp [evenSite_val, oddSite_val, Nat.mul_add_div]

private lemma inner_adaptedBasis_latticeBasisKet {N : ℕ} (α : Fin (2 * N) → ℝ)
    (hs gs : Fin N → KleinFour) :
    ⟪adaptedBasis α hs, latticeBasisKet gs⟫_ℂ = ∏ j : Fin N,
      ⟪adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
          (cumFlux hs j) (hs j),
        xBasisKet (kleinToBits (gs j))⟫_ℂ := by
  have hterm : ∀ x : Fin (2 * N) → Bool,
      inner ℂ ((adaptedBasis α hs).ofLp x) ((latticeBasisKet gs).ofLp x) =
        ∏ j : Fin N, inner ℂ
          ((adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
              (cumFlux hs j) (hs j)).ofLp ![x (evenSite j), x (oddSite j)])
          ((xBasisKet (kleinToBits (gs j))).ofLp ![x (evenSite j), x (oddSite j)]) := by
    intro x
    have hlat : (latticeBasisKet gs).ofLp x =
        ∏ j : Fin N, (xBasisKet (kleinToBits (gs j))).ofLp ![x (evenSite j), x (oddSite j)] := by
      rw [latticeBasisKet_def, xBasisKet_apply, prod_fin_two_mul, ofReal_sqrt_two_inv_pow_two_mul]
      have hpow : (2⁻¹ : ℂ) ^ N = ∏ _j : Fin N, (2⁻¹ : ℂ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have h2 : (((Real.sqrt 2)⁻¹ ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [show (2 : ℕ) = 2 * 1 from rfl, ofReal_sqrt_two_inv_pow_two_mul, pow_one, one_div]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [xBasisKet_apply, Fin.prod_univ_two, latticeKleinEquiv_evenSite,
        latticeKleinEquiv_oddSite, kleinToBits_zero, kleinToBits_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [h2]; ring
    rw [RCLike.inner_apply, adaptedBasis_apply, hlat, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [PiLp.inner_apply]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (blockBitsEquiv N)
    (fun x : Fin (2 * N) → Bool ↦ ∏ j : Fin N, inner ℂ
      ((adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
          (cumFlux hs j) (hs j)).ofLp ![x (evenSite j), x (oddSite j)])
      ((xBasisKet (kleinToBits (gs j))).ofLp ![x (evenSite j), x (oddSite j)]))
    (fun y : Fin N → (Fin 2 → Bool) ↦ ∏ j : Fin N, inner ℂ
      ((adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
          (cumFlux hs j) (hs j)).ofLp (y j))
      ((xBasisKet (kleinToBits (gs j))).ofLp (y j))) (fun _ ↦ rfl),
    ← Fintype.prod_sum (fun j (b : Fin 2 → Bool) ↦ inner ℂ
      ((adaptedBlockKet (α ⟨2 * j.1, by omega⟩) (α ⟨2 * j.1 + 1, by omega⟩)
          (cumFlux hs j) (hs j)).ofLp b)
      ((xBasisKet (kleinToBits (gs j))).ofLp b))]
  exact Finset.prod_congr rfl fun j _ ↦ (PiLp.inner_apply _ _).symm

private lemma sum_inner_adaptedBlockKet_smul_mpsMat (α₁ α₂ : ℝ) (g_prec h : KleinFour) :
    (∑ g : KleinFour,
      ⟪adaptedBlockKet α₁ α₂ g_prec h, xBasisKet (kleinToBits g)⟫_ℂ • mpsMat g) =
      adaptedBlockMPSMat α₁ α₂ g_prec h := by
  rw [adaptedBlockMPSMat_def, mpsBraEval_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  have hcoeff : coeff (kleinLatEquiv.symm (adaptedBlockKet α₁ α₂ g_prec h)) g =
      ⟪xBasisKet (kleinToBits g), adaptedBlockKet α₁ α₂ g_prec h⟫_ℂ := by
    let ψ := kleinLatEquiv.symm (adaptedBlockKet α₁ α₂ g_prec h)
    have hrepr : adaptedBlockKet α₁ α₂ g_prec h =
        ∑ r : KleinFour, coeff ψ r • xBasisKet (kleinToBits r) := by
      have hr : ψ = ∑ r : KleinFour, coeff ψ r • of r := by
        conv_lhs => rw [← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr ψ]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [← coeff_def, basis_apply]
      simpa [kleinLatEquiv_of, ψ] using congrArg kleinLatEquiv.toLinearMap hr
    conv_rhs => rw [hrepr, inner_sum]
    simp_rw [inner_smul_right, xBasisKet_orthonormal, ← kleinToBitsEquiv_apply,
      Equiv.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single g] <;> simp +contextual [eq_comm, ψ]
  rw [hcoeff, inner_conj_symm]

private lemma sum_prod_smul_list_ofFn_prod :
    ∀ (n : ℕ) (c : Fin n → KleinFour → ℂ) (M : Fin n → KleinFour → Matrix (Fin 2) (Fin 2) ℂ),
      (∑ gs : Fin n → KleinFour, (∏ k : Fin n, c k (gs k)) •
        (List.ofFn fun k : Fin n ↦ M k (gs k)).prod) =
      (List.ofFn fun k : Fin n ↦ ∑ g : KleinFour, c k g • M k g).prod
  | 0, _, _ => by simp
  | n + 1, c, M => by
    let eCons : KleinFour × (Fin n → KleinFour) ≃ (Fin (n + 1) → KleinFour) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun gs ↦ (gs 0, fun k ↦ gs k.succ)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun gs ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl }
    rw [← Fintype.sum_equiv eCons _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [eCons, Equiv.coe_fn_mk, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
      ← smul_mul_smul_comm]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.sum_mul_sum,
      ← sum_prod_smul_list_ofFn_prod n (fun k ↦ c k.succ) (fun k ↦ M k.succ)]

private lemma inner_adaptedBasis_sum_mpsTrace {N : ℕ} (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪adaptedBasis α hs, ∑ gs : Fin N → KleinFour,
        (M * (List.ofFn fun k : Fin N ↦ mpsMat (gs (Fin.rev k))).prod).trace •
          latticeBasisKet gs⟫_ℂ =
      (M * adaptedChainMPSProd α hs).trace := by
  rw [inner_sum]
  simp only [inner_smul_right, mul_comm _ (⟪_, _⟫_ℂ)]
  simp_rw [← smul_eq_mul (⟪adaptedBasis α hs, latticeBasisKet _⟫_ℂ)]
  have hsum_tr : (∑ gs : Fin N → KleinFour,
      ⟪adaptedBasis α hs, latticeBasisKet gs⟫_ℂ •
        (M * (List.ofFn fun k : Fin N ↦ mpsMat (gs (Fin.rev k))).prod).trace) =
      (M * ∑ gs : Fin N → KleinFour,
        ⟪adaptedBasis α hs, latticeBasisKet gs⟫_ℂ •
          (List.ofFn fun k : Fin N ↦ mpsMat (gs (Fin.rev k))).prod).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun gs _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul]
  rw [hsum_tr]
  congr 2
  have hrev_prod : ∀ gs : Fin N → KleinFour,
      ⟪adaptedBasis α hs, latticeBasisKet gs⟫_ℂ =
      ∏ k : Fin N, ⟪adaptedBlockKet (α ⟨2 * (Fin.rev k).1, by omega⟩)
          (α ⟨2 * (Fin.rev k).1 + 1, by omega⟩)
          (cumFlux hs (Fin.rev k)) (hs (Fin.rev k)),
        xBasisKet (kleinToBits (gs (Fin.rev k)))⟫_ℂ := fun gs ↦ by
    rw [inner_adaptedBasis_latticeBasisKet]
    exact (Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
  let eRev : (Fin N → KleinFour) ≃ (Fin N → KleinFour) :=
    { toFun := fun gs k ↦ gs (Fin.rev k)
      invFun := fun gs k ↦ gs (Fin.rev k)
      left_inv := fun gs ↦ funext fun k ↦ by simp
      right_inv := fun gs ↦ funext fun k ↦ by simp }
  have heRev : ∀ gs k, eRev gs k = gs (Fin.rev k) := fun _ _ ↦ rfl
  simp_rw [hrev_prod]
  rw [← Fintype.sum_equiv eRev _ _ (fun _ ↦ rfl)]
  simp only [heRev, Fin.rev_rev]
  rw [sum_prod_smul_list_ofFn_prod N
      (fun (k : Fin N) (g : KleinFour) ↦
        ⟪adaptedBlockKet (α ⟨2 * (Fin.rev k).1, by omega⟩) (α ⟨2 * (Fin.rev k).1 + 1, by omega⟩)
            (cumFlux hs (Fin.rev k)) (hs (Fin.rev k)),
          xBasisKet (kleinToBits g)⟫_ℂ)
      (fun _ g ↦ mpsMat g),
    adaptedChainMPSProd_def]
  refine congrArg List.prod (List.ofFn_inj.mpr (funext fun k ↦ ?_))
  exact sum_inner_adaptedBlockKet_smul_mpsMat _ _ _ _

/-- Inner product between $|\vec{h}\rangle_U$ and $|\mathcal{C}_{2N}\rangle$ equals the trace of
the adapted MPS product (Eq. 1393). -/
theorem inner_adaptedBasis_clusterRingState (N : ℕ) [NeZero N] (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) :
    ⟪adaptedBasis α hs, clusterRingState N⟫_ℂ = (adaptedChainMPSProd α hs).trace := by
  have hcl : clusterRingState N = ∑ gs : Fin N → KleinFour,
      (1 * (List.ofFn fun k : Fin N ↦ mpsMat (gs (Fin.rev k))).prod).trace •
        latticeBasisKet gs := by
    rw [clusterRingState_eq_sum_mpsTrace]; simp [mpsMat_def]
  rw [hcl, inner_adaptedBasis_sum_mpsTrace, one_mul]

theorem inner_adaptedBasis_clusterRingState_eq (N : ℕ) [NeZero N] (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) :
    ∃ s : ℤˣ, ⟪adaptedBasis α hs, clusterRingState N⟫_ℂ =
      (s : ℂ) * (1 / 2 : ℂ) ^ (N - 1) *
        pauliCoeff ((eulerZXProd N (-α) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
          (latticeFlux hs) := by
  obtain ⟨s, hs_prod⟩ := adaptedChainMPSProd_eq α hs
  have hpow : (1 / 2 : ℂ) ^ N = (1 / 2 : ℂ) ^ (N - 1) * (1 / 2 : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel (NeZero.pos N), pow_succ]
  rw [inner_adaptedBasis_clusterRingState, hs_prod, Matrix.trace_smul, smul_eq_mul,
    pauliBasisMat_eq_conjTranspose (latticeFlux hs), Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, pauliCoeff_def, kleinFourCocycle_eq_kleinSignUnit]
  refine ⟨s * kleinSignUnit (latticeFlux hs) (latticeFlux hs), ?_⟩
  rw [hpow, Units.val_mul, Int.cast_mul]; ring

/-- Expansion of $|\mathcal{C}_{2N}\rangle$ in the global adapted measurement basis
(Eq. 1393–1396). -/
theorem clusterRingState_eq_sum_adaptedBasis (N : ℕ) [NeZero N] (α : Fin (2 * N) → ℝ) :
    clusterRingState N =
      ∑ hs : Fin N → KleinFour, (adaptedChainMPSProd α hs).trace • adaptedBasis α hs := by
  conv_lhs => rw [eq_sum_inner_adaptedBasis α (clusterRingState N)]
  exact Finset.sum_congr rfl fun hs _ ↦ by rw [inner_adaptedBasis_clusterRingState]

/-- $U$-dependent MBQC flux sector $\mathcal{H}_g^{\mathrm{lattice}}(U) =
\mathrm{span}\{\,|\vec{h}\rangle_U : \prod_j h_j = g\,\}$ (Eq. 1403). -/
noncomputable def adaptedFluxSectorSubmodule (N : ℕ) (α : Fin (2 * N) → ℝ)
    (g : KleinFour) : Submodule ℂ (QubitSpace (2 * N)) :=
  Submodule.span ℂ {v | ∃ hs : Fin N → KleinFour, latticeFlux hs = g ∧ v = adaptedBasis α hs}

theorem adaptedFluxSectorSubmodule_def (N : ℕ) (α : Fin (2 * N) → ℝ) (g : KleinFour) :
    adaptedFluxSectorSubmodule N α g = Submodule.span ℂ
      {v | ∃ hs : Fin N → KleinFour, latticeFlux hs = g ∧ v = adaptedBasis α hs} := by rfl

theorem adaptedBasis_mem_adaptedFluxSectorSubmodule {N : ℕ} (α : Fin (2 * N) → ℝ)
    {hs : Fin N → KleinFour} {g : KleinFour} (h : latticeFlux hs = g) :
    adaptedBasis α hs ∈ adaptedFluxSectorSubmodule N α g :=
  Submodule.subset_span ⟨hs, h, rfl⟩

/-- Direct-sum span decomposition $\mathcal{H}_{S^1}^{\mathrm{lattice}} = \bigoplus_g
\mathcal{H}_g^{\mathrm{lattice}}(U)$ (Eq. 1402). -/
theorem iSup_adaptedFluxSectorSubmodule (N : ℕ) (α : Fin (2 * N) → ℝ) :
    ⨆ g : KleinFour, adaptedFluxSectorSubmodule N α g = ⊤ := by
  rw [eq_top_iff]; intro ψ _; rw [eq_sum_inner_adaptedBasis α ψ]
  exact Submodule.sum_mem _ fun hs _ ↦ Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (latticeFlux hs)
      (adaptedBasis_mem_adaptedFluxSectorSubmodule α rfl))

theorem disjoint_adaptedFluxSectorSubmodule (N : ℕ) (α : Fin (2 * N) → ℝ)
    {g₁ g₂ : KleinFour} (hne : g₁ ≠ g₂) :
    Disjoint (adaptedFluxSectorSubmodule N α g₁) (adaptedFluxSectorSubmodule N α g₂) := by
  have horth : ∀ {u v : QubitSpace (2 * N)},
      u ∈ adaptedFluxSectorSubmodule N α g₁ → v ∈ adaptedFluxSectorSubmodule N α g₂ →
        ⟪u, v⟫_ℂ = 0 := by
    intro u v hu hv
    induction hu using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    | mem x hx =>
      rcases hx with ⟨hs₁, h1, rfl⟩
      induction hv using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
      | mem y hy =>
        rcases hy with ⟨hs₂, h2, rfl⟩
        simp [show hs₁ ≠ hs₂ from fun h ↦ hne (by rw [← h1, ← h2, h])]
  rw [disjoint_iff]; ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
  exact ⟨fun ⟨hx1, hx2⟩ ↦ inner_self_eq_zero.mp (horth hx1 hx2),
    fun h ↦ by subst h; exact ⟨zero_mem _, zero_mem _⟩⟩

/-- Overlap of $|\vec{h}\rangle_U$ with $|U^\dagger V_g\rangle_{\mathrm{lat}}$ for
$U = \mathrm{eulerZXProd}\,N\,(-\alpha)$ (Eq. 1412). -/
theorem inner_adaptedBasis_rotatedLatticeFluxState (N : ℕ) (α : Fin (2 * N) → ℝ)
    (hs : Fin N → KleinFour) (g : KleinFour) :
    let U_mat : Matrix (Fin 2) (Fin 2) ℂ :=
      ((eulerZXProd N (-α) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
    ⟪adaptedBasis α hs, rotatedLatticeFluxState N U_mat g⟫_ℂ =
      (U_matᴴ * pauliBasisMat g * adaptedChainMPSProd α hs).trace := by
  intro U_mat
  rw [rotatedLatticeFluxState_eq_sum_mpsTrace, inner_adaptedBasis_sum_mpsTrace]

/-- Each $U$-rotated twisted state $|U^\dagger V_g\rangle_{\mathrm{lat}}$ lies purely inside the
$g$-th adapted flux sector $\mathcal{H}_g^{\mathrm{lattice}}(U)$ (Eq. 1412). -/
theorem rotatedLatticeFluxState_mem_adaptedFluxSectorSubmodule (N : ℕ)
    (α : Fin (2 * N) → ℝ) (g : KleinFour) :
    let U_mat : Matrix (Fin 2) (Fin 2) ℂ :=
      ((eulerZXProd N (-α) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
    rotatedLatticeFluxState N U_mat g ∈ adaptedFluxSectorSubmodule N α g := by
  intro U_mat
  have hUU : U_mat * U_matᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
      (Matrix.specialUnitaryGroup_le_unitaryGroup (eulerZXProd N (-α)).2)
  rw [eq_sum_inner_adaptedBasis α (rotatedLatticeFluxState N U_mat g)]
  refine Submodule.sum_mem _ fun hs _ ↦ ?_
  by_cases hflux : latticeFlux hs = g
  · exact Submodule.smul_mem _ _ (adaptedBasis_mem_adaptedFluxSectorSubmodule α hflux)
  · obtain ⟨s, hs_prod⟩ := adaptedChainMPSProd_eq α hs
    have hzero : ⟪adaptedBasis α hs, rotatedLatticeFluxState N U_mat g⟫_ℂ = 0 := by
      rw [inner_adaptedBasis_rotatedLatticeFluxState, hs_prod]
      change ((U_matᴴ * pauliBasisMat g) *
        (((1 / 2 : ℂ) ^ N * (s : ℂ)) • (pauliBasisMat (latticeFlux hs) * U_mat))).trace = 0
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Matrix.mul_assoc (U_matᴴ * pauliBasisMat g), Matrix.trace_mul_comm,
        ← Matrix.mul_assoc U_mat, ← Matrix.mul_assoc U_mat, hUU, one_mul, pauliBasisMat_mul,
        Matrix.trace_smul, smul_eq_mul]
      have hne1 : g * latticeFlux hs ≠ 1 := fun heq ↦ hflux <| by
        have hg2 : g * g = 1 := by induction g using kleinFour_cases <;> decide
        rw [← one_mul (latticeFlux hs), ← hg2, mul_assoc, heq, mul_one]
      have htr0 : (pauliBasisMat (g * latticeFlux hs)).trace = 0 := by
        obtain ⟨⟨a, b⟩, hab⟩ := Multiplicative.ofAdd.surjective (g * latticeFlux hs)
        rw [← hab] at hne1 ⊢
        induction a using zmod2_cases <;> induction b using zmod2_cases
        · exact absurd rfl hne1
        · simp [Matrix.trace, Fin.sum_univ_two]
        · simp [Matrix.trace, Fin.sum_univ_two]
        · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
      rw [htr0]; ring
    rw [hzero, zero_smul]; exact zero_mem _

/-- Adapted-basis probability of measuring generalized MBQC flux `g` on state `ψ` (Eq. 1421). -/
noncomputable def adaptedFluxProb (N : ℕ) (α : Fin (2 * N) → ℝ)
    (g : KleinFour) (ψ : QubitSpace (2 * N)) : ℝ :=
  ∑ hs ∈ Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g),
    ‖⟪adaptedBasis α hs, ψ⟫_ℂ‖ ^ 2

theorem adaptedFluxProb_def (N : ℕ) (α : Fin (2 * N) → ℝ)
    (g : KleinFour) (ψ : QubitSpace (2 * N)) :
    adaptedFluxProb N α g ψ =
      ∑ hs ∈ Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g),
        ‖⟪adaptedBasis α hs, ψ⟫_ℂ‖ ^ 2 := by rfl

/-- Probabilistic MBQC Born extraction theorem on the closed cluster ring (Eq. 1425): measuring
$|\mathcal{C}_{2N}\rangle$ in the adapted basis yields generalized MBQC flux `g` with probability
$|c_g(U)|^2$ for $U = \mathrm{eulerZXProd}\,N\,(-\alpha)$. -/
theorem adaptedFluxProb_clusterRingState (N : ℕ) [NeZero N] (α : Fin (2 * N) → ℝ)
    (g : KleinFour) :
    adaptedFluxProb N α g (clusterRingState N) =
      ‖pauliCoeff ((eulerZXProd N (-α) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) g‖ ^ 2 := by
  rw [adaptedFluxProb_def]
  have hterm : ∑ hs ∈ Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g),
      ‖⟪adaptedBasis α hs, clusterRingState N⟫_ℂ‖ ^ 2 =
      ∑ _hs ∈ Finset.univ.filter (fun hs : Fin N → KleinFour ↦ latticeFlux hs = g),
        (1 / 4 : ℝ) ^ (N - 1) *
          ‖pauliCoeff ((eulerZXProd N (-α) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) g‖ ^ 2 := by
    refine Finset.sum_congr rfl fun hs hhs ↦ ?_
    obtain ⟨s, heq⟩ := inner_adaptedBasis_clusterRingState_eq N α hs
    rw [heq, (Finset.mem_filter.mp hhs).2, norm_mul, norm_mul, norm_pow, norm_intUnit_eq_one,
      one_mul, norm_div, norm_one, Complex.norm_ofNat, mul_pow, ← pow_mul, mul_comm (N - 1) 2,
      pow_mul]
    norm_num
  rw [hterm, Finset.sum_const, card_filter_latticeFlux_eq, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
  norm_num

theorem isProbDist_adaptedFluxProb_clusterRingState (N : ℕ) [NeZero N] (α : Fin (2 * N) → ℝ) :
    ProbabilityTheory.IsProbDist (fun g : KleinFour ↦ adaptedFluxProb N α g (clusterRingState N)) :=
  by
  have hfun : (fun g : KleinFour ↦ adaptedFluxProb N α g (clusterRingState N)) =
      fun g : KleinFour ↦
        ‖pauliCoeff ((eulerZXProd N (-α) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) g‖ ^ 2 :=
    funext (adaptedFluxProb_clusterRingState N α)
  rw [hfun]
  exact isProbDist_pauliBorn_of_mem_unitaryGroup
    (Matrix.specialUnitaryGroup_le_unitaryGroup (eulerZXProd N (-α)).2)

/-- Universality of closed-circle probabilistic MBQC (Sec. 2.1, Sec. 7.2): for every
`U : TauCeti.SU2` and ring size `N ≥ 2`, there exist measurement angles `α` whose adapted-basis
flux distribution on $|\mathcal{C}_{2N}\rangle$ equals `‖pauliCoeff U g‖ ^ 2`. -/
theorem exists_adapted_angles_simulating_su2 (U : TauCeti.SU2) {N : ℕ} (hN : 2 ≤ N) :
    ∃ α : Fin (2 * N) → ℝ, ∀ g : KleinFour,
      adaptedFluxProb N α g (@clusterRingState N ⟨by omega⟩) =
        ‖pauliCoeff (U : Matrix (Fin 2) (Fin 2) ℂ) g‖ ^ 2 := by
  obtain ⟨β, hβ⟩ := exists_eulerZXProd_eq U hN
  refine ⟨-β, fun g ↦ ?_⟩
  simp only [@adaptedFluxProb_clusterRingState N ⟨by omega⟩, neg_neg, ← hβ]

end ClosedCircleProbabilisticMBQC

/-! ### 5. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Unconditional joint non-vacuity witness at `N = 2` (`2 ≤ 2`) with non-trivial rotation
$U_0 = R_X(\pi/3) R_Z(\pi/4) \in \mathrm{SU}(2)$. -/
theorem probabilisticMBQC_nonvacuity :
    let U₀ : TauCeti.SU2 := SU2.rotX (Real.pi / 3) * SU2.rotZ (Real.pi / 4)
    (U₀ : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      IsNormalizedState (clusterRingState 2) ∧
      ∃ α : Fin (2 * 2) → ℝ,
        (∀ g : KleinFour, adaptedFluxProb 2 α g (clusterRingState 2) =
          ‖pauliCoeff (U₀ : Matrix (Fin 2) (Fin 2) ℂ) g‖ ^ 2) ∧
        adaptedFluxProb 2 α 1 (clusterRingState 2) ≠ 0 := by
  intro U₀
  obtain ⟨α, hα⟩ := exists_adapted_angles_simulating_su2 U₀ (le_rfl : 2 ≤ 2)
  refine ⟨Matrix.specialUnitaryGroup_le_unitaryGroup U₀.2, ?_, ⟨α, hα, ?_⟩⟩
  · rw [← programmedLatticeState_one 2]
    exact isNormalizedState_programmedLatticeState 2 (Submonoid.one_mem _)
  · rw [hα 1]
    have hcoeff : pauliCoeff (U₀ : Matrix (Fin 2) (Fin 2) ℂ) 1 =
        ((Real.cos (Real.pi / 6) * Real.cos (Real.pi / 8) : ℝ) : ℂ) := by
      rw [pauliCoeff_def, pauliBasisMat_one, Matrix.conjTranspose_one, one_mul, Matrix.trace,
        Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
      simp only [U₀, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        SU2.coe_rotX, SU2.coe_rotZ, Matrix.of_apply, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_zero, add_zero, zero_add]
      have h1 : (Real.pi / 3 / 2 : ℝ) = Real.pi / 6 := by ring
      have he1 : (((Real.pi / 4 : ℝ) : ℂ) * Complex.I / 2) =
          ((Real.pi / 8 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hexp : Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) +
          Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
          (2 : ℂ) * (Real.cos (Real.pi / 8) : ℂ) := by
        have hp : Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
            (Real.cos (Real.pi / 8) : ℂ) + Complex.I * (Real.sin (Real.pi / 8) : ℂ) := by
          have := Complex.exp_mul_I ((Real.pi / 8 : ℝ) : ℂ)
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
          linear_combination this
        have hm : Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) =
            (Real.cos (Real.pi / 8) : ℂ) - Complex.I * (Real.sin (Real.pi / 8) : ℂ) := by
          have := Complex.exp_mul_I (-((Real.pi / 8 : ℝ) : ℂ))
          rw [← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_neg, neg_mul] at this
          linear_combination this
        rw [hp, hm]; ring
      rw [h1, he1]
      calc (1 / 2 : ℂ) * ((Real.cos (Real.pi / 6) : ℂ) *
              Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) +
            (Real.cos (Real.pi / 6) : ℂ) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I))
          = (1 / 2 : ℂ) * ((Real.cos (Real.pi / 6) : ℂ) *
              (Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) +
                Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I))) := by ring
        _ = (Real.cos (Real.pi / 6) : ℂ) * (Real.cos (Real.pi / 8) : ℂ) := by rw [hexp]; ring
        _ = ((Real.cos (Real.pi / 6) * Real.cos (Real.pi / 8) : ℝ) : ℂ) :=
          (Complex.ofReal_mul _ _).symm
    rw [hcoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hc6 : 0 < Real.cos (Real.pi / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc8 : 0 < Real.cos (Real.pi / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact pow_ne_zero 2 (mul_ne_zero hc6.ne' hc8.ne')

end NonVacuity

end Papers.arxiv_2312_00605
