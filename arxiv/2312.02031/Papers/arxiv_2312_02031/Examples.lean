module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chengkai Zhu, Keming He,
   Mingrui Jing, Xin Wang, "Virtual Quantum Markov Chains", arXiv:2312.02031,
   https://arxiv.org/abs/2312.02031, DOI: https://doi.org/10.1109/tit.2025.3568128. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02031.Characterization
import Mathlib.Tactic.FinCases

/-!
# Examples of Virtual Quantum Markov Chains, Non-Convexity, W and GHZ States

Formalization of the structural examples in Section 2 of *Virtual Quantum Markov Chains* under
standard Lean axioms:

1. **Proposition 2** (`isVQMC_s1State`, `isVQMC_s2State`, `not_isVQMC_sMixState`,
   `not_convex_setOf_isVQMC`): the set of VQMCs is not convex, witnessed by
   `ρ_s = (1/2) |s₁⟩⟨s₁| + (1/2) |s₂⟩⟨s₂|`.
2. **Generalized W state and its Choi matrix** (`generalizedWState`, `isVQMC_generalizedWState`,
   `generalizedWChoi`, `isSelfAdjoint_generalizedWChoi`,
   `partialTraceRightLinearMap_generalizedWChoi`, `generalizedWRecoveryMap`,
   `isHPTP_generalizedWRecoveryMap`, `generalizedWRecoveryMap_recovers`): every generalized
   three-qubit W state (with `0 ≤ α₀`, `0 < α₁`, `0 < 1 - α₀ - α₁`) is a VQMC, together with
   its explicit HPTP recovery Choi matrix.
3. **Printed Choi matrix erratum** (`printedGeneralizedWChoi`,
   `printedGeneralizedWChoi_not_isSelfAdjoint`,
   `printedGeneralizedWChoi_quarter_half_not_isSelfAdjoint`): the printed third term of the Choi
   matrix in Eq. (34) (`main.tex:311`) uses `√(α₀(1 - α₀ - α₁))` instead of
   `√(α₁(1 - α₀ - α₁))`, failing self-adjointness whenever `α₀ ≠ α₁`.
4. **GHZ state** (`ghzState`, `not_isVQMC_ghzState`): the three-qubit GHZ state is not a VQMC.
5. **Example 1** (`depolarizedW`, `isVQMC_depolarizedW`, `depolarizedW_offDiag_erratum`): the
   depolarized W state `W(p)` is a VQMC for all `p ∈ [0, 1]` (via linear independence for `p < 1`
   and QMC / kernel equality at `p = 1`), and `depolarizedW_offDiag_erratum` witnesses the
   printed `(1 - p) / 3` vs `1 / 3` off-diagonal block typo in `main.tex:361-386, 394`.
6. **Example 2** (`depolarizedGHZ`, `not_isVQMC_depolarizedGHZ`, `isVQMC_depolarizedGHZ_one`):
   the depolarized GHZ state `G(p)` is not a VQMC for `p ∈ [0, 1)`, and is a VQMC at `p = 1`.
7. **Example 3** (`ghzMixW`, `not_isVQMC_ghzMixW_iff`): `GW(p) = p |GHZ⟩⟨GHZ| + (1 - p) |W⟩⟨W|`
   for `p ∈ [0, 1]` fails to be a VQMC if and only if `p = 1` or `p = 7 - 3 √5`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

section Helpers

/-- Convex combination of two density matrices in `CStarMatrix` is a density matrix. -/
private lemma isDensityMatrix_convex {n : Type*} [Fintype n]
    {ρ₁ ρ₂ : CStarMatrix n n ℂ} (h₁ : CStarMatrix.IsDensityMatrix ρ₁)
    (h₂ : CStarMatrix.IsDensityMatrix ρ₂) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    CStarMatrix.IsDensityMatrix ((p : ℂ) • ρ₁ + (q : ℂ) • ρ₂) := by
  have hM := Matrix.convex_setOf_isDensityMatrix h₁ h₂ hp hq hpq
  have heq : CStarMatrix.ofMatrix.symm ((p : ℂ) • ρ₁ + (q : ℂ) • ρ₂) =
      p • CStarMatrix.ofMatrix.symm ρ₁ + q • CStarMatrix.ofMatrix.symm ρ₂ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [CStarMatrix.isDensityMatrix_def, heq]
  exact hM

/-- Helper for `star` of a real scalar times a `CStarMatrix`. -/
private lemma star_ofReal_smul {n : Type*} (r : ℝ) (X : CStarMatrix n n ℂ) :
    star ((r : ℂ) • X) = (r : ℂ) • star X := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal]

private lemma condBlockB_one {A B C : Type*} [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (i j : A) :
    condBlockB (1 : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) i j =
      if i = j then (Fintype.card C : ℂ) • 1 else 0 := by
  ext b b'
  simp only [condBlockB_apply, CStarMatrix.one_apply]
  split_ifs with hij
  · subst hij
    by_cases hbb : b = b' <;> simp [hbb]
  · simp [hij]

private lemma condBlockB_add {A B C : Type*} [Fintype C]
    (X Y : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) :
    condBlockB (X + Y) i j = condBlockB X i j + condBlockB Y i j := by
  ext b b'; simp [Finset.sum_add_distrib]

private lemma condBlockB_smul {A B C : Type*} [Fintype C] (c : ℂ)
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) :
    condBlockB (c • X) i j = c • condBlockB X i j := by
  ext b b'; simp [Finset.mul_sum]

/-- Every maximally mixed state `(card (A × (B × C)))⁻¹ • 1` is a QMC (and hence a VQMC). -/
theorem isQMC_maximallyMixed (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty A] [Nonempty B] [Nonempty C] :
    IsQMC ((Fintype.card (A × (B × C)) : ℝ)⁻¹ •
      (1 : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)) := by
  rw [isQMC_def]
  let d : ℝ := Fintype.card (A × (B × C))
  let dBC : ℝ := Fintype.card (B × C)
  let σ : CStarMatrix (B × C) (B × C) ℂ := (dBC)⁻¹ • 1
  have hσ : CStarMatrix.IsDensityMatrix σ := by
    simpa [σ, dBC] using CStarMatrix.isDensityMatrix_inv_card_smul_one (n := B × C)
  let R : QuantumInformation.QuantumChannel B (B × C) :=
    QuantumInformation.QuantumChannel.replace σ hσ
  refine ⟨by simpa [d] using CStarMatrix.isDensityMatrix_inv_card_smul_one (n := A × (B × C)),
    R, ?_⟩
  let ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ := (d)⁻¹ • 1
  change ((QuantumInformation.QuantumChannel.id A).kronecker R).toCP.toLinearMap
    (partialTraceC A B C ρ) = ρ
  rw [← idTensorLinearMap_kronecker_channel]
  rw [idTensorLinearMap_partialTraceC_eq_iff]
  intro i j
  change R (condBlockB ρ i j) = condBlockBC ρ i j
  rw [QuantumInformation.QuantumChannel.replace_apply]
  have hBC_cond : condBlockBC ρ i j =
      if i = j then (d⁻¹ : ℝ) • (1 : CStarMatrix (B × C) (B × C) ℂ) else 0 := by
    ext p q
    simp only [ρ, condBlockBC_apply, CStarMatrix.smul_apply, Complex.real_smul,
      CStarMatrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hpq : p = q <;> simp [hpq]
    · simp [hij]
  have hB_cond : condBlockB ρ i j =
      if i = j then ((Fintype.card C : ℝ) * d⁻¹) • (1 : CStarMatrix B B ℂ) else 0 := by
    ext b b'
    simp only [ρ, condBlockB_apply, CStarMatrix.smul_apply, Complex.real_smul,
      CStarMatrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hbb : b = b' <;> simp [hbb]
    · simp [hij]
  rw [hBC_cond, hB_cond]
  split_ifs with hij
  · ext p q
    simp only [σ, CStarMatrix.trace_smul, CStarMatrix.trace_one, CStarMatrix.smul_apply,
      Complex.real_smul, smul_eq_mul, CStarMatrix.one_apply]
    have hdBC : (dBC : ℂ) ≠ 0 := by
      dsimp only [dBC]
      exact_mod_cast (Fintype.card_pos (α := B × C)).ne'
    have hcard : (Fintype.card C : ℂ) * (Fintype.card B : ℂ) = (dBC : ℂ) := by
      simp [dBC, Fintype.card_prod, mul_comm]
    push_cast
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, mul_one]
      calc (Fintype.card C : ℂ) * (d : ℂ)⁻¹ * (Fintype.card B : ℂ) * (dBC : ℂ)⁻¹
          = ((Fintype.card C : ℂ) * (Fintype.card B : ℂ) * (dBC : ℂ)⁻¹) * (d : ℂ)⁻¹ := by ring
        _ = ((dBC : ℂ) * (dBC : ℂ)⁻¹) * (d : ℂ)⁻¹ := by rw [hcard]
        _ = (d : ℂ)⁻¹ := by rw [mul_inv_cancel₀ hdBC, one_mul]
    · simp [hpq]
  · simp

end Helpers

/-! ### 1. Proposition 2: Non-Convexity of VQMCs -/

section PropositionTwo

/-- First three-qubit state vector `|s₁⟩ = (|001⟩ + |100⟩ + |110⟩ + |111⟩) / 2`. -/
def s1Vec : Fin 2 × (Fin 2 × Fin 2) → ℂ
  | (0, (0, 1)) => 1 / 2
  | (1, (0, 0)) => 1 / 2
  | (1, (1, 0)) => 1 / 2
  | (1, (1, 1)) => 1 / 2
  | _ => 0

theorem s1Vec_def : s1Vec = fun x : Fin 2 × (Fin 2 × Fin 2) ↦
    match x with
    | (0, (0, 1)) => 1 / 2
    | (1, (0, 0)) => 1 / 2
    | (1, (1, 0)) => 1 / 2
    | (1, (1, 1)) => 1 / 2
    | _ => 0 := by rfl

@[simp] theorem s1Vec_apply (a b c : Fin 2) :
    s1Vec (a, (b, c)) =
      if (a, (b, c)) = (0, (0, 1)) ∨ (a, (b, c)) = (1, (0, 0)) ∨
         (a, (b, c)) = (1, (1, 0)) ∨ (a, (b, c)) = (1, (1, 1)) then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [s1Vec]

/-- Density matrix `|s₁⟩⟨s₁|`. -/
def s1State : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.pureState s1Vec

theorem s1State_def : s1State = CStarMatrix.pureState s1Vec := by rfl

@[simp] theorem s1State_apply (x y : Fin 2 × (Fin 2 × Fin 2)) :
    s1State x y = s1Vec x * star (s1Vec y) := by rfl

theorem s1State_isDensityMatrix : CStarMatrix.IsDensityMatrix s1State := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, s1Vec_apply]
  norm_num

/-- Second three-qubit state vector `|s₂⟩ = (|000⟩ + |011⟩ + |101⟩ + |111⟩) / 2`. -/
def s2Vec : Fin 2 × (Fin 2 × Fin 2) → ℂ
  | (0, (0, 0)) => 1 / 2
  | (0, (1, 1)) => 1 / 2
  | (1, (0, 1)) => 1 / 2
  | (1, (1, 1)) => 1 / 2
  | _ => 0

theorem s2Vec_def : s2Vec = fun x : Fin 2 × (Fin 2 × Fin 2) ↦
    match x with
    | (0, (0, 0)) => 1 / 2
    | (0, (1, 1)) => 1 / 2
    | (1, (0, 1)) => 1 / 2
    | (1, (1, 1)) => 1 / 2
    | _ => 0 := by rfl

@[simp] theorem s2Vec_apply (a b c : Fin 2) :
    s2Vec (a, (b, c)) =
      if (a, (b, c)) = (0, (0, 0)) ∨ (a, (b, c)) = (0, (1, 1)) ∨
         (a, (b, c)) = (1, (0, 1)) ∨ (a, (b, c)) = (1, (1, 1)) then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [s2Vec]

/-- Density matrix `|s₂⟩⟨s₂|`. -/
def s2State : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.pureState s2Vec

theorem s2State_def : s2State = CStarMatrix.pureState s2Vec := by rfl

@[simp] theorem s2State_apply (x y : Fin 2 × (Fin 2 × Fin 2)) :
    s2State x y = s2Vec x * star (s2Vec y) := by rfl

theorem s2State_isDensityMatrix : CStarMatrix.IsDensityMatrix s2State := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, s2Vec_apply]
  norm_num

/-- Equal convex mixture `ρ_s = (1/2) |s₁⟩⟨s₁| + (1/2) |s₂⟩⟨s₂|`. -/
def sMixState : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  (1 / 2 : ℂ) • s1State + (1 / 2 : ℂ) • s2State

theorem sMixState_def : sMixState = (1 / 2 : ℂ) • s1State + (1 / 2 : ℂ) • s2State := by rfl

@[simp] theorem sMixState_apply (x y : Fin 2 × (Fin 2 × Fin 2)) :
    sMixState x y = (1 / 2 : ℂ) * s1State x y + (1 / 2 : ℂ) * s2State x y := by rfl

theorem sMixState_isDensityMatrix : CStarMatrix.IsDensityMatrix sMixState := by
  have heq : sMixState = ((1 / 2 : ℝ) : ℂ) • s1State + ((1 / 2 : ℝ) : ℂ) • s2State := by
    ext x y
    simp only [sMixState_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul]
    norm_num
  rw [heq]
  exact isDensityMatrix_convex s1State_isDensityMatrix s2State_isDensityMatrix
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

theorem isVQMC_s1State : IsVQMC s1State := by
  refine isVQMC_of_ker_thetaB_eq_bot s1State_isDensityMatrix ?_
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hc
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hc
  have h10 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hc
  have h11 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hc
  simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockB_apply, s1State_apply, Fintype.sum_prod_type, Fin.sum_univ_two, s1Vec_apply,
    CStarMatrix.zero_apply] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  have hc11 : c (1, 1) = 0 := h11
  have hc00 : c (0, 0) = 0 := by linear_combination 4 * h00 - hc11
  have hc01 : c (0, 1) = 0 := by linear_combination 4 * h01 - hc11
  have hc10 : c (1, 0) = 0 := by linear_combination 4 * h10 - hc11
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [hc00, hc01, hc10, hc11]

theorem isVQMC_s2State : IsVQMC s2State := by
  refine isVQMC_of_ker_thetaB_eq_bot s2State_isDensityMatrix ?_
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hc
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hc
  have h10 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hc
  have h11 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hc
  simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockB_apply, s2State_apply, Fintype.sum_prod_type, Fin.sum_univ_two, s2Vec_apply,
    CStarMatrix.zero_apply] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  have hc11 : c (1, 1) = 0 := by linear_combination -2 * h11 + 2 * h00 + 2 * h01 + 2 * h10
  have hc00 : c (0, 0) = 0 := by linear_combination 4 * h00 - hc11
  have hc01 : c (0, 1) = 0 := by linear_combination 4 * h10 - hc11
  have hc10 : c (1, 0) = 0 := by linear_combination 4 * h01 - hc11
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [hc00, hc01, hc10, hc11]

theorem not_isVQMC_sMixState : ¬ IsVQMC sMixState := by
  rw [isVQMC_iff_ker_thetaB_le_ker_thetaBC sMixState_isDensityMatrix]
  intro hker
  let c : Fin 2 × Fin 2 → ℂ := fun ij ↦
    if ij = (0, 1) then 1 else if ij = (1, 0) then -1 else 0
  have hcB : thetaB sMixState c = 0 := by
    ext b b'
    simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      condBlockB_apply, sMixState_apply, s1State_apply, s2State_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, CStarMatrix.zero_apply, c]
    fin_cases b <;> fin_cases b' <;> simp
  have hcBC : thetaBC sMixState c = 0 := hker (LinearMap.mem_ker.mpr hcB)
  have hval := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
    M (0, 1) (1, 0)) hcBC
  simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockBC_apply, sMixState_apply, s1State_apply, s2State_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, s1Vec_apply, s2Vec_apply,
    CStarMatrix.zero_apply, c] at hval
  norm_num at hval

/-- **Proposition 2**: the set of all VQMCs on `Fin 2 × (Fin 2 × Fin 2)` is not convex. -/
theorem not_convex_setOf_isVQMC :
    ¬ Convex ℝ { ρ : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ |
      IsVQMC ρ } := by
  intro hconv
  have hmem := hconv isVQMC_s1State isVQMC_s2State
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • s1State + (1 / 2 : ℝ) • s2State = sMixState := by
    ext x y
    simp [sMixState_apply, Complex.real_smul]
  rw [Set.mem_ofPred_eq, heq] at hmem
  exact not_isVQMC_sMixState hmem

end PropositionTwo

/-! ### 2. Generalized W State, Recovery Choi Matrix, and Printed-Eq. (34) Erratum -/

section GeneralizedWState

/-- Generalized three-qubit W state vector
`|W_{α₀, α₁}⟩ = √α₀ |001⟩ + √α₁ |010⟩ + √(1 - α₀ - α₁) |100⟩`. -/
def generalizedWVec (α₀ α₁ : ℝ) : Fin 2 × (Fin 2 × Fin 2) → ℂ
  | (0, (0, 1)) => (Real.sqrt α₀ : ℂ)
  | (0, (1, 0)) => (Real.sqrt α₁ : ℂ)
  | (1, (0, 0)) => (Real.sqrt (1 - α₀ - α₁) : ℂ)
  | _ => 0

theorem generalizedWVec_def (α₀ α₁ : ℝ) :
    generalizedWVec α₀ α₁ = fun x : Fin 2 × (Fin 2 × Fin 2) ↦
      match x with
      | (0, (0, 1)) => (Real.sqrt α₀ : ℂ)
      | (0, (1, 0)) => (Real.sqrt α₁ : ℂ)
      | (1, (0, 0)) => (Real.sqrt (1 - α₀ - α₁) : ℂ)
      | _ => 0 := by rfl

@[simp] theorem generalizedWVec_apply (α₀ α₁ : ℝ) (a b c : Fin 2) :
    generalizedWVec α₀ α₁ (a, (b, c)) =
      if (a, (b, c)) = (0, (0, 1)) then (Real.sqrt α₀ : ℂ)
      else if (a, (b, c)) = (0, (1, 0)) then (Real.sqrt α₁ : ℂ)
      else if (a, (b, c)) = (1, (0, 0)) then (Real.sqrt (1 - α₀ - α₁) : ℂ)
      else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [generalizedWVec]

/-- Generalized three-qubit W state `|W_{α₀, α₁}⟩⟨W_{α₀, α₁}|`. -/
def generalizedWState (α₀ α₁ : ℝ) :
    CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.pureState (generalizedWVec α₀ α₁)

theorem generalizedWState_def (α₀ α₁ : ℝ) :
    generalizedWState α₀ α₁ = CStarMatrix.pureState (generalizedWVec α₀ α₁) := by rfl

@[simp] theorem generalizedWState_apply (α₀ α₁ : ℝ) (x y : Fin 2 × (Fin 2 × Fin 2)) :
    generalizedWState α₀ α₁ x y = generalizedWVec α₀ α₁ x * star (generalizedWVec α₀ α₁ y) := by
  rfl

/-- Symmetric three-qubit W state (`α₀ = α₁ = 1 / 3`). -/
def wState : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  generalizedWState (1 / 3) (1 / 3)

theorem wState_def : wState = generalizedWState (1 / 3) (1 / 3) := by rfl

@[simp] theorem wState_apply (x y : Fin 2 × (Fin 2 × Fin 2)) :
    wState x y = generalizedWState (1 / 3) (1 / 3) x y := by rfl

theorem generalizedWState_isDensityMatrix {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁)
    (hsum : α₀ + α₁ ≤ 1) : CStarMatrix.IsDensityMatrix (generalizedWState α₀ α₁) := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  have h₂ : 0 ≤ 1 - α₀ - α₁ := by linarith
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, generalizedWVec_apply]
  simp only [Prod.mk.injEq, Fin.isValue, one_ne_zero, and_false, ↓reduceIte,
    false_and, zero_ne_one, and_self, star_zero, mul_zero, add_zero, zero_add,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt h₀, Real.mul_self_sqrt h₁, Real.mul_self_sqrt h₂]
  norm_cast
  linarith

theorem wState_isDensityMatrix : CStarMatrix.IsDensityMatrix wState :=
  generalizedWState_isDensityMatrix (by norm_num) (by norm_num) (by norm_num)

private lemma condBlockB_generalizedWState {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁)
    (h₂ : 0 ≤ 1 - α₀ - α₁) (i j b b' : Fin 2) :
    condBlockB (generalizedWState α₀ α₁) i j b b' =
      match i, j, b, b' with
      | 0, 0, 0, 0 => (α₀ : ℂ)
      | 0, 0, 1, 1 => (α₁ : ℂ)
      | 0, 1, 1, 0 => (Real.sqrt (α₁ * (1 - α₀ - α₁)) : ℂ)
      | 1, 0, 0, 1 => (Real.sqrt (α₁ * (1 - α₀ - α₁)) : ℂ)
      | 1, 1, 0, 0 => ((1 - α₀ - α₁ : ℝ) : ℂ)
      | _, _, _, _ => 0 := by
  simp only [condBlockB_apply, generalizedWState_apply, Fin.sum_univ_two, generalizedWVec_apply]
  fin_cases i <;> fin_cases j <;> fin_cases b <;> fin_cases b' <;>
    simp [Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h₀, Real.mul_self_sqrt h₁, Real.mul_self_sqrt h₂,
      Real.sqrt_mul h₁, mul_comm (Real.sqrt (1 - α₀ - α₁))]

theorem isVQMC_generalizedWState {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 < α₁)
    (h₂ : 0 < 1 - α₀ - α₁) : IsVQMC (generalizedWState α₀ α₁) := by
  have hden := generalizedWState_isDensityMatrix h₀ h₁.le (by linarith)
  refine isVQMC_of_ker_thetaB_eq_bot hden ?_
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have hent (b b' : Fin 2) :
      (thetaB (generalizedWState α₀ α₁) c) b b' = 0 := by
    rw [hc]; rfl
  have h00 := hent 0 0
  have h01 := hent 0 1
  have h10 := hent 1 0
  have h11 := hent 1 1
  simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two,
    condBlockB_generalizedWState h₀ h₁.le h₂.le] at h00 h01 h10 h11
  simp only [mul_zero, add_zero, zero_add] at h00 h01 h10 h11
  have hsqrt_ne : (Real.sqrt (α₁ * (1 - α₀ - α₁)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h₁ h₂)).ne'
  have hα₁_ne : (α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have hα₂_ne : ((1 - α₀ - α₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂.ne'
  have hc00 : c (0, 0) = 0 := (mul_eq_zero.mp h11).resolve_right hα₁_ne
  have hc01 : c (0, 1) = 0 := (mul_eq_zero.mp h10).resolve_right hsqrt_ne
  have hc10 : c (1, 0) = 0 := (mul_eq_zero.mp h01).resolve_right hsqrt_ne
  rw [hc00, zero_mul, zero_add] at h00
  have hc11 : c (1, 1) = 0 := (mul_eq_zero.mp h00).resolve_right hα₂_ne
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [hc00, hc01, hc10, hc11]

theorem isVQMC_wState : IsVQMC wState :=
  isVQMC_generalizedWState (by norm_num) (by norm_num) (by norm_num)

/-- Block-Kronecker embedding `|a⟩⟨b| ⊗ M` into `CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) ...`. -/
private def kronBlock (a b : Fin 2)
    (M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.ofMatrix
    (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis a b) ⊗ₖ CStarMatrix.ofMatrix.symm M)

private lemma kronBlock_apply (a b : Fin 2)
    (M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2) (p q : Fin 2 × Fin 2) :
    kronBlock a b M (i, p) (j, q) = if a = i ∧ b = j then M p q else 0 := by
  simp only [kronBlock, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.stdBasis_apply]
  split_ifs <;> simp

private lemma star_kronBlock (a b : Fin 2)
    (M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    star (kronBlock a b M) = kronBlock b a (star M) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [CStarMatrix.star_apply, kronBlock_apply]
  by_cases hi : b = i <;> by_cases hj : a = j <;> simp [hi, hj]

private lemma partialTraceRight_kronBlock (a b : Fin 2)
    (M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    CStarMatrix.partialTraceRightLinearMap (Fin 2) (Fin 2 × Fin 2) (kronBlock a b M) =
      CStarMatrix.trace M • CStarMatrix.stdBasis a b := by
  ext i j
  simp only [CStarMatrix.partialTraceRightLinearMap_apply, kronBlock_apply,
    CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.stdBasis_apply]
  split_ifs <;> simp

private lemma choiApply_kronBlock (a b : Fin 2)
    (M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (X : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix.choiEquiv.symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv.symm (kronBlock a b M)) X = X a b • M := by
  ext p q
  rw [CStarMatrix.choiEquiv_symm_apply]
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply, kronBlock_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Corrected Choi matrix `J_{\mathscr{R}}` of the virtual recovery map for the generalized W
state (Eq. (34) of the paper with `√(α₁(1 - α₀ - α₁))` in the third term so that
`J_{\mathscr{R}}` is Hermitian). -/
def generalizedWChoi (α₀ α₁ : ℝ) :
    CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  let ρ := generalizedWState α₀ α₁
  let α₂ := 1 - α₀ - α₁
  ((α₂⁻¹ : ℝ) : ℂ) • kronBlock 0 0 (condBlockBC ρ 1 1) +
  (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) • kronBlock 0 1 (condBlockBC ρ 1 0) +
  (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) • kronBlock 1 0 (condBlockBC ρ 0 1) +
  (((α₁ * α₂)⁻¹ : ℝ) : ℂ) • kronBlock 1 1
    ((α₂ : ℂ) • condBlockBC ρ 0 0 - (α₀ : ℂ) • condBlockBC ρ 1 1)

private lemma generalizedWChoi_eq_kronBlock (α₀ α₁ : ℝ) :
    generalizedWChoi α₀ α₁ =
      let ρ := generalizedWState α₀ α₁
      let α₂ := 1 - α₀ - α₁
      ((α₂⁻¹ : ℝ) : ℂ) • kronBlock 0 0 (condBlockBC ρ 1 1) +
      (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) • kronBlock 0 1 (condBlockBC ρ 1 0) +
      (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) • kronBlock 1 0 (condBlockBC ρ 0 1) +
      (((α₁ * α₂)⁻¹ : ℝ) : ℂ) • kronBlock 1 1
        ((α₂ : ℂ) • condBlockBC ρ 0 0 - (α₀ : ℂ) • condBlockBC ρ 1 1) := by rfl

@[simp] theorem generalizedWChoi_apply (α₀ α₁ : ℝ) (i j : Fin 2) (p q : Fin 2 × Fin 2) :
    generalizedWChoi α₀ α₁ (i, p) (j, q) =
      let ρ := generalizedWState α₀ α₁
      let α₂ := 1 - α₀ - α₁
      match i, j with
      | 0, 0 => ((α₂⁻¹ : ℝ) : ℂ) * condBlockBC ρ 1 1 p q
      | 0, 1 => (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) * condBlockBC ρ 1 0 p q
      | 1, 0 => (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) * condBlockBC ρ 0 1 p q
      | 1, 1 => (((α₁ * α₂)⁻¹ : ℝ) : ℂ) *
          ((α₂ : ℂ) * condBlockBC ρ 0 0 p q - (α₀ : ℂ) * condBlockBC ρ 1 1 p q) := by
  rw [generalizedWChoi_eq_kronBlock]
  fin_cases i <;> fin_cases j <;>
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.sub_apply,
      kronBlock_apply] <;> simp

theorem generalizedWChoi_def (α₀ α₁ : ℝ) :
    generalizedWChoi α₀ α₁ =
      let ρ := generalizedWState α₀ α₁
      let α₂ := 1 - α₀ - α₁
      CStarMatrix.ofMatrix (Matrix.of fun (x y : Fin 2 × (Fin 2 × Fin 2)) ↦
        match x.1, y.1 with
        | 0, 0 => ((α₂⁻¹ : ℝ) : ℂ) * condBlockBC ρ 1 1 x.2 y.2
        | 0, 1 => (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) * condBlockBC ρ 1 0 x.2 y.2
        | 1, 0 => (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) * condBlockBC ρ 0 1 x.2 y.2
        | 1, 1 => (((α₁ * α₂)⁻¹ : ℝ) : ℂ) *
            ((α₂ : ℂ) * condBlockBC ρ 0 0 x.2 y.2 -
              (α₀ : ℂ) * condBlockBC ρ 1 1 x.2 y.2)) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  exact generalizedWChoi_apply α₀ α₁ i j p q

theorem isSelfAdjoint_generalizedWChoi (α₀ α₁ : ℝ) : IsSelfAdjoint (generalizedWChoi α₀ α₁) := by
  rw [isSelfAdjoint_iff, generalizedWChoi_eq_kronBlock]
  set ρ := generalizedWState α₀ α₁
  set α₂ := 1 - α₀ - α₁
  have hρ_sa : IsSelfAdjoint ρ := by
    rw [isSelfAdjoint_iff]
    ext x y
    simp [ρ, CStarMatrix.star_apply, mul_comm]
  have hadj (i j : Fin 2) : star (condBlockBC ρ i j) = condBlockBC ρ j i :=
    condBlockBC_adjoint hρ_sa i j
  simp only [star_add, star_ofReal_smul, star_kronBlock, star_sub, hadj]
  abel

private lemma trace_condBlockBC_generalizedWState {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁)
    (h₂ : 0 ≤ 1 - α₀ - α₁) (i j : Fin 2) :
    CStarMatrix.trace (condBlockBC (generalizedWState α₀ α₁) i j) =
      match i, j with
      | 0, 0 => ((α₀ + α₁ : ℝ) : ℂ)
      | 1, 1 => ((1 - α₀ - α₁ : ℝ) : ℂ)
      | _, _ => 0 := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, condBlockBC_apply, generalizedWState_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, generalizedWVec_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h₀, Real.mul_self_sqrt h₁, Real.mul_self_sqrt h₂]

theorem partialTraceRightLinearMap_generalizedWChoi {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 < α₁)
    (h₂ : 0 < 1 - α₀ - α₁) :
    CStarMatrix.partialTraceRightLinearMap (Fin 2) (Fin 2 × Fin 2)
        (generalizedWChoi α₀ α₁) = 1 := by
  rw [generalizedWChoi_eq_kronBlock]
  dsimp only
  simp only [map_add, map_smul, partialTraceRight_kronBlock, CStarMatrix.trace_sub,
    CStarMatrix.trace_smul, smul_eq_mul,
    trace_condBlockBC_generalizedWState h₀ h₁.le h₂.le]
  have hα₁_ne : (α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have hα₂_ne : (1 - (α₀ : ℂ) - (α₁ : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr h₂.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.stdBasis_apply, CStarMatrix.one_apply]
  · simp only [Fin.isValue, Fin.zero_eta, and_self, ↓reduceIte, mul_one, one_ne_zero, and_false,
      mul_zero, add_zero, and_true, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_add, mul_inv_rev]
    exact inv_mul_cancel₀ hα₂_ne
  · simp
  · simp
  · simp
    field_simp [hα₁_ne, hα₂_ne]
    ring

/-- Linear recovery map `B → BC` associated to the corrected Choi matrix `generalizedWChoi`. -/
def generalizedWRecoveryMap (α₀ α₁ : ℝ) :
    CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  CStarMatrix.choiEquiv.symm
    (CStarMatrix.blockNonUnitalStarAlgEquiv.symm (generalizedWChoi α₀ α₁))

theorem generalizedWRecoveryMap_def (α₀ α₁ : ℝ) :
    generalizedWRecoveryMap α₀ α₁ =
      CStarMatrix.choiEquiv.symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv.symm (generalizedWChoi α₀ α₁)) := by rfl

theorem choiMatrix_generalizedWRecoveryMap (α₀ α₁ : ℝ) :
    CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.choiMatrix (generalizedWRecoveryMap α₀ α₁)) = generalizedWChoi α₀ α₁ := by
  rw [generalizedWRecoveryMap_def, ← CStarMatrix.choiEquiv_apply, LinearEquiv.apply_symm_apply,
    StarAlgEquiv.apply_symm_apply]

theorem isHPTP_generalizedWRecoveryMap {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 < α₁)
    (h₂ : 0 < 1 - α₀ - α₁) : QuantumInformation.IsHPTP (generalizedWRecoveryMap α₀ α₁) := by
  rw [QuantumInformation.isHPTP_iff_choiMatrix, choiMatrix_generalizedWRecoveryMap]
  exact ⟨isSelfAdjoint_generalizedWChoi α₀ α₁,
    partialTraceRightLinearMap_generalizedWChoi h₀ h₁ h₂⟩

theorem generalizedWRecoveryMap_recovers {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 < α₁)
    (h₂ : 0 < 1 - α₀ - α₁) :
    idTensorLinearMap (Fin 2) (generalizedWRecoveryMap α₀ α₁)
      (partialTraceC (Fin 2) (Fin 2) (Fin 2) (generalizedWState α₀ α₁)) =
      generalizedWState α₀ α₁ := by
  rw [idTensorLinearMap_partialTraceC_eq_iff]
  intro i j
  rw [generalizedWRecoveryMap_def, generalizedWChoi_eq_kronBlock]
  dsimp only
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, choiApply_kronBlock]
  have hα₁_ne : (α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have hα₂_ne : (1 - (α₀ : ℂ) - (α₁ : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr h₂.ne'
  have hsq_ne : (Real.sqrt (α₁ * (1 - α₀ - α₁)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h₁ h₂)).ne'
  ext p q
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.sub_apply,
    condBlockB_generalizedWState h₀ h₁.le h₂.le]
  fin_cases i <;> fin_cases j <;> simp only [mul_zero, zero_mul, add_zero, zero_add] <;> push_cast
  · field_simp [hα₁_ne, hα₂_ne]
    ring
  · field_simp [hsq_ne]
  · field_simp [hsq_ne]
  · field_simp [hα₂_ne]

/-- Verbatim printed Choi matrix in Eq. (34) (`main.tex:309-312`), containing
`√(α₀(1 - α₀ - α₁))` in the third term (`|1⟩⟨0|`). -/
def printedGeneralizedWChoi (α₀ α₁ : ℝ) :
    CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  let ρ := generalizedWState α₀ α₁
  let α₂ := 1 - α₀ - α₁
  ((α₂⁻¹ : ℝ) : ℂ) • kronBlock 0 0 (condBlockBC ρ 1 1) +
  (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) • kronBlock 0 1 (condBlockBC ρ 1 0) +
  (((Real.sqrt (α₀ * α₂))⁻¹ : ℝ) : ℂ) • kronBlock 1 0 (condBlockBC ρ 0 1) +
  (((α₁ * α₂)⁻¹ : ℝ) : ℂ) • kronBlock 1 1
    ((α₂ : ℂ) • condBlockBC ρ 0 0 - (α₀ : ℂ) • condBlockBC ρ 1 1)

private lemma printedGeneralizedWChoi_eq_kronBlock (α₀ α₁ : ℝ) :
    printedGeneralizedWChoi α₀ α₁ =
      let ρ := generalizedWState α₀ α₁
      let α₂ := 1 - α₀ - α₁
      ((α₂⁻¹ : ℝ) : ℂ) • kronBlock 0 0 (condBlockBC ρ 1 1) +
      (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) • kronBlock 0 1 (condBlockBC ρ 1 0) +
      (((Real.sqrt (α₀ * α₂))⁻¹ : ℝ) : ℂ) • kronBlock 1 0 (condBlockBC ρ 0 1) +
      (((α₁ * α₂)⁻¹ : ℝ) : ℂ) • kronBlock 1 1
        ((α₂ : ℂ) • condBlockBC ρ 0 0 - (α₀ : ℂ) • condBlockBC ρ 1 1) := by rfl

@[simp] theorem printedGeneralizedWChoi_apply (α₀ α₁ : ℝ) (i j : Fin 2)
    (p q : Fin 2 × Fin 2) :
    printedGeneralizedWChoi α₀ α₁ (i, p) (j, q) =
      let ρ := generalizedWState α₀ α₁
      let α₂ := 1 - α₀ - α₁
      match i, j with
      | 0, 0 => ((α₂⁻¹ : ℝ) : ℂ) * condBlockBC ρ 1 1 p q
      | 0, 1 => (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) * condBlockBC ρ 1 0 p q
      | 1, 0 => (((Real.sqrt (α₀ * α₂))⁻¹ : ℝ) : ℂ) * condBlockBC ρ 0 1 p q
      | 1, 1 => (((α₁ * α₂)⁻¹ : ℝ) : ℂ) *
          ((α₂ : ℂ) * condBlockBC ρ 0 0 p q - (α₀ : ℂ) * condBlockBC ρ 1 1 p q) := by
  rw [printedGeneralizedWChoi_eq_kronBlock]
  fin_cases i <;> fin_cases j <;>
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.sub_apply,
      kronBlock_apply] <;> simp

theorem printedGeneralizedWChoi_def (α₀ α₁ : ℝ) :
    printedGeneralizedWChoi α₀ α₁ =
      let ρ := generalizedWState α₀ α₁
      let α₂ := 1 - α₀ - α₁
      CStarMatrix.ofMatrix (Matrix.of fun (x y : Fin 2 × (Fin 2 × Fin 2)) ↦
        match x.1, y.1 with
        | 0, 0 => ((α₂⁻¹ : ℝ) : ℂ) * condBlockBC ρ 1 1 x.2 y.2
        | 0, 1 => (((Real.sqrt (α₁ * α₂))⁻¹ : ℝ) : ℂ) * condBlockBC ρ 1 0 x.2 y.2
        | 1, 0 => (((Real.sqrt (α₀ * α₂))⁻¹ : ℝ) : ℂ) * condBlockBC ρ 0 1 x.2 y.2
        | 1, 1 => (((α₁ * α₂)⁻¹ : ℝ) : ℂ) *
            ((α₂ : ℂ) * condBlockBC ρ 0 0 x.2 y.2 -
              (α₀ : ℂ) * condBlockBC ρ 1 1 x.2 y.2)) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  exact printedGeneralizedWChoi_apply α₀ α₁ i j p q

/-- Erratum in Eq. (34) (`main.tex:311`): `printedGeneralizedWChoi α₀ α₁` fails to be
self-adjoint whenever `0 < α₀`, `0 < α₁`, `0 < 1 - α₀ - α₁`, and `α₀ ≠ α₁`. -/
theorem printedGeneralizedWChoi_not_isSelfAdjoint {α₀ α₁ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁)
    (h₂ : 0 < 1 - α₀ - α₁) (hne : α₀ ≠ α₁) :
    ¬ IsSelfAdjoint (printedGeneralizedWChoi α₀ α₁) := by
  intro hsa
  have hent := congrArg (fun M : CStarMatrix (Fin 2 × (Fin 2 × Fin 2))
      (Fin 2 × (Fin 2 × Fin 2)) ℂ ↦ M (1, (1, 0)) (0, (0, 0))) hsa.star_eq
  rw [CStarMatrix.star_apply, printedGeneralizedWChoi_apply, printedGeneralizedWChoi_apply] at hent
  simp only [condBlockBC_apply, generalizedWState_apply, generalizedWVec_apply] at hent
  norm_num [Complex.star_def, Complex.conj_ofReal] at hent
  have hlhs : ((Real.sqrt (α₁ * (1 - α₀ - α₁)) : ℂ)⁻¹) *
      ((Real.sqrt (1 - α₀ - α₁) : ℂ) * (Real.sqrt α₁ : ℂ)) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul h₂.le, mul_comm (1 - α₀ - α₁) α₁,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos h₁ h₂)).ne', Complex.ofReal_one]
  have hrhs : ((Real.sqrt (α₀ * (1 - α₀ - α₁)) : ℂ)⁻¹) *
      ((Real.sqrt α₁ : ℂ) * (Real.sqrt (1 - α₀ - α₁) : ℂ)) =
      ((Real.sqrt α₁ / Real.sqrt α₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.sqrt_mul h₀.le, mul_inv, mul_comm (Real.sqrt α₁), ← mul_assoc,
      mul_assoc (Real.sqrt α₀)⁻¹, inv_mul_cancel₀ (Real.sqrt_pos.mpr h₂).ne', mul_one,
      mul_comm, div_eq_mul_inv]
  rw [hlhs, hrhs] at hent
  have hreal : (1 : ℝ) = Real.sqrt α₁ / Real.sqrt α₀ := Complex.ofReal_inj.mp hent
  have hsq : Real.sqrt α₀ = Real.sqrt α₁ := by
    have hpos : Real.sqrt α₀ ≠ 0 := (Real.sqrt_pos.mpr h₀).ne'
    field_simp [hpos] at hreal
    exact hreal
  have heq : α₀ = α₁ := by
    calc α₀ = Real.sqrt α₀ * Real.sqrt α₀ := (Real.mul_self_sqrt h₀.le).symm
      _ = Real.sqrt α₁ * Real.sqrt α₁ := by rw [hsq]
      _ = α₁ := Real.mul_self_sqrt h₁.le
  exact hne heq

/-- Concrete witness for the `main.tex:311` typo at `α₀ = 1 / 4`, `α₁ = 1 / 2`. -/
theorem printedGeneralizedWChoi_quarter_half_not_isSelfAdjoint :
    ¬ IsSelfAdjoint (printedGeneralizedWChoi (1 / 4) (1 / 2)) :=
  printedGeneralizedWChoi_not_isSelfAdjoint
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GeneralizedWState

/-! ### 3. GHZ State -/

section GHZState

/-- Three-qubit GHZ state vector `|GHZ⟩ = (|000⟩ + |111⟩) / √2`. -/
def ghzVec : Fin 2 × (Fin 2 × Fin 2) → ℂ
  | (0, (0, 0)) => (Real.sqrt 2 : ℂ)⁻¹
  | (1, (1, 1)) => (Real.sqrt 2 : ℂ)⁻¹
  | _ => 0

theorem ghzVec_def : ghzVec = fun x : Fin 2 × (Fin 2 × Fin 2) ↦
    match x with
    | (0, (0, 0)) => (Real.sqrt 2 : ℂ)⁻¹
    | (1, (1, 1)) => (Real.sqrt 2 : ℂ)⁻¹
    | _ => 0 := by rfl

@[simp] theorem ghzVec_apply (a b c : Fin 2) :
    ghzVec (a, (b, c)) =
      if (a, (b, c)) = (0, (0, 0)) ∨ (a, (b, c)) = (1, (1, 1)) then
        (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [ghzVec]

/-- Three-qubit GHZ density matrix `|GHZ⟩⟨GHZ|`. -/
def ghzState : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.pureState ghzVec

theorem ghzState_def : ghzState = CStarMatrix.pureState ghzVec := by rfl

@[simp] theorem ghzState_apply (x y : Fin 2 × (Fin 2 × Fin 2)) :
    ghzState x y = ghzVec x * star (ghzVec y) := by rfl

private lemma inv_sqrt_two_mul_inv_sqrt_two :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem ghzState_isDensityMatrix : CStarMatrix.IsDensityMatrix ghzState := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ghzVec_apply]
  norm_num [inv_sqrt_two_mul_inv_sqrt_two]

/-- The three-qubit GHZ state is not a VQMC. -/
theorem not_isVQMC_ghzState : ¬ IsVQMC ghzState := by
  rw [isVQMC_iff_ker_thetaB_le_ker_thetaBC ghzState_isDensityMatrix]
  intro hker
  let c : Fin 2 × Fin 2 → ℂ := fun ij ↦ if ij = (0, 1) then 1 else 0
  have hcB : thetaB ghzState c = 0 := by
    ext b b'
    simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      condBlockB_apply, ghzState_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ghzVec_apply,
      CStarMatrix.zero_apply, c]
    fin_cases b <;> fin_cases b' <;> simp
  have hcBC : thetaBC ghzState c = 0 := hker (LinearMap.mem_ker.mpr hcB)
  have hval := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
    M (0, 0) (1, 1)) hcBC
  simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockBC_apply, ghzState_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ghzVec_apply,
    CStarMatrix.zero_apply, c] at hval
  norm_num [inv_sqrt_two_mul_inv_sqrt_two] at hval

end GHZState

/-! ### 4. Examples 1 and 2: Depolarized W and GHZ States -/

section DepolarizedStates

/-- Depolarized three-qubit W state `W(p) = (1 - p) |W⟩⟨W| + (p / 8) I₈`. -/
def depolarizedW (p : ℝ) :
    CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  (1 - p : ℂ) • wState + (p / 8 : ℂ) • 1

theorem depolarizedW_def (p : ℝ) :
    depolarizedW p = (1 - p : ℂ) • wState + (p / 8 : ℂ) • 1 := by rfl

@[simp] theorem depolarizedW_apply (p : ℝ) (x y : Fin 2 × (Fin 2 × Fin 2)) :
    depolarizedW p x y =
      (1 - p : ℂ) * wState x y + (p / 8 : ℂ) * (1 : CStarMatrix _ _ ℂ) x y := by rfl

theorem depolarizedW_isDensityMatrix {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    CStarMatrix.IsDensityMatrix (depolarizedW p) := by
  have hmm : CStarMatrix.IsDensityMatrix
      ((8⁻¹ : ℝ) •
        (1 : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ)) := by
    simpa using CStarMatrix.isDensityMatrix_inv_card_smul_one (n := Fin 2 × (Fin 2 × Fin 2))
  have heq : depolarizedW p =
      ((1 - p : ℝ) : ℂ) • wState +
        (p : ℂ) • ((8⁻¹ : ℝ) •
          (1 : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ)) := by
    ext x y
    simp only [depolarizedW_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast
    ring
  rw [heq]
  exact isDensityMatrix_convex wState_isDensityMatrix hmm (sub_nonneg.mpr hp.2) hp.1 (by ring)

/-- **Example 1**: the depolarized W state `W(p)` is a VQMC for every `p ∈ [0, 1]`. -/
theorem isVQMC_depolarizedW : ∀ p ∈ Set.Icc (0 : ℝ) 1, IsVQMC (depolarizedW p) := by
  intro p hp
  have hden := depolarizedW_isDensityMatrix hp
  by_cases hp1 : p = 1
  · subst hp1
    have heq : depolarizedW 1 =
        (Fintype.card (Fin 2 × (Fin 2 × Fin 2)) : ℝ)⁻¹ •
          (1 : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ) := by
      ext x y
      simp only [depolarizedW_apply, CStarMatrix.smul_apply, Complex.real_smul]
      norm_num
    rw [heq]
    exact (isQMC_maximallyMixed (Fin 2) (Fin 2) (Fin 2)).isVQMC
  · have hp_lt : p < 1 := lt_of_le_of_ne hp.2 hp1
    refine isVQMC_of_ker_thetaB_eq_bot hden ?_
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hent (b b' : Fin 2) : (thetaB (depolarizedW p) c) b b' = 0 := by rw [hc]; rfl
    have h00 := hent 0 0
    have h01 := hent 0 1
    have h10 := hent 1 0
    have h11 := hent 1 1
    have hB (i j b b' : Fin 2) : condBlockB (depolarizedW p) i j b b' =
        ((1 - p : ℝ) : ℂ) * condBlockB wState i j b b' +
          ((p / 8 : ℝ) : ℂ) *
            condBlockB (1 : CStarMatrix (Fin 2 × (Fin 2 × Fin 2))
              (Fin 2 × (Fin 2 × Fin 2)) ℂ) i j b b' := by
      rw [depolarizedW_def, condBlockB_add, condBlockB_smul, condBlockB_smul]
      simp [Complex.ofReal_sub, Complex.ofReal_div]
    simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two, hB, wState_def,
      condBlockB_generalizedWState (α₀ := 1 / 3) (α₁ := 1 / 3) (by norm_num) (by norm_num)
        (by norm_num),
      condBlockB_one] at h00 h01 h10 h11
    simp only [Fintype.card_fin] at h00 h01 h10 h11
    norm_num at h00 h01 h10 h11
    have h1mp : (1 - (p : ℂ)) ≠ 0 := by
      simpa [Complex.ofReal_sub] using
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hp_lt))
    have h3 : (1 - (p : ℂ)) / 3 ≠ 0 := div_ne_zero h1mp (by norm_num)
    have hc01 : c (0, 1) = 0 := h10.resolve_right h1mp
    have hc10 : c (1, 0) = 0 := h01.resolve_right h1mp
    have h4mp : (4 - p : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < 4 - p := by linarith [hp.2]
      exact_mod_cast hpos.ne'
    have hdiff : c (1, 1) * ((1 - p : ℂ) / 3) = 0 := by
      linear_combination h00 - h11
    have hc11 : c (1, 1) = 0 := (mul_eq_zero.mp hdiff).resolve_right h3
    rw [hc11, zero_mul, add_zero] at h11
    have hc00 : c (0, 0) = 0 := by
      have h11' : c (0, 0) * ((4 - p : ℂ) / 12) = 0 := by
        linear_combination h11
      exact (mul_eq_zero.mp h11').resolve_right (div_ne_zero h4mp (by norm_num))
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [hc00, hc01, hc10, hc11]

private lemma inv_sqrt_three_mul_self :
    (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (1 / 3 : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Printed-block erratum in Example 1 (`main.tex:361-368, 383, 386, 394`): the off-diagonal
blocks `Q_{BC}^{(01)}`, `Q_{BC}^{(10)}`, `Q_B^{(01)}`, and `Q_B^{(10)}` of `depolarizedW p` carry
`(1 - p) / 3` rather than `1 / 3` (differing whenever `p ≠ 0`), and at `p = 1` these blocks
vanish so `{Q_B^{(ij)}}` is not linearly independent even though `W(1)` is a VQMC. -/
theorem depolarizedW_offDiag_erratum (p : ℝ) :
    condBlockBC (depolarizedW p) 0 1 (1, 0) (0, 0) = (((1 - p : ℝ) / 3 : ℝ) : ℂ) ∧
    condBlockBC (depolarizedW p) 1 0 (0, 0) (1, 0) = (((1 - p : ℝ) / 3 : ℝ) : ℂ) ∧
    condBlockB (depolarizedW p) 0 1 1 0 = (((1 - p : ℝ) / 3 : ℝ) : ℂ) ∧
    condBlockB (depolarizedW p) 1 0 0 1 = (((1 - p : ℝ) / 3 : ℝ) : ℂ) ∧
    (p ≠ 0 → condBlockB (depolarizedW p) 0 1 1 0 ≠ 1 / 3) ∧
    ¬ LinearIndependent ℂ
      (fun ij : Fin 2 × Fin 2 ↦ condBlockB (depolarizedW 1) ij.1 ij.2) := by
  have hw01 : wState (0, (1, 0)) (1, (0, 0)) = (1 / 3 : ℂ) := by
    simp only [wState_apply, generalizedWState_apply, generalizedWVec_apply]
    norm_num [Complex.conj_ofReal, inv_sqrt_three_mul_self]
  have hw10 : wState (1, (0, 0)) (0, (1, 0)) = (1 / 3 : ℂ) := by
    simp only [wState_apply, generalizedWState_apply, generalizedWVec_apply]
    norm_num [Complex.conj_ofReal, inv_sqrt_three_mul_self]
  have hbc01 : condBlockBC (depolarizedW p) 0 1 (1, 0) (0, 0) = (((1 - p : ℝ) / 3 : ℝ) : ℂ) := by
    simp only [condBlockBC_apply, depolarizedW_apply, hw01, CStarMatrix.one_apply]
    norm_num [Complex.ofReal_sub, Complex.ofReal_div]
    ring
  have hbc10 : condBlockBC (depolarizedW p) 1 0 (0, 0) (1, 0) = (((1 - p : ℝ) / 3 : ℝ) : ℂ) := by
    simp only [condBlockBC_apply, depolarizedW_apply, hw10, CStarMatrix.one_apply]
    norm_num [Complex.ofReal_sub, Complex.ofReal_div]
    ring
  have hb01 : condBlockB (depolarizedW p) 0 1 1 0 = (((1 - p : ℝ) / 3 : ℝ) : ℂ) := by
    simp only [condBlockB_apply, depolarizedW_apply, Fin.sum_univ_two, wState_apply,
      generalizedWState_apply, generalizedWVec_apply, CStarMatrix.one_apply]
    norm_num [Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_div]
    rw [inv_sqrt_three_mul_self]
    ring
  have hb10 : condBlockB (depolarizedW p) 1 0 0 1 = (((1 - p : ℝ) / 3 : ℝ) : ℂ) := by
    simp only [condBlockB_apply, depolarizedW_apply, Fin.sum_univ_two, wState_apply,
      generalizedWState_apply, generalizedWVec_apply, CStarMatrix.one_apply]
    norm_num [Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_div]
    rw [inv_sqrt_three_mul_self]
    ring
  refine ⟨hbc01, hbc10, hb01, hb10, ?_, ?_⟩
  · intro hp0 heq
    rw [hb01] at heq
    have hreal : (1 - p) / 3 = 1 / 3 := Complex.ofReal_inj.mp (by simpa using heq)
    exact hp0 (by linarith)
  · intro hlin
    have hzero : condBlockB (depolarizedW 1) 0 1 = 0 := by
      ext b b'
      simp [condBlockB_apply, depolarizedW_apply]
    exact hlin.ne_zero (0, 1) hzero

/-- Depolarized three-qubit GHZ state `G(p) = (1 - p) |GHZ⟩⟨GHZ| + (p / 8) I₈`. -/
def depolarizedGHZ (p : ℝ) :
    CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  (1 - p : ℂ) • ghzState + (p / 8 : ℂ) • 1

theorem depolarizedGHZ_def (p : ℝ) :
    depolarizedGHZ p = (1 - p : ℂ) • ghzState + (p / 8 : ℂ) • 1 := by rfl

@[simp] theorem depolarizedGHZ_apply (p : ℝ) (x y : Fin 2 × (Fin 2 × Fin 2)) :
    depolarizedGHZ p x y =
      (1 - p : ℂ) * ghzState x y + (p / 8 : ℂ) * (1 : CStarMatrix _ _ ℂ) x y := by rfl

theorem depolarizedGHZ_isDensityMatrix {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    CStarMatrix.IsDensityMatrix (depolarizedGHZ p) := by
  have hmm : CStarMatrix.IsDensityMatrix
      ((8⁻¹ : ℝ) •
        (1 : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ)) := by
    simpa using CStarMatrix.isDensityMatrix_inv_card_smul_one (n := Fin 2 × (Fin 2 × Fin 2))
  have heq : depolarizedGHZ p =
      ((1 - p : ℝ) : ℂ) • ghzState +
        (p : ℂ) • ((8⁻¹ : ℝ) •
          (1 : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ)) := by
    ext x y
    simp only [depolarizedGHZ_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast
    ring
  rw [heq]
  exact isDensityMatrix_convex ghzState_isDensityMatrix hmm (sub_nonneg.mpr hp.2) hp.1 (by ring)

/-- **Example 2**: the depolarized GHZ state `G(p)` is not a VQMC for any `p ∈ [0, 1)`. -/
theorem not_isVQMC_depolarizedGHZ :
    ∀ p ∈ Set.Ico (0 : ℝ) 1, ¬ IsVQMC (depolarizedGHZ p) := by
  intro p hp
  have hden := depolarizedGHZ_isDensityMatrix ⟨hp.1, hp.2.le⟩
  rw [isVQMC_iff_ker_thetaB_le_ker_thetaBC hden]
  intro hker
  let c : Fin 2 × Fin 2 → ℂ := fun ij ↦ if ij = (0, 1) then 1 else 0
  have hcB : thetaB (depolarizedGHZ p) c = 0 := by
    ext b b'
    simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      condBlockB_apply, depolarizedGHZ_apply, ghzState_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ghzVec_apply, CStarMatrix.one_apply, CStarMatrix.zero_apply, c]
    fin_cases b <;> fin_cases b' <;> simp
  have hcBC : thetaBC (depolarizedGHZ p) c = 0 := hker (LinearMap.mem_ker.mpr hcB)
  have hval := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
    M (0, 0) (1, 1)) hcBC
  simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    condBlockBC_apply, depolarizedGHZ_apply, ghzState_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, ghzVec_apply, CStarMatrix.one_apply, CStarMatrix.zero_apply, c] at hval
  norm_num [inv_sqrt_two_mul_inv_sqrt_two] at hval
  have h1mp : (1 - (p : ℂ)) ≠ 0 := by
    have hne : ((1 - p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hp.2))
    simpa [Complex.ofReal_sub] using hne
  exact h1mp hval

theorem isVQMC_depolarizedGHZ_one : IsVQMC (depolarizedGHZ 1) := by
  have heq : depolarizedGHZ 1 = depolarizedW 1 := by
    ext x y
    simp [depolarizedGHZ_apply, depolarizedW_apply]
  rw [heq]
  exact isVQMC_depolarizedW 1 ⟨by norm_num, le_rfl⟩

end DepolarizedStates

/-! ### 5. Example 3: Mixture of GHZ and W States -/

section GHZMixW

/-- Mixture of three-qubit GHZ and W states `GW(p) = p |GHZ⟩⟨GHZ| + (1 - p) |W⟩⟨W|`. -/
def ghzMixW (p : ℝ) :
    CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  (p : ℂ) • ghzState + (1 - p : ℂ) • wState

theorem ghzMixW_def (p : ℝ) : ghzMixW p = (p : ℂ) • ghzState + (1 - p : ℂ) • wState := by rfl

@[simp] theorem ghzMixW_apply (p : ℝ) (x y : Fin 2 × (Fin 2 × Fin 2)) :
    ghzMixW p x y = (p : ℂ) * ghzState x y + (1 - p : ℂ) * wState x y := by rfl

theorem ghzMixW_isDensityMatrix {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    CStarMatrix.IsDensityMatrix (ghzMixW p) := by
  have heq : ghzMixW p = (p : ℂ) • ghzState + ((1 - p : ℝ) : ℂ) • wState := by
    ext x y
    simp only [ghzMixW_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub]
    norm_num
  rw [heq]
  exact isDensityMatrix_convex ghzState_isDensityMatrix wState_isDensityMatrix hp.1
    (sub_nonneg.mpr hp.2) (by ring)

private lemma condBlockB_ghzState (i j b b' : Fin 2) :
    condBlockB ghzState i j b b' =
      match i, j, b, b' with
      | 0, 0, 0, 0 => (1 / 2 : ℂ)
      | 1, 1, 1, 1 => (1 / 2 : ℂ)
      | _, _, _, _ => 0 := by
  simp only [condBlockB_apply, ghzState_apply, Fin.sum_univ_two, ghzVec_apply]
  fin_cases i <;> fin_cases j <;> fin_cases b <;> fin_cases b' <;>
    simp [inv_sqrt_two_mul_inv_sqrt_two]

private lemma condBlockB_ghzMixW (p : ℝ) (i j b b' : Fin 2) :
    condBlockB (ghzMixW p) i j b b' =
      (p : ℂ) * condBlockB ghzState i j b b' +
        ((1 - p : ℝ) : ℂ) * condBlockB wState i j b b' := by
  rw [ghzMixW_def, condBlockB_add, condBlockB_smul, condBlockB_smul]
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
  norm_num

private lemma det_ghzMixW_zero_iff {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    -p ^ 2 + 14 * p - 4 = 0 ↔ p = 7 - 3 * Real.sqrt 5 := by
  constructor
  · intro hq
    have hsq : (p - 7) ^ 2 = (3 * Real.sqrt 5) ^ 2 := by
      have h5 : (3 * Real.sqrt 5) ^ 2 = 45 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have hlt : 7 + 3 * Real.sqrt 5 ≤ 1 := by linarith [hp.2]
      have h2lt : (2 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    · linarith
  · intro hp0
    subst hp0
    have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq]

/-- **Example 3**: for `p ∈ [0, 1]`, `GW(p) = p |GHZ⟩⟨GHZ| + (1 - p) |W⟩⟨W|` is not a VQMC
if and only if `p = 1` or `p = 7 - 3 √5`. -/
theorem not_isVQMC_ghzMixW_iff :
    ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ¬ IsVQMC (ghzMixW p) ↔ p = 1 ∨ p = 7 - 3 * Real.sqrt 5 := by
  intro p hp
  have hden := ghzMixW_isDensityMatrix hp
  constructor
  · intro hnot
    by_contra hne
    push Not at hne
    obtain ⟨hp1, hp2⟩ := hne
    apply hnot
    refine isVQMC_of_ker_thetaB_eq_bot hden ?_
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hent (b b' : Fin 2) : (thetaB (ghzMixW p) c) b b' = 0 := by rw [hc]; rfl
    have h00 := hent 0 0
    have h01 := hent 0 1
    have h10 := hent 1 0
    have h11 := hent 1 1
    simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two, condBlockB_ghzMixW, condBlockB_ghzState,
      wState_def, condBlockB_generalizedWState (α₀ := 1 / 3) (α₁ := 1 / 3)
        (by norm_num) (by norm_num) (by norm_num)] at h00 h01 h10 h11
    norm_num at h00 h01 h10 h11
    have h1mpC : (1 - (p : ℂ)) ≠ 0 := by
      simpa [Complex.ofReal_sub] using
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hp1))
    have hc01 : c (0, 1) = 0 := h10.resolve_right h1mpC
    have hc10 : c (1, 0) = 0 := h01.resolve_right h1mpC
    have hdet_real : -p ^ 2 + 14 * p - 4 ≠ 0 := mt (det_ghzMixW_zero_iff hp).mp hp2
    have hdetC : ((-p ^ 2 + 14 * p - 4 : ℝ) : ℂ) / 36 ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hdet_real) (by norm_num)
    have helim : c (1, 1) * (((-p ^ 2 + 14 * p - 4 : ℝ) : ℂ) / 36) = 0 := by
      push_cast
      linear_combination ((p : ℂ) / 2 + (1 - (p : ℂ)) / 3) * h11 - ((1 - (p : ℂ)) / 3) * h00
    have hc11 : c (1, 1) = 0 := (mul_eq_zero.mp helim).resolve_right hdetC
    rw [hc11, zero_mul, add_zero] at h11
    have h1mp3 : (1 - (p : ℂ)) * (1 / 3) ≠ 0 := mul_ne_zero h1mpC (by norm_num)
    have hc00 : c (0, 0) = 0 := (mul_eq_zero.mp h11).resolve_right h1mp3
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [hc00, hc01, hc10, hc11]
  · rintro (rfl | rfl)
    · have heq : ghzMixW 1 = ghzState := by
        ext x y
        simp [ghzMixW_apply]
      rw [heq]
      exact not_isVQMC_ghzState
    · rw [isVQMC_iff_ker_thetaB_le_ker_thetaBC hden]
      intro hker
      let p₀ : ℝ := 7 - 3 * Real.sqrt 5
      let c : Fin 2 × Fin 2 → ℂ := fun ij ↦
        if ij = (0, 0) then -((1 - p₀ : ℝ) : ℂ) / 3
        else if ij = (1, 1) then (((2 + p₀ : ℝ) : ℂ) / 6)
        else 0
      have hq : -p₀ ^ 2 + 14 * p₀ - 4 = 0 := (det_ghzMixW_zero_iff hp).mpr rfl
      have hqC : (-(p₀ : ℂ) ^ 2 + 14 * (p₀ : ℂ) - 4) = 0 := by
        exact_mod_cast hq
      have hcB : thetaB (ghzMixW p₀) c = 0 := by
        ext b b'
        simp only [thetaB_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type, Fin.sum_univ_two, condBlockB_ghzMixW, condBlockB_ghzState,
          wState_def, condBlockB_generalizedWState (α₀ := 1 / 3) (α₁ := 1 / 3)
            (by norm_num) (by norm_num) (by norm_num),
          CStarMatrix.zero_apply, c]
        fin_cases b <;> fin_cases b' <;> simp
        · ring
        · linear_combination (1 / 36 : ℂ) * hqC
      have hcBC : thetaBC (ghzMixW p₀) c = 0 := hker (LinearMap.mem_ker.mpr hcB)
      have hval := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
        M (1, 1) (1, 1)) hcBC
      simp only [thetaBC_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
        condBlockBC_apply, ghzMixW_apply, ghzState_apply, wState_apply, generalizedWState_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, ghzVec_apply, generalizedWVec_apply,
        CStarMatrix.zero_apply, c] at hval
      norm_num [inv_sqrt_two_mul_inv_sqrt_two] at hval
      have hp₀_pos : 0 < p₀ := by
        have hlt : 3 * Real.sqrt 5 < 7 := by
          have hsq : (3 * Real.sqrt 5) ^ 2 < 7 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            norm_num
          nlinarith [Real.sqrt_nonneg 5]
        linarith [show p₀ = 7 - 3 * Real.sqrt 5 from rfl]
      have h2p_pos : (0 : ℝ) < 2 + p₀ := by linarith
      rcases hval with hA | hB
      · have hA' : (2 + p₀ : ℝ) = 0 := Complex.ofReal_inj.mp (by push_cast; exact hA)
        exact h2p_pos.ne' hA'
      · exact hp₀_pos.ne' hB

end GHZMixW

end Papers.arxiv_2312_02031

end
