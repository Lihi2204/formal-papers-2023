module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lvzhou Li, Jingquan Luo, "Concise and
   Efficient Quantum Algorithms for Distribution Closeness Testing", arXiv:2302.06084,
   https://arxiv.org/abs/2302.06084. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2302_06084.AmplitudeEstimation
public import Papers.arxiv_2302_06084.Defs

/-!
# Lemma 1 and Quantum Tester (Algorithm 1)

This module formalizes Section 3 (Quantum Algorithm) of Lvzhou Li and Jingquan Luo,
*Concise and Efficient Quantum Algorithms for Distribution Closeness Testing* (`arXiv:2302.06084`):

- **Lemma 1** (, `main.tex:239-256`): encoding the classical probabilities `p_i`
  into the amplitudes of `|0⟩|0⟩|i⟩` via `\tilde{U}_p = (U_p† ⊗ I)(I ⊗ U_copy)(U_p ⊗ I)`.
- **Algorithm 1** (, `main.tex:212-230`): constructing the unitary
  `U = (H)_D (\tilde{U}_p ⊗ |0⟩⟨0| + \tilde{U}_q ⊗ |1⟩⟨1|)_{ABCD} (HX)_D`, proving
  `‖Π U |0, 0, 0, 0⟩‖² = ‖p - q‖₂² / 4`, and compiling Amplitude Estimation with
  `t = max 1 ⌈10π / (νε)⌉` into a structural `QuantumPairTester`.

## Main definitions

- `Papers.arxiv_2302_06084.copyUnitary`, `Papers.arxiv_2302_06084.copyBC`,
  `Papers.arxiv_2302_06084.tildeUnitary`: the copying unitary `U_copy` and `\tilde{U}_p`.
- `Papers.arxiv_2302_06084.lemma1Proj`, `Papers.arxiv_2302_06084.alg1Proj`: the orthogonal
  projectors of Lemma 1 and Algorithm 1.
- `Papers.arxiv_2302_06084.alg1Unitary`, `Papers.arxiv_2302_06084.alg1StateSteps`,
  `Papers.arxiv_2302_06084.compileAE`: Algorithm 1's unitary and compiled oracle circuit.
- `Papers.arxiv_2302_06084.algorithm1WithSteps`, `Papers.arxiv_2302_06084.algorithm1`:
  Algorithm 1 packaged as a `QuantumPairTester`.

## Main results

- `Papers.arxiv_2302_06084.lemma_one`: exact statement of Lemma 1.
- `Papers.arxiv_2302_06084.alg1_state_decomp`, `Papers.arxiv_2302_06084.alg1_proj_norm_sq`:
  the state expansion (`main.tex:262-269`) and squared projection norm `‖p - q‖₂² / 4`
  (`main.tex:271`).
- `Papers.arxiv_2302_06084.algorithm1WithSteps_queryCount`: exact structural query count
  `8 * t - 4`.
-/

public section

namespace Papers.arxiv_2302_06084

open Finset Matrix Cslib.Quantum

/-! ### Copying Unitary and Lemma 1 -/

section LemmaOne

/-- The modular addition permutation `(i, j) ↦ (i, j + i)` on `Fin n × Fin n`. -/
private def copyPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n × Fin n) where
  toFun p := (p.1, p.2 + p.1)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The copying unitary `U_copy` on `Fin n × Fin n` mapping `|i, j⟩ ↦ |i, j + i⟩`, and in
particular `|i, 0⟩ ↦ |i, i⟩` (`main.tex:224`). -/
noncomputable def copyUnitary (n : ℕ) [NeZero n] : Matrix.unitaryGroup (Fin n × Fin n) ℂ :=
  ⟨(copyPerm n)⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- `copyUnitary n` maps `|i, 0⟩` to `|i, i⟩` for every `i : Fin n`. -/
theorem unitaryEquiv_copyUnitary_ket_zero {n : ℕ} [NeZero n] (i : Fin n) :
    unitaryEquiv (copyUnitary n) (ket (i, (0 : Fin n))) = ket (i, i) := by
  ext ⟨a, b⟩
  rw [unitaryEquiv_apply, copyUnitary, Matrix.permMatrix_mulVec]
  simp only [Function.comp_apply, ket_apply, copyPerm, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk,
    Prod.mk.injEq]
  by_cases ha : a = i
  · subst ha
    simp [sub_eq_zero]
  · simp [ha]

/-- The permutation `((a, i), j) ↦ ((a, i), j + i)` acting as `I_A ⊗ U_copy` on `(A × B) × C`. -/
private def copyBCPerm (ιA : Type*) (n : ℕ) [NeZero n] : Equiv.Perm ((ιA × Fin n) × Fin n) where
  toFun x := (x.1, x.2 + x.1.2)
  invFun x := (x.1, x.2 - x.1.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The unitary `I_A ⊗ U_copy` on `(ιA × Fin n) × Fin n`. -/
noncomputable def copyBC (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (n : ℕ) [NeZero n] :
    Matrix.unitaryGroup ((ιA × Fin n) × Fin n) ℂ :=
  ⟨(copyBCPerm ιA n)⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- Coordinate action of `copyBC`: `(copyBC ψ)((a, i), j) = ψ((a, i), j - i)`. -/
theorem unitaryEquiv_copyBC_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    (ψ : EuclideanSpace ℂ ((ιA × Fin n) × Fin n)) (a : ιA) (i j : Fin n) :
    (unitaryEquiv (copyBC ιA n) ψ).ofLp ((a, i), j) = ψ.ofLp ((a, i), j - i) := by
  rw [unitaryEquiv_apply, copyBC, Matrix.permMatrix_mulVec]
  rfl

/-- The conjugated oracle unitary `\tilde{U}_p := (U_p† ⊗ I_C)(I_A ⊗ U_copy)(U_p ⊗ I_C)` on
`(ιA × Fin n) × Fin n` (`main.tex:224,240`). -/
noncomputable def tildeUnitary {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    (U : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    Matrix.unitaryGroup ((ιA × Fin n) × Fin n) ℂ :=
  onFirst U⁻¹ * copyBC ιA n * onFirst U

/-- The orthogonal projector `\Pi := |a₀⟩⟨a₀|_A ⊗ |0⟩⟨0|_B ⊗ I_C` of Lemma 1 (`main.tex:240`). -/
noncomputable def lemma1Proj {ιA : Type*} [DecidableEq ιA] (a₀ : ιA) (n : ℕ) [NeZero n] :
    Matrix ((ιA × Fin n) × Fin n) ((ιA × Fin n) × Fin n) ℂ :=
  Matrix.diagonal fun x ↦ if x.1 = (a₀, 0) then 1 else 0

/-- `lemma1Proj a₀ n` is an orthogonal projector (`IsStarProjection`). -/
theorem isStarProjection_lemma1Proj {ιA : Type*} [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] :
    IsStarProjection (lemma1Proj a₀ n) := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [lemma1Proj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  · ext x y
    simp only [lemma1Proj, Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; split_ifs <;> simp
    · simp [hxy, Ne.symm hxy]

private theorem onFirst_apply_ket_snd {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {n : ℕ} [NeZero n] {a₀ : ιA} {p : PMF (Fin n)}
    (Op : PurifiedQueryOracle ιA a₀ p) (c : Fin n) (a : ιA) (j c' : Fin n) :
    (unitaryEquiv (onFirst Op.unitary) (ket ((a₀, (0 : Fin n)), c))).ofLp ((a, j), c') =
      if c' = c then ((Real.sqrt (p j).toReal : ℝ) : ℂ) * (Op.ancilla j).ofLp a else 0 := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_eq_single (a₀, (0 : Fin n)) (fun ab _ hab ↦ sum_eq_zero fun k _ ↦ by
    simp [ket_apply, hab]) (by simp)]
  rw [sum_eq_single c (fun k _ hk ↦ by simp [ket_apply, hk]) (by simp)]
  simp only [ket_apply, ↓reduceIte, mul_one, onFirst_apply]
  by_cases hc : c' = c
  · subst hc
    simp only [↓reduceIte, mul_one]
    have hcol : (Op.unitary : Matrix (ιA × Fin n) (ιA × Fin n) ℂ) (a, j) (a₀, 0) =
        (unitaryEquiv Op.unitary (ket (a₀, (0 : Fin n)))).ofLp (a, j) := by
      simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]
    rw [hcol, Op.apply_ket_zero, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tensorKet_apply, mul_ite, mul_zero]
    rw [sum_eq_single j (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
    simp
  · simp [hc]

/-- Key entry computation of Lemma 1 (`main.tex:249-255`):
`⟨a₀, 0, k | \tilde{U}_p | a₀, 0, 0⟩ = p_k` for every `k : Fin n`. -/
theorem lemma_one_entry {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    {a₀ : ιA} {p : PMF (Fin n)} (Op : PurifiedQueryOracle ιA a₀ p) (k : Fin n) :
    (unitaryEquiv (tildeUnitary Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n)))).ofLp
      ((a₀, 0), k) = ((p k).toReal : ℂ) := by
  have hinner_eq :
      (unitaryEquiv (tildeUnitary Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n)))).ofLp
        ((a₀, 0), k) =
      inner ℂ (ket ((a₀, (0 : Fin n)), k))
        (unitaryEquiv (tildeUnitary Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n)))) := by
    simp [PiLp.inner_apply, ket_apply]
  rw [hinner_eq, tildeUnitary, unitaryEquiv_mul, unitaryEquiv_mul]
  have hinv_cancel :
      unitaryEquiv (onFirst Op.unitary)
        (unitaryEquiv (onFirst Op.unitary⁻¹)
          (unitaryEquiv (copyBC ιA n)
            (unitaryEquiv (onFirst Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n)))))) =
      unitaryEquiv (copyBC ιA n)
        (unitaryEquiv (onFirst Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n)))) := by
    rw [← unitaryEquiv_mul]
    have hmul : onFirst (κ := Fin n) Op.unitary * onFirst (κ := Fin n) Op.unitary⁻¹ = 1 := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul, coe_onFirst, ← Matrix.mul_kronecker_mul, mul_one]
      have hU : Op.unitary.1 * (Op.unitary⁻¹).1 = 1 :=
        congrArg Subtype.val (mul_inv_cancel Op.unitary)
      rw [hU, Matrix.one_kronecker_one]
      rfl
    rw [hmul, unitaryEquiv_one]
  calc
    inner ℂ (ket ((a₀, (0 : Fin n)), k))
        (unitaryEquiv (onFirst Op.unitary⁻¹)
          (unitaryEquiv (copyBC ιA n)
            (unitaryEquiv (onFirst Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n))))))
        = inner ℂ (unitaryEquiv (onFirst Op.unitary) (ket ((a₀, (0 : Fin n)), k)))
            (unitaryEquiv (copyBC ιA n)
              (unitaryEquiv (onFirst Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n))))) := by
          rw [← (unitaryEquiv (onFirst Op.unitary)).inner_map_map, hinv_cancel]
    _ = ((p k).toReal : ℂ) := by
          rw [PiLp.inner_apply, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type, unitaryEquiv_copyBC_apply, onFirst_apply_ket_snd,
            RCLike.inner_apply]
          have hinner_a : ∀ a : ιA,
              ∑ j : Fin n, ∑ c' : Fin n,
                (if c' - j = 0 then ((Real.sqrt (p j).toReal : ℝ) : ℂ) * (Op.ancilla j).ofLp a
                  else 0) *
                (starRingEnd ℂ) (if c' = k then
                  ((Real.sqrt (p j).toReal : ℝ) : ℂ) * (Op.ancilla j).ofLp a else 0) =
              ((p k).toReal : ℂ) *
                ((Op.ancilla k).ofLp a * (starRingEnd ℂ) ((Op.ancilla k).ofLp a)) :=
            fun a ↦ by
              rw [sum_eq_single k (fun j _ hj ↦ sum_eq_zero fun c' _ ↦ by
                by_cases hck : c' = k
                · subst hck
                  have hne : c' - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
                  simp [hne]
                · simp [hck]) (by simp)]
              rw [sum_eq_single k (fun c' _ hc' ↦ by simp [hc']) (by simp)]
              simp only [↓reduceIte, sub_self, map_mul, Complex.conj_ofReal]
              have hsq : ((Real.sqrt (p k).toReal : ℝ) : ℂ) * ((Real.sqrt (p k).toReal : ℝ) : ℂ) =
                  ((p k).toReal : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
              linear_combination
                ((Op.ancilla k).ofLp a * (starRingEnd ℂ) ((Op.ancilla k).ofLp a)) * hsq
          simp only [hinner_a, ← mul_sum]
          have hnorm :
              ∑ a : ιA, (Op.ancilla k).ofLp a * (starRingEnd ℂ) ((Op.ancilla k).ofLp a) = 1 := by
            have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Op.ancilla k)
            rw [PiLp.inner_apply, Op.orthonormal_ancilla.1 k] at h1
            simp only [RCLike.inner_apply] at h1
            simpa using h1
          rw [hnorm, mul_one]

/-- **Lemma 1** (, `main.tex:239-245`):
For any purified quantum query-access oracle `Op` for a classical distribution `p` on `Fin n`,
`\tilde{U}_p |a₀⟩|0⟩|0⟩ = ∑_{i} p_i |a₀⟩|0⟩|i⟩ + |0^⊥⟩` for a vector `|0^⊥⟩` annihilated by
`\Pi = |a₀⟩⟨a₀| ⊗ |0⟩⟨0| ⊗ I`. -/
theorem lemma_one {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    {a₀ : ιA} {p : PMF (Fin n)} (Op : PurifiedQueryOracle ιA a₀ p) :
    ∃ zeroPerp : EuclideanSpace ℂ ((ιA × Fin n) × Fin n),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := (ιA × Fin n) × Fin n) (lemma1Proj a₀ n) zeroPerp = 0 ∧
      unitaryEquiv (tildeUnitary Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n))) =
        (∑ i : Fin n, ((p i).toReal : ℂ) • ket ((a₀, (0 : Fin n)), i)) + zeroPerp := by
  let main : EuclideanSpace ℂ ((ιA × Fin n) × Fin n) :=
    ∑ i : Fin n, ((p i).toReal : ℂ) • ket ((a₀, (0 : Fin n)), i)
  refine ⟨unitaryEquiv (tildeUnitary Op.unitary) (ket ((a₀, (0 : Fin n)), (0 : Fin n))) - main,
    ?_, by abel⟩
  ext ⟨ab, k⟩
  rw [Matrix.ofLp_toEuclideanCLM, lemma1Proj, Matrix.mulVec_diagonal, PiLp.zero_apply]
  by_cases hab : ab = (a₀, 0)
  · subst hab
    simp only [↓reduceIte, one_mul, PiLp.sub_apply, lemma_one_entry]
    have hmain : main.ofLp ((a₀, 0), k) = ((p k).toReal : ℂ) := by
      simp only [main, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero]
      rw [sum_eq_single k (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
      simp
    rw [hmain, sub_self]
  · simp [hab]

end LemmaOne

/-! ### Algorithm 1 Unitary, Projector, and Compiled Circuit -/

section AlgorithmOne

/-- Single-qubit Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]` as a `Bool`-indexed unitary. -/
noncomputable def hadamardUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup⟩

/-- Single-qubit Pauli-X gate `X = [[0, 1], [1, 0]]` as a `Bool`-indexed unitary. -/
noncomputable def pauliXUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨Cslib.Quantum.pauliX, Cslib.Quantum.pauliX_mem_unitaryGroup⟩

/-- Lift a single-qubit unitary `G` to act on qubit `D` of `AlgState ιA n = (A × B) × C × D`. -/
noncomputable def onD {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ}
    (G : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup (AlgState ιA n) ℂ := by
  let M : Matrix (AlgState ιA n) (AlgState ιA n) ℂ :=
    fun x y ↦ if x.1 = y.1 ∧ x.2.1 = y.2.1 then (G : Matrix Bool Bool ℂ) x.2.2 y.2.2 else 0
  refine ⟨M, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨ab₁, c₁, d₁⟩ ⟨ab₂, c₂, d₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_apply]
  by_cases h1 : ab₁ = ab₂ ∧ c₁ = c₂
  · rcases h1 with ⟨rfl, rfl⟩
    rw [sum_eq_single ab₁ (fun ab₃ _ hab₃ ↦ sum_eq_zero fun cd₃ _ ↦ by
      simp [M, Ne.symm hab₃]) (by simp)]
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single c₁ (fun c₃ _ hc₃ ↦ sum_eq_zero fun d₃ _ ↦ by
      simp [M, Ne.symm hc₃]) (by simp)]
    have hG := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp G.2) d₁) d₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hG
    simp only [Matrix.star_apply] at hG
    simpa [M] using hG
  · have hne_state : ((ab₁, c₁, d₁) : AlgState ιA n) ≠ (ab₂, c₂, d₂) := fun h ↦
      h1 ⟨congrArg Prod.fst h, congrArg (fun z ↦ z.2.1) h⟩
    simp only [hne_state, ↓reduceIte]
    refine sum_eq_zero fun ab₃ _ ↦ sum_eq_zero fun ⟨c₃, d₃⟩ _ ↦ ?_
    by_cases h13 : ab₁ = ab₃ ∧ c₁ = c₃
    · rcases h13 with ⟨rfl, rfl⟩
      have hne : ¬ (ab₂ = ab₁ ∧ c₂ = c₁) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
      simp [M, hne]
    · simp [M, h13]

/-- Matrix entries of `onD G`. -/
theorem onD_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ}
    (G : Matrix.unitaryGroup Bool ℂ) (x y : AlgState ιA n) :
    (onD (ιA := ιA) (n := n) G : Matrix (AlgState ιA n) (AlgState ιA n) ℂ) x y =
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then (G : Matrix Bool Bool ℂ) x.2.2 y.2.2 else 0 := by
  rfl

/-- Permutation on `AlgState ιA n` implementing `(U_copy)_{BC}` while leaving `A` and `D` fixed. -/
private def copyBCAlgPerm (ιA : Type*) (n : ℕ) [NeZero n] : Equiv.Perm (AlgState ιA n) where
  toFun x := (x.1, x.2.1 + x.1.2, x.2.2)
  invFun x := (x.1, x.2.1 - x.1.2, x.2.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The unitary `(U_copy)_{BC}` on `AlgState ιA n`. -/
noncomputable def copyBCOnAlg (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (n : ℕ) [NeZero n] :
    Matrix.unitaryGroup (AlgState ιA n) ℂ :=
  ⟨(copyBCAlgPerm ιA n)⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- The controlled `\tilde{U}_p` / `\tilde{U}_q` block
`W := (\tilde{U}_p ⊗ |0⟩⟨0| + \tilde{U}_q ⊗ |1⟩⟨1|)_{ABCD}` decomposed into controlled calls to
`U_p`, `U_q`, their inverses, and `(U_copy)_{BC}` (`main.tex:224`). -/
noncomputable def alg1ControlledBlock {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {n : ℕ} [NeZero n] (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    Matrix.unitaryGroup (AlgState ιA n) ℂ :=
  ctrlABOnD false Up⁻¹ * ctrlABOnD true Uq⁻¹ * copyBCOnAlg ιA n *
    ctrlABOnD false Up * ctrlABOnD true Uq

/-- The unitary `U := (H)_D (\tilde{U}_p ⊗ |0⟩⟨0| + \tilde{U}_q ⊗ |1⟩⟨1|)_{ABCD} (HX)_D`
constructed in Step 2 of Algorithm 1 (`main.tex:224,260`). -/
noncomputable def alg1Unitary {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    Matrix.unitaryGroup (AlgState ιA n) ℂ :=
  onD hadamardUnitary * alg1ControlledBlock Up Uq * onD (hadamardUnitary * pauliXUnitary)

/-- The orthogonal projector `\Pi := |a₀, 0⟩⟨a₀, 0|_{AB} ⊗ I_C ⊗ |0⟩⟨0|_D` of Algorithm 1
(`main.tex:226,260`). -/
noncomputable def alg1Proj {ιA : Type*} [DecidableEq ιA] (a₀ : ιA) (n : ℕ) [NeZero n] :
    Matrix (AlgState ιA n) (AlgState ιA n) ℂ :=
  Matrix.diagonal fun x ↦ if x.1 = (a₀, 0) ∧ x.2.2 = false then 1 else 0

/-- `alg1Proj a₀ n` is an orthogonal projector (`IsStarProjection`). -/
theorem isStarProjection_alg1Proj {ιA : Type*} [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] :
    IsStarProjection (alg1Proj a₀ n) := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [alg1Proj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  · ext x y
    simp only [alg1Proj, Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; split_ifs <;> simp
    · simp [hxy, Ne.symm hxy]

private theorem unitaryEquiv_ctrlABOnD_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ}
    (b : Bool) (V : Matrix.unitaryGroup (ιA × Fin n) ℂ)
    (ψ : EuclideanSpace ℂ (AlgState ιA n)) (ab : ιA × Fin n) (c : Fin n) (d : Bool) :
    (unitaryEquiv (ctrlABOnD b V) ψ).ofLp (ab, c, d) =
      if d = b then
        ∑ ab' : ιA × Fin n, (V : Matrix (ιA × Fin n) (ιA × Fin n) ℂ) ab ab' * ψ.ofLp (ab', c, d)
      else ψ.ofLp (ab, c, d) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ ab' : ιA × Fin n,
      ∑ cd' : Fin n × Bool,
        (ctrlABOnD b V : Matrix (AlgState ιA n) (AlgState ιA n) ℂ) (ab, c, d) (ab', cd') *
          ψ.ofLp (ab', cd') =
      (if d = b then (V : Matrix _ _ ℂ) ab ab' else if ab = ab' then 1 else 0) *
        ψ.ofLp (ab', c, d) := fun ab' ↦ by
    rw [sum_eq_single (c, d) (fun cd' _ hcd' ↦ by
      simp [ctrlABOnD_apply, Ne.symm hcd']) (by simp)]
    simp [ctrlABOnD_apply]
  simp only [hinner]
  by_cases hdb : d = b
  · simp [hdb]
  · simp only [hdb, ↓reduceIte]
    rw [sum_eq_single ab (fun ab' _ hab' ↦ by simp [Ne.symm hab']) (by simp)]
    simp

private theorem alg1ControlledBlock_ket_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {n : ℕ} [NeZero n] (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ)
    (ab₀ ab : ιA × Fin n) (c₀ c : Fin n) (d₀ d : Bool) :
    (unitaryEquiv (alg1ControlledBlock Up Uq) (ket (ab₀, c₀, d₀))).ofLp (ab, c, d) =
      if d = d₀ then
        (unitaryEquiv (tildeUnitary (if d₀ then Uq else Up)) (ket (ab₀, c₀))).ofLp (ab, c)
      else 0 := by
  have honFirst_apply : ∀ (V : Matrix.unitaryGroup (ιA × Fin n) ℂ)
      (φ : EuclideanSpace ℂ ((ιA × Fin n) × Fin n)) (ab₁ : ιA × Fin n) (c₁ : Fin n),
      (unitaryEquiv (onFirst V) φ).ofLp (ab₁, c₁) =
        ∑ ab' : ιA × Fin n, (V : Matrix _ _ ℂ) ab₁ ab' * φ.ofLp (ab', c₁) := fun V φ ab₁ c₁ ↦ by
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun ab' _ ↦ ?_
    rw [sum_eq_single c₁ (fun c' _ hc' ↦ by simp [onFirst_apply, Ne.symm hc']) (by simp)]
    simp [onFirst_apply]
  have hcopy_alg : ∀ (ψ : EuclideanSpace ℂ (AlgState ιA n)) (ab₁ : ιA × Fin n) (c₁ : Fin n)
      (d₁ : Bool),
      (unitaryEquiv (copyBCOnAlg ιA n) ψ).ofLp (ab₁, c₁, d₁) = ψ.ofLp (ab₁, c₁ - ab₁.2, d₁) :=
    fun ψ ab₁ c₁ d₁ ↦ by
      rw [unitaryEquiv_apply, copyBCOnAlg, Matrix.permMatrix_mulVec]
      rfl
  simp only [alg1ControlledBlock, tildeUnitary, unitaryEquiv_mul]
  have hstep1 : ∀ ab₁ c₁ d₁,
      (unitaryEquiv (ctrlABOnD false Up)
        (unitaryEquiv (ctrlABOnD true Uq) (ket (ab₀, c₀, d₀)))).ofLp (ab₁, c₁, d₁) =
      if d₁ = d₀ then
        (unitaryEquiv (onFirst (if d₀ then Uq else Up)) (ket (ab₀, c₀))).ofLp (ab₁, c₁)
      else 0 := fun ab₁ c₁ d₁ ↦ by
    rw [unitaryEquiv_ctrlABOnD_apply]
    by_cases hd₁ : d₁ = false
    · subst hd₁
      simp only [↓reduceIte, unitaryEquiv_ctrlABOnD_apply, Bool.false_eq_true]
      by_cases hd₀ : d₀ = false
      · subst hd₀
        simp only [↓reduceIte, Bool.false_eq_true, honFirst_apply, ket_apply, Prod.mk.injEq]
        refine sum_congr rfl fun ab' _ ↦ ?_
        simp
      · simp only [Ne.symm hd₀, ↓reduceIte]
        refine sum_eq_zero fun ab' _ ↦ ?_
        simp [ket_apply, Ne.symm hd₀]
    · have hd₁t : d₁ = true := by cases d₁ <;> simp_all
      subst hd₁t
      simp only [Bool.true_eq_false, ↓reduceIte, unitaryEquiv_ctrlABOnD_apply]
      by_cases hd₀ : d₀ = true
      · subst hd₀
        simp only [↓reduceIte, honFirst_apply, ket_apply, Prod.mk.injEq]
        refine sum_congr rfl fun ab' _ ↦ ?_
        simp
      · simp only [Ne.symm hd₀, ↓reduceIte]
        refine sum_eq_zero fun ab' _ ↦ ?_
        simp [ket_apply, Ne.symm hd₀]
  have hstep2 : ∀ ab₁ c₁ d₁,
      (unitaryEquiv (copyBCOnAlg ιA n)
        (unitaryEquiv (ctrlABOnD false Up)
          (unitaryEquiv (ctrlABOnD true Uq) (ket (ab₀, c₀, d₀))))).ofLp (ab₁, c₁, d₁) =
      if d₁ = d₀ then
        (unitaryEquiv (copyBC ιA n)
          (unitaryEquiv (onFirst (if d₀ then Uq else Up)) (ket (ab₀, c₀)))).ofLp (ab₁, c₁)
      else 0 := fun ab₁ c₁ d₁ ↦ by
    rw [hcopy_alg, hstep1, unitaryEquiv_copyBC_apply]
  rw [unitaryEquiv_ctrlABOnD_apply]
  by_cases hd : d = false
  · subst hd
    simp only [↓reduceIte, unitaryEquiv_ctrlABOnD_apply, Bool.false_eq_true, hstep2]
    by_cases hd₀ : d₀ = false
    · subst hd₀
      simp only [↓reduceIte, Bool.false_eq_true, honFirst_apply]
    · simp [Ne.symm hd₀]
  · have hdt : d = true := by cases d <;> simp_all
    subst hdt
    simp only [Bool.true_eq_false, ↓reduceIte, unitaryEquiv_ctrlABOnD_apply, hstep2]
    by_cases hd₀ : d₀ = true
    · subst hd₀
      simp only [↓reduceIte, honFirst_apply]
    · simp [Ne.symm hd₀]

private theorem unitaryEquiv_onD_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ}
    (G : Matrix.unitaryGroup Bool ℂ) (ψ : EuclideanSpace ℂ (AlgState ιA n))
    (ab : ιA × Fin n) (c : Fin n) (d : Bool) :
    (unitaryEquiv (onD G) ψ).ofLp (ab, c, d) =
      (G : Matrix Bool Bool ℂ) d false * ψ.ofLp (ab, c, false) +
        (G : Matrix Bool Bool ℂ) d true * ψ.ofLp (ab, c, true) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_eq_single ab (fun ab' _ hab' ↦ sum_eq_zero fun cd' _ ↦ by
    simp [onD_apply, Ne.symm hab']) (by simp)]
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single c (fun c' _ hc' ↦ sum_eq_zero fun d' _ ↦ by
    simp [onD_apply, Ne.symm hc']) (by simp)]
  rw [Fintype.sum_bool]
  simp [onD_apply, add_comm]

private theorem onD_HX_ket_zero {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    (a₀ : ιA) :
    unitaryEquiv (onD (hadamardUnitary * pauliXUnitary))
      (ket ((a₀, (0 : Fin n)), (0 : Fin n), false)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket ((a₀, (0 : Fin n)), (0 : Fin n), false) -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket ((a₀, (0 : Fin n)), (0 : Fin n), true) := by
  ext ⟨ab, c, d⟩
  rw [unitaryEquiv_onD_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hHX : ∀ b : Bool,
      ((hadamardUnitary * pauliXUnitary : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)
        b false = (if b then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := fun b ↦ by
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_bool, hadamardUnitary,
      pauliXUnitary, Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.pauliX_apply]
    cases b <;> simp
  simp only [ket_apply, Prod.mk.injEq, hHX]
  by_cases h : ab = (a₀, 0) ∧ c = 0
  · rcases h with ⟨rfl, rfl⟩
    cases d <;> simp
  · have h1 : ¬ (ab = (a₀, 0) ∧ c = 0 ∧ d = false) := fun hx ↦ h ⟨hx.1, hx.2.1⟩
    have h2 : ¬ (ab = (a₀, 0) ∧ c = 0 ∧ d = true) := fun hx ↦ h ⟨hx.1, hx.2.1⟩
    simp only [h1, h2, ↓reduceIte, mul_zero, sub_self]
    by_cases hab : ab = (a₀, 0)
    · have hc : c ≠ 0 := fun hc0 ↦ h ⟨hab, hc0⟩
      simp [hab, hc]
    · simp [hab]

/-- Exact amplitudes of `alg1Unitary Op.unitary Oq.unitary |a₀, 0, 0, 0⟩` on the subspace
`A = a₀, B = 0` (`main.tex:267`). -/
theorem alg1_state_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    {a₀ : ιA} {p q : PMF (Fin n)}
    (Op : PurifiedQueryOracle ιA a₀ p) (Oq : PurifiedQueryOracle ιA a₀ q) (i : Fin n) (d : Bool) :
    (unitaryEquiv (alg1Unitary Op.unitary Oq.unitary)
      (ket ((a₀, (0 : Fin n)), (0 : Fin n), false))).ofLp ((a₀, 0), i, d) =
    if d = false then ((((p i).toReal - (q i).toReal) / 2 : ℝ) : ℂ)
    else ((((p i).toReal + (q i).toReal) / 2 : ℝ) : ℂ) := by
  rw [alg1Unitary, unitaryEquiv_mul, unitaryEquiv_mul, onD_HX_ket_zero, map_sub, map_smul,
    map_smul, unitaryEquiv_onD_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, alg1ControlledBlock_ket_apply,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, sub_zero, zero_sub,
    lemma_one_entry]
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    simpa only [Complex.ofReal_inv, Nat.cast_ofNat] using sqrt_inv_mul_sqrt_inv 2
  cases d
  · simp only [↓reduceIte, hadamardUnitary, Cslib.Quantum.Gate.hadamardMatrix, Bool.false_and,
      Bool.false_eq_true, one_mul, mul_neg]
    push_cast
    linear_combination (((p i).toReal : ℂ) - ((q i).toReal : ℂ)) * hsq
  · simp only [Bool.true_eq_false, ↓reduceIte, hadamardUnitary, Cslib.Quantum.Gate.hadamardMatrix,
      Bool.true_and, one_mul, neg_mul, mul_neg, neg_neg]
    push_cast
    linear_combination (((p i).toReal : ℂ) + ((q i).toReal : ℂ)) * hsq

/-- Full state decomposition of Algorithm 1 (`main.tex:262-269`):
`U |a₀, 0, 0, 0⟩ = ∑_i ((p_i - q_i)/2) |a₀, 0, i, 0⟩ + ∑_i ((p_i + q_i)/2) |a₀, 0, i, 1⟩ + |0^⊥⟩`
where `(|a₀, 0⟩⟨a₀, 0| ⊗ I_C ⊗ I_D) |0^⊥⟩ = 0`. -/
theorem alg1_state_decomp {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    {a₀ : ιA} {p q : PMF (Fin n)}
    (Op : PurifiedQueryOracle ιA a₀ p) (Oq : PurifiedQueryOracle ιA a₀ q) :
    ∃ zeroPerp : EuclideanSpace ℂ (AlgState ιA n),
      (∀ i : Fin n, ∀ d : Bool, zeroPerp.ofLp ((a₀, 0), i, d) = 0) ∧
      unitaryEquiv (alg1Unitary Op.unitary Oq.unitary)
        (ket ((a₀, (0 : Fin n)), (0 : Fin n), false)) =
      (∑ i : Fin n, ((((p i).toReal - (q i).toReal) / 2 : ℝ) : ℂ) •
          ket ((a₀, (0 : Fin n)), i, false)) +
      (∑ i : Fin n, ((((p i).toReal + (q i).toReal) / 2 : ℝ) : ℂ) •
          ket ((a₀, (0 : Fin n)), i, true)) + zeroPerp := by
  let s0 : EuclideanSpace ℂ (AlgState ιA n) :=
    ∑ i : Fin n, ((((p i).toReal - (q i).toReal) / 2 : ℝ) : ℂ) •
      ket ((a₀, (0 : Fin n)), i, false)
  let s1 : EuclideanSpace ℂ (AlgState ιA n) :=
    ∑ i : Fin n, ((((p i).toReal + (q i).toReal) / 2 : ℝ) : ℂ) •
      ket ((a₀, (0 : Fin n)), i, true)
  refine ⟨unitaryEquiv (alg1Unitary Op.unitary Oq.unitary)
      (ket ((a₀, (0 : Fin n)), (0 : Fin n), false)) - (s0 + s1), ?_, by abel⟩
  intro i d
  rw [PiLp.sub_apply, PiLp.add_apply, alg1_state_apply]
  have hs0 : s0.ofLp ((a₀, 0), i, d) =
      if d = false then ((((p i).toReal - (q i).toReal) / 2 : ℝ) : ℂ) else 0 := by
    simp only [s0, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, Prod.mk.injEq, true_and]
    cases d
    · simp only [↓reduceIte, and_true, mul_ite, mul_one, mul_zero]
      rw [sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simp
    · simp
  have hs1 : s1.ofLp ((a₀, 0), i, d) =
      if d = true then ((((p i).toReal + (q i).toReal) / 2 : ℝ) : ℂ) else 0 := by
    simp only [s1, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, Prod.mk.injEq, true_and]
    cases d
    · simp
    · simp only [↓reduceIte, and_true, mul_ite, mul_one, mul_zero]
      rw [sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simp
  rw [hs0, hs1]
  cases d <;> simp

/-- Squared projected norm in Algorithm 1 (`main.tex:271`):
`‖Π U |a₀, 0, 0, 0⟩‖² = ‖p - q‖₂² / 4`. -/
theorem alg1_proj_norm_sq {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    {a₀ : ιA} {p q : PMF (Fin n)}
    (Op : PurifiedQueryOracle ιA a₀ p) (Oq : PurifiedQueryOracle ιA a₀ q) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := AlgState ιA n) (alg1Proj a₀ n)
      (unitaryEquiv (alg1Unitary Op.unitary Oq.unitary)
        (ket ((a₀, (0 : Fin n)), (0 : Fin n), false)))‖ ^ 2 =
    lpDist 2 p q ^ 2 / 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [sum_eq_single (a₀, (0 : Fin n)) (fun ab _ hab ↦ sum_eq_zero fun ⟨c, d⟩ _ ↦ by
    simp [Matrix.ofLp_toEuclideanCLM, alg1Proj, Matrix.mulVec_diagonal, hab]) (by simp)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ c : Fin n,
      ∑ d : Bool, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := AlgState ιA n) (alg1Proj a₀ n)
        (unitaryEquiv (alg1Unitary Op.unitary Oq.unitary)
          (ket ((a₀, (0 : Fin n)), (0 : Fin n), false)))).ofLp ((a₀, 0), c, d)‖ ^ 2 =
      ((p c).toReal - (q c).toReal) ^ 2 / 4 := fun c ↦ by
    rw [Fintype.sum_bool]
    simp only [Matrix.ofLp_toEuclideanCLM, alg1Proj, Matrix.mulVec_diagonal, Bool.true_eq_false,
      and_false, ↓reduceIte, zero_mul, norm_zero, zero_pow two_ne_zero, zero_add, and_self,
      one_mul, alg1_state_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  simp only [hinner, ← sum_div, lpDist_two_sq]

/-! ### Compiling Amplitude Estimation into a Structural `PairOracleCircuit` -/

/-- Structural 7-step `PairOracleCircuit` implementing `onSecond (alg1Unitary Up Uq)` using
exactly `4` oracle calls (`ctrlUq`, `ctrlUp`, `ctrlUqInv`, `ctrlUpInv`). -/
noncomputable def alg1StateSteps (κ ιA : Type*) [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (n : ℕ) [NeZero n] : PairOracleCircuit κ ιA n :=
  [ .fixed (onSecond (onD (hadamardUnitary * pauliXUnitary))),
    .ctrlUq true,
    .ctrlUp false,
    .fixed (onSecond (copyBCOnAlg ιA n)),
    .ctrlUqInv true,
    .ctrlUpInv false,
    .fixed (onSecond (onD hadamardUnitary)) ]

/-- `alg1StateSteps` uses structurally exactly `4` oracle calls. -/
theorem alg1StateSteps_queryCount (κ ιA : Type*) [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (n : ℕ) [NeZero n] :
    (alg1StateSteps κ ιA n).queryCount = 4 := by
  simp only [alg1StateSteps, PairOracleCircuit.queryCount_cons, PairOracleCircuit.queryCount_nil,
    PairOracleStep.queryCost_fixed, PairOracleStep.queryCost_ctrlUp,
    PairOracleStep.queryCost_ctrlUpInv, PairOracleStep.queryCost_ctrlUq,
    PairOracleStep.queryCost_ctrlUqInv]

private theorem onSecond_mul_onSecond {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U V : Matrix.unitaryGroup β ℂ) :
    onSecond (ι := α) U * onSecond (ι := α) V = onSecond (ι := α) (U * V) := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, coe_onSecond, ← Matrix.mul_kronecker_mul, mul_one]

/-- `alg1StateSteps` evaluates to `onSecond (alg1Unitary Up Uq)`. -/
theorem alg1StateSteps_eval {κ ιA : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] {n : ℕ} [NeZero n]
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    (alg1StateSteps κ ιA n).eval Up Uq = onSecond (alg1Unitary Up Uq) := by
  simp only [alg1StateSteps, PairOracleCircuit.eval_cons, PairOracleCircuit.eval_nil,
    PairOracleStep.eval_fixed, PairOracleStep.eval_ctrlUp, PairOracleStep.eval_ctrlUpInv,
    PairOracleStep.eval_ctrlUq, PairOracleStep.eval_ctrlUqInv, one_mul, onSecond_mul_onSecond,
    alg1Unitary, alg1ControlledBlock, mul_assoc]

/-- Compile a single `AEStep` into a `PairOracleCircuit` using `alg1StateSteps` for `U`, its
inverse for `U⁻¹`, and an oracle-independent fixed reflection for `I - 2Π`. -/
noncomputable def compileAEStep {κ ιA : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (a₀ : ιA) (n : ℕ) [NeZero n] :
    AEStep κ (AlgState ιA n) → PairOracleCircuit κ ιA n
  | .fixed V => [.fixed V]
  | .oracleU => alg1StateSteps κ ιA n
  | .oracleUInv => (alg1StateSteps κ ιA n).inv
  | .ctrlReflect P =>
      [.fixed (ctrlOnFirst P (projReflect (alg1Proj a₀ n) (isStarProjection_alg1Proj a₀ n)))]

/-- Compile a full `AEProgram` into a structural `PairOracleCircuit`. -/
noncomputable def compileAE {κ ιA : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (a₀ : ιA) (n : ℕ) [NeZero n]
    (prog : AEProgram κ (AlgState ιA n)) : PairOracleCircuit κ ιA n :=
  prog.flatMap (compileAEStep a₀ n)

/-- Unitary semantics of `compileAE` matches `AEProgram.eval` on `alg1Unitary` and `alg1Proj`. -/
theorem compileAE_eval {κ ιA : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (a₀ : ιA) (n : ℕ) [NeZero n]
    (prog : AEProgram κ (AlgState ιA n))
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    (compileAE a₀ n prog).eval Up Uq =
      prog.eval (alg1Unitary Up Uq) (alg1Proj a₀ n) (isStarProjection_alg1Proj a₀ n) := by
  induction prog with
  | nil =>
    simp only [compileAE, List.flatMap_nil, PairOracleCircuit.eval_nil, AEProgram.eval_nil]
  | cons s rest ih =>
    change (compileAEStep a₀ n s ++ compileAE a₀ n rest).eval Up Uq = _
    rw [PairOracleCircuit.eval_append, ih, AEProgram.eval_cons]
    congr 1
    cases s with
    | fixed V =>
      simp only [compileAEStep, PairOracleCircuit.eval_cons, PairOracleCircuit.eval_nil,
        PairOracleStep.eval_fixed, AEStep.eval_fixed, one_mul]
    | oracleU =>
      simp only [compileAEStep, alg1StateSteps_eval, AEStep.eval_oracleU]
    | oracleUInv =>
      simp only [compileAEStep, PairOracleCircuit.eval_inv, alg1StateSteps_eval,
        AEStep.eval_oracleUInv]
      apply Subtype.ext
      ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
      change (star (onSecond (ι := κ) (alg1Unitary Up Uq) : Matrix _ _ ℂ)) (k₁, x₁) (k₂, x₂) =
        (onSecond (ι := κ) (alg1Unitary Up Uq)⁻¹ : Matrix _ _ ℂ) (k₁, x₁) (k₂, x₂)
      rw [Matrix.star_apply, onSecond_apply, onSecond_apply, star_mul']
      by_cases hk : k₁ = k₂
      · subst hk; simp [Matrix.star_apply]
      · simp [hk, Ne.symm hk]
    | ctrlReflect P =>
      simp only [compileAEStep, PairOracleCircuit.eval_cons, PairOracleCircuit.eval_nil,
        PairOracleStep.eval_fixed, AEStep.eval_ctrlReflect, one_mul]

/-- Exact structural query count of `compileAE`: `4 * prog.uCalls + 4 * prog.uInvCalls`. -/
theorem compileAE_queryCount {κ ιA : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (a₀ : ιA) (n : ℕ) [NeZero n]
    (prog : AEProgram κ (AlgState ιA n)) :
    (compileAE a₀ n prog).queryCount = 4 * prog.uCalls + 4 * prog.uInvCalls := by
  induction prog with
  | nil =>
    simp only [compileAE, List.flatMap_nil, PairOracleCircuit.queryCount_nil,
      AEProgram.uCalls_nil, AEProgram.uInvCalls_nil]
  | cons s rest ih =>
    change (compileAEStep a₀ n s ++ compileAE a₀ n rest).queryCount = _
    rw [PairOracleCircuit.queryCount_append, ih]
    cases s with
    | fixed V =>
      simp only [compileAEStep, PairOracleCircuit.queryCount_cons, PairOracleCircuit.queryCount_nil,
        PairOracleStep.queryCost_fixed, AEProgram.uCalls_cons_fixed,
        AEProgram.uInvCalls_cons_fixed]
      omega
    | oracleU =>
      simp only [compileAEStep, alg1StateSteps_queryCount, AEProgram.uCalls_cons_oracleU,
        AEProgram.uInvCalls_cons_oracleU]
      omega
    | oracleUInv =>
      simp only [compileAEStep, PairOracleCircuit.queryCount_inv, alg1StateSteps_queryCount,
        AEProgram.uCalls_cons_oracleUInv, AEProgram.uInvCalls_cons_oracleUInv]
      omega
    | ctrlReflect P =>
      simp only [compileAEStep, PairOracleCircuit.queryCount_cons, PairOracleCircuit.queryCount_nil,
        PairOracleStep.queryCost_fixed, AEProgram.uCalls_cons_ctrlReflect,
        AEProgram.uInvCalls_cons_ctrlReflect]
      omega

/-- Algorithm 1 (, `main.tex:212-230`) parameterized by an explicit positive
precision integer `t`: runs compiled Amplitude Estimation with `t` steps and outputs `CLOSE` iff
`Δ' < (1 / 4 - ν / 8) * ε²`. -/
noncomputable def algorithm1WithSteps (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] (t : ℕ) [NeZero t] (ν ε : ℝ) :
    QuantumPairTester (ZMod t) ιA a₀ n where
  initAux := 0
  circuit := compileAE a₀ n (aeProgram t ((a₀, (0 : Fin n)), (0 : Fin n), false))
  decide x := if aeEstimate t x.1 < (1 / 4 - ν / 8) * ε ^ 2 then .close else .far

/-- Exact structural oracle-call count of `algorithm1WithSteps`: `8 * t - 4`. -/
theorem algorithm1WithSteps_queryCount {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {n : ℕ} [NeZero n] (a₀ : ιA) (t : ℕ) [NeZero t] (ν ε : ℝ) :
    (algorithm1WithSteps ιA a₀ n t ν ε).queryCount = 8 * t - 4 := by
  have ht : 1 ≤ t := NeZero.pos t
  rw [QuantumPairTester.queryCount_eq]
  simp only [algorithm1WithSteps, compileAE_queryCount, aeProgram_uCalls, aeProgram_uInvCalls]
  omega

/-- The final state of `algorithm1WithSteps` coincides with `aeFinalState` on `alg1Unitary` and
`alg1Proj`. -/
theorem algorithm1WithSteps_finalState {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {n : ℕ} [NeZero n] (a₀ : ιA) (t : ℕ) [NeZero t] (ν ε : ℝ)
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    (algorithm1WithSteps ιA a₀ n t ν ε).finalState Up Uq =
      aeFinalState t (alg1Unitary Up Uq) (alg1Proj a₀ n) (isStarProjection_alg1Proj a₀ n)
        ((a₀, (0 : Fin n)), (0 : Fin n), false) := by
  rw [QuantumPairTester.finalState_eq, aeFinalState_eq]
  simp only [algorithm1WithSteps, compileAE_eval]

/-- Output distribution of `algorithm1WithSteps` equals the thresholded pushforward of
`aeOutputPMF`. -/
theorem algorithm1WithSteps_outputPMF_toReal {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {n : ℕ} [NeZero n] (a₀ : ιA) (t : ℕ) [NeZero t] (ν ε : ℝ)
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) (o : TestOutput) :
    ((algorithm1WithSteps ιA a₀ n t ν ε).outputPMF Up Uq o).toReal =
      ∑ y ∈ univ.filter (fun y : ZMod t ↦
          (if aeEstimate t y < (1 / 4 - ν / 8) * ε ^ 2 then TestOutput.close else .far) = o),
        (aeOutputPMF t (alg1Unitary Up Uq) (alg1Proj a₀ n) (isStarProjection_alg1Proj a₀ n)
          ((a₀, (0 : Fin n)), (0 : Fin n), false) y).toReal := by
  classical
  rw [QuantumPairTester.outputPMF_toReal_eq_measureProb, measureProb]
  simp only [algorithm1WithSteps_finalState]
  have hpred : (univ.filter fun x : ZMod t × AlgState ιA n ↦
      (algorithm1WithSteps ιA a₀ n t ν ε).decide x = o) =
      (univ.filter fun y : ZMod t ↦
        (if aeEstimate t y < (1 / 4 - ν / 8) * ε ^ 2 then TestOutput.close else .far) = o) ×ˢ
        (univ : Finset (AlgState ιA n)) := by
    ext ⟨y, s⟩
    simp [algorithm1WithSteps]
  rw [hpred, sum_product]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [aeOutputPMF_apply_toReal_eq_sum]

/-- Precision step count `t := max 1 ⌈10π / (νε)⌉` for Algorithm 1 (`main.tex:226`). -/
noncomputable def alg1Steps (ν ε : ℝ) : ℕ :=
  max 1 ⌈10 * Real.pi / (ν * ε)⌉₊

/-- `alg1Steps ν ε` is always positive. -/
theorem alg1Steps_pos (ν ε : ℝ) : 0 < alg1Steps ν ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `alg1Steps ν ε` is nonzero. -/
theorem alg1Steps_ne_zero (ν ε : ℝ) : alg1Steps ν ε ≠ 0 :=
  (alg1Steps_pos ν ε).ne'

/-- `alg1Steps ν ε` is at least `⌈10π / (νε)⌉₊`. -/
theorem le_alg1Steps_ceil (ν ε : ℝ) : ⌈10 * Real.pi / (ν * ε)⌉₊ ≤ alg1Steps ν ε :=
  le_max_right 1 _

/-- When `1 ≤ ⌈10π / (νε)⌉₊`, `alg1Steps ν ε` equals `⌈10π / (νε)⌉₊`. -/
theorem alg1Steps_eq_ceil_of_one_le {ν ε : ℝ} (h : 1 ≤ ⌈10 * Real.pi / (ν * ε)⌉₊) :
    alg1Steps ν ε = ⌈10 * Real.pi / (ν * ε)⌉₊ :=
  max_eq_right h

/-- `NeZero` instance for `alg1Steps ν ε`. -/
instance instNeZeroAlg1Steps (ν ε : ℝ) : NeZero (alg1Steps ν ε) :=
  ⟨alg1Steps_ne_zero ν ε⟩

/-- **Algorithm 1** (, `main.tex:212-230`): the concrete quantum tester for
robust $l^2$-closeness testing with precision `t = max 1 ⌈10π / (νε)⌉`. -/
noncomputable def algorithm1 (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] (ν ε : ℝ) :
    QuantumPairTester (ZMod (alg1Steps ν ε)) ιA a₀ n :=
  algorithm1WithSteps ιA a₀ n (alg1Steps ν ε) ν ε

/-- `algorithm1` is `algorithm1WithSteps` instantiated at `t = alg1Steps ν ε`. -/
theorem algorithm1_eq (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] (ν ε : ℝ) :
    algorithm1 ιA a₀ n ν ε = algorithm1WithSteps ιA a₀ n (alg1Steps ν ε) ν ε := by
  rfl

/-- Exact structural query count of `algorithm1`: `8 * alg1Steps ν ε - 4`. -/
theorem algorithm1_queryCount (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] (ν ε : ℝ) :
    (algorithm1 ιA a₀ n ν ε).queryCount = 8 * alg1Steps ν ε - 4 :=
  algorithm1WithSteps_queryCount a₀ (alg1Steps ν ε) ν ε

end AlgorithmOne

end Papers.arxiv_2302_06084
