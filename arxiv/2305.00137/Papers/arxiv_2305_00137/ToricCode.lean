module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.PauliStabilizer
public import Papers.arxiv_2305_00137.ClassicalSC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Toric Codes as 2D-SC Codes and Quantum 2D-SC Commutation Theory

Formalization of Section II.C–D complements, Section III, Section IV (preceding Section IV.A),
and Appendix A of Siyi Yang and Robert Calderbank, *Spatially-Coupled QLDPC Codes*
(`arXiv:2305.00137v6`):

* Real Pauli basis expansion of $2 \times 2$ Hermitian matrices (`isHermitian_iff_real_pauli`),
  commutativity necessity for stabilizer groups (`symplecticInnerVec_eq_zero_of_isStabilizerGroup`),
  and the single-qubit counterexample to the Section II.C symplectic typo
  (`SC_QLDPC_QuantumJournal.tex:364`);
* Block symplectic inner products (`pauliBlockSymplectic`), row-major 2D flattening
  (`flatten2DEquiv`, `flatten2DMatrix`), and Pauli weight (`pauliWeight`);
* $d \times d$ toric codes as `(m₁, m₂, L₁, L₂) = (1, 1, d, d)` 2D-SC codes (`toricGridMatrix`,
  `toricGridMatrix_relabel_eq_twoDimSC`, concrete $3 \times 3$ face/vertex checks, and the CSS
  stabilizer theorem `toric2DSC_isStabilizerGroup`);
* Example 4 (`example4_toric_conditions`), Theorem 1 (`theorem1_twoDimSC_symplectic_eq_zero`,
  `theorem1_twoDimSC_isStabilizerGroup`, `theorem1_twoDimSC_css`, `theorem1_twoDimSC_indep`),
  the `-I` counterexample `counterexample_theorem1_minus_id`, the `m₁ = m₂ = 1` five-condition
  equivalence (`remark3_m1_m2_one_iff`), and the 1D NTB remark (`remark4_ntb_low_weight`).

## Formalization Notes
1. On `SC_QLDPC_QuantumJournal.tex:364`, the display
   $\langle(\mathbf{a},\mathbf{b}),(\mathbf{c},\mathbf{d})\rangle_s
   = \mathbf{a}\mathbf{b}^T + \mathbf{c}\mathbf{d}^T$ is a typo for $\mathbf{a}\mathbf{d}^T +
   \mathbf{b}\mathbf{c}^T$ (used on `SC_QLDPC_QuantumJournal.tex:372`);
   `counterexample_sec2_symplectic_typo` shows SC_QLDPC_QuantumJournal.tex:366 fails for
   $\mathbf{a}\mathbf{b}^T + \mathbf{c}\mathbf{d}^T$ on 1 qubit.
2. In Theorem 1 (`theo: Quantum 2D SC Codes`, `SC_QLDPC_QuantumJournal.tex:542-556`),
   pairwise row commutation implies $-I \notin \mathcal{S}$ automatically for CSS and
   row-independent check matrices, but not for dependent non-CSS rows
   (`counterexample_theorem1_minus_id`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators Matrix
open QuantumInformation

/-! ### Section 1: Section II.C–D complements (Hermitian Pauli basis and stabilizer necessity) -/

/-- Real linear combination of the four $2 \times 2$ Pauli matrices `I, X, Y, Z`. -/
noncomputable def realPauliComb (c : PauliSymbol → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ p : PauliSymbol, (c p : ℂ) • p.toMatrix2

@[simp]
theorem realPauliComb_apply (c : PauliSymbol → ℝ) (i j : Fin 2) :
    realPauliComb c i j = ∑ p : PauliSymbol, (c p : ℂ) * p.toMatrix2 i j := by
  simp [realPauliComb, Matrix.sum_apply]

private theorem toMatrix2_I : PauliSymbol.I.toMatrix2 = 1 := rfl
private theorem toMatrix2_X : PauliSymbol.X.toMatrix2 = pauliXMat.map Complex.ofReal := rfl
private theorem toMatrix2_Y : PauliSymbol.Y.toMatrix2 = pauliYMat := rfl
private theorem toMatrix2_Z : PauliSymbol.Z.toMatrix2 = pauliZMat.map Complex.ofReal := rfl

/-- Every $2 \times 2$ Hermitian complex matrix has a unique expansion as a real linear combination
of the four single-qubit Pauli matrices `I, X, Y, Z`. -/
theorem isHermitian_iff_real_pauli (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.IsHermitian ↔ ∃! c : PauliSymbol → ℝ, M = realPauliComb c := by
  constructor
  · intro hM
    have h00 : (M 0 0).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hM 0) 0)
      simp at h; linarith
    have h11 : (M 1 1).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hM 1) 1)
      simp at h; linarith
    have h01_re : (M 1 0).re = (M 0 1).re := by
      simpa using (congrArg Complex.re (congrFun (congrFun hM 1) 0)).symm
    have h01_im : (M 1 0).im = -(M 0 1).im := by
      have h := congrArg Complex.im (congrFun (congrFun hM 1) 0)
      simp at h; linarith
    let c₀ : PauliSymbol → ℝ := fun
      | .I => ((M 0 0).re + (M 1 1).re) / 2
      | .X => (M 0 1).re
      | .Y => -(M 0 1).im
      | .Z => ((M 0 0).re - (M 1 1).re) / 2
    have huniv : (Finset.univ : Finset PauliSymbol) = {.I, .X, .Y, .Z} := rfl
    refine ⟨c₀, ?_, ?_⟩
    · ext i j
      rw [realPauliComb_apply, huniv]
      fin_cases i <;> fin_cases j <;>
        (apply Complex.ext <;>
          simp [c₀, toMatrix2_I, toMatrix2_X, toMatrix2_Y, toMatrix2_Z, h00, h11, h01_re,
            h01_im]) <;> ring
    · intro c hc
      have he00 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
      have he11 := congrArg Complex.re (congrFun (congrFun hc 1) 1)
      have he01r := congrArg Complex.re (congrFun (congrFun hc 0) 1)
      have he01i := congrArg Complex.im (congrFun (congrFun hc 0) 1)
      simp only [realPauliComb_apply, huniv, Finset.mem_insert, Finset.mem_singleton,
         reduceCtorEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        toMatrix2_I, toMatrix2_X, toMatrix2_Y, toMatrix2_Z] at he00 he11 he01r he01i
      simp at he00 he11 he01r he01i
      funext p; cases p <;> simp only [c₀] <;> linarith
  · rintro ⟨c, rfl, _⟩
    ext i j
    have huniv : (Finset.univ : Finset PauliSymbol) = {.I, .X, .Y, .Z} := rfl
    fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        simp [realPauliComb_apply, huniv, toMatrix2_I, toMatrix2_X, toMatrix2_Y, toMatrix2_Z])

/-- Counterexample to the typo $\mathbf{a}\mathbf{b}^T + \mathbf{c}\mathbf{d}^T$ on
`SC_QLDPC_QuantumJournal.tex:364`:
on $N = 1$ qubit with $\mathbf{a} = [1], \mathbf{b} = [0], \mathbf{c} = [0], \mathbf{d} = [1]$,
$\mathbf{a}\mathbf{b}^T + \mathbf{c}\mathbf{d}^T = 0$, yet $E(\mathbf{a},\mathbf{b})$ and
$E(\mathbf{c},\mathbf{d})$ anticommute rather than commute. -/
theorem counterexample_sec2_symplectic_typo :
    let a : Fin 1 → ZMod 2 := ![1]
    let b : Fin 1 → ZMod 2 := ![0]
    let c : Fin 1 → ZMod 2 := ![0]
    let d : Fin 1 → ZMod 2 := ![1]
    a ⬝ᵥ b + c ⬝ᵥ d = 0 ∧ symplecticInnerVec a b c d = 1 ∧
      pauliE a b ∘ₗ pauliE c d ≠
        ((-1 : ℂ) ^ (a ⬝ᵥ b + c ⬝ᵥ d).val) • (pauliE c d ∘ₗ pauliE a b) := by
  intro a b c d
  have h1 : a ⬝ᵥ b + c ⬝ᵥ d = 0 := by decide
  have h2 : symplecticInnerVec a b c d = 1 := by decide
  refine ⟨h1, h2, ?_⟩
  rw [h1, ZMod.val_zero, pow_zero, one_smul]
  intro hcomm
  have h0 := (pauliE_commute_iff a b c d).mp hcomm
  rw [h2] at h0; exact one_ne_zero h0

/-- If signed Hermitian Pauli operators `ν_i E(c_i, d_i)` (`ν_i ≠ 0`) generate a stabilizer
group, then all pairs of rows have vanishing symplectic inner product. -/
theorem symplecticInnerVec_eq_zero_of_isStabilizerGroup {N r : ℕ}
    (ν : Fin r → ℂ) (c d : Fin r → Fin N → ZMod 2)
    (hν : ∀ i, ν i ≠ 0)
    (hS : IsStabilizerGroup (generatedGroup (fun i : Fin r ↦ ν i • pauliE (c i) (d i))))
    (i j : Fin r) :
    symplecticInnerVec (c i) (d i) (c j) (d j) = 0 := by
  have hi : ν i • pauliE (c i) (d i) ∈ generatedGroup (fun k ↦ ν k • pauliE (c k) (d k)) :=
    Submonoid.subset_closure ⟨i, rfl⟩
  have hj : ν j • pauliE (c j) (d j) ∈ generatedGroup (fun k ↦ ν k • pauliE (c k) (d k)) :=
    Submonoid.subset_closure ⟨j, rfl⟩
  have hcomm := hS.comm _ hi _ hj
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm (ν j) (ν i)] at hcomm
  have hE : pauliE (c i) (d i) ∘ₗ pauliE (c j) (d j) =
      pauliE (c j) (d j) ∘ₗ pauliE (c i) (d i) :=
    smul_right_injective _ (mul_ne_zero (hν i) (hν j)) hcomm
  exact (pauliE_commute_iff (c i) (d i) (c j) (d j)).mp hE

/-! ### Section 2: Block symplectic inner product, 2D flattening, and Pauli weight -/

/-- Symplectic inner product of Pauli matrices on arbitrary finite column index types. -/
def pauliBlockSymplectic {ι₁ ι₂ κ : Type*} [Fintype κ]
    (P : Matrix ι₁ κ PauliSymbol) (Q : Matrix ι₂ κ PauliSymbol) : Matrix ι₁ ι₂ (ZMod 2) :=
  Matrix.of fun i j ↦ ∑ k : κ, (P i k).symplecticInner (Q j k)

@[simp]
theorem pauliBlockSymplectic_apply {ι₁ ι₂ κ : Type*} [Fintype κ]
    (P : Matrix ι₁ κ PauliSymbol) (Q : Matrix ι₂ κ PauliSymbol) (i : ι₁) (j : ι₂) :
    pauliBlockSymplectic P Q i j = ∑ k : κ, (P i k).symplecticInner (Q j k) := by rfl

theorem pauliBlockSymplectic_eq_pauliMatrixSymplectic {m₁ m₂ n : ℕ}
    (P : Matrix (Fin m₁) (Fin n) PauliSymbol) (Q : Matrix (Fin m₂) (Fin n) PauliSymbol) :
    pauliBlockSymplectic P Q = pauliMatrixSymplectic P Q := by
  ext i j; simp

theorem pauliBlockSymplectic_transpose {ι₁ ι₂ κ : Type*} [Fintype κ]
    (P : Matrix ι₁ κ PauliSymbol) (Q : Matrix ι₂ κ PauliSymbol) :
    (pauliBlockSymplectic P Q)ᵀ = pauliBlockSymplectic Q P := by
  ext i j
  simp only [Matrix.transpose_apply, pauliBlockSymplectic_apply]
  exact Finset.sum_congr rfl fun k _ ↦ PauliSymbol.symplecticInner_comm (P j k) (Q i k)

theorem pauliMatrixSymplectic_transpose {m₁ m₂ n : ℕ}
    (P : Matrix (Fin m₁) (Fin n) PauliSymbol) (Q : Matrix (Fin m₂) (Fin n) PauliSymbol) :
    (pauliMatrixSymplectic P Q)ᵀ = pauliMatrixSymplectic Q P := by
  simpa only [pauliBlockSymplectic_eq_pauliMatrixSymplectic] using
    pauliBlockSymplectic_transpose P Q

@[simp]
theorem pauliBlockSymplectic_zero_left {ι₁ ι₂ κ : Type*} [Fintype κ]
    (Q : Matrix ι₂ κ PauliSymbol) :
    pauliBlockSymplectic (0 : Matrix ι₁ κ PauliSymbol) Q = 0 := by
  ext i j; simp [pauliBlockSymplectic_apply, PauliSymbol.symplecticInner_def]

@[simp]
theorem pauliBlockSymplectic_zero_right {ι₁ ι₂ κ : Type*} [Fintype κ]
    (P : Matrix ι₁ κ PauliSymbol) :
    pauliBlockSymplectic P (0 : Matrix ι₂ κ PauliSymbol) = 0 := by
  ext i j; simp [pauliBlockSymplectic_apply, PauliSymbol.symplecticInner_def]

@[simp]
theorem pauliMatrixSymplectic_zero_left {m₁ m₂ n : ℕ} (Q : Matrix (Fin m₂) (Fin n) PauliSymbol) :
    pauliMatrixSymplectic (0 : Matrix (Fin m₁) (Fin n) PauliSymbol) Q = 0 := by
  rw [← pauliBlockSymplectic_eq_pauliMatrixSymplectic, pauliBlockSymplectic_zero_left]

@[simp]
theorem pauliMatrixSymplectic_zero_right {m₁ m₂ n : ℕ} (P : Matrix (Fin m₁) (Fin n) PauliSymbol) :
    pauliMatrixSymplectic P (0 : Matrix (Fin m₂) (Fin n) PauliSymbol) = 0 := by
  rw [← pauliBlockSymplectic_eq_pauliMatrixSymplectic, pauliBlockSymplectic_zero_right]

theorem pauliBlockSymplectic_reindex {ι₁ ι₂ κ ι₁' ι₂' κ' : Type*} [Fintype κ] [Fintype κ']
    (e₁ : ι₁ ≃ ι₁') (e₂ : ι₂ ≃ ι₂') (e₃ : κ ≃ κ')
    (P : Matrix ι₁ κ PauliSymbol) (Q : Matrix ι₂ κ PauliSymbol) :
    pauliBlockSymplectic (Matrix.reindex e₁ e₃ P) (Matrix.reindex e₂ e₃ Q) =
      Matrix.reindex e₁ e₂ (pauliBlockSymplectic P Q) := by
  ext i j
  simp only [pauliBlockSymplectic_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₃.symm _ _ fun _ ↦ rfl

/-- Canonical row-major flattening equivalence `Fin L₁ × Fin L₂ × Fin k ≃ Fin (L₁ * L₂ * k)`. -/
def flatten2DEquiv (L₁ L₂ k : ℕ) : Fin L₁ × Fin L₂ × Fin k ≃ Fin (L₁ * L₂ * k) :=
  (Equiv.prodAssoc (Fin L₁) (Fin L₂) (Fin k)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin k))).trans finProdFinEquiv)

@[simp]
theorem flatten2DEquiv_val (L₁ L₂ k : ℕ) (i₁ : Fin L₁) (i₂ : Fin L₂) (a : Fin k) :
    (flatten2DEquiv L₁ L₂ k (i₁, i₂, a) : ℕ) = (i₁.val * L₂ + i₂.val) * k + a.val := by
  simp [flatten2DEquiv]; ring

/-- Flatten a 2D block-indexed matrix to a `Fin (L₁ * L₂ * r) × Fin (L₁ * L₂ * n)` matrix. -/
def flatten2DMatrix {L₁ L₂ r n : ℕ} {α : Type*}
    (M : Matrix (Fin L₁ × Fin L₂ × Fin r) (Fin L₁ × Fin L₂ × Fin n) α) :
    Matrix (Fin (L₁ * L₂ * r)) (Fin (L₁ * L₂ * n)) α :=
  Matrix.reindex (flatten2DEquiv L₁ L₂ r) (flatten2DEquiv L₁ L₂ n) M

@[simp]
theorem flatten2DMatrix_apply {L₁ L₂ r n : ℕ} {α : Type*}
    (M : Matrix (Fin L₁ × Fin L₂ × Fin r) (Fin L₁ × Fin L₂ × Fin n) α)
    (i : Fin (L₁ * L₂ * r)) (j : Fin (L₁ * L₂ * n)) :
    flatten2DMatrix M i j =
      M ((flatten2DEquiv L₁ L₂ r).symm i) ((flatten2DEquiv L₁ L₂ n).symm j) := by rfl

theorem pauliMatrixSymplectic_flatten2DMatrix {L₁ L₂ r₁ r₂ n : ℕ}
    (P : Matrix (Fin L₁ × Fin L₂ × Fin r₁) (Fin L₁ × Fin L₂ × Fin n) PauliSymbol)
    (Q : Matrix (Fin L₁ × Fin L₂ × Fin r₂) (Fin L₁ × Fin L₂ × Fin n) PauliSymbol) :
    pauliMatrixSymplectic (flatten2DMatrix P) (flatten2DMatrix Q) =
      Matrix.reindex (flatten2DEquiv L₁ L₂ r₁) (flatten2DEquiv L₁ L₂ r₂)
        (pauliBlockSymplectic P Q) := by
  rw [← pauliBlockSymplectic_eq_pauliMatrixSymplectic]
  exact pauliBlockSymplectic_reindex
    (flatten2DEquiv L₁ L₂ r₁) (flatten2DEquiv L₁ L₂ r₂) (flatten2DEquiv L₁ L₂ n) P Q

theorem pauliMatrixSymplectic_flatten2DMatrix_eq_zero_iff {L₁ L₂ r₁ r₂ n : ℕ}
    (P : Matrix (Fin L₁ × Fin L₂ × Fin r₁) (Fin L₁ × Fin L₂ × Fin n) PauliSymbol)
    (Q : Matrix (Fin L₁ × Fin L₂ × Fin r₂) (Fin L₁ × Fin L₂ × Fin n) PauliSymbol) :
    pauliMatrixSymplectic (flatten2DMatrix P) (flatten2DMatrix Q) = 0 ↔
      pauliBlockSymplectic P Q = 0 := by
  rw [pauliMatrixSymplectic_flatten2DMatrix]
  constructor
  · intro h; ext i j
    have hij := congrFun (congrFun h (flatten2DEquiv L₁ L₂ r₁ i)) (flatten2DEquiv L₁ L₂ r₂ j)
    simpa [Matrix.reindex_apply] using hij
  · intro h; rw [h]; ext i j; simp

/-- Pauli weight of a Pauli vector: the number of non-identity (`≠ I`) coordinates. -/
def pauliWeight {κ : Type*} [Fintype κ] (c : κ → PauliSymbol) : ℕ :=
  (Finset.univ.filter fun k ↦ c k ≠ .I).card

theorem pauliWeight_def {κ : Type*} [Fintype κ] (c : κ → PauliSymbol) :
    pauliWeight c = (Finset.univ.filter fun k ↦ c k ≠ .I).card := by rfl

@[simp]
theorem pauliWeight_zero {κ : Type*} [Fintype κ] : pauliWeight (0 : κ → PauliSymbol) = 0 := by
  simp [pauliWeight_def, PauliSymbol.zero_eq_I]

theorem pauliWeight_le_card {κ : Type*} [Fintype κ] (c : κ → PauliSymbol) :
    pauliWeight c ≤ Fintype.card κ :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem pauliWeight_comp_equiv {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (e : κ₁ ≃ κ₂) (c : κ₂ → PauliSymbol) :
    pauliWeight (c ∘ e) = pauliWeight c := by
  rw [pauliWeight_def, pauliWeight_def]
  refine Finset.card_bij (fun k _ ↦ e k) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro k hk
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hk
  · intro k hk
    exact ⟨e.symm k, by simpa [Function.comp_apply, e.apply_symm_apply] using hk,
      e.apply_symm_apply k⟩

/-! ### Section 3: Toric codes as 2D-SC codes (Section III) -/

/-- The `d × d` toric code parity-check matrix in geometric grid coordinates. -/
def toricGridMatrix (d : ℕ) [NeZero d] :
    Matrix (Fin d × Fin d × Fin 2) (Fin d × Fin d × Fin 2) PauliSymbol :=
  Matrix.of fun r c ↦
    match r.2.2, c.2.2 with
    | 0, 0 => if r.1 = c.1 ∧ (r.2.1 = c.2.1 ∨ r.2.1 + 1 = c.2.1) then .X else .I
    | 0, 1 => if (r.1 = c.1 ∨ r.1 - 1 = c.1) ∧ r.2.1 = c.2.1 then .X else .I
    | 1, 0 => if (r.1 = c.1 ∨ r.1 - 1 = c.1) ∧ r.2.1 = c.2.1 then .Z else .I
    | 1, 1 => if r.1 - 1 = c.1 ∧ (r.2.1 = c.2.1 ∨ r.2.1 - 1 = c.2.1) then .Z else .I

@[simp]
theorem toricGridMatrix_apply (d : ℕ) [NeZero d] (i j k l : Fin d) (rb cb : Fin 2) :
    toricGridMatrix d (i, j, rb) (k, l, cb) =
      match rb, cb with
      | 0, 0 => if i = k ∧ (j = l ∨ j + 1 = l) then .X else .I
      | 0, 1 => if (i = k ∨ i - 1 = k) ∧ j = l then .X else .I
      | 1, 0 => if (i = k ∨ i - 1 = k) ∧ j = l then .Z else .I
      | 1, 1 => if i - 1 = k ∧ (j = l ∨ j - 1 = l) then .Z else .I := by rfl

/-- Row relabeling `(i, j, b) ↦ (i, j - i, b)` matching the `d × d` toric remark formula. -/
def toricRowEquiv (d : ℕ) [NeZero d] :
    (Fin d × Fin d × Fin 2) ≃ (Fin d × Fin d × Fin 2) where
  toFun p := (p.1, p.2.1 - p.1, p.2.2)
  invFun q := (q.1, q.1 + q.2.1, q.2.2)
  left_inv p := by simp
  right_inv q := by simp

@[simp] theorem toricRowEquiv_apply (d : ℕ) [NeZero d] (i j : Fin d) (b : Fin 2) :
    toricRowEquiv d (i, j, b) = (i, j - i, b) := by rfl

@[simp] theorem toricRowEquiv_symm_apply (d : ℕ) [NeZero d] (r₁ r₂ : Fin d) (b : Fin 2) :
    (toricRowEquiv d).symm (r₁, r₂, b) = (r₁, r₁ + r₂, b) := by rfl

/-- Column relabeling `(k, l, b) ↦ (k, l - k - 1, b)` matching the `d × d` toric remark formula. -/
def toricColEquiv (d : ℕ) [NeZero d] :
    (Fin d × Fin d × Fin 2) ≃ (Fin d × Fin d × Fin 2) where
  toFun p := (p.1, p.2.1 - p.1 - 1, p.2.2)
  invFun q := (q.1, q.1 + q.2.1 + 1, q.2.2)
  left_inv p := Prod.ext rfl (Prod.ext (by dsimp only; abel) rfl)
  right_inv q := Prod.ext rfl (Prod.ext (by dsimp only; abel) rfl)

@[simp] theorem toricColEquiv_apply (d : ℕ) [NeZero d] (k l : Fin d) (b : Fin 2) :
    toricColEquiv d (k, l, b) = (k, l - k - 1, b) := by rfl

@[simp] theorem toricColEquiv_symm_apply (d : ℕ) [NeZero d] (c₁ c₂ : Fin d) (b : Fin 2) :
    (toricColEquiv d).symm (c₁, c₂, b) = (c₁, c₁ + c₂ + 1, b) := by rfl

/-- Component matrix `A = [[X, I], [I, I]]` of the toric 2D-SC representation. -/
def toricA : Matrix (Fin 2) (Fin 2) PauliSymbol := Matrix.of ![![.X, .I], ![.I, .I]]
/-- Component matrix `B = [[X, X], [Z, I]]` of the toric 2D-SC representation. -/
def toricB : Matrix (Fin 2) (Fin 2) PauliSymbol := Matrix.of ![![.X, .X], ![.Z, .I]]
/-- Component matrix `C = [[I, X], [Z, Z]]` of the toric 2D-SC representation. -/
def toricC : Matrix (Fin 2) (Fin 2) PauliSymbol := Matrix.of ![![.I, .X], ![.Z, .Z]]
/-- Component matrix `D = [[I, I], [I, Z]]` of the toric 2D-SC representation. -/
def toricD : Matrix (Fin 2) (Fin 2) PauliSymbol := Matrix.of ![![.I, .I], ![.I, .Z]]

theorem toricA_def : toricA = Matrix.of ![![.X, .I], ![.I, .I]] := by rfl
theorem toricB_def : toricB = Matrix.of ![![.X, .X], ![.Z, .I]] := by rfl
theorem toricC_def : toricC = Matrix.of ![![.I, .X], ![.Z, .Z]] := by rfl
theorem toricD_def : toricD = Matrix.of ![![.I, .I], ![.I, .Z]] := by rfl

/-- The `2 × 2` array of toric 2D-SC component matrices `![![A, B], ![C, D]]`. -/
def toricComponents : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) PauliSymbol :=
  ![![toricA, toricB], ![toricC, toricD]]

theorem toricComponents_def : toricComponents = ![![toricA, toricB], ![toricC, toricD]] := by rfl

private theorem fin_val_eq_zero_iff {d : ℕ} [NeZero d] (x : Fin d) : (x : ℕ) = 0 ↔ x = 0 :=
  ⟨fun h ↦ Fin.ext (by simpa using h), by rintro rfl; rfl⟩

private theorem fin_val_eq_one_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d) (x : Fin d) :
    (x : ℕ) = 1 ↔ x = 1 := by
  have h1 : ((1 : Fin d) : ℕ) = 1 := Nat.mod_eq_of_lt (by omega : 1 < d)
  exact ⟨fun h ↦ Fin.ext (h.trans h1.symm), by rintro rfl; exact h1⟩

/-- For every `d ≥ 2`, relabeling the geometric `d × d` toric code parity-check matrix by
`toricRowEquiv d` and `toricColEquiv d` produces `twoDimSCMatrixTB 1 1 d d toricComponents`. -/
theorem toricGridMatrix_relabel_eq_twoDimSC (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    Matrix.reindex (toricRowEquiv d) (toricColEquiv d) (toricGridMatrix d) =
      twoDimSCMatrixTB 1 1 d d toricComponents := by
  have hd1 : d ≠ 1 := by omega
  ext ⟨r₁, r₂, rb⟩ ⟨c₁, c₂, cb⟩
  rw [toricComponents_def, example2_twoDimSCMatrixTB]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, toricRowEquiv_symm_apply,
    toricColEquiv_symm_apply, toricGridMatrix_apply, fin_val_eq_zero_iff, fin_val_eq_one_iff hd]
  have hr11 : r₁ - c₁ = 1 ↔ r₁ - 1 = c₁ :=
    ⟨fun h ↦ by rw [sub_eq_iff_eq_add] at h ⊢; rw [h]; abel,
     fun h ↦ by rw [sub_eq_iff_eq_add] at h ⊢; rw [h]; abel⟩
  have hmid : ((r₁ = c₁ ∨ r₁ - 1 = c₁) ∧ r₁ + r₂ = c₁ + c₂ + 1) ↔
      ((r₁ - c₁ = 0 ∧ r₂ - c₂ = 1) ∨ (r₁ - c₁ = 1 ∧ r₂ - c₂ = 0)) := by
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · subst h1; refine Or.inl ⟨sub_self _, ?_⟩
        rw [sub_eq_iff_eq_add]; exact add_left_cancel (by rw [h2]; abel : r₁ + r₂ = r₁ + (1 + c₂))
      · refine Or.inr ⟨hr11.mpr h1, ?_⟩
        rw [sub_eq_zero]; rw [← h1] at h2
        exact add_left_cancel (by rw [h2]; abel : r₁ + r₂ = r₁ + c₂)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl (sub_eq_zero.mp h1),
          by rw [sub_eq_zero.mp h1, sub_eq_iff_eq_add.mp h2]; abel⟩
      · exact ⟨Or.inr (hr11.mp h1), by rw [← hr11.mp h1, sub_eq_zero.mp h2]; abel⟩
  fin_cases rb <;> fin_cases cb
  · have hiff : (r₁ = c₁ ∧ (r₁ + r₂ = c₁ + c₂ + 1 ∨ r₁ + r₂ + 1 = c₁ + c₂ + 1)) ↔
        (r₁ - c₁ = 0 ∧ (r₂ - c₂ = 0 ∨ r₂ - c₂ = 1)) := by
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · subst h1; refine ⟨sub_self _, Or.inr ?_⟩
          rw [sub_eq_iff_eq_add]
          exact add_left_cancel (by rw [h2]; abel : r₁ + r₂ = r₁ + (1 + c₂))
        · subst h1; refine ⟨sub_self _, Or.inl ?_⟩
          rw [sub_eq_zero]; exact add_left_cancel (add_right_cancel h2)
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨sub_eq_zero.mp h1, Or.inr (by rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2])⟩
        · exact ⟨sub_eq_zero.mp h1,
            Or.inl (by rw [sub_eq_zero.mp h1, sub_eq_iff_eq_add.mp h2]; abel)⟩
    simp only [hiff, toricA_def, toricB_def, toricC_def, toricD_def, Matrix.of_apply,
      PauliSymbol.zero_eq_I]
    by_cases h1 : r₁ - c₁ = 0 <;> by_cases h2 : r₂ - c₂ = 0 <;> by_cases h3 : r₂ - c₂ = 1 <;>
      simp [h1, h2, h3, hd1]
  · simp only [hmid, toricA_def, toricB_def, toricC_def, toricD_def, Matrix.of_apply,
      PauliSymbol.zero_eq_I]
    by_cases h1 : r₁ - c₁ = 0 <;> by_cases h1' : r₁ - c₁ = 1 <;>
      by_cases h2 : r₂ - c₂ = 0 <;> by_cases h3 : r₂ - c₂ = 1 <;> simp [h1, h1', h2, h3, hd1]
  · simp only [hmid, toricA_def, toricB_def, toricC_def, toricD_def, Matrix.of_apply,
      PauliSymbol.zero_eq_I]
    by_cases h1 : r₁ - c₁ = 0 <;> by_cases h1' : r₁ - c₁ = 1 <;>
      by_cases h2 : r₂ - c₂ = 0 <;> by_cases h3 : r₂ - c₂ = 1 <;> simp [h1, h1', h2, h3, hd1]
  · have hiff : (r₁ - 1 = c₁ ∧ (r₁ + r₂ = c₁ + c₂ + 1 ∨ r₁ + r₂ - 1 = c₁ + c₂ + 1)) ↔
        (r₁ - c₁ = 1 ∧ (r₂ - c₂ = 0 ∨ r₂ - c₂ = 1)) := by
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · refine ⟨hr11.mpr h1, Or.inl ?_⟩
          rw [sub_eq_zero]; rw [← h1] at h2
          exact add_left_cancel (by rw [h2]; abel : r₁ + r₂ = r₁ + c₂)
        · refine ⟨hr11.mpr h1, Or.inr ?_⟩
          rw [sub_eq_iff_eq_add]; rw [← h1] at h2
          exact add_left_cancel (by
            calc r₁ + r₂ = r₁ + r₂ - 1 + 1 := by abel
              _ = r₁ - 1 + c₂ + 1 + 1 := by rw [h2]
              _ = r₁ + (1 + c₂) := by abel)
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨hr11.mp h1, Or.inl (by rw [← hr11.mp h1, sub_eq_zero.mp h2]; abel)⟩
        · exact ⟨hr11.mp h1, Or.inr (by rw [← hr11.mp h1, sub_eq_iff_eq_add.mp h2]; abel)⟩
    simp only [hiff, toricA_def, toricB_def, toricC_def, toricD_def, Matrix.of_apply,
      PauliSymbol.zero_eq_I]
    by_cases h1 : r₁ - c₁ = 0 <;> by_cases h1' : r₁ - c₁ = 1 <;>
      by_cases h2 : r₂ - c₂ = 0 <;> by_cases h3 : r₂ - c₂ = 1 <;> simp [h1, h1', h2, h3, hd1]

/-- Concrete check for Vertex 5 (row 10, block `(1, 1)`, local `1`) in the `3 × 3` toric code:
`Z` on exactly edges `{2, 3, 4, 7}` (`{(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0)}`). -/
theorem toric3_vertex5_row :
    let H := twoDimSCMatrixTB 1 1 3 3 toricComponents
    let S : Finset (Fin 3 × Fin 3 × Fin 2) := {(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0)}
    (flatten2DEquiv 3 3 2 (1, 1, 1) : ℕ) = 9 ∧
    (∀ q, H (1, 1, 1) q = if q ∈ S then .Z else .I) ∧
    (S.image (fun q ↦ (flatten2DEquiv 3 3 2 q : ℕ) + 1) = {2, 3, 4, 7}) := by
  refine ⟨by rw [flatten2DEquiv_val]; decide, ?_, by decide⟩
  intro ⟨c₁, c₂, cb⟩; rw [toricComponents_def, example2_twoDimSCMatrixTB]
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases cb <;>
    simp [toricA_def, toricB_def, toricC_def, toricD_def]

/-- Concrete check for Face 8 (row 15, block `(2, 1)`, local `0`) in the `3 × 3` toric code:
`X` on exactly edges `{10, 13, 14, 15}` (`{(1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0)}`). -/
theorem toric3_face8_row :
    let H := twoDimSCMatrixTB 1 1 3 3 toricComponents
    let S : Finset (Fin 3 × Fin 3 × Fin 2) := {(1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0)}
    (flatten2DEquiv 3 3 2 (2, 1, 0) : ℕ) = 14 ∧
    (∀ q, H (2, 1, 0) q = if q ∈ S then .X else .I) ∧
    (S.image (fun q ↦ (flatten2DEquiv 3 3 2 q : ℕ) + 1) = {10, 13, 14, 15}) := by
  refine ⟨by rw [flatten2DEquiv_val]; decide, ?_, by decide⟩
  intro ⟨c₁, c₂, cb⟩; rw [toricComponents_def, example2_twoDimSCMatrixTB]
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases cb <;>
    simp [toricA_def, toricB_def, toricC_def, toricD_def]

/-! ### Section 4: Example 4, Theorem 1, `m₁ = m₂ = 1` reduction, and NTB remark (Section IV) -/

/-- Verification of the five symplectic inner-product conditions (1)–(5) for the toric component
matrices `A, B, C, D`. -/
theorem example4_toric_conditions :
    pauliMatrixSymplectic toricA toricD = 0 ∧
    pauliMatrixSymplectic toricB toricC = 0 ∧
    pauliMatrixSymplectic toricA toricC + pauliMatrixSymplectic toricB toricD = 0 ∧
    pauliMatrixSymplectic toricA toricB + pauliMatrixSymplectic toricC toricD = 0 ∧
    pauliMatrixSymplectic toricA toricA + pauliMatrixSymplectic toricB toricB +
      pauliMatrixSymplectic toricC toricC + pauliMatrixSymplectic toricD toricD = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.zero_apply, pauliMatrixSymplectic_apply,
        toricA_def, toricB_def, toricC_def, toricD_def, PauliSymbol.symplecticInner_def,
        Fin.sum_univ_two] <;> decide)

/-- The two double-sum symplectic commutation conditions of Theorem 1. -/
def Satisfies2DSCCommConditions {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) : Prop :=
  (∀ (d₁ : Fin (m₁ + 1)) (d₂ : Fin (m₂ + 1)),
    ∑ i : Fin (m₁ + 1 - d₁.val), ∑ j : Fin (m₂ + 1 - d₂.val),
      pauliMatrixSymplectic
        (H ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
        (H ⟨i.val + d₁.val, by omega⟩ ⟨j.val + d₂.val, by omega⟩) = 0) ∧
  (∀ (d₁ : Fin (m₁ + 1)) (d₂ : Fin (m₂ + 1)),
    ∑ i : Fin (m₁ + 1 - d₁.val), ∑ j : Fin (m₂ + 1 - d₂.val),
      pauliMatrixSymplectic
        (H ⟨i.val + d₁.val, by omega⟩ ⟨j.val, by omega⟩)
        (H ⟨i.val, by omega⟩ ⟨j.val + d₂.val, by omega⟩) = 0)

@[simp]
theorem satisfies2DSCCommConditions_iff {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    Satisfies2DSCCommConditions H ↔
      (∀ (d₁ : Fin (m₁ + 1)) (d₂ : Fin (m₂ + 1)),
        ∑ i : Fin (m₁ + 1 - d₁.val), ∑ j : Fin (m₂ + 1 - d₂.val),
          pauliMatrixSymplectic
            (H ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
            (H ⟨i.val + d₁.val, by omega⟩ ⟨j.val + d₂.val, by omega⟩) = 0) ∧
      (∀ (d₁ : Fin (m₁ + 1)) (d₂ : Fin (m₂ + 1)),
        ∑ i : Fin (m₁ + 1 - d₁.val), ∑ j : Fin (m₂ + 1 - d₂.val),
          pauliMatrixSymplectic
            (H ⟨i.val + d₁.val, by omega⟩ ⟨j.val, by omega⟩)
            (H ⟨i.val, by omega⟩ ⟨j.val + d₂.val, by omega⟩) = 0) := by rfl

/-- Symplectic correlation sum at integer lag `(k₁, k₂) : ℤ × ℤ`:
`∑_{u₁ - v₁ = k₁, u₂ - v₂ = k₂} ⟨H_{u₁, u₂}, H_{v₁, v₂}⟩_s`. -/
def scSymplecticCorr {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (k₁ k₂ : ℤ) : Matrix (Fin r) (Fin r) (ZMod 2) :=
  ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1), ∑ v₁ : Fin (m₁ + 1), ∑ v₂ : Fin (m₂ + 1),
    if (u₁ : ℤ) - (v₁ : ℤ) = k₁ ∧ (u₂ : ℤ) - (v₂ : ℤ) = k₂ then
      pauliMatrixSymplectic (H u₁ u₂) (H v₁ v₂)
    else 0

theorem scSymplecticCorr_def {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) (k₁ k₂ : ℤ) :
    scSymplecticCorr H k₁ k₂ =
      ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1), ∑ v₁ : Fin (m₁ + 1), ∑ v₂ : Fin (m₂ + 1),
        if (u₁ : ℤ) - (v₁ : ℤ) = k₁ ∧ (u₂ : ℤ) - (v₂ : ℤ) = k₂ then
          pauliMatrixSymplectic (H u₁ u₂) (H v₁ v₂)
        else 0 := by rfl

theorem scSymplecticCorr_transpose {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) (k₁ k₂ : ℤ) :
    (scSymplecticCorr H k₁ k₂)ᵀ = scSymplecticCorr H (-k₁) (-k₂) := by
  ext a b
  simp only [scSymplecticCorr_def, Matrix.transpose_apply, Matrix.sum_apply]
  have hswap : ∀ f : Fin (m₁ + 1) → Fin (m₂ + 1) → Fin (m₁ + 1) → Fin (m₂ + 1) → ZMod 2,
      (∑ u₁, ∑ u₂, ∑ v₁, ∑ v₂, f u₁ u₂ v₁ v₂) = ∑ v₁, ∑ v₂, ∑ u₁, ∑ u₂, f u₁ u₂ v₁ v₂ := fun f ↦ by
    simpa only [Fintype.sum_prod_type] using
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (m₁ + 1) × Fin (m₂ + 1))))
        (t := Finset.univ)
        (f := fun (p q : Fin (m₁ + 1) × Fin (m₂ + 1)) ↦ f p.1 p.2 q.1 q.2)
  rw [hswap]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦
    Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
  have hiff : ((u₁ : ℤ) - (v₁ : ℤ) = k₁ ∧ (u₂ : ℤ) - (v₂ : ℤ) = k₂) ↔
      ((v₁ : ℤ) - (u₁ : ℤ) = -k₁ ∧ (v₂ : ℤ) - (u₂ : ℤ) = -k₂) := by omega
  by_cases h1 : (u₁ : ℤ) - (v₁ : ℤ) = k₁ ∧ (u₂ : ℤ) - (v₂ : ℤ) = k₂
  · have h2 := hiff.mp h1
    simp only [h1, h2]
    rw [← pauliMatrixSymplectic_transpose]; rfl
  · have h2 : ¬((v₁ : ℤ) - (u₁ : ℤ) = -k₁ ∧ (v₂ : ℤ) - (u₂ : ℤ) = -k₂) := mt hiff.mpr h1
    simp only [h1, h2, ↓reduceIte, Matrix.zero_apply]

private theorem sum_fin_sub_neg {M : Type*} [AddCommMonoid M] {m : ℕ} (d : Fin (m + 1))
    (f : Fin (m + 1) → Fin (m + 1) → M) :
    (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), if (u : ℤ) - (v : ℤ) = -(d : ℤ) then f u v else 0) =
      ∑ i : Fin (m + 1 - d.val), f ⟨i.val, by omega⟩ ⟨i.val + d.val, by omega⟩ := by
  have hinner : ∀ u : Fin (m + 1),
      (∑ v : Fin (m + 1), if (u : ℤ) - (v : ℤ) = -(d : ℤ) then f u v else 0) =
        if h : u.val + d.val < m + 1 then f u ⟨u.val + d.val, h⟩ else 0 := fun u ↦ by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨u.val + d.val, h⟩]
      · simp
      · intro v _ hv; simp [show (u : ℤ) - (v : ℤ) ≠ -(d : ℤ) from fun e ↦
          hv (Fin.ext (by dsimp only; omega))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun v _ ↦ by
        split_ifs with e
        · exfalso; exact h (by omega)
        · rfl
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin (m + 1) ↦ u.val + d.val < m + 1)]
  have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) ↦ ¬u.val + d.val < m + 1),
      (if h : u.val + d.val < m + 1 then f u ⟨u.val + d.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
  rw [h2, add_zero]
  refine Finset.sum_bij (fun (u : Fin (m + 1)) (hu : u ∈ Finset.univ.filter _) ↦
      ⟨u.val, by have := (Finset.mem_filter.mp hu).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hxy ↦ Fin.ext (congrArg (Fin.val (n := m + 1 - d.val)) hxy))
    (fun i _ ↦ ⟨⟨i.val, by omega⟩, by simp; omega, Fin.ext rfl⟩)
    (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2])

private theorem sum_fin_sub_pos {M : Type*} [AddCommMonoid M] {m : ℕ} (d : Fin (m + 1))
    (f : Fin (m + 1) → Fin (m + 1) → M) :
    (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), if (u : ℤ) - (v : ℤ) = (d : ℤ) then f u v else 0) =
      ∑ i : Fin (m + 1 - d.val), f ⟨i.val + d.val, by omega⟩ ⟨i.val, by omega⟩ := by
  rw [Finset.sum_comm]
  have hrew : ∀ v u : Fin (m + 1),
      ((u : ℤ) - (v : ℤ) = (d : ℤ)) ↔ ((v : ℤ) - (u : ℤ) = -(d : ℤ)) := fun _ _ ↦ by omega
  simp_rw [hrew]
  exact sum_fin_sub_neg d (fun v u ↦ f u v)

private theorem scSymplecticCorr_factor {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) (k₁ k₂ : ℤ) :
    scSymplecticCorr H k₁ k₂ =
      ∑ u₁ : Fin (m₁ + 1), ∑ v₁ : Fin (m₁ + 1),
        if (u₁ : ℤ) - (v₁ : ℤ) = k₁ then
          ∑ u₂ : Fin (m₂ + 1), ∑ v₂ : Fin (m₂ + 1),
            if (u₂ : ℤ) - (v₂ : ℤ) = k₂ then pauliMatrixSymplectic (H u₁ u₂) (H v₁ v₂) else 0
        else 0 := by
  rw [scSymplecticCorr_def]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  by_cases h1 : (u₁ : ℤ) - (v₁ : ℤ) = k₁ <;> simp [h1]

theorem scSymplecticCorr_eq_zero_of_out_of_range {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    {k₁ k₂ : ℤ} (h : ¬((-(m₁ : ℤ) ≤ k₁ ∧ k₁ ≤ m₁) ∧ (-(m₂ : ℤ) ≤ k₂ ∧ k₂ ≤ m₂))) :
    scSymplecticCorr H k₁ k₂ = 0 := by
  rw [scSymplecticCorr_def]
  refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦
    Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun v₂ _ ↦ ?_
  split_ifs with heq
  · exfalso; exact h ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rfl

/-- `Satisfies2DSCCommConditions H` holds iff `scSymplecticCorr H k₁ k₂ = 0` for all `k₁, k₂`. -/
theorem satisfies2DSCCommConditions_iff_corr_eq_zero {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    Satisfies2DSCCommConditions H ↔ ∀ k₁ k₂ : ℤ, scSymplecticCorr H k₁ k₂ = 0 := by
  have hneg : ∀ (d₁ : Fin (m₁ + 1)) (d₂ : Fin (m₂ + 1)),
      scSymplecticCorr H (-(d₁ : ℤ)) (-(d₂ : ℤ)) =
        ∑ i : Fin (m₁ + 1 - d₁.val), ∑ j : Fin (m₂ + 1 - d₂.val),
          pauliMatrixSymplectic (H ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
            (H ⟨i.val + d₁.val, by omega⟩ ⟨j.val + d₂.val, by omega⟩) := fun d₁ d₂ ↦ by
    rw [scSymplecticCorr_factor, sum_fin_sub_neg]
    exact Finset.sum_congr rfl fun i _ ↦ sum_fin_sub_neg d₂ _
  have hpos : ∀ (d₁ : Fin (m₁ + 1)) (d₂ : Fin (m₂ + 1)),
      scSymplecticCorr H (d₁ : ℤ) (-(d₂ : ℤ)) =
        ∑ i : Fin (m₁ + 1 - d₁.val), ∑ j : Fin (m₂ + 1 - d₂.val),
          pauliMatrixSymplectic (H ⟨i.val + d₁.val, by omega⟩ ⟨j.val, by omega⟩)
            (H ⟨i.val, by omega⟩ ⟨j.val + d₂.val, by omega⟩) := fun d₁ d₂ ↦ by
    rw [scSymplecticCorr_factor, sum_fin_sub_pos]
    exact Finset.sum_congr rfl fun i _ ↦ sum_fin_sub_neg d₂ _
  constructor
  · rintro ⟨h1, h2⟩ k₁ k₂
    by_cases hrange : (-(m₁ : ℤ) ≤ k₁ ∧ k₁ ≤ m₁) ∧ (-(m₂ : ℤ) ≤ k₂ ∧ k₂ ≤ m₂)
    · by_cases hk1 : k₁ ≤ 0 <;> by_cases hk2 : k₂ ≤ 0
      · let d₁ : Fin (m₁ + 1) := ⟨(-k₁).toNat, by omega⟩
        let d₂ : Fin (m₂ + 1) := ⟨(-k₂).toNat, by omega⟩
        have he1 : -(d₁ : ℤ) = k₁ := by simp [d₁]; omega
        have he2 : -(d₂ : ℤ) = k₂ := by simp [d₂]; omega
        rw [← he1, ← he2, hneg]; exact h1 d₁ d₂
      · let d₁ : Fin (m₁ + 1) := ⟨(-k₁).toNat, by omega⟩
        let d₂ : Fin (m₂ + 1) := ⟨k₂.toNat, by omega⟩
        have he1 : -(d₁ : ℤ) = k₁ := by simp [d₁]; omega
        have he2 : (d₂ : ℤ) = k₂ := by simp [d₂]; omega
        have hT : (scSymplecticCorr H (d₁ : ℤ) (-(d₂ : ℤ)))ᵀ = 0 := by
          rw [hpos, h2 d₁ d₂, Matrix.transpose_zero]
        rwa [scSymplecticCorr_transpose, neg_neg, he1, he2] at hT
      · let d₁ : Fin (m₁ + 1) := ⟨k₁.toNat, by omega⟩
        let d₂ : Fin (m₂ + 1) := ⟨(-k₂).toNat, by omega⟩
        have he1 : (d₁ : ℤ) = k₁ := by simp [d₁]; omega
        have he2 : -(d₂ : ℤ) = k₂ := by simp [d₂]; omega
        rw [← he1, ← he2, hpos]; exact h2 d₁ d₂
      · let d₁ : Fin (m₁ + 1) := ⟨k₁.toNat, by omega⟩
        let d₂ : Fin (m₂ + 1) := ⟨k₂.toNat, by omega⟩
        have he1 : (d₁ : ℤ) = k₁ := by simp [d₁]; omega
        have he2 : (d₂ : ℤ) = k₂ := by simp [d₂]; omega
        have hT : (scSymplecticCorr H (-(d₁ : ℤ)) (-(d₂ : ℤ)))ᵀ = 0 := by
          rw [hneg, h1 d₁ d₂, Matrix.transpose_zero]
        rwa [scSymplecticCorr_transpose, neg_neg, neg_neg, he1, he2] at hT
    · exact scSymplecticCorr_eq_zero_of_out_of_range H hrange
  · intro h
    exact ⟨fun d₁ d₂ ↦ by rw [← hneg]; exact h _ _, fun d₁ d₂ ↦ by rw [← hpos]; exact h _ _⟩

private theorem fin_sub_zmod_eq {L : ℕ} [NeZero L] (x y : Fin L) :
    (((x - y : Fin L) : ℕ) : ZMod L) = ((x : ℕ) : ZMod L) - ((y : ℕ) : ZMod L) := by
  have hadd : ∀ a b : Fin L, (((a + b : Fin L) : ℕ) : ZMod L) =
      ((a : ℕ) : ZMod L) + ((b : ℕ) : ZMod L) := fun a b ↦ by
    rw [Fin.val_add, ← Nat.cast_add, ZMod.natCast_mod]
  have h := hadd (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem sum_fin_le {M : Type*} [AddCommMonoid M] {m L : ℕ} (hmL : m < L)
    (f : (u' : Fin L) → (u' : ℕ) ≤ m → M) :
    (∑ u' : Fin L, if hu : (u' : ℕ) ≤ m then f u' hu else 0) =
      ∑ u : Fin (m + 1), f ⟨u.val, by omega⟩ (Nat.le_of_lt_succ u.isLt) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u' : Fin L ↦ (u' : ℕ) ≤ m)]
  have h2 : ∑ u' ∈ Finset.univ.filter (fun u' : Fin L ↦ ¬(u' : ℕ) ≤ m),
      (if hu : (u' : ℕ) ≤ m then f u' hu else 0) = 0 :=
    Finset.sum_eq_zero fun u' hu' ↦ by simp [(Finset.mem_filter.mp hu').2]
  rw [h2, add_zero]
  refine Finset.sum_bij (fun (u' : Fin L) (hu' : u' ∈ Finset.univ.filter _) ↦
      ⟨u'.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hu').2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hxy ↦ Fin.ext (congrArg (Fin.val (n := m + 1)) hxy))
    (fun u _ ↦ ⟨⟨u.val, by omega⟩, by simp [Nat.le_of_lt_succ u.isLt], Fin.ext rfl⟩)
    (fun u' hu' ↦ by simp [(Finset.mem_filter.mp hu').2])

private theorem sum_fin_mod_sub {M : Type*} [AddCommMonoid M] {m L : ℕ} (hmL : m < L)
    (i j : Fin L) (f : Fin (m + 1) → Fin (m + 1) → M) :
    (∑ c : Fin L,
      if hu : ((i - c : Fin L) : ℕ) ≤ m then
        if hv : ((j - c : Fin L) : ℕ) ≤ m then
          f ⟨(i - c : Fin L).val, Nat.lt_succ_of_le hu⟩
            ⟨(j - c : Fin L).val, Nat.lt_succ_of_le hv⟩
        else 0
      else 0) =
    ∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
      if ((u : ℤ) - (v : ℤ) : ZMod L) = ((i : ℕ) : ZMod L) - ((j : ℕ) : ZMod L) then
        f u v
      else 0 := by
  have : NeZero L := ⟨by omega⟩
  let e : Fin L ≃ Fin L :=
    ⟨fun c ↦ i - c, fun u ↦ i - u, fun c ↦ sub_sub_cancel i c, fun u ↦ sub_sub_cancel i u⟩
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  simp only [e, Equiv.coe_fn_mk]
  have hstep :
      (∑ u' : Fin L,
        if hu : ((i - (i - u') : Fin L) : ℕ) ≤ m then
          if hv : ((j - (i - u') : Fin L) : ℕ) ≤ m then
            f ⟨(i - (i - u') : Fin L).val, Nat.lt_succ_of_le hu⟩
              ⟨(j - (i - u') : Fin L).val, Nat.lt_succ_of_le hv⟩
          else 0
        else 0) =
      ∑ u' : Fin L, if hu : (u' : ℕ) ≤ m then
        if hv : ((j - (i - u') : Fin L) : ℕ) ≤ m then
          f ⟨u'.val, Nat.lt_succ_of_le hu⟩ ⟨(j - (i - u') : Fin L).val, Nat.lt_succ_of_le hv⟩
        else 0
      else 0 :=
    Finset.sum_congr rfl fun u' _ ↦ by simp [sub_sub_cancel]
  rw [hstep, sum_fin_le hmL]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let w : Fin L := j - (i - ⟨u.val, by omega⟩)
  have hw_zmod : ((w : ℕ) : ZMod L) =
      ((u : ℕ) : ZMod L) - (((i : ℕ) : ZMod L) - ((j : ℕ) : ZMod L)) := by
    simp only [w, fin_sub_zmod_eq]; ring
  have hcond : ∀ v : Fin (m + 1),
      (((u : ℤ) - (v : ℤ) : ZMod L) = ((i : ℕ) : ZMod L) - ((j : ℕ) : ZMod L)) ↔
        v.val = w.val := fun v ↦ by
    have hz : (((u : ℤ) - (v : ℤ) : ZMod L) = ((i : ℕ) : ZMod L) - ((j : ℕ) : ZMod L)) ↔
        ((v : ℕ) : ZMod L) = ((w : ℕ) : ZMod L) := by
      rw [hw_zmod, Int.cast_natCast, Int.cast_natCast]
      exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    rw [hz]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt w.isLt] at hv
  simp_rw [hcond]
  change (if hv : (w : ℕ) ≤ m then f u ⟨w.val, Nat.lt_succ_of_le hv⟩ else 0) = _
  split_ifs with hv
  · rw [Finset.sum_eq_single ⟨w.val, Nat.lt_succ_of_le hv⟩]
    · simp
    · intro v _ hne; simp [show v.val ≠ w.val from fun h ↦ hne (Fin.ext h)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · symm; exact Finset.sum_eq_zero fun v _ ↦ by simp [show v.val ≠ w.val by omega]

/-- Exact block symplectic inner product formula for `twoDimSCMatrixTB m₁ m₂ L₁ L₂ H` when
`m₁ < L₁` and `m₂ < L₂`: the `((i₁, i₂), (j₁, j₂))` block sums `⟨H_{u₁, u₂}, H_{v₁, v₂}⟩_s`
over all component pairs with `u₁ - v₁ ≡ i₁ - j₁ (mod L₁)` and `u₂ - v₂ ≡ i₂ - j₂ (mod L₂)`. -/
theorem twoDimSCMatrixTB_symplectic_apply {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (i₁ j₁ : Fin L₁) (i₂ j₂ : Fin L₂) (a b : Fin r) :
    pauliBlockSymplectic (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
        (i₁, i₂, a) (j₁, j₂, b) =
      ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1), ∑ v₁ : Fin (m₁ + 1), ∑ v₂ : Fin (m₂ + 1),
        if (((u₁ : ℤ) - (v₁ : ℤ) : ZMod L₁) = ((i₁ : ℕ) : ZMod L₁) - ((j₁ : ℕ) : ZMod L₁) ∧
            ((u₂ : ℤ) - (v₂ : ℤ) : ZMod L₂) = ((i₂ : ℕ) : ZMod L₂) - ((j₂ : ℕ) : ZMod L₂)) then
          pauliMatrixSymplectic (H u₁ u₂) (H v₁ v₂) a b
        else 0 := by
  rw [pauliBlockSymplectic_apply]
  simp_rw [Fintype.sum_prod_type]
  let g : Fin (m₁ + 1) → Fin (m₁ + 1) → ZMod 2 := fun u₁ v₁ ↦
    ∑ c₂ : Fin L₂,
      if hu₂ : ((i₂ - c₂ : Fin L₂) : ℕ) ≤ m₂ then
        if hv₂ : ((j₂ - c₂ : Fin L₂) : ℕ) ≤ m₂ then
          pauliMatrixSymplectic
            (H u₁ ⟨(i₂ - c₂ : Fin L₂).val, Nat.lt_succ_of_le hu₂⟩)
            (H v₁ ⟨(j₂ - c₂ : Fin L₂).val, Nat.lt_succ_of_le hv₂⟩) a b
        else 0
      else 0
  have hterm : ∀ (c₁ : Fin L₁),
      (∑ c₂ : Fin L₂, ∑ k : Fin n,
        (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H (i₁, i₂, a) (c₁, c₂, k)).symplecticInner
        (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H (j₁, j₂, b) (c₁, c₂, k))) =
      if hu₁ : ((i₁ - c₁ : Fin L₁) : ℕ) ≤ m₁ then
        if hv₁ : ((j₁ - c₁ : Fin L₁) : ℕ) ≤ m₁ then
          g ⟨(i₁ - c₁ : Fin L₁).val, Nat.lt_succ_of_le hu₁⟩
            ⟨(j₁ - c₁ : Fin L₁).val, Nat.lt_succ_of_le hv₁⟩
        else 0 else 0 := fun c₁ ↦ by
    by_cases hu₁ : ((i₁ - c₁ : Fin L₁) : ℕ) ≤ m₁ <;> by_cases hv₁ : ((j₁ - c₁ : Fin L₁) : ℕ) ≤ m₁
    · simp only [hu₁, hv₁, ↓reduceDIte, g]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      by_cases hu₂ : ((i₂ - c₂ : Fin L₂) : ℕ) ≤ m₂ <;> by_cases hv₂ : ((j₂ - c₂ : Fin L₂) : ℕ) ≤ m₂
      · simp [twoDimSCMatrixTB_apply, hu₁, hv₁, hu₂, hv₂, pauliMatrixSymplectic_apply]
      · simp [twoDimSCMatrixTB_apply, hu₁, hv₁, hu₂, hv₂, PauliSymbol.symplecticInner_def]
      · simp [twoDimSCMatrixTB_apply, hu₁, hv₁, hu₂, hv₂, PauliSymbol.symplecticInner_def]
      · simp [twoDimSCMatrixTB_apply, hu₁, hv₁, hu₂, hv₂]
    · simp only [hu₁, hv₁, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c₂ _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [twoDimSCMatrixTB_apply, hv₁, PauliSymbol.symplecticInner_def]
    · simp only [hu₁, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c₂ _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [twoDimSCMatrixTB_apply, hu₁, PauliSymbol.symplecticInner_def]
    · simp only [hu₁, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c₂ _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [twoDimSCMatrixTB_apply, hu₁, PauliSymbol.symplecticInner_def]
  simp_rw [hterm]
  rw [sum_fin_mod_sub hm₁ i₁ j₁ g]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  simp only [g]
  simp_rw [fun v₁ ↦ sum_fin_mod_sub hm₂ i₂ j₂ (fun u₂ v₂ ↦
    pauliMatrixSymplectic (H u₁ u₂) (H v₁ v₂) a b)]
  have hpush : ∀ v₁ : Fin (m₁ + 1),
      (if ((u₁ : ℤ) - (v₁ : ℤ) : ZMod L₁) = ((i₁ : ℕ) : ZMod L₁) - ((j₁ : ℕ) : ZMod L₁) then
        ∑ u₂ : Fin (m₂ + 1), ∑ v₂ : Fin (m₂ + 1),
          if ((u₂ : ℤ) - (v₂ : ℤ) : ZMod L₂) = ((i₂ : ℕ) : ZMod L₂) - ((j₂ : ℕ) : ZMod L₂) then
            pauliMatrixSymplectic (H u₁ u₂) (H v₁ v₂) a b else 0
      else 0) =
      ∑ u₂ : Fin (m₂ + 1), ∑ v₂ : Fin (m₂ + 1),
        if (((u₁ : ℤ) - (v₁ : ℤ) : ZMod L₁) = ((i₁ : ℕ) : ZMod L₁) - ((j₁ : ℕ) : ZMod L₁) ∧
            ((u₂ : ℤ) - (v₂ : ℤ) : ZMod L₂) = ((i₂ : ℕ) : ZMod L₂) - ((j₂ : ℕ) : ZMod L₂)) then
          pauliMatrixSymplectic (H u₁ u₂) (H v₁ v₂) a b else 0 := fun v₁ ↦ by
    split_ifs with h1
    · refine Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
      simp only [h1, true_and]
    · symm
      refine Finset.sum_eq_zero fun u₂ _ ↦ Finset.sum_eq_zero fun v₂ _ ↦ ?_
      simp only [h1, false_and, ↓reduceIte]
  simp_rw [hpush]
  exact Finset.sum_comm

private theorem sum_mod_eq_sum_corr {M : Type*} [AddCommMonoid M] {m₁ m₂ L₁ L₂ : ℕ}
    (f : Fin (m₁ + 1) → Fin (m₂ + 1) → Fin (m₁ + 1) → Fin (m₂ + 1) → M)
    (x₁ : ZMod L₁) (x₂ : ZMod L₂) :
    (∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1), ∑ v₁ : Fin (m₁ + 1), ∑ v₂ : Fin (m₂ + 1),
      if ((u₁ : ℤ) - (v₁ : ℤ) : ZMod L₁) = x₁ ∧ ((u₂ : ℤ) - (v₂ : ℤ) : ZMod L₂) = x₂ then
        f u₁ u₂ v₁ v₂ else 0) =
    ∑ k₁ ∈ Finset.Icc (-(m₁ : ℤ)) m₁, ∑ k₂ ∈ Finset.Icc (-(m₂ : ℤ)) m₂,
      if (k₁ : ZMod L₁) = x₁ ∧ (k₂ : ZMod L₂) = x₂ then
        ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1), ∑ v₁ : Fin (m₁ + 1), ∑ v₂ : Fin (m₂ + 1),
          if (u₁ : ℤ) - (v₁ : ℤ) = k₁ ∧ (u₂ : ℤ) - (v₂ : ℤ) = k₂ then
            f u₁ u₂ v₁ v₂ else 0
      else 0 := by
  have hterm : ∀ (u₁ v₁ : Fin (m₁ + 1)) (u₂ v₂ : Fin (m₂ + 1)),
      (if ((u₁ : ℤ) - (v₁ : ℤ) : ZMod L₁) = x₁ ∧ ((u₂ : ℤ) - (v₂ : ℤ) : ZMod L₂) = x₂ then
        f u₁ u₂ v₁ v₂ else 0) =
      ∑ k₁ ∈ Finset.Icc (-(m₁ : ℤ)) m₁, ∑ k₂ ∈ Finset.Icc (-(m₂ : ℤ)) m₂,
        if (k₁ : ZMod L₁) = x₁ ∧ (k₂ : ZMod L₂) = x₂ then
          if (u₁ : ℤ) - (v₁ : ℤ) = k₁ ∧ (u₂ : ℤ) - (v₂ : ℤ) = k₂ then f u₁ u₂ v₁ v₂ else 0
        else 0 := fun u₁ v₁ u₂ v₂ ↦ by
    symm
    rw [Finset.sum_eq_single ((u₁ : ℤ) - (v₁ : ℤ))]
    · rw [Finset.sum_eq_single ((u₂ : ℤ) - (v₂ : ℤ))]
      · simp
      · intro k₂ _ hk₂; split_ifs with h1 h2
        · exact absurd h2.2.symm hk₂
        · rfl
        · rfl
      · intro hmem; exfalso; apply hmem; rw [Finset.mem_Icc]; omega
    · intro k₁ _ hk₁
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd h2.1.symm hk₁
      · rfl
      · rfl
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_Icc]; omega
  simp_rw [hterm]
  have hcomm4 : ∀ (S : Finset ℤ) (g : ℤ → Fin (m₁ + 1) → Fin (m₂ + 1) → Fin (m₁ + 1) →
      Fin (m₂ + 1) → M),
      (∑ u₁, ∑ u₂, ∑ v₁, ∑ v₂, ∑ k ∈ S, g k u₁ u₂ v₁ v₂) =
      ∑ k ∈ S, ∑ u₁, ∑ u₂, ∑ v₁, ∑ v₂, g k u₁ u₂ v₁ v₂ := fun S g ↦ by
    simp_rw [Finset.sum_comm (t := S)]
  rw [hcomm4 (Finset.Icc (-(m₁ : ℤ)) m₁)]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [hcomm4 (Finset.Icc (-(m₂ : ℤ)) m₂)]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  by_cases hk : (k₁ : ZMod L₁) = x₁ ∧ (k₂ : ZMod L₂) = x₂ <;> simp [hk]

/-- Expressing `pauliBlockSymplectic` of `twoDimSCMatrixTB` via `scSymplecticCorr` reduced
modulo `(L₁, L₂)`. -/
theorem twoDimSCMatrixTB_symplectic_eq_sum_corr {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (i₁ j₁ : Fin L₁) (i₂ j₂ : Fin L₂) (a b : Fin r) :
    pauliBlockSymplectic (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
        (i₁, i₂, a) (j₁, j₂, b) =
      ∑ k₁ ∈ Finset.Icc (-(m₁ : ℤ)) m₁, ∑ k₂ ∈ Finset.Icc (-(m₂ : ℤ)) m₂,
        if (k₁ : ZMod L₁) = ((i₁ : ℕ) : ZMod L₁) - ((j₁ : ℕ) : ZMod L₁) ∧
            (k₂ : ZMod L₂) = ((i₂ : ℕ) : ZMod L₂) - ((j₂ : ℕ) : ZMod L₂) then
          scSymplecticCorr H k₁ k₂ a b
        else 0 := by
  rw [twoDimSCMatrixTB_symplectic_apply hm₁ hm₂, sum_mod_eq_sum_corr]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  split_ifs
  · simp only [scSymplecticCorr_def, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦
      Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
    split_ifs <;> simp [pauliMatrixSymplectic_apply]
  · rfl

/-- Symplectic commutation conclusion of Theorem 1: if `Satisfies2DSCCommConditions H` holds and
`m₁ < L₁, m₂ < L₂`, then all rows of the flattened 2D-SC check matrix pairwise commute. -/
theorem theorem1_twoDimSC_symplectic_eq_zero {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hH : Satisfies2DSCCommConditions H) :
    pauliMatrixSymplectic (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H))
      (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)) = 0 := by
  rw [pauliMatrixSymplectic_flatten2DMatrix_eq_zero_iff]
  have hcorr := (satisfies2DSCCommConditions_iff_corr_eq_zero H).mp hH
  ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩
  rw [twoDimSCMatrixTB_symplectic_eq_sum_corr hm₁ hm₂]
  simp [hcorr]

/-- Stabilizer-code conclusion of Theorem 1 (repaired with `-I ∉ S`): under
`Satisfies2DSCCommConditions H` and `-I ∉ S`, the 2D-SC code is a stabilizer code of dimension
at least `2 ^ (L₁ * L₂ * n - L₁ * L₂ * r)`. -/
theorem theorem1_twoDimSC_isStabilizerGroup {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hH : Satisfies2DSCCommConditions H)
    (hneg : -LinearMap.id ∉ generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) :
    let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
      2 ^ (L₁ * L₂ * n - L₁ * L₂ * r) ≤
        Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) := by
  intro M
  have hsymp : pauliMatrixSymplectic M M = 0 := theorem1_twoDimSC_symplectic_eq_zero hm₁ hm₂ H hH
  let c : Fin (L₁ * L₂ * r) → Fin (L₁ * L₂ * n) → ZMod 2 := fun i k ↦ (M i k).xBit
  let d : Fin (L₁ * L₂ * r) → Fin (L₁ * L₂ * n) → ZMod 2 := fun i k ↦ (M i k).zBit
  have hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0 := fun i j ↦
    (pauliE_commute_iff (c i) (d i) (c j) (d j)).mp
      ((pauliMatrixSymplectic_apply_eq_zero_iff_comm M M i j).mp (by rw [hsymp]; rfl))
  have hgens : (fun i ↦ (1 : ℂ) • pauliE (c i) (d i)) = (fun i ↦ pauliOp (M i)) := by
    funext i; simp [pauliOp_def, c, d]
  have hmain := finrank_stabilizerCode_ge_of_comm (fun _ ↦ (1 : ℂ)) c d
    (fun _ ↦ Or.inl rfl) hcomm (by rw [hgens]; exact hneg)
  dsimp only at hmain; rwa [hgens] at hmain

/-- Unconditional CSS corollary of Theorem 1: if each row of `H` is purely `X`-type or purely
`Z`-type (`∀ a i j, IsXType` or `∀ a i j, IsZType` per local row `a`), then
`Satisfies2DSCCommConditions H` unconditionally yields a stabilizer group without needing `hneg`. -/
theorem theorem1_twoDimSC_css {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hcss : ∀ a : Fin r,
      (∀ i j k, (H i j a k).IsXType) ∨ (∀ i j k, (H i j a k).IsZType))
    (hH : Satisfies2DSCCommConditions H) :
    let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
      2 ^ (L₁ * L₂ * n - L₁ * L₂ * r) ≤
        Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) := by
  intro M
  refine isStabilizerGroup_of_css M (fun i ↦ ?_)
    (theorem1_twoDimSC_symplectic_eq_zero hm₁ hm₂ H hH)
  rcases hi : (flatten2DEquiv L₁ L₂ r).symm i with ⟨i₁, i₂, a⟩
  rcases hcss a with hX | hZ
  · refine Or.inl fun j ↦ ?_
    rcases hj : (flatten2DEquiv L₁ L₂ n).symm j with ⟨c₁, c₂, k⟩
    simp only [M, flatten2DMatrix_apply, hi, hj, twoDimSCMatrixTB_apply]
    split_ifs
    · exact hX _ _ _
    · simp [PauliSymbol.zero_eq_I, PauliSymbol.isXType_iff]
    · simp [PauliSymbol.zero_eq_I, PauliSymbol.isXType_iff]
  · refine Or.inr fun j ↦ ?_
    rcases hj : (flatten2DEquiv L₁ L₂ n).symm j with ⟨c₁, c₂, k⟩
    simp only [M, flatten2DMatrix_apply, hi, hj, twoDimSCMatrixTB_apply]
    split_ifs
    · exact hZ _ _ _
    · simp [PauliSymbol.zero_eq_I, PauliSymbol.isZType_iff]
    · simp [PauliSymbol.zero_eq_I, PauliSymbol.isZType_iff]

/-- Unconditional independent-row corollary of Theorem 1: when the binary symplectic rows of the
flattened 2D-SC matrix are `ZMod 2`-linearly independent, `Satisfies2DSCCommConditions H`
unconditionally yields a stabilizer code of exact dimension `2 ^ (L₁ * L₂ * n - L₁ * L₂ * r)`. -/
theorem theorem1_twoDimSC_indep {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hH : Satisfies2DSCCommConditions H)
    (hind : LinearIndependent (ZMod 2) (fun i ↦
      let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
      (fun k ↦ (M i k).xBit, fun k ↦ (M i k).zBit))) :
    let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
      Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) =
        2 ^ (L₁ * L₂ * n - L₁ * L₂ * r) := by
  intro M
  have hsymp : pauliMatrixSymplectic M M = 0 := theorem1_twoDimSC_symplectic_eq_zero hm₁ hm₂ H hH
  let c : Fin (L₁ * L₂ * r) → Fin (L₁ * L₂ * n) → ZMod 2 := fun i k ↦ (M i k).xBit
  let d : Fin (L₁ * L₂ * r) → Fin (L₁ * L₂ * n) → ZMod 2 := fun i k ↦ (M i k).zBit
  have hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0 := fun i j ↦
    (pauliE_commute_iff (c i) (d i) (c j) (d j)).mp
      ((pauliMatrixSymplectic_apply_eq_zero_iff_comm M M i j).mp (by rw [hsymp]; rfl))
  have hgens : (fun i ↦ (1 : ℂ) • pauliE (c i) (d i)) = (fun i ↦ pauliOp (M i)) := by
    funext i; simp [pauliOp_def, c, d]
  have hmain := isStabilizerGroup_of_indep (fun _ ↦ (1 : ℂ)) c d (fun _ ↦ Or.inl rfl) hcomm hind
  dsimp only at hmain; rwa [hgens] at hmain

/-- Remark 3 (`m₁ = m₂ = 1` reduction): for any `r × n` Pauli matrices `A, B, C, D`,
`Satisfies2DSCCommConditions ![![A, B], ![C, D]]` is equivalent to conditions (1)–(5) of
Example 4. -/
theorem remark3_m1_m2_one_iff {r n : ℕ} (A B C D : Matrix (Fin r) (Fin n) PauliSymbol) :
    Satisfies2DSCCommConditions ![![A, B], ![C, D]] ↔
      pauliMatrixSymplectic A D = 0 ∧
      pauliMatrixSymplectic B C = 0 ∧
      pauliMatrixSymplectic A C + pauliMatrixSymplectic B D = 0 ∧
      pauliMatrixSymplectic A B + pauliMatrixSymplectic C D = 0 ∧
      pauliMatrixSymplectic A A + pauliMatrixSymplectic B B +
        pauliMatrixSymplectic C C + pauliMatrixSymplectic D D = 0 := by
  rw [satisfies2DSCCommConditions_iff_corr_eq_zero]
  have hcorr : ∀ k₁ k₂ : ℤ, scSymplecticCorr ![![A, B], ![C, D]] k₁ k₂ =
      if k₁ = 0 ∧ k₂ = 0 then
        pauliMatrixSymplectic A A + pauliMatrixSymplectic B B +
          pauliMatrixSymplectic C C + pauliMatrixSymplectic D D
      else if k₁ = 0 ∧ k₂ = -1 then pauliMatrixSymplectic A B + pauliMatrixSymplectic C D
      else if k₁ = 0 ∧ k₂ = 1 then pauliMatrixSymplectic B A + pauliMatrixSymplectic D C
      else if k₁ = -1 ∧ k₂ = 0 then pauliMatrixSymplectic A C + pauliMatrixSymplectic B D
      else if k₁ = 1 ∧ k₂ = 0 then pauliMatrixSymplectic C A + pauliMatrixSymplectic D B
      else if k₁ = -1 ∧ k₂ = -1 then pauliMatrixSymplectic A D
      else if k₁ = 1 ∧ k₂ = 1 then pauliMatrixSymplectic D A
      else if k₁ = -1 ∧ k₂ = 1 then pauliMatrixSymplectic B C
      else if k₁ = 1 ∧ k₂ = -1 then pauliMatrixSymplectic C B
      else 0 := fun k₁ k₂ ↦ by
    by_cases hr : (-(1 : ℤ) ≤ k₁ ∧ k₁ ≤ 1) ∧ (-(1 : ℤ) ≤ k₂ ∧ k₂ ≤ 1)
    · have hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1 := by omega
      have hk₂ : k₂ = -1 ∨ k₂ = 0 ∨ k₂ = 1 := by omega
      rcases hk₁ with rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl <;>
        (rw [scSymplecticCorr_def];
         simp [Fin.sum_univ_two, add_assoc])
    · rw [scSymplecticCorr_eq_zero_of_out_of_range ![![A, B], ![C, D]] (by simpa using hr)]
      split_ifs <;> [exfalso; exfalso; exfalso; exfalso; exfalso; exfalso; exfalso; exfalso;
        exfalso; rfl] <;> omega
  have htr : ∀ X : Matrix (Fin r) (Fin r) (ZMod 2), X = 0 → Xᵀ = 0 :=
    fun X h ↦ by rw [h, Matrix.transpose_zero]
  have htr2 : ∀ X Y : Matrix (Fin r) (Fin r) (ZMod 2), X + Y = 0 → Xᵀ + Yᵀ = 0 :=
    fun X Y h ↦ by rw [← Matrix.transpose_add, h, Matrix.transpose_zero]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [hcorr] using h (-1) (-1)
    · simpa [hcorr] using h (-1) 1
    · simpa [hcorr] using h (-1) 0
    · simpa [hcorr] using h 0 (-1)
    · simpa [hcorr] using h 0 0
  · rintro ⟨hAD, hBC, hACBD, hABCD, hsum⟩ k₁ k₂
    have hDA : pauliMatrixSymplectic D A = 0 := by
      simpa only [pauliMatrixSymplectic_transpose] using htr _ hAD
    have hCB : pauliMatrixSymplectic C B = 0 := by
      simpa only [pauliMatrixSymplectic_transpose] using htr _ hBC
    have hCADB : pauliMatrixSymplectic C A + pauliMatrixSymplectic D B = 0 := by
      simpa only [pauliMatrixSymplectic_transpose] using htr2 _ _ hACBD
    have hBADC : pauliMatrixSymplectic B A + pauliMatrixSymplectic D C = 0 := by
      simpa only [pauliMatrixSymplectic_transpose] using htr2 _ _ hABCD
    rw [hcorr]; split_ifs <;> simp [*]

/-- Counterexample showing Theorem 1 requires `-I ∉ S` (or CSS / row independence) for dependent
non-CSS component matrices: with `m₁ = m₂ = 1, L₁ = L₂ = 2`, `H_{0,0} = [[X,X],[Z,Z],[Y,Y]]`,
and `H_{i,j} = 0` otherwise, `Satisfies2DSCCommConditions H` holds, yet `-I ∈ S` and the code
subspace is trivial. -/
theorem counterexample_theorem1_minus_id :
    let H0 : Matrix (Fin 3) (Fin 2) PauliSymbol := ![![.X, .X], ![.Z, .Z], ![.Y, .Y]]
    let H : Fin 2 → Fin 2 → Matrix (Fin 3) (Fin 2) PauliSymbol :=
      fun i j ↦ if i = 0 ∧ j = 0 then H0 else 0
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 1 2 2 H)
    Satisfies2DSCCommConditions H ∧
      ¬IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
      stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i))) = ⊥ := by
  intro H0 H M
  have hH0 : pauliMatrixSymplectic H0 H0 = 0 := counterexample_dependent_non_css_minus_id.1
  have hHeq : H = ![![H0, 0], ![0, 0]] := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcond : Satisfies2DSCCommConditions H := by
    rw [hHeq, remark3_m1_m2_one_iff]
    simp [hH0]
  let r₀ := flatten2DEquiv 2 2 3 (0, 0, 0)
  let r₁ := flatten2DEquiv 2 2 3 (0, 0, 1)
  let r₂ := flatten2DEquiv 2 2 3 (0, 0, 2)
  have hrow : ∀ (a : Fin 3) (c₁ c₂ : Fin 2) (cb : Fin 2),
      M (flatten2DEquiv 2 2 3 (0, 0, a)) (flatten2DEquiv 2 2 2 (c₁, c₂, cb)) =
        if c₁ = 0 ∧ c₂ = 0 then H0 a cb else .I := fun a c₁ c₂ cb ↦ by
    simp only [M, flatten2DMatrix_apply, Equiv.symm_apply_apply]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [twoDimSCMatrixTB_apply, H, PauliSymbol.zero_eq_I]
  have hprod : pauliOp (M r₀) ∘ₗ pauliOp (M r₁) ∘ₗ pauliOp (M r₂) = -LinearMap.id := by
    have h01 : pauliOp (M r₀) ∘ₗ pauliOp (M r₁) = -pauliOp (M r₂) := by
      have hpauliE : ∀ {N : ℕ} (a b : Fin N → ZMod 2),
          pauliE a b = (Complex.I ^ (∑ k : Fin N, (a k).val * (b k).val)) • pauliD a b :=
        fun _ _ ↦ rfl
      simp only [pauliOp_def, hpauliE, LinearMap.smul_comp, LinearMap.comp_smul,
        pauliD_comp_pauliD, smul_smul]
      have hsum : ∀ f : Fin 8 → ℕ,
          ∑ k : Fin 8, f k = ∑ p : Fin 2 × Fin 2 × Fin 2, f (flatten2DEquiv 2 2 2 p) :=
        fun f ↦ (Fintype.sum_equiv (flatten2DEquiv 2 2 2) _ _ fun _ ↦ rfl).symm
      have hw0 : ∑ k : Fin 8, (M r₀ k).xBit.val * (M r₀ k).zBit.val = 0 := by
        rw [hsum]; simp [Fintype.sum_prod_type, Fin.sum_univ_two, r₀, hrow, H0]
      have hw1 : ∑ k : Fin 8, (M r₁ k).xBit.val * (M r₁ k).zBit.val = 0 := by
        rw [hsum]; simp [Fintype.sum_prod_type, Fin.sum_univ_two, r₁, hrow, H0]
      have hw2 : ∑ k : Fin 8, (M r₂ k).xBit.val * (M r₂ k).zBit.val = 2 := by
        rw [hsum]; simp [Fintype.sum_prod_type, Fin.sum_univ_two, r₂, hrow, H0, ZMod.val_one]
      have hdot : (fun k : Fin 8 ↦ (M r₀ k).zBit) ⬝ᵥ (fun k : Fin 8 ↦ (M r₁ k).xBit) = 0 := by
        simp only [dotProduct]
        rw [← Fintype.sum_equiv (flatten2DEquiv 2 2 2) _ _ fun _ ↦ rfl]
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, r₀, r₁, hrow, H0]
      have hx : (fun k : Fin 8 ↦ (M r₀ k).xBit) + (fun k ↦ (M r₁ k).xBit) =
          fun k ↦ (M r₂ k).xBit := by
        funext k; obtain ⟨⟨c₁, c₂, cb⟩, rfl⟩ := (flatten2DEquiv 2 2 2).surjective k
        fin_cases c₁ <;> fin_cases c₂ <;> fin_cases cb <;> simp [r₀, r₁, r₂, hrow, H0]
      have hz : (fun k : Fin 8 ↦ (M r₀ k).zBit) + (fun k ↦ (M r₁ k).zBit) =
          fun k ↦ (M r₂ k).zBit := by
        funext k; obtain ⟨⟨c₁, c₂, cb⟩, rfl⟩ := (flatten2DEquiv 2 2 2).surjective k
        fin_cases c₁ <;> fin_cases c₂ <;> fin_cases cb <;> simp [r₀, r₁, r₂, hrow, H0]
      rw [hw0, hw1, hw2, hdot, hx, hz]; simp [Complex.I_sq]
    rw [← LinearMap.comp_assoc, h01, LinearMap.neg_comp, pauliOp_def, pauliE_comp_self]
  have hneg : -LinearMap.id ∈ generatedGroup (fun i ↦ pauliOp (M i)) := by
    rw [← hprod]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨r₀, rfl⟩)
      (Submonoid.mul_mem _ (Submonoid.subset_closure ⟨r₁, rfl⟩)
        (Submonoid.subset_closure ⟨r₂, rfl⟩))
  have hnotS : ¬IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) :=
    fun hS ↦ hS.neg_id_notMem hneg
  have hbot : stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i))) = ⊥ := by
    rw [eq_bot_iff]; intro ψ hψ
    have h1 : -ψ = ψ := hψ (-LinearMap.id) hneg
    have h2 : (2 : ℂ) • ψ = 0 := by
      rw [two_smul]; calc ψ + ψ = (-ψ) + ψ := by nth_rw 1 [← h1]
        _ = 0 := neg_add_cancel ψ
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ⟨hcond, hnotS, hbot⟩

/-- For every `d ≥ 2`, the `d × d` toric 2D-SC code is a CSS stabilizer code on `2 * d²` qubits. -/
theorem toric2DSC_isStabilizerGroup (d : ℕ) (hd : 2 ≤ d) :
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 1 d d toricComponents)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) := by
  have hcond : Satisfies2DSCCommConditions toricComponents :=
    (remark3_m1_m2_one_iff toricA toricB toricC toricD).mpr example4_toric_conditions
  refine (theorem1_twoDimSC_css (by omega) (by omega) toricComponents ?_ hcond).1
  intro a; fin_cases a
  · refine Or.inl fun i j k ↦ ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [toricComponents_def, toricA_def, toricB_def, toricC_def, toricD_def,
        PauliSymbol.isXType_iff]
  · refine Or.inr fun i j k ↦ ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [toricComponents_def, toricA_def, toricB_def, toricC_def, toricD_def,
        PauliSymbol.isZType_iff]

/-- Remark 4 (1D NTB boundary commutation and low-weight undetectable operators):
(1) if a 1D NTB check matrix `scMatrixNTB m L H` (`0 < L`) has pairwise commuting rows, then its
top and bottom component matrices `H 0` and `H m` must individually self-commute;
(2) any Pauli vector `v : Fin n → PauliSymbol` that commutes with each component `H 0, ..., H m`
embeds into block `0` as a vector on `Fin L × Fin n` of weight `pauliWeight v ≤ n` (independent
of `L`) that commutes with every row of `scMatrixNTB m L H`. -/
theorem remark4_ntb_low_weight {r n m L : ℕ} (hL : 0 < L)
    (H : Fin (m + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    (pauliBlockSymplectic (scMatrixNTB m L H) (scMatrixNTB m L H) = 0 →
      pauliMatrixSymplectic (H 0) (H 0) = 0 ∧
      pauliMatrixSymplectic (H (Fin.last m)) (H (Fin.last m)) = 0) ∧
    (∀ v : Fin n → PauliSymbol,
      (∀ i : Fin (m + 1), pauliMatrixSymplectic (H i) (Matrix.of fun (_ : Fin 1) ↦ v) = 0) →
      let c : Fin L × Fin n → PauliSymbol := fun p ↦ if (p.1 : ℕ) = 0 then v p.2 else .I
      pauliWeight c = pauliWeight v ∧ pauliWeight c ≤ n ∧
        pauliBlockSymplectic (scMatrixNTB m L H) (Matrix.of fun (_ : Fin 1) ↦ c) = 0) := by
  refine ⟨fun hntb ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩
  · ext a b
    have h0 := congrFun (congrFun hntb (⟨0, by omega⟩, a)) (⟨0, by omega⟩, b)
    simp only [pauliBlockSymplectic_apply, Matrix.zero_apply, Fintype.sum_prod_type] at h0
    rw [Finset.sum_eq_single ⟨0, hL⟩] at h0
    · simpa [scMatrixNTB_apply, pauliMatrixSymplectic_apply] using h0
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hj0 : ¬(j : ℕ) ≤ 0 := fun hle ↦ hj (Fin.ext (Nat.eq_zero_of_le_zero hle))
      simp [scMatrixNTB_apply, hj0]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · ext a b
    let i_last : Fin (L + m) := ⟨L - 1 + m, by omega⟩
    let j_last : Fin L := ⟨L - 1, by omega⟩
    have hlast := congrFun (congrFun hntb (i_last, a)) (i_last, b)
    simp only [pauliBlockSymplectic_apply, Matrix.zero_apply, Fintype.sum_prod_type] at hlast
    rw [Finset.sum_eq_single j_last] at hlast
    · have hle : (j_last : ℕ) ≤ (i_last : ℕ) := by simp [i_last, j_last]
      have hsub : (i_last : ℕ) - (j_last : ℕ) = m := by simp [i_last, j_last]
      simpa [scMatrixNTB_apply, hle, hsub, Fin.last, pauliMatrixSymplectic_apply] using hlast
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hjlt : (j : ℕ) < L - 1 := by
        have := j.isLt
        have hne : (j : ℕ) ≠ L - 1 := fun e ↦ hj (Fin.ext e)
        omega
      have hgt : ¬((i_last : ℕ) - (j : ℕ) ≤ m) := by simp [i_last]; omega
      by_cases hle : (j : ℕ) ≤ (i_last : ℕ) <;>
        simp [scMatrixNTB_apply, hle, hgt]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro c
    have hwt : pauliWeight c = pauliWeight v := by
      rw [pauliWeight_def, pauliWeight_def]
      refine Finset.card_bij (fun (p : Fin L × Fin n) _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        by_cases hp0 : (p.1 : ℕ) = 0
        · simp only [c, hp0, ↓reduceIte] at hp'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩
        · simp [c, hp0] at hp'
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' := (Finset.mem_filter.mp hp₁).2
        have hp₂' := (Finset.mem_filter.mp hp₂).2
        have h1 : (p₁.1 : ℕ) = 0 := by_contra fun h ↦ by simp [c, h] at hp₁'
        have h2 : (p₂.1 : ℕ) = 0 := by_contra fun h ↦ by simp [c, h] at hp₂'
        exact Prod.ext (Fin.ext (h1.trans h2.symm)) heq
      · intro k hk
        exact ⟨(⟨0, hL⟩, k),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [c] using (Finset.mem_filter.mp hk).2⟩,
          rfl⟩
    refine ⟨hwt, hwt.trans_le ((pauliWeight_le_card v).trans_eq (Fintype.card_fin n)), ?_⟩
    ext ⟨i, a⟩ j; fin_cases j
    simp only [pauliBlockSymplectic_apply, Matrix.zero_apply, Fintype.sum_prod_type,
      Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨0, hL⟩]
    · simp only [scMatrixNTB_apply, Nat.zero_le, ↓reduceIte, Nat.sub_zero, c]
      split_ifs with hi
      · have hvi := congrFun (congrFun (hv ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩) a) 0
        simpa [pauliMatrixSymplectic_apply] using hvi
      · simp [PauliSymbol.symplecticInner_def]
    · intro l _ hl
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hl0 : (l : ℕ) ≠ 0 := fun h ↦ hl (Fin.ext h)
      simp [c, hl0, PauliSymbol.symplecticInner_def]
    · intro hm; exact absurd (Finset.mem_univ _) hm

end Papers.arxiv_2305_00137
