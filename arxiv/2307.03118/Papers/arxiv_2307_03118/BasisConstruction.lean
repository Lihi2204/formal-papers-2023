module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagnik Chatterjee, Vyacheslav Kungurtsev,
   "Quantum Solutions to the Privacy vs. Utility Tradeoff", arXiv:2307.03118,
   https://arxiv.org/abs/2307.03118. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03118.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Basis-Encoded PRS Construction via Iterated PRUs and Global Pauli Operators

Formalization of Construction 3 and Equation `(1)`
of `arXiv:2307.03118` (*Quantum Solutions to the Privacy vs. Utility Tradeoff* by Sagnik Chatterjee
and Vyacheslav Kungurtsev; `main.tex:353-365`).

Using the canonical `PaperLib` multi-qubit Pauli group `InformationTheory.Coding.PauliOp (Fin n)`,
we lift every multi-qubit Pauli operator to a unitary equivalence on `QubitState n`, instantiate
the global Pauli operator alphabet $\mathcal{O} = \{I_n, X_n, Y_n, Z_n\}$, construct the iterated
unitary
$$V_{U, k, T} = U \mathcal{O}_{k_T} U \mathcal{O}_{k_{T-1}} \cdots \mathcal{O}_{k_1} U,$$
and prove unit-norm preservation and exact invariance of all unitarily invariant quantum
distinguishability measures $\mathbb{D}$ on basis-encoded states $\ket{\phi_x}$ and $\ket{x}$.

## Main definitions

* `Papers.arxiv_2307_03118.pauliLinearIsometryEquiv`: unitary linear isometry equivalence on
  `QubitState n` induced by any `InformationTheory.Coding.PauliOp (Fin n)`.
* `Papers.arxiv_2307_03118.globalPauliOp`, `Papers.arxiv_2307_03118.globalPauliUnitary`: the
  four global $n$-qubit Pauli operators $\mathcal{O} = \{I_n, X_n, Y_n, Z_n\}$ (`main.tex:353`).
* `Papers.arxiv_2307_03118.beprsUnitary`, `Papers.arxiv_2307_03118.beprsState`,
  `Papers.arxiv_2307_03118.beprsBasisState`: the iterated PRU--Pauli encryption operator and
  encrypted states $\ket{\mathrm{PRS}(x, k, T)}$ of Equation `(1)` and
  Construction 3.

## Main results

* `Papers.arxiv_2307_03118.globalPauliUnitary_involutive`: each $\mathcal{O}_a \in \mathcal{O}$
  is an involutive unitary operator.
* `Papers.arxiv_2307_03118.beprsState_zero`, `Papers.arxiv_2307_03118.beprsState_succ`:
  step-by-step recursion reproducing Equation `(1)`.
* `Papers.arxiv_2307_03118.beprs_preserves_distinguishability`,
  `Papers.arxiv_2307_03118.beprsBasis_preserves_distinguishability`: Construction 3 preserves
  every unitarily invariant quantum distinguishability measure $\mathbb{D}$.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2307_03118

/-! ### 1. Multi-qubit Pauli operators as unitary equivalences on `QubitState n` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma eq_add_iff_eq_add_zmod2 {n : ℕ} (u v x : Fin n → ZMod 2) :
    u = v + x ↔ v = u + x := by
  have hx : ∀ y : Fin n → ZMod 2, y + x + x = y := fun y ↦ by
    ext i
    simp [add_assoc, zmod2_add_self]
  constructor
  · rintro rfl; exact (hx v).symm
  · rintro rfl; exact (hx u).symm

private lemma pauliOp_toLin_apply {n : ℕ} (P : PauliOp (Fin n)) (ψ : QubitState n)
    (u : Fin n → ZMod 2) :
    (P.toLin ψ).ofLp u =
      ((Complex.I ^ P.phase.val) * ∏ q : Fin n, (-1 : ℂ) ^ (P.zVec q * (u + P.xVec) q).val) *
        ψ.ofLp (u + P.xVec) := by
  rw [PauliOp.toLin_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  change ∑ v : Fin n → ZMod 2, P.toMatrix u v * ψ.ofLp v = _
  rw [Finset.sum_eq_single (u + P.xVec)]
  · have hu : u = u + P.xVec + P.xVec := (eq_add_iff_eq_add_zmod2 u (u + P.xVec) P.xVec).mpr rfl
    simp [PauliOp.toMatrix_apply, ← hu]
  · intro v _ hv
    have huv : u ≠ v + P.xVec := fun h ↦ hv ((eq_add_iff_eq_add_zmod2 u v P.xVec).mp h)
    simp [PauliOp.toMatrix_apply, huv]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma norm_pauliOp_toLin {n : ℕ} (P : PauliOp (Fin n)) (ψ : QubitState n) :
    ‖P.toLin ψ‖ = ‖ψ‖ := by
  have hsq : ‖P.toLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ u : Fin n → ZMod 2, ‖(P.toLin ψ).ofLp u‖ ^ 2 = ‖ψ.ofLp (u + P.xVec)‖ ^ 2 := by
      intro u
      rw [pauliOp_toLin_apply, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
        norm_prod]
      have hprod : (∏ q : Fin n, ‖(-1 : ℂ) ^ (P.zVec q * (u + P.xVec) q).val‖) = 1 :=
        Finset.prod_eq_one fun q _ ↦ by rw [norm_pow, norm_neg, norm_one, one_pow]
      rw [hprod, one_mul]
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.addRight P.xVec) (fun v ↦ ‖ψ.ofLp v‖ ^ 2)
  nlinarith [norm_nonneg (P.toLin ψ), norm_nonneg ψ]

/-- Unitary linear isometry equivalence on `QubitState n` induced by any multi-qubit Pauli
operator `P : InformationTheory.Coding.PauliOp (Fin n)`. -/
def pauliLinearIsometryEquiv {n : ℕ} (P : PauliOp (Fin n)) : QubitState n ≃ₗᵢ[ℂ] QubitState n where
  toFun := P.toLin
  invFun := P⁻¹.toLin
  left_inv ψ := by
    have h := congrFun (congrArg DFunLike.coe (PauliOp.toLin_mul P⁻¹ P)) ψ
    simpa [LinearMap.comp_apply, inv_mul_cancel, PauliOp.toLin_one] using h.symm
  right_inv ψ := by
    have h := congrFun (congrArg DFunLike.coe (PauliOp.toLin_mul P P⁻¹)) ψ
    simpa [LinearMap.comp_apply, mul_inv_cancel, PauliOp.toLin_one] using h.symm
  map_add' := P.toLin.map_add
  map_smul' := P.toLin.map_smul
  norm_map' := norm_pauliOp_toLin P

@[simp]
theorem pauliLinearIsometryEquiv_apply {n : ℕ} (P : PauliOp (Fin n)) (ψ : QubitState n) :
    pauliLinearIsometryEquiv P ψ = P.toLin ψ := by rfl

theorem pauliLinearIsometryEquiv_mul {n : ℕ} (P Q : PauliOp (Fin n)) (ψ : QubitState n) :
    pauliLinearIsometryEquiv (P * Q) ψ =
      pauliLinearIsometryEquiv P (pauliLinearIsometryEquiv Q ψ) := by
  simp only [pauliLinearIsometryEquiv_apply, PauliOp.toLin_mul, LinearMap.comp_apply]

theorem pauliLinearIsometryEquiv_one {n : ℕ} (ψ : QubitState n) :
    pauliLinearIsometryEquiv (1 : PauliOp (Fin n)) ψ = ψ := by
  simp only [pauliLinearIsometryEquiv_apply, PauliOp.toLin_one, LinearMap.id_apply]

/-! ### 2. Global Pauli operator alphabet $\mathcal{O} = \{I_n, X_n, Y_n, Z_n\}$ -/

/-- The four global $n$-qubit Pauli operators $\mathcal{O} = \{I_n, X_n, Y_n, Z_n\}$ indexed by
`Fin 4` (`main.tex:353`):
* `0 ↦ I_n = 1`
* `1 ↦ X_n = X^{\otimes n}`
* `2 ↦ Y_n = Y^{\otimes n}`
* `3 ↦ Z_n = Z^{\otimes n}`. -/
def globalPauliOp (n : ℕ) : Fin 4 → PauliOp (Fin n)
  | 0 => 1
  | 1 => PauliOp.pauliX (fun _ ↦ 1)
  | 2 => PauliOp.ofLocalFactors 0 (fun _ ↦ (1, 1))
  | 3 => PauliOp.pauliZ (fun _ ↦ 1)

/-- Every global $n$-qubit Pauli operator $\mathcal{O}_a \in \{I_n, X_n, Y_n, Z_n\}$ squares to
the identity. -/
@[simp]
theorem globalPauliOp_mul_self (n : ℕ) (a : Fin 4) :
    globalPauliOp n a * globalPauliOp n a = 1 := by
  have h11 : (fun _ : Fin n ↦ (1 : ZMod 2)) + (fun _ : Fin n ↦ (1 : ZMod 2)) = 0 := by
    ext i
    exact zmod2_add_self 1
  fin_cases a
  · exact one_mul 1
  · change PauliOp.pauliX (fun _ ↦ 1) * PauliOp.pauliX (fun _ ↦ 1) = 1
    rw [PauliOp.pauliX_mul_pauliX, h11, PauliOp.pauliX_zero]
  · exact PauliOp.ofLocalFactors_zero_mul_self _
  · change PauliOp.pauliZ (fun _ ↦ 1) * PauliOp.pauliZ (fun _ ↦ 1) = 1
    rw [PauliOp.pauliZ_mul_pauliZ, h11, PauliOp.pauliZ_zero]

/-- Explicit identification of the `0`-th global Pauli operator as $I_n = 1$. -/
@[simp]
theorem globalPauliOp_zero (n : ℕ) : globalPauliOp n 0 = 1 := by rfl

/-- Explicit identification of the `1`-st global Pauli operator as $X^{\otimes n}$. -/
theorem globalPauliOp_one (n : ℕ) : globalPauliOp n 1 = PauliOp.pauliX (fun _ ↦ 1) := by rfl

/-- Explicit identification of the `3`-rd global Pauli operator as $Z^{\otimes n}$. -/
theorem globalPauliOp_three (n : ℕ) : globalPauliOp n 3 = PauliOp.pauliZ (fun _ ↦ 1) := by rfl

/-- Unitary action of the global Pauli operator $\mathcal{O}_a \in \{I_n, X_n, Y_n, Z_n\}$ on
`QubitState n`. -/
def globalPauliUnitary (n : ℕ) (a : Fin 4) : QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  pauliLinearIsometryEquiv (globalPauliOp n a)

/-- Each global Pauli unitary $\mathcal{O}_a$ is an involution: $\mathcal{O}_a^2 = I$. -/
@[simp]
theorem globalPauliUnitary_involutive (n : ℕ) (a : Fin 4) (ψ : QubitState n) :
    globalPauliUnitary n a (globalPauliUnitary n a ψ) = ψ := by
  rw [globalPauliUnitary, ← pauliLinearIsometryEquiv_mul, globalPauliOp_mul_self,
    pauliLinearIsometryEquiv_one]

/-- The `0`-th global Pauli unitary $\mathcal{O}_0 = I_n$ acts as the identity. -/
@[simp]
theorem globalPauliUnitary_zero (n : ℕ) (ψ : QubitState n) :
    globalPauliUnitary n 0 ψ = ψ := by
  rw [globalPauliUnitary, globalPauliOp_zero, pauliLinearIsometryEquiv_one]

/-! ### 3. Construction 3 (`cons:BEPRS`) and Equation `(1)` (`basiseqn`) -/

/-- The iterated PRU--Pauli unitary operator
$V_{U, k, T} = U \mathcal{O}_{k_T} U \mathcal{O}_{k_{T-1}} \cdots \mathcal{O}_{k_1} U$
associated with a base unitary $U$ and key schedule $k = (k_1, \dots, k_T) \in [4]^T$
(`main.tex:354-356`). -/
def beprsUnitary {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) :
    (T : ℕ) → (Fin T → Fin 4) → (QubitState n ≃ₗᵢ[ℂ] QubitState n)
  | 0, _ => U
  | T + 1, k =>
      (beprsUnitary U T (Fin.init k)).trans
        ((globalPauliUnitary n (k (Fin.last T))).trans U)

/-- **Construction 3** (`\label{cons:BEPRS}`, Eq. `(1)` `\label{basiseqn}`, `main.tex:354-365`):
the encrypted state $\ket{\mathrm{PRS}(x, k, T)} = V_{U, k, T} \ket{\phi_x}$ obtained from an
initial state $\ket{\phi_x}$. -/
def beprsState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ} (k : Fin T → Fin 4)
    (φ : QubitState n) : QubitState n :=
  beprsUnitary U T k φ

/-- Basis-encoded specialization of Construction 3 applying $V_{U, k, T}$ to the computational
basis state $\ket{x}$ (`main.tex:360`). -/
def beprsBasisState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ} (k : Fin T → Fin 4)
    (x : Fin n → ZMod 2) : QubitState n :=
  beprsState U k (ket x)

/-- Representation of `beprsBasisState` via the unitary `beprsUnitary U T k` applied to `ket x`. -/
theorem beprsBasisState_eq {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ}
    (k : Fin T → Fin 4) (x : Fin n → ZMod 2) :
    beprsBasisState U k x = beprsUnitary U T k (ket x) := by rfl

/-- Base case ($T = 0$) of Equation `(1)`:
$V_{U, \varnothing, 0} \ket{\phi} = U \ket{\phi}$. -/
@[simp]
theorem beprsState_zero {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (k : Fin 0 → Fin 4)
    (φ : QubitState n) :
    beprsState U k φ = U φ := by rfl

/-- Inductive step of Equation `(1)`:
$\ket{\mathrm{PRS}(\phi, k, T+1)} =
  U \mathcal{O}_{k_{T+1}} \ket{\mathrm{PRS}(\phi, k|_{1..T}, T)}$. -/
@[simp]
theorem beprsState_succ {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ}
    (k : Fin (T + 1) → Fin 4) (φ : QubitState n) :
    beprsState U k φ = U (globalPauliUnitary n (k (Fin.last T)) (beprsState U (Fin.init k) φ)) := by
  rfl

/-- Construction 3 maps every normalized quantum state to a normalized quantum state. -/
theorem isQuantumState_beprsState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ}
    (k : Fin T → Fin 4) {φ : QubitState n} (hφ : IsQuantumState φ) :
    IsQuantumState (beprsState U k φ) :=
  isQuantumState_map_unitary (beprsUnitary U T k) hφ

/-- Every basis-encoded Construction 3 state $\ket{\mathrm{PRS}(x, k, T)}$ is a valid unit
quantum state. -/
theorem isQuantumState_beprsBasisState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ}
    (k : Fin T → Fin 4) (x : Fin n → ZMod 2) :
    IsQuantumState (beprsBasisState U k x) :=
  isQuantumState_beprsState U k (isQuantumState_ket x)

/-- Construction 3 preserves the Hilbert inner product of any pair of input states. -/
theorem inner_beprsState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ}
    (k : Fin T → Fin 4) (φ φ' : QubitState n) :
    ⟪beprsState U k φ, beprsState U k φ'⟫_ℂ = ⟪φ, φ'⟫_ℂ :=
  unitary_inner_eq (beprsUnitary U T k) φ φ'

/-- Construction 3 preserves pure-state fidelity for arbitrary input states. -/
theorem pureFidelity_beprsState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ}
    (k : Fin T → Fin 4) (φ φ' : QubitState n) :
    pureFidelity (beprsState U k φ) (beprsState U k φ') = pureFidelity φ φ' :=
  pureFidelity_unitary (beprsUnitary U T k) φ φ'

/-- Construction 3 preserves pure-state fidelity on computational-basis encodings. -/
theorem pureFidelity_beprsBasisState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ}
    (k : Fin T → Fin 4) (x x' : Fin n → ZMod 2) :
    pureFidelity (beprsBasisState U k x) (beprsBasisState U k x') =
      pureFidelity (ket x) (ket x') :=
  pureFidelity_beprsState U k (ket x) (ket x')

/-- Construction 3 (`\label{cons:BEPRS}`, `main.tex:357-365`) preserves every unitarily invariant
quantum distinguishability measure $\mathbb{D}$ on arbitrary input states $(\ket{\phi_x},
  \ket{\phi_{x'}})$. -/
theorem beprs_preserves_distinguishability {n : ℕ} {α : Type*}
    {D : QubitState n → QubitState n → α}
    (hD : IsUnitarilyInvariantDistinguishability D)
    (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ} (k : Fin T → Fin 4)
    (φ φ' : QubitState n) :
    D (beprsState U k φ) (beprsState U k φ') = D φ φ' :=
  unitary_preserves_distinguishability hD (beprsUnitary U T k) φ φ'

/-- Construction 3 preserves every unitarily invariant quantum
distinguishability measure $\mathbb{D}$ on computational-basis encodings $(\ket{x}, \ket{x'})$. -/
theorem beprsBasis_preserves_distinguishability {n : ℕ} {α : Type*}
    {D : QubitState n → QubitState n → α}
    (hD : IsUnitarilyInvariantDistinguishability D)
    (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) {T : ℕ} (k : Fin T → Fin 4)
    (x x' : Fin n → ZMod 2) :
    D (beprsBasisState U k x) (beprsBasisState U k x') = D (ket x) (ket x') :=
  beprs_preserves_distinguishability hD U k (ket x) (ket x')

end Papers.arxiv_2307_03118
