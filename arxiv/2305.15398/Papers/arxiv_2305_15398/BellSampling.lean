module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Leone, Salvatore F. E. Oliviero,
   Alioscia Hamma, "Learning t-doped stabilizer states", arXiv:2305.15398,
   https://arxiv.org/abs/2305.15398, DOI: https://doi.org/10.22331/q-2024-05-27-1361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15398.FiniteResolution
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bell Sampling, Conjugate Circuits, and Stabilizer Sampling from $\widetilde{\Xi}_{\psi_t}$

This module formalizes Section 4, Section 5 (up to Eq. (338)), Appendix A.2, and Appendix D of
Leone, Oliviero, and Hamma, *Learning $t$-doped stabilizer states* (`arXiv:2305.15398`):
- Complex-conjugate states `conjState`, conjugate Clifford+$T$ circuits ($T^* = T S^*$, Section 4,
  L310), and `IsTDopedState.conj`,
- The $2n$-qubit Bell basis `bellState` built over `Cslib.Quantum.maxEntangled` and
  `Cslib.Quantum.prodState`, together with the transpose identity
  $(O \otimes I)|\mathbb{I}\rangle = (I \otimes O^T)|\mathbb{I}\rangle$ (Appendix A.2, L401),
- Bell sampling probabilities on $|\psi^* \otimes \psi\rangle$ and $|\psi \otimes \psi^*\rangle$
  recovering $\Xi_\psi$ (Section 4, Eq. (306); Appendix A.2, Eqs. (396)–(400)), and on
  $|\psi \otimes \psi\rangle$ recovering $\widetilde{\Xi}_\psi$ (Section 5, Eq. (320)),
- Generalized **Lemma 1** (`exists_pauli_inner_ge`, Appendix D, L539–552) and its verbatim
  specialization `exists_pauli_inner_conj_ge`,
- Existence of a $Z$-only Pauli operator $P_\psi$ satisfying $P_\psi g P_\psi = g^*$ for all
  $g \in G_\psi$ and $P_\psi \Pi_\psi P_\psi = \Pi_\psi^*$ (Section 5, Eq. (328); Appendix A.2,
  L405; Appendix D, Eqs. (559), (564), (568)),
- Repaired diagonalizer factorization of $|\psi_t^{*\prime}\rangle$ (Section 5, L332; Appendix D,
  Eqs. (572), (576)), together with concrete counterexamples to the un-repaired Eq. (572) prefactor
  and un-repaired Eq. (332)/(576) diagonalizer identity,
- Coset invariance of $\widetilde{\Xi}_\psi$, exact conditional uniformity of $P + P'$ on $G_\psi$,
  Eq. (589) ($\ge 8^{-t}$), and **Eq. (338) / Eq. (555)**:
  $\Pr_{P, P' \sim \widetilde{\Xi}_{\psi_t}}(P + P' \in G_{\psi_t}) \ge 2^{-6t}$.
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder Kronecker

/-! ### Complex-conjugate states and conjugate Clifford+$T$ circuits (Section 4, L310) -/

/-- Entrywise complex conjugate $|\psi^*\rangle$ of an $n$-qubit state $|\psi\rangle$ in the
computational basis. -/
noncomputable def conjState {n : ℕ} (ψ : Qubits n) : Qubits n :=
  WithLp.toLp 2 fun x ↦ star (ψ.ofLp x)

theorem conjState_apply {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    (conjState ψ).ofLp x = star (ψ.ofLp x) := by
  unfold conjState; rfl

@[simp] theorem conjState_conjState {n : ℕ} (ψ : Qubits n) :
    conjState (conjState ψ) = ψ := by
  apply WithLp.ofLp_injective 2; ext x; simp [conjState_apply]

@[simp] theorem norm_conjState {n : ℕ} (ψ : Qubits n) : ‖conjState ψ‖ = ‖ψ‖ := by
  have hsq : ‖conjState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [conjState_apply]
  nlinarith [norm_nonneg (conjState ψ), norm_nonneg ψ]

theorem conjState_ket_zero (n : ℕ) :
    conjState (ket (0 : Fin n → Bool)) = ket (0 : Fin n → Bool) := by
  apply WithLp.ofLp_injective 2; ext x
  rw [conjState_apply, ket_apply]
  split_ifs <;> simp

theorem conjState_unitaryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    conjState (unitaryEquiv U ψ) = unitaryEquiv (conjUnitary U) (conjState ψ) := by
  apply WithLp.ofLp_injective 2; ext x
  simp only [conjState_apply, unitaryEquiv_apply, mulVec, dotProduct, star_sum, star_mul',
    conjUnitary_apply]

/-- Entrywise complex conjugation of `placedPhaseT q` satisfies $T_q^* = T_q S_q^*$
(Section 4, L310). -/
theorem conjUnitary_placedPhaseT {n : ℕ} (q : Fin n) :
    conjUnitary (placedPhaseT q) = placedPhaseT q * (placedPhaseS q).1⁻¹ := by
  rw [← placedPhaseT_inv_eq]
  apply Subtype.ext
  ext y x
  have hinv : (((placedPhaseT q)⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) =
      (placedPhaseT q).valᴴ := by simp [star_eq_conjTranspose]
  change ((conjUnitary (placedPhaseT q) : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x = _
  rw [hinv, Matrix.conjTranspose_apply, conjUnitary_apply, placedPhaseT_apply, placedPhaseT_apply]
  by_cases hyx : y = x
  · subst hyx; cases y q <;> simp
  · simp [hyx, Ne.symm hyx]

/-- Entrywise complex conjugation preserves $t$-doped Clifford+$T$ unitaries (Section 4, L310). -/
theorem IsTDopedUnitary.conj {n t : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsTDopedUnitary t U) : IsTDopedUnitary t (conjUnitary U) := by
  have hmul : ∀ A B : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      conjUnitary (A * B) = conjUnitary A * conjUnitary B := fun A B ↦ by
    apply Subtype.ext
    ext y z
    rw [conjUnitary_apply]
    change star ((A.val * B.val) y z) = ((conjUnitary A).val * (conjUnitary B).val) y z
    simp only [Matrix.mul_apply, star_sum, star_mul', conjUnitary_apply]
  induction hU with
  | clifford C =>
      exact .clifford ⟨conjUnitary C.1, conjUnitary_mem_cliffordGroup C.2⟩
  | mul_clifford C _ ih =>
      rw [hmul]
      exact .mul_clifford ⟨conjUnitary C.1, conjUnitary_mem_cliffordGroup C.2⟩ ih
  | mul_phaseT q _ ih =>
      rw [hmul, conjUnitary_placedPhaseT, mul_assoc]
      exact .mul_phaseT q (.mul_clifford (placedPhaseS q)⁻¹ ih)

/-- Complex conjugation preserves $t$-doped stabilizer states (Section 4, L310). -/
theorem IsTDopedState.conj {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ) :
    IsTDopedState t (conjState ψ) := by
  obtain ⟨U, hU, rfl⟩ := hψ
  refine ⟨conjUnitary U, hU.conj, ?_⟩
  rw [conjState_unitaryEquiv, conjState_ket_zero]

/-- Pauli expectation value on the complex-conjugate state:
$\mathrm{tr}(P \psi^*) = (-1)^{y(P)} \mathrm{tr}(P \psi)$. -/
theorem pauliExpect_conjState {n : ℕ} (ψ : Qubits n) (p : PauliLabel n) :
    pauliExpect (conjState ψ) p = ((-1 : ℝ) ^ yCount p) * pauliExpect ψ p := by
  have htr : (pauliMat p * pureState (conjState ψ)).trace =
      (((-1 : ℝ) ^ yCount p : ℝ) : ℂ) * (pauliMat p * pureState ψ).trace := by
    have hstar : (pauliMat p * pureState (conjState ψ)).trace =
        starRingEnd ℂ ((pauliMat p).map (starRingEnd ℂ) * pureState ψ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
        conjState_apply, map_sum, map_mul, Matrix.map_apply, Complex.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hstar, pauliMat_conj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, map_mul,
      trace_pauliMat_mul_pureState, Complex.conj_ofReal]
    have hpow : starRingEnd ℂ ((-1 : ℂ) ^ yCount p) = (((-1 : ℝ) ^ yCount p : ℝ) : ℂ) := by
      rw [map_pow, map_neg, map_one]; push_cast; rfl
    rw [hpow]
  rw [trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState] at htr
  exact_mod_cast htr

/-! ### Bell Basis and Bell Sampling Distributions (Eq. (306), Eq. (320), Appendix A.2) -/

/-- The $2n$-qubit Bell basis state $|P\rangle = (I \otimes P) |\mathbb{I}\rangle$ for
$P \in \mathbb{P}_n$ (Section 4, L304; Appendix A.2, L395). -/
noncomputable def bellState {n : ℕ} (p : PauliLabel n) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2 (((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ pauliMat p) *ᵥ
    (maxEntangled (Fin n → Bool)).ofLp)

theorem bellState_apply {n : ℕ} (p : PauliLabel n) (x y : Fin n → Bool) :
    (bellState p).ofLp (x, y) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * pauliMat p y x := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  simp only [bellState, WithLp.ofLp_toLp, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, maxEntangled_apply_self,
        hcard, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    · intro b _ hb
      rw [maxEntangled_apply_of_ne (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Transpose identity for the maximally entangled state (Appendix A.2, L401):
$(O \otimes I)|\mathbb{I}\rangle = (I \otimes O^T)|\mathbb{I}\rangle$. -/
theorem kronecker_one_mulVec_maxEntangled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℂ) :
    (O ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp =
      ((1 : Matrix ι ι ℂ) ⊗ₖ Oᵀ) *ᵥ (maxEntangled ι).ofLp := by
  ext ⟨x, y⟩
  have hL : ((O ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) (x, y) =
      O x y * (maxEntangled ι).ofLp (y, y) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single y]
      · simp [Matrix.kroneckerMap_apply]
      · intro b _ hb; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hby : b = y
      · subst hby; rw [maxEntangled_apply_of_ne ha, mul_zero]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hby)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (((1 : Matrix ι ι ℂ) ⊗ₖ Oᵀ) *ᵥ (maxEntangled ι).ofLp) (x, y) =
      O x y * (maxEntangled ι).ofLp (x, x) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · simp [Matrix.kroneckerMap_apply, Matrix.transpose_apply]
      · intro b _ hb; rw [maxEntangled_apply_of_ne (Ne.symm hb), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, maxEntangled_apply_self, maxEntangled_apply_self]

/-- The Bell states $\{|P\rangle\}_{P \in \mathbb{P}_n}$ form an orthonormal basis of
$\mathbb{C}^{2^n} \otimes \mathbb{C}^{2^n}$. -/
theorem orthonormal_bellState (n : ℕ) : Orthonormal ℂ (@bellState n) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  have hc : star ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
      ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) = (2 ^ n : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
    push_cast; rfl
  have hrew : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      star ((bellState p).ofLp (x, y)) * (bellState q).ofLp (x, y) =
      (2 ^ n : ℂ)⁻¹ * (pauliMat p * pauliMat q).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [bellState_apply, bellState_apply, star_mul']
    have hH : star (pauliMat p y x) = pauliMat p x y := by
      have := congrFun (congrFun (conjTranspose_pauliMat p) x) y
      simpa [Matrix.conjTranspose_apply] using this
    rw [hH]
    calc _ = (star ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
            ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ))) *
            (pauliMat p x y * pauliMat q y x) := by ring
      _ = (2 ^ n : ℂ)⁻¹ * (pauliMat p x y * pauliMat q y x) := by rw [hc]
  simp_rw [Pi.star_apply, mul_comm ((bellState q).ofLp _)]
  rw [hrew, trace_pauliMat_mul]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  · simp [hpq]

/-- Inner product of a Bell state $|P\rangle$ with any product state $|\varphi \otimes \psi\rangle$:
$\langle P | (\varphi \otimes \psi) \rangle = 2^{-n/2} \langle \varphi^* | P | \psi \rangle$. -/
theorem inner_bellState_prodState {n : ℕ} (p : PauliLabel n) (φ ψ : Qubits n) :
    inner ℂ (bellState p) (prodState φ ψ) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
        inner ℂ (conjState φ)
          (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ψ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.star_apply, bellState_apply, prodState_apply, conjState_apply, star_star,
    unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hH : star (pauliMat p y x) = pauliMat p x y := by
    have := congrFun (congrFun (conjTranspose_pauliMat p) x) y
    simpa [Matrix.conjTranspose_apply] using this
  rw [star_mul', hH, Complex.star_def, Complex.conj_ofReal]
  ring

/-- **Section 4 Eq. (306) & Appendix A.2 Eqs. (396)–(400)**:
measuring $|\psi^* \otimes \psi\rangle$ (or $|\psi \otimes \psi^*\rangle$) in the Bell basis
yields outcome $P$ with exact probability $\Xi_\psi(P) = \mathrm{tr}(P\psi)^2 / 2^n$. -/
theorem bellSample_conj_prod_eq_charDist {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    ‖inner ℂ (bellState p) (prodState (conjState ψ) ψ)‖ ^ 2 = (charDist ψ hψ p).toReal ∧
    ‖inner ℂ (bellState p) (prodState ψ (conjState ψ))‖ ^ 2 = (charDist ψ hψ p).toReal := by
  have hc : ‖(((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  have h1 : ‖inner ℂ (bellState p) (prodState (conjState ψ) ψ)‖ ^ 2 = (charDist ψ hψ p).toReal := by
    rw [inner_bellState_prodState, conjState_conjState, norm_mul, mul_pow, hc,
      ← trace_pauliMat_mul_pureState_eq_inner, trace_pauliMat_mul_pureState, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, charDist_toReal, div_eq_inv_mul]
  have h2 : ‖inner ℂ (bellState p) (prodState ψ (conjState ψ))‖ ^ 2 = (charDist ψ hψ p).toReal := by
    rw [inner_bellState_prodState, norm_mul, mul_pow, hc, ← trace_pauliMat_mul_pureState_eq_inner,
      trace_pauliMat_mul_pureState, pauliExpect_conjState, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, sq_abs, charDist_toReal,
      div_eq_inv_mul]
  exact ⟨h1, h2⟩

/-- **Appendix D, Lemma 1 (generalized to any two unit states)** (L539–552):
for any two unit $q$-qubit states $|\omega\rangle, |\omega'\rangle$,
$\sum_{P \in \mathbb{P}_q} |\langle \omega | P | \omega' \rangle|^2 = 2^q$. -/
theorem sum_sq_norm_inner_pauliMat {q : ℕ} {ω ω' : Qubits q} (hω : ‖ω‖ = 1) (hω' : ‖ω'‖ = 1) :
    ∑ p : PauliLabel q,
      ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ^ 2 =
      (2 : ℝ) ^ q := by
  have hterm : ∀ p : PauliLabel q,
      ((‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ^ 2 : ℝ) : ℂ) =
      (pureState ω * (pauliMat p * pureState ω' * pauliMat p)).trace := by
    intro p
    have hinner : inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω') =
        ∑ x : Fin q → Bool, ∑ y : Fin q → Bool,
          star (ω.ofLp x) * pauliMat p x y * ω'.ofLp y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Pi.star_apply, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hconj_inner : star (inner ℂ ω (unitaryEquiv ⟨pauliMat p,
      pauliMat_mem_unitaryGroup p⟩ ω')) =
        ∑ a : Fin q → Bool, ∑ b : Fin q → Bool,
          star (ω'.ofLp a) * pauliMat p a b * ω.ofLp b := by
      rw [hinner, star_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hH : star (pauliMat p a b) = pauliMat p b a := by
        have := congrFun (congrFun (conjTranspose_pauliMat p) b) a
        simpa [Matrix.conjTranspose_apply] using this
      simp only [star_mul', star_star, hH]
      ring
    have hnsq : ((‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ^ 2 : ℝ) :
        ℂ) = inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω') *
          star (inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnsq, hconj_inner, hinner]
    have hL : (∑ x : Fin q → Bool, ∑ y : Fin q → Bool,
          star (ω.ofLp x) * pauliMat p x y * ω'.ofLp y) *
        (∑ a : Fin q → Bool, ∑ b : Fin q → Bool,
          star (ω'.ofLp a) * pauliMat p a b * ω.ofLp b) =
        ∑ i : Fin q → Bool, ∑ j : Fin q → Bool, ∑ k : Fin q → Bool, ∑ l : Fin q → Bool,
          ω.ofLp i * star (ω.ofLp j) * pauliMat p j l * ω'.ofLp l *
            star (ω'.ofLp k) * pauliMat p k i := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun a b ↦ star (ω'.ofLp a) * pauliMat p a b * ω.ofLp b)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hL]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hC : ((∑ p : PauliLabel q,
      ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ^ 2 : ℝ) : ℂ) =
      ((2 : ℝ) ^ q : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hterm]
    rw [← Matrix.trace_sum, ← Finset.mul_sum, sum_pauliMat_twirl, trace_pureState, hω', one_pow,
      Complex.ofReal_one, mul_one, Matrix.mul_smul, mul_one, Matrix.trace_smul, trace_pureState,
      hω, one_pow, Complex.ofReal_one, smul_eq_mul, mul_one]
    norm_cast
  exact_mod_cast hC

/-- **Generalized Lemma 1 (Appendix D, L539–552)**:
for any two unit $q$-qubit states $|\omega\rangle, |\omega'\rangle$, there exists
$\bar{P} \in \mathbb{P}_q$ with
$|\langle \omega | \bar{P} | \omega' \rangle| \ge 2^{-q/2} \ge 2^{-q}$. -/
theorem exists_pauli_inner_ge {q : ℕ} {ω ω' : Qubits q} (hω : ‖ω‖ = 1) (hω' : ‖ω'‖ = 1) :
    ∃ p : PauliLabel q,
      (Real.sqrt ((2 : ℝ) ^ q))⁻¹ ≤
        ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ∧
      ((2 : ℝ) ^ q)⁻¹ ≤
        ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ := by
  have hsum := sum_sq_norm_inner_pauliMat hω hω'
  have hex : ∃ p : PauliLabel q,
      ((2 : ℝ) ^ q)⁻¹ ≤
        ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hlt : ∑ p : PauliLabel q,
        ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ^ 2 <
        ∑ _p : PauliLabel q, ((2 : ℝ) ^ q)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ ↦ hall p)
    rw [Finset.sum_const, Finset.card_univ, card_pauliLabel, nsmul_eq_mul] at hlt
    have h4 : ((4 ^ q : ℕ) : ℝ) * ((2 : ℝ) ^ q)⁻¹ = (2 : ℝ) ^ q := by
      have h42 : ((4 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q * (2 : ℝ) ^ q := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
      rw [h42, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    linarith
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, ?_, ?_⟩
  · have hsq : ((Real.sqrt ((2 : ℝ) ^ q))⁻¹) ^ 2 ≤
        ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ^ 2 := by
      rwa [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q)]
    nlinarith [norm_nonneg (inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')),
      inv_nonneg.mpr (Real.sqrt_nonneg ((2 : ℝ) ^ q))]
  · have hle : ((2 : ℝ) ^ q)⁻¹ ≤ (Real.sqrt ((2 : ℝ) ^ q))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      have : Real.sqrt ((2 : ℝ) ^ q) ^ 2 ≤ ((2 : ℝ) ^ q) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ q)]
    have hsq : ((Real.sqrt ((2 : ℝ) ^ q))⁻¹) ^ 2 ≤
        ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ ^ 2 := by
      rwa [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q)]
    have hsqrt_le : (Real.sqrt ((2 : ℝ) ^ q))⁻¹ ≤
        ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ω')‖ := by
      nlinarith [norm_nonneg (inner ℂ ω (unitaryEquiv ⟨pauliMat p,
        pauliMat_mem_unitaryGroup p⟩ ω')),
        inv_nonneg.mpr (Real.sqrt_nonneg ((2 : ℝ) ^ q))]
    exact hle.trans hsqrt_le

/-- **Appendix D, Lemma 1 (verbatim, L540)**:
for any unit $q$-qubit state $|\omega\rangle$, there exists $\bar{P} \in \mathbb{P}_q$ such that
$|\langle \omega | \bar{P} | \omega^* \rangle| \ge 2^{-q}$. -/
theorem exists_pauli_inner_conj_ge {q : ℕ} {ω : Qubits q} (hω : ‖ω‖ = 1) :
    ∃ p : PauliLabel q,
      ((2 : ℝ) ^ q)⁻¹ ≤
        ‖inner ℂ ω (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (conjState ω))‖ := by
  obtain ⟨p, _, hp⟩ := exists_pauli_inner_ge hω (by rw [norm_conjState, hω])
  exact ⟨p, hp⟩

/-- The Bell-sampling distribution on two identical copies $|\psi \otimes \psi\rangle$
(Section 5, Eq. (320)): $\widetilde{\Xi}_\psi(P) = |\langle \psi | P | \psi^* \rangle|^2 / 2^n$. -/
noncomputable def tildeCharDist {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : PMF (PauliLabel n) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal
      (‖inner ℂ ψ (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (conjState ψ))‖ ^ 2 /
        (2 : ℝ) ^ n)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.sum_div,
      sum_sq_norm_inner_pauliMat hψ (by rw [norm_conjState, hψ]), div_self (by positivity),
      ENNReal.ofReal_one]

theorem tildeCharDist_apply {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    tildeCharDist ψ hψ p = ENNReal.ofReal
      (‖inner ℂ ψ (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (conjState ψ))‖ ^ 2 /
        (2 : ℝ) ^ n) := by
  unfold tildeCharDist; rfl

theorem tildeCharDist_toReal {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    (tildeCharDist ψ hψ p).toReal =
      ‖inner ℂ ψ (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (conjState ψ))‖ ^ 2 /
        (2 : ℝ) ^ n := by
  rw [tildeCharDist_apply, ENNReal.toReal_ofReal (by positivity)]

/-- **Section 5, Eq. (320) & Appendix A.2 (L401)**:
measuring $|\psi \otimes \psi\rangle$ in the Bell basis returns outcome $P$ with exact
probability $\widetilde{\Xi}_\psi(P) = |\langle \psi | P | \psi^* \rangle|^2 / 2^n$. -/
theorem bellSample_self_prod_eq_tildeCharDist {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (p : PauliLabel n) :
    ‖inner ℂ (bellState p) (prodState ψ ψ)‖ ^ 2 = (tildeCharDist ψ hψ p).toReal := by
  have hc : ‖(((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  have hnorm_eq : ‖inner ℂ (conjState ψ)
        (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ψ)‖ =
      ‖inner ℂ ψ (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (conjState ψ))‖ := by
    have hconj : star (inner ℂ ψ
          (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (conjState ψ))) =
        ((-1 : ℂ) ^ yCount p) * inner ℂ (conjState ψ)
          (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ψ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum, star_mul',
        Pi.star_apply, conjState_apply, star_star, unitaryEquiv_apply, mulVec, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hmc := congrFun (congrFun (pauliMat_conj p) x) y
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def] at hmc ⊢
      rw [hmc]
      ring
    have hn := congrArg norm hconj
    rw [norm_star, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hn
    exact hn.symm
  rw [inner_bellState_prodState, norm_mul, mul_pow, hc, hnorm_eq, tildeCharDist_toReal,
    div_eq_inv_mul]

/-! ### Conjugate Stabilizer Pauli $P_\psi$ (Eqs. (328), (559), (564), (568)) -/

/-- **Existence of $Z$-only conjugate stabilizer Pauli $P_\psi$**
(Section 5, Eq. (328); Appendix A.2, L405; Appendix D, Eqs. (564), (568)):
for any unit state $|\psi\rangle$, there exists a $Z$-only Pauli label $P_\psi = (0, b)$ such that
1. $P_\psi g P_\psi = g^*$ for all $g \in G_\psi$ (Eq. (564)),
2. $P_\psi \Pi_\psi P_\psi = \Pi_\psi^*$ (Eq. (328) / Eq. (568)),
3. $|\psi^{*\prime}\rangle := P_\psi |\psi^*\rangle$ has the exact same stabilizer expectations
   $\mathrm{tr}(g \psi^{*\prime}) = \mathrm{tr}(g \psi)$ for all $g \in G_\psi$, and hence
   $G_{\psi^{*\prime}} = G_\psi$ and $\Pi_{\psi^{*\prime}} = \Pi_\psi$. -/
theorem exists_conj_stabilizer_pauli {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    ∃ pZ : PauliLabel n,
      pZ.1 = 0 ∧
      (∀ g ∈ stabilizerGroup ψ hψ,
        pauliMat pZ * pauliMat g * pauliMat pZ = (pauliMat g).map (starRingEnd ℂ)) ∧
      pauliMat pZ * stabilizerProj ψ hψ * pauliMat pZ =
        (stabilizerProj ψ hψ).map (starRingEnd ℂ) ∧
      (let ψ' := unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ (conjState ψ)
       let hψ' : ‖ψ'‖ = 1 := by rw [(unitaryEquiv _).norm_map, norm_conjState, hψ]
       (∀ g ∈ stabilizerGroup ψ hψ, pauliExpect ψ' g = pauliExpect ψ g) ∧
       stabilizerGroup ψ' hψ' = stabilizerGroup ψ hψ ∧
       stabilizerProj ψ' hψ' = stabilizerProj ψ hψ) := by
  let G := stabilizerGroup ψ hψ
  -- The parity `g ↦ yCount g (mod 2)` is `ZMod 2`-linear on the isotropic subgroup `G`.
  let yLin : G →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun g ↦ (yCount g.1 : ZMod 2)
      map_add' := fun g h ↦ by
        simp only [Submodule.coe_add, yCount_mod_two, Prod.fst_add, Prod.snd_add, add_dotProduct,
          dotProduct_add]
        have hiso : sympForm g.1 h.1 = 0 :=
          (mem_sympOrtho_iff.mp (stabilizerGroup_isotropic ψ hψ g.2)) h.1 h.2
        rw [sympForm_apply] at hiso
        have hcomm : g.1.2 ⬝ᵥ h.1.1 = h.1.1 ⬝ᵥ g.1.2 := dotProduct_comm _ _
        rw [hcomm] at hiso
        linear_combination hiso
      map_smul' := fun c g ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp
        · simp }
  let xProj : G →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun g ↦ g.1.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_le : LinearMap.ker xProj ≤ LinearMap.ker yLin := by
    intro g hg
    rw [LinearMap.mem_ker] at hg ⊢
    change (yCount g.1 : ZMod 2) = 0
    rw [yCount_mod_two]
    have hx0 : g.1.1 = 0 := hg
    rw [hx0, zero_dotProduct]
  -- Factor `yLin` through `LinearMap.range xProj` and extend to `Fin n → ZMod 2`.
  let R := LinearMap.range xProj
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl R
  have hval : ∀ v : R, ∃ g : G, xProj g = v.1 := fun v ↦ v.2
  let φ : R →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ yLin (hval v).choose
      map_add' := fun u v ↦ by
        have hdiff : (hval (u + v)).choose - ((hval u).choose + (hval v).choose) ∈
            LinearMap.ker xProj := by
          rw [LinearMap.mem_ker, map_sub, map_add, (hval (u + v)).choose_spec,
            (hval u).choose_spec, (hval v).choose_spec, Submodule.coe_add, sub_self]
        have hy0 := LinearMap.mem_ker.mp (hker_le hdiff)
        rw [map_sub, map_add, sub_eq_zero] at hy0
        exact hy0
      map_smul' := fun c u ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · have h0 : (hval 0).choose ∈ LinearMap.ker xProj := by
            rw [LinearMap.mem_ker, (hval 0).choose_spec]; rfl
          simpa using LinearMap.mem_ker.mp (hker_le h0)
        · simp }
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (Submodule.projectionOnto R W hW)
  let b : Fin n → ZMod 2 := fun i ↦ Φ (Pi.single i 1)
  let pZ : PauliLabel n := (0, b)
  have hsymp : ∀ g ∈ G, sympForm pZ g = (yCount g : ZMod 2) := by
    intro g hg
    rw [sympForm_apply]
    change (0 : Fin n → ZMod 2) ⬝ᵥ g.2 + b ⬝ᵥ g.1 = (yCount g : ZMod 2)
    rw [zero_dotProduct, zero_add]
    have hlin : b ⬝ᵥ g.1 = Φ g.1 := by
      have hg_exp : g.1 = ∑ i : Fin n, g.1 i • Pi.single i (1 : ZMod 2) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_rhs => rw [hg_exp]
      rw [map_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hlin]
    have hmemR : g.1 ∈ R := ⟨⟨g, hg⟩, rfl⟩
    change φ (Submodule.projectionOnto R W hW (⟨g.1, hmemR⟩ : R).1) = yLin ⟨g, hg⟩
    rw [Submodule.projectionOnto_apply_left hW ⟨g.1, hmemR⟩]
    have hdiff : (hval ⟨g.1, hmemR⟩).choose - ⟨g, hg⟩ ∈ LinearMap.ker xProj := by
      rw [LinearMap.mem_ker, map_sub, (hval ⟨g.1, hmemR⟩).choose_spec]
      exact sub_self _
    have hy0 := LinearMap.mem_ker.mp (hker_le hdiff)
    rw [map_sub, sub_eq_zero] at hy0
    exact hy0
  have hconj_g : ∀ g ∈ G,
      pauliMat pZ * pauliMat g * pauliMat pZ = (pauliMat g).map (starRingEnd ℂ) := by
    intro g hg
    rw [pauliMat_mul_comm pZ g, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_mul_self, mul_one,
      pauliMat_conj, hsymp g hg]
    congr 1
    have hmod : ((yCount g : ZMod 2).val : ℕ) = yCount g % 2 := ZMod.val_natCast 2 (yCount g)
    rw [hmod]
    rcases Nat.even_or_odd (yCount g) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : (k + k) % 2 = 0 := by omega
      rw [hk, hm, pow_zero, ← two_mul, pow_mul]; norm_num
    · have hm : (2 * k + 1) % 2 = 1 := by omega
      rw [hk, hm, pow_one, pow_add, pow_mul]; norm_num
  have hconj_proj : pauliMat pZ * stabilizerProj ψ hψ * pauliMat pZ =
      (stabilizerProj ψ hψ).map (starRingEnd ℂ) := by
    rw [stabilizerProj_eq_avg, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, smul_eq_mul, map_mul,
      map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg' : g ∈ G := (mem_stabilizerFinset_iff hψ).mp hg
    rw [Matrix.mul_smul, Matrix.smul_mul, hconj_g g hg']
    simp [Matrix.smul_apply, Complex.conj_ofReal]
  let ψ' := unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ (conjState ψ)
  have hψ' : ‖ψ'‖ = 1 := by rw [(unitaryEquiv _).norm_map, norm_conjState, hψ]
  have hexp_eq : ∀ g ∈ G, pauliExpect ψ' g = pauliExpect ψ g := by
    intro g hg
    have htr : (pauliMat g * pureState ψ').trace = (pauliMat g * pureState ψ).trace := by
      have hconj_mat : (pauliMat pZ)ᴴ * pauliMat g * pauliMat pZ =
          ((-1 : ℂ) ^ yCount g) • pauliMat g := by
        rw [conjTranspose_pauliMat, hconj_g g hg, pauliMat_conj]
      rw [pureState_unitaryEquiv]
      calc (pauliMat g * (pauliMat pZ * pureState (conjState ψ) * (pauliMat pZ)ᴴ)).trace
          = ((pauliMat g * pauliMat pZ * pureState (conjState ψ)) * (pauliMat pZ)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((pauliMat pZ)ᴴ * (pauliMat g * pauliMat pZ * pureState (conjState ψ))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((pauliMat pZ)ᴴ * pauliMat g * pauliMat pZ) * pureState (conjState ψ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ yCount g) * (pauliMat g * pureState (conjState ψ)).trace := by
              rw [hconj_mat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        _ = (pauliMat g * pureState ψ).trace := by
              rw [trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState,
                pauliExpect_conjState]
              push_cast
              have hsq : (-1 : ℂ) ^ yCount g * (-1 : ℂ) ^ yCount g = 1 := by
                rw [← mul_pow]; norm_num
              calc (-1 : ℂ) ^ yCount g * ((-1 : ℂ) ^ yCount g * (pauliExpect ψ g : ℂ))
                  = ((-1 : ℂ) ^ yCount g * (-1 : ℂ) ^ yCount g) * (pauliExpect ψ g : ℂ) := by ring
                _ = (pauliExpect ψ g : ℂ) := by rw [hsq, one_mul]
    rw [trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState] at htr
    exact_mod_cast htr
  have hGeq : stabilizerGroup ψ' hψ' = G := by
    ext g
    simp only [mem_stabilizerGroup_iff]
    have htr_all : pauliExpect ψ' g =
        ((-1 : ℝ) ^ (sympForm pZ g).val * (-1 : ℝ) ^ yCount g) * pauliExpect ψ g := by
      let U : cliffordGroup n := ⟨⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩,
        pauliMat_mem_cliffordGroup pZ⟩
      have hconj : (U.1 : Matrix _ _ ℂ)ᴴ * pauliMat g * (U.1 : Matrix _ _ ℂ) =
          (((-1 : ℝ) ^ (sympForm pZ g).val : ℝ) : ℂ) • pauliMat g := by
        change (pauliMat pZ)ᴴ * pauliMat g * pauliMat pZ = _
        rw [conjTranspose_pauliMat, pauliMat_mul_comm pZ g, Matrix.smul_mul, Matrix.mul_assoc,
          pauliMat_mul_self, mul_one]
        push_cast; rfl
      have hf := pauliExpect_conj_fwd U (conjState ψ) hconj
      change pauliExpect ψ' g = _ at hf
      rw [hf, pauliExpect_conjState, mul_assoc]
    rw [htr_all, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
      one_mul, one_mul]
    exact (mem_stabilizerGroup_iff hψ).symm
  have hProjeq : stabilizerProj ψ' hψ' = stabilizerProj ψ hψ := by
    rw [stabilizerProj_eq_avg, stabilizerProj_eq_avg]
    have hcard : Nat.card (stabilizerGroup ψ' hψ') = Nat.card G := by rw [hGeq]
    have hfin : stabilizerFinset ψ' hψ' = stabilizerFinset ψ hψ := by
      ext g; rw [mem_stabilizerFinset_iff hψ', mem_stabilizerFinset_iff hψ, hGeq]
    rw [hcard, hfin]
    congr 1
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [hexp_eq g ((mem_stabilizerFinset_iff hψ).mp hg)]
  exact ⟨pZ, rfl, hconj_g, hconj_proj, hexp_eq, hGeq, hProjeq⟩

/-- **Montanaro's conjugate stabilizer relation (Appendix A.2, L405; Appendix D, Eq. (559))**:
for any stabilizer state $|\sigma\rangle$, there exists a $Z$-only Pauli operator $P_\sigma$
such that $\sigma^* = P_\sigma \sigma P_\sigma$ (hence $|\sigma^*\rangle = e^{i\theta} P_\sigma
|\sigma\rangle$ for a unit phase $e^{i\theta}$). -/
theorem exists_conj_pauli_of_isStabilizerState {n : ℕ} {σ : Qubits n} (hσ : IsStabilizerState σ) :
    ∃ (pZ : PauliLabel n) (θ : ℂ),
      pZ.1 = 0 ∧ ‖θ‖ = 1 ∧
      conjState σ = θ • unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ σ ∧
      pureState (conjState σ) = pauliMat pZ * pureState σ * pauliMat pZ := by
  have hnorm := norm_of_isStabilizerState hσ
  obtain ⟨pZ, hpZ0, _, _, _, _, hProjeq⟩ := exists_conj_stabilizer_pauli hnorm
  let σ' := unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ (conjState σ)
  have hσ'_norm : ‖σ'‖ = 1 := by rw [(unitaryEquiv _).norm_map, norm_conjState, hnorm]
  have hσ'_stab : IsStabilizerState σ' := by
    rw [isStabilizerState_iff_card_stabilizerGroup hσ'_norm]
    have htr := congrArg Matrix.trace hProjeq
    have hcard : Nat.card (stabilizerGroup σ hnorm) = 2 ^ n :=
      (isStabilizerState_iff_card_stabilizerGroup hnorm).mp hσ
    -- `hProjeq` comes from `G_{σ'} = G_σ`; extract card via `stabilizerProj_eq_avg` trace or
    -- direct:
    have hGcard : (stabilizerProj σ' hσ'_norm).trace =
        (Nat.card (stabilizerGroup σ' hσ'_norm) : ℂ)⁻¹ * (2 ^ n : ℂ) := by
      rw [stabilizerProj_eq_avg, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      rw [Finset.sum_eq_single (0 : PauliLabel n)]
      · rw [pauliExpect_zero hσ'_norm, Complex.ofReal_one, one_smul, trace_pauliMat]
        simp
      · intro p _ hp0; rw [Matrix.trace_smul, trace_pauliMat]; simp [hp0]
      · intro h0; exact absurd ((mem_stabilizerFinset_iff hσ'_norm).mpr
          (stabilizerGroup σ' hσ'_norm).zero_mem) h0
    have hGcard2 : (stabilizerProj σ hnorm).trace =
        (Nat.card (stabilizerGroup σ hnorm) : ℂ)⁻¹ * (2 ^ n : ℂ) := by
      rw [stabilizerProj_eq_avg, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      rw [Finset.sum_eq_single (0 : PauliLabel n)]
      · rw [pauliExpect_zero hnorm, Complex.ofReal_one, one_smul, trace_pauliMat]
        simp
      · intro p _ hp0; rw [Matrix.trace_smul, trace_pauliMat]; simp [hp0]
      · intro h0; exact absurd ((mem_stabilizerFinset_iff hnorm).mpr
          (stabilizerGroup σ hnorm).zero_mem) h0
    rw [hGcard, hGcard2, hcard] at htr
    have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    have hinv := mul_right_cancel₀ h2n htr
    have hcast : (Nat.card (stabilizerGroup σ' hσ'_norm) : ℂ) = (2 ^ n : ℂ) := by
      simpa using congrArg Inv.inv hinv
    exact_mod_cast hcast
  have hpure_eq : pureState σ' = pureState σ := by
    have h1 : pureState σ = stabilizerProj σ hnorm := by
      rw [pureState_stabilizer_eq_sum hσ, stabilizerProj_eq_avg,
        (isStabilizerState_iff_card_stabilizerGroup hnorm).mp hσ, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : pureState σ' = stabilizerProj σ' hσ'_norm := by
      rw [pureState_stabilizer_eq_sum hσ'_stab, stabilizerProj_eq_avg,
        (isStabilizerState_iff_card_stabilizerGroup hσ'_norm).mp hσ'_stab, Nat.cast_pow,
        Nat.cast_ofNat]
    rw [h2, hProjeq, ← h1]
  have hpure_conj : pureState (conjState σ) = pauliMat pZ * pureState σ * pauliMat pZ := by
    have := congrArg (fun M ↦ pauliMat pZ * M * pauliMat pZ) hpure_eq
    rw [pureState_unitaryEquiv, conjTranspose_pauliMat] at this
    calc pureState (conjState σ)
        = (pauliMat pZ * pauliMat pZ) * pureState (conjState σ) * (pauliMat pZ * pauliMat pZ) := by
            rw [pauliMat_mul_self, one_mul, mul_one]
      _ = pauliMat pZ * (pauliMat pZ * pureState (conjState σ) * pauliMat pZ) * pauliMat pZ := by
            simp only [Matrix.mul_assoc]
      _ = pauliMat pZ * pureState σ * pauliMat pZ := this
  -- Extract unit phase `θ = inner ℂ (P_σ σ) (conjState σ)` from `pureState σ' = pureState σ`.
  let θ : ℂ := inner ℂ σ σ'
  have hθ_norm : ‖θ‖ = 1 := by
    have htr : (pureState σ * pureState σ').trace = 1 := by
      rw [hpure_eq]
      have hsq : pureState σ * pureState σ = pureState σ := by
        ext x y
        simp only [Matrix.mul_apply, pureState_apply]
        calc ∑ z : Fin n → Bool, σ.ofLp x * star (σ.ofLp z) * (σ.ofLp z * star (σ.ofLp y))
            = σ.ofLp x * star (σ.ofLp y) * ∑ z : Fin n → Bool, star (σ.ofLp z) * σ.ofLp z := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
          _ = σ.ofLp x * star (σ.ofLp y) * (inner ℂ σ σ) := by
                rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
                congr 1; refine Finset.sum_congr rfl fun z _ ↦ by simp only [Pi.star_apply]; ring
          _ = σ.ofLp x * star (σ.ofLp y) := by
                rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
      rw [hsq, trace_pureState, hnorm]; norm_num
    have htr2 : (pureState σ * pureState σ').trace = ((‖θ‖ ^ 2 : ℝ) : ℂ) := by
      have hinner : θ = ∑ z : Fin n → Bool, star (σ.ofLp z) * σ'.ofLp z := by
        dsimp only [θ]; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun z _ ↦ by simp only [Pi.star_apply]; ring
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hinner]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, map_sum,
        map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
    have h1 : ‖θ‖ ^ 2 = 1 := by exact_mod_cast (htr2.symm.trans htr)
    nlinarith [norm_nonneg θ]
  have hvec : σ' = θ • σ := by
    have hmv : pureState σ' *ᵥ σ.ofLp = pureState σ *ᵥ σ.ofLp := by rw [hpure_eq]
    have hL : pureState σ' *ᵥ σ.ofLp = star θ • σ'.ofLp := by
      ext x
      simp only [mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ y : Fin n → Bool, σ'.ofLp x * star (σ'.ofLp y) * σ.ofLp y
          = (∑ y : Fin n → Bool, star (σ'.ofLp y) * σ.ofLp y) * σ'.ofLp x := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ = star θ * σ'.ofLp x := by
              congr 1
              dsimp only [θ]
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp [star_mul', mul_comm]
    have hR : pureState σ *ᵥ σ.ofLp = σ.ofLp := by
      ext x
      simp only [mulVec, dotProduct, pureState_apply]
      calc ∑ y : Fin n → Bool, σ.ofLp x * star (σ.ofLp y) * σ.ofLp y
          = σ.ofLp x * inner ℂ σ σ := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ by simp only [Pi.star_apply]; ring
        _ = σ.ofLp x := by rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
    rw [hL, hR] at hmv
    have hθmul : θ * (starRingEnd ℂ) θ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ_norm]; norm_num
    apply WithLp.ofLp_injective 2
    have := congrArg (θ • ·) hmv
    simpa [smul_smul, Complex.star_def, hθmul] using this
  have hconj_vec : conjState σ =
    θ • unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ σ := by
    have h1 := congrArg (unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩) hvec
    have hinv : unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ σ' = conjState σ := by
      apply WithLp.ofLp_injective 2
      simp only [σ', unitaryEquiv_apply, mulVec_mulVec, pauliMat_mul_self, one_mulVec]
    rw [hinv, map_smul] at h1
    exact h1
  exact ⟨pZ, θ, hpZ0, hθ_norm, hconj_vec, hpure_conj⟩

/-! ### Repaired Diagonalizer on $|\psi_t^{*\prime}\rangle$ and Counterexamples (Eqs. (332), (572),
  (576)) -/

/-- **Repaired Eq. (332) / Eq. (576)**:
for ANY diagonalizer $\mathcal{D} \in \mathcal{C}_n$ of $|\psi\rangle$ and any conjugate
stabilizer Pauli $P_\psi$ preserving $G_\psi$ expectations on $|\psi^{*\prime}\rangle =
P_\psi |\psi^*\rangle$, $\mathcal{D} |\psi^{*\prime}\rangle = |0\rangle^{\otimes m} \otimes
|\phi'\rangle$
for a unit $(n - m)$-qubit state $|\phi'\rangle$ (not necessarily $|\phi^*\rangle$ for an
arbitrary diagonalizer $\mathcal{D}$). -/
theorem diagonalizer_conj_rotated {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (D : cliffordGroup n)
    (hDall : ∀ g ∈ zPrefixSubmodule (Module.finrank (ZMod 2) (stabilizerGroup ψ hψ)) n,
      pauliExpect (unitaryEquiv D.1 ψ) g = 1)
    (pZ : PauliLabel n)
    (hpZ : ∀ g ∈ stabilizerGroup ψ hψ,
      pauliExpect (unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ (conjState ψ)) g =
        pauliExpect ψ g) :
    let m := Module.finrank (ZMod 2) (stabilizerGroup ψ hψ)
    let hm : m ≤ n := finrank_stabilizerGroup_le ψ hψ
    let ψ' := unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ (conjState ψ)
    ∃ φ' : Qubits (n - m), ‖φ'‖ = 1 ∧ unitaryEquiv D.1 ψ' = zeroPadState hm φ' := by
  intro m hm ψ'
  have hψ' : ‖ψ'‖ = 1 := by rw [(unitaryEquiv _).norm_map, norm_conjState, hψ]
  have hDψ' : ‖unitaryEquiv D.1 ψ'‖ = 1 := by rw [(unitaryEquiv _).norm_map, hψ']
  refine eq_zeroPadState_of_zGen_expect_one hm hDψ' fun i hi ↦ ?_
  have hzmem : zGen i ∈ zPrefixSubmodule m n := zGen_mem_zPrefixSubmodule hi
  have hz_stab : zGen i ∈ stabilizerGroup (unitaryEquiv D.1 ψ)
      (by rw [(unitaryEquiv _).norm_map, hψ]) := by
    rw [mem_stabilizerGroup_iff, hDall (zGen i) hzmem, abs_one]
  have hpre : cliffordConjLabel D (zGen i) ∈ stabilizerGroup ψ hψ :=
    (mem_stabilizerGroup_clifford D hψ (zGen i)).mp hz_stab
  rw [pauliExpect_clifford, hpZ _ hpre, ← pauliExpect_clifford]
  exact hDall (zGen i) hzmem

/-- **Counterexample to the un-repaired $2^{-t}$ prefactor in Appendix D Eq. (572)**:
for $n = 1, t = 1$ and $|\psi_1\rangle = T |0\rangle = |0\rangle$ (so $m = 1, n - m = 0, k = 0$),
the un-repaired operator $\frac{1}{2^t} \Pi_{\psi_1}$ has trace $1/2 \neq 1$. -/
theorem counterexample_eq572_prefactor :
    let ψ : Qubits 1 := unitaryEquiv (placedPhaseT 0) (ket (0 : Fin 1 → Bool))
    ∃ hψ : ‖ψ‖ = 1,
      IsTDopedState 1 ψ ∧
      Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) = 1 ∧
      (((2 : ℂ) ^ 1)⁻¹ • stabilizerProj ψ hψ).trace = (2 : ℂ)⁻¹ ∧
      (pureState ψ).trace = 1 := by
  let ψ : Qubits 1 := unitaryEquiv (placedPhaseT 0) (ket (0 : Fin 1 → Bool))
  have hT : IsTDopedState 1 ψ := ⟨placedPhaseT 0 * 1, .mul_phaseT 0 (.clifford 1), by simp [ψ]⟩
  have hψ : ‖ψ‖ = 1 := norm_of_isTDopedState hT
  have hψ0 : ψ = ket (0 : Fin 1 → Bool) := by
    apply WithLp.ofLp_injective 2; ext x
    simp only [ψ, unitaryEquiv_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single (0 : Fin 1 → Bool)]
    · rw [placedPhaseT_apply, ket_apply]
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx]
    · intro y _ hy; rw [ket_apply]; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfin : Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) = 1 := by
    have hGeq : stabilizerGroup ψ hψ = stabilizerGroup (ket (0 : Fin 1 → Bool)) (norm_ket 0) := by
      congr 1
    have hc : Nat.card (stabilizerGroup ψ hψ) = 2 ^ 1 := by
      rw [hGeq]; exact natCard_stabilizerGroup_ket_zero 1
    rw [natCard_submodule_pauliLabel] at hc
    exact Nat.pow_right_injective (by norm_num) hc
  refine ⟨hψ, hT, hfin, ?_, ?_⟩
  · rw [Matrix.trace_smul, stabilizerProj_eq_avg, Matrix.trace_smul, Matrix.trace_sum,
      natCard_submodule_pauliLabel, hfin]
    rw [Finset.sum_eq_single (0 : PauliLabel 1)]
    · rw [pauliExpect_zero hψ, Complex.ofReal_one, one_smul, trace_pauliMat]
      norm_num
    · intro p _ hp0; rw [Matrix.trace_smul, trace_pauliMat]; simp [hp0]
    · intro h0; exact absurd ((mem_stabilizerFinset_iff hψ).mpr
        (stabilizerGroup ψ hψ).zero_mem) h0
  · rw [trace_pureState, hψ]; norm_num

/-- **Counterexample to un-repaired Eq. (332) / Eq. (576) for an arbitrary diagonalizer**:
for $n = 1$, $t = 1$, $|\psi_1\rangle = T|+\rangle$ ($m = 0$, $G_{\psi_1} = \{I\}$, $P_{\psi_1} =
I$),
the Clifford operator $\mathcal{D} = S$ is a valid diagonalizer of $G_{\psi_1}$, yet
$\mathcal{D} |\psi_1^*\rangle = S |\psi_1^*\rangle \neq (S |\psi_1\rangle)^* =
  S^* |\psi_1^*\rangle$. -/
theorem counterexample_eq332_576_diagonalizer :
    let ψ : Qubits 1 := unitaryEquiv (placedPhaseT 0)
      (unitaryEquiv (placedHadamard 0).1 (ket (0 : Fin 1 → Bool)))
    let D : cliffordGroup 1 := placedPhaseS 0
    unitaryEquiv D.1 (conjState ψ) ≠ conjState (unitaryEquiv D.1 ψ) := by
  intro ψ D heq
  have h1 := congrArg (fun v : Qubits 1 ↦ v.ofLp (fun _ ↦ true)) heq
  have hS : ∀ (φ : Qubits 1), (unitaryEquiv D.1 φ).ofLp (fun _ ↦ true) =
      Complex.I * φ.ofLp (fun _ ↦ true) := fun φ ↦ by
    simp only [unitaryEquiv_apply, mulVec, dotProduct, D, placedPhaseS_val]
    rw [Finset.sum_eq_single (fun _ ↦ true)]
    · rw [phaseSUnitary_apply]; simp
    · intro x _ hx; rw [phaseSUnitary_apply]; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hS (conjState ψ), conjState_apply, conjState_apply, hS ψ, star_mul', Complex.star_def,
    Complex.conj_I] at h1
  -- `ψ.ofLp (fun _ ↦ true) = exp(i π/4) / √2 ≠ 0`, so `i * c = -i * c` is impossible.
  have hnz : star (ψ.ofLp (fun _ ↦ true)) ≠ 0 := by
    have hval : ψ.ofLp (fun _ ↦ true) =
        Complex.exp (Complex.I * (Real.pi / 4)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp only [ψ, unitaryEquiv_apply, mulVec, dotProduct]
      rw [Finset.sum_eq_single (fun _ ↦ true)]
      · rw [placedPhaseT_apply]
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single (0 : Fin 1 → Bool)]
        · rw [ket_apply, placedHadamard_val, hadamardUnitary_apply]
          simp
        · intro x _ hx; rw [ket_apply]; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; rw [placedPhaseT_apply]; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, star_mul']
    refine mul_ne_zero ?_ ?_
    · rw [Complex.star_def, ← Complex.exp_conj]
      exact Complex.exp_ne_zero _
    · rw [Complex.star_def, Complex.conj_ofReal]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
  have h0 : (2 * Complex.I) * star (ψ.ofLp (fun _ ↦ true)) = 0 := by
    simp only [Complex.star_def] at h1 ⊢
    linear_combination h1
  rcases mul_eq_zero.mp h0 with h2I | hst
  · have := congrArg Complex.im h2I; simp at this
  · exact hnz hst

/-! ### Coset Invariance, Conditional Uniformity, Eq. (589), and Eq. (338) / Eq. (555) -/

/-- Coset invariance of $\widetilde{\Xi}_\psi$: adding any $g \in G_\psi$ leaves
$\widetilde{\Xi}_\psi(P + g) = \widetilde{\Xi}_\psi(P)$ unchanged. -/
theorem tildeCharDist_add_stabilizer {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (p : PauliLabel n) {g : PauliLabel n} (hg : g ∈ stabilizerGroup ψ hψ) :
    tildeCharDist ψ hψ (p + g) = tildeCharDist ψ hψ p := by
  rw [tildeCharDist_apply, tildeCharDist_apply]
  congr 2
  have hg_conj : |pauliExpect (conjState ψ) g| = 1 := by
    rw [pauliExpect_conjState, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (mem_stabilizerGroup_iff hψ).mp hg
  have hmv := pauliMat_mulVec_of_abs_pauliExpect_eq_one (by rw [norm_conjState, hψ]) hg_conj
  have hU : unitaryEquiv ⟨pauliMat (p + g), pauliMat_mem_unitaryGroup (p + g)⟩ (conjState ψ) =
      ((pauliMulPhase p g)⁻¹ * (pauliExpect (conjState ψ) g : ℂ)) •
        unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (conjState ψ) := by
    apply WithLp.ofLp_injective 2
    have hmul : pauliMat (p + g) = (pauliMulPhase p g)⁻¹ • (pauliMat p * pauliMat g) := by
      rw [pauliMat_mul, smul_smul, inv_mul_cancel₀ (by
        intro h0; have := congrArg norm h0; rw [norm_pauliMulPhase, norm_zero] at this
        norm_num at this), one_smul]
    simp only [unitaryEquiv_apply, WithLp.ofLp_smul, hmul, smul_mulVec, ← mulVec_mulVec, hmv,
      mulVec_smul, smul_smul]
  rw [hU, inner_smul_right, norm_mul, norm_mul, norm_inv, norm_pauliMulPhase, inv_one, one_mul,
    Complex.norm_real, Real.norm_eq_abs, hg_conj, one_mul]

/-- **Exact conditional uniformity of $P + P'$ on $G_\psi$**:
for every $g \in G_\psi$, $\Pr_{P, P' \sim \widetilde{\Xi}_\psi}(P + P' = g)$ equals the
constant $\sum_{p \in \mathbb{P}_n} \widetilde{\Xi}_\psi(p)^2$, independent of $g$. -/
theorem tildeCharDist_pair_eq_const_on_stabilizer {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {g : PauliLabel n} (hg : g ∈ stabilizerGroup ψ hψ) :
    ∑ p : PauliLabel n, ∑ p' : PauliLabel n,
      (if p + p' = g then (tildeCharDist ψ hψ p).toReal * (tildeCharDist ψ hψ p').toReal else 0) =
      ∑ p : PauliLabel n, (tildeCharDist ψ hψ p).toReal ^ 2 := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single (p + g)]
  · have heq : p + (p + g) = g := by rw [← add_assoc, pauliLabel_add_self, zero_add]
    simp only [heq, ↓reduceIte, tildeCharDist_add_stabilizer hψ p hg, sq]
  · intro p' _ hp'
    have hne : p + p' ≠ g := fun h ↦ hp' (by
      rw [← h, ← add_assoc, pauliLabel_add_self, zero_add])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Embed an $(n - m)$-qubit Pauli label onto the last $n - m$ qubits (identity on first $m$). -/
def padPauli {m n : ℕ} (hm : m ≤ n) (p : PauliLabel (n - m)) : PauliLabel n :=
  (fun i : Fin n ↦ if h : i.1 < m then 0 else p.1 ⟨i.1 - m, by omega⟩,
   fun i : Fin n ↦ if h : i.1 < m then 0 else p.2 ⟨i.1 - m, by omega⟩)

theorem padPauli_fst {m n : ℕ} (hm : m ≤ n) (p : PauliLabel (n - m)) (i : Fin n) :
    (padPauli hm p).1 i = if h : i.1 < m then 0 else p.1 ⟨i.1 - m, by omega⟩ := by
  unfold padPauli; rfl

theorem padPauli_snd {m n : ℕ} (hm : m ≤ n) (p : PauliLabel (n - m)) (i : Fin n) :
    (padPauli hm p).2 i = if h : i.1 < m then 0 else p.2 ⟨i.1 - m, by omega⟩ := by
  unfold padPauli; rfl

theorem yCount_padPauli {m n : ℕ} (hm : m ≤ n) (p : PauliLabel (n - m)) :
    yCount (padPauli hm p) = yCount p := by
  rw [yCount_eq_sum, yCount_eq_sum]
  rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ m ≤ i.1) Finset.univ)]
  · symm
    refine Finset.sum_nbij (fun j : Fin (n - m) ↦ (⟨m + j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ h
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro j _
      have hnot : ¬ (m + j.1 < m) := by omega
      simp [padPauli, hnot]
  · intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    simp [padPauli, hi]

/-- Action of `pauliMat (padPauli hm p)` on `zeroPadState hm φ` equals
`zeroPadState hm (pauliMat p φ)`. -/
theorem pauliMat_padPauli_zeroPadState {m n : ℕ} (hm : m ≤ n) (p : PauliLabel (n - m))
    (φ : Qubits (n - m)) :
    unitaryEquiv ⟨pauliMat (padPauli hm p), pauliMat_mem_unitaryGroup _⟩ (zeroPadState hm φ) =
      zeroPadState hm (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ φ) := by
  apply WithLp.ofLp_injective 2; ext x
  rw [unitaryEquiv_apply, mulVec, dotProduct, zeroPadState_apply]
  by_cases h0 : ∀ i : Fin n, i.1 < m → x i = false
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)]
    simp only [unitaryEquiv_apply, mulVec, dotProduct]
    let z0 : Fin n → Bool := x + vecToBool (padPauli hm p).1
    have hz0 : ∀ i : Fin n, i.1 < m → z0 i = false := fun i hi ↦ by
      simp [z0, vecToBool_apply, padPauli, hi, h0 i hi, zmodToBool_zero, Bool.add_eq_xor]
    rw [Finset.sum_eq_single z0]
    · rw [pauliMat_apply, zeroPadState_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hz0 hn)]
      let yx : Fin (n - m) → Bool := fun j ↦ x ⟨m + j.1, by omega⟩
      let yz : Fin (n - m) → Bool := fun j ↦ z0 ⟨m + j.1, by omega⟩
      have hyz_eq : yz = yx + vecToBool p.1 := by
        ext j
        simp [yz, yx, z0, vecToBool_apply, padPauli]
      symm
      rw [Finset.sum_eq_single yz]
      · rw [pauliMat_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hyz_eq hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), yCount_padPauli hm p]
        congr 2
        have hdot : vecToBool (padPauli hm p).2 ⬝ᵥ z0 = vecToBool p.2 ⬝ᵥ yz := by
          rw [dotProduct, dotProduct]
          rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ m ≤ i.1) Finset.univ)]
          · symm
            refine Finset.sum_nbij (fun j : Fin (n - m) ↦ (⟨m + j.1, by omega⟩ : Fin n))
              ?_ ?_ ?_ ?_
            · intro j _; simp
            · intro j₁ _ j₂ _ h
              have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
            · intro j _
              have hnot : ¬ (m + j.1 < m) := by omega
              simp [vecToBool_apply, padPauli, hnot, yz]
          · intro i _ hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
            simp only [vecToBool_apply, padPauli, hi, ↓reduceDIte, zmodToBool_zero]
            cases z0 i <;> rfl
        rw [hdot]
      · intro w _ hw
        rw [pauliMat_apply, ← hyz_eq]
        simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      rw [pauliMat_apply]
      have hzne : z ≠ x + vecToBool (padPauli hm p).1 := hz
      simp [hzne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0)]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    change pauliMat (padPauli hm p) x z * (zeroPadState hm φ).ofLp z = 0
    rw [pauliMat_apply, zeroPadState_apply]
    by_cases hzx : z = x + vecToBool (padPauli hm p).1
    · simp only [hzx, ↓reduceIte]
      have hnot0 : ¬ (∀ i : Fin n, i.1 < m → (x + vecToBool (padPauli hm p).1) i = false) := by
        intro hall; apply h0; intro i hi
        have := hall i hi
        simpa [vecToBool_apply, padPauli, hi, zmodToBool_zero, Bool.add_eq_xor] using this
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot0), mul_zero]
    · simp [hzx]

/-- **Appendix D, Eq. (589) & Section 5 Eq. (338) / Appendix D Eq. (555)**:
for every $t$-doped stabilizer state $|\psi_t\rangle$:
1. There exists a coset $p_0 + G_{\psi_t}$ (explicitly $p_0 = P_{\psi_t} + \mathcal{D}^{-1}(I_m
   \otimes \bar{P})$) carrying probability mass
   $\Pr_{P \sim \widetilde{\Xi}_{\psi_t}}(P + p_0 \in G_{\psi_t}) \ge 4^{-t} \ge 8^{-t}$
   (Eq. (589));
2. Two independent samples $P, P' \sim \widetilde{\Xi}_{\psi_t}$ satisfy
   $\Pr_{P, P' \sim \widetilde{\Xi}_{\psi_t}}(P + P' \in G_{\psi_t}) \ge 2^{-4t} \ge 2^{-6t}$
   (Eq. (338) / Eq. (555)). -/
theorem prob_tildeCharDist_pair_mem_stabilizer_ge {n t : ℕ} {ψ : Qubits n}
    (hψ_t : IsTDopedState t ψ) :
    let hψ := norm_of_isTDopedState hψ_t
    (∃ p₀ : PauliLabel n,
      ((8 : ℝ) ^ t)⁻¹ ≤ ∑ p ∈ stabilizerCoset ψ hψ p₀, (tildeCharDist ψ hψ p).toReal) ∧
    ((2 : ℝ) ^ (6 * t))⁻¹ ≤
      ∑ p : PauliLabel n, ∑ p' : PauliLabel n,
        (if p + p' ∈ stabilizerFinset ψ hψ then
          (tildeCharDist ψ hψ p).toReal * (tildeCharDist ψ hψ p').toReal
        else 0) := by
  classical
  intro hψ
  set m := Module.finrank (ZMod 2) (stabilizerGroup ψ hψ)
  have hm : m ≤ n := finrank_stabilizerGroup_le ψ hψ
  have hge : n - t ≤ m := finrank_stabilizerGroup_ge_of_isTDoped hψ_t
  obtain ⟨L, φ, _, hφ_norm, _, hDall, _, hDφ, _⟩ := exists_diagonalizer hψ
  let D := evalCliffordCircuit L
  obtain ⟨pZ, _, _, _, hpZ_exp, _, _⟩ := exists_conj_stabilizer_pauli hψ
  obtain ⟨φ', hφ'_norm, hDφ'⟩ := diagonalizer_conj_rotated hψ D hDall pZ hpZ_exp
  obtain ⟨pBar, hpBar_sqrt, _⟩ := exists_pauli_inner_ge hφ_norm hφ'_norm
  let qBar : PauliLabel n := cliffordConjLabel D (padPauli hm pBar)
  let p₀ : PauliLabel n := qBar + pZ
  -- Compute `‖⟨ψ | P_{p₀} | ψ^*⟩‖ = ‖⟨φ | P_{pBar} | φ'⟩‖`.
  have hamp : ‖inner ℂ ψ
        (unitaryEquiv ⟨pauliMat p₀, pauliMat_mem_unitaryGroup p₀⟩ (conjState ψ))‖ =
      ‖inner ℂ φ (unitaryEquiv ⟨pauliMat pBar, pauliMat_mem_unitaryGroup pBar⟩ φ')‖ := by
    let ψ' := unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ (conjState ψ)
    have hstep1 : ‖inner ℂ ψ
          (unitaryEquiv ⟨pauliMat p₀, pauliMat_mem_unitaryGroup p₀⟩ (conjState ψ))‖ =
        ‖inner ℂ ψ (unitaryEquiv ⟨pauliMat qBar, pauliMat_mem_unitaryGroup qBar⟩ ψ')‖ := by
      have hU : unitaryEquiv ⟨pauliMat p₀, pauliMat_mem_unitaryGroup p₀⟩ (conjState ψ) =
          (pauliMulPhase qBar pZ)⁻¹ •
            unitaryEquiv ⟨pauliMat qBar, pauliMat_mem_unitaryGroup qBar⟩ ψ' := by
        apply WithLp.ofLp_injective 2
        have hmul : pauliMat (qBar + pZ) =
            (pauliMulPhase qBar pZ)⁻¹ • (pauliMat qBar * pauliMat pZ) := by
          rw [pauliMat_mul, smul_smul, inv_mul_cancel₀ (by
            intro h0; have := congrArg norm h0; rw [norm_pauliMulPhase, norm_zero] at this
            norm_num at this), one_smul]
        simp only [p₀, ψ', unitaryEquiv_apply, WithLp.ofLp_smul, hmul, smul_mulVec,
          ← mulVec_mulVec]
      rw [hU, inner_smul_right, norm_mul, norm_inv, norm_pauliMulPhase, inv_one, one_mul]
    have hstep2 : ‖inner ℂ ψ (unitaryEquiv ⟨pauliMat qBar, pauliMat_mem_unitaryGroup qBar⟩ ψ')‖ =
        ‖inner ℂ (unitaryEquiv D.1 ψ)
          (unitaryEquiv ⟨pauliMat (padPauli hm pBar), pauliMat_mem_unitaryGroup _⟩
            (unitaryEquiv D.1 ψ'))‖ := by
      have hconj := cliffordConj_eq D (padPauli hm pBar)
      have hD_inner := (unitaryEquiv D.1).inner_map_map ψ
        (unitaryEquiv ⟨pauliMat qBar, pauliMat_mem_unitaryGroup qBar⟩ ψ')
      rw [← hD_inner]
      have hU : unitaryEquiv D.1 (unitaryEquiv ⟨pauliMat qBar, pauliMat_mem_unitaryGroup qBar⟩ ψ') =
          (cliffordConjSign D (padPauli hm pBar) : ℂ) •
            unitaryEquiv ⟨pauliMat (padPauli hm pBar), pauliMat_mem_unitaryGroup _⟩
              (unitaryEquiv D.1 ψ') := by
        apply WithLp.ofLp_injective 2
        have hs2 : (cliffordConjSign D (padPauli hm pBar) : ℂ) *
            (cliffordConjSign D (padPauli hm pBar) : ℂ) = 1 := by
          rcases cliffordConjSign_eq_pm_one D (padPauli hm pBar) with h | h <;> simp [h]
        have hUU' : D.1.val * D.1.valᴴ = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp D.1.2
        have hmat : D.1.val * pauliMat qBar =
            (cliffordConjSign D (padPauli hm pBar) : ℂ) •
              (pauliMat (padPauli hm pBar) * D.1.val) := by
          have h1 := congrArg (fun M ↦ D.1.val * M) hconj
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', one_mul, Matrix.mul_smul] at h1
          have h2 := congrArg ((cliffordConjSign D (padPauli hm pBar) : ℂ) • ·) h1
          rw [smul_smul, hs2, one_smul] at h2
          exact h2.symm
        simp only [unitaryEquiv_apply, WithLp.ofLp_smul, mulVec_mulVec, hmat, smul_mulVec]
      rw [hU, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs1 : |cliffordConjSign D (padPauli hm pBar)| = 1 := by
        rcases cliffordConjSign_eq_pm_one D (padPauli hm pBar) with h | h <;> simp [h]
      rw [hs1, one_mul]
    have hstep3 : inner ℂ (zeroPadState hm φ)
          (zeroPadState hm (unitaryEquiv ⟨pauliMat pBar, pauliMat_mem_unitaryGroup pBar⟩ φ')) =
        inner ℂ φ (unitaryEquiv ⟨pauliMat pBar, pauliMat_mem_unitaryGroup pBar⟩ φ') := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun x : Fin n → Bool ↦ ∀ i : Fin n, i.1 < m → x i = false) Finset.univ)]
      · symm
        refine Finset.sum_nbij
          (fun y : Fin (n - m) → Bool ↦ fun i : Fin n ↦
            if h : i.1 < m then false else y ⟨i.1 - m, by omega⟩) ?_ ?_ ?_ ?_
        · intro y _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [hi]
        · intro y₁ _ y₂ _ h
          ext j
          have hj := congrFun h ⟨m + j.1, by omega⟩
          have hnot : ¬ (m + j.1 < m) := by omega
          simp only [hnot, ↓reduceDIte] at hj
          have hsub : (⟨m + j.1 - m, by omega⟩ : Fin (n - m)) = j := Fin.ext (by dsimp only; omega)
          simpa [hsub] using hj
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨fun j ↦ x ⟨m + j.1, by omega⟩, Finset.mem_univ _, ?_⟩
          ext i
          by_cases hi : i.1 < m
          · simp [hi, hx i hi]
          · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
        · intro y _
          simp only [Pi.star_apply, zeroPadState_apply]
          have h0 : ∀ i : Fin n, i.1 < m →
              (if h : i.1 < m then false else y ⟨i.1 - m, by omega⟩) = false := fun i hi ↦ by
            simp [hi]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)]
          have hfun : (fun j : Fin (n - m) ↦
              if h : (⟨m + j.1, by omega⟩ : Fin n).1 < m then false
              else y ⟨(⟨m + j.1, by omega⟩ : Fin n).1 - m, by omega⟩) = y := by
            ext j
            have hnot : ¬ (m + j.1 < m) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hfun]
      · intro x _ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [zeroPadState_apply, hx]
    rw [hstep1, hstep2, hDφ, hDφ', pauliMat_padPauli_zeroPadState, hstep3]
  have hcoset_ge : ((8 : ℝ) ^ t)⁻¹ ≤
      ∑ p ∈ stabilizerCoset ψ hψ p₀, (tildeCharDist ψ hψ p).toReal := by
    have hconst : ∀ p ∈ stabilizerCoset ψ hψ p₀,
        (tildeCharDist ψ hψ p).toReal = (tildeCharDist ψ hψ p₀).toReal := by
      intro p hp
      rw [mem_stabilizerCoset_iff hψ] at hp
      have hsum : p = p₀ + (p₀ + p) := by rw [← add_assoc, pauliLabel_add_self, zero_add]
      rw [hsum, tildeCharDist_add_stabilizer hψ p₀ hp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_stabilizerCoset,
      natCard_submodule_pauliLabel, nsmul_eq_mul, tildeCharDist_toReal, hamp]
    have hpBar_sq : ((2 : ℝ) ^ (n - m))⁻¹ ≤
        ‖inner ℂ φ (unitaryEquiv ⟨pauliMat pBar, pauliMat_mem_unitaryGroup pBar⟩ φ')‖ ^ 2 := by
      have := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hpBar_sqrt 2
      rwa [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - m))] at this
    have h4 : ((4 : ℝ) ^ (n - m))⁻¹ ≤
        ((2 ^ m : ℕ) : ℝ) *
          (‖inner ℂ φ (unitaryEquiv ⟨pauliMat pBar, pauliMat_mem_unitaryGroup pBar⟩ φ')‖ ^ 2 /
            (2 : ℝ) ^ n) := by
      have hdiv : ((2 : ℝ) ^ m) * (((2 : ℝ) ^ (n - m))⁻¹ / (2 : ℝ) ^ n) =
          ((4 : ℝ) ^ (n - m))⁻¹ := by
        have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hm]
        have h4eq : (4 : ℝ) ^ (n - m) = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ (n - m) := by
          rw [← mul_pow]; norm_num
        rw [h2n, h4eq]
        have hm0 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hnm0 : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
        field_simp [hm0, hnm0]
      rw [← hdiv]
      push_cast
      gcongr
    have h4_le_8 : ((8 : ℝ) ^ t)⁻¹ ≤ ((4 : ℝ) ^ (n - m))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      calc (4 : ℝ) ^ (n - m) ≤ (4 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (8 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
    exact h4_le_8.trans h4
  refine ⟨⟨p₀, hcoset_ge⟩, ?_⟩
  have hsq : ((2 : ℝ) ^ (6 * t))⁻¹ = (((8 : ℝ) ^ t)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    congr 1
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, ← pow_mul]
    ring_nf
  have hpair_ge : (∑ p ∈ stabilizerCoset ψ hψ p₀, (tildeCharDist ψ hψ p).toReal) ^ 2 ≤
      ∑ p : PauliLabel n, ∑ p' : PauliLabel n,
        (if p + p' ∈ stabilizerFinset ψ hψ then
          (tildeCharDist ψ hψ p).toReal * (tildeCharDist ψ hψ p').toReal
        else 0) := by
    rw [sq, Finset.sum_mul_sum]
    calc ∑ p ∈ stabilizerCoset ψ hψ p₀, ∑ p' ∈ stabilizerCoset ψ hψ p₀,
            (tildeCharDist ψ hψ p).toReal * (tildeCharDist ψ hψ p').toReal
        = ∑ p ∈ stabilizerCoset ψ hψ p₀, ∑ p' ∈ stabilizerCoset ψ hψ p₀,
            (if p + p' ∈ stabilizerFinset ψ hψ then
              (tildeCharDist ψ hψ p).toReal * (tildeCharDist ψ hψ p').toReal else 0) := by
          refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun p' hp' ↦ ?_
          rw [mem_stabilizerCoset_iff hψ] at hp hp'
          have hmem : p + p' ∈ stabilizerFinset ψ hψ := by
            rw [mem_stabilizerFinset_iff hψ]
            have hsum : (p₀ + p) + (p₀ + p') = p + p' := by
              calc (p₀ + p) + (p₀ + p') = (p₀ + p₀) + (p + p') := by abel
                _ = p + p' := by rw [pauliLabel_add_self, zero_add]
            rw [← hsum]
            exact (stabilizerGroup ψ hψ).add_mem hp hp'
          simp [hmem]
      _ ≤ ∑ p ∈ stabilizerCoset ψ hψ p₀, ∑ p' : PauliLabel n,
            (if p + p' ∈ stabilizerFinset ψ hψ then
              (tildeCharDist ψ hψ p).toReal * (tildeCharDist ψ hψ p').toReal else 0) := by
          refine Finset.sum_le_sum fun p _ ↦
            Finset.sum_le_univ_sum_of_nonneg fun p' ↦ by split_ifs <;> positivity
      _ ≤ ∑ p : PauliLabel n, ∑ p' : PauliLabel n,
            (if p + p' ∈ stabilizerFinset ψ hψ then
              (tildeCharDist ψ hψ p).toReal * (tildeCharDist ψ hψ p').toReal else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun p ↦
            Finset.sum_nonneg fun p' _ ↦ by split_ifs <;> positivity
  calc ((2 : ℝ) ^ (6 * t))⁻¹
      = (((8 : ℝ) ^ t)⁻¹) ^ 2 := hsq
    _ ≤ (∑ p ∈ stabilizerCoset ψ hψ p₀, (tildeCharDist ψ hψ p).toReal) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcoset_ge 2
    _ ≤ _ := hpair_ge

end Papers.arxiv_2305_15398
