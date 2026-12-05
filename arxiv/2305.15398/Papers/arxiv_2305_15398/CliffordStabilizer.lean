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

public import Papers.arxiv_2305_15398.PauliGroup
public import Mathlib.LinearAlgebra.Basis.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Clifford Group, Stabilizer Subgroups, and Elementary Clifford Gates

This module formalizes:
- The Clifford group $\mathcal{C}_n$ (`cliffordGroup n`) as the subgroup of $U(2^n)$ normalizing
  the Pauli group (Appendix A.1, Eq. (374)), together with its $\mathbb{F}_2$-linear symplectic
  conjugation action on `PauliLabel n` and closure under entrywise complex conjugation,
- The stabilizer subgroup $G_\psi \le \mathbb{P}_n$ (`stabilizerGroup`), its projector
  $\Pi_\psi$ (`stabilizerProj`), and the product-of-generators expansion
  $\prod_{j=1}^m (I + \phi_{g_j} g_j) = 2^m \Pi_\psi$ (Eq. (258) / Eq. (390)),
- Elementary Clifford gates (single-qubit $H$, $S$, $S^\dagger$, Pauli gates, two-qubit
  $\mathrm{CNOT}$, qubit permutations, and block embeddings) used in the constructive diagonalizer.
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-! ### The Clifford group $\mathcal{C}_n$ -/

/-- A unitary $U \in U(2^n)$ belongs to the Clifford group $\mathcal{C}_n$ iff conjugation by $U$
maps every Hermitian Pauli operator to $\pm$ a Hermitian Pauli operator. -/
def IsClifford {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ p : PauliLabel n, ∃ (q : PauliLabel n) (s : ℝ),
    (s = 1 ∨ s = -1) ∧
    (U : Matrix _ _ ℂ)ᴴ * pauliMat p * (U : Matrix _ _ ℂ) = (s : ℂ) • pauliMat q

/-- Equivalence with the textbook normalizer condition Eq. (374): $U^\dagger P U$ lies in the
full signed Pauli group $\{\pm 1, \pm i\}\mathbb{P}_n$ for every $P \in \mathbb{P}_n$. -/
theorem isClifford_iff_normalizer {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsClifford U ↔ ∀ p : PauliLabel n, ∃ (q : PauliLabel n) (c : ℂ),
      (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      (U : Matrix _ _ ℂ)ᴴ * pauliMat p * (U : Matrix _ _ ℂ) = c • pauliMat q := by
  constructor
  · intro h p
    obtain ⟨q, s, hs, heq⟩ := h p
    refine ⟨q, (s : ℂ), ?_, heq⟩
    rcases hs with rfl | rfl <;> simp
  · intro h p
    obtain ⟨q, c, hc, heq⟩ := h p
    have hherm : ((U : Matrix _ _ ℂ)ᴴ * pauliMat p * (U : Matrix _ _ ℂ))ᴴ =
        (U : Matrix _ _ ℂ)ᴴ * pauliMat p * (U : Matrix _ _ ℂ) := by
      simp [Matrix.mul_assoc, conjTranspose_pauliMat]
    rw [heq, conjTranspose_smul, conjTranspose_pauliMat] at hherm
    have hmul := congrArg (fun M ↦ M * pauliMat q) hherm
    simp only [Matrix.smul_mul, pauliMat_mul_self] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨q, 1, Or.inl rfl, by simpa using heq⟩
    · exact ⟨q, -1, Or.inr rfl, by simpa using heq⟩
    · exfalso; have him := congrArg Complex.im h00; simp at him; linarith
    · exfalso; have him := congrArg Complex.im h00; simp at him; linarith

private theorem unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private theorem unitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private theorem isClifford_one (n : ℕ) : IsClifford (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  fun p ↦ ⟨p, 1, Or.inl rfl, by simp⟩

private theorem isClifford_mul {n : ℕ} {U V : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (U * V) := by
  intro p
  obtain ⟨q, s₁, hs₁, heq₁⟩ := hU p
  obtain ⟨r, s₂, hs₂, heq₂⟩ := hV q
  refine ⟨r, s₁ * s₂, ?_, ?_⟩
  · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
  · change ((U : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ))ᴴ * pauliMat p *
        ((U : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ)) = ((s₁ * s₂ : ℝ) : ℂ) • pauliMat r
    calc ((U : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ))ᴴ * pauliMat p *
            ((U : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ))
        = (V : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ)ᴴ * pauliMat p * (U : Matrix _ _ ℂ)) *
            (V : Matrix _ _ ℂ) := by simp [Matrix.mul_assoc]
      _ = (V : Matrix _ _ ℂ)ᴴ * ((s₁ : ℂ) • pauliMat q) * (V : Matrix _ _ ℂ) := by rw [heq₁]
      _ = (s₁ : ℂ) • ((V : Matrix _ _ ℂ)ᴴ * pauliMat q * (V : Matrix _ _ ℂ)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = ((s₁ * s₂ : ℝ) : ℂ) • pauliMat r := by
          rw [heq₂, smul_smul, Complex.ofReal_mul]

private theorem isClifford_inv {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsClifford U) : IsClifford U⁻¹ := by
  choose f s hs heq using hU
  have hUU' := unitary_mul_conjTranspose U
  have hU'U := unitary_conjTranspose_mul U
  have hfinj : Function.Injective f := by
    intro p₁ p₂ hfp
    have h1 := heq p₁
    have h2 := heq p₂
    rw [hfp] at h1
    have htr : (pauliMat p₁ * pauliMat p₂).trace = (s p₁ * s p₂ : ℂ) * (2 ^ n : ℂ) := by
      calc (pauliMat p₁ * pauliMat p₂).trace
          = ((U : Matrix _ _ ℂ)ᴴ * pauliMat p₁ * (U : Matrix _ _ ℂ) *
              ((U : Matrix _ _ ℂ)ᴴ * pauliMat p₂ * (U : Matrix _ _ ℂ))).trace := by
            have hsimp : (U : Matrix _ _ ℂ)ᴴ * pauliMat p₁ * (U : Matrix _ _ ℂ) *
                ((U : Matrix _ _ ℂ)ᴴ * pauliMat p₂ * (U : Matrix _ _ ℂ)) =
                (U : Matrix _ _ ℂ)ᴴ * (pauliMat p₁ * pauliMat p₂) * (U : Matrix _ _ ℂ) := by
              calc _ = (U : Matrix _ _ ℂ)ᴴ * pauliMat p₁ *
                      ((U : Matrix _ _ ℂ) * (U : Matrix _ _ ℂ)ᴴ) * pauliMat p₂ *
                      (U : Matrix _ _ ℂ) := by simp only [Matrix.mul_assoc]
                _ = (U : Matrix _ _ ℂ)ᴴ * (pauliMat p₁ * pauliMat p₂) * (U : Matrix _ _ ℂ) := by
                    rw [hUU', mul_one]; simp only [Matrix.mul_assoc]
            rw [hsimp, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hUU', one_mul]
        _ = (((s p₁ : ℂ) • pauliMat (f p₂)) * ((s p₂ : ℂ) • pauliMat (f p₂))).trace := by
            rw [h1, h2]
        _ = (s p₁ * s p₂ : ℂ) * (2 ^ n : ℂ) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
              trace_pauliMat_mul]
            simp
    rw [trace_pauliMat_mul] at htr
    by_contra hne
    simp only [hne, ↓reduceIte] at htr
    have hnz : (s p₁ * s p₂ : ℂ) * (2 ^ n : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · rcases hs p₁ with h | h <;> rcases hs p₂ with h' | h' <;> simp [h, h']
      · exact pow_ne_zero n (by norm_num)
    exact hnz htr.symm
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  intro q
  obtain ⟨p, rfl⟩ := hfsurj q
  refine ⟨p, s p, hs p, ?_⟩
  have hUinv : ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = U.valᴴ := by
    simp [star_eq_conjTranspose]
  have hsq : (s p : ℂ) * (s p : ℂ) = 1 := by
    rcases hs p with h | h <;> simp [h]
  have hconj : (U : Matrix _ _ ℂ) * ((U : Matrix _ _ ℂ)ᴴ * pauliMat p * (U : Matrix _ _ ℂ)) *
      (U : Matrix _ _ ℂ)ᴴ = pauliMat p := by
    calc (U : Matrix _ _ ℂ) * ((U : Matrix _ _ ℂ)ᴴ * pauliMat p * (U : Matrix _ _ ℂ)) *
            (U : Matrix _ _ ℂ)ᴴ
        = ((U : Matrix _ _ ℂ) * (U : Matrix _ _ ℂ)ᴴ) * pauliMat p *
            ((U : Matrix _ _ ℂ) * (U : Matrix _ _ ℂ)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = pauliMat p := by rw [hUU', one_mul, mul_one]
  rw [heq p, Matrix.mul_smul, Matrix.smul_mul] at hconj
  have hres := congrArg ((s p : ℂ) • ·) hconj
  rw [smul_smul, hsq, one_smul] at hres
  rw [hUinv, Matrix.conjTranspose_conjTranspose]
  exact hres

/-- The Clifford group $\mathcal{C}_n$ as a subgroup of $U(2^n)$. -/
def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := { U | IsClifford U }
  one_mem' := isClifford_one n
  mul_mem' hU hV := isClifford_mul hU hV
  inv_mem' hU := isClifford_inv hU

theorem mem_cliffordGroup_iff {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ cliffordGroup n ↔ IsClifford U := Iff.rfl

theorem mem_cliffordGroup_of_conj {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (h : ∀ p : PauliLabel n, ∃ (q : PauliLabel n) (s : ℝ),
      (s = 1 ∨ s = -1) ∧ U.valᴴ * pauliMat p * U.val = (s : ℂ) • pauliMat q) :
    U ∈ cliffordGroup n := h

/-- Forward conjugation by a Clifford unitary $U \in \mathcal{C}_n$: $U P U^\dagger = \pm Q$. -/
theorem clifford_conj_fwd {n : ℕ} (U : cliffordGroup n) (p : PauliLabel n) :
    ∃ (q : PauliLabel n) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (U.1 : Matrix _ _ ℂ) * pauliMat p * (U.1 : Matrix _ _ ℂ)ᴴ = (s : ℂ) • pauliMat q := by
  have hinv : U.1⁻¹ ∈ cliffordGroup n := (cliffordGroup n).inv_mem U.2
  obtain ⟨q, s, hs, heq⟩ := hinv p
  refine ⟨q, s, hs, ?_⟩
  have hUinv : ((U.1⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = U.1.valᴴ := by
    simp [star_eq_conjTranspose]
  rw [hUinv, Matrix.conjTranspose_conjTranspose] at heq
  exact heq

/-- The Pauli label `q` such that $U^\dagger P_p U = \pm P_q$. -/
noncomputable def cliffordConjLabel {n : ℕ} (U : cliffordGroup n) (p : PauliLabel n) :
    PauliLabel n :=
  (U.2 p).choose

/-- The sign $s \in \{-1, 1\}$ with $U^\dagger P_p U = s P_{\mathrm{cliffordConjLabel}(U, p)}$. -/
noncomputable def cliffordConjSign {n : ℕ} (U : cliffordGroup n) (p : PauliLabel n) : ℝ :=
  (U.2 p).choose_spec.choose

theorem cliffordConjSign_eq_pm_one {n : ℕ} (U : cliffordGroup n) (p : PauliLabel n) :
    cliffordConjSign U p = 1 ∨ cliffordConjSign U p = -1 :=
  (U.2 p).choose_spec.choose_spec.1

theorem cliffordConj_eq {n : ℕ} (U : cliffordGroup n) (p : PauliLabel n) :
    (U.1 : Matrix _ _ ℂ)ᴴ * pauliMat p * (U.1 : Matrix _ _ ℂ) =
      (cliffordConjSign U p : ℂ) • pauliMat (cliffordConjLabel U p) :=
  (U.2 p).choose_spec.choose_spec.2

theorem pauliMat_eq_smul_iff {n : ℕ} {p q : PauliLabel n} {a b : ℂ} (ha : a ≠ 0) :
    a • pauliMat p = b • pauliMat q → p = q ∧ a = b := by
  intro h
  have htr := congrArg (fun M ↦ (M * pauliMat p).trace) h
  simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauliMat_mul, smul_eq_mul, ↓reduceIte] at htr
  by_cases hpq : q = p
  · subst hpq
    simp only [↓reduceIte] at htr
    have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    exact ⟨rfl, mul_right_cancel₀ h2 htr⟩
  · simp only [hpq, ↓reduceIte, mul_zero] at htr
    have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    exact absurd ((mul_eq_zero.mp htr).resolve_right h2) ha

theorem cliffordConjLabel_zero {n : ℕ} (U : cliffordGroup n) :
    cliffordConjLabel U 0 = 0 := by
  have h := cliffordConj_eq U 0
  have hU'U := unitary_conjTranspose_mul U.1
  rw [pauliMat_zero, mul_one, hU'U, ← pauliMat_zero] at h
  have h1 : (1 : ℂ) • pauliMat (0 : PauliLabel n) =
      (cliffordConjSign U 0 : ℂ) • pauliMat (cliffordConjLabel U 0) := by simpa using h
  exact (pauliMat_eq_smul_iff one_ne_zero h1).1.symm

theorem cliffordConjLabel_add {n : ℕ} (U : cliffordGroup n) (p q : PauliLabel n) :
    cliffordConjLabel U (p + q) = cliffordConjLabel U p + cliffordConjLabel U q := by
  have hUU' := unitary_mul_conjTranspose U.1
  have hmul : (U.1 : Matrix _ _ ℂ)ᴴ * (pauliMat p * pauliMat q) * (U.1 : Matrix _ _ ℂ) =
      ((U.1 : Matrix _ _ ℂ)ᴴ * pauliMat p * (U.1 : Matrix _ _ ℂ)) *
        ((U.1 : Matrix _ _ ℂ)ᴴ * pauliMat q * (U.1 : Matrix _ _ ℂ)) := by
    calc _ = (U.1 : Matrix _ _ ℂ)ᴴ * pauliMat p *
            ((U.1 : Matrix _ _ ℂ) * (U.1 : Matrix _ _ ℂ)ᴴ) * pauliMat q *
            (U.1 : Matrix _ _ ℂ) := by rw [hUU', mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [pauliMat_mul p q, Matrix.mul_smul, Matrix.smul_mul, cliffordConj_eq U (p + q),
    cliffordConj_eq U p, cliffordConj_eq U q, Matrix.smul_mul, Matrix.mul_smul,
    pauliMat_mul, smul_smul, smul_smul, smul_smul] at hmul
  have hnz : pauliMulPhase p q * (cliffordConjSign U (p + q) : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact norm_ne_zero_iff.mp (by rw [norm_pauliMulPhase]; norm_num)
    · rcases cliffordConjSign_eq_pm_one U (p + q) with h | h <;> simp [h]
  exact (pauliMat_eq_smul_iff hnz hmul).1

private theorem cliffordConjLabel_injective {n : ℕ} (U : cliffordGroup n) :
    Function.Injective (cliffordConjLabel U) := by
  intro p₁ p₂ h
  have h1 := cliffordConj_eq U p₁
  have h2 := cliffordConj_eq U p₂
  rw [h] at h1
  have hUU' := unitary_mul_conjTranspose U.1
  have hcomb : (cliffordConjSign U p₂ : ℂ) • pauliMat p₁ =
      (cliffordConjSign U p₁ : ℂ) • pauliMat p₂ := by
    have h' : (cliffordConjSign U p₂ : ℂ) •
        ((U.1 : Matrix _ _ ℂ)ᴴ * pauliMat p₁ * (U.1 : Matrix _ _ ℂ)) =
        (cliffordConjSign U p₁ : ℂ) •
          ((U.1 : Matrix _ _ ℂ)ᴴ * pauliMat p₂ * (U.1 : Matrix _ _ ℂ)) := by
      rw [h1, h2, smul_smul, smul_smul, mul_comm]
    have h'' := congrArg (fun M ↦ (U.1 : Matrix _ _ ℂ) * M * (U.1 : Matrix _ _ ℂ)ᴴ) h'
    have hcancel : ∀ M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        (U.1 : Matrix _ _ ℂ) * ((U.1 : Matrix _ _ ℂ)ᴴ * M * (U.1 : Matrix _ _ ℂ)) *
          (U.1 : Matrix _ _ ℂ)ᴴ = M := fun M ↦ by
      calc _ = ((U.1 : Matrix _ _ ℂ) * (U.1 : Matrix _ _ ℂ)ᴴ) * M *
              ((U.1 : Matrix _ _ ℂ) * (U.1 : Matrix _ _ ℂ)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hUU', one_mul, mul_one]
    simpa only [Matrix.mul_smul, Matrix.smul_mul, hcancel] using h''
  have hnz : (cliffordConjSign U p₂ : ℂ) ≠ 0 := by
    rcases cliffordConjSign_eq_pm_one U p₂ with hs | hs <;> simp [hs]
  exact (pauliMat_eq_smul_iff hnz hcomb).1

/-- Conjugation by a Clifford unitary induces an $\mathbb{F}_2$-linear equivalence on
`PauliLabel n`. -/
noncomputable def cliffordConjLinearEquiv {n : ℕ} (U : cliffordGroup n) :
    PauliLabel n ≃ₗ[ZMod 2] PauliLabel n :=
  LinearEquiv.ofBijective
    { toFun := cliffordConjLabel U
      map_add' := cliffordConjLabel_add U
      map_smul' := fun c p ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp [cliffordConjLabel_zero]
        · simp }
    ⟨cliffordConjLabel_injective U,
      Finite.injective_iff_surjective.mp (cliffordConjLabel_injective U)⟩

@[simp] theorem cliffordConjLinearEquiv_apply {n : ℕ} (U : cliffordGroup n) (p : PauliLabel n) :
    cliffordConjLinearEquiv U p = cliffordConjLabel U p := by
  unfold cliffordConjLinearEquiv; rfl

/-- Pure state conjugation: `pureState (unitaryEquiv U ψ) = U * pureState ψ * Uᴴ`. -/
theorem pureState_unitaryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    pureState (unitaryEquiv U ψ) =
      (U : Matrix _ _ ℂ) * pureState ψ * (U : Matrix _ _ ℂ)ᴴ := by
  ext i j
  simp only [pureState_apply, unitaryEquiv_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    mulVec, dotProduct, star_sum, star_mul']
  calc (∑ k, (U : Matrix _ _ ℂ) i k * ψ.ofLp k) *
          ∑ l, star ((U : Matrix _ _ ℂ) j l) * star (ψ.ofLp l)
      = ∑ k, ∑ l, (U : Matrix _ _ ℂ) i k * ψ.ofLp k *
          (star ((U : Matrix _ _ ℂ) j l) * star (ψ.ofLp l)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    _ = ∑ l, (∑ k, (U : Matrix _ _ ℂ) i k * (ψ.ofLp k * star (ψ.ofLp l))) *
          star ((U : Matrix _ _ ℂ) j l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pauli expectation value transforms by conjugation under a Clifford unitary:
$\mathrm{tr}(P (U \psi U^\dagger)) = s(U, P) \mathrm{tr}(P' \psi)$. -/
theorem pauliExpect_clifford {n : ℕ} (U : cliffordGroup n) (ψ : Qubits n) (p : PauliLabel n) :
    pauliExpect (unitaryEquiv U.1 ψ) p =
      cliffordConjSign U p * pauliExpect ψ (cliffordConjLabel U p) := by
  have htr : (pauliMat p * pureState (unitaryEquiv U.1 ψ)).trace =
      (cliffordConjSign U p : ℂ) * (pauliMat (cliffordConjLabel U p) * pureState ψ).trace := by
    rw [pureState_unitaryEquiv]
    calc (pauliMat p * ((U.1 : Matrix _ _ ℂ) * pureState ψ * (U.1 : Matrix _ _ ℂ)ᴴ)).trace
        = ((pauliMat p * (U.1 : Matrix _ _ ℂ) * pureState ψ) * (U.1 : Matrix _ _ ℂ)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((U.1 : Matrix _ _ ℂ)ᴴ * (pauliMat p * (U.1 : Matrix _ _ ℂ) * pureState ψ)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((U.1 : Matrix _ _ ℂ)ᴴ * pauliMat p * (U.1 : Matrix _ _ ℂ)) * pureState ψ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (cliffordConjSign U p : ℂ) * (pauliMat (cliffordConjLabel U p) * pureState ψ).trace := by
            rw [cliffordConj_eq U p, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState] at htr
  exact_mod_cast htr

/-- Every Pauli operator lies in the Clifford group. -/
theorem pauliMat_mem_cliffordGroup {n : ℕ} (p : PauliLabel n) :
    (⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ : Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈
      cliffordGroup n := by
  intro q
  refine ⟨q, (-1 : ℝ) ^ (sympForm p q).val, ?_, ?_⟩
  · rcases zmod2_eq_zero_or_one (sympForm p q) with h | h <;> rw [h]
    · left; simp
    · right; simp [ZMod.val_one]
  · change (pauliMat p)ᴴ * pauliMat q * pauliMat p = _
    rw [conjTranspose_pauliMat, pauliMat_mul_comm p q, Matrix.smul_mul, Matrix.mul_assoc,
      pauliMat_mul_self, mul_one]
    push_cast
    rfl

/-- Scalar phase matrices $c \cdot I$ with $c \bar{c} = 1$ belong to the Clifford group. -/
theorem scalar_mem_cliffordGroup {n : ℕ} (c : ℂ) (hc : c * star c = 1) :
    (⟨c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      change (c • 1) * (c • 1)ᴴ = 1
      rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul,
        smul_smul, hc, one_smul]⟩ : Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordGroup n := by
  intro p
  refine ⟨p, 1, Or.inl rfl, ?_⟩
  change (c • 1)ᴴ * pauliMat p * (c • 1) = (1 : ℂ) • pauliMat p
  rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one,
    smul_smul, hc]

/-- Entrywise complex conjugation of a unitary matrix. -/
noncomputable def conjUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup ι ℂ :=
  ⟨(U : Matrix ι ι ℂ).map (starRingEnd ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have h := Matrix.mem_unitaryGroup_iff.mp U.2
    ext i j
    have hij := congrArg (starRingEnd ℂ) (congrFun (congrFun h i) j)
    simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, Complex.star_def] using hij⟩

@[simp] theorem conjUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (i j : ι) :
    (conjUnitary U : Matrix ι ι ℂ) i j = star ((U : Matrix ι ι ℂ) i j) := by
  unfold conjUnitary; rfl

/-- The Clifford group is closed under entrywise complex conjugation. -/
theorem conjUnitary_mem_cliffordGroup {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : U ∈ cliffordGroup n) : conjUnitary U ∈ cliffordGroup n := by
  intro p
  obtain ⟨q, s, hs, heq⟩ := hU p
  refine ⟨q, (-1 : ℝ) ^ yCount p * s * (-1 : ℝ) ^ yCount q, ?_, ?_⟩
  · have hp : (-1 : ℝ) ^ yCount p = 1 ∨ (-1 : ℝ) ^ yCount p = -1 := by
      rcases Nat.even_or_odd (yCount p) with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [hk, ← two_mul, pow_mul]; norm_num
      · right; rw [hk, pow_add, pow_mul]; norm_num
    have hq : (-1 : ℝ) ^ yCount q = 1 ∨ (-1 : ℝ) ^ yCount q = -1 := by
      rcases Nat.even_or_odd (yCount q) with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [hk, ← two_mul, pow_mul]; norm_num
      · right; rw [hk, pow_add, pow_mul]; norm_num
    rcases hp with h1 | h1 <;> rcases hs with h2 | h2 <;> rcases hq with h3 | h3 <;>
      simp [h1, h2, h3]
  · have hmap := congrArg (fun M : Matrix _ _ ℂ ↦ M.map (starRingEnd ℂ)) heq
    have hmap_lhs : ((U : Matrix _ _ ℂ)ᴴ * pauliMat p * (U : Matrix _ _ ℂ)).map (starRingEnd ℂ) =
        (conjUnitary U : Matrix _ _ ℂ)ᴴ * (pauliMat p).map (starRingEnd ℂ) *
          (conjUnitary U : Matrix _ _ ℂ) := by
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmap_lhs, pauliMat_conj p] at hmap
    have hmap_rhs : ((s : ℂ) • pauliMat q).map (starRingEnd ℂ) =
        (s : ℂ) • (pauliMat q).map (starRingEnd ℂ) := by
      ext i j; simp [Complex.conj_ofReal]
    rw [hmap_rhs, pauliMat_conj q, smul_smul, Matrix.mul_smul, Matrix.smul_mul] at hmap
    have hinv : ((-1 : ℂ) ^ yCount p) * ((-1 : ℂ) ^ yCount p) = 1 := by
      rw [← mul_pow]; norm_num
    have hres := congrArg (((-1 : ℂ) ^ yCount p) • ·) hmap
    rw [smul_smul, hinv, one_smul, smul_smul] at hres
    convert hres using 2
    push_cast
    ring

/-! ### Stabilizer group $G_\psi$ and projector $\Pi_\psi$ -/

private theorem sympForm_eq_zero_of_abs_pauliExpect_eq_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {p q : PauliLabel n} (hp : |pauliExpect ψ p| = 1) (hq : |pauliExpect ψ q| = 1) :
    sympForm p q = 0 := by
  have hpm := pauliMat_mulVec_of_abs_pauliExpect_eq_one hψ hp
  have hqm := pauliMat_mulVec_of_abs_pauliExpect_eq_one hψ hq
  have hmul : (pauliMat p * pauliMat q) *ᵥ ψ.ofLp =
      ((pauliExpect ψ p * pauliExpect ψ q : ℝ) : ℂ) • ψ.ofLp := by
    rw [← mulVec_mulVec, hqm, mulVec_smul, hpm, smul_smul, Complex.ofReal_mul, mul_comm]
  have hmul' : (pauliMat q * pauliMat p) *ᵥ ψ.ofLp =
      ((pauliExpect ψ p * pauliExpect ψ q : ℝ) : ℂ) • ψ.ofLp := by
    rw [← mulVec_mulVec, hpm, mulVec_smul, hqm, smul_smul, Complex.ofReal_mul]
  rw [pauliMat_mul_comm p q, smul_mulVec, hmul'] at hmul
  rcases zmod2_eq_zero_or_one (sympForm p q) with h0 | h1
  · exact h0
  · exfalso
    rw [h1, ZMod.val_one, pow_one, neg_smul, one_smul] at hmul
    have hzero : ((2 : ℂ) * ((pauliExpect ψ p * pauliExpect ψ q : ℝ) : ℂ)) • ψ.ofLp = 0 := by
      ext i
      have hi := congrFun hmul i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination -hi
    have hψne : ψ.ofLp ≠ 0 := fun h0 ↦ by
      have hψ0 : ψ = 0 := by ext i; exact congrFun h0 i
      have : ‖ψ‖ = 0 := by rw [hψ0, norm_zero]
      linarith
    have hcoeff : (2 : ℂ) * ((pauliExpect ψ p * pauliExpect ψ q : ℝ) : ℂ) ≠ 0 := by
      apply mul_ne_zero (by norm_num)
      rw [Complex.ofReal_ne_zero]
      exact mul_ne_zero (abs_ne_zero.mp (by rw [hp]; norm_num))
        (abs_ne_zero.mp (by rw [hq]; norm_num))
    exact hψne ((smul_eq_zero.mp hzero).resolve_left hcoeff)

/-- The stabilizer subgroup $G_\psi = \{P \in \mathbb{P}_n \mid P|\psi\rangle = \pm|\psi\rangle\}$
of a unit $n$-qubit state $|\psi\rangle$, as an $\mathbb{F}_2$-subspace of `PauliLabel n`. -/
noncomputable def stabilizerGroup {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    Submodule (ZMod 2) (PauliLabel n) where
  carrier := { p | |pauliExpect ψ p| = 1 }
  zero_mem' := by simp [pauliExpect_zero hψ]
  add_mem' {p q} hp hq := by
    have hpm := pauliMat_mulVec_of_abs_pauliExpect_eq_one hψ hp
    have hqm := pauliMat_mulVec_of_abs_pauliExpect_eq_one hψ hq
    have hcomm := sympForm_eq_zero_of_abs_pauliExpect_eq_one hψ hp hq
    have hmul : (pauliMat p * pauliMat q) *ᵥ ψ.ofLp =
        ((pauliExpect ψ p * pauliExpect ψ q : ℝ) : ℂ) • ψ.ofLp := by
      rw [← mulVec_mulVec, hqm, mulVec_smul, hpm, smul_smul, Complex.ofReal_mul, mul_comm]
    rw [pauliMat_mul p q, smul_mulVec] at hmul
    rcases pauliMulPhase_eq_pm_one_of_sympForm_eq_zero hcomm with hph | hph
    · rw [hph, one_smul] at hmul
      rw [Set.mem_ofPred_eq, pauliExpect_eq_pm_one_iff hψ]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hp with hp1 | hp1 <;>
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hq with hq1 | hq1
      · left; simpa [hp1, hq1] using hmul
      · right; simpa [hp1, hq1] using hmul
      · right; simpa [hp1, hq1] using hmul
      · left; simpa [hp1, hq1] using hmul
    · rw [hph, neg_smul, one_smul] at hmul
      have hmul2 : pauliMat (p + q) *ᵥ ψ.ofLp =
          -(((pauliExpect ψ p * pauliExpect ψ q : ℝ) : ℂ) • ψ.ofLp) := neg_eq_iff_eq_neg.mp hmul
      rw [Set.mem_ofPred_eq, pauliExpect_eq_pm_one_iff hψ]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hp with hp1 | hp1 <;>
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hq with hq1 | hq1
      · right; simpa [hp1, hq1] using hmul2
      · left; simpa [hp1, hq1] using hmul2
      · left; simpa [hp1, hq1] using hmul2
      · right; simpa [hp1, hq1] using hmul2
  smul_mem' c {p} hp := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp [pauliExpect_zero hψ]
    · simpa using hp

theorem mem_stabilizerGroup_iff {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) {p : PauliLabel n} :
    p ∈ stabilizerGroup ψ hψ ↔ |pauliExpect ψ p| = 1 := Iff.rfl

/-- Every stabilizer group $G_\psi$ is isotropic (all elements commute pairwise). -/
theorem stabilizerGroup_isotropic {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    stabilizerGroup ψ hψ ≤ sympOrtho (stabilizerGroup ψ hψ) :=
  fun _ hp ↦ mem_sympOrtho_iff.mpr fun _ hq ↦
    sympForm_eq_zero_of_abs_pauliExpect_eq_one hψ hp hq

/-- The stabilizer dimension satisfies $m = \dim_{\mathbb{F}_2} G_\psi \le n$. -/
theorem finrank_stabilizerGroup_le {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) ≤ n :=
  finrank_le_of_isotropic (stabilizerGroup_isotropic ψ hψ)

/-- Upper bound $|G_\psi| \le 2^n = d$. -/
theorem natCard_stabilizerGroup_le {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    Nat.card (stabilizerGroup ψ hψ) ≤ 2 ^ n := by
  rw [natCard_submodule_pauliLabel]
  exact Nat.pow_le_pow_right (by norm_num) (finrank_stabilizerGroup_le ψ hψ)

/-- The signed Pauli operator $\phi_g g$ satisfies the homomorphism law
$(\phi_g g)(\phi_h h) = \phi_{g+h}(g+h)$ on $G_\psi$. -/
theorem signed_pauliMat_mul {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {g h : PauliLabel n} (hg : g ∈ stabilizerGroup ψ hψ) (hh : h ∈ stabilizerGroup ψ hψ) :
    ((pauliExpect ψ g : ℂ) • pauliMat g) * ((pauliExpect ψ h : ℂ) • pauliMat h) =
      (pauliExpect ψ (g + h) : ℂ) • pauliMat (g + h) := by
  have hgm := pauliMat_mulVec_of_abs_pauliExpect_eq_one hψ hg
  have hhm := pauliMat_mulVec_of_abs_pauliExpect_eq_one hψ hh
  have hgh : g + h ∈ stabilizerGroup ψ hψ := (stabilizerGroup ψ hψ).add_mem hg hh
  have hghm := pauliMat_mulVec_of_abs_pauliExpect_eq_one hψ hgh
  have hsq : ∀ {p : PauliLabel n}, p ∈ stabilizerGroup ψ hψ →
      (pauliExpect ψ p : ℂ) * (pauliExpect ψ p : ℂ) = 1 := by
    intro p hp
    have : pauliExpect ψ p ^ 2 = 1 := by rw [← sq_abs, hp]; norm_num
    exact_mod_cast (by simpa [sq] using this)
  have h1 : (((pauliExpect ψ g : ℂ) • pauliMat g) * ((pauliExpect ψ h : ℂ) • pauliMat h)) *ᵥ
      ψ.ofLp = ψ.ofLp := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_mulVec, ← mulVec_mulVec, hhm,
      mulVec_smul, hgm, smul_smul, smul_smul]
    have hcoeff : (pauliExpect ψ g : ℂ) * (pauliExpect ψ h : ℂ) *
        (pauliExpect ψ h : ℂ) * (pauliExpect ψ g : ℂ) = 1 := by
      calc _ = ((pauliExpect ψ g : ℂ) * (pauliExpect ψ g : ℂ)) *
              ((pauliExpect ψ h : ℂ) * (pauliExpect ψ h : ℂ)) := by ring
        _ = 1 := by rw [hsq hg, hsq hh, mul_one]
    rw [hcoeff, one_smul]
  have hLHS : ((pauliExpect ψ g : ℂ) • pauliMat g) * ((pauliExpect ψ h : ℂ) • pauliMat h) =
      ((pauliExpect ψ g : ℂ) * (pauliExpect ψ h : ℂ) * pauliMulPhase g h) • pauliMat (g + h) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliMat_mul, smul_smul]
  rw [hLHS] at h1 ⊢
  rw [smul_mulVec, hghm, smul_smul] at h1
  have hψne : ψ.ofLp ≠ 0 := fun h0 ↦ by
    have hψ0 : ψ = 0 := by ext i; exact congrFun h0 i
    have : ‖ψ‖ = 0 := by rw [hψ0, norm_zero]
    linarith
  have hscalar : ((pauliExpect ψ g : ℂ) * (pauliExpect ψ h : ℂ) * pauliMulPhase g h) *
      (pauliExpect ψ (g + h) : ℂ) = 1 := by
    have hsub : (((pauliExpect ψ g : ℂ) * (pauliExpect ψ h : ℂ) * pauliMulPhase g h) *
        (pauliExpect ψ (g + h) : ℂ) - 1) • ψ.ofLp = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hψne)
  have heq : (pauliExpect ψ g : ℂ) * (pauliExpect ψ h : ℂ) * pauliMulPhase g h =
      (pauliExpect ψ (g + h) : ℂ) := by
    calc (pauliExpect ψ g : ℂ) * (pauliExpect ψ h : ℂ) * pauliMulPhase g h
        = ((pauliExpect ψ g : ℂ) * (pauliExpect ψ h : ℂ) * pauliMulPhase g h) *
            ((pauliExpect ψ (g + h) : ℂ) * (pauliExpect ψ (g + h) : ℂ)) := by
              rw [hsq hgh, mul_one]
      _ = (((pauliExpect ψ g : ℂ) * (pauliExpect ψ h : ℂ) * pauliMulPhase g h) *
            (pauliExpect ψ (g + h) : ℂ)) * (pauliExpect ψ (g + h) : ℂ) := by ring
      _ = (pauliExpect ψ (g + h) : ℂ) := by rw [hscalar, one_mul]
  rw [heq]

/-- Any Pauli operator $P$ with nonzero expectation $\mathrm{tr}(P \psi) \neq 0$ commutes with
every element of $G_\psi$. -/
theorem mem_sympOrtho_stabilizerGroup_of_pauliExpect_ne_zero {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {p : PauliLabel n} (hp : pauliExpect ψ p ≠ 0) :
    p ∈ sympOrtho (stabilizerGroup ψ hψ) := by
  rw [mem_sympOrtho_iff]
  intro g hg
  rcases zmod2_eq_zero_or_one (sympForm p g) with h0 | h1
  · exact h0
  · exfalso
    have htr : (pauliMat p * pureState ψ).trace = -(pauliMat p * pureState ψ).trace := by
      have hgψ : pauliMat g * pureState ψ * pauliMat g = pureState ψ := by
        rw [pauliMat_mul_pureState_of_abs_pauliExpect_eq_one hψ hg]
        have hconj := congrArg Matrix.conjTranspose
          (pauliMat_mul_pureState_of_abs_pauliExpect_eq_one hψ hg)
        rw [conjTranspose_mul, conjTranspose_pauliMat, (posSemidef_pureState ψ).isHermitian.eq,
          conjTranspose_smul, (posSemidef_pureState ψ).isHermitian.eq] at hconj
        rw [Matrix.smul_mul, hconj, smul_smul]
        have hg2 : (pauliExpect ψ g : ℂ) * star (pauliExpect ψ g : ℂ) = 1 := by
          have : pauliExpect ψ g ^ 2 = 1 := by rw [← sq_abs, hg]; norm_num
          simp only [Complex.star_def, Complex.conj_ofReal]
          exact_mod_cast (by simpa [sq] using this)
        rw [hg2, one_smul]
      calc (pauliMat p * pureState ψ).trace
          = (pauliMat p * (pauliMat g * pureState ψ * pauliMat g)).trace := by rw [hgψ]
        _ = ((pauliMat g * pauliMat p * pauliMat g) * pureState ψ).trace := by
            calc (pauliMat p * (pauliMat g * pureState ψ * pauliMat g)).trace
                = ((pauliMat p * pauliMat g * pureState ψ) * pauliMat g).trace := by
                    simp only [Matrix.mul_assoc]
              _ = (pauliMat g * (pauliMat p * pauliMat g * pureState ψ)).trace :=
                    Matrix.trace_mul_comm _ _
              _ = ((pauliMat g * pauliMat p * pauliMat g) * pureState ψ).trace := by
                    simp only [Matrix.mul_assoc]
        _ = ((-(pauliMat p)) * pureState ψ).trace := by
            rw [pauliMat_mul_comm g p, sympForm_comm g p, h1, ZMod.val_one, pow_one]
            simp [Matrix.mul_assoc, pauliMat_mul_self]
        _ = -(pauliMat p * pureState ψ).trace := by simp
    rw [trace_pauliMat_mul_pureState] at htr
    have hre := congrArg Complex.re htr
    simp at hre
    exact hp (by linarith)

/-- Under a Clifford unitary $U \in \mathcal{C}_n$, the stabilizer group transforms via
conjugation: $G_{U \psi} = U G_\psi U^\dagger$. -/
theorem mem_stabilizerGroup_clifford {n : ℕ} (U : cliffordGroup n) {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (p : PauliLabel n) :
    p ∈ stabilizerGroup (unitaryEquiv U.1 ψ) (by rw [(unitaryEquiv U.1).norm_map, hψ]) ↔
      cliffordConjLabel U p ∈ stabilizerGroup ψ hψ := by
  simp only [mem_stabilizerGroup_iff, pauliExpect_clifford, abs_mul]
  have hs : |cliffordConjSign U p| = 1 := by
    rcases cliffordConjSign_eq_pm_one U p with h | h <;> simp [h]
  rw [hs, one_mul]

/-- The stabilizer dimension is invariant under Clifford unitaries. -/
theorem finrank_stabilizerGroup_clifford {n : ℕ} (U : cliffordGroup n) {ψ : Qubits n}
    (hψ : ‖ψ‖ = 1) :
    Module.finrank (ZMod 2)
      (stabilizerGroup (unitaryEquiv U.1 ψ) (by rw [(unitaryEquiv U.1).norm_map, hψ])) =
      Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) := by
  let e := cliffordConjLinearEquiv U
  have hmap : (stabilizerGroup (unitaryEquiv U.1 ψ)
      (by rw [(unitaryEquiv U.1).norm_map, hψ])).map (e : PauliLabel n →ₗ[ZMod 2] PauliLabel n) =
      stabilizerGroup ψ hψ := by
    ext q
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (mem_stabilizerGroup_clifford U hψ p).mp hp
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      rw [mem_stabilizerGroup_clifford U hψ]
      have hre : cliffordConjLabel U (e.symm q) = q := by
        rw [← cliffordConjLinearEquiv_apply U]
        exact e.apply_symm_apply q
      rw [hre]
      exact hq
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq e _).symm

/-- The finset of elements of the stabilizer group $G_\psi$. -/
noncomputable def stabilizerFinset {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    Finset (PauliLabel n) := by
  classical
  exact Finset.univ.filter fun p ↦ p ∈ stabilizerGroup ψ hψ

theorem mem_stabilizerFinset_iff {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) {p : PauliLabel n} :
    p ∈ stabilizerFinset ψ hψ ↔ p ∈ stabilizerGroup ψ hψ := by
  classical
  simp [stabilizerFinset]

theorem card_stabilizerFinset {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (stabilizerFinset ψ hψ).card = Nat.card (stabilizerGroup ψ hψ) := by
  classical
  rw [Nat.card_eq_fintype_card, stabilizerFinset]
  exact (Fintype.card_subtype _).symm

/-- The projector $\Pi_\psi = |G_\psi|^{-1} \sum_{g \in G_\psi} \phi_g g$ onto the stabilizer
group $G_\psi$. -/
noncomputable def stabilizerProj {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((Nat.card (stabilizerGroup ψ hψ) : ℂ)⁻¹) •
    ∑ g ∈ stabilizerFinset ψ hψ, (pauliExpect ψ g : ℂ) • pauliMat g

theorem stabilizerProj_eq_avg {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    stabilizerProj ψ hψ = ((Nat.card (stabilizerGroup ψ hψ) : ℂ)⁻¹) •
      ∑ g ∈ stabilizerFinset ψ hψ, (pauliExpect ψ g : ℂ) • pauliMat g := by
  unfold stabilizerProj; rfl

/-- The stabilizer projector is Hermitian. -/
theorem stabilizerProj_isHermitian {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (stabilizerProj ψ hψ).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerProj, conjTranspose_smul, conjTranspose_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [conjTranspose_smul, conjTranspose_pauliMat]
    simp [Complex.conj_ofReal]

/-- The stabilizer projector is idempotent ($\Pi_\psi^2 = \Pi_\psi$). -/
theorem stabilizerProj_mul_self {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    stabilizerProj ψ hψ * stabilizerProj ψ hψ = stabilizerProj ψ hψ := by
  classical
  rw [stabilizerProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hinner : ∀ g ∈ stabilizerFinset ψ hψ,
      ((pauliExpect ψ g : ℂ) • pauliMat g) *
        (∑ h ∈ stabilizerFinset ψ hψ, (pauliExpect ψ h : ℂ) • pauliMat h) =
        ∑ h ∈ stabilizerFinset ψ hψ, (pauliExpect ψ h : ℂ) • pauliMat h := by
    intro g hg
    rw [Finset.mul_sum]
    have hg' : g ∈ stabilizerGroup ψ hψ := (mem_stabilizerFinset_iff hψ).mp hg
    have hrew : ∑ h ∈ stabilizerFinset ψ hψ,
        ((pauliExpect ψ g : ℂ) • pauliMat g) * ((pauliExpect ψ h : ℂ) • pauliMat h) =
        ∑ h ∈ stabilizerFinset ψ hψ,
          (pauliExpect ψ (g + h) : ℂ) • pauliMat (g + h) :=
      Finset.sum_congr rfl fun h hh ↦
        signed_pauliMat_mul hψ hg' ((mem_stabilizerFinset_iff hψ).mp hh)
    rw [hrew]
    refine Finset.sum_nbij (g + ·) ?_ ?_ ?_ ?_
    · intro h hh
      rw [mem_stabilizerFinset_iff hψ] at hh ⊢
      exact (stabilizerGroup ψ hψ).add_mem hg' hh
    · intro h₁ _ h₂ _ hEq; exact add_left_cancel hEq
    · intro h hh
      refine ⟨g + h, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_stabilizerFinset_iff hψ] at hh ⊢
        exact (stabilizerGroup ψ hψ).add_mem hg' hh
      · dsimp only; rw [← add_assoc, pauliLabel_add_self, zero_add]
    · intro _ _; rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_stabilizerFinset,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hpos : 0 < Nat.card (stabilizerGroup ψ hψ) := by
    rw [natCard_submodule_pauliLabel]; positivity
  have hne : (Nat.card (stabilizerGroup ψ hψ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hne]

/-- The stabilizer projector fixes the state: $\Pi_\psi \psi = \psi$. -/
theorem stabilizerProj_mul_pureState {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    stabilizerProj ψ hψ * pureState ψ = pureState ψ := by
  rw [stabilizerProj, Matrix.smul_mul, Finset.sum_mul]
  have hterm : ∀ g ∈ stabilizerFinset ψ hψ,
      ((pauliExpect ψ g : ℂ) • pauliMat g) * pureState ψ = pureState ψ := by
    intro g hg
    have hg' : g ∈ stabilizerGroup ψ hψ := (mem_stabilizerFinset_iff hψ).mp hg
    rw [Matrix.smul_mul, pauliMat_mul_pureState_of_abs_pauliExpect_eq_one hψ hg', smul_smul]
    have hg2 : (pauliExpect ψ g : ℂ) * (pauliExpect ψ g : ℂ) = 1 := by
      have : pauliExpect ψ g ^ 2 = 1 := by rw [← sq_abs, hg']; norm_num
      exact_mod_cast (by simpa [sq] using this)
    rw [hg2, one_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_stabilizerFinset,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hpos : 0 < Nat.card (stabilizerGroup ψ hψ) := by
    rw [natCard_submodule_pauliLabel]; positivity
  have hne : (Nat.card (stabilizerGroup ψ hψ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [inv_mul_cancel₀ hne, one_smul]

/-- Product-of-generators identity (Eq. (258) / Eq. (390)): for any $\mathbb{F}_2$-basis
$g_1, \dots, g_m$ of $G_\psi$,
$\prod_{j=1}^m (I + \phi_{g_j} g_j) = 2^m \Pi_\psi$. -/
theorem prod_one_add_generator_eq {n m : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (b : Module.Basis (Fin m) (ZMod 2) (stabilizerGroup ψ hψ)) :
    (List.finRange m).foldr
      (fun j acc ↦ (1 + (pauliExpect ψ (b j).1 : ℂ) • pauliMat (b j).1) * acc) 1 =
      (2 ^ m : ℂ) • stabilizerProj ψ hψ := by
  classical
  have hcard : Nat.card (stabilizerGroup ψ hψ) = 2 ^ m := by
    rw [natCard_submodule_pauliLabel, Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [stabilizerProj, smul_smul, hcard, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero m (by norm_num)
  rw [mul_inv_cancel₀ h2, one_smul]
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      l.foldr (fun j acc ↦ (1 + (pauliExpect ψ (b j).1 : ℂ) • pauliMat (b j).1) * acc) 1 =
        ∑ c : { j : Fin m // j ∈ l } → ZMod 2,
          (pauliExpect ψ (∑ j : { j : Fin m // j ∈ l }, c j • b j.1).1 : ℂ) •
            pauliMat (∑ j : { j : Fin m // j ∈ l }, c j • b j.1).1 := by
    intro l
    induction l with
    | nil =>
        intro _
        rw [List.foldr_nil]
        have : Unique ({ j : Fin m // j ∈ ([] : List (Fin m)) } → ZMod 2) :=
          ⟨⟨fun x ↦ absurd x.2 List.not_mem_nil⟩,
            fun f ↦ funext fun x ↦ absurd x.2 List.not_mem_nil⟩
        have hzero : ∀ c : { j : Fin m // j ∈ ([] : List (Fin m)) } → ZMod 2,
            (∑ j : { j : Fin m // j ∈ ([] : List (Fin m)) }, c j • b j.1) = 0 :=
          fun _ ↦ Finset.sum_eq_zero fun x _ ↦ absurd x.2 List.not_mem_nil
        simp_rw [hzero]
        rw [Fintype.sum_unique]
        simp [pauliExpect_zero hψ]
    | cons a t ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldr_cons, ih hnd.2, add_mul, one_mul, Finset.mul_sum]
        have hmul : ∀ c : { j : Fin m // j ∈ t } → ZMod 2,
            ((pauliExpect ψ (b a).1 : ℂ) • pauliMat (b a).1) *
              ((pauliExpect ψ (∑ j : { j : Fin m // j ∈ t }, c j • b j.1).1 : ℂ) •
                pauliMat (∑ j : { j : Fin m // j ∈ t }, c j • b j.1).1) =
              (pauliExpect ψ (b a + ∑ j : { j : Fin m // j ∈ t }, c j • b j.1).1 : ℂ) •
                pauliMat (b a + ∑ j : { j : Fin m // j ∈ t }, c j • b j.1).1 := fun c ↦
          signed_pauliMat_mul hψ (b a).2 (∑ j, c j • b j.1).2
        simp_rw [hmul]
        let eqv : ({ j : Fin m // j ∈ a :: t } → ZMod 2) ≃
            ZMod 2 × ({ j : Fin m // j ∈ t } → ZMod 2) :=
          { toFun := fun c ↦ (c ⟨a, List.mem_cons_self⟩,
              fun j ↦ c ⟨j.1, List.mem_cons_of_mem a j.2⟩)
            invFun := fun ⟨c₀, c'⟩ j ↦
              if h : j.1 = a then c₀ else c' ⟨j.1, (List.mem_cons.mp j.2).resolve_left h⟩
            left_inv := fun c ↦ by
              funext ⟨j, hj⟩
              by_cases hja : j = a
              · subst hja; simp
              · simp [hja]
            right_inv := fun ⟨c₀, c'⟩ ↦ by
              ext
              · simp
              · next j =>
                have hjne : j.1 ≠ a := fun h ↦ hnd.1 (h ▸ j.2)
                simp [hjne] }
        have hsum_split : ∀ c : { j : Fin m // j ∈ a :: t } → ZMod 2,
            (∑ j : { j : Fin m // j ∈ a :: t }, c j • b j.1) =
              (eqv c).1 • b a + ∑ j : { j : Fin m // j ∈ t }, (eqv c).2 j • b j.1 := by
          intro c
          have hmem_a : (⟨a, List.mem_cons_self⟩ : { j : Fin m // j ∈ a :: t }) ∈ Finset.univ :=
            Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hmem_a]
          congr 1
          symm
          refine Finset.sum_nbij (fun j : { j : Fin m // j ∈ t } ↦
            (⟨j.1, List.mem_cons_of_mem a j.2⟩ : { j : Fin m // j ∈ a :: t })) ?_ ?_ ?_ ?_
          · intro j _
            refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
            have hja : j.1 = a := congrArg Subtype.val h
            exact hnd.1 (hja ▸ j.2)
          · intro j₁ _ j₂ _ h
            dsimp only at h
            exact Subtype.ext (Subtype.mk.inj h)
          · intro x hx
            have hne : x.1 ≠ a := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
            exact ⟨⟨x.1, (List.mem_cons.mp x.2).resolve_left hne⟩, Finset.mem_univ _, rfl⟩
          · intro j _; rfl
        rw [Fintype.sum_equiv eqv _ (fun p : ZMod 2 × ({ j : Fin m // j ∈ t } → ZMod 2) ↦
            (pauliExpect ψ (p.1 • b a + ∑ j : { j : Fin m // j ∈ t }, p.2 j • b j.1).1 : ℂ) •
              pauliMat (p.1 • b a + ∑ j : { j : Fin m // j ∈ t }, p.2 j • b j.1).1)]
        · rw [Fintype.sum_prod_type]
          have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          have h2sum : ∑ x : ZMod 2, ∑ c : { j : Fin m // j ∈ t } → ZMod 2,
              (pauliExpect ψ (x • b a + ∑ j, c j • b j.1).1 : ℂ) •
                pauliMat (x • b a + ∑ j, c j • b j.1).1 =
              (∑ c : { j : Fin m // j ∈ t } → ZMod 2,
                (pauliExpect ψ (∑ j, c j • b j.1).1 : ℂ) •
                  pauliMat (∑ j, c j • b j.1).1) +
              (∑ c : { j : Fin m // j ∈ t } → ZMod 2,
                (pauliExpect ψ (b a + ∑ j, c j • b j.1).1 : ℂ) •
                  pauliMat (b a + ∑ j, c j • b j.1).1) := by
            rw [huniv, Finset.sum_pair (by decide)]
            simp
          exact h2sum.symm
        · intro c; rw [hsum_split c]
  rw [hfold (List.finRange m) (List.nodup_finRange m)]
  let eAll : ({ j : Fin m // j ∈ List.finRange m } → ZMod 2) ≃ (Fin m → ZMod 2) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv fun j ↦ List.mem_finRange j) (Equiv.refl _)
  let eBasis : (Fin m → ZMod 2) ≃ stabilizerGroup ψ hψ := b.equivFun.symm.toEquiv
  let eFinset : stabilizerGroup ψ hψ ≃ { p : PauliLabel n // p ∈ stabilizerFinset ψ hψ } :=
    { toFun := fun g ↦ ⟨g.1, (mem_stabilizerFinset_iff hψ).mpr g.2⟩
      invFun := fun g ↦ ⟨g.1, (mem_stabilizerFinset_iff hψ).mp g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort (stabilizerFinset ψ hψ)]
  refine Fintype.sum_equiv ((eAll.trans eBasis).trans eFinset) _ _ fun c ↦ ?_
  have hsum : (∑ j : { j : Fin m // j ∈ List.finRange m }, c j • b j.1).1 =
      (((eAll.trans eBasis).trans eFinset) c).1 := by
    simp only [Equiv.trans_apply, eFinset, eBasis, LinearEquiv.coe_toEquiv,
      Module.Basis.equivFun_symm_apply, Equiv.coe_fn_mk]
    congr 1
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun j ↦ List.mem_finRange j) _ _ fun j ↦ by
      simp [eAll]
  rw [hsum]

end Papers.arxiv_2305_15398
