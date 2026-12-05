module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09956.GraphStates
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilizer states and local Clifford equivalence to graph states

Formalizes multi-qubit Pauli operators, stabilizer states, and the Van den Nest–Dehaene–De Moor
(2004) theorem that every stabilizer state is locally Clifford equivalent to a graph state,
required for Section 5 Proposition 4 of Nathan Claudet, Mehdi Mhalla, and Simon Perdrix,
*Small $k$-pairable states* (`arXiv:2309.09956`, `main.tex:468-472`).

## Main definitions

* `Papers.arxiv_2309_09956.pauliSingle`: Hermitian single-qubit Pauli indexed by `(x, z) ∈ 𝔽₂²`.
* `Papers.arxiv_2309_09956.pauliTensor`: Hermitian multi-qubit Pauli
  `⊗_v pauliSingle (x v) (z v)`.
* `Papers.arxiv_2309_09956.sympInner`: binary symplectic inner product on `(V → ZMod 2)²`.
* `Papers.arxiv_2309_09956.IsStabilizerState`: canonical definition of an `n`-qubit stabilizer
  state via an `n`-dimensional isotropic Pauli stabilizer subspace fixing `ψ`.

## Main results

* `Papers.arxiv_2309_09956.isStabilizerState_graphState`: every graph state `|G⟩` is a
  stabilizer state.
* `Papers.arxiv_2309_09956.exists_graphState_localClifford_of_isStabilizerState`: Van den Nest
  et al. (2004) Theorem 1 — every stabilizer state is equal (up to global phase) to `C |H⟩` for
  some simple graph `H` and local Clifford unitary `C` (`main.tex:468`).
-/

public section

namespace Papers.arxiv_2309_09956

open Matrix Finset Cslib.Quantum SimpleGraph

section PauliSymplectic

/-- Hermitian single-qubit Pauli matrix indexed by `(x, z) ∈ 𝔽₂ × 𝔽₂`:
`(0, 0) ↦ I`, `(1, 0) ↦ X`, `(0, 1) ↦ Z`, `(1, 1) ↦ Y`. -/
noncomputable def pauliSingle (x z : ZMod 2) : Matrix Bool Bool ℂ :=
  if x = 0 then (if z = 0 then 1 else pauliZ) else (if z = 0 then pauliX else pauliY)

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pauliSingle_zero_zero : pauliSingle 0 0 = 1 := by simp [pauliSingle]
theorem pauliSingle_one_zero : pauliSingle 1 0 = pauliX := by simp [pauliSingle]
theorem pauliSingle_zero_one : pauliSingle 0 1 = pauliZ := by simp [pauliSingle]
theorem pauliSingle_one_one : pauliSingle 1 1 = pauliY := by simp [pauliSingle]

theorem pauliSingle_isHermitian (x z : ZMod 2) : (pauliSingle x z).IsHermitian := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
  · rw [pauliSingle_zero_zero]; exact Matrix.isHermitian_one
  · rw [pauliSingle_zero_one]; exact pauliZ_isHermitian
  · rw [pauliSingle_one_zero]; exact pauliX_isHermitian
  · rw [pauliSingle_one_one]; exact pauliY_isHermitian

theorem pauliSingle_mul_self (x z : ZMod 2) : pauliSingle x z * pauliSingle x z = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
  · rw [pauliSingle_zero_zero, one_mul]
  · rw [pauliSingle_zero_one]; exact pauliZ_mul_self
  · rw [pauliSingle_one_zero]; exact pauliX_mul_self
  · rw [pauliSingle_one_one]; exact pauliY_mul_self

theorem pauliSingle_mem_unitaryGroup (x z : ZMod 2) : pauliSingle x z ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliSingle_isHermitian x z).eq,
    pauliSingle_mul_self]

/-- Product of two `pauliSingle` matrices is a phase in `{±1, ±i}` times the XOR-sum Pauli. -/
theorem pauliSingle_mul (x₁ z₁ x₂ z₂ : ZMod 2) :
    ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      pauliSingle x₁ z₁ * pauliSingle x₂ z₂ = c • pauliSingle (x₁ + x₂) (z₁ + z₂) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases x₁ with rfl | rfl <;> rcases zmod2_cases z₁ with rfl | rfl <;>
    rcases zmod2_cases x₂ with rfl | rfl <;> rcases zmod2_cases z₂ with rfl | rfl
  · exact ⟨1, Or.inl rfl, by simp [pauliSingle]⟩
  · exact ⟨1, Or.inl rfl, by simp [pauliSingle]⟩
  · exact ⟨1, Or.inl rfl, by simp [pauliSingle]⟩
  · exact ⟨1, Or.inl rfl, by simp [pauliSingle]⟩
  · exact ⟨1, Or.inl rfl, by simp [pauliSingle]⟩
  · exact ⟨1, Or.inl rfl, by rw [pauliSingle_zero_one, pauliZ_mul_self]; simp [pauliSingle, h11]⟩
  · exact ⟨Complex.I, Or.inr (Or.inr (Or.inl rfl)),
      by rw [pauliSingle_zero_one, pauliSingle_one_zero, pauliZ_mul_pauliX_eq]; simp [pauliSingle]⟩
  · exact ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)),
      by rw [pauliSingle_zero_one, pauliSingle_one_one, pauliZ_mul_pauliY]
         simp [pauliSingle, h11]⟩
  · exact ⟨1, Or.inl rfl, by simp [pauliSingle]⟩
  · exact ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)),
      by rw [pauliSingle_one_zero, pauliSingle_zero_one, pauliX_mul_pauliZ_eq]; simp [pauliSingle]⟩
  · exact ⟨1, Or.inl rfl, by rw [pauliSingle_one_zero, pauliX_mul_self]; simp [pauliSingle, h11]⟩
  · exact ⟨Complex.I, Or.inr (Or.inr (Or.inl rfl)),
      by rw [pauliSingle_one_zero, pauliSingle_one_one, pauliX_mul_pauliY]
         simp [pauliSingle, h11]⟩
  · exact ⟨1, Or.inl rfl, by simp [pauliSingle]⟩
  · exact ⟨Complex.I, Or.inr (Or.inr (Or.inl rfl)),
      by rw [pauliSingle_one_one, pauliSingle_zero_one, pauliY_mul_pauliZ]
         simp [pauliSingle, h11]⟩
  · exact ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)),
      by rw [pauliSingle_one_one, pauliSingle_one_zero, pauliY_mul_pauliX]
         simp [pauliSingle, h11]⟩
  · exact ⟨1, Or.inl rfl, by rw [pauliSingle_one_one, pauliY_mul_self]; simp [pauliSingle, h11]⟩

/-- Commutation relation for single-qubit Paulis:
`P(x₁, z₁) P(x₂, z₂) = (-1)^{x₁ z₂ + z₁ x₂} P(x₂, z₂) P(x₁, z₁)`. -/
theorem pauliSingle_comm (x₁ z₁ x₂ z₂ : ZMod 2) :
    pauliSingle x₁ z₁ * pauliSingle x₂ z₂ =
      (if x₁ * z₂ + z₁ * x₂ = 0 then (1 : ℂ) else -1) •
        (pauliSingle x₂ z₂ * pauliSingle x₁ z₁) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases x₁ with rfl | rfl <;> rcases zmod2_cases z₁ with rfl | rfl <;>
    rcases zmod2_cases x₂ with rfl | rfl <;> rcases zmod2_cases z₂ with rfl | rfl <;>
    simp [pauliSingle, h11, pauliX_mul_pauliY, pauliY_mul_pauliX,
      pauliY_mul_pauliZ, pauliZ_mul_pauliY, pauliZ_mul_pauliX_eq, pauliX_mul_pauliZ_eq]

/-- Hadamard conjugation swaps `x` and `z` in `pauliSingle x z` up to a sign `±1`. -/
theorem hadamard_conj_pauliSingle (x z : ZMod 2) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      hadamard * pauliSingle x z * hadamardᴴ = s • pauliSingle z x := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hadamard_isHermitian.eq]
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
  · exact ⟨1, Or.inl rfl, by simp [pauliSingle, hadamard_mul_self]⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [pauliSingle_zero_one, pauliSingle_one_zero, one_smul]
    ext b c; cases b <;> cases c <;> simp [hadamard_apply, Matrix.mul_apply]
    · linear_combination hsq
    · linear_combination hsq
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [pauliSingle_one_zero, pauliSingle_zero_one, one_smul]
    ext b c; cases b <;> cases c <;> simp [hadamard_apply, Matrix.mul_apply]
    · linear_combination hsq
    · linear_combination -hsq
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [pauliSingle_one_one]
    ext b c; cases b <;> cases c <;> simp [hadamard_apply, pauliY_apply, Matrix.mul_apply]
    · linear_combination Complex.I * hsq
    · linear_combination -Complex.I * hsq

/-- `phaseSᴴ` conjugation maps `(x, z) ↦ (x, x + z)` up to a sign `±1`. -/
theorem phaseS_conjTranspose_conj_pauliSingle (x z : ZMod 2) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      phaseSᴴ * pauliSingle x z * phaseS = s • pauliSingle x (x + z) := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
  · refine ⟨1, Or.inl rfl, ?_⟩
    have h : phaseSᴴ * phaseS = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp phaseS_mem_unitaryGroup
    simp [pauliSingle, h]
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [zero_add, pauliSingle_zero_one, one_smul]
    ext b c; cases b <;> cases c <;> simp [phaseS_apply, Matrix.mul_apply]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [add_zero, pauliSingle_one_zero, pauliSingle_one_one]
    ext b c; cases b <;> cases c <;> simp [phaseS_apply, pauliY_apply, Matrix.mul_apply]
  · refine ⟨1, Or.inl rfl, ?_⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, pauliSingle_one_one, pauliSingle_one_zero, one_smul]
    ext b c; cases b <;> cases c <;> simp [phaseS_apply, pauliY_apply, Matrix.mul_apply]

/-- `pauliZ` conjugation preserves `(x, z)` and flips the sign iff `x = 1`. -/
theorem pauliZ_conj_pauliSingle (x z : ZMod 2) :
    pauliZ * pauliSingle x z * pauliZᴴ =
      (if x = 0 then (1 : ℂ) else -1) • pauliSingle x z := by
  rw [pauliZ_isHermitian.eq]
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
  · simp [pauliSingle, pauliZ_mul_self]
  · simp [pauliSingle, pauliZ_mul_self]
  · rw [pauliSingle_one_zero]; simp only [one_ne_zero, ↓reduceIte]
    ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]
  · rw [pauliSingle_one_one]; simp only [one_ne_zero, ↓reduceIte]
    ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

variable {V : Type*} [Fintype V]

/-- Hermitian multi-qubit Pauli operator `P(x, z) = ⊗_{v ∈ V} pauliSingle (x v) (z v)`. -/
noncomputable def pauliTensor (x z : V → ZMod 2) : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorOp fun v => pauliSingle (x v) (z v)

theorem pauliTensor_isHermitian (x z : V → ZMod 2) : (pauliTensor x z).IsHermitian := by
  unfold Matrix.IsHermitian pauliTensor
  rw [tensorOp_conjTranspose]
  congr 1; funext v; exact (pauliSingle_isHermitian (x v) (z v)).eq

theorem pauliTensor_mul_self [DecidableEq V] (x z : V → ZMod 2) :
    pauliTensor x z * pauliTensor x z = 1 := by
  unfold pauliTensor
  rw [tensorOp_mul]
  have h1 : (fun v => pauliSingle (x v) (z v) * pauliSingle (x v) (z v)) = fun _ => 1 :=
    funext fun v => pauliSingle_mul_self (x v) (z v)
  rw [h1, tensorOp_one]

/-- Binary symplectic inner product `⟨(x₁, z₁), (x₂, z₂)⟩ = ∑_v (x₁ v z₂ v + z₁ v x₂ v)`
over `𝔽₂`. -/
def sympInner (a b : (V → ZMod 2) × (V → ZMod 2)) : ZMod 2 :=
  ∑ v : V, (a.1 v * b.2 v + a.2 v * b.1 v)

theorem sympInner_comm (a b : (V → ZMod 2) × (V → ZMod 2)) : sympInner a b = sympInner b a := by
  unfold sympInner
  refine Finset.sum_congr rfl fun v _ => by ring

theorem sympInner_add_left (a b c : (V → ZMod 2) × (V → ZMod 2)) :
    sympInner (a + b) c = sympInner a c + sympInner b c := by
  unfold sympInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

/-- Two multi-qubit Paulis commute iff their symplectic inner product vanishes. -/
theorem pauliTensor_comm [DecidableEq V] (a b : (V → ZMod 2) × (V → ZMod 2)) :
    pauliTensor a.1 a.2 * pauliTensor b.1 b.2 =
      (if sympInner a b = 0 then (1 : ℂ) else -1) •
        (pauliTensor b.1 b.2 * pauliTensor a.1 a.2) := by
  unfold pauliTensor
  rw [tensorOp_mul, tensorOp_mul]
  have hpt : ∀ v, pauliSingle (a.1 v) (a.2 v) * pauliSingle (b.1 v) (b.2 v) =
      (if a.1 v * b.2 v + a.2 v * b.1 v = 0 then (1 : ℂ) else -1) •
        (pauliSingle (b.1 v) (b.2 v) * pauliSingle (a.1 v) (a.2 v)) :=
    fun v => pauliSingle_comm (a.1 v) (a.2 v) (b.1 v) (b.2 v)
  ext x y
  simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∏ v : V, (pauliSingle (a.1 v) (a.2 v) * pauliSingle (b.1 v) (b.2 v)) (x v) (y v)
      = ∏ v : V, ((if a.1 v * b.2 v + a.2 v * b.1 v = 0 then (1 : ℂ) else -1) *
          (pauliSingle (b.1 v) (b.2 v) * pauliSingle (a.1 v) (a.2 v)) (x v) (y v)) := by
        refine Finset.prod_congr rfl fun v _ => by rw [hpt v]; rfl
    _ = (∏ v : V, if a.1 v * b.2 v + a.2 v * b.1 v = 0 then (1 : ℂ) else -1) *
          ∏ v : V, (pauliSingle (b.1 v) (b.2 v) * pauliSingle (a.1 v) (a.2 v)) (x v) (y v) :=
        Finset.prod_mul_distrib
    _ = (if sympInner a b = 0 then (1 : ℂ) else -1) *
          ∏ v : V, (pauliSingle (b.1 v) (b.2 v) * pauliSingle (a.1 v) (a.2 v)) (x v) (y v) := by
        congr 1
        have hprod_neg1 : ∀ (s : Finset V) (f : V → ZMod 2),
            (∏ v ∈ s, if f v = 0 then (1 : ℂ) else -1) =
              if ∑ v ∈ s, f v = 0 then (1 : ℂ) else -1 := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert u t hut ih =>
            rw [Finset.prod_insert hut, Finset.sum_insert hut, ih]
            have hfu : f u = 0 ∨ f u = 1 := zmod2_cases (f u)
            have hst : ∑ v ∈ t, f v = 0 ∨ ∑ v ∈ t, f v = 1 := zmod2_cases (∑ v ∈ t, f v)
            rcases hfu with h1 | h1 <;> rcases hst with h2 | h2
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
            · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
              simp [h1, h2, h11]
        exact hprod_neg1 Finset.univ fun v => a.1 v * b.2 v + a.2 v * b.1 v

/-- Product of two commuting multi-qubit Paulis equals `±1` times their XOR-sum Pauli. -/
theorem pauliTensor_mul_of_sympInner_eq_zero [DecidableEq V]
    {a b : (V → ZMod 2) × (V → ZMod 2)} (hcomm : sympInner a b = 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      pauliTensor a.1 a.2 * pauliTensor b.1 b.2 = s • pauliTensor (a.1 + b.1) (a.2 + b.2) := by
  have hsingle : ∀ v, ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      pauliSingle (a.1 v) (a.2 v) * pauliSingle (b.1 v) (b.2 v) =
        c • pauliSingle (a.1 v + b.1 v) (a.2 v + b.2 v) :=
    fun v => pauliSingle_mul (a.1 v) (a.2 v) (b.1 v) (b.2 v)
  let c : V → ℂ := fun v => (hsingle v).choose
  have hc_spec : ∀ v, pauliSingle (a.1 v) (a.2 v) * pauliSingle (b.1 v) (b.2 v) =
      c v • pauliSingle (a.1 v + b.1 v) (a.2 v + b.2 v) := fun v => (hsingle v).choose_spec.2
  let s : ℂ := ∏ v : V, c v
  have hmul : pauliTensor a.1 a.2 * pauliTensor b.1 b.2 =
      s • pauliTensor (a.1 + b.1) (a.2 + b.2) := by
    unfold pauliTensor
    rw [tensorOp_mul]
    ext x y
    simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, s]
    calc ∏ v : V, (pauliSingle (a.1 v) (a.2 v) * pauliSingle (b.1 v) (b.2 v)) (x v) (y v)
        = ∏ v : V, (c v * pauliSingle (a.1 v + b.1 v) (a.2 v + b.2 v) (x v) (y v)) :=
          Finset.prod_congr rfl fun v _ => by rw [hc_spec v]; rfl
      _ = (∏ v : V, c v) * ∏ v : V, pauliSingle (a.1 v + b.1 v) (a.2 v + b.2 v) (x v) (y v) :=
          Finset.prod_mul_distrib
  have hcomm_mat : pauliTensor a.1 a.2 * pauliTensor b.1 b.2 =
      pauliTensor b.1 b.2 * pauliTensor a.1 a.2 := by
    simpa [hcomm] using pauliTensor_comm a b
  have hsq_mat : (pauliTensor a.1 a.2 * pauliTensor b.1 b.2) *
      (pauliTensor a.1 a.2 * pauliTensor b.1 b.2) = 1 := by
    calc (pauliTensor a.1 a.2 * pauliTensor b.1 b.2) *
            (pauliTensor a.1 a.2 * pauliTensor b.1 b.2)
        = pauliTensor a.1 a.2 * (pauliTensor b.1 b.2 * pauliTensor a.1 a.2) *
            pauliTensor b.1 b.2 := by simp [Matrix.mul_assoc]
      _ = pauliTensor a.1 a.2 * (pauliTensor a.1 a.2 * pauliTensor b.1 b.2) *
            pauliTensor b.1 b.2 := by rw [← hcomm_mat]
      _ = (pauliTensor a.1 a.2 * pauliTensor a.1 a.2) *
            (pauliTensor b.1 b.2 * pauliTensor b.1 b.2) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [pauliTensor_mul_self, pauliTensor_mul_self, mul_one]
  rw [hmul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliTensor_mul_self] at hsq_mat
  have h00 := congrFun (congrFun hsq_mat (fun _ => false)) (fun _ => false)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hs : s = 1 ∨ s = -1 := sq_eq_one_iff.mp (by simpa [sq] using h00)
  exact ⟨s, hs, hmul⟩

end PauliSymplectic

section StabilizerStates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An `n`-qubit normalized state `ψ` is a **stabilizer state** if there exists a subset `W` of
`2^|V|` pairwise commuting binary Pauli vectors (closed under `+`, forming an `n`-dimensional
isotropic subspace of `𝔽₂^{2n}`) such that every `a ∈ W` stabilizes `ψ` up to a sign `±1`
(`main.tex:468`). -/
def IsStabilizerState (ψ : EuclideanSpace ℂ (V → Bool)) : Prop :=
  ‖ψ‖ = 1 ∧
  ∃ W : Finset ((V → ZMod 2) × (V → ZMod 2)),
    W.card = 2 ^ Fintype.card V ∧
    (0 ∈ W) ∧
    (∀ a ∈ W, ∀ b ∈ W, a + b ∈ W) ∧
    (∀ a ∈ W, ∀ b ∈ W, sympInner a b = 0) ∧
    (∀ a ∈ W, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (s • pauliTensor a.1 a.2) *ᵥ ψ.ofLp = ψ.ofLp)

/-- Every graph state `|G⟩` is a stabilizer state. -/
theorem isStabilizerState_graphState (G : SimpleGraph V) :
    IsStabilizerState (graphState G) := by
  classical
  refine ⟨norm_graphState G, ?_⟩
  let f : (V → ZMod 2) → (V → ZMod 2) × (V → ZMod 2) := fun x =>
    (x, fun v => ∑ w ∈ Finset.univ.filter (G.Adj v), x w)
  have hfinj : Function.Injective f := fun x₁ x₂ h => congrArg Prod.fst h
  let W : Finset ((V → ZMod 2) × (V → ZMod 2)) := Finset.univ.image f
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fun, ZMod.card]
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by
      apply Prod.ext
      · rfl
      · funext v; simp [f]⟩
  · intro a ha b hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨x + y, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · rfl
    · funext v; simp [f, Finset.sum_add_distrib]
  · intro a ha b hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    unfold sympInner
    dsimp only [f]
    rw [Finset.sum_add_distrib]
    have hswap : ∑ v : V, x v * ∑ w ∈ Finset.univ.filter (G.Adj v), y w =
        ∑ v : V, (∑ w ∈ Finset.univ.filter (G.Adj v), x w) * y v := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [G.adj_comm]
    rw [hswap]
    exact CharTwo.add_self_eq_zero _
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    let D : Finset V := Finset.univ.filter fun u => x u = 1
    have hD_ind : ∀ u, x u = if u ∈ D then 1 else 0 := fun u => by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize x u = b; rcases zmod2_cases b with rfl | rfl <;> simp
    have hstep : ∀ (E : Finset V), ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        (s • pauliTensor (fun u => if u ∈ E then 1 else 0)
          (fun v => ∑ w ∈ Finset.univ.filter (G.Adj v), if w ∈ E then (1 : ZMod 2) else 0)) *ᵥ
          (graphState G).ofLp = (graphState G).ofLp := by
      intro E
      induction E using Finset.induction_on with
      | empty =>
        refine ⟨1, Or.inl rfl, ?_⟩
        have h0 : pauliTensor (fun _ : V => (0 : ZMod 2)) (fun _ => 0) = 1 := by
          unfold pauliTensor
          have h1 : (fun _ : V => pauliSingle 0 0) = fun _ => 1 :=
            funext fun _ => pauliSingle_zero_zero
          rw [h1, tensorOp_one]
        simp [h0]
      | @insert u E' huE' ih =>
        obtain ⟨s₁, hs₁, hfix₁⟩ := ih
        let a₁ : (V → ZMod 2) × (V → ZMod 2) :=
          (fun w => if w = u then 1 else 0, fun v => if G.Adj u v then 1 else 0)
        let a₂ : (V → ZMod 2) × (V → ZMod 2) :=
          (fun w => if w ∈ E' then 1 else 0,
           fun v => ∑ w ∈ Finset.univ.filter (G.Adj v), if w ∈ E' then (1 : ZMod 2) else 0)
        have hpauli_u : pauliTensor a₁.1 a₁.2 = tensorOp (graphStabilizerGen G u) := by
          unfold pauliTensor
          congr 1; funext v
          by_cases hvu : v = u
          · subst hvu
            simp [a₁, graphStabilizerGen_self, pauliSingle_one_zero]
          · by_cases huv : G.Adj u v
            · simp [a₁, hvu, huv, graphStabilizerGen_of_adj G huv, pauliSingle_zero_one]
            · simp [a₁, hvu, huv, graphStabilizerGen_of_ne_of_not_adj G hvu huv,
                pauliSingle_zero_zero]
        have hcomm : sympInner a₁ a₂ = 0 := by
          unfold sympInner
          dsimp only [a₁, a₂]
          rw [Finset.sum_add_distrib]
          have h1 : ∑ v : V, (if v = u then (1 : ZMod 2) else 0) *
              ∑ w ∈ Finset.univ.filter (G.Adj v), (if w ∈ E' then (1 : ZMod 2) else 0) =
              ∑ w ∈ Finset.univ.filter (G.Adj u), if w ∈ E' then (1 : ZMod 2) else 0 := by
            rw [Finset.sum_eq_single u]
            · simp
            · intro v _ hvu; simp [hvu]
            · intro h; exact absurd (Finset.mem_univ u) h
          have h2 : ∑ v : V, (if G.Adj u v then (1 : ZMod 2) else 0) *
              (if v ∈ E' then (1 : ZMod 2) else 0) =
              ∑ w ∈ Finset.univ.filter (G.Adj u), if w ∈ E' then (1 : ZMod 2) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
          rw [h1, h2]
          exact CharTwo.add_self_eq_zero _
        obtain ⟨s₂, hs₂, hmul⟩ := pauliTensor_mul_of_sympInner_eq_zero hcomm
        have hsum1 : a₁.1 + a₂.1 = fun w => if w ∈ insert u E' then 1 else 0 := by
          funext w
          simp only [Pi.add_apply, a₁, a₂, Finset.mem_insert]
          by_cases hwu : w = u
          · subst hwu; simp [huE']
          · simp [hwu]
        have hsum2 : a₁.2 + a₂.2 =
            fun v => ∑ w ∈ Finset.univ.filter (G.Adj v),
              if w ∈ insert u E' then (1 : ZMod 2) else 0 := by
          funext v
          simp only [Pi.add_apply, a₁, a₂]
          have hpt : ∀ w, (if w ∈ insert u E' then (1 : ZMod 2) else 0) =
              (if w = u then (1 : ZMod 2) else 0) + (if w ∈ E' then (1 : ZMod 2) else 0) := by
            intro w
            by_cases hwu : w = u
            · subst hwu; simp [huE']
            · simp [hwu]
          simp_rw [hpt, Finset.sum_add_distrib]
          congr 1
          by_cases huv : G.Adj u v
          · simp only [huv, ↓reduceIte]
            rw [Finset.sum_eq_single u]
            · simp
            · intro w _ hwu; simp [hwu]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u,
                (G.adj_comm _ _).mp huv⟩) h
          · simp only [huv, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun w hw => ?_
            have hwu : w ≠ u :=
              fun hEq => huv (hEq ▸ (G.adj_comm _ _).mp (Finset.mem_filter.mp hw).2)
            simp [hwu]
        have hs12 : s₁ * s₂ = 1 ∨ s₁ * s₂ = -1 := by
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
        refine ⟨s₁ * s₂, hs12, ?_⟩
        rw [← hsum2, ← hsum1]
        have hcalc : (s₁ * s₂) • pauliTensor (a₁.1 + a₂.1) (a₁.2 + a₂.2) =
            pauliTensor a₁.1 a₁.2 * (s₁ • pauliTensor a₂.1 a₂.2) := by
          rw [Matrix.mul_smul, hmul, smul_smul]
        rw [hcalc, ← Matrix.mulVec_mulVec, hfix₁, hpauli_u, graphStabilizerGen_mulVec_graphState]
    obtain ⟨s, hs, hfix⟩ := hstep D
    refine ⟨s, hs, ?_⟩
    have hx_eq : x = fun u => if u ∈ D then 1 else 0 := funext hD_ind
    simpa only [f, ← hx_eq] using hfix

/-- Single-qubit Hadamard transformation on a set of qubits `S` swaps `(x v, z v)` for `v ∈ S`. -/
private def swapCoords (S : Finset V) (a : (V → ZMod 2) × (V → ZMod 2)) :
    (V → ZMod 2) × (V → ZMod 2) :=
  (fun v => if v ∈ S then a.2 v else a.1 v, fun v => if v ∈ S then a.1 v else a.2 v)

omit [Fintype V] in
private theorem swapCoords_involutive (S : Finset V) (a : (V → ZMod 2) × (V → ZMod 2)) :
    swapCoords S (swapCoords S a) = a := by
  apply Prod.ext <;> funext v <;> by_cases hv : v ∈ S <;> simp [swapCoords, hv]

omit [Fintype V] in
private theorem swapCoords_add (S : Finset V)
    (a b : (V → ZMod 2) × (V → ZMod 2)) :
    swapCoords S (a + b) = swapCoords S a + swapCoords S b := by
  apply Prod.ext <;> funext v <;> by_cases hv : v ∈ S <;> simp [swapCoords, hv]

private theorem sympInner_swapCoords (S : Finset V)
    (a b : (V → ZMod 2) × (V → ZMod 2)) :
    sympInner (swapCoords S a) (swapCoords S b) = sympInner a b := by
  unfold sympInner swapCoords
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · simp [hv]; ring
  · simp [hv]

/-- Step 1 of Van den Nest et al. (2004): for any `n`-dimensional isotropic subspace `W` of
`𝔽₂^{2n}`, there exists `S ⊆ V` such that `swapCoords S W` projects surjectively onto
the `X`-coordinates `V → ZMod 2`. -/
private theorem exists_swapCoords_surjective_fst
    (W : Finset ((V → ZMod 2) × (V → ZMod 2))) (hWcard : W.card = 2 ^ Fintype.card V)
    (hW0 : 0 ∈ W) (hWadd : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W)
    (hWiso : ∀ a ∈ W, ∀ b ∈ W, sympInner a b = 0) :
    ∃ S : Finset V, ∀ u : V, ∃ z : V → ZMod 2,
      ((fun v => if v = u then (1 : ZMod 2) else 0), z) ∈ W.image (swapCoords S) := by
  classical
  let IsPivot (S P : Finset V) : Prop :=
    ∀ y : P → ZMod 2, ∃ a ∈ W, ∀ p : P, (swapCoords S a).1 p.1 = y p
  have hex0 : ∃ S P : Finset V, P.card = 0 ∧ IsPivot S P :=
    ⟨∅, ∅, rfl, fun _ => ⟨0, hW0, fun p => absurd p.2 (Finset.notMem_empty _)⟩⟩
  let kMax := Nat.findGreatest (fun k => ∃ S P : Finset V, P.card = k ∧ IsPivot S P)
    (Fintype.card V)
  have hkMax_spec : ∃ S P : Finset V, P.card = kMax ∧ IsPivot S P :=
    Nat.findGreatest_spec (P := fun k => ∃ S P : Finset V, P.card = k ∧ IsPivot S P)
      (m := 0) (Nat.zero_le _) hex0
  obtain ⟨S, P, hPcard, hPpivot⟩ := hkMax_spec
  let W' : Finset ((V → ZMod 2) × (V → ZMod 2)) := W.image (swapCoords S)
  have hW'card : W'.card = 2 ^ Fintype.card V := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg (swapCoords S) h
      simpa [swapCoords_involutive] using this), hWcard]
  have hW'add : ∀ a ∈ W', ∀ b ∈ W', a + b ∈ W' := by
    intro a ha b hb
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨a₀ + b₀, hWadd a₀ ha₀ b₀ hb₀, swapCoords_add S a₀ b₀⟩
  have hW'iso : ∀ a ∈ W', ∀ b ∈ W', sympInner a b = 0 := by
    intro a ha b hb
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    rw [sympInner_swapCoords]; exact hWiso a₀ ha₀ b₀ hb₀
  have hPmax : P = Finset.univ := by
    by_contra hPne
    have hPcard_lt : P.card < Fintype.card V := by
      have hle := Finset.card_le_univ P
      have hne : P.card ≠ Fintype.card V := fun h => hPne (Finset.eq_univ_of_card P h)
      omega
    have hproj_sub : ∀ a ∈ W', (∀ p ∈ P, a.1 p = 0) → a.1 = 0 := by
      intro a ha hzero
      by_contra hane
      have hex_v : ∃ v : V, a.1 v ≠ 0 := by
        by_contra hall; push Not at hall; exact hane (funext hall)
      obtain ⟨v, hv⟩ := hex_v
      have hvP : v ∉ P := fun hv' => hv (hzero v hv')
      have hv1 : a.1 v = 1 := by
        generalize a.1 v = t at hv ⊢
        rcases zmod2_cases t with rfl | rfl <;> simp_all
      have hnew_pivot : IsPivot S (insert v P) := by
        intro y
        obtain ⟨b₀, hb₀, hby⟩ := hPpivot fun p => y ⟨p.1, Finset.mem_insert_of_mem p.2⟩
        let b := swapCoords S b₀
        by_cases heq : b.1 v = y ⟨v, Finset.mem_insert_self v P⟩
        · refine ⟨b₀, hb₀, fun p => ?_⟩
          rcases Finset.mem_insert.mp p.2 with hvp | hpP
          · have hpeq : p = ⟨v, Finset.mem_insert_self v P⟩ := Subtype.ext hvp
            rw [hpeq]; exact heq
          · exact hby ⟨p.1, hpP⟩
        · obtain ⟨a₀, ha₀, haeq⟩ := Finset.mem_image.mp ha
          refine ⟨b₀ + a₀, hWadd b₀ hb₀ a₀ ha₀, fun p => ?_⟩
          rw [swapCoords_add, haeq]
          simp only [Prod.fst_add, Pi.add_apply]
          rcases Finset.mem_insert.mp p.2 with hvp | hpP
          · have hpeq : p = ⟨v, Finset.mem_insert_self v P⟩ := Subtype.ext hvp
            rw [hpeq]
            change b.1 v + a.1 v = y ⟨v, Finset.mem_insert_self v P⟩
            rw [hv1]
            generalize b.1 v = t₁ at heq ⊢
            generalize y ⟨v, Finset.mem_insert_self v P⟩ = t₂ at heq ⊢
            have h11 : (1 : ZMod 2) + 1 = 0 := rfl
            rcases zmod2_cases t₁ with rfl | rfl <;> rcases zmod2_cases t₂ with rfl | rfl <;>
              simp_all
          · have h1 := hby ⟨p.1, hpP⟩
            have h2 := hzero p.1 hpP
            change b.1 p.1 + a.1 p.1 = _
            rw [h1, h2, add_zero]
      have hcard_ins : (insert v P).card = kMax + 1 := by
        rw [Finset.card_insert_of_notMem hvP, hPcard]
      have hle := Nat.le_findGreatest (P := fun k => ∃ S P : Finset V, P.card = k ∧ IsPivot S P)
        (by omega : kMax + 1 ≤ Fintype.card V) ⟨S, insert v P, hcard_ins, hnew_pivot⟩
      omega
    have hlt_card : Fintype.card (P → ZMod 2) < W'.card := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hW'card]
      exact Nat.pow_lt_pow_right (by norm_num) hPcard_lt
    obtain ⟨a₁, ha₁, a₂, ha₂, hne12, hEqP⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := W') (t := Finset.univ)
        (f := fun a : (V → ZMod 2) × (V → ZMod 2) => fun p : P => a.1 p.1)
        (by rw [Finset.card_univ]; exact hlt_card) (fun _ _ => Finset.mem_univ _)
    let a := a₁ + a₂
    have haW' : a ∈ W' := hW'add a₁ ha₁ a₂ ha₂
    have ha1_zero : a.1 = 0 := by
      refine hproj_sub a haW' fun p hp => ?_
      change a₁.1 p + a₂.1 p = 0
      have h1 : a₁.1 p = a₂.1 p := congrFun hEqP ⟨p, hp⟩
      rw [h1]; exact CharTwo.add_self_eq_zero _
    have ha2_ne : a.2 ≠ 0 := by
      intro h2
      apply hne12
      apply Prod.ext
      · funext v
        have h0 : a₁.1 v + a₂.1 v = 0 := congrFun ha1_zero v
        have h2' : (2 : ZMod 2) = 0 := rfl
        exact sub_eq_zero.mp (by linear_combination h0 - h2' * a₂.1 v)
      · funext v
        have h0 : a₁.2 v + a₂.2 v = 0 := congrFun h2 v
        have h2' : (2 : ZMod 2) = 0 := rfl
        exact sub_eq_zero.mp (by linear_combination h0 - h2' * a₂.2 v)
    have hex_v0 : ∃ v₀ : V, v₀ ∉ P ∧ a.2 v₀ = 1 := by
      by_contra hall
      push Not at hall
      have hzero_out : ∀ v, v ∉ P → a.2 v = 0 := fun v hv => by
        have hne1 := hall v hv
        generalize a.2 v = t at hne1 ⊢
        rcases zmod2_cases t with rfl | rfl <;> simp_all
      have hex_p : ∃ p ∈ P, a.2 p ≠ 0 := by
        by_contra hallP; push Not at hallP
        apply ha2_ne; funext v
        by_cases hv : v ∈ P
        · exact hallP v hv
        · exact hzero_out v hv
      obtain ⟨p, hpP, hap⟩ := hex_p
      have hap1 : a.2 p = 1 := by
        generalize a.2 p = t at hap ⊢
        rcases zmod2_cases t with rfl | rfl <;> simp_all
      obtain ⟨b₀, hb₀, hby⟩ := hPpivot fun q => if q.1 = p then 1 else 0
      let b := swapCoords S b₀
      have hbW' : b ∈ W' := Finset.mem_image.mpr ⟨b₀, hb₀, rfl⟩
      have hiso := hW'iso a haW' b hbW'
      unfold sympInner at hiso
      rw [ha1_zero] at hiso
      simp only [Pi.zero_apply, zero_mul, zero_add] at hiso
      have hsum_eq : ∑ v : V, a.2 v * b.1 v = 1 := by
        rw [Finset.sum_eq_single p]
        · have hbp : b.1 p = 1 := by simpa using hby ⟨p, hpP⟩
          rw [hap1, hbp, mul_one]
        · intro v _ hvp
          by_cases hvP : v ∈ P
          · have hbv : b.1 v = 0 := by simpa [hvp] using hby ⟨v, hvP⟩
            rw [hbv, mul_zero]
          · rw [hzero_out v hvP, zero_mul]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hsum_eq] at hiso
      exact one_ne_zero hiso
    obtain ⟨v₀, hv₀P, hav₀⟩ := hex_v0
    let S' := symmDiff S {v₀}
    have hswap_rel : ∀ (c : (V → ZMod 2) × (V → ZMod 2)) (v : V),
        (swapCoords S' c).1 v = if v = v₀ then (swapCoords S c).2 v₀ else (swapCoords S c).1 v := by
      intro c v
      by_cases hvv : v = v₀
      · subst hvv
        by_cases hvS : v ∈ S <;> simp [swapCoords, S', Finset.mem_symmDiff, hvS]
      · have hmem : v ∈ S' ↔ v ∈ S := by simp [S', Finset.mem_symmDiff, hvv]
        simp [swapCoords, hvv, hmem]
    have hnew_pivot : IsPivot S' (insert v₀ P) := by
      intro y
      obtain ⟨b₀, hb₀, hby⟩ := hPpivot fun p => y ⟨p.1, Finset.mem_insert_of_mem p.2⟩
      obtain ⟨a₀, ha₀, haeq⟩ := Finset.mem_image.mp haW'
      by_cases heq : (swapCoords S' b₀).1 v₀ = y ⟨v₀, Finset.mem_insert_self v₀ P⟩
      · refine ⟨b₀, hb₀, fun p => ?_⟩
        rcases Finset.mem_insert.mp p.2 with hvp | hpP
        · have hpeq : p = ⟨v₀, Finset.mem_insert_self v₀ P⟩ := Subtype.ext hvp
          rw [hpeq]; exact heq
        · have hne : p.1 ≠ v₀ := fun h => hv₀P (h ▸ hpP)
          rw [hswap_rel]; simp only [hne, ↓reduceIte]
          exact hby ⟨p.1, hpP⟩
      · refine ⟨b₀ + a₀, hWadd b₀ hb₀ a₀ ha₀, fun p => ?_⟩
        rw [swapCoords_add]
        simp only [Prod.fst_add, Pi.add_apply]
        rcases Finset.mem_insert.mp p.2 with hvp | hpP
        · have hpeq : p = ⟨v₀, Finset.mem_insert_self v₀ P⟩ := Subtype.ext hvp
          rw [hpeq]
          have ha_v0 : (swapCoords S' a₀).1 v₀ = 1 := by
            rw [hswap_rel]; simp only [↓reduceIte, haeq, hav₀]
          rw [ha_v0]
          generalize (swapCoords S' b₀).1 v₀ = t₁ at heq ⊢
          generalize y ⟨v₀, Finset.mem_insert_self v₀ P⟩ = t₂ at heq ⊢
          have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          rcases zmod2_cases t₁ with rfl | rfl <;> rcases zmod2_cases t₂ with rfl | rfl <;>
            simp_all
        · have hne : p.1 ≠ v₀ := fun h => hv₀P (h ▸ hpP)
          rw [hswap_rel, hswap_rel]; simp only [hne, ↓reduceIte, haeq, ha1_zero]
          simpa using hby ⟨p.1, hpP⟩
    have hcard_ins : (insert v₀ P).card = kMax + 1 := by
      rw [Finset.card_insert_of_notMem hv₀P, hPcard]
    have hle := Nat.le_findGreatest (P := fun k => ∃ S P : Finset V, P.card = k ∧ IsPivot S P)
      (by omega : kMax + 1 ≤ Fintype.card V) ⟨S', insert v₀ P, hcard_ins, hnew_pivot⟩
    omega
  refine ⟨S, fun u => ?_⟩
  obtain ⟨a₀, ha₀, ha_eq⟩ := hPpivot fun p => if p.1 = u then 1 else 0
  refine ⟨(swapCoords S a₀).2, ?_⟩
  have hfst : (swapCoords S a₀).1 = fun v => if v = u then 1 else 0 := by
    funext v
    have hvP : v ∈ P := hPmax ▸ Finset.mem_univ v
    simpa using ha_eq ⟨v, hvP⟩
  rw [← hfst]
  exact Finset.mem_image.mpr ⟨a₀, ha₀, rfl⟩

/-- **Van den Nest–Dehaene–De Moor (2004), Theorem 1** (`main.tex:468`):
Every `|V|`-qubit stabilizer state `ψ` is locally Clifford equivalent to some graph state `|H⟩`:
`∃ H U c, ‖c‖ = 1 ∧ (∀ v, IsSingleQubitClifford (U v)) ∧ tensorOp U *ᵥ |H⟩ = c • ψ`. -/
theorem exists_graphState_localClifford_of_isStabilizerState
    (ψ : EuclideanSpace ℂ (V → Bool)) (hψ : IsStabilizerState ψ) :
    ∃ (H : SimpleGraph V) (U : V → Matrix Bool Bool ℂ) (c : ℂ),
      ‖c‖ = 1 ∧
      (∀ v, IsSingleQubitClifford (U v)) ∧
      tensorOp U *ᵥ (graphState H).ofLp = c • ψ.ofLp := by
  classical
  rcases hψ with ⟨hnormψ, W, hWcard, hW0, hWadd, hWiso, hWstab⟩
  obtain ⟨S, hex_gen⟩ := exists_swapCoords_surjective_fst W hWcard hW0 hWadd hWiso
  let W' : Finset ((V → ZMod 2) × (V → ZMod 2)) := W.image (swapCoords S)
  have hW'iso : ∀ a ∈ W', ∀ b ∈ W', sympInner a b = 0 := by
    intro a ha b hb
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    rw [sympInner_swapCoords]; exact hWiso a₀ ha₀ b₀ hb₀
  let zGen : V → (V → ZMod 2) := fun u => (hex_gen u).choose
  have hzGen_mem : ∀ u : V, ((fun v => if v = u then (1 : ZMod 2) else 0), zGen u) ∈ W' :=
    fun u => (hex_gen u).choose_spec
  have hzGen_symm : ∀ u v : V, zGen u v = zGen v u := by
    intro u v
    have hiso := hW'iso _ (hzGen_mem u) _ (hzGen_mem v)
    unfold sympInner at hiso
    rw [Finset.sum_add_distrib] at hiso
    have h1 : ∑ w : V, (if w = u then (1 : ZMod 2) else 0) * zGen v w = zGen v u := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu; simp [hwu]
      · intro h; exact absurd (Finset.mem_univ u) h
    have h2 : ∑ w : V, zGen u w * (if w = v then (1 : ZMod 2) else 0) = zGen u v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [hwv]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [h1, h2] at hiso
    have h2' : (2 : ZMod 2) = 0 := rfl
    exact sub_eq_zero.mp (by linear_combination hiso - h2' * zGen v u)
  -- Define the target simple graph H on V!
  let H : SimpleGraph V := {
    Adj := fun u v => u ≠ v ∧ zGen u v = 1
    symm := ⟨fun _ _ ⟨hne, hz⟩ => ⟨hne.symm, hzGen_symm _ _ ▸ hz⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  -- Step 3: Conjugate by H_S (Hadamard on S), then S† on {u | zGen u u = 1}, so that the
  -- transformed state ψ₁ is stabilized by ±(graphStabilizerGen H u) for all u.
  let C_H : V → Matrix Bool Bool ℂ := fun v => if v ∈ S then hadamard else 1
  have hCH_cliff : ∀ v, IsSingleQubitClifford (C_H v) := fun v => by
    unfold C_H; split_ifs
    · exact isSingleQubitClifford_hadamard
    · exact isSingleQubitClifford_one
  let C_S : V → Matrix Bool Bool ℂ := fun v => if zGen v v = 1 then phaseSᴴ else 1
  have hCS_cliff : ∀ v, IsSingleQubitClifford (C_S v) := fun v => by
    unfold C_S; split_ifs
    · exact isSingleQubitClifford_phaseS.conjTranspose
    · exact isSingleQubitClifford_one
  let C₁ : V → Matrix Bool Bool ℂ := fun v => C_S v * C_H v
  have hC₁_cliff : ∀ v, IsSingleQubitClifford (C₁ v) :=
    fun v => (hCS_cliff v).mul (hCH_cliff v)
  let ψ₁ : (V → Bool) → ℂ := tensorOp C₁ *ᵥ ψ.ofLp
  have hψ₁_gen : ∀ u : V, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (s • tensorOp (graphStabilizerGen H u)) *ᵥ ψ₁ = ψ₁ := by
    intro u
    obtain ⟨a₀, ha₀, ha₀_eq⟩ := Finset.mem_image.mp (hzGen_mem u)
    obtain ⟨s₀, hs₀, hfix₀⟩ := hWstab a₀ ha₀
    -- Conjugate pauliTensor a₀ by C_H
    have hconjH : ∀ v, ∃ r : ℂ, (r = 1 ∨ r = -1) ∧
        C_H v * pauliSingle (a₀.1 v) (a₀.2 v) * (C_H v)ᴴ =
          r • pauliSingle ((swapCoords S a₀).1 v) ((swapCoords S a₀).2 v) := by
      intro v
      by_cases hv : v ∈ S
      · simp only [C_H, hv, ↓reduceIte, swapCoords]
        exact hadamard_conj_pauliSingle (a₀.1 v) (a₀.2 v)
      · simp only [C_H, hv, ↓reduceIte, swapCoords, Matrix.conjTranspose_one, one_mul, mul_one]
        exact ⟨1, Or.inl rfl, by simp⟩
    -- Conjugate by C_S
    have hconjS : ∀ v, ∃ r : ℂ, (r = 1 ∨ r = -1) ∧
        C_S v * pauliSingle ((swapCoords S a₀).1 v) ((swapCoords S a₀).2 v) * (C_S v)ᴴ =
          r • graphStabilizerGen H u v := by
      intro v
      have h1 : (swapCoords S a₀).1 v = if v = u then 1 else 0 :=
        congrFun (congrArg Prod.fst ha₀_eq) v
      have h2 : (swapCoords S a₀).2 v = zGen u v :=
        congrFun (congrArg Prod.snd ha₀_eq) v
      rw [h1, h2]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        rw [graphStabilizerGen_self]
        by_cases hdiag : zGen v v = 1
        · simp only [C_S, hdiag, ↓reduceIte, Matrix.conjTranspose_conjTranspose]
          obtain ⟨r, hr, hEq⟩ := phaseS_conjTranspose_conj_pauliSingle 1 1
          have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          rw [h11, pauliSingle_one_zero] at hEq
          exact ⟨r, hr, hEq⟩
        · have hz0 : zGen v v = 0 := by
            generalize zGen v v = t at hdiag ⊢
            rcases zmod2_cases t with rfl | rfl <;> simp_all
          have hCSv : C_S v = 1 := by simp [C_S, hdiag]
          rw [hCSv, hz0, pauliSingle_one_zero]
          exact ⟨1, Or.inl rfl, by simp⟩
      · simp only [hvu, ↓reduceIte]
        have hgen_eq : graphStabilizerGen H u v = if H.Adj u v then pauliZ else 1 := by
          by_cases huv : H.Adj u v
          · simp [huv, graphStabilizerGen_of_adj H huv]
          · simp [huv, graphStabilizerGen_of_ne_of_not_adj H hvu huv]
        rw [hgen_eq]
        have hz_eq : pauliSingle 0 (zGen u v) = if H.Adj u v then pauliZ else 1 := by
          have hadj : H.Adj u v ↔ zGen u v = 1 := by
            simp [H, Ne.symm hvu]
          by_cases hz1 : zGen u v = 1
          · simp [hadj.mpr hz1, hz1, pauliSingle_zero_one]
          · have hz0 : zGen u v = 0 := by
              generalize zGen u v = t at hz1 ⊢
              rcases zmod2_cases t with rfl | rfl <;> simp_all
            simp [hadj, hz0, pauliSingle_zero_zero]
        by_cases hdiag : zGen v v = 1
        · have hCSv : C_S v = phaseSᴴ := by simp [C_S, hdiag]
          rw [hCSv, Matrix.conjTranspose_conjTranspose]
          obtain ⟨r, hr, hEq⟩ := phaseS_conjTranspose_conj_pauliSingle 0 (zGen u v)
          rw [zero_add] at hEq
          rw [← hz_eq]
          exact ⟨r, hr, hEq⟩
        · have hCSv : C_S v = 1 := by simp [C_S, hdiag]
          rw [hCSv, hz_eq]
          exact ⟨1, Or.inl rfl, by simp⟩
    let rH : V → ℂ := fun v => (hconjH v).choose
    let rS : V → ℂ := fun v => (hconjS v).choose
    let s : ℂ := s₀ * (∏ v : V, rH v) * (∏ v : V, rS v)
    have hr_sign : ∀ f : V → ℂ, (∀ v, f v = 1 ∨ f v = -1) →
        (∏ v : V, f v = 1 ∨ ∏ v : V, f v = -1) := by
      intro f hf
      have hfin : ∀ t : Finset V, (∏ v ∈ t, f v = 1 ∨ ∏ v ∈ t, f v = -1) := fun t => by
        induction t using Finset.induction_on with
        | empty => left; simp
        | @insert w t' hwt ih =>
          rw [Finset.prod_insert hwt]
          rcases hf w with hw | hw <;> rcases ih with ht | ht <;> rw [hw, ht] <;> norm_num
      exact hfin Finset.univ
    have hs_sign : s = 1 ∨ s = -1 := by
      have h1 := hr_sign rH fun v => (hconjH v).choose_spec.1
      have h2 := hr_sign rS fun v => (hconjS v).choose_spec.1
      dsimp only [s]
      rcases hs₀ with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h0, h1, h2] <;> norm_num
    refine ⟨s, hs_sign, ?_⟩
    have hC₁_unit : tensorOp C₁ ∈ unitaryGroup (V → Bool) ℂ :=
      tensorOp_mem_unitaryGroup fun v => (hC₁_cliff v).mem_unitaryGroup
    have hconj_full : tensorOp C₁ * (s₀ • pauliTensor a₀.1 a₀.2) * (tensorOp C₁)ᴴ =
        s • tensorOp (graphStabilizerGen H u) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, tensorOp_conjTranspose, pauliTensor,
        tensorOp_mul, tensorOp_mul]
      have hpt : ∀ v, C₁ v * pauliSingle (a₀.1 v) (a₀.2 v) * (C₁ v)ᴴ =
          (rH v * rS v) • graphStabilizerGen H u v := fun v => by
        dsimp only [C₁]
        calc (C_S v * C_H v) * pauliSingle (a₀.1 v) (a₀.2 v) * (C_S v * C_H v)ᴴ
            = C_S v * (C_H v * pauliSingle (a₀.1 v) (a₀.2 v) * (C_H v)ᴴ) * (C_S v)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = rH v • (C_S v * pauliSingle ((swapCoords S a₀).1 v) ((swapCoords S a₀).2 v) *
                (C_S v)ᴴ) := by
              rw [(hconjH v).choose_spec.2, Matrix.mul_smul, Matrix.smul_mul]
          _ = (rH v * rS v) • graphStabilizerGen H u v := by
              rw [(hconjS v).choose_spec.2, smul_smul]
      ext x y
      simp only [Matrix.smul_apply, tensorOp_apply, smul_eq_mul, s]
      calc s₀ * ∏ v : V, (C₁ v * pauliSingle (a₀.1 v) (a₀.2 v) * (C₁ v)ᴴ) (x v) (y v)
          = s₀ * ∏ v : V, ((rH v * rS v) * graphStabilizerGen H u v (x v) (y v)) := by
            congr 1; exact Finset.prod_congr rfl fun v _ => by rw [hpt v]; rfl
        _ = s₀ * ((∏ v : V, (rH v * rS v)) * ∏ v : V, graphStabilizerGen H u v (x v) (y v)) := by
            rw [Finset.prod_mul_distrib]
        _ = s₀ * (∏ v : V, rH v) * (∏ v : V, rS v) *
              ∏ v : V, graphStabilizerGen H u v (x v) (y v) := by
            rw [Finset.prod_mul_distrib]; ring
    have hC₁_inv : (tensorOp C₁)ᴴ * tensorOp C₁ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC₁_unit
    calc (s • tensorOp (graphStabilizerGen H u)) *ᵥ ψ₁
        = (tensorOp C₁ * (s₀ • pauliTensor a₀.1 a₀.2) * (tensorOp C₁)ᴴ) *ᵥ
            (tensorOp C₁ *ᵥ ψ.ofLp) := by rw [← hconj_full]
      _ = (tensorOp C₁ * (s₀ • pauliTensor a₀.1 a₀.2) * ((tensorOp C₁)ᴴ * tensorOp C₁)) *ᵥ
            ψ.ofLp := by rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = tensorOp C₁ *ᵥ ((s₀ • pauliTensor a₀.1 a₀.2) *ᵥ ψ.ofLp) := by
            rw [hC₁_inv, mul_one, ← Matrix.mulVec_mulVec]
      _ = ψ₁ := by rw [hfix₀]
  -- Step 4: Fix all signs to +1 using local Z gates on `{u | s_u = -1}`.
  let sSign : V → ℂ := fun u => (hψ₁_gen u).choose
  let C_Z : V → Matrix Bool Bool ℂ := fun v => if sSign v = -1 then pauliZ else 1
  have hCZ_cliff : ∀ v, IsSingleQubitClifford (C_Z v) := fun v => by
    unfold C_Z; split_ifs
    · exact isSingleQubitClifford_pauliZ
    · exact isSingleQubitClifford_one
  let C₂ : V → Matrix Bool Bool ℂ := fun v => C_Z v * C₁ v
  have hC₂_cliff : ∀ v, IsSingleQubitClifford (C₂ v) :=
    fun v => (hCZ_cliff v).mul (hC₁_cliff v)
  let ψ₂ : (V → Bool) → ℂ := tensorOp C₂ *ᵥ ψ.ofLp
  have hψ₂_stab : ∀ u : V, tensorOp (graphStabilizerGen H u) *ᵥ ψ₂ = ψ₂ := by
    intro u
    have hsu_spec := (hψ₁_gen u).choose_spec
    have hCZ_unit : tensorOp C_Z ∈ unitaryGroup (V → Bool) ℂ :=
      tensorOp_mem_unitaryGroup fun v => (hCZ_cliff v).mem_unitaryGroup
    have hCZ_inv : (tensorOp C_Z)ᴴ * tensorOp C_Z = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hCZ_unit
    have hconjZ : tensorOp C_Z * (sSign u • tensorOp (graphStabilizerGen H u)) * (tensorOp C_Z)ᴴ =
        tensorOp (graphStabilizerGen H u) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, tensorOp_conjTranspose, tensorOp_mul, tensorOp_mul]
      have hpt : ∀ v, C_Z v * graphStabilizerGen H u v * (C_Z v)ᴴ =
          (if v = u then sSign u else 1) • graphStabilizerGen H u v := by
        intro v
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte]
          rw [graphStabilizerGen_self]
          have hsu1 : sSign v = 1 ∨ sSign v = -1 := hsu_spec.1
          rcases hsu1 with h1 | hm1
          · have hne : sSign v ≠ -1 := by rw [h1]; norm_num
            have hCZv : C_Z v = 1 := by simp [C_Z, hne]
            rw [hCZv, h1]; simp
          · have hCZv : C_Z v = pauliZ := by simp [C_Z, hm1]
            rw [hCZv, hm1]
            have hzx := pauliZ_conj_pauliSingle 1 0
            simpa [pauliSingle_one_zero] using hzx
        · simp only [hvu, ↓reduceIte, one_smul]
          by_cases hsign : sSign v = -1
          · have hCZv : C_Z v = pauliZ := by simp [C_Z, hsign]
            rw [hCZv]
            by_cases huv : H.Adj u v
            · rw [graphStabilizerGen_of_adj H huv, pauliZ_isHermitian.eq, pauliZ_mul_self, one_mul]
            · rw [graphStabilizerGen_of_ne_of_not_adj H hvu huv, pauliZ_isHermitian.eq, mul_one,
                pauliZ_mul_self]
          · have hCZv : C_Z v = 1 := by simp [C_Z, hsign]
            rw [hCZv]; simp
      ext x y
      simp only [Matrix.smul_apply, tensorOp_apply, smul_eq_mul]
      have hprod : ∏ v : V, (C_Z v * graphStabilizerGen H u v * (C_Z v)ᴴ) (x v) (y v) =
          sSign u * ∏ v : V, graphStabilizerGen H u v (x v) (y v) := by
        calc ∏ v : V, (C_Z v * graphStabilizerGen H u v * (C_Z v)ᴴ) (x v) (y v)
            = ∏ v : V, ((if v = u then sSign u else 1) * graphStabilizerGen H u v (x v) (y v)) :=
              Finset.prod_congr rfl fun v _ => by rw [hpt v]; rfl
          _ = (∏ v : V, if v = u then sSign u else 1) *
                ∏ v : V, graphStabilizerGen H u v (x v) (y v) := Finset.prod_mul_distrib
          _ = sSign u * ∏ v : V, graphStabilizerGen H u v (x v) (y v) := by
              congr 1
              rw [Finset.prod_ite_eq' Finset.univ u (fun _ => sSign u)]
              simp only [Finset.mem_univ, ↓reduceIte]
      rw [hprod, ← mul_assoc]
      have hsq : sSign u * sSign u = 1 := by
        have hsu1 : sSign u = 1 ∨ sSign u = -1 := hsu_spec.1
        rcases hsu1 with h1 | hm1
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
      rw [hsq, one_mul]
    have hψ₂_eq : ψ₂ = tensorOp C_Z *ᵥ ψ₁ := by
      dsimp only [ψ₂, ψ₁, C₂]
      rw [← tensorOp_mul, ← Matrix.mulVec_mulVec]
    calc tensorOp (graphStabilizerGen H u) *ᵥ ψ₂
        = (tensorOp C_Z * (sSign u • tensorOp (graphStabilizerGen H u)) * (tensorOp C_Z)ᴴ) *ᵥ
            (tensorOp C_Z *ᵥ ψ₁) := by rw [hconjZ, hψ₂_eq]
      _ = (tensorOp C_Z * (sSign u • tensorOp (graphStabilizerGen H u)) *
            ((tensorOp C_Z)ᴴ * tensorOp C_Z)) *ᵥ ψ₁ := by
            rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = tensorOp C_Z *ᵥ ((sSign u • tensorOp (graphStabilizerGen H u)) *ᵥ ψ₁) := by
            rw [hCZ_inv, mul_one, ← Matrix.mulVec_mulVec]
      _ = ψ₂ := by rw [hsu_spec.2, ← hψ₂_eq]
  -- Step 5: Uniqueness of graph states gives ψ₂ = c • |H⟩, so C₂ᴴ |H⟩ = c⁻¹ • ψ!
  obtain ⟨c₀, hc₀⟩ := eq_smul_graphState_of_stabilized H ψ₂ hψ₂_stab
  have hC₂_unit : tensorOp C₂ ∈ unitaryGroup (V → Bool) ℂ :=
    tensorOp_mem_unitaryGroup fun v => (hC₂_cliff v).mem_unitaryGroup
  have hC₂_inv : (tensorOp C₂)ᴴ * tensorOp C₂ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC₂_unit
  have hnorm_c0 : ‖c₀‖ = 1 := by
    have hnorm_pres : ∑ x : V → Bool, ‖ψ₂ x‖ ^ 2 = ∑ x : V → Bool, ‖ψ.ofLp x‖ ^ 2 := by
      have h1 : ∀ (v : (V → Bool) → ℂ),
          ((∑ x : V → Bool, ‖v x‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : star ψ₂ ⬝ᵥ ψ₂ = star ψ.ofLp ⬝ᵥ ψ.ofLp := by
        dsimp only [ψ₂]
        have h3 : star (tensorOp C₂ *ᵥ ψ.ofLp) ⬝ᵥ (tensorOp C₂ *ᵥ ψ.ofLp) =
            star ψ.ofLp ⬝ᵥ (((tensorOp C₂)ᴴ * tensorOp C₂) *ᵥ ψ.ofLp) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec]
        rw [h3, hC₂_inv, Matrix.one_mulVec]
      have h3 : ((∑ x : V → Bool, ‖ψ₂ x‖ ^ 2 : ℝ) : ℂ) =
          ((∑ x : V → Bool, ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h1, h2]
      exact_mod_cast h3
    have hsumψ : ∑ x : V → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnormψ, one_pow]
    have hsumH : ∑ x : V → Bool, ‖(graphState H).ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_graphState H, one_pow]
    have hsum2 : ∑ x : V → Bool, ‖ψ₂ x‖ ^ 2 = ‖c₀‖ ^ 2 := by
      rw [hc₀]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hsumH, mul_one]
    nlinarith [norm_nonneg c₀]
  have hc0_ne : c₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm_c0; norm_num at hnorm_c0
  refine ⟨H, fun v => (C₂ v)ᴴ, c₀⁻¹, by rw [norm_inv, hnorm_c0, inv_one],
    fun v => (hC₂_cliff v).conjTranspose, ?_⟩
  have hinv : tensorOp (fun v => (C₂ v)ᴴ) *ᵥ ψ₂ = ψ.ofLp := by
    dsimp only [ψ₂]
    rw [Matrix.mulVec_mulVec, ← tensorOp_conjTranspose, hC₂_inv, Matrix.one_mulVec]
  rw [hc₀, Matrix.mulVec_smul] at hinv
  have := congrArg (c₀⁻¹ • ·) hinv
  simpa [smul_smul, inv_mul_cancel₀ hc0_ne] using this

end StabilizerStates

end Papers.arxiv_2309_09956
