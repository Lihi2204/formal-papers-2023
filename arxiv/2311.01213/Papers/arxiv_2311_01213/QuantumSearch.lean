module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Ablayev, Marat Ablayev, Nailya
   Salikhova, "Hybrid classical-quantum text search based on hashing", arXiv:2311.01213,
   https://arxiv.org/abs/2311.01213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_01213/README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2311_01213.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum Gates, Auxiliary Procedure A1, and Property 1

This module formalizes the quantum query model, basic single-qubit gates (`I, X, Z, H`), and the
auxiliary quantum search procedure `𝒜1` from Farid Ablayev, Marat Ablayev, and Nailya Salikhova,
*Hybrid classical-quantum text search based on hashing* (`arXiv:2311.01213`, Sections 2, 3.1, 4.2,
and 4.3):

* Basic single-qubit gates `I, X, Z, H` (`main.tex:154-180`), referencing `Cslib.Quantum.pauliX`,
  `Cslib.Quantum.pauliZ`, and `Cslib.Quantum.Gate.hadamardMatrix`.
* The three-register vocabulary Hilbert space `VocabState n l = ℂ^{Fin n × BitString l × Bool}`,
  explicitly shown to be unitarily equivalent to `Cslib.Quantum.Qubits (q + l + 1)` when `n = 2^q`.
* The initial quantum vocabulary state `|string⟩ = n^{-1/2} ∑_k |k⟩ ⊗ |v_k⟩ ⊗ |1⟩`
  (`main.tex:232-238`).
* The three-step phase-kickback oracle `𝒪_{f_v} = (I ⊗ H) ∘ (I ⊗ U_{f_v}) ∘ (I ⊗ H)`
  (`main.tex:257-283`), with a proof of the exact phase-kickback identity restoring the ancilla to
  `|1⟩`.
* The reflection diffusion operator `2|string⟩⟨string| - I`, isometric conjugation to
  `Cslib.Quantum.grover`, exact Grover amplitude recurrence and closed form (`main.tex:431-455`),
  **Property 1** (`\label{pr1}`, `main.tex:423-462`), and the `1/n` error bound (`main.tex:515`).
* Concrete counterexamples documenting the Section 3.1 (`main.tex:286-288`) informal diffusion
  formula (`1 / log n` normalization and index-register-only action).

## Main definitions

* `Papers.arxiv_2311_01213.VocabState`: quantum Hilbert space for procedure `𝒜1`.
* `Papers.arxiv_2311_01213.vocabState`: initial quantum vocabulary state `|string⟩`.
* `Papers.arxiv_2311_01213.vocabPhaseOracle`: three-step phase-kickback oracle `𝒪_{f_v}`.
* `Papers.arxiv_2311_01213.vocabDiffusion`: reflection `2|string⟩⟨string| - I`.
* `Papers.arxiv_2311_01213.groverIter`, `Papers.arxiv_2311_01213.groverSteps`: Grover
  iterations and optimal iteration count `⌊π / (4 θ)⌋`.
* `Papers.arxiv_2311_01213.procA1Dist`, `Papers.arxiv_2311_01213.procA1ErrorProb`: Born-rule
  output distribution and error probability of procedure `𝒜1`.

## Main results

* `Papers.arxiv_2311_01213.vocabStateEquivQubits`: unitary equivalence with `q + l + 1` qubits.
* `Papers.arxiv_2311_01213.vocabPhaseOracle_apply`: exact phase-kickback formula.
* `Papers.arxiv_2311_01213.groverIter_eq_embedVocab_run`: commutation with `Cslib.Quantum.grover`.
* `Papers.arxiv_2311_01213.groverAlpha_succ`, `Papers.arxiv_2311_01213.groverBeta_succ`:
  amplitude recurrence (`main.tex:443`).
* `Papers.arxiv_2311_01213.property_pr1_query_bound`,
  `Papers.arxiv_2311_01213.property_pr1_isBigO`: Property 1.
* `Papers.arxiv_2311_01213.procA1_error_le`: `Er^{𝒜1} ≤ 1 / n` (`main.tex:515-517`).
* `Papers.arxiv_2311_01213.literal_R_diffusion_not_unitary`,
  `Papers.arxiv_2311_01213.firstRegister_diffusion_no_amplification`: counterexamples for the
  Section 3.1 prose formula (`main.tex:286-288`).
-/

public section

namespace Papers.arxiv_2311_01213

open Finset Matrix Real
open scoped ComplexInnerProductSpace ENNReal

/-! ### Basic single-qubit gates `I, X, Z, H` (`main.tex:154-180`) -/

/-- The single-qubit identity gate `I` (`main.tex:158-159`). -/
abbrev gateI : Matrix Bool Bool ℂ := (1 : Matrix Bool Bool ℂ)

/-- The single-qubit NOT (Pauli-`X`) gate `X` (`main.tex:161-166`), referencing
`Cslib.Quantum.pauliX`. -/
noncomputable abbrev gateX : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX

/-- The single-qubit phase-flip (Pauli-`Z`) gate `Z` (`main.tex:168-172`), referencing
`Cslib.Quantum.pauliZ`. -/
noncomputable abbrev gateZ : Matrix Bool Bool ℂ := Cslib.Quantum.pauliZ

/-- The single-qubit Hadamard gate `H` (`main.tex:174-178`), referencing
`Cslib.Quantum.Gate.hadamardMatrix`. -/
noncomputable abbrev gateH : Matrix Bool Bool ℂ := Cslib.Quantum.Gate.hadamardMatrix

/-- All four basic single-qubit gates `I, X, Z, H` are unitary (`main.tex:154-180`). -/
theorem basic_gates_unitary :
    gateI ∈ Matrix.unitaryGroup Bool ℂ ∧
      gateX ∈ Matrix.unitaryGroup Bool ℂ ∧
      gateZ ∈ Matrix.unitaryGroup Bool ℂ ∧
      gateH ∈ Matrix.unitaryGroup Bool ℂ :=
  ⟨one_mem _, Cslib.Quantum.pauliX_mem_unitaryGroup, Cslib.Quantum.pauliZ_mem_unitaryGroup,
    Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup⟩

/-! ### Three-register vocabulary Hilbert space and qubit count (`main.tex:232-238`) -/

/-- The Hilbert space `ℂ^{Fin n × BitString l × Bool}` for auxiliary procedure `𝒜1`:
index register `|k⟩`, hashed-word register `|v_k⟩` (`l` qubits), and auxiliary qubit `|b⟩`. -/
abbrev VocabState (n l : ℕ) :=
  EuclideanSpace ℂ (Fin n × Cslib.BitString l × Bool)

/-- Basis bijection between `Fin (2^q) × BitString l × Bool` and `BitString (q + l + 1)`. -/
def vocabBasisEquiv (q l : ℕ) :
    (Fin (2 ^ q) × Cslib.BitString l × Bool) ≃ Cslib.BitString (q + l + 1) where
  toFun p := Fin.snoc (Fin.append ((Cslib.BitString.equivFin q).symm p.1) p.2.1) p.2.2
  invFun x :=
    (Cslib.BitString.equivFin q (Cslib.BitString.fstBits (Fin.init x)),
      Cslib.BitString.sndBits (Fin.init x), x (Fin.last (q + l)))
  left_inv p := by
    rcases p with ⟨k, v, b⟩
    simp only [Fin.init_snoc, Fin.snoc_last, Cslib.BitString.fstBits_append,
      Cslib.BitString.sndBits_append, Equiv.apply_symm_apply]
  right_inv x := by
    simp only [Equiv.symm_apply_apply, Cslib.BitString.append_fstBits_sndBits, Fin.snoc_init_self]

/-- When `n = 2^q`, the vocabulary Hilbert space `VocabState (2^q) l` is unitarily equivalent to
the `(q + l + 1)`-qubit space `Cslib.Quantum.Qubits (q + l + 1)`. -/
noncomputable def vocabStateEquivQubits (q l : ℕ) :
    VocabState (2 ^ q) l ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits (q + l + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (vocabBasisEquiv q l)

/-- The initial quantum vocabulary state `|string⟩ = n^{-1/2} ∑_k |k⟩ ⊗ |v_k⟩ ⊗ |1⟩` prepared by
pre-procedure `𝒫` (`main.tex:232-238`). -/
noncomputable def vocabState {n l : ℕ} (V : Fin n → Cslib.BitString l) : VocabState n l :=
  WithLp.toLp 2 fun p =>
    if p.2.1 = V p.1 ∧ p.2.2 = true then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0

/-- Coordinate formula for `vocabState V`. -/
theorem vocabState_apply {n l : ℕ} (V : Fin n → Cslib.BitString l)
    (p : Fin n × Cslib.BitString l × Bool) :
    (vocabState V).ofLp p =
      if p.2.1 = V p.1 ∧ p.2.2 = true then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- The linear isometry embedding `|k, b, ()⟩ ↦ |k, V k, b⟩` from `Cslib.Quantum.State n Unit`
into `VocabState n l`. -/
noncomputable def embedVocab {n l : ℕ} (V : Fin n → Cslib.BitString l) :
    Cslib.Quantum.State n Unit →ₗᵢ[ℂ] VocabState n l where
  toFun ψ := WithLp.toLp 2 fun p => if p.2.1 = V p.1 then ψ.ofLp (p.1, p.2.2, ()) else 0
  map_add' ψ φ := by
    ext p
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Fin n × Cslib.BitString l × Bool =>
        if p.2.1 = V p.1 then ψ.ofLp (p.1, p.2.2, ()) else 0)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.univ_unit, Finset.sum_singleton]
      rw [Finset.sum_eq_single (V k) (fun x _ hx => by simp [hx]) (by simp)]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `embedVocab V`. -/
theorem embedVocab_apply {n l : ℕ} (V : Fin n → Cslib.BitString l)
    (ψ : Cslib.Quantum.State n Unit) (p : Fin n × Cslib.BitString l × Bool) :
    (embedVocab V ψ).ofLp p = if p.2.1 = V p.1 then ψ.ofLp (p.1, p.2.2, ()) else 0 := by
  rfl

/-- `embedVocab V` maps `Cslib.Quantum.uniform n` to the initial vocabulary state `vocabState V`. -/
theorem embedVocab_uniform {n l : ℕ} (V : Fin n → Cslib.BitString l) :
    embedVocab V (Cslib.Quantum.uniform n) = vocabState V := by
  ext ⟨k, x, b⟩
  simp only [embedVocab_apply, Cslib.Quantum.uniform, Cslib.Quantum.groverControl_mk,
    vocabState_apply]
  by_cases hx : x = V k <;> cases b <;> simp [hx]

/-- `embedVocab V` sends computational basis states `|k, b, ()⟩` to `|k, V k, b⟩`. -/
theorem embedVocab_ket {n l : ℕ} (V : Fin n → Cslib.BitString l) (k : Fin n) (b : Bool) :
    embedVocab V (Cslib.Quantum.ket (k, b, ())) = Cslib.Quantum.ket (k, V k, b) := by
  ext ⟨k', x, b'⟩
  simp only [embedVocab_apply, Cslib.Quantum.ket_apply, Prod.mk.injEq, and_true]
  by_cases hk : k' = k
  · subst hk
    by_cases hx : x = V k' <;> by_cases hb : b' = b <;> simp [hx, hb]
  · by_cases hx : x = V k' <;> simp [hk, hx]

/-- For `n > 0`, the initial quantum vocabulary state `|string⟩` is a unit vector. -/
theorem norm_vocabState {n l : ℕ} (hn : 0 < n) (V : Fin n → Cslib.BitString l) :
    ‖vocabState V‖ = 1 := by
  rw [← embedVocab_uniform, (embedVocab V).norm_map, Cslib.Quantum.norm_uniform hn]

/-! ### Three-step phase-kickback oracle `𝒪_{f_v}` (`main.tex:257-283`) -/

private noncomputable def hadamardAuxLin (n l : ℕ) : VocabState n l →ₗ[ℂ] VocabState n l where
  toFun ψ := WithLp.toLp 2 fun p =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (ψ.ofLp (p.1, p.2.1, false) + (if p.2.2 then -1 else 1) * ψ.ofLp (p.1, p.2.1, true))
  map_add' ψ φ := by
    ext ⟨k, x, b⟩
    simp only [PiLp.add_apply]
    ring
  map_smul' c ψ := by
    ext ⟨k, x, b⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem hadamardAuxLin_involutive (n l : ℕ) (ψ : VocabState n l) :
    hadamardAuxLin n l (hadamardAuxLin n l ψ) = ψ := by
  ext ⟨k, x, b⟩
  simp only [hadamardAuxLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  have hsq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  cases b
  · simp only [Bool.false_eq_true, ite_false, one_mul, ite_true, neg_one_mul]
    linear_combination (2 * ψ.ofLp (k, x, false)) * hsq
  · simp only [Bool.false_eq_true, ite_false, one_mul, ite_true, neg_one_mul]
    linear_combination (2 * ψ.ofLp (k, x, true)) * hsq

private theorem norm_hadamardAuxLin (n l : ℕ) (ψ : VocabState n l) :
    ‖hadamardAuxLin n l ψ‖ = ‖ψ‖ := by
  have hsq : ‖hadamardAuxLin n l ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fintype.sum_bool, hadamardAuxLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      ite_true, neg_one_mul, Bool.false_eq_true, ite_false, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
    have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (ψ.ofLp (k, x, false)) (ψ.ofLp (k, x, true))
    have hsub : ψ.ofLp (k, x, false) + -ψ.ofLp (k, x, true) =
        ψ.ofLp (k, x, false) - ψ.ofLp (k, x, true) := sub_eq_add_neg _ _
    rw [hsub, mul_pow, mul_pow, hinv2]
    nlinarith [sq_nonneg ‖ψ.ofLp (k, x, false)‖, sq_nonneg ‖ψ.ofLp (k, x, true)‖]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Step 1 and Step 3 of oracle `𝒪_{f_v}` (`main.tex:263-267, 275-280`): the Hadamard operator
`I^{\otimes(\log n + l)} ⊗ H` acting on the auxiliary qubit. -/
noncomputable def hadamardAux {n l : ℕ} : VocabState n l ≃ₗᵢ[ℂ] VocabState n l where
  toFun := hadamardAuxLin n l
  invFun := hadamardAuxLin n l
  left_inv := hadamardAuxLin_involutive n l
  right_inv := hadamardAuxLin_involutive n l
  map_add' := (hadamardAuxLin n l).map_add
  map_smul' := (hadamardAuxLin n l).map_smul
  norm_map' := norm_hadamardAuxLin n l

/-- Coordinate formula for `hadamardAux`. -/
theorem hadamardAux_apply {n l : ℕ} (ψ : VocabState n l) (k : Fin n) (x : Cslib.BitString l)
    (b : Bool) :
    (hadamardAux ψ).ofLp (k, x, b) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (k, x, false) + (if b then -1 else 1) * ψ.ofLp (k, x, true)) := by
  rfl

/-- Step 2 of oracle `𝒪_{f_v}` (`main.tex:268-274`): the unitary bit-oracle
`I^{\otimes \log n} ⊗ U_{f_v}` sending `|k, x, b⟩ ↦ |k, x, b ⊕ f_v(x)⟩` where
`f_v(x) = decide (x = v)`. -/
noncomputable def bitOracle {n l : ℕ} (v : Cslib.BitString l) :
    VocabState n l ≃ₗᵢ[ℂ] VocabState n l :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    { toFun := fun p => (p.1, p.2.1, xor p.2.2 (decide (p.2.1 = v)))
      invFun := fun p => (p.1, p.2.1, xor p.2.2 (decide (p.2.1 = v)))
      left_inv := fun ⟨k, x, b⟩ => by cases b <;> by_cases h : x = v <;> simp [h]
      right_inv := fun ⟨k, x, b⟩ => by cases b <;> by_cases h : x = v <;> simp [h] }

/-- Coordinate formula for `bitOracle v`. -/
theorem bitOracle_apply {n l : ℕ} (v : Cslib.BitString l) (ψ : VocabState n l)
    (k : Fin n) (x : Cslib.BitString l) (b : Bool) :
    (bitOracle v ψ).ofLp (k, x, b) = ψ.ofLp (k, x, xor b (decide (x = v))) := by
  simp [bitOracle, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The three-step oracle `𝒪_{f_v} = (I ⊗ H) ∘ (I ⊗ U_{f_v}) ∘ (I ⊗ H)` (`main.tex:257-283`). -/
noncomputable def vocabPhaseOracle {n l : ℕ} (v : Cslib.BitString l) :
    VocabState n l ≃ₗᵢ[ℂ] VocabState n l :=
  hadamardAux.trans ((bitOracle v).trans hadamardAux)

/-- **Phase kickback identity** (`main.tex:262-283`): the three-step circuit `𝒪_{f_v}` multiplies
each basis amplitude `|k, x, b⟩` by `(-1)^{b · f_v(x)}` and restores the auxiliary qubit `|1⟩`. -/
theorem vocabPhaseOracle_apply {n l : ℕ} (v : Cslib.BitString l) (ψ : VocabState n l)
    (k : Fin n) (x : Cslib.BitString l) (b : Bool) :
    (vocabPhaseOracle v ψ).ofLp (k, x, b) =
      (if b && decide (x = v) then (-1 : ℂ) else 1) * ψ.ofLp (k, x, b) := by
  simp only [vocabPhaseOracle, LinearIsometryEquiv.trans_apply, hadamardAux_apply, bitOracle_apply]
  have hsq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  by_cases hx : x = v
  · subst hx
    cases b
    · simp only [decide_true, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
      linear_combination (2 * ψ.ofLp (k, x, false)) * hsq
    · simp only [decide_true, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.true_and,
        Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
      linear_combination (-2 * ψ.ofLp (k, x, true)) * hsq
  · cases b
    · simp only [hx, decide_false, Bool.xor_false, Bool.false_and, Bool.false_eq_true, ite_false,
        ite_true, one_mul, neg_one_mul]
      linear_combination (2 * ψ.ofLp (k, x, false)) * hsq
    · simp only [hx, decide_false, Bool.xor_false, Bool.and_false, Bool.false_eq_true, ite_false,
        ite_true, one_mul, neg_one_mul]
      linear_combination (2 * ψ.ofLp (k, x, true)) * hsq

/-- Action of `𝒪_{f_v}` on basis states `|k, x, 1⟩` (`main.tex:279-283`): applies phase
`(-1)^{f_v(x)}` and restores the auxiliary qubit to `|1⟩`. -/
theorem vocabPhaseOracle_ket_true {n l : ℕ} (v : Cslib.BitString l) (k : Fin n)
    (x : Cslib.BitString l) :
    vocabPhaseOracle v (Cslib.Quantum.ket (k, x, true)) =
      (if x = v then (-1 : ℂ) else 1) • Cslib.Quantum.ket (k, x, true) := by
  ext ⟨k', x', b'⟩
  rw [vocabPhaseOracle_apply, PiLp.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
  by_cases hp : (k', x', b') = (k, x, true)
  · rcases Prod.mk.inj hp with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    by_cases hx : x' = v <;> simp [hx]
  · simp [hp]

/-- `vocabPhaseOracle v` intertwines `embedVocab V` with `Cslib.Quantum.phaseOracle`. -/
theorem vocabPhaseOracle_embedVocab {n l : ℕ} (V : Fin n → Cslib.BitString l)
    (v : Cslib.BitString l) (ψ : Cslib.Quantum.State n Unit) :
    vocabPhaseOracle v (embedVocab V ψ) =
      embedVocab V (Cslib.Quantum.phaseOracle (fun k => decide (V k = v)) ψ) := by
  ext ⟨k, x, b⟩
  rw [vocabPhaseOracle_apply, embedVocab_apply, embedVocab_apply, Cslib.Quantum.phaseOracle_apply]
  by_cases hx : x = V k
  · subst hx
    simp
  · simp [hx]

/-! ### Diffusion operator, Grover iterations, and amplitude recurrence (`main.tex:429-462`) -/

/-- The Grover diffusion (inversion about the mean) operator `2|string⟩⟨string| - I` on
`VocabState n l`, realizing the reflection about `vocabState V` used in Section 4.2
(`main.tex:437-451`). -/
noncomputable def vocabDiffusion {n l : ℕ} (V : Fin n → Cslib.BitString l) :
    VocabState n l ≃ₗᵢ[ℂ] VocabState n l :=
  (ℂ ∙ vocabState V).reflection

/-- `vocabDiffusion V` intertwines `embedVocab V` with `Cslib.Quantum.diffusion n`. -/
theorem vocabDiffusion_embedVocab {n l : ℕ} (V : Fin n → Cslib.BitString l)
    (ψ : Cslib.Quantum.State n Unit) :
    vocabDiffusion V (embedVocab V ψ) = embedVocab V (Cslib.Quantum.diffusion n ψ) := by
  rw [vocabDiffusion, Cslib.Quantum.diffusion, Submodule.reflection_apply,
    Submodule.reflection_apply, Submodule.starProjection_singleton,
    Submodule.starProjection_singleton, ← embedVocab_uniform V,
    (embedVocab V).inner_map_map, (embedVocab V).norm_map]
  simp only [map_sub, map_nsmul, LinearIsometry.map_smul]

/-- State `|string_j⟩` after `j` Grover iterations of procedure `𝒜1` on vocabulary `V` and
target word `v` (`main.tex:437-449`). -/
noncomputable def groverIter {n l : ℕ} (V : Fin n → Cslib.BitString l) (v : Cslib.BitString l) :
    ℕ → VocabState n l
  | 0 => vocabState V
  | j + 1 => vocabDiffusion V (vocabPhaseOracle v (groverIter V v j))

/-- Exact commutation between `groverIter V v j` on the three-register vocabulary space and
`Cslib.Quantum.run (Cslib.Quantum.grover n)` on `Cslib.Quantum.State n Unit`. -/
theorem groverIter_eq_embedVocab_run {n l : ℕ} (V : Fin n → Cslib.BitString l)
    (v : Cslib.BitString l) (j : ℕ) :
    groverIter V v j =
      embedVocab V (Cslib.Quantum.run (Cslib.Quantum.grover n) (Cslib.Quantum.uniform n)
        (fun k => decide (V k = v)) j) := by
  induction j with
  | zero =>
    simp [groverIter, Cslib.Quantum.run, Cslib.Quantum.grover, embedVocab_uniform]
  | succ j ih =>
    simp only [groverIter, Cslib.Quantum.run, Cslib.Quantum.grover,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [ih, vocabPhaseOracle_embedVocab, vocabDiffusion_embedVocab]

/-- Every Grover iterate `groverIter V v j` is a unit vector when `n > 0`. -/
theorem norm_groverIter {n l : ℕ} (hn : 0 < n) (V : Fin n → Cslib.BitString l)
    (v : Cslib.BitString l) (j : ℕ) : ‖groverIter V v j‖ = 1 := by
  rw [groverIter_eq_embedVocab_run, (embedVocab V).norm_map, Cslib.Quantum.norm_run,
    Cslib.Quantum.norm_uniform hn]

/-- Marked-state amplitude `α_j = sin((2j + 1) θ)` (`main.tex:454`). -/
noncomputable def groverAlpha (n j : ℕ) : ℝ :=
  Real.sin ((2 * (j : ℝ) + 1) * Cslib.Quantum.groverAngle n)

/-- Unmarked-state amplitude `β_j = cos((2j + 1) θ) / √(n - 1)` (`main.tex:454`). -/
noncomputable def groverBeta (n j : ℕ) : ℝ :=
  Real.cos ((2 * (j : ℝ) + 1) * Cslib.Quantum.groverAngle n) / Real.sqrt ((n : ℝ) - 1)

private theorem sin_groverAngle_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.sin (Cslib.Quantum.groverAngle n) = (Real.sqrt n)⁻¹ := by
  rw [Cslib.Quantum.groverAngle]
  exact Real.sin_arcsin (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg n)])
    ((inv_le_one₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))))

private theorem cos_groverAngle_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (Cslib.Quantum.groverAngle n) = Real.sqrt ((n : ℝ) - 1) / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Cslib.Quantum.groverAngle, Real.cos_arcsin, inv_pow, Real.sq_sqrt hn0.le]
  have hsub : (1 : ℝ) - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
  rw [hsub, Real.sqrt_div (by exact_mod_cast (by omega : 0 ≤ (n : ℤ) - 1))]

/-- Initial amplitudes `α₀ = β₀ = 1 / √n` (`main.tex:431`). -/
theorem groverAlpha_beta_zero {n : ℕ} (hn : 2 ≤ n) :
    groverAlpha n 0 = (Real.sqrt n)⁻¹ ∧ groverBeta n 0 = (Real.sqrt n)⁻¹ := by
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsr_ne : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  refine ⟨?_, ?_⟩
  · simp [groverAlpha, sin_groverAngle_eq hn]
  · simp only [groverBeta, Nat.cast_zero, mul_zero, zero_add, one_mul, cos_groverAngle_eq hn]
    rw [div_div_cancel_left₀ hsr_ne]

/-- Normalization identity `α_j² + (n - 1) β_j² = 1` (`main.tex:431, 451`). -/
theorem groverAlpha_sq_add_mul_groverBeta_sq {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    groverAlpha n j ^ 2 + ((n : ℝ) - 1) * groverBeta n j ^ 2 = 1 := by
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [groverAlpha, groverBeta, div_pow, Real.sq_sqrt hsub_pos.le,
    mul_div_cancel₀ _ hsub_pos.ne', Real.sin_sq_add_cos_sq]

/-- Amplitude recurrence for `α_{j+1}` and `β_{j+1}` (`main.tex:443`):
`α_{j+1} = ((n - 2)/n) α_j + (2(n - 1)/n) β_j` and `β_{j+1} = ((n - 2)/n) β_j - (2/n) α_j`. -/
theorem groverAlpha_beta_succ {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    groverAlpha n (j + 1) =
        (((n : ℝ) - 2) / n) * groverAlpha n j + (2 * ((n : ℝ) - 1) / n) * groverBeta n j ∧
      groverBeta n (j + 1) =
        (((n : ℝ) - 2) / n) * groverBeta n j - (2 / n) * groverAlpha n j := by
  set θ := Cslib.Quantum.groverAngle n
  have hn0 : (0 : ℝ) < n := by positivity
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs := sin_groverAngle_eq hn
  have hc := cos_groverAngle_eq hn
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sqrt ((n : ℝ) - 1) / n := by
    rw [Real.sin_two_mul, hs, hc]
    field_simp
    rw [Real.sq_sqrt hn0.le]
  have hcos2 : Real.cos (2 * θ) = ((n : ℝ) - 2) / n := by
    rw [Real.cos_two_mul', hs, hc, div_pow, inv_pow, Real.sq_sqrt hsub_pos.le,
      Real.sq_sqrt hn0.le]
    field_simp
    ring
  have harg : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * (j : ℝ) + 1) * θ + 2 * θ := by
    push_cast
    ring
  have hsr_ne : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hsr_sq : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hsub_pos.le
  refine ⟨?_, ?_⟩
  · rw [groverAlpha, groverAlpha, groverBeta, harg, Real.sin_add, hcos2, hsin2]
    field_simp
    linear_combination (2 * Real.cos ((2 * (j : ℝ) + 1) * θ)) * hsr_sq
  · rw [groverBeta, groverBeta, groverAlpha, harg, Real.cos_add, hcos2, hsin2]
    field_simp
    ring

/-- Explicit state decomposition of `|string_j⟩` in terms of `α_j` and `β_j` (`main.tex:447-449`)
when `v` occurs uniquely at `k₀` in `V`. -/
theorem groverIter_apply_unique {n l : ℕ} (hn : 2 ≤ n) (V : Fin n → Cslib.BitString l)
    (v : Cslib.BitString l) (huniq : OccursUniquely V v) (j : ℕ)
    (p : Fin n × Cslib.BitString l × Bool) :
    (groverIter V v j).ofLp p =
      if p.2.1 = V p.1 ∧ p.2.2 = true then
        ((if p.1 = uniqueIndex huniq then groverAlpha n j else groverBeta n j : ℝ) : ℂ)
      else 0 := by
  have hmark : (fun k : Fin n => decide (V k = v)) = Cslib.Quantum.marked (uniqueIndex huniq) := by
    funext k
    simp [Cslib.Quantum.marked, eq_uniqueIndex_iff huniq]
  rw [groverIter_eq_embedVocab_run, hmark, embedVocab_apply,
    Cslib.Quantum.run_grover hn (uniqueIndex huniq) j]
  rcases p with ⟨k, x, b⟩
  by_cases hx : x = V k <;> cases b <;> simp [hx, groverAlpha, groverBeta]

/-! ### Measurement, Procedure `𝒜1`, and Property 1 -/

/-- Optimal number of Grover iterations `⌊π / (4 θ)⌋` where `θ = arcsin(1 / √n)`
(`main.tex:458-460`). -/
noncomputable def groverSteps (n : ℕ) : ℕ :=
  ⌊Real.pi / (4 * Cslib.Quantum.groverAngle n)⌋₊

/-- For `n = 4`, the optimal Grover iteration count is `1` (`θ = π / 6`, `⌊3 / 2⌋ = 1`). -/
theorem groverSteps_four : groverSteps 4 = 1 := by
  rw [groverSteps]
  have hang : Cslib.Quantum.groverAngle 4 = Real.pi / 6 := by
    rw [Cslib.Quantum.groverAngle]
    have hsq4 : Real.sqrt (4 : ℕ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4, ← one_div, ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [hang]
  have hval : Real.pi / (4 * (Real.pi / 6)) = 3 / 2 := by
    field_simp [Real.pi_pos.ne']
    ring
  rw [hval, Nat.floor_eq_iff (by norm_num)]
  norm_num

/-- Measurement probability of obtaining index `k` when measuring the index register of
`ψ : VocabState n l` (`main.tex:291`). -/
noncomputable def vocabMeasureProb {n l : ℕ} (ψ : VocabState n l) (k : Fin n) : ℝ :=
  Cslib.Quantum.measureProb ψ (Finset.univ.filter fun p => p.1 = k)

/-- `vocabMeasureProb` is nonnegative. -/
theorem vocabMeasureProb_nonneg {n l : ℕ} (ψ : VocabState n l) (k : Fin n) :
    0 ≤ vocabMeasureProb ψ k :=
  Cslib.Quantum.measureProb_nonneg _ _

/-- Measuring the index register of `embedVocab V φ` agrees with `Cslib.Quantum.regProb φ`. -/
theorem vocabMeasureProb_embedVocab {n l : ℕ} (V : Fin n → Cslib.BitString l)
    (φ : Cslib.Quantum.State n Unit) (k : Fin n) :
    vocabMeasureProb (embedVocab V φ) k = Cslib.Quantum.regProb φ k := by
  rw [vocabMeasureProb, Cslib.Quantum.measureProb, Cslib.Quantum.regProb_eq_sum]
  have hfilt : (Finset.univ.filter fun p : Fin n × Cslib.BitString l × Bool => p.1 = k) =
      Finset.univ.map ⟨fun q : Cslib.BitString l × Bool => (k, q),
        fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨j, q⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun h => ⟨q, h ▸ rfl⟩, fun ⟨_, h⟩ => (Prod.mk.inj h).1.symm⟩
  rw [hfilt, Finset.sum_map]
  change ∑ q : Cslib.BitString l × Bool, ‖(embedVocab V φ).ofLp (k, q)‖ ^ 2 = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [embedVocab_apply, Fintype.univ_unit, sum_singleton]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (V k) (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- Output probability distribution (`PMF (Fin n)`) of auxiliary quantum procedure `𝒜1` on
vocabulary `V` and target word `v` (`main.tex:240-291`). -/
noncomputable def procA1Dist {n l : ℕ} (V : Fin n → Cslib.BitString l) (v : Cslib.BitString l)
    (hn : 0 < n) : PMF (Fin n) :=
  (Cslib.Quantum.measure (groverIter V v (groverSteps n))
    (norm_groverIter hn V v (groverSteps n))).map Prod.fst

/-- Probability of measuring a specific index `k` from `procA1Dist`. -/
theorem procA1Dist_apply {n l : ℕ} (V : Fin n → Cslib.BitString l) (v : Cslib.BitString l)
    (hn : 0 < n) (k : Fin n) :
    procA1Dist V v hn k =
      ENNReal.ofReal (vocabMeasureProb (groverIter V v (groverSteps n)) k) := by
  let S : Finset (Fin n × Cslib.BitString l × Bool) :=
    Finset.univ.filter fun p => p.1 = k
  have hpre : ((Prod.fst : Fin n × Cslib.BitString l × Bool → Fin n) ⁻¹' ({k} : Set (Fin n))) =
      (S : Set (Fin n × Cslib.BitString l × Bool)) := by
    ext p
    simp [S]
  rw [procA1Dist, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre,
    Cslib.Quantum.measure_toOuterMeasure_apply]
  rfl

/-- Error probability `Er^{𝒜1}` of procedure `𝒜1` relative to target index `k₀`: the probability
of measuring an index `k ≠ k₀` (`main.tex:479, 515-517`). -/
noncomputable def procA1ErrorProb {n l : ℕ} (V : Fin n → Cslib.BitString l)
    (v : Cslib.BitString l) (k₀ : Fin n) (hn : 0 < n) : ℝ :=
  ((procA1Dist V v hn).toOuterMeasure {k | k ≠ k₀}).toReal

/-- Characterization of `procA1ErrorProb` as an outer measure under `procA1Dist`. -/
theorem procA1ErrorProb_eq {n l : ℕ} (V : Fin n → Cslib.BitString l)
    (v : Cslib.BitString l) (k₀ : Fin n) (hn : 0 < n) :
    procA1ErrorProb V v k₀ hn = ((procA1Dist V v hn).toOuterMeasure {k | k ≠ k₀}).toReal := by
  rfl

/-- **Property 1** (`\label{pr1}`, `main.tex:423-427`, explicit bound):
the query complexity `Q^{𝒜1}(n, m) = groverSteps n` satisfies `groverSteps n ≤ (π / 4) √n` for
every `n ≥ 2`. -/
theorem property_pr1_query_bound {n : ℕ} (hn : 2 ≤ n) :
    (groverSteps n : ℝ) ≤ Real.pi / 4 * Real.sqrt n := by
  have h := (Cslib.Quantum.grover_success hn ⟨0, by omega⟩).2
  simpa only [groverSteps, div_mul_eq_mul_div] using h

/-- **Property 1** (`\label{pr1}`, `main.tex:423-427`, asymptotic form):
`groverSteps n = O(√n)` as `n → ∞`. -/
theorem property_pr1_isBigO :
    (fun n : ℕ => (groverSteps n : ℝ)) =O[Filter.atTop] (fun n : ℕ => Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound (Real.pi / 4) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact property_pr1_query_bound hn

/-- Success probability of procedure `𝒜1` on a uniquely occurring word (`main.tex:458, 515-517`):
for `n ≥ 2`, measuring the index register yields the unique index `k₀` with probability at least
`1 - 1 / n`. -/
theorem procA1_success_ge {n l : ℕ} (hn : 2 ≤ n) (V : Fin n → Cslib.BitString l)
    (v : Cslib.BitString l) (huniq : OccursUniquely V v) :
    1 - (n : ℝ)⁻¹ ≤ vocabMeasureProb (groverIter V v (groverSteps n)) (uniqueIndex huniq) := by
  have hmark : (fun k : Fin n => decide (V k = v)) = Cslib.Quantum.marked (uniqueIndex huniq) := by
    funext k
    simp [Cslib.Quantum.marked, eq_uniqueIndex_iff huniq]
  rw [groverIter_eq_embedVocab_run, hmark, vocabMeasureProb_embedVocab]
  exact (Cslib.Quantum.grover_success hn (uniqueIndex huniq)).1

/-- Error bound `Er^{𝒜1} ≤ 1 / n` (`main.tex:515-517`) when `v` occurs uniquely at `k₀` in `V`. -/
theorem procA1_error_le {n l : ℕ} (hn : 2 ≤ n) (V : Fin n → Cslib.BitString l)
    (v : Cslib.BitString l) (huniq : OccursUniquely V v) :
    procA1ErrorProb V v (uniqueIndex huniq) (by omega) ≤ (n : ℝ)⁻¹ := by
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (procA1Dist V v (by omega)) {k | k ≠ uniqueIndex huniq}
  have hset : ({k : Fin n | k ≠ uniqueIndex huniq}ᶜ : Set (Fin n)) = {uniqueIndex huniq} := by
    ext k
    simp
  rw [hset, PMF.toOuterMeasure_apply_singleton, procA1Dist_apply,
    ENNReal.toReal_ofReal (vocabMeasureProb_nonneg _ _)] at hcompl
  have hsucc := procA1_success_ge hn V v huniq
  change ((procA1Dist V v (by omega)).toOuterMeasure {k | k ≠ uniqueIndex huniq}).toReal ≤ _
  linarith

/-! ### Section 3.1 diffusion operator counterexamples (`main.tex:286-288`) -/

/-- Counterexample 1 for Section 3.1 (`main.tex:286-288`): replacing `1 / n` by `1 / log₂ n` in
`ℛ = (1 / log₂ n) J_n` yields a non-unitary operator `2 ℛ - I` already at `n = 4` (`log₂ 4 = 2`). -/
theorem literal_R_diffusion_not_unitary :
    let R : Matrix (Fin 4) (Fin 4) ℂ := ((2 : ℂ)⁻¹) • Matrix.of (fun _ _ => (1 : ℂ))
    let D : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ) • R - (1 : Matrix (Fin 4) (Fin 4) ℂ)
    D ∉ Matrix.unitaryGroup (Fin 4) ℂ := by
  intro R D hmem
  have hmul : star D * D = 1 := (Matrix.mem_unitaryGroup_iff').mp hmem
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) hmul
  have hcalc : (star D * D) 0 0 = 3 := by
    simp only [D, R, Matrix.mul_apply, Matrix.star_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four]
    norm_num
  have hone : (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 0 = 1 := by simp
  rw [hcalc, hone] at h00
  norm_num at h00

/-- Applying the corrected `n × n` diffusion matrix `(2 / n) J_n - I_n` solely to the first
(index) register, leaving the entangled word register untouched. -/
noncomputable def firstRegisterDiffusion (n l : ℕ) : VocabState n l →ₗ[ℂ] VocabState n l where
  toFun ψ := WithLp.toLp 2 fun p =>
    2 * ((n : ℂ)⁻¹ * ∑ j : Fin n, ψ.ofLp (j, p.2.1, p.2.2)) - ψ.ofLp p
  map_add' ψ φ := by
    ext ⟨k, x, b⟩
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c ψ := by
    ext ⟨k, x, b⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Counterexample 2 for Section 3.1 (`main.tex:286-288`): even with the corrected `1 / n` factor,
applying the diffusion operator only on the index register (without uncomputing/reflecting on the
vocabulary subspace) yields zero amplitude amplification on a 4-element distinct vocabulary
(success probability `1/4` instead of `1` after 1 iteration). -/
theorem firstRegister_diffusion_no_amplification :
    let V : Fin 4 → Cslib.BitString 2 := (Cslib.BitString.equivFin 2).symm
    let v : Cslib.BitString 2 := V 0
    OccursUniquely V v ∧
      vocabMeasureProb (firstRegisterDiffusion 4 2 (vocabPhaseOracle v (vocabState V))) 0 = 1 / 4 ∧
      vocabMeasureProb (groverIter V v 1) 0 = 1 := by
  intro V v
  have huniq : OccursUniquely V v :=
    occursUniquely_of_unique 0 rfl fun k hk => (Cslib.BitString.equivFin 2).symm.injective hk
  refine ⟨huniq, ?_, ?_⟩
  · set ψ₁ := firstRegisterDiffusion 4 2 (vocabPhaseOracle v (vocabState V))
    have hprob : vocabMeasureProb ψ₁ 0 =
        ∑ x : Cslib.BitString 2, ∑ b : Bool, ‖ψ₁.ofLp (0, x, b)‖ ^ 2 := by
      rw [vocabMeasureProb, Cslib.Quantum.measureProb]
      have hfilt : (Finset.univ.filter fun p : Fin 4 × Cslib.BitString 2 × Bool => p.1 = 0) =
          Finset.univ.map ⟨fun q : Cslib.BitString 2 × Bool => (0, q),
            fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨j, q⟩
        simp only [mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun h => ⟨q, h ▸ rfl⟩, fun ⟨_, h⟩ => (Prod.mk.inj h).1.symm⟩
      rw [hfilt, Finset.sum_map, Fintype.sum_prod_type]
      rfl
    rw [hprob]
    have hsum_eq : ∑ x : Cslib.BitString 2, ∑ b : Bool, ‖ψ₁.ofLp (0, x, b)‖ ^ 2 =
        ∑ k : Fin 4, ‖ψ₁.ofLp (0, V k, true)‖ ^ 2 := by
      have hrew := Fintype.sum_equiv (Cslib.BitString.equivFin 2).symm
        (fun k : Fin 4 => ∑ b : Bool, ‖ψ₁.ofLp (0, V k, b)‖ ^ 2)
        (fun x : Cslib.BitString 2 => ∑ b : Bool, ‖ψ₁.ofLp (0, x, b)‖ ^ 2)
        (fun _ => rfl)
      rw [← hrew]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool]
      have hfalse : ψ₁.ofLp (0, V k, false) = 0 := by
        simp [ψ₁, firstRegisterDiffusion, vocabPhaseOracle_apply, vocabState_apply]
      simp [hfalse]
    rw [hsum_eq]
    have hterm : ∀ k : Fin 4, ‖ψ₁.ofLp (0, V k, true)‖ ^ 2 = 1 / 16 := by
      intro k
      have hval : ψ₁.ofLp (0, V k, true) = (1 / 4 : ℂ) := by
        simp only [ψ₁, firstRegisterDiffusion, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
          vocabPhaseOracle_apply, vocabState_apply, Bool.true_and, and_true]
        have hsqrt4 : (Real.sqrt (4 : ℕ) : ℝ) = 2 := by
          rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsum_j : ∑ j : Fin 4,
            (if decide (V k = v) then (-1 : ℂ) else 1) *
              (if V k = V j then (((Real.sqrt (4 : ℕ))⁻¹ : ℝ) : ℂ) else 0) =
            (if decide (V k = v) then (-1 : ℂ) else 1) * (((Real.sqrt (4 : ℕ))⁻¹ : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            have hne : V k ≠ V j :=
              fun h => hjk ((Cslib.BitString.equivFin 2).symm.injective h).symm
            simp [hne]
          · simp
        rw [hsum_j, hsqrt4]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [v, decide_true, ite_true]
          norm_num
        · have hne : V k ≠ V 0 := fun h => hk0 ((Cslib.BitString.equivFin 2).symm.injective h)
          simp only [v, hne, decide_false, Bool.false_eq_true, ite_false]
          norm_num
      rw [hval]
      norm_num
    simp [hterm]
    norm_num
  · have hmark : (fun k : Fin 4 => decide (V k = v)) = Cslib.Quantum.marked (0 : Fin 4) := by
      funext k
      simp only [Cslib.Quantum.marked, v]
      have hiff : V k = V 0 ↔ k = 0 := (Cslib.BitString.equivFin 2).symm.injective.eq_iff
      simp [hiff]
    rw [groverIter_eq_embedVocab_run, hmark, vocabMeasureProb_embedVocab,
      Cslib.Quantum.regProb_run_grover (by decide : 2 ≤ 4) 0 1]
    have hang : Cslib.Quantum.groverAngle 4 = Real.pi / 6 := by
      rw [Cslib.Quantum.groverAngle]
      have hsq4 : Real.sqrt (4 : ℕ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4, ← one_div, ← Real.sin_pi_div_six,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hang]
    have h3 : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by ring
    rw [h3, Real.sin_pi_div_two]
    norm_num

end Papers.arxiv_2311_01213
