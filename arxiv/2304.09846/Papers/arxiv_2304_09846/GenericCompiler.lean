module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09846.GenericPrimitives
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Publicly-Verifiable Deletion Compilers: FHE, WE, TRE, and Headline Theorems

This module completes the formalization of the Section 4 Remark (`main.tex:1062–1066`) and the
final Section 5 Theorem (`main.tex:1161–1167`) of Bartusek–Khurana–Malavolta–Poremba–Walter
(`arXiv:2304.09846`):

1. **Plain Classical Fully-Homomorphic Encryption with PVD (`PQFHE`)**: compiled homomorphic
   evaluation `PQFHE.pvEval`, homomorphic evaluation correctness `fhe_pvd_eval_correctness`, and
   OWF/OWSG security theorems (`thm_fhe_pvd_owf`, `thm_fhe_pvd_owsg`).
2. **Witness Encryption with PVD (`PQWitnessEncryption`)**: correctness on true instances,
   deletion correctness, and everlasting certified deletion on false instances from OWF and OWSG
   (`thm_we_pvd_owf`, `thm_we_pvd_owsg`).
3. **Timed-Release Encryption with PVD (`PQTimedReleaseEncryption`)**: `T(λ)`-time decryption
   correctness (`tre_pvd_decryption_correctness`) against QPT adversaries from OWF and OWSG
   (`thm_tre_pvd_owf`, `thm_tre_pvd_owsg`).
4. **Headline generic compiler theorems** bundling all six primitives (`PKE`, `Commitment`, `ABE`,
   `FHE`, `Witness Encryption`, `Timed-Release Encryption`) under OWF
   (`remark_generic_pvd_compiler_from_owf`) and under OWSG (`thm_generic_pvd_compiler_from_owsg`).

## Main definitions

* `Papers.arxiv_2304_09846.PQFHE`, `PQFHE.pvEval`, `fhePVDFromOWF`, `fhePVDFromOWSG`.
* `Papers.arxiv_2304_09846.PQWitnessEncryption`, `wePVDFromOWF`, `wePVDFromOWSG`.
* `Papers.arxiv_2304_09846.PQTimedReleaseEncryption`, `trePVDFromOWF`, `trePVDFromOWSG`.

## Main results

* `Papers.arxiv_2304_09846.remark_generic_pvd_compiler_from_owf`: OWF-based generic PVD compiler
  for all six primitives (`main.tex:1062–1066`).
* `Papers.arxiv_2304_09846.thm_generic_pvd_compiler_from_owsg`: OWSG-based generic PVD compiler
  for all six primitives (`main.tex:1161–1167`).
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### 3. Fully-Homomorphic Encryption with PVD (`main.tex:1063, 1165`) -/

/-- A plain classical post-quantum fully-homomorphic encryption scheme `(Gen, Enc, Dec, Eval,
EvalDec)`: `eval C` homomorphically evaluates `C(z_0 · w_0, ..., z_{ℓ-1} · w_{ℓ-1})` given `pk` and
`ℓ` pairs `(ct'_j, w_j)` of ciphertexts and classical masks (`BK23` §5). -/
structure PQFHE (pkLen skLen msgLen ctLen evalCtLen : ℕ → ℕ) where
  /-- Underlying post-quantum PKE scheme `(Gen, Enc, Dec)`. -/
  base : PQPKE pkLen skLen msgLen ctLen
  /-- Polynomial bound on evaluated ciphertext length. -/
  poly_evalCt : PolynomiallyBounded evalCtLen
  /-- Homomorphic evaluator for any `ℓ`-input Boolean circuit `C`. -/
  eval : ∀ {ℓ : ℕ}, QCircuit ℓ 1 0 →
    QPTFamily (fun k ↦ pkLen k + (ctLen k + msgLen k) * ℓ) evalCtLen (fun _ ↦ 0)
  /-- Decryption of evaluated ciphertexts to a single bit. -/
  evalDec : QPTFamily (fun k ↦ skLen k + evalCtLen k) (fun _ ↦ 1) (fun _ ↦ 0)

namespace PQFHE

/-- A classical circuit `C : QCircuit ℓ 1 0` deterministically computes Boolean function `f`. -/
@[expose]
def ComputesBoolFn {ℓ : ℕ} (C : QCircuit ℓ 1 0) (f : (Fin ℓ → Bool) → Bool) : Prop :=
  ∀ v : Fin ℓ → Bool, C.outcomeProb (pureState (ket v)) (fun _ ↦ f v) = 1

/-- Homomorphic evaluation success probability of `FHE` on classical encryptions of `z` and masks
`w` for target bit `outBit`. -/
@[expose]
noncomputable def evalSuccessProb {pkLen skLen msgLen ctLen evalCtLen : ℕ → ℕ}
    (E : PQFHE pkLen skLen msgLen ctLen evalCtLen) {ℓ : ℕ} (C : QCircuit ℓ 1 0) (k : ℕ)
    (z w : Fin ℓ → Fin (msgLen k) → Bool) (outBit : Bool) : ℝ :=
  ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, E.base.genProb k pk sk *
    (E.evalDec.circuit k).outcomeProb
      (tensorBits (pureState (ket sk))
        (((E.eval C).circuit k).decohClassical.evalChannel
          (tensorBits (pureState (ket pk))
            (tensorList ℓ fun j ↦
              tensorBits (E.base.encMix k pk (z j)) (pureState (ket (w j)))))))
      (fun _ ↦ outBit)

/-- Standard homomorphic evaluation correctness of `PQFHE`: for any Boolean circuit `C` computing
`f`, evaluating `C` on encryptions of `z_j` with masks `w_j` decrypts to `f (fun j ↦ z_j · w_j)`
with probability `1 - negl(λ)`. -/
@[expose]
def EvalCorrectness {pkLen skLen msgLen ctLen evalCtLen : ℕ → ℕ}
    (E : PQFHE pkLen skLen msgLen ctLen evalCtLen) : Prop :=
  ∀ {ℓ : ℕ} (C : QCircuit ℓ 1 0) (f : (Fin ℓ → Bool) → Bool) (_hC : ComputesBoolFn C f)
    (z w : ∀ k, Fin ℓ → Fin (msgLen k) → Bool),
    Negligible fun k ↦ Real.toNNReal
      (1 - E.evalSuccessProb C k (z k) (w k) (f fun j ↦ bitInnerProd (z k j) (w k j)))

/-- Compiled PVD homomorphic evaluation circuit `PV.Eval(pk, C, |ct_0⟩, ..., |ct_{ℓ-1}⟩)`
(`BK23` §5 / `main.tex:1063, 1165`): measures each quantum deletion state `|ψ_j⟩` in the Hadamard
basis to obtain `w_j` and invokes `E.eval C` on `(pk, (ct'_0, w_0), ..., (ct'_{ℓ-1}, w_{ℓ-1}))`. -/
noncomputable def pvEval {pkLen skLen msgLen ctLen evalCtLen : ℕ → ℕ}
    (E : PQFHE pkLen skLen msgLen ctLen evalCtLen) {ℓ : ℕ} (C : QCircuit ℓ 1 0) :
    QPTFamily (fun k ↦ pkLen k + (ctLen k + msgLen k) * ℓ) evalCtLen (fun _ ↦ 0) :=
  let hadMeas : QPTFamily msgLen (fun _ ↦ 0) msgLen :=
    ((QPTFamily.hadamardCircuit E.base.poly_msg).measureQuantum).decohClassical E.base.poly_msg
  let block : QPTFamily (fun k ↦ ctLen k + msgLen k) (fun _ ↦ 0) (fun k ↦ ctLen k + msgLen k) :=
    (QPTFamily.id E.base.poly_ct).tensor hadMeas
  ((QPTFamily.id E.base.poly_pk).tensor (block.tensorIter ℓ)).comp (E.eval C)

/-- Exact evaluation success probability of `E.pvEval C` on `ℓ` fresh PVD ciphertexts encrypting
bits `b : Fin ℓ → Bool`. -/
@[expose]
noncomputable def pvEvalSuccessProb {pkLen skLen msgLen ctLen evalCtLen : ℕ → ℕ}
    (E : PQFHE pkLen skLen msgLen ctLen evalCtLen) {ℓ : ℕ} (C : QCircuit ℓ 1 0) (k : ℕ)
    (b : Fin ℓ → Bool) (outBit : Bool) : ℝ :=
  ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, E.base.genProb k pk sk *
    (((distinctPairs (msgLen k)).card : ℝ)⁻¹ ^ ℓ *
      ∑ ps : Fin ℓ → (Fin (msgLen k) → Bool) × (Fin (msgLen k) → Bool),
        (if ∀ j, ps j ∈ distinctPairs (msgLen k) then (1 : ℝ) else 0) *
          (E.evalDec.circuit k).outcomeProb
            (tensorBits (pureState (ket sk))
              (((E.pvEval C).circuit k).decohClassical.evalChannel
                (tensorBits (pureState (ket pk))
                  (tensorList ℓ fun j ↦
                    tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                      (pureState (deletionState (ps j).1 (ps j).2 (b j)))))))
            (fun _ ↦ outBit))

/-- Homomorphic evaluation correctness of FHE with PVD: evaluating `E.pvEval C` on `ℓ` fresh PVD
ciphertexts encrypting `b` decrypts to `f b` with probability `1 - negl(λ)`. -/
@[expose]
def PVDEvalCorrectness {pkLen skLen msgLen ctLen evalCtLen : ℕ → ℕ}
    (E : PQFHE pkLen skLen msgLen ctLen evalCtLen) : Prop :=
  ∀ {ℓ : ℕ} (C : QCircuit ℓ 1 0) (f : (Fin ℓ → Bool) → Bool) (_hC : ComputesBoolFn C f)
    (b : Fin ℓ → Bool),
    Negligible fun k ↦ Real.toNNReal (1 - E.pvEvalSuccessProb C k b (f b))

end PQFHE

/-- Multilinear expansion of `tensorList` over a tuple of diagonal Hadamard mixtures. -/
private theorem tensorList_hadamard_expand {ctLen n : ℕ} :
    ∀ (ℓ : ℕ)
      (ρc : Fin ℓ → Matrix (Fin ctLen → Bool) (Fin ctLen → Bool) ℂ)
      (ps : Fin ℓ → (Fin n → Bool) × (Fin n → Bool))
      (b : Fin ℓ → Bool),
      (∀ j, (ps j).1 ≠ (ps j).2) →
      tensorList ℓ (fun j ↦
          tensorBits (ρc j)
            (((QCircuit.hadamardCircuit n).measureQuantum.decohClassical).evalChannel
              (pureState (deletionState (ps j).1 (ps j).2 (b j))))) =
        ∑ w : Fin ℓ → Fin n → Bool,
          ((∏ j : Fin ℓ,
              (QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
                (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j) : ℝ) : ℂ) •
            tensorList ℓ (fun j ↦ tensorBits (ρc j) (pureState (ket (w j))))
  | 0, _, _, _, _ => by
      simp [tensorList]
  | ℓ + 1, ρc, ps, b, hne => by
      simp only [tensorList]
      rw [tensorList_hadamard_expand ℓ (fun i ↦ ρc i.castSucc) (fun i ↦ ps i.castSucc)
        (fun i ↦ b i.castSucc) (fun i ↦ hne i.castSucc)]
      have hdm : (pureState (deletionState (ps (Fin.last ℓ)).1 (ps (Fin.last ℓ)).2
          (b (Fin.last ℓ)))).PosSemidef :=
        (isDensityMatrix_pureState (norm_deletionState (hne (Fin.last ℓ)) _)).posSemidef
      rw [QCircuit.evalChannel_decohClassical _ hdm, tensorBits_sum_left]
      simp_rw [tensorBits_smul_left, tensorBits_sum_right, tensorBits_smul_right,
        Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
      let e : ((Fin ℓ → Fin n → Bool) × (Fin n → Bool)) ≃ (Fin (ℓ + 1) → Fin n → Bool) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ : Fin (ℓ + 1) ↦ Fin n → Bool) p.1 p.2
          invFun := fun w ↦ (fun i ↦ w i.castSucc, w (Fin.last ℓ))
          left_inv := fun ⟨w₁, w₂⟩ ↦ by ext i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
          right_inv := fun w ↦ by
            funext j; refine Fin.lastCases ?_ ?_ j
            · simp [Fin.snoc_last]
            · intro i; simp [Fin.snoc_castSucc] }
      rw [← Fintype.sum_prod_type']
      conv_rhs => rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hprod :
          (∏ j : Fin ℓ, (QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
              (pureState (deletionState (ps j.castSucc).1 (ps j.castSucc).2 (b j.castSucc)))
              (p.1 j)) *
            (QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
              (pureState (deletionState (ps (Fin.last ℓ)).1 (ps (Fin.last ℓ)).2 (b (Fin.last ℓ))))
              p.2 =
          ∏ j : Fin (ℓ + 1), (QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
            (pureState (deletionState (ps j).1 (ps j).2 (b j))) (e p j) := by
        rw [Fin.prod_univ_castSucc]
        simp [e, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hprod]
      congr 1
      simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]

/-- Homomorphic evaluation correctness of compiled FHE with PVD (shared across OWF & OWSG). -/
theorem fhe_pvd_eval_correctness {pkLen skLen n ctLen evalCtLen : ℕ → ℕ}
    (hn_pos : ∀ k, 0 < n k) (E : PQFHE pkLen skLen n ctLen evalCtLen)
    (hE_eval : E.EvalCorrectness) :
    E.PVDEvalCorrectness := by
  intro ℓ C f hC b
  let validPair (k : ℕ) (ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool)) : Prop :=
    ∀ j, ps j ∈ distinctPairs (n k)
  let validW (k : ℕ) (ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool))
      (w : Fin ℓ → Fin (n k) → Bool) : Prop :=
    ∀ j, bitInnerProd (bitXor (ps j).1 (ps j).2) (w j) = b j
  have hex_good (k : ℕ) :
      ∃ p : (Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool)) × (Fin ℓ → Fin (n k) → Bool),
        validPair k p.1 ∧ validW k p.1 p.2 := by
    obtain ⟨x₀x₁, hmem⟩ := Finset.card_pos.mp (card_distinctPairs (hn_pos k)).1
    have hne : x₀x₁.1 ≠ x₀x₁.2 := mem_distinctPairs.mp hmem
    have hex_i : ∃ i : Fin (n k), x₀x₁.1 i ≠ x₀x₁.2 i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    refine ⟨(fun _ ↦ x₀x₁, fun j ↦ if b j then (fun i ↦ decide (i = i₀)) else bitZero (n k)),
      fun _ ↦ hmem, fun j ↦ ?_⟩
    cases hbj : b j
    · simp [hbj, bitInnerProd_eq_decide]
    · simp only [hbj, ↓reduceIte, bitInnerProd_eq_decide]
      have hsum : (∑ i : Fin (n k),
          if bitXor x₀x₁.1 x₀x₁.2 i && decide (i = i₀) then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [hsum]
      decide
  classical
  let goodSet (k : ℕ) :
      Finset ((Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool)) × (Fin ℓ → Fin (n k) → Bool)) :=
    Finset.univ.filter fun p ↦ validPair k p.1 ∧ validW k p.1 p.2
  have hgood_ne (k : ℕ) : (goodSet k).Nonempty := by
    obtain ⟨p, hp⟩ := hex_good k
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let err (k : ℕ)
      (p : (Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool)) × (Fin ℓ → Fin (n k) → Bool)) : ℝ :=
    1 - E.evalSuccessProb C k (fun j ↦ bitXor (p.1 j).1 (p.1 j).2) p.2 (f b)
  let best (k : ℕ) := Classical.choose (Finset.exists_max_image (goodSet k) (err k) (hgood_ne k))
  have hbest_mem (k : ℕ) : best k ∈ goodSet k :=
    (Classical.choose_spec (Finset.exists_max_image (goodSet k) (err k) (hgood_ne k))).1
  have hbest_max (k : ℕ) : ∀ p ∈ goodSet k, err k p ≤ err k (best k) :=
    (Classical.choose_spec (Finset.exists_max_image (goodSet k) (err k) (hgood_ne k))).2
  have hbest_f (k : ℕ) :
      f (fun j ↦ bitInnerProd (bitXor ((best k).1 j).1 ((best k).1 j).2) ((best k).2 j)) = f b := by
    congr 1; funext j; exact (Finset.mem_filter.mp (hbest_mem k)).2.2 j
  have hnegl_best : Negligible fun k ↦ Real.toNNReal (err k (best k)) := by
    have h := hE_eval C f hC (fun k j ↦ bitXor ((best k).1 j).1 ((best k).1 j).2)
      (fun k ↦ (best k).2)
    refine negligible_toNNReal_of_le h fun k ↦ le_of_eq ?_
    dsimp only [err]
    rw [hbest_f k]
  refine negligible_toNNReal_of_le hnegl_best fun k ↦ ?_
  have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
    Nat.cast_pos.mpr (card_distinctPairs (hn_pos k)).1
  have hhad_zero (x₀ x₁ : Fin (n k) → Bool) (hne : x₀ ≠ x₁) (bit : Bool)
      (w : Fin (n k) → Bool) (hw : bitInnerProd (bitXor x₀ x₁) w ≠ bit) :
      (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
        (pureState (deletionState x₀ x₁ bit)) w = 0 := by
    have htot := (QCircuit.hadamardCircuit (n k)).measureQuantum.sum_outcomeProb
      (isDensityMatrix_pureState (norm_deletionState hne bit))
    have hgood : ∑ u : Fin (n k) → Bool,
        (if bitInnerProd (bitXor x₀ x₁) u = bit then (1 : ℝ) else 0) *
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ bit)) u = 1 := by
      simpa [mul_comm] using hadamardMeasure_deletionState_sum_eq_one hne bit
    have hbad_sum : ∑ u : Fin (n k) → Bool,
        (if bitInnerProd (bitXor x₀ x₁) u ≠ bit then (1 : ℝ) else 0) *
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ bit)) u = 0 := by
      have hsplit : ∀ u : Fin (n k) → Bool,
          (if bitInnerProd (bitXor x₀ x₁) u = bit then (1 : ℝ) else 0) *
            (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
              (pureState (deletionState x₀ x₁ bit)) u +
          (if bitInnerProd (bitXor x₀ x₁) u ≠ bit then (1 : ℝ) else 0) *
            (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
              (pureState (deletionState x₀ x₁ bit)) u =
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ bit)) u := by
        intro u; by_cases hu : bitInnerProd (bitXor x₀ x₁) u = bit <;> simp [hu]
      have hadd := Finset.sum_add_distrib (s := Finset.univ)
        (f := fun u ↦ (if bitInnerProd (bitXor x₀ x₁) u = bit then (1 : ℝ) else 0) *
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ bit)) u)
        (g := fun u ↦ (if bitInnerProd (bitXor x₀ x₁) u ≠ bit then (1 : ℝ) else 0) *
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ bit)) u)
      simp_rw [hsplit] at hadd
      linarith
    have hnn : ∀ u ∈ Finset.univ, 0 ≤
        (if bitInnerProd (bitXor x₀ x₁) u ≠ bit then (1 : ℝ) else 0) *
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ bit)) u := fun u _ ↦
      mul_nonneg (by split_ifs <;> norm_num)
        ((QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb_nonneg
          (isDensityMatrix_pureState (norm_deletionState hne bit)).posSemidef u)
    have hw_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hbad_sum w (Finset.mem_univ w)
    simpa [hw] using hw_zero
  have hterm_expand (ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool))
      (hps : validPair k ps) :
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, E.base.genProb k pk sk *
        (E.evalDec.circuit k).outcomeProb
          (tensorBits (pureState (ket sk))
            (((E.pvEval C).circuit k).decohClassical.evalChannel
              (tensorBits (pureState (ket pk))
                (tensorList ℓ fun j ↦
                  tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                    (pureState (deletionState (ps j).1 (ps j).2 (b j)))))))
          (fun _ ↦ f b) =
        ∑ w : Fin ℓ → Fin (n k) → Bool,
          (∏ j : Fin ℓ,
            (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
              (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) *
            E.evalSuccessProb C k (fun j ↦ bitXor (ps j).1 (ps j).2) w (f b) := by
    have hne_ps (j : Fin ℓ) : (ps j).1 ≠ (ps j).2 := mem_distinctPairs.mp (hps j)
    have hstep (pk : Fin (pkLen k) → Bool) (sk : Fin (skLen k) → Bool) :
        (E.evalDec.circuit k).outcomeProb
            (tensorBits (pureState (ket sk))
              (((E.pvEval C).circuit k).decohClassical.evalChannel
                (tensorBits (pureState (ket pk))
                  (tensorList ℓ fun j ↦
                    tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                      (pureState (deletionState (ps j).1 (ps j).2 (b j)))))))
            (fun _ ↦ f b) =
          ∑ w : Fin ℓ → Fin (n k) → Bool,
            (∏ j : Fin ℓ,
              (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
                (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) *
            (E.evalDec.circuit k).outcomeProb
              (tensorBits (pureState (ket sk))
                (((E.eval C).circuit k).decohClassical.evalChannel
                  (tensorBits (pureState (ket pk))
                    (tensorList ℓ fun j ↦
                      tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                        (pureState (ket (w j)))))))
              (fun _ ↦ f b) := by
      have hdecoh_comp :
          (((E.pvEval C).circuit k).decohClassical.evalChannel
            (tensorBits (pureState (ket pk))
              (tensorList ℓ fun j ↦
                tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                  (pureState (deletionState (ps j).1 (ps j).2 (b j)))))) =
          (((E.eval C).circuit k).decohClassical.evalChannel
            (tensorBits (pureState (ket pk))
              (tensorList ℓ fun j ↦
                tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                  (((QCircuit.hadamardCircuit (n k)).measureQuantum.decohClassical).evalChannel
                    (pureState (deletionState (ps j).1 (ps j).2 (b j))))))) := by
        have hdm_in : IsDensityMatrix
            (tensorBits (pureState (ket pk))
              (tensorList ℓ fun j ↦
                tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                  (pureState (deletionState (ps j).1 (ps j).2 (b j))))) :=
          isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket pk))
            (isDensityMatrix_tensorList ℓ _ fun j ↦
              isDensityMatrix_tensorBits (E.base.isDensityMatrix_encMix k pk _)
                (isDensityMatrix_pureState (norm_deletionState (hne_ps j) _)))
        unfold PQFHE.pvEval
        simp only [QPTFamily.comp_circuit, QPTFamily.tensor_circuit, QPTFamily.id_circuit,
          QPTFamily.tensorIter_circuit, QPTFamily.decohClassical_circuit,
          QPTFamily.measureQuantum_circuit, QPTFamily.hadamardCircuit_circuit]
        rw [QCircuit.evalChannel_decohClassical _ hdm_in.posSemidef]
        have hprep_eq :
            (((QCircuit.id (pkLen k)).tensor
                (((QCircuit.id (ctLen k)).tensor
                  ((QCircuit.hadamardCircuit (n k)).measureQuantum.decohClassical)).tensorIter
                    ℓ)).evalChannel
              (tensorBits (pureState (ket pk))
                (tensorList ℓ fun j ↦
                  tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                    (pureState (deletionState (ps j).1 (ps j).2 (b j)))))) =
            tensorBits (pureState (ket pk))
              (tensorList ℓ fun j ↦
                tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                  (((QCircuit.hadamardCircuit (n k)).measureQuantum.decohClassical).evalChannel
                    (pureState (deletionState (ps j).1 (ps j).2 (b j))))) := by
          rw [QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_id,
            QCircuit.evalChannel_tensorIter]
          congr 1; congr 1; funext j
          rw [QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_id]
        have hdm_mid : (tensorBits (pureState (ket pk))
            (tensorList ℓ fun j ↦
              tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                (((QCircuit.hadamardCircuit (n k)).measureQuantum.decohClassical).evalChannel
                  (pureState (deletionState (ps j).1 (ps j).2 (b j)))))).PosSemidef := by
          rw [← hprep_eq]
          exact (QCircuit.isDensityMatrix_evalChannel _ hdm_in).posSemidef
        rw [QCircuit.evalChannel_decohClassical _ hdm_mid]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [QCircuit.outcomeProb_comp, hprep_eq]
      rw [hdecoh_comp, tensorList_hadamard_expand ℓ _ ps b hne_ps, tensorBits_sum_right]
      simp_rw [tensorBits_smul_right]
      rw [QCircuit.evalChannel_sum]
      simp_rw [QCircuit.evalChannel_smul, tensorBits_sum_right, tensorBits_smul_right]
      rw [QCircuit.outcomeProb_sum]
    simp_rw [hstep]
    unfold PQFHE.evalSuccessProb
    calc
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool,
          E.base.genProb k pk sk * ∑ w : Fin ℓ → Fin (n k) → Bool, _
        = ∑ pk : Fin (pkLen k) → Bool, ∑ w : Fin ℓ → Fin (n k) → Bool,
            ∑ sk : Fin (skLen k) → Bool, _ := by
          refine Finset.sum_congr rfl fun pk _ ↦ ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ w : Fin ℓ → Fin (n k) → Bool, ∑ pk : Fin (pkLen k) → Bool,
            ∑ sk : Fin (skLen k) → Bool, _ := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun pk _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sk _ ↦ ?_
          ring
  have hprod_sum (ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hps : validPair k ps) :
      ∑ w : Fin ℓ → Fin (n k) → Bool,
        (∏ j : Fin ℓ,
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    exact (QCircuit.hadamardCircuit (n k)).measureQuantum.sum_outcomeProb
      (isDensityMatrix_pureState (norm_deletionState (mem_distinctPairs.mp (hps j)) _))
  have hps_card :
      ∑ ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool),
        (if validPair k ps then (1 : ℝ) else 0) = ((distinctPairs (n k)).card : ℝ) ^ ℓ := by
    have hfilt : (Finset.univ.filter fun ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool) ↦
        validPair k ps) = Fintype.piFinset (fun _ : Fin ℓ ↦ distinctPairs (n k)) := by
      ext ps; simp [validPair]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt, Fintype.card_piFinset]
    simp
  have hrew :
      E.pvEvalSuccessProb C k b (f b) =
        ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
          ∑ ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool),
            (if validPair k ps then (1 : ℝ) else 0) *
              ∑ w : Fin ℓ → Fin (n k) → Bool,
                (∏ j : Fin ℓ,
                  (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
                    (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) *
                  E.evalSuccessProb C k (fun j ↦ bitXor (ps j).1 (ps j).2) w (f b) := by
    unfold PQFHE.pvEvalSuccessProb
    let T (pk : Fin (pkLen k) → Bool) (sk : Fin (skLen k) → Bool)
        (ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      (E.evalDec.circuit k).outcomeProb
        (tensorBits (pureState (ket sk))
          (((E.pvEval C).circuit k).decohClassical.evalChannel
            (tensorBits (pureState (ket pk))
              (tensorList ℓ fun j ↦
                tensorBits (E.base.encMix k pk (bitXor (ps j).1 (ps j).2))
                  (pureState (deletionState (ps j).1 (ps j).2 (b j)))))))
        (fun _ ↦ f b)
    have hcomm :
        ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool,
            E.base.genProb k pk sk * (((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
              ∑ ps, (if validPair k ps then (1 : ℝ) else 0) * T pk sk ps) =
          ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
            ∑ ps, (if validPair k ps then (1 : ℝ) else 0) *
              ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool,
                E.base.genProb k pk sk * T pk sk ps := by
      calc
        ∑ pk, ∑ sk, E.base.genProb k pk sk *
            (((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
              ∑ ps, (if validPair k ps then (1 : ℝ) else 0) * T pk sk ps)
          = ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
              ∑ pk, ∑ sk, ∑ ps,
                (if validPair k ps then (1 : ℝ) else 0) *
                  (E.base.genProb k pk sk * T pk sk ps) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun pk _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun sk _ ↦ ?_
            rw [← mul_assoc, mul_comm (E.base.genProb k pk sk), mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun ps _ ↦ by ring
        _ = ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
              ∑ pk, ∑ ps, ∑ sk,
                (if validPair k ps then (1 : ℝ) else 0) *
                  (E.base.genProb k pk sk * T pk sk ps) := by
            congr 1
            refine Finset.sum_congr rfl fun pk _ ↦ Finset.sum_comm
        _ = ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
              ∑ ps, ∑ pk, ∑ sk,
                (if validPair k ps then (1 : ℝ) else 0) *
                  (E.base.genProb k pk sk * T pk sk ps) := by
            congr 1
            exact Finset.sum_comm
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun ps _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun pk _ ↦ ?_
            rw [Finset.mul_sum]
    rw [hcomm]
    congr 1
    refine Finset.sum_congr rfl fun ps _ ↦ ?_
    by_cases hps : validPair k ps
    · rw [ite_eq_left hps, one_mul, one_mul, hterm_expand ps hps]
    · rw [ite_eq_right hps, zero_mul, zero_mul]
  rw [hrew]
  have h1_sub :
      1 - ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
          ∑ ps, (if validPair k ps then (1 : ℝ) else 0) *
            ∑ w, (∏ j, (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
              (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) *
              E.evalSuccessProb C k (fun j ↦ bitXor (ps j).1 (ps j).2) w (f b) =
        ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
          ∑ ps, (if validPair k ps then (1 : ℝ) else 0) *
            ∑ w, (∏ j, (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
              (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) *
              err k (ps, w) := by
    have hnorm :
        ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
          ∑ ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool),
            (if validPair k ps then (1 : ℝ) else 0) *
              ∑ w : Fin ℓ → Fin (n k) → Bool,
                (∏ j : Fin ℓ,
                  (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
                    (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) = 1 := by
      have hs :
          ∑ ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool),
            (if validPair k ps then (1 : ℝ) else 0) *
              ∑ w : Fin ℓ → Fin (n k) → Bool,
                (∏ j : Fin ℓ,
                  (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
                    (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) =
          ((distinctPairs (n k)).card : ℝ) ^ ℓ := by
        rw [← hps_card]
        refine Finset.sum_congr rfl fun ps _ ↦ ?_
        by_cases hps : validPair k ps
        · rw [ite_eq_left hps, one_mul, hprod_sum ps hps]
        · rw [ite_eq_right hps, zero_mul]
      rw [hs, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_pow]
    conv_lhs => arg 1; rw [← hnorm]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ps _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [err]; ring
  rw [h1_sub]
  have hle_ps (ps : Fin ℓ → (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
      (if validPair k ps then (1 : ℝ) else 0) *
          ∑ w, (∏ j, (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) *
            err k (ps, w) ≤
        (if validPair k ps then (1 : ℝ) else 0) * err k (best k) := by
    by_cases hps : validPair k ps
    · rw [ite_eq_left hps, one_mul, one_mul]
      have hterm_le (w : Fin ℓ → Fin (n k) → Bool) :
          (∏ j, (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) * err k (ps, w) ≤
          (∏ j, (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) * err k (best k) := by
        by_cases hw : validW k ps w
        · refine mul_le_mul_of_nonneg_left
            (hbest_max k (ps, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps, hw⟩)) ?_
          exact Finset.prod_nonneg fun j _ ↦
            (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb_nonneg
              (isDensityMatrix_pureState
                (norm_deletionState (mem_distinctPairs.mp (hps j)) _)).posSemidef _
        · have hex : ∃ j, bitInnerProd (bitXor (ps j).1 (ps j).2) (w j) ≠ b j := by
            by_contra hall; push Not at hall; exact hw hall
          obtain ⟨j₀, hj₀⟩ := hex
          have hp0 : ∏ j, (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
              (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀)
              (hhad_zero _ _ (mem_distinctPairs.mp (hps j₀)) _ _ hj₀)
          rw [hp0, zero_mul, zero_mul]
      calc
        ∑ w : Fin ℓ → Fin (n k) → Bool, _ ≤
            ∑ w : Fin ℓ → Fin (n k) → Bool,
              (∏ j, (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
                (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) * err k (best k) :=
          Finset.sum_le_sum fun w _ ↦ hterm_le w
        _ = (∑ w : Fin ℓ → Fin (n k) → Bool,
              ∏ j, (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
                (pureState (deletionState (ps j).1 (ps j).2 (b j))) (w j)) * err k (best k) := by
          rw [← Finset.sum_mul]
        _ = err k (best k) := by rw [hprod_sum ps hps, one_mul]
    · rw [ite_eq_right hps, zero_mul, zero_mul]
  calc
    ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ * ∑ ps, _
      ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
          ∑ ps, (if validPair k ps then (1 : ℝ) else 0) * err k (best k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ps _ ↦ hle_ps ps) (by positivity)
    _ = ((distinctPairs (n k)).card : ℝ)⁻¹ ^ ℓ *
          (((distinctPairs (n k)).card : ℝ) ^ ℓ * err k (best k)) := by
        rw [← Finset.sum_mul, hps_card]
    _ = err k (best k) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_pow, one_mul]

/-- OWF-based FHE with PVD (`main.tex:1063`). -/
noncomputable def fhePVDFromOWF {pkLen skLen n m ctLen evalCtLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (E : PQFHE pkLen skLen n ctLen evalCtLen) :
    PKEWithPVD pkLen skLen (fun k ↦ m k + m k) (fun k ↦ ctLen k + n k) n :=
  pkePVDFromOWF F E.base

/-- OWSG-based FHE with PVD (`main.tex:1165`). -/
noncomputable def fhePVDFromOWSG {pkLen skLen n m ctLen evalCtLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (E : PQFHE pkLen skLen n ctLen evalCtLen) :
    PKEWithPVD pkLen skLen (fun k ↦ m k + m k) (fun k ↦ ctLen k + n k) n :=
  pkePVDFromOWSG G E.base

/-- OWF-based FHE with PVD theorem (`main.tex:1063`). -/
theorem thm_fhe_pvd_owf {pkLen skLen n m ctLen evalCtLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (E : PQFHE pkLen skLen n ctLen evalCtLen)
    (hE_corr : E.base.Correctness) (hE_eval : E.EvalCorrectness) (hE_sem : E.base.SemanticSecure) :
    CorrectnessOfDecryption (fhePVDFromOWF F E) ∧
      E.PVDEvalCorrectness ∧
      CorrectnessOfDeletion (fhePVDFromOWF F E) ∧
      CertifiedDeletionSecurity (fhePVDFromOWF F E) :=
  let h := thm_pke_security F E.base hE_corr hE_sem
  ⟨h.1, fhe_pvd_eval_correctness F.n_pos E hE_eval, h.2.1, h.2.2⟩

/-- OWSG-based FHE with PVD theorem (`main.tex:1165`). -/
theorem thm_fhe_pvd_owsg {pkLen skLen n m ctLen evalCtLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (E : PQFHE pkLen skLen n ctLen evalCtLen)
    (hE_corr : E.base.Correctness) (hE_eval : E.EvalCorrectness) (hE_sem : E.base.SemanticSecure) :
    CorrectnessOfDecryption (fhePVDFromOWSG G E) ∧
      E.PVDEvalCorrectness ∧
      CorrectnessOfDeletion (fhePVDFromOWSG G E) ∧
      CertifiedDeletionSecurity (fhePVDFromOWSG G E) :=
  let h := thm_pke_owsg_security G E.base hE_corr hE_sem
  ⟨h.1, fhe_pvd_eval_correctness G.n_pos E hE_eval, h.2.1, h.2.2⟩

/-! ### 4. Witness Encryption with PVD (`main.tex:1063, 1166`) -/

/-- A post-quantum witness encryption scheme `(Enc, Dec)` for an NP relation `rel`. -/
structure PQWitnessEncryption (instLen witLen msgLen ctLen : ℕ → ℕ) where
  /-- Polynomial bound on instance bitlength. -/
  poly_inst : PolynomiallyBounded instLen
  /-- Polynomial bound on witness bitlength. -/
  poly_wit : PolynomiallyBounded witLen
  /-- Polynomial bound on plaintext bitlength. -/
  poly_msg : PolynomiallyBounded msgLen
  /-- Polynomial bound on ciphertext bitlength. -/
  poly_ct : PolynomiallyBounded ctLen
  /-- Underlying NP relation `R_k(x, w)`. -/
  rel : ∀ k, (Fin (instLen k) → Bool) → (Fin (witLen k) → Bool) → Prop
  /-- `WE.Enc(x, z) → ct`. -/
  enc : QPTFamily (fun k ↦ instLen k + msgLen k) ctLen (fun _ ↦ 0)
  /-- `WE.Dec(x, w, ct) → z`. -/
  dec : QPTFamily (fun k ↦ (instLen k + witLen k) + ctLen k) msgLen (fun _ ↦ 0)

namespace PQWitnessEncryption

/-- Induced `PQPKE` for witness encryption at fixed instance `x` and witness `w` (`pkLen = 0`,
`sk = w`, `Enc'(z) = WE.Enc(x, z)`, `Dec'(w, ct) = WE.Dec(x, w, ct)`). -/
noncomputable def toPQPKE {instLen witLen msgLen ctLen : ℕ → ℕ}
    (W : PQWitnessEncryption instLen witLen msgLen ctLen)
    (x : ∀ k, Fin (instLen k) → Bool) (w : ∀ k, Fin (witLen k) → Bool) :
    PQPKE (fun _ ↦ 0) witLen msgLen ctLen where
  poly_pk := PolynomiallyBounded.const 0
  poly_sk := W.poly_wit
  poly_msg := W.poly_msg
  poly_ct := W.poly_ct
  gen := ((QPTFamily.constPrep W.poly_wit w).relabelOutQ
    (fun k ↦ finCongr (Nat.zero_add (witLen k)))).measureQuantum
  enc := (((QPTFamily.constPrep W.poly_inst x).tensor (QPTFamily.id W.poly_msg)).relabelIn
    (fun k ↦ finCongr (Nat.zero_add (msgLen k)).symm)).comp W.enc
    |>.relabelIn (fun k ↦ finCongr (Nat.zero_add (msgLen k)))
  dec :=
    let prependX : QPTFamily (fun k ↦ witLen k + ctLen k) (fun _ ↦ 0)
        (fun k ↦ (instLen k + witLen k) + ctLen k) :=
      ((((QPTFamily.constPrep W.poly_inst x).tensor (QPTFamily.id W.poly_wit)).relabelIn
          (fun k ↦ finCongr (Nat.zero_add (witLen k)).symm)).tensor
        (QPTFamily.id W.poly_ct))
    prependX.comp W.dec

/-- Witness-encryption decryption correctness: for every `(x, w)` with `R(x, w)`, decrypting
`WE.Enc(x, z)` with `w` recovers `z` with probability `1 - negl(λ)`. -/
@[expose]
def Correctness {instLen witLen msgLen ctLen : ℕ → ℕ}
    (W : PQWitnessEncryption instLen witLen msgLen ctLen) : Prop :=
  ∀ (x : ∀ k, Fin (instLen k) → Bool) (w : ∀ k, Fin (witLen k) → Bool)
    (_hrel : ∀ k, W.rel k (x k) (w k)),
    (W.toPQPKE x w).Correctness

/-- Witness-encryption soundness (semantic security): for every false instance `x`
(`∀ k w, ¬R x w`), `WE.Enc(x, z₀)` and `WE.Enc(x, z₁)` are computationally indistinguishable. -/
@[expose]
def SemanticSecure {instLen witLen msgLen ctLen : ℕ → ℕ}
    (W : PQWitnessEncryption instLen witLen msgLen ctLen) : Prop :=
  ∀ (x : ∀ k, Fin (instLen k) → Bool) (_hfalse : ∀ k w, ¬W.rel k (x k) w)
    (w : ∀ k, Fin (witLen k) → Bool),
    (W.toPQPKE x w).SemanticSecure

end PQWitnessEncryption

/-- OWF-based Witness Encryption with PVD (`main.tex:1063`). -/
noncomputable def wePVDFromOWF {instLen witLen n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (W : PQWitnessEncryption instLen witLen n ctLen)
    (x : ∀ k, Fin (instLen k) → Bool) (w : ∀ k, Fin (witLen k) → Bool) :
    PKEWithPVD (fun _ ↦ 0) witLen (fun k ↦ m k + m k) (fun k ↦ ctLen k + n k) n :=
  pkePVDFromOWF F (W.toPQPKE x w)

/-- OWSG-based Witness Encryption with PVD (`main.tex:1166`). -/
noncomputable def wePVDFromOWSG {instLen witLen n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (W : PQWitnessEncryption instLen witLen n ctLen)
    (x : ∀ k, Fin (instLen k) → Bool) (w : ∀ k, Fin (witLen k) → Bool) :
    PKEWithPVD (fun _ ↦ 0) witLen (fun k ↦ m k + m k) (fun k ↦ ctLen k + n k) n :=
  pkePVDFromOWSG G (W.toPQPKE x w)

/-- OWF-based Witness Encryption with PVD theorem (`main.tex:1063`). -/
theorem thm_we_pvd_owf {instLen witLen n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (W : PQWitnessEncryption instLen witLen n ctLen)
    (hW_corr : W.Correctness) (hW_sem : W.SemanticSecure)
    (x : ∀ k, Fin (instLen k) → Bool) (w : ∀ k, Fin (witLen k) → Bool) :
    ((∀ k, W.rel k (x k) (w k)) → CorrectnessOfDecryption (wePVDFromOWF F W x w)) ∧
    CorrectnessOfDeletion (wePVDFromOWF F W x w) ∧
    ((∀ k w', ¬W.rel k (x k) w') → CertifiedDeletionSecurity (wePVDFromOWF F W x w)) :=
  ⟨fun hrel ↦ pke_pvd_owf_correctness_of_decryption F _ (hW_corr x w hrel),
   pke_pvd_owf_correctness_of_deletion F _,
   fun hfalse ↦
     ⟨pke_pvd_owf_semantic_security F _ (hW_sem x hfalse w),
      pke_pvd_owf_everlasting_deletion F _ (hW_sem x hfalse w)⟩⟩

/-- OWSG-based Witness Encryption with PVD theorem (`main.tex:1166`). -/
theorem thm_we_pvd_owsg {instLen witLen n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (W : PQWitnessEncryption instLen witLen n ctLen)
    (hW_corr : W.Correctness) (hW_sem : W.SemanticSecure)
    (x : ∀ k, Fin (instLen k) → Bool) (w : ∀ k, Fin (witLen k) → Bool) :
    ((∀ k, W.rel k (x k) (w k)) → CorrectnessOfDecryption (wePVDFromOWSG G W x w)) ∧
    CorrectnessOfDeletion (wePVDFromOWSG G W x w) ∧
    ((∀ k w', ¬W.rel k (x k) w') → CertifiedDeletionSecurity (wePVDFromOWSG G W x w)) :=
  ⟨fun hrel ↦ pke_pvd_owsg_correctness_of_decryption G _ (hW_corr x w hrel),
   pke_pvd_owsg_correctness_of_deletion G _,
   fun hfalse ↦
     ⟨pke_pvd_owsg_semantic_security G _ (hW_sem x hfalse w),
      pke_pvd_owsg_everlasting_deletion G _ (hW_sem x hfalse w)⟩⟩

/-! ### 5. Timed-Release Encryption with PVD (`main.tex:1063, 1166`) -/

/-- A post-quantum timed-release encryption scheme `(Enc, Dec)`: encryption `enc` is a fast
`QPTFamily`, while decryption `dec k : QCircuit (ctLen k) (msgLen k) 0` is an arbitrary
(e.g. `T(λ)`-time, possibly super-polynomial) puzzle-solving circuit, ensuring `Correctness` and
`SemanticSecure` against QPT adversaries are jointly consistent. -/
structure PQTimedReleaseEncryption (msgLen ctLen : ℕ → ℕ) where
  /-- Polynomial bound on message length. -/
  poly_msg : PolynomiallyBounded msgLen
  /-- Polynomial bound on ciphertext length. -/
  poly_ct : PolynomiallyBounded ctLen
  /-- Fast `TRE.Enc(1^λ, z) → ct`. -/
  enc : QPTFamily msgLen ctLen (fun _ ↦ 0)
  /-- `T(λ)`-time puzzle-solving decryption `TRE.Dec(ct) → z`. -/
  dec : ∀ k, QCircuit (ctLen k) (msgLen k) 0

namespace PQTimedReleaseEncryption

/-- Ciphertext mixture `TRE.Enc(1^k, z)`. -/
@[expose]
noncomputable def encMix {msgLen ctLen : ℕ → ℕ}
    (T : PQTimedReleaseEncryption msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool) :
    Matrix (Fin (ctLen k) → Bool) (Fin (ctLen k) → Bool) ℂ :=
  (T.enc.circuit k).decohClassical.evalChannel (pureState (ket z))

/-- Decryption success probability of `T.dec k` on `TRE.Enc(1^k, z)`. -/
@[expose]
noncomputable def decSuccessProb {msgLen ctLen : ℕ → ℕ}
    (T : PQTimedReleaseEncryption msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool) : ℝ :=
  (T.dec k).outcomeProb (T.encMix k z) z

/-- Decryption correctness of a timed-release encryption scheme. -/
@[expose]
def Correctness {msgLen ctLen : ℕ → ℕ} (T : PQTimedReleaseEncryption msgLen ctLen) : Prop :=
  ∀ (z : ∀ k, Fin (msgLen k) → Bool),
    Negligible fun k ↦ Real.toNNReal (1 - T.decSuccessProb k (z k))

/-- Induced `PQPKE` representation of `(Enc)` with `pkLen = skLen = 0` (used for the QPT
encryption, deletion, semantic security, and everlasting deletion games). -/
noncomputable def toPQPKE {msgLen ctLen : ℕ → ℕ}
    (T : PQTimedReleaseEncryption msgLen ctLen) :
    PQPKE (fun _ ↦ 0) (fun _ ↦ 0) msgLen ctLen where
  poly_pk := PolynomiallyBounded.const 0
  poly_sk := PolynomiallyBounded.const 0
  poly_msg := T.poly_msg
  poly_ct := T.poly_ct
  gen := (QPTFamily.id (PolynomiallyBounded.const 0)).measureQuantum
  enc := T.enc.relabelIn (fun k ↦ finCongr (Nat.zero_add (msgLen k)))
  dec := ((QPTFamily.id ((PolynomiallyBounded.const 0).add T.poly_ct)).dropQuantum.comp
    (QPTFamily.constPrep T.poly_msg (fun k ↦ bitZero (msgLen k)))).measureQuantum

/-- Semantic security of `T` against all QPT adversaries (`poly(λ) ≪ T(λ)`). -/
@[expose]
def SemanticSecure {msgLen ctLen : ℕ → ℕ} (T : PQTimedReleaseEncryption msgLen ctLen) : Prop :=
  T.toPQPKE.SemanticSecure

/-- `T(λ)`-time Hadamard-basis decryption success probability of PVD-compiled TRE on bit `b`. -/
@[expose]
noncomputable def pvDecSuccessProb {msgLen ctLen : ℕ → ℕ}
    (T : PQTimedReleaseEncryption msgLen ctLen) (k : ℕ) (b : Bool) : ℝ :=
  ((distinctPairs (msgLen k)).card : ℝ)⁻¹ *
    ∑ p ∈ distinctPairs (msgLen k),
      (pvdDecSingle (T.dec k)).outcomeProb
        (tensorBits (T.encMix k (bitXor p.1 p.2)) (pureState (deletionState p.1 p.2 b)))
        (fun _ ↦ b)

/-- Timed-release decryption correctness of PVD-compiled TRE (`main.tex:1063, 1166`). -/
@[expose]
def PVDDecryptionCorrectness {msgLen ctLen : ℕ → ℕ}
    (T : PQTimedReleaseEncryption msgLen ctLen) : Prop :=
  ∀ b : Bool, Negligible fun k ↦ Real.toNNReal (1 - T.pvDecSuccessProb k b)

end PQTimedReleaseEncryption

/-- OWF-based Timed-Release Encryption with PVD (`main.tex:1063`). -/
noncomputable def trePVDFromOWF {n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (T : PQTimedReleaseEncryption n ctLen) :
    PKEWithPVD (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k + m k) (fun k ↦ ctLen k + n k) n :=
  pkePVDFromOWF F T.toPQPKE

/-- OWSG-based Timed-Release Encryption with PVD (`main.tex:1166`). -/
noncomputable def trePVDFromOWSG {n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (T : PQTimedReleaseEncryption n ctLen) :
    PKEWithPVD (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k + m k) (fun k ↦ ctLen k + n k) n :=
  pkePVDFromOWSG G T.toPQPKE

/-- Decryption correctness of PVD-compiled Timed-Release Encryption (shared across OWF & OWSG). -/
theorem tre_pvd_decryption_correctness {n ctLen : ℕ → ℕ}
    (hn_pos : ∀ k, 0 < n k) (T : PQTimedReleaseEncryption n ctLen) (hT_corr : T.Correctness) :
    T.PVDDecryptionCorrectness := by
  intro b
  have hne (k : ℕ) : (distinctPairs (n k)).Nonempty :=
    Finset.card_pos.mp (card_distinctPairs (hn_pos k)).1
  let err (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
    1 - T.decSuccessProb k (bitXor p.1 p.2)
  let best (k : ℕ) :=
    Classical.choose (Finset.exists_max_image (distinctPairs (n k)) (err k) (hne k))
  have hbest_max (k : ℕ) : ∀ p ∈ distinctPairs (n k), err k p ≤ err k (best k) :=
    (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (err k) (hne k))).2
  refine negligible_toNNReal_of_le (hT_corr fun k ↦ bitXor (best k).1 (best k).2) fun k ↦ ?_
  have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
    Nat.cast_pos.mpr (card_distinctPairs (hn_pos k)).1
  have hge :
      ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k), T.decSuccessProb k (bitXor p.1 p.2) ≤
        T.pvDecSuccessProb k b := by
    unfold PQTimedReleaseEncryption.pvDecSuccessProb PQTimedReleaseEncryption.decSuccessProb
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by positivity)
    exact outcomeProb_pvdDecSingle_ge (T.dec k)
      (QCircuit.isDensityMatrix_evalChannel _ (isDensityMatrix_pureState (norm_ket _)))
      (mem_distinctPairs.mp hp) b
  have h1 :
      1 - ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k), T.decSuccessProb k (bitXor p.1 p.2) =
        ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), err k p := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
      inv_mul_cancel₀ (ne_of_gt hcard_pos)]
  calc
    1 - T.pvDecSuccessProb k b
      ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), err k p := by linarith
    _ ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ _p ∈ distinctPairs (n k), err k (best k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hbest_max k)) (by positivity)
    _ = err k (best k) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos),
          one_mul]

/-- OWF-based Timed-Release Encryption with PVD theorem (`main.tex:1063`). -/
theorem thm_tre_pvd_owf {n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (T : PQTimedReleaseEncryption n ctLen)
    (hT_corr : T.Correctness) (hT_sem : T.SemanticSecure) :
    T.PVDDecryptionCorrectness ∧
      CorrectnessOfDeletion (trePVDFromOWF F T) ∧
      CertifiedDeletionSecurity (trePVDFromOWF F T) :=
  ⟨tre_pvd_decryption_correctness F.n_pos T hT_corr,
   pke_pvd_owf_correctness_of_deletion F T.toPQPKE,
   ⟨pke_pvd_owf_semantic_security F T.toPQPKE hT_sem,
    pke_pvd_owf_everlasting_deletion F T.toPQPKE hT_sem⟩⟩

/-- OWSG-based Timed-Release Encryption with PVD theorem (`main.tex:1166`). -/
theorem thm_tre_pvd_owsg {n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (T : PQTimedReleaseEncryption n ctLen)
    (hT_corr : T.Correctness) (hT_sem : T.SemanticSecure) :
    T.PVDDecryptionCorrectness ∧
      CorrectnessOfDeletion (trePVDFromOWSG G T) ∧
      CertifiedDeletionSecurity (trePVDFromOWSG G T) :=
  ⟨tre_pvd_decryption_correctness G.n_pos T hT_corr,
   pke_pvd_owsg_correctness_of_deletion G T.toPQPKE,
   ⟨pke_pvd_owsg_semantic_security G T.toPQPKE hT_sem,
    pke_pvd_owsg_everlasting_deletion G T.toPQPKE hT_sem⟩⟩

/-! ### 6. Headline Generic Compiler Theorems (`main.tex:1062–1066, 1161–1167`) -/

/-- **Section 4 Remark (`main.tex:1062–1066`)**: Assuming a post-quantum one-way function `F`, the
generic compiler yields `X` with publicly-verifiable everlasting certified deletion (`PVD`) for
`X ∈ {PKE, Commitment, ABE, FHE, Witness Encryption, Timed-Release Encryption}`. -/
theorem remark_generic_pvd_compiler_from_owf {n m : ℕ → ℕ} (F : QOneWayFunction n m) :
    (∀ {pkLen skLen ctLen : ℕ → ℕ} (P : PQPKE pkLen skLen n ctLen),
      P.Correctness → P.SemanticSecure →
      CorrectnessOfDecryption (pkePVDFromOWF F P) ∧
        CorrectnessOfDeletion (pkePVDFromOWF F P) ∧
        CertifiedDeletionSecurity (pkePVDFromOWF F P)) ∧
    (∀ {crsLen comLen openLen : ℕ → ℕ} (C : PQCommitment crsLen n comLen openLen),
      C.Correctness → C.StatisticallyBinding → C.Hiding →
      C.PVDOpeningCorrectness ∧
        CorrectnessOfDeletion (commitPVDFromOWF F C) ∧
        C.PVDStatisticalSumBinding ∧
        CertifiedDeletionSecurity (commitPVDFromOWF F C)) ∧
    (∀ {mpkLen mskLen attrLen polLen skLen ctLen q : ℕ → ℕ}
      (A : PQABE mpkLen mskLen attrLen polLen skLen n ctLen)
      (attr : ∀ k, Fin (attrLen k) → Bool) (fDec : ∀ k, Fin (polLen k) → Bool)
      (hq : PolynomiallyBounded q) (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)),
      A.Correctness → A.SelectiveSemanticSecure →
      ((∀ k, A.sat k (fDec k) (attr k) = true) →
        CorrectnessOfDecryption (abePVDFromOWF F A attr fDec hq Q)) ∧
      CorrectnessOfDeletion (abePVDFromOWF F A attr fDec hq Q) ∧
      ((∀ k i, A.sat k (Q k i) (attr k) = false) →
        CertifiedDeletionSecurity (abePVDFromOWF F A attr fDec hq Q))) ∧
    (∀ {pkLen skLen ctLen evalCtLen : ℕ → ℕ} (E : PQFHE pkLen skLen n ctLen evalCtLen),
      E.base.Correctness → E.EvalCorrectness → E.base.SemanticSecure →
      CorrectnessOfDecryption (fhePVDFromOWF F E) ∧
        E.PVDEvalCorrectness ∧
        CorrectnessOfDeletion (fhePVDFromOWF F E) ∧
        CertifiedDeletionSecurity (fhePVDFromOWF F E)) ∧
    (∀ {instLen witLen ctLen : ℕ → ℕ} (W : PQWitnessEncryption instLen witLen n ctLen)
      (x : ∀ k, Fin (instLen k) → Bool) (w : ∀ k, Fin (witLen k) → Bool),
      W.Correctness → W.SemanticSecure →
      ((∀ k, W.rel k (x k) (w k)) → CorrectnessOfDecryption (wePVDFromOWF F W x w)) ∧
      CorrectnessOfDeletion (wePVDFromOWF F W x w) ∧
      ((∀ k w', ¬W.rel k (x k) w') → CertifiedDeletionSecurity (wePVDFromOWF F W x w))) ∧
    (∀ {ctLen : ℕ → ℕ} (T : PQTimedReleaseEncryption n ctLen),
      T.Correctness → T.SemanticSecure →
      T.PVDDecryptionCorrectness ∧
        CorrectnessOfDeletion (trePVDFromOWF F T) ∧
        CertifiedDeletionSecurity (trePVDFromOWF F T)) :=
  ⟨fun P h1 h2 ↦ thm_pke_security F P h1 h2,
   fun C h1 h2 h3 ↦ thm_commitment_pvd_owf F C h1 h2 h3,
   fun A attr fDec hq Q h1 h2 ↦ thm_abe_pvd_owf F A h1 h2 attr fDec hq Q,
   fun E h1 h2 h3 ↦ thm_fhe_pvd_owf F E h1 h2 h3,
   fun W x w h1 h2 ↦ thm_we_pvd_owf F W h1 h2 x w,
   fun T h1 h2 ↦ thm_tre_pvd_owf F T h1 h2⟩

/-- **Final Theorem (`main.tex:1161–1167`)**: Assuming a post-quantum one-way state generator `G`,
there exists a generic compiler adding publicly-verifiable everlasting certified deletion (`PVD`)
to any post-quantum PKE, commitment, ABE, FHE, witness encryption, or timed-release encryption
scheme. -/
theorem thm_generic_pvd_compiler_from_owsg {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) :
    (∀ {pkLen skLen ctLen : ℕ → ℕ} (P : PQPKE pkLen skLen n ctLen),
      P.Correctness → P.SemanticSecure →
      CorrectnessOfDecryption (pkePVDFromOWSG G P) ∧
        CorrectnessOfDeletion (pkePVDFromOWSG G P) ∧
        CertifiedDeletionSecurity (pkePVDFromOWSG G P)) ∧
    (∀ {crsLen comLen openLen : ℕ → ℕ} (C : PQCommitment crsLen n comLen openLen),
      C.Correctness → C.StatisticallyBinding → C.Hiding →
      C.PVDOpeningCorrectness ∧
        CorrectnessOfDeletion (commitPVDFromOWSG G C) ∧
        C.PVDStatisticalSumBinding ∧
        CertifiedDeletionSecurity (commitPVDFromOWSG G C)) ∧
    (∀ {mpkLen mskLen attrLen polLen skLen ctLen q : ℕ → ℕ}
      (A : PQABE mpkLen mskLen attrLen polLen skLen n ctLen)
      (attr : ∀ k, Fin (attrLen k) → Bool) (fDec : ∀ k, Fin (polLen k) → Bool)
      (hq : PolynomiallyBounded q) (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)),
      A.Correctness → A.SelectiveSemanticSecure →
      ((∀ k, A.sat k (fDec k) (attr k) = true) →
        CorrectnessOfDecryption (abePVDFromOWSG G A attr fDec hq Q)) ∧
      CorrectnessOfDeletion (abePVDFromOWSG G A attr fDec hq Q) ∧
      ((∀ k i, A.sat k (Q k i) (attr k) = false) →
        CertifiedDeletionSecurity (abePVDFromOWSG G A attr fDec hq Q))) ∧
    (∀ {pkLen skLen ctLen evalCtLen : ℕ → ℕ} (E : PQFHE pkLen skLen n ctLen evalCtLen),
      E.base.Correctness → E.EvalCorrectness → E.base.SemanticSecure →
      CorrectnessOfDecryption (fhePVDFromOWSG G E) ∧
        E.PVDEvalCorrectness ∧
        CorrectnessOfDeletion (fhePVDFromOWSG G E) ∧
        CertifiedDeletionSecurity (fhePVDFromOWSG G E)) ∧
    (∀ {instLen witLen ctLen : ℕ → ℕ} (W : PQWitnessEncryption instLen witLen n ctLen)
      (x : ∀ k, Fin (instLen k) → Bool) (w : ∀ k, Fin (witLen k) → Bool),
      W.Correctness → W.SemanticSecure →
      ((∀ k, W.rel k (x k) (w k)) → CorrectnessOfDecryption (wePVDFromOWSG G W x w)) ∧
      CorrectnessOfDeletion (wePVDFromOWSG G W x w) ∧
      ((∀ k w', ¬W.rel k (x k) w') → CertifiedDeletionSecurity (wePVDFromOWSG G W x w))) ∧
    (∀ {ctLen : ℕ → ℕ} (T : PQTimedReleaseEncryption n ctLen),
      T.Correctness → T.SemanticSecure →
      T.PVDDecryptionCorrectness ∧
        CorrectnessOfDeletion (trePVDFromOWSG G T) ∧
        CertifiedDeletionSecurity (trePVDFromOWSG G T)) :=
  ⟨fun P h1 h2 ↦ thm_pke_owsg_security G P h1 h2,
   fun C h1 h2 h3 ↦ thm_commitment_pvd_owsg G C h1 h2 h3,
   fun A attr fDec hq Q h1 h2 ↦ thm_abe_pvd_owsg G A h1 h2 attr fDec hq Q,
   fun E h1 h2 h3 ↦ thm_fhe_pvd_owsg G E h1 h2 h3,
   fun W x w h1 h2 ↦ thm_we_pvd_owsg G W h1 h2 x w,
   fun T h1 h2 ↦ thm_tre_pvd_owsg G T h1 h2⟩

end Papers.arxiv_2304_09846
