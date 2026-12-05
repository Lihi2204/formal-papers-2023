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

public import Papers.arxiv_2304_09846.MainTheorem
public import Papers.arxiv_2304_09846.PVDSyntax
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public-Key Encryption with Publicly-Verifiable Deletion from One-Way Functions

This module formalizes Construction 1 (`const:PKE-PVD-OWF`, `main.tex:1039-1048`) and Theorem
`thm:PKE-security` (`main.tex:1050-1060`) of Bartusek–Khurana–Malavolta–Poremba–Walter
(`arXiv:2304.09846`), building on the unified PVD syntax and PKE interface in `PVDSyntax.lean`
and the main OWF deletion theorem in `MainTheorem.lean`.

## Main definitions

* `Papers.arxiv_2304_09846.pkePVDFromOWF`: PKE with PVD from PKE and OWF (`const:PKE-PVD-OWF`).
* `Papers.arxiv_2304_09846.pkeOWFOp`: four-argument `OWFQuantumOp` induced by a PKE scheme.

## Main results

* `Papers.arxiv_2304_09846.pke_pvd_owf_correctness_of_decryption`: decryption correctness of
  `const:PKE-PVD-OWF`.
* `Papers.arxiv_2304_09846.pke_pvd_owf_correctness_of_deletion`: exact deletion correctness of
  `const:PKE-PVD-OWF`.
* `Papers.arxiv_2304_09846.pke_pvd_owf_semantic_security`: semantic security via IND-CPA,
  `dsReverse_prob_ge`, and OWF security.
* `Papers.arxiv_2304_09846.pke_pvd_owf_everlasting_deletion`: everlasting certified deletion via
  `main_theorem_onBasis`.
* `Papers.arxiv_2304_09846.thm_pke_security`: full Section 4 security theorem
  (`thm:PKE-security`).
* `Papers.arxiv_2304_09846.trivialPQPKE_correct`: unconditional non-degenerate witness for
  `PQPKE.Correctness`.
* `Papers.arxiv_2304_09846.pke_pvd_owf_correctness_nonvacuous`: non-degenerate witness pairing
  any `QOneWayFunction` with `trivialPQPKE` for decryption and deletion correctness.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### Construction 1 (`const:PKE-PVD-OWF`) -/

/-- **Construction 1** (`const:PKE-PVD-OWF`, `main.tex:1039-1048`): PKE with publicly-verifiable
deletion from any post-quantum PKE scheme `P` and any post-quantum one-way function `F`. -/
noncomputable def pkePVDFromOWF {pkLen skLen n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (P : PQPKE pkLen skLen n ctLen) :
    PKEWithPVD pkLen skLen (fun k ↦ m k + m k) (fun k ↦ ctLen k + n k) n where
  poly_pk := P.poly_pk
  poly_sk := P.poly_sk
  poly_vk := F.poly_m.add F.poly_m
  poly_ct := P.poly_ct.add F.poly_n
  poly_cert := F.poly_n
  gen := P.gen
  Seed k := (Fin (n k) → Bool) × (Fin (n k) → Bool)
  instFintype _ := inferInstance
  instDecEq _ := inferInstance
  encSample k := distinctPairs (n k)
  encSample_nonempty k := Finset.card_pos.mp (card_distinctPairs (F.n_pos k)).1
  encVk k p :=
    tensorBits (pureState (ket (F.evalFn k p.1))) (pureState (ket (F.evalFn k p.2)))
  encVk_dm _ _ _ :=
    isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket _))
      (isDensityMatrix_pureState (norm_ket _))
  encCt k pk b p :=
    tensorBits (P.encMix k pk (bitXor p.1 p.2)) (pureState (deletionState p.1 p.2 b))
  encCt_dm k pk b _ hp :=
    isDensityMatrix_tensorBits (P.isDensityMatrix_encMix k pk _)
      (isDensityMatrix_pureState (norm_deletionState (mem_distinctPairs.mp hp) b))
  dec := pvdDecCircuit P.dec F.poly_n
  del := (QPTFamily.dropLeft P.poly_ct F.poly_n).measureQuantum
  vrfy := ((QPTFamily.id (F.poly_m.add F.poly_m)).tensor F.circuit).comp
    (QPTFamily.eqEither F.poly_m)

/-! ### Correctness of Decryption and Deletion for `const:PKE-PVD-OWF` -/

/-- **Decryption correctness** of `const:PKE-PVD-OWF` (`main.tex:1055`): follows from decryption
correctness of `P` and `hadamard_measure_deletionState`. -/
theorem pke_pvd_owf_correctness_of_decryption {pkLen skLen n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (P : PQPKE pkLen skLen n ctLen) (hP_corr : P.Correctness) :
    CorrectnessOfDecryption (pkePVDFromOWF F P) := by
  intro b
  -- Worst-case pair `p*(k) ∈ distinctPairs (n k)` minimizing `P.decSuccessProb k (p.1 ⊕ p.2)`.
  have hne (k : ℕ) : (distinctPairs (n k)).Nonempty :=
    Finset.card_pos.mp (card_distinctPairs (F.n_pos k)).1
  let err (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
    1 - P.decSuccessProb k (bitXor p.1 p.2)
  let best (k : ℕ) : (Fin (n k) → Bool) × (Fin (n k) → Bool) :=
    Classical.choose (Finset.exists_max_image (distinctPairs (n k)) (err k) (hne k))
  have hbest_max (k : ℕ) : ∀ p ∈ distinctPairs (n k), err k p ≤ err k (best k) :=
    (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (err k) (hne k))).2
  refine negligible_toNNReal_of_le (hP_corr fun k ↦ bitXor (best k).1 (best k).2) fun k ↦ ?_
  have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
    Nat.cast_pos.mpr (card_distinctPairs (F.n_pos k)).1
  have hdec_ge :
      ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k), P.decSuccessProb k (bitXor p.1 p.2) ≤
        (pkePVDFromOWF F P).decSuccessProb k b := by
    rw [PKEWithPVD.decSuccessProb_eq_sum]
    simp_rw [PQPKE.decSuccessProb_eq_sum]
    simp only [pkePVDFromOWF]
    have hlhs :
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, P.genProb k pk sk *
                (P.dec.circuit k).outcomeProb (tensorBits (pureState (ket sk))
                  (P.encMix k pk (bitXor p.1 p.2))) (bitXor p.1 p.2) =
          ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, P.genProb k pk sk *
            (((distinctPairs (n k)).card : ℝ)⁻¹ *
              ∑ p ∈ distinctPairs (n k),
                (P.dec.circuit k).outcomeProb (tensorBits (pureState (ket sk))
                  (P.encMix k pk (bitXor p.1 p.2))) (bitXor p.1 p.2)) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := distinctPairs (n k))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pk _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sk _ ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
    rw [hlhs]
    refine Finset.sum_le_sum fun pk _ ↦ Finset.sum_le_sum fun sk _ ↦ ?_
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by positivity))
      (P.genProb_nonneg k pk sk)
    exact outcomeProb_pvdDecCircuit_ge P.dec F.poly_n k sk (P.isDensityMatrix_encMix k pk _)
      (mem_distinctPairs.mp hp) b
  have havg_err :
      1 - ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k), P.decSuccessProb k (bitXor p.1 p.2) ≤
        err k (best k) := by
    have h1 :
        1 - ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k), P.decSuccessProb k (bitXor p.1 p.2) =
          ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), err k p := by
      dsimp only [err]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
        inv_mul_cancel₀ (ne_of_gt hcard_pos)]
    rw [h1]
    calc
      ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), err k p
        ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ _p ∈ distinctPairs (n k), err k (best k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ hbest_max k p hp) (by positivity)
      _ = err k (best k) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos),
            one_mul]
  linarith

/-- **Correctness of deletion** (`def:correctness-deletion`, `main.tex:1023-1025, 1055`):
for `const:PKE-PVD-OWF`, honest deletion succeeds with exact probability `1`. -/
theorem pke_pvd_owf_correctness_of_deletion {pkLen skLen n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (P : PQPKE pkLen skLen n ctLen) :
    CorrectnessOfDeletion (pkePVDFromOWF F P) := by
  intro b
  have hdel_one (k : ℕ) : (pkePVDFromOWF F P).delSuccessProb k b = 1 := by
    rw [PKEWithPVD.delSuccessProb_eq_sum]
    simp only [pkePVDFromOWF, QPTFamily.measureQuantum_circuit, QPTFamily.dropLeft_circuit,
      QPTFamily.comp_circuit, QPTFamily.tensor_circuit, QPTFamily.id_circuit,
      QPTFamily.eqEither_circuit]
    have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
      Nat.cast_pos.mpr (card_distinctPairs (F.n_pos k)).1
    have hper (pk : Fin (pkLen k) → Bool) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool))
        (hp : p ∈ distinctPairs (n k)) :
        (∑ π : Fin (n k) → Bool,
          ((QCircuit.dropLeft (ctLen k) (n k)).measureQuantum).outcomeProb
              (tensorBits (P.encMix k pk (bitXor p.1 p.2)) (pureState (deletionState p.1 p.2 b)))
              π *
            ((((QCircuit.id (m k + m k)).tensor (F.circuit.circuit k)).comp
              (QCircuit.eqEither (m k))).acceptProb
              (tensorBits (tensorBits (pureState (ket (F.evalFn k p.1)))
                (pureState (ket (F.evalFn k p.2)))) (pureState (ket π))))) = 1 := by
      have hne : p.1 ≠ p.2 := mem_distinctPairs.mp hp
      have hterm (π : Fin (n k) → Bool) :
          ((QCircuit.dropLeft (ctLen k) (n k)).measureQuantum).outcomeProb
              (tensorBits (P.encMix k pk (bitXor p.1 p.2)) (pureState (deletionState p.1 p.2 b)))
              π *
            ((((QCircuit.id (m k + m k)).tensor (F.circuit.circuit k)).comp
              (QCircuit.eqEither (m k))).acceptProb
              (tensorBits (tensorBits (pureState (ket (F.evalFn k p.1)))
                (pureState (ket (F.evalFn k p.2)))) (pureState (ket π)))) =
          if π = p.1 ∨ π = p.2 then 1 / 2 else 0 := by
        rw [QCircuit.outcomeProb_measureQuantum,
          QCircuit.evalChannel_dropLeft (P.isDensityMatrix_encMix k pk _),
          pureState_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq, computational_measure_deletionState hne b π,
          QCircuit.acceptProb_comp, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_id,
          F.eval_correct, QCircuit.acceptProb_eqEither]
        by_cases h1 : π = p.1 ∨ π = p.2
        · have h2 : F.evalFn k π = F.evalFn k p.1 ∨ F.evalFn k π = F.evalFn k p.2 :=
            h1.imp (congrArg _) (congrArg _)
          simp [h1, h2]
        · simp [h1]
      simp_rw [hterm]
      have hfilt : (Finset.univ.filter fun π : Fin (n k) → Bool ↦ π = p.1 ∨ π = p.2) =
          {p.1, p.2} := by
        ext π; simp
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
      norm_num
    have hinner (pk : Fin (pkLen k) → Bool) :
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ∑ π : Fin (n k) → Bool,
              ((QCircuit.dropLeft (ctLen k) (n k)).measureQuantum).outcomeProb
                  (tensorBits (P.encMix k pk (bitXor p.1 p.2))
                    (pureState (deletionState p.1 p.2 b))) π *
                ((((QCircuit.id (m k + m k)).tensor (F.circuit.circuit k)).comp
                  (QCircuit.eqEither (m k))).acceptProb
                  (tensorBits (tensorBits (pureState (ket (F.evalFn k p.1)))
                    (pureState (ket (F.evalFn k p.2)))) (pureState (ket π)))) = 1 := by
      rw [Finset.sum_congr rfl fun p hp ↦ hper pk p hp, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (ne_of_gt hcard_pos)]
    simp_rw [hinner, mul_one]
    exact P.sum_genProb k
  have hzero : (fun k ↦ Real.toNNReal (1 - (pkePVDFromOWF F P).delSuccessProb k b)) =
      fun _ ↦ 0 := by
    funext k; rw [hdel_one k, sub_self, Real.toNNReal_zero]
  rw [hzero]
  exact negligible_zero

/-! ### Embedding PKE into `OWFQuantumOp` -/

/-- The four-argument `OWFQuantumOp` induced by a PKE scheme `P` (`main.tex:1059`):
maps `(z, y₀, y₁, ψ)` to `((pk, (y₀, y₁)), (Enc(pk, z), ψ))`. -/
noncomputable def pkeOWFOp {pkLen skLen n m ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen n ctLen) (hm : PolynomiallyBounded m) :
    OWFQuantumOp n m (fun k ↦ (pkLen k + (m k + m k)) + (ctLen k + n k)) :=
  let raw : OWFQuantumOp n m (fun k ↦ (((pkLen k + ctLen k) + m k) + m k) + n k) :=
    ((P.genEncOp.tensor (QPTFamily.id hm)).tensor (QPTFamily.id hm)).tensor
      (QPTFamily.id P.poly_msg)
  raw.relabelOutQ (fun k ↦ pvdToOwfPerm (pkLen k) (ctLen k) (m k) (n k))

/-- Exact channel output of `pkeOWFOp P hm` on `owfInput z y₀ y₁ ρ`. -/
theorem evalChannel_pkeOWFOp {pkLen skLen n m ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen n ctLen) (hm : PolynomiallyBounded m) (k : ℕ)
    (z : Fin (n k) → Bool) (y₀ y₁ : Fin (m k) → Bool)
    (ρ : Matrix (Fin (n k) → Bool) (Fin (n k) → Bool) ℂ) :
    ((pkeOWFOp P hm).circuit k).evalChannel (owfInput z y₀ y₁ ρ) =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
        tensorBits
          (tensorBits (pureState (ket pk))
            (tensorBits (pureState (ket y₀)) (pureState (ket y₁))))
          (tensorBits (P.encMix k pk z) ρ) := by
  unfold pkeOWFOp
  rw [owfInput_eq_tensorBits]
  simp only [QPTFamily.relabelOutQ_circuit, QPTFamily.tensor_circuit, QPTFamily.id_circuit]
  rw [QCircuit.evalChannel_relabelOutQ, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
    P.evalChannel_genEncOp, QCircuit.evalChannel_id, QCircuit.evalChannel_id,
    QCircuit.evalChannel_id]
  exact matrix_of_pvdToOwfPerm_genEncState (vkW := m) P k z
    (pureState (ket y₀)) (pureState (ket y₁)) ρ

/-- Standard post-quantum IND-CPA of `P` directly implies `SemanticSecureOWFOpOnBasis (pkeOWFOp P)`
(without needing quantum advice). -/
theorem semanticSecureOWFOpOnBasis_pkeOWFOp {pkLen skLen n m ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen n ctLen) (hm : PolynomiallyBounded m) (hP_sem : P.SemanticSecure) :
    SemanticSecureOWFOpOnBasis (pkeOWFOp P hm) := by
  intro B z y₀ y₁ x
  -- Construct a QPT IND-CPA distinguisher `B'` taking `(pk, ct')` and attaching `(y₀, y₁, |x⟩)`.
  let slotRaw : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 0)
      (fun k ↦ (((pkLen k + ctLen k) + m k) + m k) + n k) :=
    ((((QPTFamily.id (P.poly_pk.add P.poly_ct)).tensor (QPTFamily.constPrep hm y₀)).tensor
        (QPTFamily.constPrep hm y₁)).tensor (QPTFamily.constPrep P.poly_msg x)).relabelIn
      (fun k ↦ finCongr (show pkLen k + ctLen k =
        (((pkLen k + ctLen k) + 0) + 0) + 0 by omega))
  let slot : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 0)
      (fun k ↦ (pkLen k + (m k + m k)) + (ctLen k + n k)) :=
    slotRaw.relabelOutQ (fun k ↦ pvdToOwfPerm (pkLen k) (ctLen k) (m k) (n k))
  let B' : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 1) (fun _ ↦ 0) := slot.comp B
  have hB'_eq (k : ℕ) (zVal : Fin (n k) → Bool) :
      (B'.circuit k).acceptProb (P.genEncState k zVal) =
        (B.circuit k).acceptProb
          (((pkeOWFOp P hm).circuit k).evalChannel
            (owfInput zVal (y₀ k) (y₁ k) (pureState (ket (x k))))) := by
    have hslot :
        (slot.circuit k).evalChannel (P.genEncState k zVal) =
          ((pkeOWFOp P hm).circuit k).evalChannel
            (owfInput zVal (y₀ k) (y₁ k) (pureState (ket (x k)))) := by
      rw [evalChannel_pkeOWFOp]
      simp only [slot, slotRaw, QPTFamily.relabelOutQ_circuit, QPTFamily.relabelIn_circuit,
        QPTFamily.tensor_circuit, QPTFamily.id_circuit, QPTFamily.constPrep_circuit]
      rw [QCircuit.evalChannel_relabelOutQ, evalChannel_relabelIn]
      have hpad :
          Matrix.of (fun u v ↦ P.genEncState k zVal
            (u ∘ finCongr (show pkLen k + ctLen k =
              (((pkLen k + ctLen k) + 0) + 0) + 0 by omega))
            (v ∘ finCongr (show pkLen k + ctLen k =
              (((pkLen k + ctLen k) + 0) + 0) + 0 by omega))) =
          tensorBits (tensorBits (tensorBits (P.genEncState k zVal)
            (1 : Matrix (Fin 0 → Bool) _ ℂ)) (1 : Matrix (Fin 0 → Bool) _ ℂ))
            (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
        ext u v
        have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
        simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
        rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), mul_one, mul_one,
          mul_one]
        have hu : u ∘ finCongr (show pkLen k + ctLen k =
              (((pkLen k + ctLen k) + 0) + 0) + 0 by omega) =
            (splitBits (pkLen k + ctLen k) 0 (splitBits ((pkLen k + ctLen k) + 0) 0
              (splitBits (((pkLen k + ctLen k) + 0) + 0) 0 u).1).1).1 :=
          funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
        have hv : v ∘ finCongr (show pkLen k + ctLen k =
              (((pkLen k + ctLen k) + 0) + 0) + 0 by omega) =
            (splitBits (pkLen k + ctLen k) 0 (splitBits ((pkLen k + ctLen k) + 0) 0
              (splitBits (((pkLen k + ctLen k) + 0) + 0) 0 v).1).1).1 :=
          funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
        rw [hu, hv]
      rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
        QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_id,
        QCircuit.evalChannel_constPrep, QCircuit.evalChannel_constPrep,
        QCircuit.evalChannel_constPrep]
      exact matrix_of_pvdToOwfPerm_genEncState (vkW := m) P k zVal
        (pureState (ket (y₀ k))) (pureState (ket (y₁ k))) (pureState (ket (x k)))
    simp only [B', QPTFamily.comp_circuit]
    rw [QCircuit.acceptProb_comp, hslot]
  refine negligible_toNNReal_of_le (hP_sem B' z fun k ↦ bitZero (n k)) fun k ↦ ?_
  rw [hB'_eq k (z k), hB'_eq k (bitZero (n k))]

/-! ### Semantic Security and Everlasting Certified Deletion (`thm:PKE-security`) -/

/-- **Semantic security** of `const:PKE-PVD-OWF` (`main.tex:1057`): hybrid replacement of
`Enc(pk, x₀ ⊕ x₁)` by `Enc(pk, 0^n)` (via IND-CPA + `prepDeletionState`), followed by
Distinguishing-implies-Mapping (`dsReverse_prob_ge`) and one-wayness of `F`. -/
theorem pke_pvd_owf_semantic_security {pkLen skLen n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (P : PQPKE pkLen skLen n ctLen) (hP_sem : P.SemanticSecure) :
    SemanticSecurePKEWithPVD (pkePVDFromOWF F P) := by
  intro A
  let A_owf : QPTFamily (fun k ↦ (((pkLen k + ctLen k) + m k) + m k) + n k)
      (fun _ ↦ 1) (fun _ ↦ 0) :=
    A.relabelIn (fun k ↦ (pvdToOwfPerm (pkLen k) (ctLen k) (m k) (n k)).symm)
  have hA_owf (k : ℕ) (z : Fin (n k) → Bool) (y₀ y₁ : Fin (m k) → Bool)
      (ρ : Matrix (Fin (n k) → Bool) (Fin (n k) → Bool) ℂ) :
      (A_owf.circuit k).acceptProb
          (tensorBits (tensorBits (tensorBits (P.genEncState k z)
            (pureState (ket y₀))) (pureState (ket y₁))) ρ) =
        (A.circuit k).acceptProb
          (((pkeOWFOp P F.poly_m).circuit k).evalChannel (owfInput z y₀ y₁ ρ)) := by
    rw [evalChannel_pkeOWFOp]
    simp only [A_owf, QPTFamily.relabelIn_circuit]
    rw [QCircuit.acceptProb_eq_outcomeProb, outcomeProb_relabelIn,
      ← QCircuit.acceptProb_eq_outcomeProb]
    congr 1
    exact matrix_of_pvdToOwfPerm_genEncState (vkW := m) P k z
      (pureState (ket y₀)) (pureState (ket y₁)) ρ
  -- Express `(A.circuit k).acceptProb ((pkePVDFromOWF F P).encDist k b)` as an average over
  -- `distinctPairs (n k)`.
  have hreal_eq (k : ℕ) (b : Bool) :
      (A.circuit k).acceptProb ((pkePVDFromOWF F P).encDist k b) =
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            (A_owf.circuit k).acceptProb
              (tensorBits (tensorBits (tensorBits (P.genEncState k (bitXor p.1 p.2))
                (pureState (ket (F.evalFn k p.1)))) (pureState (ket (F.evalFn k p.2))))
                (pureState (deletionState p.1 p.2 b))) := by
    have hdist :
        (pkePVDFromOWF F P).encDist k b =
          ((((distinctPairs (n k)).card : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ p ∈ distinctPairs (n k),
              ((pkeOWFOp P F.poly_m).circuit k).evalChannel
                (owfInput (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
                  (pureState (deletionState p.1 p.2 b))) := by
      rw [PKEWithPVD.encDist_eq_sum]
      have hgp : ∀ pk sk, (pkePVDFromOWF F P).genProb k pk sk = P.genProb k pk sk := fun _ _ ↦ rfl
      simp_rw [hgp]
      simp only [pkePVDFromOWF]
      simp_rw [evalChannel_pkeOWFOp]
      set w : ℂ := ((((distinctPairs (n k)).card : ℝ)⁻¹ : ℝ) : ℂ)
      have hw_eq : ((((distinctPairs (n k)).card : ℝ) : ℂ)⁻¹) = w := by
        dsimp only [w]; rw [Complex.ofReal_inv]
      simp_rw [hw_eq]
      set T : (Fin (pkLen k) → Bool) → (Fin (n k) → Bool) × (Fin (n k) → Bool) →
          Matrix (Fin ((pkLen k + (m k + m k)) + (ctLen k + n k)) → Bool)
            (Fin ((pkLen k + (m k + m k)) + (ctLen k + n k)) → Bool) ℂ :=
        fun pk p ↦ tensorBits
          (tensorBits (pureState (ket pk))
            (tensorBits (pureState (ket (F.evalFn k p.1))) (pureState (ket (F.evalFn k p.2)))))
          (tensorBits (P.encMix k pk (bitXor p.1 p.2)) (pureState (deletionState p.1 p.2 b)))
      calc
        ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool,
            (P.genProb k pk sk : ℂ) • (w • ∑ r ∈ distinctPairs (n k), T pk r)
          = ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool,
              w • ((P.genProb k pk sk : ℂ) • ∑ r ∈ distinctPairs (n k), T pk r) := by
              refine Finset.sum_congr rfl fun pk _ ↦ Finset.sum_congr rfl fun sk _ ↦
                smul_comm _ _ _
        _ = w • ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool,
              (P.genProb k pk sk : ℂ) • ∑ r ∈ distinctPairs (n k), T pk r := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun pk _ ↦ (Finset.smul_sum).symm
        _ = w • ∑ p ∈ distinctPairs (n k), ∑ pk : Fin (pkLen k) → Bool,
              ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) • T pk p := by
              congr 1
              simp_rw [Finset.smul_sum]
              trans ∑ pk : Fin (pkLen k) → Bool, ∑ p ∈ distinctPairs (n k),
                  ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) • T pk p
              · refine Finset.sum_congr rfl fun pk _ ↦ Finset.sum_comm
              · exact Finset.sum_comm
    rw [hdist, QCircuit.acceptProb_eq_outcomeProb]
    have hsmul :
        (A.circuit k).outcomeProb
            (((((distinctPairs (n k)).card : ℝ)⁻¹ : ℝ) : ℂ) •
              ∑ p ∈ distinctPairs (n k),
                ((pkeOWFOp P F.poly_m).circuit k).evalChannel
                  (owfInput (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
                    (pureState (deletionState p.1 p.2 b)))) (fun _ ↦ true) =
          ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              (A.circuit k).acceptProb
                (((pkeOWFOp P F.poly_m).circuit k).evalChannel
                  (owfInput (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
                    (pureState (deletionState p.1 p.2 b)))) := by
      rw [Finset.smul_sum, QCircuit.outcomeProb_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [QCircuit.acceptProb_eq_outcomeProb]
    rw [hsmul]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ (hA_owf k _ _ _ _).symm
  -- Intermediate hybrid `mid k b` replacing `Enc(pk, x₀ ⊕ x₁)` by `Enc(pk, 0^{n(k)})`.
  let ρpre (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
      Matrix (Fin (((pkLen k + ctLen k) + m k) + m k) → Bool)
        (Fin (((pkLen k + ctLen k) + m k) + m k) → Bool) ℂ :=
    tensorBits (tensorBits (P.genEncState k (bitZero (n k)))
      (pureState (ket (F.evalFn k p.1)))) (pureState (ket (F.evalFn k p.2)))
  let mid (k : ℕ) (b : Bool) : ℝ :=
    ((distinctPairs (n k)).card : ℝ)⁻¹ *
      ∑ p ∈ distinctPairs (n k),
        (A_owf.circuit k).acceptProb
          (tensorBits (ρpre k p) (pureState (deletionState p.1 p.2 b)))
  -- Step 1: For each `b : Bool`, `|real k b - mid k b|` is negligible by IND-CPA of `P`.
  have hstep1 (b : Bool) :
      Negligible fun k ↦ Real.toNNReal
        |(A.circuit k).acceptProb ((pkePVDFromOWF F P).encDist k b) - mid k b| := by
    have hne_pair (k : ℕ) : (distinctPairs (n k)).Nonempty :=
      Finset.card_pos.mp (card_distinctPairs (F.n_pos k)).1
    let gap (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      |(A_owf.circuit k).acceptProb
          (tensorBits (tensorBits (tensorBits (P.genEncState k (bitXor p.1 p.2))
            (pureState (ket (F.evalFn k p.1)))) (pureState (ket (F.evalFn k p.2))))
            (pureState (deletionState p.1 p.2 b))) -
       (A_owf.circuit k).acceptProb
          (tensorBits (ρpre k p) (pureState (deletionState p.1 p.2 b)))|
    let best (k : ℕ) : (Fin (n k) → Bool) × (Fin (n k) → Bool) :=
      Classical.choose (Finset.exists_max_image (distinctPairs (n k)) (gap k) (hne_pair k))
    have hbest_mem (k : ℕ) : best k ∈ distinctPairs (n k) :=
      (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (gap k) (hne_pair k))).1
    have hbest_max (k : ℕ) : ∀ p ∈ distinctPairs (n k), gap k p ≤ gap k (best k) :=
      (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (gap k) (hne_pair k))).2
    let prepD : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 0)
        (fun k ↦ (((pkLen k + ctLen k) + m k) + m k) + n k) :=
      ((((QPTFamily.id (P.poly_pk.add P.poly_ct)).tensor
          (QPTFamily.constPrep F.poly_m fun k ↦ F.evalFn k (best k).1)).tensor
          (QPTFamily.constPrep F.poly_m fun k ↦ F.evalFn k (best k).2)).tensor
          (QPTFamily.prepDeletionState F.poly_n (fun k ↦ (best k).1) (fun k ↦ (best k).2)
            (fun k ↦ mem_distinctPairs.mp (hbest_mem k)) (fun _ ↦ b))).relabelIn
        (fun k ↦ finCongr (show pkLen k + ctLen k =
          (((pkLen k + ctLen k) + 0) + 0) + 0 by omega))
    let D : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 1) (fun _ ↦ 0) := prepD.comp A_owf
    have hD_eq (k : ℕ) (zVal : Fin (n k) → Bool) :
        (D.circuit k).acceptProb (P.genEncState k zVal) =
          (A_owf.circuit k).acceptProb
            (tensorBits (tensorBits (tensorBits (P.genEncState k zVal)
              (pureState (ket (F.evalFn k (best k).1))))
              (pureState (ket (F.evalFn k (best k).2))))
              (pureState (deletionState (best k).1 (best k).2 b))) := by
      have hprep :
          (prepD.circuit k).evalChannel (P.genEncState k zVal) =
            tensorBits (tensorBits (tensorBits (P.genEncState k zVal)
              (pureState (ket (F.evalFn k (best k).1))))
              (pureState (ket (F.evalFn k (best k).2))))
              (pureState (deletionState (best k).1 (best k).2 b)) := by
        simp only [prepD, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
          QPTFamily.id_circuit, QPTFamily.constPrep_circuit, QPTFamily.prepDeletionState_circuit]
        rw [evalChannel_relabelIn]
        have hpad :
            Matrix.of (fun u v ↦ P.genEncState k zVal
              (u ∘ finCongr (show pkLen k + ctLen k =
                (((pkLen k + ctLen k) + 0) + 0) + 0 by omega))
              (v ∘ finCongr (show pkLen k + ctLen k =
                (((pkLen k + ctLen k) + 0) + 0) + 0 by omega))) =
            tensorBits (tensorBits (tensorBits (P.genEncState k zVal)
              (1 : Matrix (Fin 0 → Bool) _ ℂ)) (1 : Matrix (Fin 0 → Bool) _ ℂ))
              (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
          ext u v
          have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
          simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
          rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), mul_one, mul_one,
            mul_one]
          have hu : u ∘ finCongr (show pkLen k + ctLen k =
                (((pkLen k + ctLen k) + 0) + 0) + 0 by omega) =
              (splitBits (pkLen k + ctLen k) 0 (splitBits ((pkLen k + ctLen k) + 0) 0
                (splitBits (((pkLen k + ctLen k) + 0) + 0) 0 u).1).1).1 :=
            funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
          have hv : v ∘ finCongr (show pkLen k + ctLen k =
                (((pkLen k + ctLen k) + 0) + 0) + 0 by omega) =
              (splitBits (pkLen k + ctLen k) 0 (splitBits ((pkLen k + ctLen k) + 0) 0
                (splitBits (((pkLen k + ctLen k) + 0) + 0) 0 v).1).1).1 :=
            funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
          rw [hu, hv]
        rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
          QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_id,
          QCircuit.evalChannel_constPrep, QCircuit.evalChannel_constPrep,
          QCircuit.evalChannel_prepDeletionState]
      simp only [D, QPTFamily.comp_circuit]
      rw [QCircuit.acceptProb_comp, hprep]
    refine negligible_toNNReal_of_le (hP_sem D (fun k ↦ bitXor (best k).1 (best k).2)
      (fun k ↦ bitZero (n k))) fun k ↦ ?_
    rw [hD_eq k (bitXor (best k).1 (best k).2), hD_eq k (bitZero (n k)), hreal_eq k b]
    dsimp only [mid, ρpre]
    have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
      Nat.cast_pos.mpr (card_distinctPairs (F.n_pos k)).1
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((distinctPairs (n k)).card : ℝ)⁻¹),
      ← Finset.sum_sub_distrib]
    calc
      ((distinctPairs (n k)).card : ℝ)⁻¹ * |∑ p ∈ distinctPairs (n k), _|
        ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), gap k p :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ _p ∈ distinctPairs (n k), gap k (best k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ hbest_max k p hp) (by positivity)
      _ = gap k (best k) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos),
            one_mul]
  -- Step 2: `|mid k false - mid k true|` is negligible by `dsReverse_prob_ge` + `F.one_way`.
  have hstep2 : Negligible fun k ↦ Real.toNNReal |mid k false - mid k true| := by
    let p₀ (k : ℕ) (x₀ : Fin (n k) → Bool) : ℝ :=
      (1 / (2 : ℝ) ^ n k) *
        ∑ x₁ : Fin (n k) → Bool,
          ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k x₁),
            (A_owf.dsReverse.circuit k).outcomeProb
              (tensorBits (ρpre k (x₀, x₁)) (pureState (ket x₀))) x'
    let p₁ (k : ℕ) (x₁ : Fin (n k) → Bool) : ℝ :=
      (1 / (2 : ℝ) ^ n k) *
        ∑ x₀ : Fin (n k) → Bool,
          ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k x₀),
            (A_owf.dsReverse.circuit k).outcomeProb
              (tensorBits (ρpre k (x₀, x₁)) (pureState (ket x₁))) x'
    have hne_fin (k : ℕ) : (Finset.univ : Finset (Fin (n k) → Bool)).Nonempty :=
      ⟨bitZero (n k), Finset.mem_univ _⟩
    let x₀Star (k : ℕ) : Fin (n k) → Bool :=
      Classical.choose (Finset.exists_max_image Finset.univ (p₀ k) (hne_fin k))
    have hx0_max (k : ℕ) : ∀ x₀, p₀ k x₀ ≤ p₀ k (x₀Star k) := fun x₀ ↦
      (Classical.choose_spec (Finset.exists_max_image Finset.univ (p₀ k) (hne_fin k))).2
        x₀ (Finset.mem_univ _)
    let x₁Star (k : ℕ) : Fin (n k) → Bool :=
      Classical.choose (Finset.exists_max_image Finset.univ (p₁ k) (hne_fin k))
    have hx1_max (k : ℕ) : ∀ x₁, p₁ k x₁ ≤ p₁ k (x₁Star k) := fun x₁ ↦
      (Classical.choose_spec (Finset.exists_max_image Finset.univ (p₁ k) (hne_fin k))).2
        x₁ (Finset.mem_univ _)
    -- Build explicit QPT inverters `I₀, I₁` running `A_owf.dsReverse`.
    let prepZero : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ pkLen k + ctLen k) :=
      (QPTFamily.constPrep F.poly_n fun k ↦ bitZero (n k)).comp P.genEncOp
    have hprepZero (k : ℕ) :
        (prepZero.circuit k).evalChannel (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
          P.genEncState k (bitZero (n k)) := by
      simp only [prepZero, QPTFamily.comp_circuit, QPTFamily.constPrep_circuit]
      rw [QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep, P.evalChannel_genEncOp]
    let slot0 : QPTFamily m (fun _ ↦ 0) (fun k ↦ (((pkLen k + ctLen k) + m k) + m k) + n k) :=
      (((prepZero.tensor (QPTFamily.constPrep F.poly_m fun k ↦ F.evalFn k (x₀Star k))).tensor
          (QPTFamily.id F.poly_m)).tensor (QPTFamily.constPrep F.poly_n x₀Star)).relabelIn
        (fun k ↦ finCongr (show m k = ((0 + 0) + m k) + 0 by omega))
    let slot1 : QPTFamily m (fun _ ↦ 0) (fun k ↦ (((pkLen k + ctLen k) + m k) + m k) + n k) :=
      (((prepZero.tensor (QPTFamily.id F.poly_m)).tensor
          (QPTFamily.constPrep F.poly_m fun k ↦ F.evalFn k (x₁Star k))).tensor
          (QPTFamily.constPrep F.poly_n x₁Star)).relabelIn
        (fun k ↦ finCongr (show m k = ((0 + m k) + 0) + 0 by omega))
    let I₀ : QPTFamily m n (fun _ ↦ 0) := slot0.comp A_owf.dsReverse
    let I₁ : QPTFamily m n (fun _ ↦ 0) := slot1.comp A_owf.dsReverse
    have hI0_eq (k : ℕ) : F.toClassicalQPTFunc.invProb I₀ k = p₀ k (x₀Star k) := by
      rw [ClassicalQPTFunc.invProb_eq_sum]
      dsimp only [p₀]
      congr 1
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
      have hslot : (slot0.circuit k).evalChannel (pureState (ket (F.evalFn k x₁))) =
          tensorBits (ρpre k (x₀Star k, x₁)) (pureState (ket (x₀Star k))) := by
        simp only [slot0, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
          QPTFamily.constPrep_circuit, QPTFamily.id_circuit]
        rw [evalChannel_relabelIn]
        have hpad :
            Matrix.of (fun u v ↦ (pureState (ket (F.evalFn k x₁)))
              (u ∘ finCongr (show m k = ((0 + 0) + m k) + 0 by omega))
              (v ∘ finCongr (show m k = ((0 + 0) + m k) + 0 by omega))) =
            tensorBits (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
              (1 : Matrix (Fin 0 → Bool) _ ℂ)) (pureState (ket (F.evalFn k x₁))))
              (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
          ext u v
          have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
          simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
          rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, one_mul,
            mul_one]
          have hu : u ∘ finCongr (show m k = ((0 + 0) + m k) + 0 by omega) =
              (splitBits (0 + 0) (m k) (splitBits ((0 + 0) + m k) 0 u).1).2 :=
            funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
          have hv : v ∘ finCongr (show m k = ((0 + 0) + m k) + 0 by omega) =
              (splitBits (0 + 0) (m k) (splitBits ((0 + 0) + m k) 0 v).1).2 :=
            funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
          rw [hu, hv]
        rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
          QCircuit.evalChannel_tensor_tensorBits, hprepZero, QCircuit.evalChannel_constPrep,
          QCircuit.evalChannel_id, QCircuit.evalChannel_constPrep]
      simp only [I₀, QPTFamily.comp_circuit]
      rw [QCircuit.outcomeProb_comp, hslot]
    have hI1_eq (k : ℕ) : F.toClassicalQPTFunc.invProb I₁ k = p₁ k (x₁Star k) := by
      rw [ClassicalQPTFunc.invProb_eq_sum]
      dsimp only [p₁]
      congr 1
      refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
      have hslot : (slot1.circuit k).evalChannel (pureState (ket (F.evalFn k x₀))) =
          tensorBits (ρpre k (x₀, x₁Star k)) (pureState (ket (x₁Star k))) := by
        simp only [slot1, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
          QPTFamily.id_circuit, QPTFamily.constPrep_circuit]
        rw [evalChannel_relabelIn]
        have hpad :
            Matrix.of (fun u v ↦ (pureState (ket (F.evalFn k x₀)))
              (u ∘ finCongr (show m k = ((0 + m k) + 0) + 0 by omega))
              (v ∘ finCongr (show m k = ((0 + m k) + 0) + 0 by omega))) =
            tensorBits (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
              (pureState (ket (F.evalFn k x₀)))) (1 : Matrix (Fin 0 → Bool) _ ℂ))
              (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
          ext u v
          have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
          simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
          rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, mul_one,
            mul_one]
          have hu : u ∘ finCongr (show m k = ((0 + m k) + 0) + 0 by omega) =
              (splitBits 0 (m k) (splitBits (0 + m k) 0 (splitBits ((0 + m k) + 0) 0 u).1).1).2 :=
            funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
          have hv : v ∘ finCongr (show m k = ((0 + m k) + 0) + 0 by omega) =
              (splitBits 0 (m k) (splitBits (0 + m k) 0 (splitBits ((0 + m k) + 0) 0 v).1).1).2 :=
            funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
          rw [hu, hv]
        rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
          QCircuit.evalChannel_tensor_tensorBits, hprepZero, QCircuit.evalChannel_id,
          QCircuit.evalChannel_constPrep, QCircuit.evalChannel_constPrep]
      simp only [I₁, QPTFamily.comp_circuit]
      rw [QCircuit.outcomeProb_comp, hslot]
    have hnegl_sum : Negligible fun k ↦
        Real.toNNReal (Real.sqrt (8 * (F.toClassicalQPTFunc.invProb I₀ k +
          F.toClassicalQPTFunc.invProb I₁ k))) :=
      negligible_toNNReal_sqrt
        (negligible_toNNReal_const_mul (by norm_num)
          (negligible_toNNReal_add (F.one_way I₀) (F.one_way I₁)))
    refine negligible_toNNReal_of_le hnegl_sum fun k ↦ ?_
    rw [hI0_eq k, hI1_eq k]
    have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
      Nat.cast_pos.mpr (card_distinctPairs (F.n_pos k)).1
    have hw_le := (card_distinctPairs (F.n_pos k)).2
    have hρpre_dm (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : IsDensityMatrix (ρpre k p) :=
      isDensityMatrix_tensorBits
        (isDensityMatrix_tensorBits (P.isDensityMatrix_genEncState k _)
          (isDensityMatrix_pureState (norm_ket _)))
        (isDensityMatrix_pureState (norm_ket _))
    let Δ (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      (A_owf.circuit k).acceptProb
          (tensorBits (ρpre k p) (pureState (deletionState p.1 p.2 false))) -
      (A_owf.circuit k).acceptProb (tensorBits (ρpre k p) (pureState (deletionState p.1 p.2 true)))
    have hmid_diff : mid k false - mid k true =
        ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), Δ p := by
      dsimp only [mid, Δ]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsq_le : (mid k false - mid k true) ^ 2 ≤ 8 * (p₀ k (x₀Star k) + p₁ k (x₁Star k)) := by
      rw [hmid_diff, mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (distinctPairs (n k)) (fun _ ↦ (1 : ℝ)) Δ
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hjensen :
          (((distinctPairs (n k)).card : ℝ)⁻¹) ^ 2 * (∑ p ∈ distinctPairs (n k), Δ p) ^ 2 ≤
            ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), (Δ p) ^ 2 := by
        calc
          (((distinctPairs (n k)).card : ℝ)⁻¹) ^ 2 * (∑ p ∈ distinctPairs (n k), Δ p) ^ 2
            ≤ (((distinctPairs (n k)).card : ℝ)⁻¹) ^ 2 *
                (((distinctPairs (n k)).card : ℝ) * ∑ p ∈ distinctPairs (n k), (Δ p) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), (Δ p) ^ 2 := by
              field_simp [ne_of_gt hcard_pos]
      refine le_trans hjensen ?_
      have hds (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k)) :
          (Δ p) ^ 2 ≤ 4 *
            ((∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.2),
                (A_owf.dsReverse.circuit k).outcomeProb
                  (tensorBits (ρpre k p) (pureState (ket p.1))) x') +
             (∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.1),
                (A_owf.dsReverse.circuit k).outcomeProb
                  (tensorBits (ρpre k p) (pureState (ket p.2))) x')) := by
        have h1 := QCircuit.dsReverse_prob_ge (A_owf.circuit k) (hρpre_dm p)
          (mem_distinctPairs.mp hp)
        have hle1 :
            (QCircuit.dsReverse (A_owf.circuit k)).outcomeProb
                (tensorBits (ρpre k p) (pureState (ket p.1))) p.2 ≤
              ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.2),
                (A_owf.dsReverse.circuit k).outcomeProb
                  (tensorBits (ρpre k p) (pureState (ket p.1))) x' := by
          rw [← QPTFamily.dsReverse_circuit]
          exact Finset.single_le_sum (fun x' _ ↦
            (A_owf.dsReverse.circuit k).outcomeProb_nonneg
              (isDensityMatrix_tensorBits (hρpre_dm p)
                (isDensityMatrix_pureState (norm_ket p.1))).posSemidef x')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        have hle2 :
            (QCircuit.dsReverse (A_owf.circuit k)).outcomeProb
                (tensorBits (ρpre k p) (pureState (ket p.2))) p.1 ≤
              ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.1),
                (A_owf.dsReverse.circuit k).outcomeProb
                  (tensorBits (ρpre k p) (pureState (ket p.2))) x' := by
          rw [← QPTFamily.dsReverse_circuit]
          exact Finset.single_le_sum (fun x' _ ↦
            (A_owf.dsReverse.circuit k).outcomeProb_nonneg
              (isDensityMatrix_tensorBits (hρpre_dm p)
                (isDensityMatrix_pureState (norm_ket p.2))).posSemidef x')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        change (Δ p) ^ 2 ≤ _
        linarith
      have hnn0 (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
          0 ≤ ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.2),
            (A_owf.dsReverse.circuit k).outcomeProb
              (tensorBits (ρpre k p) (pureState (ket p.1))) x' :=
        Finset.sum_nonneg fun x' _ ↦ (A_owf.dsReverse.circuit k).outcomeProb_nonneg
          (isDensityMatrix_tensorBits (hρpre_dm p)
            (isDensityMatrix_pureState (norm_ket p.1))).posSemidef x'
      have hnn1 (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
          0 ≤ ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.1),
            (A_owf.dsReverse.circuit k).outcomeProb
              (tensorBits (ρpre k p) (pureState (ket p.2))) x' :=
        Finset.sum_nonneg fun x' _ ↦ (A_owf.dsReverse.circuit k).outcomeProb_nonneg
          (isDensityMatrix_tensorBits (hρpre_dm p)
            (isDensityMatrix_pureState (norm_ket p.2))).posSemidef x'
      have hsum_le :
          (∑ p ∈ distinctPairs (n k),
              ((∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.2),
                  (A_owf.dsReverse.circuit k).outcomeProb
                    (tensorBits (ρpre k p) (pureState (ket p.1))) x') +
               (∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.1),
                  (A_owf.dsReverse.circuit k).outcomeProb
                    (tensorBits (ρpre k p) (pureState (ket p.2))) x'))) ≤
            ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * (p₀ k (x₀Star k) + p₁ k (x₁Star k)) := by
        calc
          _ ≤ ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool), _ :=
            Finset.sum_le_univ_sum_of_nonneg fun p ↦ add_nonneg (hnn0 p) (hnn1 p)
          _ = (∑ x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₀ k x₀) +
              (∑ x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₁ k x₁) := by
            rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
            congr 1
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [p₀]
              rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [p₁]
              rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
          _ ≤ (∑ _x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₀ k (x₀Star k)) +
              (∑ _x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₁ k (x₁Star k)) :=
            add_le_add
              (Finset.sum_le_sum fun x₀ _ ↦
                mul_le_mul_of_nonneg_left (hx0_max k x₀) (by positivity))
              (Finset.sum_le_sum fun x₁ _ ↦
                mul_le_mul_of_nonneg_left (hx1_max k x₁) (by positivity))
          _ = ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * (p₀ k (x₀Star k) + p₁ k (x₁Star k)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            ring
      calc
        ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), (Δ p) ^ 2
          ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ *
              (4 * ∑ p ∈ distinctPairs (n k),
                ((∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.2),
                    (A_owf.dsReverse.circuit k).outcomeProb
                      (tensorBits (ρpre k p) (pureState (ket p.1))) x') +
                 (∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.1),
                    (A_owf.dsReverse.circuit k).outcomeProb
                      (tensorBits (ρpre k p) (pureState (ket p.2))) x'))) := by
            rw [Finset.mul_sum (s := distinctPairs (n k)) (a := (4 : ℝ))]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hds) (by positivity)
        _ ≤ (2 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k)) *
              (4 * (((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * (p₀ k (x₀Star k) + p₁ k (x₁Star k)))) :=
            mul_le_mul hw_le
              (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
              (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ add_nonneg (hnn0 p) (hnn1 p)))
              (by positivity)
        _ = 8 * (p₀ k (x₀Star k) + p₁ k (x₁Star k)) := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ n k * (2 : ℝ) ^ n k := by positivity
            field_simp [ne_of_gt hpos]
            ring
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  -- Step 3: Triangle inequality across `real(0) ↔ mid(0) ↔ mid(1) ↔ real(1)`.
  refine negligible_toNNReal_of_le
    (negligible_toNNReal_add (negligible_toNNReal_add (hstep1 false) hstep2) (hstep1 true))
    fun k ↦ ?_
  have h1 := abs_sub_le
    ((A.circuit k).acceptProb ((pkePVDFromOWF F P).encDist k false))
    (mid k false)
    ((A.circuit k).acceptProb ((pkePVDFromOWF F P).encDist k true))
  have h2 := abs_sub_le (mid k false) (mid k true)
    ((A.circuit k).acceptProb ((pkePVDFromOWF F P).encDist k true))
  rw [abs_sub_comm (mid k true)] at h2
  linarith

/-- **Everlasting certified deletion** of `const:PKE-PVD-OWF` (`main.tex:1059`): direct
instantiation of `main_theorem_onBasis` with `Z = pkeOWFOp P F.poly_m`. -/
theorem pke_pvd_owf_everlasting_deletion {pkLen skLen n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (P : PQPKE pkLen skLen n ctLen) (hP_sem : P.SemanticSecure) :
    EverlastingDeletionSecurity (pkePVDFromOWF F P) := by
  intro resW A
  have hZ := semanticSecureOWFOpOnBasis_pkeOWFOp P F.poly_m hP_sem
  have hmain := main_theorem_onBasis F (pkeOWFOp P F.poly_m) hZ A
  have heq (k : ℕ) (b : Bool) :
      (pkePVDFromOWF F P).evPKE A k b =
        owfHyb0 F.toClassicalQPTFunc (pkeOWFOp P F.poly_m) A k b := by
    rw [PKEWithPVD.evPKE_eq_optionBlock, owfHyb0_eq_optionBlock]
    have hmain_eq :
        (pkePVDFromOWF F P).evPKEMain A k b =
          owfHyb0Main F.toClassicalQPTFunc (pkeOWFOp P F.poly_m) A k b := by
      rw [PKEWithPVD.evPKEMain_eq_sum, owfHyb0Main_eq_sum]
      have hgp : ∀ pk sk, (pkePVDFromOWF F P).genProb k pk sk = P.genProb k pk sk := fun _ _ ↦ rfl
      simp_rw [hgp]
      simp only [pkePVDFromOWF, QPTFamily.comp_circuit, QPTFamily.tensor_circuit,
        QPTFamily.id_circuit, QPTFamily.eqEither_circuit]
      have hvrfy (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (π : Fin (n k) → Bool) :
          ((((QCircuit.id (m k + m k)).tensor (F.circuit.circuit k)).comp
              (QCircuit.eqEither (m k))).acceptProb
            (tensorBits (tensorBits (pureState (ket (F.evalFn k p.1)))
              (pureState (ket (F.evalFn k p.2)))) (pureState (ket π)))) =
          if F.toClassicalQPTFunc.evalFn k π = F.toClassicalQPTFunc.evalFn k p.1 ∨
              F.toClassicalQPTFunc.evalFn k π = F.toClassicalQPTFunc.evalFn k p.2 then
            1 else 0 := by
        rw [QCircuit.acceptProb_comp, QCircuit.evalChannel_tensor_tensorBits,
          QCircuit.evalChannel_id, F.eval_correct, QCircuit.acceptProb_eqEither]
      simp_rw [hvrfy]
      -- Swap `∑ pk, ∑ sk` inside `∑ p ∈ distinctPairs, ∑ π ∈ filter` and match `evalBranch`.
      have hbranch (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (π : Fin (n k) → Bool) :
          (owfRunOp ((pkeOWFOp P F.poly_m).circuit k) (A.circuit k) (bitXor p.1 p.2)
              (F.toClassicalQPTFunc.evalFn k p.1) (F.toClassicalQPTFunc.evalFn k p.2)).evalBranch
              (pureState (deletionState p.1 p.2 b)) π =
            ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
              (A.circuit k).evalBranch
                (tensorBits
                  (tensorBits (pureState (ket pk))
                    (tensorBits (pureState (ket (F.evalFn k p.1)))
                      (pureState (ket (F.evalFn k p.2)))))
                  (tensorBits (P.encMix k pk (bitXor p.1 p.2))
                    (pureState (deletionState p.1 p.2 b)))) π := by
        rw [evalBranch_owfRunOp, evalChannel_pkeOWFOp, QCircuit.evalBranch_sum]
        refine Finset.sum_congr rfl fun pk _ ↦ ?_
        rw [QCircuit.evalBranch_sum]
        refine Finset.sum_congr rfl fun sk _ ↦ QCircuit.evalBranch_smul _ _ _ _
      simp_rw [hbranch, Finset.sum_filter]
      conv_lhs =>
        arg 2; ext pk; arg 2; ext sk
        rw [smul_comm]
      conv_lhs =>
        arg 2; ext pk
        rw [← Finset.smul_sum]
      rw [← Finset.smul_sum]
      congr 1
      simp_rw [Finset.smul_sum]
      conv_lhs =>
        arg 2; ext pk
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      conv_lhs =>
        arg 2; ext pk
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      by_cases hq : F.toClassicalQPTFunc.evalFn k π = F.toClassicalQPTFunc.evalFn k p.1 ∨
          F.toClassicalQPTFunc.evalFn k π = F.toClassicalQPTFunc.evalFn k p.2
      · simp [hq]
      · simp [hq]
    rw [hmain_eq]
  refine negligible_toNNReal_of_le hmain fun k ↦ ?_
  rw [heq k false, heq k true]

/-- **Theorem (`thm:PKE-security`, `main.tex:1050-1060`)**:
If `F` is a post-quantum one-way function and `P` is a correct, post-quantum IND-CPA secure PKE
scheme, then `const:PKE-PVD-OWF` satisfies decryption correctness, deletion correctness
(`def:correctness-deletion`), and certified deletion security (`def:security-deletion`). -/
theorem thm_pke_security {pkLen skLen n m ctLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (P : PQPKE pkLen skLen n ctLen)
    (hP_corr : P.Correctness) (hP_sem : P.SemanticSecure) :
    CorrectnessOfDecryption (pkePVDFromOWF F P) ∧
      CorrectnessOfDeletion (pkePVDFromOWF F P) ∧
      CertifiedDeletionSecurity (pkePVDFromOWF F P) :=
  ⟨pke_pvd_owf_correctness_of_decryption F P hP_corr,
   pke_pvd_owf_correctness_of_deletion F P,
   ⟨pke_pvd_owf_semantic_security F P hP_sem,
    pke_pvd_owf_everlasting_deletion F P hP_sem⟩⟩

/-! ### Unconditional Non-Degenerate Witnesses -/

/-- A concrete non-degenerate identity `PQPKE` scheme on `n(k)`-bit messages (with 1-bit keys):
encryption and decryption pass the message through directly. Used as an unconditional non-vacuity
witness for `PQPKE.Correctness`, `CorrectnessOfDecryption`, and `CorrectnessOfDeletion`. -/
noncomputable def trivialPQPKE (n : ℕ → ℕ) (hn : PolynomiallyBounded n) :
    PQPKE (fun _ ↦ 1) (fun _ ↦ 1) n n where
  poly_pk := PolynomiallyBounded.const 1
  poly_sk := PolynomiallyBounded.const 1
  poly_msg := hn
  poly_ct := hn
  gen := (QPTFamily.constPrep (PolynomiallyBounded.const (1 + 1))
    (fun _ ↦ bitZero (1 + 1))).measureQuantum
  enc := (QPTFamily.dropLeft (PolynomiallyBounded.const 1) hn).measureQuantum
  dec := (QPTFamily.dropLeft (PolynomiallyBounded.const 1) hn).measureQuantum

/-- Unconditional non-degenerate witness that `trivialPQPKE n hn` satisfies `PQPKE.Correctness`
with exact decryption probability `1` for every message family `z`. -/
theorem trivialPQPKE_correct (n : ℕ → ℕ) (hn : PolynomiallyBounded n) :
    (trivialPQPKE n hn).Correctness := by
  intro z
  have hdec (k : ℕ) : (trivialPQPKE n hn).decSuccessProb k (z k) = 1 := by
    rw [PQPKE.decSuccessProb_eq_sum]
    have henc (pk : Fin 1 → Bool) :
        (trivialPQPKE n hn).encMix k pk (z k) = pureState (ket (z k)) := by
      rw [PQPKE.encMix_eq_evalChannel]
      unfold trivialPQPKE
      simp only [QPTFamily.measureQuantum_circuit, QPTFamily.dropLeft_circuit]
      have hdm : (tensorBits (pureState (ket pk)) (pureState (ket (z k)))).PosSemidef :=
        (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket pk))
          (isDensityMatrix_pureState (norm_ket (z k)))).posSemidef
      rw [QCircuit.evalChannel_decohClassical _ hdm]
      have hout (u : Fin (n k) → Bool) :
          ((QCircuit.dropLeft 1 (n k)).measureQuantum).outcomeProb
              (tensorBits (pureState (ket pk)) (pureState (ket (z k)))) u =
            if u = z k then 1 else 0 := by
        rw [QCircuit.outcomeProb_measureQuantum,
          QCircuit.evalChannel_dropLeft (isDensityMatrix_pureState (norm_ket pk))]
        simp only [pureState_apply, ket_apply]
        split_ifs <;> simp
      simp_rw [hout]
      rw [Fintype.sum_eq_single (z k) (fun u hu ↦ by simp [hu])]
      simp
    have hprob (pk sk : Fin 1 → Bool) :
        ((trivialPQPKE n hn).dec.circuit k).outcomeProb
            (tensorBits (pureState (ket sk)) ((trivialPQPKE n hn).encMix k pk (z k))) (z k) =
          1 := by
      rw [henc pk]
      simp only [trivialPQPKE, QPTFamily.measureQuantum_circuit, QPTFamily.dropLeft_circuit]
      rw [QCircuit.outcomeProb_measureQuantum,
        QCircuit.evalChannel_dropLeft (isDensityMatrix_pureState (norm_ket sk))]
      simp [pureState_apply, ket_apply]
    simp_rw [hprob, mul_one]
    exact (trivialPQPKE n hn).sum_genProb k
  have hzero : (fun k ↦ Real.toNNReal (1 - (trivialPQPKE n hn).decSuccessProb k (z k))) =
      fun _ ↦ 0 := by
    funext k; rw [hdec k, sub_self, Real.toNNReal_zero]
  rw [hzero]
  exact negligible_zero

/-- Non-degenerate witness showing that for any `QOneWayFunction n m`, pairing `F` with
`trivialPQPKE n F.poly_n` satisfies `PQPKE.Correctness`, `CorrectnessOfDecryption`, and
`CorrectnessOfDeletion`. -/
theorem pke_pvd_owf_correctness_nonvacuous {n m : ℕ → ℕ} (F : QOneWayFunction n m) :
    let P := trivialPQPKE n F.poly_n
    P.Correctness ∧
      CorrectnessOfDecryption (pkePVDFromOWF F P) ∧
      CorrectnessOfDeletion (pkePVDFromOWF F P) :=
  ⟨trivialPQPKE_correct n F.poly_n,
   pke_pvd_owf_correctness_of_decryption F _ (trivialPQPKE_correct n F.poly_n),
   pke_pvd_owf_correctness_of_deletion F _⟩

end Papers.arxiv_2304_09846
