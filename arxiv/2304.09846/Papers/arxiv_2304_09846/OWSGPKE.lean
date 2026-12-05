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

public import Papers.arxiv_2304_09846.OWSGMain
public import Papers.arxiv_2304_09846.PKEFromOWF
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PKE with Publicly-Verifiable Deletion from One-Way State Generators (`const:PVD-OWSG`)

This module formalizes Construction 2 (`const:PVD-OWSG`, `main.tex:1130-1140`), its `t(λ)`-copy
multi-verifier generalization (Remark `main.tex:1143`), and the security theorem
(`main.tex:1146-1154`) of Bartusek–Khurana–Malavolta–Poremba–Walter (`arXiv:2304.09846`).

1. **Multi-copy & single-copy verification circuits**: `owsgVrfy` and `owsgMultiVrfy` check
   whether `Ver(π, φ_{x₀}) = ⊤ ∨ Ver(π, φ_{x₁}) = ⊤` via `routeTwoVerRight` and `orGate`,
   achieving exact acceptance probability `G.pAccept k x₀ x₁ π`.
2. **Construction 2 (`const:PVD-OWSG`)** and **Remark `main.tex:1143`**:
   `pkePVDFromOWSGMulti` (`vk = (φ_{x₀}^{⊗ t}, φ_{x₁}^{⊗ t})` for any polynomial `t(λ) ≥ 1`) and
   `pkePVDFromOWSG` (`vk = (φ_{x₀}, φ_{x₁})` verbatim).
3. **Security Theorems**: `thm_pke_owsg_multi_security` and `thm_pke_owsg_security` proving
   decryption correctness, deletion correctness (`def:correctness-deletion`), semantic security
   (via IND-CPA + `dsReverse_prob_ge` + `G.security` + `G.correctness`), and everlasting certified
   deletion security (`def:security-deletion`, via `main_theorem_owsg_multi_onStateGen`).
4. **Non-degenerate witness**: `pke_pvd_owsg_correctness_nonvacuous`.

## Main definitions

* `Papers.arxiv_2304_09846.owsgVrfy`, `owsgMultiVrfy`: public verification circuits for OWSG
  deletion certificates.
* `Papers.arxiv_2304_09846.pkePVDFromOWSGMulti`: `t(λ)`-copy PKE with PVD from OWSG
  (Remark `main.tex:1143`).
* `Papers.arxiv_2304_09846.pkePVDFromOWSG`: Construction 2 (`const:PVD-OWSG`,
  `main.tex:1130-1140`).

## Main results

* `Papers.arxiv_2304_09846.acceptProb_owsgVrfy`, `acceptProb_owsgMultiVrfy`: exact verification
  acceptance probability `G.pAccept`.
* `Papers.arxiv_2304_09846.thm_pke_owsg_multi_security`: full security for `t(λ)`-copy quantum
  verification keys (Remark `main.tex:1143`).
* `Papers.arxiv_2304_09846.thm_pke_owsg_security`: Section 5 PKE-with-PVD security theorem
  (`main.tex:1146-1154`).
* `Papers.arxiv_2304_09846.pke_pvd_owsg_correctness_nonvacuous`: non-degenerate correctness
  witness.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### Public Verification Circuits for `const:PVD-OWSG` and Multi-Copy `vk` -/

/-- Single-copy OWSG public verification circuit `PV.Vrfy((φ₀, φ₁), π)` (`main.tex:1138`):
copies `π`, routes `((φ₀, φ₁), (π, π)) ↦ ((π, φ₀), (π, φ₁))`, runs `Ver(π, φ₀)` and `Ver(π, φ₁)`
in parallel, and combines their outputs with `orGate`. -/
noncomputable def owsgVrfy {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) :
    QPTFamily (fun k ↦ (m k + m k) + n k) (fun _ ↦ 1) (fun _ ↦ 0) :=
  let copyPi : QPTFamily (fun k ↦ (m k + m k) + n k) (fun _ ↦ 0)
      (fun k ↦ (m k + m k) + (n k + n k)) :=
    (QPTFamily.id (G.poly_m.add G.poly_m)).tensor (QPTFamily.copyClassical G.poly_n)
  let checkBoth : QPTFamily (fun k ↦ (m k + m k) + (n k + n k)) (fun _ ↦ 1) (fun _ ↦ 0) :=
    (((G.ver.decohClassical (PolynomiallyBounded.const 1)).tensor
      (G.ver.decohClassical (PolynomiallyBounded.const 1))).comp QPTFamily.orGate).relabelIn
      (fun k ↦ routeTwoVerRight (m k) (n k))
  copyPi.comp checkBoth

/-- Exact acceptance probability of `owsgVrfy G` on `((φ_{x₀}, φ_{x₁}), π)`: equals
`G.pAccept k x₀ x₁ π = Pr[Ver(π, φ_{x₀}) = ⊤ ∨ Ver(π, φ_{x₁}) = ⊤]`. -/
theorem acceptProb_owsgVrfy {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ π : Fin (n k) → Bool) :
    ((owsgVrfy G).circuit k).acceptProb
        (tensorBits (tensorBits (G.state k x₀) (G.state k x₁)) (pureState (ket π))) =
      G.pAccept k x₀ x₁ π := by
  unfold owsgVrfy
  simp only [QPTFamily.comp_circuit, QPTFamily.tensor_circuit, QPTFamily.id_circuit,
    QPTFamily.copyClassical_circuit, QPTFamily.relabelIn_circuit, QPTFamily.decohClassical_circuit,
    QPTFamily.orGate_circuit]
  rw [QCircuit.acceptProb_comp, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_id,
    QCircuit.evalChannel_copyClassical, QCircuit.acceptProb_eq_outcomeProb, outcomeProb_relabelIn,
    ← QCircuit.acceptProb_eq_outcomeProb, matrix_of_routeTwoVerRight,
    QCircuit.acceptProb_orGate_tensor _ _
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket π))
        (G.isDensityMatrix_state k x₀))
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket π))
        (G.isDensityMatrix_state k x₁))]
  rfl

/-- Helper extracting one copy of `ρ` from `tensorPower t ρ` when `0 < t`. -/
def extractLastCopy {m t : ℕ → ℕ} (hm : PolynomiallyBounded m) (ht : PolynomiallyBounded t)
    (ht_pos : ∀ k, 0 < t k) : QPTFamily (fun k ↦ m k * t k) (fun _ ↦ 0) m :=
  have hsub : PolynomiallyBounded fun k ↦ m k * (t k - 1) :=
    hm.mul (ht.mono_of_le fun k ↦ Nat.sub_le (t k) 1)
  (QPTFamily.dropLeft hsub hm).relabelIn fun k ↦
    finCongr (show m k * t k = m k * (t k - 1) + m k by
      have hp := ht_pos k
      cases htk : t k with
      | zero => omega
      | succ s => simp [Nat.mul_succ])

/-- Extracting the last copy of `tensorPower (t k) ρ` yields `ρ` exactly. -/
theorem evalChannel_extractLastCopy {m t : ℕ → ℕ} (hm : PolynomiallyBounded m)
    (ht : PolynomiallyBounded t) (ht_pos : ∀ k, 0 < t k) (k : ℕ)
    {ρ : Matrix (Fin (m k) → Bool) (Fin (m k) → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ((extractLastCopy hm ht ht_pos).circuit k).evalChannel (tensorPower (t k) ρ) = ρ := by
  unfold extractLastCopy
  simp only [QPTFamily.relabelIn_circuit, QPTFamily.dropLeft_circuit]
  rw [evalChannel_relabelIn]
  have hmat : ∀ (r : ℕ) (hr : 0 < r),
      Matrix.of (fun u v ↦
        tensorPower r ρ
          (u ∘ finCongr (show m k * r = m k * (r - 1) + m k by
            cases r with | zero => omega | succ q => simp [Nat.mul_succ]))
          (v ∘ finCongr (show m k * r = m k * (r - 1) + m k by
            cases r with | zero => omega | succ q => simp [Nat.mul_succ]))) =
      tensorBits (tensorPower (r - 1) ρ) ρ := by
    intro r hr
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
    ext u v
    simp only [Matrix.of_apply, tensorPower_succ]
    simp
  rw [hmat (t k) (ht_pos k),
    QCircuit.evalChannel_dropLeft (isDensityMatrix_tensorPower (t k - 1) hρ)]

/-- Multi-copy (`t(λ) ≥ 1`) OWSG verification circuit: consumes one copy from `φ_{x₀}^{⊗ t}` and
one copy from `φ_{x₁}^{⊗ t}` and runs `owsgVrfy G`. -/
noncomputable def owsgMultiVrfy {n m t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (ht_pos : ∀ k, 0 < t k) (G : OneWayStateGenerator n m) :
    QPTFamily (fun k ↦ (m k * t k + m k * t k) + n k) (fun _ ↦ 1) (fun _ ↦ 0) :=
  let ext1 := extractLastCopy G.poly_m ht ht_pos
  ((ext1.tensor ext1).tensor (QPTFamily.id G.poly_n)).comp (owsgVrfy G)

/-- Exact acceptance probability of `owsgMultiVrfy`: equals `G.pAccept k x₀ x₁ π`. -/
theorem acceptProb_owsgMultiVrfy {n m t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (ht_pos : ∀ k, 0 < t k) (G : OneWayStateGenerator n m) (k : ℕ)
    (x₀ x₁ π : Fin (n k) → Bool) :
    ((owsgMultiVrfy ht ht_pos G).circuit k).acceptProb
        (tensorBits (tensorBits (tensorPower (t k) (G.state k x₀))
          (tensorPower (t k) (G.state k x₁))) (pureState (ket π))) =
      G.pAccept k x₀ x₁ π := by
  unfold owsgMultiVrfy
  simp only [QPTFamily.comp_circuit, QPTFamily.tensor_circuit, QPTFamily.id_circuit]
  rw [QCircuit.acceptProb_comp, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits,
    evalChannel_extractLastCopy G.poly_m ht ht_pos k (G.isDensityMatrix_state k x₀),
    evalChannel_extractLastCopy G.poly_m ht ht_pos k (G.isDensityMatrix_state k x₁),
    QCircuit.evalChannel_id]
  exact acceptProb_owsgVrfy G k x₀ x₁ π

/-! ### Construction 2 (`const:PVD-OWSG`) and Multi-Copy Generalization (Remark `L1143`) -/

/-- **Multi-copy PKE with PVD from OWSG** (Remark `main.tex:1143`): hands out `t(λ)` copies
`vk := (φ_{x₀}^{⊗ t(λ)}, φ_{x₁}^{⊗ t(λ)})` of the quantum verification key. -/
noncomputable def pkePVDFromOWSGMulti {pkLen skLen n m t ctLen : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (ht_pos : ∀ k, 0 < t k)
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) :
    PKEWithPVD pkLen skLen (fun k ↦ m k * t k + m k * t k) (fun k ↦ ctLen k + n k) n where
  poly_pk := P.poly_pk
  poly_sk := P.poly_sk
  poly_vk := (G.poly_m.mul ht).add (G.poly_m.mul ht)
  poly_ct := P.poly_ct.add G.poly_n
  poly_cert := G.poly_n
  gen := P.gen
  Seed k := (Fin (n k) → Bool) × (Fin (n k) → Bool)
  instFintype _ := inferInstance
  instDecEq _ := inferInstance
  encSample k := distinctPairs (n k)
  encSample_nonempty k := Finset.card_pos.mp (card_distinctPairs (G.n_pos k)).1
  encVk k p :=
    tensorBits (tensorPower (t k) (G.state k p.1)) (tensorPower (t k) (G.state k p.2))
  encVk_dm k p _ :=
    isDensityMatrix_tensorBits
      (isDensityMatrix_tensorPower (t k) (G.isDensityMatrix_state k p.1))
      (isDensityMatrix_tensorPower (t k) (G.isDensityMatrix_state k p.2))
  encCt k pk b p :=
    tensorBits (P.encMix k pk (bitXor p.1 p.2)) (pureState (deletionState p.1 p.2 b))
  encCt_dm k pk b _ hp :=
    isDensityMatrix_tensorBits (P.isDensityMatrix_encMix k pk _)
      (isDensityMatrix_pureState (norm_deletionState (mem_distinctPairs.mp hp) b))
  dec := pvdDecCircuit P.dec G.poly_n
  del := (QPTFamily.dropLeft P.poly_ct G.poly_n).measureQuantum
  vrfy := owsgMultiVrfy ht ht_pos G

/-- **Construction 2** (`const:PVD-OWSG`, `main.tex:1130-1140`): PKE with publicly-verifiable
deletion from any post-quantum PKE scheme `P` and any post-quantum one-way state generator `G`
with single-copy quantum verification key `vk := (φ_{x₀}, φ_{x₁})`. -/
noncomputable def pkePVDFromOWSG {pkLen skLen n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) :
    PKEWithPVD pkLen skLen (fun k ↦ m k + m k) (fun k ↦ ctLen k + n k) n where
  poly_pk := P.poly_pk
  poly_sk := P.poly_sk
  poly_vk := G.poly_m.add G.poly_m
  poly_ct := P.poly_ct.add G.poly_n
  poly_cert := G.poly_n
  gen := P.gen
  Seed k := (Fin (n k) → Bool) × (Fin (n k) → Bool)
  instFintype _ := inferInstance
  instDecEq _ := inferInstance
  encSample k := distinctPairs (n k)
  encSample_nonempty k := Finset.card_pos.mp (card_distinctPairs (G.n_pos k)).1
  encVk k p := tensorBits (G.state k p.1) (G.state k p.2)
  encVk_dm k p _ :=
    isDensityMatrix_tensorBits (G.isDensityMatrix_state k p.1) (G.isDensityMatrix_state k p.2)
  encCt k pk b p :=
    tensorBits (P.encMix k pk (bitXor p.1 p.2)) (pureState (deletionState p.1 p.2 b))
  encCt_dm k pk b _ hp :=
    isDensityMatrix_tensorBits (P.isDensityMatrix_encMix k pk _)
      (isDensityMatrix_pureState (norm_deletionState (mem_distinctPairs.mp hp) b))
  dec := pvdDecCircuit P.dec G.poly_n
  del := (QPTFamily.dropLeft P.poly_ct G.poly_n).measureQuantum
  vrfy := owsgVrfy G

/-! ### Correctness of Decryption and Deletion for `pkePVDFromOWSGMulti` -/

/-- Decryption correctness for `pkePVDFromOWSGMulti`. -/
theorem pke_pvd_owsg_multi_correctness_of_decryption {pkLen skLen n m t ctLen : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (ht_pos : ∀ k, 0 < t k)
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) (hP_corr : P.Correctness) :
    CorrectnessOfDecryption (pkePVDFromOWSGMulti ht ht_pos G P) := by
  intro b
  have hne (k : ℕ) : (distinctPairs (n k)).Nonempty :=
    Finset.card_pos.mp (card_distinctPairs (G.n_pos k)).1
  let err (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
    1 - P.decSuccessProb k (bitXor p.1 p.2)
  let best (k : ℕ) : (Fin (n k) → Bool) × (Fin (n k) → Bool) :=
    Classical.choose (Finset.exists_max_image (distinctPairs (n k)) (err k) (hne k))
  have hbest_max (k : ℕ) : ∀ p ∈ distinctPairs (n k), err k p ≤ err k (best k) :=
    (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (err k) (hne k))).2
  refine negligible_toNNReal_of_le (hP_corr fun k ↦ bitXor (best k).1 (best k).2) fun k ↦ ?_
  have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
    Nat.cast_pos.mpr (card_distinctPairs (G.n_pos k)).1
  have hdec_ge :
      ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k), P.decSuccessProb k (bitXor p.1 p.2) ≤
        (pkePVDFromOWSGMulti ht ht_pos G P).decSuccessProb k b := by
    rw [PKEWithPVD.decSuccessProb_eq_sum]
    simp_rw [PQPKE.decSuccessProb_eq_sum]
    have hgp : ∀ pk sk, (pkePVDFromOWSGMulti ht ht_pos G P).genProb k pk sk =
        P.genProb k pk sk := fun _ _ ↦ rfl
    simp_rw [hgp]
    simp only [pkePVDFromOWSGMulti]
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
    exact outcomeProb_pvdDecCircuit_ge P.dec G.poly_n k sk (P.isDensityMatrix_encMix k pk _)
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

/-- **Deletion correctness** (`def:correctness-deletion`, `main.tex:1148`) for
`pkePVDFromOWSGMulti`: follows from `G.correctness` and `acceptProb_owsgMultiVrfy`. -/
theorem pke_pvd_owsg_multi_correctness_of_deletion {pkLen skLen n m t ctLen : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (ht_pos : ∀ k, 0 < t k)
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) :
    CorrectnessOfDeletion (pkePVDFromOWSGMulti ht ht_pos G P) := by
  intro b
  refine negligible_toNNReal_of_le
    (negligible_toNNReal_const_mul (show (0 : ℝ) ≤ 2 by norm_num) G.correctness) fun k ↦ ?_
  have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
    Nat.cast_pos.mpr (card_distinctPairs (G.n_pos k)).1
  have hdel_eq :
      (pkePVDFromOWSGMulti ht ht_pos G P).delSuccessProb k b =
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ((1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.1 + (1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.2) := by
    rw [PKEWithPVD.delSuccessProb_eq_sum]
    have hgp : ∀ pk sk, (pkePVDFromOWSGMulti ht ht_pos G P).genProb k pk sk =
        P.genProb k pk sk := fun _ _ ↦ rfl
    simp_rw [hgp]
    simp only [pkePVDFromOWSGMulti, QPTFamily.measureQuantum_circuit, QPTFamily.dropLeft_circuit]
    have hper (pk : Fin (pkLen k) → Bool) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool))
        (hp : p ∈ distinctPairs (n k)) :
        ∑ π : Fin (n k) → Bool,
            ((QCircuit.dropLeft (ctLen k) (n k)).measureQuantum).outcomeProb
                (tensorBits (P.encMix k pk (bitXor p.1 p.2))
                  (pureState (deletionState p.1 p.2 b))) π *
              ((owsgMultiVrfy ht ht_pos G).circuit k).acceptProb
                (tensorBits
                  (tensorBits (tensorPower (t k) (G.state k p.1))
                    (tensorPower (t k) (G.state k p.2))) (pureState (ket π))) =
          (1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.1 + (1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.2 := by
      have hne : p.1 ≠ p.2 := mem_distinctPairs.mp hp
      have hterm (π : Fin (n k) → Bool) :
          ((QCircuit.dropLeft (ctLen k) (n k)).measureQuantum).outcomeProb
              (tensorBits (P.encMix k pk (bitXor p.1 p.2))
                (pureState (deletionState p.1 p.2 b))) π *
            ((owsgMultiVrfy ht ht_pos G).circuit k).acceptProb
              (tensorBits
                (tensorBits (tensorPower (t k) (G.state k p.1))
                  (tensorPower (t k) (G.state k p.2))) (pureState (ket π))) =
            if π = p.1 ∨ π = p.2 then (1 / 2 : ℝ) * G.pAccept k p.1 p.2 π else 0 := by
        rw [QCircuit.outcomeProb_measureQuantum,
          QCircuit.evalChannel_dropLeft (P.isDensityMatrix_encMix k pk _),
          pureState_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq, computational_measure_deletionState hne b π,
          acceptProb_owsgMultiVrfy ht ht_pos G k p.1 p.2 π]
        split_ifs <;> ring
      simp_rw [hterm]
      have hfilt : (Finset.univ.filter fun π : Fin (n k) → Bool ↦ π = p.1 ∨ π = p.2) =
          {p.1, p.2} := by ext π; simp
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
    have hinner (pk : Fin (pkLen k) → Bool) :
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ∑ π : Fin (n k) → Bool,
              ((QCircuit.dropLeft (ctLen k) (n k)).measureQuantum).outcomeProb
                  (tensorBits (P.encMix k pk (bitXor p.1 p.2))
                    (pureState (deletionState p.1 p.2 b))) π *
                ((owsgMultiVrfy ht ht_pos G).circuit k).acceptProb
                  (tensorBits
                    (tensorBits (tensorPower (t k) (G.state k p.1))
                      (tensorPower (t k) (G.state k p.2))) (pureState (ket π))) =
          ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              ((1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.1 + (1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.2) := by
      congr 1
      exact Finset.sum_congr rfl fun p hp ↦ hper pk p hp
    simp_rw [hinner, ← Finset.sum_mul, P.sum_genProb k, one_mul]
  rw [hdel_eq]
  have hp1_ge (x₀ x₁ : Fin (n k) → Bool) : G.verProb k x₀ x₀ ≤ G.pAccept k x₀ x₁ x₀ := by
    rw [← G.w0_add_w1, OneWayStateGenerator.w0_eq_verProb]
    linarith [G.w1_nonneg k x₀ x₁ x₀]
  have hp2_ge (x₀ x₁ : Fin (n k) → Bool) : G.verProb k x₁ x₁ ≤ G.pAccept k x₀ x₁ x₁ := by
    rw [OneWayStateGenerator.pAccept_eq_verProb]
    nlinarith [G.verProb_nonneg k x₁ x₀, G.verProb_le_one k x₁ x₁]
  have h1_sub :
      1 - ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ((1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.1 + (1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.2) ≤
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ((1 / 2 : ℝ) * (1 - G.verProb k p.1 p.1) +
              (1 / 2 : ℝ) * (1 - G.verProb k p.2 p.2)) := by
    have h1 :
        1 - ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              ((1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.1 + (1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.2) =
          ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              (1 - ((1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.1 +
                (1 / 2 : ℝ) * G.pAccept k p.1 p.2 p.2)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
        inv_mul_cancel₀ (ne_of_gt hcard_pos)]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
    linarith [hp1_ge p.1 p.2, hp2_ge p.1 p.2]
  have hnn (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
      0 ≤ (1 / 2 : ℝ) * (1 - G.verProb k p.1 p.1) + (1 / 2 : ℝ) * (1 - G.verProb k p.2 p.2) := by
    linarith [G.verProb_le_one k p.1 p.1, G.verProb_le_one k p.2 p.2]
  have hsum_le :
      ∑ p ∈ distinctPairs (n k),
          ((1 / 2 : ℝ) * (1 - G.verProb k p.1 p.1) + (1 / 2 : ℝ) * (1 - G.verProb k p.2 p.2)) ≤
        ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) *
          (1 - (1 / (2 : ℝ) ^ n k) * ∑ x : Fin (n k) → Bool, G.verProb k x x) := by
    calc
      _ ≤ ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool),
            ((1 / 2 : ℝ) * (1 - G.verProb k p.1 p.1) +
              (1 / 2 : ℝ) * (1 - G.verProb k p.2 p.2)) :=
        Finset.sum_le_univ_sum_of_nonneg hnn
      _ = ((2 : ℝ) ^ n k) * ∑ x : Fin (n k) → Bool, (1 - G.verProb k x x) := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
        ring
      _ = ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) *
            (1 - (1 / (2 : ℝ) ^ n k) * ∑ x : Fin (n k) → Bool, G.verProb k x x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n k := by positivity
        field_simp [ne_of_gt hpos]
  have hw_le := (card_distinctPairs (G.n_pos k)).2
  calc
    1 - ((distinctPairs (n k)).card : ℝ)⁻¹ * _
      ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ((1 / 2 : ℝ) * (1 - G.verProb k p.1 p.1) + (1 / 2 : ℝ) * (1 - G.verProb k p.2 p.2)) :=
        h1_sub
    _ ≤ (2 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k)) *
          (((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) *
            (1 - (1 / (2 : ℝ) ^ n k) * ∑ x : Fin (n k) → Bool, G.verProb k x x)) :=
        mul_le_mul hw_le hsum_le (Finset.sum_nonneg fun p _ ↦ hnn p) (by positivity)
    _ = 2 * (1 - (1 / (2 : ℝ) ^ n k) * ∑ x : Fin (n k) → Bool, G.verProb k x x) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n k * (2 : ℝ) ^ n k := by positivity
        field_simp [ne_of_gt hpos]

/-! ### Embedding PKE into `OWSGQuantumOp` -/

/-- Four-argument `OWSGQuantumOp` induced by a PKE scheme `P` on verification-key width `vkW`:
maps `(z, φ₀, φ₁, ψ)` to `((pk, (φ₀, φ₁)), (Enc(pk, z), ψ))`. -/
noncomputable def pkeOWSGOp {pkLen skLen n vkW ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen n ctLen) (hvk : PolynomiallyBounded vkW) :
    OWSGQuantumOp n vkW (fun k ↦ (pkLen k + (vkW k + vkW k)) + (ctLen k + n k)) :=
  let raw : OWSGQuantumOp n vkW (fun k ↦ (((pkLen k + ctLen k) + vkW k) + vkW k) + n k) :=
    ((P.genEncOp.tensor (QPTFamily.id hvk)).tensor (QPTFamily.id hvk)).tensor
      (QPTFamily.id P.poly_msg)
  raw.relabelOutQ (fun k ↦ pvdToOwfPerm (pkLen k) (ctLen k) (vkW k) (n k))

/-- Exact channel output of `pkeOWSGOp P hvk` on `owsgInput z φ₀ φ₁ ρ`. -/
theorem evalChannel_pkeOWSGOp {pkLen skLen n vkW ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen n ctLen) (hvk : PolynomiallyBounded vkW) (k : ℕ)
    (z : Fin (n k) → Bool) (φ₀ φ₁ : Matrix (Fin (vkW k) → Bool) (Fin (vkW k) → Bool) ℂ)
    (ρ : Matrix (Fin (n k) → Bool) (Fin (n k) → Bool) ℂ) :
    ((pkeOWSGOp P hvk).circuit k).evalChannel (owsgInput z φ₀ φ₁ ρ) =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
        tensorBits
          (tensorBits (pureState (ket pk)) (tensorBits φ₀ φ₁))
          (tensorBits (P.encMix k pk z) ρ) := by
  unfold pkeOWSGOp
  rw [owsgInput_eq_tensorBits]
  simp only [QPTFamily.relabelOutQ_circuit, QPTFamily.tensor_circuit, QPTFamily.id_circuit]
  rw [QCircuit.evalChannel_relabelOutQ, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
    P.evalChannel_genEncOp, QCircuit.evalChannel_id, QCircuit.evalChannel_id,
    QCircuit.evalChannel_id]
  exact matrix_of_pvdToOwfPerm_genEncState (vkW := vkW) P k z φ₀ φ₁ ρ

/-- Standard post-quantum IND-CPA of `P` implies `SemanticSecureOWSGOpOnStateGen G (pkeOWSGOp P)`
for every polynomial copy count `t(λ)`. -/
theorem semanticSecureOWSGOpOnStateGen_pkeOWSGOp {pkLen skLen n m t ctLen : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (G : OneWayStateGenerator n m)
    (P : PQPKE pkLen skLen n ctLen) (hP_sem : P.SemanticSecure) :
    SemanticSecureOWSGOpOnStateGen G (pkeOWSGOp P (G.poly_m.mul ht)) := by
  intro B z x₀ x₁ x
  let prep0 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) :=
    QPTFamily.prepTensorPower ht ((QPTFamily.constPrep G.poly_n x₀).comp G.stateGen)
  let prep1 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) :=
    QPTFamily.prepTensorPower ht ((QPTFamily.constPrep G.poly_n x₁).comp G.stateGen)
  let slotRaw : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 0)
      (fun k ↦ (((pkLen k + ctLen k) + m k * t k) + m k * t k) + n k) :=
    ((((QPTFamily.id (P.poly_pk.add P.poly_ct)).tensor prep0).tensor prep1).tensor
      (QPTFamily.constPrep P.poly_msg x)).relabelIn
      (fun k ↦ finCongr (show pkLen k + ctLen k = (((pkLen k + ctLen k) + 0) + 0) + 0 by omega))
  let slot : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 0)
      (fun k ↦ (pkLen k + (m k * t k + m k * t k)) + (ctLen k + n k)) :=
    slotRaw.relabelOutQ (fun k ↦ pvdToOwfPerm (pkLen k) (ctLen k) (m k * t k) (n k))
  let B' : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 1) (fun _ ↦ 0) := slot.comp B
  have hB'_eq (k : ℕ) (zVal : Fin (n k) → Bool) :
      (B'.circuit k).acceptProb (P.genEncState k zVal) =
        (B.circuit k).acceptProb
          (((pkeOWSGOp P (G.poly_m.mul ht)).circuit k).evalChannel
            (owsgInput zVal (tensorPower (t k) (G.state k (x₀ k)))
              (tensorPower (t k) (G.state k (x₁ k))) (pureState (ket (x k))))) := by
    have hslot :
        (slot.circuit k).evalChannel (P.genEncState k zVal) =
          ((pkeOWSGOp P (G.poly_m.mul ht)).circuit k).evalChannel
            (owsgInput zVal (tensorPower (t k) (G.state k (x₀ k)))
              (tensorPower (t k) (G.state k (x₁ k))) (pureState (ket (x k)))) := by
      rw [evalChannel_pkeOWSGOp]
      simp only [slot, slotRaw, prep0, prep1, QPTFamily.relabelOutQ_circuit,
        QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit, QPTFamily.id_circuit,
        QPTFamily.prepTensorPower_circuit, QPTFamily.comp_circuit, QPTFamily.constPrep_circuit]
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
        QCircuit.evalChannel_prepTensorPower, QCircuit.evalChannel_prepTensorPower,
        QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep,
        QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep, QCircuit.evalChannel_constPrep]
      simp_rw [← OneWayStateGenerator.state_eq_evalChannel]
      exact matrix_of_pvdToOwfPerm_genEncState (vkW := fun k ↦ m k * t k) P k zVal
        (tensorPower (t k) (G.state k (x₀ k))) (tensorPower (t k) (G.state k (x₁ k)))
        (pureState (ket (x k)))
    simp only [B', QPTFamily.comp_circuit]
    rw [QCircuit.acceptProb_comp, hslot]
  refine negligible_toNNReal_of_le (hP_sem B' z fun k ↦ bitZero (n k)) fun k ↦ ?_
  rw [hB'_eq k (z k), hB'_eq k (bitZero (n k))]

/-! ### Semantic Security and Everlasting Certified Deletion for `pkePVDFromOWSGMulti` -/

/-- **Semantic security** of `pkePVDFromOWSGMulti`: hybrid replacement of `Enc(pk, x₀ ⊕ x₁)` by
`Enc(pk, 0^n)` (via IND-CPA + `prepDeletionState`), followed by `dsReverse_prob_ge`, `G.security`,
and `G.correctness`. -/
theorem pke_pvd_owsg_multi_semantic_security {pkLen skLen n m t ctLen : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (ht_pos : ∀ k, 0 < t k)
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) (hP_sem : P.SemanticSecure) :
    SemanticSecurePKEWithPVD (pkePVDFromOWSGMulti ht ht_pos G P) := by
  intro A
  let A_owsg : QPTFamily (fun k ↦ (((pkLen k + ctLen k) + m k * t k) + m k * t k) + n k)
      (fun _ ↦ 1) (fun _ ↦ 0) :=
    A.relabelIn (fun k ↦ (pvdToOwfPerm (pkLen k) (ctLen k) (m k * t k) (n k)).symm)
  have hA_owsg (k : ℕ) (z : Fin (n k) → Bool)
      (φ₀ φ₁ : Matrix (Fin (m k * t k) → Bool) (Fin (m k * t k) → Bool) ℂ)
      (ρ : Matrix (Fin (n k) → Bool) (Fin (n k) → Bool) ℂ) :
      (A_owsg.circuit k).acceptProb
          (tensorBits (tensorBits (tensorBits (P.genEncState k z) φ₀) φ₁) ρ) =
        (A.circuit k).acceptProb
          (((pkeOWSGOp P (G.poly_m.mul ht)).circuit k).evalChannel (owsgInput z φ₀ φ₁ ρ)) := by
    rw [evalChannel_pkeOWSGOp]
    simp only [A_owsg, QPTFamily.relabelIn_circuit]
    rw [QCircuit.acceptProb_eq_outcomeProb, outcomeProb_relabelIn,
      ← QCircuit.acceptProb_eq_outcomeProb]
    congr 1
    exact matrix_of_pvdToOwfPerm_genEncState (vkW := fun k ↦ m k * t k) P k z φ₀ φ₁ ρ
  have hreal_eq (k : ℕ) (b : Bool) :
      (A.circuit k).acceptProb ((pkePVDFromOWSGMulti ht ht_pos G P).encDist k b) =
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            (A_owsg.circuit k).acceptProb
              (tensorBits (tensorBits (tensorBits (P.genEncState k (bitXor p.1 p.2))
                (tensorPower (t k) (G.state k p.1))) (tensorPower (t k) (G.state k p.2)))
                (pureState (deletionState p.1 p.2 b))) := by
    have hdist :
        (pkePVDFromOWSGMulti ht ht_pos G P).encDist k b =
          ((((distinctPairs (n k)).card : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ p ∈ distinctPairs (n k),
              ((pkeOWSGOp P (G.poly_m.mul ht)).circuit k).evalChannel
                (owsgInput (bitXor p.1 p.2) (tensorPower (t k) (G.state k p.1))
                  (tensorPower (t k) (G.state k p.2)) (pureState (deletionState p.1 p.2 b))) := by
      rw [PKEWithPVD.encDist_eq_sum]
      have hgp : ∀ pk sk, (pkePVDFromOWSGMulti ht ht_pos G P).genProb k pk sk =
          P.genProb k pk sk := fun _ _ ↦ rfl
      simp_rw [hgp]
      simp only [pkePVDFromOWSGMulti]
      simp_rw [evalChannel_pkeOWSGOp]
      set w : ℂ := ((((distinctPairs (n k)).card : ℝ)⁻¹ : ℝ) : ℂ)
      have hw_eq : ((((distinctPairs (n k)).card : ℝ) : ℂ)⁻¹) = w := by
        dsimp only [w]; rw [Complex.ofReal_inv]
      simp_rw [hw_eq]
      set T : (Fin (pkLen k) → Bool) → (Fin (n k) → Bool) × (Fin (n k) → Bool) →
          Matrix (Fin ((pkLen k + (m k * t k + m k * t k)) + (ctLen k + n k)) → Bool)
            (Fin ((pkLen k + (m k * t k + m k * t k)) + (ctLen k + n k)) → Bool) ℂ :=
        fun pk p ↦ tensorBits
          (tensorBits (pureState (ket pk))
            (tensorBits (tensorPower (t k) (G.state k p.1)) (tensorPower (t k) (G.state k p.2))))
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
    rw [hdist, QCircuit.acceptProb_eq_outcomeProb, Finset.smul_sum,
      QCircuit.outcomeProb_sum (p := fun _ ↦ ((distinctPairs (n k)).card : ℝ)⁻¹),
      ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← QCircuit.acceptProb_eq_outcomeProb]
    exact (hA_owsg k _ _ _ _).symm
  let ρpre (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
      Matrix (Fin (((pkLen k + ctLen k) + m k * t k) + m k * t k) → Bool)
        (Fin (((pkLen k + ctLen k) + m k * t k) + m k * t k) → Bool) ℂ :=
    tensorBits (tensorBits (P.genEncState k (bitZero (n k)))
      (tensorPower (t k) (G.state k p.1))) (tensorPower (t k) (G.state k p.2))
  let mid (k : ℕ) (b : Bool) : ℝ :=
    ((distinctPairs (n k)).card : ℝ)⁻¹ *
      ∑ p ∈ distinctPairs (n k),
        (A_owsg.circuit k).acceptProb (tensorBits (ρpre k p) (pureState (deletionState p.1 p.2 b)))
  -- Step 1: Replace `Enc(pk, x₀ ⊕ x₁)` by `Enc(pk, 0^{n(k)})` via IND-CPA of `P`.
  have hstep1 (b : Bool) : Negligible fun k ↦ Real.toNNReal
      |(A.circuit k).acceptProb ((pkePVDFromOWSGMulti ht ht_pos G P).encDist k b) - mid k b| := by
    have hne (k : ℕ) : (distinctPairs (n k)).Nonempty :=
      Finset.card_pos.mp (card_distinctPairs (G.n_pos k)).1
    let gap (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      |(A_owsg.circuit k).acceptProb
          (tensorBits (tensorBits (tensorBits (P.genEncState k (bitXor p.1 p.2))
            (tensorPower (t k) (G.state k p.1))) (tensorPower (t k) (G.state k p.2)))
            (pureState (deletionState p.1 p.2 b))) -
       (A_owsg.circuit k).acceptProb (tensorBits (ρpre k p) (pureState (deletionState p.1 p.2 b)))|
    let best (k : ℕ) : (Fin (n k) → Bool) × (Fin (n k) → Bool) :=
      Classical.choose (Finset.exists_max_image (distinctPairs (n k)) (gap k) (hne k))
    have hbest_mem (k : ℕ) : best k ∈ distinctPairs (n k) :=
      (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (gap k) (hne k))).1
    have hbest_max (k : ℕ) : ∀ p ∈ distinctPairs (n k), gap k p ≤ gap k (best k) :=
      (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (gap k) (hne k))).2
    let prep0 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) :=
      QPTFamily.prepTensorPower ht
        ((QPTFamily.constPrep G.poly_n fun k ↦ (best k).1).comp G.stateGen)
    let prep1 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) :=
      QPTFamily.prepTensorPower ht
        ((QPTFamily.constPrep G.poly_n fun k ↦ (best k).2).comp G.stateGen)
    let prepD : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 0)
        (fun k ↦ (((pkLen k + ctLen k) + m k * t k) + m k * t k) + n k) :=
      ((((QPTFamily.id (P.poly_pk.add P.poly_ct)).tensor prep0).tensor prep1).tensor
          (QPTFamily.prepDeletionState G.poly_n (fun k ↦ (best k).1) (fun k ↦ (best k).2)
            (fun k ↦ mem_distinctPairs.mp (hbest_mem k)) (fun _ ↦ b))).relabelIn
        (fun k ↦ finCongr (show pkLen k + ctLen k = (((pkLen k + ctLen k) + 0) + 0) + 0 by omega))
    let D : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 1) (fun _ ↦ 0) := prepD.comp A_owsg
    have hD_eq (k : ℕ) (zVal : Fin (n k) → Bool) :
        (D.circuit k).acceptProb (P.genEncState k zVal) =
          (A_owsg.circuit k).acceptProb
            (tensorBits (tensorBits (tensorBits (P.genEncState k zVal)
              (tensorPower (t k) (G.state k (best k).1)))
              (tensorPower (t k) (G.state k (best k).2)))
              (pureState (deletionState (best k).1 (best k).2 b))) := by
      have hprep :
          (prepD.circuit k).evalChannel (P.genEncState k zVal) =
            tensorBits (tensorBits (tensorBits (P.genEncState k zVal)
              (tensorPower (t k) (G.state k (best k).1)))
              (tensorPower (t k) (G.state k (best k).2)))
              (pureState (deletionState (best k).1 (best k).2 b)) := by
        simp only [prepD, prep0, prep1, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
          QPTFamily.id_circuit, QPTFamily.prepTensorPower_circuit, QPTFamily.comp_circuit,
          QPTFamily.constPrep_circuit, QPTFamily.prepDeletionState_circuit]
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
          QCircuit.evalChannel_prepTensorPower, QCircuit.evalChannel_prepTensorPower,
          QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep,
          QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep,
          QCircuit.evalChannel_prepDeletionState]
        rfl
      simp only [D, QPTFamily.comp_circuit]
      rw [QCircuit.acceptProb_comp, hprep]
    refine negligible_toNNReal_of_le (hP_sem D (fun k ↦ bitXor (best k).1 (best k).2)
      (fun k ↦ bitZero (n k))) fun k ↦ ?_
    rw [hD_eq k (bitXor (best k).1 (best k).2), hD_eq k (bitZero (n k)), hreal_eq k b]
    dsimp only [mid, ρpre]
    have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
      Nat.cast_pos.mpr (card_distinctPairs (G.n_pos k)).1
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
  -- Step 2: `|mid k false - mid k true|` is negligible via `dsReverse_prob_ge` + `G.security` +
  -- `G.correctness`.
  have hstep2 : Negligible fun k ↦ Real.toNNReal |mid k false - mid k true| := by
    let p₀ (k : ℕ) (x₀ : Fin (n k) → Bool) : ℝ :=
      (1 / (2 : ℝ) ^ n k) *
        ∑ x₁ : Fin (n k) → Bool,
          ∑ x' : Fin (n k) → Bool,
            (A_owsg.dsReverse.circuit k).outcomeProb
              (tensorBits (ρpre k (x₀, x₁)) (pureState (ket x₀))) x' * G.verProb k x' x₁
    let p₁ (k : ℕ) (x₁ : Fin (n k) → Bool) : ℝ :=
      (1 / (2 : ℝ) ^ n k) *
        ∑ x₀ : Fin (n k) → Bool,
          ∑ x' : Fin (n k) → Bool,
            (A_owsg.dsReverse.circuit k).outcomeProb
              (tensorBits (ρpre k (x₀, x₁)) (pureState (ket x₁))) x' * G.verProb k x' x₀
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
    let prepZero : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ pkLen k + ctLen k) :=
      (QPTFamily.constPrep G.poly_n fun k ↦ bitZero (n k)).comp P.genEncOp
    have hprepZero (k : ℕ) :
        (prepZero.circuit k).evalChannel (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
          P.genEncState k (bitZero (n k)) := by
      simp only [prepZero, QPTFamily.comp_circuit, QPTFamily.constPrep_circuit]
      rw [QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep, P.evalChannel_genEncOp]
    let prepX0 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) :=
      QPTFamily.prepTensorPower ht ((QPTFamily.constPrep G.poly_n x₀Star).comp G.stateGen)
    let prepX1 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) :=
      QPTFamily.prepTensorPower ht ((QPTFamily.constPrep G.poly_n x₁Star).comp G.stateGen)
    let slot0 : QPTFamily (fun k ↦ m k * t k) (fun _ ↦ 0)
        (fun k ↦ (((pkLen k + ctLen k) + m k * t k) + m k * t k) + n k) :=
      (((prepZero.tensor prepX0).tensor (QPTFamily.id (G.poly_m.mul ht))).tensor
          (QPTFamily.constPrep G.poly_n x₀Star)).relabelIn
        (fun k ↦ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega))
    let slot1 : QPTFamily (fun k ↦ m k * t k) (fun _ ↦ 0)
        (fun k ↦ (((pkLen k + ctLen k) + m k * t k) + m k * t k) + n k) :=
      (((prepZero.tensor (QPTFamily.id (G.poly_m.mul ht))).tensor prepX1).tensor
          (QPTFamily.constPrep G.poly_n x₁Star)).relabelIn
        (fun k ↦ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega))
    let I₀ : QPTFamily (fun k ↦ m k * t k) n (fun _ ↦ 0) := slot0.comp A_owsg.dsReverse
    let I₁ : QPTFamily (fun k ↦ m k * t k) n (fun _ ↦ 0) := slot1.comp A_owsg.dsReverse
    have hI0_eq (k : ℕ) (x₁ x' : Fin (n k) → Bool) :
        (I₀.circuit k).outcomeProb (tensorPower (t k) (G.state k x₁)) x' =
          (A_owsg.dsReverse.circuit k).outcomeProb
            (tensorBits (ρpre k (x₀Star k, x₁)) (pureState (ket (x₀Star k)))) x' := by
      have hslot : (slot0.circuit k).evalChannel (tensorPower (t k) (G.state k x₁)) =
          tensorBits (ρpre k (x₀Star k, x₁)) (pureState (ket (x₀Star k))) := by
        simp only [slot0, prepX0, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
          QPTFamily.prepTensorPower_circuit, QPTFamily.comp_circuit, QPTFamily.constPrep_circuit,
          QPTFamily.id_circuit]
        rw [evalChannel_relabelIn]
        have hpad :
            Matrix.of (fun u v ↦ (tensorPower (t k) (G.state k x₁))
              (u ∘ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega))
              (v ∘ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega))) =
            tensorBits (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
              (1 : Matrix (Fin 0 → Bool) _ ℂ)) (tensorPower (t k) (G.state k x₁)))
              (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
          ext u v
          have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
          simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
          rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, one_mul,
            mul_one]
          have hu : u ∘ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega) =
              (splitBits (0 + 0) (m k * t k) (splitBits ((0 + 0) + m k * t k) 0 u).1).2 :=
            funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
          have hv : v ∘ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega) =
              (splitBits (0 + 0) (m k * t k) (splitBits ((0 + 0) + m k * t k) 0 v).1).2 :=
            funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
          rw [hu, hv]
        rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
          QCircuit.evalChannel_tensor_tensorBits, hprepZero, QCircuit.evalChannel_prepTensorPower,
          QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep, QCircuit.evalChannel_id]
        rfl
      simp only [I₀, QPTFamily.comp_circuit]
      rw [QCircuit.outcomeProb_comp, hslot]
    have hI1_eq (k : ℕ) (x₀ x' : Fin (n k) → Bool) :
        (I₁.circuit k).outcomeProb (tensorPower (t k) (G.state k x₀)) x' =
          (A_owsg.dsReverse.circuit k).outcomeProb
            (tensorBits (ρpre k (x₀, x₁Star k)) (pureState (ket (x₁Star k)))) x' := by
      have hslot : (slot1.circuit k).evalChannel (tensorPower (t k) (G.state k x₀)) =
          tensorBits (ρpre k (x₀, x₁Star k)) (pureState (ket (x₁Star k))) := by
        simp only [slot1, prepX1, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
          QPTFamily.id_circuit, QPTFamily.prepTensorPower_circuit, QPTFamily.comp_circuit,
          QPTFamily.constPrep_circuit]
        rw [evalChannel_relabelIn]
        have hpad :
            Matrix.of (fun u v ↦ (tensorPower (t k) (G.state k x₀))
              (u ∘ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega))
              (v ∘ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega))) =
            tensorBits (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
              (tensorPower (t k) (G.state k x₀))) (1 : Matrix (Fin 0 → Bool) _ ℂ))
              (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
          ext u v
          have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
          simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
          rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, mul_one,
            mul_one]
          have hu : u ∘ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega) =
              (splitBits 0 (m k * t k) (splitBits (0 + m k * t k) 0
                (splitBits ((0 + m k * t k) + 0) 0 u).1).1).2 :=
            funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
          have hv : v ∘ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega) =
              (splitBits 0 (m k * t k) (splitBits (0 + m k * t k) 0
                (splitBits ((0 + m k * t k) + 0) 0 v).1).1).2 :=
            funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
          rw [hu, hv]
        rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
          QCircuit.evalChannel_tensor_tensorBits, hprepZero, QCircuit.evalChannel_id,
          QCircuit.evalChannel_prepTensorPower, QCircuit.evalChannel_comp,
          QCircuit.evalChannel_constPrep]
        rfl
      simp only [I₁, QPTFamily.comp_circuit]
      rw [QCircuit.outcomeProb_comp, hslot]
    have hnegl_p0 : Negligible fun k ↦ Real.toNNReal (p₀ k (x₀Star k)) := by
      refine negligible_toNNReal_of_le (G.security t ht I₀) fun k ↦ ?_
      dsimp only [p₀]
      refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun x₁ _ ↦
        Finset.sum_congr rfl fun x' _ ↦
          congrArg (· * G.verProb k x' x₁) (hI0_eq k x₁ x').symm))
    have hnegl_p1 : Negligible fun k ↦ Real.toNNReal (p₁ k (x₁Star k)) := by
      refine negligible_toNNReal_of_le (G.security t ht I₁) fun k ↦ ?_
      dsimp only [p₁]
      refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun x₀ _ ↦
        Finset.sum_congr rfl fun x' _ ↦
          congrArg (· * G.verProb k x' x₀) (hI1_eq k x₀ x').symm))
    let errC (k : ℕ) : ℝ :=
      1 - (1 / (2 : ℝ) ^ n k) * ∑ x : Fin (n k) → Bool, G.verProb k x x
    have hnegl_tot : Negligible fun k ↦
        Real.toNNReal (Real.sqrt (8 * (p₀ k (x₀Star k) + p₁ k (x₁Star k) + 2 * errC k))) :=
      negligible_toNNReal_sqrt
        (negligible_toNNReal_const_mul (by norm_num)
          (negligible_toNNReal_add (negligible_toNNReal_add hnegl_p0 hnegl_p1)
            (negligible_toNNReal_const_mul (by norm_num) G.correctness)))
    refine negligible_toNNReal_of_le hnegl_tot fun k ↦ ?_
    have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
      Nat.cast_pos.mpr (card_distinctPairs (G.n_pos k)).1
    have hw_le := (card_distinctPairs (G.n_pos k)).2
    have hρpre_dm (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : IsDensityMatrix (ρpre k p) :=
      isDensityMatrix_tensorBits
        (isDensityMatrix_tensorBits (P.isDensityMatrix_genEncState k (bitZero (n k)))
          (isDensityMatrix_tensorPower (t k) (G.isDensityMatrix_state k p.1)))
        (isDensityMatrix_tensorPower (t k) (G.isDensityMatrix_state k p.2))
    let Δ (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      (A_owsg.circuit k).acceptProb
          (tensorBits (ρpre k p) (pureState (deletionState p.1 p.2 false))) -
      (A_owsg.circuit k).acceptProb
          (tensorBits (ρpre k p) (pureState (deletionState p.1 p.2 true)))
    have hmid_diff :
        mid k false - mid k true =
          ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), Δ p := by
      dsimp only [mid, Δ]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hcs :
        (mid k false - mid k true) ^ 2 ≤
          ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), (Δ p) ^ 2 := by
      rw [hmid_diff, mul_pow]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (distinctPairs (n k)) (fun _ ↦ (1 : ℝ)) Δ
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
      calc
        (((distinctPairs (n k)).card : ℝ)⁻¹) ^ 2 * (∑ p ∈ distinctPairs (n k), Δ p) ^ 2
          ≤ (((distinctPairs (n k)).card : ℝ)⁻¹) ^ 2 *
              (((distinctPairs (n k)).card : ℝ) * ∑ p ∈ distinctPairs (n k), (Δ p) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), (Δ p) ^ 2 := by
            field_simp [ne_of_gt hcard_pos]
    -- Bound each `(Δ p)^2` via `dsReverse_prob_ge` and OWSG correctness.
    let B0 (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      ∑ x' : Fin (n k) → Bool,
        (A_owsg.dsReverse.circuit k).outcomeProb
          (tensorBits (ρpre k p) (pureState (ket p.1))) x' * G.verProb k x' p.2
    let B1 (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      ∑ x' : Fin (n k) → Bool,
        (A_owsg.dsReverse.circuit k).outcomeProb
          (tensorBits (ρpre k p) (pureState (ket p.2))) x' * G.verProb k x' p.1
    have hds (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k)) :
        (Δ p) ^ 2 ≤ 4 * (B0 p + B1 p + (1 - G.verProb k p.2 p.2) + (1 - G.verProb k p.1 p.1)) := by
      have hrev := QCircuit.dsReverse_prob_ge (A_owsg.circuit k) (hρpre_dm p)
        (mem_distinctPairs.mp hp)
      have hdm0 := isDensityMatrix_tensorBits (hρpre_dm p)
        (isDensityMatrix_pureState (norm_ket p.1))
      have hdm1 := isDensityMatrix_tensorBits (hρpre_dm p)
        (isDensityMatrix_pureState (norm_ket p.2))
      have hle0 :
          (QCircuit.dsReverse (A_owsg.circuit k)).outcomeProb
              (tensorBits (ρpre k p) (pureState (ket p.1))) p.2 ≤
            B0 p + (1 - G.verProb k p.2 p.2) := by
        rw [← QPTFamily.dsReverse_circuit]
        have hprob_le1 : (A_owsg.dsReverse.circuit k).outcomeProb
            (tensorBits (ρpre k p) (pureState (ket p.1))) p.2 ≤ 1 :=
          (A_owsg.dsReverse.circuit k).outcomeProb_le_one hdm0 p.2
        have hterm_le :
            (A_owsg.dsReverse.circuit k).outcomeProb
                (tensorBits (ρpre k p) (pureState (ket p.1))) p.2 * G.verProb k p.2 p.2 ≤ B0 p :=
          Finset.single_le_sum
            (fun x' _ ↦ mul_nonneg
              ((A_owsg.dsReverse.circuit k).outcomeProb_nonneg hdm0.posSemidef x')
              (G.verProb_nonneg k x' p.2))
            (Finset.mem_univ p.2)
        nlinarith [G.verProb_le_one k p.2 p.2]
      have hle1 :
          (QCircuit.dsReverse (A_owsg.circuit k)).outcomeProb
              (tensorBits (ρpre k p) (pureState (ket p.2))) p.1 ≤
            B1 p + (1 - G.verProb k p.1 p.1) := by
        rw [← QPTFamily.dsReverse_circuit]
        have hprob_le1 : (A_owsg.dsReverse.circuit k).outcomeProb
            (tensorBits (ρpre k p) (pureState (ket p.2))) p.1 ≤ 1 :=
          (A_owsg.dsReverse.circuit k).outcomeProb_le_one hdm1 p.1
        have hterm_le :
            (A_owsg.dsReverse.circuit k).outcomeProb
                (tensorBits (ρpre k p) (pureState (ket p.2))) p.1 * G.verProb k p.1 p.1 ≤ B1 p :=
          Finset.single_le_sum
            (fun x' _ ↦ mul_nonneg
              ((A_owsg.dsReverse.circuit k).outcomeProb_nonneg hdm1.posSemidef x')
              (G.verProb_nonneg k x' p.1))
            (Finset.mem_univ p.1)
        nlinarith [G.verProb_le_one k p.1 p.1]
      change (Δ p) ^ 2 ≤ _
      linarith
    have hterm_nn (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
        0 ≤ B0 p + B1 p + (1 - G.verProb k p.2 p.2) + (1 - G.verProb k p.1 p.1) := by
      have h0 : 0 ≤ B0 p := Finset.sum_nonneg fun x' _ ↦ mul_nonneg
        ((A_owsg.dsReverse.circuit k).outcomeProb_nonneg
          (isDensityMatrix_tensorBits (hρpre_dm p)
            (isDensityMatrix_pureState (norm_ket p.1))).posSemidef x')
        (G.verProb_nonneg k x' p.2)
      have h1 : 0 ≤ B1 p := Finset.sum_nonneg fun x' _ ↦ mul_nonneg
        ((A_owsg.dsReverse.circuit k).outcomeProb_nonneg
          (isDensityMatrix_tensorBits (hρpre_dm p)
            (isDensityMatrix_pureState (norm_ket p.2))).posSemidef x')
        (G.verProb_nonneg k x' p.1)
      linarith [G.verProb_le_one k p.2 p.2, G.verProb_le_one k p.1 p.1]
    have hsum_le :
        ∑ p ∈ distinctPairs (n k),
            (B0 p + B1 p + (1 - G.verProb k p.2 p.2) + (1 - G.verProb k p.1 p.1)) ≤
          ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) *
            (p₀ k (x₀Star k) + p₁ k (x₁Star k) + 2 * errC k) := by
      calc
        _ ≤ ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool),
              (B0 p + B1 p + (1 - G.verProb k p.2 p.2) + (1 - G.verProb k p.1 p.1)) :=
          Finset.sum_le_univ_sum_of_nonneg hterm_nn
        _ = (∑ x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₀ k x₀) +
            (∑ x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₁ k x₁) +
            ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * (2 * errC k) := by
          simp_rw [Finset.sum_add_distrib]
          have hA : ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool), B0 p =
              ∑ x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₀ k x₀ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
            dsimp only [p₀, B0]
            rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
          have hB : ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool), B1 p =
              ∑ x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₁ k x₁ := by
            rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            dsimp only [p₁, B1]
            rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
          have hC1 : ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool), (1 - G.verProb k p.2 p.2) =
              ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * errC k := by
            rw [Fintype.sum_prod_type_right]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum,
              Finset.sum_sub_distrib, mul_one]
            dsimp only [errC]
            have hpos : (0 : ℝ) < (2 : ℝ) ^ n k := by positivity
            field_simp [ne_of_gt hpos]
          have hC2 : ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool), (1 - G.verProb k p.1 p.1) =
              ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * errC k := by
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum,
              Finset.sum_sub_distrib, mul_one]
            dsimp only [errC]
            have hpos : (0 : ℝ) < (2 : ℝ) ^ n k := by positivity
            field_simp [ne_of_gt hpos]
          rw [hA, hB, hC1, hC2]
          ring
        _ ≤ (∑ _x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₀ k (x₀Star k)) +
            (∑ _x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₁ k (x₁Star k)) +
            ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * (2 * errC k) := by
          refine add_le_add (add_le_add
            (Finset.sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left (hx0_max k x₀) (by positivity))
            (Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left (hx1_max k x₁) (by positivity)))
            le_rfl
        _ = ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) *
              (p₀ k (x₀Star k) + p₁ k (x₁Star k) + 2 * errC k) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
    have hsq_le :
        (mid k false - mid k true) ^ 2 ≤
          8 * (p₀ k (x₀Star k) + p₁ k (x₁Star k) + 2 * errC k) := by
      refine le_trans hcs ?_
      calc
        ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), (Δ p) ^ 2
          ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ *
              (4 * ∑ p ∈ distinctPairs (n k),
                (B0 p + B1 p + (1 - G.verProb k p.2 p.2) + (1 - G.verProb k p.1 p.1))) := by
            rw [Finset.mul_sum (s := distinctPairs (n k)) (a := (4 : ℝ))]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hds) (by positivity)
        _ ≤ (2 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k)) *
              (4 * (((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) *
                (p₀ k (x₀Star k) + p₁ k (x₁Star k) + 2 * errC k))) :=
            mul_le_mul hw_le (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
              (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ hterm_nn p)) (by positivity)
        _ = 8 * (p₀ k (x₀Star k) + p₁ k (x₁Star k) + 2 * errC k) := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ n k * (2 : ℝ) ^ n k := by positivity
            field_simp [ne_of_gt hpos]; ring
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  -- Triangle inequality across Step 1(false) + Step 2 + Step 1(true).
  refine negligible_toNNReal_of_le
    (negligible_toNNReal_add (negligible_toNNReal_add (hstep1 false) hstep2) (hstep1 true))
    fun k ↦ ?_
  have h1 := abs_sub_le
    ((A.circuit k).acceptProb ((pkePVDFromOWSGMulti ht ht_pos G P).encDist k false))
    (mid k false)
    ((A.circuit k).acceptProb ((pkePVDFromOWSGMulti ht ht_pos G P).encDist k true))
  have h2 := abs_sub_le (mid k false) (mid k true)
    ((A.circuit k).acceptProb ((pkePVDFromOWSGMulti ht ht_pos G P).encDist k true))
  rw [abs_sub_comm (mid k true)] at h2
  linarith

/-- **Everlasting certified deletion** of `pkePVDFromOWSGMulti`: direct instantiation of
`main_theorem_owsg_multi_onStateGen`. -/
theorem pke_pvd_owsg_multi_everlasting_deletion {pkLen skLen n m t ctLen : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (ht_pos : ∀ k, 0 < t k)
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) (hP_sem : P.SemanticSecure) :
    EverlastingDeletionSecurity (pkePVDFromOWSGMulti ht ht_pos G P) := by
  intro resW A
  have hZ := semanticSecureOWSGOpOnStateGen_pkeOWSGOp ht G P hP_sem
  have hmain := main_theorem_owsg_multi_onStateGen ht G (pkeOWSGOp P (G.poly_m.mul ht)) hZ A
  have heq (k : ℕ) (b : Bool) :
      (pkePVDFromOWSGMulti ht ht_pos G P).evPKE A k b =
        owsgHyb0 G (pkeOWSGOp P (G.poly_m.mul ht)) A k b := by
    rw [PKEWithPVD.evPKE_eq_optionBlock, owsgHyb0_eq_optionBlock]
    have hmain_eq :
        (pkePVDFromOWSGMulti ht ht_pos G P).evPKEMain A k b =
          owsgHyb0Main G (pkeOWSGOp P (G.poly_m.mul ht)) A k b := by
      rw [PKEWithPVD.evPKEMain_eq_sum, owsgHyb0Main_eq_sum]
      have hgp : ∀ pk sk, (pkePVDFromOWSGMulti ht ht_pos G P).genProb k pk sk =
          P.genProb k pk sk := fun _ _ ↦ rfl
      simp_rw [hgp]
      simp only [pkePVDFromOWSGMulti]
      simp_rw [acceptProb_owsgMultiVrfy ht ht_pos G k]
      have hbranch (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (π : Fin (n k) → Bool) :
          (owsgRunOp (G.stateGen.circuit k) (t k)
              ((pkeOWSGOp P (G.poly_m.mul ht)).circuit k) (A.circuit k)
              (bitXor p.1 p.2) p.1 p.2).evalBranch
              (pureState (deletionState p.1 p.2 b)) π =
            ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
              (A.circuit k).evalBranch
                (tensorBits
                  (tensorBits (pureState (ket pk))
                    (tensorBits (tensorPower (t k) (G.state k p.1))
                      (tensorPower (t k) (G.state k p.2))))
                  (tensorBits (P.encMix k pk (bitXor p.1 p.2))
                    (pureState (deletionState p.1 p.2 b)))) π := by
        rw [evalBranch_owsgRunOp, evalChannel_pkeOWSGOp, QCircuit.evalBranch_sum]
        refine Finset.sum_congr rfl fun pk _ ↦ ?_
        rw [QCircuit.evalBranch_sum]
        refine Finset.sum_congr rfl fun sk _ ↦ ?_
        rw [QCircuit.evalBranch_smul]; rfl
      simp_rw [hbranch]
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
      conv_lhs =>
        arg 2; ext pk; arg 2; ext sk
        rw [smul_comm]
    rw [hmain_eq]
  refine negligible_toNNReal_of_le hmain fun k ↦ ?_
  rw [heq k false, heq k true]

/-- **Multi-copy Section 5 Security Theorem** (Remark `main.tex:1143`): for any polynomial copy
count `t(λ) ≥ 1`, `pkePVDFromOWSGMulti` satisfies decryption correctness, deletion correctness
(`def:correctness-deletion`), and everlasting certified deletion security
(`def:security-deletion`). -/
theorem thm_pke_owsg_multi_security {pkLen skLen n m t ctLen : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (ht_pos : ∀ k, 0 < t k)
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen)
    (hP_corr : P.Correctness) (hP_sem : P.SemanticSecure) :
    CorrectnessOfDecryption (pkePVDFromOWSGMulti ht ht_pos G P) ∧
      CorrectnessOfDeletion (pkePVDFromOWSGMulti ht ht_pos G P) ∧
      CertifiedDeletionSecurity (pkePVDFromOWSGMulti ht ht_pos G P) :=
  ⟨pke_pvd_owsg_multi_correctness_of_decryption ht ht_pos G P hP_corr,
   pke_pvd_owsg_multi_correctness_of_deletion ht ht_pos G P,
   ⟨pke_pvd_owsg_multi_semantic_security ht ht_pos G P hP_sem,
    pke_pvd_owsg_multi_everlasting_deletion ht ht_pos G P hP_sem⟩⟩

/-! ### Exact Single-Copy Specialization (`const:PVD-OWSG`, `main.tex:1146-1154`) -/

/-- Equivalence identifying `((pk + (m * 1 + m * 1)) + (ct + n))` with
`((pk + (m + m)) + (ct + n))`. -/
def pvdOwsOneCopyEquiv (pkLen m ctLen n : ℕ) :
    Fin ((pkLen + (m * 1 + m * 1)) + (ctLen + n)) ≃ Fin ((pkLen + (m + m)) + (ctLen + n)) :=
  finCongr (by omega)

theorem matrix_of_pvdOwsOneCopyEquiv {pkLen m ctLen n : ℕ}
    (ρpk : Matrix (Fin pkLen → Bool) (Fin pkLen → Bool) ℂ)
    (φ₀ φ₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (ρct : Matrix (Fin (ctLen + n) → Bool) (Fin (ctLen + n) → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorBits (tensorBits ρpk (tensorBits (tensorPower 1 φ₀) (tensorPower 1 φ₁))) ρct
          (u ∘ pvdOwsOneCopyEquiv pkLen m ctLen n) (v ∘ pvdOwsOneCopyEquiv pkLen m ctLen n)) =
      tensorBits (tensorBits ρpk (tensorBits φ₀ φ₁)) ρct := by
  ext u v
  simp only [Matrix.of_apply, tensorBits_apply]
  have hblocks (w : Fin ((pkLen + (m + m)) + (ctLen + n)) → Bool) :
      (splitBits pkLen (m * 1 + m * 1) (splitBits (pkLen + (m * 1 + m * 1)) (ctLen + n)
          (w ∘ pvdOwsOneCopyEquiv pkLen m ctLen n)).1).1 =
        (splitBits pkLen (m + m) (splitBits (pkLen + (m + m)) (ctLen + n) w).1).1 ∧
      (splitBits (m * 1) (m * 1) (splitBits pkLen (m * 1 + m * 1)
          (splitBits (pkLen + (m * 1 + m * 1)) (ctLen + n)
            (w ∘ pvdOwsOneCopyEquiv pkLen m ctLen n)).1).2).1 =
        (splitBits m m (splitBits pkLen (m + m)
          (splitBits (pkLen + (m + m)) (ctLen + n) w).1).2).1 ∘
          finCongr (Nat.zero_add m) ∧
      (splitBits (m * 1) (m * 1) (splitBits pkLen (m * 1 + m * 1)
          (splitBits (pkLen + (m * 1 + m * 1)) (ctLen + n)
            (w ∘ pvdOwsOneCopyEquiv pkLen m ctLen n)).1).2).2 =
        (splitBits m m (splitBits pkLen (m + m)
          (splitBits (pkLen + (m + m)) (ctLen + n) w).1).2).2 ∘
          finCongr (Nat.zero_add m) ∧
      (splitBits (pkLen + (m * 1 + m * 1)) (ctLen + n)
          (w ∘ pvdOwsOneCopyEquiv pkLen m ctLen n)).2 =
        (splitBits (pkLen + (m + m)) (ctLen + n) w).2 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · exact congrArg w (Fin.ext (by simp [pvdOwsOneCopyEquiv, finCongr]))
    · exact congrArg w (Fin.ext (by simp [pvdOwsOneCopyEquiv, finCongr]))
    · exact congrArg w (Fin.ext (by simp [pvdOwsOneCopyEquiv, finCongr]))
    · exact congrArg w (Fin.ext (by simp [pvdOwsOneCopyEquiv, finCongr]))
  rcases hblocks u with ⟨hu1, hu2, hu3, hu4⟩
  rcases hblocks v with ⟨hv1, hv2, hv3, hv4⟩
  rw [hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  have hp0 := congrFun (congrFun (tensorPower_one φ₀)
    (splitBits m m (splitBits pkLen (m + m)
      (splitBits (pkLen + (m + m)) (ctLen + n) u).1).2).1)
    (splitBits m m (splitBits pkLen (m + m)
      (splitBits (pkLen + (m + m)) (ctLen + n) v).1).2).1
  have hp1 := congrFun (congrFun (tensorPower_one φ₁)
    (splitBits m m (splitBits pkLen (m + m)
      (splitBits (pkLen + (m + m)) (ctLen + n) u).1).2).2)
    (splitBits m m (splitBits pkLen (m + m)
      (splitBits (pkLen + (m + m)) (ctLen + n) v).1).2).2
  simp only [Matrix.of_apply] at hp0 hp1
  rw [hp0, hp1]

/-- Single-copy decryption correctness of `pkePVDFromOWSG`. -/
theorem pke_pvd_owsg_correctness_of_decryption {pkLen skLen n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) (hP_corr : P.Correctness) :
    CorrectnessOfDecryption (pkePVDFromOWSG G P) :=
  pke_pvd_owsg_multi_correctness_of_decryption (PolynomiallyBounded.const 1)
    (fun _ ↦ Nat.one_pos) G P hP_corr

/-- Single-copy deletion correctness of `pkePVDFromOWSG` (`def:correctness-deletion`). -/
theorem pke_pvd_owsg_correctness_of_deletion {pkLen skLen n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) :
    CorrectnessOfDeletion (pkePVDFromOWSG G P) := by
  have h1 := PolynomiallyBounded.const 1
  have hp : ∀ k : ℕ, 0 < (fun _ : ℕ ↦ 1) k := fun _ ↦ Nat.one_pos
  intro b
  refine negligible_toNNReal_of_le (pke_pvd_owsg_multi_correctness_of_deletion h1 hp G P b)
    fun k ↦ le_of_eq ?_
  congr 1
  rw [PKEWithPVD.delSuccessProb_eq_sum, PKEWithPVD.delSuccessProb_eq_sum]
  have hgp1 : ∀ pk sk, (pkePVDFromOWSG G P).genProb k pk sk = P.genProb k pk sk := fun _ _ ↦ rfl
  have hgp2 : ∀ pk sk, (pkePVDFromOWSGMulti h1 hp G P).genProb k pk sk = P.genProb k pk sk :=
    fun _ _ ↦ rfl
  simp_rw [hgp1, hgp2]
  simp only [pkePVDFromOWSG, pkePVDFromOWSGMulti]
  refine Finset.sum_congr rfl fun pk _ ↦ Finset.sum_congr rfl fun sk _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  rw [acceptProb_owsgVrfy, acceptProb_owsgMultiVrfy]

/-- Single-copy semantic security of `pkePVDFromOWSG`. -/
theorem pke_pvd_owsg_semantic_security {pkLen skLen n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) (hP_sem : P.SemanticSecure) :
    SemanticSecurePKEWithPVD (pkePVDFromOWSG G P) := by
  have h1 := PolynomiallyBounded.const 1
  have hp : ∀ k : ℕ, 0 < (fun _ : ℕ ↦ 1) k := fun _ ↦ Nat.one_pos
  have hM := pke_pvd_owsg_multi_semantic_security h1 hp G P hP_sem
  intro A
  let A1 := A.relabelIn fun k ↦ pvdOwsOneCopyEquiv (pkLen k) (m k) (ctLen k) (n k)
  refine negligible_toNNReal_of_le (hM A1) fun k ↦ le_of_eq ?_
  have heq (b : Bool) :
      (A1.circuit k).acceptProb ((pkePVDFromOWSGMulti h1 hp G P).encDist k b) =
        (A.circuit k).acceptProb ((pkePVDFromOWSG G P).encDist k b) := by
    simp only [A1, QPTFamily.relabelIn_circuit, QCircuit.acceptProb_eq_outcomeProb,
      outcomeProb_relabelIn]
    congr 1
    rw [PKEWithPVD.encDist_eq_sum, PKEWithPVD.encDist_eq_sum]
    have hgp1 : ∀ pk sk, (pkePVDFromOWSG G P).genProb k pk sk = P.genProb k pk sk := fun _ _ ↦ rfl
    have hgp2 : ∀ pk sk, (pkePVDFromOWSGMulti h1 hp G P).genProb k pk sk = P.genProb k pk sk :=
      fun _ _ ↦ rfl
    simp_rw [hgp1, hgp2]
    simp only [pkePVDFromOWSG, pkePVDFromOWSGMulti]
    ext u v
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun pk _ ↦ Finset.sum_congr rfl fun sk _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h := congrFun (congrFun (matrix_of_pvdOwsOneCopyEquiv (pureState (ket pk))
      (G.state k p.1) (G.state k p.2)
      (tensorBits (P.encMix k pk (bitXor p.1 p.2)) (pureState (deletionState p.1 p.2 b)))) u) v
    simpa [Matrix.of_apply] using h
  rw [heq false, heq true]

/-- Single-copy everlasting certified deletion security of `pkePVDFromOWSG`. -/
theorem pke_pvd_owsg_everlasting_deletion {pkLen skLen n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen) (hP_sem : P.SemanticSecure) :
    EverlastingDeletionSecurity (pkePVDFromOWSG G P) := by
  have h1 := PolynomiallyBounded.const 1
  have hp : ∀ k : ℕ, 0 < (fun _ : ℕ ↦ 1) k := fun _ ↦ Nat.one_pos
  have hM : EverlastingDeletionSecurity (pkePVDFromOWSGMulti h1 hp G P) :=
    pke_pvd_owsg_multi_everlasting_deletion h1 hp G P hP_sem
  intro resW A
  let A1 := A.relabelIn fun k ↦ pvdOwsOneCopyEquiv (pkLen k) (m k) (ctLen k) (n k)
  refine negligible_toNNReal_of_le (hM A1) fun k ↦ le_of_eq ?_
  have heq (b : Bool) :
      (pkePVDFromOWSG G P).evPKE A k b = (pkePVDFromOWSGMulti h1 hp G P).evPKE A1 k b := by
    rw [PKEWithPVD.evPKE_eq_optionBlock, PKEWithPVD.evPKE_eq_optionBlock]
    suffices hm : (pkePVDFromOWSG G P).evPKEMain A k b =
        (pkePVDFromOWSGMulti h1 hp G P).evPKEMain A1 k b by rw [hm]
    rw [PKEWithPVD.evPKEMain_eq_sum, PKEWithPVD.evPKEMain_eq_sum]
    have hgp1 : ∀ pk sk, (pkePVDFromOWSG G P).genProb k pk sk = P.genProb k pk sk := fun _ _ ↦ rfl
    have hgp2 : ∀ pk sk, (pkePVDFromOWSGMulti h1 hp G P).genProb k pk sk = P.genProb k pk sk :=
      fun _ _ ↦ rfl
    simp_rw [hgp1, hgp2]
    simp only [pkePVDFromOWSG, pkePVDFromOWSGMulti, A1, QPTFamily.relabelIn_circuit]
    refine Finset.sum_congr rfl fun pk _ ↦ Finset.sum_congr rfl fun sk _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
    rw [acceptProb_owsgVrfy, acceptProb_owsgMultiVrfy, evalBranch_relabelIn,
      matrix_of_pvdOwsOneCopyEquiv]
  rw [heq false, heq true]

/-- **Section 5 Security Theorem (`main.tex:1146-1154`)**:
If `G` is a post-quantum one-way state generator and `P` is a correct, post-quantum IND-CPA secure
PKE scheme, then `const:PVD-OWSG` satisfies decryption correctness, deletion correctness
(`def:correctness-deletion`), and everlasting certified deletion security
(`def:security-deletion`). -/
theorem thm_pke_owsg_security {pkLen skLen n m ctLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (P : PQPKE pkLen skLen n ctLen)
    (hP_corr : P.Correctness) (hP_sem : P.SemanticSecure) :
    CorrectnessOfDecryption (pkePVDFromOWSG G P) ∧
      CorrectnessOfDeletion (pkePVDFromOWSG G P) ∧
      CertifiedDeletionSecurity (pkePVDFromOWSG G P) :=
  ⟨pke_pvd_owsg_correctness_of_decryption G P hP_corr,
   pke_pvd_owsg_correctness_of_deletion G P,
   ⟨pke_pvd_owsg_semantic_security G P hP_sem,
    pke_pvd_owsg_everlasting_deletion G P hP_sem⟩⟩

/-! ### Non-Degenerate Witness -/

/-- Non-degenerate witness showing that for any `OneWayStateGenerator n m`, pairing `G` with
`trivialPQPKE n G.poly_n` satisfies `CorrectnessOfDecryption` and `CorrectnessOfDeletion` for
`const:PVD-OWSG`. -/
theorem pke_pvd_owsg_correctness_nonvacuous {n m : ℕ → ℕ} (G : OneWayStateGenerator n m) :
    let P := trivialPQPKE n G.poly_n
    P.Correctness ∧
      CorrectnessOfDecryption (pkePVDFromOWSG G P) ∧
      CorrectnessOfDeletion (pkePVDFromOWSG G P) :=
  let hc := trivialPQPKE_correct n G.poly_n
  ⟨hc, pke_pvd_owsg_correctness_of_decryption G _ hc, pke_pvd_owsg_correctness_of_deletion G _⟩

end Papers.arxiv_2304_09846
