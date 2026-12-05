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

public import Papers.arxiv_2304_09846.PKEFromOWF
public import Papers.arxiv_2304_09846.OWSGPKE
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Compiler Combinators, Commitment with PVD, and ABE with PVD

This module provides shared circuit combinators and the first two non-PKE instantiations of the
generic publicly-verifiable deletion (`PVD`) compilers from Bartusek–Khurana–Malavolta–Poremba–
Walter (`arXiv:2304.09846`, Remark at `main.tex:1062–1066` and final Theorem at
`main.tex:1161–1167`):

1. **Shared combinators**: classical marginalization `QCircuit.projectLeftC`, parallel tensor
   iteration `QCircuit.tensorIter`, Hadamard-basis measurement identity
   `hadamardMeasure_deletionState_sum_eq_one`, and single-circuit Hadamard decryption
   `pvdDecSingle`.
2. **Statistically-Binding Commitment with PVD (`PQCommitment`)**: opening correctness, Unruh/BK23
   statistical sum-binding (`commit_pvd_statistical_sum_binding`), computational hiding, deletion
   correctness, and everlasting certified deletion from both OWF and OWSG, plus an unconditional
   non-degenerate witness `trivialPQCommitment`.
3. **Attribute-Based Encryption with PVD (`PQABE`)**: explicit multi-key query expansion
   `evalKeyQueries`, decryption correctness for satisfied policies, deletion correctness, and
   selective multi-key semantic + everlasting certified deletion security from both OWF and OWSG.

## Main definitions

* `Papers.arxiv_2304_09846.PQCommitment`, `commitPVDFromOWF`, `commitPVDFromOWSG`:
  statistically-binding commitment with PVD.
* `Papers.arxiv_2304_09846.PQABE`, `abePVDFromOWF`, `abePVDFromOWSG`:
  attribute-based encryption with PVD.

## Main results

* `Papers.arxiv_2304_09846.thm_commitment_pvd_owf`, `thm_commitment_pvd_owsg`:
  OWF- and OWSG-based commitment with PVD theorems.
* `Papers.arxiv_2304_09846.thm_abe_pvd_owf`, `thm_abe_pvd_owsg`:
  OWF- and OWSG-based ABE with PVD theorems.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### Shared Circuit Combinators and OWSG Single-Copy Helper -/

/-- Marginalize a classical `(a + b)`-bit output circuit to its first `a` classical bits. -/
noncomputable def QCircuit.projectLeftC {inQ a b : ℕ} (C : QCircuit inQ (a + b) 0) :
    QCircuit inQ a 0 :=
  ((C.decohClassical).comp (QCircuit.dropRight a b)).measureQuantum

/-- Marginalized classical outcome probability of `QCircuit.projectLeftC`. -/
theorem QCircuit.outcomeProb_projectLeftC {inQ a b : ℕ} (C : QCircuit inQ (a + b) 0)
    {ρ : Matrix (Fin inQ → Bool) (Fin inQ → Bool) ℂ} (hρ : ρ.PosSemidef)
    (u : Fin a → Bool) :
    C.projectLeftC.outcomeProb ρ u =
      ∑ v : Fin b → Bool, C.outcomeProb ρ ((splitBits a b).symm (u, v)) := by
  unfold QCircuit.projectLeftC
  rw [QCircuit.outcomeProb_measureQuantum, QCircuit.evalChannel_comp,
    QCircuit.evalChannel_decohClassical _ hρ]
  rw [← Equiv.sum_comp (splitBits a b).symm, Fintype.sum_prod_type]
  simp_rw [← tensorBits_pureState_ket]
  rw [QCircuit.evalChannel_sum]
  have hrow (u₀ : Fin a → Bool) :
      (QCircuit.dropRight a b).evalChannel
          (∑ v₀ : Fin b → Bool,
            (C.outcomeProb ρ ((splitBits a b).symm (u₀, v₀)) : ℂ) •
              tensorBits (pureState (ket u₀)) (pureState (ket v₀))) =
        ∑ v₀ : Fin b → Bool,
          (C.outcomeProb ρ ((splitBits a b).symm (u₀, v₀)) : ℂ) • pureState (ket u₀) := by
    rw [QCircuit.evalChannel_sum]
    refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    rw [QCircuit.evalChannel_smul,
      QCircuit.evalChannel_dropRight _ (isDensityMatrix_pureState (norm_ket v₀))]
  simp_rw [hrow]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply, ket_apply]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u₀ _ hu₀
    refine Finset.sum_eq_zero fun v₀ _ ↦ by simp [hu₀.symm]
  · intro h; exact (h (Finset.mem_univ u)).elim

/-- QPT family lift of `QCircuit.projectLeftC`. -/
noncomputable def QPTFamily.projectLeftC {inQ a b : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b)
    (F : QPTFamily inQ (fun k ↦ a k + b k) (fun _ ↦ 0)) :
    QPTFamily inQ a (fun _ ↦ 0) :=
  ((F.decohClassical (ha.add hb)).comp (QPTFamily.dropRight ha hb)).measureQuantum

theorem QPTFamily.projectLeftC_circuit {inQ a b : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b)
    (F : QPTFamily inQ (fun k ↦ a k + b k) (fun _ ↦ 0)) (k : ℕ) :
    (F.projectLeftC ha hb).circuit k = (F.circuit k).projectLeftC := by
  simp only [QPTFamily.projectLeftC, QCircuit.projectLeftC, QPTFamily.measureQuantum_circuit,
    QPTFamily.comp_circuit, QPTFamily.decohClassical_circuit, QPTFamily.dropRight_circuit]

/-- QPT family lift of `QCircuit.eqPair`. -/
noncomputable def QPTFamily.eqPair {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    QPTFamily (fun k ↦ m k + m k) (fun _ ↦ 1) (fun _ ↦ 0) where
  circuit k := QCircuit.eqPair (m k)
  poly_width := by
    have hbound : PolynomiallyBounded (fun k ↦ (m k + m k) + (2 * m k + 1)) :=
      (hm.add hm).add (((PolynomiallyBounded.const 2).mul hm).add (PolynomiallyBounded.const 1))
    refine hbound.mono_of_le fun k ↦ ?_
    have h1 := QCircuit.xorIntoSecond_width (m k)
    have h2 := QCircuit.eqConst_width (bitZero (m k))
    change (QCircuit.xorIntoSecond (m k)).width + (QCircuit.eqConst (bitZero (m k))).width ≤
      (m k + m k) + (2 * m k + 1)
    omega
  poly_gates := by
    have hbound : PolynomiallyBounded (fun k ↦ m k + (2 * m k + 1)) :=
      hm.add (((PolynomiallyBounded.const 2).mul hm).add (PolynomiallyBounded.const 1))
    refine hbound.mono_of_le fun k ↦ ?_
    have h1 : (QCircuit.eqPair (m k)).gates.length =
        (QCircuit.xorIntoSecond (m k)).gates.length +
          (QCircuit.eqConst (bitZero (m k))).gates.length := QCircuit.comp_gates_length _ _
    have h2 := QCircuit.xorIntoSecond_gates_length (m k)
    have h3 := QCircuit.eqConst_gates_length_le (bitZero (m k))
    change (QCircuit.eqPair (m k)).gates.length ≤ m k + (2 * m k + 1)
    omega

theorem QPTFamily.eqPair_circuit {m : ℕ → ℕ} (hm : PolynomiallyBounded m) (k : ℕ) :
    (QPTFamily.eqPair hm).circuit k = QCircuit.eqPair (m k) := by rfl

/-- `ℓ`-fold parallel tensor product of a fixed-input quantum channel `C : QCircuit a 0 b`,
operating on `Fin (a * ℓ) → Bool` and outputting `Fin (b * ℓ) → Bool`. -/
noncomputable def QCircuit.tensorIter {a b : ℕ} (C : QCircuit a 0 b) :
    ∀ ℓ : ℕ, QCircuit (a * ℓ) 0 (b * ℓ)
  | 0 => QCircuit.id 0
  | ℓ + 1 => (C.tensorIter ℓ).tensor C

/-- `ℓ`-fold tensor product of a tuple of density matrices on `Fin a → Bool`, indexed on
`Fin (a * ℓ) → Bool`. -/
@[expose]
noncomputable def tensorList {a : ℕ} :
    ∀ ℓ : ℕ, (Fin ℓ → Matrix (Fin a → Bool) (Fin a → Bool) ℂ) →
      Matrix (Fin (a * ℓ) → Bool) (Fin (a * ℓ) → Bool) ℂ
  | 0, _ => (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
  | ℓ + 1, ρs => tensorBits (tensorList ℓ (fun i ↦ ρs i.castSucc)) (ρs (Fin.last ℓ))

theorem isDensityMatrix_tensorList {a : ℕ} :
    ∀ (ℓ : ℕ) (ρs : Fin ℓ → Matrix (Fin a → Bool) (Fin a → Bool) ℂ),
      (∀ i, IsDensityMatrix (ρs i)) → IsDensityMatrix (tensorList ℓ ρs)
  | 0, _, _ => ⟨Matrix.PosSemidef.one, by simp [tensorList, Matrix.trace]⟩
  | ℓ + 1, ρs, hρ =>
      isDensityMatrix_tensorBits
        (isDensityMatrix_tensorList ℓ (fun i ↦ ρs i.castSucc) (fun i ↦ hρ i.castSucc))
        (hρ (Fin.last ℓ))

theorem QCircuit.evalChannel_tensorIter {a b : ℕ} (C : QCircuit a 0 b) :
    ∀ (ℓ : ℕ) (ρs : Fin ℓ → Matrix (Fin a → Bool) (Fin a → Bool) ℂ),
      (C.tensorIter ℓ).evalChannel (tensorList ℓ ρs) =
        tensorList ℓ (fun i ↦ C.evalChannel (ρs i))
  | 0, _ => by simp only [QCircuit.tensorIter, tensorList]; exact QCircuit.evalChannel_id 0 _
  | ℓ + 1, ρs => by
      simp only [QCircuit.tensorIter, tensorList]
      rw [QCircuit.evalChannel_tensor_tensorBits, C.evalChannel_tensorIter ℓ]

/-- QPT family lift of `QCircuit.tensorIter` for a constant arity `ℓ : ℕ`. -/
noncomputable def QPTFamily.tensorIter {a b : ℕ → ℕ}
    (F : QPTFamily a (fun _ ↦ 0) b) :
    ∀ ℓ : ℕ, QPTFamily (fun k ↦ a k * ℓ) (fun _ ↦ 0) (fun k ↦ b k * ℓ)
  | 0 => QPTFamily.id (PolynomiallyBounded.const 0)
  | ℓ + 1 => (F.tensorIter ℓ).tensor F

theorem QPTFamily.tensorIter_circuit {a b : ℕ → ℕ}
    (F : QPTFamily a (fun _ ↦ 0) b) :
    ∀ (ℓ k : ℕ), (F.tensorIter ℓ).circuit k = (F.circuit k).tensorIter ℓ
  | 0, k => QPTFamily.id_circuit (PolynomiallyBounded.const 0) k
  | ℓ + 1, k => by
      simp only [QPTFamily.tensorIter, QCircuit.tensorIter, QPTFamily.tensor_circuit,
        F.tensorIter_circuit ℓ k]

/-- Measurement probability of `hadamardCircuit n` on `deletionState x₀ x₁ b` equals the squared
amplitude of `hadamardAllMatrix n *ᵥ deletionState x₀ x₁ b`. -/
theorem hadamardMeasure_deletionState_apply {n : ℕ} (x₀ x₁ : Fin n → Bool) (b : Bool)
    (w : Fin n → Bool) :
    (QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
        (pureState (deletionState x₀ x₁ b)) w =
      ‖((hadamardAllMatrix n).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w‖ ^ 2 := by
  rw [QCircuit.outcomeProb_measureQuantum, QCircuit.evalChannel_hadamardCircuit]
  have hlin :
      ((hadamardAllMatrix n).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w =
        ∑ i, hadamardAllMatrix n w i * (deletionState x₀ x₁ b).ofLp i := by
    simp [Matrix.mulVec, dotProduct]
  have hdiag :
      (hadamardAllMatrix n * pureState (deletionState x₀ x₁ b) * (hadamardAllMatrix n)ᴴ) w w =
        ((hadamardAllMatrix n).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w *
          star (((hadamardAllMatrix n).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w) := by
    rw [hlin]
    simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply]
    calc
      ∑ j, (∑ i, hadamardAllMatrix n w i *
          ((deletionState x₀ x₁ b).ofLp i * star ((deletionState x₀ x₁ b).ofLp j))) *
          star (hadamardAllMatrix n w j)
        = ∑ j, (∑ i, hadamardAllMatrix n w i * (deletionState x₀ x₁ b).ofLp i) *
            (star ((deletionState x₀ x₁ b).ofLp j) * star (hadamardAllMatrix n w j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, hadamardAllMatrix n w i * (deletionState x₀ x₁ b).ofLp i) *
            ∑ j, star ((deletionState x₀ x₁ b).ofLp j) * star (hadamardAllMatrix n w j) := by
            rw [Finset.mul_sum]
      _ = _ := by
            congr 1; rw [star_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [star_mul]
  rw [hdiag, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Measuring `deletionState x₀ x₁ b` in the Hadamard basis produces `w` with
`(x₀ ⊕ x₁) · w = b` with probability `1` whenever `x₀ ≠ x₁`. -/
theorem hadamardMeasure_deletionState_sum_eq_one {n : ℕ} {x₀ x₁ : Fin n → Bool}
    (hne : x₀ ≠ x₁) (b : Bool) :
    ∑ w : Fin n → Bool,
      (QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
          (pureState (deletionState x₀ x₁ b)) w *
        (if bitInnerProd (bitXor x₀ x₁) w = b then (1 : ℝ) else 0) = 1 := by
  simp_rw [hadamardMeasure_deletionState_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  exact hadamard_measure_deletionState hne b

/-- Circuit-level Hadamard-basis decryption (`main.tex:1044, 1136`) for a single decryption circuit
`dec : QCircuit ctLen n 0` (without secret key, used for `PQTimedReleaseEncryption`). -/
noncomputable def pvdDecSingle {n ctLen : ℕ} (dec : QCircuit ctLen n 0) :
    QCircuit (ctLen + n) 1 0 :=
  ((dec.decohClassical).tensor
    ((QCircuit.hadamardCircuit n).measureQuantum.decohClassical)).comp
      (QCircuit.bitInnerProdCircuit n)

/-- Hadamard-basis decryption lower bound for `pvdDecSingle`. -/
theorem outcomeProb_pvdDecSingle_ge {n ctLen : ℕ} (dec : QCircuit ctLen n 0)
    {ρct : Matrix (Fin ctLen → Bool) (Fin ctLen → Bool) ℂ} (hρct : IsDensityMatrix ρct)
    {x₀ x₁ : Fin n → Bool} (hne : x₀ ≠ x₁) (b : Bool) :
    dec.outcomeProb ρct (bitXor x₀ x₁) ≤
      (pvdDecSingle dec).outcomeProb
        (tensorBits ρct (pureState (deletionState x₀ x₁ b))) (fun _ ↦ b) := by
  unfold pvdDecSingle
  rw [QCircuit.outcomeProb_comp, QCircuit.evalChannel_tensor_tensorBits]
  have hdm2 : (pureState (deletionState x₀ x₁ b)).PosSemidef :=
    (isDensityMatrix_pureState (norm_deletionState hne b)).posSemidef
  rw [QCircuit.evalChannel_decohClassical _ hρct.posSemidef,
    QCircuit.evalChannel_decohClassical _ hdm2, tensorBits_sum_left]
  simp_rw [tensorBits_smul_left, tensorBits_sum_right, tensorBits_smul_right]
  rw [QCircuit.outcomeProb_sum]
  have hterm (z : Fin n → Bool) :
      (QCircuit.bitInnerProdCircuit n).outcomeProb
          (∑ w : Fin n → Bool,
            (((QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
              (pureState (deletionState x₀ x₁ b)) w : ℝ) : ℂ) •
              tensorBits (pureState (ket z)) (pureState (ket w))) (fun _ ↦ b) =
        ∑ w : Fin n → Bool,
          ((QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ b)) w) *
            (if bitInnerProd z w = b then (1 : ℝ) else 0) := by
    rw [QCircuit.outcomeProb_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by rw [QCircuit.outcomeProb_bitInnerProdCircuit]
  simp_rw [hterm]
  have hnn (z : Fin n → Bool) :
      0 ≤ dec.outcomeProb ρct z *
        ∑ w : Fin n → Bool,
          ((QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ b)) w) *
            (if bitInnerProd z w = b then (1 : ℝ) else 0) :=
    mul_nonneg (dec.outcomeProb_nonneg hρct.posSemidef z)
      (Finset.sum_nonneg fun w _ ↦ mul_nonneg
        ((QCircuit.hadamardCircuit n).measureQuantum.outcomeProb_nonneg hdm2 w)
        (by split_ifs <;> norm_num))
  calc
    dec.outcomeProb ρct (bitXor x₀ x₁)
      = dec.outcomeProb ρct (bitXor x₀ x₁) *
          ∑ w : Fin n → Bool,
            ((QCircuit.hadamardCircuit n).measureQuantum.outcomeProb
              (pureState (deletionState x₀ x₁ b)) w) *
              (if bitInnerProd (bitXor x₀ x₁) w = b then (1 : ℝ) else 0) := by
        rw [hadamardMeasure_deletionState_sum_eq_one hne b, mul_one]
    _ ≤ _ := Finset.single_le_sum (fun z _ ↦ hnn z) (Finset.mem_univ (bitXor x₀ x₁))

/-! ### 1. Statistically-Binding Commitment with PVD (`main.tex:1063, 1165`) -/

/-- A post-quantum (CRS-model or non-interactive when `crsLen = 0`) statistically-binding
bit-string commitment scheme `(Setup, Commit, Verify)`. -/
structure PQCommitment (crsLen msgLen comLen openLen : ℕ → ℕ) where
  /-- Polynomial bound on CRS length (set `crsLen = fun _ ↦ 0` for non-interactive schemes). -/
  poly_crs : PolynomiallyBounded crsLen
  /-- Polynomial bound on committed message length. -/
  poly_msg : PolynomiallyBounded msgLen
  /-- Polynomial bound on commitment length. -/
  poly_com : PolynomiallyBounded comLen
  /-- Polynomial bound on opening/decommitment length. -/
  poly_open : PolynomiallyBounded openLen
  /-- `Setup(1^λ) → crs`. -/
  setup : QPTFamily (fun _ ↦ 0) crsLen (fun _ ↦ 0)
  /-- `Commit(crs, z) → (com, d)`. -/
  commit : QPTFamily (fun k ↦ crsLen k + msgLen k) (fun k ↦ comLen k + openLen k) (fun _ ↦ 0)
  /-- `Verify(crs, com, z, d) → {0, 1}`. -/
  verify : QPTFamily (fun k ↦ (crsLen k + comLen k) + (msgLen k + openLen k))
    (fun _ ↦ 1) (fun _ ↦ 0)

namespace PQCommitment

/-- Probability that `Setup(1^k)` outputs `crs`. -/
@[expose]
noncomputable def crsProb {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ)
    (crs : Fin (crsLen k) → Bool) : ℝ :=
  (C.setup.circuit k).outcomeProb 1 crs

theorem crsProb_nonneg {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ)
    (crs : Fin (crsLen k) → Bool) : 0 ≤ C.crsProb k crs :=
  (C.setup.circuit k).outcomeProb_nonneg Matrix.PosSemidef.one crs

theorem sum_crsProb {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ) :
    ∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs = 1 :=
  (C.setup.circuit k).sum_outcomeProb ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩

/-- Probability that `Commit(crs, z)` outputs `(com, d)`. -/
@[expose]
noncomputable def commitProb {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ)
    (crs : Fin (crsLen k) → Bool) (z : Fin (msgLen k) → Bool)
    (com : Fin (comLen k) → Bool) (d : Fin (openLen k) → Bool) : ℝ :=
  (C.commit.circuit k).outcomeProb
    (tensorBits (pureState (ket crs)) (pureState (ket z)))
    ((splitBits (comLen k) (openLen k)).symm (com, d))

/-- Acceptance probability of `Verify(crs, com, z, d)`. -/
@[expose]
noncomputable def verifyProb {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ)
    (crs : Fin (crsLen k) → Bool) (com : Fin (comLen k) → Bool)
    (z : Fin (msgLen k) → Bool) (d : Fin (openLen k) → Bool) : ℝ :=
  (C.verify.circuit k).acceptProb
    (tensorBits (tensorBits (pureState (ket crs)) (pureState (ket com)))
      (tensorBits (pureState (ket z)) (pureState (ket d))))

theorem verifyProb_nonneg {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ)
    (crs : Fin (crsLen k) → Bool) (com : Fin (comLen k) → Bool)
    (z : Fin (msgLen k) → Bool) (d : Fin (openLen k) → Bool) :
    0 ≤ C.verifyProb k crs com z d := by
  unfold verifyProb
  rw [QCircuit.acceptProb_eq_outcomeProb]
  exact (C.verify.circuit k).outcomeProb_nonneg
    (isDensityMatrix_tensorBits
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket crs))
        (isDensityMatrix_pureState (norm_ket com)))
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket z))
        (isDensityMatrix_pureState (norm_ket d)))).posSemidef _

theorem verifyProb_le_one {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ)
    (crs : Fin (crsLen k) → Bool) (com : Fin (comLen k) → Bool)
    (z : Fin (msgLen k) → Bool) (d : Fin (openLen k) → Bool) :
    C.verifyProb k crs com z d ≤ 1 := by
  unfold verifyProb
  rw [QCircuit.acceptProb_eq_outcomeProb]
  exact (C.verify.circuit k).outcomeProb_le_one
    (isDensityMatrix_tensorBits
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket crs))
        (isDensityMatrix_pureState (norm_ket com)))
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket z))
        (isDensityMatrix_pureState (norm_ket d)))) _

/-- Opening correctness probability of `C` on message `z`. -/
@[expose]
noncomputable def openSuccessProb {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ)
    (z : Fin (msgLen k) → Bool) : ℝ :=
  ∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs *
    ∑ com : Fin (comLen k) → Bool, ∑ d : Fin (openLen k) → Bool,
      C.commitProb k crs z com d * C.verifyProb k crs com z d

/-- Opening correctness of a commitment scheme: honest commitments verify with `1 - negl(λ)`. -/
@[expose]
def Correctness {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) : Prop :=
  ∀ (z : ∀ k, Fin (msgLen k) → Bool),
    Negligible fun k ↦ Real.toNNReal (1 - C.openSuccessProb k (z k))

/-- Statistical binding against unbounded adaptive senders choosing `(com, z₀, d₀, z₁, d₁)` from
`crs`: expected double-opening probability `min(Verify(z₀, d₀), Verify(z₁, d₁))` for `z₀ ≠ z₁` is
negligible. -/
@[expose]
def StatisticallyBinding {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) : Prop :=
  ∀ (com : ∀ k, (Fin (crsLen k) → Bool) → (Fin (comLen k) → Bool))
    (z₀ z₁ : ∀ k, (Fin (crsLen k) → Bool) → (Fin (msgLen k) → Bool))
    (d₀ d₁ : ∀ k, (Fin (crsLen k) → Bool) → (Fin (openLen k) → Bool)),
    Negligible fun k ↦ Real.toNNReal
      (∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs *
        if z₀ k crs = z₁ k crs then (0 : ℝ)
        else min (C.verifyProb k crs (com k crs) (z₀ k crs) (d₀ k crs))
                 (C.verifyProb k crs (com k crs) (z₁ k crs) (d₁ k crs)))

/-- Induced `PQPKE` representation of `(Setup, Commit_com)` (marginalizing out the opening `d` and
setting `skLen = 0`), capturing the commitment's computational hiding game. -/
noncomputable def toPQPKE {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) :
    PQPKE crsLen (fun _ ↦ 0) msgLen comLen where
  poly_pk := C.poly_crs
  poly_sk := PolynomiallyBounded.const 0
  poly_msg := C.poly_msg
  poly_ct := C.poly_com
  gen := C.setup
  enc := C.commit.projectLeftC C.poly_com C.poly_open
  dec := ((QPTFamily.id ((PolynomiallyBounded.const 0).add C.poly_com)).dropQuantum.comp
    (QPTFamily.constPrep C.poly_msg (fun k ↦ bitZero (msgLen k)))).measureQuantum

/-- Post-quantum computational hiding: `(crs, com(z₀)) ≈_c (crs, com(z₁))`. -/
@[expose]
def Hiding {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) : Prop :=
  C.toPQPKE.SemanticSecure

/-- Hadamard-basis inner-product probability `Pr_{w ← H(ρ)}[z · w = b]`. -/
@[expose]
noncomputable def hadamardParityProb {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (z : Fin n → Bool) (b : Bool) : ℝ :=
  ∑ w : Fin n → Bool,
    (if bitInnerProd z w = b then (1 : ℝ) else 0) *
      (QCircuit.hadamardCircuit n).measureQuantum.outcomeProb ρ w

/-- Opening verification probability of the PVD-compiled commitment on `(crs, com', ρ)` for bit `b`
and classical opening `(z, d)`: runs `C.Verify(crs, com', z, d)` and checks `z · w = b` for
`w ← H(ρ)`. -/
@[expose]
noncomputable def pvOpenProb {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ)
    (crs : Fin (crsLen k) → Bool) (com' : Fin (comLen k) → Bool)
    (ρ : Matrix (Fin (msgLen k) → Bool) (Fin (msgLen k) → Bool) ℂ)
    (b : Bool) (z : Fin (msgLen k) → Bool) (d : Fin (openLen k) → Bool) : ℝ :=
  C.verifyProb k crs com' z d * hadamardParityProb ρ z b

/-- Honest opening success probability of the PVD-compiled commitment for bit `b`. -/
@[expose]
noncomputable def pvOpenSuccessProb {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) (k : ℕ) (b : Bool) : ℝ :=
  ∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs *
    (((distinctPairs (msgLen k)).card : ℝ)⁻¹ *
      ∑ p ∈ distinctPairs (msgLen k),
        ∑ com' : Fin (comLen k) → Bool, ∑ d : Fin (openLen k) → Bool,
          C.commitProb k crs (bitXor p.1 p.2) com' d *
            C.pvOpenProb k crs com' (pureState (deletionState p.1 p.2 b)) b (bitXor p.1 p.2) d)

/-- Opening correctness of the PVD-compiled commitment (`BK23` / `main.tex:1063, 1165`). -/
@[expose]
def PVDOpeningCorrectness {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) : Prop :=
  ∀ b : Bool, Negligible fun k ↦ Real.toNNReal (1 - C.pvOpenSuccessProb k b)

/-- Unruh/BK23 statistical sum-binding of the PVD-compiled quantum commitment: no unbounded
cheating sender choosing `(com', ρ, z₀, d₀, z₁, d₁)` given `crs` can open to both `0` and `1` with
sum of acceptance probabilities exceeding `1 + negl(λ)`. -/
@[expose]
def PVDStatisticalSumBinding {crsLen msgLen comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen msgLen comLen openLen) : Prop :=
  ∀ (com' : ∀ k, (Fin (crsLen k) → Bool) → (Fin (comLen k) → Bool))
    (ρ : ∀ k, (Fin (crsLen k) → Bool) →
      Matrix (Fin (msgLen k) → Bool) (Fin (msgLen k) → Bool) ℂ)
    (_hρ : ∀ k crs, IsDensityMatrix (ρ k crs))
    (z₀ z₁ : ∀ k, (Fin (crsLen k) → Bool) → (Fin (msgLen k) → Bool))
    (d₀ d₁ : ∀ k, (Fin (crsLen k) → Bool) → (Fin (openLen k) → Bool)),
    Negligible fun k ↦ Real.toNNReal
      ((∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs *
        (C.pvOpenProb k crs (com' k crs) (ρ k crs) false (z₀ k crs) (d₀ k crs) +
         C.pvOpenProb k crs (com' k crs) (ρ k crs) true (z₁ k crs) (d₁ k crs))) - 1)

end PQCommitment

/-- OWF-based Commitment with PVD (`main.tex:1063`). -/
noncomputable def commitPVDFromOWF {crsLen n m comLen openLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (C : PQCommitment crsLen n comLen openLen) :
    PKEWithPVD crsLen (fun _ ↦ 0) (fun k ↦ m k + m k) (fun k ↦ comLen k + n k) n :=
  pkePVDFromOWF F C.toPQPKE

/-- OWSG-based Commitment with PVD (`main.tex:1165`). -/
noncomputable def commitPVDFromOWSG {crsLen n m comLen openLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (C : PQCommitment crsLen n comLen openLen) :
    PKEWithPVD crsLen (fun _ ↦ 0) (fun k ↦ m k + m k) (fun k ↦ comLen k + n k) n :=
  pkePVDFromOWSG G C.toPQPKE

/-- Opening correctness of the compiled Commitment with PVD (shared across OWF & OWSG). -/
theorem commit_pvd_opening_correctness {crsLen n comLen openLen : ℕ → ℕ}
    (hn_pos : ∀ k, 0 < n k) (C : PQCommitment crsLen n comLen openLen) (hC_corr : C.Correctness) :
    C.PVDOpeningCorrectness := by
  intro b
  have hhad (k : ℕ) (x₀ x₁ : Fin (n k) → Bool) (hne : x₀ ≠ x₁) :
      PQCommitment.hadamardParityProb (pureState (deletionState x₀ x₁ b)) (bitXor x₀ x₁) b = 1 := by
    unfold PQCommitment.hadamardParityProb
    simpa [mul_comm] using hadamardMeasure_deletionState_sum_eq_one hne b
  have hne (k : ℕ) : (distinctPairs (n k)).Nonempty :=
    Finset.card_pos.mp (card_distinctPairs (hn_pos k)).1
  let err (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
    1 - C.openSuccessProb k (bitXor p.1 p.2)
  let best (k : ℕ) : (Fin (n k) → Bool) × (Fin (n k) → Bool) :=
    Classical.choose (Finset.exists_max_image (distinctPairs (n k)) (err k) (hne k))
  have hbest_max (k : ℕ) : ∀ p ∈ distinctPairs (n k), err k p ≤ err k (best k) :=
    (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (err k) (hne k))).2
  refine negligible_toNNReal_of_le (hC_corr fun k ↦ bitXor (best k).1 (best k).2) fun k ↦ ?_
  have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
    Nat.cast_pos.mpr (card_distinctPairs (hn_pos k)).1
  have hrewrite :
      C.pvOpenSuccessProb k b =
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k), C.openSuccessProb k (bitXor p.1 p.2) := by
    unfold PQCommitment.pvOpenSuccessProb PQCommitment.pvOpenProb PQCommitment.openSuccessProb
    have hinner (crs : Fin (crsLen k) → Bool) :
        ∑ p ∈ distinctPairs (n k),
            ∑ com' : Fin (comLen k) → Bool, ∑ d : Fin (openLen k) → Bool,
              C.commitProb k crs (bitXor p.1 p.2) com' d *
                (C.verifyProb k crs com' (bitXor p.1 p.2) d *
                  PQCommitment.hadamardParityProb
                    (pureState (deletionState p.1 p.2 b)) (bitXor p.1 p.2) b) =
          ∑ p ∈ distinctPairs (n k),
            ∑ com' : Fin (comLen k) → Bool, ∑ d : Fin (openLen k) → Bool,
              C.commitProb k crs (bitXor p.1 p.2) com' d *
                C.verifyProb k crs com' (bitXor p.1 p.2) d := by
      refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun com' _ ↦
        Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hhad k p.1 p.2 (mem_distinctPairs.mp hp), mul_one]
    simp_rw [hinner]
    calc
      ∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs *
          (((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              ∑ com' : Fin (comLen k) → Bool, ∑ d : Fin (openLen k) → Bool,
                C.commitProb k crs (bitXor p.1 p.2) com' d *
                  C.verifyProb k crs com' (bitXor p.1 p.2) d)
        = ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ crs : Fin (crsLen k) → Bool, ∑ p ∈ distinctPairs (n k),
              C.crsProb k crs *
                ∑ com' : Fin (comLen k) → Bool, ∑ d : Fin (openLen k) → Bool,
                  C.commitProb k crs (bitXor p.1 p.2) com' d *
                    C.verifyProb k crs com' (bitXor p.1 p.2) d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun crs _ ↦ ?_
            rw [← mul_assoc, mul_comm (C.crsProb k crs), mul_assoc, Finset.mul_sum]
      _ = ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k), ∑ crs : Fin (crsLen k) → Bool,
              C.crsProb k crs *
                ∑ com' : Fin (comLen k) → Bool, ∑ d : Fin (openLen k) → Bool,
                  C.commitProb k crs (bitXor p.1 p.2) com' d *
                    C.verifyProb k crs com' (bitXor p.1 p.2) d := by
            rw [Finset.sum_comm]
  rw [hrewrite]
  have h1 : 1 - ((distinctPairs (n k)).card : ℝ)⁻¹ *
        ∑ p ∈ distinctPairs (n k), C.openSuccessProb k (bitXor p.1 p.2) =
      ((distinctPairs (n k)).card : ℝ)⁻¹ *
        ∑ p ∈ distinctPairs (n k), err k p := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
      inv_mul_cancel₀ (ne_of_gt hcard_pos)]
  rw [h1]
  calc
    ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), err k p
      ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ _p ∈ distinctPairs (n k), err k (best k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hbest_max k)) (by positivity)
    _ = err k (best k) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos),
          one_mul]

/-- Statistical sum-binding of the compiled Commitment with PVD (shared across OWF & OWSG). -/
theorem commit_pvd_statistical_sum_binding {crsLen n comLen openLen : ℕ → ℕ}
    (C : PQCommitment crsLen n comLen openLen) (hC_bind : C.StatisticallyBinding) :
    C.PVDStatisticalSumBinding := by
  intro com' ρ hρ z₀ z₁ d₀ d₁
  refine negligible_toNNReal_of_le (hC_bind com' z₀ z₁ d₀ d₁) fun k ↦ ?_
  have hpar_nonneg (crs : Fin (crsLen k) → Bool) (z : Fin (n k) → Bool) (b : Bool) :
      0 ≤ PQCommitment.hadamardParityProb (ρ k crs) z b :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (by split_ifs <;> norm_num)
      ((QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb_nonneg (hρ k crs).posSemidef w)
  have hpar_sum (crs : Fin (crsLen k) → Bool) (z : Fin (n k) → Bool) :
      PQCommitment.hadamardParityProb (ρ k crs) z false +
        PQCommitment.hadamardParityProb (ρ k crs) z true = 1 := by
    unfold PQCommitment.hadamardParityProb
    rw [← Finset.sum_add_distrib]
    have hpt (w : Fin (n k) → Bool) :
        (if bitInnerProd z w = false then (1 : ℝ) else 0) *
            (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb (ρ k crs) w +
          (if bitInnerProd z w = true then (1 : ℝ) else 0) *
            (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb (ρ k crs) w =
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb (ρ k crs) w := by
      cases bitInnerProd z w <;> simp
    simp_rw [hpt]
    exact (QCircuit.hadamardCircuit (n k)).measureQuantum.sum_outcomeProb (hρ k crs)
  have hpar_le1 (crs : Fin (crsLen k) → Bool) (z : Fin (n k) → Bool) (b : Bool) :
      PQCommitment.hadamardParityProb (ρ k crs) z b ≤ 1 := by
    cases b
    · linarith [hpar_sum crs z, hpar_nonneg crs z true]
    · linarith [hpar_sum crs z, hpar_nonneg crs z false]
  have hpt_le (crs : Fin (crsLen k) → Bool) :
      C.pvOpenProb k crs (com' k crs) (ρ k crs) false (z₀ k crs) (d₀ k crs) +
          C.pvOpenProb k crs (com' k crs) (ρ k crs) true (z₁ k crs) (d₁ k crs) ≤
        1 + if z₀ k crs = z₁ k crs then (0 : ℝ)
            else min (C.verifyProb k crs (com' k crs) (z₀ k crs) (d₀ k crs))
                     (C.verifyProb k crs (com' k crs) (z₁ k crs) (d₁ k crs)) := by
    unfold PQCommitment.pvOpenProb
    by_cases hz : z₀ k crs = z₁ k crs
    · rw [ite_eq_left hz, add_zero, ← hz]
      have h0 : C.verifyProb k crs (com' k crs) (z₀ k crs) (d₀ k crs) *
          PQCommitment.hadamardParityProb (ρ k crs) (z₀ k crs) false ≤
          PQCommitment.hadamardParityProb (ρ k crs) (z₀ k crs) false :=
        mul_le_of_le_one_left (hpar_nonneg crs _ false) (C.verifyProb_le_one _ _ _ _ _)
      have h1 : C.verifyProb k crs (com' k crs) (z₀ k crs) (d₁ k crs) *
          PQCommitment.hadamardParityProb (ρ k crs) (z₀ k crs) true ≤
          PQCommitment.hadamardParityProb (ρ k crs) (z₀ k crs) true :=
        mul_le_of_le_one_left (hpar_nonneg crs _ true) (C.verifyProb_le_one _ _ _ _ _)
      linarith [hpar_sum crs (z₀ k crs)]
    · rw [ite_eq_right hz]
      have h0 : C.verifyProb k crs (com' k crs) (z₀ k crs) (d₀ k crs) *
          PQCommitment.hadamardParityProb (ρ k crs) (z₀ k crs) false ≤
          C.verifyProb k crs (com' k crs) (z₀ k crs) (d₀ k crs) :=
        mul_le_of_le_one_right (C.verifyProb_nonneg _ _ _ _ _) (hpar_le1 crs _ false)
      have h1 : C.verifyProb k crs (com' k crs) (z₁ k crs) (d₁ k crs) *
          PQCommitment.hadamardParityProb (ρ k crs) (z₁ k crs) true ≤
          C.verifyProb k crs (com' k crs) (z₁ k crs) (d₁ k crs) :=
        mul_le_of_le_one_right (C.verifyProb_nonneg _ _ _ _ _) (hpar_le1 crs _ true)
      have hp0 := C.verifyProb_le_one k crs (com' k crs) (z₀ k crs) (d₀ k crs)
      have hp1 := C.verifyProb_le_one k crs (com' k crs) (z₁ k crs) (d₁ k crs)
      have hmin :
          C.verifyProb k crs (com' k crs) (z₀ k crs) (d₀ k crs) +
            C.verifyProb k crs (com' k crs) (z₁ k crs) (d₁ k crs) ≤
          1 + min (C.verifyProb k crs (com' k crs) (z₀ k crs) (d₀ k crs))
                  (C.verifyProb k crs (com' k crs) (z₁ k crs) (d₁ k crs)) := by
        cases le_total (C.verifyProb k crs (com' k crs) (z₀ k crs) (d₀ k crs))
            (C.verifyProb k crs (com' k crs) (z₁ k crs) (d₁ k crs)) with
        | inl h => rw [min_eq_left h]; linarith
        | inr h => rw [min_eq_right h]; linarith
      linarith
  have hsum :
      ∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs *
          (C.pvOpenProb k crs (com' k crs) (ρ k crs) false (z₀ k crs) (d₀ k crs) +
            C.pvOpenProb k crs (com' k crs) (ρ k crs) true (z₁ k crs) (d₁ k crs)) ≤
        ∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs +
        ∑ crs : Fin (crsLen k) → Bool, C.crsProb k crs *
          if z₀ k crs = z₁ k crs then (0 : ℝ)
          else min (C.verifyProb k crs (com' k crs) (z₀ k crs) (d₀ k crs))
                   (C.verifyProb k crs (com' k crs) (z₁ k crs) (d₁ k crs)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun crs _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left (hpt_le crs) (C.crsProb_nonneg k crs)
    linarith
  rw [C.sum_crsProb k] at hsum
  linarith

/-- OWF-based Commitment with PVD theorem (`main.tex:1063`). -/
theorem thm_commitment_pvd_owf {crsLen n m comLen openLen : ℕ → ℕ}
    (F : QOneWayFunction n m) (C : PQCommitment crsLen n comLen openLen)
    (hC_corr : C.Correctness) (hC_bind : C.StatisticallyBinding) (hC_hide : C.Hiding) :
    C.PVDOpeningCorrectness ∧
      CorrectnessOfDeletion (commitPVDFromOWF F C) ∧
      C.PVDStatisticalSumBinding ∧
      CertifiedDeletionSecurity (commitPVDFromOWF F C) :=
  ⟨commit_pvd_opening_correctness F.n_pos C hC_corr,
   pke_pvd_owf_correctness_of_deletion F C.toPQPKE,
   commit_pvd_statistical_sum_binding C hC_bind,
   ⟨pke_pvd_owf_semantic_security F C.toPQPKE hC_hide,
    pke_pvd_owf_everlasting_deletion F C.toPQPKE hC_hide⟩⟩

/-- OWSG-based Commitment with PVD theorem (`main.tex:1165`). -/
theorem thm_commitment_pvd_owsg {crsLen n m comLen openLen : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (C : PQCommitment crsLen n comLen openLen)
    (hC_corr : C.Correctness) (hC_bind : C.StatisticallyBinding) (hC_hide : C.Hiding) :
    C.PVDOpeningCorrectness ∧
      CorrectnessOfDeletion (commitPVDFromOWSG G C) ∧
      C.PVDStatisticalSumBinding ∧
      CertifiedDeletionSecurity (commitPVDFromOWSG G C) :=
  ⟨commit_pvd_opening_correctness G.n_pos C hC_corr,
   pke_pvd_owsg_correctness_of_deletion G C.toPQPKE,
   commit_pvd_statistical_sum_binding C hC_bind,
   ⟨pke_pvd_owsg_semantic_security G C.toPQPKE hC_hide,
    pke_pvd_owsg_everlasting_deletion G C.toPQPKE hC_hide⟩⟩

/-- Concrete non-degenerate identity commitment scheme (0-bit CRS, 0-bit opening, `com = z`,
`verify` checks `com = z`). Satisfies both `Correctness` and exact `StatisticallyBinding`
unconditionally. -/
noncomputable def trivialPQCommitment (n : ℕ → ℕ) (hn : PolynomiallyBounded n) :
    PQCommitment (fun _ ↦ 0) n n (fun _ ↦ 0) where
  poly_crs := PolynomiallyBounded.const 0
  poly_msg := hn
  poly_com := hn
  poly_open := PolynomiallyBounded.const 0
  setup := (QPTFamily.id (PolynomiallyBounded.const 0)).measureQuantum
  commit := ((QPTFamily.id hn).relabelIn
    (fun k ↦ finCongr (Nat.zero_add (n k)))).measureQuantum
  verify := (QPTFamily.eqPair hn).relabelIn
    (fun k ↦ finCongr (show (0 + n k) + (n k + 0) = n k + n k by omega))

/-- Unconditional non-degenerate witness that `trivialPQCommitment` satisfies both `Correctness`
and `StatisticallyBinding` (and hence its PVD compilation satisfies opening correctness and
statistical sum-binding). -/
theorem trivialPQCommitment_correct_and_binding (n : ℕ → ℕ) (hn : PolynomiallyBounded n)
    (hn_pos : ∀ k, 0 < n k) :
    let C := trivialPQCommitment n hn
    C.Correctness ∧ C.StatisticallyBinding ∧
      C.PVDOpeningCorrectness ∧ C.PVDStatisticalSumBinding := by
  let C := trivialPQCommitment n hn
  have hver (k : ℕ) (crs : Fin 0 → Bool) (com z : Fin (n k) → Bool) (d : Fin 0 → Bool) :
      C.verifyProb k crs com z d = if com = z then 1 else 0 := by
    unfold PQCommitment.verifyProb C trivialPQCommitment
    simp only [QPTFamily.relabelIn_circuit, QPTFamily.eqPair_circuit,
      QCircuit.acceptProb_eq_outcomeProb]
    rw [outcomeProb_relabelIn]
    have hmat :
        Matrix.of (fun u v ↦
          tensorBits (tensorBits (pureState (ket crs)) (pureState (ket com)))
            (tensorBits (pureState (ket z)) (pureState (ket d)))
            (u ∘ finCongr (show (0 + n k) + (n k + 0) = n k + n k by omega))
            (v ∘ finCongr (show (0 + n k) + (n k + 0) = n k + n k by omega))) =
        tensorBits (pureState (ket com)) (pureState (ket z)) := by
      ext u v
      have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
      simp only [Matrix.of_apply, tensorBits_apply, pureState_apply, ket_apply]
      simp only [ite_eq_left (h0 _ _), star_one, one_mul, mul_one]
      have h1 (w : Fin (n k + n k) → Bool) :
          (splitBits 0 (n k) (splitBits (0 + n k) (n k + 0)
            (w ∘ finCongr (show (0 + n k) + (n k + 0) = n k + n k by omega))).1).2 =
            (splitBits (n k) (n k) w).1 :=
        funext fun i ↦ congrArg w (Fin.ext (by simp [finCongr]))
      have h2 (w : Fin (n k + n k) → Bool) :
          (splitBits (n k) 0 (splitBits (0 + n k) (n k + 0)
            (w ∘ finCongr (show (0 + n k) + (n k + 0) = n k + n k by omega))).2).1 =
            (splitBits (n k) (n k) w).2 :=
        funext fun i ↦ congrArg w (Fin.ext (by simp [finCongr]))
      rw [h1 u, h1 v, h2 u, h2 v]
    rw [hmat, ← QCircuit.acceptProb_eq_outcomeProb, QCircuit.acceptProb_eqPair]
  have hcorr : C.Correctness := by
    intro z
    have h1 (k : ℕ) : C.openSuccessProb k (z k) = 1 := by
      unfold PQCommitment.openSuccessProb
      have hcom (crs : Fin 0 → Bool) (com : Fin (n k) → Bool) (d : Fin 0 → Bool) :
          C.commitProb k crs (z k) com d = if com = z k then 1 else 0 := by
        unfold PQCommitment.commitProb C trivialPQCommitment
        simp only [QPTFamily.measureQuantum_circuit, QPTFamily.relabelIn_circuit,
          QPTFamily.id_circuit]
        rw [QCircuit.outcomeProb_measureQuantum, evalChannel_relabelIn, QCircuit.evalChannel_id]
        have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
        have hu : ((splitBits (n k) 0).symm (com, d)) ∘ finCongr (Nat.zero_add (n k)) =
            (splitBits 0 (n k)).symm (crs, com) := by
          funext i
          simp only [Function.comp_apply, splitBits_symm_apply, finCongr]
          have hi : ¬(i.val < 0) := Nat.not_lt_zero _
          have hilt : i.val < n k := by omega
          simp [hi, hilt]
        simp only [Matrix.of_apply, tensorBits_apply, pureState_apply, ket_apply]
        have hsp : (splitBits 0 (n k) ((splitBits (n k) 0).symm (com, d) ∘
            finCongr (Nat.zero_add (n k)))).2 = com := by
          rw [hu]; simp
        rw [hsp, ite_eq_left (h0 _ _), one_mul]
        by_cases hcz : com = z k <;> simp [hcz]
      simp_rw [hcom, hver]
      have hinner :
          ∑ com : Fin (n k) → Bool, ∑ _d : Fin 0 → Bool,
            (if com = z k then (1 : ℝ) else 0) * (if com = z k then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (z k)]
        · simp [Finset.sum_const]
        · intro com _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner, mul_one]
      exact C.sum_crsProb k
    have hzero : (fun k ↦ Real.toNNReal (1 - C.openSuccessProb k (z k))) = fun _ ↦ 0 := by
      funext k; rw [h1 k, sub_self, Real.toNNReal_zero]
    rw [hzero]
    exact negligible_zero
  have hbind : C.StatisticallyBinding := by
    intro com z₀ z₁ d₀ d₁
    have hzero : (fun k ↦ Real.toNNReal (∑ crs : Fin 0 → Bool, C.crsProb k crs *
        if z₀ k crs = z₁ k crs then (0 : ℝ)
        else min (C.verifyProb k crs (com k crs) (z₀ k crs) (d₀ k crs))
                 (C.verifyProb k crs (com k crs) (z₁ k crs) (d₁ k crs)))) = fun _ ↦ 0 := by
      funext k
      have hs : ∑ crs : Fin 0 → Bool, C.crsProb k crs *
          (if z₀ k crs = z₁ k crs then (0 : ℝ)
           else min (C.verifyProb k crs (com k crs) (z₀ k crs) (d₀ k crs))
                    (C.verifyProb k crs (com k crs) (z₁ k crs) (d₁ k crs))) = 0 := by
        refine Finset.sum_eq_zero fun crs _ ↦ ?_
        by_cases hz : z₀ k crs = z₁ k crs
        · simp [hz]
        · rw [ite_eq_right hz, hver, hver]
          by_cases hc : com k crs = z₀ k crs
          · have hne : com k crs ≠ z₁ k crs := hc ▸ hz
            rw [ite_eq_left hc, ite_eq_right hne]
            norm_num
          · rw [ite_eq_right hc]
            by_cases hc1 : com k crs = z₁ k crs
            · rw [ite_eq_left hc1]; norm_num
            · rw [ite_eq_right hc1]; norm_num
      rw [hs, Real.toNNReal_zero]
    rw [hzero]
    exact negligible_zero
  exact ⟨hcorr, hbind, commit_pvd_opening_correctness hn_pos C hcorr,
    commit_pvd_statistical_sum_binding C hbind⟩

/-! ### 2. Attribute-Based Encryption with PVD (`main.tex:1063, 1165`) -/

/-- A post-quantum attribute-based encryption scheme `(Setup, KeyGen, Enc, Dec)` for a policy
predicate `sat : ∀ k, (Fin (polLen k) → Bool) → (Fin (attrLen k) → Bool) → Bool`. -/
structure PQABE (mpkLen mskLen attrLen polLen skLen msgLen ctLen : ℕ → ℕ) where
  /-- Polynomial bound on master public-key length. -/
  poly_mpk : PolynomiallyBounded mpkLen
  /-- Polynomial bound on master secret-key length. -/
  poly_msk : PolynomiallyBounded mskLen
  /-- Polynomial bound on attribute length. -/
  poly_attr : PolynomiallyBounded attrLen
  /-- Polynomial bound on policy-description length. -/
  poly_pol : PolynomiallyBounded polLen
  /-- Polynomial bound on policy secret-key length. -/
  poly_sk : PolynomiallyBounded skLen
  /-- Polynomial bound on plaintext length. -/
  poly_msg : PolynomiallyBounded msgLen
  /-- Polynomial bound on ciphertext length. -/
  poly_ct : PolynomiallyBounded ctLen
  /-- Policy satisfaction predicate `sat k f attr`. -/
  sat : ∀ k, (Fin (polLen k) → Bool) → (Fin (attrLen k) → Bool) → Bool
  /-- `Setup(1^λ) → (mpk, msk)`. -/
  setup : QPTFamily (fun _ ↦ 0) (fun k ↦ mpkLen k + mskLen k) (fun _ ↦ 0)
  /-- `KeyGen(msk, f) → sk_f`. -/
  keyGen : QPTFamily (fun k ↦ mskLen k + polLen k) skLen (fun _ ↦ 0)
  /-- `Enc(mpk, attr, z) → ct`. -/
  enc : QPTFamily (fun k ↦ (mpkLen k + attrLen k) + msgLen k) ctLen (fun _ ↦ 0)
  /-- `Dec(sk_f, ct) → z`. -/
  dec : QPTFamily (fun k ↦ skLen k + ctLen k) msgLen (fun _ ↦ 0)

namespace PQABE

/-- Evaluate `r` independent `KeyGen(msk, Q_i)` calls on classical `msk`, producing
`skLen * r` classical qubits `(sk_{Q_0}, ..., sk_{Q_{r-1}})`. -/
noncomputable def evalKeyQueries {mskLen polLen skLen : ℕ}
    (kg : QCircuit (mskLen + polLen) skLen 0) :
    ∀ (r : ℕ), (Fin r → (Fin polLen → Bool)) → QCircuit mskLen 0 (skLen * r)
  | 0, _ => (QCircuit.id mskLen).dropQuantum
  | r + 1, Q =>
      let evalOne : QCircuit mskLen 0 skLen :=
        (((QCircuit.id mskLen).tensor (QCircuit.constPrep (Q (Fin.last r)))).relabelIn
          (finCongr (Nat.add_zero mskLen).symm)).comp kg.decohClassical
      (QCircuit.copyClassical mskLen).comp
        ((evalKeyQueries kg r (fun i ↦ Q i.castSucc)).tensor evalOne)

theorem evalKeyQueries_width_le {mskLen polLen skLen : ℕ}
    (kg : QCircuit (mskLen + polLen) skLen 0) :
    ∀ (r : ℕ) (Q : Fin r → (Fin polLen → Bool)),
      (evalKeyQueries kg r Q).width ≤
        r * (3 * mskLen + polLen + kg.width + skLen + 4) + mskLen + 1
  | 0, _ => by
      change mskLen ≤ 0 * _ + mskLen + 1
      omega
  | r + 1, Q => by
      have ih := evalKeyQueries_width_le kg r (fun i ↦ Q i.castSucc)
      have hcopy : (QCircuit.copyClassical mskLen).width = mskLen + mskLen :=
        QCircuit.copyClassical_width mskLen
      have hdecoh : kg.decohClassical.width = kg.width + skLen :=
        QCircuit.decohClassical_width kg
      have hw : (evalKeyQueries kg (r + 1) Q).width =
          (QCircuit.copyClassical mskLen).width +
            ((evalKeyQueries kg r (fun i ↦ Q i.castSucc)).width +
              ((mskLen + polLen) + kg.decohClassical.width)) := by
        simp only [evalKeyQueries, QCircuit.comp_width]
        rfl
      rw [hw, hcopy, hdecoh]
      have hmul : (r + 1) * (3 * mskLen + polLen + kg.width + skLen + 4) =
          r * (3 * mskLen + polLen + kg.width + skLen + 4) +
            (3 * mskLen + polLen + kg.width + skLen + 4) := Nat.succ_mul _ _
      omega

theorem evalKeyQueries_gates_le {mskLen polLen skLen : ℕ}
    (kg : QCircuit (mskLen + polLen) skLen 0) :
    ∀ (r : ℕ) (Q : Fin r → (Fin polLen → Bool)),
      (evalKeyQueries kg r Q).gates.length ≤
        r * (mskLen + polLen + kg.gates.length + skLen + 1)
  | 0, _ => by
      change ([] : List GateCode).length ≤ _
      simp
  | r + 1, Q => by
      have ih := evalKeyQueries_gates_le kg r (fun i ↦ Q i.castSucc)
      have hcopy : (QCircuit.copyClassical mskLen).gates.length = mskLen :=
        QCircuit.copyClassical_gates_length mskLen
      have hconst : (QCircuit.constPrep (Q (Fin.last r))).gates.length ≤ polLen :=
        QCircuit.constPrep_gates_length_le _
      have hdecoh : kg.decohClassical.gates.length = kg.gates.length + skLen :=
        QCircuit.decohClassical_gates_length kg
      have hrel : ∀ {a b c d : ℕ} (C : QCircuit a c d) (e : Fin b ≃ Fin a),
          (C.relabelIn e).gates.length = C.gates.length := fun _ _ ↦ rfl
      have h1 : (evalKeyQueries kg (r + 1) Q).gates.length =
          (QCircuit.copyClassical mskLen).gates.length +
            ((evalKeyQueries kg r (fun i ↦ Q i.castSucc)).gates.length +
              ((QCircuit.id mskLen).gates.length +
                (QCircuit.constPrep (Q (Fin.last r))).gates.length +
                kg.decohClassical.gates.length)) := by
        change ((QCircuit.copyClassical mskLen).comp
          ((evalKeyQueries kg r (fun i ↦ Q i.castSucc)).tensor
            ((((QCircuit.id mskLen).tensor (QCircuit.constPrep (Q (Fin.last r)))).relabelIn
              (finCongr (Nat.add_zero mskLen).symm)).comp kg.decohClassical))).gates.length = _
        rw [QCircuit.comp_gates_length, QCircuit.tensor_gates_length, QCircuit.comp_gates_length,
          hrel, QCircuit.tensor_gates_length]
      have hid : (QCircuit.id mskLen).gates.length = 0 := rfl
      rw [h1, hcopy, hid, hdecoh]
      have hmul : (r + 1) * (mskLen + polLen + kg.gates.length + skLen + 1) =
          r * (mskLen + polLen + kg.gates.length + skLen + 1) +
            (mskLen + polLen + kg.gates.length + skLen + 1) := Nat.succ_mul _ _
      omega

/-- QPT family generating `q(λ)` secret keys `(sk_{Q_0}, ..., sk_{Q_{q(λ)-1}})` from `msk`. -/
noncomputable def keyQueriesFamily {mpkLen mskLen attrLen polLen skLen msgLen ctLen q : ℕ → ℕ}
    (A : PQABE mpkLen mskLen attrLen polLen skLen msgLen ctLen)
    (hq : PolynomiallyBounded q)
    (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)) :
    QPTFamily mskLen (fun _ ↦ 0) (fun k ↦ skLen k * q k) where
  circuit k := evalKeyQueries (A.keyGen.circuit k) (q k) (Q k)
  poly_width := by
    have hbound : PolynomiallyBounded
        (fun k ↦ q k * (3 * mskLen k + polLen k + (A.keyGen.circuit k).width + skLen k + 4) +
          mskLen k + 1) :=
      ((hq.mul (((((PolynomiallyBounded.const 3).mul A.poly_msk).add A.poly_pol).add
        A.keyGen.poly_width).add A.poly_sk |>.add (PolynomiallyBounded.const 4))).add
        A.poly_msk).add (PolynomiallyBounded.const 1)
    exact hbound.mono_of_le fun k ↦ evalKeyQueries_width_le _ (q k) (Q k)
  poly_gates := by
    have hbound : PolynomiallyBounded
        (fun k ↦ q k * (mskLen k + polLen k + (A.keyGen.circuit k).gates.length + skLen k + 1)) :=
      hq.mul ((((A.poly_msk.add A.poly_pol).add A.keyGen.poly_gates).add A.poly_sk).add
        (PolynomiallyBounded.const 1))
    exact hbound.mono_of_le fun k ↦ evalKeyQueries_gates_le _ (q k) (Q k)

/-- Induced `PQPKE` for an ABE scheme at fixed challenge attribute `attr`, decrypting policy
`fDec`, and polynomial-size list `Q` of adversary key-query policies:
- `pk' = (mpk, sk_{Q_0}, ..., sk_{Q_{q-1}})` (master public key plus all queried secret keys),
- `sk' = sk_{fDec}`,
- `Enc'(pk', z) = A.Enc(mpk, attr, z)`, `Dec'(sk', ct) = A.Dec(sk_{fDec}, ct)`. -/
noncomputable def toPQPKE {mpkLen mskLen attrLen polLen skLen msgLen ctLen q : ℕ → ℕ}
    (A : PQABE mpkLen mskLen attrLen polLen skLen msgLen ctLen)
    (attr : ∀ k, Fin (attrLen k) → Bool)
    (fDec : ∀ k, Fin (polLen k) → Bool)
    (hq : PolynomiallyBounded q)
    (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)) :
    PQPKE (fun k ↦ mpkLen k + skLen k * q k) skLen msgLen ctLen where
  poly_pk := A.poly_mpk.add (A.poly_sk.mul hq)
  poly_sk := A.poly_sk
  poly_msg := A.poly_msg
  poly_ct := A.poly_ct
  gen :=
    let genOneDec : QPTFamily mskLen (fun _ ↦ 0) skLen :=
      (((QPTFamily.id A.poly_msk).tensor (QPTFamily.constPrep A.poly_pol fDec)).relabelIn
        (fun k ↦ finCongr (Nat.add_zero (mskLen k)).symm)).comp
          (A.keyGen.decohClassical A.poly_sk)
    let expandMsk : QPTFamily mskLen (fun _ ↦ 0) (fun k ↦ skLen k * q k + skLen k) :=
      (QPTFamily.copyClassical A.poly_msk).comp ((A.keyQueriesFamily hq Q).tensor genOneDec)
    let full : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0)
        (fun k ↦ (mpkLen k + skLen k * q k) + skLen k) :=
      ((A.setup.decohClassical (A.poly_mpk.add A.poly_msk)).comp
        ((QPTFamily.id A.poly_mpk).tensor expandMsk)).relabelOutQ
          (fun k ↦ finCongr (Nat.add_assoc (mpkLen k) (skLen k * q k) (skLen k)))
    full.measureQuantum
  enc :=
    let keepMpk : QPTFamily (fun k ↦ mpkLen k + skLen k * q k) (fun _ ↦ 0) mpkLen :=
      QPTFamily.dropRight A.poly_mpk (A.poly_sk.mul hq)
    let addAttr : QPTFamily mpkLen (fun _ ↦ 0) (fun k ↦ mpkLen k + attrLen k) :=
      ((QPTFamily.id A.poly_mpk).tensor (QPTFamily.constPrep A.poly_attr attr)).relabelIn
        (fun k ↦ finCongr (Nat.add_zero (mpkLen k)).symm)
    ((keepMpk.comp addAttr).tensor (QPTFamily.id A.poly_msg)).comp A.enc
  dec := A.dec

/-- Decryption correctness of `PQABE` for every satisfied policy/attribute pair `(fDec, attr)`
(and any auxiliary key-query list `Q`). -/
@[expose]
def Correctness {mpkLen mskLen attrLen polLen skLen msgLen ctLen : ℕ → ℕ}
    (A : PQABE mpkLen mskLen attrLen polLen skLen msgLen ctLen) : Prop :=
  ∀ (attr : ∀ k, Fin (attrLen k) → Bool) (fDec : ∀ k, Fin (polLen k) → Bool)
    (_hsat : ∀ k, A.sat k (fDec k) (attr k) = true)
    (q : ℕ → ℕ) (hq : PolynomiallyBounded q) (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)),
    (A.toPQPKE attr fDec hq Q).Correctness

/-- Selective multi-key post-quantum semantic security of `PQABE`: for every challenge attribute
`attr*` and every polynomial-size family `Q` of non-satisfying policies (`sat (Q_i) attr* = false`),
an adversary receiving `(mpk, sk_{Q_0}, ..., sk_{Q_{q-1}}, Enc(mpk, attr*, z))` cannot distinguish
`z₀` from `z₁`. -/
@[expose]
def SelectiveSemanticSecure {mpkLen mskLen attrLen polLen skLen msgLen ctLen : ℕ → ℕ}
    (A : PQABE mpkLen mskLen attrLen polLen skLen msgLen ctLen) : Prop :=
  ∀ (attr : ∀ k, Fin (attrLen k) → Bool) (fDec : ∀ k, Fin (polLen k) → Bool)
    (q : ℕ → ℕ) (hq : PolynomiallyBounded q) (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool))
    (_hunsat : ∀ k (i : Fin (q k)), A.sat k (Q k i) (attr k) = false),
    (A.toPQPKE attr fDec hq Q).SemanticSecure

end PQABE

/-- OWF-based ABE with PVD at challenge attribute `attr`, decrypting policy `fDec`, and queried
policies `Q` (`main.tex:1063`). -/
noncomputable def abePVDFromOWF
    {mpkLen mskLen attrLen polLen skLen n m ctLen q : ℕ → ℕ}
    (F : QOneWayFunction n m)
    (A : PQABE mpkLen mskLen attrLen polLen skLen n ctLen)
    (attr : ∀ k, Fin (attrLen k) → Bool) (fDec : ∀ k, Fin (polLen k) → Bool)
    (hq : PolynomiallyBounded q) (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)) :
    PKEWithPVD (fun k ↦ mpkLen k + skLen k * q k) skLen (fun k ↦ m k + m k)
      (fun k ↦ ctLen k + n k) n :=
  pkePVDFromOWF F (A.toPQPKE attr fDec hq Q)

/-- OWSG-based ABE with PVD (`main.tex:1165`). -/
noncomputable def abePVDFromOWSG
    {mpkLen mskLen attrLen polLen skLen n m ctLen q : ℕ → ℕ}
    (G : OneWayStateGenerator n m)
    (A : PQABE mpkLen mskLen attrLen polLen skLen n ctLen)
    (attr : ∀ k, Fin (attrLen k) → Bool) (fDec : ∀ k, Fin (polLen k) → Bool)
    (hq : PolynomiallyBounded q) (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)) :
    PKEWithPVD (fun k ↦ mpkLen k + skLen k * q k) skLen (fun k ↦ m k + m k)
      (fun k ↦ ctLen k + n k) n :=
  pkePVDFromOWSG G (A.toPQPKE attr fDec hq Q)

/-- OWF-based ABE with PVD theorem (`main.tex:1063`). -/
theorem thm_abe_pvd_owf {mpkLen mskLen attrLen polLen skLen n m ctLen q : ℕ → ℕ}
    (F : QOneWayFunction n m)
    (A : PQABE mpkLen mskLen attrLen polLen skLen n ctLen)
    (hA_corr : A.Correctness) (hA_sem : A.SelectiveSemanticSecure)
    (attr : ∀ k, Fin (attrLen k) → Bool) (fDec : ∀ k, Fin (polLen k) → Bool)
    (hq : PolynomiallyBounded q) (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)) :
    ((∀ k, A.sat k (fDec k) (attr k) = true) →
      CorrectnessOfDecryption (abePVDFromOWF F A attr fDec hq Q)) ∧
    CorrectnessOfDeletion (abePVDFromOWF F A attr fDec hq Q) ∧
    ((∀ k i, A.sat k (Q k i) (attr k) = false) →
      CertifiedDeletionSecurity (abePVDFromOWF F A attr fDec hq Q)) :=
  ⟨fun hsat ↦ pke_pvd_owf_correctness_of_decryption F _ (hA_corr attr fDec hsat q hq Q),
   pke_pvd_owf_correctness_of_deletion F _,
   fun hunsat ↦
     ⟨pke_pvd_owf_semantic_security F _ (hA_sem attr fDec q hq Q hunsat),
      pke_pvd_owf_everlasting_deletion F _ (hA_sem attr fDec q hq Q hunsat)⟩⟩

/-- OWSG-based ABE with PVD theorem (`main.tex:1165`). -/
theorem thm_abe_pvd_owsg {mpkLen mskLen attrLen polLen skLen n m ctLen q : ℕ → ℕ}
    (G : OneWayStateGenerator n m)
    (A : PQABE mpkLen mskLen attrLen polLen skLen n ctLen)
    (hA_corr : A.Correctness) (hA_sem : A.SelectiveSemanticSecure)
    (attr : ∀ k, Fin (attrLen k) → Bool) (fDec : ∀ k, Fin (polLen k) → Bool)
    (hq : PolynomiallyBounded q) (Q : ∀ k, Fin (q k) → (Fin (polLen k) → Bool)) :
    ((∀ k, A.sat k (fDec k) (attr k) = true) →
      CorrectnessOfDecryption (abePVDFromOWSG G A attr fDec hq Q)) ∧
    CorrectnessOfDeletion (abePVDFromOWSG G A attr fDec hq Q) ∧
    ((∀ k i, A.sat k (Q k i) (attr k) = false) →
      CertifiedDeletionSecurity (abePVDFromOWSG G A attr fDec hq Q)) :=
  ⟨fun hsat ↦ pke_pvd_owsg_correctness_of_decryption G _ (hA_corr attr fDec hsat q hq Q),
   pke_pvd_owsg_correctness_of_deletion G _,
   fun hunsat ↦
     ⟨pke_pvd_owsg_semantic_security G _ (hA_sem attr fDec q hq Q hunsat),
      pke_pvd_owsg_everlasting_deletion G _ (hA_sem attr fDec q hq Q hunsat)⟩⟩

end Papers.arxiv_2304_09846
