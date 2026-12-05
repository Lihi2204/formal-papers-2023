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

public import Papers.arxiv_2304_09846.CircuitGadgets
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operational Distinguishing-implies-Mapping Circuit (`dsReverse`)

This module realizes the Distinguishing-implies-Mapping theorem (`impthm:DS`, `main.tex:823-827`)
as an explicit polynomial-size quantum circuit transformer `QCircuit.dsReverse` (`2 |A| + 1` gates,
`A.width + 1` qubits), used in the semantic-security proofs of `const:PKE-PVD-OWF` (`main.tex:1057`)
and `const:PVD-OWSG` (`main.tex:1151`).

## Main definitions

* `Papers.arxiv_2304_09846.QCircuit.dsReverse`: given a distinguisher `A : QCircuit (c + n) 1 0`,
  runs `U_A`, `CNOT(out, anc)`, `U_A†` and measures the `n`-qubit deletion register in place.
* `Papers.arxiv_2304_09846.QPTFamily.dsReverse`: polynomial-size lift of `QCircuit.dsReverse`.

## Main results

* `Papers.arxiv_2304_09846.QCircuit.dsReverse_prob_ge`: for ANY prefix density matrix `ρ_pre`
  and any distinct `x₀ ≠ x₁ : Fin n → Bool`,
  `(p₀ - p₁)² ≤ 4 * (Pr[dsReverse A (ρ_pre, x₀) = x₁] + Pr[dsReverse A (ρ_pre, x₁) = x₀])`.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

namespace QCircuit

/-- **Operational Distinguishing-implies-Mapping circuit** (`impthm:DS`, `main.tex:1057`, `1151`):
given a distinguisher `A : QCircuit (c + n) 1 0`, allocates one extra ancilla qubit `wAnc`,
runs `U_A`, `CNOT(out, wAnc)`, `U_A†` (via `A.gates.reverse`), and measures the `n`-qubit
deletion register in place. -/
abbrev dsReverse {c n : ℕ} (A : QCircuit (c + n) 1 0) : QCircuit (c + n) n 0 where
  width := A.width + 1
  gates :=
    A.gates.map (mapGateCode (Fin.castAddEmb 1)) ++
    [(false, A.width, [(A.outCWires 0).val])] ++
    A.gates.reverse.map (mapGateCode (Fin.castAddEmb 1))
  inWires := A.inWires.trans (Fin.castAddEmb 1)
  outCWires :=
    ⟨fun j ↦ Fin.castAddEmb 1 (A.inWires ⟨c + j.val, by omega⟩), fun j₁ j₂ h ↦ by
      have h1 := A.inWires.injective ((Fin.castAddEmb 1).injective h)
      have hval := congrArg Fin.val h1
      dsimp at hval
      exact Fin.ext (by omega)⟩
  outQWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  out_disjoint _ j := Fin.elim0 j
  wellFormed g hg := by
    simp only [List.mem_append] at hg
    rcases hg with (hg1 | hg2) | hg3
    · rcases List.mem_map.mp hg1 with ⟨g₀, hg₀, rfl⟩
      exact wellFormed_mapGateCode (Fin.castAddEmb 1) (A.wellFormed g₀ hg₀)
    · simp only [List.mem_singleton] at hg2
      subst hg2
      have hlt := (A.outCWires 0).isLt
      refine ⟨by simp, ?_, ?_⟩
      · simp; omega
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> omega
    · rcases List.mem_map.mp hg3 with ⟨g₀, hg₀, rfl⟩
      exact wellFormed_mapGateCode (Fin.castAddEmb 1)
        (A.wellFormed g₀ (List.mem_reverse.mp hg₀))

/-- Width of `dsReverse A` is `A.width + 1`. -/
theorem dsReverse_width {c n : ℕ} (A : QCircuit (c + n) 1 0) :
    (dsReverse A).width = A.width + 1 := rfl

/-- Gate count of `dsReverse A` is `2 * A.gates.length + 1`. -/
theorem dsReverse_gates_length {c n : ℕ} (A : QCircuit (c + n) 1 0) :
    (dsReverse A).gates.length = 2 * A.gates.length + 1 := by
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_reverse]
  omega

/-- Pure-state helper: embeds `φ ⊗ ξ` along `splitBits c n` and `embedInMat A.inWires` into
`EuclideanSpace ℂ (Fin A.width → Bool)`. -/
private noncomputable def embedInputVec {c n : ℕ} (A : QCircuit (c + n) 1 0)
    (φ : Qubits c) (ξ : Qubits n) : EuclideanSpace ℂ (Fin A.width → Bool) :=
  (embedInMat A.inWires).toEuclideanLin
    (WithLp.toLp 2 fun z ↦ φ.ofLp (splitBits c n z).1 * ξ.ofLp (splitBits c n z).2)

private theorem dotProduct_mulVec_star {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (v : β → ℂ) :
    dotProduct (M *ᵥ v) (star (M *ᵥ v)) = dotProduct ((Mᴴ * M) *ᵥ v) (star v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.star_apply, conjTranspose_apply,
    star_sum, star_mul]
  calc
    ∑ a : α, (∑ b₂ : β, M a b₂ * v b₂) * (∑ b₁ : β, star (v b₁) * star (M a b₁))
      = ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, (star (M a b₁) * M a b₂ * v b₂) * star (v b₁) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          ring
    _ = ∑ b₁ : β, ∑ a : α, ∑ b₂ : β, (star (M a b₁) * M a b₂ * v b₂) * star (v b₁) :=
          Finset.sum_comm
    _ = ∑ b₁ : β, (∑ b₂ : β, (∑ a : α, star (M a b₁) * M a b₂) * v b₂) * star (v b₁) := by
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]

private theorem norm_embedInputVec {c n : ℕ} (A : QCircuit (c + n) 1 0)
    (φ : Qubits c) (ξ : Qubits n) :
    ‖embedInputVec A φ ξ‖ = ‖φ‖ * ‖ξ‖ := by
  set v : Qubits (c + n) :=
    WithLp.toLp 2 fun z ↦ φ.ofLp (splitBits c n z).1 * ξ.ofLp (splitBits c n z).2
  have hv_norm : ‖v‖ = ‖φ‖ * ‖ξ‖ := by
    have hsq : ‖v‖ ^ 2 = (‖φ‖ * ‖ξ‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [v, norm_mul, mul_pow]
      rw [← Equiv.sum_comp (splitBits c n).symm, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    nlinarith [norm_nonneg v, mul_nonneg (norm_nonneg φ) (norm_nonneg ξ)]
  have hiso_norm : ‖(embedInMat A.inWires).toEuclideanLin v‖ = ‖v‖ := by
    have hsq : ‖(embedInMat A.inWires).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hinner :
          inner ℂ ((embedInMat A.inWires).toEuclideanLin v)
            ((embedInMat A.inWires).toEuclideanLin v) = inner ℂ v v := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct]
        change dotProduct (embedInMat A.inWires *ᵥ v.ofLp)
          (star (embedInMat A.inWires *ᵥ v.ofLp)) = dotProduct v.ofLp (star v.ofLp)
        rw [dotProduct_mulVec_star, embedInMat_conjTranspose_mul, Matrix.one_mulVec]
      have hre := congrArg (RCLike.re : ℂ → ℝ) hinner
      simpa only [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re] using hre
    nlinarith [norm_nonneg ((embedInMat A.inWires).toEuclideanLin v), norm_nonneg v]
  exact hiso_norm.trans hv_norm

private theorem isProjector_diagonal_ite {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    IsProjector (Matrix.diagonal fun s : α ↦ if p s then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; split_ifs <;> simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  · ext a b
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; split_ifs <;> simp
    · simp [hab]

/-- **Operational Distinguishing-implies-Mapping inequality**: for ANY distinguisher
`A : QCircuit (c + n) 1 0`, ANY prefix density matrix `ρ_pre`, and ANY distinct `x₀ ≠ x₁`,
`(p₀ - p₁)² ≤ 4 * (Pr[dsReverse A (ρ_pre, x₀) = x₁] + Pr[dsReverse A (ρ_pre, x₁) = x₀])`. -/
theorem dsReverse_prob_ge {c n : ℕ} (A : QCircuit (c + n) 1 0)
    {ρ_pre : Matrix (Fin c → Bool) (Fin c → Bool) ℂ} (hρ_pre : IsDensityMatrix ρ_pre)
    {x₀ x₁ : Fin n → Bool} (hne : x₀ ≠ x₁) :
    (A.acceptProb (tensorBits ρ_pre (pureState (deletionState x₀ x₁ false))) -
      A.acceptProb (tensorBits ρ_pre (pureState (deletionState x₀ x₁ true)))) ^ 2 ≤
      4 * ((dsReverse A).outcomeProb (tensorBits ρ_pre (pureState (ket x₀))) x₁ +
        (dsReverse A).outcomeProb (tensorBits ρ_pre (pureState (ket x₁))) x₀) := by
  classical
  -- Projectors on `Fin A.width → Bool`: `P_out` (A outputs 1), `D = U† P_out U`, and `Q x`.
  let P_out : Matrix (Fin A.width → Bool) (Fin A.width → Bool) ℂ :=
    Matrix.diagonal fun s ↦ if s (A.outCWires 0) = true then 1 else 0
  let D : Matrix (Fin A.width → Bool) (Fin A.width → Bool) ℂ :=
    A.unitary.1ᴴ * P_out * A.unitary.1
  let Q (x : Fin n → Bool) : Matrix (Fin A.width → Bool) (Fin A.width → Bool) ℂ :=
    Matrix.diagonal fun s ↦
      if ∀ j : Fin n, s (A.inWires ⟨c + j.val, by omega⟩) = x j then 1 else 0
  have hP_out : IsProjector P_out := isProjector_diagonal_ite _
  have hD : IsProjector D := hP_out.conj_unitary A.unitary.2
  have hQ (x : Fin n → Bool) : IsProjector (Q x) := isProjector_diagonal_ite _
  have hQ_orth : Q x₀ * Q x₁ = 0 := by
    ext s t
    simp only [Q, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte]
      split_ifs with h0 h1
      · exfalso
        exact hne (funext fun j ↦ (h0 j).symm.trans (h1 j))
      · simp
      · simp
      · simp
    · simp [hst]
  -- Step 1: exact `dsReverse A` unitary matrix on the `wAnc = false → true` block equals `D`.
  have hds_unitary (y z : Fin (A.width + 1) → Bool)
      (hz : z (Fin.last A.width) = false) (hy : y (Fin.last A.width) = true) :
      (dsReverse A).unitary.1 y z = D (y ∘ Fin.castAddEmb 1) (z ∘ Fin.castAddEmb 1) := by
    have hU : (dsReverse A).unitary.1 =
        (Circuit.matrix ((Circuit.ofCodes A.width A.gates.reverse).mapWires
          (Fin.castAddEmb 1))).1 *
        (Circuit.matrix (Circuit.ofCodes (A.width + 1)
          [(false, A.width, [(A.outCWires 0).val])])).1 *
        (Circuit.matrix ((Circuit.ofCodes A.width A.gates).mapWires (Fin.castAddEmb 1))).1 := by
      rw [unitary_eq_matrix]
      simp only [dsReverse, Circuit.ofCodes_append, Circuit.matrix_append,
        ofCodes_map_mapGateCode _ A.wellFormed,
        ofCodes_map_mapGateCode _ (fun g hg ↦ A.wellFormed g (List.mem_reverse.mp hg)),
        Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hU, Matrix.mul_apply]
    let cIdx : Fin (A.width + 1) := Fin.castAddEmb 1 (A.outCWires 0)
    let tIdx : Fin (A.width + 1) := Fin.last A.width
    have hct : cIdx ≠ tIdx := fun h ↦ by
      have hval := congrArg Fin.val h
      simp only [cIdx, tIdx, Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_last] at hval
      exact absurd hval (ne_of_lt (A.outCWires 0).isLt)
    let lift (r : Fin A.width → Bool) (bit : Bool) : Fin (A.width + 1) → Bool :=
      fun w ↦ if h : w.val < A.width then r ⟨w.val, h⟩ else bit
    have hlift_emb (r : Fin A.width → Bool) (bit : Bool) :
        lift r bit ∘ Fin.castAddEmb 1 = r := funext fun i ↦ by simp [lift, i.isLt]
    have hlift_last (r : Fin A.width → Bool) (bit : Bool) :
        lift r bit (Fin.last A.width) = bit := by simp [lift]
    have hstep :
        (∑ t₁ : Fin (A.width + 1) → Bool,
            ((Circuit.matrix ((Circuit.ofCodes A.width A.gates.reverse).mapWires
                (Fin.castAddEmb 1))).1 *
              (Circuit.matrix (Circuit.ofCodes (A.width + 1)
                [(false, A.width, [(A.outCWires 0).val])])).1) y t₁ *
            (Circuit.matrix ((Circuit.ofCodes A.width A.gates).mapWires
              (Fin.castAddEmb 1))).1 t₁ z) =
          ∑ r : Fin A.width → Bool,
            ((Circuit.matrix (Circuit.ofCodes A.width A.gates.reverse)).1
                (y ∘ Fin.castAddEmb 1) r *
              (if r (A.outCWires 0) = true then (1 : ℂ) else 0)) *
            (Circuit.matrix (Circuit.ofCodes A.width A.gates)).1 r (z ∘ Fin.castAddEmb 1) := by
      have hsub :
          (∑ t₁ : Fin (A.width + 1) → Bool,
              ((Circuit.matrix ((Circuit.ofCodes A.width A.gates.reverse).mapWires
                  (Fin.castAddEmb 1))).1 *
                (Circuit.matrix (Circuit.ofCodes (A.width + 1)
                  [(false, A.width, [(A.outCWires 0).val])])).1) y t₁ *
              (Circuit.matrix ((Circuit.ofCodes A.width A.gates).mapWires
                (Fin.castAddEmb 1))).1 t₁ z) =
            ∑ t₁ ∈ Finset.univ.image (fun r ↦ lift r false),
              ((Circuit.matrix ((Circuit.ofCodes A.width A.gates.reverse).mapWires
                  (Fin.castAddEmb 1))).1 *
                (Circuit.matrix (Circuit.ofCodes (A.width + 1)
                  [(false, A.width, [(A.outCWires 0).val])])).1) y t₁ *
              (Circuit.matrix ((Circuit.ofCodes A.width A.gates).mapWires
                (Fin.castAddEmb 1))).1 t₁ z := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t₁ _ htnot ↦ ?_
        rw [Circuit.matrix_mapWires]
        by_cases ha : AgreeOff (Fin.castAddEmb 1) t₁ z
        · exfalso
          apply htnot
          refine Finset.mem_image.mpr
            ⟨t₁ ∘ Fin.castAddEmb 1, Finset.mem_univ _, funext fun w ↦ ?_⟩
          by_cases hlt : w.val < A.width
          · simp [lift, hlt]
          · have hweq : w = Fin.last A.width := Fin.ext (by dsimp; omega)
            subst hweq
            have hnot : ∀ i : Fin A.width, Fin.castAddEmb 1 i ≠ Fin.last A.width := fun i hi ↦ by
              have := congrArg Fin.val hi; simp at this; omega
            simp only [lift, hlt, ↓reduceDIte]
            exact ((ha (Fin.last A.width) hnot).trans hz).symm
        · simp [ha]
      rw [hsub, Finset.sum_image (fun r₁ _ r₂ _ hr ↦ funext fun i ↦ by
        have := congrFun hr (Fin.castAddEmb 1 i)
        simpa [lift, i.isLt] using this)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hag1 : AgreeOff (Fin.castAddEmb 1) (lift r false) z := fun w hw ↦ by
        have hweq : w = Fin.last A.width := Fin.ext (by
          have hnotlt : ¬(w.val < A.width) := fun h ↦ hw ⟨w.val, h⟩ (Fin.ext rfl)
          dsimp; omega)
        subst hweq
        simp [hlift_last, hz]
      rw [Circuit.matrix_mapWires, ite_eq_left hag1, hlift_emb]
      congr 1
      rw [Matrix.mul_apply]
      have hterm2 (t₂ : Fin (A.width + 1) → Bool) :
          (Circuit.matrix ((Circuit.ofCodes A.width A.gates.reverse).mapWires
              (Fin.castAddEmb 1))).1 y t₂ *
            (Circuit.matrix (Circuit.ofCodes (A.width + 1)
              [(false, A.width, [(A.outCWires 0).val])])).1 t₂ (lift r false) =
          if t₂ = lift r true then
            (Circuit.matrix (Circuit.ofCodes A.width A.gates.reverse)).1
                (y ∘ Fin.castAddEmb 1) r *
              (if r (A.outCWires 0) = true then (1 : ℂ) else 0)
          else 0 := by
        have hcode : ([(false, A.width, [(A.outCWires 0).val])] : List GateCode) =
            [(false, tIdx.val, [cIdx.val])] := rfl
        rw [Circuit.matrix_mapWires, hcode, matrix_single_cnot cIdx tIdx hct t₂ (lift r false)]
        by_cases ht2 : t₂ = lift r true
        · subst ht2
          have hag2 : AgreeOff (Fin.castAddEmb 1) y (lift r true) := fun w hw ↦ by
            have hweq : w = Fin.last A.width := Fin.ext (by
              have hnotlt : ¬(w.val < A.width) := fun h ↦ hw ⟨w.val, h⟩ (Fin.ext rfl)
              dsimp; omega)
            subst hweq
            simp [hlift_last, hy]
          rw [ite_eq_left rfl, ite_eq_left hag2, hlift_emb]
          have hcnot_iff :
              (lift r false = fun w ↦ if w = tIdx then xor (lift r true tIdx) (lift r true cIdx)
                else lift r true w) ↔ r (A.outCWires 0) = true := by
            constructor
            · intro heq
              have hlast := congrFun heq tIdx
              have hrc : lift r true cIdx = r (A.outCWires 0) := by
                simp [lift, cIdx, (A.outCWires 0).isLt]
              dsimp only [tIdx] at hlast
              simp only [hlift_last, ↓reduceIte, hrc, Bool.true_xor] at hlast
              cases hr0 : r (A.outCWires 0) <;> simp [hr0] at hlast ⊢
            · intro hr0
              funext w
              by_cases hwt : w = tIdx
              · subst hwt
                have hrc : lift r true cIdx = true := by
                  simp [lift, cIdx, (A.outCWires 0).isLt, hr0]
                dsimp only [tIdx]
                simp [hlift_last, hrc]
              · have hlt : w.val < A.width := by
                  have hne : w.val ≠ A.width := fun h ↦ hwt (Fin.ext h)
                  omega
                simp [lift, hlt, hwt]
          by_cases hr0 : r (A.outCWires 0) = true
          · rw [ite_eq_left (hcnot_iff.mpr hr0), ite_eq_left hr0]
          · rw [ite_eq_right (mt hcnot_iff.mp hr0), ite_eq_right hr0]
        · rw [ite_eq_right ht2]
          split_ifs with ha hc
          · exfalso
            apply ht2
            funext w
            by_cases hwt : w = tIdx
            · subst hwt
              have hnot : ∀ i : Fin A.width, Fin.castAddEmb 1 i ≠ tIdx := fun i hi ↦ by
                have := congrArg Fin.val hi; simp [tIdx] at this; omega
              have h1 := ha tIdx hnot
              dsimp only [tIdx] at h1 ⊢
              rw [← h1, hy, hlift_last]
            · have hlt : w.val < A.width := by
                have hne : w.val ≠ A.width := fun h ↦ hwt (Fin.ext h)
                omega
              have hw := congrFun hc w
              simp only [hwt, ↓reduceIte] at hw
              rw [← hw]
              simp [lift, hlt]
          all_goals simp
      simp_rw [hterm2]
      rw [Fintype.sum_eq_single (lift r true) (fun t₂ ht ↦ by simp [ht])]
      simp
    rw [hstep]
    have hD_mat : D = (A.unitary.1ᴴ * P_out) * A.unitary.1 := rfl
    rw [hD_mat, Matrix.mul_apply]
    simp only [P_out, Matrix.mul_diagonal, unitary_eq_matrix, matrix_ofCodes_reverse,
      Matrix.star_eq_conjTranspose, Unitary.coe_star]
  -- Step 2: prove the pure-state bound for any unit vector `φ : Qubits c` using `impthm:DS`.
  have hpure (φ : Qubits c) (hφ : ‖φ‖ = 1) :
      (A.acceptProb (tensorBits (pureState φ) (pureState (deletionState x₀ x₁ false))) -
        A.acceptProb (tensorBits (pureState φ) (pureState (deletionState x₀ x₁ true)))) ^ 2 ≤
        4 * ((dsReverse A).outcomeProb (tensorBits (pureState φ) (pureState (ket x₀))) x₁ +
          (dsReverse A).outcomeProb (tensorBits (pureState φ) (pureState (ket x₁))) x₀) := by
    have haccept_eq (ξ : Qubits n) :
        A.acceptProb (tensorBits (pureState φ) (pureState ξ)) =
          ‖D.toEuclideanLin (embedInputVec A φ ξ)‖ ^ 2 := by
      set v : Qubits (c + n) :=
        WithLp.toLp 2 fun z ↦ φ.ofLp (splitBits c n z).1 * ξ.ofLp (splitBits c n z).2
      have htb : tensorBits (pureState φ) (pureState ξ) = pureState v := by
        ext z₁ z₂; simp [tensorBits_apply, pureState_apply, v, star_mul]; ring
      rw [htb, acceptProb_eq_outcomeProb, outcomeProb_eq_re_trace, evalBranch_eq_sum,
        Matrix.trace_sum]
      have h0 : ∀ q : Fin 0 → Bool, q = Fin.elim0 := fun q ↦ funext fun i ↦ Fin.elim0 i
      have hL :
          (∑ g : A.Garbage → Bool,
              (A.krausOp (fun _ ↦ true) g * pureState v *
                (A.krausOp (fun _ ↦ true) g)ᴴ).trace).re =
            ∑ s : Fin A.width → Bool,
              if s (A.outCWires 0) = true then
                ‖(A.unitary.1.toEuclideanLin (embedInputVec A φ ξ)).ofLp s‖ ^ 2
              else 0 := by
        have hterm (g : A.Garbage → Bool) :
            ((A.krausOp (fun _ ↦ true) g * pureState v *
                (A.krausOp (fun _ ↦ true) g)ᴴ).trace).re =
              ‖(A.unitary.1.toEuclideanLin (embedInputVec A φ ξ)).ofLp
                (A.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g))‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
            pureState_apply, krausOp_apply]
          rw [Fintype.sum_eq_single Fin.elim0 (fun q hq ↦ (hq (h0 q)).elim)]
          set s := A.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g)
          have hval :
              (A.unitary.1.toEuclideanLin (embedInputVec A φ ξ)).ofLp s =
                ∑ z : Fin (c + n) → Bool, A.isometry s z * v.ofLp z := by
            change (A.unitary.1 *ᵥ (embedInMat A.inWires *ᵥ v.ofLp)) s = _
            rw [Matrix.mulVec_mulVec]
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [A.isometry_apply s z]
            simp [Matrix.mul_apply, embedInMat_apply]
          have hfac :
              (∑ b, (∑ a, A.isometry s a * (v.ofLp a * star (v.ofLp b))) *
                  star (A.isometry s b)) =
                (∑ a, A.isometry s a * v.ofLp a) * star (∑ b, A.isometry s b * v.ofLp b) := by
            rw [star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [star_mul, v]
            ring
          rw [hfac, ← hval, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
            Complex.ofReal_re]
        rw [Complex.re_sum]
        simp_rw [hterm]
        symm
        have hsum_split :
            (∑ s : Fin A.width → Bool,
                if s (A.outCWires 0) = true then
                  ‖(A.unitary.1.toEuclideanLin (embedInputVec A φ ξ)).ofLp s‖ ^ 2
                else 0) =
              ∑ p : ((Fin 1 → Bool) × (Fin 0 → Bool)) × (A.Garbage → Bool),
                if (A.outSplitEquiv.symm p) (A.outCWires 0) = true then
                  ‖(A.unitary.1.toEuclideanLin (embedInputVec A φ ξ)).ofLp
                    (A.outSplitEquiv.symm p)‖ ^ 2
                else 0 :=
          (Equiv.sum_comp A.outSplitEquiv.symm _).symm
        rw [hsum_split, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have h1 : ∀ b : Fin 1 → Bool, b = (fun _ ↦ true) ∨ b = (fun _ ↦ false) := fun b ↦ by
          cases hb : b 0
          · right; funext i; fin_cases i; exact hb
          · left; funext i; fin_cases i; exact hb
        rw [Fintype.sum_eq_single (fun _ ↦ true)]
        · rw [Fintype.sum_eq_single Fin.elim0 (fun q hq ↦ (hq (h0 q)).elim)]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hco := A.outSplitEquiv_symm_outC (fun _ ↦ true) Fin.elim0 g 0
          simp [hco]
        · intro b hb
          have hbf : b = fun _ ↦ false := (h1 b).resolve_left hb
          subst hbf
          refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun g _ ↦ ?_
          have hco := A.outSplitEquiv_symm_outC (fun _ ↦ false) q g 0
          simp [hco]
      rw [hL]
      have hD_norm :
          ‖D.toEuclideanLin (embedInputVec A φ ξ)‖ ^ 2 =
            ‖P_out.toEuclideanLin (A.unitary.1.toEuclideanLin (embedInputVec A φ ξ))‖ ^ 2 := by
        have hinner :
            inner ℂ (D.toEuclideanLin (embedInputVec A φ ξ))
              (D.toEuclideanLin (embedInputVec A φ ξ)) =
            inner ℂ (P_out.toEuclideanLin (A.unitary.1.toEuclideanLin (embedInputVec A φ ξ)))
              (P_out.toEuclideanLin (A.unitary.1.toEuclideanLin (embedInputVec A φ ξ))) := by
          have hU1 : A.unitary.1 * A.unitary.1ᴴ = 1 := by
            simpa only [Matrix.star_eq_conjTranspose] using
              (Matrix.mem_unitaryGroup_iff).mp A.unitary.2
          have hvec (M N : Matrix (Fin A.width → Bool) (Fin A.width → Bool) ℂ) (w : _) :
              M.toEuclideanLin (N.toEuclideanLin w) = (M * N).toEuclideanLin w := by
            ext i; simp [Matrix.mulVec_mulVec]
          set u := A.unitary.1.toEuclideanLin (embedInputVec A φ ξ)
          have hDu : D.toEuclideanLin (embedInputVec A φ ξ) =
              A.unitary.1ᴴ.toEuclideanLin (P_out.toEuclideanLin u) := by
            simp only [u, D, hvec, Matrix.mul_assoc]
          rw [hDu]
          simp only [EuclideanSpace.inner_eq_star_dotProduct]
          change dotProduct (A.unitary.1ᴴ *ᵥ (P_out.toEuclideanLin u).ofLp)
            (star (A.unitary.1ᴴ *ᵥ (P_out.toEuclideanLin u).ofLp)) = _
          rw [dotProduct_mulVec_star, Matrix.conjTranspose_conjTranspose, hU1, Matrix.one_mulVec]
        have hre := congrArg (RCLike.re : ℂ → ℝ) hinner
        simpa only [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re] using hre
      rw [hD_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change (if s (A.outCWires 0) = true then _ else _) =
        ‖(P_out *ᵥ (A.unitary.1.toEuclideanLin (embedInputVec A φ ξ)).ofLp) s‖ ^ 2
      simp only [P_out, Matrix.mulVec_diagonal]
      split_ifs <;> simp
    have hmap_ge (a b : Fin n → Bool) :
        ‖(Q b).toEuclideanLin (D.toEuclideanLin (embedInputVec A φ (ket a)))‖ ^ 2 ≤
          (dsReverse A).outcomeProb (tensorBits (pureState φ) (pureState (ket a))) b := by
      set v : Qubits (c + n) :=
        WithLp.toLp 2 fun z ↦ φ.ofLp (splitBits c n z).1 * (ket a).ofLp (splitBits c n z).2
      have htb : tensorBits (pureState φ) (pureState (ket a)) = pureState v := by
        ext z₁ z₂
        simp only [tensorBits_apply, pureState_apply, ket_apply, v]
        split_ifs <;> simp
      rw [htb, outcomeProb_eq_re_trace, evalBranch_eq_sum, Matrix.trace_sum, Complex.re_sum]
      have h0 : ∀ q : Fin 0 → Bool, q = Fin.elim0 := fun q ↦ funext fun i ↦ Fin.elim0 i
      have hterm (g : (dsReverse A).Garbage → Bool) :
          (((dsReverse A).krausOp b g * pureState v * ((dsReverse A).krausOp b g)ᴴ).trace).re =
            ‖∑ z : Fin (c + n) → Bool,
              (dsReverse A).isometry ((dsReverse A).outSplitEquiv.symm ((b, Fin.elim0), g)) z *
                v.ofLp z‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
          pureState_apply, krausOp_apply]
        rw [Fintype.sum_eq_single Fin.elim0 (fun q hq ↦ (hq (h0 q)).elim)]
        set y := (dsReverse A).outSplitEquiv.symm ((b, Fin.elim0), g)
        have hfac :
            (∑ j, (∑ i, (dsReverse A).isometry y i * (v.ofLp i * star (v.ofLp j))) *
                star ((dsReverse A).isometry y j)) =
              (∑ i, (dsReverse A).isometry y i * v.ofLp i) *
                star (∑ j, (dsReverse A).isometry y j * v.ofLp j) := by
          rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [star_mul, v]
          ring
        rw [hfac, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hterm]
      have hwAnc : ¬∃ s, (dsReverse A).outWires s = Fin.last A.width := by
        rintro ⟨s, hs⟩
        cases s with
        | inl j =>
          rw [outWires_inl] at hs
          have hval := congrArg Fin.val hs
          simp only [dsReverse, Fin.castAddEmb_apply, Fin.val_last] at hval
          exact absurd hval (ne_of_lt (A.inWires ⟨c + j.val, by omega⟩).isLt)
        | inr j => exact Fin.elim0 j
      let gAnc : (dsReverse A).Garbage := ⟨Fin.last A.width, hwAnc⟩
      have hge_filter :
          (∑ g ∈ Finset.univ.filter (fun g : (dsReverse A).Garbage → Bool ↦ g gAnc = true),
              ‖∑ z : Fin (c + n) → Bool,
                (dsReverse A).isometry ((dsReverse A).outSplitEquiv.symm ((b, Fin.elim0), g)) z *
                  v.ofLp z‖ ^ 2) ≤
            ∑ g : (dsReverse A).Garbage → Bool,
              ‖∑ z : Fin (c + n) → Bool,
                (dsReverse A).isometry ((dsReverse A).outSplitEquiv.symm ((b, Fin.elim0), g)) z *
                  v.ofLp z‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      refine le_trans ?_ hge_filter
      rw [EuclideanSpace.norm_sq_eq]
      have hQb_sum :
          (∑ s : Fin A.width → Bool,
              ‖((Q b).toEuclideanLin (D.toEuclideanLin
                (embedInputVec A φ (ket a)))).ofLp s‖ ^ 2) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin A.width → Bool ↦
                ∀ j : Fin n, s (A.inWires ⟨c + j.val, by omega⟩) = b j),
              ‖(D.toEuclideanLin (embedInputVec A φ (ket a))).ofLp s‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change ‖(Q b *ᵥ (D.toEuclideanLin (embedInputVec A φ (ket a))).ofLp) s‖ ^ 2 = _
        simp only [Q, Matrix.mulVec_diagonal]
        split_ifs <;> simp
      rw [hQb_sum]
      refine le_of_eq (Finset.sum_nbij'
        (fun s g ↦ if hlt : g.1.val < A.width then s ⟨g.1.val, hlt⟩ else true)
        (fun g ↦ ((dsReverse A).outSplitEquiv.symm ((b, Fin.elim0), g)) ∘ Fin.castAddEmb 1)
        ?_ ?_ ?_ ?_ ?_)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        simp [gAnc]
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        intro j
        exact (dsReverse A).outSplitEquiv_symm_outC b Fin.elim0 g j
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        funext w
        by_cases hc : ∃ j : Fin n, A.inWires ⟨c + j.val, by omega⟩ = w
        · rcases hc with ⟨j, rfl⟩
          have hL := (dsReverse A).outSplitEquiv_symm_outC b Fin.elim0
            (fun g ↦ if hlt : g.1.val < A.width then s ⟨g.1.val, hlt⟩ else true) j
          exact hL.trans (hs j).symm
        · have hw : ¬∃ u, (dsReverse A).outWires u = Fin.castAddEmb 1 w := by
            rintro ⟨u, hu⟩
            cases u with
            | inl j => exact hc ⟨j, (Fin.castAddEmb 1).injective hu⟩
            | inr j => exact Fin.elim0 j
          have hL := (dsReverse A).outSplitEquiv_symm_garbage b Fin.elim0
            (fun g ↦ if hlt : g.1.val < A.width then s ⟨g.1.val, hlt⟩ else true)
            ⟨Fin.castAddEmb 1 w, hw⟩
          simpa [w.isLt] using hL
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        funext u
        by_cases hlt : u.1.val < A.width
        · simp only [hlt, ↓reduceDIte, Function.comp_apply]
          have heq : Fin.castAddEmb 1 ⟨u.1.val, hlt⟩ = u.1 := Fin.ext rfl
          rw [heq]
          exact (dsReverse A).outSplitEquiv_symm_garbage b Fin.elim0 g u
        · simp only [hlt, ↓reduceDIte]
          have hueq : u = gAnc :=
            Subtype.ext (Fin.ext (by have := u.1.isLt; dsimp [gAnc, dsReverse] at *; omega))
          rw [hueq, hg]
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        set g_s : (dsReverse A).Garbage → Bool :=
          fun g ↦ if hlt : g.1.val < A.width then s ⟨g.1.val, hlt⟩ else true
        set y := (dsReverse A).outSplitEquiv.symm ((b, Fin.elim0), g_s)
        have hy_emb : y ∘ Fin.castAddEmb 1 = s := by
          funext w
          by_cases hc : ∃ j : Fin n, A.inWires ⟨c + j.val, by omega⟩ = w
          · rcases hc with ⟨j, rfl⟩
            exact ((dsReverse A).outSplitEquiv_symm_outC b Fin.elim0 g_s j).trans (hs j).symm
          · have hw : ¬∃ u, (dsReverse A).outWires u = Fin.castAddEmb 1 w := by
              rintro ⟨u, hu⟩
              cases u with
              | inl j => exact hc ⟨j, (Fin.castAddEmb 1).injective hu⟩
              | inr j => exact Fin.elim0 j
            simpa [g_s, w.isLt] using
              (dsReverse A).outSplitEquiv_symm_garbage b Fin.elim0 g_s ⟨Fin.castAddEmb 1 w, hw⟩
        have hy_last : y (Fin.last A.width) = true := by
          simpa [g_s, gAnc] using (dsReverse A).outSplitEquiv_symm_garbage b Fin.elim0 g_s gAnc
        congr 2
        change (D *ᵥ (embedInMat A.inWires *ᵥ v.ofLp)) s = _
        rw [Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        congr 1
        rw [(dsReverse A).isometry_apply y z]
        have hz_last :
            glue (dsReverse A).inWires z (bitZero (A.width + 1)) (Fin.last A.width) = false := by
          apply glue_of_not
          intro i hi
          have hval := congrArg Fin.val hi
          simp only [dsReverse, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
            Fin.val_castAdd, Fin.val_last] at hval
          exact absurd hval (ne_of_lt (A.inWires i).isLt)
        have hz_emb :
            glue (dsReverse A).inWires z (bitZero (A.width + 1)) ∘ Fin.castAddEmb 1 =
              glue A.inWires z (bitZero A.width) := by
          funext w
          by_cases hi : ∃ i, A.inWires i = w
          · rcases hi with ⟨i, rfl⟩
            have hL := glue_apply_emb (dsReverse A).inWires z (bitZero (A.width + 1)) i
            have hR := glue_apply_emb A.inWires z (bitZero A.width) i
            exact hL.trans hR.symm
          · have hL := glue_of_not (dsReverse A).inWires z (bitZero (A.width + 1)) fun i h ↦
              hi ⟨i, (Fin.castAddEmb 1).injective h⟩
            have hR := glue_of_not A.inWires z (bitZero A.width) fun i h ↦ hi ⟨i, h⟩
            exact hL.trans hR.symm
        rw [hds_unitary y _ hz_last hy_last, hy_emb, hz_emb]
        simp [Matrix.mul_apply, embedInMat_apply]
    -- Apply `distinguishing_implies_mapping` (`impthm:DS`) directly.
    set ψ₀ := embedInputVec A φ (ket x₀)
    set ψ₁ := embedInputVec A φ (ket x₁)
    set ψ_plus := embedInputVec A φ (deletionState x₀ x₁ false)
    set ψ_minus := embedInputVec A φ (deletionState x₀ x₁ true)
    have hψ_plus_eq : ψ_plus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ψ₀ + ψ₁) := by
      ext s
      simp only [ψ_plus, ψ₀, ψ₁, embedInputVec]
      change (embedInMat A.inWires *ᵥ fun z ↦
          φ.ofLp (splitBits c n z).1 * (deletionState x₀ x₁ false).ofLp (splitBits c n z).2) s =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((embedInMat A.inWires *ᵥ fun z ↦
              φ.ofLp (splitBits c n z).1 * (ket x₀).ofLp (splitBits c n z).2) s +
           (embedInMat A.inWires *ᵥ fun z ↦
              φ.ofLp (splitBits c n z).1 * (ket x₁).ofLp (splitBits c n z).2) s)
      simp only [Matrix.mulVec, dotProduct, deletionState_apply, phaseSign_false, one_mul,
        ket_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    have hψ_minus_eq : ψ_minus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ψ₀ - ψ₁) := by
      ext s
      simp only [ψ_minus, ψ₀, ψ₁, embedInputVec]
      change (embedInMat A.inWires *ᵥ fun z ↦
          φ.ofLp (splitBits c n z).1 * (deletionState x₀ x₁ true).ofLp (splitBits c n z).2) s =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((embedInMat A.inWires *ᵥ fun z ↦
              φ.ofLp (splitBits c n z).1 * (ket x₀).ofLp (splitBits c n z).2) s -
           (embedInMat A.inWires *ᵥ fun z ↦
              φ.ofLp (splitBits c n z).1 * (ket x₁).ofLp (splitBits c n z).2) s)
      simp only [Matrix.mulVec, dotProduct, deletionState_apply, phaseSign_true,
        ket_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    have hQ_eq (a b : Fin n → Bool) :
        (Q b).toEuclideanLin (embedInputVec A φ (ket a)) =
          if b = a then embedInputVec A φ (ket a) else 0 := by
      ext s
      change (Q b *ᵥ (embedInMat A.inWires *ᵥ _)) s = _
      dsimp only [Q]
      rw [Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct, embedInMat_apply, ket_apply]
      by_cases hba : b = a
      · subst hba
        rw [ite_eq_left rfl]
        change _ = (embedInMat A.inWires *ᵥ _) s
        simp only [Matrix.mulVec, dotProduct, embedInMat_apply, ket_apply]
        by_cases hs : ∀ j : Fin n, s (A.inWires ⟨c + j.val, by omega⟩) = b j
        · rw [ite_eq_left hs, one_mul]
        · rw [ite_eq_right hs, zero_mul]
          symm
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : s = glue A.inWires z (bitZero A.width)
          · by_cases hza : (splitBits c n z).2 = b
            · exfalso
              apply hs
              intro j
              rw [hz, glue_apply_emb]
              exact congrFun hza j
            · simp [hza]
          · simp [hz]
      · rw [ite_eq_right hba]
        change _ = (0 : ℂ)
        by_cases hs : ∀ j : Fin n, s (A.inWires ⟨c + j.val, by omega⟩) = b j
        · rw [ite_eq_left hs, one_mul]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : s = glue A.inWires z (bitZero A.width)
          · by_cases hza : (splitBits c n z).2 = a
            · exfalso
              apply hba
              funext j
              have h1 := hs j
              rw [hz, glue_apply_emb] at h1
              exact h1.symm.trans (congrFun hza j)
            · simp [hza]
          · simp [hz]
        · rw [ite_eq_right hs, zero_mul]
    have hQ0_plus : (Q x₀).toEuclideanLin ψ_plus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ₀ := by
      rw [hψ_plus_eq, map_smul, map_add, hQ_eq x₀ x₀, hQ_eq x₁ x₀, ite_eq_left rfl,
        ite_eq_right hne, add_zero]
    have hQ1_plus : (Q x₁).toEuclideanLin ψ_plus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ₁ := by
      rw [hψ_plus_eq, map_smul, map_add, hQ_eq x₀ x₁, hQ_eq x₁ x₁, ite_eq_right hne.symm,
        ite_eq_left rfl, zero_add]
    have hψ_im : (Q x₀ + Q x₁).toEuclideanLin ψ_plus = ψ_plus := by
      rw [map_add, LinearMap.add_apply, hQ0_plus, hQ1_plus, ← smul_add, ← hψ_plus_eq]
    have hψ_norm : ‖ψ_plus‖ ≤ 1 := by
      rw [norm_embedInputVec, hφ, norm_deletionState hne false, mul_one]
    have hDS := distinguishing_implies_mapping hD (hQ x₀) (hQ x₁) hQ_orth hψ_norm hψ_im
    rw [hQ0_plus, hQ1_plus, map_smul, map_smul, map_smul, map_smul] at hDS
    have hsc : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    simp only [norm_smul, mul_pow, hsc] at hDS
    have hpara :
        ‖D.toEuclideanLin ψ_plus‖ ^ 2 + ‖D.toEuclideanLin ψ_minus‖ ^ 2 =
          ‖D.toEuclideanLin ψ₀‖ ^ 2 + ‖D.toEuclideanLin ψ₁‖ ^ 2 := by
      rw [hψ_plus_eq, hψ_minus_eq, map_smul, map_smul, map_add, map_sub, norm_smul, norm_smul,
        mul_pow, mul_pow, hsc]
      have hp := parallelogram_law_with_norm (𝕜 := ℂ) (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)
      linarith
    rw [haccept_eq (deletionState x₀ x₁ false), haccept_eq (deletionState x₀ x₁ true)]
    have hm0 := hmap_ge x₀ x₁
    have hm1 := hmap_ge x₁ x₀
    have hdiff :
        ‖D.toEuclideanLin ψ_plus‖ ^ 2 -
            (1 / 2 * ‖D.toEuclideanLin ψ₀‖ ^ 2 + 1 / 2 * ‖D.toEuclideanLin ψ₁‖ ^ 2) =
          (‖D.toEuclideanLin ψ_plus‖ ^ 2 - ‖D.toEuclideanLin ψ_minus‖ ^ 2) / 2 := by
      linarith
    rw [hdiff] at hDS
    nlinarith
  -- Step 3: lift from pure states to arbitrary density matrix `ρ_pre` via spectral decomposition.
  have hH : ρ_pre.IsHermitian := hρ_pre.posSemidef.isHermitian
  let ev : (Fin c → Bool) → ℝ := hH.eigenvalues
  let eb := hH.eigenvectorBasis
  have hev_nn (i : Fin c → Bool) : 0 ≤ ev i := hρ_pre.posSemidef.eigenvalues_nonneg i
  have hρ_spec : ρ_pre = ∑ i : Fin c → Bool, (ev i : ℂ) • pureState (eb i) := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext a b
    have hab := congrFun (congrFun hspec a) b
    rw [Matrix.mul_apply] at hab
    simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pureState_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Complex.coe_algebraMap] at hab ⊢
    rw [hab]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcol : ∀ u, (eb x).ofLp u = (hH.eigenvectorUnitary : Matrix _ _ ℂ) u x := fun _ ↦ rfl
    rw [hcol a, hcol b]
    change (hH.eigenvectorUnitary : Matrix _ _ ℂ) a x * (ev x : ℂ) *
      star ((hH.eigenvectorUnitary : Matrix _ _ ℂ) b x) = _
    ring
  have hsum_ev : ∑ i : Fin c → Bool, ev i = 1 := by
    have htr := hρ_pre.trace_eq_one
    rw [hρ_spec, Matrix.trace_sum] at htr
    have htr_pure (i : Fin c → Bool) : (pureState (eb i)).trace = 1 := by
      have hn : ‖eb i‖ = 1 := eb.orthonormal.1 i
      simpa [hn] using trace_pureState (eb i)
    simp only [Matrix.trace_smul, smul_eq_mul, htr_pure, mul_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre
  have hA_eq (b : Bool) :
      A.acceptProb (tensorBits ρ_pre (pureState (deletionState x₀ x₁ b))) =
        ∑ i : Fin c → Bool,
          ev i * A.acceptProb
            (tensorBits (pureState (eb i)) (pureState (deletionState x₀ x₁ b))) := by
    rw [hρ_spec, tensorBits_sum_left]
    simp_rw [tensorBits_smul_left]
    exact A.acceptProb_sum Finset.univ ev _
  have hM_eq (a b : Fin n → Bool) :
      (dsReverse A).outcomeProb (tensorBits ρ_pre (pureState (ket a))) b =
        ∑ i : Fin c → Bool,
          ev i * (dsReverse A).outcomeProb
            (tensorBits (pureState (eb i)) (pureState (ket a))) b := by
    rw [hρ_spec, tensorBits_sum_left]
    simp_rw [tensorBits_smul_left]
    exact (dsReverse A).outcomeProb_sum Finset.univ ev _ b
  rw [hA_eq false, hA_eq true, hM_eq x₀ x₁, hM_eq x₁ x₀, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  let Δ : (Fin c → Bool) → ℝ := fun i ↦
    A.acceptProb (tensorBits (pureState (eb i)) (pureState (deletionState x₀ x₁ false))) -
      A.acceptProb (tensorBits (pureState (eb i)) (pureState (deletionState x₀ x₁ true)))
  have hdiff_eq :
      (∑ i : Fin c → Bool,
          (ev i * A.acceptProb (tensorBits (pureState (eb i))
              (pureState (deletionState x₀ x₁ false))) -
           ev i * A.acceptProb (tensorBits (pureState (eb i))
              (pureState (deletionState x₀ x₁ true))))) =
        ∑ i : Fin c → Bool, Real.sqrt (ev i) * (Real.sqrt (ev i) * Δ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Δ]
    rw [← mul_assoc, Real.mul_self_sqrt (hev_nn i), mul_sub]
  rw [hdiff_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin c → Bool ↦ Real.sqrt (ev i))
    (fun i : Fin c → Bool ↦ Real.sqrt (ev i) * Δ i)
  have hsq1 : (∑ i : Fin c → Bool, Real.sqrt (ev i) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (hev_nn _)]
    exact hsum_ev
  rw [hsq1, one_mul] at hcs
  refine le_trans hcs ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (hev_nn i)]
  have hpi := hpure (eb i) (eb.orthonormal.1 i)
  have hnn := hev_nn i
  nlinarith

end QCircuit

namespace QPTFamily

/-- Operational Distinguishing-to-Mapping lift preserving polynomial size (`2 |A| + 1` gates). -/
def dsReverse {c n : ℕ → ℕ} (A : QPTFamily (fun k ↦ c k + n k) (fun _ ↦ 1) (fun _ ↦ 0)) :
    QPTFamily (fun k ↦ c k + n k) n (fun _ ↦ 0) where
  circuit k := QCircuit.dsReverse (A.circuit k)
  poly_width := by
    have heq : (fun k ↦ (QCircuit.dsReverse (A.circuit k)).width) =
        fun k ↦ (A.circuit k).width + 1 :=
      funext fun k ↦ QCircuit.dsReverse_width (A.circuit k)
    rw [heq]
    exact A.poly_width.add (PolynomiallyBounded.const 1)
  poly_gates := by
    have heq : (fun k ↦ (QCircuit.dsReverse (A.circuit k)).gates.length) =
        fun k ↦ 2 * (A.circuit k).gates.length + 1 :=
      funext fun k ↦ QCircuit.dsReverse_gates_length (A.circuit k)
    rw [heq]
    exact ((PolynomiallyBounded.const 2).mul A.poly_gates).add (PolynomiallyBounded.const 1)

theorem dsReverse_circuit {c n : ℕ → ℕ}
    (A : QPTFamily (fun k ↦ c k + n k) (fun _ ↦ 1) (fun _ ↦ 0)) (k : ℕ) :
    A.dsReverse.circuit k = QCircuit.dsReverse (A.circuit k) := by rfl

end QPTFamily

end Papers.arxiv_2304_09846
