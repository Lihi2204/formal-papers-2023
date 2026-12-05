module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.QuantumInfo
public import Papers.arxiv_2303_00209.QuantumExtractors
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey

/-!
# Appendix C: Lemma C.3, Theorem C, and Concrete Parity Extractor Witness

Formalizes **Lemma C.3**, `PureQuantumBranchingProgram`, **Theorem C** (`thm:C`), the concrete
parity quantum extractor (`parity_isXStrongQuantumExtractor`), and the non-vacuity witness
`thm_C_nonvacuous` (`appendix_linear_quantum.tex:17-27,95-132`).
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder ComplexOrder Kronecker

section LinearQuantumLowerBound

variable {X A : Type*}

/-- Conditional quantum state `ρ_{V|x} = |A|⁻¹ ∑_a ρ_{V|a,x}` obtained by averaging over a
uniformly random sample `a ∈ A`. -/
noncomputable def margVGivenX [Fintype A] {V : Type*} (ρV : A → X → Matrix V V ℂ) (x : X) :
    Matrix V V ℂ :=
  ((Fintype.card A : ℝ)⁻¹ : ℂ) • ∑ a : A, ρV a x

theorem isDensityMatrix_margVGivenX [Fintype A] [Nonempty A] {V : Type*} [Fintype V]
    {ρV : A → X → Matrix V V ℂ} (hρV : ∀ a x, IsDensityMatrix (ρV a x)) (x : X) :
    IsDensityMatrix (margVGivenX ρV x) := by
  refine ⟨?_, ?_⟩
  · have hsm : margVGivenX ρV x = ((Fintype.card A : ℝ)⁻¹ : ℝ) • ∑ a : A, ρV a x := by
      ext i j; simp [margVGivenX, Complex.real_smul]
    rw [hsm]
    exact (posSemidef_sum _ fun a _ => (hρV a x).posSemidef).smul (by positivity)
  · rw [margVGivenX, trace_smul, trace_sum]
    simp_rw [(hρV _ x).trace_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- **Lemma C.3** (`appendix_linear_quantum.tex:95-98`):
if `M` is an `X`-strong `(q, r)`-quantum extractor and `V` is a `q' ≤ q / 2`-qubit quantum
subsystem depending only on `(A, M(A, X))`, then
`ξ^ρ(X; V) ≤ 4 √(n + q) · 2^{-r / 4}`. -/
theorem lemma_C3 [Fintype A] [Nonempty A] [Fintype X] [DecidableEq X] [Nonempty X]
    {M : A → X → ℝ} {q q' : ℕ} {r : ℝ} (hq : 2 * q' ≤ q)
    (hM : IsXStrongQuantumExtractor M q r)
    {ρV : A → X → Matrix (QubitBasis q') (QubitBasis q') ℂ}
    (hρV : ∀ a x, IsDensityMatrix (ρV a x))
    (hdep : DependsOnlyOn ρV (fun a x => (a, signToBool (M a x)))) :
    quantumDependency (uniformOfFintype X) (margVGivenX ρV) ≤
      4 * Real.sqrt (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 4) := by
  classical
  -- Pick a representative density matrix `σ a b` for each `(a, b) ∈ A × Bool`.
  let d0 : Matrix (QubitBasis q') (QubitBasis q') ℂ :=
    ((Fintype.card (QubitBasis q') : ℂ)⁻¹ • 1)
  have hd0 : IsDensityMatrix d0 := by
    refine ⟨?_, ?_⟩
    · have hcast : d0 = ((Fintype.card (QubitBasis q') : ℝ)⁻¹ : ℝ) •
          (1 : Matrix (QubitBasis q') (QubitBasis q') ℂ) := by
        ext i j; simp [d0, Complex.real_smul]
      rw [hcast]; exact PosSemidef.one.smul (by positivity)
    · dsimp only [d0]
      rw [trace_smul, trace_one, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  let σ : A → Bool → Matrix (QubitBasis q') (QubitBasis q') ℂ := fun a b =>
    if h : ∃ x : X, signToBool (M a x) = b then ρV a h.choose else d0
  have hσ_dm : ∀ a b, IsDensityMatrix (σ a b) := fun a b => by
    dsimp only [σ]; split_ifs with h
    · exact hρV a h.choose
    · exact hd0
  have hσ_eq : ∀ a x, σ a (signToBool (M a x)) = ρV a x := fun a x => by
    dsimp only [σ]
    have hex : ∃ x' : X, signToBool (M a x') = signToBool (M a x) := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact (dependsOnlyOn_iff.mp hdep) a a hex.choose x (Prod.ext rfl hex.choose_spec)
  -- Embed `σ a true ⊗ σ a false` (`2 q'` qubits) into `QubitBasis q` by tensoring with `|0⟩⟨0|`.
  let eSplit : QubitBasis q ≃ (QubitBasis q' × QubitBasis q') × QubitBasis (q - 2 * q') :=
    { toFun := fun v =>
        ((fun i => v ⟨i.val, by omega⟩, fun j => v ⟨q' + j.val, by omega⟩),
          fun k => v ⟨2 * q' + k.val, by omega⟩)
      invFun := fun ⟨⟨v1, v2⟩, v3⟩ i =>
        if h1 : i.val < q' then v1 ⟨i.val, h1⟩
        else if h2 : i.val < 2 * q' then v2 ⟨i.val - q', by omega⟩
        else v3 ⟨i.val - 2 * q', by omega⟩
      left_inv := fun v => by
        funext i
        by_cases h1 : i.val < q'
        · simp only [h1, ↓reduceDIte]
        · by_cases h2 : i.val < 2 * q'
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg v (Fin.ext (by dsimp only; omega))
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg v (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨⟨v1, v2⟩, v3⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext i; simp only [i.isLt, ↓reduceDIte]
        · funext j
          have h1 : ¬ q' + j.val < q' := by omega
          have h2 : q' + j.val < 2 * q' := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg v2 (Fin.ext (by dsimp only; omega))
        · funext k
          have h1 : ¬ 2 * q' + k.val < q' := by omega
          have h2 : ¬ 2 * q' + k.val < 2 * q' := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg v3 (Fin.ext (by dsimp only; omega)) }
  let pad0 : Matrix (QubitBasis (q - 2 * q')) (QubitBasis (q - 2 * q')) ℂ :=
    Matrix.single (fun _ => false) (fun _ => false) 1
  have hpad0 : IsDensityMatrix pad0 := by
    refine ⟨?_, ?_⟩
    · rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun u => ?_⟩
      · ext i j
        simp only [pad0, conjTranspose_apply, Matrix.single_apply]
        by_cases hi : (fun _ => false) = i <;> simp [hi]
      · have h1 : star u ⬝ᵥ (pad0 *ᵥ u) = star (u (fun _ => false)) * u (fun _ => false) := by
          simp only [dotProduct, mulVec, pad0]
          rw [Finset.sum_eq_single (fun _ => false)]
          · rw [Finset.sum_eq_single (fun _ => false)]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi
            have : ∑ j, Matrix.single (fun _ => false) (fun _ => false) (1 : ℂ) i j * u j = 0 :=
              Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, Complex.star_def, mul_comm, Complex.mul_conj]
        exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
    · rw [Matrix.trace, Finset.sum_eq_single (fun _ => false)]
      · simp [pad0]
      · intro i _ hi; simp [pad0, Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  let ρW : A → X → Matrix (QubitBasis q) (QubitBasis q) ℂ := fun a _ =>
    reindex eSplit.symm eSplit.symm (((σ a true) ⊗ₖ (σ a false)) ⊗ₖ pad0)
  have hρW_dm : ∀ a x, IsDensityMatrix (ρW a x) := fun a x => by
    have hdm_kron : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
        {M1 : Matrix ι₁ ι₁ ℂ} {M2 : Matrix ι₂ ι₂ ℂ},
        IsDensityMatrix M1 → IsDensityMatrix M2 → IsDensityMatrix (M1 ⊗ₖ M2) :=
      fun h1 h2 => ⟨h1.posSemidef.kronecker h2.posSemidef, by
        rw [trace_kronecker, h1.trace_eq_one, h2.trace_eq_one, mul_one]⟩
    have h1 : IsDensityMatrix (((σ a true) ⊗ₖ (σ a false)) ⊗ₖ pad0) :=
      hdm_kron (hdm_kron (hσ_dm a true) (hσ_dm a false)) hpad0
    let U : Matrix (QubitBasis q) ((QubitBasis q' × QubitBasis q') × QubitBasis (q - 2 * q')) ℂ :=
      Matrix.of fun i j => if eSplit i = j then 1 else 0
    have hU : Uᴴ * U = 1 := by
      ext j1 j2
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (eSplit.symm j1)]
      · simp [U, conjTranspose_apply, eq_comm]
      · intro i _ hi
        have : eSplit i ≠ j1 := fun h => hi (eSplit.injective (by simp [h]))
        simp [U, conjTranspose_apply, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have heq : ρW a x = U * (((σ a true) ⊗ₖ (σ a false)) ⊗ₖ pad0) * Uᴴ := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (eSplit j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (eSplit i)]
        · simp [ρW, U, conjTranspose_apply]
        · intro a' _ ha'; simp [U, Ne.symm ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'; simp [U, conjTranspose_apply, Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    refine ⟨h1.posSemidef.mul_mul_conjTranspose_same U, ?_⟩
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, h1.trace_eq_one]
  have hρW_dep : DependsOnlyOn ρW (fun a _ => a) :=
    dependsOnlyOn_iff.mpr fun a a' _ _ h => by subst h; rfl
  -- Kraus channel selecting slot 1 (when `b = true`) or slot 2 (when `b = false`) from `(W, B)`.
  let idxType := Bool × QubitBasis q' × QubitBasis (q - 2 * q')
  let K : idxType → Matrix (QubitBasis q') (QubitBasis q × Bool) ℂ := fun ⟨b0, j, k⟩ =>
    Matrix.of fun i ⟨w, b⟩ =>
      if b = b0 ∧ (if b0 then (eSplit w).1.1 = i ∧ (eSplit w).1.2 = j
                    else (eSplit w).1.1 = j ∧ (eSplit w).1.2 = i) ∧
          (eSplit w).2 = k then 1 else 0
  have hK_tp : ∑ idx : idxType, (K idx)ᴴ * K idx = 1 := by
    ext ⟨w1, b1⟩ ⟨w2, b2⟩
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hterm : ∀ idx : idxType, ((K idx)ᴴ * K idx) (w1, b1) (w2, b2) =
        if (w1, b1) = (w2, b2) ∧ b1 = idx.1 ∧
            (if idx.1 then (eSplit w1).1.2 = idx.2.1 else (eSplit w1).1.1 = idx.2.1) ∧
            (eSplit w1).2 = idx.2.2 then 1 else 0 := fun ⟨b0, j, k⟩ => by
      rw [Matrix.mul_apply]
      let i0 : QubitBasis q' := if b0 then (eSplit w1).1.1 else (eSplit w1).1.2
      rw [Finset.sum_eq_single i0]
      · simp only [K, Matrix.of_apply, conjTranspose_apply]
        by_cases hb1 : b1 = b0
        · subst hb1
          cases b1 with
          | true =>
            simp only [i0, ite_true, true_and]
            by_cases hj : (eSplit w1).1.2 = j ∧ (eSplit w1).2 = k
            · rcases hj with ⟨rfl, rfl⟩
              simp only [and_self, ite_true, star_one, one_mul]
              by_cases hw : w1 = w2 ∧ true = b2
              · rcases hw with ⟨rfl, rfl⟩; simp
              · have hnot : ¬ (b2 = true ∧ ((eSplit w2).1.1 = (eSplit w1).1.1 ∧
                    (eSplit w2).1.2 = (eSplit w1).1.2) ∧ (eSplit w2).2 = (eSplit w1).2) := by
                  rintro ⟨rfl, ⟨h1, h2⟩, h3⟩
                  apply hw; refine ⟨eSplit.injective ?_, rfl⟩
                  exact Prod.ext (Prod.ext h1.symm h2.symm) h3.symm
                have hne : ¬ (w1, true) = (w2, b2) := fun h =>
                  hw ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
                simp [hnot, hne]
            · simp [hj]
          | false =>
            simp only [i0, Bool.false_eq_true, ite_false, true_and]
            by_cases hj : (eSplit w1).1.1 = j ∧ (eSplit w1).2 = k
            · rcases hj with ⟨rfl, rfl⟩
              simp only [and_self, ite_true, star_one, one_mul]
              by_cases hw : w1 = w2 ∧ false = b2
              · rcases hw with ⟨rfl, rfl⟩; simp
              · have hnot : ¬ (b2 = false ∧ ((eSplit w2).1.1 = (eSplit w1).1.1 ∧
                    (eSplit w2).1.2 = (eSplit w1).1.2) ∧ (eSplit w2).2 = (eSplit w1).2) := by
                  rintro ⟨rfl, ⟨h1, h2⟩, h3⟩
                  apply hw; refine ⟨eSplit.injective ?_, rfl⟩
                  exact Prod.ext (Prod.ext h1.symm h2.symm) h3.symm
                have hne : ¬ (w1, false) = (w2, b2) := fun h =>
                  hw ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
                simp [hnot, hne]
            · simp [hj]
        · simp [hb1]
      · intro i _ hi
        simp only [K, Matrix.of_apply, conjTranspose_apply]
        cases b0 with
        | true =>
          have hne : (eSplit w1).1.1 ≠ i := Ne.symm hi
          simp [hne]
        | false =>
          have hne : (eSplit w1).1.2 ≠ i := Ne.symm hi
          simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
    by_cases heq : (w1, b1) = (w2, b2)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      let target : idxType :=
        (b1, if b1 then (eSplit w1).1.2 else (eSplit w1).1.1, (eSplit w1).2)
      rw [Finset.sum_eq_single target]
      · cases b1 <;> simp [target]
      · intro ⟨b0, j, k⟩ _ hne
        have : ¬ (b1 = b0 ∧ (if b0 then (eSplit w1).1.2 = j else (eSplit w1).1.1 = j) ∧
            (eSplit w1).2 = k) := by
          rintro ⟨rfl, hj, hk⟩
          apply hne; cases b1 <;> simp_all [target]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [heq, false_and, ite_false, Finset.sum_const_zero]
  have hK_apply : ∀ x : X,
      ∑ idx : idxType, K idx * condBVOfX M ρW x * (K idx)ᴴ = margVGivenX ρV x := fun x => by
    ext i1 i2
    rw [Matrix.sum_apply]
    have hterm : ∀ b0 j k,
        (K (b0, j, k) * condBVOfX M ρW x * (K (b0, j, k))ᴴ) i1 i2 =
          if k = (fun _ => false) then
            ((Fintype.card A : ℝ)⁻¹ : ℂ) *
              ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b0),
                (if b0 then σ a true i1 i2 * σ a false j j
                 else σ a true j j * σ a false i1 i2)
          else 0 := fun b0 j k => by
      let w1 : QubitBasis q := eSplit.symm (if b0 then ((i1, j), k) else ((j, i1), k))
      let w2 : QubitBasis q := eSplit.symm (if b0 then ((i2, j), k) else ((j, i2), k))
      rw [Matrix.mul_apply, Finset.sum_eq_single (w2, b0)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (w1, b0)]
        · have hw1 : eSplit w1 = if b0 then ((i1, j), k) else ((j, i1), k) :=
            eSplit.apply_symm_apply _
          have hw2 : eSplit w2 = if b0 then ((i2, j), k) else ((j, i2), k) :=
            eSplit.apply_symm_apply _
          cases b0 with
          | true =>
            simp only [ite_true] at hw1 hw2
            simp only [K, Matrix.of_apply, conjTranspose_apply, hw1, hw2, ite_true, and_self,
              star_one, one_mul, mul_one, condBVOfX_apply, ρW, reindex_apply, submatrix_apply,
              Equiv.symm_symm, kroneckerMap_apply, pad0, Matrix.single_apply]
            by_cases hk : k = fun _ => false
            · subst hk; simp
            · simp [hk, Ne.symm hk]
          | false =>
            simp only [Bool.false_eq_true, ite_false] at hw1 hw2
            simp only [K, Matrix.of_apply, conjTranspose_apply, hw1, hw2, ite_true,
              Bool.false_eq_true, ite_false, and_self, star_one, one_mul, mul_one, condBVOfX_apply,
              ρW, reindex_apply, submatrix_apply, Equiv.symm_symm, kroneckerMap_apply, pad0,
              Matrix.single_apply]
            by_cases hk : k = fun _ => false
            · subst hk; simp
            · simp [hk, Ne.symm hk]
        · intro ⟨w, b⟩ _ hne
          have hnot : ¬ (b = b0 ∧ (if b0 then (eSplit w).1.1 = i1 ∧ (eSplit w).1.2 = j
              else (eSplit w).1.1 = j ∧ (eSplit w).1.2 = i1) ∧ (eSplit w).2 = k) := by
            rintro ⟨rfl, h12, h3⟩
            apply hne; refine Prod.ext (eSplit.injective ?_) rfl
            rw [eSplit.apply_symm_apply]
            cases b <;> exact Prod.ext (Prod.ext h12.1 h12.2) h3
          simp [K, hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ⟨w, b⟩ _ hne
        have hnot : ¬ (b = b0 ∧ (if b0 then (eSplit w).1.1 = i2 ∧ (eSplit w).1.2 = j
            else (eSplit w).1.1 = j ∧ (eSplit w).1.2 = i2) ∧ (eSplit w).2 = k) := by
          rintro ⟨rfl, h12, h3⟩
          apply hne; refine Prod.ext (eSplit.injective ?_) rfl
          rw [eSplit.apply_symm_apply]
          cases b <;> exact Prod.ext (Prod.ext h12.1 h12.2) h3
        simp [K, conjTranspose_apply, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Fintype.sum_prod_type]
    have hsplit_jk : ∀ b0 : Bool,
        ∑ jk : QubitBasis q' × QubitBasis (q - 2 * q'),
          (K (b0, jk) * condBVOfX M ρW x * (K (b0, jk))ᴴ) i1 i2 =
        ∑ j : QubitBasis q', ∑ k : QubitBasis (q - 2 * q'),
          (K (b0, j, k) * condBVOfX M ρW x * (K (b0, j, k))ᴴ) i1 i2 := fun _ =>
      Fintype.sum_prod_type _
    rw [Finset.sum_congr rfl fun b0 _ => hsplit_jk b0]
    rw [Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => hterm b0 j k]
    have hsum_k : ∀ b0 j,
        ∑ k : QubitBasis (q - 2 * q'),
          (if k = fun _ => false then
            ((Fintype.card A : ℝ)⁻¹ : ℂ) *
              ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b0),
                (if b0 then σ a true i1 i2 * σ a false j j
                 else σ a true j j * σ a false i1 i2)
          else 0) =
        ((Fintype.card A : ℝ)⁻¹ : ℂ) *
          ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b0),
            (if b0 then σ a true i1 i2 * σ a false j j
             else σ a true j j * σ a false i1 i2) := fun b0 j => by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ _) h)]
    simp_rw [hsum_k]
    have hsum_j : ∀ b0 : Bool,
        ∑ j : QubitBasis q', ((Fintype.card A : ℝ)⁻¹ : ℂ) *
          ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b0),
            (if b0 then σ a true i1 i2 * σ a false j j
             else σ a true j j * σ a false i1 i2) =
        ((Fintype.card A : ℝ)⁻¹ : ℂ) *
          ∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = b0), ρV a x i1 i2 := by
      intro b0
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have hMb : signToBool (M a x) = b0 := (Finset.mem_filter.mp ha).2
      cases b0 with
      | true =>
        simp only [ite_true, ← Finset.mul_sum]
        have htr : ∑ j : QubitBasis q', σ a false j j = 1 := (hσ_dm a false).trace_eq_one
        rw [htr, mul_one, ← hMb, hσ_eq a x]
      | false =>
        simp only [Bool.false_eq_true, ite_false, ← Finset.sum_mul]
        have htr : ∑ j : QubitBasis q', σ a true j j = 1 := (hσ_dm a true).trace_eq_one
        rw [htr, one_mul, ← hMb, hσ_eq a x]
    simp_rw [hsum_j, Fintype.sum_bool, ← mul_add]
    have hpart : (∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = true), ρV a x i1 i2) +
        (∑ a ∈ Finset.univ.filter (fun a : A => signToBool (M a x) = false), ρV a x i1 i2) =
        ∑ a : A, ρV a x i1 i2 := by
      have hcompl : Finset.univ.filter (fun a : A => signToBool (M a x) = false) =
          Finset.univ.filter (fun a : A => ¬ signToBool (M a x) = true) := by
        ext a; cases signToBool (M a x) <;> simp
      rw [hcompl]; exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [hpart]
    simp [margVGivenX, Matrix.sum_apply]
  have h1 := (lemma_C1 (uniformOfFintype X) (isDensityMatrix_margVGivenX hρV)).1
  have h2 := holevoInformation_kraus_le Finset.univ K hK_tp (uniformOfFintype X)
    (isDensityMatrix_condBVOfX M hρW_dm)
  have h2' : holevoInformation (uniformOfFintype X) (margVGivenX ρV) ≤
      holevoInformation (uniformOfFintype X) (condBVOfX M ρW) := by
    simpa only [hK_apply] using h2
  have h3 := lemma_C2 hM hρW_dm hρW_dep
  have hsq_le : (quantumDependency (uniformOfFintype X) (margVGivenX ρV)) ^ 2 ≤
      (4 * Real.sqrt (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 4)) ^ 2 := by
    have hnq_nn : 0 ≤ Real.logb 2 (Fintype.card X) + (q : ℝ) := by
      have hn : 0 ≤ Real.logb 2 (Fintype.card X) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := X))
      linarith [Nat.cast_nonneg (α := ℝ) q]
    have hrhs_eq :
        (4 * Real.sqrt (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 4)) ^ 2 =
        16 * (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) := by
      have hpow : ((2 : ℝ) ^ (-r / 4)) ^ 2 = (2 : ℝ) ^ (-r / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      calc (4 * Real.sqrt (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 4)) ^ 2
          = 16 * (Real.sqrt (Real.logb 2 (Fintype.card X) + (q : ℝ))) ^ 2 *
              ((2 : ℝ) ^ (-r / 4)) ^ 2 := by ring
        _ = 16 * (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) := by
            rw [Real.sq_sqrt hnq_nn, hpow]
    rw [hrhs_eq]
    have h4 : (quantumDependency (uniformOfFintype X) (margVGivenX ρV)) ^ 2 ≤
        4 * (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) := by
      linarith
    have hnn : 0 ≤ (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 2) :=
      mul_nonneg hnq_nn (by positivity)
    linarith
  have hdep_nn := quantumDependency_nonneg (uniformOfFintype X) (margVGivenX ρV)
  rw [← Real.sqrt_sq hdep_nn, ← Real.sqrt_sq (by positivity :
    0 ≤ 4 * Real.sqrt (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 4))]
  exact Real.sqrt_le_sqrt hsq_le

/-- Pure quantum branching program (without classical memory) of `q'` qubits and length `T`
(`appendix_linear_quantum.tex:25,104-106`). -/
structure PureQuantumBranchingProgram (X A : Type*) (q' T : ℕ) where
  /-- Quantum channel applied to the `q'`-qubit memory at stage `t` on sample `(a, b)`. -/
  step : Fin T → A → Bool → QuantumChannel (QubitBasis q')
  /-- Computational-basis decoding map producing a guess in `X`. -/
  decode : QubitBasis q' → X

/-- Conditional memory state `ρ^{(t)}_{V|x}` of a pure quantum branching program at stage `t`
(`appendix_linear_quantum.tex:105-106`). -/
noncomputable def PureQuantumBranchingProgram.condState [Fintype A] {q' T : ℕ}
    (bp : PureQuantumBranchingProgram X A q' T) (M : A → X → ℝ) :
    (t : ℕ) → t ≤ T → X → Matrix (QubitBasis q') (QubitBasis q') ℂ
  | 0, _, _ => (Fintype.card (QubitBasis q') : ℂ)⁻¹ • 1
  | t + 1, ht, x =>
    ((Fintype.card A : ℝ)⁻¹ : ℂ) •
      ∑ a : A, bp.step ⟨t, ht⟩ a (signToBool (M a x))
        (bp.condState M t (Nat.le_of_succ_le ht) x)

theorem PureQuantumBranchingProgram.isDensityMatrix_condState [Fintype A] [Nonempty A] {q' T : ℕ}
    (bp : PureQuantumBranchingProgram X A q' T) (M : A → X → ℝ) (t : ℕ) (ht : t ≤ T) (x : X) :
    IsDensityMatrix (bp.condState M t ht x) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · have hcast : bp.condState M 0 ht x =
          ((Fintype.card (QubitBasis q') : ℝ)⁻¹ : ℝ) •
            (1 : Matrix (QubitBasis q') (QubitBasis q') ℂ) := by
        ext i j; simp [PureQuantumBranchingProgram.condState, Complex.real_smul]
      rw [hcast]; exact PosSemidef.one.smul (by positivity)
    · rw [PureQuantumBranchingProgram.condState, trace_smul, trace_one, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  | succ t ih =>
    have ht' := Nat.le_of_succ_le ht
    refine ⟨?_, ?_⟩
    · have hsm : bp.condState M (t + 1) ht x =
          ((Fintype.card A : ℝ)⁻¹ : ℝ) •
            ∑ a : A, bp.step ⟨t, ht⟩ a (signToBool (M a x)) (bp.condState M t ht' x) := by
        ext i j; simp [PureQuantumBranchingProgram.condState, Complex.real_smul]
      rw [hsm]
      exact (posSemidef_sum _ fun a _ =>
        (bp.step ⟨t, ht⟩ a _).posSemidef (ih ht').posSemidef).smul (by positivity)
    · rw [PureQuantumBranchingProgram.condState, trace_smul, trace_sum]
      have htr : ∀ a : A, (bp.step ⟨t, ht⟩ a (signToBool (M a x)) (bp.condState M t ht' x)).trace =
          1 := fun a => by
        rw [(bp.step ⟨t, ht⟩ a _).trace_eq, (ih ht').trace_eq_one]
      simp_rw [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- Success probability of a pure quantum branching program
(`appendix_linear_quantum.tex:25,131`). -/
noncomputable def PureQuantumBranchingProgram.successProb [Fintype X] [Fintype A] {q' T : ℕ}
    (bp : PureQuantumBranchingProgram X A q' T) (M : A → X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ v : QubitBasis q', (bp.condState M T le_rfl (bp.decode v) v v).re

/-- **Theorem C** (`thm:C`, `appendix_linear_quantum.tex:24-27`):
if `M` is an `X`-strong `(q, r)`-quantum extractor and `bp` is a pure quantum branching program
with `q' ≤ q / 2` qubits of quantum memory and length `T` (without classical memory), then its
success probability is at most `2^{-n} + 8 T √(n + q) · 2^{-r / 4}` where `n = log₂ |X|`. -/
theorem thm_C [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {M : A → X → ℝ} {q q' T : ℕ} {r : ℝ} (hq : 2 * q' ≤ q)
    (hM : IsXStrongQuantumExtractor M q r) (bp : PureQuantumBranchingProgram X A q' T) :
    bp.successProb M ≤
      (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) +
        8 * (T : ℝ) * Real.sqrt (Real.logb 2 (Fintype.card X) + (q : ℝ)) * (2 : ℝ) ^ (-r / 4) := by
  let pX := uniformOfFintype X
  let n : ℝ := Real.logb 2 (Fintype.card X)
  let Δstep : ℝ := 8 * Real.sqrt (n + (q : ℝ)) * (2 : ℝ) ^ (-r / 4)
  -- Inductive bound `ξ_t ≤ t · 8 √(n + q) · 2^{-r / 4}` (`appendix_linear_quantum.tex:108-130`).
  have hξ_bound : ∀ t (ht : t ≤ T),
      quantumDependency pX (bp.condState M t ht) ≤ (t : ℝ) * Δstep := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp only [Nat.cast_zero, zero_mul]
      let τ0 : Matrix (QubitBasis q') (QubitBasis q') ℂ := (Fintype.card (QubitBasis q') : ℂ)⁻¹ • 1
      have hτ0 : IsDensityMatrix τ0 := bp.isDensityMatrix_condState M 0 ht (Classical.arbitrary X)
      have hle := quantumDependency_le pX (bp.condState M 0 ht) hτ0
      rw [traceNorm_cq_sub_prod] at hle
      have h0 : ∑ x : X, (pX x).toReal * (bp.condState M 0 ht x - τ0).traceNorm = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [PureQuantumBranchingProgram.condState, sub_self, traceNorm_zero, mul_zero]
      linarith
    | succ t ih =>
      intro ht
      have ht' := Nat.le_of_succ_le ht
      -- Show `ξ_{t+1} ≤ ‖ρ^{(t)}_{XV} - ρ_X ⊗ τ‖_Tr + Δstep` for EVERY density matrix `τ`,
      -- then take the infimum over `τ`!
      have hstep_of_τ : ∀ τ : {τ : Matrix (QubitBasis q') (QubitBasis q') ℂ // IsDensityMatrix τ},
          quantumDependency pX (bp.condState M (t + 1) ht) ≤
            (classicalQuantumState pX (bp.condState M t ht') -
              τ.1 ⊗ₖ diagonal fun x => ((pX x).toReal : ℂ)).traceNorm + Δstep := by
        intro ⟨τ, hτ⟩
        let ρV' : A → X → Matrix (QubitBasis q') (QubitBasis q') ℂ := fun a x =>
          bp.step ⟨t, ht⟩ a (signToBool (M a x)) τ
        have hρV'_dm : ∀ a x, IsDensityMatrix (ρV' a x) := fun a x =>
          ⟨(bp.step ⟨t, ht⟩ a _).posSemidef hτ.posSemidef, by
            rw [(bp.step ⟨t, ht⟩ a _).trace_eq, hτ.trace_eq_one]⟩
        have hρV'_dep : DependsOnlyOn ρV' (fun a x => (a, signToBool (M a x))) :=
          dependsOnlyOn_iff.mpr fun a a' x x' h => by
            rcases Prod.mk.inj h with ⟨rfl, hb⟩
            simp only [ρV', hb]
        let ρ'X : X → Matrix (QubitBasis q') (QubitBasis q') ℂ := margVGivenX ρV'
        let ρ'Avg : Matrix (QubitBasis q') (QubitBasis q') ℂ :=
          ∑ x : X, (pX x).toReal • ρ'X x
        have hρ'Avg : IsDensityMatrix ρ'Avg := by
          rw [show ρ'Avg = partialTraceRight (classicalQuantumState pX ρ'X) from
            (partialTraceRight_classicalQuantumState pX ρ'X).symm]
          exact (isDensityMatrix_classicalQuantumState pX
            (isDensityMatrix_margVGivenX hρV'_dm)).partialTraceRight
        have hcontr : (classicalQuantumState pX (bp.condState M (t + 1) ht) -
              classicalQuantumState pX ρ'X).traceNorm ≤
            (classicalQuantumState pX (bp.condState M t ht') -
              τ ⊗ₖ diagonal fun x => ((pX x).toReal : ℂ)).traceNorm := by
          have hmat : classicalQuantumState pX (bp.condState M (t + 1) ht) -
              classicalQuantumState pX ρ'X =
              Matrix.of fun (a b : QubitBasis q' × X) =>
                if a.2 = b.2 then
                  ((((pX a.2).toReal : ℝ) : ℂ) •
                    (bp.condState M (t + 1) ht a.2 - ρ'X a.2)) a.1 b.1
                else 0 := by
            ext ⟨i, x⟩ ⟨j, y⟩
            simp only [Matrix.sub_apply, classicalQuantumState, blockDiagonal_apply,
              Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
            by_cases hxy : x = y
            · subst hxy; simp only [ite_true]; ring
            · simp [hxy]
          rw [hmat, traceNorm_blockDiag_eq_sum
            (B := fun x => (((pX x).toReal : ℝ) : ℂ) • (bp.condState M (t + 1) ht x - ρ'X x)),
            traceNorm_cq_sub_prod]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hsub_x : bp.condState M (t + 1) ht x - ρ'X x =
              ((Fintype.card A : ℝ)⁻¹ : ℂ) •
                ∑ a : A, bp.step ⟨t, ht⟩ a (signToBool (M a x))
                  (bp.condState M t ht' x - τ) := by
            have hlin : ∀ a : A,
                bp.step ⟨t, ht⟩ a (signToBool (M a x)) (bp.condState M t ht' x) -
                  bp.step ⟨t, ht⟩ a (signToBool (M a x)) τ =
                bp.step ⟨t, ht⟩ a (signToBool (M a x)) (bp.condState M t ht' x - τ) :=
              fun a => (map_sub (bp.step ⟨t, ht⟩ a (signToBool (M a x))).toLinearMap _ _).symm
            simp only [PureQuantumBranchingProgram.condState, ρ'X, margVGivenX, ρV',
              ← smul_sub, ← Finset.sum_sub_distrib, hlin]
          rw [hsub_x, traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_natCast]
          have htri : ∀ s : Finset A,
              (∑ a ∈ s, bp.step ⟨t, ht⟩ a (signToBool (M a x))
                (bp.condState M t ht' x - τ)).traceNorm ≤
              ∑ a ∈ s, (bp.step ⟨t, ht⟩ a (signToBool (M a x))
                (bp.condState M t ht' x - τ)).traceNorm := fun s => by
            induction s using Finset.cons_induction with
            | empty => simp [traceNorm_zero]
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)
          have hsum_le : (∑ a : A, bp.step ⟨t, ht⟩ a (signToBool (M a x))
                (bp.condState M t ht' x - τ)).traceNorm ≤
              (Fintype.card A : ℝ) * (bp.condState M t ht' x - τ).traceNorm := by
            refine (htri Finset.univ).trans ?_
            calc ∑ a : A, (bp.step ⟨t, ht⟩ a (signToBool (M a x))
                    (bp.condState M t ht' x - τ)).traceNorm
                ≤ ∑ _a : A, (bp.condState M t ht' x - τ).traceNorm :=
                  Finset.sum_le_sum fun a _ =>
                    (bp.step ⟨t, ht⟩ a (signToBool (M a x))).traceNorm_le _
              _ = (Fintype.card A : ℝ) * (bp.condState M t ht' x - τ).traceNorm := by
                  simp [Finset.sum_const, nsmul_eq_mul]
          calc (Fintype.card A : ℝ)⁻¹ * (∑ a : A, bp.step ⟨t, ht⟩ a (signToBool (M a x))
                  (bp.condState M t ht' x - τ)).traceNorm
              ≤ (Fintype.card A : ℝ)⁻¹ *
                  ((Fintype.card A : ℝ) * (bp.condState M t ht' x - τ).traceNorm) :=
                mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
            _ = (bp.condState M t ht' x - τ).traceNorm := by
                rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
                  one_mul]
        have hC3 := lemma_C3 hq hM hρV'_dm hρV'_dep
        have h2ξ := traceNorm_cq_sub_marginal_le_two_mul_dep pX ρ'X
        have htri_main : (classicalQuantumState pX (bp.condState M (t + 1) ht) -
              ρ'Avg ⊗ₖ diagonal fun x => ((pX x).toReal : ℂ)).traceNorm ≤
            (classicalQuantumState pX (bp.condState M (t + 1) ht) -
              classicalQuantumState pX ρ'X).traceNorm +
            (classicalQuantumState pX ρ'X -
              ρ'Avg ⊗ₖ diagonal fun x => ((pX x).toReal : ℂ)).traceNorm := by
          have hsp : classicalQuantumState pX (bp.condState M (t + 1) ht) -
                ρ'Avg ⊗ₖ diagonal (fun x => ((pX x).toReal : ℂ)) =
              (classicalQuantumState pX (bp.condState M (t + 1) ht) -
                classicalQuantumState pX ρ'X) +
              (classicalQuantumState pX ρ'X -
                ρ'Avg ⊗ₖ diagonal fun x => ((pX x).toReal : ℂ)) := by abel
          rw [hsp]; exact traceNorm_add_le _ _
        have hle_ρ' := quantumDependency_le pX (bp.condState M (t + 1) ht) hρ'Avg
        have hΔ : 2 * (4 * Real.sqrt (n + (q : ℝ)) * (2 : ℝ) ^ (-r / 4)) = Δstep := by
          dsimp only [Δstep]; ring
        linarith [hle_ρ', htri_main, hcontr, h2ξ, hC3, hΔ]
      have hsub_le : quantumDependency pX (bp.condState M (t + 1) ht) - Δstep ≤
          quantumDependency pX (bp.condState M t ht') :=
        le_quantumDependency pX (bp.condState M t ht') fun τ hτ => by
          linarith [hstep_of_τ ⟨τ, hτ⟩]
      rw [Nat.cast_add, Nat.cast_one]
      linarith [ih ht', hsub_le]
  -- Final step: bound `bp.successProb M - 2^{-n} ≤ ‖ρ^{(T)}_{XV} - ρ_X ⊗ τ‖_Tr` for every `τ`.
  have hsucc_of_τ : ∀ τ : {τ : Matrix (QubitBasis q') (QubitBasis q') ℂ // IsDensityMatrix τ},
      bp.successProb M - (2 : ℝ) ^ (-n) ≤
        (classicalQuantumState pX (bp.condState M T le_rfl) -
          τ.1 ⊗ₖ diagonal fun x => ((pX x).toReal : ℂ)).traceNorm := by
    intro ⟨τ, hτ⟩
    have h2n : (2 : ℝ) ^ (-n) = (Fintype.card X : ℝ)⁻¹ := by
      dsimp only [n]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
    have hτ_sum : (Fintype.card X : ℝ)⁻¹ * ∑ v : QubitBasis q', (τ v v).re = (2 : ℝ) ^ (-n) := by
      rw [h2n, ← Complex.re_sum]
      change (Fintype.card X : ℝ)⁻¹ * τ.trace.re = (Fintype.card X : ℝ)⁻¹
      rw [hτ.trace_eq_one, Complex.one_re, mul_one]
    have hdiag_le_tn : ∀ (M0 : Matrix (QubitBasis q') (QubitBasis q') ℂ),
        ∑ v : QubitBasis q', |(M0 v v).re| ≤ M0.traceNorm := fun M0 => by
      let U : Matrix (QubitBasis q') (QubitBasis q') ℂ :=
        diagonal fun v => if 0 ≤ (M0 v v).re then 1 else -1
      have hU : U ∈ unitaryGroup (QubitBasis q') ℂ := by
        rw [mem_unitaryGroup_iff]
        dsimp only [U]
        rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
        ext i j
        simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply]
        by_cases hij : i = j
        · subst hij; split_ifs <;> simp
        · simp [hij]
      have hre : (Uᴴ * M0).trace.re = ∑ v : QubitBasis q', |(M0 v v).re| := by
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [diag_apply, U, diagonal_conjTranspose, diagonal_mul, Pi.star_apply]
        split_ifs with hnn
        · simp [abs_of_nonneg hnn]
        · simp [abs_of_neg (lt_of_not_ge hnn)]
      rw [← hre]
      exact re_trace_conjTranspose_mul_le_traceNorm M0 U hU
    rw [PureQuantumBranchingProgram.successProb, ← hτ_sum, ← mul_sub, ← Finset.sum_sub_distrib,
      traceNorm_cq_sub_prod]
    have hpart :
        ∑ v : QubitBasis q', ((bp.condState M T le_rfl (bp.decode v) v v).re - (τ v v).re) =
        ∑ x : X, ∑ v ∈ Finset.univ.filter (fun v => bp.decode v = x),
          ((bp.condState M T le_rfl x v v).re - (τ v v).re) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := bp.decode) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.mp hv).2]
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hpX : (pX x).toReal = (Fintype.card X : ℝ)⁻¹ := by
      simp [pX, uniformOfFintype_apply]
    rw [hpX]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc ∑ v ∈ Finset.univ.filter (fun v => bp.decode v = x),
            ((bp.condState M T le_rfl x v v).re - (τ v v).re)
        ≤ ∑ v ∈ Finset.univ.filter (fun v => bp.decode v = x),
            |((bp.condState M T le_rfl x - τ) v v).re| :=
          Finset.sum_le_sum fun v _ => by
            rw [Matrix.sub_apply, Complex.sub_re]; exact le_abs_self _
      _ ≤ ∑ v : QubitBasis q', |((bp.condState M T le_rfl x - τ) v v).re| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
      _ ≤ (bp.condState M T le_rfl x - τ).traceNorm := hdiag_le_tn _
  have hdiff_le : bp.successProb M - (2 : ℝ) ^ (-n) ≤
      quantumDependency pX (bp.condState M T le_rfl) :=
    le_quantumDependency pX (bp.condState M T le_rfl) fun τ hτ => hsucc_of_τ ⟨τ, hτ⟩
  have hT := hξ_bound T le_rfl
  dsimp only [Δstep, n] at hT
  linarith

/-- Parity matrix `M(a, x) = (-1)^{a · x}` on `𝔽₂^N` is an `X`-strong `(q, (N - q) / 2)`-quantum
extractor (`appendix_linear_quantum.tex:17-21`, via entrywise Parseval and
`‖·‖_Tr ≤ √(2^q) ‖·‖_HS`). -/
theorem parity_isXStrongQuantumExtractor (N q : ℕ) {r : ℝ} (hr : r ≤ ((N : ℝ) - (q : ℝ)) / 2) :
    IsXStrongQuantumExtractor (fun a x : Fin N → ZMod 2 => (-1 : ℝ) ^ (a ⬝ᵥ x).val) q r := by
  rw [isXStrongQuantumExtractor_iff]
  intro ρV hρV hdep
  let X := Fin N → ZMod 2
  let M : X → X → ℝ := fun a x => (-1 : ℝ) ^ (a ⬝ᵥ x).val
  let σ : X → Matrix (QubitBasis q) (QubitBasis q) ℂ := fun a => ρV a 0
  have hσ_eq : ∀ a x, ρV a x = σ a := fun a x => (dependsOnlyOn_iff.mp hdep) a a x 0 rfl
  have hcardX : (Fintype.card X : ℝ) = (2 : ℝ) ^ N := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat]
  have hcardV : (Fintype.card (QubitBasis q) : ℝ) = (2 : ℝ) ^ q := by
    rw [card_qubitBasis]; norm_cast
  -- Compute the `(b, x)`-block of `cqSystemOfBXV M ρV - unifProdBXV ρV`.
  let blk : X → Matrix (QubitBasis q) (QubitBasis q) ℂ := fun x =>
    (((2 : ℝ) * (Fintype.card X : ℝ) ^ 2)⁻¹ : ℂ) • ∑ a : X, (M a x : ℂ) • σ a
  have hmat : cqSystemOfBXV M ρV - unifProdBXV ρV =
      Matrix.of fun (p1 p2 : QubitBasis q × (Bool × X)) =>
        if p1.2 = p2.2 then
          (if p1.2.1 then blk p1.2.2 else -blk p1.2.2) p1.1 p2.1
        else 0 := by
    ext ⟨i, b, x⟩ ⟨j, b', x'⟩
    simp only [Matrix.sub_apply, cqSystemOfBXV_apply, unifProdBXV_apply, margVOfAXV_apply,
      Matrix.of_apply]
    by_cases hbx : (b, x) = (b', x')
    · rcases Prod.mk.inj hbx with ⟨rfl, rfl⟩
      simp only [ite_true, and_self, mul_one]
      have hconst : ∑ a : X, ∑ y : X, ρV a y i j = (Fintype.card X : ℂ) * ∑ a : X, σ a i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [hσ_eq a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hconst]
      have hM_sum : ∀ a : X,
          (M a x : ℂ) = if signToBool (M a x) = true then 1 else -1 := fun a => by
        rcases Nat.even_or_odd (a ⬝ᵥ x).val with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h1 : M a x = 1 := by simp [M, hk, ← two_mul]
          rw [h1, signToBool_one]; simp
        · have h1 : M a x = -1 := by simp [M, hk, pow_succ, pow_mul]
          rw [h1, signToBool_neg_one]; simp
      have hsplit : ∑ a : X, (M a x : ℂ) * σ a i j =
          (∑ a ∈ Finset.univ.filter (fun a : X => signToBool (M a x) = true), σ a i j) -
          (∑ a ∈ Finset.univ.filter (fun a : X => signToBool (M a x) = false), σ a i j) := by
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset X))
          (p := fun a : X => signToBool (M a x) = true) (fun a => (M a x : ℂ) * σ a i j)
        rw [← hpart]
        have h1 : ∑ a ∈ Finset.univ.filter (fun a : X => signToBool (M a x) = true),
            (M a x : ℂ) * σ a i j =
            ∑ a ∈ Finset.univ.filter (fun a : X => signToBool (M a x) = true), σ a i j :=
          Finset.sum_congr rfl fun a ha => by
            rw [hM_sum a, ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_filter.mp ha).2 h),
              one_mul]
        have h2 : ∑ a ∈ Finset.univ.filter (fun a : X => ¬ signToBool (M a x) = true),
            (M a x : ℂ) * σ a i j =
            -(∑ a ∈ Finset.univ.filter (fun a : X => signToBool (M a x) = false), σ a i j) := by
          have hcompl : Finset.univ.filter (fun a : X => ¬ signToBool (M a x) = true) =
              Finset.univ.filter (fun a : X => signToBool (M a x) = false) := by
            ext a; cases signToBool (M a x) <;> simp
          rw [hcompl, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hf : signToBool (M a x) ≠ true := by simp [(Finset.mem_filter.mp ha).2]
          rw [hM_sum a, ite_eq_right_iff.mpr (fun h => absurd h hf)]; ring
        rw [h1, h2]; ring
      have htot : (∑ a ∈ Finset.univ.filter (fun a : X => signToBool (M a x) = true), σ a i j) +
          (∑ a ∈ Finset.univ.filter (fun a : X => signToBool (M a x) = false), σ a i j) =
          ∑ a : X, σ a i j := by
        have hcompl : Finset.univ.filter (fun a : X => signToBool (M a x) = false) =
            Finset.univ.filter (fun a : X => ¬ signToBool (M a x) = true) := by
          ext a; cases signToBool (M a x) <;> simp
        rw [hcompl]; exact Finset.sum_filter_add_sum_filter_not _ _ _
      simp_rw [hσ_eq]
      have hneX : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      cases b with
      | true =>
        simp only [ite_true, blk, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [hsplit, ← htot]
        push_cast; field_simp [hneX]; ring
      | false =>
        simp only [Bool.false_eq_true, ite_false, Matrix.neg_apply, blk, Matrix.smul_apply,
          Matrix.sum_apply, smul_eq_mul]
        rw [hsplit, ← htot]
        push_cast; field_simp [hneX]; ring
    · have hne : ¬ (b = b' ∧ x = x') := fun ⟨h1, h2⟩ => hbx (Prod.ext h1 h2)
      simp [hbx, hne]
      by_cases hb : b = b'
      · have hx : x ≠ x' := fun h => hne ⟨hb, h⟩
        simp [hx]
      · simp [hb]
  rw [hmat, traceNorm_blockDiag_eq_sum
    (B := fun bx : Bool × X => if bx.1 then blk bx.2 else -blk bx.2),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, traceNorm_neg, ← two_mul]
  -- Bound `2 * (blk x).traceNorm ≤ √(2^q) * 2^{-2N} * √(∑_{i,j} |∑_a M a x * σ a i j|²)`.
  have hblk_hs : ∀ x : X,
      (2 * (blk x).traceNorm) ^ 2 ≤
        (2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹ ^ 2 *
          ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖∑ a : X, (M a x : ℂ) * σ a i j‖ ^ 2 := by
    intro x
    let S : Matrix (QubitBasis q) (QubitBasis q) ℂ := ∑ a : X, (M a x : ℂ) • σ a
    have hS_herm : S.IsHermitian := by
      ext i j
      simp only [S, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      simpa [conjTranspose_apply] using
        congrFun (congrFun (hρV a 0).posSemidef.isHermitian.eq i) j
    have h2blk : 2 * (blk x).traceNorm = ((Fintype.card X : ℝ) ^ 2)⁻¹ * S.traceNorm := by
      dsimp only [blk, S]
      rw [traceNorm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_ofNat, Real.norm_natCast]
      have hne : (Fintype.card X : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    rw [h2blk, mul_pow]
    have htn_sq : S.traceNorm ^ 2 ≤ (2 : ℝ) ^ q *
        ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖S i j‖ ^ 2 := by
      rw [hS_herm.traceNorm_eq_sum_abs_eigenvalues]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (QubitBasis q))
        (fun _ => (1 : ℝ)) (fun i => |hS_herm.eigenvalues i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sq_abs, hcardV] at hcs
      have htr_sq : ∑ i : QubitBasis q, hS_herm.eigenvalues i ^ 2 =
          ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖S i j‖ ^ 2 := by
        have h1 : (Sᴴ * S).trace.re = ∑ i : QubitBasis q, hS_herm.eigenvalues i ^ 2 := by
          let U := (hS_herm.eigenvectorUnitary : Matrix (QubitBasis q) (QubitBasis q) ℂ)
          have hspec : S = U * diagonal (fun i => ((hS_herm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            have hdiag : diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) =
                diagonal (fun i => ((hS_herm.eigenvalues i : ℝ) : ℂ)) := by congr 1
            have hs := hS_herm.spectral_theorem
            rw [hdiag, Unitary.conjStarAlgAut_apply] at hs
            simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using hs
          have hU1 : Uᴴ * U = 1 := by
            simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
              Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
          have hU2 : U * Uᴴ = 1 := by
            simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
              Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary
          have hS2 : Sᴴ * S =
              U * diagonal (fun i => ((hS_herm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            let D := diagonal (fun i => ((hS_herm.eigenvalues i : ℝ) : ℂ))
            have hS_eq : S = U * D * Uᴴ := hspec
            have hSh_eq : Sᴴ = U * D * Uᴴ := by rw [hS_herm.eq]; exact hS_eq
            calc Sᴴ * S = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hSh_eq, hS_eq]
              _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
              _ = U * (D * D) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = U * diagonal (fun i => ((hS_herm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
                  congr 2; dsimp only [D]; rw [diagonal_mul_diagonal]
                  congr 1; funext i; push_cast; ring
          rw [hS2, trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, trace_diagonal,
            Complex.re_sum]
          exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
        have h2 : (Sᴴ * S).trace.re = ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖S i j‖ ^ 2 := by
          rw [Matrix.trace, Complex.re_sum]
          simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        linarith
      rw [← htr_sq]
      exact hcs
    have hS_apply : ∀ i j, S i j = ∑ a : X, (M a x : ℂ) * σ a i j := fun i j => by
      simp [S, Matrix.sum_apply, Matrix.smul_apply]
    simp_rw [hS_apply] at htn_sq
    calc (((Fintype.card X : ℝ) ^ 2)⁻¹) ^ 2 * S.traceNorm ^ 2
        ≤ (((Fintype.card X : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ q *
            ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖∑ a : X, (M a x : ℂ) * σ a i j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htn_sq (sq_nonneg _)
      _ = (2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹ ^ 2 *
            ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖∑ a : X, (M a x : ℂ) * σ a i j‖ ^ 2 := by ring
  -- Entrywise complex Parseval identity: `∑_x ‖∑_a M a x * σ a i j‖² = |X| * ∑_a ‖σ a i j‖²`.
  have hparseval : ∀ i j : QubitBasis q,
      ∑ x : X, ‖∑ a : X, (M a x : ℂ) * σ a i j‖ ^ 2 =
        (Fintype.card X : ℝ) * ∑ a : X, ‖σ a i j‖ ^ 2 := by
    intro i j
    have hnorm_sq : ∀ x : X, ‖∑ a : X, (M a x : ℂ) * σ a i j‖ ^ 2 =
        (∑ a : X, ∑ b : X, (-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val *
          ((σ a i j) * star (σ b i j)).re) := fun x => by
      have h1 : ((‖∑ a : X, (M a x : ℂ) * σ a i j‖ ^ 2 : ℝ) : ℂ) =
          (∑ a : X, (M a x : ℂ) * σ a i j) * star (∑ b : X, (M b x : ℂ) * σ b i j) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re, star_sum, Finset.sum_mul] at h2
      rw [h2, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      let z1 : ℂ := σ a i j
      let z2 : ℂ := σ b i j
      have hprod : (M a x : ℂ) * z1 * star ((M b x : ℂ) * z2) =
          ((((-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val : ℝ) : ℂ)) * (z1 * star z2) := by
        have hMab : M a x * M b x = (-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val := by
          have hz : ∀ u v : ZMod 2,
              (-1 : ℝ) ^ u.val * (-1 : ℝ) ^ v.val = (-1 : ℝ) ^ (u + v).val := by
            have hzInt : ∀ u v : ZMod 2,
                (-1 : ℤ) ^ u.val * (-1 : ℤ) ^ v.val = (-1 : ℤ) ^ (u + v).val := by decide
            intro u v
            exact_mod_cast hzInt u v
          change (-1 : ℝ) ^ (a ⬝ᵥ x).val * (-1 : ℝ) ^ (b ⬝ᵥ x).val =
            (-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val
          rw [add_dotProduct]
          exact hz (a ⬝ᵥ x) (b ⬝ᵥ x)
        have hMabC : (M a x : ℂ) * (M b x : ℂ) = (((-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val : ℝ) : ℂ) := by
          exact_mod_cast hMab
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        calc (M a x : ℂ) * z1 * ((M b x : ℂ) * starRingEnd ℂ z2)
            = ((M a x : ℂ) * (M b x : ℂ)) * (z1 * starRingEnd ℂ z2) := by ring
          _ = (((-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val : ℝ) : ℂ) * (z1 * star z2) := by
              rw [hMabC, Complex.star_def]
      change ((M a x : ℂ) * z1 * star ((M b x : ℂ) * z2)).re =
        (-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val * (z1 * star z2).re
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hnorm_sq]
    rw [Finset.sum_comm]
    have hinner : ∀ a : X, ∑ x : X, ∑ b : X, (-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val *
        (σ a i j * star (σ b i j)).re = (Fintype.card X : ℝ) * ‖σ a i j‖ ^ 2 := fun a => by
      rw [Finset.sum_comm]
      have hb : ∀ b : X, ∑ x : X, (-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val *
          (σ a i j * star (σ b i j)).re =
          if b = a then (Fintype.card X : ℝ) * ‖σ a i j‖ ^ 2 else 0 := fun b => by
        rw [← Finset.sum_mul]
        have hdot : ∑ x : X, (-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val =
            if a + b = 0 then (2 : ℝ) ^ N else 0 := by
          have heq : ∑ x : X, (-1 : ℝ) ^ ((a + b) ⬝ᵥ x).val =
              ∑ x : X, (-1 : ℝ) ^ (x ⬝ᵥ (a + b)).val :=
            Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm]
          rw [heq, Matrix.sum_neg_one_pow_val_dotProduct (a + b), Fintype.card_fin]
        rw [hdot, ← hcardX]
        have hiff : a + b = 0 ↔ b = a := by
          have h2 : ∀ u v : ZMod 2, u + v = 0 ↔ v = u := by decide
          constructor
          · intro h; funext k; exact (h2 _ _).mp (congrFun h k)
          · rintro rfl; funext k; exact (h2 _ _).mpr rfl
        by_cases hba : b = a
        · subst hba
          simp only [hiff.mpr rfl, ite_true, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        · simp [mt hiff.mp hba, hba]
      rw [Finset.sum_congr rfl fun b _ => hb b, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ a) h)]
    simp_rw [hinner, ← Finset.mul_sum]
  -- Bound `∑_{i,j} ‖σ a i j‖² = Tr((σ a)²) ≤ 1` for each density matrix `σ a`.
  have hhs_le1 : ∀ a : X, ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖σ a i j‖ ^ 2 ≤ 1 := fun a => by
    have hH := (hρV a 0).posSemidef.isHermitian
    have htr_sq : ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖σ a i j‖ ^ 2 =
        ∑ i : QubitBasis q, hH.eigenvalues i ^ 2 := by
      have h1 : ((σ a)ᴴ * σ a).trace.re = ∑ i : QubitBasis q, hH.eigenvalues i ^ 2 := by
        let U := (hH.eigenvectorUnitary : Matrix (QubitBasis q) (QubitBasis q) ℂ)
        have hspec : σ a = U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          have hdiag : diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
              diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by congr 1
          have hs := hH.spectral_theorem
          rw [hdiag, Unitary.conjStarAlgAut_apply] at hs
          simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using hs
        have hU1 : Uᴴ * U = 1 := by
          simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
            Unitary.coe_star_mul_self hH.eigenvectorUnitary
        have hS2 : (σ a)ᴴ * σ a =
            U * diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          let D := diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))
          have hS_eq : σ a = U * D * Uᴴ := hspec
          have hSh_eq : (σ a)ᴴ = U * D * Uᴴ := by
            change (ρV a 0)ᴴ = _; rw [hH.eq]; exact hspec
          calc (σ a)ᴴ * σ a = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hSh_eq, hS_eq]
            _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (D * D) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U * diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
                congr 2; dsimp only [D]; rw [diagonal_mul_diagonal]
                congr 1; funext i; push_cast; ring
        rw [hS2, trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, trace_diagonal,
          Complex.re_sum]
        exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
      have h2 : ((σ a)ᴴ * σ a).trace.re =
          ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖σ a i j‖ ^ 2 := by
        rw [Matrix.trace, Complex.re_sum]
        simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      linarith
    rw [htr_sq]
    have hnn : ∀ i, 0 ≤ hH.eigenvalues i := (hρV a 0).posSemidef.eigenvalues_nonneg
    have hsum1 : ∑ i : QubitBasis q, hH.eigenvalues i = 1 := by
      have := congrArg Complex.re hH.trace_eq_sum_eigenvalues
      rw [(hρV a 0).trace_eq_one, Complex.one_re, Complex.re_sum] at this
      simpa using this.symm
    have hle1 : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
      rw [← hsum1]
      exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    calc ∑ i : QubitBasis q, hH.eigenvalues i ^ 2
        ≤ ∑ i : QubitBasis q, hH.eigenvalues i := Finset.sum_le_sum fun i _ => by
          nlinarith [hnn i, hle1 i]
      _ = 1 := hsum1
  -- Cauchy–Schwarz over `x : X`: `(∑_x 2 ‖blk x‖_Tr)² ≤ |X| * ∑_x (2 ‖blk x‖_Tr)² ≤ 2^{q - N}`.
  have hsq_final : (2 * ∑ x : X, (blk x).traceNorm) ^ 2 ≤ ((2 : ℝ) ^ (-r)) ^ 2 := by
    rw [Finset.mul_sum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
      (fun _ => (1 : ℝ)) (fun x => 2 * (blk x).traceNorm)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hsum_sq : ∑ x : X, (2 * (blk x).traceNorm) ^ 2 ≤
        (2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹ := by
      calc ∑ x : X, (2 * (blk x).traceNorm) ^ 2
          ≤ ∑ x : X, ((2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹ ^ 2 *
              ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖∑ a : X, (M a x : ℂ) * σ a i j‖ ^ 2) :=
            Finset.sum_le_sum fun x _ => hblk_hs x
        _ = (2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹ ^ 2 *
              ∑ i : QubitBasis q, ∑ j : QubitBasis q,
                ∑ x : X, ‖∑ a : X, (M a x : ℂ) * σ a i j‖ ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = (2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹ ^ 2 *
              ((Fintype.card X : ℝ) * ∑ a : X,
                ∑ i : QubitBasis q, ∑ j : QubitBasis q, ‖σ a i j‖ ^ 2) := by
            simp_rw [hparseval, ← Finset.mul_sum]
            congr 2
            refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
            exact Finset.sum_comm
        _ ≤ (2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹ ^ 2 *
              ((Fintype.card X : ℝ) * ∑ _a : X, (1 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun a _ => hhs_le1 a) (Nat.cast_nonneg _)) (by positivity)
        _ = (2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            have hne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
            field_simp [hne]
    have hpow_le : (2 : ℝ) ^ q * (Fintype.card X : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (-r)) ^ 2 := by
      rw [hcardX, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    calc (∑ x : X, 2 * (blk x).traceNorm) ^ 2
        ≤ (Fintype.card X : ℝ) * ∑ x : X, (2 * (blk x).traceNorm) ^ 2 := hcs
      _ ≤ (Fintype.card X : ℝ) * ((2 : ℝ) ^ q * ((Fintype.card X : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ q * (Fintype.card X : ℝ)⁻¹ := by
          have hne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          field_simp [hne]
      _ ≤ ((2 : ℝ) ^ (-r)) ^ 2 := hpow_le
  have hnn : 0 ≤ 2 * ∑ x : X, (blk x).traceNorm :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => traceNorm_nonneg _)
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-r))]
  exact Real.sqrt_le_sqrt hsq_final

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for **Theorem C** (`thm_C`):
on `X = A = 𝔽₂^200`, `q = 2`, `q' = 1` (`1` qubit of quantum memory), `r = 99`, `T = 1`, the
parity extractor satisfies `IsXStrongQuantumExtractor`, `2 * 1 ≤ 2`, and the resulting
`thm_C` bound strictly beats `1`. -/
theorem thm_C_nonvacuous :
    let X := Fin 200 → ZMod 2
    let M : X → X → ℝ := fun a x => (-1 : ℝ) ^ (a ⬝ᵥ x).val
    ∃ (bp : PureQuantumBranchingProgram X X 1 1),
      2 * 1 ≤ 2 ∧
      IsXStrongQuantumExtractor M 2 99 ∧
      bp.successProb M ≤
        (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) +
          8 * (1 : ℝ) * Real.sqrt (Real.logb 2 (Fintype.card X) + (2 : ℝ)) *
            (2 : ℝ) ^ (-(99 : ℝ) / 4) := by
  let X := Fin 200 → ZMod 2
  let M : X → X → ℝ := fun a x => (-1 : ℝ) ^ (a ⬝ᵥ x).val
  let idChan : QuantumChannel (QubitBasis 1) :=
    { toLinearMap := LinearMap.id
      exists_kraus := ⟨1, fun _ => 1, by simp, fun A => by simp⟩ }
  let bp : PureQuantumBranchingProgram X X 1 1 :=
    { step := fun _ _ _ => idChan
      decode := fun _ => 0 }
  have hExt : IsXStrongQuantumExtractor M 2 99 :=
    parity_isXStrongQuantumExtractor 200 2 (by norm_num)
  have hbound := thm_C (q := 2) (q' := 1) le_rfl hExt bp
  exact ⟨bp, le_rfl, hExt, by simpa [X, M] using hbound⟩

end LinearQuantumLowerBound

end Papers.arxiv_2303_00209
