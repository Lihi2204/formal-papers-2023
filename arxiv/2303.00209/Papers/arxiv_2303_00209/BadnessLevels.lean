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
public import Papers.arxiv_2303_00209.FidelityAndTruncation
public import Papers.arxiv_2303_00209.Whitening
public import Papers.arxiv_2303_00209.TruncatedProgram
public import Papers.arxiv_2303_00209.TargetSystem
public import Papers.arxiv_2303_00209.Badness
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Section 5.2: Paper's Classical Badness Register `τ^{(t)}_{XVWB}` and Lemma 5.4

This module formalizes the classical badness register `B ∈ {0, …, T}` defined in Section 5.2
(`main.tex:831-866`) and proves **Lemma 5.4** (`lemma:badnessweight`, `main.tex:929-965`):

* `unShiftBad`, `shiftBad`, `badnessDistW`.
* `tauWithBadnessBlockA`, `tauWithBadnessBlockAB`, `tauWithBadnessBlock`, `tauWithBadness`.
* `tauWithBadnessBlock_properties`: consistency `∑_β τ^{(t)}_{XVW|β} = τ^{(t)}_{XVW}`,
  vanishing for `β > t`, and `IsCQSystem` preservation.
* `lemma_badnessweight`: `Tr[τ^{(t)}_{XVW|β}] ≤ 2^{-k β} · C(t, β)` for all `t ≤ T` and
  `β : Fin (T + 1)`.
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

section ClassicalBadnessRegister

variable {X A V W : Type*}

/-- Cyclic decrement `(β + T) mod (T + 1)` on `Fin (T + 1)`, inverse to `shiftBad`. -/
def unShiftBad (T : ℕ) (β : Fin (T + 1)) : Fin (T + 1) :=
  ⟨(β.val + T) % (T + 1), Nat.mod_lt _ (Nat.succ_pos T)⟩

/-- Cyclic increment `(β + 1) mod (T + 1)` on `Fin (T + 1)`. -/
def shiftBad (T : ℕ) (β : Fin (T + 1)) : Fin (T + 1) :=
  ⟨(β.val + 1) % (T + 1), Nat.mod_lt _ (Nat.succ_pos T)⟩

theorem unShiftBad_zero (T : ℕ) : unShiftBad T ⟨0, Nat.succ_pos T⟩ = ⟨T, Nat.lt_succ_self T⟩ := by
  ext; simp [unShiftBad, Nat.mod_eq_of_lt (Nat.lt_succ_self T)]

theorem unShiftBad_succ (T : ℕ) (k : ℕ) (hk : k + 1 < T + 1) :
    unShiftBad T ⟨k + 1, hk⟩ = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  ext
  simp only [unShiftBad]
  have h1 : k + 1 + T = k + (T + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hk)]

theorem unShiftBad_shiftBad (T : ℕ) (β : Fin (T + 1)) : unShiftBad T (shiftBad T β) = β := by
  ext
  simp only [unShiftBad, shiftBad]
  rw [Nat.mod_add_mod]
  have h1 : β.val + 1 + T = β.val + (T + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt β.isLt]

theorem shiftBad_unShiftBad (T : ℕ) (β : Fin (T + 1)) : shiftBad T (unShiftBad T β) = β := by
  ext
  simp only [unShiftBad, shiftBad]
  rw [Nat.mod_add_mod]
  have h1 : β.val + T + 1 = β.val + (T + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt β.isLt]

/-- Conditional badness distribution
`P^{τ^{(t)}}_{B|w}(β) = Tr[τ^{(t)}_{XV|w,β}] / Tr[τ^{(t)}_{XV|w}]` (`main.tex:837`). -/
noncomputable def badnessDistW [Fintype X] [Fintype V] {T : ℕ}
    (τB : Fin (T + 1) → Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) (β : Fin (T + 1)) : ℝ :=
  (condXV (τB β) w).trace.re / (condXV (∑ β' : Fin (T + 1), τB β') w).trace.re

theorem badnessDistW_apply [Fintype X] [Fintype V] {T : ℕ}
    (τB : Fin (T + 1) → Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) (β : Fin (T + 1)) :
    badnessDistW τB w β =
      (condXV (τB β) w).trace.re / (condXV (∑ β' : Fin (T + 1), τB β') w).trace.re := by rfl

/-- Truncation step (`eq:trunc`, `main.tex:836-838`) for the classical badness register `B`:
`τ^{(t,a)}_{XVW|β} = ∑_w P^{τ^{(t)}}_{B|w}(β) · (τ^{(t,a)}_{XV|w} ⊗ |w⟩⟨w|)`. -/
noncomputable def tauWithBadnessBlockA [Fintype X] [Fintype V] [DecidableEq W] {T : ℕ}
    (τB : Fin (T + 1) → Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ) (β : Fin (T + 1)) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  cqOfXVBlocks fun w => ((badnessDistW τB w β : ℝ) : ℂ) • condXV τA w

/-- Permutation update `U_a` and sample conditioning (`main.tex:840-846`) for `B`. -/
noncomputable def tauWithBadnessBlockAB [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq W]
    {T : ℕ} (M : A → X → ℝ) (P : X → ℝ) (r : ℝ)
    (τB : Fin (T + 1) → Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ) (a : A) (b : Bool) (β : Fin (T + 1)) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  cqOfXVBlocks fun w =>
    condXV (tauABOf M
      (tauWithBadnessBlockA τB τA
        (@ite _ (IsBadEvent M τA P r w a) (Classical.propDecidable _)
          (unShiftBad T β) β)) a b) w

theorem condXV_tauWithBadnessBlockA [Fintype X] [Fintype V] [DecidableEq W] {T : ℕ}
    (τB : Fin (T + 1) → Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ) (β : Fin (T + 1)) (w : W) :
    condXV (tauWithBadnessBlockA τB τA β) w =
      ((badnessDistW τB w β : ℝ) : ℂ) • condXV τA w := by
  ext p q; simp [condXV_apply, tauWithBadnessBlockA, cqOfXVBlocks_apply]

theorem condXV_tauWithBadnessBlockAB [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq W]
    {T : ℕ} (M : A → X → ℝ) (P : X → ℝ) (r : ℝ)
    (τB : Fin (T + 1) → Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ) (a : A) (b : Bool) (β : Fin (T + 1)) (w : W) :
    condXV (tauWithBadnessBlockAB M P r τB τA a b β) w =
      condXV (tauABOf M
        (tauWithBadnessBlockA τB τA
          (@ite _ (IsBadEvent M τA P r w a) (Classical.propDecidable _)
            (unShiftBad T β) β)) a b) w := by
  ext p q; simp [condXV_apply, tauWithBadnessBlockAB, cqOfXVBlocks_apply]

/-- Per-badness-level block `τ^{(t)}_{XVW|β}` of the paper's extended system `τ^{(t)}_{XVWB}`
(`main.tex:831-850`). -/
noncomputable def tauWithBadnessBlock [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (P : X → ℝ) :
    (t : ℕ) → t ≤ T → Fin (T + 1) →
      Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ
  | 0, _, β => if β.val = 0 then initialState X q m else 0
  | t + 1, ht, β =>
      let ht' := Nat.le_of_succ_le ht
      let τB := tauWithBadnessBlock bp M ℓ r P t ht'
      let τA : A → _ := fun a => truncTauA bp M ℓ r t ht' a
      ((Fintype.card A : ℂ)⁻¹) •
        ∑ a : A,
          (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a true β) +
           applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a false β))

/-- Full classical–quantum–badness system `τ^{(t)}_{XVWB}` as a block-diagonal matrix over
`β ∈ Fin (T + 1)` (`main.tex:831-850`). -/
noncomputable def tauWithBadness [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (P : X → ℝ)
    (t : ℕ) (ht : t ≤ T) :
    Matrix ((X × (QubitBasis q × BitSpace m)) × Fin (T + 1))
      ((X × (QubitBasis q × BitSpace m)) × Fin (T + 1)) ℂ :=
  blockDiagonal (tauWithBadnessBlock bp M ℓ r P t ht)

theorem tauWithBadnessBlock_zero [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (P : X → ℝ)
    (h0 : 0 ≤ T) (β : Fin (T + 1)) :
    tauWithBadnessBlock bp M ℓ r P 0 h0 β =
      if β.val = 0 then initialState X q m else 0 := by rfl

theorem tauWithBadnessBlock_succ [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (P : X → ℝ)
    (t : ℕ) (ht : t + 1 ≤ T) (β : Fin (T + 1)) :
    tauWithBadnessBlock bp M ℓ r P (t + 1) ht β =
      ((Fintype.card A : ℂ)⁻¹) •
        ∑ a : A,
          (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (tauWithBadnessBlockAB M P r
                (tauWithBadnessBlock bp M ℓ r P t (Nat.le_of_succ_le ht))
                (truncTauA bp M ℓ r t (Nat.le_of_succ_le ht) a) a true β) +
           applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (tauWithBadnessBlockAB M P r
                (tauWithBadnessBlock bp M ℓ r P t (Nat.le_of_succ_le ht))
                (truncTauA bp M ℓ r t (Nat.le_of_succ_le ht) a) a false β)) := by rfl

/-- Helper: trace of a truncated block `condXV (truncateCQ τ G) w` is at most `Tr[condXV τ w]`. -/
theorem trace_condXV_truncateCQ_le [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ)
    (G : EuclideanSpace ℂ V → W → Prop) (w : W) :
    (condXV (truncateCQ τ G) w).trace.re ≤ (condXV τ w).trace.re := by
  let wt := chosenTruncationWitness (condXV τ w) (fun v => G v w)
  rw [condXV_truncateCQ, truncateBipOfWitness_eq]
  let P : Matrix (X × V) (X × V) ℂ := (1 : Matrix X X ℂ) ⊗ₖ wt.projV
  have hP : IsOrthProj P := isOrthProj_one.kronecker wt.isOrthProj_projV
  have hA := posSemidef_condXV hτ.partialDensity.posSemidef w
  have htr_eq : (P * condXV τ w * P).trace = (P * condXV τ w).trace := by
    rw [trace_mul_comm (P * condXV τ w) P, ← Matrix.mul_assoc, hP.idemp]
  have hdiff : 0 ≤ ((1 - P) * condXV τ w).trace.re :=
    (Complex.nonneg_iff.mp (hP.one_sub.posSemidef.trace_mul_nonneg hA)).1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hdiff
  change (P * condXV τ w * P).trace.re ≤ _
  rw [htr_eq]
  linarith

/-- Trace of `condXV (truncTauA t a) w` is at most `Tr[condXV (truncTau t) w]`. -/
theorem trace_condXV_truncTauA_le [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ)
    (t : ℕ) (ht : t ≤ T) (a : A) (w : BitSpace m) :
    (condXV (truncTauA bp M ℓ r t ht a) w).trace.re ≤
      (condXV (truncTau bp M ℓ r t ht) w).trace.re := by
  have hτt := truncTau_isCQSystem bp M ℓ r t ht
  have hτCirc := truncTauCirc_isCQSystem bp M ℓ r t ht
  have hτInf := truncTauInf_isCQSystem bp M ℓ r t ht
  have h1 : (condXV (truncTauA bp M ℓ r t ht a) w).trace.re ≤
      (condXV (truncTauInf bp M ℓ r t ht) w).trace.re := by
    rw [truncTauA_eq, tauAOf_eq]
    exact trace_condXV_truncateCQ_le hτInf _ w
  have h2 : (condXV (truncTauInf bp M ℓ r t ht) w).trace.re ≤
      (condXV (truncTauCirc bp M ℓ r t ht) w).trace.re := by
    rw [truncTauInf_eq, tauInfOf_eq]
    exact trace_condXV_truncateCQ_le hτCirc _ w
  have h3 : (condXV (truncTauCirc bp M ℓ r t ht) w).trace.re ≤
      (condXV (truncTauStar bp M ℓ r t ht) w).trace.re := by
    rw [truncTauCirc_eq]
    have hsub := (cor_g_inf1 hτt ℓ r).1 w
    have hnn := (Complex.nonneg_iff.mp hsub.trace_nonneg).1
    rw [trace_sub, Complex.sub_re] at hnn
    rw [truncTauStar_eq]; linarith
  have h4 : (condXV (truncTauStar bp M ℓ r t ht) w).trace.re ≤
      (condXV (truncTau bp M ℓ r t ht) w).trace.re := by
    rw [truncTauStar_eq, tauStarOf_eq]
    exact trace_condXV_truncateCQ_le hτt _ w
  linarith

/-- Core consistency of `tauWithBadnessBlock` (`main.tex:853-866`):
each block is a CQ system, blocks with `β > t` vanish, and `∑_β τ^{(t)}_{XVW|β} = τ^{(t)}_{XVW}`. -/
theorem tauWithBadnessBlock_properties [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype A] [Nonempty A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (P : X → ℝ)
    (t : ℕ) (ht : t ≤ T) :
    (∀ β : Fin (T + 1), IsCQSystem (tauWithBadnessBlock bp M ℓ r P t ht β)) ∧
    (∀ β : Fin (T + 1), t < β.val → tauWithBadnessBlock bp M ℓ r P t ht β = 0) ∧
    (∑ β : Fin (T + 1), tauWithBadnessBlock bp M ℓ r P t ht β = truncTau bp M ℓ r t ht) := by
  classical
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro β
      rw [tauWithBadnessBlock_zero]
      split_ifs
      · exact initialState_isCQSystem X q m
      · exact ⟨⟨PosSemidef.zero, by simp⟩, IsClassicalOnXW.of_forall fun _ _ _ _ _ _ _ => rfl⟩
    · intro β hβ
      rw [tauWithBadnessBlock_zero]
      have hne : β.val ≠ 0 := Nat.ne_of_gt hβ
      simp [hne]
    · rw [truncTau_zero]
      rw [Finset.sum_eq_single (⟨0, Nat.succ_pos T⟩ : Fin (T + 1))]
      · simp [tauWithBadnessBlock_zero]
      · intro β _ hne
        have hval : β.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [tauWithBadnessBlock_zero, hval]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    obtain ⟨ih_cq, ih_zero, ih_sum⟩ := ih ht'
    let τB := tauWithBadnessBlock bp M ℓ r P t ht'
    let τA : A → _ := fun a => truncTauA bp M ℓ r t ht' a
    have hτA_cq : ∀ a, IsCQSystem (τA a) := fun a => truncTauA_isCQSystem bp M ℓ r t ht' a
    have hτt_cq : IsCQSystem (truncTau bp M ℓ r t ht') := truncTau_isCQSystem bp M ℓ r t ht'
    have hdist_nn : ∀ w β, 0 ≤ badnessDistW τB w β := fun w β => by
      rw [badnessDistW_apply, ih_sum]
      exact div_nonneg
        (Complex.nonneg_iff.mp
          (posSemidef_condXV (ih_cq β).partialDensity.posSemidef w).trace_nonneg).1
        (Complex.nonneg_iff.mp
          (posSemidef_condXV hτt_cq.partialDensity.posSemidef w).trace_nonneg).1
    have hdist_le_one : ∀ w β, badnessDistW τB w β ≤ 1 := fun w β => by
      rw [badnessDistW_apply]
      have hsum_tr : (condXV (∑ β' : Fin (T + 1), τB β') w).trace.re =
          ∑ β' : Fin (T + 1), (condXV (τB β') w).trace.re := by
        simp only [Matrix.trace, diag_apply, Complex.re_sum, condXV_apply, Matrix.sum_apply]
        exact Finset.sum_comm
      by_cases hpos : 0 < (condXV (∑ β' : Fin (T + 1), τB β') w).trace.re
      · rw [div_le_one hpos, hsum_tr]
        exact Finset.single_le_sum (f := fun β' => (condXV (τB β') w).trace.re)
          (fun β' _ => (Complex.nonneg_iff.mp
            (posSemidef_condXV (ih_cq β').partialDensity.posSemidef w).trace_nonneg).1)
          (Finset.mem_univ β)
      · have h0 : (condXV (∑ β' : Fin (T + 1), τB β') w).trace.re = 0 := by
          rw [ih_sum] at hpos ⊢
          exact le_antisymm (not_lt.mp hpos)
            (Complex.nonneg_iff.mp
              (posSemidef_condXV hτt_cq.partialDensity.posSemidef w).trace_nonneg).1
        rw [h0, div_zero]; norm_num
    have hA_cq : ∀ a β, IsCQSystem (tauWithBadnessBlockA τB (τA a) β) := by
      intro a β
      have hpsd : (tauWithBadnessBlockA τB (τA a) β).PosSemidef := by
        let e : (X × QubitBasis q) × BitSpace m ≃ X × (QubitBasis q × BitSpace m) :=
          Equiv.prodAssoc _ _ _
        have hre : Matrix.reindex e.symm e.symm (tauWithBadnessBlockA τB (τA a) β) =
            blockDiagonal fun w =>
              ((badnessDistW τB w β : ℝ) : ℂ) • condXV (τA a) w := by
          ext ⟨⟨x, v⟩, w⟩ ⟨⟨x', v'⟩, w'⟩
          simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, e, Equiv.prodAssoc_apply,
            tauWithBadnessBlockA, cqOfXVBlocks_apply, blockDiagonal_apply]
        have h1 : (Matrix.reindex e.symm e.symm (tauWithBadnessBlockA τB (τA a) β)).PosSemidef := by
          rw [hre]
          refine posSemidef_blockDiagonal fun w => ?_
          have hreal : ((badnessDistW τB w β : ℝ) : ℂ) • condXV (τA a) w =
              (badnessDistW τB w β : ℝ) • condXV (τA a) w := by
            ext p q'; simp [Complex.real_smul]
          rw [hreal]
          exact (posSemidef_condXV (hτA_cq a).partialDensity.posSemidef w).smul (hdist_nn w β)
        simpa [Matrix.reindex_apply] using h1.submatrix e.symm
      refine ⟨⟨hpsd, ?_⟩, IsClassicalOnXW.of_forall ?_⟩
      · rw [trace_eq_sum_condXV, Complex.re_sum]
        calc ∑ w : BitSpace m, (condXV (tauWithBadnessBlockA τB (τA a) β) w).trace.re
            = ∑ w : BitSpace m, badnessDistW τB w β * (condXV (τA a) w).trace.re := by
              refine Finset.sum_congr rfl fun w _ => ?_
              have hcond : condXV (tauWithBadnessBlockA τB (τA a) β) w =
                  ((badnessDistW τB w β : ℝ) : ℂ) • condXV (τA a) w := by
                ext p q'; simp [condXV_apply, tauWithBadnessBlockA, cqOfXVBlocks_apply]
              rw [hcond, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]
          _ ≤ ∑ w : BitSpace m, 1 * (condXV (τA a) w).trace.re :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hdist_le_one w β)
                (Complex.nonneg_iff.mp
                  (posSemidef_condXV (hτA_cq a).partialDensity.posSemidef w).trace_nonneg).1
          _ = (τA a).trace.re := by
              simp only [one_mul, ← Complex.re_sum, ← trace_eq_sum_condXV]
          _ ≤ 1 := (hτA_cq a).partialDensity.trace_le_one
      · intro x x' v v' w w' hne
        simp only [tauWithBadnessBlockA, cqOfXVBlocks_apply]
        rcases hne with hx | hw
        · by_cases hw' : w = w'
          · subst hw'
            simp only [ite_true, Matrix.smul_apply, smul_eq_mul, condXV_apply]
            rw [(hτA_cq a).classicalXW.apply_eq_zero (Or.inl hx), mul_zero]
          · simp [hw']
        · simp [hw]
    have hAB_cq : ∀ a b β, IsCQSystem (tauWithBadnessBlockAB M P r τB (τA a) a b β) := by
      intro a b β
      have hpsd : (tauWithBadnessBlockAB M P r τB (τA a) a b β).PosSemidef := by
        let e : (X × QubitBasis q) × BitSpace m ≃ X × (QubitBasis q × BitSpace m) :=
          Equiv.prodAssoc _ _ _
        have hre : Matrix.reindex e.symm e.symm (tauWithBadnessBlockAB M P r τB (τA a) a b β) =
            blockDiagonal fun w =>
              condXV (tauABOf M
                (tauWithBadnessBlockA τB (τA a)
                  (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β)) a b) w := by
          ext ⟨⟨x, v⟩, w⟩ ⟨⟨x', v'⟩, w'⟩
          simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, e, Equiv.prodAssoc_apply,
            tauWithBadnessBlockAB, cqOfXVBlocks_apply, blockDiagonal_apply]
        have h1 : (Matrix.reindex e.symm e.symm
            (tauWithBadnessBlockAB M P r τB (τA a) a b β)).PosSemidef := by
          rw [hre]
          exact posSemidef_blockDiagonal fun w =>
            posSemidef_condXV (tauABOf_isCQSystem M (hA_cq a _) a b).partialDensity.posSemidef w
        simpa [Matrix.reindex_apply] using h1.submatrix e.symm
      refine ⟨⟨hpsd, ?_⟩, IsClassicalOnXW.of_forall ?_⟩
      · rw [trace_eq_sum_condXV, Complex.re_sum]
        calc ∑ w : BitSpace m, (condXV (tauWithBadnessBlockAB M P r τB (τA a) a b β) w).trace.re
            ≤ ∑ w : BitSpace m, (condXV (τA a) w).trace.re := by
              refine Finset.sum_le_sum fun w _ => ?_
              let β' := if IsBadEvent M (τA a) P r w a then unShiftBad T β else β
              have hcond : condXV (tauWithBadnessBlockAB M P r τB (τA a) a b β) w =
                  condXV (tauABOf M (tauWithBadnessBlockA τB (τA a) β') a b) w := by
                ext p q'; simp [condXV_apply, tauWithBadnessBlockAB, cqOfXVBlocks_apply, β']
              rw [hcond]
              simp only [Matrix.trace, diag_apply, Complex.re_sum, Fintype.sum_prod_type]
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
              simp only [condXV_apply, tauABOf_apply, and_self, ite_true]
              split_ifs
              · simp only [condV_apply, tauWithBadnessBlockA, cqOfXVBlocks_apply, ite_true,
                  Matrix.smul_apply, smul_eq_mul, condXV_apply, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero]
                have hdiag_nn : 0 ≤ (τA a (x, i, w) (x, i, w)).re := by
                  have h := (Complex.nonneg_iff.mp
                    ((posSemidef_condV (hτA_cq a).partialDensity.posSemidef x w).diag_nonneg
                      (i := i))).1
                  simpa only [condV_apply] using h
                calc badnessDistW τB w β' * (τA a (x, i, w) (x, i, w)).re
                    ≤ 1 * (τA a (x, i, w) (x, i, w)).re :=
                      mul_le_mul_of_nonneg_right (hdist_le_one w β') hdiag_nn
                  _ = (τA a (x, i, w) (x, i, w)).re := one_mul _
              · simp only [Matrix.zero_apply, Complex.zero_re]
                have h := (Complex.nonneg_iff.mp
                  ((posSemidef_condV (hτA_cq a).partialDensity.posSemidef x w).diag_nonneg
                    (i := i))).1
                simpa only [condV_apply] using h
          _ = (τA a).trace.re := by rw [← Complex.re_sum, ← trace_eq_sum_condXV]
          _ ≤ 1 := (hτA_cq a).partialDensity.trace_le_one
      · intro x x' v v' w w' hne
        simp only [tauWithBadnessBlockAB, cqOfXVBlocks_apply]
        rcases hne with hx | hw
        · by_cases hw' : w = w'
          · subst hw'
            simp only [ite_true, condXV_apply]
            exact (tauABOf_isCQSystem M (hA_cq a _) a b).classicalXW.apply_eq_zero (Or.inl hx)
          · simp [hw']
        · simp [hw]
    have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_A : ∀ a, ∑ β : Fin (T + 1), tauWithBadnessBlockA τB (τA a) β = τA a := by
      intro a
      apply Matrix.ext
      rintro ⟨x, v, w⟩ ⟨x', v', w'⟩
      rw [Matrix.sum_apply]
      by_cases hw : w = w'
      · subst hw
        simp only [tauWithBadnessBlockA, cqOfXVBlocks_apply, ite_true, Matrix.smul_apply,
          smul_eq_mul, condXV_apply, ← Finset.sum_mul]
        by_cases hpos : 0 < (condXV (truncTau bp M ℓ r t ht') w).trace.re
        · have hsum1 : ∑ β : Fin (T + 1), ((badnessDistW τB w β : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_sum]
            have hr1 : ∑ β : Fin (T + 1), badnessDistW τB w β = 1 := by
              simp only [badnessDistW_apply, ← Finset.sum_div]
              have hnum : ∑ β : Fin (T + 1), (condXV (τB β) w).trace.re =
                  (condXV (∑ β : Fin (T + 1), τB β) w).trace.re := by
                simp only [Matrix.trace, diag_apply, Complex.re_sum, condXV_apply,
                  Matrix.sum_apply]
                exact Finset.sum_comm
              rw [hnum, ih_sum, div_self hpos.ne']
            rw [hr1, Complex.ofReal_one]
          rw [hsum1, one_mul]
        · have htr0 : (condXV (τA a) w).trace.re = 0 := by
            have hle := trace_condXV_truncTauA_le bp M ℓ r t ht' a w
            have hnn := (Complex.nonneg_iff.mp
              (posSemidef_condXV (hτA_cq a).partialDensity.posSemidef w).trace_nonneg).1
            have hnn_t := (Complex.nonneg_iff.mp
              (posSemidef_condXV hτt_cq.partialDensity.posSemidef w).trace_nonneg).1
            linarith
          have hblk0 : condXV (τA a) w = 0 := by
            have hpsd := posSemidef_condXV (hτA_cq a).partialDensity.posSemidef w
            have htr_c : (condXV (τA a) w).trace = 0 := by
              apply Complex.ext
              · exact htr0
              · exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
            exact (hpsd.trace_eq_zero_iff).mp htr_c
          have hent : τA a (x, v, w) (x', v', w) = 0 := by
            simpa only [condXV_apply, Matrix.zero_apply] using
              congrFun (congrFun hblk0 (x, v)) (x', v')
          rw [hent, mul_zero]
      · simp only [tauWithBadnessBlockA, cqOfXVBlocks_apply, hw, ite_false, Finset.sum_const_zero]
        exact ((hτA_cq a).classicalXW.apply_eq_zero (Or.inr hw)).symm
    have hsum_AB : ∀ a b,
        ∑ β : Fin (T + 1), tauWithBadnessBlockAB M P r τB (τA a) a b β =
          tauABOf M (τA a) a b := by
      intro a b
      apply Matrix.ext
      rintro ⟨x, v, w⟩ ⟨x', v', w'⟩
      rw [Matrix.sum_apply]
      by_cases hw : w = w'
      · subst hw
        simp only [tauWithBadnessBlockAB, cqOfXVBlocks_apply, ite_true, condXV_apply]
        have hperm : ∀ f : Fin (T + 1) → ℂ,
            (∑ β : Fin (T + 1),
              f (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β)) =
              ∑ β : Fin (T + 1), f β := by
          intro f
          by_cases hbad : IsBadEvent M (τA a) P r w a
          · simp only [hbad, ite_true]
            let e : Fin (T + 1) ≃ Fin (T + 1) :=
              ⟨unShiftBad T, shiftBad T, shiftBad_unShiftBad T, unShiftBad_shiftBad T⟩
            exact Fintype.sum_equiv e (fun β => f (e β)) f (fun _ => rfl)
          · simp [hbad]
        rw [hperm (fun β =>
          tauABOf M (tauWithBadnessBlockA τB (τA a) β) a b (x, v, w) (x', v', w))]
        simp only [tauABOf_apply, and_true]
        by_cases hx : x = x'
        · subst hx
          simp only [ite_true]
          split_ifs
          · have h := congrFun (congrFun (hsum_A a) (x, v, w)) (x, v', w)
            rw [Matrix.sum_apply] at h
            simpa only [condV_apply] using h
          · simp
        · simp [hx]
      · simp only [tauWithBadnessBlockAB, cqOfXVBlocks_apply, hw, ite_false, Finset.sum_const_zero]
        exact ((tauABOf_isCQSystem M (hτA_cq a) a b).classicalXW.apply_eq_zero (Or.inr hw)).symm
    refine ⟨?_, ?_, ?_⟩
    · intro β
      rw [tauWithBadnessBlock_succ]
      have hreal : ((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
          (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a true β) +
           applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a false β)) =
          ((Fintype.card A : ℝ)⁻¹ : ℝ) • ∑ a : A,
            (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
                (tauWithBadnessBlockAB M P r τB (τA a) a true β) +
             applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
                (tauWithBadnessBlockAB M P r τB (τA a) a false β)) := by
        ext p q'; simp [Complex.real_smul]
      have hterm_cq : ∀ a b,
          IsCQSystem (applyOnVW (bp.step ⟨t, ht⟩ a b).toQuantumChannel
            (tauWithBadnessBlockAB M P r τB (τA a) a b β)) :=
        fun a b => applyOnVW_preserves_isCQSystem (bp.step ⟨t, ht⟩ a b) (hAB_cq a b β)
      refine ⟨⟨?_, ?_⟩, IsClassicalOnXW.of_forall ?_⟩
      · rw [hreal]
        exact (posSemidef_sum _ fun a _ =>
          (hterm_cq a true).partialDensity.posSemidef.add
            (hterm_cq a false).partialDensity.posSemidef).smul (inv_nonneg.mpr hcardA.le)
      · rw [hreal, trace_smul, trace_sum]
        simp_rw [trace_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum, Complex.add_re]
        have htr_le : ∀ a : A,
            (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a true β)).trace.re +
            (applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a false β)).trace.re ≤ 1 := by
          intro a
          have htp : ∀ b, (applyOnVW (bp.step ⟨t, ht⟩ a b).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a b β)).trace =
              (tauWithBadnessBlockAB M P r τB (τA a) a b β).trace := by
            intro b
            rw [trace_eq_sum_condVW,
              trace_eq_sum_condVW (tauWithBadnessBlockAB M P r τB (τA a) a b β)]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [condVW_applyOnVW, (bp.step ⟨t, ht⟩ a b).toQuantumChannel.trace_eq]
          rw [htp true, htp false]
          have hsum_tf : tauWithBadnessBlockAB M P r τB (τA a) a true β +
              tauWithBadnessBlockAB M P r τB (τA a) a false β =
              cqOfXVBlocks fun w => condXV (tauWithBadnessBlockA τB (τA a)
                (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β)) w := by
            apply Matrix.ext
            rintro ⟨x, v, w⟩ ⟨x', v', w'⟩
            by_cases hw : w = w'
            · subst hw
              simp only [Matrix.add_apply, tauWithBadnessBlockAB, cqOfXVBlocks_apply, ite_true,
                condXV_apply, tauABOf_apply, and_true]
              by_cases hx : x = x'
              · subst hx
                simp only [ite_true]
                cases signToBool (M a x) <;> simp [condV_apply]
              · simp only [hx, ite_false, add_zero]
                exact ((hA_cq a _).classicalXW.apply_eq_zero (Or.inl hx)).symm
            · simp [tauWithBadnessBlockAB, cqOfXVBlocks_apply, hw]
          rw [← Complex.add_re, ← trace_add, hsum_tf, trace_eq_sum_condXV, Complex.re_sum]
          calc ∑ w : BitSpace m, (condXV (cqOfXVBlocks fun w' =>
                  condXV (tauWithBadnessBlockA τB (τA a)
                    (if IsBadEvent M (τA a) P r w' a then unShiftBad T β else β)) w') w).trace.re
              ≤ ∑ w : BitSpace m, (condXV (τA a) w).trace.re := by
                refine Finset.sum_le_sum fun w _ => ?_
                have hcond : condXV (cqOfXVBlocks fun w' =>
                    condXV (tauWithBadnessBlockA τB (τA a)
                      (if IsBadEvent M (τA a) P r w' a then unShiftBad T β else β)) w') w =
                    ((badnessDistW τB w
                      (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) :
                      ℝ) : ℂ) • condXV (τA a) w := by
                  ext p q'
                  simp [condXV_apply, cqOfXVBlocks_apply, tauWithBadnessBlockA]
                rw [hcond, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero]
                have hnn := (Complex.nonneg_iff.mp
                  (posSemidef_condXV (hτA_cq a).partialDensity.posSemidef w).trace_nonneg).1
                calc badnessDistW τB w _ * (condXV (τA a) w).trace.re
                    ≤ 1 * (condXV (τA a) w).trace.re :=
                      mul_le_mul_of_nonneg_right (hdist_le_one w _) hnn
                  _ = (condXV (τA a) w).trace.re := one_mul _
            _ = (τA a).trace.re := by rw [← Complex.re_sum, ← trace_eq_sum_condXV]
            _ ≤ 1 := (hτA_cq a).partialDensity.trace_le_one
        calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
              ((applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel _).trace.re +
               (applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel _).trace.re)
            ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _a : A, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => htr_le a)
                (inv_nonneg.mpr hcardA.le)
          _ = 1 := by simp [hcardA.ne']
      · intro x x' v v' w w' hne
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
        rw [(hterm_cq a true).classicalXW.apply_eq_zero hne,
          (hterm_cq a false).classicalXW.apply_eq_zero hne, add_zero]
    · intro β hβ
      rw [tauWithBadnessBlock_succ]
      have hβ_gt : t < β.val := by omega
      have hun_gt : t < (unShiftBad T β).val := by
        have hpos : 0 < β.val := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have h1 : β = ⟨k + 1, by omega⟩ := Fin.ext hk
        rw [h1, unShiftBad_succ]
        simp; omega
      have hzero_AB : ∀ a b, tauWithBadnessBlockAB M P r τB (τA a) a b β = 0 := by
        intro a b
        apply Matrix.ext
        rintro ⟨x, v, w⟩ ⟨x', v', w'⟩
        simp only [tauWithBadnessBlockAB, cqOfXVBlocks_apply, Matrix.zero_apply]
        by_cases hw : w = w'
        · subst hw
          simp only [ite_true, condXV_apply, tauABOf_apply, and_true]
          by_cases hx : x = x'
          · subst hx
            simp only [ite_true]
            by_cases hsb : signToBool (M a x) = b
            · simp only [hsb, ite_true, condV_apply, tauWithBadnessBlockA, cqOfXVBlocks_apply,
                Matrix.smul_apply, smul_eq_mul, badnessDistW_apply]
              have h0 : τB (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) = 0 := by
                split_ifs
                · exact ih_zero _ hun_gt
                · exact ih_zero _ hβ_gt
              rw [h0]
              have hcz : condXV (0 : Matrix (X × (QubitBasis q × BitSpace m))
                  (X × (QubitBasis q × BitSpace m)) ℂ) w = 0 := by
                ext p q'; simp [condXV_apply]
              simp [hcz]
            · simp [hsb]
          · simp [hx]
        · simp [hw]
      have hmap0 : ∀ a b,
          applyOnVW (bp.step ⟨t, ht⟩ a b).toQuantumChannel (0 : Matrix
            (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ) = 0 := by
        intro a b
        have hdiag0 : ∀ x1 x2 (p1 q1 : QubitBasis q × BitSpace m), x1 ≠ x2 →
            (0 : Matrix (X × (QubitBasis q × BitSpace m))
              (X × (QubitBasis q × BitSpace m)) ℂ) (x1, p1) (x2, q1) = 0 :=
          fun _ _ _ _ _ => rfl
        rw [applyOnVW_eq_cqOfVWBlocks (bp.step ⟨t, ht⟩ a b).toQuantumChannel hdiag0]
        ext ⟨x, p⟩ ⟨x', q'⟩
        simp only [cqOfVWBlocks_apply, Matrix.zero_apply]
        split_ifs
        · have hc0 : condVW (0 : Matrix (X × (QubitBasis q × BitSpace m))
              (X × (QubitBasis q × BitSpace m)) ℂ) x = 0 := by
            ext r s; simp [condVW_apply]
          rw [hc0]
          change (bp.step ⟨t, ht⟩ a b).toQuantumChannel.toLinearMap 0 p q' = 0
          rw [map_zero]; rfl
        · rfl
      change ((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
          (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a true β) +
           applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a false β)) = 0
      simp [hzero_AB, hmap0]
    · rw [truncTau_succ]
      have hev := evolveStepFamily_eq_sum_applyOnVW M (bp.step ⟨t, ht⟩) hτA_cq
      rw [hev]
      simp_rw [tauWithBadnessBlock_succ, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_add_distrib]
      have hlin : ∀ (Φ : QuantumChannel (QubitBasis q × BitSpace m))
          (f : Fin (T + 1) → Matrix (X × (QubitBasis q × BitSpace m))
            (X × (QubitBasis q × BitSpace m)) ℂ),
          (∀ β, IsClassicalOnXW (f β)) →
          ∑ β : Fin (T + 1), applyOnVW Φ (f β) = applyOnVW Φ (∑ β : Fin (T + 1), f β) := by
        intro Φ f hf
        have hdiag_each : ∀ β x1 x2 p1 q1, x1 ≠ x2 → f β (x1, p1) (x2, q1) = 0 :=
          fun β _ _ _ _ hne => (hf β).apply_eq_zero (Or.inl hne)
        have hdiag_sum : ∀ x1 x2 p1 q1, x1 ≠ x2 →
            (∑ β : Fin (T + 1), f β) (x1, p1) (x2, q1) = 0 := fun x1 x2 p1 q1 hne => by
          rw [Matrix.sum_apply]
          exact Finset.sum_eq_zero fun β _ => hdiag_each β x1 x2 p1 q1 hne
        rw [applyOnVW_eq_cqOfVWBlocks Φ hdiag_sum]
        simp_rw [applyOnVW_eq_cqOfVWBlocks Φ (hdiag_each _)]
        ext ⟨x, p⟩ ⟨x', q'⟩
        simp only [Matrix.sum_apply, cqOfVWBlocks_apply]
        by_cases hx : x = x'
        · subst hx
          simp only [ite_true]
          have hcond_sum : condVW (∑ β : Fin (T + 1), f β) x =
              ∑ β : Fin (T + 1), condVW (f β) x := by
            ext r s; simp [condVW_apply, Matrix.sum_apply]
          rw [hcond_sum]
          change _ = (Φ.toLinearMap (∑ β : Fin (T + 1), condVW (f β) x)) p q'
          rw [map_sum Φ.toLinearMap, Matrix.sum_apply]
          rfl
        · simp [hx]
      rw [hlin _ _ (fun β => (hAB_cq a true β).classicalXW),
        hlin _ _ (fun β => (hAB_cq a false β).classicalXW),
        hsum_AB a true, hsum_AB a false]

/-- **Lemma 5.4** (`lemma:badnessweight`, `main.tex:929-932`):
for every `0 ≤ β ≤ t ≤ T`, `⟨β | τ^{(t)}_B | β⟩ = Tr[τ^{(t)}_{XVW|β}] ≤ 2^{-k β} · C(t, β)`. -/
theorem lemma_badnessweight [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T)
    {M : A → X → ℝ} {k' ℓ' r' ℓ r : ℝ}
    (hM_sign : IsSignMatrix M)
    (hM : IsL2Extractor M k' ℓ' r')
    (hr7 : 7 ≤ r) (hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6) (hq : (q : ℝ) ≤ r - 7)
    (hℓ_eq : 5 * ℓ + 13 * r + 2 = ℓ')
    {P : X → ℝ} (hP_nn : ∀ x, 0 ≤ P x)
    (hP_l2 : vecL2Norm P ≤ 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2))
    (t : ℕ) (ht : t ≤ T) (β : Fin (T + 1)) :
    (tauWithBadnessBlock bp M ℓ r P t ht β).trace.re ≤
      (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) * (Nat.choose t β.val : ℝ) := by
  classical
  induction t generalizing β with
  | zero =>
    rw [tauWithBadnessBlock_zero]
    by_cases h0 : β.val = 0
    · simp only [h0, ite_true, Nat.cast_zero, mul_zero, Real.rpow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      exact (initialState_isCQSystem X q m).partialDensity.trace_le_one
    · simp only [h0, ite_false, trace_zero, Complex.zero_re]
      positivity
  | succ t ih =>
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    let τB := tauWithBadnessBlock bp M ℓ r P t ht'
    let τt := truncTau bp M ℓ r t ht'
    let τA : A → _ := fun a => truncTauA bp M ℓ r t ht' a
    obtain ⟨hB_cq, hB_zero, hB_sum⟩ := tauWithBadnessBlock_properties bp M ℓ r P t ht'
    have hτt : IsCQSystem τt := truncTau_isCQSystem bp M ℓ r t ht'
    have hτA_cq : ∀ a, IsCQSystem (τA a) := fun a => truncTauA_isCQSystem bp M ℓ r t ht' a
    have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have htr_eq : (tauWithBadnessBlock bp M ℓ r P (t + 1) ht β).trace.re =
        (Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∑ w : BitSpace m,
          badnessDistW τB w (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) *
            (condXV (τA a) w).trace.re := by
      rw [tauWithBadnessBlock_succ]
      have hreal : ((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
          (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a true β) +
           applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (tauWithBadnessBlockAB M P r τB (τA a) a false β)) =
          ((Fintype.card A : ℝ)⁻¹ : ℝ) • ∑ a : A,
            (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
                (tauWithBadnessBlockAB M P r τB (τA a) a true β) +
             applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
                (tauWithBadnessBlockAB M P r τB (τA a) a false β)) := by
        ext p q'; simp [Complex.real_smul]
      rw [hreal, trace_smul, trace_sum]
      simp_rw [trace_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum, Complex.add_re]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have htp : ∀ b, (applyOnVW (bp.step ⟨t, ht⟩ a b).toQuantumChannel
          (tauWithBadnessBlockAB M P r τB (τA a) a b β)).trace =
          (tauWithBadnessBlockAB M P r τB (τA a) a b β).trace := by
        intro b
        rw [trace_eq_sum_condVW,
          trace_eq_sum_condVW (tauWithBadnessBlockAB M P r τB (τA a) a b β)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [condVW_applyOnVW, (bp.step ⟨t, ht⟩ a b).toQuantumChannel.trace_eq]
      rw [htp true, htp false, ← Complex.add_re, ← trace_add, trace_eq_sum_condXV, Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      let β' := if IsBadEvent M (τA a) P r w a then unShiftBad T β else β
      have hcond : condXV (tauWithBadnessBlockAB M P r τB (τA a) a true β +
          tauWithBadnessBlockAB M P r τB (τA a) a false β) w =
          ((badnessDistW τB w β' : ℝ) : ℂ) • condXV (τA a) w := by
        apply Matrix.ext
        rintro ⟨x, v⟩ ⟨x', v'⟩
        simp only [condXV_apply, Matrix.add_apply, tauWithBadnessBlockAB, cqOfXVBlocks_apply,
          ite_true, tauABOf_apply, and_true, Matrix.smul_apply, smul_eq_mul, β']
        by_cases hx : x = x'
        · subst hx
          simp only [ite_true]
          cases signToBool (M a x) <;>
            simp [condV_apply, tauWithBadnessBlockA, cqOfXVBlocks_apply, condXV_apply]
        · simp only [hx, ite_false, add_zero]
          rw [(hτA_cq a).classicalXW.apply_eq_zero (Or.inl hx), mul_zero]
      rw [hcond, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [htr_eq]
    have hprod_eq : ∀ w β', badnessDistW τB w β' * (condXV τt w).trace.re =
        (condXV (τB β') w).trace.re := by
      intro w β'
      rw [badnessDistW_apply, hB_sum]
      by_cases hpos : 0 < (condXV τt w).trace.re
      · exact div_mul_cancel₀ _ hpos.ne'
      · have h0 : (condXV τt w).trace.re = 0 :=
          le_antisymm (not_lt.mp hpos)
            (Complex.nonneg_iff.mp
              (posSemidef_condXV hτt.partialDensity.posSemidef w).trace_nonneg).1
        have hsum_tr : ∑ β'' : Fin (T + 1), (condXV (τB β'') w).trace.re = 0 := by
          have h1 : (condXV (∑ β'' : Fin (T + 1), τB β'') w).trace.re =
              ∑ β'' : Fin (T + 1), (condXV (τB β'') w).trace.re := by
            simp only [Matrix.trace, diag_apply, Complex.re_sum, condXV_apply, Matrix.sum_apply]
            exact Finset.sum_comm
          rw [← h1, hB_sum, h0]
        have hβ'0 : (condXV (τB β') w).trace.re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun β'' _ =>
            (Complex.nonneg_iff.mp
              (posSemidef_condXV (hB_cq β'').partialDensity.posSemidef w).trace_nonneg).1).mp
            hsum_tr β' (Finset.mem_univ β')
        rw [h0, mul_zero, hβ'0]
    have hdist_nn : ∀ w β', 0 ≤ badnessDistW τB w β' := fun w β' => by
      rw [badnessDistW_apply, hB_sum]
      exact div_nonneg
        (Complex.nonneg_iff.mp
          (posSemidef_condXV (hB_cq β').partialDensity.posSemidef w).trace_nonneg).1
        (Complex.nonneg_iff.mp
          (posSemidef_condXV hτt.partialDensity.posSemidef w).trace_nonneg).1
    cases hβ : β.val with
    | zero =>
      have hβ0 : β = ⟨0, Nat.succ_pos T⟩ := Fin.ext hβ
      have hun0 : unShiftBad T β = ⟨T, Nat.lt_succ_self T⟩ := by rw [hβ0, unShiftBad_zero]
      have hT_zero : τB (unShiftBad T β) = 0 := by
        rw [hun0]; exact hB_zero _ (by simp; omega)
      have hdist_T : ∀ w, badnessDistW τB w (unShiftBad T β) = 0 := fun w => by
        rw [badnessDistW_apply, hT_zero]
        have hcz : condXV (0 : Matrix (X × (QubitBasis q × BitSpace m))
            (X × (QubitBasis q × BitSpace m)) ℂ) w = 0 := by
          ext p q'; simp [condXV_apply]
        simp [hcz]
      have hstep : ∀ a w,
          badnessDistW τB w (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) *
            (condXV (τA a) w).trace.re ≤ (condXV (τB β) w).trace.re := by
        intro a w
        by_cases hbad : IsBadEvent M (τA a) P r w a
        · simp only [hbad, ite_true, hdist_T w, zero_mul]
          exact (Complex.nonneg_iff.mp
            (posSemidef_condXV (hB_cq β).partialDensity.posSemidef w).trace_nonneg).1
        · simp only [hbad, ite_false]
          calc badnessDistW τB w β * (condXV (τA a) w).trace.re
              ≤ badnessDistW τB w β * (condXV τt w).trace.re :=
                mul_le_mul_of_nonneg_left (trace_condXV_truncTauA_le bp M ℓ r t ht' a w)
                  (hdist_nn w β)
            _ = (condXV (τB β) w).trace.re := hprod_eq w β
      calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∑ w : BitSpace m,
              badnessDistW τB w (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) *
                (condXV (τA a) w).trace.re
          ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _a : A, ∑ w : BitSpace m, (condXV (τB β) w).trace.re :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w _ => hstep a w)
              (inv_nonneg.mpr hcardA.le)
        _ = (τB β).trace.re := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcardA.ne', one_mul, ← Complex.re_sum, ← trace_eq_sum_condXV]
        _ ≤ (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) * (Nat.choose t β.val : ℝ) := ih ht' β
        _ = (2 : ℝ) ^ (-(k' - 1) * ((0 : ℕ) : ℝ)) * (Nat.choose (t + 1) 0 : ℝ) := by
            simp [hβ]
    | succ k =>
      let βpred : Fin (T + 1) := ⟨k, by omega⟩
      have hun_eq : unShiftBad T β = βpred := by
        have h1 : β = ⟨k + 1, by omega⟩ := Fin.ext hβ
        rw [h1, unShiftBad_succ]
      have hbad_prob : ∀ w : BitSpace m,
          ((Finset.univ.filter fun a : A => IsBadEvent M (τA a) P r w a).card : ℝ) /
            (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ (-(k' - 1)) := by
        intro w
        have hVcard : Fintype.card (QubitBasis q) ≤ 2 ^ q := by rw [card_qubitBasis]
        have hlem := lemma_badness hM_sign hM hVcard hr7 hqr hq hℓ_eq hτt hP_nn hP_l2 w
        simpa only [τA, truncTauA_eq, truncTauInf_eq, truncTauCirc_eq, truncTauStar_eq] using hlem
      have hstep : ∀ w : BitSpace m,
          (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
              badnessDistW τB w (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) *
                (condXV (τA a) w).trace.re ≤
            (condXV (τB β) w).trace.re +
              (2 : ℝ) ^ (-(k' - 1)) * (condXV (τB βpred) w).trace.re := by
        intro w
        let Sw := Finset.univ.filter fun a : A => IsBadEvent M (τA a) P r w a
        have ha_le : ∀ a : A,
            badnessDistW τB w (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) *
                (condXV (τA a) w).trace.re ≤
              (condXV (τB β) w).trace.re +
                if a ∈ Sw then (condXV (τB βpred) w).trace.re else 0 := by
          intro a
          have hnn1 : 0 ≤ (condXV (τB β) w).trace.re :=
            (Complex.nonneg_iff.mp
              (posSemidef_condXV (hB_cq β).partialDensity.posSemidef w).trace_nonneg).1
          by_cases hbad : IsBadEvent M (τA a) P r w a
          · have ha_mem : a ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hbad⟩
            simp only [hbad, ite_true, ha_mem, hun_eq]
            have h1 : badnessDistW τB w βpred * (condXV (τA a) w).trace.re ≤
                (condXV (τB βpred) w).trace.re :=
              (mul_le_mul_of_nonneg_left (trace_condXV_truncTauA_le bp M ℓ r t ht' a w)
                (hdist_nn w βpred)).trans_eq (hprod_eq w βpred)
            linarith
          · have ha_nmem : a ∉ Sw := by simp [Sw, hbad]
            simp only [hbad, ite_false, ha_nmem, add_zero]
            exact (mul_le_mul_of_nonneg_left (trace_condXV_truncTauA_le bp M ℓ r t ht' a w)
              (hdist_nn w β)).trans_eq (hprod_eq w β)
        calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
                badnessDistW τB w (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) *
                  (condXV (τA a) w).trace.re
            ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
                ((condXV (τB β) w).trace.re +
                  if a ∈ Sw then (condXV (τB βpred) w).trace.re else 0) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha_le a)
                (inv_nonneg.mpr hcardA.le)
          _ = (condXV (τB β) w).trace.re +
                ((Sw.card : ℝ) / (Fintype.card A : ℝ)) * (condXV (τB βpred) w).trace.re := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_add,
                ← mul_assoc, inv_mul_cancel₀ hcardA.ne', one_mul, div_eq_inv_mul]
              ring
          _ ≤ (condXV (τB β) w).trace.re +
                (2 : ℝ) ^ (-(k' - 1)) * (condXV (τB βpred) w).trace.re := by
              refine add_le_add_right (mul_le_mul_of_nonneg_right (hbad_prob w) ?_) _
              exact (Complex.nonneg_iff.mp
                (posSemidef_condXV (hB_cq βpred).partialDensity.posSemidef w).trace_nonneg).1
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ w : BitSpace m, (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
              badnessDistW τB w (if IsBadEvent M (τA a) P r w a then unShiftBad T β else β) *
                (condXV (τA a) w).trace.re
          ≤ ∑ w : BitSpace m, ((condXV (τB β) w).trace.re +
              (2 : ℝ) ^ (-(k' - 1)) * (condXV (τB βpred) w).trace.re) :=
            Finset.sum_le_sum fun w _ => hstep w
        _ = (τB β).trace.re + (2 : ℝ) ^ (-(k' - 1)) * (τB βpred).trace.re := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Complex.re_sum,
              ← trace_eq_sum_condXV, ← trace_eq_sum_condXV]
        _ ≤ (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) * (Nat.choose t β.val : ℝ) +
              (2 : ℝ) ^ (-(k' - 1)) *
                ((2 : ℝ) ^ (-(k' - 1) * (βpred.val : ℝ)) * (Nat.choose t βpred.val : ℝ)) :=
            add_le_add (ih ht' β) (mul_le_mul_of_nonneg_left (ih ht' βpred) (by positivity))
        _ = (2 : ℝ) ^ (-(k' - 1) * ((k + 1 : ℕ) : ℝ)) * (Nat.choose (t + 1) (k + 1) : ℝ) := by
            have hpow : (2 : ℝ) ^ (-(k' - 1)) * (2 : ℝ) ^ (-(k' - 1) * (βpred.val : ℝ)) =
                (2 : ℝ) ^ (-(k' - 1) * ((k + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1
              simp only [βpred, Nat.cast_add, Nat.cast_one]; ring
            have hch : (Nat.choose (t + 1) (k + 1) : ℝ) =
                (Nat.choose t β.val : ℝ) + (Nat.choose t βpred.val : ℝ) := by
              simp only [βpred, hβ, Nat.choose_succ_succ, Nat.cast_add]; ring
            rw [← mul_assoc, hpow, hch, hβ]; ring

end ClassicalBadnessRegister

end Papers.arxiv_2303_00209
