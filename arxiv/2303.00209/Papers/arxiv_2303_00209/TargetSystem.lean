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
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Section 5.1: Evolution Decomposition, `L₂` Bound, and Target-Weighted System `σ`

This module formalizes the first part of Section 5 (`main.tex:698-750`):

* **Evolution decomposition (`eq:evolution`, `main.tex:701-704`)**:
  `evolveStepFamily_eq_sum_applyOnVW`.
* **Sample-conditioned trace bounds & Lemma 5.1 (`main.tex:709-711`)**:
  `trace_condXOfVec_tauABOf_bounds`, `vecL2Norm_inducedDist_sum_le`, `lemma_tau_l2_bound`.
* **Target-weighted operators `sigmaBipOfTau`, `sigmaOfTau` (`main.tex:730-741`)**, diagonal
  pinching `sum_norm_diag_le_traceNorm`, and the badness event `IsBadEvent` (`eq:badness`,
  `main.tex:744-749`).
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Evolution Decomposition and Lemma 5.1 (`L₂` Bound) -/

section Section5L2

variable {X A V W : Type*}

/-- Equation `(eq:evolution)` (`main.tex:701-704`): `evolveStepFamily` splits into `+1` (`true`)
and `-1` (`false`) branches applied to `tauABOf`. -/
theorem evolveStepFamily_eq_sum_applyOnVW [Fintype X] [DecidableEq X] [Fintype A]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) (Φ : A → Bool → HybridChannel V W)
    {ρa : A → Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρa : ∀ a, IsCQSystem (ρa a)) :
    evolveStepFamily M Φ ρa =
      ((Fintype.card A : ℂ)⁻¹) •
        ∑ a : A,
          (applyOnVW (Φ a true).toQuantumChannel (tauABOf M (ρa a) a true) +
           applyOnVW (Φ a false).toQuantumChannel (tauABOf M (ρa a) a false)) := by
  apply Matrix.ext
  rintro ⟨x, p⟩ ⟨x', q⟩
  rw [evolveStepFamily_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hAB_t : IsCQSystem (tauABOf M (ρa a) a true) := tauABOf_isCQSystem M (hρa a) a true
  have hAB_f : IsCQSystem (tauABOf M (ρa a) a false) := tauABOf_isCQSystem M (hρa a) a false
  have hdiag_t : ∀ x1 x2 (p1 q1 : V × W), x1 ≠ x2 →
      tauABOf M (ρa a) a true (x1, p1) (x2, q1) = 0 :=
    fun _ _ _ _ hne => hAB_t.classicalXW.apply_eq_zero (Or.inl hne)
  have hdiag_f : ∀ x1 x2 (p1 q1 : V × W), x1 ≠ x2 →
      tauABOf M (ρa a) a false (x1, p1) (x2, q1) = 0 :=
    fun _ _ _ _ hne => hAB_f.classicalXW.apply_eq_zero (Or.inl hne)
  rw [Matrix.add_apply,
    applyOnVW_eq_cqOfVWBlocks (Φ a true).toQuantumChannel hdiag_t,
    applyOnVW_eq_cqOfVWBlocks (Φ a false).toQuantumChannel hdiag_f,
    cqOfVWBlocks_apply, cqOfVWBlocks_apply, cqOfVWBlocks_apply]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true]
    have hsplit : ∀ b : Bool,
        condVW (tauABOf M (ρa a) a b) x =
          if signToBool (M a x) = b then condVW (ρa a) x else 0 := by
      intro b
      apply Matrix.ext
      rintro ⟨v1, w1⟩ ⟨v2, w2⟩
      rw [condVW_apply, tauABOf_apply]
      by_cases hw : w1 = w2
      · subst hw
        simp only [and_self, ite_true]
        split_ifs with h
        · rw [condV_apply, condVW_apply]
        · simp
      · simp only [hw, and_false, ite_false]
        split_ifs
        · rw [condVW_apply]; exact ((hρa a).classicalXW.apply_eq_zero (Or.inr hw)).symm
        · rfl
    rw [hsplit true, hsplit false]
    have hmap0 : ∀ b, (Φ a b).toQuantumChannel 0 = 0 := fun b =>
      map_zero (Φ a b).toQuantumChannel.toLinearMap
    cases hsb : signToBool (M a x)
    · simp only [Bool.false_eq_true, ite_false, ite_true, hmap0 true, Matrix.zero_apply, zero_add]
    · simp only [Bool.true_eq_false, ite_true, ite_false, hmap0 false, Matrix.zero_apply, add_zero]
  · simp [hx]

/-- Diagonal entries of `condXOfVec (tauABOf M τA a b) v w`. -/
theorem condXOfVec_tauABOf_diag [DecidableEq X] [Fintype V] [DecidableEq W]
    (M : A → X → ℝ) (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ) (a : A) (b : Bool)
    (v : EuclideanSpace ℂ V) (w : W) (x : X) :
    condXOfVec (tauABOf M τA a b) v w x x =
      if signToBool (M a x) = b then condXOfVec τA v w x x else 0 := by
  simp only [condXOfVec_apply, tauABOf_apply, and_self, ite_true]
  split_ifs
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [condV_apply]
  · simp

/-- Trace of `tauABOf` conditioned on `(v, w)` under `G_a` (`main.tex:884-885`). -/
theorem trace_condXOfVec_tauABOf_bounds [Fintype X] [DecidableEq X] [Fintype V]
    [Fintype W] [DecidableEq W]
    {M : A → X → ℝ} (hM : IsSignMatrix M)
    {τA : Matrix (X × (V × W)) (X × (V × W)) ℂ} (_hτ : IsCQSystem τA)
    {r : ℝ} (a : A) (b : Bool) (v : EuclideanSpace ℂ V) (w : W)
    (hpos : 0 < (condXOfVec τA v w).trace.re)
    (hGa : propGa M τA r a v w) :
    ((1 - (2 : ℝ) ^ (-r)) / 2) * (condXOfVec τA v w).trace.re ≤
      (condXOfVec (tauABOf M τA a b) v w).trace.re ∧
    (condXOfVec (tauABOf M τA a b) v w).trace.re ≤
      ((1 + (2 : ℝ) ^ (-r)) / 2) * (condXOfVec τA v w).trace.re := by
  have hsum1 : ∑ x : X, inducedDist τA v w x = 1 := by
    simp only [inducedDist_apply, ← Finset.sum_div]
    have htr : ∑ x : X, (condXOfVec τA v w x x).re = (condXOfVec τA v w).trace.re := by
      simp [Matrix.trace, diag_apply, Complex.re_sum]
    rw [htr, div_self hpos.ne']
  have hsub : ∀ x : X,
      (if signToBool (M a x) = b then (1 : ℝ) else 0) =
        (1 + (if b then (1 : ℝ) else -1) * M a x) / 2 := by
    intro x
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hM.abs_eq_one a x) with h1 | hm1
    · cases b <;> simp [h1, signToBool_one]
    · cases b <;> simp [hm1, signToBool_neg_one]
  have hfrac : (condXOfVec (tauABOf M τA a b) v w).trace.re / (condXOfVec τA v w).trace.re =
      (1 + (if b then (1 : ℝ) else -1) * realInner (M a) (inducedDist τA v w)) / 2 := by
    have hnum : (condXOfVec (tauABOf M τA a b) v w).trace.re =
        ∑ x : X, (if signToBool (M a x) = b then (1 : ℝ) else 0) *
          (condXOfVec τA v w x x).re := by
      simp only [Matrix.trace, diag_apply, Complex.re_sum, condXOfVec_tauABOf_diag]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hnum, Finset.sum_div]
    calc ∑ x : X, (if signToBool (M a x) = b then (1 : ℝ) else 0) * (condXOfVec τA v w x x).re /
            (condXOfVec τA v w).trace.re
        = ∑ x : X, (if signToBool (M a x) = b then (1 : ℝ) else 0) * inducedDist τA v w x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [inducedDist_apply, mul_div_assoc]
      _ = ∑ x : X, ((1 + (if b then (1 : ℝ) else -1) * M a x) / 2) * inducedDist τA v w x := by
          refine Finset.sum_congr rfl fun x _ => by rw [hsub x]
      _ = (∑ x : X, inducedDist τA v w x +
            (if b then (1 : ℝ) else -1) * ∑ x : X, M a x * inducedDist τA v w x) / 2 := by
          rw [add_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (1 + (if b then (1 : ℝ) else -1) * realInner (M a) (inducedDist τA v w)) / 2 := by
          rw [hsum1, realInner_eq_sum]
  have habs : |realInner (M a) (inducedDist τA v w)| ≤ (2 : ℝ) ^ (-r) := by
    rw [← propGa_iff]; exact hGa
  have hpm : |(if b then (1 : ℝ) else -1) * realInner (M a) (inducedDist τA v w)| ≤
      (2 : ℝ) ^ (-r) := by
    rw [abs_mul]
    have h1 : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> norm_num
    rw [h1, one_mul]; exact habs
  have hlo : (1 - (2 : ℝ) ^ (-r)) / 2 ≤
      (condXOfVec (tauABOf M τA a b) v w).trace.re / (condXOfVec τA v w).trace.re := by
    rw [hfrac]; linarith [(abs_le.mp hpm).1]
  have hhi : (condXOfVec (tauABOf M τA a b) v w).trace.re / (condXOfVec τA v w).trace.re ≤
      (1 + (2 : ℝ) ^ (-r)) / 2 := by
    rw [hfrac]; linarith [(abs_le.mp hpm).2]
  constructor
  · exact (le_div_iff₀ hpos).mp hlo
  · exact (div_le_iff₀ hpos).mp hhi

/-- Convexity of `vecL2Norm (inducedDist (∑ i, c_i • ρ_i) v w)` over a nonnegatively weighted sum
of PSD systems. -/
theorem vecL2Norm_inducedDist_sum_le {ι : Type*} [Fintype X] [Fintype V]
    (s : Finset ι) (c : ι → ℝ) (ρ : ι → Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hρ : ∀ i ∈ s, (ρ i).PosSemidef)
    (v : EuclideanSpace ℂ V) (w : W) {B : ℝ} (_hB : 0 ≤ B)
    (hpos : 0 < (condXOfVec (∑ i ∈ s, (c i : ℂ) • ρ i) v w).trace.re)
    (hbound : ∀ i ∈ s, 0 < (condXOfVec (ρ i) v w).trace.re →
      vecL2Norm (inducedDist (ρ i) v w) ≤ B) :
    vecL2Norm (inducedDist (∑ i ∈ s, (c i : ℂ) • ρ i) v w) ≤ B := by
  classical
  let S : Matrix (X × (V × W)) (X × (V × W)) ℂ := ∑ i ∈ s, (c i : ℂ) • ρ i
  have hcond_sum : ∀ x : X,
      condXOfVec S v w x x = ∑ i ∈ s, (c i : ℂ) * condXOfVec (ρ i) v w x x := by
    intro x
    simp only [S, condXOfVec_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : V, ∑ j : V, ∑ k ∈ s,
            star (v.ofLp i) * ((c k : ℂ) * ρ k (x, i, w) (x, j, w)) * v.ofLp j
        = ∑ i : V, ∑ k ∈ s, ∑ j : V,
            star (v.ofLp i) * ((c k : ℂ) * ρ k (x, i, w) (x, j, w)) * v.ofLp j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ s, ∑ i : V, ∑ j : V,
            star (v.ofLp i) * ((c k : ℂ) * ρ k (x, i, w) (x, j, w)) * v.ofLp j :=
          Finset.sum_comm
      _ = ∑ k ∈ s, ∑ i : V, ∑ j : V,
            (c k : ℂ) * (star (v.ofLp i) * ρ k (x, i, w) (x, j, w) * v.ofLp j) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  have hre_sum : ∀ x : X,
      (condXOfVec S v w x x).re = ∑ i ∈ s, c i * (condXOfVec (ρ i) v w x x).re := by
    intro x
    rw [hcond_sum x, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr_sum : (condXOfVec S v w).trace.re =
      ∑ i ∈ s, c i * (condXOfVec (ρ i) v w).trace.re := by
    simp only [Matrix.trace, diag_apply, Complex.re_sum, hre_sum, Finset.mul_sum]
    exact Finset.sum_comm
  let s' := s.filter fun i => 0 < (condXOfVec (ρ i) v w).trace.re
  let α : ι → ℝ := fun i => c i * (condXOfVec (ρ i) v w).trace.re / (condXOfVec S v w).trace.re
  have htr_nn : ∀ i ∈ s, 0 ≤ (condXOfVec (ρ i) v w).trace.re := fun i hi => by
    simp only [Matrix.trace, diag_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun x _ => condXOfVec_diag_nonneg (hρ i hi) v w x
  have hdiag0 : ∀ i ∈ s, ¬ 0 < (condXOfVec (ρ i) v w).trace.re → ∀ x : X,
      (condXOfVec (ρ i) v w x x).re = 0 := by
    intro i hi hnp x
    have htr0 : (condXOfVec (ρ i) v w).trace.re = 0 := le_antisymm (not_lt.mp hnp) (htr_nn i hi)
    have hsum0 : ∑ y : X, (condXOfVec (ρ i) v w y y).re = 0 := by
      simpa only [Matrix.trace, diag_apply, Complex.re_sum] using htr0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      condXOfVec_diag_nonneg (hρ i hi) v w y).mp hsum0 x (Finset.mem_univ x)
  have hα_nn : ∀ i ∈ s', 0 ≤ α i := fun i hi => by
    have him := (Finset.mem_filter.mp hi).1
    exact div_nonneg (mul_nonneg (hc i him) (htr_nn i him)) hpos.le
  have hα_sum : ∑ i ∈ s', α i = 1 := by
    simp only [α, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hpos.ne', htr_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hp : 0 < (condXOfVec (ρ i) v w).trace.re
    · simp [hp]
    · have htr0 : (condXOfVec (ρ i) v w).trace.re = 0 := le_antisymm (not_lt.mp hp) (htr_nn i hi)
      simp [htr0]
  have hconv : inducedDist S v w = fun x => ∑ i ∈ s', α i * inducedDist (ρ i) v w x := by
    funext x
    rw [inducedDist_apply, hre_sum x, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hp : 0 < (condXOfVec (ρ i) v w).trace.re
    · simp only [hp, ite_true, α, inducedDist_apply]
      field_simp [hpos.ne', hp.ne']
    · simp only [hp, ite_false, hdiag0 i hi hp x, mul_zero, zero_div]
  rw [hconv]
  exact vecL2Norm_convex_le s' α (fun i => inducedDist (ρ i) v w) hα_nn hα_sum
    fun i hi => hbound i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2

/-- **Lemma 5.1** (`main.tex:709-711`): for every `0 ≤ t ≤ T`, unit `v`, and `w`,
`‖P^{τ^{(t)}}_{X|v,w}‖₂ ≤ 4 · 2^ℓ · 2^{-n/2}` (assuming `2 ≤ r`, `0 ≤ ℓ`, `IsSignMatrix M`). -/
theorem lemma_tau_l2_bound [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) {M : A → X → ℝ} (hM : IsSignMatrix M)
    {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 2 ≤ r)
    (t : ℕ) (ht : t ≤ T) (v : EuclideanSpace ℂ (QubitBasis q)) (_hv : ‖v‖ = 1) (w : BitSpace m)
    (hpos : 0 < (condXOfVec (truncTau bp M ℓ r t ht) v w).trace.re) :
    vecL2Norm (inducedDist (truncTau bp M ℓ r t ht) v w) ≤
      4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by
  classical
  cases t with
  | zero =>
    have hcardX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    set c0 : ℝ := (Fintype.card X : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹ * ((2 : ℝ) ^ m)⁻¹
    have hdiag : ∀ x : X, (condXOfVec (initialState X q m) v w x x).re = c0 * ‖v‖ ^ 2 := by
      intro x
      rw [condXOfVec_apply]
      have hterm : ∀ i j : QubitBasis q,
          star (v.ofLp i) * initialState X q m (x, i, w) (x, j, w) * v.ofLp j =
            if i = j then (c0 : ℂ) * ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro i j
        rw [initialState_apply]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          have hsq : star (v.ofLp i) * v.ofLp i = ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hc0 : (c0 : ℂ) =
              ((Fintype.card X : ℂ)⁻¹ * ((2 : ℂ) ^ q)⁻¹ * ((2 : ℂ) ^ m)⁻¹) := by
            simp [c0]
          rw [← hc0]
          calc star (v.ofLp i) * ((c0 : ℂ) * 1) * v.ofLp i
              = (c0 : ℂ) * (star (v.ofLp i) * v.ofLp i) := by ring
            _ = (c0 : ℂ) * ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
        · have hne : (x, i, w) ≠ (x, j, w) := fun h => hij (Prod.mk.inj (Prod.mk.inj h).2).1
          simp [hij, hne]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
        ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have htr : (condXOfVec (initialState X q m) v w).trace.re =
        (Fintype.card X : ℝ) * (c0 * ‖v‖ ^ 2) := by
      simp only [Matrix.trace, diag_apply, Complex.re_sum, hdiag, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    have hdist : inducedDist (truncTau bp M ℓ r 0 ht) v w = fun _ => (Fintype.card X : ℝ)⁻¹ := by
      funext x
      rw [truncTau_zero, inducedDist_apply, hdiag x, htr]
      have hpos' : 0 < (Fintype.card X : ℝ) * (c0 * ‖v‖ ^ 2) := by
        rw [truncTau_zero, htr] at hpos; exact hpos
      have hne2 : c0 * ‖v‖ ^ 2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpos'; exact lt_irrefl 0 hpos'
      have hc0_ne : c0 ≠ 0 := by positivity
      field_simp [hcardX.ne', hne2, hc0_ne]
    rw [hdist, vecL2Norm_eq_sqrt]
    have hsq : ∑ _x : X, ((Fintype.card X : ℝ)⁻¹) ^ 2 = (Fintype.card X : ℝ)⁻¹ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcardX.ne']
    rw [hsq]
    have hsqrt_eq : Real.sqrt (Fintype.card X : ℝ)⁻¹ =
        (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by
      have hsq2 : ((2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)) ^ 2 =
          (Fintype.card X : ℝ)⁻¹ := two_rpow_neg_half_logb_card_sq (X := X)
      rw [← hsq2, Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]
    have h1 : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ ℓ := by
      have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := Real.one_le_rpow (by norm_num) hℓ
      linarith
    calc (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)
        = 1 * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := (one_mul _).symm
      _ ≤ (4 * (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  | succ t =>
    set B : ℝ := 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)
    have hB : 0 ≤ B := by positivity
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    let τt := truncTau bp M ℓ r t ht'
    let τStar := truncTauStar bp M ℓ r t ht'
    let τCirc := truncTauCirc bp M ℓ r t ht'
    let τInf := truncTauInf bp M ℓ r t ht'
    let τA : A → _ := fun a => truncTauA bp M ℓ r t ht' a
    have hτt : IsCQSystem τt := truncTau_isCQSystem bp M ℓ r t ht'
    have hτA : ∀ a, IsCQSystem (τA a) := fun a => truncTauA_isCQSystem bp M ℓ r t ht' a
    have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-r) := by
      have h1 : (2 : ℝ) ^ (-r) ≤ 1 / 4 := by
        calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 4 := by norm_num
      linarith
    have h1mr_inv : (1 - (2 : ℝ) ^ (-r))⁻¹ ≤ 4 / 3 := by
      have h1 : (2 : ℝ) ^ (-r) ≤ 1 / 4 := by
        calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 4 := by norm_num
      rw [inv_le_comm₀ h1mr_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      linarith
    have hsplit_eq : truncTau bp M ℓ r (t + 1) ht =
        ∑ p : A × Bool, (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) •
          applyOnVW (bp.step ⟨t, ht⟩ p.1 p.2).toQuantumChannel
            (tauABOf M (τA p.1) p.1 p.2) := by
      rw [truncTau_succ]
      have h1 := evolveStepFamily_eq_sum_applyOnVW M (bp.step ⟨t, ht⟩) hτA
      rw [h1, Fintype.sum_prod_type, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [smul_add]
    rw [hsplit_eq] at hpos ⊢
    refine vecL2Norm_inducedDist_sum_le Finset.univ (fun _ => (Fintype.card A : ℝ)⁻¹)
      (fun p : A × Bool =>
        applyOnVW (bp.step ⟨t, ht⟩ p.1 p.2).toQuantumChannel (tauABOf M (τA p.1) p.1 p.2))
      (fun _ _ => inv_nonneg.mpr hcardA.le)
      (fun p _ => (applyOnVW_preserves_isCQSystem (bp.step ⟨t, ht⟩ p.1 p.2)
        (tauABOf_isCQSystem M (hτA p.1) p.1 p.2)).partialDensity.posSemidef)
      v w hB hpos fun ⟨a, b⟩ _ hpos_p => ?_
    have hAB_cq : IsCQSystem (tauABOf M (τA a) a b) := tauABOf_isCQSystem M (hτA a) a b
    obtain ⟨k, s, α, v', hα_nn, hα_sum, hv'_pos, hconv⟩ :=
      claim_chan hAB_cq (bp.step ⟨t, ht⟩ a b) v w hpos_p
    rw [hconv]
    refine vecL2Norm_convex_le s α (fun p => inducedDist (tauABOf M (τA a) a b) (v' p) p.1)
      hα_nn hα_sum fun p hp => ?_
    have hpos_ab : 0 < (condXOfVec (tauABOf M (τA a) a b) (v' p) p.1).trace.re :=
      (hv'_pos p hp).2
    have hdiag_le : ∀ x : X,
        (condXOfVec (tauABOf M (τA a) a b) (v' p) p.1 x x).re ≤
          (condXOfVec (τA a) (v' p) p.1 x x).re := by
      intro x
      rw [condXOfVec_tauABOf_diag]
      split_ifs
      · exact le_rfl
      · simp only [Complex.zero_re]
        exact condXOfVec_diag_nonneg (hτA a).partialDensity.posSemidef (v' p) p.1 x
    have hpos_a : 0 < (condXOfVec (τA a) (v' p) p.1).trace.re := by
      have hle : (condXOfVec (tauABOf M (τA a) a b) (v' p) p.1).trace.re ≤
          (condXOfVec (τA a) (v' p) p.1).trace.re := by
        simp only [Matrix.trace, diag_apply, Complex.re_sum]
        exact Finset.sum_le_sum fun x _ => hdiag_le x
      linarith
    have hτA_eq : τA a = truncateCQ τInf (propGa M τInf r a) := by
      simp only [τA, τInf, truncTauA_eq, tauAOf_eq]
    have hpred : (fun u w => |realInner (M a) (inducedDist τInf u w)| ≤ (2 : ℝ) ^ (-r)) =
        propGa M τInf r a := by
      funext u w; exact propext (propGa_iff M τInf r a u w).symm
    have hGa : propGa M (τA a) r a (v' p) p.1 := by
      rw [propGa_iff, hτA_eq, ← hpred]
      exact lemma_id_dist_of_distProp τInf
        (fun q' _ => |realInner (M a) q'| ≤ (2 : ℝ) ^ (-r)) (v' p) p.1
        (by rw [hpred, ← hτA_eq]; exact hpos_a)
    have htr_lo := (trace_condXOfVec_tauABOf_bounds hM (hτA a) a b (v' p) p.1 hpos_a hGa).1
    have hpt_le : ∀ x : X,
        inducedDist (tauABOf M (τA a) a b) (v' p) p.1 x ≤
          (2 * (1 - (2 : ℝ) ^ (-r))⁻¹) * inducedDist (τA a) (v' p) p.1 x := by
      intro x
      simp only [inducedDist_apply]
      calc (condXOfVec (tauABOf M (τA a) a b) (v' p) p.1 x x).re /
              (condXOfVec (tauABOf M (τA a) a b) (v' p) p.1).trace.re
          ≤ (condXOfVec (τA a) (v' p) p.1 x x).re /
              (condXOfVec (tauABOf M (τA a) a b) (v' p) p.1).trace.re :=
            div_le_div_of_nonneg_right (hdiag_le x) hpos_ab.le
        _ ≤ (condXOfVec (τA a) (v' p) p.1 x x).re /
              (((1 - (2 : ℝ) ^ (-r)) / 2) * (condXOfVec (τA a) (v' p) p.1).trace.re) :=
            div_le_div_of_nonneg_left
              (condXOfVec_diag_nonneg (hτA a).partialDensity.posSemidef (v' p) p.1 x)
              (mul_pos (div_pos h1mr_pos (by norm_num)) hpos_a) htr_lo
        _ = (2 * (1 - (2 : ℝ) ^ (-r))⁻¹) *
              ((condXOfVec (τA a) (v' p) p.1 x x).re /
                (condXOfVec (τA a) (v' p) p.1).trace.re) := by
            field_simp [h1mr_pos.ne', hpos_a.ne']
    have hl2_ab : vecL2Norm (inducedDist (tauABOf M (τA a) a b) (v' p) p.1) ≤
        (2 * (1 - (2 : ℝ) ^ (-r))⁻¹) * vecL2Norm (inducedDist (τA a) (v' p) p.1) := by
      have hc_pos : 0 < 2 * (1 - (2 : ℝ) ^ (-r))⁻¹ := by positivity
      rw [← abs_of_pos hc_pos, ← vecL2Norm_smul, vecL2Norm_eq_sqrt, vecL2Norm_eq_sqrt]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
      have hnn : 0 ≤ inducedDist (tauABOf M (τA a) a b) (v' p) p.1 x := by
        rw [inducedDist_apply]
        exact div_nonneg (condXOfVec_diag_nonneg hAB_cq.partialDensity.posSemidef _ _ x) hpos_ab.le
      exact pow_le_pow_left₀ hnn (hpt_le x) 2
    obtain ⟨v'', _, _, hpos_inf, _, hdist_a, _⟩ :=
      lemma_id_dist τInf (propGa M τInf r a) (v' p) p.1 (by rw [← hτA_eq]; exact hpos_a)
    have hl2_a : vecL2Norm (inducedDist (τA a) (v' p) p.1) ≤
        (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ ℓ *
          (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by
      rw [hτA_eq, hdist_a]
      have hinf_eq : τInf = tauInfOf (tauStarOf τt ℓ) (tauCircOf (tauStarOf τt ℓ) ℓ r) ℓ r := by
        simp only [τInf, τt, truncTauInf_eq, truncTauCirc_eq, truncTauStar_eq]
      rw [hinf_eq] at hpos_inf ⊢
      exact lemma_2norm hτt (by linarith : 1 ≤ r) v'' p.1 hpos_inf
    have hcoeff : (2 * (1 - (2 : ℝ) ^ (-r))⁻¹) * (1 - (2 : ℝ) ^ (-r))⁻¹ ≤ 4 := by
      have h1 : (1 - (2 : ℝ) ^ (-r))⁻¹ * (1 - (2 : ℝ) ^ (-r))⁻¹ ≤ (4 / 3) * (4 / 3) :=
        mul_le_mul h1mr_inv h1mr_inv (inv_nonneg.mpr h1mr_pos.le) (by norm_num)
      linarith
    calc vecL2Norm (inducedDist (tauABOf M (τA a) a b) (v' p) p.1)
        ≤ (2 * (1 - (2 : ℝ) ^ (-r))⁻¹) * vecL2Norm (inducedDist (τA a) (v' p) p.1) := hl2_ab
      _ ≤ (2 * (1 - (2 : ℝ) ^ (-r))⁻¹) *
            ((1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ ℓ *
              (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)) :=
          mul_le_mul_of_nonneg_left hl2_a (by positivity)
      _ = ((2 * (1 - (2 : ℝ) ^ (-r))⁻¹) * (1 - (2 : ℝ) ^ (-r))⁻¹) *
            ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)) := by ring
      _ ≤ 4 * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = B := by simp only [B]; ring

end Section5L2

/-! ### Target-Weighted System `σ`, Diagonal Pinching, and Badness Event -/

section TargetWeightedSystem

variable {X A V W : Type*}

/-- Target-weighted bipartite operator `σ_{XV} = (Diag √P ⊗ I_V) τ_{XV} (Diag √P ⊗ I_V)`,
which equals `τ_{XV} (Diag P ⊗ I_V)` whenever `τ` is classical on `X` and `P ≥ 0`. -/
noncomputable def sigmaBipOfTau (τ : Matrix (X × V) (X × V) ℂ) (P : X → ℝ) :
    Matrix (X × V) (X × V) ℂ :=
  fun p q => ((Real.sqrt (P p.1) * Real.sqrt (P q.1) : ℝ) : ℂ) * τ p q

theorem sigmaBipOfTau_apply (τ : Matrix (X × V) (X × V) ℂ) (P : X → ℝ) (p q : X × V) :
    sigmaBipOfTau τ P p q = ((Real.sqrt (P p.1) * Real.sqrt (P q.1) : ℝ) : ℂ) * τ p q := by rfl

/-- Target-weighted system `σ_{XVW} = (Diag √P ⊗ I_{VW}) τ_{XVW} (Diag √P ⊗ I_{VW})`,
which equals `τ_{XVW} (Diag P ⊗ I_{VW})` (`main.tex:730`) for any classical–quantum system `τ`
and nonnegative target distribution `P`. -/
noncomputable def sigmaOfTau (τ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (P : X → ℝ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  fun p q => ((Real.sqrt (P p.1) * Real.sqrt (P q.1) : ℝ) : ℂ) * τ p q

theorem sigmaOfTau_apply (τ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (P : X → ℝ)
    (p q : X × (V × W)) :
    sigmaOfTau τ P p q = ((Real.sqrt (P p.1) * Real.sqrt (P q.1) : ℝ) : ℂ) * τ p q := by rfl

theorem condXV_sigmaOfTau (τ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (P : X → ℝ) (w : W) :
    condXV (sigmaOfTau τ P) w = sigmaBipOfTau (condXV τ w) P := by
  ext p q
  simp only [condXV_apply, sigmaOfTau_apply, sigmaBipOfTau_apply]

theorem sigmaBipOfTau_posSemidef [Finite X] [Finite V]
    {τ : Matrix (X × V) (X × V) ℂ} (hτ : τ.PosSemidef) (P : X → ℝ) :
    (sigmaBipOfTau τ P).PosSemidef := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype V := Fintype.ofFinite V
  let D : Matrix (X × V) (X × V) ℂ := diagonal fun p => (Real.sqrt (P p.1) : ℂ)
  have heq : sigmaBipOfTau τ P = D * τ * Dᴴ := by
    ext p q
    simp only [sigmaBipOfTau_apply, D, Matrix.mul_apply, diagonal_apply, conjTranspose_apply,
      Complex.star_def]
    rw [Finset.sum_eq_single q]
    · simp only [ite_true, Complex.conj_ofReal]
      rw [Finset.sum_eq_single p]
      · simp only [ite_true, Complex.ofReal_mul]; ring
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ q) h
  rw [heq]
  exact hτ.mul_mul_conjTranspose_same D

theorem sigmaOfTau_eq_mul_diag {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ}
    (hτ : IsClassicalOnXW τ) {P : X → ℝ} (hP : ∀ x, 0 ≤ P x) (p q : X × (V × W)) :
    sigmaOfTau τ P p q = τ p q * (P q.1 : ℂ) := by
  rw [sigmaOfTau_apply]
  by_cases hx : p.1 = q.1
  · rw [hx, Real.mul_self_sqrt (hP q.1), mul_comm]
  · rw [hτ.apply_eq_zero (Or.inl hx), mul_zero, zero_mul]

theorem condXOfVecBip_sigmaBipOfTau_diag [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (v : EuclideanSpace ℂ V) (x : X) :
    condXOfVecBip (sigmaBipOfTau τ P) v x x = (P x : ℂ) * condXOfVecBip τ v x x := by
  simp only [condXOfVecBip_apply, sigmaBipOfTau_apply, Real.mul_self_sqrt (hP x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem trace_condXOfVecBip_sigmaBipOfTau [Fintype X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (v : EuclideanSpace ℂ V) (hpos : 0 < (condXOfVecBip τ v).trace.re) :
    (condXOfVecBip (sigmaBipOfTau τ P) v).trace.re =
      (condXOfVecBip τ v).trace.re * realInner (inducedDistBip τ v) P := by
  have htr_ne : (∑ x : X, (condXOfVecBip τ v x x).re) ≠ 0 := by
    simpa only [Matrix.trace, diag_apply, Complex.re_sum] using hpos.ne'
  simp only [Matrix.trace, diag_apply, Complex.re_sum, condXOfVecBip_sigmaBipOfTau_diag τ hP,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, realInner_eq_sum,
    inducedDistBip_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp [htr_ne]

theorem inducedDistBip_sigmaBipOfTau [Fintype X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (v : EuclideanSpace ℂ V) (hpos : 0 < (condXOfVecBip τ v).trace.re)
    (hip : 0 < realInner (inducedDistBip τ v) P) (x : X) :
    inducedDistBip (sigmaBipOfTau τ P) v x =
      inducedDistBip τ v x * P x / realInner (inducedDistBip τ v) P := by
  rw [inducedDistBip_apply, condXOfVecBip_sigmaBipOfTau_diag τ hP,
    trace_condXOfVecBip_sigmaBipOfTau τ hP v hpos, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, inducedDistBip_apply]
  field_simp [hpos.ne', hip.ne']

theorem vecL2Norm_inducedDistBip_sigmaBipOfTau_le [Fintype X] [Fintype V]
    {τ : Matrix (X × V) (X × V) ℂ} (hτ : τ.PosSemidef) {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (v : EuclideanSpace ℂ V) (hpos : 0 < (condXOfVecBip τ v).trace.re)
    (hip : 0 < realInner (inducedDistBip τ v) P) :
    vecL2Norm (inducedDistBip (sigmaBipOfTau τ P) v) ≤
      (realInner (inducedDistBip τ v) P)⁻¹ * lInfNorm (inducedDistBip τ v) * vecL2Norm P := by
  have hc_nn : 0 ≤ (realInner (inducedDistBip τ v) P)⁻¹ * lInfNorm (inducedDistBip τ v) :=
    mul_nonneg (inv_nonneg.mpr hip.le) (lInfNorm_nonneg _)
  rw [← abs_of_nonneg hc_nn, ← vecL2Norm_smul, vecL2Norm_eq_sqrt, vecL2Norm_eq_sqrt]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  rw [inducedDistBip_sigmaBipOfTau τ hP v hpos hip x]
  have hpx_nn : 0 ≤ inducedDistBip τ v x := by
    rw [inducedDistBip_apply]
    exact div_nonneg (condXOfVecBip_diag_nonneg hτ v x) hpos.le
  have hpx_le : inducedDistBip τ v x ≤ lInfNorm (inducedDistBip τ v) := by
    simpa [abs_of_nonneg hpx_nn] using abs_le_lInfNorm (inducedDistBip τ v) x
  have hle : inducedDistBip τ v x * P x / realInner (inducedDistBip τ v) P ≤
      ((realInner (inducedDistBip τ v) P)⁻¹ * lInfNorm (inducedDistBip τ v)) * P x := by
    rw [div_eq_inv_mul]
    calc (realInner (inducedDistBip τ v) P)⁻¹ * (inducedDistBip τ v x * P x)
        = ((realInner (inducedDistBip τ v) P)⁻¹ * inducedDistBip τ v x) * P x := by ring
      _ ≤ ((realInner (inducedDistBip τ v) P)⁻¹ * lInfNorm (inducedDistBip τ v)) * P x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpx_le (inv_nonneg.mpr hip.le)) (hP x)
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg hpx_nn (hP x)) hip.le) hle 2

/-- For any square matrix `Δ`, the `L₁`-norm of its diagonal is bounded by its trace norm
(via the pinching channel `Δ ↦ ∑_x E_{xx} Δ E_{xx}`). -/
theorem sum_norm_diag_le_traceNorm [Fintype X] [DecidableEq X] (Δ : Matrix X X ℂ) :
    ∑ x : X, ‖Δ x x‖ ≤ Δ.traceNorm := by
  let E : X → Matrix X X ℂ := fun x => Matrix.single x x (1 : ℂ)
  have hK : ∑ x : X, (E x)ᴴ * E x = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, E, conjTranspose_apply, Matrix.single,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hx]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ite_false]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : x = i
      · subst h1; simp [hij]
      · simp [h1]
  have hpinch : ∑ x : X, E x * Δ * (E x)ᴴ = diagonal (fun x => Δ x x) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, E, conjTranspose_apply, Matrix.single,
      diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hxk : x = k
        · subst hxk; simp [hx]
        · simp [hxk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ite_false]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : x = j
      · subst h1
        have hxi : x ≠ i := Ne.symm hij
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun l _ => ?_) _
        simp [hxi]
      · simp [h1]
  have hdiag_tn : (diagonal (fun x : X => Δ x x)).traceNorm = ∑ x : X, ‖Δ x x‖ := by
    let D := diagonal (fun x : X => Δ x x)
    let S := diagonal (fun x : X => (‖Δ x x‖ : ℂ))
    have hS_psd : S.PosSemidef := by
      rw [posSemidef_diagonal_iff]
      intro x
      exact Complex.zero_le_real.mpr (norm_nonneg _)
    have hroot : CFC.sqrt (Dᴴ * D) = S := by
      apply CFC.sqrt_unique _ hS_psd.nonneg
      simp only [S, D, diagonal_conjTranspose, diagonal_mul_diagonal]
      congr 1; funext x
      symm
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
    change (CFC.sqrt (Dᴴ * D)).trace.re = ∑ x : X, ‖Δ x x‖
    rw [hroot]
    simp [S, Matrix.trace, diag_apply, Complex.re_sum]
  calc ∑ x : X, ‖Δ x x‖
      = (diagonal (fun x => Δ x x)).traceNorm := hdiag_tn.symm
    _ = (∑ x : X, E x * Δ * (E x)ᴴ).traceNorm := by rw [hpinch]
    _ ≤ Δ.traceNorm := traceNorm_kraus_le Finset.univ E hK Δ

/-- Badness event `(w, a)` at stage `t` (`eq:badness`, `main.tex:744-749`):
there exists a unit `v` with positive trace in `τ^{(t,a)}` such that
`⟨P^{τ^{(t,a)}}_{X|v,w}, P⟩ ≥ (1/2) 2^{-n}` and `|⟨M_a, P^{σ^{(t,a)}}_{X|v,w}⟩| > 2^{-r}`. -/
def IsBadEvent [Fintype X] [Fintype V]
    (M : A → X → ℝ) (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (P : X → ℝ) (r : ℝ) (w : W) (a : A) : Prop :=
  ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ 0 < (condXOfVec τA v w).trace.re ∧
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) ≤
      realInner (inducedDist τA v w) P ∧
    (2 : ℝ) ^ (-r) < |realInner (M a) (inducedDist (sigmaOfTau τA P) v w)|

theorem isBadEvent_iff [Fintype X] [Fintype V]
    (M : A → X → ℝ) (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (P : X → ℝ) (r : ℝ) (w : W) (a : A) :
    IsBadEvent M τA P r w a ↔
      ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ 0 < (condXOfVec τA v w).trace.re ∧
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) ≤
          realInner (inducedDist τA v w) P ∧
        (2 : ℝ) ^ (-r) < |realInner (M a) (inducedDist (sigmaOfTau τA P) v w)| := by rfl

end TargetWeightedSystem

end Papers.arxiv_2303_00209
