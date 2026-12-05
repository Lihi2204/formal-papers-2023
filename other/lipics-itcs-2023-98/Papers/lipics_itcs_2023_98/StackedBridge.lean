module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_98.Defs
public import Papers.lipics_itcs_2023_98.Algorithm1
public import Papers.lipics_itcs_2023_98.AntiConcentration
public import Papers.lipics_itcs_2023_98.PolyTimeLLLSpec
public import Papers.lipics_itcs_2023_98.LatticeCoNPComplete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer-Scaled Stacked Lattice Bridge and Parameter Bounds

This module connects the concrete integer-scaled stacked lattice basis (`stackedIntBasisTable`,
`stackedIntBasisVec`) to Algorithm 1's Gram square-root lattice (`stackedLattice`), establishing:

* Polynomial-time computability of `stackedIntBasisTable` and `intCertRadius`.
* Exact `λ₁` scaling identity `λ₁(stackedIntBasisVec K (b - d)) = 2^{b - d} λ₁(stackedLattice)`.
* Master soundness and completeness theorems (`lll_stacked_sound`, `dual_stacked_sound`,
  `lll_stacked_complete`, `dual_stacked_complete`) bridging `theorem5_lll_gapSVP_int` and
  `dualBasisVerifierInt_complete` to `matrixDiscrepancy` and `badLatticeEvent`.
* Shared asymptotic parameter lemmas used across Theorems 1–4 in `MainTheorems.lean`.
-/

public section

namespace Papers.lipics_itcs_2023_98

open Filter MeasureTheory ProbabilityTheory Topology
open Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra Cslib.Algorithms.LatticeReduction
open scoped IntTable RatTable BigOperators RealInnerProductSpace

/-! ### Integer-Scaled Stacked Lattice Definitions and Poly-Time Bounds -/

/-- Entrywise `b`-bit floor-truncated integer matrix `K_{ij} = ⌊2^b A_{ij}⌋`. -/
noncomputable def truncIntMatrix (b : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => ⌊(2 : ℝ) ^ b * A i j⌋

/-- Entry evaluation of `truncIntMatrix`. -/
theorem truncIntMatrix_apply (b : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    truncIntMatrix b A i j = ⌊(2 : ℝ) ^ b * A i j⌋ := by
  rfl

/-- Runtime `IntTable` storing the `b`-bit truncated integer matrix `⌊2^b A⌋`. -/
noncomputable def truncIntTable (b : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : IntTable :=
  Cslib.RowTable.ofMatrix (truncIntMatrix b A)

/-- Formula for `truncIntTable`. -/
theorem truncIntTable_eq (b : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    truncIntTable b A = Cslib.RowTable.ofMatrix (truncIntMatrix b A) := by
  rfl

/-- Number of rows of `truncIntTable`. -/
@[simp]
theorem numRows_truncIntTable (b : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (truncIntTable b A).numRows = m := by
  rw [truncIntTable_eq, Cslib.RowTable.numRows_ofMatrix]

/-- Number of columns of `truncIntTable`. -/
@[simp]
theorem numCols_truncIntTable (b : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (truncIntTable b A).numCols = n := by
  rw [truncIntTable_eq, Cslib.RowTable.numCols_ofMatrix]

/-- Build the `n × (m + n)` integer stacked basis table from an `m × n` integer matrix table `A`
and binary shift `s`: row `j` has first `m` entries `A[i, j]` and last `n` entries `2^s • e_j`. -/
def stackedIntBasisTable (A : IntTable) (s : ℕ) : IntTable :=
  Cslib.RowTable.tabulate A.numCols (A.numRows + A.numCols) fun j c =>
    if c < A.numRows then A.entry c j
    else if c - A.numRows = j then ((2 ^ s : ℕ) : ℤ)
    else 0

/-- Vector-typed version of `stackedIntBasisTable` for a concrete `m × n` integer matrix `K`. -/
def stackedIntBasisVec {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℤ) (s : ℕ) :
    Vector (Vector ℤ (m + n)) n :=
  Vector.ofFn fun j => Vector.ofFn fun c =>
    if hc : (c : ℕ) < m then K ⟨c, hc⟩ j
    else if (c : ℕ) - m = j then ((2 ^ s : ℕ) : ℤ)
    else 0

/-- Integer-scaled GapSVP threshold `2^s · 2 (⌊√n⌋ + 1)` approximating `2^s · 2√n`. -/
def intCertRadius (n s : ℕ) : ℚ :=
  ((2 ^ s : ℕ) : ℚ) * ((2 * (Nat.sqrt n + 1) : ℕ) : ℚ)

/-- `stackedIntBasisTable` is computable in polynomial time (with `s` in unary). -/
@[fun_prop]
theorem stackedIntBasisTable_computableInPolyTime :
    ComputableInPolyTime (fun p : IntTable × ℕ => stackedIntBasisTable p.1 p.2)
      (encPair IntTable.enc encUnary) IntTable.enc := by
  unfold stackedIntBasisTable Cslib.RowTable.tabulate
  have hcell : ComputableInPolyTime
      (fun q : ((IntTable × ℕ) × ℕ) × ℕ =>
        if q.2 < q.1.1.1.numRows then q.1.1.1.entry q.2 q.1.2
        else if q.2 - q.1.1.1.numRows = q.1.2 then ((2 ^ q.1.1.2 : ℕ) : ℤ)
        else 0)
      (encPair (encPair (encPair IntTable.enc encUnary) encUnary) encUnary) encIntBin := by
    have hc1 : ComputableInPolyTime
        (fun q : ((IntTable × ℕ) × ℕ) × ℕ => decide (q.2 < q.1.1.1.numRows))
        (encPair (encPair (encPair IntTable.enc encUnary) encUnary) encUnary) encBool := by
      fun_prop
    have hent : ComputableInPolyTime
        (fun q : ((IntTable × ℕ) × ℕ) × ℕ => q.1.1.1.entry q.2 q.1.2)
        (encPair (encPair (encPair IntTable.enc encUnary) encUnary) encUnary) encIntBin := by
      unfold Cslib.RowTable.entry
      fun_prop
    have hc2 : ComputableInPolyTime
        (fun q : ((IntTable × ℕ) × ℕ) × ℕ => decide (q.2 - q.1.1.1.numRows = q.1.2))
        (encPair (encPair (encPair IntTable.enc encUnary) encUnary) encUnary) encBool := by
      fun_prop
    have hpow : ComputableInPolyTime
        (fun q : ((IntTable × ℕ) × ℕ) × ℕ => ((2 ^ q.1.1.2 : ℕ) : ℤ))
        (encPair (encPair (encPair IntTable.enc encUnary) encUnary) encUnary) encIntBin :=
      intBin_natCast.comp (binary_two_pow.comp (by fun_prop))
    exact (hc1.ite hent (hc2.ite hpow (const 0))).of_enc_eq fun _ => by simp
  have hrows : ComputableInPolyTime
      (fun p : IntTable × ℕ =>
        (List.range p.1.numCols).map fun j =>
          (List.range (p.1.numRows + p.1.numCols)).map fun c =>
            if c < p.1.numRows then p.1.entry c j
            else if c - p.1.numRows = j then ((2 ^ p.2 : ℕ) : ℤ)
            else 0)
      (encPair IntTable.enc encUnary) Cslib.encIntTable := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    exact mapWithInput (unary_range' (by fun_prop)) hcell
  have hres : ComputableInPolyTime
      (fun p : IntTable × ℕ =>
        Cslib.RowTable.mk p.1.numCols (p.1.numRows + p.1.numCols)
          ((List.range p.1.numCols).map fun j =>
            (List.range (p.1.numRows + p.1.numCols)).map fun c =>
              if c < p.1.numRows then p.1.entry c j
              else if c - p.1.numRows = j then ((2 ^ p.2 : ℕ) : ℤ)
              else 0))
      (encPair IntTable.enc encUnary) IntTable.enc := by fun_prop
  exact hres.of_enc_eq fun _ => rfl

/-- `intCertRadius` is computable in polynomial time when both `n` and `s` are encoded in unary. -/
@[fun_prop]
theorem intCertRadius_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => intCertRadius p.1 p.2)
      (encPair encUnary encUnary) encRat := by
  unfold intCertRadius
  have hpow : ComputableInPolyTime (fun p : ℕ × ℕ => ((2 ^ p.2 : ℕ) : ℚ))
      (encPair encUnary encUnary) encRat :=
    rat_natCast.comp (binary_two_pow.comp (snd _ _))
  have hsqrt : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.sqrt p.1)
      (encPair encUnary encUnary) encNat :=
    binary_sqrt.comp (unary_to_binary.comp (fst _ _))
  have hrad : ComputableInPolyTime (fun p : ℕ × ℕ => ((2 * (Nat.sqrt p.1 + 1) : ℕ) : ℚ))
      (encPair encUnary encUnary) encRat :=
    rat_natCast.comp (binary_mul' (const 2) (binary_add' hsqrt (const 1)))
  exact rat_mul' hpow hrad

/-- Entry evaluation for `stackedIntBasisVec`. -/
theorem stackedIntBasisVec_getElem {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℤ) (s : ℕ)
    {j c : ℕ} (hj : j < n) (hc : c < m + n) :
    (stackedIntBasisVec K s)[j][c] =
      if hcm : c < m then K ⟨c, hcm⟩ ⟨j, hj⟩
      else if c - m = j then ((2 ^ s : ℕ) : ℤ)
      else 0 := by
  simp [stackedIntBasisVec]

/-- `stackedIntBasisTable` on `Cslib.RowTable.ofMatrix K` agrees with `vecToIntTable`. -/
theorem stackedIntBasisTable_ofMatrix_eq {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℤ) (s : ℕ) :
    stackedIntBasisTable (Cslib.RowTable.ofMatrix K) s =
      vecToIntTable (stackedIntBasisVec K s) := by
  have hwf1 : (stackedIntBasisTable (Cslib.RowTable.ofMatrix K) s).WellFormed := by
    unfold stackedIntBasisTable
    exact Cslib.RowTable.wellFormed_tabulate _ _ _
  refine Cslib.RowTable.eq_of_wellFormed_of_entry_eq hwf1 (wellFormed_vecToIntTable _)
    (by simp [stackedIntBasisTable])
    (by simp [stackedIntBasisTable]) ?_
  intro j hj c hc
  simp only [stackedIntBasisTable, Cslib.RowTable.numRows_tabulate,
    Cslib.RowTable.numCols_tabulate, Cslib.RowTable.numRows_ofMatrix,
    Cslib.RowTable.numCols_ofMatrix] at hj hc
  have h1 : (stackedIntBasisTable (Cslib.RowTable.ofMatrix K) s).entry j c =
      if c < m then (Cslib.RowTable.ofMatrix K).entry c j
      else if c - m = j then ((2 ^ s : ℕ) : ℤ)
      else 0 := by
    unfold stackedIntBasisTable
    simpa using Cslib.RowTable.entry_tabulate_of_lt _ hj hc
  rw [h1, entry_vecToIntTable _ hj hc, stackedIntBasisVec_getElem K s hj hc]
  by_cases hcm : c < m
  · simp only [hcm, ↓reduceDIte, ↓reduceIte]
    exact Cslib.RowTable.entry_ofMatrix_of_lt K hcm hj
  · simp [hcm]

private lemma realRows_ofLp_apply {m n : ℕ} (B : Vector (Vector ℤ m) n) (i : Fin n) (c : Fin m) :
    (realRows B i).ofLp c = (B[i][c] : ℝ) := by
  rw [realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean]
  change (ratToEuclidean (fun col => (rows B i col : ℚ))) c = (B[i][c] : ℝ)
  rw [ratToEuclidean_apply, rows_apply, Rat.cast_intCast]

/-- The rows of `stackedIntBasisVec K s` are linearly independent over `ℝ` (the bottom `n × n`
block is `2^s • I_n`). -/
theorem linearIndependent_realRows_stackedIntBasisVec {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℤ) (s : ℕ) :
    LinearIndependent ℝ (realRows (stackedIntBasisVec K s)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (m + n)) => v.ofLp (Fin.natAdd m j)) hg
  rw [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply] at hcoord
  have hterm : ∀ i : Fin n,
      (g i • realRows (stackedIntBasisVec K s) i).ofLp (Fin.natAdd m j) =
        if i = j then g j * (2 : ℝ) ^ s else 0 := by
    intro i
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, realRows_ofLp_apply]
    have hval := stackedIntBasisVec_getElem K s i.isLt (Fin.natAdd m j).isLt
    change g i * (((stackedIntBasisVec K s)[i.val][m + j.val] : ℤ) : ℝ) = _
    rw [show (stackedIntBasisVec K s)[i.val][m + j.val] =
        if hcm : m + j.val < m then K ⟨m + j.val, hcm⟩ ⟨i.val, i.isLt⟩
        else if m + j.val - m = i.val then ((2 ^ s : ℕ) : ℤ) else 0 from hval]
    have hnot : ¬ m + j.val < m := by omega
    have hsub : m + j.val - m = j.val := by omega
    simp only [hnot, ↓reduceDIte, hsub]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [hij, hne]
  simp_rw [hterm] at hcoord
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
  have h2pos : (2 : ℝ) ^ s ≠ 0 := by positivity
  exact (mul_eq_zero.1 hcoord).resolve_right h2pos

/-- Exact norm identity between an integer combination of `realRows (stackedIntBasisVec K (b - d))`
and `2^{b - d} • stackedVecMap Ā (2^{-d}) z`. -/
theorem norm_sum_realRows_stackedIntBasisVec {m n b d : ℕ} (hdb : d ≤ b)
    (K : Matrix (Fin m) (Fin n) ℤ) (z : Fin n → ℤ) :
    ‖∑ j : Fin n, z j • realRows (stackedIntBasisVec K (b - d)) j‖ =
      (2 : ℝ) ^ (b - d) *
        ‖stackedVecMap (Matrix.of fun i j => (K i j : ℝ) / (2 : ℝ) ^ b)
          (1 / (2 : ℝ) ^ d) z‖ := by
  let Abar : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (K i j : ℝ) / (2 : ℝ) ^ b
  let δ : ℝ := 1 / (2 : ℝ) ^ d
  have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (b - d) * (2 : ℝ) ^ d = (2 : ℝ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hdb]
  have hsq : ‖∑ j : Fin n, z j • realRows (stackedIntBasisVec K (b - d)) j‖ ^ 2 =
      ((2 : ℝ) ^ (b - d) * ‖stackedVecMap Abar δ z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, ← mul_pow]
      congr 1
      have hlhs : (∑ j : Fin n, z j • realRows (stackedIntBasisVec K (b - d)) j).ofLp
          (Fin.castAdd n i) = ∑ j : Fin n, (z j : ℝ) * (K i j : ℝ) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [WithLp.ofLp_smul, Pi.smul_apply, zsmul_eq_mul, realRows_ofLp_apply]
        have hval := stackedIntBasisVec_getElem K (b - d) j.isLt (Fin.castAdd n i).isLt
        change (z j : ℝ) * (((stackedIntBasisVec K (b - d))[j.val][i.val] : ℤ) : ℝ) = _
        rw [show (stackedIntBasisVec K (b - d))[j.val][i.val] =
            if hcm : i.val < m then K ⟨i.val, hcm⟩ ⟨j.val, j.isLt⟩
            else if i.val - m = j.val then ((2 ^ (b - d) : ℕ) : ℤ) else 0 from hval]
        simp [i.isLt]
      have hrhs : (stackedVecMap Abar δ z).ofLp (Sum.inl i) =
          (2 : ℝ) ^ d * ∑ j : Fin n, ((K i j : ℝ) / (2 : ℝ) ^ b) * (z j : ℝ) := by
        rw [stackedVecMap_apply, stackedMatrix_mulVec_inl]
        simp only [δ, one_div, dotProduct, Abar, Matrix.of_apply, div_inv_eq_mul, mul_comm]
      rw [hlhs, hrhs, ← mul_assoc, hpow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [h2b]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, ← mul_pow]
      congr 1
      have hlhs : (∑ j : Fin n, z j • realRows (stackedIntBasisVec K (b - d)) j).ofLp
          (Fin.natAdd m j') = (2 : ℝ) ^ (b - d) * (z j' : ℝ) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        have hterm : ∀ j : Fin n,
            (z j • realRows (stackedIntBasisVec K (b - d)) j).ofLp (Fin.natAdd m j') =
              if j = j' then (z j' : ℝ) * (2 : ℝ) ^ (b - d) else 0 := by
          intro j
          rw [WithLp.ofLp_smul, Pi.smul_apply, zsmul_eq_mul, realRows_ofLp_apply]
          have hval := stackedIntBasisVec_getElem K (b - d) j.isLt (Fin.natAdd m j').isLt
          change (z j : ℝ) * (((stackedIntBasisVec K (b - d))[j.val][m + j'.val] : ℤ) : ℝ) = _
          rw [show (stackedIntBasisVec K (b - d))[j.val][m + j'.val] =
              if hcm : m + j'.val < m then K ⟨m + j'.val, hcm⟩ ⟨j.val, j.isLt⟩
              else if m + j'.val - m = j.val then ((2 ^ (b - d) : ℕ) : ℤ) else 0 from hval]
          have hnot : ¬ m + j'.val < m := by omega
          have hsub : m + j'.val - m = j'.val := by omega
          simp only [hnot, ↓reduceDIte, hsub]
          by_cases hjj : j = j'
          · subst hjj; simp
          · have hne : j'.val ≠ j.val := fun h => hjj (Fin.ext h.symm)
            simp [hjj, hne]
        simp_rw [hterm]
        simp [mul_comm]
      have hrhs : (stackedVecMap Abar δ z).ofLp (Sum.inr j') = (z j' : ℝ) := by
        rw [stackedVecMap_apply]
        exact stackedMatrix_mulVec_inr Abar δ _ j'
      rw [hlhs, hrhs]
  have h1 : 0 ≤ ‖∑ j : Fin n, z j • realRows (stackedIntBasisVec K (b - d)) j‖ := norm_nonneg _
  have h2 : 0 ≤ (2 : ℝ) ^ (b - d) * ‖stackedVecMap Abar δ z‖ := by positivity
  exact (sq_eq_sq₀ h1 h2).1 hsq

/-- Exact scaling of first minimum between `stackedIntBasisVec` and `stackedLattice`. -/
theorem minimum_stackedIntBasisVec_eq {m n b d : ℕ} (hn : 0 < n) (hdb : d ≤ b)
    (K : Matrix (Fin m) (Fin n) ℤ) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (realRows (stackedIntBasisVec K (b - d))))) =
      (2 : ℝ) ^ (b - d) *
        ZLattice.minimum (stackedLattice (Matrix.of fun i j => (K i j : ℝ) / (2 : ℝ) ^ b)
          (1 / (2 : ℝ) ^ d)) := by
  let B := stackedIntBasisVec K (b - d)
  let Abar : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (K i j : ℝ) / (2 : ℝ) ^ b
  let δ : ℝ := 1 / (2 : ℝ) ^ d
  let L1 := Submodule.span ℤ (Set.range (realRows B))
  let L2 := stackedLattice Abar δ
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (b - d) := by positivity
  have hli := linearIndependent_realRows_stackedIntBasisVec K (b - d)
  have hL1_ne : L1 ≠ ⊥ := by
    intro hbot
    have hb0 : realRows B ⟨0, hn⟩ ∈ L1 := Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact hli.ne_zero ⟨0, hn⟩ hb0
  have hL2_ne : L2 ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    let z : Fin n → ℤ := fun _ => 1
    have hz0 : z ≠ 0 := fun h => by
      have := congrArg (fun f => f ⟨0, hn⟩) h; simp [z] at this
    exact ⟨stackedVecMap Abar δ z, (mem_stackedLattice_iff Abar δ).2 ⟨z, rfl⟩, fun h0 =>
      hz0 (stackedVecMap_injective Abar δ (by simpa using h0))⟩
  have hspan_mem : ∀ z : Fin n → ℤ, (∑ j : Fin n, z j • realRows B j) ∈ L1 := fun z =>
    Submodule.sum_mem L1 fun j _ => Submodule.smul_mem L1 (z j) (Submodule.subset_span ⟨j, rfl⟩)
  apply le_antisymm
  · have hdiv : ZLattice.minimum L1 / (2 : ℝ) ^ (b - d) ≤ ZLattice.minimum L2 := by
      rw [ZLattice.le_minimum_iff hL2_ne]
      intro v hv hv0
      obtain ⟨z, rfl⟩ := (mem_stackedLattice_iff Abar δ).1 hv
      rw [div_le_iff₀ h2pos]
      have hnorm := norm_sum_realRows_stackedIntBasisVec hdb K z
      have hne : ∑ j : Fin n, z j • realRows B j ≠ 0 := by
        intro h0
        have hsq0 : ‖∑ j : Fin n, z j • realRows B j‖ = 0 := by simp [h0]
        rw [hnorm] at hsq0
        have : ‖stackedVecMap Abar δ z‖ = 0 := (mul_eq_zero.1 hsq0).resolve_left h2pos.ne'
        exact hv0 (norm_eq_zero.1 this)
      have hle := ZLattice.minimum_le_norm (hspan_mem z) hne
      rw [hnorm] at hle
      linarith
    exact ((div_le_iff₀ h2pos).1 hdiv).trans_eq (mul_comm _ _)
  · rw [ZLattice.le_minimum_iff hL1_ne]
    intro y hy hy0
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    have hnorm := norm_sum_realRows_stackedIntBasisVec hdb K z
    have hne : stackedVecMap Abar δ z ≠ 0 := by
      intro h0
      have hsq0 : ‖∑ j : Fin n, z j • realRows B j‖ = 0 := by rw [hnorm, h0, norm_zero, mul_zero]
      exact hy0 (norm_eq_zero.1 hsq0)
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left
      (ZLattice.minimum_le_norm ((mem_stackedLattice_iff Abar δ).2 ⟨z, rfl⟩) hne) h2pos.le

/-! ### Master Soundness and Completeness Lemmas on `stackedIntBasisVec` -/

private lemma two_sqrt_le_two_natSqrt_add_one (n : ℕ) :
    2 * Real.sqrt n ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by
  have hlt : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' n
  have hsq : Real.sqrt n ≤ (Nat.sqrt n + 1 : ℕ) :=
    Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, hlt.le⟩
  push_cast at hsq
  linarith

private lemma two_natSqrt_add_one_le_four_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ((2 * (Nat.sqrt n + 1) : ℕ) : ℝ) ≤ 4 * Real.sqrt n := by
  have hle : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sqrt_le' n
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
    norm_num
    exact_mod_cast hn
  push_cast
  linarith

/-- Lower bound on `λ₁(stackedLattice A δ)` when `A` has no nonzero short integer vector. -/
private lemma lt_minimum_stackedLattice_of_no_short_int {m n : ℕ} (hn : 0 < n) (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hdisj : ∀ z : Fin n → ℤ, z ≠ 0 →
      (∃ i : Fin m, 2 * α * Real.sqrt n * δ < |dotProduct (A i) (fun j => (z j : ℝ))|) ∨
        (∃ j : Fin n, 2 * α * Real.sqrt n < |(z j : ℝ)|)) :
    2 * α * Real.sqrt n < ZLattice.minimum (stackedLattice A δ) := by
  by_contra hle
  push Not at hle
  have hT := isApproxJohnTransform_gramSqrtTransform hmn A hδ
  have h2pos : (0 : ℝ) < 2 * Real.sqrt n := by positivity
  have hO : IsGapSVPOracle α (scaledLattice (gramSqrtTransform A δ)) 1 true :=
    { of_le := fun _ => rfl
      of_gt := fun hgt => by
        rw [minimum_scaledLattice hn, minimum_transformedLattice_gramSqrt_eq, mul_one, one_div,
          lt_inv_mul_iff₀ h2pos] at hgt
        linarith }
  have heq := certifyAlg1_eq_delta_of_no_short_int hn A hα (gramSqrtTransform A δ) hT hO hdisj
  rw [certifyAlg1_true] at heq
  linarith

/-- Upper bound on `λ₁(stackedLattice A δ)` whenever `disc(A) ≤ δ`. -/
private lemma minimum_stackedLattice_le_of_disc_le {m n : ℕ} (hn : 0 < n) (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ} (hδ : 0 < δ) (hdisc : matrixDiscrepancy A ≤ δ) :
    ZLattice.minimum (stackedLattice A δ) ≤ 2 * Real.sqrt n := by
  by_contra hgt
  push Not at hgt
  have hT := isApproxJohnTransform_gramSqrtTransform hmn A hδ
  have h2pos : (0 : ℝ) < 2 * Real.sqrt n := by positivity
  have hO : IsGapSVPOracle 1 (scaledLattice (gramSqrtTransform A δ)) 1 false :=
    { of_le := fun hle => by
        rw [minimum_scaledLattice hn, minimum_transformedLattice_gramSqrt_eq, one_div,
          inv_mul_le_iff₀ h2pos] at hle
        linarith
      of_gt := fun _ => rfl }
  have hdisc_gt := disc_gt_of_certifyAlg1_eq_delta hn A (gramSqrtTransform A δ) hT hO rfl
  linarith

/-- Master soundness lemma for the LLL GapSVP decider on `stackedIntBasisVec`. -/
theorem lll_stacked_sound {m n b d : ℕ} (hn : 0 < n) (hmn : m ≤ n) (hdb : d ≤ b)
    (K : Matrix (Fin m) (Fin n) ℤ)
    (hfalse : lllGapSVPIntDecider (vecToIntTable (stackedIntBasisVec K (b - d)),
      intCertRadius n (b - d)) = false) :
    1 / (2 : ℝ) ^ d < matrixDiscrepancy (Matrix.of fun i j => (K i j : ℝ) / (2 : ℝ) ^ b) := by
  by_contra hle
  push Not at hle
  have hδ : (0 : ℝ) < 1 / (2 : ℝ) ^ d := by positivity
  have hmin1 := minimum_stackedLattice_le_of_disc_le hn hmn _ hδ hle
  have hmin2 : ZLattice.minimum
      (Submodule.span ℤ (Set.range (realRows (stackedIntBasisVec K (b - d))))) ≤
      (intCertRadius n (b - d) : ℝ) := by
    rw [minimum_stackedIntBasisVec_eq hn hdb K]
    simp only [intCertRadius]
    push_cast
    exact mul_le_mul_of_nonneg_left (hmin1.trans (two_sqrt_le_two_natSqrt_add_one n))
      (pow_nonneg (by norm_num) _)
  have htrue := (theorem5_lll_gapSVP_int hn (stackedIntBasisVec K (b - d))
    (linearIndependent_realRows_stackedIntBasisVec K (b - d))
    (intCertRadius n (b - d)) (by unfold intCertRadius; positivity)).1 hmin2
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

/-- Master soundness lemma for the `coNP` dual-basis verifier on `stackedIntBasisVec`. -/
theorem dual_stacked_sound {m n b d : ℕ} (hn : 0 < n) (hmn : m ≤ n) (hdb : d ≤ b)
    (K : Matrix (Fin m) (Fin n) ℤ) (w : List Bool)
    (hacc : dualBasisVerifierInt ((vecToIntTable (stackedIntBasisVec K (b - d)),
      intCertRadius n (b - d)), w) = true) :
    1 / (2 : ℝ) ^ d < matrixDiscrepancy (Matrix.of fun i j => (K i j : ℝ) / (2 : ℝ) ^ b) := by
  by_contra hle
  push Not at hle
  have hδ : (0 : ℝ) < 1 / (2 : ℝ) ^ d := by positivity
  have hmin1 := minimum_stackedLattice_le_of_disc_le hn hmn _ hδ hle
  have hmin2 : ZLattice.minimum
      (Submodule.span ℤ (Set.range (realRows (stackedIntBasisVec K (b - d))))) ≤
      (intCertRadius n (b - d) : ℝ) := by
    rw [minimum_stackedIntBasisVec_eq hn hdb K]
    simp only [intCertRadius]
    push_cast
    exact mul_le_mul_of_nonneg_left (hmin1.trans (two_sqrt_le_two_natSqrt_add_one n))
      (pow_nonneg (by norm_num) _)
  have hlt := (dualBasisVerifierInt_sound (stackedIntBasisVec K (b - d))
    (intCertRadius n (b - d)) w hacc).2.2.2
  linarith

/-- Master completeness lemma for the LLL GapSVP decider on `stackedIntBasisVec` with
`α = 2^n`. -/
theorem lll_stacked_complete {m n b d : ℕ} (hn : 0 < n) (hmn : m ≤ n) (hdb : d ≤ b)
    (K : Matrix (Fin m) (Fin n) ℤ)
    (hdisj : ∀ z : Fin n → ℤ, z ≠ 0 →
      (∃ i : Fin m, 2 * (2 : ℝ) ^ n * Real.sqrt n * (1 / (2 : ℝ) ^ d) <
        |dotProduct ((Matrix.of fun r c => (K r c : ℝ) / (2 : ℝ) ^ b) i)
          (fun j => (z j : ℝ))|) ∨
        (∃ j : Fin n, 2 * (2 : ℝ) ^ n * Real.sqrt n < |(z j : ℝ)|)) :
    lllGapSVPIntDecider (vecToIntTable (stackedIntBasisVec K (b - d)),
      intCertRadius n (b - d)) = false := by
  have hlt := lt_minimum_stackedLattice_of_no_short_int hn hmn
    (Matrix.of fun r c => (K r c : ℝ) / (2 : ℝ) ^ b) (by positivity) (by positivity) hdisj
  refine (theorem5_lll_gapSVP_int hn (stackedIntBasisVec K (b - d))
    (linearIndependent_realRows_stackedIntBasisVec K (b - d))
    (intCertRadius n (b - d)) (by unfold intCertRadius; positivity)).2 ?_
  rw [minimum_stackedIntBasisVec_eq hn hdb K]
  simp only [intCertRadius]
  push_cast
  have hpow : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * 4 ≤ 2 * (2 : ℝ) ^ n := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have h2n : 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one, mul_comm]
    rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2n]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrad := two_natSqrt_add_one_le_four_sqrt hn
  have hprod : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * (2 * ((Nat.sqrt n : ℝ) + 1)) ≤
      2 * (2 : ℝ) ^ n * Real.sqrt n := by
    have hrad' : 2 * ((Nat.sqrt n : ℝ) + 1) ≤ 4 * Real.sqrt n := by push_cast at hrad; exact hrad
    calc (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * (2 * ((Nat.sqrt n : ℝ) + 1))
        ≤ (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * (4 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hrad' (by positivity)
      _ = ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) * 4) * Real.sqrt n := by ring
      _ ≤ (2 * (2 : ℝ) ^ n) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (b - d) := by positivity
  calc (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * ((2 : ℝ) ^ (b - d) * (2 * ((Nat.sqrt n : ℝ) + 1)))
      = (2 : ℝ) ^ (b - d) *
          ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) * (2 * ((Nat.sqrt n : ℝ) + 1))) := by ring
    _ ≤ (2 : ℝ) ^ (b - d) * (2 * (2 : ℝ) ^ n * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hprod h2pos.le
    _ < (2 : ℝ) ^ (b - d) * ZLattice.minimum
          (stackedLattice (Matrix.of fun r c => (K r c : ℝ) / (2 : ℝ) ^ b) (1 / (2 : ℝ) ^ d)) :=
        mul_lt_mul_of_pos_left hlt h2pos

/-- Master completeness lemma for the `coNP` dual-basis verifier on `stackedIntBasisVec` with
`α = 4 n`. -/
theorem dual_stacked_complete {m n b d : ℕ} (hn : 0 < n) (hmn : m ≤ n) (hdb : d ≤ b)
    (K : Matrix (Fin m) (Fin n) ℤ)
    (hdisj : ∀ z : Fin n → ℤ, z ≠ 0 →
      (∃ i : Fin m, 2 * (4 * (n : ℝ)) * Real.sqrt n * (1 / (2 : ℝ) ^ d) <
        |dotProduct ((Matrix.of fun r c => (K r c : ℝ) / (2 : ℝ) ^ b) i)
          (fun j => (z j : ℝ))|) ∨
        (∃ j : Fin n, 2 * (4 * (n : ℝ)) * Real.sqrt n < |(z j : ℝ)|)) :
    ∃ w : List Bool,
      w.length ≤ dualCertPoly.eval (encPair IntTable.enc encRat
        (vecToIntTable (stackedIntBasisVec K (b - d)), intCertRadius n (b - d))).length ∧
      dualBasisVerifierInt ((vecToIntTable (stackedIntBasisVec K (b - d)),
        intCertRadius n (b - d)), w) = true := by
  have hlt := lt_minimum_stackedLattice_of_no_short_int hn hmn
    (Matrix.of fun r c => (K r c : ℝ) / (2 : ℝ) ^ b) (by positivity) (by positivity) hdisj
  refine dualBasisVerifierInt_complete hn (stackedIntBasisVec K (b - d))
    (linearIndependent_realRows_stackedIntBasisVec K (b - d))
    (intCertRadius n (b - d)) (by unfold intCertRadius; positivity) ?_
  rw [minimum_stackedIntBasisVec_eq hn hdb K]
  simp only [intCertRadius]
  push_cast
  have hrad := two_natSqrt_add_one_le_four_sqrt hn
  have hrad' : 2 * ((Nat.sqrt n : ℝ) + 1) ≤ 4 * Real.sqrt n := by push_cast at hrad; exact hrad
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (b - d) := by positivity
  calc 2 * (n : ℝ) * ((2 : ℝ) ^ (b - d) * (2 * ((Nat.sqrt n : ℝ) + 1)))
      = (2 : ℝ) ^ (b - d) * (2 * (n : ℝ) * (2 * ((Nat.sqrt n : ℝ) + 1))) := by ring
    _ ≤ (2 : ℝ) ^ (b - d) * (2 * (n : ℝ) * (4 * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad' (by positivity)) h2pos.le
    _ = (2 : ℝ) ^ (b - d) * (2 * (4 * (n : ℝ)) * Real.sqrt n) := by ring
    _ < (2 : ℝ) ^ (b - d) * ZLattice.minimum
          (stackedLattice (Matrix.of fun r c => (K r c : ℝ) / (2 : ℝ) ^ b) (1 / (2 : ℝ) ^ d)) :=
        mul_lt_mul_of_pos_left hlt h2pos

/-! ### Shared Asymptotic Parameter Lemmas -/

/-- `2 n ≤ 2 ^ n` for all `n ≥ 3`. -/
theorem two_mul_le_two_pow {n : ℕ} (hn3 : 3 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 3 ≤ k
    · have := ih hk
      rw [Nat.pow_succ]
      omega
    · interval_cases k <;> decide

/-- `2 √n ≤ 2 ^ n` for all `n ≥ 3`. -/
theorem two_mul_sqrt_le_two_pow {n : ℕ} (hn3 : 3 ≤ n) :
    2 * Real.sqrt n ≤ (2 : ℝ) ^ n := by
  have hsq : Real.sqrt n ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg n, by rw [sq]; exact_mod_cast Nat.le_mul_self n⟩
  have h2nR : 2 * (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast two_mul_le_two_pow hn3
  linarith

/-- `4 n^2 ≤ 2 ^ (2 n)` for all `n ≥ 4`. -/
theorem four_mul_sq_le_two_pow_two_mul {n : ℕ} (hn4 : 4 ≤ n) :
    4 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
  have h2n : 2 * (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast two_mul_le_two_pow (by omega)
  have hsq : (2 * (n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2n 2
  rw [mul_pow, ← pow_mul, mul_comm n 2] at hsq
  norm_num at hsq
  exact hsq

/-- `2 · 2^n · √n + 1 ≤ exp(3 n)` for all `n ≥ 3`. -/
theorem two_alpha_sqrt_add_one_le_exp {n : ℕ} (hn3 : 3 ≤ n) :
    2 * (2 : ℝ) ^ n * Real.sqrt n + 1 ≤ Real.exp (3 * (n : ℝ)) := by
  have h1 : 2 * (2 : ℝ) ^ n * Real.sqrt n ≤ (2 : ℝ) ^ (2 * n) := by
    calc 2 * (2 : ℝ) ^ n * Real.sqrt n
        = (2 : ℝ) ^ n * (2 * Real.sqrt n) := by ring
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (two_mul_sqrt_le_two_pow hn3) (by positivity)
      _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
  have h2 : 2 * (2 : ℝ) ^ n * Real.sqrt n + 1 ≤ (2 : ℝ) ^ (3 * n) := by
    have hnat : 2 ^ (2 * n) + 1 ≤ 2 ^ (3 * n) := by
      have hlt : 2 ^ (2 * n) < 2 ^ (3 * n) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hpow : (2 : ℝ) ^ (2 * n) + 1 ≤ (2 : ℝ) ^ (3 * n) := by exact_mod_cast hnat
    linarith
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * (2 : ℝ) ^ n * Real.sqrt n + 1
      ≤ (2 : ℝ) ^ (3 * n) := h2
    _ ≤ (Real.exp 1) ^ (3 * n) := pow_le_pow_left₀ (by norm_num) h2le _
    _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- Condition (2) of Lemma 9 for standard Gaussians with `M = 4 n` and any `0 ≤ α n ≤ 2^n`. -/
theorem tendsto_gaussian_tail_product (m : ℕ → ℕ)
    (hm1 : ∀ᶠ n in atTop, 1 ≤ m n)
    (α : ℕ → ℝ) (hα0 : ∀ᶠ n in atTop, 0 ≤ α n) (hαle : ∀ᶠ n in atTop, α n ≤ (2 : ℝ) ^ n) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * tailFunc (gaussianReal 0 1) (4 * (n : ℝ)) *
        (2 * α n * Real.sqrt n + 1) ^ ((n : ℝ) / m n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul 2
    simpa [mul_assoc] using h2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hα0] with n hαn
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (tailFunc_nonneg _ _))
      (Real.rpow_nonneg (by positivity) _)
  · filter_upwards [eventually_ge_atTop 3, hm1, hα0, hαle] with n hn3 hm1' hα0' hαle'
    have hQ : tailFunc (gaussianReal 0 1) (4 * (n : ℝ)) ≤ 2 * Real.exp (-8 * (n : ℝ) ^ 2) := by
      have h := tailFunc_gaussianReal_le (t := 4 * (n : ℝ)) (by positivity)
      refine h.trans_eq ?_
      congr 2; ring
    have hbase : 2 * α n * Real.sqrt n + 1 ≤ Real.exp (3 * (n : ℝ)) := by
      have hle : 2 * α n * Real.sqrt n + 1 ≤ 2 * (2 : ℝ) ^ n * Real.sqrt n + 1 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hαle' (by norm_num : (0 : ℝ) ≤ 2)) (Real.sqrt_nonneg n)
        linarith
      exact hle.trans (two_alpha_sqrt_add_one_le_exp hn3)
    have hexp_le : (n : ℝ) / m n ≤ (n : ℝ) :=
      div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hm1')
    have hpow : (2 * α n * Real.sqrt n + 1) ^ ((n : ℝ) / m n) ≤ Real.exp (3 * (n : ℝ) ^ 2) := by
      calc (2 * α n * Real.sqrt n + 1) ^ ((n : ℝ) / m n)
          ≤ (Real.exp (3 * (n : ℝ))) ^ ((n : ℝ) / m n) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ = Real.exp (3 * (n : ℝ) * ((n : ℝ) / m n)) := (Real.exp_mul _ _).symm
        _ ≤ Real.exp (3 * (n : ℝ) * (n : ℝ)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        _ = Real.exp (3 * (n : ℝ) ^ 2) := by congr 1; ring
    have hcomb :
        Real.exp (-8 * (n : ℝ) ^ 2) * Real.exp (3 * (n : ℝ) ^ 2) ≤ Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    calc (n : ℝ) * tailFunc (gaussianReal 0 1) (4 * (n : ℝ)) *
          (2 * α n * Real.sqrt n + 1) ^ ((n : ℝ) / m n)
        ≤ (n : ℝ) * (2 * Real.exp (-8 * (n : ℝ) ^ 2)) * Real.exp (3 * (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg n)) hpow
            (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = 2 * (n : ℝ) * (Real.exp (-8 * (n : ℝ) ^ 2) * Real.exp (3 * (n : ℝ) ^ 2)) := by ring
      _ ≤ 2 * (n : ℝ) * Real.exp (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- `log 2 < 1`. -/
theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

/-- Condition (3) of Lemma 9 for `b = 8 n^3`, `M = 4 n`, and any `0 < α ≤ 2^n` (`n ≥ 4`). -/
theorem gaussian_bits_cond {m n : ℕ} (hn4 : 4 ≤ n) (hm1 : 1 ≤ m) {α : ℝ}
    (hαpos : 0 < α) (hαle : α ≤ (2 : ℝ) ^ n) :
    2 * Real.logb 2 (4 * (n : ℝ) * α * (n : ℝ)) +
      2 * (n : ℝ) * Real.logb 2 (2 * α * Real.sqrt n + 1) / m ≤ ((8 * n ^ 3 : ℕ) : ℝ) := by
  have h1 : 4 * (n : ℝ) * α * (n : ℝ) ≤ (2 : ℝ) ^ (3 * n) := by
    calc 4 * (n : ℝ) * α * (n : ℝ)
        = 4 * (n : ℝ) ^ 2 * α := by ring
      _ ≤ (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n :=
          mul_le_mul (four_mul_sq_le_two_pow_two_mul hn4) hαle hαpos.le (by positivity)
      _ = (2 : ℝ) ^ (3 * n) := by rw [← pow_add]; congr 1; omega
  have hlog1 : Real.logb 2 (4 * (n : ℝ) * α * (n : ℝ)) ≤ 3 * (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    exact_mod_cast h
  have h2 : 2 * α * Real.sqrt n + 1 ≤ (2 : ℝ) ^ (3 * n) := by
    have ha : 2 * α * Real.sqrt n ≤ (2 : ℝ) ^ (2 * n) := by
      calc 2 * α * Real.sqrt n
          ≤ 2 * (2 : ℝ) ^ n * Real.sqrt n := by gcongr
        _ = (2 : ℝ) ^ n * (2 * Real.sqrt n) := by ring
        _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (two_mul_sqrt_le_two_pow (by omega)) (by positivity)
        _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
    have hnat : 2 ^ (2 * n) + 1 ≤ 2 ^ (3 * n) := by
      have hlt : 2 ^ (2 * n) < 2 ^ (3 * n) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hnatR : (2 : ℝ) ^ (2 * n) + 1 ≤ (2 : ℝ) ^ (3 * n) := by exact_mod_cast hnat
    linarith
  have hlog2 : Real.logb 2 (2 * α * Real.sqrt n + 1) ≤ 3 * (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    exact_mod_cast h
  have hlog2_nn : 0 ≤ Real.logb 2 (2 * α * Real.sqrt n + 1) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have hnn : 0 ≤ 2 * α * Real.sqrt n := by positivity
    linarith
  have hdiv : 2 * (n : ℝ) * Real.logb 2 (2 * α * Real.sqrt n + 1) / m ≤ 6 * (n : ℝ) ^ 2 := by
    have hnum : 2 * (n : ℝ) * Real.logb 2 (2 * α * Real.sqrt n + 1) ≤ 6 * (n : ℝ) ^ 2 := by
      calc 2 * (n : ℝ) * Real.logb 2 (2 * α * Real.sqrt n + 1)
          ≤ 2 * (n : ℝ) * (3 * (n : ℝ)) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = 6 * (n : ℝ) ^ 2 := by ring
    exact (div_le_self (mul_nonneg (by positivity) hlog2_nn) (by exact_mod_cast hm1)).trans hnum
  have hpoly : 6 * (n : ℝ) + 6 * (n : ℝ) ^ 2 ≤ ((8 * n ^ 3 : ℕ) : ℝ) := by
    have hnat : 6 * n + 6 * n ^ 2 ≤ 8 * n ^ 3 := by
      have h1 : 6 * n ≤ 6 * n ^ 2 := Nat.mul_le_mul_left 6 (Nat.le_pow (by omega))
      have h2 : 12 * n ^ 2 ≤ 8 * n ^ 3 := by
        calc 12 * n ^ 2 ≤ (8 * n) * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = 8 * n ^ 3 := by ring
      omega
    exact_mod_cast hnat
  linarith

/-- Transfer strict discrepancy lower bound from `b`-bit fixed-point truncation `Ā` to `A` when
`d + n + 1 ≤ b`. -/
theorem disc_real_gt_of_trunc_gt {m n b d : ℕ} (hbd : d + n + 1 ≤ b)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hgt : 1 / (2 : ℝ) ^ d < matrixDiscrepancy (truncMatrix (truncFixed b) A)) :
    (1 / 2 : ℝ) ^ (d + 1) < matrixDiscrepancy A := by
  have hsub := matrixDiscrepancy_sub_le_of_entry_dist A (truncMatrix (truncFixed b) A)
    (ε := 1 / (2 : ℝ) ^ b) (by positivity) (fun i j => by
      rw [truncMatrix_apply]
      exact abs_sub_truncFixed_le b (A i j))
  have hhalf : (n : ℝ) * (1 / (2 : ℝ) ^ b) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
    have hn2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    have hpow : 2 ^ (d + 1) * n ≤ 2 ^ b := by
      calc 2 ^ (d + 1) * n ≤ 2 ^ (d + 1) * 2 ^ n := Nat.mul_le_mul_left _ hn2
        _ = 2 ^ (d + 1 + n) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    have hpowR : (2 : ℝ) ^ (d + 1) * (n : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hpow
    rw [one_div_pow, one_div, mul_inv_le_iff₀ (by positivity)]
    have h2d1 : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
    rw [div_eq_mul_inv, one_mul, inv_mul_eq_div, le_div_iff₀' h2d1]
    linarith
  have hsplit : (1 / 2 : ℝ) ^ (d + 1) + (1 / 2 : ℝ) ^ (d + 1) = 1 / (2 : ℝ) ^ d := by
    rw [pow_succ, one_div_pow]; ring
  linarith

/-- Entrywise identity between `truncMatrix (truncFixed b) A` and `truncIntMatrix b A / 2^b`. -/
theorem truncMatrix_eq_div_truncIntMatrix (b : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    truncMatrix (truncFixed b) A =
      Matrix.of fun i j => ((truncIntMatrix b A i j : ℤ) : ℝ) / (2 : ℝ) ^ b := by
  ext i j
  rw [truncMatrix_apply, truncFixed_eq]
  simp [truncIntMatrix]

/-- Composing `dualCertPoly` with the polynomial output-length bound of any polynomial-time
reduction produces a universal certificate-length polynomial. -/
theorem exists_poly_comp_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ p : Polynomial ℕ,
      ∀ a : α, dualCertPoly.eval (encOut (f a)).length ≤ p.eval (encIn a).length := by
  obtain ⟨q, hq⟩ := hf.polyBounded_length.exists_polynomial
  refine ⟨dualCertPoly.comp q, fun a => ?_⟩
  rw [Polynomial.eval_comp, dualCertPoly_eval, dualCertPoly_eval]
  have h1 : (encOut (f a)).length + 1 ≤ q.eval (encIn a).length + 1 :=
    Nat.add_le_add_right (hq a) 1
  exact Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left h1 4)

/-- `2 · (4 n) · √n ≤ 2 ^ (3 (⌊log₂ n⌋ + 2))` for all `n ≥ 1`. -/
theorem eight_mul_n_sqrt_le_two_pow_log {n : ℕ} (hn1 : 1 ≤ n) :
    2 * (4 * (n : ℝ)) * Real.sqrt n ≤ (2 : ℝ) ^ (3 * (Nat.log 2 n + 2)) := by
  have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega) n
  have hsq : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg n, by rw [sq]; exact_mod_cast Nat.le_mul_self n⟩
  have h2pow : 8 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * (Nat.log 2 n + 2)) := by
    calc 8 * (n : ℝ) ^ 2
        ≤ 8 * ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hlt.le 2) (by norm_num)
      _ = (2 : ℝ) ^ (2 * Nat.log 2 n + 5) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, ← pow_add]
          congr 1; omega
      _ ≤ (2 : ℝ) ^ (3 * (Nat.log 2 n + 2)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  calc 2 * (4 * (n : ℝ)) * Real.sqrt n
      ≤ 2 * (4 * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 8 * (n : ℝ) ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ (3 * (Nat.log 2 n + 2)) := h2pow

end Papers.lipics_itcs_2023_98
