module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xiao, Haiye Huo, Xiang-Gen Xia, "Robust
   Multidimentional Chinese Remainder Theorem for Integer Vector Reconstruction",
   arXiv:2311.11804 (v1), https://arxiv.org/abs/2311.11804v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_11804/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.IntegerDivisibility
public import Papers.arxiv_2311_11804.Defs

/-!
# Reference Modulus Selection and Robust Dynamic Range Geometry

This module formalizes canonical pairwise greatest common left divisors, reference-modulus
robustness bounds and optimal reference selection, and the robust reconstruction dynamic range with
its comparison against the least-common-right-multiple parallelepiped:

1. **Canonical pairwise GCLDs and reference robustness bounds**: `canonicalGcld`, invariance of
   `realLattice` and `latticeMinDist` across all GCLD representatives (both integer and real-scaled
   `M_real * intMatToReal G`), `scaledPairMinDist`, `pairMinDist`, subset-indexed `refMinDistOn`,
   `maxMinDistOn`, `IsOptimalRefOn`, `robustnessBoundOn`, and full-family specializations
   `refMinDist`, `maxMinDist`, `robustnessBound`, and `IsOptimalRef`.
2. **Robust reconstruction range and diagonal vs. non-diagonal comparison**: `InRobustRange`,
   equivalence with `foldingVec M_ref m ∈ intParallelepiped K` when `R = M_ref * K`, equivalence
   between `InRobustRange` and `m ∈ intParallelepiped R` for positive diagonal integer moduli, and
   explicit `2 × 2` symmetric commuting coprime moduli showing neither range condition implies the
   other in general.

## Main declarations

* `Papers.arxiv_2311_11804.canonicalGcld`, `Papers.arxiv_2311_11804.scaledPairMinDist`,
  `Papers.arxiv_2311_11804.pairMinDist`, `Papers.arxiv_2311_11804.refMinDistOn`,
  `Papers.arxiv_2311_11804.maxMinDistOn`, `Papers.arxiv_2311_11804.IsOptimalRefOn`,
  `Papers.arxiv_2311_11804.refMinDist`, `Papers.arxiv_2311_11804.maxMinDist`,
  `Papers.arxiv_2311_11804.robustnessBound`, `Papers.arxiv_2311_11804.IsOptimalRef`: canonical
  pairwise GCLD matrices, max-min robustness bounds, and optimal reference selection.
* `Papers.arxiv_2311_11804.InRobustRange`,
  `Papers.arxiv_2311_11804.inRobustRange_iff_foldingVec_mem`,
  `Papers.arxiv_2311_11804.inRobustRange_diagonal_iff`,
  `Papers.arxiv_2311_11804.remark_range_inequivalence_witnesses`: robust dynamic range,
  diagonal range equivalence, and `2 × 2` mutual non-implication witnesses.

## Source correspondence

Corresponds to `two-column.tex`:
* Section `\label{sec4}`, lines 367, 458–461, 475–477, and Section `\label{sec5}`, lines
  892–895, 945–948:
  `canonicalGcld`, `realLattice_mul_of_isGcld`, `latticeMinDist_mul_of_isGcld`,
  `scaledPairMinDist`, `pairMinDist`, `refMinDistOn`, `maxMinDistOn`, `IsOptimalRefOn`,
  `refMinDist`, `maxMinDist`, `robustnessBound`, `IsOptimalRef`, `exists_isOptimalRefOn`,
  `exists_isOptimalRef`.
* Section `\label{sec4}`, lines 395–396, 401–403, 467–469,
  and Remark at lines 516–574: `InRobustRange`, `inRobustRange_iff_foldingVec_mem`,
  `inRobustRange_diagonal_iff`, `remark_range_inequivalence_witnesses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11804

open scoped Matrix

/-! ### Section 1: Canonical pairwise GCLD matrices and optimal reference bounds -/

/-- Canonical greatest common left divisor matrix of `A, B : Matrix (Fin D) (Fin D) ℤ`, chosen
via PID realization of `A.intLatticeSubgroup ⊔ B.intLatticeSubgroup`. -/
noncomputable def canonicalGcld {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℤ) :
    Matrix (Fin D) (Fin D) ℤ :=
  (A.intLatticeSubgroup ⊔ B.intLatticeSubgroup).intLatticeMatrix

/-- Definitional equation for `canonicalGcld`. -/
theorem canonicalGcld_def {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℤ) :
    canonicalGcld A B = (A.intLatticeSubgroup ⊔ B.intLatticeSubgroup).intLatticeMatrix := by rfl

/-- The integer lattice subgroup of `canonicalGcld A B` is the supremum of those of `A` and `B`. -/
@[simp]
theorem intLatticeSubgroup_canonicalGcld {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℤ) :
    (canonicalGcld A B).intLatticeSubgroup = A.intLatticeSubgroup ⊔ B.intLatticeSubgroup := by
  rw [canonicalGcld_def, AddSubgroup.intLatticeMatrix_spec]

/-- `canonicalGcld A B` is a greatest common left divisor of `A` and `B`. -/
theorem isGcld_canonicalGcld {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℤ) :
    A.IsGcld B (canonicalGcld A B) := by
  rw [Matrix.isGcld_iff_intLatticeSubgroup_eq_sup, intLatticeSubgroup_canonicalGcld]

/-- `canonicalGcld A B` is nonsingular whenever `A` or `B` is nonsingular. -/
theorem canonicalGcld_det_ne_zero {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℤ}
    (hAB : A.det ≠ 0 ∨ B.det ≠ 0) : (canonicalGcld A B).det ≠ 0 :=
  (isGcld_canonicalGcld A B).det_ne_zero hAB

private lemma realLattice_mul_eq_of_intLatticeSubgroup_eq {D : ℕ}
    (M_real : Matrix (Fin D) (Fin D) ℝ) {G₁ G₂ : Matrix (Fin D) (Fin D) ℤ}
    (hsub : G₁.intLatticeSubgroup = G₂.intLatticeSubgroup) :
    realLattice (M_real * intMatToReal G₁) = realLattice (M_real * intMatToReal G₂) := by
  ext v
  have hmem (G : Matrix (Fin D) (Fin D) ℤ) :
      v ∈ realLattice (M_real * intMatToReal G) ↔
        ∃ k ∈ G.intLatticeSubgroup, M_real *ᵥ intVecToReal k = v := by
    constructor
    · intro hv
      rcases mem_realLattice_iff.mp hv with ⟨n, rfl⟩
      exact ⟨G *ᵥ n, Matrix.mem_intLatticeSubgroup_iff.mpr ⟨n, rfl⟩,
        by rw [← intMatToReal_mulVec_intVecToReal, Matrix.mulVec_mulVec]⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Matrix.mem_intLatticeSubgroup_iff.mp hk with ⟨n, rfl⟩
      exact mem_realLattice_iff.mpr
        ⟨n, by rw [← Matrix.mulVec_mulVec, intMatToReal_mulVec_intVecToReal]⟩
  rw [hmem G₁, hmem G₂, hsub]

/-- Every GCLD `G` of `A` and `B` generates the same real-scaled lattice
`realLattice (M_real * intMatToReal G)` as `canonicalGcld A B`. -/
theorem realLattice_mul_of_isGcld {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    {A B G : Matrix (Fin D) (Fin D) ℤ} (hG : A.IsGcld B G) :
    realLattice (M_real * intMatToReal G) =
      realLattice (M_real * intMatToReal (canonicalGcld A B)) :=
  realLattice_mul_eq_of_intLatticeSubgroup_eq M_real <| by
    rw [Matrix.isGcld_iff_intLatticeSubgroup_eq_sup.mp hG, intLatticeSubgroup_canonicalGcld]

/-- Every GCLD `G` of `A` and `B` has the same real-scaled minimum distance
`latticeMinDist ν (M_real * intMatToReal G)` as `canonicalGcld A B`. -/
theorem latticeMinDist_mul_of_isGcld {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) {A B G : Matrix (Fin D) (Fin D) ℤ}
    (hG : A.IsGcld B G) :
    latticeMinDist ν (M_real * intMatToReal G) =
      latticeMinDist ν (M_real * intMatToReal (canonicalGcld A B)) :=
  latticeMinDist_eq_of_realLattice_eq ν (realLattice_mul_of_isGcld M_real hG)

/-- Unscaled GCLD representative invariance of `realLattice`. -/
theorem realLattice_of_isGcld {D : ℕ} {A B G : Matrix (Fin D) (Fin D) ℤ} (hG : A.IsGcld B G) :
    realLattice (intMatToReal G) = realLattice (intMatToReal (canonicalGcld A B)) := by
  simpa using realLattice_mul_of_isGcld (1 : Matrix (Fin D) (Fin D) ℝ) hG

/-- Unscaled GCLD representative invariance of `latticeMinDist`. -/
theorem latticeMinDist_of_isGcld {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    {A B G : Matrix (Fin D) (Fin D) ℤ} (hG : A.IsGcld B G) :
    latticeMinDist ν (intMatToReal G) = latticeMinDist ν (intMatToReal (canonicalGcld A B)) := by
  simpa using latticeMinDist_mul_of_isGcld ν (1 : Matrix (Fin D) (Fin D) ℝ) hG

/-- Symmetry of `latticeMinDist` on `M_real * intMatToReal (canonicalGcld A B)` in `A` and `B`. -/
theorem latticeMinDist_mul_canonicalGcld_comm {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (A B : Matrix (Fin D) (Fin D) ℤ) :
    latticeMinDist ν (M_real * intMatToReal (canonicalGcld A B)) =
      latticeMinDist ν (M_real * intMatToReal (canonicalGcld B A)) :=
  latticeMinDist_mul_of_isGcld ν M_real (isGcld_canonicalGcld A B).symm

/-- Minimum distance of the real-scaled pairwise GCLD lattice `L(M_real * gcld(A, B))`. -/
noncomputable def scaledPairMinDist {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (A B : Matrix (Fin D) (Fin D) ℤ) : ℝ :=
  latticeMinDist ν (M_real * intMatToReal (canonicalGcld A B))

/-- Definitional equation for `scaledPairMinDist`. -/
theorem scaledPairMinDist_def {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (A B : Matrix (Fin D) (Fin D) ℤ) :
    scaledPairMinDist ν M_real A B =
      latticeMinDist ν (M_real * intMatToReal (canonicalGcld A B)) := by rfl

/-- Symmetry of `scaledPairMinDist` in `A` and `B`. -/
theorem scaledPairMinDist_comm {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (A B : Matrix (Fin D) (Fin D) ℤ) :
    scaledPairMinDist ν M_real A B = scaledPairMinDist ν M_real B A :=
  latticeMinDist_mul_canonicalGcld_comm ν M_real A B

/-- `scaledPairMinDist` agrees with `latticeMinDist ν (M_real * intMatToReal G)` for any GCLD `G`
of `A` and `B`. -/
theorem scaledPairMinDist_eq_of_isGcld {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) {A B G : Matrix (Fin D) (Fin D) ℤ} (hG : A.IsGcld B G) :
    scaledPairMinDist ν M_real A B = latticeMinDist ν (M_real * intMatToReal G) :=
  (latticeMinDist_mul_of_isGcld ν M_real hG).symm

/-- Strict positivity of `scaledPairMinDist` in positive dimension for definite `ν`, nonsingular
`M_real`, and `A.det ≠ 0 ∨ B.det ≠ 0`. -/
theorem scaledPairMinDist_pos {D : ℕ} [NeZero D] {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M_real : Matrix (Fin D) (Fin D) ℝ} (hM : M_real.det ≠ 0)
    {A B : Matrix (Fin D) (Fin D) ℤ} (hAB : A.det ≠ 0 ∨ B.det ≠ 0) :
    0 < scaledPairMinDist ν M_real A B := by
  refine latticeMinDist_pos hν ?_
  rw [Matrix.det_mul, intMatToReal_det]
  exact mul_ne_zero hM (Int.cast_ne_zero.mpr (canonicalGcld_det_ne_zero hAB))

/-- Unscaled minimum distance `λ_{L(gcld(A, B))}` of the pairwise GCLD lattice of `A` and `B`. -/
noncomputable def pairMinDist {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (A B : Matrix (Fin D) (Fin D) ℤ) : ℝ :=
  scaledPairMinDist ν 1 A B

/-- Definitional equation for `pairMinDist`. -/
theorem pairMinDist_def {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (A B : Matrix (Fin D) (Fin D) ℤ) :
    pairMinDist ν A B = scaledPairMinDist ν 1 A B := by rfl

/-- Symmetry of `pairMinDist` in `A` and `B`. -/
theorem pairMinDist_comm {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (A B : Matrix (Fin D) (Fin D) ℤ) :
    pairMinDist ν A B = pairMinDist ν B A :=
  scaledPairMinDist_comm ν 1 A B

/-- `pairMinDist ν A B` equals `latticeMinDist ν (intMatToReal G)` for any GCLD `G` of `A` and
`B`. -/
theorem pairMinDist_eq_latticeMinDist_of_isGcld {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    {A B G : Matrix (Fin D) (Fin D) ℤ} (hG : A.IsGcld B G) :
    pairMinDist ν A B = latticeMinDist ν (intMatToReal G) := by
  rw [pairMinDist_def, scaledPairMinDist_eq_of_isGcld ν 1 hG, Matrix.one_mul]

/-- Reference-modulus minimum pairwise distance `min_{j ∈ s \ {i}} λ_{L(M_real * gcld(M i, M j))}`
over an index subset `s : Finset κ` (returning `0` if `s.erase i` is empty). -/
noncomputable def refMinDistOn {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) (s : Finset κ) (i : κ) : ℝ :=
  if h : (s.erase i).Nonempty then
    (s.erase i).inf' h (fun j ↦ scaledPairMinDist ν M_real (M i) (M j))
  else 0

/-- Definitional equation for `refMinDistOn`. -/
theorem refMinDistOn_def {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) (s : Finset κ) (i : κ) :
    refMinDistOn ν M_real M s i =
      if h : (s.erase i).Nonempty then
        (s.erase i).inf' h (fun j ↦ scaledPairMinDist ν M_real (M i) (M j))
      else 0 := by rfl

/-- Evaluation of `refMinDistOn` when `(s.erase i).Nonempty`. -/
theorem refMinDistOn_eq_inf' {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) {s : Finset κ} {i : κ} (h : (s.erase i).Nonempty) :
    refMinDistOn ν M_real M s i =
      (s.erase i).inf' h (fun j ↦ scaledPairMinDist ν M_real (M i) (M j)) := by
  rw [refMinDistOn_def]; split_ifs; rfl

/-- Max-min pairwise GCLD distance `max_{i ∈ s} refMinDistOn ν M_real M s i` over `s : Finset κ`
(returning `0` if `s` is empty). -/
noncomputable def maxMinDistOn {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) (s : Finset κ) : ℝ :=
  if h : s.Nonempty then s.sup' h (refMinDistOn ν M_real M s) else 0

/-- Definitional equation for `maxMinDistOn`. -/
theorem maxMinDistOn_def {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) (s : Finset κ) :
    maxMinDistOn ν M_real M s =
      if h : s.Nonempty then s.sup' h (refMinDistOn ν M_real M s) else 0 := by rfl

/-- Evaluation of `maxMinDistOn` when `s.Nonempty`. -/
theorem maxMinDistOn_eq_sup' {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) {s : Finset κ} (hs : s.Nonempty) :
    maxMinDistOn ν M_real M s = s.sup' hs (refMinDistOn ν M_real M s) := by
  rw [maxMinDistOn_def]; split_ifs; rfl

/-- `l₀ ∈ s` is an optimal reference index on `s` if it maximizes `refMinDistOn ν M_real M s`. -/
def IsOptimalRefOn {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) (s : Finset κ) (l₀ : κ) : Prop :=
  l₀ ∈ s ∧ refMinDistOn ν M_real M s l₀ = maxMinDistOn ν M_real M s

/-- Definitional equation for `IsOptimalRefOn`. -/
theorem isOptimalRefOn_def {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) (s : Finset κ) (l₀ : κ) :
    IsOptimalRefOn ν M_real M s l₀ =
      (l₀ ∈ s ∧ refMinDistOn ν M_real M s l₀ = maxMinDistOn ν M_real M s) := by rfl

/-- Unfolding equivalence for `IsOptimalRefOn`. -/
@[simp, grind =]
theorem isOptimalRefOn_iff {D : ℕ} {κ : Type*} [DecidableEq κ]
    {ν : Seminorm ℝ (Fin D → ℝ)} {M_real : Matrix (Fin D) (Fin D) ℝ}
    {M : κ → Matrix (Fin D) (Fin D) ℤ} {s : Finset κ} {l₀ : κ} :
    IsOptimalRefOn ν M_real M s l₀ ↔
      l₀ ∈ s ∧ refMinDistOn ν M_real M s l₀ = maxMinDistOn ν M_real M s :=
  Iff.rfl

/-- Full-family integer reference minimum distance `min_{j ≠ i} pairMinDist ν (M i) (M j)`. -/
noncomputable def refMinDist {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (i : Fin L) : ℝ :=
  refMinDistOn ν 1 M Finset.univ i

/-- Definitional equation for `refMinDist`. -/
theorem refMinDist_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (i : Fin L) :
    refMinDist ν M i = refMinDistOn ν 1 M Finset.univ i := by rfl

/-- Full-family max-min pairwise GCLD distance `max_i min_{j ≠ i} pairMinDist ν (M i) (M j)`. -/
noncomputable def maxMinDist {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) : ℝ :=
  maxMinDistOn ν 1 M Finset.univ

/-- Definitional equation for `maxMinDist`. -/
theorem maxMinDist_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) :
    maxMinDist ν M = maxMinDistOn ν 1 M Finset.univ := by rfl

/-- Quarter-minimum-distance robustness bound `maxMinDistOn ν 1 M s / 4` on `s : Finset κ`. -/
noncomputable def robustnessBoundOn {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M : κ → Matrix (Fin D) (Fin D) ℤ) (s : Finset κ) : ℝ :=
  maxMinDistOn ν 1 M s / 4

/-- Definitional equation for `robustnessBoundOn`. -/
theorem robustnessBoundOn_def {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M : κ → Matrix (Fin D) (Fin D) ℤ) (s : Finset κ) :
    robustnessBoundOn ν M s = maxMinDistOn ν 1 M s / 4 := by rfl

/-- Full-family quarter-minimum-distance robustness bound `maxMinDist ν M / 4`. -/
noncomputable def robustnessBound {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) : ℝ :=
  maxMinDist ν M / 4

/-- Definitional equation for `robustnessBound`. -/
theorem robustnessBound_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) :
    robustnessBound ν M = maxMinDist ν M / 4 := by rfl

/-- `robustnessBound ν M` equals `robustnessBoundOn ν M Finset.univ`. -/
theorem robustnessBound_eq_univ {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) :
    robustnessBound ν M = robustnessBoundOn ν M Finset.univ := by rfl

/-- `l₀ : Fin L` is an optimal reference modulus index for the integer family `M`. -/
def IsOptimalRef {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) : Prop :=
  IsOptimalRefOn ν 1 M Finset.univ l₀

/-- Definitional equation for `IsOptimalRef`. -/
theorem isOptimalRef_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) :
    IsOptimalRef ν M l₀ = IsOptimalRefOn ν 1 M Finset.univ l₀ := by rfl

/-- Unfolding equivalence for `IsOptimalRef`. -/
@[simp, grind =]
theorem isOptimalRef_iff {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ : Fin L} :
    IsOptimalRef ν M l₀ ↔ refMinDist ν M l₀ = maxMinDist ν M := by
  simp [isOptimalRef_def, refMinDist_def, maxMinDist_def]

/-- When `IsOptimalRef ν M l₀`, `robustnessBound ν M` equals `refMinDist ν M l₀ / 4`. -/
theorem IsOptimalRef.robustnessBound_eq {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ : Fin L} (h : IsOptimalRef ν M l₀) :
    robustnessBound ν M = refMinDist ν M l₀ / 4 := by
  rw [robustnessBound_def, ← isOptimalRef_iff.mp h]

/-- Whenever `2 ≤ s.card`, erasing any index `i` leaves `s.erase i` nonempty. -/
theorem erase_nonempty_of_two_le_card {κ : Type*} [DecidableEq κ] {s : Finset κ}
    (hs : 2 ≤ s.card) (i : κ) : (s.erase i).Nonempty := by
  refine Finset.card_pos.mp ?_
  by_cases hi : i ∈ s
  · rw [Finset.card_erase_of_mem hi]; omega
  · rw [Finset.erase_eq_of_notMem hi]; omega

/-- For any `j ∈ s` with `j ≠ i`, `refMinDistOn ν M_real M s i` is bounded above by the `(i, j)`
pairwise distance. -/
theorem refMinDistOn_le_scaledPairMinDist {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) {s : Finset κ} {i j : κ}
    (hj : j ∈ s) (hne : j ≠ i) :
    refMinDistOn ν M_real M s i ≤ scaledPairMinDist ν M_real (M i) (M j) := by
  have hmem : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hne, hj⟩
  rw [refMinDistOn_eq_inf' ν M_real M ⟨j, hmem⟩]
  exact Finset.inf'_le _ hmem

/-- For `j ≠ i`, `refMinDist ν M i ≤ pairMinDist ν (M i) (M j)`. -/
theorem refMinDist_le_pairMinDist {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) {i j : Fin L} (hne : j ≠ i) :
    refMinDist ν M i ≤ pairMinDist ν (M i) (M j) :=
  refMinDistOn_le_scaledPairMinDist ν 1 M (Finset.mem_univ j) hne

/-- Lower-bound characterization of `refMinDistOn` when `(s.erase i).Nonempty`. -/
theorem le_refMinDistOn_iff {D : ℕ} {κ : Type*} [DecidableEq κ]
    {ν : Seminorm ℝ (Fin D → ℝ)} {M_real : Matrix (Fin D) (Fin D) ℝ}
    {M : κ → Matrix (Fin D) (Fin D) ℤ} {s : Finset κ} {i : κ}
    (h : (s.erase i).Nonempty) {c : ℝ} :
    c ≤ refMinDistOn ν M_real M s i ↔
      ∀ j ∈ s, j ≠ i → c ≤ scaledPairMinDist ν M_real (M i) (M j) := by
  rw [refMinDistOn_eq_inf' ν M_real M h, Finset.le_inf'_iff]
  simp only [Finset.mem_erase, and_imp]
  exact ⟨fun hc j hj hne ↦ hc j hne hj, fun hc j hne hj ↦ hc j hj hne⟩

/-- Attainment of `refMinDistOn ν M_real M s i` at some `j ∈ s` with `j ≠ i`. -/
theorem exists_mem_ne_refMinDistOn_eq {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) {s : Finset κ} {i : κ} (h : (s.erase i).Nonempty) :
    ∃ j ∈ s, j ≠ i ∧
      refMinDistOn ν M_real M s i = scaledPairMinDist ν M_real (M i) (M j) := by
  rw [refMinDistOn_eq_inf' ν M_real M h]
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' h
    (fun j ↦ scaledPairMinDist ν M_real (M i) (M j))
  rcases Finset.mem_erase.mp hj with ⟨hne, hjs⟩
  exact ⟨j, hjs, hne, heq⟩

/-- Antitonicity of `refMinDistOn` in `s`: shrinking `s₂` to `s₁ ⊆ s₂` (with `(s₁.erase i)`
nonempty) cannot decrease `refMinDistOn`. -/
theorem refMinDistOn_le_of_subset {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) {s₁ s₂ : Finset κ} {i : κ}
    (hsub : s₁ ⊆ s₂) (h₁ : (s₁.erase i).Nonempty) :
    refMinDistOn ν M_real M s₂ i ≤ refMinDistOn ν M_real M s₁ i :=
  (le_refMinDistOn_iff h₁).mpr fun _ hj hne ↦
    refMinDistOn_le_scaledPairMinDist ν M_real M (hsub hj) hne

/-- Every `i ∈ s` has `refMinDistOn ν M_real M s i ≤ maxMinDistOn ν M_real M s`. -/
theorem refMinDistOn_le_maxMinDistOn {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) {s : Finset κ} {i : κ} (hi : i ∈ s) :
    refMinDistOn ν M_real M s i ≤ maxMinDistOn ν M_real M s := by
  rw [maxMinDistOn_eq_sup' ν M_real M ⟨i, hi⟩]
  exact Finset.le_sup' (refMinDistOn ν M_real M s) hi

/-- Upper-bound characterization of `maxMinDistOn` when `s.Nonempty`. -/
theorem maxMinDistOn_le_iff {D : ℕ} {κ : Type*} [DecidableEq κ]
    {ν : Seminorm ℝ (Fin D → ℝ)} {M_real : Matrix (Fin D) (Fin D) ℝ}
    {M : κ → Matrix (Fin D) (Fin D) ℤ} {s : Finset κ} (hs : s.Nonempty) {c : ℝ} :
    maxMinDistOn ν M_real M s ≤ c ↔ ∀ i ∈ s, refMinDistOn ν M_real M s i ≤ c := by
  rw [maxMinDistOn_eq_sup' ν M_real M hs, Finset.sup'_le_iff]

/-- Pointwise dominance characterization of `IsOptimalRefOn`. -/
theorem isOptimalRefOn_iff_forall_le {D : ℕ} {κ : Type*} [DecidableEq κ]
    {ν : Seminorm ℝ (Fin D → ℝ)} {M_real : Matrix (Fin D) (Fin D) ℝ}
    {M : κ → Matrix (Fin D) (Fin D) ℤ} {s : Finset κ} {l₀ : κ} :
    IsOptimalRefOn ν M_real M s l₀ ↔
      l₀ ∈ s ∧ ∀ i ∈ s, refMinDistOn ν M_real M s i ≤ refMinDistOn ν M_real M s l₀ := by
  rw [isOptimalRefOn_iff]
  refine and_congr_right fun hl₀ ↦ ⟨fun heq i hi ↦ heq ▸
    refMinDistOn_le_maxMinDistOn ν M_real M hi, fun hle ↦ le_antisymm
    (refMinDistOn_le_maxMinDistOn ν M_real M hl₀)
    ((maxMinDistOn_le_iff ⟨l₀, hl₀⟩).mpr hle)⟩

/-- Every nonempty finite index set `s` admits an optimal reference index `l₀`. -/
theorem exists_isOptimalRefOn {D : ℕ} {κ : Type*} [DecidableEq κ]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (M : κ → Matrix (Fin D) (Fin D) ℤ) {s : Finset κ} (hs : s.Nonempty) :
    ∃ l₀ : κ, IsOptimalRefOn ν M_real M s l₀ := by
  obtain ⟨l₀, hl₀, heq⟩ := Finset.exists_mem_eq_sup' hs (refMinDistOn ν M_real M s)
  exact ⟨l₀, hl₀, by rw [maxMinDistOn_eq_sup' ν M_real M hs, heq]⟩

/-- For any positive modulus count `L`, there exists an optimal reference index `l₀ : Fin L`. -/
theorem exists_isOptimalRef {D L : ℕ} [NeZero L] (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) :
    ∃ l₀ : Fin L, IsOptimalRef ν M l₀ := by
  obtain ⟨l₀, hl₀⟩ := exists_isOptimalRefOn ν 1 M
    (⟨0, Finset.mem_univ (0 : Fin L)⟩ : (Finset.univ : Finset (Fin L)).Nonempty)
  exact ⟨l₀, hl₀⟩

/-- Strict positivity of `robustnessBound ν M` in positive dimension whenever `2 ≤ L`, `ν` is
definite, and all moduli `M i` are nonsingular. -/
theorem robustnessBound_pos {D L : ℕ} [NeZero D] {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M : Fin L → Matrix (Fin D) (Fin D) ℤ} (hL : 2 ≤ L)
    (hM : ∀ i, (M i).det ≠ 0) : 0 < robustnessBound ν M := by
  let i₀ : Fin L := ⟨0, by omega⟩
  have hcard : 2 ≤ (Finset.univ : Finset (Fin L)).card := by simpa using hL
  obtain ⟨j, _, _, heq⟩ := exists_mem_ne_refMinDistOn_eq ν 1 M
    (erase_nonempty_of_two_le_card hcard i₀)
  have hpair : 0 < scaledPairMinDist ν 1 (M i₀) (M j) :=
    scaledPairMinDist_pos hν (by simp) (Or.inl (hM i₀))
  have hle : refMinDistOn ν 1 M Finset.univ i₀ ≤ maxMinDist ν M :=
    refMinDistOn_le_maxMinDistOn ν 1 M (Finset.mem_univ i₀)
  rw [robustnessBound_def]
  linarith

/-! ### Section 2: Robust reconstruction range and diagonal vs. general comparison -/

/-- Robust MD-CRT dynamic range condition `M_ref *ᵥ foldingVec M_ref m ∈ intParallelepiped R`
for an integer vector `m` with respect to reference modulus `M_ref` and LCRM matrix `R`. -/
def InRobustRange {D : ℕ} (M_ref R : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ) : Prop :=
  M_ref *ᵥ foldingVec M_ref m ∈ intParallelepiped R

/-- Definitional equation for `InRobustRange`. -/
theorem inRobustRange_def {D : ℕ} (M_ref R : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ) :
    InRobustRange M_ref R m = (M_ref *ᵥ foldingVec M_ref m ∈ intParallelepiped R) := by rfl

/-- Unfolding equivalence for `InRobustRange`. -/
@[simp, grind =]
theorem inRobustRange_iff {D : ℕ} {M_ref R : Matrix (Fin D) (Fin D) ℤ} {m : Fin D → ℤ} :
    InRobustRange M_ref R m ↔ M_ref *ᵥ foldingVec M_ref m ∈ intParallelepiped R :=
  Iff.rfl

/-- When `M_ref.det ≠ 0` and `R = M_ref * K`, `InRobustRange M_ref R m` is equivalent to
`foldingVec M_ref m ∈ intParallelepiped K` (`⌊M_ref⁻¹ m⌋ ∈ N(M_ref⁻¹ R)`). -/
theorem inRobustRange_iff_foldingVec_mem {D : ℕ} {M_ref R K : Matrix (Fin D) (Fin D) ℤ}
    (hM : M_ref.det ≠ 0) (hR : R = M_ref * K) (m : Fin D → ℤ) :
    InRobustRange M_ref R m ↔ foldingVec M_ref m ∈ intParallelepiped K := by
  rw [inRobustRange_iff, hR, mulVec_mem_intParallelepiped_mul_iff hM]

/-- Coordinatewise characterization of `intParallelepiped (Matrix.diagonal a)` for a positive
integer diagonal `a : Fin D → ℤ`. -/
theorem mem_intParallelepiped_diagonal_iff {D : ℕ} {a : Fin D → ℤ} (ha : ∀ i, 0 < a i)
    {v : Fin D → ℤ} :
    v ∈ intParallelepiped (Matrix.diagonal a) ↔ ∀ i, 0 ≤ v i ∧ v i < a i := by
  rw [mem_intParallelepiped_iff_exists]
  constructor
  · rintro ⟨x, hx, hmul⟩ i
    have hi : (a i : ℝ) * x i = (v i : ℝ) := by
      have h := congrFun hmul i
      simpa [intMatToReal_apply, Matrix.mulVec, dotProduct, Matrix.diagonal] using h
    have ha_pos : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast ha i
    rcases hx i with ⟨hx0, hx1⟩
    have hv0 : (0 : ℝ) ≤ (v i : ℝ) := by nlinarith
    have hv1 : (v i : ℝ) < (a i : ℝ) := by nlinarith
    exact ⟨by exact_mod_cast hv0, by exact_mod_cast hv1⟩
  · intro hv
    refine ⟨fun i ↦ (v i : ℝ) / (a i : ℝ), fun i ↦ ?_, ?_⟩
    · have ha_pos : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast ha i
      have hv0 : (0 : ℝ) ≤ (v i : ℝ) := by exact_mod_cast (hv i).1
      have hv1 : (v i : ℝ) < (a i : ℝ) := by exact_mod_cast (hv i).2
      exact ⟨div_nonneg hv0 ha_pos.le, (div_lt_one ha_pos).mpr hv1⟩
    · ext i
      have ha_ne : (a i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ha i).ne'
      simp [intMatToReal_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, mul_div_cancel₀ _ ha_ne]

private lemma foldingVec_diagonal_apply {D : ℕ} {d : Fin D → ℤ} (hd : ∀ i, 0 < d i)
    (m : Fin D → ℤ) (i : Fin D) :
    foldingVec (Matrix.diagonal d) m i = m i / d i := by
  have hinv : (intMatToReal (Matrix.diagonal d))⁻¹ =
      Matrix.diagonal fun j ↦ (d j : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext j k
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · by_cases hjk : j = k
      · subst hjk
        have hne : (d j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hd j).ne'
        simp [intMatToReal_apply, Matrix.diagonal_apply_eq, mul_inv_cancel₀ hne]
      · simp [intMatToReal_apply, hjk]
    · intro l _ hlk
      simp [Matrix.diagonal_apply_ne _ hlk]
    · exact fun h ↦ False.elim (h (Finset.mem_univ k))
  rw [foldingVec_apply, hinv]
  have hval : ((Matrix.diagonal fun j ↦ (d j : ℝ)⁻¹) *ᵥ intVecToReal m) i =
      (m i : ℝ) / (d i : ℝ) := by
    simp [Matrix.mulVec_diagonal, inv_mul_eq_div]
  rw [hval, Int.floor_eq_iff]
  have hd_pos : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast hd i
  have hrem0 : (0 : ℝ) ≤ (m i % d i : ℤ) := by exact_mod_cast Int.emod_nonneg (m i) (hd i).ne'
  have hrem1 : ((m i % d i : ℤ) : ℝ) < (d i : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos (m i) (hd i)
  have heq : (m i : ℝ) = (d i : ℝ) * (m i / d i : ℤ) + (m i % d i : ℤ) := by
    exact_mod_cast (Int.mul_ediv_add_emod (m i) (d i)).symm
  exact ⟨by rw [le_div_iff₀ hd_pos, mul_comm, heq]; linarith,
    by rw [div_lt_iff₀ hd_pos, heq]; linarith⟩

/-- For positive diagonal integer matrices `Matrix.diagonal d` and `Matrix.diagonal r` with
`d i ∣ r i` entrywise, `InRobustRange` coincides with
`m ∈ intParallelepiped (Matrix.diagonal r)`. -/
theorem inRobustRange_diagonal_iff {D : ℕ} {d r : Fin D → ℤ}
    (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < r i) (hdvd : ∀ i, d i ∣ r i) (m : Fin D → ℤ) :
    InRobustRange (Matrix.diagonal d) (Matrix.diagonal r) m ↔
      m ∈ intParallelepiped (Matrix.diagonal r) := by
  rw [inRobustRange_iff, mem_intParallelepiped_diagonal_iff hr,
    mem_intParallelepiped_diagonal_iff hr]
  refine forall_congr' fun i ↦ ?_
  rcases hdvd i with ⟨q, hq⟩
  have hmul : (Matrix.diagonal d *ᵥ foldingVec (Matrix.diagonal d) m) i =
      d i * (m i / d i) := by
    rw [Matrix.mulVec_diagonal, foldingVec_diagonal_apply hd]
  rw [hmul, hq]
  have hdi := hd i
  have hdiv := Int.mul_ediv_add_emod (m i) (d i)
  have hmod0 := Int.emod_nonneg (m i) hdi.ne'
  have hmod1 := Int.emod_lt_of_pos (m i) hdi
  constructor <;> intro ⟨h0, h1⟩
  · exact ⟨by linarith, by
      have hlt : m i / d i < q := (mul_lt_mul_iff_right₀ hdi).mp h1
      have hle : d i * (m i / d i + 1) ≤ d i * q :=
        mul_le_mul_of_nonneg_left (by omega) hdi.le
      linarith⟩
  · have hnn : 0 ≤ m i / d i := Int.ediv_nonneg h0 hdi.le
    exact ⟨mul_nonneg hdi.le hnn, by linarith⟩

/-- Explicit `2 × 2` commuting coprime integer matrices `M₁, M₂` and their LCRM `R = M₁ * M₂`
exhibiting mutual non-implication between `m ∈ intParallelepiped R` and `InRobustRange M₁ R m`. -/
theorem remark_range_inequivalence_witnesses :
    let M₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 3], ![3, 1]]
    let M₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 2], ![2, 1]]
    let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![7, 5], ![5, 7]]
    R = M₁ * M₂ ∧ M₁.IsLcrm M₂ R ∧
      (![5, 4] ∈ intParallelepiped R ∧ foldingVec M₁ ![5, 4] = ![0, 1] ∧
        ¬ InRobustRange M₁ R ![5, 4]) ∧
      (![10, 9] ∉ intParallelepiped R ∧ foldingVec M₁ ![10, 9] = ![2, 2] ∧
        InRobustRange M₁ R ![10, 9]) := by
  intro M₁ M₂ R
  have hRM : R = M₁ * M₂ := by decide
  have hcomm : Commute M₁ M₂ := show M₁ * M₂ = M₂ * M₁ by decide
  have hdet₁ : M₁.det = -8 := by decide
  have hdet₂ : M₂.det = -3 := by decide
  have hcop : M₁.IsLeftCoprime M₂ := Matrix.IsLeftCoprime.of_isCoprime_det <| by
    rw [hdet₁, hdet₂]; exact ⟨1, -3, by norm_num⟩
  have hlcrm : M₁.IsLcrm M₂ R := by
    rw [hRM]
    exact Matrix.Commute.isLcrm_mul_of_isLeftCoprime hcomm (by omega) (by omega) hcop
  have h54_in : (![5, 4] : Fin 2 → ℤ) ∈ intParallelepiped R := by
    rw [mem_intParallelepiped_iff_exists]
    refine ⟨![5 / 8, 1 / 8], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · ext i; fin_cases i <;> simp [R, Matrix.mulVec, dotProduct] <;> norm_num
  have h23_in : (![2, 3] : Fin 2 → ℤ) ∈ intParallelepiped M₁ := by
    rw [mem_intParallelepiped_iff_exists]
    refine ⟨![7 / 8, 3 / 8], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · ext i; fin_cases i <;> simp [M₁, Matrix.mulVec, dotProduct] <;> norm_num
  have hfold_54 : foldingVec M₁ ![5, 4] = ![0, 1] :=
    (eq_foldingVec_and_intRemainder_of_mem (by omega) h23_in (by decide : ![5, 4] =
      M₁ *ᵥ ![0, 1] + ![2, 3])).1.symm
  have h54_not_rob : ¬ InRobustRange M₁ R ![5, 4] := by
    rw [inRobustRange_iff_foldingVec_mem (by omega) hRM, hfold_54,
      mem_intParallelepiped_iff_exists]
    rintro ⟨x, hx, hmul⟩
    have h0 : x 0 + 2 * x 1 = 0 := by
      simpa [M₂, Matrix.mulVec, dotProduct] using congrFun hmul 0
    have h1 : 2 * x 0 + x 1 = 1 := by
      simpa [M₂, Matrix.mulVec, dotProduct] using congrFun hmul 1
    have hx1 := (hx 1).1
    linarith
  have h109_not_in : (![10, 9] : Fin 2 → ℤ) ∉ intParallelepiped R := by
    rw [mem_intParallelepiped_iff_exists]
    rintro ⟨x, hx, hmul⟩
    have h0 : 7 * x 0 + 5 * x 1 = 10 := by
      simpa [R, Matrix.mulVec, dotProduct] using congrFun hmul 0
    have h1 : 5 * x 0 + 7 * x 1 = 9 := by
      simpa [R, Matrix.mulVec, dotProduct] using congrFun hmul 1
    have hx0 := (hx 0).2
    linarith
  have h21_in : (![2, 1] : Fin 2 → ℤ) ∈ intParallelepiped M₁ := by
    rw [mem_intParallelepiped_iff_exists]
    refine ⟨![1 / 8, 5 / 8], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · ext i; fin_cases i <;> simp [M₁, Matrix.mulVec, dotProduct] <;> norm_num
  have hfold_109 : foldingVec M₁ ![10, 9] = ![2, 2] :=
    (eq_foldingVec_and_intRemainder_of_mem (by omega) h21_in (by decide : ![10, 9] =
      M₁ *ᵥ ![2, 2] + ![2, 1])).1.symm
  have h109_rob : InRobustRange M₁ R ![10, 9] := by
    rw [inRobustRange_iff_foldingVec_mem (by omega) hRM, hfold_109,
      mem_intParallelepiped_iff_exists]
    refine ⟨![2 / 3, 2 / 3], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · ext i; fin_cases i <;> simp [M₂, Matrix.mulVec, dotProduct] <;> norm_num
  exact ⟨hRM, hlcrm, ⟨h54_in, hfold_54, h54_not_rob⟩, ⟨h109_not_in, hfold_109, h109_rob⟩⟩

end Papers.arxiv_2311_11804
