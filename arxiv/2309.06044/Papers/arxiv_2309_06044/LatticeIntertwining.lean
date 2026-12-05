module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06044.HierarchyRepresentations

/-!
# Scarf II Global 2D Lattice Intertwining and Algebra/Lattice Witness

Formalization of the integer-indexed 2D lattice intertwining operators moving
$(\alpha, \beta) \mapsto (\alpha + 2ki, \beta + 2m)$ ($k, m \in \mathbb{Z}$) across the Scarf II
hierarchy (Section 3.3 and Section 4, lines 451–488, and Figure 5 `table1.pdf`) together with the
combined Section 3/4 intended-domain benchmark witness at $(\alpha, \beta) = (3, 34/5 = 6.8)$ in
Acar, Acevedo, and Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **1D & 2D integer-indexed lattice shifts**: `realLatticeStepPos`, `realLatticeStepPos_zero`,
  `realLatticeStepPos_succ`, `realLatticeStepNeg`, `realLatticeStepNeg_zero`,
  `realLatticeStepNeg_succ`, `realLatticeShift`, `realLatticeShift_mul_scarfHamiltonian`,
  `complexLatticeStepPos`, `complexLatticeStepPos_zero`, `complexLatticeStepPos_succ`,
  `complexLatticeStepNeg`, `complexLatticeStepNeg_zero`, `complexLatticeStepNeg_succ`,
  `complexLatticeShift`, `complexLatticeShift_mul_scarfHamiltonian`, `latticeShiftOp`,
  `latticeShiftOp_def`, `latticeShiftOp_mul_scarfHamiltonian`.
* **Combined algebra & lattice witness**: `scarf_benchmark_algebra_and_lattice`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, Figure 5 (`\label{figuras5}`,
  `table1.pdf`) and lines 461–488: 2D lattice $(\alpha + 2ki, \beta + 2m)$ linking by products of
  real and complex shift operators (`realLatticeShift`, `complexLatticeShift`, `latticeShiftOp`,
  `latticeShiftOp_mul_scarfHamiltonian`, `scarf_benchmark_algebra_and_lattice`).

## Formalization Notes

None (see `AdjointsAndLattice.lean` for Section 3.3 Eq. `\label{vgim2}` and $\mathcal{PT}$-symmetry
errata).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2309_06044

/-! ### 1. Global 2D Lattice Intertwining Operators -/

/-- Natural-number step operator along the positive real parameter axis
$\beta \mapsto \beta + 2m$. -/
noncomputable def realLatticeStepPos (α β : ℂ) : ℕ → Module.End ℂ SmoothFun
  | 0 => 1
  | m + 1 => realShiftPlus α (β + 2 * ((m + 1 : ℕ) : ℂ)) * realLatticeStepPos α β m

/-- Base case $m = 0$ of `realLatticeStepPos`. -/
@[simp, grind =] theorem realLatticeStepPos_zero (α β : ℂ) : realLatticeStepPos α β 0 = 1 := by
  unfold realLatticeStepPos; rfl

/-- Step recurrence for `realLatticeStepPos`. -/
@[simp, grind =] theorem realLatticeStepPos_succ (α β : ℂ) (m : ℕ) :
    realLatticeStepPos α β (m + 1) =
      realShiftPlus α (β + 2 * ((m + 1 : ℕ) : ℂ)) * realLatticeStepPos α β m := by
  rw [realLatticeStepPos.eq_2]

private lemma realLatticeStepPos_mul_scarfHamiltonian (α β : ℂ) (m : ℕ) :
    realLatticeStepPos α β m * scarfHamiltonian α β =
      scarfHamiltonian α (β + 2 * (m : ℂ)) * realLatticeStepPos α β m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [realLatticeStepPos_succ, mul_assoc, ih, ← mul_assoc]
    have hstep := realShiftPlus_mul_scarfHamiltonian α (β + 2 * ((k + 1 : ℕ) : ℂ))
    have harg : β + 2 * ((k + 1 : ℕ) : ℂ) - 2 = β + 2 * (k : ℂ) := by push_cast; ring
    rw [harg] at hstep
    rw [hstep, mul_assoc]

/-- Natural-number step operator along the negative real parameter axis
$\beta \mapsto \beta - 2m$. -/
noncomputable def realLatticeStepNeg (α β : ℂ) : ℕ → Module.End ℂ SmoothFun
  | 0 => 1
  | m + 1 => realShiftMinus α (β - 2 * (m : ℂ)) * realLatticeStepNeg α β m

/-- Base case $m = 0$ of `realLatticeStepNeg`. -/
@[simp, grind =] theorem realLatticeStepNeg_zero (α β : ℂ) : realLatticeStepNeg α β 0 = 1 := by
  unfold realLatticeStepNeg; rfl

/-- Step recurrence for `realLatticeStepNeg`. -/
@[simp, grind =] theorem realLatticeStepNeg_succ (α β : ℂ) (m : ℕ) :
    realLatticeStepNeg α β (m + 1) =
      realShiftMinus α (β - 2 * (m : ℂ)) * realLatticeStepNeg α β m := by
  rw [realLatticeStepNeg.eq_2]

private lemma realLatticeStepNeg_mul_scarfHamiltonian (α β : ℂ) (m : ℕ) :
    realLatticeStepNeg α β m * scarfHamiltonian α β =
      scarfHamiltonian α (β - 2 * (m : ℂ)) * realLatticeStepNeg α β m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [realLatticeStepNeg_succ, mul_assoc, ih, ← mul_assoc]
    have hstep := realShiftMinus_mul_scarfHamiltonian α (β - 2 * (k : ℂ))
    have harg : β - 2 * (k : ℂ) - 2 = β - 2 * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [harg] at hstep
    rw [hstep, mul_assoc]

/-- Integer-indexed shift operator moving $\beta \mapsto \beta + 2m$ ($m \in \mathbb{Z}$) on
`SmoothFun`. -/
noncomputable def realLatticeShift (α β : ℂ) : ℤ → Module.End ℂ SmoothFun
  | Int.ofNat m => realLatticeStepPos α β m
  | Int.negSucc m => realLatticeStepNeg α β (m + 1)

/-- Horizontal intertwining identity
`realLatticeShift α β m * scarfHamiltonian α β =
scarfHamiltonian α (β + 2m) * realLatticeShift α β m` for all $m \in \mathbb{Z}$. -/
theorem realLatticeShift_mul_scarfHamiltonian (α β : ℂ) (m : ℤ) :
    realLatticeShift α β m * scarfHamiltonian α β =
      scarfHamiltonian α (β + 2 * (m : ℂ)) * realLatticeShift α β m := by
  cases m with
  | ofNat m => simpa [realLatticeShift] using realLatticeStepPos_mul_scarfHamiltonian α β m
  | negSucc m =>
    have harg : β + 2 * ((Int.negSucc m : ℤ) : ℂ) = β - 2 * ((m + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [harg]
    simpa [realLatticeShift] using realLatticeStepNeg_mul_scarfHamiltonian α β (m + 1)

/-- Natural-number step operator along the positive imaginary axis $\alpha \mapsto \alpha + 2ki$. -/
noncomputable def complexLatticeStepPos (α β : ℂ) : ℕ → Module.End ℂ SmoothFun
  | 0 => 1
  | k + 1 => complexShiftPlus (α + 2 * ((k + 1 : ℕ) : ℂ) * Complex.I) β *
      complexLatticeStepPos α β k

/-- Base case $k = 0$ of `complexLatticeStepPos`. -/
@[simp, grind =] theorem complexLatticeStepPos_zero (α β : ℂ) :
    complexLatticeStepPos α β 0 = 1 := by
  unfold complexLatticeStepPos; rfl

/-- Step recurrence for `complexLatticeStepPos`. -/
@[simp, grind =] theorem complexLatticeStepPos_succ (α β : ℂ) (k : ℕ) :
    complexLatticeStepPos α β (k + 1) =
      complexShiftPlus (α + 2 * ((k + 1 : ℕ) : ℂ) * Complex.I) β *
        complexLatticeStepPos α β k := by
  rw [complexLatticeStepPos.eq_2]

private lemma complexLatticeStepPos_mul_scarfHamiltonian (α β : ℂ) (k : ℕ) :
    complexLatticeStepPos α β k * scarfHamiltonian α β =
      scarfHamiltonian (α + 2 * (k : ℂ) * Complex.I) β * complexLatticeStepPos α β k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [complexLatticeStepPos_succ, mul_assoc, ih, ← mul_assoc]
    have hstep := complexShiftPlus_mul_scarfHamiltonian
      (α + 2 * ((m + 1 : ℕ) : ℂ) * Complex.I) β
    have harg : α + 2 * ((m + 1 : ℕ) : ℂ) * Complex.I - 2 * Complex.I =
        α + 2 * (m : ℂ) * Complex.I := by push_cast; ring
    rw [harg] at hstep
    rw [hstep, mul_assoc]

/-- Natural-number step operator along the negative imaginary axis $\alpha \mapsto \alpha - 2ki$. -/
noncomputable def complexLatticeStepNeg (α β : ℂ) : ℕ → Module.End ℂ SmoothFun
  | 0 => 1
  | k + 1 => complexShiftMinus (α - 2 * (k : ℂ) * Complex.I) β * complexLatticeStepNeg α β k

/-- Base case $k = 0$ of `complexLatticeStepNeg`. -/
@[simp, grind =] theorem complexLatticeStepNeg_zero (α β : ℂ) :
    complexLatticeStepNeg α β 0 = 1 := by
  unfold complexLatticeStepNeg; rfl

/-- Step recurrence for `complexLatticeStepNeg`. -/
@[simp, grind =] theorem complexLatticeStepNeg_succ (α β : ℂ) (k : ℕ) :
    complexLatticeStepNeg α β (k + 1) =
      complexShiftMinus (α - 2 * (k : ℂ) * Complex.I) β * complexLatticeStepNeg α β k := by
  rw [complexLatticeStepNeg.eq_2]

private lemma complexLatticeStepNeg_mul_scarfHamiltonian (α β : ℂ) (k : ℕ) :
    complexLatticeStepNeg α β k * scarfHamiltonian α β =
      scarfHamiltonian (α - 2 * (k : ℂ) * Complex.I) β * complexLatticeStepNeg α β k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [complexLatticeStepNeg_succ, mul_assoc, ih, ← mul_assoc]
    have hstep := complexShiftMinus_mul_scarfHamiltonian (α - 2 * (m : ℂ) * Complex.I) β
    have harg : α - 2 * (m : ℂ) * Complex.I - 2 * Complex.I =
        α - 2 * ((m + 1 : ℕ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg] at hstep
    rw [hstep, mul_assoc]

/-- Integer-indexed shift operator moving $\alpha \mapsto \alpha + 2ki$ ($k \in \mathbb{Z}$) on
`SmoothFun`. -/
noncomputable def complexLatticeShift (α β : ℂ) : ℤ → Module.End ℂ SmoothFun
  | Int.ofNat k => complexLatticeStepPos α β k
  | Int.negSucc k => complexLatticeStepNeg α β (k + 1)

/-- Vertical intertwining identity
`complexLatticeShift α β k * scarfHamiltonian α β =
scarfHamiltonian (α + 2ki) β * complexLatticeShift α β k` for all $k \in \mathbb{Z}$. -/
theorem complexLatticeShift_mul_scarfHamiltonian (α β : ℂ) (k : ℤ) :
    complexLatticeShift α β k * scarfHamiltonian α β =
      scarfHamiltonian (α + 2 * (k : ℂ) * Complex.I) β * complexLatticeShift α β k := by
  cases k with
  | ofNat k => simpa [complexLatticeShift] using complexLatticeStepPos_mul_scarfHamiltonian α β k
  | negSucc k =>
    have harg : α + 2 * ((Int.negSucc k : ℤ) : ℂ) * Complex.I =
        α - 2 * ((k + 1 : ℕ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    simpa [complexLatticeShift] using complexLatticeStepNeg_mul_scarfHamiltonian α β (k + 1)

/-- Global 2D lattice shift operator moving $(\alpha, \beta) \mapsto (\alpha + 2ki, \beta + 2m)$
for arbitrary $k, m \in \mathbb{Z}$ by composing complex and real shift steps. -/
noncomputable def latticeShiftOp (α β : ℂ) (k m : ℤ) : Module.End ℂ SmoothFun :=
  complexLatticeShift α (β + 2 * (m : ℂ)) k * realLatticeShift α β m

/-- Definitional formula for `latticeShiftOp`. -/
theorem latticeShiftOp_def (α β : ℂ) (k m : ℤ) :
    latticeShiftOp α β k m =
      complexLatticeShift α (β + 2 * (m : ℂ)) k * realLatticeShift α β m := by rfl

/-- Universal 2D lattice intertwining relation connecting `scarfHamiltonian α β` to
`scarfHamiltonian (α + 2ki) (β + 2m)` for all $\alpha, \beta \in \mathbb{C}$ and
$k, m \in \mathbb{Z}$. -/
theorem latticeShiftOp_mul_scarfHamiltonian (α β : ℂ) (k m : ℤ) :
    latticeShiftOp α β k m * scarfHamiltonian α β =
      scarfHamiltonian (α + 2 * (k : ℂ) * Complex.I) (β + 2 * (m : ℂ)) *
        latticeShiftOp α β k m := by
  rw [latticeShiftOp_def, mul_assoc, realLatticeShift_mul_scarfHamiltonian, ← mul_assoc,
    complexLatticeShift_mul_scarfHamiltonian, mul_assoc]

/-! ### 2. Combined Potential-Algebra & Lattice Intended-Domain Witness -/

/-- Benchmark synthesis at $(\alpha, \beta) = (3, 34/5)$ (mirroring $(\alpha, \beta) = (3, 6.8)$
of the paper):
1. `totalPotentialLieAlg` has real dimension $6$ and commutes elementwise with
   `hierarchyHamiltonian`;
2. every state $n \in \mathbb{N}$ of both the lowest-bounded ladder at $(3, 34/5)$ and the
   mirror upper-bounded ladder at $(-3, -34/5)$ is nonzero, belongs to
   $L^2(\mathbb{R}) \cap H^1(\mathbb{R})$, and carries Hamiltonian eigenvalue $-841/25$ and
   Casimir eigenvalue $-204/25$;
3. every off-axis lattice site $(3 + 2ki, 34/5 + 2m)$ ($k \neq 0$) has a non-real,
   non-$\mathcal{PT}$-symmetric potential whose Hamiltonian nonetheless intertwines with
   `scarfHamiltonian 3 (34/5)` via `latticeShiftOp 3 (34/5) k m`. -/
theorem scarf_benchmark_algebra_and_lattice :
    Module.finrank ℝ totalPotentialLieAlg = 6 ∧
      (∀ X ∈ totalPotentialLieAlg, ⁅hierarchyHamiltonian, X⁆ = 0) ∧
      (∀ n : ℕ,
        hierarchyEigenstate 3 (((34 / 5 : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) n 1 ≠ 0 ∧
        MemLp (scarfEigenfun 3 (((34 / 5 : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) n 1).val 2 volume ∧
        MemLp (deriv (scarfEigenfun 3 (((34 / 5 : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) n 1).val) 2 volume ∧
        hierarchyHamiltonian (hierarchyEigenstate 3 (((34 / 5 : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) n 1) =
          (-841 / 25 : ℂ) • hierarchyEigenstate 3 (((34 / 5 : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) n 1 ∧
        realCasimir (hierarchyEigenstate 3 (((34 / 5 : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) n 1) =
          (-204 / 25 : ℂ) • hierarchyEigenstate 3 (((34 / 5 : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) n 1 ∧
        hierarchyLeftEigenstate (-3) (((-(34 / 5 : ℝ) - 2 * (n : ℝ) : ℝ) : ℂ)) n 1 ≠ 0 ∧
        MemLp
          (scarfLeftEigenfun (-3) (((-(34 / 5 : ℝ) - 2 * (n : ℝ) : ℝ) : ℂ)) n 1).val 2 volume ∧
        MemLp (deriv
          (scarfLeftEigenfun (-3) (((-(34 / 5 : ℝ) - 2 * (n : ℝ) : ℝ) : ℂ)) n 1).val) 2 volume ∧
        hierarchyHamiltonian
            (hierarchyLeftEigenstate (-3) (((-(34 / 5 : ℝ) - 2 * (n : ℝ) : ℝ) : ℂ)) n 1) =
          (-841 / 25 : ℂ) •
            hierarchyLeftEigenstate (-3) (((-(34 / 5 : ℝ) - 2 * (n : ℝ) : ℝ) : ℂ)) n 1 ∧
        realCasimir
            (hierarchyLeftEigenstate (-3) (((-(34 / 5 : ℝ) - 2 * (n : ℝ) : ℝ) : ℂ)) n 1) =
          (-204 / 25 : ℂ) •
            hierarchyLeftEigenstate (-3) (((-(34 / 5 : ℝ) - 2 * (n : ℝ) : ℝ) : ℂ)) n 1) ∧
      (∀ k m : ℤ, k ≠ 0 →
        ¬ (∀ x : ℝ, (scarfPotential ((3 : ℂ) + 2 * (k : ℂ) * Complex.I)
            (((34 / 5 : ℝ) : ℂ) + 2 * (m : ℂ)) x).im = 0) ∧
        ¬ IsPTSymmetric (scarfPotential ((3 : ℂ) + 2 * (k : ℂ) * Complex.I)
            (((34 / 5 : ℝ) : ℂ) + 2 * (m : ℂ))) ∧
        latticeShiftOp 3 ((34 / 5 : ℝ) : ℂ) k m * scarfHamiltonian 3 ((34 / 5 : ℝ) : ℂ) =
          scarfHamiltonian ((3 : ℂ) + 2 * (k : ℂ) * Complex.I)
            (((34 / 5 : ℝ) : ℂ) + 2 * (m : ℂ)) * latticeShiftOp 3 ((34 / 5 : ℝ) : ℂ) k m) := by
  refine ⟨finrank_totalPotentialLieAlg,
    fun X hX ↦ lie_hierarchyHamiltonian_eq_zero_of_mem_totalPotentialLieAlg hX, fun n ↦ ?_,
    fun k m hk ↦ ?_⟩
  · obtain ⟨hne₁, hL2₁, hH1₁⟩ :=
      lowestLadder_ne_zero_and_regular (3 : ℂ) (β := (34 / 5 : ℝ)) (by norm_num) one_ne_zero n
    obtain ⟨hne₂, hL2₂, hH1₂⟩ :=
      upperLadder_ne_zero_and_regular (-3 : ℂ) (βtilde := -(34 / 5 : ℝ)) (by norm_num)
        one_ne_zero n
    have hcast₁ : (((34 / 5 : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) = (34 / 5 : ℂ) + 2 * (n : ℂ) := by
      push_cast; ring
    have hcast₂ : (((-(34 / 5 : ℝ) - 2 * (n : ℝ) : ℝ) : ℂ)) = -(34 / 5 : ℂ) - 2 * (n : ℂ) := by
      push_cast; ring
    have hH₁ := hierarchyHamiltonian_lowestLadder (3 : ℂ) (34 / 5 : ℂ) n 1
    have hC₁ := realCasimir_lowestLadder (3 : ℂ) (34 / 5 : ℂ) n 1
    have ⟨hH₂, hC₂, _⟩ := mirror_ladder_eigenvalues_eq (3 : ℂ) (34 / 5 : ℂ) n 1
    rw [show -((34 / 5 : ℂ) - 1) ^ 2 = (-841 / 25 : ℂ) by norm_num] at hH₁ hH₂
    rw [show -((34 / 5 : ℂ) / 2) * ((34 / 5 : ℂ) / 2 - 1) = (-204 / 25 : ℂ) by norm_num]
      at hC₁ hC₂
    rw [← hcast₁] at hH₁ hC₁
    rw [← hcast₂] at hH₂ hC₂
    exact ⟨hne₁, hL2₁, hH1₁, hH₁, hC₁, hne₂, hL2₂, hH1₂, hH₂, hC₂⟩
  · refine ⟨fun him ↦ ?_, fun hpt ↦ ?_,
      latticeShiftOp_mul_scarfHamiltonian 3 ((34 / 5 : ℝ) : ℂ) k m⟩
    · have him' : ∀ x : ℝ, (scarfPotential (((3 : ℝ) : ℂ) + 2 * (k : ℂ) * Complex.I)
          (((34 / 5 : ℝ) : ℂ) + 2 * (m : ℂ)) x).im = 0 := by simpa using him
      rcases (scarfPotential_lattice_im_eq_zero_iff 3 (34 / 5) k m).mp him' with rfl | ⟨h3, _⟩
      · exact hk rfl
      · norm_num at h3
    · have hpt' : IsPTSymmetric (scarfPotential (((3 : ℝ) : ℂ) + 2 * (k : ℂ) * Complex.I)
          (((34 / 5 : ℝ) : ℂ) + 2 * (m : ℂ))) := by simpa using hpt
      rcases (isPTSymmetric_scarfPotential_lattice_iff 3 (34 / 5) k m).mp hpt'
        with h3 | ⟨rfl, _⟩
      · norm_num at h3
      · exact hk rfl

end Papers.arxiv_2309_06044
