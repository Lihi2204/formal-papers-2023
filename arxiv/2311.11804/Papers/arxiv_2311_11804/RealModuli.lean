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

public import Papers.arxiv_2311_11804.ExactMdCrt
public import Papers.arxiv_2311_11804.ReferenceRange

/-!
# Real-Moduli Multidimensional Chinese Remainder Reconstruction

This module generalizes robust multidimensional Chinese remainder reconstruction from integer
vectors and integer moduli to real vectors `m : Fin D → ℝ` and real-scaled moduli
`M_real * intMatToReal (Ψ i)` under standard Lean axioms, establishing: (1) the shifted
`fundamentalParallelepiped` tiling of `Fin D → ℝ`; (2) `realModulus`, `realPerturbedRem`, the
inverse remainder-difference identity, pairwise GCLD lattice membership, GCLD quotient
coordinates, modular congruences, and all three characterizations of `InRealRobustRange`; and
(3) the real reconstruction algorithm (`realLatticeCoeff`, `IsRealAlgo1CvpChoice`,
`realAlgo1FromCvpTerms`, `realAlgo1CvpVec`, `realAlgo1Terms`, `realRobustAvgEst`, `realAlgo1Est`),
`sec5_cor_iff_uniqueClosest`, `sec5_cor_of_error_lt`, and `sec5_real_nonvacuity_witness`.

## Main declarations

* `Papers.arxiv_2311_11804.iUnion_add_realLattice_fundamentalParallelepiped`,
  `Papers.arxiv_2311_11804.disjoint_add_fundamentalParallelepiped_of_ne`: shifted fundamental
  parallelepiped partition of `Fin D → ℝ`.
* `Papers.arxiv_2311_11804.realModulus`, `Papers.arxiv_2311_11804.realPerturbedRem`,
  `Papers.arxiv_2311_11804.realRemainder_sub_eq_and_mem_gcld`,
  `Papers.arxiv_2311_11804.gcld_inv_realRemainder_sub_eq`,
  `Papers.arxiv_2311_11804.InRealRobustRange`,
  `Papers.arxiv_2311_11804.inRealRobustRange_iff_mulVec_mem_fundamentalParallelepiped`,
  `Papers.arxiv_2311_11804.inRealRobustRange_iff_realFoldingVec_mem`,
  `Papers.arxiv_2311_11804.inRealRobustRange_iff_inv_mulVec_mem`: real moduli and range API.
* `Papers.arxiv_2311_11804.realLatticeCoeff`, `Papers.arxiv_2311_11804.IsRealAlgo1CvpChoice`,
  `Papers.arxiv_2311_11804.realAlgo1FromCvpTerms`, `Papers.arxiv_2311_11804.realAlgo1CvpVec`,
  `Papers.arxiv_2311_11804.realAlgo1Terms`, `Papers.arxiv_2311_11804.realRobustAvgEst`,
  `Papers.arxiv_2311_11804.realAlgo1Est`,
  `Papers.arxiv_2311_11804.sec5_cor_iff_uniqueClosest`,
  `Papers.arxiv_2311_11804.sec5_cor_of_error_lt`,
  `Papers.arxiv_2311_11804.sec5_real_nonvacuity_witness`: real robust MD-CRT algorithm, main
  theorems, and `2 × 2` non-vacuity witness.

## Source correspondence

Corresponds to `two-column.tex`, Section `\label{sec5}`:
* Lines 881–891: `iUnion_add_realLattice_fundamentalParallelepiped`,
  `disjoint_add_fundamentalParallelepiped_of_ne`, `realModulus`,
  `eq_realFoldingVec_and_realRemainder_realModulus`.
* Lines 892–941:
  `realPerturbedRem`, `realRemainder_sub_eq_and_mem_gcld`, `gcld_inv_realRemainder_sub_eq`,
  `modCongr_realFoldingVec_sub`, `InRealRobustRange`,
  `inRealRobustRange_iff_mulVec_mem_fundamentalParallelepiped`,
  `inRealRobustRange_iff_realFoldingVec_mem`, `inRealRobustRange_iff_inv_mulVec_mem`.
* Lines 919–962 (real algorithm and Corollary at lines 943–962): `realLatticeCoeff`,
  `IsRealAlgo1CvpChoice`, `realAlgo1FromCvpTerms`, `realAlgo1FromCvpTerms_eq_cascaded`,
  `realAlgo1CvpVec`, `realAlgo1Terms`, `realRobustAvgEst`, `realAlgo1Est`,
  `sec5_cor_iff_uniqueClosest`, `maxMinDistOn_div_four_pos`, `sec5_cor_of_error_lt`,
  `sec5_real_nonvacuity_witness`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_11804

open Set
open scoped Matrix

/-! ### Section 1: Shifted fundamental parallelepiped tiling of `ℝ^D` -/

/-- Lattice translates of `fundamentalParallelepiped A` over `realLattice A` cover `Fin D → ℝ`. -/
theorem iUnion_add_realLattice_fundamentalParallelepiped {D : ℕ}
    {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.det ≠ 0) :
    (⋃ v ∈ realLattice A, (fun r ↦ v + r) '' fundamentalParallelepiped A) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun m ↦ Set.mem_iUnion₂.mpr
    ⟨A *ᵥ intVecToReal (realFoldingVec A m), mulVec_intVecToReal_mem_realLattice A _,
      realRemainder A m, realRemainder_mem_fundamentalParallelepiped hA m,
      mulVec_realFoldingVec_add_realRemainder A m⟩

/-- Distinct lattice translates of `fundamentalParallelepiped A` are disjoint when `A.det ≠ 0`. -/
theorem disjoint_add_fundamentalParallelepiped_of_ne {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.det ≠ 0) {v₁ v₂ : Fin D → ℝ} (hv₁ : v₁ ∈ realLattice A) (hv₂ : v₂ ∈ realLattice A)
    (hne : v₁ ≠ v₂) :
    Disjoint ((fun r ↦ v₁ + r) '' fundamentalParallelepiped A)
      ((fun r ↦ v₂ + r) '' fundamentalParallelepiped A) := by
  refine Set.disjoint_left.mpr fun m ⟨r₁, hr₁, hm₁⟩ ⟨r₂, hr₂, hm₂⟩ ↦ ?_
  rcases mem_realLattice_iff.mp hv₁ with ⟨n₁, rfl⟩
  rcases mem_realLattice_iff.mp hv₂ with ⟨n₂, rfl⟩
  have hn₁ := (eq_realFoldingVec_and_realRemainder_of_mem hA hr₁ hm₁.symm).1
  have hn₂ := (eq_realFoldingVec_and_realRemainder_of_mem hA hr₂ hm₂.symm).1
  exact hne (by rw [hn₁, hn₂])

/-! ### Section 2: Real-scaled moduli, difference lattice, and dynamic range equivalences -/

/-- Real-scaled modulus matrix `M_real * intMatToReal Ψ`. -/
def realModulus {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Matrix (Fin D) (Fin D) ℤ) : Matrix (Fin D) (Fin D) ℝ := M_real * intMatToReal Ψ

/-- Definitional equation for `realModulus`. -/
theorem realModulus_def {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Matrix (Fin D) (Fin D) ℤ) : realModulus M_real Ψ = M_real * intMatToReal Ψ := by rfl

/-- Nonsingularity of `realModulus M_real Ψ` when `M_real.det ≠ 0` and `Ψ.det ≠ 0`. -/
theorem realModulus_det_ne_zero {D : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    {Ψ : Matrix (Fin D) (Fin D) ℤ} (hM : M_real.det ≠ 0) (hΨ : Ψ.det ≠ 0) :
    (realModulus M_real Ψ).det ≠ 0 := by
  rw [realModulus_def, Matrix.det_mul, intMatToReal_det]
  exact mul_ne_zero hM (Int.cast_ne_zero.mpr hΨ)

private lemma realModulus_mulVec_intVecToReal {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Matrix (Fin D) (Fin D) ℤ) (n : Fin D → ℤ) :
    realModulus M_real Ψ *ᵥ intVecToReal n = M_real *ᵥ intVecToReal (Ψ *ᵥ n) := by
  rw [realModulus_def, ← Matrix.mulVec_mulVec, intMatToReal_mulVec_intVecToReal]

/-- Uniqueness of the real-modulus folding vector and remainder representation. -/
theorem eq_realFoldingVec_and_realRemainder_realModulus {D : ℕ}
    {M_real : Matrix (Fin D) (Fin D) ℝ} {Ψ : Matrix (Fin D) (Fin D) ℤ}
    (hM : M_real.det ≠ 0) (hΨ : Ψ.det ≠ 0) {m : Fin D → ℝ} {n : Fin D → ℤ} {r : Fin D → ℝ}
    (hr : r ∈ fundamentalParallelepiped (realModulus M_real Ψ))
    (hm : m = M_real *ᵥ intVecToReal (Ψ *ᵥ n) + r) :
    n = realFoldingVec (realModulus M_real Ψ) m ∧ r = realRemainder (realModulus M_real Ψ) m := by
  rw [← realModulus_mulVec_intVecToReal] at hm
  exact eq_realFoldingVec_and_realRemainder_of_mem (realModulus_det_ne_zero hM hΨ) hr hm

/-- Erroneous real remainders `r_tilde i = realRemainder (realModulus M_real (Ψ i)) m + Δr i`. -/
noncomputable def realPerturbedRem {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℝ)
    (Δr : Fin L → (Fin D → ℝ)) (i : Fin L) : Fin D → ℝ :=
  realRemainder (realModulus M_real (Ψ i)) m + Δr i

/-- Definitional equation for `realPerturbedRem`. -/
theorem realPerturbedRem_def {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℝ) (Δr : Fin L → (Fin D → ℝ)) :
    realPerturbedRem M_real Ψ m Δr =
      fun i ↦ realRemainder (realModulus M_real (Ψ i)) m + Δr i := by rfl

/-- Evaluation of `realPerturbedRem` at modulus index `i`. -/
@[simp, grind =]
theorem realPerturbedRem_apply {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℝ)
    (Δr : Fin L → (Fin D → ℝ)) (i : Fin L) :
    realPerturbedRem M_real Ψ m Δr i = realRemainder (realModulus M_real (Ψ i)) m + Δr i := by rfl

private lemma realRemainder_sub_eq_mulVec {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ j : Fin L) (m : Fin D → ℝ) :
    realRemainder (realModulus M_real (Ψ j)) m - realRemainder (realModulus M_real (Ψ l₀)) m =
      M_real *ᵥ intVecToReal (Ψ l₀ *ᵥ realFoldingVec (realModulus M_real (Ψ l₀)) m -
        Ψ j *ᵥ realFoldingVec (realModulus M_real (Ψ j)) m) := by
  rw [realRemainder_def, realRemainder_def, realModulus_mulVec_intVecToReal,
    realModulus_mulVec_intVecToReal, intVecToReal_sub, Matrix.mulVec_sub]; abel

/-- Inverse remainder-difference identity and membership of `r_j - r_{l_0}` in the real-scaled
GCLD lattice `realLattice (M_real * intMatToReal G)` whenever `(Ψ l₀).IsGcld (Ψ j) G`. -/
theorem realRemainder_sub_eq_and_mem_gcld {D L : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    (hM : M_real.det ≠ 0) {Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ j : Fin L}
    {G : Matrix (Fin D) (Fin D) ℤ} (hG : (Ψ l₀).IsGcld (Ψ j) G) (m : Fin D → ℝ) :
    M_real⁻¹ *ᵥ (realRemainder (realModulus M_real (Ψ j)) m -
        realRemainder (realModulus M_real (Ψ l₀)) m) =
      intVecToReal (Ψ l₀ *ᵥ realFoldingVec (realModulus M_real (Ψ l₀)) m -
        Ψ j *ᵥ realFoldingVec (realModulus M_real (Ψ j)) m) ∧
      realRemainder (realModulus M_real (Ψ j)) m -
        realRemainder (realModulus M_real (Ψ l₀)) m ∈ realLattice (M_real * intMatToReal G) := by
  rw [realRemainder_sub_eq_mulVec]
  refine ⟨by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_real hM.isUnit, Matrix.one_mulVec], ?_⟩
  rcases Matrix.isGcld_iff.mp hG with ⟨hdiv₁, hdiv₂, _⟩
  rcases Matrix.isLeftDivisor_iff.mp hdiv₁ with ⟨K₁, hK₁⟩
  rcases Matrix.isLeftDivisor_iff.mp hdiv₂ with ⟨K₂, hK₂⟩
  refine mem_realLattice_iff.mpr ⟨K₁ *ᵥ realFoldingVec (realModulus M_real (Ψ l₀)) m -
    K₂ *ᵥ realFoldingVec (realModulus M_real (Ψ j)) m, ?_⟩
  rw [← Matrix.mulVec_mulVec, intMatToReal_mulVec_intVecToReal, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hK₁, ← hK₂]

/-- Left-multiplying `r_j - r_{l_0}` by `(M_real * intMatToReal G)⁻¹` expresses the GCLD quotient
difference `K₁ *ᵥ n_{l_0} - K₂ *ᵥ n_j` when `Ψ l₀ = G * K₁` and `Ψ j = G * K₂`. -/
theorem gcld_inv_realRemainder_sub_eq {D L : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    (hM : M_real.det ≠ 0) {Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ j : Fin L}
    {G K₁ K₂ : Matrix (Fin D) (Fin D) ℤ} (hG : G.det ≠ 0)
    (hK₁ : Ψ l₀ = G * K₁) (hK₂ : Ψ j = G * K₂) (m : Fin D → ℝ) :
    (M_real * intMatToReal G)⁻¹ *ᵥ (realRemainder (realModulus M_real (Ψ j)) m -
        realRemainder (realModulus M_real (Ψ l₀)) m) =
      intVecToReal (K₁ *ᵥ realFoldingVec (realModulus M_real (Ψ l₀)) m -
        K₂ *ᵥ realFoldingVec (realModulus M_real (Ψ j)) m) := by
  have hMG : (M_real * intMatToReal G).det ≠ 0 := by
    rw [Matrix.det_mul, intMatToReal_det]; exact mul_ne_zero hM (Int.cast_ne_zero.mpr hG)
  have hsub : realRemainder (realModulus M_real (Ψ j)) m -
      realRemainder (realModulus M_real (Ψ l₀)) m = (M_real * intMatToReal G) *ᵥ
        intVecToReal (K₁ *ᵥ realFoldingVec (realModulus M_real (Ψ l₀)) m -
          K₂ *ᵥ realFoldingVec (realModulus M_real (Ψ j)) m) := by
    rw [← Matrix.mulVec_mulVec, intMatToReal_mulVec_intVecToReal, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hK₁, ← hK₂, realRemainder_sub_eq_mulVec]
  rw [hsub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMG.isUnit, Matrix.one_mulVec]

/-- Real robust dynamic range `Ψ_ref *ᵥ realFoldingVec (realModulus M_real Ψ_ref) m ∈
intParallelepiped R` for `m : Fin D → ℝ`. -/
def InRealRobustRange {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ_ref R : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℝ) : Prop :=
  Ψ_ref *ᵥ realFoldingVec (realModulus M_real Ψ_ref) m ∈ intParallelepiped R

/-- Definitional equation for `InRealRobustRange`. -/
theorem inRealRobustRange_def {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ_ref R : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℝ) :
    InRealRobustRange M_real Ψ_ref R m =
      (Ψ_ref *ᵥ realFoldingVec (realModulus M_real Ψ_ref) m ∈ intParallelepiped R) := by rfl

/-- Unfolding equivalence for `InRealRobustRange`. -/
@[simp, grind =] theorem inRealRobustRange_iff {D : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    {Ψ_ref R : Matrix (Fin D) (Fin D) ℤ} {m : Fin D → ℝ} :
    InRealRobustRange M_real Ψ_ref R m ↔
      Ψ_ref *ᵥ realFoldingVec (realModulus M_real Ψ_ref) m ∈ intParallelepiped R := Iff.rfl

/-- First dynamic range equivalence via `fundamentalParallelepiped (M_real * intMatToReal R)`. -/
theorem inRealRobustRange_iff_mulVec_mem_fundamentalParallelepiped {D : ℕ}
    {M_real : Matrix (Fin D) (Fin D) ℝ} (hM : M_real.det ≠ 0)
    (Ψ_ref R : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℝ) :
    InRealRobustRange M_real Ψ_ref R m ↔
      M_real *ᵥ intVecToReal (Ψ_ref *ᵥ realFoldingVec (realModulus M_real Ψ_ref) m) ∈
        fundamentalParallelepiped (M_real * intMatToReal R) := by
  rw [inRealRobustRange_iff, mem_intParallelepiped_iff,
    ← mulVec_mem_fundamentalParallelepiped_mul_iff hM]

/-- Second dynamic range equivalence via `intParallelepiped K` when `R = Ψ_ref * K`. -/
theorem inRealRobustRange_iff_realFoldingVec_mem {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    {Ψ_ref R K : Matrix (Fin D) (Fin D) ℤ} (hΨ : Ψ_ref.det ≠ 0) (hR : R = Ψ_ref * K)
    (m : Fin D → ℝ) : InRealRobustRange M_real Ψ_ref R m ↔
      realFoldingVec (realModulus M_real Ψ_ref) m ∈ intParallelepiped K := by
  rw [inRealRobustRange_iff, hR, mulVec_mem_intParallelepiped_mul_iff hΨ]

/-- Third dynamic range equivalence via `realFoldingVec (intMatToReal Ψ_ref) (M_real⁻¹ *ᵥ m)`. -/
theorem inRealRobustRange_iff_inv_mulVec_mem {D : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    (hM : M_real.det ≠ 0) {Ψ_ref R K : Matrix (Fin D) (Fin D) ℤ} (hΨ : Ψ_ref.det ≠ 0)
    (hR : R = Ψ_ref * K) (m : Fin D → ℝ) : InRealRobustRange M_real Ψ_ref R m ↔
      realFoldingVec (intMatToReal Ψ_ref) (M_real⁻¹ *ᵥ m) ∈ intParallelepiped K := by
  rw [inRealRobustRange_iff_realFoldingVec_mem M_real hΨ hR, realModulus_def,
    realFoldingVec_mul hM (intMatToReal_det_ne_zero_iff.mpr hΨ)]

/-! ### Section 3: Real reconstruction algorithm and characterization theorems -/

/-- Integer coordinate vector `n` with `M_real *ᵥ intVecToReal n = v` for `v ∈ realLattice M_real`
(and `0` outside `realLattice M_real`). -/
noncomputable def realLatticeCoeff {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (v : Fin D → ℝ) : Fin D → ℤ :=
  let _ := Classical.propDecidable (v ∈ realLattice M_real)
  if h : v ∈ realLattice M_real then (mem_realLattice_iff.mp h).choose else 0

/-- Definitional equation for `realLatticeCoeff`. -/
theorem realLatticeCoeff_def {D : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) :
    realLatticeCoeff M_real v =
      (let _ := Classical.propDecidable (v ∈ realLattice M_real)
       if h : v ∈ realLattice M_real then (mem_realLattice_iff.mp h).choose else 0) := by rfl

/-- Reconstruction property `M_real *ᵥ intVecToReal (realLatticeCoeff M_real v) = v`. -/
@[simp]
theorem mulVec_realLatticeCoeff {D : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    {v : Fin D → ℝ} (hv : v ∈ realLattice M_real) :
    M_real *ᵥ intVecToReal (realLatticeCoeff M_real v) = v := by
  simp only [realLatticeCoeff_def, hv, ↓reduceDIte]; exact (mem_realLattice_iff.mp hv).choose_spec

/-- Unique determination of `realLatticeCoeff M_real v` when `M_real.det ≠ 0`. -/
theorem realLatticeCoeff_eq_of_mulVec_eq {D : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    (hM : M_real.det ≠ 0) {v : Fin D → ℝ} {n : Fin D → ℤ}
    (hn : M_real *ᵥ intVecToReal n = v) : realLatticeCoeff M_real v = n := by
  have hv : v ∈ realLattice M_real := mem_realLattice_iff.mpr ⟨n, hn⟩
  have hinv := congrArg (M_real⁻¹ *ᵥ ·) ((mulVec_realLatticeCoeff hv).trans hn.symm)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_real hM.isUnit,
    Matrix.one_mulVec, Matrix.one_mulVec] at hinv
  exact intVecToReal_injective hinv

/-- Characterization `realLatticeCoeff M_real v = n ↔ M_real *ᵥ intVecToReal n = v`. -/
theorem realLatticeCoeff_eq_iff {D : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    (hM : M_real.det ≠ 0) {v : Fin D → ℝ} (hv : v ∈ realLattice M_real) (n : Fin D → ℤ) :
    realLatticeCoeff M_real v = n ↔ M_real *ᵥ intVecToReal n = v :=
  ⟨fun h ↦ h ▸ mulVec_realLatticeCoeff hv, realLatticeCoeff_eq_of_mulVec_eq hM⟩

/-- Over `ℝ`, `intVecToReal (realLatticeCoeff M_real v) = M_real⁻¹ *ᵥ v`. -/
theorem intVecToReal_realLatticeCoeff {D : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    (hM : M_real.det ≠ 0) {v : Fin D → ℝ} (hv : v ∈ realLattice M_real) :
    intVecToReal (realLatticeCoeff M_real v) = M_real⁻¹ *ᵥ v := by
  calc intVecToReal (realLatticeCoeff M_real v)
      = M_real⁻¹ *ᵥ (M_real *ᵥ intVecToReal (realLatticeCoeff M_real v)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_real hM.isUnit, Matrix.one_mulVec]
    _ = M_real⁻¹ *ᵥ v := by rw [mulVec_realLatticeCoeff hv]

/-- Congruence system satisfied by `Ψ l₀ *ᵥ realFoldingVec (realModulus M_real (Ψ l₀)) m`. -/
theorem modCongr_realFoldingVec_sub {D L : ℕ} {M_real : Matrix (Fin D) (Fin D) ℝ}
    (hM : M_real.det ≠ 0) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (m : Fin D → ℝ) :
    ModCongr (Ψ l₀) (Ψ l₀ *ᵥ realFoldingVec (realModulus M_real (Ψ l₀)) m) 0 ∧
      ∀ j : Fin L, ModCongr (Ψ j) (Ψ l₀ *ᵥ realFoldingVec (realModulus M_real (Ψ l₀)) m)
        (realLatticeCoeff M_real (realRemainder (realModulus M_real (Ψ j)) m -
          realRemainder (realModulus M_real (Ψ l₀)) m)) := by
  refine ⟨modCongr_zero_iff.mpr (Matrix.mem_intLatticeSubgroup_iff.mpr ⟨_, rfl⟩), fun j ↦ ?_⟩
  have hcoeff := realLatticeCoeff_eq_of_mulVec_eq hM
    (realRemainder_sub_eq_mulVec M_real Ψ l₀ j m).symm
  rw [hcoeff, modCongr_iff, sub_sub_cancel]
  exact Matrix.mem_intLatticeSubgroup_iff.mpr ⟨_, rfl⟩

/-- `v` is a valid family of CVP minimizers in the real-moduli reconstruction algorithm. -/
def IsRealAlgo1CvpChoice {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (r_tilde v : Fin L → (Fin D → ℝ)) : Prop :=
  v l₀ = 0 ∧ ∀ j : Fin L, j ≠ l₀ →
    IsClosestLatticePoint ν (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j)))
      (r_tilde j - r_tilde l₀) (v j)

/-- Definitional equation for `IsRealAlgo1CvpChoice`. -/
theorem isRealAlgo1CvpChoice_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (r_tilde v : Fin L → (Fin D → ℝ)) :
    IsRealAlgo1CvpChoice ν M_real Ψ l₀ r_tilde v =
      (v l₀ = 0 ∧ ∀ j : Fin L, j ≠ l₀ →
        IsClosestLatticePoint ν (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j)))
          (r_tilde j - r_tilde l₀) (v j)) := by rfl

/-- Unfolding equivalence for `IsRealAlgo1CvpChoice`. -/
@[simp, grind =]
theorem isRealAlgo1CvpChoice_iff {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M_real : Matrix (Fin D) (Fin D) ℝ} {Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ}
    {l₀ : Fin L} {r_tilde v : Fin L → (Fin D → ℝ)} :
    IsRealAlgo1CvpChoice ν M_real Ψ l₀ r_tilde v ↔
      v l₀ = 0 ∧ ∀ j : Fin L, j ≠ l₀ →
        IsClosestLatticePoint ν (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j)))
          (r_tilde j - r_tilde l₀) (v j) := Iff.rfl

/-- Invariance of `IsClosestLatticePoint` on `M_real * intMatToReal G` across any GCLD `G`. -/
theorem isClosestLatticePoint_mul_of_isGcld {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) {A B G : Matrix (Fin D) (Fin D) ℤ}
    (hG : A.IsGcld B G) (w p : Fin D → ℝ) :
    IsClosestLatticePoint ν (M_real * intMatToReal G) w p ↔
      IsClosestLatticePoint ν (M_real * intMatToReal (canonicalGcld A B)) w p := by
  simp only [isClosestLatticePoint_iff, realLattice_mul_of_isGcld M_real hG]

/-- Reconstructed integer products `Ψ j *ᵥ n_tilde j` computed from CVP outputs `v` via MD-CRT. -/
noncomputable def realAlgo1FromCvpTerms {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (R : Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (v : Fin L → (Fin D → ℝ)) : Fin L → (Fin D → ℤ) :=
  let w : Fin L → (Fin D → ℤ) := fun j ↦ if j = l₀ then 0 else realLatticeCoeff M_real (v j)
  let ζ := mdCrtSolve Ψ R w
  fun j ↦ if j = l₀ then ζ else ζ - w j

/-- Definitional equation for `realAlgo1FromCvpTerms`. -/
theorem realAlgo1FromCvpTerms_def {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (R : Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (v : Fin L → (Fin D → ℝ)) :
    realAlgo1FromCvpTerms M_real Ψ R l₀ v =
      (let w := fun j ↦ if j = l₀ then 0 else realLatticeCoeff M_real (v j)
       let ζ := mdCrtSolve Ψ R w
       fun j ↦ if j = l₀ then ζ else ζ - w j) := by rfl

/-- Evaluation of `realAlgo1FromCvpTerms` at modulus index `j`. -/
@[simp, grind =]
theorem realAlgo1FromCvpTerms_apply {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (R : Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (v : Fin L → (Fin D → ℝ)) (j : Fin L) :
    realAlgo1FromCvpTerms M_real Ψ R l₀ v j =
      if j = l₀ then
        mdCrtSolve Ψ R (fun i ↦ if i = l₀ then 0 else realLatticeCoeff M_real (v i))
      else
        mdCrtSolve Ψ R (fun i ↦ if i = l₀ then 0 else realLatticeCoeff M_real (v i)) -
          realLatticeCoeff M_real (v j) := by
  rw [realAlgo1FromCvpTerms_def]; split_ifs with hj <;> simp [hj]

/-- Agreement of `realAlgo1FromCvpTerms` with `cascadedMdCrt` on consistent residues. -/
theorem realAlgo1FromCvpTerms_eq_cascaded {D n : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    {Ψ R_seq : Fin (n + 1) → Matrix (Fin D) (Fin D) ℤ}
    {P_seq Q_seq G_seq : Fin n → Matrix (Fin D) (Fin D) ℤ} (hΨ : ∀ i, (Ψ i).det ≠ 0)
    (hR0 : Matrix.IsLcrmFamily (fun _ : Fin 1 ↦ Ψ 0) (R_seq 0))
    (hRstep : ∀ i : Fin n, (R_seq i.castSucc).IsLcrm (Ψ i.succ) (R_seq i.succ))
    (hG : ∀ i : Fin n, (R_seq i.castSucc).IsGcld (Ψ i.succ) (G_seq i))
    (hBez : ∀ i : Fin n, R_seq i.castSucc * P_seq i + Ψ i.succ * Q_seq i = G_seq i)
    (l₀ : Fin (n + 1)) (v : Fin (n + 1) → (Fin D → ℝ))
    (hcons : IsConsistentCongr Ψ (fun j ↦ if j = l₀ then 0 else realLatticeCoeff M_real (v j))) :
    realAlgo1FromCvpTerms M_real Ψ (R_seq (Fin.last n)) l₀ v =
      let w := fun j ↦ if j = l₀ then 0 else realLatticeCoeff M_real (v j)
      let ζ := cascadedMdCrt n R_seq P_seq G_seq w
      fun j ↦ if j = l₀ then ζ else ζ - w j := by
  funext j; have hcasc := cascadedMdCrt_eq_mdCrtSolve hΨ hR0 hRstep hG hBez hcons
  rw [realAlgo1FromCvpTerms_apply]; split_ifs with hj <;> simp [hj, hcasc]

/-- Canonical CVP choice vector `realAlgo1CvpVec` via `closestLatticePoint` for `j ≠ l₀`. -/
noncomputable def realAlgo1CvpVec {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (r_tilde : Fin L → (Fin D → ℝ)) (j : Fin L) : Fin D → ℝ :=
  if j = l₀ then 0 else closestLatticePoint ν
    (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j))) (r_tilde j - r_tilde l₀)

/-- Definitional equation for `realAlgo1CvpVec`. -/
theorem realAlgo1CvpVec_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (r_tilde : Fin L → (Fin D → ℝ)) :
    realAlgo1CvpVec ν M_real Ψ l₀ r_tilde = fun j ↦ if j = l₀ then 0
      else closestLatticePoint ν (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j)))
        (r_tilde j - r_tilde l₀) := by rfl

/-- Evaluation of `realAlgo1CvpVec` at modulus index `j`. -/
@[simp, grind =]
theorem realAlgo1CvpVec_apply {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (r_tilde : Fin L → (Fin D → ℝ)) (j : Fin L) :
    realAlgo1CvpVec ν M_real Ψ l₀ r_tilde j = if j = l₀ then 0
      else closestLatticePoint ν (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j)))
        (r_tilde j - r_tilde l₀) := by rfl

/-- `realAlgo1CvpVec` satisfies `IsRealAlgo1CvpChoice` for definite `ν` and nonsingular inputs. -/
theorem isRealAlgo1CvpChoice_realAlgo1CvpVec {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M_real : Matrix (Fin D) (Fin D) ℝ} (hM : M_real.det ≠ 0)
    {Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ : Fin L} (hΨ₀ : (Ψ l₀).det ≠ 0)
    (r_tilde : Fin L → (Fin D → ℝ)) :
    IsRealAlgo1CvpChoice ν M_real Ψ l₀ r_tilde (realAlgo1CvpVec ν M_real Ψ l₀ r_tilde) := by
  refine ⟨by simp, fun j hj ↦ ?_⟩; simp only [realAlgo1CvpVec_apply, hj, ↓reduceIte]
  refine closestLatticePoint_spec hν ?_ _; rw [Matrix.det_mul, intMatToReal_det]
  exact mul_ne_zero hM (Int.cast_ne_zero.mpr (canonicalGcld_det_ne_zero (Or.inl hΨ₀)))

/-- Concrete reconstructed integer products `Ψ i *ᵥ n_tilde i` produced by `realAlgo1CvpVec`. -/
noncomputable def realAlgo1Terms {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (r_tilde : Fin L → (Fin D → ℝ)) :
    Fin L → (Fin D → ℤ) :=
  realAlgo1FromCvpTerms M_real Ψ R l₀ (realAlgo1CvpVec ν M_real Ψ l₀ r_tilde)

/-- Definitional equation for `realAlgo1Terms`. -/
theorem realAlgo1Terms_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (r_tilde : Fin L → (Fin D → ℝ)) :
    realAlgo1Terms ν M_real Ψ R l₀ r_tilde =
      realAlgo1FromCvpTerms M_real Ψ R l₀ (realAlgo1CvpVec ν M_real Ψ l₀ r_tilde) := by rfl

/-- Averaged estimator `(L : ℝ)⁻¹ • ∑ i, (M_real *ᵥ intVecToReal (terms i) + r_tilde i)`. -/
noncomputable def realRobustAvgEst {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (terms : Fin L → (Fin D → ℤ)) (r_tilde : Fin L → (Fin D → ℝ)) : Fin D → ℝ :=
  (L : ℝ)⁻¹ • ∑ i : Fin L, (M_real *ᵥ intVecToReal (terms i) + r_tilde i)

/-- Definitional equation for `realRobustAvgEst`. -/
theorem realRobustAvgEst_def {D L : ℕ} (M_real : Matrix (Fin D) (Fin D) ℝ)
    (terms : Fin L → (Fin D → ℤ)) (r_tilde : Fin L → (Fin D → ℝ)) :
    realRobustAvgEst M_real terms r_tilde =
      (L : ℝ)⁻¹ • ∑ i : Fin L, (M_real *ᵥ intVecToReal (terms i) + r_tilde i) := by rfl

/-- Full real-moduli robust MD-CRT estimator combining `realAlgo1Terms` and `realRobustAvgEst`. -/
noncomputable def realAlgo1Est {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (r_tilde : Fin L → (Fin D → ℝ)) : Fin D → ℝ :=
  realRobustAvgEst M_real (realAlgo1Terms ν M_real Ψ R l₀ r_tilde) r_tilde

/-- Definitional equation for `realAlgo1Est`. -/
theorem realAlgo1Est_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_real : Matrix (Fin D) (Fin D) ℝ) (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (r_tilde : Fin L → (Fin D → ℝ)) :
    realAlgo1Est ν M_real Ψ R l₀ r_tilde =
      realRobustAvgEst M_real (realAlgo1Terms ν M_real Ψ R l₀ r_tilde) r_tilde := by rfl

private lemma seminorm_sum_le_sum {D : ℕ} {ι : Type*} (ν : Seminorm ℝ (Fin D → ℝ))
    (s : Finset ι) (f : ι → Fin D → ℝ) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
  rw [Finset.sum_insert hat, Finset.sum_insert hat]
  exact (map_add_le_add ν _ _).trans (add_le_add_right ih _)

private lemma seminorm_realRobustAvgEst_sub_le {D L : ℕ} [NeZero L]
    (ν : Seminorm ℝ (Fin D → ℝ)) (M_real : Matrix (Fin D) (Fin D) ℝ)
    (Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℝ)
    {Δr : Fin L → (Fin D → ℝ)} {τ : ℝ} (herr : ∀ i, ν (Δr i) ≤ τ) :
    ν (realRobustAvgEst M_real (fun i ↦ Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m)
        (realPerturbedRem M_real Ψ m Δr) - m) ≤ τ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hterm : ∀ i : Fin L,
      M_real *ᵥ intVecToReal (Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m) +
        realPerturbedRem M_real Ψ m Δr i = m + Δr i := fun i ↦ by
    rw [realPerturbedRem_apply, ← realModulus_mulVec_intVecToReal, ← add_assoc,
      mulVec_realFoldingVec_add_realRemainder]
  have hdiff : realRobustAvgEst M_real
      (fun i ↦ Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m)
      (realPerturbedRem M_real Ψ m Δr) - m = (L : ℝ)⁻¹ • ∑ i : Fin L, Δr i := by
    rw [realRobustAvgEst_def]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hL_pos.ne', one_smul, add_sub_cancel_left]
  rw [hdiff, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)]
  calc (L : ℝ)⁻¹ * ν (∑ i : Fin L, Δr i)
      ≤ (L : ℝ)⁻¹ * ∑ i : Fin L, ν (Δr i) :=
        mul_le_mul_of_nonneg_left (seminorm_sum_le_sum ν .univ Δr) (inv_nonneg.mpr hL_pos.le)
    _ ≤ (L : ℝ)⁻¹ * ∑ _i : Fin L, τ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ herr i) (inv_nonneg.mpr hL_pos.le)
    _ = τ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hL_pos.ne']

/-- Necessary and sufficient CVP uniqueness condition for accurate determination of all folding
products `fun i ↦ Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m` from erroneous real
remainders across all valid CVP choices. -/
theorem sec5_cor_iff_uniqueClosest {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M_real : Matrix (Fin D) (Fin D) ℝ} (hM : M_real.det ≠ 0)
    {Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ} (hΨ : ∀ i, (Ψ i).det ≠ 0)
    {R : Matrix (Fin D) (Fin D) ℤ} (hR : Matrix.IsLcrmFamily Ψ R)
    (l₀ : Fin L) {m : Fin D → ℝ} (hrange : InRealRobustRange M_real (Ψ l₀) R m)
    (Δr : Fin L → (Fin D → ℝ)) :
    (∀ v, IsRealAlgo1CvpChoice ν M_real Ψ l₀ (realPerturbedRem M_real Ψ m Δr) v →
      realAlgo1FromCvpTerms M_real Ψ R l₀ v =
        fun i ↦ Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m) ↔
      (∀ j : Fin L, j ≠ l₀ → IsUniqueClosestLatticePoint ν
        (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j))) (Δr j - Δr l₀) 0) := by
  let r := fun i ↦ realRemainder (realModulus M_real (Ψ i)) m
  let z := fun i ↦ Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m
  let r_tilde := realPerturbedRem M_real Ψ m Δr
  have hr_mem : ∀ j, r j - r l₀ ∈
      realLattice (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j))) := fun j ↦
    (realRemainder_sub_eq_and_mem_gcld hM (isGcld_canonicalGcld (Ψ l₀) (Ψ j)) m).2
  have hrt_sub : ∀ j, r_tilde j - r_tilde l₀ = (r j - r l₀) + (Δr j - Δr l₀) := fun j ↦ by
    dsimp only [r_tilde, r]; rw [realPerturbedRem_apply, realPerturbedRem_apply]; abel
  constructor
  · intro hall k₀ hk₀; by_contra hnot
    have hdet_k₀ : (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ k₀))).det ≠ 0 := by
      rw [Matrix.det_mul, intMatToReal_det]
      exact mul_ne_zero hM (Int.cast_ne_zero.mpr (canonicalGcld_det_ne_zero (Or.inl (hΨ l₀))))
    obtain ⟨h₀, hh₀_ne, hh₀_cvp⟩ :=
      exists_ne_zero_isClosestLatticePoint_of_not_isUnique_zero hν hdet_k₀ hnot
    let v : Fin L → (Fin D → ℝ) := fun j ↦ if j = l₀ then 0
      else if j = k₀ then (r k₀ - r l₀) + h₀ else realAlgo1CvpVec ν M_real Ψ l₀ r_tilde j
    have hv_choice : IsRealAlgo1CvpChoice ν M_real Ψ l₀ r_tilde v := by
      refine ⟨by simp [v], fun j hj ↦ ?_⟩
      by_cases hjk : j = k₀
      · subst hjk; simp only [v, hj, ↓reduceIte]; rw [hrt_sub j]
        exact (isClosestLatticePoint_add_iff (hr_mem j) (Δr j - Δr l₀) h₀).mpr hh₀_cvp
      · simp only [v, hj, hjk, ↓reduceIte]
        exact (isRealAlgo1CvpChoice_realAlgo1CvpVec hν hM (hΨ l₀) r_tilde).2 j hj
    have heq := hall v hv_choice
    let w : Fin L → (Fin D → ℤ) := fun i ↦ if i = l₀ then 0 else realLatticeCoeff M_real (v i)
    by_cases hζ : mdCrtSolve Ψ R w = z l₀
    · have hk := congrFun heq k₀
      simp only [realAlgo1FromCvpTerms_apply, hk₀, ↓reduceIte] at hk
      have hζ' : (mdCrtSolve Ψ R fun i ↦ if i = l₀ then 0 else realLatticeCoeff M_real (v i)) =
          z l₀ := hζ
      rw [hζ'] at hk; change z l₀ - realLatticeCoeff M_real (v k₀) = z k₀ at hk
      have hw_eq : realLatticeCoeff M_real (v k₀) = z l₀ - z k₀ := by rw [← hk, sub_sub_cancel]
      have hvk_eq : v k₀ = (r k₀ - r l₀) + h₀ := by simp [v, hk₀]
      have hvk_lat : v k₀ ∈ realLattice M_real := hvk_eq ▸
        realLattice_mul_intMatToReal_le M_real _
          ((realLattice _).add_mem (hr_mem k₀) (isClosestLatticePoint_iff.mp hh₀_cvp).1)
      have hmul := mulVec_realLatticeCoeff hvk_lat
      rw [hw_eq, ← realRemainder_sub_eq_mulVec M_real Ψ l₀ k₀ m, hvk_eq] at hmul
      exact hh₀_ne (add_left_cancel (hmul.symm.trans (add_zero _).symm))
    · exact hζ (by simpa [realAlgo1FromCvpTerms_apply, w] using congrFun heq l₀)
  · intro huniq v hv
    rcases isRealAlgo1CvpChoice_iff.mp hv with ⟨_, hv_cvp⟩
    have hv_eq : ∀ j, j ≠ l₀ → v j = r j - r l₀ := fun j hj ↦ by
      have hu : IsUniqueClosestLatticePoint ν
          (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j))) (r_tilde j - r_tilde l₀)
          (r j - r l₀) := hrt_sub j ▸
        (isUniqueClosestLatticePoint_add_zero_iff (hr_mem j) (Δr j - Δr l₀)).mpr (huniq j hj)
      exact hu.eq_of_isClosestLatticePoint (hv_cvp j hj)
    let w : Fin L → (Fin D → ℤ) := fun i ↦ if i = l₀ then 0 else realLatticeCoeff M_real (v i)
    have hw_val : ∀ j, w j = z l₀ - z j := fun j ↦ by
      by_cases hj : j = l₀
      · subst hj; simp [w]
      · simp only [w, hj, ↓reduceIte, hv_eq j hj]
        exact realLatticeCoeff_eq_of_mulVec_eq hM
          (realRemainder_sub_eq_mulVec M_real Ψ l₀ j m).symm
    have hcong : ∀ j, ModCongr (Ψ j) (z l₀) (w j) := fun j ↦ by
      rw [hw_val j, modCongr_iff, sub_sub_cancel]
      exact Matrix.mem_intLatticeSubgroup_iff.mpr ⟨_, rfl⟩
    have hζ : mdCrtSolve Ψ R w = z l₀ :=
      mdCrtSolve_eq_of_mem_intParallelepiped hΨ hR (inRealRobustRange_iff.mp hrange) hcong
    funext j; rw [realAlgo1FromCvpTerms_apply]
    have hζ' : (mdCrtSolve Ψ R fun i ↦ if i = l₀ then 0 else realLatticeCoeff M_real (v i)) =
        z l₀ := hζ
    rw [hζ']; split_ifs with hj
    · subst hj; rfl
    · have hwj : realLatticeCoeff M_real (v j) = z l₀ - z j := by simpa [w, hj] using hw_val j
      rw [hwj, sub_sub_cancel]

/-- Strict positivity of `maxMinDistOn ν M_real Ψ Finset.univ / 4` when `D > 0` and `2 ≤ L`. -/
theorem maxMinDistOn_div_four_pos {D L : ℕ} [NeZero D] {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M_real : Matrix (Fin D) (Fin D) ℝ} (hM : M_real.det ≠ 0)
    {Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ} (hL : 2 ≤ L) (hΨ : ∀ i, (Ψ i).det ≠ 0) :
    0 < maxMinDistOn ν M_real Ψ Finset.univ / 4 := by
  let i₀ : Fin L := ⟨0, by omega⟩
  have hcard : 2 ≤ (Finset.univ : Finset (Fin L)).card := by simpa using hL
  obtain ⟨j, _, _, heq⟩ := exists_mem_ne_refMinDistOn_eq ν M_real Ψ
    (erase_nonempty_of_two_le_card hcard i₀)
  have hpair := scaledPairMinDist_pos hν hM (Or.inl (hΨ i₀) : (Ψ i₀).det ≠ 0 ∨ (Ψ j).det ≠ 0)
  have hle := refMinDistOn_le_maxMinDistOn ν M_real Ψ (Finset.mem_univ i₀)
  linarith

/-- Quarter-minimum-distance sufficient condition for robust real-moduli MD-CRT reconstruction. -/
theorem sec5_cor_of_error_lt {D L : ℕ} [NeZero L] {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M_real : Matrix (Fin D) (Fin D) ℝ} (hM : M_real.det ≠ 0)
    {Ψ : Fin L → Matrix (Fin D) (Fin D) ℤ} (hΨ : ∀ i, (Ψ i).det ≠ 0)
    {R : Matrix (Fin D) (Fin D) ℤ} (hR : Matrix.IsLcrmFamily Ψ R)
    {l₀ : Fin L} (hopt : IsOptimalRefOn ν M_real Ψ Finset.univ l₀)
    {m : Fin D → ℝ} (hrange : InRealRobustRange M_real (Ψ l₀) R m)
    {Δr : Fin L → (Fin D → ℝ)} {τ : ℝ} (herr : ∀ i, ν (Δr i) ≤ τ)
    (hτ : τ < maxMinDistOn ν M_real Ψ Finset.univ / 4) :
    maxMinDistOn ν M_real Ψ Finset.univ / 4 = refMinDistOn ν M_real Ψ Finset.univ l₀ / 4 ∧
      (∀ j : Fin L, j ≠ l₀ → IsUniqueClosestLatticePoint ν
        (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j))) (Δr j - Δr l₀) 0) ∧
      realAlgo1Terms ν M_real Ψ R l₀ (realPerturbedRem M_real Ψ m Δr) =
        (fun i ↦ Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m) ∧
      ν (realAlgo1Est ν M_real Ψ R l₀ (realPerturbedRem M_real Ψ m Δr) - m) ≤ τ := by
  have href_eq := (isOptimalRefOn_iff.mp hopt).2
  have huniq : ∀ j : Fin L, j ≠ l₀ → IsUniqueClosestLatticePoint ν
      (M_real * intMatToReal (canonicalGcld (Ψ l₀) (Ψ j))) (Δr j - Δr l₀) 0 := fun j hj ↦ by
    have hle := refMinDistOn_le_scaledPairMinDist ν M_real Ψ (Finset.mem_univ j) hj
    rw [scaledPairMinDist_def] at hle
    exact isUniqueClosestLatticePoint_zero_of_sub_of_le_tau (herr l₀) (herr j) (by linarith)
  have hterms : realAlgo1Terms ν M_real Ψ R l₀ (realPerturbedRem M_real Ψ m Δr) =
      fun i ↦ Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m :=
    realAlgo1Terms_def ν M_real Ψ R l₀ _ ▸
      (sec5_cor_iff_uniqueClosest hν hM hΨ hR l₀ hrange Δr).mpr huniq _
        (isRealAlgo1CvpChoice_realAlgo1CvpVec hν hM (hΨ l₀) _)
  have hest : ν (realAlgo1Est ν M_real Ψ R l₀ (realPerturbedRem M_real Ψ m Δr) - m) ≤ τ := by
    rw [realAlgo1Est_def, hterms]; exact seminorm_realRobustAvgEst_sub_le ν M_real Ψ m herr
  exact ⟨by rw [href_eq], huniq, hterms, hest⟩

/-! ### Section 4: Concrete two-dimensional real-moduli non-vacuity witness -/

private lemma int_quad_form_ge_five {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    5 ≤ (3 * a + b) ^ 2 + 4 * b ^ 2 := by
  by_cases hb0 : b = 0
  · subst hb0; have ha : a ≤ -1 ∨ 1 ≤ a := by rcases hne with ha | hb <;> omega
    rcases ha with hle | hge <;> nlinarith
  · by_cases hb1 : b = 1 ∨ b = -1
    · rcases hb1 with rfl | rfl
      · rcases (by omega : 3 * a + 1 ≤ -1 ∨ 1 ≤ 3 * a + 1) with hle | hge <;> nlinarith
      · rcases (by omega : 3 * a - 1 ≤ -1 ∨ 1 ≤ 3 * a - 1) with hle | hge <;> nlinarith
    · have hsq : 0 ≤ (3 * a + b) ^ 2 := sq_nonneg _
      rcases (by omega : b ≤ -2 ∨ 2 ≤ b) with hle | hge <;> nlinarith

/-- Concrete `D = 2, L = 2` non-vacuity witness instantiating `sec5_cor_of_error_lt` on
`l2Seminorm 2`, non-integer `M_real = (1 / 2) • !![3, 1; 0, 2]`, non-commuting nonsingular integer
matrices `Ψ 0 = !![2, 1; 1, 2]` and `Ψ 1 = !![2, 2; 1, 3]`, LCRM `R = !![2, 6; 1, 9]`,
non-integer target `m = ![65 / 8, 17 / 4]`, and nonzero real errors `Δr`. -/
theorem sec5_real_nonvacuity_witness :
    let ν := l2Seminorm 2
    let M_real : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![3, 1], ![0, 2]]
    let Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![2, 1], ![1, 2]], Matrix.of ![![2, 2], ![1, 3]]]
    let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 6], ![1, 9]]
    let m : Fin 2 → ℝ := ![65 / 8, 17 / 4]
    let Δr : Fin 2 → (Fin 2 → ℝ) := ![![3 / 25, 4 / 25], ![-1 / 10, 1 / 10]]
    let τ : ℝ := 1 / 5
    ¬ Commute (Ψ 0) (Ψ 1) ∧ M_real 0 0 ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      m 0 ∉ Set.range (Int.cast : ℤ → ℝ) ∧ Δr 0 ≠ 0 ∧ Δr 1 ≠ 0 ∧
      ν.IsDefinite ∧ M_real.det ≠ 0 ∧ (∀ i, (Ψ i).det ≠ 0) ∧ Matrix.IsLcrmFamily Ψ R ∧
      maxMinDistOn ν M_real Ψ Finset.univ = Real.sqrt 5 / 2 ∧
      IsOptimalRefOn ν M_real Ψ Finset.univ 0 ∧ InRealRobustRange M_real (Ψ 0) R m ∧
      (∀ i, ν (Δr i) ≤ τ) ∧ τ < maxMinDistOn ν M_real Ψ Finset.univ / 4 ∧
      realAlgo1Terms ν M_real Ψ R 0 (realPerturbedRem M_real Ψ m Δr) =
        (fun i ↦ Ψ i *ᵥ realFoldingVec (realModulus M_real (Ψ i)) m) ∧
      ν (realAlgo1Est ν M_real Ψ R 0 (realPerturbedRem M_real Ψ m Δr) - m) ≤ τ := by
  intro ν M_real Ψ R m Δr τ
  have hnc : ¬ Commute (Ψ 0) (Ψ 1) := fun h ↦ by
    have h01 := congr_fun₂ h.eq 0 1; revert h01; decide
  have hM_nonint : M_real 0 0 ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, hz⟩; norm_num [M_real] at hz
    have : (2 * z : ℤ) = (3 : ℤ) := by exact_mod_cast (show (2 : ℝ) * z = 3 by linarith)
    omega
  have hm_nonint : m 0 ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, hz⟩; norm_num [m] at hz
    have : (8 * z : ℤ) = (65 : ℤ) := by exact_mod_cast (show (8 : ℝ) * z = 65 by linarith)
    omega
  have hΔ0_ne : Δr 0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [Δr] at h0
  have hΔ1_ne : Δr 1 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [Δr] at h0
  have hν : ν.IsDefinite := isDefinite_l2Seminorm 2
  have hMdet : M_real.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [M_real]
  have hΨdet : ∀ i : Fin 2, (Ψ i).det ≠ 0 := Fin.forall_fin_two.mpr
    ⟨by rw [Matrix.det_fin_two]; decide, by rw [Matrix.det_fin_two]; decide⟩
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 4]]
  have hRP : R = Ψ 0 * P := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hR : Matrix.IsLcrmFamily Ψ R := by
    let Q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 3]]
    have hRQ : R = Ψ 1 * Q := by ext i j; fin_cases i <;> fin_cases j <;> decide
    have hrcop : P.IsRightCoprime Q := Matrix.IsRightCoprime.of_isCoprime_det
      (by rw [Matrix.det_fin_two, Matrix.det_fin_two]; decide)
    have hlcrm01 : (Ψ 0).IsLcrm (Ψ 1) R := hRP ▸ Matrix.isLcrm_mul_of_isRightCoprime
      (hΨdet 0) (by rw [Matrix.det_fin_two]; decide) hrcop (hRP.symm.trans hRQ)
    have hprev : Matrix.IsLcrmFamily (fun i : Fin 1 ↦ Ψ i.castSucc) (Ψ 0) :=
      Matrix.isLcrmFamily_iff.mpr
        ⟨hΨdet 0, fun i ↦ by fin_cases i; exact Matrix.IsLeftDivisor.refl _, fun _ _ h ↦ h 0⟩
    exact (lcrmFamily_fin_succ_iff (L := 1) hprev).mpr hlcrm01
  have hminM : latticeMinDist ν M_real = Real.sqrt 5 / 2 := by
    let v₀ : Fin 2 → ℝ := M_real *ᵥ intVecToReal ![0, 1]
    have hv₀_mem : v₀ ∈ realLattice M_real := mulVec_intVecToReal_mem_realLattice M_real ![0, 1]
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
      have h1 := congrFun h 1; norm_num [v₀, M_real, Matrix.mulVec, dotProduct] at h1
    have h5 : Real.sqrt 5 / 2 = Real.sqrt (5 / 4) := by
      rw [Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine le_antisymm ?_ ?_
    · have hv₀_norm : ν v₀ = Real.sqrt 5 / 2 := by
        rw [l2Seminorm_apply, Fin.sum_univ_two, h5]
        have h0 : v₀ 0 = 1 / 2 := by norm_num [v₀, M_real, Matrix.mulVec, dotProduct]
        have h1 : v₀ 1 = 1 := by norm_num [v₀, M_real, Matrix.mulVec, dotProduct]
        rw [h0, h1, show (1 / 2 : ℝ) ^ 2 + 1 ^ 2 = 5 / 4 by norm_num]
      exact hv₀_norm ▸ latticeMinDist_le_of_mem_ne_zero hv₀_mem hv₀_ne
    · rw [latticeMinDist_def]; refine le_csInf ⟨ν v₀, v₀, hv₀_mem, hv₀_ne, rfl⟩ ?_
      rintro _ ⟨v, hv, hv_ne, rfl⟩; rcases mem_realLattice_iff.mp hv with ⟨n, rfl⟩
      have hn_ne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
        by_contra h0; push Not at h0; have hn0 : n = 0 := by ext i; fin_cases i <;> simp [h0]
        exact hv_ne (by rw [hn0, intVecToReal_zero, Matrix.mulVec_zero])
      have hqZ : (5 : ℝ) ≤ (3 * (n 0 : ℝ) + n 1) ^ 2 + 4 * (n 1 : ℝ) ^ 2 := by
        exact_mod_cast int_quad_form_ge_five hn_ne
      have hsq : 5 / 4 ≤ ν (M_real *ᵥ intVecToReal n) ^ 2 := by
        rw [l2Seminorm_sq, Fin.sum_univ_two]
        have hc0 : (M_real *ᵥ intVecToReal n) 0 = (3 * (n 0 : ℝ) + n 1) / 2 := by
          simp [M_real, Matrix.mulVec, dotProduct]; ring
        have hc1 : (M_real *ᵥ intVecToReal n) 1 = (n 1 : ℝ) := by
          simp [M_real, Matrix.mulVec, dotProduct]
        rw [hc0, hc1]; linarith
      rw [h5, ← Real.sqrt_sq (apply_nonneg ν _)]; exact Real.sqrt_le_sqrt hsq
  have hcop01 : (Ψ 0).IsLeftCoprime (Ψ 1) := Matrix.IsLeftCoprime.of_isCoprime_det
    (by rw [Matrix.det_fin_two, Matrix.det_fin_two]; decide)
  have hpair01 : scaledPairMinDist ν M_real (Ψ 0) (Ψ 1) = Real.sqrt 5 / 2 := by
    rw [scaledPairMinDist_eq_of_isGcld ν M_real (Matrix.isLeftCoprime_iff_isGcld_one.mp hcop01),
      intMatToReal_one, Matrix.mul_one, hminM]
  have href0 : refMinDistOn ν M_real Ψ Finset.univ 0 = Real.sqrt 5 / 2 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [refMinDistOn_eq_inf' ν M_real Ψ (by rw [herase]; exact Finset.singleton_nonempty 1)]
    simp_rw [herase, Finset.inf'_singleton, hpair01]
  have href1 : refMinDistOn ν M_real Ψ Finset.univ 1 = Real.sqrt 5 / 2 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [refMinDistOn_eq_inf' ν M_real Ψ (by rw [herase]; exact Finset.singleton_nonempty 0)]
    simp_rw [herase, Finset.inf'_singleton, scaledPairMinDist_comm ν M_real (Ψ 1) (Ψ 0), hpair01]
  have hmax : maxMinDistOn ν M_real Ψ Finset.univ = Real.sqrt 5 / 2 :=
    le_antisymm ((maxMinDistOn_le_iff ⟨0, Finset.mem_univ 0⟩).mpr
      (Fin.forall_fin_two.mpr ⟨fun _ ↦ href0.le, fun _ ↦ href1.le⟩))
      (href0 ▸ refMinDistOn_le_maxMinDistOn ν M_real Ψ (Finset.mem_univ 0))
  have hopt : IsOptimalRefOn ν M_real Ψ Finset.univ 0 :=
    isOptimalRefOn_iff.mpr ⟨Finset.mem_univ 0, by rw [href0, hmax]⟩
  have hrange : InRealRobustRange M_real (Ψ 0) R m := by
    rw [inRealRobustRange_iff_realFoldingVec_mem M_real (hΨdet 0) hRP]
    let r₀ : Fin 2 → ℝ := ![17 / 8, 5 / 4]
    have hr₀_mem : r₀ ∈ fundamentalParallelepiped (realModulus M_real (Ψ 0)) := by
      rw [mem_fundamentalParallelepiped_iff]
      refine ⟨![1 / 4, 1 / 2], Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i <;>
        simp [r₀, realModulus_def, M_real, Ψ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> norm_num
    have hm_dec : m = realModulus M_real (Ψ 0) *ᵥ intVecToReal ![1, 1] + r₀ := by
      rw [realModulus_mulVec_intVecToReal]
      ext i; fin_cases i <;> simp [m, r₀, M_real, Ψ, dotProduct] <;> norm_num
    have hfold : realFoldingVec (realModulus M_real (Ψ 0)) m = ![1, 1] :=
      (eq_realFoldingVec_and_realRemainder_of_mem (realModulus_det_ne_zero hMdet (hΨdet 0))
        hr₀_mem hm_dec).1.symm
    rw [hfold, mem_intParallelepiped_iff_exists]
    refine ⟨![3 / 4, 1 / 4], Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]; norm_num
  have herr : ∀ i : Fin 2, ν (Δr i) ≤ τ := Fin.forall_fin_two.mpr ⟨by
    rw [l2Seminorm_apply, Fin.sum_univ_two]
    rw [show (Δr 0 0) ^ 2 + (Δr 0 1) ^ 2 = (1 / 5 : ℝ) ^ 2 by norm_num [Δr],
      Real.sqrt_sq (by norm_num)], by
    rw [l2Seminorm_apply, Fin.sum_univ_two]
    exact (Real.sqrt_le_sqrt
      (show (Δr 1 0) ^ 2 + (Δr 1 1) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 by norm_num [Δr])).trans_eq
      (Real.sqrt_sq (by norm_num))⟩
  have hτ : τ < maxMinDistOn ν M_real Ψ Finset.univ / 4 := by
    rw [hmax]; dsimp [τ]
    have hgt : (8 / 5 : ℝ) < Real.sqrt 5 :=
      (Real.sqrt_sq (show (0 : ℝ) ≤ 8 / 5 by norm_num)) ▸
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨_, _, hterms, hest⟩ := sec5_cor_of_error_lt hν hMdet hΨdet hR hopt hrange herr hτ
  exact ⟨hnc, hM_nonint, hm_nonint, hΔ0_ne, hΔ1_ne, hν, hMdet, hΨdet, hR, hmax, hopt,
    hrange, herr, hτ, hterms, hest⟩

end Papers.arxiv_2311_11804
