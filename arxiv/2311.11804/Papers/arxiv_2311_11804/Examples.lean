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

public import Papers.arxiv_2311_11804.RedundantModuli
public import Papers.arxiv_2311_11804.RobustMdCrt

/-!
# Worked Numerical Examples and Simulation Modulus Verification

This module formalizes the worked two-dimensional numerical examples and simulation modulus
analysis under Euclidean `ℓ_2` norm (`l2Seminorm 2`):

1. **Example 1 (`exam1Moduli`, `exam1Lcrm`, `exam1Target`, `exam1Err`,
   `exam1_robust_md_crt_steps`)**: complete verification of exact division remainders and folding
   vectors, pairwise GCLDs via Bezout identities, exact `ℓ_2` SVP distances via Lagrange–Gauss
   reduced bases, optimal reference selection `l₀ = 0`, two-stage LCRM and Bezout cascade setup,
   robust range membership, exact CVP evaluation, cascaded MD-CRT stage outputs, and final
   reconstruction error `√9242 / 3 ≤ √6458 < √124100 / 4`.
2. **Example 2 (`exam2_individual_error_bounds`)**: evaluation of the channel-dependent error
   bounds on the Example 1 moduli and verification of Algorithm 1 recovery across the full
   admissible tuple `(τ₀, τ₁, τ₂)`.
3. **Section 6 numerical simulation setup (`sec6_sim1_moduli_range_and_bounds`)**: verification of
   non-commutativity, pairwise GCLDs and exact `ℓ_2` minimum distances, two-stage LCRM `R`, optimal
   reference `l₀ = 0` strictly outperforming `l₀ = 1` (`√1808 / 4 < √7232 / 4`), LCRM
   parallelepiped membership, and `InRobustRange` for both reference choices.

## Main declarations

* `Papers.arxiv_2311_11804.exam1Moduli`, `Papers.arxiv_2311_11804.exam1Lcrm`,
  `Papers.arxiv_2311_11804.exam1Target`, `Papers.arxiv_2311_11804.exam1Err`: concrete `2 × 2`
  moduli, LCRM, target vector, and remainder errors from Example 1.
* `Papers.arxiv_2311_11804.exam1_robust_md_crt_steps`: full step-by-step verification of
  Example 1.
* `Papers.arxiv_2311_11804.exam2_individual_error_bounds`: channel-dependent bounds for
  Example 2.
* `Papers.arxiv_2311_11804.sec6_sim1_moduli_range_and_bounds`: verification of the first
  numerical simulation setup in Section 6.

## Source correspondence

Corresponds to `two-column.tex` (`arXiv:2311.11804v1`):
* Section `\label{sec4}`, Example `\label{exam1}` (lines 580–817): `exam1Moduli`, `exam1Lcrm`,
  `exam1Target`, `exam1Err`, `exam1_robust_md_crt_steps`.
* Section `\label{sec4}.C`, Example `\label{exam2}` (lines 872–875):
  `exam2_individual_error_bounds`.
* Section `\label{sec6}`, lines 977–1005: `sec6_sim1_moduli_range_and_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11804

open scoped Matrix

/-! ### Section 1: Shared `2 × 2` matrix, SVP, and CVP verification helpers -/

private lemma exactDivVec_eq_of_mulVec_eq {D : ℕ} {G : Matrix (Fin D) (Fin D) ℤ} (hG : G.det ≠ 0)
    {z w : Fin D → ℤ} (h : G *ᵥ z = w) : exactDivVec G w = z :=
  intVecToReal_injective <| by
    rw [intVecToReal_exactDivVec hG (Matrix.mem_intLatticeSubgroup_iff.mpr ⟨z, h⟩), ← h,
      ← intMatToReal_mulVec_intVecToReal, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (intMatToReal_det_ne_zero_iff.mpr hG).isUnit, Matrix.one_mulVec]

private lemma mem_intParallelepiped_of_mulVec_eq_smul {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    {v num : Fin D → ℤ} {d : ℤ} (hd : 0 < d) (hnum : ∀ i, 0 ≤ num i ∧ num i < d)
    (hmul : M *ᵥ num = d • v) : v ∈ intParallelepiped M := by
  rw [mem_intParallelepiped_iff_exists]
  refine ⟨fun i ↦ (num i : ℝ) / (d : ℝ), fun i ↦ ?_, ?_⟩
  · have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    exact ⟨div_nonneg (by exact_mod_cast (hnum i).1) hdR.le,
      (div_lt_one hdR).mpr (by exact_mod_cast (hnum i).2)⟩
  · have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
    have hreal := congrArg intVecToReal hmul
    rw [← intMatToReal_mulVec_intVecToReal, intVecToReal_smul] at hreal
    ext i
    have hi := congrFun hreal i
    simp only [Matrix.mulVec, dotProduct, intMatToReal_apply, intVecToReal_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc ∑ j, (M i j : ℝ) * ((num j : ℝ) / (d : ℝ))
        = (∑ j, (M i j : ℝ) * (num j : ℝ)) / (d : ℝ) := by
            simp only [mul_div_assoc', Finset.sum_div]
      _ = ((d : ℝ) * (v i : ℝ)) / (d : ℝ) := by rw [hi]
      _ = (v i : ℝ) := mul_div_cancel_left₀ _ hdR

private lemma foldingVec_and_intRemainder_of_mulVec_eq_smul {D : ℕ}
    {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0) {m n r num : Fin D → ℤ} {d : ℤ}
    (hd : 0 < d) (hnum : ∀ i, 0 ≤ num i ∧ num i < d) (hmul : M *ᵥ num = d • r)
    (hm : m = M *ᵥ n + r) : foldingVec M m = n ∧ intRemainder M m = r := by
  have hr := mem_intParallelepiped_of_mulVec_eq_smul hd hnum hmul
  have hdec := eq_foldingVec_and_intRemainder_of_mem hM hr hm
  exact ⟨hdec.1.symm, hdec.2.symm⟩

private lemma fin_two_isGcld_of_bezout {A B G KA KB P Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A = G * KA) (hB : B = G * KB) (hBez : KA * P + KB * Q = 1) :
    A.IsGcld B G := by
  rw [hA, hB]
  exact Matrix.isGcld_mul_left_of_isLeftCoprime G
    (Matrix.isLeftCoprime_iff_bezout.mpr ⟨P, Q, hBez⟩)

private lemma fin_two_isLcrm_of_bezout {A B R P Q U V : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hRP : R = A * P) (hRQ : R = B * Q)
    (hBez : U * P + V * Q = 1) : A.IsLcrm B R := by
  have hEq : A * P = B * Q := hRP.symm.trans hRQ
  have hBQ : B.det • Q = B.adjugate * (A * P) := by
    calc B.det • Q = (B.det • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * Q := by
          rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (B.adjugate * B) * Q := by rw [Matrix.adjugate_mul]
      _ = B.adjugate * (B * Q) := Matrix.mul_assoc _ _ _
      _ = B.adjugate * (A * P) := by rw [← hEq]
  have hfac : (B.det • U + V * (B.adjugate * A)) * P = B.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    calc (B.det • U + V * (B.adjugate * A)) * P
        = B.det • (U * P) + V * (B.adjugate * (A * P)) := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = B.det • (U * P) + V * (B.det • Q) := by rw [hBQ]
      _ = B.det • (U * P + V * Q) := by rw [Matrix.mul_smul, smul_add]
      _ = B.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by rw [hBez]
  have hPdet : P.det ≠ 0 := by
    intro hP0
    have hdet := congrArg Matrix.det hfac
    rw [Matrix.det_mul, hP0, mul_zero, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one] at hdet
    exact pow_ne_zero 2 hB hdet.symm
  have hcop : P.IsRightCoprime Q := Matrix.isRightCoprime_iff_bezout.mpr ⟨U, V, hBez⟩
  exact hRP ▸ Matrix.isLcrm_mul_of_isRightCoprime hA hPdet hcop hEq

private lemma fin_two_pairMinDist_of_gauss {A B G U : Matrix (Fin 2) (Fin 2) ℤ} {s : ℕ}
    (hG : A.IsGcld B G) (hGdet : G.det ≠ 0) (hU : |U.det| = 1)
    (h12 : (G * U) 0 0 ^ 2 + (G * U) 1 0 ^ 2 ≤ (G * U) 0 1 ^ 2 + (G * U) 1 1 ^ 2)
    (hred : 2 * |(G * U) 0 0 * (G * U) 0 1 + (G * U) 1 0 * (G * U) 1 1| ≤
      (G * U) 0 0 ^ 2 + (G * U) 1 0 ^ 2)
    (hs : (G * U) 0 0 ^ 2 + (G * U) 1 0 ^ 2 = (s : ℤ)) :
    pairMinDist (l2Seminorm 2) A B = Real.sqrt s := by
  have hU' : IsUnit U.det := (isUnit_det_iff_abs_eq_one U).mpr hU
  have hcol0 : l2Seminorm 2 ((intMatToReal G * intMatToReal U).col 0) = Real.sqrt s := by
    rw [← intMatToReal_mul, l2Seminorm_apply, Fin.sum_univ_two]
    simp only [Matrix.col_apply, intMatToReal_apply]
    have hreal : ((G * U) 0 0 : ℝ) ^ 2 + ((G * U) 1 0 : ℝ) ^ 2 = (s : ℝ) := by
      exact_mod_cast hs
    rw [hreal]
  have hcol1 : l2Seminorm 2 ((intMatToReal G * intMatToReal U).col 1) =
      Real.sqrt (((((G * U) 0 1 ^ 2 + (G * U) 1 1 ^ 2 : ℤ)) : ℝ)) := by
    rw [← intMatToReal_mul, l2Seminorm_apply, Fin.sum_univ_two]
    simp only [Matrix.col_apply, intMatToReal_apply]
    push_cast; rfl
  have hle : l2Seminorm 2 ((intMatToReal G * intMatToReal U).col 0) ≤
      l2Seminorm 2 ((intMatToReal G * intMatToReal U).col 1) := by
    rw [hcol0, hcol1]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hs.symm.trans_le h12)
  have hredR : 2 * |(intMatToReal G * intMatToReal U).col 0 0 *
        (intMatToReal G * intMatToReal U).col 1 0 +
      (intMatToReal G * intMatToReal U).col 0 1 *
        (intMatToReal G * intMatToReal U).col 1 1| ≤
      l2Seminorm 2 ((intMatToReal G * intMatToReal U).col 0) ^ 2 := by
    rw [hcol0, Real.sq_sqrt (Nat.cast_nonneg s), ← intMatToReal_mul]
    simp only [Matrix.col_apply, intMatToReal_apply]
    have hZ : (2 * |(G * U) 0 0 * (G * U) 0 1 + (G * U) 1 0 * (G * U) 1 1| : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast hred.trans_eq hs
    simpa using hZ
  rw [pairMinDist_eq_latticeMinDist_of_isGcld _ hG,
    latticeMinDist_l2_fin_two_of_gauss_reduced (intMatToReal_det_ne_zero_iff.mpr hGdet)
      hU' hle hredR, hcol0]

private lemma refMinDist_fin_three_eq {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Fin 3 → Matrix (Fin D) (Fin D) ℤ} {i j₀ j₁ : Fin 3}
    (h0 : j₀ ≠ i) (h1 : j₁ ≠ i) (h01 : j₀ ≠ j₁)
    (hle : pairMinDist ν (M i) (M j₀) ≤ pairMinDist ν (M i) (M j₁)) :
    refMinDist ν M i = pairMinDist ν (M i) (M j₀) := by
  have hne : ((Finset.univ : Finset (Fin 3)).erase i).Nonempty :=
    erase_nonempty_of_two_le_card (by decide) i
  rw [refMinDist_def, pairMinDist_def]
  refine le_antisymm (refMinDistOn_le_scaledPairMinDist ν 1 M (Finset.mem_univ j₀) h0) ?_
  refine (le_refMinDistOn_iff hne).mpr fun k _ hki ↦ ?_
  rw [← pairMinDist_def, ← pairMinDist_def]
  have hcases : k = j₀ ∨ k = j₁ := by
    fin_cases i <;> fin_cases j₀ <;> fin_cases j₁ <;> fin_cases k <;>
      simp at h0 h1 h01 hki ⊢
  rcases hcases with rfl | rfl
  · exact le_rfl
  · exact hle

private lemma l2Seminorm_fin_two_intVecToReal (v : Fin 2 → ℤ) {s : ℕ}
    (hs : v 0 ^ 2 + v 1 ^ 2 = (s : ℤ)) :
    l2Seminorm 2 (intVecToReal v) = Real.sqrt s := by
  rw [l2Seminorm_apply, Fin.sum_univ_two, intVecToReal_apply, intVecToReal_apply]
  have hreal : (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 = (s : ℝ) := by exact_mod_cast hs
  rw [hreal]

private lemma algo1CvpVec_eq_intRemainder_sub {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ j : Fin L}
    (hMl₀ : (M l₀).det ≠ 0) (hj : j ≠ l₀) (m : Fin D → ℤ) (Δr : Fin L → Fin D → ℤ)
    (huniq : IsUniqueClosestLatticePoint ν
      (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (Δr j - Δr l₀)) 0) :
    algo1CvpVec ν M l₀ (perturbedRem M m Δr) j = intRemainder (M j) m - intRemainder (M l₀) m := by
  have hu_mem : intVecToReal (intRemainder (M j) m - intRemainder (M l₀) m) ∈
      realLattice (intMatToReal (canonicalGcld (M l₀) (M j))) :=
    (intRemainder_sub_mem_gcld M l₀ j m (isGcld_canonicalGcld (M l₀) (M j))).2.2
  have hpert_diff : intVecToReal (perturbedRem M m Δr j - perturbedRem M m Δr l₀) =
      intVecToReal (intRemainder (M j) m - intRemainder (M l₀) m) +
        intVecToReal (Δr j - Δr l₀) := by ext d; simp [perturbedRem_apply]; ring
  have hcvp : IsClosestLatticePoint ν (intMatToReal (canonicalGcld (M l₀) (M j)))
      (intVecToReal (perturbedRem M m Δr j - perturbedRem M m Δr l₀))
      (intVecToReal (algo1CvpVec ν M l₀ (perturbedRem M m Δr) j)) := by
    simp only [algo1CvpVec_apply, hj, ↓reduceIte, intVecToReal_intClosestLatticePoint]
    exact closestLatticePoint_spec hν
      (intMatToReal_det_ne_zero_iff.mpr (canonicalGcld_det_ne_zero (Or.inl hMl₀))) _
  rw [hpert_diff, show intVecToReal (algo1CvpVec ν M l₀ (perturbedRem M m Δr) j) =
      intVecToReal (intRemainder (M j) m - intRemainder (M l₀) m) +
        intVecToReal (algo1CvpVec ν M l₀ (perturbedRem M m Δr) j -
          (intRemainder (M j) m - intRemainder (M l₀) m)) by
    rw [← intVecToReal_add, add_sub_cancel], isClosestLatticePoint_add_iff hu_mem] at hcvp
  exact sub_eq_zero.mp (intVecToReal_eq_zero.mp (huniq.eq_of_isClosestLatticePoint hcvp))

/-! ### Section 2: Example 1 and Example 2 concrete definitions and verifications -/

/-- The three `2 × 2` integer modulus matrices in Example 1. -/
def exam1Moduli : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![Matrix.of ![![5850, 9000], ![2580, 2940]],
    Matrix.of ![![28950, 24150], ![14140, 11680]],
    Matrix.of ![![3440, 3460], ![1540, 1160]]]

/-- Definitional equation for `exam1Moduli`. -/
theorem exam1Moduli_def : exam1Moduli =
    ![Matrix.of ![![5850, 9000], ![2580, 2940]],
      Matrix.of ![![28950, 24150], ![14140, 11680]],
      Matrix.of ![![3440, 3460], ![1540, 1160]]] := by rfl

/-- Evaluation of `exam1Moduli` at index `i`. -/
@[simp, grind =]
theorem exam1Moduli_apply (i : Fin 3) : exam1Moduli i =
    (![Matrix.of ![![5850, 9000], ![2580, 2940]],
      Matrix.of ![![28950, 24150], ![14140, 11680]],
      Matrix.of ![![3440, 3460], ![1540, 1160]]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) i := by rfl

/-- The LCRM matrix `R` of `exam1Moduli` in Example 1. -/
def exam1Lcrm : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![774000, -6133500], ![346500, -2746200]]

/-- Definitional equation for `exam1Lcrm`. -/
theorem exam1Lcrm_def :
    exam1Lcrm = Matrix.of ![![774000, -6133500], ![346500, -2746200]] := by rfl

/-- The target integer vector `m` in Example 1. -/
def exam1Target : Fin 2 → ℤ := ![-5365350, -2402280]

/-- Definitional equation for `exam1Target`. -/
theorem exam1Target_def : exam1Target = ![-5365350, -2402280] := by rfl

/-- The remainder error family `Δr` in Example 1. -/
def exam1Err : Fin 3 → Fin 2 → ℤ := ![![52, 36], ![23, -77], ![-44, -50]]

/-- Definitional equation for `exam1Err`. -/
theorem exam1Err_def : exam1Err = ![![52, 36], ![23, -77], ![-44, -50]] := by rfl

/-- Evaluation of `exam1Err` at index `i`. -/
@[simp, grind =]
theorem exam1Err_apply (i : Fin 3) :
    exam1Err i = (![![52, 36], ![23, -77], ![-44, -50]] : Fin 3 → Fin 2 → ℤ) i := by rfl

private lemma exam1_step1_bounds :
    let M := exam1Moduli
    let M₁₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-2272650, -2274600], ![-1002640, -1003500]]
    let M₁₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-604610, -454920], ![-266740, -200700]]
    let M₂₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-3632710, -3661660], ![-1774320, -1788460]]
    (∀ i, (M i).det ≠ 0) ∧
      (M 0).IsGcld (M 1) M₁₂ ∧ (M 0).IsGcld (M 2) M₁₃ ∧ (M 1).IsGcld (M 2) M₂₃ ∧
      pairMinDist (l2Seminorm 2) (M 0) (M 1) = Real.sqrt 406900 ∧
      pairMinDist (l2Seminorm 2) (M 0) (M 2) = Real.sqrt 124100 ∧
      pairMinDist (l2Seminorm 2) (M 1) (M 2) = Real.sqrt 31700 ∧
      refMinDist (l2Seminorm 2) M 0 = Real.sqrt 124100 ∧
      IsOptimalRef (l2Seminorm 2) M 0 ∧
      robustnessBound (l2Seminorm 2) M = Real.sqrt 124100 / 4 := by
  intro M M₁₂ M₁₃ M₂₃
  have hdet : ∀ i, (M i).det ≠ 0 := by intro i; fin_cases i <;> decide
  have hg12 : (M 0).IsGcld (M 1) M₁₂ := fin_two_isGcld_of_bezout
    (KA := Matrix.of ![![3, 3504], ![-3, -3501]])
    (KB := Matrix.of ![![-4651, -3487], ![4647, 3484]])
    (P := Matrix.of ![![-386, -388], ![0, 0]]) (Q := Matrix.of ![![2, -1], ![-3, 1]])
    (by decide) (by decide) (by decide)
  have hg13 : (M 0).IsGcld (M 2) M₁₃ := fin_two_isGcld_of_bezout
    (KA := Matrix.of ![![3, 3504], ![-4, -4657]]) (KB := Matrix.of ![![-76, 1246], ![101, -1656]])
    (P := Matrix.of ![![-103, -78], ![4, -1]]) (Q := Matrix.of ![![0, 0], ![-11, 3]])
    (by decide) (by decide) (by decide)
  have hg23 : (M 1).IsGcld (M 2) M₂₃ := fin_two_isGcld_of_bezout
    (KA := Matrix.of ![![1, 9487], ![-1, -9412]])
    (KB := Matrix.of ![![11510, 43510], ![-11419, -43166]])
    (P := Matrix.of ![![-120, -121], ![-7, -7]]) (Q := Matrix.of ![![2, 2], ![1, 1]])
    (by decide) (by decide) (by decide)
  have hp01 : pairMinDist (l2Seminorm 2) (M 0) (M 1) = Real.sqrt 406900 :=
    fin_two_pairMinDist_of_gauss hg12 (by decide)
      (U := Matrix.of ![![2333, 1167], ![-2331, -1166]])
      (by decide) (by decide) (by decide) (by decide)
  have hp02 : pairMinDist (l2Seminorm 2) (M 0) (M 2) = Real.sqrt 124100 :=
    fin_two_pairMinDist_of_gauss hg13 (by decide) (U := Matrix.of ![![389, 1322], ![-517, -1757]])
      (by decide) (by decide) (by decide) (by decide)
  have hp12 : pairMinDist (l2Seminorm 2) (M 1) (M 2) = Real.sqrt 31700 :=
    fin_two_pairMinDist_of_gauss hg23 (by decide)
      (U := Matrix.of ![![7083, 17834], ![-7027, -17693]])
      (by decide) (by decide) (by decide) (by decide)
  have href0 : refMinDist (l2Seminorm 2) M 0 = Real.sqrt 124100 := by
    rw [refMinDist_fin_three_eq (j₀ := 2) (j₁ := 1) (by decide) (by decide) (by decide)
      (by rw [hp02, hp01]; exact Real.sqrt_le_sqrt (by norm_num)), hp02]
  have href1 : refMinDist (l2Seminorm 2) M 1 = Real.sqrt 31700 := by
    rw [refMinDist_fin_three_eq (j₀ := 2) (j₁ := 0) (by decide) (by decide) (by decide)
      (by rw [hp12, pairMinDist_comm, hp01]; exact Real.sqrt_le_sqrt (by norm_num)), hp12]
  have href2 : refMinDist (l2Seminorm 2) M 2 = Real.sqrt 31700 := by
    rw [refMinDist_fin_three_eq (j₀ := 1) (j₁ := 0) (by decide) (by decide) (by decide)
      (by rw [pairMinDist_comm, hp12, pairMinDist_comm, hp02]
          exact Real.sqrt_le_sqrt (by norm_num)),
      pairMinDist_comm, hp12]
  have hopt : IsOptimalRef (l2Seminorm 2) M 0 := by
    rw [isOptimalRef_def, isOptimalRefOn_iff_forall_le]
    refine ⟨Finset.mem_univ 0, fun i _ ↦ ?_⟩
    rw [← refMinDist_def, ← refMinDist_def]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · exact le_rfl
    · rw [href1, href0]; exact Real.sqrt_le_sqrt (by norm_num)
    · rw [href2, href0]; exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨hdet, hg12, hg13, hg23, hp01, hp02, hp12, href0, hopt,
    by rw [hopt.robustnessBound_eq, href0]⟩

private lemma exam1_step2_lcrm :
    let M := exam1Moduli
    let R := exam1Lcrm
    let m := exam1Target
    let M₁₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-2272650, -2274600], ![-1002640, -1003500]]
    let R₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![86850, -101250], ![42420, -49800]]
    let G₃ : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![-18279350, -10984980], ![-8928160, -5365380]]
    let P₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-10, -12], ![-69, -69]]
    let Q₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-25, -28], ![-36, -32]]
    let P₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-108, -65], ![85, 51]]
    let Q₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-40, -24], ![-45, -27]]
    (M 0).IsLcrm (M 1) R₃ ∧ R₃.IsLcrm (M 2) R ∧ Matrix.IsLcrmFamily M R ∧
      R₃.IsGcld (M 2) G₃ ∧ M 0 * P₂ + M 1 * Q₂ = M₁₂ ∧ R₃ * P₃ + M 2 * Q₃ = G₃ ∧
      foldingVec (M 0) m = ![-971, 35] ∧ intRemainder (M 0) m = ![0, 0] ∧
      foldingVec (M 1) m = ![1390, -1890] ∧ intRemainder (M 1) m = ![37650, 18320] ∧
      foldingVec (M 2) m = ![-1561, 0] ∧ intRemainder (M 2) m = ![4490, 1660] ∧
      InRobustRange (M 0) R m := by
  intro M R m M₁₂ R₃ G₃ P₂ Q₂ P₃ Q₃
  have hdet := exam1_step1_bounds.1
  have hR3 : (M 0).IsLcrm (M 1) R₃ := fin_two_isLcrm_of_bezout (hdet 0) (hdet 1)
    (P := Matrix.of ![![21, -25], ![-4, 5]]) (Q := Matrix.of ![![3, -6], ![0, 3]])
    (U := Matrix.of ![![1, -1], ![-1, 0]]) (V := Matrix.of ![![-8, -6], ![7, 6]])
    (by decide) (by decide) (by decide)
  have hR : R₃.IsLcrm (M 2) R := fin_two_isLcrm_of_bezout (by decide) (hdet 2)
    (P := Matrix.of ![![115, -910], ![91, -720]]) (Q := Matrix.of ![![225, -1784], ![0, 1]])
    (U := Matrix.of ![![19, -24], ![0, 0]]) (V := Matrix.of ![![0, 10], ![0, 1]])
    (by decide) (by decide) (by decide)
  have hR0 : Matrix.IsLcrmFamily (fun i : Fin 1 ↦ (fun j : Fin 2 ↦ M j.castSucc) i.castSucc)
      (M 0) :=
    Matrix.isLcrmFamily_iff.mpr ⟨hdet 0, fun i ↦ by fin_cases i; exact Matrix.IsLeftDivisor.refl _,
      fun _ _ hC ↦ hC 0⟩
  have hR1 : Matrix.IsLcrmFamily (fun j : Fin 2 ↦ M j.castSucc) R₃ :=
    (lcrmFamily_fin_succ_iff hR0).mpr hR3
  have hRfam : Matrix.IsLcrmFamily M R := (lcrmFamily_fin_succ_iff hR1).mpr hR
  have hG3 : R₃.IsGcld (M 2) G₃ := fin_two_isGcld_of_bezout
    (KA := Matrix.of ![![3, 28455], ![-5, -47350]])
    (KB := Matrix.of ![![11510, 43510], ![-19153, -72402]])
    (P := Matrix.of ![![752, -135], ![791, -7]]) (Q := Matrix.of ![![-678, 6], ![-338, 3]])
    (by decide) (by decide) (by decide)
  have hd0 := foldingVec_and_intRemainder_of_mulVec_eq_smul (hdet 0) (m := m) (n := ![-971, 35])
    (r := ![0, 0]) (d := 1) (num := 0) (by decide) (fun i ↦ by fin_cases i <;> decide)
    (by decide) (by decide)
  have hd1 := foldingVec_and_intRemainder_of_mulVec_eq_smul (hdet 1) (m := m) (n := ![1390, -1890])
    (r := ![37650, 18320]) (d := 5) (num := ![4, 3]) (by decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)
  have hd2 := foldingVec_and_intRemainder_of_mulVec_eq_smul (hdet 2) (m := m) (n := ![-1561, 0])
    (r := ![4490, 1660]) (d := 10) (num := ![4, 9]) (by decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)
  have hrange : InRobustRange (M 0) R m := by
    rw [inRobustRange_iff_foldingVec_mem (hdet 0)
      (K := Matrix.of ![![140, -1110], ![-5, 40]]) (by decide), hd0.1]
    exact mem_intParallelepiped_of_mulVec_eq_smul (d := 10) (num := ![2, 9])
      (by decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
  exact ⟨hR3, hR, hRfam, hG3, by decide, by decide, hd0.1, hd0.2, hd1.1, hd1.2,
    hd2.1, hd2.2, hrange⟩

/-- Complete step-by-step verification of Example 1: exact remainders and folding vectors,
pairwise GCLDs, Lagrange–Gauss `ℓ_2` minimum distances, optimal reference `0`, two-stage LCRM and
Bezout cascade, `InRobustRange`, CVP evaluation, cascaded stage outputs, and reconstruction error
`√9242 / 3 ≤ √6458 < √124100 / 4`. -/
theorem exam1_robust_md_crt_steps :
    let M := exam1Moduli
    let R := exam1Lcrm
    let m := exam1Target
    let Δr := exam1Err
    let M₁₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-2272650, -2274600], ![-1002640, -1003500]]
    let M₁₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-604610, -454920], ![-266740, -200700]]
    let M₂₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-3632710, -3661660], ![-1774320, -1788460]]
    let R₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![86850, -101250], ![42420, -49800]]
    let G₃ : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![-18279350, -10984980], ![-8928160, -5365380]]
    let P₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-10, -12], ![-69, -69]]
    let Q₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-25, -28], ![-36, -32]]
    let P₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-108, -65], ![85, 51]]
    let Q₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-40, -24], ![-45, -27]]
    (intRemainder (M 0) m = ![0, 0] ∧ intRemainder (M 1) m = ![37650, 18320] ∧
      intRemainder (M 2) m = ![4490, 1660]) ∧
      (fun i ↦ foldingVec (M i) m) = ![![-971, 35], ![1390, -1890], ![-1561, 0]] ∧
      perturbedRem M m Δr = ![![52, 36], ![37673, 18243], ![4446, 1610]] ∧
      ((M 0).IsGcld (M 1) M₁₂ ∧ (M 0).IsGcld (M 2) M₁₃ ∧ (M 1).IsGcld (M 2) M₂₃) ∧
      (pairMinDist (l2Seminorm 2) (M 0) (M 1) = Real.sqrt 406900 ∧
        pairMinDist (l2Seminorm 2) (M 0) (M 2) = Real.sqrt 124100 ∧
        pairMinDist (l2Seminorm 2) (M 1) (M 2) = Real.sqrt 31700) ∧
      (IsOptimalRef (l2Seminorm 2) M 0 ∧
        robustnessBound (l2Seminorm 2) M = Real.sqrt 124100 / 4) ∧
      ((∀ i, l2Seminorm 2 (intVecToReal (Δr i)) ≤ Real.sqrt 6458) ∧
        Real.sqrt 6458 < Real.sqrt 124100 / 4) ∧
      ((M 0).IsLcrm (M 1) R₃ ∧ R₃.IsLcrm (M 2) R ∧ Matrix.IsLcrmFamily M R ∧
        R₃.IsGcld (M 2) G₃ ∧ M 0 * P₂ + M 1 * Q₂ = M₁₂ ∧ R₃ * P₃ + M 2 * Q₃ = G₃) ∧
      InRobustRange (M 0) R m ∧
      algo1CvpVec (l2Seminorm 2) M 0 (perturbedRem M m Δr) =
        ![![0, 0], ![37650, 18320], ![4490, 1660]] ∧
      cascadePairStep (M 0) R₃ P₂ M₁₂ 0 ![37650, 18320] = ![-20250, -9960] ∧
      cascadedMdCrt 2 ![M 0, R₃, R] ![P₂, P₃] ![M₁₂, G₃]
        (algo1CvpVec (l2Seminorm 2) M 0 (perturbedRem M m Δr)) = m ∧
      algo1Terms (l2Seminorm 2) M R 0 (perturbedRem M m Δr) =
        (fun i ↦ M i *ᵥ foldingVec (M i) m) ∧
      (algo1Terms (l2Seminorm 2) M R 0 (perturbedRem M m Δr) 0 = m ∧
        algo1Terms (l2Seminorm 2) M R 0 (perturbedRem M m Δr) 1 = ![-5403000, -2420600] ∧
        algo1Terms (l2Seminorm 2) M R 0 (perturbedRem M m Δr) 2 = ![-5369840, -2403940]) ∧
      algo1FoldingVec (l2Seminorm 2) M R 0 (perturbedRem M m Δr) =
        ![![-971, 35], ![1390, -1890], ![-1561, 0]] ∧
      algo1Est (l2Seminorm 2) M R 0 (perturbedRem M m Δr) = ![-16096019 / 3, -7206931 / 3] ∧
      l2Seminorm 2 (algo1Est (l2Seminorm 2) M R 0 (perturbedRem M m Δr) - intVecToReal m) =
        Real.sqrt 9242 / 3 ∧
      Real.sqrt 9242 / 3 ≤ Real.sqrt 6458 := by
  intro M R m Δr M₁₂ M₁₃ M₂₃ R₃ G₃ P₂ Q₂ P₃ Q₃
  obtain ⟨hdet, hg12, hg13, hg23, hp01, hp02, hp12, _, hopt, hrob⟩ := exam1_step1_bounds
  obtain ⟨hR3, hR, hRfam, hG3, hBez2, hBez3, hf0, hr0, hf1, hr1, hf2, hr2, hrange⟩ :=
    exam1_step2_lcrm
  have hfold_vec : (fun i ↦ foldingVec (M i) m) = ![![-971, 35], ![1390, -1890], ![-1561, 0]] := by
    ext i
    fin_cases i
    · exact congrFun hf0 _
    · exact congrFun hf1 _
    · exact congrFun hf2 _
  have hpert_eq : perturbedRem M m Δr = ![![52, 36], ![37673, 18243], ![4446, 1610]] := by
    funext i
    fin_cases i <;> dsimp <;> simp only [perturbedRem_apply]
    · rw [hr0]; decide
    · rw [hr1]; decide
    · rw [hr2]; decide
  have herr_le : ∀ i, l2Seminorm 2 (intVecToReal (Δr i)) ≤ Real.sqrt 6458 := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [l2Seminorm_fin_two_intVecToReal (Δr 0) (s := 4000) (by decide)]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [l2Seminorm_fin_two_intVecToReal (Δr 1) (s := 6458) (by decide)]; norm_num
    · rw [l2Seminorm_fin_two_intVecToReal (Δr 2) (s := 4436) (by decide)]
      exact Real.sqrt_le_sqrt (by norm_num)
  have htau_lt : Real.sqrt 6458 < Real.sqrt 124100 / 4 := by
    rw [lt_div_iff₀ (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul
      (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨_, huniq, hterms, hfold, _⟩ := theo1_of_error_lt_robustnessBound
    (isDefinite_l2Seminorm 2) hdet hRfam hopt hrange herr_le (hrob.symm ▸ htau_lt)
  have hcvp_eq : algo1CvpVec (l2Seminorm 2) M 0 (perturbedRem M m Δr) =
      ![![0, 0], ![37650, 18320], ![4490, 1660]] := by
    funext j
    fin_cases j <;> dsimp
    · simp only [algo1CvpVec_apply, ↓reduceIte]; decide
    · rw [algo1CvpVec_eq_intRemainder_sub (isDefinite_l2Seminorm 2) (hdet 0)
        (by decide) m Δr (huniq 1 (by decide)), hr0, hr1]; decide
    · rw [algo1CvpVec_eq_intRemainder_sub (isDefinite_l2Seminorm 2) (hdet 0)
        (by decide) m Δr (huniq 2 (by decide)), hr0, hr2]; decide
  have hstage1 : cascadePairStep (M 0) R₃ P₂ M₁₂ 0 ![37650, 18320] = ![-20250, -9960] := by
    rw [cascadePairStep_def, exactDivVec_eq_of_mulVec_eq (by decide : M₁₂.det ≠ 0)
      (z := ![-5813, 5808]) (by decide)]
    exact (foldingVec_and_intRemainder_of_mulVec_eq_smul (by decide : R₃.det ≠ 0)
      (n := ![-9841, -7804]) (r := ![-20250, -9960]) (d := 5) (num := ![0, 1]) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)).2
  have hstage2 : cascadePairStep R₃ R P₃ G₃ ![-20250, -9960] ![4490, 1660] = m := by
    rw [cascadePairStep_def, exactDivVec_eq_of_mulVec_eq (by decide : G₃.det ≠ 0)
      (z := ![38072, -63353]) (by decide)]
    exact (foldingVec_and_intRemainder_of_mulVec_eq_smul (by decide : R.det ≠ 0)
      (n := ![21497, 2709]) (r := m) (d := 10) (num := ![2, 9]) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)).2
  have hcasc : cascadedMdCrt 2 ![M 0, R₃, R] ![P₂, P₃] ![M₁₂, G₃]
      (algo1CvpVec (l2Seminorm 2) M 0 (perturbedRem M m Δr)) = m := by
    rw [hcvp_eq, cascadedMdCrt_succ, cascadedMdCrt_succ, cascadedMdCrt_zero]
    have h0 : intRemainder (![M 0, R₃, R] (Fin.castSucc (Fin.castSucc (0 : Fin 1))))
        (![![0, 0], ![37650, 18320], ![4490, 1660]] (Fin.castSucc (Fin.castSucc (0 : Fin 1)))) =
        0 := by
      dsimp; rw [show (![0, 0] : Fin 2 → ℤ) = 0 by decide]; exact intRemainder_zero (hdet 0)
    rw [h0]
    have hs1 : cascadePairStep (![M 0, R₃, R] (Fin.castSucc (Fin.castSucc (Fin.last 0))))
        (![M 0, R₃, R] (Fin.castSucc (Fin.last 1))) (![P₂, P₃] (Fin.castSucc (Fin.last 0)))
        (![M₁₂, G₃] (Fin.castSucc (Fin.last 0))) 0
        (![![0, 0], ![37650, 18320], ![4490, 1660]] (Fin.castSucc (Fin.last 1))) =
        ![-20250, -9960] := by
      dsimp; exact hstage1
    rw [hs1]
    dsimp; exact hstage2
  have ht0 : algo1Terms (l2Seminorm 2) M R 0 (perturbedRem M m Δr) 0 = m := by
    rw [congrFun hterms 0, hf0]; decide
  have ht1 : algo1Terms (l2Seminorm 2) M R 0 (perturbedRem M m Δr) 1 = ![-5403000, -2420600] := by
    rw [congrFun hterms 1, hf1]; decide
  have ht2 : algo1Terms (l2Seminorm 2) M R 0 (perturbedRem M m Δr) 2 = ![-5369840, -2403940] := by
    rw [congrFun hterms 2, hf2]; decide
  have hfold_eq : algo1FoldingVec (l2Seminorm 2) M R 0 (perturbedRem M m Δr) =
      ![![-971, 35], ![1390, -1890], ![-1561, 0]] := by
    rw [hfold, hfold_vec]
  have hest_eq : algo1Est (l2Seminorm 2) M R 0 (perturbedRem M m Δr) =
      ![-16096019 / 3, -7206931 / 3] := by
    rw [algo1Est_def, robustAvgEst_def, Fin.sum_univ_three, ht0, ht1, ht2, hpert_eq]
    dsimp only [m]
    rw [exam1Target_def]
    ext d
    fin_cases d <;> simp only [Pi.smul_apply, smul_eq_mul] <;> norm_num
  have hest_norm : l2Seminorm 2
      (algo1Est (l2Seminorm 2) M R 0 (perturbedRem M m Δr) - intVecToReal m) =
      Real.sqrt 9242 / 3 := by
    have hsub := algo1Est_def (l2Seminorm 2) M R 0 (perturbedRem M m Δr) ▸
      robustAvgEst_sub_eq_avg_error hterms (Δr := Δr)
    have hsum : (∑ i : Fin 3, intVecToReal (Δr i)) = intVecToReal ![31, -91] := by
      rw [← intVecToReal_sum]
      exact congrArg intVecToReal (by decide)
    rw [hsub, hsum, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num),
      l2Seminorm_fin_two_intVecToReal ![31, -91] (s := 9242) (by decide), inv_mul_eq_div]
    norm_num
  have h9242_le : Real.sqrt 9242 / 3 ≤ Real.sqrt 6458 := by
    rw [div_le_iff₀ (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul
      (by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨⟨hr0, hr1, hr2⟩, hfold_vec, hpert_eq, ⟨hg12, hg13, hg23⟩, ⟨hp01, hp02, hp12⟩,
    ⟨hopt, hrob⟩, ⟨herr_le, htau_lt⟩, ⟨hR3, hR, hRfam, hG3, hBez2, hBez3⟩, hrange, hcvp_eq,
    hstage1, hcasc, hterms, ⟨ht0, ht1, ht2⟩, hfold_eq, hest_eq, hest_norm, h9242_le⟩

/-- Verification of Example 2: evaluation of the individual channel error bounds on `exam1Moduli`
and recovery via `cor3_individual_bounds` for any remainder errors satisfying the channel-wise
thresholds. -/
theorem exam2_individual_error_bounds (Δr : Fin 3 → Fin 2 → ℤ) (τ₀ τ₁ τ₂ : ℝ)
    (h0 : l2Seminorm 2 (intVecToReal (Δr 0)) ≤ τ₀) (hτ₀ : τ₀ < Real.sqrt 124100 / 4)
    (h1 : l2Seminorm 2 (intVecToReal (Δr 1)) ≤ τ₁)
    (hτ₁ : τ₁ ≤ (2 * Real.sqrt 406900 - Real.sqrt 124100) / 4)
    (h2 : l2Seminorm 2 (intVecToReal (Δr 2)) ≤ τ₂) (hτ₂ : τ₂ ≤ Real.sqrt 124100 / 4) :
    let M := exam1Moduli
    let R := exam1Lcrm
    let m := exam1Target
    InRobustRange (M 0) R m ∧
      IsOptimalRef (l2Seminorm 2) M 0 ∧
      pairMinDist (l2Seminorm 2) (M 0) (M 1) / 2 - refMinDist (l2Seminorm 2) M 0 / 4 =
        (2 * Real.sqrt 406900 - Real.sqrt 124100) / 4 ∧
      pairMinDist (l2Seminorm 2) (M 0) (M 2) / 2 - refMinDist (l2Seminorm 2) M 0 / 4 =
        Real.sqrt 124100 / 4 ∧
      (∀ j, j ≠ 0 → IsUniqueClosestLatticePoint (l2Seminorm 2)
        (intMatToReal (canonicalGcld (M 0) (M j))) (intVecToReal (Δr j - Δr 0)) 0) ∧
      algo1Terms (l2Seminorm 2) M R 0 (perturbedRem M m Δr) =
        (fun i ↦ M i *ᵥ foldingVec (M i) m) ∧
      algo1FoldingVec (l2Seminorm 2) M R 0 (perturbedRem M m Δr) =
        (fun i ↦ foldingVec (M i) m) ∧
      l2Seminorm 2 (algo1Est (l2Seminorm 2) M R 0 (perturbedRem M m Δr) - intVecToReal m) ≤
        (τ₀ + τ₁ + τ₂) / 3 := by
  intro M R m
  obtain ⟨hdet, _, _, _, hp01, hp02, _, href0, hopt, _⟩ := exam1_step1_bounds
  obtain ⟨_, _, hRfam, _, _, _, _, _, _, _, _, _, hrange⟩ := exam1_step2_lcrm
  have hb1 : pairMinDist (l2Seminorm 2) (M 0) (M 1) / 2 - refMinDist (l2Seminorm 2) M 0 / 4 =
      (2 * Real.sqrt 406900 - Real.sqrt 124100) / 4 := by
    rw [hp01, href0]; ring
  have hb2 : pairMinDist (l2Seminorm 2) (M 0) (M 2) / 2 - refMinDist (l2Seminorm 2) M 0 / 4 =
      Real.sqrt 124100 / 4 := by
    rw [hp02, href0]; ring
  let τ : Fin 3 → ℝ := ![τ₀, τ₁, τ₂]
  have herr : ∀ i, l2Seminorm 2 (intVecToReal (Δr i)) ≤ τ i := fun i ↦ by
    fin_cases i <;> assumption
  have hother : ∀ i : Fin 3, i ≠ 0 →
      τ i ≤ pairMinDist (l2Seminorm 2) (M 0) (M i) / 2 - refMinDist (l2Seminorm 2) M 0 / 4 := by
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · simpa [τ, hb1] using hτ₁
    · simpa [τ, hb2] using hτ₂
  obtain ⟨huniq, hterms, hfold, hest⟩ := cor3_individual_bounds (isDefinite_l2Seminorm 2)
    hdet hRfam hrange herr (href0.symm ▸ hτ₀) hother
  have hsum : (∑ i : Fin 3, τ i) / (3 : ℝ) = (τ₀ + τ₁ + τ₂) / 3 := by
    simp [τ, Fin.sum_univ_three]
  exact ⟨hrange, hopt, hb1, hb2, huniq, hterms, hfold, hsum ▸ hest⟩

/-! ### Section 3: Section 6 numerical simulation setup verification -/

/-- Verification of the Section 6 numerical simulation setup (`L = 3`, `D = 2`): non-commuting
moduli, pairwise GCLDs and exact `ℓ_2` SVP distances, two-stage LCRM `R`, optimal reference `0`
strictly beating `1` (`√1808 / 4 < √7232 / 4`), LCRM parallelepiped membership, and
`InRobustRange` for both reference indices `0` and `1`. -/
theorem sec6_sim1_moduli_range_and_bounds :
    let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![1360, 1788], ![960, 1728]],
        Matrix.of ![![656, 488], ![256, 448]],
        Matrix.of ![![1532, 1576], ![1392, 1656]]]
    let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![733248, 540744], ![655488, 483264]]
    let m : Fin 2 → ℤ := ![515545, 460771]
    let G₁₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![4, 0], ![-256, 3520]]
    let G₁₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![4, 0], ![624, 6600]]
    let G₂₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![4, 0], ![624, 440]]
    let R₁₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![6648, 20448], ![7488, 21888]]
    (∀ i, (M i).det ≠ 0) ∧ ¬ Commute (M 0) (M 1) ∧
      ((M 0).IsGcld (M 1) G₁₂ ∧ (M 0).IsGcld (M 2) G₁₃ ∧ (M 1).IsGcld (M 2) G₂₃) ∧
      (pairMinDist (l2Seminorm 2) (M 0) (M 1) = Real.sqrt 7232 ∧
        pairMinDist (l2Seminorm 2) (M 0) (M 2) = Real.sqrt 16272 ∧
        pairMinDist (l2Seminorm 2) (M 1) (M 2) = Real.sqrt 1808) ∧
      ((M 0).IsLcrm (M 1) R₁₂ ∧ R₁₂.IsLcrm (M 2) R ∧ Matrix.IsLcrmFamily M R) ∧
      IsOptimalRef (l2Seminorm 2) M 0 ∧
      robustnessBound (l2Seminorm 2) M = Real.sqrt 7232 / 4 ∧
      refMinDist (l2Seminorm 2) M 1 / 4 = Real.sqrt 1808 / 4 ∧
      refMinDist (l2Seminorm 2) M 1 / 4 < robustnessBound (l2Seminorm 2) M ∧
      m ∈ intParallelepiped R ∧
      (foldingVec (M 0) m = ![105, 207] ∧ InRobustRange (M 0) R m) ∧
      (foldingVec (M 1) m = ![36, 1007] ∧ InRobustRange (M 1) R m) := by
  intro M R m G₁₂ G₁₃ G₂₃ R₁₂
  have hdet : ∀ i, (M i).det ≠ 0 := by intro i; fin_cases i <;> decide
  have hncomm : ¬ Commute (M 0) (M 1) := by
    intro hc; have h00 := congr_fun₂ hc.eq 0 0; revert h00; decide
  have hg12 : (M 0).IsGcld (M 1) G₁₂ := fin_two_isGcld_of_bezout
    (KA := Matrix.of ![![340, 447], ![25, 33]]) (KB := Matrix.of ![![164, 122], ![12, 9]])
    (P := Matrix.of ![![0, 19], ![1, 0]]) (Q := Matrix.of ![![1, -26], ![-5, -18]])
    (by decide) (by decide) (by decide)
  have hg13 : (M 0).IsGcld (M 2) G₁₃ := fin_two_isGcld_of_bezout
    (KA := Matrix.of ![![340, 447], ![-32, -42]]) (KB := Matrix.of ![![383, 394], ![-36, -37]])
    (P := Matrix.of ![![-1, -17], ![-1, -1]]) (Q := Matrix.of ![![0, 7], ![2, 9]])
    (by decide) (by decide) (by decide)
  have hg23 : (M 1).IsGcld (M 2) G₂₃ := fin_two_isGcld_of_bezout
    (KA := Matrix.of ![![164, 122], ![-232, -172]])
    (KB := Matrix.of ![![383, 394], ![-540, -555]])
    (P := Matrix.of ![![-1, -1], ![61, -27]]) (Q := Matrix.of ![![-19, 8], ![0, 1]])
    (by decide) (by decide) (by decide)
  have hp01 : pairMinDist (l2Seminorm 2) (M 0) (M 1) = Real.sqrt 7232 :=
    fin_two_pairMinDist_of_gauss hg12 (by decide) (U := Matrix.of ![![14, -27], ![1, -2]])
      (by decide) (by decide) (by decide) (by decide)
  have hp02 : pairMinDist (l2Seminorm 2) (M 0) (M 2) = Real.sqrt 16272 :=
    fin_two_pairMinDist_of_gauss hg13 (by decide) (U := Matrix.of ![![-21, -32], ![2, 3]])
      (by decide) (by decide) (by decide) (by decide)
  have hp12 : pairMinDist (l2Seminorm 2) (M 1) (M 2) = Real.sqrt 1808 :=
    fin_two_pairMinDist_of_gauss hg23 (by decide) (U := Matrix.of ![![7, 5], ![-10, -7]])
      (by decide) (by decide) (by decide) (by decide)
  have hR12 : (M 0).IsLcrm (M 1) R₁₂ := fin_two_isLcrm_of_bezout (hdet 0) (hdet 1)
    (P := Matrix.of ![![-3, -6], ![6, 16]]) (Q := Matrix.of ![![-4, -9], ![19, 54]])
    (U := Matrix.of ![![42, 144], ![-2, -8]]) (V := Matrix.of ![![18, -35], ![-1, 2]])
    (by decide) (by decide) (by decide)
  have hR : R₁₂.IsLcrm (M 2) R := fin_two_isLcrm_of_bezout (by decide) (hdet 2)
    (P := Matrix.of ![![-348, -257], ![149, 110]]) (Q := Matrix.of ![![528, 390], ![-48, -36]])
    (U := Matrix.of ![![86, -619], ![-5, 36]]) (V := Matrix.of ![![238, 73], ![-14, -6]])
    (by decide) (by decide) (by decide)
  have hR0 : Matrix.IsLcrmFamily (fun i : Fin 1 ↦ (fun j : Fin 2 ↦ M j.castSucc) i.castSucc)
      (M 0) :=
    Matrix.isLcrmFamily_iff.mpr ⟨hdet 0, fun i ↦ by fin_cases i; exact Matrix.IsLeftDivisor.refl _,
      fun _ _ hC ↦ hC 0⟩
  have hRfam : Matrix.IsLcrmFamily M R :=
    (lcrmFamily_fin_succ_iff ((lcrmFamily_fin_succ_iff hR0).mpr hR12)).mpr hR
  have href0 : refMinDist (l2Seminorm 2) M 0 = Real.sqrt 7232 := by
    rw [refMinDist_fin_three_eq (j₀ := 1) (j₁ := 2) (by decide) (by decide) (by decide)
      (by rw [hp01, hp02]; exact Real.sqrt_le_sqrt (by norm_num)), hp01]
  have href1 : refMinDist (l2Seminorm 2) M 1 = Real.sqrt 1808 := by
    rw [refMinDist_fin_three_eq (j₀ := 2) (j₁ := 0) (by decide) (by decide) (by decide)
      (by rw [hp12, pairMinDist_comm, hp01]; exact Real.sqrt_le_sqrt (by norm_num)), hp12]
  have href2 : refMinDist (l2Seminorm 2) M 2 = Real.sqrt 1808 := by
    rw [refMinDist_fin_three_eq (j₀ := 1) (j₁ := 0) (by decide) (by decide) (by decide)
      (by rw [pairMinDist_comm, hp12, pairMinDist_comm, hp02]
          exact Real.sqrt_le_sqrt (by norm_num)),
      pairMinDist_comm, hp12]
  have hopt : IsOptimalRef (l2Seminorm 2) M 0 := by
    rw [isOptimalRef_def, isOptimalRefOn_iff_forall_le]
    refine ⟨Finset.mem_univ 0, fun i _ ↦ ?_⟩
    rw [← refMinDist_def, ← refMinDist_def]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · exact le_rfl
    · rw [href1, href0]; exact Real.sqrt_le_sqrt (by norm_num)
    · rw [href2, href0]; exact Real.sqrt_le_sqrt (by norm_num)
  have hrob : robustnessBound (l2Seminorm 2) M = Real.sqrt 7232 / 4 := by
    rw [hopt.robustnessBound_eq, href0]
  have hlt : refMinDist (l2Seminorm 2) M 1 / 4 < robustnessBound (l2Seminorm 2) M := by
    rw [href1, hrob]
    exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)
  have hm_in_R : m ∈ intParallelepiped R :=
    mem_intParallelepiped_of_mulVec_eq_smul (d := 4118400) (num := ![617281, 3089448])
      (by decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
  have hfold0 : foldingVec (M 0) m = ![105, 207] :=
    (foldingVec_and_intRemainder_of_mulVec_eq_smul (hdet 0) (n := ![105, 207])
      (r := ![2629, 2275]) (d := 158400) (num := ![118803, 142540]) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)).1
  have hrange0 : InRobustRange (M 0) R m := by
    rw [inRobustRange_iff_foldingVec_mem (hdet 0)
      (K := Matrix.of ![![150, 111], ![296, 218]]) (by decide), hfold0]
    exact mem_intParallelepiped_of_mulVec_eq_smul (d := 52) (num := ![29, 10])
      (by decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
  have hfold1 : foldingVec (M 1) m = ![36, 1007] :=
    (foldingVec_and_intRemainder_of_mulVec_eq_smul (hdet 1) (n := ![36, 1007])
      (r := ![513, 419]) (d := 21120) (num := ![3169, 17942]) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)).1
  have hrange1 : InRobustRange (M 1) R m := by
    rw [inRobustRange_iff_foldingVec_mem (hdet 1)
      (K := Matrix.of ![![51, 38], ![1434, 1057]]) (by decide), hfold1]
    exact mem_intParallelepiped_of_mulVec_eq_smul (d := 585) (num := ![214, 267])
      (by decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
  exact ⟨hdet, hncomm, ⟨hg12, hg13, hg23⟩, ⟨hp01, hp02, hp12⟩, ⟨hR12, hR, hRfam⟩,
    hopt, hrob, by rw [href1], hlt, hm_in_R, ⟨hfold0, hrange0⟩, ⟨hfold1, hrange1⟩⟩

end Papers.arxiv_2311_11804
