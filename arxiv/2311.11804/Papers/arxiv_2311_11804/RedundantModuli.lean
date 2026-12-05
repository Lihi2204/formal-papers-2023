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

public import Papers.arxiv_2311_11804.ReferenceRange

/-!
# Redundant Moduli Deletion, 2D Lagrange–Gauss SVP, and Optimality Counterexamples

This module formalizes exact Euclidean shortest-vector evaluations for integer scalar lattices and
two-dimensional Lagrange–Gauss-reduced bases, the effect of deleting a left-divisor redundant
modulus on pairwise greatest common left divisors, robustness bounds, and dynamic reconstruction
ranges, together with explicit `2 × 2` integer-matrix counterexamples to two boundary claims in
the source proof:

1. **Scalar and two-dimensional Lagrange–Gauss Euclidean SVP evaluations**:
   `latticeMinDist_smul_one_l2` for `c • (1 : Matrix (Fin D) (Fin D) ℤ)` (`c ≠ 0`) and
   `latticeMinDist_l2_fin_two_of_gauss_reduced` for nonsingular `2 × 2` real matrices right-reduced
   by unimodular integer matrices.
2. **Redundant left-divisor moduli and dynamic-range preservation**: when `(M i₂).IsLeftDivisor
   (M i₁)` (`M i₁ = M i₂ * P`), `canonicalGcld (M i₂) (M j)` left-divides `canonicalGcld (M i₁)
   (M j)`, `pairMinDist ν (M i₂) (M j) ≤ pairMinDist ν (M i₁) (M j)`, `refMinDist ν M i₂ ≤
   refMinDist ν M i₁`, `robustnessBound ν M` splits as a maximum over `i ≠ i₂` and `i₂` and cannot
   exceed `robustnessBoundOn ν M (Finset.univ.erase i₂)`, `Matrix.IsLcrmFamily` is unchanged upon
   deleting `i₂`, and there exists a non-redundant optimal reference `l₀ ≠ i₂` preserving
   `InRobustRange (M l₀) R m`.
3. **Genuine-carrier `2 × 2` counterexamples**: `cor2_counterexample_redundant_isOptimalRef`
   (`L = 3`, distinct, non-commuting, nonsingular) showing a left-divisor modulus `M 2` can still
   satisfy `IsOptimalRef (l2Seminorm 2) M 2`, and `cor2_counterexample_reoptimized_range_ne`
   (`L = 4`, distinct, nonsingular) showing that re-optimizing the reference index after deleting a
   redundant modulus strictly increases the robustness bound while shifting the optimal reference
   locus and altering `InRobustRange`.

## Main declarations

* `Papers.arxiv_2311_11804.latticeMinDist_smul_one_l2`,
  `Papers.arxiv_2311_11804.latticeMinDist_l2_fin_two_of_gauss_reduced`: exact Euclidean SVP
  evaluations for integer scalar multiples of the identity and `2 × 2` Lagrange–Gauss-reduced
  bases.
* `Papers.arxiv_2311_11804.cor2_gcld_isLeftDivisor_and_pairMinDist_le`,
  `Papers.arxiv_2311_11804.cor2_refMinDist_le`,
  `Papers.arxiv_2311_11804.cor2_robustnessBound_eq_max`,
  `Papers.arxiv_2311_11804.cor2_robustnessBound_le`,
  `Papers.arxiv_2311_11804.cor2_isLcrmFamily_erase_iff`,
  `Papers.arxiv_2311_11804.cor2_inRobustRange_erase_iff`,
  `Papers.arxiv_2311_11804.cor2_exists_optimalRef_ne_unchanged_range`: redundant left-divisor
  modulus deletion, robustness-bound monotonicity, LCRM preservation, and non-redundant optimal
  reference existence.
* `Papers.arxiv_2311_11804.cor2_counterexample_redundant_isOptimalRef`,
  `Papers.arxiv_2311_11804.cor2_counterexample_reoptimized_range_ne`: `2 × 2` counterexamples
  under standard Lean axioms.

## Source correspondence

Corresponds to `two-column.tex` (`arXiv:2311.11804v1`):
* Section `\label{sec2}`, item 2 (`\label{svp}`, Eq. 2) and Section `\label{sec4}`, Example
  `\label{exam1}`: `latticeMinDist_smul_one_l2`, `latticeMinDist_l2_fin_two_of_gauss_reduced`.
* Section `\label{sec4}`, Corollary `\label{cor2}` and Eq. `\label{qiang}` (lines 820–842):
  `cor2_gcld_isLeftDivisor_and_pairMinDist_le`, `cor2_refMinDist_le`,
  `cor2_robustnessBound_eq_max`, `cor2_robustnessBound_le`, `cor2_isLcrmFamily_erase_iff`,
  `cor2_inRobustRange_erase_iff`, `cor2_exists_optimalRef_ne_unchanged_range`,
  `cor2_counterexample_redundant_isOptimalRef`, `cor2_counterexample_reoptimized_range_ne`.

## Formalization Notes

Two subtle points in Corollary `\label{cor2}` and its proof (`two-column.tex`, lines 822–841,
`arXiv:2311.11804v1`) are resolved here on canonical matrix carriers:
* At line 839, the proof states that `M_L` is impossible to be an optimal reference modulus
  (`l_0 ≠ L` in `(\ref{findd})`) because `λ_{L(M_{1j})} ≥ λ_{L(M_{Lj})}` for `2 ≤ j ≤ L - 1`.
  Since the inequality is weak, equality can hold across all pairs, allowing `M_L` itself to
  satisfy `(\ref{findd})`, as witnessed by `cor2_counterexample_redundant_isOptimalRef`. What holds
  in general (`cor2_exists_optimalRef_ne_unchanged_range`) is that *there exists* an optimal
  reference index `l_0 ≠ i_2` (taking `l_0 = i_1` whenever `i_2` attains the maximum).
* At lines 823–824 and 839–841, deleting `M_{i_2}` can strictly increase the max-min robustness
  bound `(\ref{condition_suf211})` on the reduced family while preserving `lcrm`. However, if the
  reference index is re-optimized on the reduced family via `(\ref{findd})` to achieve that
  strictly larger bound, the new optimal reference `M_{l_0'}` can differ from every full-family
  optimal reference `M_{l_0}`, changing the non-diagonal dynamic range `(\ref{rrange11})`, as
  witnessed by `cor2_counterexample_reoptimized_range_ne`. Retaining a non-redundant full-family
  optimal reference `l_0 ≠ i_2` preserves `InRobustRange (M l_0) R m` and guarantees a deleted-set
  reference bound of at least `robustnessBound ν M` (`cor2_exists_optimalRef_ne_unchanged_range`).
-/

public section

namespace Papers.arxiv_2311_11804

open scoped Matrix

/-! ### Section 1: Scalar and two-dimensional Lagrange–Gauss Euclidean SVP evaluations -/

/-- Euclidean `ℓ_2` minimum distance of the integer scalar lattice `c • 1` in positive dimension
equals `|(c : ℝ)|`. -/
theorem latticeMinDist_smul_one_l2 {D : ℕ} [NeZero D] {c : ℤ} (hc : c ≠ 0) :
    latticeMinDist (l2Seminorm D) (intMatToReal (c • (1 : Matrix (Fin D) (Fin D) ℤ))) =
      |(c : ℝ)| := by
  let A : Matrix (Fin D) (Fin D) ℝ := intMatToReal (c • (1 : Matrix (Fin D) (Fin D) ℤ))
  have hA_apply (n : Fin D → ℤ) : A *ᵥ intVecToReal n = fun i ↦ (c : ℝ) * (n i : ℝ) := by
    ext i
    simp [A, intMatToReal_smul, intMatToReal_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  let v₀ : Fin D → ℝ := A *ᵥ intVecToReal (Pi.single 0 1)
  have hv₀_mem : v₀ ∈ realLattice A := mulVec_intVecToReal_mem_realLattice A _
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hi : (A *ᵥ intVecToReal (Pi.single 0 1)) 0 = 0 := congrFun h0 0
    rw [hA_apply] at hi
    simp [hc] at hi
  have hv₀_norm : l2Seminorm D v₀ = |(c : ℝ)| := by
    rw [l2Seminorm_apply]
    have hsum : (∑ i : Fin D, v₀ i ^ 2) = (c : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single 0]
      · simp [v₀, hA_apply]
      · intro j _ hj0; simp [v₀, hA_apply, hj0]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    rw [hsum, Real.sqrt_sq_eq_abs]
  refine le_antisymm (hv₀_norm ▸ latticeMinDist_le_of_mem_ne_zero hv₀_mem hv₀_ne) ?_
  rw [latticeMinDist_def]
  refine le_csInf ⟨l2Seminorm D v₀, v₀, hv₀_mem, hv₀_ne, rfl⟩ ?_
  rintro _ ⟨v, hv_mem, hv_ne, rfl⟩
  rcases mem_realLattice_iff.mp hv_mem with ⟨n, rfl⟩
  have hn_ne : n ≠ 0 := fun hn0 ↦ hv_ne (by simp [hn0])
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin D, n i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hn_ne (funext hall)
  have h1 : (1 : ℝ) ≤ (n i₀ : ℝ) ^ 2 := by
    have hz0 : 0 < n i₀ ^ 2 := by rw [sq]; exact mul_self_pos.mpr hi₀
    have hz : 1 ≤ n i₀ ^ 2 := by omega
    exact_mod_cast hz
  have hsq : |(c : ℝ)| ^ 2 ≤ l2Seminorm D (A *ᵥ intVecToReal n) ^ 2 := by
    rw [sq_abs, l2Seminorm_sq]
    calc (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n i₀ : ℝ) ^ 2 := le_mul_of_one_le_right (sq_nonneg _) h1
      _ = (A *ᵥ intVecToReal n) i₀ ^ 2 := by rw [hA_apply]; ring
      _ ≤ ∑ i : Fin D, (A *ᵥ intVecToReal n) i ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  exact (abs_le_of_sq_le_sq' hsq (apply_nonneg (l2Seminorm D) _)).2

private lemma one_le_int_quad_of_ne_zero {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  have hpos : 0 < 4 * (a ^ 2 + a * b + b ^ 2) := by
    have hid : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
    rw [hid]
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := hne.resolve_right (by decide)
      have ha2 : 0 < a ^ 2 := by rw [sq]; exact mul_self_pos.mpr ha
      linarith
    · have hb2 : 0 < b ^ 2 := by rw [sq]; exact mul_self_pos.mpr hb
      have hsq : 0 ≤ (2 * a + b) ^ 2 := sq_nonneg (2 * a + b)
      linarith
  have h1 : 1 ≤ a ^ 2 + a * b + b ^ 2 := by omega
  exact_mod_cast h1

/-- **2D Lagrange–Gauss SVP evaluation**: if `U : Matrix (Fin 2) (Fin 2) ℤ` is unimodular and
the columns `b₁ = (M * intMatToReal U).col 0`, `b₂ = (M * intMatToReal U).col 1` of a nonsingular
`2 × 2` real matrix `M` satisfy `l2Seminorm 2 b₁ ≤ l2Seminorm 2 b₂` and
`2 * |b₁ 0 * b₂ 0 + b₁ 1 * b₂ 1| ≤ l2Seminorm 2 b₁ ^ 2`, then
`latticeMinDist (l2Seminorm 2) M = l2Seminorm 2 b₁`. -/
theorem latticeMinDist_l2_fin_two_of_gauss_reduced {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.det ≠ 0) {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnit U.det)
    (h12 : l2Seminorm 2 ((M * intMatToReal U).col 0) ≤
      l2Seminorm 2 ((M * intMatToReal U).col 1))
    (hred : 2 * |(M * intMatToReal U).col 0 0 * (M * intMatToReal U).col 1 0 +
      (M * intMatToReal U).col 0 1 * (M * intMatToReal U).col 1 1| ≤
      l2Seminorm 2 ((M * intMatToReal U).col 0) ^ 2) :
    latticeMinDist (l2Seminorm 2) M = l2Seminorm 2 ((M * intMatToReal U).col 0) := by
  rw [← latticeMinDist_mul_intMatToReal_of_isUnit_det (l2Seminorm 2) M hU]
  let A := M * intMatToReal U
  let b₁ := A.col 0
  let b₂ := A.col 1
  have hA_det : A.det ≠ 0 := by
    rw [Matrix.det_mul, intMatToReal_det]
    exact mul_ne_zero hM (Int.cast_ne_zero.mpr hU.ne_zero)
  have hb₁_eq : b₁ = A *ᵥ intVecToReal ![1, 0] := by
    ext i; simp [b₁, Matrix.col, Matrix.mulVec, dotProduct]
  have hb₁_mem : b₁ ∈ realLattice A := hb₁_eq ▸ mulVec_intVecToReal_mem_realLattice A ![1, 0]
  have hb₁_ne : b₁ ≠ 0 := by
    intro h0
    have hinv := congrArg (A⁻¹ *ᵥ ·) (hb₁_eq.symm.trans h0)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det.isUnit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    have h10 := congrFun hinv 0
    simp at h10
  refine le_antisymm (latticeMinDist_le_of_mem_ne_zero hb₁_mem hb₁_ne) ?_
  rw [latticeMinDist_def]
  refine le_csInf ⟨l2Seminorm 2 b₁, b₁, hb₁_mem, hb₁_ne, rfl⟩ ?_
  rintro _ ⟨v, hv_mem, hv_ne, rfl⟩
  rcases mem_realLattice_iff.mp hv_mem with ⟨n, rfl⟩
  have hn_ne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hn0 : n = 0 := by ext i; fin_cases i <;> simp [hall]
    exact hv_ne (by simp [hn0])
  let B₁ : ℝ := l2Seminorm 2 b₁ ^ 2
  let B₂ : ℝ := l2Seminorm 2 b₂ ^ 2
  let IP : ℝ := b₁ 0 * b₂ 0 + b₁ 1 * b₂ 1
  have hB₁_le_B₂ : B₁ ≤ B₂ := pow_le_pow_left₀ (apply_nonneg (l2Seminorm 2) b₁) h12 2
  have hIP : -B₁ ≤ 2 * IP ∧ 2 * IP ≤ B₁ := by
    have habs : |2 * IP| ≤ B₁ := by simpa [abs_mul, B₁, IP, b₁, b₂] using hred
    exact abs_le.mp habs
  have hv_sq : l2Seminorm 2 (A *ᵥ intVecToReal n) ^ 2 =
      (n 0 : ℝ) ^ 2 * B₁ + (n 0 : ℝ) * (n 1 : ℝ) * (2 * IP) + (n 1 : ℝ) ^ 2 * B₂ := by
    have hB₁_sum : B₁ = b₁ 0 ^ 2 + b₁ 1 ^ 2 := by
      dsimp [B₁]; rw [l2Seminorm_sq, Fin.sum_univ_two]
    have hB₂_sum : B₂ = b₂ 0 ^ 2 + b₂ 1 ^ 2 := by
      dsimp [B₂]; rw [l2Seminorm_sq, Fin.sum_univ_two]
    rw [l2Seminorm_sq, Fin.sum_univ_two, hB₁_sum, hB₂_sum]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, intVecToReal_apply, b₁, b₂,
      Matrix.col_apply, IP]
    ring
  have hlow : B₁ ≤ l2Seminorm 2 (A *ᵥ intVecToReal n) ^ 2 := by
    rw [hv_sq]
    by_cases hxy : 0 ≤ (n 0 : ℝ) * (n 1 : ℝ)
    · have hq : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 - (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2 := by
        have h := one_le_int_quad_of_ne_zero (a := n 0) (b := -n 1)
          (hn_ne.imp id neg_ne_zero.mpr)
        push_cast at h
        linarith
      nlinarith [mul_nonneg (sq_nonneg (n 1 : ℝ)) (sub_nonneg.mpr hB₁_le_B₂)]
    · have hq := one_le_int_quad_of_ne_zero hn_ne
      nlinarith [mul_nonneg (sq_nonneg (n 1 : ℝ)) (sub_nonneg.mpr hB₁_le_B₂)]
  exact (abs_le_of_sq_le_sq' hlow (apply_nonneg (l2Seminorm 2) _)).2

/-! ### Section 2: Redundant left-divisor moduli, robustness bounds, and dynamic range -/

/-- If `(M i₂).IsLeftDivisor (M i₁)` for nonsingular integer matrices in positive dimension, then
for every `j`, `canonicalGcld (M i₂) (M j)` left-divides `canonicalGcld (M i₁) (M j)` and
`pairMinDist ν (M i₂) (M j) ≤ pairMinDist ν (M i₁) (M j)`. -/
theorem cor2_gcld_isLeftDivisor_and_pairMinDist_le {D L : ℕ} [NeZero D]
    (ν : Seminorm ℝ (Fin D → ℝ)) {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) {i₁ i₂ : Fin L} (hdvd : (M i₂).IsLeftDivisor (M i₁))
    (j : Fin L) :
    (canonicalGcld (M i₂) (M j)).IsLeftDivisor (canonicalGcld (M i₁) (M j)) ∧
      pairMinDist ν (M i₂) (M j) ≤ pairMinDist ν (M i₁) (M j) := by
  have hG₂ := Matrix.isGcld_iff.mp (isGcld_canonicalGcld (M i₂) (M j))
  have hG₁ := Matrix.isGcld_iff.mp (isGcld_canonicalGcld (M i₁) (M j))
  have hgcld_dvd : (canonicalGcld (M i₂) (M j)).IsLeftDivisor (canonicalGcld (M i₁) (M j)) :=
    hG₁.2.2 _ (hG₂.1.trans hdvd) hG₂.2.1
  refine ⟨hgcld_dvd, ?_⟩
  rcases Matrix.isLeftDivisor_iff.mp hgcld_dvd with ⟨Q, hQ⟩
  have hdet₁ : (canonicalGcld (M i₁) (M j)).det ≠ 0 :=
    canonicalGcld_det_ne_zero (Or.inl (hM i₁))
  have hdet₂ : (canonicalGcld (M i₂) (M j)).det ≠ 0 :=
    canonicalGcld_det_ne_zero (Or.inl (hM i₂))
  have hQ_det : Q.det ≠ 0 := fun h0 ↦ hdet₁ (by rw [hQ, Matrix.det_mul, h0, mul_zero])
  rw [pairMinDist_def, pairMinDist_def, scaledPairMinDist_def, scaledPairMinDist_def,
    Matrix.one_mul, Matrix.one_mul, hQ, intMatToReal_mul]
  exact latticeMinDist_le_mul_intMatToReal (intMatToReal_det_ne_zero_iff.mpr hdet₂) hQ_det

/-- Whenever `(M i₂).IsLeftDivisor (M i₁)` with `i₁ ≠ i₂` and `2 ≤ L` for nonsingular moduli in
positive dimension, `refMinDist ν M i₂ ≤ refMinDist ν M i₁`. -/
theorem cor2_refMinDist_le {D L : ℕ} [NeZero D] (ν : Seminorm ℝ (Fin D → ℝ))
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} (hL : 2 ≤ L) (hM : ∀ i, (M i).det ≠ 0)
    {i₁ i₂ : Fin L} (hne : i₁ ≠ i₂) (hdvd : (M i₂).IsLeftDivisor (M i₁)) :
    refMinDist ν M i₂ ≤ refMinDist ν M i₁ := by
  have hcard : 2 ≤ (Finset.univ : Finset (Fin L)).card := by simpa using hL
  rw [refMinDist_def, refMinDist_def]
  refine (le_refMinDistOn_iff (erase_nonempty_of_two_le_card hcard i₁)).mpr fun j hj hj₁ ↦ ?_
  by_cases hj₂ : j = i₂
  · subst hj₂
    rw [scaledPairMinDist_comm]
    exact refMinDistOn_le_scaledPairMinDist ν 1 M (Finset.mem_univ i₁) hne
  · refine (refMinDistOn_le_scaledPairMinDist ν 1 M hj hj₂).trans ?_
    simpa only [pairMinDist_def] using
      (cor2_gcld_isLeftDivisor_and_pairMinDist_le ν hM hdvd j).2

/-- Decomposition of the full-family robustness bound into the maximum over indices `i ≠ i₂` and
the `i₂`-th reference bound. -/
theorem cor2_robustnessBound_eq_max {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (hL : 2 ≤ L) (i₂ : Fin L) :
    robustnessBound ν M =
      max (((Finset.univ : Finset (Fin L)).erase i₂).sup'
        (erase_nonempty_of_two_le_card (by simpa using hL) i₂)
        (fun i ↦ refMinDist ν M i / 4))
        (refMinDist ν M i₂ / 4) := by
  have hne : ((Finset.univ : Finset (Fin L)).erase i₂).Nonempty :=
    erase_nonempty_of_two_le_card (by simpa using hL) i₂
  have hmax : ∀ i : Fin L, refMinDist ν M i ≤ maxMinDist ν M := fun i ↦ by
    rw [refMinDist_def, maxMinDist_def]
    exact refMinDistOn_le_maxMinDistOn ν 1 M (Finset.mem_univ i)
  refine le_antisymm ?_ (max_le
    (Finset.sup'_le hne _ fun i _ ↦ by rw [robustnessBound_def]; linarith [hmax i])
    (by rw [robustnessBound_def]; linarith [hmax i₂]))
  have : NeZero L := ⟨by omega⟩
  obtain ⟨l₀, hl₀⟩ := exists_isOptimalRef ν M
  rw [IsOptimalRef.robustnessBound_eq hl₀]
  by_cases hl : l₀ = i₂
  · subst hl; exact le_max_right _ _
  · exact le_max_of_le_left (Finset.le_sup' (fun i ↦ refMinDist ν M i / 4)
      (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l₀⟩))

/-- Deleting a left-divisor modulus `M i₂` (`(M i₂).IsLeftDivisor (M i₁)`, `i₁ ≠ i₂`, `3 ≤ L`)
never decreases the max-min robustness bound:
`robustnessBoundOn ν M Finset.univ ≤ robustnessBoundOn ν M (Finset.univ.erase i₂)`. -/
theorem cor2_robustnessBound_le {D L : ℕ} [NeZero D] (ν : Seminorm ℝ (Fin D → ℝ))
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} (hL : 3 ≤ L) (hM : ∀ i, (M i).det ≠ 0)
    {i₁ i₂ : Fin L} (hne : i₁ ≠ i₂) (hdvd : (M i₂).IsLeftDivisor (M i₁)) :
    robustnessBoundOn ν M Finset.univ ≤ robustnessBoundOn ν M (Finset.univ.erase i₂) := by
  let S' : Finset (Fin L) := Finset.univ.erase i₂
  have hcard' : 2 ≤ S'.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₂), Finset.card_fin]; omega
  have hi₁_mem : i₁ ∈ S' := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
  have hmax : maxMinDistOn ν 1 M Finset.univ ≤ maxMinDistOn ν 1 M S' := by
    refine (maxMinDistOn_le_iff ⟨i₁, Finset.mem_univ i₁⟩).mpr fun i _ ↦ ?_
    by_cases hi₂ : i = i₂
    · subst i
      calc refMinDistOn ν 1 M Finset.univ i₂
          ≤ refMinDistOn ν 1 M Finset.univ i₁ := by
            simpa only [refMinDist_def] using cor2_refMinDist_le ν (by omega) hM hne hdvd
        _ ≤ refMinDistOn ν 1 M S' i₁ :=
            refMinDistOn_le_of_subset ν 1 M (Finset.subset_univ S')
              (erase_nonempty_of_two_le_card hcard' i₁)
        _ ≤ maxMinDistOn ν 1 M S' := refMinDistOn_le_maxMinDistOn ν 1 M hi₁_mem
    · have hi_mem : i ∈ S' := Finset.mem_erase.mpr ⟨hi₂, Finset.mem_univ i⟩
      exact (refMinDistOn_le_of_subset ν 1 M (Finset.subset_univ S')
        (erase_nonempty_of_two_le_card hcard' i)).trans
        (refMinDistOn_le_maxMinDistOn ν 1 M hi_mem)
  rw [robustnessBoundOn_def, robustnessBoundOn_def]
  linarith

/-- Deleting a left-divisor modulus `M i₂` (`(M i₂).IsLeftDivisor (M i₁)`, `i₁ ≠ i₂`) preserves
the set of LCRM matrices `R`. -/
theorem cor2_isLcrmFamily_erase_iff {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    {R : Matrix (Fin D) (Fin D) ℤ} {i₁ i₂ : Fin L} (hne : i₁ ≠ i₂)
    (hdvd : (M i₂).IsLeftDivisor (M i₁)) :
    Matrix.IsLcrmFamily M R ↔ Matrix.IsLcrmFamily (fun j : {k : Fin L // k ≠ i₂} ↦ M j.1) R :=
  Matrix.isLcrmFamily_subtype_ne_iff hne hdvd

/-- Retaining a non-redundant reference index `l₀ ≠ i₂` when deleting a left-divisor modulus `M i₂`
preserves both `Matrix.IsLcrmFamily` and `InRobustRange` for every matrix `R` and vector `m`. -/
theorem cor2_inRobustRange_erase_iff {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    {i₁ i₂ l₀ : Fin L} (hne : i₁ ≠ i₂) (hdvd : (M i₂).IsLeftDivisor (M i₁)) (hl₀ : l₀ ≠ i₂)
    (R : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ) :
    (Matrix.IsLcrmFamily M R ∧ InRobustRange (M l₀) R m) ↔
      (Matrix.IsLcrmFamily (fun j : {k : Fin L // k ≠ i₂} ↦ M j.1) R ∧
        InRobustRange ((fun j : {k : Fin L // k ≠ i₂} ↦ M j.1) ⟨l₀, hl₀⟩) R m) :=
  and_congr_left' (cor2_isLcrmFamily_erase_iff hne hdvd)

/-- When `(M i₂).IsLeftDivisor (M i₁)` with `i₁ ≠ i₂` and `3 ≤ L` for nonsingular moduli in
positive dimension, there exists a non-redundant optimal reference index `l₀ ≠ i₂` whose
reference robustness bound on the deleted family is at least `robustnessBound ν M` and whose
robust reconstruction range `InRobustRange (M l₀) R m` on the deleted family `{k // k ≠ i₂}`
remains unchanged for every shared LCRM `R`. -/
theorem cor2_exists_optimalRef_ne_unchanged_range {D L : ℕ} [NeZero D]
    (ν : Seminorm ℝ (Fin D → ℝ)) {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hL : 3 ≤ L) (hM : ∀ i, (M i).det ≠ 0) {i₁ i₂ : Fin L} (hne : i₁ ≠ i₂)
    (hdvd : (M i₂).IsLeftDivisor (M i₁)) :
    ∃ (l₀ : Fin L) (hl₀ : l₀ ≠ i₂),
      IsOptimalRef ν M l₀ ∧
      robustnessBound ν M ≤ refMinDistOn ν 1 M (Finset.univ.erase i₂) l₀ / 4 ∧
      refMinDistOn ν 1 (fun j : {k : Fin L // k ≠ i₂} ↦ M j.1) Finset.univ ⟨l₀, hl₀⟩ =
        refMinDistOn ν 1 M (Finset.univ.erase i₂) l₀ ∧
      ∀ R : Matrix (Fin D) (Fin D) ℤ,
        (Matrix.IsLcrmFamily M R ↔
          Matrix.IsLcrmFamily (fun j : {k : Fin L // k ≠ i₂} ↦ M j.1) R) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨lstar, hlstar⟩ := exists_isOptimalRef ν M
  have hex : ∃ l₀ : Fin L, l₀ ≠ i₂ ∧ IsOptimalRef ν M l₀ := by
    by_cases hstar : lstar = i₂
    · subst hstar
      refine ⟨i₁, hne, ?_⟩
      rw [isOptimalRef_iff] at hlstar ⊢
      refine le_antisymm ?_ (hlstar ▸ cor2_refMinDist_le ν (by omega) hM hne hdvd)
      rw [refMinDist_def, maxMinDist_def]
      exact refMinDistOn_le_maxMinDistOn ν 1 M (Finset.mem_univ i₁)
    · exact ⟨lstar, hstar, hlstar⟩
  obtain ⟨l₀, hl₀, hopt⟩ := hex
  let S' : Finset (Fin L) := Finset.univ.erase i₂
  have hcard' : 2 ≤ S'.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₂), Finset.card_fin]; omega
  have hbd : robustnessBound ν M ≤ refMinDistOn ν 1 M S' l₀ / 4 := by
    have hle := refMinDistOn_le_of_subset ν 1 M (Finset.subset_univ S')
      (erase_nonempty_of_two_le_card hcard' l₀)
    rw [robustnessBound_def, ← isOptimalRef_iff.mp hopt, refMinDist_def]
    linarith
  let M' : {k : Fin L // k ≠ i₂} → Matrix (Fin D) (Fin D) ℤ := fun j ↦ M j.1
  have hsub_eq : refMinDistOn ν 1 M' Finset.univ ⟨l₀, hl₀⟩ = refMinDistOn ν 1 M S' l₀ := by
    have hne_S' := erase_nonempty_of_two_le_card hcard' l₀
    have hne_sub : ((Finset.univ : Finset {k : Fin L // k ≠ i₂}).erase ⟨l₀, hl₀⟩).Nonempty := by
      obtain ⟨j, hj⟩ := hne_S'
      rcases Finset.mem_erase.mp hj with ⟨hjl₀, hjS'⟩
      rcases Finset.mem_erase.mp hjS' with ⟨hji₂, _⟩
      exact ⟨⟨j, hji₂⟩, Finset.mem_erase.mpr ⟨fun h ↦ hjl₀ (congrArg Subtype.val h),
        Finset.mem_univ _⟩⟩
    refine le_antisymm ?_ ?_
    · refine (le_refMinDistOn_iff hne_S').mpr fun j hjS' hjl₀ ↦ ?_
      rcases Finset.mem_erase.mp hjS' with ⟨hji₂, _⟩
      exact refMinDistOn_le_scaledPairMinDist ν 1 M' (i := ⟨l₀, hl₀⟩)
        (Finset.mem_univ ⟨j, hji₂⟩) (fun h ↦ hjl₀ (congrArg Subtype.val h))
    · refine (le_refMinDistOn_iff hne_sub).mpr fun j _ hjl₀ ↦ ?_
      have hjS' : j.1 ∈ S' := Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩
      exact refMinDistOn_le_scaledPairMinDist ν 1 M hjS' (fun h ↦ hjl₀ (Subtype.ext h))
  exact ⟨l₀, hl₀, hopt, hbd, hsub_eq, fun R ↦ cor2_isLcrmFamily_erase_iff hne hdvd⟩

/-! ### Section 3: Genuine-carrier `2 × 2` optimality and re-optimization counterexamples -/

private lemma isGcld_right_of_isLeftDivisor {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℤ}
    (h : B.IsLeftDivisor A) : A.IsGcld B B :=
  Matrix.isGcld_iff.mpr ⟨h, Matrix.IsLeftDivisor.refl B, fun _ _ hCB ↦ hCB⟩

/-- Genuine-carrier `2 × 2` counterexample (`L = 3`) showing that a redundant left-divisor
modulus `M 2` (`(M 2).IsLeftDivisor (M 0)`) in a distinct non-commuting nonsingular family `M`
can still satisfy `IsOptimalRef (l2Seminorm 2) M 2`. -/
theorem cor2_counterexample_redundant_isOptimalRef :
    let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![6, 2], ![0, 6]],
        Matrix.of ![![10, 0], ![2, 10]],
        Matrix.of ![![2, 0], ![0, 2]]]
    Function.Injective M ∧
      (∀ i, (M i).det ≠ 0) ∧
      ¬ Commute (M 0) (M 1) ∧
      (M 2).IsLeftDivisor (M 0) ∧
      IsOptimalRef (l2Seminorm 2) M 2 := by
  intro M
  have hinj : Function.Injective M := by
    intro i j hij
    have h00 := congr_fun₂ hij 0 0
    fin_cases i <;> fin_cases j <;> simp [M] at h00 ⊢
  have hdet : ∀ i, (M i).det ≠ 0 := by intro i; fin_cases i <;> decide
  have hncomm : ¬ Commute (M 0) (M 1) := by
    intro hc
    have h00 := congr_fun₂ hc.eq 0 0
    simp [M] at h00
  let A' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![3, 1], ![0, 3]]
  let B' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![5, 0], ![1, 5]]
  have hM0 : M 0 = M 2 * A' := by decide
  have hM1 : M 1 = M 2 * B' := by decide
  have hdvd20 : (M 2).IsLeftDivisor (M 0) := Matrix.isLeftDivisor_iff.mpr ⟨A', hM0⟩
  have hdvd21 : (M 2).IsLeftDivisor (M 1) := Matrix.isLeftDivisor_iff.mpr ⟨B', hM1⟩
  have hcop : A'.IsLeftCoprime B' := Matrix.IsLeftCoprime.of_isCoprime_det <| by
    have ha : A'.det = 9 := by decide
    have hb : B'.det = 25 := by decide
    rw [ha, hb]; exact ⟨-11, 4, by norm_num⟩
  have hg01 : (M 0).IsGcld (M 1) (M 2) := by
    rw [hM0, hM1]; exact Matrix.isGcld_mul_left_of_isLeftCoprime (M 2) hcop
  have hg02 : (M 0).IsGcld (M 2) (M 2) := isGcld_right_of_isLeftDivisor hdvd20
  have hg12 : (M 1).IsGcld (M 2) (M 2) := isGcld_right_of_isLeftDivisor hdvd21
  have hpair : ∀ i j : Fin 3, i ≠ j →
      pairMinDist (l2Seminorm 2) (M i) (M j) =
        latticeMinDist (l2Seminorm 2) (intMatToReal (M 2)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    · exact False.elim (hij rfl)
    · exact pairMinDist_eq_latticeMinDist_of_isGcld _ hg01
    · exact pairMinDist_eq_latticeMinDist_of_isGcld _ hg02
    · rw [pairMinDist_comm]; exact pairMinDist_eq_latticeMinDist_of_isGcld _ hg01
    · exact False.elim (hij rfl)
    · exact pairMinDist_eq_latticeMinDist_of_isGcld _ hg12
    · rw [pairMinDist_comm]; exact pairMinDist_eq_latticeMinDist_of_isGcld _ hg02
    · rw [pairMinDist_comm]; exact pairMinDist_eq_latticeMinDist_of_isGcld _ hg12
    · exact False.elim (hij rfl)
  have href_eq : ∀ i : Fin 3, refMinDist (l2Seminorm 2) M i =
      latticeMinDist (l2Seminorm 2) (intMatToReal (M 2)) := by
    intro i
    have hne : ((Finset.univ : Finset (Fin 3)).erase i).Nonempty :=
      erase_nonempty_of_two_le_card (by decide) i
    obtain ⟨j, _, hji, heq⟩ := exists_mem_ne_refMinDistOn_eq (l2Seminorm 2) 1 M hne
    refine le_antisymm ?_ ?_
    · rw [refMinDist_def, heq, ← pairMinDist_def]
      exact (hpair i j hji.symm).le
    · rw [refMinDist_def]
      refine (le_refMinDistOn_iff hne).mpr fun k _ hki ↦ ?_
      rw [← pairMinDist_def]
      exact (hpair i k hki.symm).ge
  have hopt : IsOptimalRef (l2Seminorm 2) M 2 := by
    rw [isOptimalRef_def, isOptimalRefOn_iff_forall_le]
    exact ⟨Finset.mem_univ 2, fun i _ ↦ by
      rw [← refMinDist_def, ← refMinDist_def, href_eq i, href_eq 2]⟩
  exact ⟨hinj, hdet, hncomm, hdvd20, hopt⟩

/-- Genuine-carrier `2 × 2` counterexample (`L = 4`) showing that after deleting a redundant
left-divisor modulus `M 3` (`(M 3).IsLeftDivisor (M 0)`), re-optimizing the reference index on
`Finset.univ.erase 3` increases the robustness bound from `1 / 2` to `3 / 4` while shifting the
optimal reference index from `{0, 1}` to `{2}` and changing `InRobustRange` on `m = ![0, 1]`. -/
theorem cor2_counterexample_reoptimized_range_ne :
    let M : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![6, 0], ![0, 6]],
        Matrix.of ![![10, 0], ![0, 10]],
        Matrix.of ![![15, 15], ![0, 15]],
        Matrix.of ![![2, 0], ![0, 2]]]
    let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![30, 0], ![0, 30]]
    let m : Fin 2 → ℤ := ![0, 1]
    Function.Injective M ∧
      (∀ i, (M i).det ≠ 0) ∧
      (M 3).IsLeftDivisor (M 0) ∧
      Matrix.IsLcrmFamily M R ∧
      Matrix.IsLcrmFamily (fun j : {k : Fin 4 // k ≠ 3} ↦ M j.1) R ∧
      robustnessBound (l2Seminorm 2) M <
        robustnessBoundOn (l2Seminorm 2) M (Finset.univ.erase 3) ∧
      (∀ l₀ : Fin 4, IsOptimalRef (l2Seminorm 2) M l₀ → InRobustRange (M l₀) R m) ∧
      (∀ l₀' : Fin 4, IsOptimalRefOn (l2Seminorm 2) 1 M (Finset.univ.erase 3) l₀' →
        ¬ InRobustRange (M l₀') R m) := by
  intro M R m
  have hinj : Function.Injective M := by
    intro i j hij
    have h00 := congr_fun₂ hij 0 0
    fin_cases i <;> fin_cases j <;> simp [M] at h00 ⊢
  have hdet : ∀ i, (M i).det ≠ 0 := by intro i; fin_cases i <;> decide
  have hdvd30 : (M 3).IsLeftDivisor (M 0) :=
    Matrix.isLeftDivisor_iff.mpr ⟨Matrix.of ![![3, 0], ![0, 3]], by decide⟩
  have hlcrm : Matrix.IsLcrmFamily M R := by
    rw [Matrix.isLcrmFamily_iff]
    refine ⟨by decide, fun k ↦ ?_, fun C _ hC ↦ ?_⟩
    · fin_cases k
      · exact Matrix.isLeftDivisor_iff.mpr ⟨Matrix.of ![![5, 0], ![0, 5]], by decide⟩
      · exact Matrix.isLeftDivisor_iff.mpr ⟨Matrix.of ![![3, 0], ![0, 3]], by decide⟩
      · exact Matrix.isLeftDivisor_iff.mpr ⟨Matrix.of ![![2, -2], ![0, 2]], by decide⟩
      · exact Matrix.isLeftDivisor_iff.mpr ⟨Matrix.of ![![15, 0], ![0, 15]], by decide⟩
    · rcases Matrix.isLeftDivisor_iff.mp (hC 1) with ⟨K₁, hK₁⟩
      rcases Matrix.isLeftDivisor_iff.mp (hC 2) with ⟨K₂, hK₂⟩
      let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
      have hR1 : (3 : ℤ) • M 1 = R := by decide
      have hR2 : (2 : ℤ) • M 2 = R * U := by decide
      refine Matrix.isLeftDivisor_iff.mpr ⟨K₁ - U * K₂, ?_⟩
      calc C = ((3 : ℤ) - 2) • C := by norm_num
        _ = (3 : ℤ) • C - (2 : ℤ) • C := sub_smul 3 2 C
        _ = (3 : ℤ) • (M 1 * K₁) - (2 : ℤ) • (M 2 * K₂) := by rw [← hK₁, ← hK₂]
        _ = ((3 : ℤ) • M 1) * K₁ - ((2 : ℤ) • M 2) * K₂ := by
            rw [Matrix.smul_mul, Matrix.smul_mul]
        _ = R * K₁ - (R * U) * K₂ := by rw [hR1, hR2]
        _ = R * (K₁ - U * K₂) := by rw [Matrix.mul_assoc, Matrix.mul_sub]
  have hlcrm_red : Matrix.IsLcrmFamily (fun j : {k : Fin 4 // k ≠ 3} ↦ M j.1) R :=
    (cor2_isLcrmFamily_erase_iff (by decide : (0 : Fin 4) ≠ 3) hdvd30).mp hlcrm
  have pair_smul {A B : Matrix (Fin 2) (Fin 2) ℤ} {c : ℤ} (hc : 0 < c)
      (hg : A.IsGcld B (c • 1)) : pairMinDist (l2Seminorm 2) A B = (c : ℝ) := by
    rw [pairMinDist_eq_latticeMinDist_of_isGcld _ hg, latticeMinDist_smul_one_l2 hc.ne',
      abs_of_pos (by exact_mod_cast hc)]
  have gcld_smul {A B Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℤ} (c : ℤ)
      (hA : A = (c • 1) * Q₁) (hB : B = (c • 1) * Q₂) (hcop : IsCoprime Q₁.det Q₂.det) :
      A.IsGcld B (c • 1) := by
    rw [hA, hB]
    exact Matrix.isGcld_mul_left_of_isLeftCoprime _ (Matrix.IsLeftCoprime.of_isCoprime_det hcop)
  have hM3_eq : M 3 = (2 : ℤ) • 1 := by decide
  have hdvd31 : (M 3).IsLeftDivisor (M 1) :=
    Matrix.isLeftDivisor_iff.mpr ⟨Matrix.of ![![5, 0], ![0, 5]], by decide⟩
  have hp01 : pairMinDist (l2Seminorm 2) (M 0) (M 1) = 2 := by
    simpa using pair_smul (c := 2) (by decide) (gcld_smul 2
      (Q₁ := Matrix.of ![![3, 0], ![0, 3]]) (Q₂ := Matrix.of ![![5, 0], ![0, 5]])
      (by decide) (by decide) ⟨-11, 4, by decide⟩)
  have hp02 : pairMinDist (l2Seminorm 2) (M 0) (M 2) = 3 := by
    simpa using pair_smul (c := 3) (by decide) (gcld_smul 3
      (Q₁ := Matrix.of ![![2, 0], ![0, 2]]) (Q₂ := Matrix.of ![![5, 5], ![0, 5]])
      (by decide) (by decide) ⟨-6, 1, by decide⟩)
  have hp03 : pairMinDist (l2Seminorm 2) (M 0) (M 3) = 2 := by
    simpa using pair_smul (c := 2) (by decide) (hM3_eq ▸ isGcld_right_of_isLeftDivisor hdvd30)
  have hp12 : pairMinDist (l2Seminorm 2) (M 1) (M 2) = 5 := by
    simpa using pair_smul (c := 5) (by decide) (gcld_smul 5
      (Q₁ := Matrix.of ![![2, 0], ![0, 2]]) (Q₂ := Matrix.of ![![3, 3], ![0, 3]])
      (by decide) (by decide) ⟨-2, 1, by decide⟩)
  have hp13 : pairMinDist (l2Seminorm 2) (M 1) (M 3) = 2 := by
    simpa using pair_smul (c := 2) (by decide) (hM3_eq ▸ isGcld_right_of_isLeftDivisor hdvd31)
  have hp23 : pairMinDist (l2Seminorm 2) (M 2) (M 3) = 1 := by
    simpa using pair_smul (c := 1) (by decide) (gcld_smul 1
      (Q₁ := M 2) (Q₂ := M 3) (by simp) (by simp) ⟨1, -56, by decide⟩)
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 2, 3, 2], ![2, 0, 5, 2], ![3, 5, 0, 1], ![2, 2, 1, 0]]
  have hp : ∀ i j : Fin 4, i ≠ j →
      scaledPairMinDist (l2Seminorm 2) 1 (M i) (M j) = P i j := by
    intro i j hij
    rw [← pairMinDist_def]
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    · exact False.elim (hij rfl)
    · simpa [P] using hp01
    · simpa [P] using hp02
    · simpa [P] using hp03
    · rw [pairMinDist_comm]; simpa [P] using hp01
    · exact False.elim (hij rfl)
    · simpa [P] using hp12
    · simpa [P] using hp13
    · rw [pairMinDist_comm]; simpa [P] using hp02
    · rw [pairMinDist_comm]; simpa [P] using hp12
    · exact False.elim (hij rfl)
    · simpa [P] using hp23
    · rw [pairMinDist_comm]; simpa [P] using hp03
    · rw [pairMinDist_comm]; simpa [P] using hp13
    · rw [pairMinDist_comm]; simpa [P] using hp23
    · exact False.elim (hij rfl)
  have href_eval (i j₀ : Fin 4) (hj₀ : j₀ ≠ i)
      (hmin : ∀ j : Fin 4, j ≠ i → P i j₀ ≤ P i j) :
      refMinDist (l2Seminorm 2) M i = P i j₀ := by
    rw [refMinDist_def]
    refine le_antisymm
      ((refMinDistOn_le_scaledPairMinDist _ 1 M (Finset.mem_univ j₀) hj₀).trans_eq
        (hp i j₀ hj₀.symm))
      ((le_refMinDistOn_iff (erase_nonempty_of_two_le_card (by decide) i)).mpr fun j _ hj ↦
        (hp i j hj.symm).symm ▸ hmin j hj)
  have href0 : refMinDist (l2Seminorm 2) M 0 = 2 := href_eval 0 1 (by decide)
    (fun j hj ↦ by fin_cases j <;> simp [P] at hj ⊢; norm_num)
  have href1 : refMinDist (l2Seminorm 2) M 1 = 2 := href_eval 1 0 (by decide)
    (fun j hj ↦ by fin_cases j <;> simp [P] at hj ⊢; norm_num)
  have href2 : refMinDist (l2Seminorm 2) M 2 = 1 := href_eval 2 3 (by decide)
    (fun j hj ↦ by fin_cases j <;> simp [P] at hj ⊢)
  have href3 : refMinDist (l2Seminorm 2) M 3 = 1 := href_eval 3 2 (by decide)
    (fun j hj ↦ by fin_cases j <;> simp [P] at hj ⊢)
  have hmax_full : maxMinDist (l2Seminorm 2) M = 2 := by
    rw [maxMinDist_def]
    refine le_antisymm ?_ ?_
    · refine (maxMinDistOn_le_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i _ ↦ ?_
      rw [← refMinDist_def]
      fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [href0, href1, href2, href3]
    · rw [← href0, refMinDist_def]
      exact refMinDistOn_le_maxMinDistOn _ 1 M (Finset.mem_univ 0)
  let S' : Finset (Fin 4) := Finset.univ.erase 3
  have hrefS_eval (i j₀ : Fin 4) (hi : (S'.erase i).Nonempty) (hj₀S : j₀ ∈ S') (hj₀ : j₀ ≠ i)
      (hmin : ∀ j ∈ S', j ≠ i → P i j₀ ≤ P i j) :
      refMinDistOn (l2Seminorm 2) 1 M S' i = P i j₀ :=
    le_antisymm
      ((refMinDistOn_le_scaledPairMinDist _ 1 M hj₀S hj₀).trans_eq (hp i j₀ hj₀.symm))
      ((le_refMinDistOn_iff hi).mpr fun j hjS hj ↦ (hp i j hj.symm).symm ▸ hmin j hjS hj)
  have hrefS0 : refMinDistOn (l2Seminorm 2) 1 M S' 0 = 2 := hrefS_eval 0 1
    (by decide) (by decide) (by decide)
    (fun j hjS hj ↦ by fin_cases j <;> simp [S', P] at hjS hj ⊢; norm_num)
  have hrefS1 : refMinDistOn (l2Seminorm 2) 1 M S' 1 = 2 := hrefS_eval 1 0
    (by decide) (by decide) (by decide)
    (fun j hjS hj ↦ by fin_cases j <;> simp [S', P] at hjS hj ⊢; norm_num)
  have hrefS2 : refMinDistOn (l2Seminorm 2) 1 M S' 2 = 3 := hrefS_eval 2 0
    (by decide) (by decide) (by decide)
    (fun j hjS hj ↦ by fin_cases j <;> simp [S', P] at hjS hj ⊢; norm_num)
  have hmax_S' : maxMinDistOn (l2Seminorm 2) 1 M S' = 3 := by
    refine le_antisymm ?_ ?_
    · refine (maxMinDistOn_le_iff (by decide : S'.Nonempty)).mpr fun i hiS ↦ ?_
      fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hiS ⊢
      · linarith [hrefS0]
      · linarith [hrefS1]
      · exact hrefS2.le
      · simp [S'] at hiS
    · rw [← hrefS2]
      exact refMinDistOn_le_maxMinDistOn _ 1 M (by decide : (2 : Fin 4) ∈ S')
  have hbound_lt :
      robustnessBound (l2Seminorm 2) M < robustnessBoundOn (l2Seminorm 2) M S' := by
    rw [robustnessBound_def, robustnessBoundOn_def, hmax_full, hmax_S']; norm_num
  have hR_diag : R = Matrix.diagonal ![30, 30] := by decide
  have hm_in_R : m ∈ intParallelepiped R := by
    rw [hR_diag, mem_intParallelepiped_diagonal_iff (fun i ↦ by fin_cases i <;> decide)]
    intro i; fin_cases i <;> simp [m]
  have hfull_range : ∀ l₀ : Fin 4, IsOptimalRef (l2Seminorm 2) M l₀ →
      InRobustRange (M l₀) R m := by
    intro l₀ hopt
    rw [isOptimalRef_iff, hmax_full] at hopt
    fin_cases l₀ <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hopt ⊢
    · have hM0_diag : M 0 = Matrix.diagonal ![6, 6] := by decide
      rw [hM0_diag, hR_diag, inRobustRange_diagonal_iff
        (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
        (fun i ↦ by fin_cases i <;> decide)]
      rwa [← hR_diag]
    · have hM1_diag : M 1 = Matrix.diagonal ![10, 10] := by decide
      rw [hM1_diag, hR_diag, inRobustRange_diagonal_iff
        (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
        (fun i ↦ by fin_cases i <;> decide)]
      rwa [← hR_diag]
    · linarith [href2]
    · linarith [href3]
  have hred_range : ∀ l₀' : Fin 4,
      IsOptimalRefOn (l2Seminorm 2) 1 M S' l₀' → ¬ InRobustRange (M l₀') R m := by
    intro l₀' hopt'
    rcases isOptimalRefOn_iff.mp hopt' with ⟨hl₀'S, hopt'⟩
    rw [hmax_S'] at hopt'
    have hl₀'2 : l₀' = 2 := by
      fin_cases l₀'
      · simp only [Fin.mk_zero] at hopt'; linarith [hrefS0]
      · simp only [Fin.mk_one] at hopt'; linarith [hrefS1]
      · rfl
      · simp [S'] at hl₀'S
    subst hl₀'2
    have hrem_in : (![15, 1] : Fin 2 → ℤ) ∈ intParallelepiped (M 2) := by
      rw [mem_intParallelepiped_iff_exists]
      refine ⟨![14 / 15, 1 / 15], fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]; norm_num
    have hfold_m : foldingVec (M 2) m = ![-1, 0] :=
      (eq_foldingVec_and_intRemainder_of_mem (hdet 2) hrem_in
        (by decide : m = M 2 *ᵥ ![-1, 0] + ![15, 1])).1.symm
    rw [inRobustRange_iff, hfold_m, hR_diag,
      mem_intParallelepiped_diagonal_iff (fun i ↦ by fin_cases i <;> decide)]
    intro hall
    have h0 := (hall 0).1
    simp [M, Matrix.mulVec, dotProduct] at h0
  exact ⟨hinj, hdet, hdvd30, hlcrm, hlcrm_red, hbound_lt, hfull_range, hred_range⟩

end Papers.arxiv_2311_11804
