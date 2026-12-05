module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06124.DiagonalSimilarity
public import Papers.arxiv_2308_06124.UnperturbedSpectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Eigenvalue Stability for Corner-Perturbed Tridiagonal Matrices (Section 3)

This module formalizes Section 3 of Ammari, Barandun, Davies, Hiltunen, and Liu
(`arXiv:2308.06124v1`) using `Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm` from `TauCeti`
and `Matrix.IsHermitian.spectralRadius_eq_l2_opNorm` / `spectralRadius_le_sup'_rowAbsSum` from
`PaperLib`:

- `Papers.arxiv_2308_06124.l2OpNorm_tridiagPerturbation_le`: Euclidean operator norm bound
  `‖E‖_2 ≤ C_1'(η, β, ε) * ε` on `E = \tilde{T}_N^{(a, b)} - A`.
- `Papers.arxiv_2308_06124.eigenvalue_stability_general`: Theorem 3.3 bounding the sorted real
  eigenvalues of `\widehat{T}_N^{(a, b)}` and `T_N^{(a, b)}`.
- `Papers.arxiv_2308_06124.eigenvalue_stability_gauge` and
  `Papers.arxiv_2308_06124.eigenvalue_stability_gauge_signed`: Theorem 3.5, matching all `N`
  explicit unperturbed eigenvalues via an exact permutation `π : Equiv.Perm (Fin N)`.
- `Papers.arxiv_2308_06124.eigenvalue_stability_tridiagToeplitz`: Remark 3.7 (lines 539–541)
  specializing eigenvalue stability to the pure tridiagonal Toeplitz matrix `T_N^{(0, 0)}`.
- `Papers.arxiv_2308_06124.errata_c1_counterexample`: explicit `N = 12` counterexample showing
  that the sharper factor `2` in `eigStabConstSharp` is required.
- `Papers.arxiv_2308_06124.errata_no_constraint_counterexample`: explicit `N = 2`
  counterexample showing that Remark 3.4 (lines 510–512) fails without `ε < min |β| |η|`.

## Source correspondence

- `\label{thm:weyltheorem1}` (Theorem 3.1): `Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm`.
- `\label{thm:eigenvaluestability0}`, `\label{equ:eigenvaluestability2}` (Theorem 3.3):
  `l2OpNorm_tridiagPerturbation_le`, `eigenvalue_stability_general`, `errata_c1_counterexample`.
- `\label{thm:eigenvaluestability1}`, `\label{equ:eigenvaluestability3}` (Theorem 3.5):
  `eigenvalue_stability_gauge`, `eigenvalue_stability_gauge_signed`.
- Remark 3.7 on `T_N^{(0, 0)}`: `eigenvalue_stability_tridiagToeplitz`.
- Remark 3.4 on perturbation level: `errata_no_constraint_counterexample`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2308_06124

/-! ### 1. Off-Diagonal and Operator Norm Estimates for `E = \tilde{T}_N^{(a, b)} - A` -/

section OperatorNormEstimate

/-- Positivity of perturbed off-diagonal products `(β + ε_{β, j}) * (η + ε_{η, j + 1})` when
`0 < η * β` and the perturbation amplitude `ε` satisfies `0 ≤ ε < min |β| |η|`. -/
theorem perturbed_offdiag_prod_pos {N : ℕ} [NeZero N] {η β : ℝ} (hηβ : 0 < η * β)
    {εη εα εβ : Fin N → ℝ} (hε_lt : perturbationLevel εη εα εβ < min |β| |η|)
    (j : Fin (N - 1)) :
    0 < (β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩) := by
  have hεβ := (abs_le_perturbationLevel εη εα εβ ⟨j.1, by omega⟩).2.2
  have hεη := (abs_le_perturbationLevel εη εα εβ ⟨j.1 + 1, by omega⟩).1
  have hβ_lt : |εβ ⟨j.1, by omega⟩| < |β| :=
    lt_of_le_of_lt hεβ (lt_of_lt_of_le hε_lt (min_le_left _ _))
  have hη_lt : |εη ⟨j.1 + 1, by omega⟩| < |η| :=
    lt_of_le_of_lt hεη (lt_of_lt_of_le hε_lt (min_le_right _ _))
  rcases mul_pos_iff.mp hηβ with ⟨hηp, hβp⟩ | ⟨hηn, hβn⟩
  · rw [abs_of_pos hβp] at hβ_lt
    rw [abs_of_pos hηp] at hη_lt
    have h1 : 0 < β + εβ ⟨j.1, by omega⟩ := by linarith [(abs_lt.mp hβ_lt).1]
    have h2 : 0 < η + εη ⟨j.1 + 1, by omega⟩ := by linarith [(abs_lt.mp hη_lt).1]
    exact mul_pos h1 h2
  · rw [abs_of_neg hβn] at hβ_lt
    rw [abs_of_neg hηn] at hη_lt
    have h1 : β + εβ ⟨j.1, by omega⟩ < 0 := by linarith [(abs_lt.mp hβ_lt).2]
    have h2 : η + εη ⟨j.1 + 1, by omega⟩ < 0 := by linarith [(abs_lt.mp hη_lt).2]
    exact mul_pos_of_neg_of_neg h1 h2

/-- Off-diagonal perturbation bound
`|√((β + ε_{β, j}) * (η + ε_{η, j + 1})) - √(η * β)| ≤ ((|β| + |η| + ε) / √(β * η)) * ε`. -/
theorem abs_sqrt_perturbed_sub_le {N : ℕ} [NeZero N] {η β : ℝ} (hηβ : 0 < η * β)
    {εη εα εβ : Fin N → ℝ} (hε_lt : perturbationLevel εη εα εβ < min |β| |η|)
    (j : Fin (N - 1)) :
    let ε := perturbationLevel εη εα εβ
    |Real.sqrt ((β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩)) -
        Real.sqrt (η * β)| ≤
      ((|β| + |η| + ε) / Real.sqrt (β * η)) * ε := by
  dsimp only
  set ε := perturbationLevel εη εα εβ
  set x := (β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩)
  set y := β * η
  have hx : 0 < x := perturbed_offdiag_prod_pos hηβ hε_lt j
  have hy : 0 < y := by dsimp [y]; linarith [mul_comm β η]
  have hyx : η * β = y := mul_comm η β
  rw [hyx]
  have hdiff_sq : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    calc (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)
        = (Real.sqrt x) ^ 2 - (Real.sqrt y) ^ 2 := by ring
      _ = x - y := by rw [Real.sq_sqrt (le_of_lt hx), Real.sq_sqrt (le_of_lt hy)]
  have hsum_pos : 0 < Real.sqrt x + Real.sqrt y :=
    add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  have hquot : |Real.sqrt x - Real.sqrt y| = |x - y| / (Real.sqrt x + Real.sqrt y) := by
    rw [← abs_of_pos hsum_pos, ← abs_div]
    congr 1
    exact eq_div_of_mul_eq (ne_of_gt hsum_pos) hdiff_sq
  have hnum : |x - y| ≤ (|β| + |η| + ε) * ε := by
    have hεβ := (abs_le_perturbationLevel εη εα εβ ⟨j.1, by omega⟩).2.2
    have hεη := (abs_le_perturbationLevel εη εα εβ ⟨j.1 + 1, by omega⟩).1
    have hε_nonneg : 0 ≤ ε := perturbationLevel_nonneg εη εα εβ
    have hxy : x - y =
        β * εη ⟨j.1 + 1, by omega⟩ + η * εβ ⟨j.1, by omega⟩ +
          εβ ⟨j.1, by omega⟩ * εη ⟨j.1 + 1, by omega⟩ := by
      dsimp [x, y]; ring
    rw [hxy]
    calc |β * εη ⟨j.1 + 1, by omega⟩ + η * εβ ⟨j.1, by omega⟩ +
            εβ ⟨j.1, by omega⟩ * εη ⟨j.1 + 1, by omega⟩|
        ≤ |β * εη ⟨j.1 + 1, by omega⟩ + η * εβ ⟨j.1, by omega⟩| +
            |εβ ⟨j.1, by omega⟩ * εη ⟨j.1 + 1, by omega⟩| := abs_add_le _ _
      _ ≤ |β * εη ⟨j.1 + 1, by omega⟩| + |η * εβ ⟨j.1, by omega⟩| +
            |εβ ⟨j.1, by omega⟩ * εη ⟨j.1 + 1, by omega⟩| := by
          gcongr; exact abs_add_le _ _
      _ = |β| * |εη ⟨j.1 + 1, by omega⟩| + |η| * |εβ ⟨j.1, by omega⟩| +
            |εβ ⟨j.1, by omega⟩| * |εη ⟨j.1 + 1, by omega⟩| := by
          simp only [abs_mul]
      _ ≤ |β| * ε + |η| * ε + ε * ε := by
          gcongr
      _ = (|β| + |η| + ε) * ε := by ring
  have hden : Real.sqrt y ≤ Real.sqrt x + Real.sqrt y :=
    le_add_of_nonneg_left (Real.sqrt_nonneg x)
  rw [hquot]
  calc |x - y| / (Real.sqrt x + Real.sqrt y)
      ≤ |x - y| / Real.sqrt y :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hy) hden
    _ ≤ ((|β| + |η| + ε) * ε) / Real.sqrt y :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg y)
    _ = ((|β| + |η| + ε) / Real.sqrt y) * ε := by ring

private lemma symTridiag_l2_opNorm_le {N : ℕ} [NeZero N] (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    {d_diag d_off : ℝ} (ho_nonneg : 0 ≤ d_off)
    (hdiag : ∀ i : Fin N, |a i| ≤ d_diag) (hoff : ∀ j : Fin (N - 1), |b j| ≤ d_off) :
    ‖Matrix.symTridiag N a b‖ ≤ d_diag + 2 * d_off := by
  have hM := Matrix.isHermitian_symTridiag N a b
  rw [← hM.spectralRadius_eq_l2_opNorm]
  refine le_trans hM.spectralRadius_le_sup'_rowAbsSum (Finset.sup'_le _ _ fun i _ ↦ ?_)
  rw [Matrix.symTridiag_apply_self]
  have hdiag_i : |a i| ≤ d_diag := hdiag i
  have hpt : ∀ j ∈ Finset.univ.erase i,
      |Matrix.symTridiag N a b i j| ≤
        (if i.1 + 1 = j.1 then d_off else 0) + (if j.1 + 1 = i.1 then d_off else 0) := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_cases h1 : i.1 + 1 = j.1
    · have hi0 : i.1 < N - 1 := by omega
      have h2 : j.1 + 1 ≠ i.1 := by omega
      have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
      have hi_eq : i = ⟨i.1, by omega⟩ := rfl
      have hs := Matrix.symTridiag_succ a b ⟨i.1, hi0⟩
      have hmat : Matrix.symTridiag N a b i j =
          Matrix.symTridiag N a b ⟨(⟨i.1, hi0⟩ : Fin (N - 1)).1, by omega⟩
            ⟨(⟨i.1, hi0⟩ : Fin (N - 1)).1 + 1, by omega⟩ :=
        congrArg₂ (Matrix.symTridiag N a b) (Fin.ext rfl) hj_eq
      rw [hmat, hs]
      simp only [h1, h2, ↓reduceIte, add_zero]
      exact hoff ⟨i.1, hi0⟩
    · by_cases h2 : j.1 + 1 = i.1
      · have hj0 : j.1 < N - 1 := by omega
        have hp := Matrix.symTridiag_pred a b ⟨j.1, hj0⟩
        have hmat : Matrix.symTridiag N a b i j =
            Matrix.symTridiag N a b ⟨(⟨j.1, hj0⟩ : Fin (N - 1)).1 + 1, by omega⟩
              ⟨(⟨j.1, hj0⟩ : Fin (N - 1)).1, by omega⟩ :=
          congrArg₂ (Matrix.symTridiag N a b) (Fin.ext h2.symm) (Fin.ext rfl)
        rw [hmat, hp]
        simp only [h1, h2, ↓reduceIte, zero_add]
        exact hoff ⟨j.1, hj0⟩
      · rw [Matrix.symTridiag_eq_zero_of_dist_gt_one a b hij h1 h2, abs_zero]
        positivity
  have hsum1 : ∑ j ∈ Finset.univ.erase i, (if i.1 + 1 = j.1 then d_off else 0) ≤ d_off := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
      fun _ _ _ ↦ by split_ifs <;> linarith) ?_
    by_cases hiN : i.1 + 1 < N
    · rw [Finset.sum_eq_single_of_mem ⟨i.1 + 1, hiN⟩ (Finset.mem_univ _)]
      · simp
      · intro j _ hj
        have hne : i.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]]
      exact ho_nonneg
  have hsum2 : ∑ j ∈ Finset.univ.erase i, (if j.1 + 1 = i.1 then d_off else 0) ≤ d_off := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
      fun _ _ _ ↦ by split_ifs <;> linarith) ?_
    by_cases hi0 : 0 < i.1
    · rw [Finset.sum_eq_single_of_mem ⟨i.1 - 1, by omega⟩ (Finset.mem_univ _)]
      · simp [show i.1 - 1 + 1 = i.1 by omega]
      · intro j _ hj
        have hne : j.1 + 1 ≠ i.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]]
      exact ho_nonneg
  have hrow : ∑ j ∈ Finset.univ.erase i, |Matrix.symTridiag N a b i j| ≤ 2 * d_off := by
    calc ∑ j ∈ Finset.univ.erase i, |Matrix.symTridiag N a b i j|
        ≤ ∑ j ∈ Finset.univ.erase i,
            ((if i.1 + 1 = j.1 then d_off else 0) +
              (if j.1 + 1 = i.1 then d_off else 0)) := Finset.sum_le_sum hpt
      _ = ∑ j ∈ Finset.univ.erase i, (if i.1 + 1 = j.1 then d_off else 0) +
            ∑ j ∈ Finset.univ.erase i, (if j.1 + 1 = i.1 then d_off else 0) :=
          Finset.sum_add_distrib
      _ ≤ d_off + d_off := add_le_add hsum1 hsum2
      _ = 2 * d_off := by ring
  linarith

/-- Euclidean operator norm estimate `‖E‖_2 ≤ C_1'(η, β, ε) * ε` on the symmetric tridiagonal
perturbation `E = \tilde{T}_N^{(a, b)} - A`. -/
theorem l2OpNorm_tridiagPerturbation_le {N : ℕ} [NeZero N] {η α β a b : ℝ} (hηβ : 0 < η * β)
    (εη εα εβ : Fin N → ℝ)
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|) :
    let ε := perturbationLevel εη εα εβ
    ‖tridiagPerturbation N η α β a b εη εα εβ‖ ≤ eigStabConstSharp η β ε * ε := by
  dsimp only
  set ε := perturbationLevel εη εα εβ
  set d_off := ((|β| + |η| + ε) / Real.sqrt (β * η)) * ε
  have hε_nonneg : 0 ≤ ε := perturbationLevel_nonneg εη εα εβ
  have hd_off_nonneg : 0 ≤ d_off := by dsimp [d_off]; positivity
  rw [tridiagPerturbation_eq_symTridiag]
  have hnorm := symTridiag_l2_opNorm_le εα
    (fun j : Fin (N - 1) ↦
      Real.sqrt ((β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩)) - Real.sqrt (η * β))
    hd_off_nonneg
    (fun i ↦ (abs_le_perturbationLevel εη εα εβ i).2.1)
    (fun j ↦ abs_sqrt_perturbed_sub_le hηβ hε_lt j)
  calc ‖Matrix.symTridiag N εα _‖
      ≤ ε + 2 * d_off := hnorm
    _ = eigStabConstSharp η β ε * ε := by
        dsimp [d_off]; rw [eigStabConstSharp_def]; ring

end OperatorNormEstimate

/-! ### 2. Eigenvalue Stability Theorems (Theorems 3.3 and 3.5, Remark 3.7 on `T_N^{(0, 0)}`) -/

section EigenvalueStabilityTheorems

/-- General eigenvalue stability for corner-perturbed tridiagonal Toeplitz matrices: for
`0 < η * β` and perturbation level `ε < min |β| |η|`,
every complex eigenvalue of `T_N^{(a, b)}` and `\widehat{T}_N^{(a, b)}` is real (coinciding with
the sorted Hermitian eigenvalues `{λ_k}` and `{\widehat λ_k}`), and
`|\widehat λ_k - λ_k| ≤ C_1'(η, β, ε) * ε`. -/
theorem eigenvalue_stability_general {N : ℕ} [NeZero N] {η α β a b : ℝ} (hηβ : 0 < η * β)
    (εη εα εβ : Fin N → ℝ)
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|) :
    let ε := perturbationLevel εη εα εβ
    let hA := isHermitian_symTridiagCorner N η α β a b
    let hT := isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ
    (∀ μ : ℂ,
      ((cornerPerturbedToeplitz N η α β a b).map Complex.ofRealHom).charpoly.IsRoot μ ↔
        ∃ k : Fin N, μ = (hA.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) : ℂ)) ∧
    (∀ μ : ℂ,
      ((perturbedCornerToeplitz N η α β a b εη εα εβ).map Complex.ofRealHom).charpoly.IsRoot μ ↔
        ∃ k : Fin N, μ = (hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) : ℂ)) ∧
    ∀ k : Fin (Fintype.card (Fin N)),
      |hT.eigenvalues₀ k - hA.eigenvalues₀ k| ≤ eigStabConstSharp η β ε * ε := by
  dsimp only
  have hpos := perturbed_offdiag_prod_pos hηβ hε_lt
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_, fun k ↦ ?_⟩
  · simpa [eq_comm] using isRoot_complex_charpoly_cornerPerturbedToeplitz_iff N hηβ μ
  · simpa [eq_comm] using
      isRoot_complex_charpoly_perturbedCornerToeplitz_iff N η α β a b εη εα εβ hpos μ
  · have hweyl := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm
      (isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ)
      (isHermitian_symTridiagCorner N η α β a b) k
    have hnorm := l2OpNorm_tridiagPerturbation_le (α := α) (a := a) (b := b) hηβ εη εα εβ hε_lt
    rw [← tridiagPerturbation_def] at hweyl
    exact le_trans hweyl hnorm

private lemma eigenvalue_stability_of_charpoly_roots {N : ℕ} [NeZero N] {η α β a b : ℝ}
    (hηβ : 0 < η * β) (εη εα εβ : Fin N → ℝ)
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|)
    {f : Fin N → ℝ} (hf_inj : Function.Injective f)
    (hf_root : ∀ k : Fin N, (cornerPerturbedToeplitz N η α β a b).charpoly.IsRoot (f k)) :
    let ε := perturbationLevel εη εα εβ
    let hT := isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ
    (∀ μ : ℂ,
      ((perturbedCornerToeplitz N η α β a b εη εα εβ).map Complex.ofRealHom).charpoly.IsRoot μ ↔
        ∃ k : Fin N, μ = (hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) : ℂ)) ∧
    ∃ π : Equiv.Perm (Fin N), ∀ k : Fin N,
      |hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm (π k)) - f k| ≤
        eigStabConstSharp η β ε * ε := by
  dsimp only
  have hgen := eigenvalue_stability_general (α := α) (a := a) (b := b) hηβ εη εα εβ hε_lt
  refine ⟨hgen.2.1, ?_⟩
  choose g hg using fun k : Fin N ↦
    (isRoot_charpoly_cornerPerturbedToeplitz_iff N hηβ (f k)).mp (hf_root k)
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    have heq : f k₁ = f k₂ := by
      rw [← hg k₁, ← hg k₂, h]
    exact hf_inj heq
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  refine ⟨Equiv.ofBijective g hg_bij, fun k ↦ ?_⟩
  change |(isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ).eigenvalues₀
      (Fin.cast (@Fintype.card_fin N).symm (g k)) - f k| ≤ _
  rw [← hg k]
  exact hgen.2.2 _

/-- Unperturbed-mode eigenvalue stability for `\widehat{T}_N^{(η, β)}`: for `2 ≤ N`,
`η + α + β = 0`, `0 < η * β`, and
`ε < min |β| |η|`, every complex eigenvalue of `\widehat{T}_N^{(η, β)}` is real and a bijection
`π : Equiv.Perm (Fin N)` matches each unperturbed eigenvalue `λ_k = unperturbedEig N η α β k`
with `\widehat λ_{π(k)}` within distance `C_1'(η, β, ε) * ε`. -/
theorem eigenvalue_stability_gauge {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β)
    (εη εα εβ : Fin N → ℝ)
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|) :
    let ε := perturbationLevel εη εα εβ
    let hT := isHermitian_perturbedSymTridiagCorner N η α β η β εη εα εβ
    (∀ μ : ℂ,
      ((perturbedCornerToeplitz N η α β η β εη εα εβ).map Complex.ofRealHom).charpoly.IsRoot μ ↔
        ∃ k : Fin N, μ = (hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) : ℂ)) ∧
    ∃ π : Equiv.Perm (Fin N), ∀ k : Fin N,
      |hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm (π k)) -
          unperturbedEig N η α β k| ≤
        eigStabConstSharp η β ε * ε :=
  eigenvalue_stability_of_charpoly_roots hηβ εη εα εβ hε_lt
    (unperturbedEig_injective hN hsum hηβ) (isRoot_charpoly_unperturbedEig hN hsum hηβ)

/-- Signed-eigenvalue stability for `\widehat{T}_N^{(η, β)}`,
proving realness of all complex eigenvalues of `\widehat{T}_N^{(η, β)}` and matching each
`signedUnperturbedEig N η α β k` via a bijection `π : Equiv.Perm (Fin N)` for `η * β > 0`. -/
theorem eigenvalue_stability_gauge_signed {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β)
    (εη εα εβ : Fin N → ℝ)
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|) :
    let ε := perturbationLevel εη εα εβ
    let hT := isHermitian_perturbedSymTridiagCorner N η α β η β εη εα εβ
    (∀ μ : ℂ,
      ((perturbedCornerToeplitz N η α β η β εη εα εβ).map Complex.ofRealHom).charpoly.IsRoot μ ↔
        ∃ k : Fin N, μ = (hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) : ℂ)) ∧
    ∃ π : Equiv.Perm (Fin N), ∀ k : Fin N,
      |hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm (π k)) -
          signedUnperturbedEig N η α β k| ≤
        eigStabConstSharp η β ε * ε :=
  eigenvalue_stability_of_charpoly_roots hηβ εη εα εβ hε_lt
    (signedUnperturbedEig_injective hN hsum hηβ)
    (isRoot_charpoly_signedUnperturbedEig hN hsum hηβ)

/-- Eigenvalue stability for the pure tridiagonal Toeplitz matrix `T_N^{(0, 0)}`
(`stabilityofskineffect2.tex:539-541`), proving all complex eigenvalues of `\widehat{T}_N^{(0, 0)}`
are real and matching `α + 2 √(η β) cos(j π / (N + 1))` bijectively within
`C_1'(η, β, ε) * ε`. -/
theorem eigenvalue_stability_tridiagToeplitz {N : ℕ} [NeZero N]
    {η α β : ℝ} (hηβ : 0 < η * β) (εη εα εβ : Fin N → ℝ)
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|) :
    let ε := perturbationLevel εη εα εβ
    let lam : Fin N → ℝ := fun j ↦
      α + 2 * Real.sqrt (η * β) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))
    let hT := isHermitian_perturbedSymTridiagCorner N η α β 0 0 εη εα εβ
    (∀ μ : ℂ,
      ((perturbedCornerToeplitz N η α β 0 0 εη εα εβ).map Complex.ofRealHom).charpoly.IsRoot μ ↔
        ∃ j : Fin N, μ = (hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm j) : ℂ)) ∧
    ∃ π : Equiv.Perm (Fin N), ∀ j : Fin N,
      |hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm (π j)) - lam j| ≤
        eigStabConstSharp η β ε * ε := by
  dsimp only
  let lam : Fin N → ℝ := fun j ↦
    α + 2 * Real.sqrt (η * β) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))
  have hlam_inj : Function.Injective lam := by
    intro j₁ j₂ hj
    have hc : 2 * Real.sqrt (η * β) ≠ 0 :=
      mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hηβ))
    have hcos : Real.cos (((j₁.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) =
        Real.cos (((j₂.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) :=
      mul_left_cancel₀ hc (add_left_cancel hj)
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmem : ∀ j : Fin N,
        ((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) ∈ Set.Icc 0 Real.pi := fun j ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hNpos]
      have hj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (by omega : j.1 + 1 ≤ N + 1)
      nlinarith [Real.pi_pos]
    have hθ := Real.strictAntiOn_cos.injOn (hmem j₁) (hmem j₂) hcos
    have hmul := congrArg (· * ((N : ℝ) + 1)) hθ
    rw [div_mul_cancel₀ _ (ne_of_gt hNpos), div_mul_cancel₀ _ (ne_of_gt hNpos)] at hmul
    have hnat : j₁.1 + 1 = j₂.1 + 1 :=
      Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hmul)
    exact Fin.ext (by omega)
  have hroot : ∀ j : Fin N, (cornerPerturbedToeplitz N η α β 0 0).charpoly.IsRoot (lam j) := by
    intro j
    rw [charpoly_tridiagToeplitz_zero_corners N (le_of_lt hηβ), Polynomial.isRoot_prod]
    exact ⟨j, Finset.mem_univ j, by simp [lam]⟩
  exact eigenvalue_stability_of_charpoly_roots hηβ εη εα εβ hε_lt hlam_inj hroot

end EigenvalueStabilityTheorems

/-! ### 3. Counterexamples for Section 3 Errata -/

section SectionTwoErrata

private lemma hermitian_rayleigh_le_eigenvalues₀_zero {N : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (u : EuclideanSpace ℝ (Fin N)) :
    u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤
      hM.eigenvalues₀ ⟨0, by simp [NeZero.pos N]⟩ * (u.ofLp ⬝ᵥ u.ofLp) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hinner : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫ :=
    (Matrix.inner_toEuclideanCLM M u u).symm
  have hspec : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫ =
      ∑ k : Fin N, hM.eigenvalues k * (hM.eigenvectorBasis.repr u).ofLp k ^ 2 := by
    have hu_decomp : u = ∑ k : Fin N,
        (hM.eigenvectorBasis.repr u).ofLp k • hM.eigenvectorBasis k :=
      (hM.eigenvectorBasis.sum_repr u).symm
    conv_lhs => rw [hu_decomp]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : Matrix.toEuclideanCLM (𝕜 := ℝ) M (hM.eigenvectorBasis k) =
        hM.eigenvalues k • hM.eigenvectorBasis k := by
      apply WithLp.ofLp_injective 2
      simpa using hM.mulVec_eigenvectorBasis k
    simp only [hk, real_inner_smul_right, orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hnorm_eq : ∑ k : Fin N, (hM.eigenvectorBasis.repr u).ofLp k ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
    have hn := hM.eigenvectorBasis.repr.norm_map u
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hn
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs, dotProduct, sq] using hsq
  rw [hinner, hspec, ← hnorm_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle : hM.eigenvalues k ≤ hM.eigenvalues₀ ⟨0, by simp [NeZero.pos N]⟩ := by
    have h1 := hM.eigenvalues_apply_equivOfCardEq (e.symm k)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    exact hM.eigenvalues₀_antitone (Fin.zero_le (e.symm k))
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Explicit `N = 12` counterexample showing that the unsharpened constant `eigStabConst`
(`C_1` in `\label{equ:eigenvaluestability2}`) does not hold when perturbations reduce
`(β + ε_β)(η + ε_η)` below `β * η`: for `η = 100`, `β = 1`, `α = a = b = 0`, and uniform
perturbations `ε_η = ε_α = ε_β = -1/2` (`ε = 1/2`),
`|\widehat λ_1 - λ_1| ≥ 5133 / 910 > 223 / 40 = C_1 * ε`. -/
theorem errata_c1_counterexample :
    let εη : Fin 12 → ℝ := fun _ ↦ -1 / 2
    let εα : Fin 12 → ℝ := fun _ ↦ -1 / 2
    let εβ : Fin 12 → ℝ := fun _ ↦ -1 / 2
    let ε := perturbationLevel εη εα εβ
    (0 : ℝ) < 100 * 1 ∧
      (∀ j : Fin (12 - 1), 0 < (1 + εβ ⟨j.1, by omega⟩) * (100 + εη ⟨j.1 + 1, by omega⟩)) ∧
      eigStabConst 100 1 ε * ε <
        |(isHermitian_perturbedSymTridiagCorner 12 100 0 1 0 0 εη εα εβ).eigenvalues₀
            ⟨0, by decide⟩ -
          (isHermitian_symTridiagCorner 12 100 0 1 0 0).eigenvalues₀ ⟨0, by decide⟩| := by
  dsimp only
  set εη : Fin 12 → ℝ := fun _ ↦ -1 / 2
  set εα : Fin 12 → ℝ := fun _ ↦ -1 / 2
  set εβ : Fin 12 → ℝ := fun _ ↦ -1 / 2
  have hε_eq : perturbationLevel εη εα εβ = 1 / 2 := by
    apply le_antisymm
    · rw [perturbationLevel_def]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      dsimp [εη, εα, εβ]; norm_num
    · have h0 := (abs_le_perturbationLevel εη εα εβ 0).1
      have habs0 : |εη 0| = 1 / 2 := by norm_num
      rw [habs0] at h0
      exact h0
  refine ⟨by norm_num, fun j ↦ by norm_num, ?_⟩
  rw [hε_eq]
  have hc1 : eigStabConst 100 1 (1 / 2) * (1 / 2) = 223 / 40 := by
    rw [eigStabConst_def]
    have hsq : Real.sqrt (1 * 100) = 10 := by
      rw [show (1 : ℝ) * 100 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  rw [hc1]
  have hA := isHermitian_symTridiagCorner 12 100 0 1 0 0
  have hT := isHermitian_perturbedSymTridiagCorner 12 100 0 1 0 0 εη εα εβ
  have hT_ub : hT.eigenvalues₀ ⟨0, by decide⟩ ≤ 137 / 10 := by
    let b₀ : Fin (12 - 1) → ℝ := fun j ↦
      Real.sqrt ((1 + εβ ⟨j.1, by omega⟩) * (100 + εη ⟨j.1 + 1, by omega⟩))
    let T₀ : Matrix (Fin 12) (Fin 12) ℝ := Matrix.symTridiag 12 0 b₀
    have hT₀ : T₀.IsHermitian := Matrix.isHermitian_symTridiag 12 0 b₀
    have hT_sub : T₀ = perturbedSymTridiagCorner 12 100 0 1 0 0 εη εα εβ -
        (-1 / 2 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        perturbedSymTridiagCorner_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, T₀, Matrix.symTridiag_apply_self, Pi.zero_apply, εα]
        norm_num
      · simp only [hij, ↓reduceIte, mul_zero, sub_zero]
        by_cases h1 : i.1 = j.1 + 1
        · have hj0 : j.1 < 12 - 1 := by omega
          have hp := Matrix.symTridiag_pred (0 : Fin 12 → ℝ) b₀ ⟨j.1, hj0⟩
          have hsub : T₀ i j = Matrix.symTridiag 12 0 b₀
              ⟨(⟨j.1, hj0⟩ : Fin 11).1 + 1, by omega⟩
              ⟨(⟨j.1, hj0⟩ : Fin 11).1, by omega⟩ :=
            congrArg₂ (Matrix.symTridiag 12 0 b₀) (Fin.ext h1) (Fin.ext rfl)
          rw [hsub, hp]
          simp [h1, b₀, εβ, εη]
        · by_cases h2 : i.1 + 1 = j.1
          · have hi0 : i.1 < 12 - 1 := by omega
            have hs := Matrix.symTridiag_succ (0 : Fin 12 → ℝ) b₀ ⟨i.1, hi0⟩
            have hsup : T₀ i j = Matrix.symTridiag 12 0 b₀
                ⟨(⟨i.1, hi0⟩ : Fin 11).1, by omega⟩
                ⟨(⟨i.1, hi0⟩ : Fin 11).1 + 1, by omega⟩ :=
              congrArg₂ (Matrix.symTridiag 12 0 b₀) (Fin.ext rfl) (Fin.ext h2.symm)
            rw [hsup, hs]
            simp [h1, h2, b₀, εβ, εη]
          · simp [T₀, Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ hij h2 (fun h ↦ h1 h.symm),
              h1, h2]
    have hsqrt_ub : Real.sqrt ((1 + (-1 / 2)) * (100 + (-1 / 2))) ≤ 71 / 10 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hT₀_norm : ‖T₀‖ ≤ 142 / 10 := by
      have hn := symTridiag_l2_opNorm_le (0 : Fin 12 → ℝ) b₀ (d_diag := 0) (d_off := 71 / 10)
        (by norm_num)
        (fun i ↦ by simp)
        (fun j ↦ by
          dsimp [b₀, εβ, εη]
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hsqrt_ub)
      exact le_trans hn (by norm_num)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 12)))
    have hT₀_eig : hT₀.eigenvalues₀ ⟨0, by decide⟩ ≤ 142 / 10 := by
      rw [hT₀.l2_opNorm_eq_norm_eigenvalues] at hT₀_norm
      have hle := norm_le_pi_norm hT₀.eigenvalues (e ⟨0, by decide⟩)
      rw [hT₀.eigenvalues_apply_equivOfCardEq] at hle
      exact le_trans (le_trans (Real.le_norm_self _) hle) hT₀_norm
    let i0 := e ⟨0, by decide⟩
    let v : EuclideanSpace ℝ (Fin 12) := hT.eigenvectorBasis i0
    have hv_norm : ‖v‖ = 1 := hT.eigenvectorBasis.norm_eq_one i0
    have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hn := EuclideanSpace.norm_sq_eq v
      rw [hv_norm] at hn
      simpa [Real.norm_eq_abs, sq_abs, dotProduct, sq] using hn.symm
    have heig_T : hT.eigenvalues₀ ⟨0, by decide⟩ =
        v.ofLp ⬝ᵥ (perturbedSymTridiagCorner 12 100 0 1 0 0 εη εα εβ *ᵥ v.ofLp) := by
      have h1 : perturbedSymTridiagCorner 12 100 0 1 0 0 εη εα εβ *ᵥ v.ofLp =
          hT.eigenvalues i0 • v.ofLp := by
        simpa [v] using hT.mulVec_eigenvectorBasis i0
      rw [h1, dotProduct_smul, smul_eq_mul, hvv, mul_one]
      exact (hT.eigenvalues_apply_equivOfCardEq ⟨0, by decide⟩).symm
    have hray_T₀ : v.ofLp ⬝ᵥ (T₀ *ᵥ v.ofLp) ≤ 142 / 10 := by
      have hr := hermitian_rayleigh_le_eigenvalues₀_zero hT₀ v
      rw [hvv, mul_one] at hr
      exact le_trans hr hT₀_eig
    have hdiff_inner :
        v.ofLp ⬝ᵥ (perturbedSymTridiagCorner 12 100 0 1 0 0 εη εα εβ *ᵥ v.ofLp) -
        v.ofLp ⬝ᵥ (T₀ *ᵥ v.ofLp) = -1 / 2 := by
      rw [hT_sub]
      simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hvv]
      ring
    linarith
  have hA_lb : 1760 / 91 ≤ hA.eigenvalues₀ ⟨0, by decide⟩ := by
    let w_fun : Fin 12 → ℝ := ![1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1]
    let w : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 w_fun
    have hww : w.ofLp ⬝ᵥ w.ofLp = 182 := by
      simp only [dotProduct, w, w_fun, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num
    have hw_quad : w.ofLp ⬝ᵥ (symTridiagCorner 12 100 0 1 0 0 *ᵥ w.ofLp) = 3520 := by
      have hsq100 : Real.sqrt (100 * 1) = 10 := by
        rw [show (100 : ℝ) * 1 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [dotProduct, Matrix.mulVec, symTridiagCorner_apply, hsq100,
        w, w_fun, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num
    have hr := hermitian_rayleigh_le_eigenvalues₀_zero hA w
    rw [hw_quad, hww] at hr
    linarith
  have habs : 1760 / 91 - 137 / 10 ≤
      |hT.eigenvalues₀ ⟨0, by decide⟩ - hA.eigenvalues₀ ⟨0, by decide⟩| := by
    calc 1760 / 91 - 137 / 10
        ≤ hA.eigenvalues₀ ⟨0, by decide⟩ - hT.eigenvalues₀ ⟨0, by decide⟩ := by linarith
      _ ≤ |hA.eigenvalues₀ ⟨0, by decide⟩ - hT.eigenvalues₀ ⟨0, by decide⟩| := le_abs_self _
      _ = |hT.eigenvalues₀ ⟨0, by decide⟩ - hA.eigenvalues₀ ⟨0, by decide⟩| := abs_sub_comm _ _
  have hnum : (223 : ℝ) / 40 < 1760 / 91 - 137 / 10 := by norm_num
  linarith

/-- Explicit `N = 2` counterexample showing that the unconstrained claim
(`stabilityofskineffect2.tex:510-512`) stating `"we do not require any constraint on the
perturbation level"` fails without `ε < min |β| |η|`: for `η = 1, α = 0, β = 1, a = 1, b = 1` and
`ε_η = ε_α = 0, ε_β = -2`, `\widehat{T}_2^{(1, 1)}` has characteristic polynomial `(X - 1)^2 + 1`,
zero real eigenvalues, and non-real complex eigenvalue `1 + I`. -/
theorem errata_no_constraint_counterexample :
    let εη : Fin 2 → ℝ := 0
    let εα : Fin 2 → ℝ := 0
    let εβ : Fin 2 → ℝ := fun _ ↦ -2
    (∀ μ : ℝ, ¬ (perturbedCornerToeplitz 2 1 0 1 1 1 εη εα εβ).charpoly.IsRoot μ) ∧
      ((perturbedCornerToeplitz 2 1 0 1 1 1 εη εα εβ).map Complex.ofRealHom).charpoly.IsRoot
        (1 + Complex.I) := by
  dsimp only
  set M := perturbedCornerToeplitz 2 1 0 1 1 1 0 0 (fun _ ↦ -2)
  have h00 : M 0 0 = 1 := by simp [M, perturbedCornerToeplitz_apply]
  have h01 : M 0 1 = -1 := by simp [M, perturbedCornerToeplitz_apply]; norm_num
  have h10 : M 1 0 = 1 := by simp [M, perturbedCornerToeplitz_apply]
  have h11 : M 1 1 = 1 := by simp [M, perturbedCornerToeplitz_apply]
  have hcp : M.charpoly = (Polynomial.X - 1) ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two]
    have htr : M.trace = 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue, h00, h11]
      ring
    have hdet : M.det = 2 := by
      rw [Matrix.det_fin_two, h00, h01, h10, h11]
      ring
    rw [htr, hdet, map_ofNat]
    ring
  refine ⟨fun μ hroot ↦ ?_, ?_⟩
  · rw [hcp, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hroot
    nlinarith [sq_nonneg (μ - 1)]
  · rw [Matrix.charpoly_map, hcp]
    simp only [Polynomial.IsRoot, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    norm_num [Complex.I_sq]

end SectionTwoErrata

end Papers.arxiv_2308_06124
