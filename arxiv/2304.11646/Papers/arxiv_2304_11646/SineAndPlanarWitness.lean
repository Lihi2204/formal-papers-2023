module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11646.MainTheorem

import Papers.arxiv_2304_11646.Feldman

/-!
# Sine Weierstrass Rough Paths and Concrete Planar Witness

Formalization of the geometric rough path and quantitative geometric convergence rate above
$d$-dimensional sine Weierstrass functions, together with the concrete planar witness
$(b_1, a_1; b_2, a_2) = (2, 18/25; 3, 3/5)$ at $\gamma = 2/5 \in (1/3, 1/2]$ from Section 1
(lines 87–96, Figure 1) and Section 3 (lines 425–427, Remark 3.6) of `arXiv:2304.11646`
(`main.tex`).

## Main declarations

- **Sine Weierstrass geometric rough path and geometric convergence rate**:
  `weierstrassSinRoughPathTrunc`, `weierstrassSinRoughPathTrunc_mem_smoothRoughPathSet`,
  `weierstrassSinRoughPathTrunc_mem_closureSmoothRoughPathSet`,
  `isRoughPathAbove_weierstrassSinVec`, `weierstrassSinRoughPath`,
  `weierstrassSinRoughPath_mem_geometricHolderRoughPathSet`,
  `exists_twoParamHolderWith_weierstrassSinIteratedMatrix_sub_trunc`,
  `exists_norm_weierstrassSinIteratedMatrix_sub_trunc_le`,
  `exists_roughPathNorm_weierstrassSin_sub_trunc_le_geom`,
  `weierstrassSinRoughPath_mem_closureSmoothRoughPathSet`.
- **Concrete planar Weierstrass rough-path witness**:
  `figOneBases`, `figOneAmps`, `figOneExponents`, `figOneAmps_pos_and_lt_one`,
  `two_le_figOneBases`, `one_lt_figOneAmps_mul_figOneBases`,
  `irrational_log_figOneBases_div`, `figOneExponents_bounds`,
  `figOneExponents_pos_and_lt_one`, `two_fifths_lt_figOneExponents`,
  `figOneHolderRoughPath`, `figOne_weierstrass_roughPath_witness`.

## Source correspondence

- Rem. 3.6 (`\label{remark:sin-cos}`, lines 425–427):
  `weierstrassSinRoughPathTrunc`, `isRoughPathAbove_weierstrassSinVec`,
  `weierstrassSinRoughPath`, `exists_roughPathNorm_weierstrassSin_sub_trunc_le_geom`,
  `weierstrassSinRoughPath_mem_closureSmoothRoughPathSet`.
- Fig. 1 (`\label{fig:two-Weierstrass-functions}`, lines 87–96):
  `figOneBases`, `figOneAmps`, `figOneExponents`, `figOneExponents_bounds`,
  `figOneHolderRoughPath`, `figOne_weierstrass_roughPath_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2304_11646

open RoughPath

/-! ### 1. Sine Weierstrass geometric rough path and geometric convergence rate -/

section SineBundles

variable (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (γ : ℝ≥0) (hγ1 : (γ : ℝ) ≤ 1) (N : ℕ)

/-- Smooth rough-path lift of the $N$-th sine Weierstrass partial sum `weierstrassSinVecTrunc` at
Hölder exponent $\gamma \le 1$ on $[0, 1]$. -/
noncomputable def weierstrassSinRoughPathTrunc :
    TwoParamHolderSpace γ (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * γ) (Set.Icc (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℝ) :=
  smoothRoughPathLift d γ 1 zero_le_one hγ1 (weierstrassSinVecTrunc d b α N)
    ((contDiff_weierstrassSinVecTrunc d b α N).of_le (by simp))

theorem weierstrassSinRoughPathTrunc_def :
    weierstrassSinRoughPathTrunc d b α γ hγ1 N = smoothRoughPathLift d γ 1 zero_le_one hγ1
      (weierstrassSinVecTrunc d b α N)
      ((contDiff_weierstrassSinVecTrunc d b α N).of_le (by simp)) := rfl

@[simp, grind =] theorem fst_weierstrassSinRoughPathTrunc_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassSinRoughPathTrunc d b α γ hγ1 N).1 st =
      weierstrassSinVecTrunc d b α N st.2 - weierstrassSinVecTrunc d b α N st.1 := by
  rw [weierstrassSinRoughPathTrunc_def, fst_smoothRoughPathLift_apply]

@[simp, grind =] theorem snd_weierstrassSinRoughPathTrunc_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassSinRoughPathTrunc d b α γ hγ1 N).2 st =
      weierstrassSinIteratedMatrixTrunc d b α N st := by
  rcases st with ⟨s, t⟩
  rw [weierstrassSinRoughPathTrunc_def, snd_smoothRoughPathLift_apply,
    ← weierstrassSinIteratedMatrixTrunc_eq_smoothIteratedIntegral]

/-- Every truncated sine Weierstrass rough-path lift belongs to `smoothRoughPathSet`. -/
theorem weierstrassSinRoughPathTrunc_mem_smoothRoughPathSet :
    weierstrassSinRoughPathTrunc d b α γ hγ1 N ∈ smoothRoughPathSet d γ 1 := by
  rw [weierstrassSinRoughPathTrunc_def]
  exact smoothRoughPathLift_mem_smoothRoughPathSet d zero_le_one hγ1
    (contDiff_weierstrassSinVecTrunc d b α N)

/-- Every truncated sine Weierstrass rough-path lift belongs to `closureSmoothRoughPathSet`. -/
theorem weierstrassSinRoughPathTrunc_mem_closureSmoothRoughPathSet :
    weierstrassSinRoughPathTrunc d b α γ hγ1 N ∈ closureSmoothRoughPathSet d γ 1 :=
  mem_closureSmoothRoughPathSet_iff.mpr
    (subset_closure (weierstrassSinRoughPathTrunc_mem_smoothRoughPathSet d b α γ hγ1 N))

end SineBundles

/-- Whenever $b_i \ge 2$, $0 < \alpha_i < 1$, and $0 < \gamma < \alpha_i$ for all $i$,
`weierstrassSinIteratedMatrix` defines a $\gamma$-Hölder rough path above `weierstrassSinVec` on
$[0, 1]$. -/
theorem isRoughPathAbove_weierstrassSinVec {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i : Fin d, 2 ≤ b i) (hα : ∀ i : Fin d, 0 < α i ∧ α i < 1) {γ : ℝ≥0}
    (hγ0 : 0 < (γ : ℝ)) (hγ : ∀ i : Fin d, (γ : ℝ) < α i) :
    IsRoughPathAbove d γ 1 (weierstrassSinVec d b α) (weierstrassSinIteratedMatrix d b α) := by
  obtain ⟨C, -, hC⟩ := exists_twoParamHolderWith_weierstrassSinIteratedMatrix hb hα hγ0 hγ
  exact isRoughPathAbove_iff.mpr
    ⟨memHolder_weierstrassSinVec_of_le hb hα zero_le_one fun i ↦ (hγ i).le,
      weierstrassSinIteratedMatrix_chen hb fun i ↦ (hα i).1, hC.memTwoParamHolder⟩

section LimitingSineBundles

variable (d : ℕ) {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i : Fin d, 2 ≤ b i)
  (hα : ∀ i : Fin d, 0 < α i ∧ α i < 1) {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ))
  (hγ : ∀ i : Fin d, (γ : ℝ) < α i)

/-- Limiting sine Weierstrass rough path bundled in the ambient two-parameter $\gamma$-Hölder
Banach product on $[0, 1]$. -/
noncomputable def weierstrassSinRoughPath :
    TwoParamHolderSpace γ (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * γ) (Set.Icc (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℝ) :=
  (isRoughPathAbove_weierstrassSinVec hb hα hγ0 hγ).toRoughPathPair

theorem weierstrassSinRoughPath_def :
    weierstrassSinRoughPath d hb hα hγ0 hγ =
      (isRoughPathAbove_weierstrassSinVec hb hα hγ0 hγ).toRoughPathPair := rfl

@[simp, grind =] theorem fst_weierstrassSinRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassSinRoughPath d hb hα hγ0 hγ).1 st =
      weierstrassSinVec d b α st.2 - weierstrassSinVec d b α st.1 := by
  rw [weierstrassSinRoughPath_def, IsRoughPathAbove.fst_toRoughPathPair_apply]

@[simp, grind =] theorem snd_weierstrassSinRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassSinRoughPath d hb hα hγ0 hγ).2 st = weierstrassSinIteratedMatrix d b α st := by
  rw [weierstrassSinRoughPath_def, IsRoughPathAbove.snd_toRoughPathPair_apply]

/-- `weierstrassSinRoughPath` belongs to `RoughPath.geometricHolderRoughPathSet`. -/
theorem weierstrassSinRoughPath_mem_geometricHolderRoughPathSet :
    weierstrassSinRoughPath d hb hα hγ0 hγ ∈
      geometricHolderRoughPathSet (euclidOuterProdCLM d) (euclidTransposeCLM d) γ
        (Set.Icc (0 : ℝ) 1) := by
  refine mem_geometricHolderRoughPathSet_iff.mpr ⟨mem_holderRoughPathSet_iff.mp ?_, fun s t ↦ ?_⟩
  · rw [weierstrassSinRoughPath_def]
    exact (isRoughPathAbove_weierstrassSinVec hb hα hγ0 hγ).toRoughPathPair_mem_holderRoughPathSet
  · rw [isGeometricStepTwo_iff, fst_weierstrassSinRoughPath_apply,
      snd_weierstrassSinRoughPath_apply]
    exact weierstrassSinIteratedMatrix_shuffle hb (fun i ↦ (hα i).1) s t

end LimitingSineBundles

/-- Uniform $N$-independent `RoughPath.TwoParamHolderWith` bound on the sine matrix difference
`weierstrassSinIteratedMatrix - weierstrassSinIteratedMatrixTrunc` at exponent $2\beta$. -/
theorem exists_twoParamHolderWith_weierstrassSinIteratedMatrix_sub_trunc {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : ∀ i, (β : ℝ) < α i) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ N : ℕ, TwoParamHolderWith C (2 * β)
      (weierstrassSinIteratedMatrix d b α - weierstrassSinIteratedMatrixTrunc d b α N) := by
  obtain ⟨C₁, hC₁, hN⟩ := exists_twoParamHolderWith_weierstrassSinIteratedMatrixTrunc hb hα hβ₀ hβ
  obtain ⟨C₂, hC₂, hlim⟩ := exists_twoParamHolderWith_weierstrassSinIteratedMatrix hb hα hβ₀ hβ
  exact ⟨C₂ + C₁, add_pos hC₂ hC₁, fun N ↦ hlim.sub (hN N)⟩

/-- Matrix supremum tail bound with geometric rate $r^N$ for the sine Weierstrass iterated
integral matrix: for $d \ge 1$, $b_i \ge 2$, $0 < \varepsilon' < \alpha_i$, and
$r = \max_i b_i^{-\alpha_i + \varepsilon'} \in (0, 1)$, there exists $C > 0$ such that
$\|\mathbb{A}^{\sin}(s, t) - \mathbb{A}_N^{\sin}(s, t)\| \le C r^N$ for all $N \in \mathbb{N}$ and
$s, t \in [0, 1]$. -/
theorem exists_norm_weierstrassSinIteratedMatrix_sub_trunc_le (d : ℕ) [NeZero d]
    {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) {ε' : ℝ}
    (hε'₀ : 0 < ε') (hε' : ∀ i, ε' < α i) :
    let r : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (b i : ℝ) ^ (-α i + ε')
    0 < r ∧ r < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s t : Set.Icc (0 : ℝ) 1),
      ‖weierstrassSinIteratedMatrix d b α (s, t) -
          weierstrassSinIteratedMatrixTrunc d b α N (s, t)‖ ≤ C * r ^ N := by
  classical
  intro r
  have hr_pos_i : ∀ i : Fin d, 0 < (b i : ℝ) ^ (-α i + ε') := fun i ↦
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (hb i)) _
  have hr_pos : 0 < r := (hr_pos_i 0).trans_le
    (Finset.le_sup' (fun i ↦ (b i : ℝ) ^ (-α i + ε')) (Finset.mem_univ 0))
  have hr_lt : r < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
    Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (hb i)) (by linarith [hε' i])
  have hent : ∀ i j : Fin d, ∃ Cij : ℝ, 0 < Cij ∧ ∀ (N : ℕ) (s t : Set.Icc (0 : ℝ) 1),
      |weierstrassSinIteratedMatrix d b α (s, t) i j -
          weierstrassSinIteratedMatrixTrunc d b α N (s, t) i j| ≤ Cij * r ^ N := fun i j ↦ by
    obtain ⟨Cij, hCij, htail⟩ := exists_abs_weierstrassSinIteratedIntegral_sub_trunc_le
      (hb i) (hb j) hε'₀ (lt_min (hε' i) (hε' j))
    refine ⟨2 * Cij, by positivity, fun N s t ↦ ?_⟩
    have hb_r : ∀ k : Fin d, (b k : ℝ) ^ ((-α k + ε') * (N : ℝ)) ≤ r ^ N := fun k ↦ by
      rw [Real.rpow_mul (Nat.cast_nonneg (b k)), Real.rpow_natCast]
      exact pow_le_pow_left₀ (hr_pos_i k).le
        (Finset.le_sup' (fun m ↦ (b m : ℝ) ^ (-α m + ε')) (Finset.mem_univ k)) N
    have hsum_le : (b i : ℝ) ^ ((-α i + ε') * (N : ℝ)) +
        (b j : ℝ) ^ ((-α j + ε') * (N : ℝ)) ≤ 2 * r ^ N := by linarith [hb_r i, hb_r j]
    rw [weierstrassSinIteratedMatrix_apply, weierstrassSinIteratedMatrixTrunc_apply]
    exact (htail N s t).trans ((mul_le_mul_of_nonneg_left hsum_le hCij.le).trans_eq (by ring))
  choose Cij hCij_pos hCij_le using hent
  let C : ℝ := ∑ i : Fin d, ∑ j : Fin d, Cij i j + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, Cij i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hCij_pos i j).le
    dsimp [C]; linarith
  refine ⟨hr_pos, hr_lt, C, hC_pos, fun N s t ↦
    (Matrix.norm_le_iff (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le N))).mpr fun i j ↦ ?_⟩
  have h1 : Cij i j ≤ ∑ j' : Fin d, Cij i j' :=
    Finset.single_le_sum (fun j' _ ↦ (hCij_pos i j').le) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin d, Cij i j' ≤ ∑ i' : Fin d, ∑ j' : Fin d, Cij i' j' :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ (hCij_pos i' j').le)
      (Finset.mem_univ i)
  rw [Matrix.sub_apply, Real.norm_eq_abs]
  exact (hCij_le i j N s t).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hr_pos.le N))

/-- Quantitative geometric convergence rate of the truncated sine Weierstrass rough paths
$\mathbf{W}_N^{\sin}$ to $\mathbf{W}^{\sin}$ in both `roughPathNorm` and the ambient Banach-product
norm. -/
theorem exists_roughPathNorm_weierstrassSin_sub_trunc_le_geom (d : ℕ) [NeZero d]
    {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i)
    (hα_low : ∀ i, 1 / 3 < α i) (hα_high : ∀ i, α i < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < Finset.univ.inf' Finset.univ_nonempty α)
    {β : ℝ} (hβ_low : Finset.univ.inf' Finset.univ_nonempty α - ε < β)
    (hβ_high : β < Finset.univ.inf' Finset.univ_nonempty α)
    {ε' : ℝ} (hε'0 : 0 < ε') (hε' : ε' < Finset.univ.inf' Finset.univ_nonempty α) :
    let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
    let γ : ℝ≥0 := ⟨α_min - ε, (sub_pos.mpr hε).le⟩
    have hα : ∀ i, 0 < α i ∧ α i < 1 := fun i ↦ ⟨by linarith [hα_low i], hα_high i⟩
    have hγ0 : 0 < (γ : ℝ) := sub_pos.mpr hε
    have hγ : ∀ i, (γ : ℝ) < α i := fun i ↦
      (sub_lt_self α_min hε0).trans_le (Finset.inf'_le α (Finset.mem_univ i))
    have hγ1 : (γ : ℝ) ≤ 1 := (hγ 0).le.trans (hα_high 0).le
    let κ : ℝ := 1 - (α_min - ε) / β
    let ρ : ℝ := (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (b i : ℝ) ^ (-α i + ε'))) ^ κ
    (0 < κ ∧ κ < 1) ∧ (0 < ρ ∧ ρ < 1) ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      roughPathNorm γ
        (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
          (weierstrassSinVec d b α st.2 - weierstrassSinVec d b α st.1) -
            (weierstrassSinVecTrunc d b α N st.2 - weierstrassSinVecTrunc d b α N st.1))
        (weierstrassSinIteratedMatrix d b α - weierstrassSinIteratedMatrixTrunc d b α N) ≤
          C * ρ ^ N ∧
      ‖weierstrassSinRoughPath d hb hα hγ0 hγ - weierstrassSinRoughPathTrunc d b α γ hγ1 N‖ ≤
        C * ρ ^ N := by
  intro α_min γ hα hγ0 hγ hγ1 κ ρ
  have hβ0 : 0 < β := hγ0.trans hβ_low
  let β_nn : ℝ≥0 := ⟨β, hβ0.le⟩
  have hβ_nn_high : ∀ i, (β_nn : ℝ) < α i := fun i ↦
    hβ_high.trans_le (Finset.inf'_le α (Finset.mem_univ i))
  have hβ_le : ∀ i, (β_nn : ℝ) ≤ α i := fun i ↦ (hβ_nn_high i).le
  have hβ1 : (β_nn : ℝ) ≤ 1 := (hβ_le 0).trans (hα 0).2.le
  have hX_mem : MemHolder β_nn ((Set.Icc (0 : ℝ) 1).domRestrict (weierstrassSinVec d b α)) :=
    memHolder_weierstrassSinVec_of_le hb hα zero_le_one hβ_le
  have hXN_hol : ∀ N : ℕ, HolderWith
      (∑ i : Fin d, weierstrassHolderConst (b i) (α i) *
        (Real.toNNReal 1) ^ (α i - (β_nn : ℝ)))
      β_nn ((Set.Icc (0 : ℝ) 1).domRestrict (weierstrassSinVecTrunc d b α N)) := fun N ↦ by
    have hmem : MemHolder β_nn
        ((Set.Icc (0 : ℝ) 1).domRestrict (weierstrassSinVecTrunc d b α N)) :=
      memHolder_restrict_iff_memTwoParamHolder.mpr (memTwoParamHolder_smooth_fst zero_le_one hβ1
        ((contDiff_weierstrassSinVecTrunc d b α N).of_le (by simp)))
    exact holderWith_restrict_iff_twoParamHolderWith.mpr
      ((holderWith_restrict_iff_twoParamHolderWith.mp hmem.holderWith).mono
        (nnHolderNorm_weierstrassSinVecTrunc_le_of_le hb hα zero_le_one hβ_le N))
  obtain ⟨C₂_hol, hC₂_pos, h𝕏_hol⟩ :=
    exists_twoParamHolderWith_weierstrassSinIteratedMatrix_sub_trunc hb hα
      (show 0 < (β_nn : ℝ) from hβ0) hβ_nn_high
  obtain ⟨hr0, hr1, C₂_sup, hC₂_sup_pos, hsup₂⟩ :=
    exists_norm_weierstrassSinIteratedMatrix_sub_trunc_le d hb hε'0
      (fun i ↦ hε'.trans_le (Finset.inf'_le α (Finset.mem_univ i)))
  obtain ⟨hκ, hρ, C, hC, hbound⟩ := exists_roughPathNorm_sub_le_geom hb (fun i ↦ (hα i).1) hγ0
    (show (γ : ℝ) < (β_nn : ℝ) from hβ_low) hε'0 hC₂_pos hX_mem.holderWith hXN_hol h𝕏_hol
    (norm_weierstrassSinVec_increment_sub_trunc_le hb (fun i ↦ (hα i).1)) hC₂_sup_pos hr0 hr1 hsup₂
  exact ⟨hκ, hρ, C, hC, fun N ↦ ⟨hbound N, (norm_sub_le_roughPathNorm_of_apply _ _
    (fun st ↦ by rw [fst_weierstrassSinRoughPath_apply, fst_weierstrassSinRoughPathTrunc_apply])
    (fun st ↦ by
      rw [snd_weierstrassSinRoughPath_apply, snd_weierstrassSinRoughPathTrunc_apply]; rfl)).trans
    (hbound N)⟩⟩

/-- Full sine Weierstrass geometric rough-path theorem: for $d \ge 1$, $b_i \ge 2$,
$1/3 < \alpha_i < 1$, $\alpha_{\min} = \min_i \alpha_i$, and $\varepsilon \in (0, \alpha_{\min})$,
setting $\gamma = \alpha_{\min} - \varepsilon$, $(W^{\sin}, \mathbb{A}^{\sin})$ is a
$\gamma$-Hölder rough path above $W^{\sin}$ lying in $\mathscr{C}_g^{\alpha_{\min} - \varepsilon}$,
and the smooth sine truncations converge to it in the rough topology. -/
theorem weierstrassSinRoughPath_mem_closureSmoothRoughPathSet (d : ℕ) [NeZero d]
    {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i)
    (hα_low : ∀ i, 1 / 3 < α i) (hα_high : ∀ i, α i < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < Finset.univ.inf' Finset.univ_nonempty α) :
    let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
    let γ : ℝ≥0 := ⟨α_min - ε, (sub_pos.mpr hε).le⟩
    have hγ1 : (γ : ℝ) ≤ 1 := by
      change α_min - ε ≤ 1
      linarith [Finset.inf'_le α (Finset.mem_univ (0 : Fin d)), hα_high 0]
    ∃ (hRP : IsRoughPathAbove d γ 1 (weierstrassSinVec d b α) (weierstrassSinIteratedMatrix d b α))
      (hmem : hRP.toRoughPathPair ∈ closureSmoothRoughPathSet d γ 1),
      Filter.Tendsto (fun N ↦ weierstrassSinRoughPathTrunc d b α γ hγ1 N)
        Filter.atTop (𝓝 hRP.toRoughPathPair) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (⟨weierstrassSinRoughPathTrunc d b α γ hγ1 N,
          weierstrassSinRoughPathTrunc_mem_closureSmoothRoughPathSet d b α γ hγ1 N⟩ :
            ↥(closureSmoothRoughPathSet d γ 1)))
        Filter.atTop (𝓝 ⟨hRP.toRoughPathPair, hmem⟩) := by
  intro α_min γ hγ1
  have hα : ∀ i, 0 < α i ∧ α i < 1 := fun i ↦ ⟨by linarith [hα_low i], hα_high i⟩
  have hγ0 : 0 < (γ : ℝ) := sub_pos.mpr hε
  have hγ : ∀ i, (γ : ℝ) < α i := fun i ↦
    (sub_lt_self α_min hε0).trans_le (Finset.inf'_le α (Finset.mem_univ i))
  have hmin_pos : 0 < α_min := hγ0.trans_le (sub_le_self α_min hε0.le)
  let β : ℝ := α_min - ε / 2
  obtain ⟨-, ⟨hρ0, hρ1⟩, C, -, hbound⟩ :=
    exists_roughPathNorm_weierstrassSin_sub_trunc_le_geom d hb hα_low hα_high hε0 hε
      (show α_min - ε < β by dsimp [β]; linarith) (show β < α_min by dsimp [β]; linarith)
      (half_pos hmin_pos) (half_lt_self hmin_pos)
  obtain ⟨hmem, hconv, hconv_sub⟩ := tendsto_and_mem_closure_of_norm_geom
    (weierstrassSinRoughPathTrunc_mem_closureSmoothRoughPathSet d b α γ hγ1) hρ0 hρ1
    (fun N ↦ (hbound N).2)
  exact ⟨isRoughPathAbove_weierstrassSinVec hb hα hγ0 hγ, hmem, hconv, hconv_sub⟩

/-! ### 2. Concrete planar Weierstrass witness $(b_1, a_1; b_2, a_2) = (2, 18/25; 3, 3/5)$ -/

/-- Frequency bases $(b_1, b_2) = (2, 3)$ for the planar Weierstrass curve on $[0, 1]$. -/
def figOneBases : Fin 2 → ℕ := ![2, 3]

theorem figOneBases_def : figOneBases = ![2, 3] := rfl

@[simp, grind =] theorem figOneBases_zero : figOneBases 0 = 2 := rfl
@[simp, grind =] theorem figOneBases_one : figOneBases 1 = 3 := rfl

/-- Amplitude parameters $(a_1, a_2) = (18/25, 3/5)$ for the planar Weierstrass curve. -/
noncomputable def figOneAmps : Fin 2 → ℝ := ![18 / 25, 3 / 5]

theorem figOneAmps_def : figOneAmps = ![18 / 25, 3 / 5] := rfl

@[simp, grind =] theorem figOneAmps_zero : figOneAmps 0 = 18 / 25 := rfl
@[simp, grind =] theorem figOneAmps_one : figOneAmps 1 = 3 / 5 := rfl

/-- Hölder exponents $\alpha_i = -\log a_i / \log b_i$ of the planar Weierstrass curve
$(\alpha_1 \approx 0.473931, \alpha_2 \approx 0.464974)$. -/
noncomputable def figOneExponents : Fin 2 → ℝ :=
  fun i ↦ -Real.log (figOneAmps i) / Real.log (figOneBases i : ℝ)

theorem figOneExponents_def :
    figOneExponents = fun i ↦ -Real.log (figOneAmps i) / Real.log (figOneBases i : ℝ) := rfl

@[simp, grind =] theorem figOneExponents_apply (i : Fin 2) :
    figOneExponents i = -Real.log (figOneAmps i) / Real.log (figOneBases i : ℝ) := rfl

/-- Both planar amplitudes lie strictly in $(0, 1)$. -/
theorem figOneAmps_pos_and_lt_one (i : Fin 2) : 0 < figOneAmps i ∧ figOneAmps i < 1 := by
  fin_cases i <;> simp <;> norm_num

/-- Both planar frequency bases satisfy $b_i \ge 2$. -/
theorem two_le_figOneBases (i : Fin 2) : 2 ≤ figOneBases i := by fin_cases i <;> simp

/-- Both planar Weierstrass components satisfy Hardy's condition $a_i b_i > 1$. -/
theorem one_lt_figOneAmps_mul_figOneBases (i : Fin 2) :
    1 < figOneAmps i * (figOneBases i : ℝ) := by fin_cases i <;> simp <;> norm_num

/-- Multiplicative independence of the planar bases: $\log b_1 / \log b_2 = \log 2 / \log 3$ is
irrational. -/
theorem irrational_log_figOneBases_div :
    Irrational (Real.log (figOneBases 0 : ℝ) / Real.log (figOneBases 1 : ℝ)) := by
  simpa using irrational_log_two_div_log_three

private lemma neg_log_div_log_mem_two_fifths_one_half {a b : ℝ} (ha0 : 0 < a) (hb1 : 1 < b)
    (hlow : b ^ 2 * a ^ 5 < 1) (hhigh : 1 < b * a ^ 2) :
    2 / 5 < -Real.log a / Real.log b ∧ -Real.log a / Real.log b < 1 / 2 := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have h1 : Real.log (b ^ 2 * a ^ 5) < 0 := Real.log_neg (by positivity) hlow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  have h2 : 0 < Real.log (b * a ^ 2) := Real.log_pos hhigh
  rw [Real.log_mul hb0.ne' (by positivity), Real.log_pow] at h2
  push_cast at h1 h2
  exact ⟨(lt_div_iff₀ hlogb).mpr (by linarith), (div_lt_iff₀ hlogb).mpr (by linarith)⟩

/-- Tight rational enclosure $2/5 < \alpha_i < 1/2$ for both planar Weierstrass exponents
$\alpha_1 = -\log(18/25)/\log 2$ and $\alpha_2 = -\log(3/5)/\log 3$. -/
theorem figOneExponents_bounds (i : Fin 2) :
    2 / 5 < figOneExponents i ∧ figOneExponents i < 1 / 2 := by
  fin_cases i
  · simpa only [figOneExponents_apply, Fin.zero_eta, figOneAmps_zero, figOneBases_zero,
      Nat.cast_ofNat] using neg_log_div_log_mem_two_fifths_one_half (a := 18 / 25) (b := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [figOneExponents_apply, Fin.mk_one, figOneAmps_one, figOneBases_one,
      Nat.cast_ofNat] using neg_log_div_log_mem_two_fifths_one_half (a := 3 / 5) (b := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Both planar Weierstrass exponents lie strictly in $(0, 1)$. -/
theorem figOneExponents_pos_and_lt_one (i : Fin 2) :
    0 < figOneExponents i ∧ figOneExponents i < 1 :=
  ⟨by linarith [(figOneExponents_bounds i).1], by linarith [(figOneExponents_bounds i).2]⟩

/-- Both planar Weierstrass exponents strictly exceed $2/5$. -/
theorem two_fifths_lt_figOneExponents (i : Fin 2) :
    ((2 / 5 : ℝ≥0) : ℝ) < figOneExponents i := by simpa using (figOneExponents_bounds i).1

/-- Concrete planar Weierstrass rough path at $\gamma = 2/5 \in (1/3, 1/2]$ bundled in
`RoughPath.HolderRoughPath` for direct substitution into linear rough differential equations. -/
noncomputable def figOneHolderRoughPath :
    HolderRoughPath (euclidOuterProdCLM 2) (2 / 5) (Set.Icc (0 : ℝ) 1) :=
  weierstrassHolderRoughPath 2 two_le_figOneBases figOneExponents_pos_and_lt_one
    (by norm_num) two_fifths_lt_figOneExponents

theorem figOneHolderRoughPath_def :
    figOneHolderRoughPath = weierstrassHolderRoughPath 2 two_le_figOneBases
      figOneExponents_pos_and_lt_one (by norm_num) two_fifths_lt_figOneExponents := rfl

@[simp, grind =] theorem fst_figOneHolderRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    figOneHolderRoughPath.1.1 st =
      weierstrassVec 2 figOneBases figOneExponents st.2 -
        weierstrassVec 2 figOneBases figOneExponents st.1 := by
  rw [figOneHolderRoughPath_def, fst_weierstrassHolderRoughPath_apply]

@[simp, grind =] theorem snd_figOneHolderRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    figOneHolderRoughPath.1.2 st = weierstrassIteratedMatrix 2 figOneBases figOneExponents st := by
  rw [figOneHolderRoughPath_def, snd_weierstrassHolderRoughPath_apply]

/-- Unconditional intended-domain witness on $\mathbb{R}^2$ verifying all joint hypotheses and
conclusions of both main rough-path theorems on $(b_1, a_1; b_2, a_2) = (2, 18/25; 3, 3/5)$:
$0 < a_i < 1$, $b_i \ge 2$, $a_i b_i > 1$, $\log b_1 / \log b_2 \notin \mathbb{Q}$,
$2/5 < \alpha_i < 1/2$, geometric $(2/5)$-rough-path lift in
$\mathscr{C}_g^{2/5}([0, 1], \mathbb{R}^2)$ with geometric approximation rate $\le C \rho^N$, and
non-convergence of the first-level partial sums in $C^{\alpha_{\min}}([0, 1], \mathbb{R}^2)$. -/
theorem figOne_weierstrass_roughPath_witness :
    let W_RP := weierstrassRoughPath 2 two_le_figOneBases figOneExponents_pos_and_lt_one
      (γ := 2 / 5) (by norm_num) two_fifths_lt_figOneExponents
    (∀ i : Fin 2, 0 < figOneAmps i ∧ figOneAmps i < 1) ∧
    (∀ i : Fin 2, 2 ≤ figOneBases i) ∧
    (∀ i : Fin 2, 1 < figOneAmps i * (figOneBases i : ℝ)) ∧
    Irrational (Real.log (figOneBases 0 : ℝ) / Real.log (figOneBases 1 : ℝ)) ∧
    (∀ i : Fin 2, 2 / 5 < figOneExponents i ∧ figOneExponents i < 1 / 2) ∧
    (1 / 3 < ((2 / 5 : ℝ≥0) : ℝ) ∧ ((2 / 5 : ℝ≥0) : ℝ) ≤ 1 / 2) ∧
    weierstrassVec 2 figOneBases figOneExponents =
      weierstrassVecAB 2 figOneAmps figOneBases ∧
    weierstrassIteratedMatrix 2 figOneBases figOneExponents =
      weierstrassIteratedMatrixAB 2 figOneAmps figOneBases ∧
    IsRoughPathAbove 2 (2 / 5) 1 (weierstrassVec 2 figOneBases figOneExponents)
      (weierstrassIteratedMatrix 2 figOneBases figOneExponents) ∧
    figOneHolderRoughPath.1 = W_RP ∧
    W_RP ∈ closureSmoothRoughPathSet 2 (2 / 5) 1 ∧
    Filter.Tendsto
      (fun N ↦ weierstrassRoughPathTrunc 2 figOneBases figOneExponents (2 / 5) (by norm_num) N)
      Filter.atTop (𝓝 W_RP) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ‖W_RP - weierstrassRoughPathTrunc 2 figOneBases figOneExponents (2 / 5) (by norm_num) N‖ ≤
        C * ρ ^ N) ∧
    (let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty figOneExponents
      have hα_min0 : 0 ≤ α_min := (Finset.le_inf'_iff Finset.univ_nonempty figOneExponents).mpr
        fun i _ ↦ (figOneExponents_pos_and_lt_one i).1.le
      ¬ Filter.Tendsto (fun N ↦ nnHolderNorm ⟨α_min, hα_min0⟩ ((Set.Icc (0 : ℝ) 1).domRestrict
          fun r ↦ weierstrassVec 2 figOneBases figOneExponents r -
            weierstrassVecTrunc 2 figOneBases figOneExponents N r)) Filter.atTop (𝓝 0)) := by
  intro W_RP
  have ha0 : ∀ i : Fin 2, 0 < figOneAmps i := fun i ↦ (figOneAmps_pos_and_lt_one i).1
  have ha1 : ∀ i : Fin 2, figOneAmps i < 1 := fun i ↦ (figOneAmps_pos_and_lt_one i).2
  have hparam := weierstrassVec_param_equiv ha0 ha1 two_le_figOneBases
    one_lt_figOneAmps_mul_figOneBases
  obtain ⟨hmem, hconv, -⟩ := weierstrassRoughPath_mem_closureSmoothRoughPathSet_of_lt 2
    two_le_figOneBases figOneExponents_pos_and_lt_one (γ := 2 / 5) (by norm_num)
    two_fifths_lt_figOneExponents
  obtain ⟨ρ, hρ0, hρ1, C, hC, hgeom⟩ :=
    exists_norm_weierstrassRoughPath_sub_trunc_le_geom_of_lt 2 two_le_figOneBases
      figOneExponents_pos_and_lt_one (γ := 2 / 5) (by norm_num) two_fifths_lt_figOneExponents
  exact ⟨figOneAmps_pos_and_lt_one, two_le_figOneBases, one_lt_figOneAmps_mul_figOneBases,
    irrational_log_figOneBases_div, figOneExponents_bounds, ⟨by norm_num, by norm_num⟩,
    hparam.2.2.1, weierstrassIteratedMatrixAB_neg_log_div_log ha0 two_le_figOneBases,
    isRoughPathAbove_weierstrassVec two_le_figOneBases figOneExponents_pos_and_lt_one
      (by norm_num) two_fifths_lt_figOneExponents,
    rfl, hmem, hconv, ⟨ρ, hρ0, hρ1, C, hC, hgeom⟩,
    not_tendsto_nnHolderNorm_weierstrassVec_sub_trunc 2 two_le_figOneBases
      figOneExponents_pos_and_lt_one⟩

end Papers.arxiv_2304_11646
