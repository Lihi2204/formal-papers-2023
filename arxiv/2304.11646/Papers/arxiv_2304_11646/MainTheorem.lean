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

public import Papers.arxiv_2304_11646.IteratedIntegralMatrix
public import Papers.arxiv_2304_11646.RoughPathInterpolation
public import Papers.arxiv_2304_11646.WeierstrassHolder

import Papers.arxiv_2304_11646.Feldman

/-!
# Geometric Rough Paths above Vector-Valued Weierstrass Functions and Geometric Convergence Rate

Formalization of the main rough-path existence, geometric-closure membership, and quantitative
geometric-rate approximation theorems for $d$-dimensional cosine Weierstrass signals on $[0, 1]$ in
both $(b, \alpha)$ and $(a, b)$ parameterizations from Section 1 (lines 76–79) and Section 3
(lines 388–424) of `arXiv:2304.11646` (`main.tex`).

## Main declarations

- **Truncated and limiting cosine Weierstrass rough paths**:
  `weierstrassRoughPathTrunc`, `weierstrassRoughPathTrunc_mem_smoothRoughPathSet`,
  `weierstrassRoughPathTrunc_mem_closureSmoothRoughPathSet`,
  `isRoughPathAbove_weierstrassVec`, `weierstrassRoughPath`,
  `weierstrassRoughPath_mem_geometricHolderRoughPathSet`,
  `weierstrassHolderRoughPath`, `weierstrassGeometricRoughPath`.
- **Main theorem and quantitative geometric rate in $(b, \alpha)$ parameters**:
  `norm_sub_le_roughPathNorm_of_apply`, `exists_roughPathNorm_sub_le_geom`,
  `tendsto_and_mem_closure_of_norm_geom`,
  `exists_roughPathNorm_weierstrass_sub_trunc_le_geom`,
  `exists_norm_weierstrassRoughPath_sub_trunc_le_geom_of_lt`,
  `weierstrassRoughPath_mem_closureSmoothRoughPathSet_of_lt`,
  `weierstrassRoughPath_mem_closureSmoothRoughPathSet`,
  `not_eq_sup_second_product_bound_matrix`.
- **Main theorem in $(a, b)$ parameters**:
  `weierstrassRoughPathABTrunc`, `weierstrassRoughPathABTrunc_mem_smoothRoughPathSet`,
  `weierstrassRoughPathABTrunc_mem_closureSmoothRoughPathSet`,
  `weierstrassRoughPathTrunc_neg_log_div_log`, `isRoughPathAbove_weierstrassVecAB`,
  `tendsto_weierstrassIteratedIntegralABTrunc_coord`,
  `weierstrassRoughPathAB_mem_closureSmoothRoughPathSet`,
  `exists_rough_regime_weierstrassVecAB`,
  `weierstrassAB_tendsto_and_geometricRoughPath`.

## Source correspondence

- Thm. 1.1 (`\label{theorem:main}`, lines 76–79):
  `weierstrassRoughPathABTrunc`, `isRoughPathAbove_weierstrassVecAB`,
  `tendsto_weierstrassIteratedIntegralABTrunc_coord`,
  `weierstrassRoughPathAB_mem_closureSmoothRoughPathSet`,
  `exists_rough_regime_weierstrassVecAB`,
  `weierstrassAB_tendsto_and_geometricRoughPath`.
- Thm. 3.5 (`\label{theorem:main-full}`, lines 388–402) & geometric convergence rate
  (`\label{eq:geometric-convergence}`, lines 398–400 & 407–424):
  `weierstrassRoughPathTrunc`, `isRoughPathAbove_weierstrassVec`,
  `weierstrassRoughPath`, `weierstrassHolderRoughPath`, `weierstrassGeometricRoughPath`,
  `weierstrassRoughPath_mem_closureSmoothRoughPathSet`,
  `exists_roughPathNorm_weierstrass_sub_trunc_le_geom`,
  `not_eq_sup_second_product_bound_matrix`.

## Formalization Notes

- **Equation (`\label{eq:sup-second}`, lines 420–423)**: The proof uses the repaired border-strip
  sum tail estimate (`exists_abs_weierstrassIteratedIntegral_sub_trunc_le`) rather than the
  literal product bound in `\label{eq:sup-second}`, which is disproved for
  `weierstrassIteratedMatrix` in `not_eq_sup_second_product_bound_matrix`.
-/

@[expose] public section

open scoped NNReal Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2304_11646

open RoughPath

/-! ### 1. Bundled truncated and limiting cosine Weierstrass rough paths -/

section TruncatedCosineBundles

variable (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (γ : ℝ≥0) (hγ1 : (γ : ℝ) ≤ 1) (N : ℕ)

/-- Smooth rough-path lift $\mathbf{W}_N$ of the $N$-th partial sum `weierstrassVecTrunc` at Hölder
exponent $\gamma \le 1$ on $[0, 1]$. -/
noncomputable def weierstrassRoughPathTrunc :
    TwoParamHolderSpace γ (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * γ) (Set.Icc (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℝ) :=
  smoothRoughPathLift d γ 1 zero_le_one hγ1 (weierstrassVecTrunc d b α N)
    ((contDiff_weierstrassVecTrunc d b α N).of_le (by simp))

theorem weierstrassRoughPathTrunc_def :
    weierstrassRoughPathTrunc d b α γ hγ1 N = smoothRoughPathLift d γ 1 zero_le_one hγ1
      (weierstrassVecTrunc d b α N) ((contDiff_weierstrassVecTrunc d b α N).of_le (by simp)) := rfl

@[simp, grind =] theorem fst_weierstrassRoughPathTrunc_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassRoughPathTrunc d b α γ hγ1 N).1 st =
      weierstrassVecTrunc d b α N st.2 - weierstrassVecTrunc d b α N st.1 := by
  rw [weierstrassRoughPathTrunc_def, fst_smoothRoughPathLift_apply]

@[simp, grind =] theorem snd_weierstrassRoughPathTrunc_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassRoughPathTrunc d b α γ hγ1 N).2 st = weierstrassIteratedMatrixTrunc d b α N st := by
  rcases st with ⟨s, t⟩
  rw [weierstrassRoughPathTrunc_def, snd_smoothRoughPathLift_apply,
    ← weierstrassIteratedMatrixTrunc_eq_smoothIteratedIntegral]

/-- Every truncated Weierstrass rough-path lift belongs to `smoothRoughPathSet`. -/
theorem weierstrassRoughPathTrunc_mem_smoothRoughPathSet :
    weierstrassRoughPathTrunc d b α γ hγ1 N ∈ smoothRoughPathSet d γ 1 := by
  rw [weierstrassRoughPathTrunc_def]
  exact smoothRoughPathLift_mem_smoothRoughPathSet d zero_le_one hγ1
    (contDiff_weierstrassVecTrunc d b α N)

/-- Every truncated Weierstrass rough-path lift belongs to `closureSmoothRoughPathSet`. -/
theorem weierstrassRoughPathTrunc_mem_closureSmoothRoughPathSet :
    weierstrassRoughPathTrunc d b α γ hγ1 N ∈ closureSmoothRoughPathSet d γ 1 :=
  mem_closureSmoothRoughPathSet_iff.mpr
    (subset_closure (weierstrassRoughPathTrunc_mem_smoothRoughPathSet d b α γ hγ1 N))

end TruncatedCosineBundles

/-- Whenever $b_i \ge 2$, $0 < \alpha_i < 1$, and $0 < \gamma < \alpha_i$ for all $i$,
`weierstrassIteratedMatrix` defines a $\gamma$-Hölder rough path above `weierstrassVec` on
$[0, 1]$. -/
theorem isRoughPathAbove_weierstrassVec {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i : Fin d, 2 ≤ b i) (hα : ∀ i : Fin d, 0 < α i ∧ α i < 1) {γ : ℝ≥0}
    (hγ0 : 0 < (γ : ℝ)) (hγ : ∀ i : Fin d, (γ : ℝ) < α i) :
    IsRoughPathAbove d γ 1 (weierstrassVec d b α) (weierstrassIteratedMatrix d b α) := by
  obtain ⟨C, -, hC⟩ := exists_twoParamHolderWith_weierstrassIteratedMatrix hb hα hγ0 hγ
  exact isRoughPathAbove_iff.mpr
    ⟨memHolder_weierstrassVec_of_le hb hα zero_le_one fun i ↦ (hγ i).le,
      weierstrassIteratedMatrix_chen hb fun i ↦ (hα i).1, hC.memTwoParamHolder⟩

section LimitingCosineBundles

variable (d : ℕ) {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i : Fin d, 2 ≤ b i)
  (hα : ∀ i : Fin d, 0 < α i ∧ α i < 1) {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ))
  (hγ : ∀ i : Fin d, (γ : ℝ) < α i)

/-- Limiting cosine Weierstrass rough path $\mathbf{W}(s, t) = (W(t) - W(s), \mathbb{A}(s, t))$
bundled in the ambient two-parameter $\gamma$-Hölder Banach product on $[0, 1]$. -/
noncomputable def weierstrassRoughPath :
    TwoParamHolderSpace γ (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * γ) (Set.Icc (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℝ) :=
  (isRoughPathAbove_weierstrassVec hb hα hγ0 hγ).toRoughPathPair

theorem weierstrassRoughPath_def :
    weierstrassRoughPath d hb hα hγ0 hγ =
      (isRoughPathAbove_weierstrassVec hb hα hγ0 hγ).toRoughPathPair := rfl

@[simp, grind =] theorem fst_weierstrassRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassRoughPath d hb hα hγ0 hγ).1 st =
      weierstrassVec d b α st.2 - weierstrassVec d b α st.1 := by
  rw [weierstrassRoughPath_def, IsRoughPathAbove.fst_toRoughPathPair_apply]

@[simp, grind =] theorem snd_weierstrassRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassRoughPath d hb hα hγ0 hγ).2 st = weierstrassIteratedMatrix d b α st := by
  rw [weierstrassRoughPath_def, IsRoughPathAbove.snd_toRoughPathPair_apply]

/-- `weierstrassRoughPath` satisfies Chen's multiplicative relation and the step-two shuffle
identity, hence belongs to `RoughPath.geometricHolderRoughPathSet`. -/
theorem weierstrassRoughPath_mem_geometricHolderRoughPathSet :
    weierstrassRoughPath d hb hα hγ0 hγ ∈
      geometricHolderRoughPathSet (euclidOuterProdCLM d) (euclidTransposeCLM d) γ
        (Set.Icc (0 : ℝ) 1) := by
  refine mem_geometricHolderRoughPathSet_iff.mpr ⟨mem_holderRoughPathSet_iff.mp ?_, fun s t ↦ ?_⟩
  · rw [weierstrassRoughPath_def]
    exact (isRoughPathAbove_weierstrassVec hb hα hγ0 hγ).toRoughPathPair_mem_holderRoughPathSet
  · rw [isGeometricStepTwo_iff, fst_weierstrassRoughPath_apply, snd_weierstrassRoughPath_apply]
    exact weierstrassIteratedMatrix_shuffle hb (fun i ↦ (hα i).1) s t

/-- Limiting cosine Weierstrass rough path bundled as an element of `RoughPath.HolderRoughPath` on
$[0, 1]$ for direct substitution into rough differential equations. -/
noncomputable def weierstrassHolderRoughPath :
    HolderRoughPath (euclidOuterProdCLM d) γ (Set.Icc (0 : ℝ) 1) :=
  (isRoughPathAbove_weierstrassVec hb hα hγ0 hγ).toHolderRoughPath

theorem weierstrassHolderRoughPath_def :
    weierstrassHolderRoughPath d hb hα hγ0 hγ =
      (isRoughPathAbove_weierstrassVec hb hα hγ0 hγ).toHolderRoughPath := rfl

theorem val_weierstrassHolderRoughPath :
    (weierstrassHolderRoughPath d hb hα hγ0 hγ).1 = weierstrassRoughPath d hb hα hγ0 hγ := rfl

@[simp, grind =] theorem fst_weierstrassHolderRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassHolderRoughPath d hb hα hγ0 hγ).1.1 st =
      weierstrassVec d b α st.2 - weierstrassVec d b α st.1 := by
  rw [val_weierstrassHolderRoughPath, fst_weierstrassRoughPath_apply]

@[simp, grind =] theorem snd_weierstrassHolderRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassHolderRoughPath d hb hα hγ0 hγ).1.2 st = weierstrassIteratedMatrix d b α st := by
  rw [val_weierstrassHolderRoughPath, snd_weierstrassRoughPath_apply]

/-- Limiting cosine Weierstrass rough path bundled as an element of
`RoughPath.GeometricHolderRoughPath` on $[0, 1]$. -/
noncomputable def weierstrassGeometricRoughPath :
    GeometricHolderRoughPath (euclidOuterProdCLM d) (euclidTransposeCLM d) γ (Set.Icc (0 : ℝ) 1) :=
  ⟨weierstrassRoughPath d hb hα hγ0 hγ,
    weierstrassRoughPath_mem_geometricHolderRoughPathSet d hb hα hγ0 hγ⟩

theorem weierstrassGeometricRoughPath_def :
    weierstrassGeometricRoughPath d hb hα hγ0 hγ = ⟨weierstrassRoughPath d hb hα hγ0 hγ,
      weierstrassRoughPath_mem_geometricHolderRoughPathSet d hb hα hγ0 hγ⟩ := rfl

theorem val_weierstrassGeometricRoughPath :
    (weierstrassGeometricRoughPath d hb hα hγ0 hγ).1 = weierstrassRoughPath d hb hα hγ0 hγ := rfl

@[simp, grind =] theorem fst_weierstrassGeometricRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassGeometricRoughPath d hb hα hγ0 hγ).1.1 st =
      weierstrassVec d b α st.2 - weierstrassVec d b α st.1 := by
  rw [val_weierstrassGeometricRoughPath, fst_weierstrassRoughPath_apply]

@[simp, grind =] theorem snd_weierstrassGeometricRoughPath_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassGeometricRoughPath d hb hα hγ0 hγ).1.2 st = weierstrassIteratedMatrix d b α st := by
  rw [val_weierstrassGeometricRoughPath, snd_weierstrassRoughPath_apply]

end LimitingCosineBundles

/-! ### 2. Full main theorem and quantitative geometric convergence rate -/

/-- Ambient Banach-product distance bound in terms of `roughPathNorm` on componentwise differences
over $[0, 1]$. -/
theorem norm_sub_le_roughPathNorm_of_apply {d : ℕ} {γ : ℝ≥0}
    (Z Z' : TwoParamHolderSpace γ (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * γ) (Set.Icc (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℝ))
    {A₁ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d)}
    {A₂ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Matrix (Fin d) (Fin d) ℝ}
    (h₁ : ∀ st, Z.1 st - Z'.1 st = A₁ st) (h₂ : ∀ st, Z.2 st - Z'.2 st = A₂ st) :
    ‖Z - Z'‖ ≤ roughPathNorm γ A₁ A₂ := by
  have hf₁ : ((Z - Z').1 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d)) =
      A₁ := funext h₁
  have hf₂ : ((Z - Z').2 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Matrix (Fin d) (Fin d) ℝ) =
      A₂ := funext h₂
  exact (norm_le_roughPathNorm (Z - Z')).trans_eq (by rw [hf₁, hf₂])

/-- General quantitative rough-path geometric convergence bound via Hölder interpolation between
uniform $\beta$-Hölder bounds and geometric supremum tail bounds at rate $r^N$. -/
theorem exists_roughPathNorm_sub_le_geom {d : ℕ} [NeZero d] {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα0 : ∀ i, 0 < α i) {γ β : ℝ≥0}
    (hγ0 : 0 < (γ : ℝ)) (hγβ : (γ : ℝ) < (β : ℝ)) {ε' : ℝ} (hε'0 : 0 < ε')
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {X_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d)}
    {𝕏 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Matrix (Fin d) (Fin d) ℝ}
    {𝕏_N : ℕ → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Matrix (Fin d) (Fin d) ℝ}
    {C₁_hol C₁_trunc C₂_hol : ℝ≥0} (hC₂_pos : 0 < C₂_hol)
    (hX_hol : HolderWith C₁_hol β ((Set.Icc (0 : ℝ) 1).domRestrict X))
    (hXN_hol : ∀ N, HolderWith C₁_trunc β ((Set.Icc (0 : ℝ) 1).domRestrict (X_N N)))
    (h𝕏_hol : ∀ N, TwoParamHolderWith C₂_hol (2 * β) (𝕏 - 𝕏_N N))
    (hinc : ∀ (N : ℕ) (s t : ℝ), ‖(X t - X s) - (X_N N t - X_N N s)‖ ≤ 2 * ∑ i : Fin d,
      ((b i : ℝ) ^ (-α i) / (1 - (b i : ℝ) ^ (-α i))) * (b i : ℝ) ^ (-(N : ℝ) * α i))
    {C₂_sup : ℝ} (hC₂_sup_pos : 0 < C₂_sup)
    (hr0 : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ (b i : ℝ) ^ (-α i + ε'))
    (hr1 : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (b i : ℝ) ^ (-α i + ε')) < 1)
    (hsup₂ : ∀ (N : ℕ) (s t : Set.Icc (0 : ℝ) 1), ‖(𝕏 - 𝕏_N N) (s, t)‖ ≤
      C₂_sup * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (b i : ℝ) ^ (-α i + ε')) ^ N) :
    let κ : ℝ := 1 - (γ : ℝ) / (β : ℝ)
    let ρ : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (b i : ℝ) ^ (-α i + ε')) ^ κ
    (0 < κ ∧ κ < 1) ∧ (0 < ρ ∧ ρ < 1) ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      roughPathNorm γ
        (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
          (X st.2 - X st.1) - (X_N N st.2 - X_N N st.1))
        (𝕏 - 𝕏_N N) ≤ C * ρ ^ N := by
  intro κ ρ
  set r : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (b i : ℝ) ^ (-α i + ε')
  have hterm : ∀ i : Fin d, 0 ≤ (b i : ℝ) ^ (-α i) / (1 - (b i : ℝ) ^ (-α i)) := fun i ↦ by
    have hb1 : (1 : ℝ) < (b i : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (hb i)
    exact div_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans hb1) _).le
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb1 (neg_lt_zero.mpr (hα0 i)))).le
  let C₁_sup : ℝ := 2 * (∑ i : Fin d, (b i : ℝ) ^ (-α i) / (1 - (b i : ℝ) ^ (-α i))) + 1
  have hC₁_sup_pos : 0 < C₁_sup := by
    have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
    dsimp [C₁_sup]; linarith
  have hsup₁ : ∀ (N : ℕ) (s t : Set.Icc (0 : ℝ) 1),
      ‖(X t - X s) - (X_N N t - X_N N s)‖ ≤ C₁_sup * r ^ N := fun N s t ↦ by
    have hpow_le : ∀ i : Fin d, (b i : ℝ) ^ (-(N : ℝ) * α i) ≤ r ^ N := fun i ↦ by
      have hb1 : (1 : ℝ) ≤ (b i : ℝ) := by exact_mod_cast (show 1 ≤ b i by have := hb i; omega)
      have hexp : -(N : ℝ) * α i ≤ (-α i + ε') * (N : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      exact (Real.rpow_le_rpow_of_exponent_le hb1 hexp).trans <|
        (by rw [Real.rpow_mul (zero_le_one.trans hb1), Real.rpow_natCast] :
          (b i : ℝ) ^ ((-α i + ε') * (N : ℝ)) = ((b i : ℝ) ^ (-α i + ε')) ^ N).trans_le
          (pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hb1) _)
            (Finset.le_sup' (fun k ↦ (b k : ℝ) ^ (-α k + ε')) (Finset.mem_univ i)) N)
    refine (hinc N s t).trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpow_le i) (hterm i))
      zero_le_two).trans ?_)
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [C₁_sup]; linarith) (pow_nonneg hr0.le N)
  have hβ0 : 0 < (β : ℝ) := hγ0.trans hγβ
  have hdiv_pos : 0 < (γ : ℝ) / (β : ℝ) := div_pos hγ0 hβ0
  have hκ_pos : 0 < κ := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
  have hκ_lt : κ < 1 := by dsimp [κ]; linarith
  have h1mκ_pos : 0 < 1 - κ := by dsimp [κ]; linarith
  let B_hol : ℝ := ((C₁_hol + C₁_trunc : ℝ≥0) : ℝ) + (C₂_hol : ℝ)
  have hB_pos : 0 < B_hol := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _)
    (NNReal.coe_pos.mpr hC₂_pos)
  let C : ℝ := B_hol ^ (1 - κ) * (C₁_sup + C₂_sup) ^ κ
  refine ⟨⟨hκ_pos, hκ_lt⟩, ⟨Real.rpow_pos_of_pos hr0 κ, Real.rpow_lt_one hr0.le hr1 hκ_pos⟩,
    C, mul_pos (Real.rpow_pos_of_pos hB_pos _)
      (Real.rpow_pos_of_pos (add_pos hC₁_sup_pos hC₂_sup_pos) _), fun N ↦ ?_⟩
  let A₁ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) :=
    fun st ↦ (X st.2 - X st.1) - (X_N N st.2 - X_N N st.1)
  have hA₁_hol : TwoParamHolderWith (C₁_hol + C₁_trunc) β A₁ :=
    (holderWith_restrict_iff_twoParamHolderWith.mp hX_hol).sub
      (holderWith_restrict_iff_twoParamHolderWith.mp (hXN_hol N))
  have hRP_β : roughPathNorm β A₁ (𝕏 - 𝕏_N N) ≤ B_hol := by
    rw [roughPathNorm_def]
    exact add_le_add (NNReal.coe_le_coe.mpr hA₁_hol.nnTwoParamHolderNorm_le)
      (NNReal.coe_le_coe.mpr (h𝕏_hol N).nnTwoParamHolderNorm_le)
  have hinterp := roughPathNorm_le_rpow_mul_sup (NNReal.coe_pos.mp hγ0)
    (NNReal.coe_lt_coe.mp hγβ) hA₁_hol.memTwoParamHolder (h𝕏_hol N).memTwoParamHolder
    (mul_nonneg hC₁_sup_pos.le (pow_nonneg hr0.le N))
    (mul_nonneg hC₂_sup_pos.le (pow_nonneg hr0.le N)) (hsup₁ N) (hsup₂ N)
  have hsup_rpow : (C₁_sup * r ^ N + C₂_sup * r ^ N) ^ κ = (C₁_sup + C₂_sup) ^ κ * ρ ^ N := by
    rw [← add_mul, Real.mul_rpow (add_pos hC₁_sup_pos hC₂_sup_pos).le (pow_nonneg hr0.le N),
      ← Real.rpow_natCast r N, ← Real.rpow_mul hr0.le, mul_comm (N : ℝ) κ,
      Real.rpow_mul hr0.le, Real.rpow_natCast]
  exact hinterp.trans ((mul_le_mul
    (Real.rpow_le_rpow (roughPathNorm_nonneg _ _ _) hRP_β h1mκ_pos.le) hsup_rpow.le
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB_pos.le _)).trans_eq
    (by dsimp [C]; ring))

/-- Deduction of rough-topology convergence and `closureSmoothRoughPathSet` membership from a
geometric norm bound $\le C \rho^N$ with $\rho \in (0, 1)$. -/
theorem tendsto_and_mem_closure_of_norm_geom {d : ℕ} {γ : ℝ≥0}
    {Z : TwoParamHolderSpace γ (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * γ) (Set.Icc (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℝ)}
    {Z_N : ℕ → TwoParamHolderSpace γ (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * γ) (Set.Icc (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℝ)}
    (hZ_N_mem : ∀ N, Z_N N ∈ closureSmoothRoughPathSet d γ 1)
    {ρ C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hbound : ∀ N : ℕ, ‖Z - Z_N N‖ ≤ C * ρ ^ N) :
    ∃ hmem : Z ∈ closureSmoothRoughPathSet d γ 1,
      Filter.Tendsto Z_N Filter.atTop (𝓝 Z) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (⟨Z_N N, hZ_N_mem N⟩ : ↥(closureSmoothRoughPathSet d γ 1)))
        Filter.atTop (𝓝 ⟨Z, hmem⟩) := by
  have htend0 : Filter.Tendsto (fun N : ℕ ↦ C * ρ ^ N) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  have hconv : Filter.Tendsto Z_N Filter.atTop (𝓝 Z) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ (norm_sub_rev (Z_N N) Z).trans_le (hbound N)) htend0
  have hmem : Z ∈ closureSmoothRoughPathSet d γ 1 :=
    mem_closureSmoothRoughPathSet_iff.mpr (isClosed_closure.mem_of_tendsto hconv
      (Filter.Eventually.of_forall fun N ↦ mem_closureSmoothRoughPathSet_iff.mp (hZ_N_mem N)))
  exact ⟨hmem, hconv, tendsto_subtype_rng.mpr hconv⟩

/-- Quantitative geometric convergence rate of the truncated Weierstrass rough paths
$\mathbf{W}_N$ to $\mathbf{W}$ in both `roughPathNorm` and the ambient Banach-product norm: for
$d \ge 1$, $b_i \ge 2$, $1/3 < \alpha_i < 1$, $\alpha_{\min} = \min_i \alpha_i$,
$0 < \varepsilon < \alpha_{\min}$, $\alpha_{\min} - \varepsilon < \beta < \alpha_{\min}$,
$\kappa = 1 - (\alpha_{\min} - \varepsilon) / \beta$, and $0 < \varepsilon' < \alpha_{\min}$,
setting $\rho = (\max_i b_i^{-\alpha_i + \varepsilon'})^\kappa$, one has $\kappa \in (0, 1)$,
$\rho \in (0, 1)$, and $\|\mathbf{W} - \mathbf{W}_N\|_{\alpha_{\min} - \varepsilon,
2(\alpha_{\min} - \varepsilon)} \le C \rho^N$ (hence $\|\mathbf{W} - \mathbf{W}_N\| \le C \rho^N$)
for all $N \in \mathbb{N}$. -/
theorem exists_roughPathNorm_weierstrass_sub_trunc_le_geom (d : ℕ) [NeZero d]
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
          (weierstrassVec d b α st.2 - weierstrassVec d b α st.1) -
            (weierstrassVecTrunc d b α N st.2 - weierstrassVecTrunc d b α N st.1))
        (weierstrassIteratedMatrix d b α - weierstrassIteratedMatrixTrunc d b α N) ≤ C * ρ ^ N ∧
      ‖weierstrassRoughPath d hb hα hγ0 hγ - weierstrassRoughPathTrunc d b α γ hγ1 N‖ ≤
        C * ρ ^ N := by
  intro α_min γ hα hγ0 hγ hγ1 κ ρ
  have hβ0 : 0 < β := hγ0.trans hβ_low
  let β_nn : ℝ≥0 := ⟨β, hβ0.le⟩
  have hβ_nn_high : ∀ i, (β_nn : ℝ) < α i := fun i ↦
    hβ_high.trans_le (Finset.inf'_le α (Finset.mem_univ i))
  have hβ_le : ∀ i, (β_nn : ℝ) ≤ α i := fun i ↦ (hβ_nn_high i).le
  obtain ⟨C₂_hol, hC₂_pos, h𝕏_hol⟩ :=
    exists_twoParamHolderWith_weierstrassIteratedMatrix_sub_trunc hb hα (show 0 < (β_nn : ℝ) from
      hβ0) hβ_nn_high
  obtain ⟨hr0, hr1, C₂_sup, hC₂_sup_pos, hsup₂⟩ :=
    exists_norm_weierstrassIteratedMatrix_sub_trunc_le d hb hε'0
      (fun i ↦ hε'.trans_le (Finset.inf'_le α (Finset.mem_univ i)))
  obtain ⟨hκ, hρ, C, hC, hbound⟩ := exists_roughPathNorm_sub_le_geom hb (fun i ↦ (hα i).1) hγ0
    (show (γ : ℝ) < (β_nn : ℝ) from hβ_low) hε'0 hC₂_pos
    (holderWith_weierstrassVec_of_le hb hα zero_le_one hβ_le)
    (holderWith_weierstrassVecTrunc_of_le hb hα zero_le_one hβ_le) h𝕏_hol
    (norm_weierstrassVec_increment_sub_trunc_le hb (fun i ↦ (hα i).1)) hC₂_sup_pos hr0 hr1 hsup₂
  exact ⟨hκ, hρ, C, hC, fun N ↦ ⟨hbound N, (norm_sub_le_roughPathNorm_of_apply _ _
    (fun st ↦ by rw [fst_weierstrassRoughPath_apply, fst_weierstrassRoughPathTrunc_apply])
    (fun st ↦ by
      rw [snd_weierstrassRoughPath_apply, snd_weierstrassRoughPathTrunc_apply]; rfl)).trans
    (hbound N)⟩⟩

/-- Geometric rough-path norm convergence bound directly at any target exponent
$0 < \gamma < \min_i \alpha_i$ when $d \ge 1$, $b_i \ge 2$, and $0 < \alpha_i < 1$. -/
theorem exists_norm_weierstrassRoughPath_sub_trunc_le_geom_of_lt (d : ℕ) [NeZero d]
    {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1)
    {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ)) (hγ : ∀ i, (γ : ℝ) < α i) :
    have hγ1 : (γ : ℝ) ≤ 1 := (hγ 0).le.trans (hα 0).2.le
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ‖weierstrassRoughPath d hb hα hγ0 hγ - weierstrassRoughPathTrunc d b α γ hγ1 N‖ ≤
        C * ρ ^ N := by
  intro hγ1
  let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  have hγ_lt_min : (γ : ℝ) < α_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hγ i
  have hmin_pos : 0 < α_min := hγ0.trans hγ_lt_min
  let β_nn : ℝ≥0 := ⟨((γ : ℝ) + α_min) / 2, by linarith⟩
  have hβ_nn0 : 0 < (β_nn : ℝ) := by change 0 < ((γ : ℝ) + α_min) / 2; linarith
  have hγβ_nn : (γ : ℝ) < (β_nn : ℝ) := by change (γ : ℝ) < ((γ : ℝ) + α_min) / 2; linarith
  have hβ_nn_high : ∀ i, (β_nn : ℝ) < α i := fun i ↦
    (show ((γ : ℝ) + α_min) / 2 < α_min by linarith).trans_le (Finset.inf'_le α (Finset.mem_univ i))
  have hβ_le : ∀ i, (β_nn : ℝ) ≤ α i := fun i ↦ (hβ_nn_high i).le
  obtain ⟨C₂_hol, hC₂_pos, h𝕏_hol⟩ :=
    exists_twoParamHolderWith_weierstrassIteratedMatrix_sub_trunc hb hα hβ_nn0 hβ_nn_high
  obtain ⟨hr0, hr1, C₂_sup, hC₂_sup_pos, hsup₂⟩ :=
    exists_norm_weierstrassIteratedMatrix_sub_trunc_le d hb (half_pos hmin_pos)
      (fun i ↦ (half_lt_self hmin_pos).trans_le (Finset.inf'_le α (Finset.mem_univ i)))
  obtain ⟨-, ⟨hρ0, hρ1⟩, C, hC, hbound⟩ := exists_roughPathNorm_sub_le_geom hb
    (fun i ↦ (hα i).1) hγ0 hγβ_nn (half_pos hmin_pos) hC₂_pos
    (holderWith_weierstrassVec_of_le hb hα zero_le_one hβ_le)
    (holderWith_weierstrassVecTrunc_of_le hb hα zero_le_one hβ_le) h𝕏_hol
    (norm_weierstrassVec_increment_sub_trunc_le hb (fun i ↦ (hα i).1)) hC₂_sup_pos hr0 hr1 hsup₂
  exact ⟨_, hρ0, hρ1, C, hC, fun N ↦ (norm_sub_le_roughPathNorm_of_apply _ _
    (fun st ↦ by rw [fst_weierstrassRoughPath_apply, fst_weierstrassRoughPathTrunc_apply])
    (fun st ↦ by
      rw [snd_weierstrassRoughPath_apply, snd_weierstrassRoughPathTrunc_apply]; rfl)).trans
    (hbound N)⟩

/-- For $d \ge 1$, $b_i \ge 2$, $0 < \alpha_i < 1$, and any $0 < \gamma < \alpha_i$,
`weierstrassRoughPath` belongs to `closureSmoothRoughPathSet d γ 1` and is the rough-topology limit
of `weierstrassRoughPathTrunc`. -/
theorem weierstrassRoughPath_mem_closureSmoothRoughPathSet_of_lt (d : ℕ) [NeZero d]
    {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1)
    {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ)) (hγ : ∀ i, (γ : ℝ) < α i) :
    have hγ1 : (γ : ℝ) ≤ 1 := (hγ 0).le.trans (hα 0).2.le
    ∃ hmem : weierstrassRoughPath d hb hα hγ0 hγ ∈ closureSmoothRoughPathSet d γ 1,
      Filter.Tendsto (fun N ↦ weierstrassRoughPathTrunc d b α γ hγ1 N)
        Filter.atTop (𝓝 (weierstrassRoughPath d hb hα hγ0 hγ)) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (⟨weierstrassRoughPathTrunc d b α γ hγ1 N,
          weierstrassRoughPathTrunc_mem_closureSmoothRoughPathSet d b α γ hγ1 N⟩ :
            ↥(closureSmoothRoughPathSet d γ 1)))
        Filter.atTop (𝓝 ⟨weierstrassRoughPath d hb hα hγ0 hγ, hmem⟩) := by
  intro hγ1
  obtain ⟨ρ, hρ0, hρ1, C, -, hbound⟩ :=
    exists_norm_weierstrassRoughPath_sub_trunc_le_geom_of_lt d hb hα hγ0 hγ
  exact tendsto_and_mem_closure_of_norm_geom
    (weierstrassRoughPathTrunc_mem_closureSmoothRoughPathSet d b α γ hγ1) hρ0 hρ1 hbound

/-- Full main rough-path existence and geometric-closure theorem: for $d \ge 1$, $b_i \ge 2$,
$1/3 < \alpha_i < 1$, $\alpha_{\min} = \min_i \alpha_i$, and $\varepsilon \in (0, \alpha_{\min})$,
setting $\gamma = \alpha_{\min} - \varepsilon$, $(W, \mathbb{A})$ is a $\gamma$-Hölder rough path
above $W$ lying in the geometric rough-path space $\mathscr{C}_g^{\alpha_{\min} - \varepsilon}$,
and the smooth truncations $\mathbf{W}_N$ converge to $\mathbf{W}$ in the rough topology (both in
the ambient product and in $\mathscr{C}_g^{\alpha_{\min} - \varepsilon}$). -/
theorem weierstrassRoughPath_mem_closureSmoothRoughPathSet (d : ℕ) [NeZero d]
    {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i)
    (hα_low : ∀ i, 1 / 3 < α i) (hα_high : ∀ i, α i < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < Finset.univ.inf' Finset.univ_nonempty α) :
    let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
    let γ : ℝ≥0 := ⟨α_min - ε, (sub_pos.mpr hε).le⟩
    have hγ1 : (γ : ℝ) ≤ 1 := by
      change α_min - ε ≤ 1
      linarith [Finset.inf'_le α (Finset.mem_univ (0 : Fin d)), hα_high 0]
    ∃ (hRP : IsRoughPathAbove d γ 1 (weierstrassVec d b α) (weierstrassIteratedMatrix d b α))
      (hmem : hRP.toRoughPathPair ∈ closureSmoothRoughPathSet d γ 1),
      Filter.Tendsto (fun N ↦ weierstrassRoughPathTrunc d b α γ hγ1 N)
        Filter.atTop (𝓝 hRP.toRoughPathPair) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (⟨weierstrassRoughPathTrunc d b α γ hγ1 N,
          weierstrassRoughPathTrunc_mem_closureSmoothRoughPathSet d b α γ hγ1 N⟩ :
            ↥(closureSmoothRoughPathSet d γ 1)))
        Filter.atTop (𝓝 ⟨hRP.toRoughPathPair, hmem⟩) := by
  intro α_min γ hγ1
  have hα : ∀ i, 0 < α i ∧ α i < 1 := fun i ↦ ⟨by linarith [hα_low i], hα_high i⟩
  have hγ0 : 0 < (γ : ℝ) := sub_pos.mpr hε
  have hγ : ∀ i, (γ : ℝ) < α i := fun i ↦
    (sub_lt_self α_min hε0).trans_le (Finset.inf'_le α (Finset.mem_univ i))
  obtain ⟨hmem, hconv, hconv_sub⟩ :=
    weierstrassRoughPath_mem_closureSmoothRoughPathSet_of_lt d hb hα hγ0 hγ
  exact ⟨isRoughPathAbove_weierstrassVec hb hα hγ0 hγ, hmem, hconv, hconv_sub⟩

/-! ### 3. Simplified main theorem in $(a, b)$ parameters -/

section TruncatedABBundles

variable (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (γ : ℝ≥0) (hγ1 : (γ : ℝ) ≤ 1) (N : ℕ)

/-- Smooth rough-path lift of the $(a, b)$-parameterized truncated Weierstrass path
`weierstrassVecABTrunc` at Hölder exponent $\gamma \le 1$ on $[0, 1]$. -/
noncomputable def weierstrassRoughPathABTrunc :
    TwoParamHolderSpace γ (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * γ) (Set.Icc (0 : ℝ) 1) (Matrix (Fin d) (Fin d) ℝ) :=
  smoothRoughPathLift d γ 1 zero_le_one hγ1 (weierstrassVecABTrunc d a b N)
    ((contDiff_weierstrassVecABTrunc d a b N).of_le (by simp))

theorem weierstrassRoughPathABTrunc_def :
    weierstrassRoughPathABTrunc d a b γ hγ1 N = smoothRoughPathLift d γ 1 zero_le_one hγ1
      (weierstrassVecABTrunc d a b N) ((contDiff_weierstrassVecABTrunc d a b N).of_le (by simp)) :=
  rfl

@[simp, grind =] theorem fst_weierstrassRoughPathABTrunc_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassRoughPathABTrunc d a b γ hγ1 N).1 st =
      weierstrassVecABTrunc d a b N st.2 - weierstrassVecABTrunc d a b N st.1 := by
  rw [weierstrassRoughPathABTrunc_def, fst_smoothRoughPathLift_apply]

@[simp, grind =] theorem snd_weierstrassRoughPathABTrunc_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassRoughPathABTrunc d a b γ hγ1 N).2 st =
      weierstrassIteratedMatrixABTrunc d a b N st := by
  rcases st with ⟨s, t⟩
  rw [weierstrassRoughPathABTrunc_def, snd_smoothRoughPathLift_apply,
    ← weierstrassIteratedMatrixABTrunc_eq_smoothIteratedIntegral]

/-- Every $(a, b)$-truncated Weierstrass rough-path lift lies in `smoothRoughPathSet`. -/
theorem weierstrassRoughPathABTrunc_mem_smoothRoughPathSet :
    weierstrassRoughPathABTrunc d a b γ hγ1 N ∈ smoothRoughPathSet d γ 1 := by
  rw [weierstrassRoughPathABTrunc_def]
  exact smoothRoughPathLift_mem_smoothRoughPathSet d zero_le_one hγ1
    (contDiff_weierstrassVecABTrunc d a b N)

/-- Every $(a, b)$-truncated Weierstrass rough-path lift belongs to `closureSmoothRoughPathSet`. -/
theorem weierstrassRoughPathABTrunc_mem_closureSmoothRoughPathSet :
    weierstrassRoughPathABTrunc d a b γ hγ1 N ∈ closureSmoothRoughPathSet d γ 1 :=
  mem_closureSmoothRoughPathSet_iff.mpr
    (subset_closure (weierstrassRoughPathABTrunc_mem_smoothRoughPathSet d a b γ hγ1 N))

end TruncatedABBundles

/-- Exact $(b, \alpha)$ vs. $(a, b)$ parameter identification for the truncated rough-path lifts
under $\alpha_i = -\log a_i / \log b_i$. -/
theorem weierstrassRoughPathTrunc_neg_log_div_log {d : ℕ} {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i, 0 < a i) (hb : ∀ i, 2 ≤ b i) (γ : ℝ≥0) (hγ1 : (γ : ℝ) ≤ 1) (N : ℕ) :
    weierstrassRoughPathTrunc d b (fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)) γ hγ1 N =
      weierstrassRoughPathABTrunc d a b γ hγ1 N := by
  have hvec : weierstrassVecTrunc d b (fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)) N =
      weierstrassVecABTrunc d a b N := by
    ext t : 1
    exact PiLp.ext fun i ↦ congrFun (weierstrassCosTrunc_neg_log_div_log (ha0 i) (hb i) N) t
  ext st : 2
  · rw [fst_weierstrassRoughPathTrunc_apply, fst_weierstrassRoughPathABTrunc_apply, hvec]
  · rw [snd_weierstrassRoughPathTrunc_apply, snd_weierstrassRoughPathABTrunc_apply,
      weierstrassIteratedMatrixABTrunc_neg_log_div_log ha0 hb N]

/-- Whenever $0 < a_i < 1$, $b_i \ge 2$, $a_i b_i > 1$, and $0 < \gamma < -\log a_i / \log b_i$
for all $i$, `weierstrassIteratedMatrixAB` defines a $\gamma$-Hölder rough path above
`weierstrassVecAB` on $[0, 1]$. -/
theorem isRoughPathAbove_weierstrassVecAB {d : ℕ} {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i : Fin d, 0 < a i) (ha1 : ∀ i : Fin d, a i < 1) (hb : ∀ i : Fin d, 2 ≤ b i)
    (hab : ∀ i : Fin d, 1 < a i * (b i : ℝ)) {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ))
    (hγ : ∀ i : Fin d, (γ : ℝ) < -Real.log (a i) / Real.log (b i : ℝ)) :
    IsRoughPathAbove d γ 1 (weierstrassVecAB d a b) (weierstrassIteratedMatrixAB d a b) := by
  have hparam := weierstrassVec_param_equiv ha0 ha1 hb hab
  rw [← hparam.2.2.1, ← weierstrassIteratedMatrixAB_neg_log_div_log ha0 hb]
  exact isRoughPathAbove_weierstrassVec hb hparam.1 hγ0 hγ

/-- Entrywise existence and convergence of the $(a, b)$-parameterized Weierstrass iterated
integrals: for every dimension $d \in \mathbb{N}$, $0 < a_i < 1$, $b_i \ge 2$, indices
$i, j \in \{1, \dots, d\}$, and times $s, t \in \mathbb{R}$ (in particular $0 \le s \le t \le 1$),
$\int_s^t (W_N^i(r) - W_N^i(s))\,\mathrm{d}W_N^j(r)$ converges as $N \to \infty$ to
`weierstrassIteratedIntegralAB (a i) (b i) (a j) (b j) s t`. -/
theorem tendsto_weierstrassIteratedIntegralABTrunc_coord (d : ℕ) {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i : Fin d, 0 < a i) (ha1 : ∀ i : Fin d, a i < 1) (hb : ∀ i : Fin d, 2 ≤ b i)
    (i j : Fin d) (s t : ℝ) :
    Filter.Tendsto
      (fun N ↦ weierstrassIteratedIntegralABTrunc (a i) (b i) (a j) (b j) N s t)
      Filter.atTop (𝓝 (weierstrassIteratedIntegralAB (a i) (b i) (a j) (b j) s t)) :=
  tendsto_weierstrassIteratedIntegralABTrunc (ha0 i) (ha1 i) (hb i) (ha0 j) (ha1 j) (hb j) s t

/-- Universal rough-exponent form of the $(a, b)$-parameterized geometric rough-path theorem: for
$d \ge 1$, $0 < a_i < 1$, $b_i \ge 2$, $a_i b_i > 1$, and any rough exponent $\gamma > 1/3$
satisfying $\gamma < -\log a_i / \log b_i$ for all $i$, `weierstrassIteratedMatrixAB` defines a
geometric $\gamma$-rough path in `closureSmoothRoughPathSet d γ 1` above `weierstrassVecAB`, with
smooth truncations converging at a geometric rate. -/
theorem weierstrassRoughPathAB_mem_closureSmoothRoughPathSet (d : ℕ) [NeZero d]
    {a : Fin d → ℝ} {b : Fin d → ℕ} (ha0 : ∀ i : Fin d, 0 < a i) (ha1 : ∀ i : Fin d, a i < 1)
    (hb : ∀ i : Fin d, 2 ≤ b i) (hab : ∀ i : Fin d, 1 < a i * (b i : ℝ)) {γ : ℝ≥0}
    (hγ_third : 1 / 3 < (γ : ℝ))
    (hγ : ∀ i : Fin d, (γ : ℝ) < -Real.log (a i) / Real.log (b i : ℝ)) :
    have hγ1 : (γ : ℝ) ≤ 1 :=
      (hγ 0).le.trans ((weierstrassVec_param_equiv ha0 ha1 hb hab).1 0).2.le
    ∃ (hRP : IsRoughPathAbove d γ 1 (weierstrassVecAB d a b) (weierstrassIteratedMatrixAB d a b))
      (hmem : hRP.toRoughPathPair ∈ closureSmoothRoughPathSet d γ 1),
      Filter.Tendsto (fun N ↦ weierstrassRoughPathABTrunc d a b γ hγ1 N)
        Filter.atTop (𝓝 hRP.toRoughPathPair) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (⟨weierstrassRoughPathABTrunc d a b γ hγ1 N,
          weierstrassRoughPathABTrunc_mem_closureSmoothRoughPathSet d a b γ hγ1 N⟩ :
            ↥(closureSmoothRoughPathSet d γ 1)))
        Filter.atTop (𝓝 ⟨hRP.toRoughPathPair, hmem⟩) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
        ‖hRP.toRoughPathPair - weierstrassRoughPathABTrunc d a b γ hγ1 N‖ ≤ C * ρ ^ N := by
  intro hγ1
  have hparam := weierstrassVec_param_equiv ha0 ha1 hb hab
  have hγ0 : 0 < (γ : ℝ) := by linarith
  let hRP := isRoughPathAbove_weierstrassVecAB ha0 ha1 hb hab hγ0 hγ
  have hpair_eq : weierstrassRoughPath d hb hparam.1 hγ0 hγ = hRP.toRoughPathPair := by
    ext st : 2
    · rw [fst_weierstrassRoughPath_apply, IsRoughPathAbove.fst_toRoughPathPair_apply,
        hparam.2.2.1]
    · rw [snd_weierstrassRoughPath_apply, IsRoughPathAbove.snd_toRoughPathPair_apply,
        weierstrassIteratedMatrixAB_neg_log_div_log ha0 hb]
  obtain ⟨ρ, hρ0, hρ1, C, hC, hbound⟩ :=
    exists_norm_weierstrassRoughPath_sub_trunc_le_geom_of_lt d hb hparam.1 hγ0 hγ
  have hboundAB : ∀ N : ℕ,
      ‖hRP.toRoughPathPair - weierstrassRoughPathABTrunc d a b γ hγ1 N‖ ≤ C * ρ ^ N := fun N ↦ by
    rw [← hpair_eq, ← weierstrassRoughPathTrunc_neg_log_div_log ha0 hb γ hγ1 N]
    exact hbound N
  obtain ⟨hmem, hconv, hconv_sub⟩ := tendsto_and_mem_closure_of_norm_geom
    (weierstrassRoughPathABTrunc_mem_closureSmoothRoughPathSet d a b γ hγ1) hρ0 hρ1 hboundAB
  exact ⟨hRP, hmem, hconv, hconv_sub, ρ, hρ0, hρ1, C, hC, hboundAB⟩

/-- Existential $(1/3, 1/2]$ rough-regime form of the $(a, b)$-parameterized geometric rough-path
theorem: when $d \ge 1$, $0 < a_i < 1$, $b_i \ge 2$, $a_i b_i > 1$, and
$-\log a_i / \log b_i > 1/3$ for all $i$, there exists a rough exponent $\gamma \in (1/3, 1/2]$
such that `weierstrassIteratedMatrixAB` defines a geometric $\gamma$-rough path in
`closureSmoothRoughPathSet d γ 1` above `weierstrassVecAB`. -/
theorem exists_rough_regime_weierstrassVecAB (d : ℕ) [NeZero d] {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i : Fin d, 0 < a i) (ha1 : ∀ i : Fin d, a i < 1) (hb : ∀ i : Fin d, 2 ≤ b i)
    (hab : ∀ i : Fin d, 1 < a i * (b i : ℝ))
    (hα_third : ∀ i : Fin d, 1 / 3 < -Real.log (a i) / Real.log (b i : ℝ)) :
    ∃ γ : ℝ≥0, 1 / 3 < (γ : ℝ) ∧ (γ : ℝ) ≤ 1 / 2 ∧
      ∃ hRP : IsRoughPathAbove d γ 1 (weierstrassVecAB d a b) (weierstrassIteratedMatrixAB d a b),
        hRP.toRoughPathPair ∈ closureSmoothRoughPathSet d γ 1 := by
  let α : Fin d → ℝ := fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)
  let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  have hmin_third : 1 / 3 < α_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hα_third i
  let g : ℝ := min (1 / 2) ((1 / 3 + α_min) / 2)
  have hg_third : 1 / 3 < g := lt_min (by norm_num) (by linarith)
  have hg_lt : ∀ i : Fin d, g < α i := fun i ↦
    (min_le_right (1 / 2) ((1 / 3 + α_min) / 2)).trans_lt
      ((show (1 / 3 + α_min) / 2 < α_min by linarith).trans_le
        (Finset.inf'_le α (Finset.mem_univ i)))
  let γ : ℝ≥0 := ⟨g, by linarith⟩
  have hγ_third : 1 / 3 < (γ : ℝ) := hg_third
  obtain ⟨hRP, hmem, -⟩ :=
    weierstrassRoughPathAB_mem_closureSmoothRoughPathSet d ha0 ha1 hb hab hγ_third hg_lt
  exact ⟨γ, hγ_third, min_le_left _ _, hRP, hmem⟩

/-- Combined simplified main theorem in $(a, b)$ parameters: under $d \ge 1$, $0 < a_i < 1$,
$b_i \ge 2$, and $a_i b_i > 1$, the entrywise truncated iterated integrals converge on $[0, 1]$,
and whenever $-\log a_i / \log b_i > 1/3$ for all $i$, `weierstrassIteratedMatrixAB` defines a
geometric rough path in `closureSmoothRoughPathSet` both universally across $\gamma \in (1/3,
\min_i (-\log a_i / \log b_i))$ and existentially at an exponent $\gamma \in (1/3, 1/2]$. -/
theorem weierstrassAB_tendsto_and_geometricRoughPath (d : ℕ) [NeZero d] {a : Fin d → ℝ}
    {b : Fin d → ℕ} (ha0 : ∀ i : Fin d, 0 < a i) (ha1 : ∀ i : Fin d, a i < 1)
    (hb : ∀ i : Fin d, 2 ≤ b i) (hab : ∀ i : Fin d, 1 < a i * (b i : ℝ)) :
    (∀ (i j : Fin d) (s t : Set.Icc (0 : ℝ) 1),
      Filter.Tendsto
        (fun N ↦ weierstrassIteratedIntegralABTrunc (a i) (b i) (a j) (b j) N s t)
        Filter.atTop (𝓝 (weierstrassIteratedIntegralAB (a i) (b i) (a j) (b j) s t))) ∧
    ((∀ i : Fin d, 1 / 3 < -Real.log (a i) / Real.log (b i : ℝ)) →
      (∀ γ : ℝ≥0, 1 / 3 < (γ : ℝ) →
        (∀ i : Fin d, (γ : ℝ) < -Real.log (a i) / Real.log (b i : ℝ)) →
        ∃ hRP : IsRoughPathAbove d γ 1 (weierstrassVecAB d a b) (weierstrassIteratedMatrixAB d a b),
          hRP.toRoughPathPair ∈ closureSmoothRoughPathSet d γ 1) ∧
      (∃ γ : ℝ≥0, 1 / 3 < (γ : ℝ) ∧ (γ : ℝ) ≤ 1 / 2 ∧
        ∃ hRP : IsRoughPathAbove d γ 1 (weierstrassVecAB d a b) (weierstrassIteratedMatrixAB d a b),
          hRP.toRoughPathPair ∈ closureSmoothRoughPathSet d γ 1)) :=
  ⟨fun i j s t ↦ tendsto_weierstrassIteratedIntegralABTrunc_coord d ha0 ha1 hb i j s t,
    fun hα_third ↦ ⟨fun γ hγ_third hγ ↦
      let ⟨hRP, hmem, _⟩ :=
        weierstrassRoughPathAB_mem_closureSmoothRoughPathSet d ha0 ha1 hb hab (γ := γ) hγ_third hγ
      ⟨hRP, hmem⟩,
      exists_rough_regime_weierstrassVecAB d ha0 ha1 hb hab hα_third⟩⟩

/-- Matrix-entry specialization of `not_eq_sup_second_product_bound` on $\mathbb{R}^2$: even for
distinct multiplicatively independent bases $b = (3, 2)$ and $\alpha = (1/2, 1/2)$ satisfying all
hypotheses of Theorem 3.5, the literal product tail bound `\label{eq:sup-second}` fails on the
$(0, 0)$ entry of $\mathbb{A} - \mathbb{A}_N$. -/
theorem not_eq_sup_second_product_bound_matrix :
    let b : Fin 2 → ℕ := ![3, 2]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ε' : ℝ := 1 / 8
    (∀ i, 2 ≤ b i) ∧ (∀ i, 1 / 3 < α i ∧ α i < 1) ∧ 0 < ε' ∧ (∀ i, ε' < α i) ∧
      Irrational (Real.log (b 0 : ℝ) / Real.log (b 1 : ℝ)) ∧
      ¬ ∃ C : ℝ, ∀ (N : ℕ) (i j : Fin 2) (s t : Set.Icc (0 : ℝ) 1), (s : ℝ) ≤ t →
        |weierstrassIteratedMatrix 2 b α (s, t) i j -
            weierstrassIteratedMatrixTrunc 2 b α N (s, t) i j| ≤
          C * ((b i : ℝ) ^ ((-α i + ε') * (N : ℝ)) * (b j : ℝ) ^ ((-α j + ε') * (N : ℝ))) := by
  intro b α ε'
  have hirr : Irrational (Real.log (b 0 : ℝ) / Real.log (b 1 : ℝ)) := by
    have hirr23 := irrational_log_two_div_log_three
    intro hrat
    rcases hrat with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      have h1 : (0 : ℝ) < Real.log (3 : ℝ) / Real.log (2 : ℝ) :=
        div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Rat.cast_zero] at hq
      linarith
    apply hirr23
    refine ⟨q⁻¹, ?_⟩
    rw [Rat.cast_inv, hq]
    simp [b, inv_div]
  refine ⟨fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> constructor <;> norm_num [α],
    by norm_num, fun i ↦ by fin_cases i <;> norm_num [α], hirr, fun ⟨C, hC⟩ ↦ ?_⟩
  let s₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hmul_eq : ∀ N : ℕ,
      (3 : ℝ) ^ ((-(1 / 2 : ℝ) + 1 / 8) * (N : ℝ)) *
          (3 : ℝ) ^ ((-(1 / 2 : ℝ) + 1 / 8) * (N : ℝ)) * ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ N =
        ((3 : ℝ) ^ (-1 / 4 : ℝ)) ^ N := fun N ↦ by
    have hpow : (3 : ℝ) ^ ((-(1 / 2 : ℝ) + 1 / 8) * (N : ℝ)) = ((3 : ℝ) ^ (-3 / 8 : ℝ)) ^ N := by
      rw [show (-(1 / 2 : ℝ) + 1 / 8 : ℝ) * (N : ℝ) = (-3 / 8 : ℝ) * (N : ℝ) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpow, ← mul_pow, ← mul_pow]
    congr 1
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have htwo_le : ∀ N : ℕ, 2 ≤ C * ((3 : ℝ) ^ (-1 / 4 : ℝ)) ^ N := fun N ↦ by
    have hspec := hC N 0 0 s₀ t₀ zero_le_one
    simp only [b, α, ε', weierstrassIteratedMatrix_apply, weierstrassIteratedMatrixTrunc_apply,
      Matrix.cons_val_zero, s₀, t₀] at hspec
    have hbound := (abs_weierstrassIteratedIntegral_sub_trunc_three_half_ge N).trans hspec
    have hpos : 0 < ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ N := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) N
    have hcancel : ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ N * ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ N = 1 := by
      rw [← mul_pow, ← Real.rpow_add (by norm_num)]
      norm_num
    have hleft := mul_le_mul_of_nonneg_right hbound hpos.le
    rw [mul_assoc, hcancel, mul_one, Nat.cast_ofNat] at hleft
    rwa [mul_assoc, hmul_eq N] at hleft
  have hq0 : 0 ≤ (3 : ℝ) ^ (-1 / 4 : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : (3 : ℝ) ^ (-1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have htend0 :
      Filter.Tendsto (fun N : ℕ ↦ C * ((3 : ℝ) ^ (-1 / 4 : ℝ)) ^ N) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds htend0
    (Filter.Eventually.of_forall htwo_le)]

end Papers.arxiv_2304_11646
