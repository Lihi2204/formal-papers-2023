module

public import Papers.arxiv_2304_01797.KKTConvergence

import TauCeti.Analysis.Calculus.Gradient

/-!
# Compiling Euclidean Counterexamples for Source Notes in `SZO-LP`

This module constructs explicit 1D Euclidean optimization problems satisfying every standing
assumption of `SZO-LP` (`IsSzoSmooth`, `IsStrictlyFeasible`, `IsBoundedSublevel`) that disprove
the two unguarded claims in `root.tex`:

1. **Omission of $M_0$ from $M_{\max} = \max_{i \ge 1} M_i$ (`mMaxConstraints M`)**:
   - `exists_erratum1_lemma1_counterexample`: violates the finite-difference gradient error bound
     at $i = 0$ for both $\nu(\epsilon)$ and $\nu^*(x_0, \epsilon)$, even when coordinate segments
     remain inside $\Omega$.
   - `exists_erratum1_prop1_counterexample`: violates the $\frac{1}{8}\sup$ tightening-constant
     lower bound when $\epsilon_0$ fails the doubling test.
   - `exists_erratum1_lemma2_and_thm2_counterexample`: violates both the sufficient decrease bound
     along $\gamma(\epsilon_0)$ and monotone non-increase of $f_0(x_k)$.
2. **Missing coordinate-segment containment in finite-difference gradient error**:
   - `exists_erratum2_lemma1_segment_counterexample`: even with repaired `mMax M₀ M`, when
     $\nu(\epsilon)$ exits $\Omega = [-1, 1]$ from a strictly feasible point $x = 99/100$, the
     finite-difference error at $i = 1$ exceeds both $\frac{\sqrt{d}M_1}{2}\nu(\epsilon)$ and
     $\epsilon$.

## Main declarations

- `Papers.arxiv_2304_01797.exists_erratum1_lemma1_counterexample`,
  `Papers.arxiv_2304_01797.exists_erratum1_prop1_counterexample`,
  `Papers.arxiv_2304_01797.exists_erratum1_lemma2_and_thm2_counterexample`.
- `Papers.arxiv_2304_01797.exists_erratum2_lemma1_segment_counterexample`.

## Source correspondence

Corresponds to Section 2 ($M_{\max} = \max_{i \ge 1} M_i$, line 144), Section 3.1 (Lemma 1),
Section 3.2 (Proposition 1), and Section 4 (Lemma 2, Theorem 2) of `root.tex`
(`arXiv:2304.01797v1`). Documents and disproves the two statement-level discrepancies detailed in
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2304_01797

section R1Helpers

private abbrev R1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def r1Vec (a : ℝ) : R1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

private lemma r1Vec_apply (a : ℝ) (i : Fin 1) : r1Vec a i = a := rfl

private lemma r1_norm_eq (x : R1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma r1_l1Norm_eq (x : R1) : EuclideanSpace.l1Norm x = |x 0| := by
  simp [EuclideanSpace.l1Norm_def]

private lemma r1_inner_eq (x y : R1) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

private lemma r1_coordVec_eq : coordVec (0 : Fin 1) = r1Vec 1 := by
  ext i
  fin_cases i
  simp [coordVec_apply, r1Vec_apply]

private lemma r1_hasGradientAt {φ : ℝ → ℝ} {φ' : ℝ} (x : R1) (hφ : HasDerivAt φ φ' (x 0)) :
    HasGradientAt (fun z : R1 ↦ φ (z 0)) (r1Vec φ') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : HasFDerivAt (fun z : R1 ↦ z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  refine (hφ.comp_hasFDerivAt x hp).congr_fderiv ?_
  ext z
  simp [InnerProductSpace.toDual_apply_apply, r1_inner_eq, r1Vec_apply]

private lemma r1_gradient_eq {φ : ℝ → ℝ} {φ' : ℝ} (x : R1) (hφ : HasDerivAt φ φ' (x 0)) :
    ∇ (fun z : R1 ↦ φ (z 0)) x = r1Vec φ' :=
  (r1_hasGradientAt x hφ).gradient

private lemma r1_contDiff_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun z : R1 ↦ φ (z 0)) :=
  hφ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

private lemma r1_quad_smooth_bdd {a b c B L₀ M₀ L₁ M₁ : ℝ}
    (hc : 0 < c) (hcB : c ≤ B ^ 2) (hB : 0 ≤ B)
    (hL₀_pos : 0 < L₀) (hL₀_lt : |a| + 2 * |b| * B < L₀)
    (hM₀_pos : 0 < M₀) (hM₀_lt : 2 * |b| < M₀)
    (hL₁_pos : 0 < L₁) (hL₁_lt : 2 * B < L₁)
    (hM₁_pos : 0 < M₁) (hM₁_lt : 2 < M₁) :
    let f₀ : R1 → ℝ := fun x ↦ a * x 0 + b * (x 0) ^ 2
    let f : Fin 1 → R1 → ℝ := fun _ x ↦ (x 0) ^ 2 - c
    IsSzoSmooth f₀ f L₀ M₀ (fun _ ↦ L₁) (fun _ ↦ M₁) ∧
    IsBoundedSublevel f₀ f (0 : R1) ∧
    IsStrictlyFeasible f (0 : R1) := by
  intro f₀ f
  have hproj : ContDiff ℝ 1 (fun z : R1 ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf₀_c1 : ContDiff ℝ 1 f₀ :=
    (contDiff_const.mul hproj).add (contDiff_const.mul (hproj.pow 2))
  have hf₁_c1 : ∀ i : Fin 1, ContDiff ℝ 1 (f i) := fun _ ↦
    (hproj.pow 2).sub contDiff_const
  have h0_mem : (0 : R1) ∈ feasibleSet f := fun _ ↦ by
    change ((0 : R1) 0) ^ 2 - c ≤ 0
    simp
    linarith
  have h0_strict : IsStrictlyFeasible f (0 : R1) := fun _ ↦ by
    change ((0 : R1) 0) ^ 2 - c < 0
    simp
    linarith
  let t : ℝ := min (1 / 2) (c / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hc)
  have ht_sq : t ^ 2 < c := by
    rcases le_or_gt 1 c with hc1 | hc1
    · have ht1 : t ≤ 1 / 2 := min_le_left _ _
      have hsq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      linarith
    · have htc : t ≤ c / 2 := min_le_right _ _
      have hsq : t ^ 2 ≤ (c / 2) ^ 2 := by nlinarith
      nlinarith
  let p : R1 := r1Vec t
  have hp_mem : p ∈ feasibleSet f := fun _ ↦ by
    change (p 0) ^ 2 - c ≤ 0
    rw [r1Vec_apply]
    linarith
  have hp_ne : p ≠ (0 : R1) := fun h ↦ by
    have h0 : p 0 = (0 : R1) 0 := congrFun (congrArg WithLp.ofLp h) 0
    rw [r1Vec_apply] at h0
    simp at h0
    linarith
  have hfeas_bound : ∀ x ∈ feasibleSet f, |x 0| ≤ B := fun x hx ↦ by
    have hle : (x 0) ^ 2 - c ≤ 0 := hx 0
    have hsq : (x 0) ^ 2 ≤ B ^ 2 := by linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hB)
  have hgrad_f₀ : ∀ x : R1, ∇ f₀ x = r1Vec (a + 2 * b * x 0) := fun x ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ a * u + b * u ^ 2) (a + 2 * b * x 0) (x 0) := by
      have h1 : HasDerivAt (fun u : ℝ ↦ a * u) (a * 1) (x 0) := (hasDerivAt_id (x 0)).const_mul a
      have h2 : HasDerivAt (fun u : ℝ ↦ b * u ^ 2) (b * (2 * (x 0) ^ (2 - 1))) (x 0) :=
        (hasDerivAt_pow 2 (x 0)).const_mul b
      convert h1.add h2 using 1
      ring
    exact r1_gradient_eq x hd
  have hgrad_f₁ : ∀ x : R1, ∇ (f 0) x = r1Vec (2 * x 0) := fun x ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 - c) (2 * (x 0) ^ (2 - 1)) (x 0) :=
      (hasDerivAt_pow 2 (x 0)).sub_const c
    convert r1_gradient_eq x hd using 2
    ring
  have hlipV₀ : HasLipValueOn f₀ (|a| + 2 * |b| * B) (feasibleSet f) := fun x hx y hy ↦ by
    have hbx := hfeas_bound x hx
    have hby := hfeas_bound y hy
    have hid : f₀ x - f₀ y = (a + b * (x 0 + y 0)) * (x 0 - y 0) := by
      change (a * x 0 + b * (x 0) ^ 2) - (a * y 0 + b * (y 0) ^ 2) = _
      ring
    have hcoef : |a + b * (x 0 + y 0)| ≤ |a| + 2 * |b| * B := by
      calc |a + b * (x 0 + y 0)| ≤ |a| + |b * (x 0 + y 0)| := abs_add_le _ _
        _ = |a| + |b| * |x 0 + y 0| := by rw [abs_mul]
        _ ≤ |a| + |b| * (|x 0| + |y 0|) := by gcongr; exact abs_add_le _ _
        _ ≤ |a| + |b| * (B + B) := by gcongr
        _ = |a| + 2 * |b| * B := by ring
    have hnorm : ‖x - y‖ = |x 0 - y 0| := by
      rw [r1_norm_eq, PiLp.sub_apply]
    rw [hid, abs_mul, hnorm]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hlipG₀ : HasLipGradOn f₀ (2 * |b|) (feasibleSet f) := fun x _ y _ ↦ by
    rw [hgrad_f₀ x, hgrad_f₀ y]
    have hsub : r1Vec (a + 2 * b * x 0) - r1Vec (a + 2 * b * y 0) =
        r1Vec (2 * b * (x 0 - y 0)) := by
      ext i
      simp [r1Vec_apply]
      ring
    rw [hsub, r1_norm_eq, r1Vec_apply, r1_norm_eq, PiLp.sub_apply, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlipV₁ : HasLipValueOn (f 0) (2 * B) (feasibleSet f) := fun x hx y hy ↦ by
    have hbx := hfeas_bound x hx
    have hby := hfeas_bound y hy
    have hid : f 0 x - f 0 y = (x 0 + y 0) * (x 0 - y 0) := by
      change ((x 0) ^ 2 - c) - ((y 0) ^ 2 - c) = _
      ring
    have hcoef : |x 0 + y 0| ≤ 2 * B := by
      calc |x 0 + y 0| ≤ |x 0| + |y 0| := abs_add_le _ _
        _ ≤ B + B := add_le_add hbx hby
        _ = 2 * B := by ring
    have hnorm : ‖x - y‖ = |x 0 - y 0| := by
      rw [r1_norm_eq, PiLp.sub_apply]
    rw [hid, abs_mul, hnorm]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hlipG₁ : HasLipGradOn (f 0) 2 (feasibleSet f) := fun x _ y _ ↦ by
    rw [hgrad_f₁ x, hgrad_f₁ y]
    have hsub : r1Vec (2 * x 0) - r1Vec (2 * y 0) = r1Vec (2 * (x 0 - y 0)) := by
      ext i
      simp [r1Vec_apply]
      ring
    rw [hsub, r1_norm_eq, r1Vec_apply, r1_norm_eq, PiLp.sub_apply, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsmooth : IsSzoSmooth f₀ f L₀ M₀ (fun _ ↦ L₁) (fun _ ↦ M₁) := by
    refine ⟨hf₀_c1, hf₁_c1, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact IsTightLipValueOn.of_hasLipValueOn_lt hL₀_pos hL₀_lt.le hlipV₀ hL₀_lt
        hp_mem h0_mem hp_ne
    · exact IsTightLipGradOn.of_hasLipGradOn_lt hM₀_pos hM₀_lt.le hlipG₀ hM₀_lt
        hp_mem h0_mem hp_ne
    · fin_cases i
      exact IsTightLipValueOn.of_hasLipValueOn_lt hL₁_pos hL₁_lt.le hlipV₁ hL₁_lt
        hp_mem h0_mem hp_ne
    · fin_cases i
      exact IsTightLipGradOn.of_hasLipGradOn_lt hM₁_pos hM₁_lt.le hlipG₁ hM₁_lt
        hp_mem h0_mem hp_ne
  have hbdd : IsBoundedSublevel f₀ f (0 : R1) := by
    refine ⟨f₀ (0 : R1), ⟨h0_mem, le_rfl⟩, ?_⟩
    refine (isBounded_iff_subset_closedBall (0 : R1)).mpr ⟨B, fun x hx ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right, r1_norm_eq]
    exact hfeas_bound x hx.1
  exact ⟨hsmooth, hbdd, h0_strict⟩

end R1Helpers

/-! ### 1. Counterexamples for Constraint-Only `mMaxConstraints` (`Mmax` Omitting `M₀`) -/

section Erratum1

/-- Counterexample showing that defining $M_{\max} = \max_{i \ge 1} M_i$ (`mMaxConstraints M`,
omitting $M_0$) breaks the finite-difference gradient error bound at $i = 0$ for both
$\nu(\epsilon)$ and $\nu^*(x_0, \epsilon)$, even when all coordinate segments stay in $\Omega$. -/
theorem exists_erratum1_lemma1_counterexample :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L₀ M₀ : ℝ) (L M : Fin 1 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (ε : ℝ),
      IsSzoSmooth f₀ f L₀ M₀ L M ∧
      IsStrictlyFeasible f x₀ ∧
      IsBoundedSublevel f₀ f x₀ ∧
      0 < ε ∧
      (∀ j : Fin 1, ∀ t ∈ Icc (0 : ℝ) (nuStep 1 (mMaxConstraints M) ε),
        x₀ + t • coordVec j ∈ feasibleSet f) ∧
      ε < ‖gradError f₀ (nuStep 1 (mMaxConstraints M) ε) x₀‖ ∧
      ε < ‖gradError f₀ (nuStar f (lMax L) (mMaxConstraints M) x₀ ε) x₀‖ := by
  let f₀ : R1 → ℝ := fun x ↦ 1000 * (x 0) ^ 2
  let f : Fin 1 → R1 → ℝ := fun _ x ↦ (x 0) ^ 2 - 1
  let L : Fin 1 → ℝ := fun _ ↦ 3
  let M : Fin 1 → ℝ := fun _ ↦ 3
  have hbase := r1_quad_smooth_bdd (a := 0) (b := 1000) (c := 1) (B := 1)
    (L₀ := 2500) (M₀ := 2500) (L₁ := 3) (M₁ := 3)
    zero_lt_one (by norm_num) zero_le_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsmooth : IsSzoSmooth f₀ f 2500 2500 L M := by simpa [f₀, f, L, M] using hbase.1
  have hbdd : IsBoundedSublevel f₀ f (0 : R1) := by simpa [f₀, f] using hbase.2.1
  have hx₀ : IsStrictlyFeasible f (0 : R1) := hbase.2.2
  have hmmax : mMaxConstraints M = 3 := by simp [mMaxConstraints_def, M]
  have hlmax : lMax L = 3 := by simp [lMax_def, L]
  have hν_step : nuStep 1 (mMaxConstraints M) (1 / 10) = 1 / 15 := by
    rw [nuStep_def, hmmax]
    norm_num
  have hlstar : lStar f (lMax L) (0 : R1) = 1 / 3 := by
    rw [lStar_def, hlmax]
    simp [f]
  have hν_star : nuStar f (lMax L) (mMaxConstraints M) (0 : R1) (1 / 10) = 1 / 15 := by
    rw [nuStar_def, hlstar, hν_step]
    norm_num
  have hgrad0 : ∇ f₀ (0 : R1) = 0 := by
    have hd : HasDerivAt (fun u : ℝ ↦ 1000 * u ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1000 : ℝ)
    have h0 : r1Vec (0 : ℝ) = (0 : R1) := by ext i; rfl
    simpa [h0] using r1_gradient_eq (0 : R1) hd
  have herr_val : ‖gradError f₀ (1 / 15) (0 : R1)‖ = 200 / 3 := by
    have hpt : ((0 : R1) + (1 / 15 : ℝ) • coordVec (0 : Fin 1)) 0 = 1 / 15 := by
      rw [r1_coordVec_eq]
      simp [r1Vec_apply]
    have happrox : gradApprox f₀ (1 / 15) (0 : R1) 0 = 200 / 3 := by
      rw [gradApprox_apply]
      change (1000 * (((0 : R1) + (1 / 15 : ℝ) • coordVec (0 : Fin 1)) 0) ^ 2 -
          1000 * ((0 : R1) 0) ^ 2) / (1 / 15) = 200 / 3
      rw [hpt]
      norm_num
    rw [r1_norm_eq, gradError_def, PiLp.sub_apply, hgrad0, happrox]
    norm_num
  refine ⟨f₀, f, 2500, 2500, L, M, 0, 1 / 10, hsmooth, hx₀, hbdd, by norm_num, ?_, ?_, ?_⟩
  · intro j t ht _
    fin_cases j
    rw [hν_step] at ht
    have hpt : ((0 : R1) + t • coordVec (0 : Fin 1)) 0 = t := by
      rw [r1_coordVec_eq]
      simp [r1Vec_apply]
    change (((0 : R1) + t • coordVec (0 : Fin 1)) 0) ^ 2 - 1 ≤ 0
    rw [hpt]
    nlinarith [ht.1, ht.2]
  · rw [hν_step, herr_val]; norm_num
  · rw [hν_star, herr_val]; norm_num

/-- Counterexample showing that defining $M_{\max} = \max_{i \ge 1} M_i$ (`mMaxConstraints M`)
violates the $\frac{1}{8}\sup$ tightening-constant lower bound when $\epsilon_0$ fails the
doubling test. -/
theorem exists_erratum1_prop1_counterexample :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L₀ M₀ : ℝ) (L M : Fin 1 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (ε₀ : ℝ),
      IsSzoSmooth f₀ f L₀ M₀ L M ∧
      IsStrictlyFeasible f x₀ ∧
      IsBoundedSublevel f₀ f x₀ ∧
      0 < ε₀ ∧
      ¬ HasLPDescent f₀ f (lMax L) (mMaxConstraints M) x₀ (2 * ε₀) ∧
      BddAbove (lpDescentEpsSet f₀ f (lMax L) (mMaxConstraints M) x₀) ∧
      ε₀ < (1 / 8 : ℝ) * sSup (lpDescentEpsSet f₀ f (lMax L) (mMaxConstraints M) x₀) := by
  let f₀ : R1 → ℝ := fun x ↦ (-1 : ℝ) * x 0 + 1000 * (x 0) ^ 2
  let f : Fin 1 → R1 → ℝ := fun _ x ↦ (x 0) ^ 2 - 10
  let L : Fin 1 → ℝ := fun _ ↦ 8
  let M : Fin 1 → ℝ := fun _ ↦ 4
  have hbase := r1_quad_smooth_bdd (a := -1) (b := 1000) (c := 10) (B := 7 / 2)
    (L₀ := 9000) (M₀ := 2500) (L₁ := 8) (M₁ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsmooth : IsSzoSmooth f₀ f 9000 2500 L M := hbase.1
  have hbdd : IsBoundedSublevel f₀ f (0 : R1) := hbase.2.1
  have hx₀ : IsStrictlyFeasible f (0 : R1) := hbase.2.2
  have hmmax : mMaxConstraints M = 4 := by simp [mMaxConstraints_def, M]
  have hlmax : lMax L = 8 := by simp [lMax_def, L]
  have hlstar : lStar f (lMax L) (0 : R1) = 5 / 4 := by
    rw [lStar_def, hlmax]
    simp [f]
    norm_num
  have hga : ∀ {ν : ℝ}, ν ≠ 0 → gradApprox f₀ ν (0 : R1) 0 = -1 + 1000 * ν := fun {ν} hν ↦ by
    have hpt : ((0 : R1) + ν • coordVec (0 : Fin 1)) 0 = ν := by
      rw [r1_coordVec_eq]; simp [r1Vec_apply]
    rw [gradApprox_apply]
    change ((-1 : ℝ) * (((0 : R1) + ν • coordVec (0 : Fin 1)) 0) +
        1000 * (((0 : R1) + ν • coordVec (0 : Fin 1)) 0) ^ 2 -
        ((-1 : ℝ) * ((0 : R1) 0) + 1000 * ((0 : R1) 0) ^ 2)) / ν = -1 + 1000 * ν
    rw [hpt]
    simp only [PiLp.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sub_zero]
    field_simp [hν]
  have hnot_double : ¬ HasLPDescent f₀ f (lMax L) (mMaxConstraints M) (0 : R1)
      (2 * (1 / 1000)) := by
    rw [hasLPDescent_iff]
    rintro ⟨s, _, hs_desc⟩
    have hν2 : nuStar f (lMax L) (mMaxConstraints M) (0 : R1) (2 * (1 / 1000)) = 1 / 1000 := by
      rw [nuStar_def, hlstar, nuStep_def, hmmax]
      norm_num
    rw [hν2, r1_inner_eq, hga (by norm_num)] at hs_desc
    linarith
  have hbdd_set : BddAbove (lpDescentEpsSet f₀ f (lMax L) (mMaxConstraints M) (0 : R1)) := by
    refine ⟨1249 / 2, fun ε hε ↦ ?_⟩
    rw [mem_lpDescentEpsSet_iff, hasLPDescent_iff] at hε
    obtain ⟨hε_pos, s, hs_mem, hs_desc⟩ := hε
    set ν := nuStar f (lMax L) (mMaxConstraints M) (0 : R1) ε
    have hν_pos : 0 < ν := by
      have hm_pos : 0 < mMaxConstraints M := by rw [hmmax]; norm_num
      have hl_pos : 0 < lMax L := by rw [hlmax]; norm_num
      exact nuStar_pos hl_pos hm_pos hε_pos hx₀
    have hν_le : ν ≤ 5 / 4 := by
      rw [← hlstar]
      exact nuStar_le_lStar (by rw [hlmax]; norm_num) (mMaxConstraints M) hx₀ ε
    have hs_abs : |s 0| ≤ 1 := by
      rw [← r1_l1Norm_eq]
      exact (mem_lpFeasibleSet_iff.mp hs_mem).1
    have hg_le : |gradApprox f₀ ν (0 : R1) 0| ≤ 1249 := by
      rw [hga hν_pos.ne']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [r1_inner_eq] at hs_desc
    have hprod_ge : -1249 ≤ gradApprox f₀ ν (0 : R1) 0 * s 0 := by
      have h1 : |gradApprox f₀ ν (0 : R1) 0 * s 0| ≤ 1249 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (s 0), abs_nonneg (gradApprox f₀ ν (0 : R1) 0)]
      have hneg := (neg_le_abs (gradApprox f₀ ν (0 : R1) 0 * s 0)).trans h1
      linarith
    linarith
  have h1_mem : (1 : ℝ) ∈ lpDescentEpsSet f₀ f (lMax L) (mMaxConstraints M) (0 : R1) := by
    rw [mem_lpDescentEpsSet_iff, hasLPDescent_iff]
    refine ⟨zero_lt_one, r1Vec (-1), ?_, ?_⟩
    · refine ⟨by rw [r1_l1Norm_eq, r1Vec_apply]; norm_num, fun i hi ↦ ?_⟩
      exfalso
      rw [mem_nearActiveSet_iff] at hi
      change -2 * 1 ≤ ((0 : R1) 0) ^ 2 - 10 at hi
      simp at hi
      norm_num at hi
    · have hν1 : nuStar f (lMax L) (mMaxConstraints M) (0 : R1) 1 = 1 / 2 := by
        rw [nuStar_def, hlstar, nuStep_def, hmmax]
        norm_num
      rw [hν1, r1_inner_eq, hga (by norm_num), r1Vec_apply]
      norm_num
  have hsup_ge : 1 ≤ sSup (lpDescentEpsSet f₀ f (lMax L) (mMaxConstraints M) (0 : R1)) :=
    le_csSup hbdd_set h1_mem
  refine ⟨f₀, f, 9000, 2500, L, M, 0, 1 / 1000, hsmooth, hx₀, hbdd, by norm_num,
    hnot_double, hbdd_set, ?_⟩
  linarith

/-- Counterexample showing that defining $M_{\max} = \max_{i \ge 1} M_i$ (`mMaxConstraints M`)
violates both sufficient decrease along $\gamma(\epsilon_0)$ and monotone non-increase of
$f_0(x_k)$. -/
theorem exists_erratum1_lemma2_and_thm2_counterexample :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L₀ M₀ : ℝ) (L M : Fin 1 → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (ε₀ : ℝ) (s : EuclideanSpace ℝ (Fin 1)),
      IsSzoSmooth f₀ f L₀ M₀ L M ∧
      IsStrictlyFeasible f x₀ ∧
      IsBoundedSublevel f₀ f x₀ ∧
      0 < ε₀ ∧
      lpSolve f₀ f (lMax L) (mMaxConstraints M) x₀ ε₀ = some s ∧
      s ∈ lpFeasibleSet f (lMax L) (mMaxConstraints M) x₀ ε₀ ∧
      ⟪gradApprox f₀ (nuStar f (lMax L) (mMaxConstraints M) x₀ ε₀) x₀, s⟫_ℝ ≤ -2 * ε₀ ∧
      -(ε₀ ^ 2) / (8 * (mMaxConstraints M + lMax L)) <
        f₀ (x₀ + stepGamma (lMax L) (mMaxConstraints M) ε₀ • s) - f₀ x₀ ∧
      f₀ (iterPoint f₀ f (lMax L) (mMaxConstraints M) M 0 x₀ ε₀ 0) <
        f₀ (iterPoint f₀ f (lMax L) (mMaxConstraints M) M 0 x₀ ε₀ 1) := by
  let f₀ : R1 → ℝ := fun x ↦ 1000 * (x 0) ^ 2
  let f : Fin 1 → R1 → ℝ := fun _ x ↦ (x 0) ^ 2 - 3 / 10
  let L : Fin 1 → ℝ := fun _ ↦ 3
  let M : Fin 1 → ℝ := fun _ ↦ 3
  have hbase := r1_quad_smooth_bdd (a := 0) (b := 1000) (c := 3 / 10) (B := 1)
    (L₀ := 2500) (M₀ := 2500) (L₁ := 3) (M₁ := 3)
    (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsmooth : IsSzoSmooth f₀ f 2500 2500 L M := by simpa [f₀, f, L, M] using hbase.1
  have hbdd : IsBoundedSublevel f₀ f (0 : R1) := by simpa [f₀, f] using hbase.2.1
  have hx₀ : IsStrictlyFeasible f (0 : R1) := hbase.2.2
  have hmmax : mMaxConstraints M = 3 := by simp [mMaxConstraints_def, M]
  have hlmax : lMax L = 3 := by simp [lMax_def, L]
  have hlstar : lStar f (lMax L) (0 : R1) = 1 / 10 := by
    rw [lStar_def, hlmax]
    simp [f]
    norm_num
  have hν_e : nuStar f (lMax L) (mMaxConstraints M) (0 : R1) (1 / 10) = 1 / 15 := by
    rw [nuStar_def, hlstar, nuStep_def, hmmax]
    norm_num
  have hν_2e : nuStar f (lMax L) (mMaxConstraints M) (0 : R1) (2 * (1 / 10)) = 1 / 10 := by
    rw [nuStar_def, hlstar, nuStep_def, hmmax]
    norm_num
  have hga₀ : gradApprox f₀ (1 / 15) (0 : R1) 0 = 200 / 3 := by
    have hpt : ((0 : R1) + (1 / 15 : ℝ) • coordVec (0 : Fin 1)) 0 = 1 / 15 := by
      rw [r1_coordVec_eq]; simp [r1Vec_apply]
    rw [gradApprox_apply]
    change (1000 * (((0 : R1) + (1 / 15 : ℝ) • coordVec (0 : Fin 1)) 0) ^ 2 -
        1000 * ((0 : R1) 0) ^ 2) / (1 / 15) = 200 / 3
    rw [hpt]
    norm_num
  have hga₁ : gradApprox (f 0) (1 / 10) (0 : R1) 0 = 1 / 10 := by
    have hpt : ((0 : R1) + (1 / 10 : ℝ) • coordVec (0 : Fin 1)) 0 = 1 / 10 := by
      rw [r1_coordVec_eq]; simp [r1Vec_apply]
    rw [gradApprox_apply]
    change (((((0 : R1) + (1 / 10 : ℝ) • coordVec (0 : Fin 1)) 0) ^ 2 - 3 / 10) -
        (((0 : R1) 0) ^ 2 - 3 / 10)) / (1 / 10) = 1 / 10
    rw [hpt]
    norm_num
  have hnot4 : ¬ HasLPDescent f₀ f (lMax L) (mMaxConstraints M) (0 : R1) (2 * (1 / 10)) := by
    rw [hasLPDescent_iff]
    rintro ⟨s, hs_mem, _⟩
    have hs_abs : |s 0| ≤ 1 := by
      rw [← r1_l1Norm_eq]
      exact hs_mem.1
    have hi : (0 : Fin 1) ∈ nearActiveSet f (0 : R1) (2 * (1 / 10)) := by
      rw [mem_nearActiveSet_iff]
      change -2 * (2 * (1 / 10)) ≤ ((0 : R1) 0) ^ 2 - 3 / 10
      simp
      norm_num
    have hcon := hs_mem.2 0 hi
    rw [hν_2e, r1_inner_eq, hga₁] at hcon
    linarith [(abs_le.mp hs_abs).1]
  have hs_mem : r1Vec (-1) ∈ lpFeasibleSet f (lMax L) (mMaxConstraints M) (0 : R1) (1 / 10) := by
    refine ⟨by rw [r1_l1Norm_eq, r1Vec_apply]; norm_num, fun i hi ↦ ?_⟩
    exfalso
    rw [mem_nearActiveSet_iff] at hi
    change -2 * (1 / 10) ≤ ((0 : R1) 0) ^ 2 - 3 / 10 at hi
    simp at hi
    norm_num at hi
  obtain ⟨sOpt, hsOpt, hsOpt_is⟩ := exists_lpSolve_eq_some (f₀ := f₀) ⟨r1Vec (-1), hs_mem⟩
  have hsOpt_eq : sOpt = r1Vec (-1) := by
    have hmin := hsOpt_is.2 hs_mem
    have hs_abs : |sOpt 0| ≤ 1 := by
      rw [← r1_l1Norm_eq]
      exact hsOpt_is.1.1
    change ⟪gradApprox f₀ (nuStar f (lMax L) (mMaxConstraints M) (0 : R1) (1 / 10)) (0 : R1),
        sOpt⟫_ℝ ≤ ⟪gradApprox f₀ (nuStar f (lMax L) (mMaxConstraints M) (0 : R1) (1 / 10)) (0 : R1),
        r1Vec (-1)⟫_ℝ at hmin
    rw [hν_e, r1_inner_eq, r1_inner_eq, hga₀, r1Vec_apply] at hmin
    have hs0 : sOpt 0 = -1 := by linarith [(abs_le.mp hs_abs).1]
    ext i
    fin_cases i
    simpa [r1Vec_apply] using hs0
  subst hsOpt_eq
  have hs_desc :
      ⟪gradApprox f₀ (nuStar f (lMax L) (mMaxConstraints M) (0 : R1) (1 / 10)) (0 : R1),
        r1Vec (-1)⟫_ℝ ≤ -2 * (1 / 10) := by
    rw [hν_e, r1_inner_eq, hga₀, r1Vec_apply]
    norm_num
  have h2 : HasLPDescent f₀ f (lMax L) (mMaxConstraints M) (0 : R1) (1 / 10) :=
    ⟨r1Vec (-1), hs_mem, hs_desc⟩
  obtain ⟨sStep, hsStep_eq, _, _, _, _, _, hstep_ge⟩ :=
    szoLPStep_of_move f₀ f (lMax L) (mMaxConstraints M) M 0 0 hnot4 h2
  have hsStep_neg : sStep = r1Vec (-1) := Option.some.inj (hsStep_eq.symm.trans hsOpt)
  have hiter1 :
      iterPoint f₀ f (lMax L) (mMaxConstraints M) M 0 (0 : R1) (1 / 10) 1 =
        (0 : R1) + stepGamma (lMax L) (mMaxConstraints M) (1 / 10) • r1Vec (-1) := by
    rw [iterPoint_succ, iterPoint_zero, iterEps_zero, hstep_ge (Nat.zero_le 0), hsStep_neg]
  have hγ : stepGamma (lMax L) (mMaxConstraints M) (1 / 10) = 1 / 240 := by
    rw [stepGamma_def, hlmax, hmmax]
    norm_num
  have hf_step :
      f₀ ((0 : R1) + stepGamma (lMax L) (mMaxConstraints M) (1 / 10) • r1Vec (-1)) =
        1000 * (-1 / 240 : ℝ) ^ 2 := by
    have hpt : ((0 : R1) + (1 / 240 : ℝ) • r1Vec (-1)) 0 = -1 / 240 := by
      simp [r1Vec_apply]
      norm_num
    rw [hγ]
    change 1000 * (((0 : R1) + (1 / 240 : ℝ) • r1Vec (-1)) 0) ^ 2 = _
    rw [hpt]
  have hf₀_0 : f₀ (0 : R1) = 0 := by
    change 1000 * ((0 : R1) 0) ^ 2 = 0
    simp
  refine ⟨f₀, f, 2500, 2500, L, M, 0, 1 / 10, r1Vec (-1), hsmooth, hx₀, hbdd, by norm_num,
    hsOpt, hs_mem, hs_desc, ?_, ?_⟩
  · rw [hf_step, hf₀_0, hlmax, hmmax]
    norm_num
  · rw [iterPoint_zero, hiter1, hf_step, hf₀_0]
    norm_num

end Erratum1

/-! ### 2. Counterexample for Missing Coordinate-Segment Containment -/

section Erratum2

/-- Counterexample showing that without coordinate-segment containment in `feasibleSet`, even
with repaired `mMax M₀ M`, taking $\nu = \nu(1) = 2/3$ from a strictly feasible point $x \in \Omega$
can exit $\Omega = [-1, 1]$ and violate both inequalities
`‖gradError (f 0) (nuStep 1 (mMax M₀ M) ε) x‖ ≤ Real.sqrt 1 * M 0 / 2 * nuStep 1 (mMax M₀ M) ε`
and `‖gradError (f 0) (nuStep 1 (mMax M₀ M) ε) x‖ ≤ ε`. -/
theorem exists_erratum2_lemma1_segment_counterexample :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L₀ M₀ : ℝ) (L M : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ε : ℝ),
      IsSzoSmooth f₀ f L₀ M₀ L M ∧
      IsStrictlyFeasible f x ∧
      IsBoundedSublevel f₀ f x ∧
      0 < ε ∧
      Real.sqrt 1 * M 0 / 2 * nuStep 1 (mMax M₀ M) ε <
        ‖gradError (f 0) (nuStep 1 (mMax M₀ M) ε) x‖ ∧
      ε < ‖gradError (f 0) (nuStep 1 (mMax M₀ M) ε) x‖ := by
  let ψ : ℝ → ℝ := fun u ↦ u ^ 2 - 1 + 1000 * (max (|u| - 1) 0) ^ 2
  let f₀ : R1 → ℝ := fun x ↦ x 0
  let f : Fin 1 → R1 → ℝ := fun _ x ↦ ψ (x 0)
  let L : Fin 1 → ℝ := fun _ ↦ 3
  let M : Fin 1 → ℝ := fun _ ↦ 3
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (2 * u + 2000 * Real.softThreshold 1 u) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 - 1) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun v : ℝ ↦ 1000 * (max (|v| - 1) 0) ^ 2)
        (1000 * (2 * Real.softThreshold 1 u)) u :=
      (Real.hasDerivAt_sq_max_abs_sub zero_lt_one u).const_mul 1000
    convert h1.add h2 using 1
    ring
  have hψ_c1 : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hψ_deriv u).differentiableAt, ?_⟩
    have hder : deriv ψ = fun u : ℝ ↦ 2 * u + 2000 * Real.softThreshold 1 u :=
      funext fun u ↦ (hψ_deriv u).deriv
    rw [hder]
    fun_prop
  have hf₀_c1 : ContDiff ℝ 1 f₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf₁_c1 : ∀ i : Fin 1, ContDiff ℝ 1 (f i) := fun _ ↦ r1_contDiff_one hψ_c1
  have hfeas_bound : ∀ y ∈ feasibleSet f, |y 0| ≤ 1 := fun y hy ↦ by
    have hle : ψ (y 0) ≤ 0 := hy 0
    have hnonneg : 0 ≤ 1000 * (max (|y 0| - 1) 0) ^ 2 := by positivity
    have hsq : (y 0) ^ 2 ≤ 1 ^ 2 := by
      dsimp only [ψ] at hle
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
  have hf₁_on_feas : ∀ y ∈ feasibleSet f, f 0 y = (y 0) ^ 2 - 1 := fun y hy ↦ by
    have hbd := hfeas_bound y hy
    change (y 0) ^ 2 - 1 + 1000 * (max (|y 0| - 1) 0) ^ 2 = (y 0) ^ 2 - 1
    rw [max_eq_right (by linarith)]
    ring
  have hgrad₀ : ∀ y : R1, ∇ f₀ y = r1Vec 1 := fun y ↦
    r1_gradient_eq y (by simpa using hasDerivAt_id (y 0))
  have hgrad₁_on_feas : ∀ y ∈ feasibleSet f, ∇ (f 0) y = r1Vec (2 * y 0) := fun y hy ↦ by
    have hbd := hfeas_bound y hy
    have hst : Real.softThreshold 1 (y 0) = 0 := Real.softThreshold_of_abs_le hbd
    have heq := r1_gradient_eq y (hψ_deriv (y 0))
    simpa [f, hst] using heq
  let x : R1 := r1Vec (99 / 100)
  have hx_strict : IsStrictlyFeasible f x := fun _ ↦ by
    change (99 / 100 : ℝ) ^ 2 - 1 + 1000 * (max (|(99 / 100 : ℝ)| - 1) 0) ^ 2 < 0
    rw [abs_of_nonneg (by norm_num), max_eq_right (by norm_num)]
    norm_num
  have h0_mem : (0 : R1) ∈ feasibleSet f := fun _ ↦ by
    change ((0 : R1) 0) ^ 2 - 1 + 1000 * (max (|(0 : R1) 0| - 1) 0) ^ 2 ≤ 0
    simp
  have hx_ne_zero : x ≠ (0 : R1) := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [x, r1Vec_apply] at h0
  have hx_mem := hx_strict.mem_feasibleSet
  have hlipV₀ : HasLipValueOn f₀ 1 (feasibleSet f) := fun y _ z _ ↦ by
    change |y 0 - z 0| ≤ 1 * ‖y - z‖
    rw [one_mul, r1_norm_eq, PiLp.sub_apply]
  have hlipG₀ : HasLipGradOn f₀ 0 (feasibleSet f) := fun y _ z _ ↦ by
    rw [hgrad₀ y, hgrad₀ z, sub_self, norm_zero, zero_mul]
  have hlipV₁ : HasLipValueOn (f 0) 2 (feasibleSet f) := fun y hy z hz ↦ by
    have hy1 := hfeas_bound y hy
    have hz1 := hfeas_bound z hz
    rw [hf₁_on_feas y hy, hf₁_on_feas z hz]
    have hid : ((y 0) ^ 2 - 1) - ((z 0) ^ 2 - 1) = (y 0 + z 0) * (y 0 - z 0) := by ring
    have hcoef : |y 0 + z 0| ≤ 2 := by
      calc |y 0 + z 0| ≤ |y 0| + |z 0| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add hy1 hz1
        _ = 2 := by ring
    rw [hid, abs_mul, r1_norm_eq, PiLp.sub_apply]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hlipG₁ : HasLipGradOn (f 0) 2 (feasibleSet f) := fun y hy z hz ↦ by
    rw [hgrad₁_on_feas y hy, hgrad₁_on_feas z hz]
    have hsub : r1Vec (2 * y 0) - r1Vec (2 * z 0) = r1Vec (2 * (y 0 - z 0)) := by
      ext i
      simp [r1Vec_apply]
      ring
    rw [hsub, r1_norm_eq, r1Vec_apply, r1_norm_eq, PiLp.sub_apply, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsmooth : IsSzoSmooth f₀ f 2 1 L M := by
    refine ⟨hf₀_c1, hf₁_c1, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact IsTightLipValueOn.of_hasLipValueOn_lt (by norm_num) (by norm_num) hlipV₀ (by norm_num)
        hx_mem h0_mem hx_ne_zero
    · exact IsTightLipGradOn.of_hasLipGradOn_lt (by norm_num) (by norm_num) hlipG₀ (by norm_num)
        hx_mem h0_mem hx_ne_zero
    · fin_cases i
      exact IsTightLipValueOn.of_hasLipValueOn_lt (by norm_num) (by norm_num) hlipV₁ (by norm_num)
        hx_mem h0_mem hx_ne_zero
    · fin_cases i
      exact IsTightLipGradOn.of_hasLipGradOn_lt (by norm_num) (by norm_num) hlipG₁ (by norm_num)
        hx_mem h0_mem hx_ne_zero
  have hbdd : IsBoundedSublevel f₀ f x := by
    refine ⟨f₀ x, ⟨hx_mem, le_rfl⟩, ?_⟩
    refine (isBounded_iff_subset_closedBall (0 : R1)).mpr ⟨1, fun y hy ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right, r1_norm_eq]
    exact hfeas_bound y hy.1
  have hmmax : mMax (1 : ℝ) M = 3 := by
    rw [mMax_def]
    simp [M]
  have hν : nuStep 1 (mMax (1 : ℝ) M) 1 = 2 / 3 := by
    rw [nuStep_def, hmmax]
    norm_num
  have herr_gt : 1 < ‖gradError (f 0) (nuStep 1 (mMax (1 : ℝ) M) 1) x‖ := by
    have hpt : (x + (2 / 3 : ℝ) • coordVec (0 : Fin 1)) 0 = 497 / 300 := by
      rw [r1_coordVec_eq]
      simp [x, r1Vec_apply]
      norm_num
    have hfx : f 0 x = (99 / 100 : ℝ) ^ 2 - 1 := hf₁_on_feas x hx_mem
    have hf_step : f 0 (x + (2 / 3 : ℝ) • coordVec (0 : Fin 1)) =
        (497 / 300 : ℝ) ^ 2 - 1 + 1000 * (197 / 300 : ℝ) ^ 2 := by
      change ψ ((x + (2 / 3 : ℝ) • coordVec (0 : Fin 1)) 0) = _
      rw [hpt]
      dsimp only [ψ]
      rw [abs_of_nonneg (by norm_num), max_eq_left (by norm_num)]
      norm_num
    have hgrad_x : ∇ (f 0) x 0 = 99 / 50 := by
      rw [hgrad₁_on_feas x hx_mem, r1Vec_apply]
      simp [x, r1Vec_apply]
      norm_num
    rw [hν, r1_norm_eq, gradError_def, PiLp.sub_apply, gradApprox_apply, hfx, hf_step, hgrad_x]
    have hpos : (1 : ℝ) < ((497 / 300 : ℝ) ^ 2 - 1 + 1000 * (197 / 300 : ℝ) ^ 2 -
        ((99 / 100 : ℝ) ^ 2 - 1)) / (2 / 3) - 99 / 50 := by norm_num
    exact hpos.trans_le (le_abs_self _)
  refine ⟨f₀, f, 2, 1, L, M, x, 1, hsmooth, hx_strict, hbdd, zero_lt_one, ?_, herr_gt⟩
  have hlhs : Real.sqrt 1 * M 0 / 2 * nuStep 1 (mMax (1 : ℝ) M) 1 = 1 := by
    rw [hν]
    simp [M]
  linarith

end Erratum2

end Papers.arxiv_2304_01797
