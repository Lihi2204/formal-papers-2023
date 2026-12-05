module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimosthenis Drivaliaris, Nikos Yannakakis,
   "A geometric characterization of range-kernel complementarity", arXiv:2301.08471 (v1),
   https://arxiv.org/abs/2301.08471v1, DOI: https://doi.org/10.1016/j.laa.2023.03.014.. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08471.Iterates

/-!
# Infinite-Dimensional and Orthoprojection Iterate Witnesses (`arXiv:2301.08471`, Section 3)

Concrete infinite-dimensional `lp (fun _ : ℕ ↦ ℂ) 2` primitive contraction witness and
nilpotent three-orthoprojection witness from Section 3 (`Corollary ` and
`Remark (b)`) of Dimosthenis Drivaliaris and Nikos Yannakakis, *A geometric characterization of
range-kernel complementarity* (`main.tex`), proved under standard
Lean axioms:

1. **Infinite-dimensional primitive contraction witness**
   (`Papers.arxiv_2301_08471.lpTwoNat_primitiveContraction_witness`): on `lp (fun _ : ℕ ↦ ℂ) 2`,
   `T = diag(even ↦ 1, odd ↦ 1/2)` is a non-trivial, non-identity primitive contraction with
   `‖T‖ = 1`, closed range `R(1 - T)`, strong iterate convergence `(T ^ n) x → P_{N(1 - T)} x`,
   and `generalizedAmplitude (1 - T) s ≤ π / 2 < π`, `kreinAmplitude (1 - T) s ≤ π / 2 < π`.
2. **Nilpotent product of three orthogonal projections**:
`Papers.arxiv_2301_08471.exists_prod_three_orthoprojections_nilpotent_generalizedAmplitude_eq_pi`
   shows that on `EuclideanSpace ℂ (Fin 2)`, `T = P₁ * P₂ * P₃` is nonzero and nilpotent
   (`T ^ 2 = 0`) with `generalizedAmplitude T s = π` and
   `generalizedAmplitude (1 - T) s ≤ π / 2 < π`.
-/

public section

namespace Papers.arxiv_2301_08471

open Filter Metric Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

section InfiniteDimAndOrthoprojectionWitnesses

private noncomputable def lpTwoDiag (w : ℕ → ℂ) (C : ℝ) (hw : ∀ n : ℕ, ‖w n‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2)
    (⟨w, memℓp_infty ⟨C, Set.forall_mem_range.mpr hw⟩⟩ : lp (fun _ : ℕ ↦ ℂ) ∞)

private lemma lpTwoDiag_apply (w : ℕ → ℂ) (C : ℝ) (hw : ∀ n : ℕ, ‖w n‖ ≤ C)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : lpTwoDiag w C hw x n = w n * x n :=
  lp.diagonalCLM_apply _ x n

/-- Infinite-dimensional diagonal primitive contraction `T = diag(even ↦ 1, odd ↦ 1/2)` on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def lpTwoNatPrimitiveContraction :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) (⟨fun n : ℕ ↦ if n % 2 = 0 then (1 : ℂ) else (1 / 2 : ℂ),
    memℓp_infty ⟨1, Set.forall_mem_range.mpr fun n ↦ by split_ifs <;> norm_num⟩⟩ :
    lp (fun _ : ℕ ↦ ℂ) ∞)

/-- Coordinate evaluation formula for `lpTwoNatPrimitiveContraction`. -/
@[simp, grind =] theorem lpTwoNatPrimitiveContraction_apply
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpTwoNatPrimitiveContraction x n = (if n % 2 = 0 then (1 : ℂ) else (1 / 2 : ℂ)) * x n :=
  lp.diagonalCLM_apply _ x n

/-- `lpTwoNatPrimitiveContraction` is a primitive contraction (`‖T‖ = 1` and
`spectrum ℂ T ⊆ {1} ∪ B(0, 1)`) on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isPrimitiveContraction_lpTwoNatPrimitiveContraction :
    IsPrimitiveContraction lpTwoNatPrimitiveContraction := by
  let w : ℕ → ℂ := fun n ↦ if n % 2 = 0 then 1 else (1 / 2 : ℂ)
  have hT_le : ‖lpTwoNatPrimitiveContraction‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hy_rpow : ‖lpTwoNatPrimitiveContraction x‖ ^ (2 : ENNReal).toReal =
        ∑' n : ℕ, ‖lpTwoNatPrimitiveContraction x n‖ ^ (2 : ENNReal).toReal :=
      lp.norm_rpow_eq_tsum hp2 _
    have hx_rpow : ‖x‖ ^ (2 : ENNReal).toReal = ∑' n : ℕ, ‖x n‖ ^ (2 : ENNReal).toReal :=
      lp.norm_rpow_eq_tsum hp2 x
    have hsumm_y :
        Summable fun n : ℕ ↦ ‖lpTwoNatPrimitiveContraction x n‖ ^ (2 : ENNReal).toReal :=
      (lpTwoNatPrimitiveContraction x).prop.summable hp2
    have hsumm_x : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ENNReal).toReal := x.prop.summable hp2
    have hle_rpow :
        ‖lpTwoNatPrimitiveContraction x‖ ^ (2 : ENNReal).toReal ≤ ‖x‖ ^ (2 : ENNReal).toReal := by
      rw [hy_rpow, hx_rpow]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsumm_y hsumm_x
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp2.le
      rw [lpTwoNatPrimitiveContraction_apply, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg (x n)) ?_
      split_ifs <;> norm_num
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg x) hp2).mp hle_rpow
  have hspec :
      spectrum ℂ lpTwoNatPrimitiveContraction ⊆ insert (1 : ℂ) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [spectrum.mem_iff] at hz
    by_contra hnot
    simp only [Set.mem_insert_iff, Metric.mem_ball, dist_zero_right, not_or, not_lt] at hnot
    obtain ⟨hz1, hz_ge⟩ := hnot
    have hz_sub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hz_sub_half : z - (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have heq : z = (1 / 2 : ℂ) := sub_eq_zero.mp h0
      rw [heq] at hz_ge
      norm_num at hz_ge
    let v : ℕ → ℂ := fun n ↦ if n % 2 = 0 then (z - 1)⁻¹ else (z - (1 / 2 : ℂ))⁻¹
    let C : ℝ := max ‖(z - 1)⁻¹‖ ‖(z - (1 / 2 : ℂ))⁻¹‖
    have hv_le : ∀ n : ℕ, ‖v n‖ ≤ C := fun n ↦ by
      dsimp [v]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    let R := lpTwoDiag v C hv_le
    have hR_apply : ∀ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ), R x n = v n * x n :=
      lpTwoDiag_apply v C hv_le
    have hzw : ∀ n : ℕ, (z - w n) * v n = 1 := fun n ↦ by
      dsimp [w, v]
      split_ifs
      · exact mul_inv_cancel₀ hz_sub1
      · exact mul_inv_cancel₀ hz_sub_half
    have hunit :
        IsUnit (algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) z -
          lpTwoNatPrimitiveContraction) := by
      refine ⟨⟨algebraMap ℂ _ z - lpTwoNatPrimitiveContraction, R, ?_, ?_⟩, rfl⟩
      · ext x n
        change z * R x n - lpTwoNatPrimitiveContraction (R x) n = x n
        rw [lpTwoNatPrimitiveContraction_apply, hR_apply]
        change z * (v n * x n) - w n * (v n * x n) = x n
        calc z * (v n * x n) - w n * (v n * x n)
            = ((z - w n) * v n) * x n := by ring
          _ = 1 * x n := by rw [hzw n]
          _ = x n := one_mul _
      · ext x n
        change R ((algebraMap ℂ _ z - lpTwoNatPrimitiveContraction) x) n = x n
        rw [hR_apply]
        change v n * (z * x n - lpTwoNatPrimitiveContraction x n) = x n
        rw [lpTwoNatPrimitiveContraction_apply]
        change v n * (z * x n - w n * x n) = x n
        calc v n * (z * x n - w n * x n)
            = ((z - w n) * v n) * x n := by ring
          _ = 1 * x n := by rw [hzw n]
          _ = x n := one_mul _
    exact hz hunit
  exact (isPrimitiveContraction_iff).mpr ⟨hT_le, hspec⟩

/-- Intended-domain infinite-dimensional primitive contraction and iterate witness: on
`lp (fun _ : ℕ ↦ ℂ) 2`, `T = diag(even ↦ 1, odd ↦ 1/2)` is a non-trivial, non-identity primitive
contraction (`‖T‖ = 1`, `spectrum ℂ T ⊆ {1} ∪ B(0, 1)`) that is asymptotically regular, such that
`1 - T` is non-invertible with closed range and `(1 - T).range.IsTopCompl (1 - T).ker`, `(T ^ n) x`
converges strongly to the projection onto `(1 - T).ker` along `(1 - T).range`, and both
`generalizedAmplitude (1 - T) s ≤ π / 2 < π` and `kreinAmplitude (1 - T) s ≤ π / 2 < π` for
every compatible semi-inner product `s`. -/
theorem lpTwoNat_primitiveContraction_witness :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      T ≠ 0 ∧ T ≠ 1 ∧ ¬ IsUnit (1 - T) ∧
      IsPrimitiveContraction T ∧ ‖T‖ = 1 ∧ T.IsAsymptoticallyRegular ∧
      IsClosed ((1 - T).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ∃ h : (1 - T).range.IsTopCompl (1 - T).ker,
        (∀ x : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop
          (𝓝 (((1 - T).ker).projectionL (1 - T).range h.symm x))) ∧
        ∀ s : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 → ℂ,
          NormedSpace.IsSemiInnerProduct ℂ s →
            generalizedAmplitude (1 - T) s ≤ Real.pi / 2 ∧
            generalizedAmplitude (1 - T) s < Real.pi ∧
            kreinAmplitude (1 - T) s ≤ Real.pi / 2 ∧
            kreinAmplitude (1 - T) s < Real.pi := by
  let w : ℕ → ℂ := fun n ↦ if n % 2 = 0 then 1 else (1 / 2 : ℂ)
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lpTwoNatPrimitiveContraction
  have hT_apply : ∀ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ), T x n = w n * x n :=
    lpTwoNatPrimitiveContraction_apply
  have hprim : IsPrimitiveContraction T := isPrimitiveContraction_lpTwoNatPrimitiveContraction
  have hT_le : ‖T‖ ≤ 1 := hprim.norm_le_one
  have hT_norm : ‖T‖ = 1 := by
    refine le_antisymm hT_le ?_
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hTe₀ : T e₀ = e₀ := by
      ext n
      rw [hT_apply]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [w, e₀]
      · simp [e₀, hn]
    have h := le_opNorm T e₀
    rwa [hTe₀, he₀_norm, mul_one] at h
  have hnotfd : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    intro hfd
    let N := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    let f : Fin (N + 1) → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 (i : ℕ) 1
    have hli : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : (∑ j : Fin (N + 1), g j • f j) (i : ℕ) = 0 := by rw [hg]; rfl
      rw [lp.coeFn_sum, Finset.sum_apply] at h0
      have hterm : ∀ j : Fin (N + 1),
          ((g j • f j : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) (i : ℕ) =
            if j = i then g i else 0 := fun j ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
        split_ifs with h1 h2 h2
        · subst h2; simp
        · exact False.elim (h2 (Fin.ext h1).symm)
        · exact False.elim (h1 (by subst h2; rfl))
        · simp
      simp_rw [hterm] at h0
      simpa using h0
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  have hT_ne0 : T ≠ 0 := fun h0 ↦ by
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have h := congrArg
      (fun f : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ f e₀ 0) h0
    change T e₀ 0 = 0 at h
    rw [hT_apply] at h
    simp [w, e₀] at h
  have hT_ne1 : T ≠ 1 := fun h1 ↦ by
    let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
    have h := congrArg
      (fun f : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ f e₁ 1) h1
    change T e₁ 1 = e₁ 1 at h
    rw [hT_apply] at h
    simp [w, e₁] at h
  have h1T_not_unit : ¬ IsUnit (1 - T) := by
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have he₀ : (1 - T) e₀ = 0 := by
      ext n
      change e₀ n - T e₀ n = 0
      rw [hT_apply]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [w, e₀]
      · simp [e₀, hn]
    have he₀' : e₀ = 0 := by
      have h1 :
          (↑u⁻¹ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ((1 - T) e₀) = e₀ := by
        rw [← hu]
        exact DFunLike.congr_fun u.inv_mul e₀
      rw [he₀, map_zero] at h1
      exact h1.symm
    have h01 := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) he₀'
    simp [e₀] at h01
  let p_even : ℕ → ℂ := fun n ↦ if n % 2 = 0 then 1 else 0
  have hp_even_le : ∀ n : ℕ, ‖p_even n‖ ≤ 1 := fun n ↦ by
    dsimp [p_even]; split_ifs <;> norm_num
  let P := lpTwoDiag p_even 1 hp_even_le
  have hP_apply : ∀ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ), P x n = p_even n * x n :=
    lpTwoDiag_apply p_even 1 hp_even_le
  have hrange_eq : (1 - T).range = P.ker := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      ext n
      change P ((1 - T) x) n = 0
      rw [hP_apply]
      change p_even n * (x n - T x n) = 0
      rw [hT_apply]
      dsimp [p_even, w]
      split_ifs <;> ring
    · intro hy
      let tw : ℕ → ℂ := fun _ ↦ 2
      have htw_le : ∀ n : ℕ, ‖tw n‖ ≤ 2 := fun _ ↦ by norm_num [tw]
      refine ⟨lpTwoDiag tw 2 htw_le y, ?_⟩
      ext n
      change lpTwoDiag tw 2 htw_le y n - T (lpTwoDiag tw 2 htw_le y) n = y n
      rw [hT_apply, lpTwoDiag_apply]
      have hpy : p_even n * y n = 0 := by
        have hpy0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hy
        change P y n = 0 at hpy0
        rwa [hP_apply] at hpy0
      by_cases hn : n % 2 = 0
      · simp only [p_even, hn, ↓reduceIte, one_mul] at hpy
        simp only [w, tw, hn, ↓reduceIte, hpy, mul_zero, sub_zero]
      · simp only [w, tw, hn, ↓reduceIte]
        ring
  have hclosed : IsClosed ((1 - T).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [hrange_eq]
    exact P.isClosed_ker
  have hT_pow_apply : ∀ (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ),
      ((T ^ n) x) k = w k ^ n * x k := by
    intro n
    induction n with
    | zero => intro x k; simp
    | succ n ih =>
      intro x k
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      change T ((T ^ n) x) k = (w k * w k ^ n) * x k
      rw [hT_apply, ih x k, mul_assoc]
  have hreg : T.IsAsymptoticallyRegular := by
    intro x
    have hnorm_bound : ∀ n : ℕ, ‖(T ^ n - T ^ (n + 1)) x‖ ≤ (2⁻¹ : ℝ) ^ n * ‖x‖ := by
      intro n
      have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have hy_rpow : ‖(T ^ n - T ^ (n + 1)) x‖ ^ (2 : ENNReal).toReal =
          ∑' k : ℕ, ‖((T ^ n - T ^ (n + 1)) x) k‖ ^ (2 : ENNReal).toReal :=
        lp.norm_rpow_eq_tsum hp2 _
      have hx_rpow : ‖x‖ ^ (2 : ENNReal).toReal =
          ∑' k : ℕ, ‖x k‖ ^ (2 : ENNReal).toReal :=
        lp.norm_rpow_eq_tsum hp2 x
      have hsumm_y : Summable fun k : ℕ ↦
          ‖((T ^ n - T ^ (n + 1)) x) k‖ ^ (2 : ENNReal).toReal :=
        ((T ^ n - T ^ (n + 1)) x).prop.summable hp2
      have hc : 0 ≤ (2⁻¹ : ℝ) ^ n := by positivity
      have hsumm_x : Summable fun k : ℕ ↦
          ((2⁻¹ : ℝ) ^ n) ^ (2 : ENNReal).toReal * ‖x k‖ ^ (2 : ENNReal).toReal :=
        (x.prop.summable hp2).mul_left _
      have hle_rpow :
          ‖(T ^ n - T ^ (n + 1)) x‖ ^ (2 : ENNReal).toReal ≤
            ((2⁻¹ : ℝ) ^ n * ‖x‖) ^ (2 : ENNReal).toReal := by
        rw [hy_rpow, Real.mul_rpow hc (norm_nonneg x), hx_rpow, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumm_y hsumm_x
        rw [← Real.mul_rpow hc (norm_nonneg (x k))]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp2.le
        change ‖((T ^ n) x) k - ((T ^ (n + 1)) x) k‖ ≤ (2⁻¹ : ℝ) ^ n * ‖x k‖
        rw [hT_pow_apply n x k, hT_pow_apply (n + 1) x k, ← sub_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (x k))
        by_cases hk : k % 2 = 0
        · simp [w, hk]
        · have hw12 : w k = ((2⁻¹ : ℝ) : ℂ) := by simp [w, hk]
          rw [hw12, pow_succ]
          have hsub : (((2⁻¹ : ℝ) : ℂ) ^ n - ((2⁻¹ : ℝ) : ℂ) ^ n * ((2⁻¹ : ℝ) : ℂ)) =
              (((2⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_succ']
          exact mul_le_of_le_one_left (by positivity) (by norm_num)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _)
        (mul_nonneg hc (norm_nonneg x)) hp2).mp hle_rpow
    have hlim_bd : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * ‖x‖) atTop (𝓝 0) := by
      have hhalf : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hhalf.mul tendsto_const_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_bound hlim_bd)
  have hs_giles : NormedSpace.IsSemiInnerProduct ℂ
      (NormedSpace.gilesSemiInnerProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    let : NormedSpace ℝ (lp (fun _ : ℕ ↦ ℂ) 2) := NormedSpace.restrictScalars ℝ ℂ _
    let : IsScalarTower ℝ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := IsScalarTower.restrictScalars ℝ ℂ _
    exact NormedSpace.isSemiInnerProduct_gilesSemiInnerProduct
  have hAm_giles : generalizedAmplitude (1 - T)
      (NormedSpace.gilesSemiInnerProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) < Real.pi :=
    (generalizedAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one hs_giles hT_le).trans_lt
      (by linarith [Real.pi_pos])
  obtain ⟨hcompl, hconv⟩ :=
    tendsto_pow_projectionL_of_generalizedAmplitude_lt_pi hs_giles hreg hclosed hAm_giles
  refine ⟨T, hnotfd, hT_ne0, hT_ne1, h1T_not_unit, hprim, hT_norm, hreg, hclosed, hcompl,
    hconv, fun s hs ↦ ?_⟩
  have hAm := generalizedAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one hs hT_le
  have hKrein := kreinAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one hs hT_le
  exact ⟨hAm, hAm.trans_lt (by linarith [Real.pi_pos]),
    hKrein, hKrein.trans_lt (by linarith [Real.pi_pos])⟩

private lemma inner_orthoProj_props {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) (hv : inner ℂ v v = 1) :
    let P : H →L[ℂ] H := (innerSL ℂ v).smulRight v
    IsIdempotentElem P ∧ ‖P‖ = 1 ∧ ∀ x y : H, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  intro P
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      have h := norm_sq_eq_re_inner (𝕜 := ℂ) v
      rw [hv, RCLike.one_re] at h
      exact h
    nlinarith [norm_nonneg v]
  have hPv : P v = v := by
    change (inner ℂ v v) • v = v
    rw [hv, one_smul]
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    ext x : 1
    change (inner ℂ v ((inner ℂ v x) • v)) • v = (inner ℂ v x) • v
    rw [inner_smul_right, hv, mul_one]
  have hP_norm : ‖P‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · change ‖(inner ℂ v x) • v‖ ≤ 1 * ‖x‖
      rw [norm_smul, hv_norm, mul_one, one_mul]
      simpa [hv_norm] using norm_inner_le_norm v x
    · have h := le_opNorm P v
      rwa [hPv, hv_norm, mul_one] at h
  have hP_symm : ∀ x y : H, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := fun x y ↦ by
    change ⟪(inner ℂ v x) • v, y⟫_ℂ = ⟪x, (inner ℂ v y) • v⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  exact ⟨hP_idem, hP_norm, hP_symm⟩

/-- **Nilpotent product of three orthogonal projections with amplitude `π`**: on
`EuclideanSpace ℂ (Fin 2)`, the product `T := P₁ * P₂ * P₃` of three rank-1 orthogonal
projections (`IsIdempotentElem`, `‖Pᵢ‖ = 1`, self-adjoint) satisfies `T ≠ 0`, `T ^ 2 = 0` (hence
`T` is quasinilpotent), `IsClosed T.range`, and `generalizedAmplitude T s = π` for every
compatible semi-inner product `s`, while `‖T‖ ≤ 1` and
`generalizedAmplitude (1 - T) s ≤ π / 2 < π`. -/
theorem exists_prod_three_orthoprojections_nilpotent_generalizedAmplitude_eq_pi :
    ∃ P₁ P₂ P₃ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (IsIdempotentElem P₁ ∧ ‖P₁‖ = 1 ∧
        ∀ x y : EuclideanSpace ℂ (Fin 2), ⟪P₁ x, y⟫_ℂ = ⟪x, P₁ y⟫_ℂ) ∧
      (IsIdempotentElem P₂ ∧ ‖P₂‖ = 1 ∧
        ∀ x y : EuclideanSpace ℂ (Fin 2), ⟪P₂ x, y⟫_ℂ = ⟪x, P₂ y⟫_ℂ) ∧
      (IsIdempotentElem P₃ ∧ ‖P₃‖ = 1 ∧
        ∀ x y : EuclideanSpace ℂ (Fin 2), ⟪P₃ x, y⟫_ℂ = ⟪x, P₃ y⟫_ℂ) ∧
      let T := P₁ * P₂ * P₃
      T ≠ 0 ∧ T ^ 2 = 0 ∧ spectrum ℂ T ⊆ ({0} : Set ℂ) ∧
        IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
        ∀ s : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) → ℂ,
          NormedSpace.IsSemiInnerProduct ℂ s →
            generalizedAmplitude T s = Real.pi ∧
            generalizedAmplitude (1 - T) s ≤ Real.pi / 2 ∧
            generalizedAmplitude (1 - T) s < Real.pi := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e₀ : H := EuclideanSpace.single 0 1
  let e₁ : H := EuclideanSpace.single 1 1
  have h00 : inner ℂ e₀ e₀ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have h10 : inner ℂ e₁ e₀ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have h01 : inner ℂ e₀ e₁ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have h11 : inner ℂ e₁ e₁ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc_conj : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  let u : H := c • (e₀ + e₁)
  have hu_self : inner ℂ u u = 1 := by
    dsimp [u]
    have hsum : inner ℂ (e₀ + e₁) (e₀ + e₁) = (2 : ℂ) := by
      rw [inner_add_left, inner_add_right, inner_add_right, h00, h01, h10, h11]
      norm_num
    rw [inner_smul_left, inner_smul_right, hsum, hc_conj, ← mul_assoc, hc_sq]
    norm_num
  have hue0 : inner ℂ e₀ u = c := by
    dsimp [u]
    rw [inner_smul_right, inner_add_right, h00, h01, add_zero, mul_one]
  have hue1 : inner ℂ u e₁ = c := by
    dsimp [u]
    rw [inner_smul_left, hc_conj, inner_add_left, h01, h11, zero_add, mul_one]
  let P₁ : H →L[ℂ] H := (innerSL ℂ e₀).smulRight e₀
  let P₂ : H →L[ℂ] H := (innerSL ℂ u).smulRight u
  let P₃ : H →L[ℂ] H := (innerSL ℂ e₁).smulRight e₁
  obtain ⟨hP1_idem, hP1_norm, hP1_symm⟩ := inner_orthoProj_props e₀ h00
  obtain ⟨hP2_idem, hP2_norm, hP2_symm⟩ := inner_orthoProj_props u hu_self
  obtain ⟨hP3_idem, hP3_norm, hP3_symm⟩ := inner_orthoProj_props e₁ h11
  let T : H →L[ℂ] H := P₁ * P₂ * P₃
  have hT_apply : ∀ x : H, T x = ((1 / 2 : ℂ) * inner ℂ e₁ x) • e₀ := fun x ↦ by
    change P₁ (P₂ (P₃ x)) = _
    have hp3 : P₃ x = (inner ℂ e₁ x) • e₁ := rfl
    have hp2 : P₂ (P₃ x) = (inner ℂ e₁ x * c) • u := by
      rw [hp3]
      change (inner ℂ u ((inner ℂ e₁ x) • e₁)) • u = _
      rw [inner_smul_right, hue1]
    have hp1 : P₁ (P₂ (P₃ x)) = ((inner ℂ e₁ x * c) * c) • e₀ := by
      rw [hp2]
      change (inner ℂ e₀ ((inner ℂ e₁ x * c) • u)) • e₀ = _
      rw [inner_smul_right, hue0]
    rw [hp1, mul_assoc, hc_sq]
    congr 1
    ring
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have he1 : T e₁ = (1 / 2 : ℂ) • e₀ := by
      rw [hT_apply, h11, mul_one]
    have h01_eval := congrArg (inner ℂ e₀) ((DFunLike.congr_fun h0 e₁).symm.trans he1)
    rw [zero_apply, inner_zero_right, inner_smul_right, h00, mul_one] at h01_eval
    norm_num at h01_eval
  have hT2 : T ^ 2 = 0 := by
    rw [sq]
    ext x : 1
    change T (T x) = 0
    rw [hT_apply x, hT_apply, inner_smul_right, h10, mul_zero, mul_zero, zero_smul]
  have hnil : IsNilpotent T := ⟨2, hT2⟩
  have hT_range : T.range = Submodule.span ℂ ({e₀} : Set H) := by
    ext y
    simp only [LinearMap.mem_range, coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hT_apply x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))
    · intro hy
      obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hy
      refine ⟨((2 : ℂ) * z) • e₁, ?_⟩
      rw [hT_apply, inner_smul_right, h11, mul_one]
      congr 1
      ring
  have hclosed : IsClosed (T.range : Set H) := by
    rw [hT_range]
    exact Submodule.isClosed_of_finiteDimensional _
  have hT_le : ‖T‖ ≤ 1 := by
    calc ‖P₁ * P₂ * P₃‖ ≤ ‖P₁ * P₂‖ * ‖P₃‖ := opNorm_comp_le _ _
      _ ≤ (‖P₁‖ * ‖P₂‖) * ‖P₃‖ :=
          mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
      _ = 1 := by rw [hP1_norm, hP2_norm, hP3_norm]; ring
  have hlim_norm : Tendsto (fun n : ℕ ↦ ‖T ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    have hpow : T ^ n = 0 := by rw [← Nat.sub_add_cancel hn, pow_add, hT2, mul_zero]
    rw [hpow, norm_zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  have hspec : spectrum ℂ T ⊆ ({0} : Set ℂ) :=
    (spectrum_subset_singleton_zero_iff_tendsto_norm_pow_rpow_zero T).mpr hlim_norm
  refine ⟨P₁, P₂, P₃, ⟨hP1_idem, hP1_norm, hP1_symm⟩, ⟨hP2_idem, hP2_norm, hP2_symm⟩,
    ⟨hP3_idem, hP3_norm, hP3_symm⟩, hT_ne, hT2, hspec, hclosed, fun s hs ↦ ?_⟩
  have hT_am := generalizedAmplitude_eq_pi_of_isNilpotent hs hT_ne hclosed hnil
  have h1T_am := generalizedAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one hs hT_le
  exact ⟨hT_am, h1T_am, h1T_am.trans_lt (by linarith [Real.pi_pos])⟩

end InfiniteDimAndOrthoprojectionWitnesses

end Papers.arxiv_2301_08471
