module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.SVDConditioning
public import Papers.arxiv_2303_04251.RandsvdBasic
public import Papers.arxiv_2303_04251.PollutionNeumann
public import Papers.arxiv_2303_04251.RpGmresSubspaces

/-!
# Source-Errata Counterexamples

Genuine-carrier counterexamples on canonical `EuclideanSpace`, `Matrix`, and `unitaryGroup` types
refuting the six compiled statement discrepancies in `fbsmr.tex`
(`arXiv:2303.04251v1`) under standard Lean axioms:

1. **`erratum_hadamard_not_iwc`** (`fbsmr.tex` L536–539): Hadamard well-posedness of a bijection
   does not imply intrinsic well-conditioning (`t ↦ 1 + sign(t - 1) √|t - 1|` on `Fin 1`).
2. **`erratum_cor_cond_mat_vec_left_singular`** (`cor:cond-mat-vec`, L591): expanding `x` in left
   singular vectors `u_i` rather than right singular vectors `v_i` yields `1 ≠ 2`.
3. **`erratum_exa_random_denominator_sign`** (`exa:random`, L655): the geometric-sum denominator
   `1 - 10^{2α / (n - 1)}` has the wrong exponent sign, producing a negative value for a positive
   sum (`n = 2`, `α = 1`).
4. **`erratum_lem_total_perturb_divergent`** (`lem:total-perturb`, L707): omitting the Neumann
   convergence condition `‖δA * A⁻¹‖ < 1` allows nonsingular `A` and `A + δA` whose Neumann
   series diverges and disagrees with `A (x + Δx)`.
5. **`erratum_def_arnoldi_krylov_and_primal_dual`** (`def:Arnoldi-Krylov` L914/L917,
   `def:primal-dual` L931): `P_i^⊥ K_i(A, v) = ⊥` cannot contain a unit vector `q_i`, and neither
   `A^{k-1} q_{k-1}` nor `(A M⁻¹)^k q_{k-1}` need lie in `K_k(A M⁻¹, v)`.
6. **`erratum_thm_restarted_rpgmres_logb_sign`** (`thm:restarted-rpgmres`, L988): subtracting
   `log_C(‖b‖ / ‖r₀‖)` instead of adding it predicts `0` restarts when `‖r₀‖ / ‖b‖ = 4 > ε_w`.

## Main declarations

- `Papers.«arxiv-2303.04251».erratum_hadamard_not_iwc`
- `Papers.«arxiv-2303.04251».erratum_cor_cond_mat_vec_left_singular`
- `Papers.«arxiv-2303.04251».erratum_exa_random_denominator_sign`
- `Papers.«arxiv-2303.04251».erratum_lem_total_perturb_divergent`
- `Papers.«arxiv-2303.04251».erratum_def_arnoldi_krylov_and_primal_dual`
- `Papers.«arxiv-2303.04251».erratum_thm_restarted_rpgmres_logb_sign`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`), lines 536–539, 591, 655,
  707, 914/917/931, and 988.
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix Filter
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Hadamard well-posedness does not imply intrinsic well-conditioning -/

section ErratumHadamardNotIWC

private lemma norm_fin_one_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma toLp_fin_one_eq (v : EuclideanSpace ℝ (Fin 1)) :
    WithLp.toLp 2 ![v.ofLp 0] = v := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i; rfl

private lemma continuous_fin_one_lift {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![h (v.ofLp 0)]) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![h (v.ofLp 0)]) =
      fun v ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ h (v.ofLp 0)) := by
    ext v i; fin_cases i; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ hh.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)))

/-- Counterexample to `fbsmr.tex` (L536–539) claiming Hadamard well-posedness of a bijection
implies IWC: on `E := EuclideanSpace ℝ (Fin 1)`, `v ↦ !₂[1 + sign(v₀ - 1) √|v₀ - 1|]` defines
a continuous bijection (`IsHadamardWellPosedBijOn` and `IsHadamardWellPosedProblem` for both
`Function.invFunOn f Set.univ` and `f`), with `x₀ ≠ 0` and `f x₀ ≠ 0`, yet
`perturbationAmpSup f x₀ ε = 1 / √ε` for all `ε > 0` and `¬ IsIntrinsicallyWellConditioned f x₀`.
-/
theorem erratum_hadamard_not_iwc :
    let E := EuclideanSpace ℝ (Fin 1)
    let g : ℝ → ℝ := fun t ↦ 1 + if 1 ≤ t then Real.sqrt (t - 1) else -Real.sqrt (1 - t)
    let f : E → E := fun v ↦ WithLp.toLp 2 ![g (v.ofLp 0)]
    let x₀ : E := WithLp.toLp 2 ![1]
    IsHadamardWellPosedBijOn f Set.univ Set.univ ∧
      IsHadamardWellPosedProblem (Function.invFunOn f Set.univ) Set.univ Set.univ ∧
      IsHadamardWellPosedProblem f Set.univ Set.univ ∧
      x₀ ≠ 0 ∧ f x₀ ≠ 0 ∧
      (∀ ε : ℝ, 0 < ε → perturbationAmpSup f x₀ ε = 1 / Real.sqrt ε) ∧
      ¬ IsIntrinsicallyWellConditioned f x₀ := by
  intro E g f x₀
  let gInv : ℝ → ℝ := fun s ↦ if 1 ≤ s then 1 + (s - 1) ^ 2 else 1 - (1 - s) ^ 2
  let fInv : E → E := fun v ↦ WithLp.toLp 2 ![gInv (v.ofLp 0)]
  have hg_cont : Continuous g := continuous_const.add <|
    Continuous.if_le (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).neg
      continuous_const continuous_id fun t ht ↦ by subst ht; simp
  have hgInv_cont : Continuous gInv :=
    Continuous.if_le (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (continuous_const.sub ((continuous_const.sub continuous_id).pow 2))
      continuous_const continuous_id fun s hs ↦ by subst hs; simp
  have hf_cont : Continuous f := continuous_fin_one_lift hg_cont
  have hfInv_cont : Continuous fInv := continuous_fin_one_lift hgInv_cont
  have hg_left : Function.LeftInverse gInv g := fun t ↦ by
    dsimp [g, gInv]; by_cases ht : 1 ≤ t
    · have hge : 1 ≤ 1 + Real.sqrt (t - 1) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      simp only [ht, ↓reduceIte, hge, add_sub_cancel_left]
      rw [Real.sq_sqrt (sub_nonneg.mpr ht)]; ring
    · have hlt : t < 1 := lt_of_not_ge ht
      have hs : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
      have hge : ¬ 1 ≤ 1 + -Real.sqrt (1 - t) := by linarith
      simp only [ht, ↓reduceIte, hge]
      rw [show 1 - (1 + -Real.sqrt (1 - t)) = Real.sqrt (1 - t) by ring,
        Real.sq_sqrt (sub_nonneg.mpr hlt.le)]; ring
  have hg_right : Function.RightInverse gInv g := fun s ↦ by
    dsimp [g, gInv]; by_cases hs : 1 ≤ s
    · have hge : 1 ≤ 1 + (s - 1) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      simp only [hs, ↓reduceIte, hge, add_sub_cancel_left]
      rw [Real.sqrt_sq (sub_nonneg.mpr hs)]; ring
    · have hlt : s < 1 := lt_of_not_ge hs
      have hsq : 0 < (1 - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
      have hge : ¬ 1 ≤ 1 - (1 - s) ^ 2 := by linarith
      simp only [hs, ↓reduceIte, hge]
      rw [show 1 - (1 - (1 - s) ^ 2) = (1 - s) ^ 2 by ring,
        Real.sqrt_sq (sub_nonneg.mpr hlt.le)]; ring
  have hf_left : Function.LeftInverse fInv f := fun v ↦ by
    change WithLp.toLp 2 ![gInv ((WithLp.toLp 2 ![g (v.ofLp 0)]).ofLp 0)] = v
    rw [WithLp.ofLp_toLp, Matrix.cons_val_zero, hg_left]
    exact toLp_fin_one_eq v
  have hf_right : Function.RightInverse fInv f := fun v ↦ by
    change WithLp.toLp 2 ![g ((WithLp.toLp 2 ![gInv (v.ofLp 0)]).ofLp 0)] = v
    rw [WithLp.ofLp_toLp, Matrix.cons_val_zero, hg_right]
    exact toLp_fin_one_eq v
  have hhp_bij : IsHadamardWellPosedBijOn f Set.univ Set.univ :=
    isHadamardWellPosedBijOn_iff.mpr
      ⟨Set.bijOn_univ.mpr ⟨hf_left.injective, hf_right.surjective⟩, hf_cont.continuousOn⟩
  have hhp_inv : IsHadamardWellPosedProblem (Function.invFunOn f Set.univ) Set.univ Set.univ :=
    hhp_bij.to_problem
  have hhp_prob : IsHadamardWellPosedProblem f Set.univ Set.univ := by
    rw [isHadamardWellPosedProblem_iff]
    refine ⟨fun b _ ↦ ⟨fInv b, ⟨trivial, hf_right b⟩, fun y ⟨_, hy⟩ ↦
      hf_left.injective (hy.trans (hf_right b).symm)⟩, fun sol hsol ↦
      hfInv_cont.continuousOn.congr fun b _ ↦
        hf_left.injective ((hsol b trivial).2.trans (hf_right b).symm)⟩
  have hx0_norm : ‖x₀‖ = 1 := by rw [norm_fin_one_eq_abs]; simp [x₀]
  have hfx0_eq : f x₀ = x₀ :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [f, g, x₀])
  have hx0_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx0_norm]; norm_num)
  have hfx0_ne : f x₀ ≠ 0 := by rwa [hfx0_eq]
  have hsup_eq : ∀ ε : ℝ, 0 < ε → perturbationAmpSup f x₀ ε = 1 / Real.sqrt ε := by
    intro ε hε
    have hratio : ∀ δx : E, ‖δx‖ = ε → perturbationRatio f x₀ δx = 1 / Real.sqrt ε := by
      intro δx hδx
      have hδ_abs : |δx.ofLp 0| = ε := by rwa [norm_fin_one_eq_abs] at hδx
      have hpm : δx.ofLp 0 = ε ∨ δx.ofLp 0 = -ε := abs_eq hε.le |>.mp hδ_abs
      have hfx_diff : ‖f (x₀ + δx) - f x₀‖ = Real.sqrt ε := by
        rw [hfx0_eq, norm_fin_one_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]
        have h1 : (f (x₀ + δx)).ofLp 0 = g (1 + δx.ofLp 0) := rfl
        have h2 : x₀.ofLp 0 = 1 := by simp [x₀]
        rw [h1, h2]
        rcases hpm with hpos | hneg
        · rw [hpos]; have hge : 1 ≤ 1 + ε := by linarith
          simp only [g, hge, ↓reduceIte, show 1 + ε - 1 = ε by ring]
          rw [show 1 + Real.sqrt ε - 1 = Real.sqrt ε by ring, abs_of_nonneg (Real.sqrt_nonneg _)]
        · rw [hneg]; have hlt : ¬ 1 ≤ 1 + -ε := by linarith
          simp only [g, hlt, ↓reduceIte, show 1 - (1 + -ε) = ε by ring]
          rw [show 1 + -Real.sqrt ε - 1 = -Real.sqrt ε by ring, abs_neg,
            abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [perturbationRatio_apply, hfx_diff, hfx0_eq, hx0_norm, norm_fin_one_eq_abs, hδ_abs,
        div_one, div_one]
      have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      rw [div_eq_div_iff hε.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hε.le]
    let δx₀ : E := ε • x₀
    have hδx₀ : ‖δx₀‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε.le, hx0_norm, mul_one]
    have hset_eq : perturbationAmpSet f x₀ ε = {1 / Real.sqrt ε} := by
      ext r; rw [mem_perturbationAmpSet_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨δx, hδx, hr⟩ ↦ hr ▸ hratio δx hδx,
        fun hr ↦ ⟨δx₀, hδx₀, (hratio δx₀ hδx₀).trans hr.symm⟩⟩
    rw [perturbationAmpSup_apply, hset_eq, csSup_singleton]
  have hnot_iwc : ¬ IsIntrinsicallyWellConditioned f x₀ := by
    intro hiwc
    rcases isIntrinsicallyWellConditioned_iff.mp hiwc with ⟨C, hC⟩
    rcases isIntrinsicallyWellConditionedWith_iff.mp hC with ⟨-, κ, hκ, -⟩
    have hκ_lim := (hasIntrinsicCondNumber_iff.mp hκ).2
    let B : ℝ := max κ 0 + 1
    have hB_pos : 0 < B := by positivity
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), perturbationAmpSup f x₀ ε < B :=
      hκ_lim.eventually (Iio_mem_nhds (by dsimp [B]; linarith [le_max_left κ 0]))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨r, hr_pos, hr⟩
    let ε : ℝ := min (r / 2) (1 / (2 * B) ^ 2)
    have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (by positivity)
    have hlt_B : perturbationAmpSup f x₀ ε < B := hr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)) hε_pos
    have hsqrt_le : Real.sqrt ε ≤ 1 / (2 * B) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
        (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)])
    have hge_2B : 2 * B ≤ 1 / Real.sqrt ε := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hε_pos)]
      calc 2 * B * Real.sqrt ε ≤ 2 * B * (1 / (2 * B)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = 1 := by field_simp
    rw [hsup_eq ε hε_pos] at hlt_B; linarith
  exact ⟨hhp_bij, hhp_inv, hhp_prob, hx0_ne, hfx0_ne, hsup_eq, hnot_iwc⟩

end ErratumHadamardNotIWC

/-! ### 2. `cor:cond-mat-vec` left- vs. right-singular-vector mismatch -/

section ErratumCorCondMatVec

/-- Counterexample to `cor:cond-mat-vec` (`fbsmr.tex` L591): expanding `x` in the left singular
vectors `svdVec U i` instead of the right singular vectors `svdVec V i` gives
`1 / √(∑ i, ‖d i * (σ i / σ 0)‖ ^ 2) = 1` whereas `linearIntrinsicCondMatVec A x = 2`. -/
theorem erratum_cor_cond_mat_vec_left_singular {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 2], ![1, 0]]
    let U : unitaryGroup (Fin 2) 𝕜 := 1
    let σ : Fin 2 → ℝ := ![2, 1]
    let x : EuclideanSpace 𝕜 (Fin 2) := svdVec U 0
    let d : Fin 2 → 𝕜 := ![1, 0]
    ∃ V : unitaryGroup (Fin 2) 𝕜,
      (V : Matrix (Fin 2) (Fin 2) 𝕜) = Matrix.of ![![0, 1], ![1, 0]] ∧
      IsUnit A ∧ IsMatrixSVD A U V σ ∧ x ≠ 0 ∧
      x = (‖x‖ : 𝕜) • ∑ i : Fin 2, d i • svdVec U i ∧
      linearIntrinsicCondMatVec A x = 2 ∧
      1 / Real.sqrt (∑ i : Fin 2, ‖d i * ((σ i : 𝕜) / (σ 0 : 𝕜))‖ ^ 2) = 1 ∧
      linearIntrinsicCondMatVec A x ≠
        1 / Real.sqrt (∑ i : Fin 2, ‖d i * ((σ i : 𝕜) / (σ 0 : 𝕜))‖ ^ 2) := by
  intro A U σ x d
  let Vmat : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![1, 0]]
  have hV_unit : Vmat ∈ unitaryGroup (Fin 2) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Vmat, Matrix.mul_apply, Fin.sum_univ_two]
  let V : unitaryGroup (Fin 2) 𝕜 := ⟨Vmat, hV_unit⟩
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = (-2 : 𝕜) := by simp [A, Matrix.det_fin_two]
    rw [hdet]; exact Ne.isUnit (by norm_num)
  have hSVD : IsMatrixSVD A U V σ := by
    rw [isMatrixSVD_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [σ]
    · fin_cases i <;> fin_cases j <;> simp_all [σ]
    · ext i j
      (fin_cases i <;> fin_cases j <;>
        simp [A, U, V, Vmat, σ, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two]); norm_cast
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x, U, svdVec_ofLp_apply]
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)
  have hx_exp : x = (‖x‖ : 𝕜) • ∑ i : Fin 2, d i • svdVec U i := by
    rw [hx_norm, RCLike.ofReal_one, one_smul, Fin.sum_univ_two]; simp [d, x]
  have hAx_norm : ‖A.toEuclideanLin x‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [A, x, U, svdVec_ofLp_apply, Matrix.toLpLin_apply, dotProduct]
  have hA_norm : ‖A‖ = 2 := by
    simpa [σ] using (isMatrixSVD_norms_and_l2CondNumber hA_unit hSVD).1
  have hcond_eq : linearIntrinsicCondMatVec A x = 2 := by
    rw [linearIntrinsicCondMatVec_eq hA_unit hx_ne, hA_norm, hx_norm, hAx_norm]; norm_num
  have hbad_eq : 1 / Real.sqrt (∑ i : Fin 2, ‖d i * ((σ i : 𝕜) / (σ 0 : 𝕜))‖ ^ 2) = 1 := by
    rw [Fin.sum_univ_two]; simp [d, σ]
  exact ⟨V, rfl, hA_unit, hSVD, hx_ne, hx_exp, hcond_eq, hbad_eq,
    by rw [hcond_eq, hbad_eq]; norm_num⟩

end ErratumCorCondMatVec

/-! ### 3. `exa:random` geometric-sum denominator sign error -/

section ErratumExaRandom

/-- Counterexample to the printed denominator `1 - 10^{2α / (n - 1)}` in `exa:random`
(`fbsmr.tex` L655): for `n = 2` and `α = 1`, the sum `(1 / 2) ∑_{j=0}^{1} 10^{-2 j}` equals
`101 / 200 > 0` (agreeing with `randsvdSigma 2 1 1`), whereas the printed quotient with positive
exponent in the denominator is strictly negative. -/
theorem erratum_exa_random_denominator_sign :
    (1 / (2 : ℝ)) * ∑ j ∈ Finset.range 2,
        (10 : ℝ) ^ (-2 * (1 : ℝ) * ((j : ℝ) / ((2 : ℝ) - 1))) = 101 / 200 ∧
      (0 : ℝ) < 101 / 200 ∧
      (1 / (2 : ℝ)) * (1 - (10 : ℝ) ^ (-2 * (1 : ℝ) * ((2 : ℝ) / ((2 : ℝ) - 1)))) /
        (1 - (10 : ℝ) ^ (2 * (1 : ℝ) / ((2 : ℝ) - 1))) < 0 ∧
      (∑ i : Fin 2,
        ‖(Real.sqrt 2)⁻¹ * (randsvdSigma 2 1 1 1 / randsvdSigma 2 1 1 i)‖ ^ 2) = 101 / 200 := by
  have hrpow_neg2 : (10 : ℝ) ^ (-2 : ℝ) = 1 / 100 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hrpow_neg4 : (10 : ℝ) ^ (-4 : ℝ) = 1 / 10000 := by
    rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hrpow_pos2 : (10 : ℝ) ^ (2 : ℝ) = 100 := by
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hrpow_neg1 : (10 : ℝ) ^ (-1 : ℝ) = 1 / 10 := by
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one]; norm_num [hrpow_neg2]
  · rw [show -2 * (1 : ℝ) * ((2 : ℝ) / ((2 : ℝ) - 1)) = -4 by norm_num,
      show 2 * (1 : ℝ) / ((2 : ℝ) - 1) = 2 by norm_num, hrpow_neg4, hrpow_pos2]
    norm_num
  · rw [Fin.sum_univ_two]
    simp only [randsvdSigma_apply, Real.rpow_one, Fin.val_zero, Fin.val_one, Nat.cast_ofNat,
      Nat.cast_zero, Nat.cast_one]
    rw [show (-1 : ℝ) * ((0 : ℝ) / (2 - 1)) = 0 by norm_num,
      show (-1 : ℝ) * ((1 : ℝ) / (2 - 1)) = -1 by norm_num, Real.rpow_zero, hrpow_neg1]
    simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

end ErratumExaRandom

/-! ### 4. `lem:total-perturb` divergence without `‖δA * A⁻¹‖ < 1` -/

section ErratumLemTotalPerturb

/-- Counterexample to the unguarded Neumann expansion in `lem:total-perturb` (`fbsmr.tex` L707):
without `‖δA * A⁻¹‖ < 1`, taking `A = δA = 1` on `Fin 1` makes both `A` and `A + δA` nonsingular
and `(A + δA) (x + Δx) = b + δb` hold for `Δx = -(1 / 2) • x`, yet the Neumann series terms
have constant norm `1`, are not summable, and `A (x + Δx) ≠ b + ∑' i, ...`. -/
theorem erratum_lem_total_perturb_divergent {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    let δA : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    let x : EuclideanSpace 𝕜 (Fin 1) := WithLp.toLp 2 ![1]
    let b : EuclideanSpace 𝕜 (Fin 1) := WithLp.toLp 2 ![1]
    let δb : EuclideanSpace 𝕜 (Fin 1) := 0
    let Δx : EuclideanSpace 𝕜 (Fin 1) := (-(1 / 2 : ℝ) : 𝕜) • x
    IsUnit A ∧ IsUnit (A + δA) ∧
      A.toEuclideanLin x = b ∧
      (A + δA).toEuclideanLin (x + Δx) = b + δb ∧
      ¬ Summable (fun i : ℕ ↦ ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x)) ∧
      A.toEuclideanLin (x + Δx) ≠
        b + ∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x) := by
  intro A δA x b δb Δx
  have hA : IsUnit A := isUnit_one
  have hAδ : IsUnit (A + δA) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (A + δA).det = (2 : 𝕜) := by simp [A, δA]; norm_num
    rw [hdet]; exact Ne.isUnit (by norm_num)
  have hAx : A.toEuclideanLin x = b :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [A, x, b])
  have hpert : (A + δA).toEuclideanLin (x + Δx) = b + δb := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp only [map_add, toLpLin_one, neg_smul, one_div, map_inv₀, LinearMap.add_apply,
      LinearMap.id_coe, id_eq, Fin.zero_eta, Fin.isValue, PiLp.add_apply, cons_val_fin_one,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mul_one, add_zero, A, δA, x, Δx, b, δb]
    simp only [map_ofNat]; ring
  have hterm : ∀ i : ℕ,
      ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x) = ((-1 : 𝕜) ^ i) • (-x) := by
    intro i
    have hbase : -δA * A⁻¹ = (-1 : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
      ext r c; fin_cases r; fin_cases c; simp [A, δA]
    have hvec : δb - δA.toEuclideanLin x = -x :=
      WithLp.ofLp_injective 2 (by ext r; fin_cases r; simp [δA, δb])
    rw [hbase, smul_pow, one_pow, hvec]
    exact WithLp.ofLp_injective 2 (by ext r; fin_cases r; simp)
  have hnot_sum : ¬ Summable
      (fun i : ℕ ↦ ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x)) := by
    intro hsum
    have htend := hsum.tendsto_atTop_zero.norm
    have hnorm_x : ‖-x‖ = 1 := by
      rw [norm_neg, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      simp [x]
    have hconst : (fun i : ℕ ↦
        ‖((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x)‖) = fun _ ↦ (1 : ℝ) := by
      ext i; rw [hterm i, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_x]
    rw [hconst, norm_zero] at htend
    exact one_ne_zero (tendsto_const_nhds_iff.mp htend)
  have hneq : A.toEuclideanLin (x + Δx) ≠
      b + ∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x) := by
    rw [tsum_eq_zero_of_not_summable hnot_sum, add_zero]
    intro heq
    have hc := congr_fun (congr_arg WithLp.ofLp heq) 0
    simp only [A, x, b, Δx, Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, mul_one] at hc
    have hhalf : ((1 / 2 : ℝ) : 𝕜) = 0 := by linear_combination -hc
    push_cast at hhalf; norm_num at hhalf
  exact ⟨hA, hAδ, hAx, hpert, hnot_sum, hneq⟩

end ErratumLemTotalPerturb

/-! ### 5. `def:Arnoldi-Krylov` and `def:primal-dual` subspace and exponent errors -/

section ErratumArnoldiKrylovAndPrimalDual

/-- Counterexample to the three subscript/exponent discrepancies in `def:Arnoldi-Krylov`
(`fbsmr.tex` L914, L917) and `def:primal-dual` (`fbsmr.tex` L931):
1. At `i = 1` on `Fin 2`, `P₁^⊥ K₁(A₂, v₂) = ⊥`, so `q₂ 1` cannot belong to `P₁^⊥ K₁(A₂, v₂)`.
2. Using the nonsingular `Fin 4` cyclic shift `A₄` and `M₄ = 1`, `q₄` generates a `2`-step
   Arnoldi sequence for `(A₄ * M₄⁻¹, v₄)`, yet neither `((A₄ * M₄⁻¹) ^ 1) (q₄ 1)` (L914) nor
   `((A₄ * M₄⁻¹) ^ 2) (q₄ 1)` (L931) lies in `K₂(A₄ * M₄⁻¹, v₄)`. -/
theorem erratum_def_arnoldi_krylov_and_primal_dual {𝕜 : Type*} [RCLike 𝕜] :
    let A₂ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![1, 0]]
    let v₂ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
    let q₂ : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun i ↦ if i = 0 then v₂ else WithLp.toLp 2 ![0, 1]
    let A₄ : Matrix (Fin 4) (Fin 4) 𝕜 :=
      Matrix.of ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
    let M₄ : Matrix (Fin 4) (Fin 4) 𝕜 := 1
    let v₄ : EuclideanSpace 𝕜 (Fin 4) := EuclideanSpace.single 0 1
    let q₄ : ℕ → EuclideanSpace 𝕜 (Fin 4) :=
      fun i ↦ if i = 0 then v₄ else EuclideanSpace.single 1 1
    (IsArnoldiGeneratingSeq A₂ v₂ 2 q₂ ∧
      (Module.End.krylovSubspace A₂.toEuclideanLin v₂ 1).map
        (orthProjectorAway (basisMatrixOfSeq 1 q₂)).toEuclideanLin = ⊥ ∧
      q₂ 1 ∉ (Module.End.krylovSubspace A₂.toEuclideanLin v₂ 1).map
        (orthProjectorAway (basisMatrixOfSeq 1 q₂)).toEuclideanLin) ∧
    (IsUnit A₄ ∧ IsUnit M₄ ∧ IsArnoldiGeneratingSeq (A₄ * M₄⁻¹) v₄ 2 q₄ ∧
      ((A₄ * M₄⁻¹).toEuclideanLin ^ 1) (q₄ 1) ∉
        Module.End.krylovSubspace (A₄ * M₄⁻¹).toEuclideanLin v₄ 2 ∧
      ((A₄ * M₄⁻¹).toEuclideanLin ^ 2) (q₄ 1) ∉
        Module.End.krylovSubspace (A₄ * M₄⁻¹).toEuclideanLin v₄ 2) := by
  intro A₂ v₂ q₂ A₄ M₄ v₄ q₄
  have hv₂_norm : ‖v₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v₂]
  have hq₂1_norm : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → 𝕜)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hgen₂ : IsArnoldiGeneratingSeq A₂ v₂ 2 q₂ := by
    rw [isArnoldiGeneratingSeq_iff]
    refine ⟨fun _ ↦ by simp [q₂, hv₂_norm], fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi1 | rfl
      · simp [q₂, show i = 0 by omega, hv₂_norm]
      · simp [q₂, hq₂1_norm]
    · obtain rfl : i = 1 := by omega
      refine ⟨A₂.toEuclideanLin v₂, (by
        simpa using Module.End.pow_apply_mem_krylovSubspace
          A₂.toEuclideanLin v₂ (j := 1) (k := 2) (by omega)), ?_⟩
      apply WithLp.ofLp_injective 2; ext r
      fin_cases r <;> simp [orthProjectorAway_def, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrixOfSeq_apply, A₂, q₂,
        v₂, Fin.sum_univ_two]
  have hmap_bot : (Module.End.krylovSubspace A₂.toEuclideanLin v₂ 1).map
      (orthProjectorAway (basisMatrixOfSeq 1 q₂)).toEuclideanLin = ⊥ := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_eq_bot]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain rfl : j = 0 := by simpa using hj
    simp only [pow_zero, one_apply_eq_self]
    apply WithLp.ofLp_injective 2; ext r
    fin_cases r <;> simp [orthProjectorAway_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrixOfSeq_apply, q₂, v₂,
      Fin.sum_univ_two]
  have hnot_mem_bot : q₂ 1 ∉ (Module.End.krylovSubspace A₂.toEuclideanLin v₂ 1).map
      (orthProjectorAway (basisMatrixOfSeq 1 q₂)).toEuclideanLin := by
    rw [hmap_bot, Submodule.mem_bot]
    intro h0; have hc := congr_fun (congr_arg WithLp.ofLp h0) 1; simp [q₂] at hc
  have hA₄_unit : IsUnit A₄ := by
    have hmul1 : A₄ * A₄ᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₄, Matrix.mul_apply, Fin.sum_univ_four]
    have hmul2 : A₄ᵀ * A₄ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₄, Matrix.mul_apply, Fin.sum_univ_four]
    exact ⟨⟨A₄, A₄ᵀ, hmul1, hmul2⟩, rfl⟩
  have hM₄_unit : IsUnit M₄ := isUnit_one
  have hAM₄ : A₄ * M₄⁻¹ = A₄ := by simp [M₄]
  have hsingle_norm : ∀ j : Fin 4, ‖EuclideanSpace.single j (1 : 𝕜)‖ = 1 := fun j ↦ by
    rw [show EuclideanSpace.single j (1 : 𝕜) = PiLp.single 2 j (1 : 𝕜) from rfl,
      PiLp.norm_single (2 : ENNReal) (fun _ : Fin 4 ↦ 𝕜) j (1 : 𝕜), norm_one]
  have hA₄_single0 : A₄.toEuclideanLin (EuclideanSpace.single 0 (1 : 𝕜)) =
      EuclideanSpace.single 1 1 :=
    WithLp.ofLp_injective 2 (by ext r; fin_cases r <;> simp [A₄, Matrix.toLpLin_apply])
  have hA₄_single1 : A₄.toEuclideanLin (EuclideanSpace.single 1 (1 : 𝕜)) =
      EuclideanSpace.single 2 1 :=
    WithLp.ofLp_injective 2 (by ext r; fin_cases r <;> simp [A₄, Matrix.toLpLin_apply])
  have hA₄_single2 : A₄.toEuclideanLin (EuclideanSpace.single 2 (1 : 𝕜)) =
      EuclideanSpace.single 3 1 :=
    WithLp.ofLp_injective 2 (by ext r; fin_cases r <;> simp [A₄, Matrix.toLpLin_apply])
  have hgen₄ : IsArnoldiGeneratingSeq (A₄ * M₄⁻¹) v₄ 2 q₄ := by
    rw [hAM₄, isArnoldiGeneratingSeq_iff]
    refine ⟨fun _ ↦ by simp [q₄, v₄, hsingle_norm 0], fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi1 | rfl
      · simp [q₄, v₄, show i = 0 by omega, hsingle_norm 0]
      · simp [q₄, hsingle_norm 1]
    · obtain rfl : i = 1 := by omega
      refine ⟨A₄.toEuclideanLin v₄, (by
        simpa using Module.End.pow_apply_mem_krylovSubspace
          A₄.toEuclideanLin v₄ (j := 1) (k := 2) (by omega)), ?_⟩
      apply WithLp.ofLp_injective 2; ext r; fin_cases r <;>
        simp [orthProjectorAway_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, basisMatrixOfSeq_apply, q₄, v₄, hA₄_single0]
  have hkry₂_eq : Module.End.krylovSubspace (A₄ * M₄⁻¹).toEuclideanLin v₄ 2 =
      arnoldiKrylovSubspace 2 q₄ := (arnoldiKrylovSubspace_eq_krylovSubspace hgen₄).symm
  have hzero_coords : ∀ w ∈ arnoldiKrylovSubspace 2 q₄, w.ofLp 2 = 0 ∧ w.ofLp 3 = 0 := by
    intro w hw; rw [arnoldiKrylovSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; fin_cases i <;> simp [q₄, v₄]
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx.1, hy.1, hx.2, hy.2]
    | smul c _ _ hx => simp [hx.1, hx.2]
  have hnot1 : ((A₄ * M₄⁻¹).toEuclideanLin ^ 1) (q₄ 1) ∉
      Module.End.krylovSubspace (A₄ * M₄⁻¹).toEuclideanLin v₄ 2 := by
    rw [hkry₂_eq]; intro hmem; have hc := (hzero_coords _ hmem).1
    have hval : ((A₄ * M₄⁻¹).toEuclideanLin ^ 1) (q₄ 1) = EuclideanSpace.single 2 (1 : 𝕜) := by
      simp [hAM₄, q₄, hA₄_single1]
    rw [hval] at hc; simp at hc
  have hnot2 : ((A₄ * M₄⁻¹).toEuclideanLin ^ 2) (q₄ 1) ∉
      Module.End.krylovSubspace (A₄ * M₄⁻¹).toEuclideanLin v₄ 2 := by
    rw [hkry₂_eq]; intro hmem; have hc := (hzero_coords _ hmem).2
    have hval : ((A₄ * M₄⁻¹).toEuclideanLin ^ 2) (q₄ 1) = EuclideanSpace.single 3 (1 : 𝕜) := by
      simp [hAM₄, q₄, pow_two, mul_apply_eq_comp, hA₄_single1, hA₄_single2]
    rw [hval] at hc; simp at hc
  exact ⟨⟨hgen₂, hmap_bot, hnot_mem_bot⟩, hA₄_unit, hM₄_unit, hgen₄, hnot1, hnot2⟩

end ErratumArnoldiKrylovAndPrimalDual

/-! ### 6. `thm:restarted-rpgmres` logarithm sign error -/

section ErratumRestartedRpGmresLogbSign

/-- Counterexample to the printed restart bound
`log_C(ε_w) - log_C(‖b‖ / ‖b - A x₀‖)` in `thm:restarted-rpgmres` (`fbsmr.tex` L988):
for `A = 1` on `Fin 2`, `b = ![1, 0]`, `C = 1 / 2`, `ε_w = 1 / 4`, and `‖r₀‖ = 4`, all
Petrov–Galerkin, quasi-minimization, contraction (`C = 1 / 2`), and intrinsic well-conditioning
hypotheses hold, and the printed formula gives `log_C(ε_w) - log_C(‖b‖ / ‖r₀‖) = 0 ≤ 0`, yet
after `m = 0` restarts the relative residual is `‖r₀‖ / ‖b‖ = 4 > ε_w`. -/
theorem erratum_thm_restarted_rpgmres_logb_sign :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let C : ℝ := 1 / 2
    let εw : ℝ := 1 / 4
    let rSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k % 2 = 0 then WithLp.toLp 2 ![4 * (1 / 2 : ℝ) ^ k, 0]
      else WithLp.toLp 2 ![0, 4 * (1 / 2 : ℝ) ^ k]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ b - rSeq k
    let W : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦
      if k % 2 = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
    let Z : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦
      Matrix.of fun i (_ : Fin 1) ↦ (rSeq k - rSeq (k + 1)).ofLp i
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (∀ k : ℕ, (W k).IsUnitaryCols) ∧
      (∀ k : ℕ, IsPetrovGalerkinSol A (W k) (Z k) (A.linearResidual b (x k)) y) ∧
      (∀ k : ℕ, IsQuasiMinimizer A (W k) (Z k) (A.linearResidual b (x k)) y) ∧
      (∀ k : ℕ, x (k + 1) = x k + (Z k).toEuclideanLin y) ∧
      (∀ k : ℕ, ‖A.linearResidual b (x (k + 1))‖ ≤ C * ‖A.linearResidual b (x k)‖) ∧
      IsIntrinsicallyWellConditionedWith A⁻¹.toEuclideanLin b 1 ∧
      Real.logb C εw - Real.logb C (‖b‖ / ‖A.linearResidual b (x 0)‖) ≤ (0 : ℝ) ∧
      εw < ‖A.linearResidual b (x 0)‖ / ‖b‖ := by
  intro A b C εw rSeq x W Z y
  have hW_unit : ∀ k : ℕ, (W k).IsUnitaryCols := fun k ↦ by
    rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; dsimp [W]
    split_ifs <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hZy : ∀ k : ℕ, (Z k).toEuclideanLin y = rSeq k - rSeq (k + 1) := fun k ↦
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [Z, y, Matrix.toLpLin_apply])
  have hres : ∀ k : ℕ, A.linearResidual b (x k) = rSeq k := fun k ↦
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [A, x, Matrix.linearResidual_def])
  have hW_next : ∀ k : ℕ, (W k)ᴴ.toEuclideanLin (rSeq (k + 1)) = 0 := fun k ↦ by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; dsimp [W, rSeq]
    by_cases hk : k % 2 = 0
    · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hpg : ∀ k : ℕ, IsPetrovGalerkinSol A (W k) (Z k) (A.linearResidual b (x k)) y := by
    intro k; rw [isPetrovGalerkinSol_iff, hres k]
    have hmul1 : ((W k)ᴴ * A * Z k).toEuclideanLin y =
        (W k)ᴴ.toEuclideanLin ((Z k).toEuclideanLin y) :=
      WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [A, Matrix.toLpLin_apply,
        Matrix.mulVec_mulVec])
    rw [hmul1, hZy k, map_sub, hW_next k, sub_zero]
  have hqm : ∀ k : ℕ, IsQuasiMinimizer A (W k) (Z k) (A.linearResidual b (x k)) y :=
    fun k ↦ (hpg k).isQuasiMinimizer
  have hstep : ∀ k : ℕ, x (k + 1) = x k + (Z k).toEuclideanLin y := fun k ↦ by
    rw [hZy k]; dsimp [x]; abel
  have hnorm_r : ∀ k : ℕ, ‖A.linearResidual b (x k)‖ = 4 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [hres k, EuclideanSpace.norm_eq, Fin.sum_univ_two]; dsimp [rSeq]
    split_ifs <;> simp
  have hcontract : ∀ k : ℕ,
      ‖A.linearResidual b (x (k + 1))‖ ≤ C * ‖A.linearResidual b (x k)‖ := fun k ↦ by
    rw [hnorm_r (k + 1), hnorm_r k]; dsimp [C]; rw [pow_succ']; linarith
  have hbn : ‖b‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [b]
  have hbwc : IsIntrinsicallyWellConditionedWith A⁻¹.toEuclideanLin b 1 := by
    have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hbn]; norm_num)
    have hAinv_one : A⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [A]
    have hAb_eq : A⁻¹.toEuclideanLin b = b :=
      WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [hAinv_one])
    have hAb_ne : A⁻¹.toEuclideanLin b ≠ 0 := by rwa [hAb_eq]
    have hhas := hasIntrinsicCondNumber_linear A⁻¹ hb_ne hAb_ne
    rw [hAb_eq, hAinv_one, norm_one, hbn] at hhas
    norm_num at hhas
    rw [isIntrinsicallyWellConditionedWith_iff]
    exact ⟨one_pos, 1, by simpa [hAinv_one] using hhas, le_rfl⟩
  have hlog_le : Real.logb C εw - Real.logb C (‖b‖ / ‖A.linearResidual b (x 0)‖) ≤ (0 : ℝ) := by
    rw [hbn, hnorm_r 0, pow_zero, mul_one]
    have heq : (1 : ℝ) / 4 = εw := by dsimp [εw]
    rw [heq, sub_self]
  have hfail : εw < ‖A.linearResidual b (x 0)‖ / ‖b‖ := by
    rw [hbn, hnorm_r 0, pow_zero, mul_one]; dsimp [εw]; norm_num
  exact ⟨hW_unit, hpg, hqm, hstep, hcontract, hbwc, hlog_le, hfail⟩

end ErratumRestartedRpGmresLogbSign

end Papers.arxiv_2303_04251
