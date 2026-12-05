module

public import Papers.arxiv_2304_01797.KKTConvergence

import TauCeti.Analysis.Calculus.Gradient

/-!
# Concrete Non-Degenerate Intended-Domain Witness for `SZO-LP`

This module constructs an explicit, non-degenerate optimization problem on
`EuclideanSpace ℝ (Fin 2)` verifying joint satisfiability of all hypotheses and conclusions of the
`SZO-LP` framework:

- Objective $f_0(x) = \|x - (2, 1)\|^2$.
- Curved quadratic constraint $f_1(x) = \|x\|^2 - 1 \le 0$ and linear constraint
  $f_2(x) = 4 x_0 - 3 x_1 \le 0$.
- Strictly feasible initial point $x_0 = (-1/2, 1/2)$, initial tightening $\epsilon_0 = 1/4$, and
  nontrivial switch index $K_{\mathrm{switch}} = 5$.
- Verifies `IsSzoSmooth`, `IsStrictlyFeasible`, `IsBoundedSublevel`, uniform `HasLICQAt` across
  the entire feasible set, strict feasibility of all iterates, monotone objective decrease,
  existence of accumulation points, objective convergence, $\epsilon_k \to 0$, KKT accumulation,
  and the explicit strictly complementary KKT minimizer $x^* = (3/5, 4/5)$ with
  $\lambda^* = (1, 2/5)$.

## Main declarations

- `Papers.arxiv_2304_01797.exists_joint_szoLP_fin2_witness`.

## Source correspondence

Instantiates Problem `(1)`, Assumptions 1–4, Definition 1, Algorithm 1,
and Theorems 1–3 from `root.tex` (`arXiv:2304.01797`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2304_01797

section JointWitness

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def witC : R2 := WithLp.toLp 2 ![2, 1]

private noncomputable def witObj (x : R2) : ℝ := ‖x - witC‖ ^ 2

private noncomputable def witCon (i : Fin 2) (x : R2) : ℝ :=
  if i = 0 then ‖x‖ ^ 2 - 1 else 4 * x 0 - 3 * x 1

private noncomputable def witInit : R2 := WithLp.toLp 2 ![-1 / 2, 1 / 2]

private noncomputable def witL : Fin 2 → ℝ := ![3, 6]

private noncomputable def witM : Fin 2 → ℝ := ![3, 1]

private noncomputable def witXStar : R2 := WithLp.toLp 2 ![3 / 5, 4 / 5]

private noncomputable def witLamStar : Fin 2 → ℝ := ![1, 2 / 5]

private lemma witObj_contDiff : ContDiff ℝ 1 witObj := by
  have heq : witObj = fun x : R2 ↦ (x 0 - 2) ^ 2 + (x 1 - 1) ^ 2 :=
    funext fun x ↦ by
      change ‖x - witC‖ ^ 2 = (x 0 - 2) ^ 2 + (x 1 - 1) ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [witC]
  rw [heq]
  have hp0 : ContDiff ℝ 1 (fun z : R2 ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun z : R2 ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((hp0.sub contDiff_const).pow 2).add ((hp1.sub contDiff_const).pow 2)

private lemma witCon_contDiff (i : Fin 2) : ContDiff ℝ 1 (witCon i) := by
  have hp0 : ContDiff ℝ 1 (fun z : R2 ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun z : R2 ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  fin_cases i
  · dsimp
    have heq : witCon 0 = fun x : R2 ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1 :=
      funext fun x ↦ by
        change ‖x‖ ^ 2 - 1 = (x 0) ^ 2 + (x 1) ^ 2 - 1
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [heq]
    exact ((hp0.pow 2).add (hp1.pow 2)).sub contDiff_const
  · change ContDiff ℝ 1 (fun x : R2 ↦ 4 * x 0 - 3 * x 1)
    exact (contDiff_const.mul hp0).sub (contDiff_const.mul hp1)

private lemma witObj_gradient (x : R2) : ∇ witObj x = (2 : ℝ) • (x - witC) :=
  TauCeti.gradient_norm_sq_sub witC x

private lemma witCon_gradient_zero (x : R2) : ∇ (witCon 0) x = (2 : ℝ) • x := by
  have hfun : witCon 0 = fun y : R2 ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + (-1) := by
    ext y
    change ‖y‖ ^ 2 - 1 = (2 : ℝ) / 2 * ‖y‖ ^ 2 + (-1)
    ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add 2 (-1) x]

private lemma witCon_gradient_one (x : R2) :
    ∇ (witCon 1) x = WithLp.toLp 2 ![4, -3] := by
  have hfun : witCon 1 = fun y : R2 ↦ 4 * y 0 - 3 * y 1 := rfl
  rw [hfun]
  have hp0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul (4 : ℝ)
  have hp1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul (3 : ℝ)
  have hgrad : HasGradientAt (fun y : R2 ↦ 4 * y 0 - 3 * y 1) (WithLp.toLp 2 ![4, -3]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hp0.sub hp1).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  exact hgrad.gradient

private lemma wit_norm_le_one {x : R2} (hx : x ∈ feasibleSet witCon) : ‖x‖ ≤ 1 := by
  have h0 : ‖x‖ ^ 2 - 1 ≤ 0 := hx 0
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by linarith
  exact (abs_le_of_sq_le_sq' hsq zero_le_one).2

private lemma wit_zero_mem : (0 : R2) ∈ feasibleSet witCon := fun i ↦ by
  fin_cases i
  · change ‖(0 : R2)‖ ^ 2 - 1 ≤ 0
    simp
  · change 4 * (0 : R2) 0 - 3 * (0 : R2) 1 ≤ 0
    simp

private lemma witInit_strict : IsStrictlyFeasible witCon witInit := fun i ↦ by
  fin_cases i
  · change ‖witInit‖ ^ 2 - 1 < 0
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [witInit, Fin.sum_univ_two]
    norm_num
  · change 4 * witInit 0 - 3 * witInit 1 < 0
    simp [witInit]
    norm_num

private lemma witInit_ne_zero : witInit ≠ (0 : R2) := fun h ↦ by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simp [witInit] at h0

private lemma wit_isSzoSmooth : IsSzoSmooth witObj witCon 10 3 witL witM := by
  have hx₀_mem := witInit_strict.mem_feasibleSet
  have h0_mem := wit_zero_mem
  have hne := witInit_ne_zero
  have hnorm_c : ‖witC‖ ≤ 3 := by
    have hsq : ‖witC‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [witC, Fin.sum_univ_two]
      norm_num
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hlipV₀ : HasLipValueOn witObj 8 (feasibleSet witCon) := fun x hx y hy ↦ by
    have hx1 := wit_norm_le_one hx
    have hy1 := wit_norm_le_one hy
    have hax : ‖x - witC‖ ≤ 4 := (norm_sub_le x witC).trans (by linarith)
    have hay : ‖y - witC‖ ≤ 4 := (norm_sub_le y witC).trans (by linarith)
    have hdiff : ‖x - witC‖ ^ 2 - ‖y - witC‖ ^ 2 =
        (‖x - witC‖ + ‖y - witC‖) * (‖x - witC‖ - ‖y - witC‖) := by ring
    change |‖x - witC‖ ^ 2 - ‖y - witC‖ ^ 2| ≤ 8 * ‖x - y‖
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    have htri : |‖x - witC‖ - ‖y - witC‖| ≤ ‖(x - witC) - (y - witC)‖ :=
      abs_norm_sub_norm_le _ _
    have hsub : (x - witC) - (y - witC) = x - y := by abel
    rw [hsub] at htri
    exact mul_le_mul (by linarith) htri (abs_nonneg _) (by positivity)
  have hlipG₀ : HasLipGradOn witObj 2 (feasibleSet witCon) := fun x _ y _ ↦ by
    rw [witObj_gradient x, witObj_gradient y]
    have hsub : (2 : ℝ) • (x - witC) - (2 : ℝ) • (y - witC) = (2 : ℝ) • (x - y) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hlipV₁ : HasLipValueOn (witCon 0) 2 (feasibleSet witCon) := fun x hx y hy ↦ by
    have hx1 := wit_norm_le_one hx
    have hy1 := wit_norm_le_one hy
    change |(‖x‖ ^ 2 - 1) - (‖y‖ ^ 2 - 1)| ≤ 2 * ‖x - y‖
    have hdiff : (‖x‖ ^ 2 - 1) - (‖y‖ ^ 2 - 1) = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity)
  have hlipG₁ : HasLipGradOn (witCon 0) 2 (feasibleSet witCon) := fun x _ y _ ↦ by
    rw [witCon_gradient_zero x, witCon_gradient_zero y, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  have hlipV₂ : HasLipValueOn (witCon 1) 5 (feasibleSet witCon) := fun x _ y _ ↦ by
    let v : R2 := WithLp.toLp 2 ![4, -3]
    have hv_norm : ‖v‖ = 5 := by
      rw [EuclideanSpace.norm_eq]
      have h25 : ∑ i : Fin 2, ‖v i‖ ^ 2 = 5 ^ 2 := by
        simp only [Fin.sum_univ_two, Fin.isValue, v, Real.norm_eq_abs, sq_abs]
        norm_num
      rw [h25, Real.sqrt_sq (by norm_num)]
    have hdiff : witCon 1 x - witCon 1 y = ⟪v, x - y⟫_ℝ := by
      change (4 * x 0 - 3 * x 1) - (4 * y 0 - 3 * y 1) = ⟪v, x - y⟫_ℝ
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [v]
      ring
    rw [hdiff, ← hv_norm]
    exact abs_real_inner_le_norm v (x - y)
  have hlipG₂ : HasLipGradOn (witCon 1) 0 (feasibleSet witCon) := fun x _ y _ ↦ by
    rw [witCon_gradient_one x, witCon_gradient_one y, sub_self, norm_zero, zero_mul]
  refine ⟨witObj_contDiff, witCon_contDiff, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact IsTightLipValueOn.of_hasLipValueOn_lt (by norm_num) (by norm_num) hlipV₀ (by norm_num)
      hx₀_mem h0_mem hne
  · exact IsTightLipGradOn.of_hasLipGradOn_lt (by norm_num) (by norm_num) hlipG₀ (by norm_num)
      hx₀_mem h0_mem hne
  · fin_cases i
    · exact IsTightLipValueOn.of_hasLipValueOn_lt (by simp [witL]) (by simp [witL]; norm_num)
        hlipV₁ (by simp [witL]; norm_num) hx₀_mem h0_mem hne
    · exact IsTightLipValueOn.of_hasLipValueOn_lt (by simp [witL]) (by simp [witL]; norm_num)
        hlipV₂ (by simp [witL]; norm_num) hx₀_mem h0_mem hne
  · fin_cases i
    · exact IsTightLipGradOn.of_hasLipGradOn_lt (by simp [witM]) (by simp [witM]; norm_num)
        hlipG₁ (by simp [witM]; norm_num) hx₀_mem h0_mem hne
    · exact IsTightLipGradOn.of_hasLipGradOn_lt (by simp [witM]) (by simp [witM])
        hlipG₂ (by simp [witM]) hx₀_mem h0_mem hne

private lemma wit_isBoundedSublevel : IsBoundedSublevel witObj witCon witInit := by
  refine ⟨witObj witInit, ⟨witInit_strict.mem_feasibleSet, le_rfl⟩, ?_⟩
  refine (isBounded_iff_subset_closedBall (0 : R2)).mpr ⟨1, fun y hy ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right]
  exact wit_norm_le_one hy.1

private lemma wit_hasLICQAt {y : R2} (hy : y ∈ feasibleSet witCon) : HasLICQAt witCon y := by
  classical
  rw [hasLICQAt_iff, Fintype.linearIndependent_iff]
  intro c hcsum
  let A := {i : Fin 2 // i ∈ nearActiveSet witCon y 0}
  have hact_zero : ∀ i ∈ nearActiveSet witCon y 0, witCon i y = 0 := fun i hi ↦ by
    have hle := hy i
    have hge : 0 ≤ witCon i y := by simpa [mem_nearActiveSet_iff] using hi
    exact le_antisymm hle hge
  have hne01 : ∀ (h0 : (0 : Fin 2) ∈ nearActiveSet witCon y 0)
      (h1 : (1 : Fin 2) ∈ nearActiveSet witCon y 0), (⟨0, h0⟩ : A) ≠ ⟨1, h1⟩ :=
    fun _ _ h ↦ by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      exact h01 (congrArg Subtype.val h)
  have hc0_eq : ∀ h0 : (0 : Fin 2) ∈ nearActiveSet witCon y 0, c ⟨0, h0⟩ = 0 := fun h0 ↦ by
    have hsum_y : ⟪∑ i : A, c i • ∇ (witCon i.1) y, y⟫_ℝ = 0 := by
      rw [hcsum, inner_zero_left]
    rw [sum_inner] at hsum_y
    have hy_sq : ‖y‖ ^ 2 = 1 := by
      have hz := hact_zero 0 h0
      change ‖y‖ ^ 2 - 1 = 0 at hz
      linarith
    have hterm0 : c ⟨0, h0⟩ * ⟪∇ (witCon 0) y, y⟫_ℝ = 2 * c ⟨0, h0⟩ := by
      rw [witCon_gradient_zero y, real_inner_smul_left, real_inner_self_eq_norm_sq, hy_sq]
      ring
    have hterm1 : ∀ h1 : (1 : Fin 2) ∈ nearActiveSet witCon y 0,
        c ⟨1, h1⟩ * ⟪∇ (witCon 1) y, y⟫_ℝ = 0 := fun h1 ↦ by
      have hz := hact_zero 1 h1
      change 4 * y 0 - 3 * y 1 = 0 at hz
      rw [witCon_gradient_one y, PiLp.inner_apply, Fin.sum_univ_two]
      have hdot : y 0 * 4 + -(y 1 * 3) = 0 := by linarith
      simp [hdot]
    have hval : ∑ i : A, c i * ⟪∇ (witCon i.1) y, y⟫_ℝ = 2 * c ⟨0, h0⟩ := by
      by_cases h1 : (1 : Fin 2) ∈ nearActiveSet witCon y 0
      · have heq : (Finset.univ : Finset A) = {⟨0, h0⟩, ⟨1, h1⟩} := by
          ext ⟨j, hj⟩
          fin_cases j <;> simp
        rw [heq, Finset.sum_pair (hne01 h0 h1), hterm0, hterm1 h1, add_zero]
      · have heq : (Finset.univ : Finset A) = {⟨0, h0⟩} := by
          ext ⟨j, hj⟩
          fin_cases j
          · simp
          · exact absurd hj h1
        rw [heq, Finset.sum_singleton, hterm0]
    simp only [real_inner_smul_left] at hsum_y
    linarith
  have hc1_eq : ∀ h1 : (1 : Fin 2) ∈ nearActiveSet witCon y 0, c ⟨1, h1⟩ = 0 := fun h1 ↦ by
    have hcoord : ∑ i : A, c i * (∇ (witCon i.1) y) 0 = 0 := by
      have h0 := congrFun (congrArg WithLp.ofLp hcsum) 0
      simpa using h0
    have hsum0 : ∑ i : A, c i * (∇ (witCon i.1) y) 0 = 4 * c ⟨1, h1⟩ := by
      by_cases h0 : (0 : Fin 2) ∈ nearActiveSet witCon y 0
      · have heq : (Finset.univ : Finset A) = {⟨0, h0⟩, ⟨1, h1⟩} := by
          ext ⟨j, hj⟩
          fin_cases j <;> simp
        have hzero0 := hc0_eq h0
        rw [heq, Finset.sum_pair (hne01 h0 h1), hzero0, zero_mul, zero_add, witCon_gradient_one]
        simp
        ring
      · have heq : (Finset.univ : Finset A) = {⟨1, h1⟩} := by
          ext ⟨j, hj⟩
          fin_cases j
          · exact absurd hj h0
          · simp
        rw [heq, Finset.sum_singleton, witCon_gradient_one]
        simp
        ring
    linarith
  intro ⟨j, hj⟩
  fin_cases j
  · exact hc0_eq hj
  · exact hc1_eq hj

private lemma wit_kkt_pair :
    IsKKTPair witObj witCon witXStar witLamStar ∧
    ∀ i : Fin 2, i ∈ nearActiveSet witCon witXStar 0 ∧ 0 < witLamStar i := by
  have hfeas : witXStar ∈ feasibleSet witCon := fun i ↦ by
    fin_cases i
    · change ‖witXStar‖ ^ 2 - 1 ≤ 0
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [witXStar, Fin.sum_univ_two]
      norm_num
    · change 4 * witXStar 0 - 3 * witXStar 1 ≤ 0
      simp [witXStar]
      norm_num
  have hact0 : witCon 0 witXStar = 0 := by
    change ‖witXStar‖ ^ 2 - 1 = 0
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [witXStar, Fin.sum_univ_two]
    norm_num
  have hact1 : witCon 1 witXStar = 0 := by
    change 4 * witXStar 0 - 3 * witXStar 1 = 0
    simp [witXStar]
    norm_num
  have hstat_vec : ∇ witObj witXStar + ∑ i : Fin 2, witLamStar i • ∇ (witCon i) witXStar = 0 := by
    rw [Fin.sum_univ_two, witObj_gradient, witCon_gradient_zero, witCon_gradient_one]
    ext j
    fin_cases j <;> simp [witXStar, witC, witLamStar] <;> norm_num
  have hkkt : IsKKTPair witObj witCon witXStar witLamStar := by
    refine ⟨hfeas, fun i ↦ by fin_cases i <;> simp [witLamStar]; norm_num, ?_, ?_⟩
    · rw [hstat_vec, norm_zero]
    · intro i
      fin_cases i <;> simp [hact0, hact1]
  refine ⟨hkkt, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨by simp [mem_nearActiveSet_iff, hact0], by simp [witLamStar]⟩
  · exact ⟨by simp [mem_nearActiveSet_iff, hact1], by simp [witLamStar]⟩

/-- Joint intended-domain non-vacuity witness: constructs a non-degenerate 2D nonlinear
program with curved quadratic constraint $x_0^2 + x_1^2 \le 1$, linear half-space constraint
$4 x_0 \le 3 x_1$, strictly feasible initial point $x_0 = (-1/2, 1/2)$, and switch index
$K_{\mathrm{switch}} = 5$ satisfying all regularity assumptions uniformly across `feasibleSet`,
yielding strictly feasible iterates, global objective and tightening-constant convergence, KKT
accumulation, and a strictly complementary active KKT minimizer $x^* = (3/5, 4/5)$. -/
theorem exists_joint_szoLP_fin2_witness :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ M₀ : ℝ) (L M : Fin 2 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (ε₀ : ℝ) (Kswitch : ℕ),
      IsSzoSmooth f₀ f L₀ M₀ L M ∧
      IsStrictlyFeasible f x₀ ∧
      IsBoundedSublevel f₀ f x₀ ∧
      0 < ε₀ ∧
      0 < Kswitch ∧
      (∀ k : ℕ, IsStrictlyFeasible f
        (iterPoint f₀ f (lMax L) (mMax M₀ M) M Kswitch x₀ ε₀ k)) ∧
      Antitone (fun k : ℕ ↦
        f₀ (iterPoint f₀ f (lMax L) (mMax M₀ M) M Kswitch x₀ ε₀ k)) ∧
      (∃ x_c ∈ feasibleSet f,
        MapClusterPt x_c atTop (iterPoint f₀ f (lMax L) (mMax M₀ M) M Kswitch x₀ ε₀) ∧
        HasLICQAt f x_c ∧
        (∃ lam_c : Fin 2 → ℝ, IsKKTPair f₀ f x_c lam_c) ∧
        Tendsto (fun k : ℕ ↦
          f₀ (iterPoint f₀ f (lMax L) (mMax M₀ M) M Kswitch x₀ ε₀ k))
          atTop (𝓝 (f₀ x_c))) ∧
      Tendsto (iterEps f₀ f (lMax L) (mMax M₀ M) M Kswitch x₀ ε₀) atTop (𝓝 0) ∧
      (∃ xStar : EuclideanSpace ℝ (Fin 2), ∃ lamStar : Fin 2 → ℝ,
        IsKKTPair f₀ f xStar lamStar ∧
        ∀ i : Fin 2, i ∈ nearActiveSet f xStar 0 ∧ 0 < lamStar i) := by
  have hsmooth := wit_isSzoSmooth
  have hx₀ := witInit_strict
  have hbdd := wit_isBoundedSublevel
  have hε₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hconv := tools_for_convergence hsmooth hx₀ hbdd hε₀ 5
  obtain ⟨x_c, hx_c_feas, hx_c_cl⟩ := hconv.2.1
  have hlicq : HasLICQAt witCon x_c := wit_hasLICQAt hx_c_feas
  have hkkt := exists_isKKTPair_of_hasLICQAt hsmooth hx₀ hbdd hε₀ 5 hx_c_cl hlicq
  refine ⟨witObj, witCon, 10, 3, witL, witM, witInit, 1 / 4, 5,
    hsmooth, hx₀, hbdd, hε₀, by norm_num, ?_, hconv.1, ?_, hconv.2.2.2,
    ⟨witXStar, witLamStar, wit_kkt_pair⟩⟩
  · intro k
    exact (szoLPIter_invariant hsmooth hx₀ hε₀ 5 k).2.1
  · exact ⟨x_c, hx_c_feas, hx_c_cl, hlicq, hkkt, hconv.2.2.1 x_c hx_c_cl⟩

end JointWitness

end Papers.arxiv_2304_01797
