module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
   Algorithms", arXiv:2305.10810, https://arxiv.org/abs/2305.10810, DOI:
   https://doi.org/10.1137/23m1573410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10810.Framework

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Geometric Convergence to the Contraction Ball and True Minimizer Neighborhood

Convergence analysis for Byzantine-resilient distributed optimization algorithms in the
$\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ framework from Kananart Kuwaranancharoen and
Shreyas Sundaram, *On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
Algorithms* (`arXiv:2305.10810`):

1. **Reduction rate bound**: `convBeta_mul_sqrt_lt_one_of_hasReduction` proves $\beta \sqrt{\gamma}
   < 1$ under either Type-I or Type-II reduction.
2. **Contraction recursion and convergence radius**: `sup'_norm_sub_center_le_of_contraction`,
   `norm_sub_center_le_of_contraction`, `isBoundedUnder_sup'_norm_sub_center_of_hasReduction`,
   `isBoundedUnder_norm_sub_center_of_hasReduction`, `limsup_sup'_norm_sub_center_le_convRadius`,
   and `limsup_norm_sub_center_le_convRadius`.
3. **Geometric convergence rate to the contraction ball**:
   `exists_sup'_convRate_bigO_of_hasReduction`, `exists_convRate_bigO_of_hasReduction`,
   `exists_convRate_bound_of_hasReduction`, and `prop_convergence`.
4. **Containment of the regular aggregate minimizer**: `globalMin_mem_closedBall_condNumber`,
   `condNumber_mul_le_convRadius_of_typeII`, `globalMin_mem_closedBall_convRadius`, and
   `HasTypeIIReduction.globalMin_mem_closedBall_convRadius`.
5. **Main geometric convergence to the true minimizer neighborhood**:
   `isBoundedUnder_norm_sub_globalMin_of_hasTypeIIReduction`,
   `limsup_norm_sub_globalMin_le_two_convRadius`, `thm_main_convergence`, and
   `thm_main_convergence_bound`.

## Main declarations

* `Papers.arxiv_2305_10810.convBeta_mul_sqrt_lt_one_of_hasReduction`
* `Papers.arxiv_2305_10810.sup'_norm_sub_center_le_of_contraction`,
  `Papers.arxiv_2305_10810.norm_sub_center_le_of_contraction`,
  `Papers.arxiv_2305_10810.isBoundedUnder_sup'_norm_sub_center_of_hasReduction`,
  `Papers.arxiv_2305_10810.isBoundedUnder_norm_sub_center_of_hasReduction`,
  `Papers.arxiv_2305_10810.limsup_sup'_norm_sub_center_le_convRadius`,
  `Papers.arxiv_2305_10810.limsup_norm_sub_center_le_convRadius`
* `Papers.arxiv_2305_10810.exists_sup'_convRate_bigO_of_hasReduction`,
  `Papers.arxiv_2305_10810.exists_convRate_bigO_of_hasReduction`,
  `Papers.arxiv_2305_10810.exists_convRate_bound_of_hasReduction`,
  `Papers.arxiv_2305_10810.prop_convergence`
* `Papers.arxiv_2305_10810.globalMin_mem_closedBall_condNumber`,
  `Papers.arxiv_2305_10810.condNumber_mul_le_convRadius_of_typeII`,
  `Papers.arxiv_2305_10810.globalMin_mem_closedBall_convRadius`
* `Papers.arxiv_2305_10810.limsup_norm_sub_globalMin_le_two_convRadius`,
  `Papers.arxiv_2305_10810.thm_main_convergence`,
  `Papers.arxiv_2305_10810.thm_main_convergence_bound`

## Source correspondence

* `contents/appx-proof_conv.tex`:
  `\label{lem: reduction}` (`convBeta_mul_sqrt_lt_one_of_hasReduction`);
  `\label{appx-lem: convergence}`, `\label{appx eqn: conv thm limit}`
  (`sup'_norm_sub_center_le_of_contraction`, `norm_sub_center_le_of_contraction`,
  `limsup_norm_sub_center_le_convRadius`); `\label{appx-lem: conv rate}`
  (`exists_convRate_bigO_of_hasReduction`, `exists_convRate_bound_of_hasReduction`);
  `\label{appx-lem: true minimizer}` (`globalMin_mem_closedBall_condNumber`,
  `condNumber_mul_le_convRadius_of_typeII`, `globalMin_mem_closedBall_convRadius`).
* `contents/sec-main_results.tex`:
  `\label{prop: convergence}`, `\label{eqn: convergence rate}`
  (`prop_convergence`, `limsup_norm_sub_center_le_convRadius`,
  `exists_convRate_bigO_of_hasReduction`); `\label{thm: main-convergence}`
  (`thm_main_convergence`, `thm_main_convergence_bound`,
  `limsup_norm_sub_globalMin_le_two_convRadius`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2305_10810

/-! ### 1. Reduction rate strict contraction -/

section ReductionRate

variable {V : Type*} {d : ℕ} [NeZero d] {reg : Finset V}

/-- Under standing strong convexity and smoothness on nonempty `reg` (`d ≠ 0`), either Type-I or
Type-II reduction implies `convBeta α (minStrongConvex reg hreg μ) * √γ < 1`. -/
theorem convBeta_mul_sqrt_lt_one_of_hasReduction (hreg : reg.Nonempty)
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) :
    convBeta α (minStrongConvex reg hreg μ) * √γ < 1 :=
  hred.convBeta_mul_sqrt_lt_one
    (minStrongConvex_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).mu_pos)
    (minStrongConvex_le_maxLip hreg hconv)

end ReductionRate

/-! ### 2. States contraction recursion and convergence radius -/

section ContractionConvergence

variable {V : Type*} {d : ℕ} [NeZero d] {reg : Finset V}
  {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
  {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
  {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}

private lemma norm_sub_center_step_le_of_contraction (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hcont : HasStatesContraction reg hreg x xTilde xc γ c)
    (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L) (k : ℕ) {i : V} (hi : i ∈ reg) :
    ‖x (k + 1) i - xc‖ ≤
      convBeta α (minStrongConvex reg hreg μ) * √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) +
        convBeta α (minStrongConvex reg hreg μ) * c k +
        centerRadius reg hreg xc (localMin f) * √(α * maxLip reg hreg L) := by
  set μTilde := minStrongConvex reg hreg μ
  set LTilde := maxLip reg hreg L
  set rc := centerRadius reg hreg xc (localMin f)
  set u := xTilde k i
  set g := gradient (f i) u
  set xStar := localMin f i
  have hfi := satisfiesAsmConvex_iff.1 hconv i hi
  have hL_pos : 0 < LTilde :=
    maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos
  have hμL : μTilde ≤ LTilde := minStrongConvex_le_maxLip hreg hconv
  have hαLTilde : α * LTilde ≤ 1 :=
    (mul_le_mul_of_nonneg_right hαL hL_pos.le).trans_eq (one_div_mul_cancel hL_pos.ne')
  have hαLi : α * L i ≤ 1 := (mul_le_mul_of_nonneg_left (le_maxLip hreg L hi) hα0.le).trans hαLTilde
  have hαμTilde : α * μTilde ≤ 1 := (mul_le_mul_of_nonneg_left hμL hα0.le).trans hαLTilde
  have hstep : x (k + 1) i - xc = (u - xc) - α • g := by
    rw [isRedGrafGradStep_iff.1 hgrad k i hi, sub_right_comm]
  have hexp : ‖x (k + 1) i - xc‖ ^ 2 =
      ‖u - xc‖ ^ 2 + 2 * α * ⟪g, xc - u⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, real_inner_smul_right,
      show ⟪u - xc, g⟫_ℝ = -⟪g, xc - u⟫_ℝ by rw [real_inner_comm, ← inner_neg_right]; congr 1; abel,
      norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]; ring
  have hsc : f i u + ⟪g, xc - u⟫_ℝ + μ i / 2 * ‖u - xc‖ ^ 2 ≤ f i xc := by
    simpa only [norm_sub_rev xc u] using
      hfi.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt (hfi.hasFDerivAt u) xc
  have hmin := isMinOn_localMin hconv hi
  have hgrad_sq : ‖g‖ ^ 2 ≤ 2 * L i * (f i u - f i xStar) :=
    hfi.hasLipschitzGrad.norm_grad_sq_le_two_mul_sub_of_isMin hmin u
  have hquad_xc : f i xc - f i xStar ≤ L i / 2 * ‖xc - xStar‖ ^ 2 :=
    hfi.hasLipschitzGrad.sub_le_half_mul_norm_sub_sq_of_isMin hmin xc
  have hdrop : 0 ≤ 2 * α * (1 - α * L i) * (f i u - f i xStar) :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hα0.le) (sub_nonneg.2 hαLi))
      (sub_nonneg.2 (hmin (mem_univ u)))
  have hxc_rc : ‖xc - xStar‖ ^ 2 ≤ rc ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_centerRadius hreg xc (localMin f) hi) 2
  have hμ_le : (1 - α * μ i) * ‖u - xc‖ ^ 2 ≤ (1 - α * μTilde) * ‖u - xc‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (minStrongConvex_le hreg μ hi) hα0.le) 1)
      (sq_nonneg _)
  have hLi_rc : α * L i * ‖xc - xStar‖ ^ 2 ≤ α * LTilde * rc ^ 2 :=
    (mul_le_mul_of_nonneg_left hxc_rc (mul_nonneg hα0.le hfi.lip_pos.le)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_maxLip hreg L hi) hα0.le) (sq_nonneg rc))
  have hsq_simp : ‖x (k + 1) i - xc‖ ^ 2 ≤
      (1 - α * μTilde) * ‖u - xc‖ ^ 2 + α * LTilde * rc ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : ⟪g, xc - u⟫_ℝ ≤ f i xc - f i u - μ i / 2 * ‖u - xc‖ ^ 2)
      (mul_nonneg two_pos.le hα0.le)
    have h2 := mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg α)
    have h3 := mul_le_mul_of_nonneg_left hquad_xc (mul_nonneg two_pos.le hα0.le)
    linarith
  let M : ℝ := reg.sup' hreg (fun j ↦ ‖x k j - xc‖)
  have hu_le : ‖u - xc‖ ≤ √γ * M + c k := hcont.bound k hi
  let A : ℝ := convBeta α μTilde * (√γ * M + c k)
  let B : ℝ := rc * √(α * LTilde)
  have hA_nn : 0 ≤ A := mul_nonneg (convBeta_nonneg α μTilde) ((norm_nonneg _).trans hu_le)
  have hB_nn : 0 ≤ B := mul_nonneg (centerRadius_nonneg hreg xc (localMin f)) (Real.sqrt_nonneg _)
  have hsq_AB : ‖x (k + 1) i - xc‖ ^ 2 ≤ (A + B) ^ 2 := by
    have hA_sq : (1 - α * μTilde) * ‖u - xc‖ ^ 2 ≤ A ^ 2 := by
      dsimp only [A]; rw [mul_pow, convBeta_sq hαμTilde]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le 2)
        (sub_nonneg.2 hαμTilde)
    have hB_sq : α * LTilde * rc ^ 2 = B ^ 2 := by
      dsimp only [B]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hα0.le hL_pos.le), mul_comm]
    nlinarith [mul_nonneg hA_nn hB_nn]
  exact ((sq_le_sq₀ (norm_nonneg _) (add_nonneg hA_nn hB_nn)).1 hsq_AB).trans_eq
    (by dsimp only [A, B]; ring)

/-- Supremum finite-time distance bound around the contraction center `xc` under strong
convexity/smoothness, constant-step $\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ gradient
updates with `0 < α ≤ 1 / maxLip reg hreg L`, and `(xc, γ, c)`-states contraction. -/
theorem sup'_norm_sub_center_le_of_contraction (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hcont : HasStatesContraction reg hreg x xTilde xc γ c)
    (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L) (k : ℕ) :
    reg.sup' hreg (fun s ↦ ‖x k s - xc‖) ≤
      (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ k * reg.sup' hreg (fun s ↦ ‖x 0 s - xc‖) +
        convBeta α (minStrongConvex reg hreg μ) *
          ∑ s ∈ Finset.range k, (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ s * c (k - s - 1) +
        centerRadius reg hreg xc (localMin f) * √(α * maxLip reg hreg L) *
          ∑ s ∈ Finset.range k, (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ s := by
  set β := convBeta α (minStrongConvex reg hreg μ)
  set r := β * √γ
  set d0 := centerRadius reg hreg xc (localMin f) * √(α * maxLip reg hreg L)
  have hr_nn : 0 ≤ r := mul_nonneg (convBeta_nonneg _ _) (Real.sqrt_nonneg _)
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep_sup : reg.sup' hreg (fun s ↦ ‖x (k + 1) s - xc‖) ≤
        r * reg.sup' hreg (fun s ↦ ‖x k s - xc‖) + β * c k + d0 :=
      Finset.sup'_le hreg _ fun i hi ↦
        norm_sub_center_step_le_of_contraction hreg hconv hgrad hcont hα0 hαL k hi
    have hmul_ih := mul_le_mul_of_nonneg_left ih hr_nn
    have hsum_c : ∑ s ∈ Finset.range (k + 1), r ^ s * c (k + 1 - s - 1) =
        r * (∑ s ∈ Finset.range k, r ^ s * c (k - s - 1)) + c k := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel,
        Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring
    have hsum_r : ∑ s ∈ Finset.range (k + 1), r ^ s = r * (∑ s ∈ Finset.range k, r ^ s) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ pow_succ' r s
    rw [hsum_c, hsum_r, pow_succ']; linarith

/-- Pointwise finite-time distance bound around the contraction center `xc` for every regular agent
`i ∈ reg` and iteration `k : ℕ` under strong convexity/smoothness, constant-step
$\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ gradient updates with
`0 < α ≤ 1 / maxLip reg hreg L`, and `(xc, γ, c)`-states contraction. -/
theorem norm_sub_center_le_of_contraction (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hcont : HasStatesContraction reg hreg x xTilde xc γ c)
    (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L) (k : ℕ) {i : V} (hi : i ∈ reg) :
    ‖x k i - xc‖ ≤
      (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ k * reg.sup' hreg (fun s ↦ ‖x 0 s - xc‖) +
        convBeta α (minStrongConvex reg hreg μ) *
          ∑ s ∈ Finset.range k, (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ s * c (k - s - 1) +
        centerRadius reg hreg xc (localMin f) * √(α * maxLip reg hreg L) *
          ∑ s ∈ Finset.range k, (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ s :=
  (Finset.le_sup' (fun s ↦ ‖x k s - xc‖) hi).trans
    (sup'_norm_sub_center_le_of_contraction hreg hconv hgrad hcont hα0 hαL k)

private lemma tendsto_contraction_rhs (hreg : reg.Nonempty) (hconv : SatisfiesAsmConvex reg μ L f)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ k * reg.sup' hreg (fun s ↦ ‖x 0 s - xc‖) +
          convBeta α (minStrongConvex reg hreg μ) *
            ∑ s ∈ Finset.range k,
              (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ s * c (k - s - 1) +
          centerRadius reg hreg xc (localMin f) * √(α * maxLip reg hreg L) *
            ∑ s ∈ Finset.range k, (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ s)
      Filter.atTop
      (𝓝 (convRadius (centerRadius reg hreg xc (localMin f)) α
        (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ)) := by
  set μTilde := minStrongConvex reg hreg μ
  set LTilde := maxLip reg hreg L
  set rc := centerRadius reg hreg xc (localMin f)
  set β := convBeta α μTilde
  set r := β * √γ
  have hr_nn : 0 ≤ r := mul_nonneg (convBeta_nonneg _ _) (Real.sqrt_nonneg _)
  have hr_lt : r < 1 := convBeta_mul_sqrt_lt_one_of_hasReduction hreg hconv hred
  have hgeom : HasSum (fun s : ℕ ↦ r ^ s) ((1 - r)⁻¹) := hasSum_geometric_of_lt_one hr_nn hr_lt
  have ht1 : Filter.Tendsto (fun k : ℕ ↦ r ^ k * reg.sup' hreg (fun s ↦ ‖x 0 s - xc‖))
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const _
  let convSum : ℕ → ℝ := fun k ↦ ∑ s ∈ Finset.range k, r ^ s * c (k - s - 1)
  have ht2_shift : Filter.Tendsto (fun m : ℕ ↦ convSum (m + 1)) Filter.atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ convSum (m + 1)) = cauchyConv c (fun s ↦ r ^ s) := by
      ext m; rw [cauchyConv_comm, cauchyConv_def]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [show m + 1 - s - 1 = m - s by omega]
    rw [heq]
    exact tendsto_cauchyConv_zero_of_nonneg hred.hasStatesContraction.tendsto_zero
      (fun s ↦ pow_nonneg hr_nn s) (hgeom.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have ht2 : Filter.Tendsto (fun k : ℕ ↦ β * convSum k) Filter.atTop (𝓝 0) := by
    simpa using ((Filter.tendsto_add_atTop_iff_nat (f := convSum) 1).1 ht2_shift).const_mul β
  have ht3 : Filter.Tendsto (fun k : ℕ ↦ rc * √(α * LTilde) * ∑ s ∈ Finset.range k, r ^ s)
      Filter.atTop (𝓝 (convRadius rc α LTilde μTilde γ)) := by
    rw [convRadius_def, div_eq_mul_inv]
    exact hgeom.tendsto_sum_nat.const_mul (rc * √(α * LTilde))
  simpa [convSum] using (ht1.add ht2).add ht3

/-- Under `SatisfiesAsmConvex`, `IsRedGrafGradStep`, and `HasReduction`, the worst-case regular
distance `k ↦ reg.sup' hreg (fun s ↦ ‖x k s - xc‖)` is bounded above at infinity. -/
theorem isBoundedUnder_sup'_norm_sub_center_of_hasReduction (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ reg.sup' hreg (fun s ↦ ‖x k s - xc‖)) := by
  have hμ : 0 < minStrongConvex reg hreg μ :=
    minStrongConvex_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).mu_pos
  exact (tendsto_contraction_rhs hreg hconv hred).isBoundedUnder_le.mono_le
    (Filter.Eventually.of_forall fun k ↦
      sup'_norm_sub_center_le_of_contraction hreg hconv hgrad hred.hasStatesContraction
        (hred.alpha_pos hμ) hred.alpha_le_inv k)

/-- Under `SatisfiesAsmConvex`, `IsRedGrafGradStep`, and `HasReduction`, every regular agent's
distance `k ↦ ‖x k i - xc‖` (`i ∈ reg`) is bounded above at infinity. -/
theorem isBoundedUnder_norm_sub_center_of_hasReduction (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) {i : V} (hi : i ∈ reg) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖x k i - xc‖) :=
  (isBoundedUnder_sup'_norm_sub_center_of_hasReduction hreg hconv hgrad hred).mono_le
    (Filter.Eventually.of_forall fun k ↦ Finset.le_sup' (fun s ↦ ‖x k s - xc‖) hi)

/-- Asymptotic `limsup` bound on the worst-case regular distance to `xc` under `HasReduction`:
`limsup_k sup_{s ∈ reg} ‖x k s - xc‖ ≤ convRadius rc α LTilde μTilde γ`. -/
theorem limsup_sup'_norm_sub_center_le_convRadius (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) :
    Filter.limsup (fun k ↦ reg.sup' hreg (fun s ↦ ‖x k s - xc‖)) Filter.atTop ≤
      convRadius (centerRadius reg hreg xc (localMin f)) α
        (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ := by
  have hμ : 0 < minStrongConvex reg hreg μ :=
    minStrongConvex_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).mu_pos
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ reg.sup' hreg (fun s ↦ ‖x k s - xc‖)) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun k ↦
        (norm_nonneg _).trans (Finset.le_sup' (fun s ↦ ‖x k s - xc‖) hreg.choose_spec))⟩
  have hrhs := tendsto_contraction_rhs hreg hconv hred
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun k ↦
    sup'_norm_sub_center_le_of_contraction hreg hconv hgrad hred.hasStatesContraction
      (hred.alpha_pos hμ) hred.alpha_le_inv k) hcobdd hrhs.isBoundedUnder_le).trans_eq
    hrhs.limsup_eq

/-- Asymptotic `limsup` bound on each regular agent's distance to `xc` under `HasReduction`:
for every `i ∈ reg`, `limsup_k ‖x k i - xc‖ ≤ convRadius rc α LTilde μTilde γ`. -/
theorem limsup_norm_sub_center_le_convRadius (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) {i : V} (hi : i ∈ reg) :
    Filter.limsup (fun k ↦ ‖x k i - xc‖) Filter.atTop ≤
      convRadius (centerRadius reg hreg xc (localMin f)) α
        (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖x k i - xc‖) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
  exact (Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun k ↦ Finset.le_sup' (fun s ↦ ‖x k s - xc‖) hi)
    hcobdd (isBoundedUnder_sup'_norm_sub_center_of_hasReduction hreg hconv hgrad hred)).trans
    (limsup_sup'_norm_sub_center_le_convRadius hreg hconv hgrad hred)

end ContractionConvergence

/-! ### 3. Geometric convergence rate to the contraction ball -/

section ConvergenceRate

private lemma exists_nonneg_global_bound_of_isBigO_pow {e : ℕ → ℝ} {q : ℝ} (hq : 0 < q)
    (he : e =O[Filter.atTop] (fun k ↦ q ^ k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, e k ≤ C * q ^ k := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.1 he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hC₀
  let C : ℝ := max (max C₀ 0) (∑ j ∈ Finset.range N, |e j| / q ^ j)
  refine ⟨C, (le_max_right C₀ 0).trans (le_max_left _ _), fun k ↦ (le_abs_self (e k)).trans ?_⟩
  by_cases hk : N ≤ k
  · have h1 := hN k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq.le k)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ 0).trans (le_max_left _ _)) (pow_nonneg hq.le k))
  · push Not at hk
    have hle : |e k| / q ^ k ≤ ∑ j ∈ Finset.range N, |e j| / q ^ j :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg hq.le j))
        (Finset.mem_range.2 hk)
    exact (div_le_iff₀ (pow_pos hq k)).1 (hle.trans (le_max_right _ _))

variable {V : Type*} {d : ℕ} [NeZero d] {reg : Finset V}
  {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
  {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
  {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}

/-- Supremum geometric convergence rate to the contraction ball under `HasReduction` when
`c =O[atTop] (ξ ^ ·)` with `0 < ξ < 1` and `ξ ≠ convBeta α μTilde * √γ`, producing a nonnegative
`O((max (convBeta α μTilde * √γ) ξ)^k)` sequence uniformly bounding all regular agents. -/
theorem exists_sup'_convRate_bigO_of_hasReduction (hreg : reg.Nonempty) {ξ : ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c)
    (hc : c =O[Filter.atTop] (fun k ↦ ξ ^ k)) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hne : ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ) :
    max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ < 1 ∧
      ∃ e : ℕ → ℝ, (∀ k : ℕ, 0 ≤ e k) ∧
        e =O[Filter.atTop] (fun k ↦ (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) ^ k) ∧
        ∀ k : ℕ, reg.sup' hreg (fun i ↦ ‖x k i - xc‖) ≤
          convRadius (centerRadius reg hreg xc (localMin f)) α
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ + e k := by
  set μTilde := minStrongConvex reg hreg μ
  set LTilde := maxLip reg hreg L
  set rc := centerRadius reg hreg xc (localMin f)
  set β := convBeta α μTilde
  set r := β * √γ
  have hμ : 0 < μTilde :=
    minStrongConvex_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).mu_pos
  have hr_nn : 0 ≤ r := mul_nonneg (convBeta_nonneg _ _) (Real.sqrt_nonneg _)
  have hr_lt : r < 1 := convBeta_mul_sqrt_lt_one_of_hasReduction hreg hconv hred
  let M₀ : ℝ := reg.sup' hreg (fun s ↦ ‖x 0 s - xc‖)
  have hM₀_nn : 0 ≤ M₀ :=
    (norm_nonneg _).trans (Finset.le_sup' (fun s ↦ ‖x 0 s - xc‖) hreg.choose_spec)
  let e : ℕ → ℝ := fun k ↦ r ^ k * M₀ + β * |∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s)|
  have he_nn : ∀ k : ℕ, 0 ≤ e k := fun k ↦
    add_nonneg (mul_nonneg (pow_nonneg hr_nn k) hM₀_nn)
      (mul_nonneg (convBeta_nonneg _ _) (abs_nonneg _))
  have he1 : (fun k : ℕ ↦ r ^ k * M₀) =O[Filter.atTop] (fun k ↦ (max r ξ) ^ k) := by
    refine Asymptotics.IsBigO.of_bound M₀ (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr_nn k) hM₀_nn),
      abs_of_nonneg (pow_nonneg (le_max_of_le_left hr_nn) k), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn (le_max_left r ξ) k) hM₀_nn
  have he2 : (fun k : ℕ ↦ β * |∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s)|) =O[Filter.atTop]
      (fun k ↦ (max r ξ) ^ k) :=
    ((isBigO_geom_conv hr_nn hξ0 hne.symm hc).norm_left).const_mul_left β
  refine ⟨max_lt hr_lt hξ1, e, he_nn, he1.add he2, fun k ↦ ?_⟩
  have hsup := sup'_norm_sub_center_le_of_contraction hreg hconv hgrad hred.hasStatesContraction
    (hred.alpha_pos hμ) hred.alpha_le_inv k
  have hgeom_le : rc * √(α * LTilde) * ∑ s ∈ Finset.range k, r ^ s ≤
      convRadius rc α LTilde μTilde γ := by
    rw [convRadius_def]
    have hsum_le : ∑ s ∈ Finset.range k, r ^ s ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ (sub_pos.2 hr_lt)]; nlinarith [geom_sum_mul r k, pow_nonneg hr_nn k]
    exact (mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg (centerRadius_nonneg hreg xc (localMin f)) (Real.sqrt_nonneg _))).trans_eq
      (by ring)
  have hconv_le : β * ∑ s ∈ Finset.range k, r ^ s * c (k - s - 1) ≤
      β * |∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s)| := by
    rw [show (∑ s ∈ Finset.range k, r ^ s * c (k - s - 1)) =
      ∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s) from
      Finset.sum_congr rfl fun s _ ↦ by rw [Nat.sub_right_comm]]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (convBeta_nonneg _ _)
  dsimp only [e, M₀]; linarith

/-- Geometric convergence rate in Big-O form around `xc` under `HasReduction` when
`c =O[atTop] (ξ ^ ·)` with `0 < ξ < 1` and `ξ ≠ convBeta α μTilde * √γ`. -/
theorem exists_convRate_bigO_of_hasReduction (hreg : reg.Nonempty) {ξ : ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c)
    (hc : c =O[Filter.atTop] (fun k ↦ ξ ^ k)) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hne : ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ) :
    max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ < 1 ∧
      ∃ e : ℕ → ℝ,
        e =O[Filter.atTop] (fun k ↦ (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) ^ k) ∧
        ∀ k : ℕ, ∀ i ∈ reg, ‖x k i - xc‖ ≤
          convRadius (centerRadius reg hreg xc (localMin f)) α
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ + e k := by
  obtain ⟨hrate, e, _, he_bigO, he_sup⟩ :=
    exists_sup'_convRate_bigO_of_hasReduction hreg hconv hgrad hred hc hξ0 hξ1 hne
  exact ⟨hrate, e, he_bigO, fun k i hi ↦
    (Finset.le_sup' (fun j ↦ ‖x k j - xc‖) hi).trans (he_sup k)⟩

/-- Explicit non-asymptotic `C ≥ 0` geometric convergence bound around `xc` under `HasReduction`
when `c =O[atTop] (ξ ^ ·)` with `0 < ξ < 1` and `ξ ≠ convBeta α μTilde * √γ`. -/
theorem exists_convRate_bound_of_hasReduction (hreg : reg.Nonempty) {ξ : ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c)
    (hc : c =O[Filter.atTop] (fun k ↦ ξ ^ k)) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hne : ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ) :
    max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ < 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ i ∈ reg, ‖x k i - xc‖ ≤
        convRadius (centerRadius reg hreg xc (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ +
          C * (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) ^ k := by
  obtain ⟨hrate, e, he_bigO, he_le⟩ :=
    exists_convRate_bigO_of_hasReduction hreg hconv hgrad hred hc hξ0 hξ1 hne
  obtain ⟨C, hC0, hCe⟩ := exists_nonneg_global_bound_of_isBigO_pow
    (hξ0.trans_le (le_max_right _ _)) he_bigO
  exact ⟨hrate, C, hC0, fun k i hi ↦ (he_le k i hi).trans (add_le_add_right (hCe k) _)⟩

/-- Combined convergence to the contraction ball `closedBall xc R^*` under `HasReduction`:
(1) for every `i ∈ reg`, `‖x k i - xc‖` is bounded above at infinity with `limsup ≤ R^*`, and
(2) whenever `c =O[atTop] (ξ ^ ·)` with `0 < ξ < 1` and `ξ ≠ convBeta α μTilde * √γ`, the states
converge geometrically at rate `max (convBeta α μTilde * √γ) ξ < 1` in both Big-O and explicit
`C ≥ 0` forms. -/
theorem prop_convergence (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) :
    (∀ i ∈ reg, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖x k i - xc‖) ∧
        Filter.limsup (fun k ↦ ‖x k i - xc‖) Filter.atTop ≤
          convRadius (centerRadius reg hreg xc (localMin f)) α
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ) ∧
      ∀ {ξ : ℝ}, c =O[Filter.atTop] (fun k ↦ ξ ^ k) → 0 < ξ → ξ < 1 →
        ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ →
        max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ < 1 ∧
          (∃ e : ℕ → ℝ,
            e =O[Filter.atTop]
              (fun k ↦ (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) ^ k) ∧
            ∀ k : ℕ, ∀ i ∈ reg, ‖x k i - xc‖ ≤
              convRadius (centerRadius reg hreg xc (localMin f)) α
                (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ + e k) ∧
          (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ i ∈ reg, ‖x k i - xc‖ ≤
            convRadius (centerRadius reg hreg xc (localMin f)) α
              (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ +
              C * (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) ^ k) :=
  ⟨fun _ hi ↦ ⟨isBoundedUnder_norm_sub_center_of_hasReduction hreg hconv hgrad hred hi,
      limsup_norm_sub_center_le_convRadius hreg hconv hgrad hred hi⟩,
    fun hc hξ0 hξ1 hne ↦
      let ⟨hrate, hbigO⟩ :=
        exists_convRate_bigO_of_hasReduction hreg hconv hgrad hred hc hξ0 hξ1 hne
      ⟨hrate, hbigO,
        (exists_convRate_bound_of_hasReduction hreg hconv hgrad hred hc hξ0 hξ1 hne).2⟩⟩

end ConvergenceRate

/-! ### 4. Containment of the regular aggregate minimizer -/

section TrueMinimizerContainment

/-- In the Type-II parameter regime (`0 ≤ rc`, `0 < μTilde ≤ LTilde`, `1 ≤ γ`,
`(1 / μTilde) * (1 - 1 / γ) < α ≤ 1 / LTilde`), the condition-number-scaled radius
`(LTilde / μTilde) * rc` does not exceed `convRadius rc α LTilde μTilde γ`. -/
theorem condNumber_mul_le_convRadius_of_typeII {rc α LTilde μTilde γ : ℝ}
    (hrc : 0 ≤ rc) (hμ : 0 < μTilde) (hμL : μTilde ≤ LTilde) (hγ1 : 1 ≤ γ)
    (hα_lo : (1 / μTilde) * (1 - 1 / γ) < α) (hα_hi : α ≤ 1 / LTilde) :
    (LTilde / μTilde) * rc ≤ convRadius rc α LTilde μTilde γ := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ1
  have hα_pos : 0 < α := (mul_nonneg (one_div_nonneg.2 hμ.le)
    (sub_nonneg.2 (div_le_one_of_le₀ hγ1 hγ_pos.le))).trans_lt hα_lo
  have hL_pos : 0 < LTilde := hμ.trans_le hμL
  have hαL_le1 : α * LTilde ≤ 1 :=
    (mul_le_mul_of_nonneg_right hα_hi hL_pos.le).trans_eq (one_div_mul_cancel hL_pos.ne')
  have hαμ_le1 : α * μTilde ≤ 1 := (mul_le_mul_of_nonneg_left hμL hα_pos.le).trans hαL_le1
  have hr_lt1 : convBeta α μTilde * √γ < 1 := by
    have h1 : 1 - 1 / γ < α * μTilde := by
      have hm := mul_lt_mul_of_pos_left hα_lo hμ
      rwa [← mul_assoc, mul_one_div_cancel hμ.ne', one_mul, mul_comm μTilde α] at hm
    have h2 : γ * (1 - α * μTilde) < 1 := by
      have hm := mul_lt_mul_of_pos_left (by linarith : 1 - α * μTilde < 1 / γ) hγ_pos
      rwa [mul_one_div_cancel hγ_pos.ne'] at hm
    exact (sq_lt_sq₀ (mul_nonneg (convBeta_nonneg _ _) (Real.sqrt_nonneg _)) zero_le_one).1
      (by rw [mul_pow, convBeta_sq hαμ_le1, Real.sq_sqrt hγ_pos.le]; linarith)
  have hden1_pos : 0 < 1 - convBeta α μTilde * √γ := sub_pos.2 hr_lt1
  have hden0_pos : 0 < 1 - convBeta α μTilde := sub_pos.2 (convBeta_lt_one hα_pos hμ)
  have hγ_ge1 : convBeta α μTilde ≤ convBeta α μTilde * √γ :=
    le_mul_of_one_le_right (convBeta_nonneg _ _)
      ((Real.le_sqrt zero_le_one hγ_pos.le).2 (by simpa using hγ1))
  have hstep1 : (rc * √(α * LTilde)) / (1 - convBeta α μTilde) ≤
      convRadius rc α LTilde μTilde γ := by
    rw [convRadius_def]
    exact div_le_div_of_nonneg_left (mul_nonneg hrc (Real.sqrt_nonneg _)) hden1_pos (by linarith)
  refine le_trans ?_ hstep1
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hμ hden0_pos]
  have h1_sub_le : 1 - convBeta α μTilde ≤ α * μTilde := by
    have hprod : (1 - convBeta α μTilde) * (1 + convBeta α μTilde) = α * μTilde := by
      calc (1 - convBeta α μTilde) * (1 + convBeta α μTilde) = 1 - convBeta α μTilde ^ 2 := by ring
        _ = α * μTilde := by rw [convBeta_sq hαμ_le1]; ring
    nlinarith [convBeta_nonneg α μTilde]
  have hαL_le_sqrt : α * LTilde ≤ √(α * LTilde) := by
    calc α * LTilde = √(α * LTilde) * √(α * LTilde) :=
          (Real.mul_self_sqrt (mul_nonneg hα_pos.le hL_pos.le)).symm
      _ ≤ √(α * LTilde) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hαL_le1) (Real.sqrt_nonneg _)
      _ = √(α * LTilde) := mul_one _
  calc LTilde * rc * (1 - convBeta α μTilde)
      ≤ LTilde * rc * (α * μTilde) :=
        mul_le_mul_of_nonneg_left h1_sub_le (mul_nonneg hL_pos.le hrc)
    _ = (rc * (α * LTilde)) * μTilde := by ring
    _ ≤ (rc * √(α * LTilde)) * μTilde :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαL_le_sqrt hrc) hμ.le

section MinimizerBall

variable {V : Type*} {d : ℕ} [NeZero d] {reg : Finset V}
  {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Under `SatisfiesAsmConvex` on nonempty `reg` (`d ≠ 0`), for every center `xc`, the global
minimizer `globalMin reg f` of the regular aggregate objective lies in the condition-number-scaled
ball `Metric.closedBall xc ((maxLip reg hreg L / minStrongConvex reg hreg μ) * rc)`. -/
theorem globalMin_mem_closedBall_condNumber (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (xc : EuclideanSpace ℝ (Fin d)) :
    globalMin reg f ∈ Metric.closedBall xc
      ((maxLip reg hreg L / minStrongConvex reg hreg μ) *
        centerRadius reg hreg xc (localMin f)) := by
  set x := globalMin reg f
  set μTilde := minStrongConvex reg hreg μ
  set LTilde := maxLip reg hreg L
  set rc := centerRadius reg hreg xc (localMin f)
  have hμ_pos : 0 < μTilde :=
    minStrongConvex_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).mu_pos
  have hL_pos : 0 < LTilde :=
    maxLip_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).lip_pos
  have hμL : μTilde ≤ LTilde := minStrongConvex_le_maxLip hreg hconv
  have hrc_nn : 0 ≤ rc := centerRadius_nonneg hreg xc (localMin f)
  have hratio_pos : 0 < μTilde / LTilde := div_pos hμ_pos hL_pos
  have hratio_le1 : μTilde / LTilde ≤ 1 := (div_le_one hL_pos).2 hμL
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra! hgt
  have hrc_lt_uxc : rc < ‖x - xc‖ :=
    (le_mul_of_one_le_left hrc_nn ((one_le_div hμ_pos).2 hμL)).trans_lt hgt
  have huxc_pos : 0 < ‖x - xc‖ := hrc_nn.trans_lt hrc_lt_uxc
  have huxc_ne : x - xc ≠ 0 := norm_ne_zero_iff.1 huxc_pos.ne'
  have hinner_pos : ∀ i ∈ reg, 0 < ⟪gradient (f i) x, x - xc⟫_ℝ := fun i hi ↦ by
    have hfi := satisfiesAsmConvex_iff.1 hconv i hi
    set xi := localMin f i
    set gi := gradient (f i) x
    have hx_xi_pos : 0 < ‖x - xi‖ := by
      have htri : ‖x - xc‖ ≤ ‖x - xi‖ + ‖xi - xc‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x - xi) (xi - xc)
      linarith [norm_sub_center_le_centerRadius hreg xc (localMin f) hi]
    have hsc_inner : μ i * ‖x - xi‖ ^ 2 ≤ ⟪gi, x - xi⟫_ℝ := by
      have hsc := (strongConvexOn_iff_inner_grad_sub_ge hfi.hasFDerivAt).1 hfi.strongConvexOn x xi
      rwa [gradient_localMin_eq_zero hconv hi, sub_zero] at hsc
    have hgi_lb : μ i * ‖x - xi‖ ≤ ‖gi‖ :=
      le_of_mul_le_mul_right
        (by simpa [sq, mul_assoc] using hsc_inner.trans (real_inner_le_norm gi (x - xi))) hx_xi_pos
    have hgi_pos : 0 < ‖gi‖ := (mul_pos hfi.mu_pos hx_xi_pos).trans_le hgi_lb
    have hgi_ub : ‖gi‖ ≤ L i * ‖x - xi‖ := by
      have hlip := hfi.lipschitz_grad x (localMin f i)
      rw [gradient_localMin_eq_zero hconv hi, sub_zero] at hlip
      exact hlip
    have hcos_ge : μTilde / LTilde ≤ Real.cos (InnerProductGeometry.angle gi (x - xi)) := by
      have h1 : μTilde / LTilde ≤ μ i / L i := (div_le_div_iff₀ hL_pos hfi.lip_pos).2
        (mul_le_mul (minStrongConvex_le hreg μ hi) (le_maxLip hreg L hi)
          hfi.lip_pos.le hfi.mu_pos.le)
      have h2 : μ i / L i ≤ ⟪gi, x - xi⟫_ℝ / (‖gi‖ * ‖x - xi‖) := by
        rw [div_le_div_iff₀ hfi.lip_pos (mul_pos hgi_pos hx_xi_pos)]
        have hmul_ub := mul_le_mul_of_nonneg_right hgi_ub hx_xi_pos.le
        nlinarith [hfi.mu_pos, hfi.lip_pos]
      rw [InnerProductGeometry.cos_angle]; exact h1.trans h2
    have hang_grad : InnerProductGeometry.angle gi (x - xi) ≤ Real.arccos (μTilde / LTilde) := by
      rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg gi (x - xi))
        (InnerProductGeometry.angle_le_pi gi (x - xi))]
      exact Real.arccos_le_arccos hcos_ge
    have hang_sub : InnerProductGeometry.angle (x - xc) (x - xi) <
        Real.arcsin (μTilde / LTilde) := by
      rcases hrc_nn.eq_or_lt with hrc0 | hrc_pos
      · have hxi_eq : xi = xc := (sub_eq_zero.1 (norm_le_zero_iff.1
          (hrc0 ▸ norm_sub_le_centerRadius hreg xc (localMin f) hi))).symm
        rw [hxi_eq, InnerProductGeometry.angle_self huxc_ne, ← Real.arcsin_zero]
        exact Real.arcsin_lt_arcsin (by norm_num) hratio_pos hratio_le1
      · have huv : ‖(x - xc) - (x - xi)‖ ≤ rc := by
          rw [sub_sub_sub_cancel_left]
          exact norm_sub_center_le_centerRadius hreg xc (localMin f) hi
        have harc := (angle_sub_le_arcsin_div hrc_nn huv hrc_lt_uxc).2.2
        have hquot_lt : rc / ‖x - xc‖ < μTilde / LTilde := by
          rw [div_lt_div_iff₀ huxc_pos hL_pos]
          have hm := (div_lt_iff₀ hμ_pos).1 (by rwa [mul_comm, mul_div_assoc', mul_comm rc] at hgt)
          linarith
        exact harc.trans_lt (Real.arcsin_lt_arcsin (by linarith [div_nonneg hrc_nn huxc_pos.le])
          hquot_lt hratio_le1)
    have hang_tot : InnerProductGeometry.angle gi (x - xc) < Real.pi / 2 := by
      have htri := InnerProductGeometry.angle_le_angle_add_angle gi (x - xi) (x - xc)
      rw [InnerProductGeometry.angle_comm (x - xi) (x - xc)] at htri
      linarith [Real.arccos_eq_pi_div_two_sub_arcsin (μTilde / LTilde)]
    have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle gi (x - xc)) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, InnerProductGeometry.angle_nonneg gi (x - xc)], hang_tot⟩
    rwa [InnerProductGeometry.cos_angle, div_pos_iff_of_pos_right (mul_pos hgi_pos huxc_pos)]
      at hcos_pos
  have hsum_pos : 0 < ∑ i ∈ reg, ⟪gradient (f i) x, x - xc⟫_ℝ := Finset.sum_pos hinner_pos hreg
  rw [← sum_inner, sum_gradient_globalMin_eq_zero hreg hconv, inner_zero_left] at hsum_pos
  exact lt_irrefl 0 hsum_pos

/-- Under `SatisfiesAsmConvex` on nonempty `reg` (`d ≠ 0`), when `1 ≤ γ` and
`(1 / minStrongConvex reg hreg μ) * (1 - 1 / γ) < α ≤ 1 / maxLip reg hreg L`, the regular
aggregate minimizer `globalMin reg f` lies inside `Metric.closedBall xc R^*`. -/
theorem globalMin_mem_closedBall_convRadius (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (xc : EuclideanSpace ℝ (Fin d)) {α γ : ℝ} (hγ1 : 1 ≤ γ)
    (hα_lo : (1 / minStrongConvex reg hreg μ) * (1 - 1 / γ) < α)
    (hα_hi : α ≤ 1 / maxLip reg hreg L) :
    globalMin reg f ∈ Metric.closedBall xc
      (convRadius (centerRadius reg hreg xc (localMin f)) α
        (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ) :=
  Metric.closedBall_subset_closedBall
    (condNumber_mul_le_convRadius_of_typeII (centerRadius_nonneg hreg xc (localMin f))
      (minStrongConvex_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).mu_pos)
      (minStrongConvex_le_maxLip hreg hconv) hγ1 hα_lo hα_hi)
    (globalMin_mem_closedBall_condNumber hreg hconv xc)

/-- Under `SatisfiesAsmConvex` and `HasTypeIIReduction` on nonempty `reg` (`d ≠ 0`),
`globalMin reg f` lies inside the convergence ball `Metric.closedBall xc R^*`. -/
theorem HasTypeIIReduction.globalMin_mem_closedBall_convRadius {hreg : reg.Nonempty} {α : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}
    (hred : HasTypeIIReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c)
    (hconv : SatisfiesAsmConvex reg μ L f) :
    globalMin reg f ∈ Metric.closedBall xc
      (convRadius (centerRadius reg hreg xc (localMin f)) α
        (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ) := by
  rcases hasTypeIIReduction_iff.1 hred with ⟨_, hγ1, _, hα_lo, hα_hi⟩
  exact Papers.arxiv_2305_10810.globalMin_mem_closedBall_convRadius hreg hconv xc hγ1 hα_lo hα_hi

end MinimizerBall

end TrueMinimizerContainment

/-! ### 5. Main convergence theorem to the true minimizer neighborhood -/

section MainConvergence

private lemma norm_sub_le_add_norm_sub {d : ℕ} (a b y : EuclideanSpace ℝ (Fin d)) :
    ‖a - y‖ ≤ ‖a - b‖ + ‖b - y‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - y)

variable {V : Type*} {d : ℕ} [NeZero d] {reg : Finset V}
  {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
  {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
  {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}

/-- Under `SatisfiesAsmConvex`, `IsRedGrafGradStep`, and `HasTypeIIReduction`, each regular agent's
distance `k ↦ ‖x k i - globalMin reg f‖` (`i ∈ reg`) is bounded above at infinity. -/
theorem isBoundedUnder_norm_sub_globalMin_of_hasTypeIIReduction (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasTypeIIReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) {i : V} (hi : i ∈ reg) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖x k i - globalMin reg f‖) := by
  obtain ⟨M, hM⟩ := isBoundedUnder_norm_sub_center_of_hasReduction hreg hconv hgrad
    (hasReduction_iff.2 (Or.inr hred)) hi
  rw [Filter.eventually_map] at hM
  exact ⟨M + ‖xc - globalMin reg f‖, Filter.eventually_map.2 (hM.mono fun k hk ↦
    (norm_sub_le_add_norm_sub _ xc _).trans (add_le_add_left hk _))⟩

/-- Under `SatisfiesAsmConvex`, `IsRedGrafGradStep`, and `HasTypeIIReduction`, for every regular
agent `i ∈ reg`, `limsup_k ‖x k i - globalMin reg f‖ ≤ 2 * R^*`. -/
theorem limsup_norm_sub_globalMin_le_two_convRadius (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasTypeIIReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) {i : V} (hi : i ∈ reg) :
    Filter.limsup (fun k ↦ ‖x k i - globalMin reg f‖) Filter.atTop ≤
      2 * convRadius (centerRadius reg hreg xc (localMin f)) α
        (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ := by
  set RStar := convRadius (centerRadius reg hreg xc (localMin f)) α
    (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ
  have hmem := hred.globalMin_mem_closedBall_convRadius hconv
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
  have hred' : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c := hasReduction_iff.2 (Or.inr hred)
  have hbdd := isBoundedUnder_norm_sub_center_of_hasReduction hreg hconv hgrad hred' hi
  have hlim := limsup_norm_sub_center_le_convRadius hreg hconv hgrad hred' hi
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ ‖x k i - globalMin reg f‖) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := Filter.eventually_lt_of_limsup_lt (hlim.trans_lt (lt_add_of_pos_right RStar hε)) hbdd
  exact Filter.limsup_le_of_le hcobdd (hev.mono fun k hk ↦ by
    linarith [norm_sub_le_add_norm_sub (x k i) xc (globalMin reg f)])

/-- **Main geometric convergence theorem (Big-O form)**: under `SatisfiesAsmConvex`,
`IsRedGrafGradStep`, and `HasTypeIIReduction` on nonempty `reg` (`d ≠ 0`), if
`c =O[atTop] (ξ ^ ·)` with `0 < ξ < 1` and `ξ ≠ convBeta α μTilde * √γ`, then the regular states
converge geometrically (`max (convBeta α μTilde * √γ) ξ < 1`) to the `2 * R^*`-ball around
`globalMin reg f`. -/
theorem thm_main_convergence (hreg : reg.Nonempty) {ξ : ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasTypeIIReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c)
    (hc : c =O[Filter.atTop] (fun k ↦ ξ ^ k)) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hne : ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ) :
    max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ < 1 ∧
      ∃ e : ℕ → ℝ,
        e =O[Filter.atTop] (fun k ↦ (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) ^ k) ∧
        ∀ k : ℕ, ∀ i ∈ reg, ‖x k i - globalMin reg f‖ ≤
          2 * convRadius (centerRadius reg hreg xc (localMin f)) α
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ + e k := by
  have hmem := hred.globalMin_mem_closedBall_convRadius hconv
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
  obtain ⟨hrate, e, he_bigO, he_le⟩ := exists_convRate_bigO_of_hasReduction hreg hconv hgrad
    (hasReduction_iff.2 (Or.inr hred)) hc hξ0 hξ1 hne
  exact ⟨hrate, e, he_bigO, fun k i hi ↦ by
    linarith [norm_sub_le_add_norm_sub (x k i) xc (globalMin reg f), he_le k i hi]⟩

/-- **Main geometric convergence theorem (explicit `C ≥ 0` form)**: under `SatisfiesAsmConvex`,
`IsRedGrafGradStep`, and `HasTypeIIReduction` on nonempty `reg` (`d ≠ 0`), if
`c =O[atTop] (ξ ^ ·)` with `0 < ξ < 1` and `ξ ≠ convBeta α μTilde * √γ`, then there exists `C ≥ 0`
such that `‖x k i - globalMin reg f‖ ≤ 2 * R^* + C * (max (convBeta α μTilde * √γ) ξ) ^ k` for all
`k : ℕ` and `i ∈ reg`. -/
theorem thm_main_convergence_bound (hreg : reg.Nonempty) {ξ : ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasTypeIIReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c)
    (hc : c =O[Filter.atTop] (fun k ↦ ξ ^ k)) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hne : ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ) :
    max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ < 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ i ∈ reg, ‖x k i - globalMin reg f‖ ≤
        2 * convRadius (centerRadius reg hreg xc (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ +
          C * (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) ^ k := by
  obtain ⟨hrate, e, he_bigO, he_le⟩ := thm_main_convergence hreg hconv hgrad hred hc hξ0 hξ1 hne
  obtain ⟨C, hC0, hCe⟩ := exists_nonneg_global_bound_of_isBigO_pow
    (hξ0.trans_le (le_max_right _ _)) he_bigO
  exact ⟨hrate, C, hC0, fun k i hi ↦ (he_le k i hi).trans (add_le_add_right (hCe k) _)⟩

end MainConvergence

end Papers.arxiv_2305_10810
