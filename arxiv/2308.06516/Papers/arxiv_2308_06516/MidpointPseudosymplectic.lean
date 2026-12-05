module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert I McLachlan, "Runge--Kutta methods
   determined from extended phase space methods for Hamiltonian systems", arXiv:2308.06516,
   https://arxiv.org/abs/2308.06516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Dynamics.Flow.OfLipschitz
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Papers.arxiv_2308_06516.MidpointProjection

/-!
# Pseudosymplecticity and Pseudosymmetry of the Midpoint Projection Method

Formalization of the pseudosymplecticity and pseudosymmetry orders in Proposition 1
(`extendedrk.tex` lines 99–110) of Robert I McLachlan, *"Runge--Kutta methods determined from
extended phase space methods for Hamiltonian systems"*, `arXiv:2308.06516v1`.

For any $s$-stage symmetric leapfrog composition $\Psi_h = \prod_{i=1}^s \Phi_{\alpha_i h}$ of
classical order $p$, we prove:
1. **Pseudosymplecticity of order $2p + 1$** (`isBigO_omega_fderiv_midpointProjectedStep`):
   $\varphi_h^* \Omega - \Omega = \mathcal{O}(h^{2p+2})$, yielding orders $k = 5, 9, 9$ for
   $s = 1$ ($\alpha_1 = 1$), $s = 3$ (Yoshida triple jump), and $s = 5$ (Suzuki 5-stage);
2. **Pseudosymmetry of order $2p + 1$** (`isBigO_midpointProjectedStep_comp_neg`):
   $\varphi_h \circ \varphi_{-h} - \mathrm{id} = \mathcal{O}(h^{2p+2})$, with orders $k = 5, 9, 9$
   for the same three methods.

## Main declarations

- `Papers.arxiv_2308_06516.isBigO_omega_fderiv_midpointProjectedStep`,
  `Papers.arxiv_2308_06516.isBigO_omega_fderiv_midpointProjectedStep_one`,
  `Papers.arxiv_2308_06516.isBigO_omega_fderiv_midpointProjectedStep_yoshidaTriple`,
  `Papers.arxiv_2308_06516.isBigO_omega_fderiv_midpointProjectedStep_suzukiFive`:
  pseudosymplecticity of order $2p + 1$ (and specifically $5, 9, 9$).
- `Papers.arxiv_2308_06516.isBigO_midpointProjectedStep_comp_neg`,
  `Papers.arxiv_2308_06516.isBigO_midpointProjectedStep_comp_neg_one`,
  `Papers.arxiv_2308_06516.isBigO_midpointProjectedStep_comp_neg_yoshidaTriple`,
  `Papers.arxiv_2308_06516.isBigO_midpointProjectedStep_comp_neg_suzukiFive`:
  pseudosymmetry of order $2p + 1$ (and specifically $5, 9, 9$).

## Source correspondence

- `arXiv:2308.06516v1` (`extendedrk.tex`, Section 2, Proposition 1,
  lines 99–110): all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Topology

namespace Papers.arxiv_2308_06516

section PseudosymplecticAndPseudosymmetric
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

private lemma exists_smooth_local_flow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : E → E} (hg : ContDiff ℝ ∞ g) (x₀ : E) :
    ∃ (φ : ℝ → E → E) (r δ : ℝ),
      0 < r ∧ 0 < δ ∧
      (∀ n : ℕ, ContDiff ℝ (n + 1) (Function.uncurry φ)) ∧
      (∀ x : E, φ 0 x = x) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        deriv (fun τ ↦ φ τ x) t = g (φ t x)) ∧
      (∀ (L : E →L[ℝ] E), (∀ x : E, ‖L x‖ = ‖x‖) → L x₀ = x₀ →
        (∀ x : E, g (L x) = L (g x)) → ∀ (t : ℝ) (x : E), φ t (L x) = L (φ t x)) := by
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := χ₀.toFun
  have hρ_cd : ContDiff ℝ ∞ ρ := χ₀.contDiff
  obtain ⟨M_ρ, hM_ρ⟩ :=
    ((hρ_cd.fderiv_right (m := 1) (by simp)).differentiable
      (by simp)).continuous.norm.bddAbove_range_of_hasCompactSupport
      ((χ₀.hasCompactSupport.fderiv (𝕜 := ℝ)).norm)
  let C_ρ : ℝ := max M_ρ 0
  have hC_ρ_nonneg : 0 ≤ C_ρ := le_max_right _ _
  have hρ_deriv_bound : ∀ t : ℝ, |deriv ρ t| ≤ C_ρ := fun t ↦ by
    have hmem : ‖fderiv ℝ ρ t‖ ∈ Set.range (fun s : ℝ ↦ ‖fderiv ℝ ρ s‖) := ⟨t, rfl⟩
    rw [← Real.norm_eq_abs]
    calc
      ‖deriv ρ t‖ ≤ ‖fderiv ℝ ρ t‖ := by
        have hd : deriv ρ t = fderiv ℝ ρ t 1 :=
          (((hρ_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.hasDerivAt).deriv
        rw [hd]
        simpa using (fderiv ℝ ρ t).le_opNorm (1 : ℝ)
      _ ≤ M_ρ := hM_ρ hmem
      _ ≤ C_ρ := le_max_left _ _
  have hcont_g_all : Continuous (fun x : E ↦ ‖g x‖) := hg.continuous.norm
  have hcont_dg_all : Continuous (fun x : E ↦ ‖fderiv ℝ g x‖) :=
    ((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp)).continuous.norm
  have hcont_g : ContinuousAt (fun x : E ↦ ‖g x‖) x₀ := hcont_g_all.continuousAt
  have hcont_dg : ContinuousAt (fun x : E ↦ ‖fderiv ℝ g x‖) x₀ := hcont_dg_all.continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_g.tendsto.eventually (Iio_mem_nhds (lt_add_one ‖g x₀‖)))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_dg.tendsto.eventually (Iio_mem_nhds (lt_add_one ‖fderiv ℝ g x₀‖)))
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  let q : E → ℝ := fun x ↦ (r⁻¹) ^ 2 * ‖x - x₀‖ ^ 2
  have hq_cd : ContDiff ℝ ∞ q :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  let gLoc : E → E := fun x ↦ ρ (q x) • g x
  have hgLoc_cd : ContDiff ℝ ∞ gLoc := (hρ_cd.comp hq_cd).smul hg
  let C_g : ℝ := ‖g x₀‖ + 1
  let C_dg : ℝ := ‖fderiv ℝ g x₀‖ + 1
  let C_b : ℝ := C_ρ * (2 * r⁻¹) * C_g + C_dg
  have hC_b_nonneg : 0 ≤ C_b := by positivity
  have hderiv_bound : ∀ x : E, ‖fderiv ℝ gLoc x‖ ≤ C_b := by
    intro x
    by_cases hx : r < dist x x₀
    · have hopen : IsOpen {y : E | r < dist y x₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hev0 : gLoc =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        have hqy : (1 : ℝ) ≤ dist (q y) 0 := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          have hyr : r < ‖y - x₀‖ := by simpa [dist_eq_norm] using hy
          have h1 : 1 < r⁻¹ * ‖y - x₀‖ := (one_lt_inv_mul₀ hr_pos).mpr hyr
          nlinarith [sq_nonneg (r⁻¹ * ‖y - x₀‖ - 1)]
        simp [gLoc, ρ, χ₀.zero_of_le_dist hqy]
      rw [hev0.fderiv_eq]; simp [hC_b_nonneg]
    · have hle_r : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using not_lt.mp hx
      have hq_deriv : ‖fderiv ℝ q x‖ ≤ 2 * r⁻¹ := by
        have hsq_d : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2)
            ((2 : ℝ) • (innerSL ℝ (x - x₀))) x := by
          simpa [two_smul] using ((hasFDerivAt_id x).sub_const x₀).norm_sq
        have hq_d : HasFDerivAt q ((r⁻¹) ^ 2 • ((2 : ℝ) • (innerSL ℝ (x - x₀)))) x :=
          HasFDerivAt.const_smul hsq_d ((r⁻¹) ^ 2)
        rw [hq_d.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg zero_le_two, innerSL_apply_norm]
        calc
          (r⁻¹) ^ 2 * (2 * ‖x - x₀‖) ≤ (r⁻¹) ^ 2 * (2 * r) := by gcongr
          _ = 2 * r⁻¹ := by field_simp [hr_pos.ne']
      have hρq_d : HasFDerivAt (fun y : E ↦ ρ (q y))
          (deriv ρ (q x) • fderiv ℝ q x) x :=
        ((hρ_cd.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt x
          ((hq_cd.differentiable (by simp)).differentiableAt.hasFDerivAt)
      have hg_d : HasFDerivAt g (fderiv ℝ g x) x :=
        ((hg.differentiable (by simp)).differentiableAt).hasFDerivAt
      have hgLoc_d : HasFDerivAt gLoc
          (ρ (q x) • fderiv ℝ g x + (deriv ρ (q x) • fderiv ℝ q x).smulRight (g x)) x :=
        hρq_d.smul hg_d
      rw [hgLoc_d.fderiv]
      have hgx : ‖g x‖ ≤ C_g := by
        by_cases hlt_r : dist x x₀ < r
        · exact (hr₁_sub (hlt_r.trans_le (min_le_left _ _))).le
        · have heq_r : dist x x₀ = r := le_antisymm (not_lt.mp hx) (not_lt.mp hlt_r)
          have hseq : Filter.Tendsto
              (fun n : ℕ ↦ x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (x - x₀)) Filter.atTop (𝓝 x) := by
            have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) := by
              have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
                tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
              exact tendsto_inv_atTop_zero.comp h1
            have h1 : Filter.Tendsto
                (fun n : ℕ ↦ x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (x - x₀))
                Filter.atTop (𝓝 (x₀ + ((1 : ℝ) - 0) • (x - x₀))) :=
              (tendsto_const_nhds (x := x₀)).add
                (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul
                  (tendsto_const_nhds (x := x - x₀)))
            simpa using h1
          have hlt_seq : ∀ n : ℕ, dist (x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (x - x₀)) x₀ < r := by
            intro n
            have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
            have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (sub_pos.mpr hinv_lt), ← dist_eq_norm, heq_r]
            nlinarith
          exact le_of_tendsto (hcont_g_all.continuousAt.tendsto.comp hseq)
            (Filter.Eventually.of_forall fun n ↦
              (hr₁_sub ((hlt_seq n).trans_le (min_le_left _ _))).le)
      have hdgx : ‖fderiv ℝ g x‖ ≤ C_dg := by
        by_cases hlt_r : dist x x₀ < r
        · exact (hr₂_sub (hlt_r.trans_le (min_le_right _ _))).le
        · have heq_r : dist x x₀ = r := le_antisymm (not_lt.mp hx) (not_lt.mp hlt_r)
          have hseq : Filter.Tendsto
              (fun n : ℕ ↦ x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (x - x₀)) Filter.atTop (𝓝 x) := by
            have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) := by
              have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
                tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
              exact tendsto_inv_atTop_zero.comp h1
            have h1 : Filter.Tendsto
                (fun n : ℕ ↦ x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (x - x₀))
                Filter.atTop (𝓝 (x₀ + ((1 : ℝ) - 0) • (x - x₀))) :=
              (tendsto_const_nhds (x := x₀)).add
                (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul
                  (tendsto_const_nhds (x := x - x₀)))
            simpa using h1
          have hlt_seq : ∀ n : ℕ, dist (x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (x - x₀)) x₀ < r := by
            intro n
            have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
            have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (sub_pos.mpr hinv_lt), ← dist_eq_norm, heq_r]
            nlinarith
          exact le_of_tendsto (hcont_dg_all.continuousAt.tendsto.comp hseq)
            (Filter.Eventually.of_forall fun n ↦
              (hr₂_sub ((hlt_seq n).trans_le (min_le_right _ _))).le)
      have hρ_le1 : |ρ (q x)| ≤ 1 := by
        rw [abs_of_nonneg χ₀.nonneg]
        exact χ₀.le_one
      calc
        ‖ρ (q x) • fderiv ℝ g x + (deriv ρ (q x) • fderiv ℝ q x).smulRight (g x)‖
            ≤ ‖ρ (q x) • fderiv ℝ g x‖ +
                ‖(deriv ρ (q x) • fderiv ℝ q x).smulRight (g x)‖ := norm_add_le _ _
        _ ≤ |ρ (q x)| * ‖fderiv ℝ g x‖ + (|deriv ρ (q x)| * ‖fderiv ℝ q x‖) * ‖g x‖ := by
              rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul,
                Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * C_dg + (C_ρ * (2 * r⁻¹)) * C_g := by
              have h1 : |deriv ρ (q x)| * ‖fderiv ℝ q x‖ ≤ C_ρ * (2 * r⁻¹) :=
                mul_le_mul (hρ_deriv_bound (q x)) hq_deriv (norm_nonneg _) hC_ρ_nonneg
              exact add_le_add
                (mul_le_mul hρ_le1 hdgx (norm_nonneg _) zero_le_one)
                (mul_le_mul h1 hgx (norm_nonneg _) (by positivity))
        _ = C_b := by dsimp only [C_b]; ring
  have hlip : LipschitzWith C_b.toNNReal gLoc := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ ((hgLoc_cd.differentiable (by simp)).differentiableAt))
      (fun u _ ↦ hderiv_bound u) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.coe_toNNReal C_b hC_b_nonneg] using hm
  let φ : ℝ → E → E := fun t x ↦ TauCeti.flowOfLipschitz gLoc hlip t x
  have hφ_cont : Continuous (Function.uncurry φ) :=
    (TauCeti.flowOfLipschitz gLoc hlip).continuous continuous_fst continuous_snd
  have hcont_at : ContinuousAt (Function.uncurry φ) (0, x₀) := hφ_cont.continuousAt
  obtain ⟨δ_prod, hδp_pos, hδp_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_at.tendsto.eventually
      (Metric.ball_mem_nhds (Function.uncurry φ (0, x₀)) (half_pos hr_pos)))
  let r' : ℝ := min (r / 4) (δ_prod / 2)
  let δ : ℝ := δ_prod / 2
  refine ⟨φ, r', δ, lt_min (by positivity) (half_pos hδp_pos), half_pos hδp_pos,
    fun n ↦ TauCeti.contDiff_flowOfLipschitz n gLoc hlip (hgLoc_cd.of_le (by simp)),
    fun x ↦ congrFun ((TauCeti.flowOfLipschitz gLoc hlip).map_zero) x, ?_, ?_⟩
  · intro x hx t ht
    have hball : φ t x ∈ Metric.ball x₀ (r / 2) := by
      have hp : dist (t, x) (0, x₀) < δ_prod := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨(Metric.mem_ball.mp ht).trans_le (half_lt_self hδp_pos).le,
          (Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (half_lt_self hδp_pos).le)⟩
      have h0 := hδp_sub hp
      change φ t x ∈ Metric.ball (φ 0 x₀) (r / 2) at h0
      have hφ0x0 : φ 0 x₀ = x₀ := congrFun ((TauCeti.flowOfLipschitz gLoc hlip).map_zero) x₀
      rwa [hφ0x0] at h0
    have hd : deriv (fun τ ↦ φ τ x) t = gLoc (φ t x) :=
      (TauCeti.hasDerivAt_flowOfLipschitz hlip x t).deriv
    have hg_eq : gLoc (φ t x) = g (φ t x) := by
      have hcl : dist (φ t x) x₀ ≤ r / 2 := (Metric.mem_ball.mp hball).le
      have hq_le : dist (q (φ t x)) 0 ≤ 1 / 4 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have hnorm_le : ‖φ t x - x₀‖ ≤ r / 2 := by simpa [dist_eq_norm] using hcl
        have h1 : 0 ≤ r⁻¹ * ‖φ t x - x₀‖ := by positivity
        have h2 : r⁻¹ * ‖φ t x - x₀‖ ≤ 1 / 2 := by
          calc
            r⁻¹ * ‖φ t x - x₀‖ ≤ r⁻¹ * (r / 2) := by gcongr
            _ = 1 / 2 := by field_simp [hr_pos.ne']
        calc
          (r⁻¹) ^ 2 * ‖φ t x - x₀‖ ^ 2 = (r⁻¹ * ‖φ t x - x₀‖) ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
          _ = 1 / 4 := by norm_num
      simp [gLoc, ρ, χ₀.one_of_mem_closedBall (Metric.mem_closedBall.mpr hq_le)]
    rw [hd, hg_eq]
  · intro L hL_norm hLx₀ hLg t x
    have hqL : ∀ y : E, q (L y) = q y := fun y ↦ by
      dsimp only [q]
      have hsub : L y - x₀ = L (y - x₀) := by rw [map_sub, hLx₀]
      rw [hsub, hL_norm]
    have hgLocL : ∀ y : E, gLoc (L y) = L (gLoc y) := fun y ↦ by
      dsimp only [gLoc]
      rw [hqL, hLg, map_smul]
    let γ : ℝ → E := fun τ ↦ L (φ τ x)
    have hγ0 : γ 0 = L x := by
      dsimp only [γ]
      have h0 : φ 0 x = x := congrFun ((TauCeti.flowOfLipschitz gLoc hlip).map_zero) x
      rw [h0]
    have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (gLoc (γ τ)) τ := fun τ ↦ by
      have hd1 : HasDerivAt (fun s ↦ φ s x) (gLoc (φ τ x)) τ :=
        TauCeti.hasDerivAt_flowOfLipschitz hlip x τ
      have hd2 : HasDerivAt γ (L (gLoc (φ τ x))) τ := L.hasFDerivAt.comp_hasDerivAt τ hd1
      rwa [← hgLocL (φ τ x)] at hd2
    have huniq := TauCeti.eq_flowOfLipschitz hlip hγ_deriv t
    rw [hγ0] at huniq
    exact huniq.symm

/-- **Pseudosymplecticity of Order `2 * p + 1` (`extendedrk.tex` Proposition 1 part 2)**: if
`f : Z → Z` is $C^\infty$ and infinitesimally `Ω`-symplectic on an open set `U` and the `s`-stage
duplicated leapfrog composition has global smooth local order `p`, then `midpointProjectedStep f α`
preserves `Ω` up to `\mathcal{O}(h ^ ((2 * p + 1) + 1))` at every `z₀ ∈ U`. -/
theorem isBigO_omega_fderiv_midpointProjectedStep {Ω : Z →L[ℝ] Z →L[ℝ] ℝ}
    {U : Set Z} (hU : IsOpen U) {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    (hsymp : ∀ y ∈ U, ∀ ξ η : Z, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    {p : ℕ} {α : List ℝ}
    (hΨ_ord : SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) p
      (SymmetricComposition.composeStep (duplicatedLeapfrog f) α))
    {z₀ : Z} (hz₀ : z₀ ∈ U) (ξ η : Z) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦
        Ω (fderiv ℝ (midpointProjectedStep f α h) z₀ ξ)
          (fderiv ℝ (midpointProjectedStep f α h) z₀ η) - Ω ξ η)
      (fun h : ℝ ↦ h ^ ((2 * p + 1) + 1)) := by
  obtain ⟨hφ_cd, hδ_cd⟩ := contDiff_midpointProjectedAndRemainder hf α
  obtain ⟨φLoc, r, δ, hr_pos, hδ_pos, hφLoc_cd, hφLoc0, hφLoc_ode, _⟩ :=
    exists_smooth_local_flow hf z₀
  have hδ_big_ball : ∀ z ∈ Metric.ball z₀ r,
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ midpointRemainderStep f α h z)
        (fun h ↦ h ^ (p + 1)) := by
    intro z hz
    have hcurve_cd : ∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ (fun t ↦ φLoc t z) u := by
      refine ⟨Set.univ, Filter.univ_mem, ?_⟩
      rw [contDiffOn_univ]
      exact contDiff_infty.mpr fun n ↦
        ((hφLoc_cd n).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hcurve_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun τ ↦ φLoc τ z) t = f (φLoc t z) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
      exact hφLoc_ode z hz t ht
    exact (isBigO_midpointProjectedAndRemainder_of_order hΨ_ord hcurve_cd (hφLoc0 z)
      hcurve_ode).2
  have hDδ_big : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦ fderiv ℝ (midpointRemainderStep f α h) z₀) (fun h ↦ h ^ (p + 1)) :=
    SymmetricComposition.isBigO_fderiv_of_isBigO_smooth hδ_cd Metric.isOpen_ball
      (Metric.mem_ball_self hr_pos) hδ_big_ball
  have hDδ_ξ : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦ fderiv ℝ (midpointRemainderStep f α h) z₀ ξ) (fun h ↦ h ^ (p + 1)) :=
    ((ContinuousLinearMap.apply ℝ Z ξ).isBigO_comp _ _).trans hDδ_big
  have hDδ_η : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦ fderiv ℝ (midpointRemainderStep f α h) z₀ η) (fun h ↦ h ^ (p + 1)) :=
    ((ContinuousLinearMap.apply ℝ Z η).isBigO_comp _ _).trans hDδ_big
  let Ψ : ℝ → (Z × Z) → (Z × Z) := SymmetricComposition.composeStep (duplicatedLeapfrog f) α
  have hΨ_cd := contDiff_composeStep_duplicatedLeapfrog hf α
  have hΨ_symp := eventually_doubledSymplecticForm_fderiv_composeStep hU hf hsymp α hz₀
  have hdiff_id : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
      Ω (fderiv ℝ (midpointProjectedStep f α h) z₀ ξ)
        (fderiv ℝ (midpointProjectedStep f α h) z₀ η) - Ω ξ η =
      Ω (fderiv ℝ (midpointRemainderStep f α h) z₀ ξ)
        (fderiv ℝ (midpointRemainderStep f α h) z₀ η) := by
    filter_upwards [hΨ_symp] with h hh
    have hdiag_fn : (fun z : Z ↦ Ψ h (z, z)) = fun z : Z ↦
        (midpointProjectedStep f α h z + midpointRemainderStep f α h z,
          midpointProjectedStep f α h z - midpointRemainderStep f α h z) :=
      funext fun z ↦ composeStep_diag_eq_add_sub f α h z
    have hd_lhs : HasFDerivAt (fun z : Z ↦ Ψ h (z, z))
        ((fderiv ℝ (Ψ h) (z₀, z₀)).comp
          ((ContinuousLinearMap.id ℝ Z).prod (ContinuousLinearMap.id ℝ Z))) z₀ := by
      have hΨh_cd : ContDiff ℝ ∞ (Ψ h) := hΨ_cd.comp (contDiff_const.prodMk contDiff_id)
      have hΨh_diff : DifferentiableAt ℝ (Ψ h) (z₀, z₀) :=
        (hΨh_cd.differentiable (by simp)).differentiableAt
      have hdiag_d : HasFDerivAt (fun z : Z ↦ (z, z))
          ((ContinuousLinearMap.id ℝ Z).prod (ContinuousLinearMap.id ℝ Z)) z₀ :=
        (hasFDerivAt_id z₀).prodMk (hasFDerivAt_id z₀)
      exact HasFDerivAt.comp (f := fun z : Z ↦ (z, z)) (g := Ψ h) z₀
        hΨh_diff.hasFDerivAt hdiag_d
    have hd_rhs : HasFDerivAt (fun z : Z ↦
        (midpointProjectedStep f α h z + midpointRemainderStep f α h z,
          midpointProjectedStep f α h z - midpointRemainderStep f α h z))
        ((fderiv ℝ (midpointProjectedStep f α h) z₀ +
            fderiv ℝ (midpointRemainderStep f α h) z₀).prod
          (fderiv ℝ (midpointProjectedStep f α h) z₀ -
            fderiv ℝ (midpointRemainderStep f α h) z₀)) z₀ := by
      have hφh_cd : ContDiff ℝ ∞ (midpointProjectedStep f α h) :=
        hφ_cd.comp (contDiff_const.prodMk contDiff_id)
      have hφh_diff : DifferentiableAt ℝ (midpointProjectedStep f α h) z₀ :=
        (hφh_cd.differentiable (by simp)).differentiableAt
      have hδh_cd : ContDiff ℝ ∞ (midpointRemainderStep f α h) :=
        hδ_cd.comp (contDiff_const.prodMk contDiff_id)
      have hδh_diff : DifferentiableAt ℝ (midpointRemainderStep f α h) z₀ :=
        (hδh_cd.differentiable (by simp)).differentiableAt
      exact (hφh_diff.hasFDerivAt.add hδh_diff.hasFDerivAt).prodMk
        (hφh_diff.hasFDerivAt.sub hδh_diff.hasFDerivAt)
    rw [hdiag_fn] at hd_lhs
    have hclm_eq := hd_lhs.unique hd_rhs
    have hvec : ∀ v : Z, fderiv ℝ (Ψ h) (z₀, z₀) (v, v) =
        (fderiv ℝ (midpointProjectedStep f α h) z₀ v +
          fderiv ℝ (midpointRemainderStep f α h) z₀ v,
          fderiv ℝ (midpointProjectedStep f α h) z₀ v -
          fderiv ℝ (midpointRemainderStep f α h) z₀ v) := fun v ↦ by
      have h0 := congrArg (fun L : Z →L[ℝ] Z × Z ↦ L v) hclm_eq
      simpa using h0
    have h0 := hh (ξ, ξ) (η, η)
    rw [hvec ξ, hvec η, doubledSymplecticForm_diag_diag] at h0
    simp only [doubledSymplecticForm_apply, map_add, map_sub, add_apply, sub_apply] at h0
    linarith
  have hprod_big : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦
        Ω (fderiv ℝ (midpointRemainderStep f α h) z₀ ξ)
          (fderiv ℝ (midpointRemainderStep f α h) z₀ η))
      (fun h : ℝ ↦ h ^ ((2 * p + 1) + 1)) := by
    obtain ⟨C₁, hC₁⟩ := hDδ_ξ.bound
    obtain ⟨C₂, hC₂⟩ := hDδ_η.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖Ω‖ * max C₁ 0 * max C₂ 0, ?_⟩
    filter_upwards [hC₁, hC₂] with h h1 h2
    have h1' : ‖fderiv ℝ (midpointRemainderStep f α h) z₀ ξ‖ ≤ max C₁ 0 * |h| ^ (p + 1) :=
      h1.trans (by
        rw [Real.norm_eq_abs, abs_pow]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
    have h2' : ‖fderiv ℝ (midpointRemainderStep f α h) z₀ η‖ ≤ max C₂ 0 * |h| ^ (p + 1) :=
      h2.trans (by
        rw [Real.norm_eq_abs, abs_pow]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
    have hbil : ‖Ω (fderiv ℝ (midpointRemainderStep f α h) z₀ ξ)
        (fderiv ℝ (midpointRemainderStep f α h) z₀ η)‖ ≤
        ‖Ω‖ * ‖fderiv ℝ (midpointRemainderStep f α h) z₀ ξ‖ *
          ‖fderiv ℝ (midpointRemainderStep f α h) z₀ η‖ :=
      Ω.le_opNorm₂ _ _
    have hexp : (2 * p + 1) + 1 = (p + 1) + (p + 1) := by omega
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, hexp, pow_add]
    calc
      ‖Ω (fderiv ℝ (midpointRemainderStep f α h) z₀ ξ)
          (fderiv ℝ (midpointRemainderStep f α h) z₀ η)‖
          ≤ ‖Ω‖ * (max C₁ 0 * |h| ^ (p + 1)) * (max C₂ 0 * |h| ^ (p + 1)) := by
              refine hbil.trans ?_
              have hnn1 : 0 ≤ ‖fderiv ℝ (midpointRemainderStep f α h) z₀ ξ‖ := norm_nonneg _
              have hnn2 : 0 ≤ max C₂ 0 * |h| ^ (p + 1) := by positivity
              calc
                ‖Ω‖ * ‖fderiv ℝ (midpointRemainderStep f α h) z₀ ξ‖ *
                    ‖fderiv ℝ (midpointRemainderStep f α h) z₀ η‖
                    ≤ ‖Ω‖ * ‖fderiv ℝ (midpointRemainderStep f α h) z₀ ξ‖ *
                        (max C₂ 0 * |h| ^ (p + 1)) :=
                      mul_le_mul_of_nonneg_left h2' (mul_nonneg (norm_nonneg _) hnn1)
                _ ≤ ‖Ω‖ * (max C₁ 0 * |h| ^ (p + 1)) * (max C₂ 0 * |h| ^ (p + 1)) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left h1' (norm_nonneg _)) hnn2
      _ = ‖Ω‖ * max C₁ 0 * max C₂ 0 * (|h| ^ (p + 1) * |h| ^ (p + 1)) := by ring
  exact hprod_big.congr' (hdiff_id.mono fun h hh ↦ hh.symm) Filter.EventuallyEq.rfl

/-- Pseudosymplecticity of order `5` (`\mathcal{O}(h^6)`) for `s = 1`, `α = [1]`
(`extendedrk.tex` line 108). -/
theorem isBigO_omega_fderiv_midpointProjectedStep_one {Ω : Z →L[ℝ] Z →L[ℝ] ℝ}
    {U : Set Z} (hU : IsOpen U) {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    (hsymp : ∀ y ∈ U, ∀ ξ η : Z, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    {z₀ : Z} (hz₀ : z₀ ∈ U) (ξ η : Z) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦
        Ω (fderiv ℝ (midpointProjectedStep f [1] h) z₀ ξ)
          (fderiv ℝ (midpointProjectedStep f [1] h) z₀ η) - Ω ξ η)
      (fun h : ℝ ↦ h ^ 6) := by
  have hord : SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) 2
      (SymmetricComposition.composeStep (duplicatedLeapfrog f) [1]) := by
    intro w₀ w hw_cd hw0 hw_ode
    have h1 : SymmetricComposition.composeStep (duplicatedLeapfrog f) [1] =
        duplicatedLeapfrog f := by
      funext h z
      exact (SymmetricComposition.composeStep_cons _ _ _ _ _).trans
        (by simp [SymmetricComposition.composeStep_nil])
    rw [h1]
    exact hasSmoothLocalOrderFor_duplicatedLeapfrog hf w₀ w hw_cd hw0 hw_ode
  exact isBigO_omega_fderiv_midpointProjectedStep hU hf hsymp hord hz₀ ξ η

/-- Pseudosymplecticity of order `9` (`\mathcal{O}(h^{10})`) for the `3`-stage Yoshida
triple-jump midpoint-projected method (`extendedrk.tex` line 108). -/
theorem isBigO_omega_fderiv_midpointProjectedStep_yoshidaTriple {Ω : Z →L[ℝ] Z →L[ℝ] ℝ}
    {U : Set Z} (hU : IsOpen U) {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    (hsymp : ∀ y ∈ U, ∀ ξ η : Z, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    {z₀ : Z} (hz₀ : z₀ ∈ U) (ξ η : Z) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦
        Ω (fderiv ℝ (midpointProjectedStep f (SymmetricComposition.yoshidaTripleWeights 1) h) z₀ ξ)
          (fderiv ℝ (midpointProjectedStep f (SymmetricComposition.yoshidaTripleWeights 1) h)
            z₀ η) - Ω ξ η)
      (fun h : ℝ ↦ h ^ 10) :=
  isBigO_omega_fderiv_midpointProjectedStep hU hf hsymp
    ((hasSmoothLocalOrderFor_duplicatedLeapfrog hf).composeStep_of_yoshidaSuzuki (n := 1)
      (le_refl 1) (contDiff_duplicatedLeapfrog hf) (duplicatedLeapfrog_zero f)
      (duplicatedLeapfrog_neg_self f)
      (SymmetricComposition.isYoshidaSuzukiWeights_yoshidaTripleWeights (n := 1) (le_refl 1)))
    hz₀ ξ η

/-- Pseudosymplecticity of order `9` (`\mathcal{O}(h^{10})`) for the `5`-stage Suzuki
midpoint-projected method (`extendedrk.tex` line 108). -/
theorem isBigO_omega_fderiv_midpointProjectedStep_suzukiFive {Ω : Z →L[ℝ] Z →L[ℝ] ℝ}
    {U : Set Z} (hU : IsOpen U) {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    (hsymp : ∀ y ∈ U, ∀ ξ η : Z, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    {z₀ : Z} (hz₀ : z₀ ∈ U) (ξ η : Z) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦
        Ω (fderiv ℝ (midpointProjectedStep f (SymmetricComposition.suzukiFiveWeights 1) h) z₀ ξ)
          (fderiv ℝ (midpointProjectedStep f (SymmetricComposition.suzukiFiveWeights 1) h) z₀ η) -
          Ω ξ η)
      (fun h : ℝ ↦ h ^ 10) :=
  isBigO_omega_fderiv_midpointProjectedStep hU hf hsymp
    ((hasSmoothLocalOrderFor_duplicatedLeapfrog hf).composeStep_of_yoshidaSuzuki (n := 1)
      (le_refl 1) (contDiff_duplicatedLeapfrog hf) (duplicatedLeapfrog_zero f)
      (duplicatedLeapfrog_neg_self f)
      (SymmetricComposition.isYoshidaSuzukiWeights_suzukiFiveWeights (n := 1) (le_refl 1)))
    hz₀ ξ η

private lemma uniform_opNorm_bound_of_isBigO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) {Λ : ℝ → E → (E →L[ℝ] E)} (hΛ_cd : ContDiff ℝ ∞ (Function.uncurry Λ))
    {r : ℝ} (hr_pos : 0 < r)
    (hΛ_big_ball : ∀ u ∈ Metric.ball (0 : E) r,
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ Λ h u) (fun h ↦ h ^ (p + 1))) :
    ∃ C_Λ R_Λ : ℝ, 0 ≤ C_Λ ∧ 0 < R_Λ ∧
      ∀ {h : ℝ}, |h| < R_Λ → ∀ {u : E}, ‖u‖ ≤ R_Λ →
        ‖Λ h u‖ ≤ C_Λ * |h| ^ (p + 1) := by
  let DΛ : ℝ → E → (E →L[ℝ] (E →L[ℝ] E)) := fun h u ↦
    fderiv ℝ (Function.uncurry Λ) (h, u) ∘L ContinuousLinearMap.inr ℝ ℝ E
  have hDΛ_cd : ContDiff ℝ ∞ (Function.uncurry DΛ) :=
    (((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E)).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).contDiff).comp
      ((hΛ_cd.fderiv_right (by simp)).comp (contDiff_fst.prodMk contDiff_snd))
  have hDΛ_eq : ∀ (h : ℝ) (u : E), fderiv ℝ (Λ h) u = DΛ h u := fun h u ↦ by
    have hinr : HasFDerivAt (fun y : E ↦ (h, y)) (ContinuousLinearMap.inr ℝ ℝ E) u := by
      have hp := (hasFDerivAt_const (𝕜 := ℝ) h u).prodMk (hasFDerivAt_id u)
      have heq : ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ E) =
          ContinuousLinearMap.inr ℝ ℝ E := by ext v <;> simp
      rwa [heq] at hp
    exact (((hΛ_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp u hinr).fderiv
  have hDΛ_big : ∀ u ∈ Metric.ball (0 : E) r,
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ fderiv ℝ (Λ h) u) (fun h ↦ h ^ (p + 1)) :=
    fun u hu ↦ SymmetricComposition.isBigO_fderiv_of_isBigO_smooth hΛ_cd Metric.isOpen_ball hu
      hΛ_big_ball
  have hDΛ_iter_zero : ∀ u ∈ Metric.ball (0 : E) r, ∀ k ≤ p,
      iteratedDeriv k (fun h ↦ DΛ h u) 0 = 0 := by
    intro u hu k hk
    have hbig := hDΛ_big u hu
    simp_rw [hDΛ_eq] at hbig
    exact SymmetricComposition.iteratedDeriv_eq_zero_of_isBigO
      (hDΛ_cd.comp (contDiff_id.prodMk contDiff_const)) hbig k hk
  have hcont_dDΛ : ContinuousAt
      (fun q : ℝ × E ↦ ‖iteratedDeriv (p + 1) (fun t ↦ DΛ t q.2) q.1‖) (0, 0) := by
    have hiter_cd : ContDiff ℝ ∞
        (fun q : ℝ × E ↦ iteratedDeriv (p + 1) (fun t ↦ DΛ t q.2) q.1) := by
      suffices h_ind : ∀ m : ℕ, ContDiff ℝ ∞
          (fun q : ℝ × E ↦ iteratedDeriv m (fun t ↦ DΛ t q.2) q.1) from h_ind (p + 1)
      intro m
      induction m with
      | zero => exact hDΛ_cd
      | succ m ihm =>
        have hstep : ∀ q : ℝ × E,
            iteratedDeriv (m + 1) (fun t ↦ DΛ t q.2) q.1 =
              fderiv ℝ (fun q' : ℝ × E ↦ iteratedDeriv m (fun t ↦ DΛ t q'.2) q'.1) q (1, 0) := by
          intro q
          rw [iteratedDeriv_succ]
          have hline : HasFDerivAt (fun t : ℝ ↦ (t, q.2))
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) q.1 :=
            (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1)
          have hcomp := (((ihm.differentiable (by simp)).differentiableAt).hasFDerivAt.comp q.1
            hline).hasDerivAt
          have hd : HasDerivAt (fun t : ℝ ↦ iteratedDeriv m (fun s ↦ DΛ s q.2) t)
              (fderiv ℝ (fun q' : ℝ × E ↦ iteratedDeriv m (fun s ↦ DΛ s q'.2) q'.1) q (1, 0))
              q.1 := by
            simpa [Function.comp_def] using hcomp
          exact hd.deriv
        simp_rw [hstep]
        exact ((ContinuousLinearMap.apply ℝ (E →L[ℝ] (E →L[ℝ] E)) ((1, 0) : ℝ × E)).contDiff).comp
          (ihm.fderiv_right (by simp))
    exact continuous_norm.continuousAt.comp hiter_cd.continuous.continuousAt
  obtain ⟨δ_d, hδd_pos, hδd_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_dDΛ.tendsto.eventually
      (Iio_mem_nhds (lt_add_one ‖iteratedDeriv (p + 1) (fun t ↦ DΛ t 0) 0‖)))
  let M_D : ℝ := ‖iteratedDeriv (p + 1) (fun t ↦ DΛ t 0) 0‖ + 1
  have hM_D_nonneg : 0 ≤ M_D := by positivity
  have h_taylor_mvt : ∀ {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (m : ℕ) (g : ℝ → F) (hg : ContDiff ℝ ∞ g) {M R : ℝ} (hM : 0 ≤ M)
      (hzero : ∀ k < m, iteratedDeriv k g 0 = 0)
      (hbound : ∀ t : ℝ, |t| ≤ R → ‖iteratedDeriv m g t‖ ≤ M)
      {h : ℝ} (hh : |h| ≤ R), ‖g h‖ ≤ M * |h| ^ m := by
    intro F _ _ m
    induction m with
    | zero =>
      intro g _ M R _ _ hbound h hh
      simpa [iteratedDeriv_zero] using hbound h hh
    | succ m ihm =>
      intro g hg M R hM hzero hbound h hh
      have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using hzero 0 (Nat.zero_lt_succ m)
      have hdg_cd : ContDiff ℝ ∞ (deriv g) := by
        have heq : deriv g = fun t ↦ fderiv ℝ g t 1 := by
          ext t
          exact (((hg.differentiable (by simp)).differentiableAt).hasFDerivAt.hasDerivAt).deriv
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).contDiff).comp (hg.fderiv_right (by simp))
      have hdg_zero : ∀ k < m, iteratedDeriv k (deriv g) 0 = 0 := by
        intro k hk
        rw [← iteratedDeriv_succ']
        exact hzero (k + 1) (Nat.succ_lt_succ hk)
      have hdg_bound : ∀ t : ℝ, |t| ≤ R → ‖iteratedDeriv m (deriv g) t‖ ≤ M := by
        intro t ht
        rw [← iteratedDeriv_succ']
        exact hbound t ht
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := deriv g) (s := Set.uIcc 0 h) (x := 0) (y := h)
        (C := M * |h| ^ m)
        (fun t _ ↦ (((hg.differentiable (by simp)).differentiableAt).hasDerivAt).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht_le : |t| ≤ |h| := by
            rcases le_total 0 h with h0h | hh0
            · rw [Set.uIcc_of_le h0h] at ht
              rw [abs_of_nonneg ht.1, abs_of_nonneg h0h]; exact ht.2
            · rw [Set.uIcc_of_ge hh0] at ht
              rw [abs_of_nonpos ht.2, abs_of_nonpos hh0]; linarith [ht.1]
          calc
            ‖deriv g t‖ ≤ M * |t| ^ m := ihm (deriv g) hdg_cd hM hdg_zero hdg_bound
              (ht_le.trans hh)
            _ ≤ M * |h| ^ m := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) ht_le m) hM)
        (convex_uIcc 0 h) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
      rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, mul_assoc, ← pow_succ] at hmvt
      exact hmvt
  let R_d : ℝ := min (r / 2) (δ_d / 2)
  have hR_d_pos : 0 < R_d := lt_min (half_pos hr_pos) (half_pos hδd_pos)
  have hDΛ_unif : ∀ {h : ℝ}, |h| ≤ R_d → ∀ {u : E}, ‖u‖ ≤ R_d →
      ‖DΛ h u‖ ≤ M_D * |h| ^ (p + 1) := by
    intro h hh u hu
    have hu_r : u ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hu.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    refine h_taylor_mvt (F := E →L[ℝ] (E →L[ℝ] E)) (p + 1) (fun t ↦ DΛ t u)
      (hDΛ_cd.comp (contDiff_id.prodMk contDiff_const)) hM_D_nonneg
      (fun k hk ↦ hDΛ_iter_zero u hu_r k (Nat.lt_succ_iff.mp hk)) ?_ hh
    intro t ht
    have hpt : dist (t, u) (0, 0) < δ_d := by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [dist_zero_right]
      exact ⟨ht.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδd_pos)),
        hu.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδd_pos))⟩
    exact (hδd_sub hpt).le
  obtain ⟨C_Λ0, hC_Λ0⟩ := (hΛ_big_ball 0 (Metric.mem_ball_self hr_pos)).bound
  obtain ⟨δ_Λ0, hδΛ0_pos, hδΛ0_sub⟩ := Metric.eventually_nhds_iff.mp hC_Λ0
  let C_Λ : ℝ := max C_Λ0 0 + M_D * R_d
  have hC_Λ_nonneg : 0 ≤ C_Λ := by positivity
  refine ⟨C_Λ, min R_d δ_Λ0, hC_Λ_nonneg, lt_min hR_d_pos hδΛ0_pos, ?_⟩
  intro h hh u hu
  have hh_Rd : |h| ≤ R_d := (hh.trans_le (min_le_left _ _)).le
  have hu_Rd : ‖u‖ ≤ R_d := hu.trans (min_le_left _ _)
  have hh_δ0 : dist h 0 < δ_Λ0 := by
    rw [Real.dist_eq, sub_zero]; exact hh.trans_le (min_le_right _ _)
  have h0_bound : ‖Λ h 0‖ ≤ max C_Λ0 0 * |h| ^ (p + 1) := by
    have h0 := hδΛ0_sub hh_δ0
    rw [Real.norm_eq_abs, abs_pow] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
  have hmvt_u := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ Λ h (t • u))
    (f' := fun t : ℝ ↦ DΛ h (t • u) u)
    (s := Set.uIcc (0 : ℝ) 1) (x := 0) (y := 1)
    (C := M_D * |h| ^ (p + 1) * ‖u‖)
    (fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
        simpa using (hasDerivAt_id t).smul_const u
      have hΛh_cd : ContDiff ℝ ∞ (Λ h) := hΛ_cd.comp (contDiff_const.prodMk contDiff_id)
      have hΛ_diff : DifferentiableAt ℝ (Λ h) (t • u) :=
        (hΛh_cd.differentiable (by simp)).differentiableAt
      rw [← hDΛ_eq h (t • u)]
      exact (hΛ_diff.hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htu : ‖t • u‖ ≤ R_d := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu_Rd
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDΛ_unif hh_Rd htu) (norm_nonneg _)))
    (convex_uIcc 0 1) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  simp only [one_smul, zero_smul, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt_u
  calc
    ‖Λ h u‖ = ‖(Λ h u - Λ h 0) + Λ h 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖Λ h u - Λ h 0‖ + ‖Λ h 0‖ := norm_add_le _ _
    _ ≤ M_D * |h| ^ (p + 1) * ‖u‖ + max C_Λ0 0 * |h| ^ (p + 1) := add_le_add hmvt_u h0_bound
    _ ≤ M_D * |h| ^ (p + 1) * R_d + max C_Λ0 0 * |h| ^ (p + 1) := by gcongr
    _ = C_Λ * |h| ^ (p + 1) := by dsimp only [C_Λ]; ring

private lemma quadratic_mvt_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E → E} (hF_cd : ContDiff ℝ ∞ (fun q : (ℝ × E) × E ↦ F q.1.1 q.1.2 q.2)) :
    ∃ M_2 r_F : ℝ, 0 ≤ M_2 ∧ 0 < r_F ∧
      ∀ {h : ℝ}, |h| < r_F → ∀ {u : E}, ‖u‖ < r_F → ∀ {Δ : E}, ‖Δ‖ < r_F →
        ‖F h u Δ - F h u 0‖ ≤ (‖fderiv ℝ (F h u) 0‖ + M_2 * ‖Δ‖) * ‖Δ‖ := by
  let D2F : (ℝ × E) × E → (E →L[ℝ] (E →L[ℝ] E)) := fun q ↦
    fderiv ℝ (fun p : (ℝ × E) × E ↦
      fderiv ℝ (fun q' : (ℝ × E) × E ↦ F q'.1.1 q'.1.2 q'.2) p ∘L
        ContinuousLinearMap.inr ℝ (ℝ × E) E) q ∘L ContinuousLinearMap.inr ℝ (ℝ × E) E
  have hD2F_cd : ContDiff ℝ ∞ D2F := by
    have hD1_cd : ContDiff ℝ ∞ (fun p : (ℝ × E) × E ↦
        fderiv ℝ (fun q' : (ℝ × E) × E ↦ F q'.1.1 q'.1.2 q'.2) p ∘L
          ContinuousLinearMap.inr ℝ (ℝ × E) E) :=
      (((ContinuousLinearMap.compL ℝ E ((ℝ × E) × E) E).flip
        (ContinuousLinearMap.inr ℝ (ℝ × E) E)).contDiff).comp (hF_cd.fderiv_right (by simp))
    exact (((ContinuousLinearMap.compL ℝ E ((ℝ × E) × E) (E →L[ℝ] E)).flip
      (ContinuousLinearMap.inr ℝ (ℝ × E) E)).contDiff).comp (hD1_cd.fderiv_right (by simp))
  have hD2F_eq : ∀ (h : ℝ) (u Δ : E),
      fderiv ℝ (fun Δ' ↦ fderiv ℝ (F h u) Δ') Δ = D2F ((h, u), Δ) := by
    intro h u Δ
    have hinr : HasFDerivAt (fun Δ' : E ↦ ((h, u), Δ'))
        (ContinuousLinearMap.inr ℝ (ℝ × E) E) Δ := by
      have hp := (hasFDerivAt_const (𝕜 := ℝ) (h, u) Δ).prodMk (hasFDerivAt_id Δ)
      have heq : ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ × E) (ContinuousLinearMap.id ℝ E) =
          ContinuousLinearMap.inr ℝ (ℝ × E) E := by ext v <;> simp
      rwa [heq] at hp
    have hD1_eq : (fun Δ' : E ↦ fderiv ℝ (F h u) Δ') = fun Δ' : E ↦
        fderiv ℝ (fun q' : (ℝ × E) × E ↦ F q'.1.1 q'.1.2 q'.2) ((h, u), Δ') ∘L
          ContinuousLinearMap.inr ℝ (ℝ × E) E := by
      ext Δ' ξ
      have hinr' : HasFDerivAt (fun Δ'' : E ↦ ((h, u), Δ''))
          (ContinuousLinearMap.inr ℝ (ℝ × E) E) Δ' := by
        have hp := (hasFDerivAt_const (𝕜 := ℝ) (h, u) Δ').prodMk (hasFDerivAt_id Δ')
        have heq : ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ × E) (ContinuousLinearMap.id ℝ E) =
            ContinuousLinearMap.inr ℝ (ℝ × E) E := by ext v <;> simp
        rwa [heq] at hp
      have hd :=
        (((hF_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp Δ' hinr').fderiv
      change fderiv ℝ (F h u) Δ' ξ =
        (fderiv ℝ (fun q' : (ℝ × E) × E ↦ F q'.1.1 q'.1.2 q'.2) ((h, u), Δ') ∘L
          ContinuousLinearMap.inr ℝ (ℝ × E) E) ξ
      rw [← hd]
      rfl
    rw [hD1_eq]
    have hD1_cd : ContDiff ℝ ∞ (fun p : (ℝ × E) × E ↦
        fderiv ℝ (fun q' : (ℝ × E) × E ↦ F q'.1.1 q'.1.2 q'.2) p ∘L
          ContinuousLinearMap.inr ℝ (ℝ × E) E) :=
      (((ContinuousLinearMap.compL ℝ E ((ℝ × E) × E) E).flip
        (ContinuousLinearMap.inr ℝ (ℝ × E) E)).contDiff).comp (hF_cd.fderiv_right (by simp))
    exact (((hD1_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp Δ hinr).fderiv
  obtain ⟨r_F, hrF_pos, hrF_sub⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_norm.continuousAt.comp hD2F_cd.continuous.continuousAt).tendsto.eventually
      (Iio_mem_nhds (lt_add_one ‖D2F ((0, 0), 0)‖)))
  let M_2 : ℝ := ‖D2F ((0, 0), 0)‖ + 1
  have hM_2_nonneg : 0 ≤ M_2 := by positivity
  refine ⟨M_2, r_F, hM_2_nonneg, hrF_pos, ?_⟩
  intro h hh u hu Δ hΔ
  have hF_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ F h u (t • Δ))
    (f' := fun t : ℝ ↦ fderiv ℝ (F h u) (t • Δ) Δ)
    (s := Set.uIcc (0 : ℝ) 1) (x := 0) (y := 1)
    (C := (‖fderiv ℝ (F h u) 0‖ + M_2 * ‖Δ‖) * ‖Δ‖)
    (fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ s • Δ) Δ t := by
        simpa using (hasDerivAt_id t).smul_const Δ
      have hFhu_cd : ContDiff ℝ ∞ (F h u) :=
        hF_cd.comp ((contDiff_const (c := (h, u))).prodMk contDiff_id)
      have hF_diff : DifferentiableAt ℝ (F h u) (t • Δ) :=
        (hFhu_cd.differentiable (by simp)).differentiableAt
      exact (hF_diff.hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hD1_seg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ fderiv ℝ (F h u) ((s * t) • Δ))
        (f' := fun s : ℝ ↦ D2F ((h, u), (s * t) • Δ) (t • Δ))
        (s := Set.uIcc (0 : ℝ) 1) (x := 0) (y := 1)
        (C := M_2 * ‖Δ‖)
        (fun s _ ↦ by
          have hline : HasDerivAt (fun τ : ℝ ↦ (τ * t) • Δ) (t • Δ) s := by
            simpa using ((hasDerivAt_id s).mul_const t).smul_const Δ
          have hD1_cd : ContDiff ℝ ∞ (fun Δ' : E ↦ fderiv ℝ (F h u) Δ') := by
            have h0 : ContDiff ℝ ∞ (fun Δ' : E ↦
                fderiv ℝ (fun q' : (ℝ × E) × E ↦ F q'.1.1 q'.1.2 q'.2) ((h, u), Δ') ∘L
                  ContinuousLinearMap.inr ℝ (ℝ × E) E) :=
              (((ContinuousLinearMap.compL ℝ E ((ℝ × E) × E) E).flip
                (ContinuousLinearMap.inr ℝ (ℝ × E) E)).contDiff).comp
                ((hF_cd.fderiv_right (by simp)).comp
                  ((contDiff_const (c := (h, u))).prodMk contDiff_id))
            convert h0 using 1
            ext Δ' ξ
            have hinr : HasFDerivAt (fun Δ'' : E ↦ ((h, u), Δ''))
                (ContinuousLinearMap.inr ℝ (ℝ × E) E) Δ' := by
              have hp :=
                (hasFDerivAt_const (𝕜 := ℝ) ((h, u) : ℝ × E) Δ').prodMk (hasFDerivAt_id Δ')
              have heq : ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ × E)
                  (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.inr ℝ (ℝ × E) E := by
                ext v <;> simp
              rwa [heq] at hp
            have hd := (((hF_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp
              Δ' hinr).fderiv
            change fderiv ℝ (F h u) Δ' ξ =
              (fderiv ℝ (fun q' : (ℝ × E) × E ↦ F q'.1.1 q'.1.2 q'.2) ((h, u), Δ') ∘L
                ContinuousLinearMap.inr ℝ (ℝ × E) E) ξ
            rw [← hd]
            rfl
          have hdiff := ((hD1_cd.differentiable (by simp)).differentiableAt (x := (s * t) • Δ))
          rw [← hD2F_eq h u ((s * t) • Δ)]
          exact (hdiff.hasFDerivAt.comp_hasDerivAt s hline).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hst_nn : 0 ≤ s * t := mul_nonneg hs.1 ht.1
          have hst_le : s * t ≤ 1 := by
            simpa using mul_le_mul hs.2 ht.2 ht.1 zero_le_one
          have hpt : dist ((h, u), (s * t) • Δ) ((0, 0), 0) < r_F := by
            rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
            simp only [dist_zero_right, norm_smul,
              Real.norm_eq_abs, abs_of_nonneg hst_nn]
            exact ⟨⟨hh, hu⟩, (mul_le_of_le_one_left (norm_nonneg _) hst_le).trans_lt hΔ⟩
          have hnorm_tΔ : ‖t • Δ‖ ≤ ‖Δ‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hrF_sub hpt).le hnorm_tΔ (norm_nonneg _) hM_2_nonneg))
        (convex_uIcc 0 1) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
      simp only [one_mul, zero_mul, zero_smul, Real.norm_eq_abs, sub_zero, abs_one,
        mul_one] at hD1_seg
      have hdf_bound : ‖fderiv ℝ (F h u) (t • Δ)‖ ≤ ‖fderiv ℝ (F h u) 0‖ + M_2 * ‖Δ‖ := by
        calc
          ‖fderiv ℝ (F h u) (t • Δ)‖
              = ‖(fderiv ℝ (F h u) (t • Δ) - fderiv ℝ (F h u) 0) + fderiv ℝ (F h u) 0‖ := by
                  rw [sub_add_cancel]
          _ ≤ ‖fderiv ℝ (F h u) (t • Δ) - fderiv ℝ (F h u) 0‖ + ‖fderiv ℝ (F h u) 0‖ :=
                norm_add_le _ _
          _ ≤ M_2 * ‖Δ‖ + ‖fderiv ℝ (F h u) 0‖ := add_le_add hD1_seg (le_refl _)
          _ = ‖fderiv ℝ (F h u) 0‖ + M_2 * ‖Δ‖ := add_comm _ _
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hdf_bound (norm_nonneg _)))
    (convex_uIcc 0 1) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  simpa [Real.norm_eq_abs] using hF_mvt

/-- **Pseudosymmetry of Order `2 * p + 1` (`extendedrk.tex` Proposition 1 part 3)**: if `f : Z → Z`
is $C^\infty$, `α.reverse = α`, and the `s`-stage duplicated leapfrog composition has global smooth
local order `p`, then `\varphi_h(\varphi_{-h}(z₀)) - z₀ = \mathcal{O}(h ^ ((2 * p + 1) + 1))`
as `h → 0`. -/
theorem isBigO_midpointProjectedStep_comp_neg {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    {p : ℕ} {α : List ℝ} (hrev : α.reverse = α)
    (hΨ_ord : SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) p
      (SymmetricComposition.composeStep (duplicatedLeapfrog f) α))
    (z₀ : Z) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦ midpointProjectedStep f α h (midpointProjectedStep f α (-h) z₀) - z₀)
      (fun h : ℝ ↦ h ^ ((2 * p + 1) + 1)) := by
  let Ψ : ℝ → (Z × Z) → (Z × Z) := SymmetricComposition.composeStep (duplicatedLeapfrog f) α
  have hΨ_cd := contDiff_composeStep_duplicatedLeapfrog hf α
  obtain ⟨hφ_cd, hδ_cd⟩ := contDiff_midpointProjectedAndRemainder hf α
  obtain ⟨φLoc, r, δ, hr_pos, hδ_pos, hφLoc_cd, hφLoc0, hφLoc_ode, _⟩ :=
    exists_smooth_local_flow hf z₀
  have hcurve0_cd : ∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ (fun t ↦ φLoc t z₀) u :=
    ⟨Set.univ, Filter.univ_mem, contDiffOn_univ.mpr
      (contDiff_infty.mpr fun n ↦
        ((hφLoc_cd n).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))⟩
  have hcurve0_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun τ ↦ φLoc τ z₀) t = f (φLoc t z₀) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    exact hφLoc_ode z₀ (Metric.mem_ball_self hr_pos) t ht
  have hδ0_big := (isBigO_midpointProjectedAndRemainder_of_order hΨ_ord hcurve0_cd
    (hφLoc0 z₀) hcurve0_ode).2
  have hδ_neg_big : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦ midpointRemainderStep f α (-h) z₀) (fun h : ℝ ↦ h ^ (p + 1)) := by
    obtain ⟨C, hC⟩ := hδ0_big.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    have hneg0 : Filter.Tendsto (fun h : ℝ ↦ -h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto
    filter_upwards [hneg0.eventually hC] with h hh
    simpa [Real.norm_eq_abs, abs_pow, abs_neg] using hh
  let πCLM : (Z × Z) →L[ℝ] Z :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ Z Z + ContinuousLinearMap.snd ℝ Z Z)
  let antiCLM : Z →L[ℝ] (Z × Z) :=
    (ContinuousLinearMap.id ℝ Z).prod (-ContinuousLinearMap.id ℝ Z)
  let Λ : ℝ → Z → (Z →L[ℝ] Z) := fun h u ↦
    πCLM.comp ((fderiv ℝ (Ψ h) (z₀ + u, z₀ + u)).comp antiCLM)
  have hΛ_cd : ContDiff ℝ ∞ (Function.uncurry Λ) := by
    let DΨ_map : (ℝ × Z) → ((Z × Z) →L[ℝ] (Z × Z)) := fun q ↦
      fderiv ℝ (Function.uncurry Ψ) (q.1, (z₀ + q.2, z₀ + q.2)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (Z × Z)
    have hDΨ_cd : ContDiff ℝ ∞ DΨ_map :=
      (((ContinuousLinearMap.compL ℝ (Z × Z) (ℝ × (Z × Z)) (Z × Z)).flip
        (ContinuousLinearMap.inr ℝ ℝ (Z × Z))).contDiff).comp
        ((hΨ_cd.fderiv_right (by simp)).comp
          (contDiff_fst.prodMk
            ((contDiff_const.add contDiff_snd).prodMk (contDiff_const.add contDiff_snd))))
    have hΛ_eq : Function.uncurry Λ = fun q : ℝ × Z ↦ πCLM.comp ((DΨ_map q).comp antiCLM) := by
      ext ⟨h, u⟩ ξ
      have hinr : HasFDerivAt (fun w : Z × Z ↦ (h, w))
          (ContinuousLinearMap.inr ℝ ℝ (Z × Z)) (z₀ + u, z₀ + u) := by
        have hp := (hasFDerivAt_const (𝕜 := ℝ) h (z₀ + u, z₀ + u)).prodMk
          (hasFDerivAt_id (z₀ + u, z₀ + u))
        have heq : ContinuousLinearMap.prod (0 : (Z × Z) →L[ℝ] ℝ)
            (ContinuousLinearMap.id ℝ (Z × Z)) = ContinuousLinearMap.inr ℝ ℝ (Z × Z) := by
          ext v <;> simp
        rwa [heq] at hp
      have hfd := (((hΨ_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp
        (z₀ + u, z₀ + u) hinr).fderiv
      exact congrArg (fun L : (Z × Z) →L[ℝ] (Z × Z) ↦ πCLM (L (antiCLM ξ))) hfd
    rw [hΛ_eq]
    have hpre : ContDiff ℝ ∞ (fun L : (Z × Z) →L[ℝ] (Z × Z) ↦ πCLM.comp (L.comp antiCLM)) := by
      have h1 : ContDiff ℝ ∞ (fun L : (Z × Z) →L[ℝ] (Z × Z) ↦ L.comp antiCLM) :=
        ((ContinuousLinearMap.compL ℝ Z (Z × Z) (Z × Z)).flip antiCLM).contDiff
      exact (((ContinuousLinearMap.compL ℝ Z (Z × Z) Z) πCLM).contDiff).comp h1
    exact hpre.comp hDΨ_cd
  have hΛ_big_ball : ∀ u ∈ Metric.ball (0 : Z) r,
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ Λ h u) (fun h ↦ h ^ (p + 1)) := by
    intro u _
    let z₁ : Z := z₀ + u
    let pairToPi : (Z × Z) ≃L[ℝ] (Fin 2 → Z) :=
      { toFun := fun w i ↦ if i = 0 then w.1 else w.2
        invFun := fun v ↦ (v 0, v 1)
        map_add' := fun w₁ w₂ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun c w ↦ by ext i; fin_cases i <;> rfl
        left_inv := fun w ↦ rfl
        right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        continuous_toFun := continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd
        continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
    let toLpE : (Z × Z) ≃L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ Z) :=
      pairToPi.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ Z)).symm
    let ofLpE : PiLp 2 (fun _ : Fin 2 ↦ Z) ≃L[ℝ] (Z × Z) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ Z)).trans pairToPi.symm
    have hof_to : ∀ w : Z × Z, ofLpE (toLpE w) = w := fun w ↦ by
      change (pairToPi.symm (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ Z)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ Z)).symm (pairToPi w)))) = w
      rw [(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ Z)).apply_symm_apply]
      exact pairToPi.symm_apply_apply w
    let gDup : PiLp 2 (fun _ : Fin 2 ↦ Z) → PiLp 2 (fun _ : Fin 2 ↦ Z) := fun q ↦
      toLpE (f (ofLpE q).2, f (ofLpE q).1)
    have hgDup_cd : ContDiff ℝ ∞ gDup :=
      toLpE.contDiff.comp
        (((hf.comp contDiff_snd).prodMk (hf.comp contDiff_fst)).comp ofLpE.contDiff)
    obtain ⟨φE, rE, δE, hrE_pos, hδE_pos, hφE_cd, hφE0, hφE_ode, hφE_equiv⟩ :=
      exists_smooth_local_flow hgDup_cd (toLpE (z₁, z₁))
    let φDup : ℝ → (Z × Z) → (Z × Z) := fun t w ↦ ofLpE (φE t (toLpE w))
    have hφDup_cd : ContDiff ℝ ∞ (Function.uncurry φDup) :=
      ofLpE.contDiff.comp
        (contDiff_infty.mpr fun n ↦
          ((hφE_cd n).comp (contDiff_fst.prodMk (toLpE.contDiff.comp contDiff_snd))).of_le
            (by simp))
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp
      (toLpE.continuous.continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds (toLpE (z₁, z₁)) hrE_pos))
    let G : ℝ → (Z × Z) → (Z × Z) := fun h w ↦ Ψ h w - φDup h w
    have hG_cd : ContDiff ℝ ∞ (Function.uncurry G) := hΨ_cd.sub hφDup_cd
    have hG_big : ∀ w ∈ Metric.ball (z₁, z₁) r₂,
        Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ G h w) (fun h ↦ h ^ (p + 1)) := by
      intro w hw
      let curve : ℝ → Z × Z := fun t ↦ φDup t w
      have hcurve_cd : ∃ v ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ curve v :=
        ⟨Set.univ, Filter.univ_mem, contDiffOn_univ.mpr
          (hφDup_cd.comp (contDiff_id.prodMk contDiff_const))⟩
      have hcurve_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv curve t = duplicatedVectorField f (curve t) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδE_pos] with t ht
        have hdE : HasDerivAt (fun τ ↦ φE τ (toLpE w)) (gDup (φE t (toLpE w))) t := by
          rw [← hφE_ode (toLpE w) (hr₂_sub hw) t ht]
          exact ((hφE_cd 0).comp (contDiff_id.prodMk contDiff_const)).differentiable
            (by simp) |>.differentiableAt.hasDerivAt
        have hd : HasDerivAt curve (ofLpE (gDup (φE t (toLpE w)))) t :=
          ofLpE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdE
        rw [hd.deriv]
        dsimp only [curve, φDup, gDup]
        rw [hof_to]
        rfl
      exact hΨ_ord w curve hcurve_cd (by simp [curve, φDup, hφE0, hof_to]) hcurve_ode
    have hDG_big := SymmetricComposition.isBigO_fderiv_of_isBigO_smooth (p := p) hG_cd
      Metric.isOpen_ball (z₀ := (z₁, z₁)) (Metric.mem_ball_self hr₂_pos) hG_big
    let swapCLM : (Z × Z) →L[ℝ] (Z × Z) :=
      (ContinuousLinearMap.snd ℝ Z Z).prod (ContinuousLinearMap.fst ℝ Z Z)
    let swapE : PiLp 2 (fun _ : Fin 2 ↦ Z) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ Z) :=
      toLpE.toContinuousLinearMap.comp (swapCLM.comp ofLpE.toContinuousLinearMap)
    have hswap_norm : ∀ q : PiLp 2 (fun _ : Fin 2 ↦ Z), ‖swapE q‖ = ‖q‖ := fun q ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : swapE q 0 = q 1 := rfl
      have h1 : swapE q 1 = q 0 := rfl
      rw [h0, h1, add_comm]
    have hswap_x0 : swapE (toLpE (z₁, z₁)) = toLpE (z₁, z₁) := by
      change toLpE (swapCLM (ofLpE (toLpE (z₁, z₁)))) = toLpE (z₁, z₁)
      rw [hof_to]
      rfl
    have hswap_g : ∀ q : PiLp 2 (fun _ : Fin 2 ↦ Z), gDup (swapE q) = swapE (gDup q) := fun q ↦ by
      change toLpE (f (ofLpE (toLpE (swapCLM (ofLpE q)))).2,
        f (ofLpE (toLpE (swapCLM (ofLpE q)))).1) =
        toLpE (swapCLM (ofLpE (toLpE (f (ofLpE q).2, f (ofLpE q).1))))
      rw [hof_to, hof_to]
      rfl
    have hφDup_swap : ∀ (h : ℝ) (w : Z × Z), φDup h (swapCLM w) = swapCLM (φDup h w) := fun h w ↦ by
      have h0 := hφE_equiv swapE hswap_norm hswap_x0 hswap_g h (toLpE w)
      have h1 : swapE (toLpE w) = toLpE (swapCLM w) := by
        change toLpE (swapCLM (ofLpE (toLpE w))) = toLpE (swapCLM w)
        rw [hof_to]
      have h2 : ofLpE (swapE (φE h (toLpE w))) = swapCLM (ofLpE (φE h (toLpE w))) := by
        change ofLpE (toLpE (swapCLM (ofLpE (φE h (toLpE w))))) = _
        rw [hof_to]
      dsimp only [φDup]
      rw [← h1, h0, h2]
    have hΛ_eq_DG : ∀ h : ℝ, Λ h u = πCLM.comp ((fderiv ℝ (G h) (z₁, z₁)).comp antiCLM) := by
      intro h
      have hφDuph_cd : ContDiff ℝ ∞ (φDup h) := hφDup_cd.comp (contDiff_const.prodMk contDiff_id)
      have hφDuph_diff : DifferentiableAt ℝ (φDup h) (z₁, z₁) :=
        (hφDuph_cd.differentiable (by simp)).differentiableAt
      have hΨh_cd : ContDiff ℝ ∞ (Ψ h) := hΨ_cd.comp (contDiff_const.prodMk contDiff_id)
      have hΨh_diff : DifferentiableAt ℝ (Ψ h) (z₁, z₁) :=
        (hΨh_cd.differentiable (by simp)).differentiableAt
      have hswap_z1 : swapCLM (z₁, z₁) = (z₁, z₁) := rfl
      have hd_lhs : HasFDerivAt (fun w : Z × Z ↦ φDup h (swapCLM w))
          ((fderiv ℝ (φDup h) (z₁, z₁)).comp swapCLM) (z₁, z₁) := by
        have h1 := hφDuph_diff.hasFDerivAt.comp (z₁, z₁) swapCLM.hasFDerivAt
        simpa only [Function.comp_def, hswap_z1] using h1
      have hd_rhs : HasFDerivAt (fun w : Z × Z ↦ swapCLM (φDup h w))
          (swapCLM.comp (fderiv ℝ (φDup h) (z₁, z₁))) (z₁, z₁) :=
        swapCLM.hasFDerivAt.comp (z₁, z₁) hφDuph_diff.hasFDerivAt
      have heq_fn : (fun w : Z × Z ↦ φDup h (swapCLM w)) = (fun w : Z × Z ↦ swapCLM (φDup h w)) :=
        funext (hφDup_swap h)
      have hcomm_df : (fderiv ℝ (φDup h) (z₁, z₁)).comp swapCLM =
          swapCLM.comp (fderiv ℝ (φDup h) (z₁, z₁)) := by
        rw [← hd_lhs.fderiv, heq_fn, hd_rhs.fderiv]
      have hπ_zero : πCLM.comp ((fderiv ℝ (φDup h) (z₁, z₁)).comp antiCLM) = 0 := by
        ext ξ
        have hanti_swap : swapCLM (antiCLM ξ) = -antiCLM ξ := by
          ext <;> simp [swapCLM, antiCLM]
        have hstep1 : fderiv ℝ (φDup h) (z₁, z₁) (-antiCLM ξ) =
            swapCLM (fderiv ℝ (φDup h) (z₁, z₁) (antiCLM ξ)) := by
          rw [← hanti_swap]
          exact congrFun (congrArg DFunLike.coe hcomm_df) (antiCLM ξ)
        rw [map_neg] at hstep1
        have hfst := congrArg Prod.fst hstep1
        simp only [Prod.fst_neg, swapCLM, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_snd'] at hfst
        simp only [ContinuousLinearMap.comp_apply, πCLM, FunLike.coe_smul,
          Pi.smul_apply, add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', zero_apply]
        have hsum0 : (fderiv ℝ (φDup h) (z₁, z₁) (antiCLM ξ)).1 +
            (fderiv ℝ (φDup h) (z₁, z₁) (antiCLM ξ)).2 = 0 :=
          add_eq_zero_iff_neg_eq.mpr hfst
        rw [hsum0, smul_zero]
      have hfd_G : fderiv ℝ (G h) (z₁, z₁) =
          fderiv ℝ (Ψ h) (z₁, z₁) - fderiv ℝ (φDup h) (z₁, z₁) :=
        fderiv_sub hΨh_diff hφDuph_diff
      rw [hfd_G, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hπ_zero, sub_zero]
    simp_rw [hΛ_eq_DG]
    let hpre : ((Z × Z) →L[ℝ] (Z × Z)) →L[ℝ] (Z →L[ℝ] Z) :=
      ((ContinuousLinearMap.compL ℝ Z (Z × Z) Z) πCLM).comp
        ((ContinuousLinearMap.compL ℝ Z (Z × Z) (Z × Z)).flip antiCLM)
    have hpre_eq : (fun h : ℝ ↦ πCLM.comp ((fderiv ℝ (G h) (z₁, z₁)).comp antiCLM)) =
        fun h : ℝ ↦ hpre (fderiv ℝ (G h) (z₁, z₁)) := by
      funext h
      ext ξ
      rfl
    rw [hpre_eq]
    exact (hpre.isBigO_comp _ _).trans hDG_big
  obtain ⟨C_Λ, R_Λ, hC_Λ_nonneg, hR_Λ_pos, hΛ_unif⟩ :=
    uniform_opNorm_bound_of_isBigO p hΛ_cd hr_pos hΛ_big_ball
  let F : ℝ → Z → Z → Z := fun h u Δ ↦
    midpointProj (Ψ h (z₀ + u + Δ, z₀ + u - Δ))
  have hF_cd : ContDiff ℝ ∞ (fun q : (ℝ × Z) × Z ↦ F q.1.1 q.1.2 q.2) :=
    contDiff_const.smul
      ((hΨ_cd.comp (contDiff_fst.fst.prodMk
        (((contDiff_const.add contDiff_fst.snd).add contDiff_snd).prodMk
          ((contDiff_const.add contDiff_fst.snd).sub contDiff_snd)))).fst.add
        (hΨ_cd.comp (contDiff_fst.fst.prodMk
          (((contDiff_const.add contDiff_fst.snd).add contDiff_snd).prodMk
            ((contDiff_const.add contDiff_fst.snd).sub contDiff_snd)))).snd)
  have hDF_zero : ∀ (h : ℝ) (u : Z), fderiv ℝ (F h u) 0 = Λ h u := by
    intro h u
    have hΨh_diff : DifferentiableAt ℝ (Ψ h) (z₀ + u, z₀ + u) :=
      ((hΨ_cd.differentiable (by simp)).differentiableAt).comp (z₀ + u, z₀ + u)
        ((differentiableAt_const h).prodMk differentiableAt_id)
    have hpair : HasFDerivAt (fun Δ : Z ↦ (z₀ + u + Δ, z₀ + u - Δ)) antiCLM 0 := by
      have hp :=
        ((hasFDerivAt_const (𝕜 := ℝ) (z₀ + u) (0 : Z)).add (hasFDerivAt_id (0 : Z))).prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) (z₀ + u) (0 : Z)).sub (hasFDerivAt_id (0 : Z)))
      refine hp.congr_fderiv ?_
      change (0 + ContinuousLinearMap.id ℝ Z).prod (0 - ContinuousLinearMap.id ℝ Z) = antiCLM
      simp only [zero_add, zero_sub]
      rfl
    have hΨ_at : HasFDerivAt (Ψ h) (fderiv ℝ (Ψ h) (z₀ + u + 0, z₀ + u - 0))
        (z₀ + u + 0, z₀ + u - 0) := by
      simpa only [add_zero, sub_zero] using hΨh_diff.hasFDerivAt
    have hcomp : HasFDerivAt (F h u) (Λ h u) 0 := by
      have h1 := πCLM.hasFDerivAt.comp (0 : Z) (hΨ_at.comp (0 : Z) hpair)
      have hfn : F h u = ⇑πCLM ∘ Ψ h ∘ fun Δ : Z ↦ (z₀ + u + Δ, z₀ + u - Δ) := by
        ext Δ
        simp only [F, midpointProj_def, Function.comp_apply, πCLM, FunLike.coe_smul,
          Pi.smul_apply, add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']
      have hlin : Λ h u = πCLM.comp ((fderiv ℝ (Ψ h) (z₀ + u + 0, z₀ + u - 0)).comp antiCLM) := by
        simp [Λ]
      rw [hfn, hlin]
      exact h1
    exact hcomp.fderiv
  obtain ⟨M_2, r_F, hM_2_nonneg, hrF_pos, hF_quad⟩ := quadratic_mvt_bound hF_cd
  let w : ℝ → Z := fun h ↦ midpointProjectedStep f α (-h) z₀
  let Δ : ℝ → Z := fun h ↦ midpointRemainderStep f α (-h) z₀
  have hw_cont : ContinuousAt w 0 :=
    ((hφ_cd.continuous).comp (continuous_neg.prodMk continuous_const)).continuousAt
  have hw0 : w 0 = z₀ := by
    simp [w, midpointProjectedStep_def,
      SymmetricComposition.composeStep_zero (duplicatedLeapfrog_zero f)]
    module
  have hΔ_cont : ContinuousAt Δ 0 :=
    ((hδ_cd.continuous).comp (continuous_neg.prodMk continuous_const)).continuousAt
  have hΔ0 : Δ 0 = 0 := by
    simp [Δ, midpointRemainderStep_def,
      SymmetricComposition.composeStep_zero (duplicatedLeapfrog_zero f)]
  obtain ⟨C_Δ, hC_Δ⟩ := hδ_neg_big.bound
  let r_tot : ℝ := min R_Λ r_F
  have hr_tot_pos : 0 < r_tot := lt_min hR_Λ_pos hrF_pos
  have hev_small : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
      |h| < r_tot ∧ ‖w h - z₀‖ < r_tot ∧ ‖Δ h‖ < r_tot ∧
        ‖Δ h‖ ≤ max C_Δ 0 * |h| ^ (p + 1) := by
    have hh_ball : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |h| < r_tot := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_tot_pos] with h hh
      simpa [Real.dist_eq] using hh
    have hw_ball : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ‖w h - z₀‖ < r_tot := by
      have hc : ContinuousAt (fun h : ℝ ↦ ‖w h - z₀‖) 0 :=
        continuous_norm.continuousAt.comp (hw_cont.sub continuousAt_const)
      exact hc.tendsto.eventually (Iio_mem_nhds (by simpa [hw0] using hr_tot_pos))
    have hΔ_ball : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ‖Δ h‖ < r_tot := by
      have hc : ContinuousAt (fun h : ℝ ↦ ‖Δ h‖) 0 := continuous_norm.continuousAt.comp hΔ_cont
      exact hc.tendsto.eventually (Iio_mem_nhds (by simpa [hΔ0] using hr_tot_pos))
    filter_upwards [hh_ball, hw_ball, hΔ_ball, hC_Δ] with h h1 h2 h3 h4
    refine ⟨h1, h2, h3, h4.trans ?_⟩
    rw [Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C_Λ + M_2 * max C_Δ 0) * max C_Δ 0, ?_⟩
  filter_upwards [hev_small] with h ⟨hh_rt, hw_rt, hΔ_rt, hΔ_bound⟩
  have hsymm_z0 : F h (w h - z₀) (Δ h) = z₀ := by
    have h1 := composeStep_diag_eq_add_sub f α (-h) z₀
    have h2 : Ψ h (Ψ (-h) (z₀, z₀)) = (z₀, z₀) := by
      simpa [neg_neg] using SymmetricComposition.composeStep_neg_self_of_reverse_eq
        (duplicatedLeapfrog_neg_self f) hrev (-h) (z₀, z₀)
    have h3 : (w h + Δ h, w h - Δ h) = Ψ (-h) (z₀, z₀) := h1.symm
    have h4 : z₀ + (w h - z₀) + Δ h = w h + Δ h := by abel
    have h5 : z₀ + (w h - z₀) - Δ h = w h - Δ h := by abel
    simp only [F, h4, h5, h3, h2, midpointProj_diag]
  have hF_zero_eq : F h (w h - z₀) 0 = midpointProjectedStep f α h (w h) := by
    simp [F, midpointProjectedStep_def, Ψ]
  have hdiff_eq : midpointProjectedStep f α h (midpointProjectedStep f α (-h) z₀) - z₀ =
      F h (w h - z₀) 0 - F h (w h - z₀) (Δ h) := by
    rw [hF_zero_eq, hsymm_z0]
  rw [hdiff_eq, norm_sub_rev]
  have hquad := hF_quad (hh_rt.trans_le (min_le_right _ _)) (hw_rt.trans_le (min_le_right _ _))
    (hΔ_rt.trans_le (min_le_right _ _))
  rw [hDF_zero] at hquad
  have hΛ_b : ‖Λ h (w h - z₀)‖ ≤ C_Λ * |h| ^ (p + 1) :=
    hΛ_unif (hh_rt.trans_le (min_le_left _ _))
      ((hw_rt.trans_le (min_le_left _ _)).le)
  have hexp : (2 * p + 1) + 1 = (p + 1) + (p + 1) := by omega
  rw [Real.norm_eq_abs, abs_pow, hexp, pow_add]
  have hinner : ‖Λ h (w h - z₀)‖ + M_2 * ‖Δ h‖ ≤ (C_Λ + M_2 * max C_Δ 0) * |h| ^ (p + 1) := by
    calc
      ‖Λ h (w h - z₀)‖ + M_2 * ‖Δ h‖
          ≤ C_Λ * |h| ^ (p + 1) + M_2 * (max C_Δ 0 * |h| ^ (p + 1)) :=
            add_le_add hΛ_b (mul_le_mul_of_nonneg_left hΔ_bound hM_2_nonneg)
      _ = (C_Λ + M_2 * max C_Δ 0) * |h| ^ (p + 1) := by ring
  calc
    ‖F h (w h - z₀) (Δ h) - F h (w h - z₀) 0‖
        ≤ (‖Λ h (w h - z₀)‖ + M_2 * ‖Δ h‖) * ‖Δ h‖ := hquad
    _ ≤ ((C_Λ + M_2 * max C_Δ 0) * |h| ^ (p + 1)) * (max C_Δ 0 * |h| ^ (p + 1)) :=
          mul_le_mul hinner hΔ_bound (norm_nonneg _)
            (mul_nonneg (by positivity) (pow_nonneg (abs_nonneg _) _))
    _ = (C_Λ + M_2 * max C_Δ 0) * max C_Δ 0 * (|h| ^ (p + 1) * |h| ^ (p + 1)) := by ring

/-- Pseudosymmetry of order `5` (`\mathcal{O}(h^6)`) for `s = 1`, `α = [1]`
(`extendedrk.tex` line 108). -/
theorem isBigO_midpointProjectedStep_comp_neg_one {f : Z → Z} (hf : ContDiff ℝ ∞ f) (z₀ : Z) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦ midpointProjectedStep f [1] h (midpointProjectedStep f [1] (-h) z₀) - z₀)
      (fun h : ℝ ↦ h ^ 6) := by
  have hord : SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) 2
      (SymmetricComposition.composeStep (duplicatedLeapfrog f) [1]) := by
    intro w₀ w hw_cd hw0 hw_ode
    have h1 : SymmetricComposition.composeStep (duplicatedLeapfrog f) [1] =
        duplicatedLeapfrog f := by
      funext h z
      exact (SymmetricComposition.composeStep_cons _ _ _ _ _).trans
        (by simp [SymmetricComposition.composeStep_nil])
    rw [h1]
    exact hasSmoothLocalOrderFor_duplicatedLeapfrog hf w₀ w hw_cd hw0 hw_ode
  exact isBigO_midpointProjectedStep_comp_neg hf rfl hord z₀

/-- Pseudosymmetry of order `9` (`\mathcal{O}(h^{10})`) for the `3`-stage Yoshida triple-jump
midpoint-projected method (`extendedrk.tex` line 108). -/
theorem isBigO_midpointProjectedStep_comp_neg_yoshidaTriple {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    (z₀ : Z) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦
        midpointProjectedStep f (SymmetricComposition.yoshidaTripleWeights 1) h
          (midpointProjectedStep f (SymmetricComposition.yoshidaTripleWeights 1) (-h) z₀) - z₀)
      (fun h : ℝ ↦ h ^ 10) :=
  isBigO_midpointProjectedStep_comp_neg hf
    (SymmetricComposition.isYoshidaSuzukiWeights_yoshidaTripleWeights (n := 1) (le_refl 1)).1
    ((hasSmoothLocalOrderFor_duplicatedLeapfrog hf).composeStep_of_yoshidaSuzuki (n := 1)
      (le_refl 1) (contDiff_duplicatedLeapfrog hf) (duplicatedLeapfrog_zero f)
      (duplicatedLeapfrog_neg_self f)
      (SymmetricComposition.isYoshidaSuzukiWeights_yoshidaTripleWeights (n := 1) (le_refl 1))) z₀

/-- Pseudosymmetry of order `9` (`\mathcal{O}(h^{10})`) for the `5`-stage Suzuki midpoint-projected
method (`extendedrk.tex` line 108). -/
theorem isBigO_midpointProjectedStep_comp_neg_suzukiFive {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    (z₀ : Z) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦
        midpointProjectedStep f (SymmetricComposition.suzukiFiveWeights 1) h
          (midpointProjectedStep f (SymmetricComposition.suzukiFiveWeights 1) (-h) z₀) - z₀)
      (fun h : ℝ ↦ h ^ 10) :=
  isBigO_midpointProjectedStep_comp_neg hf
    (SymmetricComposition.isYoshidaSuzukiWeights_suzukiFiveWeights (n := 1) (le_refl 1)).1
    ((hasSmoothLocalOrderFor_duplicatedLeapfrog hf).composeStep_of_yoshidaSuzuki (n := 1)
      (le_refl 1) (contDiff_duplicatedLeapfrog hf) (duplicatedLeapfrog_zero f)
      (duplicatedLeapfrog_neg_self f)
      (SymmetricComposition.isYoshidaSuzukiWeights_suzukiFiveWeights (n := 1) (le_refl 1))) z₀

end PseudosymplecticAndPseudosymmetric

end Papers.arxiv_2308_06516
