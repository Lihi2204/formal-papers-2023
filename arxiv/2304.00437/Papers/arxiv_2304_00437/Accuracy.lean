module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingcheng Lu and Eitan Tadmor, "Revisting high-resolution schemes with van Albada slope limiter",
arXiv:2304.00437 (v2), https://arxiv.org/abs/2304.00437. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2304_00437.Limiters

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Point-Value Spatial Accuracy and Smooth-Extremum Behaviour of the van Albada Limiter

Formalization of the point-value second-order spatial accuracy analysis, local Taylor remainder
infrastructure, and smooth-extremum behavior of the simplified van Albada limiter from Sections 1
and 3.1 of Lu and Tadmor (arXiv:2304.00437v2):

1. **Point-value and cell-average van Albada numerical derivatives**: point-value reconstruction
   `vaPointDeriv`, centered cell average `cellAvgCentered`, cell-average reconstruction
   `vaCellAvgDeriv`, and exact identifications with `vanAlbadaSlope` and `cellAverageInt` on
   uniform grid centers (`vaPointDeriv_cellCenter`, `cellAvgCentered_cellCenter`,
   `vaCellAvgDeriv_cellCenter`).
2. **Local Taylor remainder and van Albada asymptotic infrastructure**: `taylorBoundOfContDiffAt`,
   `isBigONhdsNEOfBound`, `vanAlbadaTaylorAsymptotic`, and `vanAlbadaSecondOrderAsymptotic`
   (shared with `Papers.arxiv_2304_00437.CellAverageAccuracy`).
3. **Point-value Taylor asymptotics and reconstruction accuracy**: exact third-order asymptotic
   expansion `vaPointDeriv_isBigO_cube` for $C^4$ functions with $u'(x) \neq 0$, the regularized
   $\varepsilon$-van Albada equivalence `vanAlbadaEps_sub_vanAlbada_isBigO_cube` and expansion
   `vaPointDerivEps_isBigO_cube`, the $O(\Delta x^2)$ second-order accuracy corollary
   `vaPointDeriv_second_order` under $C^3$ regularity, the $O(\Delta x^2)$ pointwise MUSCL
   reconstruction error bounds `musclLinearPoly_point_error_bound` and
   `musclLinearPoly_vaPoint_zero_cell_error_bound`, the non-degenerate non-polynomial witness
   `exists_vaPointDeriv_second_order_witness`, and the `minmodSlope` accuracy bounds
   `minmodSlope_first_order` and `minmod_musclLinearPoly_point_error_bound`.
4. **Point-value behaviour at and near smooth extrema**: exact vanishing on $t \mapsto t^2$ at $0$
   (`vaPointDeriv_sq_zero`), smooth nonzero behavior vs. `minmod` / `minmodTheta` clipping on
   shifted quadratics $t \mapsto (t - \alpha h)^2$ for $|\alpha| < 1/2$ (`vaPointDeriv_shifted_sq`,
   `minmod_shifted_sq_eq_zero`, `minmodTheta_shifted_sq_eq_zero`, `vaPointDeriv_shifted_sq_ne_zero`,
   `contDiff_vaPointDeriv_shifted_sq`), the $O(\Delta x)$ critical-point bound
   `vaPointDeriv_isBigO_at_extremum`, and the near-extremum $O(\Delta x)$ slope-accuracy bounds
   `vaPointDeriv_near_extremum_bound` and `vaPointDeriv_near_extremum_isBigO`.

## Main declarations

- `Papers.arxiv_2304_00437`:
  - `vaPointDeriv`, `vaPointDeriv_def`, `vaPointDeriv_const`, `vaPointDeriv_cellCenter`
  - `cellAvgCentered`, `cellAvgCentered_def`, `cellAvgCentered_const`,
    `cellAvgCentered_cellCenter`
  - `vaCellAvgDeriv`, `vaCellAvgDeriv_def`, `vaCellAvgDeriv_const`, `vaCellAvgDeriv_cellCenter`
  - `taylorBoundOfContDiffAt`, `isBigONhdsNEOfBound`, `vanAlbadaTaylorAsymptotic`,
    `vanAlbadaSecondOrderAsymptotic`
  - `vaPointDeriv_isBigO_cube`, `vaPointDeriv_second_order`, `musclLinearPoly_point_error_bound`,
    `musclLinearPoly_vaPoint_zero_cell_error_bound`, `exists_vaPointDeriv_second_order_witness`,
    `minmodSlope_first_order`, `minmod_musclLinearPoly_point_error_bound`,
    `vanAlbadaEps_sub_vanAlbada_isBigO_cube`, `vaPointDerivEps_isBigO_cube`
  - `vaPointDeriv_sq_zero`, `vaPointDeriv_shifted_sq`, `minmod_shifted_sq_eq_zero`,
    `minmodTheta_shifted_sq_eq_zero`, `vaPointDeriv_shifted_sq_ne_zero`,
    `contDiff_vaPointDeriv_shifted_sq`, `vaPointDeriv_isBigO_at_extremum`,
    `vaPointDeriv_near_extremum_bound`, `vaPointDeriv_near_extremum_isBigO`

## Source correspondence

Corresponds to `Lu+Tadmor-VA_limiter-r.tex` (arXiv:2304.00437v2):
- Section 1 and Section 3.1: `vaPointDeriv`, `vaPointDeriv_isBigO_cube`,
  `vanAlbadaEps_sub_vanAlbada_isBigO_cube`, `vaPointDerivEps_isBigO_cube`,
  `vaPointDeriv_second_order`, `musclLinearPoly_point_error_bound`,
  `musclLinearPoly_vaPoint_zero_cell_error_bound`, `minmodSlope_first_order`,
  `minmod_musclLinearPoly_point_error_bound`.
- Section 3.1: definitions `cellAvgCentered` and `vaCellAvgDeriv` (with the
  cell-average asymptotic expansion and statement-discrepancy counterexamples in
  `Papers/arxiv_2304_00437/CellAverageAccuracy.lean`).
- Section 1 and Section 3.1 (smooth extrema, near-extremum accuracy, and comparison with minmod):
  `vaPointDeriv_sq_zero`, `vaPointDeriv_shifted_sq`, `minmod_shifted_sq_eq_zero`,
  `minmodTheta_shifted_sq_eq_zero`, `vaPointDeriv_shifted_sq_ne_zero`,
  `contDiff_vaPointDeriv_shifted_sq`, `vaPointDeriv_isBigO_at_extremum`,
  `vaPointDeriv_near_extremum_bound`, `vaPointDeriv_near_extremum_isBigO`.

## Source notes

See `Papers/arxiv_2304_00437/CellAverageAccuracy.lean` and the `## Formalization Notes` section of
`Papers/arxiv_2304_00437/README.md` for the two typographical discrepancies in equation (3.3).
-/

@[expose] public section

namespace Papers.arxiv_2304_00437

open NumericalAnalysis.FiniteVolume
open scoped Topology

/-! ### 1. Point-Value and Cell-Average Numerical Derivatives -/

section NumericalDerivatives

/-- Point-value van Albada numerical derivative
$\psi_{\mathrm{vA}}\bigl(\frac{u(x) - u(x - \Delta x)}{\Delta x},
\frac{u(x + \Delta x) - u(x)}{\Delta x}\bigr)$. -/
noncomputable def vaPointDeriv (u : ℝ → ℝ) (x dx : ℝ) : ℝ :=
  vanAlbada ((u x - u (x - dx)) / dx) ((u (x + dx) - u x) / dx)

/-- Definitional unfolding of `vaPointDeriv`. -/
theorem vaPointDeriv_def (u : ℝ → ℝ) (x dx : ℝ) :
    vaPointDeriv u x dx = vanAlbada ((u x - u (x - dx)) / dx) ((u (x + dx) - u x) / dx) := rfl

@[simp]
theorem vaPointDeriv_const (c x dx : ℝ) : vaPointDeriv (fun _ ↦ c) x dx = 0 := by
  simp [vaPointDeriv_def]

/-- On a uniform grid with cell centers $x_k = k\,\Delta x$, `vaPointDeriv` equals the scaled grid
slope `vanAlbadaSlope (fun k ↦ u (cellCenter dx k)) j / dx`. -/
theorem vaPointDeriv_cellCenter (dx : ℝ) (u : ℝ → ℝ) (j : ℤ) :
    vaPointDeriv u (cellCenter dx j) dx =
      vanAlbadaSlope (fun k ↦ u (cellCenter dx k)) j / dx := by
  rw [vaPointDeriv_def, vanAlbadaSlope_def, vanAlbada_div]
  have hsub : cellCenter dx j - dx = cellCenter dx (j - 1) := by
    rw [cellCenter_def, cellCenter_def, Int.cast_sub, Int.cast_one]; ring
  have hadd : cellCenter dx j + dx = cellCenter dx (j + 1) := by
    rw [cellCenter_def, cellCenter_def, Int.cast_add, Int.cast_one]; ring
  rw [hsub, hadd]

/-- Centered cell average $\bar{u}(x, \Delta x) =
\frac{1}{\Delta x}\int_{x - \Delta x / 2}^{x + \Delta x / 2} u(s)\,ds$. -/
noncomputable def cellAvgCentered (u : ℝ → ℝ) (x dx : ℝ) : ℝ :=
  dx⁻¹ * ∫ s in (x - dx / 2)..(x + dx / 2), u s

/-- Definitional unfolding of `cellAvgCentered`. -/
theorem cellAvgCentered_def (u : ℝ → ℝ) (x dx : ℝ) :
    cellAvgCentered u x dx = dx⁻¹ * ∫ s in (x - dx / 2)..(x + dx / 2), u s := rfl

/-- For nonzero mesh width $\Delta x \neq 0$, the centered cell average of a constant function
equals that constant. -/
theorem cellAvgCentered_const {dx : ℝ} (hdx : dx ≠ 0) (c x : ℝ) :
    cellAvgCentered (fun _ ↦ c) x dx = c := by
  rw [cellAvgCentered_def, intervalIntegral.integral_const, smul_eq_mul]
  have hlen : x + dx / 2 - (x - dx / 2) = dx := by ring
  rw [hlen, ← mul_assoc, inv_mul_cancel₀ hdx, one_mul]

/-- At any uniform grid cell center $x_j = j\,\Delta x$, `cellAvgCentered` coincides identically
with `cellAverageInt`. -/
theorem cellAvgCentered_cellCenter (dx : ℝ) (u : ℝ → ℝ) (j : ℤ) :
    cellAvgCentered u (cellCenter dx j) dx = cellAverageInt dx u j := by
  rw [cellAvgCentered_def, cellAverageInt_def, smul_eq_mul, cellCenter_def, cellLeftEdge_def,
    cellRightEdge_def]
  have hlo : (j : ℝ) * dx - dx / 2 = ((j : ℝ) - 1 / 2) * dx := by ring
  have hhi : (j : ℝ) * dx + dx / 2 = ((j : ℝ) + 1 / 2) * dx := by ring
  rw [hlo, hhi]

/-- Cell-average van Albada numerical derivative
$\psi_{\mathrm{vA}}\bigl(\frac{\bar{u}(x) - \bar{u}(x - \Delta x)}{\Delta x},
\frac{\bar{u}(x + \Delta x) - \bar{u}(x)}{\Delta x}\bigr)$. -/
noncomputable def vaCellAvgDeriv (u : ℝ → ℝ) (x dx : ℝ) : ℝ :=
  vanAlbada
    ((cellAvgCentered u x dx - cellAvgCentered u (x - dx) dx) / dx)
    ((cellAvgCentered u (x + dx) dx - cellAvgCentered u x dx) / dx)

/-- Definitional unfolding of `vaCellAvgDeriv`. -/
theorem vaCellAvgDeriv_def (u : ℝ → ℝ) (x dx : ℝ) :
    vaCellAvgDeriv u x dx =
      vanAlbada
        ((cellAvgCentered u x dx - cellAvgCentered u (x - dx) dx) / dx)
        ((cellAvgCentered u (x + dx) dx - cellAvgCentered u x dx) / dx) := rfl

@[simp]
theorem vaCellAvgDeriv_const (c x dx : ℝ) : vaCellAvgDeriv (fun _ ↦ c) x dx = 0 := by
  by_cases hdx : dx = 0
  · subst hdx; simp [vaCellAvgDeriv_def]
  · simp [vaCellAvgDeriv_def, cellAvgCentered_const hdx]

/-- On a uniform grid with cell centers $x_k = k\,\Delta x$, `vaCellAvgDeriv` equals the scaled
grid slope `vanAlbadaSlope (cellAverageInt dx u) j / dx`. -/
theorem vaCellAvgDeriv_cellCenter (dx : ℝ) (u : ℝ → ℝ) (j : ℤ) :
    vaCellAvgDeriv u (cellCenter dx j) dx = vanAlbadaSlope (cellAverageInt dx u) j / dx := by
  rw [vaCellAvgDeriv_def, vanAlbadaSlope_def, vanAlbada_div]
  have hsub : cellCenter dx j - dx = cellCenter dx (j - 1) := by
    rw [cellCenter_def, cellCenter_def, Int.cast_sub, Int.cast_one]; ring
  have hadd : cellCenter dx j + dx = cellCenter dx (j + 1) := by
    rw [cellCenter_def, cellCenter_def, Int.cast_add, Int.cast_one]; ring
  rw [hsub, hadd, cellAvgCentered_cellCenter, cellAvgCentered_cellCenter,
    cellAvgCentered_cellCenter]

end NumericalDerivatives

/-! ### 2. Local Taylor Remainder and van Albada Asymptotic Infrastructure -/

section TaylorInfrastructure

/-- Local Lagrange-remainder Taylor bound around `x₀` for a `C^{n+1}` function `u`. -/
theorem taylorBoundOfContDiffAt {u : ℝ → ℝ} {x₀ : ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u x₀) :
    ∃ r > 0, ∃ C ≥ 0,
      ContinuousOn u (Set.Icc (x₀ - r) (x₀ + r)) ∧
      ∀ s : ℝ, |s| ≤ r →
        |u (x₀ + s) - ∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x₀| ≤ C * |s| ^ (n + 1) := by
  obtain ⟨v, hv_nhds, hv_cd⟩ := hu.contDiffOn le_rfl (by simp)
  rcases Metric.mem_nhds_iff.mp hv_nhds with ⟨δ, hδ_pos, hδ_sub⟩
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hIcc_sub : Set.Icc (x₀ - r) (x₀ + r) ⊆ Metric.ball x₀ δ := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [r] at hy
    constructor <;> linarith [hy.1, hy.2]
  have hIcc_cd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u (Set.Icc (x₀ - r) (x₀ + r)) :=
    hv_cd.mono (hIcc_sub.trans hδ_sub)
  have hIcc_cont : ContinuousOn u (Set.Icc (x₀ - r) (x₀ + r)) := hIcc_cd.continuousOn
  have hlt_ab : x₀ - r < x₀ + r := by linarith
  have hball_cd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u (Metric.ball x₀ δ) :=
    hv_cd.mono hδ_sub
  have hderiv_cont : ContinuousOn (iteratedDeriv (n + 1) u) (Set.Icc (x₀ - r) (x₀ + r)) := by
    have heq : Set.EqOn (iteratedDerivWithin (n + 1) u (Set.Icc (x₀ - r) (x₀ + r)))
        (iteratedDeriv (n + 1) u) (Set.Icc (x₀ - r) (x₀ + r)) := fun y hy ↦
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt_ab)
        (hball_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hIcc_sub hy))) hy
    exact (hIcc_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlt_ab)).congr
      fun y hy ↦ (heq hy).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  let C : ℝ := M₀ / (Nat.factorial (n + 1) : ℝ)
  have hC_nn : 0 ≤ C := div_nonneg hM₀_nn (by positivity)
  refine ⟨r, hr_pos, C, hC_nn, hIcc_cont, fun s hs ↦ ?_⟩
  by_cases hs0 : s = 0
  · subst hs0
    simp only [add_zero, abs_zero, zero_pow (Nat.succ_ne_zero n), mul_zero]
    have hsum : (∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (0 : ℝ) ^ k) * iteratedDeriv k u x₀) = u x₀ := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsum, sub_self, abs_zero]
  · have hne : x₀ ≠ x₀ + s := fun h ↦ hs0 (by linarith)
    have hy_mem : x₀ + s ∈ Set.Icc (x₀ - r) (x₀ + r) := by
      rcases abs_le.mp hs with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hx₀_mem : x₀ ∈ Set.Icc (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
    have huIcc_sub : Set.uIcc x₀ (x₀ + s) ⊆ Set.Icc (x₀ - r) (x₀ + r) :=
      Set.uIcc_subset_Icc hx₀_mem hy_mem
    have huIcc_cd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u (Set.uIcc x₀ (x₀ + s)) :=
      hIcc_cd.mono huIcc_sub
    obtain ⟨x', hx'u, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne huIcc_cd
    have htaylor_eq : taylorWithinEval u n (Set.uIcc x₀ (x₀ + s)) x₀ (x₀ + s) =
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x₀ := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hku : ContDiffAt ℝ (k : WithTop ℕ∞) u x₀ := hu.of_le (mod_cast hk_le)
      have heq : iteratedDerivWithin k u (Set.uIcc x₀ (x₀ + s)) x₀ = iteratedDeriv k u x₀ :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hku Set.left_mem_uIcc
      rw [smul_eq_mul, add_sub_cancel_left, heq]
    rw [← htaylor_eq, hrem, add_sub_cancel_left]
    have hx'_mem : x' ∈ Set.Icc (x₀ - r) (x₀ + r) :=
      huIcc_sub (Set.Ioo_subset_Icc_self hx'u)
    have hbound_x' : |iteratedDeriv (n + 1) u x'| ≤ M₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using hM x' hx'_mem) (le_max_left M 0)
    rw [abs_div, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ))]
    calc |iteratedDeriv (n + 1) u x'| * |s| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
        ≤ M₀ * |s| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by gcongr
      _ = C * |s| ^ (n + 1) := by dsimp only [C]; ring

/-- Punctured-neighborhood `O` criterion from a uniform local bound on `0 < |x| ≤ r`. -/
theorem isBigONhdsNEOfBound {f g : ℝ → ℝ}
    (h : ∃ r > 0, ∃ C : ℝ, ∀ x : ℝ, x ≠ 0 → |x| ≤ r → |f x| ≤ C * |g x|) :
    f =O[𝓝[≠] (0 : ℝ)] g := by
  rcases h with ⟨r, hr, C, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [_root_.eventually_nhdsWithin_iff]
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with x hx hne
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  simpa only [Real.norm_eq_abs] using hC x hne hx

private lemma isBigO_id_one_nhdsNE :
    (fun h : ℝ ↦ h) =O[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
  (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

private lemma isBigO_sq_one_nhdsNE :
    (fun h : ℝ ↦ h ^ 2) =O[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
  (isBigO_id_one_nhdsNE.mul isBigO_id_one_nhdsNE).congr'
    (Filter.Eventually.of_forall fun h ↦ by ring) (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma isBigO_sq_id_nhdsNE :
    (fun h : ℝ ↦ h ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
  (isBigO_id_one_nhdsNE.mul (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) _)).congr'
    (Filter.Eventually.of_forall fun h ↦ by ring) (Filter.Eventually.of_forall fun h ↦ by ring)

private lemma isBigO_cube_id_nhdsNE :
    (fun h : ℝ ↦ h ^ 3) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
  (isBigO_sq_one_nhdsNE.mul (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) _)).congr'
    (Filter.Eventually.of_forall fun h ↦ by ring) (Filter.Eventually.of_forall fun h ↦ by ring)

private lemma isBigO_pow4_cube_nhdsNE :
    (fun h : ℝ ↦ h ^ 4) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 :=
  ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) _).mul isBigO_id_one_nhdsNE).congr'
    (Filter.Eventually.of_forall fun h ↦ by ring) (Filter.Eventually.of_forall fun h ↦ by ring)

private lemma inv_sum_sq_isBigO_one {c₁ : ℝ} (hc₁ : c₁ ≠ 0) {a b : ℝ → ℝ}
    (ha_sub : (fun h ↦ a h - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h)
    (hb_sub : (fun h ↦ b h - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h) :
    Filter.Tendsto a (𝓝[≠] (0 : ℝ)) (𝓝 c₁) ∧
    Filter.Tendsto b (𝓝[≠] (0 : ℝ)) (𝓝 c₁) ∧
    (∀ᶠ h in 𝓝[≠] (0 : ℝ), c₁ ^ 2 ≤ a h ^ 2 + b h ^ 2) ∧
    (fun h ↦ (a h ^ 2 + b h ^ 2)⁻¹) =O[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
  have ha_t : Filter.Tendsto a (𝓝[≠] (0 : ℝ)) (𝓝 c₁) := by
    have h0 := ha_sub.trans_tendsto (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    simpa using h0.add_const c₁
  have hb_t : Filter.Tendsto b (𝓝[≠] (0 : ℝ)) (𝓝 c₁) := by
    have h0 := hb_sub.trans_tendsto (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    simpa using h0.add_const c₁
  have hD_t : Filter.Tendsto (fun h ↦ a h ^ 2 + b h ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * c₁ ^ 2)) := by
    simpa [two_mul] using (ha_t.pow 2).add (hb_t.pow 2)
  have hc1sq : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁
  have hD_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), c₁ ^ 2 ≤ a h ^ 2 + b h ^ 2 :=
    hD_t.eventually (Ici_mem_nhds (by linarith))
  refine ⟨ha_t, hb_t, hD_ev, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(c₁ ^ 2)⁻¹, hD_ev.mono fun h hh ↦ ?_⟩
  have hD_pos : 0 < a h ^ 2 + b h ^ 2 := lt_of_lt_of_le hc1sq hh
  simpa [Real.norm_eq_abs, abs_of_pos hD_pos] using inv_anti₀ hc1sq hh

/-- Third-order asymptotic expansion of `vanAlbada (a h) (b h)` as `h → 0` (`h ≠ 0`) when
`a h = c₁ - c₂ h + α h² + O(h³)` and `b h = c₁ + c₂ h + α h² + O(h³)` with `c₁ ≠ 0`. -/
theorem vanAlbadaTaylorAsymptotic {c₁ c₂ α : ℝ} (hc₁ : c₁ ≠ 0) {a b : ℝ → ℝ}
    (ha : (fun h ↦ a h - (c₁ - c₂ * h + α * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3)
    (hb : (fun h ↦ b h - (c₁ + c₂ * h + α * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3) :
    (fun h ↦ vanAlbada (a h) (b h) - (c₁ + (α - 2 * c₂ ^ 2 / c₁) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
      fun h ↦ h ^ 3 := by
  let e₁ : ℝ → ℝ := fun h ↦ a h - (c₁ - c₂ * h + α * h ^ 2)
  let e₂ : ℝ → ℝ := fun h ↦ b h - (c₁ + c₂ * h + α * h ^ 2)
  have ha_sub : (fun h ↦ a h - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h := by
    have hlin : (fun h : ℝ ↦ -c₂ * h + α * h ^ 2 + e₁ h) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
      (((Asymptotics.isBigO_refl _ _).const_mul_left (-c₂)).add
        (isBigO_sq_id_nhdsNE.const_mul_left α)).add (ha.trans isBigO_cube_id_nhdsNE)
    exact hlin.congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only [e₁]; ring)
      Filter.EventuallyEq.rfl
  have hb_sub : (fun h ↦ b h - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h := by
    have hlin : (fun h : ℝ ↦ c₂ * h + α * h ^ 2 + e₂ h) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
      (((Asymptotics.isBigO_refl _ _).const_mul_left c₂).add
        (isBigO_sq_id_nhdsNE.const_mul_left α)).add (hb.trans isBigO_cube_id_nhdsNE)
    exact hlin.congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only [e₂]; ring)
      Filter.EventuallyEq.rfl
  obtain ⟨ha_t, hb_t, hD_ev, hinv_bdd⟩ := inv_sum_sq_isBigO_one hc₁ ha_sub hb_sub
  have hc1sq_pos : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁
  have hD_sub : (fun h ↦ (a h ^ 2 + b h ^ 2) - 2 * c₁ ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h := by
    have ha2 : (fun h ↦ a h ^ 2 - c₁ ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
      (ha_sub.mul ((ha_t.isBigO_one ℝ).add (Asymptotics.isBigO_const_one ℝ c₁ _))).congr'
        (Filter.Eventually.of_forall fun h ↦ by ring) (Filter.Eventually.of_forall fun h ↦ by ring)
    have hb2 : (fun h ↦ b h ^ 2 - c₁ ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
      (hb_sub.mul ((hb_t.isBigO_one ℝ).add (Asymptotics.isBigO_const_one ℝ c₁ _))).congr'
        (Filter.Eventually.of_forall fun h ↦ by ring) (Filter.Eventually.of_forall fun h ↦ by ring)
    exact (ha2.add hb2).congr' (Filter.Eventually.of_forall fun h ↦ by ring) Filter.EventuallyEq.rfl
  have hN_sub : (fun h ↦ (a h - b h) ^ 2 - 4 * c₂ ^ 2 * h ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 4 := by
    have hdiff_e : (fun h ↦ e₁ h - e₂ h) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 := ha.sub hb
    have h1term : (fun h ↦ (-4 * c₂) * (h * (e₁ h - e₂ h))) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 4 :=
      (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h) _).mul hdiff_e).const_mul_left
        (-4 * c₂)).congr' (Filter.Eventually.of_forall fun h ↦ by ring)
        (Filter.Eventually.of_forall fun h ↦ by ring)
    have h2term : (fun h ↦ (e₁ h - e₂ h) ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 4 := by
      have h6 : (fun h ↦ (e₁ h - e₂ h) ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ (h ^ 3) ^ 2 :=
        (hdiff_e.mul hdiff_e).congr' (Filter.Eventually.of_forall fun h ↦ by ring)
          (Filter.Eventually.of_forall fun h ↦ by ring)
      have h6_4 : (fun h : ℝ ↦ (h ^ 3) ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 4 :=
        ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 4) _).mul isBigO_sq_one_nhdsNE).congr'
          (Filter.Eventually.of_forall fun h ↦ by ring)
          (Filter.Eventually.of_forall fun h ↦ by ring)
      exact h6.trans h6_4
    refine (h1term.add h2term).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      Filter.EventuallyEq.rfl
    have hab : a h - b h = -2 * c₂ * h + (e₁ h - e₂ h) := by dsimp only [e₁, e₂]; ring
    dsimp only; rw [hab]; ring
  have hQ_sub : (fun h ↦ (a h - b h) ^ 2 / (a h ^ 2 + b h ^ 2) - (2 * c₂ ^ 2 / c₁ ^ 2) * h ^ 2) =O[
      𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 := by
    have hnum1 : (fun h ↦ ((a h - b h) ^ 2 - 4 * c₂ ^ 2 * h ^ 2) * (2 * c₁ ^ 2)) =O[
        𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 :=
      ((hN_sub.trans isBigO_pow4_cube_nhdsNE).const_mul_left (2 * c₁ ^ 2)).congr'
        (Filter.Eventually.of_forall fun h ↦ by ring) Filter.EventuallyEq.rfl
    have hnum2 : (fun h ↦ 4 * c₂ ^ 2 * h ^ 2 * (2 * c₁ ^ 2 - (a h ^ 2 + b h ^ 2))) =O[
        𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 :=
      (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) _).mul hD_sub.neg_left).const_mul_left
        (4 * c₂ ^ 2)).congr' (Filter.Eventually.of_forall fun h ↦ by ring)
        (Filter.Eventually.of_forall fun h ↦ by ring)
    have hinv_scaled : (fun h ↦ ((a h ^ 2 + b h ^ 2) * (2 * c₁ ^ 2))⁻¹) =O[
        𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      (hinv_bdd.const_mul_left (2 * c₁ ^ 2)⁻¹).congr'
        (Filter.Eventually.of_forall fun h ↦ (mul_inv_rev (a h ^ 2 + b h ^ 2) (2 * c₁ ^ 2)).symm)
        Filter.EventuallyEq.rfl
    refine ((hnum1.add hnum2).mul hinv_scaled).congr' (hD_ev.mono fun h hh ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ by ring)
    have hD_ne : a h ^ 2 + b h ^ 2 ≠ 0 := (lt_of_lt_of_le hc1sq_pos hh).ne'
    field_simp [hD_ne, hc₁]; ring
  have hQ_one : (fun h ↦ 1 - (a h - b h) ^ 2 / (a h ^ 2 + b h ^ 2)) =O[
      𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    have hQ_t : Filter.Tendsto (fun h ↦ (a h - b h) ^ 2 / (a h ^ 2 + b h ^ 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hpow3 : Filter.Tendsto (fun h : ℝ ↦ h ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_pow 3 : Continuous fun h : ℝ ↦ h ^ 3).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h0 := hQ_sub.trans_tendsto hpow3
      have h20 : Filter.Tendsto (fun h : ℝ ↦ (2 * c₂ ^ 2 / c₁ ^ 2) * h ^ 2)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using (((continuous_pow 2 : Continuous fun h : ℝ ↦ h ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds).const_mul (2 * c₂ ^ 2 / c₁ ^ 2)
      simpa using h0.add h20
    exact (tendsto_const_nhds.sub hQ_t).isBigO_one ℝ
  have hM_sub : (fun h ↦ (a h + b h) / 2 - (c₁ + α * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 :=
    ((ha.add hb).const_mul_left (1 / 2 : ℝ)).congr'
      (Filter.Eventually.of_forall fun h ↦ by dsimp only [e₁, e₂]; ring) Filter.EventuallyEq.rfl
  have hM_one : (fun h ↦ c₁ + α * h ^ 2) =O[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (Asymptotics.isBigO_const_one ℝ c₁ _).add (isBigO_sq_one_nhdsNE.const_mul_left α)
  have ht1 : (fun h ↦ ((a h + b h) / 2 - (c₁ + α * h ^ 2)) *
      (1 - (a h - b h) ^ 2 / (a h ^ 2 + b h ^ 2))) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 :=
    (hM_sub.mul hQ_one).congr' Filter.EventuallyEq.rfl
      (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  have ht2 : (fun h ↦ (c₁ + α * h ^ 2) *
      ((2 * c₂ ^ 2 / c₁ ^ 2) * h ^ 2 - (a h - b h) ^ 2 / (a h ^ 2 + b h ^ 2))) =O[
      𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 :=
    (hM_one.mul hQ_sub.neg_left).congr' (Filter.Eventually.of_forall fun h ↦ by ring)
      (Filter.Eventually.of_forall fun _ ↦ one_mul _)
  have ht3 : (fun h : ℝ ↦ α * (2 * c₂ ^ 2 / c₁ ^ 2) * h ^ 4) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3 :=
    (isBigO_pow4_cube_nhdsNE.const_mul_left (α * (2 * c₂ ^ 2 / c₁ ^ 2))).congr'
      (Filter.Eventually.of_forall fun h ↦ by ring) Filter.EventuallyEq.rfl
  refine ((ht1.add ht2).sub ht3).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only; rw [vanAlbada_eq_central_factor]; field_simp [hc₁]; ring

/-- Second-order asymptotic approximation of `vanAlbada (a h) (b h)` as `h → 0` (`h ≠ 0`) when
`a h = c₁ - c₂ h + O(h²)` and `b h = c₁ + c₂ h + O(h²)` with `c₁ ≠ 0`. -/
theorem vanAlbadaSecondOrderAsymptotic {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) {a b : ℝ → ℝ}
    (ha : (fun h ↦ a h - (c₁ - c₂ * h)) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2)
    (hb : (fun h ↦ b h - (c₁ + c₂ * h)) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2) :
    (fun h ↦ vanAlbada (a h) (b h) - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2 := by
  let e₁ : ℝ → ℝ := fun h ↦ a h - (c₁ - c₂ * h)
  let e₂ : ℝ → ℝ := fun h ↦ b h - (c₁ + c₂ * h)
  have ha_sub : (fun h ↦ a h - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
    (((Asymptotics.isBigO_refl _ _).const_mul_left (-c₂)).add (ha.trans isBigO_sq_id_nhdsNE)).congr'
      (Filter.Eventually.of_forall fun h ↦ by dsimp only [e₁]; ring) Filter.EventuallyEq.rfl
  have hb_sub : (fun h ↦ b h - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
    (((Asymptotics.isBigO_refl _ _).const_mul_left c₂).add (hb.trans isBigO_sq_id_nhdsNE)).congr'
      (Filter.Eventually.of_forall fun h ↦ by dsimp only [e₂]; ring) Filter.EventuallyEq.rfl
  obtain ⟨ha_t, hb_t, _, hinv_bdd⟩ := inv_sum_sq_isBigO_one hc₁ ha_sub hb_sub
  have hdiff_h : (fun h ↦ a h - b h) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
    (((Asymptotics.isBigO_refl _ _).const_mul_left (-2 * c₂)).add
      ((ha.sub hb).trans isBigO_sq_id_nhdsNE)).congr'
      (Filter.Eventually.of_forall fun h ↦ by dsimp only [e₁, e₂]; ring) Filter.EventuallyEq.rfl
  have hQ_h2 : (fun h ↦ (a h - b h) ^ 2 / (a h ^ 2 + b h ^ 2)) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2 := by
    have hsq : (fun h ↦ (a h - b h) ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2 :=
      (hdiff_h.mul hdiff_h).congr' (Filter.Eventually.of_forall fun h ↦ by ring)
        (Filter.Eventually.of_forall fun h ↦ by ring)
    exact (hsq.mul hinv_bdd).congr' (Filter.Eventually.of_forall fun h ↦ by ring)
      (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  have hM_sub : (fun h ↦ (a h + b h) / 2 - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2 :=
    ((ha.add hb).const_mul_left (1 / 2 : ℝ)).congr'
      (Filter.Eventually.of_forall fun h ↦ by ring) Filter.EventuallyEq.rfl
  have hM_one : (fun h ↦ (a h + b h) / 2) =O[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    ((ha_t.add hb_t).div_const 2).isBigO_one ℝ
  have hMQ : (fun h ↦ ((a h + b h) / 2) * ((a h - b h) ^ 2 / (a h ^ 2 + b h ^ 2))) =O[
      𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2 :=
    (hM_one.mul hQ_h2).congr' Filter.EventuallyEq.rfl
      (Filter.Eventually.of_forall fun _ ↦ one_mul _)
  refine (hM_sub.sub hMQ).congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; rw [vanAlbada_eq_central_factor]; ring

end TaylorInfrastructure

/-! ### 3. Second-Order Accuracy of Point-Value van Albada Reconstruction -/

section PointValueAccuracy

private lemma point_slopes_order3 {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x) :
    (fun h : ℝ ↦ (u x - u (x - h)) / h - (deriv u x - (iteratedDeriv 2 u x / 2) * h +
      ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) ∧
    (fun h : ℝ ↦ (u (x + h) - u x) / h - (deriv u x + (iteratedDeriv 2 u x / 2) * h +
      ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
  obtain ⟨r, hr, C, _, _, hbound⟩ := taylorBoundOfContDiffAt (n := 3) (by simpa using hu)
  have hpoly : ∀ s : ℝ, ∑ k ∈ Finset.range 4,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x =
      u x + deriv u x * s + (iteratedDeriv 2 u x / 2) * s ^ 2 +
        ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * s ^ 3 := fun s ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, inv_one, pow_zero, pow_one, mul_one,
      iteratedDeriv_zero, iteratedDeriv_one]
    norm_num; ring
  constructor
  · refine isBigONhdsNEOfBound ⟨r, hr, C, fun h hh hh_le ↦ ?_⟩
    have hb := hbound (-h) (by simpa [abs_neg] using hh_le)
    rw [hpoly (-h), ← sub_eq_add_neg] at hb
    have hdiff : (u x - u (x - h)) / h - (deriv u x - (iteratedDeriv 2 u x / 2) * h +
        ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 2) =
        -(u (x - h) - (u x + deriv u x * -h + (iteratedDeriv 2 u x / 2) * (-h) ^ 2 +
          ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * (-h) ^ 3)) / h := by field_simp [hh]; ring
    rw [hdiff, abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hh)]
    calc |u (x - h) - (u x + deriv u x * -h + (iteratedDeriv 2 u x / 2) * (-h) ^ 2 +
            ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * (-h) ^ 3)| ≤ C * |-h| ^ 4 := hb
      _ = C * |h ^ 3| * |h| := by rw [abs_neg, abs_pow]; ring
  · refine isBigONhdsNEOfBound ⟨r, hr, C, fun h hh hh_le ↦ ?_⟩
    have hb := hbound h hh_le
    rw [hpoly h] at hb
    have hdiff : (u (x + h) - u x) / h - (deriv u x + (iteratedDeriv 2 u x / 2) * h +
        ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 2) =
        (u (x + h) - (u x + deriv u x * h + (iteratedDeriv 2 u x / 2) * h ^ 2 +
          ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 3)) / h := by field_simp [hh]; ring
    rw [hdiff, abs_div, div_le_iff₀ (abs_pos.mpr hh)]
    calc |u (x + h) - (u x + deriv u x * h + (iteratedDeriv 2 u x / 2) * h ^ 2 +
            ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 3)| ≤ C * |h| ^ 4 := hb
      _ = C * |h ^ 3| * |h| := by rw [abs_pow]; ring

/-- Exact third-order Taylor expansion for the point-value van Albada numerical derivative: if
$u$ is $C^4$ at $x$ and $u'(x) \neq 0$, then
$\psi_{\mathrm{vA}}(\partial_x^- u(x), \partial_x^+ u(x)) =
u'(x) + \bigl(\frac{1}{6} u'''(x) - \frac{1}{2} \frac{(u''(x))^2}{u'(x)}\bigr)\,\Delta x^2 +
O(\Delta x^3)$ as $\Delta x \to 0$ ($\Delta x \neq 0$). -/
theorem vaPointDeriv_isBigO_cube {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 4 u x)
    (hderiv : deriv u x ≠ 0) :
    (fun h : ℝ ↦ vaPointDeriv u x h -
      (deriv u x + ((1 / 6 : ℝ) * iteratedDeriv 3 u x -
        (1 / 2 : ℝ) * (iteratedDeriv 2 u x) ^ 2 / deriv u x) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
      fun h : ℝ ↦ h ^ 3 := by
  obtain ⟨ha, hb⟩ := point_slopes_order3 hu
  refine (vanAlbadaTaylorAsymptotic hderiv ha hb).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only
  rw [← vaPointDeriv_def, show 2 * (iteratedDeriv 2 u x / 2) ^ 2 / deriv u x =
    (1 / 2 : ℝ) * (iteratedDeriv 2 u x) ^ 2 / deriv u x by ring]

/-- Second-order spatial accuracy of the point-value van Albada numerical derivative: if $u$ is
$C^3$ at $x$ and $u'(x) \neq 0$, then
$\psi_{\mathrm{vA}}(\partial_x^- u(x), \partial_x^+ u(x)) - u'(x) = O(\Delta x^2)$ as
$\Delta x \to 0$ ($\Delta x \neq 0$). -/
theorem vaPointDeriv_second_order {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 3 u x)
    (hderiv : deriv u x ≠ 0) :
    (fun h : ℝ ↦ vaPointDeriv u x h - deriv u x) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2 := by
  obtain ⟨r, hr, C, _, _, hbound⟩ := taylorBoundOfContDiffAt (n := 2) (by simpa using hu)
  have hpoly : ∀ s : ℝ, ∑ k ∈ Finset.range 3,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x =
      u x + deriv u x * s + (iteratedDeriv 2 u x / 2) * s ^ 2 := fun s ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, inv_one, pow_zero, pow_one, mul_one,
      iteratedDeriv_zero, iteratedDeriv_one]
    norm_num; ring
  have ha : (fun h : ℝ ↦ (u x - u (x - h)) / h - (deriv u x - (iteratedDeriv 2 u x / 2) * h)) =O[
      𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2 := by
    refine isBigONhdsNEOfBound ⟨r, hr, C, fun h hh hh_le ↦ ?_⟩
    have hb := hbound (-h) (by simpa [abs_neg] using hh_le)
    rw [hpoly (-h), ← sub_eq_add_neg] at hb
    have hdiff : (u x - u (x - h)) / h - (deriv u x - (iteratedDeriv 2 u x / 2) * h) =
        -(u (x - h) - (u x + deriv u x * -h + (iteratedDeriv 2 u x / 2) * (-h) ^ 2)) / h := by
      field_simp [hh]; ring
    rw [hdiff, abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hh)]
    calc |u (x - h) - (u x + deriv u x * -h + (iteratedDeriv 2 u x / 2) * (-h) ^ 2)|
        ≤ C * |-h| ^ 3 := hb
      _ = C * |h ^ 2| * |h| := by rw [abs_neg, abs_pow]; ring
  have hb : (fun h : ℝ ↦ (u (x + h) - u x) / h - (deriv u x + (iteratedDeriv 2 u x / 2) * h)) =O[
      𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 2 := by
    refine isBigONhdsNEOfBound ⟨r, hr, C, fun h hh hh_le ↦ ?_⟩
    have hb0 := hbound h hh_le
    rw [hpoly h] at hb0
    have hdiff : (u (x + h) - u x) / h - (deriv u x + (iteratedDeriv 2 u x / 2) * h) =
        (u (x + h) - (u x + deriv u x * h + (iteratedDeriv 2 u x / 2) * h ^ 2)) / h := by
      field_simp [hh]; ring
    rw [hdiff, abs_div, div_le_iff₀ (abs_pos.mpr hh)]
    calc |u (x + h) - (u x + deriv u x * h + (iteratedDeriv 2 u x / 2) * h ^ 2)|
        ≤ C * |h| ^ 3 := hb0
      _ = C * |h ^ 2| * |h| := by rw [abs_pow]; ring
  simpa only [vaPointDeriv_def] using vanAlbadaSecondOrderAsymptotic hderiv ha hb

/-- Non-degenerate intended-domain witness for `vaPointDeriv_isBigO_cube` and
`vaPointDeriv_second_order`: for $u(t) = \exp(t)$ at $x = 0$, $u'(0) = u''(0) = u'''(0) = 1 \neq 0$,
yielding $\psi_{\mathrm{vA}}(\partial_x^- u(0), \partial_x^+ u(0)) =
1 - \frac{1}{3}\,\Delta x^2 + O(\Delta x^3)$. -/
theorem exists_vaPointDeriv_second_order_witness :
    ∃ u : ℝ → ℝ, ∃ x : ℝ, ContDiffAt ℝ 4 u x ∧ deriv u x ≠ 0 ∧
      ((fun h : ℝ ↦ vaPointDeriv u x h -
        (deriv u x + ((1 / 6 : ℝ) * iteratedDeriv 3 u x -
          (1 / 2 : ℝ) * (iteratedDeriv 2 u x) ^ 2 / deriv u x) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
        fun h : ℝ ↦ h ^ 3) ∧
      ((fun h : ℝ ↦ vaPointDeriv u x h - deriv u x) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2) :=
  ⟨Real.exp, 0, Real.contDiff_exp.contDiffAt, by simp,
    vaPointDeriv_isBigO_cube Real.contDiff_exp.contDiffAt (by simp),
    vaPointDeriv_second_order Real.contDiff_exp.contDiffAt (by simp)⟩

/-- Second-order pointwise MUSCL reconstruction accuracy away from critical points: if $u$ is
$C^3$ at $x_0$ with $u'(x_0) \neq 0$, then for sufficiently small
mesh width $h \neq 0$ and all $x$ in the cell $|x - x_0| \le |h| / 2$, the linear reconstruction
$u(x_0) + \mathrm{vaPointDeriv}\,u\,x_0\,h\,(x - x_0)$ approximates $u(x)$ with error
$O(h^2)$. -/
theorem musclLinearPoly_point_error_bound {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ 3 u x₀) (hderiv : deriv u x₀ ≠ 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ h x : ℝ, h ≠ 0 → |h| ≤ r → |x - x₀| ≤ |h| / 2 →
      |(u x₀ + vaPointDeriv u x₀ h * (x - x₀)) - u x| ≤ C * h ^ 2 := by
  have hO := vaPointDeriv_second_order hu hderiv
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₁, hC₁_ev⟩ := hO
  rw [_root_.eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₁_ev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hC₁_ev
  have hu2 : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u x₀ := by
    simpa using hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨r₂, hr₂_pos, C₂, hC₂_nn, _, hb₂⟩ := taylorBoundOfContDiffAt (n := 1) hu2
  let r : ℝ := min (δ₁ / 2) (2 * r₂)
  have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (by positivity)
  let C₁' : ℝ := max C₁ 0
  have hC₁'_nn : 0 ≤ C₁' := le_max_right C₁ 0
  let C : ℝ := C₁' * r / 2 + C₂ / 4
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨r, hr_pos, C, hC_nn, fun h x hh hh_le hx_le ↦ ?_⟩
  have hh_lt_δ₁ : dist h 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero]
    have : r ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have hslope : |vaPointDeriv u x₀ h - deriv u x₀| ≤ C₁' * h ^ 2 := by
    have h1 := hδ₁ hh_lt_δ₁ hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg h))
  have hs_le : |x - x₀| ≤ r₂ := by
    have hr_le : r ≤ 2 * r₂ := min_le_right _ _
    linarith
  have htay : |u x - (u x₀ + deriv u x₀ * (x - x₀))| ≤ C₂ * |x - x₀| ^ 2 := by
    have hb := hb₂ (x - x₀) hs_le
    have hpoly : ∑ k ∈ Finset.range 2,
        ((Nat.factorial k : ℝ)⁻¹ * (x - x₀) ^ k) * iteratedDeriv k u x₀ =
        u x₀ + deriv u x₀ * (x - x₀) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
        iteratedDeriv_zero, iteratedDeriv_one]
      ring
    simpa [hpoly, add_sub_cancel] using hb
  have hsplit : (u x₀ + vaPointDeriv u x₀ h * (x - x₀)) - u x =
      (vaPointDeriv u x₀ h - deriv u x₀) * (x - x₀) -
        (u x - (u x₀ + deriv u x₀ * (x - x₀))) := by ring
  rw [hsplit]
  calc |(vaPointDeriv u x₀ h - deriv u x₀) * (x - x₀) -
          (u x - (u x₀ + deriv u x₀ * (x - x₀)))|
      ≤ |(vaPointDeriv u x₀ h - deriv u x₀) * (x - x₀)| +
          |u x - (u x₀ + deriv u x₀ * (x - x₀))| := abs_sub _ _
    _ = |vaPointDeriv u x₀ h - deriv u x₀| * |x - x₀| +
          |u x - (u x₀ + deriv u x₀ * (x - x₀))| := by rw [abs_mul]
    _ ≤ (C₁' * h ^ 2) * (r / 2) + C₂ * (|h| / 2) ^ 2 := by
          have hx_r : |x - x₀| ≤ r / 2 := by linarith
          have h1 : |vaPointDeriv u x₀ h - deriv u x₀| * |x - x₀| ≤ (C₁' * h ^ 2) * (r / 2) :=
            mul_le_mul hslope hx_r (abs_nonneg _) (by positivity)
          have h2 : C₂ * |x - x₀| ^ 2 ≤ C₂ * (|h| / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx_le 2) hC₂_nn
          linarith
    _ = C * h ^ 2 := by
          rw [div_pow, sq_abs]
          dsimp only [C]; ring

/-- First-order accuracy of the `minmodSlope` away from critical points:
if $u$ is $C^2$ at $x$ and $u'(x) \neq 0$, then
`minmodSlope h (u (x - h)) (u x) (u (x + h)) - deriv u x = O(h)` as $h \to 0$ ($h \neq 0$). -/
theorem minmodSlope_first_order {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hderiv : deriv u x ≠ 0) :
    (fun h : ℝ ↦ minmodSlope h (u (x - h)) (u x) (u (x + h)) - deriv u x) =O[𝓝[≠] (0 : ℝ)]
      id := by
  obtain ⟨r, hr, C, hC_nn, _, hbound⟩ := taylorBoundOfContDiffAt (n := 1) (by simpa using hu)
  have hpoly : ∀ s : ℝ, ∑ k ∈ Finset.range 2,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x = u x + deriv u x * s := fun s ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
      iteratedDeriv_zero, iteratedDeriv_one]
    ring
  let r' : ℝ := min r (|deriv u x| / (2 * (C + 1)))
  have hr'_pos : 0 < r' := lt_min hr (div_pos (abs_pos.mpr hderiv) (by linarith))
  refine isBigONhdsNEOfBound ⟨r', hr'_pos, C, fun h hh hh_le ↦ ?_⟩
  have hh_r : |h| ≤ r := hh_le.trans (min_le_left _ _)
  have ha_err : |(u x - u (x - h)) / h - deriv u x| ≤ C * |h| := by
    have hb := hbound (-h) (by simpa [abs_neg] using hh_r)
    rw [hpoly (-h), ← sub_eq_add_neg] at hb
    have hdiff : (u x - u (x - h)) / h - deriv u x =
        -(u (x - h) - (u x + deriv u x * -h)) / h := by field_simp [hh]; ring
    rw [hdiff, abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hh)]
    calc |u (x - h) - (u x + deriv u x * -h)| ≤ C * |-h| ^ 2 := hb
      _ = C * |h| * |h| := by rw [abs_neg]; ring
  have hb_err : |(u (x + h) - u x) / h - deriv u x| ≤ C * |h| := by
    have hb := hbound h hh_r
    rw [hpoly h] at hb
    have hdiff : (u (x + h) - u x) / h - deriv u x =
        (u (x + h) - (u x + deriv u x * h)) / h := by field_simp [hh]; ring
    rw [hdiff, abs_div, div_le_iff₀ (abs_pos.mpr hh)]
    calc |u (x + h) - (u x + deriv u x * h)| ≤ C * |h| ^ 2 := hb
      _ = C * |h| * |h| := by ring
  have hC_lt : C * |h| < |deriv u x| := by
    have h1 : |h| ≤ |deriv u x| / (2 * (C + 1)) := hh_le.trans (min_le_right _ _)
    have h2 : C * |h| ≤ C * (|deriv u x| / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left h1 hC_nn
    have h3 : C * (|deriv u x| / (2 * (C + 1))) < |deriv u x| := by
      have hC1 : 0 < C + 1 := by linarith
      have hd_pos : 0 < |deriv u x| := abs_pos.mpr hderiv
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt h2 h3
  set a : ℝ := (u x - u (x - h)) / h
  set b : ℝ := (u (x + h) - u x) / h
  rw [minmodSlope_def]
  change |minmod a b - deriv u x| ≤ C * |id h|
  dsimp only [id_eq]
  rcases lt_or_gt_of_ne hderiv with hd_neg | hd_pos
  · have ha_lt : a - deriv u x < |deriv u x| := (abs_lt.mp (lt_of_le_of_lt ha_err hC_lt)).2
    have hb_lt : b - deriv u x < |deriv u x| := (abs_lt.mp (lt_of_le_of_lt hb_err hC_lt)).2
    rw [abs_of_neg hd_neg] at ha_lt hb_lt
    have ha_neg : a < 0 := by linarith
    have hb_neg : b < 0 := by linarith
    have hnot_pos : ¬ (0 < a ∧ 0 < b) := fun hp ↦ lt_asymm ha_neg hp.1
    rw [minmod_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_pos),
      ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨ha_neg, hb_neg⟩ hn)]
    rcases max_choice a b with hmax | hmax <;> rw [hmax]
    · exact ha_err
    · exact hb_err
  · have ha_gt : -|deriv u x| < a - deriv u x := (abs_lt.mp (lt_of_le_of_lt ha_err hC_lt)).1
    have hb_gt : -|deriv u x| < b - deriv u x := (abs_lt.mp (lt_of_le_of_lt hb_err hC_lt)).1
    rw [abs_of_pos hd_pos] at ha_gt hb_gt
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    rw [minmod_def, ite_eq_left_iff.mpr (fun hp ↦ absurd ⟨ha_pos, hb_pos⟩ hp)]
    rcases min_choice a b with hmin | hmin <;> rw [hmin]
    · exact ha_err
    · exact hb_err

/-- Second-order pointwise MUSCL reconstruction accuracy using `minmodSlope` away from critical
points: if $u$ is $C^2$ at $x_0$ with $u'(x_0) \neq 0$, then for
sufficiently small $h \neq 0$ and $|x - x_0| \le |h| / 2$, the linear reconstruction
$u(x_0) + \mathrm{minmodSlope}\,h\,u(x_0 - h)\,u(x_0)\,u(x_0 + h)\,(x - x_0)$ approximates $u(x)$
with error $O(h^2)$. -/
theorem minmod_musclLinearPoly_point_error_bound {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u x₀) (hderiv : deriv u x₀ ≠ 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ h x : ℝ, h ≠ 0 → |h| ≤ r → |x - x₀| ≤ |h| / 2 →
      |(u x₀ + minmodSlope h (u (x₀ - h)) (u x₀) (u (x₀ + h)) * (x - x₀)) - u x| ≤
        C * h ^ 2 := by
  have hO := minmodSlope_first_order hu hderiv
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₁, hC₁_ev⟩ := hO
  rw [_root_.eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₁_ev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hC₁_ev
  obtain ⟨r₂, hr₂_pos, C₂, hC₂_nn, _, hb₂⟩ := taylorBoundOfContDiffAt (n := 1) (by simpa using hu)
  let r : ℝ := min (δ₁ / 2) (2 * r₂)
  have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (by positivity)
  let C₁' : ℝ := max C₁ 0
  have hC₁'_nn : 0 ≤ C₁' := le_max_right C₁ 0
  let C : ℝ := C₁' / 2 + C₂ / 4
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨r, hr_pos, C, hC_nn, fun h x hh hh_le hx_le ↦ ?_⟩
  have hh_lt_δ₁ : dist h 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero]
    have : r ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have hslope : |minmodSlope h (u (x₀ - h)) (u x₀) (u (x₀ + h)) - deriv u x₀| ≤ C₁' * |h| := by
    have h1 := hδ₁ hh_lt_δ₁ hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (abs_nonneg h))
  have hs_le : |x - x₀| ≤ r₂ := by
    have hr_le : r ≤ 2 * r₂ := min_le_right _ _
    linarith
  have htay : |u x - (u x₀ + deriv u x₀ * (x - x₀))| ≤ C₂ * |x - x₀| ^ 2 := by
    have hb := hb₂ (x - x₀) hs_le
    have hpoly : ∑ k ∈ Finset.range 2,
        ((Nat.factorial k : ℝ)⁻¹ * (x - x₀) ^ k) * iteratedDeriv k u x₀ =
        u x₀ + deriv u x₀ * (x - x₀) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
        iteratedDeriv_zero, iteratedDeriv_one]
      ring
    simpa [hpoly, add_sub_cancel] using hb
  have hsplit : (u x₀ + minmodSlope h (u (x₀ - h)) (u x₀) (u (x₀ + h)) * (x - x₀)) - u x =
      (minmodSlope h (u (x₀ - h)) (u x₀) (u (x₀ + h)) - deriv u x₀) * (x - x₀) -
        (u x - (u x₀ + deriv u x₀ * (x - x₀))) := by ring
  rw [hsplit]
  calc |(minmodSlope h (u (x₀ - h)) (u x₀) (u (x₀ + h)) - deriv u x₀) * (x - x₀) -
          (u x - (u x₀ + deriv u x₀ * (x - x₀)))|
      ≤ |(minmodSlope h (u (x₀ - h)) (u x₀) (u (x₀ + h)) - deriv u x₀) * (x - x₀)| +
          |u x - (u x₀ + deriv u x₀ * (x - x₀))| := abs_sub _ _
    _ = |minmodSlope h (u (x₀ - h)) (u x₀) (u (x₀ + h)) - deriv u x₀| * |x - x₀| +
          |u x - (u x₀ + deriv u x₀ * (x - x₀))| := by rw [abs_mul]
    _ ≤ (C₁' * |h|) * (|h| / 2) + C₂ * (|h| / 2) ^ 2 := by
          have h1 : |minmodSlope h (u (x₀ - h)) (u x₀) (u (x₀ + h)) - deriv u x₀| * |x - x₀| ≤
              (C₁' * |h|) * (|h| / 2) :=
            mul_le_mul hslope hx_le (abs_nonneg _) (by positivity)
          have h2 : C₂ * |x - x₀| ^ 2 ≤ C₂ * (|h| / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx_le 2) hC₂_nn
          linarith
    _ = C * h ^ 2 := by
          rw [div_pow, sq_abs,
            show (C₁' * |h|) * (|h| / 2) = (C₁' / 2) * |h| ^ 2 by ring, sq_abs]
          dsimp only [C]; ring

/-- Second-order MUSCL reconstruction error bound on cell `0` using `vanAlbadaSlope` directly
connected to `musclLinearPoly_point_error_bound` via `vaPointDeriv_cellCenter`. -/
theorem musclLinearPoly_vaPoint_zero_cell_error_bound {u : ℝ → ℝ}
    (hu : ContDiffAt ℝ 3 u 0) (hderiv : deriv u 0 ≠ 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ dx x : ℝ, dx ≠ 0 → |dx| ≤ r →
      x ∈ Set.uIcc (cellLeftEdge dx 0) (cellRightEdge dx 0) →
      |musclLinearPoly dx (fun k ↦ u (cellCenter dx k))
        (vanAlbadaSlope (fun k ↦ u (cellCenter dx k))) 0 x - u x| ≤ C * dx ^ 2 := by
  obtain ⟨r, hr, C, hC_nn, hbound⟩ := musclLinearPoly_point_error_bound hu hderiv
  refine ⟨r, hr, C, hC_nn, fun dx x hdx hdx_le hx_mem ↦ ?_⟩
  have hx0_le : |x - 0| ≤ |dx| / 2 := by
    rw [sub_zero]
    rw [Set.mem_uIcc, cellLeftEdge_def, cellRightEdge_def] at hx_mem
    have hLO : ((0 : ℤ) : ℝ) - 1 / 2 = -(1 / 2 : ℝ) := by norm_num
    have hHI : ((0 : ℤ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
    rw [hLO, hHI] at hx_mem
    have habs1 : |-(1 / 2 : ℝ) * dx| = |dx| / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have habs2 : |(1 / 2 : ℝ) * dx| = |dx| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rcases hx_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le (-(1 / 2 : ℝ) * dx), habs1],
        by linarith [le_abs_self ((1 / 2 : ℝ) * dx), habs2]⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le ((1 / 2 : ℝ) * dx), habs2],
        by linarith [le_abs_self (-(1 / 2 : ℝ) * dx), habs1]⟩
  have hpoly : musclLinearPoly dx (fun k ↦ u (cellCenter dx k))
      (vanAlbadaSlope (fun k ↦ u (cellCenter dx k))) 0 x =
      u 0 + vaPointDeriv u 0 dx * (x - 0) := by
    rw [musclLinearPoly_def]
    have hc0 : cellCenter dx 0 = 0 := by rw [cellCenter_def]; simp
    have hva : vanAlbadaSlope (fun k ↦ u (cellCenter dx k)) 0 / dx = vaPointDeriv u 0 dx := by
      rw [← vaPointDeriv_cellCenter dx u 0, hc0]
    rw [hc0, hva]
  rw [hpoly]
  exact hbound dx x hdx hdx_le hx0_le

/-- Cubic asymptotic equivalence between the regularized $\varepsilon$-van Albada limiter and the
simplified ($\varepsilon = 0$) van Albada limiter: when
$\varepsilon(h)^2 = O(h^3)$ and $a(h) = c_1 + O(h)$, $b(h) = c_1 + O(h)$ with $c_1 \neq 0$, we have
$\psi_{\mathrm{vA}}^{\varepsilon(h)}(a(h), b(h)) - \psi_{\mathrm{vA}}(a(h), b(h)) = O(h^3)$. -/
theorem vanAlbadaEps_sub_vanAlbada_isBigO_cube {c₁ : ℝ} (hc₁ : c₁ ≠ 0) {ε a b : ℝ → ℝ}
    (hε : (fun h ↦ (ε h) ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3)
    (ha : (fun h ↦ a h - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h)
    (hb : (fun h ↦ b h - c₁) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h) :
    (fun h ↦ vanAlbadaEps (ε h) (a h) (b h) - vanAlbada (a h) (b h)) =O[𝓝[≠] (0 : ℝ)]
      fun h ↦ h ^ 3 := by
  obtain ⟨ha_t, hb_t, hD_ev, hinv_bdd⟩ := inv_sum_sq_isBigO_one hc₁ ha hb
  have hc1sq : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁
  have hinvEps_bdd : (fun h ↦ (a h ^ 2 + b h ^ 2 + 2 * (ε h) ^ 2)⁻¹) =O[𝓝[≠] (0 : ℝ)]
      fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(c₁ ^ 2)⁻¹, hD_ev.mono fun h hh ↦ ?_⟩
    have hle : c₁ ^ 2 ≤ a h ^ 2 + b h ^ 2 + 2 * (ε h) ^ 2 := by linarith [sq_nonneg (ε h)]
    have hpos : 0 < a h ^ 2 + b h ^ 2 + 2 * (ε h) ^ 2 := lt_of_lt_of_le hc1sq hle
    simpa [Real.norm_eq_abs, abs_of_pos hpos] using inv_anti₀ hc1sq hle
  have hM_one : (fun h ↦ (a h + b h) / 2) =O[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    ((ha_t.add hb_t).div_const 2).isBigO_one ℝ
  have hdiff_one : (fun h ↦ (a h - b h) ^ 2) =O[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    ((ha_t.sub hb_t).pow 2).isBigO_one ℝ
  have hprod : (fun h ↦ ((a h + b h) / 2) * (a h - b h) ^ 2 * (2 * (ε h) ^ 2) *
      (a h ^ 2 + b h ^ 2)⁻¹ * (a h ^ 2 + b h ^ 2 + 2 * (ε h) ^ 2)⁻¹) =O[𝓝[≠] (0 : ℝ)]
      fun h ↦ h ^ 3 := by
    have h1 := ((hM_one.mul hdiff_one).mul (hε.const_mul_left 2)).mul hinv_bdd
    have h2 := h1.mul hinvEps_bdd
    refine h2.congr' Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun h ↦ ?_)
    ring
  refine hprod.congr' (hD_ev.mono fun h hh ↦ ?_) Filter.EventuallyEq.rfl
  have hD_ne : a h ^ 2 + b h ^ 2 ≠ 0 := (lt_of_lt_of_le hc1sq hh).ne'
  have hDEps_ne : a h ^ 2 + b h ^ 2 + 2 * (ε h) ^ 2 ≠ 0 := by
    have hpos : 0 < a h ^ 2 + b h ^ 2 + 2 * (ε h) ^ 2 := by
      linarith [sq_nonneg (ε h)]
    exact hpos.ne'
  dsimp only
  rw [vanAlbadaEps_eq_central_factor, vanAlbada_eq_central_factor]
  field_simp [hD_ne, hDEps_ne]
  ring

/-- Third-order Taylor expansion for the regularized $\varepsilon$-van Albada numerical
derivative: if $u$ is $C^4$ at $x$, $u'(x) \neq 0$, and
$\varepsilon(h)^2 = O(h^3)$, then
$\psi_{\mathrm{vA}}^{\varepsilon(h)}(\partial_x^- u(x), \partial_x^+ u(x)) =
u'(x) + \bigl(\frac{1}{6} u'''(x) - \frac{1}{2} \frac{(u''(x))^2}{u'(x)}\bigr)\,h^2 + O(h^3)$
as $h \to 0$ ($h \neq 0$). -/
theorem vaPointDerivEps_isBigO_cube {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 4 u x)
    (hderiv : deriv u x ≠ 0) {ε : ℝ → ℝ}
    (hε : (fun h ↦ (ε h) ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ 3) :
    (fun h : ℝ ↦ vanAlbadaEps (ε h) ((u x - u (x - h)) / h) ((u (x + h) - u x) / h) -
      (deriv u x + ((1 / 6 : ℝ) * iteratedDeriv 3 u x -
        (1 / 2 : ℝ) * (iteratedDeriv 2 u x) ^ 2 / deriv u x) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
      fun h : ℝ ↦ h ^ 3 := by
  obtain ⟨ha3, hb3⟩ := point_slopes_order3 hu
  let a : ℝ → ℝ := fun h ↦ (u x - u (x - h)) / h
  let b : ℝ → ℝ := fun h ↦ (u (x + h) - u x) / h
  have ha1 : (fun h ↦ a h - deriv u x) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h := by
    have hlin : (fun h : ℝ ↦ -(iteratedDeriv 2 u x / 2) * h +
        ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 2 +
        (a h - (deriv u x - (iteratedDeriv 2 u x / 2) * h +
          ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 2))) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
      (((Asymptotics.isBigO_refl _ _).const_mul_left (-(iteratedDeriv 2 u x / 2))).add
        (isBigO_sq_id_nhdsNE.const_mul_left ((1 / 6 : ℝ) * iteratedDeriv 3 u x))).add
        (ha3.trans isBigO_cube_id_nhdsNE)
    exact hlin.congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only [a]; ring)
      Filter.EventuallyEq.rfl
  have hb1 : (fun h ↦ b h - deriv u x) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h := by
    have hlin : (fun h : ℝ ↦ (iteratedDeriv 2 u x / 2) * h +
        ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 2 +
        (b h - (deriv u x + (iteratedDeriv 2 u x / 2) * h +
          ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * h ^ 2))) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h :=
      (((Asymptotics.isBigO_refl _ _).const_mul_left (iteratedDeriv 2 u x / 2)).add
        (isBigO_sq_id_nhdsNE.const_mul_left ((1 / 6 : ℝ) * iteratedDeriv 3 u x))).add
        (hb3.trans isBigO_cube_id_nhdsNE)
    exact hlin.congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only [b]; ring)
      Filter.EventuallyEq.rfl
  have h1 := vanAlbadaEps_sub_vanAlbada_isBigO_cube hderiv hε ha1 hb1
  have h2 := vaPointDeriv_isBigO_cube hu hderiv
  refine (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [a, b]
  rw [vaPointDeriv_def]
  ring

end PointValueAccuracy

/-! ### 4. Point-Value Behaviour at Smooth Extrema -/

section PointValueSmoothExtrema

/-- Exactness of the point-value van Albada derivative at the centered extremum of $t \mapsto t^2$:
`vaPointDeriv (fun t ↦ t ^ 2) 0 h = 0` for all $h \in \mathbb{R}$. -/
theorem vaPointDeriv_sq_zero (h : ℝ) : vaPointDeriv (fun t : ℝ ↦ t ^ 2) 0 h = 0 := by
  by_cases hh : h = 0
  · subst hh; simp [vaPointDeriv_def]
  · rw [vaPointDeriv_def]
    have hl : ((0 : ℝ) ^ 2 - (0 - h) ^ 2) / h = -h := by field_simp [hh]; ring
    have hr : ((0 + h) ^ 2 - (0 : ℝ) ^ 2) / h = h := by field_simp [hh]; ring
    rw [hl, hr, vanAlbada_def]
    ring

/-- Closed-form point-value van Albada derivative on the shifted quadratic
$u(t) = (t - \alpha h)^2$ at $t = 0$ for $h \neq 0$. -/
theorem vaPointDeriv_shifted_sq {h : ℝ} (hh : h ≠ 0) (α : ℝ) :
    vaPointDeriv (fun t : ℝ ↦ (t - α * h) ^ 2) 0 h =
      (2 * α * (1 - 4 * α ^ 2) / (1 + 4 * α ^ 2)) * h := by
  rw [vaPointDeriv_def]
  have hl : (((0 : ℝ) - α * h) ^ 2 - (0 - h - α * h) ^ 2) / h = -(1 + 2 * α) * h := by
    field_simp [hh]; ring
  have hr : (((0 + h) - α * h) ^ 2 - ((0 : ℝ) - α * h) ^ 2) / h = (1 - 2 * α) * h := by
    field_simp [hh]; ring
  rw [hl, hr, vanAlbada_def]
  have hden1 : (-(1 + 2 * α) * h) ^ 2 + ((1 - 2 * α) * h) ^ 2 ≠ 0 := by
    have heq : (-(1 + 2 * α) * h) ^ 2 + ((1 - 2 * α) * h) ^ 2 = 2 * (1 + 4 * α ^ 2) * h ^ 2 := by
      ring
    rw [heq]
    positivity
  have hden2 : 1 + 4 * α ^ 2 ≠ 0 := by positivity
  rw [← mul_div_right_comm, div_eq_div_iff hden1 hden2]
  ring

/-- Vanishing of `minmod` on the shifted quadratic $t \mapsto (t - \alpha h)^2$ whenever
$|\alpha| < 1/2$ (in particular for $0 < \alpha < 1/2$). -/
theorem minmod_shifted_sq_eq_zero {α : ℝ} (hα : |α| < 1 / 2) (h : ℝ) :
    minmod ((((0 : ℝ) - α * h) ^ 2 - (-h - α * h) ^ 2) / h)
      (((h - α * h) ^ 2 - ((0 : ℝ) - α * h) ^ 2) / h) = 0 := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hl : (((0 : ℝ) - α * h) ^ 2 - (-h - α * h) ^ 2) / h = -(1 + 2 * α) * h := by
      field_simp [hh]; ring
    have hr : (((h - α * h) ^ 2 - ((0 : ℝ) - α * h) ^ 2) / h) = (1 - 2 * α) * h := by
      field_simp [hh]; ring
    rw [hl, hr]
    apply minmod_eq_zero_of_mul_nonpos
    rcases abs_lt.mp hα with ⟨hlo, hhi⟩
    have h1 : 0 < 1 + 2 * α := by linarith
    have h2 : 0 < 1 - 2 * α := by linarith
    have hprod : (-(1 + 2 * α) * h) * ((1 - 2 * α) * h) = -((1 + 2 * α) * (1 - 2 * α) * h ^ 2) :=
      by ring
    rw [hprod]
    nlinarith [mul_pos h1 h2, sq_nonneg h]

/-- Vanishing of `minmodTheta θ` on the shifted quadratic $t \mapsto (t - \alpha h)^2$ whenever
$|\alpha| < 1/2$ for every $\theta \in \mathbb{R}$. -/
theorem minmodTheta_shifted_sq_eq_zero (θ : ℝ) {α : ℝ} (hα : |α| < 1 / 2) (h : ℝ) :
    minmodTheta θ ((((0 : ℝ) - α * h) ^ 2 - (-h - α * h) ^ 2) / h)
      (((h - α * h) ^ 2 - ((0 : ℝ) - α * h) ^ 2) / h) = 0 := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hl : (((0 : ℝ) - α * h) ^ 2 - (-h - α * h) ^ 2) / h = -(1 + 2 * α) * h := by
      field_simp [hh]; ring
    have hr : (((h - α * h) ^ 2 - ((0 : ℝ) - α * h) ^ 2) / h) = (1 - 2 * α) * h := by
      field_simp [hh]; ring
    rw [hl, hr]
    apply minmodTheta_eq_zero_of_mul_nonpos
    rcases abs_lt.mp hα with ⟨hlo, hhi⟩
    have h1 : 0 < 1 + 2 * α := by linarith
    have h2 : 0 < 1 - 2 * α := by linarith
    have hprod : (-(1 + 2 * α) * h) * ((1 - 2 * α) * h) = -((1 + 2 * α) * (1 - 2 * α) * h ^ 2) :=
      by ring
    rw [hprod]
    nlinarith [mul_pos h1 h2, sq_nonneg h]

/-- Nonvanishing of `vaPointDeriv` on the shifted quadratic $t \mapsto (t - \alpha h)^2$ for
$0 < \alpha < 1/2$ and $h \neq 0$, in contrast to `minmod_shifted_sq_eq_zero`. -/
theorem vaPointDeriv_shifted_sq_ne_zero {α h : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hh : h ≠ 0) :
    vaPointDeriv (fun t : ℝ ↦ (t - α * h) ^ 2) 0 h ≠ 0 := by
  rw [vaPointDeriv_shifted_sq hh α]
  have h1 : 0 < 1 - 4 * α ^ 2 := by nlinarith
  have h2 : (1 + 4 * α ^ 2 : ℝ) ≠ 0 := by positivity
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by positivity) h1.ne') h2) hh

/-- Smoothness ($C^n$ regularity for every $n \in \mathbb{N} \cup \{\infty, \omega\}$) of
$\alpha \mapsto \mathrm{vaPointDeriv}\,(t \mapsto (t - \alpha h)^2)\,0\,h$ across all shift
parameters $\alpha \in \mathbb{R}$. -/
theorem contDiff_vaPointDeriv_shifted_sq (n : WithTop ℕ∞) (h : ℝ) :
    ContDiff ℝ n (fun α : ℝ ↦ vaPointDeriv (fun t : ℝ ↦ (t - α * h) ^ 2) 0 h) := by
  by_cases hh : h = 0
  · subst hh
    have hfun : (fun α : ℝ ↦ vaPointDeriv (fun t : ℝ ↦ (t - α * (0 : ℝ)) ^ 2) 0 0) =
        fun _ ↦ 0 := by
      funext α; simp [vaPointDeriv_def]
    rw [hfun]
    exact contDiff_const
  · have hfun : (fun α : ℝ ↦ vaPointDeriv (fun t : ℝ ↦ (t - α * h) ^ 2) 0 h) =
        fun α ↦ (2 * α * (1 - 4 * α ^ 2) / (1 + 4 * α ^ 2)) * h :=
      funext (vaPointDeriv_shifted_sq hh)
    rw [hfun]
    have hnum : ContDiff ℝ n (fun α : ℝ ↦ 2 * α * (1 - 4 * α ^ 2)) :=
      (contDiff_const.mul contDiff_id).mul
        (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
    have hden : ContDiff ℝ n (fun α : ℝ ↦ 1 + 4 * α ^ 2) :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
    exact (hnum.div hden fun α ↦ by positivity).mul contDiff_const

/-- Critical-point $O(\Delta x)$ bound for `vaPointDeriv`: if $u$ is $C^2$ at $x$ and $u'(x) = 0$,
then `vaPointDeriv u x =O[𝓝[≠] 0] id`. -/
theorem vaPointDeriv_isBigO_at_extremum {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hderiv : deriv u x = 0) :
    vaPointDeriv u x =O[𝓝[≠] (0 : ℝ)] id := by
  obtain ⟨r, hr, C, _, _, hbound⟩ := taylorBoundOfContDiffAt (n := 1) (by simpa using hu)
  refine isBigONhdsNEOfBound ⟨r, hr, ((1 + Real.sqrt 2) / 2) * C, fun h hh hh_le ↦ ?_⟩
  have hpoly : ∀ s : ℝ, ∑ k ∈ Finset.range 2,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x = u x := fun s ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
      iteratedDeriv_zero, iteratedDeriv_one, hderiv]
    ring
  have hb := hbound h hh_le
  rw [hpoly h] at hb
  have hright : |(u (x + h) - u x) / h| ≤ C * |h| := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hh)]
    calc |u (x + h) - u x| ≤ C * |h| ^ 2 := hb
      _ = C * |h| * |h| := by ring
  rw [vaPointDeriv_def]
  calc |vanAlbada ((u x - u (x - h)) / h) ((u (x + h) - u x) / h)|
      ≤ ((1 + Real.sqrt 2) / 2) * |(u (x + h) - u x) / h| := abs_vanAlbada_le_right _ _
    _ ≤ ((1 + Real.sqrt 2) / 2) * (C * |h|) := by gcongr
    _ = ((1 + Real.sqrt 2) / 2) * C * |id h| := by simp [mul_assoc]

/-- Near-extremum $O(\Delta x)$ slope-accuracy bound for `vaPointDeriv` (Section 3.1): if $u$ is
$C^2$ at a critical point $x_0$ ($u'(x_0) = 0$), then uniformly
for $|\alpha| \le A$ and sufficiently small $h \neq 0$,
$|\mathrm{vaPointDeriv}\,u\,(x_0 + \alpha h)\,h - u'(x_0 + \alpha h)| \le C |h|$. -/
theorem vaPointDeriv_near_extremum_bound {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u x₀) (hderiv : deriv u x₀ = 0) {A : ℝ} (hA : 0 ≤ A) :
    ∃ r > 0, ∃ C ≥ 0, ∀ α h : ℝ, |α| ≤ A → h ≠ 0 → |h| ≤ r →
      |vaPointDeriv u (x₀ + α * h) h - deriv u (x₀ + α * h)| ≤ C * |h| := by
  obtain ⟨r₁, hr₁_pos, C₁, hC₁_nn, _, hb₁⟩ :=
    taylorBoundOfContDiffAt (n := 1) (by simpa using hu)
  have hdu : ContDiffAt ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) (deriv u) x₀ := by
    simpa using hu.derivWithin (m := 1) (by norm_num)
  obtain ⟨r₂, hr₂_pos, C₂, hC₂_nn, _, hb₂⟩ := taylorBoundOfContDiffAt (n := 0) hdu
  let r : ℝ := min r₁ r₂ / (A + 1)
  have hr_pos : 0 < r := div_pos (lt_min hr₁_pos hr₂_pos) (by linarith)
  let C : ℝ := ((1 + Real.sqrt 2) / 2) * (C₁ * ((A + 1) ^ 2 + A ^ 2)) + C₂ * A
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨r, hr_pos, C, hC_nn, fun α h hα hh hh_le ↦ ?_⟩
  have hpoly1 : ∀ s : ℝ, ∑ k ∈ Finset.range 2,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x₀ = u x₀ := fun s ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
      iteratedDeriv_zero, iteratedDeriv_one, hderiv]
    ring
  have hpoly0 : ∀ s : ℝ, ∑ k ∈ Finset.range 1,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k (deriv u) x₀ = 0 := fun s ↦ by
    simp [hderiv]
  have hAh_r : (A + 1) * |h| ≤ min r₁ r₂ := by
    have hmul := mul_le_mul_of_nonneg_left hh_le (by linarith : (0 : ℝ) ≤ A + 1)
    have hA1 : (A + 1 : ℝ) ≠ 0 := by linarith
    simpa [r, mul_div_cancel₀ _ hA1] using hmul
  have hs0 : |α * h| ≤ r₁ := by
    rw [abs_mul]
    calc |α| * |h| ≤ A * |h| := mul_le_mul_of_nonneg_right hα (abs_nonneg h)
      _ ≤ (A + 1) * |h| := by nlinarith [abs_nonneg h]
      _ ≤ min r₁ r₂ := hAh_r
      _ ≤ r₁ := min_le_left _ _
  have hs0_r2 : |α * h| ≤ r₂ := by
    rw [abs_mul]
    calc |α| * |h| ≤ A * |h| := mul_le_mul_of_nonneg_right hα (abs_nonneg h)
      _ ≤ (A + 1) * |h| := by nlinarith [abs_nonneg h]
      _ ≤ min r₁ r₂ := hAh_r
      _ ≤ r₂ := min_le_right _ _
  have hs1 : |(α + 1) * h| ≤ r₁ := by
    rw [abs_mul]
    have hα1 : |α + 1| ≤ A + 1 := (abs_add_le α 1).trans (by simp [hα])
    calc |α + 1| * |h| ≤ (A + 1) * |h| := mul_le_mul_of_nonneg_right hα1 (abs_nonneg h)
      _ ≤ min r₁ r₂ := hAh_r
      _ ≤ r₁ := min_le_left _ _
  have hu0 : |u (x₀ + α * h) - u x₀| ≤ C₁ * (A ^ 2 * |h| ^ 2) := by
    have h1 := hb₁ (α * h) hs0
    rw [hpoly1] at h1
    refine h1.trans ?_
    rw [abs_mul, mul_pow]
    have hα2 : |α| ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg α) hα 2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα2 (sq_nonneg |h|)) hC₁_nn
  have hu1 : |u (x₀ + α * h + h) - u x₀| ≤ C₁ * ((A + 1) ^ 2 * |h| ^ 2) := by
    have h1 := hb₁ ((α + 1) * h) hs1
    rw [hpoly1, show x₀ + (α + 1) * h = x₀ + α * h + h by ring] at h1
    refine h1.trans ?_
    rw [abs_mul, mul_pow]
    have hα1 : |α + 1| ≤ A + 1 := (abs_add_le α 1).trans (by simp [hα])
    have hα2 : |α + 1| ^ 2 ≤ (A + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα1 2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα2 (sq_nonneg |h|)) hC₁_nn
  have hright : |(u (x₀ + α * h + h) - u (x₀ + α * h)) / h| ≤
      C₁ * ((A + 1) ^ 2 + A ^ 2) * |h| := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hh)]
    have hsplit : u (x₀ + α * h + h) - u (x₀ + α * h) =
        (u (x₀ + α * h + h) - u x₀) - (u (x₀ + α * h) - u x₀) := by ring
    rw [hsplit]
    calc |(u (x₀ + α * h + h) - u x₀) - (u (x₀ + α * h) - u x₀)|
        ≤ |u (x₀ + α * h + h) - u x₀| + |u (x₀ + α * h) - u x₀| := abs_sub _ _
      _ ≤ C₁ * ((A + 1) ^ 2 * |h| ^ 2) + C₁ * (A ^ 2 * |h| ^ 2) := add_le_add hu1 hu0
      _ = C₁ * ((A + 1) ^ 2 + A ^ 2) * |h| * |h| := by ring
  have hva : |vaPointDeriv u (x₀ + α * h) h| ≤
      ((1 + Real.sqrt 2) / 2) * (C₁ * ((A + 1) ^ 2 + A ^ 2)) * |h| := by
    rw [vaPointDeriv_def]
    calc |vanAlbada ((u (x₀ + α * h) - u (x₀ + α * h - h)) / h)
            ((u (x₀ + α * h + h) - u (x₀ + α * h)) / h)|
        ≤ ((1 + Real.sqrt 2) / 2) * |(u (x₀ + α * h + h) - u (x₀ + α * h)) / h| :=
          abs_vanAlbada_le_right _ _
      _ ≤ ((1 + Real.sqrt 2) / 2) * (C₁ * ((A + 1) ^ 2 + A ^ 2) * |h|) := by gcongr
      _ = ((1 + Real.sqrt 2) / 2) * (C₁ * ((A + 1) ^ 2 + A ^ 2)) * |h| := by ring
  have hdu_le : |deriv u (x₀ + α * h)| ≤ C₂ * A * |h| := by
    have h2 := hb₂ (α * h) hs0_r2
    rw [hpoly0, sub_zero, pow_one, abs_mul] at h2
    calc |deriv u (x₀ + α * h)| ≤ C₂ * (|α| * |h|) := h2
      _ ≤ C₂ * (A * |h|) := by gcongr
      _ = C₂ * A * |h| := by ring
  calc |vaPointDeriv u (x₀ + α * h) h - deriv u (x₀ + α * h)|
      ≤ |vaPointDeriv u (x₀ + α * h) h| + |deriv u (x₀ + α * h)| := abs_sub _ _
    _ ≤ ((1 + Real.sqrt 2) / 2) * (C₁ * ((A + 1) ^ 2 + A ^ 2)) * |h| + C₂ * A * |h| :=
        add_le_add hva hdu_le
    _ = C * |h| := by dsimp only [C]; ring

/-- Fixed-offset near-extremum $O(\Delta x)$ asymptotic for `vaPointDeriv` as $h \to 0$
($h \neq 0$). -/
theorem vaPointDeriv_near_extremum_isBigO {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u x₀) (hderiv : deriv u x₀ = 0) (α : ℝ) :
    (fun h : ℝ ↦ vaPointDeriv u (x₀ + α * h) h - deriv u (x₀ + α * h)) =O[𝓝[≠] (0 : ℝ)] id := by
  obtain ⟨r, hr, C, _, hC⟩ := vaPointDeriv_near_extremum_bound hu hderiv (abs_nonneg α)
  exact isBigONhdsNEOfBound ⟨r, hr, C, fun h hh hh_le ↦ by simpa using hC α h le_rfl hh hh_le⟩

end PointValueSmoothExtrema

end Papers.arxiv_2304_00437
