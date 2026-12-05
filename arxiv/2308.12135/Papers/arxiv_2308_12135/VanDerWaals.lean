module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2308_12135.Thermodynamics

/-!
# Van der Waals Equations of State and Vapor-Branch Witnesses

Formalization of the van der Waals equation of state specification of
Heinrich Freistühler, *On Phase Boundaries in Relativistic Korteweg Fluids*
(`arXiv:2308.12135v1`, `main.tex`), together with branch
monotonicity, zero-density pressure limit, the quartic polynomial witness `polyVdW`, and the
bounded-vapor counterexample `rBoundedVdW`.
-/

@[expose] public section

namespace Papers.arxiv_2308_12135

open Filter Set
open scoped Topology

/-- A van der Waals type equation of state: a $C^2$ barotropic fluid equation of
state on $(0, \infty)$ with spinodal interval $(\nu_A, \nu_B)$, $0 < \nu_A < \nu_B$, where
$r''(\nu) > 0$ on $(0, \nu_A) \cup (\nu_B, \infty)$ and $r''(\nu) < 0$ on $(\nu_A, \nu_B)$. -/
class IsVanDerWaalsEOS (r : ℝ → ℝ) (νA νB : outParam ℝ) : Prop
    extends IsBarotropicFluidEOS r where
  /-- Lower spinodal endpoint $\nu_A$ is strictly positive. -/
  hνA : 0 < νA
  /-- Spinodal endpoints satisfy $\nu_A < \nu_B$. -/
  hAB : νA < νB
  /-- $r$ is twice continuously differentiable on $(0, \infty)$. -/
  contDiffOn_two : ContDiffOn ℝ 2 r (Ioi 0)
  /-- Convexity $r''(\nu) > 0$ on the liquid/high-density branch $(0, \nu_A)$. -/
  secondDeriv_pos_left : ∀ ν ∈ Ioo 0 νA, 0 < deriv (deriv r) ν
  /-- Concavity $r''(\nu) < 0$ on the spinodal interval $(\nu_A, \nu_B)$. -/
  secondDeriv_neg_mid : ∀ ν ∈ Ioo νA νB, deriv (deriv r) ν < 0
  /-- Convexity $r''(\nu) > 0$ on the vapor/low-density branch $(\nu_B, \infty)$. -/
  secondDeriv_pos_right : ∀ ν ∈ Ioi νB, 0 < deriv (deriv r) ν

section VanDerWaals

private lemma differentiableAt_deriv_of_vdW {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] {ν : ℝ} (hν : 0 < ν) :
    DifferentiableAt ℝ (deriv r) ν := by
  have h1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) :=
    (IsVanDerWaalsEOS.contDiffOn_two (r := r)).deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact (h1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hν)

private lemma continuousOn_deriv_of_vdW {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] : ContinuousOn (deriv r) (Ioi 0) :=
  fun _ hν ↦
    (differentiableAt_deriv_of_vdW (νA := νA) (νB := νB) hν).continuousAt.continuousWithinAt

private lemma continuousOn_barotropicPressure_of_vdW {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] : ContinuousOn (barotropicPressure r) (Ioi 0) := by
  have heq : EqOn (barotropicPressure r) (fun ν ↦ ν * deriv r ν - r ν) (Ioi 0) :=
    fun _ _ ↦ barotropicPressure_def r _
  exact ((continuousOn_id.mul (continuousOn_deriv_of_vdW (νA := νA) (νB := νB))).sub
    (IsBarotropicFluidEOS.continuousOn (r := r))).congr heq

/-- For a $C^2$ barotropic EOS, the derivative of $\check p(\nu) = \nu r'(\nu) - r(\nu)$ at
$\nu > 0$ is $\nu r''(\nu)$. -/
theorem hasDerivAt_barotropicPressure {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
    {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (barotropicPressure r) (ν * deriv (deriv r) ν) ν := by
  have hr : HasDerivAt r (deriv r ν) ν := IsBarotropicFluidEOS.hasDerivAt hν
  have hdr : HasDerivAt (deriv r) (deriv (deriv r) ν) ν :=
    (differentiableAt_deriv_of_vdW (νA := νA) (νB := νB) hν).hasDerivAt
  have hmul : HasDerivAt (fun x ↦ x * deriv r x - r x)
      ((1 * deriv r ν + ν * deriv (deriv r) ν) - deriv r ν) ν :=
    ((hasDerivAt_id ν).fun_mul hdr).fun_sub hr
  rw [show barotropicPressure r = fun x ↦ x * deriv r x - r x from
    funext (barotropicPressure_def r)]
  simpa only [one_mul, add_sub_cancel_left] using hmul

/-- First derivative $r'$ is strictly increasing on $(0, \nu_A]$. -/
theorem strictMonoOn_deriv_left {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB] :
    StrictMonoOn (deriv r) (Ioc 0 νA) :=
  strictMonoOn_of_deriv_pos (convex_Ioc 0 νA)
    ((continuousOn_deriv_of_vdW (νA := νA) (νB := νB)).mono Ioc_subset_Ioi_self)
    fun ν hν ↦ by rw [interior_Ioc] at hν; exact IsVanDerWaalsEOS.secondDeriv_pos_left ν hν

/-- First derivative $r'$ is strictly decreasing on $[\nu_A, \nu_B]$. -/
theorem strictAntiOn_deriv_mid {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB] :
    StrictAntiOn (deriv r) (Icc νA νB) :=
  strictAntiOn_of_deriv_neg (convex_Icc νA νB)
    ((continuousOn_deriv_of_vdW (νA := νA) (νB := νB)).mono
      fun _ hν ↦ (IsVanDerWaalsEOS.hνA r).trans_le hν.1)
    fun ν hν ↦ by rw [interior_Icc] at hν; exact IsVanDerWaalsEOS.secondDeriv_neg_mid ν hν

/-- First derivative $r'$ is strictly increasing on $[\nu_B, \infty)$. -/
theorem strictMonoOn_deriv_right {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB] :
    StrictMonoOn (deriv r) (Ici νB) :=
  strictMonoOn_of_deriv_pos (convex_Ici νB)
    ((continuousOn_deriv_of_vdW (νA := νA) (νB := νB)).mono
      fun _ hν ↦ ((IsVanDerWaalsEOS.hνA r).trans (IsVanDerWaalsEOS.hAB r)).trans_le hν)
    fun ν hν ↦ by rw [interior_Ici] at hν; exact IsVanDerWaalsEOS.secondDeriv_pos_right ν hν

/-- Barotropic pressure $\check p$ is strictly increasing on $(0, \nu_A]$. -/
theorem strictMonoOn_barotropicPressure_left {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] : StrictMonoOn (barotropicPressure r) (Ioc 0 νA) :=
  strictMonoOn_of_deriv_pos (convex_Ioc 0 νA)
    ((continuousOn_barotropicPressure_of_vdW (νA := νA) (νB := νB)).mono Ioc_subset_Ioi_self)
    fun ν hν ↦ by
      rw [interior_Ioc] at hν
      rw [(hasDerivAt_barotropicPressure (νA := νA) (νB := νB) hν.1).deriv]
      exact mul_pos hν.1 (IsVanDerWaalsEOS.secondDeriv_pos_left ν hν)

/-- Barotropic pressure $\check p$ is strictly decreasing on $[\nu_A, \nu_B]$. -/
theorem strictAntiOn_barotropicPressure_mid {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] : StrictAntiOn (barotropicPressure r) (Icc νA νB) :=
  strictAntiOn_of_deriv_neg (convex_Icc νA νB)
    ((continuousOn_barotropicPressure_of_vdW (νA := νA) (νB := νB)).mono
      fun _ hν ↦ (IsVanDerWaalsEOS.hνA r).trans_le hν.1)
    fun ν hν ↦ by
      rw [interior_Icc] at hν
      have hν_pos : 0 < ν := (IsVanDerWaalsEOS.hνA r).trans hν.1
      rw [(hasDerivAt_barotropicPressure (νA := νA) (νB := νB) hν_pos).deriv]
      exact mul_neg_of_pos_of_neg hν_pos (IsVanDerWaalsEOS.secondDeriv_neg_mid ν hν)

/-- Barotropic pressure $\check p$ is strictly increasing on $[\nu_B, \infty)$. -/
theorem strictMonoOn_barotropicPressure_right {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] : StrictMonoOn (barotropicPressure r) (Ici νB) :=
  strictMonoOn_of_deriv_pos (convex_Ici νB)
    ((continuousOn_barotropicPressure_of_vdW (νA := νA) (νB := νB)).mono
      fun _ hν ↦ ((IsVanDerWaalsEOS.hνA r).trans (IsVanDerWaalsEOS.hAB r)).trans_le hν)
    fun ν hν ↦ by
      rw [interior_Ici] at hν
      have hν_pos : 0 < ν := ((IsVanDerWaalsEOS.hνA r).trans (IsVanDerWaalsEOS.hAB r)).trans hν
      rw [(hasDerivAt_barotropicPressure (νA := νA) (νB := νB) hν_pos).deriv]
      exact mul_pos hν_pos (IsVanDerWaalsEOS.secondDeriv_pos_right ν hν)

/-- Spinodal pressure ordering $\check p(\nu_B) < \check p(\nu_A)$. -/
theorem barotropicPressure_lt_of_vdW {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB] :
    barotropicPressure r νB < barotropicPressure r νA :=
  have hle : νA ≤ νB := (IsVanDerWaalsEOS.hAB r).le
  strictAntiOn_barotropicPressure_mid (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    (IsVanDerWaalsEOS.hAB r)

/-- For a van der Waals EOS, barotropic pressure $\check p(\nu)$ tends to $0$ as $\nu \to 0^+$. -/
theorem tendsto_barotropicPressure_nhdsGT_zero {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] : Tendsto (barotropicPressure r) (𝓝[>] 0) (𝓝 0) := by
  have hνA : 0 < νA := IsVanDerWaalsEOS.hνA r
  have hmono : MonotoneOn (barotropicPressure r) (Ioo 0 νA) :=
    ((strictMonoOn_barotropicPressure_left (νA := νA) (νB := νB)).mono
      Ioo_subset_Ioc_self).monotoneOn
  have hbdd : BddBelow (barotropicPressure r '' Ioo 0 νA) :=
    ⟨0, by rintro _ ⟨ν, hν, rfl⟩; exact (IsBarotropicFluidEOS.barotropicPressure_pos hν.1).le⟩
  have htend := hmono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hνA) hbdd
  set L := sInf (barotropicPressure r '' Ioo 0 νA)
  have hL_nonneg : 0 ≤ L := le_csInf ((nonempty_Ioo.mpr hνA).image _)
    (by rintro _ ⟨ν, hν, rfl⟩; exact (IsBarotropicFluidEOS.barotropicPressure_pos hν.1).le)
  have hL_nonpos : L ≤ 0 := by
    let g : ℝ → ℝ := fun ν ↦ (r ν + L) / ν
    have hcont_g : ContinuousOn g (Ioo 0 νA) :=
      (((IsBarotropicFluidEOS.continuousOn (r := r)).mono Ioo_subset_Ioi_self).add
        continuousOn_const).div continuousOn_id fun _ hν ↦ ne_of_gt hν.1
    have hdiff_g : DifferentiableOn ℝ g (interior (Ioo 0 νA)) := by
      rw [interior_Ioo]; intro ν hν
      exact ((IsBarotropicFluidEOS.hasDerivAt hν.1).add_const L |>.fun_div
        (hasDerivAt_id ν) hν.1.ne').differentiableAt.differentiableWithinAt
    have hmono_g : MonotoneOn g (Ioo 0 νA) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 νA) hcont_g hdiff_g fun ν hν ↦ ?_
      rw [interior_Ioo] at hν
      have hdg : HasDerivAt g ((deriv r ν * ν - (r ν + L) * 1) / ν ^ 2) ν :=
        ((IsBarotropicFluidEOS.hasDerivAt (r := r) hν.1).add_const L).fun_div
          (hasDerivAt_id ν) hν.1.ne'
      rw [hdg.deriv]
      have hp_ge : L ≤ barotropicPressure r ν := csInf_le hbdd (mem_image_of_mem _ hν)
      rw [barotropicPressure_def] at hp_ge
      exact div_nonneg (by linarith) (sq_nonneg ν)
    have ha_mem : νA / 2 ∈ Ioo 0 νA := ⟨by positivity, by linarith⟩
    have hev : ∀ᶠ ν in 𝓝[>] 0, L ≤ g (νA / 2) * ν := by
      filter_upwards [Ioo_mem_nhdsGT ha_mem.1] with ν hν
      have hrL : r ν + L ≤ g (νA / 2) * ν :=
        (div_le_iff₀ hν.1).mp (hmono_g ⟨hν.1, hν.2.trans ha_mem.2⟩ ha_mem hν.2.le)
      linarith [IsBarotropicFluidEOS.pos (r := r) ν hν.1]
    have ht_id : Tendsto (fun ν : ℝ ↦ ν) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ht_lin : Tendsto (fun ν ↦ g (νA / 2) * ν) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := g (νA / 2))).mul ht_id
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht_lin hev
  rwa [le_antisymm hL_nonpos hL_nonneg] at htend

/-- Given any vapor point `ν > νB` with `p(νA) ≤ p(ν)`, strict monotonicity on `[νB, ∞)`
provides a vapor point `νhi > νB` with strictly higher pressure `p(νA) < p(νhi)`. -/
theorem exists_vapor_pressure_gt_of_ge {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν) :
    ∃ νhi > νB, barotropicPressure r νA < barotropicPressure r νhi := by
  rcases hvapor with ⟨ν, hν, hle⟩
  refine ⟨ν + 1, by linarith, hle.trans_lt ?_⟩
  exact strictMonoOn_barotropicPressure_right (νA := νA) (νB := νB)
    hν.le (mem_Ici.mpr (by linarith)) (lt_add_one ν)

end VanDerWaals

/-! ### Non-degenerate polynomial van der Waals witness -/

/-- Explicit quartic polynomial energy density $r(\nu) = \nu^4 / 12 - 5\nu^3 / 6 + 3\nu^2$,
serving as a non-degenerate van der Waals equation of state with spinodal interval $(2, 3)$. -/
noncomputable def polyVdW (ν : ℝ) : ℝ := ν ^ 4 / 12 - 5 * ν ^ 3 / 6 + 3 * ν ^ 2

/-- Definitional unfolding lemma for `polyVdW`. -/
theorem polyVdW_def (ν : ℝ) : polyVdW ν = ν ^ 4 / 12 - 5 * ν ^ 3 / 6 + 3 * ν ^ 2 := rfl

/-- Derivative formula `HasDerivAt` for `polyVdW`. -/
theorem hasDerivAt_polyVdW (ν : ℝ) :
    HasDerivAt polyVdW (ν ^ 3 / 3 - 5 * ν ^ 2 / 2 + 6 * ν) ν := by
  have h4 := (hasDerivAt_pow 4 ν).div_const 12
  have h3 := ((hasDerivAt_pow 3 ν).const_mul 5).div_const 6
  have h2 := (hasDerivAt_pow 2 ν).const_mul 3
  convert (h4.sub h3).add h2 using 1
  · ext x; rfl
  · ring

/-- Closed-form first derivative of `polyVdW`. -/
theorem deriv_polyVdW (ν : ℝ) : deriv polyVdW ν = ν ^ 3 / 3 - 5 * ν ^ 2 / 2 + 6 * ν :=
  (hasDerivAt_polyVdW ν).deriv

/-- Derivative formula `HasDerivAt` for `deriv polyVdW`. -/
theorem hasDerivAt_deriv_polyVdW (ν : ℝ) :
    HasDerivAt (deriv polyVdW) (ν ^ 2 - 5 * ν + 6) ν := by
  have h3 := (hasDerivAt_pow 3 ν).div_const 3
  have h2 := ((hasDerivAt_pow 2 ν).const_mul 5).div_const 2
  have h1 := (hasDerivAt_pow 1 ν).const_mul 6
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 - 5 * x ^ 2 / 2 + 6 * x) (ν ^ 2 - 5 * ν + 6) ν := by
    convert (h3.sub h2).add h1 using 1
    · ext x; simp
    · ring
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall deriv_polyVdW)

/-- Factored second derivative `deriv (deriv polyVdW) ν = (ν - 2) * (ν - 3)`. -/
theorem secondDeriv_polyVdW (ν : ℝ) : deriv (deriv polyVdW) ν = (ν - 2) * (ν - 3) := by
  rw [(hasDerivAt_deriv_polyVdW ν).deriv]; ring

/-- `polyVdW` is a non-degenerate van der Waals equation of state on $(2, 3)$. -/
instance instIsVanDerWaalsEOSPolyVdW : IsVanDerWaalsEOS polyVdW 2 3 where
  differentiableAt ν _ := (hasDerivAt_polyVdW ν).differentiableAt
  pos ν hν := by
    have hmem : 0 < ν := hν
    rw [show polyVdW ν = ν ^ 2 * ((ν - 5) ^ 2 + 11) / 12 from by rw [polyVdW_def]; ring]
    positivity
  pressure_pos ν hν := by
    have hmem : 0 < ν := hν
    have hpos : 0 < ν * deriv polyVdW ν - polyVdW ν := by
      rw [show ν * deriv polyVdW ν - polyVdW ν =
        ν ^ 2 * (3 * (ν - 10 / 3) ^ 2 + 8 / 3) / 12 from by
          rw [deriv_polyVdW, polyVdW_def]; ring]
      positivity
    linarith
  hνA := by norm_num
  hAB := by norm_num
  contDiffOn_two := by
    rw [show polyVdW = fun ν : ℝ ↦ ν ^ 4 / 12 - 5 * ν ^ 3 / 6 + 3 * ν ^ 2 from
      funext polyVdW_def]
    exact (by fun_prop : ContDiff ℝ 2 _).contDiffOn
  secondDeriv_pos_left ν hν := by
    rw [secondDeriv_polyVdW]; exact mul_pos_of_neg_of_neg (by linarith [hν.2]) (by linarith [hν.2])
  secondDeriv_neg_mid ν hν := by
    rw [secondDeriv_polyVdW]; exact mul_neg_of_pos_of_neg (by linarith [hν.1]) (by linarith [hν.2])
  secondDeriv_pos_right ν hν := by
    rw [secondDeriv_polyVdW]; have hgt : 3 < ν := hν; exact mul_pos (by linarith) (by linarith)

/-- `polyVdW` attains vapor pressure at `ν = 4 > 3` exceeding its spinodal peak at `ν = 2`. -/
theorem exists_vapor_pressure_ge_polyVdW :
    ∃ ν > (3 : ℝ), barotropicPressure polyVdW 2 ≤ barotropicPressure polyVdW ν := by
  refine ⟨4, by norm_num, ?_⟩
  rw [barotropicPressure_def, barotropicPressure_def, deriv_polyVdW, deriv_polyVdW,
    polyVdW_def, polyVdW_def]
  norm_num

/-! ### Bounded-vapor van der Waals counterexample EOS -/

/-- Bounded-vapor van der Waals equation of state on $(2, 3)$: agrees with `polyVdW` on
$(-\infty, 3]$ and follows $45/4 + \frac{9}{2}(\nu - 3) + \frac{1}{100}(\nu - 3)^3 / (\nu - 2)^2$
on $(3, \infty)$, staying $C^2$ at $\nu = 3$ while keeping $\check p(\nu) < 117/50$ for all
$\nu > 3$. -/
noncomputable def rBoundedVdW (ν : ℝ) : ℝ :=
  if ν ≤ 3 then polyVdW ν
  else 45 / 4 + (9 / 2) * (ν - 3) + (1 / 100) * (ν - 3) ^ 3 / (ν - 2) ^ 2

/-- Definitional unfolding lemma for `rBoundedVdW`. -/
theorem rBoundedVdW_def (ν : ℝ) :
    rBoundedVdW ν =
      if ν ≤ 3 then polyVdW ν
      else 45 / 4 + (9 / 2) * (ν - 3) + (1 / 100) * (ν - 3) ^ 3 / (ν - 2) ^ 2 := rfl

/-- On $(-\infty, 3]$, `rBoundedVdW` equals `polyVdW`. -/
theorem rBoundedVdW_of_le {ν : ℝ} (hν : ν ≤ 3) : rBoundedVdW ν = polyVdW ν := by
  rw [rBoundedVdW_def]; simp [hν]

/-- On $(3, \infty)$, `rBoundedVdW` follows its bounded-vapor rational branch. -/
theorem rBoundedVdW_of_gt {ν : ℝ} (hν : 3 < ν) :
    rBoundedVdW ν = 45 / 4 + (9 / 2) * (ν - 3) + (1 / 100) * (ν - 3) ^ 3 / (ν - 2) ^ 2 := by
  rw [rBoundedVdW_def]; simp [hν.not_ge]

private lemma hasDerivAt_if_le_of_eq {f g : ℝ → ℝ} {x₀ y' : ℝ}
    (hf : HasDerivAt f y' x₀) (hg : HasDerivAt g y' x₀) (hfg : f x₀ = g x₀) :
    HasDerivAt (fun x ↦ if x ≤ x₀ then f x else g x) y' x₀ := by
  let h : ℝ → ℝ := fun x ↦ if x ≤ x₀ then f x else g x
  have h1 : HasDerivWithinAt h y' (Iic x₀) x₀ :=
    hf.hasDerivWithinAt.congr
      (fun x (hx : x ≤ x₀) ↦ by dsimp [h]; split_ifs; rfl) (by simp [h])
  have h2 : HasDerivWithinAt h y' (Ici x₀) x₀ :=
    hg.hasDerivWithinAt.congr
      (fun x (hx : x₀ ≤ x) ↦ by
        dsimp [h]; split_ifs with hle
        · rw [le_antisymm hle hx, hfg]
        · rfl)
      (by simp [h, hfg])
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact h1.union h2

private lemma hasDerivAt_rBoundedVdW_rhs {ν : ℝ} (hν : ν ≠ 2) :
    HasDerivAt
      (fun x : ℝ ↦ 45 / 4 + (9 / 2) * (x - 3) + (1 / 100) * (x - 3) ^ 3 / (x - 2) ^ 2)
      (9 / 2 + (1 / 100) * ((ν - 3) ^ 2 * ν) / (ν - 2) ^ 3) ν := by
  have hne : ν - 2 ≠ 0 := sub_ne_zero.mpr hν
  have h3 : HasDerivAt (fun x : ℝ ↦ x - 3) 1 ν := by simpa using (hasDerivAt_id ν).sub_const 3
  have h2 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 ν := by simpa using (hasDerivAt_id ν).sub_const 2
  have hdiv := ((h3.fun_pow 3).const_mul (1 / 100 : ℝ)).fun_div (h2.fun_pow 2) (pow_ne_zero 2 hne)
  refine ((hasDerivAt_const ν (45 / 4 : ℝ)).fun_add (h3.const_mul (9 / 2))).fun_add hdiv
    |>.congr_deriv ?_
  field_simp [hne]; ring

private lemma hasDerivAt_deriv_rBoundedVdW_rhs {ν : ℝ} (hν : ν ≠ 2) :
    HasDerivAt
      (fun x : ℝ ↦ 9 / 2 + (1 / 100) * ((x - 3) ^ 2 * x) / (x - 2) ^ 3)
      ((1 / 100) * (6 * (ν - 3)) / (ν - 2) ^ 4) ν := by
  have hne : ν - 2 ≠ 0 := sub_ne_zero.mpr hν
  have h3 : HasDerivAt (fun x : ℝ ↦ x - 3) 1 ν := by simpa using (hasDerivAt_id ν).sub_const 3
  have h2 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 ν := by simpa using (hasDerivAt_id ν).sub_const 2
  have hnum := (((h3.fun_pow 2).fun_mul (hasDerivAt_id' ν)).const_mul (1 / 100 : ℝ))
  have hdiv := hnum.fun_div (h2.fun_pow 3) (pow_ne_zero 3 hne)
  refine (hdiv.const_add (9 / 2 : ℝ)).congr_deriv ?_
  field_simp [hne]; ring

/-- Closed-form `HasDerivAt` for `rBoundedVdW` at every $\nu \in \mathbb{R}$. -/
theorem hasDerivAt_rBoundedVdW (ν : ℝ) :
    HasDerivAt rBoundedVdW
      (if ν ≤ 3 then deriv polyVdW ν
        else 9 / 2 + (1 / 100) * ((ν - 3) ^ 2 * ν) / (ν - 2) ^ 3) ν := by
  rcases lt_trichotomy ν 3 with hlt | rfl | hgt
  · have hev : rBoundedVdW =ᶠ[𝓝 ν] polyVdW :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt)
        fun x (hx : x < 3) ↦ rBoundedVdW_of_le hx.le
    simpa [hlt.le, deriv_polyVdW] using (hasDerivAt_polyVdW ν).congr_of_eventuallyEq hev
  · have hpoly : HasDerivAt polyVdW (9 / 2) 3 :=
      (hasDerivAt_polyVdW 3).congr_deriv (by norm_num)
    have hrhs : HasDerivAt
        (fun x : ℝ ↦ 45 / 4 + (9 / 2) * (x - 3) + (1 / 100) * (x - 3) ^ 3 / (x - 2) ^ 2)
        (9 / 2) 3 :=
      (hasDerivAt_rBoundedVdW_rhs (by norm_num : (3 : ℝ) ≠ 2)).congr_deriv (by norm_num)
    have heq3 : polyVdW 3 =
        45 / 4 + (9 / 2) * ((3 : ℝ) - 3) + (1 / 100) * ((3 : ℝ) - 3) ^ 3 / ((3 : ℝ) - 2) ^ 2 := by
      rw [polyVdW_def]; norm_num
    rw [show rBoundedVdW = fun x ↦ if x ≤ 3 then polyVdW x
      else 45 / 4 + (9 / 2) * (x - 3) + (1 / 100) * (x - 3) ^ 3 / (x - 2) ^ 2 from
      funext rBoundedVdW_def]
    exact (hasDerivAt_if_le_of_eq hpoly hrhs heq3).congr_deriv (by
      simp only [le_refl, ↓reduceIte, deriv_polyVdW]; norm_num)
  · have hev : rBoundedVdW =ᶠ[𝓝 ν]
        fun x ↦ 45 / 4 + (9 / 2) * (x - 3) + (1 / 100) * (x - 3) ^ 3 / (x - 2) ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun x (hx : 3 < x) ↦ rBoundedVdW_of_gt hx
    simpa [hgt.not_ge] using (hasDerivAt_rBoundedVdW_rhs (by linarith)).congr_of_eventuallyEq hev

/-- Closed-form first derivative of `rBoundedVdW`. -/
theorem deriv_rBoundedVdW (ν : ℝ) :
    deriv rBoundedVdW ν =
      if ν ≤ 3 then deriv polyVdW ν
      else 9 / 2 + (1 / 100) * ((ν - 3) ^ 2 * ν) / (ν - 2) ^ 3 :=
  (hasDerivAt_rBoundedVdW ν).deriv

/-- Closed-form `HasDerivAt` for `deriv rBoundedVdW` at every $\nu \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_rBoundedVdW (ν : ℝ) :
    HasDerivAt (deriv rBoundedVdW)
      (if ν ≤ 3 then (ν - 2) * (ν - 3) else (1 / 100) * (6 * (ν - 3)) / (ν - 2) ^ 4) ν := by
  let g : ℝ → ℝ := fun x ↦
    if x ≤ 3 then deriv polyVdW x else 9 / 2 + (1 / 100) * ((x - 3) ^ 2 * x) / (x - 2) ^ 3
  have hg : HasDerivAt g
      (if ν ≤ 3 then (ν - 2) * (ν - 3) else (1 / 100) * (6 * (ν - 3)) / (ν - 2) ^ 4) ν := by
    rcases lt_trichotomy ν 3 with hlt | rfl | hgt
    · have hev : g =ᶠ[𝓝 ν] deriv polyVdW :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt)
          fun x (hx : x < 3) ↦ by simp [g, hx.le]
      simpa [hlt.le, show ν ^ 2 - 5 * ν + 6 = (ν - 2) * (ν - 3) from by ring] using
        (hasDerivAt_deriv_polyVdW ν).congr_of_eventuallyEq hev
    · have hpoly : HasDerivAt (deriv polyVdW) 0 3 :=
        (hasDerivAt_deriv_polyVdW 3).congr_deriv (by norm_num)
      have hrhs : HasDerivAt
          (fun x : ℝ ↦ 9 / 2 + (1 / 100) * ((x - 3) ^ 2 * x) / (x - 2) ^ 3) 0 3 :=
        (hasDerivAt_deriv_rBoundedVdW_rhs (by norm_num : (3 : ℝ) ≠ 2)).congr_deriv (by norm_num)
      have heq3 : deriv polyVdW 3 =
          9 / 2 + (1 / 100) * (((3 : ℝ) - 3) ^ 2 * 3) / ((3 : ℝ) - 2) ^ 3 := by
        rw [deriv_polyVdW]; norm_num
      simpa [g] using hasDerivAt_if_le_of_eq hpoly hrhs heq3
    · have hev : g =ᶠ[𝓝 ν]
          fun x ↦ 9 / 2 + (1 / 100) * ((x - 3) ^ 2 * x) / (x - 2) ^ 3 :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt)
          fun x (hx : 3 < x) ↦ by simp [g, hx.not_ge]
      simpa [hgt.not_ge] using
        (hasDerivAt_deriv_rBoundedVdW_rhs (by linarith)).congr_of_eventuallyEq hev
  exact hg.congr_of_eventuallyEq (Filter.Eventually.of_forall deriv_rBoundedVdW)

/-- Closed-form second derivative of `rBoundedVdW`. -/
theorem secondDeriv_rBoundedVdW (ν : ℝ) :
    deriv (deriv rBoundedVdW) ν =
      if ν ≤ 3 then (ν - 2) * (ν - 3) else (1 / 100) * (6 * (ν - 3)) / (ν - 2) ^ 4 :=
  (hasDerivAt_deriv_rBoundedVdW ν).deriv

/-- `rBoundedVdW` is $C^2$ on $(0, \infty)$. -/
theorem contDiffOn_two_rBoundedVdW : ContDiffOn ℝ 2 rBoundedVdW (Ioi 0) := by
  have hdiff0 : DifferentiableOn ℝ rBoundedVdW (Ioi 0) :=
    fun ν _ ↦ (hasDerivAt_rBoundedVdW ν).differentiableAt.differentiableWithinAt
  have hdiff1 : DifferentiableOn ℝ (deriv rBoundedVdW) (Ioi 0) :=
    fun ν _ ↦ (hasDerivAt_deriv_rBoundedVdW ν).differentiableAt.differentiableWithinAt
  have hcont2 : ContinuousOn (deriv (deriv rBoundedVdW)) (Ioi 0) := by
    have heq : EqOn (deriv (deriv rBoundedVdW))
        (fun ν : ℝ ↦ if ν ≤ 3 then (ν - 2) * (ν - 3)
          else (1 / 100) * (6 * (ν - 3)) / (ν - 2) ^ 4) (Ioi 0) :=
      fun ν _ ↦ secondDeriv_rBoundedVdW ν
    refine ContinuousOn.congr ?_ heq
    refine ContinuousOn.if ?_ (by fun_prop) ?_
    · rintro a ⟨_, ha⟩
      rw [show ({x : ℝ | x ≤ 3} : Set ℝ) = Iic 3 from rfl, frontier_Iic, mem_singleton_iff] at ha
      subst ha; norm_num
    · refine ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).const_mul
        (1 / 100)).div ((continuousOn_id.sub continuousOn_const).pow 4) ?_
      intro x hx
      have hge : x ∈ Ici 3 := (show closure {a : ℝ | ¬a ≤ 3} = Ici 3 from by
        simp only [not_le]; exact closure_Ioi (a := (3 : ℝ))) ▸ hx.2
      exact pow_ne_zero 4 (by linarith [mem_Ici.mp hge])
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨hdiff0, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hdiff1, by simp, contDiffOn_zero.mpr hcont2⟩

/-- Explicit pressure formula for `rBoundedVdW` on the vapor branch $\nu > 3$. -/
theorem barotropicPressure_rBoundedVdW_eq_of_gt {ν : ℝ} (hν : 3 < ν) :
    barotropicPressure rBoundedVdW ν =
      9 / 4 + (1 / 100) * (ν - 3) ^ 2 * (5 * (ν - 3) + 9) / (ν - 2) ^ 3 := by
  have hne : ν - 2 ≠ 0 := by linarith
  rw [barotropicPressure_def, deriv_rBoundedVdW, rBoundedVdW_of_gt hν]
  simp only [hν.not_ge, ↓reduceIte]
  field_simp [hne]; ring

/-- `rBoundedVdW` is a van der Waals equation of state on $(2, 3)$. -/
instance instIsVanDerWaalsEOSRBoundedVdW : IsVanDerWaalsEOS rBoundedVdW 2 3 where
  differentiableAt ν _ := (hasDerivAt_rBoundedVdW ν).differentiableAt
  pos ν hν := by
    have hmem : 0 < ν := hν
    rcases le_or_gt ν 3 with hle | hgt
    · rw [rBoundedVdW_of_le hle]
      exact IsBarotropicFluidEOS.pos (r := polyVdW) ν hmem
    · rw [rBoundedVdW_of_gt hgt]
      have h3 : 0 < ν - 3 := by linarith
      have h2 : 0 < ν - 2 := by linarith
      positivity
  pressure_pos ν hν := by
    have hmem : 0 < ν := hν
    rcases le_or_gt ν 3 with hle | hgt
    · rw [rBoundedVdW_of_le hle, deriv_rBoundedVdW]; simp only [hle, ↓reduceIte]
      exact IsBarotropicFluidEOS.pressure_pos (r := polyVdW) ν hmem
    · have hp := barotropicPressure_rBoundedVdW_eq_of_gt hgt
      rw [barotropicPressure_def] at hp
      have h3 : 0 < ν - 3 := by linarith
      have h2 : 0 < ν - 2 := by linarith
      have hpos : 0 < 9 / 4 + (1 / 100) * (ν - 3) ^ 2 * (5 * (ν - 3) + 9) / (ν - 2) ^ 3 := by
        positivity
      linarith
  hνA := by norm_num
  hAB := by norm_num
  contDiffOn_two := contDiffOn_two_rBoundedVdW
  secondDeriv_pos_left ν hν := by
    have hle : ν ≤ 3 := by linarith [hν.2]
    rw [secondDeriv_rBoundedVdW]; simp only [hle, ↓reduceIte]
    exact mul_pos_of_neg_of_neg (by linarith [hν.2]) (by linarith [hν.2])
  secondDeriv_neg_mid ν hν := by
    rw [secondDeriv_rBoundedVdW]; simp only [hν.2.le, ↓reduceIte]
    exact mul_neg_of_pos_of_neg (by linarith [hν.1]) (by linarith [hν.2])
  secondDeriv_pos_right ν hν := by
    have hgt : 3 < ν := hν
    rw [secondDeriv_rBoundedVdW]; simp only [hgt.not_ge, ↓reduceIte]
    have h3 : 0 < ν - 3 := by linarith
    have h2 : 0 < ν - 2 := by linarith
    positivity

/-- On the vapor branch $\nu > 3$, `deriv rBoundedVdW ν > 9 / 2`. -/
theorem deriv_rBoundedVdW_gt_of_three_lt {ν : ℝ} (hν : 3 < ν) :
    9 / 2 < deriv rBoundedVdW ν := by
  rw [deriv_rBoundedVdW]; simp only [hν.not_ge, ↓reduceIte]
  have h3 : 0 < ν - 3 := by linarith
  have h2 : 0 < ν - 2 := by linarith
  have hpos : 0 < (1 / 100) * ((ν - 3) ^ 2 * ν) / (ν - 2) ^ 3 := by positivity
  linarith

/-- On the vapor branch $\nu > 3$, `barotropicPressure rBoundedVdW ν < 117 / 50`. -/
theorem barotropicPressure_rBoundedVdW_lt_of_three_lt {ν : ℝ} (hν : 3 < ν) :
    barotropicPressure rBoundedVdW ν < 117 / 50 := by
  rw [barotropicPressure_rBoundedVdW_eq_of_gt hν]
  have h3 : 0 < ν - 3 := by linarith
  have h2 : 0 < ν - 2 := by linarith
  have hnum : (ν - 3) ^ 2 * (5 * (ν - 3) + 9) < 9 * (ν - 2) ^ 3 := by
    have hdiff : 9 * (ν - 2) ^ 3 - (ν - 3) ^ 2 * (5 * (ν - 3) + 9) =
        4 * (ν - 3) ^ 3 + 18 * (ν - 3) ^ 2 + 27 * (ν - 3) + 9 := by ring
    have hpos : 0 < 4 * (ν - 3) ^ 3 + 18 * (ν - 3) ^ 2 + 27 * (ν - 3) + 9 := by positivity
    linarith
  have hdiv : (ν - 3) ^ 2 * (5 * (ν - 3) + 9) / (ν - 2) ^ 3 < 9 :=
    (div_lt_iff₀ (pow_pos h2 3)).mpr hnum
  have hrew : (1 / 100 : ℝ) * (ν - 3) ^ 2 * (5 * (ν - 3) + 9) / (ν - 2) ^ 3 =
      (1 / 100) * ((ν - 3) ^ 2 * (5 * (ν - 3) + 9) / (ν - 2) ^ 3) := by ring
  linarith

/-- At $\nu = 3 / 2$, `deriv rBoundedVdW (3 / 2) = 9 / 2`. -/
theorem deriv_rBoundedVdW_three_halves : deriv rBoundedVdW (3 / 2) = 9 / 2 := by
  rw [deriv_rBoundedVdW]; simp only [show (3 / 2 : ℝ) ≤ 3 from by norm_num, ↓reduceIte,
    deriv_polyVdW]
  norm_num

/-- At $\nu = 3 / 2$, `barotropicPressure rBoundedVdW (3 / 2) = 153 / 64`. -/
theorem barotropicPressure_rBoundedVdW_three_halves :
    barotropicPressure rBoundedVdW (3 / 2) = 153 / 64 := by
  rw [barotropicPressure_def, deriv_rBoundedVdW_three_halves,
    rBoundedVdW_of_le (by norm_num), polyVdW_def]
  norm_num

/-- At $\nu = 2$, `barotropicPressure rBoundedVdW 2 = 8 / 3`. -/
theorem barotropicPressure_rBoundedVdW_two : barotropicPressure rBoundedVdW 2 = 8 / 3 := by
  rw [barotropicPressure_def, deriv_rBoundedVdW, rBoundedVdW_of_le (by norm_num), polyVdW_def]
  simp only [show (2 : ℝ) ≤ 3 from by norm_num, ↓reduceIte, deriv_polyVdW]
  norm_num

/-- `rBoundedVdW` violates vapor-branch pressure reachability: no $\nu > 3$ satisfies
$\check p(2) \le \check p(\nu)$. -/
theorem not_exists_vapor_pressure_ge_rBoundedVdW :
    ¬ ∃ ν > (3 : ℝ), barotropicPressure rBoundedVdW 2 ≤ barotropicPressure rBoundedVdW ν := by
  rintro ⟨ν, hν, hle⟩
  linarith [barotropicPressure_rBoundedVdW_lt_of_three_lt hν, barotropicPressure_rBoundedVdW_two]

end Papers.arxiv_2308_12135
