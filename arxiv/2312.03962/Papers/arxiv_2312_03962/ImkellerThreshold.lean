module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.ImkellerLedererODE

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Baxendale's Potential Formula and Critical Chemnitz–Engel Threshold

Complete analytical theory of the Imkeller–Lederer top Lyapunov scaling function `imkellerPsi`
($\Psi(\zeta)$ in Baxendale `arxiv-2312.03962`, equation `\eqref{Psi}`) and the critical
Chemnitz–Engel threshold `chemnitzEngelCrit` ($c_* > 0$):

1. **Cubic potential representation (`imkellerPotential`, `imkellerPsi_eq_baxendale_formula`,
   `imkellerPsi_eq_potential_ratio`)**: via the rescaling $v = \zeta^{1/3} u$ on $(0, \infty)$,
   both cubic-potential integrals in Baxendale's `\eqref{Psi}` are integrable on $(0, \infty)$,
   the normalizing denominator is strictly positive, and $\Psi(\zeta)$ equals Baxendale's ratio
   in terms of $V(v) = \frac{v^3}{6} - \frac{v}{2}$.
2. **Small-$\zeta$ asymptotics and global continuity (`tendsto_imkellerPsi_nhdsGT_zero`,
   `continuousOn_imkellerPsi_Ioi`, `continuous_imkellerPsi`)**: Laplace-method concentration near
   the potential minimum $v = 1$ gives $\lim_{\zeta \to 0^+} \Psi(\zeta) = 0$, matching
   $\Psi(\zeta) = 0$ on $(-\infty, 0]$ so that `imkellerPsi` is continuous on all of $\mathbb{R}$.
3. **Strict monotonicity of the potential numerator and unique positive zero `chemnitzEngelCrit`
   (`existsUnique_pos_imkellerPsi_eq_zero`, `chemnitzEngelCrit_pos`,
   `imkellerPsi_chemnitzEngelCrit`, `imkellerPsi_lt_zero_iff`, `imkellerPsi_pos_iff`)**: folding
   $(1, \sqrt{3})$ onto $(0, 1)$ along the cubic level-set involution
   $\tau(u) = \frac{-u + \sqrt{12 - 3 u^2}}{2}$ shows strict decrease of the numerator in
   $\beta = 1 / \zeta > 0$, yielding the unique positive root $c_* > 0$ with $\Psi < 0$ on
   $(0, c_*)$ and $\Psi > 0$ on $(c_*, \infty)$.

## Main declarations

- `Papers.«arxiv-2312.03962».imkellerPotential` ,
  `Papers.«arxiv-2312.03962».integrableOn_baxendale_num` ,
  `Papers.«arxiv-2312.03962».integrableOn_baxendale_denom` ,
  `Papers.«arxiv-2312.03962».baxendale_denom_pos` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_eq_baxendale_formula` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_eq_potential_ratio` .
- `Papers.«arxiv-2312.03962».continuousOn_imkellerPsi_Ioi` ,
  `Papers.«arxiv-2312.03962».tendsto_imkellerPsi_nhdsGT_zero` ,
  `Papers.«arxiv-2312.03962».continuous_imkellerPsi`.
- `Papers.«arxiv-2312.03962».existsUnique_pos_imkellerPsi_eq_zero` ,
  `Papers.«arxiv-2312.03962».chemnitzEngelCrit` ,
  `Papers.«arxiv-2312.03962».chemnitzEngelCrit_pos` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_chemnitzEngelCrit` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_eq_zero_iff_of_pos` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_lt_zero_iff` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_pos_iff` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_nonpos_iff` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_lt_zero_of_mem_Ioo` ,
  `Papers.«arxiv-2312.03962».imkellerPsi_pos_of_gt` .

## Source correspondence

- `StocHopf_Bax.tex`, Section 2.3 (equation `\eqref{Psi}` and
  critical threshold $c_* > 0$ of Engel–Lamb–Rasmussen / Chemnitz–Engel) and Section 3.5
  (Corollary `\ref{cor CE unif}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

noncomputable section

namespace Papers.arxiv_2312_03962

/-! ### 1. Cubic potential and equivalence with Baxendale's `\eqref{Psi}` -/

/-- Cubic potential $V(v) = \frac{v^3}{6} - \frac{v}{2}$ governing the unrescaled integral ratio
representation of `imkellerPsi`. -/
def imkellerPotential (v : ℝ) : ℝ := v ^ 3 / 6 - v / 2

lemma imkellerPotential_def (v : ℝ) : imkellerPotential v = v ^ 3 / 6 - v / 2 := rfl

@[simp, grind =]
lemma imkellerPotential_apply (v : ℝ) : imkellerPotential v = v ^ 3 / 6 - v / 2 := rfl

private lemma exp_neg_mul_imkellerPotential_le {β v : ℝ} (hβ : 0 ≤ β) (hv : 0 ≤ v) :
    Real.exp (-β * imkellerPotential v) ≤
      Real.exp ((4 / 3) * β) * Real.exp (-(β / 12) * v ^ 3) := by
  rw [← Real.exp_add, add_comm, imkellerPotential_apply]
  refine Real.exp_le_exp.mpr ?_
  have hcub : -(v ^ 3 / 6 - v / 2) ≤ -(1 / 12 : ℝ) * v ^ 3 + 4 / 3 := by
    nlinarith [mul_nonneg (sq_nonneg (v - 2)) (by linarith : 0 ≤ v + 4)]
  linarith [mul_le_mul_of_nonneg_left hcub hβ]

private lemma integrableOn_rpow_exp_potential {β p : ℝ} (hβ : 0 < β) (hp : -1 < p) :
    IntegrableOn (fun v : ℝ ↦ v ^ p * Real.exp (-β * imkellerPotential v)) (Ioi 0) := by
  refine ((integrableOn_rpow_mul_exp_neg_mul_cube_Ioi hp (r := β / 12) (by positivity)).const_mul
    (Real.exp ((4 / 3) * β))).mono'
    ((measurable_id.pow_const p).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by unfold imkellerPotential; fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv p),
    abs_of_pos (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left (exp_neg_mul_imkellerPotential_le hβ.le hv.le)
    (Real.rpow_pos_of_pos hv p).le]

/-- Integrability of the numerator integral $\int_0^\infty v^{1/2}
\exp(-\frac{1}{\zeta}(\frac{v^3}{6} - \frac{v}{2}))\,dv$ for $\zeta > 0$. -/
theorem integrableOn_baxendale_num {ζ : ℝ} (hζ : 0 < ζ) :
    IntegrableOn
      (fun v : ℝ ↦ v ^ ((1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))) (Ioi 0) :=
  integrableOn_rpow_exp_potential (one_div_pos.mpr hζ) (by norm_num)

/-- Integrability of the denominator integral $\int_0^\infty v^{-1/2}
\exp(-\frac{1}{\zeta}(\frac{v^3}{6} - \frac{v}{2}))\,dv$ for $\zeta > 0$. -/
theorem integrableOn_baxendale_denom {ζ : ℝ} (hζ : 0 < ζ) :
    IntegrableOn
      (fun v : ℝ ↦ v ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))) (Ioi 0) :=
  integrableOn_rpow_exp_potential (one_div_pos.mpr hζ) (by norm_num)

private lemma integral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    (∫ v in Ioi (0 : ℝ), g v) = ∫ u in Ioi (0 : ℝ), c * g (c * u) := by
  have himg : (fun u : ℝ ↦ c * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos hc hu,
      fun hv ↦ ⟨v / c, div_pos hv hc, mul_div_cancel₀ _ hc.ne'⟩⟩
  have hjac := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := fun u : ℝ ↦ c * u) (f' := fun _ ↦ c)
    (fun u _ ↦ by simpa using ((hasDerivAt_id' u).const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) g
  rw [himg] at hjac; simpa [abs_of_pos hc, smul_eq_mul] using hjac

private lemma rpow_one_mul_neg_half {c : ℝ} (hc : 0 < c) :
    c * c ^ (-(1 : ℝ) / 2) = c ^ ((1 : ℝ) / 2) := by
  simpa [Real.rpow_one] using (Real.rpow_add hc 1 (-(1 : ℝ) / 2)).symm.trans (by norm_num)

private lemma rpow_neg_half_mul_self_pos {v : ℝ} (hv : 0 < v) :
    v ^ (-(1 : ℝ) / 2) * v = v ^ ((1 : ℝ) / 2) := by
  simpa [Real.rpow_one, mul_comm] using rpow_one_mul_neg_half hv

private lemma baxendale_exp_rescale {ζ u : ℝ} (hζ : 0 < ζ) :
    -(1 / ζ) * imkellerPotential (ζ ^ ((1 : ℝ) / 3) * u) =
      -u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)) := by
  set c : ℝ := ζ ^ ((1 : ℝ) / 3)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos hζ _).ne'
  have hc3 : c ^ 3 = ζ := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hζ.le]; norm_num
  have hc2 : c ^ 2 = ζ ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hζ.le]; norm_num
  rw [imkellerPotential_apply, ← hc2, ← hc3]; field_simp [hc]; ring

private lemma baxendale_denom_eq_rescale {ζ : ℝ} (hζ : 0 < ζ) :
    (∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / ζ) * imkellerPotential v)) =
      ζ ^ ((1 : ℝ) / 6) * ∫ u in Ioi (0 : ℝ),
        u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) := by
  set c : ℝ := ζ ^ ((1 : ℝ) / 3)
  have hc : 0 < c := Real.rpow_pos_of_pos hζ _
  have hc_half : c ^ ((1 : ℝ) / 2) = ζ ^ ((1 : ℝ) / 6) := by
    dsimp [c]; rw [← Real.rpow_mul hζ.le]; norm_num
  rw [integral_Ioi_comp_mul_left hc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [Real.mul_rpow hc.le hu.le, baxendale_exp_rescale hζ, ← hc_half]
  linear_combination
    (u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) *
      rpow_one_mul_neg_half hc

private lemma baxendale_diff_eq_rescale {ζ : ℝ} (hζ : 0 < ζ) :
    (∫ v in Ioi (0 : ℝ),
        v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-(1 / ζ) * imkellerPotential v)) =
      ζ ^ ((1 : ℝ) / 6) * ∫ u in Ioi (0 : ℝ),
        u ^ (-(1 : ℝ) / 2) * (u * ζ ^ ((1 : ℝ) / 3) - 1) *
          Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) := by
  set c : ℝ := ζ ^ ((1 : ℝ) / 3)
  have hc : 0 < c := Real.rpow_pos_of_pos hζ _
  have hc_half : c ^ ((1 : ℝ) / 2) = ζ ^ ((1 : ℝ) / 6) := by
    dsimp [c]; rw [← Real.rpow_mul hζ.le]; norm_num
  rw [integral_Ioi_comp_mul_left hc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [Real.mul_rpow hc.le hu.le, baxendale_exp_rescale hζ, ← hc_half]
  change c * ((c ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2)) * (c * u - 1) *
      Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) =
    c ^ ((1 : ℝ) / 2) * (u ^ (-(1 : ℝ) / 2) * (u * c - 1) *
      Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))))
  linear_combination
    (u ^ (-(1 : ℝ) / 2) * (u * c - 1) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) *
      rpow_one_mul_neg_half hc

/-- Strict positivity of the normalizing denominator $\int_0^\infty v^{-1/2}
\exp(-\frac{1}{\zeta}(\frac{v^3}{6} - \frac{v}{2}))\,dv$ for all $\zeta > 0$. -/
theorem baxendale_denom_pos {ζ : ℝ} (hζ : 0 < ζ) :
    0 < ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2)) := by
  have heq := baxendale_denom_eq_rescale hζ
  simp only [imkellerPotential_apply] at heq
  rw [heq]; exact mul_pos (Real.rpow_pos_of_pos hζ _) (imkellerPsi_denom_pos hζ)

/-- Cubic-potential ratio formula $\Psi(\zeta) = \frac{\int_0^\infty v^{-1/2} (v - 1)
\exp(-\frac{1}{\zeta} V(v))\,dv}{2 \int_0^\infty v^{-1/2} \exp(-\frac{1}{\zeta} V(v))\,dv}$ for
$\zeta > 0$. -/
theorem imkellerPsi_eq_potential_ratio {ζ : ℝ} (hζ : 0 < ζ) :
    imkellerPsi ζ =
      (∫ v in Ioi (0 : ℝ),
        v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-(1 / ζ) * imkellerPotential v)) /
      (2 * ∫ v in Ioi (0 : ℝ),
        v ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / ζ) * imkellerPotential v)) := by
  rw [imkellerPsi_of_pos hζ, baxendale_diff_eq_rescale hζ, baxendale_denom_eq_rescale hζ]
  set N := ∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * (u * ζ ^ ((1 : ℝ) / 3) - 1) *
    Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))
  set D := ∫ u in Ioi (0 : ℝ),
    u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))
  have hc : ζ ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hζ _).ne'
  have hd : D ≠ 0 := (imkellerPsi_denom_pos hζ).ne'
  field_simp [hc, hd]

/-- Unrescaled cubic-potential integral ratio formula for `imkellerPsi ζ` ($\zeta > 0$):
$\Psi(\zeta) = \frac{1}{2}\left(\frac{\int_0^\infty v^{1/2} \exp(-\frac{1}{\zeta}(\frac{v^3}{6} -
\frac{v}{2}))\,dv}{\int_0^\infty v^{-1/2} \exp(-\frac{1}{\zeta}(\frac{v^3}{6} -
\frac{v}{2}))\,dv} - 1\right)$. -/
theorem imkellerPsi_eq_baxendale_formula {ζ : ℝ} (hζ : 0 < ζ) :
    imkellerPsi ζ = (1 / 2) *
      ((∫ v in Ioi (0 : ℝ), v ^ ((1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))) /
       (∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))) -
        1) := by
  rw [imkellerPsi_eq_potential_ratio hζ]; simp only [imkellerPotential_apply]
  have hsplit : (∫ v in Ioi (0 : ℝ),
      v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))) =
      (∫ v in Ioi (0 : ℝ), v ^ ((1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))) -
      (∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))) := by
    rw [← MeasureTheory.integral_sub (integrableOn_baxendale_num hζ)
      (integrableOn_baxendale_denom hζ)]
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      linear_combination Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2)) * rpow_neg_half_mul_self_pos hv
  rw [hsplit]
  set A := ∫ v in Ioi (0 : ℝ), v ^ ((1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))
  set B := ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / ζ) * (v ^ 3 / 6 - v / 2))
  have hB : B ≠ 0 := (baxendale_denom_pos hζ).ne'
  field_simp [hB]

/-! ### 2. Small-`ζ` limit `ζ → 0⁺` and global continuity of `imkellerPsi` -/

private def imkellerNum (β : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * imkellerPotential v)

private def imkellerDen (β : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-β * imkellerPotential v)

private lemma integrableOn_imkellerNum {β : ℝ} (hβ : 0 < β) :
    IntegrableOn
      (fun v : ℝ ↦ v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * imkellerPotential v)) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_rpow_exp_potential hβ (p := 1 / 2) (by norm_num)).sub
      (integrableOn_rpow_exp_potential hβ (p := -(1 : ℝ) / 2) (by norm_num)))
    (fun v hv ↦ by
      dsimp only [Pi.sub_apply]
      linear_combination -Real.exp (-β * imkellerPotential v) * rpow_neg_half_mul_self_pos hv)
    measurableSet_Ioi

private lemma imkellerNum_eq_sub {β : ℝ} (hβ : 0 < β) :
    imkellerNum β =
      (∫ v in Ioi (0 : ℝ), v ^ ((1 : ℝ) / 2) * Real.exp (-β * imkellerPotential v)) -
      imkellerDen β := by
  unfold imkellerNum imkellerDen
  rw [← MeasureTheory.integral_sub (integrableOn_rpow_exp_potential hβ (by norm_num))
    (integrableOn_rpow_exp_potential hβ (by norm_num))]
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
    linear_combination Real.exp (-β * imkellerPotential v) * rpow_neg_half_mul_self_pos hv

private lemma imkellerDen_pos {β : ℝ} (hβ : 0 < β) : 0 < imkellerDen β := by
  have h := baxendale_denom_pos (one_div_pos.mpr hβ)
  rw [one_div_one_div] at h; simpa [imkellerDen, imkellerPotential_apply] using h

private lemma imkellerPsi_eq_num_div_den {ζ : ℝ} (hζ : 0 < ζ) :
    imkellerPsi ζ = imkellerNum (1 / ζ) / (2 * imkellerDen (1 / ζ)) :=
  imkellerPsi_eq_potential_ratio hζ

private lemma continuousAt_integral_rpow_exp_potential {p β₀ : ℝ} (hp : -1 < p) (hβ₀ : 0 < β₀) :
    ContinuousAt
      (fun β : ℝ ↦ ∫ v in Ioi (0 : ℝ), v ^ p * Real.exp (-β * imkellerPotential v)) β₀ := by
  let bound : ℝ → ℝ := fun v ↦
    Real.exp ((8 / 3) * β₀) * (v ^ p * Real.exp (-(β₀ / 24) * v ^ 3))
  refine MeasureTheory.continuousAt_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := bound) ?_ ?_
    ((integrableOn_rpow_mul_exp_neg_mul_cube_Ioi hp (r := β₀ / 24) (by positivity)).const_mul _) ?_
  · exact Eventually.of_forall fun _ ↦ (measurable_id.pow_const p).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by unfold imkellerPotential; fun_prop))
  · filter_upwards [Ioo_mem_nhds (by linarith : β₀ / 2 < β₀) (by linarith : β₀ < 2 * β₀)]
      with β ⟨hβ1, hβ2⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv.le 3
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv p),
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-β * imkellerPotential v) ≤
        Real.exp ((8 / 3) * β₀) * Real.exp (-(β₀ / 24) * v ^ 3) :=
      (exp_neg_mul_imkellerPotential_le (by linarith) hv.le).trans (by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith))
    dsimp only [bound]
    linarith [mul_le_mul_of_nonneg_left hexp (Real.rpow_pos_of_pos hv p).le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    exact Continuous.continuousAt (by unfold imkellerPotential; fun_prop)

private lemma continuousAt_imkellerDen {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ContinuousAt imkellerDen β₀ :=
  continuousAt_integral_rpow_exp_potential (by norm_num) hβ₀

private lemma continuousAt_imkellerNum {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ContinuousAt imkellerNum β₀ := by
  refine ((continuousAt_integral_rpow_exp_potential (p := (1 : ℝ) / 2) (by norm_num) hβ₀).sub
    (continuousAt_imkellerDen hβ₀)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hβ₀] with β hβ using imkellerNum_eq_sub hβ

private lemma continuousOn_imkellerNum : ContinuousOn imkellerNum (Ioi 0) :=
  fun _ hβ ↦ (continuousAt_imkellerNum hβ).continuousWithinAt

private lemma continuousAt_imkellerPsi_of_pos {ζ₀ : ℝ} (hζ₀ : 0 < ζ₀) :
    ContinuousAt imkellerPsi ζ₀ := by
  have hinv : ContinuousAt (fun ζ : ℝ ↦ 1 / ζ) ζ₀ :=
    continuousAt_const.div continuousAt_id hζ₀.ne'
  have hβ₀ : 0 < 1 / ζ₀ := one_div_pos.mpr hζ₀
  refine (((continuousAt_imkellerNum hβ₀).comp hinv).div
    (continuousAt_const.mul ((continuousAt_imkellerDen hβ₀).comp hinv))
    (mul_pos zero_lt_two (imkellerDen_pos hβ₀)).ne').congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hζ₀] with ζ hζ using imkellerPsi_eq_num_div_den hζ

/-- Continuity of `imkellerPsi` on $(0, \infty)$. -/
theorem continuousOn_imkellerPsi_Ioi : ContinuousOn imkellerPsi (Ioi 0) :=
  fun _ hζ ↦ (continuousAt_imkellerPsi_of_pos hζ).continuousWithinAt

private def shiftedPotential (v : ℝ) : ℝ := v ^ 3 / 6 - v / 2 + 1 / 3

private lemma shiftedPotential_eq_sq (v : ℝ) :
    shiftedPotential v = (v - 1) ^ 2 * (v + 2) / 6 := by
  unfold shiftedPotential; ring

private lemma exp_neg_mul_imkellerPotential_eq_shifted (β v : ℝ) :
    Real.exp (-β * imkellerPotential v) =
      Real.exp (β / 3) * Real.exp (-β * shiftedPotential v) := by
  rw [← Real.exp_add]; congr 1; unfold imkellerPotential shiftedPotential; ring

private lemma integrableOn_mul_exp_shifted {β : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn (fun v ↦ q v * Real.exp (-β * imkellerPotential v)) (Ioi 0)) :
    IntegrableOn (fun v ↦ q v * Real.exp (-β * shiftedPotential v)) (Ioi 0) := by
  have hmul : IntegrableOn
      (fun v ↦ Real.exp (-β / 3) * (q v * Real.exp (-β * imkellerPotential v))) (Ioi 0) :=
    hq.const_mul _
  refine hmul.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [exp_neg_mul_imkellerPotential_eq_shifted, ← mul_assoc, ← mul_assoc,
    mul_comm (Real.exp (-β / 3)), mul_assoc (q v), ← Real.exp_add,
    show -β / 3 + β / 3 = 0 by ring, Real.exp_zero, mul_one]

private lemma integral_Ioi_abs_sub_one_exp_quad_le {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun v : ℝ ↦ |v - 1| * Real.exp (-β * (v - 1) ^ 2 / 4)) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), |v - 1| * Real.exp (-β * (v - 1) ^ 2 / 4)) ≤ 4 / β := by
  let g : ℝ → ℝ := fun y ↦ -(2 / β) * Real.exp (-β * y ^ 2 / 4)
  let g' : ℝ → ℝ := fun y ↦ y * Real.exp (-β * y ^ 2 / 4)
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt g (g' y) y := fun y _ ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ -β * x ^ 2 / 4) (-β * y / 2) y :=
      (((hasDerivAt_pow 2 y).const_mul (-β)).div_const 4).congr_deriv (by simp; ring)
    refine (hq.exp.const_mul (-(2 / β))).congr_deriv ?_
    dsimp only [g']; field_simp [hβ.ne']
  have htop : Tendsto g atTop (𝓝 0) := by
    have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (Tendsto.const_mul_atTop (by positivity : 0 < β / 4) tendsto_id)).const_mul (2 / β)
    simp only [pow_zero, one_mul, mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
    rw [Real.norm_eq_abs]; dsimp only [g, Function.comp_def, id_eq]
    rw [abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two hβ), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 1)])) (by positivity)
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y (hy : 0 < y) ↦ by dsimp only [g']; positivity) htop
  have hval_Ioi : (∫ y in Ioi (0 : ℝ), g' y) = 2 / β := by simpa [g] using hftc
  have heq_abs : ∀ x : ℝ, g' |x| = |x| * Real.exp (-β * x ^ 2 / 4) := fun x ↦ by
    dsimp only [g']; rw [sq_abs]
  have hint_univ_val : (∫ x : ℝ, |x| * Real.exp (-β * x ^ 2 / 4)) = 4 / β := by
    simp_rw [← heq_abs]; rw [integral_comp_abs, hval_Ioi]; ring
  have hint_x : Integrable (fun x : ℝ ↦ |x| * Real.exp (-β * x ^ 2 / 4)) := by
    by_contra hnot; linarith [integral_undef hnot, show (0 : ℝ) < 4 / β by positivity]
  have hint_shift := hint_x.comp_sub_right 1
  refine ⟨hint_shift.integrableOn, ?_⟩
  calc (∫ v in Ioi (0 : ℝ), |v - 1| * Real.exp (-β * (v - 1) ^ 2 / 4))
      ≤ ∫ v : ℝ, |v - 1| * Real.exp (-β * (v - 1) ^ 2 / 4) :=
        setIntegral_le_integral hint_shift (Eventually.of_forall fun _ ↦ by positivity)
    _ = ∫ x : ℝ, |x| * Real.exp (-β * x ^ 2 / 4) :=
        integral_sub_right_eq_self (fun x : ℝ ↦ |x| * Real.exp (-β * x ^ 2 / 4)) 1
    _ = 4 / β := hint_univ_val

private lemma shifted_denom_ge {β : ℝ} (hβ : 4 ≤ β) :
    (3 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-1) / Real.sqrt β ≤
      ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-β * shiftedPotential v) := by
  have hβ0 : 0 < β := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt β := Real.le_sqrt_of_sq_le (by linarith)
  have hsqrt_pos : 0 < Real.sqrt β := by linarith
  set b : ℝ := 1 + 1 / Real.sqrt β
  have hb_gt : 1 < b := by dsimp [b]; linarith [one_div_pos.mpr hsqrt_pos]
  have hb_le : b ≤ 3 / 2 := by
    dsimp [b]; linarith [one_div_le_one_div_of_le zero_lt_two hsqrt_ge]
  have hint_Ioi := integrableOn_mul_exp_shifted
    (integrableOn_rpow_exp_potential hβ0 (p := -(1 : ℝ) / 2) (by norm_num))
  have hmono_set :
      (∫ v in Icc 1 b, v ^ (-(1 : ℝ) / 2) * Real.exp (-β * shiftedPotential v)) ≤
        ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-β * shiftedPotential v) := by
    refine setIntegral_mono_set hint_Ioi ?_
      (Eventually.of_forall fun v hv ↦ lt_of_lt_of_le zero_lt_one hv.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    exact mul_nonneg (Real.rpow_pos_of_pos hv _).le (Real.exp_pos _).le
  set c_D : ℝ := (3 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-1)
  have hmono_on : (∫ _ in Icc 1 b, c_D) ≤
      ∫ v in Icc 1 b, v ^ (-(1 : ℝ) / 2) * Real.exp (-β * shiftedPotential v) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint_Ioi.mono_set fun v hv ↦ lt_of_lt_of_le zero_lt_one hv.1) measurableSet_Icc
      fun v ⟨hv1, hvb⟩ ↦ ?_
    have hv_rpow : (3 / 2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ v ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (hvb.trans hb_le) (by norm_num)
    have hsq_le : (v - 1) ^ 2 ≤ 1 / β := by
      have hv_sub : v - 1 ≤ 1 / Real.sqrt β := by dsimp [b] at hvb; linarith
      calc (v - 1) ^ 2 ≤ (1 / Real.sqrt β) ^ 2 := pow_le_pow_left₀ (by linarith) hv_sub 2
        _ = 1 / β := by rw [div_pow, one_pow, Real.sq_sqrt hβ0.le]
    have hW_le : β * shiftedPotential v ≤ 1 := by
      rw [shiftedPotential_eq_sq]
      have hm1 : (v - 1) ^ 2 * (v + 2) ≤ (1 / β) * (7 / 2) :=
        mul_le_mul hsq_le (by linarith) (by linarith) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1 hβ0.le
      have hβ_cancel : β * (1 / β * (7 / 2)) = 7 / 2 := by field_simp [hβ0.ne']
      linarith
    exact mul_le_mul hv_rpow (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  have hval : (∫ _ in Icc 1 b, c_D) = c_D / Real.sqrt β := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hb_gt.le, smul_eq_mul]; dsimp [b]; ring
  linarith

private lemma abs_shifted_num_le {β : ℝ} (hβ : 4 ≤ β) :
    |(∫ v in Ioi (0 : ℝ),
        v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * shiftedPotential v))| ≤
      Real.exp (-(β - 1) / 12) *
        (∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * |v - 1| * Real.exp (-shiftedPotential v)) +
      (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / β) := by
  have hβ0 : 0 < β := by linarith
  let tailDom : ℝ → ℝ := fun v ↦ v ^ (-(1 : ℝ) / 2) * |v - 1| * Real.exp (-shiftedPotential v)
  have htail_int : IntegrableOn tailDom (Ioi 0) := by
    refine (((integrableOn_rpow_exp_potential zero_lt_one (p := 1 / 2) (by norm_num)).add
      (integrableOn_rpow_exp_potential zero_lt_one (p := -(1 : ℝ) / 2) (by norm_num))).const_mul
      (Real.exp (-1 / 3))).mono'
      (((measurable_id.pow_const _).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))).mul
        (Continuous.aestronglyMeasurable (by unfold shiftedPotential; fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.norm_eq_abs]; dsimp only [tailDom]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv _), abs_abs,
      abs_of_pos (Real.exp_pos _),
      show Real.exp (-shiftedPotential v) =
        Real.exp (-1 / 3) * Real.exp (-1 * imkellerPotential v) by
        rw [← Real.exp_add]; congr 1; unfold shiftedPotential imkellerPotential; ring]
    have hsub : |v - 1| ≤ v + 1 := by
      have hs := abs_sub v 1; rw [abs_of_pos hv, abs_one] at hs; linarith
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (Real.rpow_pos_of_pos hv (-(1 : ℝ) / 2)).le)
      (mul_pos (Real.exp_pos (-1 / 3)) (Real.exp_pos (-1 * imkellerPotential v))).le
    refine hm.trans_eq ?_
    dsimp only [Pi.add_apply]
    linear_combination
      Real.exp (-1 / 3) * Real.exp (-1 * imkellerPotential v) * rpow_neg_half_mul_self_pos hv
  obtain ⟨hgauss_int, hgauss_le⟩ := integral_Ioi_abs_sub_one_exp_quad_le hβ0
  have hf_int := integrableOn_mul_exp_shifted
    (q := fun v ↦ v ^ (-(1 : ℝ) / 2) * (v - 1)) (integrableOn_imkellerNum hβ0)
  have habs_le :
      |(∫ v in Ioi (0 : ℝ),
          v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * shiftedPotential v))| ≤
        ∫ v in Ioi (0 : ℝ),
          ‖v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * shiftedPotential v)‖ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun v : ℝ ↦ v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * shiftedPotential v))
  set dom1 : ℝ → ℝ := fun v ↦ Real.exp (-(β - 1) / 12) * tailDom v
  set dom2 : ℝ → ℝ := fun v ↦
    (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * (|v - 1| * Real.exp (-β * (v - 1) ^ 2 / 4))
  have hmono :
      (∫ v in Ioi (0 : ℝ),
          ‖v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * shiftedPotential v)‖) ≤
        ∫ v in Ioi (0 : ℝ), (dom1 v + dom2 v) := by
    refine setIntegral_mono_on hf_int.norm ((htail_int.const_mul _).add (hgauss_int.const_mul _))
      measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv _),
      abs_of_pos (Real.exp_pos _)]
    have hd1_nn : 0 ≤ dom1 v := by dsimp [dom1, tailDom]; positivity
    have hd2_nn : 0 ≤ dom2 v := by dsimp [dom2]; positivity
    rcases lt_or_ge |v - 1| (1 / 2) with hnear | hfar
    · have hv_half : 1 / 2 < v := by linarith [(abs_lt.mp hnear).1]
      have hrpow : v ^ (-(1 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hv_half.le (by norm_num)
      have hW_ge : (v - 1) ^ 2 / 4 ≤ shiftedPotential v := by
        rw [shiftedPotential_eq_sq]; nlinarith [sq_nonneg (v - 1)]
      have hexp : Real.exp (-β * shiftedPotential v) ≤ Real.exp (-β * (v - 1) ^ 2 / 4) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hm : v ^ (-(1 : ℝ) / 2) * |v - 1| * Real.exp (-β * shiftedPotential v) ≤ dom2 v := by
        dsimp [dom2]; rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)) hexp
          (Real.exp_pos _).le (by positivity)
      linarith
    · have hsq_ge : 1 / 4 ≤ (v - 1) ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hfar 2
        rwa [sq_abs, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h
      have hW_ge : 1 / 12 ≤ shiftedPotential v := by rw [shiftedPotential_eq_sq]; nlinarith [hv.le]
      have hexp : Real.exp (-β * shiftedPotential v) ≤
          Real.exp (-(β - 1) / 12) * Real.exp (-shiftedPotential v) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        linarith [mul_le_mul_of_nonneg_left hW_ge (by linarith : 0 ≤ β - 1)]
      have hm : v ^ (-(1 : ℝ) / 2) * |v - 1| * Real.exp (-β * shiftedPotential v) ≤ dom1 v := by
        dsimp [dom1, tailDom]
        linarith [mul_le_mul_of_nonneg_left hexp
          (mul_nonneg (Real.rpow_pos_of_pos hv (-(1 : ℝ) / 2)).le (abs_nonneg (v - 1)))]
      linarith
  rw [MeasureTheory.integral_add (htail_int.const_mul _) (hgauss_int.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  dsimp only [tailDom] at hmono
  have h2 := mul_le_mul_of_nonneg_left hgauss_le
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2))
  linarith

/-- Small-$\zeta$ limit $\lim_{\zeta \to 0^+} \Psi(\zeta) = 0$. -/
theorem tendsto_imkellerPsi_nhdsGT_zero : Tendsto imkellerPsi (𝓝[>] 0) (𝓝 0) := by
  set C_tail := ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * |v - 1| * Real.exp (-shiftedPotential v)
  set c_D : ℝ := (3 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-1)
  set c₂ : ℝ := (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2)
  have hc_D_pos : 0 < c_D := by dsimp [c_D]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hC_nn : 0 ≤ C_tail := setIntegral_nonneg measurableSet_Ioi fun v (hv : 0 < v) ↦
    mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hv _).le (abs_nonneg _)) (Real.exp_pos _).le
  set A₁ : ℝ := C_tail * Real.exp (1 / 12) * 12 / (2 * c_D)
  set A₂ : ℝ := 2 * c₂ / c_D
  have hexp_lim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 12) tendsto_id)
  have hub_lim : Tendsto (fun β : ℝ ↦
      A₁ * (((1 / 12 : ℝ) * β) ^ 1 * Real.exp (-((1 / 12 : ℝ) * β))) + A₂ * (Real.sqrt β)⁻¹)
      atTop (𝓝 0) := by
    simpa using (hexp_lim.const_mul A₁).add
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul A₂)
  have hβ_lim : Tendsto (fun β : ℝ ↦ imkellerPsi (1 / β)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hub_lim
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with β hβ
    have hβ0 : 0 < β := by linarith
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
    set tildeN := ∫ v in Ioi (0 : ℝ),
      v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * shiftedPotential v)
    set tildeD := ∫ v in Ioi (0 : ℝ), v ^ (-(1 : ℝ) / 2) * Real.exp (-β * shiftedPotential v)
    have hD_ge : c_D / Real.sqrt β ≤ tildeD := shifted_denom_ge hβ
    have hD_pos : 0 < tildeD := lt_of_lt_of_le (div_pos hc_D_pos hsqrt_pos) hD_ge
    have hN_eq : imkellerNum β = Real.exp (β / 3) * tildeN := by
      unfold imkellerNum; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
        rw [exp_neg_mul_imkellerPotential_eq_shifted]; ring
    have hD_eq : imkellerDen β = Real.exp (β / 3) * tildeD := by
      unfold imkellerDen; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
        rw [exp_neg_mul_imkellerPotential_eq_shifted]; ring
    have hpsi_eq : imkellerPsi (1 / β) = tildeN / (2 * tildeD) := by
      rw [imkellerPsi_eq_num_div_den (one_div_pos.mpr hβ0), one_div_one_div, hN_eq, hD_eq]
      have hexp_ne : Real.exp (β / 3) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp_ne, hD_pos.ne']
    rw [Real.norm_eq_abs, hpsi_eq, abs_div, abs_of_pos (mul_pos zero_lt_two hD_pos)]
    refine (div_le_div₀ (by positivity) (abs_shifted_num_le hβ)
      (mul_pos zero_lt_two (div_pos hc_D_pos hsqrt_pos)) (by linarith)).trans ?_
    have hsqrt_le_β : Real.sqrt β ≤ β := by
      nlinarith [hsqrt_pos, show (Real.sqrt β) ^ 2 ≤ β ^ 2 by rw [Real.sq_sqrt hβ0.le]; nlinarith]
    have hexp_split :
        Real.exp (-(β - 1) / 12) = Real.exp (1 / 12) * Real.exp (-((1 / 12 : ℝ) * β)) := by
      rw [← Real.exp_add]; congr 1; ring
    have halg : (Real.exp (-(β - 1) / 12) * C_tail + c₂ * (4 / β)) / (2 * (c_D / Real.sqrt β)) =
        (C_tail * Real.exp (1 / 12) / (2 * c_D)) *
          (Real.sqrt β * Real.exp (-((1 / 12 : ℝ) * β))) + A₂ * (Real.sqrt β)⁻¹ := by
      rw [hexp_split, show A₂ = 2 * c₂ / c_D from rfl]
      field_simp [hc_D_pos.ne', hsqrt_pos.ne', hβ0.ne']; rw [Real.sq_sqrt hβ0.le]; ring
    rw [halg]
    have ht1 : (C_tail * Real.exp (1 / 12) / (2 * c_D)) *
          (Real.sqrt β * Real.exp (-((1 / 12 : ℝ) * β))) ≤
        A₁ * (((1 / 12 : ℝ) * β) ^ 1 * Real.exp (-((1 / 12 : ℝ) * β))) := by
      dsimp only [A₁]
      rw [pow_one, show C_tail * Real.exp (1 / 12) * 12 / (2 * c_D) *
          ((1 / 12 : ℝ) * β * Real.exp (-((1 / 12 : ℝ) * β))) =
        (C_tail * Real.exp (1 / 12) / (2 * c_D)) * (β * Real.exp (-((1 / 12 : ℝ) * β))) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsqrt_le_β (Real.exp_pos _).le) (by positivity)
    linarith
  exact (hβ_lim.comp tendsto_inv_nhdsGT_zero).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ζ (_ : 0 < ζ) using by simp [one_div])

/-- Global continuity of `imkellerPsi` on all of $\mathbb{R}$. -/
theorem continuous_imkellerPsi : Continuous imkellerPsi := by
  rw [continuous_iff_continuousAt]
  intro ζ₀
  rcases lt_trichotomy ζ₀ 0 with hneg | rfl | hpos
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with ζ hζ using imkellerPsi_of_nonpos (le_of_lt hζ)
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨continuousWithinAt_const.congr (fun ζ hζ ↦ imkellerPsi_of_nonpos hζ) imkellerPsi_zero,
      ?_⟩
    rw [← continuousWithinAt_Ioi_iff_Ici]
    simpa [ContinuousWithinAt, imkellerPsi_zero] using tendsto_imkellerPsi_nhdsGT_zero
  · exact continuousAt_imkellerPsi_of_pos hpos

/-! ### 3. Level-set folding, strict monotonicity, and `chemnitzEngelCrit` ($c_* > 0$) -/

private def levelTau (u : ℝ) : ℝ := (-u + Real.sqrt (12 - 3 * u ^ 2)) / 2

private def foldKernel (u : ℝ) : ℝ :=
  (levelTau u) ^ (-(1 : ℝ) / 2) * (levelTau u - 1) *
    ((levelTau u + 2 * u) / (2 * levelTau u + u)) - u ^ (-(1 : ℝ) / 2) * (1 - u)

private lemma one_lt_sqrt_three : (1 : ℝ) < Real.sqrt 3 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma levelTau_sq_rel {x : ℝ} (hx : x ^ 2 ≤ 4) :
    (levelTau x) ^ 2 + x * levelTau x + x ^ 2 - 3 = 0 := by
  have h2t : 2 * levelTau x + x = Real.sqrt (12 - 3 * x ^ 2) := by unfold levelTau; ring
  have hsq : (2 * levelTau x + x) ^ 2 = 12 - 3 * x ^ 2 := by rw [h2t, Real.sq_sqrt (by linarith)]
  linarith

private lemma lt_sqrt_twelve_sub {x : ℝ} (hx0 : 0 < x) (hx_sq : x ^ 2 < 3) :
    x < Real.sqrt (12 - 3 * x ^ 2) := by
  conv_lhs => rw [← Real.sqrt_sq hx0.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

private lemma levelTau_invol {x : ℝ} (hx0 : 0 < x) (hx3 : x < Real.sqrt 3) :
    levelTau (levelTau x) = x := by
  have hx_sq : x ^ 2 < 3 := by
    have h := pow_lt_pow_left₀ hx3 hx0.le two_ne_zero; rwa [Real.sq_sqrt (by norm_num)] at h
  have hsqrt_gt := lt_sqrt_twelve_sub hx0 hx_sq
  have hy_pos : 0 < levelTau x := by unfold levelTau; linarith
  have hrel := levelTau_sq_rel (by linarith : x ^ 2 ≤ 4)
  have hsq : (2 * x + levelTau x) ^ 2 = 12 - 3 * (levelTau x) ^ 2 := by
    linear_combination -4 * (-hrel)
  unfold levelTau
  have hsqrt_eq : Real.sqrt (12 - 3 * ((-x + Real.sqrt (12 - 3 * x ^ 2)) / 2) ^ 2) =
      2 * x + (-x + Real.sqrt (12 - 3 * x ^ 2)) / 2 := by
    change Real.sqrt (12 - 3 * (levelTau x) ^ 2) = 2 * x + levelTau x
    rw [← hsq, Real.sqrt_sq (by linarith)]
  rw [hsqrt_eq]; ring

private lemma levelTau_mem_Ioo {u : ℝ} (hu : u ∈ Ioo 0 1) :
    levelTau u ∈ Ioo 1 (Real.sqrt 3) := by
  rcases hu with ⟨hu0, hu1⟩
  have hgt : 2 + u < Real.sqrt (12 - 3 * u ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 + u)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hlt : Real.sqrt (12 - 3 * u ^ 2) < 2 * Real.sqrt 3 := by
    have h2s : 2 * Real.sqrt 3 = Real.sqrt 12 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq zero_le_two]
    rw [h2s]; exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_pos_of_pos hu0])
  unfold levelTau; exact ⟨by linarith, by linarith⟩

private lemma levelTau_mem_Ioo_symm {v : ℝ} (hv : v ∈ Ioo 1 (Real.sqrt 3)) :
    levelTau v ∈ Ioo 0 1 := by
  rcases hv with ⟨hv1, hv3⟩
  have hv0 : 0 < v := lt_trans zero_lt_one hv1
  have hv_sq : v ^ 2 < 3 := by
    have h := pow_lt_pow_left₀ hv3 hv0.le two_ne_zero; rwa [Real.sq_sqrt (by norm_num)] at h
  have hgt := lt_sqrt_twelve_sub hv0 hv_sq
  have hlt : Real.sqrt (12 - 3 * v ^ 2) < 2 + v := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 + v)]
    exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
  unfold levelTau; exact ⟨by linarith, by linarith⟩

private lemma image_levelTau_Ioo : levelTau '' Ioo 0 1 = Ioo 1 (Real.sqrt 3) := by
  ext v; simp only [mem_image]
  exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ levelTau_mem_Ioo hu, fun hv ↦
    ⟨levelTau v, levelTau_mem_Ioo_symm hv, levelTau_invol (lt_trans zero_lt_one hv.1) hv.2⟩⟩

private lemma injOn_levelTau_Ioo : InjOn levelTau (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
  rw [← levelTau_invol hu₁.1 (lt_trans hu₁.2 one_lt_sqrt_three),
    ← levelTau_invol hu₂.1 (lt_trans hu₂.2 one_lt_sqrt_three), heq]

private lemma imkellerPotential_levelTau {u : ℝ} (hu : u ∈ Ioo 0 1) :
    imkellerPotential (levelTau u) = imkellerPotential u := by
  have hP := levelTau_sq_rel (by nlinarith [hu.1, hu.2] : u ^ 2 ≤ 4)
  rw [imkellerPotential_apply, imkellerPotential_apply]
  linear_combination ((levelTau u - u) / 6) * hP

private lemma hasDerivAt_levelTau {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt levelTau (-(levelTau u + 2 * u) / (2 * levelTau u + u)) u := by
  have h12_pos : 0 < 12 - 3 * u ^ 2 := by nlinarith [hu.1, hu.2]
  have hq : HasDerivAt (fun x : ℝ ↦ 12 - 3 * x ^ 2) (-6 * u) u :=
    ((hasDerivAt_const u (12 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 3)).congr_deriv
      (by simp; ring)
  have hd : HasDerivAt levelTau ((-1 + -6 * u / (2 * Real.sqrt (12 - 3 * u ^ 2))) / 2) u := by
    unfold levelTau; exact ((hasDerivAt_id' u).neg.add (hq.sqrt h12_pos.ne')).div_const 2
  refine hd.congr_deriv ?_
  set s : ℝ := Real.sqrt (12 - 3 * u ^ 2)
  have h2t : 2 * levelTau u + u = s := by unfold levelTau; dsimp [s]; ring
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr h12_pos).ne'
  rw [h2t, show levelTau u = (-u + s) / 2 from rfl]
  field_simp [hs]
  ring

private lemma foldKernel_lt_zero {u : ℝ} (hu : u ∈ Ioo 0 1) : foldKernel u < 0 := by
  rcases hu with ⟨hu0, hu1⟩
  set τ : ℝ := levelTau u
  obtain ⟨hτ1, _⟩ := levelTau_mem_Ioo ⟨hu0, hu1⟩
  have hτ0 : 0 < τ := lt_trans zero_lt_one hτ1
  have hP : τ ^ 2 + u * τ + u ^ 2 - 3 = 0 := levelTau_sq_rel (by nlinarith)
  have hfac_pos : 0 < 2 - u - τ := by
    have hsqrt_lt : Real.sqrt (12 - 3 * u ^ 2) < 4 - u := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 - u)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_pos_of_pos (sub_pos.mpr hu1)])
    change 0 < 2 - u - (-u + Real.sqrt (12 - 3 * u ^ 2)) / 2; linarith
  have hpoly :
      (2 - u - τ) * (τ * (1 - u) ^ 2 * (2 * τ + u) ^ 2 - u * (τ - 1) ^ 2 * (τ + 2 * u) ^ 2) =
        6 * (1 - u) ^ 2 * (τ - 1) ^ 2 * (τ - u) := by
    linear_combination
      (2 * τ - 4 * τ ^ 2 - 2 * u + 4 * u * τ ^ 2 + u * τ ^ 3 +
        4 * u ^ 2 - 4 * u ^ 2 * τ - u ^ 3 * τ) * hP
  have hrhs_pos : 0 < 6 * (1 - u) ^ 2 * (τ - 1) ^ 2 * (τ - u) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hu1)))
      (sq_pos_of_pos (sub_pos.mpr hτ1))) (by linarith)
  have hdiff_pos : 0 < τ * (1 - u) ^ 2 * (2 * τ + u) ^ 2 - u * (τ - 1) ^ 2 * (τ + 2 * u) ^ 2 := by
    nlinarith
  set A : ℝ := τ ^ (-(1 : ℝ) / 2) * (τ - 1) * ((τ + 2 * u) / (2 * τ + u))
  set B : ℝ := u ^ (-(1 : ℝ) / 2) * (1 - u)
  have hA_nn : 0 ≤ A := by dsimp [A]; have := sub_pos.mpr hτ1; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; have := sub_pos.mpr hu1; positivity
  have hrpow_sq : ∀ {x : ℝ}, 0 < x → (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := fun {x} hx ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
      show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hden_pos : 0 < τ * u * (2 * τ + u) ^ 2 := by positivity
  have hA2 : A ^ 2 * (τ * u * (2 * τ + u) ^ 2) = u * (τ - 1) ^ 2 * (τ + 2 * u) ^ 2 := by
    dsimp [A]; have h2tu : 2 * τ + u ≠ 0 := by positivity
    rw [mul_pow, mul_pow, div_pow, hrpow_sq hτ0]; field_simp [hτ0.ne', h2tu]
  have hB2 : B ^ 2 * (τ * u * (2 * τ + u) ^ 2) = τ * (1 - u) ^ 2 * (2 * τ + u) ^ 2 := by
    dsimp [B]; rw [mul_pow, hrpow_sq hu0]; field_simp [hu0.ne']
  have hAB : A < B := (sq_lt_sq₀ hA_nn hB_nn).mp (by nlinarith)
  change A - B < 0; linarith

private lemma continuousOn_foldKernel : ContinuousOn foldKernel (Ioo 0 1) := fun u hu ↦ by
  have hτ_cont : ContinuousAt levelTau u := (hasDerivAt_levelTau hu).continuousAt
  have hτ_pos : 0 < levelTau u := lt_trans zero_lt_one (levelTau_mem_Ioo hu).1
  have hu_pos : 0 < u := hu.1
  have h2tu_ne : 2 * levelTau u + u ≠ 0 := by positivity
  have h1 := (Real.continuousAt_rpow_const _ (-(1 : ℝ) / 2) (Or.inl hτ_pos.ne')).comp hτ_cont
  have h2 := Real.continuousAt_rpow_const u (-(1 : ℝ) / 2) (Or.inl hu_pos.ne')
  exact (((h1.mul (hτ_cont.sub continuousAt_const)).mul
    ((hτ_cont.add (continuousAt_const.mul continuousAt_id)).div
      ((continuousAt_const.mul hτ_cont).add continuousAt_id) h2tu_ne)).sub
    (h2.mul (continuousAt_const.sub continuousAt_id))).continuousWithinAt

private lemma imkellerNum_eq_folded {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6)) (Ioo 0 1) ∧
      imkellerNum β =
        (∫ u in Ioo (0 : ℝ) 1, foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6)) +
        ∫ v in Ioi (Real.sqrt 3),
          v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * imkellerPotential v) := by
  let g : ℝ → ℝ := fun v ↦ v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * imkellerPotential v)
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_imkellerNum hβ
  have hs3_nn : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsplit1 : imkellerNum β =
      (∫ v in Ioc 0 (Real.sqrt 3), g v) + ∫ v in Ioi (Real.sqrt 3), g v := by
    unfold imkellerNum; change (∫ v in Ioi (0 : ℝ), g v) = _
    rw [← Ioc_union_Ioi_eq_Ioi hs3_nn, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hg_int.mono_set Ioc_subset_Ioi_self)
      (hg_int.mono_set (Ioi_subset_Ioi hs3_nn))]
  have hsplit2 : (∫ v in Ioc 0 (Real.sqrt 3), g v) =
      (∫ v in Ioo (0 : ℝ) 1, g v) + ∫ v in Ioo 1 (Real.sqrt 3), g v := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le_one one_lt_sqrt_three.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int.mono_set Ioc_subset_Ioi_self)
        (hg_int.mono_set fun _ hv ↦ lt_trans zero_lt_one hv.1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  let f' : ℝ → ℝ := fun u ↦ -(levelTau u + 2 * u) / (2 * levelTau u + u)
  have hf_der : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt levelTau (f' u) (Ioo 0 1) u :=
    fun u hu ↦ (hasDerivAt_levelTau hu).hasDerivWithinAt
  have hg_Ioo : IntegrableOn g (levelTau '' Ioo 0 1) := by
    rw [image_levelTau_Ioo]; exact hg_int.mono_set fun _ hv ↦ lt_trans zero_lt_one hv.1
  have hpull_int : IntegrableOn (fun u ↦ |f' u| • g (levelTau u)) (Ioo 0 1) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hf_der
      injOn_levelTau_Ioo g).mp hg_Ioo
  have hjac : (∫ v in Ioo 1 (Real.sqrt 3), g v) =
      ∫ u in Ioo (0 : ℝ) 1, |f' u| • g (levelTau u) := by
    rw [← image_levelTau_Ioo]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf_der injOn_levelTau_Ioo g
  have hg01_int : IntegrableOn g (Ioo 0 1) := hg_int.mono_set Ioo_subset_Ioi_self
  have hcongr_sum : ∀ u ∈ Ioo (0 : ℝ) 1,
      g u + |f' u| • g (levelTau u) = foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hτ_pos : 0 < levelTau u := lt_trans zero_lt_one (levelTau_mem_Ioo hu).1
    have hf'_neg : f' u < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    dsimp only [g, smul_eq_mul]
    rw [abs_of_neg hf'_neg, imkellerPotential_levelTau hu,
      show -β * imkellerPotential u = β * (3 * u - u ^ 3) / 6 by
        rw [imkellerPotential_apply]; ring]
    dsimp only [f', foldKernel]; ring
  exact ⟨(hg01_int.add hpull_int).congr_fun hcongr_sum measurableSet_Ioo, by
    rw [hsplit1, hsplit2, hjac, ← MeasureTheory.integral_add hg01_int hpull_int,
      setIntegral_congr_fun measurableSet_Ioo hcongr_sum]⟩

private lemma imkellerTail_anti {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) :
    (∫ v in Ioi (Real.sqrt 3),
        v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β₂ * imkellerPotential v)) ≤
      ∫ v in Ioi (Real.sqrt 3),
        v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β₁ * imkellerPotential v) := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hle
  refine setIntegral_mono_on
    ((integrableOn_imkellerNum hβ₂).mono_set (Ioi_subset_Ioi (Real.sqrt_nonneg 3)))
    ((integrableOn_imkellerNum hβ₁).mono_set (Ioi_subset_Ioi (Real.sqrt_nonneg 3)))
    measurableSet_Ioi fun v (hv_gt : Real.sqrt 3 < v) ↦ ?_
  have hv1 : 1 < v := lt_trans one_lt_sqrt_three hv_gt
  have hv0 : 0 < v := lt_trans zero_lt_one hv1
  have hv_sq : 3 < v ^ 2 := by
    have h := pow_lt_pow_left₀ hv_gt (Real.sqrt_nonneg 3) two_ne_zero
    rwa [Real.sq_sqrt (by norm_num)] at h
  have hV_pos : 0 < imkellerPotential v := by rw [imkellerPotential_apply]; nlinarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
    (mul_nonneg (Real.rpow_pos_of_pos hv0 _).le (sub_pos.mpr hv1).le)

private lemma strictAntiOn_imkellerNum : StrictAntiOn imkellerNum (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  obtain ⟨hint1, heq1⟩ := imkellerNum_eq_folded hβ₁
  obtain ⟨hint2, heq2⟩ := imkellerNum_eq_folded hβ₂
  rw [heq1, heq2]
  refine add_lt_add_of_lt_of_le ?_ (imkellerTail_anti hβ₁ hlt.le)
  rw [← sub_pos, ← MeasureTheory.integral_sub hint1 hint2]
  let d : ℝ → ℝ := fun u ↦ foldKernel u * Real.exp (β₁ * (3 * u - u ^ 3) / 6) -
    foldKernel u * Real.exp (β₂ * (3 * u - u ^ 3) / 6)
  have hd_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < d u := fun u ⟨hu0, hu1⟩ ↦ by
    have hK := foldKernel_lt_zero ⟨hu0, hu1⟩
    have hu_cub : 0 < (3 * u - u ^ 3) / 6 := by nlinarith [show u ^ 2 < 1 by nlinarith]
    have hexp := Real.exp_lt_exp.mpr (by nlinarith : β₁ * (3 * u - u ^ 3) / 6 <
      β₂ * (3 * u - u ^ 3) / 6)
    dsimp only [d]; nlinarith
  have hd_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using (hd_pos u hu).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hd_nn (hint1.sub hint2),
    inter_eq_self_of_subset_right fun u hu ↦ (hd_pos u hu).ne', Real.volume_Ioo]
  simp

private lemma exists_pos_imkellerNum_pos : ∃ β > 0, 0 < imkellerNum β := by
  obtain ⟨ζ, hζ, hprod⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (tendsto_imkellerPsi_airyGamma0.eventually (Ioi_mem_nhds airyGamma0_pos))).exists
  have hpsi_pos : 0 < imkellerPsi ζ :=
    pos_of_mul_pos_right hprod (Real.rpow_pos_of_pos hζ _).le
  rw [imkellerPsi_eq_num_div_den hζ] at hpsi_pos
  have hβ : 0 < 1 / ζ := one_div_pos.mpr hζ
  exact ⟨1 / ζ, hβ,
    (div_pos_iff_of_pos_right (mul_pos zero_lt_two (imkellerDen_pos hβ))).mp hpsi_pos⟩

private lemma exists_pos_imkellerNum_neg : ∃ β > 0, imkellerNum β < 0 := by
  have hsub_Ioo : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo 0 1 := fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨1 / 2, by norm_num, by norm_num⟩ (continuousOn_foldKernel.mono hsub_Ioo)
  set δ : ℝ := -foldKernel u₀
  have hδ_pos : 0 < δ := neg_pos.mpr (foldKernel_lt_zero (hsub_Ioo hu₀_mem))
  set M₁ : ℝ := ∫ v in Ioi (Real.sqrt 3),
    v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-1 * imkellerPotential v)
  set β : ℝ := max 1 (12 * (2 * (|M₁| + 1) / δ))
  have hβ1 : 1 ≤ β := le_max_left _ _
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  refine ⟨β, hβ0, ?_⟩
  obtain ⟨hint_fold, heq⟩ := imkellerNum_eq_folded hβ0
  rw [heq]
  have htail_le : (∫ v in Ioi (Real.sqrt 3),
      v ^ (-(1 : ℝ) / 2) * (v - 1) * Real.exp (-β * imkellerPotential v)) ≤ M₁ :=
    imkellerTail_anti zero_lt_one hβ1
  have hneg_int :
      IntegrableOn (fun u ↦ -foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6)) (Ioo 0 1) := by
    simpa [neg_mul] using hint_fold.neg
  have hmono_set :
      (∫ u in Icc (1 / 4 : ℝ) (3 / 4), -foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6)) ≤
        ∫ u in Ioo (0 : ℝ) 1, -foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6) := by
    refine setIntegral_mono_set hneg_int ?_ (Eventually.of_forall hsub_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (neg_nonneg.mpr (foldKernel_lt_zero hu).le) (Real.exp_pos _).le
  have hmono_on : (∫ _ in Icc (1 / 4 : ℝ) (3 / 4), δ * Real.exp (β / 12)) ≤
      ∫ u in Icc (1 / 4 : ℝ) (3 / 4), -foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hneg_int.mono_set hsub_Ioo) measurableSet_Icc fun u hu ↦ ?_
    have hK_ge : δ ≤ -foldKernel u := neg_le_neg (hu₀_max hu)
    rcases hu with ⟨hu_lo, hu_hi⟩
    have hcub_ge : 1 / 12 ≤ (3 * u - u ^ 3) / 6 := by
      have : u ^ 2 ≤ 9 / 16 := by nlinarith
      have : 3 * u - u ^ 3 = u * (3 - u ^ 2) := by ring
      nlinarith
    exact mul_le_mul hK_ge (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by linarith)
  have hval : (∫ _ in Icc (1 / 4 : ℝ) (3 / 4), δ * Real.exp (β / 12)) =
      (1 / 2) * (δ * Real.exp (β / 12)) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
  have hneg_eq : (∫ u in Ioo (0 : ℝ) 1, -foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6)) =
      -∫ u in Ioo (0 : ℝ) 1, foldKernel u * Real.exp (β * (3 * u - u ^ 3) / 6) := by
    simp_rw [neg_mul, integral_neg]
  have hexp_gt : 2 * (|M₁| + 1) / δ < Real.exp (β / 12) := by
    have hm : 12 * (2 * (|M₁| + 1) / δ) ≤ β := le_max_right _ _
    linarith [Real.add_one_le_exp (β / 12)]
  linarith [(div_lt_iff₀ hδ_pos).mp hexp_gt, le_abs_self M₁]

private lemma imkellerPsi_eq_zero_iff_num {ζ : ℝ} (hζ : 0 < ζ) :
    imkellerPsi ζ = 0 ↔ imkellerNum (1 / ζ) = 0 := by
  rw [imkellerPsi_eq_num_div_den hζ]
  exact div_eq_zero_iff.trans <|
    or_iff_left (mul_pos zero_lt_two (imkellerDen_pos (one_div_pos.mpr hζ))).ne'

private lemma imkellerPsi_lt_zero_iff_num {ζ : ℝ} (hζ : 0 < ζ) :
    imkellerPsi ζ < 0 ↔ imkellerNum (1 / ζ) < 0 := by
  have hden := mul_pos zero_lt_two (imkellerDen_pos (one_div_pos.mpr hζ))
  rw [imkellerPsi_eq_num_div_den hζ]
  exact div_neg_iff.trans <|
    (or_iff_right (fun ⟨_, hd⟩ ↦ by linarith)).trans (and_iff_left hden)

private lemma imkellerPsi_pos_iff_num {ζ : ℝ} (hζ : 0 < ζ) :
    0 < imkellerPsi ζ ↔ 0 < imkellerNum (1 / ζ) := by
  rw [imkellerPsi_eq_num_div_den hζ]
  exact div_pos_iff_of_pos_right (mul_pos zero_lt_two (imkellerDen_pos (one_div_pos.mpr hζ)))

/-- Existence and uniqueness of the positive zero of `imkellerPsi`. -/
theorem existsUnique_pos_imkellerPsi_eq_zero : ∃! ζ : ℝ, 0 < ζ ∧ imkellerPsi ζ = 0 := by
  obtain ⟨β₁, hβ₁_pos, hβ₁_num⟩ := exists_pos_imkellerNum_pos
  obtain ⟨β₂, hβ₂_pos, hβ₂_num⟩ := exists_pos_imkellerNum_neg
  have hlt : β₁ < β₂ := by
    by_contra hle
    linarith [strictAntiOn_imkellerNum.antitoneOn hβ₂_pos hβ₁_pos (not_lt.mp hle)]
  rcases intermediate_value_Icc' hlt.le
      (continuousOn_imkellerNum.mono fun _ hx ↦ lt_of_lt_of_le hβ₁_pos hx.1)
      ⟨hβ₂_num.le, hβ₁_num.le⟩ with ⟨β₀, ⟨hβ₀_lo, _⟩, hβ₀_zero⟩
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le hβ₁_pos hβ₀_lo
  refine ⟨1 / β₀, ⟨one_div_pos.mpr hβ₀_pos, ?_⟩, fun ζ ⟨hζ_pos, hζ_zero⟩ ↦ ?_⟩
  · rwa [imkellerPsi_eq_zero_iff_num (one_div_pos.mpr hβ₀_pos), one_div_one_div]
  · rw [imkellerPsi_eq_zero_iff_num hζ_pos] at hζ_zero
    have hinv_eq : 1 / ζ = β₀ := by
      rcases lt_trichotomy (1 / ζ) β₀ with h1 | h2 | h3
      · linarith [strictAntiOn_imkellerNum (one_div_pos.mpr hζ_pos) hβ₀_pos h1]
      · exact h2
      · linarith [strictAntiOn_imkellerNum hβ₀_pos (one_div_pos.mpr hζ_pos) h3]
    rw [← hinv_eq, one_div_one_div]

/-- The critical Chemnitz–Engel threshold $c_* > 0$, defined as the unique positive root of the
Imkeller–Lederer function `imkellerPsi`. -/
def chemnitzEngelCrit : ℝ := existsUnique_pos_imkellerPsi_eq_zero.choose

lemma chemnitzEngelCrit_def :
    chemnitzEngelCrit = existsUnique_pos_imkellerPsi_eq_zero.choose := rfl

/-- Strict positivity of the critical Chemnitz–Engel threshold $c_* > 0$. -/
theorem chemnitzEngelCrit_pos : 0 < chemnitzEngelCrit :=
  existsUnique_pos_imkellerPsi_eq_zero.choose_spec.1.1

/-- The Imkeller–Lederer function vanishes at `chemnitzEngelCrit`. -/
@[simp, grind =]
theorem imkellerPsi_chemnitzEngelCrit : imkellerPsi chemnitzEngelCrit = 0 :=
  existsUnique_pos_imkellerPsi_eq_zero.choose_spec.1.2

/-- For $\zeta > 0$, `imkellerPsi ζ = 0` holds if and only if $\zeta = c_*$. -/
theorem imkellerPsi_eq_zero_iff_of_pos {ζ : ℝ} (hζ : 0 < ζ) :
    imkellerPsi ζ = 0 ↔ ζ = chemnitzEngelCrit :=
  ⟨fun h ↦ existsUnique_pos_imkellerPsi_eq_zero.choose_spec.2 ζ ⟨hζ, h⟩,
    fun h ↦ h ▸ imkellerPsi_chemnitzEngelCrit⟩

/-- Exact negativity characterization of `imkellerPsi` on all of $\mathbb{R}$:
$\Psi(\zeta) < 0 \iff 0 < \zeta < c_*$. -/
theorem imkellerPsi_lt_zero_iff {ζ : ℝ} :
    imkellerPsi ζ < 0 ↔ 0 < ζ ∧ ζ < chemnitzEngelCrit := by
  rcases le_or_gt ζ 0 with hle | hpos
  · rw [imkellerPsi_of_nonpos hle]
    exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun ⟨h, _⟩ ↦ False.elim (not_lt_of_ge hle h)⟩
  · have hc := chemnitzEngelCrit_pos
    have hc_num : imkellerNum (1 / chemnitzEngelCrit) = 0 :=
      (imkellerPsi_eq_zero_iff_num hc).mp imkellerPsi_chemnitzEngelCrit
    rw [imkellerPsi_lt_zero_iff_num hpos, and_iff_right hpos]
    refine ⟨fun hneg ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge
      linarith [strictAntiOn_imkellerNum.antitoneOn (one_div_pos.mpr hpos) (one_div_pos.mpr hc)
        (one_div_le_one_div_of_le hc (not_lt.mp hge))]
    · linarith [strictAntiOn_imkellerNum (one_div_pos.mpr hc) (one_div_pos.mpr hpos)
        (one_div_lt_one_div_of_lt hpos hlt)]

/-- Exact positivity characterization of `imkellerPsi` on all of $\mathbb{R}$:
$0 < \Psi(\zeta) \iff c_* < \zeta$. -/
theorem imkellerPsi_pos_iff {ζ : ℝ} :
    0 < imkellerPsi ζ ↔ chemnitzEngelCrit < ζ := by
  have hc := chemnitzEngelCrit_pos
  rcases le_or_gt ζ 0 with hle | hpos
  · rw [imkellerPsi_of_nonpos hle]
    exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ False.elim (by linarith)⟩
  · have hc_num : imkellerNum (1 / chemnitzEngelCrit) = 0 :=
      (imkellerPsi_eq_zero_iff_num hc).mp imkellerPsi_chemnitzEngelCrit
    rw [imkellerPsi_pos_iff_num hpos]
    refine ⟨fun hnum_pos ↦ ?_, fun hgt ↦ ?_⟩
    · by_contra hle_c
      linarith [strictAntiOn_imkellerNum.antitoneOn (one_div_pos.mpr hc) (one_div_pos.mpr hpos)
        (one_div_le_one_div_of_le hpos (not_lt.mp hle_c))]
    · linarith [strictAntiOn_imkellerNum (one_div_pos.mpr hpos) (one_div_pos.mpr hc)
        (one_div_lt_one_div_of_lt hc hgt)]

/-- Nonpositivity characterization $\Psi(\zeta) \le 0 \iff \zeta \le c_*$ on all of $\mathbb{R}$. -/
theorem imkellerPsi_nonpos_iff {ζ : ℝ} :
    imkellerPsi ζ ≤ 0 ↔ ζ ≤ chemnitzEngelCrit := by
  rw [← not_lt, imkellerPsi_pos_iff, not_lt]

/-- On the open interval $(0, c_*)$, the Imkeller–Lederer function is strictly negative. -/
theorem imkellerPsi_lt_zero_of_mem_Ioo {ζ : ℝ} (hζ : ζ ∈ Set.Ioo 0 chemnitzEngelCrit) :
    imkellerPsi ζ < 0 :=
  imkellerPsi_lt_zero_iff.mpr hζ

/-- For $\zeta > c_*$, the Imkeller–Lederer function is strictly positive. -/
theorem imkellerPsi_pos_of_gt {ζ : ℝ} (hζ : chemnitzEngelCrit < ζ) :
    0 < imkellerPsi ζ :=
  imkellerPsi_pos_iff.mpr hζ

end Papers.arxiv_2312_03962
