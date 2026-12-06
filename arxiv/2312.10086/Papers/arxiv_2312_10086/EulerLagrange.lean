module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssine Zine, El Mehdi Lotfi, Delfim F. M.
   Torres, Noura Yousfi, "A Necessary Optimality Condition for Extended Weighted Generalized
   Fractional Optimal Control Problems", arXiv:2312.10086, https://arxiv.org/abs/2312.10086,
   DOI: https://doi.org/10.1016/j.rico.2023.100356. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.WeightedGeneralized
public import Papers.arxiv_2312_10086.PontryaginMaximumPrinciple

/-!
# Fractional Euler–Lagrange Equation (Section 4 of `arXiv:2312.10086v1`)

This module formalizes Section 4 (lines 451–530) of:

* H. Zine, E. M. Lotfi, D. F. M. Torres, and N. Yousfi,
  *A Necessary Optimality Condition for Extended Weighted Generalized Fractional Optimal
  Control Problems*, Results in Control and Optimization 14 (2024), Art. 100356
  (`arXiv:2312.10086v1`, `CC BY 4.0`).

Specifically, we define the weighted generalized fractional calculus of variations problem
(Eqs. (23)–(24)), prove the weighted generalized fractional Euler–Lagrange
equation (Theorem 3) by reduction to Theorem 2 with
$f(t, x, u) = u$, deduce the Caputo–Fabrizio, Atangana–Baleanu, and weighted Atangana–Baleanu
Euler–Lagrange corollaries of Remark 3, and provide both a non-trivial variational minimizer
witness and an explicit counterexample to the printed $\partial L/\partial x$ typographical
slip in Eq. (25) (where Eq. (27) at line 499 correctly uses $\partial L/\partial u$).
-/

public section

namespace Papers.arxiv_2312_10086

open MeasureTheory Set Filter Topology
open scoped Interval

/-! ### Variational Problem and Euler–Lagrange Equation (Eqs. (23)–(25)) -/

section VariationalProblem

/-- The weighted generalized fractional calculus of variations objective functional
Eq. (23) (line 461):
$$J[x] = \int_a^b L\bigl(t, x(t), {^{R}D^{\alpha,\beta}_{a,w}} x(t)\bigr)\,dt.$$ -/
@[expose] noncomputable def fracVarFunctional (L : ℝ × ℝ × ℝ → ℝ) (B : ℝ → ℝ) (α β a b : ℝ)
    (w x : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, L (t, x t, leftWeightedGenFracDeriv B α β a b w x t)

theorem fracVarFunctional_def (L : ℝ × ℝ × ℝ → ℝ) (B : ℝ → ℝ) (α β a b : ℝ) (w x : ℝ → ℝ) :
    fracVarFunctional L B α β a b w x =
      ∫ t in a..b, L (t, x t, leftWeightedGenFracDeriv B α β a b w x t) := rfl

/-- Admissibility for the fixed-endpoint variational problem Eqs. (23)–(24)
(lines 461–468): $x \in H^1(a, b)$ (`MemIntervalH1 a b x`) satisfying $x(a) = x_a$ and
$x(b) = x_b$. -/
@[expose] def IsFracVarAdmissible (a b x_a x_b : ℝ) (x : ℝ → ℝ) : Prop :=
  MemIntervalH1 a b x ∧ x a = x_a ∧ x b = x_b

theorem isFracVarAdmissible_iff (a b x_a x_b : ℝ) (x : ℝ → ℝ) :
    IsFracVarAdmissible a b x_a x_b x ↔ MemIntervalH1 a b x ∧ x a = x_a ∧ x b = x_b := Iff.rfl

/-- Global minimizer of the weighted generalized fractional calculus of variations problem
Eqs. (23)–(24) over all $H^1(a, b)$ trajectories matching the boundary
values $x(a) = x_a$ and $x(b) = x_b$. -/
@[expose] def IsFracVarMinimizer (L : ℝ × ℝ × ℝ → ℝ) (B : ℝ → ℝ) (α β a b x_a x_b : ℝ)
    (w x : ℝ → ℝ) : Prop :=
  IsFracVarAdmissible a b x_a x_b x ∧
    ∀ x' : ℝ → ℝ, IsFracVarAdmissible a b x_a x_b x' →
      fracVarFunctional L B α β a b w x ≤ fracVarFunctional L B α β a b w x'

/-- The weighted generalized fractional Euler–Lagrange equation (Eq. (25),
repaired to match proof Eq. (27), line 499):
$$\frac{\partial L}{\partial x}(t, x(t), {^{R}_{a,w}D^{\alpha,\beta}} x(t)) +
  w(t)^2\,{^{R}D_{b,w}^{\alpha,\beta}}
  \left(\frac{\frac{\partial L}{\partial u}(\cdot, x(\cdot),
    {^{R}_{a,w}D^{\alpha,\beta}} x(\cdot))}{w(\cdot)^2}\right)(t) = 0
  \qquad (t \in [a, b]).$$

Note: Eq. (25) (lines 478 and 518) of `arXiv:2312.10086v1` has a
typographical slip writing $\partial L/\partial x$ in place of $\partial L/\partial u$ inside
the second numerator, whereas Eq. (27) (line 499) in the paper's own proof
explicitly evaluates $\partial L/\partial u$ there. -/
@[expose] def SatisfiesWeightedGenFracEulerLagrange (L : ℝ × ℝ × ℝ → ℝ) (B : ℝ → ℝ) (α β a b : ℝ)
    (w x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    let u_x := leftWeightedGenFracDeriv B α β a b w x
    partialX L t (x t) (u_x t) +
      w t ^ 2 * rightWeightedGenFracDeriv B α β a b w
        (fun s ↦ partialU L s (x s) (u_x s) / w s ^ 2) t = 0

end VariationalProblem

/-! ### Theorem 3 and Remark 3 Corollaries -/

section EulerLagrangeTheorem

private lemma rightWeightedGenFracDeriv_congr_Icc (B : ℝ → ℝ) (α β : ℝ) {a b x : ℝ}
    (hx : x ∈ Icc a b) (w f₁ f₂ : ℝ → ℝ)
    (hf : ∀ s ∈ Icc a b, f₁ s = f₂ s) :
    rightWeightedGenFracDeriv B α β a b w f₁ x =
      rightWeightedGenFracDeriv B α β a b w f₂ x := by
  rw [rightWeightedGenFracDeriv_def, rightWeightedGenFracDeriv_def]
  congr 1
  refine derivWithin_congr (fun y hy ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hy.2] at hs
    rw [hf s ⟨hy.1.trans hs.1, hs.2⟩]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.2] at hs
    rw [hf s ⟨hx.1.trans hs.1, hs.2⟩]

/-- **Weighted generalized fractional Euler–Lagrange equation (Theorem 3,
lines 470–521)**: if $0 \le \alpha < 1$, $\beta > 0$, $B(\alpha) \ne 0$, $w \in C^1([a, b])$ is
strictly positive, $L \in C^1([a, b] \times \mathbb{R} \times \mathbb{R})$ (strengthening
differentiability at lines 454–456), and $x$ is a minimizer of Eqs. (23)–(24), then
$x$ satisfies the weighted generalized fractional Euler–Lagrange equation
`SatisfiesWeightedGenFracEulerLagrange`.

Proof follows lines 483–521: setting $u(t) := {^{R}_{a,w}D^{\alpha,\beta}} x(t)$ and
$f(t, x, u) = u$ on $U = \mathbb{R}$, we have $\partial f/\partial u \equiv 1 \ne 0$, so Theorem 2
(`necessary_optimality_ewgfocp`) yields a continuous costate $\lambda$ with
$\partial L/\partial u = -\lambda$ and
$w(t)^2\,{^{R}D_{b,w}^{\alpha,\beta}}(\lambda / w^2)(t) = \partial L/\partial x$. -/
theorem weightedGenFrac_eulerLagrange {L : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ} {α β a b x_a x_b : ℝ}
    {w x : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hmin : IsFracVarMinimizer L B α β a b x_a x_b w x) :
    SatisfiesWeightedGenFracEulerLagrange L B α β a b w x := by
  obtain ⟨⟨hx_H1, hxa, hxb⟩, hopt⟩ := hmin
  have hw0 : ∀ t ∈ Icc a b, w t ≠ 0 := fun t ht ↦ (hwpos t ht).ne'
  let f : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.2
  have hf_cd : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  let u : ℝ → ℝ := leftWeightedGenFracDeriv B α β a b w x
  have hu_cont : ContinuousOn u (Icc a b) :=
    continuousOn_leftWeightedGenFracDeriv hab hβ hw.continuousOn hw0 hx_H1.continuousOn
  have hreg : ∀ t ∈ Icc a b, partialU f t (x t) (u t) ≠ 0 := by
    intro t _
    have hd : HasDerivAt (fun v : ℝ ↦ f (t, x t, v)) 1 (u t) := hasDerivAt_id' (u t)
    have h1 : partialU f t (x t) (u t) = 1 := hd.deriv
    rw [h1]; exact one_ne_zero
  have hocp_min : IsEWGFOCPMinimizer L B α β a b w f univ x_a x_b x u := by
    refine ⟨⟨⟨hu_cont, fun _ _ ↦ mem_univ _⟩, hx_H1, fun _ _ ↦ rfl, hxa, hxb⟩, ?_⟩
    intro x' u' ⟨_, hx'_H1, hdyn', hx'a, hx'b⟩
    have heq_obj : ewgfocpObjective L a b x' u' = fracVarFunctional L B α β a b w x' := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab.le] at ht
      dsimp only [f] at hdyn'
      rw [hdyn' t ht]
    rw [heq_obj]
    exact hopt x' ⟨hx'_H1, hx'a, hx'b⟩
  obtain ⟨lam, _, hHS, hSC⟩ := necessary_optimality_ewgfocp hab hα hβ hB hw hwpos isOpen_univ
    hL hf_cd hocp_min hreg
  have hlam_eq : ∀ s ∈ Icc a b, partialU L s (x s) (u s) / w s ^ 2 = -(lam s / w s ^ 2) := by
    intro s hs
    have hsc_s := hSC s hs
    rw [hamiltonianPartialU_eq_of_contDiffOn hL hf_cd hs] at hsc_s
    have hdfu : partialU f s (x s) (u s) = 1 := (hasDerivAt_id' (u s)).deriv
    rw [hdfu, mul_one] at hsc_s
    have hpu : partialU L s (x s) (u s) = -lam s := by linarith
    rw [hpu, neg_div]
  intro t ht
  dsimp only
  have hcongr := rightWeightedGenFracDeriv_congr_Icc B α β ht w
    (fun s ↦ partialU L s (x s) (u s) / w s ^ 2) (fun s ↦ -(lam s / w s ^ 2)) hlam_eq
  rw [hcongr]
  change partialX L t (x t) (u t) +
    w t ^ 2 * rightWeightedGenFracDeriv B α β a b w (-(fun s ↦ lam s / w s ^ 2)) t = 0
  rw [rightWeightedGenFracDeriv_neg]
  have hhs_t := (hHS t ht).2
  rw [hamiltonianPartialX_eq_of_contDiffOn hL hf_cd ht] at hhs_t
  have hdfx : partialX f t (x t) (u t) = 0 := (hasDerivAt_const (x t) (u t)).deriv
  rw [hdfx, mul_zero, add_zero] at hhs_t
  linarith

/-- **Caputo–Fabrizio fractional Euler–Lagrange equation (Remark 3, case 1, lines 523–529)**:
for $w \equiv 1$ and $\beta = 1$, a variational minimizer $x$ satisfies
$$\frac{\partial L}{\partial x}(t, x(t), {^{R}_{a,1}D^{\alpha,1}} x(t)) +
  {^{R}D_{b,1}^{\alpha,1}}\!\left(s \mapsto
    \frac{\partial L}{\partial u}(s, x(s), {^{R}_{a,1}D^{\alpha,1}} x(s))\right)(t) = 0.$$ -/
theorem caputoFabrizio_eulerLagrange {L : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ} {α a b x_a x_b : ℝ}
    {x : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hB : B α ≠ 0)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hmin : IsFracVarMinimizer L B α 1 a b x_a x_b (fun _ ↦ 1) x) :
    ∀ t ∈ Icc a b,
      let u_x := leftWeightedGenFracDeriv B α 1 a b (fun _ ↦ 1) x
      partialX L t (x t) (u_x t) +
        rightWeightedGenFracDeriv B α 1 a b (fun _ ↦ 1)
          (fun s ↦ partialU L s (x s) (u_x s)) t = 0 := by
  have hEL := weightedGenFrac_eulerLagrange hab hα zero_lt_one hB contDiffOn_const
    (fun _ _ ↦ zero_lt_one) hL hmin
  intro t ht
  simpa using hEL t ht

/-- **Atangana–Baleanu fractional Euler–Lagrange equation (Remark 3, case 2, lines 523–529)**:
for $w \equiv 1$ and $\beta = \alpha \in (0, 1)$, a variational minimizer $x$ satisfies
$$\frac{\partial L}{\partial x}(t, x(t), {^{R}_{a,1}D^{\alpha,\alpha}} x(t)) +
  {^{R}D_{b,1}^{\alpha,\alpha}}\!\left(s \mapsto
    \frac{\partial L}{\partial u}(s, x(s), {^{R}_{a,1}D^{\alpha,\alpha}} x(s))\right)(t) = 0.$$ -/
theorem atanganaBaleanu_eulerLagrange {L : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ} {α a b x_a x_b : ℝ}
    {x : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Ioo 0 1) (hB : B α ≠ 0)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hmin : IsFracVarMinimizer L B α α a b x_a x_b (fun _ ↦ 1) x) :
    ∀ t ∈ Icc a b,
      let u_x := leftWeightedGenFracDeriv B α α a b (fun _ ↦ 1) x
      partialX L t (x t) (u_x t) +
        rightWeightedGenFracDeriv B α α a b (fun _ ↦ 1)
          (fun s ↦ partialU L s (x s) (u_x s)) t = 0 := by
  have hEL := weightedGenFrac_eulerLagrange hab ⟨hα.1.le, hα.2⟩ hα.1 hB contDiffOn_const
    (fun _ _ ↦ zero_lt_one) hL hmin
  intro t ht
  simpa using hEL t ht

/-- **Weighted Atangana–Baleanu fractional Euler–Lagrange equation (Remark 3, case 3,
lines 523–529)**: for general strictly positive $w \in C^1([a, b])$ and $\beta = \alpha \in (0, 1)$,
a variational minimizer $x$ satisfies `SatisfiesWeightedGenFracEulerLagrange L B α α a b w x`. -/
theorem weightedAtanganaBaleanu_eulerLagrange {L : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ}
    {α a b x_a x_b : ℝ} {w x : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Ioo 0 1) (hB : B α ≠ 0)
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hmin : IsFracVarMinimizer L B α α a b x_a x_b w x) :
    SatisfiesWeightedGenFracEulerLagrange L B α α a b w x :=
  weightedGenFrac_eulerLagrange hab ⟨hα.1.le, hα.2⟩ hα.1 hB hw hwpos hL hmin

end EulerLagrangeTheorem

/-! ### Non-Vacuity Witness and Counterexample to the Printed Typo in Eq. (25) -/

section Witnesses

/-- **Non-vacuity witness for Theorem 3**: on $[0, 1]$ with $B \equiv 1$,
$\alpha = 1/2$, $\beta = 1$, non-constant weight $w(t) = t + 1$, and
$L(t, x, u) = \frac{1}{2}(u - 1)^2$, the trajectory $x_0 = I_{0,w}^{1/2,1}(1)$ is an admissible
global minimizer of `fracVarFunctional` (and hence satisfies `SatisfiesWeightedGenFracEulerLagrange`
by `weightedGenFrac_eulerLagrange`). -/
theorem fracVar_minimizer_witness :
    let w : ℝ → ℝ := fun t ↦ t + 1
    let L : ℝ × ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.2.2 - 1) ^ 2
    let x₀ : ℝ → ℝ := leftWeightedGenFracIntegral (fun _ ↦ 1) (1 / 2) 1 0 w (fun _ ↦ 1)
    IsFracVarMinimizer L (fun _ ↦ 1) (1 / 2) 1 0 1 (x₀ 0) (x₀ 1) w x₀ := by
  intro w L x₀
  have hw_cd : ContDiffOn ℝ 1 w (Icc 0 1) := (contDiff_id.add contDiff_const).contDiffOn
  have hw_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t := fun t ht ↦ by dsimp [w]; linarith [ht.1]
  have hw_ne : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0 := fun t ht ↦ (hw_pos t ht).ne'
  let xPoly : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * (w t)⁻¹ * ((t + 1) ^ 2 / 2 - 1 / 2)
  have hx₀_eq : ∀ t ∈ Icc (0 : ℝ) 1, x₀ t = xPoly t := by
    intro t ht
    dsimp [x₀, xPoly]
    rw [leftWeightedGenFracIntegral_def, leftWeightedRLIntegral_def]
    have hphi : genFracPhi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPhi_def]; norm_num
    have hpsi : genFracPsi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPsi_def]; norm_num
    rw [hphi, hpsi, Real.Gamma_one, inv_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
    simp only [sub_self, Real.rpow_zero, one_mul, mul_one]
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ (r + 1) ^ 2 / 2) (w s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ 2) (2 * (s + 1) ^ 1 * 1) s :=
        ((hasDerivAt_id' s).add_const 1).pow 2
      simpa [w] using h1.div_const 2
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    norm_num at hres
    rw [hres]; ring
  have hx₀_H1 : MemIntervalH1 0 1 x₀ := by
    have hcd : ContDiffOn ℝ 1 xPoly (Icc 0 1) := by
      have hinv : ContDiffOn ℝ 1 (fun t ↦ (w t)⁻¹) (Icc 0 1) :=
        fun t ht ↦ (hw_cd t ht).inv (hw_ne t ht)
      have hp2 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t + 1) ^ 2 / 2 - 1 / 2) (Icc 0 1) :=
        ((((contDiff_id.add contDiff_const).pow 2).div_const 2).sub contDiff_const).contDiffOn
      exact contDiffOn_const.add ((contDiffOn_const.mul hinv).mul hp2)
    have hpoly_H1 := memIntervalH1_of_contDiffOn hcd
    rw [memIntervalH1_iff_w1p zero_lt_one] at hpoly_H1 ⊢
    refine ⟨hpoly_H1.1.congr hx₀_eq, ?_⟩
    obtain ⟨u, hu⟩ := hpoly_H1.2
    exact ⟨u, fun t ↦ (hu t).trans (hx₀_eq t.1 t.2).symm⟩
  refine ⟨⟨hx₀_H1, rfl, rfl⟩, fun x' _ ↦ ?_⟩
  have h0 : fracVarFunctional L (fun _ ↦ 1) (1 / 2) 1 0 1 w x₀ = 0 := by
    rw [fracVarFunctional_def, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    dsimp [L, x₀]
    rw [leftWeightedGenFracDeriv_leftWeightedGenFracIntegral zero_lt_one ⟨by norm_num, by norm_num⟩
      zero_lt_one one_ne_zero hw_cd.continuousOn hw_ne continuousOn_const (Ioc_subset_Icc_self ht)]
    ring
  rw [h0]
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
  dsimp [L]; positivity

/-- **Counterexample to the printed $\partial L/\partial x$ typographical slip in
Eq. (25) (lines 478 & 518)**: on $[0, 1]$ with $B \equiv 1$, $\alpha = 1/2$,
$\beta = 1$, $w \equiv 1$, $x_0(t) = (1 + t)/2$, and
$$L(t, x, u) = \frac{1}{2}(u - 1)^2 + \left(x - \frac{1 + t}{2}\right) -
  \left(1 - \frac{t}{2}\right)(u - 1),$$
$x_0$ is an exact global minimizer of `fracVarFunctional` and satisfies the repaired
Euler–Lagrange equation (`SatisfiesWeightedGenFracEulerLagrange`, using $\partial L/\partial u$
as in proof Eq. (27)), yet at $t = 1$ the printed formula with
$\partial L/\partial x$ in the second numerator evaluates to $3 \ne 0$. -/
theorem counterexample_printed_eulerLagrange_typo :
    let x₀ : ℝ → ℝ := fun t ↦ (1 + t) / 2
    let L : ℝ × ℝ × ℝ → ℝ := fun p ↦
      (1 / 2 : ℝ) * (p.2.2 - 1) ^ 2 + (p.2.1 - (1 + p.1) / 2) - (1 - p.1 / 2) * (p.2.2 - 1)
    IsFracVarMinimizer L (fun _ ↦ 1) (1 / 2) 1 0 1 (1 / 2) 1 (fun _ ↦ 1) x₀ ∧
      SatisfiesWeightedGenFracEulerLagrange L (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x₀ ∧
      (let u_x := leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x₀
       partialX L 1 (x₀ 1) (u_x 1) +
         (1 : ℝ) ^ 2 * rightWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1)
           (fun s ↦ partialX L s (x₀ s) (u_x s) / (1 : ℝ) ^ 2) 1 ≠ 0) := by
  intro x₀ L
  have hphi : genFracPhi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPhi_def]; norm_num
  have hpsi : genFracPsi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPsi_def]; norm_num
  have hx₀_eq_I : ∀ t ∈ Icc (0 : ℝ) 1,
      x₀ t = leftWeightedGenFracIntegral (fun _ ↦ 1) (1 / 2) 1 0 (fun _ ↦ 1) (fun _ ↦ 1) t := by
    intro t ht
    rw [leftWeightedGenFracIntegral_caputoFabrizio, hphi, hpsi,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp [x₀]; ring
  have hu₀ : ∀ t ∈ Icc (0 : ℝ) 1,
      leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x₀ t = 1 := by
    intro t ht
    have hcongr : leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x₀ t =
        leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1)
          (leftWeightedGenFracIntegral (fun _ ↦ 1) (1 / 2) 1 0 (fun _ ↦ 1) (fun _ ↦ 1)) t := by
      rw [leftWeightedGenFracDeriv_def, leftWeightedGenFracDeriv_def]
      congr 1
      refine derivWithin_congr (fun y hy ↦ ?_) ?_
      · refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hy.1] at hs
        rw [hx₀_eq_I s ⟨hs.1, hs.2.trans hy.2⟩]
      · refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        rw [hx₀_eq_I s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hcongr]
    exact leftWeightedGenFracDeriv_leftWeightedGenFracIntegral zero_lt_one
      ⟨by norm_num, by norm_num⟩ zero_lt_one one_ne_zero continuousOn_const
      (fun _ _ ↦ one_ne_zero) continuousOn_const ht
  have hx₀_H1 : MemIntervalH1 0 1 x₀ :=
    memIntervalH1_of_contDiff (((contDiff_const.add contDiff_id).div_const 2))
  have hmin : IsFracVarMinimizer L (fun _ ↦ 1) (1 / 2) 1 0 1 (1 / 2) 1 (fun _ ↦ 1) x₀ := by
    refine ⟨⟨hx₀_H1, by dsimp [x₀]; norm_num, by dsimp [x₀]; norm_num⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨hx'_H1, _, _⟩ := hx'
    have h0 : fracVarFunctional L (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x₀ = 0 := by
      rw [fracVarFunctional_def, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [hu₀ t (Ioc_subset_Icc_self ht)]; dsimp [L, x₀]; ring
    rw [h0]
    let u' : ℝ → ℝ := leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x'
    let v : ℝ → ℝ := fun t ↦ u' t - 1
    have hu'_cont : ContinuousOn u' (Icc 0 1) :=
      continuousOn_leftWeightedGenFracDeriv zero_lt_one zero_lt_one continuousOn_const
        (fun _ _ ↦ one_ne_zero) hx'_H1.continuousOn
    have hv_cont : ContinuousOn v (Icc 0 1) := hu'_cont.sub continuousOn_const
    have hv_uIcc : ContinuousOn v (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    have hx'_repr : ∀ t ∈ Icc (0 : ℝ) 1, x' t - x₀ t = (1 / 2 : ℝ) * v t +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, v s := by
      intro t ht
      have hinv := leftWeightedGenFracIntegral_leftWeightedGenFracDeriv (B := fun _ ↦ 1)
        (α := 1 / 2) zero_lt_one ⟨by norm_num, by norm_num⟩ zero_lt_one one_ne_zero
        continuousOn_const (fun _ _ ↦ one_ne_zero) hx'_H1.continuousOn ht
      change leftWeightedGenFracIntegral (fun _ ↦ 1) (1 / 2) 1 0 (fun _ ↦ 1) u' t = x' t at hinv
      rw [← hinv, hx₀_eq_I t ht, leftWeightedGenFracIntegral_caputoFabrizio,
        leftWeightedGenFracIntegral_caputoFabrizio, hphi, hpsi,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.1]
      have hsub_int : (∫ s in (0 : ℝ)..t, u' s) - (∫ s in (0 : ℝ)..t, (1 : ℝ)) =
          ∫ s in (0 : ℝ)..t, v s := by
        rw [← intervalIntegral.integral_sub
          ((hu'_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
          (intervalIntegrable_const)]
      dsimp [v]; linarith
    have hibp_v : ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, v s) =
        ∫ t in (0 : ℝ)..1, (1 - t) * v t := by
      let vext : ℝ → ℝ := fun t ↦ v (max 0 (min 1 t))
      have hvext_cont : Continuous vext :=
        hv_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hvext_eq : ∀ t ∈ Icc (0 : ℝ) 1, vext t = v t := fun t ht ↦ by
        dsimp [vext]; simp [min_eq_right ht.2, max_eq_right ht.1]
      let Fext : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, vext s
      let G : ℝ → ℝ := fun t ↦ t - 1
      have hFext : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Fext (vext t) t := fun t _ ↦
        intervalIntegral.integral_hasDerivAt_right (hvext_cont.intervalIntegrable 0 t)
          (hvext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hvext_cont.continuousAt
      have hG : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G 1 t := fun t _ ↦
        (hasDerivAt_id' t).sub_const 1
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hFext hG
        (hvext_cont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      have hFext0 : Fext 0 = 0 := intervalIntegral.integral_same
      have hG1 : G 1 = 0 := by simp [G]
      rw [hFext0, hG1, mul_zero, zero_mul, sub_self] at hibp
      have h1 : ∫ t in (0 : ℝ)..1, Fext t * 1 = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, v s := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [mul_one]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        exact hvext_eq s ⟨hs.1, hs.2.trans ht.2⟩
      have h2 : ∫ t in (0 : ℝ)..1, vext t * G t = -∫ t in (0 : ℝ)..1, (1 - t) * v t := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [hvext_eq t ht]; dsimp [G]; ring
      rw [h1, h2] at hibp
      linarith
    have h1_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * v t ^ 2) volume 0 1 :=
      ((hv_uIcc.pow 2).const_mul _).intervalIntegrable
    have h2_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * v t) volume 0 1 :=
      (hv_uIcc.const_mul _).intervalIntegrable
    have h3_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, v s) volume 0 1 := by
      let vext : ℝ → ℝ := fun t ↦ v (max 0 (min 1 t))
      have hvext_cont : Continuous vext :=
        hv_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hFcont : Continuous (fun t ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, vext s) :=
        continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ hvext_cont.intervalIntegrable a b) 0)
      refine hFcont.intervalIntegrable 0 1 |>.congr fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht'.1] at hs
      dsimp [vext]; simp [min_eq_right (hs.2.trans ht'.2), max_eq_right hs.1]
    have h4_int : IntervalIntegrable (fun t ↦ (1 - t / 2) * v t) volume 0 1 :=
      ((continuousOn_const.sub (continuousOn_id.div_const 2)).mul hv_uIcc).intervalIntegrable
    have hobj_eq : fracVarFunctional L (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x' =
        (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * v t ^ 2) +
          (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * v t) +
          (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, v s) -
          (∫ t in (0 : ℝ)..1, (1 - t / 2) * v t) := by
      rw [← intervalIntegral.integral_add h1_int h2_int,
        ← intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
        ← intervalIntegral.integral_sub ((h1_int.add h2_int).add h3_int) h4_int]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have hr := hx'_repr t ht
      dsimp [L, v, u', x₀] at hr ⊢
      linarith
    rw [hobj_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hibp_v]
    have hcancel : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, v t) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) * v t) -
        (∫ t in (0 : ℝ)..1, (1 - t / 2) * v t) = 0 := by
      have hlin : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, v t) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) * v t) =
          ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * v t + (1 / 2 : ℝ) * ((1 - t) * v t)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.integral_add (hv_uIcc.const_mul _).intervalIntegrable
          (((continuousOn_const.sub continuousOn_id).mul hv_uIcc).const_mul
            _).intervalIntegrable).symm
      rw [hlin]
      have heq0 : (∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * v t + (1 / 2 : ℝ) * ((1 - t) * v t))) =
          ∫ t in (0 : ℝ)..1, (1 - t / 2) * v t :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      linarith
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, v t ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    linarith
  have hL_cd : ContDiff ℝ 1 L := by
    have hp1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
    have hp2 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
    have hp3 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
    exact (((contDiff_const.mul ((hp3.sub contDiff_const).pow 2)).add
      (hp2.sub ((contDiff_const.add hp1).div_const 2))).sub
      ((contDiff_const.sub (hp1.div_const 2)).mul (hp3.sub contDiff_const)))
  refine ⟨hmin, weightedGenFrac_eulerLagrange zero_lt_one ⟨by norm_num, by norm_num⟩
    zero_lt_one one_ne_zero contDiffOn_const (fun _ _ ↦ zero_lt_one) hL_cd.contDiffOn hmin, ?_⟩
  dsimp only
  have hpx_one : ∀ s ∈ Icc (0 : ℝ) 1,
      partialX L s (x₀ s) (leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x₀ s) =
        1 := by
    intro s _
    have hd : HasDerivAt (fun ξ : ℝ ↦ L (s, ξ,
        leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x₀ s)) 1 (x₀ s) := by
      simpa [L] using hasDerivAt_id' (x₀ s)
    exact hd.deriv
  rw [hpx_one 1 (right_mem_Icc.mpr zero_le_one)]
  have hcongr := rightWeightedGenFracDeriv_congr_Icc (fun _ ↦ 1) (1 / 2) 1
    (right_mem_Icc.mpr zero_le_one) (fun _ ↦ 1)
    (fun s ↦ partialX L s (x₀ s)
      (leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) x₀ s) / (1 : ℝ) ^ 2)
    (fun _ ↦ 1) (fun s hs ↦ by rw [hpx_one s hs]; norm_num)
  rw [hcongr, rightWeightedGenFracDeriv_right_endpoint zero_lt_one ⟨by norm_num, by norm_num⟩
    zero_lt_one one_ne_zero continuousOn_const (fun _ _ ↦ one_ne_zero) continuousOn_const, hphi]
  norm_num

end Witnesses

end Papers.arxiv_2312_10086
