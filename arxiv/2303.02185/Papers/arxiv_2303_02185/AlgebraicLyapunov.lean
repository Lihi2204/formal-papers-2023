module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems", arXiv:2303.02185 (v1),
https://arxiv.org/abs/2303.02185. Original paper copyright (c) 2023 Hassan Abdelraouf, Eric Feron,
and Jeff Shamma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied. See
Papers/arxiv-2303.02185/README.md. -/

public import Papers.arxiv_2303_02185.HomogeneousSystem
public import Papers.arxiv_2303_02185.StarRadialRoot

/-!
# Implicit Differentiation and Lyapunov Stability of Algebraic Lyapunov Functions

This module formalizes the implicit differentiation identities and Proposition 1 from Section 4
(*Contribution: Algebraic Lyapunov functions*) of Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
*"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems"*, `arXiv:2303.02185v1` (`main.tex`,
lines 99–140):

1. **Implicit differentiation (`\label{derivative1}` and `\label{derivative2}`)**:
   - `hasDerivWithinAt_algebraicLyapunovFun_comp` and `hasDerivAt_algebraicLyapunovFun_comp`
     differentiate $t \mapsto \tau(x(t))$ implicitly via $\tilde{P}(x(t), \tau(x(t))) = 0$,
     yielding equations `\label{derivative1}` and `\label{derivative2}`
     (`algebraicLyapunovFun_deriv_eq_one`, `algebraicLyapunovFun_deriv_eq_two`).
2. **Trajectory derivative and Proposition 1 (`algebraicLyapunovFun_isLyapunov_of_homogeneous`)**:
   - Along trajectories of a positively homogeneous vector field $f$ of degree $\nu \in \mathbb{R}$
     satisfying `IsStrictBoundaryCrossing P f`, `hasDerivWithinAt_algebraicLyapunovFun_along_odesol`
     and `algebraicLyapunovFun_deriv_along_odesol_neg` establish
     $\dot{\tau}(x) = \tau(x)^{\nu + 1} \mathcal{L}_f P(x / \tau(x)) /
     \langle \nabla P(x / \tau(x)), x / \tau(x) \rangle < 0$ for $x \ne 0$ (`\label{RHS}`),
     giving monotone decrease, forward invariance of sublevel sets, Lyapunov stability, and
     asymptotic stability of the origin (`algebraicLyapunovFun_isLyapunov_of_homogeneous`).

## Main declarations

* `hasDerivWithinAt_algebraicLyapunovFun_comp`, `hasDerivAt_algebraicLyapunovFun_comp`,
  `algebraicLyapunovFun_deriv_eq_one`, `algebraicLyapunovFun_deriv_eq_two`,
  `hasDerivWithinAt_algebraicLyapunovFun_along_odesol`,
  `hasDerivAt_algebraicLyapunovFun_along_odesol`,
  `algebraicLyapunovFun_deriv_along_odesol_neg`,
  `antitoneOn_algebraicLyapunovFun_along_odesol`,
  `isLyapunovStableOn_of_algebraicLyapunovFun`, `isAsympStableOn_of_algebraicLyapunovFun`,
  `algebraicLyapunovFun_isLyapunov_of_homogeneous`.

## Source correspondence

* Section 4 (*Proposition 1 and implicit differentiation*, `main.tex` lines 99–140,
  `\label{derivative1}`, `\label{derivative2}`, `\label{RHS}`):
  `hasDerivWithinAt_algebraicLyapunovFun_comp`, `hasDerivAt_algebraicLyapunovFun_comp`,
  `algebraicLyapunovFun_deriv_eq_one`, `algebraicLyapunovFun_deriv_eq_two`,
  `hasDerivWithinAt_algebraicLyapunovFun_along_odesol`,
  `hasDerivAt_algebraicLyapunovFun_along_odesol`,
  `algebraicLyapunovFun_deriv_along_odesol_neg`,
  `antitoneOn_algebraicLyapunovFun_along_odesol`,
  `isLyapunovStableOn_of_algebraicLyapunovFun`, `isAsympStableOn_of_algebraicLyapunovFun`,
  `algebraicLyapunovFun_isLyapunov_of_homogeneous`.
-/

public section

namespace Papers.arxiv_2303_02185

open Filter Metric ODE Set Topology
open scoped Asymptotics RealInnerProductSpace

/-! ### Implicit Differentiation and Main Proposition 1 -/

section ImplicitDiffAndStability

variable {σ : Type*} [Fintype σ]

/-- **Implicit differentiation along a curve (within a set `s`)**: if `x : ℝ → EuclideanSpace ℝ σ`
has derivative `v` within `s` at `t` and `x t ≠ 0`, then `u ↦ algebraicLyapunovFun p P (x u)` has
derivative `c * ⟪P.euclideanGrad y, c⁻¹ • v⟫ / ⟪P.euclideanGrad y, y⟫` within `s` at `t`, where
`c = algebraicLyapunovFun p P (x t)` and `y = c⁻¹ • x t`. -/
theorem hasDerivWithinAt_algebraicLyapunovFun_comp {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    {x : ℝ → EuclideanSpace ℝ σ} {v : EuclideanSpace ℝ σ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (hxt : x t ≠ 0) :
    let c := algebraicLyapunovFun p P (x t)
    let y := c⁻¹ • x t
    HasDerivWithinAt (fun u ↦ algebraicLyapunovFun p P (x u))
      (c * ⟪P.euclideanGrad y, c⁻¹ • v⟫ / ⟪P.euclideanGrad y, y⟫) s t := by
  dsimp only
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  have hcont_τ : Continuous (algebraicLyapunovFun p P) :=
    continuous_algebraicLyapunovFun hP h0 hstar hbdd hrad
  let τ : ℝ → ℝ := fun u ↦ algebraicLyapunovFun p P (x u)
  let c : ℝ := τ t
  let y : EuclideanSpace ℝ σ := c⁻¹ • x t
  have hc_pos : 0 < c := hroot.algebraicLyapunovFun_pos hxt
  have hy_mem : y ∈ polyZeroSet P := hroot.mem_polyZeroSet_inv_smul_algebraicLyapunovFun hP hxt
  have hgrad_pos : 0 < ⟪P.euclideanGrad y, y⟫ :=
    inner_euclideanGrad_self_pos_of_starConvex hstar hy_mem (hrad y hy_mem)
  let A : ℝ := c ^ (p - 1) * ⟪P.euclideanGrad y, v⟫
  let B : ℝ := c ^ (p - 1) * ⟪P.euclideanGrad y, y⟫
  have hB_pos : 0 < B := mul_pos (pow_pos hc_pos _) hgrad_pos
  have hB_ne : B ≠ 0 := hB_pos.ne'
  have hderiv_eq : c * ⟪P.euclideanGrad y, c⁻¹ • v⟫ / ⟪P.euclideanGrad y, y⟫ = A / B := by
    dsimp only [A, B]
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    field_simp [(pow_pos hc_pos (p - 1)).ne']
  rw [hderiv_eq]
  have hfderiv := hasFDerivAt_evalHomogenize_of_ne_zero hP hc_pos.ne' (x t)
  have heval_y : MvPolynomial.eval y P = 0 := mem_polyZeroSet_iff.mp hy_mem
  have hlo_F : (fun z : EuclideanSpace ℝ σ × ℝ ↦
      evalHomogenize p P z.1 z.2 - evalHomogenize p P (x t) c -
        (c ^ (p - 1) * ⟪P.euclideanGrad y, z.1 - x t⟫ - B * (z.2 - c))) =o[𝓝 (x t, c)]
      (fun z : EuclideanSpace ℝ σ × ℝ ↦ z - (x t, c)) := by
    refine hfderiv.isLittleO.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    simp only [y, B, heval_y, mul_zero, zero_sub, neg_smul, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    ring
  have htend_x : Tendsto x (𝓝[s] t) (𝓝 (x t)) := hx.continuousWithinAt
  have htend_τ : Tendsto τ (𝓝[s] t) (𝓝 c) := (hcont_τ.tendsto (x t)).comp htend_x
  have htend_pair : Tendsto (fun u ↦ (x u, τ u)) (𝓝[s] t) (𝓝 (x t, c)) :=
    htend_x.prodMk_nhds htend_τ
  have hev_root : ∀ᶠ u in 𝓝[s] t, evalHomogenize p P (x u) (τ u) = 0 := by
    have hopen_ne : ∀ᶠ z in 𝓝 (x t), z ≠ 0 :=
      IsOpen.mem_nhds (isOpen_ne (x := (0 : EuclideanSpace ℝ σ))) hxt
    filter_upwards [htend_x.eventually hopen_ne] with u hu
    exact hroot.evalHomogenize_algebraicLyapunovFun_eq_zero hu
  have hlo_u : (fun u ↦ -(c ^ (p - 1) * ⟪P.euclideanGrad y, x u - x t⟫ - B * (τ u - c)))
      =o[𝓝[s] t] (fun u ↦ (x u - x t, τ u - c)) := by
    have hcomp := hlo_F.comp_tendsto htend_pair
    refine hcomp.congr' ?_ (Eventually.of_forall fun u ↦ by simp)
    filter_upwards [hev_root] with u hu
    simp [τ, c, hu, hroot.evalHomogenize_algebraicLyapunovFun_eq_zero hxt]
  have hO_x : (fun u ↦ x u - x t) =O[𝓝[s] t] (fun u ↦ u - t) := by
    have hsmul : (fun u ↦ (u - t) • v) =O[𝓝[s] t] (fun u ↦ u - t) := by
      refine Asymptotics.IsBigO.of_bound ‖v‖ (Eventually.of_forall fun u ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine (hx.isLittleO.isBigO.add hsmul).congr'
      (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    abel_nf
  have hO_τ : (fun u ↦ τ u - c) =O[𝓝[s] t] (fun u ↦ u - t) := by
    have hev_small := hlo_u.bound (by positivity : (0 : ℝ) < B / 2)
    have hO_τ_x : (fun u ↦ τ u - c) =O[𝓝[s] t] (fun u ↦ x u - x t) := by
      refine Asymptotics.IsBigO.of_bound
        ((c ^ (p - 1) * ‖P.euclideanGrad y‖ + B / 2) / (B / 2)) ?_
      filter_upwards [hev_small] with u hu1
      have hpair_le : ‖(x u - x t, τ u - c)‖ ≤ ‖x u - x t‖ + ‖τ u - c‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      have htri := abs_sub_abs_le_abs_sub (B * (τ u - c))
        (c ^ (p - 1) * ⟪P.euclideanGrad y, x u - x t⟫)
      rw [abs_mul, abs_of_pos hB_pos, abs_mul, abs_of_pos (pow_pos hc_pos _)] at htri
      have habs_eq : |B * (τ u - c) - c ^ (p - 1) * ⟪P.euclideanGrad y, x u - x t⟫| =
          |-(c ^ (p - 1) * ⟪P.euclideanGrad y, x u - x t⟫ - B * (τ u - c))| :=
        congrArg abs (by ring)
      rw [habs_eq] at htri
      rw [Real.norm_eq_abs] at hu1 hpair_le ⊢
      have hlin_le : |⟪P.euclideanGrad y, x u - x t⟫| ≤
          ‖P.euclideanGrad y‖ * ‖x u - x t‖ := abs_real_inner_le_norm _ _
      have h2 : (B / 2) * |τ u - c| ≤
          (c ^ (p - 1) * ‖P.euclideanGrad y‖ + B / 2) * ‖x u - x t‖ := by
        nlinarith [abs_nonneg (τ u - c), norm_nonneg (x u - x t), pow_pos hc_pos (p - 1)]
      calc |τ u - c| = ((B / 2) * |τ u - c|) / (B / 2) := by field_simp [hB_ne]
        _ ≤ ((c ^ (p - 1) * ‖P.euclideanGrad y‖ + B / 2) * ‖x u - x t‖) / (B / 2) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = (c ^ (p - 1) * ‖P.euclideanGrad y‖ + B / 2) / (B / 2) * ‖x u - x t‖ := by ring
    exact hO_τ_x.trans hO_x
  have hO_pair : (fun u ↦ (x u - x t, τ u - c)) =O[𝓝[s] t] (fun u ↦ u - t) := by
    obtain ⟨C₁, hC₁⟩ := hO_x.bound
    obtain ⟨C₂, hC₂⟩ := hO_τ.bound
    refine Asymptotics.IsBigO.of_bound (max C₁ 0 + max C₂ 0) ?_
    filter_upwards [hC₁, hC₂] with u hu1 hu2
    have hmax1 : ‖x u - x t‖ ≤ max C₁ 0 * ‖u - t‖ :=
      hu1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (norm_nonneg _))
    have hmax2 : ‖τ u - c‖ ≤ max C₂ 0 * ‖u - t‖ :=
      hu2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (norm_nonneg _))
    have hpair : ‖(x u - x t, τ u - c)‖ ≤ ‖x u - x t‖ + ‖τ u - c‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    linarith
  have hlo_u_t : (fun u ↦ B * (τ u - c) - c ^ (p - 1) * ⟪P.euclideanGrad y, x u - x t⟫)
      =o[𝓝[s] t] (fun u ↦ u - t) := by
    refine (hlo_u.trans_isBigO hO_pair).congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    ring
  have hlo_x : (fun u ↦ c ^ (p - 1) * ⟪P.euclideanGrad y, x u - x t - (u - t) • v⟫)
      =o[𝓝[s] t] (fun u ↦ u - t) := by
    have hO_inner : (fun u ↦ c ^ (p - 1) * ⟪P.euclideanGrad y, x u - x t - (u - t) • v⟫)
        =O[𝓝[s] t] (fun u ↦ x u - x t - (u - t) • v) := by
      refine Asymptotics.IsBigO.of_bound (c ^ (p - 1) * ‖P.euclideanGrad y‖)
        (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hc_pos _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (pow_pos hc_pos _).le
    exact hO_inner.trans_isLittleO hx.isLittleO
  have hlo_sum : (fun u ↦ B * (τ u - c) - A * (u - t)) =o[𝓝[s] t] (fun u ↦ u - t) := by
    refine (hlo_u_t.add hlo_x).congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    have hlin : ⟪P.euclideanGrad y, x u - x t - (u - t) • v⟫ =
        ⟪P.euclideanGrad y, x u - x t⟫ - (u - t) * ⟪P.euclideanGrad y, v⟫ := by
      rw [inner_sub_right, real_inner_smul_right]
    dsimp only [A]
    rw [hlin]
    ring
  have hlo_final : (fun u ↦ τ u - c - (u - t) • (A / B)) =o[𝓝[s] t] (fun u ↦ u - t) := by
    have hmul := hlo_sum.const_mul_left B⁻¹
    refine hmul.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    simp only [smul_eq_mul]
    field_simp [hB_ne]
  exact hasDerivWithinAt_iff_isLittleO.mpr hlo_final

/-- **Two-sided implicit differentiation along a curve**: if `HasDerivAt x v t` and `x t ≠ 0`,
then `u ↦ algebraicLyapunovFun p P (x u)` has derivative
`c * ⟪P.euclideanGrad y, c⁻¹ • v⟫ / ⟪P.euclideanGrad y, y⟫` at `t`. -/
theorem hasDerivAt_algebraicLyapunovFun_comp {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    {x : ℝ → EuclideanSpace ℝ σ} {v : EuclideanSpace ℝ σ} {t : ℝ}
    (hx : HasDerivAt x v t) (hxt : x t ≠ 0) :
    let c := algebraicLyapunovFun p P (x t)
    let y := c⁻¹ • x t
    HasDerivAt (fun u ↦ algebraicLyapunovFun p P (x u))
      (c * ⟪P.euclideanGrad y, c⁻¹ • v⟫ / ⟪P.euclideanGrad y, y⟫) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_algebraicLyapunovFun_comp hP h0 hstar hbdd hrad hx.hasDerivWithinAt hxt

/-- **Paper equation `\label{derivative1}`**: with $c = \tau(x(t))$, $y = x(t)/c$, and
$\dot{c} = c \langle \nabla_y P, \dot{x}/c \rangle / \langle \nabla_y P, y \rangle$,
$$\left(\nabla_{(x/c)} P\right)^T \left(\frac{\dot{x}}{c} - \frac{x \dot{c}}{c^2}\right) = 0.$$ -/
theorem algebraicLyapunovFun_deriv_eq_one {P : MvPolynomial σ ℝ}
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    {x : EuclideanSpace ℝ σ} {v : EuclideanSpace ℝ σ} {c : ℝ} (hc : 0 < c)
    (hy : c⁻¹ • x ∈ polyZeroSet P) :
    let y := c⁻¹ • x
    let c' := c * ⟪P.euclideanGrad y, c⁻¹ • v⟫ / ⟪P.euclideanGrad y, y⟫
    ⟪P.euclideanGrad y, c⁻¹ • v - (c' / c ^ 2) • x⟫ = 0 := by
  dsimp only
  set g : EuclideanSpace ℝ σ := P.euclideanGrad (c⁻¹ • x)
  have hgrad_ne : ⟪g, c⁻¹ • x⟫ ≠ 0 :=
    (inner_euclideanGrad_self_pos_of_starConvex hstar hy (hrad _ hy)).ne'
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have hinner_x : ⟪g, x⟫ = c * ⟪g, c⁻¹ • x⟫ := by
    conv_lhs => rw [← smul_inv_smul₀ hc.ne' x]
    rw [real_inner_smul_right]
  rw [hinner_x]
  have hmul_eq : c * (c⁻¹ * ⟪g, v⟫) / ⟪g, c⁻¹ • x⟫ / c ^ 2 * (c * ⟪g, c⁻¹ • x⟫) =
      c⁻¹ * ⟪g, v⟫ := by
    field_simp [hc.ne', hgrad_ne]
  linarith

/-- **Paper equation `\label{derivative2}`**: with $c = \tau(x(t))$, $y = x(t)/c$, and
$\dot{c} = c \langle \nabla_y P, \dot{x}/c \rangle / \langle \nabla_y P, y \rangle$,
$$\left(\nabla_{(x/c)} P\right)^T \left(\frac{\dot{x}}{c}\right) =
\left(\nabla_{(x/c)} P\right)^T \left(\frac{x}{c}\right) \frac{\dot{c}}{c}.$$ -/
theorem algebraicLyapunovFun_deriv_eq_two {P : MvPolynomial σ ℝ}
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    {x : EuclideanSpace ℝ σ} {v : EuclideanSpace ℝ σ} {c : ℝ} (hc : 0 < c)
    (hy : c⁻¹ • x ∈ polyZeroSet P) :
    let y := c⁻¹ • x
    let c' := c * ⟪P.euclideanGrad y, c⁻¹ • v⟫ / ⟪P.euclideanGrad y, y⟫
    ⟪P.euclideanGrad y, c⁻¹ • v⟫ = ⟪P.euclideanGrad y, y⟫ * (c' / c) := by
  dsimp only
  have hgrad_ne : ⟪P.euclideanGrad (c⁻¹ • x), c⁻¹ • x⟫ ≠ 0 :=
    (inner_euclideanGrad_self_pos_of_starConvex hstar hy (hrad _ hy)).ne'
  field_simp [hc.ne', hgrad_ne]

/-- **Time derivative along global forward ODE trajectories of a positively homogeneous vector
field**: at any $t \ge 0$ with $x(t) \ne 0$, letting $c = \tau(x(t))$ and $y = c^{-1} x(t)$,
$$\dot{c} = \frac{c^{\nu + 1} \mathcal{L}_f P(y)}{\langle \nabla P(y), y \rangle}.$$ -/
theorem hasDerivWithinAt_algebraicLyapunovFun_along_odesol {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    {x₀ : EuclideanSpace ℝ σ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) {t : ℝ} (ht : 0 ≤ t) (hxt : x t ≠ 0) :
    let c := algebraicLyapunovFun p P (x t)
    let y := c⁻¹ • x t
    HasDerivWithinAt (fun u ↦ algebraicLyapunovFun p P (x u))
      (c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫) (Ici 0) t := by
  dsimp only
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  let c : ℝ := algebraicLyapunovFun p P (x t)
  let y : EuclideanSpace ℝ σ := c⁻¹ • x t
  have hc_pos : 0 < c := hroot.algebraicLyapunovFun_pos hxt
  have hd := hasDerivWithinAt_algebraicLyapunovFun_comp hP h0 hstar hbdd hrad
    (hx.hasDerivWithinAt ht) hxt
  dsimp only at hd
  refine hd.congr_deriv ?_
  have hxt_eq : x t = c • y := (smul_inv_smul₀ hc_pos.ne' (x t)).symm
  have hf_xt : f (x t) = (c ^ (ν + 1)) • f y := by
    rw [hxt_eq, hf.apply_smul hc_pos y]
  have hinv_smul : c⁻¹ • f (x t) = (c ^ ν) • f y := by
    rw [hf_xt, smul_smul]
    congr 1
    calc c⁻¹ * c ^ (ν + 1) = c ^ (-1 : ℝ) * c ^ (ν + 1) := by rw [Real.rpow_neg_one]
      _ = c ^ ((-1 : ℝ) + (ν + 1)) := (Real.rpow_add hc_pos _ _).symm
      _ = c ^ ν := by ring_nf
  rw [hinv_smul, real_inner_smul_right, polyLieDeriv_apply, ← mul_assoc]
  congr 2
  calc c * c ^ ν = c ^ (1 : ℝ) * c ^ ν := by rw [Real.rpow_one]
    _ = c ^ (1 + ν) := (Real.rpow_add hc_pos _ _).symm
    _ = c ^ (ν + 1) := by ring_nf

/-- **Two-sided time derivative along global forward ODE trajectories for $t > 0$**. -/
theorem hasDerivAt_algebraicLyapunovFun_along_odesol {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    {x₀ : EuclideanSpace ℝ σ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) {t : ℝ} (ht : 0 < t) (hxt : x t ≠ 0) :
    let c := algebraicLyapunovFun p P (x t)
    let y := c⁻¹ • x t
    HasDerivAt (fun u ↦ algebraicLyapunovFun p P (x u))
      (c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫) t := by
  dsimp only
  have hd :=
    hasDerivWithinAt_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hx ht.le hxt
  dsimp only at hd
  exact hd.hasDerivAt (Ici_mem_nhds ht)

/-- **Strict negativity of the derivative along nonzero states (`\label{RHS}` and $\dot{c} < 0$)**:
for every $z \ne 0$, letting $c = \tau(z) > 0$, $y = c^{-1} z \in \{P = 0\}$, and
$c' = c^{\nu + 1} \mathcal{L}_f P(y) / \langle \nabla P(y), y \rangle$, both
$\langle \nabla P(y), y \rangle (c' / c) < 0$ (`\label{RHS}`) and $c' < 0$ hold. -/
theorem algebraicLyapunovFun_deriv_along_odesol_neg {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ}
    {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    (hcross : IsStrictBoundaryCrossing P f)
    {z : EuclideanSpace ℝ σ} (hz : z ≠ 0) :
    let c := algebraicLyapunovFun p P z
    let y := c⁻¹ • z
    let c' := c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫
    ⟪P.euclideanGrad y, y⟫ * (c' / c) < 0 ∧ c' < 0 := by
  dsimp only
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  let c : ℝ := algebraicLyapunovFun p P z
  let y : EuclideanSpace ℝ σ := c⁻¹ • z
  have hc_pos : 0 < c := hroot.algebraicLyapunovFun_pos hz
  have hy_mem : y ∈ polyZeroSet P := hroot.mem_polyZeroSet_inv_smul_algebraicLyapunovFun hP hz
  have hgrad_pos : 0 < ⟪P.euclideanGrad y, y⟫ :=
    inner_euclideanGrad_self_pos_of_starConvex hstar hy_mem (hrad y hy_mem)
  have hlie_neg : polyLieDeriv P f y < 0 := hcross y hy_mem
  have hc'_neg : c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hc_pos _) hlie_neg)
      hgrad_pos
  exact ⟨mul_neg_of_pos_of_neg hgrad_pos (div_neg_of_neg_of_pos hc'_neg hc_pos), hc'_neg⟩

/-- **Origin trapping**: if a global forward ODE trajectory of a positively homogeneous vector
field satisfying strict boundary crossing reaches `0` at time `t₀ ≥ 0`, then it remains at `0` for
all `t ≥ t₀`. -/
theorem eq_zero_of_algebraicLyapunovFun_eq_zero_of_isGlobalForwardODESol {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    (hcross : IsStrictBoundaryCrossing P f)
    {x₀ : EuclideanSpace ℝ σ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀)
    (hxt₀ : x t₀ = 0) (ht : t₀ ≤ t) :
    x t = 0 := by
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  have hcont : Continuous (algebraicLyapunovFun p P) :=
    continuous_algebraicLyapunovFun hP h0 hstar hbdd hrad
  by_contra hxt_ne
  let V : ℝ → ℝ := fun s ↦ algebraicLyapunovFun p P (x s)
  have hVt₀ : V t₀ = 0 := by simp [V, hxt₀]
  have hVt_pos : 0 < V t := hroot.algebraicLyapunovFun_pos hxt_ne
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht fun heq ↦ hxt_ne (heq ▸ hxt₀)
  have hV_cont : ContinuousOn V (Icc t₀ t) :=
    hcont.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ ht₀.trans hs.1)
  let S : Set ℝ := {s ∈ Icc t₀ t | V s = 0}
  have hS_closed : IsClosed S :=
    hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₀_lt.le⟩, hVt₀⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_lt : tstar < t :=
    lt_of_le_of_ne htstar_mem.1.2 fun heq ↦ hVt_pos.ne' (heq ▸ htstar_mem.2)
  have hV_pos_after : ∀ s ∈ Ioc tstar t, 0 < V s := fun s hs ↦ by
    refine lt_of_le_of_ne (hroot.algebraicLyapunovFun_nonneg (x s)) (Ne.symm fun h0s ↦ ?_)
    exact not_le_of_gt hs.1
      (le_csSup hS_bdd ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, h0s⟩)
  have hanti_after : ∀ s ∈ Ioo tstar t, V t ≤ V s := fun s hs ↦ by
    have hu_props : ∀ u ∈ Ioo s t, x u ≠ 0 ∧ 0 < u := fun u hu ↦
      ⟨(hroot.algebraicLyapunovFun_eq_zero_iff (x u)).not.mp
        (hV_pos_after u ⟨hs.1.trans hu.1, hu.2.le⟩).ne',
      lt_of_le_of_lt (ht₀.trans (htstar_mem.1.1.trans hs.1.le)) hu.1⟩
    have hV_diff_s : DifferentiableOn ℝ V (Ioo s t) := fun u hu ↦
      (hasDerivAt_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hx
        (hu_props u hu).2 (hu_props u hu).1).differentiableAt.differentiableWithinAt
    have hV_deriv_nonpos : ∀ u ∈ Ioo s t, deriv V u ≤ 0 := fun u hu ↦ by
      rw [(hasDerivAt_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hx
        (hu_props u hu).2 (hu_props u hu).1).deriv]
      exact (algebraicLyapunovFun_deriv_along_odesol_neg (ν := ν) hP h0 hstar hbdd hrad hcross
        (hu_props u hu).1).2.le
    exact antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (hV_cont.mono fun _ hu ↦ ⟨htstar_mem.1.1.trans (hs.1.le.trans hu.1), hu.2⟩)
      (by rwa [interior_Icc]) (by rw [interior_Icc]; exact hV_deriv_nonpos)
      ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hs.2.le
  have : (𝓝[Ioo tstar t] tstar).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT htstar_lt]; infer_instance
  have hIoo_sub : Ioo tstar t ⊆ Icc t₀ t :=
    fun _ hu ↦ ⟨htstar_mem.1.1.trans hu.1.le, hu.2.le⟩
  have hV_le_tstar : V t ≤ V tstar :=
    ge_of_tendsto ((hV_cont tstar htstar_mem.1).mono hIoo_sub)
      (eventually_nhdsWithin_of_forall hanti_after)
  linarith [htstar_mem.2]

/-- **Monotone decrease along global forward ODE trajectories**: for every global forward ODE
solution `x`, `s ↦ algebraicLyapunovFun p P (x s)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_algebraicLyapunovFun_along_odesol {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    (hcross : IsStrictBoundaryCrossing P f)
    {x₀ : EuclideanSpace ℝ σ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) :
    AntitoneOn (fun s ↦ algebraicLyapunovFun p P (x s)) (Ici 0) := by
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  have hcont : Continuous (algebraicLyapunovFun p P) :=
    continuous_algebraicLyapunovFun hP h0 hstar hbdd hrad
  intro t₁ ht₁ t₂ ht₂ hle
  by_cases hxt₁ : x t₁ = 0
  · have hxt₂ := eq_zero_of_algebraicLyapunovFun_eq_zero_of_isGlobalForwardODESol
      hf hP h0 hstar hbdd hrad hcross hx ht₁ hxt₁ hle
    simp [hxt₁, hxt₂]
  · by_cases hall_ne : ∀ s ∈ Icc t₁ t₂, x s ≠ 0
    · have hd : ∀ u ∈ Ioo t₁ t₂, HasDerivAt (fun s ↦ algebraicLyapunovFun p P (x s))
          ((algebraicLyapunovFun p P (x u)) ^ (ν + 1) *
            polyLieDeriv P f ((algebraicLyapunovFun p P (x u))⁻¹ • x u) /
            ⟪P.euclideanGrad ((algebraicLyapunovFun p P (x u))⁻¹ • x u),
              (algebraicLyapunovFun p P (x u))⁻¹ • x u⟫) u := fun u hu ↦
        hasDerivAt_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hx
          (ht₁.trans_lt hu.1) (hall_ne u ⟨hu.1.le, hu.2.le⟩)
      exact antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
        (hcont.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ ht₁.trans hs.1))
        (by rw [interior_Icc]; exact fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
        (by
          rw [interior_Icc]
          intro u hu
          change deriv (fun s ↦ algebraicLyapunovFun p P (x s)) u ≤ 0
          rw [(hd u hu).deriv]
          exact (algebraicLyapunovFun_deriv_along_odesol_neg (ν := ν) hP h0 hstar hbdd hrad hcross
            (hall_ne u ⟨hu.1.le, hu.2.le⟩)).2.le)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · push Not at hall_ne
      obtain ⟨s₀, hs₀, hxs₀⟩ := hall_ne
      have hxt₂ := eq_zero_of_algebraicLyapunovFun_eq_zero_of_isGlobalForwardODESol
        hf hP h0 hstar hbdd hrad hcross hx (ht₁.trans hs₀.1) hxs₀ hs₀.2
      simp only [hxt₂, algebraicLyapunovFun_zero]
      exact hroot.algebraicLyapunovFun_nonneg (x t₁)

/-- **Strict decrease while nonzero**: if `x s ≠ 0` for all `s ∈ [t₁, t₂]` with `0 ≤ t₁ < t₂`,
then `algebraicLyapunovFun p P (x t₂) < algebraicLyapunovFun p P (x t₁)`. -/
theorem strictAntiOn_algebraicLyapunovFun_along_odesol_of_ne_zero {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    (hcross : IsStrictBoundaryCrossing P f)
    {x₀ : EuclideanSpace ℝ σ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂)
    (hall_ne : ∀ s ∈ Icc t₁ t₂, x s ≠ 0) :
    algebraicLyapunovFun p P (x t₂) < algebraicLyapunovFun p P (x t₁) := by
  have hanti := antitoneOn_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hcross hx
  refine lt_of_le_of_ne (hanti ht₁ (ht₁.trans hlt.le) hlt.le) fun heq ↦ ?_
  let mid : ℝ := (t₁ + t₂) / 2
  have ht₁_mid : t₁ < mid := by dsimp only [mid]; linarith
  have hmid_t₂ : mid < t₂ := by dsimp only [mid]; linarith
  have hmid_mem : mid ∈ Icc t₁ t₂ := ⟨ht₁_mid.le, hmid_t₂.le⟩
  have hderiv_neg : deriv (fun u ↦ algebraicLyapunovFun p P (x u)) mid < 0 := by
    rw [(hasDerivAt_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hx
      (ht₁.trans_lt ht₁_mid) (hall_ne mid hmid_mem)).deriv]
    exact (algebraicLyapunovFun_deriv_along_odesol_neg (ν := ν) hP h0 hstar hbdd hrad hcross
      (hall_ne mid hmid_mem)).2
  have hev : (fun u ↦ algebraicLyapunovFun p P (x u)) =ᶠ[𝓝 mid]
      fun _ ↦ algebraicLyapunovFun p P (x t₁) := by
    filter_upwards [Ioo_mem_nhds ht₁_mid hmid_t₂] with s hs
    exact le_antisymm (hanti ht₁ (ht₁.trans hs.1.le) hs.1.le)
      (heq ▸ hanti (ht₁.trans hs.1.le) (ht₁.trans hlt.le) hs.2.le)
  have hderiv_zero : deriv (fun u ↦ algebraicLyapunovFun p P (x u)) mid = 0 :=
    (hev.deriv_eq).trans (deriv_const mid _)
  linarith

/-- **Forward invariance of every sublevel set `{x | algebraicLyapunovFun p P x ≤ r}`**. -/
theorem isForwardInvariant_algebraicLyapunovFun_sublevel {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    (hcross : IsStrictBoundaryCrossing P f) (r : ℝ) :
    ODE.IsForwardInvariant f {x : EuclideanSpace ℝ σ | algebraicLyapunovFun p P x ≤ r} := by
  rw [ODE.isForwardInvariant_iff]
  intro x₀ hx₀ x hx t ht
  have hle : algebraicLyapunovFun p P (x t) ≤ algebraicLyapunovFun p P (x 0) :=
    antitoneOn_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hcross hx le_rfl ht ht
  rw [hx.apply_zero] at hle
  exact hle.trans hx₀

/-- **Lyapunov stability of the origin**: `algebraicLyapunovFun p P` certifies
`ODE.IsLyapunovStableOn f univ 0` for every real homogeneity degree `ν : ℝ`. -/
theorem isLyapunovStableOn_of_algebraicLyapunovFun {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    (hcross : IsStrictBoundaryCrossing P f) :
    ODE.IsLyapunovStableOn f Set.univ (0 : EuclideanSpace ℝ σ) := by
  have hcont : Continuous (algebraicLyapunovFun p P) :=
    continuous_algebraicLyapunovFun hP h0 hstar hbdd hrad
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbounds⟩ :=
    exists_norm_bounds_algebraicLyapunovFun hP h0 hstar hbdd hrad
  refine ODE.isLyapunovStableOn_of_dini_nonpos zero_lt_one hcont.continuousOn
    (ODE.isClassK_mul_left hc₁_pos) (ODE.isClassK_mul_left hc₂_pos)
    (fun z _ _ ↦ by simpa only [dist_zero_right] using hbounds z)
    (fun x₀ _ x hx t ht _ ↦ ?_)
  have hanti := antitoneOn_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hcross hx
  refine (Real.lowerRightDini_le_upperRightDini _ t).trans ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, slope_def_field]
  have hs_gt : t < s := Set.mem_Ioi.mp hs
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti ht (ht.trans hs_gt.le) hs_gt.le))
    (sub_nonneg.mpr hs_gt.le)

/-- **Asymptotic stability of the origin (Proposition 1 of `arXiv:2303.02185v1`)**:
`algebraicLyapunovFun p P` is a strict Lyapunov function certifying `ODE.IsAsympStableOn f univ 0`
for every real homogeneity degree `ν : ℝ` whenever `f` is continuous on `polyZeroSet P`. -/
theorem isAsympStableOn_of_algebraicLyapunovFun {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hf_cont : ContinuousOn f (polyZeroSet P))
    (hP : P.totalDegree ≤ p) (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    (hcross : IsStrictBoundaryCrossing P f) :
    ODE.IsAsympStableOn f Set.univ (0 : EuclideanSpace ℝ σ) := by
  rcases isEmpty_or_nonempty σ with hemp | hne_σ
  · refine ⟨fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ x _ t _ ↦ ?_⟩,
      1, zero_lt_one, fun _ _ _ x _ ↦ ?_⟩
    · rw [Subsingleton.elim (x t) 0, dist_self]; exact hε
    · have hconst : x = fun _ ↦ 0 := funext fun t ↦ Subsingleton.elim (x t) 0
      rw [hconst]; exact tendsto_const_nhds
  · have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
    have hcont : Continuous (algebraicLyapunovFun p P) :=
      continuous_algebraicLyapunovFun hP h0 hstar hbdd hrad
    obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbounds⟩ :=
      exists_norm_bounds_algebraicLyapunovFun hP h0 hstar hbdd hrad
    have hzero_ne : (polyZeroSet P).Nonempty := by
      obtain ⟨y, hy⟩ := exists_ne (0 : EuclideanSpace ℝ σ)
      exact ⟨(algebraicLyapunovFun p P y)⁻¹ • y,
        hroot.mem_polyZeroSet_inv_smul_algebraicLyapunovFun hP hy⟩
    have hzero_comp : IsCompact (polyZeroSet P) := isCompact_polyZeroSet hbdd
    have hcont_grad_fn : Continuous P.euclideanGrad :=
      (PiLp.continuous_toLp 2 (fun _ : σ ↦ ℝ)).comp
        (continuous_pi fun i ↦ continuous_eval_euclidean (MvPolynomial.pderiv i P))
    have hcont_neg_lie :
        ContinuousOn (fun y : EuclideanSpace ℝ σ ↦ -polyLieDeriv P f y) (polyZeroSet P) :=
      (hcont_grad_fn.continuousOn.inner hf_cont).neg
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := hzero_comp.exists_isMinOn hzero_ne hcont_neg_lie
    let m : ℝ := -polyLieDeriv P f y_min
    have hm_pos : 0 < m := neg_pos.mpr (hcross y_min hy_min_mem)
    have hcont_grad :
        ContinuousOn (fun y : EuclideanSpace ℝ σ ↦ ⟪P.euclideanGrad y, y⟫) (polyZeroSet P) :=
      hcont_grad_fn.continuousOn.inner continuousOn_id
    obtain ⟨y_max, hy_max_mem, hy_max⟩ := hzero_comp.exists_isMaxOn hzero_ne hcont_grad
    let M : ℝ := ⟪P.euclideanGrad y_max, y_max⟫
    have hM_pos : 0 < M := inner_euclideanGrad_self_pos_of_starConvex hstar hy_max_mem
      (hrad y_max hy_max_mem)
    let α : ℝ := max (ν + 1) 1
    have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let κ : ℝ := (m / M) * c₂ ^ (ν + 1) * (c₁ / c₂) ^ α
    have hκ_pos : 0 < κ := mul_pos
      (mul_pos (div_pos hm_pos hM_pos) (Real.rpow_pos_of_pos hc₂_pos _))
      (Real.rpow_pos_of_pos (div_pos hc₁_pos hc₂_pos) _)
    let γ₃ : ℝ → ℝ := fun r ↦ κ * r ^ α
    have hγ₃ : ODE.IsClassK γ₃ := by
      refine ⟨(continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα_pos.le).const_mul κ, ?_, ?_⟩
      · simp [γ₃, Real.zero_rpow hα_pos.ne']
      · intro a ha b hb hab
        exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab hα_pos) hκ_pos
    refine ODE.isAsympStableOn_of_strict_lyapunov zero_lt_one hcont.continuousOn
      (ODE.isClassK_mul_left hc₁_pos) (ODE.isClassK_mul_left hc₂_pos) hγ₃
      (fun z _ _ ↦ by simpa only [dist_zero_right] using hbounds z)
      (fun x₀ _ x hx t ht hdist ↦ ?_)
    by_cases hxt : x t = 0
    · refine ⟨0, ?_, ?_⟩
      · have hev : (algebraicLyapunovFun p P ∘ x) =ᶠ[𝓝[Ici t] t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [eq_zero_of_algebraicLyapunovFun_eq_zero_of_isGlobalForwardODESol
            hf hP h0 hstar hbdd hrad hcross hx ht hxt (Set.mem_Ici.mp hs)]
        exact (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq hev (by simp [hxt])
      · simp [γ₃, hxt, Real.zero_rpow hα_pos.ne']
    · let c : ℝ := algebraicLyapunovFun p P (x t)
      let y : EuclideanSpace ℝ σ := c⁻¹ • x t
      have hc_pos : 0 < c := hroot.algebraicLyapunovFun_pos hxt
      have hy_mem : y ∈ polyZeroSet P := hroot.mem_polyZeroSet_inv_smul_algebraicLyapunovFun hP hxt
      have hd := (hasDerivWithinAt_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hx
        ht hxt).mono (Ici_subset_Ici.mpr ht)
      refine ⟨c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫, hd, ?_⟩
      have hlie_le : polyLieDeriv P f y ≤ -m := by
        have h1 : m ≤ -polyLieDeriv P f y := hy_min hy_mem; linarith
      have hgrad_pos : 0 < ⟪P.euclideanGrad y, y⟫ :=
        inner_euclideanGrad_self_pos_of_starConvex hstar hy_mem (hrad y hy_mem)
      have hgrad_le : ⟪P.euclideanGrad y, y⟫ ≤ M := hy_max hy_mem
      have hnorm_pos : 0 < ‖x t‖ := norm_pos_iff.mpr hxt
      have hnorm_lt : ‖x t‖ < 1 := by rwa [dist_zero_right] at hdist
      have hc_div_le_one : c / c₂ ≤ 1 :=
        ((div_le_iff₀ hc₂_pos).mpr (by linarith [(hbounds (x t)).2])).trans hnorm_lt.le
      have hrpow_exp : (c / c₂) ^ α ≤ (c / c₂) ^ (ν + 1) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hc_pos hc₂_pos) hc_div_le_one (le_max_left _ _)
      have hrpow_base : ((c₁ / c₂) * ‖x t‖) ^ α ≤ (c / c₂) ^ α := by
        refine Real.rpow_le_rpow (by positivity) ?_ hα_pos.le
        have hlow : c₁ * ‖x t‖ ≤ c := (hbounds (x t)).1
        calc (c₁ / c₂) * ‖x t‖ = (c₁ * ‖x t‖) / c₂ := by ring
          _ ≤ c / c₂ := div_le_div_of_nonneg_right hlow hc₂_pos.le
      have hc_rpow : κ * ‖x t‖ ^ α ≤ (m / M) * c ^ (ν + 1) := by
        have h1 : c ^ (ν + 1) = c₂ ^ (ν + 1) * (c / c₂) ^ (ν + 1) := by
          rw [Real.div_rpow hc_pos.le hc₂_pos.le]
          field_simp [(Real.rpow_pos_of_pos hc₂_pos _).ne']
        have h2 : ((c₁ / c₂) * ‖x t‖) ^ α = (c₁ / c₂) ^ α * ‖x t‖ ^ α :=
          Real.mul_rpow (div_nonneg hc₁_pos.le hc₂_pos.le) hnorm_pos.le
        have h3 : (c₁ / c₂) ^ α * ‖x t‖ ^ α ≤ (c / c₂) ^ (ν + 1) := by
          rw [← h2]; exact hrpow_base.trans hrpow_exp
        have h4 : c₂ ^ (ν + 1) * ((c₁ / c₂) ^ α * ‖x t‖ ^ α) ≤ c ^ (ν + 1) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hc₂_pos _).le
        have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg hm_pos.le hM_pos.le)
        have heq : (m / M) * (c₂ ^ (ν + 1) * ((c₁ / c₂) ^ α * ‖x t‖ ^ α)) = κ * ‖x t‖ ^ α := by
          dsimp only [κ]; ring
        linarith
      have hdiv_le : c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫ ≤
          -(m / M) * c ^ (ν + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hlie_le (Real.rpow_pos_of_pos hc_pos (ν + 1)).le
        have hpos_num : m * c ^ (ν + 1) ≤ -(c ^ (ν + 1) * polyLieDeriv P f y) := by linarith
        have hnonneg : 0 ≤ -(c ^ (ν + 1) * polyLieDeriv P f y) :=
          le_trans (mul_nonneg hm_pos.le (Real.rpow_pos_of_pos hc_pos (ν + 1)).le) hpos_num
        have hquot : (m * c ^ (ν + 1)) / M ≤
            (-(c ^ (ν + 1) * polyLieDeriv P f y)) / ⟪P.euclideanGrad y, y⟫ :=
          div_le_div₀ hnonneg hpos_num hgrad_pos hgrad_le
        have heq1 : (m * c ^ (ν + 1)) / M = (m / M) * c ^ (ν + 1) := by ring
        have heq2 : (-(c ^ (ν + 1) * polyLieDeriv P f y)) / ⟪P.euclideanGrad y, y⟫ =
            -(c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫) := by ring
        linarith
      simp only [γ₃, dist_zero_right]
      linarith

/-- **Main Theorem (Proposition 1 of `arXiv:2303.02185v1`, `main.tex` lines 99–101)**:
under `IsPosHomogeneousField ν f`, `ContinuousOn f (polyZeroSet P)`, `P.totalDegree ≤ p`,
`P(0) < 0`, star-convexity and boundedness of `polySublevelSet P`, radial transversality
`⟪∇P(y), y⟫ ≠ 0` on `{P = 0}`, and `IsStrictBoundaryCrossing P f`, the algebraic Lyapunov
function `τ = algebraicLyapunovFun p P` satisfies:
1. Degree-`1` positive homogeneity (`τ (r • x) = r * τ x` for `r > 0`) and linear norm sandwich
   bounds `c₁ * ‖x‖ ≤ τ x ≤ c₂ * ‖x‖`;
2. Strict negative time derivative
   `c' = c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫ < 0`
   along every nonzero trajectory state `x t ≠ 0`;
3. Monotone decrease along every global forward ODE solution and forward invariance of all
   sublevel sets `{x | τ x ≤ r}`;
4. Lyapunov stability (`ODE.IsLyapunovStableOn f univ 0`) and asymptotic stability
   (`ODE.IsAsympStableOn f univ 0`) of the origin. -/
theorem algebraicLyapunovFun_isLyapunov_of_homogeneous {ν : ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hf : IsPosHomogeneousField ν f)
    {p : ℕ} {P : MvPolynomial σ ℝ} (hf_cont : ContinuousOn f (polyZeroSet P))
    (hP : P.totalDegree ≤ p) (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0)
    (hcross : IsStrictBoundaryCrossing P f) :
    (∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ σ,
      algebraicLyapunovFun p P (r • x) = r * algebraicLyapunovFun p P x) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ σ,
      c₁ * ‖x‖ ≤ algebraicLyapunovFun p P x ∧ algebraicLyapunovFun p P x ≤ c₂ * ‖x‖) ∧
    (∀ x₀ : EuclideanSpace ℝ σ, ∀ x : ℝ → EuclideanSpace ℝ σ,
      ODE.IsGlobalForwardODESol f Set.univ x₀ x → ∀ t : ℝ, 0 ≤ t → x t ≠ 0 →
        let c := algebraicLyapunovFun p P (x t)
        let y := c⁻¹ • x t
        let c' := c ^ (ν + 1) * polyLieDeriv P f y / ⟪P.euclideanGrad y, y⟫
        HasDerivWithinAt (fun u ↦ algebraicLyapunovFun p P (x u)) c' (Ici 0) t ∧ c' < 0) ∧
    (∀ x₀ : EuclideanSpace ℝ σ, ∀ x : ℝ → EuclideanSpace ℝ σ,
      ODE.IsGlobalForwardODESol f Set.univ x₀ x →
        AntitoneOn (fun s ↦ algebraicLyapunovFun p P (x s)) (Ici 0)) ∧
    ODE.IsLyapunovStableOn f Set.univ (0 : EuclideanSpace ℝ σ) ∧
    ODE.IsAsympStableOn f Set.univ (0 : EuclideanSpace ℝ σ) := by
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  refine
    ⟨fun _ hr x ↦ hroot.algebraicLyapunovFun_smul hr x,
      exists_norm_bounds_algebraicLyapunovFun hP h0 hstar hbdd hrad,
      fun x₀ x hx t ht hxt ↦
        ⟨hasDerivWithinAt_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hx ht hxt,
          (algebraicLyapunovFun_deriv_along_odesol_neg (ν := ν) hP h0 hstar hbdd hrad hcross
            hxt).2⟩,
      fun x₀ x hx ↦ antitoneOn_algebraicLyapunovFun_along_odesol hf hP h0 hstar hbdd hrad hcross hx,
      isLyapunovStableOn_of_algebraicLyapunovFun hf hP h0 hstar hbdd hrad hcross,
      isAsympStableOn_of_algebraicLyapunovFun hf hf_cont hP h0 hstar hbdd hrad hcross⟩

end ImplicitDiffAndStability

end Papers.arxiv_2303_02185
