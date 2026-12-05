module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. S. C. Prentice, "Determining the Rolle function in Hermite interpolatory approximation by
solving an appropriate differential equation", arXiv:2303.04882 (2023-03-08),
https://arxiv.org/abs/2303.04882v1 (DOI: 10.17654/0972087126094; Far East J. Math. Sci. 143(5),
2026, 1623-1633). Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2303_04882.Applications
public import Papers.arxiv_2303_04882.ExampleBounds
public import Papers.arxiv_2303_04882.RolleExample
public import Papers.arxiv_2303_04882.SplineIntegration

/-!
# End-to-End Integration of the Hermite Rolle Differential Equation and Error Augmentation

This module integrates the general univariate osculatory Hermite interpolation and Rolle
differential equation theory (`Lagrange.hermiteInterpolant`,
`Papers.arxiv_2303_04882.IsHermiteRolleResidual`, `Papers.arxiv_2303_04882.rolleODEVectorField`,
`Papers.arxiv_2303_04882.exists_local_rolle_ode_solution`) with the Section 4 initial-value
problem branch analysis (`Papers.arxiv_2303_04882.exampleRolleFn`) and the Section 5 polynomial
least-squares, clamped cubic spline, and numerical integration error-augmentation results
(`Papers.arxiv_2303_04882.exampleRolleFourthDeriv`, `Papers.arxiv_2303_04882.exampleErrorTerm`,
`Papers.arxiv_2303_04882.exampleErrorPoly`, and `Papers.arxiv_2303_04882.SplineIntegration`) for
J. S. C. Prentice, `arXiv:2303.04882` (`arXiv:2303.04882v1`, 2023-03-08).

## Main declarations

* `Papers.arxiv_2303_04882.hermiteInterpolant_rolle_error_and_ode`: end-to-end general theorem
  for arbitrary $n \ge 1$, strictly increasing nodes $x : \mathrm{Fin}(n + 1) \to \mathbb{R}$, and
  $f \in C^{2n+3}(\mathbb{R})$, uniting the osculatory Hermite interpolant
  `Lagrange.hermiteInterpolant` (degree $\le 2n+1$, nodal value and derivative matching), the
  Cauchy--Rolle pointwise remainder formula, forward derivation of the Rolle ordinary differential
  equation, and backward initial-value problem residual reconstruction on node-free intervals.
* `Papers.arxiv_2303_04882.hermiteInterpolant_augmented_preservation`: general preservation of
  nodal values and first derivatives when adding `augmentedErrorTerm x Hξ` to
  `Lagrange.hermiteInterpolant`.
* `Papers.arxiv_2303_04882.example_local_rolle_ode_solution_witness`: unconditional non-vacuity
  witness instantiating `exists_local_rolle_ode_solution` on
  `(exampleNodes, exampleF, exampleH3Poly)` at `(xz := 1e-5, ξz := exampleRolleFn 1e-5)`.
* `Papers.arxiv_2303_04882.exampleRolleFourthDerivFn`,
  `Papers.arxiv_2303_04882.iteratedDeriv_four_exampleRolleFn_eq_exampleRolleFourthDeriv`,
  `Papers.arxiv_2303_04882.clampedCubicSpline_exampleRolleFourthDerivFn_eq`,
  `Papers.arxiv_2303_04882.clampedCubicSplineFn_exampleRolleFourthDerivFn_eq`: direct bridge
  proving that the composite fourth derivative $x \mapsto f^{(4)}(\xi(x))$ formed from
  `exampleRolleFn` agrees with the smooth Hermite--Genocchi function `exampleRolleFourthDeriv`
  across $[0, 3\pi/2]$ (and on an open neighborhood thereof), so their clamped cubic splines
  coincide identically on $\mathbb{R}$ for every strictly increasing partition of $[0, 3\pi/2]$.
* `Papers.arxiv_2303_04882.example_rolle_ivp_and_branch_summary`: end-to-end Section 4 summary
  uniting the cubic Hermite interpolant and $4 \times 4$ linear system, the two roots
  $\xi_1 \approx 0.9022$ and $\xi_2 \approx 3.0498$ at $x_z = 10^{-5}$, rejection of the lower ODE
  branch, and global existence, uniqueness, continuity, and ODE differentiability of
  `exampleRolleFn` on $[0, 3\pi/2]$.
* `Papers.arxiv_2303_04882.example_clamped_spline_augmentation_summary`: end-to-end Section 5.1
  and 5.2 clamped cubic spline summary directly on
  `x ↦ iteratedDeriv 4 exampleF (exampleRolleFn x)` over `uniformExampleGrid 100000`, establishing
  `IsClampedCubicSplineOn`, panelwise degree $\le 7$, preservation of all four Hermite endpoint
  conditions, uniform pointwise error $< 1.15 \times 10^{-16}$ (versus $> 7.039$ for $H_3$), and
  quadrature error $< 10^{-16}$ (versus $(0.72, 0.73)$ for $H_3$).
* `Papers.arxiv_2303_04882.example_least_squares_augmentation_summary`: end-to-end Section 5.1
  least-squares polynomial augmentation summary directly on
  `x ↦ iteratedDeriv 4 exampleF (exampleRolleFn x)` for every degree $d \in \mathbb{N}$ (including
  $d \in \{5, 7, 9, 11\}$), establishing unique continuous $L^2([0, 3\pi/2])$ and discrete
  least-squares polynomial fits, exact error degree $\deg(p) + 4$ for $p \ne 0$, preservation of
  all four Hermite conditions, and grid maximum error control via `discreteFitVariance`.

## Source correspondence

* Section 2 & Section 3 (`\label{interp prop f}`, and
  the general Rolle ODE): `Papers.arxiv_2303_04882.hermiteInterpolant_rolle_error_and_ode`,
  `Papers.arxiv_2303_04882.hermiteInterpolant_augmented_preservation`,
  `Papers.arxiv_2303_04882.example_local_rolle_ode_solution_witness`.
* Section 4 (`\label{DE example 1}`, root classification at $x_z = 10^{-5}$, branch rejection, and
  global Rolle function): `Papers.arxiv_2303_04882.example_rolle_ivp_and_branch_summary`.
* Section 5, Section 5.1, & Section 5.2 (Table 1 least-squares fits, clamped cubic spline error
  bound, preservation of `\label{interp prop f}` and `\label{interp prop f'}`, and numerical
  integration via `Papers.arxiv_2303_04882.SplineIntegration`):
  `Papers.arxiv_2303_04882.exampleRolleFourthDerivFn`,
  `Papers.arxiv_2303_04882.iteratedDeriv_four_exampleRolleFn_eq_exampleRolleFourthDeriv`,
  `Papers.arxiv_2303_04882.clampedCubicSpline_exampleRolleFourthDerivFn_eq`,
  `Papers.arxiv_2303_04882.clampedCubicSplineFn_exampleRolleFourthDerivFn_eq`,
  `Papers.arxiv_2303_04882.example_clamped_spline_augmentation_summary`,
  `Papers.arxiv_2303_04882.example_least_squares_augmentation_summary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04882

open Filter Function MeasureTheory Polynomial Set
open scoped ContDiff Matrix Nat NNReal Polynomial Topology

/-! ### 1. General End-to-End Hermite Interpolation, Cauchy--Rolle Error, and Rolle ODE -/

section GeneralIntegration

/-- **General Hermite interpolation, Cauchy--Rolle remainder, and Rolle ODE equivalence:**
for any $n \ge 1$, strictly increasing nodes $x : \mathrm{Fin}(n + 1) \to \mathbb{R}$, and
$f \in C^{2n+3}(\mathbb{R})$, let $H = \mathrm{hermiteInterpolant}(x, f \circ x, f' \circ x)$. Then:
1. $\deg(H) \le 2n + 1$, $H(x_k) = f(x_k)$, and $H'(x_k) = f'(x_k)$ for every $k$;
2. For every $t \in [x_0, x_n]$ there exists $\xi_t \in (x_0, x_n)$ such that
   $$f(t) - H(t) = \frac{f^{(2n+2)}(\xi_t)}{(2n+2)!}\prod_{k=0}^{n} (t - x_k)^2;$$
3. Any function $\xi : \mathbb{R} \to \mathbb{R}$ satisfying `IsHermiteRolleResidual x f H ξ` on a
   neighborhood of $t \notin \mathrm{range}(x)$ with derivative $\xi'$ at $t$ and
   $f^{(2n+3)}(\xi(t)) \ne 0$ satisfies $\xi' = \mathrm{rolleODEVectorField}(x, f, H, t, \xi(t))$;
4. Conversely, on any closed interval $[a, b]$ disjoint from $\mathrm{range}(x)$, any continuous
   curve $\xi$ solving the Rolle ODE on $(a, b)$ with $f^{(2n+3)}(\xi(t)) \ne 0$ that satisfies
   `IsHermiteRolleResidual` at one point $t_0 \in [a, b]$ satisfies `IsHermiteRolleResidual`
   throughout $[a, b]$. -/
theorem hermiteInterpolant_rolle_error_and_ode {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * n + 3) f) :
    let H := Lagrange.hermiteInterpolant x (f ∘ x) (deriv f ∘ x)
    H.natDegree ≤ 2 * n + 1 ∧
      (∀ k : Fin (n + 1), H.eval (x k) = f (x k)) ∧
      (∀ k : Fin (n + 1), H.derivative.eval (x k) = deriv f (x k)) ∧
      (∀ t ∈ Set.Icc (x 0) (x (Fin.last n)),
        ∃ ξ_t ∈ Set.Ioo (x 0) (x (Fin.last n)),
          f t - H.eval t =
            (iteratedDeriv (2 * n + 2) f ξ_t / ((2 * n + 2).factorial : ℝ)) *
              ∏ k : Fin (n + 1), (t - x k) ^ 2) ∧
      (∀ (ξ : ℝ → ℝ) (t ξ' : ℝ),
        t ∉ Set.range x →
        (∀ᶠ s in 𝓝 t, IsHermiteRolleResidual x f H ξ s) →
        HasDerivAt ξ ξ' t →
        iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0 →
        ξ' = rolleODEVectorField x f H t (ξ t)) ∧
      (∀ (ξ : ℝ → ℝ) (a b t₀ : ℝ),
        Disjoint (Set.Icc a b) (Set.range x) →
        t₀ ∈ Set.Icc a b →
        ContinuousOn ξ (Set.Icc a b) →
        (∀ t ∈ Set.Ioo a b, HasDerivAt ξ (rolleODEVectorField x f H t (ξ t)) t) →
        (∀ t ∈ Set.Ioo a b, iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0) →
        IsHermiteRolleResidual x f H ξ t₀ →
        ∀ t ∈ Set.Icc a b, IsHermiteRolleResidual x f H ξ t) := by
  intro H
  have hf2 : ContDiff ℝ (2 * n + 2) f :=
    hf.of_le (by exact_mod_cast Nat.le_succ (2 * n + 2))
  have hf1 : Differentiable ℝ f :=
    (hf.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * n + 3))).differentiable one_ne_zero
  refine ⟨Lagrange.natDegree_hermiteInterpolant_le x (f ∘ x) (deriv f ∘ x),
    fun k ↦ Lagrange.eval_hermiteInterpolant_at_node hx.injective (f ∘ x) (deriv f ∘ x) k,
    fun k ↦
      Lagrange.eval_derivative_hermiteInterpolant_at_node hx.injective (f ∘ x) (deriv f ∘ x) k,
    fun t ht ↦ Lagrange.exists_hermite_interp_error_eq_of_contDiff hn hx hf2 ht,
    fun ξ t ξ' ht hres hξ hf3 ↦
      hasDerivAt_rolle_eq_rolleODEVectorField_of_contDiffOn isOpen_univ hf.contDiffOn
        (Set.mem_univ (ξ t)) (hf1 t) hξ hres (eval_nodalPoly_ne_zero x ht) hf3,
    fun ξ a b t₀ hnode ht₀ hξ_cont hξ_ode hf3_ne hinit ↦
      isHermiteRolleResidual_of_ode_ivp hnode ht₀ isOpen_univ hf.contDiffOn (mapsTo_univ ξ _)
        hf.continuous.continuousOn (fun t _ ↦ hf1 t) hξ_cont hξ_ode hf3_ne hinit⟩

/-- **General Hermite preservation under error-term augmentation:** for pairwise distinct nodes
$x : \mathrm{Fin}(n + 1) \to \mathbb{R}$, any function $f : \mathbb{R} \to \mathbb{R}$, and
$H = \mathrm{hermiteInterpolant}(x, f \circ x, f' \circ x)$, adding
`augmentedErrorTerm x Hξ` preserves $f(x_k)$ at every node $x_k$ and preserves $f'(x_k)$ at every
node where $H_\xi$ is differentiable. -/
theorem hermiteInterpolant_augmented_preservation {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hinj : Function.Injective x) (f Hξ : ℝ → ℝ) (k : Fin (n + 1)) :
    let H := Lagrange.hermiteInterpolant x (f ∘ x) (deriv f ∘ x)
    H.eval (x k) + augmentedErrorTerm x Hξ (x k) = f (x k) ∧
      (DifferentiableAt ℝ Hξ (x k) →
        deriv (fun t ↦ H.eval t + augmentedErrorTerm x Hξ t) (x k) = deriv f (x k)) := by
  intro H
  have hval : H.eval (x k) = f (x k) :=
    Lagrange.eval_hermiteInterpolant_at_node hinj (f ∘ x) (deriv f ∘ x) k
  have hder : H.derivative.eval (x k) = deriv f (x k) :=
    Lagrange.eval_derivative_hermiteInterpolant_at_node hinj (f ∘ x) (deriv f ∘ x) k
  exact ⟨hermite_augmented_interp_eq Hξ k hval,
    fun hHξ ↦ deriv_hermite_augmented_at_node k hder hHξ⟩

/-- **Non-vacuity witness for local Picard--Lindelöf Rolle ODE solvability:** at
$x_z = 10^{-5}$ and $\xi_z = \xi(10^{-5}) \approx 3.0498$ for the Section 4 example
`(exampleNodes, exampleF, exampleH3Poly)`, there exist $\delta > 0$, $\rho > 0$, and a unique
local Picard--Lindelöf solution $\xi$ matching `exampleRolleFn 1e-5` at $10^{-5}$ and satisfying
`IsHermiteRolleResidual` on $[10^{-5} - \delta, 10^{-5} + \delta]$. -/
theorem example_local_rolle_ode_solution_witness :
    ∃ (δ : ℝ) (_ : 0 < δ) (ρ : ℝ≥0) (_ : 0 < ρ) (ξ : ℝ → ℝ),
      ξ 1e-5 = exampleRolleFn 1e-5 ∧
      MapsTo ξ (Set.Icc ((1e-5 : ℝ) - δ) (1e-5 + δ))
        (Metric.closedBall (exampleRolleFn 1e-5) ρ) ∧
      (∀ t ∈ Set.Icc ((1e-5 : ℝ) - δ) (1e-5 + δ),
        HasDerivWithinAt ξ
          (rolleODEVectorField exampleNodes exampleF exampleH3Poly t (ξ t))
          (Set.Icc ((1e-5 : ℝ) - δ) (1e-5 + δ)) t) ∧
      (∀ t ∈ Set.Icc ((1e-5 : ℝ) - δ) (1e-5 + δ),
        IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly ξ t) ∧
      (∀ ξ' : ℝ → ℝ,
        ContinuousOn ξ' (Set.Icc ((1e-5 : ℝ) - δ) (1e-5 + δ)) →
        (∀ t ∈ Set.Ioo ((1e-5 : ℝ) - δ) (1e-5 + δ),
          HasDerivAt ξ'
            (rolleODEVectorField exampleNodes exampleF exampleH3Poly t (ξ' t)) t) →
        (∀ t ∈ Set.Ioo ((1e-5 : ℝ) - δ) (1e-5 + δ),
          ξ' t ∈ Metric.closedBall (exampleRolleFn 1e-5) ρ) →
        ξ' 1e-5 = exampleRolleFn 1e-5 →
        Set.EqOn ξ' ξ (Set.Icc ((1e-5 : ℝ) - δ) (1e-5 + δ))) := by
  have hxz_icc : (1e-5 : ℝ) ∈ Set.Icc 0 exampleX1 :=
    ⟨by norm_num, (lt_trans (by norm_num) exampleX1_gt).le⟩
  have hxz_not_node : (1e-5 : ℝ) ∉ Set.range exampleNodes := by
    rintro ⟨k, hk⟩
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, exampleNodes_zero] at hk
      norm_num at hk
    · simp only [Fin.mk_one, Fin.isValue, exampleNodes_one] at hk
      linarith [exampleX1_gt]
  have hf3 : iteratedDeriv (2 * 1 + 3) exampleF (exampleRolleFn 1e-5) ≠ 0 := by
    rw [show 2 * 1 + 3 = 5 from rfl, iteratedDeriv_five_exampleF]
    have hmem := exampleRolleFn_mem_Ioo hxz_icc
    have hshift : exampleRolleFn 1e-5 + Real.pi / 4 =
        (exampleRolleFn 1e-5 - 3 * Real.pi / 4) + Real.pi := by ring
    have harg_hi : exampleRolleFn 1e-5 - 3 * Real.pi / 4 < Real.pi := by
      have hx1 : exampleRolleFn 1e-5 < 3 * Real.pi / 2 := by
        simpa [exampleX1_def] using hmem.2
      linarith [Real.pi_pos]
    have hsin_cos : Real.sin (exampleRolleFn 1e-5) + Real.cos (exampleRolleFn 1e-5) =
        Real.sqrt 2 * Real.sin (exampleRolleFn 1e-5 + Real.pi / 4) := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination
        -(Real.sin (exampleRolleFn 1e-5) + Real.cos (exampleRolleFn 1e-5)) * hsq / 2
    have hneg : Real.sin (exampleRolleFn 1e-5) + Real.cos (exampleRolleFn 1e-5) < 0 := by
      rw [hsin_cos, hshift, Real.sin_add_pi, mul_neg, neg_lt_zero]
      exact mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.1]) harg_hi)
    have hexp := Real.exp_pos (exampleRolleFn 1e-5)
    nlinarith
  have hinit_eq :
      ((2 * 1 + 2).factorial : ℝ) * (exampleF 1e-5 - exampleH3Poly.eval 1e-5) =
        iteratedDeriv (2 * 1 + 2) exampleF (exampleRolleFn 1e-5) *
          ((nodalPoly exampleNodes).eval 1e-5) ^ 2 :=
    (isHermiteRolleResidual_iff_cleared exampleNodes exampleF exampleH3Poly
      exampleRolleFn 1e-5).mp (isHermiteRolleResidual_exampleRolleFn hxz_icc)
  exact exists_local_rolle_ode_solution hxz_not_node isOpen_univ (Set.mem_univ _)
    (contDiff_exampleF.of_le le_top).contDiffOn isOpen_univ (Set.mem_univ _)
    (contDiff_exampleF.of_le le_top).contDiffOn hf3 hinit_eq

end GeneralIntegration

/-! ### 2. Direct Bridge Between `exampleRolleFn` and `exampleRolleFourthDeriv` -/

section RolleFourthDerivBridge

/-- The composite fourth-derivative target function $x \mapsto f^{(4)}(\xi(x))$ formed directly from
the globally acceptable Section 4 Rolle function `exampleRolleFn`. -/
noncomputable def exampleRolleFourthDerivFn (x : ℝ) : ℝ :=
  iteratedDeriv 4 exampleF (exampleRolleFn x)

theorem exampleRolleFourthDerivFn_def :
    exampleRolleFourthDerivFn = fun x ↦ iteratedDeriv 4 exampleF (exampleRolleFn x) := by
  rfl

@[simp, grind =]
theorem exampleRolleFourthDerivFn_apply (x : ℝ) :
    exampleRolleFourthDerivFn x = iteratedDeriv 4 exampleF (exampleRolleFn x) := by
  rfl

/-- On the entire closed interval $[0, 3\pi/2]$, the composite fourth derivative
$f^{(4)}(\xi(x))$ evaluated along `exampleRolleFn` coincides identically with the smooth
Hermite--Genocchi function `exampleRolleFourthDeriv`. -/
theorem iteratedDeriv_four_exampleRolleFn_eq_exampleRolleFourthDeriv :
    ∀ x ∈ Set.Icc 0 exampleX1,
      iteratedDeriv 4 exampleF (exampleRolleFn x) = exampleRolleFourthDeriv x := by
  intro x hx
  rw [iteratedDeriv_four_comp_exampleRolleFn_eq_hg hx, exampleRolleFourthDeriv_apply]

/-- `exampleRolleFourthDerivFn` agrees with `exampleRolleFourthDeriv` on $[0, 3\pi/2]$. -/
theorem eqOn_exampleRolleFourthDerivFn :
    Set.EqOn exampleRolleFourthDerivFn exampleRolleFourthDeriv (Set.Icc 0 exampleX1) :=
  fun x hx ↦ iteratedDeriv_four_exampleRolleFn_eq_exampleRolleFourthDeriv x hx

private lemma eventuallyEq_exampleRolleFourthDerivFn_nhds {x : ℝ}
    (hx : x ∈ Set.Icc 0 exampleX1) :
    exampleRolleFourthDerivFn =ᶠ[𝓝 x] exampleRolleFourthDeriv := by
  have hopen : IsOpen (exampleHGTarget ⁻¹'
      Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4))) :=
    isOpen_Ioo.preimage contDiff_exampleHGTarget.continuous
  filter_upwards [hopen.mem_nhds (exampleHGTarget_mem_Ioo hx)] with y hy
  have hy_mem : exampleHGTarget y ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)) :=
    hy
  have hchoose : exampleRolleFn y = (exists_mem_Ioo_exampleF_eq hy_mem).choose := by
    simp only [exampleRolleFn_def, dite_eq_left hy_mem]
  have hfy : exampleF (exampleRolleFn y) = exampleHGTarget y := by
    rw [hchoose]
    exact (exists_mem_Ioo_exampleF_eq hy_mem).choose_spec.2
  rw [exampleRolleFourthDerivFn_apply, iteratedDeriv_four_exampleF,
    show -4 * Real.exp (exampleRolleFn y) * Real.sin (exampleRolleFn y) =
      -4 * exampleF (exampleRolleFn y) by rw [exampleF_apply]; ring,
    hfy, exampleHGTarget_eq_neg_six_mul_hermiteGenocchi, exampleRolleFourthDeriv_apply]
  ring

/-- On $[0, 3\pi/2]$, `derivWithin` of `exampleRolleFourthDerivFn` within $[0, 3\pi/2]$ agrees with
`deriv exampleRolleFourthDeriv`. -/
theorem derivWithin_exampleRolleFourthDerivFn_eq {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    derivWithin exampleRolleFourthDerivFn (Set.Icc 0 exampleX1) x =
      deriv exampleRolleFourthDeriv x := by
  rw [derivWithin_congr eqOn_exampleRolleFourthDerivFn (eqOn_exampleRolleFourthDerivFn hx)]
  exact (contDiff_exampleRolleFourthDeriv.differentiable (by simp) x).derivWithin
    (uniqueDiffOn_Icc exampleX1_pos x hx)

/-- On $[0, 3\pi/2]$, the two-sided derivative `deriv exampleRolleFourthDerivFn` also agrees with
`deriv exampleRolleFourthDeriv` because `exampleRolleFourthDerivFn` coincides with
`exampleRolleFourthDeriv` on an open neighborhood of $[0, 3\pi/2]$. -/
theorem deriv_exampleRolleFourthDerivFn_eq {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    deriv exampleRolleFourthDerivFn x = deriv exampleRolleFourthDeriv x :=
  (eventuallyEq_exampleRolleFourthDerivFn_nhds hx).deriv_eq

/-- For every strictly increasing grid on $[0, 3\pi/2]$, the clamped cubic spline of
`exampleRolleFourthDerivFn` with endpoint slopes `derivWithin ... (Set.Icc 0 exampleX1)` equals
`NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv` identically on
$\mathbb{R}$. -/
theorem clampedCubicSpline_exampleRolleFourthDerivFn_eq {N : ℕ} {grid : Fin (N + 1) → ℝ}
    (hgrid : StrictMono grid) (h0 : grid 0 = 0) (hlast : grid (Fin.last N) = exampleX1) :
    NumericalAnalysis.clampedCubicSpline grid (exampleRolleFourthDerivFn ∘ grid)
      (derivWithin exampleRolleFourthDerivFn (Set.Icc 0 exampleX1) 0)
      (derivWithin exampleRolleFourthDerivFn (Set.Icc 0 exampleX1) exampleX1) =
      NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv := by
  have hcomp : exampleRolleFourthDerivFn ∘ grid = exampleRolleFourthDeriv ∘ grid := by
    ext k
    have hk : grid k ∈ Set.Icc 0 exampleX1 :=
      ⟨h0 ▸ hgrid.monotone (Fin.zero_le k), hlast ▸ hgrid.monotone (Fin.le_last k)⟩
    exact eqOn_exampleRolleFourthDerivFn hk
  have hd0 : derivWithin exampleRolleFourthDerivFn (Set.Icc 0 exampleX1) 0 =
      deriv exampleRolleFourthDeriv (grid 0) := by
    rw [h0]
    exact derivWithin_exampleRolleFourthDerivFn_eq (left_mem_Icc.mpr exampleX1_pos.le)
  have hdlast : derivWithin exampleRolleFourthDerivFn (Set.Icc 0 exampleX1) exampleX1 =
      deriv exampleRolleFourthDeriv (grid (Fin.last N)) := by
    rw [hlast]
    exact derivWithin_exampleRolleFourthDerivFn_eq (right_mem_Icc.mpr exampleX1_pos.le)
  rw [NumericalAnalysis.clampedCubicSplineFn_def, hcomp, hd0, hdlast]

/-- Companion identity showing `NumericalAnalysis.clampedCubicSplineFn grid` on
`exampleRolleFourthDerivFn` also equals `NumericalAnalysis.clampedCubicSplineFn grid` on
`exampleRolleFourthDeriv` identically on $\mathbb{R}$ for every strictly increasing grid on
$[0, 3\pi/2]$. -/
theorem clampedCubicSplineFn_exampleRolleFourthDerivFn_eq {N : ℕ} {grid : Fin (N + 1) → ℝ}
    (hgrid : StrictMono grid) (h0 : grid 0 = 0) (hlast : grid (Fin.last N) = exampleX1) :
    NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDerivFn =
      NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv := by
  have hcomp : exampleRolleFourthDerivFn ∘ grid = exampleRolleFourthDeriv ∘ grid := by
    ext k
    have hk : grid k ∈ Set.Icc 0 exampleX1 :=
      ⟨h0 ▸ hgrid.monotone (Fin.zero_le k), hlast ▸ hgrid.monotone (Fin.le_last k)⟩
    exact eqOn_exampleRolleFourthDerivFn hk
  have hd0 : deriv exampleRolleFourthDerivFn (grid 0) =
      deriv exampleRolleFourthDeriv (grid 0) := by
    rw [h0]
    exact deriv_exampleRolleFourthDerivFn_eq (left_mem_Icc.mpr exampleX1_pos.le)
  have hdlast : deriv exampleRolleFourthDerivFn (grid (Fin.last N)) =
      deriv exampleRolleFourthDeriv (grid (Fin.last N)) := by
    rw [hlast]
    exact deriv_exampleRolleFourthDerivFn_eq (right_mem_Icc.mpr exampleX1_pos.le)
  rw [NumericalAnalysis.clampedCubicSplineFn_def, NumericalAnalysis.clampedCubicSplineFn_def,
    hcomp, hd0, hdlast]

end RolleFourthDerivBridge

/-! ### 3. End-to-End Section 4 & Section 5 Headline Theorems on `exampleRolleFn` -/

section HeadlineSummaries

/-- **End-to-end Section 4 summary for $f(x) = e^x \sin x$ on $[0, 3\pi/2]$:**
1. `exampleH3Poly` equals `Lagrange.hermiteInterpolant` at $(0, 3\pi/2)$, and
   `![exampleA, exampleB, exampleC, exampleD]` (with $|a - (-2.8403)| < 5 \times 10^{-5}$ and
   $|b - 8.1595| < 5 \times 10^{-5}$) is the unique solution of the $4 \times 4$ cubic Hermite
   linear system;
2. At $x_z = 10^{-5}$, the Hermite Rolle residual equation in $[0, 3\pi/2]$ has exactly two roots
   $\xi_1 \in (0.9022, 0.90225)$ and $\xi_2 \in (3.0498, 3.04985)$, and the ODE branch starting at
   $\xi_1$ becomes strictly negative by $x = 2.75$ (violating $0 < \xi(x) < 3\pi/2$);
3. `exampleRolleFn` satisfies $|\xi(10^{-5}) - 3.0498| < 5 \times 10^{-5}$, maps $[0, 3\pi/2]$
   strictly into $(0, 3\pi/2)$, is continuous on $[0, 3\pi/2]$, solves `exampleODEVectorField` on
   $(0, 3\pi/2)$, satisfies `IsHermiteRolleResidual` across $[0, 3\pi/2]$, and is the unique
   continuous function on $[0, 3\pi/2]$ satisfying $0 < \xi(x) < 3\pi/2$ and
   `IsHermiteRolleResidual` on $(0, 3\pi/2)$. -/
theorem example_rolle_ivp_and_branch_summary :
    (exampleH3Poly =
      Lagrange.hermiteInterpolant exampleNodes
        (exampleF ∘ exampleNodes) (deriv exampleF ∘ exampleNodes) ∧
      |exampleA - (-2.8403 : ℝ)| < 5e-5 ∧
      |exampleB - (8.1595 : ℝ)| < 5e-5 ∧
      ∃! v : Fin 4 → ℝ,
        Lagrange.hermiteCubicMatrix (0 : ℝ) exampleX1 *ᵥ v =
          ![exampleF 0, exampleF exampleX1, deriv exampleF 0, deriv exampleF exampleX1]) ∧
    (∃ ξ₁ ∈ Set.Ioo (0.9022 : ℝ) 0.90225,
      ∃ ξ₂ ∈ Set.Ioo (3.0498 : ℝ) 3.04985,
        ∀ ξ ∈ Set.Icc 0 exampleX1,
          (exampleDelta 1e-5 = -(Real.exp ξ * Real.sin ξ / 6) * examplePolyB 1e-5 ↔
            ξ = ξ₁ ∨ ξ = ξ₂)) ∧
    (∃ ξ₁_br : ℝ → ℝ,
      ContinuousOn ξ₁_br (Set.Icc (1e-5 : ℝ) 2.75) ∧
      |ξ₁_br 1e-5 - 0.9022| < 5e-5 ∧
      (∀ x ∈ Set.Ioo (1e-5 : ℝ) 2.75, HasDerivAt ξ₁_br (exampleODEVectorField x (ξ₁_br x)) x) ∧
      (∀ x ∈ Set.Icc (1e-5 : ℝ) 2.75,
        IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly ξ₁_br x) ∧
      ξ₁_br 2.75 < 0) ∧
    (|exampleRolleFn 1e-5 - 3.0498| < 5e-5 ∧
      ContinuousOn exampleRolleFn (Set.Icc 0 exampleX1) ∧
      (∀ x ∈ Set.Icc 0 exampleX1, 0 < exampleRolleFn x ∧ exampleRolleFn x < exampleX1) ∧
      (∀ x ∈ Set.Ioo 0 exampleX1,
        HasDerivAt exampleRolleFn (exampleODEVectorField x (exampleRolleFn x)) x) ∧
      (∀ x ∈ Set.Icc 0 exampleX1,
        IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly exampleRolleFn x) ∧
      (∀ ζ : ℝ → ℝ,
        ContinuousOn ζ (Set.Icc 0 exampleX1) →
        (∀ x ∈ Set.Ioo 0 exampleX1, ζ x ∈ Set.Ioo 0 exampleX1) →
        (∀ x ∈ Set.Ioo 0 exampleX1,
          IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly ζ x) →
        Set.EqOn ζ exampleRolleFn (Set.Icc 0 exampleX1))) := by
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, _, _, _, _, _, _, hiff⟩ := example_xz_two_roots
  obtain ⟨ξ₁_br, hcont_br, _, hroot_br, hode_br, hres_br, hneg_br, _⟩ := example_rejected_branch
  exact ⟨⟨exampleH3Poly_eq_hermiteInterpolant, abs_exampleA_sub_lt, abs_exampleB_sub_lt,
      existsUnique_hermiteCubicMatrix_example⟩,
    ⟨ξ₁, hξ₁, ξ₂, hξ₂, hiff⟩,
    ⟨ξ₁_br, hcont_br, hroot_br, hode_br, hres_br, hneg_br⟩,
    ⟨abs_exampleRolleFn_at_xz_sub_lt, continuousOn_exampleRolleFn,
      fun _ hx ↦ exampleRolleFn_pos_and_lt hx,
      fun _ hx ↦ hasDerivAt_exampleRolleFn hx,
      fun _ hx ↦ isHermiteRolleResidual_exampleRolleFn hx,
      fun _ hcont hmem hres ↦ eqOn_exampleRolleFn_of_isHermiteRolleResidual hcont hmem hres⟩⟩

/-- **End-to-end Section 5.1 & 5.2 clamped cubic spline augmentation theorem on `exampleRolleFn`:**
let $S$ be the clamped cubic spline over `uniformExampleGrid 100000` interpolating
$x \mapsto f^{(4)}(\xi(x))$ (`exampleRolleFn`) with endpoint derivatives on $[0, 3\pi/2]$. Then:
1. `IsClampedCubicSplineOn` holds for $S$ on $[0, 3\pi/2]$;
2. On every subinterval of `uniformExampleGrid 100000`, `exampleH3 + exampleErrorTerm S` agrees
   with a polynomial of degree at most $7$;
3. `exampleH3 + exampleErrorTerm S` matches `exampleF` and `deriv exampleF` at both $0$ and
   $3\pi/2$;
4. For all $t \in [0, 3\pi/2]$, $|f(t) - (H_3(t) + E(t))| < 1.15 \times 10^{-16}$ (whereas the
   unaugmented cubic Hermite interpolant satisfies $|f(3.6785) - H_3(3.6785)| > 7.039$ and
   $\max_{[0, 3\pi/2]} |f - H_3| \le 7.05$);
5. The numerical integration error satisfies
   $\left|\int_0^{3\pi/2} f - \int_0^{3\pi/2} (H_3 + E)\right| < 10^{-16}$ (whereas
   $\left|\int_0^{3\pi/2} f - \int_0^{3\pi/2} H_3\right| \in (0.72, 0.73)$). -/
theorem example_clamped_spline_augmentation_summary :
    let grid := uniformExampleGrid 100000
    let u : ℝ → ℝ := fun x ↦ iteratedDeriv 4 exampleF (exampleRolleFn x)
    let S := NumericalAnalysis.clampedCubicSpline grid (fun k ↦ u (grid k))
      (derivWithin u (Set.Icc 0 exampleX1) 0)
      (derivWithin u (Set.Icc 0 exampleX1) exampleX1)
    NumericalAnalysis.IsClampedCubicSplineOn grid (fun k ↦ u (grid k))
        (derivWithin u (Set.Icc 0 exampleX1) 0)
        (derivWithin u (Set.Icc 0 exampleX1) exampleX1) S ∧
      (∀ i : Fin 100000, ∃ Q : ℝ[X], Q.natDegree ≤ 7 ∧
        ∀ t ∈ Set.Icc (grid i.castSucc) (grid i.succ),
          exampleH3 t + exampleErrorTerm S t = Q.eval t) ∧
      (exampleH3 0 + exampleErrorTerm S 0 = exampleF 0 ∧
        exampleH3 exampleX1 + exampleErrorTerm S exampleX1 = exampleF exampleX1 ∧
        deriv (fun t ↦ exampleH3 t + exampleErrorTerm S t) 0 = deriv exampleF 0 ∧
        deriv (fun t ↦ exampleH3 t + exampleErrorTerm S t) exampleX1 = deriv exampleF exampleX1) ∧
      ((∀ t ∈ Set.Icc 0 exampleX1,
          |exampleF t - (exampleH3 t + exampleErrorTerm S t)| < 1.15e-16) ∧
        7.039 < |exampleDelta 3.6785| ∧
        ∀ t ∈ Set.Icc 0 exampleX1, |exampleDelta t| ≤ 7.05) ∧
      (|(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
          ∫ x in (0 : ℝ)..exampleX1, (exampleH3 x + exampleErrorTerm S x)| < 1e-16 ∧
        |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
          ∫ x in (0 : ℝ)..exampleX1, exampleH3 x| ∈ Set.Ioo (0.72 : ℝ) 0.73) := by
  intro grid u S
  have hN : 1 ≤ (100000 : ℕ) := by omega
  have hmono : StrictMono grid := strictMono_uniformExampleGrid hN
  have h0 : grid 0 = 0 := uniformExampleGrid_zero 100000
  have hlast : grid (Fin.last 100000) = exampleX1 := uniformExampleGrid_last hN
  have hS_eq : S = NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv :=
    clampedCubicSpline_exampleRolleFourthDerivFn_eq hmono h0 hlast
  refine ⟨NumericalAnalysis.isClampedCubicSplineOn_clampedCubicSpline hN hmono _ _ _, ?_, ?_, ?_,
    ?_⟩
  · intro i
    rw [hS_eq]
    exact exists_poly_natDegree_le_seven_exampleH3_add_errorTerm_spline hN hmono
      exampleRolleFourthDeriv i
  · rw [hS_eq]
    exact ⟨exampleH3_add_splineErrorTerm_zero grid exampleRolleFourthDeriv,
      exampleH3_add_splineErrorTerm_right grid exampleRolleFourthDeriv,
      deriv_exampleH3_add_splineErrorTerm_zero hN hmono exampleRolleFourthDeriv,
      deriv_exampleH3_add_splineErrorTerm_right hN hmono exampleRolleFourthDeriv⟩
  · rw [hS_eq]
    exact ⟨fun _ ht ↦ abs_exampleF_sub_exampleH3_add_uniformSplineErrorTerm_lt ht,
      abs_exampleDelta_max_lower, abs_exampleDelta_le_on_Icc⟩
  · rw [hS_eq]
    exact ⟨abs_integral_exampleF_sub_uniformSplineAugmented_lt.1,
      abs_integral_exampleF_sub_exampleH3_mem_Ioo⟩

/-- **End-to-end Section 5.1 least-squares polynomial augmentation theorem on `exampleRolleFn`:**
for every degree $d \in \mathbb{N}$ (including $d \in \{5, 7, 9, 11\}$ in Table 1) and the Rolle
fourth-derivative function $u(x) = f^{(4)}(\xi(x))$ (`exampleRolleFn`):
1. There exists a unique polynomial $p \in \mathbb{R}[X]$ of degree $\le d$ minimizing the
   continuous $L^2([0, 3\pi/2])$ squared error $\int_0^{3\pi/2} (f^{(4)}(\xi(x)) - p(x))^2\,dx$,
   and for any grid `nodes : Fin M → ℝ` there exists a polynomial of degree $\le d$ minimizing
   `discreteFitVariance nodes u`;
2. For any nonzero polynomial $p \in \mathbb{R}[X]$, both `exampleErrorPoly p` and
   `exampleH3Poly + exampleErrorPoly p` have exact degree `p.natDegree + 4`;
3. For every polynomial $p \in \mathbb{R}[X]$, `exampleH3Poly + exampleErrorPoly p` preserves all
   four Hermite interpolation conditions at $0$ and $3\pi/2$ and integrates exactly via
   `polyAntideriv`;
4. On any grid `nodes : Fin M → ℝ` (`0 < M`) in $[0, 3\pi/2]$, the discrete maximum approximation
   error is bounded by $\frac{(3\pi/2)^4}{384}\,M\,V$, where $V$ is the discrete goodness-of-fit
   variance `discreteFitVariance` against $x \mapsto f^{(4)}(\xi(x))$. -/
theorem example_least_squares_augmentation_summary (d : ℕ) :
    let u : ℝ → ℝ := fun x ↦ iteratedDeriv 4 exampleF (exampleRolleFn x)
    (∃! p : ℝ[X], p.natDegree ≤ d ∧
      ∀ q : ℝ[X], q.natDegree ≤ d →
        ∫ x in (0 : ℝ)..exampleX1, (u x - p.eval x) ^ 2 ≤
          ∫ x in (0 : ℝ)..exampleX1, (u x - q.eval x) ^ 2) ∧
    (∀ {M : ℕ} (nodes : Fin M → ℝ),
      ∃ p : ℝ[X], p.natDegree ≤ d ∧
        ∀ q : ℝ[X], q.natDegree ≤ d →
          discreteFitVariance nodes u (fun t ↦ p.eval t) ≤
            discreteFitVariance nodes u (fun t ↦ q.eval t)) ∧
    (∀ p : ℝ[X],
      (p ≠ 0 →
        (exampleErrorPoly p).natDegree = p.natDegree + 4 ∧
          (exampleH3Poly + exampleErrorPoly p).natDegree = p.natDegree + 4) ∧
      ((exampleH3Poly + exampleErrorPoly p).eval 0 = exampleF 0 ∧
        (exampleH3Poly + exampleErrorPoly p).eval exampleX1 = exampleF exampleX1 ∧
        (exampleH3Poly + exampleErrorPoly p).derivative.eval 0 = deriv exampleF 0 ∧
        (exampleH3Poly + exampleErrorPoly p).derivative.eval exampleX1 =
          deriv exampleF exampleX1) ∧
      ∫ x in (0 : ℝ)..exampleX1, (exampleH3Poly + exampleErrorPoly p).eval x =
        (polyAntideriv (exampleH3Poly + exampleErrorPoly p)).eval exampleX1) ∧
    (∀ {M : ℕ} (hM : 0 < M) {nodes : Fin M → ℝ},
      (∀ i : Fin M, nodes i ∈ Set.Icc 0 exampleX1) →
      ∀ p : ℝ[X],
        discreteGridMaxError hM nodes exampleF
            (fun t ↦ (exampleH3Poly + exampleErrorPoly p).eval t) ≤
          (exampleX1 ^ 4 / 384) * (M : ℝ) *
            discreteFitVariance nodes u (fun t ↦ p.eval t)) := by
  intro u
  refine ⟨existsUnique_l2LeastSquares_poly_of_natDegree_le d
      contDiffOn_exampleRolleFn_iteratedDeriv4.continuousOn,
    fun nodes ↦ exists_discreteLeastSquares_poly_of_natDegree_le nodes u d,
    fun p ↦ ⟨fun hp ↦ ⟨natDegree_exampleErrorPoly_eq hp,
        natDegree_exampleH3Poly_add_exampleErrorPoly_eq hp⟩,
      hermite_conditions_exampleH3Poly_add_exampleErrorPoly p,
      integral_exampleH3Poly_add_exampleErrorPoly_eq p⟩,
    ?_⟩
  intro M hM nodes hnodes p
  have heval : (fun t ↦ (exampleH3Poly + exampleErrorPoly p).eval t) =
      fun t ↦ exampleH3 t + exampleErrorTerm (fun s ↦ p.eval s) t := by
    ext t
    rw [Polynomial.eval_add, exampleH3Poly_eval, eval_exampleErrorPoly]
  have hres : ∀ i,
      IsHermiteRolleResidual ![0, exampleX1] exampleF exampleH3Poly exampleRolleFn (nodes i) :=
    fun i ↦ exampleNodes_def ▸ isHermiteRolleResidual_exampleRolleFn (hnodes i)
  rw [heval]
  exact discreteGridMaxError_le_discreteFitVariance_of_isHermiteRolleResidual hM hnodes hres
    (fun s ↦ p.eval s)

end HeadlineSummaries

end Papers.arxiv_2303_04882
