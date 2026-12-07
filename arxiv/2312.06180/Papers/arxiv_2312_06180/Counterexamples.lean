module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06180.Preliminaries

import Papers.arxiv_2312_06180.MatrixMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real-Carrier Counterexamples for Statement and Formula Discrepancies

Provides self-contained counterexamples and algebraic identities on canonical `TimeVaryingDAE`,
`auxiliaryODEMatrix`, `weightedAuxiliaryJacobian`, `TimeVaryingObserver`, and `Matrix.lpLogNorm`
carriers for the five statement and formula discrepancies in `arXiv:2312.06180v1`, proved under
standard Lean axioms:

1. **Converse of contraction vs. variational UGES**: smooth index-1 DAE
   `prop1CounterexampleDAE` with unique global solutions and variational UGES
   (`exists_isSolution_prop1CounterexampleDAE`, `isVariationalUGES_prop1CounterexampleDAE`), yet
   not globally contracting (`not_isContracting_prop1CounterexampleDAE`).
2. **Chain-rule formula for $\frac{\mathrm{d}}{\mathrm{d}t}(\partial g / \partial z)$**: smooth
   index-1 DAE `auxDerivSignCounterexampleDAE` ($\dot{w} = 0$,
   $0 = e^z - e^{-t}$) separating true derivative $-e^{-t}$ from $+e^{-t}$ on line 596
   (`deriv_jacGz_ne_printed_auxDerivSignCounterexampleDAE`,
   `not_residual_ode_of_printed_dF_auxDerivSignCounterexampleDAE`).
3. **Same-time condition-number hypothesis on $M(t)$**:
   `thm1WeightCounterexampleDAE` ($\dot{w} = 0$, $0 = -z$) with $M(t) = e^{-2t} I_2$ satisfies
   $\|M(t)^{-1}\|_q \|M(t)\|_q = 1$ and $\mu_q(J_M(t)) = -2$
   (`thm1WeightCounterexample_weightedJacobian_lpLogNorm`), yet is not contracting
   (`not_isContracting_thm1WeightCounterexampleDAE`).
4. **Differential Riccati congruence and rate factor**:
   proves $M^\top (J_M^\top + J_M) M = A_{\mathrm{aux}}^\top P + P A_{\mathrm{aux}} + \dot{P}$
   (`riccati_congruence_weightedAuxiliaryJacobian`) and gives a $1 \oplus 1$ example
   (`riccati_factor_counterexample`) with $A_{\mathrm{aux}}^\top P + P A_{\mathrm{aux}} \le -P$
   while $\mu_2(J_M) = -3/4 > -1$.
5. **Initial output-sensitivity bound in Corollary IV.4**:
   `cor4CounterexampleObserver` ($\dot{w}_1 = -2 w_1$, $\dot{w}_2 = -2 w_2$, $z = w_2^3$,
   innovation $l = (\hat{z} - z, 0)$) has $C^\infty$ global flow, constant weighted auxiliary
   Jacobian at $\gamma = 6, M = I_3$ with $\mu_1(J_M) = -2$
   (`cor4CounterexampleObserver_weightedJacobian_lpLogNorm`), and globally $\ell^1$-contracting
   observer DAE (`isContracting_cor4CounterexampleObserver`), yet fails exponential state tracking
   from $w(t_0)$ alone (`not_isObserver_cor4CounterexampleObserver`).

## Main declarations

* `Papers.arxiv_2312_06180.prop1Psi0`, `Papers.arxiv_2312_06180.prop1Psi1`,
  `Papers.arxiv_2312_06180.prop1CounterexampleDAE`,
  `Papers.arxiv_2312_06180.contDiff_prop1CounterexampleDAE`,
  `Papers.arxiv_2312_06180.isIndexOne_prop1CounterexampleDAE`,
  `Papers.arxiv_2312_06180.isSolution_prop1CounterexampleDAE`,
  `Papers.arxiv_2312_06180.isSolution_prop1CounterexampleDAE_iff`,
  `Papers.arxiv_2312_06180.exists_isSolution_prop1CounterexampleDAE`,
  `Papers.arxiv_2312_06180.isVariationalUGES_prop1CounterexampleDAE`,
  `Papers.arxiv_2312_06180.not_isContracting_prop1CounterexampleDAE`.
* `Papers.arxiv_2312_06180.auxDerivSignCounterexampleDAE`,
  `Papers.arxiv_2312_06180.contDiff_auxDerivSignCounterexampleDAE`,
  `Papers.arxiv_2312_06180.isIndexOne_auxDerivSignCounterexampleDAE`,
  `Papers.arxiv_2312_06180.isSolution_auxDerivSignCounterexampleDAE_iff`,
  `Papers.arxiv_2312_06180.deriv_jacGz_ne_printed_auxDerivSignCounterexampleDAE`,
  `Papers.arxiv_2312_06180.not_residual_ode_of_printed_dF_auxDerivSignCounterexampleDAE`.
* `Papers.arxiv_2312_06180.thm1WeightCounterexampleDAE`,
  `Papers.arxiv_2312_06180.contDiff_thm1WeightCounterexampleDAE`,
  `Papers.arxiv_2312_06180.isIndexOne_thm1WeightCounterexampleDAE`,
  `Papers.arxiv_2312_06180.isSolution_thm1WeightCounterexampleDAE_iff`,
  `Papers.arxiv_2312_06180.thm1WeightCounterexample_weightedJacobian_lpLogNorm`,
  `Papers.arxiv_2312_06180.not_isContracting_thm1WeightCounterexampleDAE`.
* `Papers.arxiv_2312_06180.riccati_congruence_weightedAuxiliaryJacobian`,
  `Papers.arxiv_2312_06180.riccati_factor_counterexample`.
* `Papers.arxiv_2312_06180.cor4CounterexamplePlant`,
  `Papers.arxiv_2312_06180.cor4CounterexampleObserver`,
  `Papers.arxiv_2312_06180.contDiff_cor4CounterexampleObserver`,
  `Papers.arxiv_2312_06180.cor4CounterexampleObserver_weightedJacobian_lpLogNorm`,
  `Papers.arxiv_2312_06180.isContracting_cor4CounterexampleObserver`,
  `Papers.arxiv_2312_06180.not_isObserver_cor4CounterexampleObserver`.

## Source correspondence

* `ieeecolor.tex` (`arXiv:2312.06180v1`):
  - Proposition III.1 (lines 232–234; proof lines 236–553) ↔
    `prop1Psi0`, `prop1Psi1`, `prop1CounterexampleDAE`, `contDiff_prop1CounterexampleDAE`,
    `isIndexOne_prop1CounterexampleDAE`, `isSolution_prop1CounterexampleDAE`,
    `isSolution_prop1CounterexampleDAE_iff`, `exists_isSolution_prop1CounterexampleDAE`,
    `isVariationalUGES_prop1CounterexampleDAE`, `not_isContracting_prop1CounterexampleDAE`.
  - Auxiliary ODE chain-rule (Eq. (28), lines 588–615, line 596) ↔
    `auxDerivSignCounterexampleDAE`, `contDiff_auxDerivSignCounterexampleDAE`,
    `isIndexOne_auxDerivSignCounterexampleDAE`, `isSolution_auxDerivSignCounterexampleDAE_iff`,
    `deriv_jacGz_ne_printed_auxDerivSignCounterexampleDAE`,
    `not_residual_ode_of_printed_dF_auxDerivSignCounterexampleDAE`.
  - Theorem III.4 and Coppel back-transformation (lines 772–888) ↔
    `thm1WeightCounterexampleDAE`, `contDiff_thm1WeightCounterexampleDAE`,
    `isIndexOne_thm1WeightCounterexampleDAE`, `isSolution_thm1WeightCounterexampleDAE_iff`,
    `thm1WeightCounterexample_weightedJacobian_lpLogNorm`,
    `not_isContracting_thm1WeightCounterexampleDAE`.
  - Remark III.5 (lines 891–911; Example IV.5, lines 1188–1200) ↔
    `riccati_congruence_weightedAuxiliaryJacobian`, `riccati_factor_counterexample`.
  - Corollary IV.4 (lines 1135–1137) ↔
    `cor4CounterexamplePlant`, `cor4CounterexampleObserver`, `contDiff_cor4CounterexampleObserver`,
    `cor4CounterexampleObserver_weightedJacobian_lpLogNorm`,
    `isContracting_cor4CounterexampleObserver`, `not_isObserver_cor4CounterexampleObserver`.

## Formalization Notes

See `README.md#formalization-notes` for full details on
`ieeecolor.tex` (`arXiv:2312.06180v1`):
1. Proposition III.1 (lines 232–234): recovering global contraction from
   variational UGES requires a uniform initial Lipschitz bound on $w_0 \mapsto z_0(w_0)$ at $t_0$
   (e.g. uniform boundedness of $(\partial g / \partial z)^{-1}(\partial g / \partial w)$).
2. Auxiliary ODE display (Eq. (28), line 596): differentiating $g(t, w(t), z(t)) = 0$ gives
   $\dot{z} = -g_z^{-1}(g_t + g_w f)$, so the third term of
   $\frac{\mathrm{d}}{\mathrm{d}t}(\partial g / \partial z)$ is $-g_{zz} g_z^{-1}(g_t + g_w f)$
   rather than $+g_{zz} g_z^{-1}(g_t - g_w f)$.
3. Theorem III.4 (line 783) and Eq. (43) (lines 856–875): pulling Coppel
   decay back through $p(t) = M(t)\mathrm{col}(\xi_\gamma(t), \nu_\gamma(t))$ involves the two-time
   ratio $\|M(t)^{-1}\|_q \|M(t_0)\|_q$ rather than the same-time product
   $\|M(t)^{-1}\|_q \|M(t)\|_q$.
4. Remark III.5 (Eq. (44), lines 896–906): the lower blocks of $A_{\mathrm{aux}}$ carry minus
   signs ($-F^{-1}C$, $-F^{-1}D$), and $\mu_2(J_M(t)) \le -\beta$ corresponds under congruence by
   $M(t)$ to right-hand side $-2\beta P(t)$ rather than $-\beta P(t)$.
5. Corollary IV.4 (lines 1135–1137): converting joint observer DAE
   contraction into pure state tracking $\|\hat{w}(t) - w(t)\|_q \le c e^{-\alpha t}
   \|\hat{w}(t_0) - w(t_0)\|_q$ requires a uniform initial output sensitivity bound on
   $\partial h / \partial w(t_0, \cdot)$.
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Private calculus and matrix helpers -/

private lemma toMatrix'_fderiv_eq {n m : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (hF : ∀ i : Fin m,
      HasFDerivAt (fun y ↦ F y i)
        (∑ j : Fin n, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x) :
    LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap = M := by
  rw [(hasFDerivAt_pi.mpr hF).fderiv]
  ext i k; simp [LinearMap.toMatrix'_apply, Pi.single_apply]

private lemma hasFDerivAt_comp_proj {n : ℕ} {φ : ℝ → ℝ} {dφ : ℝ}
    {x : Fin n → ℝ} (j : Fin n) (hφ : HasDerivAt φ dφ (x j)) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ φ (y j))
      (dφ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt (x := x)
  exact (hφ.comp_hasFDerivAt x hproj).congr_fderiv (by ext; simp)

private lemma hasFDerivAt_fin1 {g : (Fin 1 → ℝ) → ℝ} {φ : ℝ → ℝ} {d : ℝ} {x : Fin 1 → ℝ}
    (hg : ∀ y, g y = φ (y 0)) (hφ : HasDerivAt φ d (x 0)) :
    HasFDerivAt g
      (∑ j : Fin 1, d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) j) x := by
  rw [funext hg]
  exact (hasFDerivAt_comp_proj 0 hφ).congr_fderiv (by ext; simp)

private lemma inv_matrix_fin_one {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ = Matrix.of fun _ _ ↦ c⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, mul_inv_cancel₀ hc]

private lemma inv_one_matrix {I : Type*} [Fintype I] [DecidableEq I] :
    (1 : Matrix I I ℝ)⁻¹ = 1 := by
  exact Matrix.inv_eq_right_inv (mul_one (1 : Matrix I I ℝ))

private lemma eq_const_of_hasDerivAt_zero_Ici {Φ : ℝ → ℝ} {t₀ : ℝ}
    (hderiv : ∀ s ≥ t₀, HasDerivAt Φ 0 s) {t : ℝ} (ht : t ≥ t₀) :
    Φ t = Φ t₀ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · have hcont : ContinuousOn Φ (Icc t₀ t) := fun s hs ↦
      (hderiv s hs.1).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Ioo t₀ t, HasDerivAt Φ (deriv Φ s) s := fun s hs ↦ by
      have hd := hderiv s hs.1.le; rwa [hd.deriv]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (deriv Φ) hlt hcont hdiff
    rw [(hderiv c hc.1.le).deriv, eq_comm, div_eq_zero_iff] at hslope
    exact hslope.elim sub_eq_zero.mp fun hne ↦ absurd hne (sub_ne_zero.mpr hlt.ne')

private lemma exp_mul_eq_init_of_hasDerivAt_neg {u : ℝ → ℝ} (h : ∀ s ≥ 0, HasDerivAt u (-u s) s)
    {t : ℝ} (ht : t ≥ 0) :
    Real.exp t * u t = u 0 := by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp s * u s
  have hΦ : ∀ s ≥ 0, HasDerivAt Φ 0 s := fun s hs ↦
    ((Real.hasDerivAt_exp s).mul (h s hs)).congr_deriv (by ring)
  simpa [Φ] using eq_const_of_hasDerivAt_zero_Ici hΦ ht

private lemma norm_toLpCLM_smul_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {c : ℝ} (hc : 0 ≤ c) :
    ‖Matrix.toLpCLM q (c • (1 : Matrix I I ℝ))‖ = c := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have : Nontrivial (WithLp q (I → ℝ)) := ⟨0, WithLp.toLp q (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp q (I → ℝ) ↦ x.ofLp i₀) h)⟩
  have hid : (1 : WithLp q (I → ℝ) →L[ℝ] WithLp q (I → ℝ)) = ContinuousLinearMap.id ℝ _ := rfl
  rw [Matrix.toLpCLM_smul, Matrix.toLpCLM_one, norm_smul, hid, ContinuousLinearMap.norm_id,
    Real.norm_of_nonneg hc, mul_one]

/-! ### 1. Discrepancy 1: Proposition III.1 -/

/-- Auxiliary smooth profile $\psi_0(x) = x\sin x + \cos x - 1$ satisfying $\psi_0'(x) = x\cos x$
and $\psi_0(2\pi k) = 0$ for all $k \in \mathbb{N}$. -/
noncomputable def prop1Psi0 (x : ℝ) : ℝ :=
  x * Real.sin x + Real.cos x - 1

/-- Definitional unfolding of `prop1Psi0`. -/
theorem prop1Psi0_def : prop1Psi0 = fun x ↦ x * Real.sin x + Real.cos x - 1 := by rfl

/-- Auxiliary smooth profile
$\psi_1(x) = \frac{1}{4}x^2 + \frac{x}{4}\sin(2x) + \frac{1}{8}\cos(2x) - \frac{1}{8}$ satisfying
$\psi_1'(x) = x\cos^2 x$ and $\psi_1(2\pi k) = \pi^2 k^2$ for all $k \in \mathbb{N}$. -/
noncomputable def prop1Psi1 (x : ℝ) : ℝ :=
  x ^ 2 / 4 + (x / 4) * Real.sin (2 * x) + (1 / 8 : ℝ) * Real.cos (2 * x) - 1 / 8

/-- Definitional unfolding of `prop1Psi1`. -/
theorem prop1Psi1_def :
    prop1Psi1 =
      fun x ↦ x ^ 2 / 4 + (x / 4) * Real.sin (2 * x) + (1 / 8 : ℝ) * Real.cos (2 * x) - 1 / 8 := by
  rfl

private lemma hasDerivAt_prop1Psi0 (x : ℝ) : HasDerivAt prop1Psi0 (x * Real.cos x) x := by
  rw [prop1Psi0_def]
  exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).add
    (Real.hasDerivAt_cos x) |>.sub_const 1).congr_deriv (by ring)

private lemma hasDerivAt_prop1Psi1 (x : ℝ) : HasDerivAt prop1Psi1 (x * Real.cos x ^ 2) x := by
  rw [prop1Psi1_def]
  have h1 := (hasDerivAt_pow 2 x).div_const 4
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) x := (hasDerivAt_id' x).const_mul 2
  have h2 := (((hasDerivAt_id' x).div_const 4).mul hlin.sin).congr_deriv
    (by ring : (1 : ℝ) / 4 * Real.sin (2 * x) + x / 4 * (Real.cos (2 * x) * (2 * 1)) =
      (1 / 4 : ℝ) * Real.sin (2 * x) + (x / 2) * Real.cos (2 * x))
  refine (((h1.add h2).add (hlin.cos.const_mul (1 / 8 : ℝ))).sub_const (1 / 8 : ℝ)).congr_deriv ?_
  rw [Real.cos_two_mul]; ring

private lemma prop1Psi0_two_pi_mul_nat (k : ℕ) : prop1Psi0 (2 * Real.pi * (k : ℝ)) = 0 := by
  rw [prop1Psi0_def]; dsimp only
  have harg : 2 * Real.pi * (k : ℝ) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_zero, Real.cos_zero]
  ring

private lemma prop1Psi1_two_pi_mul_nat (k : ℕ) :
    prop1Psi1 (2 * Real.pi * (k : ℝ)) = Real.pi ^ 2 * (k : ℝ) ^ 2 := by
  rw [prop1Psi1_def]; dsimp only
  have harg2 : 2 * (2 * Real.pi * (k : ℝ)) = 0 + ((2 * k : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg2, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_zero, Real.cos_zero]
  ring

/-- Smooth scalar index-1 time-varying DAE
$\dot{w} = -w$, $0 = e^{-3t/2}\psi_0(e^t w) + (e^{-t/2} - e^{-3t/2})\psi_1(e^t w) - z$, whose
variational DAE system is uniformly globally exponentially stable while the nonlinear DAE fails to
be globally contracting on $[0, \infty)$. -/
noncomputable def prop1CounterexampleDAE : TimeVaryingDAE (Fin 1) (Fin 1) where
  f _ w _ _ := -w 0
  g t w z _ :=
    Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 (Real.exp t * w 0) +
      (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
        prop1Psi1 (Real.exp t * w 0) - z 0

/-- Definitional unfolding of `prop1CounterexampleDAE`. -/
theorem prop1CounterexampleDAE_def :
    prop1CounterexampleDAE =
      { f := fun _ w _ _ ↦ -w 0
        g := fun t w z _ ↦
          Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 (Real.exp t * w 0) +
            (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
              prop1Psi1 (Real.exp t * w 0) - z 0 } := by rfl

@[simp, grind =]
theorem prop1CounterexampleDAE_f (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    prop1CounterexampleDAE.f t w z i = -w 0 := by rfl

@[simp, grind =]
theorem prop1CounterexampleDAE_g (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    prop1CounterexampleDAE.g t w z i =
      Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 (Real.exp t * w 0) +
        (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
          prop1Psi1 (Real.exp t * w 0) - z 0 := by rfl

/-- Both $f$ and $g$ of `prop1CounterexampleDAE` are $C^\infty$ smooth on
$\mathbb{R} \times \mathbb{R}^1 \times \mathbb{R}^1$. -/
theorem contDiff_prop1CounterexampleDAE :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (prop1CounterexampleDAE.f x.1 x.2.1 x.2.2,
          prop1CounterexampleDAE.g x.1 x.2.1 x.2.2)) := by
  rw [prop1CounterexampleDAE_def, prop1Psi0_def, prop1Psi1_def]; fun_prop

private lemma jacFw_prop1CounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    prop1CounterexampleDAE.jacFw t w z = Matrix.of fun _ _ ↦ (-1 : ℝ) := by
  rw [TimeVaryingDAE.jacFw_def]
  exact toMatrix'_fderiv_eq fun i ↦
    hasFDerivAt_fin1 (φ := fun s ↦ -s) (fun y ↦ prop1CounterexampleDAE_f t y z i)
      (hasDerivAt_id' (w 0)).fun_neg

private lemma jacFz_prop1CounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    prop1CounterexampleDAE.jacFz t w z = 0 := by
  rw [TimeVaryingDAE.jacFz_def]
  exact toMatrix'_fderiv_eq fun _ ↦ (hasFDerivAt_const (-w 0) z).congr_fderiv (by ext; simp)

private lemma jacGz_prop1CounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    prop1CounterexampleDAE.jacGz t w z = Matrix.of fun _ _ ↦ (-1 : ℝ) := by
  rw [TimeVaryingDAE.jacGz_def]
  refine toMatrix'_fderiv_eq fun i ↦ hasFDerivAt_fin1
    (φ := fun s ↦
      Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 (Real.exp t * w 0) +
        (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
          prop1Psi1 (Real.exp t * w 0) - s)
    (fun y ↦ prop1CounterexampleDAE_g t w y i) ?_
  exact ((hasDerivAt_const (z 0) _).sub (hasDerivAt_id' (z 0))).congr_deriv
    (by change _ = (-1 : ℝ); ring)

private lemma jacGw_prop1CounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    prop1CounterexampleDAE.jacGw t w z =
      Matrix.of fun _ _ ↦
        Real.exp t *
          (Real.exp (-(3 / 2 : ℝ) * t) * ((Real.exp t * w 0) * Real.cos (Real.exp t * w 0)) +
            (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
              ((Real.exp t * w 0) * Real.cos (Real.exp t * w 0) ^ 2)) := by
  rw [TimeVaryingDAE.jacGw_def]
  refine toMatrix'_fderiv_eq fun i ↦ hasFDerivAt_fin1
    (φ := fun s ↦
      Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 (Real.exp t * s) +
        (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
          prop1Psi1 (Real.exp t * s) - z 0)
    (fun y ↦ prop1CounterexampleDAE_g t y z i) ?_
  set u : ℝ := Real.exp t * w 0
  have hmul : HasDerivAt (fun x : ℝ ↦ Real.exp t * x) (Real.exp t) (w 0) :=
    ((hasDerivAt_id' (w 0)).const_mul (Real.exp t)).congr_deriv (mul_one _)
  have hd0 := (hasDerivAt_prop1Psi0 u).comp (w 0) hmul
  have hd1 := (hasDerivAt_prop1Psi1 u).comp (w 0) hmul
  refine (((hd0.const_mul _).add (hd1.const_mul _)).sub_const (z 0)).congr_deriv ?_
  change _ = Real.exp t *
    (Real.exp (-(3 / 2 : ℝ) * t) * (u * Real.cos u) +
      (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) * (u * Real.cos u ^ 2))
  ring

/-- `prop1CounterexampleDAE` satisfies the global index-1 condition (`jacGz = -1` everywhere). -/
theorem isIndexOne_prop1CounterexampleDAE : prop1CounterexampleDAE.IsIndexOne := by
  rw [TimeVaryingDAE.isIndexOne_iff]
  intro t _ w z; rw [jacGz_prop1CounterexampleDAE]; simp

/-- Explicit global solution of `prop1CounterexampleDAE` on $[0, \infty)$ for any initial
differential value $w_0 \in \mathbb{R}$. -/
theorem isSolution_prop1CounterexampleDAE (w₀ : ℝ) :
    prop1CounterexampleDAE.IsSolution 0
      (fun t _ ↦ w₀ * Real.exp (-t))
      (fun t _ ↦
        Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 w₀ +
          (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) * prop1Psi1 w₀) := by
  rw [TimeVaryingDAE.isSolution_iff]
  intro t _
  refine ⟨hasDerivAt_pi.mpr fun _ ↦ ?_, ?_⟩
  · exact ((((hasDerivAt_id' t).fun_neg).exp).const_mul w₀).congr_deriv
      (by rw [prop1CounterexampleDAE_f]; ring)
  · ext i
    have hexp : Real.exp t * (w₀ * Real.exp (-t)) = w₀ := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simp only [prop1CounterexampleDAE_g, Pi.zero_apply, hexp]; ring

/-- Exact global characterization of solutions of `prop1CounterexampleDAE` on $[0, \infty)$:
$(w, z)$ solves `prop1CounterexampleDAE` on $[0, \infty)$ if and only if $\dot{w}(0) = -w(0)$ and,
for all $t \ge 0$, $w(t)_0 = w(0)_0 e^{-t}$ and
$z(t)_0 = e^{-3t/2}\psi_0(w(0)_0) + (e^{-t/2} - e^{-3t/2})\psi_1(w(0)_0)$. -/
theorem isSolution_prop1CounterexampleDAE_iff (w z : ℝ → Fin 1 → ℝ) :
    prop1CounterexampleDAE.IsSolution 0 w z ↔
      HasDerivAt w (prop1CounterexampleDAE.f 0 (w 0) (z 0)) 0 ∧
      ∀ t ≥ 0,
        w t 0 = w 0 0 * Real.exp (-t) ∧
        z t 0 =
          Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 (w 0 0) +
            (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) * prop1Psi1 (w 0 0) := by
  rw [TimeVaryingDAE.isSolution_iff]
  constructor
  · intro hsol
    refine ⟨(hsol 0 le_rfl).1, fun t ht ↦ ?_⟩
    have hw_deriv : ∀ s ≥ 0, HasDerivAt (fun r ↦ w r 0) (-w s 0) s := fun s hs ↦ by
      simpa using hasDerivAt_pi.mp (hsol s hs).1 0
    have hexp_w : Real.exp t * w t 0 = w 0 0 := exp_mul_eq_init_of_hasDerivAt_neg hw_deriv ht
    have hw_eq : w t 0 = w 0 0 * Real.exp (-t) := by
      calc w t 0 = Real.exp (-t) * (Real.exp t * w t 0) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = w 0 0 * Real.exp (-t) := by rw [hexp_w, mul_comm]
    have hg := congrFun (hsol t ht).2 0
    simp only [prop1CounterexampleDAE_g, Pi.zero_apply] at hg
    rw [hexp_w] at hg
    exact ⟨hw_eq, by linarith⟩
  · rintro ⟨hd0, htraj⟩ t ht
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact hd0
      · let w_exp : ℝ → Fin 1 → ℝ := fun s _ ↦ w 0 0 * Real.exp (-s)
        have hd_exp : HasDerivAt w_exp (prop1CounterexampleDAE.f t (w t) (z t)) t := by
          refine hasDerivAt_pi.mpr fun _ ↦ ?_
          refine ((((hasDerivAt_id' t).fun_neg).exp).const_mul (w 0 0)).congr_deriv ?_
          rw [prop1CounterexampleDAE_f, (htraj t ht).1]; ring
        have hev : w =ᶠ[𝓝 t] w_exp := by
          filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s)
          ext i; rw [Subsingleton.elim i 0]; exact (htraj s hs.le).1
        exact hd_exp.congr_of_eventuallyEq hev
    · ext i; rw [Subsingleton.elim i 0]
      have hexp_w : Real.exp t * w t 0 = w 0 0 := by
        rw [(htraj t ht).1, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      simp only [prop1CounterexampleDAE_g, Pi.zero_apply, hexp_w, (htraj t ht).2]; ring

/-- Every admissible initial condition $(w_0, z_0)$ of `prop1CounterexampleDAE` at $t_0 = 0$ admits
a global solution on $[0, \infty)$, and solutions on $[0, \infty)$ are uniquely determined by
$w(0)$. -/
theorem exists_isSolution_prop1CounterexampleDAE (w₀ z₀ : Fin 1 → ℝ)
    (hadm : prop1CounterexampleDAE.IsAdmissibleInit 0 w₀ z₀) :
    (∃ w z, w 0 = w₀ ∧ z 0 = z₀ ∧ prop1CounterexampleDAE.IsSolution 0 w z) ∧
    (∀ w₁ z₁ w₂ z₂,
      prop1CounterexampleDAE.IsSolution 0 w₁ z₁ →
      prop1CounterexampleDAE.IsSolution 0 w₂ z₂ →
      w₁ 0 = w₂ 0 → ∀ t ≥ 0, w₁ t = w₂ t ∧ z₁ t = z₂ t) := by
  refine ⟨?_, ?_⟩
  · rw [TimeVaryingDAE.isAdmissibleInit_iff] at hadm
    have hz₀ : z₀ 0 = prop1Psi0 (w₀ 0) := by
      have hg := congrFun hadm 0
      simp only [prop1CounterexampleDAE_g, Pi.zero_apply] at hg; norm_num at hg; linarith
    refine ⟨fun t _ ↦ w₀ 0 * Real.exp (-t),
      fun t _ ↦
        Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 (w₀ 0) +
          (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) * prop1Psi1 (w₀ 0),
      by ext i; rw [Subsingleton.elim i 0]; simp,
      by ext i; rw [Subsingleton.elim i 0]; simp [hz₀],
      isSolution_prop1CounterexampleDAE (w₀ 0)⟩
  · intro w₁ z₁ w₂ z₂ h₁ h₂ hw0 t ht
    have ht₁ := ((isSolution_prop1CounterexampleDAE_iff w₁ z₁).mp h₁).2 t ht
    have ht₂ := ((isSolution_prop1CounterexampleDAE_iff w₂ z₂).mp h₂).2 t ht
    have hw00 : w₁ 0 0 = w₂ 0 0 := congrFun hw0 0
    exact ⟨by ext i; rw [Subsingleton.elim i 0, ht₁.1, ht₂.1, hw00],
      by ext i; rw [Subsingleton.elim i 0, ht₁.2, ht₂.2, hw00]⟩

/-- The variational DAE system of `prop1CounterexampleDAE` is uniformly globally exponentially
stable (`IsVariationalUGES p 0`) with constants $c = 1$ and $\alpha = 1/2$ for every
$1 \le p \le \infty$. -/
theorem isVariationalUGES_prop1CounterexampleDAE (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    prop1CounterexampleDAE.IsVariationalUGES p 0 := by
  rw [TimeVaryingDAE.isVariationalUGES_iff]
  refine ⟨1, zero_lt_one, 1 / 2, by norm_num, fun w z hwz ξ ν hξν t ht ↦ ?_⟩
  rw [TimeVaryingDAE.isVariationalSolutionAlong_iff, isVariationalDAESolution_iff] at hξν
  have hw_traj := ((isSolution_prop1CounterexampleDAE_iff w z).mp hwz).2
  have hexp_w : ∀ s ≥ 0, Real.exp s * w s 0 = w 0 0 := fun s hs ↦ by
    rw [(hw_traj s hs).1, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hξ_deriv : ∀ s ≥ 0, HasDerivAt (fun r ↦ ξ r 0) (-ξ s 0) s := fun s hs ↦ by
    have hd := hasDerivAt_pi.mp (hξν s hs).1 0
    rw [jacFw_prop1CounterexampleDAE, jacFz_prop1CounterexampleDAE] at hd
    exact hd.congr_deriv (by simp [mulVec, dotProduct])
  have hexp_ξ : Real.exp t * ξ t 0 = ξ 0 0 := exp_mul_eq_init_of_hasDerivAt_neg hξ_deriv ht
  have hξ_eq : ξ t 0 = ξ 0 0 * Real.exp (-t) := by
    calc ξ t 0 = Real.exp (-t) * (Real.exp t * ξ t 0) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = ξ 0 0 * Real.exp (-t) := by rw [hexp_ξ, mul_comm]
  have halg : ∀ s ≥ 0,
      ν s 0 =
        (Real.exp s * ξ s 0) *
          (Real.exp (-(3 / 2 : ℝ) * s) * (w 0 0 * Real.cos (w 0 0)) +
            (Real.exp (-(1 / 2 : ℝ) * s) - Real.exp (-(3 / 2 : ℝ) * s)) *
              (w 0 0 * Real.cos (w 0 0) ^ 2)) := fun s hs ↦ by
    have h0 := congrFun (hξν s hs).2 0
    rw [jacGw_prop1CounterexampleDAE, jacGz_prop1CounterexampleDAE] at h0
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      hexp_w s hs] at h0
    linarith
  have hν0 : ν 0 0 = ξ 0 0 * (w 0 0 * Real.cos (w 0 0)) := by
    have h0 := halg 0 le_rfl; norm_num at h0; linarith
  have hνt : ν t 0 =
      Real.exp (-(3 / 2 : ℝ) * t) * ν 0 0 +
        (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
          (ν 0 0 * Real.cos (w 0 0)) := by
    rw [halg t ht, hexp_ξ, hν0]; ring
  have hξ_bound : ∀ i : Fin 1, |ξ t i| ≤ |(Real.exp (-(1 / 2 : ℝ) * t) • ξ 0) i| := fun i ↦ by
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, hξ_eq, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos (-t)), abs_of_pos (Real.exp_pos (-(1 / 2 : ℝ) * t))]
    nlinarith [abs_nonneg (ξ 0 0), Real.exp_le_exp.mpr (by linarith : -t ≤ -(1 / 2 : ℝ) * t)]
  have hν_bound : ∀ j : Fin 1, |ν t j| ≤ |(Real.exp (-(1 / 2 : ℝ) * t) • ν 0) j| := fun j ↦ by
    rw [Subsingleton.elim j 0, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (Real.exp_pos (-(1 / 2 : ℝ) * t)), hνt]
    have he3_nn : 0 ≤ Real.exp (-(3 / 2 : ℝ) * t) := (Real.exp_pos _).le
    have hdiff_nn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    have hcos_le : |Real.cos (w 0 0)| ≤ 1 := Real.abs_cos_le_one (w 0 0)
    calc |Real.exp (-(3 / 2 : ℝ) * t) * ν 0 0 +
            (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
              (ν 0 0 * Real.cos (w 0 0))|
      _ ≤ |Real.exp (-(3 / 2 : ℝ) * t) * ν 0 0| +
            |(Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
              (ν 0 0 * Real.cos (w 0 0))| := abs_add_le _ _
      _ = Real.exp (-(3 / 2 : ℝ) * t) * |ν 0 0| +
            (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) *
              (|ν 0 0| * |Real.cos (w 0 0)|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg he3_nn, abs_of_nonneg hdiff_nn]
      _ ≤ Real.exp (-(3 / 2 : ℝ) * t) * |ν 0 0| +
            (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) * (|ν 0 0| * 1) := by
          gcongr
      _ = Real.exp (-(1 / 2 : ℝ) * t) * |ν 0 0| := by ring
  have hmono := norm_toLp_sumElim_mono p hξ_bound hν_bound
  have hsmul : WithLp.toLp p (Sum.elim (Real.exp (-(1 / 2 : ℝ) * t) • ξ 0)
      (Real.exp (-(1 / 2 : ℝ) * t) • ν 0)) =
      Real.exp (-(1 / 2 : ℝ) * t) • WithLp.toLp p (Sum.elim (ξ 0) (ν 0)) := by
    ext (i | j) <;> simp
  rw [hsmul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hmono
  simpa [one_mul, neg_div] using hmono

/-- Despite satisfying `IsVariationalUGES p 0`, `prop1CounterexampleDAE` is **not** contracting on
$[0, \infty)$ (`¬ IsContracting p 0`) for any $1 \le p \le \infty$. -/
theorem not_isContracting_prop1CounterexampleDAE (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ prop1CounterexampleDAE.IsContracting p 0 := by
  rw [TimeVaryingDAE.isContracting_iff]
  rintro ⟨c, hc, α, hα, hbound⟩
  let wSol (a t : ℝ) : Fin 1 → ℝ := fun _ ↦ a * Real.exp (-t)
  let zSol (a t : ℝ) : Fin 1 → ℝ := fun _ ↦
    Real.exp (-(3 / 2 : ℝ) * t) * prop1Psi0 a +
      (Real.exp (-(1 / 2 : ℝ) * t) - Real.exp (-(3 / 2 : ℝ) * t)) * prop1Psi1 a
  let x₀ : WithLp p (Fin 1 ⊕ Fin 1 → ℝ) :=
    WithLp.toLp p (Sum.elim (fun _ : Fin 1 ↦ -2 * Real.pi) (0 : Fin 1 → ℝ))
  let C₀ : ℝ := c * Real.exp (-α * 1) * ‖x₀‖
  let δ : ℝ := (Real.exp (-(1 / 2 : ℝ)) - Real.exp (-(3 / 2 : ℝ))) * Real.pi ^ 2
  have hδ_pos : 0 < δ :=
    mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (sq_pos_of_pos Real.pi_pos)
  obtain ⟨k, hk⟩ := exists_nat_gt (C₀ / δ)
  let a₁ : ℝ := 2 * Real.pi * (k : ℝ)
  let a₂ : ℝ := 2 * Real.pi * (((k + 1 : ℕ) : ℝ))
  have hle : ‖WithLp.toLp p (Sum.elim (wSol a₁ 1 - wSol a₂ 1) (zSol a₁ 1 - zSol a₂ 1))‖ ≤
      c * Real.exp (-α * 1) *
        ‖WithLp.toLp p (Sum.elim (wSol a₁ 0 - wSol a₂ 0) (zSol a₁ 0 - zSol a₂ 0))‖ :=
    hbound _ _ _ _ (isSolution_prop1CounterexampleDAE a₁)
      (isSolution_prop1CounterexampleDAE a₂) 1 zero_le_one
  have hinit_eq : Sum.elim (wSol a₁ 0 - wSol a₂ 0) (zSol a₁ 0 - zSol a₂ 0) =
      Sum.elim (fun _ : Fin 1 ↦ -2 * Real.pi) (0 : Fin 1 → ℝ) := by
    ext (i | j)
    · simp only [wSol, Sum.elim_inl, Pi.sub_apply, neg_zero, Real.exp_zero, mul_one, a₁, a₂]
      push_cast; ring
    · simp only [zSol, Sum.elim_inr, Pi.zero_apply, mul_zero, Real.exp_zero, sub_self, zero_mul,
        add_zero, a₁, a₂, prop1Psi0_two_pi_mul_nat]
  have hcoord := PiLp.norm_apply_le
    (WithLp.toLp p (Sum.elim (wSol a₁ 1 - wSol a₂ 1) (zSol a₁ 1 - zSol a₂ 1))) (Sum.inr 0)
  have hval : |zSol a₁ 1 0 - zSol a₂ 1 0| = δ * (2 * (k : ℝ) + 1) := by
    have hdiff : zSol a₁ 1 0 - zSol a₂ 1 0 = -(δ * (2 * (k : ℝ) + 1)) := by
      simp only [zSol, a₁, a₂, prop1Psi0_two_pi_mul_nat, prop1Psi1_two_pi_mul_nat, mul_zero,
        zero_add, mul_one, δ]
      push_cast; ring
    rw [hdiff, abs_neg, abs_of_pos (mul_pos hδ_pos (by positivity))]
  simp only [Sum.elim_inr, Pi.sub_apply, Real.norm_eq_abs, hval] at hcoord
  rw [hinit_eq] at hle
  nlinarith [(div_lt_iff₀ hδ_pos).mp hk, Nat.cast_nonneg (α := ℝ) k, hcoord.trans hle]

/-! ### 2. Discrepancy 2: Auxiliary ODE total derivative of $\partial g / \partial z$
(Eq. (28), line 596) -/

/-- Smooth scalar index-1 time-varying DAE $\dot{w} = 0$, $0 = e^z - e^{-t}$, separating the true
trajectory time derivative $\frac{\mathrm{d}}{\mathrm{d}t}\bigl(\frac{\partial g}{\partial z}\bigr)$
from the chain-rule candidate with reversed signs inside $\dot{z}$. -/
noncomputable def auxDerivSignCounterexampleDAE : TimeVaryingDAE (Fin 1) (Fin 1) where
  f _ _ _ _ := 0
  g t _ z _ := Real.exp (z 0) - Real.exp (-t)

/-- Definitional unfolding of `auxDerivSignCounterexampleDAE`. -/
theorem auxDerivSignCounterexampleDAE_def :
    auxDerivSignCounterexampleDAE =
      { f := fun _ _ _ _ ↦ 0, g := fun t _ z _ ↦ Real.exp (z 0) - Real.exp (-t) } := by rfl

@[simp, grind =]
theorem auxDerivSignCounterexampleDAE_f (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    auxDerivSignCounterexampleDAE.f t w z i = 0 := by rfl

@[simp, grind =]
theorem auxDerivSignCounterexampleDAE_g (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    auxDerivSignCounterexampleDAE.g t w z i = Real.exp (z 0) - Real.exp (-t) := by rfl

/-- Both $f$ and $g$ of `auxDerivSignCounterexampleDAE` are $C^\infty$ smooth on
$\mathbb{R} \times \mathbb{R}^1 \times \mathbb{R}^1$. -/
theorem contDiff_auxDerivSignCounterexampleDAE :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (auxDerivSignCounterexampleDAE.f x.1 x.2.1 x.2.2,
          auxDerivSignCounterexampleDAE.g x.1 x.2.1 x.2.2)) := by
  rw [auxDerivSignCounterexampleDAE_def]; fun_prop

private lemma jacGz_auxDerivSignCounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    auxDerivSignCounterexampleDAE.jacGz t w z = Matrix.of fun _ _ ↦ Real.exp (z 0) := by
  rw [TimeVaryingDAE.jacGz_def]
  exact toMatrix'_fderiv_eq fun i ↦
    hasFDerivAt_fin1 (φ := fun s ↦ Real.exp s - Real.exp (-t))
      (fun y ↦ auxDerivSignCounterexampleDAE_g t w y i)
      ((Real.hasDerivAt_exp (z 0)).sub_const (Real.exp (-t)))

private lemma jacGw_auxDerivSignCounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    auxDerivSignCounterexampleDAE.jacGw t w z = 0 := by
  rw [TimeVaryingDAE.jacGw_def]
  exact toMatrix'_fderiv_eq fun _ ↦
    (hasFDerivAt_const (Real.exp (z 0) - Real.exp (-t)) w).congr_fderiv (by ext; simp)

private lemma jacGt_auxDerivSignCounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    auxDerivSignCounterexampleDAE.jacGt t w z = fun _ ↦ Real.exp (-t) := by
  rw [TimeVaryingDAE.jacGt_def]
  refine (hasDerivAt_pi.mpr fun _ ↦ ?_).deriv
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    (((hasDerivAt_id' t).fun_neg).exp).congr_deriv (by ring)
  exact ((hasDerivAt_const t (Real.exp (z 0))).sub hexp).congr_deriv (by ring)

/-- `auxDerivSignCounterexampleDAE` satisfies the global index-1 condition (`jacGz = e^{z_0} > 0`
everywhere). -/
theorem isIndexOne_auxDerivSignCounterexampleDAE : auxDerivSignCounterexampleDAE.IsIndexOne := by
  rw [TimeVaryingDAE.isIndexOne_iff]
  intro t _ w z; rw [jacGz_auxDerivSignCounterexampleDAE]; simp [(Real.exp_pos (z 0)).ne']

/-- Exact global characterization of solutions of `auxDerivSignCounterexampleDAE` on $[0, \infty)$:
$(w, z)$ solves `auxDerivSignCounterexampleDAE` on $[0, \infty)$ if and only if $\dot{w}(0) = 0$
and $w(t) = w(0)$, $z(t)_0 = -t$ for all $t \ge 0$. -/
theorem isSolution_auxDerivSignCounterexampleDAE_iff (w z : ℝ → Fin 1 → ℝ) :
    auxDerivSignCounterexampleDAE.IsSolution 0 w z ↔
      HasDerivAt w 0 0 ∧ ∀ t ≥ 0, w t = w 0 ∧ z t 0 = -t := by
  rw [TimeVaryingDAE.isSolution_iff]
  constructor
  · intro hsol
    refine ⟨(hsol 0 le_rfl).1, fun t ht ↦ ⟨?_, ?_⟩⟩
    · ext i; rw [Subsingleton.elim i 0]
      exact eq_const_of_hasDerivAt_zero_Ici
        (fun s hs ↦ by simpa using hasDerivAt_pi.mp (hsol s hs).1 0) ht
    · have hg := congrFun (hsol t ht).2 0
      simp only [auxDerivSignCounterexampleDAE_g, Pi.zero_apply, sub_eq_zero] at hg
      exact Real.exp_injective hg
  · rintro ⟨hd0, htraj⟩ t ht
    refine ⟨?_, by ext i; rw [Subsingleton.elim i 0]; simp [(htraj t ht).2]⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hd0
    · have hev : w =ᶠ[𝓝 t] fun _ ↦ w 0 := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s)
        exact (htraj s hs.le).1
      exact (hasDerivAt_const t (w 0)).congr_of_eventuallyEq hev

/-- Along the global solution $w(t) = 0$, $z(t)_0 = -t$ of `auxDerivSignCounterexampleDAE`, the
exact time derivative $\frac{\mathrm{d}}{\mathrm{d}t}\bigl(\frac{\partial g}{\partial z}\bigr)$
equals $-e^{-t}$ for every $t \ge 0$, whereas the candidate formula
$g_{zt} + g_{wz} f + g_{zz} g_z^{-1} (g_t - g_w f)$ evaluates to $+e^{-t} \ne -e^{-t}$. -/
theorem deriv_jacGz_ne_printed_auxDerivSignCounterexampleDAE :
    let w : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let z : ℝ → Fin 1 → ℝ := fun t _ ↦ -t
    auxDerivSignCounterexampleDAE.IsSolution 0 w z ∧
    ∀ t ≥ 0,
      let g_zt := deriv (fun s ↦ (auxDerivSignCounterexampleDAE.jacGz s (w t) (z t)) 0 0) t
      let g_wz_f := deriv (fun x ↦
          (auxDerivSignCounterexampleDAE.jacGz t (fun _ ↦ x) (z t)) 0 0) (w t 0) *
        auxDerivSignCounterexampleDAE.f t (w t) (z t) 0
      let g_zz := deriv (fun y ↦
          (auxDerivSignCounterexampleDAE.jacGz t (w t) (fun _ ↦ y)) 0 0) (z t 0)
      let inv_gz := ((auxDerivSignCounterexampleDAE.jacGz t (w t) (z t))⁻¹) 0 0
      let g_t := auxDerivSignCounterexampleDAE.jacGt t (w t) (z t) 0
      let gw_f := (auxDerivSignCounterexampleDAE.jacGw t (w t) (z t) *ᵥ
        auxDerivSignCounterexampleDAE.f t (w t) (z t)) 0
      let printed := g_zt + g_wz_f + g_zz * inv_gz * (g_t - gw_f)
      HasDerivAt (fun s ↦ (auxDerivSignCounterexampleDAE.jacGz s (w s) (z s)) 0 0)
        (-Real.exp (-t)) t ∧
      printed = Real.exp (-t) ∧
      deriv (fun s ↦ (auxDerivSignCounterexampleDAE.jacGz s (w s) (z s)) 0 0) t ≠ printed := by
  dsimp only
  refine ⟨(isSolution_auxDerivSignCounterexampleDAE_iff _ _).mpr
    ⟨hasDerivAt_const 0 _, fun _ _ ↦ ⟨rfl, rfl⟩⟩, fun t _ ↦ ?_⟩
  let sys := auxDerivSignCounterexampleDAE
  have htrue : HasDerivAt (fun s ↦ (sys.jacGz s (fun _ ↦ 0) (fun _ ↦ -s)) 0 0)
      (-Real.exp (-t)) t := by
    have hfun : (fun s ↦ (sys.jacGz s (fun _ ↦ 0) (fun _ ↦ -s)) 0 0) = fun s ↦ Real.exp (-s) := by
      ext s; rw [jacGz_auxDerivSignCounterexampleDAE]; rfl
    rw [hfun]; exact (((hasDerivAt_id' t).fun_neg).exp).congr_deriv (by ring)
  have hgzt : deriv (fun s ↦ (sys.jacGz s (fun _ ↦ 0) (fun _ ↦ -t)) 0 0) t = 0 := by
    have hfun : (fun s ↦ (sys.jacGz s (fun _ ↦ 0) (fun _ ↦ -t)) 0 0) = fun _ ↦ Real.exp (-t) := by
      ext s; rw [jacGz_auxDerivSignCounterexampleDAE]; rfl
    rw [hfun, deriv_const]
  have hgzz : deriv (fun y ↦ (sys.jacGz t (fun _ ↦ 0) (fun _ ↦ y)) 0 0) (-t) = Real.exp (-t) := by
    have hfun : (fun y ↦ (sys.jacGz t (fun _ ↦ 0) (fun _ ↦ y)) 0 0) = Real.exp := by
      ext y; rw [jacGz_auxDerivSignCounterexampleDAE]; rfl
    rw [hfun]; exact (Real.hasDerivAt_exp (-t)).deriv
  have hinv : ((sys.jacGz t (fun _ ↦ 0) (fun _ ↦ -t))⁻¹) 0 0 = (Real.exp (-t))⁻¹ := by
    rw [jacGz_auxDerivSignCounterexampleDAE, inv_matrix_fin_one (Real.exp_pos (-t)).ne']; rfl
  have hgt : sys.jacGt t (fun _ ↦ 0) (fun _ ↦ -t) 0 = Real.exp (-t) := by
    rw [jacGt_auxDerivSignCounterexampleDAE]
  have hgw := jacGw_auxDerivSignCounterexampleDAE t (fun _ ↦ 0) (fun _ ↦ -t)
  have hprinted :
      deriv (fun s ↦ (sys.jacGz s (fun _ ↦ 0) (fun _ ↦ -t)) 0 0) t +
        deriv (fun x ↦ (sys.jacGz t (fun _ ↦ x) (fun _ ↦ -t)) 0 0) 0 *
          sys.f t (fun _ ↦ 0) (fun _ ↦ -t) 0 +
        deriv (fun y ↦ (sys.jacGz t (fun _ ↦ 0) (fun _ ↦ y)) 0 0) (-t) *
          ((sys.jacGz t (fun _ ↦ 0) (fun _ ↦ -t))⁻¹) 0 0 *
          (sys.jacGt t (fun _ ↦ 0) (fun _ ↦ -t) 0 -
            (sys.jacGw t (fun _ ↦ 0) (fun _ ↦ -t) *ᵥ sys.f t (fun _ ↦ 0) (fun _ ↦ -t)) 0) =
      Real.exp (-t) := by
    rw [hgzt, hgzz, hinv, hgt, hgw]
    simp only [sys, auxDerivSignCounterexampleDAE_f, mul_zero, add_zero, zero_add, zero_mulVec,
      Pi.zero_apply, sub_zero]
    rw [mul_inv_cancel₀ (Real.exp_pos (-t)).ne', one_mul]
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue.deriv, hprinted]; linarith [Real.exp_pos (-t)]

/-- Substituting $dF_{\mathrm{printed}}(t) = [e^{-t}]$ into `IsAuxiliaryODESolution` along
$(w(t), z(t)) = (0, -t)$ at $\gamma = 1$ yields the trajectory $\xi_\gamma(t) = 0$,
$\nu_\gamma(t) = e^{-2t}$, whose algebraic residual
$q(t) = E(t)\xi_\gamma(t) + F(t)\nu_\gamma(t) = e^{-3t}$ violates the residual ODE
$\dot{q}(t) = -\gamma q(t)$ at every $t \ge 0$. -/
theorem not_residual_ode_of_printed_dF_auxDerivSignCounterexampleDAE :
    let F : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ auxDerivSignCounterexampleDAE.jacGz t (fun _ ↦ 0) (fun _ ↦ -t)
    let E : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ auxDerivSignCounterexampleDAE.jacGw t (fun _ ↦ 0) (fun _ ↦ -t)
    let dF_printed : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ Real.exp (-t)
    let ξ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let ν : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-2 * t)
    IsAuxiliaryODESolution 0 0 E F 0 dF_printed 1 0 ξ ν ∧
    ∀ t ≥ 0,
      ¬ HasDerivAt (fun s ↦ E s *ᵥ ξ s + F s *ᵥ ν s)
          (-(1 : ℝ) • (E t *ᵥ ξ t + F t *ᵥ ν t)) t := by
  dsimp only
  refine ⟨?_, fun t _ hbad ↦ ?_⟩
  · rw [isAuxiliaryODESolution_iff]
    intro t _
    refine ⟨by simpa using hasDerivAt_const t (fun _ : Fin 1 ↦ (0 : ℝ)), ?_⟩
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    rw [Subsingleton.elim i 0]
    have hinv : (auxDerivSignCounterexampleDAE.jacGz t (fun _ ↦ 0) (fun _ ↦ -t))⁻¹ =
        Matrix.of fun _ _ ↦ (Real.exp (-t))⁻¹ := by
      rw [jacGz_auxDerivSignCounterexampleDAE, inv_matrix_fin_one (Real.exp_pos (-t)).ne']
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
      (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    rw [hinv, auxiliaryBlockC_apply, auxiliaryBlockD_apply,
      jacGz_auxDerivSignCounterexampleDAE, jacGw_auxDerivSignCounterexampleDAE]
    simp only [Pi.zero_apply, mul_zero, add_zero, one_smul, Pi.add_apply, mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.neg_apply, Matrix.add_apply, Matrix.of_apply]
    field_simp [(Real.exp_pos (-t)).ne']; ring
  · have hbad0 := hasDerivAt_pi.mp hbad 0
    have hres_eq : (fun s : ℝ ↦
        (auxDerivSignCounterexampleDAE.jacGw s (fun _ ↦ 0) (fun _ ↦ -s) *ᵥ (fun _ ↦ 0) +
          auxDerivSignCounterexampleDAE.jacGz s (fun _ ↦ 0) (fun _ ↦ -s) *ᵥ
            (fun _ ↦ Real.exp (-2 * s))) 0) =
        fun s ↦ Real.exp (-3 * s) := by
      ext s; rw [jacGw_auxDerivSignCounterexampleDAE, jacGz_auxDerivSignCounterexampleDAE]
      simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_one, mul_zero, zero_add,
        Matrix.of_apply, ← Real.exp_add]
      ring_nf
    have htrue0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t :=
      (((hasDerivAt_id' t).const_mul (-3 : ℝ)).exp).congr_deriv (by ring)
    rw [hres_eq] at hbad0
    have hrhs : (-(1 : ℝ) •
        (auxDerivSignCounterexampleDAE.jacGw t (fun _ ↦ 0) (fun _ ↦ -t) *ᵥ (fun _ ↦ 0) +
          auxDerivSignCounterexampleDAE.jacGz t (fun _ ↦ 0) (fun _ ↦ -t) *ᵥ
            (fun _ ↦ Real.exp (-2 * t)))) 0 = -Real.exp (-3 * t) := by
      rw [neg_smul, one_smul, Pi.neg_apply, congrFun hres_eq t]
    rw [hrhs] at hbad0
    linarith [htrue0.unique hbad0, Real.exp_pos (-3 * t)]

/-! ### 3. Discrepancy 3: Theorem III.4 (line 783 & Eq. (43)) -/

/-- Smooth scalar index-1 time-varying DAE $\dot{w} = 0$, $0 = -z$, showing that boundedness of the
same-time condition number $\|M(t)^{-1}\|_q \|M(t)\|_q$ together with $\mu_q(J_M(t)) \le -\beta < 0$
does not imply contraction. -/
def thm1WeightCounterexampleDAE : TimeVaryingDAE (Fin 1) (Fin 1) where
  f _ _ _ _ := 0
  g _ _ z _ := -z 0

/-- Definitional unfolding of `thm1WeightCounterexampleDAE`. -/
theorem thm1WeightCounterexampleDAE_def :
    thm1WeightCounterexampleDAE = { f := fun _ _ _ _ ↦ 0, g := fun _ _ z _ ↦ -z 0 } := by rfl

@[simp, grind =]
theorem thm1WeightCounterexampleDAE_f (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    thm1WeightCounterexampleDAE.f t w z i = 0 := by rfl

@[simp, grind =]
theorem thm1WeightCounterexampleDAE_g (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    thm1WeightCounterexampleDAE.g t w z i = -z 0 := by rfl

/-- Both $f$ and $g$ of `thm1WeightCounterexampleDAE` are $C^\infty$ smooth on
$\mathbb{R} \times \mathbb{R}^1 \times \mathbb{R}^1$. -/
theorem contDiff_thm1WeightCounterexampleDAE :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (thm1WeightCounterexampleDAE.f x.1 x.2.1 x.2.2,
          thm1WeightCounterexampleDAE.g x.1 x.2.1 x.2.2)) := by
  rw [thm1WeightCounterexampleDAE_def]; fun_prop

private lemma jacFw_thm1WeightCounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    thm1WeightCounterexampleDAE.jacFw t w z = 0 := by
  rw [TimeVaryingDAE.jacFw_def]
  exact toMatrix'_fderiv_eq fun _ ↦ (hasFDerivAt_const (0 : ℝ) w).congr_fderiv (by ext; simp)

private lemma jacFz_thm1WeightCounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    thm1WeightCounterexampleDAE.jacFz t w z = 0 := by
  rw [TimeVaryingDAE.jacFz_def]
  exact toMatrix'_fderiv_eq fun _ ↦ (hasFDerivAt_const (0 : ℝ) z).congr_fderiv (by ext; simp)

private lemma jacGw_thm1WeightCounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    thm1WeightCounterexampleDAE.jacGw t w z = 0 := by
  rw [TimeVaryingDAE.jacGw_def]
  exact toMatrix'_fderiv_eq fun _ ↦ (hasFDerivAt_const (-z 0) w).congr_fderiv (by ext; simp)

private lemma jacGz_thm1WeightCounterexampleDAE (t : ℝ) (w z : Fin 1 → ℝ) :
    thm1WeightCounterexampleDAE.jacGz t w z = Matrix.of fun _ _ ↦ (-1 : ℝ) := by
  rw [TimeVaryingDAE.jacGz_def]
  exact toMatrix'_fderiv_eq fun i ↦
    hasFDerivAt_fin1 (φ := fun s ↦ -s) (fun y ↦ thm1WeightCounterexampleDAE_g t w y i)
      (hasDerivAt_id' (z 0)).fun_neg

/-- `thm1WeightCounterexampleDAE` satisfies the global index-1 condition (`jacGz = -1`). -/
theorem isIndexOne_thm1WeightCounterexampleDAE : thm1WeightCounterexampleDAE.IsIndexOne := by
  rw [TimeVaryingDAE.isIndexOne_iff]
  intro t _ w z; rw [jacGz_thm1WeightCounterexampleDAE]; simp

/-- Exact global characterization of solutions of `thm1WeightCounterexampleDAE` on $[0, \infty)$:
$(w, z)$ solves `thm1WeightCounterexampleDAE` on $[0, \infty)$ if and only if $\dot{w}(0) = 0$ and
$w(t) = w(0)$, $z(t) = 0$ for all $t \ge 0$. -/
theorem isSolution_thm1WeightCounterexampleDAE_iff (w z : ℝ → Fin 1 → ℝ) :
    thm1WeightCounterexampleDAE.IsSolution 0 w z ↔
      HasDerivAt w 0 0 ∧ ∀ t ≥ 0, w t = w 0 ∧ z t = 0 := by
  rw [TimeVaryingDAE.isSolution_iff]
  constructor
  · intro hsol
    refine ⟨(hsol 0 le_rfl).1, fun t ht ↦ ⟨?_, ?_⟩⟩
    · ext i; rw [Subsingleton.elim i 0]
      exact eq_const_of_hasDerivAt_zero_Ici
        (fun s hs ↦ by simpa using hasDerivAt_pi.mp (hsol s hs).1 0) ht
    · ext i; rw [Subsingleton.elim i 0]
      simpa using congrFun (hsol t ht).2 0
  · rintro ⟨hd0, htraj⟩ t ht
    refine ⟨?_, by ext i; rw [Subsingleton.elim i 0]; simp [(htraj t ht).2]⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hd0
    · have hev : w =ᶠ[𝓝 t] fun _ ↦ w 0 := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s)
        exact (htraj s hs.le).1
      exact (hasDerivAt_const t (w 0)).congr_of_eventuallyEq hev

/-- For `thm1WeightCounterexampleDAE` with $\gamma = 1$ and smooth weight
$M(t) = e^{-2t} I_2$, $M(t)$ is invertible for all $t \in \mathbb{R}$, its same-time condition
number satisfies $\|M(t)^{-1}\|_q \|M(t)\|_q = 1$, and its weighted auxiliary Jacobian equals
$\mathrm{diag}(-2, -3)$ with $\mu_q(J_M(t)) = -2$ for every $1 \le q \le \infty$. -/
theorem thm1WeightCounterexample_weightedJacobian_lpLogNorm (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (w z : ℝ → Fin 1 → ℝ) (t : ℝ) :
    let A := fun s ↦ thm1WeightCounterexampleDAE.jacFw s (w s) (z s)
    let B := fun s ↦ thm1WeightCounterexampleDAE.jacFz s (w s) (z s)
    let E := fun s ↦ thm1WeightCounterexampleDAE.jacGw s (w s) (z s)
    let F := fun s ↦ thm1WeightCounterexampleDAE.jacGz s (w s) (z s)
    let M : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun s ↦ Real.exp (-2 * s) • 1
    let dM : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fun s ↦ (-2 * Real.exp (-2 * s)) • 1
    IsUnit (M t).det ∧
    HasDerivAt M (dM t) t ∧
    ‖Matrix.toLpCLM q (M t)⁻¹‖ * ‖Matrix.toLpCLM q (M t)‖ = 1 ∧
    weightedAuxiliaryJacobian A B E F 0 0 1 M dM t =
      Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (-2 : ℝ)) (fun _ : Fin 1 ↦ -3)) ∧
    Matrix.lpLogNorm q (weightedAuxiliaryJacobian A B E F 0 0 1 M dM t) = -2 := by
  dsimp only
  let I₂ := (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
  have h0 : -2 * t + 2 * t = 0 := by ring
  have h0' : 2 * t + -2 * t = 0 := by ring
  have hMN : (Real.exp (-2 * t) • I₂) * (Real.exp (2 * t) • I₂) = 1 := by
    dsimp only [I₂]; rw [smul_mul_smul_comm, mul_one, ← Real.exp_add, h0, Real.exp_zero, one_smul]
  have hMinv : (Real.exp (-2 * t) • I₂)⁻¹ = Real.exp (2 * t) • I₂ := Matrix.inv_eq_right_inv hMN
  have hM_unit : IsUnit (Real.exp (-2 * t) • I₂).det :=
    IsUnit.of_mul_eq_one (Real.exp (2 * t) • I₂).det
      (by rw [← Matrix.det_mul, hMN, Matrix.det_one])
  have hM_deriv :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s) • I₂) ((-2 * Real.exp (-2 * t)) • I₂) t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hfn : (fun s : ℝ ↦ (Real.exp (-2 * s) • I₂) i i) = fun s ↦ Real.exp (-2 * s) := by
        ext s; simp [I₂]
      rw [hfn]; exact (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).congr_deriv (by simp [I₂]; ring)
    · have hfn : (fun s : ℝ ↦ (Real.exp (-2 * s) • I₂) i j) = fun _ ↦ 0 := by ext s; simp [I₂, hij]
      rw [hfn]; exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [I₂, hij])
  have hcond :
      ‖Matrix.toLpCLM q (Real.exp (-2 * t) • I₂)⁻¹‖ *
        ‖Matrix.toLpCLM q (Real.exp (-2 * t) • I₂)‖ = 1 := by
    rw [hMinv, norm_toLpCLM_smul_one q (Real.exp_pos _).le,
      norm_toLpCLM_smul_one q (Real.exp_pos _).le, ← Real.exp_add, h0', Real.exp_zero]
  set A_aux := auxiliaryODEMatrix
    (fun s ↦ thm1WeightCounterexampleDAE.jacFw s (w s) (z s))
    (fun s ↦ thm1WeightCounterexampleDAE.jacFz s (w s) (z s))
    (fun s ↦ thm1WeightCounterexampleDAE.jacGw s (w s) (z s))
    (fun s ↦ thm1WeightCounterexampleDAE.jacGz s (w s) (z s)) 0 0 1 t
  have hJ :
      weightedAuxiliaryJacobian
        (fun s ↦ thm1WeightCounterexampleDAE.jacFw s (w s) (z s))
        (fun s ↦ thm1WeightCounterexampleDAE.jacFz s (w s) (z s))
        (fun s ↦ thm1WeightCounterexampleDAE.jacGw s (w s) (z s))
        (fun s ↦ thm1WeightCounterexampleDAE.jacGz s (w s) (z s))
        0 0 1 (fun s ↦ Real.exp (-2 * s) • I₂) (fun s ↦ (-2 * Real.exp (-2 * s)) • I₂) t =
      Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (-2 : ℝ)) (fun _ : Fin 1 ↦ -3)) := by
    rw [weightedAuxiliaryJacobian_apply, hMinv]
    change ((-2 * Real.exp (-2 * t)) • I₂) * (Real.exp (2 * t) • I₂) +
        (Real.exp (-2 * t) • I₂) * A_aux * (Real.exp (2 * t) • I₂) = _
    dsimp only [I₂]
    rw [smul_mul_smul_comm, mul_one, mul_assoc (-2 : ℝ), ← Real.exp_add, h0, Real.exp_zero,
      mul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← Real.exp_add, h0',
      Real.exp_zero, one_smul]
    dsimp only [A_aux]
    rw [auxiliaryODEMatrix_apply, auxiliaryBlockC_apply, auxiliaryBlockD_apply,
      jacFw_thm1WeightCounterexampleDAE, jacFz_thm1WeightCounterexampleDAE,
      jacGw_thm1WeightCounterexampleDAE, jacGz_thm1WeightCounterexampleDAE,
      inv_matrix_fin_one (by norm_num : (-1 : ℝ) ≠ 0)]
    ext (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    · simp
    · simp
    · simp
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_one, Sum.elim_inr, smul_eq_mul]
      norm_num
  refine ⟨hM_unit, hM_deriv, hcond, hJ, ?_⟩
  rw [hJ, Matrix.lpLogNorm_diagonal]
  refine le_antisymm
    (Finset.sup'_le _ _ fun x _ ↦ by rcases x with (i | j) <;> dsimp <;> norm_num)
    (Finset.le_sup' (Sum.elim (fun _ : Fin 1 ↦ (-2 : ℝ)) (fun _ : Fin 1 ↦ -3))
      (Finset.mem_univ (Sum.inl 0)))

/-- `thm1WeightCounterexampleDAE` is **not** contracting (`¬ IsContracting q 0`) for any
$1 \le q \le \infty$, since distinct constant differential states $w_1 \equiv 1$ and $w_2 \equiv 0$
maintain constant positive separation $\|W_1(t) - W_2(t)\|_q = \|W_1(0) - W_2(0)\|_q > 0$. -/
theorem not_isContracting_thm1WeightCounterexampleDAE (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ¬ thm1WeightCounterexampleDAE.IsContracting q 0 := by
  rw [TimeVaryingDAE.isContracting_iff]
  rintro ⟨c, hc, α, hα, hbound⟩
  let w₁ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let w₂ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  let z₀ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  have hsol₁ : thm1WeightCounterexampleDAE.IsSolution 0 w₁ z₀ :=
    (isSolution_thm1WeightCounterexampleDAE_iff _ _).mpr
      ⟨hasDerivAt_const 0 _, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hsol₂ : thm1WeightCounterexampleDAE.IsSolution 0 w₂ z₀ :=
    (isSolution_thm1WeightCounterexampleDAE_iff _ _).mpr
      ⟨hasDerivAt_const 0 _, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  let v : WithLp q (Fin 1 ⊕ Fin 1 → ℝ) :=
    WithLp.toLp q (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (0 : Fin 1 → ℝ))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
    have h1 := congrArg (fun x : WithLp q (Fin 1 ⊕ Fin 1 → ℝ) ↦ x.ofLp (Sum.inl 0)) hv0
    simp [v] at h1
  let t : ℝ := max 0 (Real.log (c + 1) / α)
  have hle := hbound w₁ z₀ w₂ z₀ hsol₁ hsol₂ t (le_max_left 0 _)
  have hsub : ∀ s : ℝ, WithLp.toLp q (Sum.elim (w₁ s - w₂ s) (z₀ s - z₀ s)) = v := fun s ↦ by
    ext (i | j) <;> simp [w₁, w₂, z₀, v]
  have hfactor : 1 ≤ c * Real.exp (-α * t) :=
    le_of_mul_le_mul_right (by simpa only [hsub t, hsub 0, one_mul] using hle) hv_pos
  have hlog_le : Real.log (c + 1) ≤ t * α := (div_le_iff₀ hα).mp (le_max_right 0 _)
  have hexp_le : Real.exp (-α * t) ≤ (c + 1)⁻¹ := by
    calc Real.exp (-α * t)
      _ ≤ Real.exp (-Real.log (c + 1)) := Real.exp_le_exp.mpr (by linarith)
      _ = (c + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hlt : c * Real.exp (-α * t) < 1 := by
    calc c * Real.exp (-α * t)
      _ ≤ c * (c + 1)⁻¹ := mul_le_mul_of_nonneg_left hexp_le hc.le
      _ < (c + 1) * (c + 1)⁻¹ :=
          mul_lt_mul_of_pos_right (lt_add_one c) (inv_pos.mpr (by positivity))
      _ = 1 := mul_inv_cancel₀ (by positivity)
  linarith

/-! ### 4. Discrepancy 4: Remark III.5 -/

/-- Congruence identity between $J_M(t)^\top + J_M(t)$ and the differential Riccati operator: for
invertible $M(t)$, $P(t) = M(t)^\top M(t)$, and
$\dot{P}(t) = \dot{M}(t)^\top M(t) + M(t)^\top \dot{M}(t)$, one has
$M(t)^\top \bigl(J_M(t)^\top + J_M(t)\bigr) M(t) =
A_{\mathrm{aux}}(t)^\top P(t) + P(t) A_{\mathrm{aux}}(t) + \dot{P}(t)$. -/
theorem riccati_congruence_weightedAuxiliaryJacobian {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ : ℝ) (M dM : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ) {t : ℝ}
    (hM : IsUnit (M t).det) :
    let J := weightedAuxiliaryJacobian A B E F dE dF γ M dM t
    let A_aux := auxiliaryODEMatrix A B E F dE dF γ t
    let P := (M t)ᵀ * M t
    let dP := (dM t)ᵀ * M t + (M t)ᵀ * dM t
    (M t)ᵀ * (Jᵀ + J) * M t = A_auxᵀ * P + P * A_aux + dP := by
  dsimp only
  rw [weightedAuxiliaryJacobian_apply]
  have hinvL : (M t)⁻¹ * M t = 1 := Matrix.nonsing_inv_mul (M t) hM
  have hinvT : (M t)ᵀ * ((M t)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinvL, Matrix.transpose_one]
  set A_aux := auxiliaryODEMatrix A B E F dE dF γ t
  have h1 : (M t)ᵀ * (dM t * (M t)⁻¹ + M t * A_aux * (M t)⁻¹)ᵀ * M t =
      (dM t)ᵀ * M t + A_auxᵀ * ((M t)ᵀ * M t) := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_add, Matrix.add_mul]
    repeat rw [← Matrix.mul_assoc]
    rw [hinvT, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
  have h2 : (M t)ᵀ * (dM t * (M t)⁻¹ + M t * A_aux * (M t)⁻¹) * M t =
      (M t)ᵀ * dM t + ((M t)ᵀ * M t) * A_aux := by
    rw [Matrix.mul_add, Matrix.add_mul]
    repeat rw [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc ((M t)ᵀ * dM t) (M t)⁻¹ (M t),
      Matrix.mul_assoc ((M t)ᵀ * M t * A_aux) (M t)⁻¹ (M t), hinvL, Matrix.mul_one,
      Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2]; abel

/-- Constant $1 \oplus 1$ auxiliary system ($A = -3/4$, $B = 0$, $E = 0$, $F = -1$, $\gamma = 3/4$)
with $M = I_2$, $P = M^\top M = I_2$, and $\beta = 1$: the quadratic Riccati inequality
$\langle x, (A_{\mathrm{aux}}^\top P + P A_{\mathrm{aux}}) x \rangle \le
-\beta \langle x, P x \rangle$ holds for all $x$, yet $\mu_2(J_M) = -3/4 > -1 = -\beta$. -/
theorem riccati_factor_counterexample :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (-3 / 4 : ℝ)
    let F : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (-1 : ℝ)
    let M : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun _ ↦ 1
    let A_aux := auxiliaryODEMatrix A 0 0 F 0 0 (3 / 4) 0
    let J_M := weightedAuxiliaryJacobian A 0 0 F 0 0 (3 / 4) M 0 0
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    (∀ x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ⟪x, Matrix.toLpCLM 2 (A_auxᵀ * P + P * A_aux) x⟫_ℝ ≤
        -(1 : ℝ) * ⟪x, Matrix.toLpCLM 2 P x⟫_ℝ) ∧
    Matrix.lpLogNorm 2 J_M = -3 / 4 ∧
    ¬ (Matrix.lpLogNorm 2 J_M ≤ -1) := by
  dsimp only
  have hAaux :
      auxiliaryODEMatrix (fun _ ↦ Matrix.of fun _ _ : Fin 1 ↦ (-3 / 4 : ℝ)) 0 0
        (fun _ ↦ Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ)) 0 0 (3 / 4) 0 =
      Matrix.diagonal (fun _ : Fin 1 ⊕ Fin 1 ↦ (-3 / 4 : ℝ)) := by
    rw [auxiliaryODEMatrix_apply, inv_matrix_fin_one (by norm_num : (-1 : ℝ) ≠ 0)]
    ext (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    · simp
    · simp
    · simp [auxiliaryBlockC_apply]
    · simp only [fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.mul_apply, auxiliaryBlockD_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_one,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      norm_num
  have hJM :
      weightedAuxiliaryJacobian (fun _ ↦ Matrix.of fun _ _ : Fin 1 ↦ (-3 / 4 : ℝ)) 0 0
        (fun _ ↦ Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ)) 0 0 (3 / 4) (fun _ ↦ 1) 0 0 =
      Matrix.diagonal (fun _ : Fin 1 ⊕ Fin 1 ↦ (-3 / 4 : ℝ)) := by
    rw [weightedAuxiliaryJacobian_apply, Pi.zero_apply, inv_one_matrix, zero_mul, zero_add,
      one_mul, mul_one, hAaux]
  have hRic :
      (Matrix.diagonal (fun _ : Fin 1 ⊕ Fin 1 ↦ (-3 / 4 : ℝ)))ᵀ * 1 +
        1 * Matrix.diagonal (fun _ : Fin 1 ⊕ Fin 1 ↦ (-3 / 4 : ℝ)) =
      (-3 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_one, one_mul,
        Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      norm_num
    · simp [hij]
  refine ⟨fun x ↦ ?_, by rw [hJM, Matrix.lpLogNorm_diagonal]; simp,
    by rw [hJM, Matrix.lpLogNorm_diagonal]; simp only [Finset.sup'_const]; norm_num⟩
  rw [hAaux, hRic, Matrix.toLpCLM_smul, Matrix.toLpCLM_one]
  simp only [smul_apply, one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖x‖]

/-! ### 5. Discrepancy 5: Corollary IV.4 (lines 1135–1137) -/

/-- Plant $\dot{w}_1 = -2 w_1$, $\dot{w}_2 = -2 w_2$, $z = w_2^3$ with unbounded initial output
sensitivity $\frac{\partial h}{\partial w}(0, w) = [0, 3 w_2^2]$. -/
def cor4CounterexamplePlant : TimeVaryingPlant (Fin 2) (Fin 1) where
  k _ w i := -2 * w i
  h _ w _ := (w 1) ^ 3

/-- Definitional unfolding of `cor4CounterexamplePlant`. -/
theorem cor4CounterexamplePlant_def :
    cor4CounterexamplePlant =
      { k := fun _ w i ↦ -2 * w i, h := fun _ w _ ↦ (w 1) ^ 3 } := by rfl

@[simp, grind =]
theorem cor4CounterexamplePlant_k (t : ℝ) (w : Fin 2 → ℝ) (i : Fin 2) :
    cor4CounterexamplePlant.k t w i = -2 * w i := by rfl

@[simp, grind =]
theorem cor4CounterexamplePlant_h (t : ℝ) (w : Fin 2 → ℝ) (i : Fin 1) :
    cor4CounterexamplePlant.h t w i = (w 1) ^ 3 := by rfl

/-- Luenberger-style observer for `cor4CounterexamplePlant` with innovation
$l(t, \hat{z}, z) = (\hat{z}_0 - z_0, 0)$. -/
def cor4CounterexampleObserver : TimeVaryingObserver (Fin 2) (Fin 1) where
  toTimeVaryingPlant := cor4CounterexamplePlant
  l _ z_hat z i := if i = 0 then z_hat 0 - z 0 else 0
  l_diag_zero := fun _ _ ↦ by ext i; split_ifs <;> simp

/-- Definitional unfolding of `cor4CounterexampleObserver`. -/
theorem cor4CounterexampleObserver_def :
    cor4CounterexampleObserver.toTimeVaryingPlant = cor4CounterexamplePlant ∧
    ∀ t z_hat z i, cor4CounterexampleObserver.l t z_hat z i =
      if i = 0 then z_hat 0 - z 0 else 0 := ⟨rfl, fun _ _ _ _ ↦ rfl⟩

@[simp, grind =]
theorem cor4CounterexampleObserver_k (t : ℝ) (w : Fin 2 → ℝ) :
    cor4CounterexampleObserver.k t w = cor4CounterexamplePlant.k t w := by rfl

@[simp, grind =]
theorem cor4CounterexampleObserver_h (t : ℝ) (w : Fin 2 → ℝ) :
    cor4CounterexampleObserver.h t w = cor4CounterexamplePlant.h t w := by rfl

@[simp, grind =]
theorem cor4CounterexampleObserver_l (t : ℝ) (z_hat z : Fin 1 → ℝ) (i : Fin 2) :
    cor4CounterexampleObserver.l t z_hat z i = if i = 0 then z_hat 0 - z 0 else 0 := by rfl

/-- For any $C^\infty$ output signal $z_{\mathrm{out}}$, `cor4CounterexampleObserver.toDAE z_out`
is $C^\infty$ smooth on $\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}^1$. -/
theorem contDiff_cor4CounterexampleObserver {z_out : ℝ → Fin 1 → ℝ}
    (hz : ContDiff ℝ (⊤ : ℕ∞) z_out) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        ((cor4CounterexampleObserver.toDAE z_out).f x.1 x.2.1 x.2.2,
          (cor4CounterexampleObserver.toDAE z_out).g x.1 x.2.1 x.2.2)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ContDiff.prodMk (contDiff_pi.mpr fun i ↦ ?_) (contDiff_pi.mpr fun _ ↦ ?_)
  · fin_cases i
    · have hf : (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
          (cor4CounterexampleObserver.toDAE z_out).f x.1 x.2.1 x.2.2 0) =
          fun x ↦ -2 * x.2.1 0 + (x.2.2 0 - z_out x.1 0) := by funext x; simp
      change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        (cor4CounterexampleObserver.toDAE z_out).f x.1 x.2.1 x.2.2 0)
      rw [hf]; fun_prop
    · have hf : (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
          (cor4CounterexampleObserver.toDAE z_out).f x.1 x.2.1 x.2.2 1) =
          fun x ↦ -2 * x.2.1 1 := by funext x; simp [h10]
      change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        (cor4CounterexampleObserver.toDAE z_out).f x.1 x.2.1 x.2.2 1)
      rw [hf]; fun_prop
  · simp only [TimeVaryingObserver.toDAE_g, Pi.sub_apply, cor4CounterexampleObserver_h,
      cor4CounterexamplePlant_h]
    fun_prop

private lemma cor4_hasDerivAt_exp (a c t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.exp (a * s)) (a * (c * Real.exp (a * t))) t :=
  (((hasDerivAt_id t).const_mul a).exp.const_mul c).congr_deriv (by simp; ring)

private lemma jacFw_cor4CounterexampleObserver (z_out : ℝ → Fin 1 → ℝ) (t : ℝ)
    (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    (cor4CounterexampleObserver.toDAE z_out).jacFw t w z =
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [TimeVaryingDAE.jacFw_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [show (fun y : Fin 2 → ℝ ↦ (cor4CounterexampleObserver.toDAE z_out).f t y z 0) =
        fun y ↦ (-2 : ℝ) * y 0 + (z 0 - z_out t 0) by funext y; simp]
    have h0 := hasFDerivAt_comp_proj (0 : Fin 2)
      (((hasDerivAt_id' (w 0)).const_mul (-2 : ℝ)).congr_deriv (mul_one (-2)))
    exact (h0.add (hasFDerivAt_const (z 0 - z_out t 0) w)).congr_fderiv
      (by ext v; simp [Fin.sum_univ_two])
  · simp only [Fin.mk_one, Fin.isValue]
    rw [show (fun y : Fin 2 → ℝ ↦ (cor4CounterexampleObserver.toDAE z_out).f t y z 1) =
        fun y ↦ (-2 : ℝ) * y 1 by funext y; simp [h10]]
    exact (hasFDerivAt_comp_proj (1 : Fin 2)
      (((hasDerivAt_id' (w 1)).const_mul (-2 : ℝ)).congr_deriv (mul_one (-2)))).congr_fderiv
      (by ext v; simp [Fin.sum_univ_two, h10])

private lemma jacFz_cor4CounterexampleObserver (z_out : ℝ → Fin 1 → ℝ) (t : ℝ)
    (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    (cor4CounterexampleObserver.toDAE z_out).jacFz t w z =
      Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := by
  rw [TimeVaryingDAE.jacFz_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [show (fun y : Fin 1 → ℝ ↦ (cor4CounterexampleObserver.toDAE z_out).f t w y 0) =
        fun y ↦ y 0 + (-2 * w 0 - z_out t 0) by funext y; simp; ring]
    exact ((hasFDerivAt_comp_proj (0 : Fin 1) (hasDerivAt_id' (z 0))).add
      (hasFDerivAt_const (-2 * w 0 - z_out t 0) z)).congr_fderiv (by ext v; simp)
  · simp only [Fin.mk_one, Fin.isValue]
    rw [show (fun y : Fin 1 → ℝ ↦ (cor4CounterexampleObserver.toDAE z_out).f t w y 1) =
        fun _ ↦ -2 * w 1 by funext y; simp [h10]]
    exact (hasFDerivAt_const (-2 * w 1) z).congr_fderiv (by ext v; simp [h10])

private lemma jacGw_cor4CounterexampleObserver (z_out : ℝ → Fin 1 → ℝ) (t : ℝ)
    (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    (cor4CounterexampleObserver.toDAE z_out).jacGw t w z =
      Matrix.of fun _ j ↦ if j = 0 then (0 : ℝ) else 3 * w 1 ^ 2 := by
  rw [TimeVaryingDAE.jacGw_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rw [Subsingleton.elim i 0,
    show (fun y : Fin 2 → ℝ ↦ (cor4CounterexampleObserver.toDAE z_out).g t y z 0) =
      fun y ↦ y 1 ^ 3 - z 0 by funext y; simp]
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * w 1 ^ 2) (w 1) := by
    simpa using (hasDerivAt_pow 3 (w 1))
  exact ((hasFDerivAt_comp_proj (1 : Fin 2) hpow).sub
    (hasFDerivAt_const (z 0) w)).congr_fderiv (by ext v; simp [Fin.sum_univ_two, h10])

private lemma jacGz_cor4CounterexampleObserver (z_out : ℝ → Fin 1 → ℝ) (t : ℝ)
    (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    (cor4CounterexampleObserver.toDAE z_out).jacGz t w z = Matrix.of fun _ _ ↦ (-1 : ℝ) := by
  rw [TimeVaryingDAE.jacGz_def]
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rw [Subsingleton.elim i 0]
  refine hasFDerivAt_fin1 (φ := fun s ↦ (w 1) ^ 3 + -s) (fun y ↦ by simp [sub_eq_add_neg]) ?_
  exact (hasDerivAt_id' (z 0)).fun_neg.const_add ((w 1) ^ 3)

/-- Along every solution $(w, z)$ of `cor4CounterexampleObserver.toDAE z_out` on $[t_0, \infty)$,
with $\gamma = 6$ and $M = I_3$:
1. $M$ is invertible with $\|M(t)^{-1}\|_1 \|M(t_0)\|_1 = 1$;
2. the weighted auxiliary Jacobian $J_M(t)$ equals the constant matrix
   $\begin{bmatrix} -2 & 0 & 1 \\ 0 & -2 & 0 \\ 0 & 0 & -6 \end{bmatrix}$ everywhere;
3. its $\ell^1$ matrix measure is $\mu_1(J_M(t)) = -2 \le -2 < 0$. -/
theorem cor4CounterexampleObserver_weightedJacobian_lpLogNorm (z_out : ℝ → Fin 1 → ℝ)
    {t₀ : ℝ} {w : ℝ → Fin 2 → ℝ} {z : ℝ → Fin 1 → ℝ}
    (hsol : (cor4CounterexampleObserver.toDAE z_out).IsSolution t₀ w z) {t : ℝ} (ht : t ≥ t₀) :
    let obsDAE := cor4CounterexampleObserver.toDAE z_out
    let A := fun s ↦ obsDAE.jacFw s (w s) (z s)
    let B := fun s ↦ obsDAE.jacFz s (w s) (z s)
    let E := fun s ↦ obsDAE.jacGw s (w s) (z s)
    let F := fun s ↦ obsDAE.jacGz s (w s) (z s)
    let dE : ℝ → Matrix (Fin 1) (Fin 2) ℝ :=
      fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else -12 * w s 1 ^ 2
    let M : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun _ ↦ 1
    let J_M := weightedAuxiliaryJacobian A B E F dE 0 6 M 0 t
    IsUnit (F t).det ∧ HasDerivAt E (dE t) t ∧ HasDerivAt F 0 t ∧
    ‖Matrix.toLpCLM 1 (M t)⁻¹‖ * ‖Matrix.toLpCLM 1 (M t₀)‖ = 1 ∧
    J_M = Matrix.fromBlocks
      ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0)
      0 ((-6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    Matrix.lpLogNorm 1 J_M = -2 := by
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hw1_deriv : ∀ s ≥ t₀, HasDerivAt (fun r ↦ w r 1) (-2 * w s 1) s := fun s hs ↦ by
    have hds := (hasDerivAt_pi.mp ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp hsol s hs).1) 1
    simpa [TimeVaryingObserver.toDAE_f, cor4CounterexampleObserver_k,
      cor4CounterexamplePlant_k, cor4CounterexampleObserver_l, h10] using hds
  have hdE_at : HasDerivAt (fun s ↦ (cor4CounterexampleObserver.toDAE z_out).jacGw s (w s) (z s))
      (Matrix.of fun _ j ↦ if j = 0 then (0 : ℝ) else -12 * w t 1 ^ 2) t := by
    refine hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    simp_rw [jacGw_cor4CounterexampleObserver, Matrix.of_apply]
    by_cases hj : j = 0
    · simp [hj, hasDerivAt_const]
    · simp only [hj, ↓reduceIte]
      exact (((hw1_deriv t ht).pow 2).const_mul 3).congr_deriv (by ring)
  have hdF_at : HasDerivAt (fun s ↦ (cor4CounterexampleObserver.toDAE z_out).jacGz s (w s) (z s))
      0 t := by
    refine hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun _ ↦ ?_
    simp_rw [jacGz_cor4CounterexampleObserver, Matrix.of_apply]
    exact hasDerivAt_const t (-1 : ℝ)
  have hF_det : IsUnit ((cor4CounterexampleObserver.toDAE z_out).jacGz t (w t) (z t)).det := by
    rw [jacGz_cor4CounterexampleObserver]; simp
  let Jtgt : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0)
      0 ((-6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hJ_eq :
      weightedAuxiliaryJacobian
        (fun s ↦ (cor4CounterexampleObserver.toDAE z_out).jacFw s (w s) (z s))
        (fun s ↦ (cor4CounterexampleObserver.toDAE z_out).jacFz s (w s) (z s))
        (fun s ↦ (cor4CounterexampleObserver.toDAE z_out).jacGw s (w s) (z s))
        (fun s ↦ (cor4CounterexampleObserver.toDAE z_out).jacGz s (w s) (z s))
        (fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else -12 * w s 1 ^ 2)
        0 6 (fun _ ↦ 1) 0 t = Jtgt := by
    rw [weightedAuxiliaryJacobian_apply, Pi.zero_apply, inv_one_matrix, zero_mul, zero_add,
      one_mul, mul_one, auxiliaryODEMatrix_apply]
    simp_rw [jacFw_cor4CounterexampleObserver, jacFz_cor4CounterexampleObserver,
      jacGw_cor4CounterexampleObserver, jacGz_cor4CounterexampleObserver]
    rw [inv_matrix_fin_one (by norm_num : (-1 : ℝ) ≠ 0)]
    congr 1
    · ext i j
      simp only [Matrix.neg_apply, Matrix.mul_apply, auxiliaryBlockC_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_one, Fin.sum_univ_two,
        Matrix.one_apply, Matrix.zero_apply]
      fin_cases j
      · simp [h10]
      · simp [h10]; ring
    · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.neg_apply, Matrix.mul_apply, auxiliaryBlockD_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_one,
        Fin.sum_univ_two, Matrix.one_apply_eq]
      norm_num
  have hlog : Matrix.lpLogNorm 1 Jtgt = -2 := by
    rw [lpLogNorm_one_eq_sup']
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
      rcases j with (j | j)
      · fin_cases j <;> simp [Jtgt, Fintype.sum_sum_type, Fin.sum_univ_two, h10]
      · rw [Subsingleton.elim j 0]
        simp [Jtgt, Fintype.sum_sum_type, Fin.sum_univ_two, h10]; norm_num
    · refine le_trans ?_ (Finset.le_sup' (fun j : Fin 2 ⊕ Fin 1 ↦
        Jtgt j j + ∑ i ∈ Finset.univ.erase j, |Jtgt i j|) (Finset.mem_univ (Sum.inl 0)))
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ (Sum.inl 0))]
      simp [Jtgt, Fintype.sum_sum_type, Fin.sum_univ_two, h10]
  refine ⟨hF_det, hdE_at, hdF_at, ?_, hJ_eq, by rw [hJ_eq, hlog]⟩
  rw [inv_one_matrix, Matrix.toLpCLM_one, norm_one, mul_one]

/-- For every measured signal $z_{\mathrm{out}}$ and initial time $t_0$, the observer DAE
`cor4CounterexampleObserver.toDAE z_out` is globally $\ell^1$-contracting on $[t_0, \infty)$. -/
theorem isContracting_cor4CounterexampleObserver (z_out : ℝ → Fin 1 → ℝ) (t₀ : ℝ) :
    (cor4CounterexampleObserver.toDAE z_out).IsContracting 1 t₀ := by
  rw [TimeVaryingDAE.isContracting_iff]
  refine ⟨Real.exp (2 * t₀), Real.exp_pos _, 2, by norm_num, fun w₁ z₁ w₂ z₂ h1 h2 t ht ↦ ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hw2 : ∀ w' z', (cor4CounterexampleObserver.toDAE z_out).IsSolution t₀ w' z' →
      ∀ s ≥ t₀, w' s 1 = w' t₀ 1 * Real.exp (-2 * (s - t₀)) := fun w' z' hsol s hs ↦ by
    have hu : ∀ r ≥ t₀, HasDerivAt (fun q ↦ Real.exp (2 * q) * w' q 1) 0 r := fun r hr ↦ by
      have hd1 : HasDerivAt (fun q ↦ w' q 1) (-2 * w' r 1) r := by
        simpa [TimeVaryingObserver.toDAE_f, cor4CounterexampleObserver_k,
          cor4CounterexamplePlant_k, cor4CounterexampleObserver_l, h10] using
          (hasDerivAt_pi.mp ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp hsol r hr).1) 1
      have hd_exp : HasDerivAt (fun q ↦ Real.exp (2 * q)) (2 * Real.exp (2 * r)) r := by
        simpa using (((hasDerivAt_id r).const_mul (2 : ℝ)).exp).congr_deriv (by simp; ring)
      exact (hd_exp.mul hd1).congr_deriv (by ring)
    have hconst := eq_const_of_hasDerivAt_zero_Ici hu hs
    have hmul := congrArg (Real.exp (-2 * s) * ·) hconst
    have hexp_l : Real.exp (-2 * s) * (Real.exp (2 * s) * w' s 1) = w' s 1 := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hexp_r : Real.exp (-2 * s) * (Real.exp (2 * t₀) * w' t₀ 1) =
        w' t₀ 1 * Real.exp (-2 * (s - t₀)) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    linarith
  have hz_eq : ∀ s ≥ t₀, z₁ s 0 - z₂ s 0 = (z₁ t₀ 0 - z₂ t₀ 0) * Real.exp (-6 * (s - t₀)) := by
    intro s hs
    have hg1s := congrFun ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp h1 s hs).2 0
    have hg2s := congrFun ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp h2 s hs).2 0
    have hg10 := congrFun ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp h1 t₀ le_rfl).2 0
    have hg20 := congrFun ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp h2 t₀ le_rfl).2 0
    simp only [TimeVaryingObserver.toDAE_g, Pi.sub_apply, cor4CounterexampleObserver_h,
      cor4CounterexamplePlant_h, Pi.zero_apply, sub_eq_zero] at hg1s hg2s hg10 hg20
    rw [← hg1s, ← hg2s, ← hg10, ← hg20, hw2 w₁ z₁ h1 s hs, hw2 w₂ z₂ h2 s hs]
    have hcube : Real.exp (-2 * (s - t₀)) ^ 3 = Real.exp (-6 * (s - t₀)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow, mul_pow, hcube]; ring
  have he1_eq : w₁ t 0 - w₂ t 0 = (w₁ t₀ 0 - w₂ t₀ 0) * Real.exp (-2 * (t - t₀)) +
      ((z₁ t₀ 0 - z₂ t₀ 0) / 4) * (Real.exp (-2 * (t - t₀)) - Real.exp (-6 * (t - t₀))) := by
    let d₀ := (z₁ t₀ 0 - z₂ t₀ 0) / 4
    let v : ℝ → ℝ := fun s ↦
      Real.exp (2 * s) * ((w₁ s 0 - w₂ s 0) + d₀ * Real.exp (-6 * (s - t₀)))
    have hv : ∀ s ≥ t₀, HasDerivAt v 0 s := fun s hs ↦ by
      have hd1 := (hasDerivAt_pi.mp ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp h1 s hs).1) 0
      have hd2 := (hasDerivAt_pi.mp ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp h2 s hs).1) 0
      have hsub : HasDerivAt (fun q ↦ w₁ q 0 - w₂ q 0)
          (-2 * (w₁ s 0 - w₂ s 0) + (z₁ s 0 - z₂ s 0)) s := (hd1.sub hd2).congr_deriv (by
        simp only [TimeVaryingObserver.toDAE_f, Pi.add_apply, cor4CounterexampleObserver_k,
          cor4CounterexamplePlant_k, cor4CounterexampleObserver_l, ↓reduceIte]; ring)
      have hrem : HasDerivAt (fun q ↦ d₀ * Real.exp (-6 * (q - t₀)))
          (-6 * (d₀ * Real.exp (-6 * (s - t₀)))) s :=
        ((((hasDerivAt_id s).sub_const t₀).const_mul (-6 : ℝ)).exp.const_mul d₀).congr_deriv
          (by simp; ring)
      have hd_exp : HasDerivAt (fun q ↦ Real.exp (2 * q)) (2 * Real.exp (2 * s)) s := by
        simpa using (((hasDerivAt_id s).const_mul (2 : ℝ)).exp).congr_deriv (by simp; ring)
      refine (hd_exp.mul (hsub.add hrem)).congr_deriv ?_
      change 2 * Real.exp (2 * s) * ((w₁ s 0 - w₂ s 0) + d₀ * Real.exp (-6 * (s - t₀))) +
        Real.exp (2 * s) * ((-2 * (w₁ s 0 - w₂ s 0) + (z₁ s 0 - z₂ s 0)) +
          -6 * (d₀ * Real.exp (-6 * (s - t₀)))) = 0
      rw [hz_eq s hs]; dsimp only [d₀]; ring
    have hconst := eq_const_of_hasDerivAt_zero_Ici hv ht
    have hmul := congrArg (Real.exp (-2 * t) * ·) hconst
    have hl : Real.exp (-2 * t) * (Real.exp (2 * t) * ((w₁ t 0 - w₂ t 0) +
        d₀ * Real.exp (-6 * (t - t₀)))) = (w₁ t 0 - w₂ t 0) + d₀ * Real.exp (-6 * (t - t₀)) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hr : Real.exp (-2 * t) * (Real.exp (2 * t₀) * ((w₁ t₀ 0 - w₂ t₀ 0) +
        d₀ * Real.exp (-6 * (t₀ - t₀)))) =
        Real.exp (-2 * (t - t₀)) * ((w₁ t₀ 0 - w₂ t₀ 0) + d₀) := by
      have he : Real.exp (-2 * t) * Real.exp (2 * t₀) = Real.exp (-2 * (t - t₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← mul_assoc, he]; simp
    dsimp only [v] at hmul
    rw [hl, hr] at hmul
    dsimp only [d₀] at hmul
    linear_combination hmul
  have hnorm_eq : ∀ (x : Fin 2 → ℝ) (y : Fin 1 → ℝ),
      ‖WithLp.toLp 1 (Sum.elim x y)‖ = |x 0| + |x 1| + |y 0| := fun x y ↦ by
    rw [PiLp.norm_eq_sum (p := 1) (by simp)]
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, Real.norm_eq_abs, add_assoc]
  rw [hnorm_eq, hnorm_eq]
  have he2_pos : 0 ≤ Real.exp (-2 * (t - t₀)) := Real.exp_nonneg _
  have he6_pos : 0 ≤ Real.exp (-6 * (t - t₀)) := Real.exp_nonneg _
  have he6_le : Real.exp (-6 * (t - t₀)) ≤ Real.exp (-2 * (t - t₀)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he1_bd : |w₁ t 0 - w₂ t 0| ≤ Real.exp (-2 * (t - t₀)) * |w₁ t₀ 0 - w₂ t₀ 0| +
      ((Real.exp (-2 * (t - t₀)) - Real.exp (-6 * (t - t₀))) / 4) * |z₁ t₀ 0 - z₂ t₀ 0| := by
    rw [he1_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg he2_pos, mul_comm]
    · rw [show ((z₁ t₀ 0 - z₂ t₀ 0) / 4) * (Real.exp (-2 * (t - t₀)) - Real.exp (-6 * (t - t₀))) =
        ((Real.exp (-2 * (t - t₀)) - Real.exp (-6 * (t - t₀))) / 4) * (z₁ t₀ 0 - z₂ t₀ 0) by ring,
        abs_mul, abs_of_nonneg (by linarith)]
  have he2_bd : |w₁ t 1 - w₂ t 1| = Real.exp (-2 * (t - t₀)) * |w₁ t₀ 1 - w₂ t₀ 1| := by
    rw [hw2 w₁ z₁ h1 t ht, hw2 w₂ z₂ h2 t ht, ← sub_mul, abs_mul, abs_of_nonneg he2_pos, mul_comm]
  have hez_bd : |z₁ t 0 - z₂ t 0| = Real.exp (-6 * (t - t₀)) * |z₁ t₀ 0 - z₂ t₀ 0| := by
    rw [hz_eq t ht, abs_mul, abs_of_nonneg he6_pos, mul_comm]
  have hexp_split : Real.exp (2 * t₀) * Real.exp (-2 * t) = Real.exp (-2 * (t - t₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h12 : |w₁ t 0 - w₂ t 0| + |w₁ t 1 - w₂ t 1| + |z₁ t 0 - z₂ t 0| ≤
      Real.exp (-2 * (t - t₀)) *
        (|w₁ t₀ 0 - w₂ t₀ 0| + |w₁ t₀ 1 - w₂ t₀ 1| + |z₁ t₀ 0 - z₂ t₀ 0|) := by
    nlinarith [abs_nonneg (z₁ t₀ 0 - z₂ t₀ 0)]
  simpa only [Pi.sub_apply, mul_assoc, hexp_split] using h12

/-- **Refutation of Corollary IV.4 without an initial output-sensitivity bound**:
although `cor4CounterexampleObserver` satisfies $\mu_1(J_M(t)) = -2 \le -2$ with $M = I_3$,
$\|M(t)^{-1}\|_1 \|M(t_0)\|_1 = 1$, and globally $\ell^1$-contracting observer DAE dynamics,
no uniform state-tracking bound $\|\hat{w}(t) - w(t)\|_1 \le c e^{-\alpha t}
\|\hat{w}(0) - w(0)\|_1$ can hold across all plant and observer trajectories. -/
theorem not_isObserver_cor4CounterexampleObserver :
    ¬ ∃ c > 0, ∃ α > 0, ∀ w z,
      cor4CounterexamplePlant.IsSolution 0 w z →
      ∀ w_hat z_hat, (cor4CounterexampleObserver.toDAE z).IsSolution 0 w_hat z_hat →
      ∀ t ≥ 0, ‖WithLp.toLp 1 (w_hat t - w t)‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp 1 (w_hat 0 - w 0)‖ := by
  rintro ⟨c, hc, α, hα, htrack⟩
  let η : ℝ := Real.exp (-2) - Real.exp (-6)
  have hη : 0 < η := sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * c * Real.exp (-α) / η)
  let R : ℝ := N
  have hR_nn : 0 ≤ R := Nat.cast_nonneg N
  have hbig : c * Real.exp (-α) < ((3 * R ^ 2 + 3 * R + 1) / 4) * η := by
    have hR_gt : 4 * c * Real.exp (-α) / η < R := hN
    have hmul : 4 * c * Real.exp (-α) < R * η := (div_lt_iff₀ hη).mp hR_gt
    have hle : R ≤ 3 * R ^ 2 + 3 * R + 1 := by nlinarith
    have hmul2 : R * η ≤ (3 * R ^ 2 + 3 * R + 1) * η := mul_le_mul_of_nonneg_right hle hη.le
    linarith
  let w : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then 0 else R * Real.exp (-2 * t)
  let z : ℝ → Fin 1 → ℝ := fun t _ ↦ R ^ 3 * Real.exp (-6 * t)
  let w_hat : ℝ → Fin 2 → ℝ := fun t i ↦
    if i = 0 then (((R + 1) ^ 3 - R ^ 3) / 4) * (Real.exp (-2 * t) - Real.exp (-6 * t))
    else (R + 1) * Real.exp (-2 * t)
  let z_hat : ℝ → Fin 1 → ℝ := fun t _ ↦ (R + 1) ^ 3 * Real.exp (-6 * t)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hplant : cor4CounterexamplePlant.IsSolution 0 w z := by
    rw [TimeVaryingPlant.isSolution_iff]; intro t _
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, cor4CounterexamplePlant_k, w, mul_zero]
        exact hasDerivAt_const t (0 : ℝ)
      · simp only [Fin.mk_one, Fin.isValue, h10, ↓reduceIte, cor4CounterexamplePlant_k, w]
        exact cor4_hasDerivAt_exp (-2) R t
    · ext _; simp only [w, z, cor4CounterexamplePlant_h, h10, ↓reduceIte, mul_pow]
      have hcube : Real.exp (-2 * t) ^ 3 = Real.exp (-6 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hcube]
  have hobs : (cor4CounterexampleObserver.toDAE z).IsSolution 0 w_hat z_hat := by
    rw [TimeVaryingDAE.isSolution_iff]; intro t _
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, TimeVaryingObserver.toDAE_f,
          Pi.add_apply, cor4CounterexampleObserver_k, cor4CounterexamplePlant_k,
          cor4CounterexampleObserver_l, w_hat, z_hat, z]
        have hder : HasDerivAt
            (fun s ↦ (((R + 1) ^ 3 - R ^ 3) / 4) * (Real.exp (-2 * s) - Real.exp (-6 * s)))
            ((((R + 1) ^ 3 - R ^ 3) / 4) * (-2 * Real.exp (-2 * t) - -6 * Real.exp (-6 * t)))
            t := by
          have h1 := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
          have h2 := ((hasDerivAt_id t).const_mul (-6 : ℝ)).exp
          exact ((h1.sub h2).const_mul (((R + 1) ^ 3 - R ^ 3) / 4)).congr_deriv
            (by simp only [id_eq, mul_one]; ring)
        exact hder.congr_deriv (by ring)
      · simp only [Fin.mk_one, Fin.isValue, h10, ↓reduceIte, TimeVaryingObserver.toDAE_f,
          Pi.add_apply, cor4CounterexampleObserver_k, cor4CounterexamplePlant_k,
          cor4CounterexampleObserver_l, add_zero, w_hat]
        exact cor4_hasDerivAt_exp (-2) (R + 1) t
    · ext _; simp only [TimeVaryingObserver.toDAE_g, Pi.sub_apply, cor4CounterexampleObserver_h,
        cor4CounterexamplePlant_h, w_hat, z_hat, h10, ↓reduceIte, Pi.zero_apply, sub_eq_zero,
        mul_pow]
      have hcube : Real.exp (-2 * t) ^ 3 = Real.exp (-6 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hcube]
  have hbd := htrack w z hplant w_hat z_hat hobs 1 (by norm_num)
  have h0_norm : ‖WithLp.toLp 1 (w_hat 0 - w 0)‖ = 1 := by
    rw [PiLp.norm_eq_sum (p := 1) (by simp), Fin.sum_univ_two]
    simp [w_hat, w, h10]
  have h1_norm_ge : ((3 * R ^ 2 + 3 * R + 1) / 4) * η ≤ ‖WithLp.toLp 1 (w_hat 1 - w 1)‖ := by
    rw [PiLp.norm_eq_sum (p := 1) (by simp), Fin.sum_univ_two]
    simp only [Fin.isValue, Pi.sub_apply, ENNReal.toReal_one, Real.rpow_one, one_div, inv_one,
      Real.norm_eq_abs, w_hat, w, ↓reduceIte, h10, sub_zero, mul_one]
    have hpoly : (R + 1) ^ 3 - R ^ 3 = 3 * R ^ 2 + 3 * R + 1 := by ring
    have hnn1 : 0 ≤ ((3 * R ^ 2 + 3 * R + 1) / 4) * η := mul_nonneg (by positivity) hη.le
    have heq : (((R + 1) ^ 3 - R ^ 3) / 4) * (Real.exp (-2) - Real.exp (-6)) =
        ((3 * R ^ 2 + 3 * R + 1) / 4) * η := by rw [hpoly]
    rw [heq, abs_of_nonneg hnn1]
    linarith [abs_nonneg ((R + 1) * Real.exp (-2) - R * Real.exp (-2))]
  rw [h0_norm, mul_one] at hbd
  simp only [mul_one] at hbd
  linarith

end Papers.arxiv_2312_06180
