module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Implicit augmented
   Lagrangian and generalized optimization", arXiv:2302.00363, https://arxiv.org/abs/2302.00363v2,
   DOI: https://doi.org/10.23952/jano.6.2024.2.08. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00363.ImplicitLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Oracle-Equipped Nonmonotone Descent Inner Solver and Safeguarded ALM Integration

Formalizes the oracle-equipped nonmonotone backtracking descent method for minimizing the implicit
augmented Lagrangian marginal objective $p_{\mu, \hat{y}}(x) := \inf_{z \in F} \{\psi(x, z) +
g(z)\}$, establishing finite backtracking, nonmonotone merit decrease, sublevel invariance,
asymptotic merit/cost convergence, subsequential $\Upsilon$-stationarity, finite termination for
$\varepsilon > 0$, and warm-started integration with the outer safeguarded ALM loop.

## Main declarations

- `steepest_descent_valid`, `GeneralizedProgram.exists_armijo_exponent`,
  `GeneralizedProgram.OracleDescentSequence` (`.γ`, `.surrogateGrad`, `.δ`, `.eq_of_halted`,
  `.active_descent_bounds`, `.innerObj_le_Φ`, `.antitone_Φ`, `.innerObj_le_Φ_zero`,
  `.paramValue_le_Φ_zero`), `GeneralizedProgram.exists_oracleDescentSequence`.
- `OracleDescentSequence.tendsto_Φ_and_innerObj`,
  `OracleDescentSequence.isUpsilonStationary_of_accPt`,
  `OracleDescentSequence.convergence_stationarity`,
  `OracleDescentSequence.finite_termination_of_accPt`,
  `OracleDescentSequence.finite_termination_sublevel`.
- `GeneralizedProgram.exists_almSequence_of_levelBounded`,
  `exists_nondegenerate_inner_outer_almSequence`.

## Source correspondence

Anchored to `arXiv:2302.00363v2` (`TeX/Alg/PANOCargmin.tex`, `TeX/Text/FB/PANOCargmin.tex`,
`TeX/Text/FB/PANOCConvergence.tex`, `TeX/Text/FB/Termination.tex`):
- , , ,
  , , ,
  : `steepest_descent_valid`, `GeneralizedProgram.OracleDescentSequence`,
  `GeneralizedProgram.exists_oracleDescentSequence`.
- , ,
  , :
  `GeneralizedProgram.exists_armijo_exponent`, `OracleDescentSequence.active_descent_bounds`,
  `OracleDescentSequence.innerObj_le_Φ`, `OracleDescentSequence.antitone_Φ`,
  `OracleDescentSequence.innerObj_le_Φ_zero`, `OracleDescentSequence.paramValue_le_Φ_zero`.
- : `OracleDescentSequence.tendsto_Φ_and_innerObj`.
- , :
  `OracleDescentSequence.isUpsilonStationary_of_accPt`,
  `OracleDescentSequence.convergence_stationarity`.
- , :
  `OracleDescentSequence.finite_termination_of_accPt`,
  `OracleDescentSequence.finite_termination_sublevel`,
  `GeneralizedProgram.exists_almSequence_of_levelBounded`.

## Formalization Notes

- Results invoking oracle nonemptiness or marginal finiteness/continuity inherit the strict
  prox-boundedness threshold bound $0 < \mu < \gamma_g$
  (`ENNReal.ofReal μ < highOrderProxThreshold P.g 2`) from .
-/

public section

namespace Papers.arxiv_2302_00363

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal InnerProductSpace

/-! ### Steepest-Descent Search Direction and Finite Backtracking -/

/-- For any $g_x \in E$, $\theta \in (0, 1)$, and $\omega \in (0, 1]$, the steepest-descent
direction $d := -g_x$ satisfies $\langle g_x, d \rangle \le -\theta \|g_x\| \|d\|$,
$\omega \|g_x\| \le \|d\|$, and $\langle g_x, d \rangle < 0$ whenever $g_x \neq 0$. -/
theorem steepest_descent_valid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g_x : E) {θ ω : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hω : ω ∈ Ioc (0 : ℝ) 1) :
    ⟪g_x, -g_x⟫_ℝ ≤ -θ * ‖g_x‖ * ‖-g_x‖ ∧ ω * ‖g_x‖ ≤ ‖-g_x‖ ∧ (g_x ≠ 0 → ⟪g_x, -g_x⟫_ℝ < 0) := by
  refine ⟨?_, ?_, fun hg ↦ ?_⟩
  · rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]; nlinarith [hθ.2, sq_nonneg ‖g_x‖]
  · rw [norm_neg]; nlinarith [hω.2, norm_nonneg g_x]
  · rw [inner_neg_right, real_inner_self_eq_norm_sq]; nlinarith [norm_pos_iff.2 hg]

private lemma inner_lt_zero_of_angle_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g_x d : E} {θ ω : ℝ} (hθ : 0 < θ) (hω : 0 < ω) (hg : 0 < ‖g_x‖)
    (hangle : ⟪g_x, d⟫_ℝ ≤ -θ * ‖g_x‖ * ‖d‖) (hnorm : ω * ‖g_x‖ ≤ ‖d‖) : ⟪g_x, d⟫_ℝ < 0 := by
  linarith [mul_pos (mul_pos hθ hg) (lt_of_lt_of_le (mul_pos hω hg) hnorm)]

namespace GeneralizedProgram

section SmoothHelpers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma continuous_gradient_innerSmooth_fst
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) (μ : ℝ) (yHat : F) :
    Continuous (fun q : E × F ↦ gradient (fun u ↦ P.innerSmooth μ yHat (u, q.2)) q.1) := by
  have hcd : ContDiff ℝ 1 (P.innerSmooth μ yHat) := hP.contDiff_innerSmooth μ yHat
  have heq : (fun q : E × F ↦ gradient (fun u ↦ P.innerSmooth μ yHat (u, q.2)) q.1) =
      fun q : E × F ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (P.innerSmooth μ yHat) q).comp (ContinuousLinearMap.inl ℝ E F)) := by
    ext ⟨x, z⟩; dsimp only
    have h1 : HasFDerivAt (fun u : E ↦ (u, z)) (ContinuousLinearMap.inl ℝ E F) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
    have hcomp : fderiv ℝ (fun u : E ↦ P.innerSmooth μ yHat (u, z)) x =
        (fderiv ℝ (P.innerSmooth μ yHat) (x, z)).comp (ContinuousLinearMap.inl ℝ E F) :=
      (((hcd.differentiable one_ne_zero (x, z)).hasFDerivAt).comp x h1).fderiv
    rw [gradient, hcomp]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((((ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip
      (ContinuousLinearMap.inl ℝ E F)).continuous).comp (hcd.continuous_fderiv one_ne_zero))

private lemma hasDerivAt_innerSmooth_line [CompleteSpace F] {P : GeneralizedProgram E F}
    (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ) (yHat : F) (x d : E) (z : F) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ P.innerSmooth μ yHat (x + τ • d, z))
      ⟪gradient (fun u ↦ P.innerSmooth μ yHat (u, z)) (x + t • d), d⟫_ℝ t := by
  have hgrad := P.hasGradientAt_innerSmooth_fst yHat (x + t • d) z hP.contDiff_f hP.contDiff_c hμ
  rw [← hgrad.gradient] at hgrad
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • d) d t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const d).const_add x
  exact (hasGradientAt_iff_hasFDerivAt.1 hgrad).comp_hasDerivAt t hline

end SmoothHelpers

private lemma innerObj_sub_le_innerSmooth_sub
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) {yHat : F} {x : E} {z : F}
    (hz : z ∈ P.alOracle μ x yHat) (u : E) :
    P.innerObj μ yHat u - P.innerObj μ yHat x ≤
      P.innerSmooth μ yHat (u, z) - P.innerSmooth μ yHat (x, z) := by
  have hz' : z ∈ paramArgmin (P.innerExplicit μ yHat) x :=
    (P.paramArgmin_innerExplicit_eq_alOracle hμ.ne' x yHat).symm ▸ hz
  have hgz_top : P.g z ≠ ⊤ := fun htop ↦ apply_ne_top_of_mem_paramArgmin hz'
    (by rw [innerExplicit_apply, htop, EReal.coe_add_top])
  have hgz_coe : (((P.g z).toReal : ℝ) : EReal) = P.g z :=
    EReal.coe_toReal hgz_top (hP.proper_g.ne_bot z)
  have hx_eq : P.innerObj μ yHat x = P.innerSmooth μ yHat (x, z) + (P.g z).toReal :=
    EReal.coe_eq_coe_iff.1 (by conv_lhs =>
      rw [← hP.paramValue_innerExplicit_eq_coe_innerObj hμ hμ_lt yHat x, ← hz'.2.2,
        innerExplicit_apply, ← hgz_coe, ← EReal.coe_add])
  have hu_le : P.innerObj μ yHat u ≤ P.innerSmooth μ yHat (u, z) + (P.g z).toReal :=
    EReal.coe_le_coe_iff.1 (by
      rw [← hP.paramValue_innerExplicit_eq_coe_innerObj hμ hμ_lt yHat u]
      exact (paramValue_le (P.innerExplicit μ yHat) u z).trans_eq
        (by conv_lhs => rw [innerExplicit_apply, ← hgz_coe, ← EReal.coe_add]))
  linarith

/-! ### Oracle-Equipped Nonmonotone Descent Trajectory and Existence -/

section Trajectory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Trajectory of the oracle-equipped nonmonotone backtracking descent method for $p_{\mu, \hat{y}}$
with tolerance $\varepsilon \in \mathbb{R}$. Active steps occur when
$\|\nabla p_j\| > \max(\varepsilon, 0)$; once $\|\nabla p_j\| \le \max(\varepsilon, 0)$, the
primal-slack iterates stutter while the convex-combination merit update holds for all $j$. -/
structure OracleDescentSequence (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) (ε : ℝ) where
  /-- Armijo sufficient-decrease parameter $\alpha \in (0, 1)$. -/
  α : ℝ
  /-- Membership $\alpha \in (0, 1)$. -/
  hα : α ∈ Ioo (0 : ℝ) 1
  /-- Backtracking contraction factor $\beta \in (0, 1)$. -/
  β : ℝ
  /-- Membership $\beta \in (0, 1)$. -/
  hβ : β ∈ Ioo (0 : ℝ) 1
  /-- Search-direction angle parameter $\theta \in (0, 1)$. -/
  θ : ℝ
  /-- Membership $\theta \in (0, 1)$. -/
  hθ : θ ∈ Ioo (0 : ℝ) 1
  /-- Search-direction norm scaling parameter $\omega \in (0, 1]$. -/
  ω : ℝ
  /-- Membership $\omega \in (0, 1]$. -/
  hω : ω ∈ Ioc (0 : ℝ) 1
  /-- Nonmonotone merit relaxation parameter $\nu \in (0, 1]$. -/
  ν : ℝ
  /-- Membership $\nu \in (0, 1]$. -/
  hν : ν ∈ Ioc (0 : ℝ) 1
  /-- Primal iterate sequence $x_j \in E$. -/
  x : ℕ → E
  /-- Oracle slack certificate sequence $z_j \in F$. -/
  z : ℕ → F
  /-- Search direction sequence $d_j \in E$. -/
  d : ℕ → E
  /-- Backtracking exponent sequence $\ell_j \in \mathbb{N}$. -/
  ℓ : ℕ → ℕ
  /-- Nonmonotone merit sequence $\Phi_j \in \mathbb{R}$. -/
  Φ : ℕ → ℝ
  /-- Initial merit value $\Phi_0 = p_{\mu, \hat{y}}(x_0)$. -/
  Φ_zero : Φ 0 = P.innerObj μ yHat (x 0)
  /-- Slack oracle membership $z_j \in \mathbf{S}_\mu(x_j, \hat{y})$ at every iteration. -/
  z_mem : ∀ j, z j ∈ P.alOracle μ (x j) yHat
  /-- Convex-combination merit update at every iteration. -/
  merit_update : ∀ j, Φ (j + 1) = (1 - ν) * Φ j + ν * P.innerObj μ yHat (x (j + 1))
  /-- Sufficient descent angle condition at every active step. -/
  dir_angle : ∀ j, max ε 0 < ‖gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j)‖ →
    ⟪gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j), d j⟫_ℝ ≤
      -θ * ‖gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j)‖ * ‖d j‖
  /-- Search-direction lower norm bound at every active step. -/
  dir_norm : ∀ j, max ε 0 < ‖gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j)‖ →
    ω * ‖gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j)‖ ≤ ‖d j‖
  /-- Nonmonotone Armijo acceptance condition at every active step. -/
  armijo_accept : ∀ j, max ε 0 < ‖gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j)‖ →
    P.innerObj μ yHat (x j + (β ^ ℓ j) • d j) ≤
      Φ j + α * (β ^ ℓ j) * ⟪gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j), d j⟫_ℝ
  /-- Minimality of the backtracking exponent $\ell_j$ at every active step. -/
  armijo_minimal : ∀ j, max ε 0 < ‖gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j)‖ →
    ∀ m < ℓ j, Φ j + α * (β ^ m) *
      ⟪gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j), d j⟫_ℝ <
        P.innerObj μ yHat (x j + (β ^ m) • d j)
  /-- Tentative-step improvement bound at every active step. -/
  next_le : ∀ j, max ε 0 < ‖gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j)‖ →
    P.innerObj μ yHat (x (j + 1)) ≤ P.innerObj μ yHat (x j + (β ^ ℓ j) • d j)
  /-- Stutter behavior once $\|\nabla p_j\| \le \max(\varepsilon, 0)$. -/
  stutter : ∀ j, ‖gradient (fun u ↦ P.innerSmooth μ yHat (u, z j)) (x j)‖ ≤ max ε 0 →
    x (j + 1) = x j ∧ z (j + 1) = z j ∧ d j = 0 ∧ ℓ j = 0

namespace OracleDescentSequence

variable {P : GeneralizedProgram E F} {μ : ℝ} {yHat : F} {ε : ℝ}

/-- Accepted backtracking stepsize $\gamma_j := \beta^{\ell_j}$. -/
noncomputable def γ (seq : P.OracleDescentSequence μ yHat ε) (j : ℕ) : ℝ := seq.β ^ seq.ℓ j

/-- Definitional unfolding of `OracleDescentSequence.γ`. -/
theorem γ_def (seq : P.OracleDescentSequence μ yHat ε) : seq.γ = fun j ↦ seq.β ^ seq.ℓ j := by rfl

@[simp, grind =]
theorem γ_apply (seq : P.OracleDescentSequence μ yHat ε) (j : ℕ) :
    seq.γ j = seq.β ^ seq.ℓ j := by rfl

/-- Positivity $\gamma_j > 0$ of the backtracking stepsize. -/
theorem γ_pos (seq : P.OracleDescentSequence μ yHat ε) (j : ℕ) : 0 < seq.γ j :=
  pow_pos seq.hβ.1 (seq.ℓ j)

/-- Surrogate gradient $\nabla p_j := \nabla_x \psi(x_j, z_j)$. -/
noncomputable def surrogateGrad (seq : P.OracleDescentSequence μ yHat ε) (j : ℕ) : E :=
  gradient (fun u ↦ P.innerSmooth μ yHat (u, seq.z j)) (seq.x j)

/-- Definitional unfolding of `OracleDescentSequence.surrogateGrad`. -/
theorem surrogateGrad_def (seq : P.OracleDescentSequence μ yHat ε) :
    seq.surrogateGrad = fun j ↦ gradient (fun u ↦ P.innerSmooth μ yHat (u, seq.z j)) (seq.x j) := by
  rfl

@[simp, grind =]
theorem surrogateGrad_apply (seq : P.OracleDescentSequence μ yHat ε) (j : ℕ) :
    seq.surrogateGrad j = gradient (fun u ↦ P.innerSmooth μ yHat (u, seq.z j)) (seq.x j) := by rfl

/-- Directional Armijo increment $\delta_j := \alpha \gamma_j \langle \nabla p_j, d_j \rangle$. -/
noncomputable def δ (seq : P.OracleDescentSequence μ yHat ε) (j : ℕ) : ℝ :=
  seq.α * seq.γ j * ⟪seq.surrogateGrad j, seq.d j⟫_ℝ

/-- Definitional unfolding of `OracleDescentSequence.δ`. -/
theorem δ_def (seq : P.OracleDescentSequence μ yHat ε) :
    seq.δ = fun j ↦ seq.α * seq.γ j * ⟪seq.surrogateGrad j, seq.d j⟫_ℝ := by rfl

@[simp, grind =]
theorem δ_apply (seq : P.OracleDescentSequence μ yHat ε) (j : ℕ) :
    seq.δ j = seq.α * seq.γ j * ⟪seq.surrogateGrad j, seq.d j⟫_ℝ := by rfl

/-- Once $\|\nabla p_{j_0}\| \le \max(\varepsilon, 0)$, all subsequent iterates remain fixed. -/
theorem eq_of_halted (seq : P.OracleDescentSequence μ yHat ε) {j₀ : ℕ}
    (hhalt : ‖seq.surrogateGrad j₀‖ ≤ max ε 0) :
    ∀ k ≥ j₀, seq.x k = seq.x j₀ ∧ seq.z k = seq.z j₀ ∧ ‖seq.surrogateGrad k‖ ≤ max ε 0 := by
  intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => exact ⟨rfl, rfl, hhalt⟩
  | succ m ih =>
    rcases ih (Nat.le_add_right j₀ m) with ⟨hx, hz, hg⟩
    rcases seq.stutter (j₀ + m) hg with ⟨hx', hz', -, -⟩
    have hx_n : seq.x (j₀ + (m + 1)) = seq.x j₀ := by rw [← Nat.add_assoc, hx', hx]
    have hz_n : seq.z (j₀ + (m + 1)) = seq.z j₀ := by rw [← Nat.add_assoc, hz', hz]
    exact ⟨hx_n, hz_n, by simpa [surrogateGrad_apply, hx_n, hz_n] using hhalt⟩

/-! ### Nonmonotone Descent Bounds and Sublevel-Set Invariance -/

/-- Active-step descent bounds: $\delta_j < 0$, $p_{\mu, \hat{y}}(x_{j+1}) \le \Phi_j + \delta_j$,
and $p_{\mu, \hat{y}}(x_{j+1}) \le \Phi_{j+1} \le \Phi_j + \nu \delta_j$. -/
theorem active_descent_bounds (seq : P.OracleDescentSequence μ yHat ε) {j : ℕ}
    (hact : max ε 0 < ‖seq.surrogateGrad j‖) :
    seq.δ j < 0 ∧ P.innerObj μ yHat (seq.x (j + 1)) ≤ seq.Φ j + seq.δ j ∧
      P.innerObj μ yHat (seq.x (j + 1)) ≤ seq.Φ (j + 1) ∧
      seq.Φ (j + 1) ≤ seq.Φ j + seq.ν * seq.δ j := by
  have hg_pos : 0 < ‖seq.surrogateGrad j‖ := lt_of_le_of_lt (le_max_right ε 0) hact
  have hinn := inner_lt_zero_of_angle_norm seq.hθ.1 seq.hω.1 hg_pos
    (seq.dir_angle j hact) (seq.dir_norm j hact)
  have hδ_neg : seq.δ j < 0 := mul_neg_of_pos_of_neg (mul_pos seq.hα.1 (seq.γ_pos j)) hinn
  have hnext : P.innerObj μ yHat (seq.x (j + 1)) ≤ seq.Φ j + seq.δ j :=
    (seq.next_le j hact).trans (seq.armijo_accept j hact)
  refine ⟨hδ_neg, hnext, ?_, ?_⟩ <;> rw [seq.merit_update j] <;> nlinarith [seq.hν.1, seq.hν.2]

/-- At every iteration $j \in \mathbb{N}$, $p_{\mu, \hat{y}}(x_j) \le \Phi_j$. -/
theorem innerObj_le_Φ (seq : P.OracleDescentSequence μ yHat ε) :
    ∀ j : ℕ, P.innerObj μ yHat (seq.x j) ≤ seq.Φ j
  | 0 => seq.Φ_zero.symm.le
  | j + 1 => by
    by_cases hact : max ε 0 < ‖seq.surrogateGrad j‖
    · exact (seq.active_descent_bounds hact).2.2.1
    · push Not at hact; have hih := seq.innerObj_le_Φ j
      rw [seq.merit_update j, (seq.stutter j hact).1]; nlinarith [seq.hν.1, seq.hν.2]

/-- The merit sequence $\{\Phi_j\}_{j \in \mathbb{N}}$ is antitone (nonincreasing). -/
theorem antitone_Φ (seq : P.OracleDescentSequence μ yHat ε) : Antitone seq.Φ :=
  antitone_nat_of_succ_le fun j ↦ by
    by_cases hact : max ε 0 < ‖seq.surrogateGrad j‖
    · rcases seq.active_descent_bounds hact with ⟨hδ, -, -, hup⟩; nlinarith [seq.hν.1]
    · push Not at hact; have hle := seq.innerObj_le_Φ j
      rw [seq.merit_update j, (seq.stutter j hact).1]; nlinarith [seq.hν.1, seq.hν.2]

/-- Sublevel-set invariance $p_{\mu, \hat{y}}(x_j) \le \Phi_0 = p_{\mu, \hat{y}}(x_0)$. -/
theorem innerObj_le_Φ_zero (seq : P.OracleDescentSequence μ yHat ε) (j : ℕ) :
    P.innerObj μ yHat (seq.x j) ≤ seq.Φ 0 ∧ seq.Φ 0 = P.innerObj μ yHat (seq.x 0) :=
  ⟨(seq.innerObj_le_Φ j).trans (seq.antitone_Φ (Nat.zero_le j)), seq.Φ_zero⟩

/-- Extended-real sublevel finiteness and invariance for $\mu \neq 0$:
$\inf_z P_{\mu, \hat{y}}(x_j, z) = (p_{\mu, \hat{y}}(x_j) : \overline{\mathbb{R}}) \le \Phi_0 <
\top$. -/
theorem paramValue_le_Φ_zero (seq : P.OracleDescentSequence μ yHat ε) (hμ : μ ≠ 0) (j : ℕ) :
    paramValue (P.innerExplicit μ yHat) (seq.x j) = (P.innerObj μ yHat (seq.x j) : EReal) ∧
      paramValue (P.innerExplicit μ yHat) (seq.x j) ≤ (seq.Φ 0 : EReal) ∧
      (seq.Φ 0 : EReal) < ⊤ := by
  have hz : seq.z j ∈ paramArgmin (P.innerExplicit μ yHat) (seq.x j) :=
    (P.paramArgmin_innerExplicit_eq_alOracle hμ (seq.x j) yHat).symm ▸ seq.z_mem j
  have hcoe : paramValue (P.innerExplicit μ yHat) (seq.x j) =
      (P.innerObj μ yHat (seq.x j) : EReal) := by
    rw [innerObj_apply]
    exact (EReal.coe_toReal (paramValue_ne_top_of_mem_paramArgmin hz)
      (paramValue_ne_bot_of_mem_paramArgmin hz)).symm
  exact ⟨hcoe, hcoe ▸ EReal.coe_le_coe_iff.2 (seq.innerObj_le_Φ_zero j).1, EReal.coe_lt_top _⟩

private lemma tendsto_Φ_and_innerObj_of_bddBelow (seq : P.OracleDescentSequence μ yHat ε)
    (hbdd : BddBelow (Set.range seq.Φ)) :
    ∃ pStar : ℝ, (∀ j, pStar ≤ seq.Φ j) ∧ Tendsto seq.Φ atTop (𝓝 pStar) ∧
      Tendsto (fun j ↦ P.innerObj μ yHat (seq.x j)) atTop (𝓝 pStar) := by
  let pStar : ℝ := ⨅ j, seq.Φ j
  have htend_Φ : Tendsto seq.Φ atTop (𝓝 pStar) := tendsto_atTop_ciInf seq.antitone_Φ hbdd
  have hid : ∀ j, P.innerObj μ yHat (seq.x (j + 1)) =
      seq.ν⁻¹ * (seq.Φ (j + 1) - seq.Φ j) + seq.Φ j := fun j ↦ by
    have hupd := seq.merit_update j; field_simp [seq.hν.1.ne']; linarith
  have htend_succ : Tendsto (fun j ↦ P.innerObj μ yHat (seq.x (j + 1))) atTop (𝓝 pStar) := by
    have hsub : Tendsto (fun j ↦ seq.ν⁻¹ * (seq.Φ (j + 1) - seq.Φ j) + seq.Φ j)
        atTop (𝓝 (seq.ν⁻¹ * (pStar - pStar) + pStar)) :=
      (((htend_Φ.comp (tendsto_add_atTop_nat 1)).sub htend_Φ).const_mul seq.ν⁻¹).add htend_Φ
    rw [sub_self, mul_zero, zero_add] at hsub; exact hsub.congr fun j ↦ (hid j).symm
  exact ⟨pStar, fun j ↦ ciInf_le hbdd j, htend_Φ, (tendsto_add_atTop_iff_nat 1).1 htend_succ⟩

end OracleDescentSequence

end Trajectory

section InnerFiniteF

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P : GeneralizedProgram E F}

/-- Finite Armijo backtracking for $p_{\mu, \hat{y}}$: whenever $z \in \mathbf{S}_\mu(x, \hat{y})$,
$p_{\mu, \hat{y}}(x) \le \Phi$, and $\langle \nabla_x \psi(x, z), d \rangle < 0$, there exists
$\ell \in \mathbb{N}$ with
$p_{\mu, \hat{y}}(x + \beta^\ell d) \le \Phi + \alpha \beta^\ell \langle \nabla_x \psi(x, z), d
\rangle$. -/
theorem exists_armijo_exponent (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F)
    {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    {x : E} {z : F} (hz : z ∈ P.alOracle μ x yHat) {Φ : ℝ} (hΦ : P.innerObj μ yHat x ≤ Φ)
    {d : E} (hd : ⟪gradient (fun u ↦ P.innerSmooth μ yHat (u, z)) x, d⟫_ℝ < 0) :
    ∃ ℓ : ℕ, P.innerObj μ yHat (x + (β ^ ℓ) • d) ≤
      Φ + α * (β ^ ℓ) * ⟪gradient (fun u ↦ P.innerSmooth μ yHat (u, z)) x, d⟫_ℝ := by
  set g_x : E := gradient (fun u ↦ P.innerSmooth μ yHat (u, z)) x
  have hderiv0 : HasDerivAt (fun τ : ℝ ↦ P.innerSmooth μ yHat (x + τ • d, z)) ⟪g_x, d⟫_ℝ 0 := by
    simpa [g_x] using hasDerivAt_innerSmooth_line hP hμ yHat x d z 0
  have hpow : Tendsto (fun ℓ : ℕ ↦ β ^ ℓ) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2,
      Filter.Eventually.of_forall fun ℓ ↦ pow_ne_zero ℓ hβ.1.ne'⟩
  have htend := (hasDerivAt_iff_tendsto_slope_zero.1 hderiv0).comp hpow
  obtain ⟨ℓ, hℓ⟩ := ((tendsto_order.1 htend).2 (α * ⟪g_x, d⟫_ℝ) (by nlinarith [hα.2])).exists
  simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hℓ
  rw [smul_eq_mul, inv_mul_lt_iff₀ (pow_pos hβ.1 ℓ)] at hℓ
  exact ⟨ℓ, by nlinarith [innerObj_sub_le_innerSmooth_sub hP hμ hμ_lt hz (x + (β ^ ℓ) • d)]⟩

/-- Constructive existence of a trajectory of the oracle-equipped nonmonotone descent method from
any starting point $x_0 \in E$ under `StandingAssumptions` and $0 < \mu < \gamma_g$. -/
theorem exists_oracleDescentSequence (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F) (ε : ℝ)
    {α β θ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {ω ν : ℝ} (hω : ω ∈ Ioc (0 : ℝ) 1) (hν : ν ∈ Ioc (0 : ℝ) 1) (x₀ : E) :
    ∃ seq : P.OracleDescentSequence μ yHat ε, seq.x 0 = x₀ ∧
      seq.α = α ∧ seq.β = β ∧ seq.θ = θ ∧ seq.ω = ω ∧ seq.ν = ν := by
  classical
  let pickZ : E → F := fun u ↦ (hP.nonempty_alOracle hμ hμ_lt u yHat).some
  have hpickZ : ∀ u : E, pickZ u ∈ P.alOracle μ u yHat :=
    fun u ↦ (hP.nonempty_alOracle hμ hμ_lt u yHat).some_mem
  let State := { s : E × F × ℝ // s.2.1 ∈ P.alOracle μ s.1 yHat ∧ P.innerObj μ yHat s.1 ≤ s.2.2 }
  let step : State → State × E × ℕ := fun s ↦
    let g_x := gradient (fun u ↦ P.innerSmooth μ yHat (u, s.1.2.1)) s.1.1
    if hact : max ε 0 < ‖g_x‖ then
      have hd_neg : ⟪g_x, -g_x⟫_ℝ < 0 := (steepest_descent_valid g_x hθ hω).2.2
        (norm_pos_iff.1 (lt_of_le_of_lt (le_max_right ε 0) hact))
      let hex := P.exists_armijo_exponent hP hμ hμ_lt yHat hα hβ s.2.1 s.2.2 hd_neg
      let ℓ := Nat.find hex; let xN := s.1.1 + (β ^ ℓ) • (-g_x)
      (⟨(xN, pickZ xN, (1 - ν) * s.1.2.2 + ν * P.innerObj μ yHat xN), hpickZ xN, by
        have hdec := mul_neg_of_pos_of_neg (mul_pos hα.1 (pow_pos hβ.1 ℓ)) hd_neg
        nlinarith [Nat.find_spec hex, hν.1, hν.2]⟩, -g_x, ℓ)
    else
      (⟨(s.1.1, s.1.2.1, (1 - ν) * s.1.2.2 + ν * P.innerObj μ yHat s.1.1), s.2.1, by
        nlinarith [s.2.2, hν.1, hν.2]⟩, 0, 0)
  let st : ℕ → State := fun j ↦
    (fun s ↦ (step s).1)^[j] ⟨(x₀, pickZ x₀, P.innerObj μ yHat x₀), hpickZ x₀, le_rfl⟩
  have hst : ∀ j, st (j + 1) = (step (st j)).1 :=
    fun j ↦ Function.iterate_succ_apply' (fun s ↦ (step s).1) j _
  refine ⟨{
    α := α, hα := hα, β := β, hβ := hβ, θ := θ, hθ := hθ, ω := ω, hω := hω, ν := ν, hν := hν
    x := fun j ↦ (st j).1.1, z := fun j ↦ (st j).1.2.1
    d := fun j ↦ (step (st j)).2.1, ℓ := fun j ↦ (step (st j)).2.2, Φ := fun j ↦ (st j).1.2.2
    Φ_zero := rfl, z_mem := fun j ↦ (st j).2.1
    merit_update := fun j ↦ by rw [hst j]; dsimp only [step]; split_ifs <;> rfl
    dir_angle := fun j _ ↦ by dsimp only [step]; split_ifs; exact (steepest_descent_valid _ hθ hω).1
    dir_norm := fun j _ ↦ by
      dsimp only [step]; split_ifs; exact (steepest_descent_valid _ hθ hω).2.1
    armijo_accept := fun j hact ↦ by
      have hd_neg := (steepest_descent_valid _ hθ hω).2.2
        (norm_pos_iff.1 (lt_of_le_of_lt (le_max_right ε 0) hact))
      dsimp only [step]; split_ifs; dsimp only
      exact Nat.find_spec (P.exists_armijo_exponent hP hμ hμ_lt yHat hα hβ (st j).2.1 (st j).2.2
        hd_neg)
    armijo_minimal := fun j _ m hm ↦ by
      dsimp only [step] at hm ⊢; split_ifs at hm ⊢; exact not_le.1 (Nat.find_min _ hm)
    next_le := fun j _ ↦ by rw [hst j]; dsimp only [step]; split_ifs; exact le_rfl
    stutter := fun j hhalt ↦ by
      rw [hst j]; dsimp only [step]; split_ifs with h
      · exact False.elim ((not_lt_of_ge hhalt) h)
      · exact ⟨rfl, rfl, rfl, rfl⟩ }, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Asymptotic Merit Convergence and Global Subsequential Stationarity -/

namespace OracleDescentSequence

/-- Under `StandingAssumptions`, $0 < \mu < \gamma_g$, and `InnerWellPosed`, $\{\Phi_j\}$ and
$\{p_{\mu, \hat{y}}(x_j)\}$ for $\varepsilon = 0$ converge to a common finite limit
$p_\ast \ge \inf_x p_{\mu, \hat{y}}(x)$, with $\{\Phi_j\}$ converging monotonically from above. -/
theorem tendsto_Φ_and_innerObj (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) {yHat : F}
    (hwp : P.InnerWellPosed μ yHat) (seq : P.OracleDescentSequence μ yHat 0) :
    ∃ pStar : ℝ, (⨅ x : E, P.innerObj μ yHat x) ≤ pStar ∧ (∀ j, pStar ≤ seq.Φ j) ∧
      Tendsto seq.Φ atTop (𝓝 pStar) ∧
      Tendsto (fun j ↦ P.innerObj μ yHat (seq.x j)) atTop (𝓝 pStar) := by
  have hbdd_p := (hP.innerWellPosed_iff_bddBelow hμ hμ_lt yHat).1 hwp
  have hlow_Φ : ∀ j, (⨅ x : E, P.innerObj μ yHat x) ≤ seq.Φ j :=
    fun j ↦ (ciInf_le hbdd_p (seq.x j)).trans (seq.innerObj_le_Φ j)
  obtain ⟨pStar, hle, htΦ, htp⟩ :=
    seq.tendsto_Φ_and_innerObj_of_bddBelow ⟨_, by rintro _ ⟨j, rfl⟩; exact hlow_Φ j⟩
  exact ⟨pStar, ge_of_tendsto htΦ (Filter.Eventually.of_forall hlow_Φ), hle, htΦ, htp⟩

private lemma bddBelow_Φ_of_tendsto_subseq (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) {yHat : F} {ε : ℝ}
    (seq : P.OracleDescentSequence μ yHat ε) {xStar : E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    BddBelow (Set.range seq.Φ) := by
  have hval := ((hP.locallyLipschitz_innerObj hμ hμ_lt yHat).continuous.tendsto xStar).comp hx
  refine ⟨P.innerObj μ yHat xStar, ?_⟩; rintro _ ⟨j, rfl⟩; refine le_of_tendsto hval ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  exact (seq.innerObj_le_Φ (φ i)).trans (seq.antitone_Φ (hi.trans (hφ.id_le i)))

end OracleDescentSequence

end InnerFiniteF

namespace OracleDescentSequence

private lemma exists_strictMono_of_frequently {p : ℕ → Prop} (h : ∀ N, ∃ i ≥ N, p i) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, p (ψ k) := by
  choose idx hge hp using h
  let ψ : ℕ → ℕ := fun k ↦ Nat.rec (idx 0) (fun _ prev ↦ idx (prev + 1)) k
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hge (ψ k + 1)), fun k ↦ ?_⟩
  cases k with | zero => exact hp 0 | succ k => exact hp (ψ k + 1)

section FiniteDimConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P : GeneralizedProgram E F}

private lemma tendsto_surrogateGrad_zero_of_forall_active (hP : P.StandingAssumptions) {μ : ℝ}
    (hμ : 0 < μ) (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) {yHat : F}
    (seq : P.OracleDescentSequence μ yHat 0) (hact_all : ∀ j, max (0 : ℝ) 0 < ‖seq.surrogateGrad j‖)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    Tendsto (seq.surrogateGrad ∘ φ) atTop (𝓝 0) := by
  obtain ⟨pStar, -, htΦ, -⟩ :=
    seq.tendsto_Φ_and_innerObj_of_bddBelow (seq.bddBelow_Φ_of_tendsto_subseq hP hμ hμ_lt hφ hx)
  have hδ_zero : Tendsto seq.δ atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ((htΦ.comp (tendsto_add_atTop_nat 1)).sub htΦ).const_mul seq.ν⁻¹)
    tendsto_const_nhds
    (fun j ↦ by
      rw [inv_mul_le_iff₀ seq.hν.1]; linarith [(seq.active_descent_bounds (hact_all j)).2.2.2])
    fun j ↦ (seq.active_descent_bounds (hact_all j)).1.le
  have hprod_zero : Tendsto (fun j ↦ seq.γ j * ‖seq.surrogateGrad j‖ * ‖seq.d j‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [neg_zero, mul_zero] using hδ_zero.neg.const_mul (seq.α * seq.θ)⁻¹)
      (fun j ↦ mul_nonneg (mul_nonneg (seq.γ_pos j).le (norm_nonneg _)) (norm_nonneg _)) fun j ↦ ?_
    rw [le_inv_mul_iff₀ (mul_pos seq.hα.1 seq.hθ.1), δ_apply]
    have hang := seq.dir_angle j (hact_all j); rw [← surrogateGrad_apply] at hang
    have hmul := mul_le_mul_of_nonneg_left hang (mul_pos seq.hα.1 (seq.γ_pos j)).le
    linarith [show (seq.α * seq.γ j) * (-seq.θ * ‖seq.surrogateGrad j‖ * ‖seq.d j‖) =
      -(seq.α * seq.θ * (seq.γ j * ‖seq.surrogateGrad j‖ * ‖seq.d j‖)) by ring]
  by_contra hnot_tend
  have hfreq_ex : ∃ ε₀ > (0 : ℝ), ∀ N, ∃ i ≥ N, ε₀ ≤ ‖seq.surrogateGrad (φ i)‖ := by
    by_contra hall; push Not at hall
    exact hnot_tend (tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_order.2
      ⟨fun _ hb ↦ Filter.Eventually.of_forall fun i ↦ lt_of_lt_of_le hb (norm_nonneg _),
       fun b hb ↦ eventually_atTop.2 ⟨(hall b hb).choose, fun i ↦ (hall b hb).choose_spec i⟩⟩))
  obtain ⟨ε₀, hε₀_pos, hfreq⟩ := hfreq_ex
  obtain ⟨ψ₁, hψ₁, hg_ge⟩ := exists_strictMono_of_frequently hfreq
  let σ₁ : ℕ → ℕ := fun k ↦ φ (ψ₁ k)
  have hx_σ₁ : Tendsto (seq.x ∘ σ₁) atTop (𝓝 xStar) := hx.comp hψ₁.tendsto_atTop
  have hd_pos : ∀ k, 0 < ‖seq.d (σ₁ k)‖ := fun k ↦
    lt_of_lt_of_le (mul_pos seq.hω.1 (lt_of_lt_of_le hε₀_pos (hg_ge k)))
      (seq.dir_norm (σ₁ k) (hact_all _))
  have hγd_zero : Tendsto (fun k ↦ seq.γ (σ₁ k) * ‖seq.d (σ₁ k)‖) atTop (𝓝 0) := by
    have hp : Tendsto (fun k ↦ seq.γ (σ₁ k) * ‖seq.surrogateGrad (σ₁ k)‖ * ‖seq.d (σ₁ k)‖)
        atTop (𝓝 0) := hprod_zero.comp (hφ.comp hψ₁).tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hp.const_mul ε₀⁻¹)
      (fun k ↦ mul_nonneg (seq.γ_pos _).le (norm_nonneg _)) fun k ↦ ?_
    rw [le_inv_mul_iff₀ hε₀_pos]
    have hmul := mul_le_mul_of_nonneg_right (hg_ge k)
      (mul_nonneg (seq.γ_pos (σ₁ k)).le (norm_nonneg (seq.d (σ₁ k))))
    dsimp only [σ₁] at hmul ⊢
    linarith [show ‖seq.surrogateGrad (φ (ψ₁ k))‖ * (seq.γ (φ (ψ₁ k)) * ‖seq.d (φ (ψ₁ k))‖) =
      seq.γ (φ (ψ₁ k)) * ‖seq.surrogateGrad (φ (ψ₁ k))‖ * ‖seq.d (φ (ψ₁ k))‖ by ring]
  have hev_ℓ_pos : ∀ᶠ k in atTop, 1 ≤ seq.ℓ (σ₁ k) := by
    filter_upwards [(tendsto_order.1 hγd_zero).2 (seq.ω * ε₀) (mul_pos seq.hω.1 hε₀_pos)] with k hk
    by_contra hℓ0; have h0 : seq.ℓ (σ₁ k) = 0 := by omega
    rw [γ_apply, h0, pow_zero, one_mul] at hk
    linarith [(mul_le_mul_of_nonneg_left (hg_ge k) seq.hω.1.le).trans
      (seq.dir_norm (σ₁ k) (hact_all _))]
  let uDir : ℕ → E := fun k ↦ ‖seq.d (σ₁ k)‖⁻¹ • seq.d (σ₁ k)
  have huDir_mem : ∀ k, uDir k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    simp [uDir, norm_smul, inv_mul_cancel₀ (hd_pos k).ne']
  let τ : ℕ → ℝ := fun k ↦ seq.β ^ (seq.ℓ (σ₁ k) - 1) * ‖seq.d (σ₁ k)‖
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ mul_pos (pow_pos seq.hβ.1 _) (hd_pos k)
  have hτ_smul : ∀ k, τ k • uDir k = (seq.β ^ (seq.ℓ (σ₁ k) - 1)) • seq.d (σ₁ k) := fun k ↦ by
    dsimp only [τ, uDir]; rw [smul_smul, mul_inv_cancel_right₀ (hd_pos k).ne']
  have hτ_zero : Tendsto τ atTop (𝓝 0) := by
    refine (by simpa only [mul_zero] using hγd_zero.const_mul seq.β⁻¹ :
      Tendsto (fun k ↦ seq.β⁻¹ * (seq.γ (σ₁ k) * ‖seq.d (σ₁ k)‖)) atTop (𝓝 0)).congr' ?_
    filter_upwards [hev_ℓ_pos] with k hk; dsimp only [τ]; rw [γ_apply]
    have hpow : seq.β * seq.β ^ (seq.ℓ (σ₁ k) - 1) = seq.β ^ seq.ℓ (σ₁ k) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    field_simp [seq.hβ.1.ne']; rw [mul_right_comm, hpow]
  have hB_z : Bornology.IsBounded (Set.range (fun k ↦ seq.z (σ₁ k))) :=
    (hP.isBounded_biUnion_alOracle hμ hμ_lt yHat
      (Metric.isBounded_range_of_tendsto _ hx_σ₁)).subset
      (by rintro _ ⟨k, rfl⟩; exact Set.mem_biUnion ⟨k, rfl⟩ (seq.z_mem (σ₁ k)))
  obtain ⟨⟨zLim, sStar⟩, -, ψ₂, hψ₂, hconv_pair⟩ :=
    (hB_z.isCompact_closure.prod (isCompact_sphere (0 : E) 1)).tendsto_subseq
      (x := fun k ↦ (seq.z (σ₁ k), uDir k)) fun k ↦ ⟨subset_closure ⟨k, rfl⟩, huDir_mem k⟩
  let σ : ℕ → ℕ := fun k ↦ σ₁ (ψ₂ k)
  have hz_σ : Tendsto (fun k ↦ seq.z (σ k)) atTop (𝓝 zLim) :=
    (continuous_fst.tendsto _).comp hconv_pair
  have hu_σ : Tendsto (fun k ↦ uDir (ψ₂ k)) atTop (𝓝 sStar) :=
    (continuous_snd.tendsto _).comp hconv_pair
  have hx_σ : Tendsto (fun k ↦ seq.x (σ k)) atTop (𝓝 xStar) := hx_σ₁.comp hψ₂.tendsto_atTop
  have hmvt : ∀ k, ∃ ζ ∈ Ioo (0 : ℝ) (τ (ψ₂ k)),
      τ (ψ₂ k) * ⟪gradient (fun u ↦ P.innerSmooth μ yHat (u, seq.z (σ k)))
        (seq.x (σ k) + ζ • uDir (ψ₂ k)), uDir (ψ₂ k)⟫_ℝ =
        P.innerSmooth μ yHat (seq.x (σ k) + τ (ψ₂ k) • uDir (ψ₂ k), seq.z (σ k)) -
          P.innerSmooth μ yHat (seq.x (σ k), seq.z (σ k)) := fun k ↦ by
    have hderiv := fun t ↦
      hasDerivAt_innerSmooth_line hP hμ yHat (seq.x (σ k)) (uDir (ψ₂ k)) (seq.z (σ k)) t
    obtain ⟨ζ, hζ, heq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ ↦ P.innerSmooth μ yHat (seq.x (σ k) + t • uDir (ψ₂ k), seq.z (σ k))) _
      (hτ_pos (ψ₂ k)) (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    rw [sub_zero, eq_div_iff (hτ_pos (ψ₂ k)).ne', zero_smul, add_zero, mul_comm] at heq
    exact ⟨ζ, hζ, heq⟩
  choose ζ hζ hmvt_eq using hmvt
  have hshift_tend : Tendsto (fun k ↦ seq.x (σ k) + ζ k • uDir (ψ₂ k)) atTop (𝓝 xStar) := by
    have hζu : Tendsto (fun k ↦ ζ k • uDir (ψ₂ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (hτ_zero.comp hψ₂.tendsto_atTop) (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hζ k).1.le, mem_sphere_zero_iff_norm.1 (huDir_mem _),
            mul_one]
          exact (hζ k).2.le)
    simpa using hx_σ.add hζu
  let gLim : E := gradient (fun u ↦ P.innerSmooth μ yHat (u, zLim)) xStar
  have hcont_g := continuous_gradient_innerSmooth_fst hP μ yHat
  have hg_tend : Tendsto (fun k ↦ seq.surrogateGrad (σ k)) atTop (𝓝 gLim) :=
    (hcont_g.tendsto (xStar, zLim)).comp (hx_σ.prodMk_nhds hz_σ)
  have hg_shift : Tendsto (fun k ↦ gradient (fun u ↦ P.innerSmooth μ yHat (u, seq.z (σ k)))
      (seq.x (σ k) + ζ k • uDir (ψ₂ k))) atTop (𝓝 gLim) :=
    (hcont_g.tendsto (xStar, zLim)).comp (hshift_tend.prodMk_nhds hz_σ)
  have hev_pos : ∀ᶠ k in atTop, 0 <
      ⟪gradient (fun u ↦ P.innerSmooth μ yHat (u, seq.z (σ k)))
        (seq.x (σ k) + ζ k • uDir (ψ₂ k)) - seq.α • seq.surrogateGrad (σ k), uDir (ψ₂ k)⟫_ℝ := by
    filter_upwards [hψ₂.tendsto_atTop.eventually hev_ℓ_pos] with k hk
    have hfail :=
      seq.armijo_minimal (σ k) (hact_all _) (seq.ℓ (σ k) - 1) (Nat.sub_lt hk zero_lt_one)
    rw [← surrogateGrad_apply] at hfail
    have hΦ_ge := seq.innerObj_le_Φ (σ k)
    have hsub := innerObj_sub_le_innerSmooth_sub hP hμ hμ_lt (seq.z_mem (σ k))
      (seq.x (σ k) + τ (ψ₂ k) • uDir (ψ₂ k))
    have hτ_in : seq.α * (τ (ψ₂ k) * ⟪seq.surrogateGrad (σ k), uDir (ψ₂ k)⟫_ℝ) =
        seq.α * (seq.β ^ (seq.ℓ (σ k) - 1)) * ⟪seq.surrogateGrad (σ k), seq.d (σ k)⟫_ℝ := by
      rw [← real_inner_smul_right, hτ_smul (ψ₂ k), real_inner_smul_right, mul_assoc]
    have hm := hmvt_eq k
    rw [hτ_smul (ψ₂ k)] at hsub hm; dsimp only [σ] at hfail hΦ_ge hsub hτ_in hm ⊢
    rw [inner_sub_left, real_inner_smul_left]; nlinarith [hτ_pos (ψ₂ k)]
  have hlim_pos : 0 ≤ ⟪gLim - seq.α • gLim, sStar⟫_ℝ :=
    ge_of_tendsto ((hg_shift.sub (hg_tend.const_smul seq.α)).inner hu_σ)
      (hev_pos.mono fun _ hk ↦ hk.le)
  have hinner_nn : 0 ≤ ⟪gLim, sStar⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left] at hlim_pos; nlinarith [seq.hα.2]
  have hu_angle : ∀ k, ⟪seq.surrogateGrad (σ k), uDir (ψ₂ k)⟫_ℝ ≤
      -seq.θ * ‖seq.surrogateGrad (σ k)‖ := fun k ↦ by
    dsimp only [uDir, σ]; rw [real_inner_smul_right]; have hdp := hd_pos (ψ₂ k)
    have hang := seq.dir_angle (σ₁ (ψ₂ k)) (hact_all _); rw [← surrogateGrad_apply] at hang
    exact (mul_le_mul_of_nonneg_left hang (inv_pos.2 hdp).le).trans_eq (by field_simp [hdp.ne'])
  have hlim_angle : ⟪gLim, sStar⟫_ℝ ≤ -seq.θ * ‖gLim‖ :=
    le_of_tendsto_of_tendsto (hg_tend.inner hu_σ) (hg_tend.norm.const_mul (-seq.θ))
      (Filter.Eventually.of_forall hu_angle)
  have hgLim_ge : ε₀ ≤ ‖gLim‖ :=
    ge_of_tendsto hg_tend.norm (Filter.Eventually.of_forall fun k ↦ hg_ge (ψ₂ k))
  nlinarith [seq.hθ.1]

/-- Global subsequential stationarity for $\varepsilon = 0$: along any convergent subsequence
$x_{\varphi(i)} \to x^\ast$, $\nabla p_{\varphi(i)} \to 0$, there exists
$z^\ast \in \mathbf{S}_\mu(x^\ast, \hat{y})$ with $\nabla_x \psi(x^\ast, z^\ast) = 0$, and
$x^\ast$ is $\Upsilon$-stationary for both `innerExplicit` and `explicitAL`. -/
theorem isUpsilonStationary_of_accPt (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) {yHat : F}
    (seq : P.OracleDescentSequence μ yHat 0) {xStar : E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    Tendsto (seq.surrogateGrad ∘ φ) atTop (𝓝 0) ∧
      (∃ zStar ∈ P.alOracle μ xStar yHat,
        gradient (fun u ↦ P.innerSmooth μ yHat (u, zStar)) xStar = 0 ∧
        IsUpsilonPair (P.innerExplicit μ yHat) xStar zStar) ∧
      IsUpsilonStationary (P.innerExplicit μ yHat) xStar ∧
      IsUpsilonStationary (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) xStar := by
  have hg_zero : Tendsto (seq.surrogateGrad ∘ φ) atTop (𝓝 0) := by
    by_cases hhalt : ∃ j₀, ‖seq.surrogateGrad j₀‖ ≤ max (0 : ℝ) 0
    · rcases hhalt with ⟨j₀, hj₀⟩; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j₀] with i hi
      have hconst := (seq.eq_of_halted hj₀ (φ i) (hi.trans (hφ.id_le i))).2.2
      rw [max_self] at hconst; exact (norm_le_zero_iff.1 hconst).symm
    · push Not at hhalt
      exact seq.tendsto_surrogateGrad_zero_of_forall_active hP hμ hμ_lt hhalt hφ hx
  have hx_coe := hP.paramValue_innerExplicit_eq_coe_innerObj hμ hμ_lt yHat xStar
  have hval_tend : Tendsto (fun i ↦ (paramValue (P.innerExplicit μ yHat) (seq.x (φ i))).toReal)
      atTop (𝓝 (paramValue (P.innerExplicit μ yHat) xStar).toReal) := by
    simpa only [Function.comp_def, innerObj_apply] using
      ((hP.locallyLipschitz_innerObj hμ hμ_lt yHat).continuous.tendsto xStar).comp hx
  have hz_arg : ∀ i, seq.z (φ i) ∈ paramArgmin (P.innerExplicit μ yHat) (seq.x (φ i)) := fun i ↦
    (P.paramArgmin_innerExplicit_eq_alOracle hμ.ne' _ yHat).symm ▸ seq.z_mem (φ i)
  obtain ⟨hbdd_z, hosc⟩ := paramArgmin_outer_semicontinuous
    (hP.lowerSemicontinuous_innerExplicit μ yHat)
    (hP.isLevelBoundedLocallyUniformly_innerExplicit hμ hμ_lt yHat)
    hx (hx_coe ▸ EReal.coe_ne_bot _) (hx_coe ▸ EReal.coe_ne_top _) hval_tend hz_arg
  obtain ⟨zStar, -, ψ, hψ, hz_lim⟩ :=
    hbdd_z.isCompact_closure.tendsto_subseq fun i ↦ subset_closure ⟨i, rfl⟩
  have hzStar_mem : zStar ∈ P.alOracle μ xStar yHat :=
    P.paramArgmin_innerExplicit_eq_alOracle hμ.ne' xStar yHat ▸ (hosc ψ zStar hψ hz_lim).1
  have hg_lim : Tendsto (fun k ↦ seq.surrogateGrad (φ (ψ k))) atTop
      (𝓝 (gradient (fun u ↦ P.innerSmooth μ yHat (u, zStar)) xStar)) :=
    ((continuous_gradient_innerSmooth_fst hP μ yHat).tendsto (xStar, zStar)).comp
      ((hx.comp hψ.tendsto_atTop).prodMk_nhds hz_lim)
  have hg_eq_zero : gradient (fun u ↦ P.innerSmooth μ yHat (u, zStar)) xStar = 0 :=
    tendsto_nhds_unique hg_lim (hg_zero.comp hψ.tendsto_atTop)
  have hpair0 : IsApproxUpsilonPair (P.innerExplicit μ yHat) 0 xStar zStar := by
    rw [isApproxUpsilonPair_innerExplicit_iff hP.contDiff_f hP.contDiff_c hμ,
      ← P.gradient_innerSmooth_fst yHat xStar zStar hP.contDiff_f hP.contDiff_c hμ,
      hg_eq_zero, norm_zero]
    exact ⟨hzStar_mem, le_rfl⟩
  have hpair : IsUpsilonPair (P.innerExplicit μ yHat) xStar zStar :=
    isApproxUpsilonPair_zero_iff.1 hpair0
  have hstat := hpair.isUpsilonStationary
  exact ⟨hg_zero, ⟨zStar, hzStar_mem, hg_eq_zero, hpair⟩, hstat,
    (P.isUpsilonStationary_innerExplicit_iff_explicitAL hμ.ne' yHat xStar).1 hstat⟩

/-- Global convergence to $\Upsilon$-stationary points under `StandingAssumptions`,
$0 < \mu < \gamma_g$, and `InnerWellPosed` for $\varepsilon = 0$. -/
theorem convergence_stationarity (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) {yHat : F}
    (hwp : P.InnerWellPosed μ yHat) (seq : P.OracleDescentSequence μ yHat 0)
    {xStar : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    (⨅ x : E, P.innerObj μ yHat x) ≤ P.innerObj μ yHat xStar ∧
      Tendsto (seq.surrogateGrad ∘ φ) atTop (𝓝 0) ∧
      (∃ zStar ∈ P.alOracle μ xStar yHat,
        gradient (fun u ↦ P.innerSmooth μ yHat (u, zStar)) xStar = 0) ∧
      IsUpsilonStationary (P.innerExplicit μ yHat) xStar ∧
      IsUpsilonStationary (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) xStar := by
  have hbdd_p := (hP.innerWellPosed_iff_bddBelow hμ hμ_lt yHat).1 hwp
  obtain ⟨hg, ⟨zStar, hzStar, hg0, -⟩, hs1, hs2⟩ :=
    seq.isUpsilonStationary_of_accPt hP hμ hμ_lt hφ hx
  exact ⟨ciInf_le hbdd_p xStar, hg, ⟨zStar, hzStar, hg0⟩, hs1, hs2⟩

/-! ### Finite Termination and Safeguarded Outer-Inner Integration -/

/-- Finite-step termination for $\varepsilon > 0$: whenever $\{x_j\}$ admits an accumulation point,
some iterate $j_\ast \in \mathbb{N}$ satisfies $\|\nabla p_{j_\ast}\| \le \varepsilon$ and yields
an $\varepsilon$-$\Upsilon$-stationary pair $(x_{j_\ast}, z_{j_\ast})$ for both `innerExplicit` and
`explicitAL`. -/
theorem finite_termination_of_accPt (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) {yHat : F} {ε : ℝ} (hε : 0 < ε)
    (seq : P.OracleDescentSequence μ yHat ε)
    (hacc : ∃ (xAcc : E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (seq.x ∘ φ) atTop (𝓝 xAcc)) :
    ∃ jStar : ℕ, paramValue (P.innerExplicit μ yHat) (seq.x jStar) < ⊤ ∧
      seq.z jStar ∈ P.alOracle μ (seq.x jStar) yHat ∧ ‖seq.surrogateGrad jStar‖ ≤ ε ∧
      IsApproxUpsilonPair (P.innerExplicit μ yHat) ε (seq.x jStar) (seq.z jStar) ∧
      IsApproxUpsilonPair (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) ε
        (seq.x jStar) (seq.z jStar) := by
  have hex : ∃ jStar : ℕ, ‖seq.surrogateGrad jStar‖ ≤ ε := by
    by_contra hnone; push Not at hnone
    have hact_ε : ∀ j, max ε 0 < ‖seq.surrogateGrad j‖ := fun j ↦ by
      rw [max_eq_left hε.le]; exact hnone j
    have hact_0 : ∀ j, max (0 : ℝ) 0 < ‖seq.surrogateGrad j‖ := fun j ↦ by
      rw [max_self]; exact hε.trans (hnone j)
    let seq₀ : P.OracleDescentSequence μ yHat 0 :=
      { α := seq.α, hα := seq.hα, β := seq.β, hβ := seq.hβ, θ := seq.θ, hθ := seq.hθ
        ω := seq.ω, hω := seq.hω, ν := seq.ν, hν := seq.hν, x := seq.x, z := seq.z, d := seq.d
        ℓ := seq.ℓ, Φ := seq.Φ, Φ_zero := seq.Φ_zero, z_mem := seq.z_mem
        merit_update := seq.merit_update, dir_angle := fun j _ ↦ seq.dir_angle j (hact_ε j)
        dir_norm := fun j _ ↦ seq.dir_norm j (hact_ε j)
        armijo_accept := fun j _ ↦ seq.armijo_accept j (hact_ε j)
        armijo_minimal := fun j _ ↦ seq.armijo_minimal j (hact_ε j)
        next_le := fun j _ ↦ seq.next_le j (hact_ε j)
        stutter := fun j hle ↦ False.elim ((not_le_of_gt (hact_0 j)) hle) }
    rcases hacc with ⟨xAcc, φ, hφ, hx⟩
    have hnorm0 : Tendsto (fun i ↦ ‖seq.surrogateGrad (φ i)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, surrogateGrad_apply, norm_zero] using
        (seq₀.tendsto_surrogateGrad_zero_of_forall_active hP hμ hμ_lt hact_0 hφ hx).norm
    obtain ⟨i, hi⟩ := ((tendsto_order.1 hnorm0).2 ε hε).exists
    exact lt_irrefl ε ((hnone (φ i)).trans hi)
  obtain ⟨jStar, hjStar⟩ := hex
  have hdom : paramValue (P.innerExplicit μ yHat) (seq.x jStar) < ⊤ :=
    hP.paramValue_innerExplicit_eq_coe_innerObj hμ hμ_lt yHat (seq.x jStar) ▸ EReal.coe_lt_top _
  have hpair_inner : IsApproxUpsilonPair (P.innerExplicit μ yHat) ε
      (seq.x jStar) (seq.z jStar) := by
    rw [isApproxUpsilonPair_innerExplicit_iff hP.contDiff_f hP.contDiff_c hμ,
      ← P.gradient_innerSmooth_fst yHat (seq.x jStar) (seq.z jStar) hP.contDiff_f hP.contDiff_c hμ]
    exact ⟨seq.z_mem jStar, hjStar⟩
  exact ⟨jStar, hdom, seq.z_mem jStar, hjStar, hpair_inner,
    (P.isApproxUpsilonPair_innerExplicit_iff_explicitAL hμ.ne' yHat ε _ _).1 hpair_inner⟩

/-- Finite-step termination under boundedness of the initial inner sublevel set
$\{x \in E \mid p_{\mu, \hat{y}}(x) \le p_{\mu, \hat{y}}(x_0)\}$. -/
theorem finite_termination_sublevel (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) {yHat : F} {ε : ℝ} (hε : 0 < ε)
    (seq : P.OracleDescentSequence μ yHat ε)
    (hbdd : Bornology.IsBounded {x : E | P.innerObj μ yHat x ≤ P.innerObj μ yHat (seq.x 0)}) :
    ∃ jStar : ℕ, paramValue (P.innerExplicit μ yHat) (seq.x jStar) < ⊤ ∧
      seq.z jStar ∈ P.alOracle μ (seq.x jStar) yHat ∧ ‖seq.surrogateGrad jStar‖ ≤ ε ∧
      IsApproxUpsilonPair (P.innerExplicit μ yHat) ε (seq.x jStar) (seq.z jStar) ∧
      IsApproxUpsilonPair (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) ε
        (seq.x jStar) (seq.z jStar) := by
  have hrange : Set.range seq.x ⊆ {x : E | P.innerObj μ yHat x ≤ P.innerObj μ yHat (seq.x 0)} := by
    rintro _ ⟨j, rfl⟩; rcases seq.innerObj_le_Φ_zero j with ⟨hle, h0⟩; exact h0 ▸ hle
  obtain ⟨xAcc, -, φ, hφ, hx⟩ :=
    (hbdd.subset hrange).isCompact_closure.tendsto_subseq fun j ↦ subset_closure ⟨j, rfl⟩
  exact seq.finite_termination_of_accPt hP hμ hμ_lt hε ⟨xAcc, φ, hφ, hx⟩

end FiniteDimConvergence

end OracleDescentSequence

/-- Warm-started outer-inner integration of the safeguarded augmented Lagrangian method with the
oracle-equipped nonmonotone descent solver under uniform level-boundedness of `innerObj`. -/
theorem exists_almSequence_of_levelBounded
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hμ₀_lt : ENNReal.ofReal μ₀ < highOrderProxThreshold P.g 2)
    {θ_alm κ : ℝ} (hθ_alm : θ_alm ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_bdd : Bornology.IsBounded Y)
    {yHat : ℕ → F} (hyHat : ∀ k, yHat k ∈ Y) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hlb : ∀ μ ∈ Ioc (0 : ℝ) μ₀, ∀ y ∈ Y, ∀ τ : ℝ,
      Bornology.IsBounded {x : E | P.innerObj μ y x ≤ τ})
    {α β θ_ls : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hθ_ls : θ_ls ∈ Ioo (0 : ℝ) 1) {ω ν : ℝ} (hω : ω ∈ Ioc (0 : ℝ) 1) (hν : ν ∈ Ioc (0 : ℝ) 1)
    (xInit : E) :
    ∃ (seq : P.ALMSequence)
      (innerSeq : ∀ k, P.OracleDescentSequence (seq.μ k) (seq.yHat k) (seq.ε k))
      (jStar : ℕ → ℕ),
      seq.μ₀ = μ₀ ∧ seq.θ = θ_alm ∧ seq.κ = κ ∧ seq.Y = Y ∧ seq.yHat = yHat ∧ seq.ε = ε ∧
      (innerSeq 0).x 0 = xInit ∧ (∀ k, (innerSeq (k + 1)).x 0 = seq.x k) ∧
      (∀ k, ‖(innerSeq k).surrogateGrad (jStar k)‖ ≤ seq.ε k) ∧
      (∀ k, seq.x k = (innerSeq k).x (jStar k) ∧ seq.z k = (innerSeq k).z (jStar k)) := by
  classical
  have solveStep : ∀ (k : ℕ) (μ : ℝ) (_ : μ ∈ Ioc (0 : ℝ) μ₀) (xStart : E),
      ∃ (s : P.OracleDescentSequence μ (yHat k) (ε k)) (j : ℕ),
        s.x 0 = xStart ∧ ‖s.surrogateGrad j‖ ≤ ε k ∧
        IsApproxUpsilonPair (fun q : E × F ↦ P.explicitAL μ q.1 q.2 (yHat k))
          (ε k) (s.x j) (s.z j) := fun k μ hμ xStart ↦ by
    have hμ_lt := (ENNReal.ofReal_le_ofReal hμ.2).trans_lt hμ₀_lt
    obtain ⟨s, hs0, -⟩ := P.exists_oracleDescentSequence hP hμ.1 hμ_lt (yHat k) (ε k)
      hα hβ hθ_ls hω hν xStart
    obtain ⟨j, -, -, hj_g, -, hj_p⟩ := s.finite_termination_sublevel hP hμ.1 hμ_lt (hε k)
      (hlb μ hμ (yHat k) (hyHat k) (P.innerObj μ (yHat k) (s.x 0)))
    exact ⟨s, j, hs0, hj_g, hj_p⟩
  choose sStep jStep hsStep0 hjStepGrad hjStepPair using solveStep
  let hμ₀_m : μ₀ ∈ Ioc (0 : ℝ) μ₀ := ⟨hμ₀, le_rfl⟩
  let x₀ := (sStep 0 μ₀ hμ₀_m xInit).x (jStep 0 μ₀ hμ₀_m xInit)
  let z₀ := (sStep 0 μ₀ hμ₀_m xInit).z (jStep 0 μ₀ hμ₀_m xInit)
  let x₁ := (sStep 1 μ₀ hμ₀_m x₀).x (jStep 1 μ₀ hμ₀_m x₀)
  let z₁ := (sStep 1 μ₀ hμ₀_m x₀).z (jStep 1 μ₀ hμ₀_m x₀)
  let PairState := E × F × E × F × { μ : ℝ // μ ∈ Ioc (0 : ℝ) μ₀ }
  let nextPair : ℕ → PairState → PairState := fun k st ↦
    let μN : ℝ := if ‖P.c st.2.2.1 - st.2.2.2.1‖ ≤ θ_alm * ‖P.c st.1 - st.2.1‖ then st.2.2.2.2.1
      else κ * st.2.2.2.2.1
    have hμN : μN ∈ Ioc (0 : ℝ) μ₀ := by
      dsimp only [μN]; split_ifs
      · exact st.2.2.2.2.2
      · exact ⟨mul_pos hκ.1 st.2.2.2.2.2.1,
          (mul_le_of_le_one_left st.2.2.2.2.2.1.le hκ.2.le).trans st.2.2.2.2.2.2⟩
    (st.2.2.1, st.2.2.2.1, (sStep (k + 2) μN hμN st.2.2.1).x (jStep (k + 2) μN hμN st.2.2.1),
      (sStep (k + 2) μN hμN st.2.2.1).z (jStep (k + 2) μN hμN st.2.2.1), ⟨μN, hμN⟩)
  let ps : ℕ → PairState := fun k ↦ Nat.rec (x₀, z₀, x₁, z₁, ⟨μ₀, hμ₀_m⟩) nextPair k
  let μSeq : ℕ → ℝ := fun | 0 => μ₀ | k + 1 => (ps k).2.2.2.2.1
  have hμSeq_m : ∀ k, μSeq k ∈ Ioc (0 : ℝ) μ₀ | 0 => hμ₀_m | k + 1 => (ps k).2.2.2.2.2
  let xSeq : ℕ → E := fun | 0 => x₀ | k + 1 => (ps k).2.2.1
  let zSeq : ℕ → F := fun | 0 => z₀ | k + 1 => (ps k).2.2.2.1
  have hps_fst : ∀ k, (ps k).1 = xSeq k ∧ (ps k).2.1 = zSeq k
    | 0 => ⟨rfl, rfl⟩ | _ + 1 => ⟨rfl, rfl⟩
  let startSeq : ℕ → E := fun | 0 => xInit | k + 1 => xSeq k
  let innerSeq := fun k ↦ sStep k (μSeq k) (hμSeq_m k) (startSeq k)
  let jStar : ℕ → ℕ := fun k ↦ jStep k (μSeq k) (hμSeq_m k) (startSeq k)
  have hxz_eq : ∀ k, xSeq k = (innerSeq k).x (jStar k) ∧ zSeq k = (innerSeq k).z (jStar k)
    | 0 => ⟨rfl, rfl⟩ | 1 => ⟨rfl, rfl⟩ | _ + 2 => ⟨rfl, rfl⟩
  refine ⟨{
    μ₀ := μ₀, hμ₀ := hμ₀, θ := θ_alm, hθ_pos := hθ_alm.1, hθ_lt_one := hθ_alm.2
    κ := κ, hκ_pos := hκ.1, hκ_lt_one := hκ.2, Y := Y, hY_nonempty := hY_ne, hY_bdd := hY_bdd
    yHat := yHat, hyHat_mem := hyHat, ε := ε, hε_nonneg := fun k ↦ (hε k).le
    x := xSeq, z := zSeq, μ := μSeq, μ_zero := rfl, μ_one := rfl
    subproblem := fun k ↦ by
      rw [(hxz_eq k).1, (hxz_eq k).2]; exact hjStepPair k (μSeq k) (hμSeq_m k) (startSeq k)
    μ_succ := fun k ↦ by
      change (nextPair k (ps k)).2.2.2.2.1 = _; dsimp only [nextPair]
      rw [(hps_fst k).1, (hps_fst k).2] },
    innerSeq, jStar, rfl, rfl, rfl, rfl, rfl, rfl, hsStep0 0 μ₀ hμ₀_m xInit,
    fun k ↦ hsStep0 (k + 1) (μSeq (k + 1)) (hμSeq_m (k + 1)) (xSeq k),
    fun k ↦ hjStepGrad k (μSeq k) (hμSeq_m k) (startSeq k), hxz_eq⟩

end GeneralizedProgram

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Two-dimensional composite optimization problem jointly instantiating `StandingAssumptions`,
uniform level-boundedness of `innerObj`, and the warm-started outer-inner `ALMSequence`
construction with $\varepsilon_k = (1/2)^{k+1} \to 0$ and strictly positive initial surrogate
gradient norm. -/
theorem exists_nondegenerate_inner_outer_almSequence :
    ∃ (P : GeneralizedProgram (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (seq : P.ALMSequence)
      (innerSeq : ∀ k, P.OracleDescentSequence (seq.μ k) (seq.yHat k) (seq.ε k))
      (jStar : ℕ → ℕ),
      P.StandingAssumptions ∧ 0 < ‖(innerSeq 0).surrogateGrad 0‖ ∧ Tendsto seq.ε atTop (𝓝 0) ∧
      (∀ k, ‖(innerSeq k).surrogateGrad (jStar k)‖ ≤ seq.ε k) ∧
      (∀ k, seq.x k = (innerSeq k).x (jStar k) ∧ seq.z k = (innerSeq k).z (jStar k)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let xInit : E2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hxInit_pos : 0 < ‖xInit‖ :=
    norm_pos_iff.2 fun h ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h) 0)
  let P : GeneralizedProgram E2 E2 :=
    { f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, c := id, g := charIndicator ({0} : Set E2) }
  have hlsc : LowerSemicontinuous P.g := fun z a ha ↦ by
    dsimp [P] at ha ⊢; by_cases hz : z = 0
    · subst hz; rw [charIndicator_of_mem (mem_singleton 0)] at ha
      exact Filter.Eventually.of_forall fun w ↦ ha.trans_le (charIndicator_nonneg _ w)
    · filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
      rw [charIndicator_of_notMem hw]; exact ha.trans_le le_top
  have hthresh : highOrderProxThreshold P.g 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow two_pos fun z ↦ charIndicator_nonneg _ z
  have hP : P.StandingAssumptions :=
    { contDiff_f := contDiff_const.mul (contDiff_norm_sq ℝ), contDiff_c := contDiff_id
      proper_g := ⟨charIndicator_ne_bot _, 0, by
        dsimp [P]; rw [charIndicator_of_mem (mem_singleton 0)]; exact EReal.coe_ne_top 0⟩
      lsc_g := hlsc, proxBounded_g := isHighOrderProxBounded_iff_pos_threshold.2 (by simp [hthresh])
      inf_obj_gt_bot := (EReal.bot_lt_coe 0).trans_le (le_iInf fun x ↦ by
        rw [GeneralizedProgram.obj_apply]
        exact add_nonneg (EReal.coe_nonneg.2 (by dsimp [P]; positivity)) (charIndicator_nonneg _ _))
      inf_obj_lt_top := (iInf_le _ (0 : E2)).trans_lt (by
        rw [GeneralizedProgram.obj_apply]; dsimp [P]
        rw [charIndicator_of_mem (mem_singleton (0 : E2))]; simp) }
  have hlb : ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ y ∈ ({0} : Set E2), ∀ τ : ℝ,
      Bornology.IsBounded {x : E2 | P.innerObj μ y x ≤ τ} := by
    intro μ hμ y hy τ; rw [Set.mem_singleton_iff] at hy; subst hy
    refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := Real.sqrt (max 0 (2 * τ)))).subset ?_
    intro x hx; change P.innerObj μ 0 x ≤ τ at hx
    rw [hP.innerObj_eq_add_toReal_highOrderMoreauEnv hμ.1 (hthresh ▸ ENNReal.ofReal_lt_top) 0 x]
      at hx
    have hnn : 0 ≤ (highOrderMoreauEnv P.g 2 μ (P.c x + μ • (0 : E2))).toReal :=
      EReal.toReal_nonneg (le_iInf fun z ↦ add_nonneg (charIndicator_nonneg _ z)
        (EReal.coe_nonneg.2 (div_nonneg (Real.rpow_nonneg (norm_nonneg _) 2) (by linarith [hμ.1]))))
    change (1 / 2 : ℝ) * ‖x‖ ^ 2 +
      (highOrderMoreauEnv P.g 2 μ (P.c x + μ • (0 : E2))).toReal ≤ τ at hx
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt ((by linarith : ‖x‖ ^ 2 ≤ 2 * τ).trans (le_max_right _ _))
  let εSeq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hone : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨seq, innerSeq, jStar, hμ₀_eq, -, -, -, hyHat_eq, hε_eq, hx0, -, hterm, hxz⟩ :=
    P.exists_almSequence_of_levelBounded hP zero_lt_one (hthresh ▸ ENNReal.ofReal_lt_top)
      hhalf hhalf (Set.singleton_nonempty (0 : E2)) Bornology.isBounded_singleton
      (fun _ ↦ Set.mem_singleton (0 : E2)) (ε := εSeq) (fun k ↦ by positivity) hlb
      hhalf hhalf hhalf hone hone xInit
  have hz0_eq : (innerSeq 0).z 0 = 0 := by
    have hz_mem := (innerSeq 0).z_mem 0; rw [GeneralizedProgram.mem_alOracle_iff] at hz_mem
    have hne := apply_ne_top_of_mem_paramArgmin hz_mem
    dsimp only at hne; rw [GeneralizedProgram.explicitAL_apply] at hne; by_contra hz_ne
    have htop : P.g ((innerSeq 0).z 0) = ⊤ :=
      charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hz_ne)
    rw [htop, EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hne; exact hne rfl
  have hgrad_f : gradient P.f xInit = xInit := HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_rpow_norm_div xInit one_lt_two using 1
    · ext u; dsimp [P]; rw [Real.rpow_two]; ring
    · ext v; change ⟪xInit, v⟫_ℝ = ‖xInit‖ ^ ((2 : ℝ) - 2) * ⟪xInit, v⟫_ℝ
      rw [sub_self, Real.rpow_zero, one_mul]
  have hfc : fderiv ℝ P.c xInit = ContinuousLinearMap.id ℝ E2 := (hasFDerivAt_id xInit).fderiv
  have hgrad0_pos : 0 < ‖(innerSeq 0).surrogateGrad 0‖ := by
    rw [GeneralizedProgram.OracleDescentSequence.surrogateGrad_apply,
      P.gradient_innerSmooth_fst _ _ _ hP.contDiff_f hP.contDiff_c (seq.μ_pos 0),
      hx0, hz0_eq, congrFun hyHat_eq 0, seq.μ_zero, hμ₀_eq, hgrad_f, hfc,
      ContinuousLinearMap.adjoint_id]; dsimp [P]
    simp only [sub_zero, inv_one, one_smul, zero_add, ← two_smul ℝ xInit, norm_smul,
      Real.norm_of_nonneg (zero_le_two (α := ℝ))]; linarith
  have hε_tend : Tendsto seq.ε atTop (𝓝 0) := by
    rw [hε_eq]
    simpa [εSeq, pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  exact ⟨P, seq, innerSeq, jStar, hP, hgrad0_pos, hε_tend, hterm, hxz⟩

end Papers.arxiv_2302_00363
