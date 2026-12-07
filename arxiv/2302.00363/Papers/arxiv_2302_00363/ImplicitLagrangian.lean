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

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2302_00363.UpsilonStationarity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Implicit Augmented Lagrangian, Inner Problem Structure, and Safeguarded ALM Iterates

This module formalizes the explicit and implicit augmented Lagrangian functions, the proximal
slack oracle, the smooth-plus-separable inner subproblem structure, its regularity and Moreau
envelope representation under strict prox-boundedness threshold bounds, abstract constraint
localization, and the safeguarded augmented Lagrangian iterate trajectory with its penalty update
dichotomy.

## Main declarations

- `Papers.arxiv_2302_00363.GeneralizedProgram.explicitAL`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.alOracle`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.implicitAL`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.alOracle_eq_highOrderProxOp`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.implicitAL_eq_add_highOrderMoreauEnv`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.innerSmooth`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.innerExplicit`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.innerObj`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.InnerWellPosed`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.gradient_innerSmooth_fst`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.gradient_innerSmooth_snd`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.upsilonFiber_innerExplicit_eq_singleton`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.isApproxUpsilonPair_innerExplicit_iff`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.isApproxUpsilonPair_explicitAL_iff`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.StandingAssumptions.inner_problem_properties`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.StandingAssumptions.innerWellPosed_iff_bddBelow`,
  `Papers.arxiv_2302_00363.exists_standingAssumptions_inner_threshold_failure`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.withAbstractConstraint`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence.bddBelow_pos_or_tendsto_zero`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence.eventually_const_and_decay_of_bddBelow`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence.summable_V_of_bddBelow`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.ALMSequence.tendsto_V_zero_of_bddBelow`.

## Source correspondence

Anchored to `arXiv:2302.00363v2` (`TeX/Text/Approach.tex`, `TeX/Text/UpsilonStationarity.tex`,
`TeX/Text/ALM/Algorithm.tex`, `TeX/Alg/ALM.tex`, and `TeX/Text/FB/ALMinner.tex`):

- , , : `GeneralizedProgram.explicitAL`,
  `GeneralizedProgram.explicitAL_eq_completed_square`, `GeneralizedProgram.alOracle`,
  `GeneralizedProgram.alOracle_eq_highOrderProxOp`, `GeneralizedProgram.implicitAL`,
  `GeneralizedProgram.implicitAL_eq_explicitAL_of_mem_alOracle`,
  `GeneralizedProgram.implicitAL_eq_add_highOrderMoreauEnv`.
- , , :
  `GeneralizedProgram.innerSmooth`, `GeneralizedProgram.innerExplicit`,
  `GeneralizedProgram.innerObj`, `GeneralizedProgram.gradient_innerSmooth_fst`,
  `GeneralizedProgram.gradient_innerSmooth_snd`,
  `GeneralizedProgram.upsilonFiber_innerExplicit_eq_singleton`,
  `GeneralizedProgram.isApproxUpsilonPair_innerExplicit_iff`,
  `GeneralizedProgram.isApproxUpsilonPair_explicitAL_iff`.
- , ,
  , , ,
  , , :
  `GeneralizedProgram.InnerWellPosed`,
  `GeneralizedProgram.StandingAssumptions.inner_problem_properties`,
  `GeneralizedProgram.StandingAssumptions.innerWellPosed_iff_bddBelow`.
- : `GeneralizedProgram.withAbstractConstraint`,
  `GeneralizedProgram.withAbstractConstraint_isFeasible_iff`,
  `GeneralizedProgram.StandingAssumptions.exists_isMinOn_innerObj_of_isCompact`.
- , , ,
  , : `GeneralizedProgram.ALMSequence`,
  `GeneralizedProgram.ALMSequence.y`, `GeneralizedProgram.ALMSequence.V`,
  `GeneralizedProgram.ALMSequence.dual_residual_le`, `GeneralizedProgram.ALMSequence.y_mem_subdiff`,
  `GeneralizedProgram.ALMSequence.bddBelow_pos_or_tendsto_zero`,
  `GeneralizedProgram.ALMSequence.eventually_const_and_decay_of_bddBelow`,
  `GeneralizedProgram.ALMSequence.summable_V_of_bddBelow`,
  `GeneralizedProgram.ALMSequence.tendsto_V_zero_of_bddBelow`.

## Formalization Notes

- In  (`TeX/Text/FB/ALMinner.tex`), the proposition statement
  assumes only  with $\mu_k > 0$ (and its proof writes $\mu_k \le \gamma_g$).
  Assertions (iii)–(v) require the strict prox-boundedness threshold bound $0 < \mu_k < \gamma_g$
  (`ENNReal.ofReal μ < highOrderProxThreshold P.g 2`). At the boundary $\mu_k = \gamma_g = 1$,
  `StandingAssumptions` does not prevent `innerExplicit` from losing local uniform
  level-boundedness, `alOracle` from becoming empty everywhere, and `paramValue` from degenerating
  to $-\infty$ everywhere (`exists_standingAssumptions_inner_threshold_failure`).
-/

public section

namespace Papers.arxiv_2302_00363

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal InnerProductSpace

section PrivateHelpers

private noncomputable def erealAddConstOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun a := (c : EReal) + a
  invFun a := ((-c : ℝ) : EReal) + a
  left_inv a := by
    induction a with
    | bot => simp
    | top => simp
    | coe s => dsimp only; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  right_inv a := by
    induction a with
    | bot => simp
    | top => simp
    | coe s => dsimp only; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  map_rel_iff' {a b} := by
    induction a <;> induction b <;> simp [← EReal.coe_add, EReal.coe_le_coe_iff]

private lemma iInf_coe_add_ereal {ι : Type*} (c : ℝ) (φ : ι → EReal) :
    (⨅ i, (c : EReal) + φ i) = (c : EReal) + ⨅ i, φ i :=
  ((erealAddConstOrderIso c).map_iInf φ).symm

private lemma coe_add_ereal_eq_bot_iff {c : ℝ} {a : EReal} : (c : EReal) + a = ⊥ ↔ a = ⊥ := by
  have hbot : erealAddConstOrderIso c ⊥ = ⊥ := EReal.add_bot (c : EReal)
  rw [← hbot]; exact (erealAddConstOrderIso c).injective.eq_iff

private lemma coe_add_ereal_eq_top_iff {c : ℝ} {a : EReal} : (c : EReal) + a = ⊤ ↔ a = ⊤ := by
  have htop : erealAddConstOrderIso c ⊤ = ⊤ := EReal.coe_add_top c
  rw [← htop]; exact (erealAddConstOrderIso c).injective.eq_iff

private lemma coe_add_ereal_inj {c : ℝ} {a b : EReal} :
    (c : EReal) + a = (c : EReal) + b ↔ a = b :=
  (erealAddConstOrderIso c).injective.eq_iff

private lemma ereal_coe_add_rearrange (a b : ℝ) (w : EReal) :
    (a : EReal) + w + (b : EReal) = ((a + b : ℝ) : EReal) + w := by
  induction w with
  | bot => simp
  | top => rw [EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot b), EReal.coe_add_top]
  | coe s => simp only [← EReal.coe_add]; congr 1; ring

private lemma paramValue_add_const {E F : Type*} (Q : E × F → EReal) (c : ℝ) (x : E) :
    paramValue (fun q : E × F ↦ (c : EReal) + Q q) x = (c : EReal) + paramValue Q x :=
  iInf_coe_add_ereal c fun z ↦ Q (x, z)

private lemma paramArgmin_add_const {E F : Type*} (Q : E × F → EReal) (c : ℝ) (x : E) :
    paramArgmin (fun q : E × F ↦ (c : EReal) + Q q) x = paramArgmin Q x := by
  ext z
  simp only [mem_paramArgmin_iff, paramValue_add_const, ne_eq, coe_add_ereal_eq_bot_iff,
    coe_add_ereal_eq_top_iff, coe_add_ereal_inj]

private lemma lowerSemicontinuous_coe_add {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {g : α → EReal} (hf : Continuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun z ↦ (f z : EReal) + g z) := by
  intro z₀ c hc; change c < (f z₀ : EReal) + g z₀ at hc
  generalize hgz : g z₀ = w at hc
  induction w with
  | bot => rw [EReal.add_bot] at hc; exact False.elim (not_lt_bot hc)
  | top =>
    obtain ⟨r, hcr⟩ : ∃ r : ℝ, c < (r : EReal) := by
      induction c with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | top => rw [EReal.coe_add_top] at hc; exact False.elim (lt_irrefl ⊤ hc)
      | coe s => exact ⟨s + 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have h1 := (tendsto_order.1 (hf.continuousAt (x := z₀)).tendsto).1 (f z₀ - 1) (by linarith)
    have h2 := hg z₀ ((r - f z₀ + 1 : ℝ) : EReal)
      (by change _ < g z₀; rw [hgz]; exact EReal.coe_lt_top _)
    filter_upwards [h1, h2] with z hz1 hz2
    refine hcr.trans_le ((?_ : (r : EReal) ≤ (f z : EReal) + ((r - f z₀ + 1 : ℝ) : EReal)).trans
      (add_le_add_right hz2.le _))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  | coe s =>
    rw [← EReal.coe_add] at hc
    obtain ⟨a, hca, ha_lt⟩ : ∃ a : ℝ, c < (a : EReal) ∧ a < f z₀ + s := by
      induction c with
      | bot => exact ⟨f z₀ + s - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact False.elim (not_top_lt hc)
      | coe r =>
        rw [EReal.coe_lt_coe_iff] at hc
        exact ⟨(r + (f z₀ + s)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let δ : ℝ := (f z₀ + s - a) / 2
    have h1 := (tendsto_order.1 (hf.continuousAt (x := z₀)).tendsto).1 (f z₀ - δ)
      (by dsimp [δ]; linarith)
    have h2 := hg z₀ ((s - δ : ℝ) : EReal)
      (by change _ < g z₀; rw [hgz, EReal.coe_lt_coe_iff]; dsimp [δ]; linarith)
    filter_upwards [h1, h2] with z hz1 hz2
    refine hca.trans_le ((?_ : (a : EReal) ≤ (f z : EReal) + ((s - δ : ℝ) : EReal)).trans
      (add_le_add_right hz2.le _))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp [δ] at hz1 ⊢; linarith

private lemma locallyLipschitz_add_real {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x + g x) := fun x ↦ by
  obtain ⟨Kf, Uf, hUf, hLf⟩ := hf x
  obtain ⟨Kg, Ug, hUg, hLg⟩ := hg x
  refine ⟨Kf + Kg, Uf ∩ Ug, Filter.inter_mem hUf hUg,
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  have hdf := hLf.dist_le_mul u hu.1 v hv.1
  have hdg := hLg.dist_le_mul u hu.2 v hv.2
  calc dist (f u + g u) (f v + g v)
      ≤ dist (f u) (f v) + dist (g u) (g v) := by
        simp only [Real.dist_eq]
        convert abs_add_le (f u - f v) (g u - g v) using 2; ring
    _ ≤ ↑(Kf + Kg) * dist u v := by push_cast; linarith

end PrivateHelpers

namespace GeneralizedProgram

/-! ### Explicit AL, Slack Oracle, and Implicit AL -/

section ExplicitAndImplicitAL

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Explicit augmented Lagrangian $\mathcal{L}_\mu^{\mathrm{S}}(x, z, y) := f(x) + g(z) +
\langle y, c(x) - z \rangle + \frac{1}{2\mu} \|c(x) - z\|^2$ with slack variable $z \in F$. -/
noncomputable def explicitAL (P : GeneralizedProgram E F) (μ : ℝ) (x : E) (z y : F) : EReal :=
  (P.f x : EReal) + P.g z + ((⟪y, P.c x - z⟫_ℝ + ‖P.c x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal)

/-- Definitional unfolding of `GeneralizedProgram.explicitAL`. -/
theorem explicitAL_def (P : GeneralizedProgram E F) (μ : ℝ) :
    P.explicitAL μ = fun x z y ↦
      (P.f x : EReal) + P.g z +
        ((⟪y, P.c x - z⟫_ℝ + ‖P.c x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem explicitAL_apply (P : GeneralizedProgram E F) (μ : ℝ) (x : E) (z y : F) :
    P.explicitAL μ x z y =
      (P.f x : EReal) + P.g z +
        ((⟪y, P.c x - z⟫_ℝ + ‖P.c x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by rfl

/-- Completed-square representation of `explicitAL` for $\mu \neq 0$. -/
theorem explicitAL_eq_completed_square (P : GeneralizedProgram E F) {μ : ℝ} (hμ : μ ≠ 0)
    (x : E) (z y : F) :
    P.explicitAL μ x z y =
      (P.f x : EReal) + P.g z +
        ((‖P.c x + μ • y - z‖ ^ 2 / (2 * μ) - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  rw [explicitAL_apply]; congr 1; congr 1
  have hsub : P.c x + μ • y - z = (P.c x - z) + μ • y := by abel
  have hsq : ‖(P.c x - z) + μ • y‖ ^ 2 =
      ‖P.c x - z‖ ^ 2 + 2 * μ * ⟪y, P.c x - z⟫_ℝ + μ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  rw [hsub, hsq]; field_simp [hμ]; ring

/-- Slack minimization oracle
$\mathbf{S}_\mu(x, y) := \arg\min_z \mathcal{L}_\mu^{\mathrm{S}}(x, z, y)$. -/
noncomputable def alOracle (P : GeneralizedProgram E F) (μ : ℝ) (x : E) (y : F) : Set F :=
  paramArgmin (fun q : E × F ↦ P.explicitAL μ q.1 q.2 y) x

/-- Definitional unfolding of `GeneralizedProgram.alOracle`. -/
theorem alOracle_def (P : GeneralizedProgram E F) (μ : ℝ) (x : E) (y : F) :
    P.alOracle μ x y = paramArgmin (fun q : E × F ↦ P.explicitAL μ q.1 q.2 y) x := by rfl

@[simp, grind =]
theorem mem_alOracle_iff {P : GeneralizedProgram E F} {μ : ℝ} {x : E} {y z : F} :
    z ∈ P.alOracle μ x y ↔
      z ∈ paramArgmin (fun q : E × F ↦ P.explicitAL μ q.1 q.2 y) x := by rfl

private lemma explicitAL_eq_shift_highOrderProxObj (P : GeneralizedProgram E F) {μ : ℝ}
    (hμ : μ ≠ 0) (x : E) (z y : F) :
    P.explicitAL μ x z y =
      ((P.f x - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) +
        highOrderProxObj P.g 2 μ (P.c x + μ • y) z := by
  rw [explicitAL_eq_completed_square P hμ x z y, highOrderProxObj_apply, Real.rpow_two,
    ereal_coe_add_rearrange]
  set r1 : ℝ := P.f x + (‖P.c x + μ • y - z‖ ^ 2 / (2 * μ) - (μ / 2) * ‖y‖ ^ 2)
  set r2 : ℝ := P.f x - (μ / 2) * ‖y‖ ^ 2
  set r3 : ℝ := ‖P.c x + μ • y - z‖ ^ 2 / (2 * μ)
  induction P.g z with
  | bot => simp
  | top =>
    rw [EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot r3), EReal.coe_add_top]
  | coe s => simp only [← EReal.coe_add]; congr 1; dsimp [r1, r2, r3]; ring

/-- For $\mu > 0$, `alOracle` coincides with $\mathrm{prox}_{\mu g}(c(x) + \mu y)$. -/
theorem alOracle_eq_highOrderProxOp (P : GeneralizedProgram E F) {μ : ℝ} (hμ : 0 < μ)
    (x : E) (y : F) :
    P.alOracle μ x y = highOrderProxOp P.g 2 μ (P.c x + μ • y) := by
  ext z; rw [mem_alOracle_iff, mem_paramArgmin_iff, mem_highOrderProxOp_iff]
  have hval : paramValue (fun q : E × F ↦ P.explicitAL μ q.1 q.2 y) x =
      ((P.f x - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) +
        highOrderMoreauEnv P.g 2 μ (P.c x + μ • y) := by
    rw [paramValue_eq_iInf, highOrderMoreauEnv_eq_iInf, ← iInf_coe_add_ereal]
    exact iInf_congr fun w ↦ explicitAL_eq_shift_highOrderProxObj P hμ.ne' x w y
  rw [hval, explicitAL_eq_shift_highOrderProxObj P hμ.ne' x z y]
  simp only [ne_eq, coe_add_ereal_eq_bot_iff, coe_add_ereal_eq_top_iff, coe_add_ereal_inj]

/-- Implicit augmented Lagrangian
$\mathcal{L}_\mu(x, y) := \inf_z \mathcal{L}_\mu^{\mathrm{S}}(x, z, y)$. -/
noncomputable def implicitAL (P : GeneralizedProgram E F) (μ : ℝ) (x : E) (y : F) : EReal :=
  paramValue (fun q : E × F ↦ P.explicitAL μ q.1 q.2 y) x

/-- Definitional unfolding of `GeneralizedProgram.implicitAL`. -/
theorem implicitAL_def (P : GeneralizedProgram E F) (μ : ℝ) :
    P.implicitAL μ = fun x y ↦ paramValue (fun q : E × F ↦ P.explicitAL μ q.1 q.2 y) x := by rfl

/-- Marginal optimal-value representation of `GeneralizedProgram.implicitAL`. -/
theorem implicitAL_eq_paramValue (P : GeneralizedProgram E F) (μ : ℝ) (x : E) (y : F) :
    P.implicitAL μ x y = paramValue (fun q : E × F ↦ P.explicitAL μ q.1 q.2 y) x := by rfl

/-- Pointwise minorization $\mathcal{L}_\mu(x, y) \le \mathcal{L}_\mu^{\mathrm{S}}(x, z, y)$. -/
theorem implicitAL_le_explicitAL (P : GeneralizedProgram E F) (μ : ℝ) (x : E) (z y : F) :
    P.implicitAL μ x y ≤ P.explicitAL μ x z y :=
  paramValue_le (fun q : E × F ↦ P.explicitAL μ q.1 q.2 y) x z

/-- Evaluating `explicitAL` at any $z \in \mathbf{S}_\mu(x, y)$ recovers `implicitAL`. -/
theorem implicitAL_eq_explicitAL_of_mem_alOracle {P : GeneralizedProgram E F} {μ : ℝ} {x : E}
    {z y : F} (hz : z ∈ P.alOracle μ x y) :
    P.implicitAL μ x y = P.explicitAL μ x z y := hz.2.2.symm

/-- Whenever `alOracle` is inhabited, `implicitAL` is not $\bot$. -/
theorem implicitAL_ne_bot_of_mem_alOracle {P : GeneralizedProgram E F} {μ : ℝ} {x : E}
    {z y : F} (hz : z ∈ P.alOracle μ x y) :
    P.implicitAL μ x y ≠ ⊥ := paramValue_ne_bot_of_mem_paramArgmin hz

/-- Whenever `alOracle` is inhabited, `implicitAL` is not $\top$. -/
theorem implicitAL_ne_top_of_mem_alOracle {P : GeneralizedProgram E F} {μ : ℝ} {x : E}
    {z y : F} (hz : z ∈ P.alOracle μ x y) :
    P.implicitAL μ x y ≠ ⊤ := paramValue_ne_top_of_mem_paramArgmin hz

/-- Moreau-envelope identity
$\mathcal{L}_\mu(x, y) = f(x) - \frac{\mu}{2}\|y\|^2 + g^\mu(c(x) + \mu y)$ for $\mu > 0$. -/
theorem implicitAL_eq_add_highOrderMoreauEnv (P : GeneralizedProgram E F) {μ : ℝ} (hμ : 0 < μ)
    (x : E) (y : F) :
    P.implicitAL μ x y =
      ((P.f x - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) + highOrderMoreauEnv P.g 2 μ (P.c x + μ • y) := by
  rw [implicitAL_eq_paramValue, paramValue_eq_iInf, highOrderMoreauEnv_eq_iInf,
    ← iInf_coe_add_ereal]
  exact iInf_congr fun z ↦ explicitAL_eq_shift_highOrderProxObj P hμ.ne' x z y

end ExplicitAndImplicitAL

/-! ### Smooth-Plus-Separable Inner Subproblem Structure -/

section InnerProblem

section InnerDefs

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Smooth component $\psi(x, z) := f(x) + \frac{1}{2\mu} \|c(x) + \mu \hat{y} - z\|^2$ of the
lifted inner subproblem. -/
noncomputable def innerSmooth (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) (q : E × F) : ℝ :=
  P.f q.1 + ‖P.c q.1 + μ • yHat - q.2‖ ^ 2 / (2 * μ)

/-- Definitional unfolding of `GeneralizedProgram.innerSmooth`. -/
theorem innerSmooth_def (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) :
    P.innerSmooth μ yHat = fun q ↦ P.f q.1 + ‖P.c q.1 + μ • yHat - q.2‖ ^ 2 / (2 * μ) := by rfl

@[simp, grind =]
theorem innerSmooth_apply (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) (q : E × F) :
    P.innerSmooth μ yHat q = P.f q.1 + ‖P.c q.1 + μ • yHat - q.2‖ ^ 2 / (2 * μ) := by rfl

/-- Explicit lifted inner objective $P_{\mu, \hat{y}}(x, z) := \psi(x, z) + g(z)$. -/
noncomputable def innerExplicit (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F)
    (q : E × F) : EReal :=
  (P.innerSmooth μ yHat q : EReal) + P.g q.2

/-- Definitional unfolding of `GeneralizedProgram.innerExplicit`. -/
theorem innerExplicit_def (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) :
    P.innerExplicit μ yHat = fun q ↦ (P.innerSmooth μ yHat q : EReal) + P.g q.2 := by rfl

@[simp, grind =]
theorem innerExplicit_apply (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) (q : E × F) :
    P.innerExplicit μ yHat q = (P.innerSmooth μ yHat q : EReal) + P.g q.2 := by rfl

/-- For $\mu \neq 0$, `explicitAL` differs from `innerExplicit` by $-\frac{\mu}{2}\|\hat{y}\|^2$.
-/
theorem explicitAL_eq_innerExplicit_sub (P : GeneralizedProgram E F) {μ : ℝ} (hμ : μ ≠ 0)
    (x : E) (z yHat : F) :
    P.explicitAL μ x z yHat =
      P.innerExplicit μ yHat (x, z) - (((μ / 2) * ‖yHat‖ ^ 2 : ℝ) : EReal) := by
  rw [explicitAL_eq_completed_square P hμ x z yHat, innerExplicit_apply, innerSmooth_apply]
  set r1 : ℝ := ‖P.c x + μ • yHat - z‖ ^ 2 / (2 * μ) - (μ / 2) * ‖yHat‖ ^ 2
  set r2 : ℝ := P.f x + ‖P.c x + μ • yHat - z‖ ^ 2 / (2 * μ)
  set r3 : ℝ := -((μ / 2) * ‖yHat‖ ^ 2)
  change (P.f x : EReal) + P.g z + (r1 : EReal) = (r2 : EReal) + P.g z + (r3 : EReal)
  induction P.g z with
  | bot => simp
  | top =>
    rw [EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot r1),
      EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot r3)]
  | coe s => simp only [← EReal.coe_add]; congr 1; dsimp [r1, r2, r3]; ring

private lemma explicitAL_fun_eq_const_add_innerExplicit (P : GeneralizedProgram E F) {μ : ℝ}
    (hμ : μ ≠ 0) (yHat : F) :
    (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) =
      fun q : E × F ↦ ((-((μ / 2) * ‖yHat‖ ^ 2) : ℝ) : EReal) + P.innerExplicit μ yHat q := by
  ext ⟨x, z⟩; rw [explicitAL_eq_innerExplicit_sub P hμ x z yHat, sub_eq_add_neg, add_comm]; rfl

/-- Real-valued marginal inner objective
$p_{\mu, \hat{y}}(x) := (\inf_z P_{\mu, \hat{y}}(x, z)).\mathrm{toReal}$. -/
noncomputable def innerObj (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) (x : E) : ℝ :=
  (paramValue (P.innerExplicit μ yHat) x).toReal

/-- Definitional unfolding of `GeneralizedProgram.innerObj`. -/
theorem innerObj_def (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) :
    P.innerObj μ yHat = fun x ↦ (paramValue (P.innerExplicit μ yHat) x).toReal := by rfl

@[simp, grind =]
theorem innerObj_apply (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) (x : E) :
    P.innerObj μ yHat x = (paramValue (P.innerExplicit μ yHat) x).toReal := by rfl

/-- For $\mu \neq 0$, `paramArgmin` of `innerExplicit` coincides with `alOracle`. -/
theorem paramArgmin_innerExplicit_eq_alOracle (P : GeneralizedProgram E F) {μ : ℝ} (hμ : μ ≠ 0)
    (x : E) (yHat : F) :
    paramArgmin (P.innerExplicit μ yHat) x = P.alOracle μ x yHat := by
  rw [alOracle_def, explicitAL_fun_eq_const_add_innerExplicit P hμ yHat, paramArgmin_add_const]

/-- Well-posedness condition $\inf_{x \in E} p_{\mu, \hat{y}}(x) \in \mathbb{R}$ for the inner
marginal minimization subproblem. -/
def InnerWellPosed (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) : Prop :=
  (⊥ : EReal) < (⨅ x : E, paramValue (P.innerExplicit μ yHat) x) ∧
    (⨅ x : E, paramValue (P.innerExplicit μ yHat) x) < ⊤

/-- Definitional unfolding of `GeneralizedProgram.InnerWellPosed`. -/
theorem innerWellPosed_def (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) :
    P.InnerWellPosed μ yHat =
      ((⊥ : EReal) < (⨅ x : E, paramValue (P.innerExplicit μ yHat) x) ∧
        (⨅ x : E, paramValue (P.innerExplicit μ yHat) x) < ⊤) := by rfl

@[simp, grind =]
theorem innerWellPosed_iff {P : GeneralizedProgram E F} {μ : ℝ} {yHat : F} :
    P.InnerWellPosed μ yHat ↔
      (⊥ : EReal) < (⨅ x : E, paramValue (P.innerExplicit μ yHat) x) ∧
        (⨅ x : E, paramValue (P.innerExplicit μ yHat) x) < ⊤ := by rfl

end InnerDefs

/-! ### Partial Gradients, Subdifferential Optimality, and $\Upsilon$-Fibers -/

section InnerCalculus

/-- For $\mu > 0$ and $z \in \mathbf{S}_\mu(x, \hat{y})$, $\hat{y} + \mu^{-1}(c(x) - z)$ lies in
the regular subdifferential $\hat{\partial} g(z)$. -/
theorem mem_innerFrechetSubdiff_of_mem_alOracle
    {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : GeneralizedProgram E F} {μ : ℝ} {x : E} {yHat z : F}
    (hμ : 0 < μ) (hz : z ∈ P.alOracle μ x yHat) :
    yHat + μ⁻¹ • (P.c x - z) ∈ innerFrechetSubdiff P.g z := by
  have hz' : z ∈ highOrderProxOp P.g 2 μ (P.c x + μ • yHat) := by
    rwa [← alOracle_eq_highOrderProxOp P hμ x yHat]
  have hfermat := mem_frechetSubdiff_of_mem_highOrderProxOp one_lt_two hμ hz'
  rw [mem_innerFrechetSubdiff_iff]
  have hvec : (1 / μ * ‖P.c x + μ • yHat - z‖ ^ ((2 : ℝ) - 2)) •
      innerSL ℝ (P.c x + μ • yHat - z) = innerSL ℝ (yHat + μ⁻¹ • (P.c x - z)) := by
    rw [sub_self, Real.rpow_zero, mul_one, one_div, ← map_smul]; congr 1
    calc μ⁻¹ • (P.c x + μ • yHat - z)
        = μ⁻¹ • ((P.c x - z) + μ • yHat) := by congr 1; abel
      _ = μ⁻¹ • (P.c x - z) + (μ⁻¹ * μ) • yHat := by rw [smul_add, smul_smul]
      _ = yHat + μ⁻¹ • (P.c x - z) := by rw [inv_mul_cancel₀ hμ.ne', one_smul, add_comm]
  rwa [← hvec]

/-- For $\mu > 0$ and $z \in \mathbf{S}_\mu(x, \hat{y})$, $\hat{y} + \mu^{-1}(c(x) - z)$ lies in
the limiting subdifferential $\partial g(z)$. -/
theorem mem_innerLimitingSubdiff_of_mem_alOracle
    {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : GeneralizedProgram E F} {μ : ℝ} {x : E} {yHat z : F}
    (hμ : 0 < μ) (hz : z ∈ P.alOracle μ x yHat) :
    yHat + μ⁻¹ • (P.c x - z) ∈ innerLimitingSubdiff P.g z :=
  innerFrechetSubdiff_subset_innerLimitingSubdiff P.g z
    (mem_innerFrechetSubdiff_of_mem_alOracle hμ hz)

/-- Exact partial gradient with respect to $z$ of `innerSmooth` at $(x, z)$ for $\mu > 0$. -/
theorem hasGradientAt_innerSmooth_snd
    {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (P : GeneralizedProgram E F) {μ : ℝ} (yHat : F) (x : E) (z : F) (hμ : 0 < μ) :
    HasGradientAt (fun w ↦ P.innerSmooth μ yHat (x, w)) (-(yHat + μ⁻¹ • (P.c x - z))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasFDerivAt_const (P.f x) z).add
    (hasFDerivAt_rpow_norm_sub_div_right (P.c x + μ • yHat) z one_lt_two hμ) using 1
  · ext w; simp [innerSmooth_apply]
  · ext w
    change ⟪-(yHat + μ⁻¹ • (P.c x - z)), w⟫_ℝ =
      0 + -((1 / μ * ‖P.c x + μ • yHat - z‖ ^ ((2 : ℝ) - 2)) * ⟪P.c x + μ • yHat - z, w⟫_ℝ)
    rw [sub_self, Real.rpow_zero, mul_one, zero_add, one_div, ← real_inner_smul_left,
      ← inner_neg_left]
    congr 1
    calc -(yHat + μ⁻¹ • (P.c x - z))
        = -((μ⁻¹ * μ) • yHat + μ⁻¹ • (P.c x - z)) := by rw [inv_mul_cancel₀ hμ.ne', one_smul]
      _ = -(μ⁻¹ • (P.c x + μ • yHat - z)) := by rw [← smul_smul, ← smul_add]; congr 2; abel

/-- Partial gradient formula $\nabla_z \psi(x, z) = -(\hat{y} + \mu^{-1}(c(x) - z))$. -/
theorem gradient_innerSmooth_snd
    {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (P : GeneralizedProgram E F) {μ : ℝ} (yHat : F) (x : E) (z : F) (hμ : 0 < μ) :
    gradient (fun w ↦ P.innerSmooth μ yHat (x, w)) z = -(yHat + μ⁻¹ • (P.c x - z)) :=
  (P.hasGradientAt_innerSmooth_snd yHat x z hμ).gradient

/-- Joint continuous differentiability of `innerSmooth` when $f$ and $c$ are $C^1$. -/
theorem contDiff_innerSmooth
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : GeneralizedProgram E F} (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c)
    (μ : ℝ) (yHat : F) :
    ContDiff ℝ 1 (P.innerSmooth μ yHat) := by
  have hdiff : ContDiff ℝ 1 (fun q : E × F ↦ P.c q.1 + μ • yHat - q.2) :=
    ((hc.comp contDiff_fst).add contDiff_const).sub contDiff_snd
  have hsq : ContDiff ℝ 1 (fun v : F ↦ ‖v‖ ^ 2) := by
    convert contDiff_norm_rpow (E := F) (p := (2 : ℝ)) one_lt_two using 1
    ext v; exact (Real.rpow_two ‖v‖).symm
  exact (hf.comp contDiff_fst).add ((hsq.comp hdiff).div_const (2 * μ))

/-- Exact partial gradient with respect to $x$ of `innerSmooth` at $(x, z)$ for $\mu > 0$. -/
theorem hasGradientAt_innerSmooth_fst
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (P : GeneralizedProgram E F) {μ : ℝ} (yHat : F) (x : E) (z : F)
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (hμ : 0 < μ) :
    HasGradientAt (fun u ↦ P.innerSmooth μ yHat (u, z))
      (gradient P.f x + (fderiv ℝ P.c x).adjoint (yHat + μ⁻¹ • (P.c x - z))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf_x : HasFDerivAt P.f (InnerProductSpace.toDual ℝ E (gradient P.f x)) x :=
    hasGradientAt_iff_hasFDerivAt.1 (hf.differentiable one_ne_zero x).hasGradientAt
  have hc_x : HasFDerivAt P.c (fderiv ℝ P.c x) x :=
    (hc.differentiable one_ne_zero x).hasFDerivAt
  have hl := (hasFDerivAt_rpow_norm_sub_div_left (P.c x) (z - μ • yHat) one_lt_two hμ).comp x hc_x
  convert hf_x.add hl using 1
  · ext u
    change P.f u + ‖P.c u + μ • yHat - z‖ ^ 2 / (2 * μ) =
      P.f u + ‖P.c u - (z - μ • yHat)‖ ^ (2 : ℝ) / (2 * μ)
    rw [Real.rpow_two]; congr 3; abel
  · ext d
    change ⟪gradient P.f x + (fderiv ℝ P.c x).adjoint (yHat + μ⁻¹ • (P.c x - z)), d⟫_ℝ =
      ⟪gradient P.f x, d⟫_ℝ +
        (1 / μ * ‖P.c x - (z - μ • yHat)‖ ^ ((2 : ℝ) - 2)) *
          ⟪P.c x - (z - μ • yHat), fderiv ℝ P.c x d⟫_ℝ
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, sub_self, Real.rpow_zero, mul_one,
      one_div, ← real_inner_smul_left]
    congr 2
    calc yHat + μ⁻¹ • (P.c x - z)
        = (μ⁻¹ * μ) • yHat + μ⁻¹ • (P.c x - z) := by rw [inv_mul_cancel₀ hμ.ne', one_smul]
      _ = μ⁻¹ • (P.c x - (z - μ • yHat)) := by rw [← smul_smul, ← smul_add]; congr 1; abel

/-- Partial gradient formula
$\nabla_x \psi(x, z) = \nabla f(x) + c'(x)^\top (\hat{y} + \mu^{-1}(c(x) - z))$. -/
theorem gradient_innerSmooth_fst
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (P : GeneralizedProgram E F) {μ : ℝ} (yHat : F) (x : E) (z : F)
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (hμ : 0 < μ) :
    gradient (fun u ↦ P.innerSmooth μ yHat (u, z)) x =
      gradient P.f x + (fderiv ℝ P.c x).adjoint (yHat + μ⁻¹ • (P.c x - z)) :=
  (P.hasGradientAt_innerSmooth_fst yHat x z hf hc hμ).gradient

private lemma innerSL_gradient_eq_fderiv_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (x : H) : innerSL ℝ (gradient φ x) = fderiv ℝ φ x := by
  have htoDual : InnerProductSpace.toDual ℝ H (gradient φ x) = innerSL ℝ (gradient φ x) := rfl
  rw [← htoDual, gradient, LinearIsometryEquiv.apply_symm_apply]

/-- For $\mu \neq 0$, `upsilonFiber` of `explicitAL` and `innerExplicit` coincide everywhere. -/
theorem upsilonFiber_explicitAL_eq_upsilonFiber_innerExplicit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : GeneralizedProgram E F) {μ : ℝ} (hμ : μ ≠ 0) (yHat : F) (x : E) (z : F) :
    upsilonFiber (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) x z =
      upsilonFiber (P.innerExplicit μ yHat) x z := by
  ext v; simp only [mem_upsilonFiber_iff]
  have hfun : (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) =
      fun q : E × F ↦ P.innerExplicit μ yHat q + ((-((μ / 2) * ‖yHat‖ ^ 2) : ℝ) : EReal) := by
    ext ⟨u, w⟩; rw [explicitAL_eq_innerExplicit_sub P hμ u w yHat, sub_eq_add_neg]; rfl
  rw [hfun, mem_limitingSubdiff_add_coe_iff_of_contDiffAt contDiffAt_const,
    (hasFDerivAt_const _ (x, z)).fderiv, sub_zero]

/-- For $\mu > 0$ and $z \in \mathbf{S}_\mu(x, \hat{y})$, `upsilonFiber` of `innerExplicit` at
$(x, z)$ reduces to the singleton $\{\nabla_x \psi(x, z)\}$. -/
theorem upsilonFiber_innerExplicit_eq_singleton
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : GeneralizedProgram E F} {μ : ℝ} {yHat : F} {x : E} {z : F}
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (hμ : 0 < μ)
    (hz : z ∈ P.alOracle μ x yHat) :
    upsilonFiber (P.innerExplicit μ yHat) x z =
      {gradient P.f x + (fderiv ℝ P.c x).adjoint (yHat + μ⁻¹ • (P.c x - z))} := by
  ext v
  rw [mem_upsilonFiber_iff, innerExplicit_def,
    mem_limitingSubdiff_add_snd_iff (contDiff_innerSmooth hf hc μ yHat).contDiffAt,
    Set.mem_singleton_iff]
  have h1 : innerSL ℝ v = fderiv ℝ (fun u ↦ P.innerSmooth μ yHat (u, z)) x ↔
      v = gradient P.f x + (fderiv ℝ P.c x).adjoint (yHat + μ⁻¹ • (P.c x - z)) := by
    rw [← innerSL_gradient_eq_fderiv_local, P.gradient_innerSmooth_fst yHat x z hf hc hμ]
    exact ⟨fun h ↦ (InnerProductSpace.toDual ℝ E).injective (by ext u; exact congrArg (· u) h),
      fun h ↦ by rw [h]⟩
  have h2 : -(fderiv ℝ (fun w ↦ P.innerSmooth μ yHat (x, w)) z) ∈ limitingSubdiff P.g z := by
    rw [← innerSL_gradient_eq_fderiv_local, P.gradient_innerSmooth_snd yHat x z hμ,
      map_neg, neg_neg, ← mem_innerLimitingSubdiff_iff]
    exact mem_innerLimitingSubdiff_of_mem_alOracle hμ hz
  exact ⟨fun h ↦ h1.1 h.1, fun hv ↦ ⟨h1.2 hv, h2⟩⟩

/-- For $\mu > 0$ and $z \in \mathbf{S}_\mu(x, \hat{y})$, `upsilonFiber` of `explicitAL` at
$(x, z)$ reduces to $\{\nabla f(x) + c'(x)^\top (\hat{y} + \mu^{-1}(c(x) - z))\}$. -/
theorem upsilonFiber_explicitAL_eq_singleton
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : GeneralizedProgram E F} {μ : ℝ} {yHat : F} {x : E} {z : F}
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (hμ : 0 < μ)
    (hz : z ∈ P.alOracle μ x yHat) :
    upsilonFiber (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) x z =
      {gradient P.f x + (fderiv ℝ P.c x).adjoint (yHat + μ⁻¹ • (P.c x - z))} := by
  rw [P.upsilonFiber_explicitAL_eq_upsilonFiber_innerExplicit hμ.ne' yHat x z]
  exact upsilonFiber_innerExplicit_eq_singleton hf hc hμ hz

/-- For $\mu \neq 0$, `IsApproxUpsilonPair` for `innerExplicit` and `explicitAL` are equivalent. -/
theorem isApproxUpsilonPair_innerExplicit_iff_explicitAL
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : GeneralizedProgram E F) {μ : ℝ} (hμ : μ ≠ 0) (yHat : F) (ε : ℝ) (x : E) (z : F) :
    IsApproxUpsilonPair (P.innerExplicit μ yHat) ε x z ↔
      IsApproxUpsilonPair (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) ε x z := by
  simp only [isApproxUpsilonPair_iff, P.paramArgmin_innerExplicit_eq_alOracle hμ x yHat,
    alOracle_def, P.upsilonFiber_explicitAL_eq_upsilonFiber_innerExplicit hμ yHat x z]

/-- For $\mu \neq 0$, `IsUpsilonStationary` for `innerExplicit` and `explicitAL` are equivalent. -/
theorem isUpsilonStationary_innerExplicit_iff_explicitAL
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : GeneralizedProgram E F) {μ : ℝ} (hμ : μ ≠ 0) (yHat : F) (x : E) :
    IsUpsilonStationary (P.innerExplicit μ yHat) x ↔
      IsUpsilonStationary (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) x := by
  simp only [isUpsilonStationary_iff_exists_isUpsilonPair, ← isApproxUpsilonPair_zero_iff,
    P.isApproxUpsilonPair_innerExplicit_iff_explicitAL hμ yHat 0 x]

/-- Characterization of $\varepsilon$-$\Upsilon$-stationary pairs for `innerExplicit` via oracle
membership and dual residual norm. -/
theorem isApproxUpsilonPair_innerExplicit_iff
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : GeneralizedProgram E F} {μ ε : ℝ} {yHat : F} {x : E} {z : F}
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (hμ : 0 < μ) :
    IsApproxUpsilonPair (P.innerExplicit μ yHat) ε x z ↔
      z ∈ P.alOracle μ x yHat ∧
        ‖gradient P.f x + (fderiv ℝ P.c x).adjoint (yHat + μ⁻¹ • (P.c x - z))‖ ≤ ε := by
  rw [isApproxUpsilonPair_iff, P.paramArgmin_innerExplicit_eq_alOracle hμ.ne' x yHat]
  refine and_congr_right fun hz ↦ ?_
  rw [upsilonFiber_innerExplicit_eq_singleton hf hc hμ hz]
  simp [Metric.infDist_singleton, dist_zero_left]

/-- Characterization of $\varepsilon$-$\Upsilon$-stationary pairs for `explicitAL` via oracle
membership and dual residual norm. -/
theorem isApproxUpsilonPair_explicitAL_iff
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : GeneralizedProgram E F} {μ ε : ℝ} {yHat : F} {x : E} {z : F}
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (hμ : 0 < μ) :
    IsApproxUpsilonPair (fun q : E × F ↦ P.explicitAL μ q.1 q.2 yHat) ε x z ↔
      z ∈ P.alOracle μ x yHat ∧
        ‖gradient P.f x + (fderiv ℝ P.c x).adjoint (yHat + μ⁻¹ • (P.c x - z))‖ ≤ ε := by
  rw [← P.isApproxUpsilonPair_innerExplicit_iff_explicitAL hμ.ne' yHat ε x z]
  exact isApproxUpsilonPair_innerExplicit_iff hf hc hμ

end InnerCalculus

end InnerProblem

/-! ### Regularity of the Inner Subproblem and Abstract Constraint Localization -/

section InnerRegularity

private lemma innerExplicit_eq_coe_add_highOrderProxObj
    {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : GeneralizedProgram E F) (μ : ℝ) (yHat : F) (x : E) (z : F) :
    P.innerExplicit μ yHat (x, z) =
      (P.f x : EReal) + highOrderProxObj P.g 2 μ (P.c x + μ • yHat) z := by
  rw [innerExplicit_apply, innerSmooth_apply, highOrderProxObj_apply, Real.rpow_two]
  set r : ℝ := ‖P.c x + μ • yHat - z‖ ^ 2 / (2 * μ)
  induction P.g z with
  | bot => simp
  | top =>
    rw [EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot r), EReal.coe_add_top]
  | coe s => simp only [← EReal.coe_add]; congr 1; ring

/-- Under `StandingAssumptions`, `innerSmooth` is $C^1$. -/
theorem StandingAssumptions.contDiff_innerSmooth
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) (μ : ℝ) (yHat : F) :
    ContDiff ℝ 1 (P.innerSmooth μ yHat) :=
  GeneralizedProgram.contDiff_innerSmooth hP.contDiff_f hP.contDiff_c μ yHat

/-- Under `StandingAssumptions`, $g$ is proper, lower semicontinuous, and order-$2$ prox-bounded.
-/
theorem StandingAssumptions.proper_lsc_proxBounded_g
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) :
    IsProperPotential P.g ∧ LowerSemicontinuous P.g ∧ IsHighOrderProxBounded P.g 2 :=
  ⟨hP.proper_g, hP.lsc_g, hP.proxBounded_g⟩

/-- Under `StandingAssumptions`, `innerExplicit` never takes $\bot$. -/
theorem StandingAssumptions.innerExplicit_ne_bot
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) (μ : ℝ) (yHat : F) (q : E × F) :
    P.innerExplicit μ yHat q ≠ ⊥ := by
  rw [innerExplicit_apply]
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hP.proper_g.ne_bot q.2⟩

/-- Under `StandingAssumptions`, `innerExplicit` is jointly lower semicontinuous. -/
theorem StandingAssumptions.lowerSemicontinuous_innerExplicit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) (μ : ℝ) (yHat : F) :
    LowerSemicontinuous (P.innerExplicit μ yHat) :=
  lowerSemicontinuous_coe_add (hP.contDiff_innerSmooth μ yHat).continuous
    (hP.lsc_g.comp continuous_snd)

/-- Under `StandingAssumptions` and $0 < \mu < \gamma_g$, `innerExplicit` is level-bounded in $z$
locally uniformly in $x$. -/
theorem StandingAssumptions.isLevelBoundedLocallyUniformly_innerExplicit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F) :
    IsLevelBoundedLocallyUniformly (P.innerExplicit μ yHat) := by
  rw [isLevelBoundedLocallyUniformly_iff_exists_norm_le]; intro x₀ α
  let β : ℝ := α - (P.f x₀ - 1)
  obtain ⟨W, hW, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1
    (isLevelBoundedLocallyUniformly_highOrderProxObj one_lt_two hμ hμ_lt))
    (P.c x₀ + μ • yHat) β
  have hU₁ : {x : E | P.f x₀ - 1 < P.f x} ∈ 𝓝 x₀ :=
    (tendsto_order.1 hP.contDiff_f.continuous.continuousAt.tendsto).1 (P.f x₀ - 1) (by linarith)
  have hU₂ : (fun x : E ↦ P.c x + μ • yHat) ⁻¹' W ∈ 𝓝 x₀ :=
    (hP.contDiff_c.continuous.add continuous_const).continuousAt.preimage_mem_nhds hW
  refine ⟨{x : E | P.f x₀ - 1 < P.f x} ∩ (fun x : E ↦ P.c x + μ • yHat) ⁻¹' W,
    Filter.inter_mem hU₁ hU₂, R, fun x hx z hz ↦ hR (P.c x + μ • yHat) hx.2 z ?_⟩
  rw [innerExplicit_eq_coe_add_highOrderProxObj] at hz
  have hfx : ((P.f x₀ - 1 : ℝ) : EReal) ≤ (P.f x : EReal) := EReal.coe_le_coe_iff.2 hx.1.le
  have hle : ((P.f x₀ - 1 : ℝ) : EReal) + highOrderProxObj P.g 2 μ (P.c x + μ • yHat) z ≤
      ((P.f x₀ - 1 : ℝ) : EReal) + (β : EReal) :=
    (add_le_add_left hfx _).trans (hz.trans (by
      rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (by dsimp [β]; linarith)))
  exact (erealAddConstOrderIso (P.f x₀ - 1)).le_iff_le.1 hle

/-- Under `StandingAssumptions` and $0 < \mu < \gamma_g$ on finite-dimensional $F$,
$\mathbf{S}_\mu(x, \hat{y})$ is nonempty for every $x \in E$. -/
theorem StandingAssumptions.nonempty_alOracle
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (x : E) (yHat : F) :
    (P.alOracle μ x yHat).Nonempty := by
  rw [alOracle_eq_highOrderProxOp P hμ x yHat]
  exact nonempty_highOrderProxOp hP.proper_g hP.lsc_g one_lt_two hμ hμ_lt (P.c x + μ • yHat)

/-- Under `StandingAssumptions` and $0 < \mu < \gamma_g$ on finite-dimensional $F$,
$\mathbf{S}_\mu(x, \hat{y})$ is compact for every $x \in E$. -/
theorem StandingAssumptions.isCompact_alOracle
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (x : E) (yHat : F) :
    IsCompact (P.alOracle μ x yHat) := by
  rw [alOracle_eq_highOrderProxOp P hμ x yHat]
  exact isCompact_highOrderProxOp hP.proper_g hP.lsc_g one_lt_two hμ hμ_lt (P.c x + μ • yHat)

/-- Under `StandingAssumptions` and $0 < \mu < \gamma_g$ on finite-dimensional $E$ and $F$,
$\bigcup_{x \in B} \mathbf{S}_\mu(x, \hat{y})$ is bounded on every bounded set $B \subseteq E$. -/
theorem StandingAssumptions.isBounded_biUnion_alOracle
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F)
    {B : Set E} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (⋃ x ∈ B, P.alOracle μ x yHat) := by
  let u : E → F := fun x ↦ P.c x + μ • yHat
  have hu : Continuous u := hP.contDiff_c.continuous.add continuous_const
  have hcomp : IsCompact (closure B) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hB.closure⟩
  have huB : Bornology.IsBounded (u '' B) :=
    (hcomp.image hu).isBounded.subset (Set.image_mono subset_closure)
  have heq : (⋃ x ∈ B, P.alOracle μ x yHat) = ⋃ v ∈ u '' B, highOrderProxOp P.g 2 μ v := by
    ext z; simp [u, alOracle_eq_highOrderProxOp P hμ _ yHat]
  rw [heq]
  exact isBounded_iUnion_highOrderProxOp_of_isBounded hP.proper_g one_lt_two hμ hμ_lt huB

private lemma paramValue_innerExplicit_eq_coe_add_moreau
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F) (x : E) :
    paramValue (P.innerExplicit μ yHat) x =
      ((P.f x + (highOrderMoreauEnv P.g 2 μ (P.c x + μ • yHat)).toReal : ℝ) : EReal) := by
  have hval : paramValue (P.innerExplicit μ yHat) x =
      (P.f x : EReal) + highOrderMoreauEnv P.g 2 μ (P.c x + μ • yHat) := by
    rw [paramValue_eq_iInf, highOrderMoreauEnv_eq_iInf, ← iInf_coe_add_ereal]
    exact iInf_congr fun z ↦ innerExplicit_eq_coe_add_highOrderProxObj P μ yHat x z
  have htop := highOrderMoreauEnv_ne_top hP.proper_g 2 μ (P.c x + μ • yHat)
  have hbot := highOrderMoreauEnv_ne_bot hP.proper_g hP.lsc_g one_lt_two hμ hμ_lt
    (P.c x + μ • yHat)
  conv_lhs => rw [hval, ← EReal.coe_toReal htop hbot, ← EReal.coe_add]

/-- Moreau-envelope decomposition
$p_{\mu, \hat{y}}(x) = f(x) + (g^\mu(c(x) + \mu \hat{y})).\mathrm{toReal}$ under
`StandingAssumptions` and $0 < \mu < \gamma_g$. -/
theorem StandingAssumptions.innerObj_eq_add_toReal_highOrderMoreauEnv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F) (x : E) :
    P.innerObj μ yHat x = P.f x + (highOrderMoreauEnv P.g 2 μ (P.c x + μ • yHat)).toReal := by
  rw [innerObj_apply, paramValue_innerExplicit_eq_coe_add_moreau hP hμ hμ_lt yHat x,
    EReal.toReal_coe]

/-- Finite real-valuedness `paramValue (P.innerExplicit μ yHat) x = (P.innerObj μ yHat x : EReal)`
under `StandingAssumptions` and $0 < \mu < \gamma_g$. -/
theorem StandingAssumptions.paramValue_innerExplicit_eq_coe_innerObj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F) (x : E) :
    paramValue (P.innerExplicit μ yHat) x = (P.innerObj μ yHat x : EReal) := by
  rw [hP.innerObj_eq_add_toReal_highOrderMoreauEnv hμ hμ_lt yHat x,
    paramValue_innerExplicit_eq_coe_add_moreau hP hμ hμ_lt yHat x]

/-- Local Lipschitz continuity of `innerObj` under `StandingAssumptions` and $0 < \mu < \gamma_g$.
-/
theorem StandingAssumptions.locallyLipschitz_innerObj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F) :
    LocallyLipschitz (P.innerObj μ yHat) := by
  have heq : P.innerObj μ yHat =
      fun x : E ↦ P.f x + (highOrderMoreauEnv P.g 2 μ (P.c x + μ • yHat)).toReal :=
    funext (hP.innerObj_eq_add_toReal_highOrderMoreauEnv hμ hμ_lt yHat)
  rw [heq]
  exact locallyLipschitz_add_real hP.contDiff_f.locallyLipschitz
    ((locallyLipschitz_toReal_highOrderMoreauEnv hP.proper_g hP.lsc_g one_lt_two hμ hμ_lt).comp
      (hP.contDiff_c.add contDiff_const).locallyLipschitz)

/-- Structural properties of the inner augmented Lagrangian subproblem under `StandingAssumptions`
and $0 < \mu < \gamma_g$: $C^1$ smoothness of `innerSmooth`, regularity of $g$, local uniform
level-boundedness of `innerExplicit`, nonemptiness/compactness/local boundedness of `alOracle`, and
real-valued Moreau-envelope representation and local Lipschitz continuity of `innerObj`. -/
theorem StandingAssumptions.inner_problem_properties
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F) :
    ContDiff ℝ 1 (P.innerSmooth μ yHat) ∧
      (IsProperPotential P.g ∧ LowerSemicontinuous P.g ∧ IsHighOrderProxBounded P.g 2) ∧
      IsLevelBoundedLocallyUniformly (P.innerExplicit μ yHat) ∧
      ((∀ x : E, (P.alOracle μ x yHat).Nonempty ∧ IsCompact (P.alOracle μ x yHat)) ∧
        ∀ B : Set E, Bornology.IsBounded B →
          Bornology.IsBounded (⋃ x ∈ B, P.alOracle μ x yHat)) ∧
      ((∀ x : E, paramValue (P.innerExplicit μ yHat) x = (P.innerObj μ yHat x : EReal)) ∧
        (∀ x : E, P.innerObj μ yHat x =
          P.f x + (highOrderMoreauEnv P.g 2 μ (P.c x + μ • yHat)).toReal) ∧
        LocallyLipschitz (P.innerObj μ yHat)) :=
  ⟨hP.contDiff_innerSmooth μ yHat,
    hP.proper_lsc_proxBounded_g,
    hP.isLevelBoundedLocallyUniformly_innerExplicit hμ hμ_lt yHat,
    ⟨fun x ↦ ⟨hP.nonempty_alOracle hμ hμ_lt x yHat, hP.isCompact_alOracle hμ hμ_lt x yHat⟩,
      fun _ hB ↦ hP.isBounded_biUnion_alOracle hμ hμ_lt yHat hB⟩,
    ⟨hP.paramValue_innerExplicit_eq_coe_innerObj hμ hμ_lt yHat,
      hP.innerObj_eq_add_toReal_highOrderMoreauEnv hμ hμ_lt yHat,
      hP.locallyLipschitz_innerObj hμ hμ_lt yHat⟩⟩

/-- Under `StandingAssumptions` and $0 < \mu < \gamma_g$ on finite-dimensional $F$,
`InnerWellPosed` is equivalent to `BddBelow (Set.range (P.innerObj μ yHat))`. -/
theorem StandingAssumptions.innerWellPosed_iff_bddBelow
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F) :
    P.InnerWellPosed μ yHat ↔ BddBelow (Set.range (P.innerObj μ yHat)) := by
  rw [innerWellPosed_iff]
  have hcoe := hP.paramValue_innerExplicit_eq_coe_innerObj hμ hμ_lt yHat
  constructor
  · rintro ⟨hbot, htop⟩
    let m : ℝ := (⨅ x : E, paramValue (P.innerExplicit μ yHat) x).toReal
    have hm : (m : EReal) = ⨅ x : E, paramValue (P.innerExplicit μ yHat) x :=
      EReal.coe_toReal htop.ne hbot.ne'
    refine ⟨m, ?_⟩; rintro _ ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.1 (by rw [← hcoe x, hm]; exact iInf_le _ x)
  · rintro ⟨b, hb⟩
    obtain ⟨x₀, -⟩ := hP.exists_isFeasible
    exact ⟨(EReal.bot_lt_coe b).trans_le (le_iInf fun x ↦ by
      rw [hcoe x]; exact EReal.coe_le_coe_iff.2 (hb ⟨x, rfl⟩)),
      (iInf_le _ x₀).trans_lt (by rw [hcoe x₀]; exact EReal.coe_lt_top _)⟩

/-- Reformulation embedding an abstract constraint $x \in X$ via $\bar{c}(x) := (c(x), x)$ and
$\bar{g}(z, z') := g(z) + \delta_X(z')$. -/
noncomputable def withAbstractConstraint {E F : Type*} (P : GeneralizedProgram E F) (X : Set E) :
    GeneralizedProgram E (WithLp 2 (F × E)) where
  f := P.f
  c x := WithLp.toLp 2 (P.c x, x)
  g q := P.g q.ofLp.1 + charIndicator X q.ofLp.2

/-- Definitional unfolding of `GeneralizedProgram.withAbstractConstraint`. -/
theorem withAbstractConstraint_def {E F : Type*} (P : GeneralizedProgram E F) (X : Set E) :
    P.withAbstractConstraint X =
      { f := P.f, c := fun x ↦ WithLp.toLp 2 (P.c x, x),
        g := fun q ↦ P.g q.ofLp.1 + charIndicator X q.ofLp.2 } := by rfl

@[simp, grind =]
theorem withAbstractConstraint_f {E F : Type*} (P : GeneralizedProgram E F) (X : Set E) :
    (P.withAbstractConstraint X).f = P.f := by rfl

@[simp, grind =]
theorem withAbstractConstraint_c {E F : Type*} (P : GeneralizedProgram E F) (X : Set E) (x : E) :
    (P.withAbstractConstraint X).c x = WithLp.toLp 2 (P.c x, x) := by rfl

@[simp, grind =]
theorem withAbstractConstraint_g {E F : Type*} (P : GeneralizedProgram E F) (X : Set E)
    (q : WithLp 2 (F × E)) :
    (P.withAbstractConstraint X).g q = P.g q.ofLp.1 + charIndicator X q.ofLp.2 := by rfl

/-- On $X$, the objective of `P.withAbstractConstraint X` agrees with `P.obj`. -/
theorem withAbstractConstraint_obj_of_mem {E F : Type*} (P : GeneralizedProgram E F) {X : Set E}
    {x : E} (hx : x ∈ X) : (P.withAbstractConstraint X).obj x = P.obj x := by
  simp [obj_apply, charIndicator_of_mem hx]

/-- When $g$ never attains $-\infty$, feasibility for `P.withAbstractConstraint X` is equivalent
to $x \in X$ and `P.IsFeasible x`. -/
theorem withAbstractConstraint_isFeasible_iff {E F : Type*} {P : GeneralizedProgram E F}
    (hg : ∀ z, P.g z ≠ ⊥) (X : Set E) {x : E} :
    (P.withAbstractConstraint X).IsFeasible x ↔ x ∈ X ∧ P.IsFeasible x := by
  rw [isFeasible_iff_g_ne_top, isFeasible_iff_g_ne_top, withAbstractConstraint_c,
    withAbstractConstraint_g, WithLp.ofLp_toLp]
  by_cases hx : x ∈ X
  · rw [charIndicator_of_mem hx, add_zero]; simp [hx]
  · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hg (P.c x))]; simp [hx]

/-- Compact localization well-posedness: for any nonempty compact $X \subseteq E$, under
`StandingAssumptions` and $0 < \mu < \gamma_g$, `innerObj` attains its minimum over $X$. -/
theorem StandingAssumptions.exists_isMinOn_innerObj_of_isCompact
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : GeneralizedProgram E F} (hP : P.StandingAssumptions) {μ : ℝ} (hμ : 0 < μ)
    (hμ_lt : ENNReal.ofReal μ < highOrderProxThreshold P.g 2) (yHat : F)
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) :
    ∃ xMin ∈ X, IsMinOn (P.innerObj μ yHat) X xMin :=
  hX_comp.exists_isMinOn hX_ne (hP.locallyLipschitz_innerObj hμ hμ_lt yHat).continuous.continuousOn

end InnerRegularity

end GeneralizedProgram

/-! ### Threshold Boundary Counterexample for Inner Subproblem Regularity -/

section ThresholdCounterexample

/-- Counterexample on $\mathbb{R}$ showing that at the quadratic prox-boundedness threshold
$\mu = \gamma_g = 1$, `StandingAssumptions` alone does not ensure local uniform level-boundedness
of `innerExplicit`, nonemptiness of `alOracle`, or finiteness from below of `paramValue`. -/
theorem exists_standingAssumptions_inner_threshold_failure :
    ∃ P : GeneralizedProgram ℝ ℝ,
      P.StandingAssumptions ∧
      highOrderProxThreshold P.g 2 = 1 ∧
      ¬ IsLevelBoundedLocallyUniformly (P.innerExplicit 1 0) ∧
      (∀ x : ℝ, P.alOracle 1 x 0 = ∅) ∧
      (∀ x : ℝ, paramValue (P.innerExplicit 1 0) x = ⊥) := by
  let P : GeneralizedProgram ℝ ℝ :=
    { f := fun x : ℝ ↦ x ^ 2, c := fun _ : ℝ ↦ 0,
      g := fun z : ℝ ↦ ((-(1 / 2 : ℝ) * z ^ 2 + z : ℝ) : EReal) }
  have hlsc_g : LowerSemicontinuous P.g := by
    have h := lowerSemicontinuous_coe_add
      (f := fun z : ℝ ↦ -(1 / 2 : ℝ) * z ^ 2 + z) (g := fun _ : ℝ ↦ (0 : EReal))
      ((continuous_const.mul (continuous_id.pow 2)).add continuous_id)
      lowerSemicontinuous_const
    have heq : P.g = fun z : ℝ ↦ ((-(1 / 2 : ℝ) * z ^ 2 + z : ℝ) : EReal) + (0 : EReal) :=
      funext fun z ↦ (add_zero _).symm
    rwa [heq]
  have hP_ass : P.StandingAssumptions :=
    { contDiff_f := contDiff_id.pow 2
      contDiff_c := contDiff_const
      proper_g := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      lsc_g := hlsc_g
      proxBounded_g := ⟨1 / 2, by norm_num, 0, (EReal.bot_lt_coe (-1)).trans_le (le_iInf fun z ↦ by
        rw [highOrderProxObj_apply, Real.rpow_two, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
        dsimp only [P]; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [sq_nonneg (z + 1)])⟩
      inf_obj_gt_bot := (EReal.bot_lt_coe 0).trans_le (le_iInf fun x ↦ by
        simp only [GeneralizedProgram.obj_apply, P]; norm_num
        exact EReal.coe_nonneg.2 (sq_nonneg x))
      inf_obj_lt_top := (iInf_le _ (0 : ℝ)).trans_lt (by simp [GeneralizedProgram.obj_apply, P]) }
  have hthresh : highOrderProxThreshold P.g 2 = 1 := by
    apply le_antisymm
    · rw [highOrderProxThreshold_def]; refine sSup_le ?_
      rintro _ ⟨γ, hγ_pos, rfl, v, hv⟩
      refine ENNReal.ofReal_le_one.2 (by_contra fun hγ_gt ↦ ?_)
      push Not at hγ_gt
      let a : ℝ := (γ - 1) / (2 * γ)
      have ha_pos : 0 < a := div_pos (sub_pos.2 hγ_gt) (by linarith)
      let b : ℝ := |1 - v / γ| + 1
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, (ℓ : EReal) ≤ highOrderMoreauEnv P.g 2 γ v := by
        rcases eq_or_ne (highOrderMoreauEnv P.g 2 γ v) ⊤ with htop | htop
        · exact ⟨0, htop ▸ le_top⟩
        · exact ⟨(highOrderMoreauEnv P.g 2 γ v).toReal, (EReal.coe_toReal htop hv.ne').le⟩
      let z : ℝ := (b + |v ^ 2 / (2 * γ) - ℓ| + 1) / a
      have hz_pos : 0 < z := div_pos (by dsimp [b]; positivity) ha_pos
      have hz_ge_one : 1 ≤ z := (one_le_div ha_pos).2 (by
        have ha1 : a < 1 := by dsimp [a]; rw [div_lt_one (by linarith)]; linarith
        dsimp [b]; linarith [abs_nonneg (1 - v / γ), abs_nonneg (v ^ 2 / (2 * γ) - ℓ)])
      have hval := hℓ.trans (highOrderMoreauEnv_le P.g 2 γ v z)
      rw [highOrderProxObj_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hval
      dsimp only [P] at hval; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hval
      have hid : -(1 / 2 : ℝ) * z ^ 2 + z + (v - z) ^ 2 / (2 * γ) =
          -a * z ^ 2 + (1 - v / γ) * z + v ^ 2 / (2 * γ) := by
        dsimp [a]; field_simp [hγ_pos.ne']; ring
      rw [hid] at hval
      have hlin : (1 - v / γ) * z ≤ b * z :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by dsimp [b]; linarith)) hz_pos.le
      have hquad : a * z ^ 2 = (b + |v ^ 2 / (2 * γ) - ℓ| + 1) * z := by
        calc a * z ^ 2 = (a * z) * z := by ring
          _ = (b + |v ^ 2 / (2 * γ) - ℓ| + 1) * z := by rw [mul_div_cancel₀ _ ha_pos.ne']
      have habs : v ^ 2 / (2 * γ) - ℓ ≤ |v ^ 2 / (2 * γ) - ℓ| * z :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hz_ge_one)
      nlinarith
    · rw [highOrderProxThreshold_def]
      refine le_sSup ⟨1, zero_lt_one, ENNReal.ofReal_one.symm, 1,
        (EReal.bot_lt_coe (1 / 2)).trans_le (le_iInf fun z ↦ ?_)⟩
      rw [highOrderProxObj_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      dsimp only [P]; rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  have hinner_eq : ∀ x z : ℝ, P.innerExplicit 1 0 (x, z) = ((x ^ 2 + z : ℝ) : EReal) := fun x z ↦ by
    rw [GeneralizedProgram.innerExplicit_apply, GeneralizedProgram.innerSmooth_apply]
    dsimp only [P]
    simp only [one_smul, add_zero, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, mul_one,
      ← EReal.coe_add]
    congr 1; ring
  have hparam_bot : ∀ x : ℝ, paramValue (P.innerExplicit 1 0) x = ⊥ := fun x ↦ by
    induction h : paramValue (P.innerExplicit 1 0) x with
    | bot => rfl
    | top =>
      have hle := paramValue_le (P.innerExplicit 1 0) x 0
      rw [h, hinner_eq, top_le_iff] at hle; exact False.elim (EReal.coe_ne_top _ hle)
    | coe r =>
      have hle := paramValue_le (P.innerExplicit 1 0) x (r - x ^ 2 - 1)
      rw [h, hinner_eq, EReal.coe_le_coe_iff] at hle; linarith
  have horacle_empty : ∀ x : ℝ, P.alOracle 1 x 0 = ∅ := fun x ↦ by
    rw [← P.paramArgmin_innerExplicit_eq_alOracle one_ne_zero x 0]
    ext z; simp [mem_paramArgmin_iff, hparam_bot x]
  have hnot_lb : ¬ IsLevelBoundedLocallyUniformly (P.innerExplicit 1 0) := by
    rw [isLevelBoundedLocallyUniformly_iff_exists_norm_le]; intro h
    obtain ⟨V, hV, R, hR⟩ := h 0 0
    let z : ℝ := -(max R 0 + 1)
    have hz_le : P.innerExplicit 1 0 (0, z) ≤ ((0 : ℝ) : EReal) := by
      rw [hinner_eq, EReal.coe_le_coe_iff]; dsimp [z]; linarith [le_max_right R 0]
    have hnorm := hR 0 (mem_of_mem_nhds hV) z hz_le
    have hz_norm : ‖z‖ = max R 0 + 1 := by
      rw [Real.norm_eq_abs]; dsimp [z]
      rw [abs_neg, abs_of_pos (by linarith [le_max_right R 0])]
    linarith [le_max_left R 0]
  exact ⟨P, hP_ass, hthresh, hnot_lb, horacle_empty, hparam_bot⟩

end ThresholdCounterexample

/-! ### Safeguarded Augmented Lagrangian Iterate Trajectory and Penalty Lemmas -/

namespace GeneralizedProgram

section OuterALM

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Non-terminating outer trajectory of the safeguarded implicit augmented Lagrangian method. -/
structure ALMSequence (P : GeneralizedProgram E F) where
  /-- Initial penalty parameter $\mu_0 > 0$. -/
  μ₀ : ℝ
  /-- Positivity of $\mu_0$. -/
  hμ₀ : 0 < μ₀
  /-- Primal feasibility contraction factor $\theta \in (0, 1)$. -/
  θ : ℝ
  /-- Lower bound $0 < \theta$. -/
  hθ_pos : 0 < θ
  /-- Upper bound $\theta < 1$. -/
  hθ_lt_one : θ < 1
  /-- Penalty reduction factor $\kappa \in (0, 1)$. -/
  κ : ℝ
  /-- Lower bound $0 < \kappa$. -/
  hκ_pos : 0 < κ
  /-- Upper bound $\kappa < 1$. -/
  hκ_lt_one : κ < 1
  /-- Bounded safeguarding set $Y \subseteq F$. -/
  Y : Set F
  /-- Nonemptiness of $Y$. -/
  hY_nonempty : Y.Nonempty
  /-- Boundedness of $Y$. -/
  hY_bdd : Bornology.IsBounded Y
  /-- Safeguarded multiplier estimates $\hat{y}_k$. -/
  yHat : ℕ → F
  /-- Safeguarded membership $\hat{y}_k \in Y$. -/
  hyHat_mem : ∀ k, yHat k ∈ Y
  /-- Inner subproblem stationarity tolerances $\varepsilon_k$. -/
  ε : ℕ → ℝ
  /-- Nonnegativity $\varepsilon_k \ge 0$. -/
  hε_nonneg : ∀ k, 0 ≤ ε k
  /-- Primal iterate sequence $x_k$. -/
  x : ℕ → E
  /-- Slack certificate sequence $z_k$. -/
  z : ℕ → F
  /-- Penalty parameter sequence $\mu_k$. -/
  μ : ℕ → ℝ
  /-- Inner approximate $\Upsilon$-stationarity certificate condition at step $k$. -/
  subproblem : ∀ k,
    IsApproxUpsilonPair (fun q : E × F ↦ P.explicitAL (μ k) q.1 q.2 (yHat k))
      (ε k) (x k) (z k)
  /-- Initial penalty assignment $\mu_0$. -/
  μ_zero : μ 0 = μ₀
  /-- First-step penalty preservation $\mu_1 = \mu_0$. -/
  μ_one : μ 1 = μ₀
  /-- Penalty update rule based on sufficient primal infeasibility decrease. -/
  μ_succ : ∀ k, μ (k + 2) =
    if ‖P.c (x (k + 1)) - z (k + 1)‖ ≤ θ * ‖P.c (x k) - z k‖ then μ (k + 1) else κ * μ (k + 1)

namespace ALMSequence

variable {P : GeneralizedProgram E F}

/-- First-order multiplier estimate $y_k := \hat{y}_k + \mu_k^{-1}(c(x_k) - z_k)$. -/
noncomputable def y (seq : P.ALMSequence) (k : ℕ) : F :=
  seq.yHat k + (seq.μ k)⁻¹ • (P.c (seq.x k) - seq.z k)

/-- Definitional unfolding of `ALMSequence.y`. -/
theorem y_def (seq : P.ALMSequence) :
    seq.y = fun k ↦ seq.yHat k + (seq.μ k)⁻¹ • (P.c (seq.x k) - seq.z k) := by rfl

@[simp, grind =]
theorem y_apply (seq : P.ALMSequence) (k : ℕ) :
    seq.y k = seq.yHat k + (seq.μ k)⁻¹ • (P.c (seq.x k) - seq.z k) := by rfl

/-- Primal-slack infeasibility measure $V_k := \|c(x_k) - z_k\|$. -/
noncomputable def V (seq : P.ALMSequence) (k : ℕ) : ℝ := ‖P.c (seq.x k) - seq.z k‖

/-- Definitional unfolding of `ALMSequence.V`. -/
theorem V_def (seq : P.ALMSequence) : seq.V = fun k ↦ ‖P.c (seq.x k) - seq.z k‖ := by rfl

@[simp, grind =]
theorem V_apply (seq : P.ALMSequence) (k : ℕ) : seq.V k = ‖P.c (seq.x k) - seq.z k‖ := by rfl

/-- Nonnegativity of $V_k$. -/
theorem V_nonneg (seq : P.ALMSequence) (k : ℕ) : 0 ≤ seq.V k := norm_nonneg _

/-- Penalty update written directly in terms of $V_k$. -/
theorem μ_succ_V (seq : P.ALMSequence) (k : ℕ) :
    seq.μ (k + 2) =
      if seq.V (k + 1) ≤ seq.θ * seq.V k then seq.μ (k + 1) else seq.κ * seq.μ (k + 1) :=
  seq.μ_succ k

/-- Every penalty parameter $\mu_k$ is strictly positive. -/
theorem μ_pos (seq : P.ALMSequence) : ∀ k : ℕ, 0 < seq.μ k
  | 0 => seq.μ_zero ▸ seq.hμ₀
  | 1 => seq.μ_one ▸ seq.hμ₀
  | k + 2 => by
      rw [seq.μ_succ k]; split_ifs
      · exact seq.μ_pos (k + 1)
      · exact mul_pos seq.hκ_pos (seq.μ_pos (k + 1))

private lemma μ_succ_le (seq : P.ALMSequence) : ∀ k : ℕ, seq.μ (k + 1) ≤ seq.μ k
  | 0 => by simp [seq.μ_zero, seq.μ_one]
  | k + 1 => by
      rw [seq.μ_succ k]; split_ifs
      · exact le_rfl
      · exact mul_le_of_le_one_left (seq.μ_pos (k + 1)).le seq.hκ_lt_one.le

/-- The penalty sequence $\{\mu_k\}$ is antitone (nonincreasing). -/
theorem antitone_μ (seq : P.ALMSequence) : Antitone seq.μ :=
  antitone_nat_of_succ_le seq.μ_succ_le

/-- Every penalty parameter satisfies $\mu_k \le \mu_0$. -/
theorem μ_le_μ₀ (seq : P.ALMSequence) (k : ℕ) : seq.μ k ≤ seq.μ₀ :=
  seq.μ_zero ▸ seq.antitone_μ (Nat.zero_le k)

/-- At each iteration $k$, $z_k \in \mathbf{S}_{\mu_k}(x_k, \hat{y}_k)$. -/
theorem z_mem_alOracle (seq : P.ALMSequence) (k : ℕ) :
    seq.z k ∈ P.alOracle (seq.μ k) (seq.x k) (seq.yHat k) :=
  (isApproxUpsilonPair_iff.1 (seq.subproblem k)).1

/-- At each iteration $k$, $z_k \in \mathrm{dom}\,g$, i.e., $g(z_k) < \top$. -/
theorem g_z_lt_top (seq : P.ALMSequence) (k : ℕ) : P.g (seq.z k) < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hne := apply_ne_top_of_mem_paramArgmin (seq.z_mem_alOracle k)
  dsimp only at hne
  rw [explicitAL_apply, htop, EReal.coe_add_top,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hne
  exact hne rfl

/-- At each iteration $k$, $y_k \in \partial g(z_k)$. -/
theorem y_mem_subdiff (seq : P.ALMSequence) (k : ℕ) :
    seq.y k ∈ innerLimitingSubdiff P.g (seq.z k) :=
  mem_innerLimitingSubdiff_of_mem_alOracle (seq.μ_pos k) (seq.z_mem_alOracle k)

/-- Dual infeasibility bound $\|\nabla f(x_k) + c'(x_k)^\top y_k\| \le \varepsilon_k$. -/
theorem dual_residual_le [CompleteSpace E] [CompleteSpace F] (seq : P.ALMSequence)
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (k : ℕ) :
    ‖gradient P.f (seq.x k) + (fderiv ℝ P.c (seq.x k)).adjoint (seq.y k)‖ ≤ seq.ε k :=
  ((isApproxUpsilonPair_explicitAL_iff hf hc (seq.μ_pos k)).1 (seq.subproblem k)).2

/-- Penalty dichotomy: either $\{\mu_k\}$ is bounded below by some $\mu_{\min} > 0$, or
$\mu_k \to 0$. -/
theorem bddBelow_pos_or_tendsto_zero (seq : P.ALMSequence) :
    (∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) ∨ Tendsto seq.μ atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range seq.μ) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (seq.μ_pos k).le⟩
  have htend := tendsto_atTop_ciInf seq.antitone_μ hbdd
  rcases lt_or_eq_of_le (le_ciInf fun k ↦ (seq.μ_pos k).le) with hpos | hzero
  · exact Or.inl ⟨⨅ k, seq.μ k, hpos, fun k ↦ ciInf_le hbdd k⟩
  · exact Or.inr (hzero ▸ htend)

/-- When $\{\mu_k\}$ is bounded away from zero, $\mu_k$ becomes eventually constant at some
$\mu_\ast > 0$ from an index $k_\ast$, and $V_{k+1} \le \theta V_k$ for all $k \ge k_\ast$. -/
theorem eventually_const_and_decay_of_bddBelow (seq : P.ALMSequence)
    (hμ_min : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) :
    ∃ (kStar : ℕ) (μStar : ℝ), 0 < μStar ∧
      (∀ k ≥ kStar, seq.μ k = μStar) ∧ (∀ k ≥ kStar, seq.V (k + 1) ≤ seq.θ * seq.V k) := by
  rcases hμ_min with ⟨μ_min, hμ_min_pos, hle_min⟩
  have hbdd : BddBelow (Set.range seq.μ) := ⟨μ_min, by rintro _ ⟨k, rfl⟩; exact hle_min k⟩
  let μLim : ℝ := ⨅ k, seq.μ k
  have hμLim_pos : 0 < μLim := hμ_min_pos.trans_le (le_ciInf hle_min)
  have htend : Tendsto seq.μ atTop (𝓝 μLim) := tendsto_atTop_ciInf seq.antitone_μ hbdd
  have hev : ∀ᶠ k in atTop, seq.κ * seq.μ (k + 1) < seq.μ (k + 2) :=
    ((htend.comp (tendsto_add_atTop_nat 1)).const_mul seq.κ).eventually_lt
      (htend.comp (tendsto_add_atTop_nat 2)) (mul_lt_of_lt_one_left hμLim_pos seq.hκ_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hstep : ∀ k ≥ N, seq.V (k + 1) ≤ seq.θ * seq.V k ∧ seq.μ (k + 2) = seq.μ (k + 1) := by
    intro k hk
    have hstrict := hN k hk; have hupd := seq.μ_succ_V k
    by_cases hcond : seq.V (k + 1) ≤ seq.θ * seq.V k
    · simp only [hcond, ↓reduceIte] at hupd; exact ⟨hcond, hupd⟩
    · simp only [hcond, ↓reduceIte] at hupd; exact False.elim (hstrict.ne hupd.symm)
  have hconst_add : ∀ m : ℕ, seq.μ (N + 1 + m) = seq.μ (N + 1) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show N + 1 + (m + 1) = (N + m) + 2 by omega, (hstep (N + m) (Nat.le_add_right N m)).2,
        show (N + m) + 1 = N + 1 + m by omega, ih]
  refine ⟨N + 1, seq.μ (N + 1), seq.μ_pos (N + 1), fun k hk ↦ ?_, fun k hk ↦ (hstep k (by omega)).1⟩
  rw [show k = N + 1 + (k - (N + 1)) by omega, hconst_add]

/-- When $\{\mu_k\}$ is bounded away from zero, $\{V_k\}$ is summable. -/
theorem summable_V_of_bddBelow (seq : P.ALMSequence)
    (hμ_min : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) :
    Summable seq.V := by
  obtain ⟨kStar, _, -, -, hdecay⟩ := seq.eventually_const_and_decay_of_bddBelow hμ_min
  have hgeom : ∀ m : ℕ, seq.V (m + kStar) ≤ seq.V kStar * seq.θ ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + kStar = (m + kStar) + 1 by omega]
      calc seq.V ((m + kStar) + 1)
          ≤ seq.θ * seq.V (m + kStar) := hdecay (m + kStar) (Nat.le_add_left kStar m)
        _ ≤ seq.θ * (seq.V kStar * seq.θ ^ m) := mul_le_mul_of_nonneg_left ih seq.hθ_pos.le
        _ = seq.V kStar * seq.θ ^ (m + 1) := by rw [pow_succ]; ring
  exact (_root_.summable_nat_add_iff kStar).1 <|
    Summable.of_nonneg_of_le (fun m ↦ seq.V_nonneg (m + kStar)) hgeom
      ((summable_geometric_of_lt_one seq.hθ_pos.le seq.hθ_lt_one).mul_left (seq.V kStar))

/-- When $\{\mu_k\}$ is bounded away from zero, $V_k \to 0$. -/
theorem tendsto_V_zero_of_bddBelow (seq : P.ALMSequence)
    (hμ_min : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) :
    Tendsto seq.V atTop (𝓝 0) :=
  (seq.summable_V_of_bddBelow hμ_min).tendsto_atTop_zero

end ALMSequence

end OuterALM

end GeneralizedProgram

/-! ### Non-Degenerate Intended-Domain Witness -/

section NonVacuityWitness

/-- Non-degenerate 2D composite generalized program jointly inhabiting `StandingAssumptions`,
`InnerWellPosed`, and a non-constant contracting safeguarded `ALMSequence` trajectory with
positive initial infeasibility and vanishing tolerances $\varepsilon_k \to 0$. -/
theorem exists_nondegenerate_almSequence :
    ∃ (P : GeneralizedProgram (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (seq : P.ALMSequence),
      P.StandingAssumptions ∧ P.InnerWellPosed 1 0 ∧ 0 < seq.V 0 ∧
      Tendsto seq.ε atTop (𝓝 0) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.2 fun h ↦
    one_ne_zero (congrFun (congrArg WithLp.ofLp h) 0)
  let P : GeneralizedProgram E2 E2 :=
    { f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, c := id, g := charIndicator ({0} : Set E2) }
  have hproper : IsProperPotential P.g :=
    ⟨charIndicator_ne_bot ({0} : Set E2), 0, by
      dsimp [P]; rw [charIndicator_of_mem (mem_singleton 0)]; exact EReal.coe_ne_top 0⟩
  have hlsc : LowerSemicontinuous P.g := fun z a ha ↦ by
    dsimp [P] at ha ⊢
    by_cases hz : z = 0
    · subst hz; rw [charIndicator_of_mem (mem_singleton 0)] at ha
      exact Eventually.of_forall fun w ↦ ha.trans_le (charIndicator_nonneg _ w)
    · filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
      rw [charIndicator_of_notMem hw]; exact ha.trans_le le_top
  have hthresh : highOrderProxThreshold P.g 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow two_pos fun z ↦ charIndicator_nonneg _ z
  have hP : P.StandingAssumptions :=
    { contDiff_f := by
        have hsq : ContDiff ℝ 1 (fun v : E2 ↦ ‖v‖ ^ 2) := by
          convert contDiff_norm_rpow (E := E2) (p := (2 : ℝ)) one_lt_two using 1
          ext v; exact (Real.rpow_two ‖v‖).symm
        exact contDiff_const.mul hsq
      contDiff_c := contDiff_id
      proper_g := hproper
      lsc_g := hlsc
      proxBounded_g := isHighOrderProxBounded_iff_pos_threshold.2 (by simp [hthresh])
      inf_obj_gt_bot := (EReal.bot_lt_coe 0).trans_le (le_iInf fun x ↦ by
        rw [GeneralizedProgram.obj_apply]
        exact add_nonneg (EReal.coe_nonneg.2 (by dsimp [P]; positivity))
          (charIndicator_nonneg _ _))
      inf_obj_lt_top := (iInf_le _ (0 : E2)).trans_lt (by
        rw [GeneralizedProgram.obj_apply]; dsimp [P]
        rw [charIndicator_of_mem (mem_singleton (0 : E2))]; simp) }
  have hμ_lt : ENNReal.ofReal (1 : ℝ) < highOrderProxThreshold P.g 2 := by
    rw [hthresh]; exact ENNReal.ofReal_lt_top
  have hwp : P.InnerWellPosed 1 0 := by
    rw [hP.innerWellPosed_iff_bddBelow zero_lt_one hμ_lt 0]
    refine ⟨0, ?_⟩; rintro _ ⟨x, rfl⟩
    rw [hP.innerObj_eq_add_toReal_highOrderMoreauEnv zero_lt_one hμ_lt 0 x]
    have h0 : (0 : EReal) ≤ highOrderMoreauEnv P.g 2 1 (P.c x + (1 : ℝ) • (0 : E2)) :=
      le_iInf fun z ↦ add_nonneg (charIndicator_nonneg _ z) (EReal.coe_nonneg.2 (by positivity))
    have hfx : 0 ≤ P.f x := by dsimp [P]; positivity
    linarith [EReal.toReal_nonneg h0]
  have horacle : ∀ x : E2, (0 : E2) ∈ P.alOracle 1 x 0 := fun x ↦ by
    rw [P.alOracle_eq_highOrderProxOp zero_lt_one x 0]
    refine mem_highOrderProxOp_of_isMinOn ?_ ?_ (isMinOn_univ_iff.2 fun z ↦ ?_)
    · rw [highOrderProxObj_apply]
      exact EReal.add_ne_bot_iff.2 ⟨hproper.ne_bot 0, EReal.coe_ne_bot _⟩
    · rw [highOrderProxObj_apply]; dsimp [P]
      rw [charIndicator_of_mem (mem_singleton (0 : E2)), zero_add]; exact EReal.coe_ne_top _
    · by_cases hz : z = 0
      · subst hz; exact le_rfl
      · conv_rhs =>
          rw [highOrderProxObj_apply]; dsimp [P]
          rw [charIndicator_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  have hgrad_f : ∀ x : E2, gradient P.f x = x := fun x ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_rpow_norm_div x one_lt_two using 1
    · ext u; dsimp [P]; rw [Real.rpow_two]; ring
    · ext v; change ⟪x, v⟫_ℝ = ‖x‖ ^ ((2 : ℝ) - 2) * ⟪x, v⟫_ℝ
      rw [sub_self, Real.rpow_zero, one_mul]
  let xSeq : ℕ → E2 := fun k ↦ ((1 / 4 : ℝ) ^ k) • e₀
  have hx_norm : ∀ k, ‖xSeq k‖ = (1 / 4 : ℝ) ^ k * ‖e₀‖ := fun k ↦ by
    dsimp [xSeq]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpair : ∀ k, IsApproxUpsilonPair (fun q : E2 × E2 ↦ P.explicitAL 1 q.1 q.2 0)
      (2 * ((1 / 4 : ℝ) ^ k * ‖e₀‖)) (xSeq k) 0 := fun k ↦ by
    rw [GeneralizedProgram.isApproxUpsilonPair_explicitAL_iff hP.contDiff_f hP.contDiff_c
      zero_lt_one]
    refine ⟨horacle (xSeq k), ?_⟩
    have hfd_c : fderiv ℝ P.c (xSeq k) = ContinuousLinearMap.id ℝ E2 := fderiv_fun_id
    rw [hgrad_f (xSeq k), hfd_c, ContinuousLinearMap.adjoint_id]
    dsimp [P]; simp only [sub_zero, inv_one, one_smul, zero_add, ← two_smul ℝ (xSeq k), norm_smul,
      Real.norm_of_nonneg (zero_le_two (α := ℝ)), hx_norm]
    exact le_rfl
  let seq : P.ALMSequence := {
    μ₀ := 1, hμ₀ := zero_lt_one,
    θ := 1 / 2, hθ_pos := by norm_num, hθ_lt_one := by norm_num,
    κ := 1 / 2, hκ_pos := by norm_num, hκ_lt_one := by norm_num,
    Y := {0}, hY_nonempty := Set.singleton_nonempty 0, hY_bdd := Bornology.isBounded_singleton,
    yHat := fun _ ↦ 0, hyHat_mem := fun _ ↦ Set.mem_singleton 0,
    ε := fun k ↦ 2 * ((1 / 4 : ℝ) ^ k * ‖e₀‖), hε_nonneg := fun k ↦ by positivity,
    x := xSeq, z := fun _ ↦ 0, μ := fun _ ↦ 1,
    subproblem := hpair,
    μ_zero := rfl, μ_one := rfl,
    μ_succ := fun k ↦ by
      have hle : ‖P.c (xSeq (k + 1)) - 0‖ ≤ (1 / 2 : ℝ) * ‖P.c (xSeq k) - 0‖ := by
        dsimp [P]; simp only [sub_zero, hx_norm, pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k, he₀_pos]
      simp only [hle, ↓reduceIte] }
  refine ⟨P, seq, hP, hwp, ?_, ?_⟩
  · simp [GeneralizedProgram.ALMSequence.V_apply, seq, P, hx_norm, he₀_pos]
  · have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    simpa [seq] using (htend.mul_const ‖e₀‖).const_mul 2

end NonVacuityWitness

end Papers.arxiv_2302_00363
