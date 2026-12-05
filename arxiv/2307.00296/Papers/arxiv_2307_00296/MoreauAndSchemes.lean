module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v1), https://arxiv.org/abs/2307.00296v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2307_00296.ProblemSetup

import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Moreau's Identity, Primal-Dual Algorithm, and Linearized ADMM Scheme

Moreau decomposition identities on real Hilbert spaces together with the primal-dual and
linearized ADMM algorithmic operators, subproblem minimizer/maximizer characterizations, and
recursive iterate sequences under standard Lean axioms:

- **Moreau's identity**: `isMinOn_proximal_iff`, `isMinOn_fenchelConjugate_proximal_iff`,
  `moreau_identity_one`, `moreau_identity_scaled`, and `moreau_identity_of_isMinOn`.
- **Primal-dual scheme**: `pdPrimalStep`, `pdPrimalStep_eq_proximalOp_rescaled`,
  `isMinOn_pdPrimalStep_iff`, `pdExtrapolate`, `pdDualStep`, `isMaxOn_pdDualStep_iff`,
  `isMaxOn_pdDualStep_rewritten_iff`, and `pdIter`.
- **Linearized ADMM scheme**: `ladmmYStep`, `isMinOn_ladmmYStep_iff`, `ladmmLamStep`,
  `ladmmUStep`, `ladmmUStep_eq_proximalOp_rescaled`, `isMinOn_ladmmUStep_iff`, and `ladmmIter`.

## Main declarations

- `Papers.arxiv_2307_00296.isMinOn_proximal_iff`,
  `Papers.arxiv_2307_00296.isMinOn_fenchelConjugate_proximal_iff`,
  `Papers.arxiv_2307_00296.moreau_identity_one`,
  `Papers.arxiv_2307_00296.moreau_identity_scaled`,
  `Papers.arxiv_2307_00296.moreau_identity_of_isMinOn`.
- `Papers.arxiv_2307_00296.pdPrimalStep`, `Papers.arxiv_2307_00296.pdExtrapolate`,
  `Papers.arxiv_2307_00296.pdDualStep`, `Papers.arxiv_2307_00296.pdIter`.
- `Papers.arxiv_2307_00296.ladmmYStep`, `Papers.arxiv_2307_00296.ladmmUStep`,
  `Papers.arxiv_2307_00296.ladmmLamStep`, `Papers.arxiv_2307_00296.ladmmIter`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v1`, lines
198–209, 303–339): `\label{pd1}`–`\label{pd3}`, `\label{pds2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00296

open Filter Set Topology
open scoped NNReal InnerProductSpace

/-! ### Private Helpers -/

private lemma ereal_add_coe_le_iff {a b : EReal} {c : ℝ} :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  induction a <;> induction b <;> simp [← EReal.coe_add, EReal.bot_add]

private lemma quad_min_eq {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {a : ℝ} (ha : a ≠ 0) (b q : Y) : (a / 2) * ‖q‖ ^ 2 - ⟪q, b⟫_ℝ =
      ((a / 2) * ‖(1 / a) • b‖ ^ 2 - ⟪(1 / a) • b, b⟫_ℝ) + (a / 2) * ‖q - (1 / a) • b‖ ^ 2 := by
  have h1 : ⟪q, b⟫_ℝ = a * ⟪q, (1 / a) • b⟫_ℝ := by
    rw [← real_inner_smul_right, smul_smul, mul_one_div, div_self ha, one_smul]
  have h2 : ⟪(1 / a) • b, b⟫_ℝ = a * ‖(1 / a) • b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right, smul_smul, mul_one_div, div_self ha,
      one_smul]
  rw [norm_sub_sq_real, h1, h2]; ring

/-! ### Moreau's Identity and Unique-Minimizer Characterizations -/

section MoreauIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

private lemma toNNReal_inv_eq {s : ℝ} (hs : 0 < s) :
    (Real.toNNReal s)⁻¹ = Real.toNNReal s⁻¹ := by
  ext; rw [NNReal.coe_inv, Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ (inv_pos.2 hs).le]

/-- Characterization of the minimizer of $v \mapsto \varphi(v) + \frac{1}{2s}\|v - w\|^2$. -/
theorem isMinOn_proximal_iff (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {s : ℝ} (hs : 0 < s) (w v : H) :
    IsMinOn (fun z ↦ φ z + (((1 / (2 * s)) * ‖z - w‖ ^ 2 : ℝ) : EReal)) Set.univ v ↔
      v = VariationalAnalysis.proximalOp φ (Real.toNNReal s) w := by
  have hτ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ w v,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ w z, dist_eq_norm, dist_eq_norm,
    norm_sub_rev w v, norm_sub_rev w z, Real.coe_toNNReal s hs.le]
  simp only [show ∀ d : ℝ, 1 / (2 * s) * d = d / (2 * s) from fun d ↦ by ring]

/-- Existence and uniqueness of the proximal minimizer of $\varphi + \frac{1}{2s}\|\cdot - w\|^2$.
-/
theorem existsUnique_isMinOn_proximal (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {s : ℝ} (hs : 0 < s) (w : H) :
    ∃! v : H, IsMinOn (fun z ↦ φ z + (((1 / (2 * s)) * ‖z - w‖ ^ 2 : ℝ) : EReal)) Set.univ v :=
  ⟨VariationalAnalysis.proximalOp φ (Real.toNNReal s) w,
    (isMinOn_proximal_iff hφ hconv hlsc hs w _).2 rfl,
    fun v hv ↦ (isMinOn_proximal_iff hφ hconv hlsc hs w v).1 hv⟩

/-- Characterization of the minimizer of $v \mapsto \varphi^*(v) + \frac{s}{2}\|v - s^{-1}w\|^2$. -/
theorem isMinOn_fenchelConjugate_proximal_iff (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {s : ℝ} (hs : 0 < s) (w v : H) :
    IsMinOn (fun z ↦ TauCeti.fenchelConjugate (innerₗ H) φ z +
        (((s / 2) * ‖z - s⁻¹ • w‖ ^ 2 : ℝ) : EReal)) Set.univ v ↔
      v = VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ)
        (Real.toNNReal s⁻¹) (s⁻¹ • w) := by
  obtain ⟨hφs_prop, hφs_conv, hφs_lsc⟩ :=
    VariationalAnalysis.fenchelConjugate_innerₗ_regularity hφ hconv hlsc
  have hcoeff : ∀ z : H, (s / 2) * ‖z - s⁻¹ • w‖ ^ 2 = (1 / (2 * s⁻¹)) * ‖z - s⁻¹ • w‖ ^ 2 :=
    fun z ↦ by field_simp [hs.ne']
  simp_rw [hcoeff]
  exact isMinOn_proximal_iff hφs_prop hφs_conv hφs_lsc (inv_pos.2 hs) (s⁻¹ • w) v

/-- Existence and uniqueness of the dual proximal minimizer of
$\varphi^* + \frac{s}{2}\|\cdot - s^{-1}w\|^2$. -/
theorem existsUnique_isMinOn_fenchelConjugate_proximal
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {s : ℝ} (hs : 0 < s) (w : H) :
    ∃! v : H, IsMinOn (fun z ↦ TauCeti.fenchelConjugate (innerₗ H) φ z +
      (((s / 2) * ‖z - s⁻¹ • w‖ ^ 2 : ℝ) : EReal)) Set.univ v :=
  ⟨VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ) (Real.toNNReal s⁻¹)
      (s⁻¹ • w),
    (isMinOn_fenchelConjugate_proximal_iff hφ hconv hlsc hs w _).2 rfl,
    fun v hv ↦ (isMinOn_fenchelConjugate_proximal_iff hφ hconv hlsc hs w v).1 hv⟩

theorem isMinOn_proximal_one_iff (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ) (w v : H) :
    IsMinOn (fun z ↦ φ z + (((1 / 2 : ℝ) * ‖z - w‖ ^ 2 : ℝ) : EReal)) Set.univ v ↔
      v = VariationalAnalysis.proximalOp φ 1 w := by
  simpa using isMinOn_proximal_iff hφ hconv hlsc zero_lt_one w v

theorem isMinOn_fenchelConjugate_proximal_one_iff (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ) (w v : H) :
    IsMinOn (fun z ↦ TauCeti.fenchelConjugate (innerₗ H) φ z +
        (((1 / 2 : ℝ) * ‖z - w‖ ^ 2 : ℝ) : EReal)) Set.univ v ↔
      v = VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ) 1 w := by
  simpa using isMinOn_fenchelConjugate_proximal_iff hφ hconv hlsc zero_lt_one w v

/-- Unit-step Moreau decomposition identity $w = \mathrm{prox}_\varphi(w) +
\mathrm{prox}_{\varphi^*}(w)$. -/
theorem moreau_identity_one (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ) (w : H) :
    w = VariationalAnalysis.proximalOp φ 1 w +
      VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ) 1 w :=
  VariationalAnalysis.moreau_decomposition_proximalOp_one hφ hconv hlsc w

/-- Scaled Moreau decomposition identity $w = \mathrm{prox}_{s \varphi}(w) +
s \, \mathrm{prox}_{s^{-1} \varphi^*}(s^{-1} w)$. -/
theorem moreau_identity_scaled (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {s : ℝ} (hs : 0 < s) (w : H) :
    w = VariationalAnalysis.proximalOp φ (Real.toNNReal s) w +
      s • VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ)
        (Real.toNNReal s⁻¹) (s⁻¹ • w) := by
  have h := VariationalAnalysis.moreau_decomposition_proximalOp hφ hconv hlsc
    (Real.toNNReal_pos.2 hs) w
  rwa [Real.coe_toNNReal s hs.le, toNNReal_inv_eq hs] at h

/-- Scaled Moreau decomposition expressed directly in terms of primal and dual minimizers. -/
theorem moreau_identity_of_isMinOn (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {s : ℝ} (hs : 0 < s) {w v₁ v₂ : H}
    (hv₁ : IsMinOn (fun z ↦ φ z + (((1 / (2 * s)) * ‖z - w‖ ^ 2 : ℝ) : EReal)) Set.univ v₁)
    (hv₂ : IsMinOn (fun z ↦ TauCeti.fenchelConjugate (innerₗ H) φ z +
      (((s / 2) * ‖z - s⁻¹ • w‖ ^ 2 : ℝ) : EReal)) Set.univ v₂) :
    w = v₁ + s • v₂ := by
  rw [(isMinOn_proximal_iff hφ hconv hlsc hs w v₁).1 hv₁,
    (isMinOn_fenchelConjugate_proximal_iff hφ hconv hlsc hs w v₂).1 hv₂]
  exact moreau_identity_scaled hφ hconv hlsc hs w

end MoreauIdentity

/-! ### Primal-Dual Scheme and Linearized ADMM Steps & Iterates -/

section Algorithms

section PrimalDualDefs

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y)

/-- Primal update step $u^{k+1}$ of the primal-dual algorithm. -/
noncomputable def pdPrimalStep (α : ℝ) (θ : U → EReal) (r : ℝ) (u : U) (p : Y) : U :=
  VariationalAnalysis.proximalOp (controlRegFunctional α θ) (Real.toNNReal r)
    (u - r • ContinuousLinearMap.adjoint S p)
theorem pdPrimalStep_def (α : ℝ) (θ : U → EReal) (r : ℝ) (u : U) (p : Y) :
    pdPrimalStep S α θ r u p = VariationalAnalysis.proximalOp (controlRegFunctional α θ)
      (Real.toNNReal r) (u - r • ContinuousLinearMap.adjoint S p) := by rfl
@[simp, grind =] theorem pdPrimalStep_apply (α : ℝ) (θ : U → EReal) (r : ℝ) (u : U) (p : Y) :
    pdPrimalStep S α θ r u p = VariationalAnalysis.proximalOp (controlRegFunctional α θ)
      (Real.toNNReal r) (u - r • ContinuousLinearMap.adjoint S p) := by rfl

/-- Rescaled proximal representation of `pdPrimalStep` isolating $\theta$. -/
theorem pdPrimalStep_eq_proximalOp_rescaled {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {q : U × ℝ | θ q.1 ≤ q.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (u : U) (p : Y) :
    pdPrimalStep S α θ r u p = VariationalAnalysis.proximalOp θ (Real.toNNReal (r / (1 + r * α)))
      ((1 + r * α)⁻¹ • (u - r • ContinuousLinearMap.adjoint S p)) := by
  have hγ : VariationalAnalysis.InGamma0 θ :=
    VariationalAnalysis.inGamma0_iff.2 ⟨hθ_prop, hθ_lsc, hθ_conv⟩
  have hdef : ∀ z : U, controlRegFunctional α θ z =
      θ z + (α : EReal) * VariationalAnalysis.halfNormSq z := fun z ↦ by
    rw [controlRegFunctional_def, VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul, add_comm]
    congr 2; ring
  have hres := VariationalAnalysis.proximalOp_add_coe_mul_halfNormSq_of_eq hγ
    (μ := 1) (χ₀ := α) hdef zero_lt_one hα (Real.toNNReal_pos.2 hr)
    (u - r • ContinuousLinearMap.adjoint S p)
  rw [pdPrimalStep_def]
  simpa only [Real.toNNReal_one, mul_one, Real.coe_toNNReal r hr.le, one_mul] using hres

/-- Unique subproblem optimality for the primal update step `pdPrimalStep`. -/
theorem isMinOn_pdPrimalStep_iff {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {q : U × ℝ | θ q.1 ≤ q.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (u : U) (p : Y) (uNext : U) :
    IsMinOn (fun u' : U ↦ controlRegFunctional α θ u' +
        ((⟪p, S u'⟫_ℝ + (1 / (2 * r)) * ‖u' - u‖ ^ 2 : ℝ) : EReal)) Set.univ uNext ↔
      uNext = pdPrimalStep S α θ r u p := by
  have hg_prop := isProperPotential_controlRegFunctional α hθ_prop
  have hg_conv := convex_epigraph_controlRegFunctional hα hθ_prop.ne_bot hθ_conv
  have hg_lsc := lowerSemicontinuous_controlRegFunctional α hθ_prop.ne_bot hθ_lsc
  have hτ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  set x : U := u - r • ContinuousLinearMap.adjoint S p
  set C : ℝ := -⟪p, S u⟫_ℝ + (r / 2) * ‖ContinuousLinearMap.adjoint S p‖ ^ 2
  have hre : ∀ z : U, ((edist x z ^ 2 / (2 * (Real.toNNReal r : ENNReal)) : ENNReal) : EReal) =
      ((⟪p, S z⟫_ℝ + (1 / (2 * r)) * ‖z - u‖ ^ 2 : ℝ) : EReal) + (C : EReal) := fun z ↦ by
    have hcoe := TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z
    rw [hcoe, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      dist_eq_norm, Real.coe_toNNReal r hr.le,
      show x - z = (u - z) - r • ContinuousLinearMap.adjoint S p by dsimp only [x]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, real_inner_smul_right,
      inner_sub_left, ContinuousLinearMap.adjoint_inner_right, norm_sub_rev u z]
    have hcomm : ⟪z, ContinuousLinearMap.adjoint S p⟫_ℝ = ⟪p, S z⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have hcomm2 : ⟪S u, p⟫_ℝ = ⟪p, S u⟫_ℝ := real_inner_comm _ _
    rw [hcomm, hcomm2]
    dsimp only [C]; field_simp [hr.ne']; ring
  rw [pdPrimalStep_def,
    VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun u' ↦ ?_
  rw [hre uNext, hre u', ← add_assoc, ← add_assoc, ereal_add_coe_le_iff]

/-- Existence and uniqueness of the primal subproblem minimizer `pdPrimalStep`. -/
theorem existsUnique_isMinOn_pdPrimalStep {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {q : U × ℝ | θ q.1 ≤ q.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (u : U) (p : Y) :
    ∃! uNext : U, IsMinOn (fun u' : U ↦ controlRegFunctional α θ u' +
      ((⟪p, S u'⟫_ℝ + (1 / (2 * r)) * ‖u' - u‖ ^ 2 : ℝ) : EReal)) Set.univ uNext :=
  ⟨pdPrimalStep S α θ r u p,
    (isMinOn_pdPrimalStep_iff S hα hθ_prop hθ_conv hθ_lsc hr u p _).2 rfl,
    fun _ hu ↦ (isMinOn_pdPrimalStep_iff S hα hθ_prop hθ_conv hθ_lsc hr u p _).1 hu⟩

end PrimalDualDefs

/-- Extrapolation step $\bar{u}^k = 2 u^{k+1} - u^k$ of the primal-dual method. -/
noncomputable def pdExtrapolate {U : Type*} [AddCommGroup U] [Module ℝ U] (u uNext : U) : U :=
  (2 : ℝ) • uNext - u
theorem pdExtrapolate_def {U : Type*} [AddCommGroup U] [Module ℝ U] (u uNext : U) :
    pdExtrapolate u uNext = (2 : ℝ) • uNext - u := by rfl
@[simp, grind =] theorem pdExtrapolate_apply {U : Type*} [AddCommGroup U] [Module ℝ U]
    (u uNext : U) : pdExtrapolate u uNext = (2 : ℝ) • uNext - u := by rfl
/-- Fixed-point identity `pdExtrapolate u u = u` when $u^{k+1} = u^k$. -/
theorem pdExtrapolate_self {U : Type*} [AddCommGroup U] [Module ℝ U] (u : U) :
    pdExtrapolate u u = u := by rw [pdExtrapolate_def]; module

section DualAndLADMMSteps

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Dual update step $p^{k+1}$ of the primal-dual algorithm. -/
noncomputable def pdDualStep (s : ℝ) (uBar : U) (p : Y) : Y :=
  (1 / (1 + 1 / s)) • (S uBar + (1 / s) • p - y_d)
theorem pdDualStep_def (s : ℝ) (uBar : U) (p : Y) :
    pdDualStep S y_d s uBar p = (1 / (1 + 1 / s)) • (S uBar + (1 / s) • p - y_d) := by rfl
@[simp, grind =] theorem pdDualStep_apply (s : ℝ) (uBar : U) (p : Y) :
    pdDualStep S y_d s uBar p = (1 + s⁻¹)⁻¹ • (S uBar + s⁻¹ • p - y_d) := by simp [pdDualStep_def]

private lemma pdDualStep_sq_rewrite {S : U →L[ℝ] Y} {y_d : Y} {s : ℝ} (hs : 0 < s)
    (uBar : U) (p q : Y) :
    ⟪q, S uBar - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖q‖ ^ 2 - (1 / (2 * s)) * ‖q - p‖ ^ 2 =
      -(((1 + 1 / s) / 2) * ‖q‖ ^ 2 - ⟪q, S uBar + (1 / s) • p - y_d⟫_ℝ) -
        (1 / (2 * s)) * ‖p‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_right, inner_sub_right, inner_add_right, real_inner_smul_right]
  field_simp [hs.ne']; ring

/-- Unique subproblem optimality for the dual update step `pdDualStep`. -/
theorem isMaxOn_pdDualStep_iff {s : ℝ} (hs : 0 < s) (uBar : U) (p pNext : Y) :
    IsMaxOn (fun p' : Y ↦ ((⟪p', S uBar⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) p') -
        (((1 / (2 * s)) * ‖p' - p‖ ^ 2 : ℝ) : EReal)) Set.univ pNext ↔
      pNext = pdDualStep S y_d s uBar p := by
  have hobj : ∀ q : Y, ((⟪q, S uBar⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) q) -
        (((1 / (2 * s)) * ‖q - p‖ ^ 2 : ℝ) : EReal) =
      ((⟪q, S uBar - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖q‖ ^ 2 - (1 / (2 * s)) * ‖q - p‖ ^ 2 : ℝ) :
        EReal) := fun q ↦ by
    rw [fenchelConjugate_trackingCostEReal, ← EReal.coe_sub, ← EReal.coe_sub, inner_sub_right]
    congr 1; ring
  have hd : 1 + 1 / s ≠ 0 := by positivity
  simp_rw [isMaxOn_iff, mem_univ, forall_const, hobj, EReal.coe_le_coe_iff,
    pdDualStep_sq_rewrite hs uBar p]
  refine ⟨fun hmax ↦ ?_, fun hq q ↦ ?_⟩
  · have h1 := quad_min_eq hd (S uBar + (1 / s) • p - y_d) pNext
    have h2 := quad_min_eq hd (S uBar + (1 / s) • p - y_d) (pdDualStep S y_d s uBar p)
    rw [← pdDualStep_def] at h1 h2; have htest := hmax (pdDualStep S y_d s uBar p)
    have hnorm : ((1 + 1 / s) / 2) * ‖pNext - pdDualStep S y_d s uBar p‖ ^ 2 ≤ 0 := by linarith
    have hsq : ‖pNext - pdDualStep S y_d s uBar p‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hnorm (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))
  · rw [hq, quad_min_eq hd (S uBar + (1 / s) • p - y_d) q,
      quad_min_eq hd (S uBar + (1 / s) • p - y_d) (pdDualStep S y_d s uBar p), ← pdDualStep_def]
    have hpos : 0 ≤ ((1 + 1 / s) / 2) * ‖q - pdDualStep S y_d s uBar p‖ ^ 2 := by positivity
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    linarith

/-- Existence and uniqueness of the dual subproblem maximizer `pdDualStep`. -/
theorem existsUnique_isMaxOn_pdDualStep {s : ℝ} (hs : 0 < s) (uBar : U) (p : Y) :
    ∃! pNext : Y, IsMaxOn (fun p' : Y ↦ ((⟪p', S uBar⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) p') -
      (((1 / (2 * s)) * ‖p' - p‖ ^ 2 : ℝ) : EReal)) Set.univ pNext :=
  ⟨pdDualStep S y_d s uBar p, (isMaxOn_pdDualStep_iff S y_d hs uBar p _).2 rfl,
    fun _ hp ↦ (isMaxOn_pdDualStep_iff S y_d hs uBar p _).1 hp⟩

/-- Unique subproblem optimality for the completed-square dual maximization objective
$-f^*(p') - \frac{1}{2s}\|p' - (p + s S \bar{u})\|^2$. -/
theorem isMaxOn_pdDualStep_rewritten_iff {s : ℝ} (hs : 0 < s) (uBar : U) (p pNext : Y) :
    IsMaxOn (fun p' : Y ↦ -TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) p' -
        (((1 / (2 * s)) * ‖p' - (p + s • S uBar)‖ ^ 2 : ℝ) : EReal)) Set.univ pNext ↔
      pNext = pdDualStep S y_d s uBar p := by
  have hshift : ∀ q : Y,
      -TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) q -
          (((1 / (2 * s)) * ‖q - (p + s • S uBar)‖ ^ 2 : ℝ) : EReal) =
        (((⟪q, S uBar⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) q) -
          (((1 / (2 * s)) * ‖q - p‖ ^ 2 : ℝ) : EReal)) +
          ((-(⟪p, S uBar⟫_ℝ + (s / 2) * ‖S uBar‖ ^ 2) : ℝ) : EReal) := fun q ↦ by
    rw [fenchelConjugate_trackingCostEReal, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      show q - (p + s • S uBar) = (q - p) - s • S uBar by abel, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg hs.le, mul_pow, real_inner_smul_right, inner_sub_left]
    field_simp [hs.ne']; ring
  rw [← isMaxOn_pdDualStep_iff S y_d hs uBar p pNext, isMaxOn_iff, isMaxOn_iff]
  refine forall_congr' fun q ↦ ?_
  simp only [mem_univ, forall_true_left, hshift q, hshift pNext, ereal_add_coe_le_iff]

/-- Linearized ADMM $y$-update step $y^{k+1}$. -/
noncomputable def ladmmYStep (s : ℝ) (u : U) (lam : Y) : Y :=
  (1 / (1 + s)) • (y_d + s • S u + lam)
theorem ladmmYStep_def (s : ℝ) (u : U) (lam : Y) :
    ladmmYStep S y_d s u lam = (1 / (1 + s)) • (y_d + s • S u + lam) := by rfl
@[simp, grind =] theorem ladmmYStep_apply (s : ℝ) (u : U) (lam : Y) :
    ladmmYStep S y_d s u lam = (1 + s)⁻¹ • (y_d + s • S u + lam) := by simp [ladmmYStep_def]

private lemma ladmmYStep_sq_rewrite {S : U →L[ℝ] Y} {y_d : Y} {s : ℝ} (hs : 0 < s)
    (u : U) (lam q : Y) :
    trackingCost y_d q - ⟪q, s • S u⟫_ℝ + (s / 2) * ‖q - (1 / s) • lam‖ ^ 2 =
      ((1 + s) / 2) * ‖q‖ ^ 2 - ⟪q, y_d + s • S u + lam⟫_ℝ +
        ((1 / 2 : ℝ) * ‖y_d‖ ^ 2 + (1 / (2 * s)) * ‖lam‖ ^ 2) := by
  rw [trackingCost_def, norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg
    (one_div_nonneg.2 hs.le), mul_pow, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, inner_add_right, real_inner_smul_right]
  field_simp [hs.ne']; ring

/-- Unique subproblem optimality for the linearized ADMM $y$-update step `ladmmYStep`. -/
theorem isMinOn_ladmmYStep_iff {s : ℝ} (hs : 0 < s) (u : U) (lam yNext : Y) :
    IsMinOn (fun y' : Y ↦ trackingCostEReal y_d y' +
        ((-⟪y', s • S u⟫_ℝ + (s / 2) * ‖y' - (1 / s) • lam‖ ^ 2 : ℝ) : EReal)) Set.univ yNext ↔
      yNext = ladmmYStep S y_d s u lam := by
  have hobj : ∀ q : Y, trackingCostEReal y_d q +
        ((-⟪q, s • S u⟫_ℝ + (s / 2) * ‖q - (1 / s) • lam‖ ^ 2 : ℝ) : EReal) =
      ((trackingCost y_d q - ⟪q, s • S u⟫_ℝ + (s / 2) * ‖q - (1 / s) • lam‖ ^ 2 : ℝ) :
        EReal) := fun q ↦ by rw [trackingCostEReal_def, ← EReal.coe_add]; congr 1; ring
  have hd : 1 + s ≠ 0 := by positivity
  simp_rw [isMinOn_iff, mem_univ, forall_const, hobj, EReal.coe_le_coe_iff,
    ladmmYStep_sq_rewrite hs u lam]
  refine ⟨fun hmin ↦ ?_, fun hy q ↦ ?_⟩
  · have h1 := quad_min_eq hd (y_d + s • S u + lam) yNext
    have h2 := quad_min_eq hd (y_d + s • S u + lam) (ladmmYStep S y_d s u lam)
    rw [← ladmmYStep_def] at h1 h2; have htest := hmin (ladmmYStep S y_d s u lam)
    have hnorm : ((1 + s) / 2) * ‖yNext - ladmmYStep S y_d s u lam‖ ^ 2 ≤ 0 := by linarith
    have hsq : ‖yNext - ladmmYStep S y_d s u lam‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hnorm (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))
  · rw [hy, quad_min_eq hd (y_d + s • S u + lam) q,
      quad_min_eq hd (y_d + s • S u + lam) (ladmmYStep S y_d s u lam), ← ladmmYStep_def]
    have hpos : 0 ≤ ((1 + s) / 2) * ‖q - ladmmYStep S y_d s u lam‖ ^ 2 := by positivity
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    linarith

/-- Existence and uniqueness of the linearized ADMM $y$-subproblem minimizer `ladmmYStep`. -/
theorem existsUnique_isMinOn_ladmmYStep {s : ℝ} (hs : 0 < s) (u : U) (lam : Y) :
    ∃! yNext : Y, IsMinOn (fun y' : Y ↦ trackingCostEReal y_d y' +
      ((-⟪y', s • S u⟫_ℝ + (s / 2) * ‖y' - (1 / s) • lam‖ ^ 2 : ℝ) : EReal)) Set.univ yNext :=
  ⟨ladmmYStep S y_d s u lam, (isMinOn_ladmmYStep_iff S y_d hs u lam _).2 rfl,
    fun _ hy ↦ (isMinOn_ladmmYStep_iff S y_d hs u lam _).1 hy⟩

omit y_d in
/-- Linearized ADMM dual multiplier update step $\lambda^{k+1} = \lambda^k + s(Su^{k+1} -
y^{k+1})$. -/
noncomputable def ladmmLamStep (s : ℝ) (uNext : U) (yNext lam : Y) : Y :=
  lam + s • (S uNext - yNext)
omit y_d in
theorem ladmmLamStep_def (s : ℝ) (uNext : U) (yNext lam : Y) :
    ladmmLamStep S s uNext yNext lam = lam + s • (S uNext - yNext) := by rfl
omit y_d in
@[simp, grind =] theorem ladmmLamStep_apply (s : ℝ) (uNext : U) (yNext lam : Y) :
    ladmmLamStep S s uNext yNext lam = lam + s • (S uNext - yNext) := by rfl

end DualAndLADMMSteps

section IterationsAndTrajectories

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y)

section PdIterDef
variable (y_d : Y)

/-- Primal-dual iteration sequence $k \mapsto (u^k, p^k)$. -/
noncomputable def pdIter (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (p0 : Y) : ℕ → U × Y
  | 0 => (u0, p0)
  | k + 1 => let cur := pdIter α θ r s u0 p0 k; let uNext := pdPrimalStep S α θ r cur.1 cur.2
    (uNext, pdDualStep S y_d s (pdExtrapolate cur.1 uNext) cur.2)
theorem pdIter_def (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (p0 : Y) (k : ℕ) :
    pdIter S y_d α θ r s u0 p0 k = match k with
      | 0 => (u0, p0)
      | n + 1 => let cur := pdIter S y_d α θ r s u0 p0 n
        let uNext := pdPrimalStep S α θ r cur.1 cur.2
        (uNext, pdDualStep S y_d s (pdExtrapolate cur.1 uNext) cur.2) := by cases k <;> rfl
@[simp, grind =] theorem pdIter_zero (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (p0 : Y) :
    pdIter S y_d α θ r s u0 p0 0 = (u0, p0) := by rfl
@[simp, grind =] theorem pdIter_succ (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (p0 : Y)
    (k : ℕ) : pdIter S y_d α θ r s u0 p0 (k + 1) =
      (pdPrimalStep S α θ r (pdIter S y_d α θ r s u0 p0 k).1 (pdIter S y_d α θ r s u0 p0 k).2,
        pdDualStep S y_d s (pdExtrapolate (pdIter S y_d α θ r s u0 p0 k).1
          (pdPrimalStep S α θ r (pdIter S y_d α θ r s u0 p0 k).1
            (pdIter S y_d α θ r s u0 p0 k).2)) (pdIter S y_d α θ r s u0 p0 k).2) := by rfl

end PdIterDef

/-- Linearized ADMM $u$-update step $u^{k+1}$. -/
noncomputable def ladmmUStep (α : ℝ) (θ : U → EReal) (r s : ℝ) (u : U)
    (yNext lam : Y) : U := pdPrimalStep S α θ r u (lam + s • (S u - yNext))
theorem ladmmUStep_def (α : ℝ) (θ : U → EReal) (r s : ℝ) (u : U) (yNext lam : Y) :
    ladmmUStep S α θ r s u yNext lam = pdPrimalStep S α θ r u (lam + s • (S u - yNext)) := by rfl
@[simp, grind =] theorem ladmmUStep_apply (α : ℝ) (θ : U → EReal) (r s : ℝ) (u : U)
    (yNext lam : Y) :
    ladmmUStep S α θ r s u yNext lam = pdPrimalStep S α θ r u (lam + s • (S u - yNext)) := by rfl

/-- Rescaled proximal representation of `ladmmUStep`. -/
theorem ladmmUStep_eq_proximalOp_rescaled {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {q : U × ℝ | θ q.1 ≤ q.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u : U) (yNext lam : Y) :
    ladmmUStep S α θ r s u yNext lam =
      VariationalAnalysis.proximalOp θ (Real.toNNReal (r / (1 + r * α)))
        ((1 + r * α)⁻¹ • (u - r • ContinuousLinearMap.adjoint S (lam + s • (S u - yNext)))) :=
  pdPrimalStep_eq_proximalOp_rescaled S hα hθ_prop hθ_conv hθ_lsc hr u _

/-- Unique subproblem optimality for the linearized ADMM $u$-update step `ladmmUStep`. -/
theorem isMinOn_ladmmUStep_iff {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {q : U × ℝ | θ q.1 ≤ q.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u : U) (yNext lam : Y) (uNext : U) :
    IsMinOn (fun u' : U ↦ controlRegFunctional α θ u' +
        ((⟪lam + s • (S u - yNext), S u'⟫_ℝ + (1 / (2 * r)) * ‖u' - u‖ ^ 2 : ℝ) : EReal))
        Set.univ uNext ↔ uNext = ladmmUStep S α θ r s u yNext lam :=
  isMinOn_pdPrimalStep_iff S hα hθ_prop hθ_conv hθ_lsc hr u (lam + s • (S u - yNext)) uNext

/-- Existence and uniqueness of the linearized ADMM $u$-subproblem minimizer `ladmmUStep`. -/
theorem existsUnique_isMinOn_ladmmUStep {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {q : U × ℝ | θ q.1 ≤ q.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u : U) (yNext lam : Y) :
    ∃! uNext : U, IsMinOn (fun u' : U ↦ controlRegFunctional α θ u' +
      ((⟪lam + s • (S u - yNext), S u'⟫_ℝ + (1 / (2 * r)) * ‖u' - u‖ ^ 2 : ℝ) : EReal))
      Set.univ uNext :=
  existsUnique_isMinOn_pdPrimalStep S hα hθ_prop hθ_conv hθ_lsc hr u _

section LadmmIterDef
variable (y_d : Y)

/-- Linearized ADMM iteration sequence $k \mapsto (u^k, y^k, \lambda^k)$. -/
noncomputable def ladmmIter (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U)
    (y0 lam0 : Y) : ℕ → U × Y × Y
  | 0 => (u0, y0, lam0)
  | k + 1 => let cur := ladmmIter α θ r s u0 y0 lam0 k
    let yNext := ladmmYStep S y_d s cur.1 cur.2.2
    let uNext := ladmmUStep S α θ r s cur.1 yNext cur.2.2
    (uNext, yNext, ladmmLamStep S s uNext yNext cur.2.2)
theorem ladmmIter_def (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y) (k : ℕ) :
    ladmmIter S y_d α θ r s u0 y0 lam0 k = match k with
      | 0 => (u0, y0, lam0)
      | n + 1 => let cur := ladmmIter S y_d α θ r s u0 y0 lam0 n
        let yNext := ladmmYStep S y_d s cur.1 cur.2.2
        let uNext := ladmmUStep S α θ r s cur.1 yNext cur.2.2
        (uNext, yNext, ladmmLamStep S s uNext yNext cur.2.2) := by cases k <;> rfl
@[simp, grind =] theorem ladmmIter_zero (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U)
    (y0 lam0 : Y) : ladmmIter S y_d α θ r s u0 y0 lam0 0 = (u0, y0, lam0) := by rfl
@[simp, grind =] theorem ladmmIter_succ (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U)
    (y0 lam0 : Y) (k : ℕ) : ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1) =
      (ladmmUStep S α θ r s (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
          (ladmmYStep S y_d s (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
            (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2)
          (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2,
        ladmmYStep S y_d s (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
          (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2,
        ladmmLamStep S s (ladmmUStep S α θ r s (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
            (ladmmYStep S y_d s (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
              (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2)
            (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2)
          (ladmmYStep S y_d s (ladmmIter S y_d α θ r s u0 y0 lam0 k).1
            (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2)
          (ladmmIter S y_d α θ r s u0 y0 lam0 k).2.2) := by rfl

end LadmmIterDef

end IterationsAndTrajectories

end Algorithms

end Papers.arxiv_2307_00296
