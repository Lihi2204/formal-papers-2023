module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.MeasureTheory.Measure.Atomless

import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Core Definitions for Affine Optimal Control Stability and Genericity

This module defines the abstract affine optimal control model, feasible control set, standing
assumptions, minimality and strict minimality radii, bang-bang controls, $L^\infty$--$L^1$ duality
pairing, localized/local/global perturbed solution mappings, local and global stability notions,
Gâteaux differentiability and switching mappings, normal cones, strong subregularity of the
optimality mapping, and $L^p$-regularized objective functionals.

## Main declarations

* `feasibleSet`, `StandingAssumption`, `IsWeakSeqContinuousOn`: feasible control set $\mathcal U$
  and standing assumptions on $(X, \mathcal A, \mu)$, $U \subseteq \mathbb R^m$, and
  $\mathcal J : \mathcal U \to \mathbb R$.
* `minimalityRadius`, `IsLocalMinimizer`, `IsGlobalMinimizer`, `IsBangBang`: minimality radii
  $\bar r_{u^*}$, local/global optimality, and the almost-everywhere extreme-point condition.
* `strictMinimalityRadius`, `IsStrictLocalMinimizer`, `IsStrictGlobalMinimizer`: strict minimality
  radii $\hat r_{u^*}$ and strict local/global optimality.
* `dualityPairing`, `perturbedObj`, `localizedSolMap`, `localSolMap`, `globalSolMap`: linear
  perturbations by $\xi \in L^\infty(X)^m$ and the solution correspondences
  $\mathcal S_{u^*,\gamma}$, $\mathcal S_{\mathrm{loc}}$, and $\mathcal S_{\mathrm{gbl}}$.
* `HasLocalStabilityProp`, `IsLocallyStableAt`, `stabilityRadius`, `IsGloballyStableAt`: local and
  global stability definitions and the stability radius $\hat\gamma_{u^*}$.
* `HasObjGateauxDerivAt`, `SwitchingAssumption`, `normalConeFeasible`, `optimalityMap`,
  `IsCriticalPoint`, `IsLocallyIsolatedCriticalPoint`, `criticalRadius`,
  `IsStronglySubregularWith`, `IsStronglySubregular`, `subregularityRadius`, `pRegObjective`:
  first-order optimality system, strong subregularity, and $p$-regularization.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`):
  - Eq. (`\label{conset}`), (`\label{cost}`), Assumption `\label{standingass}`:
    `feasibleSet`, `IsWeakSeqContinuousOn`, `StandingAssumption`.
  - Definition (minimality radius, L178–184): `minimalityRadius`, `IsLocalMinimizer`,
    `IsGlobalMinimizer`.
  - Definition (bang-bang control, L228–233): `IsBangBang`.
  - Definition (strict minimality radius, L291–297): `strictMinimalityRadius`,
    `IsStrictLocalMinimizer`, `IsStrictGlobalMinimizer`.
  - Section 4.1 (L509–546): `dualityPairing`, `perturbedObj`, `localizedSolMap`, `localSolMap`,
    `globalSolMap`.
  - Definitions `\label{locdef}` & `\label{locdefgbl}`: `HasLocalStabilityProp`,
    `IsLocallyStableAt`, `stabilityRadius`, `IsGloballyStableAt`.
  - Definitions `\label{Gatdiff}`, `\label{iscrimin}`, `\label{Stapropefo}`, Assumption
    `\label{A2}`, and Section 5.3 (`\mathcal P_p(\eta)`): `HasObjGateauxDerivAt`,
    `SwitchingAssumption`, `normalConeFeasible`, `optimalityMap`, `IsCriticalPoint`,
    `IsLocallyIsolatedCriticalPoint`, `criticalRadius`, `IsStronglySubregularWith`,
    `IsStronglySubregular`, `subregularityRadius`, `pRegObjective`.

## Formalization notes

None in definitions; see `README.md#formalization-notes` for theorem-level notes on
Theorem `regloc` and Lemma `exissequ`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_05418

section Model

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- The feasible control set
$\mathcal U := \{u \in L^1(X; \mathbb R^m) : u(x) \in U \text{ for a.e. } x \in X\}$. -/
@[expose] def feasibleSet (U : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure X) :
    Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :=
  {u | ∀ᵐ x ∂μ, (u : X → EuclideanSpace ℝ (Fin m)) x ∈ U}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (U : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure X) :
    feasibleSet U μ =
      {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ | ∀ᵐ x ∂μ, (u : X → EuclideanSpace ℝ (Fin m)) x ∈ U} :=
  rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp]
theorem mem_feasibleSet_iff {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}
    {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    u ∈ feasibleSet U μ ↔ ∀ᵐ x ∂μ, (u : X → EuclideanSpace ℝ (Fin m)) x ∈ U := Iff.rfl

/-- Convex combinations of elements in `feasibleSet U μ` remain in `feasibleSet U μ` when `U` is
convex. -/
theorem convex_feasibleSet {U : Set (EuclideanSpace ℝ (Fin m))} (hU : Convex ℝ U)
    (μ : Measure X) : Convex ℝ (feasibleSet U μ) := by
  intro u hu v hv a b ha hb hab
  rw [mem_feasibleSet_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v),
    Lp.coeFn_smul a u, Lp.coeFn_smul b v] with x hxu hxv hadd ha_smul hb_smul
  rw [hadd, Pi.add_apply, ha_smul, Pi.smul_apply, hb_smul, Pi.smul_apply]
  exact hU hxu hxv ha hb hab

/-- Weak sequential continuity of a real-valued functional on a subset `S` of a real normed
space. -/
@[expose] def IsWeakSeqContinuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (J : S → ℝ) : Prop :=
  ∀ (u : ℕ → S) (u₀ : S),
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n).1) atTop (𝓝 (toWeakSpace ℝ E u₀.1)) →
    Tendsto (fun n ↦ J (u n)) atTop (𝓝 (J u₀))

/-- Definitional unfolding of `IsWeakSeqContinuousOn`. -/
theorem isWeakSeqContinuousOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (J : S → ℝ) :
    IsWeakSeqContinuousOn S J =
      ∀ (u : ℕ → S) (u₀ : S),
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n).1) atTop (𝓝 (toWeakSpace ℝ E u₀.1)) →
        Tendsto (fun n ↦ J (u n)) atTop (𝓝 (J u₀)) := rfl

/-- Standing assumption of the abstract affine optimal control problem: $(X, \mathcal A, \mu)$ is a
finite nonatomic measure space, $U \subseteq \mathbb R^m$ is compact and convex with at least two
distinct elements, and $\mathcal J : \mathcal U \to \mathbb R$ is weakly sequentially continuous. -/
structure StandingAssumption (U : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure X)
    (J : feasibleSet U μ → ℝ) : Prop where
  /-- The underlying measure $\mu$ is finite. -/
  isFiniteMeasure : IsFiniteMeasure μ
  /-- The underlying measure $\mu$ has no atoms. -/
  isAtomless : IsAtomless μ
  /-- The pointwise control set $U$ is compact. -/
  isCompact : IsCompact U
  /-- The pointwise control set $U$ is convex. -/
  convex : Convex ℝ U
  /-- The pointwise control set $U$ contains at least two distinct elements. -/
  nontrivial : Nontrivial U
  /-- The objective functional $\mathcal J$ is weakly sequentially continuous on $\mathcal U$. -/
  weakSeqContinuous : IsWeakSeqContinuousOn (feasibleSet U μ) J

end Model

section MinimalityAndBangBang

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- The minimality radius $\bar r_{u^*} \in [0, \infty]$ of a feasible control $u^* \in \mathcal U$.
-/
@[expose] noncomputable def minimalityRadius (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) :
    ℝ≥0∞ :=
  sSup ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
    {δ : ℝ≥0 | ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ (δ : ℝ) → J uStar ≤ J u})

/-- Definitional unfolding of `minimalityRadius`. -/
theorem minimalityRadius_def (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) :
    minimalityRadius J uStar =
      sSup ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
        {δ : ℝ≥0 | ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ (δ : ℝ) → J uStar ≤ J u}) := rfl

/-- $u^* \in \mathcal U$ is a local minimizer if $\bar r_{u^*} > 0$. -/
@[expose] def IsLocalMinimizer (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) : Prop :=
  0 < minimalityRadius J uStar

/-- $u^* \in \mathcal U$ is a global minimizer if $\bar r_{u^*} = +\infty$. -/
@[expose] def IsGlobalMinimizer (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) : Prop :=
  minimalityRadius J uStar = ⊤

/-- Characterization of `IsLocalMinimizer` via existence of a positive radius $\delta > 0$. -/
theorem isLocalMinimizer_iff {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ} :
    IsLocalMinimizer J uStar ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ δ → J uStar ≤ J u := by
  unfold IsLocalMinimizer minimalityRadius
  rw [lt_sSup_iff]
  constructor
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, hpos⟩
    exact ⟨(δ : ℝ), NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hpos), hδ⟩
  · rintro ⟨δ, hδpos, hδ⟩
    refine ⟨ENNReal.ofNNReal ⟨δ, hδpos.le⟩, ⟨⟨δ, hδpos.le⟩, hδ, rfl⟩, ?_⟩
    exact ENNReal.coe_pos.mpr (NNReal.coe_pos.mpr hδpos)

/-- Characterization of `IsGlobalMinimizer` as global optimality on $\mathcal U$. -/
theorem isGlobalMinimizer_iff {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ} :
    IsGlobalMinimizer J uStar ↔ ∀ u : feasibleSet U μ, J uStar ≤ J u := by
  unfold IsGlobalMinimizer minimalityRadius
  constructor
  · intro htop u
    have hlt : (‖u.1 - uStar.1‖₊ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    rw [← htop, lt_sSup_iff] at hlt
    obtain ⟨_, ⟨δ, hδ, rfl⟩, hltδ⟩ := hlt
    exact hδ u (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hltδ.le))
  · intro hglob
    refine eq_top_iff.mpr (le_sSup_iff.mpr fun b hb ↦ ?_)
    by_contra! hlt
    cases b with
    | top => exact lt_irrefl ⊤ hlt
    | coe r =>
      have hr : ((r + 1 : ℝ≥0) : ℝ≥0∞) ∈
          (fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
            {δ : ℝ≥0 | ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ (δ : ℝ) → J uStar ≤ J u} :=
        ⟨r + 1, fun u _ ↦ hglob u, rfl⟩
      have hle := hb hr
      exact not_lt_of_ge hle (ENNReal.coe_lt_coe.mpr (lt_add_one r))

/-- Any global minimizer is a local minimizer. -/
theorem IsGlobalMinimizer.isLocalMinimizer {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ}
    (h : IsGlobalMinimizer J uStar) : IsLocalMinimizer J uStar := by
  rw [IsLocalMinimizer, h]
  exact bot_lt_top

/-- A feasible control $u \in \mathcal U$ is bang-bang if $u(x) \in \mathrm{ext}\,U$ for
$\mu$-a.e. $x \in X$. -/
@[expose] def IsBangBang (U : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure X)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) : Prop :=
  ∀ᵐ x ∂μ, (u : X → EuclideanSpace ℝ (Fin m)) x ∈ Set.extremePoints ℝ U

/-- Definitional unfolding of `IsBangBang`. -/
theorem isBangBang_def (U : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure X)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    IsBangBang U μ u = (∀ᵐ x ∂μ, (u : X → EuclideanSpace ℝ (Fin m)) x ∈ Set.extremePoints ℝ U) :=
  rfl

/-- Membership characterization for `IsBangBang`. -/
@[simp]
theorem isBangBang_iff {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}
    {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    IsBangBang U μ u ↔ ∀ᵐ x ∂μ, (u : X → EuclideanSpace ℝ (Fin m)) x ∈ Set.extremePoints ℝ U :=
  Iff.rfl

/-- The strict minimality radius $\hat r_{u^*} \in [0, \infty]$ of a feasible control
$u^* \in \mathcal U$. -/
@[expose] noncomputable def strictMinimalityRadius (J : feasibleSet U μ → ℝ)
    (uStar : feasibleSet U μ) : ℝ≥0∞ :=
  sSup ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
    {δ : ℝ≥0 | ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ (δ : ℝ) → J uStar < J u})

/-- Definitional unfolding of `strictMinimalityRadius`. -/
theorem strictMinimalityRadius_def (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) :
    strictMinimalityRadius J uStar =
      sSup ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
        {δ : ℝ≥0 | ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ (δ : ℝ) → J uStar < J u}) :=
  rfl

/-- $u^* \in \mathcal U$ is a strict local minimizer if $\hat r_{u^*} > 0$. -/
@[expose] def IsStrictLocalMinimizer (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) : Prop :=
  0 < strictMinimalityRadius J uStar

/-- $u^* \in \mathcal U$ is a strict global minimizer if $\hat r_{u^*} = +\infty$. -/
@[expose] def IsStrictGlobalMinimizer (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) : Prop :=
  strictMinimalityRadius J uStar = ⊤

/-- Characterization of `IsStrictLocalMinimizer` via existence of $\delta > 0$. -/
theorem isStrictLocalMinimizer_iff {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ} :
    IsStrictLocalMinimizer J uStar ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u := by
  unfold IsStrictLocalMinimizer strictMinimalityRadius
  rw [lt_sSup_iff]
  constructor
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, hpos⟩
    exact ⟨(δ : ℝ), NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hpos), hδ⟩
  · rintro ⟨δ, hδpos, hδ⟩
    refine ⟨ENNReal.ofNNReal ⟨δ, hδpos.le⟩, ⟨⟨δ, hδpos.le⟩, hδ, rfl⟩, ?_⟩
    exact ENNReal.coe_pos.mpr (NNReal.coe_pos.mpr hδpos)

/-- Characterization of `IsStrictGlobalMinimizer` as strict global optimality on $\mathcal U$. -/
theorem isStrictGlobalMinimizer_iff {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ} :
    IsStrictGlobalMinimizer J uStar ↔ ∀ u : feasibleSet U μ, u ≠ uStar → J uStar < J u := by
  unfold IsStrictGlobalMinimizer strictMinimalityRadius
  constructor
  · intro htop u hu
    have hlt : (‖u.1 - uStar.1‖₊ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    rw [← htop, lt_sSup_iff] at hlt
    obtain ⟨_, ⟨δ, hδ, rfl⟩, hltδ⟩ := hlt
    exact hδ u hu (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hltδ.le))
  · intro hglob
    refine eq_top_iff.mpr (le_sSup_iff.mpr fun b hb ↦ ?_)
    by_contra! hlt
    cases b with
    | top => exact lt_irrefl ⊤ hlt
    | coe r =>
      have hr : ((r + 1 : ℝ≥0) : ℝ≥0∞) ∈
          (fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
            {δ : ℝ≥0 | ∀ u : feasibleSet U μ, u ≠ uStar →
              ‖u.1 - uStar.1‖ ≤ (δ : ℝ) → J uStar < J u} :=
        ⟨r + 1, fun u hu _ ↦ hglob u hu, rfl⟩
      have hle := hb hr
      exact not_lt_of_ge hle (ENNReal.coe_lt_coe.mpr (lt_add_one r))

/-- Any strict global minimizer is a strict local minimizer. -/
theorem IsStrictGlobalMinimizer.isStrictLocalMinimizer {J : feasibleSet U μ → ℝ}
    {uStar : feasibleSet U μ} (h : IsStrictGlobalMinimizer J uStar) :
    IsStrictLocalMinimizer J uStar := by
  rw [IsStrictLocalMinimizer, h]
  exact bot_lt_top

/-- Any strict local minimizer is a local minimizer, with $\hat r_{u^*} \le \bar r_{u^*}$. -/
theorem strictMinimalityRadius_le_minimalityRadius (J : feasibleSet U μ → ℝ)
    (uStar : feasibleSet U μ) : strictMinimalityRadius J uStar ≤ minimalityRadius J uStar := by
  refine sSup_le ?_
  rintro _ ⟨δ, hδ, rfl⟩
  refine le_sSup ⟨δ, fun u hu ↦ ?_, rfl⟩
  rcases eq_or_ne u uStar with rfl | hne
  · exact le_rfl
  · exact (hδ u hne hu).le

/-- Any strict local minimizer is a local minimizer. -/
theorem IsStrictLocalMinimizer.isLocalMinimizer {J : feasibleSet U μ → ℝ}
    {uStar : feasibleSet U μ} (h : IsStrictLocalMinimizer J uStar) :
    IsLocalMinimizer J uStar :=
  h.trans_le (strictMinimalityRadius_le_minimalityRadius J uStar)

end MinimalityAndBangBang

section PerturbationsAndStability

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- The $L^\infty(X)^m$--$L^1(X)^m$ duality pairing
$\langle \xi, u \rangle := \int_X \langle \xi(x), u(x) \rangle_{\mathbb R^m}\,d\mu(x)$. -/
@[expose] noncomputable def dualityPairing {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) : ℝ :=
  ∫ x, ⟪(ξ : X → EuclideanSpace ℝ (Fin m)) x, (u : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ ∂μ

/-- Definitional unfolding of `dualityPairing`. -/
theorem dualityPairing_def {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing ξ u =
      ∫ x, ⟪(ξ : X → EuclideanSpace ℝ (Fin m)) x, (u : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ ∂μ :=
  rfl

/-- Hölder inequality for `dualityPairing`:
$|\langle \xi, u \rangle| \le \|\xi\|_{L^\infty} \|u\|_{L^1}$. -/
theorem abs_dualityPairing_le {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    |dualityPairing ξ u| ≤ ‖ξ‖ * ‖u‖ := by
  have hen := TauCeti.enorm_integral_inner_le (𝕜 := ℝ) (μ := μ)
    (u := (ξ : X → EuclideanSpace ℝ (Fin m))) (v := (u : X → EuclideanSpace ℝ (Fin m)))
    (p := ∞) (q := 1)
  rw [← Lp.eNorm_def, ← Lp.eNorm_def] at hen
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg ξ)] at hen
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
  rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg ξ) (norm_nonneg u))] at hreal
  simpa [dualityPairing_def, Real.eNorm_eq_ofReal_abs] using hreal

/-- Integrability of the pointwise inner product $\langle \xi(x), u(x) \rangle$ for
$\xi \in L^\infty(X)^m$ and $u \in L^1(X)^m$. -/
theorem integrable_inner_duality {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    Integrable (fun x ↦
      ⟪(ξ : X → EuclideanSpace ℝ (Fin m)) x, (u : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ) μ := by
  have hae : ∀ᵐ x ∂μ, ‖(ξ : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ ‖ξ‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (ξ : X → EuclideanSpace ℝ (Fin m)))] with x hx
    have h1 : ENNReal.ofReal ‖(ξ : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ ENNReal.ofReal ‖ξ‖ := by
      simp only [ofReal_norm, Lp.eNorm_def]
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable ξ)]
      exact hx
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg ξ)).mp h1
  have hbound : ∀ᵐ x ∂μ,
      ‖⟪(ξ : X → EuclideanSpace ℝ (Fin m)) x, (u : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ‖ ≤
        ‖ξ‖ * ‖(u : X → EuclideanSpace ℝ (Fin m)) x‖ := by
    filter_upwards [hae] with x hx
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine ((L1.integrable_coeFn u).norm.const_mul ‖ξ‖).mono' ?_ hbound
  exact (Lp.aestronglyMeasurable ξ).inner (Lp.aestronglyMeasurable u)

@[simp]
theorem dualityPairing_zero_left {μ : Measure X} (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing (0 : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) u = 0 := by
  rw [dualityPairing_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) ∞ μ] with x hx
  rw [hx]
  simp only [Pi.zero_apply, inner_zero_left]

@[simp]
theorem dualityPairing_zero_right {μ : Measure X} (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    dualityPairing ξ (0 : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) = 0 := by
  rw [dualityPairing_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 1 μ] with x hx
  rw [hx]
  simp only [Pi.zero_apply, inner_zero_right]

theorem dualityPairing_add_left {μ : Measure X}
    (ξ₁ ξ₂ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing (ξ₁ + ξ₂) u = dualityPairing ξ₁ u + dualityPairing ξ₂ u := by
  simp only [dualityPairing_def]
  rw [← integral_add (integrable_inner_duality ξ₁ u) (integrable_inner_duality ξ₂ u)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add ξ₁ ξ₂] with x hx
  rw [hx, Pi.add_apply, inner_add_left]

theorem dualityPairing_add_right {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u₁ u₂ : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing ξ (u₁ + u₂) = dualityPairing ξ u₁ + dualityPairing ξ u₂ := by
  simp only [dualityPairing_def]
  rw [← integral_add (integrable_inner_duality ξ u₁) (integrable_inner_duality ξ u₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
  rw [hx, Pi.add_apply, inner_add_right]

theorem dualityPairing_sub_left {μ : Measure X}
    (ξ₁ ξ₂ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing (ξ₁ - ξ₂) u = dualityPairing ξ₁ u - dualityPairing ξ₂ u := by
  simp only [dualityPairing_def]
  rw [← integral_sub (integrable_inner_duality ξ₁ u) (integrable_inner_duality ξ₂ u)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ξ₁ ξ₂] with x hx
  rw [hx, Pi.sub_apply, inner_sub_left]

theorem dualityPairing_sub_right {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u₁ u₂ : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing ξ (u₁ - u₂) = dualityPairing ξ u₁ - dualityPairing ξ u₂ := by
  simp only [dualityPairing_def]
  rw [← integral_sub (integrable_inner_duality ξ u₁) (integrable_inner_duality ξ u₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u₁ u₂] with x hx
  rw [hx, Pi.sub_apply, inner_sub_right]

theorem dualityPairing_smul_left {μ : Measure X} (c : ℝ)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing (c • ξ) u = c * dualityPairing ξ u := by
  simp only [dualityPairing_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c ξ] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_left]

theorem dualityPairing_smul_right {μ : Measure X} (c : ℝ)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing ξ (c • u) = c * dualityPairing ξ u := by
  simp only [dualityPairing_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c u] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_right]

/-- Each $\xi \in L^\infty(X)^m$ induces a continuous linear functional
$u \mapsto \langle \xi, u \rangle$ on $L^1(X)^m$. -/
@[expose] noncomputable def dualityFunctional {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :=
  LinearMap.mkContinuous
    { toFun := dualityPairing ξ
      map_add' := dualityPairing_add_right ξ
      map_smul' := fun c u ↦ by simp [dualityPairing_smul_right] }
    ‖ξ‖
    fun u ↦ abs_dualityPairing_le ξ u

@[simp]
theorem dualityFunctional_apply {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityFunctional ξ u = dualityPairing ξ u := rfl

variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- The linearly perturbed objective functional $\mathcal J(u) - \langle \xi, u \rangle$. -/
@[expose] noncomputable def perturbedObj (J : feasibleSet U μ → ℝ)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : feasibleSet U μ) : ℝ :=
  J u - dualityPairing ξ u

@[simp]
theorem perturbedObj_apply (J : feasibleSet U μ → ℝ)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : feasibleSet U μ) :
    perturbedObj J ξ u = J u - dualityPairing ξ u := rfl

/-- The localized solution mapping $\mathcal S_{u^*,\gamma}(\xi)$ of problem
$\mathcal P_{u^*,\gamma}(\xi)$. -/
@[expose] def localizedSolMap (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) (γ : ℝ)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :=
  {u | ∃ hu : u ∈ feasibleSet U μ, ‖u - uStar.1‖ ≤ γ ∧
    ∀ w : feasibleSet U μ, ‖w.1 - uStar.1‖ ≤ γ →
      perturbedObj J ξ ⟨u, hu⟩ ≤ perturbedObj J ξ w}

@[simp]
theorem mem_localizedSolMap_iff {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ} {γ : ℝ}
    {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ} {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    u ∈ localizedSolMap J uStar γ ξ ↔
      ∃ hu : u ∈ feasibleSet U μ, ‖u - uStar.1‖ ≤ γ ∧
        ∀ w : feasibleSet U μ, ‖w.1 - uStar.1‖ ≤ γ →
          perturbedObj J ξ ⟨u, hu⟩ ≤ perturbedObj J ξ w := Iff.rfl

/-- The local solution mapping $\mathcal S_{\mathrm{loc}}(\xi)$. -/
@[expose] def localSolMap (J : feasibleSet U μ → ℝ) (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :=
  {u | ∃ hu : u ∈ feasibleSet U μ, ∃ γ : ℝ, 0 < γ ∧ u ∈ localizedSolMap J ⟨u, hu⟩ γ ξ}

@[simp]
theorem mem_localSolMap_iff {J : feasibleSet U μ → ℝ}
    {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ} {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    u ∈ localSolMap J ξ ↔
      ∃ hu : u ∈ feasibleSet U μ, ∃ γ : ℝ, 0 < γ ∧ u ∈ localizedSolMap J ⟨u, hu⟩ γ ξ := Iff.rfl

/-- The global solution mapping $\mathcal S_{\mathrm{gbl}}(\xi)$. -/
@[expose] def globalSolMap (J : feasibleSet U μ → ℝ) (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :=
  {u | ∃ hu : u ∈ feasibleSet U μ, ∀ γ : ℝ, 0 < γ → u ∈ localizedSolMap J ⟨u, hu⟩ γ ξ}

@[simp]
theorem mem_globalSolMap_iff {J : feasibleSet U μ → ℝ}
    {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ} {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    u ∈ globalSolMap J ξ ↔
      ∃ hu : u ∈ feasibleSet U μ, ∀ γ : ℝ, 0 < γ → u ∈ localizedSolMap J ⟨u, hu⟩ γ ξ := Iff.rfl

/-- Characterization of `globalSolMap J ξ` as global minimizers of $\mathcal J - \xi$ on
$\mathcal U$. -/
theorem mem_globalSolMap_iff_forall {J : feasibleSet U μ → ℝ}
    {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ} {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    u ∈ globalSolMap J ξ ↔
      ∃ hu : u ∈ feasibleSet U μ, ∀ w : feasibleSet U μ,
        perturbedObj J ξ ⟨u, hu⟩ ≤ perturbedObj J ξ w := by
  rw [mem_globalSolMap_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun w ↦ ?_⟩, fun ⟨hu, h⟩ ↦ ⟨hu, fun γ hγ ↦ ⟨hu, ?_, fun w _ ↦ h w⟩⟩⟩
  · have hpos : 0 < ‖w.1 - u‖ + 1 := by positivity
    exact (h (‖w.1 - u‖ + 1) hpos).2.2 w (by linarith)
  · simp [hγ.le]

/-- Quantitative local stability condition at radius $\gamma > 0$ around $u^*$. -/
@[expose] def HasLocalStabilityProp (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ)
    (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ),
      ‖ξ‖ < δ → u ∈ localizedSolMap J uStar γ ξ → ‖u - uStar.1‖ < ε

/-- Problem $(\mathcal P)$ is locally stable at $u^*$ if `HasLocalStabilityProp J uStar γ` holds for
some $\gamma > 0$. -/
@[expose] def IsLocallyStableAt (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ HasLocalStabilityProp J uStar γ

/-- The local stability radius $\hat\gamma_{u^*} \in [0, \infty]$. -/
@[expose] noncomputable def stabilityRadius (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) :
    ℝ≥0∞ :=
  sSup ((fun γ : ℝ≥0 ↦ (γ : ℝ≥0∞)) ''
    {γ : ℝ≥0 | 0 < γ ∧ HasLocalStabilityProp J uStar γ})

/-- Problem $(\mathcal P)$ is globally stable at $u^*$. -/
@[expose] def IsGloballyStableAt (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ),
      ‖ξ‖ < δ → u ∈ globalSolMap J ξ → ‖u - uStar.1‖ < ε

end PerturbationsAndStability

section FirstOrderAndSubregularity

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- Convex segment interpolation inside `feasibleSet U μ` when `U` is convex. -/
theorem add_smul_mem_feasibleSet (hU : Convex ℝ U) {u : feasibleSet U μ}
    {v : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} (huv : u.1 + v ∈ feasibleSet U μ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    u.1 + t • v ∈ feasibleSet U μ := by
  have heq : u.1 + t • v = (1 - t) • u.1 + t • (u.1 + v) := by
    rw [sub_smul, one_smul, smul_add]
    abel
  rw [heq]
  exact convex_feasibleSet hU μ u.2 huv (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Gâteaux differentiability of $\mathcal J : \mathcal U \to \mathbb R$ at $u \in \mathcal U$ with
derivative $d\mathcal J(u) \in L^\infty(X)^m$ along feasible directions. -/
@[expose] def HasObjGateauxDerivAt (hU : Convex ℝ U) (J : feasibleSet U μ → ℝ)
    (u : feasibleSet U μ) (dJ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) : Prop :=
  ∀ (v : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (huv : u.1 + v ∈ feasibleSet U μ),
    Tendsto
      (fun t : ℝ ↦
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          (J ⟨u.1 + t • v, add_smul_mem_feasibleSet hU huv ht.1 ht.2⟩ - J u) / t
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (dualityPairing dJ v))

/-- Assumption 2 of the paper: $\mathcal J$ is Gâteaux differentiable on $\mathcal U$ and its
switching mapping $\mathcal Q(u) := d\mathcal J(u)$ is weakly-strongly sequentially continuous. -/
structure SwitchingAssumption (hU : Convex ℝ U) (J : feasibleSet U μ → ℝ)
    (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) : Prop where
  /-- $\mathcal J$ has Gâteaux derivative $\mathcal Q(u)$ at every $u \in \mathcal U$. -/
  hasGateauxDeriv : ∀ u : feasibleSet U μ, HasObjGateauxDerivAt hU J u (Q u)
  /-- $\mathcal Q$ maps weakly convergent sequences in $\mathcal U$ to norm-convergent sequences in
  $L^\infty(X)^m$. -/
  weakStrongContinuous :
    ∀ (u : ℕ → feasibleSet U μ) (u₀ : feasibleSet U μ),
      Tendsto (fun n ↦ toWeakSpace ℝ _ (u n).1) atTop (𝓝 (toWeakSpace ℝ _ u₀.1)) →
      Tendsto (fun n ↦ Q (u n)) atTop (𝓝 (Q u₀))

/-- The normal cone $N_{\mathcal U}(u^*) \subseteq L^\infty(X)^m$ at
$u^* \in L^1(X)^m$ (empty when $u^* \notin \mathcal U$). -/
@[expose] def normalConeFeasible (U : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure X)
    (uStar : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :=
  {ξ | uStar ∈ feasibleSet U μ ∧ ∀ u ∈ feasibleSet U μ, dualityPairing ξ (u - uStar) ≤ 0}

@[simp]
theorem mem_normalConeFeasible_iff {uStar : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ} :
    ξ ∈ normalConeFeasible U μ uStar ↔
      uStar ∈ feasibleSet U μ ∧ ∀ u ∈ feasibleSet U μ, dualityPairing ξ (u - uStar) ≤ 0 :=
  Iff.rfl

/-- The optimality mapping $\Phi(u) := \sigma_u + N_{\mathcal U}(u)$ for $u \in \mathcal U$. -/
@[expose] def optimalityMap (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (u : feasibleSet U μ) : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :=
  {ξ | ∃ η ∈ normalConeFeasible U μ u.1, ξ = Q u + η}

@[simp]
theorem mem_optimalityMap_iff {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    {u : feasibleSet U μ} {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ} :
    ξ ∈ optimalityMap Q u ↔ ∃ η ∈ normalConeFeasible U μ u.1, ξ = Q u + η :=
  Iff.rfl

/-- $u^* \in \mathcal U$ is a critical point if $0 \in \Phi(u^*)$. -/
@[expose] def IsCriticalPoint (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (uStar : feasibleSet U μ) : Prop :=
  (0 : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) ∈ optimalityMap Q uStar

/-- Critical-point isolation within radius $\delta > 0$ around $u^*$. -/
@[expose] def IsCriticalIsolatedWithin (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (uStar : feasibleSet U μ) (δ : ℝ) : Prop :=
  ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ δ → IsCriticalPoint Q u → u = uStar

/-- $u^* \in \mathcal U$ is a locally isolated critical point if
`IsCriticalIsolatedWithin Q uStar δ` holds for some $\delta > 0$. -/
@[expose] def IsLocallyIsolatedCriticalPoint
    (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (uStar : feasibleSet U μ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ IsCriticalIsolatedWithin Q uStar δ

/-- The critical radius $\check r_{u^*} \in [0, \infty]$. -/
@[expose] noncomputable def criticalRadius (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (uStar : feasibleSet U μ) : ℝ≥0∞ :=
  sSup ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
    {δ : ℝ≥0 | 0 < δ ∧ IsCriticalIsolatedWithin Q uStar δ})

/-- Strong metric subregularity condition for $\Phi$ at $u^*$ on the closed ball of radius
$\kappa > 0$. -/
@[expose] def IsStronglySubregularWith (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (uStar : feasibleSet U μ) (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : feasibleSet U μ) (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ),
      ‖u.1 - uStar.1‖ ≤ κ → ξ ∈ optimalityMap Q u → ‖ξ‖ < δ → ‖u.1 - uStar.1‖ < ε

/-- The optimality mapping $\Phi$ is strongly subregular at $u^*$ if $u^*$ is a critical point
and `IsStronglySubregularWith Q uStar κ` holds for some $\kappa > 0$. -/
@[expose] def IsStronglySubregular (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (uStar : feasibleSet U μ) : Prop :=
  IsCriticalPoint Q uStar ∧ ∃ κ : ℝ, 0 < κ ∧ IsStronglySubregularWith Q uStar κ

/-- The subregularity radius $\hat\kappa_{u^*} \in [0, \infty]$. -/
@[expose] noncomputable def subregularityRadius
    (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (uStar : feasibleSet U μ) : ℝ≥0∞ :=
  sSup ((fun κ : ℝ≥0 ↦ (κ : ℝ≥0∞)) ''
    {κ : ℝ≥0 | 0 < κ ∧ IsStronglySubregularWith Q uStar κ})

/-- The $L^p$-regularized objective functional
$\mathcal J(u) + \frac{\eta}{p} \int_X |u(x)|^p\,d\mu(x)$. -/
@[expose] noncomputable def pRegObjective (J : feasibleSet U μ → ℝ) (p η : ℝ)
    (u : feasibleSet U μ) : ℝ :=
  J u + (η / p) * ∫ x, ‖(u.1 : X → EuclideanSpace ℝ (Fin m)) x‖ ^ p ∂μ

@[simp]
theorem pRegObjective_apply (J : feasibleSet U μ → ℝ) (p η : ℝ) (u : feasibleSet U μ) :
    pRegObjective J p η u =
      J u + (η / p) * ∫ x, ‖(u.1 : X → EuclideanSpace ℝ (Fin m)) x‖ ^ p ∂μ := rfl

end FirstOrderAndSubregularity

end Papers.arxiv_2307_05418
