module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2309_07787.Defs

import Mathlib.Analysis.Convex.Deriv

/-!
# Tunable Oracle Convergence Bounds, Cost Properties, and Accuracy Master Problem

This module formalizes monotone linear inexactness convergence bounds, tunable oracle cost
properties, derivative inversion, and the accuracy-controlled master problem with piecewise
cutoff schedules and scaling invariances under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_07787.linearInexactImpact`,
  `Papers.arxiv_2309_07787.IsMonotoneLinearBound`: linear inexactness impact and monotone
  linear convergence bound structure, with objective equivalence and affine bound instances.
* `Papers.arxiv_2309_07787.oracleBudget`, `Papers.arxiv_2309_07787.IsTunableOracleCost`,
  `Papers.arxiv_2309_07787.invOracleDeriv`: total computational oracle budget, tunable oracle
  cost properties (including strict convexity and interior derivative negativity), and inverse
  oracle derivative.
* `Papers.arxiv_2309_07787.accuracyFeasibleSet`,
  `Papers.arxiv_2309_07787.IsOptimalAccuracySchedule`,
  `Papers.arxiv_2309_07787.piecewiseAccuracySchedule`: accuracy-controlled master problem,
  piecewise cutoff schedule, and positive scaling invariance.

## Source correspondence

* Section 3.1 (`TOM.tex`, lines 296–322): monotone linear inexactness bound, tunable oracle cost
  properties, objective
  equivalence, and affine convergence bound structure
  (`\label{illustration_example}`, `arXiv:2309.07787v1`).
* Section 3.2.1 (`TOM.tex`, lines 344–423): accuracy-controlled master problem, piecewise
  schedule, and
  positive scaling invariance.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. Linear Inexactness Impact and Monotone Convergence Bounds -/

section ConvergenceBounds

/-- Linear inexactness impact $\sum_{k=0}^{N-1} a_k \delta_k$ of an accuracy schedule $\delta$. -/
def linearInexactImpact {N : ℕ} (a δ : Fin N → ℝ) : ℝ :=
  ∑ k, a k * δ k

theorem linearInexactImpact_def {N : ℕ} (a : Fin N → ℝ) :
    linearInexactImpact a = fun δ ↦ ∑ k, a k * δ k := by
  rfl

@[simp, grind =]
theorem linearInexactImpact_apply {N : ℕ} (a δ : Fin N → ℝ) :
    linearInexactImpact a δ = ∑ k, a k * δ k := by
  rfl

theorem linearInexactImpact_zero_right {N : ℕ} (a : Fin N → ℝ) :
    linearInexactImpact a 0 = 0 := by
  simp

theorem linearInexactImpact_add_right {N : ℕ} (a δ₁ δ₂ : Fin N → ℝ) :
    linearInexactImpact a (δ₁ + δ₂) = linearInexactImpact a δ₁ + linearInexactImpact a δ₂ := by
  simp [mul_add, Finset.sum_add_distrib]

theorem linearInexactImpact_smul_left {N : ℕ} (c : ℝ) (a δ : Fin N → ℝ) :
    linearInexactImpact (c • a) δ = c * linearInexactImpact a δ := by
  simp [mul_assoc, Finset.mul_sum]

theorem linearInexactImpact_smul_right {N : ℕ} (c : ℝ) (a δ : Fin N → ℝ) :
    linearInexactImpact a (c • δ) = c * linearInexactImpact a δ := by
  simp [mul_left_comm, Finset.mul_sum]

theorem linearInexactImpact_const {N : ℕ} (a : Fin N → ℝ) (c : ℝ) :
    linearInexactImpact a (fun _ ↦ c) = (∑ k, a k) * c := by
  simp [Finset.sum_mul]

theorem linearInexactImpact_nonneg {N : ℕ} {a δ : Fin N → ℝ} (ha : CoordLt 0 a) (hδ : 0 ≤ δ) :
    0 ≤ linearInexactImpact a δ :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha.le k) (hδ k)

/-- Monotone linear inexactness convergence bound (Assumption A): strictly positive impact
weights $a \succ 0$ and a strictly increasing map $\tilde{\mathcal{E}} : \mathbb{R}_+ \to
\mathbb{R}_+$ such that $\mathcal{E}(\delta) = \tilde{\mathcal{E}}(\sum_k a_k \delta_k)$ for all
$\delta \ge 0$. -/
def IsMonotoneLinearBound {N : ℕ} (E : (Fin N → ℝ) → ℝ) (a : Fin N → ℝ)
    (Etilde : ℝ → ℝ) : Prop :=
  CoordLt 0 a ∧ StrictMonoOn Etilde (Set.Ici 0) ∧
    Set.MapsTo Etilde (Set.Ici 0) (Set.Ici 0) ∧
    ∀ δ : Fin N → ℝ, 0 ≤ δ → E δ = Etilde (linearInexactImpact a δ)

theorem isMonotoneLinearBound_def {N : ℕ} (E : (Fin N → ℝ) → ℝ) (a : Fin N → ℝ)
    (Etilde : ℝ → ℝ) :
    IsMonotoneLinearBound E a Etilde =
      (CoordLt 0 a ∧ StrictMonoOn Etilde (Set.Ici 0) ∧
        Set.MapsTo Etilde (Set.Ici 0) (Set.Ici 0) ∧
        ∀ δ : Fin N → ℝ, 0 ≤ δ → E δ = Etilde (linearInexactImpact a δ)) := by
  rfl

@[simp, grind =]
theorem isMonotoneLinearBound_iff {N : ℕ} {E : (Fin N → ℝ) → ℝ} {a : Fin N → ℝ}
    {Etilde : ℝ → ℝ} :
    IsMonotoneLinearBound E a Etilde ↔
      CoordLt 0 a ∧ StrictMonoOn Etilde (Set.Ici 0) ∧
        Set.MapsTo Etilde (Set.Ici 0) (Set.Ici 0) ∧
        ∀ δ : Fin N → ℝ, 0 ≤ δ → E δ = Etilde (linearInexactImpact a δ) := by
  rfl

/-- Under `IsMonotoneLinearBound`, minimizing the convergence bound $\mathcal{E}(\delta)$ over any
subset $S \subseteq \mathbb{R}_+^N$ at $\delta^* \ge 0$ is equivalent to minimizing the linear
impact $\sum_k a_k \delta_k$ over $S$. -/
theorem isMinOn_convergence_iff_linearInexactImpact {N : ℕ} {E : (Fin N → ℝ) → ℝ}
    {a : Fin N → ℝ} {Etilde : ℝ → ℝ} (hA : IsMonotoneLinearBound E a Etilde)
    {S : Set (Fin N → ℝ)} (hS : S ⊆ {δ | 0 ≤ δ}) {δStar : Fin N → ℝ} (hδStar : 0 ≤ δStar) :
    IsMinOn E S δStar ↔ IsMinOn (linearInexactImpact a) S δStar := by
  rcases hA with ⟨ha, hmono, _, hE⟩
  have hStar_nonneg : linearInexactImpact a δStar ∈ Set.Ici (0 : ℝ) :=
    linearInexactImpact_nonneg ha hδStar
  simp only [isMinOn_iff]
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · have hδ₀ : 0 ≤ δ := hS hδ
    have hδ_nonneg : linearInexactImpact a δ ∈ Set.Ici (0 : ℝ) :=
      linearInexactImpact_nonneg ha hδ₀
    have hle := h δ hδ
    rw [hE δStar hδStar, hE δ hδ₀] at hle
    exact (hmono.le_iff_le hStar_nonneg hδ_nonneg).mp hle
  · have hδ₀ : 0 ≤ δ := hS hδ
    have hδ_nonneg : linearInexactImpact a δ ∈ Set.Ici (0 : ℝ) :=
      linearInexactImpact_nonneg ha hδ₀
    rw [hE δStar hδStar, hE δ hδ₀]
    exact (hmono.le_iff_le hStar_nonneg hδ_nonneg).mpr (h δ hδ)

/-- Affine convergence bounds $\mathcal{E}(\delta) = C_1 + C_2 \sum_k a_k \delta_k$ with
$C_1 \ge 0$, $C_2 > 0$, and $a \succ 0$ satisfy `IsMonotoneLinearBound`. -/
theorem isMonotoneLinearBound_affine {N : ℕ} {a : Fin N → ℝ} {C₁ C₂ : ℝ}
    (ha : CoordLt 0 a) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) :
    IsMonotoneLinearBound (fun δ ↦ C₁ + C₂ * linearInexactImpact a δ) a
      (fun s ↦ C₁ + C₂ * s) := by
  refine ⟨ha, fun x _ y _ hxy ↦ ?_, fun s hs ↦ ?_, fun _ _ ↦ rfl⟩
  · linarith [mul_lt_mul_of_pos_left hxy hC₂]
  · exact add_nonneg hC₁ (mul_nonneg hC₂.le hs)

end ConvergenceBounds

/-! ### 2. Tunable Oracle Cost Properties and Accuracy-Controlled Master Problem -/

section AccuracyMaster

/-- Total computational oracle budget $\mathcal{B}(\delta) = \sum_{k=0}^{N-1} b_k h(\delta_k)$. -/
def oracleBudget {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δ : Fin N → ℝ) : ℝ :=
  ∑ k, b k * h (δ k)

theorem oracleBudget_def {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) :
    oracleBudget b h = fun δ ↦ ∑ k, b k * h (δ k) := by
  rfl

@[simp, grind =]
theorem oracleBudget_apply {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δ : Fin N → ℝ) :
    oracleBudget b h δ = ∑ k, b k * h (δ k) := by
  rfl

/-- Evaluating `oracleBudget` at a constant schedule `fun _ ↦ c` factors out `h c`. -/
theorem oracleBudget_const {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (c : ℝ) :
    oracleBudget b h (fun _ ↦ c) = (∑ k, b k) * h c := by
  simp [Finset.sum_mul]

theorem oracleBudget_smul_left {N : ℕ} (Kb : ℝ) (b : Fin N → ℝ) (h : ℝ → ℝ) (δ : Fin N → ℝ) :
    oracleBudget (Kb • b) h δ = Kb * oracleBudget b h δ := by
  simp [mul_assoc, Finset.mul_sum]

/-- Tunable oracle cost properties on a domain $\Xi \subseteq \mathbb{R}$ (Assumption B):
strictly positive cost distortions $b \succ 0$, and a nonnegative, continuous, strictly
decreasing cost function $h : \Xi \to \mathbb{R}_+$ differentiable on $\mathrm{int}(\Xi)$ with
nonpositive, strictly increasing derivative $h'$. -/
def IsTunableOracleCost {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (Ξ : Set ℝ) : Prop :=
  CoordLt 0 b ∧ Set.MapsTo h Ξ (Set.Ici 0) ∧ ContinuousOn h Ξ ∧ StrictAntiOn h Ξ ∧
    (∀ x ∈ interior Ξ, DifferentiableAt ℝ h x) ∧
    Set.MapsTo (deriv h) (interior Ξ) (Set.Iic 0) ∧
    StrictMonoOn (deriv h) (interior Ξ)

theorem isTunableOracleCost_def {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (Ξ : Set ℝ) :
    IsTunableOracleCost b h Ξ =
      (CoordLt 0 b ∧ Set.MapsTo h Ξ (Set.Ici 0) ∧ ContinuousOn h Ξ ∧ StrictAntiOn h Ξ ∧
        (∀ x ∈ interior Ξ, DifferentiableAt ℝ h x) ∧
        Set.MapsTo (deriv h) (interior Ξ) (Set.Iic 0) ∧
        StrictMonoOn (deriv h) (interior Ξ)) := by
  rfl

@[simp, grind =]
theorem isTunableOracleCost_iff {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {Ξ : Set ℝ} :
    IsTunableOracleCost b h Ξ ↔
      CoordLt 0 b ∧ Set.MapsTo h Ξ (Set.Ici 0) ∧ ContinuousOn h Ξ ∧ StrictAntiOn h Ξ ∧
        (∀ x ∈ interior Ξ, DifferentiableAt ℝ h x) ∧
        Set.MapsTo (deriv h) (interior Ξ) (Set.Iic 0) ∧
        StrictMonoOn (deriv h) (interior Ξ) := by
  rfl

/-- Constructor for `IsTunableOracleCost` on $[l, u]$ from `DifferentiableOn ℝ h (Set.Icc l u)`. -/
theorem isTunableOracleCost_of_differentiableOn {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {l u : ℝ}
    (hb : CoordLt 0 b) (hmaps : Set.MapsTo h (Set.Icc l u) (Set.Ici 0))
    (hdiff : DifferentiableOn ℝ h (Set.Icc l u)) (hanti : StrictAntiOn h (Set.Icc l u))
    (hd_maps : Set.MapsTo (deriv h) (Set.Ioo l u) (Set.Iic 0))
    (hd_mono : StrictMonoOn (deriv h) (Set.Ioo l u)) :
    IsTunableOracleCost b h (Set.Icc l u) := by
  refine ⟨hb, hmaps, hdiff.continuousOn, hanti, ?_, ?_, ?_⟩
  · rw [interior_Icc]
    intro x hx
    exact (hdiff x ⟨hx.1.le, hx.2.le⟩).differentiableAt (Icc_mem_nhds hx.1 hx.2)
  · rwa [interior_Icc]
  · rwa [interior_Icc]

/-- Under `IsTunableOracleCost`, the cost function $h$ is injective on $\Xi$. -/
theorem IsTunableOracleCost.injOn_cost {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {Ξ : Set ℝ}
    (hB : IsTunableOracleCost b h Ξ) : Set.InjOn h Ξ :=
  (isTunableOracleCost_iff.mp hB).2.2.2.1.injOn

/-- On $[l, u]$, `IsTunableOracleCost` implies that $h'(x) < 0$ strictly on $(l, u)$. -/
theorem IsTunableOracleCost.deriv_neg_on_Ioo {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ}
    {l u : ℝ} (hB : IsTunableOracleCost b h (Set.Icc l u)) {x : ℝ}
    (hx : x ∈ Set.Ioo l u) : deriv h x < 0 := by
  have hint : interior (Set.Icc l u) = Set.Ioo l u := interior_Icc
  rcases isTunableOracleCost_iff.mp hB with ⟨_, _, _, _, _, hmaps, hmono⟩
  rw [hint] at hmaps hmono
  have hmid : (x + u) / 2 ∈ Set.Ioo l u := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hlt : x < (x + u) / 2 := by linarith [hx.2]
  exact lt_of_lt_of_le (hmono hx hmid hlt) (hmaps hmid)

/-- On $[l, u]$, `IsTunableOracleCost` implies that $h'$ is injective on $(l, u)$. -/
theorem IsTunableOracleCost.injOn_deriv_Ioo {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ}
    {l u : ℝ} (hB : IsTunableOracleCost b h (Set.Icc l u)) :
    Set.InjOn (deriv h) (Set.Ioo l u) := by
  have hmono := (isTunableOracleCost_iff.mp hB).2.2.2.2.2.2
  rw [interior_Icc] at hmono
  exact hmono.injOn

/-- On $[l, u]$, `IsTunableOracleCost` implies that $h$ is strictly convex on $[l, u]$. -/
theorem IsTunableOracleCost.strictConvexOn_Icc {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ}
    {l u : ℝ} (hB : IsTunableOracleCost b h (Set.Icc l u)) :
    StrictConvexOn ℝ (Set.Icc l u) h := by
  rcases isTunableOracleCost_iff.mp hB with ⟨_, _, hcont, _, _, _, hmono⟩
  exact hmono.strictConvexOn_of_deriv (convex_Icc l u) hcont

/-- On $[l, u]$, `IsTunableOracleCost` implies that $h$ is convex on $[l, u]$. -/
theorem IsTunableOracleCost.convexOn_Icc {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ}
    {l u : ℝ} (hB : IsTunableOracleCost b h (Set.Icc l u)) :
    ConvexOn ℝ (Set.Icc l u) h :=
  hB.strictConvexOn_Icc.convexOn

/-- Inverse $(h')^{-1}$ of the derivative of the oracle cost function on $\mathrm{int}(\Xi)$,
constructed via `Function.invFunOn`. -/
noncomputable def invOracleDeriv (h : ℝ → ℝ) (Ξ : Set ℝ) : ℝ → ℝ :=
  Function.invFunOn (deriv h) (interior Ξ)

theorem invOracleDeriv_def (h : ℝ → ℝ) (Ξ : Set ℝ) :
    invOracleDeriv h Ξ = Function.invFunOn (deriv h) (interior Ξ) := by
  rfl

@[simp, grind =]
theorem invOracleDeriv_apply (h : ℝ → ℝ) (Ξ : Set ℝ) (y : ℝ) :
    invOracleDeriv h Ξ y = Function.invFunOn (deriv h) (interior Ξ) y := by
  rfl

/-- Left-inverse identity $(h')^{-1}(h'(x)) = x$ on $\mathrm{int}(\Xi)$ when $h'$ is strictly
increasing on $\mathrm{int}(\Xi)$. -/
theorem invOracleDeriv_deriv_eq {h : ℝ → ℝ} {Ξ : Set ℝ}
    (hmono : StrictMonoOn (deriv h) (interior Ξ)) {x : ℝ} (hx : x ∈ interior Ξ) :
    invOracleDeriv h Ξ (deriv h x) = x :=
  hmono.injOn.leftInvOn_invFunOn hx

/-- Right-inverse identity $h'((h')^{-1}(y)) = y$ for every $y \in h'(\mathrm{int}(\Xi))$. -/
theorem deriv_invOracleDeriv_eq {h : ℝ → ℝ} {Ξ : Set ℝ} {y : ℝ}
    (hy : y ∈ deriv h '' interior Ξ) :
    deriv h (invOracleDeriv h Ξ y) = y :=
  Function.invFunOn_eq hy

/-- Membership $(h')^{-1}(y) \in \mathrm{int}(\Xi)$ for every $y \in h'(\mathrm{int}(\Xi))$. -/
theorem invOracleDeriv_mem_interior {h : ℝ → ℝ} {Ξ : Set ℝ} {y : ℝ}
    (hy : y ∈ deriv h '' interior Ξ) :
    invOracleDeriv h Ξ y ∈ interior Ξ :=
  Function.invFunOn_mem hy

/-- Feasible set for the accuracy-controlled master problem: schedules
$\delta \in [m \bar{\delta}, M \bar{\delta}]^N$ matching the reference oracle budget
$\mathcal{B}(\delta) = \mathcal{B}(\bar{\delta})$. -/
def accuracyFeasibleSet {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ) :
    Set (Fin N → ℝ) :=
  {δ | (∀ k, δ k ∈ Set.Icc (m * δBar) (M * δBar)) ∧
    oracleBudget b h δ = oracleBudget b h (fun _ ↦ δBar)}

theorem accuracyFeasibleSet_def {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ) :
    accuracyFeasibleSet b h δBar m M =
      {δ | (∀ k, δ k ∈ Set.Icc (m * δBar) (M * δBar)) ∧
        oracleBudget b h δ = oracleBudget b h (fun _ ↦ δBar)} := by
  rfl

@[simp, grind =]
theorem mem_accuracyFeasibleSet_iff {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    {δ : Fin N → ℝ} :
    δ ∈ accuracyFeasibleSet b h δBar m M ↔
      (∀ k, δ k ∈ Set.Icc (m * δBar) (M * δBar)) ∧
        oracleBudget b h δ = oracleBudget b h (fun _ ↦ δBar) := by
  rfl

/-- The constant reference schedule `fun _ ↦ δBar` is feasible whenever `0 ≤ δBar` and
`m ≤ 1 ≤ M`. -/
theorem const_mem_accuracyFeasibleSet {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) {δBar m M : ℝ}
    (hδ : 0 ≤ δBar) (hm : m ≤ 1) (hM : 1 ≤ M) :
    (fun _ ↦ δBar) ∈ accuracyFeasibleSet b h δBar m M := by
  rw [mem_accuracyFeasibleSet_iff]
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, rfl⟩
  · nlinarith
  · nlinarith

/-- Global optimality of an inexactness schedule $\delta^*$ for the accuracy-controlled master
problem minimizing $\sum_k a_k \delta_k$ over `accuracyFeasibleSet b h δBar m M`. -/
def IsOptimalAccuracySchedule {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ)
    (δStar : Fin N → ℝ) : Prop :=
  IsMinOn (linearInexactImpact a) (accuracyFeasibleSet b h δBar m M) δStar

theorem isOptimalAccuracySchedule_def {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ)
    (δStar : Fin N → ℝ) :
    IsOptimalAccuracySchedule a b h δBar m M δStar =
      IsMinOn (linearInexactImpact a) (accuracyFeasibleSet b h δBar m M) δStar := by
  rfl

@[simp, grind =]
theorem isOptimalAccuracySchedule_iff {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    {δStar : Fin N → ℝ} :
    IsOptimalAccuracySchedule a b h δBar m M δStar ↔
      IsMinOn (linearInexactImpact a) (accuracyFeasibleSet b h δBar m M) δStar := by
  rfl

/-- Piecewise KKT accuracy schedule assigning $M \bar{\delta}$ on $\oplus$,
$(h')^{-1}(a_k \lambda^* / b_k)$ on $\mathcal{T}$, and $m \bar{\delta}$ on $\ominus$. -/
noncomputable def piecewiseAccuracySchedule {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ)
    (δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamStar : ℝ) (k : Fin N) : ℝ :=
  if (ρ k : ℕ) < Nplus then M * δBar
  else if (ρ k : ℕ) + Nminus < N then
    invOracleDeriv h (Set.Icc (m * δBar) (M * δBar)) (a k * lamStar / b k)
  else m * δBar

theorem piecewiseAccuracySchedule_def {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ)
    (δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamStar : ℝ) :
    piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar = fun k ↦
      if (ρ k : ℕ) < Nplus then M * δBar
      else if (ρ k : ℕ) + Nminus < N then
        invOracleDeriv h (Set.Icc (m * δBar) (M * δBar)) (a k * lamStar / b k)
      else m * δBar := by
  rfl

theorem piecewiseAccuracySchedule_apply {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ)
    (δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamStar : ℝ) (k : Fin N) :
    piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar k =
      if (ρ k : ℕ) < Nplus then M * δBar
      else if (ρ k : ℕ) + Nminus < N then
        invOracleDeriv h (Set.Icc (m * δBar) (M * δBar)) (a k * lamStar / b k)
      else m * δBar := by
  rfl

@[simp]
theorem piecewiseAccuracySchedule_of_mem_upperCutoffSet {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ)
    (δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamStar : ℝ) {k : Fin N}
    (hk : k ∈ upperCutoffSet ρ Nplus) :
    piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar k = M * δBar := by
  rw [mem_upperCutoffSet_iff] at hk
  simp [piecewiseAccuracySchedule, hk]

@[simp]
theorem piecewiseAccuracySchedule_of_mem_transientSet {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ)
    (δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamStar : ℝ) {k : Fin N}
    (hk : k ∈ transientSet ρ Nplus Nminus) :
    piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar k =
      invOracleDeriv h (Set.Icc (m * δBar) (M * δBar)) (a k * lamStar / b k) := by
  rw [mem_transientSet_iff] at hk
  have hnot : ¬ (ρ k : ℕ) < Nplus := not_lt.mpr hk.1
  simp [piecewiseAccuracySchedule, hnot, hk.2]

@[simp]
theorem piecewiseAccuracySchedule_of_mem_lowerCutoffSet {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ)
    (δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) {Nplus Nminus : ℕ} (hN : Nplus + Nminus ≤ N)
    (lamStar : ℝ) {k : Fin N} (hk : k ∈ lowerCutoffSet ρ Nminus) :
    piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar k = m * δBar := by
  rw [mem_lowerCutoffSet_iff] at hk
  have hnot₁ : ¬ (ρ k : ℕ) < Nplus := by omega
  have hnot₂ : ¬ (ρ k : ℕ) + Nminus < N := not_lt.mpr hk
  simp [piecewiseAccuracySchedule, hnot₁, hnot₂]

/-- Scaling the cost distortion vector $b$ by a positive constant $K_b > 0$ leaves the
accuracy-controlled feasible set unchanged. -/
theorem accuracyFeasibleSet_smul {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ)
    {Kb : ℝ} (hKb : 0 < Kb) :
    accuracyFeasibleSet (Kb • b) h δBar m M = accuracyFeasibleSet b h δBar m M := by
  ext δ
  simp only [mem_accuracyFeasibleSet_iff, oracleBudget_smul_left, mul_eq_mul_left_iff,
    hKb.ne', or_false]

/-- Scaling $a$ by $K_a > 0$ and $b$ by $K_b > 0$ preserves optimal schedules of the
accuracy-controlled master problem. -/
theorem isOptimalAccuracySchedule_smul_iff {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ)
    (δBar m M : ℝ) {Ka Kb : ℝ} (hKa : 0 < Ka) (hKb : 0 < Kb) (δStar : Fin N → ℝ) :
    IsOptimalAccuracySchedule (Ka • a) (Kb • b) h δBar m M δStar ↔
      IsOptimalAccuracySchedule a b h δBar m M δStar := by
  simp only [isOptimalAccuracySchedule_iff, accuracyFeasibleSet_smul b h δBar m M hKb,
    isMinOn_iff, linearInexactImpact_smul_left]
  refine ⟨fun hmin δ hδ ↦ le_of_mul_le_mul_left (hmin δ hδ) hKa,
    fun hmin δ hδ ↦ mul_le_mul_of_nonneg_left (hmin δ hδ) hKa.le⟩

end AccuracyMaster

end Papers.arxiv_2309_07787
