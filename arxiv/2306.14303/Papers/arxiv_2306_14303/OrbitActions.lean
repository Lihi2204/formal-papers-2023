module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Espínola, Maria Japón, Daniel Souza,
   "Orbital Lipschitzian mappings and semigroup actions on metric spaces", arXiv:2306.14303,
   https://arxiv.org/abs/2306.14303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.OrbitLipschitz

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Orbit and Strong-Orbit Lipschitzian Semigroup Actions

This module formalizes Section 3 (together with the metric-action preliminaries of Section 2) of
Rafael Espínola, Maria Japón, and Daniel Souza, *"Orbital Lipschitzian mappings and semigroup
actions on metric spaces"* (`arXiv:2306.14303v1`).

## Main declarations

- `Papers.«arxiv-2306.14303».orbitNonexpansive_isOrbitUniformlyLipschitz_one`: every
  orbit-nonexpansive self-map is orbit uniformly `1`-Lipschitzian.
- `Papers.«arxiv-2306.14303».uniformlyLipschitz_isOrbitUniformlyLipschitz`,
  `Papers.«arxiv-2306.14303».lipschitzAction_isOrbitLipschitzAction`,
  `Papers.«arxiv-2306.14303».strongOrbitLipschitzAction_isOrbitLipschitzAction`: hierarchy among
  uniform, Lipschitz-action, strong-orbit Lipschitz, and orbit Lipschitz conditions.
- `Papers.«arxiv-2306.14303».orbitUniformlyLipschitz_isStrongOrbitLipschitzAction`,
  `Papers.«arxiv-2306.14303».uniformlyLipschitz_isStrongOrbitLipschitzAction`: equivalence of orbit
  uniformly `k`-Lipschitzian self-maps with strong-orbit `k`-Lipschitzian `Multiplicative ℕ+`
  actions (`\ref{lemaencompass}`).
- `Papers.«arxiv-2306.14303».orbitLipschitzAction_isStrongOrbitLipschitzAction_of_mul_subset` and
  specializations to commutative semigroups, groups, left/right quasi-commutative semigroups,
  normal subsemigroups of groups, and `\mathcal{H}`-commutative semigroups (`\ref{lemaencompass2}`).
- `Papers.«arxiv-2306.14303».rationalIrrationalSignMap`,
  `Papers.«arxiv-2306.14303».not_continuous_rationalIrrationalSignMap`,
  `Papers.«arxiv-2306.14303».isOrbitUniformlyLipschitz_rationalIrrationalSignMap`,
  `Papers.«arxiv-2306.14303».isOrbitUniformlyLipschitz_rationalIrrationalSignMap_rat`: the
  discontinuous rational/irrational sign-flipping map on `[-1, 1]` that is orbit uniformly
  `(3 * a)`-Lipschitzian (`\ref{e3}`).

## Source correspondence

- `main.tex`, Section 2 (L259--264) & Section 3 (L326--520):
  - Semigroup action orbits `o(x) = {x} \cup {s x : s \in S} = {s x : s \in S^1}` (L338--341):
    `Metric.actionOrbit`, `Metric.withOneAct`, `Metric.actionOrbit_eq_range_withOneAct`.
  - Definitions `\ref{FamUniLips}` (L345), `\ref{uo}` (L376), `\ref{wrt}` (L400),
    `\ref{general}` (L449): `Metric.IsLipschitzAction`, `Metric.IsOrbitNonexpansive`,
    `Metric.IsOrbitUniformlyLipschitz`, `Metric.IsOrbitLipschitzAction`,
    `Metric.IsStrongOrbitLipschitzAction`.
  - Remark L383: `Papers.«arxiv-2306.14303».orbitNonexpansive_isOrbitUniformlyLipschitz_one`.
  - Example `\ref{e3}` (L386--396): `Papers.«arxiv-2306.14303».rationalIrrationalSignMap`,
    `Papers.«arxiv-2306.14303».not_continuous_rationalIrrationalSignMap`,
    `Papers.«arxiv-2306.14303».isOrbitUniformlyLipschitz_rationalIrrationalSignMap`,
    `Papers.«arxiv-2306.14303».isOrbitUniformlyLipschitz_rationalIrrationalSignMap_rat`.
  - Lemma L409--416: `Papers.«arxiv-2306.14303».uniformlyLipschitz_isOrbitUniformlyLipschitz`,
    `Papers.«arxiv-2306.14303».lipschitzAction_isOrbitLipschitzAction`.
  - Remark L457: `Papers.«arxiv-2306.14303».strongOrbitLipschitzAction_isOrbitLipschitzAction`.
  - Lemma `\ref{lemaencompass}` (L459--474):
    `Papers.«arxiv-2306.14303».orbitUniformlyLipschitz_isStrongOrbitLipschitzAction`,
    `Papers.«arxiv-2306.14303».uniformlyLipschitz_isStrongOrbitLipschitzAction`.
  - Lemma `\ref{lemaencompass2}` (L478--498) & Remark L510--513:
    `Papers.«arxiv-2306.14303».orbitLipschitzAction_isStrongOrbitLipschitzAction_of_mul_subset` and
    its algebraic specializations.
  - Remark L517--519:
    `Papers.«arxiv-2306.14303».not_isCommonFixedPt_of_forall_not_isBounded_actionOrbit`,
    `Papers.«arxiv-2306.14303».isOrbitLipschitzAction_of_forall_not_isBounded_actionOrbit`,
    `Papers.«arxiv-2306.14303».isStrongOrbitLipschitzAction_of_forall_not_isBounded_actionOrbit`.
-/

@[expose] public section

namespace Papers.arxiv_2306_14303

open Filter Set Metric
open scoped ENNReal Topology

/-! ### Semigroup Action Orbits and Single-Mapping Actions -/

section SemigroupOrbits

/-- The orbit `Metric.actionOrbit S x` coincides with the range of the adjoined-identity action
`Metric.withOneAct · x` over `WithOne S`. -/
theorem actionOrbit_eq_withOneAct_range (S : Type*) {X : Type*} [Semigroup S]
    [SemigroupAction S X] (x : X) :
    actionOrbit S x = Set.range (fun s : WithOne S ↦ withOneAct s x) :=
  actionOrbit_eq_range_withOneAct S x

/-- A point `x : X` is a common fixed point of `(S, X)` if and only if its semigroup orbit
`Metric.actionOrbit S x` is the singleton `{x}`. -/
theorem isCommonFixedPt_iff_orbit_singleton {S X : Type*} [Semigroup S] [SemigroupAction S X]
    {x : X} : IsCommonFixedPt S x ↔ actionOrbit S x = {x} :=
  isCommonFixedPt_iff_actionOrbit_eq_singleton

/-- The forward iteration orbit `Metric.iterOrbit T x` of a self-map `T : X → X` agrees with
its `Metric.actionOrbit` under the canonical `Multiplicative ℕ+` action `Metric.pnatAction T`. -/
theorem iterOrbit_eq_pnatAction_orbit {X : Type*} (T : X → X) (x : X) :
    iterOrbit T x = @actionOrbit (Multiplicative ℕ+) X _ (pnatAction T) x :=
  iterOrbit_eq_actionOrbit T x

/-- A self-map `T : X → X` is uniformly `k`-Lipschitzian if and only if `Metric.pnatAction T` is
a `k`-Lipschitzian semigroup action. -/
theorem isUniformlyLipschitz_iff_pnatAction {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (k : ℝ) :
    IsUniformlyLipschitz T k ↔ @IsLipschitzAction (Multiplicative ℕ+) X _ _ (pnatAction T) k :=
  (isLipschitzAction_pnatAction_iff T k).symm

/-- A self-map `T : X → X` is orbit uniformly `k`-Lipschitzian if and only if
`Metric.pnatAction T` is an orbit `k`-Lipschitzian semigroup action. -/
theorem isOrbitUniformlyLipschitz_iff_pnatAction {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (k : ℝ) :
    IsOrbitUniformlyLipschitz T k ↔
      @IsOrbitLipschitzAction (Multiplicative ℕ+) X _ _ (pnatAction T) k :=
  (isOrbitLipschitzAction_pnatAction_iff T k).symm

end SemigroupOrbits

/-! ### Hierarchy of Orbit Lipschitzian Conditions -/

section OrbitLipschitzHierarchy

/-- Every orbit-nonexpansive mapping `T : X → X` is orbit uniformly `1`-Lipschitzian. -/
theorem orbitNonexpansive_isOrbitUniformlyLipschitz_one {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (h : IsOrbitNonexpansive T) : IsOrbitUniformlyLipschitz T 1 :=
  h.isOrbitUniformlyLipschitz_one

/-- Every uniformly `k`-Lipschitzian mapping `T : X → X` is orbit uniformly `k`-Lipschitzian. -/
theorem uniformlyLipschitz_isOrbitUniformlyLipschitz {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {k : ℝ} (h : IsUniformlyLipschitz T k) : IsOrbitUniformlyLipschitz T k :=
  h.isOrbitUniformlyLipschitz

/-- Every `k`-Lipschitzian semigroup action `(S, X)` is orbit `k`-Lipschitzian. -/
theorem lipschitzAction_isOrbitLipschitzAction {S X : Type*} [Semigroup S]
    [PseudoMetricSpace X] [SemigroupAction S X] {k : ℝ} (h : IsLipschitzAction S X k) :
    IsOrbitLipschitzAction S X k :=
  h.isOrbitLipschitzAction

/-- Every strong-orbit `k`-Lipschitzian semigroup action `(S, X)` is orbit `k`-Lipschitzian. -/
theorem strongOrbitLipschitzAction_isOrbitLipschitzAction {S X : Type*} [Semigroup S]
    [PseudoMetricSpace X] [SemigroupAction S X] {k : ℝ}
    (h : IsStrongOrbitLipschitzAction S X k) : IsOrbitLipschitzAction S X k :=
  h.isOrbitLipschitzAction

end OrbitLipschitzHierarchy

/-! ### Encompassing Criteria for Strong-Orbit Lipschitzian Actions -/

section EncompassingLemmas

/-- If `T : X → X` is orbit uniformly `k`-Lipschitzian, then its iteration semigroup action
`Metric.pnatAction T` is strong-orbit `k`-Lipschitzian. -/
theorem orbitUniformlyLipschitz_isStrongOrbitLipschitzAction {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {k : ℝ} (h : IsOrbitUniformlyLipschitz T k) :
    @IsStrongOrbitLipschitzAction (Multiplicative ℕ+) X _ _ (pnatAction T) k :=
  h.isStrongOrbitLipschitzAction_pnatAction

/-- If `T : X → X` is uniformly `k`-Lipschitzian, then its iteration semigroup action
`Metric.pnatAction T` is strong-orbit `k`-Lipschitzian. -/
theorem uniformlyLipschitz_isStrongOrbitLipschitzAction {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {k : ℝ} (h : IsUniformlyLipschitz T k) :
    @IsStrongOrbitLipschitzAction (Multiplicative ℕ+) X _ _ (pnatAction T) k :=
  h.isOrbitUniformlyLipschitz.isStrongOrbitLipschitzAction_pnatAction

/-- If a semigroup `S` satisfies `S * s ⊆ s * S` for every `s : S` (encoded as
`∀ s p : S, ∃ q : S, p * s = s * q`), then every orbit `k`-Lipschitzian action of `S` is
strong-orbit `k`-Lipschitzian. -/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_mul_subset {S X : Type*}
    [Semigroup S] [PseudoMetricSpace X] [SemigroupAction S X]
    (hmul : ∀ s p : S, ∃ q : S, p * s = s * q) {k : ℝ} (h : IsOrbitLipschitzAction S X k) :
    IsStrongOrbitLipschitzAction S X k :=
  h.isStrongOrbitLipschitzAction_of_mul_subset hmul

/-- Every orbit `k`-Lipschitzian action of a commutative semigroup is strong-orbit
`k`-Lipschitzian. -/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_commSemigroup {S X : Type*}
    [CommSemigroup S] [PseudoMetricSpace X] [SemigroupAction S X] {k : ℝ}
    (h : IsOrbitLipschitzAction S X k) : IsStrongOrbitLipschitzAction S X k :=
  h.isStrongOrbitLipschitzAction_of_commSemigroup

/-- Every orbit `k`-Lipschitzian action of a group is strong-orbit `k`-Lipschitzian. -/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_group {G X : Type*} [Group G]
    [PseudoMetricSpace X] [SemigroupAction G X] {k : ℝ} (h : IsOrbitLipschitzAction G X k) :
    IsStrongOrbitLipschitzAction G X k :=
  h.isStrongOrbitLipschitzAction_of_group

/-- Every orbit `k`-Lipschitzian action of a left quasi-commutative semigroup (where for all
`a b : S` there is `r : ℕ+` with `a * b = semigroupPow b r * a`) is strong-orbit
`k`-Lipschitzian. -/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_leftQuasiComm {S X : Type*}
    [Semigroup S] [PseudoMetricSpace X] [SemigroupAction S X]
    (hqc : ∀ a b : S, ∃ r : ℕ+, a * b = semigroupPow b r * a) {k : ℝ}
    (h : IsOrbitLipschitzAction S X k) : IsStrongOrbitLipschitzAction S X k :=
  h.isStrongOrbitLipschitzAction_of_leftQuasiComm hqc

/-- Monoid specialization of `orbitLipschitzAction_isStrongOrbitLipschitzAction_of_leftQuasiComm`.
-/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_leftQuasiComm_monoid
    {S X : Type*} [Monoid S] [PseudoMetricSpace X] [SemigroupAction S X]
    (hqc : ∀ a b : S, ∃ r : ℕ+, a * b = b ^ (r : ℕ) * a) {k : ℝ}
    (h : IsOrbitLipschitzAction S X k) : IsStrongOrbitLipschitzAction S X k :=
  h.isStrongOrbitLipschitzAction_of_leftQuasiComm_monoid hqc

/-- Every orbit `k`-Lipschitzian action of a right quasi-commutative semigroup (where for all
`a b : S` there is `r : ℕ+` with `a * b = b * semigroupPow a r`) is strong-orbit
`k`-Lipschitzian. -/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_rightQuasiComm {S X : Type*}
    [Semigroup S] [PseudoMetricSpace X] [SemigroupAction S X]
    (hqc : ∀ a b : S, ∃ r : ℕ+, a * b = b * semigroupPow a r) {k : ℝ}
    (h : IsOrbitLipschitzAction S X k) : IsStrongOrbitLipschitzAction S X k :=
  h.isStrongOrbitLipschitzAction_of_rightQuasiComm hqc

/-- Monoid specialization of
`orbitLipschitzAction_isStrongOrbitLipschitzAction_of_rightQuasiComm`. -/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_rightQuasiComm_monoid
    {S X : Type*} [Monoid S] [PseudoMetricSpace X] [SemigroupAction S X]
    (hqc : ∀ a b : S, ∃ r : ℕ+, a * b = b * a ^ (r : ℕ)) {k : ℝ}
    (h : IsOrbitLipschitzAction S X k) : IsStrongOrbitLipschitzAction S X k :=
  h.isStrongOrbitLipschitzAction_of_rightQuasiComm_monoid hqc

/-- Every orbit `k`-Lipschitzian action of a normal subsemigroup `H` of a group `G`
(`∀ t : G, ∀ s ∈ H, t⁻¹ * s * t ∈ H`) is strong-orbit `k`-Lipschitzian. -/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_normal_subsemigroup
    {G : Type*} [Group G] (H : Subsemigroup G) (hnorm : ∀ t : G, ∀ s ∈ H, t⁻¹ * s * t ∈ H)
    {X : Type*} [PseudoMetricSpace X] [SemigroupAction H X] {k : ℝ}
    (h : IsOrbitLipschitzAction H X k) : IsStrongOrbitLipschitzAction H X k :=
  h.isStrongOrbitLipschitzAction_of_normal_subsemigroup H hnorm

/-- Every orbit `k`-Lipschitzian action of an `\mathcal{H}`-commutative semigroup (satisfying
`∀ a b : S, a * b = b * a ∨ ∃ c : S, a * b = b * c * a`) is strong-orbit `k`-Lipschitzian. -/
theorem orbitLipschitzAction_isStrongOrbitLipschitzAction_of_hCommutative {S X : Type*}
    [Semigroup S] [PseudoMetricSpace X] [SemigroupAction S X]
    (hhc : ∀ a b : S, a * b = b * a ∨ ∃ c : S, a * b = b * c * a) {k : ℝ}
    (h : IsOrbitLipschitzAction S X k) : IsStrongOrbitLipschitzAction S X k := by
  refine h.isStrongOrbitLipschitzAction_of_mul_subset fun s p ↦ ?_
  rcases hhc p s with hcomm | ⟨c, hmul⟩
  · exact ⟨p, hcomm⟩
  · exact ⟨c * p, by simpa [mul_assoc] using hmul⟩

/-- If every orbit of a semigroup action `(S, X)` is unbounded, then `(S, X)` has no common fixed
point. -/
theorem not_isCommonFixedPt_of_forall_not_isBounded_actionOrbit {S X : Type*} [Semigroup S]
    [PseudoMetricSpace X] [SemigroupAction S X]
    (hunb : ∀ x : X, ¬ Bornology.IsBounded (actionOrbit S x)) (x : X) :
    ¬ IsCommonFixedPt S x := by
  intro hfix
  have horb := isCommonFixedPt_iff_actionOrbit_eq_singleton.mp hfix
  exact hunb x (horb ▸ Bornology.isBounded_singleton)

/-- If every orbit of a semigroup action `(S, X)` is unbounded and `0 < k`, then `(S, X)` is
vacuously orbit `k`-Lipschitzian. -/
theorem isOrbitLipschitzAction_of_forall_not_isBounded_actionOrbit {S X : Type*} [Semigroup S]
    [PseudoMetricSpace X] [SemigroupAction S X]
    (hunb : ∀ x : X, ¬ Bornology.IsBounded (actionOrbit S x)) {k : ℝ} (hk : 0 < k) :
    IsOrbitLipschitzAction S X k := by
  intro s x y
  rw [relativeRadius_eq_top_of_not_isBounded (hunb y) x,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne']
  exact le_top

/-- If every orbit of a semigroup action `(S, X)` is unbounded and `0 < k`, then `(S, X)` is
vacuously strong-orbit `k`-Lipschitzian. -/
theorem isStrongOrbitLipschitzAction_of_forall_not_isBounded_actionOrbit {S X : Type*}
    [Semigroup S] [PseudoMetricSpace X] [SemigroupAction S X]
    (hunb : ∀ x : X, ¬ Bornology.IsBounded (actionOrbit S x)) {k : ℝ} (hk : 0 < k) :
    IsStrongOrbitLipschitzAction S X k := by
  intro s x y
  rw [relativeRadius_eq_top_of_not_isBounded (hunb y) x,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne']
  exact le_top

end EncompassingLemmas

/-! ### Discontinuous Orbit Uniformly Lipschitzian Self-Map on `[-1, 1]` -/

section ExampleDiscontinuousOrbitLipschitz

/-- The rational/irrational sign-flipping self-map `S_a : [-1, 1] → [-1, 1]` defined for
`0 ≤ a ≤ 1` by `S_a(x) = -a * x` when `x` is rational and `S_a(x) = a * x` when `x` is
irrational. -/
noncomputable def rationalIrrationalSignMap (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x : Set.Icc (-1 : ℝ) 1) : Set.Icc (-1 : ℝ) 1 := by
  classical
  have hxabs : |(x : ℝ)| ≤ 1 := abs_le.mpr x.2
  have hmul : a * (x : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_nonneg ha0]
    nlinarith [abs_nonneg (x : ℝ)]
  have hneg : -a * (x : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc] at hmul ⊢
    constructor <;> linarith
  exact if ∃ q : ℚ, (q : ℝ) = (x : ℝ) then
    ⟨-a * (x : ℝ), hneg⟩
  else
    ⟨a * (x : ℝ), hmul⟩

/-- Evaluation of `rationalIrrationalSignMap` at rational points of `[-1, 1]`. -/
theorem rationalIrrationalSignMap_apply_of_rat {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x : Set.Icc (-1 : ℝ) 1} (hx : ∃ q : ℚ, (q : ℝ) = (x : ℝ)) :
    (rationalIrrationalSignMap a ha0 ha1 x : ℝ) = -a * (x : ℝ) := by
  unfold rationalIrrationalSignMap
  split_ifs
  rfl

/-- Evaluation of `rationalIrrationalSignMap` at irrational points of `[-1, 1]`. -/
theorem rationalIrrationalSignMap_apply_of_not_rat {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x : Set.Icc (-1 : ℝ) 1} (hx : ¬ ∃ q : ℚ, (q : ℝ) = (x : ℝ)) :
    (rationalIrrationalSignMap a ha0 ha1 x : ℝ) = a * (x : ℝ) := by
  unfold rationalIrrationalSignMap
  split_ifs
  rfl

@[simp] theorem rationalIrrationalSignMap_zero (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    rationalIrrationalSignMap a ha0 ha1 ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by
  ext
  rw [rationalIrrationalSignMap_apply_of_rat ha0 ha1 ⟨0, by norm_num⟩]
  ring

/-- `rationalIrrationalSignMap` scales absolute values by `a` at every point of `[-1, 1]`. -/
theorem abs_rationalIrrationalSignMap {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x : Set.Icc (-1 : ℝ) 1) :
    |(rationalIrrationalSignMap a ha0 ha1 x : ℝ)| = a * |(x : ℝ)| := by
  by_cases hx : ∃ q : ℚ, (q : ℝ) = (x : ℝ)
  · rw [rationalIrrationalSignMap_apply_of_rat ha0 ha1 hx, neg_mul, abs_neg, abs_mul,
      abs_of_nonneg ha0]
  · rw [rationalIrrationalSignMap_apply_of_not_rat ha0 ha1 hx, abs_mul, abs_of_nonneg ha0]

/-- The `n`-th iterate of `rationalIrrationalSignMap` scales absolute values by `a ^ n`. -/
theorem abs_iterate_rationalIrrationalSignMap {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ)
    (x : Set.Icc (-1 : ℝ) 1) :
    |((rationalIrrationalSignMap a ha0 ha1)^[n] x : ℝ)| = a ^ n * |(x : ℝ)| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', abs_rationalIrrationalSignMap ha0 ha1, ih, pow_succ',
      mul_assoc]

private lemma not_exists_rat_eq_sqrt_two : ¬ ∃ q : ℚ, (q : ℝ) = Real.sqrt 2 := by
  rintro ⟨q, hq⟩
  have hq2 : q ^ 2 = 2 := by
    exact_mod_cast (show ((q : ℝ)) ^ 2 = 2 by rw [hq, Real.sq_sqrt (by norm_num)])
  have hnum : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    have h1 : ((q.num : ℚ)) ^ 2 = 2 * ((q.den : ℚ)) ^ 2 := by
      calc ((q.num : ℚ)) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by rw [Rat.mul_den_eq_num]
        _ = q ^ 2 * ((q.den : ℚ)) ^ 2 := by ring
        _ = 2 * ((q.den : ℚ)) ^ 2 := by rw [hq2]
    exact_mod_cast h1
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    zify [Int.natAbs_sq]
    rw [sq_abs]
    exact hnum
  have hdvd_num : 2 ∣ q.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := hdvd_num
  have hden2 : q.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hnat
    linarith
  have hdvd_den : 2 ∣ q.den :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden2⟩
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd_one : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  omega

private lemma not_exists_rat_eq_one_sub_sqrt_two_div (n : ℕ) :
    ¬ ∃ q : ℚ, (q : ℝ) = 1 - Real.sqrt 2 / ((n : ℝ) + 2) := by
  rintro ⟨q, hq⟩
  refine not_exists_rat_eq_sqrt_two ⟨(1 - q) * ((n : ℚ) + 2), ?_⟩
  push_cast
  have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
  calc (1 - (q : ℝ)) * ((n : ℝ) + 2)
      = (Real.sqrt 2 / ((n : ℝ) + 2)) * ((n : ℝ) + 2) := by rw [hq]; ring
    _ = Real.sqrt 2 := div_mul_cancel₀ _ hpos

/-- For every `a ∈ (0, 1]`, `rationalIrrationalSignMap` is discontinuous on `[-1, 1]` (in
particular, discontinuous at `1`). -/
theorem not_continuous_rationalIrrationalSignMap {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ¬ Continuous (rationalIrrationalSignMap a ha0.le ha1) := by
  intro hcont
  let x₁ : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuous_iff.mp hcont x₁ a ha0
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / δ)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  let z : ℝ := 1 - Real.sqrt 2 / ((n : ℝ) + 2)
  have hz_pos : 0 < z := by
    have hdiv : Real.sqrt 2 / ((n : ℝ) + 2) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hz_lt_one : z < 1 := sub_lt_self 1 (div_pos hsqrt_pos hn_pos)
  let y : Set.Icc (-1 : ℝ) 1 := ⟨z, ⟨by linarith, hz_lt_one.le⟩⟩
  have hyx₁ : dist y x₁ < δ := by
    change |z - 1| < δ
    have hsub : z - 1 = -(Real.sqrt 2 / ((n : ℝ) + 2)) := by ring
    rw [hsub, abs_neg, abs_of_pos (div_pos hsqrt_pos hn_pos), div_lt_iff₀ hn_pos]
    have hlt : Real.sqrt 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ0).mp hn
    nlinarith
  have hS₁ : (rationalIrrationalSignMap a ha0.le ha1 x₁ : ℝ) = -a := by
    rw [rationalIrrationalSignMap_apply_of_rat ha0.le ha1 ⟨1, by norm_num⟩]
    change -a * 1 = -a
    ring
  have hSy : (rationalIrrationalSignMap a ha0.le ha1 y : ℝ) = a * z :=
    rationalIrrationalSignMap_apply_of_not_rat ha0.le ha1
      (not_exists_rat_eq_one_sub_sqrt_two_div n)
  have hdist : dist (rationalIrrationalSignMap a ha0.le ha1 y)
      (rationalIrrationalSignMap a ha0.le ha1 x₁) < a := hδ y hyx₁
  change |(rationalIrrationalSignMap a ha0.le ha1 y : ℝ) -
      (rationalIrrationalSignMap a ha0.le ha1 x₁ : ℝ)| < a at hdist
  rw [hSy, hS₁] at hdist
  have hpos : 0 < a * z - -a := by nlinarith
  rw [abs_of_pos hpos] at hdist
  nlinarith

private lemma isBounded_iterOrbit_Icc (T : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1)
    (y : Set.Icc (-1 : ℝ) 1) : Bornology.IsBounded (iterOrbit T y) := by
  refine (Metric.isBounded_iff_subset_closedBall (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)).mpr ?_
  refine ⟨1, fun z _ ↦ ?_⟩
  rw [Metric.mem_closedBall]
  change |(z : ℝ) - 0| ≤ 1
  rw [sub_zero, abs_le]
  exact z.2

private lemma abs_add_abs_le_three_mul_relRadius_of_rat {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x y : Set.Icc (-1 : ℝ) 1) (hy : ∃ q : ℚ, (q : ℝ) = (y : ℝ)) :
    |(x : ℝ)| + |(y : ℝ)| ≤
      3 * relRadius x (iterOrbit (rationalIrrationalSignMap a ha0 ha1) y) := by
  set S := rationalIrrationalSignMap a ha0 ha1
  set R := relRadius x (iterOrbit S y)
  have hbd : Bornology.IsBounded (iterOrbit S y) := isBounded_iterOrbit_Icc S y
  have hxy : |(x : ℝ) - (y : ℝ)| ≤ R := by
    simpa [Subtype.dist_eq, Real.dist_eq] using
      (dist_le_relRadius_of_isBounded hbd (mem_iterOrbit_self S y) : dist x y ≤ R)
  have hxSy : |(x : ℝ) + a * (y : ℝ)| ≤ R := by
    have h1 : dist x (S^[1] y) ≤ R :=
      dist_le_relRadius_of_isBounded hbd (iterate_mem_iterOrbit S 1 y)
    rw [Function.iterate_one, Subtype.dist_eq, Real.dist_eq,
      rationalIrrationalSignMap_apply_of_rat ha0 ha1 hy] at h1
    simpa [sub_neg_eq_add] using h1
  have hy_bound : |(y : ℝ)| ≤ 2 * R := by
    have h1a : (1 + a) * |(y : ℝ)| ≤ 2 * R := by
      calc (1 + a) * |(y : ℝ)| = |(1 + a) * (y : ℝ)| := by
            rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + a)]
        _ = |((x : ℝ) + a * (y : ℝ)) - ((x : ℝ) - (y : ℝ))| := by ring_nf
        _ ≤ |(x : ℝ) + a * (y : ℝ)| + |(x : ℝ) - (y : ℝ)| := abs_sub _ _
        _ ≤ R + R := add_le_add hxSy hxy
        _ = 2 * R := by ring
    nlinarith [abs_nonneg (y : ℝ)]
  have hx_bound : |(x : ℝ)| ≤ R := by
    have h1a : (1 + a) * |(x : ℝ)| ≤ (1 + a) * R := by
      calc (1 + a) * |(x : ℝ)| = |(1 + a) * (x : ℝ)| := by
            rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + a)]
        _ = |a * ((x : ℝ) - (y : ℝ)) + ((x : ℝ) + a * (y : ℝ))| := by ring_nf
        _ ≤ |a * ((x : ℝ) - (y : ℝ))| + |(x : ℝ) + a * (y : ℝ)| := abs_add_le _ _
        _ = a * |(x : ℝ) - (y : ℝ)| + |(x : ℝ) + a * (y : ℝ)| := by
            rw [abs_mul, abs_of_nonneg ha0]
        _ ≤ a * R + R := add_le_add (mul_le_mul_of_nonneg_left hxy ha0) hxSy
        _ = (1 + a) * R := by ring
    exact le_of_mul_le_mul_left h1a (by linarith)
  linarith

private lemma abs_add_abs_le_three_mul_relRadius_of_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (x y : Set.Icc (-1 : ℝ) 1) :
    |(x : ℝ)| + |(y : ℝ)| ≤
      3 * relRadius x (iterOrbit (rationalIrrationalSignMap a ha0 ha1.le) y) := by
  set S := rationalIrrationalSignMap a ha0 ha1.le
  set R := relRadius x (iterOrbit S y)
  have hbd : Bornology.IsBounded (iterOrbit S y) := isBounded_iterOrbit_Icc S y
  have hxy : |(x : ℝ) - (y : ℝ)| ≤ R := by
    simpa [Subtype.dist_eq, Real.dist_eq] using
      (dist_le_relRadius_of_isBounded hbd (mem_iterOrbit_self S y) : dist x y ≤ R)
  have hx_step : ∀ m : ℕ, |(x : ℝ)| ≤ R + a ^ m * |(y : ℝ)| := by
    intro m
    have hm : dist x (S^[m] y) ≤ R :=
      dist_le_relRadius_of_isBounded hbd (iterate_mem_iterOrbit S m y)
    rw [Subtype.dist_eq, Real.dist_eq] at hm
    have htri : |(x : ℝ)| ≤ |(x : ℝ) - (S^[m] y : ℝ)| + |(S^[m] y : ℝ)| := by
      simpa using abs_add_le ((x : ℝ) - (S^[m] y : ℝ)) (S^[m] y : ℝ)
    rw [abs_iterate_rationalIrrationalSignMap ha0 ha1.le m y] at htri
    linarith
  have htend : Tendsto (fun m : ℕ ↦ R + a ^ m * |(y : ℝ)|) atTop (𝓝 R) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul tendsto_const_nhds)
  have hx_bound : |(x : ℝ)| ≤ R := ge_of_tendsto' htend hx_step
  have hy_bound : |(y : ℝ)| ≤ |(x : ℝ)| + |(x : ℝ) - (y : ℝ)| := by
    simpa using abs_sub (x : ℝ) ((x : ℝ) - (y : ℝ))
  linarith

/-- For every `a ∈ (0, 1)`, `rationalIrrationalSignMap` is orbit uniformly `(3 * a)`-Lipschitzian
on `[-1, 1]`. -/
theorem isOrbitUniformlyLipschitz_rationalIrrationalSignMap {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsOrbitUniformlyLipschitz (rationalIrrationalSignMap a ha.1.le ha.2.le) (3 * a) := by
  set S := rationalIrrationalSignMap a ha.1.le ha.2.le
  let _ := pnatAction S
  rw [isOrbitUniformlyLipschitz_iff_pnatAction]
  refine isOrbitLipschitzAction_of_forall_dist_le_of_isBounded (by linarith [ha.1]) ?_
  intro s x y _
  rw [← iterOrbit_eq_actionOrbit]
  set n : ℕ := (s.toAdd : ℕ)
  change dist (S^[n] x) (S^[n] y) ≤ (3 * a) * relRadius x (iterOrbit S y)
  rw [Subtype.dist_eq, Real.dist_eq]
  have hn : 1 ≤ n := s.toAdd.pos
  have hpow : a ^ n ≤ a := pow_le_of_le_one ha.1.le ha.2.le (Nat.one_le_iff_ne_zero.mp hn)
  have hiter_bound : |(S^[n] x : ℝ) - (S^[n] y : ℝ)| ≤ a * (|(x : ℝ)| + |(y : ℝ)|) := by
    calc |(S^[n] x : ℝ) - (S^[n] y : ℝ)| ≤ |(S^[n] x : ℝ)| + |(S^[n] y : ℝ)| := abs_sub _ _
      _ = a ^ n * |(x : ℝ)| + a ^ n * |(y : ℝ)| := by
          rw [abs_iterate_rationalIrrationalSignMap ha.1.le ha.2.le n x,
            abs_iterate_rationalIrrationalSignMap ha.1.le ha.2.le n y]
      _ ≤ a * |(x : ℝ)| + a * |(y : ℝ)| :=
          add_le_add (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
      _ = a * (|(x : ℝ)| + |(y : ℝ)|) := by ring
  have hradius : |(x : ℝ)| + |(y : ℝ)| ≤ 3 * relRadius x (iterOrbit S y) := by
    by_cases hy : ∃ q : ℚ, (q : ℝ) = (y : ℝ)
    · exact abs_add_abs_le_three_mul_relRadius_of_rat ha.1.le ha.2.le x y hy
    · exact abs_add_abs_le_three_mul_relRadius_of_lt_one ha.1.le ha.2 x y
  calc |(S^[n] x : ℝ) - (S^[n] y : ℝ)| ≤ a * (|(x : ℝ)| + |(y : ℝ)|) := hiter_bound
    _ ≤ a * (3 * relRadius x (iterOrbit S y)) :=
        mul_le_mul_of_nonneg_left hradius ha.1.le
    _ = (3 * a) * relRadius x (iterOrbit S y) := by ring

/-- Rational-parameter specialization: for `q : ℚ` with `0 < (q : ℝ) < 1`,
`rationalIrrationalSignMap (q : ℝ)` is orbit uniformly `(3 * (q : ℝ))`-Lipschitzian. -/
theorem isOrbitUniformlyLipschitz_rationalIrrationalSignMap_rat {q : ℚ} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) :
    IsOrbitUniformlyLipschitz (rationalIrrationalSignMap (q : ℝ) hq0.le hq1.le) (3 * (q : ℝ)) :=
  isOrbitUniformlyLipschitz_rationalIrrationalSignMap ⟨hq0, hq1⟩

/-- The `Multiplicative ℕ+` iteration action of `rationalIrrationalSignMap` for `a ∈ (0, 1)` is
strong-orbit `(3 * a)`-Lipschitzian. -/
theorem isStrongOrbitLipschitzAction_rationalIrrationalSignMap {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    @IsStrongOrbitLipschitzAction (Multiplicative ℕ+) (Set.Icc (-1 : ℝ) 1) _ _
      (pnatAction (rationalIrrationalSignMap a ha.1.le ha.2.le)) (3 * a) :=
  (isOrbitUniformlyLipschitz_rationalIrrationalSignMap ha).isStrongOrbitLipschitzAction_pnatAction

end ExampleDiscontinuousOrbitLipschitz

end Papers.arxiv_2306_14303
