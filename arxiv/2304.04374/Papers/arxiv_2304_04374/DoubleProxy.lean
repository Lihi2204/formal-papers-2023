module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirEmad Ghassami, Yunshu Zhang, Ilya
   Shpitser, Eric Tchetgen Tchetgen, "Partial Identification of Causal Effects Using Proxy
   Variables", arXiv:2304.04374 (v1), https://arxiv.org/abs/2304.04374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04374.SingleProxy
public import Papers.arxiv_2304_04374.TreatmentProxy

/-!
# Partial Identification Using Two Independent Invalid Proxies (`arXiv:2304.04374v1`)

This module formalizes Section 3 (, lines 338--403) and the corresponding
Appendix proof (lines 931--970) of *Partial Identification of Causal Effects Using Proxy
Variables* (`arXiv:2304.04374v1`) by AmirEmad Ghassami, Yunshu Zhang, Ilya Shpitser, and Eric
Tchetgen Tchetgen under standard Lean axioms.

## Main declarations

- Two-independent-invalid-proxies assumptions: `IsCondIndepProxies`,
  `IsDoubleInvalidProxyModel`.
- Double-bridge identification and ratio bounds:
  `condPotentialOutcomeMean_eq_sum_doubleBridge`, `doubleProxyMinRatio`, `doubleProxyMaxRatio`,
  `doubleProxyCondLowerBound`, `doubleProxyCondUpperBound`,
  `condExpEvent_doubleProxyMinRatio_le_condPotentialOutcomeMean`,
  `condPotentialOutcomeMean_le_condExpEvent_doubleProxyMaxRatio`,
  `doubleProxyCondLowerBound_le_condPotentialOutcomeMean`,
  `condPotentialOutcomeMean_le_doubleProxyCondUpperBound`,
  `doubleProxy_condPotentialOutcomeMean_bounds`, `doubleProxy_effectOnTreated_bounds`.
- Unconfounded collapse under $W \perp\!\!\!\perp Z \mid (A, X)$:
  `doubleProxyRatio_eq_one_of_condIndepGiven`, `doubleProxyCondBounds_eq_of_condIndepGiven`,
  `doubleProxyMarginalBounds_eq_gFormula_and_ipw_of_condIndepGiven`.

## Source correspondence

- Section 3 (, lines 338--403) and Appendix lines 931--970:
  Assumption , Theorem , ETT bounds, and unconfounded
  collapse to the $g$-formula and IPW formula.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2304_04374

public section

section DoubleInvalidProxies

variable {Ω 𝒲 𝒵 𝒳 𝒰 : Type*} [MeasurableSpace Ω]

/-- Conditional independence of the two proxy variables $W \perp\!\!\!\perp Z \mid (A, X, U)$
given treatment and all confounders. -/
def IsCondIndepProxies [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] (μ : Measure Ω)
    (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) : Prop :=
  CondIndepGiven μ W Z (fun ω ↦ (A ω, X ω, U ω))

/-- Definitional unfolding of `IsCondIndepProxies`. -/
theorem isCondIndepProxies_def [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] (μ : Measure Ω)
    (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) :
    IsCondIndepProxies μ W Z A X U =
      CondIndepGiven μ W Z (fun ω ↦ (A ω, X ω, U ω)) := by rfl

/-- Characterization of `IsCondIndepProxies` via `CondIndepGiven`. -/
@[simp, grind =] theorem isCondIndepProxies_iff [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
    {μ : Measure Ω} {W : Ω → 𝒲} {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} :
    IsCondIndepProxies μ W Z A X U ↔
      CondIndepGiven μ W Z (fun ω ↦ (A ω, X ω, U ω)) := Iff.rfl

/-- Two-independent-invalid-proxies assumption bundle, combining conditional
independence $W \perp\!\!\!\perp Z \mid (A, X, U)$ with the existence of non-negative outcome and
treatment bridge functions ( and ). -/
@[ext]
structure IsDoubleInvalidProxyModel [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) : Prop where
  /-- Conditional independence $W \perp\!\!\!\perp Z \mid (A, X, U)$. -/
  condIndep_proxies : IsCondIndepProxies μ W Z A X U
  /-- Existence of a non-negative outcome bridge function $h(W, A, X)$. -/
  hasOutcomeBridge : HasOutcomeBridgeFunction μ Y W A X U
  /-- Existence of a non-negative treatment bridge function $q(Z, A, X)$. -/
  hasTreatmentBridge : HasTreatmentBridgeFunction μ Z A X U

section RatiosAndBoundsDefs

variable [Fintype 𝒲] [Nonempty 𝒲] [Fintype 𝒵] [Nonempty 𝒵]

/-- Minimum joint-to-product proxy probability ratio
$\min_{(w, z) \in \mathcal{W} \times \mathcal{Z}}
\frac{p(W = w, Z = z \mid A = a, X = x)}{p(W = w \mid A = a, X = x) p(Z = z \mid A = a, X = x)}$
at covariate stratum $x$. -/
noncomputable def doubleProxyMinRatio (μ : Measure Ω) (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (a : Bool) (x : 𝒳) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : 𝒲 × 𝒵 ↦
    condProbEvent μ {ω | W ω = p.1 ∧ Z ω = p.2} {ω | A ω = a ∧ X ω = x} /
      (condProbEvent μ {ω | W ω = p.1} {ω | A ω = a ∧ X ω = x} *
        condProbEvent μ {ω | Z ω = p.2} {ω | A ω = a ∧ X ω = x})

/-- Definitional unfolding of `doubleProxyMinRatio`. -/
theorem doubleProxyMinRatio_def (μ : Measure Ω) (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    doubleProxyMinRatio μ W Z A X a x =
      Finset.univ.inf' Finset.univ_nonempty fun p : 𝒲 × 𝒵 ↦
        condProbEvent μ {ω | W ω = p.1 ∧ Z ω = p.2} {ω | A ω = a ∧ X ω = x} /
          (condProbEvent μ {ω | W ω = p.1} {ω | A ω = a ∧ X ω = x} *
            condProbEvent μ {ω | Z ω = p.2} {ω | A ω = a ∧ X ω = x}) := by rfl

/-- Maximum joint-to-product proxy probability ratio
$\max_{(w, z) \in \mathcal{W} \times \mathcal{Z}}
\frac{p(W = w, Z = z \mid A = a, X = x)}{p(W = w \mid A = a, X = x) p(Z = z \mid A = a, X = x)}$
at covariate stratum $x$. -/
noncomputable def doubleProxyMaxRatio (μ : Measure Ω) (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (a : Bool) (x : 𝒳) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : 𝒲 × 𝒵 ↦
    condProbEvent μ {ω | W ω = p.1 ∧ Z ω = p.2} {ω | A ω = a ∧ X ω = x} /
      (condProbEvent μ {ω | W ω = p.1} {ω | A ω = a ∧ X ω = x} *
        condProbEvent μ {ω | Z ω = p.2} {ω | A ω = a ∧ X ω = x})

/-- Definitional unfolding of `doubleProxyMaxRatio`. -/
theorem doubleProxyMaxRatio_def (μ : Measure Ω) (W : Ω → 𝒲) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    doubleProxyMaxRatio μ W Z A X a x =
      Finset.univ.sup' Finset.univ_nonempty fun p : 𝒲 × 𝒵 ↦
        condProbEvent μ {ω | W ω = p.1 ∧ Z ω = p.2} {ω | A ω = a ∧ X ω = x} /
          (condProbEvent μ {ω | W ω = p.1} {ω | A ω = a ∧ X ω = x} *
            condProbEvent μ {ω | Z ω = p.2} {ω | A ω = a ∧ X ω = x}) := by rfl

/-- Lower bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ using two conditionally independent
invalid proxy variables $W$ and $Z$. -/
noncomputable def doubleProxyCondLowerBound (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ) : ℝ :=
  max yMin (condExpEvent μ
    (fun ω ↦ doubleProxyMinRatio μ W Z A X a (X ω) *
      condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a})

/-- Definitional unfolding of `doubleProxyCondLowerBound`. -/
theorem doubleProxyCondLowerBound_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ) :
    doubleProxyCondLowerBound μ Y W Z A X a yMin =
      max yMin (condExpEvent μ
        (fun ω ↦ doubleProxyMinRatio μ W Z A X a (X ω) *
          condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}) := by rfl

/-- Upper bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ using two conditionally independent
invalid proxy variables $W$ and $Z$. -/
noncomputable def doubleProxyCondUpperBound (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ) : ℝ :=
  min yMax (condExpEvent μ
    (fun ω ↦ doubleProxyMaxRatio μ W Z A X a (X ω) *
      condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a})

/-- Definitional unfolding of `doubleProxyCondUpperBound`. -/
theorem doubleProxyCondUpperBound_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ) :
    doubleProxyCondUpperBound μ Y W Z A X a yMax =
      min yMax (condExpEvent μ
        (fun ω ↦ doubleProxyMaxRatio μ W Z A X a (X ω) *
          condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}) := by rfl

end RatiosAndBoundsDefs

/-- Double-bridge representation of the counterfactual conditional potential outcome mean
$\mathbb{E}[Y^{(A=a)} \mid A = 1-a] = \sum_{x \in \mathcal{X}} (\sum_{w \in \mathcal{W}}
\sum_{z \in \mathcal{Z}} h(w, a, x) q(z, a, x) p(W = w, Z = z \mid A = a, X = x))
p(X = x \mid A = 1-a)$ under Assumptions  and . -/
theorem condPotentialOutcomeMean_eq_sum_doubleBridge {μ : Measure Ω} [IsFiniteMeasure μ]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒲] [Fintype 𝒵] [Fintype 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {Z : Ω → 𝒵}
    {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {h : 𝒲 → Bool → 𝒳 → ℝ} {q : 𝒵 → Bool → 𝒳 → ℝ}
    (hCI : IsCondIndepProxies μ W Z A X U)
    (hOutBridge : IsOutcomeBridgeFunction μ Y W A X U h)
    (hTreatBridge : IsTreatmentBridgeFunction μ Z A X U q)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condPotentialOutcomeMean μ Ypot A a (!a) =
      ∑ x : 𝒳,
        (∑ w : 𝒲, ∑ z : 𝒵,
          h w a x * q z a x *
            condProbEvent μ {ω | W ω = w ∧ Z ω = z} {ω | A ω = a ∧ X ω = x}) *
        condProbEvent μ {ω | X ω = x} {ω | A ω = !a} := by
  cases nonempty_fintype 𝒰
  have hA_a : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have hA_na : MeasurableSet {ω | A ω = !a} := hA (measurableSet_singleton (!a))
  rw [condPotentialOutcomeMean_eq_sum_latent hModel a hA hYa_meas hYa_int hX hU]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hs_ax : MeasurableSet {ω | A ω = a ∧ X ω = x} := hA_a.inter (hX x)
  have hchain_xu : ∀ u : 𝒰,
      condProbEvent μ {ω | X ω = x ∧ U ω = u} {ω | A ω = !a} =
        condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} *
          condProbEvent μ {ω | X ω = x} {ω | A ω = !a} := fun u ↦ by
    have hch := condProbEvent_inter_mul (μ := μ) {ω | U ω = u} hA_na (hX x)
    rw [show {ω | A ω = !a} ∩ {ω | X ω = x} = {ω | A ω = !a ∧ X ω = x} by ext ω; simp,
      show {ω | X ω = x} ∩ {ω | U ω = u} = {ω | X ω = x ∧ U ω = u} by ext ω; simp] at hch
    exact hch.symm
  simp_rw [hchain_xu, ← mul_assoc, ← Finset.sum_mul]; congr 1
  have h_part_wz : ∀ w z,
      condProbEvent μ {ω | W ω = w ∧ Z ω = z} {ω | A ω = a ∧ X ω = x} =
        ∑ u : 𝒰,
          condProbEvent μ {ω | W ω = w ∧ Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
            condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} := fun w z ↦ by
    have hs_wz : MeasurableSet {ω | W ω = w ∧ Z ω = z} := (hW w).inter (hZ z)
    have h1 := measureReal_eq_sum_fibers (μ := μ[|{ω | A ω = a ∧ X ω = x}]) U hU hs_wz
    rw [condProbEvent_def, h1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hch := condProbEvent_inter_mul (μ := μ) {ω | W ω = w ∧ Z ω = z} hs_ax (hU u)
    rw [show {ω | A ω = a ∧ X ω = x} ∩ {ω | U ω = u} =
        {ω | A ω = a ∧ X ω = x ∧ U ω = u} by ext ω; simp [and_assoc],
      Set.inter_comm {ω | U ω = u}] at hch
    rw [← condProbEvent_def]; exact hch.symm
  calc
    ∑ u : 𝒰, condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
        condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x}
      = ∑ u : 𝒰, ∑ w : 𝒲, ∑ z : 𝒵,
          h w a x * q z a x *
            (condProbEvent μ {ω | W ω = w ∧ Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
              condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x}) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hs_axu : MeasurableSet {ω | A ω = a ∧ X ω = x ∧ U ω = u} :=
          hA_a.inter ((hX x).inter (hU u))
        have h_ci_wz : ∀ w z,
            condProbEvent μ {ω | W ω = w ∧ Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
              condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
                condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} := fun w z ↦ by
          have hci := condProbEvent_inter_eq_mul_of_condIndepGiven (isCondIndepProxies_iff.mp hCI)
            (a, x, u) (measurableSet_singleton w) (measurableSet_singleton z)
          rwa [show {ω | (A ω, X ω, U ω) = (a, x, u)} =
              {ω | A ω = a ∧ X ω = x ∧ U ω = u} by ext ω; simp,
            show W ⁻¹' {w} ∩ Z ⁻¹' {z} = {ω | W ω = w ∧ Z ω = z} by ext ω; simp,
            show W ⁻¹' {w} = {ω | W ω = w} by ext ω; simp,
            show Z ⁻¹' {z} = {ω | Z ω = z} by ext ω; simp] at hci
        have h_fact :
            (∑ w : 𝒲, ∑ z : 𝒵,
              h w a x * q z a x *
                (condProbEvent μ {ω | W ω = w ∧ Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
                  condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x})) =
            (∑ w : 𝒲, h w a x *
              condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x ∧ U ω = u}) *
            (∑ z : 𝒵, q z a x *
              condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u}) *
            condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} := by
          simp_rw [h_ci_wz, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
        rw [h_fact]
        have hh_sum : condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
            ∑ w : 𝒲, h w a x *
              condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x ∧ U ω = u} := by
          rw [(isOutcomeBridgeFunction_iff.mp hOutBridge).2 a x u,
            condExpEvent_congr_on hs_axu (g := fun ω ↦ h (W ω) a x) (fun _ hω ↦ by rw [hω.2.1]),
            condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w a x)]
        have hq_sum :
            ∑ z : 𝒵, q z a x *
              condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
            condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} /
              condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} := by
          rw [← (isTreatmentBridgeFunction_iff.mp hTreatBridge).2 a x u,
            condExpEvent_congr_on hs_axu (g := fun ω ↦ q (Z ω) a x) (fun _ hω ↦ by rw [hω.2.1]),
            condExpEvent_comp_eq_sum μ Z hZ (fun z ↦ q z a x)]
        rw [hh_sum, hq_sum]
        by_cases hpu_na : condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} = 0
        · simp [hpu_na]
        · rw [mul_assoc, div_mul_cancel₀ _
            (posU_of_latentExchangeableModel hModel (!a) a x u hA hX hU hpu_na)]
    _ = ∑ w : 𝒲, ∑ z : 𝒵,
          h w a x * q z a x *
            condProbEvent μ {ω | W ω = w ∧ Z ω = z} {ω | A ω = a ∧ X ω = x} := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [h_part_wz w z, Finset.mul_sum]

private theorem obs_outcome_eq_double_sum {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype 𝒲] [Fintype 𝒵] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {Z : Ω → 𝒵}
    {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {h : 𝒲 → Bool → 𝒳 → ℝ} {q : 𝒵 → Bool → 𝒳 → ℝ}
    (hOutBridge : IsOutcomeBridgeFunction μ Y W A X U h)
    (hTreatBridge : IsTreatmentBridgeFunction μ Z A X U q)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (x : 𝒳) (hA : Measurable A)
    (hY_int : Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x', MeasurableSet {ω | X ω = x'}) (hU : ∀ u, MeasurableSet {ω | U ω = u})
    (hpx : condProbEvent μ {ω | X ω = x} {ω | A ω = !a} ≠ 0) :
    condExpEvent μ Y {ω | A ω = a ∧ X ω = x} =
      ∑ w : 𝒲, ∑ z : 𝒵,
        h w a x * q z a x *
          (condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x} *
            condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) := by
  have hs_ax : MeasurableSet {ω | A ω = a ∧ X ω = x} :=
    (hA (measurableSet_singleton a)).inter (hX x)
  have hA_na : MeasurableSet {ω | A ω = !a} := hA (measurableSet_singleton (!a))
  have hAna_x : μ {ω | A ω = !a ∧ X ω = x} ≠ 0 := fun hz ↦ hpx (by
    rw [condProbEvent_eq_div μ hA_na,
      show {ω | A ω = !a} ∩ {ω | X ω = x} = {ω | A ω = !a ∧ X ω = x} by ext ω; simp,
      measureReal_def, hz, ENNReal.toReal_zero, zero_div])
  have hq1 := condExpEvent_treatmentBridge_eq_one hTreatBridge a x hA hZ hX hU hAna_x
    (fun u ↦ posU_of_latentExchangeableModel hModel (!a) a x u hA hX hU)
  rw [condExpEvent_congr_on hs_ax (g := fun ω ↦ q (Z ω) a x) (fun _ hω ↦ by rw [hω.2]),
    condExpEvent_comp_eq_sum μ Z hZ (fun z ↦ q z a x)] at hq1
  have hh_sum : condExpEvent μ Y {ω | A ω = a ∧ X ω = x} =
      ∑ w : 𝒲, h w a x * condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x} := by
    rw [condExpEvent_eq_condExpEvent_outcomeBridge hOutBridge a x hA hY_int hW hX hU,
      condExpEvent_congr_on hs_ax (g := fun ω ↦ h (W ω) a x) (fun _ hω ↦ by rw [hω.2]),
      condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w a x)]
  rw [hh_sum, ← mul_one (∑ w : 𝒲, _), ← hq1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring

section DoubleBounds

variable {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
  [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
  [Fintype 𝒲] [Nonempty 𝒲] [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳] [Finite 𝒰]
  {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {Z : Ω → 𝒵}
  {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} {yMin yMax : ℝ}
  (hDouble : IsDoubleInvalidProxyModel μ Y W Z A X U)
  (hModel : IsLatentExchangeableModel μ Ypot Y A X U)

section CondBounds

variable (a : Bool) (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
  (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
  (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
  (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
  (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u})

include hDouble hModel a hA hYa_meas hYa_int hY_int hW hZ hX hU

private theorem doubleProxy_ratio_bounds_aux
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    condExpEvent μ (fun ω ↦ doubleProxyMinRatio μ W Z A X a (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} ≤
      condPotentialOutcomeMean μ Ypot A a (!a) ∧
    condPotentialOutcomeMean μ Ypot A a (!a) ≤
      condExpEvent μ (fun ω ↦ doubleProxyMaxRatio μ W Z A X a (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} := by
  cases nonempty_fintype 𝒳
  rcases hasOutcomeBridgeFunction_iff.mp hDouble.hasOutcomeBridge with ⟨h, hOutBridge⟩
  rcases hasTreatmentBridgeFunction_iff.mp hDouble.hasTreatmentBridge with ⟨q, hTreatBridge⟩
  let r : 𝒳 → 𝒲 × 𝒵 → ℝ := fun x p ↦
    condProbEvent μ {ω | W ω = p.1 ∧ Z ω = p.2} {ω | A ω = a ∧ X ω = x} /
      (condProbEvent μ {ω | W ω = p.1} {ω | A ω = a ∧ X ω = x} *
        condProbEvent μ {ω | Z ω = p.2} {ω | A ω = a ∧ X ω = x})
  let t : 𝒳 → 𝒲 → 𝒵 → ℝ := fun x w z ↦ h w a x * q z a x *
    (condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x} *
      condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x})
  have hcancel : ∀ x w z, r x (w, z) * t x w z = h w a x * q z a x *
      condProbEvent μ {ω | W ω = w ∧ Z ω = z} {ω | A ω = a ∧ X ω = x} := fun x w z ↦ by
    dsimp only [r, t]; rw [mul_left_comm, div_mul_cancel₀ _ (mul_pos (hposW w x) (hposZ z x)).ne']
  have hnonneg : ∀ x w z, 0 ≤ t x w z := fun x w z ↦
    mul_nonneg (mul_nonneg ((isOutcomeBridgeFunction_iff.mp hOutBridge).1 w a x)
      ((isTreatmentBridgeFunction_iff.mp hTreatBridge).1 z a x))
      (mul_pos (hposW w x) (hposZ z x)).le
  rw [condExpEvent_comp_eq_sum μ X hX (fun x ↦ doubleProxyMinRatio μ W Z A X a x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}),
    condExpEvent_comp_eq_sum μ X hX (fun x ↦ doubleProxyMaxRatio μ W Z A X a x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}),
    condPotentialOutcomeMean_eq_sum_doubleBridge hDouble.condIndep_proxies hOutBridge
      hTreatBridge hModel a hA hYa_meas hYa_int hW hZ hX hU]
  refine ⟨Finset.sum_le_sum fun x _ ↦ ?_, Finset.sum_le_sum fun x _ ↦ ?_⟩
  · by_cases hpx : condProbEvent μ {ω | X ω = x} {ω | A ω = !a} = 0
    · simp [hpx]
    · refine mul_le_mul_of_nonneg_right ?_ (condProbEvent_nonneg μ _ _)
      rw [obs_outcome_eq_double_sum hOutBridge hTreatBridge hModel a x hA (hY_int x) hW hZ hX hU
          hpx, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [doubleProxyMinRatio_def, ← hcancel x w z]
        exact mul_le_mul_of_nonneg_right (Finset.inf'_le (r x) (Finset.mem_univ (w, z)))
          (hnonneg x w z)
  · by_cases hpx : condProbEvent μ {ω | X ω = x} {ω | A ω = !a} = 0
    · simp [hpx]
    · refine mul_le_mul_of_nonneg_right ?_ (condProbEvent_nonneg μ _ _)
      rw [obs_outcome_eq_double_sum hOutBridge hTreatBridge hModel a x hA (hY_int x) hW hZ hX hU
          hpx, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [doubleProxyMaxRatio_def, ← hcancel x w z]
        exact mul_le_mul_of_nonneg_right (Finset.le_sup' (r x) (Finset.mem_univ (w, z)))
          (hnonneg x w z)

/-- Ratio lower bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ under two conditionally independent
invalid proxy variables $W$ and $Z$, before intersecting with $y_{\min}$. -/
theorem condExpEvent_doubleProxyMinRatio_le_condPotentialOutcomeMean
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    condExpEvent μ
        (fun ω ↦ doubleProxyMinRatio μ W Z A X a (X ω) *
          condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} ≤
      condPotentialOutcomeMean μ Ypot A a (!a) :=
  (doubleProxy_ratio_bounds_aux hDouble hModel a hA hYa_meas hYa_int hY_int hW hZ hX hU
    hposW hposZ).1

/-- Ratio upper bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ under two conditionally independent
invalid proxy variables $W$ and $Z$, before intersecting with $y_{\max}$. -/
theorem condPotentialOutcomeMean_le_condExpEvent_doubleProxyMaxRatio
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    condPotentialOutcomeMean μ Ypot A a (!a) ≤
      condExpEvent μ
        (fun ω ↦ doubleProxyMaxRatio μ W Z A X a (X ω) *
          condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} :=
  (doubleProxy_ratio_bounds_aux hDouble hModel a hA hYa_meas hYa_int hY_int hW hZ hX hU
    hposW hposZ).2

/-- Lower bound of : `doubleProxyCondLowerBound` bounds
$\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ from below under Assumptions  and
. -/
theorem doubleProxyCondLowerBound_le_condPotentialOutcomeMean (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot a ω)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    doubleProxyCondLowerBound μ Y W Z A X a yMin ≤ condPotentialOutcomeMean μ Ypot A a (!a) := by
  have : IsProbabilityMeasure (μ[|{ω | A ω = !a}]) := cond_isProbabilityMeasure hAna
  rw [doubleProxyCondLowerBound_def]
  refine max_le ?_ (condExpEvent_doubleProxyMinRatio_le_condPotentialOutcomeMean hDouble hModel
    a hA hYa_meas hYa_int hY_int hW hZ hX hU hposW hposZ)
  rw [condPotentialOutcomeMean_def, ← condExpEvent_const (μ := μ) yMin hAna]
  exact condExpEvent_mono (hA (measurableSet_singleton (!a)))
    (integrable_const yMin) hYa_int fun ω _ ↦ hyMin ω

/-- Upper bound of : `doubleProxyCondUpperBound` bounds
$\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ from above under Assumptions  and
. -/
theorem condPotentialOutcomeMean_le_doubleProxyCondUpperBound (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    condPotentialOutcomeMean μ Ypot A a (!a) ≤ doubleProxyCondUpperBound μ Y W Z A X a yMax := by
  have : IsProbabilityMeasure (μ[|{ω | A ω = !a}]) := cond_isProbabilityMeasure hAna
  rw [doubleProxyCondUpperBound_def]
  refine le_min ?_ (condPotentialOutcomeMean_le_condExpEvent_doubleProxyMaxRatio hDouble hModel
    a hA hYa_meas hYa_int hY_int hW hZ hX hU hposW hposZ)
  rw [condPotentialOutcomeMean_def, ← condExpEvent_const (μ := μ) yMax hAna]
  exact condExpEvent_mono (hA (measurableSet_singleton (!a)))
    hYa_int (integrable_const yMax) fun ω _ ↦ hyMax ω

/-- Two-sided partial identification bounds for $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ using two
conditionally independent invalid proxy variables $W$ and $Z$. -/
theorem doubleProxy_condPotentialOutcomeMean_bounds (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot a ω) (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    doubleProxyCondLowerBound μ Y W Z A X a yMin ≤ condPotentialOutcomeMean μ Ypot A a (!a) ∧
      condPotentialOutcomeMean μ Ypot A a (!a) ≤ doubleProxyCondUpperBound μ Y W Z A X a yMax :=
  ⟨doubleProxyCondLowerBound_le_condPotentialOutcomeMean hDouble hModel a hA hYa_meas hYa_int
      hY_int hW hZ hX hU hAna hyMin hposW hposZ,
    condPotentialOutcomeMean_le_doubleProxyCondUpperBound hDouble hModel a hA hYa_meas hYa_int
      hY_int hW hZ hX hU hAna hyMax hposW hposZ⟩

end CondBounds

include hDouble hModel in
/-- Two-sided partial identification bounds for the effect of the treatment on the treated
$\theta_{\mathrm{ETT}} = \mathbb{E}[Y^{(A=1)} \mid A = 1] - \mathbb{E}[Y^{(A=0)} \mid A = 1]$
using two conditionally independent invalid proxy variables $W$ and $Z$. -/
theorem doubleProxy_effectOnTreated_bounds (hA : Measurable A)
    (hY0_meas : Measurable (Ypot false)) (hY0_int : Integrable (Ypot false) (μ[|{ω | A ω = true}]))
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = false ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u})
    (hA1 : μ {ω | A ω = true} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot false ω) (hyMax : ∀ ω, Ypot false ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = false ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = false ∧ X ω = x}) :
    condExpEvent μ Y {ω | A ω = true} - doubleProxyCondUpperBound μ Y W Z A X false yMax ≤
        effectOnTreated μ Ypot A ∧
      effectOnTreated μ Ypot A ≤
        condExpEvent μ Y {ω | A ω = true} - doubleProxyCondLowerBound μ Y W Z A X false yMin := by
  have hbd := doubleProxy_condPotentialOutcomeMean_bounds hDouble hModel false hA hY0_meas
    hY0_int hY_int hW hZ hX hU hA1 hyMin hyMax hposW hposZ
  rw [effectOnTreated_def, condPotentialOutcomeMean_self_eq hModel true hA]
  exact ⟨sub_le_sub_left hbd.2 _, sub_le_sub_left hbd.1 _⟩

end DoubleBounds

private theorem measure_arm_stratum_ne_zero_of_posW {μ : Measure Ω} {W : Ω → 𝒲} {A : Ω → Bool}
    {X : Ω → 𝒳} {a : Bool} {w : 𝒲} {x : 𝒳}
    (hposW : 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    μ {ω | A ω = a ∧ X ω = x} ≠ 0 := fun hμ ↦ by
  simp [condProbEvent_def, measureReal_def, cond_eq_zero_of_meas_eq_zero hμ] at hposW

private theorem condProbEvent_arm_given_X_ne_zero_of_posW {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {a : Bool} {w : 𝒲} {x : 𝒳}
    (hX : MeasurableSet {ω | X ω = x})
    (hposW : 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    condProbEvent μ {ω | A ω = a} {ω | X ω = x} ≠ 0 := fun h0 ↦ by
  have hmul := condProbEvent_mul_measureReal μ {ω | A ω = a} hX
  rw [h0, zero_mul, show {ω | X ω = x} ∩ {ω | A ω = a} = {ω | A ω = a ∧ X ω = x} by
    ext ω; simp [and_comm], measureReal_def] at hmul
  exact measure_arm_stratum_ne_zero_of_posW hposW
    ((ENNReal.toReal_eq_zero_iff _).mp hmul.symm |>.resolve_right (measure_ne_top μ _))

section UnconfoundedCollapse

variable {μ : Measure Ω}
  [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
  [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
  [Fintype 𝒲] [Nonempty 𝒲] [Fintype 𝒵] [Nonempty 𝒵]
  {Y : Ω → ℝ} {W : Ω → 𝒲} {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {yMin yMax : ℝ}

/-- In the absence of the latent confounder $U$, so that $W \perp\!\!\!\perp Z \mid (A, X)$,
both `doubleProxyMinRatio` and `doubleProxyMaxRatio` collapse to `1`. -/
theorem doubleProxyRatio_eq_one_of_condIndepGiven
    (hCI : CondIndepGiven μ W Z (fun ω ↦ (A ω, X ω))) (a : Bool) (x : 𝒳)
    (hposW : ∀ w, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    doubleProxyMinRatio μ W Z A X a x = 1 ∧ doubleProxyMaxRatio μ W Z A X a x = 1 := by
  have hrat : ∀ p : 𝒲 × 𝒵,
      condProbEvent μ {ω | W ω = p.1 ∧ Z ω = p.2} {ω | A ω = a ∧ X ω = x} /
        (condProbEvent μ {ω | W ω = p.1} {ω | A ω = a ∧ X ω = x} *
          condProbEvent μ {ω | Z ω = p.2} {ω | A ω = a ∧ X ω = x}) = 1 := fun ⟨w, z⟩ ↦ by
    have h := condProbEvent_inter_eq_mul_of_condIndepGiven hCI (a, x)
      (measurableSet_singleton w) (measurableSet_singleton z)
    rw [show {ω | (A ω, X ω) = (a, x)} = {ω | A ω = a ∧ X ω = x} by ext ω; simp,
      show W ⁻¹' {w} ∩ Z ⁻¹' {z} = {ω | W ω = w ∧ Z ω = z} by ext ω; simp,
      show W ⁻¹' {w} = {ω | W ω = w} by ext ω; simp,
      show Z ⁻¹' {z} = {ω | Z ω = z} by ext ω; simp] at h
    rw [h]; exact div_self (mul_pos (hposW w) (hposZ z)).ne'
  exact ⟨by simp [doubleProxyMinRatio_def, hrat], by simp [doubleProxyMaxRatio_def, hrat]⟩

/-- Unconfounded collapse of  under $W \perp\!\!\!\perp Z \mid (A, X)$:
both `doubleProxyCondLowerBound` and `doubleProxyCondUpperBound` equal
$\mathbb{E}[\mathbb{E}[Y \mid A = a, X] \mid A = 1 - a]$. -/
theorem doubleProxyCondBounds_eq_of_condIndepGiven [IsFiniteMeasure μ] [Finite 𝒳]
    (hCI : CondIndepGiven μ W Z (fun ω ↦ (A ω, X ω))) (a : Bool) (hA : Measurable A)
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hY_mem : ∀ ω, Y ω ∈ Set.Icc yMin yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    doubleProxyCondLowerBound μ Y W Z A X a yMin =
        condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} ∧
      doubleProxyCondUpperBound μ Y W Z A X a yMax =
        condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω})
          {ω | A ω = !a} := by
  have hrat := fun x ↦ doubleProxyRatio_eq_one_of_condIndepGiven hCI a x
    (fun w ↦ hposW w x) (fun z ↦ hposZ z x)
  have hbd := condExpEvent_bounds_of_mem_Icc (hA (measurableSet_singleton (!a))) hAna
    (integrable_comp_of_finite X hX fun x ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x})
    (fun ω _ ↦ condExpEvent_bounds_of_mem_Icc ((hA (measurableSet_singleton a)).inter (hX (X ω)))
      (measure_arm_stratum_ne_zero_of_posW (hposW (Classical.arbitrary 𝒲) (X ω)))
      (hY_int (X ω)) (fun ω' _ ↦ hY_mem ω'))
  rw [doubleProxyCondLowerBound_def, doubleProxyCondUpperBound_def]
  simp only [fun ω ↦ (hrat (X ω)).1, fun ω ↦ (hrat (X ω)).2, one_mul]
  exact ⟨max_eq_right hbd.1, min_eq_right hbd.2⟩

/-- Unconfounded collapse of the marginal two-proxy bounds under
$W \perp\!\!\!\perp Z \mid (A, X)$: combining `doubleProxyCondLowerBound` or
`doubleProxyCondUpperBound` with the observed arm
$\mathbb{E}[Y \mid A = a] p(A = a)$ recovers both the $g$-formula
$\mathbb{E}[\mathbb{E}[Y \mid A = a, X]]$ and the IPW formula
$\mathbb{E}[\frac{\mathbf{1}_{\{A = a\}}}{p(A = a \mid X)} Y]$. -/
theorem doubleProxyMarginalBounds_eq_gFormula_and_ipw_of_condIndepGiven [IsFiniteMeasure μ]
    [Finite 𝒳] (hCI : CondIndepGiven μ W Z (fun ω ↦ (A ω, X ω))) (a : Bool) (hA : Measurable A)
    (hY_int : Integrable Y μ) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hY_mem : ∀ ω, Y ω ∈ Set.Icc yMin yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hposZ : ∀ z x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) :
    doubleProxyCondLowerBound μ Y W Z A X a yMin * μ.real {ω | A ω = !a} +
        condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ ∧
    doubleProxyCondUpperBound μ Y W Z A X a yMax * μ.real {ω | A ω = !a} +
        condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ ∧
    doubleProxyCondLowerBound μ Y W Z A X a yMin * μ.real {ω | A ω = !a} +
        condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} =
      ∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
        condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ ∧
    doubleProxyCondUpperBound μ Y W Z A X a yMax * μ.real {ω | A ω = !a} +
        condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} =
      ∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
        condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ := by
  cases nonempty_fintype 𝒳
  have hA_a : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have hA_na : MeasurableSet {ω | A ω = !a} := hA (measurableSet_singleton (!a))
  have hCondMul :
      doubleProxyCondLowerBound μ Y W Z A X a yMin * μ.real {ω | A ω = !a} =
          condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω})
            {ω | A ω = !a} * μ.real {ω | A ω = !a} ∧
      doubleProxyCondUpperBound μ Y W Z A X a yMax * μ.real {ω | A ω = !a} =
          condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω})
            {ω | A ω = !a} * μ.real {ω | A ω = !a} := by
    by_cases hAna : μ {ω | A ω = !a} = 0
    · simp [measureReal_def, hAna]
    · have hc := doubleProxyCondBounds_eq_of_condIndepGiven hCI a hA
        (fun _ ↦ integrable_cond hY_int _) hX hAna hY_mem hposW hposZ
      rw [hc.1, hc.2]; exact ⟨rfl, rfl⟩
  have hgFormula :
      condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} *
          μ.real {ω | A ω = !a} + condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ := by
    rw [condExpEvent_comp_eq_sum μ X hX (fun x ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}),
      condExpEvent_eq_sum_fibers X hX hA_a (integrable_cond hY_int _),
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      integral_comp_eq_sum X hX (fun x ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x})]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have ha : {ω | A ω = a} ∩ {ω | X ω = x} = {ω | A ω = a ∧ X ω = x} := by ext ω; simp
    have hma := ha ▸ condProbEvent_mul_measureReal μ {ω | X ω = x} hA_a
    have hmna := (show {ω | A ω = !a} ∩ {ω | X ω = x} = {ω | A ω = !a ∧ X ω = x} by ext ω; simp) ▸
      condProbEvent_mul_measureReal μ {ω | X ω = x} hA_na
    have hpart : μ.real {ω | A ω = !a ∧ X ω = x} + μ.real {ω | A ω = a ∧ X ω = x} =
        μ.real {ω | X ω = x} := by
      have h1 := measureReal_eq_sum_fibers (μ := μ) A (fun b ↦ hA (measurableSet_singleton b))
        (hX x)
      simp_rw [show ∀ b, {ω | X ω = x} ∩ {ω | A ω = b} = {ω | A ω = b ∧ X ω = x} from
        fun b ↦ by ext ω; simp [and_comm]] at h1
      rw [h1]; cases a <;> simp [add_comm]
    rw [ha, mul_assoc, hmna, mul_assoc, hma, ← mul_add, hpart]
  have hipw :
      ∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
        condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ :=
    (integral_indicator_div_mul_eq_gFormula_form (fun x ↦ condProbEvent μ {ω' | A ω' = a}
      {ω' | X ω' = x}) a hA hY_int hX).trans (integral_congr_ae (Filter.Eventually.of_forall
      fun ω ↦ by
        dsimp only
        rw [div_self (condProbEvent_arm_given_X_ne_zero_of_posW (hX (X ω))
          (hposW (Classical.arbitrary 𝒲) (X ω))), one_mul]))
  rw [hCondMul.1, hCondMul.2, hgFormula, hipw]
  exact ⟨rfl, rfl, rfl, rfl⟩

end UnconfoundedCollapse

end DoubleInvalidProxies

end
end Papers.arxiv_2304_04374
