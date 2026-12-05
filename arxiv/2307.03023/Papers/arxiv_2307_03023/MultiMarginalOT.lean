module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Multi-Marginal Optimal Transport, Primal Attainment, and Weak Duality

This module formalizes the unregularized and entropy-regularized multi-marginal optimal
transport objective values (`motZero`, `motEps`), primal attainment (`exists_isMinOn_motZero`,
`exists_isMinOn_motZero_of_continuousOn`), cost-shift and support-restriction invariances,
the global and subset-restricted Kantorovich duals (`IsDualFeasible`, `IsDualFeasibleOn`,
`dualValue`, `motDual`, `motDualOn`, `dualityGap`), weak duality (`motDual_le_motZero`,
`motDualOn_le_motZero`), and complementary slackness (`ae_dualityGap_eq_zero`,
`eqOn_support_dualityGap_zero`, and their subset-restricted counterparts) from Section 2 of
Nenna and Pegon (2024, `arXiv:2307.03023v1`), formalized under standard Lean axioms. Strong
Kantorovich duality and continuous $c$-conjugate potentials appear in
`Papers.«arxiv-2307.03023».KantorovichDuality`.

## Main Definitions

* `Papers.«arxiv-2307.03023».motZero`: the unregularized multi-marginal optimal transport value.
* `Papers.«arxiv-2307.03023».motEps`: the entropy-regularized multi-marginal optimal transport
  value.
* `Papers.«arxiv-2307.03023».IsDualFeasible`, `Papers.«arxiv-2307.03023».IsDualFeasibleOn`,
  `Papers.«arxiv-2307.03023».dualValue`, `Papers.«arxiv-2307.03023».motDual`,
  `Papers.«arxiv-2307.03023».motDualOn`: the unregularized Kantorovich dual formulations.
* `Papers.«arxiv-2307.03023».dualityGap`: the primal-dual slackness gap $c - \bigoplus_i \phi_i$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

/-! ### Unregularized and Entropic Multi-Marginal Optimal Transport Values -/

section Primal

variable {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]

/-- The unregularized multi-marginal optimal transport value `MOT_0`. -/
def motZero (c : (∀ i, X i) → ℝ) (μ : ∀ i, Measure (X i)) : ℝ :=
  sInf {v : ℝ | ∃ γ : Measure (∀ i, X i),
    TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}

/-- Definitional unfolding of `motZero`. -/
theorem motZero_def (c : (∀ i, X i) → ℝ) (μ : ∀ i, Measure (X i)) :
    motZero c μ = sInf {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ} :=
  rfl

/-- The entropy-regularized multi-marginal optimal transport value `MOT_ε`.
For `ε ≤ 0`, it agrees with `motZero c μ`. -/
def motEps (c : (∀ i, X i) → ℝ) (ε : ℝ) (μ : ∀ i, Measure (X i)) : ℝ :=
  if ε ≤ 0 then motZero c μ
  else sInf {v : ℝ | ∃ γ : Measure (∀ i, X i),
    TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
    InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
    v = ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal}

/-- Definitional unfolding of `motEps` for `ε ≤ 0`. -/
@[simp]
theorem motEps_of_nonpos {c : (∀ i, X i) → ℝ} {ε : ℝ} (hε : ε ≤ 0)
    (μ : ∀ i, Measure (X i)) :
    motEps c ε μ = motZero c μ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hε h

/-- At `ε = 0`, `motEps` reduces to `motZero`. -/
theorem motEps_zero (c : (∀ i, X i) → ℝ) (μ : ∀ i, Measure (X i)) :
    motEps c 0 μ = motZero c μ :=
  motEps_of_nonpos le_rfl μ

/-- Definitional unfolding of `motEps` for `0 < ε`. -/
theorem motEps_of_pos {c : (∀ i, X i) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (μ : ∀ i, Measure (X i)) :
    motEps c ε μ = sInf {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
      InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
      v = ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal} :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hε)

/-- For a nonnegative cost, `motZero c μ` is nonnegative. -/
theorem motZero_nonneg {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    (μ : ∀ i, Measure (X i)) :
    0 ≤ motZero c μ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, _, rfl⟩
  exact integral_nonneg hc0

/-- Any integrable multi-marginal coupling gives an upper bound on `motZero`. -/
theorem motZero_le_integral {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hint : Integrable c γ) :
    motZero c μ ≤ ∫ x, c x ∂γ := by
  refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, hint, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact integral_nonneg hc0

/-- The independent product coupling gives an upper bound on `motZero`. -/
theorem motZero_le_integral_pi {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint : Integrable c (Measure.pi μ)) :
    motZero c μ ≤ ∫ x, c x ∂Measure.pi μ :=
  motZero_le_integral hc0 (TauCeti.Measure.isMultiCoupling_pi μ) hint

/-- For `0 ≤ ε` and a nonnegative cost, `motEps c ε μ` is nonnegative. -/
theorem motEps_nonneg {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 ≤ ε) (μ : ∀ i, Measure (X i)) :
    0 ≤ motEps c ε μ := by
  rcases hε.eq_or_lt with rfl | hε
  · rw [motEps_zero]; exact motZero_nonneg hc0 μ
  · rw [motEps_of_pos hε]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨_, _, _, _, rfl⟩
    exact add_nonneg (integral_nonneg hc0) (mul_nonneg hε.le ENNReal.toReal_nonneg)

/-- Any coupling with finite relative entropy against `Measure.pi μ` bounds `motEps`. -/
theorem motEps_le_of_isMultiCoupling {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 ≤ ε) {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hint : Integrable c γ)
    (hkl : InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤) :
    motEps c ε μ ≤ ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal := by
  rcases hε.eq_or_lt with rfl | hε
  · rw [motEps_zero, zero_mul, add_zero]; exact motZero_le_integral hc0 hγ hint
  · rw [motEps_of_pos hε]
    refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, hint, hkl, rfl⟩
    rintro _ ⟨_, -, -, -, rfl⟩
    exact add_nonneg (integral_nonneg hc0) (mul_nonneg hε.le ENNReal.toReal_nonneg)

/-- The independent product coupling gives an upper bound on `motEps`. -/
theorem motEps_le_integral_pi {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 ≤ ε) {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint : Integrable c (Measure.pi μ)) :
    motEps c ε μ ≤ ∫ x, c x ∂Measure.pi μ := by
  have hkl : InformationTheory.klDiv (Measure.pi μ) (Measure.pi μ) ≠ ⊤ := by simp
  simpa using motEps_le_of_isMultiCoupling hc0 hε (TauCeti.Measure.isMultiCoupling_pi μ) hint hkl

/-- Entropic regularization increases the transport cost: `motZero c μ ≤ motEps c ε μ`
for `0 ≤ ε`. -/
theorem motZero_le_motEps {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {ε : ℝ} (hε : 0 ≤ ε) {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint : Integrable c (Measure.pi μ)) :
    motZero c μ ≤ motEps c ε μ := by
  rcases hε.eq_or_lt with rfl | hε
  · rw [motEps_zero]
  · rw [motEps_of_pos hε]
    refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ,
      TauCeti.Measure.isMultiCoupling_pi μ, hint, by simp, by simp⟩ ?_
    rintro _ ⟨γ, hγ, hintγ, -, rfl⟩
    exact (motZero_le_integral hc0 hγ hintγ).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le ENNReal.toReal_nonneg))

end Primal

/-! ### Cost Shift and Support Restriction -/

section CostShiftAndRestriction

variable {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]

private theorem sInf_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) (a : ℝ) :
    sInf {w : ℝ | ∃ v ∈ S, w = v + a} = sInf S + a := by
  obtain ⟨b, hb⟩ := hbdd
  have hne' : {w : ℝ | ∃ v ∈ S, w = v + a}.Nonempty := by
    rcases hne with ⟨v, hv⟩
    exact ⟨v + a, v, hv, rfl⟩
  have hbdd' : BddBelow {w : ℝ | ∃ v ∈ S, w = v + a} :=
    ⟨b + a, by rintro _ ⟨v, hv, rfl⟩; linarith [hb hv]⟩
  have h1 : sInf {w : ℝ | ∃ v ∈ S, w = v + a} - a ≤ sInf S :=
    le_csInf hne fun v hv ↦ sub_le_iff_le_add.2 (csInf_le hbdd' ⟨v, hv, rfl⟩)
  have h2 : sInf S + a ≤ sInf {w : ℝ | ∃ v ∈ S, w = v + a} :=
    le_csInf hne' fun w ⟨v, hv, hw⟩ ↦ by subst hw; linarith [csInf_le ⟨b, hb⟩ hv]
  linarith

private theorem integrable_add_const_iff {α : Type*} [MeasurableSpace α]
    {γ : Measure α} [IsFiniteMeasure γ] {f : α → ℝ} (a : ℝ) :
    Integrable (fun x ↦ f x + a) γ ↔ Integrable f γ :=
  ⟨fun h ↦ (h.sub (integrable_const a)).congr
    (Filter.Eventually.of_forall fun x ↦ add_sub_cancel_right (f x) a),
   fun h ↦ h.add (integrable_const a)⟩

private theorem integral_add_const_prob {α : Type*} [MeasurableSpace α]
    {γ : Measure α} [IsProbabilityMeasure γ] {f : α → ℝ} (hf : Integrable f γ) (a : ℝ) :
    ∫ x, (f x + a) ∂γ = ∫ x, f x ∂γ + a := by
  rw [integral_add hf (integrable_const a), integral_const]
  simp

/-- Any multi-marginal coupling assigns measure zero to the complement of `Set.univ.pi K`
when each marginal `μ i` concentrates on `K i`. -/
theorem measure_compl_univ_pi_eq_zero_of_isMultiCoupling {μ : ∀ i, Measure (X i)}
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    {K : ∀ i, Set (X i)} (hKm : ∀ i, MeasurableSet (K i))
    (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    γ (Set.univ.pi K)ᶜ = 0 := by
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i, Function.eval i ⁻¹' (K i)ᶜ := fun x hx ↦ by
    simpa only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall,
      Set.mem_iUnion, Set.mem_preimage] using hx
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i) (hKm i).compl, hγ.marginal_eq i]
  exact hμK i

/-- Any multi-marginal coupling is supported `γ`-almost everywhere on `Set.univ.pi K`
when each marginal `μ i` concentrates on `K i`. -/
theorem ae_mem_univ_pi_of_isMultiCoupling {μ : ∀ i, Measure (X i)}
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    {K : ∀ i, Set (X i)} (hKm : ∀ i, MeasurableSet (K i))
    (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    ∀ᵐ x ∂γ, x ∈ Set.univ.pi K :=
  ae_iff.2 (measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ hKm hμK)

private theorem eqOn_integrable_and_integral {K : ∀ i, Set (X i)}
    (hKm : ∀ i, MeasurableSet (K i)) {μ : ∀ i, Measure (X i)} (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c c' : (∀ i, X i) → ℝ} (hcc' : Set.EqOn c c' (Set.univ.pi K))
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    (Integrable c γ ↔ Integrable c' γ) ∧ ∫ x, c x ∂γ = ∫ x, c' x ∂γ := by
  have hae : c =ᵐ[γ] c' :=
    (ae_mem_univ_pi_of_isMultiCoupling hγ hKm hμK).mono fun x hx ↦ hcc' hx
  exact ⟨integrable_congr hae, integral_congr_ae hae⟩

/-- Modifying `c` outside `Set.univ.pi K` leaves `motZero` invariant when `μ i (K i)ᶜ = 0`. -/
theorem eqOn_motZero {K : ∀ i, Set (X i)} (hKm : ∀ i, MeasurableSet (K i))
    {μ : ∀ i, Measure (X i)} (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c c' : (∀ i, X i) → ℝ} (hcc' : Set.EqOn c c' (Set.univ.pi K)) :
    motZero c μ = motZero c' μ := by
  simp only [motZero_def]; congr 1; ext v
  constructor <;> rintro ⟨γ, hγ, hint, rfl⟩ <;>
    have ⟨hi, he⟩ := eqOn_integrable_and_integral hKm hμK hcc' hγ
  · exact ⟨γ, hγ, hi.1 hint, he⟩
  · exact ⟨γ, hγ, hi.2 hint, he.symm⟩

/-- Modifying `c` outside `Set.univ.pi K` leaves `motEps` invariant when `μ i (K i)ᶜ = 0`. -/
theorem eqOn_motEps {K : ∀ i, Set (X i)} (hKm : ∀ i, MeasurableSet (K i))
    {μ : ∀ i, Measure (X i)} (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c c' : (∀ i, X i) → ℝ} (hcc' : Set.EqOn c c' (Set.univ.pi K)) (ε : ℝ) :
    motEps c ε μ = motEps c' ε μ := by
  by_cases hε : ε ≤ 0
  · rw [motEps_of_nonpos hε, motEps_of_nonpos hε]; exact eqOn_motZero hKm hμK hcc'
  · have hε_pos : 0 < ε := not_le.1 hε
    rw [motEps_of_pos hε_pos, motEps_of_pos hε_pos]; congr 1; ext v
    constructor <;> rintro ⟨γ, hγ, hint, hkl, rfl⟩ <;>
      have ⟨hi, he⟩ := eqOn_integrable_and_integral hKm hμK hcc' hγ
    · exact ⟨γ, hγ, hi.1 hint, hkl, by rw [he]⟩
    · exact ⟨γ, hγ, hi.2 hint, hkl, by rw [he]⟩

/-- Nonnegativity of `motZero` when `c` is nonnegative on `Set.univ.pi K`. -/
theorem motZero_nonneg_of_nonnegOn {K : ∀ i, Set (X i)} (hKm : ∀ i, MeasurableSet (K i))
    {μ : ∀ i, Measure (X i)} (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc0 : ∀ x ∈ Set.univ.pi K, 0 ≤ c x) :
    0 ≤ motZero c μ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨γ, hγ, -, rfl⟩
  exact integral_nonneg_of_ae
    ((ae_mem_univ_pi_of_isMultiCoupling hγ hKm hμK).mono fun x hx ↦ hc0 x hx)

/-- Nonnegativity of `motEps` when `0 ≤ ε` and `c` is nonnegative on `Set.univ.pi K`. -/
theorem motEps_nonneg_of_nonnegOn {K : ∀ i, Set (X i)} (hKm : ∀ i, MeasurableSet (K i))
    {μ : ∀ i, Measure (X i)} (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc0 : ∀ x ∈ Set.univ.pi K, 0 ≤ c x) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ motEps c ε μ := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [motEps_zero]; exact motZero_nonneg_of_nonnegOn hKm hμK hc0
  · rw [motEps_of_pos hε_pos]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨γ, hγ, -, -, rfl⟩
    have hint_nn : 0 ≤ ∫ x, c x ∂γ := integral_nonneg_of_ae
      ((ae_mem_univ_pi_of_isMultiCoupling hγ hKm hμK).mono fun x hx ↦ hc0 x hx)
    exact add_nonneg hint_nn (mul_nonneg hε_pos.le ENNReal.toReal_nonneg)

/-- Adding a constant `a` to the cost shifts `motZero c μ` by `a`. -/
theorem motZero_add_const [NeZero m] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {c : (∀ i, X i) → ℝ}
    (hne : ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ})
    (a : ℝ) :
    motZero (fun x ↦ c x + a) μ = motZero c μ + a := by
  let S : Set ℝ := {v : ℝ | ∃ γ : Measure (∀ i, X i),
    TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}
  have hneS : S.Nonempty := let ⟨γ, hγ, h⟩ := hne; ⟨∫ x, c x ∂γ, γ, hγ, h, rfl⟩
  have hset : {v : ℝ | ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable (fun x ↦ c x + a) γ ∧ v = ∫ x, (c x + a) ∂γ} =
      {w : ℝ | ∃ v ∈ S, w = v + a} := by
    ext w; constructor
    · rintro ⟨γ, hγ, hint, rfl⟩
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
      have hcf : Integrable c γ := (integrable_add_const_iff a).1 hint
      exact ⟨∫ x, c x ∂γ, ⟨γ, hγ, hcf, rfl⟩, integral_add_const_prob hcf a⟩
    · rintro ⟨_, ⟨γ, hγ, hcf, rfl⟩, rfl⟩
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
      exact ⟨γ, hγ, (integrable_add_const_iff a).2 hcf, (integral_add_const_prob hcf a).symm⟩
  rw [motZero_def, motZero_def, hset]; exact sInf_add_const hneS hbdd a

/-- Adding a constant `a` to the cost shifts `motEps c ε μ` by `a` when `0 < ε`. -/
theorem motEps_add_const_of_pos [NeZero m] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {c : (∀ i, X i) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable c γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
      InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
      v = ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal})
    (a : ℝ) :
    motEps (fun x ↦ c x + a) ε μ = motEps c ε μ + a := by
  let S : Set ℝ := {v : ℝ | ∃ γ : Measure (∀ i, X i),
    TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
    InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
    v = ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal}
  have hneS : S.Nonempty := let ⟨γ, hγ, h, hkl⟩ := hne
    ⟨∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal, γ, hγ, h, hkl, rfl⟩
  have hset : {v : ℝ | ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable (fun x ↦ c x + a) γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
      v = ∫ x, (c x + a) ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal} =
      {w : ℝ | ∃ v ∈ S, w = v + a} := by
    ext w; constructor
    · rintro ⟨γ, hγ, hint, hkl, rfl⟩
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
      have hcf : Integrable c γ := (integrable_add_const_iff a).1 hint
      exact ⟨_, ⟨γ, hγ, hcf, hkl, rfl⟩, by rw [integral_add_const_prob hcf a]; ring⟩
    · rintro ⟨_, ⟨γ, hγ, hcf, hkl, rfl⟩, rfl⟩
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
      exact ⟨γ, hγ, (integrable_add_const_iff a).2 hcf, hkl,
        by rw [integral_add_const_prob hcf a]; ring⟩
  rw [motEps_of_pos hε, motEps_of_pos hε, hset]; exact sInf_add_const hneS hbdd a

/-- Adding a constant `a` to the cost shifts `motEps c ε μ` by `a` for any `0 ≤ ε`
when the unregularized transport cost set is bounded below. -/
theorem motEps_add_const [NeZero m] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {c : (∀ i, X i) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable c γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ})
    (a : ℝ) :
    motEps (fun x ↦ c x + a) ε μ = motEps c ε μ + a := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [motEps_zero, motEps_zero]
    exact motZero_add_const ⟨hne.choose, hne.choose_spec.1, hne.choose_spec.2.1⟩ hbdd a
  · obtain ⟨b, hb⟩ := hbdd
    refine motEps_add_const_of_pos hε_pos hne ⟨b, ?_⟩ a
    rintro _ ⟨γ, hγ, hint, -, rfl⟩
    exact (hb ⟨γ, hγ, hint, rfl⟩).trans
      (le_add_of_nonneg_right (mul_nonneg hε_pos.le ENNReal.toReal_nonneg))

end CostShiftAndRestriction

/-! ### Primal Attainment -/

section Attainment

private theorem exists_abs_bound_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : Y → ℝ} (hf : Continuous f) : ∃ B, ∀ y, |f y| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun y ↦ by simpa using hB y (Set.mem_univ y)⟩

private theorem continuous_integrable_of_compactSpace {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem map_comap_subtype_eq_of_null_compl {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (K : Set X)
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) :
    (μ.comap (Subtype.val : K → X)).map Subtype.val = μ := by
  rw [map_comap_subtype_coe hK.measurableSet, Measure.restrict_eq_self_of_ae_mem hμK]

private theorem isProbabilityMeasure_comap_subtype {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (K : Set X) (hK : IsCompact K) (hμK : μ Kᶜ = 0) :
    IsProbabilityMeasure (μ.comap (Subtype.val : K → X)) where
  measure_univ := by
    have h1 : ((μ.comap (Subtype.val : K → X)).map Subtype.val) Set.univ = 1 := by
      rw [map_comap_subtype_eq_of_null_compl K hK hμK, measure_univ]
    rwa [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ] at h1

private def subtypePiEmb {m : ℕ} {X : Fin m → Type*} (K : ∀ i, Set (X i))
    (y : ∀ i, K i) (i : Fin m) : X i :=
  (y i : X i)

private theorem continuous_subtypePiEmb {m : ℕ} {X : Fin m → Type*}
    [∀ i, TopologicalSpace (X i)] (K : ∀ i, Set (X i)) :
    Continuous (subtypePiEmb K) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)

private theorem range_subtypePiEmb {m : ℕ} {X : Fin m → Type*} (K : ∀ i, Set (X i)) :
    Set.range (subtypePiEmb K) = Set.univ.pi K := by
  ext x
  simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun ⟨y, hy⟩ i ↦ hy ▸ (y i).2, fun hx ↦ ⟨fun i ↦ ⟨x i, hx i⟩, rfl⟩⟩

private theorem measurableEmbedding_subtypePiEmb {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) :
    MeasurableEmbedding (subtypePiEmb K) where
  injective _ _ h := funext fun i ↦ Subtype.ext (congr_fun h i)
  measurable := Measurable.of_eval fun i ↦
    continuous_subtype_val.measurable.comp (measurable_pi_apply i)
  measurableSet_image' := by
    let C : Set (Set (∀ i, K i)) :=
      {S | ∃ t : ∀ i, Set (K i), (∀ i, MeasurableSet (t i)) ∧ S = Set.univ.pi t}
    have hpi_sys : IsPiSystem C := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ -
      refine ⟨fun i ↦ t₁ i ∩ t₂ i, fun i ↦ (ht₁ i).inter (ht₂ i), ?_⟩
      ext y; simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_inter_iff]
      exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    have hgen : (inferInstance : MeasurableSpace (∀ i, K i)) = MeasurableSpace.generateFrom C := by
      refine le_antisymm (iSup_le fun i s hs ↦ ?_)
        (MeasurableSpace.generateFrom_le fun S hS ↦ by
          rcases hS with ⟨t, ht, rfl⟩; exact MeasurableSet.univ_pi ht)
      rcases hs with ⟨A, hA, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) i A,
        fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using hA
          · simp [hji], ?_⟩
      ext y; simp only [Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun hy j ↦ ?_, fun h ↦ by simpa using h i⟩
      by_cases hji : j = i
      · subst hji; simpa using hy
      · simp [hji]
    intro s hs
    refine MeasurableSpace.induction_on_inter hgen hpi_sys (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨t, ht, rfl⟩
      have himg : subtypePiEmb K '' Set.univ.pi t =
          Set.univ.pi (fun i ↦ (Subtype.val : K i → X i) '' t i) := by
        ext x; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
        constructor
        · rintro ⟨y, hy, rfl⟩ i; exact ⟨y i, hy i, rfl⟩
        · intro hx; choose y hy1 hy2 using hx; exact ⟨y, hy1, funext hy2⟩
      rw [himg]
      exact MeasurableSet.univ_pi fun i ↦
        (MeasurableEmbedding.subtype_coe (hK i).measurableSet).measurableSet_image.2 (ht i)
    · intro t _ ih
      have hinj : Function.Injective (subtypePiEmb K) :=
        fun _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i)
      rw [Set.image_compl_eq_range_sdiff_image hinj, range_subtypePiEmb]
      exact (MeasurableSet.univ_pi fun i ↦ (hK i).measurableSet).diff ih
    · intro f _ _ ih; rw [Set.image_iUnion]; exact MeasurableSet.iUnion ih

private theorem isMultiCoupling_compl_univ_pi_eq_zero {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {K : ∀ i, Set (X i)}
    (hKm : ∀ i, MeasurableSet (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    γ (Set.univ.pi K)ᶜ = 0 :=
  measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ hKm hμK

private theorem isMultiCoupling_map_subtypePiEmb {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    (hμK : ∀ i, μ i (K i)ᶜ = 0) {γK : Measure (∀ i, K i)}
    (hγK : TauCeti.Measure.IsMultiCoupling γK fun i ↦ (μ i).comap (Subtype.val : K i → X i)) :
    TauCeti.Measure.IsMultiCoupling (γK.map (subtypePiEmb K)) μ := by
  refine ⟨fun i ↦ ?_⟩
  rw [Measure.map_map (measurable_pi_apply i) (measurableEmbedding_subtypePiEmb hK).measurable,
    show Function.eval i ∘ subtypePiEmb K = (Subtype.val : K i → X i) ∘ Function.eval i from rfl,
    ← Measure.map_map continuous_subtype_val.measurable (measurable_pi_apply i),
    hγK.marginal_eq i, map_comap_subtype_eq_of_null_compl (K i) (hK i) (hμK i)]

private theorem map_pi_comap_subtype {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    (Measure.pi fun i ↦ (μ i).comap (Subtype.val : K i → X i)).map (subtypePiEmb K) =
      Measure.pi μ := by
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProbabilityMeasure_comap_subtype (K i) (hK i) (hμK i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurableEmbedding_subtypePiEmb hK).measurable (MeasurableSet.univ_pi hs),
    show subtypePiEmb K ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ (Subtype.val : K i → X i) ⁻¹' s i) by ext y; simp [subtypePiEmb],
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply continuous_subtype_val.measurable (hs i),
    map_comap_subtype_eq_of_null_compl (K i) (hK i) (hμK i)]

/-- Primal attainment for tight probability measures on second-countable metric spaces
when the continuous nonnegative cost is bounded above. -/
theorem exists_isMinOn_motZero_of_isTight {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, IsTightMeasureSet {μ i})
    {c : (∀ i, X i) → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    {M : ℝ} (hcM : ∀ x, c x ≤ M) :
    ∃ γ₀ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ₀ μ ∧ Integrable c γ₀ ∧
      ∫ x, c x ∂γ₀ = motZero c μ := by
  let cenn : (∀ i, X i) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (c x)
  obtain ⟨γ₀, hγ₀, hmin⟩ := TauCeti.exists_isMultiCoupling_isMinOn_lintegral hμ
    (ENNReal.continuous_ofReal.comp hc).lowerSemicontinuous
  have hint : ∀ {γ : Measure (∀ i, X i)}, TauCeti.Measure.IsMultiCoupling γ μ →
      Integrable c γ := fun {γ} hγ ↦ by
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
    exact Integrable.of_bound hc.aestronglyMeasurable (max 0 M) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 x)]; exact (hcM x).trans (le_max_right 0 M))
  refine ⟨γ₀, hγ₀, hint hγ₀, le_antisymm ?_ (motZero_le_integral hc0 hγ₀ (hint hγ₀))⟩
  refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ,
    TauCeti.Measure.isMultiCoupling_pi μ, hint (TauCeti.Measure.isMultiCoupling_pi μ), rfl⟩ ?_
  rintro v ⟨γ, hγ, hintγ, rfl⟩
  have hle : ∫⁻ x, cenn x ∂γ₀ ≤ ∫⁻ x, cenn x ∂γ := hmin hγ
  rwa [← ofReal_integral_eq_lintegral_ofReal (hint hγ₀) (ae_of_all _ hc0),
    ← ofReal_integral_eq_lintegral_ofReal hintγ (ae_of_all _ hc0),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hc0)] at hle

private theorem motZero_comap_subtype_eq {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x) :
    motZero (c ∘ subtypePiEmb K) (fun i ↦ (μ i).comap (Subtype.val : K i → X i)) =
      motZero c μ := by
  have : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProbabilityMeasure_comap_subtype (K i) (hK i) (hμK i)
  let ν : ∀ i, Measure (K i) := fun i ↦ (μ i).comap (Subtype.val : K i → X i)
  let emb := subtypePiEmb K
  have hemb_meas := measurableEmbedding_subtypePiEmb hK
  let cK : (∀ i, K i) → ℝ := c ∘ emb
  have hcK : Continuous cK := hc.comp (continuous_subtypePiEmb K)
  obtain ⟨M, hM⟩ := exists_abs_bound_of_continuous hcK
  have hint_pi_ν : Integrable cK (Measure.pi ν) :=
    Integrable.of_bound hcK.aestronglyMeasurable (max 0 M) (ae_of_all _ fun y ↦ by
      change |c (emb y)| ≤ max 0 M
      rw [abs_of_nonneg (hc0 (emb y))]
      exact ((le_abs_self _).trans (hM y)).trans (le_max_right 0 M))
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ,
      TauCeti.Measure.isMultiCoupling_pi μ,
      by rw [← map_pi_comap_subtype hK hμK]; exact hemb_meas.integrable_map_iff.2 hint_pi_ν,
      rfl⟩ ?_
    rintro v ⟨γ', hγ', hintγ', rfl⟩
    have hγ'K := isMultiCoupling_compl_univ_pi_eq_zero hγ' (fun i ↦ (hK i).measurableSet) hμK
    let γ'K : Measure (∀ i, K i) := γ'.comap emb
    have hγ'K_map : γ'K.map emb = γ' := by
      rw [hemb_meas.map_comap, range_subtypePiEmb,
        Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hγ'K)]
    have hγ'K_coup : TauCeti.Measure.IsMultiCoupling γ'K ν := by
      refine ⟨fun i ↦ (MeasurableEmbedding.subtype_coe (hK i).measurableSet).map_injective ?_⟩
      rw [Measure.map_map continuous_subtype_val.measurable (measurable_pi_apply i),
        show (Subtype.val : K i → X i) ∘ Function.eval i = Function.eval i ∘ emb from rfl,
        ← Measure.map_map (measurable_pi_apply i) hemb_meas.measurable,
        hγ'K_map, hγ'.marginal_eq i, map_comap_subtype_eq_of_null_compl (K i) (hK i) (hμK i)]
    calc motZero cK ν ≤ ∫ y, cK y ∂γ'K := motZero_le_integral (fun y ↦ hc0 (emb y))
          hγ'K_coup (hemb_meas.integrable_map_iff.1 (by rwa [hγ'K_map]))
      _ = ∫ x, c x ∂γ' := by rw [← hγ'K_map, hemb_meas.integral_map c]; rfl
  · refine le_csInf ⟨∫ y, cK y ∂Measure.pi ν, Measure.pi ν,
      TauCeti.Measure.isMultiCoupling_pi ν, hint_pi_ν, rfl⟩ ?_
    rintro v ⟨γK, hγK, hintK, rfl⟩
    calc motZero c μ ≤ ∫ x, c x ∂(γK.map emb) := motZero_le_integral hc0
          (isMultiCoupling_map_subtypePiEmb hK hμK hγK) (hemb_meas.integrable_map_iff.2 hintK)
      _ = ∫ y, cK y ∂γK := hemb_meas.integral_map c

/-- Primal attainment when each marginal `μ i` is supported on a compact set `K i`:
there exists an optimal multi-marginal coupling `γ₀` concentrated on `Set.univ.pi K`
with `∫ x, c x ∂γ₀ = motZero c μ`. -/
theorem exists_isMinOn_motZero {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x) :
    ∃ γ₀ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ₀ μ ∧ γ₀ (Set.univ.pi K)ᶜ = 0 ∧
      Integrable c γ₀ ∧ ∫ x, c x ∂γ₀ = motZero c μ := by
  have : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProbabilityMeasure_comap_subtype (K i) (hK i) (hμK i)
  let ν : ∀ i, Measure (K i) := fun i ↦ (μ i).comap (Subtype.val : K i → X i)
  have hν_tight : ∀ i, IsTightMeasureSet {ν i} := fun i ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun _ _ ↦
      ⟨Set.univ, isCompact_univ, by simp⟩
  let emb := subtypePiEmb K
  have hemb_meas := measurableEmbedding_subtypePiEmb hK
  let cK : (∀ i, K i) → ℝ := c ∘ emb
  have hcK : Continuous cK := hc.comp (continuous_subtypePiEmb K)
  obtain ⟨M, hM⟩ := exists_abs_bound_of_continuous hcK
  obtain ⟨γK, hγK, hintK, hminK⟩ := exists_isMinOn_motZero_of_isTight hν_tight hcK
    (fun y ↦ hc0 (emb y)) (fun y ↦ (le_abs_self _).trans (hM y))
  have hγ₀K : (γK.map emb) (Set.univ.pi K)ᶜ = 0 := by
    rw [Measure.map_apply hemb_meas.measurable
      (MeasurableSet.univ_pi fun i ↦ (hK i).measurableSet).compl, ← range_subtypePiEmb]
    simp
  refine ⟨γK.map emb, isMultiCoupling_map_subtypePiEmb hK hμK hγK, hγ₀K,
    hemb_meas.integrable_map_iff.2 hintK, ?_⟩
  rw [hemb_meas.integral_map c]
  exact hminK.trans (motZero_comap_subtype_eq hK hμK hc hc0)

end Attainment

/-! ### Compact-Support Extensions and Continuous-On Primal Bounds -/

section CompactSupportPrimal

/-- Any cost `c` continuous on a compact product `Set.univ.pi K` admits a global bounded,
nonnegative continuous extension `c_ext` agreeing with `c + M` on `Set.univ.pi K` (`0 ≤ M`). -/
theorem exists_continuous_nonneg_extension_of_continuousOn {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    ∃ (c_ext : (∀ i, X i) → ℝ) (M : ℝ),
      0 ≤ M ∧ Continuous c_ext ∧ (∀ x, 0 ≤ c_ext x) ∧
      (∃ B, ∀ x, |c_ext x| ≤ B) ∧ (∀ x ∈ Set.univ.pi K, c_ext x = c x + M) := by
  have hKpi : IsCompact (Set.univ.pi K) := isCompact_univ_pi hK
  obtain ⟨B, hB⟩ := hKpi.exists_bound_of_continuousOn hc
  let M : ℝ := max 0 B
  have hcM_nn : ∀ x ∈ Set.univ.pi K, 0 ≤ c x + M := fun x hx ↦ by
    have hBx : |c x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
    linarith [neg_abs_le (c x), le_max_right 0 B]
  have hcont_f₀ : Continuous (fun y : Set.univ.pi K ↦ c y.1 + M) :=
    (continuousOn_iff_continuous_domRestrict.1 hc).add continuous_const
  have : CompactSpace (Set.univ.pi K) := isCompact_iff_compactSpace.1 hKpi
  let f : BoundedContinuousFunction (Set.univ.pi K) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hcont_f₀⟩
  obtain ⟨g_ext, -, hg_eq⟩ :=
    f.exists_extension_norm_eq_of_isClosedEmbedding hKpi.isClosed.isClosedEmbedding_subtypeVal
  refine ⟨fun x ↦ max 0 (g_ext x), M, le_max_left 0 B, continuous_const.max g_ext.continuous,
    fun x ↦ le_max_left 0 (g_ext x), ⟨‖g_ext‖, fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [abs_of_nonneg (le_max_left 0 (g_ext x))]
    exact max_le (norm_nonneg g_ext) ((le_abs_self _).trans (g_ext.norm_coe_le_norm x))
  · have hgx : g_ext x = c x + M := by
      simpa [f, BoundedContinuousFunction.mkOfCompact_apply] using congr_fun hg_eq ⟨x, hx⟩
    dsimp only; rw [hgx, max_eq_right (hcM_nn x hx)]

/-- Any multi-marginal coupling concentrated on a compact product `Set.univ.pi K` integrates
any cost `c` that is continuous on `Set.univ.pi K`. -/
theorem integrable_of_continuousOn_support {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    Integrable c γ := by
  have : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hγK : γ (Set.univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ (fun i ↦ (hK i).measurableSet) hμK
  let emb := subtypePiEmb K
  have hemb := measurableEmbedding_subtypePiEmb hK
  have hmap : (γ.comap emb).map emb = γ := by
    rw [hemb.map_comap, range_subtypePiEmb, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hγK)]
  have hfin : IsFiniteMeasure (γ.comap emb) := ⟨by
    have h1 : ((γ.comap emb).map emb) Set.univ = 1 := by rw [hmap, measure_univ]
    rw [Measure.map_apply hemb.measurable MeasurableSet.univ, Set.preimage_univ] at h1
    simp [h1]⟩
  rw [← hmap, hemb.integrable_map_iff]
  exact continuous_integrable_of_compactSpace ((continuousOn_iff_continuous_domRestrict.1 hc).comp
    ((continuous_subtypePiEmb K).subtype_mk fun y i _ ↦ (y i).2))

/-- When `c` is continuous on compact support `Set.univ.pi K`, the `motZero` cost set is
bounded below. -/
theorem bddBelow_motZero_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ} := by
  obtain ⟨B, hB⟩ := (isCompact_univ_pi hK).exists_bound_of_continuousOn hc
  refine ⟨-B, ?_⟩
  rintro _ ⟨γ, hγ, hint, rfl⟩
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hae : ∀ᵐ x ∂γ, -B ≤ c x :=
    (ae_mem_univ_pi_of_isMultiCoupling hγ (fun i ↦ (hK i).measurableSet) hμK).mono fun x hx ↦ by
      have hBx : |c x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
      linarith [neg_abs_le (c x)]
  calc -B = ∫ _, (-B) ∂γ := by simp
    _ ≤ ∫ x, c x ∂γ := integral_mono_ae (integrable_const _) hint hae

/-- Any coupling bounds `motZero` from above when `c` is `ContinuousOn` a compact support. -/
theorem motZero_le_integral_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    motZero c μ ≤ ∫ x, c x ∂γ :=
  csInf_le (bddBelow_motZero_of_continuousOn hK hμK hc)
    ⟨γ, hγ, integrable_of_continuousOn_support hK hμK hc hγ, rfl⟩

/-- Any coupling with finite relative entropy bounds `motEps` when `c` is `ContinuousOn` a
compact support. -/
theorem motEps_le_of_isMultiCoupling_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hkl : InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤) :
    motEps c ε μ ≤ ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [motEps_zero, zero_mul, add_zero]
    exact motZero_le_integral_of_continuousOn hK hμK hc hγ
  · obtain ⟨b, hb⟩ := bddBelow_motZero_of_continuousOn hK hμK hc
    rw [motEps_of_pos hε_pos]
    refine csInf_le ⟨b, ?_⟩
      ⟨γ, hγ, integrable_of_continuousOn_support hK hμK hc hγ, hkl, rfl⟩
    rintro _ ⟨γ', hγ', hint', -, rfl⟩
    exact (hb ⟨γ', hγ', hint', rfl⟩).trans
      (le_add_of_nonneg_right (mul_nonneg hε_pos.le ENNReal.toReal_nonneg))

/-- Entropic regularization increases cost (`motZero c μ ≤ motEps c ε μ`) when `0 ≤ ε` and `c`
is `ContinuousOn` a compact support. -/
theorem motZero_le_motEps_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) {ε : ℝ} (hε : 0 ≤ ε) :
    motZero c μ ≤ motEps c ε μ := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [motEps_zero]
  · rw [motEps_of_pos hε_pos]
    refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ,
      integrable_of_continuousOn_support hK hμK hc (TauCeti.Measure.isMultiCoupling_pi μ),
      by simp, by simp⟩ ?_
    rintro _ ⟨γ, hγ, -, -, rfl⟩
    exact (motZero_le_integral_of_continuousOn hK hμK hc hγ).trans
      (le_add_of_nonneg_right (mul_nonneg hε_pos.le ENNReal.toReal_nonneg))

/-- Adding `a` to a cost `ContinuousOn` a compact support shifts `motZero c μ` by `a`. -/
theorem motZero_add_const_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) (a : ℝ) :
    motZero (fun x ↦ c x + a) μ = motZero c μ + a :=
  motZero_add_const ⟨Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ,
    integrable_of_continuousOn_support hK hμK hc (TauCeti.Measure.isMultiCoupling_pi μ)⟩
    (bddBelow_motZero_of_continuousOn hK hμK hc) a

/-- Adding `a` to a cost `ContinuousOn` a compact support shifts `motEps c ε μ` by `a`. -/
theorem motEps_add_const_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 ≤ ε) (a : ℝ) :
    motEps (fun x ↦ c x + a) ε μ = motEps c ε μ + a :=
  motEps_add_const hε ⟨Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ,
    integrable_of_continuousOn_support hK hμK hc (TauCeti.Measure.isMultiCoupling_pi μ),
    by simp⟩ (bddBelow_motZero_of_continuousOn hK hμK hc) a

/-- Primal attainment when each marginal `μ i` is supported on a compact set `K i` and
`c` is continuous on `Set.univ.pi K` (without global continuity or nonnegativity). -/
theorem exists_isMinOn_motZero_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    ∃ γ₀ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ₀ μ ∧ γ₀ (Set.univ.pi K)ᶜ = 0 ∧
      Integrable c γ₀ ∧ ∫ x, c x ∂γ₀ = motZero c μ := by
  obtain ⟨c_ext, M, -, hc_ext, hc_ext0, -, hceq⟩ :=
    exists_continuous_nonneg_extension_of_continuousOn hK hc
  obtain ⟨γ₀, hγ₀, hγ₀K, -, hmin_ext⟩ := exists_isMinOn_motZero hK hμK hc_ext hc_ext0
  have hint : Integrable c γ₀ := integrable_of_continuousOn_support hK hμK hc hγ₀
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have hae : c_ext =ᵐ[γ₀] fun x ↦ c x + M := (ae_iff.2 hγ₀K).mono fun x hx ↦ hceq x hx
  have hmot_eq : motZero c_ext μ = motZero c μ + M := by
    rw [eqOn_motZero (fun i ↦ (hK i).measurableSet) hμK hceq,
      motZero_add_const_of_continuousOn hK hμK hc M]
  have hint_eq : ∫ x, c_ext x ∂γ₀ = ∫ x, c x ∂γ₀ + M := by
    rw [integral_congr_ae hae, integral_add_const_prob hint M]
  refine ⟨γ₀, hγ₀, hγ₀K, hint, by linarith⟩

end CompactSupportPrimal

/-! ### Unregularized Kantorovich Dual and Complementary Slackness -/

section KantorovichDual

variable {m : ℕ} {X : Fin m → Type*}

/-- Dual feasibility for Kantorovich potentials: `∑ i, φ i (x i) ≤ c x` everywhere. -/
def IsDualFeasible (c : (∀ i, X i) → ℝ) (φ : ∀ i, X i → ℝ) : Prop :=
  ∀ x : ∀ i, X i, ∑ i, φ i (x i) ≤ c x

/-- Pointwise characterization of `IsDualFeasible`. -/
@[simp]
theorem isDualFeasible_iff {c : (∀ i, X i) → ℝ} {φ : ∀ i, X i → ℝ} :
    IsDualFeasible c φ ↔ ∀ x : ∀ i, X i, ∑ i, φ i (x i) ≤ c x :=
  Iff.rfl

/-- The dual objective value `∑ i, ∫ x, φ i x ∂μ i`. -/
def dualValue [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    (φ : ∀ i, X i → ℝ) : ℝ :=
  ∑ i, ∫ x, φ i x ∂μ i

/-- Definitional unfolding of `dualValue`. -/
theorem dualValue_def [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    (φ : ∀ i, X i → ℝ) :
    dualValue μ φ = ∑ i, ∫ x, φ i x ∂μ i :=
  rfl

/-- The unregularized multi-marginal Kantorovich dual value `(MD)`. -/
def motDual [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (μ : ∀ i, Measure (X i)) : ℝ :=
  sSup {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
    (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
    IsDualFeasible c φ ∧ v = dualValue μ φ}

/-- Definitional unfolding of `motDual`. -/
theorem motDual_def [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (μ : ∀ i, Measure (X i)) :
    motDual c μ = sSup {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      IsDualFeasible c φ ∧ v = dualValue μ φ} :=
  rfl

/-- The primal-dual gap `E(x) = c(x) - ∑ i, φ i (x i)`. -/
def dualityGap (c : (∀ i, X i) → ℝ) (φ : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ :=
  c x - ∑ i, φ i (x i)

/-- Definitional unfolding of `dualityGap`. -/
theorem dualityGap_def (c : (∀ i, X i) → ℝ) (φ : ∀ i, X i → ℝ) (x : ∀ i, X i) :
    dualityGap c φ x = c x - ∑ i, φ i (x i) :=
  rfl

/-- Dual feasibility implies nonnegativity of `dualityGap`. -/
theorem dualityGap_nonneg_of_isDualFeasible {c : (∀ i, X i) → ℝ} {φ : ∀ i, X i → ℝ}
    (hfeas : IsDualFeasible c φ) (x : ∀ i, X i) :
    0 ≤ dualityGap c φ x :=
  sub_nonneg.2 (hfeas x)

private theorem integrable_eval_of_isMultiCoupling [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {φ : ∀ i, X i → ℝ}
    (hφ : ∀ i, Integrable (φ i) (μ i)) (i : Fin m) :
    Integrable (fun x : ∀ j, X j ↦ φ i (x i)) γ := by
  have h1 : Integrable (φ i) (γ.map (Function.eval i)) := hγ.marginal_eq i ▸ hφ i
  exact (integrable_map_measure h1.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 h1

/-- Weak duality against a single multi-marginal coupling. -/
theorem dualValue_le_integral_of_isMultiCoupling [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    {φ : ∀ i, X i → ℝ} (hfeas : IsDualFeasible c φ)
    (hφ : ∀ i, Integrable (φ i) (μ i))
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hcγ : Integrable c γ) :
    dualValue μ φ ≤ ∫ x, c x ∂γ := by
  have hint_comp := integrable_eval_of_isMultiCoupling hγ hφ
  calc dualValue μ φ
      = ∑ i, ∫ x, φ i (x i) ∂γ :=
          Finset.sum_congr rfl fun i _ ↦
            (hγ.integral_comp_eval i (hφ i).aestronglyMeasurable).symm
    _ = ∫ x, ∑ i, φ i (x i) ∂γ :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint_comp i).symm
    _ ≤ ∫ x, c x ∂γ :=
          integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i) hcγ hfeas

private theorem bddAbove_motDual_set [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint_pi : Integrable c (Measure.pi μ)) :
    BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      IsDualFeasible c φ ∧ v = dualValue μ φ} := by
  refine ⟨∫ x, c x ∂Measure.pi μ, ?_⟩
  rintro v ⟨φ, hφc, hC_ex, hfeas, rfl⟩
  choose C hC using hC_ex
  exact dualValue_le_integral_of_isMultiCoupling hfeas
    (fun i ↦ Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hC i)))
    (TauCeti.Measure.isMultiCoupling_pi μ) hint_pi

/-- Weak Kantorovich duality: `motDual c μ ≤ motZero c μ`. -/
theorem motDual_le_motZero [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint_pi : Integrable c (Measure.pi μ)) :
    motDual c μ ≤ motZero c μ := by
  have hzero_mem : (0 : ℝ) ∈ {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      IsDualFeasible c φ ∧ v = dualValue μ φ} :=
    ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ ↦ by simp⟩,
      fun x ↦ by simpa using hc0 x, by simp [dualValue]⟩
  refine csSup_le ⟨0, hzero_mem⟩ ?_
  rintro v ⟨φ, hφc, hC_ex, hfeas, rfl⟩
  choose C hC using hC_ex
  have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
    Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hC i))
  refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ,
    TauCeti.Measure.isMultiCoupling_pi μ, hint_pi, rfl⟩ ?_
  rintro w ⟨γ, hγ, hcγ, rfl⟩
  exact dualValue_le_integral_of_isMultiCoupling hfeas hφ_int hγ hcγ

/-- Complementary slackness (`\label{E_minimal}`): if `dualValue μ φ = ∫ x, c x ∂γ`,
then `dualityGap c φ` vanishes `γ`-almost everywhere. -/
theorem ae_dualityGap_eq_zero [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    {φ : ∀ i, X i → ℝ} (hfeas : IsDualFeasible c φ)
    (hφ : ∀ i, Integrable (φ i) (μ i))
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hcγ : Integrable c γ)
    (heq : dualValue μ φ = ∫ x, c x ∂γ) :
    dualityGap c φ =ᵐ[γ] 0 := by
  have hint_comp := integrable_eval_of_isMultiCoupling hγ hφ
  have hint_gap : Integrable (dualityGap c φ) γ :=
    hcγ.sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i)
  have hint_zero : ∫ x, dualityGap c φ x ∂γ = 0 := by
    simp only [dualityGap_def]
    rw [integral_sub hcγ (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i),
      integral_finsetSum Finset.univ fun i _ ↦ hint_comp i]
    have hsum : ∑ i, ∫ x, φ i (x i) ∂γ = dualValue μ φ :=
      Finset.sum_congr rfl fun i _ ↦ hγ.integral_comp_eval i (hφ i).aestronglyMeasurable
    linarith
  exact (integral_eq_zero_iff_of_nonneg (dualityGap_nonneg_of_isDualFeasible hfeas) hint_gap).1
    hint_zero

/-- Complementary slackness on `Measure.support γ` (`\label{E_minimal}`) when `c` and `φ i`
are continuous. -/
theorem eqOn_support_dualityGap_zero [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} (hc : Continuous c)
    {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    {φ : ∀ i, X i → ℝ} (hφc : ∀ i, Continuous (φ i))
    (hfeas : IsDualFeasible c φ) (hφ : ∀ i, Integrable (φ i) (μ i))
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hcγ : Integrable c γ)
    (heq : dualValue μ φ = ∫ x, c x ∂γ) :
    ∀ x ∈ γ.support, dualityGap c φ x = 0 := by
  have hae := ae_dualityGap_eq_zero hfeas hφ hγ hcγ heq
  have hcont_gap : Continuous (dualityGap c φ) :=
    hc.sub (continuous_finsetSum Finset.univ fun i _ ↦ (hφc i).comp (continuous_apply i))
  have hclosed : IsClosed {x | dualityGap c φ x = 0} := isClosed_eq hcont_gap continuous_const
  have hzero : γ {y | dualityGap c φ y = 0}ᶜ = 0 := by
    rw [Set.compl_def]; exact ae_iff.1 hae
  intro x hx
  by_contra hne
  exact (MeasureTheory.Measure.notMem_support_iff.2
    (Filter.eventually_smallSets.2 ⟨{y | dualityGap c φ y = 0}ᶜ,
      hclosed.isOpen_compl.mem_nhds hne,
      fun V hVU ↦ measure_mono_null hVU hzero⟩)) hx

end KantorovichDual

/-! ### Subset-Restricted Kantorovich Dual and Complementary Slackness -/

section SubsetKantorovichDual

variable {m : ℕ} {X : Fin m → Type*}

/-- Dual feasibility on a product subset `Set.univ.pi S`:
`∑ i, φ i (x i) ≤ c x` for every `x ∈ Set.univ.pi S`. -/
def IsDualFeasibleOn (c : (∀ i, X i) → ℝ) (S : ∀ i, Set (X i)) (φ : ∀ i, X i → ℝ) : Prop :=
  ∀ x ∈ Set.univ.pi S, ∑ i, φ i (x i) ≤ c x

/-- Pointwise characterization of `IsDualFeasibleOn`. -/
@[simp]
theorem isDualFeasibleOn_iff {c : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    {φ : ∀ i, X i → ℝ} :
    IsDualFeasibleOn c S φ ↔ ∀ x ∈ Set.univ.pi S, ∑ i, φ i (x i) ≤ c x :=
  Iff.rfl

/-- Dual feasibility on `fun _ ↦ Set.univ` is equivalent to `IsDualFeasible`. -/
theorem isDualFeasibleOn_univ_iff {c : (∀ i, X i) → ℝ} {φ : ∀ i, X i → ℝ} :
    IsDualFeasibleOn c (fun _ ↦ Set.univ) φ ↔ IsDualFeasible c φ := by
  simp [IsDualFeasibleOn, IsDualFeasible]

/-- Dual feasibility on a larger product set restricts to any smaller product set. -/
theorem IsDualFeasibleOn.mono {c : (∀ i, X i) → ℝ} {S T : ∀ i, Set (X i)}
    {φ : ∀ i, X i → ℝ} (hfeas : IsDualFeasibleOn c T φ) (hST : ∀ i, S i ⊆ T i) :
    IsDualFeasibleOn c S φ :=
  fun x hx ↦ hfeas x (Set.pi_mono (fun i _ ↦ hST i) hx)

/-- Global dual feasibility implies subset dual feasibility on any product set `S`. -/
theorem IsDualFeasible.isDualFeasibleOn {c : (∀ i, X i) → ℝ} {φ : ∀ i, X i → ℝ}
    (hfeas : IsDualFeasible c φ) (S : ∀ i, Set (X i)) :
    IsDualFeasibleOn c S φ :=
  fun x _ ↦ hfeas x

/-- The subset-restricted unregularized multi-marginal Kantorovich dual value `(MD)` on `S`. -/
def motDualOn [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (S : ∀ i, Set (X i)) (μ : ∀ i, Measure (X i)) : ℝ :=
  sSup {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
    (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
    IsDualFeasibleOn c S φ ∧ v = dualValue μ φ}

/-- Definitional unfolding of `motDualOn`. -/
theorem motDualOn_def [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (S : ∀ i, Set (X i)) (μ : ∀ i, Measure (X i)) :
    motDualOn c S μ = sSup {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      IsDualFeasibleOn c S φ ∧ v = dualValue μ φ} :=
  rfl

/-- On `fun _ ↦ Set.univ`, `motDualOn` coincides with `motDual`. -/
theorem motDualOn_univ [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (c : (∀ i, X i) → ℝ) (μ : ∀ i, Measure (X i)) :
    motDualOn c (fun _ ↦ Set.univ) μ = motDual c μ := by
  simp only [motDualOn_def, motDual_def, isDualFeasibleOn_univ_iff]

/-- Weak duality against a multi-marginal coupling concentrated on `Set.univ.pi S`. -/
theorem dualValue_le_integral_of_isMultiCouplingOn [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} {μ : ∀ i, Measure (X i)}
    {γ : Measure (∀ i, X i)} {φ : ∀ i, X i → ℝ}
    (hfeas : IsDualFeasibleOn c S φ) (hφ : ∀ i, Integrable (φ i) (μ i))
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hγS : γ (Set.univ.pi S)ᶜ = 0)
    (hcγ : Integrable c γ) :
    dualValue μ φ ≤ ∫ x, c x ∂γ := by
  have hint_comp := integrable_eval_of_isMultiCoupling hγ hφ
  have hae : ∀ᵐ x ∂γ, ∑ i, φ i (x i) ≤ c x := (ae_iff.2 hγS).mono fun x hx ↦ hfeas x hx
  calc dualValue μ φ
      = ∑ i, ∫ x, φ i (x i) ∂γ :=
          Finset.sum_congr rfl fun i _ ↦
            (hγ.integral_comp_eval i (hφ i).aestronglyMeasurable).symm
    _ = ∫ x, ∑ i, φ i (x i) ∂γ :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint_comp i).symm
    _ ≤ ∫ x, c x ∂γ :=
          integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i) hcγ hae

/-- A coupling concentrated on `Set.univ.pi S` bounds the `motDualOn` feasible set above. -/
theorem bddAbove_motDualOn_of_coupling [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} {μ : ∀ i, Measure (X i)}
    [∀ i, IsFiniteMeasure (μ i)] {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hγS : γ (Set.univ.pi S)ᶜ = 0)
    (hcγ : Integrable c γ) :
    BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ IsDualFeasibleOn c S φ ∧ v = dualValue μ φ} := by
  refine ⟨∫ x, c x ∂γ, ?_⟩
  rintro v ⟨φ, hφc, hC_ex, hfeas, rfl⟩
  choose C hC using hC_ex
  exact dualValue_le_integral_of_isMultiCouplingOn hfeas
    (fun i ↦ Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hC i)))
    hγ hγS hcγ

/-- When `c` is continuous on compact support `Set.univ.pi K` with `K i ⊆ S i`, the
`motDualOn c S μ` feasible objective set is bounded above. -/
theorem bddAbove_motDualOn_of_continuousOn [NeZero m]
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K S : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hKS : ∀ i, K i ⊆ S i)
    (hμK : ∀ i, μ i (K i)ᶜ = 0) {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ IsDualFeasibleOn c S φ ∧ v = dualValue μ φ} :=
  bddAbove_motDualOn_of_coupling (TauCeti.Measure.isMultiCoupling_pi μ)
    (measure_mono_null (Set.compl_subset_compl.2 (Set.pi_mono fun i _ ↦ hKS i))
      (measure_compl_univ_pi_eq_zero_of_isMultiCoupling (TauCeti.Measure.isMultiCoupling_pi μ)
        (fun i ↦ (hK i).measurableSet) hμK))
    (integrable_of_continuousOn_support hK hμK hc (TauCeti.Measure.isMultiCoupling_pi μ))

/-- Monotonicity of `motDualOn` under subset inclusion: `S i ⊆ T i` implies
`motDualOn c T μ ≤ motDualOn c S μ`. -/
theorem motDualOn_le_motDualOn_of_subset [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {c : (∀ i, X i) → ℝ} {S T : ∀ i, Set (X i)}
    {μ : ∀ i, Measure (X i)} (hST : ∀ i, S i ⊆ T i)
    (hne : ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ IsDualFeasibleOn c T φ)
    (hbdd : BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ IsDualFeasibleOn c S φ ∧ v = dualValue μ φ}) :
    motDualOn c T μ ≤ motDualOn c S μ := by
  rcases hne with ⟨φ₀, hφ₀c, hφ₀b, hφ₀f⟩
  rw [motDualOn_def, motDualOn_def]
  refine csSup_le_csSup hbdd ⟨dualValue μ φ₀, φ₀, hφ₀c, hφ₀b, hφ₀f, rfl⟩ ?_
  rintro v ⟨φ, hφc, hφb, hfeas, rfl⟩
  exact ⟨φ, hφc, hφb, hfeas.mono hST, rfl⟩

/-- Subset weak Kantorovich duality: `motDualOn c S μ ≤ motZero c μ`. -/
theorem motDualOn_le_motZero [NeZero m]
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K S : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hKS : ∀ i, K i ⊆ S i)
    (hμK : ∀ i, μ i (K i)ᶜ = 0) {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    (hne : ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ IsDualFeasibleOn c S φ) :
    motDualOn c S μ ≤ motZero c μ := by
  rcases hne with ⟨φ₀, hφ₀c, hφ₀b, hφ₀f⟩
  rw [motDualOn_def]
  refine csSup_le ⟨dualValue μ φ₀, φ₀, hφ₀c, hφ₀b, hφ₀f, rfl⟩ ?_
  rintro v ⟨φ, hφc, hC_ex, hfeas, rfl⟩
  choose C hC using hC_ex
  have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
    Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hC i))
  rw [motZero_def]
  refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ,
    integrable_of_continuousOn_support hK hμK hc (TauCeti.Measure.isMultiCoupling_pi μ), rfl⟩ ?_
  rintro w ⟨γ, hγ, hcγ, rfl⟩
  have hγK : γ (Set.univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ (fun i ↦ (hK i).measurableSet) hμK
  exact dualValue_le_integral_of_isMultiCouplingOn hfeas hφ_int hγ
    (measure_mono_null (Set.compl_subset_compl.2 (Set.pi_mono fun i _ ↦ hKS i)) hγK) hcγ

/-- Subset weak Kantorovich duality when `c` is nonnegative on `Set.univ.pi S`. -/
theorem motDualOn_le_motZero_of_nonnegOn [NeZero m]
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K S : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hKS : ∀ i, K i ⊆ S i)
    (hμK : ∀ i, μ i (K i)ᶜ = 0) {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    (hc0 : ∀ x ∈ Set.univ.pi S, 0 ≤ c x) :
    motDualOn c S μ ≤ motZero c μ :=
  motDualOn_le_motZero hK hKS hμK hc
    ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ ↦ by simp⟩,
      fun x hx ↦ by simpa using hc0 x hx⟩

/-- Subset complementary slackness: if `IsDualFeasibleOn c S φ`, `γ (Set.univ.pi S)ᶜ = 0`,
and `dualValue μ φ = ∫ x, c x ∂γ`, then `dualityGap c φ =ᵐ[γ] 0`. -/
theorem ae_dualityGap_eq_zero_of_isDualFeasibleOn [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} {μ : ∀ i, Measure (X i)}
    {γ : Measure (∀ i, X i)} {φ : ∀ i, X i → ℝ} (hfeas : IsDualFeasibleOn c S φ)
    (hφ : ∀ i, Integrable (φ i) (μ i)) (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hγS : γ (Set.univ.pi S)ᶜ = 0) (hcγ : Integrable c γ)
    (heq : dualValue μ φ = ∫ x, c x ∂γ) :
    dualityGap c φ =ᵐ[γ] 0 := by
  have hint_comp := integrable_eval_of_isMultiCoupling hγ hφ
  have hint_gap : Integrable (dualityGap c φ) γ :=
    hcγ.sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i)
  have hint_zero : ∫ x, dualityGap c φ x ∂γ = 0 := by
    simp only [dualityGap_def]
    rw [integral_sub hcγ (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i),
      integral_finsetSum Finset.univ fun i _ ↦ hint_comp i]
    have hsum : ∑ i, ∫ x, φ i (x i) ∂γ = dualValue μ φ :=
      Finset.sum_congr rfl fun i _ ↦ hγ.integral_comp_eval i (hφ i).aestronglyMeasurable
    linarith
  exact (integral_eq_zero_iff_of_nonneg_ae
    ((ae_iff.2 hγS).mono fun x hx ↦ sub_nonneg.2 (hfeas x hx)) hint_gap).1 hint_zero

/-- If `γ (Set.univ.pi K)ᶜ = 0` and each `K i` is closed, then `γ.support ⊆ Set.univ.pi K`. -/
theorem support_subset_univ_pi_of_isClosed [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {K : ∀ i, Set (X i)} (hKc : ∀ i, IsClosed (K i))
    {γ : Measure (∀ i, X i)} (hγK : γ (Set.univ.pi K)ᶜ = 0) :
    γ.support ⊆ Set.univ.pi K := fun x hx ↦ by
  by_contra hxK
  exact (MeasureTheory.Measure.notMem_support_iff.2
    (Filter.eventually_smallSets.2 ⟨(Set.univ.pi K)ᶜ,
      (isClosed_set_pi fun i _ ↦ hKc i).isOpen_compl.mem_nhds hxK,
      fun V hV ↦ measure_mono_null hV hγK⟩)) hx

/-- Subset complementary slackness on `Measure.support γ` when each `K i` is closed,
`c` is continuous on `Set.univ.pi K`, `γ (Set.univ.pi K)ᶜ = 0`, and `IsDualFeasibleOn c K φ`. -/
theorem eqOn_support_dualityGap_zero_of_isDualFeasibleOn [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {K : ∀ i, Set (X i)} (hKc : ∀ i, IsClosed (K i))
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)} {φ : ∀ i, X i → ℝ}
    (hφc : ∀ i, Continuous (φ i)) (hfeas : IsDualFeasibleOn c K φ)
    (hφ : ∀ i, Integrable (φ i) (μ i)) (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hγK : γ (Set.univ.pi K)ᶜ = 0) (hcγ : Integrable c γ)
    (heq : dualValue μ φ = ∫ x, c x ∂γ) :
    ∀ x ∈ γ.support, dualityGap c φ x = 0 := by
  have hzero : γ {y | dualityGap c φ y ≠ 0} = 0 :=
    ae_iff.1 (ae_dualityGap_eq_zero_of_isDualFeasibleOn hfeas hφ hγ hγK hcγ heq)
  have hcont_gap : ContinuousOn (dualityGap c φ) (Set.univ.pi K) :=
    hc.sub (continuous_finsetSum Finset.univ fun i _ ↦
      (hφc i).comp (continuous_apply i)).continuousOn
  intro x hx
  have hxK : x ∈ Set.univ.pi K := support_subset_univ_pi_of_isClosed hKc hγK hx
  by_contra hne
  rcases mem_nhdsWithin.1
      ((hcont_gap x hxK).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hne)) with
    ⟨U, hU_open, hxU, hUK⟩
  have hU_sub : U ⊆ (Set.univ.pi K)ᶜ ∪ {y | dualityGap c φ y ≠ 0} := fun y hyU ↦ by
    by_cases hyK : y ∈ Set.univ.pi K
    · exact Or.inr (hUK ⟨hyU, hyK⟩)
    · exact Or.inl hyK
  have hU_null : γ U = 0 := measure_mono_null hU_sub (measure_union_null hγK hzero)
  exact (MeasureTheory.Measure.notMem_support_iff.2
    (Filter.eventually_smallSets.2 ⟨U, hU_open.mem_nhds hxU,
      fun V hVU ↦ measure_mono_null hVU hU_null⟩)) hx

end SubsetKantorovichDual

end Papers.arxiv_2307_03023
