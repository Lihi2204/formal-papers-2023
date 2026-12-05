module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ContinuumBounds1D

/-!
# Multi-Dimensional Momentum Interpolation and Even-$\alpha$ Continuum Velocity Bounds

This module formalizes the $d$-dimensional momentum-power interpolation inequalities and the
even-$\alpha$ continuum low-energy velocity bounds of Section 2.2 of Andrew
Osborne, Chao Yin, and Andrew Lucas, *Locality bounds for quantum dynamics at low energy*
(`arXiv:2310.02856v1`), together with the repaired velocity commutator and the `f²` counterexample,
in Lean with standard axioms.

## Main declarations

* **$d$-dimensional momentum interpolation**: `norm_sq_totMomPowOp_sub_le_of_mul_le`,
  `norm_sq_momCoordTotPowOp_sub_le_of_mul_le`, `norm_sq_totMomPowOp_sub_even_lowEnergyProj_le`,
  `norm_sq_momCoordTotPowOp_sub_even_lowEnergyProj_le`,
  `norm_sq_totMomPowOp_sub_odd_lowEnergyProj_le`,
  `norm_sq_momCoordTotPowOp_sub_odd_lowEnergyProj_le`.
* **Even-$\alpha$ velocity commutator, `f²` counterexample, Euclidean bound, and witness**:
  `schwartzVelEven`, `commutator_posOp_schwartzHamEven`,
  `erratum_even_velocity_commutator_f_sq_counterexample`, `velocityFormEven`,
  `velocityFormEven_schwartz_eq`, `ehrenfest_posOp_schwartzHamEven`, `lowEnergyVelExpEven`,
  `norm_crossTermEven_lowEnergy_le`, `sq_norm_lowEnergyVelExpEven_le`,
  `norm_lowEnergyVelExpEven_le`, `exists_continuumEven_witness`.

## Source correspondence

* `main.tex`, Subsection 2.2 (`\label{sec:nd}`, lines 276–331):
  `\label{eqn:djen}`, line 305 (repaired commutator and `f²` erratum
  counterexample), and `\label{eqn:ddresult}`.

## Formalization Notes

* In `main.tex` (`arXiv:2310.02856v1`, line 305), the second term of
  the even-`α` velocity commutator `v_i = -i [x_i, H]` is printed as `p^2 f^2 p_i` instead of
  `p^2 f p_i` (by `[x_i, p^α f p^α] = [x_i, p^α] f p^α + p^α f [x_i, p^α]` with
  `[x_i, p^α] = i α p^{α-2} p_i`). Formalized in
  `erratum_even_velocity_commutator_f_sq_counterexample` for `d = 2`, `α = 2`, `f = 2`, `V = 0`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv
  LinearPMap NNReal

namespace Papers.arxiv_2310_02856

/-! ### 1. $d$-Dimensional Low-Energy Momentum Interpolation -/

section LowEnergyMomentBoundsND

private lemma totMomPowOp_eq_of_eq {d m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : u ∈ (totMomPowOp d m₁).domain) (h₂ : u ∈ (totMomPowOp d m₂).domain) :
    totMomPowOp d m₁ ⟨u, h₁⟩ = totMomPowOp d m₂ ⟨u, h₂⟩ := by
  subst hm; rfl

private lemma momCoordTotPowOp_eq_of_eq {d m₁ m₂ : ℕ} (i : Fin d) (hm : m₁ = m₂)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : u ∈ (momCoordTotPowOp d i m₁).domain) (h₂ : u ∈ (momCoordTotPowOp d i m₂).domain) :
    momCoordTotPowOp d i m₁ ⟨u, h₁⟩ = momCoordTotPowOp d i m₂ ⟨u, h₂⟩ := by
  subst hm; rfl

/-- $d$-dimensional total-momentum power interpolation:
if `1 ≤ α`, `0 < a`, `0 ≤ C`, `n ≤ α`, `u ∈ dom(totMomPowOp d α)`, and
`a * ‖totMomPowOp d α u‖² ≤ C * ‖u‖²`, then
`‖totMomPowOp d (α - n) u‖² ≤ (C / a)^(1 - n / α) * ‖u‖²`. -/
theorem norm_sq_totMomPowOp_sub_le_of_mul_le {d α n : ℕ} (hα : 1 ≤ α) (hn : n ≤ α)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (totMomPowOp d α).domain)
    (hdom : a * ‖totMomPowOp d α ⟨u, hu⟩‖ ^ 2 ≤ C * ‖u‖ ^ 2) :
    ‖totMomPowOp d (α - n) ⟨u, totMomPowOp_domain_antitone d (Nat.sub_le α n) hu⟩‖ ^ 2 ≤
      (C / a) ^ (1 - (n : ℝ) / (α : ℝ)) * ‖u‖ ^ 2 := by
  have hu_sub : u ∈ (totMomPowOp d (α - n)).domain :=
    totMomPowOp_domain_antitone d (Nat.sub_le α n) hu
  have hres := norm_sq_fourierConj_mulRealLp_pow_sub_le (E := EuclideanSpace ℝ (Fin d))
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ‖ξ‖)
    (by fun_prop) hα hn ha hC hu hu_sub hdom
  simpa only [← totMomPowOp_def] using hres

/-- $d$-dimensional coordinate-momentum power dominance:
if `1 ≤ α`, `0 < a`, `0 ≤ C`, `n < α`, `u ∈ dom(totMomPowOp d α)`, and
`a * ‖totMomPowOp d α u‖² ≤ C * ‖u‖²`, then for every `i : Fin d`,
`‖momCoordTotPowOp d i (α - n - 1) u‖² ≤ (C / a)^(1 - n / α) * ‖u‖²`. -/
theorem norm_sq_momCoordTotPowOp_sub_le_of_mul_le {d α n : ℕ} (hα : 1 ≤ α) (hn : n < α)
    (i : Fin d) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (totMomPowOp d α).domain)
    (hdom : a * ‖totMomPowOp d α ⟨u, hu⟩‖ ^ 2 ≤ C * ‖u‖ ^ 2) :
    let hsub : u ∈ (totMomPowOp d (α - n)).domain :=
      totMomPowOp_domain_antitone d (Nat.sub_le α n) hu
    let hcoord : u ∈ (momCoordTotPowOp d i (α - n - 1)).domain := by
      have heq : α - n - 1 + 1 = α - n := Nat.sub_add_cancel (by omega)
      exact mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i (heq.symm ▸ hsub)
    ‖momCoordTotPowOp d i (α - n - 1) ⟨u, hcoord⟩‖ ^ 2 ≤
      (C / a) ^ (1 - (n : ℝ) / (α : ℝ)) * ‖u‖ ^ 2 := by
  intro hsub hcoord
  have heq : α - n - 1 + 1 = α - n := Nat.sub_add_cancel (by omega)
  have hdom_succ : u ∈ (totMomPowOp d (α - n - 1 + 1)).domain := heq.symm ▸ hsub
  have h1 := norm_sq_momCoordTotPowOp_le i hdom_succ
  rw [totMomPowOp_eq_of_eq heq hdom_succ hsub] at h1
  exact h1.trans (norm_sq_totMomPowOp_sub_le_of_mul_le hα hn.le ha hC hu hdom)

private lemma lowEnergyProj_totMom_dom_bound_even {d α : ℕ}
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let ψ_ε := lowEnergyProj (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ_dom : ψ_ε ∈ (totMomPowOp d α).domain :=
      domain_continuumHamiltonianEven_le_totMomPowOp (lowEnergyProj_mem_domain
        (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ)
    a * ‖totMomPowOp d α ⟨ψ_ε, hψ_dom⟩‖ ^ 2 ≤ ε * ‖ψ_ε‖ ^ 2 :=
  (kinetic_le_continuumHamiltonianEven ⟨_, lowEnergyProj_mem_domain _
    (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ⟩).trans
    (re_inner_apply_lowEnergyProj_le _
      (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ)

private lemma lowEnergyProj_totMom_dom_bound_odd {d α : ℕ} (hα : 1 ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let ψ_ε :=
      lowEnergyProj (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ_dom : ψ_ε ∈ (totMomPowOp d α).domain :=
      domain_continuumHamiltonianOdd_le_totMomPowOp hα (lowEnergyProj_mem_domain
        (isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ)
    a * ‖totMomPowOp d α ⟨ψ_ε, hψ_dom⟩‖ ^ 2 ≤ ε * ‖ψ_ε‖ ^ 2 :=
  (kinetic_le_continuumHamiltonianOdd hα ⟨_, lowEnergyProj_mem_domain _
    (isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ⟩).trans
    (re_inner_apply_lowEnergyProj_le _
      (isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ)

/-- Low-energy total-momentum interpolation for `continuumHamiltonianEven`. -/
theorem norm_sq_totMomPowOp_sub_even_lowEnergyProj_le {d α n : ℕ} (hα : 1 ≤ α) (hn : n ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let ψ_ε := lowEnergyProj (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ_sub : ψ_ε ∈ (totMomPowOp d (α - n)).domain :=
      totMomPowOp_domain_antitone d (Nat.sub_le α n)
        (domain_continuumHamiltonianEven_le_totMomPowOp (lowEnergyProj_mem_domain
          (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
          (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ))
    ‖totMomPowOp d (α - n) ⟨ψ_ε, hψ_sub⟩‖ ^ 2 ≤
      (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro ψ_ε hψ_sub
  rw [re_inner_lowEnergyProj_self]
  exact norm_sq_totMomPowOp_sub_le_of_mul_le hα hn ha hε
    (domain_continuumHamiltonianEven_le_totMomPowOp (lowEnergyProj_mem_domain _
      (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ))
    (lowEnergyProj_totMom_dom_bound_even f V hf_meas hV_loc hV_nn ha hfa hfb hε φ)

/-- Low-energy coordinate-momentum dominance for `continuumHamiltonianEven`. -/
theorem norm_sq_momCoordTotPowOp_sub_even_lowEnergyProj_le {d α n : ℕ} (hα : 1 ≤ α) (hn : n < α)
    (i : Fin d) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let ψ_ε := lowEnergyProj (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ_sub : ψ_ε ∈ (totMomPowOp d (α - n)).domain :=
      totMomPowOp_domain_antitone d (Nat.sub_le α n)
        (domain_continuumHamiltonianEven_le_totMomPowOp (lowEnergyProj_mem_domain
          (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
          (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ))
    let hψ_coord : ψ_ε ∈ (momCoordTotPowOp d i (α - n - 1)).domain := by
      have heq : α - n - 1 + 1 = α - n := Nat.sub_add_cancel (by omega)
      exact mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i (heq.symm ▸ hψ_sub)
    ‖momCoordTotPowOp d i (α - n - 1) ⟨ψ_ε, hψ_coord⟩‖ ^ 2 ≤
      (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro ψ_ε hψ_sub hψ_coord
  rw [re_inner_lowEnergyProj_self]
  exact norm_sq_momCoordTotPowOp_sub_le_of_mul_le hα hn i ha hε
    (domain_continuumHamiltonianEven_le_totMomPowOp (lowEnergyProj_mem_domain _
      (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ))
    (lowEnergyProj_totMom_dom_bound_even f V hf_meas hV_loc hV_nn ha hfa hfb hε φ)

/-- Low-energy total-momentum interpolation for `continuumHamiltonianOdd`. -/
theorem norm_sq_totMomPowOp_sub_odd_lowEnergyProj_le {d α n : ℕ} (hα : 1 ≤ α) (hn : n ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let ψ_ε :=
      lowEnergyProj (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ_sub : ψ_ε ∈ (totMomPowOp d (α - n)).domain :=
      totMomPowOp_domain_antitone d (Nat.sub_le α n)
        (domain_continuumHamiltonianOdd_le_totMomPowOp hα (lowEnergyProj_mem_domain
          (isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
          (isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
          hε φ))
    ‖totMomPowOp d (α - n) ⟨ψ_ε, hψ_sub⟩‖ ^ 2 ≤
      (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro ψ_ε hψ_sub
  rw [re_inner_lowEnergyProj_self]
  exact norm_sq_totMomPowOp_sub_le_of_mul_le hα hn ha hε
    (domain_continuumHamiltonianOdd_le_totMomPowOp hα (lowEnergyProj_mem_domain _
      (isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ))
    (lowEnergyProj_totMom_dom_bound_odd hα f V hf_meas hV_loc hV_nn ha hfa hfb hε φ)

/-- Low-energy coordinate-momentum dominance for `continuumHamiltonianOdd`. -/
theorem norm_sq_momCoordTotPowOp_sub_odd_lowEnergyProj_le {d α n : ℕ} (hα : 1 ≤ α) (hn : n < α)
    (i : Fin d) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let ψ_ε :=
      lowEnergyProj (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ_sub : ψ_ε ∈ (totMomPowOp d (α - n)).domain :=
      totMomPowOp_domain_antitone d (Nat.sub_le α n)
        (domain_continuumHamiltonianOdd_le_totMomPowOp hα (lowEnergyProj_mem_domain
          (isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
          (isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
          hε φ))
    let hψ_coord : ψ_ε ∈ (momCoordTotPowOp d i (α - n - 1)).domain := by
      have heq : α - n - 1 + 1 = α - n := Nat.sub_add_cancel (by omega)
      exact mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i (heq.symm ▸ hψ_sub)
    ‖momCoordTotPowOp d i (α - n - 1) ⟨ψ_ε, hψ_coord⟩‖ ^ 2 ≤
      (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro ψ_ε hψ_sub hψ_coord
  rw [re_inner_lowEnergyProj_self]
  exact norm_sq_momCoordTotPowOp_sub_le_of_mul_le hα hn i ha hε
    (domain_continuumHamiltonianOdd_le_totMomPowOp hα (lowEnergyProj_mem_domain _
      (isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ))
    (lowEnergyProj_totMom_dom_bound_odd hα f V hf_meas hV_loc hV_nn ha hfa hfb hε φ)

end LowEnergyMomentBoundsND

/-! ### 2. Even-$\alpha$ Continuum Velocity Bounds and `f²` Erratum Counterexample -/

section EvenAlpha

/-- Classical even-order velocity operator
`v_i = 2 k (p²)^(k - 1) (p_i f p² + p² f p_i) (p²)^(k - 1)` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`
for `α = 2 k` (`1 ≤ k`). -/
def schwartzVelEven (d k : ℕ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((2 * k : ℕ) : ℂ) • (((schwartzMomSq d) ^ (k - 1)).comp
    ((((schwartzMomCoord d i).comp ((smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))).comp (schwartzMomSq d))) +
      ((schwartzMomSq d).comp ((smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))).comp (schwartzMomCoord d i)))).comp
      ((schwartzMomSq d) ^ (k - 1))))

/-- Pointwise evaluation of `schwartzVelEven` on a Schwartz function `φ`. -/
@[simp, grind =]
theorem schwartzVelEven_apply (d k : ℕ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzVelEven d k i f φ =
      ((2 * k : ℕ) : ℂ) • ((schwartzMomSq d)^[k - 1])
        (schwartzMomCoord d i
          (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
            (schwartzMomSq d (((schwartzMomSq d)^[k - 1]) φ))) +
          schwartzMomSq d
            (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
              (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ)))) := by
  simp only [schwartzVelEven, smul_apply, ContinuousLinearMap.comp_apply, add_apply, clm_pow_apply]

/-- Repaired even-`α` velocity commutator on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`:
for `1 ≤ k` (`α = 2 k`) and temperate growth `f, V`,
`-i [x_i, H] φ = (2 k) (p²)^(k - 1) (p_i f p² + p² f p_i) (p²)^(k - 1) φ`. -/
theorem commutator_posOp_schwartzHamEven {d k : ℕ} (hk : 1 ≤ k) (i : Fin d)
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let Xi := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
    (-Complex.I) • (Xi (schwartzHamEven d k f V φ) - schwartzHamEven d k f V (Xi φ)) =
      schwartzVelEven d k i f φ := by
  intro Xi
  have hf_c : (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hf_temp
  have hV_c : (fun x : EuclideanSpace ℝ (Fin d) ↦ (V x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hV_temp
  have hxi_c : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  have hcomm_fn : ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ) (_ : g.HasTemperateGrowth)
      (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      Xi (smulLeftCLM ℂ g ψ) = smulLeftCLM ℂ g (Xi ψ) := fun g hg ψ ↦ by
    ext x
    rw [smulLeftCLM_apply_apply hxi_c, smulLeftCLM_apply_apply hg,
      smulLeftCLM_apply_apply hg, smulLeftCLM_apply_apply hxi_c]
    simp only [smul_eq_mul]; ring
  set Mf := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
  set MV := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (V x : ℂ))
  have h1 := schwartz_commutator_posOp_iterate_momSq i k (Mf (((schwartzMomSq d)^[k]) φ))
  have hX_split : Xi (schwartzHamEven d k f V φ) - schwartzHamEven d k f V (Xi φ) =
      (((2 * k : ℕ) : ℂ) * Complex.I) •
        (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) (Mf (((schwartzMomSq d)^[k]) φ))) +
          ((schwartzMomSq d)^[k]) (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ)))) := by
    rw [schwartzHamEven_apply, schwartzHamEven_apply, Xi.map_add]
    have hV_cancel : Xi (MV φ) - MV (Xi φ) = 0 := by rw [hcomm_fn _ hV_c φ, sub_self]
    have h2' : ((schwartzMomSq d)^[k]) (Mf (Xi (((schwartzMomSq d)^[k]) φ))) -
        ((schwartzMomSq d)^[k]) (Mf (((schwartzMomSq d)^[k]) (Xi φ))) =
        (((2 * k : ℕ) : ℂ) * Complex.I) •
          ((schwartzMomSq d)^[k])
            (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ))) := by
      have h2m := congrArg (fun ψ ↦ ((schwartzMomSq d) ^ k) (Mf ψ))
        (schwartz_commutator_posOp_iterate_momSq i k φ)
      simp only [map_sub, map_smul, clm_pow_apply] at h2m
      exact h2m
    calc Xi (((schwartzMomSq d)^[k]) (Mf (((schwartzMomSq d)^[k]) φ))) + Xi (MV φ) -
          (((schwartzMomSq d)^[k]) (Mf (((schwartzMomSq d)^[k]) (Xi φ))) + MV (Xi φ))
        = (Xi (((schwartzMomSq d)^[k]) (Mf (((schwartzMomSq d)^[k]) φ))) -
            ((schwartzMomSq d)^[k]) (Xi (Mf (((schwartzMomSq d)^[k]) φ)))) +
          (((schwartzMomSq d)^[k]) (Mf (Xi (((schwartzMomSq d)^[k]) φ))) -
            ((schwartzMomSq d)^[k]) (Mf (((schwartzMomSq d)^[k]) (Xi φ)))) +
          (Xi (MV φ) - MV (Xi φ)) := by
            rw [hcomm_fn _ hf_c]; abel
      _ = (((2 * k : ℕ) : ℂ) * Complex.I) •
            schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) (Mf (((schwartzMomSq d)^[k]) φ))) +
          (((2 * k : ℕ) : ℂ) * Complex.I) •
            ((schwartzMomSq d)^[k]) (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ))) +
          0 := by rw [h1, h2', hV_cancel]
      _ = (((2 * k : ℕ) : ℂ) * Complex.I) •
            (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) (Mf (((schwartzMomSq d)^[k]) φ))) +
              ((schwartzMomSq d)^[k])
                (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ)))) := by
            rw [add_zero, ← smul_add]
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hL : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ((schwartzMomSq d)^[k]) ψ = schwartzMomSq d (((schwartzMomSq d)^[k - 1]) ψ) := fun ψ ↦ by
    nth_rw 1 [← hk_succ, Function.iterate_succ_apply']
  have hR : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ((schwartzMomSq d)^[k]) ψ = ((schwartzMomSq d)^[k - 1]) (schwartzMomSq d ψ) := fun ψ ↦ by
    nth_rw 1 [← hk_succ, Function.iterate_succ_apply]
  rw [hX_split, smul_smul,
    show (-Complex.I) * (((2 * k : ℕ) : ℂ) * Complex.I) = ((2 * k : ℕ) : ℂ) by
      calc (-Complex.I) * (((2 * k : ℕ) : ℂ) * Complex.I)
          = ((2 * k : ℕ) : ℂ) * (-(Complex.I * Complex.I)) := by ring
        _ = ((2 * k : ℕ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, mul_one],
    schwartzVelEven_apply]
  congr 1
  rw [schwartzMomCoord_iterate_schwartzMomSq_comm i (k - 1), hL φ, hR]
  simp_rw [← clm_pow_apply (schwartzMomSq d) (k - 1), ← map_add]
  rfl

/-- **Source erratum counterexample (`f²` typo in even-`α` commutator)**:
for `d = 2` (`1 < d`), `k = 1` (`α = 2`), constant `f = 2` (`a = b = 2 > 0`), `V = 0` (`V ≥ 0`),
coordinate `i = 0`, and Gaussian `φ := SchwartzMap.gaussian (1 : ℂ) (by norm_num)`, the expression
`2 • (p_0 (f · p² φ) + p² (f² · p_0 φ))` differs from `-i [x_0, H] φ` both in Schwartz space
and in `Lp ℂ 2 volume`. -/
theorem erratum_even_velocity_commutator_f_sq_counterexample :
    let d : ℕ := 2
    let k : ℕ := 1
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 2
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    let i : Fin d := 0
    let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
    let Xi := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
    let Mf := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
    let MfSq := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ ((f x ^ 2 : ℝ) : ℂ))
    let paperFormula : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      ((2 * k : ℕ) : ℂ) • ((schwartzMomSq d)^[k - 1])
        (schwartzMomCoord d i (Mf (schwartzMomSq d (((schwartzMomSq d)^[k - 1]) φ))) +
          schwartzMomSq d (MfSq (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ))))
    (-Complex.I) • (Xi (schwartzHamEven d k f V φ) - schwartzHamEven d k f V (Xi φ)) ≠
        paperFormula ∧
      ((-Complex.I) • (Xi (schwartzHamEven d k f V φ) -
          schwartzHamEven d k f V (Xi φ))).toLp 2 volume ≠
        paperFormula.toLp 2 volume := by
  intro d k f V i φ Xi Mf MfSq paperFormula
  have hf_temp : f.HasTemperateGrowth := Function.HasTemperateGrowth.const 2
  have hV_temp : V.HasTemperateGrowth := Function.HasTemperateGrowth.const 0
  have hcomm := commutator_posOp_schwartzHamEven (show 1 ≤ k by omega) i hf_temp hV_temp φ
  rw [hcomm]
  have hdiff : paperFormula - schwartzVelEven d k i f φ =
      (4 : ℂ) • schwartzMomSq d (schwartzMomCoord d i φ) := by
    have hf2 : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) ψ = (2 : ℂ) • ψ := fun ψ ↦ by
      ext y
      have htg : (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp hf_temp
      rw [smulLeftCLM_apply_apply htg, smul_apply]
      simp only [f, Complex.ofReal_ofNat, smul_eq_mul]
    have hf4 : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), MfSq ψ = (4 : ℂ) • ψ := fun ψ ↦ by
      ext y
      dsimp only [MfSq]
      have hsq_temp :
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ((f x ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp (Function.HasTemperateGrowth.const (2 ^ 2))
      rw [smulLeftCLM_apply_apply hsq_temp, smul_apply]
      simp only [f, Complex.ofReal_pow, Complex.ofReal_ofNat, smul_eq_mul]
      norm_num
    ext x
    simp only [paperFormula, Mf, schwartzVelEven_apply, k, Nat.sub_self, Function.iterate_zero,
      id_eq, mul_one, Nat.cast_ofNat, hf2, hf4, map_smul, sub_apply, add_apply, smul_apply,
      smul_eq_mul]
    rw [← schwartzMomCoord_schwartzMomSq_comm i φ]
    ring
  have h_ne_sch : schwartzVelEven d k i f φ ≠ paperFormula := by
    intro heq
    have h0 : paperFormula - schwartzVelEven d k i f φ = 0 := sub_eq_zero.mpr heq.symm
    rw [hdiff] at h0
    have h𝓕 := congrArg (𝓕 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) h0
    rw [FourierTransform.fourier_zero, FourierTransform.fourier_smul,
      fourier_schwartzMomSq, fourier_schwartzMomCoord] at h𝓕
    have hξ_eq := congrArg (fun ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ ψ (euclBasisVec d i)) h𝓕
    have h2 : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
      have hfn : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ 2) =
          fun ξ ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by ext ξ; ring
      rw [show (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) =
          Complex.ofReal ∘ (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ 2) from rfl, hfn]
      exact Complex.hasTemperateGrowth_ofReal.comp
        ((Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq _))
    have hi_tg : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((2 * Real.pi * ξ i : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp
        ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth)
    rw [zero_apply, smul_apply, smulLeftCLM_apply_apply h2, smulLeftCLM_apply_apply hi_tg,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hξ_eq
    have hnorm_e : ‖euclBasisVec d i‖ = 1 := norm_euclBasisVec d i
    have hcoord_e : euclBasisVec d i i = 1 := euclBasisVec_apply_self d i
    have h𝓕φ : 𝓕 φ (euclBasisVec d i) ≠ 0 := by
      have hg : 𝓕 φ (euclBasisVec d i) =
          (Real.pi / (1 : ℂ)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) / 2 : ℂ) *
            Complex.exp (-Real.pi ^ 2 * ‖euclBasisVec d i‖ ^ 2 / (1 : ℂ)) := by
        have hfg := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d))
          (b := (1 : ℂ)) (by norm_num) (euclBasisVec d i)
        simpa [φ, fourier_coe, SchwartzMap.coe_gaussian] using hfg
      rw [hg]
      apply mul_ne_zero
      · apply Complex.cpow_ne_zero_iff.mpr
        left; simp [Real.pi_ne_zero]
      · exact Complex.exp_ne_zero _
    have hprod0 : (4 : ℂ) * (((2 * Real.pi * ‖euclBasisVec d i‖) ^ 2 : ℝ) : ℂ) *
        ((2 * Real.pi * euclBasisVec d i i : ℝ) : ℂ) * 𝓕 φ (euclBasisVec d i) = 0 := by
      linear_combination hξ_eq
    rcases mul_eq_zero.mp hprod0 with hleft | hF0
    · rcases mul_eq_zero.mp hleft with hleft2 | hc0
      · rcases mul_eq_zero.mp hleft2 with h4 | hsq0
        · norm_num at h4
        · rw [hnorm_e, mul_one] at hsq0
          have hpi : (2 * Real.pi) ^ 2 = 0 := Complex.ofReal_eq_zero.mp hsq0
          exact pow_ne_zero 2 Real.two_pi_pos.ne' hpi
      · rw [hcoord_e, mul_one] at hc0
        have hpi : 2 * Real.pi = 0 := Complex.ofReal_eq_zero.mp hc0
        exact Real.two_pi_pos.ne' hpi
    · exact h𝓕φ hF0
  exact ⟨h_ne_sch, fun hLp ↦ h_ne_sch (SchwartzMap.injective_toLp 2 volume hLp)⟩

/-- Sesquilinear even-`α` velocity form on `dom(totMomPowOp d α)` (`2 ≤ α`):
`B_i(u, w) = α * (⟪p_i p^(α - 2) u, f · p^α w⟫ + ⟪p^α u, f · p_i p^(α - 2) w⟫)`. -/
def velocityFormEven (d α : ℕ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x)
    (hfb : ∀ x, f x ≤ b) (hα : 2 ≤ α) (u w : (totMomPowOp d α).domain) : ℂ :=
  let F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  let heq : α - 2 + 1 = α - 1 := by omega
  let h1 : (u : Lp ℂ 2 volume) ∈ (totMomPowOp d (α - 2 + 1)).domain :=
    heq.symm ▸ totMomPowOp_domain_antitone d (Nat.sub_le α 1) u.2
  let h2 : (w : Lp ℂ 2 volume) ∈ (totMomPowOp d (α - 2 + 1)).domain :=
    heq.symm ▸ totMomPowOp_domain_antitone d (Nat.sub_le α 1) w.2
  let hu_coord : (u : Lp ℂ 2 volume) ∈ (momCoordTotPowOp d i (α - 2)).domain :=
    mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i h1
  let hw_coord : (w : Lp ℂ 2 volume) ∈ (momCoordTotPowOp d i (α - 2)).domain :=
    mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i h2
  (α : ℂ) *
    (⟪momCoordTotPowOp d i (α - 2) ⟨(u : _), hu_coord⟩, F (totMomPowOp d α w)⟫_ℂ +
      ⟪totMomPowOp d α u, F (momCoordTotPowOp d i (α - 2) ⟨(w : _), hw_coord⟩)⟫_ℂ)

/-- Compatibility of `velocityFormEven` with `schwartzVelEven` for `α = 2 k` (`1 ≤ k`). -/
theorem velocityFormEven_schwartz_eq {d k : ℕ} (hk : 1 ≤ k) (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_temp : f.HasTemperateGrowth)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    velocityFormEven d (2 * k) i f hf_temp.1.continuous.measurable.aemeasurable ha hfa hfb
        (by omega)
        ⟨φ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k) φ⟩
        ⟨ψ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k) ψ⟩ =
      ⟪φ.toLp 2 volume, (schwartzVelEven d k i f ψ).toLp 2 volume⟫_ℂ := by
  have heq : 2 * k - 2 = 2 * (k - 1) := by omega
  have hmc : ∀ (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (hm : χ.toLp 2 volume ∈ (momCoordTotPowOp d i (2 * k - 2)).domain),
      momCoordTotPowOp d i (2 * k - 2) ⟨χ.toLp 2 volume, hm⟩ =
        (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) χ)).toLp 2 volume := fun χ hm ↦
    (momCoordTotPowOp_eq_of_eq i heq hm
      (schwartz_mem_momCoordTotPowOp_domain d i (2 * (k - 1)) χ)).trans
      (momCoordTotPowOp_even_schwartz_apply d i (k - 1) χ)
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hL : ∀ χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ((schwartzMomSq d)^[k]) χ = schwartzMomSq d (((schwartzMomSq d)^[k - 1]) χ) := fun χ ↦ by
    nth_rw 1 [← hk_succ, Function.iterate_succ_apply']
  have hR : ∀ χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ((schwartzMomSq d)^[k]) χ = ((schwartzMomSq d)^[k - 1]) (schwartzMomSq d χ) := fun χ ↦ by
    nth_rw 1 [← hk_succ, Function.iterate_succ_apply]
  have h_sa_coord : ∀ (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ⟪(schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ₁)).toLp 2 volume,
        φ₂.toLp 2 volume⟫_ℂ =
      ⟪φ₁.toLp 2 volume,
        (((schwartzMomSq d)^[k - 1]) (schwartzMomCoord d i φ₂)).toLp 2 volume⟫_ℂ := by
    intro φ₁ φ₂
    rw [schwartzMomCoord_iterate_schwartzMomSq_comm, inner_iterate_schwartzMomSq_toLp,
      inner_schwartzMomCoord_toLp, ← schwartzMomCoord_iterate_schwartzMomSq_comm]
  have h_sa_tot : ∀ (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ⟪(((schwartzMomSq d)^[k]) φ₁).toLp 2 volume, φ₂.toLp 2 volume⟫_ℂ =
      ⟪φ₁.toLp 2 volume, (((schwartzMomSq d)^[k]) φ₂).toLp 2 volume⟫_ℂ :=
    inner_iterate_schwartzMomSq_toLp k
  unfold velocityFormEven
  dsimp only
  rw [hmc φ _, hmc ψ _, totMomPowOp_even_schwartz_apply, totMomPowOp_even_schwartz_apply,
    l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb,
    l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb,
    h_sa_coord, h_sa_tot, hL ψ,
    hR (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
      (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) ψ))),
    ← inner_add_right, ← inner_smul_right, schwartzVelEven_apply]
  simp only [← clm_pow_apply (schwartzMomSq d) (k - 1),
    ← toLpCLM_apply (𝕜 := ℂ) (μ := volume), ← map_add, ← map_smul]

/-- **Even-`α` Ehrenfest identity** on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`:
`-i * (⟪x_i φ, H φ⟫ - ⟪H φ, x_i φ⟫) = velocityFormEven d (2 k) i f φ φ`. -/
theorem ehrenfest_posOp_schwartzHamEven {d k : ℕ} (hk : 1 ≤ k) (i : Fin d)
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let hf_meas := hf_temp.1.continuous.measurable.aemeasurable
    let hV_loc := hV_temp.1.continuous.locallyIntegrable
    let H := continuumHamiltonianEven d (2 * k) f V hf_meas hV_loc hV_nn ha hfa hfb
    let hx_dom := schwartz_mem_posOp_domain d i φ
    let hH_dom :=
      schwartz_mem_continuumHamiltonianEven_domain (k := k) hf_temp hV_temp hV_nn ha hfa hfb φ
    (-Complex.I) * (⟪posOp d i ⟨φ.toLp 2 volume, hx_dom⟩, H ⟨φ.toLp 2 volume, hH_dom⟩⟫_ℂ -
        ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, posOp d i ⟨φ.toLp 2 volume, hx_dom⟩⟫_ℂ) =
      velocityFormEven d (2 * k) i f hf_meas ha hfa hfb (by omega)
        ⟨φ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k) φ⟩
        ⟨φ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k) φ⟩ := by
  intro hf_meas hV_loc H hx_dom hH_dom
  have hSA :=
    isSelfAdjoint_continuumHamiltonianEven d (2 * k) f V hf_meas hV_loc hV_nn ha hfa hfb
  have hX_sa := isSelfAdjoint_posOp d i
  let Xi := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
  have hx_eq : posOp d i ⟨φ.toLp 2 volume, hx_dom⟩ = (Xi φ).toLp 2 volume :=
    posOp_schwartz_apply d i φ
  have hH_eq : H ⟨φ.toLp 2 volume, hH_dom⟩ = (schwartzHamEven d k f V φ).toLp 2 volume :=
    continuumHamiltonianEven_schwartz_apply (k := k) hf_temp hV_temp hV_nn ha hfa hfb φ
  have hH_Xφ : H ⟨(Xi φ).toLp 2 volume,
      schwartz_mem_continuumHamiltonianEven_domain (k := k) hf_temp hV_temp hV_nn ha hfa hfb
        (Xi φ)⟩ =
      (schwartzHamEven d k f V (Xi φ)).toLp 2 volume :=
    continuumHamiltonianEven_schwartz_apply (k := k) hf_temp hV_temp hV_nn ha hfa hfb (Xi φ)
  have hx_Hφ : posOp d i ⟨(schwartzHamEven d k f V φ).toLp 2 volume,
      schwartz_mem_posOp_domain d i (schwartzHamEven d k f V φ)⟩ =
      (Xi (schwartzHamEven d k f V φ)).toLp 2 volume :=
    posOp_schwartz_apply d i (schwartzHamEven d k f V φ)
  have h1 : ⟪posOp d i ⟨φ.toLp 2 volume, hx_dom⟩, H ⟨φ.toLp 2 volume, hH_dom⟩⟫_ℂ =
      ⟪φ.toLp 2 volume, (Xi (schwartzHamEven d k f V φ)).toLp 2 volume⟫_ℂ := by
    rw [hH_eq]
    calc ⟪posOp d i ⟨φ.toLp 2 volume, hx_dom⟩, (schwartzHamEven d k f V φ).toLp 2 volume⟫_ℂ
        = ⟪φ.toLp 2 volume, posOp d i ⟨(schwartzHamEven d k f V φ).toLp 2 volume,
            schwartz_mem_posOp_domain d i (schwartzHamEven d k f V φ)⟩⟫_ℂ :=
          hX_sa.isFormalAdjoint ⟨φ.toLp 2 volume, hx_dom⟩
            ⟨(schwartzHamEven d k f V φ).toLp 2 volume, schwartz_mem_posOp_domain d i _⟩
      _ = ⟪φ.toLp 2 volume, (Xi (schwartzHamEven d k f V φ)).toLp 2 volume⟫_ℂ := by rw [hx_Hφ]
  have h2 : ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, posOp d i ⟨φ.toLp 2 volume, hx_dom⟩⟫_ℂ =
      ⟪φ.toLp 2 volume, (schwartzHamEven d k f V (Xi φ)).toLp 2 volume⟫_ℂ := by
    rw [hx_eq]
    calc ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, (Xi φ).toLp 2 volume⟫_ℂ
        = ⟪φ.toLp 2 volume, H ⟨(Xi φ).toLp 2 volume,
            schwartz_mem_continuumHamiltonianEven_domain (k := k) hf_temp hV_temp hV_nn ha hfa hfb
              (Xi φ)⟩⟫_ℂ :=
          hSA.isFormalAdjoint ⟨φ.toLp 2 volume, hH_dom⟩
            ⟨(Xi φ).toLp 2 volume,
              schwartz_mem_continuumHamiltonianEven_domain (k := k) hf_temp hV_temp hV_nn ha hfa
                hfb (Xi φ)⟩
      _ = ⟪φ.toLp 2 volume, (schwartzHamEven d k f V (Xi φ)).toLp 2 volume⟫_ℂ := by rw [hH_Xφ]
  rw [h1, h2, velocityFormEven_schwartz_eq hk i hf_temp ha hfa hfb φ φ,
    ← inner_sub_right, ← inner_smul_right,
    ← commutator_posOp_schwartzHamEven hk i hf_temp hV_temp φ]
  simp only [← toLpCLM_apply (𝕜 := ℂ) (μ := volume), map_smul, map_sub]; rfl

/-- Low-energy time-evolved even-`α` coordinate velocity expectation value
`velocityFormEven d α i f (e^{-i H t} ℙ_ε φ, e^{-i H t} ℙ_ε φ)`. -/
def lowEnergyVelExpEven (d α : ℕ) (i : Fin d) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (hα : 2 ≤ α) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ℂ :=
  let H := continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH := isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH0 := isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
  let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
  have hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
    domain_continuumHamiltonianEven_le_totMomPowOp
      (timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t)
  velocityFormEven d α i f hf_meas ha hfa hfb hα ⟨ψ_t, hψ_dom⟩ ⟨ψ_t, hψ_dom⟩

private lemma timeEvolution_lowEnergyProj_even_totMom_dom_bound {d α : ℕ}
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let H := continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH0 := isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
    let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
    let hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
      domain_continuumHamiltonianEven_le_totMomPowOp
        (timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t)
    (⟪totMomPowOp d α ⟨ψ_t, hψ_dom⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb (totMomPowOp d α ⟨ψ_t, hψ_dom⟩)⟫_ℂ).re ≤
      ε * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re ∧
      a * ‖totMomPowOp d α ⟨ψ_t, hψ_dom⟩‖ ^ 2 ≤ ε * ‖ψ_t‖ ^ 2 := by
  intro H hH hH0 ψ_t hψ_dom
  have hcomm := congrArg (fun T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦ T (lowEnergyProj H hH ε φ))
    (commute_timeEvolution_lowEnergyProj H hH t ε).eq
  change (timeEvolution H hH t) ((lowEnergyProj H hH ε) ((lowEnergyProj H hH ε) φ)) =
    (lowEnergyProj H hH ε) ((timeEvolution H hH t) ((lowEnergyProj H hH ε) φ)) at hcomm
  rw [lowEnergyProj_apply_self] at hcomm
  have hproj_eq : lowEnergyProj H hH ε ψ_t = ψ_t := hcomm.symm
  have hHdom : lowEnergyProj H hH ε ψ_t ∈ H.domain := lowEnergyProj_mem_domain hH hH0 hε ψ_t
  have hHdom' : ψ_t ∈ H.domain := timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t
  have hinner := inner_continuumHamiltonianEven ⟨ψ_t, hHdom'⟩ ⟨ψ_t, hHdom'⟩
  have hVnn : 0 ≤ (⟪MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
      ⟨ψ_t, domain_continuumHamiltonianEven_le_sqrt_V hHdom'⟩,
      MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
        ⟨ψ_t, domain_continuumHamiltonianEven_le_sqrt_V hHdom'⟩⟫_ℂ).re := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]; exact sq_nonneg _
  have hle_H := re_inner_apply_lowEnergyProj_le hH hH0 hε ψ_t
  have hH_eq : H ⟨lowEnergyProj H hH ε ψ_t, hHdom⟩ = H ⟨ψ_t, hHdom'⟩ := by
    congr 1; exact Subtype.ext hproj_eq
  have hle_H' : (⟪ψ_t, H ⟨ψ_t, hHdom'⟩⟫_ℂ).re ≤ ε * ‖ψ_t‖ ^ 2 := by
    calc (⟪ψ_t, H ⟨ψ_t, hHdom'⟩⟫_ℂ).re
        = (⟪lowEnergyProj H hH ε ψ_t, H ⟨lowEnergyProj H hH ε ψ_t, hHdom⟩⟫_ℂ).re := by
          rw [hH_eq, hproj_eq]
      _ ≤ ε * ‖lowEnergyProj H hH ε ψ_t‖ ^ 2 := hle_H
      _ = ε * ‖ψ_t‖ ^ 2 := by rw [hproj_eq]
  have hkin_le : (⟪totMomPowOp d α ⟨ψ_t, hψ_dom⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb (totMomPowOp d α ⟨ψ_t, hψ_dom⟩)⟫_ℂ).re ≤
      ε * ‖ψ_t‖ ^ 2 := by
    have hre := congrArg Complex.re hinner
    rw [Complex.add_re] at hre
    linarith
  have hnorm_eq : ‖ψ_t‖ ^ 2 = (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
    rw [norm_timeEvolution_apply H hH t (lowEnergyProj H hH ε φ),
      ← re_inner_lowEnergyProj_self H hH ε φ]
  refine ⟨hnorm_eq ▸ hkin_le, ?_⟩
  exact (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb _).1.trans hkin_le

/-- Even-`α` cross-term bound:
`‖⟪p_i p^(α - 2) ψ_t, f · p^α ψ_t⟫‖ ≤`
`√(b * ‖p_i p^(α - 2) ψ_t‖² * Re ⟪p^α ψ_t, f · p^α ψ_t⟫)`. -/
theorem norm_crossTermEven_lowEnergy_le {d α : ℕ} (hα : 2 ≤ α) (i : Fin d)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let ψ_t := timeEvolution (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) t
      (lowEnergyProj (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ)
    let hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
      domain_continuumHamiltonianEven_le_totMomPowOp (timeEvolution_lowEnergyProj_mem_domain
        (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ t)
    let hψ_coord : ψ_t ∈ (momCoordTotPowOp d i (α - 2)).domain := by
      have heq : α - 2 + 1 = α - 1 := by omega
      exact mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
        (heq.symm ▸ totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom)
    ‖⟪momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord⟩,
        l2BoundedRealMul volume f hf_meas ha.le hfa hfb (totMomPowOp d α ⟨ψ_t, hψ_dom⟩)⟫_ℂ‖ ≤
      Real.sqrt (b * ‖momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord⟩‖ ^ 2 *
        (⟪totMomPowOp d α ⟨ψ_t, hψ_dom⟩,
          l2BoundedRealMul volume f hf_meas ha.le hfa hfb
            (totMomPowOp d α ⟨ψ_t, hψ_dom⟩)⟫_ℂ).re) := by
  intro ψ_t hψ_dom hψ_coord
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  set u := momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord⟩
  set w := totMomPowOp d α ⟨ψ_t, hψ_dom⟩
  have hcs := norm_inner_l2BoundedRealMul_le_sqrt volume f hf_meas ha.le hfa hfb u w
  have hu_le : (⟪u, F u⟫_ℂ).re ≤ b * ‖u‖ ^ 2 :=
    (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb u).2
  have hw_nn : 0 ≤ (⟪w, F w⟫_ℂ).re :=
    (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb w).1
  exact hcs.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hu_le hw_nn))

/-- Squared coordinate velocity bound:
`‖lowEnergyVelExpEven ... i ... t φ‖² ≤`
`4 α² b * Re ⟪p^α ψ_t, f p^α ψ_t⟫ * ‖p_i p^(α - 2) ψ_t‖²`. -/
theorem sq_norm_lowEnergyVelExpEven_le {d α : ℕ} (hα : 2 ≤ α) (i : Fin d)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let ψ_t := timeEvolution (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) t
      (lowEnergyProj (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ)
    let hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
      domain_continuumHamiltonianEven_le_totMomPowOp (timeEvolution_lowEnergyProj_mem_domain
        (isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb)
        (isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ t)
    let hψ_coord : ψ_t ∈ (momCoordTotPowOp d i (α - 2)).domain := by
      have heq : α - 2 + 1 = α - 1 := by omega
      exact mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
        (heq.symm ▸ totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom)
    ‖lowEnergyVelExpEven d α i f V hf_meas hV_loc hV_nn ha hfa hfb hα hε t φ‖ ^ 2 ≤
      4 * (α : ℝ) ^ 2 * b *
        (⟪totMomPowOp d α ⟨ψ_t, hψ_dom⟩,
          l2BoundedRealMul volume f hf_meas ha.le hfa hfb
            (totMomPowOp d α ⟨ψ_t, hψ_dom⟩)⟫_ℂ).re *
        ‖momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord⟩‖ ^ 2 := by
  intro ψ_t hψ_dom hψ_coord
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  set u := momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord⟩
  set w := totMomPowOp d α ⟨ψ_t, hψ_dom⟩
  have hconj : ⟪w, F u⟫_ℂ = starRingEnd ℂ ⟪u, F w⟫_ℂ := by
    have hF_adj := ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (isSelfAdjoint_l2BoundedRealMul volume f hf_meas ha.le hfa hfb)
    calc ⟪w, F u⟫_ℂ = ⟪F.adjoint w, u⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left F u w).symm
      _ = ⟪F w, u⟫_ℂ := by rw [hF_adj]
      _ = starRingEnd ℂ ⟪u, F w⟫_ℂ := (inner_conj_symm _ _).symm
  have hnorm_conj : ‖⟪w, F u⟫_ℂ‖ = ‖⟪u, F w⟫_ℂ‖ := by
    rw [hconj, Complex.norm_conj]
  have hcross :=
    norm_crossTermEven_lowEnergy_le hα i f V hf_meas hV_loc hV_nn ha hfa hfb hε t φ
  have hb_nn : 0 ≤ b := le_trans ha.le ((hfa 0).trans (hfb 0))
  have hw_nn : 0 ≤ (⟪w, F w⟫_ℂ).re :=
    (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb w).1
  have hnorm_le : ‖lowEnergyVelExpEven d α i f V hf_meas hV_loc hV_nn ha hfa hfb hα hε t φ‖ ≤
      2 * (α : ℝ) * Real.sqrt (b * ‖u‖ ^ 2 * (⟪w, F w⟫_ℂ).re) := by
    change ‖(α : ℂ) * (⟪u, F w⟫_ℂ + ⟪w, F u⟫_ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    calc (α : ℝ) * ‖⟪u, F w⟫_ℂ + ⟪w, F u⟫_ℂ‖
        ≤ (α : ℝ) * (‖⟪u, F w⟫_ℂ‖ + ‖⟪w, F u⟫_ℂ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg α)
      _ = 2 * (α : ℝ) * ‖⟪u, F w⟫_ℂ‖ := by rw [hnorm_conj]; ring
      _ ≤ 2 * (α : ℝ) * Real.sqrt (b * ‖u‖ ^ 2 * (⟪w, F w⟫_ℂ).re) :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  refine hsq.trans_eq ?_
  ring

/-- **Headline even-`α` $d$-dimensional Euclidean velocity bound**:
for `2 ≤ α`, `0 ≤ ε`, `t : ℝ`, and `φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`,
`√(∑ i, ‖v_i(t)‖²) ≤ 2 α √b a^((1 - α)/(2 α)) ε^(1 - 1/(2 α)) Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_lowEnergyVelExpEven_le {d α : ℕ} (hα : 2 ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let H := continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
    Real.sqrt (∑ i : Fin d,
        ‖lowEnergyVelExpEven d α i f V hf_meas hV_loc hV_nn ha hfa hfb hα hε t φ‖ ^ 2) ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
  intro H hH
  let hH0 := isNonnegative_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb
  let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
  have hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
    domain_continuumHamiltonianEven_le_totMomPowOp
      (timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t)
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  set w := totMomPowOp d α ⟨ψ_t, hψ_dom⟩
  set C := (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
  have hC_nn : 0 ≤ C := by
    change 0 ≤ (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
    rw [re_inner_lowEnergyProj_self]; exact sq_nonneg _
  have hb_nn : 0 ≤ b := le_trans ha.le ((hfa 0).trans (hfb 0))
  have hbounds := timeEvolution_lowEnergyProj_even_totMom_dom_bound (α := α) f V hf_meas hV_loc
    hV_nn ha hfa hfb hε t φ
  have hkin_le : (⟪w, F w⟫_ℂ).re ≤ ε * C := hbounds.1
  have hdom_bd : a * ‖w‖ ^ 2 ≤ ε * ‖ψ_t‖ ^ 2 := hbounds.2
  have heq : α - 2 + 1 = α - 1 := by omega
  have hdom_sub : ψ_t ∈ (totMomPowOp d (α - 2 + 1)).domain :=
    heq.symm ▸ totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom
  have hsum_planch := sum_norm_sq_momCoordTotPowOp_eq hdom_sub
  have htot_sub_bd : ‖totMomPowOp d (α - 2 + 1) ⟨ψ_t, hdom_sub⟩‖ ^ 2 ≤
      (ε / a) ^ (1 - 1 / (α : ℝ)) * C := by
    rw [totMomPowOp_eq_of_eq heq hdom_sub
      (totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom)]
    have hmom := norm_sq_totMomPowOp_sub_le_of_mul_le (n := 1) (by omega : 1 ≤ α)
      (by omega : 1 ≤ α) ha hε hψ_dom hdom_bd
    have hnorm_ψ : ‖ψ_t‖ ^ 2 = C := by
      rw [norm_timeEvolution_apply H hH t (lowEnergyProj H hH ε φ)]
      exact (re_inner_lowEnergyProj_self H hH ε φ).symm
    rw [hnorm_ψ] at hmom
    simpa only [Nat.cast_one] using hmom
  have hsum_coord : ∑ i : Fin d,
      ‖lowEnergyVelExpEven d α i f V hf_meas hV_loc hV_nn ha hfa hfb hα hε t φ‖ ^ 2 ≤
      4 * (α : ℝ) ^ 2 * b * (⟪w, F w⟫_ℂ).re *
        ∑ i : Fin d, ‖momCoordTotPowOp d i (α - 2)
          ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hdom_sub⟩‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact sq_norm_lowEnergyVelExpEven_le hα i f V hf_meas hV_loc hV_nn ha hfa hfb hε t φ
  rw [hsum_planch] at hsum_coord
  have hw_nn : 0 ≤ (⟪w, F w⟫_ℂ).re :=
    (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb w).1
  have htot_bd : 4 * (α : ℝ) ^ 2 * b * (⟪w, F w⟫_ℂ).re *
      ‖totMomPowOp d (α - 2 + 1) ⟨ψ_t, hdom_sub⟩‖ ^ 2 ≤
      (4 * (α : ℝ) ^ 2 * b * (ε * (ε / a) ^ (1 - 1 / (α : ℝ)))) * C ^ 2 := by
    calc 4 * (α : ℝ) ^ 2 * b * (⟪w, F w⟫_ℂ).re *
          ‖totMomPowOp d (α - 2 + 1) ⟨ψ_t, hdom_sub⟩‖ ^ 2
        ≤ 4 * (α : ℝ) ^ 2 * b * (ε * C) * ((ε / a) ^ (1 - 1 / (α : ℝ)) * C) := by
          gcongr
      _ = (4 * (α : ℝ) ^ 2 * b * (ε * (ε / a) ^ (1 - 1 / (α : ℝ)))) * C ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt (hsum_coord.trans htot_bd)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    show 4 * (α : ℝ) ^ 2 = (2 * (α : ℝ)) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq hC_nn] at hsqrt
  refine hsqrt.trans_eq ?_
  rw [sqrt_mul_rpow_div_one_sub_eq ha (by omega : 1 ≤ α) hε]
  ring

/-- Concrete intended-domain non-vacuity witness in `d = 2` (`1 < d`), even `α = 2`,
non-constant `f(x) = 1 + e^{-‖x‖²}`, nonzero `V(x) = e^{-‖x‖²}`. -/
theorem exists_continuumEven_witness :
    let d : ℕ := 2
    let α : ℕ := 2
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 + Real.exp (-‖x‖ ^ 2)
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    let hf_meas : AEMeasurable f volume :=
      ((Function.HasTemperateGrowth.const 1).add
        (hasTemperateGrowth_gaussianEucl d)).1.continuous.measurable.aemeasurable
    let hV_loc : LocallyIntegrable V volume :=
      (hasTemperateGrowth_gaussianEucl d).1.continuous.locallyIntegrable
    have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ Real.exp_nonneg _
    have hfa : ∀ x, (1 : ℝ) ≤ f x := fun x ↦ le_add_of_nonneg_right (Real.exp_nonneg _)
    have hfb : ∀ x, f x ≤ 2 := fun x ↦ by
      have hle : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      linarith
    let H := continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
    let hH :=
      isSelfAdjoint_continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
    1 < d ∧ ∃ (ε : ℝ) (hε : 0 < ε)
      (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      ψ ≠ 0 ∧ lowEnergyProj H hH ε ψ = ψ ∧
        ∀ t : ℝ, Real.sqrt (∑ i : Fin d,
          ‖lowEnergyVelExpEven d α i f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb (by omega)
            hε.le t ψ‖ ^ 2) ≤
          2 * 2 * Real.sqrt 2 * (1 : ℝ) ^ ((1 - (2 : ℝ)) / (2 * 2)) *
            ε ^ (1 - 1 / ((2 : ℝ) * 2)) * (⟪ψ, lowEnergyProj H hH ε ψ⟫_ℂ).re := by
  let d : ℕ := 2
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 + Real.exp (-‖x‖ ^ 2)
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hf_temp : f.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).add (hasTemperateGrowth_gaussianEucl d)
  have hV_temp : V.HasTemperateGrowth := hasTemperateGrowth_gaussianEucl d
  have hf_meas : AEMeasurable f volume := hf_temp.1.continuous.measurable.aemeasurable
  have hV_loc : LocallyIntegrable V volume := hV_temp.1.continuous.locallyIntegrable
  have hfa : ∀ x, (1 : ℝ) ≤ f x := fun x ↦ le_add_of_nonneg_right (Real.exp_nonneg _)
  have hfb : ∀ x, f x ≤ 2 := fun x ↦ by
    have hle : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
    linarith
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ Real.exp_nonneg _
  let H := continuumHamiltonianEven d 2 f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
  let hH :=
    isSelfAdjoint_continuumHamiltonianEven d 2 f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
  let φ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  let u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := φ₀.toLp 2 volume
  have hu₀_ne : u₀ ≠ 0 := schwartz_gaussian_toLp_ne_zero
  have hu₀_dom : u₀ ∈ H.domain :=
    schwartz_mem_continuumHamiltonianEven_domain (k := 1) hf_temp hV_temp hV_nn zero_lt_one
      hfa hfb φ₀
  let ε : ℝ := max ((⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re / ‖u₀‖ ^ 2 + 1) 1
  have hε : 0 < ε := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlt : (⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re < ε * ‖u₀‖ ^ 2 := by
    have hn_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀_ne)
    have h1 : (⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re / ‖u₀‖ ^ 2 < ε :=
      lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    exact (div_lt_iff₀ hn_pos).mp h1
  let ψ := lowEnergyProj H hH ε u₀
  have hψ_ne : ψ ≠ 0 := lowEnergyProj_ne_zero_of_re_inner_lt hH ⟨u₀, hu₀_dom⟩ hlt
  refine ⟨by omega, ε, hε, ψ, hψ_ne, lowEnergyProj_apply_self H hH ε u₀, fun t ↦ ?_⟩
  exact norm_lowEnergyVelExpEven_le (d := 2) (α := 2) (by omega) f V hf_meas hV_loc hV_nn
    zero_lt_one hfa hfb hε.le t ψ

end EvenAlpha

end Papers.arxiv_2310_02856

end
