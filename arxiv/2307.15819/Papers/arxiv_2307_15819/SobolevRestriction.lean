module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.AlgebraCalc
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Sobolev Restriction Spaces `H^s(S)` and Localized Eigenmodes

This module constructs the restricted Sobolev quotient space `H^s(S)` for subsets
`S \subseteq \mathbb{R}^N`, smooth compactly supported cutoffs on bounded sets, localized plane-wave
eigenmodes `\phi_{\xi,S} = \frac{\rho_S}{|S|} e^{i\langle \xi, x \rangle}`, and the phase
equivalence `e^{i(\nu - \xi)\cdot x \rho_S} \phi_{\xi,S} = \phi_{\nu,S}` in `H^s(S)` used in
Corollary 1.2 (`thm:eigenmodes`) of `arXiv:2307.15819`.

## Main declarations

* `Papers.«arxiv-2307.15819».restrictL2CLM`: contractive `ℂ`-linear restriction map
  `H^s(\mathbb{R}^N, \mathbb{C}) \to L^2(S, \mathbb{C})` (`0 \le s`).
* `Papers.«arxiv-2307.15819».zeroOnSetSubmodule`: closed submodule of `H^s` states vanishing
  almost everywhere on `S`.
* `Papers.«arxiv-2307.15819».RestrictionStateSpace`, `Papers.«arxiv-2307.15819».restrictToSet`:
  quotient Sobolev space `H^s(S) = H^s(\mathbb{R}^N, \mathbb{C}) / \ker(\cdot|_S)` and
  contractive quotient map.
* `Papers.«arxiv-2307.15819».exists_contDiff_cutoff_of_isBounded`: existence of a smooth
  compactly supported cutoff `\rho_S` equal to `1` on any bounded `S \subseteq \mathbb{R}^N`.
* `Papers.«arxiv-2307.15819».eigenmodeSchwartz`, `Papers.«arxiv-2307.15819».eigenmodeState`:
  localized eigenmodes `\phi_{\xi,S} = \frac{\rho_S}{|S|} e^{i\langle \xi, \cdot \rangle}` in
  Schwartz space and `H^s(\mathbb{R}^N, \mathbb{C})`.
* `Papers.«arxiv-2307.15819».eigenmodePhaseSchwartz`,
  `Papers.«arxiv-2307.15819».eigenmodePhaseRealState`: localized linear phase
  `x \mapsto \langle \nu - \xi, x \rangle \rho_S(x)` in `H^r(\mathbb{R}^N, \mathbb{R})`.
* `Papers.«arxiv-2307.15819».restrictToSet_expMulCLM_eigenmodeState_eq`: exact identity
  `e^{i\langle \nu - \xi, \cdot \rangle \rho_S} \phi_{\xi,S} = \phi_{\nu,S}` in `H^s(S)` for
  `s > N/2`.

## Source correspondence

* Section 1.2 (`thm:eigenmodes`, lines 120–129) and Section 6 (lines 751–752) of
  `revised_ale_2.tex`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap BesselPotentialSpace ENNReal ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2307_15819

/-! ### 1. Restriction to `L^2(S)` and the Quotient Sobolev Space `H^s(S)` -/

/-- Contractive `ℂ`-linear restriction map sending `u ∈ H^s(\mathbb{R}^N, \mathbb{C})` (`0 ≤ s`)
to its `L^2(S, \mathbb{C})` representative. -/
def restrictL2CLM (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N)) :
    StateSpace N s →L[ℂ] Lp ℂ 2 (volume.restrict S) :=
  (MeasureTheory.LpToLpRestrictCLM (Space N) ℂ ℂ volume 2 S).comp (toL2 hs)

@[simp]
theorem restrictL2CLM_apply (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    restrictL2CLM N hs S u =
      MeasureTheory.LpToLpRestrictCLM (Space N) ℂ ℂ volume 2 S (toL2 hs u) := by
  rw [restrictL2CLM, ContinuousLinearMap.comp_apply]

theorem restrictL2CLM_coeFn {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    (restrictL2CLM N hs S u : Space N → ℂ) =ᵐ[volume.restrict S]
      (toL2 hs u : Space N → ℂ) :=
  MeasureTheory.LpToLpRestrictCLM_coeFn ℂ S (toL2 hs u)

theorem norm_restrictL2CLM_apply_le {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    ‖restrictL2CLM N hs S u‖ ≤ ‖u‖ := by
  rw [restrictL2CLM_apply, Lp.norm_def,
    eLpNorm_congr_ae (MeasureTheory.LpToLpRestrictCLM_coeFn ℂ S (toL2 hs u))]
  refine (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans ?_
  rw [← Lp.norm_def]
  exact norm_toL2_le hs u

theorem norm_restrictL2CLM_le (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N)) :
    ‖restrictL2CLM N hs S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]
    exact norm_restrictL2CLM_apply_le hs S u

/-- Closed `ℂ`-submodule of `H^s(\mathbb{R}^N, \mathbb{C})` consisting of states whose `L^2`
representative vanishes almost everywhere on `S`. -/
def zeroOnSetSubmodule (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N)) :
    Submodule ℂ (StateSpace N s) :=
  LinearMap.ker (restrictL2CLM N hs S).toLinearMap

@[simp]
theorem mem_zeroOnSetSubmodule_iff {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    u ∈ zeroOnSetSubmodule N hs S ↔ (toL2 hs u : Space N → ℂ) =ᵐ[volume.restrict S] 0 := by
  rw [zeroOnSetSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hu
    have hcoe : (restrictL2CLM N hs S u : Space N → ℂ) =ᵐ[volume.restrict S]
        ((0 : Lp ℂ 2 (volume.restrict S)) : Space N → ℂ) := by
      rw [hu]
    exact (restrictL2CLM_coeFn hs S u).symm.trans
      (hcoe.trans (Lp.coeFn_zero ℂ 2 (volume.restrict S)))
  · intro hu
    refine Lp.ext ?_
    exact (restrictL2CLM_coeFn hs S u).trans
      (hu.trans (Lp.coeFn_zero ℂ 2 (volume.restrict S)).symm)

theorem isClosed_zeroOnSetSubmodule (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N)) :
    IsClosed (zeroOnSetSubmodule N hs S : Set (StateSpace N s)) :=
  (isClosed_singleton (x := (0 : Lp ℂ 2 (volume.restrict S)))).preimage
    (restrictL2CLM N hs S).continuous

theorem zeroOnSetSubmodule_antitone {N : ℕ} {s : ℝ} (hs : 0 ≤ s) {S T : Set (Space N)}
    (hST : S ⊆ T) :
    zeroOnSetSubmodule N hs T ≤ zeroOnSetSubmodule N hs S := by
  intro u hu
  rw [mem_zeroOnSetSubmodule_iff] at hu ⊢
  exact ae_mono (Measure.restrict_mono hST le_rfl) hu

/-- Quotient Sobolev space `H^s(S) = H^s(\mathbb{R}^N, \mathbb{C}) / \{ u \in H^s : u|_S = 0 \}`
equipped with the quotient seminormed space structure from `Submodule.Quotient`. -/
abbrev RestrictionStateSpace (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N)) :=
  StateSpace N s ⧸ zeroOnSetSubmodule N hs S

/-- Contractive `ℂ`-linear quotient restriction map `H^s(\mathbb{R}^N, \mathbb{C}) \to H^s(S)`. -/
def restrictToSet (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N)) :
    StateSpace N s →L[ℂ] RestrictionStateSpace N hs S :=
  LinearMap.mkContinuous (zeroOnSetSubmodule N hs S).mkQ 1 fun u ↦ by
    rw [one_mul, Submodule.mkQ_apply]
    exact Submodule.Quotient.norm_mk_le (zeroOnSetSubmodule N hs S) u

@[simp]
theorem restrictToSet_apply (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    restrictToSet N hs S u = Submodule.Quotient.mk u := by
  rw [restrictToSet, LinearMap.mkContinuous_apply, Submodule.mkQ_apply]

theorem norm_restrictToSet_apply_le {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    ‖restrictToSet N hs S u‖ ≤ ‖u‖ := by
  rw [restrictToSet_apply]
  exact Submodule.Quotient.norm_mk_le (zeroOnSetSubmodule N hs S) u

theorem norm_restrictToSet_le (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N)) :
    ‖restrictToSet N hs S‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_restrictToSet_sub_le {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u v : StateSpace N s) :
    ‖restrictToSet N hs S u - restrictToSet N hs S v‖ ≤ ‖u - v‖ := by
  rw [← map_sub]
  exact norm_restrictToSet_apply_le hs S (u - v)

theorem restrictToSet_eq_zero_iff {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    restrictToSet N hs S u = 0 ↔ u ∈ zeroOnSetSubmodule N hs S := by
  rw [restrictToSet_apply]
  exact Submodule.Quotient.mk_eq_zero (zeroOnSetSubmodule N hs S)

theorem norm_restrictToSet_eq_zero_iff {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    ‖restrictToSet N hs S u‖ = 0 ↔ u ∈ zeroOnSetSubmodule N hs S := by
  let _ : IsClosed ((zeroOnSetSubmodule N hs S).toAddSubgroup : Set (StateSpace N s)) :=
    isClosed_zeroOnSetSubmodule N hs S
  rw [restrictToSet_apply]
  exact QuotientAddGroup.norm_mk_eq_zero (S := (zeroOnSetSubmodule N hs S).toAddSubgroup)

theorem restrictToSet_eq_of_ae_restrict_eq {N : ℕ} {s : ℝ} (hs : 0 ≤ s) {S : Set (Space N)}
    {u v : StateSpace N s}
    (huv : (toL2 hs u : Space N → ℂ) =ᵐ[volume.restrict S] (toL2 hs v : Space N → ℂ)) :
    restrictToSet N hs S u = restrictToSet N hs S v := by
  rw [← sub_eq_zero, ← map_sub, restrictToSet_eq_zero_iff, mem_zeroOnSetSubmodule_iff, map_sub]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (toL2 hs u) (toL2 hs v)), huv] with x hsub hxy
  rw [hsub, Pi.sub_apply, hxy, sub_self, Pi.zero_apply]

theorem restrictL2CLM_norm_le_restrictToSet_norm {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (u : StateSpace N s) :
    ‖restrictL2CLM N hs S u‖ ≤ ‖restrictToSet N hs S u‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hvn⟩ :=
    Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk u : RestrictionStateSpace N hs S) hε
  have huv : restrictL2CLM N hs S v = restrictL2CLM N hs S u := by
    rw [← sub_eq_zero, ← map_sub]
    have hker : v - u ∈ zeroOnSetSubmodule N hs S := by
      rw [← Submodule.Quotient.eq, hv]
    exact (LinearMap.mem_ker.mp hker : _)
  calc ‖restrictL2CLM N hs S u‖
      = ‖restrictL2CLM N hs S v‖ := by rw [huv]
    _ ≤ ‖v‖ := norm_restrictL2CLM_apply_le hs S v
    _ ≤ ‖restrictToSet N hs S u‖ + ε := by
        rw [restrictToSet_apply]
        exact hvn.le

/-! ### 2. Smooth Cutoffs on Bounded Sets and Localized Eigenmodes -/

/-- Every bounded subset `S \subseteq \mathbb{R}^N` admits a smooth compactly supported cutoff
function `\rho : \mathbb{R}^N \to \mathbb{R}` equal to `1` on `S`. -/
theorem exists_contDiff_cutoff_of_isBounded {N : ℕ} {S : Set (Space N)}
    (hS : Bornology.IsBounded S) :
    ∃ ρ : Space N → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ Set.EqOn ρ 1 S := by
  obtain ⟨R, hSR⟩ := hS.subset_closedBall (0 : Space N)
  obtain ⟨ρ, hρ_smooth, -, hρ_one, hρ_cpt, -⟩ :=
    (isCompact_closedBall (0 : Space N) R).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  refine ⟨ρ, hρ_smooth, hρ_cpt, fun x hx ↦ ?_⟩
  exact interior_subset (hρ_one (hSR hx))

theorem subset_support_of_eqOn_one {N : ℕ} {ρ : Space N → ℝ} {S : Set (Space N)}
    (hρ : Set.EqOn ρ 1 S) :
    S ⊆ Function.support ρ := fun x hx ↦ by
  rw [Function.mem_support, hρ hx]
  exact one_ne_zero

/-- Schwartz-space representative of the localized eigenmode
`\phi_{\xi,S}(x) = \frac{\rho(x)}{|S|} e^{i \langle \xi, x \rangle}`. -/
def eigenmodeSchwartz (N : ℕ) (S : Set (Space N)) (ρ : Space N → ℝ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (ξ : Space N) :
    𝓢(Space N, ℂ) :=
  let f : Space N → ℂ := fun x ↦
    (((volume S).toReal)⁻¹ * ρ x : ℝ) * Complex.exp (Complex.I * (inner ℝ ξ x : ℂ))
  have hf_cpt : HasCompactSupport f :=
    (hρ_cpt.comp_left (g := fun r : ℝ ↦ ((((volume S).toReal)⁻¹ * r : ℝ) : ℂ))
      (by simp)).mul_right
  have hf_smooth : ContDiff ℝ ∞ f := by
    have h1 : ContDiff ℝ ∞ (fun x : Space N ↦ ((((volume S).toReal)⁻¹ * ρ x : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hρ_smooth)
    have h2 : ContDiff ℝ ∞ (fun x : Space N ↦ (inner ℝ ξ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (innerSL ℝ ξ).contDiff
    have h3 : ContDiff ℝ ∞ (fun x : Space N ↦ Complex.exp (Complex.I * (inner ℝ ξ x : ℂ))) :=
      (contDiff_const.mul h2).cexp
    exact h1.mul h3
  hf_cpt.toSchwartzMap hf_smooth

@[simp]
theorem eigenmodeSchwartz_apply (N : ℕ) (S : Set (Space N)) (ρ : Space N → ℝ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (ξ x : Space N) :
    eigenmodeSchwartz N S ρ hρ_smooth hρ_cpt ξ x =
      (((volume S).toReal)⁻¹ * ρ x : ℝ) * Complex.exp (Complex.I * (inner ℝ ξ x : ℂ)) := by
  rw [eigenmodeSchwartz]
  rfl

/-- Localized eigenmode `\phi_{\xi,S} \in H^s(\mathbb{R}^N, \mathbb{C})`. -/
def eigenmodeState (N : ℕ) (s : ℝ) (S : Set (Space N)) (ρ : Space N → ℝ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (ξ : Space N) :
    StateSpace N s :=
  SchwartzMap.toBesselPotentialSpaceCLM s 2 (eigenmodeSchwartz N S ρ hρ_smooth hρ_cpt ξ)

theorem eigenmodeState_def (N : ℕ) (s : ℝ) (S : Set (Space N)) (ρ : Space N → ℝ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (ξ : Space N) :
    eigenmodeState N s S ρ hρ_smooth hρ_cpt ξ =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (eigenmodeSchwartz N S ρ hρ_smooth hρ_cpt ξ) := by
  rw [eigenmodeState]

theorem toL2_toBesselPotentialSpaceCLM_ae_eq {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : 𝓢(Space N, ℂ)) :
    (toL2 hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) : Space N → ℂ) =ᵐ[volume] u := by
  rw [toL2_apply, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hs u,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  exact u.coeFn_toLp 2 volume

theorem toL2_eigenmodeState_ae_eq {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (S : Set (Space N))
    (ρ : Space N → ℝ) (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ)
    (ξ : Space N) :
    (toL2 hs (eigenmodeState N s S ρ hρ_smooth hρ_cpt ξ) : Space N → ℂ) =ᵐ[volume]
      fun x ↦ (((volume S).toReal)⁻¹ * ρ x : ℝ) * Complex.exp (Complex.I * (inner ℝ ξ x : ℂ)) := by
  rw [eigenmodeState_def]
  filter_upwards [toL2_toBesselPotentialSpaceCLM_ae_eq hs
    (eigenmodeSchwartz N S ρ hρ_smooth hρ_cpt ξ)] with x hx
  rw [hx, eigenmodeSchwartz_apply]

/-! ### 3. Localized Phase Functions and Restriction Equivalence -/

/-- Real-valued Schwartz phase `x \mapsto \langle \nu - \xi, x \rangle \rho(x)` steering the
frequency `\xi` to `\nu` on `S`. -/
def eigenmodePhaseSchwartz (N : ℕ) (ρ : Space N → ℝ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (ξ ν : Space N) :
    𝓢(Space N, ℝ) :=
  let f : Space N → ℝ := fun x ↦ inner ℝ (ν - ξ) x * ρ x
  have hf_cpt : HasCompactSupport f := hρ_cpt.mul_left
  have hf_smooth : ContDiff ℝ ∞ f := (innerSL ℝ (ν - ξ)).contDiff.mul hρ_smooth
  hf_cpt.toSchwartzMap hf_smooth

@[simp]
theorem eigenmodePhaseSchwartz_apply (N : ℕ) (ρ : Space N → ℝ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (ξ ν x : Space N) :
    eigenmodePhaseSchwartz N ρ hρ_smooth hρ_cpt ξ ν x = inner ℝ (ν - ξ) x * ρ x := by
  rw [eigenmodePhaseSchwartz]
  rfl

/-- Real Sobolev phase `\phi(x) = \langle \nu - \xi, x \rangle \rho(x)` in
`H^r(\mathbb{R}^N, \mathbb{R})`. -/
def eigenmodePhaseRealState (N : ℕ) (r : ℝ) (ρ : Space N → ℝ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (ξ ν : Space N) :
    RealStateSpace N r :=
  ProbabilityTheory.realSchwartzToRealBesselCLM r
    (eigenmodePhaseSchwartz N ρ hρ_smooth hρ_cpt ξ ν)

theorem eigenmodePhaseRealState_def (N : ℕ) (r : ℝ) (ρ : Space N → ℝ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (ξ ν : Space N) :
    eigenmodePhaseRealState N r ρ hρ_smooth hρ_cpt ξ ν =
      ProbabilityTheory.realSchwartzToRealBesselCLM r
        (eigenmodePhaseSchwartz N ρ hρ_smooth hρ_cpt ξ ν) := by
  rw [eigenmodePhaseRealState]

theorem realBesselInclusionCLM_eigenmodePhaseRealState {N : ℕ} {r r' : ℝ} (h : r ≤ r')
    (ρ : Space N → ℝ) (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ)
    (ξ ν : Space N) :
    ProbabilityTheory.realBesselInclusionCLM h
        (eigenmodePhaseRealState N r' ρ hρ_smooth hρ_cpt ξ ν) =
      eigenmodePhaseRealState N r ρ hρ_smooth hρ_cpt ξ ν := by
  ext1
  rw [ProbabilityTheory.val_realBesselInclusionCLM, eigenmodePhaseRealState_def,
    eigenmodePhaseRealState_def, ProbabilityTheory.realSchwartzToRealBesselCLM_def,
    ProbabilityTheory.realSchwartzToRealBesselCLM_def,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]

theorem toL2_imagOfRealState_realSchwartz_ae_eq {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (φ : 𝓢(Space N, ℝ)) :
    (toL2 hs (imagOfRealState s (ProbabilityTheory.realSchwartzToRealBesselCLM s φ)) :
        Space N → ℂ) =ᵐ[volume]
      fun x ↦ Complex.I * (φ x : ℂ) := by
  have him : imagOfRealState s (ProbabilityTheory.realSchwartzToRealBesselCLM s φ) =
      Complex.I • (ProbabilityTheory.realSchwartzToRealBesselCLM s φ).1 :=
    rfl
  rw [him, ProbabilityTheory.realSchwartzToRealBesselCLM_def, map_smul]
  filter_upwards [Lp.coeFn_smul Complex.I
      (toL2 hs (SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ))),
    toL2_toBesselPotentialSpaceCLM_ae_eq hs
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)] with x hsm hcoe
  rw [hsm, Pi.smul_apply, hcoe, smul_eq_mul, SchwartzMap.postcompCLM_apply]
  rfl

theorem toL2_imagOfRealState_eigenmodePhaseRealState_ae_eq {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ρ : Space N → ℝ) (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ)
    (ξ ν : Space N) :
    (toL2 hs (imagOfRealState s (eigenmodePhaseRealState N s ρ hρ_smooth hρ_cpt ξ ν)) :
        Space N → ℂ) =ᵐ[volume]
      fun x ↦ Complex.I * ((inner ℝ (ν - ξ) x * ρ x : ℝ) : ℂ) := by
  rw [eigenmodePhaseRealState_def]
  filter_upwards [toL2_imagOfRealState_realSchwartz_ae_eq hs
    (eigenmodePhaseSchwartz N ρ hρ_smooth hρ_cpt ξ ν)] with x hx
  rw [hx, eigenmodePhaseSchwartz_apply]

/-- Multiplying `\phi_{\xi,S}` by `e^{i \langle \nu - \xi, \cdot \rangle \rho}` yields
`\phi_{\nu,S}` in the restricted space `H^s(S)` whenever `\rho = 1` on `S`. -/
theorem restrictToSet_expMulCLM_eigenmodeState_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    {S : Set (Space N)} (hS_meas : MeasurableSet S) {ρ : Space N → ℝ}
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ) (hρ_one : Set.EqOn ρ 1 S)
    (ξ ν : Space N) :
    restrictToSet N (nonneg_of_half_dim_lt hs) S
      (expMulCLM N hs (imagOfRealState s (eigenmodePhaseRealState N s ρ hρ_smooth hρ_cpt ξ ν))
        (eigenmodeState N s S ρ hρ_smooth hρ_cpt ξ)) =
      restrictToSet N (nonneg_of_half_dim_lt hs) S
        (eigenmodeState N s S ρ hρ_smooth hρ_cpt ν) := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine restrictToSet_eq_of_ae_restrict_eq hs0 ?_
  filter_upwards
    [ae_restrict_of_ae (toL2_expMulCLM_ae_eq hs
        (imagOfRealState s (eigenmodePhaseRealState N s ρ hρ_smooth hρ_cpt ξ ν))
        (eigenmodeState N s S ρ hρ_smooth hρ_cpt ξ)),
      ae_restrict_of_ae
        (toL2_imagOfRealState_eigenmodePhaseRealState_ae_eq hs0 ρ hρ_smooth hρ_cpt ξ ν),
      ae_restrict_of_ae (toL2_eigenmodeState_ae_eq hs0 S ρ hρ_smooth hρ_cpt ξ),
      ae_restrict_of_ae (toL2_eigenmodeState_ae_eq hs0 S ρ hρ_smooth hρ_cpt ν),
      ae_restrict_mem hS_meas] with x hexp hphase hξ hν hxS
  have hx1 : ρ x = 1 := hρ_one hxS
  rw [hexp, hphase, hξ, hν, hx1, mul_one, mul_one, mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [inner_sub_left]
  push_cast
  ring

end Papers.arxiv_2307_15819
