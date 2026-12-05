module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.OmegaLimit
public import Papers.arxiv_2309_17030.OmegaLimitMetzler
public import Papers.arxiv_2309_17030.SystemWellPosedness

import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Return-to-Home Equilibria, Exponential Asymptotics, and Hybrid Formulation

Formalizes the remainder of Section 4 (`Magal-article.tex:1329-1509`) and Section 5
(`Magal-article.tex:1523-1618`) of Pierre Magal's return-to-home model (`arXiv:2309.17030v1`)
under standard Lean axioms:

1. **Relative compactness & `ω`-limit set** (`prop4_6_compact_closure_orbit`, `prop4_6`,
   `Magal-article.tex:1329-1348`, `(4.12)`): every forward orbit of `T_{𝒜_y + 𝒞_y}` has compact
   closure, and for `x₀ ∈ X₊` its `ω`-limit set is nonempty, compact, and contained in the
   mass-conservation slice `{x ∈ X₊ | systemMass x = systemMass x₀}`.
2. **Equilibria** (`eqRateTau`, `eqU`, `eqV`, `eqW`, `systemEquilibrium`,
   `Magal-article.tex:1350-1390`, `(4.13)–(4.16)`): harmonic-mean rate `τ`, resolvent and Laplace
   integral representations `(4.16)`, generator-zero equation `(4.13)`, semigroup invariance,
   positivity, mass conservation, and uniqueness among equilibria of given total mass.
3. **Exponential asymptotic convergence** (`th4_8`, `th4_8_systemSpace`,
   `omegaLimit_fullSysOp_eq_singleton`, `Magal-article.tex:1459-1509`, `(4.22)–(4.24)`):
   exponential convergence of `(u(t), v(t), w(t))` to `(ū, v̄_y, w̄_y)` in `ℝ × L¹(ℝ²) × L¹(ℝ²)`.
4. **Hybrid discrete-home formulation** (`hybridSol`, `hybridEquilibrium`,
   `hybrid_mass_conservation`, `hybrid_positivity`, `co5_3`, `Magal-article.tex:1523-1618`,
   `ASS5.1`, Remark `ASS5.2`, `CO5.3`): countable-index decoupled family of return-to-home
   subsystems with per-home conservation, positivity, unique equilibrium, and componentwise
   exponential convergence, instantiated on `Fin n`, `ℤ`, and `ℤ × ℤ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

private lemma linearPMap_apply_congr {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] {A B : X →ₗ.[𝕜] Y} (hAB : A = B) {x y : X} (hxy : x = y)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) : A ⟨x, hx⟩ = B ⟨y, hy⟩ := by
  subst hAB hxy; rfl

private lemma fullSysGen_apply_vadd {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ)
    (z : (fullSysGen hε C hC σ hσ y γ α χ).domain) :
    fullSysGen hε C hC σ hσ y γ α χ z =
      compactCouplingOp σ hσ y γ χ z.1 +
        diagSysGen hε C hC γ α χ
          ⟨z.1, (mem_diagSysGen_domain_iff hε C hC γ α χ z.1).mpr
            ((fullSysGen_domain_iff hε C hC σ hσ y γ α χ z.1).mp z.2)⟩ := by
  have hz : z.1 ∈ (diagSysGen hε C hC γ α χ).domain :=
    (mem_diagSysGen_domain_iff hε C hC γ α χ z.1).mpr
      ((fullSysGen_domain_iff hε C hC σ hσ y γ α χ z.1).mp z.2)
  exact (linearPMap_apply_congr (fullSysGen_def hε C hC σ hσ y γ α χ) rfl z.2 hz).trans
    (LinearPMap.vadd_apply _ _ ⟨z.1, hz⟩)

private lemma sysU_zero' : sysU 0 = 0 := by rw [← sysUL_apply, map_zero]
private lemma sysV_zero' : sysV 0 = 0 := by rw [← sysVL_apply, map_zero]
private lemma sysW_zero' : sysW 0 = 0 := by rw [← sysWL_apply, map_zero]

/-! ### Section 1: Relative compactness of orbits and `ω`-limit set (`(4.12)`) -/

/-- Relative compactness of forward orbits of `T_{𝒜_y + 𝒞_y}` for positive transition rates
(`Magal-article.tex:1329-1330`). -/
theorem prop4_6_compact_closure_orbit {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (x₀ : SystemSpace) :
    IsCompact (closure ((fun t : ℝ ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀) '' Ici 0)) := by
  have hcomp := isCompact_closure_orbit_of_essentialGrowthBound_lt_zero
    ((le4_5 hε C hC σ hσ y γ α χ).2 hγ hα hχ)
    (by
      simpa only [← fullSysOp_def] using
        isBounded_orbit_fullSysOp hε C hC σ hσ y hγ.le hα.le hχ.le x₀)
  simpa only [← fullSysOp_def] using hcomp

/-- Unnumbered Proposition after Lemma 4.5 (`Magal-article.tex:1330-1348`, `(4.12)`): for
`x₀ ∈ X₊` and `0 < γ, α, χ`, the `ω`-limit set of the trajectory `{T_{𝒜_y + 𝒞_y}(t) x₀ | t ≥ 0}`
equals `⋂_{t ≥ 0} cl(⋃_{s ≥ t} {T_{𝒜_y + 𝒞_y}(s) x₀})`, is nonempty and compact, and is contained
in `{x ∈ X₊ | systemMass x = systemMass x₀}`. -/
theorem prop4_6 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) {x₀ : SystemSpace} (hx₀ : x₀ ∈ systemPosCone) :
    let ωset := omegaLimit atTop (fun t x ↦ fullSysOp hε C hC σ hσ y γ α χ t x) {x₀}
    ωset = ⋂ t ≥ (0 : ℝ), closure (⋃ s ≥ t, {fullSysOp hε C hC σ hσ y γ α χ s x₀}) ∧
      ωset.Nonempty ∧
      IsCompact ωset ∧
      ωset ⊆ {x : SystemSpace | x ∈ systemPosCone ∧ systemMass x = systemMass x₀} := by
  let S := fullSysSemigroup hε C hC σ hσ y γ α χ
  have hfun : (fun t x ↦ fullSysOp hε C hC σ hσ y γ α χ t x) = fun t x ↦ S.realOperator t x :=
    funext fun t ↦ funext fun x ↦ by rw [fullSysOp_def]
  have hbdd : Bornology.IsBounded ((fun t : ℝ ↦ S.realOperator t x₀) '' Ici 0) := by
    have h0 := isBounded_orbit_fullSysOp hε C hC σ hσ y hγ.le hα.le hχ.le x₀
    have heq : (fun t : ℝ ↦ S.realOperator t x₀) =
        fun t : ℝ ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀ :=
      funext fun t ↦ by rw [fullSysOp_def]
    rwa [heq]
  obtain ⟨hne, hcomp, hsub⟩ :=
    omegaLimit_singleton_nonempty_isCompact_of_essentialGrowthBound_lt_zero
      ((le4_5 hε C hC σ hσ y γ α χ).2 hγ hα hχ) hbdd
  have hslice_closed : IsClosed
      {x : SystemSpace | x ∈ systemPosCone ∧ systemMass x = systemMass x₀} :=
    isClosed_systemPosCone.inter (isClosed_eq systemMass.continuous continuous_const)
  have hbi := omegaLimit_singleton_eq_biInter S x₀
  dsimp only
  rw [hfun]
  refine ⟨?_, hne, hcomp, hsub hslice_closed fun t ht ↦ ?_⟩
  · rw [hbi]; simp_rw [fullSysOp_def]; rfl
  · rw [← fullSysOp_def]
    exact ⟨th4_2 hε C hC σ hσ y hγ.le hα.le hχ.le ht hx₀,
      th4_3_mass hε C hC σ hσ y γ α χ x₀ ht⟩

/-! ### Section 2: Equilibria (`(4.13)–(4.16)`) -/

/-- Harmonic-mean transition rate `τ = (γ⁻¹ + α⁻¹ + χ⁻¹)⁻¹` (`Magal-article.tex:1373`). -/
def eqRateTau (γ α χ : ℝ) : ℝ :=
  (γ⁻¹ + α⁻¹ + χ⁻¹)⁻¹

theorem eqRateTau_def (γ α χ : ℝ) : eqRateTau γ α χ = (γ⁻¹ + α⁻¹ + χ⁻¹)⁻¹ := (rfl)

theorem eqRateTau_pos {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) :
    0 < eqRateTau γ α χ := by
  rw [eqRateTau_def]
  exact inv_pos.mpr (by positivity)

/-- Equilibrium home population `ū(y) = (τ / γ) n` (`(4.15)`, `Magal-article.tex:1369`). -/
def eqU (γ α χ n : ℝ) : ℝ :=
  (eqRateTau γ α χ / γ) * n

theorem eqU_def (γ α χ n : ℝ) : eqU γ α χ n = (eqRateTau γ α χ / γ) * n := (rfl)

/-- Equivalence of `eqU` with the paper's `(4.15)` formula `n / (1 + γ / α + γ / χ)`. -/
theorem eqU_eq_div {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (n : ℝ) :
    eqU γ α χ n = n / (1 + γ / α + γ / χ) := by
  rw [eqU_def, eqRateTau_def]
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hχ0 : χ ≠ 0 := hχ.ne'
  have hden : 1 + γ / α + γ / χ ≠ 0 := by positivity
  have hsum : γ⁻¹ + α⁻¹ + χ⁻¹ ≠ 0 := by positivity
  field_simp

/-- Equilibrium traveler density `v̄_y = (α I - (A + B_y))⁻¹ (τ n g(· - y))`
(`Magal-article.tex:1385`). -/
def eqV {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) : L1R2 :=
  LinearPMap.resolvent (diffConvGen hε C hC) α ((eqRateTau γ α χ * n) • homeGaussianLp σ hσ y)

theorem eqV_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) :
    eqV hε C hC σ hσ y γ α χ n =
      LinearPMap.resolvent (diffConvGen hε C hC) α
        ((eqRateTau γ α χ * n) • homeGaussianLp σ hσ y) := (rfl)

/-- Every `α > 0` lies in the resolvent set of `diffConvGen = A + B_y`. -/
theorem mem_resolventSet_diffConvGen_of_pos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {α : ℝ} (hα : 0 < α) :
    α ∈ LinearPMap.resolventSet (diffConvGen hε C hC) := by
  rw [← fullSemigroup_generator hε C hC]
  exact (fullSemigroup hε C hC).mem_resolventSet_generator (fullSemigroup_hasGrowthBound hε C hC) hα

/-- Laplace-integral representation `(4.16)` (`Magal-article.tex:1389`):
`v̄_y = τ n ∫_{0}^{+∞} e^{-α t} T_{A + B_y}(t) g(· - y) dt`. -/
theorem eqV_eq_integral {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ : ℝ) {α : ℝ} (hα : 0 < α) (χ n : ℝ) :
    eqV hε C hC σ hσ y γ α χ n =
      (eqRateTau γ α χ * n) •
        ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) • fullOp hε C hC t (homeGaussianLp σ hσ y) := by
  rw [eqV_def, ← fullSemigroup_generator hε C hC,
    (fullSemigroup hε C hC).generator_resolvent_eq (fullSemigroup_hasGrowthBound hε C hC) hα,
    map_smul, (fullSemigroup hε C hC).resolvent_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [fullOp_def]

/-- `eqV` belongs to the domain `D(A + B_y)` for `α > 0`. -/
theorem eqV_mem_domain {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ : ℝ) {α : ℝ} (hα : 0 < α) (χ n : ℝ) :
    eqV hε C hC σ hσ y γ α χ n ∈ (diffConvGen hε C hC).domain :=
  LinearPMap.resolvent_mem_domain (mem_resolventSet_diffConvGen_of_pos hε C hC hα) _

/-- Resolvent equation for `eqV`: `(A + B_y) v̄_y = α v̄_y - (τ n) g(· - y)`. -/
theorem diffConvGen_eqV {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ : ℝ) {α : ℝ} (hα : 0 < α) (χ n : ℝ) :
    diffConvGen hε C hC ⟨eqV hε C hC σ hσ y γ α χ n,
        eqV_mem_domain hε C hC σ hσ y γ hα χ n⟩ =
      α • eqV hε C hC σ hσ y γ α χ n - (eqRateTau γ α χ * n) • homeGaussianLp σ hσ y :=
  LinearPMap.apply_resolvent (mem_resolventSet_diffConvGen_of_pos hε C hC hα) _

private lemma l1Mass_diffConvGen_zero {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (v : (diffConvGen hε C hC).domain) :
    l1Mass (diffConvGen hε C hC v) = 0 := by
  let S := fullSemigroup hε C hC
  have hv_dom : (v : L1R2) ∈ S.domain := by
    rw [← StronglyContinuousSemigroup.generator_domain, fullSemigroup_generator hε C hC]
    exact v.2
  have heq : S.generator ⟨v.1, by rw [S.generator_domain]; exact hv_dom⟩ =
      diffConvGen hε C hC v :=
    linearPMap_apply_congr (fullSemigroup_generator hε C hC) rfl _ _
  have hd1 := l1Mass.hasFDerivAt.comp_hasDerivWithinAt 0
    (S.realOperator_hasDerivWithinAt_zero ⟨v.1, hv_dom⟩)
  have hd2 : HasDerivWithinAt (l1Mass ∘ fun t : ℝ ↦ S.realOperator t v.1) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (l1Mass v.1)).congr
      (fun t (ht : 0 ≤ t) ↦ by rw [Function.comp_apply, ← fullOp_def, l1Mass_fullOp hε C hC ht])
      (by simp)
  rw [← heq]
  simpa [ContinuousLinearMap.fderiv] using
    (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv (Ici 0) hd1 hd2

/-- Total mass of `eqV`: `∫ v̄_y dx = (τ / α) n`. -/
theorem l1Mass_eqV {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ : ℝ) {α : ℝ} (hα : 0 < α) (χ n : ℝ) :
    l1Mass (eqV hε C hC σ hσ y γ α χ n) = (eqRateTau γ α χ / α) * n := by
  have h0 := l1Mass_diffConvGen_zero hε C hC
    ⟨eqV hε C hC σ hσ y γ α χ n, eqV_mem_domain hε C hC σ hσ y γ hα χ n⟩
  rw [diffConvGen_eqV hε C hC σ hσ y γ hα χ n, map_sub, map_smul, map_smul,
    l1Mass_homeGaussianLp hσ y, smul_eq_mul, smul_eq_mul, mul_one] at h0
  have hα0 : α ≠ 0 := hα.ne'
  have h1 : α * l1Mass (eqV hε C hC σ hσ y γ α χ n) = eqRateTau γ α χ * n := by linarith
  have h2 : l1Mass (eqV hε C hC σ hσ y γ α χ n) = (eqRateTau γ α χ * n) / α :=
    eq_div_of_mul_eq hα0 (by rwa [mul_comm])
  rw [h2]; ring

/-- Positivity of `eqV` for `0 < γ, α, χ` and `0 ≤ n`. -/
theorem eqV_mem_pos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ n : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (hn : 0 ≤ n) :
    eqV hε C hC σ hσ y γ α χ n ∈ l1PosCone := by
  rw [eqV_def, ← fullSemigroup_generator hε C hC]
  have hpos := (fullSemigroup hε C hC).mapsTo_resolvent_convexCone_of_mapsTo
    (fullSemigroup_hasGrowthBound hε C hC) isClosed_l1PosCone
    (fun t v hv ↦ by
      have hrew : (fullSemigroup hε C hC) t v = fullOp hε C hC t v := by
        rw [fullOp_def, StronglyContinuousSemigroup.realOperator_def]
        congr 2; exact Subtype.ext (Real.coe_toNNReal (t : ℝ) t.2).symm
      rw [hrew]; exact th3_12 hε C hC hv t.2) hα
  rw [map_smul]
  rcases hn.eq_or_lt with rfl | hnpos
  · simp [mem_l1PosCone_iff]
  · exact l1PosCone.smul_mem (mul_pos (eqRateTau_pos hγ hα hχ) hnpos)
      (hpos (homeGaussianLp_mem_pos hσ y))

/-- Equilibrium worker density `w̄_y = (α / χ) v̄_y` (`(4.14)`, `Magal-article.tex:1361`). -/
def eqW {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) : L1R2 :=
  (α / χ) • eqV hε C hC σ hσ y γ α χ n

theorem eqW_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) :
    eqW hε C hC σ hσ y γ α χ n = (α / χ) • eqV hε C hC σ hσ y γ α χ n := (rfl)

/-- Total mass of `eqW`: `∫ w̄_y dx = (τ / χ) n`. -/
theorem l1Mass_eqW {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ : ℝ) {α χ : ℝ} (hα : 0 < α) (hχ : 0 < χ) (n : ℝ) :
    l1Mass (eqW hε C hC σ hσ y γ α χ n) = (eqRateTau γ α χ / χ) * n := by
  rw [eqW_def, map_smul, l1Mass_eqV hε C hC σ hσ y γ hα χ n, smul_eq_mul]
  have hα0 : α ≠ 0 := hα.ne'
  have hχ0 : χ ≠ 0 := hχ.ne'
  field_simp

/-- Full system equilibrium `(ū(y), v̄_y, w̄_y) ∈ SystemSpace` with total mass `n`. -/
def systemEquilibrium {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) : SystemSpace :=
  sysMk (eqU γ α χ n) (eqV hε C hC σ hσ y γ α χ n) (eqW hε C hC σ hσ y γ α χ n)

theorem systemEquilibrium_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) :
    systemEquilibrium hε C hC σ hσ y γ α χ n =
      sysMk (eqU γ α χ n) (eqV hε C hC σ hσ y γ α χ n) (eqW hε C hC σ hσ y γ α χ n) := (rfl)

@[simp]
theorem sysU_systemEquilibrium {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) :
    sysU (systemEquilibrium hε C hC σ hσ y γ α χ n) = eqU γ α χ n := by
  rw [systemEquilibrium_def, sysU_sysMk]

@[simp]
theorem sysV_systemEquilibrium {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) :
    sysV (systemEquilibrium hε C hC σ hσ y γ α χ n) = eqV hε C hC σ hσ y γ α χ n := by
  rw [systemEquilibrium_def, sysV_sysMk]

@[simp]
theorem sysW_systemEquilibrium {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ n : ℝ) :
    sysW (systemEquilibrium hε C hC σ hσ y γ α χ n) = eqW hε C hC σ hσ y γ α χ n := by
  rw [systemEquilibrium_def, sysW_sysMk]

/-- `systemEquilibrium` belongs to `D(𝒜_y + 𝒞_y)` for `α > 0`. -/
theorem systemEquilibrium_mem_domain {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2)
    (γ : ℝ) {α : ℝ} (hα : 0 < α) (χ n : ℝ) :
    systemEquilibrium hε C hC σ hσ y γ α χ n ∈ (fullSysGen hε C hC σ hσ y γ α χ).domain := by
  rw [fullSysGen_domain_iff, sysV_systemEquilibrium, ← diffConvGen_domain_eq hε C hC]
  exact eqV_mem_domain hε C hC σ hσ y γ hα χ n

/-- Equilibrium equations `(4.13)` (`Magal-article.tex:1352-1358`):
`(𝒜_y + 𝒞_y)(ū, v̄_y, w̄_y) = 0`. -/
theorem fullSysGen_systemEquilibrium {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2)
    {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (n : ℝ) :
    fullSysGen hε C hC σ hσ y γ α χ
      ⟨systemEquilibrium hε C hC σ hσ y γ α χ n,
        systemEquilibrium_mem_domain hε C hC σ hσ y γ hα χ n⟩ = 0 := by
  apply systemSpace_ext
  · rw [fullSysGen_apply_vadd, sysU_add, compactCouplingOp_apply, sysU_sysMk,
      diagSysGen_apply_u, sysU_zero']
    dsimp only
    rw [sysW_systemEquilibrium, sysU_systemEquilibrium, l1Mass_eqW hε C hC σ hσ y γ hα hχ n,
      eqU_def]
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hχ0 : χ ≠ 0 := hχ.ne'
    field_simp; ring
  · rw [fullSysGen_apply_vadd, sysV_add, compactCouplingOp_apply, sysV_sysMk,
      diagSysGen_apply_v, sysV_zero']
    have hdv := diffConvGen_eqV hε C hC σ hσ y γ hα χ n
    have hγu : γ * eqU γ α χ n = eqRateTau γ α χ * n := by
      rw [eqU_def]; have hγ0 : γ ≠ 0 := hγ.ne'; field_simp
    have hdom_eq : diffConvGen hε C hC
        ⟨sysV (systemEquilibrium hε C hC σ hσ y γ α χ n),
          mem_diffConvGen_of_mem hε C hC
            ((mem_diagSysGen_domain_iff hε C hC γ α χ _).mp
              ((mem_diagSysGen_domain_iff hε C hC γ α χ _).mpr
                ((fullSysGen_domain_iff hε C hC σ hσ y γ α χ _).mp
                  (systemEquilibrium_mem_domain hε C hC σ hσ y γ hα χ n))))⟩ =
        diffConvGen hε C hC
          ⟨eqV hε C hC σ hσ y γ α χ n, eqV_mem_domain hε C hC σ hσ y γ hα χ n⟩ := by
      congr 1; exact Subtype.ext (sysV_systemEquilibrium hε C hC σ hσ y γ α χ n)
    dsimp only
    rw [sysU_systemEquilibrium, hdom_eq, sysV_systemEquilibrium, hγu, hdv]; abel
  · rw [fullSysGen_apply_vadd, sysW_add, compactCouplingOp_apply, sysW_sysMk,
      diagSysGen_apply_w, zero_add, sysW_zero']
    dsimp only
    rw [sysV_systemEquilibrium, sysW_systemEquilibrium, eqW_def, smul_smul,
      mul_div_cancel₀ _ hχ.ne', sub_self]

/-- Semigroup invariance of the equilibrium: `T_{𝒜_y + 𝒞_y}(t)(ū, v̄_y, w̄_y) = (ū, v̄_y, w̄_y)`
for all `t ≥ 0`. -/
theorem fullSysOp_systemEquilibrium {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2)
    {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (n : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fullSysOp hε C hC σ hσ y γ α χ t (systemEquilibrium hε C hC σ hσ y γ α χ n) =
      systemEquilibrium hε C hC σ hσ y γ α χ n := by
  let xBar := systemEquilibrium hε C hC σ hσ y γ α χ n
  have hxBar_dom := systemEquilibrium_mem_domain hε C hC σ hσ y γ hα χ n
  have hm : IsMildSolution (fullSysGen hε C hC σ hσ y γ α χ) xBar (fun _ ↦ xBar) := by
    rw [isMildSolution_iff]
    refine ⟨inferInstance, continuousOn_const, rfl, fun r hr ↦ ?_⟩
    have hint : ∫ _ in Ioc (0 : ℝ) r, xBar = r • xBar := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hr]
    have hmem : (∫ _ in Ioc (0 : ℝ) r, xBar) ∈ (fullSysGen hε C hC σ hσ y γ α χ).domain := by
      rw [hint]; exact (fullSysGen hε C hC σ hσ y γ α χ).domain.smul_mem r hxBar_dom
    refine ⟨hmem, ?_⟩
    have hsub : (⟨∫ _ in Ioc (0 : ℝ) r, xBar, hmem⟩ :
        (fullSysGen hε C hC σ hσ y γ α χ).domain) = r • ⟨xBar, hxBar_dom⟩ := Subtype.ext hint
    rw [hsub, LinearPMap.map_smul, fullSysGen_systemEquilibrium hε C hC σ hσ y hγ hα hχ n,
      smul_zero, sub_self]
  exact (eqOn_fullSysOp_of_isMildSolution hε C hC σ hσ y γ α χ hm ht).symm

/-- Positivity of `systemEquilibrium` for `0 < γ, α, χ` and `0 ≤ n`. -/
theorem systemEquilibrium_mem_posCone {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2)
    {γ α χ n : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (hn : 0 ≤ n) :
    systemEquilibrium hε C hC σ hσ y γ α χ n ∈ systemPosCone := by
  rw [mem_systemPosCone_iff, sysU_systemEquilibrium, sysV_systemEquilibrium,
    sysW_systemEquilibrium]
  refine ⟨?_, eqV_mem_pos hε C hC σ hσ y hγ hα hχ hn, ?_⟩
  · rw [eqU_def]; exact mul_nonneg (div_nonneg (eqRateTau_pos hγ hα hχ).le hγ.le) hn
  · rw [eqW_def]
    exact l1PosCone.smul_mem (div_pos hα hχ) (eqV_mem_pos hε C hC σ hσ y hγ hα hχ hn)

/-- Conservation of total population mass at equilibrium:
`systemMass (systemEquilibrium ... n) = n`. -/
theorem systemMass_systemEquilibrium {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2)
    {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (n : ℝ) :
    systemMass (systemEquilibrium hε C hC σ hσ y γ α χ n) = n := by
  rw [systemMass_apply, sysU_systemEquilibrium, sysV_systemEquilibrium, sysW_systemEquilibrium,
    eqU_def, l1Mass_eqV hε C hC σ hσ y γ hα χ n, l1Mass_eqW hε C hC σ hσ y γ hα hχ n,
    eqRateTau_def]
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hχ0 : χ ≠ 0 := hχ.ne'
  have hsum : γ⁻¹ + α⁻¹ + χ⁻¹ ≠ 0 := by positivity
  field_simp

/-- Uniqueness of equilibria (`(4.13)–(4.16)`): any `z ∈ D(𝒜_y + 𝒞_y)` solving
`(𝒜_y + 𝒞_y) z = 0` equals `systemEquilibrium ... (systemMass z)`. -/
theorem eq_systemEquilibrium_of_fullSysGen_eq_zero {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2)
    {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ)
    (z : (fullSysGen hε C hC σ hσ y γ α χ).domain)
    (hz : fullSysGen hε C hC σ hσ y γ α χ z = 0) :
    z.1 = systemEquilibrium hε C hC σ hσ y γ α χ (systemMass z.1) := by
  have hu0 : χ * l1Mass (sysW z.1) + -(γ * sysU z.1) = 0 := by
    have h := congrArg sysU hz
    rw [fullSysGen_apply_vadd, sysU_add, compactCouplingOp_apply, sysU_sysMk,
      diagSysGen_apply_u, sysU_zero'] at h
    simpa [neg_mul] using h
  have hw0 : α • sysV z.1 - χ • sysW z.1 = 0 := by
    have h := congrArg sysW hz
    rw [fullSysGen_apply_vadd, sysW_add, compactCouplingOp_apply, sysW_sysMk,
      diagSysGen_apply_w, zero_add, sysW_zero'] at h
    exact h
  have hv_dom : sysV z.1 ∈ (diffConvGen hε C hC).domain :=
    mem_diffConvGen_of_mem hε C hC ((fullSysGen_domain_iff hε C hC σ hσ y γ α χ z.1).mp z.2)
  have hv0 : (γ * sysU z.1) • homeGaussianLp σ hσ y +
      (diffConvGen hε C hC ⟨sysV z.1, hv_dom⟩ - α • sysV z.1) = 0 := by
    have h := congrArg sysV hz
    rw [fullSysGen_apply_vadd, sysV_add, compactCouplingOp_apply, sysV_sysMk,
      diagSysGen_apply_v, sysV_zero'] at h
    exact h
  have hw_eq : sysW z.1 = (α / χ) • sysV z.1 := by
    have h1 : χ • sysW z.1 = α • sysV z.1 := (sub_eq_zero.mp hw0).symm
    calc sysW z.1 = χ⁻¹ • (χ • sysW z.1) := by rw [smul_smul, inv_mul_cancel₀ hχ.ne', one_smul]
      _ = χ⁻¹ • (α • sysV z.1) := by rw [h1]
      _ = (α / χ) • sysV z.1 := by rw [smul_smul, div_eq_inv_mul]
  have hmv : α * l1Mass (sysV z.1) = γ * sysU z.1 := by
    have h := congrArg l1Mass hv0
    rw [map_add, map_sub, map_smul, map_smul, l1Mass_homeGaussianLp hσ y,
      l1Mass_diffConvGen_zero hε C hC ⟨sysV z.1, hv_dom⟩, map_zero,
      smul_eq_mul, smul_eq_mul, mul_one, zero_sub] at h
    linarith
  have hmw : χ * l1Mass (sysW z.1) = γ * sysU z.1 := by linarith
  have hu_eq : sysU z.1 = eqU γ α χ (systemMass z.1) := by
    rw [eqU_eq_div hγ hα hχ, systemMass_apply]
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hα0 : α ≠ 0 := hα.ne'
    have hχ0 : χ ≠ 0 := hχ.ne'
    have hden : 1 + γ / α + γ / χ ≠ 0 := by positivity
    have hmv' : l1Mass (sysV z.1) = (γ / α) * sysU z.1 := by field_simp at hmv ⊢; linarith
    have hmw' : l1Mass (sysW z.1) = (γ / χ) * sysU z.1 := by field_simp at hmw ⊢; linarith
    rw [hmv', hmw']; field_simp
  have hres_eq : α • sysV z.1 - diffConvGen hε C hC ⟨sysV z.1, hv_dom⟩ =
      (eqRateTau γ α χ * systemMass z.1) • homeGaussianLp σ hσ y := by
    have hγu : γ * sysU z.1 = eqRateTau γ α χ * systemMass z.1 := by
      rw [hu_eq, eqU_def]; have hγ0 : γ ≠ 0 := hγ.ne'; field_simp
    rw [← hγu]
    have h1 := eq_neg_of_add_eq_zero_left hv0
    have h2 : α • sysV z.1 - diffConvGen hε C hC ⟨sysV z.1, hv_dom⟩ =
        -(diffConvGen hε C hC ⟨sysV z.1, hv_dom⟩ - α • sysV z.1) := by abel
    rw [h2, ← h1]
  have hv_eq : sysV z.1 = eqV hε C hC σ hσ y γ α χ (systemMass z.1) := by
    rw [eqV_def, ← hres_eq]
    exact (LinearPMap.resolvent_smul_sub_apply
      (mem_resolventSet_diffConvGen_of_pos hε C hC hα) ⟨sysV z.1, hv_dom⟩).symm
  apply systemSpace_ext
  · rw [sysU_systemEquilibrium]; exact hu_eq
  · rw [sysV_systemEquilibrium]; exact hv_eq
  · rw [sysW_systemEquilibrium, eqW_def, hw_eq, hv_eq]

/-! ### Section 3: Exponential Asymptotic Convergence (`TH4.8`, `(4.22)–(4.24)`) -/

private lemma exp_conv_bound {a b C₀ C₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) {t : ℝ} (ht : 0 ≤ t) :
    C₀ * Real.exp (-(a * t)) +
        C₁ * ∫ s in Ioc (0 : ℝ) t, Real.exp (-(a * (t - s))) * Real.exp (-(b * s)) ≤
      (C₀ + C₁ * (2 / min a b)) * Real.exp (-(min a b / 2 * t)) := by
  let η : ℝ := min a b
  have hη : 0 < η := lt_min ha hb
  have hηa : η ≤ a := min_le_left a b
  have hηb : η ≤ b := min_le_right a b
  have hη2_lt : η / 2 ≤ a := by linarith
  have hterm1 : C₀ * Real.exp (-(a * t)) ≤ C₀ * Real.exp (-(η / 2 * t)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₀
  have hint_le : ∫ s in Ioc (0 : ℝ) t, Real.exp (-(a * (t - s))) * Real.exp (-(b * s)) ≤
      t * Real.exp (-(η * t)) := by
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(a * (t - s))) * Real.exp (-(b * s))) := by
      fun_prop
    have hint1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a * (t - s))) * Real.exp (-(b * s)))
        (Ioc 0 t) volume :=
      (hcont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun _ : ℝ ↦ Real.exp (-(η * t))) (Ioc 0 t) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun s hs ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
    refine hmono.trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht]
  have hte : t * Real.exp (-(η * t)) ≤ (2 / η) * Real.exp (-(η / 2 * t)) := by
    have hlin : η / 2 * t ≤ Real.exp (η / 2 * t) := by
      linarith [Real.add_one_le_exp (η / 2 * t)]
    have h1 : t ≤ (2 / η) * Real.exp (η / 2 * t) := by
      have hpos : 0 < η / 2 := half_pos hη
      have h2 := mul_le_mul_of_nonneg_left hlin (inv_pos.mpr hpos).le
      have h3 : (η / 2)⁻¹ * (η / 2 * t) = t := by field_simp
      have h4 : (η / 2)⁻¹ = 2 / η := by field_simp
      rwa [h3, h4] at h2
    calc t * Real.exp (-(η * t))
        ≤ ((2 / η) * Real.exp (η / 2 * t)) * Real.exp (-(η * t)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (2 / η) * (Real.exp (η / 2 * t) * Real.exp (-(η * t))) := by ring
      _ = (2 / η) * Real.exp (-(η / 2 * t)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hterm2 : C₁ * ∫ s in Ioc (0 : ℝ) t, Real.exp (-(a * (t - s))) * Real.exp (-(b * s)) ≤
      C₁ * (2 / η) * Real.exp (-(η / 2 * t)) := by
    calc C₁ * ∫ s in Ioc (0 : ℝ) t, Real.exp (-(a * (t - s))) * Real.exp (-(b * s))
        ≤ C₁ * (t * Real.exp (-(η * t))) := mul_le_mul_of_nonneg_left hint_le hC₁
      _ ≤ C₁ * ((2 / η) * Real.exp (-(η / 2 * t))) := mul_le_mul_of_nonneg_left hte hC₁
      _ = C₁ * (2 / η) * Real.exp (-(η / 2 * t)) := by ring
  linarith

private lemma tendsto_of_norm_sub_le_exp {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {L : E} {M δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t - L‖ ≤ M * Real.exp (-(δ * t))) :
    Tendsto f atTop (𝓝 L) := by
  have h_zero : Tendsto (fun t : ℝ ↦ M * Real.exp (-(δ * t))) atTop (𝓝 0) := by
    have harg := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul M
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h_zero
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hbound t ht

/-- Theorem 4.8 (`TH4.8`, `Magal-article.tex:1459-1509`, `(4.22)–(4.24)`): for `0 < γ, α, χ`
and any initial datum `x₀ ∈ SystemSpace`, the mild solution `(u(t), v(t), w(t))` of `(2.1)`
converges exponentially in `ℝ × L¹(ℝ²) × L¹(ℝ²)` to `(ū(y), v̄_y, w̄_y)` with total mass
`n = systemMass x₀`. -/
theorem th4_8 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (x₀ : SystemSpace) :
    let n := systemMass x₀
    let u : ℝ → ℝ := fun t ↦ sysU (fullSysOp hε C hC σ hσ y γ α χ t x₀)
    let v : ℝ → L1R2 := fun t ↦ sysV (fullSysOp hε C hC σ hσ y γ α χ t x₀)
    let w : ℝ → L1R2 := fun t ↦ sysW (fullSysOp hε C hC σ hσ y γ α χ t x₀)
    let uBar := eqU γ α χ n
    let vBar := eqV hε C hC σ hσ y γ α χ n
    let wBar := eqW hε C hC σ hσ y γ α χ n
    Tendsto u atTop (𝓝 uBar) ∧
      Tendsto v atTop (𝓝 vBar) ∧
      Tendsto w atTop (𝓝 wBar) ∧
      ∃ M > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t →
        |u t - uBar| ≤ M * Real.exp (-(δ * t)) ∧
        ‖v t - vBar‖ ≤ M * Real.exp (-(δ * t)) ∧
        ‖w t - wBar‖ ≤ M * Real.exp (-(δ * t)) := by
  dsimp only
  let n := systemMass x₀
  let xBar := systemEquilibrium hε C hC σ hσ y γ α χ n
  let u : ℝ → ℝ := fun t ↦ sysU (fullSysOp hε C hC σ hσ y γ α χ t x₀)
  let v : ℝ → L1R2 := fun t ↦ sysV (fullSysOp hε C hC σ hσ y γ α χ t x₀)
  let w : ℝ → L1R2 := fun t ↦ sysW (fullSysOp hε C hC σ hσ y γ α χ t x₀)
  let uBar := eqU γ α χ n
  let vBar := eqV hε C hC σ hσ y γ α χ n
  let wBar := eqW hε C hC σ hσ y γ α χ n
  -- Step 1: Exponential convergence of `u(t) → uBar` from `TH4.3` + `LE4.7`.
  obtain ⟨⟨hu0, hV0, hW0⟩, hode⟩ := th4_3_ode hε C hC σ hσ y γ α χ x₀
  obtain ⟨_, _, Mu, hMu, δu, hδu, hode_exp⟩ := le4_7 hγ hα hχ hu0 hV0 hW0 hode
  have hn_eq : sysU x₀ + (∫ z : R2, sysV x₀ z) + (∫ z : R2, sysW x₀ z) = n := by
    simp only [n, systemMass_apply, l1Mass_apply]
  have huBar_eq : (sysU x₀ + (∫ z : R2, sysV x₀ z) + (∫ z : R2, sysW x₀ z)) /
      (1 + γ / α + γ / χ) = uBar := by
    rw [hn_eq, ← eqU_eq_div hγ hα hχ n]
  have hu_exp : ∀ t : ℝ, 0 ≤ t → |u t - uBar| ≤ Mu * Real.exp (-(δu * t)) := fun t ht ↦ by
    simpa only [huBar_eq] using (hode_exp t ht).1
  -- Step 2: Exponential convergence of `v(t) → vBar` via Duhamel subtraction `(4.7)`.
  let Mv : ℝ := ‖sysV x₀ - vBar‖ + (γ * Mu) * (2 / min α δu) + 1
  let δv : ℝ := min α δu / 2
  have hMv : 0 < Mv := by positivity
  have hδv : 0 < δv := half_pos (lt_min hα hδu)
  have hu_cont : Continuous u := by
    simpa only [u, Function.comp_def, sysUL_apply] using
      sysUL.continuous.comp (continuous_fullSysOp_apply hε C hC σ hσ y γ α χ x₀)
  have hv_exp : ∀ t : ℝ, 0 ≤ t → ‖v t - vBar‖ ≤ Mv * Real.exp (-(δv * t)) := fun t ht ↦ by
    have hv1 := ((th4_1 hε C hC σ hσ y γ α χ x₀).2.2.2 t ht).2.1
    have hv2 := ((th4_1 hε C hC σ hσ y γ α χ xBar).2.2.2 t ht).2.1
    have hxBar_fix : ∀ s : ℝ, 0 ≤ s → fullSysOp hε C hC σ hσ y γ α χ s xBar = xBar :=
      fun s hs ↦ fullSysOp_systemEquilibrium hε C hC σ hσ y hγ hα hχ n hs
    have hS_cont : Continuous (fun s : ℝ ↦ fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)) := by
      have hsub : Continuous (fun s : ℝ ↦ t - s) := by fun_prop
      rw [← continuousOn_univ]
      have hc := (fullSemigroup hε C hC).continuousOn_realOperator_apply (s := univ)
        hsub.continuousOn (continuousOn_const (c := homeGaussianLp σ hσ y))
      exact hc.congr fun s _ ↦ by rw [fullOp_def]
    have hcont_g : Continuous (fun s : ℝ ↦
        (Real.exp (-(α * (t - s))) * (γ * u s)) •
          fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(α * (t - s))) * (γ * u s))).smul hS_cont
    have hcont_gBar : Continuous (fun s : ℝ ↦
        (Real.exp (-(α * (t - s))) * (γ * uBar)) •
          fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(α * (t - s))) * (γ * uBar))).smul
        hS_cont
    have hcont_diff : Continuous (fun s : ℝ ↦
        (Real.exp (-(α * (t - s))) * (γ * (u s - uBar))) •
          fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (-(α * (t - s))) * (γ * (u s - uBar)))).smul hS_cont
    have hint1 : IntegrableOn (fun s : ℝ ↦
        (Real.exp (-(α * (t - s))) * (γ * u s)) •
          fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)) (Ioc 0 t) volume :=
      (hcont_g.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s : ℝ ↦
        (Real.exp (-(α * (t - s))) * (γ * uBar)) •
          fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)) (Ioc 0 t) volume :=
      (hcont_gBar.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hv2' : vBar = Real.exp (-(α * t)) • fullOp hε C hC t vBar +
        ∫ s in Ioc (0 : ℝ) t, (Real.exp (-(α * (t - s))) * (γ * uBar)) •
          fullOp hε C hC (t - s) (homeGaussianLp σ hσ y) := by
      rw [hxBar_fix t ht, sysV_systemEquilibrium] at hv2
      refine hv2.trans (congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_))
      rw [hxBar_fix s hs.1.le, sysU_systemEquilibrium]
    have hdiff : v t - vBar = Real.exp (-(α * t)) • fullOp hε C hC t (sysV x₀ - vBar) +
        ∫ s in Ioc (0 : ℝ) t,
          (Real.exp (-(α * (t - s))) * (γ * (u s - uBar))) •
            fullOp hε C hC (t - s) (homeGaussianLp σ hσ y) := by
      calc v t - vBar
          = (Real.exp (-(α * t)) • fullOp hε C hC t (sysV x₀) -
              Real.exp (-(α * t)) • fullOp hε C hC t vBar) +
            ((∫ s in Ioc (0 : ℝ) t, (Real.exp (-(α * (t - s))) * (γ * u s)) •
                fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)) -
              ∫ s in Ioc (0 : ℝ) t, (Real.exp (-(α * (t - s))) * (γ * uBar)) •
                fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)) := by
            conv_lhs => rw [show v t = _ from hv1, hv2']
            abel
        _ = Real.exp (-(α * t)) • fullOp hε C hC t (sysV x₀ - vBar) +
            ∫ s in Ioc (0 : ℝ) t,
              (Real.exp (-(α * (t - s))) * (γ * (u s - uBar))) •
                fullOp hε C hC (t - s) (homeGaussianLp σ hσ y) := by
            congr 1
            · rw [← smul_sub, ← map_sub]
            · rw [← integral_sub hint1 hint2]
              refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
              rw [← sub_smul]; congr 1; ring
    have hnorm1 : ‖Real.exp (-(α * t)) • fullOp hε C hC t (sysV x₀ - vBar)‖ ≤
        ‖sysV x₀ - vBar‖ * Real.exp (-(α * t)) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact ((fullOp hε C hC t).le_opNorm _).trans <| by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (norm_fullOp_le_one hε C hC t) (norm_nonneg _)
    have hnorm2 : ‖∫ s in Ioc (0 : ℝ) t,
        (Real.exp (-(α * (t - s))) * (γ * (u s - uBar))) •
          fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)‖ ≤
        (γ * Mu) * ∫ s in Ioc (0 : ℝ) t, Real.exp (-(α * (t - s))) * Real.exp (-(δu * s)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      have hcont_rhs : Continuous (fun s : ℝ ↦
          (γ * Mu) * (Real.exp (-(α * (t - s))) * Real.exp (-(δu * s)))) := by fun_prop
      have hint_lhs : IntegrableOn (fun s : ℝ ↦
          ‖(Real.exp (-(α * (t - s))) * (γ * (u s - uBar))) •
            fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)‖) (Ioc 0 t) volume :=
        ((hcont_diff.norm).continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      refine setIntegral_mono_on hint_lhs
        ((hcont_rhs.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
          Ioc_subset_Icc_self) measurableSet_Ioc fun s hs ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos hγ]
      have hT1 : ‖fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)‖ ≤ 1 := by
        calc ‖fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)‖
            ≤ ‖fullOp hε C hC (t - s)‖ * ‖homeGaussianLp σ hσ y‖ :=
              (fullOp hε C hC (t - s)).le_opNorm _
          _ ≤ 1 := by
              rw [norm_homeGaussianLp, mul_one]
              exact norm_fullOp_le_one hε C hC (t - s)
      calc Real.exp (-(α * (t - s))) * (γ * |u s - uBar|) *
              ‖fullOp hε C hC (t - s) (homeGaussianLp σ hσ y)‖
          ≤ Real.exp (-(α * (t - s))) * (γ * |u s - uBar|) * 1 :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
        _ = Real.exp (-(α * (t - s))) * (γ * |u s - uBar|) := mul_one _
        _ ≤ Real.exp (-(α * (t - s))) * (γ * (Mu * Real.exp (-(δu * s)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu_exp s hs.1.le) hγ.le)
              (Real.exp_pos _).le
        _ = (γ * Mu) * (Real.exp (-(α * (t - s))) * Real.exp (-(δu * s))) := by ring
    have hbound := exp_conv_bound hα hδu (norm_nonneg (sysV x₀ - vBar))
      (mul_nonneg hγ.le hMu.le) ht
    have hstep : ‖v t - vBar‖ ≤
        (‖sysV x₀ - vBar‖ + (γ * Mu) * (2 / min α δu)) * Real.exp (-(δv * t)) := by
      rw [hdiff]
      exact ((norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)).trans hbound
    exact hstep.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [Mv]; linarith) (Real.exp_pos _).le)
  -- Step 3: Exponential convergence of `w(t) → wBar` via Duhamel subtraction `(4.7)`.
  let Mw : ℝ := ‖sysW x₀ - wBar‖ + (α * Mv) * (2 / min χ δv) + 1
  let δw : ℝ := min χ δv / 2
  have hMw : 0 < Mw := by positivity
  have hδw : 0 < δw := half_pos (lt_min hχ hδv)
  have hv_cont : Continuous v := by
    simpa only [v, Function.comp_def, sysVL_apply] using
      sysVL.continuous.comp (continuous_fullSysOp_apply hε C hC σ hσ y γ α χ x₀)
  have hw_exp : ∀ t : ℝ, 0 ≤ t → ‖w t - wBar‖ ≤ Mw * Real.exp (-(δw * t)) := fun t ht ↦ by
    have hw1 := ((th4_1 hε C hC σ hσ y γ α χ x₀).2.2.2 t ht).2.2
    have hw2 := ((th4_1 hε C hC σ hσ y γ α χ xBar).2.2.2 t ht).2.2
    have hxBar_fix : ∀ s : ℝ, 0 ≤ s → fullSysOp hε C hC σ hσ y γ α χ s xBar = xBar :=
      fun s hs ↦ fullSysOp_systemEquilibrium hε C hC σ hσ y hγ hα hχ n hs
    have hcont1 : Continuous (fun s : ℝ ↦ (α * Real.exp (-(χ * (t - s)))) • v s) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ α * Real.exp (-(χ * (t - s))))).smul hv_cont
    have hcont2 : Continuous (fun s : ℝ ↦ (α * Real.exp (-(χ * (t - s)))) • vBar) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ α * Real.exp (-(χ * (t - s))))).smul continuous_const
    have hcont_d : Continuous (fun s : ℝ ↦ (α * Real.exp (-(χ * (t - s)))) • (v s - vBar)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ α * Real.exp (-(χ * (t - s))))).smul
        (hv_cont.sub continuous_const)
    have hint1 : IntegrableOn (fun s : ℝ ↦ (α * Real.exp (-(χ * (t - s)))) • v s)
        (Ioc 0 t) volume :=
      (hcont1.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s : ℝ ↦ (α * Real.exp (-(χ * (t - s)))) • vBar)
        (Ioc 0 t) volume :=
      (hcont2.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hw2' : wBar = Real.exp (-(χ * t)) • wBar +
        ∫ s in Ioc (0 : ℝ) t, (α * Real.exp (-(χ * (t - s)))) • vBar := by
      rw [hxBar_fix t ht, sysW_systemEquilibrium] at hw2
      refine hw2.trans (congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_))
      rw [hxBar_fix s hs.1.le, sysV_systemEquilibrium]
    have hdiff : w t - wBar = Real.exp (-(χ * t)) • (sysW x₀ - wBar) +
        ∫ s in Ioc (0 : ℝ) t, (α * Real.exp (-(χ * (t - s)))) • (v s - vBar) := by
      calc w t - wBar
          = (Real.exp (-(χ * t)) • sysW x₀ - Real.exp (-(χ * t)) • wBar) +
            ((∫ s in Ioc (0 : ℝ) t, (α * Real.exp (-(χ * (t - s)))) • v s) -
              ∫ s in Ioc (0 : ℝ) t, (α * Real.exp (-(χ * (t - s)))) • vBar) := by
            conv_lhs => rw [show w t = _ from hw1, hw2']
            abel
        _ = Real.exp (-(χ * t)) • (sysW x₀ - wBar) +
            ∫ s in Ioc (0 : ℝ) t, (α * Real.exp (-(χ * (t - s)))) • (v s - vBar) := by
            congr 1
            · rw [← smul_sub]
            · rw [← integral_sub hint1 hint2]
              refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (smul_sub _ _ _).symm
    have hnorm1 : ‖Real.exp (-(χ * t)) • (sysW x₀ - wBar)‖ =
        ‖sysW x₀ - wBar‖ * Real.exp (-(χ * t)) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    have hnorm2 : ‖∫ s in Ioc (0 : ℝ) t, (α * Real.exp (-(χ * (t - s)))) • (v s - vBar)‖ ≤
        (α * Mv) * ∫ s in Ioc (0 : ℝ) t, Real.exp (-(χ * (t - s))) * Real.exp (-(δv * s)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      have hcont_rhs : Continuous (fun s : ℝ ↦
          (α * Mv) * (Real.exp (-(χ * (t - s))) * Real.exp (-(δv * s)))) := by fun_prop
      have hint_lhs : IntegrableOn (fun s : ℝ ↦
          ‖(α * Real.exp (-(χ * (t - s)))) • (v s - vBar)‖) (Ioc 0 t) volume :=
        ((hcont_d.norm).continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      refine setIntegral_mono_on hint_lhs
        ((hcont_rhs.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
          Ioc_subset_Icc_self) measurableSet_Ioc fun s hs ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hα.le (Real.exp_pos _).le)]
      calc α * Real.exp (-(χ * (t - s))) * ‖v s - vBar‖
          ≤ α * Real.exp (-(χ * (t - s))) * (Mv * Real.exp (-(δv * s))) :=
            mul_le_mul_of_nonneg_left (hv_exp s hs.1.le) (by positivity)
        _ = (α * Mv) * (Real.exp (-(χ * (t - s))) * Real.exp (-(δv * s))) := by ring
    have hbound := exp_conv_bound hχ hδv (norm_nonneg (sysW x₀ - wBar))
      (mul_nonneg hα.le hMv.le) ht
    have hstep : ‖w t - wBar‖ ≤
        (‖sysW x₀ - wBar‖ + (α * Mv) * (2 / min χ δv)) * Real.exp (-(δw * t)) := by
      rw [hdiff]
      exact ((norm_add_le _ _).trans (add_le_add hnorm1.le hnorm2)).trans hbound
    exact hstep.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [Mw]; linarith) (Real.exp_pos _).le)
  -- Step 4: Combine into unified `(M, δ)` and deduce limits `(4.22)–(4.24)`.
  let M : ℝ := max Mu (max Mv Mw)
  let δ : ℝ := min δu (min δv δw)
  have hM : 0 < M := lt_of_lt_of_le hMu (le_max_left _ _)
  have hδ : 0 < δ := lt_min hδu (lt_min hδv hδw)
  have hexp : ∀ t : ℝ, 0 ≤ t →
      |u t - uBar| ≤ M * Real.exp (-(δ * t)) ∧
      ‖v t - vBar‖ ≤ M * Real.exp (-(δ * t)) ∧
      ‖w t - wBar‖ ≤ M * Real.exp (-(δ * t)) := fun t ht ↦ by
    have hδu' : δ ≤ δu := min_le_left _ _
    have hδv' : δ ≤ δv := (min_le_right _ _).trans (min_le_left _ _)
    have hδw' : δ ≤ δw := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨(hu_exp t ht).trans (mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hM.le),
      (hv_exp t ht).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hM.le),
      (hw_exp t ht).trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hM.le)⟩
  refine ⟨tendsto_of_norm_sub_le_exp hδ (fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using (hexp t ht).1),
    tendsto_of_norm_sub_le_exp hδ (fun t ht ↦ (hexp t ht).2.1),
    tendsto_of_norm_sub_le_exp hδ (fun t ht ↦ (hexp t ht).2.2),
    M, hM, δ, hδ, hexp⟩

/-- Full `SystemSpace`-norm exponential convergence form of `TH4.8`. -/
theorem th4_8_systemSpace {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (x₀ : SystemSpace) :
    Tendsto (fun t : ℝ ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀) atTop
      (𝓝 (systemEquilibrium hε C hC σ hσ y γ α χ (systemMass x₀))) ∧
      ∃ M > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t →
        ‖fullSysOp hε C hC σ hσ y γ α χ t x₀ -
            systemEquilibrium hε C hC σ hσ y γ α χ (systemMass x₀)‖ ≤
          M * Real.exp (-(δ * t)) := by
  obtain ⟨_, _, _, M, hM, δ, hδ, hexp⟩ := th4_8 hε C hC σ hσ y hγ hα hχ x₀
  have hnorm : ∀ t : ℝ, 0 ≤ t →
      ‖fullSysOp hε C hC σ hσ y γ α χ t x₀ -
          systemEquilibrium hε C hC σ hσ y γ α χ (systemMass x₀)‖ ≤
        (3 * M) * Real.exp (-(δ * t)) := fun t ht ↦ by
    obtain ⟨hu, hv, hw⟩ := hexp t ht
    rw [norm_systemSpace_eq, sysU_sub, sysV_sub, sysW_sub,
      sysU_systemEquilibrium, sysV_systemEquilibrium, sysW_systemEquilibrium]
    linarith
  exact ⟨tendsto_of_norm_sub_le_exp hδ hnorm, 3 * M, by positivity, δ, hδ, hnorm⟩

/-- Corollary of `TH4.8`: the `ω`-limit set of any trajectory is the singleton
`{systemEquilibrium ... (systemMass x₀)}`. -/
theorem omegaLimit_fullSysOp_eq_singleton {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (x₀ : SystemSpace) :
    omegaLimit atTop (fun t x ↦ fullSysOp hε C hC σ hσ y γ α χ t x) {x₀} =
      {systemEquilibrium hε C hC σ hσ y γ α χ (systemMass x₀)} := by
  let xBar := systemEquilibrium hε C hC σ hσ y γ α χ (systemMass x₀)
  have htend := (th4_8_systemSpace hε C hC σ hσ y hγ hα hχ x₀).1
  ext z
  simp only [mem_singleton_iff]
  constructor
  · intro hz
    have hcl : ∀ ε' > 0, z ∈ Metric.closedBall xBar ε' := fun ε' hε' ↦ by
      obtain ⟨T, hT⟩ := eventually_atTop.mp
        (htend.eventually (Metric.closedBall_mem_nhds xBar hε'))
      have hbi := omegaLimit_singleton_eq_biInter (fullSysSemigroup hε C hC σ hσ y γ α χ) x₀
      have hfun : (fun t x ↦ fullSysOp hε C hC σ hσ y γ α χ t x) =
          fun t x ↦ (fullSysSemigroup hε C hC σ hσ y γ α χ).realOperator t x :=
        funext fun t ↦ funext fun x ↦ by rw [fullSysOp_def]
      rw [hfun, hbi] at hz
      have hmem := Set.mem_iInter₂.mp hz (max T 0) (le_max_right T 0)
      refine Metric.isClosed_closedBall.closure_subset_iff.mpr (fun w hw ↦ ?_) hmem
      obtain ⟨s, hs, rfl⟩ := Set.mem_iUnion₂.mp hw
      rw [← fullSysOp_def]
      exact hT s ((le_max_left T 0).trans hs)
    exact eq_of_forall_dist_le fun ε' hε' ↦ Metric.mem_closedBall.mp (hcl ε' hε')
  · rintro rfl
    rw [mem_omegaLimit_iff_frequently]
    intro U hU
    exact (htend.eventually hU).frequently.mono fun t ht ↦ ⟨x₀, rfl, ht⟩

/-! ### Section 4: Hybrid Discrete-Home Formulation (`Section 5`, `ASS5.1`, `CO5.3`) -/

/-- Decoupled hybrid return-to-home trajectory `(5.1)–(5.2)` (`Magal-article.tex:1557-1574`)
indexed by a set of homes `I` (in particular any countable index set `I` under `ASS5.1`,
`Magal-article.tex:1527-1529`). -/
def hybridSol {I : Type*} {ε : ℝ} (hε : 0 < ε) (C : I → R2 → R2)
    (hC : ∀ i : I, IsAdmissibleVelocity (C i)) (σ : ℝ) (hσ : 0 < σ) (y : I → R2)
    (γ α χ : ℝ) (x₀ : I → SystemSpace) (t : ℝ) (i : I) : SystemSpace :=
  fullSysOp hε (C i) (hC i) σ hσ (y i) γ α χ t (x₀ i)

theorem hybridSol_def {I : Type*} {ε : ℝ} (hε : 0 < ε) (C : I → R2 → R2)
    (hC : ∀ i : I, IsAdmissibleVelocity (C i)) (σ : ℝ) (hσ : 0 < σ) (y : I → R2)
    (γ α χ : ℝ) (x₀ : I → SystemSpace) (t : ℝ) (i : I) :
    hybridSol hε C hC σ hσ y γ α χ x₀ t i =
      fullSysOp hε (C i) (hC i) σ hσ (y i) γ α χ t (x₀ i) := (rfl)

/-- Per-home equilibrium `(ū_i, v̄_i, w̄_i)` for the hybrid model
(`Magal-article.tex:1593-1603`). -/
def hybridEquilibrium {I : Type*} {ε : ℝ} (hε : 0 < ε) (C : I → R2 → R2)
    (hC : ∀ i : I, IsAdmissibleVelocity (C i)) (σ : ℝ) (hσ : 0 < σ) (y : I → R2)
    (γ α χ : ℝ) (n : I → ℝ) (i : I) : SystemSpace :=
  systemEquilibrium hε (C i) (hC i) σ hσ (y i) γ α χ (n i)

theorem hybridEquilibrium_def {I : Type*} {ε : ℝ} (hε : 0 < ε) (C : I → R2 → R2)
    (hC : ∀ i : I, IsAdmissibleVelocity (C i)) (σ : ℝ) (hσ : 0 < σ) (y : I → R2)
    (γ α χ : ℝ) (n : I → ℝ) (i : I) :
    hybridEquilibrium hε C hC σ hσ y γ α χ n i =
      systemEquilibrium hε (C i) (hC i) σ hσ (y i) γ α χ (n i) := (rfl)

/-- Conservation of individuals in each home `i ∈ I` (`Magal-article.tex:1577-1590`). -/
theorem hybrid_mass_conservation {I : Type*} {ε : ℝ} (hε : 0 < ε) (C : I → R2 → R2)
    (hC : ∀ i : I, IsAdmissibleVelocity (C i)) (σ : ℝ) (hσ : 0 < σ) (y : I → R2)
    (γ α χ : ℝ) (x₀ : I → SystemSpace) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    systemMass (hybridSol hε C hC σ hσ y γ α χ x₀ t i) = systemMass (x₀ i) :=
  th4_3_mass hε (C i) (hC i) σ hσ (y i) γ α χ (x₀ i) ht

/-- Positivity of each home subsystem `i ∈ I` (`(5.2)`, `Magal-article.tex:1565-1574`). -/
theorem hybrid_positivity {I : Type*} {ε : ℝ} (hε : 0 < ε) (C : I → R2 → R2)
    (hC : ∀ i : I, IsAdmissibleVelocity (C i)) (σ : ℝ) (hσ : 0 < σ) (y : I → R2)
    {γ α χ t : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hχ : 0 ≤ χ) (ht : 0 ≤ t)
    {x₀ : I → SystemSpace} (hx₀ : ∀ i : I, x₀ i ∈ systemPosCone) (i : I) :
    hybridSol hε C hC σ hσ y γ α χ x₀ t i ∈ systemPosCone :=
  th4_2 hε (C i) (hC i) σ hσ (y i) hγ hα hχ ht (hx₀ i)

/-- Corollary 5.3 (`CO5.3`, `Magal-article.tex:1605-1618`): for every home index `i ∈ I` (in
particular for any countable home family under `ASS5.1`), the hybrid solution
`(u_i(t), v_i(t), w_i(t))` converges exponentially to the unique equilibrium `(ū_i, v̄_i, w̄_i)`
with mass `n_i = systemMass (x₀ i)`. -/
theorem co5_3 {I : Type*} {ε : ℝ} (hε : 0 < ε) (C : I → R2 → R2)
    (hC : ∀ i : I, IsAdmissibleVelocity (C i)) (σ : ℝ) (hσ : 0 < σ) (y : I → R2)
    {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (x₀ : I → SystemSpace) (i : I) :
    let n : I → ℝ := fun j ↦ systemMass (x₀ j)
    let eq_i := hybridEquilibrium hε C hC σ hσ y γ α χ n i
    Tendsto (fun t : ℝ ↦ sysU (hybridSol hε C hC σ hσ y γ α χ x₀ t i)) atTop (𝓝 (sysU eq_i)) ∧
      Tendsto (fun t : ℝ ↦ sysV (hybridSol hε C hC σ hσ y γ α χ x₀ t i)) atTop (𝓝 (sysV eq_i)) ∧
      Tendsto (fun t : ℝ ↦ sysW (hybridSol hε C hC σ hσ y γ α χ x₀ t i)) atTop (𝓝 (sysW eq_i)) ∧
      ∃ M > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t →
        |sysU (hybridSol hε C hC σ hσ y γ α χ x₀ t i) - sysU eq_i| ≤ M * Real.exp (-(δ * t)) ∧
        ‖sysV (hybridSol hε C hC σ hσ y γ α χ x₀ t i) - sysV eq_i‖ ≤ M * Real.exp (-(δ * t)) ∧
        ‖sysW (hybridSol hε C hC σ hσ y γ α χ x₀ t i) - sysW eq_i‖ ≤ M * Real.exp (-(δ * t)) := by
  dsimp only
  simpa only [hybridSol_def, hybridEquilibrium_def, sysU_systemEquilibrium,
    sysV_systemEquilibrium, sysW_systemEquilibrium] using
    th4_8 hε (C i) (hC i) σ hσ (y i) hγ hα hχ (x₀ i)

/-- Remark 5.2 (`ASS5.2`, `Magal-article.tex:1532-1537`): finite home families `Fin m`, the 1D
lattice `ℤ`, and the 2D lattice `ℤ × ℤ` are all countable index sets satisfying `ASS5.1`. -/
theorem remark5_2_countable_examples (m : ℕ) :
    Countable (Fin m) ∧ Countable ℤ ∧ Countable (ℤ × ℤ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### Section 5: Non-degenerate velocity and joint-hypothesis non-vacuity witness -/

/-- Non-degenerate divergence-free shear velocity field `C(x₀, x₁) = (sin x₁, 0)` satisfying
Assumption 3.3 (`IsAdmissibleVelocity`). -/
def nontrivialVelocity (x : R2) : R2 :=
  Real.sin (x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

theorem nontrivialVelocity_def (x : R2) :
    nontrivialVelocity x = Real.sin (x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  (rfl)

theorem nontrivialVelocity_ne_zero : nontrivialVelocity ≠ 0 := by
  intro h0
  have hx :=
    congrArg (fun C : R2 → R2 ↦ (C (EuclideanSpace.single (1 : Fin 2) (Real.pi / 2))) 0) h0
  simp [nontrivialVelocity_def, EuclideanSpace.single, Real.sin_pi_div_two] at hx

private lemma fderiv_nontrivialVelocity_apply (x : R2) (i : Fin 2) :
    fderiv ℝ nontrivialVelocity x (EuclideanSpace.single i 1) =
      if i = 1 then Real.cos (x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) else 0 := by
  let p₁ : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h1 := ((Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x p₁.hasFDerivAt).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have h2 : fderiv ℝ nontrivialVelocity x =
      (Real.cos (x 1) • p₁).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    have hf : nontrivialVelocity =
        fun y : R2 ↦ Real.sin (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl
    rw [hf]
    exact h1.fderiv
  rw [h2]
  fin_cases i <;> simp [p₁, EuclideanSpace.single]

theorem divR2_nontrivialVelocity_zero (x : R2) : divR2 nontrivialVelocity x = 0 := by
  rw [divR2_eq_add, fderiv_nontrivialVelocity_apply x 0, fderiv_nontrivialVelocity_apply x 1]
  simp [EuclideanSpace.single]

theorem nontrivialVelocity_isAdmissibleVelocity : IsAdmissibleVelocity nontrivialVelocity := by
  let e₀ : R2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let p₁ : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hcoord1 : UniformContinuous fun x : R2 ↦ x 1 := p₁.uniformContinuous
  have hsmul_uc : UniformContinuous fun r : ℝ ↦ r • e₀ :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight e₀).uniformContinuous
  refine
    { uniformContinuous := hsmul_uc.comp (Real.lipschitzWith_sin.uniformContinuous.comp hcoord1)
      bounded := ⟨1, fun x ↦ by
        rw [nontrivialVelocity_def, norm_smul, Real.norm_eq_abs, he₀, mul_one]
        exact Real.abs_sin_le_one _⟩
      contDiff := (Real.contDiff_sin.comp p₁.contDiff).smul contDiff_const
      partial_uniformContinuous := fun i ↦ by
        fin_cases i
        · simp only [fderiv_nontrivialVelocity_apply, Fin.zero_eta, zero_ne_one, ↓reduceIte]
          exact uniformContinuous_const
        · simp only [fderiv_nontrivialVelocity_apply, Fin.mk_one, ↓reduceIte]
          exact hsmul_uc.comp (Real.lipschitzWith_cos.uniformContinuous.comp hcoord1)
      partial_bounded := fun i ↦ by
        fin_cases i
        · refine ⟨0, fun x ↦ ?_⟩
          simp [fderiv_nontrivialVelocity_apply]
        · refine ⟨1, fun x ↦ ?_⟩
          simp only [fderiv_nontrivialVelocity_apply, Fin.mk_one, ↓reduceIte, norm_smul,
            Real.norm_eq_abs]
          change |Real.cos (x 1)| * ‖e₀‖ ≤ 1
          rw [he₀, mul_one]
          exact Real.abs_cos_le_one _ }

/-- Joint non-vacuity witness showing all standing assumptions (`ASS3.3`, contraction condition
`K(α₀) < 1`, positive rates, and nontrivial positive `L¹(ℝ²)` / `SystemSpace` initial data and
equilibria) are simultaneously satisfiable by concrete non-degenerate objects. -/
theorem nontrivial_joint_nonvacuity :
    ∃ (C : R2 → R2) (hC : IsAdmissibleVelocity C)
      (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ) (y : R2)
      (γ α χ : ℝ) (_ : 0 < γ) (_ : 0 < α) (_ : 0 < χ)
      (α₀ : ℝ) (_ : 0 < α₀) (v₀ : L1R2) (x₀ : SystemSpace),
      C ≠ 0 ∧ (∀ x : R2, divR2 C x = 0) ∧
        convDiffContractK hε C hC α₀ < 1 ∧
        v₀ ∈ l1PosCone ∧ v₀ ≠ 0 ∧ l1Mass v₀ = 1 ∧
        x₀ ∈ systemPosCone ∧ x₀ ≠ 0 ∧ systemMass x₀ = 3 ∧
        systemEquilibrium hε C hC σ hσ y γ α χ (systemMass x₀) ≠ 0 := by
  obtain ⟨α₀, hα₀, hK⟩ := exists_convDiffContractK_lt_one one_pos
    nontrivialVelocity nontrivialVelocity_isAdmissibleVelocity
  let v₀ : L1R2 := homeGaussianLp 1 one_pos (0 : R2)
  let x₀ : SystemSpace := sysMk 1 v₀ v₀
  have hv₀_mem : v₀ ∈ l1PosCone := homeGaussianLp_mem_pos one_pos (0 : R2)
  have hv₀_mass : l1Mass v₀ = 1 := l1Mass_homeGaussianLp one_pos (0 : R2)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have h0 := hv₀_mass
    rw [h, map_zero] at h0
    norm_num at h0
  have hx₀_mem : x₀ ∈ systemPosCone := by
    rw [mem_systemPosCone_iff, sysU_sysMk, sysV_sysMk, sysW_sysMk]
    exact ⟨by norm_num, hv₀_mem, hv₀_mem⟩
  have hx₀_mass : systemMass x₀ = 3 := by
    rw [systemMass_sysMk, hv₀_mass]; norm_num
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have hu := congrArg sysU h
    rw [sysU_sysMk, sysU_zero'] at hu
    norm_num at hu
  have heq_ne : systemEquilibrium one_pos nontrivialVelocity
      nontrivialVelocity_isAdmissibleVelocity 1 one_pos (0 : R2) 1 1 1 (systemMass x₀) ≠ 0 := by
    intro h
    have hu := congrArg sysU h
    rw [sysU_systemEquilibrium, sysU_zero', eqU_eq_div one_pos one_pos one_pos, hx₀_mass] at hu
    norm_num at hu
  exact ⟨nontrivialVelocity, nontrivialVelocity_isAdmissibleVelocity, 1, one_pos, 1, one_pos, 0,
    1, 1, 1, one_pos, one_pos, one_pos, α₀, hα₀, v₀, x₀,
    nontrivialVelocity_ne_zero, divR2_nontrivialVelocity_zero, hK,
    hv₀_mem, hv₀_ne, hv₀_mass, hx₀_mem, hx₀_ne, hx₀_mass, heq_ne⟩

end Papers.arxiv_2309_17030

end
