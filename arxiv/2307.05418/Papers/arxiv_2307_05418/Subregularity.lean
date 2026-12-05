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

public import Papers.arxiv_2307_05418.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.Convex.ChoquetRepresentation
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Papers.arxiv_2307_05418.BangBang
import Papers.arxiv_2307_05418.Clustering
import Papers.arxiv_2307_05418.WeakCompactness
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# First-Order Optimality, Strong Subregularity, and $L^p$-Regularization

This module formalizes Sections 5.1–5.3 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`),
establishing first-order necessary optimality conditions, properties of strong metric
subregularity of the optimality mapping $\Phi(u) = \mathcal Q(u) + N_{\mathcal U}(u)$,
necessity of the bang-bang property for strongly subregular local minimizers, the full
equivalence theorem characterizing strong subregularity and $\hat\kappa_{u^*} = \check r_{u^*}$,
and the repaired local $L^p$-Tikhonov regularization convergence theorem on compact balls of radius
$\kappa < \hat\kappa_{u^*}$.

## Main declarations

* `nonneg_dualityPairing_of_isLocalMinimizer`,
  `isCriticalPoint_of_hasObjGateauxDerivAt_of_isLocalMinimizer`,
  `isCriticalPoint_of_isLocalMinimizer`,
  `isStrictLocalMinimizer_of_isLocalMinimizer_of_isLocallyIsolatedCriticalPoint`:
  Lemma `Fonc`, first-order necessary conditions and strict local minimality around isolated
  critical points.
* `isCriticalIsolatedWithin_of_isStronglySubregularWith`, `subregularityRadius_le_criticalRadius`,
  `isLocallyIsolatedCriticalPoint_of_isStronglySubregular`:
  Proposition `genprop0`, showing $\hat\kappa_{u^*} \le \check r_{u^*}$ and isolation of critical
  points under strong subregularity.
* `isBangBang_of_isStronglySubregular`, `isBangBang_of_isLocalMinimizer_of_isStronglySubregular`:
  Lemma `lemma0`, proving directly via the weak clustering principle and normal cones that any
  strongly subregular control is bang-bang.
* `isStronglySubregularWith_of_lt_criticalRadius`,
  `isStronglySubregular_iff_isBangBang_and_isLocallyIsolatedCriticalPoint`,
  `subregularityRadius_eq_criticalRadius_of_isStronglySubregular`:
  Theorem `subregthm`, characterizing strong subregularity by the bang-bang property and isolated
  criticality, and proving $\hat\kappa_{u^*} = \check r_{u^*}$.
* `IsStronglySubregularWith.mono`, `isStronglySubregularWith_of_lt_subregularityRadius`,
  `normRpowGrad`, `hasObjGateauxDerivAt_pRegObjective`,
  `tendsto_zero_of_isLocalMinimizer_pRegObjective`:
  Gâteaux differentiability of $\mathcal P_p(\eta)$ for all $p > 1$ and the repaired Theorem
  `regloc` on closed balls $\|u_\eta - u^*\|_{L^1} \le \kappa$ with $\kappa < \hat\kappa_{u^*}$.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Section 5):
  - Lemma `\label{Fonc}` (L799–804): `nonneg_dualityPairing_of_isLocalMinimizer`,
    `isCriticalPoint_of_isLocalMinimizer`.
  - Proposition `\label{genprop0}` (L864–866): `subregularityRadius_le_criticalRadius`,
    `isLocallyIsolatedCriticalPoint_of_isStronglySubregular`.
  - Lemma `\label{lemma0}` (L870–875): `isBangBang_of_isStronglySubregular`,
    `isBangBang_of_isLocalMinimizer_of_isStronglySubregular`.
  - Theorem `\label{subregthm}` (L878–902): `isStronglySubregularWith_of_lt_criticalRadius`,
    `isStronglySubregular_iff_isBangBang_and_isLocallyIsolatedCriticalPoint`,
    `subregularityRadius_eq_criticalRadius_of_isStronglySubregular`.
  - Theorem `\label{regloc}` (L915–931, repaired): `hasObjGateauxDerivAt_pRegObjective`,
    `tendsto_zero_of_isLocalMinimizer_pRegObjective`.

## Formalization notes

Theorem `regloc` in `arXiv:2307.05418` (`stability_bang_bang.tex:915-931`) is false on the open
ball $\|u_\eta - u^*\|_{L^1} < \hat\kappa_{u^*}$; see `README.md#formalization-notes` and
`regloc_counterexample_open_ball`. Here `tendsto_zero_of_isLocalMinimizer_pRegObjective` proves
the sharp repaired statement on closed balls $\|u_\eta - u^*\|_{L^1} \le \kappa$ for any
$\kappa \in (0, \hat\kappa_{u^*})$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_05418

section DualityHelpers

private lemma dualityPairing_neg_left {X : Type*} [MeasurableSpace X] {m : ℕ} {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing (-ξ) u = -dualityPairing ξ u := by
  rw [← neg_one_smul ℝ ξ, dualityPairing_smul_left, neg_one_mul]

private lemma dualityPairing_neg_right {X : Type*} [MeasurableSpace X] {m : ℕ} {μ : Measure X}
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing ξ (-u) = -dualityPairing ξ u := by
  rw [← neg_one_smul ℝ u, dualityPairing_smul_right, neg_one_mul]

end DualityHelpers

section FirstOrderNecessaryCondition

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- **Lemma `Fonc`**: if $\mathcal J$ is Gâteaux differentiable at a local minimizer $u^*$, then
$\langle d\mathcal J(u^*), u - u^* \rangle \ge 0$ for every $u \in \mathcal U$. -/
theorem nonneg_dualityPairing_of_isLocalMinimizer (hU : Convex ℝ U)
    {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ}
    {dJ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hdJ : HasObjGateauxDerivAt hU J uStar dJ)
    (hmin : IsLocalMinimizer J uStar) :
    ∀ u : feasibleSet U μ, 0 ≤ dualityPairing dJ (u.1 - uStar.1) := by
  intro u
  obtain ⟨δ, hδ_pos, hδ⟩ := isLocalMinimizer_iff.mp hmin
  let v : Lp (EuclideanSpace ℝ (Fin m)) 1 μ := u.1 - uStar.1
  have huv : uStar.1 + v ∈ feasibleSet U μ := by
    simp [v]
  have hlim := hdJ v huv
  let t₀ : ℝ := min 1 (δ / (‖v‖ + 1))
  have ht₀_pos : 0 < t₀ := lt_min one_pos (div_pos hδ_pos (by positivity))
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        (J ⟨uStar.1 + t • v, add_smul_mem_feasibleSet hU huv ht.1 ht.2⟩ - J uStar) / t
      else 0 := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_le_one : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le_one⟩
    rw [dite_eq_left ht_Icc]
    have hnorm : ‖(uStar.1 + t • v) - uStar.1‖ ≤ δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le_div : t ≤ δ / (‖v‖ + 1) := ht.2.le.trans (min_le_right _ _)
      have hmul : t * (‖v‖ + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp ht_le_div
      nlinarith [ht_pos]
    exact div_nonneg (sub_nonneg.mpr (hδ ⟨uStar.1 + t • v, _⟩ hnorm)) ht_pos.le
  exact ge_of_tendsto hlim hnonneg

/-- Pointwise first-order necessary condition: if $\mathcal J$ has Gâteaux derivative
$\mathcal Q(u^*)$ at a local minimizer $u^* \in \mathcal U$, then $u^*$ is a critical point
($0 \in \Phi(u^*)$). -/
theorem isCriticalPoint_of_hasObjGateauxDerivAt_of_isLocalMinimizer (hU : Convex ℝ U)
    {J : feasibleSet U μ → ℝ}
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    {uStar : feasibleSet U μ}
    (hdJ : HasObjGateauxDerivAt hU J uStar (Q uStar))
    (hmin : IsLocalMinimizer J uStar) :
    IsCriticalPoint Q uStar := by
  refine ⟨-Q uStar, ⟨uStar.2, fun u hu ↦ ?_⟩, (add_neg_cancel (Q uStar)).symm⟩
  rw [dualityPairing_neg_left]
  exact neg_nonpos.mpr (nonneg_dualityPairing_of_isLocalMinimizer hU hdJ hmin ⟨u, hu⟩)

/-- **Lemma `Fonc` (optimality inclusion)**: if $\mathcal J$ is Gâteaux differentiable with
derivative $\mathcal Q$ and $u^* \in \mathcal U$ is a local minimizer, then $u^*$ is a critical
point ($0 \in \mathcal Q(u^*) + N_{\mathcal U}(u^*)$). -/
theorem isCriticalPoint_of_isLocalMinimizer (hU : Convex ℝ U)
    {J : feasibleSet U μ → ℝ}
    (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (hDeriv : ∀ u : feasibleSet U μ, HasObjGateauxDerivAt hU J u (Q u))
    {uStar : feasibleSet U μ} (hmin : IsLocalMinimizer J uStar) :
    IsCriticalPoint Q uStar :=
  isCriticalPoint_of_hasObjGateauxDerivAt_of_isLocalMinimizer hU (hDeriv uStar) hmin

/-- Any local minimizer that is a locally isolated critical point of a Gâteaux differentiable
functional is a strict local minimizer. -/
theorem isStrictLocalMinimizer_of_isLocalMinimizer_of_isLocallyIsolatedCriticalPoint
    (hU : Convex ℝ U) {J : feasibleSet U μ → ℝ}
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hDeriv : ∀ u : feasibleSet U μ, HasObjGateauxDerivAt hU J u (Q u))
    {uStar : feasibleSet U μ} (hmin : IsLocalMinimizer J uStar)
    (hiso : IsLocallyIsolatedCriticalPoint Q uStar) :
    IsStrictLocalMinimizer J uStar := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := isLocalMinimizer_iff.mp hmin
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hiso
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  refine isStrictLocalMinimizer_iff.mpr ⟨δ, hδ_pos, fun u hne hu ↦ ?_⟩
  have hu_ge : J uStar ≤ J u := hδ₁ u (hu.trans (by
    dsimp [δ]; linarith [min_le_left δ₁ δ₂]))
  refine lt_of_le_of_ne hu_ge fun heq ↦ hne ?_
  have hmin_u : IsLocalMinimizer J u := by
    refine isLocalMinimizer_iff.mpr ⟨δ₁ / 2, half_pos hδ₁_pos, fun w hw ↦ ?_⟩
    have hw_star : ‖w.1 - uStar.1‖ ≤ δ₁ := by
      calc ‖w.1 - uStar.1‖
          = ‖(w.1 - u.1) + (u.1 - uStar.1)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w.1 - u.1‖ + ‖u.1 - uStar.1‖ := norm_add_le _ _
        _ ≤ δ₁ / 2 + δ := add_le_add hw hu
        _ ≤ δ₁ / 2 + δ₁ / 2 := by
            dsimp [δ]; linarith [min_le_left δ₁ δ₂]
        _ = δ₁ := add_halves δ₁
    rw [← heq]
    exact hδ₁ w hw_star
  have hcrit_u : IsCriticalPoint Q u :=
    isCriticalPoint_of_hasObjGateauxDerivAt_of_isLocalMinimizer hU (hDeriv u) hmin_u
  have hu_le_δ₂ : ‖u.1 - uStar.1‖ ≤ δ₂ := hu.trans (by
    dsimp [δ]; linarith [min_le_right δ₁ δ₂])
  exact hδ₂ u hu_le_δ₂ hcrit_u

end FirstOrderNecessaryCondition

section StrongSubregularityProps

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}
variable {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}

/-- Strong subregularity on a ball of radius $\kappa$ implies that $u^*$ is the unique
critical point in that ball. -/
theorem isCriticalIsolatedWithin_of_isStronglySubregularWith {uStar : feasibleSet U μ}
    {κ : ℝ} (hsub : IsStronglySubregularWith Q uStar κ) :
    IsCriticalIsolatedWithin Q uStar κ := by
  intro u hu hcrit
  by_contra hne
  have hpos : 0 < ‖u.1 - uStar.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h))
  obtain ⟨δ, hδ_pos, hδ⟩ := hsub ‖u.1 - uStar.1‖ hpos
  have hlt := hδ u 0 hu hcrit (by simpa using hδ_pos)
  exact lt_irrefl _ hlt

/-- **Proposition `genprop0`**: the subregularity radius is bounded above by the critical radius,
$\hat\kappa_{u^*} \le \check r_{u^*}$. -/
theorem subregularityRadius_le_criticalRadius
    (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (uStar : feasibleSet U μ) :
    subregularityRadius Q uStar ≤ criticalRadius Q uStar := by
  refine sSup_le ?_
  rintro _ ⟨κ, ⟨hκ_pos, hκ_sub⟩, rfl⟩
  exact le_sSup ⟨κ, ⟨hκ_pos, isCriticalIsolatedWithin_of_isStronglySubregularWith hκ_sub⟩, rfl⟩

/-- **Proposition `genprop0` (isolation)**: if $\Phi$ is strongly subregular at $u^*$, then $u^*$
is a locally isolated critical point. -/
theorem isLocallyIsolatedCriticalPoint_of_isStronglySubregular {uStar : feasibleSet U μ}
    (hsub : IsStronglySubregular Q uStar) :
    IsLocallyIsolatedCriticalPoint Q uStar := by
  obtain ⟨_, κ, hκ_pos, hκ_sub⟩ := hsub
  exact ⟨κ, hκ_pos, isCriticalIsolatedWithin_of_isStronglySubregularWith hκ_sub⟩

/-- Monotonicity of strong subregularity with respect to shrinking the ball radius. -/
theorem IsStronglySubregularWith.mono {uStar : feasibleSet U μ} {κ₁ κ₂ : ℝ}
    (hle : κ₁ ≤ κ₂) (hsub : IsStronglySubregularWith Q uStar κ₂) :
    IsStronglySubregularWith Q uStar κ₁ := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hsub ε hε
  exact ⟨δ, hδ_pos, fun u ξ hu hmem hξ ↦ hδ u ξ (hu.trans hle) hmem hξ⟩

/-- For every $\kappa \in (0, \hat\kappa_{u^*})$, the optimality mapping $\Phi$ is strongly
subregular on the closed ball of radius $\kappa$ around $u^*$. -/
theorem isStronglySubregularWith_of_lt_subregularityRadius {uStar : feasibleSet U μ}
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_lt : ENNReal.ofReal κ < subregularityRadius Q uStar) :
    IsStronglySubregularWith Q uStar κ := by
  obtain ⟨_, ⟨r, ⟨_, hr_sub⟩, rfl⟩, hlt⟩ := lt_sSup_iff.mp hκ_lt
  rw [ENNReal.ofReal_lt_coe_iff hκ_pos.le] at hlt
  exact hr_sub.mono hlt.le

end StrongSubregularityProps

section BangBangNecessity

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

private lemma ae_nonneg_inner_of_neg_mem_normalCone
    {uStar v : feasibleSet U μ} {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hξ : -ξ ∈ normalConeFeasible U μ uStar.1) :
    ∀ᵐ x ∂μ, 0 ≤ ⟪(ξ : X → EuclideanSpace ℝ (Fin m)) x,
      (v.1 : X → EuclideanSpace ℝ (Fin m)) x -
        (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ := by
  let φ : X → ℝ := fun x ↦
    ⟪(ξ : X → EuclideanSpace ℝ (Fin m)) x,
      (v.1 : X → EuclideanSpace ℝ (Fin m)) x -
        (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ
  have hφ_eq : φ =ᵐ[μ] fun x ↦
      ⟪(ξ : X → EuclideanSpace ℝ (Fin m)) x,
        ((v.1 - uStar.1 : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
          X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub v.1 uStar.1] with x hx
    dsimp only [φ]
    rw [hx, Pi.sub_apply]
  have hφ_int : Integrable φ μ :=
    (integrable_inner_duality ξ (v.1 - uStar.1)).congr hφ_eq.symm
  let φ₀ : X → ℝ := hφ_int.aestronglyMeasurable.mk φ
  have hφ₀_ae : φ =ᵐ[μ] φ₀ := hφ_int.aestronglyMeasurable.ae_eq_mk
  have hφ₀_meas : Measurable φ₀ := hφ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let A : Set X := {x | φ₀ x < 0}
  have hAm : MeasurableSet A := hφ₀_meas measurableSet_Iio
  let hd_mem : MemLp (A.indicator (v.1 - uStar.1 :
      Lp (EuclideanSpace ℝ (Fin m)) 1 μ)) 1 μ :=
    (Lp.memLp (v.1 - uStar.1)).indicator hAm.nullMeasurableSet
  let dLp : Lp (EuclideanSpace ℝ (Fin m)) 1 μ := hd_mem.toLp _
  let w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ := uStar.1 + dLp
  have hw_mem : w ∈ feasibleSet U μ := by
    rw [mem_feasibleSet_iff]
    filter_upwards [mem_feasibleSet_iff.mp uStar.2, mem_feasibleSet_iff.mp v.2,
      Lp.coeFn_add uStar.1 dLp, hd_mem.coeFn_toLp, Lp.coeFn_sub v.1 uStar.1] with
      x hxu hxv hadd hd hsub
    rw [hadd, Pi.add_apply, hd]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, hsub, Pi.sub_apply, add_sub_cancel]
      exact hxv
    · rw [indicator_of_notMem hx, add_zero]
      exact hxu
  have hpair_nonneg : 0 ≤ dualityPairing ξ dLp := by
    have hle := hξ.2 w hw_mem
    rw [show w - uStar.1 = dLp by dsimp [w]; abel, dualityPairing_neg_left] at hle
    exact neg_nonpos.mp hle
  have hpair_eq : dualityPairing ξ dLp = ∫ x in A, φ₀ x ∂μ := by
    rw [dualityPairing_def, ← integral_indicator hAm]
    refine integral_congr_ae ?_
    filter_upwards [hd_mem.coeFn_toLp, Lp.coeFn_sub v.1 uStar.1, hφ₀_ae] with x hd hsub hφx
    rw [hd]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx, hsub, Pi.sub_apply]
      exact hφx
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_right]
  have hneg_zero : ∫ x in A, (-φ₀ x) ∂μ = 0 := by
    have hneg_le : ∫ x in A, (-φ₀ x) ∂μ ≤ 0 := by
      rw [integral_neg, hpair_eq.symm]
      exact neg_nonpos.mpr hpair_nonneg
    have hneg_ge : 0 ≤ ∫ x in A, (-φ₀ x) ∂μ := by
      refine setIntegral_nonneg hAm fun x hx ↦ ?_
      change φ₀ x < 0 at hx
      linarith
    exact le_antisymm hneg_le hneg_ge
  have hφ₀_int : Integrable φ₀ μ := hφ_int.congr hφ₀_ae
  have hae_zero : (fun x ↦ -φ₀ x) =ᵐ[μ.restrict A] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hAm).mono fun x (hx : φ₀ x < 0) ↦ by
        change (0 : ℝ) ≤ -φ₀ x
        linarith)
      hφ₀_int.neg.integrableOn).mp hneg_zero
  have hA_zero : μ A = 0 := by
    have hbot : ∀ᵐ x ∂(μ.restrict A), False := by
      filter_upwards [ae_restrict_mem hAm, hae_zero] with x (hx : φ₀ x < 0) hx0
      change -φ₀ x = 0 at hx0
      linarith
    have hres : μ.restrict A Set.univ = 0 := by
      simpa [ae_iff] using hbot
    rwa [Measure.restrict_apply_univ] at hres
  filter_upwards [hφ₀_ae, compl_mem_ae_iff.mpr hA_zero] with x hφx hxA
  have hge : 0 ≤ φ₀ x := not_lt.mp hxA
  dsimp only [φ] at hφx
  linarith

private lemma isEffrosMeasurable_segment {α₀ β₀ : X → EuclideanSpace ℝ (Fin m)}
    (hα₀ : Measurable α₀) (hβ₀ : Measurable β₀) :
    IsEffrosMeasurable (fun x ↦ segment ℝ (α₀ x) (β₀ x)) := by
  have hne : ∀ x, (segment ℝ (α₀ x) (β₀ x)).Nonempty := fun x ↦ ⟨α₀ x, left_mem_segment ℝ _ _⟩
  have hcl : ∀ x, IsClosed (segment ℝ (α₀ x) (β₀ x)) := fun x ↦ by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  rw [isEffrosMeasurable_iff_exists_castaing_seq hne hcl]
  obtain ⟨t, ht_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0 : ℝ) 1)
  let σ : ℕ → X → EuclideanSpace ℝ (Fin m) := fun k x ↦ α₀ x + (t k : ℝ) • (β₀ x - α₀ x)
  refine ⟨σ, fun k ↦ hα₀.add ((hβ₀.sub hα₀).const_smul (t k : ℝ)),
    fun k x ↦ by rw [segment_eq_image']; exact ⟨(t k : ℝ), (t k).2, rfl⟩, fun x ↦ ?_⟩
  refine Subset.antisymm ?_ ((hcl x).closure_subset_iff.mpr ?_)
  · rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    let ψ : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin m) :=
      fun s ↦ α₀ x + (s : ℝ) • (β₀ x - α₀ x)
    have h_mem : ψ ⟨θ, hθ⟩ ∈ ψ '' Set.univ := ⟨⟨θ, hθ⟩, mem_univ _, rfl⟩
    rw [← ht_dense.closure_range] at h_mem
    simpa [ψ, ← Set.range_comp, Function.comp_def, σ] using
      image_closure_subset_closure_image (by fun_prop : Continuous ψ) h_mem
  · rintro _ ⟨k, rfl⟩
    rw [segment_eq_image']
    exact ⟨(t k : ℝ), (t k).2, rfl⟩

/-- **Lemma `lemma0`**: under `StandingAssumption` and `SwitchingAssumption`, if the optimality
mapping $\Phi$ is strongly subregular at $u^* \in \mathcal U$, then $u^*$ is bang-bang. -/
theorem isBangBang_of_isStronglySubregular {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J)
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hSw : SwitchingAssumption hSA.convex J Q)
    (uStar : feasibleSet U μ) (hsub : IsStronglySubregular Q uStar) :
    IsBangBang U μ uStar.1 := by
  by_contra hnot
  classical
  have := hSA.isFiniteMeasure
  have := hSA.isAtomless
  obtain ⟨hcrit, κ, hκ_pos, hκ_sub⟩ := hsub
  obtain ⟨η, hη_nc, hη_eq⟩ := hcrit
  have hq_nc : -Q uStar ∈ normalConeFeasible U μ uStar.1 := by
    have h_eq : η = -Q uStar := eq_neg_of_add_eq_zero_right hη_eq.symm
    rwa [← h_eq]
  let E₀ : Set X := {x | (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ U}
  have hE₀_ne : μ E₀ ≠ 0 := by
    rw [isBangBang_iff] at hnot
    rwa [ae_iff] at hnot
  have hE₀_pos : 0 < μ E₀ := pos_iff_ne_zero.mpr hE₀_ne
  obtain ⟨u₀, hu₀⟩ := Set.nonempty_coe_sort.mp hSA.nontrivial.to_nonempty
  have hext_meas : MeasurableSet (Set.extremePoints ℝ U) :=
    Convex.measurableSet_extremePoints hSA.convex hSA.isCompact
  have hE₀_null : NullMeasurableSet E₀ μ :=
    hext_meas.compl.preimage (Lp.aestronglyMeasurable uStar.1).aemeasurable.nullMeasurable
  have hE₀_ae : ∀ᵐ x ∂(μ.restrict E₀),
      (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ U :=
    ae_restrict_mem₀ hE₀_null
  obtain ⟨α, hα_sel, β, hβ_sel, hαβ, hmid⟩ :=
    exists_distinct_midpoint_mem_lpSelectionSet
      (isEffrosMeasurable_const U) (fun _ ↦ ⟨u₀, hu₀⟩) (fun _ ↦ hSA.isCompact)
      (fun _ ↦ hSA.convex) (mem_lpSelectionSet_iff.mpr (mem_feasibleSet_iff.mp uStar.2))
      hE₀_pos hE₀_ae
  have hα : α ∈ feasibleSet U μ := mem_feasibleSet_iff.mpr (mem_lpSelectionSet_iff.mp hα_sel)
  have hβ : β ∈ feasibleSet U μ := mem_feasibleSet_iff.mpr (mem_lpSelectionSet_iff.mp hβ_sel)
  have hα_nn := ae_nonneg_inner_of_neg_mem_normalCone (v := ⟨α, hα⟩) hq_nc
  have hβ_nn := ae_nonneg_inner_of_neg_mem_normalCone (v := ⟨β, hβ⟩) hq_nc
  let α₁ : X → EuclideanSpace ℝ (Fin m) := (Lp.aestronglyMeasurable α).mk α
  let β₁ : X → EuclideanSpace ℝ (Fin m) := (Lp.aestronglyMeasurable β).mk β
  have hα₁_meas : Measurable α₁ := (Lp.aestronglyMeasurable α).stronglyMeasurable_mk.measurable
  have hβ₁_meas : Measurable β₁ := (Lp.aestronglyMeasurable β).stronglyMeasurable_mk.measurable
  have hα₁_ae : (α : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] α₁ :=
    (Lp.aestronglyMeasurable α).ae_eq_mk
  have hβ₁_ae : (β : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] β₁ :=
    (Lp.aestronglyMeasurable β).ae_eq_mk
  have hU_meas : MeasurableSet U := hSA.isCompact.isClosed.measurableSet
  let Sα : Set X := α₁ ⁻¹' U
  let Sβ : Set X := β₁ ⁻¹' U
  have hSα_meas : MeasurableSet Sα := hα₁_meas hU_meas
  have hSβ_meas : MeasurableSet Sβ := hβ₁_meas hU_meas
  let α₀ : X → EuclideanSpace ℝ (Fin m) := fun x ↦ if x ∈ Sα then α₁ x else u₀
  let β₀ : X → EuclideanSpace ℝ (Fin m) := fun x ↦ if x ∈ Sβ then β₁ x else u₀
  have hα₀_meas : Measurable α₀ := Measurable.ite hSα_meas hα₁_meas measurable_const
  have hβ₀_meas : Measurable β₀ := Measurable.ite hSβ_meas hβ₁_meas measurable_const
  have hα₀_mem : ∀ x, α₀ x ∈ U := fun x ↦ by
    dsimp only [α₀]
    split_ifs with hx
    · exact hx
    · exact hu₀
  have hβ₀_mem : ∀ x, β₀ x ∈ U := fun x ↦ by
    dsimp only [β₀]
    split_ifs with hx
    · exact hx
    · exact hu₀
  have hα₀_ae : (α : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] α₀ := by
    filter_upwards [mem_feasibleSet_iff.mp hα, hα₁_ae] with x hxU hx1
    have hxS : x ∈ Sα := by
      change α₁ x ∈ U
      rwa [← hx1]
    dsimp only [α₀]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h, hx1]
  have hβ₀_ae : (β : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] β₀ := by
    filter_upwards [mem_feasibleSet_iff.mp hβ, hβ₁_ae] with x hxU hx1
    have hxS : x ∈ Sβ := by
      change β₁ x ∈ U
      rwa [← hx1]
    dsimp only [β₀]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h, hx1]
  have hinner_zero : ∀ᵐ x ∂μ,
      ⟪(Q uStar : X → EuclideanSpace ℝ (Fin m)) x,
        α₀ x - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ = 0 ∧
      ⟪(Q uStar : X → EuclideanSpace ℝ (Fin m)) x,
        β₀ x - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ = 0 := by
    filter_upwards [hα_nn, hβ_nn, hα₀_ae, hβ₀_ae,
      Lp.coeFn_smul (1 / 2 : ℝ) (α + β), Lp.coeFn_add α β] with
      x hαx hβx hα₀x hβ₀x hsmul hadd
    have hu_mid : (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x =
        (1 / 2 : ℝ) • (α₀ x + β₀ x) := by
      rw [hmid, hsmul, Pi.smul_apply, hadd, Pi.add_apply, hα₀x, hβ₀x]
    have hsum : (α₀ x - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x) +
        (β₀ x - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x) = 0 := by
      rw [hu_mid]; module
    have hsum_inner :
        ⟪(Q uStar : X → EuclideanSpace ℝ (Fin m)) x,
          α₀ x - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ +
        ⟪(Q uStar : X → EuclideanSpace ℝ (Fin m)) x,
          β₀ x - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ = 0 := by
      rw [← inner_add_right, hsum, inner_zero_right]
    rw [hα₀x] at hαx
    rw [hβ₀x] at hβx
    exact ⟨by linarith, by linarith⟩
  let G : X → Set (EuclideanSpace ℝ (Fin m)) := fun x ↦ segment ℝ (α₀ x) (β₀ x)
  have hGne : ∀ x, (G x).Nonempty := fun x ↦ ⟨α₀ x, left_mem_segment ℝ _ _⟩
  have hGcomp : ∀ x, IsCompact (G x) := fun x ↦ by
    dsimp only [G]
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hGconv : ∀ x, Convex ℝ (G x) := fun x ↦ convex_segment _ _
  have hGm : IsEffrosMeasurable G := isEffrosMeasurable_segment hα₀_meas hβ₀_meas
  have huStar_G : uStar.1 ∈ lpSelectionSet G 1 μ := by
    rw [mem_lpSelectionSet_iff]
    filter_upwards [hα₀_ae, hβ₀_ae,
      Lp.coeFn_smul (1 / 2 : ℝ) (α + β), Lp.coeFn_add α β] with x hα₀x hβ₀x hsmul hadd
    change (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∈ segment ℝ (α₀ x) (β₀ x)
    rw [hmid, hsmul, Pi.smul_apply, hadd, Pi.add_apply, hα₀x, hβ₀x]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_add]⟩
  let E : Set X := {x | α₀ x ≠ β₀ x}
  have hEm : MeasurableSet E :=
    (hα₀_meas.sub hβ₀_meas) (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin m))).compl |>.congr
      (by ext x; simp [E, sub_eq_zero])
  have hEpos : 0 < μ E := by
    by_contra! hzero
    have hμ0 : μ E = 0 := le_antisymm hzero bot_le
    have hae_eq : ∀ᵐ x ∂μ, α₀ x = β₀ x := by
      filter_upwards [compl_mem_ae_iff.mpr hμ0] with x hx
      exact not_ne_iff.mp hx
    have hαβ_eq : α = β := Lp.ext (by
      filter_upwards [hα₀_ae, hβ₀_ae, hae_eq] with x h1 h2 h3
      rw [h1, h2, h3])
    exact hαβ hαβ_eq
  have hE_ae : ∀ᵐ x ∂(μ.restrict E),
      (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ (G x) := by
    rw [ae_restrict_iff' hEm]
    filter_upwards [hα₀_ae, hβ₀_ae,
      Lp.coeFn_smul (1 / 2 : ℝ) (α + β), Lp.coeFn_add α β] with x hα₀x hβ₀x hsmul hadd hxE hext
    have hu_mid : (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x =
        (1 / 2 : ℝ) • (α₀ x + β₀ x) := by
      rw [hmid, hsmul, Pi.smul_apply, hadd, Pi.add_apply, hα₀x, hβ₀x]
    have hopen : (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∈ openSegment ℝ (α₀ x) (β₀ x) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hu_mid, smul_add]⟩
    have heq := (mem_extremePoints.mp hext).2
      (α₀ x) (left_mem_segment ℝ _ _) (β₀ x) (right_mem_segment ℝ _ _) hopen
    exact hxE (heq.1.trans heq.2.symm)
  obtain ⟨δ₀, hδ₀_pos, hclust⟩ := exists_seq_norm_sub_eq_and_tendsto_toWeakSpace
    hGm hGne hGcomp hGconv uStar.1 huStar_G E hEpos hE_ae
  let δ : ℝ := min κ δ₀
  have hδ_pos : 0 < δ := lt_min hκ_pos hδ₀_pos
  obtain ⟨fSeq, hfSeq_G, hfSeq_norm, hfSeq_weak⟩ := hclust δ hδ_pos (min_le_right κ δ₀)
  have hfSeq_feas : ∀ n, fSeq n ∈ feasibleSet U μ := fun n ↦ by
    rw [mem_feasibleSet_iff]
    filter_upwards [mem_lpSelectionSet_iff.mp (hfSeq_G n)] with x hx
    exact hSA.convex.segment_subset (hα₀_mem x) (hβ₀_mem x) hx
  let uSeq : ℕ → feasibleSet U μ := fun n ↦ ⟨fSeq n, hfSeq_feas n⟩
  have hpair_seq_zero : ∀ n, dualityPairing (Q uStar) ((uSeq n).1 - uStar.1) = 0 := fun n ↦ by
    rw [dualityPairing_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [mem_lpSelectionSet_iff.mp (hfSeq_G n), hinner_zero,
      Lp.coeFn_sub (uSeq n).1 uStar.1] with x hxG h0 hsub
    rw [hsub, Pi.sub_apply]
    obtain ⟨a, b, _, _, hab, hcomb⟩ := hxG
    have hdiff : (fSeq n : X → EuclideanSpace ℝ (Fin m)) x -
        (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x =
        a • (α₀ x - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x) +
        b • (β₀ x - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x) := by
      rw [← hcomb]
      calc (a • α₀ x + b • β₀ x) - (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x
          = (a • α₀ x + b • β₀ x) -
              (a + b) • (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x := by rw [hab, one_smul]
        _ = _ := by module
    change ⟪_, _⟫_ℝ = 0
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0.1, h0.2]
    ring
  have hopt_seq : ∀ n, Q (uSeq n) - Q uStar ∈ optimalityMap Q (uSeq n) := fun n ↦ by
    refine ⟨-Q uStar, ⟨(uSeq n).2, fun w hw ↦ ?_⟩, ?_⟩
    · have hsub_eq : w - (uSeq n).1 = (w - uStar.1) - ((uSeq n).1 - uStar.1) := by abel
      rw [hsub_eq, dualityPairing_sub_right, dualityPairing_neg_left, dualityPairing_neg_left,
        hpair_seq_zero n, neg_zero, sub_zero, ← dualityPairing_neg_left]
      exact hq_nc.2 w hw
    · rw [sub_eq_add_neg]
  have hQ_lim : Tendsto (fun n ↦ Q (uSeq n)) atTop (𝓝 (Q uStar)) :=
    hSw.weakStrongContinuous uSeq uStar hfSeq_weak
  have hξ_norm : Tendsto (fun n ↦ ‖Q (uSeq n) - Q uStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hQ_lim
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hκ_sub (δ / 2) (half_pos hδ_pos)
  obtain ⟨n, hn⟩ := (hξ_norm.eventually (Iio_mem_nhds hδ₁_pos)).exists
  have hlt := hδ₁ (uSeq n) (Q (uSeq n) - Q uStar)
    ((hfSeq_norm n).le.trans (min_le_left κ δ₀)) (hopt_seq n)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hn)
  have hcontra : δ < δ / 2 := by
    have heq : ‖(uSeq n).1 - uStar.1‖ = δ := hfSeq_norm n
    linarith
  linarith

/-- **Lemma `lemma0` (with explicit local-minimizer hypothesis)**: if $u^* \in \mathcal U$ is a
local minimizer and the optimality mapping $\Phi$ is strongly subregular at $u^*$, then $u^*$ is
bang-bang. -/
theorem isBangBang_of_isLocalMinimizer_of_isStronglySubregular {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J)
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hSw : SwitchingAssumption hSA.convex J Q)
    (uStar : feasibleSet U μ) (hmin : IsLocalMinimizer J uStar)
    (hsub : IsStronglySubregular Q uStar) :
    IsBangBang U μ uStar.1 :=
  isBangBang_of_isStronglySubregular hSA hSw uStar
    ⟨isCriticalPoint_of_hasObjGateauxDerivAt_of_isLocalMinimizer
      hSA.convex (hSw.hasGateauxDeriv uStar) hmin, hsub.2⟩

end BangBangNecessity

section SubregularityTheorem

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

private lemma tendsto_dualityPairing_seq {ξSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    {ξ₀ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hξ : Tendsto ξSeq atTop (𝓝 ξ₀))
    {vSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    {v₀ : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (vSeq k))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) v₀))) :
    Tendsto (fun k ↦ dualityPairing (ξSeq k) (vSeq k)) atTop (𝓝 (dualityPairing ξ₀ v₀)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hv_weak.isBounded_range_of_toWeakSpace
  have h1 : Tendsto (fun k ↦ dualityPairing (ξSeq k - ξ₀) (vSeq k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ ‖ξSeq k - ξ₀‖ * C) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact (abs_dualityPairing_le _ _).trans
        (mul_le_mul_of_nonneg_left (hC _ (mem_range_self k)) (norm_nonneg _))
    · have hnorm : Tendsto (fun k ↦ ‖ξSeq k - ξ₀‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hξ
      simpa using hnorm.mul_const C
  have h2 : Tendsto (fun k ↦ dualityPairing ξ₀ (vSeq k)) atTop (𝓝 (dualityPairing ξ₀ v₀)) :=
    tendsto_dualityPairing_of_tendsto_toWeakSpace ξ₀ hv_weak
  have hsum := h1.add h2
  simp only [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [← dualityPairing_add_left, sub_add_cancel]

private lemma isStronglySubregularWith_of_lt_criticalRadius_aux {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J)
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hSw : SwitchingAssumption hSA.convex J Q)
    {uStar : feasibleSet U μ} (hbb : IsBangBang U μ uStar.1)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_lt : ENNReal.ofReal κ < criticalRadius Q uStar) :
    IsStronglySubregularWith Q uStar κ := by
  have := hSA.isFiniteMeasure
  obtain ⟨_, ⟨r, ⟨_, hr_iso⟩, rfl⟩, hlt⟩ := lt_sSup_iff.mp hκ_lt
  rw [ENNReal.ofReal_lt_coe_iff hκ_pos.le] at hlt
  by_contra hnot
  have hnot' : ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : feasibleSet U μ) (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ),
        ‖u.1 - uStar.1‖ ≤ κ → ξ ∈ optimalityMap Q u → ‖ξ‖ < δ → ‖u.1 - uStar.1‖ < ε := hnot
  push Not at hnot'
  obtain ⟨ε, hε_pos, hfail⟩ := hnot'
  have hex : ∀ n : ℕ, ∃ u : feasibleSet U μ, ∃ ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ,
      ‖u.1 - uStar.1‖ ≤ κ ∧ ξ ∈ optimalityMap Q u ∧
        ‖ξ‖ < 1 / ((n : ℝ) + 1) ∧ ε ≤ ‖u.1 - uStar.1‖ := fun n ↦ by
    obtain ⟨u, ξ, hu, hmem, hξ, hge⟩ := hfail (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, ξ, hu, hmem, hξ, hge⟩
  choose uSeq ξSeq hu_ball hmem_seq hξ_lt hu_ge using hex
  obtain ⟨uHat, φ, hφ_mono, hu_weak⟩ := hSA.extract_weak_subseq_feasibleSet uSeq
  have hξ_lim : Tendsto (fun k ↦ ξSeq (φ k)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
    have hdiv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (hξ_lt (φ k)).le.trans hdiv
  have hQ_lim : Tendsto (fun k ↦ Q (uSeq (φ k))) atTop (𝓝 (Q uHat)) :=
    hSw.weakStrongContinuous (uSeq ∘ φ) uHat hu_weak
  have hη_lim : Tendsto (fun k ↦ ξSeq (φ k) - Q (uSeq (φ k))) atTop (𝓝 (-Q uHat)) := by
    simpa only [zero_sub] using hξ_lim.sub hQ_lim
  have hcrit_uHat : IsCriticalPoint Q uHat := by
    refine ⟨-Q uHat, ⟨uHat.2, fun w hw ↦ ?_⟩, (add_neg_cancel (Q uHat)).symm⟩
    have hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (w - (uSeq (φ k)).1)) atTop
        (𝓝 (toWeakSpace ℝ _ (w - uHat.1))) := by
      have hsub := tendsto_const_nhds (x := toWeakSpace ℝ _ w) |>.sub hu_weak
      simpa only [map_sub] using hsub
    have hpair_lim : Tendsto
        (fun k ↦ dualityPairing (ξSeq (φ k) - Q (uSeq (φ k))) (w - (uSeq (φ k)).1))
        atTop (𝓝 (dualityPairing (-Q uHat) (w - uHat.1))) :=
      tendsto_dualityPairing_seq hη_lim hw_weak
    have hle : ∀ k, dualityPairing (ξSeq (φ k) - Q (uSeq (φ k))) (w - (uSeq (φ k)).1) ≤ 0 := by
      intro k
      obtain ⟨ηk, hηk_nc, hηk_eq⟩ := hmem_seq (φ k)
      have h_eq : ξSeq (φ k) - Q (uSeq (φ k)) = ηk := by
        rw [hηk_eq, add_sub_cancel_left]
      rw [h_eq]
      exact hηk_nc.2 w hw
    exact le_of_tendsto hpair_lim (Eventually.of_forall hle)
  have huHat_ball : ‖uHat.1 - uStar.1‖ ≤ (r : ℝ) :=
    (norm_sub_le_of_tendsto_toWeakSpace (fun k ↦ hu_ball (φ k)) hu_weak).trans hlt.le
  have huHat_eq : uHat = uStar := hr_iso uHat huHat_ball hcrit_uHat
  have hu_weak_star : Tendsto (fun k ↦ toWeakSpace ℝ _ (uSeq (φ k)).1) atTop
      (𝓝 (toWeakSpace ℝ _ uStar.1)) := huHat_eq ▸ hu_weak
  have hu_strong : Tendsto (fun k ↦ (uSeq (φ k)).1) atTop (𝓝 uStar.1) :=
    hSA.tendsto_of_isBangBang hbb hu_weak_star
  have hnorm_lim : Tendsto (fun k ↦ ‖(uSeq (φ k)).1 - uStar.1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu_strong
  have hle_zero : ε ≤ 0 := ge_of_tendsto hnorm_lim (Eventually.of_forall fun k ↦ hu_ge (φ k))
  linarith

/-- **Theorem `subregthm` (quantitative radius direction)**: if $u^* \in \mathcal U$ is
bang-bang and $0 < \kappa < \check r_{u^*}$ (which in particular makes $u^*$ a locally isolated
critical point), then $\Phi$ is strongly subregular at $u^*$ on the closed ball of radius
$\kappa$. -/
theorem isStronglySubregularWith_of_lt_criticalRadius {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J)
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hSw : SwitchingAssumption hSA.convex J Q)
    (uStar : feasibleSet U μ)
    (hbb : IsBangBang U μ uStar.1)
    (κ : ℝ) (hκ_pos : 0 < κ) (hκ_lt : ENNReal.ofReal κ < criticalRadius Q uStar) :
    IsStronglySubregularWith Q uStar κ :=
  isStronglySubregularWith_of_lt_criticalRadius_aux hSA hSw hbb hκ_pos hκ_lt

/-- **Theorem `subregthm` (equivalence)**: for a local minimizer $u^* \in \mathcal U$, the
optimality mapping $\Phi$ is strongly subregular at $u^*$ if and only if $u^*$ is bang-bang and
a locally isolated critical point. -/
theorem isStronglySubregular_iff_isBangBang_and_isLocallyIsolatedCriticalPoint
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hSw : SwitchingAssumption hSA.convex J Q)
    (uStar : feasibleSet U μ) (hmin : IsLocalMinimizer J uStar) :
    IsStronglySubregular Q uStar ↔
      IsBangBang U μ uStar.1 ∧ IsLocallyIsolatedCriticalPoint Q uStar := by
  constructor
  · intro hsub
    exact ⟨isBangBang_of_isStronglySubregular hSA hSw uStar hsub,
      isLocallyIsolatedCriticalPoint_of_isStronglySubregular hsub⟩
  · rintro ⟨hbb, hiso⟩
    have hcrit : IsCriticalPoint Q uStar :=
      isCriticalPoint_of_hasObjGateauxDerivAt_of_isLocalMinimizer
        hSA.convex (hSw.hasGateauxDeriv uStar) hmin
    obtain ⟨δ, hδ_pos, hδ_iso⟩ := hiso
    have hδ_le_crit : ENNReal.ofReal δ ≤ criticalRadius Q uStar := by
      rw [ENNReal.ofReal_eq_coe_nnreal hδ_pos.le]
      exact le_sSup ⟨⟨δ, hδ_pos.le⟩, ⟨hδ_pos, hδ_iso⟩, rfl⟩
    have hhalf_lt : ENNReal.ofReal (δ / 2) < criticalRadius Q uStar := by
      refine lt_of_lt_of_le ?_ hδ_le_crit
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos)
    exact ⟨hcrit, δ / 2, half_pos hδ_pos,
      isStronglySubregularWith_of_lt_criticalRadius_aux hSA hSw hbb (half_pos hδ_pos) hhalf_lt⟩

/-- **Theorem `subregthm` (radius equality)**: if $\Phi$ is strongly subregular at $u^*$, then
$\hat\kappa_{u^*} = \check r_{u^*}$. -/
theorem subregularityRadius_eq_criticalRadius_of_isStronglySubregular
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hSw : SwitchingAssumption hSA.convex J Q)
    (uStar : feasibleSet U μ) (hsub : IsStronglySubregular Q uStar) :
    subregularityRadius Q uStar = criticalRadius Q uStar := by
  refine le_antisymm (subregularityRadius_le_criticalRadius Q uStar) (le_of_not_gt fun hlt ↦ ?_)
  have hbb : IsBangBang U μ uStar.1 := isBangBang_of_isStronglySubregular hSA hSw uStar hsub
  obtain ⟨_, ⟨r, ⟨hr_pos, hr_iso⟩, rfl⟩, hsub_lt⟩ := lt_sSup_iff.mp hlt
  have hr_le_crit : (r : ℝ≥0∞) ≤ criticalRadius Q uStar :=
    le_sSup ⟨r, ⟨hr_pos, hr_iso⟩, rfl⟩
  have hsub_ne_top : subregularityRadius Q uStar ≠ ⊤ :=
    ne_top_of_lt (hsub_lt.trans_le le_top)
  let s : ℝ := (subregularityRadius Q uStar).toReal
  have hs_nonneg : 0 ≤ s := ENNReal.toReal_nonneg
  have hs_eq : ENNReal.ofReal s = subregularityRadius Q uStar :=
    ENNReal.ofReal_toReal hsub_ne_top
  have hs_lt_r : s < (r : ℝ) := by
    rw [← hs_eq, ENNReal.ofReal_lt_coe_iff hs_nonneg] at hsub_lt
    exact hsub_lt
  let κ : ℝ := (s + (r : ℝ)) / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith [NNReal.coe_pos.mpr hr_pos]
  have hs_lt_κ : s < κ := by dsimp [κ]; linarith
  have hκ_lt_r : κ < (r : ℝ) := by dsimp [κ]; linarith
  have hκ_lt_crit : ENNReal.ofReal κ < criticalRadius Q uStar :=
    ((ENNReal.ofReal_lt_coe_iff hκ_pos.le).mpr hκ_lt_r).trans_le hr_le_crit
  have hκ_sub := isStronglySubregularWith_of_lt_criticalRadius_aux hSA hSw hbb hκ_pos hκ_lt_crit
  have hκ_le_sub : ENNReal.ofReal κ ≤ subregularityRadius Q uStar := by
    rw [ENNReal.ofReal_eq_coe_nnreal hκ_pos.le]
    exact le_sSup ⟨⟨κ, hκ_pos.le⟩, ⟨hκ_pos, hκ_sub⟩, rfl⟩
  rw [← hs_eq, ENNReal.ofReal_le_ofReal_iff hs_nonneg] at hκ_le_sub
  linarith

end SubregularityTheorem

section LpRegularization

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- The $L^\infty(X)^m$ gradient element representing $x \mapsto |u(x)|^{p-2} u(x)$ for
$u \in \mathcal U$ (and $0$ when the pointwise map does not lie in $L^\infty$). -/
noncomputable def normRpowGrad (p : ℝ) (u : feasibleSet U μ) :
    Lp (EuclideanSpace ℝ (Fin m)) ∞ μ :=
  let g : X → EuclideanSpace ℝ (Fin m) := fun x ↦
    ‖(u.1 : X → EuclideanSpace ℝ (Fin m)) x‖ ^ (p - 2) •
      (u.1 : X → EuclideanSpace ℝ (Fin m)) x
  @dite _ (MemLp g ∞ μ) (Classical.propDecidable _) (fun hg ↦ hg.toLp g) (fun _ ↦ 0)

/-- Definitional unfolding of `normRpowGrad`. -/
theorem normRpowGrad_def (p : ℝ) (u : feasibleSet U μ) :
    normRpowGrad p u =
      let g : X → EuclideanSpace ℝ (Fin m) := fun x ↦
        ‖(u.1 : X → EuclideanSpace ℝ (Fin m)) x‖ ^ (p - 2) •
          (u.1 : X → EuclideanSpace ℝ (Fin m)) x
      @dite _ (MemLp g ∞ μ) (Classical.propDecidable _) (fun hg ↦ hg.toLp g) (fun _ ↦ 0) := by
  unfold normRpowGrad
  rfl

private lemma norm_rpow_smul_self {v : EuclideanSpace ℝ (Fin m)} {p : ℝ} (hp : 1 < p) :
    ‖‖v‖ ^ (p - 2) • v‖ = ‖v‖ ^ (p - 1) := by
  by_cases hv : v = 0
  · rw [hv, norm_zero, smul_zero, norm_zero, Real.zero_rpow (by linarith)]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    calc ‖v‖ ^ (p - 2) * ‖v‖
        = ‖v‖ ^ (p - 2) * ‖v‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖v‖ ^ (p - 2 + 1) := (Real.rpow_add hpos _ _).symm
      _ = ‖v‖ ^ (p - 1) := by ring_nf

private lemma memLp_normRpowGrad (hUc : IsCompact U) {p : ℝ} (hp : 1 < p)
    (u : feasibleSet U μ) :
    MemLp (fun x ↦ ‖(u.1 : X → EuclideanSpace ℝ (Fin m)) x‖ ^ (p - 2) •
      (u.1 : X → EuclideanSpace ℝ (Fin m)) x) ∞ μ := by
  obtain ⟨M₀, hM₀⟩ := hUc.isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ‖(u.1 : X → EuclideanSpace ℝ (Fin m)) x‖ ^ (p - 2) •
        (u.1 : X → EuclideanSpace ℝ (Fin m)) x) μ := by
    have hmap : Measurable (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ (p - 2) • v) :=
      (continuous_norm.measurable.pow_const (p - 2)).smul measurable_id
    exact (hmap.comp_aemeasurable (Lp.aestronglyMeasurable u.1).aemeasurable).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (M ^ (p - 1)) ?_
  filter_upwards [mem_feasibleSet_iff.mp u.2] with x hxU
  rw [norm_rpow_smul_self hp]
  exact Real.rpow_le_rpow (norm_nonneg _) ((hM₀ _ hxU).trans (le_max_left M₀ 0)) (by linarith)

/-- Almost-everywhere representative of `normRpowGrad p u` when $U$ is compact and $p > 1$. -/
theorem normRpowGrad_coeFn_ae (hUc : IsCompact U) {p : ℝ} (hp : 1 < p) (u : feasibleSet U μ) :
    (normRpowGrad p u : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      fun x ↦ ‖(u.1 : X → EuclideanSpace ℝ (Fin m)) x‖ ^ (p - 2) •
        (u.1 : X → EuclideanSpace ℝ (Fin m)) x := by
  have hg := memLp_normRpowGrad hUc hp u
  rw [normRpowGrad_def, dite_eq_left hg]
  exact hg.coeFn_toLp

/-- Pointwise $L^\infty$ bound on `normRpowGrad p u` whenever $\|y\| \le M$ for all $y \in U$. -/
theorem norm_normRpowGrad_le (hUc : IsCompact U) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ y ∈ U, ‖y‖ ≤ M) {p : ℝ} (hp : 1 < p) (u : feasibleSet U μ) :
    ‖normRpowGrad p u‖ ≤ M ^ (p - 1) := by
  have hae : ∀ᵐ x ∂μ, ‖(normRpowGrad p u : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ M ^ (p - 1) := by
    filter_upwards [normRpowGrad_coeFn_ae hUc hp u, mem_feasibleSet_iff.mp u.2] with x hx hxU
    rw [hx, norm_rpow_smul_self hp]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM _ hxU) (by linarith)
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (Real.rpow_nonneg hM_nonneg (p - 1))]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact eLpNormEssSup_le_of_ae_bound hae

private lemma hasDerivAt_norm_add_smul_rpow (w₁ w₂ : EuclideanSpace ℝ (Fin m))
    {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ‖w₁ + r • w₂‖ ^ p)
      (p * ⟪‖w₁ + s • w₂‖ ^ (p - 2) • (w₁ + s • w₂), w₂⟫_ℝ) s := by
  let y : EuclideanSpace ℝ (Fin m) := w₁ + s • w₂
  by_cases hy : y = 0
  · have hzero : p * ⟪‖y‖ ^ (p - 2) • y, w₂⟫_ℝ = 0 := by
      rw [hy, smul_zero, inner_zero_left, mul_zero]
    change HasDerivAt (fun r : ℝ ↦ ‖w₁ + r • w₂‖ ^ p)
      (p * ⟪‖y‖ ^ (p - 2) • y, w₂⟫_ℝ) s
    rw [hzero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun h : ℝ ↦ |h| ^ (p - 1) * ‖w₂‖ ^ p) :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1))).mul continuous_const
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1) * ‖w₂‖ ^ p) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : |(0 : ℝ)| ^ (p - 1) * ‖w₂‖ ^ p = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul]
      have ht : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1) * ‖w₂‖ ^ p) (𝓝 (0 : ℝ))
          (𝓝 (|(0 : ℝ)| ^ (p - 1) * ‖w₂‖ ^ p)) := hcont.continuousAt.tendsto
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with h (hne : h ≠ 0)
    have hsum : w₁ + (s + h) • w₂ = h • w₂ := by
      calc w₁ + (s + h) • w₂ = (w₁ + s • w₂) + h • w₂ := by rw [add_smul, add_assoc]
        _ = y + h • w₂ := rfl
        _ = h • w₂ := by rw [hy, zero_add]
    have hy0 : ‖w₁ + s • w₂‖ ^ p = 0 := by
      change ‖y‖ ^ p = 0
      rw [hy, norm_zero, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [hsum, hy0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, norm_smul,
      Real.norm_eq_abs, Real.mul_rpow (abs_nonneg h) (norm_nonneg w₂),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg h) p)
        (Real.rpow_nonneg (norm_nonneg w₂) p)),
      ← mul_assoc]
    have hpow : |h|⁻¹ * |h| ^ p = |h| ^ (p - 1) := by
      rw [← Real.rpow_neg_one |h|, ← Real.rpow_add (abs_pos.mpr hne)]
      ring_nf
    rw [hpow]
  · have hlin : HasDerivAt (fun r : ℝ ↦ w₁ + r • w₂) w₂ s := by
      have h := ((hasDerivAt_id s).smul_const w₂).const_add w₁
      rwa [one_smul] at h
    have hsq : HasDerivAt (fun r : ℝ ↦ ‖w₁ + r • w₂‖ ^ 2) (2 * ⟪y, w₂⟫_ℝ) s := hlin.norm_sq
    have hy_sq_ne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
    have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ (p / 2)) ((p / 2) * (‖y‖ ^ 2) ^ (p / 2 - 1))
        (‖y‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hy_sq_ne)
    have hcomp := hrpow.comp s hsq
    have hfun : (fun z : ℝ ↦ z ^ (p / 2)) ∘ (fun r : ℝ ↦ ‖w₁ + r • w₂‖ ^ 2) =
        fun r : ℝ ↦ ‖w₁ + r • w₂‖ ^ p := by
      funext r
      dsimp only [Function.comp_def]
      rw [← Real.rpow_natCast ‖w₁ + r • w₂‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    have hderiv : ((p / 2) * (‖y‖ ^ 2) ^ (p / 2 - 1)) * (2 * ⟪y, w₂⟫_ℝ) =
        p * ⟪‖y‖ ^ (p - 2) • y, w₂⟫_ℝ := by
      have hpow2 : (‖y‖ ^ 2) ^ (p / 2 - 1) = ‖y‖ ^ (p - 2) := by
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        ring
      rw [hpow2, real_inner_smul_left]
      ring
    rw [hfun, hderiv] at hcomp
    exact hcomp

/-- Gâteaux differentiability of the $L^p$-regularized objective $\mathcal P_p(\eta)$ for every
$p > 1$ and $\eta \in \mathbb R$ whenever $U$ is compact convex and $\mu$ is finite. -/
theorem hasObjGateauxDerivAt_pRegObjective [IsFiniteMeasure μ] (hUc : IsCompact U)
    (hUconv : Convex ℝ U) {J : feasibleSet U μ → ℝ} {u : feasibleSet U μ}
    {dJ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hJ : HasObjGateauxDerivAt hUconv J u dJ)
    {p : ℝ} (hp : 1 < p) (η : ℝ) :
    HasObjGateauxDerivAt hUconv (pRegObjective J p η) u (dJ + η • normRpowGrad p u) := by
  intro v huv
  let uFun : X → EuclideanSpace ℝ (Fin m) := (u.1 : X → EuclideanSpace ℝ (Fin m))
  let vFun : X → EuclideanSpace ℝ (Fin m) := (v : X → EuclideanSpace ℝ (Fin m))
  obtain ⟨M₀, hM₀⟩ := hUc.isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  let F : ℝ → X → ℝ := fun t x ↦
    (‖uFun x + t • vFun x‖ ^ p - ‖uFun x‖ ^ p) / (p * t)
  let f : X → ℝ := fun x ↦
    ⟪(normRpowGrad p u : X → EuclideanSpace ℝ (Fin m)) x, vFun x⟫_ℝ
  have hF_meas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    refine Eventually.of_forall fun t ↦ ?_
    have hsum : AEStronglyMeasurable (fun x ↦ uFun x + t • vFun x) μ :=
      (Lp.aestronglyMeasurable u.1).add ((Lp.aestronglyMeasurable v).const_smul t)
    have hmap : Measurable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ p) :=
      continuous_norm.measurable.pow_const p
    have h1 : AEStronglyMeasurable (fun x ↦ ‖uFun x + t • vFun x‖ ^ p) μ :=
      (hmap.comp_aemeasurable hsum.aemeasurable).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x ↦ ‖uFun x‖ ^ p) μ :=
      (hmap.comp_aemeasurable (Lp.aestronglyMeasurable u.1).aemeasurable).aestronglyMeasurable
    have hmul : AEStronglyMeasurable
        (fun x ↦ (‖uFun x + t • vFun x‖ ^ p - ‖uFun x‖ ^ p) * (p * t)⁻¹) μ :=
      (h1.sub h2).mul_const (p * t)⁻¹
    exact hmul.congr (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  have hu_bound : ∀ᵐ x ∂μ, ‖uFun x‖ ≤ M := by
    filter_upwards [mem_feasibleSet_iff.mp u.2] with x hx
    exact (hM₀ _ hx).trans (le_max_left M₀ 0)
  have huv_bound : ∀ᵐ x ∂μ, ‖uFun x + vFun x‖ ≤ M := by
    filter_upwards [mem_feasibleSet_iff.mp huv, Lp.coeFn_add u.1 v] with x hx hadd
    rw [← Pi.add_apply (f := uFun) (g := vFun) x, ← hadd]
    exact (hM₀ _ hx).trans (le_max_left M₀ 0)
  have hF_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖F t x‖ ≤ M ^ (p - 1) * (2 * M) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    filter_upwards [hu_bound, huv_bound] with x hux huvx
    have hderiv : ∀ r : ℝ, HasDerivAt (fun s ↦ ‖uFun x + s • vFun x‖ ^ p)
        (p * ⟪‖uFun x + r • vFun x‖ ^ (p - 2) • (uFun x + r • vFun x), vFun x⟫_ℝ) r :=
      fun r ↦ hasDerivAt_norm_add_smul_rpow (uFun x) (vFun x) hp r
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖uFun x + s • vFun x‖ ^ p) (Set.Icc 0 t) :=
      fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ ↦ ‖uFun x + s • vFun x‖ ^ p)
      (fun r ↦ p * ⟪‖uFun x + r • vFun x‖ ^ (p - 2) • (uFun x + r • vFun x), vFun x⟫_ℝ)
      ht.1 hcont (fun s _ ↦ hderiv s)
    simp only [zero_smul, add_zero, sub_zero] at hc_eq
    have hFt_eq : F t x =
        ⟪‖uFun x + c • vFun x‖ ^ (p - 2) • (uFun x + c • vFun x), vFun x⟫_ℝ := by
      dsimp only [F]
      rw [show (‖uFun x + t • vFun x‖ ^ p - ‖uFun x‖ ^ p) / (p * t) =
          ((‖uFun x + t • vFun x‖ ^ p - ‖uFun x‖ ^ p) / t) / p by ring,
        ← hc_eq, mul_div_cancel_left₀ _ hp_pos.ne']
    have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
    have hc_norm : ‖uFun x + c • vFun x‖ ≤ M := by
      have hconv : uFun x + c • vFun x = (1 - c) • uFun x + c • (uFun x + vFun x) := by
        rw [sub_smul, one_smul, smul_add]; abel
      rw [hconv]
      calc ‖(1 - c) • uFun x + c • (uFun x + vFun x)‖
          ≤ ‖(1 - c) • uFun x‖ + ‖c • (uFun x + vFun x)‖ := norm_add_le _ _
        _ = (1 - c) * ‖uFun x‖ + c * ‖uFun x + vFun x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc_Icc.2),
              Real.norm_of_nonneg hc_Icc.1]
        _ ≤ (1 - c) * M + c * M := add_le_add
            (mul_le_mul_of_nonneg_left hux (sub_nonneg.mpr hc_Icc.2))
            (mul_le_mul_of_nonneg_left huvx hc_Icc.1)
        _ = M := by ring
    have hv_norm : ‖vFun x‖ ≤ 2 * M := by
      calc ‖vFun x‖ = ‖(uFun x + vFun x) - uFun x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖uFun x + vFun x‖ + ‖uFun x‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add huvx hux
        _ = 2 * M := by ring
    rw [hFt_eq, Real.norm_eq_abs]
    calc |⟪‖uFun x + c • vFun x‖ ^ (p - 2) • (uFun x + c • vFun x), vFun x⟫_ℝ|
        ≤ ‖‖uFun x + c • vFun x‖ ^ (p - 2) • (uFun x + c • vFun x)‖ * ‖vFun x‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖uFun x + c • vFun x‖ ^ (p - 1) * ‖vFun x‖ := by
          rw [norm_rpow_smul_self hp]
      _ ≤ M ^ (p - 1) * (2 * M) := mul_le_mul
          (Real.rpow_le_rpow (norm_nonneg _) hc_norm (by linarith))
          hv_norm (norm_nonneg _) (Real.rpow_nonneg hM_nonneg _)
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun t ↦ F t x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    filter_upwards [normRpowGrad_coeFn_ae hUc hp u] with x hx
    have hderiv0 := hasDerivAt_norm_add_smul_rpow (uFun x) (vFun x) hp 0
    simp only [zero_smul, add_zero] at hderiv0
    rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv0
    have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ ht ↦ ne_of_gt ht)
    have hslope := (hderiv0.mono_left hsub_nhds).div_const p
    have hfx_eq : (p * ⟪‖uFun x‖ ^ (p - 2) • uFun x, vFun x⟫_ℝ) / p = f x := by
      dsimp only [f]
      rw [hx, mul_div_cancel_left₀ _ hp_pos.ne']
    rw [hfx_eq] at hslope
    refine hslope.congr fun t ↦ ?_
    dsimp only [F]
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div]
    ring
  have hInt_lim : Tendsto (fun t ↦ ∫ x, F t x ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (dualityPairing (normRpowGrad p u) v)) := by
    rw [dualityPairing_def]
    exact tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M ^ (p - 1) * (2 * M)) hF_meas hF_bound (integrable_const _) hF_lim
  have hReg_lim : Tendsto
      (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        ((1 / p) * (∫ x, ‖((u.1 + t • v : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
            X → EuclideanSpace ℝ (Fin m)) x‖ ^ p ∂μ -
          ∫ x, ‖uFun x‖ ^ p ∂μ)) / t
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (dualityPairing (normRpowGrad p u) v)) := by
    refine hInt_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [dite_eq_left ht_Icc]
    have ht_ae : ((u.1 + t • v : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
        X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] fun x ↦ uFun x + t • vFun x := by
      filter_upwards [Lp.coeFn_add u.1 (t • v), Lp.coeFn_smul t v] with x hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
    have hmap : Measurable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ p) :=
      continuous_norm.measurable.pow_const p
    have hut_feas := add_smul_mem_feasibleSet hUconv huv ht_Icc.1 ht_Icc.2
    have hut_bound : ∀ᵐ x ∂μ, ‖uFun x + t • vFun x‖ ^ p ≤ M ^ p := by
      filter_upwards [mem_feasibleSet_iff.mp hut_feas, ht_ae] with x hx htx
      rw [← htx]
      exact Real.rpow_le_rpow (norm_nonneg _) ((hM₀ _ hx).trans (le_max_left M₀ 0)) hp_pos.le
    have hu_pow_bound : ∀ᵐ x ∂μ, ‖uFun x‖ ^ p ≤ M ^ p := by
      filter_upwards [hu_bound] with x hx
      exact Real.rpow_le_rpow (norm_nonneg _) hx hp_pos.le
    have hut_int : Integrable (fun x ↦ ‖uFun x + t • vFun x‖ ^ p) μ :=
      (integrable_const (M ^ p)).mono'
        (hmap.comp_aemeasurable ((Lp.aestronglyMeasurable u.1).add
          ((Lp.aestronglyMeasurable v).const_smul t)).aemeasurable).aestronglyMeasurable
        (hut_bound.mono fun x hx ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using hx)
    have hu_int : Integrable (fun x ↦ ‖uFun x‖ ^ p) μ :=
      (integrable_const (M ^ p)).mono'
        (hmap.comp_aemeasurable (Lp.aestronglyMeasurable u.1).aemeasurable).aestronglyMeasurable
        (hu_pow_bound.mono fun x hx ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using hx)
    have hcong : ∫ x, ‖((u.1 + t • v : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
        X → EuclideanSpace ℝ (Fin m)) x‖ ^ p ∂μ =
        ∫ x, ‖uFun x + t • vFun x‖ ^ p ∂μ :=
      integral_congr_ae (ht_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcong, ← integral_sub hut_int hu_int]
    dsimp only [F]
    rw [integral_div]
    ring
  have hcomb := (hJ v huv).add (hReg_lim.const_mul η)
  rw [dualityPairing_add_left, dualityPairing_smul_left]
  refine hcomb.congr fun t ↦ ?_
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · simp only [dite_eq_left ht, pRegObjective_apply, uFun]
    ring
  · simp [ht]

/-- **Repaired Theorem `regloc`**: if $0 < \kappa < \hat\kappa_{u^*}$ (which in particular ensures
$\Phi$ satisfies strong subregularity on the ball of radius $\kappa$), then local minimizers
$u_\eta$ of $\mathcal P_p(\eta)$ ($p > 1$) satisfying $\|u_\eta - u^*\|_{L^1} \le \kappa$
converge strongly in $L^1(X)^m$ to $u^*$ as $\eta \to 0^+$. -/
theorem tendsto_zero_of_isLocalMinimizer_pRegObjective {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J)
    {Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hSw : SwitchingAssumption hSA.convex J Q)
    (uStar : feasibleSet U μ)
    {p : ℝ} (hp : 1 < p) {κ : ℝ} (hκ_pos : 0 < κ)
    (hκ_lt : ENNReal.ofReal κ < subregularityRadius Q uStar) :
    ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ uη : feasibleSet U μ, IsLocalMinimizer (pRegObjective J p η) uη →
        ‖uη.1 - uStar.1‖ ≤ κ → ‖uη.1 - uStar.1‖ < ε := by
  have := hSA.isFiniteMeasure
  have hκ_sub := isStronglySubregularWith_of_lt_subregularityRadius hκ_pos hκ_lt
  obtain ⟨M₀, hM₀⟩ := hSA.isCompact.isBounded.exists_norm_le
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ y ∈ U, ‖y‖ ≤ M := fun y hy ↦ (hM₀ y hy).trans (le_max_left M₀ 1)
  have hMp_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM_pos (p - 1)
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hκ_sub ε hε
  refine ⟨δ / M ^ (p - 1), div_pos hδ_pos hMp_pos, fun η hη_pos hη_lt uη hmin_η hball ↦ ?_⟩
  have hderiv_η := hasObjGateauxDerivAt_pRegObjective hSA.isCompact hSA.convex
    (hSw.hasGateauxDeriv uη) hp η
  have hnn := nonneg_dualityPairing_of_isLocalMinimizer hSA.convex hderiv_η hmin_η
  have hopt_uη : -(η • normRpowGrad p uη) ∈ optimalityMap Q uη := by
    refine ⟨-(Q uη + η • normRpowGrad p uη), ⟨uη.2, fun w hw ↦ ?_⟩, ?_⟩
    · rw [dualityPairing_neg_left]
      exact neg_nonpos.mpr (hnn ⟨w, hw⟩)
    · rw [neg_add, add_neg_cancel_left]
  have hnorm_ξ : ‖-(η • normRpowGrad p uη)‖ < δ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
    have hgrad_le := norm_normRpowGrad_le hSA.isCompact hM_pos.le hM_bound hp uη
    have hmul_le : η * ‖normRpowGrad p uη‖ ≤ η * M ^ (p - 1) :=
      mul_le_mul_of_nonneg_left hgrad_le hη_pos.le
    have hlt_δ : η * M ^ (p - 1) < δ := (lt_div_iff₀ hMp_pos).mp hη_lt
    exact hmul_le.trans_lt hlt_δ
  exact hδ uη (-(η • normRpowGrad p uη)) hball hopt_uη hnorm_ξ

end LpRegularization

end Papers.arxiv_2307_05418
