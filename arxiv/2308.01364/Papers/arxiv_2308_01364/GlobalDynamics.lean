module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga,
   Josep Sardanyés, Daniel Pérez-Palau, "Dispersal-enhanced resilience in two-patch
   metapopulations: origin's instability type matters", arXiv:2308.01364 (v2),
   https://arxiv.org/abs/2308.01364, DOI: https://doi.org/10.1007/s12064-023-00411-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2308_01364.Defs
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Papers.arxiv_2308_01364.EquilibriaBifurcation
import Papers.arxiv_2308_01364.NullclinesInvariance
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

/-!
# Global Dynamics and Heteroclinic Connections (`arXiv:2308.01364v2`, Section 2.1)

Formalizes Section 2.1 (`thm:gd` (1)–(4)) of Jorba-Cuscó, Oliva-Zúniga, Sardanyés, and
Pérez-Palau (`arXiv:2308.01364v2`) under standard Lean axioms.

## Main declarations and source correspondence

- `metapopPotential`, `hasFDerivAt_metapopPotential`, `hasDerivAt_metapopPotential_comp`,
  `hasDerivWithinAt_metapopPotential_comp`: exact gradient potential (`∇Φ = metapopField`).
- `not_isPeriodicSol_metapopField` (`thm:gd` (1), `def_arXive.tex:365`): no nonconstant periodic
  solutions in `ℝ × ℝ`.
- `strictMono_metapopPotential_of_isCompleteSol`: strict monotonicity along non-equilibrium orbits.
- `isLocallyAsymptoticallyStable_coexistenceEq`,
  `isGloballyAsymptoticallyStableIn_coexistenceEq` (`thm:gd` (2), `def_arXive.tex:366`): global
  asymptotic stability of `coexistenceEq r k D` in `openQuadrant`.
- `exists_continuum_heteroclinic_of_lt_crit`, `infinite_heteroclinic_of_lt_crit`,
  `infinite_heteroclinicOrbits_of_lt_crit` (`thm:gd` (3), `def_arXive.tex:367`): infinitely many
  (continuum, pairwise orbit-distinct) heteroclinic connections for `0 ≤ D < r / (1 + r)`.
- `exists_heteroclinic_of_crit_lt`, `sameOrbit_of_isHeteroclinicConnection_of_crit_lt`
  (`thm:gd` (4), `def_arXive.tex:368`): existence in `openQuadrant` and global uniqueness up to
  `SameOrbit` in `ℝ × ℝ` for `r / (1 + r) < D`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2308_01364

/-! ### 1. Exact Gradient Potential and Absence of Periodic Orbits (`thm:gd` (1)) -/

/-- Exact gradient potential
`Φ(x₁, x₂) = (x₁² / 2 - x₁³ / 3) + (r x₂² / 2 - r / (3 k) x₂³) - (D / 2) (x₁ - x₂)²`
satisfying `∇Φ = metapopField r k D`. -/
noncomputable def metapopPotential (r k D : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 / 2 - p.1 ^ 3 / 3) + (r * p.2 ^ 2 / 2 - r / (3 * k) * p.2 ^ 3) -
    D / 2 * (p.1 - p.2) ^ 2

/-- Defining equality for `metapopPotential`. -/
theorem metapopPotential_def (r k D : ℝ) :
    metapopPotential r k D = fun p : ℝ × ℝ ↦
      (p.1 ^ 2 / 2 - p.1 ^ 3 / 3) + (r * p.2 ^ 2 / 2 - r / (3 * k) * p.2 ^ 3) -
        D / 2 * (p.1 - p.2) ^ 2 := by rfl

/-- Evaluation formula for `metapopPotential`. -/
@[simp] theorem metapopPotential_apply (r k D : ℝ) (p : ℝ × ℝ) :
    metapopPotential r k D p =
      (p.1 ^ 2 / 2 - p.1 ^ 3 / 3) + (r * p.2 ^ 2 / 2 - r / (3 * k) * p.2 ^ 3) -
        D / 2 * (p.1 - p.2) ^ 2 := by rfl

private lemma continuous_metapopPotential (r k D : ℝ) :
    Continuous (metapopPotential r k D) := by
  rw [metapopPotential_def]; fun_prop

private lemma continuous_metapopField (r k D : ℝ) :
    Continuous (metapopField r k D) :=
  (contDiff_metapopField r k D).continuous

/-- Exact Fréchet derivative `∇Φ(p)` of `metapopPotential r k D` at `p : ℝ × ℝ`. -/
theorem hasFDerivAt_metapopPotential (r k D : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (metapopPotential r k D)
      ((metapopField r k D p).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (metapopField r k D p).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfst := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ) (x := p)
  have hsnd := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ) (x := p)
  have ha := ((((hfst.pow 2).mul_const (1 / 2 : ℝ)).sub
    ((hfst.pow 3).mul_const (1 / 3 : ℝ))).add
    (((hsnd.pow 2).const_mul (r / 2)).sub ((hsnd.pow 3).const_mul (r / (3 * k))))).sub
    (((hfst.sub hsnd).pow 2).const_mul (D / 2))
  have hfun : (fun q : ℝ × ℝ ↦ (q.1 ^ 2 / 2 - q.1 ^ 3 / 3) +
      (r * q.2 ^ 2 / 2 - r / (3 * k) * q.2 ^ 3) - D / 2 * (q.1 - q.2) ^ 2) =
      fun q ↦ ((q.1 ^ 2 * (1 / 2) - q.1 ^ 3 * (1 / 3)) +
        (r / 2 * q.2 ^ 2 - r / (3 * k) * q.2 ^ 3)) - D / 2 * (q.1 - q.2) ^ 2 := by
    ext q; ring
  rw [metapopPotential_def, hfun]
  refine ha.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [metapopField_fst, metapopField_snd]
  by_cases hk : k = 0
  · subst hk; simp; ring
  · field_simp [hk]; ring

/-- Along any differentiable trajectory `γ` with `γ' t = metapopField r k D (γ t)`, the potential
derivative is `(f₁(γ t))² + (f₂(γ t))²`. -/
theorem hasDerivAt_metapopPotential_comp {r k D : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (metapopField r k D (γ t)) t) :
    HasDerivAt (fun s ↦ metapopPotential r k D (γ s))
      ((metapopField r k D (γ t)).1 ^ 2 + (metapopField r k D (γ t)).2 ^ 2) t := by
  refine ((hasFDerivAt_metapopPotential r k D (γ t)).comp_hasDerivAt t hγ).congr_deriv ?_
  simp; ring

/-- Along any trajectory `γ` satisfying `HasDerivWithinAt γ (metapopField r k D (γ t)) s t`,
`metapopPotential r k D ∘ γ` has the corresponding within-derivative. -/
theorem hasDerivWithinAt_metapopPotential_comp {r k D : ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (metapopField r k D (γ t)) s t) :
    HasDerivWithinAt (fun u ↦ metapopPotential r k D (γ u))
      ((metapopField r k D (γ t)).1 ^ 2 + (metapopField r k D (γ t)).2 ^ 2) s t := by
  refine ((hasFDerivAt_metapopPotential r k D (γ t)).comp_hasDerivWithinAt t hγ).congr_deriv ?_
  simp; ring

private lemma isLocalForwardODESol_of_shift {r k D : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsCompleteSol (metapopField r k D) γ) (t₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsLocalForwardODESol (metapopField r k D) univ (γ t₀) T (fun s ↦ γ (t₀ + s)) := by
  rw [isCompleteSol_iff] at hγ
  refine ⟨hT, by simp, fun _ _ ↦ mem_univ _, fun s _ ↦ ?_⟩
  have h := (hγ (t₀ + s)).scomp s ((hasDerivAt_id' s).const_add t₀)
  simpa only [Function.comp_def, one_smul] using h.hasDerivWithinAt

private lemma eq_of_isCompleteSol_eq_at {r k D : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ}
    (hγ₁ : IsCompleteSol (metapopField r k D) γ₁)
    (hγ₂ : IsCompleteSol (metapopField r k D) γ₂) (heq : γ₁ t₁ = γ₂ t₂) :
    ∀ s : ℝ, γ₁ (s + t₁) = γ₂ (s + t₂) := by
  rw [isCompleteSol_iff] at hγ₁ hγ₂
  have hneg_lip : LocallyLipschitzOn univ (fun p ↦ -metapopField r k D p) :=
    ((contDiff_metapopField r k D).neg.of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).locallyLipschitz.locallyLipschitzOn
  have hneg_sol : ∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (metapopField r k D (γ t)) t) →
      ∀ t₀ T, 0 ≤ T →
        ODE.IsLocalForwardODESol (fun p ↦ -metapopField r k D p) univ (γ t₀) T
          (fun s ↦ γ (t₀ - s)) := by
    intro γ hγ t₀ T hT
    refine ⟨hT, by simp, fun _ _ ↦ mem_univ _, fun s _ ↦ ?_⟩
    have h := (hγ (t₀ - s)).scomp s ((hasDerivAt_id' s).const_sub t₀)
    simpa only [Function.comp_def, neg_one_smul] using h.hasDerivWithinAt
  intro s
  rcases le_total 0 s with hs | hs
  · have h1 := isLocalForwardODESol_of_shift (isCompleteSol_iff.mpr hγ₁) t₁ hs
    have h2 := isLocalForwardODESol_of_shift (isCompleteSol_iff.mpr hγ₂) t₂ hs
    rw [heq] at h1
    simpa only [add_comm] using
      ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_metapopField r k D univ)
        h1 h2 ⟨hs, le_rfl⟩
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have h1 := hneg_sol γ₁ hγ₁ t₁ (-s) hns
    have h2 := hneg_sol γ₂ hγ₂ t₂ (-s) hns
    rw [heq] at h1
    simpa only [sub_neg_eq_add, add_comm] using
      ODE.eqOn_Icc_of_locallyLipschitzOn hneg_lip h1 h2 ⟨hns, le_rfl⟩

private lemma eq_const_of_isCompleteSol_eq_zero {r k D : ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hγ : IsCompleteSol (metapopField r k D) γ) (heq : metapopField r k D (γ t₀) = (0, 0)) :
    ∀ t : ℝ, γ t = γ t₀ := by
  let c : ℝ → ℝ × ℝ := fun _ ↦ γ t₀
  have hc : IsCompleteSol (metapopField r k D) c := isCompleteSol_iff.mpr fun t ↦
    (hasDerivAt_const t (γ t₀)).congr_deriv (by simp [c, heq]; rfl)
  intro t
  simpa [c] using eq_of_isCompleteSol_eq_at (t₁ := t₀) (t₂ := 0) hγ hc rfl (t - t₀)

private lemma eq_zero_of_sq_add_sq_le_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 0) :
    (a, b) = (0, 0) :=
  Prod.ext (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a)))
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b)))

private lemma metapopField_ne_zero_of_het {r k D : ℝ} {p q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicConnection (metapopField r k D) p q γ) (t : ℝ) :
    metapopField r k D (γ t) ≠ (0, 0) := fun hzero ↦
  have hγ' := isHeteroclinicConnection_iff.mp hγ
  have hc := eq_const_of_isCompleteSol_eq_zero hγ'.2.1 hzero
  hγ'.1 ((tendsto_nhds_unique hγ'.2.2.1 (tendsto_const_nhds.congr'
    (Eventually.of_forall fun s ↦ (hc s).symm))).trans
    (tendsto_nhds_unique (tendsto_const_nhds.congr'
      (Eventually.of_forall fun s ↦ (hc s).symm)) hγ'.2.2.2))

/-- **Absence of periodic orbits** (`thm:gd` (1)): `metapopField r k D` has no nonconstant periodic
solutions in `ℝ × ℝ`. -/
theorem not_isPeriodicSol_metapopField (r k D : ℝ) (γ : ℝ → ℝ × ℝ) :
    ¬ IsPeriodicSol (metapopField r k D) γ := by
  rw [isPeriodicSol_iff, isCompleteSol_iff]
  rintro ⟨hcomp, ⟨T, hT, hper⟩, ⟨t₁, t₂, hne⟩⟩
  let g : ℝ → ℝ := fun t ↦ metapopPotential r k D (γ t)
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g ((metapopField r k D (γ t)).1 ^ 2 + (metapopField r k D (γ t)).2 ^ 2) t :=
    fun t ↦ hasDerivAt_metapopPotential_comp (hcomp t)
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun t ↦ (hg_deriv t).differentiableAt)
    fun t ↦ by rw [(hg_deriv t).deriv]; positivity
  have hg_T : g T = g 0 := by
    have h0 := hper 0; rw [zero_add] at h0; dsimp [g]; rw [h0]
  have hg_eq_nhds : g =ᶠ[𝓝 (T / 2)] fun _ ↦ g 0 := by
    filter_upwards [Icc_mem_nhds (by linarith : 0 < T / 2) (by linarith : T / 2 < T)] with t ht
    exact le_antisymm ((hg_mono ht.2).trans hg_T.le) (hg_mono ht.1)
  have heq0 : (metapopField r k D (γ (T / 2))).1 ^ 2 + (metapopField r k D (γ (T / 2))).2 ^ 2 = 0 :=
    (hg_deriv (T / 2)).unique ((hasDerivAt_const (T / 2) (g 0)).congr_of_eventuallyEq hg_eq_nhds)
  have hconst := eq_const_of_isCompleteSol_eq_zero (isCompleteSol_iff.mpr hcomp)
    (eq_zero_of_sq_add_sq_le_zero heq0.le)
  exact hne ((hconst t₁).trans (hconst t₂).symm)

/-- Along any non-equilibrium complete solution of `metapopField r k D`, `metapopPotential r k D`
is strictly increasing. -/
theorem strictMono_metapopPotential_of_isCompleteSol {r k D : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsCompleteSol (metapopField r k D) γ) (hne : metapopField r k D (γ 0) ≠ (0, 0)) :
    StrictMono (fun t ↦ metapopPotential r k D (γ t)) := by
  have hγ' := isCompleteSol_iff.mp hγ
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_metapopPotential_comp (hγ' t)).deriv]
  by_contra hle; push Not at hle
  have h0 : metapopField r k D (γ t) = (0, 0) := eq_zero_of_sq_add_sq_le_zero hle
  exact hne ((eq_const_of_isCompleteSol_eq_zero hγ h0 0).symm ▸ h0)

/-! ### 2. Global Asymptotic Stability of `P₃` in `openQuadrant` (`thm:gd` (2)) -/

/-- **Local asymptotic stability of the coexistence equilibrium**: for `r, k > 0` and `D ≥ 0`,
`coexistenceEq r k D` has Hurwitz linearization and is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_coexistenceEq {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD : 0 ≤ D) :
    ODE.IsLocallyAsymptoticallyStable (metapopField r k D) (coexistenceEq r k D) := by
  let p := coexistenceEq r k D
  have hp1 : 0 < p.1 := coexistenceEq_fst_pos hr hk hD
  have hp2 : 0 < p.2 := coexistenceEq_snd_pos hr hk hD
  have heq : metapopField r k D p = (0, 0) := metapopField_coexistenceEq hr hk hD
  have heq1 : p.1 * (1 - p.1) + D * (p.2 - p.1) = 0 := by
    simpa [metapopField_fst] using congrArg Prod.fst heq
  have heq2 : r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2) = 0 := by
    simpa [metapopField_snd] using congrArg Prod.snd heq
  let A₁ : ℝ := p.1 + D * p.2 / p.1
  let A₂ : ℝ := r / k * p.2 + D * p.1 / p.2
  have hdiag1 : 1 - 2 * p.1 - D = -A₁ := by
    dsimp [A₁]; field_simp [hp1.ne']; linarith
  have hdiag2 : r - 2 * (r / k) * p.2 - D = -A₂ := by
    have hlin : (r * k - 2 * r * p.2 - D * k) * p.2 + (r * p.2 ^ 2 + D * p.1 * k) =
        k * (r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2)) := by
      field_simp [hk.ne']; ring
    rw [heq2, mul_zero] at hlin
    dsimp [A₂]; field_simp [hp2.ne', hk.ne']; linarith
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 - 2 * p.1 - D, D], ![D, r - 2 * (r / k) * p.2 - D]]
  have htr : M.trace < 0 := by
    rw [Matrix.trace_fin_two]
    change (1 - 2 * p.1 - D) + (r - 2 * (r / k) * p.2 - D) < 0
    rw [hdiag1, hdiag2]; have : 0 < A₁ := by positivity
    have : 0 < A₂ := by positivity
    linarith
  have hdet : 0 < M.det := by
    rw [Matrix.det_fin_two]
    change (1 - 2 * p.1 - D) * (r - 2 * (r / k) * p.2 - D) - D * D > 0
    have hdet_id : (-A₁) * (-A₂) - D * D =
        p.1 * (r / k * p.2) + D * p.2 * (r / k * p.2) / p.1 + D * p.1 ^ 2 / p.2 := by
      dsimp [A₁, A₂]; field_simp [hp1.ne', hp2.ne', hk.ne']; ring
    rw [hdiag1, hdiag2, hdet_id]
    have hp_pos : 0 < p.1 * (r / k * p.2) := mul_pos hp1 (mul_pos (div_pos hr hk) hp2)
    have hn1 : 0 ≤ D * p.2 * (r / k * p.2) / p.1 := by positivity
    have hn2 : 0 ≤ D * p.1 ^ 2 / p.2 := by positivity
    linarith
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
    (hasFDerivAt_metapopField r k D p) htr hdet

/-- **Global asymptotic stability of `P₃` in `openQuadrant`** (`thm:gd` (2)): for `r, k > 0` and
`D ≥ 0`, `coexistenceEq r k D` is globally asymptotically stable in `openQuadrant`. -/
theorem isGloballyAsymptoticallyStableIn_coexistenceEq {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD : 0 ≤ D) :
    ODE.IsGloballyAsymptoticallyStableIn (metapopField r k D) openQuadrant
      (coexistenceEq r k D) := by
  refine ⟨mem_openQuadrant_iff.mpr ⟨coexistenceEq_fst_pos hr hk hD, coexistenceEq_snd_pos hr hk hD⟩,
    (isLocallyAsymptoticallyStable_coexistenceEq hr hk hD).isLyapunovStable, fun x hx hx0 ↦ ?_⟩
  rw [mem_openQuadrant_iff] at hx0
  let m : ℝ := min (min (1 / 2) (k / 2)) (min (x 0).1 (x 0).2)
  let M : ℝ := max (max 1 k) (max (x 0).1 (x 0).2)
  have hm_pos : 0 < m := lt_min (lt_min (by norm_num) (by linarith)) (lt_min hx0.1 hx0.2)
  let K : Set (ℝ × ℝ) := Icc m M ×ˢ Icc m M
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hx0_K : x 0 ∈ K :=
    ⟨⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩,
      ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩⟩
  have hK_trap : ∀ t ≥ 0, x t ∈ K := fun t ht ↦
    localForward_mem_Icc_prod hr hk hD hm_pos.le (min_le_left _ _) (le_max_left _ _)
      (hx.restrict_Icc ht) hx0_K t ⟨ht, le_rfl⟩
  let g : ℝ → ℝ := fun t ↦ metapopPotential r k D (x t)
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (metapopField r k D p).1 ^ 2 + (metapopField r k D p).2 ^ 2
  let g' : ℝ → ℝ := fun t ↦ ψ (x t)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuous_metapopPotential r k D).comp_continuousOn hx.continuousOn
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ ((hasDerivWithinAt_metapopPotential_comp
        (hx.hasDerivWithinAt ht.le)).hasDerivAt
        (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro t ht
      rw [((hasDerivWithinAt_metapopPotential_comp (hx.hasDerivWithinAt ht.le)).hasDerivAt
        (Ici_mem_nhds ht)).deriv]
      positivity
  have hg_bdd : BddAbove (g '' Ici 0) := by
    obtain ⟨B, hB⟩ := (hK_comp.image_of_continuousOn
      (continuous_metapopPotential r k D).continuousOn).bddAbove
    exact ⟨B, fun _ ⟨t, ht, h⟩ ↦ h ▸ hB ⟨x t, hK_trap t ht, rfl⟩⟩
  have hg_lim : Tendsto g atTop (𝓝 (⨆ s : ℝ, g (max s 0))) :=
    (tendsto_atTop_ciSup
      (fun a b hab ↦ hg_mono (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl))
      ⟨hg_bdd.some, fun _ ⟨s, h⟩ ↦ h ▸ hg_bdd.choose_spec ⟨max s 0, le_max_right _ _, rfl⟩⟩).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; rw [max_eq_left hs])
  have hg'_uc : UniformContinuousOn g' (Ici 0) := by
    obtain ⟨C₀, hC₀⟩ := (hK_comp.image_of_continuousOn
      (continuous_metapopField r k D).norm.continuousOn).bddAbove
    let C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
    have hx_lip : LipschitzOnWith C x (Ici 0) :=
      (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ hx.hasDerivWithinAt ht) fun t ht ↦
          (hC₀ ⟨x t, hK_trap t ht, rfl⟩).trans (le_max_left _ _)
    have hψ_cont : Continuous ψ :=
      ((continuous_fst.comp (continuous_metapopField r k D)).pow 2).add
        ((continuous_snd.comp (continuous_metapopField r k D)).pow 2)
    exact (hK_comp.uniformContinuousOn_of_continuous hψ_cont.continuousOn).comp
      hx_lip.uniformContinuousOn fun t ht ↦ hK_trap t ht
  have hg'_lim : Tendsto g' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hg_cont hg_lim
      (fun t ht ↦ hasDerivWithinAt_metapopPotential_comp (hx.hasDerivWithinAt_Ici ht)) hg'_uc
  have hf_zero : Tendsto (fun t ↦ metapopField r k D (x t)) atTop (𝓝 (0, 0)) := by
    have hcoord : ∀ f : ℝ → ℝ, (∀ t, f t ^ 2 ≤ g' t) → Tendsto f atTop (𝓝 0) := fun f hf ↦
      tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa only [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp
            (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'_lim
              (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hf))
    exact (hcoord _ fun t ↦ by
        dsimp [g', ψ]; linarith [sq_nonneg (metapopField r k D (x t)).2]).prodMk_nhds
      (hcoord _ fun t ↦ by dsimp [g', ψ]; linarith [sq_nonneg (metapopField r k D (x t)).1])
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hno⟩ := hnot
  let tseq : ℕ → ℝ := fun n ↦ (hno (n : ℝ)).choose
  have htseq_ge : ∀ n : ℕ, (n : ℝ) ≤ tseq n := fun n ↦ (hno (n : ℝ)).choose_spec.1
  obtain ⟨q, hqK, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq fun n ↦
    hK_trap (tseq n) ((Nat.cast_nonneg n).trans (htseq_ge n))
  have hfq0 : metapopField r k D q = (0, 0) := tendsto_nhds_unique
    (((continuous_metapopField r k D).tendsto q).comp hφ_lim)
    (hf_zero.comp ((tendsto_atTop_mono htseq_ge tendsto_natCast_atTop_atTop).comp
      hφ_mono.tendsto_atTop))
  have hq_eq : q = coexistenceEq r k D := (coexistenceEq_eq_iff hr hk hD).mpr
    (mem_coexistenceSet_iff.mpr
      ⟨hfq0, lt_of_lt_of_le hm_pos hqK.1.1, lt_of_lt_of_le hm_pos hqK.2.1⟩)
  have hdist_lim : Tendsto (fun j ↦ dist (x (tseq (φ j))) (coexistenceEq r k D)) atTop (𝓝 0) := by
    rw [← hq_eq, ← dist_self q]
    exact ((continuous_id.dist continuous_const).tendsto q).comp hφ_lim
  linarith [ge_of_tendsto hdist_lim (Eventually.of_forall fun j ↦ (hno (φ j : ℝ)).choose_spec.2)]

/-! ### 3. Gluing Complete Solutions and Continuum Heteroclinic Connections (`thm:gd` (3)) -/

private lemma glue_completeSol {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {x_fwd x_bwd : ℝ → ℝ × ℝ}
    (hfwd : ODE.IsGlobalForwardODESol f univ p₀ x_fwd)
    (hbwd : ODE.IsGlobalForwardODESol (fun p ↦ -f p) univ p₀ x_bwd) :
    let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then x_fwd t else x_bwd (-t)
    IsCompleteSol f γ ∧ γ 0 = p₀ ∧ (∀ t ≥ 0, γ t = x_fwd t) ∧ (∀ t ≤ 0, γ t = x_bwd (-t)) := by
  intro γ
  have h0 : γ 0 = p₀ := by
    dsimp [γ]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl), hfwd.apply_zero]
  have hge : ∀ t ≥ 0, γ t = x_fwd t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)
  have hle : ∀ t ≤ 0, γ t = x_bwd (-t) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · rw [neg_zero, h0, hbwd.apply_zero]
    · exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hlt h)
  have hd_fwd : ∀ t ≥ 0, HasDerivWithinAt γ (f (γ t)) (Ici 0) t := fun t ht ↦ by
    rw [hge t ht]
    exact (hfwd.hasDerivWithinAt ht).congr (fun s hs ↦ hge s hs) (hge t ht)
  have hd_bwd : ∀ t ≤ 0, HasDerivWithinAt γ (f (γ t)) (Iic 0) t := fun t ht ↦ by
    have hmaps : MapsTo (fun s : ℝ ↦ -s) (Iic 0) (Ici 0) := fun s hs ↦ neg_nonneg.mpr hs
    have hcomp := (hbwd.hasDerivWithinAt (neg_nonneg.mpr ht)).scomp t
      (hasDerivAt_neg t).hasDerivWithinAt hmaps
    have hneg : (-1 : ℝ) • (-f (x_bwd (-t))) = f (γ t) := by rw [hle t ht]; simp
    have hd_comp : HasDerivWithinAt (fun s ↦ x_bwd (-s)) (f (γ t)) (Iic 0) t := by
      simpa only [Function.comp_def, hneg] using hcomp
    exact hd_comp.congr (fun s hs ↦ hle s hs) (hle t ht)
  refine ⟨isCompleteSol_iff.mpr fun t ↦ ?_, h0, hge, hle⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact (hd_bwd t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · have hunion := (hd_bwd 0 le_rfl).union (hd_fwd 0 le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · exact (hd_fwd t hgt.le).hasDerivAt (Ici_mem_nhds hgt)

/-- **Continuum of heteroclinic connections for `0 ≤ D < r / (1 + r)`** (`thm:gd` (3)): when the
origin is a repelling node, there exists a continuum `{γ θ | θ ∈ (0, 1)}` of pairwise
orbit-distinct heteroclinic connections from `originEq` to `coexistenceEq r k D` remaining in
`openQuadrant` for all `t ≥ 0`. -/
theorem exists_continuum_heteroclinic_of_lt_crit {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD0 : 0 ≤ D) (hD : D < r / (1 + r)) :
    ∃ γ : ℝ → ℝ → ℝ × ℝ,
      (∀ θ ∈ Ioo (0 : ℝ) 1,
        IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) (γ θ) ∧
          ∀ t ≥ 0, γ θ t ∈ openQuadrant) ∧
      ∀ θ₁ ∈ Ioo (0 : ℝ) 1, ∀ θ₂ ∈ Ioo (0 : ℝ) 1, θ₁ ≠ θ₂ → ¬ SameOrbit (γ θ₁) (γ θ₂) := by
  have hrep := (origin_repelling_node_iff k hr).mpr hD
  obtain ⟨hstab_bwd, δ_attr, hδ_attr, hattr_bwd⟩ := hrep.2.2.1
  obtain ⟨δ₁, hδ₁, htrap₁⟩ := hstab_bwd.2 1 zero_lt_one
  let δ : ℝ := min δ_attr (min δ₁ 1)
  have hδ : 0 < δ := lt_min hδ_attr (lt_min hδ₁ zero_lt_one)
  have hneg_lip : LocallyLipschitzOn univ (fun p ↦ -metapopField r k D p) :=
    ((contDiff_metapopField r k D).neg.of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).locallyLipschitz.locallyLipschitzOn
  let A : ℝ := 1 / (2 * (1 + r))
  let B : ℝ := 1 / 3 + r / (3 * k)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let s₁ : ℝ := min (δ / 2) (A / (2 * B))
  have hs₁ : 0 < s₁ := lt_min (half_pos hδ) (div_pos hA (mul_pos two_pos hB))
  let c : ℝ := s₁ ^ 2 * (A / 2)
  have hc : 0 < c := mul_pos (sq_pos_of_pos hs₁) (half_pos hA)
  have hpot_ray : ∀ θ ∈ Ioo (0 : ℝ) 1, c ≤ metapopPotential r k D (s₁, θ * s₁) := fun θ hθ ↦ by
    have hid : metapopPotential r k D (s₁, θ * s₁) = s₁ ^ 2 *
        ((1 + r * θ ^ 2 - D * (1 - θ) ^ 2) / 2 - s₁ * (1 / 3 + r * θ ^ 3 / (3 * k))) := by
      rw [metapopPotential_apply]; field_simp [hk.ne']; ring
    have hD_le := mul_le_mul_of_nonneg_right hD.le (sq_nonneg (1 - θ))
    have h1r : (1 + r : ℝ) ≠ 0 := by positivity
    have halg : (1 + r * θ ^ 2 - r / (1 + r) * (1 - θ) ^ 2) / 2 =
        (1 + r * θ) ^ 2 / (2 * (1 + r)) := by field_simp [h1r]; ring
    have hquad_lo : A ≤ (1 + r * θ ^ 2 - D * (1 - θ) ^ 2) / 2 := by
      have h1 : 1 ≤ (1 + r * θ) ^ 2 := by nlinarith [mul_pos hr hθ.1]
      linarith [halg, div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (1 + r))]
    have hcub_hi : 1 / 3 + r * θ ^ 3 / (3 * k) ≤ B := by
      have hmul : r * θ ^ 3 / (3 * k) ≤ r / (3 * k) := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hr.le (pow_le_one₀ hθ.1.le hθ.2.le)) (by positivity)
      dsimp [B]; linarith
    have hs₁_cub : s₁ * (1 / 3 + r * θ ^ 3 / (3 * k)) ≤ A / 2 :=
      (mul_le_mul_of_nonneg_left hcub_hi hs₁.le).trans
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le).trans_eq (by field_simp [hB.ne']))
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s₁)
  let has_s : ∀ θ : ℝ, ∃ s : ℝ,
      (θ ∈ Ioo (0 : ℝ) 1 → s ∈ Icc 0 s₁ ∧ metapopPotential r k D (s, θ * s) = c / 2) := fun θ ↦ by
    by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
    · have hcont : ContinuousOn (fun s : ℝ ↦ metapopPotential r k D (s, θ * s)) (Icc 0 s₁) :=
        ((continuous_metapopPotential r k D).comp
          (continuous_id.prodMk (continuous_const.mul continuous_id))).continuousOn
      have h0_pot : metapopPotential r k D (0, θ * 0) = 0 := by simp [metapopPotential_apply]
      have hc_mem : c / 2 ∈ Icc (metapopPotential r k D (0, θ * 0))
          (metapopPotential r k D (s₁, θ * s₁)) := by
        rw [h0_pot]; exact ⟨by linarith, by linarith [hpot_ray θ hθ]⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hs₁.le hcont hc_mem
      exact ⟨s, fun _ ↦ ⟨hs_mem, hs_eq⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hθ h)⟩
  let sθ : ℝ → ℝ := fun θ ↦ (has_s θ).choose
  let p₀ : ℝ → ℝ × ℝ := fun θ ↦ (sθ θ, θ * sθ θ)
  have hp₀_spec : ∀ θ ∈ Ioo (0 : ℝ) 1,
      0 < sθ θ ∧ sθ θ ≤ s₁ ∧ metapopPotential r k D (p₀ θ) = c / 2 ∧
      p₀ θ ∈ openQuadrant ∧ ‖p₀ θ‖ < δ := by
    intro θ hθ
    obtain ⟨hs_mem, hs_eq⟩ := (has_s θ).choose_spec hθ
    have hs_ne : sθ θ ≠ 0 := fun h0 ↦ by
      dsimp only [sθ] at h0
      rw [h0, mul_zero, metapopPotential_apply] at hs_eq; norm_num at hs_eq; linarith
    have hs_pos : 0 < sθ θ := lt_of_le_of_ne hs_mem.1 hs_ne.symm
    have hnorm : ‖p₀ θ‖ = sθ θ := by
      change max |sθ θ| |θ * sθ θ| = sθ θ
      rw [abs_of_pos hs_pos, abs_of_pos (mul_pos hθ.1 hs_pos),
        max_eq_left (mul_le_of_le_one_left hs_pos.le hθ.2.le)]
    exact ⟨hs_pos, hs_mem.2, hs_eq, mem_openQuadrant_iff.mpr ⟨hs_pos, mul_pos hθ.1 hs_pos⟩,
      hnorm ▸ hs_mem.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))⟩
  have hbuild : ∀ θ : ℝ, ∃ γθ : ℝ → ℝ × ℝ, θ ∈ Ioo (0 : ℝ) 1 →
      (IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γθ ∧
        γθ 0 = p₀ θ ∧ ∀ t ≥ 0, γθ t ∈ openQuadrant) := fun θ ↦ by
    by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
    · obtain ⟨_, _, _, hp₀_open, hp₀_norm⟩ := hp₀_spec θ hθ
      obtain ⟨xfwd, hxfwd_open, _⟩ :=
        existsUnique_globalForwardODESol_openQuadrant hr hk hD0 hp₀_open
      have hxfwd_univ := hxfwd_open.mono_domain (subset_univ _)
      have hxfwd_tend : Tendsto xfwd atTop (𝓝 (coexistenceEq r k D)) := by
        have hgas := (isGloballyAsymptoticallyStableIn_coexistenceEq hr hk hD0).2.2 xfwd
        rw [hxfwd_univ.apply_zero] at hgas; exact hgas hxfwd_univ hp₀_open
      have hp₀_sub : ‖p₀ θ - (0, 0)‖ < δ := by
        simpa only [Prod.zero_eq_mk.symm, sub_zero] using hp₀_norm
      obtain ⟨xbwd, hxbwd_sol, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
        isOpen_univ hneg_lip (isCompact_closedBall (0 : ℝ × ℝ) 1) (subset_univ _)
        (by rw [Metric.mem_closedBall, dist_zero_right]
            exact (hp₀_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le)
        (fun T hT y hy t ht ↦ by
          have hy0 : y 0 = p₀ θ := hy.apply_zero
          have hlt := htrap₁ T hT y (hy0 ▸ hy)
            (hy0 ▸ hp₀_sub.trans_le ((min_le_right _ _).trans (min_le_left _ _))) t ht
          rw [Metric.mem_closedBall, dist_zero_right]
          simpa only [Prod.zero_eq_mk.symm, sub_zero] using hlt.le)
      have hxbwd_tend : Tendsto xbwd atTop (𝓝 originEq) := by
        have h := hattr_bwd xbwd (by rw [hxbwd_sol.apply_zero]; exact hxbwd_sol)
          (by rw [hxbwd_sol.apply_zero]; exact hp₀_sub.trans_le (min_le_left _ _))
        simpa [originEq_def] using h
      let γθ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then xfwd t else xbwd (-t)
      obtain ⟨hcomp, h0, hge, hle⟩ := glue_completeSol hxfwd_univ hxbwd_sol
      have hne_eq : originEq ≠ coexistenceEq r k D := fun heq ↦ by
        have hpos := coexistenceEq_fst_pos hr hk hD0
        rw [← heq, originEq_fst] at hpos; exact lt_irrefl 0 hpos
      refine ⟨γθ, fun _ ↦ ⟨isHeteroclinicConnection_iff.mpr ⟨hne_eq, hcomp,
        (hxbwd_tend.comp tendsto_neg_atBot_atTop).congr' (by
          filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht; exact (hle t ht).symm),
        hxfwd_tend.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hge t ht).symm)⟩,
        h0, fun t ht ↦ ?_⟩⟩
      change (fun s ↦ if 0 ≤ s then xfwd s else xbwd (-s)) t ∈ openQuadrant
      rw [hge t ht]; exact hxfwd_open.mem_domain ht
    · exact ⟨fun _ ↦ (0, 0), fun h ↦ False.elim (hθ h)⟩
  let γ : ℝ → ℝ → ℝ × ℝ := fun θ ↦ (hbuild θ).choose
  have hγ_spec : ∀ θ ∈ Ioo (0 : ℝ) 1,
      IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) (γ θ) ∧
      γ θ 0 = p₀ θ ∧ ∀ t ≥ 0, γ θ t ∈ openQuadrant := fun θ hθ ↦ (hbuild θ).choose_spec hθ
  refine ⟨γ, fun θ hθ ↦ ⟨(hγ_spec θ hθ).1, (hγ_spec θ hθ).2.2⟩, fun θ₁ hθ₁ θ₂ hθ₂ hne hsame ↦ ?_⟩
  rw [sameOrbit_iff] at hsame; obtain ⟨τ, hτ⟩ := hsame
  obtain ⟨hhet₂, h0₂, _⟩ := hγ_spec θ₂ hθ₂
  obtain ⟨_, h0₁, _⟩ := hγ_spec θ₁ hθ₁
  have hmono₂ := strictMono_metapopPotential_of_isCompleteSol
    (isHeteroclinicConnection_iff.mp hhet₂).2.1 (metapopField_ne_zero_of_het hhet₂ 0)
  have h0_eq : γ θ₁ 0 = γ θ₂ τ := by simpa using hτ 0
  have hτ0 : τ = 0 := hmono₂.injective (by
    rw [← h0_eq, h0₁, h0₂, (hp₀_spec θ₁ hθ₁).2.2.1, (hp₀_spec θ₂ hθ₂).2.2.1])
  have hp_eq : p₀ θ₁ = p₀ θ₂ := by rw [← h0₁, ← h0₂, h0_eq, hτ0]
  have hs_eq : sθ θ₁ = sθ θ₂ := congrArg Prod.fst hp_eq
  have hθs_eq : θ₁ * sθ θ₁ = θ₂ * sθ θ₂ := congrArg Prod.snd hp_eq
  rw [hs_eq] at hθs_eq
  exact hne (mul_right_cancel₀ (hp₀_spec θ₂ hθ₂).1.ne' hθs_eq)

/-- **Infinitely many heteroclinic trajectories** (`thm:gd` (3)): for `r, k > 0` and
`0 ≤ D < r / (1 + r)`, the set of heteroclinic connections from `originEq` to
`coexistenceEq r k D` is infinite. -/
theorem infinite_heteroclinic_of_lt_crit {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD0 : 0 ≤ D) (hD : D < r / (1 + r)) :
    {γ : ℝ → ℝ × ℝ |
      IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γ}.Infinite := by
  obtain ⟨γ, hmem, hpair⟩ := exists_continuum_heteroclinic_of_lt_crit hr hk hD0 hD
  have hinj : InjOn γ (Ioo (0 : ℝ) 1) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
    by_contra hne
    exact hpair θ₁ hθ₁ θ₂ hθ₂ hne (sameOrbit_iff.mpr ⟨0, fun t ↦ by rw [heq, add_zero]⟩)
  exact ((Set.Ioo_infinite zero_lt_one).image hinj).mono
    fun _ h ↦ by rcases h with ⟨θ, hθ, rfl⟩; exact (hmem θ hθ).1

/-- **Infinitely many distinct heteroclinic orbits** (`thm:gd` (3)): for `r, k > 0` and
`0 ≤ D < r / (1 + r)`, there are infinitely many distinct geometric orbits `range γ` of
heteroclinic connections from `originEq` to `coexistenceEq r k D`. -/
theorem infinite_heteroclinicOrbits_of_lt_crit {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD0 : 0 ≤ D) (hD : D < r / (1 + r)) :
    {O : Set (ℝ × ℝ) | ∃ γ,
      IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γ ∧
      O = range γ}.Infinite := by
  obtain ⟨γ, hmem, hpair⟩ := exists_continuum_heteroclinic_of_lt_crit hr hk hD0 hD
  have hinj : InjOn (fun θ ↦ range (γ θ)) (Ioo (0 : ℝ) 1) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
    by_contra hne
    have h0 : γ θ₁ 0 ∈ range (γ θ₂) := by
      dsimp only at heq; rw [← heq]; exact mem_range_self 0
    obtain ⟨τ, hτ⟩ := h0
    have hsame : SameOrbit (γ θ₂) (γ θ₁) := sameOrbit_iff.mpr ⟨-τ, fun t ↦ by
      have h := eq_of_isCompleteSol_eq_at
        (isHeteroclinicConnection_iff.mp (hmem θ₂ hθ₂).1).2.1
        (isHeteroclinicConnection_iff.mp (hmem θ₁ hθ₁).1).2.1 hτ (t - τ)
      rwa [sub_add_cancel, sub_eq_add_neg, add_zero] at h⟩
    exact hpair θ₂ hθ₂ θ₁ hθ₁ (Ne.symm hne) hsame
  exact ((Set.Ioo_infinite zero_lt_one).image hinj).mono
    fun _ h ↦ by rcases h with ⟨θ, hθ, rfl⟩; exact ⟨γ θ, (hmem θ hθ).1, rfl⟩

/-! ### 4. Unique Heteroclinic Connection for `r / (1 + r) < D` (`thm:gd` (4)) -/

private lemma exp_smul_apply_of_apply_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {v : E} {μ : ℝ} (hv : A v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • A) v = Real.exp (t * μ) • v := by
  have hpow : ∀ n : ℕ, ((t • A) ^ n) v = ((t * μ) ^ n) • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', show ((t • A) * (t • A) ^ n) v = (t • A) (((t • A) ^ n) v) from rfl,
        ih, map_smul, smul_apply, hv, smul_smul, smul_smul, pow_succ']
      ring_nf
  have hsum_real : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (t * μ) ^ n)) (Real.exp (t * μ)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ)
  have hsum_ev := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    (ContinuousLinearMap.apply ℝ E v) (ContinuousLinearMap.apply ℝ E v).continuous
  refine hsum_ev.unique ?_
  convert hsum_real.smul_const v using 1
  ext n; simp [hpow n, smul_smul]

private lemma eq_zero_of_exp_le_const_mul_exp {K : ℝ≥0} {a b vnorm : ℝ} (hab : b < a)
    (hv : 0 ≤ vnorm) (h : ∀ T : ℝ, 0 ≤ T → Real.exp (T * a) * vnorm ≤ (K : ℝ) * Real.exp (T * b)) :
    vnorm = 0 := by
  by_contra hne
  have hvpos : 0 < vnorm := lt_of_le_of_ne hv (Ne.symm hne)
  have hr : 0 < a - b := sub_pos.mpr hab
  let T : ℝ := max 1 (Real.log (((K : ℝ) + 1) / vnorm) / (a - b) + 1)
  have hmul := mul_le_mul_of_nonneg_right (h T (le_trans zero_le_one (le_max_left _ _)))
    (Real.exp_pos (-(T * b))).le
  have hleK : Real.exp (T * (a - b)) * vnorm ≤ (K : ℝ) := by
    have h1 : Real.exp (T * a) * vnorm * Real.exp (-(T * b)) = Real.exp (T * (a - b)) * vnorm := by
      rw [mul_assoc, mul_comm vnorm, ← mul_assoc, ← Real.exp_add, mul_sub, sub_eq_add_neg]
    have h2 : (K : ℝ) * Real.exp (T * b) * Real.exp (-(T * b)) = (K : ℝ) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hlog_lt : Real.log (((K : ℝ) + 1) / vnorm) < T * (a - b) := by
    have hm := mul_le_mul_of_nonneg_right
      (le_max_right 1 (Real.log (((K : ℝ) + 1) / vnorm) / (a - b) + 1)) hr.le
    rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hm; linarith
  have hK_mul : (K : ℝ) + 1 < Real.exp (T * (a - b)) * vnorm :=
    (div_lt_iff₀ hvpos).mp (by
      rw [← Real.exp_log (div_pos (by positivity) hvpos)]; exact Real.exp_lt_exp.mpr hlog_lt)
  linarith

private lemma originJacobian_mulVec_stableEigvec (r D : ℝ) (hD : D ≠ 0) :
    let v_p := originUnstableEigvec r D
    let v_m : ℝ × ℝ := (-1, v_p.1)
    ODE.prodMatrixCLM (originJacobian r D) v_m = originEigMinus r D • v_m := by
  intro v_p v_m
  have heig := originJacobian_mulVec_originUnstableEigvec r hD
  have h1 : (1 - D) * v_p.1 + D * 1 = originEigPlus r D * v_p.1 := by
    simpa [ODE.prodMatrixCLM_apply, v_p] using congrArg Prod.fst heig
  have h2 : D * v_p.1 + (r - D) * 1 = originEigPlus r D * 1 := by
    simpa [ODE.prodMatrixCLM_apply, v_p] using congrArg Prod.snd heig
  have hsum : originEigPlus r D + originEigMinus r D = 1 - 2 * D + r := by
    rw [originEigPlus_def, originEigMinus_def]; ring
  ext
  · simp only [ODE.prodMatrixCLM_apply, originJacobian_zero_zero, originJacobian_zero_one,
      Prod.smul_fst, smul_eq_mul, v_m]; linarith
  · simp only [ODE.prodMatrixCLM_apply, originJacobian_one_zero, originJacobian_one_one,
      Prod.smul_snd, smul_eq_mul, v_m]
    have hmul : originEigMinus r D * v_p.1 =
        ((1 - 2 * D + r) - originEigPlus r D) * v_p.1 := by
      have : originEigMinus r D = (1 - 2 * D + r) - originEigPlus r D := by linarith
      rw [this]
    linarith

private lemma origin_saddle_unstableGraph_data {r k D : ℝ} (hr : 0 < r) (hD : r / (1 + r) < D) :
    let v_p := originUnstableEigvec r D
    let c : (ℝ × ℝ) → ℝ := fun p ↦ (v_p.1 * p.1 + p.2) / (v_p.1 ^ 2 + 1)
    ∃ r_u > 0, ∃ g_u : (ℝ × ℝ) → (ℝ × ℝ), ∃ s₀ > 0, ∃ δ₀ > 0,
      g_u 0 = 0 ∧
      (∀ s, 0 < s → s ≤ s₀ → s • v_p + g_u (s • v_p) ∈ openQuadrant) ∧
      (∀ s, -s₀ ≤ s → s < 0 → s • v_p + g_u (s • v_p) ∈ closedThirdQuadrant) ∧
      (∀ p, ‖p‖ ≤ δ₀ → ‖p‖ ≤ r_u ∧ |c p| ≤ s₀ ∧
        ((∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ metapopField r k D w) (Iic 0) ∧
          y 0 = p ∧ MapsTo y (Iic 0) (closedBall 0 r_u)) → p = c p • v_p + g_u (c p • v_p))) ∧
      (∀ s, 0 < s → s ≤ s₀ →
        ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ metapopField r k D w) (Iic 0) ∧
          y 0 = s • v_p + g_u (s • v_p) ∧ MapsTo y (Iic 0) (closedBall 0 r_u) ∧
          Tendsto y atBot (𝓝 (0, 0))) := by
  have hDpos : 0 < D := lt_trans (div_pos hr (by linarith)) hD
  let v_p := originUnstableEigvec r D
  have hv_p_open := mem_openQuadrant_iff.mp (originUnstableEigvec_mem_openQuadrant r hDpos)
  have hv_p_ne : v_p ≠ 0 := fun h ↦ by
    have h2 : (v_p).2 = 0 := congrArg Prod.snd h; simp [v_p] at h2
  let v_m : ℝ × ℝ := (-1, v_p.1)
  let c : (ℝ × ℝ) → ℝ := fun p ↦ (v_p.1 * p.1 + p.2) / (v_p.1 ^ 2 + 1)
  let d : (ℝ × ℝ) → ℝ := fun p ↦ (-p.1 + v_p.1 * p.2) / (v_p.1 ^ 2 + 1)
  have hspan : ∀ p : ℝ × ℝ, p = c p • v_p + d p • v_m := fun p ↦ by
    have hden : v_p.1 ^ 2 + 1 ≠ 0 := by positivity
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      v_p, v_m, originUnstableEigvec_snd, c, d] <;> field_simp [hden] <;> ring
  obtain ⟨P, hP, hAP, _, _, ⟨K, α, _, hα, hs, hu⟩, _⟩ :=
    origin_saddle_localManifolds k hr hD (n := 1) le_rfl
  let A := ODE.prodMatrixCLM (originJacobian r D)
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hPv_p : P v_p = 0 := by
    have hAeig : A (P v_p) = originEigPlus r D • P v_p := by
      have hcomm := ContinuousLinearMap.ext_iff.mp hAP v_p
      change A (P v_p) = P (A v_p) at hcomm
      rw [hcomm, originJacobian_mulVec_originUnstableEigvec r hDpos.ne', map_smul]
    refine norm_eq_zero.mp (eq_zero_of_exp_le_const_mul_exp (K := K * ‖v_p‖₊)
      (a := originEigPlus r D) (b := -(α : ℝ))
      (by linarith [originEigPlus_pos hr D]) (norm_nonneg (P v_p)) fun T hT ↦ ?_)
    have hexp := hs T hT v_p
    rw [exp_smul_apply_of_apply_eq_smul A hAeig T, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), show -(α : ℝ) * T = T * -(α : ℝ) by ring] at hexp
    exact hexp.trans_eq (by rw [NNReal.coe_mul, coe_nnNorm]; ring)
  have hPv_m : P v_m = v_m := by
    have hAeig : A (v_m - P v_m) = originEigMinus r D • (v_m - P v_m) := by
      have hcomm := ContinuousLinearMap.ext_iff.mp hAP v_m
      change A (P v_m) = P (A v_m) at hcomm
      rw [map_sub, hcomm, originJacobian_mulVec_stableEigvec r D hDpos.ne', map_smul, smul_sub]
    have hdiff0 : ‖v_m - P v_m‖ = 0 := eq_zero_of_exp_le_const_mul_exp (K := K * ‖v_m‖₊)
      (a := -originEigMinus r D) (b := -(α : ℝ))
      (by linarith [(originEigMinus_neg_iff hr D).mpr hD]) (norm_nonneg _) fun T hT ↦ by
        have hexp := hu (-T) (by linarith) v_m
        rw [exp_smul_apply_of_apply_eq_smul A hAeig (-T), norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _),
          show -T * originEigMinus r D = T * (-originEigMinus r D) by ring,
          show (α : ℝ) * -T = T * -(α : ℝ) by ring] at hexp
        exact hexp.trans_eq (by rw [NNReal.coe_mul, coe_nnNorm]; ring)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hdiff0)).symm
  have hQ_eq : ∀ p : ℝ × ℝ, p - P p = c p • v_p := fun p ↦ by
    conv_lhs => rw [hspan p]
    rw [map_add, map_smul, map_smul, hPv_p, hPv_m, smul_zero, zero_add]; abel
  have hV : ContDiffAt ℝ 1 (metapopField r k D) (0, 0) :=
    ((contDiff_metapopField r k D).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
  obtain ⟨r_u, hr_u, ρ_u, hρ_u, g_u, _, _, hg_zero, hg_fderiv, _, hQg, _, hset_u, htend_u⟩ :=
    ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt A P hs hu hα hP hAP
      (n := 1) le_rfl hV (metapopField_zero r k D) (hasFDerivAt_metapopField_origin r k D)
  have hV_shift : (fun (_ : ℝ) w ↦ metapopField r k D ((0, 0) + w)) =
      fun _ w ↦ metapopField r k D w := by ext _ w <;> simp [← Prod.zero_eq_mk]
  rw [hV_shift] at hset_u htend_u
  let η : ℝ := min v_p.1 1 / (2 * (‖v_p‖ + 1))
  have hη : 0 < η := div_pos (lt_min hv_p_open.1 zero_lt_one) (by positivity)
  obtain ⟨δ_g, hδ_g, hball_g⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hg_fderiv.isLittleO) hη)
  have hg_bound : ∀ s : ℝ, |s| * ‖v_p‖ < δ_g → ‖g_u (s • v_p)‖ ≤ |s| * (min v_p.1 1 / 2) := by
    intro s hs
    have hle := hball_g (y := s • v_p)
      (by simpa [dist_zero_right, norm_smul, Real.norm_eq_abs] using hs)
    simp only [sub_zero, hg_zero, zero_apply, norm_smul, Real.norm_eq_abs] at hle
    have h1 : ‖v_p‖ / (‖v_p‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : 0 ≤ |s| * (min v_p.1 1 / 2) :=
      mul_nonneg (abs_nonneg s) (div_nonneg (le_min hv_p_open.1.le zero_le_one) (by norm_num))
    calc ‖g_u (s • v_p)‖ ≤ η * (|s| * ‖v_p‖) := hle
      _ = |s| * (min v_p.1 1 / 2) * (‖v_p‖ / (‖v_p‖ + 1)) := by dsimp [η]; field_simp
      _ ≤ |s| * (min v_p.1 1 / 2) := (mul_le_mul_of_nonneg_left h1 h2).trans_eq (mul_one _)
  have hv_norm_pos : 0 < ‖v_p‖ := norm_pos_iff.mpr hv_p_ne
  let s₀ : ℝ := min (δ_g / (2 * ‖v_p‖)) (ρ_u / ‖v_p‖)
  have hs₀ : 0 < s₀ := lt_min (div_pos hδ_g (by positivity)) (div_pos hρ_u hv_norm_pos)
  have hs₀_dg : ∀ s : ℝ, |s| ≤ s₀ → |s| * ‖v_p‖ < δ_g := fun s hs ↦ by
    have h1 := mul_le_mul_of_nonneg_right (hs.trans (min_le_left _ _)) (norm_nonneg v_p)
    rw [show δ_g / (2 * ‖v_p‖) * ‖v_p‖ = δ_g / 2 by field_simp [hv_norm_pos.ne']] at h1
    linarith
  have hs₀_rho : ∀ s : ℝ, |s| ≤ s₀ → ‖s • v_p‖ ≤ ρ_u := fun s hs ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hs.trans (min_le_right _ _)) (norm_nonneg _)).trans_eq
      (div_mul_cancel₀ _ hv_norm_pos.ne')
  let cbound : ℝ := (|v_p.1| + 1) / (v_p.1 ^ 2 + 1)
  let δ₀ : ℝ := min r_u (min (s₀ / (cbound + 1)) (ρ_u / ((cbound + 1) * ‖v_p‖)))
  have hδ₀ : 0 < δ₀ := lt_min hr_u (lt_min (div_pos hs₀ (by positivity))
    (div_pos hρ_u (by positivity)))
  have hc_le : ∀ p : ℝ × ℝ, |c p| ≤ cbound * ‖p‖ := fun p ↦ by
    have hp1 : |p.1| ≤ ‖p‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hp2 : |p.2| ≤ ‖p‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hnum : |v_p.1 * p.1 + p.2| ≤ (|v_p.1| + 1) * ‖p‖ := (abs_add_le _ _).trans (by
      rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hp1 (abs_nonneg v_p.1)])
    dsimp [c, cbound]
    rw [abs_div, abs_of_pos (by positivity : 0 < v_p.1 ^ 2 + 1), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hg_coord : ∀ s : ℝ, |s| ≤ s₀ →
      |(g_u (s • v_p)).1| ≤ |s| * (v_p.1 / 2) ∧ |(g_u (s • v_p)).2| ≤ |s| / 2 := fun s hs ↦ by
    have hg_bd := hg_bound s (hs₀_dg s hs)
    refine ⟨(le_trans (le_max_left _ _) hg_bd).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (abs_nonneg s)),
      (le_trans (le_max_right _ _) hg_bd).trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        (abs_nonneg s)).trans_eq (by ring))⟩
  refine ⟨r_u, hr_u, g_u, s₀, hs₀, δ₀, hδ₀, hg_zero,
    fun s hs0 hs_le ↦ ?_, fun s hs_le hs0 ↦ ?_, fun p hp ↦ ?_, fun s hs0 hs_le ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hg_coord s (by rwa [abs_of_pos hs0])
    rw [abs_of_pos hs0] at h1 h2
    rw [mem_openQuadrant_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, smul_eq_mul]
    exact ⟨by linarith [(abs_le.mp h1).1, mul_pos hs0 hv_p_open.1],
      by simp only [originUnstableEigvec_snd, mul_one]; linarith [(abs_le.mp h2).1]⟩
  · obtain ⟨h1, h2⟩ := hg_coord s (by rw [abs_of_neg hs0]; linarith)
    rw [abs_of_neg hs0] at h1 h2
    rw [mem_closedThirdQuadrant_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, smul_eq_mul]
    exact ⟨by linarith [(abs_le.mp h1).2, mul_neg_of_neg_of_pos hs0 hv_p_open.1],
      by simp only [originUnstableEigvec_snd, mul_one]; linarith [(abs_le.mp h2).2]⟩
  · have hcs₀ : |c p| ≤ s₀ := (hc_le p).trans ((by nlinarith [norm_nonneg p] :
        cbound * ‖p‖ ≤ (cbound + 1) * ‖p‖).trans ((mul_le_mul_of_nonneg_left
        (hp.trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))))
    have hqp_rho : ‖p - P p‖ ≤ ρ_u := by
      have h2 : cbound * ‖p‖ * ‖v_p‖ ≤ (cbound + 1) * ‖v_p‖ * ‖p‖ := by
        nlinarith [norm_nonneg p, hv_norm_pos]
      have h3 : (cbound + 1) * ‖v_p‖ * ‖p‖ ≤ ρ_u := (mul_le_mul_of_nonneg_left
        (hp.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
      rw [hQ_eq p, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hc_le p) (norm_nonneg _)).trans (h2.trans h3)
    refine ⟨hp.trans (min_le_left _ _), hcs₀, fun ⟨y, hy_int, hy0, hymaps⟩ ↦ ?_⟩
    have hp_lhs : p ∈ (fun z ↦ z + g_u z) ''
        (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ closedBall 0 ρ_u) :=
      hset_u ▸ ⟨⟨y, hy_int, hy0, hymaps⟩, hqp_rho⟩
    obtain ⟨z, ⟨⟨w, hw⟩, _⟩, hz_eq⟩ := hp_lhs
    have hidem := ContinuousLinearMap.ext_iff.mp hP.eq w
    have hQz : (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) p = z := by
      rw [← hz_eq, map_add, hQg z, add_zero, ← hw]
      simp only [sub_apply, ContinuousLinearMap.id_apply]
      rw [show P (w - P w) = P w - (P * P) w from map_sub P w (P w), hidem]; abel
    have hcz : z = c p • v_p := by rw [← hQz, sub_apply, ContinuousLinearMap.id_apply, hQ_eq p]
    exact hz_eq.symm.trans (by rw [hcz])
  · have hc_sv : c (s • v_p) = s := by
      have hden : v_p.1 ^ 2 + 1 ≠ 0 := by positivity
      dsimp [c, v_p]; simp [originUnstableEigvec_snd]; field_simp [hden]
    have hmem_rhs : s • v_p + g_u (s • v_p) ∈ (fun z ↦ z + g_u z) ''
        (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ closedBall 0 ρ_u) :=
      ⟨s • v_p, ⟨⟨s • v_p, by rw [sub_apply, ContinuousLinearMap.id_apply, hQ_eq, hc_sv]⟩, by
        rw [mem_closedBall, dist_zero_right]; exact hs₀_rho s (by rwa [abs_of_pos hs0])⟩, rfl⟩
    rw [← hset_u] at hmem_rhs
    obtain ⟨⟨y, hy_int, hy0, hymaps⟩, _⟩ := hmem_rhs
    exact ⟨y, hy_int, hy0, hymaps, htend_u y hy_int hymaps⟩

private lemma exists_unique_heteroclinic_of_crit_lt {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD : r / (1 + r) < D) :
    ∃ γ_p : ℝ → ℝ × ℝ,
      IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γ_p ∧
      (∀ t : ℝ, γ_p t ∈ openQuadrant) ∧
      ∀ γ : ℝ → ℝ × ℝ,
        IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γ →
        SameOrbit γ γ_p := by
  have hDpos : 0 < D := lt_trans (div_pos hr (by linarith)) hD
  let v_p := originUnstableEigvec r D
  let c : (ℝ × ℝ) → ℝ := fun p ↦ (v_p.1 * p.1 + p.2) / (v_p.1 ^ 2 + 1)
  have hc_cont : Continuous c := by dsimp [c]; fun_prop
  have hc_zero : c (0, 0) = 0 := by dsimp [c]; simp
  obtain ⟨r_u, _, g_u, s₀, hs₀, δ₀, hδ₀, hg_zero, hopen, hthird, hgraph, hex⟩ :=
    origin_saddle_unstableGraph_data (k := k) hr hD
  obtain ⟨y_bwd, hy_int, hy0, hymaps, hy_tend⟩ := hex (s₀ / 2) (half_pos hs₀) (half_le_self hs₀.le)
  have hy0_open : y_bwd 0 ∈ openQuadrant :=
    hy0 ▸ hopen (s₀ / 2) (half_pos hs₀) (half_le_self hs₀.le)
  have hev_ball : ∀ᶠ t in atBot, t ≤ 0 ∧ ‖y_bwd t‖ ≤ δ₀ := by
    filter_upwards [eventually_le_atBot (0 : ℝ),
      hy_tend.eventually (closedBall_mem_nhds (0 : ℝ × ℝ) hδ₀)] with t ht1 ht2
    exact ⟨ht1, by simpa [mem_closedBall, dist_zero_right] using ht2⟩
  obtain ⟨T_neg, hT_neg⟩ := hev_ball.exists_forall_of_atBot
  have hT_neg_le : T_neg ≤ 0 := (hT_neg T_neg le_rfl).1
  have hy_tail : ∀ t ≤ T_neg,
      0 < c (y_bwd t) ∧ c (y_bwd t) ≤ s₀ ∧
      y_bwd t = c (y_bwd t) • v_p + g_u (c (y_bwd t) • v_p) ∧
      y_bwd t ∈ openQuadrant := fun t ht ↦ by
    have ht0 : t ≤ 0 := ht.trans hT_neg_le
    obtain ⟨_, hcs₀, heq_fn⟩ := hgraph (y_bwd t) (hT_neg t ht).2
    have h_eq : y_bwd t = c (y_bwd t) • v_p + g_u (c (y_bwd t) • v_p) := by
      refine heq_fn ⟨fun s ↦ y_bwd (s + t), fun s hs ↦ ?_, by simp, fun s hs ↦
        hymaps (add_nonpos hs ht0)⟩
      have hmaps : MapsTo (fun u : ℝ ↦ u + t) (Iic 0) (Iic 0) := fun u hu ↦ add_nonpos hu ht0
      have hd := (hy_int (s + t) (hmaps hs)).scomp s
        ((hasDerivAt_id' s).add_const t).hasDerivWithinAt hmaps
      simpa only [Function.comp_def, one_smul] using hd
    have hsol1 : ODE.IsLocalForwardODESol (metapopField r k D) univ
        ((fun s ↦ y_bwd (t + s)) 0) (-t) (fun s ↦ y_bwd (t + s)) := by
      refine ⟨neg_nonneg.mpr ht0, by simp, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      have hmaps : MapsTo (fun u : ℝ ↦ t + u) (Icc 0 (-t)) (Iic 0) :=
        fun u hu ↦ show t + u ≤ 0 by linarith [hu.2]
      have hd := (hy_int (t + s) (hmaps hs)).scomp s
        ((hasDerivAt_id' s).const_add t).hasDerivWithinAt hmaps
      simpa only [Function.comp_def, one_smul] using hd
    have hc_ne : c (y_bwd t) ≠ 0 := fun h0 ↦ by
      have hy_t0 : y_bwd t = (0, 0) := by
        rw [h_eq, h0, zero_smul, zero_add, hg_zero, Prod.zero_eq_mk]
      have hsol2 : ODE.IsLocalForwardODESol (metapopField r k D) univ
          ((fun s ↦ y_bwd (t + s)) 0) (-t) (fun _ ↦ (0, 0)) :=
        ⟨neg_nonneg.mpr ht0, by simp [hy_t0], fun _ _ ↦ mem_univ _, fun _ _ ↦
          (hasDerivAt_const _ (0 : ℝ × ℝ)).hasDerivWithinAt.congr_deriv
            (by rw [metapopField_zero]; rfl)⟩
      have heq_0 := ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_metapopField r k D univ)
        hsol1 hsol2 ⟨neg_nonneg.mpr ht0, le_rfl⟩
      have hpos := (mem_openQuadrant_iff.mp hy0_open).1
      rw [show y_bwd 0 = (0, 0) from by simpa [add_neg_cancel] using heq_0] at hpos
      exact lt_irrefl 0 hpos
    have hc_pos : 0 < c (y_bwd t) := by
      by_contra hle; push Not at hle
      have hmem3 : y_bwd (t + 0) ∈ closedThirdQuadrant := by
        rw [add_zero]
        exact h_eq ▸ hthird (c (y_bwd t)) (by linarith [(abs_le.mp hcs₀).1])
          (lt_of_le_of_ne hle hc_ne)
      have hy0_3 : y_bwd 0 ∈ closedThirdQuadrant := by
        simpa [add_neg_cancel] using localForward_mem_closedThirdQuadrant
          (x := fun s ↦ y_bwd (t + s)) hDpos.le hsol1 hmem3 (-t) ⟨neg_nonneg.mpr ht0, le_rfl⟩
      linarith [(mem_openQuadrant_iff.mp hy0_open).1, (mem_closedThirdQuadrant_iff.mp hy0_3).1]
    exact ⟨hc_pos, (abs_le.mp hcs₀).2, h_eq, h_eq ▸ hopen (c (y_bwd t)) hc_pos (abs_le.mp hcs₀).2⟩
  let p₀ : ℝ × ℝ := y_bwd T_neg
  have hp₀_open : p₀ ∈ openQuadrant := (hy_tail T_neg le_rfl).2.2.2
  obtain ⟨x_fwd, hxfwd_open, _⟩ :=
    existsUnique_globalForwardODESol_openQuadrant hr hk hDpos.le hp₀_open
  have hxfwd_univ := hxfwd_open.mono_domain (subset_univ _)
  have hxfwd_tend : Tendsto x_fwd atTop (𝓝 (coexistenceEq r k D)) := by
    have hgas := (isGloballyAsymptoticallyStableIn_coexistenceEq hr hk hDpos.le).2.2 x_fwd
    rw [hxfwd_univ.apply_zero] at hgas; exact hgas hxfwd_univ hp₀_open
  let x_bwd : ℝ → ℝ × ℝ := fun t ↦ y_bwd (T_neg - t)
  have hxbwd_sol : ODE.IsGlobalForwardODESol (fun p ↦ -metapopField r k D p) univ p₀ x_bwd := by
    refine ⟨by simp [x_bwd, p₀], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ T_neg - s) (Ici 0) (Iic 0) :=
      fun s hs ↦ show T_neg - s ≤ 0 by linarith [show 0 ≤ s from hs, hT_neg_le]
    have hcomp := (hy_int (T_neg - t) (hmaps ht)).scomp t
      ((hasDerivAt_id' t).const_sub T_neg).hasDerivWithinAt hmaps
    simpa only [x_bwd, Function.comp_def, neg_one_smul] using hcomp
  have hxbwd_tend : Tendsto x_bwd atTop (𝓝 originEq) := by
    have htend_sub : Tendsto (fun t : ℝ ↦ T_neg - t) atTop atBot :=
      Filter.tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨T_neg - b, fun t ht ↦ by linarith⟩
    simpa [originEq_def, x_bwd, Function.comp_def] using hy_tend.comp htend_sub
  let γ_p : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then x_fwd t else x_bwd (-t)
  obtain ⟨hcomp_p, _, hge_p, hle_p⟩ := glue_completeSol hxfwd_univ hxbwd_sol
  have hne_eq : originEq ≠ coexistenceEq r k D := fun heq ↦ by
    have hpos := coexistenceEq_fst_pos hr hk hDpos.le
    rw [← heq, originEq_fst] at hpos; exact lt_irrefl 0 hpos
  have hp_bot : Tendsto γ_p atBot (𝓝 originEq) :=
    (hxbwd_tend.comp tendsto_neg_atBot_atTop).congr' (by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht; exact (hle_p t ht).symm)
  have hγp_het : IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γ_p :=
    isHeteroclinicConnection_iff.mpr ⟨hne_eq, hcomp_p, hp_bot, hxfwd_tend.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hge_p t ht).symm)⟩
  have hγp_open : ∀ t : ℝ, γ_p t ∈ openQuadrant := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · change (fun s ↦ if 0 ≤ s then x_fwd s else x_bwd (-s)) t ∈ openQuadrant
      rw [hge_p t ht]; exact hxfwd_open.mem_domain ht
    · change (fun s ↦ if 0 ≤ s then x_fwd s else x_bwd (-s)) t ∈ openQuadrant
      rw [hle_p t ht]; change y_bwd (T_neg - -t) ∈ openQuadrant; rw [sub_neg_eq_add]
      exact (hy_tail (T_neg + t) (by linarith)).2.2.2
  have hγp_tail : ∀ t ≤ 0, 0 < c (γ_p t) ∧
      γ_p t = c (γ_p t) • v_p + g_u (c (γ_p t) • v_p) := fun t ht ↦ by
    have hEq : γ_p t = y_bwd (T_neg + t) := by
      change (fun s ↦ if 0 ≤ s then x_fwd s else x_bwd (-s)) t = _
      rw [hle_p t ht]; change y_bwd (T_neg - -t) = _; rw [sub_neg_eq_add]
    rw [hEq]; have h := hy_tail (T_neg + t) (by linarith); exact ⟨h.1, h.2.2.1⟩
  refine ⟨γ_p, hγp_het, hγp_open, fun γ hγ ↦ ?_⟩
  have hγ' := isHeteroclinicConnection_iff.mp hγ
  have hev_γ : ∀ᶠ t in atBot, ‖γ t‖ ≤ δ₀ := by
    have hbot : Tendsto γ atBot (𝓝 (0, 0)) := by simpa [originEq_def] using hγ'.2.2.1
    filter_upwards [hbot.eventually (closedBall_mem_nhds (0 : ℝ × ℝ) hδ₀)] with t ht
    simpa [mem_closedBall, dist_zero_right] using ht
  obtain ⟨T₁, hT₁⟩ := hev_γ.exists_forall_of_atBot
  have hγ_tail : ∀ t ≤ T₁,
      0 < c (γ t) ∧ γ t = c (γ t) • v_p + g_u (c (γ t) • v_p) := fun t ht ↦ by
    obtain ⟨_, hcs₀, heq_fn⟩ := hgraph (γ t) (hT₁ t ht)
    have h_eq : γ t = c (γ t) • v_p + g_u (c (γ t) • v_p) := by
      refine heq_fn ⟨fun s ↦ γ (s + t), fun s _ ↦ ?_, by simp, fun s hs ↦ ?_⟩
      · have h := ((isCompleteSol_iff.mp hγ'.2.1) (s + t)).scomp s ((hasDerivAt_id' s).add_const t)
        simpa only [Function.comp_def, one_smul] using h.hasDerivWithinAt
      · rw [mem_closedBall, dist_zero_right]
        exact (hgraph (γ (s + t)) (hT₁ (s + t) (by linarith [show s ≤ 0 from hs]))).1
    have hc_ne : c (γ t) ≠ 0 := fun h0 ↦ metapopField_ne_zero_of_het hγ t (by
      rw [show γ t = (0, 0) by rw [h_eq, h0, zero_smul, zero_add, hg_zero, Prod.zero_eq_mk],
        metapopField_zero])
    have hc_pos : 0 < c (γ t) := by
      by_contra hle; push Not at hle
      have hmem3 : γ (t + 0) ∈ closedThirdQuadrant := by
        rw [add_zero]
        exact h_eq ▸ hthird (c (γ t)) (by linarith [(abs_le.mp hcs₀).1]) (lt_of_le_of_ne hle hc_ne)
      have hnonpos : ∀ s ≥ t, (γ s).1 ≤ 0 := fun s hs ↦ by
        have hsol : ODE.IsLocalForwardODESol (metapopField r k D) univ (γ (t + 0))
            (s - t) (fun u ↦ γ (t + u)) := by
          simpa only [add_zero] using isLocalForwardODESol_of_shift hγ'.2.1 t (sub_nonneg.mpr hs)
        have hmem := localForward_mem_closedThirdQuadrant (x := fun u ↦ γ (t + u)) hDpos.le hsol
          hmem3 (s - t) ⟨sub_nonneg.mpr hs, le_rfl⟩
        simpa [add_sub_cancel] using (mem_closedThirdQuadrant_iff.mp hmem).1
      have hlim1 : Tendsto (fun s ↦ (γ s).1) atTop (𝓝 (coexistenceEq r k D).1) :=
        continuous_fst.continuousAt.tendsto.comp hγ'.2.2.2
      linarith [coexistenceEq_fst_pos hr hk hDpos.le,
        le_of_tendsto hlim1 (eventually_ge_atTop t |>.mono fun s hs ↦ hnonpos s hs)]
    exact ⟨hc_pos, h_eq⟩
  have hcγ_bot : Tendsto (fun t ↦ c (γ t)) atBot (𝓝 0) := by
    have hbot : Tendsto γ atBot (𝓝 (0, 0)) := by simpa [originEq_def] using hγ'.2.2.1
    simpa [hc_zero, Function.comp_def] using (hc_cont.tendsto (0, 0)).comp hbot
  have hcγp_bot : Tendsto (fun t ↦ c (γ_p t)) atBot (𝓝 0) := by
    have hbot : Tendsto γ_p atBot (𝓝 (0, 0)) := by simpa [originEq_def] using hp_bot
    simpa [hc_zero, Function.comp_def] using (hc_cont.tendsto (0, 0)).comp hbot
  obtain ⟨t₁, ht₁_le, ht₁_lt⟩ := ((eventually_le_atBot T₁).and
    (hcγ_bot.eventually (Iio_mem_nhds (hγp_tail 0 le_rfl).1))).exists
  obtain ⟨t_lo, ht_lo_le, ht_lo_lt⟩ := ((eventually_le_atBot (0 : ℝ)).and
    (hcγp_bot.eventually (Iio_mem_nhds (hγ_tail t₁ ht₁_le).1))).exists
  have hcont_seg : ContinuousOn (fun t ↦ c (γ_p t)) (Icc t_lo 0) :=
    (hc_cont.comp (continuous_iff_continuousAt.mpr fun t ↦
      ((isCompleteSol_iff.mp hcomp_p) t).continuousAt)).continuousOn
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc ht_lo_le hcont_seg ⟨ht_lo_lt.le, ht₁_lt.le⟩
  have heq_pts : γ t₁ = γ_p t₂ := by
    rw [(hγ_tail t₁ ht₁_le).2, (hγp_tail t₂ ht₂_mem.2).2, show c (γ_p t₂) = c (γ t₁) from ht₂_eq]
  refine sameOrbit_iff.mpr ⟨t₂ - t₁, fun t ↦ ?_⟩
  have h := eq_of_isCompleteSol_eq_at hγ'.2.1 hcomp_p heq_pts (t - t₁)
  rwa [sub_add_cancel, show (t - t₁) + t₂ = t + (t₂ - t₁) by ring] at h

/-- **Existence of the heteroclinic connection for `r / (1 + r) < D`** (`thm:gd` (4)): when the
origin is a hyperbolic saddle, there exists a heteroclinic connection from `originEq` to
`coexistenceEq r k D` remaining strictly inside `openQuadrant` for all `t : ℝ`. -/
theorem exists_heteroclinic_of_crit_lt {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD : r / (1 + r) < D) :
    ∃ γ : ℝ → ℝ × ℝ,
      IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γ ∧
      ∀ t : ℝ, γ t ∈ openQuadrant := by
  obtain ⟨γ_p, hhet, hopen, _⟩ := exists_unique_heteroclinic_of_crit_lt hr hk hD
  exact ⟨γ_p, hhet, hopen⟩

/-- **Global uniqueness up to time shift of the heteroclinic connection for `r / (1 + r) < D`**
(`thm:gd` (4)): any two heteroclinic connections from `originEq` to `coexistenceEq r k D` in
`ℝ × ℝ` represent the same geometric orbit (`SameOrbit γ₁ γ₂`). -/
theorem sameOrbit_of_isHeteroclinicConnection_of_crit_lt {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD : r / (1 + r) < D) {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γ₁)
    (hγ₂ : IsHeteroclinicConnection (metapopField r k D) originEq (coexistenceEq r k D) γ₂) :
    SameOrbit γ₁ γ₂ := by
  obtain ⟨γ_p, _, _, huniq⟩ := exists_unique_heteroclinic_of_crit_lt hr hk hD
  obtain ⟨τ₁, hτ₁⟩ := sameOrbit_iff.mp (huniq γ₁ hγ₁)
  obtain ⟨τ₂, hτ₂⟩ := sameOrbit_iff.mp (huniq γ₂ hγ₂)
  exact sameOrbit_iff.mpr ⟨τ₁ - τ₂, fun t ↦ by rw [hτ₁ t, hτ₂ (t + (τ₁ - τ₂))]; ring_nf⟩

end Papers.arxiv_2308_01364
