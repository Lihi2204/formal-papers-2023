module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2305_08210.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Local Well-Posedness, Forward Invariance, and Positivity (`arXiv:2305.08210`)

Regularity estimates, maximal local solutions with finite-time blowup dichotomy, forward
invariance of `ODE.nonnegOrthant (Fin 3)`, and strict interior positivity for the autonomous and
nonautonomous HBV transmission ODE systems (`arXiv:2305.08210v1`,
`Main.tex`).

## Main declarations

- `Papers.arxiv_2305_08210.HBV.lipschitzOnWith_nonautField_boxCube`,
  `continuousOn_nonautField`, `continuous_nonautField`, `contDiff_autoField`,
  `locallyLipschitzOn_autoField`: uniform hypercube Lipschitz and $C^\infty$ smoothness estimates.
- `Papers.arxiv_2305_08210.HBV.isAutoSolOnIco_iff_isForwardODESolIco`,
  `isAutoSolOnIci_iff_isGlobalForwardODESol`: time-shift bridges to `ODE.IsForwardODESolIco` and
  `ODE.IsGlobalForwardODESol`.
- `Papers.arxiv_2305_08210.HBV.eqOn_Ico_of_isAutoSolOnIco`, `eqOn_Ici_of_isAutoSolOnIci`,
  `exists_maximal_autoSol`: local uniqueness and maximal existence / blowup dichotomy.
- `Papers.arxiv_2305_08210.HBV.nonautField_mem_nonnegOrthant_Icc`,
  `autoSol_mem_nonnegOrthant_Ico`, `autoSol_mem_nonnegOrthant_Ici`,
  `autoSol_pos_of_pos_init_Ico`, `autoSol_pos_of_pos_init`,
  `nonautSol_mem_nonnegOrthant_Ici`, `nonautSol_pos_of_pos_init_Ici`: orthant invariance and
  strict positivity from positive initial data (`\label{L_1}`, Section 4.3 Lemma 1(i)).

## Source correspondence

- `\label{local_L}`, `\label{blowup}`: `HBV.exists_maximal_autoSol`,
  `HBV.eqOn_Ico_of_isAutoSolOnIco`, `HBV.eqOn_Ici_of_isAutoSolOnIci`.
- `\label{L_1}`: `HBV.autoSol_mem_nonnegOrthant_Ico`, `HBV.autoSol_mem_nonnegOrthant_Ici`,
  `HBV.autoSol_pos_of_pos_init`.
- Section 4.3 Lemma 1(i): `HBV.nonautField_mem_nonnegOrthant_Icc`,
  `HBV.nonautSol_mem_nonnegOrthant_Ici`, `HBV.nonautSol_pos_of_pos_init_Ici`.

## Formalization Notes

See `README.md#formalization-notes` §1 regarding boundary trajectories `(x₀, 0, 0) ∈ ℝ₊³` in
`\label{L_1}` (`y(t) = z(t) = 0`), witnessed explicitly by
`HBV.counterexample_lemma1_boundary_zero` in `Papers/arxiv_2305_08210/GlobalWellPosedness.lean`.
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Metric Real Set
open scoped ContDiff NNReal Topology

namespace HBV

/-! ## 1. Lipschitz, Continuity, and Smoothness Estimates -/

/-- `HBV.nonautField P Λ t` is uniformly Lipschitz on `ODE.boxCube (Fin 3) (-R) R` for every
`t : ℝ` and arbitrary `Λ : ℝ → ℝ`. -/
theorem lipschitzOnWith_nonautField_boxCube (P : Params) (Λ : ℝ → ℝ) (R : ℝ) (t : ℝ) :
    LipschitzOnWith (boxLipConst P R) (nonautField P Λ t) (ODE.boxCube (Fin 3) (-R) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]; rw [mem_boxCube_iff_coords] at hu hv
  have hμ₁ := P.hμ₁.le; have hμ₂ := P.hμ₂.le; have hμ₃ := P.hμ₃.le
  have hq := P.hq.le; have hep := P.effProd_pos.le; have heb := P.effBeta_pos.le
  have hR : 0 ≤ max R 0 := le_max_right R 0
  have hu2 : |u 2| ≤ max R 0 :=
    abs_le.mpr ⟨by linarith [hu.2.2.1, le_max_left R 0], hu.2.2.2.trans (le_max_left R 0)⟩
  have hv0 : |v 0| ≤ max R 0 :=
    abs_le.mpr ⟨by linarith [hv.1.1, le_max_left R 0], hv.1.2.trans (le_max_left R 0)⟩
  have hd0 : |u 0 - v 0| ≤ ‖u - v‖ := by
    simpa only [PiLp.sub_apply] using abs_coord_le_norm (u - v) 0
  have hd1 : |u 1 - v 1| ≤ ‖u - v‖ := by
    simpa only [PiLp.sub_apply] using abs_coord_le_norm (u - v) 1
  have hd2 : |u 2 - v 2| ≤ ‖u - v‖ := by
    simpa only [PiLp.sub_apply] using abs_coord_le_norm (u - v) 2
  have hmul : |u 0 * u 2 - v 0 * v 2| ≤ 2 * max R 0 * ‖u - v‖ := calc
    |u 0 * u 2 - v 0 * v 2| = |(u 0 - v 0) * u 2 + v 0 * (u 2 - v 2)| := by ring_nf
    _ ≤ |u 0 - v 0| * |u 2| + |v 0| * |u 2 - v 2| := by
        simpa only [abs_mul] using abs_add_le ((u 0 - v 0) * u 2) (v 0 * (u 2 - v 2))
    _ ≤ ‖u - v‖ * max R 0 + max R 0 * ‖u - v‖ := by gcongr
    _ = 2 * max R 0 * ‖u - v‖ := by ring
  have hc0 : |(nonautField P Λ t u - nonautField P Λ t v) 0| ≤
      (P.μ₁ + P.q + 2 * P.effBeta * max R 0) * ‖u - v‖ := by
    rw [PiLp.sub_apply, nonautField_apply_zero, nonautField_apply_zero,
      show (Λ t - P.μ₁ * u 0 - P.effBeta * u 0 * u 2 + P.q * u 1) -
        (Λ t - P.μ₁ * v 0 - P.effBeta * v 0 * v 2 + P.q * v 1) =
        (-P.μ₁ * (u 0 - v 0) + P.q * (u 1 - v 1)) - P.effBeta * (u 0 * u 2 - v 0 * v 2) by ring]
    have h1 := abs_sub (-P.μ₁ * (u 0 - v 0) + P.q * (u 1 - v 1))
      (P.effBeta * (u 0 * u 2 - v 0 * v 2))
    have h2 := abs_add_le (-P.μ₁ * (u 0 - v 0)) (P.q * (u 1 - v 1))
    rw [abs_mul, abs_neg, abs_of_pos P.hμ₁, abs_mul, abs_of_pos P.hq] at h2
    rw [abs_mul, abs_of_pos P.effBeta_pos] at h1
    nlinarith
  have hc1 : |(nonautField P Λ t u - nonautField P Λ t v) 1| ≤
      (P.μ₂ + P.q + 2 * P.effBeta * max R 0) * ‖u - v‖ := by
    rw [PiLp.sub_apply, nonautField_apply_one, nonautField_apply_one,
      show (P.effBeta * u 0 * u 2 - P.μ₂ * u 1 - P.q * u 1) -
        (P.effBeta * v 0 * v 2 - P.μ₂ * v 1 - P.q * v 1) =
        P.effBeta * (u 0 * u 2 - v 0 * v 2) - (P.μ₂ * (u 1 - v 1) + P.q * (u 1 - v 1)) by ring]
    have h1 := abs_sub (P.effBeta * (u 0 * u 2 - v 0 * v 2))
      (P.μ₂ * (u 1 - v 1) + P.q * (u 1 - v 1))
    have h2 := abs_add_le (P.μ₂ * (u 1 - v 1)) (P.q * (u 1 - v 1))
    rw [abs_mul, abs_of_pos P.hμ₂, abs_mul, abs_of_pos P.hq] at h2
    rw [abs_mul, abs_of_pos P.effBeta_pos] at h1
    nlinarith
  have hc2 : |(nonautField P Λ t u - nonautField P Λ t v) 2| ≤
      (P.effProd + P.μ₃) * ‖u - v‖ := by
    rw [PiLp.sub_apply, nonautField_apply_two, nonautField_apply_two,
      show (P.effProd * u 1 - P.μ₃ * u 2) - (P.effProd * v 1 - P.μ₃ * v 2) =
        P.effProd * (u 1 - v 1) - P.μ₃ * (u 2 - v 2) by ring]
    have h1 := abs_sub (P.effProd * (u 1 - v 1)) (P.μ₃ * (u 2 - v 2))
    rw [abs_mul, abs_mul, abs_of_pos P.effProd_pos, abs_of_pos P.hμ₃] at h1
    nlinarith
  refine (norm_le_sum_abs _).trans ?_
  rw [boxLipConst_def]; linarith

/-- `HBV.nonautField` is jointly continuous on `I ×ˢ Set.univ` whenever `Λ` is continuous on
`I`. -/
theorem continuousOn_nonautField (P : Params) {Λ : ℝ → ℝ} {I : Set ℝ} (hΛ : ContinuousOn Λ I) :
    ContinuousOn (uncurry (nonautField P Λ)) (I ×ˢ univ) := by
  have hfun : uncurry (nonautField P Λ) = fun p : ℝ × State ↦
      (nonautField P Λ p.1 p.2 0) • mkState 1 0 0 +
        (nonautField P Λ p.1 p.2 1) • mkState 0 1 0 +
        (nonautField P Λ p.1 p.2 2) • mkState 0 0 1 :=
    funext fun p ↦ state_eq_basis_sum _
  rw [hfun]
  have h0 : ContinuousOn (fun p : ℝ × State ↦ Λ p.1) (I ×ˢ univ) :=
    hΛ.comp continuousOn_fst (fun _ hp ↦ hp.1)
  have hcoord (i : Fin 3) : ContinuousOn (fun p : ℝ × State ↦ p.2 i) (I ×ˢ univ) :=
    ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
  have hc0 : ContinuousOn (fun p : ℝ × State ↦ nonautField P Λ p.1 p.2 0) (I ×ˢ univ) := by
    simp only [nonautField_apply_zero]
    exact (((h0.sub (continuousOn_const.mul (hcoord 0))).sub
      ((continuousOn_const.mul (hcoord 0)).mul (hcoord 2))).add (continuousOn_const.mul (hcoord 1)))
  have hc1 : ContinuousOn (fun p : ℝ × State ↦ nonautField P Λ p.1 p.2 1) (I ×ˢ univ) := by
    simp only [nonautField_apply_one]
    exact (((continuousOn_const.mul (hcoord 0)).mul (hcoord 2)).sub
      (continuousOn_const.mul (hcoord 1))).sub (continuousOn_const.mul (hcoord 1))
  have hc2 : ContinuousOn (fun p : ℝ × State ↦ nonautField P Λ p.1 p.2 2) (I ×ˢ univ) := by
    simp only [nonautField_apply_two]
    exact (continuousOn_const.mul (hcoord 1)).sub (continuousOn_const.mul (hcoord 2))
  exact ((hc0.smul continuousOn_const).add (hc1.smul continuousOn_const)).add
    (hc2.smul continuousOn_const)

/-- `HBV.nonautField` is jointly continuous on `ℝ × State` whenever `Λ` is continuous. -/
theorem continuous_nonautField (P : Params) {Λ : ℝ → ℝ} (hΛ : Continuous Λ) :
    Continuous (uncurry (nonautField P Λ)) := by
  rw [← continuousOn_univ, ← univ_prod_univ]
  exact continuousOn_nonautField P hΛ.continuousOn

/-- The autonomous HBV vector field `HBV.autoField P` is $C^\infty$ smooth. -/
theorem contDiff_autoField (P : AutoParams) : ContDiff ℝ ⊤ (autoField P) := by
  have hcomp : autoField P = fun u : State ↦
      (autoField P u 0) • mkState 1 0 0 +
        (autoField P u 1) • mkState 0 1 0 +
        (autoField P u 2) • mkState 0 0 1 := funext fun u ↦ state_eq_basis_sum _
  rw [hcomp]
  have hcoord (i : Fin 3) : ContDiff ℝ ⊤ (fun u : State ↦ u i) :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj i : State →L[ℝ] ℝ)
  have hc0 : ContDiff ℝ ⊤ (fun u : State ↦ autoField P u 0) := by
    simp only [autoField_apply_zero]
    exact (((contDiff_const.sub (contDiff_const.mul (hcoord 0))).sub
      ((contDiff_const.mul (hcoord 0)).mul (hcoord 2))).add (contDiff_const.mul (hcoord 1)))
  have hc1 : ContDiff ℝ ⊤ (fun u : State ↦ autoField P u 1) := by
    simp only [autoField_apply_one]
    exact (((contDiff_const.mul (hcoord 0)).mul (hcoord 2)).sub
      (contDiff_const.mul (hcoord 1))).sub (contDiff_const.mul (hcoord 1))
  have hc2 : ContDiff ℝ ⊤ (fun u : State ↦ autoField P u 2) := by
    simp only [autoField_apply_two]
    exact (contDiff_const.mul (hcoord 1)).sub (contDiff_const.mul (hcoord 2))
  exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add
    (hc2.smul contDiff_const)

/-- `HBV.autoField P` is continuous on `HBV.State`. -/
theorem continuous_autoField (P : AutoParams) : Continuous (autoField P) :=
  (contDiff_autoField P).continuous

/-- Equivalence between `HBV.nonautField` with constant production `P.Λ` at any time `t` and
`HBV.autoField P`. -/
theorem nonautField_const_eq_autoField (P : AutoParams) (t : ℝ) (u : State) :
    nonautField P.toParams (fun _ ↦ P.Λ) t u = autoField P u := by
  rw [autoField_def, nonautField_def, nonautField_def]

/-- `HBV.autoField P` is locally Lipschitz on `HBV.State`. -/
theorem locallyLipschitz_autoField (P : AutoParams) : LocallyLipschitz (autoField P) := by
  intro u
  refine ⟨boxLipConst P.toParams (‖u‖ + 1), ball u 1, ball_mem_nhds u zero_lt_one, ?_⟩
  have hsub : ball u 1 ⊆ ODE.boxCube (Fin 3) (-(‖u‖ + 1)) (‖u‖ + 1) := fun v hv ↦ by
    rw [ODE.mem_boxCube_iff]
    intro i
    exact abs_le.mp <| (abs_coord_le_norm v i).trans
      ((norm_le_norm_sub_add v u).trans (by linarith [mem_ball_iff_norm.mp hv]))
  have hfun : autoField P = nonautField P.toParams (fun _ ↦ P.Λ) 0 :=
    funext fun v ↦ (nonautField_const_eq_autoField P 0 v).symm
  rw [hfun]
  exact (lipschitzOnWith_nonautField_boxCube P.toParams (fun _ ↦ P.Λ) (‖u‖ + 1) 0).mono hsub

/-- `HBV.autoField P` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_autoField (P : AutoParams) :
    LocallyLipschitzOn Set.univ (autoField P) :=
  (locallyLipschitz_autoField P).locallyLipschitzOn

/-! ## 2. Time-Shift Bridges, Uniqueness, and Maximal Local Existence -/

/-- Forward time-shift chain rule (`r ↦ u (r + s)`) for `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_shift_add {u : ℝ → State} {d : State} {I J : Set ℝ} {s t : ℝ}
    (hmaps : MapsTo (fun r : ℝ ↦ r + s) I J) (hd : HasDerivWithinAt u d J (t + s)) :
    HasDerivWithinAt (fun r ↦ u (r + s)) d I t := by
  simpa only [one_smul, Function.comp_def] using
    hd.scomp t ((hasDerivAt_id' t).add_const s).hasDerivWithinAt hmaps

/-- Backward time-shift chain rule (`r ↦ u (r - s)`) for `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_shift_sub {u : ℝ → State} {d : State} {I J : Set ℝ} {s t : ℝ}
    (hmaps : MapsTo (fun r : ℝ ↦ r - s) I J) (hd : HasDerivWithinAt u d J (t - s)) :
    HasDerivWithinAt (fun r ↦ u (r - s)) d I t := by
  simpa only [one_smul, Function.comp_def] using
    hd.scomp t ((hasDerivAt_id' t).sub_const s).hasDerivWithinAt hmaps

/-- Equivalence between `HBV.IsAutoSolOnIco P t₀ T u₀ u` and `ODE.IsForwardODESolIco` via the
time shift `t ↦ u (t + t₀)`. -/
theorem isAutoSolOnIco_iff_isForwardODESolIco {P : AutoParams} {t₀ T : ℝ} {u₀ : State}
    {u : ℝ → State} :
    IsAutoSolOnIco P t₀ T u₀ u ↔
      ODE.IsForwardODESolIco (autoField P) univ u₀ T (fun t ↦ u (t + t₀)) := by
  rw [isAutoSolOnIco_iff, ODE.isForwardODESolIco_iff]
  refine ⟨fun ⟨hT, h0, hd⟩ ↦ ⟨hT, by simpa using h0, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩,
    fun ⟨hT, h0, _, hd⟩ ↦ ⟨hT, by simpa using h0, fun t ht ↦ ?_⟩⟩
  · have hmaps : MapsTo (fun r : ℝ ↦ r + t₀) (Ico 0 T) (Ico t₀ (t₀ + T)) :=
      fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact hasDerivWithinAt_shift_add hmaps (hd (t + t₀) (hmaps ht))
  · have hmaps : MapsTo (fun r : ℝ ↦ r - t₀) (Ico t₀ (t₀ + T)) (Ico 0 T) :=
      fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa only [sub_add_cancel] using hasDerivWithinAt_shift_sub hmaps (hd (t - t₀) (hmaps ht))

/-- Equivalence between `HBV.IsAutoSolOnIci P t₀ u₀ u` and `ODE.IsGlobalForwardODESol` via the
time shift `t ↦ u (t + t₀)`. -/
theorem isAutoSolOnIci_iff_isGlobalForwardODESol {P : AutoParams} {t₀ : ℝ} {u₀ : State}
    {u : ℝ → State} :
    IsAutoSolOnIci P t₀ u₀ u ↔
      ODE.IsGlobalForwardODESol (autoField P) univ u₀ (fun t ↦ u (t + t₀)) := by
  rw [isAutoSolOnIci_iff, ODE.isGlobalForwardODESol_iff]
  refine ⟨fun ⟨h0, hd⟩ ↦ ⟨by simpa using h0, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩,
    fun ⟨h0, _, hd⟩ ↦ ⟨by simpa using h0, fun t ht ↦ ?_⟩⟩
  · have hmaps : MapsTo (fun r : ℝ ↦ r + t₀) (Ici 0) (Ici t₀) :=
      fun _ (hr : 0 ≤ _) ↦ le_add_of_nonneg_left hr
    exact hasDerivWithinAt_shift_add hmaps (hd (t + t₀) (hmaps ht))
  · have hmaps : MapsTo (fun r : ℝ ↦ r - t₀) (Ici t₀) (Ici 0) :=
      fun _ hr ↦ sub_nonneg.mpr hr
    simpa only [sub_add_cancel] using hasDerivWithinAt_shift_sub hmaps (hd (t - t₀) (hmaps ht))

private lemma isAutoSolOnIco_of_shift {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {x : ℝ → State}
    (hx : ODE.IsForwardODESolIco (autoField P) univ u₀ T x) :
    IsAutoSolOnIco P t₀ T u₀ (fun t ↦ x (t - t₀)) :=
  isAutoSolOnIco_iff_isForwardODESolIco.mpr (by simpa only [add_sub_cancel_right] using hx)

private lemma isAutoSolOnIci_of_shift {P : AutoParams} {t₀ : ℝ} {u₀ : State} {x : ℝ → State}
    (hx : ODE.IsGlobalForwardODESol (autoField P) univ u₀ x) :
    IsAutoSolOnIci P t₀ u₀ (fun t ↦ x (t - t₀)) :=
  isAutoSolOnIci_iff_isGlobalForwardODESol.mpr (by simpa only [add_sub_cancel_right] using hx)

/-- **Uniqueness on `[t₀, t₀ + T)`**: two autonomous HBV solutions with the same initial state
coincide on `[t₀, t₀ + T)`. -/
theorem eqOn_Ico_of_isAutoSolOnIco {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u v : ℝ → State}
    (hu : IsAutoSolOnIco P t₀ T u₀ u) (hv : IsAutoSolOnIco P t₀ T u₀ v) :
    EqOn u v (Ico t₀ (t₀ + T)) := by
  have heq := ODE.eqOn_Ico_of_locallyLipschitzOn (locallyLipschitzOn_autoField P)
    (isAutoSolOnIco_iff_isForwardODESolIco.mp hu) (isAutoSolOnIco_iff_isForwardODESolIco.mp hv)
  intro t ht
  simpa only [sub_add_cancel] using heq ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩

/-- **Global uniqueness on `[t₀, ∞)`**: two global autonomous HBV solutions with the same initial
state coincide on `[t₀, ∞)`. -/
theorem eqOn_Ici_of_isAutoSolOnIci {P : AutoParams} {t₀ : ℝ} {u₀ : State} {u v : ℝ → State}
    (hu : IsAutoSolOnIci P t₀ u₀ u) (hv : IsAutoSolOnIci P t₀ u₀ v) :
    EqOn u v (Ici t₀) := by
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_autoField P)
    (isAutoSolOnIci_iff_isGlobalForwardODESol.mp hu)
    (isAutoSolOnIci_iff_isGlobalForwardODESol.mp hv)
  intro t ht
  simpa only [sub_add_cancel] using heq (sub_nonneg.mpr ht)

/-- **Local existence, uniqueness, and finite-time blowup dichotomy** for the autonomous HBV
system: either there is a unique global forward solution on `[t₀, ∞)`, or there is a maximal
horizon `T_max > 0` carrying a unique solution on `[t₀, t₀ + T_max)` whose `L¹` norm blows up as
`t → (t₀ + T_max)⁻`. -/
theorem exists_maximal_autoSol (P : AutoParams) (t₀ : ℝ) (u₀ : State) :
    (∃ u : ℝ → State, IsAutoSolOnIci P t₀ u₀ u ∧
      ∀ v : ℝ → State, IsAutoSolOnIci P t₀ u₀ v → EqOn v u (Ici t₀)) ∨
    (∃ T_max > (0 : ℝ), ∃ u : ℝ → State,
      IsAutoSolOnIco P t₀ T_max u₀ u ∧
      (∀ v : ℝ → State, IsAutoSolOnIco P t₀ T_max u₀ v → EqOn v u (Ico t₀ (t₀ + T_max))) ∧
      Tendsto (fun t ↦ |u t 0| + |u t 1| + |u t 2|)
        (nhdsWithin (t₀ + T_max) (Iio (t₀ + T_max))) atTop) := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ (locallyLipschitzOn_autoField P)
    (mem_univ u₀) with ⟨x, hx, _⟩ | ⟨T_max, hT, x, _, hx, _, hexit⟩
  · left
    let u : ℝ → State := fun t ↦ x (t - t₀)
    have hu := isAutoSolOnIci_of_shift (t₀ := t₀) hx
    exact ⟨u, hu, fun v hv ↦ eqOn_Ici_of_isAutoSolOnIci hv hu⟩
  · right
    let u : ℝ → State := fun t ↦ x (t - t₀)
    have hu := isAutoSolOnIco_of_shift (t₀ := t₀) hx
    have hnorm := ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)
    have hshift : Tendsto (fun t : ℝ ↦ t - t₀)
        (nhdsWithin (t₀ + T_max) (Iio (t₀ + T_max))) (nhdsWithin T_max (Iio T_max)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t (ht : t < t₀ + T_max) ↦ by
        change t - t₀ < T_max; linarith⟩
      have hc : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 (t₀ + T_max)) (𝓝 ((t₀ + T_max) - t₀)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [add_sub_cancel_left] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    exact ⟨T_max, hT, u, hu, fun v hv ↦ eqOn_Ico_of_isAutoSolOnIco hv hu,
      tendsto_atTop_mono (fun t ↦ norm_le_sum_abs (u t)) (hnorm.comp hshift)⟩

/-! ## 3. Forward Invariance of `ODE.nonnegOrthant (Fin 3)` and Strict Positivity -/

private lemma nonaut_inward {P : Params} {Λ : ℝ → ℝ} {t : ℝ} (hΛ : 0 ≤ Λ t)
    {y : State} (hy : y ∈ ODE.nonnegOrthant (Fin 3)) {i : Fin 3} (hyi : y i = 0) :
    0 ≤ nonautField P Λ t y i := by
  rw [mem_nonnegOrthant_iff_coords] at hy
  fin_cases i
  · change 0 ≤ nonautField P Λ t y 0; change y 0 = 0 at hyi
    rw [nonautField_apply_zero, hyi]
    simp only [mul_zero, zero_mul, sub_zero]
    exact add_nonneg hΛ (mul_nonneg P.hq.le hy.2.1)
  · change 0 ≤ nonautField P Λ t y 1; change y 1 = 0 at hyi
    rw [nonautField_apply_one, hyi]
    simp only [mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg P.effBeta_pos.le hy.1) hy.2.2
  · change 0 ≤ nonautField P Λ t y 2; change y 2 = 0 at hyi
    rw [nonautField_apply_two, hyi]
    simp only [mul_zero, sub_zero]
    exact mul_nonneg P.effProd_pos.le hy.2.1

private lemma nonaut_clamp_lip (P : Params) (Λ : ℝ → ℝ) {R : ℝ} (hR_le : -R ≤ R) (t : ℝ)
    (y z : State) :
    ‖nonautField P Λ t (ODE.clampCube hR_le y) - nonautField P Λ t (ODE.clampCube hR_le z)‖ ≤
      (boxLipConst P R : ℝ) * ‖y - z‖ := by
  have h1 := (lipschitzOnWith_nonautField_boxCube P Λ R t).dist_le_mul
    (ODE.clampCube hR_le y) (ODE.clampCube_mem_boxCube hR_le y)
    (ODE.clampCube hR_le z) (ODE.clampCube_mem_boxCube hR_le z)
  have h2 := (ODE.lipschitzWith_one_clampCube (ι := Fin 3) hR_le).dist_le_mul y z
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1 h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (boxLipConst P R).2)

private lemma nonaut_clamp_inward {P : Params} {Λ : ℝ → ℝ} {R : ℝ} (hR_nn : 0 ≤ R)
    (hR_le : -R ≤ R) {t : ℝ} (hΛ : 0 ≤ Λ t) {y : State} (hy : y ∈ ODE.nonnegOrthant (Fin 3))
    {i : Fin 3} (hyi : y i = 0) :
    0 ≤ nonautField P Λ t (ODE.clampCube hR_le y) i := by
  let y' : State := ODE.clampCube hR_le y
  have hy'_nn : y' ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [ODE.mem_nonnegOrthant_iff]
    intro j
    rw [ODE.clampCube_apply]
    rcases le_total (y j) R with hjR | hRj
    · rw [Set.projIcc_of_mem hR_le ⟨by linarith [hy j], hjR⟩]; exact hy j
    · rw [Set.projIcc_of_right_le hR_le hRj]; exact hR_nn
  have hy'_i : y' i = 0 := by
    dsimp only [y']; rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hR_le ⟨by linarith, hR_nn⟩]
  exact nonaut_inward hΛ hy'_nn hy'_i

/-- **Forward invariance of `ODE.nonnegOrthant (Fin 3)` on `[a, b]`** for general
nonautonomous HBV solutions whenever `Λ t ≥ 0` on `(a, b)`. -/
theorem nonautField_mem_nonnegOrthant_Icc {P : Params} {Λ : ℝ → ℝ} {a b : ℝ} {u : ℝ → State}
    (hu_cont : ContinuousOn u (Icc a b)) (hua : u a ∈ ODE.nonnegOrthant (Fin 3))
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (nonautField P Λ t (u t)) t)
    (hΛ : ∀ t ∈ Ioo a b, 0 ≤ Λ t) :
    ∀ t ∈ Icc a b, u t ∈ ODE.nonnegOrthant (Fin 3) := by
  by_cases hab : a ≤ b
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
    let R : ℝ := max C 0
    have hR_nn : 0 ≤ R := le_max_right C 0
    have hR_le : -R ≤ R := by linarith
    have hu_box : ∀ t ∈ Icc a b, u t ∈ ODE.boxCube (Fin 3) (-R) R := fun t ht ↦ by
      rw [ODE.mem_boxCube_iff]
      exact fun i ↦
        abs_le.mp ((abs_coord_le_norm (u t) i).trans ((hC t ht).trans (le_max_left C 0)))
    let vClamp : ℝ → State → State := fun t y ↦ nonautField P Λ t (ODE.clampCube hR_le y)
    have hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (vClamp t (u t)) t := fun t ht ↦ by
      dsimp only [vClamp]
      rw [ODE.clampCube_eq_self hR_le (hu_box t (Ioo_subset_Icc_self ht))]
      exact hu_deriv t ht
    exact ODE.mem_nonnegOrthant_of_inward hu_cont hv_deriv hua
      (fun t _ ↦ nonaut_clamp_lip P Λ hR_le t)
      (fun t ht y hy _ hyi ↦ nonaut_clamp_inward hR_nn hR_le (hΛ t ht) hy hyi)
  · intro t ht; exfalso; exact hab (ht.1.trans ht.2)

private lemma nonaut_pos_zero_of_nonnegOrthant {P : Params} {Λ : ℝ → ℝ} {a t : ℝ} {u : ℝ → State}
    (hat : a < t) (hnn : ∀ s ∈ Icc a t, u s ∈ ODE.nonnegOrthant (Fin 3))
    (hd : HasDerivAt u (nonautField P Λ t (u t)) t) (hΛt : 0 < Λ t) :
    0 < u t 0 := by
  have h0 : 0 ≤ u t 0 := (mem_nonnegOrthant_iff_coords.mp (hnn t ⟨hat.le, le_rfl⟩)).1
  refine lt_of_le_of_ne h0 (fun hzero ↦ ?_)
  have hut0 : u t 0 = 0 := hzero.symm
  have hslope : Tendsto (slope (fun s ↦ u s 0) t) (𝓝[<] t) (𝓝 (nonautField P Λ t (u t) 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_coord hd 0)).mono_left
      (nhdsWithin_mono t (fun _ (hs : _ < t) ↦ hs.ne))
  have hle0 : nonautField P Λ t (u t) 0 ≤ 0 := by
    refine le_of_tendsto hslope (mem_of_superset (Ioo_mem_nhdsLT hat) fun s hs ↦ ?_)
    change slope (fun r ↦ u r 0) t s ≤ 0
    rw [slope_def_field, hut0, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (mem_nonnegOrthant_iff_coords.mp (hnn s ⟨hs.1.le, hs.2.le⟩)).1 (sub_nonpos.mpr hs.2.le)
  have hpos : 0 < nonautField P Λ t (u t) 0 := by
    rw [nonautField_apply_zero, hut0]; simp only [mul_zero, zero_mul, sub_zero]
    linarith [mul_nonneg P.hq.le (mem_nonnegOrthant_iff_coords.mp (hnn t ⟨hat.le, le_rfl⟩)).2.1]
  linarith

private lemma nonaut_pos_of_pos_init_on_Icc {P : Params} {Λ : ℝ → ℝ} {a b : ℝ} {u : ℝ → State}
    (hu_cont : ContinuousOn u (Icc a b)) (hu0 : 0 < u a 0 ∧ 0 < u a 1 ∧ 0 < u a 2)
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (nonautField P Λ t (u t)) t)
    (hΛ : ∀ t ∈ Ioo a b, 0 ≤ Λ t) :
    ∀ t ∈ Icc a b, 0 < u t 0 ∧ 0 < u t 1 ∧ 0 < u t 2 := by
  have hnn := nonautField_mem_nonnegOrthant_Icc hu_cont
    (mem_nonnegOrthant_iff_coords.mpr ⟨hu0.1.le, hu0.2.1.le, hu0.2.2.le⟩) hu_deriv hΛ
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsub_oo : Ioo a t ⊆ Ioo a b := fun _ hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ u s i) (Icc a t) :=
    ((EuclideanSpace.proj i).continuous.comp_continuousOn hu_cont).mono hsub
  have hx : 0 < u t 0 := by
    let q : ℝ → ℝ := fun s ↦ P.μ₁ + P.effBeta * u s 2
    have hq_cont : ContinuousOn q (Icc a t) :=
      continuousOn_const.add (continuousOn_const.mul (hc 2))
    have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 (hc 0)
      (hq_cont.mono Ioo_subset_Icc_self) (hq_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
      (fun s hs ↦ hasDerivAt_coord (hu_deriv s (hsub_oo hs)) 0) fun s hs ↦ by
        have hsnn := mem_nonnegOrthant_iff_coords.mp (hnn s (hsub (Ioo_subset_Icc_self hs)))
        have hΛs := hΛ s (hsub_oo hs)
        have hq1 : 0 ≤ P.q * u s 1 := mul_nonneg P.hq.le hsnn.2.1
        rw [nonautField_apply_zero]; dsimp only [q]; linarith
    exact lt_of_lt_of_le (mul_pos hu0.1 (Real.exp_pos _)) hlow
  have hy : 0 < u t 1 := by
    have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 (hc 1)
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ P.μ₂ + P.q) _) intervalIntegrable_const
      (fun s hs ↦ hasDerivAt_coord (hu_deriv s (hsub_oo hs)) 1) fun s hs ↦ by
        have hsnn := mem_nonnegOrthant_iff_coords.mp (hnn s (hsub (Ioo_subset_Icc_self hs)))
        have hprod : 0 ≤ P.effBeta * u s 0 * u s 2 :=
          mul_nonneg (mul_nonneg P.effBeta_pos.le hsnn.1) hsnn.2.2
        rw [nonautField_apply_one]; linarith
    exact lt_of_lt_of_le (mul_pos hu0.2.1 (Real.exp_pos _)) hlow
  have hz : 0 < u t 2 := by
    have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 (hc 2)
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ P.μ₃) _) intervalIntegrable_const
      (fun s hs ↦ hasDerivAt_coord (hu_deriv s (hsub_oo hs)) 2) fun s hs ↦ by
        have hsnn := mem_nonnegOrthant_iff_coords.mp (hnn s (hsub (Ioo_subset_Icc_self hs)))
        have hprod : 0 ≤ P.effProd * u s 1 := mul_nonneg P.effProd_pos.le hsnn.2.1
        rw [nonautField_apply_two]; linarith
    exact lt_of_lt_of_le (mul_pos hu0.2.2 (Real.exp_pos _)) hlow
  exact ⟨hx, hy, hz⟩

/-- **Positivity / nonnegativity on `[t₀, t₀ + T)`**: any autonomous HBV solution starting in
`ODE.nonnegOrthant (Fin 3)` remains in `ODE.nonnegOrthant (Fin 3)` on `[t₀, t₀ + T)`, and has
strictly positive uninfected population `0 < u t 0` for all `t ∈ (t₀, t₀ + T)`. -/
theorem autoSol_mem_nonnegOrthant_Ico {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u : ℝ → State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hu : IsAutoSolOnIco P t₀ T u₀ u) :
    ∀ t ∈ Ico t₀ (t₀ + T), u t ∈ ODE.nonnegOrthant (Fin 3) ∧ (t₀ < t → 0 < u t 0) := by
  intro t ht
  have hnn : ∀ s ∈ Icc t₀ t, u s ∈ ODE.nonnegOrthant (Fin 3) :=
    nonautField_mem_nonnegOrthant_Icc
      (hu.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩) (hu.init.symm ▸ hu₀)
      (fun s hs ↦ (hu.hasDerivAt ⟨hs.1, lt_trans hs.2 ht.2⟩).congr_deriv
        (nonautField_const_eq_autoField P s (u s)).symm)
      (fun _ _ ↦ P.hΛ.le)
  refine ⟨hnn t ⟨ht.1, le_rfl⟩, fun hlt ↦ ?_⟩
  have hd : HasDerivAt u (nonautField P.toParams (fun _ ↦ P.Λ) t (u t)) t :=
    (hu.hasDerivAt ⟨hlt, ht.2⟩).congr_deriv (nonautField_const_eq_autoField P t (u t)).symm
  exact nonaut_pos_zero_of_nonnegOrthant hlt hnn hd P.hΛ

/-- **Positivity / nonnegativity on `[t₀, ∞)`**: any global autonomous HBV solution starting in
`ODE.nonnegOrthant (Fin 3)` remains in `ODE.nonnegOrthant (Fin 3)` on `[t₀, ∞)`, and has
strictly positive uninfected population `0 < u t 0` for all `t > t₀`. -/
theorem autoSol_mem_nonnegOrthant_Ici {P : AutoParams} {t₀ : ℝ} {u₀ : State} {u : ℝ → State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hu : IsAutoSolOnIci P t₀ u₀ u) :
    ∀ t ∈ Ici t₀, u t ∈ ODE.nonnegOrthant (Fin 3) ∧ (t₀ < t → 0 < u t 0) :=
  fun t ht ↦
    autoSol_mem_nonnegOrthant_Ico hu₀
      (hu.restrict_Ico (T := t - t₀ + 1) (by linarith [Set.mem_Ici.mp ht]))
      t ⟨ht, by linarith [Set.mem_Ici.mp ht]⟩

/-- **Strict positivity on `[t₀, t₀ + T)` from strictly positive initial data** for autonomous HBV
solutions. -/
theorem autoSol_pos_of_pos_init_Ico {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u : ℝ → State}
    (hu₀ : 0 < u₀ 0 ∧ 0 < u₀ 1 ∧ 0 < u₀ 2) (hu : IsAutoSolOnIco P t₀ T u₀ u) :
    ∀ t ∈ Ico t₀ (t₀ + T), 0 < u t 0 ∧ 0 < u t 1 ∧ 0 < u t 2 := fun t ht ↦
  nonaut_pos_of_pos_init_on_Icc (hu.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
    (by simpa only [hu.init] using hu₀)
    (fun s hs ↦ (hu.hasDerivAt ⟨hs.1, lt_trans hs.2 ht.2⟩).congr_deriv
      (nonautField_const_eq_autoField P s (u s)).symm)
    (fun _ _ ↦ P.hΛ.le) t ⟨ht.1, le_rfl⟩

/-- **Strict positivity on `[t₀, ∞)` from strictly positive initial data** for global autonomous
HBV solutions. -/
theorem autoSol_pos_of_pos_init {P : AutoParams} {t₀ : ℝ} {u₀ : State} {u : ℝ → State}
    (hu₀ : 0 < u₀ 0 ∧ 0 < u₀ 1 ∧ 0 < u₀ 2) (hu : IsAutoSolOnIci P t₀ u₀ u) :
    ∀ t ∈ Ici t₀, 0 < u t 0 ∧ 0 < u t 1 ∧ 0 < u t 2 := fun t ht ↦
  autoSol_pos_of_pos_init_Ico hu₀
    (hu.restrict_Ico (T := t - t₀ + 1) (by linarith [Set.mem_Ici.mp ht]))
    t ⟨ht, by linarith [Set.mem_Ici.mp ht]⟩

/-- **Nonnegativity on `[t₀, ∞)` for nonautonomous HBV solutions** whenever `Λ t ≥ 0` on
`(t₀, ∞)`. -/
theorem nonautSol_mem_nonnegOrthant_Ici {P : Params} {Λ : ℝ → ℝ} {t₀ : ℝ} {u₀ : State}
    {u : ℝ → State} (hΛ : ∀ t ∈ Ioi t₀, 0 ≤ Λ t) (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hu : IsNonautSolOnIci P Λ t₀ u₀ u) :
    ∀ t ∈ Ici t₀, u t ∈ ODE.nonnegOrthant (Fin 3) := fun t ht ↦
  nonautField_mem_nonnegOrthant_Icc (hu.continuousOn.mono Icc_subset_Ici_self)
    (hu.init.symm ▸ hu₀) (fun _ hs ↦ hu.hasDerivAt hs.1) (fun s hs ↦ hΛ s hs.1) t ⟨ht, le_rfl⟩

/-- **Strict positivity on `[t₀, ∞)` for nonautonomous HBV solutions** from strictly positive
initial data whenever `Λ t ≥ 0` on `(t₀, ∞)`. -/
theorem nonautSol_pos_of_pos_init_Ici {P : Params} {Λ : ℝ → ℝ} {t₀ : ℝ} {u₀ : State}
    {u : ℝ → State} (hΛ : ∀ t ∈ Ioi t₀, 0 ≤ Λ t) (hu₀ : 0 < u₀ 0 ∧ 0 < u₀ 1 ∧ 0 < u₀ 2)
    (hu : IsNonautSolOnIci P Λ t₀ u₀ u) :
    ∀ t ∈ Ici t₀, 0 < u t 0 ∧ 0 < u t 1 ∧ 0 < u t 2 := fun t ht ↦
  nonaut_pos_of_pos_init_on_Icc (hu.continuousOn.mono Icc_subset_Ici_self)
    (by simpa only [hu.init] using hu₀) (fun _ hs ↦ hu.hasDerivAt hs.1)
    (fun s hs ↦ hΛ s hs.1) t ⟨ht, le_rfl⟩

end HBV

end Papers.arxiv_2305_08210

end
