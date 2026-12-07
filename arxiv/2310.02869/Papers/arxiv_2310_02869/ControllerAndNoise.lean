module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Ruikun Zhou, Haocheng
   Chang, Jun Liu, "Harmonic Control Lyapunov Barrier Functions for Constrained Optimal Control
   with Reach-Avoid Specifications", arXiv:2310.02869 (v2), https://arxiv.org/abs/2310.02869.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02869.HarmonicCLBF

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Harmonic CLBF Controller Synthesis, Noise Bounds, and Superharmonic Comparison

Section 3 (Theorem `thm:lambda`, safety condition `eq:sup_inf`, Section 3.1 saddle points,
Section 3.2 noise bounds `eq:noise_bounds`--`eq:z_upper_bound`, and Remark 1) of Amartya Mukherjee,
Ruikun Zhou, Haocheng Chang, and Jun Liu, *Harmonic Control Lyapunov Barrier Functions for
Constrained Optimal Control with Reach-Avoid Specifications* (`arXiv:2310.02869v2`).

## Main declarations

* `Papers.arxiv_2310_02869.supInfRateRatio`,
  `Papers.arxiv_2310_02869.exists_controller_of_supInfRateRatio_le_neg`,
  `Papers.arxiv_2310_02869.IsHarmonicCLBFWith.isCLBFWith_of_supInfRateRatio_le_neg`,
  `Papers.arxiv_2310_02869.IsHarmonicCLBFWith.isCLBFWith_of_forall_exists_rate`:
  exponential decay rate criterion (`thm:lambda`, `eq:lambda`) showing that a harmonic CLBF
  becomes a full CLBF on `(S, closure SGoal, SUnsafe)` whenever the minimax normalized Lie
  derivative is at most $-\lambda$.
* `Papers.arxiv_2310_02869.supInfInner`,
  `Papers.arxiv_2310_02869.exists_controller_nonpos_of_supInfInner_le_zero`,
  `Papers.arxiv_2310_02869.IsHarmonicCLBFWith.`
  `not_enter_unsafe_before_goal_of_supInfInner_le_zero`:
  sufficient safety criterion (`eq:sup_inf`) yielding an admissible controller whose
  trajectories cannot enter $\mathcal{S}_{\mathrm{unsafe}}$ before reaching
  $\overline{\mathcal{S}_{\mathrm{goal}}}$.
* `Papers.arxiv_2310_02869.not_isLocalMin_of_harmonicOnNhd`,
  `Papers.arxiv_2310_02869.not_isLocalMax_of_harmonicOnNhd`:
  Section 3.1 saddle-point principle that a non-constant harmonic function on a preconnected open
  set has neither local minima nor local maxima.
* `Papers.arxiv_2310_02869.firstOrder_step_lt_iff_adjoint_inner_lt`,
  `Papers.arxiv_2310_02869.adjoint_inner_lt_of_norm_mul_lt`,
  `Papers.arxiv_2310_02869.norm_noise_lt_of_controlAffine`,
  `Papers.arxiv_2310_02869.noise_bound_numerator_pos`,
  `Papers.arxiv_2310_02869.nextState_lt_of_firstOrder_lt_eventually`:
  Section 3.2 first-order noisy-input safety bounds (`eq:noise_bounds`, Cauchy--Schwarz bound,
  control-affine bound `eq:z_upper_bound`, positivity under the optimal controller, and small-step
  rigorous Taylor guarantee).
* `Papers.arxiv_2310_02869.no_strict_interior_min_of_laplacian_nonpos`,
  `Papers.arxiv_2310_02869.poissonMinusSixWitness`,
  `Papers.arxiv_2310_02869.poissonPlusSixWitness`:
  Remark 1 analysis contrasting $\Delta V = -6$ (no strict interior minimum, though strict
  interior maxima such as $1 - \frac{3}{\dim E}\|x\|^2$ exist) with $\Delta W = +6$ (strict
  interior minima such as $\frac{3}{\dim E}\|x\|^2$).

## Source correspondence

* `root.tex` Theorem 5 / `thm:lambda` (`eq:lambda`, lines 259--296): `supInfRateRatio`,
  `exists_controller_of_supInfRateRatio_le_neg`,
  `IsHarmonicCLBFWith.isCLBFWith_of_supInfRateRatio_le_neg`,
  `IsHarmonicCLBFWith.isCLBFWith_of_forall_exists_rate`.
* `root.tex` `eq:sup_inf` (lines 310--316): `supInfInner`,
  `exists_controller_nonpos_of_supInfInner_le_zero`,
  `IsHarmonicCLBFWith.not_enter_unsafe_before_goal_of_supInfInner_le_zero`.
* `root.tex` Section 3.1 (line 319): `not_isLocalMin_of_harmonicOnNhd`,
  `not_isLocalMax_of_harmonicOnNhd`.
* `root.tex` Section 3.2 (`eq:noise_bounds`--`eq:z_upper_bound`, lines 323--373):
  `firstOrder_step_lt_iff_adjoint_inner_lt`, `adjoint_inner_lt_of_norm_mul_lt`,
  `norm_noise_lt_of_controlAffine`, `noise_bound_numerator_pos`,
  `nextState_lt_of_firstOrder_lt_eventually`.
* `root.tex` Remark 1 (lines 374--376): `no_strict_interior_min_of_laplacian_nonpos`,
  `poissonMinusSixWitness`, `laplacian_poissonMinusSixWitness_eq`,
  `isMaxOn_poissonMinusSixWitness_zero`, `poissonPlusSixWitness`,
  `laplacian_poissonPlusSixWitness_eq`, `isMinOn_poissonPlusSixWitness_zero`.
-/

public section

namespace Papers.arxiv_2310_02869

open InnerProductSpace Metric Set Filter Topology
open scoped RealInnerProductSpace Gradient

section DecayRateCriterion

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Minimax normalized Lie derivative (`eq:lambda`):
$\sup_{x \in \mathcal{S}_{\mathrm{safe}}} \inf_{u \in U}
\frac{\langle \nabla V(x), f(x, u) \rangle}{V(x)}$. -/
@[expose] noncomputable def supInfRateRatio (S SGoal SUnsafe : Set E) (f : E → F → E)
    (U : Set F) (V : E → ℝ) : ℝ :=
  sSup ((fun x ↦ sInf ((fun u ↦ ⟪gradient V x, f x u⟫_ℝ / V x) '' U)) ''
    safeRegion S SGoal SUnsafe)

/-- Defining equality for `supInfRateRatio`. -/
theorem supInfRateRatio_def (S SGoal SUnsafe : Set E) (f : E → F → E)
    (U : Set F) (V : E → ℝ) :
    supInfRateRatio S SGoal SUnsafe f U V =
      sSup ((fun x ↦ sInf ((fun u ↦ ⟪gradient V x, f x u⟫_ℝ / V x) '' U)) ''
        safeRegion S SGoal SUnsafe) := rfl

/-- When `U` is compact and nonempty, `f s` is continuous on `U` for each `s ∈ safeRegion`,
the outer supremum in `eq:lambda` is bounded above, `0 < V` on `safeRegion`, and
`lam ≤ -supInfRateRatio S SGoal SUnsafe f U V`, there exists an admissible feedback controller
`π : E → F` achieving `⟪gradient V s, f s (π s)⟫_ℝ + lam * V s ≤ 0` on `safeRegion`. -/
theorem exists_controller_of_supInfRateRatio_le_neg [TopologicalSpace F]
    {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F} {V : E → ℝ} {lam : ℝ}
    (hUcomp : IsCompact U) (hUne : U.Nonempty)
    (hfcont : ∀ s ∈ safeRegion S SGoal SUnsafe, ContinuousOn (f s) U)
    (hbdd : BddAbove ((fun x ↦ sInf ((fun u ↦ ⟪gradient V x, f x u⟫_ℝ / V x) '' U)) ''
      safeRegion S SGoal SUnsafe))
    (hVpos : ∀ s ∈ safeRegion S SGoal SUnsafe, 0 < V s)
    (hlam : lam ≤ -supInfRateRatio S SGoal SUnsafe f U V) :
    ∃ π : E → F, (∀ s ∈ safeRegion S SGoal SUnsafe, π s ∈ U) ∧
      ∀ s ∈ safeRegion S SGoal SUnsafe, ⟪gradient V s, f s (π s)⟫_ℝ + lam * V s ≤ 0 := by
  classical
  have hex : ∀ s ∈ safeRegion S SGoal SUnsafe,
      ∃ u ∈ U, ⟪gradient V s, f s u⟫_ℝ + lam * V s ≤ 0 := by
    intro s hs
    have hcont_u : ContinuousOn (fun u ↦ ⟪gradient V s, f s u⟫_ℝ / V s) U :=
      (continuousOn_const.inner (hfcont s hs)).div_const (V s)
    obtain ⟨u₀, hu₀U, hu₀min⟩ := hUcomp.exists_isMinOn hUne hcont_u
    have hle_inf : ⟪gradient V s, f s u₀⟫_ℝ / V s ≤
        sInf ((fun u ↦ ⟪gradient V s, f s u⟫_ℝ / V s) '' U) := by
      refine le_csInf (hUne.image _) ?_
      rintro _ ⟨u, huU, rfl⟩
      exact hu₀min huU
    have hle_sup : sInf ((fun u ↦ ⟪gradient V s, f s u⟫_ℝ / V s) '' U) ≤
        supInfRateRatio S SGoal SUnsafe f U V :=
      le_csSup hbdd (mem_image_of_mem _ hs)
    have hratio : ⟪gradient V s, f s u₀⟫_ℝ / V s ≤ -lam := by
      linarith [hle_inf, hle_sup, hlam]
    have hmul : ⟪gradient V s, f s u₀⟫_ℝ ≤ -lam * V s :=
      (div_le_iff₀ (hVpos s hs)).mp hratio
    exact ⟨u₀, hu₀U, by linarith⟩
  refine ⟨fun s ↦ if hs : s ∈ safeRegion S SGoal SUnsafe
      then Classical.choose (hex s hs) else hUne.some, ?_, ?_⟩
  · intro s hs
    simp only [hs, dite_true]
    exact (Classical.choose_spec (hex s hs)).1
  · intro s hs
    simp only [hs, dite_true]
    exact (Classical.choose_spec (hex s hs)).2

end DecayRateCriterion

section HarmonicDecayRateCriterion

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pointwise rate criterion for a harmonic CLBF**: if `V` is a harmonic CLBF satisfying the
hypotheses of Theorem 4 and at every safe state `s` there is an input `u ∈ U` with
`⟪gradient V s, f s u⟫_ℝ + lam * V s ≤ 0` (`lam > 0`), then `V` is a CLBF on
`(S, closure SGoal, SUnsafe)` with parameters `(c, lam)`. -/
theorem IsHarmonicCLBFWith.isCLBFWith_of_forall_exists_rate
    [Nontrivial E] [Nonempty F]
    {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F} {V : E → ℝ} {c lam : ℝ}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (hfr : frontier S ⊆ SUnsafe)
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c)
    (hmeetGoal : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩
        closure SGoal).Nonempty)
    (hmeetUnsafe : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩ SUnsafe).Nonempty)
    (hlam_pos : 0 < lam)
    (hpoint : ∀ s ∈ safeRegion S SGoal SUnsafe,
      ∃ u ∈ U, ⟪gradient V s, f s u⟫_ℝ + lam * V s ≤ 0) :
    IsCLBFWith S (closure SGoal) SUnsafe f U V c lam := by
  classical
  have h14 := h.satisfies_clbf_properties_one_to_four hpart hfr hmeetGoal hmeetUnsafe
  refine
    { c_pos := h.c_pos
      lam_pos := hlam_pos
      eq_zero_goal := fun s hs ↦ h.eq_zero_closure_goal hs
      pos_sdiff_goal := h14.2.1
      ge_unsafe := h14.2.2.1
      lt_sdiff_unsafe := h14.2.2.2
      exists_controller := ?_ }
  have hsafe_eq : safeRegion S (closure SGoal) SUnsafe = safeRegion S SGoal SUnsafe := by
    simp [safeRegion_def]
  rw [hsafe_eq]
  refine ⟨fun s ↦ if hs : s ∈ safeRegion S SGoal SUnsafe
      then Classical.choose (hpoint s hs) else Classical.arbitrary F, ?_, ?_⟩
  · intro s hs
    simp only [hs, dite_true]
    exact (Classical.choose_spec (hpoint s hs)).1
  · intro s hs
    simp only [hs, dite_true]
    exact (Classical.choose_spec (hpoint s hs)).2

/-- **Theorem 5 (`thm:lambda`, `root.tex` lines 259--296)**: let `V` be a harmonic CLBF under a
reach-avoid partition with `frontier S ⊆ SUnsafe`, per-component boundary contact with both
`closure SGoal` and `SUnsafe`, compact nonempty control set `U`, vector field `f s` continuous on
`U`, and bounded outer supremum. If `0 < lam` satisfies
`lam ≤ -supInfRateRatio S SGoal SUnsafe f U V`, then `V` satisfies condition (5) and hence is a
CLBF on `(S, closure SGoal, SUnsafe)` with parameters `(c, lam)`. -/
theorem IsHarmonicCLBFWith.isCLBFWith_of_supInfRateRatio_le_neg
    [Nontrivial E] [TopologicalSpace F]
    {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F} {V : E → ℝ} {c lam : ℝ}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (hfr : frontier S ⊆ SUnsafe)
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c)
    (hmeetGoal : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩
        closure SGoal).Nonempty)
    (hmeetUnsafe : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩ SUnsafe).Nonempty)
    (hUcomp : IsCompact U) (hUne : U.Nonempty)
    (hfcont : ∀ s ∈ safeRegion S SGoal SUnsafe, ContinuousOn (f s) U)
    (hbdd : BddAbove ((fun x ↦ sInf ((fun u ↦ ⟪gradient V x, f x u⟫_ℝ / V x) '' U)) ''
      safeRegion S SGoal SUnsafe))
    (hlam_pos : 0 < lam)
    (hlam : lam ≤ -supInfRateRatio S SGoal SUnsafe f U V) :
    IsCLBFWith S (closure SGoal) SUnsafe f U V c lam := by
  have : Nonempty F := ⟨hUne.some⟩
  have h14 := h.satisfies_clbf_properties_one_to_four hpart hfr hmeetGoal hmeetUnsafe
  have hVpos : ∀ s ∈ safeRegion S SGoal SUnsafe, 0 < V s := fun s hs ↦
    h14.2.1 s ⟨hs.1, fun hcl ↦ (mem_safeRegion.mp hs).2.1 hcl⟩
  obtain ⟨π, hπU, hπdec⟩ :=
    exists_controller_of_supInfRateRatio_le_neg hUcomp hUne hfcont hbdd hVpos hlam
  exact h.isCLBFWith_of_forall_exists_rate hpart hfr hmeetGoal hmeetUnsafe hlam_pos
    fun s hs ↦ ⟨π s, hπU s hs, hπdec s hs⟩

end HarmonicDecayRateCriterion

section SafetyCondition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Minimax Lie derivative (`eq:sup_inf`):
$\sup_{x \in \mathcal{S}_{\mathrm{safe}}} \inf_{u \in U} \langle \nabla V(x), f(x, u) \rangle$. -/
@[expose] noncomputable def supInfInner (S SGoal SUnsafe : Set E) (f : E → F → E)
    (U : Set F) (V : E → ℝ) : ℝ :=
  sSup ((fun x ↦ sInf ((fun u ↦ ⟪gradient V x, f x u⟫_ℝ) '' U)) ''
    safeRegion S SGoal SUnsafe)

/-- Defining equality for `supInfInner`. -/
theorem supInfInner_def (S SGoal SUnsafe : Set E) (f : E → F → E)
    (U : Set F) (V : E → ℝ) :
    supInfInner S SGoal SUnsafe f U V =
      sSup ((fun x ↦ sInf ((fun u ↦ ⟪gradient V x, f x u⟫_ℝ) '' U)) ''
        safeRegion S SGoal SUnsafe) := rfl

/-- When `U` is compact and nonempty, `f s` is continuous on `U`, the outer supremum in
`eq:sup_inf` is bounded above, and `supInfInner S SGoal SUnsafe f U V ≤ 0`, there exists an
admissible feedback controller `π : E → F` with `⟪gradient V s, f s (π s)⟫_ℝ ≤ 0` on
`safeRegion`. -/
theorem exists_controller_nonpos_of_supInfInner_le_zero [TopologicalSpace F]
    {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F} {V : E → ℝ}
    (hUcomp : IsCompact U) (hUne : U.Nonempty)
    (hfcont : ∀ s ∈ safeRegion S SGoal SUnsafe, ContinuousOn (f s) U)
    (hbdd : BddAbove ((fun x ↦ sInf ((fun u ↦ ⟪gradient V x, f x u⟫_ℝ) '' U)) ''
      safeRegion S SGoal SUnsafe))
    (hsup : supInfInner S SGoal SUnsafe f U V ≤ 0) :
    ∃ π : E → F, (∀ s ∈ safeRegion S SGoal SUnsafe, π s ∈ U) ∧
      ∀ s ∈ safeRegion S SGoal SUnsafe, ⟪gradient V s, f s (π s)⟫_ℝ ≤ 0 := by
  classical
  have hex : ∀ s ∈ safeRegion S SGoal SUnsafe,
      ∃ u ∈ U, ⟪gradient V s, f s u⟫_ℝ ≤ 0 := by
    intro s hs
    have hcont_u : ContinuousOn (fun u ↦ ⟪gradient V s, f s u⟫_ℝ) U :=
      continuousOn_const.inner (hfcont s hs)
    obtain ⟨u₀, hu₀U, hu₀min⟩ := hUcomp.exists_isMinOn hUne hcont_u
    have hle_inf : ⟪gradient V s, f s u₀⟫_ℝ ≤
        sInf ((fun u ↦ ⟪gradient V s, f s u⟫_ℝ) '' U) := by
      refine le_csInf (hUne.image _) ?_
      rintro _ ⟨u, huU, rfl⟩
      exact hu₀min huU
    have hle_sup : sInf ((fun u ↦ ⟪gradient V s, f s u⟫_ℝ) '' U) ≤
        supInfInner S SGoal SUnsafe f U V :=
      le_csSup hbdd (mem_image_of_mem _ hs)
    exact ⟨u₀, hu₀U, hle_inf.trans (hle_sup.trans hsup)⟩
  refine ⟨fun s ↦ if hs : s ∈ safeRegion S SGoal SUnsafe
      then Classical.choose (hex s hs) else hUne.some, ?_, ?_⟩
  · intro s hs
    simp only [hs, dite_true]
    exact (Classical.choose_spec (hex s hs)).1
  · intro s hs
    simp only [hs, dite_true]
    exact (Classical.choose_spec (hex s hs)).2

end SafetyCondition

section HarmonicSafetyCondition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Sufficient safety guarantee under `eq:sup_inf` (`root.tex` lines 310--316)**: if `V` is a
harmonic CLBF satisfying the hypotheses of Theorem 4 and `supInfInner S SGoal SUnsafe f U V ≤ 0`,
there exists an admissible feedback controller `π` taking values in `U` on `safeRegion` such that
every closed-loop trajectory starting in `safeRegion` and remaining in `S` cannot enter
`SUnsafe` before reaching `closure SGoal` (and `V` is non-increasing along the trajectory). -/
theorem IsHarmonicCLBFWith.not_enter_unsafe_before_goal_of_supInfInner_le_zero
    [Nontrivial E] [TopologicalSpace F]
    {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F} {V : E → ℝ} {c : ℝ}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (hfr : frontier S ⊆ SUnsafe)
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c)
    (hmeetGoal : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩
        closure SGoal).Nonempty)
    (hmeetUnsafe : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩ SUnsafe).Nonempty)
    (hUcomp : IsCompact U) (hUne : U.Nonempty)
    (hfcont : ∀ s ∈ safeRegion S SGoal SUnsafe, ContinuousOn (f s) U)
    (hbdd : BddAbove ((fun x ↦ sInf ((fun u ↦ ⟪gradient V x, f x u⟫_ℝ) '' U)) ''
      safeRegion S SGoal SUnsafe))
    (hsup : supInfInner S SGoal SUnsafe f U V ≤ 0) :
    ∃ π : E → F, (∀ s ∈ safeRegion S SGoal SUnsafe, π s ∈ U) ∧
      ∀ {x : ℝ → E} {T : ℝ},
        x 0 ∈ safeRegion S SGoal SUnsafe →
        (∀ t ∈ Icc 0 T, x t ∈ S) →
        ContinuousOn x (Icc 0 T) →
        (∀ t ∈ Ico 0 T, x t ∈ safeRegion S SGoal SUnsafe →
          HasDerivWithinAt x (f (x t) (π (x t))) (Ici t) t) →
        ∀ {t₁ : ℝ}, t₁ ∈ Icc 0 T → (∀ t ∈ Icc 0 t₁, x t ∉ closure SGoal) →
          x t₁ ∈ safeRegion S SGoal SUnsafe ∧ V (x t₁) ≤ V (x 0) := by
  have h14 := h.satisfies_clbf_properties_one_to_four hpart hfr hmeetGoal hmeetUnsafe
  obtain ⟨π, hπU, hπdec⟩ :=
    exists_controller_nonpos_of_supInfInner_le_zero hUcomp hUne hfcont hbdd hsup
  refine ⟨π, hπU, fun {x T} hx0 hxS hxcont hode {t₁} ht₁ hnoGoal ↦ ?_⟩
  refine reachAvoid_not_enter_unsafe_before_goal
    hpart.isClosed_unsafe h.continuousOn_state h14.2.2.2 h14.2.2.1 ?_
    hx0 hxS hxcont hode ht₁ hnoGoal
  intro s hs
  have hsInt : s ∈ safeInterior S SGoal SUnsafe := by
    rwa [← IsReachAvoidPartition.safeRegion_eq_safeInterior hfr]
  exact ⟨(h.harmonicOnNhd_safeInterior s hsInt).1.differentiableAt (by decide), hπdec s hs⟩

end HarmonicSafetyCondition

section SaddlePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Section 3.1 saddle-point theorem (no local minima)**: a non-constant harmonic function on a
preconnected open set `Ω` cannot have a local minimum at any point `x₀ ∈ Ω`. -/
theorem not_isLocalMin_of_harmonicOnNhd {u : E → ℝ} {Ω : Set E} (_hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∃ c : ℝ, EqOn u (Function.const E c) Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) : ¬ IsLocalMin u x₀ := by
  intro hmin
  have hat := hu x₀ hx₀
  have hlap : ∀ᶠ y in 𝓝 x₀, Laplacian.laplacian u y ≤ 0 :=
    hat.2.mono fun y hy ↦ by simp [hy]
  have hev : u =ᶠ[𝓝 x₀] Function.const E (u x₀) :=
    TauCeti.eventually_eq_of_laplacian_nonpos_of_isLocalMin hat.1 hlap hmin
  have hconst : EqOn u (Function.const E (u x₀)) Ω :=
    hu.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hconn hx₀ hev
  exact hnc ⟨u x₀, hconst⟩

/-- **Section 3.1 saddle-point theorem (no local maxima)**: a non-constant harmonic function on a
preconnected open set `Ω` cannot have a local maximum at any point `x₀ ∈ Ω`. -/
theorem not_isLocalMax_of_harmonicOnNhd {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∃ c : ℝ, EqOn u (Function.const E c) Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) : ¬ IsLocalMax u x₀ := by
  intro hmax
  have hnc_neg : ¬ ∃ c : ℝ, EqOn (-u) (Function.const E c) Ω := by
    rintro ⟨c, hc⟩
    refine hnc ⟨-c, fun x hx ↦ ?_⟩
    have hcx := hc hx
    simp only [Pi.neg_apply, Function.const_apply] at hcx ⊢
    linarith
  exact not_isLocalMin_of_harmonicOnNhd hΩ hconn hu.neg hnc_neg hx₀ hmax.neg

end SaddlePoints

section NoiseBounds

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **First-order noisy-input safety equivalence (`eq:noise_bounds`)**: for `0 < dt`, the
first-order Taylor approximation `V x + ⟪gradient V x, f x u + Df_u z⟫_ℝ * dt < c` holds if and
only if `⟪Df_u.adjoint (gradient V x), z⟫_ℝ < (c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ`. -/
theorem firstOrder_step_lt_iff_adjoint_inner_lt (V : E → ℝ) (f : E → G → E)
    (Df_u : G →L[ℝ] E) (x : E) (u z : G) (c dt : ℝ) (hdt : 0 < dt) :
    V x + ⟪gradient V x, f x u + Df_u z⟫_ℝ * dt < c ↔
      ⟪Df_u.adjoint (gradient V x), z⟫_ℝ < (c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ := by
  rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left]
  constructor
  · intro h
    have h1 : (⟪gradient V x, f x u⟫_ℝ + ⟪Df_u.adjoint (gradient V x), z⟫_ℝ) * dt < c - V x := by
      linarith
    have h2 : ⟪gradient V x, f x u⟫_ℝ + ⟪Df_u.adjoint (gradient V x), z⟫_ℝ < (c - V x) / dt :=
      (lt_div_iff₀ hdt).mpr h1
    linarith
  · intro h
    have h1 : ⟪gradient V x, f x u⟫_ℝ + ⟪Df_u.adjoint (gradient V x), z⟫_ℝ < (c - V x) / dt := by
      linarith
    have h2 : (⟪gradient V x, f x u⟫_ℝ + ⟪Df_u.adjoint (gradient V x), z⟫_ℝ) * dt < c - V x :=
      (lt_div_iff₀ hdt).mp h1
    linarith

/-- **Cauchy--Schwarz sufficient bound (`root.tex` line 364)**: bounding the product of norms
`‖Df_u.adjoint (gradient V x)‖ * ‖z‖` strictly below `(c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ`
suffices for `eq:noise_bounds`. -/
theorem adjoint_inner_lt_of_norm_mul_lt (V : E → ℝ) (f : E → G → E)
    (Df_u : G →L[ℝ] E) (x : E) (u z : G) (c dt : ℝ)
    (h : ‖Df_u.adjoint (gradient V x)‖ * ‖z‖ <
      (c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ) :
    ⟪Df_u.adjoint (gradient V x), z⟫_ℝ < (c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ :=
  (real_inner_le_norm (Df_u.adjoint (gradient V x)) z).trans_lt h

/-- **Control-affine noise norm bound (`eq:z_upper_bound`)**: for a control-affine system
`f x u = f₁ x + f₂ x u` with `0 < dt` and `0 < ‖f₂ x‖ * ‖gradient V x‖`, the norm bound
`‖z‖ < ((c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ) / (‖f₂ x‖ * ‖gradient V x‖)` implies the
first-order safety inequality `V x + ⟪gradient V x, f x (u + z)⟫_ℝ * dt < c`. -/
theorem norm_noise_lt_of_controlAffine (V : E → ℝ) (f : E → G → E)
    (f₁ : E → E) (f₂ : E → G →L[ℝ] E) (hf : ∀ x u, f x u = f₁ x + f₂ x u)
    (x : E) (u z : G) (c dt : ℝ) (hdt : 0 < dt)
    (hpos : 0 < ‖f₂ x‖ * ‖gradient V x‖)
    (hz : ‖z‖ < ((c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ) /
      (‖f₂ x‖ * ‖gradient V x‖)) :
    V x + ⟪gradient V x, f x (u + z)⟫_ℝ * dt < c := by
  have hmul : (‖f₂ x‖ * ‖gradient V x‖) * ‖z‖ <
      (c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ := by
    have h1 := (lt_div_iff₀ hpos).mp hz
    linarith [mul_comm ‖z‖ (‖f₂ x‖ * ‖gradient V x‖)]
  have hadj_norm : ‖(f₂ x).adjoint (gradient V x)‖ ≤ ‖f₂ x‖ * ‖gradient V x‖ := by
    calc ‖(f₂ x).adjoint (gradient V x)‖
        ≤ ‖(f₂ x).adjoint‖ * ‖gradient V x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖f₂ x‖ * ‖gradient V x‖ := by rw [LinearIsometryEquiv.norm_map]
  have hprod : ‖(f₂ x).adjoint (gradient V x)‖ * ‖z‖ <
      (c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ :=
    (mul_le_mul_of_nonneg_right hadj_norm (norm_nonneg z)).trans_lt hmul
  have hadj := adjoint_inner_lt_of_norm_mul_lt V f (f₂ x) x u z c dt hprod
  have hstep := (firstOrder_step_lt_iff_adjoint_inner_lt V f (f₂ x) x u z c dt hdt).mpr hadj
  have haff : f x (u + z) = f x u + f₂ x z := by
    rw [hf x (u + z), hf x u, map_add, add_assoc]
  rwa [haff]

omit [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] in
/-- **Positivity of the noise bound numerator (`root.tex` line 372)**: whenever `V x < c`,
`0 < dt`, and the nominal control satisfies `⟪gradient V x, f x u⟫_ℝ ≤ 0`, the right-hand side
`(c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ` is strictly positive. -/
theorem noise_bound_numerator_pos (V : E → ℝ) (f : E → G → E) (x : E) (u : G)
    (c dt : ℝ) (hV : V x < c) (hdt : 0 < dt) (hdec : ⟪gradient V x, f x u⟫_ℝ ≤ 0) :
    0 < (c - V x) / dt - ⟪gradient V x, f x u⟫_ℝ := by
  have h1 : 0 < (c - V x) / dt := div_pos (sub_pos.mpr hV) hdt
  linarith

/-- **Rigorous small-step Taylor safety theorem**: if `V` is differentiable at `x` with `V x ≤ c`,
the first-order drift `v₁` satisfies `V x + ⟪gradient V x, v₁⟫_ℝ * dt₀ < c` for some `0 < dt₀`,
and `x_next : ℝ → E` satisfies `x_next 0 = x` and `HasDerivAt x_next v₁ 0`, then `V (x_next dt) < c`
holds for all sufficiently small `dt > 0`. -/
theorem nextState_lt_of_firstOrder_lt_eventually {V : E → ℝ} {x v₁ : E} {c dt₀ : ℝ}
    {x_next : ℝ → E}
    (hV : DifferentiableAt ℝ V x)
    (hVx : V x ≤ c)
    (hdt₀ : 0 < dt₀)
    (hfirst : V x + ⟪gradient V x, v₁⟫_ℝ * dt₀ < c)
    (hx0 : x_next 0 = x)
    (hx_deriv : HasDerivAt x_next v₁ 0) :
    ∀ᶠ dt in 𝓝[>] (0 : ℝ), V (x_next dt) < c := by
  have hderiv : HasFDerivAt V (toDual ℝ E (gradient V x)) (x_next 0) :=
    hx0.symm ▸ hV.hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ V (x_next t)) ⟪gradient V x, v₁⟫_ℝ 0 := by
    simpa [Function.comp_def, toDual_apply_apply] using hderiv.comp_hasDerivAt 0 hx_deriv
  rcases lt_or_eq_of_le hVx with hlt | rfl
  · have hcont : ∀ᶠ dt in 𝓝 (0 : ℝ), V (x_next dt) < c :=
      hcomp.continuousAt.eventually (by simpa [hx0] using gt_mem_nhds hlt)
    exact nhdsWithin_le_nhds hcont
  · have hneg_mul : ⟪gradient V x, v₁⟫_ℝ * dt₀ < 0 := by linarith
    have hneg : ⟪gradient V x, v₁⟫_ℝ < 0 := neg_of_mul_neg_left hneg_mul hdt₀.le
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (V (x_next t) - V (x_next 0)))
        (𝓝[≠] (0 : ℝ)) (𝓝 ⟪gradient V x, v₁⟫_ℝ) := by
      simpa using hcomp.tendsto_slope_zero
    have hslope_pos : Tendsto (fun t : ℝ ↦ t⁻¹ • (V (x_next t) - V (x_next 0)))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient V x, v₁⟫_ℝ) :=
      hslope.mono_left (nhdsWithin_mono (0 : ℝ) fun (_ : ℝ) (ht : 0 < _) ↦ ne_of_gt ht)
    have hev_neg : ∀ᶠ dt in 𝓝[>] (0 : ℝ), dt⁻¹ * (V (x_next dt) - V x) < 0 := by
      simpa [hx0, smul_eq_mul] using hslope_pos.eventually (gt_mem_nhds hneg)
    filter_upwards [hev_neg, self_mem_nhdsWithin] with dt hdt_neg (hdt_pos : 0 < dt)
    have hdiff_neg : V (x_next dt) - V x < 0 :=
      (mul_neg_iff.mp hdt_neg).resolve_right
        (fun ⟨h1, _⟩ ↦ not_lt_of_gt (inv_pos.mpr hdt_pos) h1) |>.2
    linarith

end NoiseBounds

section RemarkOnePoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma nonempty_frontier_of_isBounded_isOpen_aux [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, hΩ.frontier_eq] at hempty
  have hclosed : IsClosed Ω := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hxΩ
    have hmem : x ∈ closure Ω \ Ω := ⟨hx, hxΩ⟩
    rw [hempty] at hmem
    exact hmem
  have huniv : Ω = Set.univ := IsClopen.eq_univ ⟨hclosed, hΩ⟩ hne
  rw [huniv] at hb
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E)
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖v‖)
  have hmem : ((n : ℝ) • v) ∈ closedBall (0 : E) R := hR trivial
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_natCast] at hmem
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hcontra : R < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hvpos).mp hn
  linarith

private lemma ge_of_laplacian_nonpos_ge_frontier_open [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {V : E → ℝ} {m : ℝ} (hcont : ContinuousOn V (closure Ω))
    (hcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 V x)
    (hlap : ∀ ⦃x⦄, x ∈ Ω → Laplacian.laplacian V x ≤ 0)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier Ω → m ≤ V y) :
    ∀ ⦃x⦄, x ∈ closure Ω → m ≤ V x := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  set ε : ℝ := (m - V x) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  set K : Set E := closure Ω ∩ V ⁻¹' Set.Iic (m - ε)
  have hKclosed : IsClosed K := hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hK : IsCompact K := hb.isCompact_closure.of_isClosed_subset hKclosed inter_subset_left
  have hKΩ : K ⊆ Ω := fun y ⟨hyc, hym⟩ ↦ by
    by_contra hyΩ
    have hyfr : y ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hyc, hyΩ⟩
    have hmle := hbdry hyfr
    have hym' : V y ≤ m - ε := hym
    linarith
  have hKbound : ∀ ⦃y⦄, y ∈ K → m - ε ≤ V y :=
    TauCeti.ge_of_laplacian_nonpos_ge_frontier hK (hcont.mono inter_subset_left)
      (fun y hy ↦ hcd (hKΩ (interior_subset hy)))
      (fun y hy ↦ hlap (hKΩ (interior_subset hy)))
      (fun y hy ↦ by
        have hyK : y ∈ K := hKclosed.frontier_subset hy
        by_contra hlt'
        rw [not_le] at hlt'
        have hyΩ : y ∈ Ω := hKΩ hyK
        have hKnhds : K ∈ 𝓝 y := by
          filter_upwards [hΩ.mem_nhds hyΩ,
            ((hcd hyΩ).continuousAt).eventually (gt_mem_nhds hlt')] with z hzΩ hz
          exact ⟨subset_closure hzΩ, hz.le⟩
        exact hy.2 (mem_interior_iff_mem_nhds.mpr hKnhds))
  have hxK : x ∈ K := ⟨hx, by change V x ≤ m - ε; simp only [ε]; linarith⟩
  have hle := hKbound hxK
  simp only [ε] at hle
  linarith

/-- **Remark 1 weak minimum principle (`root.tex` lines 374--376)**: if `V` is continuous on
`closure Ω`, $C^2$ on a bounded open set `Ω`, and superharmonic (`Δ V ≤ 0`) on `Ω`, then `V`
cannot have a strict interior minimum: `sInf (V '' frontier Ω) ≤ V x` for every `x ∈ closure Ω`. -/
theorem no_strict_interior_min_of_laplacian_nonpos [Nontrivial E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {V : E → ℝ} (hcont : ContinuousOn V (closure Ω))
    (hcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 V x)
    (hlap : ∀ ⦃x⦄, x ∈ Ω → Laplacian.laplacian V x ≤ 0)
    {x : E} (hx : x ∈ closure Ω) :
    sInf (V '' frontier Ω) ≤ V x := by
  have hne : Ω.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  have hfrne : (frontier Ω).Nonempty := nonempty_frontier_of_isBounded_isOpen_aux hΩ hb hne
  have hfrcp : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd : BddBelow (V '' frontier Ω) :=
    (hfrcp.image_of_continuousOn (hcont.mono frontier_subset_closure)).bddBelow
  refine ge_of_laplacian_nonpos_ge_frontier_open hΩ hb hcont hcd hlap (fun y hy ↦ ?_) hx
  exact csInf_le hbdd (mem_image_of_mem V hy)

/-- Quadratic witness $V(x) = 1 - \frac{3}{\dim E}\|x\|^2$ for Remark 1: satisfies
$\Delta V = -6$ while attaining a strict global maximum at `0`. -/
@[expose] noncomputable def poissonMinusSixWitness (x : E) : ℝ :=
  1 - (3 / (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ 2

omit [FiniteDimensional ℝ E] in
/-- Defining equality for `poissonMinusSixWitness`. -/
theorem poissonMinusSixWitness_def (x : E) :
    poissonMinusSixWitness x = 1 - (3 / (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ 2 := rfl

omit [FiniteDimensional ℝ E] in
/-- Value of `poissonMinusSixWitness` at the origin. -/
@[simp]
theorem poissonMinusSixWitness_zero : poissonMinusSixWitness (0 : E) = 1 := by
  simp [poissonMinusSixWitness_def]

/-- The Laplacian of `poissonMinusSixWitness` is identically `-6` when `Nontrivial E`. -/
theorem laplacian_poissonMinusSixWitness_eq [Nontrivial E] (x : E) :
    Laplacian.laplacian (poissonMinusSixWitness (E := E)) x = -6 := by
  have hfun : (poissonMinusSixWitness (E := E)) =
      fun y : E ↦ (1 : ℝ) + (-(3 / (Module.finrank ℝ E : ℝ))) • ‖y‖ ^ 2 := by
    ext y
    simp [poissonMinusSixWitness_def, sub_eq_add_neg]
  have h0 : Laplacian.laplacian (fun _ : E ↦ (1 : ℝ)) x = 0 := by
    simp
  rw [hfun, TauCeti.laplacian_add_const_smul_norm_sq _ contDiffAt_const, h0]
  have hdim : (Module.finrank ℝ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
  field_simp [hdim]
  ring

/-- `poissonMinusSixWitness` attains a strict global maximum at the origin `0`. -/
theorem isMaxOn_poissonMinusSixWitness_zero [Nontrivial E] :
    IsMaxOn (poissonMinusSixWitness (E := E)) Set.univ 0 ∧
      ∀ x : E, x ≠ 0 → poissonMinusSixWitness x < poissonMinusSixWitness (0 : E) := by
  have hdim_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hc_pos : 0 < 3 / (Module.finrank ℝ E : ℝ) := div_pos (by norm_num) hdim_pos
  refine ⟨fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · change poissonMinusSixWitness x ≤ poissonMinusSixWitness (0 : E)
    rw [poissonMinusSixWitness_zero, poissonMinusSixWitness_def]
    have hnonneg : 0 ≤ (3 / (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    linarith
  · rw [poissonMinusSixWitness_zero, poissonMinusSixWitness_def]
    have hpos : 0 < (3 / (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ 2 :=
      mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    linarith

/-- Quadratic witness $W(x) = \frac{3}{\dim E}\|x\|^2$ for Remark 1: satisfies
$\Delta W = +6$ and attains a strict global minimum at `0`. -/
@[expose] noncomputable def poissonPlusSixWitness (x : E) : ℝ :=
  (3 / (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ 2

omit [FiniteDimensional ℝ E] in
/-- Defining equality for `poissonPlusSixWitness`. -/
theorem poissonPlusSixWitness_def (x : E) :
    poissonPlusSixWitness x = (3 / (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ 2 := rfl

omit [FiniteDimensional ℝ E] in
/-- Value of `poissonPlusSixWitness` at the origin. -/
@[simp]
theorem poissonPlusSixWitness_zero : poissonPlusSixWitness (0 : E) = 0 := by
  simp [poissonPlusSixWitness_def]

/-- The Laplacian of `poissonPlusSixWitness` is identically `6` when `Nontrivial E`. -/
theorem laplacian_poissonPlusSixWitness_eq [Nontrivial E] (x : E) :
    Laplacian.laplacian (poissonPlusSixWitness (E := E)) x = 6 := by
  have hfun : (poissonPlusSixWitness (E := E)) =
      fun y : E ↦ (0 : ℝ) + (3 / (Module.finrank ℝ E : ℝ)) • ‖y‖ ^ 2 := by
    ext y
    simp [poissonPlusSixWitness_def]
  have h0 : Laplacian.laplacian (fun _ : E ↦ (0 : ℝ)) x = 0 := by
    simp
  rw [hfun, TauCeti.laplacian_add_const_smul_norm_sq _ contDiffAt_const, h0]
  have hdim : (Module.finrank ℝ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
  field_simp [hdim]
  ring

/-- `poissonPlusSixWitness` attains a strict global minimum at the origin `0`. -/
theorem isMinOn_poissonPlusSixWitness_zero [Nontrivial E] :
    IsMinOn (poissonPlusSixWitness (E := E)) Set.univ 0 ∧
      ∀ x : E, x ≠ 0 → poissonPlusSixWitness (0 : E) < poissonPlusSixWitness x := by
  have hdim_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hc_pos : 0 < 3 / (Module.finrank ℝ E : ℝ) := div_pos (by norm_num) hdim_pos
  refine ⟨fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · change poissonPlusSixWitness (0 : E) ≤ poissonPlusSixWitness x
    rw [poissonPlusSixWitness_zero, poissonPlusSixWitness_def]
    exact mul_nonneg hc_pos.le (sq_nonneg _)
  · rw [poissonPlusSixWitness_zero, poissonPlusSixWitness_def]
    exact mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))

end RemarkOnePoisson

end Papers.arxiv_2310_02869

end
