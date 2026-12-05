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

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2307_05418.Defs

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Sequences
import Papers.arxiv_2307_05418.BangBang
import Papers.arxiv_2307_05418.WeakCompactness

/-!
# Solution Mappings and Hemicontinuity Characterization of Bang-Bang Controls

This module formalizes Sections 4.1–4.2 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`),
establishing nonemptiness and closedness of the localized solution mapping
$\mathcal S_{u^*,\gamma}$, sequential characterizations of lower and upper hemicontinuity at $0$,
and the equivalence between upper/lower hemicontinuity of $\mathcal S_{u^*,\gamma}$ (and
$\mathcal S_{\mathrm{gbl}}$) at $0$ and the bang-bang property for strict local/global minimizers.

## Main declarations

* `nonempty_localizedSolMap`, `isClosed_localizedSolMap`, `nonempty_and_isClosed_localizedSolMap`:
  Propositions `exisper` and `nonemptysm`, proving that $\mathcal S_{u^*,\gamma}(\xi)$ is
  nonempty and closed in $L^1(X)^m$ for $\gamma \ge 0$.
* `mem_localSolMap_zero_iff`, `mem_globalSolMap_zero_iff`, `localizedSolMap_zero_eq_singleton`,
  `globalSolMap_eq_localizedSolMap_of_diam`: characterizations of $\mathcal S_{\mathrm{loc}}(0)$,
  $\mathcal S_{\mathrm{gbl}}(0)$, $\mathcal S_{u^*,\gamma}(0) = \{u^*\}$, and global-vs-localized
  agreement on large balls.
* `lowerHemicontinuousAt_iff_seq`, `lowerHemicontinuousAt_zero_iff_seq`: sequential
  characterization of lower hemicontinuity.
* `upperHemicontinuousAt_and_isCompact_iff_seq`,
  `upperHemicontinuousAt_and_isCompact_zero_iff_seq`: Proposition `uhc`, sequential
  characterization of upper hemicontinuity with compact value.
* `isBangBang_of_lowerHemicontinuousAt_localizedSolMap`,
  `isBangBang_of_lowerHemicontinuousAt_localizedSolMap_of_lt_strictMinimalityRadius`: sharp
  repaired Proposition `imbang` (explicit $L^\infty$ multiplier proof requiring
  $u^* \in \mathcal S_{u^*,\gamma}(0)$, or $\gamma < \hat r_{u^*}$).
* `upperHemicontinuousAt_localizedSolMap_of_isBangBang`, `hemicontinuity_tfae_localizedSolMap`,
  `hemicontinuity_tfae_globalSolMap`,
  `isBangBang_of_unique_isLocalMinimizer_of_upperHemicontinuousAt_localSolMap`: Theorem `thmhemi`,
  Corollary `corgbl`, and the local-solution-map corollary.
* `imbang_counterexample`: counterexample refuting the literal un-repaired statement of
  Proposition `imbang` when $\gamma \ge \bar r_{u^*}$ and $u^* \notin \mathcal S_{u^*,\gamma}(0)$.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Sections 4.1–4.2):
  - Proposition `\label{exisper}` (L515–523): `nonempty_localizedSolMap`.
  - Proposition `\label{nonemptysm}` (L530–535): `isClosed_localizedSolMap`,
    `nonempty_and_isClosed_localizedSolMap`.
  - Sequential LHC characterization (L556–566): `lowerHemicontinuousAt_zero_iff_seq`.
  - Proposition `\label{imbang}` (L570–607): repaired in
    `isBangBang_of_lowerHemicontinuousAt_localizedSolMap` and
    `isBangBang_of_lowerHemicontinuousAt_localizedSolMap_of_lt_strictMinimalityRadius`;
    literal statement refuted in `imbang_counterexample`.
  - Proposition `\label{uhc}` (L614–625): `upperHemicontinuousAt_and_isCompact_zero_iff_seq`.
  - Bang-bang implies UHC (L637–652): `upperHemicontinuousAt_localizedSolMap_of_isBangBang`.
  - Theorem `\label{thmhemi}` (L658–673): `hemicontinuity_tfae_localizedSolMap`.
  - Corollary `\label{corgbl}` (L678–694): `hemicontinuity_tfae_globalSolMap`.
  - Unique local minimizer UHC corollary (L698–704):
    `isBangBang_of_unique_isLocalMinimizer_of_upperHemicontinuousAt_localSolMap`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_05418

section SolutionMappings

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

private lemma lt_of_ofReal_lt_strictMinimalityRadius {J : feasibleSet U μ → ℝ}
    {uStar : feasibleSet U μ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar) :
    ∃ δ : ℝ, γ < δ ∧
      ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u := by
  rw [strictMinimalityRadius_def, lt_sSup_iff] at hγ_lt
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hγ_lt
  rw [ENNReal.ofReal_eq_coe_nnreal hγ, ENNReal.coe_lt_coe] at hlt
  exact ⟨(δ : ℝ), NNReal.coe_lt_coe.mpr hlt, hδ⟩

/-- **Proposition `exisper`**: under `StandingAssumption`, for every $u^* \in \mathcal U$,
$\gamma \ge 0$, and $\xi \in L^\infty(X)^m$, the localized solution set
$\mathcal S_{u^*,\gamma}(\xi)$ is nonempty. -/
theorem nonempty_localizedSolMap {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ) (γ : ℝ) (hγ : 0 ≤ γ)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    (localizedSolMap J uStar γ ξ).Nonempty := by
  have := hSA.isFiniteMeasure
  let V : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :=
    feasibleSet U μ ∩ Metric.closedBall uStar.1 γ
  have hVne : V.Nonempty := ⟨uStar.1, uStar.2, Metric.mem_closedBall_self hγ⟩
  have hVseq : IsSeqCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' V) :=
    isSeqCompact_toWeakSpace_feasibleSet_inter_closedBall hSA.isCompact hSA.convex uStar.1 γ
  let J' : V → ℝ := fun u ↦ perturbedObj J ξ ⟨u.1, u.2.1⟩
  have hJ' : IsWeakSeqContinuousOn V J' := by
    rw [isWeakSeqContinuousOn_def]
    intro u u₀ hlim
    have hpert := isWeakSeqContinuousOn_perturbedObj hSA.weakSeqContinuous ξ
    rw [isWeakSeqContinuousOn_def] at hpert
    exact hpert (fun n ↦ ⟨(u n).1, (u n).2.1⟩) ⟨u₀.1, u₀.2.1⟩ hlim
  obtain ⟨u, hu⟩ := exists_minimizer_of_isSeqCompact_toWeakSpace hVne hVseq hJ'
  refine ⟨u.1, u.2.1, ?_, fun w hw ↦ ?_⟩
  · simpa [Metric.mem_closedBall, dist_eq_norm] using u.2.2
  · have hwV : w.1 ∈ V := ⟨w.2, by simpa [Metric.mem_closedBall, dist_eq_norm] using hw⟩
    exact hu ⟨w.1, hwV⟩

/-- **Proposition `nonemptysm` (closedness)**: under `StandingAssumption`, the localized solution
set $\mathcal S_{u^*,\gamma}(\xi)$ is closed in $L^1(X)^m$. -/
theorem isClosed_localizedSolMap {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ) (γ : ℝ) (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    IsClosed (localizedSolMap J uStar γ ξ) := by
  refine isSeqClosed_iff_isClosed.mp fun u u₀ hu hlim ↦ ?_
  have hu₀ : u₀ ∈ feasibleSet U μ :=
    hSA.isClosed_feasibleSet.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hu n).1)
  have hnorm_lim : Tendsto (fun n ↦ ‖u n - uStar.1‖) atTop (𝓝 ‖u₀ - uStar.1‖) :=
    ((continuous_id.sub continuous_const).norm.tendsto u₀).comp hlim
  have hball : ‖u₀ - uStar.1‖ ≤ γ :=
    le_of_tendsto hnorm_lim (Eventually.of_forall fun n ↦ (hu n).2.1)
  refine ⟨hu₀, hball, fun w hw ↦ ?_⟩
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) u₀)) :=
    ((map_continuous (toWeakSpaceCLM ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ))).tendsto u₀).comp hlim
  have hpert := isWeakSeqContinuousOn_perturbedObj hSA.weakSeqContinuous ξ
  rw [isWeakSeqContinuousOn_def] at hpert
  have hobj_lim : Tendsto (fun n ↦ perturbedObj J ξ ⟨u n, (hu n).1⟩) atTop
      (𝓝 (perturbedObj J ξ ⟨u₀, hu₀⟩)) :=
    hpert (fun n ↦ ⟨u n, (hu n).1⟩) ⟨u₀, hu₀⟩ hweak
  exact le_of_tendsto hobj_lim (Eventually.of_forall fun n ↦ (hu n).2.2 w hw)

/-- **Proposition `nonemptysm`**: under `StandingAssumption`, for $\gamma \ge 0$, the localized
solution mapping $\mathcal S_{u^*,\gamma}$ takes nonempty closed values in $L^1(X)^m$. -/
theorem nonempty_and_isClosed_localizedSolMap {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ) (γ : ℝ) (hγ : 0 ≤ γ)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    (localizedSolMap J uStar γ ξ).Nonempty ∧ IsClosed (localizedSolMap J uStar γ ξ) :=
  ⟨nonempty_localizedSolMap hSA uStar γ hγ ξ, isClosed_localizedSolMap hSA uStar γ ξ⟩

/-- Characterization of `localSolMap J 0` as the set of local minimizers of $\mathcal J$. -/
theorem mem_localSolMap_zero_iff {J : feasibleSet U μ → ℝ}
    {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    u ∈ localSolMap J 0 ↔ ∃ hu : u ∈ feasibleSet U μ, IsLocalMinimizer J ⟨u, hu⟩ := by
  simp only [mem_localSolMap_iff, mem_localizedSolMap_iff, isLocalMinimizer_iff]
  constructor
  · rintro ⟨hu, γ, hγ, hu', -, hopt⟩
    refine ⟨hu, γ, hγ, fun w hw ↦ ?_⟩
    simpa [perturbedObj_apply, dualityPairing_zero_left] using hopt w hw
  · rintro ⟨hu, δ, hδ, hopt⟩
    refine ⟨hu, δ, hδ, hu, by simp [hδ.le], fun w hw ↦ ?_⟩
    simpa [perturbedObj_apply, dualityPairing_zero_left] using hopt w hw

/-- Characterization of `globalSolMap J 0` as the set of global minimizers of $\mathcal J$. -/
theorem mem_globalSolMap_zero_iff {J : feasibleSet U μ → ℝ}
    {u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    u ∈ globalSolMap J 0 ↔ ∃ hu : u ∈ feasibleSet U μ, IsGlobalMinimizer J ⟨u, hu⟩ := by
  simp only [mem_globalSolMap_iff_forall, isGlobalMinimizer_iff, perturbedObj_apply,
    dualityPairing_zero_left, sub_zero]

/-- Whenever $0 < \gamma$ and $\gamma < \hat r_{u^*}$, the unperturbed localized solution set
$\mathcal S_{u^*,\gamma}(0)$ is the singleton $\{u^*\}$. -/
theorem localizedSolMap_zero_eq_singleton {J : feasibleSet U μ → ℝ} (uStar : feasibleSet U μ)
    {γ : ℝ} (hγ : 0 < γ) (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar) :
    localizedSolMap J uStar γ 0 = {uStar.1} := by
  obtain ⟨δ, hγδ, hδ⟩ := lt_of_ofReal_lt_strictMinimalityRadius hγ.le hγ_lt
  ext u
  simp only [mem_localizedSolMap_iff, mem_singleton_iff, perturbedObj_apply,
    dualityPairing_zero_left, sub_zero]
  constructor
  · rintro ⟨hu, hball, hopt⟩
    by_contra hne
    have hne' : (⟨u, hu⟩ : feasibleSet U μ) ≠ uStar := fun h ↦ hne (congrArg Subtype.val h)
    have hlt : J uStar < J ⟨u, hu⟩ := hδ ⟨u, hu⟩ hne' (hball.trans hγδ.le)
    have hle : J ⟨u, hu⟩ ≤ J uStar := hopt uStar (by simp [hγ.le])
    linarith
  · rintro rfl
    refine ⟨uStar.2, by simp [hγ.le], fun w hw ↦ ?_⟩
    rcases eq_or_ne w uStar with rfl | hne
    · exact le_rfl
    · exact (hδ w hne (hw.trans hγδ.le)).le

/-- If the closed ball of radius $\gamma$ centered at $u^*$ contains all of $\mathcal U$, then
$\mathcal S_{\mathrm{gbl}}(\xi) = \mathcal S_{u^*,\gamma}(\xi)$ for all $\xi \in L^\infty(X)^m$.
-/
theorem globalSolMap_eq_localizedSolMap_of_diam {J : feasibleSet U μ → ℝ}
    (uStar : feasibleSet U μ) (γ : ℝ) (hdiam : ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ γ)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    globalSolMap J ξ = localizedSolMap J uStar γ ξ := by
  ext u
  rw [mem_globalSolMap_iff_forall, mem_localizedSolMap_iff]
  constructor
  · rintro ⟨hu, hglob⟩
    exact ⟨hu, hdiam ⟨u, hu⟩, fun w _ ↦ hglob w⟩
  · rintro ⟨hu, -, hloc⟩
    exact ⟨hu, fun w ↦ hloc w (hdiam w)⟩

end SolutionMappings

section SequentialHemicontinuity

private lemma exists_strictMono_selection_atTop {P : ℕ → ℕ → Prop}
    (hP : ∀ k : ℕ, ∀ᶠ n in atTop, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  have hstep : ∀ k m : ℕ, ∃ n : ℕ, m < n ∧ P k n := fun k m ↦
    ((eventually_gt_atTop m).and (hP k)).exists
  let next : ℕ → ℕ → ℕ := fun k m ↦ Classical.choose (hstep k m)
  have hnext_lt : ∀ k m, m < next k m := fun k m ↦ (Classical.choose_spec (hstep k m)).1
  have hnext_P : ∀ k m, P k (next k m) := fun k m ↦ (Classical.choose_spec (hstep k m)).2
  let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k a ↦ next (k + 1) a
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hnext_lt (k + 1) (φ k), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_P 0 0
  | succ k => exact hnext_P (k + 1) (φ k)

/-- Sequential characterization of `LowerHemicontinuousAt` between first-countable spaces. -/
theorem lowerHemicontinuousAt_iff_seq {α β : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [TopologicalSpace β] [FirstCountableTopology β]
    (S : α → Set β) (x₀ : α) :
    LowerHemicontinuousAt S x₀ ↔
      ∀ (xSeq : ℕ → α), Tendsto xSeq atTop (𝓝 x₀) → ∀ y ∈ S x₀,
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ySeq : ℕ → β,
          (∀ k, ySeq k ∈ S (xSeq (φ k))) ∧ Tendsto ySeq atTop (𝓝 y) := by
  rw [lowerHemicontinuousAt_iff]
  constructor
  · intro hlhc xSeq hx y hy
    obtain ⟨B, hB⟩ := (𝓝 y).exists_antitone_basis
    have hP : ∀ k : ℕ, ∀ᶠ n in atTop, (S (xSeq n) ∩ interior (B k)).Nonempty := fun k ↦ by
      have hy_int : y ∈ interior (B k) := mem_interior_iff_mem_nhds.mpr (hB.mem k)
      exact hx.eventually (hlhc (interior (B k)) isOpen_interior ⟨y, hy, hy_int⟩)
    obtain ⟨φ, hφ_mono, hφ_ne⟩ := exists_strictMono_selection_atTop hP
    choose ySeq hySeq_S hySeq_int using hφ_ne
    refine ⟨φ, hφ_mono, ySeq, hySeq_S, hB.tendsto fun k ↦ interior_subset (hySeq_int k)⟩
  · intro hseq V hV ⟨y, hyS, hyV⟩
    by_contra hnot
    have hfreq : ∃ᶠ x in 𝓝 x₀, ¬ (S x ∩ V).Nonempty := by
      simpa only [Filter.Frequently, not_not] using hnot
    obtain ⟨xSeq, hx_lim, hx_disj⟩ := Filter.exists_seq_forall_of_frequently hfreq
    obtain ⟨φ, -, ySeq, hySeq_S, hySeq_lim⟩ := hseq xSeq hx_lim y hyS
    obtain ⟨k, hkV⟩ := (hySeq_lim.eventually (hV.mem_nhds hyV)).exists
    exact hx_disj (φ k) ⟨ySeq k, hySeq_S k, hkV⟩

/-- Sequential characterization of lower hemicontinuity at `0` for correspondences from
$L^\infty(X)^m$ to $L^1(X)^m$. -/
theorem lowerHemicontinuousAt_zero_iff_seq {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X}
    (S : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ → Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)) :
    LowerHemicontinuousAt S 0 ↔
      ∀ (ξSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ), Tendsto ξSeq atTop (𝓝 0) →
        ∀ u ∈ S 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ uSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ,
            (∀ k, uSeq k ∈ S (ξSeq (φ k))) ∧ Tendsto uSeq atTop (𝓝 u) :=
  lowerHemicontinuousAt_iff_seq S 0

/-- Sequential characterization of `UpperHemicontinuousAt S x₀ ∧ IsCompact (S x₀)` from a
first-countable domain into a pseudometrizable codomain. -/
theorem upperHemicontinuousAt_and_isCompact_iff_seq {α β : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    (S : α → Set β) (x₀ : α) :
    UpperHemicontinuousAt S x₀ ∧ IsCompact (S x₀) ↔
      ∀ (xSeq : ℕ → α) (ySeq : ℕ → β),
        (∀ n, ySeq n ∈ S (xSeq n)) → Tendsto xSeq atTop (𝓝 x₀) →
        ∃ y₀ ∈ S x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ySeq ∘ φ) atTop (𝓝 y₀) := by
  constructor
  · rintro ⟨huhc, hcomp⟩ xSeq ySeq hy hx
    by_contra hno
    have hno_cluster : ∀ y ∈ S x₀, ¬ MapClusterPt y atTop ySeq := by
      intro y hyS hcl
      obtain ⟨φ, hφ_mono, hφ_lim⟩ := Filter.subseq_tendsto_of_neBot hcl
      exact hno ⟨y, hyS, φ, hφ_mono, hφ_lim⟩
    have hcov : ∀ y ∈ S x₀, ∃ V : Set β, IsOpen V ∧ y ∈ V ∧ ∀ᶠ n in atTop, ySeq n ∉ V := by
      intro y hyS
      have hnebot : ¬ NeBot (𝓝 y ⊓ map ySeq atTop) := hno_cluster y hyS
      rw [not_neBot, Filter.inf_eq_bot_iff] at hnebot
      obtain ⟨U, hU_nhds, W, hW_map, hdisj⟩ := hnebot
      obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU_nhds
      refine ⟨V, hV_open, hyV, ?_⟩
      rw [mem_map] at hW_map
      filter_upwards [hW_map] with n hn hmem
      have hbot : ySeq n ∈ U ∩ W := ⟨hVU hmem, hn⟩
      rw [hdisj] at hbot
      exact hbot
    have hcov' : ∀ y : β, ∃ V : Set β,
        IsOpen V ∧ (y ∈ S x₀ → y ∈ V ∧ ∀ᶠ n in atTop, ySeq n ∉ V) := fun y ↦ by
      by_cases hyS : y ∈ S x₀
      · obtain ⟨V, hVo, hyV, hVo'⟩ := hcov y hyS
        exact ⟨V, hVo, fun _ ↦ ⟨hyV, hVo'⟩⟩
      · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hyS⟩
    choose V hV_open hV_prop using hcov'
    have hcover : S x₀ ⊆ ⋃ y ∈ S x₀, V y := fun y hy ↦ mem_biUnion hy (hV_prop y hy).1
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
      hcomp.elim_finite_subcover_image (fun y _ ↦ hV_open y) hcover
    let W : Set β := ⋃ y ∈ F, V y
    have hW_open : IsOpen W := isOpen_biUnion fun y _ ↦ hV_open y
    have hW_nhds : W ∈ 𝓝ˢ (S x₀) := hW_open.mem_nhdsSet.mpr hF_cov
    have hSx_sub : ∀ᶠ x in 𝓝 x₀, S x ⊆ W :=
      (upperHemicontinuousAt_iff.mp huhc W hW_nhds).mono fun x hx ↦ subset_of_mem_nhdsSet hx
    have hyn_in : ∀ᶠ n in atTop, ySeq n ∈ W :=
      (hx.eventually hSx_sub).mono fun n hn ↦ hn (hy n)
    have hyn_out : ∀ᶠ n in atTop, ySeq n ∉ W := by
      have hall : ∀ᶠ n in atTop, ∀ y ∈ F, ySeq n ∉ V y :=
        (Filter.eventually_all_finite hF_fin).mpr fun y hyF ↦ (hV_prop y (hF_sub hyF)).2
      filter_upwards [hall] with n hn hmem
      simp only [W, mem_iUnion, exists_prop] at hmem
      obtain ⟨y, hyF, hyV⟩ := hmem
      exact hn y hyF hyV
    exact ((hyn_in.and hyn_out).mono fun n h ↦ h.2 h.1).exists.elim fun _ h ↦ h
  · intro hseq
    refine ⟨?_, ?_⟩
    · rw [upperHemicontinuousAt_iff]
      intro W hW
      have hsub : S x₀ ⊆ interior W := subset_interior_iff_mem_nhdsSet.mpr hW
      by_contra hnot
      have hfreq : ∃ᶠ x in 𝓝 x₀, ¬ (S x ⊆ interior W) := fun hev ↦
        hnot (hev.mono fun x hx ↦ subset_interior_iff_mem_nhdsSet.mp (not_not.mp hx))
      obtain ⟨xSeq, hx_lim, hx_not⟩ := Filter.exists_seq_forall_of_frequently hfreq
      have hy_ex : ∀ n, ∃ y ∈ S (xSeq n), y ∉ interior W := fun n ↦
        Set.not_subset.mp (hx_not n)
      choose ySeq hySeq_mem hySeq_out using hy_ex
      obtain ⟨y₀, hy₀_mem, φ, -, hφ_lim⟩ := hseq xSeq ySeq hySeq_mem hx_lim
      obtain ⟨k, hk⟩ := (hφ_lim.eventually (isOpen_interior.mem_nhds (hsub hy₀_mem))).exists
      exact hySeq_out (φ k) hk
    · refine isCompact_iff_isSeqCompact.mpr fun ySeq hySeq ↦ ?_
      exact hseq (fun _ ↦ x₀) ySeq hySeq tendsto_const_nhds

/-- **Proposition `uhc`**: sequential characterization of upper hemicontinuity at `0` with compact
value at `0` for correspondences from $L^\infty(X)^m$ to $L^1(X)^m$. -/
theorem upperHemicontinuousAt_and_isCompact_zero_iff_seq {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X}
    (S : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ → Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)) :
    UpperHemicontinuousAt S 0 ∧ IsCompact (S 0) ↔
      ∀ (ξSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
        (uSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ),
        (∀ n, uSeq n ∈ S (ξSeq n)) → Tendsto ξSeq atTop (𝓝 0) →
        ∃ u₀ ∈ S 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (uSeq ∘ φ) atTop (𝓝 u₀) :=
  upperHemicontinuousAt_and_isCompact_iff_seq S 0

end SequentialHemicontinuity

section HemicontinuityBangBang

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

private noncomputable def unitDirFun (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  if v = 0 then 0 else ‖v‖⁻¹ • v

private lemma unitDirFun_memLp (μ : Measure X) (w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    MemLp (fun x ↦ unitDirFun ((w : X → EuclideanSpace ℝ (Fin m)) x)) ∞ μ := by
  have hg_meas : Measurable (unitDirFun (m := m)) :=
    Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin m)))
      measurable_const (measurable_norm.inv.smul measurable_id)
  have h_aesm : AEStronglyMeasurable
      (fun x ↦ unitDirFun ((w : X → EuclideanSpace ℝ (Fin m)) x)) μ :=
    (hg_meas.comp_aemeasurable (Lp.aestronglyMeasurable w).aemeasurable).aestronglyMeasurable
  have h_bd : ∀ᵐ x ∂μ, ‖unitDirFun ((w : X → EuclideanSpace ℝ (Fin m)) x)‖ ≤ 1 :=
    Eventually.of_forall fun x ↦ by
      dsimp only [unitDirFun]
      split_ifs with hv
      · simp
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact memLp_top_of_bound h_aesm 1 h_bd

private noncomputable def unitDirLpInf (μ : Measure X)
    (w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ :=
  (unitDirFun_memLp μ w).toLp _

private lemma unitDirLpInf_coeFn (μ : Measure X) (w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    (unitDirLpInf μ w : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      fun x ↦ unitDirFun ((w : X → EuclideanSpace ℝ (Fin m)) x) :=
  (unitDirFun_memLp μ w).coeFn_toLp

private lemma norm_unitDirLpInf_le (μ : Measure X)
    (w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    ‖unitDirLpInf μ w‖ ≤ 1 := by
  have hmem := unitDirFun_memLp μ w
  have h_bd : ∀ᵐ x ∂μ, ‖unitDirFun ((w : X → EuclideanSpace ℝ (Fin m)) x)‖ ≤ 1 :=
    Eventually.of_forall fun x ↦ by
      dsimp only [unitDirFun]
      split_ifs with hv
      · simp
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hel : eLpNorm (unitDirLpInf μ w : X → EuclideanSpace ℝ (Fin m)) ∞ μ ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_congr_ae (unitDirLpInf_coeFn μ w)]
    exact (eLpNorm_le_of_ae_bound (p := ∞) hmem.aestronglyMeasurable h_bd).trans_eq (by simp)
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel).trans_eq (ENNReal.toReal_ofReal zero_le_one)

private lemma dualityPairing_unitDirLpInf (μ : Measure X)
    (w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    dualityPairing (unitDirLpInf μ w) w = ‖w‖ := by
  rw [dualityPairing_def, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [unitDirLpInf_coeFn μ w] with x hx
  change ⟪(unitDirLpInf μ w : X → EuclideanSpace ℝ (Fin m)) x,
    (w : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ = ‖(w : X → EuclideanSpace ℝ (Fin m)) x‖
  rw [hx]
  dsimp only [unitDirFun]
  split_ifs with hv
  · rw [hv, inner_zero_left, norm_zero]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

/-- **Repaired Proposition `imbang`**: if $u^* \in \mathcal S_{u^*,\gamma}(0)$ is a strict local
minimizer with $\gamma > 0$ and $\mathcal S_{u^*,\gamma}$ is lower hemicontinuous at $0$, then
$u^*$ is bang-bang.
Note: the un-repaired source statement omits $u^* \in \mathcal S_{u^*,\gamma}(0)$ (which holds
automatically whenever $\gamma < \hat r_{u^*}$); see `imbang_counterexample`. -/
theorem isBangBang_of_lowerHemicontinuousAt_localizedSolMap {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictLocalMinimizer J uStar) (γ : ℝ) (hγ : 0 < γ)
    (hmem : uStar.1 ∈ localizedSolMap J uStar γ 0)
    (hlhc : LowerHemicontinuousAt (localizedSolMap J uStar γ) 0) :
    IsBangBang U μ uStar.1 := by
  by_contra hnot
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := isStrictLocalMinimizer_iff.mp hmin
  obtain ⟨δ₀, hδ₀_pos, hseq⟩ := hSA.exists_seq_norm_sub_eq_of_not_isBangBang hnot
  let δ : ℝ := min δ₀ (min r₁ γ) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    have : δ ≤ δ₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hδ_lt_r₁ : δ < r₁ := by
    have h1 : δ ≤ min r₁ γ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h2 : min r₁ γ / 2 ≤ r₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hδ_lt_γ : δ < γ := by
    have h1 : δ ≤ min r₁ γ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h2 : min r₁ γ / 2 ≤ γ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  obtain ⟨uSeq, huSeq_norm, huSeq_weak⟩ := hseq δ hδ_pos hδ_le_δ₀
  let c : ℕ → ℝ := fun n ↦ J (uSeq n) - J uStar
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    have hne : uSeq n ≠ uStar := by
      intro h
      have h0 : ‖(uSeq n).1 - uStar.1‖ = 0 := by rw [h, sub_self, norm_zero]
      linarith [huSeq_norm n]
    exact sub_pos.mpr (hr₁ (uSeq n) hne (by rw [huSeq_norm n]; exact hδ_lt_r₁.le))
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have hJlim := (isWeakSeqContinuousOn_def (feasibleSet U μ) J ▸ hSA.weakSeqContinuous)
      uSeq uStar huSeq_weak
    simpa only [c, sub_self] using hJlim.sub (tendsto_const_nhds (x := J uStar))
  let w : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ := fun n ↦ (uSeq n).1 - uStar.1
  let ξ : ℕ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ :=
    fun n ↦ ((4 / δ) * c n) • unitDirLpInf μ (w n)
  have hξ_norm : ∀ n, ‖ξ n‖ ≤ (4 / δ) * c n := fun n ↦ by
    have hcoef : 0 ≤ (4 / δ) * c n := mul_nonneg (by positivity) (hc_pos n).le
    calc ‖ξ n‖ = |(4 / δ) * c n| * ‖unitDirLpInf μ (w n)‖ := norm_smul _ _
      _ = ((4 / δ) * c n) * ‖unitDirLpInf μ (w n)‖ := by rw [abs_of_nonneg hcoef]
      _ ≤ ((4 / δ) * c n) * 1 := mul_le_mul_of_nonneg_left (norm_unitDirLpInf_le μ (w n)) hcoef
      _ = (4 / δ) * c n := mul_one _
  have hξ_lim : Tendsto ξ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul : Tendsto (fun n ↦ (4 / δ) * c n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 4 / δ)).mul hc_lim
    exact squeeze_zero (fun n ↦ norm_nonneg (ξ n)) hξ_norm hmul
  have hξ_pair : ∀ n, dualityPairing (ξ n) (w n) = 4 * c n := fun n ↦ by
    dsimp only [ξ]
    rw [dualityPairing_smul_left, dualityPairing_unitDirLpInf, show ‖w n‖ = δ from huSeq_norm n]
    field_simp [hδ_pos.ne']
  obtain ⟨φ, -, wSeq, hwSeq_mem, hwSeq_lim⟩ :=
    (lowerHemicontinuousAt_zero_iff_seq (localizedSolMap J uStar γ)).mp hlhc ξ hξ_lim uStar.1 hmem
  have hnorm_lim : Tendsto (fun k ↦ ‖wSeq k - uStar.1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hwSeq_lim
  obtain ⟨k, hk⟩ := (hnorm_lim.eventually (Iio_mem_nhds (half_pos hδ_pos))).exists
  obtain ⟨hwk_feas, -, hwk_opt⟩ := hwSeq_mem k
  let wk : feasibleSet U μ := ⟨wSeq k, hwk_feas⟩
  have hJ_le_wk : J uStar ≤ J wk := by
    rcases eq_or_ne wk uStar with rfl | hne
    · exact le_rfl
    · exact (hr₁ wk hne (by
        have h1 : ‖wk.1 - uStar.1‖ < δ / 2 := hk
        linarith)).le
  have hu_feas : ‖(uSeq (φ k)).1 - uStar.1‖ ≤ γ := by
    rw [huSeq_norm (φ k)]
    exact hδ_lt_γ.le
  have hpert_le : J wk - dualityPairing (ξ (φ k)) wk.1 ≤
      J (uSeq (φ k)) - dualityPairing (ξ (φ k)) (uSeq (φ k)).1 := by
    simpa only [perturbedObj_apply] using hwk_opt (uSeq (φ k)) hu_feas
  have hpair_upper : dualityPairing (ξ (φ k)) ((uSeq (φ k)).1 - wk.1) ≤ c (φ k) := by
    rw [dualityPairing_sub_right]
    dsimp only [c]
    linarith
  have hsplit : (uSeq (φ k)).1 - wk.1 = w (φ k) + (uStar.1 - wk.1) := by
    dsimp only [w]
    abel
  have hrem_abs : |dualityPairing (ξ (φ k)) (uStar.1 - wk.1)| ≤ 2 * c (φ k) := by
    have hcoef : 0 ≤ (4 / δ) * c (φ k) := mul_nonneg (by positivity) (hc_pos (φ k)).le
    have hdist : ‖uStar.1 - wk.1‖ ≤ δ / 2 := by
      rw [norm_sub_rev]
      exact hk.le
    calc |dualityPairing (ξ (φ k)) (uStar.1 - wk.1)|
        ≤ ‖ξ (φ k)‖ * ‖uStar.1 - wk.1‖ := abs_dualityPairing_le _ _
      _ ≤ ((4 / δ) * c (φ k)) * (δ / 2) :=
          mul_le_mul (hξ_norm (φ k)) hdist (norm_nonneg _) hcoef
      _ = 2 * c (φ k) := by field_simp [hδ_pos.ne']; ring
  have hpair_lower : 2 * c (φ k) ≤ dualityPairing (ξ (φ k)) ((uSeq (φ k)).1 - wk.1) := by
    rw [hsplit, dualityPairing_add_right, hξ_pair (φ k)]
    linarith [(abs_le.mp hrem_abs).1]
  linarith [hc_pos (φ k)]

/-- **Proposition `imbang` (for $\gamma < \hat r_{u^*}$)**: if $u^*$ is a strict local minimizer,
$0 < \gamma < \hat r_{u^*}$, and $\mathcal S_{u^*,\gamma}$ is lower hemicontinuous at $0$, then
$u^*$ is bang-bang. -/
theorem isBangBang_of_lowerHemicontinuousAt_localizedSolMap_of_lt_strictMinimalityRadius
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictLocalMinimizer J uStar) (γ : ℝ) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar)
    (hlhc : LowerHemicontinuousAt (localizedSolMap J uStar γ) 0) :
    IsBangBang U μ uStar.1 := by
  have hmem : uStar.1 ∈ localizedSolMap J uStar γ 0 := by
    rw [localizedSolMap_zero_eq_singleton uStar hγ hγ_lt]
    exact rfl
  exact isBangBang_of_lowerHemicontinuousAt_localizedSolMap hSA uStar hmin γ hγ hmem hlhc

/-- If $u^* \in \mathcal U$ is bang-bang and $0 < \gamma < \hat r_{u^*}$ (which in particular
makes $u^*$ a strict local minimizer), then $\mathcal S_{u^*,\gamma}$ is upper hemicontinuous at
$0$. -/
theorem upperHemicontinuousAt_localizedSolMap_of_isBangBang {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (γ : ℝ) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar)
    (hbb : IsBangBang U μ uStar.1) :
    UpperHemicontinuousAt (localizedSolMap J uStar γ) 0 := by
  have hsingleton : localizedSolMap J uStar γ 0 = {uStar.1} :=
    localizedSolMap_zero_eq_singleton uStar hγ hγ_lt
  refine ((upperHemicontinuousAt_and_isCompact_zero_iff_seq (localizedSolMap J uStar γ)).mpr
    fun ξSeq uSeq huSeq hξ ↦ ?_).1
  let uFeas : ℕ → feasibleSet U μ := fun n ↦ ⟨uSeq n, (huSeq n).1⟩
  obtain ⟨uHat, φ, hφ_mono, hweak⟩ := hSA.extract_weak_subseq_feasibleSet uFeas
  have hball : ‖uHat.1 - uStar.1‖ ≤ γ :=
    norm_sub_le_of_tendsto_toWeakSpace (fun k ↦ (huSeq (φ k)).2.1) hweak
  have hJ_lim : Tendsto (fun k ↦ J (uFeas (φ k))) atTop (𝓝 (J uHat)) :=
    (isWeakSeqContinuousOn_def (feasibleSet U μ) J ▸ hSA.weakSeqContinuous)
      (fun k ↦ uFeas (φ k)) uHat hweak
  have hpair_lim :
      Tendsto (fun k ↦ dualityPairing (ξSeq (φ k)) ((uFeas (φ k)).1 - uStar.1)) atTop (𝓝 0) := by
    have hξ_sub : Tendsto (fun k ↦ ‖ξSeq (φ k)‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hξ).comp hφ_mono.tendsto_atTop
    have hmul_lim : Tendsto (fun k ↦ ‖ξSeq (φ k)‖ * γ) atTop (𝓝 0) := by
      simpa only [zero_mul] using hξ_sub.mul tendsto_const_nhds
    refine squeeze_zero_norm (fun k ↦ ?_) hmul_lim
    rw [Real.norm_eq_abs]
    refine (abs_dualityPairing_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (huSeq (φ k)).2.1 (norm_nonneg _)
  have hineq : ∀ k, J (uFeas (φ k)) ≤
      J uStar + dualityPairing (ξSeq (φ k)) ((uFeas (φ k)).1 - uStar.1) := fun k ↦ by
    have hopt := (huSeq (φ k)).2.2 uStar (by simp [hγ.le])
    simp only [perturbedObj_apply] at hopt
    rw [dualityPairing_sub_right]
    linarith
  have hJ_le : J uHat ≤ J uStar := by
    have hrhs_lim : Tendsto
        (fun k ↦ J uStar + dualityPairing (ξSeq (φ k)) ((uFeas (φ k)).1 - uStar.1))
        atTop (𝓝 (J uStar)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := J uStar)).add hpair_lim
    exact le_of_tendsto_of_tendsto' hJ_lim hrhs_lim hineq
  have huHat_eq : uHat = uStar := by
    obtain ⟨δ, hγδ, hδ⟩ := lt_of_ofReal_lt_strictMinimalityRadius hγ.le hγ_lt
    by_contra hne
    have hlt := hδ uHat hne (hball.trans hγδ.le)
    linarith
  rw [huHat_eq] at hweak
  refine ⟨uStar.1, ?_, φ, hφ_mono, hSA.tendsto_of_isBangBang hbb hweak⟩
  rw [hsingleton]
  exact rfl

private lemma tfae_three {A B C : Prop} (hAB : A → B) (hBC : B → C) (hCA : C → A) :
    List.TFAE [A, B, C] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
  · exact Iff.rfl
  · exact ⟨hAB, fun h ↦ hCA (hBC h)⟩
  · exact ⟨fun h ↦ hBC (hAB h), hCA⟩
  · exact ⟨fun h ↦ hCA (hBC h), hAB⟩
  · exact Iff.rfl
  · exact ⟨hBC, fun h ↦ hAB (hCA h)⟩
  · exact ⟨hCA, fun h ↦ hBC (hAB h)⟩
  · exact ⟨fun h ↦ hAB (hCA h), hBC⟩
  · exact Iff.rfl

/-- **Theorem `thmhemi`**: for a strict local minimizer $u^*$ and $\gamma \in (0, \hat r_{u^*})$,
upper hemicontinuity of $\mathcal S_{u^*,\gamma}$ at $0$, lower hemicontinuity of
$\mathcal S_{u^*,\gamma}$ at $0$, and the bang-bang property of $u^*$ are equivalent. -/
theorem hemicontinuity_tfae_localizedSolMap {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictLocalMinimizer J uStar) (γ : ℝ) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar) :
    List.TFAE
      [UpperHemicontinuousAt (localizedSolMap J uStar γ) 0,
       LowerHemicontinuousAt (localizedSolMap J uStar γ) 0,
       IsBangBang U μ uStar.1] := by
  refine tfae_three ?_ ?_ (upperHemicontinuousAt_localizedSolMap_of_isBangBang hSA uStar γ hγ
    hγ_lt)
  · intro huhc
    have hsingleton : localizedSolMap J uStar γ 0 = {uStar.1} :=
      localizedSolMap_zero_eq_singleton uStar hγ hγ_lt
    have hcomp : IsCompact (localizedSolMap J uStar γ 0) := by
      rw [hsingleton]
      exact isCompact_singleton
    refine (lowerHemicontinuousAt_zero_iff_seq (localizedSolMap J uStar γ)).mpr
      fun ξSeq hξ u hu ↦ ?_
    have hu_eq : u = uStar.1 := by
      rw [hsingleton, mem_singleton_iff] at hu
      exact hu
    choose uSeq huSeq using fun n ↦ nonempty_localizedSolMap hSA uStar γ hγ.le (ξSeq n)
    obtain ⟨u₀, hu₀, φ, hφ_mono, hφ_lim⟩ :=
      (upperHemicontinuousAt_and_isCompact_zero_iff_seq (localizedSolMap J uStar γ)).mp
        ⟨huhc, hcomp⟩ ξSeq uSeq huSeq hξ
    have hu₀_eq : u₀ = uStar.1 := by
      rw [hsingleton, mem_singleton_iff] at hu₀
      exact hu₀
    refine ⟨φ, hφ_mono, uSeq ∘ φ, fun k ↦ huSeq (φ k), ?_⟩
    rwa [hu_eq, ← hu₀_eq]
  · exact isBangBang_of_lowerHemicontinuousAt_localizedSolMap_of_lt_strictMinimalityRadius
      hSA uStar hmin γ hγ hγ_lt

/-- Equivalence between upper and lower hemicontinuity of $\mathcal S_{u^*,\gamma}$ at $0$ when
$\gamma \in (0, \hat r_{u^*})$. -/
theorem upperHemicontinuousAt_localizedSolMap_iff_lowerHemicontinuousAt
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictLocalMinimizer J uStar) (γ : ℝ) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar) :
    UpperHemicontinuousAt (localizedSolMap J uStar γ) 0 ↔
      LowerHemicontinuousAt (localizedSolMap J uStar γ) 0 :=
  (hemicontinuity_tfae_localizedSolMap hSA uStar hmin γ hγ hγ_lt).out 1 2

/-- Equivalence between lower hemicontinuity of $\mathcal S_{u^*,\gamma}$ at $0$ and the
bang-bang property when $\gamma \in (0, \hat r_{u^*})$. -/
theorem lowerHemicontinuousAt_localizedSolMap_iff_isBangBang
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictLocalMinimizer J uStar) (γ : ℝ) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar) :
    LowerHemicontinuousAt (localizedSolMap J uStar γ) 0 ↔ IsBangBang U μ uStar.1 :=
  (hemicontinuity_tfae_localizedSolMap hSA uStar hmin γ hγ hγ_lt).out 2 3

/-- Equivalence between upper hemicontinuity of $\mathcal S_{u^*,\gamma}$ at $0$ and the
bang-bang property when $\gamma \in (0, \hat r_{u^*})$. -/
theorem upperHemicontinuousAt_localizedSolMap_iff_isBangBang
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictLocalMinimizer J uStar) (γ : ℝ) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar) :
    UpperHemicontinuousAt (localizedSolMap J uStar γ) 0 ↔ IsBangBang U μ uStar.1 :=
  (hemicontinuity_tfae_localizedSolMap hSA uStar hmin γ hγ hγ_lt).out 1 3

/-- **Corollary `corgbl`**: for a strict global minimizer $u^*$, upper hemicontinuity of
$\mathcal S_{\mathrm{gbl}}$ at $0$, lower hemicontinuity of $\mathcal S_{\mathrm{gbl}}$ at $0$,
and the bang-bang property of $u^*$ are equivalent. -/
theorem hemicontinuity_tfae_globalSolMap {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictGlobalMinimizer J uStar) :
    List.TFAE
      [UpperHemicontinuousAt (globalSolMap J) 0,
       LowerHemicontinuousAt (globalSolMap J) 0,
       IsBangBang U μ uStar.1] := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hSA.isBounded_feasibleSet
  let γ : ℝ := max (C + ‖uStar.1‖) 1
  have hγ : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiam : ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ γ := fun u ↦ by
    linarith [norm_sub_le u.1 uStar.1, hC u.1 u.2, le_max_left (C + ‖uStar.1‖) 1]
  have hEq : globalSolMap J = localizedSolMap J uStar γ :=
    funext fun ξ ↦ globalSolMap_eq_localizedSolMap_of_diam uStar γ hdiam ξ
  have hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar := by
    rw [hmin]
    exact ENNReal.ofReal_lt_top
  rw [hEq]
  exact hemicontinuity_tfae_localizedSolMap hSA uStar hmin.isStrictLocalMinimizer γ hγ hγ_lt

/-- Equivalence between upper and lower hemicontinuity of $\mathcal S_{\mathrm{gbl}}$ at $0$
for a strict global minimizer. -/
theorem upperHemicontinuousAt_globalSolMap_iff_lowerHemicontinuousAt
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictGlobalMinimizer J uStar) :
    UpperHemicontinuousAt (globalSolMap J) 0 ↔ LowerHemicontinuousAt (globalSolMap J) 0 :=
  (hemicontinuity_tfae_globalSolMap hSA uStar hmin).out 1 2

/-- Equivalence between lower hemicontinuity of $\mathcal S_{\mathrm{gbl}}$ at $0$ and the
bang-bang property for a strict global minimizer. -/
theorem lowerHemicontinuousAt_globalSolMap_iff_isBangBang
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictGlobalMinimizer J uStar) :
    LowerHemicontinuousAt (globalSolMap J) 0 ↔ IsBangBang U μ uStar.1 :=
  (hemicontinuity_tfae_globalSolMap hSA uStar hmin).out 2 3

/-- Equivalence between upper hemicontinuity of $\mathcal S_{\mathrm{gbl}}$ at $0$ and the
bang-bang property for a strict global minimizer. -/
theorem upperHemicontinuousAt_globalSolMap_iff_isBangBang
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsStrictGlobalMinimizer J uStar) :
    UpperHemicontinuousAt (globalSolMap J) 0 ↔ IsBangBang U μ uStar.1 :=
  (hemicontinuity_tfae_globalSolMap hSA uStar hmin).out 1 3

/-- If $u^*$ is the unique local minimizer of $\mathcal J$ on $\mathcal U$ and
$\mathcal S_{\mathrm{loc}}$ is upper hemicontinuous at $0$, then $u^*$ is bang-bang. -/
theorem isBangBang_of_unique_isLocalMinimizer_of_upperHemicontinuousAt_localSolMap
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hmin : IsLocalMinimizer J uStar)
    (huniq : ∀ u : feasibleSet U μ, IsLocalMinimizer J u → u = uStar)
    (huhc : UpperHemicontinuousAt (localSolMap J) 0) :
    IsBangBang U μ uStar.1 := by
  obtain ⟨uGlob, huGlob⟩ := exists_globalMinimizer hSA
  have huGlob_eq : uGlob = uStar := huniq uGlob huGlob.isLocalMinimizer
  have hglob_uStar : IsGlobalMinimizer J uStar := huGlob_eq ▸ huGlob
  have hstrict_glob : IsStrictGlobalMinimizer J uStar := by
    rw [isStrictGlobalMinimizer_iff]
    intro u hne
    have hle : J uStar ≤ J u := isGlobalMinimizer_iff.mp hglob_uStar u
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hglob_u : IsGlobalMinimizer J u :=
      isGlobalMinimizer_iff.mpr fun w ↦ by rw [← heq]; exact isGlobalMinimizer_iff.mp hglob_uStar w
    exact huniq u hglob_u.isLocalMinimizer
  have hloc_zero : localSolMap J 0 = {uStar.1} := by
    ext u
    rw [mem_localSolMap_zero_iff, mem_singleton_iff]
    exact ⟨fun ⟨hu, hloc⟩ ↦ congrArg Subtype.val (huniq ⟨u, hu⟩ hloc),
      fun h ↦ h ▸ ⟨uStar.2, hmin⟩⟩
  have hglob_zero : globalSolMap J 0 = {uStar.1} := by
    ext u
    rw [mem_globalSolMap_zero_iff, mem_singleton_iff]
    exact ⟨fun ⟨hu, hg⟩ ↦ congrArg Subtype.val (huniq ⟨u, hu⟩ hg.isLocalMinimizer),
      fun h ↦ h ▸ ⟨uStar.2, hglob_uStar⟩⟩
  have hcomp_loc : IsCompact (localSolMap J 0) := by
    rw [hloc_zero]
    exact isCompact_singleton
  have hlhc_glob : LowerHemicontinuousAt (globalSolMap J) 0 := by
    rw [lowerHemicontinuousAt_zero_iff_seq]
    intro ξSeq hξ u hu
    have hu_eq : u = uStar.1 := by
      rw [hglob_zero, mem_singleton_iff] at hu
      exact hu
    choose uSeq huSeq using fun n ↦ exists_globalMinimizer_perturbed hSA (ξSeq n)
    have hmem_glob : ∀ n, (uSeq n).1 ∈ globalSolMap J (ξSeq n) := fun n ↦
      mem_globalSolMap_iff_forall.mpr ⟨(uSeq n).2, huSeq n⟩
    have hmem_loc : ∀ n, (uSeq n).1 ∈ localSolMap J (ξSeq n) := fun n ↦
      mem_localSolMap_iff.mpr ⟨(uSeq n).2, 1, one_pos,
        (mem_globalSolMap_iff.mp (hmem_glob n)).2 1 one_pos⟩
    obtain ⟨u₀, hu₀, φ, hφ_mono, hφ_lim⟩ :=
      (upperHemicontinuousAt_and_isCompact_zero_iff_seq (localSolMap J)).mp
        ⟨huhc, hcomp_loc⟩ ξSeq (fun n ↦ (uSeq n).1) hmem_loc hξ
    have hu₀_eq : u₀ = uStar.1 := by
      rw [hloc_zero, mem_singleton_iff] at hu₀
      exact hu₀
    refine ⟨φ, hφ_mono, fun k ↦ (uSeq (φ k)).1, fun k ↦ hmem_glob (φ k), ?_⟩
    rwa [hu_eq, ← hu₀_eq]
  exact (lowerHemicontinuousAt_globalSolMap_iff_isBangBang hSA uStar hstrict_glob).mp hlhc_glob

end HemicontinuityBangBang

section CounterexampleImbang

private def ceU : Set (EuclideanSpace ℝ (Fin 1)) :=
  {v | v 0 ∈ Set.Icc (-1 : ℝ) 1}

private noncomputable def ceMeas : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

private lemma ceMeas_univ : ceMeas Set.univ = 1 := by
  rw [ceMeas, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma ceMeas_real_univ : ceMeas.real Set.univ = 1 := by
  simp [Measure.real, ceMeas_univ]

private lemma isFiniteMeasure_ceMeas : IsFiniteMeasure ceMeas :=
  ⟨by simp [ceMeas_univ]⟩

private lemma isAtomless_ceMeas : IsAtomless ceMeas :=
  IsAtomless.restrict measurableSet_Icc

private lemma ceSingle_apply (c : ℝ) :
    (c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = c := by
  simp [EuclideanSpace.single]

private lemma eq_smul_ceSingle (v : EuclideanSpace ℝ (Fin 1)) :
    v = (v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp [EuclideanSpace.single]

private lemma ceNorm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  conv_lhs => rw [eq_smul_ceSingle v]
  rw [norm_smul, Real.norm_eq_abs]
  simp [EuclideanSpace.single]

private lemma convex_ceU : Convex ℝ ceU := by
  intro u hu v hv a b ha hb hab
  change (a • u + b • v) 0 ∈ Set.Icc (-1 : ℝ) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_Icc (-1 : ℝ) 1 hu hv ha hb hab

private lemma isCompact_ceU : IsCompact ceU := by
  have himg : ceU =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Set.Icc (-1 : ℝ) 1 := by
    ext v
    refine ⟨fun hv ↦ ⟨v 0, hv, (eq_smul_ceSingle v).symm⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    change (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ∈ Set.Icc (-1 : ℝ) 1
    rwa [ceSingle_apply]
  rw [himg]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

private noncomputable def ceConstLp1 (c : ℝ) :
    Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeas :=
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  (memLp_const (c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toLp _

private lemma ceConstLp1_coeFn (c : ℝ) :
    (ceConstLp1 c : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[ceMeas]
      fun _ ↦ c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  exact (memLp_const _).coeFn_toLp

private noncomputable def ceConstFeas {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    feasibleSet ceU ceMeas :=
  ⟨ceConstLp1 c, by
    rw [mem_feasibleSet_iff]
    filter_upwards [ceConstLp1_coeFn c] with x hx
    change ((ceConstLp1 c : ℝ → EuclideanSpace ℝ (Fin 1)) x) 0 ∈ Set.Icc (-1 : ℝ) 1
    rwa [hx, ceSingle_apply]⟩

private noncomputable def ceInt (u : feasibleSet ceU ceMeas) : ℝ :=
  ∫ t, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas

private noncomputable def cePrim (u : feasibleSet ceU ceMeas) (x : ℝ) : ℝ :=
  (∫ t in Set.Iic x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas) - x * ceInt u

private lemma ce_integrable_coord (w : Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeas) :
    Integrable (fun t ↦ (w : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) ceMeas :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).integrable_comp (L1.integrable_coeFn w)

private lemma cePrim_eq_Icc (u : feasibleSet ceU ceMeas) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cePrim u x =
      (∫ t in Set.Icc (0 : ℝ) x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) - x * ceInt u := by
  dsimp only [cePrim]
  congr 1
  have hset : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) x := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨htx, ht0, _⟩ ↦ ⟨ht0, htx⟩, fun ⟨ht0, htx⟩ ↦ ⟨htx, ht0, htx.trans hx.2⟩⟩
  have hmeas : ceMeas.restrict (Set.Iic x) = (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) x) := by
    dsimp only [ceMeas]
    rw [Measure.restrict_restrict measurableSet_Iic, hset]
  rw [hmeas]

private lemma continuousOn_cePrim_Icc (u : feasibleSet ceU ceMeas) :
    ContinuousOn (cePrim u) (Set.Icc (0 : ℝ) 1) := by
  have hint : IntegrableOn (fun t ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0)
      (Set.Icc (0 : ℝ) 1) volume :=
    ce_integrable_coord u.1
  have hcont : ContinuousOn
      (fun x ↦ (∫ t in Set.Icc (0 : ℝ) x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) -
        x * ceInt u) (Set.Icc (0 : ℝ) 1) :=
    (intervalIntegral.continuousOn_primitive_Icc hint).sub
      (continuousOn_id.mul continuousOn_const)
  exact hcont.congr fun x hx ↦ cePrim_eq_Icc u hx

private noncomputable def cePrimMultiplierFun (x t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  ((if t ≤ x then (1 : ℝ) else 0) - x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma cePrimMultiplier_memLp (x : ℝ) :
    MemLp (cePrimMultiplierFun x) ∞ ceMeas := by
  have hg_meas : Measurable (cePrimMultiplierFun x) := by
    have hscalar : Measurable (fun t : ℝ ↦ (if t ≤ x then (1 : ℝ) else 0) - x) :=
      ((measurable_const (a := (1 : ℝ))).ite (measurableSet_Iic (a := x))
        (measurable_const (a := (0 : ℝ)))).sub (measurable_const (a := x))
    change Measurable fun t : ℝ ↦
      ((if t ≤ x then (1 : ℝ) else 0) - x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    exact hscalar.smul measurable_const
  have hg_bd : ∀ᵐ t ∂ceMeas, ‖cePrimMultiplierFun x t‖ ≤ 1 + |x| :=
    Eventually.of_forall fun t ↦ by
      dsimp only [cePrimMultiplierFun]
      rw [ceNorm_fin_one, ceSingle_apply]
      split_ifs
      · exact (abs_sub (1 : ℝ) x).trans (by simp)
      · rw [zero_sub, abs_neg]
        linarith [abs_nonneg x]
  exact memLp_top_of_bound hg_meas.aestronglyMeasurable (1 + |x|) hg_bd

private noncomputable def cePrimMultiplier (x : ℝ) :
    Lp (EuclideanSpace ℝ (Fin 1)) ∞ ceMeas :=
  (cePrimMultiplier_memLp x).toLp _

private lemma cePrimMultiplier_coeFn (x : ℝ) :
    (cePrimMultiplier x : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[ceMeas] cePrimMultiplierFun x :=
  (cePrimMultiplier_memLp x).coeFn_toLp

private lemma dualityPairing_cePrimMultiplier (x : ℝ) (u : feasibleSet ceU ceMeas) :
    dualityPairing (cePrimMultiplier x) u.1 = cePrim u x := by
  have h1 : dualityPairing (cePrimMultiplier x) u.1 =
      ∫ t, ((if t ≤ x then (1 : ℝ) else 0) - x) *
        (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas := by
    rw [dualityPairing_def]
    refine integral_congr_ae ?_
    filter_upwards [cePrimMultiplier_coeFn x] with t ht
    rw [ht]
    dsimp only [cePrimMultiplierFun]
    rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [EuclideanSpace.single]
  have hf_int := ce_integrable_coord u.1
  have h_ind_int : Integrable
      (fun t ↦ (if t ≤ x then (1 : ℝ) else 0) *
        (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) ceMeas := by
    have hset : (fun t ↦ (if t ≤ x then (1 : ℝ) else 0) *
        (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) =
        (Set.Iic x).indicator (fun t ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) := by
      ext t
      by_cases ht : t ≤ x <;> simp [ht]
    rw [hset]
    exact hf_int.indicator measurableSet_Iic
  have h_sub : (fun t ↦ ((if t ≤ x then (1 : ℝ) else 0) - x) *
      (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) =
      fun t ↦ (if t ≤ x then (1 : ℝ) else 0) *
        (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 -
        x * (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 := by
    ext t; ring
  rw [h1, h_sub, integral_sub h_ind_int (hf_int.const_mul x), integral_const_mul]
  have h_ind_eq : ∫ t, (if t ≤ x then (1 : ℝ) else 0) *
      (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas =
      ∫ t in Set.Iic x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas := by
    rw [← integral_indicator measurableSet_Iic]
    congr 1
    ext t
    by_cases ht : t ≤ x <;> simp [ht]
  rw [h_ind_eq]
  rfl

private lemma cePrim_abs_le_of_mem_Icc (u : feasibleSet ceU ceMeas) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |cePrim u x| ≤ 2 := by
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  have hf_int := ce_integrable_coord u.1
  have h_ae_le : ∀ᵐ t ∂ceMeas, |(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0| ≤ 1 := by
    filter_upwards [mem_feasibleSet_iff.mp u.2] with t ht
    exact abs_le.mpr ht
  have hInt_abs : |ceInt u| ≤ 1 := by
    calc |ceInt u| ≤ ∫ t, |(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0| ∂ceMeas :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ceMeas := integral_mono_ae hf_int.abs (integrable_const 1) h_ae_le
      _ = 1 := by simp [ceMeas_real_univ]
  have hSet_abs : |∫ t in Set.Iic x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas| ≤ 1 := by
    calc |∫ t in Set.Iic x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas|
        ≤ ∫ t in Set.Iic x, |(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0| ∂ceMeas :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t, |(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0| ∂ceMeas :=
          setIntegral_le_integral hf_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ceMeas := integral_mono_ae hf_int.abs (integrable_const 1) h_ae_le
      _ = 1 := by simp [ceMeas_real_univ]
  calc |cePrim u x|
      ≤ |∫ t in Set.Iic x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas| +
          |x * ceInt u| := abs_sub _ _
    _ = |∫ t in Set.Iic x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 ∂ceMeas| +
          |x| * |ceInt u| := by rw [abs_mul]
    _ ≤ 1 + 1 * 1 := by
        gcongr
        rw [abs_of_nonneg hx.1]
        exact hx.2
    _ = 2 := by norm_num

private noncomputable def ceCounterObj (u : feasibleSet ceU ceMeas) : ℝ :=
  (ceInt u) ^ 2 * (1 - 2 * ceInt u) + ∫ x, (cePrim u x) ^ 2 ∂ceMeas

private lemma cePrim_sq_aestronglyMeasurable (u : feasibleSet ceU ceMeas) :
    AEStronglyMeasurable (fun x ↦ (cePrim u x) ^ 2) ceMeas :=
  ((continuousOn_cePrim_Icc u).pow 2).aestronglyMeasurable measurableSet_Icc

private lemma cePrim_sq_integrable (u : feasibleSet ceU ceMeas) :
    Integrable (fun x ↦ (cePrim u x) ^ 2) ceMeas := by
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  refine (integrable_const (4 : ℝ)).mono' (cePrim_sq_aestronglyMeasurable u) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs := abs_le.mp (cePrim_abs_le_of_mem_Icc u hx)
  nlinarith

private noncomputable def ceConstLpInf (c : ℝ) :
    Lp (EuclideanSpace ℝ (Fin 1)) ∞ ceMeas :=
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  (memLp_const (c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toLp _

private lemma ceConstLpInf_coeFn (c : ℝ) :
    (ceConstLpInf c : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[ceMeas]
      fun _ ↦ c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  exact (memLp_const _).coeFn_toLp

private lemma ceInt_eq_dualityPairing (u : feasibleSet ceU ceMeas) :
    ceInt u = dualityPairing (ceConstLpInf 1) u.1 := by
  rw [ceInt, dualityPairing_def]
  refine integral_congr_ae ?_
  filter_upwards [ceConstLpInf_coeFn 1] with t ht
  rw [ht, one_smul, EuclideanSpace.inner_eq_star_dotProduct]
  simp [EuclideanSpace.single]

private lemma ceCounterStandingAssumption :
    StandingAssumption ceU ceMeas ceCounterObj where
  isFiniteMeasure := isFiniteMeasure_ceMeas
  isAtomless := isAtomless_ceMeas
  isCompact := isCompact_ceU
  convex := convex_ceU
  nontrivial := ⟨⟨(-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      by change ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ∈ Set.Icc (-1 : ℝ) 1
         rw [ceSingle_apply]; norm_num⟩,
    ⟨(1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      by change ((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ∈ Set.Icc (-1 : ℝ) 1
         rw [ceSingle_apply]; norm_num⟩,
    fun h ↦ by
      have h0 := congrArg (fun v : ceU ↦ v.1 0) h
      rw [ceSingle_apply (-1), ceSingle_apply 1] at h0
      norm_num at h0⟩
  weakSeqContinuous := by
    rw [isWeakSeqContinuousOn_def]
    intro uSeq u₀ hweak
    have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
    have hint_lim : Tendsto (fun n ↦ ceInt (uSeq n)) atTop (𝓝 (ceInt u₀)) := by
      simp_rw [ceInt_eq_dualityPairing]
      exact tendsto_dualityPairing_of_tendsto_toWeakSpace (ceConstLpInf 1) hweak
    have hpoly_lim : Tendsto
        (fun n ↦ (ceInt (uSeq n)) ^ 2 * (1 - 2 * ceInt (uSeq n))) atTop
        (𝓝 ((ceInt u₀) ^ 2 * (1 - 2 * ceInt u₀))) :=
      ((hint_lim.pow 2).mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hint_lim)))
    have hprim_pt : ∀ x : ℝ,
        Tendsto (fun n ↦ (cePrim (uSeq n) x) ^ 2) atTop (𝓝 ((cePrim u₀ x) ^ 2)) := fun x ↦ by
      have hlin : Tendsto (fun n ↦ cePrim (uSeq n) x) atTop (𝓝 (cePrim u₀ x)) := by
        simp_rw [← dualityPairing_cePrimMultiplier x]
        exact tendsto_dualityPairing_of_tendsto_toWeakSpace (cePrimMultiplier x) hweak
      exact hlin.pow 2
    have hprim_int : Tendsto
        (fun n ↦ ∫ x, (cePrim (uSeq n) x) ^ 2 ∂ceMeas) atTop
        (𝓝 (∫ x, (cePrim u₀ x) ^ 2 ∂ceMeas)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (4 : ℝ))
        (fun n ↦ cePrim_sq_aestronglyMeasurable (uSeq n)) (integrable_const 4)
        (fun n ↦ ?_) (Eventually.of_forall hprim_pt)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have habs := abs_le.mp (cePrim_abs_le_of_mem_Icc (uSeq n) hx)
      nlinarith
    exact hpoly_lim.add hprim_int

private lemma ceConstLp1_zero : ceConstLp1 0 = 0 := by
  refine Lp.ext ?_
  filter_upwards [ceConstLp1_coeFn 0,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 1 ceMeas] with x hx1 hx2
  rw [hx1, zero_smul, hx2, Pi.zero_apply]

private lemma ceInt_const (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ceInt (ceConstFeas hc) = c := by
  rw [ceInt]
  have hae : (fun t ↦ ((ceConstFeas hc).1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) =ᵐ[ceMeas]
      fun _ ↦ c := by
    filter_upwards [ceConstLp1_coeFn c] with t ht
    change ((ceConstLp1 c : ℝ → EuclideanSpace ℝ (Fin 1)) t) 0 = c
    rw [ht, ceSingle_apply]
  rw [integral_congr_ae hae, integral_const, ceMeas_real_univ, smul_eq_mul, one_mul]

private lemma cePrim_zero_const (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cePrim (ceConstFeas hc) x = 0 := by
  rw [cePrim_eq_Icc _ hx, ceInt_const c hc]
  have hsub : (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) x) ≤ ceMeas :=
    Measure.restrict_mono (Set.Icc_subset_Icc_right hx.2) le_rfl
  have hae : (fun t ↦ ((ceConstFeas hc).1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0) =ᵐ[volume.restrict
      (Set.Icc (0 : ℝ) x)] fun _ ↦ c := by
    filter_upwards [ae_mono hsub (ceConstLp1_coeFn c)] with t ht
    change ((ceConstLp1 c : ℝ → EuclideanSpace ℝ (Fin 1)) t) 0 = c
    rw [ht, ceSingle_apply]
  rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Icc_of_le hx.1, smul_eq_mul]
  ring

private lemma ceCounterObj_const (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ceCounterObj (ceConstFeas hc) = c ^ 2 * (1 - 2 * c) := by
  rw [ceCounterObj, ceInt_const c hc]
  have hzero : ∫ x, (cePrim (ceConstFeas hc) x) ^ 2 ∂ceMeas = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Pi.zero_apply, cePrim_zero_const c hc hx, sq, mul_zero]
  rw [hzero, add_zero]

private lemma ce_ae_eq_zero_of_setIntegral_Iic {f : ℝ → ℝ} (hf : Integrable f ceMeas)
    (hIic : ∀ x : ℝ, ∫ t in Set.Iic x, f t ∂ceMeas = 0)
    (hUniv : ∫ t, f t ∂ceMeas = 0) :
    f =ᵐ[ceMeas] 0 := by
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
  induction s, hs using MeasurableSpace.induction_on_inter
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic with
  | empty => exact setIntegral_empty
  | basic t ht =>
    rcases ht with ⟨x, rfl⟩
    exact hIic x
  | compl t htm ih =>
    have iht := ih (measure_lt_top ceMeas t)
    have hadd := integral_add_compl htm hf
    linarith
  | iUnion g hdisj hgm ih =>
    rw [integral_iUnion hgm hdisj hf.integrableOn]
    simp only [fun i ↦ ih i (measure_lt_top ceMeas (g i)), tsum_zero]

private lemma ceUStar_not_isBangBang :
    let uStar := ceConstFeas (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    ¬ IsBangBang ceU ceMeas uStar.1 := by
  intro uStar hbb
  rw [isBangBang_iff] at hbb
  have hae : ∀ᵐ x ∂ceMeas, (0 : EuclideanSpace ℝ (Fin 1)) ∈ Set.extremePoints ℝ ceU := by
    filter_upwards [hbb, ceConstLp1_coeFn 0] with x hx_bb hx0
    change (uStar.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x ∈ Set.extremePoints ℝ ceU at hx_bb
    dsimp only [uStar, ceConstFeas] at hx_bb
    rw [hx0, zero_smul] at hx_bb
    exact hx_bb
  have hne_ae : (∀ᵐ x ∂ceMeas, (0 : EuclideanSpace ℝ (Fin 1)) ∈ Set.extremePoints ℝ ceU) →
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Set.extremePoints ℝ ceU := fun h ↦ by
    by_contra hnot
    have h0 : ceMeas Set.univ = 0 := by
      rw [ae_iff] at h
      have hset : {x : ℝ | ¬ (0 : EuclideanSpace ℝ (Fin 1)) ∈ Set.extremePoints ℝ ceU} =
          Set.univ := Set.eq_univ_of_forall fun _ ↦ hnot
      rwa [hset] at h
    rw [ceMeas_univ] at h0
    exact one_ne_zero h0
  have h0ext := hne_ae hae
  let eNeg : EuclideanSpace ℝ (Fin 1) := (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let ePos : EuclideanSpace ℝ (Fin 1) := (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have heNeg : eNeg ∈ ceU := by
    change eNeg 0 ∈ Set.Icc (-1 : ℝ) 1
    rw [ceSingle_apply (-1)]; norm_num
  have hePos : ePos ∈ ceU := by
    change ePos 0 ∈ Set.Icc (-1 : ℝ) 1
    rw [ceSingle_apply 1]; norm_num
  have hopen : (0 : EuclideanSpace ℝ (Fin 1)) ∈ openSegment ℝ eNeg ePos := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp only [eNeg, ePos]
    module
  have heq := (mem_extremePoints.mp h0ext).2 eNeg heNeg ePos hePos hopen
  have h0 : eNeg 0 = ePos 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
    (heq.1.trans heq.2.symm)
  dsimp only [eNeg, ePos] at h0
  rw [ceSingle_apply (-1), ceSingle_apply 1] at h0
  norm_num at h0

private lemma ceUStar_isStrictLocalMinimizer :
    let uStar := ceConstFeas (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    IsStrictLocalMinimizer ceCounterObj uStar := by
  intro uStar
  rw [isStrictLocalMinimizer_iff]
  refine ⟨1 / 4, by norm_num, fun u hu_ne hu_norm ↦ ?_⟩
  have hzero_obj : ceCounterObj uStar = 0 := by
    rw [ceCounterObj_const 0]; norm_num
  rw [hzero_obj]
  have huStar_zero : uStar.1 = 0 := ceConstLp1_zero
  have hint_abs : |ceInt u| ≤ 1 / 4 := by
    have hle : |ceInt u| ≤ ‖u.1‖ := by
      calc |ceInt u| ≤ ∫ t, |(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0| ∂ceMeas :=
            abs_integral_le_integral_abs
        _ = ∫ t, ‖(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t‖ ∂ceMeas := by
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            exact (ceNorm_fin_one ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t)).symm
        _ = ‖u.1‖ := (L1.norm_eq_integral_norm u.1).symm
    have hnorm_le : ‖u.1‖ ≤ 1 / 4 := by
      simpa [huStar_zero] using hu_norm
    exact hle.trans hnorm_le
  have hfac_pos : 0 < 1 - 2 * ceInt u := by linarith [(abs_le.mp hint_abs).2]
  have hterm1 : 0 ≤ (ceInt u) ^ 2 * (1 - 2 * ceInt u) :=
    mul_nonneg (sq_nonneg _) hfac_pos.le
  have hterm2 : 0 ≤ ∫ x, (cePrim u x) ^ 2 ∂ceMeas :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (add_nonneg hterm1 hterm2) ?_
  intro hsum
  have hsum' := hsum.symm
  dsimp only [ceCounterObj] at hsum'
  have ht1_eq : (ceInt u) ^ 2 * (1 - 2 * ceInt u) = 0 := by linarith
  have ht2_eq : ∫ x, (cePrim u x) ^ 2 ∂ceMeas = 0 := by linarith
  have hInt_zero : ceInt u = 0 := by
    rcases mul_eq_zero.mp ht1_eq with hsq | hlin
    · exact sq_eq_zero_iff.mp hsq
    · linarith
  have hprim_ae : (fun x ↦ (cePrim u x) ^ 2) =ᵐ[ceMeas] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (cePrim_sq_integrable u)).mp ht2_eq
  have hIoo_zero : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cePrim u x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < (cePrim u x) ^ 2 := sq_pos_of_ne_zero hne
    have hcontAt : ContinuousAt (fun y ↦ (cePrim u y) ^ 2) x :=
      ((continuousOn_cePrim_Icc u).pow 2).continuousAt (Icc_mem_nhds hx.1 hx.2)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hcontAt ((cePrim u x) ^ 2 / 2) (half_pos hpos)
    let r : ℝ := min δ (min x (1 - x))
    have hr_pos : 0 < r := lt_min hδ_pos (lt_min hx.1 (sub_pos.mpr hx.2))
    have hball_sub_Icc : Metric.ball x r ⊆ Set.Icc (0 : ℝ) 1 := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hr1 : r ≤ x := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hball_nz : Metric.ball x r ⊆ {y : ℝ | (cePrim u y) ^ 2 ≠ 0} := by
      intro y hy h0
      rw [Metric.mem_ball] at hy
      have hy_lt : dist y x < δ := hy.trans_le (min_le_left _ _)
      have hd := hδ hy_lt
      rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hpos.le] at hd
      linarith
    have hmeas0 : ceMeas (Metric.ball x r) = 0 := by
      have hae0 : ceMeas {y : ℝ | ¬ (cePrim u y) ^ 2 = 0} = 0 := ae_iff.mp hprim_ae
      exact measure_mono_null hball_nz hae0
    have hmeas_pos : 0 < ceMeas (Metric.ball x r) := by
      rw [ceMeas, Measure.restrict_apply measurableSet_ball,
        Set.inter_eq_left.mpr hball_sub_Icc, Real.volume_ball]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hmeas_pos.ne' hmeas0
  let f : ℝ → ℝ := fun t ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0
  have hf_int : Integrable f ceMeas := ce_integrable_coord u.1
  have hIic_zero : ∀ x : ℝ, ∫ t in Set.Iic x, f t ∂ceMeas = 0 := by
    intro x
    by_cases hx0 : x ≤ 0
    · have hmeas_zero : ceMeas (Set.Iic x) = 0 := by
        rw [ceMeas, Measure.restrict_apply measurableSet_Iic]
        have hsub : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 ⊆ {(0 : ℝ)} := by
          intro t ht
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff] at ht ⊢
          linarith
        exact measure_mono_null hsub Real.volume_singleton
      exact setIntegral_measure_zero _ hmeas_zero
    · by_cases hx1 : 1 ≤ x
      · have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Iic x := fun t ht ↦ ht.2.trans hx1
        have hrestrict : ceMeas.restrict (Set.Iic x) = ceMeas := by
          rw [ceMeas, Measure.restrict_restrict measurableSet_Iic, Set.inter_eq_right.mpr hsub]
        rw [hrestrict]
        exact hInt_zero
      · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hx0, lt_of_not_ge hx1⟩
        have hp := hIoo_zero x hxIoo
        dsimp only [cePrim] at hp
        rw [hInt_zero, mul_zero, sub_zero] at hp
        exact hp
  have hf_ae : f =ᵐ[ceMeas] 0 := ce_ae_eq_zero_of_setIntegral_Iic hf_int hIic_zero hInt_zero
  have hu_zero : u.1 = 0 := by
    refine Lp.ext ?_
    filter_upwards [hf_ae, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 1 ceMeas] with t ht h0
    rw [h0, Pi.zero_apply]
    change (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 = 0 at ht
    rw [eq_smul_ceSingle ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t), ht, zero_smul]
  exact hu_ne (Subtype.ext (hu_zero.trans huStar_zero.symm))

private lemma ceInt_abs_le_one (u : feasibleSet ceU ceMeas) : |ceInt u| ≤ 1 := by
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  have hf_int := ce_integrable_coord u.1
  have h_ae_le : ∀ᵐ t ∂ceMeas, |(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0| ≤ 1 := by
    filter_upwards [mem_feasibleSet_iff.mp u.2] with t ht
    exact abs_le.mpr ht
  calc |ceInt u| ≤ ∫ t, |(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0| ∂ceMeas :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ceMeas := integral_mono_ae hf_int.abs (integrable_const 1) h_ae_le
    _ = 1 := by simp [ceMeas_real_univ]

private lemma ceUTilde_norm_sub (u : feasibleSet ceU ceMeas) :
    let uTilde := ceConstFeas (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    ‖uTilde.1 - u.1‖ = 1 - ceInt u := by
  intro uTilde
  have : IsFiniteMeasure ceMeas := isFiniteMeasure_ceMeas
  have hae_sub :
      (fun t ↦ ‖((uTilde.1 - u.1 : Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeas) :
        ℝ → EuclideanSpace ℝ (Fin 1)) t‖) =ᵐ[ceMeas]
        fun t ↦ 1 - (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t 0 := by
    filter_upwards [Lp.coeFn_sub uTilde.1 u.1, ceConstLp1_coeFn 1,
      mem_feasibleSet_iff.mp u.2] with t hsub h1 hu_mem
    change ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t) 0 ∈ Set.Icc (-1 : ℝ) 1 at hu_mem
    rw [hsub, Pi.sub_apply, ceNorm_fin_one, PiLp.sub_apply]
    have huT : ((uTilde.1 : ℝ → EuclideanSpace ℝ (Fin 1)) t) 0 = 1 := by
      change ((ceConstLp1 1 : ℝ → EuclideanSpace ℝ (Fin 1)) t) 0 = 1
      rw [h1, ceSingle_apply]
    rw [huT, abs_of_nonneg (sub_nonneg.mpr hu_mem.2)]
  rw [L1.norm_eq_integral_norm, integral_congr_ae hae_sub,
    integral_sub (integrable_const (1 : ℝ)) (ce_integrable_coord u.1),
    integral_const, ceMeas_real_univ, smul_eq_mul, one_mul]
  rfl

private lemma ceUTilde_obj_gap (u : feasibleSet ceU ceMeas) :
    let uTilde := ceConstFeas (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    (7 / 8 : ℝ) * ‖uTilde.1 - u.1‖ ≤ ceCounterObj u - ceCounterObj uTilde := by
  intro uTilde
  rw [ceUTilde_norm_sub u, ceCounterObj_const 1, ceCounterObj]
  have hprim_nonneg : 0 ≤ ∫ x, (cePrim u x) ^ 2 ∂ceMeas :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hint_le : ceInt u ≤ 1 := (abs_le.mp (ceInt_abs_le_one u)).2
  have hquad : (7 / 8 : ℝ) ≤ 2 * (ceInt u) ^ 2 + ceInt u + 1 := by
    nlinarith [sq_nonneg (ceInt u + 1 / 4)]
  have hmul : (7 / 8 : ℝ) * (1 - ceInt u) ≤
      (1 - ceInt u) * (2 * (ceInt u) ^ 2 + ceInt u + 1) := by
    have hmul' := mul_le_mul_of_nonneg_left hquad (sub_nonneg.mpr hint_le)
    linarith
  have hid : (1 - ceInt u) * (2 * (ceInt u) ^ 2 + ceInt u + 1) =
      (ceInt u) ^ 2 * (1 - 2 * ceInt u) - 1 ^ 2 * (1 - 2 * 1) := by ring
  linarith

/-- **Counterexample to un-repaired Proposition `imbang`**: without assuming
$\gamma < \hat r_{u^*}$ (or $u^* \in \mathcal S_{u^*,\gamma}(0)$), a strict local minimizer $u^*$
can satisfy lower hemicontinuity of $\mathcal S_{u^*,\gamma}$ at $0$ for some $\gamma > 0$ while
failing to be bang-bang. -/
theorem imbang_counterexample :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 1))) (μ : Measure ℝ) (J : feasibleSet U μ → ℝ),
      StandingAssumption U μ J ∧
      ∃ (uStar : feasibleSet U μ) (γ : ℝ),
        0 < γ ∧ IsStrictLocalMinimizer J uStar ∧
          LowerHemicontinuousAt (localizedSolMap J uStar γ) 0 ∧ ¬ IsBangBang U μ uStar.1 := by
  let uStar : feasibleSet ceU ceMeas :=
    ceConstFeas (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  let uTilde : feasibleSet ceU ceMeas :=
    ceConstFeas (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  refine ⟨ceU, ceMeas, ceCounterObj, ceCounterStandingAssumption, uStar, 2, by norm_num,
    ceUStar_isStrictLocalMinimizer, ?_, ceUStar_not_isBangBang⟩
  have huTilde_dist : ‖uTilde.1 - uStar.1‖ ≤ 2 := by
    rw [ceUTilde_norm_sub uStar, ceInt_const 0 (by norm_num)]
    norm_num
  have huTilde_mem : ∀ ξ : Lp (EuclideanSpace ℝ (Fin 1)) ∞ ceMeas,
      ‖ξ‖ < 7 / 8 → uTilde.1 ∈ localizedSolMap ceCounterObj uStar 2 ξ := by
    intro ξ hξ
    refine mem_localizedSolMap_iff.mpr ⟨uTilde.2, huTilde_dist, fun w _ ↦ ?_⟩
    simp only [perturbedObj_apply]
    have hgap := ceUTilde_obj_gap w
    have hpair : |dualityPairing ξ (w.1 - uTilde.1)| ≤ ‖ξ‖ * ‖uTilde.1 - w.1‖ := by
      simpa only [norm_sub_rev] using abs_dualityPairing_le ξ (w.1 - uTilde.1)
    have hpair' : dualityPairing ξ (w.1 - uTilde.1) ≤ (7 / 8 : ℝ) * ‖uTilde.1 - w.1‖ := by
      have h1 := (abs_le.mp hpair).2
      have h2 : ‖ξ‖ * ‖uTilde.1 - w.1‖ ≤ (7 / 8 : ℝ) * ‖uTilde.1 - w.1‖ :=
        mul_le_mul_of_nonneg_right hξ.le (norm_nonneg _)
      exact h1.trans h2
    rw [dualityPairing_sub_right] at hpair'
    linarith
  have hzero_unique : ∀ u, u ∈ localizedSolMap ceCounterObj uStar 2 0 → u = uTilde.1 := by
    intro u hu
    obtain ⟨huf, -, hopt⟩ := mem_localizedSolMap_iff.mp hu
    have hle := hopt uTilde huTilde_dist
    simp only [perturbedObj_apply, dualityPairing_zero_left, sub_zero] at hle
    have hgap := ceUTilde_obj_gap ⟨u, huf⟩
    have hnorm0 : ‖uTilde.1 - u‖ ≤ 0 := by linarith
    have heq : uTilde.1 - u = 0 := norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
    exact (sub_eq_zero.mp heq).symm
  rw [lowerHemicontinuousAt_iff]
  intro V _ ⟨y, hy0, hyV⟩
  have hy_eq : y = uTilde.1 := hzero_unique y hy0
  rw [hy_eq] at hyV
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Lp _ ∞ ceMeas) (by norm_num :
    (0 : ℝ) < 7 / 8)) fun ξ hξ ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hξ
  exact ⟨uTilde.1, huTilde_mem ξ hξ, hyV⟩

end CounterexampleImbang

end Papers.arxiv_2307_05418

