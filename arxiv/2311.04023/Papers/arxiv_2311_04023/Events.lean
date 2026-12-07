module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Jacob, "Only long edges can erase
   the subcritical annulus-crossing phase of weight-dependent random connection models",
   arXiv:2311.04023, https://arxiv.org/abs/2311.04023. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2311_04023.Model

/-!
# Crossing Events, Long-Edge Events, Mixing, and Critical Intensity

Formalizes the annulus-crossing events $C(r)$ and $G(r, x)$, the long-edge events $L(r, c)$ and
$F(r)$, their Borel measurability, property $H(\lambda, c)$, the mixing hypothesis, and the
critical annulus-crossing intensity $\widehat{\lambda}_c$ from Sections 2–3 of Emmanuel Jacob,
*Only long edges can erase the subcritical annulus-crossing phase of weight-dependent random
connection models* (`arXiv:2311.04023`).

## Main declarations

- `Papers.arxiv_2311_04023.restrictedPathEvent`, `Papers.arxiv_2311_04023.pathEvent`,
  `Papers.arxiv_2311_04023.annulusCrossingEvent`,
  `Papers.arxiv_2311_04023.localCrossingEvent`,
  `Papers.arxiv_2311_04023.localCrossingOriginEvent`,
  `Papers.arxiv_2311_04023.longEdgeEvent`, `Papers.arxiv_2311_04023.shiftedLongEdgeEvent`,
  `Papers.arxiv_2311_04023.badLongEdgeEvent`: crossing and long-edge events with Borel
  measurability (`measurableSet_*`).
- `Papers.arxiv_2311_04023.annulusCrossingProbReal`,
  `Papers.arxiv_2311_04023.localCrossingProbReal`,
  `Papers.arxiv_2311_04023.longEdgeProbReal`,
  `Papers.arxiv_2311_04023.shiftedLongEdgeProbReal`,
  `Papers.arxiv_2311_04023.badLongEdgeProbReal`: real-valued event probabilities under
  $\mathbb{P}_\lambda$.
- `Papers.arxiv_2311_04023.HasLongEdgesAt`, `Papers.arxiv_2311_04023.HasLongEdges`,
  `Papers.arxiv_2311_04023.IsMixing`, `Papers.arxiv_2311_04023.criticalAnnulusIntensity`,
  `Papers.arxiv_2311_04023.criticalAnnulusIntensityInf`: asymptotic criteria and thresholds.

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Sections 2–3, `arXiv:2311.04023v3`):
  - Local annulus-crossing event $G(r, x)$ and $G(r) := G(r, 0)$: `localCrossingEvent`,
    `localCrossingOriginEvent`.
  - Mixing hypothesis `ineq:mixing`: `IsMixing`.
  - Critical annulus-crossing intensity $\widehat{\lambda}_c$: `criticalAnnulusIntensity`,
    `criticalAnnulusIntensityInf`.
  - Long-edge event $L(r, c)$ and property $H(\lambda, c)$: `longEdgeEvent`, `HasLongEdgesAt`,
    `HasLongEdges`.
  - Renormalization events $C(r)$ and $F(r)$: `annulusCrossingEvent`, `badLongEdgeEvent`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Crossing and long-edge events -/

/-- Event that $\mathcal{G}(\xi, U)$ contains a walk from a vertex located in $A$ to a vertex
located in $B$ using only vertices located in $W$. -/
def restrictedPathEvent {d : ℕ} (M : GeneralizedWDRCM d)
    (A B W : Set (EuclideanSpace ℝ (Fin d))) : Set (WDRCMSample d) :=
  {ω | ∃ (x y : ω.1.pts) (w : (connectionGraph M ω).Walk x y),
    x.1.1 ∈ A ∧ y.1.1 ∈ B ∧ ∀ z ∈ w.support, z.1.1 ∈ W}

/-- Definitional expansion of `restrictedPathEvent`. -/
theorem restrictedPathEvent_def {d : ℕ} (M : GeneralizedWDRCM d)
    (A B W : Set (EuclideanSpace ℝ (Fin d))) :
    restrictedPathEvent M A B W =
      {ω | ∃ (x y : ω.1.pts) (w : (connectionGraph M ω).Walk x y),
        x.1.1 ∈ A ∧ y.1.1 ∈ B ∧ ∀ z ∈ w.support, z.1.1 ∈ W} := (rfl)

/-- Event $A \leftrightarrow B$ that $\mathcal{G}(\xi, U)$ contains a path from a vertex
located in $A$ to a vertex located in $B$. -/
def pathEvent {d : ℕ} (M : GeneralizedWDRCM d)
    (A B : Set (EuclideanSpace ℝ (Fin d))) : Set (WDRCMSample d) :=
  {ω | ∃ (x y : ω.1.pts), x.1.1 ∈ A ∧ y.1.1 ∈ B ∧ (connectionGraph M ω).Reachable x y}

/-- Definitional expansion of `pathEvent`. -/
theorem pathEvent_def {d : ℕ} (M : GeneralizedWDRCM d)
    (A B : Set (EuclideanSpace ℝ (Fin d))) :
    pathEvent M A B =
      {ω | ∃ (x y : ω.1.pts), x.1.1 ∈ A ∧ y.1.1 ∈ B ∧ (connectionGraph M ω).Reachable x y} :=
  (rfl)

/-- Equivalence between `restrictedPathEvent M A B univ` and `pathEvent M A B`. -/
theorem restrictedPathEvent_univ_eq {d : ℕ} (M : GeneralizedWDRCM d)
    (A B : Set (EuclideanSpace ℝ (Fin d))) :
    restrictedPathEvent M A B univ = pathEvent M A B := by
  ext ω
  simp only [restrictedPathEvent_def, pathEvent_def, mem_ofPred_eq, mem_univ, implies_true,
    and_true]
  exact ⟨fun ⟨x, y, w, hx, hy⟩ ↦ ⟨x, y, hx, hy, ⟨w⟩⟩,
    fun ⟨x, y, hx, hy, ⟨w⟩⟩ ↦ ⟨x, y, w, hx, hy⟩⟩

/-- Annulus-crossing event $C(r) := \{B(0, r) \leftrightarrow B(0, 2r)^\complement\}$. -/
def annulusCrossingEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) : Set (WDRCMSample d) :=
  pathEvent M (Metric.ball 0 r) (Metric.ball 0 (2 * r))ᶜ

/-- Definitional expansion of `annulusCrossingEvent`. -/
theorem annulusCrossingEvent_def {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) :
    annulusCrossingEvent M r = pathEvent M (Metric.ball 0 r) (Metric.ball 0 (2 * r))ᶜ := (rfl)

/-- Localized annulus-crossing event $G(r, x)$: existence of a path in $\mathcal{G}(\xi, U)$
from $B(x, r)$ to $B(x, 2r)^\complement$ using only vertices in $B(x, 3r)$. -/
def localCrossingEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (WDRCMSample d) :=
  restrictedPathEvent M (Metric.ball x r) (Metric.ball x (2 * r))ᶜ (Metric.ball x (3 * r))

/-- Definitional expansion of `localCrossingEvent`. -/
theorem localCrossingEvent_def {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localCrossingEvent M r x =
      restrictedPathEvent M (Metric.ball x r) (Metric.ball x (2 * r))ᶜ (Metric.ball x (3 * r)) :=
  (rfl)

/-- Origin localized annulus-crossing event $G(r) := G(r, 0)$. -/
def localCrossingOriginEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) : Set (WDRCMSample d) :=
  localCrossingEvent M r 0

/-- Definitional expansion of `localCrossingOriginEvent`. -/
theorem localCrossingOriginEvent_def {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) :
    localCrossingOriginEvent M r = localCrossingEvent M r 0 := (rfl)

/-- Every localized crossing $G(r) = G(r, 0)$ is an unrestricted annulus crossing $C(r)$. -/
theorem localCrossingOriginEvent_subset_annulusCrossingEvent {d : ℕ}
    (M : GeneralizedWDRCM d) (r : ℝ) :
    localCrossingOriginEvent M r ⊆ annulusCrossingEvent M r := by
  rintro ω ⟨x, y, w, hx, hy, _⟩
  exact ⟨x, y, hx, hy, ⟨w⟩⟩

/-- Long-edge event $L(r, c) := \{\exists \mathbf{x} \sim \mathbf{y},\; |x| < r,\;
|y - x| > c r\}$. -/
def longEdgeEvent {d : ℕ} (M : GeneralizedWDRCM d) (r c : ℝ) : Set (WDRCMSample d) :=
  {ω | ∃ (x y : ω.1.pts), (connectionGraph M ω).Adj x y ∧
    x.1.1 ∈ Metric.ball 0 r ∧ c * r < dist y.1.1 x.1.1}

/-- Definitional expansion of `longEdgeEvent`. -/
theorem longEdgeEvent_def {d : ℕ} (M : GeneralizedWDRCM d) (r c : ℝ) :
    longEdgeEvent M r c =
      {ω | ∃ (x y : ω.1.pts), (connectionGraph M ω).Adj x y ∧
        x.1.1 ∈ Metric.ball 0 r ∧ c * r < dist y.1.1 x.1.1} := (rfl)

/-- Shifted long-edge event $\{\exists \mathbf{x} \sim \mathbf{y},\; x \in B(v, r),\;
|y - x| > c r\}$. -/
def shiftedLongEdgeEvent {d : ℕ} (M : GeneralizedWDRCM d)
    (v : EuclideanSpace ℝ (Fin d)) (r c : ℝ) : Set (WDRCMSample d) :=
  {ω | ∃ (x y : ω.1.pts), (connectionGraph M ω).Adj x y ∧
    x.1.1 ∈ Metric.ball v r ∧ c * r < dist y.1.1 x.1.1}

/-- Definitional expansion of `shiftedLongEdgeEvent`. -/
theorem shiftedLongEdgeEvent_def {d : ℕ} (M : GeneralizedWDRCM d)
    (v : EuclideanSpace ℝ (Fin d)) (r c : ℝ) :
    shiftedLongEdgeEvent M v r c =
      {ω | ∃ (x y : ω.1.pts), (connectionGraph M ω).Adj x y ∧
        x.1.1 ∈ Metric.ball v r ∧ c * r < dist y.1.1 x.1.1} := (rfl)

/-- At $v = 0$, `shiftedLongEdgeEvent` coincides with `longEdgeEvent`. -/
@[simp]
theorem shiftedLongEdgeEvent_zero {d : ℕ} (M : GeneralizedWDRCM d) (r c : ℝ) :
    shiftedLongEdgeEvent M 0 r c = longEdgeEvent M r c := (rfl)

/-- Renormalization bad-edge event $F(r) := \{\exists \mathbf{x} \sim \mathbf{y},\;
x \in B(0, 20r),\; |y - x| > r\}$. -/
def badLongEdgeEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) : Set (WDRCMSample d) :=
  {ω | ∃ (x y : ω.1.pts), (connectionGraph M ω).Adj x y ∧
    x.1.1 ∈ Metric.ball 0 (20 * r) ∧ r < dist y.1.1 x.1.1}

/-- Definitional expansion of `badLongEdgeEvent`. -/
theorem badLongEdgeEvent_def {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) :
    badLongEdgeEvent M r =
      {ω | ∃ (x y : ω.1.pts), (connectionGraph M ω).Adj x y ∧
        x.1.1 ∈ Metric.ball 0 (20 * r) ∧ r < dist y.1.1 x.1.1} := (rfl)

/-- Identity $F(r) = L(20r, 1/20)$. -/
theorem badLongEdgeEvent_eq_longEdgeEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) :
    badLongEdgeEvent M r = longEdgeEvent M (20 * r) (1 / 20) := by
  ext ω
  simp only [badLongEdgeEvent_def, longEdgeEvent_def, mem_ofPred_eq]
  have h : (1 / 20 : ℝ) * (20 * r) = r := by ring
  rw [h]

/-! ### 2. Borel measurability of crossing and long-edge events -/

/-- Measurability of the edge-presence predicate between two shell-rank indices `idx₁, idx₂`
on `WDRCMSample d`. -/
private lemma measurableSet_indexedAdj {d : ℕ} (M : GeneralizedWDRCM d)
    (idx₁ idx₂ : ℕ × ℕ) :
    MeasurableSet {ω : WDRCMSample d |
      (ptOfShellRank d idx₁ ω.1).isSome ∧ (ptOfShellRank d idx₂ ω.1).isSome ∧
      idx₁ ≠ idx₂ ∧
      ω.2 s(idx₁, idx₂) < M.p (selPt d idx₁ ω.1) (selPt d idx₂ ω.1)
        ((ω.1.erasePt (selPt d idx₁ ω.1)).erasePt (selPt d idx₂ ω.1))} := by
  have hm1 : MeasurableSet {ω : WDRCMSample d | (ptOfShellRank d idx₁ ω.1).isSome} :=
    (measurableSet_isSome_ptOfShellRank d idx₁).preimage measurable_fst
  have hm2 : MeasurableSet {ω : WDRCMSample d | (ptOfShellRank d idx₂ ω.1).isSome} :=
    (measurableSet_isSome_ptOfShellRank d idx₂).preimage measurable_fst
  have hm_ne : MeasurableSet {ω : WDRCMSample d | idx₁ ≠ idx₂} := MeasurableSet.const _
  have hm_u : Measurable fun ω : WDRCMSample d ↦ ω.2 s(idx₁, idx₂) :=
    (measurable_pi_apply s(idx₁, idx₂)).comp measurable_snd
  have hm_sel1 : Measurable fun ω : WDRCMSample d ↦ selPt d idx₁ ω.1 :=
    (measurable_selPt d idx₁).comp measurable_fst
  have hm_sel2 : Measurable fun ω : WDRCMSample d ↦ selPt d idx₂ ω.1 :=
    (measurable_selPt d idx₂).comp measurable_fst
  have hm_er1 : Measurable fun ω : WDRCMSample d ↦ ω.1.erasePt (selPt d idx₁ ω.1) :=
    measurable_erasePt_pair.comp (hm_sel1.prodMk measurable_fst)
  have hm_er2 : Measurable fun ω : WDRCMSample d ↦
      (ω.1.erasePt (selPt d idx₁ ω.1)).erasePt (selPt d idx₂ ω.1) :=
    measurable_erasePt_pair.comp (hm_sel2.prodMk hm_er1)
  have hm_p : Measurable fun ω : WDRCMSample d ↦
      M.p (selPt d idx₁ ω.1) (selPt d idx₂ ω.1)
        ((ω.1.erasePt (selPt d idx₁ ω.1)).erasePt (selPt d idx₂ ω.1)) :=
    M.measurable_p.comp (hm_sel1.prodMk (hm_sel2.prodMk hm_er2))
  exact hm1.inter (hm2.inter (hm_ne.inter (measurableSet_lt hm_u hm_p)))

/-- Helper identity `(ξ.erasePt x).erasePt y = ξ.eraseSet {x, y}`. -/
private lemma erasePt_erasePt_eq_eraseSet_pair {S : Type*} [Bornology S] (ξ : PointConfig S)
    (x y : S) : (ξ.erasePt x).erasePt y = ξ.eraseSet {x, y} := by
  ext z
  simp only [PointConfig.pts_erasePt, PointConfig.pts_eraseSet, Set.mem_sdiff,
    mem_singleton_iff, mem_insert_iff, not_or]
  tauto

/-- Borel measurability of `restrictedPathEvent M A B W` for Borel sets `A, B, W`. -/
theorem measurableSet_restrictedPathEvent {d : ℕ} (M : GeneralizedWDRCM d)
    {A B W : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : MeasurableSet W) :
    MeasurableSet (restrictedPathEvent M A B W) := by
  let tupleEvent (n : ℕ) (t : Fin (n + 1) → ℕ × ℕ) : Set (WDRCMSample d) :=
    (⋂ j : Fin (n + 1), {ω : WDRCMSample d | (ptOfShellRank d (t j) ω.1).isSome}) ∩
    {ω : WDRCMSample d | (selPt d (t 0) ω.1).1 ∈ A} ∩
    {ω : WDRCMSample d | (selPt d (t (Fin.last n)) ω.1).1 ∈ B} ∩
    (⋂ j : Fin (n + 1), {ω : WDRCMSample d | (selPt d (t j) ω.1).1 ∈ W}) ∩
    (⋂ i : Fin n, {ω : WDRCMSample d |
      (ptOfShellRank d (t i.castSucc) ω.1).isSome ∧ (ptOfShellRank d (t i.succ) ω.1).isSome ∧
      t i.castSucc ≠ t i.succ ∧
      ω.2 s(t i.castSucc, t i.succ) <
        M.p (selPt d (t i.castSucc) ω.1) (selPt d (t i.succ) ω.1)
          ((ω.1.erasePt (selPt d (t i.castSucc) ω.1)).erasePt (selPt d (t i.succ) ω.1))})
  have heq : restrictedPathEvent M A B W =
      ⋃ (n : ℕ) (t : Fin (n + 1) → ℕ × ℕ), tupleEvent n t := by
    ext ω
    simp only [restrictedPathEvent_def, tupleEvent, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      mem_iInter]
    constructor
    · rintro ⟨x, y, w, hxA, hyB, hwW⟩
      let n := w.length
      refine ⟨n, fun j ↦ indexOfPt ω.1 (w.getVert j.1).1, ?_⟩
      have hsome (j : Fin (n + 1)) :
          ptOfShellRank d (indexOfPt ω.1 (w.getVert j.1).1) ω.1 = some (w.getVert j.1).1 :=
        ptOfShellRank_indexOfPt (w.getVert j.1).2
      have hsel (j : Fin (n + 1)) :
          selPt d (indexOfPt ω.1 (w.getVert j.1).1) ω.1 = (w.getVert j.1).1 :=
        selPt_of_ptOfShellRank_eq_some (hsome j)
      have hsel0 : selPt d (indexOfPt ω.1 (w.getVert (0 : Fin (n + 1)).1).1) ω.1 = x.1 := by
        simpa [w.getVert_zero] using hsel 0
      have hlast : w.getVert n = y := w.getVert_length
      have hselL :
          selPt d (indexOfPt ω.1 (w.getVert (Fin.last n).1).1) ω.1 = y.1 := by
        simpa only [Fin.val_last, hlast] using hsel (Fin.last n)
      refine ⟨⟨⟨⟨fun j ↦ Option.isSome_some ▸ congrArg Option.isSome (hsome j), ?_⟩, ?_⟩,
        fun j ↦ ?_⟩, fun i ↦ ?_⟩
      · rwa [hsel0]
      · simpa only [Fin.val_last, hlast] using
          show (selPt d (indexOfPt ω.1 (w.getVert (Fin.last n).1).1) ω.1).1 ∈ B by
            rwa [hselL]
      · rw [hsel j]
        exact hwW _ (w.getVert_mem_support j.1)
      · have hadj := (connectionGraph_adj_iff M ω _ _).mp (w.adj_getVert_succ i.2)
        have h1 : selPt d (indexOfPt ω.1 (w.getVert i.castSucc.1).1) ω.1 =
            (w.getVert i.1).1 := hsel i.castSucc
        have h2 : selPt d (indexOfPt ω.1 (w.getVert i.succ.1).1) ω.1 =
            (w.getVert (i.1 + 1)).1 := hsel i.succ
        refine ⟨Option.isSome_some ▸ congrArg Option.isSome (hsome i.castSucc),
          Option.isSome_some ▸ congrArg Option.isSome (hsome i.succ), ?_, ?_⟩
        · intro heq_idx
          exact hadj.1 (Subtype.ext (injOn_indexOfPt ω.1 (w.getVert i.1).2
            (w.getVert (i.1 + 1)).2 heq_idx))
        · rw [h1, h2, erasePt_erasePt_eq_eraseSet_pair]
          exact hadj.2
    · rintro ⟨n, t, ⟨⟨⟨hsome, ht0⟩, htL⟩, htW⟩, hadj⟩
      have hpt (j : Fin (n + 1)) : ∃ x ∈ ω.1.pts, indexOfPt ω.1 x = t j := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hsome j)
        exact ⟨x, ptOfShellRank_eq_some_iff.mp hx⟩
      let v : Fin (n + 1) → ω.1.pts := fun j ↦ ⟨selPt d (t j) ω.1, by
        obtain ⟨x, hxξ, hxt⟩ := hpt j
        rwa [selPt_of_ptOfShellRank_eq_some (ptOfShellRank_eq_some_iff.mpr ⟨hxξ, hxt⟩)]⟩
      have hv_idx (j : Fin (n + 1)) : indexOfPt ω.1 (v j).1 = t j := by
        obtain ⟨x, hxξ, hxt⟩ := hpt j
        have hs : selPt d (t j) ω.1 = x :=
          selPt_of_ptOfShellRank_eq_some (ptOfShellRank_eq_some_iff.mpr ⟨hxξ, hxt⟩)
        simpa [v, hs] using hxt
      have hadj_v (i : Fin n) : (connectionGraph M ω).Adj (v i.castSucc) (v i.succ) := by
        obtain ⟨_, _, hne, hu⟩ := hadj i
        refine (connectionGraph_adj_iff M ω _ _).mpr ⟨fun heq_v ↦ hne ?_, ?_⟩
        · rw [← hv_idx i.castSucc, ← hv_idx i.succ, congrArg Subtype.val heq_v]
        · simpa [v, hv_idx i.castSucc, hv_idx i.succ, erasePt_erasePt_eq_eraseSet_pair] using hu
      have hex_walk : ∀ (k : ℕ) (hk : k ≤ n),
          ∃ w : (connectionGraph M ω).Walk (v ⟨0, Nat.zero_lt_succ n⟩)
            (v ⟨k, Nat.lt_succ_of_le hk⟩),
            ∀ z ∈ w.support, z.1.1 ∈ W := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz
          exact htW ⟨0, Nat.zero_lt_succ n⟩
        | succ k ih =>
          intro hk
          obtain ⟨w₀, hw₀⟩ := ih (Nat.le_of_succ_le hk)
          let i : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
          refine ⟨w₀.append (SimpleGraph.Walk.cons (hadj_v i) SimpleGraph.Walk.nil),
            fun z hz ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz₀ | rfl
          · exact hw₀ z hz₀
          · exact htW i.succ
      obtain ⟨w, hwW⟩ := hex_walk n le_rfl
      exact ⟨v ⟨0, Nat.zero_lt_succ n⟩, v (Fin.last n), w, ht0, htL, hwW⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun t ↦ ?_
  have hm_some : MeasurableSet (⋂ j : Fin (n + 1),
      {ω : WDRCMSample d | (ptOfShellRank d (t j) ω.1).isSome}) :=
    MeasurableSet.iInter fun j ↦
      (measurableSet_isSome_ptOfShellRank d (t j)).preimage measurable_fst
  have hm_0 : MeasurableSet {ω : WDRCMSample d | (selPt d (t 0) ω.1).1 ∈ A} :=
    hA.preimage (measurable_fst.comp ((measurable_selPt d (t 0)).comp measurable_fst))
  have hm_L : MeasurableSet {ω : WDRCMSample d | (selPt d (t (Fin.last n)) ω.1).1 ∈ B} :=
    hB.preimage (measurable_fst.comp ((measurable_selPt d (t (Fin.last n))).comp measurable_fst))
  have hm_W : MeasurableSet (⋂ j : Fin (n + 1),
      {ω : WDRCMSample d | (selPt d (t j) ω.1).1 ∈ W}) :=
    MeasurableSet.iInter fun j ↦
      hW.preimage (measurable_fst.comp ((measurable_selPt d (t j)).comp measurable_fst))
  have hm_adj : MeasurableSet (⋂ i : Fin n, _) :=
    MeasurableSet.iInter fun i ↦ measurableSet_indexedAdj M (t i.castSucc) (t i.succ)
  exact (((hm_some.inter hm_0).inter hm_L).inter hm_W).inter hm_adj

/-- Borel measurability of `pathEvent M A B` for Borel sets `A, B`. -/
theorem measurableSet_pathEvent {d : ℕ} (M : GeneralizedWDRCM d)
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (pathEvent M A B) := by
  rw [← restrictedPathEvent_univ_eq]
  exact measurableSet_restrictedPathEvent M hA hB MeasurableSet.univ

/-- Borel measurability of the annulus-crossing event $C(r)$. -/
theorem measurableSet_annulusCrossingEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) :
    MeasurableSet (annulusCrossingEvent M r) :=
  measurableSet_pathEvent M measurableSet_ball measurableSet_ball.compl

/-- Borel measurability of the localized annulus-crossing event $G(r, x)$. -/
theorem measurableSet_localCrossingEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (localCrossingEvent M r x) :=
  measurableSet_restrictedPathEvent M measurableSet_ball measurableSet_ball.compl measurableSet_ball

/-- Borel measurability of the origin localized annulus-crossing event $G(r)$. -/
theorem measurableSet_localCrossingOriginEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) :
    MeasurableSet (localCrossingOriginEvent M r) :=
  measurableSet_localCrossingEvent M r 0

/-- Borel measurability of the shifted long-edge event `shiftedLongEdgeEvent M v r c`. -/
theorem measurableSet_shiftedLongEdgeEvent {d : ℕ} (M : GeneralizedWDRCM d)
    (v : EuclideanSpace ℝ (Fin d)) (r c : ℝ) :
    MeasurableSet (shiftedLongEdgeEvent M v r c) := by
  have heq : shiftedLongEdgeEvent M v r c =
      ⋃ (idx₁ : ℕ × ℕ) (idx₂ : ℕ × ℕ),
        {ω : WDRCMSample d | (ptOfShellRank d idx₁ ω.1).isSome ∧
          (ptOfShellRank d idx₂ ω.1).isSome ∧ idx₁ ≠ idx₂ ∧
          ω.2 s(idx₁, idx₂) < M.p (selPt d idx₁ ω.1) (selPt d idx₂ ω.1)
            ((ω.1.erasePt (selPt d idx₁ ω.1)).erasePt (selPt d idx₂ ω.1))} ∩
        {ω : WDRCMSample d | (selPt d idx₁ ω.1).1 ∈ Metric.ball v r} ∩
        {ω : WDRCMSample d | c * r < dist (selPt d idx₂ ω.1).1 (selPt d idx₁ ω.1).1} := by
    ext ω
    simp only [shiftedLongEdgeEvent_def, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨x, y, hadj, hxB, hdist⟩
      have hadj' := (connectionGraph_adj_iff M ω x y).mp hadj
      have hsx := ptOfShellRank_indexOfPt x.2
      have hsy := ptOfShellRank_indexOfPt y.2
      refine ⟨indexOfPt ω.1 x.1, indexOfPt ω.1 y.1,
        ⟨⟨Option.isSome_some ▸ congrArg Option.isSome hsx,
          Option.isSome_some ▸ congrArg Option.isSome hsy,
          fun h ↦ hadj'.1 (Subtype.ext (injOn_indexOfPt ω.1 x.2 y.2 h)),
          by simpa [selPt_of_ptOfShellRank_eq_some hsx, selPt_of_ptOfShellRank_eq_some hsy,
            erasePt_erasePt_eq_eraseSet_pair] using hadj'.2⟩, ?_⟩, ?_⟩
      · simpa [selPt_of_ptOfShellRank_eq_some hsx] using hxB
      · simpa [selPt_of_ptOfShellRank_eq_some hsx, selPt_of_ptOfShellRank_eq_some hsy] using hdist
    · rintro ⟨idx₁, idx₂, ⟨⟨hs1, hs2, hne, hu⟩, hxB⟩, hdist⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs1
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs2
      obtain ⟨hxξ, hxi⟩ := ptOfShellRank_eq_some_iff.mp hx
      obtain ⟨hyξ, hyi⟩ := ptOfShellRank_eq_some_iff.mp hy
      have hsx := selPt_of_ptOfShellRank_eq_some hx
      have hsy := selPt_of_ptOfShellRank_eq_some hy
      refine ⟨⟨x, hxξ⟩, ⟨y, hyξ⟩, (connectionGraph_adj_iff M ω _ _).mpr ⟨fun h ↦ hne ?_, ?_⟩,
        hsx ▸ hxB, hsx ▸ hsy ▸ hdist⟩
      · have hxy : x = y := congrArg Subtype.val h
        rw [← hxi, ← hyi, hxy]
      · simpa [hxi, hyi, hsx, hsy, erasePt_erasePt_eq_eraseSet_pair] using hu
  rw [heq]
  refine MeasurableSet.iUnion fun idx₁ ↦ MeasurableSet.iUnion fun idx₂ ↦ ?_
  have hm_dist : Measurable fun ω : WDRCMSample d ↦
      dist (selPt d idx₂ ω.1).1 (selPt d idx₁ ω.1).1 :=
    (measurable_fst.comp ((measurable_selPt d idx₂).comp measurable_fst)).dist
      (measurable_fst.comp ((measurable_selPt d idx₁).comp measurable_fst))
  exact ((measurableSet_indexedAdj M idx₁ idx₂).inter
    (measurableSet_ball.preimage
      (measurable_fst.comp ((measurable_selPt d idx₁).comp measurable_fst)))).inter
    (measurableSet_Ioi.preimage hm_dist)

/-- Borel measurability of the long-edge event $L(r, c)$. -/
theorem measurableSet_longEdgeEvent {d : ℕ} (M : GeneralizedWDRCM d) (r c : ℝ) :
    MeasurableSet (longEdgeEvent M r c) :=
  measurableSet_shiftedLongEdgeEvent M 0 r c

/-- Borel measurability of the bad-edge event $F(r)$. -/
theorem measurableSet_badLongEdgeEvent {d : ℕ} (M : GeneralizedWDRCM d) (r : ℝ) :
    MeasurableSet (badLongEdgeEvent M r) := by
  rw [badLongEdgeEvent_eq_longEdgeEvent]
  exact measurableSet_longEdgeEvent M (20 * r) (1 / 20)

/-! ### 3. Real-valued event probabilities and asymptotic hypotheses -/

/-- Real-valued probability $\mathbb{P}_\lambda(C(r))$. -/
def annulusCrossingProbReal {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) : ℝ :=
  (wdrcmMeasure d lam).real (annulusCrossingEvent M r)

/-- Definitional expansion of `annulusCrossingProbReal`. -/
theorem annulusCrossingProbReal_def {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) :
    annulusCrossingProbReal M lam r = (wdrcmMeasure d lam).real (annulusCrossingEvent M r) := (rfl)

/-- Nonnegativity of `annulusCrossingProbReal`. -/
theorem annulusCrossingProbReal_nonneg {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) :
    0 ≤ annulusCrossingProbReal M lam r := measureReal_nonneg

/-- Upper bound `annulusCrossingProbReal M lam r ≤ 1`. -/
theorem annulusCrossingProbReal_le_one {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) :
    annulusCrossingProbReal M lam r ≤ 1 := measureReal_le_one

/-- Real-valued probability $\mathbb{P}_\lambda(G(r, x))$. -/
def localCrossingProbReal {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (wdrcmMeasure d lam).real (localCrossingEvent M r x)

/-- Definitional expansion of `localCrossingProbReal`. -/
theorem localCrossingProbReal_def {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localCrossingProbReal M lam r x =
      (wdrcmMeasure d lam).real (localCrossingEvent M r x) := (rfl)

/-- Nonnegativity of `localCrossingProbReal`. -/
theorem localCrossingProbReal_nonneg {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ localCrossingProbReal M lam r x := measureReal_nonneg

/-- Upper bound `localCrossingProbReal M lam r x ≤ 1`. -/
theorem localCrossingProbReal_le_one {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : localCrossingProbReal M lam r x ≤ 1 := measureReal_le_one

/-- Real-valued probability $\mathbb{P}_\lambda(L(r, c))$. -/
def longEdgeProbReal {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r c : ℝ) : ℝ :=
  (wdrcmMeasure d lam).real (longEdgeEvent M r c)

/-- Definitional expansion of `longEdgeProbReal`. -/
theorem longEdgeProbReal_def {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r c : ℝ) :
    longEdgeProbReal M lam r c = (wdrcmMeasure d lam).real (longEdgeEvent M r c) := (rfl)

/-- Nonnegativity of `longEdgeProbReal`. -/
theorem longEdgeProbReal_nonneg {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r c : ℝ) :
    0 ≤ longEdgeProbReal M lam r c := measureReal_nonneg

/-- Upper bound `longEdgeProbReal M lam r c ≤ 1`. -/
theorem longEdgeProbReal_le_one {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r c : ℝ) :
    longEdgeProbReal M lam r c ≤ 1 := measureReal_le_one

/-- Real-valued probability of `shiftedLongEdgeEvent M v r c`. -/
def shiftedLongEdgeProbReal {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    (v : EuclideanSpace ℝ (Fin d)) (r c : ℝ) : ℝ :=
  (wdrcmMeasure d lam).real (shiftedLongEdgeEvent M v r c)

/-- Definitional expansion of `shiftedLongEdgeProbReal`. -/
theorem shiftedLongEdgeProbReal_def {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    (v : EuclideanSpace ℝ (Fin d)) (r c : ℝ) :
    shiftedLongEdgeProbReal M lam v r c =
      (wdrcmMeasure d lam).real (shiftedLongEdgeEvent M v r c) := (rfl)

/-- Real-valued probability $\mathbb{P}_\lambda(F(r))$. -/
def badLongEdgeProbReal {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) : ℝ :=
  (wdrcmMeasure d lam).real (badLongEdgeEvent M r)

/-- Definitional expansion of `badLongEdgeProbReal`. -/
theorem badLongEdgeProbReal_def {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) :
    badLongEdgeProbReal M lam r = (wdrcmMeasure d lam).real (badLongEdgeEvent M r) := (rfl)

/-- Nonnegativity of `badLongEdgeProbReal`. -/
theorem badLongEdgeProbReal_nonneg {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) :
    0 ≤ badLongEdgeProbReal M lam r := measureReal_nonneg

/-- Upper bound `badLongEdgeProbReal M lam r ≤ 1`. -/
theorem badLongEdgeProbReal_le_one {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) :
    badLongEdgeProbReal M lam r ≤ 1 := measureReal_le_one

/-- Identity $\mathbb{P}_\lambda(F(r)) = \mathbb{P}_\lambda(L(20r, 1/20))$. -/
theorem badLongEdgeProbReal_eq_longEdgeProbReal {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    (r : ℝ) :
    badLongEdgeProbReal M lam r = longEdgeProbReal M lam (20 * r) (1 / 20) := by
  rw [badLongEdgeProbReal_def, longEdgeProbReal_def, badLongEdgeEvent_eq_longEdgeEvent]

/-- Inclusion inequality $\mathbb{P}_\lambda(G(r)) \le \mathbb{P}_\lambda(C(r))$. -/
theorem localCrossingOriginProbReal_le_annulusCrossingProbReal {d : ℕ}
    (M : GeneralizedWDRCM d) (lam : ℝ≥0) (r : ℝ) :
    localCrossingProbReal M lam r 0 ≤ annulusCrossingProbReal M lam r :=
  measureReal_mono (localCrossingOriginEvent_subset_annulusCrossingEvent M r)

/-- Property $H(\lambda, c)$: $\limsup_{r \to \infty} \mathbb{P}_\lambda(L(r, c)) > 0$
(Section 3 of `arXiv:2311.04023v3`). -/
def HasLongEdgesAt {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (c : ℝ) : Prop :=
  0 < limsup (fun r : ℝ ↦ longEdgeProbReal M lam r c) atTop

/-- Characterization of `HasLongEdgesAt`. -/
theorem hasLongEdgesAt_iff {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) (c : ℝ) :
    HasLongEdgesAt M lam c ↔
      0 < limsup (fun r : ℝ ↦ longEdgeProbReal M lam r c) atTop := Iff.rfl

/-- Property $H(\lambda) := H(\lambda, 1)$ (Section 3 of `arXiv:2311.04023v3`). -/
def HasLongEdges {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) : Prop :=
  HasLongEdgesAt M lam 1

/-- Characterization of `HasLongEdges`. -/
theorem hasLongEdges_iff {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0) :
    HasLongEdges M lam ↔ HasLongEdgesAt M lam 1 := Iff.rfl

/-- Mixing hypothesis with index $\zeta > 0$ (Equation `ineq:mixing` of `arXiv:2311.04023v3`):
there exists $C_{\mathrm{mix}} > 0$ such that for all $\lambda > 0$, $r > 0$, and $|x| > 6r$,
$|\mathrm{Cov}(\mathbf{1}_{G(r)}, \mathbf{1}_{G(r, x)})| \le C_{\mathrm{mix}} \lambda r^{-\zeta}$.
-/
def IsMixing {d : ℕ} (M : GeneralizedWDRCM d) (zeta : ℝ) : Prop :=
  0 < zeta ∧ ∃ C_mix : ℝ, 0 < C_mix ∧
    ∀ (lam : ℝ≥0), 0 < lam → ∀ (r : ℝ), 0 < r →
      ∀ (x : EuclideanSpace ℝ (Fin d)), 6 * r < ‖x‖ →
        |covariance ((localCrossingOriginEvent M r).indicator (1 : WDRCMSample d → ℝ))
          ((localCrossingEvent M r x).indicator (1 : WDRCMSample d → ℝ))
          (wdrcmMeasure d lam)| ≤ C_mix * (lam : ℝ) * r ^ (-zeta)

/-- Characterization of `IsMixing`. -/
theorem isMixing_iff {d : ℕ} (M : GeneralizedWDRCM d) (zeta : ℝ) :
    IsMixing M zeta ↔
      0 < zeta ∧ ∃ C_mix : ℝ, 0 < C_mix ∧
        ∀ (lam : ℝ≥0), 0 < lam → ∀ (r : ℝ), 0 < r →
          ∀ (x : EuclideanSpace ℝ (Fin d)), 6 * r < ‖x‖ →
            |covariance ((localCrossingOriginEvent M r).indicator (1 : WDRCMSample d → ℝ))
              ((localCrossingEvent M r x).indicator (1 : WDRCMSample d → ℝ))
              (wdrcmMeasure d lam)| ≤ C_mix * (lam : ℝ) * r ^ (-zeta) := Iff.rfl

/-- Critical annulus-crossing intensity $\widehat{\lambda}_c := \sup\{\lambda > 0 :
\mathbb{P}_\lambda(B(0, r) \leftrightarrow B(0, 2r)^\complement) \to 0\}$
(Section 2 of `arXiv:2311.04023v3`). -/
def criticalAnnulusIntensity {d : ℕ} (M : GeneralizedWDRCM d) : ℝ≥0∞ :=
  sSup {t : ℝ≥0∞ | ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) = t ∧
    Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop (nhds 0)}

/-- Definitional expansion of `criticalAnnulusIntensity`. -/
theorem criticalAnnulusIntensity_def {d : ℕ} (M : GeneralizedWDRCM d) :
    criticalAnnulusIntensity M =
      sSup {t : ℝ≥0∞ | ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) = t ∧
        Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop (nhds 0)} := (rfl)

/-- Dual infimum characterization of $\widehat{\lambda}_c$:
$\inf\{\lambda > 0 : \limsup_{r \to \infty} \mathbb{P}_\lambda(C(r)) > 0\}$
(Section 2 of `arXiv:2311.04023v3`). -/
def criticalAnnulusIntensityInf {d : ℕ} (M : GeneralizedWDRCM d) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) = t ∧
    0 < limsup (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop}

/-- Definitional expansion of `criticalAnnulusIntensityInf`. -/
theorem criticalAnnulusIntensityInf_def {d : ℕ} (M : GeneralizedWDRCM d) :
    criticalAnnulusIntensityInf M =
      sInf {t : ℝ≥0∞ | ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) = t ∧
        0 < limsup (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop} := (rfl)

end Papers.arxiv_2311_04023
