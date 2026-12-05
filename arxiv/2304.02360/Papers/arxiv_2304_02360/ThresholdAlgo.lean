module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.Defs
public import Papers.arxiv_2304_02360.CongestProtocol
public import Papers.arxiv_2304_02360.PathBounds
public import Papers.arxiv_2304_02360.C12C14
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Threshold-Based CONGEST Algorithm Combinators

This module builds the reusable randomized CONGEST algorithm framework shared by
**Theorem 2** (`C12C14Algo.lean`, `C10C12Algo.lean`), **Lemma 1** (`SmallCycles.lean`), and
**Theorem 3 & Appendix F** (`IncrementalFamilies.lean`):
* Sequential composition (`seqLocalAlg`, `seqLocalAlgList`) and independent repetition
  (`repeatLocalAlg`) of 1-sided Monte-Carlo local decision protocols (`PMF (V → Bool)`), with
  exact acceptance and rejection probability identities;
* Light-subgraph `color-BFS` (`lightSubgraph`, `lightCyclePhase`) backed by `layeredBFSProtocol`,
  deciding light `2k`-cycles in `O(thresh^{k - 1})` CONGEST rounds;
* Single-source `color-BFS` (`singleSourceTrial`) deciding cycles through a chosen vertex `s` in
  `2k` CONGEST rounds;
* Uniform `(2k + 1)`-coloring conditional expectation lemmas over `goodColoringsFinset`, and the
  generic heavy-cycle threshold search trial (`heavySearchTrial`), together with
  `exists_maxDeg_cycle_copy` and the `n^{1 - 1/k}` round-complexity arithmetic.

## Main results

* `Papers.arxiv_2304_02360.lightCyclePhase_allAccept`,
  `Papers.arxiv_2304_02360.lightCyclePhase_detects_light`,
  `Papers.arxiv_2304_02360.lightCyclePhaseRounds_le`
* `Papers.arxiv_2304_02360.singleSourceTrial_allAccept`,
  `Papers.arxiv_2304_02360.singleSourceTrial_detects`
* `Papers.arxiv_2304_02360.sum_goodColorings_none_neighbors_ge`,
  `Papers.arxiv_2304_02360.sum_goodColorings_coloredNeighbors_le`
* `Papers.arxiv_2304_02360.heavySearchTrial_allAccept`,
  `Papers.arxiv_2304_02360.heavySearchTrial_detects_ge`
-/

public section

namespace Papers.arxiv_2304_02360

open SimpleGraph Finset Cslib.Probability

/-! ### Local Monte-Carlo protocol combinators -/

section LocalCombinators

variable {V : Type*}

/-- Exact probability that all vertices accept equals the point mass at `fun _ ↦ true`. -/
lemma pmf_allAccept_eq_apply_true (p : PMF (V → Bool)) :
    (p.toOuterMeasure {out : V → Bool | ∀ v, out v = true}).toReal =
      (p (fun _ ↦ true)).toReal := by
  have hset : ({out : V → Bool | ∀ v, out v = true} : Set (V → Bool)) = {fun _ ↦ true} := by
    ext out
    simp [funext_iff]
  rw [hset, PMF.toOuterMeasure_apply_singleton]

/-- Exact probability that at least one vertex rejects equals `1 - p (fun _ ↦ true)`. -/
lemma pmf_someReject_eq_one_sub [Finite V] (p : PMF (V → Bool)) :
    (p.toOuterMeasure {out : V → Bool | ∃ v, out v = false}).toReal =
      1 - (p (fun _ ↦ true)).toReal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsum : ∑ out : V → Bool, (p out).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top p _), ENNReal.toReal_one] at h'
    exact h'
  rw [PMF.toOuterMeasure_apply_toReal]
  have hcompl :
      (∑ out : V → Bool, if ∃ v, out v = false then (p out).toReal else 0) +
      (p (fun _ ↦ true)).toReal = ∑ out : V → Bool, (p out).toReal := by
    have hsingle : (p (fun _ ↦ true)).toReal =
        ∑ out : V → Bool, if out = (fun _ ↦ true) then (p out).toReal else 0 := by
      simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun out _ ↦ ?_
    by_cases h : out = fun _ ↦ true
    · simp [h]
    · have hex : ∃ v, out v = false := by
        by_contra hno
        push Not at hno
        apply h; funext v
        cases hv : out v
        · exact absurd hv (hno v)
        · rfl
      simp [h, hex]
  refine Eq.trans (Finset.sum_congr rfl fun out _ ↦ ?_) (by linarith)
  by_cases h : ∃ v, out v = false <;> simp [h]

/-- Sequential composition of two local decision protocols: a vertex accepts iff it accepts
in both protocols. -/
noncomputable def seqLocalAlg (a₁ a₂ : PMF (V → Bool)) : PMF (V → Bool) :=
  a₁.bind fun o₁ ↦ a₂.map fun o₂ v ↦ o₁ v && o₂ v

lemma seqLocalAlg_apply_allTrue (a₁ a₂ : PMF (V → Bool)) :
    (seqLocalAlg a₁ a₂) (fun _ ↦ true) = a₁ (fun _ ↦ true) * a₂ (fun _ ↦ true) := by
  rw [seqLocalAlg, PMF.bind_apply, tsum_eq_single (fun _ ↦ true)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (fun _ ↦ true)]
    · simp
    · intro o₂ ho₂
      have hne : (fun _ ↦ true) ≠ o₂ := ho₂.symm
      simp [hne]
  · intro o₁ ho₁
    have hex : ∃ v, o₁ v = false := by
      by_contra hno; push Not at hno; apply ho₁; funext v
      cases hv : o₁ v
      · exact absurd hv (hno v)
      · rfl
    obtain ⟨v₀, hv₀⟩ := hex
    have hzero : (a₂.map fun o₂ v ↦ o₁ v && o₂ v) (fun _ ↦ true) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro o₂
      have hne : (fun _ ↦ true) ≠ (fun v ↦ o₁ v && o₂ v) := by
        intro h; have hv := congrFun h v₀; simp [hv₀] at hv
      simp [hne]
    rw [hzero, mul_zero]

lemma seqLocalAlg_allAccept_eq_one {a₁ a₂ : PMF (V → Bool)}
    (h₁ : (a₁.toOuterMeasure {out | ∀ v, out v = true}).toReal = 1)
    (h₂ : (a₂.toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) :
    ((seqLocalAlg a₁ a₂).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  rw [pmf_allAccept_eq_apply_true] at h₁ h₂ ⊢
  rw [seqLocalAlg_apply_allTrue, ENNReal.toReal_mul, h₁, h₂, mul_one]

lemma seqLocalAlg_someReject_ge_left [Finite V] (a₁ a₂ : PMF (V → Bool)) :
    (a₁.toOuterMeasure {out | ∃ v, out v = false}).toReal ≤
      ((seqLocalAlg a₁ a₂).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  rw [pmf_someReject_eq_one_sub, pmf_someReject_eq_one_sub, seqLocalAlg_apply_allTrue,
    ENNReal.toReal_mul]
  have hle1 : (a₂ (fun _ ↦ true)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one a₂ _)
  have hnn : 0 ≤ (a₁ (fun _ ↦ true)).toReal := ENNReal.toReal_nonneg
  nlinarith

lemma seqLocalAlg_someReject_ge_right [Finite V] (a₁ a₂ : PMF (V → Bool)) :
    (a₂.toOuterMeasure {out | ∃ v, out v = false}).toReal ≤
      ((seqLocalAlg a₁ a₂).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  rw [pmf_someReject_eq_one_sub, pmf_someReject_eq_one_sub, seqLocalAlg_apply_allTrue,
    ENNReal.toReal_mul]
  have hle1 : (a₁ (fun _ ↦ true)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one a₁ _)
  have hnn : 0 ≤ (a₂ (fun _ ↦ true)).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- Independent `R`-fold repetition of a local decision protocol: each vertex accepts iff it
accepts in all `R` independent trials. -/
noncomputable def repeatLocalAlg [Finite V] (R : ℕ) (trial : PMF (V → Bool)) : PMF (V → Bool) :=
  (PMF.pi (fun _ : Fin R ↦ trial)).map fun xs v ↦ decide (∀ i : Fin R, xs i v = true)

lemma repeatLocalAlg_apply_allTrue [Finite V] (R : ℕ) (trial : PMF (V → Bool)) :
    (repeatLocalAlg R trial) (fun _ ↦ true) = (trial (fun _ ↦ true)) ^ R := by
  rw [repeatLocalAlg, PMF.map_apply, tsum_eq_single (fun _ _ ↦ true)]
  · rw [PMF.pi_apply]; simp
  · intro xs hxs
    have hne : (fun _ ↦ true) ≠ (fun v ↦ decide (∀ i : Fin R, xs i v = true)) := by
      intro h; apply hxs; funext i v
      have hv := congrFun h v
      exact (by simpa using hv.symm : ∀ j : Fin R, xs j v = true) i
    simp [hne]

lemma repeatLocalAlg_allAccept_eq_one [Finite V] {R : ℕ} {trial : PMF (V → Bool)}
    (h : (trial.toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) :
    ((repeatLocalAlg R trial).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  rw [pmf_allAccept_eq_apply_true] at h ⊢
  rw [repeatLocalAlg_apply_allTrue, ENNReal.toReal_pow, h, one_pow]

lemma repeatLocalAlg_someReject_ge_two_thirds [Finite V] {R : ℕ} {trial : PMF (V → Bool)} {q : ℝ}
    (hp : q ≤ (trial.toOuterMeasure {out | ∃ v, out v = false}).toReal)
    (hR : 2 ≤ q * (R : ℝ)) :
    (2 : ℝ) / 3 ≤ ((repeatLocalAlg R trial).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  classical
  let pBool : PMF Bool := trial.map fun out ↦ decide (∃ v, out v = false)
  have hpBool_false : pBool false = trial (fun _ ↦ true) := by
    rw [PMF.map_apply, tsum_eq_single (fun _ ↦ true)]
    · simp
    · intro out hout
      have hex : ∃ v, out v = false := by
        by_contra hno; push Not at hno; apply hout; funext v
        cases hv : out v
        · exact absurd hv (hno v)
        · rfl
      simp [hex]
  have hpBool_true : (pBool true).toReal = 1 - (trial (fun _ ↦ true)).toReal := by
    have h := pBool.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) (PMF.apply_ne_top _ false),
      ENNReal.toReal_one, hpBool_false] at h'
    linarith
  rw [pmf_someReject_eq_one_sub] at hp ⊢
  rw [repeatLocalAlg_apply_allTrue, ENNReal.toReal_pow]
  have hrep := repeatDetect_true_ge_two_thirds (R := R) (p := pBool) (q := q)
    (by rw [hpBool_true]; exact hp) hR
  rw [repeatDetect_true_eq_one_sub_pow, hpBool_true] at hrep
  simpa using hrep

/-- Finite sequence composition of a list of local decision protocols. -/
noncomputable def seqLocalAlgList : List (PMF (V → Bool)) → PMF (V → Bool)
  | [] => PMF.pure (fun _ ↦ true)
  | a :: as => seqLocalAlg a (seqLocalAlgList as)

lemma seqLocalAlgList_allAccept_eq_one {L : List (PMF (V → Bool))}
    (hL : ∀ a ∈ L, (a.toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) :
    ((seqLocalAlgList L).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  induction L with
  | nil =>
    rw [seqLocalAlgList, pmf_allAccept_eq_apply_true, PMF.pure_apply_self, ENNReal.toReal_one]
  | cons a as ih =>
    exact seqLocalAlg_allAccept_eq_one (hL a (by simp))
      (ih fun b hb ↦ hL b (by simp [hb]))

lemma seqLocalAlgList_someReject_ge [Finite V] {L : List (PMF (V → Bool))} {a : PMF (V → Bool)}
    (ha : a ∈ L) :
    (a.toOuterMeasure {out | ∃ v, out v = false}).toReal ≤
      ((seqLocalAlgList L).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  induction L with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hb
    · exact seqLocalAlg_someReject_ge_left _ _
    · exact (ih hb).trans (seqLocalAlg_someReject_ge_right _ _)

end LocalCombinators

/-! ### Concrete CONGEST `color-BFS` output, light-cycle phase, and single-source phase -/

section ColorBFSPhases

variable {V : Type*} [Fintype V]

/-- Local vertex output (`true` = accept, `false` = reject) produced by running two-half
`layeredBFSProtocol` for `color-BFS(k, W, col, T)`. -/
def bfsLocalOutput [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (W : Finset V)
    (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) : V → Bool :=
  fun v ↦ !decide (colorBFSRejectsAt G k W col T v)

lemma bfsLocalOutput_eq_allTrue_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (W : Finset V) (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) :
    bfsLocalOutput G k W col T = (fun _ ↦ true) ↔ ¬ colorBFSDetects G k W col T := by
  simp only [bfsLocalOutput, funext_iff, Bool.not_eq_true', decide_eq_false_iff_not]
  exact not_exists.symm

/-- Spanning subgraph of `G` retaining only edges between light vertices (`deg_G ≤ thresh`). -/
noncomputable def lightSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ IsLight G thresh u ∧ IsLight G thresh v
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _, _⟩ ↦ G.loopless.irrefl _ h⟩

lemma lightSubgraph_adj_iff {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {u v : V} :
    (lightSubgraph G thresh).Adj u v ↔ G.Adj u v ∧ IsLight G thresh u ∧ IsLight G thresh v :=
  Iff.rfl

lemma lightSubgraph_cycleFree {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {m : ℕ}
    (hfree : CycleFree G m) : CycleFree (lightSubgraph G thresh) m := by
  rw [cycleFree_iff_not_hasCycle, hasCycle_iff] at hfree ⊢
  rintro ⟨f⟩
  refine hfree ⟨{ toHom := ⟨f.toHom, fun h ↦ (f.toHom.map_rel h).1⟩, injective' := f.injective }⟩

lemma lightSubgraph_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ)
    [DecidableRel (lightSubgraph G thresh).Adj] (v : V) :
    (lightSubgraph G thresh).degree v ≤ Nat.floor (max 0 thresh) := by
  by_cases hv : IsLight G thresh v
  · have hsub : (lightSubgraph G thresh).neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw.1
    have hdeg : (lightSubgraph G thresh).degree v ≤ G.degree v := by
      simpa only [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hsub
    have hv' : (G.degree v : ℝ) ≤ max 0 thresh :=
      ((isLight_iff).mp hv).trans (le_max_right 0 thresh)
    exact hdeg.trans (Nat.le_floor hv')
  · have hemp : (lightSubgraph G thresh).neighborFinset v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact hv hw.2.1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- One trial of light `2k`-cycle detection: sample uniform `col : V → Fin (2 * k)` and execute
unbounded `color-BFS(k, U)` on `lightSubgraph G thresh`. -/
noncomputable def lightCycleTrial (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) [NeZero (2 * k)] (thresh : ℝ) : PMF (V → Bool) := by
  classical
  let Δ : ℕ := max 2 (Nat.floor (max 0 thresh))
  let U := lightVertices G thresh
  exact (PMF.uniformOfFintype (V → Fin (2 * k))).map fun col ↦
    bfsLocalOutput (lightSubgraph G thresh) k U (liftColor col) (unboundedThresh U.card Δ)

/-- Complete light `2k`-cycle detection phase: `2 * (2 * k) ^ (2 * k)` independent trials of
`lightCycleTrial`. -/
noncomputable def lightCyclePhase (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) [NeZero (2 * k)] (thresh : ℝ) : PMF (V → Bool) :=
  repeatLocalAlg (2 * (2 * k) ^ (2 * k)) (lightCycleTrial G k thresh)

/-- CONGEST round count of `lightCyclePhase` backed by `layeredBFSProtocol`. -/
noncomputable def lightCyclePhaseRounds (k n : ℕ) (thresh : ℝ) : ℕ :=
  2 * (2 * k) ^ (2 * k) *
    (2 * roundStart (unboundedThresh n (max 2 (Nat.floor (max 0 thresh)))) k)

lemma lightCyclePhaseRounds_le {k n : ℕ} (hk : 1 ≤ k) (thresh : ℝ) :
    lightCyclePhaseRounds k n thresh ≤
      8 * (2 * k) ^ (2 * k) * (max 2 (Nat.floor (max 0 thresh))) ^ (k - 1) := by
  have h1 := (unboundedColorBFS_rounds_le k n (max 2 (Nat.floor (max 0 thresh)))).2
  have h2 := sum_pow_le_two_mul_pow_pred
    (Δ := max 2 (Nat.floor (max 0 thresh))) (le_max_left _ _) hk
  unfold lightCyclePhaseRounds
  calc 2 * (2 * k) ^ (2 * k) *
        (2 * roundStart (unboundedThresh n (max 2 (Nat.floor (max 0 thresh)))) k)
      ≤ 2 * (2 * k) ^ (2 * k) * (2 * (2 * (max 2 (Nat.floor (max 0 thresh))) ^ (k - 1))) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left 2 h2))
    _ = 8 * (2 * k) ^ (2 * k) * (max 2 (Nat.floor (max 0 thresh))) ^ (k - 1) := by ring

lemma lightCyclePhase_allAccept {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k) {thresh : ℝ} (hfree : CycleFree G (2 * k)) :
    ((lightCyclePhase G k thresh).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  classical
  refine repeatLocalAlg_allAccept_eq_one ?_
  rw [pmf_allAccept_eq_apply_true]
  have hfreeL := lightSubgraph_cycleFree (thresh := thresh) hfree
  have hmap : lightCycleTrial G k thresh (fun _ ↦ true) = 1 := by
    rw [lightCycleTrial, PMF.map_apply]
    convert (PMF.uniformOfFintype (V → Fin (2 * k))).tsum_coe using 1
    refine tsum_congr fun col ↦ ?_
    have hEq : (fun _ ↦ true) =
        bfsLocalOutput (lightSubgraph G thresh) k (lightVertices G thresh) (liftColor col)
          (unboundedThresh (lightVertices G thresh).card (max 2 (Nat.floor (max 0 thresh)))) :=
      ((bfsLocalOutput_eq_allTrue_iff _ _ _ _ _).mpr
        (not_colorBFSDetects_of_cycleFree hk hfreeL)).symm
    simp only [hEq, ↓reduceIte]
  rw [hmap, ENNReal.toReal_one]

lemma lightCyclePhase_detects_light {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k) {thresh : ℝ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (hlight : IsLightCycle G thresh f) :
    (2 : ℝ) / 3 ≤
      ((lightCyclePhase G k thresh).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  classical
  let Δ : ℕ := max 2 (Nat.floor (max 0 thresh))
  have hlight' : ∀ i, IsLight G thresh (f i) := (isLightCycle_iff).mp hlight
  let fL : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (lightSubgraph G thresh) :=
    { toHom :=
        { toFun := f
          map_rel' := fun {a b} hab ↦ ⟨f.toHom.map_rel hab, hlight' a, hlight' b⟩ }
      injective' := f.injective }
  have hΔ : ∀ v : V, (lightSubgraph G thresh).degree v ≤ Δ := fun v ↦
    (lightSubgraph_degree_le G thresh v).trans (le_max_right _ _)
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = 2 * k := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _
      (show Function.Injective (⇑f) from fun _ _ h ↦ f.injective h), Finset.card_fin]
  let target : V → Fin (2 * k) := fun v ↦
    if h : ∃ j : Fin (2 * k), f j = v then Classical.choose h else ⟨0, by omega⟩
  have htarget : ∀ j : Fin (2 * k), target (f j) = j := fun j ↦ by
    dsimp only [target]
    have hex : ∃ i : Fin (2 * k), f i = f j := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact f.injective (Classical.choose_spec hex)
  have htrial : ((2 * k : ℝ)⁻¹) ^ (2 * k) ≤
      ((lightCycleTrial G k thresh).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
    have hhit := uniformColoring_hit_finset (V := V) (q := 2 * k) S target
    rw [hScard] at hhit
    push_cast at hhit
    rw [← hhit, lightCycleTrial, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun col _ ↦ ?_
    by_cases hcol : col ∈ {c : V → Fin (2 * k) | ∀ v ∈ S, c v = target v}
    · have hwc : ∀ j : Fin (2 * k), liftColor col (fL j) = some j := fun j ↦ by
        rw [liftColor_apply]
        congr 1
        have hmem : f j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        exact (hcol (f j) hmem).trans (htarget j)
      have hdet : colorBFSDetects (lightSubgraph G thresh) k (lightVertices G thresh)
          (liftColor col) (unboundedThresh (lightVertices G thresh).card Δ) :=
        colorBFSDetects_unbounded_of_wellColored_cycle hk hΔ fL
          ((mem_lightVertices_iff).mpr (hlight' ⟨0, by omega⟩)) hwc
      have hex : ∃ v, bfsLocalOutput (lightSubgraph G thresh) k
          (lightVertices G thresh) (liftColor col)
          (unboundedThresh (lightVertices G thresh).card Δ) v = false := by
        obtain ⟨v, hv⟩ := hdet
        exact ⟨v, by simp [bfsLocalOutput, hv]⟩
      dsimp only [Δ] at hex
      simp only [hcol, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred_eq, hex, le_rfl]
    · simp only [hcol, ↓reduceIte]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  refine repeatLocalAlg_someReject_ge_two_thirds htrial ?_
  have hpos : (0 : ℝ) < ((2 * k : ℝ) ^ (2 * k)) := by positivity
  push_cast
  rw [inv_pow]
  have hmul : ((2 * k : ℝ) ^ (2 * k))⁻¹ * (2 * (2 * k : ℝ) ^ (2 * k)) = 2 := by
    field_simp
  linarith

/-- One trial of single-source `color-BFS(k, {s})` (`2k` CONGEST rounds). -/
noncomputable def singleSourceTrial (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) [NeZero (2 * k)] (s : V) : PMF (V → Bool) := by
  classical
  exact (PMF.uniformOfFintype (V → Fin (2 * k))).map fun col ↦
    bfsLocalOutput G k {s} (liftColor col) (unboundedThresh 1 (Fintype.card V))

lemma singleSourceTrial_allAccept {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k) (s : V) (hfree : CycleFree G (2 * k)) :
    ((singleSourceTrial G k s).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  classical
  rw [pmf_allAccept_eq_apply_true]
  have hmap : singleSourceTrial G k s (fun _ ↦ true) = 1 := by
    rw [singleSourceTrial, PMF.map_apply]
    convert (PMF.uniformOfFintype (V → Fin (2 * k))).tsum_coe using 1
    refine tsum_congr fun col ↦ ?_
    have hEq : (fun _ ↦ true) =
        bfsLocalOutput G k {s} (liftColor col) (unboundedThresh 1 (Fintype.card V)) :=
      ((bfsLocalOutput_eq_allTrue_iff _ _ _ _ _).mpr
        (not_colorBFSDetects_of_cycleFree hk hfree)).symm
    simp only [hEq, ↓reduceIte]
  rw [hmap, ENNReal.toReal_one]

lemma singleSourceTrial_detects {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k) {s : V} (hin : InCycle G (2 * k) s) :
    ((2 * k : ℝ)⁻¹) ^ (2 * k) ≤
      ((singleSourceTrial G k s).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  classical
  obtain ⟨f, hf0⟩ := (inCycle_iff_exists_copy_zero (by omega) s).mp hin
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = 2 * k := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _
      (show Function.Injective (⇑f) from fun _ _ h ↦ f.injective h), Finset.card_fin]
  let target : V → Fin (2 * k) := fun v ↦
    if h : ∃ j : Fin (2 * k), f j = v then Classical.choose h else ⟨0, by omega⟩
  have htarget : ∀ j : Fin (2 * k), target (f j) = j := fun j ↦ by
    dsimp only [target]
    have hex : ∃ i : Fin (2 * k), f i = f j := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact f.injective (Classical.choose_spec hex)
  have hhit := uniformColoring_hit_finset (V := V) (q := 2 * k) S target
  rw [hScard] at hhit
  push_cast at hhit
  rw [← hhit, singleSourceTrial, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun col _ ↦ ?_
  by_cases hcol : col ∈ {c : V → Fin (2 * k) | ∀ v ∈ S, c v = target v}
  · have hwc : ∀ j : Fin (2 * k), liftColor col (f j) = some j := fun j ↦ by
      rw [liftColor_apply]
      congr 1
      exact (hcol (f j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).trans (htarget j)
    have hΔ : ∀ v : V, G.degree v ≤ Fintype.card V := fun v ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _
    have hdet := colorBFSDetects_unbounded_of_wellColored_cycle hk hΔ (W := {s}) f
      (Finset.mem_singleton.mpr hf0) hwc
    rw [Finset.card_singleton] at hdet
    have hex : ∃ v, bfsLocalOutput G k {s} (liftColor col)
        (unboundedThresh 1 (Fintype.card V)) v = false := by
      obtain ⟨v, hv⟩ := hdet
      exact ⟨v, by simp [bfsLocalOutput, hv]⟩
    simp only [hcol, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred_eq, hex, le_rfl]
  · simp only [hcol, ↓reduceIte]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

end ColorBFSPhases

/-! ### Cycle orientation and uniform `(2k + 1)`-coloring conditional expectation -/

section UniformColorExpectation

variable {V : Type*} [Fintype V]

/-- Any heavy `2k`-cycle can be cyclically shifted so that `u_0` is heavy and has maximum
degree among all vertices of the cycle. -/
lemma exists_maxDeg_cycle_copy {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {thresh : ℝ} (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (hheavy : IsHeavyCycle G thresh f) :
    ∃ u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G,
      IsHeavy G thresh (u ⟨0, by omega⟩) ∧
      ∀ j : Fin (2 * k), G.degree (u j) ≤ G.degree (u ⟨0, by omega⟩) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hne : (Finset.univ : Finset (Fin (2 * k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ G.degree (f i)) hne
  let u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G :=
    f.comp (cycleGraphShift a).toCopy
  have hu0 : u ⟨0, by omega⟩ = f a := by
    change f (cycleGraphShift a ⟨0, by omega⟩) = f a
    rw [cycleGraphShift_apply]
    congr 1; ext; simp
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (isHeavyCycle_iff).mp hheavy
    rw [isHeavy_iff, hu0]
    have hle : (G.degree (f i) : ℝ) ≤ (G.degree (f a) : ℝ) := by
      exact_mod_cast ha_max i (Finset.mem_univ i)
    exact lt_of_lt_of_le ((isHeavy_iff).mp hi) hle
  · intro j
    rw [hu0]
    exact ha_max (cycleGraphShift a j) (Finset.mem_univ _)

/-- The finset of `(2k + 1)`-colorings that well-color a given `2k`-cycle `u`. -/
def goodColoringsFinset [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G) :
    Finset (V → Option (Fin (2 * k))) :=
  Finset.univ.filter fun col ↦ ∀ j : Fin (2 * k), col (u j) = some j

lemma mem_goodColoringsFinset_iff [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    {col : V → Option (Fin (2 * k))} :
    col ∈ goodColoringsFinset u ↔ ∀ j : Fin (2 * k), col (u j) = some j := by
  simp [goodColoringsFinset]

lemma card_goodColoringsFinset [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G) :
    (goodColoringsFinset u).card = (2 * k + 1) ^ (Fintype.card V - 2 * k) := by
  let S : Finset V := Finset.univ.image u
  have hScard : S.card = 2 * k := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _
      (show Function.Injective (⇑u) from fun _ _ h ↦ u.injective h), Finset.card_fin]
  let target : V → Option (Fin (2 * k)) := fun v ↦
    if h : ∃ j : Fin (2 * k), u j = v then some (Classical.choose h) else none
  have htarget : ∀ j : Fin (2 * k), target (u j) = some j := fun j ↦ by
    dsimp only [target]
    have hex : ∃ i : Fin (2 * k), u i = u j := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact u.injective (Classical.choose_spec hex)
  let e : {col : V → Option (Fin (2 * k)) // ∀ j : Fin (2 * k), col (u j) = some j} ≃
      ({v : V // v ∉ S} → Option (Fin (2 * k))) :=
    { toFun := fun col x ↦ col.1 x.1
      invFun := fun g ↦
        ⟨fun v ↦ if h : v ∈ S then target v else g ⟨v, h⟩, fun j ↦ by
          have hmem : u j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          simp [hmem, htarget j]⟩
      left_inv := fun col ↦ by
        ext v
        by_cases hv : v ∈ S
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          simp [hv, htarget j, col.2 j]
        · simp [hv]
      right_inv := fun g ↦ by ext x; simp [x.2] }
  rw [goodColoringsFinset, ← Fintype.card_subtype, Fintype.card_congr e]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin]
  have hcompl : Fintype.card {v : V // v ∉ S} = Fintype.card V - 2 * k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
  rw [hcompl]

/-- Exact symmetry fiber identity: for any vertex `v ∉ Set.range u` and any color
`c : Option (Fin (2 * k))`, exactly `1 / (2k + 1)` of `goodColoringsFinset u` assign `col v = c`. -/
lemma goodColorings_fiber_card [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    {v : V} (hv : ∀ j : Fin (2 * k), u j ≠ v) (c : Option (Fin (2 * k))) :
    (2 * k + 1) * ((goodColoringsFinset u).filter fun col ↦ col v = c).card =
      (goodColoringsFinset u).card := by
  have hbij : ∀ c' : Option (Fin (2 * k)),
      ((goodColoringsFinset u).filter fun col ↦ col v = c').card =
      ((goodColoringsFinset u).filter fun col ↦ col v = c).card := fun c' ↦ by
    refine Finset.card_bij (fun col _ ↦ Function.update col v c) ?_ ?_ ?_
    · intro col hcol
      simp only [Finset.mem_filter, goodColoringsFinset, Finset.mem_univ, true_and] at hcol ⊢
      refine ⟨fun j ↦ ?_, by simp⟩
      rw [Function.update_of_ne (hv j)]
      exact hcol.1 j
    · intro col₁ h₁ col₂ h₂ hEq
      simp only [Finset.mem_filter] at h₁ h₂
      funext w
      by_cases hw : w = v
      · rw [hw, h₁.2, h₂.2]
      · have h := congrFun hEq w
        simpa [Function.update_of_ne hw] using h
    · intro col hcol
      simp only [Finset.mem_filter, goodColoringsFinset, Finset.mem_univ, true_and] at hcol
      refine ⟨Function.update col v c', ?_, ?_⟩
      · simp only [Finset.mem_filter, goodColoringsFinset, Finset.mem_univ, true_and]
        refine ⟨fun j ↦ ?_, by simp⟩
        rw [Function.update_of_ne (hv j)]
        exact hcol.1 j
      · funext w
        by_cases hw : w = v
        · rw [hw, Function.update_self, hcol.2]
        · simp [Function.update_of_ne hw]
  have hsum : ∑ c' : Option (Fin (2 * k)),
      ((goodColoringsFinset u).filter fun col ↦ col v = c').card =
      (goodColoringsFinset u).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext col
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, exists_and_left,
        exists_eq', and_true]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro col h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← hsum]
  calc (2 * k + 1) * ((goodColoringsFinset u).filter fun col ↦ col v = c).card
      = ∑ _c' : Option (Fin (2 * k)),
          ((goodColoringsFinset u).filter fun col ↦ col v = c).card := by
        simp [Fintype.card_option, Fintype.card_fin]
    _ = ∑ c' : Option (Fin (2 * k)),
          ((goodColoringsFinset u).filter fun col ↦ col v = c').card :=
        Finset.sum_congr rfl fun c' _ ↦ (hbij c').symm

/-- Conditional expectation lower bound on the number of color-`-1` (`none`) neighbors of `u_0`. -/
lemma sum_goodColorings_none_neighbors_ge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G) :
    ((goodColoringsFinset u).card : ℝ) *
        (((G.degree (u ⟨0, by omega⟩) : ℝ) - (2 * k : ℝ)) / (2 * k + 1 : ℝ)) ≤
      ∑ col ∈ goodColoringsFinset u,
        (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) := by
  let S : Finset V := Finset.univ.image u
  let Nout : Finset V := G.neighborFinset (u ⟨0, by omega⟩) \ S
  have hNout_card : G.degree (u ⟨0, by omega⟩) ≤ Nout.card + 2 * k := by
    have hsub : G.neighborFinset (u ⟨0, by omega⟩) ⊆ Nout ∪ S := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    have hS : S.card = 2 * k := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _
        (show Function.Injective (⇑u) from fun _ _ h ↦ u.injective h), Finset.card_fin]
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le Nout S)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hS] at hc
    exact hc
  have hstep1 : ∑ col ∈ goodColoringsFinset u,
        ((Nout.filter fun s ↦ col s = none).card : ℝ) ≤
      ∑ col ∈ goodColoringsFinset u,
        (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) := by
    refine Finset.sum_le_sum fun col _ ↦ ?_
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hswap : (∑ col ∈ goodColoringsFinset u,
        ((Nout.filter fun s ↦ col s = none).card : ℝ)) =
      ∑ s ∈ Nout, (((goodColoringsFinset u).filter fun col ↦ col s = none).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  have heach : ∀ s ∈ Nout,
      (((goodColoringsFinset u).filter fun col ↦ col s = none).card : ℝ) =
        ((goodColoringsFinset u).card : ℝ) / (2 * k + 1 : ℝ) := by
    intro s hs
    have hnot : ∀ j : Fin (2 * k), u j ≠ s := fun j h ↦
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
    have hnat := goodColorings_fiber_card u hnot none
    have hreal : ((2 * k + 1 : ℝ)) *
        (((goodColoringsFinset u).filter fun col ↦ col s = none).card : ℝ) =
        ((goodColoringsFinset u).card : ℝ) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
    rw [eq_div_iff (ne_of_gt hpos), mul_comm]
    exact hreal
  rw [hswap, Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul] at hstep1
  have hNoutR : (G.degree (u ⟨0, by omega⟩) : ℝ) - (2 * k : ℝ) ≤ (Nout.card : ℝ) := by
    have hr : (G.degree (u ⟨0, by omega⟩) : ℝ) ≤ (Nout.card : ℝ) + (2 * k : ℝ) := by
      exact_mod_cast hNout_card
    linarith
  have hpos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
  calc ((goodColoringsFinset u).card : ℝ) *
        (((G.degree (u ⟨0, by omega⟩) : ℝ) - (2 * k : ℝ)) / (2 * k + 1 : ℝ))
      = ((G.degree (u ⟨0, by omega⟩) : ℝ) - (2 * k : ℝ)) *
        (((goodColoringsFinset u).card : ℝ) / (2 * k + 1 : ℝ)) := by ring
    _ ≤ (Nout.card : ℝ) * (((goodColoringsFinset u).card : ℝ) / (2 * k + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hNoutR (div_nonneg hgc_nn (le_of_lt hpos))
    _ ≤ _ := hstep1

/-- Conditional expectation upper bound on the number of color-`c` neighbors of any vertex `w`. -/
lemma sum_goodColorings_coloredNeighbors_le [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ}
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G) (c : Fin (2 * k)) (w : V) :
    ∑ col ∈ goodColoringsFinset u, ((coloredNeighbors G col c w).card : ℝ) ≤
      ((goodColoringsFinset u).card : ℝ) * (1 + (G.degree w : ℝ) / (2 * k + 1 : ℝ)) := by
  let S : Finset V := Finset.univ.image u
  let Nout : Finset V := G.neighborFinset w \ S
  have hsplit : ∀ col ∈ goodColoringsFinset u,
      (coloredNeighbors G col c w).card ≤ 1 + (Nout.filter fun x ↦ col x = some c).card := by
    intro col hcol
    have hwc := (Finset.mem_filter.mp hcol).2
    have hsub : coloredNeighbors G col c w ⊆
        insert (u c) (Nout.filter fun x ↦ col x = some c) := by
      intro x hx
      obtain ⟨hxN, hxc⟩ := (mem_coloredNeighbors_iff).mp hx
      by_cases hxS : x ∈ S
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS
        have hjc : j = c := Option.some.inj ((hwc j).symm.trans hxc)
        subst hjc
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w x).mpr hxN, hxS⟩,
            hxc⟩)
    exact (Finset.card_le_card hsub).trans (by
      have := Finset.card_insert_le (u c) (Nout.filter fun x ↦ col x = some c); omega)
  have hsum1 : ∑ col ∈ goodColoringsFinset u, ((coloredNeighbors G col c w).card : ℝ) ≤
      ∑ col ∈ goodColoringsFinset u, (1 + ((Nout.filter fun x ↦ col x = some c).card : ℝ)) := by
    refine Finset.sum_le_sum fun col hcol ↦ ?_
    exact_mod_cast hsplit col hcol
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
  have hswap : (∑ col ∈ goodColoringsFinset u,
        ((Nout.filter fun x ↦ col x = some c).card : ℝ)) =
      ∑ x ∈ Nout, (((goodColoringsFinset u).filter fun col ↦ col x = some c).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  have heach : ∀ x ∈ Nout,
      (((goodColoringsFinset u).filter fun col ↦ col x = some c).card : ℝ) =
        ((goodColoringsFinset u).card : ℝ) / (2 * k + 1 : ℝ) := by
    intro x hx
    have hnot : ∀ j : Fin (2 * k), u j ≠ x := fun j h ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
    have hnat := goodColorings_fiber_card u hnot (some c)
    have hreal : ((2 * k + 1 : ℝ)) *
        (((goodColoringsFinset u).filter fun col ↦ col x = some c).card : ℝ) =
        ((goodColoringsFinset u).card : ℝ) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
    rw [eq_div_iff (ne_of_gt hpos), mul_comm]
    exact hreal
  rw [hswap, Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul] at hsum1
  have hNle : (Nout.card : ℝ) ≤ (G.degree w : ℝ) := by
    have : Nout.card ≤ G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.sdiff_subset
    exact_mod_cast this
  have hpos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
  have hmul : (Nout.card : ℝ) * (((goodColoringsFinset u).card : ℝ) / (2 * k + 1 : ℝ)) ≤
      (G.degree w : ℝ) * (((goodColoringsFinset u).card : ℝ) / (2 * k + 1 : ℝ)) :=
    mul_le_mul_of_nonneg_right hNle (div_nonneg hgc_nn (le_of_lt hpos))
  calc ∑ col ∈ goodColoringsFinset u, ((coloredNeighbors G col c w).card : ℝ)
      ≤ ((goodColoringsFinset u).card : ℝ) +
          (G.degree w : ℝ) * (((goodColoringsFinset u).card : ℝ) / (2 * k + 1 : ℝ)) := by
        linarith
    _ = ((goodColoringsFinset u).card : ℝ) * (1 + (G.degree w : ℝ) / (2 * k + 1 : ℝ)) := by ring

end UniformColorExpectation

/-! ### Generic heavy-cycle threshold search trial -/

section HeavySearch

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Single trial of heavy `2k`-cycle threshold search: sample a uniform `(2k + 1)`-coloring `col`
and a uniform source vertex `s`, run `extraDetect s` (e.g., `singleSourceTrial`s for the target
cycle lengths), and if `col s = none`, run thresholded `color-BFS(k, heavyNeighbors G thresh s)`
with thresholds `T`. -/
noncomputable def heavySearchTrial [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (thresh : ℝ) (T : ℕ → ℕ) (extraDetect : V → PMF (V → Bool)) :
    PMF (V → Bool) :=
  (PMF.uniformOfFintype ((V → Option (Fin (2 * k))) × V)).bind fun ⟨col, s⟩ ↦
    seqLocalAlg (extraDetect s)
      (PMF.pure (if col s = none then
        bfsLocalOutput G k (heavyNeighbors G thresh s) col T else fun _ ↦ true))

lemma heavySearchTrial_allAccept [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {thresh : ℝ} {T : ℕ → ℕ} {extraDetect : V → PMF (V → Bool)}
    (hfree : CycleFree G (2 * k))
    (hextra : ∀ s : V,
      ((extraDetect s).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) :
    ((heavySearchTrial G k thresh T extraDetect).toOuterMeasure
      {out | ∀ v, out v = true}).toReal = 1 := by
  rw [pmf_allAccept_eq_apply_true]
  have h1 : heavySearchTrial G k thresh T extraDetect (fun _ ↦ true) = 1 := by
    rw [heavySearchTrial, PMF.bind_apply]
    have hinner : ∀ x : (V → Option (Fin (2 * k))) × V,
        seqLocalAlg (extraDetect x.2)
          (PMF.pure (if x.1 x.2 = none then
            bfsLocalOutput G k (heavyNeighbors G thresh x.2) x.1 T else fun _ ↦ true))
          (fun _ ↦ true) = 1 := fun ⟨col, s⟩ ↦ by
      rw [seqLocalAlg_apply_allTrue]
      have hbfs : (if col s = none then
          bfsLocalOutput G k (heavyNeighbors G thresh s) col T else fun _ ↦ true) =
          fun _ ↦ true := by
        split_ifs
        · exact (bfsLocalOutput_eq_allTrue_iff _ _ _ _ _).mpr
            (not_colorBFSDetects_of_cycleFree hk hfree)
        · rfl
      rw [hbfs, PMF.pure_apply_self, mul_one]
      have hs := hextra s
      rw [pmf_allAccept_eq_apply_true] at hs
      exact (ENNReal.toReal_eq_one_iff _).mp hs
    simp only [hinner, mul_one]
    exact (PMF.uniformOfFintype _).tsum_coe
  rw [h1, ENNReal.toReal_one]

/-- Generic detection-probability lower bound for one `heavySearchTrial`: if every
`col ∈ goodColoringsFinset u` has a set `GoodS col` of vertices `s` with `col s = none` such that
either `extraDetect s` rejects with probability `≥ p_extra` or `colorBFSDetects` triggers
deterministically, then `heavySearchTrial` rejects with probability at least
`p_extra * ((2 * k + 1)⁻¹ ^ (2 * k)) * (μ / |V|)`. -/
theorem heavySearchTrial_detects_ge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {thresh : ℝ} {T : ℕ → ℕ} {extraDetect : V → PMF (V → Bool)}
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (GoodS : (V → Option (Fin (2 * k))) → Finset V)
    {p_extra μ : ℝ} (hp_nn : 0 ≤ p_extra) (hp_le1 : p_extra ≤ 1)
    (hgood : ∀ col ∈ goodColoringsFinset u, ∀ s ∈ GoodS col,
      col s = none ∧
      (p_extra ≤ ((extraDetect s).toOuterMeasure {out | ∃ v, out v = false}).toReal ∨
       colorBFSDetects G k (heavyNeighbors G thresh s) col T))
    (hmean : μ * ((goodColoringsFinset u).card : ℝ) ≤
      ∑ col ∈ goodColoringsFinset u, ((GoodS col).card : ℝ)) :
    p_extra * (((2 * k + 1 : ℝ)⁻¹) ^ (2 * k)) * (μ / (Fintype.card V : ℝ)) ≤
      ((heavySearchTrial G k thresh T extraDetect).toOuterMeasure
        {out | ∃ v, out v = false}).toReal := by
  classical
  let Ω := (V → Option (Fin (2 * k))) × V
  let step : Ω → PMF (V → Bool) := fun ⟨col, s⟩ ↦
    seqLocalAlg (extraDetect s)
      (PMF.pure (if col s = none then
        bfsLocalOutput G k (heavyNeighbors G thresh s) col T else fun _ ↦ true))
  have hsum_allTrue :
      (heavySearchTrial G k thresh T extraDetect (fun _ ↦ true)).toReal =
      ∑ ω : Ω, ((Fintype.card Ω : ℝ)⁻¹) * (step ω (fun _ ↦ true)).toReal := by
    rw [heavySearchTrial, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun ω _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum_one : ∑ _ω : Ω, ((Fintype.card Ω : ℝ)⁻¹) = 1 := by
    have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos)]
  have hrej_eq :
      ((heavySearchTrial G k thresh T extraDetect).toOuterMeasure
        {out | ∃ v, out v = false}).toReal =
      ∑ ω : Ω, ((Fintype.card Ω : ℝ)⁻¹) * (1 - (step ω (fun _ ↦ true)).toReal) := by
    rw [pmf_someReject_eq_one_sub, hsum_allTrue]
    have : ∑ ω : Ω, ((Fintype.card Ω : ℝ)⁻¹) * (1 - (step ω (fun _ ↦ true)).toReal) =
        (∑ _ω : Ω, ((Fintype.card Ω : ℝ)⁻¹)) -
        ∑ ω : Ω, ((Fintype.card Ω : ℝ)⁻¹) * (step ω (fun _ ↦ true)).toReal := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [this, hsum_one]
  rw [hrej_eq]
  have hterm_nn : ∀ ω : Ω,
      0 ≤ ((Fintype.card Ω : ℝ)⁻¹) * (1 - (step ω (fun _ ↦ true)).toReal) := by
    intro ω
    have hle1 : (step ω (fun _ ↦ true)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (step ω) _)
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (by linarith)
  have hgood_term : ∀ col ∈ goodColoringsFinset u, ∀ s ∈ GoodS col,
      p_extra ≤ 1 - (step (col, s) (fun _ ↦ true)).toReal := by
    intro col hcol s hs
    obtain ⟨hnone, hcase⟩ := hgood col hcol s hs
    rw [← pmf_someReject_eq_one_sub]
    rcases hcase with hex | hdet
    · exact hex.trans (seqLocalAlg_someReject_ge_left _ _)
    · have hpure : ((PMF.pure (if col s = none then
          bfsLocalOutput G k (heavyNeighbors G thresh s) col T else fun _ ↦ true)).toOuterMeasure
          {out | ∃ v, out v = false}).toReal = 1 := by
        rw [pmf_someReject_eq_one_sub, PMF.pure_apply]
        have hne : (fun _ ↦ true) ≠
            (if col s = none then bfsLocalOutput G k (heavyNeighbors G thresh s) col T
             else fun _ ↦ true) := by
          simp only [hnone, ↓reduceIte]
          intro h
          exact ((bfsLocalOutput_eq_allTrue_iff _ _ _ _ _).mp h.symm) hdet
        simp [hne]
      exact hp_le1.trans (hpure.symm.le.trans (seqLocalAlg_someReject_ge_right _ _))
  let GoodPairs : Finset Ω := (goodColoringsFinset u).sigma GoodS |>.map
    ⟨fun ⟨col, s⟩ ↦ (col, s), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
  have hsub_sum :
      ∑ ω ∈ GoodPairs, ((Fintype.card Ω : ℝ)⁻¹) * (1 - (step ω (fun _ ↦ true)).toReal) ≤
      ∑ ω : Ω, ((Fintype.card Ω : ℝ)⁻¹) * (1 - (step ω (fun _ ↦ true)).toReal) :=
    Finset.sum_le_univ_sum_of_nonneg hterm_nn
  have hgood_sum :
      ∑ ω ∈ GoodPairs, ((Fintype.card Ω : ℝ)⁻¹) * p_extra ≤
      ∑ ω ∈ GoodPairs, ((Fintype.card Ω : ℝ)⁻¹) * (1 - (step ω (fun _ ↦ true)).toReal) := by
    refine Finset.sum_le_sum fun ω hω ↦ ?_
    obtain ⟨⟨col, s⟩, hmem, rfl⟩ := Finset.mem_map.mp hω
    obtain ⟨hcol, hs⟩ := Finset.mem_sigma.mp hmem
    exact mul_le_mul_of_nonneg_left (hgood_term col hcol s hs)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hcard_gp : (GoodPairs.card : ℝ) =
      ∑ col ∈ goodColoringsFinset u, ((GoodS col).card : ℝ) := by
    simp only [GoodPairs, Finset.card_map, Finset.card_sigma, Nat.cast_sum]
  have hcard_Ω : (Fintype.card Ω : ℝ) =
      ((2 * k + 1 : ℝ) ^ Fintype.card V) * (Fintype.card V : ℝ) := by
    simp only [Ω, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, Fintype.card_fin]
    push_cast; rfl
  have hgc_card : ((goodColoringsFinset u).card : ℝ) =
      (2 * k + 1 : ℝ) ^ (Fintype.card V - 2 * k) := by
    rw [card_goodColoringsFinset]; push_cast; rfl
  have h2k_le : 2 * k ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective u (fun _ _ h ↦ u.injective h)
    simpa [Fintype.card_fin] using this
  have hpow_ratio :
      ((goodColoringsFinset u).card : ℝ) * ((Fintype.card Ω : ℝ)⁻¹) =
      (((2 * k + 1 : ℝ)⁻¹) ^ (2 * k)) * ((Fintype.card V : ℝ)⁻¹) := by
    rw [hgc_card, hcard_Ω, inv_pow, mul_inv]
    have hbase : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
    have hV : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hsplit : (2 * k + 1 : ℝ) ^ Fintype.card V =
        (2 * k + 1 : ℝ) ^ (Fintype.card V - 2 * k) * (2 * k + 1 : ℝ) ^ (2 * k) := by
      rw [← pow_add, Nat.sub_add_cancel h2k_le]
    rw [hsplit]
    field_simp
  have hbound : p_extra * (((2 * k + 1 : ℝ)⁻¹) ^ (2 * k)) * (μ / (Fintype.card V : ℝ)) ≤
      ∑ ω ∈ GoodPairs, ((Fintype.card Ω : ℝ)⁻¹) * p_extra := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_gp]
    have hnn : 0 ≤ ((Fintype.card Ω : ℝ)⁻¹) * p_extra :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hp_nn
    calc p_extra * (((2 * k + 1 : ℝ)⁻¹) ^ (2 * k)) * (μ / (Fintype.card V : ℝ))
        = (μ * ((goodColoringsFinset u).card : ℝ)) * (((Fintype.card Ω : ℝ)⁻¹) * p_extra) := by
          rw [div_eq_mul_inv]
          calc p_extra * ((2 * k + 1 : ℝ)⁻¹) ^ (2 * k) * (μ * (Fintype.card V : ℝ)⁻¹)
              = μ * ((((2 * k + 1 : ℝ)⁻¹) ^ (2 * k)) * ((Fintype.card V : ℝ)⁻¹)) * p_extra := by
                ring
            _ = μ * (((goodColoringsFinset u).card : ℝ) * ((Fintype.card Ω : ℝ)⁻¹)) * p_extra := by
                rw [← hpow_ratio]
            _ = (μ * ((goodColoringsFinset u).card : ℝ)) *
                  (((Fintype.card Ω : ℝ)⁻¹) * p_extra) := by ring
      _ ≤ (∑ col ∈ goodColoringsFinset u, ((GoodS col).card : ℝ)) *
            (((Fintype.card Ω : ℝ)⁻¹) * p_extra) :=
          mul_le_mul_of_nonneg_right hmean hnn
  exact hbound.trans (hgood_sum.trans hsub_sum)

omit [Fintype V] [Nonempty V] in
/-- Round-complexity arithmetic helper: for `n ≥ 1` and `k ≥ 2`, both `(n^(1/k))^(k - 1)` and
`n / n^(1/k)` equal `n^(1 - 1/k)`. -/
lemma rpow_sub_inv_identities {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1) = (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) ∧
    (n : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) = (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  · calc (n : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
        = (n : ℝ) ^ (1 : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := (Real.rpow_sub hn_pos _ _).symm

end HeavySearch

end Papers.arxiv_2304_02360
