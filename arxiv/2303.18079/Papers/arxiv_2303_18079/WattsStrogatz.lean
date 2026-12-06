module

/- Source paper attribution (adapted work):
Title: Dispersion entropy: A Measure of Irregularity for Graph Signals
Authors: John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
Source: arXiv:2303.18079 (https://arxiv.org/abs/2303.18079)
Copyright: Copyright © 2023 John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors/licensors do not endorse this formalization or its creators. -/

public import Papers.arxiv_2303_18079.DispersionEntropy
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Regular Ring Lattices and Watts–Strogatz Random Rewiring

Formalization of regular ring lattices and sequential rejection-free Watts–Strogatz random edge
rewiring (forbidding self-loops and duplicate edges), adapted from Fabila-Carrasco, Tan, and
Escudero, *Dispersion entropy: A Measure of Irregularity for Graph Signals* (`arXiv:2303.18079`),
declared inside `namespace Papers.arxiv_2303_18079`.

## Main declarations

- **Regular ring lattices**: `ringLatticeGraph`, `ringLatticeGraph_def`,
  `ringLatticeGraph_eq_circulantGraph`, `ringLatticeGraph_adj`, `ringLatticeGraph_zero`,
  `ringLatticeGraph_one_eq_cycleGraph`, `ringLatticeGraph_mono`,
  `not_isIsolated_ringLatticeGraph`, `ringLatticeGraph_degree`,
  `ringLatticeGraph_isRegularOfDegree`, `ringLatticeGraph_card_edgeFinset`.
- **Watts–Strogatz random rewiring**: `WattsStrogatzSlot`, `wattsStrogatzSlotAdj`,
  `wattsStrogatzSlotList`, `mem_wattsStrogatzSlotList`, `nodup_wattsStrogatzSlotList`,
  `wattsStrogatzRemoveEdge`, `wattsStrogatzValidTargets`, `mem_wattsStrogatzValidTargets`,
  `wattsStrogatzRewireStep`, `wattsStrogatzRewireStep_false`,
  `wattsStrogatzRewireStep_adj_of_valid`, `wattsStrogatzRewireStep_card_edgeFinset_eq`,
  `wattsStrogatzFold`, `wattsStrogatzFold_nil`, `wattsStrogatzFold_cons`,
  `wattsStrogatzGraph`, `wattsStrogatzGraph_def`, `wattsStrogatzGraph_adj`,
  `wattsStrogatzGraph_of_rewire_false`, `wattsStrogatzGraph_card_edgeFinset_eq`,
  `wattsStrogatzMeasure`, `wattsStrogatzMeasure_def`, `isProbabilityMeasure_wattsStrogatzMeasure`,
  `ae_wattsStrogatz_rewire_false_of_zero`, `ae_wattsStrogatzGraph_eq_ringLattice_of_zero`,
  `ae_wattsStrogatzGraph_eq_cycleGraph_of_zero`, `wattsStrogatzTargetMeasure`,
  `wattsStrogatzTargetMeasure_def`, `wattsStrogatzTargetMeasure_eq_uniformOn_univ`,
  `measurePreserving_eval_wattsStrogatzTargetMeasure`, `wattsStrogatzTargetMeasure_real_eval_eq`,
  `integral_eval_wattsStrogatzTargetMeasure`, `wattsStrogatzFullMeasure`,
  `wattsStrogatzFullMeasure_def`, `wattsStrogatzFullMeasure_map_fst`,
  `wattsStrogatzFullMeasure_map_snd`, `wattsStrogatzFullMeasure_real_rewire_and_target`,
  `integral_target_eval_wattsStrogatzFullMeasure`,
  `ae_wattsStrogatzFullMeasure_eq_ringLattice_of_zero`,
  `ae_wattsStrogatzFullMeasure_eq_cycleGraph_of_zero`,
  `integral_graphDispersionEntropy_wattsStrogatzFullMeasure_zero`, `wattsStrogatzBoolPMF`,
  `wattsStrogatzBoolPMF_zero`, `wattsStrogatzBoolPMF_true`, `wattsStrogatzBoolPMF_false`,
  `wattsStrogatzTargetPMF`, `wattsStrogatzTargetPMF_apply_of_mem`,
  `wattsStrogatzTargetPMF_apply_of_notMem`, `wattsStrogatzTargetPMF_self_eq_zero`,
  `wattsStrogatzTargetPMF_adj_eq_zero`, `wattsStrogatzStepPMF`, `wattsStrogatzStepPMF_zero`,
  `wattsStrogatzGraphPMF`, `wattsStrogatzGraphPMF_zero`, `wattsStrogatzGraphMeasure`,
  `isProbabilityMeasure_wattsStrogatzGraphMeasure`, `wattsStrogatzGraphMeasure_zero`,
  `wattsStrogatzGraphMeasure_apply_singleton`,
  `ae_wattsStrogatzGraphMeasure_eq_ringLattice_of_zero`,
  `ae_wattsStrogatzGraphMeasure_eq_cycleGraph_of_zero`,
  `integral_graphDispersionEntropy_wattsStrogatzGraphMeasure_zero`,
  `card_edgeFinset_of_mem_support_wattsStrogatzGraphPMF`,
  `mem_support_wattsStrogatzGraphPMF_of_invariant`.

## Source correspondence

Corresponds to `Dispersion_Entropy_Arxiv.tex` (`arXiv:2303.18079`):
- Lines 266–288 (small-world Watts–Strogatz networks initialized on a regular ring lattice).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_18079

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

private lemma graphDispersionEntropy_congr_eq_ws {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂)
    (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G₁ X m L c = graphDispersionEntropy G₂ X m L c := by
  let e : G₁ ≃g G₂ := ⟨Equiv.refl V, fun {u v} ↦ by rw [h]; rfl⟩
  exact (Iso.graphDispersionEntropy_eq e X m L c).symm

private lemma edgeFinset_card_eq_of_eq {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
  induction e using Sym2.ind with | _ x y =>
  simp only [SimpleGraph.mem_edgeFinset]
  rw [h]

/-! ### 1. Regular Ring Lattices -/

section RingLattice

private lemma fin_sub_val_ne_zero {N : ℕ} {u v : Fin N} (h : u ≠ v) : (u - v).val ≠ 0 := by
  cases N with
  | zero => exact u.elim0
  | succ m => exact fun h0 ↦ h (sub_eq_zero.mp (Fin.ext h0))

/-- Regular ring lattice graph on `Fin N` with half-degree parameter `k`, defined via Mathlib's
canonical `SimpleGraph.circulantGraph` with jumps `{d : Fin N | 1 ≤ d.val ∧ d.val ≤ k}` for
`N ≥ 1` (and `⊥` for `N = 0`). -/
@[expose] def ringLatticeGraph (N k : ℕ) : SimpleGraph (Fin N) :=
  match N with
  | 0 => ⊥
  | m + 1 => SimpleGraph.circulantGraph {d : Fin (m + 1) | 1 ≤ d.val ∧ d.val ≤ k}

/-- Definitional expansion of `Papers.arxiv_2303_18079.ringLatticeGraph`. -/
lemma ringLatticeGraph_def (N k : ℕ) :
    ringLatticeGraph N k =
      match N with
      | 0 => ⊥
      | m + 1 => SimpleGraph.circulantGraph {d : Fin (m + 1) | 1 ≤ d.val ∧ d.val ≤ k} := by rfl

/-- For `NeZero N`, `Papers.arxiv_2303_18079.ringLatticeGraph N k` coincides with Mathlib's
canonical `SimpleGraph.circulantGraph {d : Fin N | 1 ≤ d.val ∧ d.val ≤ k}`. -/
theorem ringLatticeGraph_eq_circulantGraph (N k : ℕ) [NeZero N] :
    ringLatticeGraph N k = SimpleGraph.circulantGraph {d : Fin N | 1 ≤ d.val ∧ d.val ≤ k} := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

/-- Adjacency characterization for `Papers.arxiv_2303_18079.ringLatticeGraph`. -/
@[simp, grind =] theorem ringLatticeGraph_adj (N k : ℕ) (u v : Fin N) :
    (ringLatticeGraph N k).Adj u v ↔ u ≠ v ∧ ((u - v).val ≤ k ∨ (v - u).val ≤ k) := by
  cases N with
  | zero => exact u.elim0
  | succ m =>
    simp only [ringLatticeGraph, SimpleGraph.circulantGraph_adj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨huv, h1 | h2⟩
      · exact ⟨huv, Or.inl h1.2⟩
      · exact ⟨huv, Or.inr h2.2⟩
    · rintro ⟨huv, h1 | h2⟩
      · exact ⟨huv, Or.inl ⟨Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero huv), h1⟩⟩
      · exact ⟨huv, Or.inr ⟨Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero huv.symm), h2⟩⟩

/-- Decidability of adjacency in `Papers.arxiv_2303_18079.ringLatticeGraph`. -/
instance instDecidableRelRingLatticeGraphAdj (N k : ℕ) :
    DecidableRel (ringLatticeGraph N k).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ((u - v).val ≤ k ∨ (v - u).val ≤ k))
    (ringLatticeGraph_adj N k u v).symm

/-- At `k = 0`, `Papers.arxiv_2303_18079.ringLatticeGraph N 0` is the edgeless graph `⊥`. -/
@[simp] theorem ringLatticeGraph_zero (N : ℕ) : ringLatticeGraph N 0 = ⊥ := by
  ext u v; simp only [ringLatticeGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro huv _; have h1 := fin_sub_val_ne_zero huv; have h2 := fin_sub_val_ne_zero huv.symm; omega

/-- At `k = 1` (for `2 ≤ N`), `Papers.arxiv_2303_18079.ringLatticeGraph N 1` equals `cycleGraph
N`. -/
theorem ringLatticeGraph_one_eq_cycleGraph {N : ℕ} (hN : 2 ≤ N) :
    ringLatticeGraph N 1 = SimpleGraph.cycleGraph N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  ext u v; rw [ringLatticeGraph_adj, SimpleGraph.cycleGraph_adj']
  constructor
  · rintro ⟨huv, _⟩; have h1 := fin_sub_val_ne_zero huv; have h2 := fin_sub_val_ne_zero huv.symm
    omega
  · rintro (h | h) <;> [exact ⟨fun heq ↦ by subst heq; simp at h, Or.inl (by omega)⟩;
      exact ⟨fun heq ↦ by subst heq; simp at h, Or.inr (by omega)⟩]

/-- `Papers.arxiv_2303_18079.ringLatticeGraph N` is monotone in the degree parameter `k`. -/
theorem ringLatticeGraph_mono (N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ringLatticeGraph N k₁ ≤ ringLatticeGraph N k₂ := fun u v h ↦ by
  rw [ringLatticeGraph_adj] at h ⊢
  exact ⟨h.1, h.2.imp (fun h1 ↦ h1.trans hk) (fun h2 ↦ h2.trans hk)⟩

/-- For `2 ≤ N` and `1 ≤ k`, `Papers.arxiv_2303_18079.ringLatticeGraph N k` has no isolated
vertices. -/
theorem not_isIsolated_ringLatticeGraph {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) (v : Fin N) :
    ¬ (ringLatticeGraph N k).IsIsolated v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
  refine ⟨v + 1, ringLatticeGraph_mono (m + 2) hk ?_⟩
  rw [ringLatticeGraph_one_eq_cycleGraph hN, SimpleGraph.cycleGraph_adj']; right
  rw [add_sub_cancel_left]; exact Fin.val_one m

/-- For `2 * k < N`, every vertex of `ringLatticeGraph N k` has exact degree `2 * k`. -/
theorem ringLatticeGraph_degree {N k : ℕ} (hNk : 2 * k < N) (v : Fin N) :
    (ringLatticeGraph N k).degree v = 2 * k := by
  cases N with
  | zero => omega
  | succ m =>
    let P : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun x : Fin (m + 1) ↦ 1 ≤ x.val ∧ x.val ≤ k
    let Q : Finset (Fin (m + 1)) := P.image fun x : Fin (m + 1) ↦ -x
    have hmemP : ∀ x : Fin (m + 1), x ∈ P ↔ 1 ≤ x.val ∧ x.val ≤ k := fun x ↦ by simp [P]
    have hmemQ : ∀ x : Fin (m + 1), x ∈ Q ↔ 1 ≤ (-x).val ∧ (-x).val ≤ k := fun x ↦ by
      simp only [Q, Finset.mem_image, hmemP]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, neg_neg]; exact hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
    have hdeg : (ringLatticeGraph (m + 1) k).degree v = (P ∪ Q).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w - v) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset, ringLatticeGraph_adj] at hw
        rw [Finset.mem_union, hmemP, hmemQ, neg_sub]
        have h1 : 1 ≤ (v - w).val := Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero hw.1)
        have h2 : 1 ≤ (w - v).val := Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero hw.1.symm)
        exact hw.2.elim (fun hvw ↦ Or.inr ⟨h1, hvw⟩) (fun hwv ↦ Or.inl ⟨h2, hwv⟩)
      · intro x hx
        refine ⟨v + x, ?_, add_sub_cancel_left v x⟩
        rw [SimpleGraph.mem_neighborFinset, ringLatticeGraph_adj]
        rw [Finset.mem_union, hmemP, hmemQ] at hx
        have hx0 : x ≠ 0 := by rintro rfl; simp at hx
        refine ⟨fun h ↦ hx0 (by simpa using h.symm), ?_⟩
        rw [sub_add_cancel_left, add_sub_cancel_left]
        exact hx.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
    have hPcard : P.card = k := by
      have hcard : P.card = (Finset.Icc 1 k).card :=
        Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ Finset.mem_Icc.mpr ((hmemP x).mp hx))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, by rw [Finset.mem_Icc] at ha; omega⟩,
            (hmemP _).mpr (Finset.mem_Icc.mp ha), rfl⟩)
      rw [hcard, Nat.card_Icc]; omega
    have hQcard : Q.card = k := by rw [Finset.card_image_of_injective _ neg_injective, hPcard]
    have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ ↦ by
      rw [hmemP] at hxP; rw [hmemQ] at hxQ
      have hx0 : x ≠ 0 := fun h ↦ by subst h; simp at hxP
      have hneg : (-x).val = m + 1 - x.val := by simp [Fin.val_neg, hx0]
      omega
    rw [hdeg, Finset.card_union_of_disjoint hdisj, hPcard, hQcard]; omega

/-- For `2 * k < N`, `ringLatticeGraph N k` is `2 * k`-regular. -/
theorem ringLatticeGraph_isRegularOfDegree {N k : ℕ} (hNk : 2 * k < N) :
    (ringLatticeGraph N k).IsRegularOfDegree (2 * k) :=
  fun v ↦ ringLatticeGraph_degree hNk v

/-- For `2 * k < N`, `ringLatticeGraph N k` has `N * k` edges. -/
theorem ringLatticeGraph_card_edgeFinset {N k : ℕ} (hNk : 2 * k < N) :
    (ringLatticeGraph N k).edgeFinset.card = N * k := by
  have hhand := (ringLatticeGraph N k).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin N, (ringLatticeGraph N k).degree v = 2 * (N * k) := by
    simp [ringLatticeGraph_degree hNk]; ring
  omega

end RingLattice

/-! ### 2. Watts–Strogatz Random Rewiring -/

section WattsStrogatz

/-- Canonical clockwise edge slot `(u, step)` in `ringLatticeGraph N k` with `1 ≤ step.val ≤ k`. -/
@[ext] structure WattsStrogatzSlot (N k : ℕ) : Type where
  /-- Source vertex of the ring-lattice edge slot. -/
  u : Fin N
  /-- Clockwise step offset `step` with `1 ≤ step.val ≤ k`. -/
  step : Fin N
  /-- Lower bound `1 ≤ step.val`. -/
  step_ge_one : 1 ≤ step.val
  /-- Upper bound `step.val ≤ k`. -/
  step_le_k : step.val ≤ k

instance instFintypeWattsStrogatzSlot (N k : ℕ) : Fintype (WattsStrogatzSlot N k) :=
  Fintype.ofEquiv {e : Fin N × Fin N // 1 ≤ e.2.val ∧ e.2.val ≤ k}
    { toFun := fun e ↦ ⟨e.1.1, e.1.2, e.2.1, e.2.2⟩
      invFun := fun s ↦ ⟨(s.u, s.step), s.step_ge_one, s.step_le_k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instDecidableEqWattsStrogatzSlot (N k : ℕ) : DecidableEq (WattsStrogatzSlot N k) :=
  fun a b ↦ decidable_of_iff (a.u = b.u ∧ a.step = b.step)
    ⟨fun h ↦ WattsStrogatzSlot.ext h.1 h.2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Directed edge contribution of slot `s` relative to `ringLatticeGraph N k` under rewiring flag
`rewire` and target `target`. -/
@[expose] def wattsStrogatzSlotAdj (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) (s : WattsStrogatzSlot N k) (v : Fin N) : Prop :=
  (ringLatticeGraph N k).Adj s.u (s.u + s.step) ∧
    if rewire s then s.u ≠ target s ∧ v = target s else v = s.u + s.step

/-- Decidability of `Papers.arxiv_2303_18079.wattsStrogatzSlotAdj`. -/
instance instDecidableWattsStrogatzSlotAdj (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) (s : WattsStrogatzSlot N k) (v : Fin N) :
    Decidable (wattsStrogatzSlotAdj N k rewire target s v) := by
  unfold wattsStrogatzSlotAdj
  infer_instance

/-- Canonical Watts–Strogatz enumeration of all clockwise edge slots `(u, step)`, ordered by lap
`step` (`1 ≤ step ≤ k`) and then vertex `u`. -/
@[expose] def wattsStrogatzSlotList (N k : ℕ) : List (WattsStrogatzSlot N k) :=
  match N with
  | 0 => []
  | m + 1 =>
    ((List.finRange (m + 1)).filterMap fun step : Fin (m + 1) ↦
      if h : 1 ≤ step.val ∧ step.val ≤ k then
        some (⟨step, h⟩ : {d : Fin (m + 1) // 1 ≤ d.val ∧ d.val ≤ k})
      else none).flatMap
        fun stepSub ↦
          (List.finRange (m + 1)).map fun u ↦ ⟨u, stepSub.1, stepSub.2.1, stepSub.2.2⟩

/-- Every `WattsStrogatzSlot N k` appears in `wattsStrogatzSlotList N k`. -/
theorem mem_wattsStrogatzSlotList {N k : ℕ} (s : WattsStrogatzSlot N k) :
    s ∈ wattsStrogatzSlotList N k := by
  cases N with
  | zero => exact s.u.elim0
  | succ m =>
    rw [wattsStrogatzSlotList, List.mem_flatMap]
    refine ⟨⟨s.step, s.step_ge_one, s.step_le_k⟩, ?_, ?_⟩
    · rw [List.mem_filterMap]
      refine ⟨s.step, List.mem_finRange s.step, ?_⟩
      simp [s.step_ge_one, s.step_le_k]
    · rw [List.mem_map]
      exact ⟨s.u, List.mem_finRange s.u, rfl⟩

/-- `wattsStrogatzSlotList N k` has no duplicate slots. -/
theorem nodup_wattsStrogatzSlotList (N k : ℕ) : (wattsStrogatzSlotList N k).Nodup := by
  cases N with
  | zero => simp [wattsStrogatzSlotList]
  | succ m =>
    rw [wattsStrogatzSlotList, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro stepSub _
      exact (List.nodup_finRange (m + 1)).map fun u₁ u₂ h ↦ by cases h; rfl
    · refine List.Pairwise.filterMap
        (fun step : Fin (m + 1) ↦
          if h : 1 ≤ step.val ∧ step.val ≤ k then
            some (⟨step, h⟩ : {d : Fin (m + 1) // 1 ≤ d.val ∧ d.val ≤ k})
          else none)
        ?_ (List.nodup_finRange (m + 1))
      intro a b hab
      split_ifs with ha hb
      · intro s₁ h1 s₂ h2 x hx1 hx2
        rcases List.mem_map.mp hx1 with ⟨v₁, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨v₂, _, heq⟩
        cases h1; cases h2
        exact hab (congrArg WattsStrogatzSlot.step heq).symm
      · simp
      · simp
      · simp

/-- Removing the clockwise lattice edge `(s.u, s.u + s.step)` of slot `s` from `G`. -/
@[expose] def wattsStrogatzRemoveEdge {N k : ℕ} (G : SimpleGraph (Fin N))
    (s : WattsStrogatzSlot N k) : SimpleGraph (Fin N) where
  Adj x y := G.Adj x y ∧ ¬ ((x = s.u ∧ y = s.u + s.step) ∨ (x = s.u + s.step ∧ y = s.u))
  symm := ⟨fun _ _ ⟨h, hne⟩ ↦ ⟨h.symm, fun h' ↦ hne (h'.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
    fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.ne_of_adj h rfl⟩

/-- Decidability of adjacency in `wattsStrogatzRemoveEdge`. -/
instance instDecidableRelWattsStrogatzRemoveEdgeAdj {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k) :
    DecidableRel (wattsStrogatzRemoveEdge G s).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Valid Watts–Strogatz rewiring targets for slot `s` in graph `G`: all vertices `v ≠ s.u` not
already adjacent to `s.u` in `G` (forbidding self-loops and duplicate edges). -/
def wattsStrogatzValidTargets {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : WattsStrogatzSlot N k) : Finset (Fin N) :=
  Finset.univ.filter fun v ↦ v ≠ s.u ∧ ¬ G.Adj s.u v

/-- Membership characterization for `wattsStrogatzValidTargets`. -/
@[simp, grind =] theorem mem_wattsStrogatzValidTargets {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k) (v : Fin N) :
    v ∈ wattsStrogatzValidTargets G s ↔ v ≠ s.u ∧ ¬ G.Adj s.u v := by
  simp [wattsStrogatzValidTargets]

/-- Single-slot sequential Watts–Strogatz rewiring step: when `rewire = true`, `v ≠ s.u`, and
`¬ G.Adj s.u v`, disconnects `(s.u, s.u + s.step)` and connects `(s.u, v)`; otherwise leaves `G`
unchanged. -/
@[expose] def wattsStrogatzRewireStep {N k : ℕ} (G : SimpleGraph (Fin N))
    (s : WattsStrogatzSlot N k) (rewire : Bool) (v : Fin N) : SimpleGraph (Fin N) where
  Adj x y :=
    ((rewire = true ∧ v ≠ s.u ∧ ¬ G.Adj s.u v) ∧
      ((wattsStrogatzRemoveEdge G s).Adj x y ∨
        (x = s.u ∧ y = v) ∨ (x = v ∧ y = s.u))) ∨
    (¬ (rewire = true ∧ v ≠ s.u ∧ ¬ G.Adj s.u v) ∧ G.Adj x y)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hc, h1 | h2 | h3⟩ | ⟨hnc, hadj⟩
    · exact Or.inl ⟨hc, Or.inl h1.symm⟩
    · exact Or.inl ⟨hc, Or.inr (Or.inr ⟨h2.2, h2.1⟩)⟩
    · exact Or.inl ⟨hc, Or.inr (Or.inl ⟨h3.2, h3.1⟩)⟩
    · exact Or.inr ⟨hnc, hadj.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hc, h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, hadj⟩
    · exact (wattsStrogatzRemoveEdge G s).ne_of_adj h1 rfl
    · exact hc.2.1 rfl
    · exact hc.2.1 rfl
    · exact G.ne_of_adj hadj rfl⟩

/-- Decidability of adjacency in `wattsStrogatzRewireStep`. -/
instance instDecidableRelWattsStrogatzRewireStepAdj {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k) (rewire : Bool) (v : Fin N) :
    DecidableRel (wattsStrogatzRewireStep G s rewire v).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- When `rewire = false`, `wattsStrogatzRewireStep` leaves `G` unchanged. -/
@[simp] theorem wattsStrogatzRewireStep_false {N k : ℕ} (G : SimpleGraph (Fin N))
    (s : WattsStrogatzSlot N k) (v : Fin N) :
    wattsStrogatzRewireStep G s false v = G := by
  cases s
  ext x y
  simp [wattsStrogatzRewireStep]

/-- When `v` is a valid target (`v ≠ s.u ∧ ¬ G.Adj s.u v`) and `rewire = true`,
`wattsStrogatzRewireStep` removes `s(s.u, s.u + s.step)` and inserts `s(s.u, v)`. -/
theorem wattsStrogatzRewireStep_adj_of_valid {N k : ℕ} {G : SimpleGraph (Fin N)}
    {s : WattsStrogatzSlot N k} {v : Fin N} (hv1 : v ≠ s.u) (hv2 : ¬ G.Adj s.u v) (x y : Fin N) :
    (wattsStrogatzRewireStep G s true v).Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = s.u ∧ y = s.u + s.step) ∨ (x = s.u + s.step ∧ y = s.u))) ∨
        (x = s.u ∧ y = v) ∨ (x = v ∧ y = s.u) := by
  simp [wattsStrogatzRewireStep, wattsStrogatzRemoveEdge, hv1, hv2]

private lemma wattsStrogatzRewireStep_edgeFinset_of_valid {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k) {v : Fin N} (hv1 : v ≠ s.u)
    (hv2 : ¬ G.Adj s.u v) :
    (wattsStrogatzRewireStep G s true v).edgeFinset =
      insert s(s.u, v) (G.edgeFinset.erase s(s.u, s.u + s.step)) := by
  ext e
  induction e using Sym2.ind with | _ x y =>
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase,
    SimpleGraph.mem_edgeSet, wattsStrogatzRewireStep_adj_of_valid hv1 hv2, ne_eq, Sym2.eq_iff]
  tauto

/-- When `G.Adj s.u (s.u + s.step)` and `v ≠ s.u` with `¬ G.Adj s.u v`, a single rewiring step
strictly preserves the number of edges in `G`. -/
theorem wattsStrogatzRewireStep_card_edgeFinset_eq {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k) (hadj : G.Adj s.u (s.u + s.step))
    (rewire : Bool) (v : Fin N) :
    (wattsStrogatzRewireStep G s rewire v).edgeFinset.card = G.edgeFinset.card := by
  by_cases hcond : rewire = true ∧ v ≠ s.u ∧ ¬ G.Adj s.u v
  · rcases hcond with ⟨rfl, hv1, hv2⟩
    rw [wattsStrogatzRewireStep_edgeFinset_of_valid G s hv1 hv2]
    have hmem : s(s.u, s.u + s.step) ∈ G.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr hadj
    have hnot : s(s.u, v) ∉ G.edgeFinset.erase s(s.u, s.u + s.step) := fun h ↦
      hv2 (SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase h))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem]
    have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · exact edgeFinset_card_eq_of_eq (by ext x y; simp [wattsStrogatzRewireStep, hcond])

/-- Sequential fold applying `wattsStrogatzRewireStep` across a list of slots `l`. -/
@[expose] def wattsStrogatzFold {N k : ℕ} (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) :
    List (WattsStrogatzSlot N k) → SimpleGraph (Fin N) → SimpleGraph (Fin N)
  | [], G => G
  | s :: l, G =>
    wattsStrogatzFold rewire target l (wattsStrogatzRewireStep G s (rewire s) (target s))

/-- Base reduction lemma for `wattsStrogatzFold` on `[]`. -/
@[simp] theorem wattsStrogatzFold_nil {N k : ℕ} (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) (G : SimpleGraph (Fin N)) :
    wattsStrogatzFold rewire target [] G = G := rfl

/-- Step reduction lemma for `wattsStrogatzFold` on `s :: l`. -/
@[simp] theorem wattsStrogatzFold_cons {N k : ℕ} (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) (s : WattsStrogatzSlot N k)
    (l : List (WattsStrogatzSlot N k)) (G : SimpleGraph (Fin N)) :
    wattsStrogatzFold rewire target (s :: l) G =
      wattsStrogatzFold rewire target l (wattsStrogatzRewireStep G s (rewire s) (target s)) := rfl

/-- Constructive decidability of adjacency in `wattsStrogatzFold`. -/
instance instDecidableRelWattsStrogatzFoldAdj {N k : ℕ}
    (rewire : WattsStrogatzSlot N k → Bool) (target : WattsStrogatzSlot N k → Fin N)
    (l : List (WattsStrogatzSlot N k)) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    DecidableRel (wattsStrogatzFold rewire target l G).Adj :=
  match l with
  | [] => ‹DecidableRel G.Adj›
  | s :: l =>
    let _ := instDecidableRelWattsStrogatzRewireStepAdj G s (rewire s) (target s)
    instDecidableRelWattsStrogatzFoldAdj rewire target l _

/-- Sequential Watts–Strogatz small-world graph obtained from `ringLatticeGraph N k` by processing
the clockwise slots `wattsStrogatzSlotList N k` in order, rewiring each flagged slot `s` to
`target s` whenever `target s ≠ s.u` and `target s` is not already adjacent to `s.u`. -/
@[expose] def wattsStrogatzGraph (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) : SimpleGraph (Fin N) :=
  wattsStrogatzFold rewire target (wattsStrogatzSlotList N k) (ringLatticeGraph N k)

/-- Definitional expansion of `Papers.arxiv_2303_18079.wattsStrogatzGraph`. -/
lemma wattsStrogatzGraph_def (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) :
    wattsStrogatzGraph N k rewire target =
      wattsStrogatzFold rewire target (wattsStrogatzSlotList N k) (ringLatticeGraph N k) := rfl

/-- Adjacency characterization for `Papers.arxiv_2303_18079.wattsStrogatzGraph`. -/
@[simp, grind =] theorem wattsStrogatzGraph_adj (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) (u v : Fin N) :
    (wattsStrogatzGraph N k rewire target).Adj u v ↔
      (wattsStrogatzFold rewire target (wattsStrogatzSlotList N k) (ringLatticeGraph N k)).Adj
        u v :=
  Iff.rfl

/-- Decidability of adjacency in `Papers.arxiv_2303_18079.wattsStrogatzGraph`. -/
instance instDecidableRelWattsStrogatzGraphAdj (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) :
    DecidableRel (wattsStrogatzGraph N k rewire target).Adj :=
  instDecidableRelWattsStrogatzFoldAdj rewire target (wattsStrogatzSlotList N k)
    (ringLatticeGraph N k)

private lemma wattsStrogatzFold_of_rewire_false {N k : ℕ}
    (target : WattsStrogatzSlot N k → Fin N) (l : List (WattsStrogatzSlot N k))
    (G : SimpleGraph (Fin N)) :
    wattsStrogatzFold (fun _ ↦ false) target l G = G := by
  induction l generalizing G with
  | nil => rfl
  | cons s l ih => simp [ih]

/-- With all rewiring flags set to `false`, `wattsStrogatzGraph` recovers `ringLatticeGraph N k`. -/
theorem wattsStrogatzGraph_of_rewire_false (N k : ℕ) (target : WattsStrogatzSlot N k → Fin N) :
    wattsStrogatzGraph N k (fun _ ↦ false) target = ringLatticeGraph N k :=
  wattsStrogatzFold_of_rewire_false target (wattsStrogatzSlotList N k) (ringLatticeGraph N k)

private lemma wattsStrogatzSlot_edge_inj {N k : ℕ} (hNk : 2 * k < N)
    {s₁ s₂ : WattsStrogatzSlot N k}
    (heq : s(s₁.u, s₁.u + s₁.step) = s(s₂.u, s₂.u + s₂.step)) :
    s₁ = s₂ := by
  cases N with
  | zero => omega
  | succ m =>
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hs⟩ | ⟨h1, h2⟩
    · have hu' : s₁.u = s₂.u := hu
      rw [hu'] at hs
      exact WattsStrogatzSlot.ext hu (add_left_cancel hs)
    · exfalso
      have hsum : s₁.step + s₂.step = 0 := by
        rw [h1] at h2
        have h' : s₂.u + (s₁.step + s₂.step) = s₂.u + 0 := by
          calc s₂.u + (s₁.step + s₂.step) = (s₂.u + s₂.step) + s₁.step := by abel
            _ = s₂.u := h2
            _ = s₂.u + 0 := (add_zero _).symm
        exact add_left_cancel h'
      have hval1 : 1 ≤ s₁.step.val := s₁.step_ge_one
      have hval2 : 1 ≤ s₂.step.val := s₂.step_ge_one
      have hk1 : s₁.step.val ≤ k := s₁.step_le_k
      have hk2 : s₂.step.val ≤ k := s₂.step_le_k
      have h0 : (s₁.step + s₂.step).val = 0 := congrArg Fin.val hsum
      rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)] at h0
      omega

private lemma ringLatticeGraph_adj_slot {N k : ℕ} (hNk : 2 * k < N) (s : WattsStrogatzSlot N k) :
    (ringLatticeGraph N k).Adj s.u (s.u + s.step) := by
  cases N with
  | zero => omega
  | succ m =>
    rw [ringLatticeGraph_adj]
    have hs1 : 1 ≤ s.step.val := s.step_ge_one
    have hsk : s.step.val ≤ k := s.step_le_k
    have hne : s.u ≠ s.u + s.step := by
      intro h
      have h0 : s.step = 0 := add_left_cancel (a := s.u) (by simpa using h.symm)
      have hv : s.step.val = 0 := by simpa using congrArg Fin.val h0
      omega
    refine ⟨hne, Or.inr ?_⟩
    rw [add_sub_cancel_left]
    exact hsk

private lemma wattsStrogatzRewireStep_preserves_other_slot {N k : ℕ} (hNk : 2 * k < N)
    {G : SimpleGraph (Fin N)} {s s' : WattsStrogatzSlot N k} (hne : s' ≠ s)
    (hadj : G.Adj s'.u (s'.u + s'.step)) (rewire : Bool) (v : Fin N) :
    (wattsStrogatzRewireStep G s rewire v).Adj s'.u (s'.u + s'.step) := by
  have hsym : s(s'.u, s'.u + s'.step) ≠ s(s.u, s.u + s.step) :=
    fun h ↦ hne (wattsStrogatzSlot_edge_inj hNk h)
  rw [ne_eq, Sym2.eq_iff, not_or] at hsym
  by_cases hcond : rewire = true ∧ v ≠ s.u ∧ ¬ G.Adj s.u v
  · left
    refine ⟨hcond, Or.inl ⟨hadj, fun hpair ↦ ?_⟩⟩
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsym.1 ⟨h1, h2⟩
    · exact hsym.2 ⟨h1, h2⟩
  · exact Or.inr ⟨hcond, hadj⟩

private lemma wattsStrogatzFold_card_edgeFinset_eq {N k : ℕ} (hNk : 2 * k < N)
    (rewire : WattsStrogatzSlot N k → Bool) (target : WattsStrogatzSlot N k → Fin N)
    (l : List (WattsStrogatzSlot N k)) (hl : l.Nodup)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hslots : ∀ s ∈ l, G.Adj s.u (s.u + s.step)) :
    (wattsStrogatzFold rewire target l G).edgeFinset.card = G.edgeFinset.card := by
  classical
  induction l generalizing G with
  | nil => exact edgeFinset_card_eq_of_eq (wattsStrogatzFold_nil rewire target G)
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    have hadj : G.Adj s.u (s.u + s.step) := hslots s List.mem_cons_self
    have hslots' : ∀ s' ∈ l,
        (wattsStrogatzRewireStep G s (rewire s) (target s)).Adj s'.u (s'.u + s'.step) := by
      intro s' hs'
      have hne : s' ≠ s := fun h ↦ hl.1 (by subst h; exact hs')
      exact wattsStrogatzRewireStep_preserves_other_slot hNk hne
        (hslots s' (List.mem_cons_of_mem s hs')) (rewire s) (target s)
    rw [edgeFinset_card_eq_of_eq (wattsStrogatzFold_cons rewire target s l G),
      ih hl.2 _ hslots',
      wattsStrogatzRewireStep_card_edgeFinset_eq G s hadj (rewire s) (target s)]

/-- For `2 * k < N`, `wattsStrogatzGraph N k rewire target` has exact edge count `N * k` (zero
self-loops and zero dropped or collapsed duplicate edges). -/
theorem wattsStrogatzGraph_card_edgeFinset_eq {N k : ℕ} (hNk : 2 * k < N)
    (rewire : WattsStrogatzSlot N k → Bool) (target : WattsStrogatzSlot N k → Fin N) :
    (wattsStrogatzGraph N k rewire target).edgeFinset.card = N * k := by
  rw [edgeFinset_card_eq_of_eq (wattsStrogatzGraph_def N k rewire target),
    wattsStrogatzFold_card_edgeFinset_eq hNk rewire target (wattsStrogatzSlotList N k)
      (nodup_wattsStrogatzSlotList N k) (ringLatticeGraph N k)
      (fun s _ ↦ ringLatticeGraph_adj_slot hNk s),
    ringLatticeGraph_card_edgeFinset hNk]

/-- Product Bernoulli measure on Watts–Strogatz rewiring flags with probability `p : I`. -/
@[expose] noncomputable def wattsStrogatzMeasure (N k : ℕ) (p : I) :
    Measure (WattsStrogatzSlot N k → Bool) :=
  Measure.pi fun _ : WattsStrogatzSlot N k ↦ bernoulliMeasure true false p

/-- Definitional expansion of `Papers.arxiv_2303_18079.wattsStrogatzMeasure`. -/
lemma wattsStrogatzMeasure_def (N k : ℕ) (p : I) :
    wattsStrogatzMeasure N k p =
      Measure.pi fun _ : WattsStrogatzSlot N k ↦ bernoulliMeasure true false p := rfl

/-- `Papers.arxiv_2303_18079.wattsStrogatzMeasure N k p` is a probability measure. -/
instance isProbabilityMeasure_wattsStrogatzMeasure (N k : ℕ) (p : I) :
    IsProbabilityMeasure (wattsStrogatzMeasure N k p) := by
  rw [wattsStrogatzMeasure_def]; infer_instance

/-- At `p = 0`, almost surely under `wattsStrogatzMeasure N k 0`, no slot is rewired. -/
theorem ae_wattsStrogatz_rewire_false_of_zero (N k : ℕ) :
    ∀ᵐ rewire ∂wattsStrogatzMeasure N k 0, ∀ s : WattsStrogatzSlot N k, rewire s = false := by
  rw [wattsStrogatzMeasure_def, ae_all_iff]
  intro s
  refine (measurePreserving_eval
    (fun _ : WattsStrogatzSlot N k ↦ bernoulliMeasure true false 0) s).quasiMeasurePreserving.ae
    (p := fun b ↦ b = false) ?_
  rw [bernoulliMeasure_zero true false, ae_dirac_iff (measurableSet_singleton false)]

/-- At `p = 0`, `wattsStrogatzGraph` almost surely coincides with `ringLatticeGraph N k`. -/
theorem ae_wattsStrogatzGraph_eq_ringLattice_of_zero (N k : ℕ)
    (target : WattsStrogatzSlot N k → Fin N) :
    ∀ᵐ rewire ∂wattsStrogatzMeasure N k 0,
      wattsStrogatzGraph N k rewire target = ringLatticeGraph N k := by
  filter_upwards [ae_wattsStrogatz_rewire_false_of_zero N k] with rewire hrewire
  have hfun : rewire = fun _ ↦ false := funext hrewire
  rw [hfun, wattsStrogatzGraph_of_rewire_false]

/-- At `p = 0` and `k = 1` (`2 ≤ N`), `wattsStrogatzGraph` almost surely recovers
`SimpleGraph.cycleGraph N`. -/
theorem ae_wattsStrogatzGraph_eq_cycleGraph_of_zero {N : ℕ} (hN : 2 ≤ N)
    (target : WattsStrogatzSlot N 1 → Fin N) :
    ∀ᵐ rewire ∂wattsStrogatzMeasure N 1 0,
      wattsStrogatzGraph N 1 rewire target = SimpleGraph.cycleGraph N := by
  filter_upwards [ae_wattsStrogatzGraph_eq_ringLattice_of_zero N 1 target] with rewire hrewire
  rw [hrewire, ringLatticeGraph_one_eq_cycleGraph hN]

/-- Product uniform probability measure on Watts–Strogatz rewiring target assignments
`WattsStrogatzSlot N k → Fin N`: each slot independently draws a uniformly chosen vertex in
`Fin N` (serving as the uniform prior over candidate target tables for deterministic
`wattsStrogatzGraph`, while `wattsStrogatzTargetPMF` / `wattsStrogatzGraphMeasure` sample only
valid non-self-loop, non-duplicate targets). -/
noncomputable def wattsStrogatzTargetMeasure (N k : ℕ) :
    Measure (WattsStrogatzSlot N k → Fin N) :=
  Measure.pi fun _ : WattsStrogatzSlot N k ↦ uniformOn (Set.univ : Set (Fin N))

/-- Definitional expansion of `Papers.arxiv_2303_18079.wattsStrogatzTargetMeasure`. -/
lemma wattsStrogatzTargetMeasure_def (N k : ℕ) :
    wattsStrogatzTargetMeasure N k =
      Measure.pi fun _ : WattsStrogatzSlot N k ↦ uniformOn (Set.univ : Set (Fin N)) := by rfl

/-- `wattsStrogatzTargetMeasure N k` coincides with the uniform measure on all target assignments
`WattsStrogatzSlot N k → Fin N`. -/
theorem wattsStrogatzTargetMeasure_eq_uniformOn_univ (N k : ℕ) :
    wattsStrogatzTargetMeasure N k =
      uniformOn (Set.univ : Set (WattsStrogatzSlot N k → Fin N)) := by
  rw [wattsStrogatzTargetMeasure_def, ← uniformOn_pi]; simp

/-- For `NeZero N`, `wattsStrogatzTargetMeasure N k` is a probability measure. -/
instance isProbabilityMeasure_wattsStrogatzTargetMeasure (N k : ℕ) [NeZero N] :
    IsProbabilityMeasure (wattsStrogatzTargetMeasure N k) := by
  rw [wattsStrogatzTargetMeasure_def]; infer_instance

/-- Evaluating a random target assignment at slot `s` preserves the uniform measure on `Fin N`. -/
theorem measurePreserving_eval_wattsStrogatzTargetMeasure (N k : ℕ) [NeZero N]
    (s : WattsStrogatzSlot N k) :
    MeasurePreserving (fun target : WattsStrogatzSlot N k → Fin N ↦ target s)
      (wattsStrogatzTargetMeasure N k) (uniformOn (Set.univ : Set (Fin N))) := by
  rw [wattsStrogatzTargetMeasure_def]
  exact measurePreserving_eval
    (fun _ : WattsStrogatzSlot N k ↦ uniformOn (Set.univ : Set (Fin N))) s

/-- Under `wattsStrogatzTargetMeasure N k` (`NeZero N`), each slot `s` selects any vertex
`v : Fin N` with uniform probability `1 / N`. -/
theorem wattsStrogatzTargetMeasure_real_eval_eq (N k : ℕ) [NeZero N]
    (s : WattsStrogatzSlot N k) (v : Fin N) :
    (wattsStrogatzTargetMeasure N k).real {target | target s = v} = 1 / (N : ℝ) := by
  have hmp := measurePreserving_eval_wattsStrogatzTargetMeasure N k s
  have hpre : {target : WattsStrogatzSlot N k → Fin N | target s = v} =
      (fun target : WattsStrogatzSlot N k → Fin N ↦ target s) ⁻¹' {v} := rfl
  rw [hpre, Measure.real, hmp.measure_preimage (measurableSet_singleton v).nullMeasurableSet,
    uniformOn_univ, Measure.count_singleton v, Fintype.card_fin, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast]

/-- Uniform-target expectation under `wattsStrogatzTargetMeasure N k` (`NeZero N`): for any
slot `s` and vertex observable `f : Fin N → ℝ`, `𝔼[f (target s)] = (∑ v, f v) / N`. -/
theorem integral_eval_wattsStrogatzTargetMeasure (N k : ℕ) [NeZero N]
    (s : WattsStrogatzSlot N k) (f : Fin N → ℝ) :
    ∫ target, f (target s) ∂wattsStrogatzTargetMeasure N k = (∑ v : Fin N, f v) / (N : ℝ) := by
  have hmp := measurePreserving_eval_wattsStrogatzTargetMeasure N k s
  have hint : ∫ target, f (target s) ∂wattsStrogatzTargetMeasure N k =
      ∫ v, f v ∂uniformOn (Set.univ : Set (Fin N)) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply s).aemeasurable
      (measurable_of_finite f).stronglyMeasurable.aestronglyMeasurable]
  rw [hint, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    div_eq_inv_mul]

/-- Joint Watts–Strogatz schedule prior coupling the independent Bernoulli(`p`) rewiring flags
`wattsStrogatzMeasure N k p` with the independent uniform candidate-target law
`wattsStrogatzTargetMeasure N k`. -/
noncomputable def wattsStrogatzFullMeasure (N k : ℕ) (p : I) :
    Measure ((WattsStrogatzSlot N k → Bool) × (WattsStrogatzSlot N k → Fin N)) :=
  (wattsStrogatzMeasure N k p).prod (wattsStrogatzTargetMeasure N k)

/-- Definitional expansion of `Papers.arxiv_2303_18079.wattsStrogatzFullMeasure`. -/
lemma wattsStrogatzFullMeasure_def (N k : ℕ) (p : I) :
    wattsStrogatzFullMeasure N k p =
      (wattsStrogatzMeasure N k p).prod (wattsStrogatzTargetMeasure N k) := by rfl

/-- For `NeZero N`, `wattsStrogatzFullMeasure N k p` is a probability measure. -/
instance isProbabilityMeasure_wattsStrogatzFullMeasure (N k : ℕ) [NeZero N] (p : I) :
    IsProbabilityMeasure (wattsStrogatzFullMeasure N k p) := by
  rw [wattsStrogatzFullMeasure_def]; infer_instance

/-- The first marginal of `wattsStrogatzFullMeasure N k p` recovers `wattsStrogatzMeasure`. -/
theorem wattsStrogatzFullMeasure_map_fst (N k : ℕ) [NeZero N] (p : I) :
    (wattsStrogatzFullMeasure N k p).map Prod.fst = wattsStrogatzMeasure N k p := by
  rw [wattsStrogatzFullMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- The second marginal of `wattsStrogatzFullMeasure N k p` recovers
`wattsStrogatzTargetMeasure`. -/
theorem wattsStrogatzFullMeasure_map_snd (N k : ℕ) (p : I) :
    (wattsStrogatzFullMeasure N k p).map Prod.snd = wattsStrogatzTargetMeasure N k := by
  rw [wattsStrogatzFullMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `wattsStrogatzFullMeasure N k p` (`NeZero N`), slot `s` is flagged for rewiring with
candidate vertex `v` with exact probability `p / N`. -/
theorem wattsStrogatzFullMeasure_real_rewire_and_target (N k : ℕ) [NeZero N] (p : I)
    (s : WattsStrogatzSlot N k) (v : Fin N) :
    (wattsStrogatzFullMeasure N k p).real {ω | ω.1 s = true ∧ ω.2 s = v} =
      (p : ℝ) / (N : ℝ) := by
  have hset : {ω : (WattsStrogatzSlot N k → Bool) × (WattsStrogatzSlot N k → Fin N) |
      ω.1 s = true ∧ ω.2 s = v} =
      {r : WattsStrogatzSlot N k → Bool | r s = true} ×ˢ
        {t : WattsStrogatzSlot N k → Fin N | t s = v} := rfl
  have hrew : (wattsStrogatzMeasure N k p).real {r | r s = true} = (p : ℝ) := by
    have hmp := measurePreserving_eval
      (fun _ : WattsStrogatzSlot N k ↦ bernoulliMeasure true false p) s
    have hpre : {r : WattsStrogatzSlot N k → Bool | r s = true} =
        (fun r : WattsStrogatzSlot N k → Bool ↦ r s) ⁻¹' {true} := rfl
    rw [wattsStrogatzMeasure_def, hpre, Measure.real,
      hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      rfl (by decide)
  rw [hset, wattsStrogatzFullMeasure_def, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real, hrew, wattsStrogatzTargetMeasure_real_eval_eq]; ring

/-- Uniform-target expectation under the joint Watts–Strogatz law `wattsStrogatzFullMeasure N k p`
(`NeZero N`): `𝔼[f (ω.2 s)] = (∑ v, f v) / N`. -/
theorem integral_target_eval_wattsStrogatzFullMeasure (N k : ℕ) [NeZero N] (p : I)
    (s : WattsStrogatzSlot N k) (f : Fin N → ℝ) :
    ∫ ω, f (ω.2 s) ∂wattsStrogatzFullMeasure N k p = (∑ v : Fin N, f v) / (N : ℝ) := by
  let g : (WattsStrogatzSlot N k → Fin N) → ℝ := fun target ↦ f (target s)
  have hint : ∫ ω, g ω.2 ∂wattsStrogatzFullMeasure N k p =
      ∫ target, g target ∂wattsStrogatzTargetMeasure N k := by
    rw [← wattsStrogatzFullMeasure_map_snd N k p,
      integral_map measurable_snd.aemeasurable
        (measurable_of_finite g).stronglyMeasurable.aestronglyMeasurable]
  exact hint.trans (integral_eval_wattsStrogatzTargetMeasure N k s f)

/-- At `p = 0`, almost surely under `wattsStrogatzFullMeasure N k 0`, the random Watts–Strogatz
graph coincides with `ringLatticeGraph N k`. -/
theorem ae_wattsStrogatzFullMeasure_eq_ringLattice_of_zero (N k : ℕ) [NeZero N] :
    ∀ᵐ ω ∂wattsStrogatzFullMeasure N k 0,
      wattsStrogatzGraph N k ω.1 ω.2 = ringLatticeGraph N k := by
  have hmp : MeasurePreserving Prod.fst (wattsStrogatzFullMeasure N k 0)
      (wattsStrogatzMeasure N k 0) := by
    rw [wattsStrogatzFullMeasure_def]; exact measurePreserving_fst
  filter_upwards [hmp.quasiMeasurePreserving.ae
    (ae_wattsStrogatz_rewire_false_of_zero N k)] with ω hω
  rw [show ω.1 = fun _ ↦ false from funext hω, wattsStrogatzGraph_of_rewire_false]

/-- At `p = 0` and `k = 1` (`2 ≤ N`), almost surely under `wattsStrogatzFullMeasure N 1 0`,
the random Watts–Strogatz graph recovers `SimpleGraph.cycleGraph N`. -/
theorem ae_wattsStrogatzFullMeasure_eq_cycleGraph_of_zero {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ ω ∂wattsStrogatzFullMeasure N 1 0,
      wattsStrogatzGraph N 1 ω.1 ω.2 = SimpleGraph.cycleGraph N := by
  have : NeZero N := ⟨by omega⟩
  filter_upwards [ae_wattsStrogatzFullMeasure_eq_ringLattice_of_zero N 1] with ω hω
  rw [hω, ringLatticeGraph_one_eq_cycleGraph hN]

/-- At `p = 0`, the expected graph dispersion entropy under `wattsStrogatzFullMeasure N k 0`
equals the dispersion entropy on the deterministic ring lattice `ringLatticeGraph N k`. -/
theorem integral_graphDispersionEntropy_wattsStrogatzFullMeasure_zero (N k : ℕ) [NeZero N]
    (X : Fin N → ℝ) (m L c : ℕ) [NeZero c] :
    ∫ ω, graphDispersionEntropy (wattsStrogatzGraph N k ω.1 ω.2) X m L c
        ∂wattsStrogatzFullMeasure N k 0 =
      graphDispersionEntropy (ringLatticeGraph N k) X m L c := by
  have hcongr : (fun ω : (WattsStrogatzSlot N k → Bool) × (WattsStrogatzSlot N k → Fin N) ↦
      graphDispersionEntropy (wattsStrogatzGraph N k ω.1 ω.2) X m L c) =ᵐ[
        wattsStrogatzFullMeasure N k 0]
      fun _ ↦ graphDispersionEntropy (ringLatticeGraph N k) X m L c := by
    filter_upwards [ae_wattsStrogatzFullMeasure_eq_ringLattice_of_zero N k] with ω hω
    exact graphDispersionEntropy_congr_eq_ws hω X m L c
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- Bernoulli(`p`) probability mass function on `Bool` (`true` with probability `p`, `false` with
probability `1 - p`). -/
noncomputable def wattsStrogatzBoolPMF (p : I) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ))) <| by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2), add_sub_cancel, ENNReal.ofReal_one]

/-- At `p = 0`, `wattsStrogatzBoolPMF 0` is `PMF.pure false`. -/
@[simp] theorem wattsStrogatzBoolPMF_zero : wattsStrogatzBoolPMF 0 = PMF.pure false := by
  ext b
  cases b <;> simp [wattsStrogatzBoolPMF]

/-- Pointwise evaluation of `wattsStrogatzBoolPMF p` at `true`. -/
@[simp] theorem wattsStrogatzBoolPMF_true (p : I) :
    wattsStrogatzBoolPMF p true = ENNReal.ofReal (p : ℝ) := by
  simp [wattsStrogatzBoolPMF]

/-- Pointwise evaluation of `wattsStrogatzBoolPMF p` at `false`. -/
@[simp] theorem wattsStrogatzBoolPMF_false (p : I) :
    wattsStrogatzBoolPMF p false = ENNReal.ofReal (1 - (p : ℝ)) := by
  simp [wattsStrogatzBoolPMF]

/-- Uniform probability mass function over valid Watts–Strogatz rewiring targets
`wattsStrogatzValidTargets G s = {v | v ≠ s.u ∧ ¬ G.Adj s.u v}`, excluding self-loops and existing
neighbors (defaulting to `PMF.pure (s.u + s.step)` when no non-adjacent target exists). -/
noncomputable def wattsStrogatzTargetPMF {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : WattsStrogatzSlot N k) : PMF (Fin N) :=
  let C := wattsStrogatzValidTargets G s
  if hC : C.Nonempty then
    PMF.ofFinset (fun v ↦ if v ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0) C
      (by
        have hpos : (C.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_ne_zero
        have htop : (C.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
        rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
          ENNReal.mul_inv_cancel hpos htop])
      (fun v hv ↦ by rw [ite_eq_right_iff]; exact fun h ↦ absurd h hv)
  else
    PMF.pure (s.u + s.step)

/-- When `v ∈ wattsStrogatzValidTargets G s`, `wattsStrogatzTargetPMF G s` assigns uniform mass
`(wattsStrogatzValidTargets G s).card⁻¹`. -/
theorem wattsStrogatzTargetPMF_apply_of_mem {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k) {v : Fin N}
    (hv : v ∈ wattsStrogatzValidTargets G s) :
    wattsStrogatzTargetPMF G s v = ((wattsStrogatzValidTargets G s).card : ℝ≥0∞)⁻¹ := by
  have hC : (wattsStrogatzValidTargets G s).Nonempty := ⟨v, hv⟩
  unfold wattsStrogatzTargetPMF
  dsimp only
  split_ifs
  rw [PMF.ofFinset_apply]
  split_ifs
  rfl

/-- When `(wattsStrogatzValidTargets G s).Nonempty` and `v ∉ wattsStrogatzValidTargets G s`,
`wattsStrogatzTargetPMF G s` assigns mass `0`. -/
theorem wattsStrogatzTargetPMF_apply_of_notMem {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k)
    (hC : (wattsStrogatzValidTargets G s).Nonempty) {v : Fin N}
    (hv : v ∉ wattsStrogatzValidTargets G s) :
    wattsStrogatzTargetPMF G s v = 0 := by
  unfold wattsStrogatzTargetPMF
  dsimp only
  split_ifs
  rw [PMF.ofFinset_apply]
  split_ifs
  rfl

/-- When `(wattsStrogatzValidTargets G s).Nonempty`, `wattsStrogatzTargetPMF G s` assigns zero
probability to self-loop target `s.u`. -/
theorem wattsStrogatzTargetPMF_self_eq_zero {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k)
    (hC : (wattsStrogatzValidTargets G s).Nonempty) :
    wattsStrogatzTargetPMF G s s.u = 0 :=
  wattsStrogatzTargetPMF_apply_of_notMem G s hC (by simp)

/-- When `(wattsStrogatzValidTargets G s).Nonempty`, `wattsStrogatzTargetPMF G s` assigns zero
probability to any existing neighbor `v` with `G.Adj s.u v`. -/
theorem wattsStrogatzTargetPMF_adj_eq_zero {N k : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : WattsStrogatzSlot N k)
    (hC : (wattsStrogatzValidTargets G s).Nonempty) {v : Fin N} (hadj : G.Adj s.u v) :
    wattsStrogatzTargetPMF G s v = 0 :=
  wattsStrogatzTargetPMF_apply_of_notMem G s hC (by simp [hadj])

/-- Single-slot Markov transition `PMF` for Watts–Strogatz rewiring at probability `p : I`:
with probability `1 - p`, keeps `G`; with probability `p`, draws a target uniformly from
`wattsStrogatzValidTargets G s` (forbidding self-loops and duplicate edges) and rewires `s`. -/
noncomputable def wattsStrogatzStepPMF (N k : ℕ) (p : I) (s : WattsStrogatzSlot N k)
    (G : SimpleGraph (Fin N)) : PMF (SimpleGraph (Fin N)) := by
  classical
  exact (wattsStrogatzBoolPMF p).bind fun b ↦
    if b then
      if (wattsStrogatzValidTargets G s).Nonempty then
        (wattsStrogatzTargetPMF G s).map fun v ↦ wattsStrogatzRewireStep G s true v
      else PMF.pure G
    else PMF.pure G

/-- At `p = 0`, `wattsStrogatzStepPMF N k 0 s G` is `PMF.pure G`. -/
@[simp] theorem wattsStrogatzStepPMF_zero (N k : ℕ) (s : WattsStrogatzSlot N k)
    (G : SimpleGraph (Fin N)) :
    wattsStrogatzStepPMF N k 0 s G = PMF.pure G := by
  cases s
  simp [wattsStrogatzStepPMF]

/-- Full sequential Watts–Strogatz random graph distribution `PMF (SimpleGraph (Fin N))`,
obtained by sequentially folding `wattsStrogatzStepPMF` over `wattsStrogatzSlotList N k` starting
from `ringLatticeGraph N k`. -/
noncomputable def wattsStrogatzGraphPMF (N k : ℕ) (p : I) : PMF (SimpleGraph (Fin N)) :=
  (wattsStrogatzSlotList N k).foldlM (fun G s ↦ wattsStrogatzStepPMF N k p s G)
    (ringLatticeGraph N k)

/-- At `p = 0`, `wattsStrogatzGraphPMF N k 0` concentrates on `ringLatticeGraph N k`. -/
theorem wattsStrogatzGraphPMF_zero (N k : ℕ) :
    wattsStrogatzGraphPMF N k 0 = PMF.pure (ringLatticeGraph N k) := by
  rw [wattsStrogatzGraphPMF]
  have hfold : ∀ (l : List (WattsStrogatzSlot N k)) (G : SimpleGraph (Fin N)),
      l.foldlM (fun G' s ↦ wattsStrogatzStepPMF N k 0 s G') G = PMF.pure G := by
    intro l G
    induction l generalizing G with
    | nil => rfl
    | cons s l ih =>
      change (wattsStrogatzStepPMF N k 0 s G).bind
        (fun G' ↦ l.foldlM (fun G'' s' ↦ wattsStrogatzStepPMF N k 0 s' G'') G') = PMF.pure G
      rw [wattsStrogatzStepPMF_zero, PMF.pure_bind, ih]
  exact hfold (wattsStrogatzSlotList N k) (ringLatticeGraph N k)

/-- Probability measure on `SimpleGraph (Fin N)` (with discrete `⊤` σ-algebra) induced by
`wattsStrogatzGraphPMF N k p`. -/
noncomputable def wattsStrogatzGraphMeasure (N k : ℕ) (p : I) :
    @Measure (SimpleGraph (Fin N)) ⊤ :=
  @PMF.toMeasure (SimpleGraph (Fin N)) ⊤ (wattsStrogatzGraphPMF N k p)

/-- `Papers.arxiv_2303_18079.wattsStrogatzGraphMeasure N k p` is a probability measure. -/
instance isProbabilityMeasure_wattsStrogatzGraphMeasure (N k : ℕ) (p : I) :
    IsProbabilityMeasure (wattsStrogatzGraphMeasure N k p) := by
  let : MeasurableSpace (SimpleGraph (Fin N)) := ⊤
  rw [wattsStrogatzGraphMeasure]
  exact PMF.toMeasure.isProbabilityMeasure (wattsStrogatzGraphPMF N k p)

/-- Singleton probability evaluation for `wattsStrogatzGraphMeasure N k p`. -/
theorem wattsStrogatzGraphMeasure_apply_singleton (N k : ℕ) (p : I) (G : SimpleGraph (Fin N)) :
    wattsStrogatzGraphMeasure N k p {G} = wattsStrogatzGraphPMF N k p G := by
  let : MeasurableSpace (SimpleGraph (Fin N)) := ⊤
  rw [wattsStrogatzGraphMeasure]
  exact PMF.toMeasure_apply_singleton (wattsStrogatzGraphPMF N k p) G (by trivial)

/-- At `p = 0`, `wattsStrogatzGraphMeasure N k 0` is the Dirac measure on `ringLatticeGraph N k`.
-/
theorem wattsStrogatzGraphMeasure_zero (N k : ℕ) :
    wattsStrogatzGraphMeasure N k 0 =
      @Measure.dirac (SimpleGraph (Fin N)) ⊤ (ringLatticeGraph N k) := by
  let : MeasurableSpace (SimpleGraph (Fin N)) := ⊤
  rw [wattsStrogatzGraphMeasure, wattsStrogatzGraphPMF_zero, PMF.toMeasure_pure]

/-- At `p = 0`, almost surely under `wattsStrogatzGraphMeasure N k 0`, the sampled graph equals
`ringLatticeGraph N k`. -/
theorem ae_wattsStrogatzGraphMeasure_eq_ringLattice_of_zero (N k : ℕ) :
    ∀ᵐ G ∂wattsStrogatzGraphMeasure N k 0, G = ringLatticeGraph N k := by
  let : MeasurableSpace (SimpleGraph (Fin N)) := ⊤
  rw [wattsStrogatzGraphMeasure_zero, ae_dirac_iff (by trivial)]

/-- At `p = 0` and `k = 1` (`2 ≤ N`), almost surely under `wattsStrogatzGraphMeasure N 1 0`, the
sampled graph recovers `SimpleGraph.cycleGraph N`. -/
theorem ae_wattsStrogatzGraphMeasure_eq_cycleGraph_of_zero {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ G ∂wattsStrogatzGraphMeasure N 1 0, G = SimpleGraph.cycleGraph N := by
  filter_upwards [ae_wattsStrogatzGraphMeasure_eq_ringLattice_of_zero N 1] with G hG
  rw [hG, ringLatticeGraph_one_eq_cycleGraph hN]

/-- At `p = 0`, the expected graph dispersion entropy under `wattsStrogatzGraphMeasure N k 0`
equals the dispersion entropy on `ringLatticeGraph N k`. -/
theorem integral_graphDispersionEntropy_wattsStrogatzGraphMeasure_zero (N k : ℕ)
    (X : Fin N → ℝ) (m L c : ℕ) [NeZero c] :
    (∫ G, @graphDispersionEntropy (Fin N) _ _ G (Classical.decRel G.Adj) X m L c _
        ∂wattsStrogatzGraphMeasure N k 0) =
      graphDispersionEntropy (ringLatticeGraph N k) X m L c := by
  let : MeasurableSpace (SimpleGraph (Fin N)) := ⊤
  have : MeasurableSingletonClass (SimpleGraph (Fin N)) := ⟨fun _ ↦ trivial⟩
  rw [wattsStrogatzGraphMeasure_zero, integral_dirac]
  exact @graphDispersionEntropy_congr_eq_ws (Fin N) _ _ (ringLatticeGraph N k)
    (ringLatticeGraph N k) (Classical.decRel _) (instDecidableRelRingLatticeGraphAdj N k)
    rfl X m L c _

private lemma foldlM_wattsStrogatzStepPMF_support {N k : ℕ} (hNk : 2 * k < N) (p : I)
    (l : List (WattsStrogatzSlot N k)) (hl : l.Nodup) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hslots : ∀ s ∈ l, G.Adj s.u (s.u + s.step))
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj]
    (hH : H ∈ (l.foldlM (fun G' s ↦ wattsStrogatzStepPMF N k p s G') G).support) :
    H.edgeFinset.card = G.edgeFinset.card := by
  classical
  induction l generalizing G with
  | nil =>
    change H ∈ (PMF.pure G).support at hH
    rw [PMF.mem_support_pure_iff] at hH
    exact edgeFinset_card_eq_of_eq hH
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    change H ∈ ((wattsStrogatzStepPMF N k p s G).bind
      (fun G' ↦ l.foldlM (fun G'' s' ↦ wattsStrogatzStepPMF N k p s' G'') G')).support at hH
    rw [PMF.mem_support_bind_iff] at hH
    rcases hH with ⟨G₁, hG₁, hH₁⟩
    have hadj : G.Adj s.u (s.u + s.step) := hslots s List.mem_cons_self
    have hstep : ∃ (b : Bool) (v : Fin N), G₁ = wattsStrogatzRewireStep G s b v ∧
        (b = true → (wattsStrogatzValidTargets G s).Nonempty →
          v ∈ wattsStrogatzValidTargets G s) := by
      rw [wattsStrogatzStepPMF, PMF.mem_support_bind_iff] at hG₁
      rcases hG₁ with ⟨b, _, hb⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hb
        exact ⟨false, s.u, by simp [hb], fun h _ ↦ by cases h⟩
      · simp only [ite_true] at hb
        split_ifs at hb with hC
        · rw [PMF.mem_support_map_iff] at hb
          rcases hb with ⟨v, hv, rfl⟩
          refine ⟨true, v, rfl, fun _ _ ↦ ?_⟩
          by_contra hnot
          have hnot' : v ∉ @wattsStrogatzValidTargets N k G (Classical.decRel G.Adj) s := by
            simpa [mem_wattsStrogatzValidTargets] using hnot
          have hzero := @wattsStrogatzTargetPMF_apply_of_notMem N k G (Classical.decRel G.Adj) s
            hC v hnot'
          exact (PMF.mem_support_iff _ _).mp hv hzero
        · rw [PMF.mem_support_pure_iff] at hb
          exact ⟨false, s.u, by simp [hb], fun _ hne ↦ by
            exfalso
            apply hC
            rcases hne with ⟨v, hv⟩
            exact ⟨v, by simpa [mem_wattsStrogatzValidTargets] using hv⟩⟩
    rcases hstep with ⟨b, v, rfl, _⟩
    have hslots' : ∀ s' ∈ l,
        (wattsStrogatzRewireStep G s b v).Adj s'.u (s'.u + s'.step) := by
      intro s' hs'
      exact wattsStrogatzRewireStep_preserves_other_slot hNk (fun h ↦ hl.1 (by subst h; exact hs'))
        (hslots s' (List.mem_cons_of_mem s hs')) b v
    rw [ih hl.2 (wattsStrogatzRewireStep G s b v) hslots' hH₁,
      wattsStrogatzRewireStep_card_edgeFinset_eq G s hadj b v]

/-- For `2 * k < N` and any `p : I`, every graph `G` in the support of `wattsStrogatzGraphPMF N k p`
has exact edge count `N * k` (zero self-loops and zero dropped or collapsed duplicate edges). -/
theorem card_edgeFinset_of_mem_support_wattsStrogatzGraphPMF {N k : ℕ} (hNk : 2 * k < N)
    (p : I) {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G ∈ (wattsStrogatzGraphPMF N k p).support) :
    G.edgeFinset.card = N * k := by
  classical
  rw [wattsStrogatzGraphPMF] at hG
  rw [foldlM_wattsStrogatzStepPMF_support hNk p (wattsStrogatzSlotList N k)
    (nodup_wattsStrogatzSlotList N k) (ringLatticeGraph N k)
    (fun s _ ↦ ringLatticeGraph_adj_slot hNk s) hG,
    ringLatticeGraph_card_edgeFinset hNk]

private lemma mem_support_wattsStrogatzStepPMF_self {N k : ℕ} {p : I} (hp1 : (p : ℝ) < 1)
    (s : WattsStrogatzSlot N k) (G : SimpleGraph (Fin N)) :
    G ∈ (wattsStrogatzStepPMF N k p s G).support := by
  classical
  rw [wattsStrogatzStepPMF, PMF.mem_support_bind_iff]
  refine ⟨false, ?_, ?_⟩
  · rw [PMF.mem_support_iff, wattsStrogatzBoolPMF_false, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  · simp

private lemma mem_support_wattsStrogatzStepPMF_rewire {N k : ℕ} {p : I} (hp0 : 0 < (p : ℝ))
    (s : WattsStrogatzSlot N k) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {v : Fin N}
    (hv : v ∈ wattsStrogatzValidTargets G s) :
    wattsStrogatzRewireStep G s true v ∈ (wattsStrogatzStepPMF N k p s G).support := by
  classical
  rw [wattsStrogatzStepPMF, PMF.mem_support_bind_iff]
  refine ⟨true, ?_, ?_⟩
  · rw [PMF.mem_support_iff, wattsStrogatzBoolPMF_true, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  · simp only [ite_true]
    split_ifs with hC'
    · rw [PMF.mem_support_map_iff]
      refine ⟨v, ?_, rfl⟩
      have hv' : v ∈ @wattsStrogatzValidTargets N k G (Classical.decRel G.Adj) s := by
        simpa [mem_wattsStrogatzValidTargets] using hv
      rw [PMF.mem_support_iff,
        @wattsStrogatzTargetPMF_apply_of_mem N k G (Classical.decRel G.Adj) s v hv']
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    · exfalso; apply hC'
      exact ⟨v, by simpa [mem_wattsStrogatzValidTargets] using hv⟩

private lemma mem_support_foldlM_wattsStrogatzStepPMF {N k : ℕ} {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (rewire : WattsStrogatzSlot N k → Bool) (target : WattsStrogatzSlot N k → Fin N)
    (Inv : List (WattsStrogatzSlot N k) → SimpleGraph (Fin N) → Prop)
    (l : List (WattsStrogatzSlot N k)) (G : SimpleGraph (Fin N))
    (hInv0 : Inv l G)
    (hInv_step : ∀ s l' (G' : SimpleGraph (Fin N)),
      Inv (s :: l') G' → Inv l' (wattsStrogatzRewireStep G' s (rewire s) (target s)))
    (hvalid : ∀ s l' (G' : SimpleGraph (Fin N)) [DecidableRel G'.Adj],
      Inv (s :: l') G' → rewire s = true → target s ∈ wattsStrogatzValidTargets G' s) :
    wattsStrogatzFold rewire target l G ∈
      (l.foldlM (fun G' s ↦ wattsStrogatzStepPMF N k p s G') G).support := by
  classical
  induction l generalizing G with
  | nil =>
    change G ∈ (PMF.pure G).support
    simp
  | cons s l ih =>
    change wattsStrogatzFold rewire target l
        (wattsStrogatzRewireStep G s (rewire s) (target s)) ∈
      ((wattsStrogatzStepPMF N k p s G).bind
        (fun G' ↦ l.foldlM (fun G'' s' ↦ wattsStrogatzStepPMF N k p s' G'') G')).support
    rw [PMF.mem_support_bind_iff]
    have hG₁ : wattsStrogatzRewireStep G s (rewire s) (target s) ∈
        (wattsStrogatzStepPMF N k p s G).support := by
      cases hb : rewire s
      · rw [wattsStrogatzRewireStep_false]
        exact mem_support_wattsStrogatzStepPMF_self hp1 s G
      · exact mem_support_wattsStrogatzStepPMF_rewire hp0 s G (hvalid s l G hInv0 hb)
    refine ⟨wattsStrogatzRewireStep G s (rewire s) (target s), hG₁,
      ih _ (hInv_step s l G hInv0)⟩

/-- For `0 < p < 1`, a deterministic schedule `(rewire, target)` lies in the support of
`wattsStrogatzGraphPMF N k p` whenever every step with `rewire s = true` selects a valid target in
`wattsStrogatzValidTargets G' s` along the fold invariant `Inv`. -/
theorem mem_support_wattsStrogatzGraphPMF_of_invariant {N k : ℕ} {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (rewire : WattsStrogatzSlot N k → Bool) (target : WattsStrogatzSlot N k → Fin N)
    (Inv : List (WattsStrogatzSlot N k) → SimpleGraph (Fin N) → Prop)
    (hInv0 : Inv (wattsStrogatzSlotList N k) (ringLatticeGraph N k))
    (hInv_step : ∀ s l' (G' : SimpleGraph (Fin N)),
      Inv (s :: l') G' → Inv l' (wattsStrogatzRewireStep G' s (rewire s) (target s)))
    (hvalid : ∀ s l' (G' : SimpleGraph (Fin N)) [DecidableRel G'.Adj],
      Inv (s :: l') G' → rewire s = true → target s ∈ wattsStrogatzValidTargets G' s) :
    wattsStrogatzGraph N k rewire target ∈ (wattsStrogatzGraphPMF N k p).support := by
  rw [wattsStrogatzGraph_def, wattsStrogatzGraphPMF]
  exact mem_support_foldlM_wattsStrogatzStepPMF hp0 hp1 rewire target Inv
    (wattsStrogatzSlotList N k) (ringLatticeGraph N k) hInv0 hInv_step hvalid

end WattsStrogatz

end Papers.arxiv_2303_18079

end
