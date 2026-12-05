module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Optimal Message-Passing with
   Noisy Beeps", arXiv:2303.15346, https://arxiv.org/abs/2303.15346. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15346.MaximalMatchingAlgo
public import Papers.arxiv_2303_15346.LowerBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.UniformOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Matching Upper and Lower Bounds in Broadcast CONGEST and Noisy Beeps

This module completes Section 6 of Peter Davies, *"Optimal Message-Passing with Noisy Beeps"*
(`arXiv:2303.15346`, `main.tex:607-653`), combining the deterministic analysis of Algorithm
`alg:bcongestMM` (`MaximalMatchingAlgo.lean`) with the general simulation theorem
(`Simulation.lean`) and the bipartite transcript engine (`Models.lean`, `LowerBounds.lean`).

## Main results

* `lem_expected_edges_removed_of_localMin`, `lem_expected_edges_removed`: **Lemma**
  (`main.tex:607`) — in any iteration of Algorithm `alg:bcongestMM`, conditioned on distinct sampled
  edge weights, the expected number of edges removed from the current active graph is at least
  `m / 2`.
* `lem_bcongestmatching`: **Lemma `lem:bcongestmatching`** (`main.tex:619`) — Algorithm
  `alg:bcongestMM` computes a maximal matching in `1 + 16 ⌈log₂ n⌉` ($O(\log n)$) rounds of
  `Broadcast CONGEST` with probability at least $1 - n^{-2} - n^{-4}$.
* `thm_noisy_beeping_maximal_matching`: **Theorem** (`main.tex:628`) — applying Theorem `thm:main`
  to Lemma `lem:bcongestmatching` yields a noisy-beeping maximal matching protocol running in
  $O(\Delta \log^2 n)$ rounds and succeeding with probability at least $1 - 2 n^{-2} - n^{-4}$.
* `thm_matchinglower_prob`, `thm_matchinglower`, `thm_matchinglower_noiseless`: **Theorem
  `thm:matchinglower`** (`main.tex:638`) — maximal matching requires $\Omega(\Delta \log n)$
  rounds in the noiseless (and noisy) beeping model to succeed with any constant probability.
* `exists_nondegenerate_maximalMatching`: unconditional non-degenerate joint-hypothesis witness on
  $K_{2,2}$ (`Fin 4`).
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Finset
open scoped BigOperators unitInterval

/-! ### Injective-Function Local-Minimum Counting and Expected Edge Removal (`main.tex:607`) -/

section ExpectedEdgeRemoval

/-- Over all injective functions `w : α → β` into a finite linear order `β`, the fraction of
functions attaining their strict minimum on `S` at a given element `u ∈ S` is `1 / |S|`. -/
theorem card_filter_injective_least_mul_card {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [LinearOrder β] {S : Finset α} {u : α} (hu : u ∈ S) :
    (((Finset.univ : Finset (α → β)).filter Function.Injective).filter
        fun w ↦ ∀ v ∈ S, v ≠ u → w u < w v).card * S.card =
      ((Finset.univ : Finset (α → β)).filter Function.Injective).card := by
  classical
  let Inj : Finset (α → β) := Finset.univ.filter Function.Injective
  let Good : Finset (α → β) := Inj.filter fun w ↦ ∀ v ∈ S, v ≠ u → w u < w v
  let Ts : Finset (Finset β) := (Finset.univ : Finset β).powersetCard (Fintype.card α)
  have himg_mem : ∀ w ∈ Inj, Finset.univ.image w ∈ Ts := by
    intro w hw
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hw).2, Finset.card_univ]
  have hfiber_card : ∀ T ∈ Ts,
      (Inj.filter fun w ↦ Finset.univ.image w = T).card = Fintype.card (α ≃ T) := by
    intro T _
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun w hw ↦
        have hwInj : Function.Injective w :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        have hwImg : Finset.univ.image w = T := (Finset.mem_filter.mp hw).2
        Equiv.ofBijective
          (fun a : α ↦ (⟨w a, hwImg ▸ Finset.mem_image_of_mem w (Finset.mem_univ a)⟩ : T))
          ⟨fun a₁ a₂ h ↦ hwInj (congrArg Subtype.val h), fun ⟨b, hb⟩ ↦ by
            rw [← hwImg, Finset.mem_image] at hb
            rcases hb with ⟨a, _, rfl⟩
            exact ⟨a, rfl⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro w₁ _ w₂ _ heq
      funext a
      exact congrArg Subtype.val (Equiv.ext_iff.mp heq a)
    · intro π _
      refine ⟨fun a ↦ (π a).1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, fun a₁ a₂ h ↦ π.injective (Subtype.ext h)⟩, ?_⟩
        ext b
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩; exact (π a).2
        · intro hb; exact ⟨π.symm ⟨b, hb⟩, congrArg Subtype.val (π.apply_symm_apply ⟨b, hb⟩)⟩
      · ext a; rfl
  have hfiber_good : ∀ T ∈ Ts,
      (Good.filter fun w ↦ Finset.univ.image w = T).card =
        ((Finset.univ : Finset (α ≃ T)).filter fun π ↦ ∀ v ∈ S, v ≠ u → π u < π v).card := by
    intro T _
    refine Finset.card_bij
      (fun w hw ↦
        have hwG : w ∈ Good := (Finset.mem_filter.mp hw).1
        have hwInj : Function.Injective w :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hwG).1).2
        have hwImg : Finset.univ.image w = T := (Finset.mem_filter.mp hw).2
        Equiv.ofBijective
          (fun a : α ↦ (⟨w a, hwImg ▸ Finset.mem_image_of_mem w (Finset.mem_univ a)⟩ : T))
          ⟨fun a₁ a₂ h ↦ hwInj (congrArg Subtype.val h), fun ⟨b, hb⟩ ↦ by
            rw [← hwImg, Finset.mem_image] at hb
            rcases hb with ⟨a, _, rfl⟩
            exact ⟨a, rfl⟩⟩) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun v hv hne ↦ ?_⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 v hv hne
    · intro w₁ _ w₂ _ heq
      funext a
      exact congrArg Subtype.val (Equiv.ext_iff.mp heq a)
    · intro π hπ
      have hπ_min := (Finset.mem_filter.mp hπ).2
      refine ⟨fun a ↦ (π a).1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨⟨Finset.mem_univ _, fun a₁ a₂ h ↦ π.injective (Subtype.ext h)⟩,
          fun v hv hne ↦ hπ_min v hv hne⟩, ?_⟩
        ext b
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩; exact (π a).2
        · intro hb; exact ⟨π.symm ⟨b, hb⟩, congrArg Subtype.val (π.apply_symm_apply ⟨b, hb⟩)⟩
      · ext a; rfl
  have hpart_good : Good.card = ∑ T ∈ Ts, (Good.filter fun w ↦ Finset.univ.image w = T).card :=
    Finset.card_eq_sum_card_fiberwise (s := Good) (t := Ts)
      (f := fun w : α → β ↦ Finset.univ.image w)
      (fun w hw ↦ himg_mem w (Finset.mem_filter.mp hw).1)
  have hpart_inj : Inj.card = ∑ T ∈ Ts, (Inj.filter fun w ↦ Finset.univ.image w = T).card :=
    Finset.card_eq_sum_card_fiberwise (s := Inj) (t := Ts)
      (f := fun w : α → β ↦ Finset.univ.image w) himg_mem
  rw [hpart_good, hpart_inj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [hfiber_good T hT, hfiber_card T hT]
  exact Cslib.Probability.card_filter_least_mul_card hu

/-- Any edge `f ∈ E` is adjacent (`edgeAdj`) to at most 2 strict local minima in `E`
(`main.tex:615`). -/
theorem card_filter_localMin_adj_le_two {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (E : Finset (Sym2 V)) (w : Sym2 V → W) [DecidablePred (IsLocalMin E w)] (f : Sym2 V) :
    (E.filter fun e ↦ IsLocalMin E w e ∧ edgeAdj e f).card ≤ 2 := by
  classical
  induction f using Sym2.ind with
  | _ a b =>
    let A := E.filter fun e ↦ IsLocalMin E w e ∧ a ∈ e
    let B := E.filter fun e ↦ IsLocalMin E w e ∧ b ∈ e
    have hsub : (E.filter fun e ↦ IsLocalMin E w e ∧ edgeAdj e s(a, b)) ⊆ A ∪ B := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases he.2.2 with ⟨z, hz_e, hz_f⟩
      rw [Finset.mem_union]
      rcases Sym2.mem_iff.mp hz_f with rfl | rfl
      · exact Or.inl (Finset.mem_filter.mpr ⟨he.1, he.2.1, hz_e⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he.1, he.2.1, hz_e⟩)
    have hA : A.card ≤ 1 := Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ by
      by_contra hne
      exact (Finset.mem_filter.mp h₁).2.1.not_edgeAdj (Finset.mem_filter.mp h₂).2.1 hne
        ⟨a, (Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
    have hB : B.card ≤ 1 := Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ by
      by_contra hne
      exact (Finset.mem_filter.mp h₁).2.1.not_edgeAdj (Finset.mem_filter.mp h₂).2.1 hne
        ⟨b, (Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
    calc (E.filter fun e ↦ IsLocalMin E w e ∧ edgeAdj e s(a, b)).card
        ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 1 + 1 := Nat.add_le_add hA hB
      _ = 2 := rfl

/-- Pointwise double-counting inequality (`main.tex:615`): if `E' ⊆ E` deletes every edge adjacent
to a strict local minimum of `w` in `E`, then twice the number of removed edges is at least the sum
of inclusive edge degrees `d(e)` over strict local minima `e ∈ E`. -/
theorem two_mul_removed_ge_sum_edgeDeg {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (E E' : Finset (Sym2 V)) (w : Sym2 V → W) [DecidablePred (IsLocalMin E w)]
    (hsub : E' ⊆ E)
    (hrem : ∀ e : Sym2 V, IsLocalMin E w e → ∀ f : Sym2 V, edgeAdj e f → f ∉ E') :
    ∑ e ∈ E, (if IsLocalMin E w e then edgeDeg E e else 0) ≤ 2 * (E.card - E'.card) := by
  classical
  have h1 : ∑ e ∈ E, (if IsLocalMin E w e then edgeDeg E e else 0) =
      ∑ e ∈ E, ∑ f ∈ E \ E', (if IsLocalMin E w e ∧ edgeAdj e f then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hmin : IsLocalMin E w e
    · simp only [hmin, ↓reduceIte, true_and, edgeDeg_eq]
      have hfilt : E.filter (fun f ↦ edgeAdj e f) = (E \ E').filter (fun f ↦ edgeAdj e f) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨hfE, hadj⟩ ↦ ⟨⟨hfE, hrem e hmin f hadj⟩, hadj⟩,
          fun ⟨⟨hfE, _⟩, hadj⟩ ↦ ⟨hfE, hadj⟩⟩
      rw [hfilt, Finset.card_filter]
    · simp [hmin]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ f ∈ E \ E',
      ∑ e ∈ E, (if IsLocalMin E w e ∧ edgeAdj e f then (1 : ℕ) else 0) ≤ 2 := by
    intro f _
    have hcard : ∑ e ∈ E, (if IsLocalMin E w e ∧ edgeAdj e f then (1 : ℕ) else 0) =
        (E.filter fun e ↦ IsLocalMin E w e ∧ edgeAdj e f).card := by
      rw [Finset.card_filter]
    rw [hcard]
    exact card_filter_localMin_adj_le_two E w f
  calc ∑ f ∈ E \ E', ∑ e ∈ E, (if IsLocalMin E w e ∧ edgeAdj e f then (1 : ℕ) else 0)
      ≤ ∑ _f ∈ E \ E', (2 : ℕ) := Finset.sum_le_sum h2
    _ = 2 * (E \ E').card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = 2 * (E.card - E'.card) := by rw [Finset.card_sdiff_of_subset hsub]

/-- Extending an edge-weight assignment on `G.edgeFinset` to `Sym2 V` using a default value `w₀`
off `G.edgeFinset`. -/
def extendEdgeWeight {V W : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w₀ : W) (w : G.edgeFinset → W) (e : Sym2 V) : W :=
  if h : e ∈ G.edgeFinset then w ⟨e, h⟩ else w₀

/-- Combinatorial sum form of the **Expected Edge-Removal Lemma** (`main.tex:607`): averaging over
all injective edge-weight assignments `w : G.edgeFinset → W`, any transition removing all edges
adjacent to strict local minima removes at least half the edges of `E` in expectation. -/
theorem two_mul_sum_removed_ge {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [LinearOrder W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w₀ : W)
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset)
    (next : (G.edgeFinset → W) → Finset (Sym2 V))
    (hsub : ∀ w : G.edgeFinset → W, Function.Injective w → next w ⊆ E)
    (hrem : ∀ w : G.edgeFinset → W, Function.Injective w →
      ∀ e : Sym2 V, IsLocalMin E (extendEdgeWeight G w₀ w) e →
        ∀ f : Sym2 V, edgeAdj e f → f ∉ next w) :
    let Inj := (Finset.univ : Finset (G.edgeFinset → W)).filter Function.Injective
    E.card * Inj.card ≤ 2 * ∑ w ∈ Inj, (E.card - (next w).card) := by
  classical
  intro Inj
  have hcount : ∀ e ∈ E,
      (Inj.filter fun w ↦ IsLocalMin E (extendEdgeWeight G w₀ w) e).card * edgeDeg E e =
        Inj.card := by
    intro e he
    let S : Finset G.edgeFinset := Finset.univ.filter fun x ↦ x.1 ∈ E ∧ edgeAdj e x.1
    have hu : (⟨e, hE he⟩ : G.edgeFinset) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, edgeAdj_refl e⟩
    have hScard : S.card = edgeDeg E e := by
      rw [edgeDeg_eq]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro f hf
        have hfp := Finset.mem_filter.mp hf
        exact ⟨⟨f, hE hfp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp.1, hfp.2⟩, rfl⟩
    have hfilt_eq : (Inj.filter fun w ↦ IsLocalMin E (extendEdgeWeight G w₀ w) e) =
        (Inj.filter fun w ↦ ∀ x ∈ S, x ≠ ⟨e, hE he⟩ → w ⟨e, hE he⟩ < w x) := by
      ext w
      rw [Finset.mem_filter, Finset.mem_filter (s := Inj)]
      refine and_congr_right fun _ ↦ ?_
      simp only [isLocalMin_iff, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hmin x ⟨hxE, hadj⟩ hne
        have h1 := hmin.2 x.1 hxE hadj (fun h ↦ hne (Subtype.ext h))
        simpa only [extendEdgeWeight, hE he, x.2, ↓reduceDIte] using h1
      · intro hmin
        refine ⟨he, fun e' he' hadj hne ↦ ?_⟩
        have h1 := hmin ⟨e', hE he'⟩ ⟨he', hadj⟩ (fun h ↦ hne (congrArg Subtype.val h))
        simpa only [extendEdgeWeight, hE he, hE he', ↓reduceDIte] using h1
    rw [hfilt_eq, ← hScard]
    exact card_filter_injective_least_mul_card hu
  calc E.card * Inj.card
      = ∑ _e ∈ E, Inj.card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ e ∈ E, (Inj.filter fun w ↦ IsLocalMin E (extendEdgeWeight G w₀ w) e).card * edgeDeg E e :=
        Finset.sum_congr rfl fun e he ↦ (hcount e he).symm
    _ = ∑ e ∈ E, ∑ w ∈ Inj,
          (if IsLocalMin E (extendEdgeWeight G w₀ w) e then edgeDeg E e else 0) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ = ∑ w ∈ Inj, ∑ e ∈ E,
          (if IsLocalMin E (extendEdgeWeight G w₀ w) e then edgeDeg E e else 0) :=
        Finset.sum_comm
    _ ≤ ∑ w ∈ Inj, 2 * (E.card - (next w).card) :=
        Finset.sum_le_sum fun w hw ↦
          two_mul_removed_ge_sum_edgeDeg E (next w) (extendEdgeWeight G w₀ w)
            (hsub w (Finset.mem_filter.mp hw).2) (hrem w (Finset.mem_filter.mp hw).2)
    _ = 2 * ∑ w ∈ Inj, (E.card - (next w).card) := (Finset.mul_sum _ _ _).symm

/-- Remaining-edges corollary of `two_mul_sum_removed_ge`: summing remaining edges over all
injective edge-weight assignments gives at most `|E| / 2` edges in expectation. -/
theorem two_mul_sum_remaining_le {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [LinearOrder W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w₀ : W)
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset)
    (next : (G.edgeFinset → W) → Finset (Sym2 V))
    (hsub : ∀ w : G.edgeFinset → W, Function.Injective w → next w ⊆ E)
    (hrem : ∀ w : G.edgeFinset → W, Function.Injective w →
      ∀ e : Sym2 V, IsLocalMin E (extendEdgeWeight G w₀ w) e →
        ∀ f : Sym2 V, edgeAdj e f → f ∉ next w) :
    let Inj := (Finset.univ : Finset (G.edgeFinset → W)).filter Function.Injective
    2 * ∑ w ∈ Inj, (next w).card ≤ E.card * Inj.card := by
  classical
  intro Inj
  have hge : E.card * Inj.card ≤ 2 * ∑ w ∈ Inj, (E.card - (next w).card) :=
    two_mul_sum_removed_ge G w₀ E hE next hsub hrem
  have hadd : (∑ w ∈ Inj, (E.card - (next w).card)) + (∑ w ∈ Inj, (next w).card) =
      E.card * Inj.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ w ∈ Inj, (E.card - (next w).card + (next w).card)
        = ∑ _w ∈ Inj, E.card := Finset.sum_congr rfl fun w hw ↦
            Nat.sub_add_cancel (Finset.card_le_card (hsub w (Finset.mem_filter.mp hw).2))
      _ = E.card * Inj.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Lemma (`main.tex:607`, abstract expectation form)**: over a uniform injective edge-weight
assignment `w : G.edgeFinset → W`, any transition removing all edges adjacent to strict local
minima removes at least `|E| / 2` edges in expectation. -/
theorem lem_expected_edges_removed_of_localMin {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [LinearOrder W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w₀ : W)
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset)
    (next : (G.edgeFinset → W) → Finset (Sym2 V))
    (hsub : ∀ w : G.edgeFinset → W, Function.Injective w → next w ⊆ E)
    (hrem : ∀ w : G.edgeFinset → W, Function.Injective w →
      ∀ e : Sym2 V, IsLocalMin E (extendEdgeWeight G w₀ w) e →
        ∀ f : Sym2 V, edgeAdj e f → f ∉ next w)
    (hInj_pos : 0 < ((Finset.univ : Finset (G.edgeFinset → W)).filter Function.Injective).card) :
    let Inj := (Finset.univ : Finset (G.edgeFinset → W)).filter Function.Injective
    (E.card : ℝ) / 2 ≤
      (∑ w ∈ Inj, ((E.card - (next w).card : ℕ) : ℝ)) / (Inj.card : ℝ) := by
  intro Inj
  have hnat := two_mul_sum_removed_ge G w₀ E hE next hsub hrem
  have hpos : (0 : ℝ) < (Inj.card : ℝ) := Nat.cast_pos.mpr hInj_pos
  have hR : (E.card : ℝ) * (Inj.card : ℝ) ≤
      2 * ∑ w ∈ Inj, ((E.card - (next w).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
  linarith

end ExpectedEdgeRemoval

/-! ### Factoring Local Randomness and Lemma `lem:bcongestmatching` (`main.tex:619`) -/

section BCongestMaximalMatching

/-- Maps each edge `s(u, v)` to the coordinate `(hi, nodeID lo)` where the higher-ID endpoint
stores its sampled weight for that edge (`main.tex:560`). -/
private def edgeHiLo {V : Type*} {n : ℕ}
    (nodeID : V → Fin (n ^ 4)) (hinj : Function.Injective nodeID)
    (e : Sym2 V) : V × Fin (n ^ 4) :=
  e.lift ⟨fun u v ↦ if nodeID v < nodeID u then (u, nodeID v) else (v, nodeID u), by
    intro u v
    by_cases h1 : nodeID v < nodeID u
    · have h2 : ¬ nodeID u < nodeID v := not_lt_of_gt h1
      simp [h1, h2]
    · by_cases h2 : nodeID u < nodeID v
      · simp [h1, h2]
      · have heq : nodeID u = nodeID v := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        have huv : u = v := hinj heq
        subst huv
        simp⟩

private theorem edgeHiLo_injective {V : Type*} {n : ℕ}
    (nodeID : V → Fin (n ^ 4)) (hinj : Function.Injective nodeID) :
    Function.Injective (edgeHiLo nodeID hinj) := by
  intro e₁ e₂ heq
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      simp only [edgeHiLo, Sym2.lift_mk] at heq
      split_ifs at heq with h1 h2 h2
      · obtain ⟨rfl, hv⟩ := Prod.mk.inj heq
        rw [hinj hv]
      · obtain ⟨rfl, hv⟩ := Prod.mk.inj heq
        rw [hinj hv, Sym2.eq_swap]
      · obtain ⟨rfl, hv⟩ := Prod.mk.inj heq
        rw [hinj hv, Sym2.eq_swap]
      · obtain ⟨rfl, hv⟩ := Prod.mk.inj heq
        rw [hinj hv]

private theorem edgeWeightOfRand_eq_edgeHiLo {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {nodeID : V → Fin ((Fintype.card V) ^ 4)} (hinj : Function.Injective nodeID)
    (r : V → Fin (mmNumIters (Fintype.card V)) →
      Fin ((Fintype.card V) ^ 4) → Fin ((Fintype.card V) ^ 9))
    (i : Fin (mmNumIters (Fintype.card V))) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    edgeWeightOfRand nodeID r i e =
      r (edgeHiLo nodeID hinj e).1 i (edgeHiLo nodeID hinj e).2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)).mp he
    have hne : nodeID u ≠ nodeID v := fun h ↦ G.ne_of_adj hadj (hinj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Sym2.eq_swap, edgeWeightOfRand_mk_of_lt hlt]
      simp [edgeHiLo, hlt]
    · rw [edgeWeightOfRand_mk_of_lt hgt]
      simp [edgeHiLo, hgt]

/-- Equivalence factoring the local randomness table `∀ v, (bcongestMMProtocol V).Rand v` into the
per-iteration edge weights on `G.edgeFinset` and the remaining unused coordinates. -/
private noncomputable def mmRandEquiv {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID) :
    (∀ v : V, (bcongestMMProtocol V).Rand v) ≃
      (Fin (mmNumIters (Fintype.card V)) → G.edgeFinset → Fin ((Fintype.card V) ^ 9)) ×
      (Fin (mmNumIters (Fintype.card V)) →
        { p : V × Fin ((Fintype.card V) ^ 4) // p ∉ G.edgeFinset.image (edgeHiLo nodeID hinj) } →
        Fin ((Fintype.card V) ^ 9)) := by
  classical
  let n := Fintype.card V
  let R := mmNumIters n
  let Used : Finset (V × Fin (n ^ 4)) := G.edgeFinset.image (edgeHiLo nodeID hinj)
  let Rest := { p : V × Fin (n ^ 4) // p ∉ Used }
  let invEdge : ∀ p : V × Fin (n ^ 4), p ∈ Used → G.edgeFinset := fun p hp ↦
    ⟨Classical.choose (Finset.mem_image.mp hp),
      (Classical.choose_spec (Finset.mem_image.mp hp)).1⟩
  have hinv_spec : ∀ (p : V × Fin (n ^ 4)) (hp : p ∈ Used),
      edgeHiLo nodeID hinj (invEdge p hp).1 = p := fun p hp ↦
    (Classical.choose_spec (Finset.mem_image.mp hp)).2
  have hinv_left : ∀ (e : G.edgeFinset) (hp : edgeHiLo nodeID hinj e.1 ∈ Used),
      invEdge (edgeHiLo nodeID hinj e.1) hp = e := fun e hp ↦
    Subtype.ext (edgeHiLo_injective nodeID hinj (hinv_spec _ hp))
  exact
    { toFun := fun r ↦
        (fun i e ↦ r (edgeHiLo nodeID hinj e.1).1 i (edgeHiLo nodeID hinj e.1).2,
         fun i q ↦ r q.1.1 i q.1.2)
      invFun := fun qr v i idU ↦
        if hp : (v, idU) ∈ Used then qr.1 i (invEdge (v, idU) hp)
        else qr.2 i ⟨(v, idU), hp⟩
      left_inv := fun r ↦ by
        funext v i idU
        dsimp only
        split_ifs with hp
        · have hspec := hinv_spec (v, idU) hp
          have h1 : (edgeHiLo nodeID hinj (invEdge (v, idU) hp).1).1 = v :=
            congrArg Prod.fst hspec
          have h2 : (edgeHiLo nodeID hinj (invEdge (v, idU) hp).1).2 = idU :=
            congrArg Prod.snd hspec
          rw [h1, h2]
        · rfl
      right_inv := fun ⟨w, rest⟩ ↦ by
        ext i e
        · dsimp only
          have hmem : edgeHiLo nodeID hinj e.1 ∈ Used := Finset.mem_image_of_mem _ e.2
          simp only [Prod.mk.eta, hmem, ↓reduceDIte, hinv_left e hmem]
        · dsimp only
          have hnot : e.1 ∉ Used := e.2
          simp only [Prod.mk.eta, hnot, ↓reduceDIte] }

private theorem edgeWeightOfRand_mmRandEquiv_symm {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID)
    (w : Fin (mmNumIters (Fintype.card V)) → G.edgeFinset → Fin ((Fintype.card V) ^ 9))
    (rest : Fin (mmNumIters (Fintype.card V)) →
      { p : V × Fin ((Fintype.card V) ^ 4) // p ∉ G.edgeFinset.image (edgeHiLo nodeID hinj) } →
      Fin ((Fintype.card V) ^ 9))
    (i : Fin (mmNumIters (Fintype.card V))) (e : G.edgeFinset) :
    edgeWeightOfRand nodeID ((mmRandEquiv G nodeID hinj).symm (w, rest)) i e.1 = w i e := by
  rw [edgeWeightOfRand_eq_edgeHiLo hinj _ i e.2]
  have hr := (mmRandEquiv G nodeID hinj).apply_symm_apply (w, rest)
  exact congrFun (congrFun (congrArg Prod.fst hr) i) e

/-- Replaces the iteration-`k` edge weights of `r₀` on `G.edgeFinset` with `w`, leaving all other
iterations and unused coordinates unchanged. -/
noncomputable def mmUpdateIterWeights {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID)
    (r₀ : ∀ v : V, (bcongestMMProtocol V).Rand v)
    (k : Fin (mmNumIters (Fintype.card V)))
    (w : G.edgeFinset → Fin ((Fintype.card V) ^ 9)) :
    ∀ v : V, (bcongestMMProtocol V).Rand v :=
  (mmRandEquiv G nodeID hinj).symm
    (Function.update (mmRandEquiv G nodeID hinj r₀).1 k w,
     (mmRandEquiv G nodeID hinj r₀).2)

/-- **Lemma (`main.tex:607`, concrete Algorithm `alg:bcongestMM` form)**: in any iteration
`k < mmNumIters n`, given any pre-iteration randomness table `r₀` fixing the current active graph
`E_k`, averaging over uniform distinct iteration-`k` edge weights `w : G.edgeFinset → Fin (n ^ 9)`
removes at least `|E_k| / 2` edges in expectation. -/
theorem lem_expected_edges_removed {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID)
    (r₀ : ∀ v : V, (bcongestMMProtocol V).Rand v)
    (k : ℕ) (hk : k < mmNumIters (Fintype.card V)) :
    let n := Fintype.card V
    let P := bcongestMMProtocol V
    let hk0 : 1 + 4 * k ≤ P.rounds := by
      change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let hk1 : 1 + 4 * (k + 1) ≤ P.rounds := by
      change 1 + 4 * (k + 1) ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let E_k := activeEdgeFinset G (execBroadcastCongestState G P nodeID r₀ (1 + 4 * k) hk0)
    let Inj := (Finset.univ : Finset (G.edgeFinset → Fin (n ^ 9))).filter Function.Injective
    let E_next (w : G.edgeFinset → Fin (n ^ 9)) :=
      activeEdgeFinset G
        (execBroadcastCongestState G P nodeID
          (mmUpdateIterWeights G nodeID hinj r₀ ⟨k, hk⟩ w) (1 + 4 * (k + 1)) hk1)
    (E_k.card : ℝ) / 2 ≤
      (∑ w ∈ Inj, ((E_k.card - (E_next w).card : ℕ) : ℝ)) / (Inj.card : ℝ) := by
  classical
  intro n P hk0 hk1 E_k Inj E_next
  have hpos9 : 0 < n ^ 9 := pow_pos (by omega) 9
  let w0 : Fin (n ^ 9) := ⟨0, hpos9⟩
  let rWith (w : G.edgeFinset → Fin (n ^ 9)) := mmUpdateIterWeights G nodeID hinj r₀ ⟨k, hk⟩ w
  have hE_sub : E_k ⊆ G.edgeFinset := activeEdgeFinset_subset G _
  have hsame_k : ∀ w : G.edgeFinset → Fin (n ^ 9),
      activeEdgeFinset G (execBroadcastCongestState G P nodeID (rWith w) (1 + 4 * k) hk0) =
        E_k := by
    intro w
    have hcongr := bcongestMM_iter_congr hn G nodeID hinj (rWith w) r₀ k (Nat.le_of_lt hk)
      fun j hj e he ↦ by
        change edgeWeightOfRand nodeID ((mmRandEquiv G nodeID hinj).symm _) j e = _
        rw [edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ j ⟨e, he⟩]
        have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hj
        rw [Function.update_of_ne hne, edgeWeightOfRand_eq_edgeHiLo hinj r₀ j he]
        rfl
    ext e
    simp only [E_k, mem_activeEdgeFinset]
    refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
    rw [(hcongr v).1]
  have hstep_sub : ∀ w : G.edgeFinset → Fin (n ^ 9), Function.Injective w → E_next w ⊆ E_k := by
    intro w _ e he
    have hinv := bcongestMM_iter_inv hn G nodeID hinj (rWith w) k (Nat.le_of_lt hk)
    have hact_mono := (bcongestMM_iter_step hn G nodeID hinj (rWith w) k hk hinv).2.1
    rw [← hsame_k w]
    rw [mem_activeEdgeFinset] at he ⊢
    exact ⟨he.1, fun v hv ↦ hact_mono v (he.2 v hv)⟩
  have hstep_rem : ∀ w : G.edgeFinset → Fin (n ^ 9), Function.Injective w →
      ∀ e : Sym2 V, IsLocalMin E_k (extendEdgeWeight G w0 w) e →
        ∀ f : Sym2 V, edgeAdj e f → f ∉ E_next w := by
    intro w hw e hmin f hadj
    by_cases hf : f ∈ E_k
    · have hinv := bcongestMM_iter_inv hn G nodeID hinj (rWith w) k (Nat.le_of_lt hk)
      have hrem := (bcongestMM_iter_step hn G nodeID hinj (rWith w) k hk hinv).2.2
      have hmin_r : IsLocalMin E_k (edgeWeightOfRand nodeID (rWith w) ⟨k, hk⟩) e := by
        refine ⟨hmin.1, fun e' he' hadj' hne' ↦ ?_⟩
        have h1 := hmin.2 e' he' hadj' hne'
        simp only [extendEdgeWeight, hE_sub hmin.1, hE_sub he', ↓reduceDIte] at h1
        change edgeWeightOfRand nodeID ((mmRandEquiv G nodeID hinj).symm _) ⟨k, hk⟩ e <
          edgeWeightOfRand nodeID ((mmRandEquiv G nodeID hinj).symm _) ⟨k, hk⟩ e'
        rw [edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ ⟨k, hk⟩ ⟨e, hE_sub hmin.1⟩,
          edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ ⟨k, hk⟩ ⟨e', hE_sub he'⟩,
          Function.update_self]
        exact h1
      have hsame_e := hsame_k w
      exact hrem e (hsame_e.symm ▸ hmin_r.1) (hsame_e.symm ▸ hmin_r) f (hsame_e.symm ▸ hf) hadj
    · exact fun hmem ↦ hf (hstep_sub w hw hmem)
  have hcard_edges_le : G.edgeFinset.card ≤ n ^ 9 := by
    have hdeg : 2 * G.edgeFinset.card ≤ n * n := by
      calc 2 * G.edgeFinset.card
          = ∑ v : V, G.degree v := (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
        _ ≤ ∑ _v : V, n := Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
        _ = n * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hn2 : n * n ≤ n ^ 9 := by
      have : n ^ 2 ≤ n ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    omega
  have hInj_pos : 0 < Inj.card := by
    rw [Finset.card_pos]
    let eFin : G.edgeFinset ≃ Fin (Fintype.card G.edgeFinset) := Fintype.equivFin G.edgeFinset
    have hcard_coe : Fintype.card G.edgeFinset = G.edgeFinset.card := Fintype.card_coe G.edgeFinset
    refine ⟨fun x ↦ ⟨(eFin x).1, lt_of_lt_of_le (hcard_coe ▸ (eFin x).2) hcard_edges_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x₁ x₂ h ↦ ?_⟩⟩
    exact eFin.injective (Fin.ext (congrArg (fun z : Fin (n ^ 9) ↦ z.1) h))
  exact lem_expected_edges_removed_of_localMin G w0 E_k hE_sub E_next hstep_sub hstep_rem hInj_pos

private theorem two_mul_card_edgeFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
  classical
  calc 2 * G.edgeFinset.card
      = ∑ v : V, G.degree v := (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
    _ ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
    _ = (Fintype.card V) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]

private theorem mm_badColl_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred fun w : Fin (mmNumIters (Fintype.card V)) → G.edgeFinset →
      Fin ((Fintype.card V) ^ 9) ↦ ∀ i, Function.Injective (w i)] :
    ((Finset.univ : Finset (Fin (mmNumIters (Fintype.card V)) → G.edgeFinset →
        Fin ((Fintype.card V) ^ 9))) \
      (Finset.univ.filter fun w ↦ ∀ i, Function.Injective (w i))).card *
        (Fintype.card V) ^ 4 ≤
      Fintype.card (Fin (mmNumIters (Fintype.card V)) → G.edgeFinset →
        Fin ((Fintype.card V) ^ 9)) := by
  classical
  let n := Fintype.card V
  let R := mmNumIters n
  let Ω := Fin R → G.edgeFinset → Fin (n ^ 9)
  let AllInj : Finset Ω := Finset.univ.filter fun w ↦ ∀ i : Fin R, Function.Injective (w i)
  change ((Finset.univ : Finset Ω) \ AllInj).card * n ^ 4 ≤ Fintype.card Ω
  let BadColl : Finset Ω := Finset.univ \ AllInj
  let Pairs := (Finset.univ : Finset (G.edgeFinset × G.edgeFinset)).filter fun p ↦ p.1 ≠ p.2
  let CollAt (i : Fin R) (p : G.edgeFinset × G.edgeFinset) : Finset Ω :=
    Finset.univ.filter fun w : Ω ↦ w i p.1 = w i p.2
  have hcover : BadColl ⊆
      (Finset.univ : Finset (Fin R)).biUnion fun i ↦ Pairs.biUnion fun p ↦ CollAt i p := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    have hnot : ¬ ∀ i : Fin R, Function.Injective (w i) := fun h ↦
      hw.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    push Not at hnot
    rcases hnot with ⟨i, hni⟩
    unfold Function.Injective at hni
    push Not at hni
    rcases hni with ⟨e₁, e₂, heq, hne⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  have hCollAt_card : ∀ (i : Fin R) (p : G.edgeFinset × G.edgeFinset), p ∈ Pairs →
      (CollAt i p).card * n ^ 9 = Fintype.card Ω := by
    intro i ⟨e₁, e₂⟩ hp
    have hne : e₁ ≠ e₂ := (Finset.mem_filter.mp hp).2
    have hprod : (CollAt i (e₁, e₂)).card * n ^ 9 =
        (CollAt i (e₁, e₂) ×ˢ (Finset.univ : Finset (Fin (n ^ 9)))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hprod, ← Finset.card_univ]
    refine Finset.card_bij
      (fun wv _ j e ↦ if j = i ∧ e = e₁ then wv.2 else wv.1 j e)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro ⟨w₁, v₁⟩ h₁ ⟨w₂, v₂⟩ h₂ hfun
      have hw₁ : w₁ i e₁ = w₁ i e₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
      have hw₂ : w₂ i e₁ = w₂ i e₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
      have hv : v₁ = v₂ := by
        have := congrFun (congrFun hfun i) e₁
        simpa using this
      have hw : w₁ = w₂ := by
        funext j e
        by_cases hje : j = i ∧ e = e₁
        · rcases hje with ⟨rfl, rfl⟩
          rw [hw₁, hw₂]
          have := congrFun (congrFun hfun j) e₂
          simpa [hne.symm] using this
        · have := congrFun (congrFun hfun j) e
          simpa [hje] using this
      exact Prod.ext hw hv
    · intro w _
      let w' : Ω := fun j e ↦ if j = i ∧ e = e₁ then w i e₂ else w j e
      refine ⟨(w', w i e₁), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w']⟩,
         Finset.mem_univ _⟩, ?_⟩
      funext j e
      by_cases hje : j = i ∧ e = e₁
      · rcases hje with ⟨rfl, rfl⟩; simp
      · simp [w', hje]
  have hPairs_card : Pairs.card ≤ G.edgeFinset.card * G.edgeFinset.card := by
    calc Pairs.card ≤ (Finset.univ : Finset (G.edgeFinset × G.edgeFinset)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = G.edgeFinset.card * G.edgeFinset.card := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
  have hsum_le : BadColl.card * n ^ 9 ≤ R * Pairs.card * Fintype.card Ω := by
    calc BadColl.card * n ^ 9
        ≤ (∑ i : Fin R, (Pairs.biUnion fun p ↦ CollAt i p).card) * n ^ 9 :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
      _ ≤ (∑ i : Fin R, ∑ p ∈ Pairs, (CollAt i p).card) * n ^ 9 :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      _ = ∑ i : Fin R, ∑ p ∈ Pairs, ((CollAt i p).card * n ^ 9) := by
          simp_rw [Finset.sum_mul]
      _ = ∑ _i : Fin R, ∑ _p ∈ Pairs, Fintype.card Ω :=
          Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun p hp ↦ hCollAt_card i p hp
      _ = R * Pairs.card * Fintype.card Ω := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hRPairs : R * Pairs.card ≤ n ^ 5 := by
    have hclog : Nat.clog 2 n ≤ n :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    have h2m : 2 * G.edgeFinset.card ≤ n ^ 2 := two_mul_card_edgeFinset_le G
    have h4p : 4 * Pairs.card ≤ n ^ 4 := by
      calc 4 * Pairs.card
          ≤ 4 * (G.edgeFinset.card * G.edgeFinset.card) := Nat.mul_le_mul_left 4 hPairs_card
        _ = (2 * G.edgeFinset.card) ^ 2 := by ring
        _ ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left h2m 2
        _ = n ^ 4 := by ring
    calc R * Pairs.card = Nat.clog 2 n * (4 * Pairs.card) := by
          change 4 * Nat.clog 2 n * Pairs.card = _; ring
      _ ≤ n * n ^ 4 := Nat.mul_le_mul hclog h4p
      _ = n ^ 5 := by ring
  have hmul : BadColl.card * n ^ 4 * n ^ 5 ≤ Fintype.card Ω * n ^ 5 := by
    calc BadColl.card * n ^ 4 * n ^ 5
        = BadColl.card * n ^ 9 := by ring
      _ ≤ R * Pairs.card * Fintype.card Ω := hsum_le
      _ ≤ n ^ 5 * Fintype.card Ω := Nat.mul_le_mul_right _ hRPairs
      _ = Fintype.card Ω * n ^ 5 := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) 5)

/-- **Lemma `lem:bcongestmatching`** (`main.tex:619`): Algorithm `alg:bcongestMM` computes a maximal
matching in `1 + 16 ⌈log₂ n⌉` ($O(\log n)$) rounds of `Broadcast CONGEST` with `20 ⌈log₂ n⌉`-bit
messages, succeeding with probability at least $1 - n^{-2} - n^{-4}$ on every $n$-vertex graph
($n \ge 2$) with injective IDs in `Fin (n ^ 4)`. -/
theorem lem_bcongestmatching {V : Type*} [Fintype V] [Nonempty V]
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID) :
    (bcongestMMProtocol V).rounds = 1 + 16 * Nat.clog 2 (Fintype.card V) ∧
    1 - (Fintype.card V : ℝ) ^ (-2 : ℤ) - (Fintype.card V : ℝ) ^ (-4 : ℤ) ≤
      ((runBroadcastCongest G (bcongestMMProtocol V) nodeID).toOuterMeasure
        {out | IsMaximalMatchingOutput G nodeID out}).toReal := by
  classical
  refine ⟨bcongestMMRounds_eq (Fintype.card V), ?_⟩
  let n := Fintype.card V
  let R := mmNumIters n
  let P := bcongestMMProtocol V
  let eR := mmRandEquiv G nodeID hinj
  let Ω := Fin R → G.edgeFinset → Fin (n ^ 9)
  let RestType := Fin R →
    { p : V × Fin (n ^ 4) // p ∉ G.edgeFinset.image (edgeHiLo nodeID hinj) } → Fin (n ^ 9)
  have hpos9 : 0 < n ^ 9 := pow_pos (by omega) 9
  let w0 : Fin (n ^ 9) := ⟨0, hpos9⟩
  let rest0 : RestType := fun _ _ ↦ w0
  let randOfW : Ω → ∀ v : V, P.Rand v := fun w ↦ eR.symm (w, rest0)
  let Inj : Finset (G.edgeFinset → Fin (n ^ 9)) := Finset.univ.filter Function.Injective
  let AllInj : Finset Ω := Finset.univ.filter fun w ↦ ∀ i : Fin R, Function.Injective (w i)
  let activeAt (k : ℕ) (hk : k ≤ R) (w : Ω) : Finset (Sym2 V) :=
    activeEdgeFinset G (execBroadcastCongestState G P nodeID (randOfW w) (1 + 4 * k)
      (by
        change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V)
        dsimp only [R, n] at hk
        omega))
  -- Step 1: Inductive expectation decay on `AllInj`: `2^k * ∑ |E_k(w)| ≤ m * |AllInj|`.
  have hdecay : ∀ (k : ℕ) (hk : k ≤ R),
      2 ^ k * ∑ w ∈ AllInj, (activeAt k hk w).card ≤ G.edgeFinset.card * AllInj.card := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [pow_zero, one_mul]
      calc ∑ w ∈ AllInj, (activeAt 0 hk w).card
          ≤ ∑ _w ∈ AllInj, G.edgeFinset.card :=
            Finset.sum_le_sum fun w _ ↦ Finset.card_le_card (activeEdgeFinset_subset G _)
        _ = G.edgeFinset.card * AllInj.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    | succ k ih =>
      intro hk
      have hk_lt : k < R := by omega
      have hk_le : k ≤ R := Nat.le_of_lt hk_lt
      let i0 : Fin R := ⟨k, hk_lt⟩
      let Others := { i : Fin R // i ≠ i0 } → Inj
      let combine : Others × Inj → Ω := fun p i ↦
        if h : i = i0 then p.2.1 else (p.1 ⟨i, h⟩).1
      have hsum_split : ∀ f : Ω → ℕ,
          ∑ w ∈ AllInj, f w = ∑ q : Others, ∑ g ∈ Inj,
            f (fun i ↦ if h : i = i0 then g else (q ⟨i, h⟩).1) := by
        intro f
        have hbij : ∑ w ∈ AllInj, f w =
            ∑ p ∈ (Finset.univ : Finset (Others × Inj)), f (combine p) := by
          refine Finset.sum_bij
            (fun w hw ↦
              (fun j ↦ ⟨w j.1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2 j.1⟩⟩,
               ⟨w i0, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2 i0⟩⟩))
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro w₁ _ w₂ _ h
            funext i
            by_cases hi : i = i0
            · subst hi
              exact congrArg Subtype.val (congrArg Prod.snd h)
            · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨i, hi⟩)
          · intro p _
            refine ⟨combine p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩, ?_⟩
            · dsimp only [combine]
              split_ifs
              · exact (Finset.mem_filter.mp p.2.2).2
              · exact (Finset.mem_filter.mp (p.1 ⟨i, _⟩).2).2
            · ext i
              · simp [combine, i.2]
              · simp [combine]
          · intro w _
            congr 1
            funext i
            by_cases hi : i = i0 <;> simp [combine, hi]
        rw [hbij, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        exact Finset.sum_coe_sort Inj (fun g ↦ f (fun i ↦ if h : i = i0 then g else (q ⟨i, h⟩).1))
      have hstep_sum :
          2 * ∑ w ∈ AllInj, (activeAt (k + 1) hk w).card ≤
            ∑ w ∈ AllInj, (activeAt k hk_le w).card := by
        rw [hsum_split (fun w ↦ (activeAt (k + 1) hk w).card),
          hsum_split (fun w ↦ (activeAt k hk_le w).card), Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        let wBase : Ω := fun i ↦ if h : i = i0 then (fun _ ↦ ⟨0, hpos9⟩) else (q ⟨i, h⟩).1
        let E0 := activeAt k hk_le wBase
        have hsame_q : ∀ g : G.edgeFinset → Fin (n ^ 9),
            activeAt k hk_le (fun i ↦ if h : i = i0 then g else (q ⟨i, h⟩).1) = E0 := by
          intro g
          have hcongr := bcongestMM_iter_congr hn G nodeID hinj
            (randOfW (fun i ↦ if h : i = i0 then g else (q ⟨i, h⟩).1)) (randOfW wBase) k hk_le
            fun j hj e he ↦ by
              rw [edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ j ⟨e, he⟩,
                edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ j ⟨e, he⟩]
              have hne : j ≠ i0 := fun h ↦ by simp [i0, h] at hj
              simp [wBase, hne]
          ext e
          simp only [activeAt, E0, mem_activeEdgeFinset]
          exact and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ by rw [(hcongr v).1]
        have hE0_sub : E0 ⊆ G.edgeFinset := activeEdgeFinset_subset G _
        let nextQ (g : G.edgeFinset → Fin (n ^ 9)) : Finset (Sym2 V) :=
          activeAt (k + 1) hk (fun i ↦ if h : i = i0 then g else (q ⟨i, h⟩).1)
        have hnext_sub : ∀ g, Function.Injective g → nextQ g ⊆ E0 := by
          intro g _ e he
          let wg : Ω := fun i ↦ if h : i = i0 then g else (q ⟨i, h⟩).1
          have hinv := bcongestMM_iter_inv hn G nodeID hinj (randOfW wg) k hk_le
          have hact_mono := (bcongestMM_iter_step hn G nodeID hinj (randOfW wg) k hk_lt hinv).2.1
          rw [← hsame_q g]
          rw [mem_activeEdgeFinset] at he ⊢
          exact ⟨he.1, fun v hv ↦ hact_mono v (he.2 v hv)⟩
        have hnext_rem : ∀ g, Function.Injective g →
            ∀ e : Sym2 V, IsLocalMin E0 (extendEdgeWeight G w0 g) e →
              ∀ f : Sym2 V, edgeAdj e f → f ∉ nextQ g := by
          intro g hg e hmin f hadj
          by_cases hf : f ∈ E0
          · let wg : Ω := fun i ↦ if h : i = i0 then g else (q ⟨i, h⟩).1
            have hinv := bcongestMM_iter_inv hn G nodeID hinj (randOfW wg) k hk_le
            have hr := (bcongestMM_iter_step hn G nodeID hinj (randOfW wg) k hk_lt hinv).2.2
            have hmin_r : IsLocalMin E0 (edgeWeightOfRand nodeID (randOfW wg) i0) e := by
              refine ⟨hmin.1, fun e' he' hadj' hne' ↦ ?_⟩
              have h1 := hmin.2 e' he' hadj' hne'
              simp only [extendEdgeWeight, hE0_sub hmin.1, hE0_sub he', ↓reduceDIte] at h1
              rw [edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ i0 ⟨e, hE0_sub hmin.1⟩,
                edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ i0 ⟨e', hE0_sub he'⟩]
              simp only [wg, ↓reduceDIte]
              exact h1
            have hsame_g : activeEdgeFinset G
                (execBroadcastCongestState G P nodeID (randOfW wg) (1 + 4 * k)
                  (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V)
                      dsimp only [R, n] at hk_le; omega)) = E0 := hsame_q g
            exact hr e (hsame_g.symm ▸ hmin_r.1) (hsame_g.symm ▸ hmin_r) f (hsame_g.symm ▸ hf) hadj
          · exact fun hmem ↦ hf (hnext_sub g hg hmem)
        have hrem_le := two_mul_sum_remaining_le G w0 E0 hE0_sub nextQ hnext_sub hnext_rem
        calc 2 * ∑ g ∈ Inj, (nextQ g).card
            ≤ E0.card * Inj.card := hrem_le
          _ = ∑ _g ∈ Inj, E0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ g ∈ Inj, (activeAt k hk_le (fun i ↦ if h : i = i0 then g else (q ⟨i, h⟩).1)).card :=
              Finset.sum_congr rfl fun g _ ↦ congrArg Finset.card (hsame_q g).symm
      calc 2 ^ (k + 1) * ∑ w ∈ AllInj, (activeAt (k + 1) hk w).card
          = 2 ^ k * (2 * ∑ w ∈ AllInj, (activeAt (k + 1) hk w).card) := by ring
        _ ≤ 2 ^ k * ∑ w ∈ AllInj, (activeAt k hk_le w).card :=
            Nat.mul_le_mul_left _ hstep_sum
        _ ≤ G.edgeFinset.card * AllInj.card := ih hk_le
  -- Step 2: Markov bound on `AllInj ∩ {w | activeAt R le_rfl w ≠ ∅}`.
  let BadNonEmpty : Finset Ω := AllInj.filter fun w ↦ (activeAt R le_rfl w).Nonempty
  have hBadNonEmpty_card : BadNonEmpty.card * n ^ 2 ≤ Fintype.card Ω := by
    have hmarkov : BadNonEmpty.card * 2 ^ R ≤ G.edgeFinset.card * AllInj.card := by
      calc BadNonEmpty.card * 2 ^ R
          = 2 ^ R * ∑ _w ∈ BadNonEmpty, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, mul_comm]
        _ ≤ 2 ^ R * ∑ w ∈ BadNonEmpty, (activeAt R le_rfl w).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun w hw ↦
              Finset.card_pos.mpr (Finset.mem_filter.mp hw).2)
        _ ≤ 2 ^ R * ∑ w ∈ AllInj, (activeAt R le_rfl w).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ ≤ G.edgeFinset.card * AllInj.card := hdecay R le_rfl
    have h2R : n ^ 4 ≤ 2 ^ R := by
      have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
      calc n ^ 4 ≤ (2 ^ Nat.clog 2 n) ^ 4 := Nat.pow_le_pow_left hpow 4
        _ = 2 ^ R := by rw [← pow_mul, mul_comm]; rfl
    have hm_le : G.edgeFinset.card ≤ n ^ 2 := by
      have h2m : 2 * G.edgeFinset.card ≤ n ^ 2 := two_mul_card_edgeFinset_le G
      omega
    have hAll_le : AllInj.card ≤ Fintype.card Ω := Finset.card_le_univ AllInj
    have hmul : BadNonEmpty.card * n ^ 2 * n ^ 2 ≤ Fintype.card Ω * n ^ 2 := by
      calc BadNonEmpty.card * n ^ 2 * n ^ 2
          = BadNonEmpty.card * n ^ 4 := by ring
        _ ≤ BadNonEmpty.card * 2 ^ R := Nat.mul_le_mul_left _ h2R
        _ ≤ G.edgeFinset.card * AllInj.card := hmarkov
        _ ≤ n ^ 2 * Fintype.card Ω := Nat.mul_le_mul hm_le hAll_le
        _ = Fintype.card Ω * n ^ 2 := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) 2)
  -- Step 3: Union bound on non-injective edge weight tables `Ω \ AllInj`.
  let BadColl : Finset Ω := Finset.univ \ AllInj
  have hBadColl_card : BadColl.card * n ^ 4 ≤ Fintype.card Ω := mm_badColl_card_le hn G
  -- Step 4: Translate the counting bounds on `Ω` into the `runBroadcastCongest` probability.
  let GoodW : Finset Ω := AllInj.filter fun w ↦ activeAt R le_rfl w = ∅
  have hGood_cover : (Finset.univ : Finset Ω) ⊆ GoodW ∪ (BadNonEmpty ∪ BadColl) := by
    intro w _
    by_cases hAll : w ∈ AllInj
    · by_cases hE : activeAt R le_rfl w = ∅
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAll, hE⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hAll, Finset.nonempty_iff_ne_empty.mpr hE⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hAll⟩))
  have hGood_card : Fintype.card Ω ≤ GoodW.card + BadNonEmpty.card + BadColl.card := by
    have h1 := Finset.card_le_card hGood_cover
    rw [Finset.card_univ] at h1
    have h2 := (Finset.card_union_le GoodW (BadNonEmpty ∪ BadColl)).trans
      (Nat.add_le_add_left (Finset.card_union_le BadNonEmpty BadColl) _)
    omega
  have hGood_valid : ∀ (w : Ω) (rest : RestType), w ∈ GoodW →
      IsMaximalMatchingOutput G nodeID (execBroadcastCongest G P nodeID (eR.symm (w, rest))) := by
    intro w rest hw
    have hempty_w : activeAt R le_rfl w = ∅ := (Finset.mem_filter.mp hw).2
    have hcongr := bcongestMM_iter_congr hn G nodeID hinj (eR.symm (w, rest)) (randOfW w) R le_rfl
      fun j _ e he ↦ by
        rw [edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ j ⟨e, he⟩,
          edgeWeightOfRand_mmRandEquiv_symm G nodeID hinj _ _ j ⟨e, he⟩]
    refine isMaximalMatchingOutput_of_activeEdgeFinset_empty hn G nodeID hinj (eR.symm (w, rest)) ?_
    ext e
    simp only [mem_activeEdgeFinset, Finset.notMem_empty, iff_false, not_and]
    intro he hact
    have hmem : e ∈ activeAt R le_rfl w := by
      refine mem_activeEdgeFinset.mpr ⟨he, fun v hv ↦ ?_⟩
      rw [← (hcongr v).1]
      exact hact v hv
    rw [hempty_w] at hmem
    exact Finset.notMem_empty _ hmem
  let μ := Cslib.Probability.PMF.uniformOfFintype (∀ v : V, P.Rand v)
  have hprob_eq : ((runBroadcastCongest G P nodeID).toOuterMeasure
      {out | IsMaximalMatchingOutput G nodeID out}).toReal =
      ∑ r : ∀ v : V, P.Rand v,
        (if IsMaximalMatchingOutput G nodeID (execBroadcastCongest G P nodeID r) then
          (μ r).toReal else 0) := by
    rw [runBroadcastCongest_toOuterMeasure_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rfl
  have hμ_val : ∀ r : ∀ v : V, P.Rand v,
      (μ r).toReal = 1 / (Fintype.card (∀ v : V, P.Rand v) : ℝ) := by
    intro r
    simp only [μ, Cslib.Probability.PMF.uniformOfFintype_apply, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hcard_prod : (Fintype.card (∀ v : V, P.Rand v) : ℝ) =
      (Fintype.card Ω : ℝ) * (Fintype.card RestType : ℝ) := by
    rw [← Nat.cast_mul, ← Fintype.card_prod]
    exact_mod_cast Fintype.card_congr eR
  have hRest_pos : (0 : ℝ) < (Fintype.card RestType : ℝ) := by
    have : Nonempty RestType := ⟨rest0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : Nonempty Ω := ⟨fun _ _ ↦ ⟨0, hpos9⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hprob_ge : (GoodW.card : ℝ) / (Fintype.card Ω : ℝ) ≤
      ((runBroadcastCongest G P nodeID).toOuterMeasure
        {out | IsMaximalMatchingOutput G nodeID out}).toReal := by
    rw [hprob_eq]
    have hsum_ge :
        ∑ q : Ω × RestType,
          (if q.1 ∈ GoodW then (1 / (Fintype.card (∀ v : V, P.Rand v) : ℝ)) else 0) ≤
        ∑ q : Ω × RestType,
          (if IsMaximalMatchingOutput G nodeID
              (execBroadcastCongest G P nodeID (eR.symm q)) then
            (μ (eR.symm q)).toReal else 0) := by
      refine Finset.sum_le_sum fun ⟨w, rest⟩ _ ↦ ?_
      rw [hμ_val]
      split_ifs with hw hvalid
      · exact le_rfl
      · exact absurd (hGood_valid w rest hw) hvalid
      · positivity
      · exact le_rfl
    have hsum_eq :
        ∑ r : ∀ v : V, P.Rand v,
          (if IsMaximalMatchingOutput G nodeID (execBroadcastCongest G P nodeID r) then
            (μ r).toReal else 0) =
        ∑ q : Ω × RestType,
          (if IsMaximalMatchingOutput G nodeID
              (execBroadcastCongest G P nodeID (eR.symm q)) then
            (μ (eR.symm q)).toReal else 0) :=
      Fintype.sum_equiv eR _ _ (fun r ↦ by simp)
    rw [hsum_eq]
    refine le_trans ?_ hsum_ge
    rw [Fintype.sum_prod_type]
    have hinner :
        ∑ w : Ω, ∑ _rest : RestType,
          (if w ∈ GoodW then (1 / (Fintype.card (∀ v : V, P.Rand v) : ℝ)) else 0) =
        (GoodW.card : ℝ) * (Fintype.card RestType : ℝ) /
          (Fintype.card (∀ v : V, P.Rand v) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_ite_mem, Finset.univ_inter]
      ring
    rw [hinner, hcard_prod]
    field_simp [hΩ_pos.ne', hRest_pos.ne']
    exact le_rfl
  have hBadNE_R : (BadNonEmpty.card : ℝ) / (Fintype.card Ω : ℝ) ≤ (n : ℝ) ^ (-2 : ℤ) := by
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hcast : (BadNonEmpty.card : ℝ) * (n : ℝ) ^ 2 ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast hBadNonEmpty_card
    rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ hΩ_pos hn0, one_mul]
    exact hcast
  have hBadColl_R : (BadColl.card : ℝ) / (Fintype.card Ω : ℝ) ≤ (n : ℝ) ^ (-4 : ℤ) := by
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have hcast : (BadColl.card : ℝ) * (n : ℝ) ^ 4 ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast hBadColl_card
    rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ hΩ_pos hn0, one_mul]
    exact hcast
  have hGood_R :
      1 - (BadNonEmpty.card : ℝ) / (Fintype.card Ω : ℝ) -
        (BadColl.card : ℝ) / (Fintype.card Ω : ℝ) ≤
      (GoodW.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hcast : (Fintype.card Ω : ℝ) ≤
        (GoodW.card : ℝ) + (BadNonEmpty.card : ℝ) + (BadColl.card : ℝ) := by
      exact_mod_cast hGood_card
    have hdiv := div_le_div_of_nonneg_right hcast hΩ_pos.le
    rw [div_self hΩ_pos.ne', add_div, add_div] at hdiv
    linarith
  linarith

end BCongestMaximalMatching

/-! ### Noisy-Beeping Maximal Matching Upper Bound (`main.tex:628`) -/

section NoisyBeepingMaximalMatching

private theorem bcongestMMRounds_le_pow_five {n : ℕ} (hn : 2 ≤ n) :
    bcongestMMRounds n ≤ n ^ 5 := by
  rw [bcongestMMRounds_eq]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have h2 : Nat.clog 2 2 ≤ 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr (by norm_num)
    omega
  · rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn4
    · have h3 : Nat.clog 2 3 ≤ 2 := (Nat.clog_le_iff_le_pow (by omega)).mpr (by norm_num)
      omega
    · have hclog : Nat.clog 2 n ≤ n :=
        (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
      have h1 : 1 + 16 * Nat.clog 2 n ≤ 17 * n := by omega
      have h2 : 17 ≤ n ^ 4 := by
        calc 17 ≤ 4 ^ 4 := by norm_num
          _ ≤ n ^ 4 := Nat.pow_le_pow_left hn4 4
      calc 1 + 16 * Nat.clog 2 n ≤ 17 * n := h1
        _ ≤ n ^ 4 * n := Nat.mul_le_mul_right n h2
        _ = n ^ 5 := by ring

/-- **Theorem (`main.tex:628`)**: for every noise probability `ε < 1/2`, vertex set `V` with
`n = Fintype.card V ≥ 2`, and maximum degree bound `Δ`, there exists a noisy-beeping protocol `Q`
solving maximal matching in at most `680 * (simConst ε 20 5)^3 * (Δ + 1) * (⌈log₂ n⌉)^2`
($O(\Delta \log^2 n)$) rounds, succeeding with probability at least
$1 - 2 n^{-2} - n^{-4}$ on every graph of maximum degree at most `Δ` with unique IDs in
`Fin (n ^ 4)`. -/
theorem thm_noisy_beeping_maximal_matching.{u} (V : Type u) [Fintype V] [Nonempty V]
    (hn : 2 ≤ Fintype.card V) (Δ : ℕ) (ε : I) (hε : (ε : ℝ) < 1 / 2) :
    ∃ Q : BeepingProtocol.{u, 0, 0, 0, 0} V (fun _ ↦ Fin ((Fintype.card V) ^ 4))
        (fun _ ↦ Option (Fin ((Fintype.card V) ^ 4))),
      Q.rounds ≤ 680 * (simConst (ε : ℝ) 20 5) ^ 3 * (Δ + 1) *
        (Nat.clog 2 (Fintype.card V)) ^ 2 ∧
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v : V, G.degree v ≤ Δ) →
        ∀ (nodeID : V → Fin ((Fintype.card V) ^ 4)), Function.Injective nodeID →
          1 - 2 * (Fintype.card V : ℝ) ^ (-2 : ℤ) - (Fintype.card V : ℝ) ^ (-4 : ℤ) ≤
            ((runNoisyBeeping G Q ε nodeID).toOuterMeasure
              {out | IsMaximalMatchingOutput G nodeID out}).toReal := by
  classical
  let P := bcongestMMProtocol V
  have hT : P.rounds ≤ (Fintype.card V) ^ 5 := bcongestMMRounds_le_pow_five hn
  obtain ⟨Q, _, hQ_rounds, hQ_sim⟩ :=
    thm_main (V := V) (γ := 20) (d := 5) (Δ := Δ) (ε := ε) hε (by omega) (by omega) P hT
  refine ⟨Q, ?_, ?_⟩
  · have hℓ1 : 1 ≤ Nat.clog 2 (Fintype.card V) := Nat.clog_pos (by omega) hn
    have hP_le : P.rounds ≤ 17 * Nat.clog 2 (Fintype.card V) := by
      change bcongestMMRounds (Fintype.card V) ≤ _
      rw [bcongestMMRounds_eq]
      omega
    calc Q.rounds
        ≤ 2 * (simConst (ε : ℝ) 20 5) ^ 3 * 20 * (Δ + 1) *
            Nat.clog 2 (Fintype.card V) * P.rounds := hQ_rounds
      _ ≤ 2 * (simConst (ε : ℝ) 20 5) ^ 3 * 20 * (Δ + 1) *
            Nat.clog 2 (Fintype.card V) * (17 * Nat.clog 2 (Fintype.card V)) :=
          Nat.mul_le_mul_left _ hP_le
      _ = 680 * (simConst (ε : ℝ) 20 5) ^ 3 * (Δ + 1) *
            (Nat.clog 2 (Fintype.card V)) ^ 2 := by ring
  · intro G _ hΔ nodeID hinj
    have hMM := (lem_bcongestmatching hn G nodeID hinj).2
    have hsim := (hQ_sim G hΔ nodeID).2 {out | IsMaximalMatchingOutput G nodeID out}
    linarith

end NoisyBeepingMaximalMatching

/-! ### Beeping Lower Bound for Maximal Matching (`thm:matchinglower`, `main.tex:638`) -/

section MatchingLowerBound

/-- Elementary binomial lower bound `(M / k)^k ≤ M.choose k`, cleared of denominators:
`M ^ k ≤ k ^ k * M.choose k` for all `k ≤ M`. -/
theorem pow_le_pow_mul_choose {M k : ℕ} (hk : k ≤ M) :
    M ^ k ≤ k ^ k * M.choose k := by
  have hprod_fact : ∀ m : ℕ, ∏ i ∈ Finset.range m, (m - i) = m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ' (fun i ↦ m + 1 - i) m, Nat.sub_zero, Nat.factorial_succ,
        mul_comm]
      congr 1
      rw [← ih]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      omega
  have hterm : ∀ i ∈ Finset.range k, M * (k - i) ≤ k * (M - i) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have h1 : M * (k - i) = M * k - M * i := Nat.mul_sub_left_distrib M k i
    have h2 : k * (M - i) = k * M - k * i := Nat.mul_sub_left_distrib k M i
    have h3 : k * i ≤ M * i := Nat.mul_le_mul_right i hk
    have h4 : M * i ≤ M * k := Nat.mul_le_mul_left M hik.le
    rw [h1, h2, mul_comm M k]
    omega
  have hprod_le : M ^ k * k.factorial ≤ k ^ k * M.descFactorial k := by
    calc M ^ k * k.factorial
        = (∏ _i ∈ Finset.range k, M) * (∏ i ∈ Finset.range k, (k - i)) := by
          rw [Finset.prod_const, Finset.card_range, hprod_fact]
      _ = ∏ i ∈ Finset.range k, (M * (k - i)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ i ∈ Finset.range k, (k * (M - i)) := Finset.prod_le_prod hterm
      _ = (∏ _i ∈ Finset.range k, k) * (∏ i ∈ Finset.range k, (M - i)) := Finset.prod_mul_distrib
      _ = k ^ k * M.descFactorial k := by
          rw [Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_prod_range]
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod_le
  have hmul : M ^ k * k.factorial ≤ k ^ k * M.choose k * k.factorial := by
    calc M ^ k * k.factorial ≤ k ^ k * (k.factorial * M.choose k) := hprod_le
      _ = k ^ k * M.choose k * k.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

/-- Exact lower bound `n ^ (3 * Δ) ≤ (n ^ 4 - (n - Δ)).choose Δ` valid for ALL `n ≥ 2`,
`1 ≤ Δ`, `2 * Δ ≤ n` (`main.tex:645`). -/
theorem pow_three_mul_le_choose {n Δ : ℕ} (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) (h2Δ : 2 * Δ ≤ n) :
    n ^ (3 * Δ) ≤ (n ^ 4 - (n - Δ)).choose Δ := by
  have h2n : 2 * n ≤ n ^ 4 := by
    have h8 : 2 ≤ n ^ 3 := by
      calc 2 ≤ 2 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    calc 2 * n ≤ n ^ 3 * n := Nat.mul_le_mul_right n h8
      _ = n ^ 4 := by ring
  have hΔn3 : Δ * n ^ 3 + (n - Δ) ≤ n ^ 4 := by
    have h1 : 2 * (Δ * n ^ 3) ≤ n ^ 4 := by
      calc 2 * (Δ * n ^ 3) = (2 * Δ) * n ^ 3 := by ring
        _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ h2Δ
        _ = n ^ 4 := by ring
    omega
  have hM : Δ * n ^ 3 ≤ n ^ 4 - (n - Δ) := Nat.le_sub_of_add_le hΔn3
  have hΔ_le_M : Δ ≤ n ^ 4 - (n - Δ) := by
    calc Δ = Δ * 1 := (mul_one Δ).symm
      _ ≤ Δ * n ^ 3 := Nat.mul_le_mul_left Δ (pow_pos (show 0 < n by omega) 3)
      _ ≤ n ^ 4 - (n - Δ) := hM
  have hpow := pow_le_pow_mul_choose hΔ_le_M
  have hmul : Δ ^ Δ * n ^ (3 * Δ) ≤ Δ ^ Δ * (n ^ 4 - (n - Δ)).choose Δ := by
    calc Δ ^ Δ * n ^ (3 * Δ)
        = (Δ * n ^ 3) ^ Δ := by rw [mul_pow, ← pow_mul]
      _ ≤ (n ^ 4 - (n - Δ)) ^ Δ := Nat.pow_le_pow_left hM Δ
      _ ≤ Δ ^ Δ * (n ^ 4 - (n - Δ)).choose Δ := hpow
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos hΔ Δ)

/-- Every maximal matching of `K_{Δ,Δ} ⊔ \overline{K}_{n - 2Δ}` is a perfect matching between
`leftPart n Δ` and `rightPart n Δ`, so the set of outputs of right-part nodes equals the image of
`leftPart n Δ` under `some ∘ nodeID` (`main.tex:645`). -/
theorem image_rightPart_output_eq_of_isMaximalMatching {n Δ : ℕ} (h2Δ : 2 * Δ ≤ n)
    {nodeID : Fin n → Fin (n ^ 4)} (hinj : Function.Injective nodeID)
    {out : Fin n → Option (Fin (n ^ 4))}
    (hout : IsMaximalMatchingOutput (completeBipartiteWithIsolated n Δ) nodeID out) :
    (Finset.univ : Finset (rightPart n Δ)).image (fun u ↦ out u.1) =
      (leftPart n Δ).image (fun w ↦ some (nodeID w)) := by
  classical
  let G := completeBipartiteWithIsolated n Δ
  let L := leftPart n Δ
  let R := rightPart n Δ
  -- First show every right-part vertex is matched.
  have hR_matched : ∀ u ∈ R, out u ≠ none := by
    intro u₀ hu₀ hnone
    have hL_matched : ∀ w ∈ L, ∃ u ∈ R, u ≠ u₀ ∧ out w = some (nodeID u) ∧
        out u = some (nodeID w) := by
      intro w hw
      have hadj : G.Adj w u₀ := (completeBipartiteWithIsolated_adj_left hw u₀).mpr hu₀
      have hw_ne : out w ≠ none := fun hw0 ↦ hout.2 w u₀ hadj ⟨hw0, hnone⟩
      cases hwo : out w with
      | none => exact absurd hwo hw_ne
      | some idU =>
        obtain ⟨u, hadj_wu, rfl, huo⟩ := hout.1 w idU hwo
        have huR : u ∈ R := (completeBipartiteWithIsolated_adj_left hw u).mp hadj_wu
        have hne : u ≠ u₀ := fun h ↦ by rw [h, hnone] at huo; exact absurd huo (by simp)
        exact ⟨u, huR, hne, rfl, huo⟩
    let partner : Fin n → Fin n := fun w ↦
      if hw : w ∈ L then Classical.choose (hL_matched w hw) else u₀
    have hmaps : Set.MapsTo partner (L : Set (Fin n)) ((R.erase u₀) : Set (Fin n)) := by
      intro w hw
      have hw' : w ∈ L := hw
      have hspec := Classical.choose_spec (hL_matched w hw')
      simp only [Finset.mem_coe, Finset.mem_erase]
      dsimp only [partner]
      rw [dite_eq_left hw']
      exact ⟨hspec.2.1, hspec.1⟩
    have hinjOn : Set.InjOn partner (L : Set (Fin n)) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hw₁' : w₁ ∈ L := hw₁
      have hw₂' : w₂ ∈ L := hw₂
      have h1 := Classical.choose_spec (hL_matched w₁ hw₁')
      have h2 := Classical.choose_spec (hL_matched w₂ hw₂')
      dsimp only [partner] at heq
      rw [dite_eq_left hw₁', dite_eq_left hw₂'] at heq
      have hmatch := h1.2.2.2.symm.trans (congrArg out heq |>.trans h2.2.2.2)
      exact hinj (Option.some.inj hmatch)
    have hle := Finset.card_le_card_of_injOn partner hmaps hinjOn
    rw [card_leftPart h2Δ, Finset.card_erase_of_mem hu₀, card_rightPart h2Δ] at hle
    have hΔpos : 0 < Δ := by
      have := mem_rightPart.mp hu₀
      omega
    omega
  -- Thus every `u ∈ R` is matched to a unique `g u ∈ L`; by equal sizes `g` is surjective onto `L`.
  have hR_partner : ∀ u ∈ R, ∃ w ∈ L, out u = some (nodeID w) ∧ out w = some (nodeID u) := by
    intro u hu
    cases huo : out u with
    | none => exact absurd huo (hR_matched u hu)
    | some idW =>
      obtain ⟨w, hadj, rfl, hwo⟩ := hout.1 u idW huo
      exact ⟨w, (completeBipartiteWithIsolated_adj_right hu w).mp hadj, rfl, hwo⟩
  let g : Fin n → Fin n := fun u ↦
    if hu : u ∈ R then Classical.choose (hR_partner u hu) else u
  have hg_sub : R.image g ⊆ L := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    dsimp only [g]
    rw [dite_eq_left hu]
    exact (Classical.choose_spec (hR_partner u hu)).1
  have hg_inj : Set.InjOn g (R : Set (Fin n)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : u₁ ∈ R := hu₁
    have hu₂' : u₂ ∈ R := hu₂
    have h1 := Classical.choose_spec (hR_partner u₁ hu₁')
    have h2 := Classical.choose_spec (hR_partner u₂ hu₂')
    dsimp only [g] at heq
    rw [dite_eq_left hu₁', dite_eq_left hu₂'] at heq
    have hmatch := h1.2.2.symm.trans (congrArg out heq |>.trans h2.2.2)
    exact hinj (Option.some.inj hmatch)
  have hg_eq : R.image g = L := by
    refine Finset.eq_of_subset_of_card_le hg_sub ?_
    rw [Finset.card_image_of_injOn hg_inj, card_leftPart h2Δ, card_rightPart h2Δ]
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    have hspec := Classical.choose_spec (hR_partner u hu)
    exact ⟨Classical.choose (hR_partner u hu), hspec.1, hspec.2.1.symm⟩
  · rintro ⟨w, hw, rfl⟩
    change w ∈ L at hw
    rw [← hg_eq, Finset.mem_image] at hw
    rcases hw with ⟨u, hu, rfl⟩
    have hspec := Classical.choose_spec (hR_partner u hu)
    refine ⟨⟨u, hu⟩, ?_⟩
    dsimp only [g]
    rw [dite_eq_left hu]
    exact hspec.2.1

/-- **Theorem `thm:matchinglower` (probability upper bound, `main.tex:651`)**: on the $n$-vertex
maximum-degree-$\Delta$ graph `K_{Δ,Δ} ⊔ \overline{K}_{n - 2Δ}` (`n ≥ 2`, `1 ≤ Δ`, `2 * Δ ≤ n`),
for every `T`-round beeping protocol `P` and every noise rate `ε ∈ [0, 1]` (including noiseless
`ε = 0`), there exists an injective ID assignment `nodeID : Fin n → Fin (n ^ 4)` on which `P`
outputs a maximal matching with probability at most `2 ^ T / n ^ (3 * Δ)`. -/
theorem thm_matchinglower_prob {n Δ : ℕ} (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) (h2Δ : 2 * Δ ≤ n) (ε : I)
    (P : BeepingProtocol (Fin n) (fun _ ↦ Fin (n ^ 4)) (fun _ ↦ Option (Fin (n ^ 4)))) :
    ∃ nodeID : Fin n → Fin (n ^ 4), Function.Injective nodeID ∧
      ((runNoisyBeeping (completeBipartiteWithIsolated n Δ) P ε nodeID).toOuterMeasure
        {out | IsMaximalMatchingOutput (completeBipartiteWithIsolated n Δ) nodeID out}).toReal ≤
        (2 : ℝ) ^ P.rounds / (n : ℝ) ^ (3 * Δ) := by
  classical
  let G := completeBipartiteWithIsolated n Δ
  let L := leftPart n Δ
  let R := rightPart n Δ
  have hn_lt4 : ∀ v : Fin n, v.1 < n ^ 4 := fun v ↦
    lt_of_lt_of_le v.2 (by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega))
  let fixedID (v : Fin n) : Fin (n ^ 4) := ⟨v.1, hn_lt4 v⟩
  let usedOut : Finset (Fin (n ^ 4)) := (Finset.univ \ L).image fixedID
  let avail : Finset (Fin (n ^ 4)) := Finset.univ \ usedOut
  let ι := avail.powersetCard Δ
  let idOf (S : ι) (v : Fin n) : Fin (n ^ 4) :=
    if hv : v ∈ L then
      S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 ⟨v.1, mem_leftPart.mp hv⟩
    else fixedID v
  have hinj_idOf : ∀ S : ι, Function.Injective (idOf S) := by
    intro S v₁ v₂ heq
    have hS_sub : S.1 ⊆ avail := (Finset.mem_powersetCard.mp S.2).1
    by_cases h1 : v₁ ∈ L <;> by_cases h2 : v₂ ∈ L
    · simp only [idOf, h1, h2, ↓reduceDIte] at heq
      have hfin := (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2).injective heq
      exact Fin.ext (congrArg (fun x : Fin Δ ↦ x.1) hfin)
    · simp only [idOf, h1, h2, ↓reduceDIte] at heq
      have hmemA : idOf S v₁ ∈ avail := by
        simp only [idOf, h1, ↓reduceDIte]
        exact hS_sub (Finset.orderEmbOfFin_mem S.1 (Finset.mem_powersetCard.mp S.2).2 _)
      have hmemU : fixedID v₂ ∈ usedOut :=
        Finset.mem_image_of_mem fixedID (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩)
      simp only [idOf, h1, ↓reduceDIte] at hmemA
      rw [heq] at hmemA
      exact absurd hmemU (Finset.mem_sdiff.mp hmemA).2
    · simp only [idOf, h1, h2, ↓reduceDIte] at heq
      have hmemA : S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
          ⟨v₂.1, mem_leftPart.mp h2⟩ ∈ avail :=
        hS_sub (Finset.orderEmbOfFin_mem S.1 (Finset.mem_powersetCard.mp S.2).2 _)
      have hmemU : fixedID v₁ ∈ usedOut :=
        Finset.mem_image_of_mem fixedID (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩)
      rw [← heq] at hmemA
      exact absurd hmemU (Finset.mem_sdiff.mp hmemA).2
    · simp only [idOf, h1, h2, ↓reduceDIte] at heq
      exact Fin.ext (congrArg (fun x : Fin (n ^ 4) ↦ x.1) heq)
  let inpR : ∀ u : R, Fin (n ^ 4) := fun u ↦ fixedID u.1
  have hinpR : ∀ (S : ι) (u : R), idOf S u.1 = inpR u := by
    intro S u
    have huL : u.1 ∉ L := Finset.disjoint_right.mp (disjoint_leftPart_rightPart n Δ) u.2
    simp only [idOf, inpR, huL, ↓reduceDIte]
  let extract : (∀ _ : R, Option (Fin (n ^ 4))) → Finset (Option (Fin (n ^ 4))) :=
    fun outR ↦ Finset.univ.image outR
  let target : ι → Finset (Option (Fin (n ^ 4))) := fun S ↦ S.1.image some
  have htarget : Function.Injective target := by
    intro S₁ S₂ h
    refine Subtype.ext ?_
    ext x
    have hx := Finset.ext_iff.mp h (some x)
    simpa only [target, Finset.mem_image, Option.some.injEq, exists_eq_right] using hx
  have hLR : ∀ u ∈ R, ∀ w : Fin n, G.Adj u w ↔ w ∈ L := fun _ hu w ↦
    completeBipartiteWithIsolated_adj_right hu w
  have hcard_avail : avail.card = n ^ 4 - (n - Δ) := by
    have hused : usedOut.card = n - Δ := by
      have hfinj : Function.Injective fixedID := fun a b h ↦
        Fin.ext (congrArg (fun x : Fin (n ^ 4) ↦ x.1) h)
      dsimp only [usedOut]
      rw [Finset.card_image_of_injective _ hfinj,
        Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ, Fintype.card_fin,
        card_leftPart h2Δ]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ usedOut), Finset.card_univ,
      Fintype.card_fin, hused]
  have hcard_ι : n ^ (3 * Δ) ≤ Fintype.card ι := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hcard_avail]
    exact pow_three_mul_le_choose hn hΔ h2Δ
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le (pow_pos (by omega) _) hcard_ι)
  obtain ⟨S, hS⟩ := exists_hard_instance_prob_le_two_pow_div G P ε L R hLR idOf inpR hinpR
    extract target htarget
  refine ⟨idOf S, hinj_idOf S, ?_⟩
  have hsub : {out | IsMaximalMatchingOutput G (idOf S) out} ⊆
      {out | extract (fun u : R ↦ out u.1) = target S} := by
    intro out hout
    change (Finset.univ : Finset (rightPart n Δ)).image (fun u ↦ out u.1) = target S
    rw [image_rightPart_output_eq_of_isMaximalMatching h2Δ (hinj_idOf S) hout]
    ext y
    simp only [target, Finset.mem_image]
    constructor
    · rintro ⟨w, hwL, rfl⟩
      have hwL' : w ∈ L := hwL
      dsimp only [idOf]
      rw [dite_eq_left hwL']
      exact ⟨_, Finset.orderEmbOfFin_mem S.1 (Finset.mem_powersetCard.mp S.2).2 _, rfl⟩
    · rintro ⟨idW, hidW, rfl⟩
      have hcardS : S.1.card = Δ := (Finset.mem_powersetCard.mp S.2).2
      have hrange := Finset.range_orderEmbOfFin S.1 hcardS
      have hmemR : idW ∈ Set.range (S.1.orderEmbOfFin hcardS) := by
        rw [hrange]; exact hidW
      rcases hmemR with ⟨j, rfl⟩
      have hj_lt : j.1 < n := lt_of_lt_of_le j.2 (by omega)
      have hjL : (⟨j.1, hj_lt⟩ : Fin n) ∈ L := mem_leftPart.mpr j.2
      refine ⟨⟨j.1, hj_lt⟩, hjL, ?_⟩
      dsimp only [idOf]
      rw [dite_eq_left hjL]
  calc ((runNoisyBeeping G P ε (idOf S)).toOuterMeasure
        {out | IsMaximalMatchingOutput G (idOf S) out}).toReal
      ≤ ((runNoisyBeeping G P ε (idOf S)).toOuterMeasure
          {out | extract (fun u : R ↦ out u.1) = target S}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((runNoisyBeeping G P ε (idOf S)).toOuterMeasure.mono hsub)
    _ ≤ (2 : ℝ) ^ P.rounds / (Fintype.card ι : ℝ) := hS
    _ ≤ (2 : ℝ) ^ P.rounds / (n : ℝ) ^ (3 * Δ) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact_mod_cast hcard_ι

/-- **Theorem `thm:matchinglower` (`main.tex:638`)**: if a beeping protocol `P` (under any noise
rate `ε ∈ [0, 1]`, in particular noiseless `ε = 0`) solves maximal matching on the $n$-vertex
maximum-degree-$\Delta$ graph `K_{Δ,Δ} ⊔ \overline{K}_{n - 2Δ}` (`n ≥ 2`, `1 ≤ Δ`, `2 * Δ ≤ n`)
on every injective ID assignment with probability strictly greater than `n ^ (-2 * Δ)` (hence for
any constant probability `p > 0` once `n ^ (2 * Δ) > 1 / p`), then `P` must run for strictly more
than `Δ * Nat.log 2 n` ($\Omega(\Delta \log n)$) rounds. -/
theorem thm_matchinglower {n Δ : ℕ} (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) (h2Δ : 2 * Δ ≤ n) (ε : I)
    (P : BeepingProtocol (Fin n) (fun _ ↦ Fin (n ^ 4)) (fun _ ↦ Option (Fin (n ^ 4))))
    (hsucc : ∀ nodeID : Fin n → Fin (n ^ 4), Function.Injective nodeID →
      (n : ℝ) ^ (-(2 * Δ : ℤ)) <
        ((runNoisyBeeping (completeBipartiteWithIsolated n Δ) P ε nodeID).toOuterMeasure
          {out | IsMaximalMatchingOutput (completeBipartiteWithIsolated n Δ) nodeID out}).toReal) :
    Δ * Nat.log 2 n < P.rounds := by
  obtain ⟨nodeID, hinj, hle⟩ := thm_matchinglower_prob hn hΔ h2Δ ε P
  have hlt := (hsucc nodeID hinj).trans_le hle
  by_contra h
  push Not at h
  have h2pow : 2 ^ P.rounds ≤ n ^ Δ := by
    calc 2 ^ P.rounds
        ≤ 2 ^ (Δ * Nat.log 2 n) := Nat.pow_le_pow_right (by omega) h
      _ = (2 ^ Nat.log 2 n) ^ Δ := by rw [mul_comm, pow_mul]
      _ ≤ n ^ Δ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) Δ
  have hdiv : (2 : ℝ) ^ P.rounds / (n : ℝ) ^ (3 * Δ) ≤ (n : ℝ) ^ (-(2 * Δ : ℤ)) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h2R : (2 : ℝ) ^ P.rounds ≤ (n : ℝ) ^ Δ := by exact_mod_cast h2pow
    calc (2 : ℝ) ^ P.rounds / (n : ℝ) ^ (3 * Δ)
        ≤ (n : ℝ) ^ Δ / (n : ℝ) ^ (3 * Δ) :=
          div_le_div_of_nonneg_right h2R (by positivity)
      _ = (n : ℝ) ^ (-(2 * Δ : ℤ)) := by
          rw [← zpow_natCast (n : ℝ) Δ, ← zpow_natCast (n : ℝ) (3 * Δ), ← zpow_sub₀ hn0]
          congr 1
          omega
  linarith

/-- Specialization of `thm_matchinglower` to the noiseless beeping model (`ε = 0`). -/
theorem thm_matchinglower_noiseless {n Δ : ℕ} (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) (h2Δ : 2 * Δ ≤ n)
    (P : BeepingProtocol (Fin n) (fun _ ↦ Fin (n ^ 4)) (fun _ ↦ Option (Fin (n ^ 4))))
    (hsucc : ∀ nodeID : Fin n → Fin (n ^ 4), Function.Injective nodeID →
      (n : ℝ) ^ (-(2 * Δ : ℤ)) <
        ((runNoiselessBeeping (completeBipartiteWithIsolated n Δ) P nodeID).toOuterMeasure
          {out | IsMaximalMatchingOutput (completeBipartiteWithIsolated n Δ) nodeID out}).toReal) :
    Δ * Nat.log 2 n < P.rounds := by
  refine thm_matchinglower hn hΔ h2Δ 0 P fun nodeID hinj ↦ ?_
  rw [runNoisyBeeping_zero]
  exact hsucc nodeID hinj

end MatchingLowerBound

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness verifying that `lem_bcongestmatching`,
`thm_noisy_beeping_maximal_matching`, and `thm_matchinglower` are jointly satisfiable on the
non-trivial 4-vertex bipartite graph `K_{2,2}` (`completeBipartiteWithIsolated 4 2`, `n = 4`,
`Δ = 2`, `ε = 1/4 < 1/2`) with strictly positive success probability `> 3/4`. -/
theorem exists_nondegenerate_maximalMatching :
    ∃ (ε : I) (_ : (ε : ℝ) < 1 / 2)
      (Q : BeepingProtocol.{0, 0, 0, 0, 0} (Fin 4)
        (fun _ ↦ Fin (4 ^ 4)) (fun _ ↦ Option (Fin (4 ^ 4)))),
      (bcongestMMProtocol (Fin 4)).rounds = 33 ∧
      Q.rounds ≤ 680 * (simConst (ε : ℝ) 20 5) ^ 3 * 3 * 4 ∧
      (3 / 4 : ℝ) <
        ((runNoisyBeeping (completeBipartiteWithIsolated 4 2) Q ε
            (fun v : Fin 4 ↦ ⟨v.1, by omega⟩)).toOuterMeasure
          {out | IsMaximalMatchingOutput (completeBipartiteWithIsolated 4 2)
            (fun v : Fin 4 ↦ ⟨v.1, by omega⟩) out}).toReal := by
  let ε : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hε : (ε : ℝ) < 1 / 2 := by norm_num [ε]
  have hn : 2 ≤ Fintype.card (Fin 4) := by simp
  obtain ⟨Q, hQ_rounds, hQ_succ⟩ := thm_noisy_beeping_maximal_matching (Fin 4) hn 2 ε hε
  have hclog4 : Nat.clog 2 4 = 2 := by
    refine le_antisymm ((Nat.clog_le_iff_le_pow (by omega)).mpr (by norm_num)) ?_
    have hlt := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by norm_num : 2 ^ 1 < 4)
    omega
  refine ⟨ε, hε, Q, ?_, ?_, ?_⟩
  · change bcongestMMRounds (Fintype.card (Fin 4)) = 33
    rw [Fintype.card_fin, bcongestMMRounds_eq, hclog4]
  · simpa [Fintype.card_fin, hclog4] using hQ_rounds
  · have hprob := hQ_succ (completeBipartiteWithIsolated 4 2)
      (completeBipartiteWithIsolated_degree_le (by omega))
      (fun v : Fin 4 ↦ ⟨v.1, by simp; omega⟩)
      (fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin (4 ^ 4) ↦ x.1) h))
    simp only [Fintype.card_fin] at hprob
    have hnum : (3 / 4 : ℝ) < 1 - 2 * (4 : ℝ) ^ (-2 : ℤ) - (4 : ℝ) ^ (-4 : ℤ) := by norm_num
    exact hnum.trans_le hprob

end Papers.arxiv_2303_15346
