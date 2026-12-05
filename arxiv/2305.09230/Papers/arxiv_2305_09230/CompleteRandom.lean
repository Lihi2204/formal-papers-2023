module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Lower Bounds for
   Non-Adaptive Shortest Path Relaxation", arXiv:2305.09230, https://arxiv.org/abs/2305.09230.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2305_09230.YaoMinimax

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Section 3 Main Theorem: Randomized Lower Bound for Complete Directed Graphs

This module formalizes Theorem 2 (`thm:complete-random`, `main.tex:150-165`) of David Eppstein's
*Lower Bounds for Non-Adaptive Shortest Path Relaxation* (`arXiv:2305.09230`):

* `uniformPathWeightDist`: the uniform distribution over Hamiltonian directed paths starting at
  the source vertex `s`, with weight `0` on path edges and `1` elsewhere.
* `complete_random_expected_reduced_cost`: every deterministic relaxation sequence `σ ∈ Σ_G` has
  expected reduced cost at least `∑_{k=0}^{(n-1)/2 - 1} C(n - 1 - 2k, 2)` against
  `uniformPathWeightDist`.
* `complete_random_lower_bound_quant`: quantitative high-probability lower bound combining
  `yao_lower_bound` (Corollary `cor:yao`) and `reduced_cost_lower_bound_transfer`
  (Corollary `cor:red`).
* `complete_random_lower_bound`: asymptotic `(1/12 - o(1)) * n^3` lower bound matching
  Theorem 2 (`thm:complete-random`).
-/

public section

namespace Papers.arxiv_2305_09230

open scoped ENNReal
open Filter Topology

/-! ### Uniform Hamiltonian Path Distribution on Complete Directed Graphs -/

/-- A permutation of the `|V| - 1` non-source vertices, determining a Hamiltonian path starting at
the source vertex `s`. -/
abbrev NonSourcePerm {V : Type*} [Fintype V] (s : V) : Type _ :=
  Fin (Fintype.card V - 1) ≃ { v : V // v ≠ s }

/-- The `k`-th vertex along the Hamiltonian path determined by `π` (`k = 0` gives `s`, and
`k = j + 1` gives `(π ⟨j, _⟩).1` when `j < |V| - 1`). -/
def permVertex {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s) : ℕ → V
  | 0 => s
  | k + 1 => if h : k < Fintype.card V - 1 then (π ⟨k, h⟩).1 else s

/-- `permVertex s π` is injective on `{0, ..., |V| - 1}`. -/
theorem permVertex_inj {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s)
    {a b : ℕ} (ha : a < Fintype.card V) (hb : b < Fintype.card V)
    (heq : permVertex s π a = permVertex s π b) : a = b := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' =>
      have hb' : b' < Fintype.card V - 1 := by omega
      simp only [permVertex, dite_eq_left hb'] at heq
      exact absurd heq.symm (π ⟨b', hb'⟩).2
  | succ a' =>
    have ha' : a' < Fintype.card V - 1 := by omega
    cases b with
    | zero =>
      simp only [permVertex, dite_eq_left ha'] at heq
      exact absurd heq (π ⟨a', ha'⟩).2
    | succ b' =>
      have hb' : b' < Fintype.card V - 1 := by omega
      simp only [permVertex, dite_eq_left ha', dite_eq_left hb'] at heq
      have hfin := π.injective (Subtype.ext heq)
      have hval : a' = b' := congrArg Fin.val hfin
      omega

/-- Walk prefix along `permVertex s π` from `0` up to index `m < |V|`. -/
def permWalkPrefix {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s) :
    ∀ (m : ℕ), m < Fintype.card V →
      DirWalk (looplessCompleteDigraph V) s (permVertex s π m)
  | 0, _ => .nil
  | m + 1, hm =>
    (permWalkPrefix s π m (by omega)).snoc (by
      rw [looplessCompleteDigraph_adj]
      intro heq
      have := permVertex_inj s π (by omega) hm heq
      omega)

/-- The full Hamiltonian walk from `s` induced by `π`. -/
def permWalk {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s) :
    DirWalk (looplessCompleteDigraph V) s (permVertex s π (Fintype.card V - 1)) :=
  permWalkPrefix s π (Fintype.card V - 1) (by have := Fintype.card_pos_iff.2 ⟨s⟩; omega)

/-- The support of `permWalkPrefix s π m hm` consists of `permVertex s π j` for `j ≤ m`. -/
private theorem mem_support_permWalkPrefix {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s) :
    ∀ (m : ℕ) (hm : m < Fintype.card V) (x : V),
      x ∈ (permWalkPrefix s π m hm).support ↔ ∃ j ≤ m, permVertex s π j = x
  | 0, _, x => by
    change x ∈ (DirWalk.nil : DirWalk (looplessCompleteDigraph V) s s).support ↔
      ∃ j ≤ 0, permVertex s π j = x
    rw [DirWalk.support_nil, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j = 0 := by omega
      subst hj0; rfl
  | m + 1, hm, x => by
    unfold permWalkPrefix
    rw [DirWalk.support_snoc, List.mem_append, List.mem_singleton,
      mem_support_permWalkPrefix s π m (by omega) x]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨m + 1, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjm : j ≤ m
      · exact Or.inl ⟨j, hjm, rfl⟩
      · have hjEq : j = m + 1 := by omega
        exact Or.inr (by rw [hjEq])

/-- Every walk prefix `permWalkPrefix s π m hm` is a simple path (nodup support). -/
theorem nodup_support_permWalkPrefix {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s) :
    ∀ (m : ℕ) (hm : m < Fintype.card V), (permWalkPrefix s π m hm).support.Nodup
  | 0, _ => by
    change (DirWalk.nil : DirWalk (looplessCompleteDigraph V) s s).support.Nodup
    rw [DirWalk.support_nil]
    exact List.nodup_singleton s
  | m + 1, hm => by
    unfold permWalkPrefix
    rw [DirWalk.support_snoc, List.nodup_append]
    refine ⟨nodup_support_permWalkPrefix s π m (by omega), List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rintro rfl
    rw [mem_support_permWalkPrefix] at ha
    obtain ⟨j, hj, hjeq⟩ := ha
    have := permVertex_inj s π (by omega) hm hjeq
    omega

/-- Edge list of `permWalkPrefix s π 0 hm` is empty. -/
private theorem edges_permWalkPrefix_zero {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s)
    (hm : 0 < Fintype.card V) : (permWalkPrefix s π 0 hm).edges = [] := by
  change (DirWalk.nil : DirWalk (looplessCompleteDigraph V) s s).edges = []
  exact DirWalk.edges_nil

/-- Edge list of `permWalkPrefix s π (m + 1) hm` appends the edge from `m` to `m + 1`. -/
private theorem edges_permWalkPrefix_succ {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s)
    (m : ℕ) (hm : m + 1 < Fintype.card V) :
    (permWalkPrefix s π (m + 1) hm).edges =
      (permWalkPrefix s π m (by omega)).edges ++
        [⟨permVertex s π m, permVertex s π (m + 1), by
          rw [looplessCompleteDigraph_adj]
          intro h; have := permVertex_inj s π (by omega) hm h; omega⟩] :=
  DirWalk.edges_snoc (permWalkPrefix s π m (by omega)) _

/-- The edge list of `permWalkPrefix s π m hm` has length `m`. -/
theorem length_edges_permWalkPrefix {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s) :
    ∀ (m : ℕ) (hm : m < Fintype.card V), (permWalkPrefix s π m hm).edges.length = m
  | 0, hm => by rw [edges_permWalkPrefix_zero]; rfl
  | m + 1, hm => by
    rw [edges_permWalkPrefix_succ, List.length_append, List.length_singleton,
      length_edges_permWalkPrefix s π m (by omega)]

/-- The edges of `permWalkPrefix s π m₁ _` are the `m₁`-prefix of `permWalkPrefix s π m₂ _`. -/
private theorem take_edges_permWalkPrefix {V : Type*} [Fintype V] (s : V) (π : NonSourcePerm s) :
    ∀ {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ < Fintype.card V),
      (permWalkPrefix s π m₂ hm₂).edges.take m₁ = (permWalkPrefix s π m₁ (by omega)).edges
  | m₁, m₂, h12, hm₂ => by
    induction m₂ with
    | zero =>
      have hm1 : m₁ = 0 := by omega
      subst hm1
      rw [List.take_zero, edges_permWalkPrefix_zero]
    | succ m ih =>
      by_cases hEq : m₁ = m + 1
      · subst hEq
        rw [List.take_of_length_le (by rw [length_edges_permWalkPrefix])]
      · have hle : m₁ ≤ m := by omega
        rw [edges_permWalkPrefix_succ, List.take_append_of_le_length
          (by rw [length_edges_permWalkPrefix]; exact hle)]
        exact ih hle (by omega)

/-- Nonemptiness of `NonSourcePerm s`. -/
theorem nonempty_nonSourcePerm {V : Type*} [Fintype V] (s : V) :
    Nonempty (NonSourcePerm s) := by
  classical
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Uniform probability mass function on a nonempty `Fintype`. -/
private noncomputable def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne')
      (ENNReal.natCast_ne_top _))

/-- The uniform weight distribution `D` over Hamiltonian zero-weight paths starting at `s`
(Section 3, proof of Theorem 2, `main.tex:156`). -/
noncomputable def uniformPathWeightDist {V : Type*} [Fintype V] [DecidableEq V] (s : V) :
    WeightDist (looplessCompleteDigraph V) s :=
  let _ : Nonempty (NonSourcePerm s) := nonempty_nonSourcePerm s
  (uniformFintypePMF (NonSourcePerm s)).map (fun π ↦ pathValidWeight (permWalk s π))

/-! ### Conditional Expectation Gap Bound via Double Counting -/

/-- Exact closed-form lower bound for the sum of binomial coefficients in Theorem 2:
`24 * ∑_{k=0}^{(n-1)/2 - 1} C(n - 1 - 2k, 2) + 3n^2 + 2n ≥ 2n^3`. -/
theorem sum_choose_even_lower_bound (n : ℕ) :
    2 * n ^ 3 ≤ 24 * (∑ k ∈ Finset.range ((n - 1) / 2), Nat.choose (n - 1 - 2 * k) 2) +
      3 * n ^ 2 + 2 * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      have hrange : (m + 3 - 1) / 2 = (m + 1 - 1) / 2 + 1 := by omega
      rw [hrange, Finset.sum_range_succ']
      have hshift : ∀ k ∈ Finset.range ((m + 1 - 1) / 2),
          Nat.choose (m + 3 - 1 - 2 * (k + 1)) 2 = Nat.choose (m + 1 - 1 - 2 * k) 2 := by
        intro k _
        congr 1
        omega
      rw [Finset.sum_congr rfl hshift]
      have hih := ih (m + 1) (by omega)
      have hch : Nat.choose (m + 3 - 1 - 2 * 0) 2 = (m + 2) * (m + 1) / 2 := by
        simp [Nat.choose_two_right]
      have h2div : 2 * ((m + 2) * (m + 1) / 2) = (m + 2) * (m + 1) := by
        have heven : Even ((m + 2) * (m + 1)) := by
          rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
        obtain ⟨q, hq⟩ := heven
        omega
      rw [hch]
      have h24 : 24 * ((m + 2) * (m + 1) / 2) = 12 * ((m + 2) * (m + 1)) := by omega
      nlinarith

/-- For a fixed even step `i` with `i + 2 ≤ |V| - 1`, the sum over all `π : NonSourcePerm s`
of the hitting-time gap `s_{i+2}(π) - s_i(π)` is at least
`|NonSourcePerm s| * C(|V| - 1 - i, 2)`. -/
private theorem sum_hitTime_gap_ge {V : Type*} [Fintype V] [DecidableEq V] (s : V)
    (σ : ValidRelaxSeq (looplessCompleteDigraph V) s) (i : ℕ) (hi : i + 2 ≤ Fintype.card V - 1) :
    Fintype.card (NonSourcePerm s) * Nat.choose (Fintype.card V - 1 - i) 2 ≤
      ∑ π : NonSourcePerm s,
        (hitTime σ.1 (permWalkPrefix s π (i + 2) (by omega)).edges -
          hitTime σ.1 (permWalkPrefix s π i (by omega)).edges) := by
  classical
  let G := looplessCompleteDigraph V
  let n := Fintype.card V
  let Rest := { v : V // v ≠ s }
  let prefOf : NonSourcePerm s → (Fin i → Rest) :=
    fun π j ↦ π ⟨j.1, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := prefOf) (t := (Finset.univ : Finset (Fin i → Rest)))
    (fun _ _ ↦ Finset.mem_univ _)]
  have hcard_sum : Fintype.card (NonSourcePerm s) =
      ∑ pref : Fin i → Rest,
        (Finset.univ.filter fun π : NonSourcePerm s ↦ prefOf π = pref).card := by
    rw [← Finset.card_univ]
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_fiberwise_of_maps_to (f := fun _ : NonSourcePerm s ↦ (1 : ℕ))
        (g := prefOf) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hcard_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun pref _ ↦ ?_
  let F := Finset.univ.filter fun π : NonSourcePerm s ↦ prefOf π = pref
  by_cases hFne : F.Nonempty
  · obtain ⟨π₀, hπ₀F⟩ := hFne
    have hπ₀pref : prefOf π₀ = pref := (Finset.mem_filter.1 hπ₀F).2
    have hedge_eq : ∀ π ∈ F,
        (permWalkPrefix s π i (by omega)).edges = (permWalkPrefix s π₀ i (by omega)).edges := by
      intro π hπ
      have hπpref : prefOf π = pref := (Finset.mem_filter.1 hπ).2
      have hgen : ∀ (m : ℕ) (hm : m ≤ i),
          (permWalkPrefix s π m (by omega)).edges = (permWalkPrefix s π₀ m (by omega)).edges := by
        intro m
        induction m with
        | zero => intro _; rw [edges_permWalkPrefix_zero, edges_permWalkPrefix_zero]
        | succ m ihm =>
          intro hm
          rw [edges_permWalkPrefix_succ, edges_permWalkPrefix_succ, ihm (by omega)]
          congr 1
          have hv : ∀ (k : ℕ) (hk : k ≤ m + 1), permVertex s π k = permVertex s π₀ k := by
            intro k hk
            cases k with
            | zero => rfl
            | succ k' =>
              have hk'n : k' < Fintype.card V - 1 := by omega
              have hk'i : k' < i := by omega
              simp only [permVertex, dite_eq_left hk'n]
              have h1 : π ⟨k', hk'n⟩ = pref ⟨k', hk'i⟩ := congrFun hπpref ⟨k', hk'i⟩
              have h2 : π₀ ⟨k', hk'n⟩ = pref ⟨k', hk'i⟩ := congrFun hπ₀pref ⟨k', hk'i⟩
              rw [h1, h2]
          congr 1
          exact DirEdge.ext (hv m (by omega)) (hv (m + 1) le_rfl)
      exact hgen i le_rfl
    let t₀ := hitTime σ.1 (permWalkPrefix s π₀ i (by omega)).edges
    let used : Finset Rest := Finset.univ.image pref
    let R : Finset Rest := Finset.univ \ used
    have hpref_inj : Function.Injective pref := by
      intro a b hab
      rw [← hπ₀pref] at hab
      have hfin : (⟨a.1, by omega⟩ : Fin (Fintype.card V - 1)) = ⟨b.1, by omega⟩ :=
        π₀.injective hab
      exact Fin.ext (congrArg (fun x : Fin (Fintype.card V - 1) ↦ x.1) hfin)
    have hR_card : R.card = n - 1 - i := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_image_of_injective _ hpref_inj, Finset.card_fin]
      have hRest : Fintype.card Rest = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [hRest]
    let P : Finset (Rest × Rest) := (R ×ˢ R).filter (fun p ↦ p.1 ≠ p.2)
    have hP_card : P.card = 2 * Nat.choose (n - 1 - i) 2 := by
      have hdiag : ((R ×ˢ R).filter (fun p : Rest × Rest ↦ p.1 = p.2)).card = R.card := by
        have heq :
            (R ×ˢ R).filter (fun p : Rest × Rest ↦ p.1 = p.2) = R.image (fun x ↦ (x, x)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
          · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
      have hdisjP : Disjoint P ((R ×ˢ R).filter (fun p : Rest × Rest ↦ p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [P, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      have hunionP : P ∪ (R ×ˢ R).filter (fun p : Rest × Rest ↦ p.1 = p.2) = R ×ˢ R := by
        ext p; simp only [P, Finset.mem_union, Finset.mem_filter]; tauto
      have hsumP : P.card + R.card = R.card * R.card := by
        have h1 : P.card + ((R ×ˢ R).filter (fun p : Rest × Rest ↦ p.1 = p.2)).card =
            R.card * R.card := by
          rw [← Finset.card_union_of_disjoint hdisjP, hunionP, Finset.card_product]
        rwa [hdiag] at h1
      have hch : 2 * Nat.choose R.card 2 = R.card * (R.card - 1) := by
        rw [Nat.choose_two_right]
        have heven : Even (R.card * (R.card - 1)) := Nat.even_mul_pred_self R.card
        obtain ⟨q, hq⟩ := heven
        omega
      rw [← hR_card, hch]
      have hmul : R.card * (R.card - 1) + R.card = R.card * R.card := by
        have hpos : 1 ≤ R.card := by omega
        calc R.card * (R.card - 1) + R.card
            = R.card * ((R.card - 1) + 1) := by rw [mul_add, mul_one]
          _ = R.card * R.card := by rw [Nat.sub_add_cancel hpos]
      omega
    let pairOf : NonSourcePerm s → Rest × Rest :=
      fun π ↦ (π ⟨i, by omega⟩, π ⟨i + 1, by omega⟩)
    have hpair_mem : ∀ π ∈ F, pairOf π ∈ P := by
      intro π hπ
      have hπpref : prefOf π = pref := (Finset.mem_filter.1 hπ).2
      simp only [P, R, used, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_image, not_exists]
      refine ⟨⟨fun j heq ↦ ?_, fun j heq ↦ ?_⟩, fun heq ↦ ?_⟩
      · rw [← hπpref] at heq
        have hval := congrArg Fin.val (π.injective heq)
        dsimp only [prefOf] at hval; omega
      · rw [← hπpref] at heq
        have hval := congrArg Fin.val (π.injective heq)
        dsimp only [prefOf] at hval; omega
      · have hval := congrArg Fin.val (π.injective heq)
        dsimp only [pairOf] at hval; omega
    have hfiber_card_eq : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
        (F.filter fun π ↦ pairOf π = p₁).card = (F.filter fun π ↦ pairOf π = p₂).card := by
      intro p₁ hp₁ p₂ hp₂
      have hp₁' : p₁.1 ∉ used ∧ p₁.2 ∉ used ∧ p₁.1 ≠ p₁.2 := by
        simp only [P, R, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp₁
        exact ⟨hp₁.1.1, hp₁.1.2, hp₁.2⟩
      have hp₂' : p₂.1 ∉ used ∧ p₂.2 ∉ used ∧ p₂.1 ≠ p₂.2 := by
        simp only [P, R, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp₂
        exact ⟨hp₂.1.1, hp₂.1.2, hp₂.2⟩
      let τ₁ : Equiv.Perm Rest := Equiv.swap p₁.1 p₂.1
      let τ₂ : Equiv.Perm Rest := Equiv.swap (τ₁ p₁.2) p₂.2
      let τ : Equiv.Perm Rest := τ₁.trans τ₂
      have hτ_used : ∀ x ∈ used, τ x = x := by
        intro x hx
        have hx1 : x ≠ p₁.1 := fun h ↦ hp₁'.1 (h ▸ hx)
        have hx2 : x ≠ p₂.1 := fun h ↦ hp₂'.1 (h ▸ hx)
        have h1 : τ₁ x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
        have hτ1p12_not : τ₁ p₁.2 ∉ used := by
          by_cases h : p₁.2 = p₂.1
          · rw [h, Equiv.swap_apply_right]; exact hp₁'.1
          · rw [Equiv.swap_apply_of_ne_of_ne hp₁'.2.2.symm h]; exact hp₁'.2.1
        have hx3 : x ≠ τ₁ p₁.2 := fun h ↦ hτ1p12_not (h ▸ hx)
        have hx4 : x ≠ p₂.2 := fun h ↦ hp₂'.2.1 (h ▸ hx)
        change τ₂ (τ₁ x) = x
        rw [h1, Equiv.swap_apply_of_ne_of_ne hx3 hx4]
      have hτ_p1 : τ p₁.1 = p₂.1 := by
        change τ₂ (τ₁ p₁.1) = p₂.1
        have h1 : τ₁ p₁.1 = p₂.1 := Equiv.swap_apply_left _ _
        rw [h1]
        have hne1 : p₂.1 ≠ τ₁ p₁.2 := by
          intro heq
          have h := τ₁.injective (h1.trans heq)
          exact hp₁'.2.2 h
        exact Equiv.swap_apply_of_ne_of_ne hne1 hp₂'.2.2
      have hτ_p2 : τ p₁.2 = p₂.2 := Equiv.swap_apply_left _ _
      refine Finset.card_bij (fun π _ ↦ π.trans τ) ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, F, Finset.mem_univ, true_and] at hπ ⊢
        refine ⟨funext fun j ↦ ?_, Prod.ext ?_ ?_⟩
        · change τ (prefOf π j) = pref j
          rw [hπ.1]
          exact hτ_used (pref j) (Finset.mem_image_of_mem pref (Finset.mem_univ j))
        · change τ (pairOf π).1 = p₂.1
          rw [hπ.2]; exact hτ_p1
        · change τ (pairOf π).2 = p₂.2
          rw [hπ.2]; exact hτ_p2
      · intro a _ b _ hab
        exact Equiv.ext fun k ↦ τ.injective (Equiv.ext_iff.1 hab k)
      · intro π hπ
        refine ⟨π.trans τ.symm, ?_, by exact Equiv.ext fun k ↦ by simp⟩
        simp only [Finset.mem_filter, F, Finset.mem_univ, true_and] at hπ ⊢
        refine ⟨funext fun j ↦ ?_, Prod.ext ?_ ?_⟩
        · change τ.symm (prefOf π j) = pref j
          rw [hπ.1, Equiv.symm_apply_eq]
          exact (hτ_used (pref j) (Finset.mem_image_of_mem pref (Finset.mem_univ j))).symm
        · change τ.symm (pairOf π).1 = p₁.1
          rw [hπ.2, Equiv.symm_apply_eq]; exact hτ_p1.symm
        · change τ.symm (pairOf π).2 = p₁.2
          rw [hπ.2, Equiv.symm_apply_eq]; exact hτ_p2.symm
    let p₀ := pairOf π₀
    have hp₀P : p₀ ∈ P := hpair_mem π₀ hπ₀F
    let c := (F.filter fun π ↦ pairOf π = p₀).card
    have hF_card : F.card = P.card * c := by
      have hsum : F.card = ∑ p ∈ P, (F.filter fun π ↦ pairOf π = p).card := by
        simpa [Finset.sum_const, smul_eq_mul, mul_one] using
          (Finset.sum_fiberwise_of_maps_to (f := fun _ : NonSourcePerm s ↦ (1 : ℕ))
            (g := pairOf) (s := F) (t := P) hpair_mem).symm
      rw [hsum, Finset.sum_congr rfl fun p hp ↦ hfiber_card_eq p hp p₀ hp₀P]
      simp [c]
    let edgeOf : ∀ p ∈ P, DirEdge G := fun p hp ↦
      ⟨p.1.1, p.2.1, by
        rw [looplessCompleteDigraph_adj]
        intro h
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
        exact hne (Subtype.ext h)⟩
    have hedge_two : ∀ p (hp : p ∈ P) (π : NonSourcePerm s),
        π ∈ F → pairOf π = p →
        ∃ e₁ : DirEdge G,
          (permWalkPrefix s π (i + 2) (by omega)).edges =
            (permWalkPrefix s π₀ i (by omega)).edges ++ [e₁, edgeOf p hp] := by
      intro p hp π hπF hπpair
      have hv1 : permVertex s π (i + 1) = p.1.1 := by
        have hlt : i < Fintype.card V - 1 := by omega
        simp only [permVertex, dite_eq_left hlt]
        exact congrArg (fun q : Rest × Rest ↦ q.1.1) hπpair
      have hv2 : permVertex s π (i + 2) = p.2.1 := by
        have hlt : i + 1 < Fintype.card V - 1 := by omega
        simp only [permVertex, dite_eq_left hlt]
        exact congrArg (fun q : Rest × Rest ↦ q.2.1) hπpair
      let e₁ : DirEdge G := ⟨permVertex s π i, permVertex s π (i + 1), by
        rw [looplessCompleteDigraph_adj]
        intro h; have := permVertex_inj s π (by omega) (by omega) h; omega⟩
      refine ⟨e₁, ?_⟩
      rw [← hedge_eq π hπF]
      rw [edges_permWalkPrefix_succ s π (i + 1) (by omega),
        edges_permWalkPrefix_succ s π i (by omega), List.append_assoc]
      congr 1
      simp only [List.cons_append, List.nil_append, List.cons.injEq]
      exact ⟨rfl, DirEdge.ext hv1 hv2, trivial⟩
    have hmem_drop : ∀ p (hp : p ∈ P), edgeOf p hp ∈ σ.1.drop t₀ := by
      intro p hp
      have hfc : (F.filter fun π ↦ pairOf π = p).card = c := hfiber_card_eq p hp p₀ hp₀P
      have hcpos : 0 < c := Finset.card_pos.2 ⟨π₀, Finset.mem_filter.2 ⟨hπ₀F, rfl⟩⟩
      obtain ⟨π, hπmem⟩ := Finset.card_pos.1 (by omega : 0 < (F.filter fun π ↦ pairOf π = p).card)
      rcases Finset.mem_filter.1 hπmem with ⟨hπF, hπpair⟩
      have hcorr_pw : IsCorrect G s (pathWeight (permWalkPrefix s π (i + 2) (by omega))) σ.1 := by
        simpa only [pathValidWeight_val] using (isCorrectOnAll_iff.1 σ.2) (pathValidWeight _)
      have hsub := edges_sublist_of_isCorrect_pathWeight (permWalkPrefix s π (i + 2) (by omega))
        (nodup_support_permWalkPrefix s π (i + 2) (by omega)) σ.1 hcorr_pw
      obtain ⟨e₁, he1⟩ := hedge_two p hp π hπF hπpair
      rw [he1] at hsub
      have hdrop := sublist_drop_hitTime_of_sublist_append
        (t₁ := (permWalkPrefix s π₀ i (by omega)).edges) (Nat.zero_le _) (by simpa using hsub)
      rw [← hitTime_eq_hitTimeFrom] at hdrop
      exact hdrop.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have hgap_ge : ∀ p (hp : p ∈ P), ∀ π ∈ F.filter (fun π ↦ pairOf π = p),
        firstPosAfter σ.1 t₀ (edgeOf p hp) - t₀ ≤
          hitTime σ.1 (permWalkPrefix s π (i + 2) (by omega)).edges -
            hitTime σ.1 (permWalkPrefix s π i (by omega)).edges := by
      intro p hp π hπmem
      rcases Finset.mem_filter.1 hπmem with ⟨hπF, hπpair⟩
      have hti : hitTime σ.1 (permWalkPrefix s π i (by omega)).edges = t₀ := by
        simp [t₀, hedge_eq π hπF]
      rw [hti]
      have hcorr_pw : IsCorrect G s (pathWeight (permWalkPrefix s π (i + 2) (by omega))) σ.1 := by
        simpa only [pathValidWeight_val] using (isCorrectOnAll_iff.1 σ.2) (pathValidWeight _)
      have hsub := edges_sublist_of_isCorrect_pathWeight (permWalkPrefix s π (i + 2) (by omega))
        (nodup_support_permWalkPrefix s π (i + 2) (by omega)) σ.1 hcorr_pw
      obtain ⟨e₁, he1⟩ := hedge_two p hp π hπF hπpair
      rw [he1] at hsub ⊢
      have ht₀_le : t₀ ≤ σ.1.length :=
        hitTime_le_length_of_sublist ((List.sublist_append_left _ _).trans hsub)
      have hdrop : List.Sublist [e₁, edgeOf p hp] (σ.1.drop t₀) := by
        have := sublist_drop_hitTime_of_sublist_append
          (t₁ := (permWalkPrefix s π₀ i (by omega)).edges) (Nat.zero_le _) (by simpa using hsub)
        rwa [← hitTime_eq_hitTimeFrom] at this
      have he₁_mem : e₁ ∈ σ.1.drop t₀ := hdrop.subset List.mem_cons_self
      obtain ⟨hpos1_gt, _, _⟩ := firstPosAfter_spec he₁_mem
      have hdrop2 : List.Sublist [edgeOf p hp] (σ.1.drop (firstPosAfter σ.1 t₀ e₁)) := by
        have hdrop' : List.Sublist ([e₁] ++ [edgeOf p hp]) (σ.1.drop t₀) := hdrop
        have := sublist_drop_hitTime_of_sublist_append (t₁ := [e₁]) (t₂ := [edgeOf p hp])
          ht₀_le hdrop'
        simpa using this
      have he₂_mem : edgeOf p hp ∈ σ.1.drop (firstPosAfter σ.1 t₀ e₁) :=
        hdrop2.subset List.mem_cons_self
      obtain ⟨hpos2_gt, _, hlt2, hget2⟩ := firstPosAfter_spec he₂_mem
      have hmin : firstPosAfter σ.1 t₀ (edgeOf p hp) ≤
          firstPosAfter σ.1 (firstPosAfter σ.1 t₀ e₁) (edgeOf p hp) := by
        have := firstPosAfter_le_of_getElem (σ := σ.1) (start := t₀)
          (j := firstPosAfter σ.1 (firstPosAfter σ.1 t₀ e₁) (edgeOf p hp) - 1)
          (by omega) hlt2 hget2
        omega
      rw [hitTime_append, hitTimeFrom_cons, hitTimeFrom_cons, hitTimeFrom_nil]
      change firstPosAfter σ.1 t₀ (edgeOf p hp) - t₀ ≤
        firstPosAfter σ.1 (firstPosAfter σ.1 t₀ e₁) (edgeOf p hp) - t₀
      omega
    let δ : Rest × Rest → ℕ := fun p ↦
      if hp : p ∈ P then firstPosAfter σ.1 t₀ (edgeOf p hp) - t₀ else 0
    have hδ_inj : Set.InjOn δ P := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ P := hp₁
      have hp₂' : p₂ ∈ P := hp₂
      dsimp only [δ] at heq
      rw [dite_eq_left hp₁', dite_eq_left hp₂'] at heq
      have hEdgeEq := firstPosAfter_sub_injOn σ.1 t₀ (hmem_drop p₁ hp₁') (hmem_drop p₂ hp₂') heq
      have h1 : p₁.1.1 = p₂.1.1 := congrArg DirEdge.src hEdgeEq
      have h2 : p₁.2.1 = p₂.2.1 := congrArg DirEdge.dst hEdgeEq
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    have hδ_pos : ∀ p ∈ P, 1 ≤ δ p := by
      intro p hp
      dsimp only [δ]
      rw [dite_eq_left hp]
      obtain ⟨hlt, _, _⟩ := firstPosAfter_spec (hmem_drop p hp)
      omega
    have hinj_sum := card_mul_add_one_le_two_mul_sum P δ hδ_inj hδ_pos
    have hsum_F : c * ∑ p ∈ P, δ p ≤
        ∑ π ∈ F, (hitTime σ.1 (permWalkPrefix s π (i + 2) (by omega)).edges -
          hitTime σ.1 (permWalkPrefix s π i (by omega)).edges) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pairOf) (t := P) hpair_mem, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      calc c * δ p
          = (F.filter fun π ↦ pairOf π = p).card * δ p := by rw [hfiber_card_eq p hp p₀ hp₀P]
        _ = ∑ _π ∈ F.filter (fun π ↦ pairOf π = p), δ p := by simp
        _ ≤ _ := Finset.sum_le_sum fun π hπ ↦ by
            dsimp only [δ]
            rw [dite_eq_left hp]
            exact hgap_ge p hp π hπ
    have h2 : 2 * (F.card * Nat.choose (n - 1 - i) 2) ≤
        2 * ∑ π ∈ F, (hitTime σ.1 (permWalkPrefix s π (i + 2) (by omega)).edges -
          hitTime σ.1 (permWalkPrefix s π i (by omega)).edges) := by
      calc 2 * (F.card * Nat.choose (n - 1 - i) 2)
          = c * (P.card * P.card) := by rw [hF_card, hP_card]; ring
        _ ≤ c * (P.card * (P.card + 1)) := by nlinarith
        _ ≤ c * (2 * ∑ p ∈ P, δ p) := Nat.mul_le_mul_left c hinj_sum
        _ = 2 * (c * ∑ p ∈ P, δ p) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 hsum_F
    change F.card * Nat.choose (n - 1 - i) 2 ≤
      ∑ π ∈ F, (hitTime σ.1 (permWalkPrefix s π (i + 2) (by omega)).edges -
        hitTime σ.1 (permWalkPrefix s π i (by omega)).edges)
    omega
  · change F.card * Nat.choose (n - 1 - i) 2 ≤
      ∑ π ∈ F, (hitTime σ.1 (permWalkPrefix s π (i + 2) (by omega)).edges -
        hitTime σ.1 (permWalkPrefix s π i (by omega)).edges)
    rw [Finset.not_nonempty_iff_eq_empty.1 hFne]
    simp

/-- Telescoping bound: for any `π`, the hitting time of `permWalk s π` is at least the sum of
even-index hitting-time gaps. -/
private theorem sum_even_gaps_le_hitTime {V : Type*} [Fintype V] [DecidableEq V] (s : V)
    (σ : ValidRelaxSeq (looplessCompleteDigraph V) s) (π : NonSourcePerm s) :
    ∑ k : Fin ((Fintype.card V - 1) / 2),
        (hitTime σ.1 (permWalkPrefix s π (2 * k.1 + 2) (by have := k.2; omega)).edges -
          hitTime σ.1 (permWalkPrefix s π (2 * k.1) (by have := k.2; omega)).edges) ≤
      hitTime σ.1 (permWalk s π).edges := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨s⟩
  have hmono : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < Fintype.card V),
      hitTime σ.1 (permWalkPrefix s π a (by omega)).edges ≤
        hitTime σ.1 (permWalkPrefix s π b hb).edges := by
    intro a b hab hb
    have hcorr_pw : IsCorrect (looplessCompleteDigraph V) s
        (pathWeight (permWalkPrefix s π b hb)) σ.1 := by
      simpa only [pathValidWeight_val] using (isCorrectOnAll_iff.1 σ.2) (pathValidWeight _)
    have hsub := edges_sublist_of_isCorrect_pathWeight (permWalkPrefix s π b hb)
      (nodup_support_permWalkPrefix s π b hb) σ.1 hcorr_pw
    have htake := take_edges_permWalkPrefix s π hab hb
    have hsplit : (permWalkPrefix s π b hb).edges =
        (permWalkPrefix s π a (by omega)).edges ++ (permWalkPrefix s π b hb).edges.drop a := by
      rw [← htake, List.take_append_drop]
    rw [hsplit, hitTime_append]
    rw [hsplit] at hsub
    have ha_le : hitTime σ.1 (permWalkPrefix s π a (by omega)).edges ≤ σ.1.length :=
      hitTime_le_length_of_sublist ((List.sublist_append_left _ _).trans hsub)
    have hdrop := sublist_drop_hitTime_of_sublist_append
      (t₁ := (permWalkPrefix s π a (by omega)).edges) (Nat.zero_le _) (by simpa using hsub)
    rw [← hitTime_eq_hitTimeFrom] at hdrop
    exact start_le_hitTimeFrom_of_sublist ha_le hdrop
  have htele : ∀ m (hm : 2 * m ≤ Fintype.card V - 1),
      ∑ k : Fin m,
        (hitTime σ.1 (permWalkPrefix s π (2 * k.1 + 2) (by have := k.2; omega)).edges -
          hitTime σ.1 (permWalkPrefix s π (2 * k.1) (by have := k.2; omega)).edges) ≤
        hitTime σ.1 (permWalkPrefix s π (2 * m) (by omega)).edges := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (by omega)
      have h2 := hmono (a := 2 * m) (b := 2 * m + 2) (by omega) (by omega)
      have h2eq : (permWalkPrefix s π (2 * (m + 1)) (by omega)).edges =
          (permWalkPrefix s π (2 * m + 2) (by omega)).edges := by
        have hm' : 2 * (m + 1) = 2 * m + 2 := by ring
        cases hm'
        rfl
      simp only [Fin.val_castSucc, Fin.val_last, h2eq]
      omega
  refine (htele ((Fintype.card V - 1) / 2) (by omega)).trans ?_
  exact hmono (by omega) (by omega)

/-! ### Theorem 2 (`thm:complete-random`): Main Results -/

/-- **Expected reduced cost lower bound on complete directed graphs** (core of Theorem 2,
`main.tex:155-165`): every guaranteed-correct relaxation sequence `σ ∈ Σ_G` has expected reduced
cost at least `∑_{k=0}^{(n-1)/2 - 1} C(n - 1 - 2k, 2)` against `uniformPathWeightDist s`. -/
theorem complete_random_expected_reduced_cost {V : Type*} [Fintype V] [DecidableEq V] (s : V)
    (σ : ValidRelaxSeq (looplessCompleteDigraph V) s) :
    ((∑ k ∈ Finset.range ((Fintype.card V - 1) / 2),
        Nat.choose (Fintype.card V - 1 - 2 * k) 2 : ℕ) : ℝ≥0∞) ≤
      distExpectedReducedCost (looplessCompleteDigraph V) s σ (uniformPathWeightDist s) := by
  let _ : Nonempty (NonSourcePerm s) := nonempty_nonSourcePerm s
  rw [uniformPathWeightDist, distExpectedReducedCost_map, tsum_fintype]
  have hunif : ∀ π : NonSourcePerm s,
      uniformFintypePMF (NonSourcePerm s) π = (Fintype.card (NonSourcePerm s) : ℝ≥0∞)⁻¹ := by
    intro π; rfl
  simp_rw [hunif, pathValidWeight_val]
  rw [← Finset.mul_sum]
  have hcard_pos : (0 : ℝ≥0∞) < Fintype.card (NonSourcePerm s) := by
    exact_mod_cast Fintype.card_pos
  have hcard_ne_top : (Fintype.card (NonSourcePerm s) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hcard_pos.ne') (Or.inl hcard_ne_top)]
  have hnat : (∑ k ∈ Finset.range ((Fintype.card V - 1) / 2),
        Nat.choose (Fintype.card V - 1 - 2 * k) 2) * Fintype.card (NonSourcePerm s) ≤
      ∑ π : NonSourcePerm s,
        reducedCost (looplessCompleteDigraph V) s σ.1 (pathWeight (permWalk s π)) := by
    calc (∑ k ∈ Finset.range ((Fintype.card V - 1) / 2),
            Nat.choose (Fintype.card V - 1 - 2 * k) 2) * Fintype.card (NonSourcePerm s)
        = (∑ k : Fin ((Fintype.card V - 1) / 2),
            Nat.choose (Fintype.card V - 1 - 2 * k.1) 2) * Fintype.card (NonSourcePerm s) := by
          rw [← Fin.sum_univ_eq_sum_range]
      _ = ∑ k : Fin ((Fintype.card V - 1) / 2),
            Fintype.card (NonSourcePerm s) * Nat.choose (Fintype.card V - 1 - 2 * k.1) 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ ≤ ∑ k : Fin ((Fintype.card V - 1) / 2),
            ∑ π : NonSourcePerm s,
              (hitTime σ.1 (permWalkPrefix s π (2 * k.1 + 2) (by have := k.2; omega)).edges -
                hitTime σ.1 (permWalkPrefix s π (2 * k.1) (by have := k.2; omega)).edges) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk := k.2
          exact sum_hitTime_gap_ge s σ (2 * k.1) (by omega)
      _ = ∑ π : NonSourcePerm s,
            ∑ k : Fin ((Fintype.card V - 1) / 2),
              (hitTime σ.1 (permWalkPrefix s π (2 * k.1 + 2) (by have := k.2; omega)).edges -
                hitTime σ.1 (permWalkPrefix s π (2 * k.1) (by have := k.2; omega)).edges) :=
          Finset.sum_comm
      _ ≤ ∑ π : NonSourcePerm s, hitTime σ.1 (permWalk s π).edges :=
          Finset.sum_le_sum fun π _ ↦ sum_even_gaps_le_hitTime s σ π
      _ ≤ ∑ π : NonSourcePerm s,
            reducedCost (looplessCompleteDigraph V) s σ.1 (pathWeight (permWalk s π)) := by
          refine Finset.sum_le_sum fun π _ ↦ ?_
          have hcorr_pw :
              IsCorrect (looplessCompleteDigraph V) s (pathWeight (permWalk s π)) σ.1 := by
            simpa only [pathValidWeight_val] using
              (isCorrectOnAll_iff.1 σ.2) (pathValidWeight (permWalk s π))
          have hcorr := isCorrect_take_reducedCost hcorr_pw
          have hsub := edges_sublist_of_isCorrect_pathWeight (permWalk s π)
            (nodup_support_permWalkPrefix s π _ _) _ hcorr
          exact hitTime_le_of_sublist_take (reducedCost_le_length _ _ _ _) hsub
  have hcast : (((∑ k ∈ Finset.range ((Fintype.card V - 1) / 2),
        Nat.choose (Fintype.card V - 1 - 2 * k) 2) * Fintype.card (NonSourcePerm s) : ℕ) : ℝ≥0∞) ≤
      ((∑ π : NonSourcePerm s,
        reducedCost (looplessCompleteDigraph V) s σ.1 (pathWeight (permWalk s π)) : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.2 hnat
  simpa [Nat.cast_mul, Nat.cast_sum] using hcast

/-- **Theorem 2 (quantitative non-asymptotic form)** (`thm:complete-random`, `main.tex:150-165`):
any randomized non-adaptive relaxation algorithm `𝒜` on the complete directed graph on `V` taking
at most `steps` steps and erring with probability at most `ε` on every valid weighting satisfies
`steps ≥ n^3 / 12 - n^2 / 8 - n / 12 - ε * ((n - 1) * (n * (n - 1)))`. -/
theorem complete_random_lower_bound_quant {V : Type*} [Fintype V] [DecidableEq V] (s : V)
    (𝒜 : RandRelaxAlg (looplessCompleteDigraph V)) (steps : ℕ) (ε : ℝ)
    (hlen : ∀ σ ∈ 𝒜.support, σ.length ≤ steps)
    (herr : ∀ w : ValidWeight (looplessCompleteDigraph V) s,
      relaxErrorProb (looplessCompleteDigraph V) s 𝒜 w ≤ ε) :
    (Fintype.card V : ℝ) ^ 3 / 12 - (Fintype.card V : ℝ) ^ 2 / 8 - (Fintype.card V : ℝ) / 12 -
      ε * (((Fintype.card V - 1) * (Fintype.card V * (Fintype.card V - 1)) : ℕ) : ℝ) ≤
      (steps : ℝ) := by
  let n := Fintype.card V
  let L : ℝ := (n : ℝ) ^ 3 / 12 - (n : ℝ) ^ 2 / 8 - (n : ℝ) / 12
  have hL_le : L ≤ ((∑ k ∈ Finset.range ((n - 1) / 2), Nat.choose (n - 1 - 2 * k) 2 : ℕ) : ℝ) := by
    have hnat := sum_choose_even_lower_bound n
    have hreal : ((2 * n ^ 3 : ℕ) : ℝ) ≤
        ((24 * (∑ k ∈ Finset.range ((n - 1) / 2), Nat.choose (n - 1 - 2 * k) 2) +
          3 * n ^ 2 + 2 * n : ℕ) : ℝ) := Nat.cast_le.2 hnat
    have hcast_lhs : ((2 * n ^ 3 : ℕ) : ℝ) = 2 * (n : ℝ) ^ 3 := by push_cast; ring
    have hcast_rhs : ((24 * (∑ k ∈ Finset.range ((n - 1) / 2), Nat.choose (n - 1 - 2 * k) 2) +
        3 * n ^ 2 + 2 * n : ℕ) : ℝ) =
        24 * ((∑ k ∈ Finset.range ((n - 1) / 2), Nat.choose (n - 1 - 2 * k) 2 : ℕ) : ℝ) +
          3 * (n : ℝ) ^ 2 + 2 * (n : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast_lhs, hcast_rhs] at hreal
    dsimp only [L]
    linarith
  have htransfer := reduced_cost_lower_bound_transfer (looplessCompleteDigraph V) s 𝒜 steps ε L
    hlen herr fun ℬ ↦ by
      obtain ⟨w, hw⟩ := yao_lower_bound (looplessCompleteDigraph V) s (uniformPathWeightDist s) ℬ
      refine ⟨w, ?_⟩
      refine le_trans ?_ hw
      refine le_iInf fun σ ↦ ?_
      refine le_trans ?_ (complete_random_expected_reduced_cost s σ)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hL_le
  rw [Nat.card_eq_fintype_card, edgeCount_looplessCompleteDigraph] at htransfer
  dsimp only [L, n] at htransfer
  linarith

/-- **Theorem 2** (`thm:complete-random`, `main.tex:150-153`):
any randomized non-adaptive relaxation algorithm for shortest paths on the complete directed graph
on `n` vertices that finds all shortest-path distances correctly with probability `1 - o(1)` must
use at least `(1/12 - o(1)) * n^3` relaxation steps. -/
theorem complete_random_lower_bound
    (src : ∀ n : ℕ, 0 < n → Fin n)
    (alg : ∀ n : ℕ, 0 < n → RandRelaxAlg (looplessCompleteDigraph (Fin n)))
    (steps : ℕ → ℕ) (ε : ℕ → ℝ)
    (hlen : ∀ n (hn : 0 < n), ∀ σ ∈ (alg n hn).support, σ.length ≤ steps n)
    (herr : ∀ n (hn : 0 < n), ∀ w : ValidWeight (looplessCompleteDigraph (Fin n)) (src n hn),
      relaxErrorProb (looplessCompleteDigraph (Fin n)) (src n hn) (alg n hn) w ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (1 / 12 - δ) * (n : ℝ) ^ 3 ≤ (steps n : ℝ) := by
  intro δ hδ
  have hε_small : ∀ᶠ n : ℕ in atTop, ε n < δ / 2 := by
    have hmem : Set.Iio (δ / 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by linarith)
    exact hε.eventually hmem
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [hε_small, eventually_ge_atTop (max N 1)] with n hεn hn
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hq := complete_random_lower_bound_quant (src n hpos) (alg n hpos) (steps n) (ε n)
    (hlen n hpos) (herr n hpos)
  rw [Fintype.card_fin] at hq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hnN : 1 / δ < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have hδn : 1 < δ * (n : ℝ) := by
    have := (div_lt_iff₀ hδ).1 hnN
    linarith
  have hε_nn : 0 ≤ ε n :=
    (relaxErrorProb_nonneg _ _ _ _).trans
      (herr n hpos ⟨fun _ ↦ 0, noNegCycle_of_nonneg fun _ ↦ le_rfl⟩)
  have hmn_le : (((n - 1) * (n * (n - 1)) : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hnat : (n - 1) * (n * (n - 1)) ≤ n ^ 3 := by
      have h1 : n - 1 ≤ n := Nat.sub_le n 1
      calc (n - 1) * (n * (n - 1)) ≤ n * (n * n) := by gcongr
        _ = n ^ 3 := by ring
    exact_mod_cast hnat
  have herr_term : ε n * (((n - 1) * (n * (n - 1)) : ℕ) : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 3 := by
    calc ε n * (((n - 1) * (n * (n - 1)) : ℕ) : ℝ)
        ≤ (δ / 2) * (((n - 1) * (n * (n - 1)) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hεn.le (Nat.cast_nonneg _)
      _ ≤ (δ / 2) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hmn_le (by linarith)
  have hlow_terms : (n : ℝ) ^ 2 / 8 + (n : ℝ) / 12 ≤ (δ / 2) * (n : ℝ) ^ 3 := by
    have h2 : (n : ℝ) ^ 2 ≤ δ * (n : ℝ) ^ 3 := by nlinarith
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith
  linarith

end Papers.arxiv_2305_09230
