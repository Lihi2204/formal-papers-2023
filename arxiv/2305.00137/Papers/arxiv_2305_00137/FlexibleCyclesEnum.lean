module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.CycleCounting
public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Canonical Simple-Cycle Counting and Bipartite Box-Product Walk Helpers

Foundational simple-cycle enumeration infrastructure for Section V.B of Yang–Calderbank,
*Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`):

1. Canonical unoriented simple-cycle API on binary Tanner graphs (`tannerSimpleCycles`,
   `numSimpleCycles`, `SimpleCycle.HasAltSum2DMod`, `SimpleCycle.canonWalk`,
   `numSimpleCyclesAltSum`), orientation invariance of zero-sum counts and paired `(±s)` sums,
   and bipartite closed-walk reductions for lengths `2`, `4`, and `6`.
2. Box-product walk support bounds, graph-homomorphism cycle mapping and pullback helpers, and
   Tanner-graph edge-set cardinality (`tannerGraph_edgeFinset_card`).

Exact enumerations of `C₆ □ K₂` and `C₄ □ C₄` appear in `FlexibleCyclesC6K2` and
`FlexibleCyclesC4C4`, and the general HGP classification and repaired Lemma 2 appear in
`FlexibleCycles`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00137

/-! ### 1. Canonical unoriented simple-cycle API and bipartite walk reductions -/

section UnorientedTannerCycles

/-- Finite set of unoriented simple `2 * g`-cycles in `tannerGraph H`. -/
noncomputable def tannerSimpleCycles {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (g : ℕ) : Finset (SimpleGraph.SimpleCycle (tannerGraph H)) :=
  (tannerGraph H).allSimpleCycles.filter fun γ ↦ γ.length = 2 * g

theorem tannerSimpleCycles_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ) :
    tannerSimpleCycles H g =
      (tannerGraph H).allSimpleCycles.filter fun γ ↦ γ.length = 2 * g := by rfl

@[simp]
theorem mem_tannerSimpleCycles_iff {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ)
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    γ ∈ tannerSimpleCycles H g ↔ γ.length = 2 * g := by
  simp [tannerSimpleCycles_def]

/-- Number of unoriented simple `2 * g`-cycles in `tannerGraph H`. -/
noncomputable def numSimpleCycles {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ) : ℕ :=
  (tannerSimpleCycles H g).card

theorem numSimpleCycles_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ) :
    numSimpleCycles H g = (tannerSimpleCycles H g).card := by rfl

/-- Predicate asserting that an unoriented simple cycle `γ` admits a cycle-walk representative
with 2D modular alternating sum `s` under partitioning `P`. -/
def SimpleCycle.HasAltSum2DMod {r n m₁ m₂ : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (s : ZMod L₁ × ZMod L₂) : Prop :=
  ∃ (u : Fin r ⊕ Fin n) (c : (tannerGraph H).Walk u u) (hc : c.IsCycle),
    SimpleGraph.SimpleCycle.ofWalk c hc = γ ∧ walkAltSum2DMod L₁ L₂ P c = s

theorem SimpleCycle.hasAltSum2DMod_iff {r n m₁ m₂ : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (s : ZMod L₁ × ZMod L₂) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ P γ s ↔
      ∃ (u : Fin r ⊕ Fin n) (c : (tannerGraph H).Walk u u) (hc : c.IsCycle),
        SimpleGraph.SimpleCycle.ofWalk c hc = γ ∧ walkAltSum2DMod L₁ L₂ P c = s := Iff.rfl

theorem SimpleCycle.hasAltSum2DMod_of_ofWalk {r n m₁ m₂ : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u : Fin r ⊕ Fin n} (c : (tannerGraph H).Walk u u) (hc : c.IsCycle) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ P (SimpleGraph.SimpleCycle.ofWalk c hc)
      (walkAltSum2DMod L₁ L₂ P c) :=
  ⟨u, c, hc, rfl, rfl⟩

private theorem walkAltSum2DMod_rotate {r n m₁ m₂ : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u v : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u u) (hv : v ∈ w.support) :
    walkAltSum2DMod L₁ L₂ P (w.rotate v hv) = walkAltSum2DMod L₁ L₂ P w := by
  simp [walkAltSum2DMod_def]

private theorem walkAltSum2DMod_reverse {r n m₁ m₂ : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u v : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u v) :
    walkAltSum2DMod L₁ L₂ P w.reverse = -walkAltSum2DMod L₁ L₂ P w := by
  ext <;> simp [walkAltSum2DMod_def]

/-- Two 2D modular alternating sums associated with the same unoriented simple cycle agree up to
sign. -/
theorem SimpleCycle.hasAltSum2DMod_unique {r n m₁ m₂ : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {γ : SimpleGraph.SimpleCycle (tannerGraph H)} {s₁ s₂ : ZMod L₁ × ZMod L₂}
    (h₁ : SimpleCycle.HasAltSum2DMod L₁ L₂ P γ s₁)
    (h₂ : SimpleCycle.HasAltSum2DMod L₁ L₂ P γ s₂) :
    s₂ = s₁ ∨ s₂ = -s₁ := by
  rcases h₁ with ⟨u₁, c₁, hc₁, rfl, rfl⟩
  rcases h₂ with ⟨u₂, c₂, hc₂, heq, rfl⟩
  obtain ⟨hw, hc2 | hc2⟩ :=
    (SimpleGraph.SimpleCycle.ofWalk_eq_ofWalk_iff c₁ hc₁ c₂ hc₂).mp heq.symm
  · left; rw [hc2, walkAltSum2DMod_rotate]
  · right; rw [hc2, walkAltSum2DMod_reverse, walkAltSum2DMod_rotate]

theorem SimpleCycle.hasAltSum2DMod_neg_iff {r n m₁ m₂ : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (s : ZMod L₁ × ZMod L₂) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ P γ (-s) ↔ SimpleCycle.HasAltSum2DMod L₁ L₂ P γ s := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨u, c, hc, hγ, hs⟩
  · exact ⟨u, c.reverse, hc.reverse,
      (SimpleGraph.SimpleCycle.ofWalk_reverse c hc).trans hγ,
      by rw [walkAltSum2DMod_reverse, hs, neg_neg]⟩
  · exact ⟨u, c.reverse, hc.reverse,
      (SimpleGraph.SimpleCycle.ofWalk_reverse c hc).trans hγ,
      by rw [walkAltSum2DMod_reverse, hs]⟩

/-- Canonical starting vertex of an unoriented simple cycle `γ`. -/
noncomputable def SimpleCycle.canonStart {V : Type*} {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) : V :=
  Classical.choose γ.exists_ofWalk_eq

/-- Canonical representative closed cycle walk of an unoriented simple cycle `γ`. -/
noncomputable def SimpleCycle.canonWalk {V : Type*} {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) :
    G.Walk (SimpleCycle.canonStart γ) (SimpleCycle.canonStart γ) :=
  Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)

theorem SimpleCycle.canonWalk_isCycle {V : Type*} {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) : (SimpleCycle.canonWalk γ).IsCycle :=
  (Classical.choose_spec (Classical.choose_spec γ.exists_ofWalk_eq)).1

@[simp]
theorem SimpleCycle.ofWalk_canonWalk {V : Type*} {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) :
    SimpleGraph.SimpleCycle.ofWalk (SimpleCycle.canonWalk γ)
      (SimpleCycle.canonWalk_isCycle γ) = γ :=
  (Classical.choose_spec (Classical.choose_spec γ.exists_ofWalk_eq)).2

@[simp]
theorem SimpleCycle.canonWalk_length {V : Type*} {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) :
    (SimpleCycle.canonWalk γ).length = γ.length := by
  rw [← SimpleGraph.SimpleCycle.length_ofWalk (SimpleCycle.canonWalk γ)
    (SimpleCycle.canonWalk_isCycle γ), SimpleCycle.ofWalk_canonWalk]

/-- Canonical 2D modular alternating sum of an unoriented simple cycle `γ`. -/
noncomputable def SimpleCycle.canonAltSum2DMod {r n m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) : ZMod L₁ × ZMod L₂ :=
  walkAltSum2DMod L₁ L₂ P (SimpleCycle.canonWalk γ)

theorem SimpleCycle.canonAltSum2DMod_def {r n m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    SimpleCycle.canonAltSum2DMod L₁ L₂ P γ =
      walkAltSum2DMod L₁ L₂ P (SimpleCycle.canonWalk γ) := by rfl

theorem SimpleCycle.hasAltSum2DMod_canonAltSum2DMod {r n m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ P γ (SimpleCycle.canonAltSum2DMod L₁ L₂ P γ) :=
  ⟨SimpleCycle.canonStart γ, SimpleCycle.canonWalk γ, SimpleCycle.canonWalk_isCycle γ,
    SimpleCycle.ofWalk_canonWalk γ, rfl⟩

theorem SimpleCycle.hasAltSum2DMod_iff_canonAltSum2DMod {r n m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) (s : ZMod L₁ × ZMod L₂) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ P γ s ↔
      s = SimpleCycle.canonAltSum2DMod L₁ L₂ P γ ∨
        s = -SimpleCycle.canonAltSum2DMod L₁ L₂ P γ := by
  constructor
  · intro hs
    exact SimpleCycle.hasAltSum2DMod_unique L₁ L₂ P
      (SimpleCycle.hasAltSum2DMod_canonAltSum2DMod L₁ L₂ P γ) hs
  · rintro (rfl | rfl)
    · exact SimpleCycle.hasAltSum2DMod_canonAltSum2DMod L₁ L₂ P γ
    · exact (SimpleCycle.hasAltSum2DMod_neg_iff L₁ L₂ P γ _).mpr
        (SimpleCycle.hasAltSum2DMod_canonAltSum2DMod L₁ L₂ P γ)

theorem SimpleCycle.hasAltSum2DMod_zero_iff_canonAltSum2DMod {r n m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ P γ (0, 0) ↔
      SimpleCycle.canonAltSum2DMod L₁ L₂ P γ = (0, 0) := by
  rw [SimpleCycle.hasAltSum2DMod_iff_canonAltSum2DMod]
  constructor
  · rintro (h | h)
    · exact h.symm
    · exact neg_eq_zero.mp h.symm
  · intro h; left; exact h.symm

/-- Number of unoriented simple `2 * g`-cycles in `tannerGraph H` whose canonical 2D modular
alternating sum equals `s`. -/
noncomputable def numSimpleCyclesAltSum {r n m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (H : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ) (s : ZMod L₁ × ZMod L₂) : ℕ :=
  ((tannerSimpleCycles H g).filter fun γ ↦ SimpleCycle.canonAltSum2DMod L₁ L₂ P γ = s).card

theorem numSimpleCyclesAltSum_def {r n m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (H : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ) (s : ZMod L₁ × ZMod L₂) :
    numSimpleCyclesAltSum L₁ L₂ P H g s =
      ((tannerSimpleCycles H g).filter
        fun γ ↦ SimpleCycle.canonAltSum2DMod L₁ L₂ P γ = s).card := by rfl

/-- Zero-sum simple-cycle counts are completely independent of the orientation map `o`. -/
theorem numSimpleCyclesAltSum_zero_eq_of_orientation {r n m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (H : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ)
    (o : SimpleGraph.SimpleCycle (tannerGraph H) → ZMod L₁ × ZMod L₂)
    (ho : ∀ γ, SimpleCycle.HasAltSum2DMod L₁ L₂ P γ (o γ)) :
    ((tannerSimpleCycles H g).filter fun γ ↦ o γ = (0, 0)).card =
      numSimpleCyclesAltSum L₁ L₂ P H g (0, 0) := by
  classical
  rw [numSimpleCyclesAltSum_def]
  congr 1; ext γ
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · intro h0
    exact (SimpleCycle.hasAltSum2DMod_zero_iff_canonAltSum2DMod L₁ L₂ P γ).mp (h0 ▸ ho γ)
  · intro hc
    rcases SimpleCycle.hasAltSum2DMod_unique L₁ L₂ P
      (SimpleCycle.hasAltSum2DMod_canonAltSum2DMod L₁ L₂ P γ) (ho γ) with h | h
    · exact h.trans hc
    · rw [hc] at h; simpa using h

private theorem ite_neg_pair_eq {α : Type*} [AddCommGroup α] [DecidableEq α] (a b : α) :
    (if (-b) = a then (1 : ℕ) else 0) + (if (-b) = -a then 1 else 0) =
      (if b = a then 1 else 0) + (if b = -a then 1 else 0) := by
  have h1 : ((-b) = a) ↔ (b = -a) := neg_eq_iff_eq_neg
  have h2 : ((-b) = -a) ↔ (b = a) := neg_inj
  simp only [h1, h2]
  ring

private theorem ite_neg_pair_eq_left {α : Type*} [AddCommGroup α] [DecidableEq α] (a b : α) :
    (if b = -a then (1 : ℕ) else 0) + (if b = -(-a) then 1 else 0) =
      (if b = a then 1 else 0) + (if b = -a then 1 else 0) := by
  rw [neg_neg, add_comm]

/-- Paired `(±s)` sum `∑ s, nA(s) * (nB(s) + nB(-s))` is completely independent of the
orientation choices `oA`, `oB` (including at 2-torsion `s = -s`). -/
theorem sum_numSimpleCyclesAltSum_pair_eq_of_orientation
    {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (gA gB : ℕ)
    (oA : SimpleGraph.SimpleCycle (tannerGraph A) → ZMod L₁ × ZMod L₂)
    (hoA : ∀ γ, SimpleCycle.HasAltSum2DMod L₁ L₂ Pa γ (oA γ))
    (oB : SimpleGraph.SimpleCycle (tannerGraph B) → ZMod L₁ × ZMod L₂)
    (hoB : ∀ δ, SimpleCycle.HasAltSum2DMod L₁ L₂ Pb δ (oB δ)) :
    (∑ s : ZMod L₁ × ZMod L₂,
      ((tannerSimpleCycles A gA).filter fun γ ↦ oA γ = s).card *
        (((tannerSimpleCycles B gB).filter fun δ ↦ oB δ = s).card +
         ((tannerSimpleCycles B gB).filter fun δ ↦ oB δ = -s).card)) =
    ∑ s : ZMod L₁ × ZMod L₂,
      numSimpleCyclesAltSum L₁ L₂ Pa A gA s *
        (numSimpleCyclesAltSum L₁ L₂ Pb B gB s +
         numSimpleCyclesAltSum L₁ L₂ Pb B gB (-s)) := by
  classical
  have hsum_pair : ∀ (oA' : SimpleGraph.SimpleCycle (tannerGraph A) → ZMod L₁ × ZMod L₂)
      (oB' : SimpleGraph.SimpleCycle (tannerGraph B) → ZMod L₁ × ZMod L₂),
      (∑ s : ZMod L₁ × ZMod L₂,
        ((tannerSimpleCycles A gA).filter fun γ ↦ oA' γ = s).card *
          (((tannerSimpleCycles B gB).filter fun δ ↦ oB' δ = s).card +
           ((tannerSimpleCycles B gB).filter fun δ ↦ oB' δ = -s).card)) =
      ∑ γ ∈ tannerSimpleCycles A gA, ∑ δ ∈ tannerSimpleCycles B gB,
        ((if oB' δ = oA' γ then 1 else 0) + (if oB' δ = -oA' γ then 1 else 0)) := by
    intro oA' oB'
    simp only [Finset.card_filter]
    have h1 : ∀ s : ZMod L₁ × ZMod L₂,
        (∑ γ ∈ tannerSimpleCycles A gA, if oA' γ = s then 1 else 0) *
          ((∑ δ ∈ tannerSimpleCycles B gB, if oB' δ = s then 1 else 0) +
           (∑ δ ∈ tannerSimpleCycles B gB, if oB' δ = -s then 1 else 0)) =
        ∑ γ ∈ tannerSimpleCycles A gA, ∑ δ ∈ tannerSimpleCycles B gB,
          if oA' γ = s then ((if oB' δ = s then 1 else 0) + (if oB' δ = -s then 1 else 0))
          else 0 := by
      intro s
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      split_ifs with h
      · rw [one_mul, ← Finset.sum_add_distrib]
      · simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp
  simp_rw [numSimpleCyclesAltSum_def]
  rw [hsum_pair oA oB, hsum_pair (SimpleCycle.canonAltSum2DMod L₁ L₂ Pa)
    (SimpleCycle.canonAltSum2DMod L₁ L₂ Pb)]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
  rcases SimpleCycle.hasAltSum2DMod_unique L₁ L₂ Pa
    (SimpleCycle.hasAltSum2DMod_canonAltSum2DMod L₁ L₂ Pa γ) (hoA γ) with hA | hA <;>
  rcases SimpleCycle.hasAltSum2DMod_unique L₁ L₂ Pb
    (SimpleCycle.hasAltSum2DMod_canonAltSum2DMod L₁ L₂ Pb δ) (hoB δ) with hB | hB <;>
  rw [hA, hB]
  · exact ite_neg_pair_eq _ _
  · exact ite_neg_pair_eq_left _ _
  · rw [ite_neg_pair_eq_left, ite_neg_pair_eq]

/-- For every `s`, `n(o, s) + n(o, -s)` is independent of the orientation choice `o`. -/
theorem numSimpleCyclesAltSum_add_neg_eq_of_orientation {r n m₁ m₂ : ℕ}
    (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (H : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ) (s : ZMod L₁ × ZMod L₂)
    (o : SimpleGraph.SimpleCycle (tannerGraph H) → ZMod L₁ × ZMod L₂)
    (ho : ∀ γ, SimpleCycle.HasAltSum2DMod L₁ L₂ P γ (o γ)) :
    ((tannerSimpleCycles H g).filter fun γ ↦ o γ = s).card +
      ((tannerSimpleCycles H g).filter fun γ ↦ o γ = -s).card =
    numSimpleCyclesAltSum L₁ L₂ P H g s + numSimpleCyclesAltSum L₁ L₂ P H g (-s) := by
  classical
  simp only [numSimpleCyclesAltSum_def, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rcases SimpleCycle.hasAltSum2DMod_unique L₁ L₂ P
    (SimpleCycle.hasAltSum2DMod_canonAltSum2DMod L₁ L₂ P γ) (ho γ) with h | h
  · rw [h]
  · rw [h]; exact ite_neg_pair_eq s (SimpleCycle.canonAltSum2DMod L₁ L₂ P γ)

end UnorientedTannerCycles

section BipartiteWalkHelpers

private theorem tannerGraph_bipartite_parity {ι κ : Type*} {H : Matrix ι κ (ZMod 2)} :
    ∀ {u v : ι ⊕ κ} (w : (tannerGraph H).Walk u v),
      (Even w.length ↔ (u.isLeft ↔ v.isLeft))
  | _, _, .nil => by simp
  | u, v, .cons (v := x) h w => by
    have ih := tannerGraph_bipartite_parity w
    have hswap : u.isLeft ≠ x.isLeft := by
      rcases u with _ | _ <;> rcases x with _ | _ <;> simp_all
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    constructor
    · intro hne; have hne' : ¬(x.isLeft ↔ v.isLeft) := mt ih.mpr hne
      rcases u with _ | _ <;> rcases x with _ | _ <;> rcases v with _ | _ <;> simp_all
    · intro huv hev
      have hxv := ih.mp hev
      rcases u with _ | _ <;> rcases x with _ | _ <;> rcases v with _ | _ <;> simp_all

/-- Every closed walk in `tannerGraph H` has even length. -/
theorem tannerWalk_even_length {ι κ : Type*} {H : Matrix ι κ (ZMod 2)}
    {u : ι ⊕ κ} (w : (tannerGraph H).Walk u u) : Even w.length :=
  (tannerGraph_bipartite_parity w).mpr Iff.rfl

private def stepSignedCount {r n : ℕ} (a b : Fin r ⊕ Fin n) (p : Fin r × Fin n) : ℤ :=
  if a = Sum.inr p.2 ∧ b = Sum.inl p.1 then 1
  else if a = Sum.inl p.1 ∧ b = Sum.inr p.2 then -1 else 0

private theorem stepSignedCount_symm {r n : ℕ} (a b : Fin r ⊕ Fin n) (p : Fin r × Fin n) :
    stepSignedCount b a p = -stepSignedCount a b p := by
  rcases a with i | j <;> rcases b with i' | j' <;> simp [stepSignedCount]
  · by_cases h : i = p.1 ∧ j' = p.2
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(j' = p.2 ∧ i = p.1) := fun ⟨x, y⟩ ↦ h ⟨y, x⟩
      simp [h, h']
  · by_cases h : j = p.2 ∧ i' = p.1
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(i' = p.1 ∧ j = p.2) := fun ⟨x, y⟩ ↦ h ⟨y, x⟩
      simp [h, h']

private theorem walkSignedEdgeCount_cons {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u x v : Fin r ⊕ Fin n} (h : (tannerGraph H).Adj u x) (w : (tannerGraph H).Walk x v)
    (p : Fin r × Fin n) :
    walkSignedEdgeCount (SimpleGraph.Walk.cons h w) p =
      stepSignedCount u x p + walkSignedEdgeCount w p := rfl

/-- Reversing a walk negates its signed edge counts. -/
@[simp]
theorem walkSignedEdgeCount_reverse {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u v : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u v) (p : Fin r × Fin n) :
    walkSignedEdgeCount w.reverse p = -walkSignedEdgeCount w p := by
  induction w with
  | nil => simp
  | @cons u x v h w ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkSignedEdgeCount_append, ih,
      walkSignedEdgeCount_cons, walkSignedEdgeCount_cons, walkSignedEdgeCount_nil,
      stepSignedCount_symm x u p]
    ring

private theorem walkSignedEdgeCount_eq_zero_of_notMem_edges {r n : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} {u v : Fin r ⊕ Fin n}
    {w : (tannerGraph H).Walk u v} {i : Fin r} {j : Fin n}
    (hnot : s(Sum.inl i, Sum.inr j) ∉ w.edges) :
    walkSignedEdgeCount w (i, j) = 0 := by
  induction w with
  | nil => simp
  | @cons a b c h rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hstep : stepSignedCount a b (i, j) = 0 := by
      unfold stepSignedCount
      split_ifs with h1 h2
      · exact absurd (Sym2.eq_swap.trans (by rw [h1.1, h1.2])) hnot.1
      · exact absurd (by rw [h2.1, h2.2]) hnot.1
      · rfl
    rw [walkSignedEdgeCount_cons, hstep, zero_add]
    exact ih hnot.2

/-- Every genuine simple cycle in `tannerGraph H` has at least one edge with nonzero signed
traversal multiplicity. -/
theorem walkSignedEdgeCount_ne_zero_of_isCycle {r n : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} {u : Fin r ⊕ Fin n}
    {c : (tannerGraph H).Walk u u} (hc : c.IsCycle) :
    ∃ p : Fin r × Fin n, walkSignedEdgeCount c p ≠ 0 := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons u x _ h q =>
    rcases (SimpleGraph.Walk.cons_isCycle_iff q h).mp hc with ⟨hq, hnot⟩
    have hnot' : s(x, u) ∉ q.edges := by simpa [Sym2.eq_swap] using hnot
    rcases u with i | j <;> rcases x with i' | j'
    · exact absurd h (tannerGraph_adj_inl_inl H i i')
    · refine ⟨(i, j'), ?_⟩
      rw [walkSignedEdgeCount_cons, walkSignedEdgeCount_eq_zero_of_notMem_edges hnot, add_zero]
      simp [stepSignedCount]
    · refine ⟨(i', j), ?_⟩
      rw [walkSignedEdgeCount_cons, walkSignedEdgeCount_eq_zero_of_notMem_edges hnot', add_zero]
      simp [stepSignedCount]
    · exact absurd h (tannerGraph_adj_inr_inr H j j')

/-- Every closed walk of length `2` in `tannerGraph H` has identically zero signed edge count. -/
theorem walkSignedEdgeCount_eq_zero_of_length_two {r n : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} {u : Fin r ⊕ Fin n}
    (w : (tannerGraph H).Walk u u) (hlen : w.length = 2) (p : Fin r × Fin n) :
    walkSignedEdgeCount w p = 0 := by
  rcases w with _ | ⟨h₁, q₁⟩; · simp at hlen
  rcases q₁ with _ | ⟨h₂, q₂⟩; · simp at hlen
  cases q₂ with
  | cons _ _ => simp at hlen
  | nil =>
    rename_i v₁
    rw [walkSignedEdgeCount_cons, walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero,
      stepSignedCount_symm u v₁ p]
    ring

private theorem isCycle_of_len_ge_three_nodup {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) : p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    rename_i v; rw [SimpleGraph.Walk.cons_isCycle_iff]
    have hq_support : q.support.Nodup := by simpa using hnodup
    refine ⟨SimpleGraph.Walk.IsPath.mk' hq_support, ?_⟩
    cases q with
    | nil => simp at hlen
    | cons h₁ q₁ =>
      intro hmem; simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem₁
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h.ne rfl
        · have hnil : q₁.Nil := SimpleGraph.Walk.isPath_iff_nil.mp
            (SimpleGraph.Walk.IsPath.mk' (List.nodup_cons.mp hq_support).2)
          cases hnil; simp at hlen
      · exact (List.nodup_cons.mp hq_support).1
          (SimpleGraph.Walk.mem_support_of_mem_edges hmem₁ (Sym2.mem_mk_right u v))

private theorem bipartite_isCycle_of_len4 {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {v₀ v₁ v₂ v₃ : Fin r ⊕ Fin n}
    (h01 : (tannerGraph H).Adj v₀ v₁) (h12 : (tannerGraph H).Adj v₁ v₂)
    (h23 : (tannerGraph H).Adj v₂ v₃) (h30 : (tannerGraph H).Adj v₃ v₀)
    (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃) :
    (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))).IsCycle := by
  refine isCycle_of_len_ge_three_nodup _ (by simp) ?_
  change ([v₁, v₂, v₃, v₀] : List (Fin r ⊕ Fin n)).Nodup
  simp [List.nodup_cons, h01.ne.symm, h12.ne, h23.ne, h30.ne, h02.symm, h13]

/-- Any closed walk of length `4` in `tannerGraph H` is either a simple `4`-cycle or has
identically zero signed edge counts. -/
theorem bipartite_closedWalk_length_four {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u u) (hlen : w.length = 4) :
    w.IsCycle ∨ ∀ p : Fin r × Fin n, walkSignedEdgeCount w p = 0 := by
  rcases w with _ | ⟨h01, w1⟩; · simp at hlen
  rcases w1 with _ | ⟨h12, w2⟩; · simp at hlen
  rcases w2 with _ | ⟨h23, w3⟩; · simp at hlen
  rcases w3 with _ | ⟨h30, w4⟩; · simp at hlen
  cases w4 with
  | cons _ _ => simp at hlen
  | nil =>
    rename_i v₁ v₂ v₃
    by_cases h02 : u = v₂
    · subst h02; right; intro p
      simp only [walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero]
      rw [stepSignedCount_symm u v₁ p, stepSignedCount_symm u v₃ p]; ring
    · by_cases h13 : v₁ = v₃
      · subst h13; right; intro p
        simp only [walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero]
        rw [stepSignedCount_symm v₁ u p, stepSignedCount_symm v₁ v₂ p]; ring
      · left; exact bipartite_isCycle_of_len4 h01 h12 h23 h30 h02 h13

private theorem tannerGraph_adj_ne_isLeft {ι κ : Type*} {H : Matrix ι κ (ZMod 2)}
    {u v : ι ⊕ κ} (h : (tannerGraph H).Adj u v) : u.isLeft ≠ v.isLeft := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all

/-- Any closed walk of length `6` in `tannerGraph H` either is a simple `6`-cycle, has
identically zero signed edge counts, or has the same signed edge counts as a simple `4`-cycle. -/
theorem bipartite_closedWalk_length_six {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u u) (hlen : w.length = 6) :
    w.IsCycle ∨
      (∀ p : Fin r × Fin n, walkSignedEdgeCount w p = 0) ∨
      ∃ (u' : Fin r ⊕ Fin n) (c : (tannerGraph H).Walk u' u'),
        c.IsCycle ∧ c.length = 4 ∧
        ∀ p : Fin r × Fin n, walkSignedEdgeCount w p = walkSignedEdgeCount c p := by
  rcases w with _ | ⟨h01, w1⟩; · simp at hlen
  rcases w1 with _ | ⟨h12, w2⟩; · simp at hlen
  rcases w2 with _ | ⟨h23, w3⟩; · simp at hlen
  rcases w3 with _ | ⟨h34, w4⟩; · simp at hlen
  rcases w4 with _ | ⟨h45, w5⟩; · simp at hlen
  rcases w5 with _ | ⟨h50, w6⟩; · simp at hlen
  cases w6 with
  | cons _ _ => simp at hlen
  | nil =>
    rename_i v₁ v₂ v₃ v₄ v₅
    have red4 : ∀ {u' : Fin r ⊕ Fin n} (c : (tannerGraph H).Walk u' u'),
        c.length = 4 →
        (∀ p : Fin r × Fin n, walkSignedEdgeCount (.cons h01 (.cons h12 (.cons h23
          (.cons h34 (.cons h45 (.cons h50 .nil)))))) p = walkSignedEdgeCount c p) →
        (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23 (.cons h34
            (.cons h45 (.cons h50 .nil)))))).IsCycle ∨
          (∀ p : Fin r × Fin n, walkSignedEdgeCount (.cons h01 (.cons h12 (.cons h23
            (.cons h34 (.cons h45 (.cons h50 .nil)))))) p = 0) ∨
          ∃ (u'' : Fin r ⊕ Fin n) (c' : (tannerGraph H).Walk u'' u''),
            c'.IsCycle ∧ c'.length = 4 ∧
            ∀ p : Fin r × Fin n, walkSignedEdgeCount (.cons h01 (.cons h12 (.cons h23
              (.cons h34 (.cons h45 (.cons h50 .nil)))))) p = walkSignedEdgeCount c' p := by
      intro u' c hc4 heq
      rcases bipartite_closedWalk_length_four c hc4 with hc | hz
      · exact Or.inr (Or.inr ⟨u', c, hc, hc4, heq⟩)
      · exact Or.inr (Or.inl fun p ↦ (heq p).trans (hz p))
    by_cases h02 : u = v₂
    · subst h02
      refine red4 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))) rfl fun p ↦ ?_
      simp only [walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero]
      rw [stepSignedCount_symm u v₁ p]; ring
    · by_cases h04 : u = v₄
      · subst h04
        refine red4 (.cons h01 (.cons h12 (.cons h23 (.cons h34 .nil)))) rfl fun p ↦ ?_
        simp only [walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero]
        rw [stepSignedCount_symm u v₅ p]; ring
      · by_cases h24 : v₂ = v₄
        · subst h24
          refine red4 (.cons h01 (.cons h12 (.cons h45 (.cons h50 .nil)))) rfl fun p ↦ ?_
          simp only [walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero]
          rw [stepSignedCount_symm v₂ v₃ p]; ring
        · by_cases h13 : v₁ = v₃
          · subst h13
            refine red4 (.cons h01 (.cons h34 (.cons h45 (.cons h50 .nil)))) rfl fun p ↦ ?_
            simp only [walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero]
            rw [stepSignedCount_symm v₁ v₂ p]; ring
          · by_cases h15 : v₁ = v₅
            · subst h15
              refine red4 (.cons h12 (.cons h23 (.cons h34 (.cons h45 .nil)))) rfl fun p ↦ ?_
              simp only [walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero]
              rw [stepSignedCount_symm u v₁ p]; ring
            · by_cases h35 : v₃ = v₅
              · subst h35
                refine red4 (.cons h01 (.cons h12 (.cons h23 (.cons h50 .nil)))) rfl fun p ↦ ?_
                simp only [walkSignedEdgeCount_cons, walkSignedEdgeCount_nil, add_zero]
                rw [stepSignedCount_symm v₃ v₄ p]; ring
              · left
                refine isCycle_of_len_ge_three_nodup _ (by simp) ?_
                change ([v₁, v₂, v₃, v₄, v₅, u] : List (Fin r ⊕ Fin n)).Nodup
                have s01 := tannerGraph_adj_ne_isLeft h01
                have s12 := tannerGraph_adj_ne_isLeft h12
                have s23 := tannerGraph_adj_ne_isLeft h23
                have s34 := tannerGraph_adj_ne_isLeft h34
                have s45 := tannerGraph_adj_ne_isLeft h45
                have s50 := tannerGraph_adj_ne_isLeft h50
                have bool_ne_chain : ∀ {a b c d : Bool}, a ≠ b → b ≠ c → c ≠ d → a ≠ d := by
                  intro a b c d hab hbc hcd
                  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
                have h10 : v₁ ≠ u := h01.symm.ne
                have h14 : v₁ ≠ v₄ := fun q ↦
                  bool_ne_chain s12 s23 s34 (congrArg Sum.isLeft q)
                have h25 : v₂ ≠ v₅ := fun q ↦
                  bool_ne_chain s23 s34 s45 (congrArg Sum.isLeft q)
                have h30 : v₃ ≠ u := fun q ↦
                  (bool_ne_chain s01 s12 s23).symm (congrArg Sum.isLeft q)
                have h20 : v₂ ≠ u := fun q ↦ h02 q.symm
                have h31 : v₃ ≠ v₁ := fun q ↦ h13 q.symm
                have h40 : v₄ ≠ u := fun q ↦ h04 q.symm
                have h41 : v₄ ≠ v₁ := fun q ↦ h14 q.symm
                have h42 : v₄ ≠ v₂ := fun q ↦ h24 q.symm
                have h51 : v₅ ≠ v₁ := fun q ↦ h15 q.symm
                have h52 : v₅ ≠ v₂ := fun q ↦ h25 q.symm
                have h53 : v₅ ≠ v₃ := fun q ↦ h35 q.symm
                simp [List.nodup_cons, h12.ne, h13, h14, h15, h10, h23.ne, h24, h25, h20,
                  h34.ne, h35, h30, h45.ne, h40, h50.ne]

/-- Same-sum 2D modular corollary of `bipartite_closedWalk_length_six`. -/
theorem walkAltSum2DMod_bipartite_length_six {r n m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    {u : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u u) (hlen : w.length = 6) :
    w.IsCycle ∨
      walkAltSum2DMod L₁ L₂ P w = (0, 0) ∨
      ∃ (u' : Fin r ⊕ Fin n) (c : (tannerGraph H).Walk u' u'),
        c.IsCycle ∧ c.length = 4 ∧ walkAltSum2DMod L₁ L₂ P w = walkAltSum2DMod L₁ L₂ P c := by
  rcases bipartite_closedWalk_length_six w hlen with hw | hz | ⟨u', c, hc, hc4, heq⟩
  · exact Or.inl hw
  · right; left
    ext <;> simp [walkAltSum2DMod_def, walkAltSum_eq_sum_signedEdgeCount, hz]
  · right; right
    refine ⟨u', c, hc, hc4, ?_⟩
    ext <;> simp [walkAltSum2DMod_def, walkAltSum_eq_sum_signedEdgeCount, heq]

/-- Every unoriented simple cycle in `tannerGraph H` admits a cycle-walk representative starting
at a variable node `Sum.inr j`. -/
theorem exists_vn_walk_of_simpleCycle {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    ∃ (j : Fin n) (c : (tannerGraph H).Walk (Sum.inr j) (Sum.inr j)) (hc : c.IsCycle),
      SimpleGraph.SimpleCycle.ofWalk c hc = γ := by
  classical
  let u := SimpleCycle.canonStart γ
  let c0 := SimpleCycle.canonWalk γ
  have hc0 := SimpleCycle.canonWalk_isCycle γ
  cases h0 : u with
  | inr j =>
    refine ⟨j, c0.copy h0 h0, by simpa using hc0, ?_⟩
    have he : SimpleGraph.SimpleCycle.ofWalk (c0.copy h0 h0) (by simpa using hc0) =
        SimpleGraph.SimpleCycle.ofWalk c0 hc0 := by
      ext e; simp
    exact he.trans (SimpleCycle.ofWalk_canonWalk γ)
  | inl i =>
    have hcases : ∃ (x : Fin r ⊕ Fin n) (h : (tannerGraph H).Adj u x)
        (q : (tannerGraph H).Walk x u), c0 = .cons h q := by
      cases hc0_eq : c0 with
      | nil => exact absurd hc0_eq hc0.ne_nil
      | cons h q => exact ⟨_, h, q, rfl⟩
    rcases hcases with ⟨x, h, q, hc0_eq⟩
    have hx_mem : x ∈ c0.support := by
      rw [hc0_eq]; simp
    have h' : (tannerGraph H).Adj (Sum.inl i) x := h0 ▸ h
    cases hx : x with
    | inl i' => exact absurd (hx ▸ h') (tannerGraph_adj_inl_inl H i i')
    | inr j =>
      have hx_mem' : Sum.inr j ∈ c0.support := hx ▸ hx_mem
      refine ⟨j, c0.rotate (Sum.inr j) hx_mem', hc0.rotate hx_mem', ?_⟩
      rw [SimpleGraph.SimpleCycle.ofWalk_rotate c0 hc0 hx_mem', SimpleCycle.ofWalk_canonWalk]

end BipartiteWalkHelpers

section BoxProdPullbackHelpers

/-- Injectivity of `Sym2.map` induced by an injective vertex map. -/
theorem sym2_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ he
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      change s(f a₁, f b₁) = s(f a₂, f b₂) at he
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf h1, hf h2]
      · rw [hf h1, hf h2, Sym2.eq_swap]

/-- Mapping an unoriented simple cycle along an injective graph homomorphism. -/
def simpleCycleMap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (γ : SimpleGraph.SimpleCycle G) :
    SimpleGraph.SimpleCycle H :=
  ⟨γ.edges.map ⟨Sym2.map f, sym2_map_inj hf⟩, by
    obtain ⟨u, c, hc, hγ⟩ := γ.exists_ofWalk_eq
    refine ⟨f u, c.map f, hc.map hf, fun e ↦ ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.Walk.edges_map,
      List.mem_map]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc e₀).mp (hγ ▸ he₀), rfl⟩
    · rintro ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, hγ ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc e₀).mpr he₀, rfl⟩⟩

@[simp]
theorem simpleCycleMap_edges {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (γ : SimpleGraph.SimpleCycle G) :
    (simpleCycleMap f hf γ).edges = γ.edges.map ⟨Sym2.map f, sym2_map_inj hf⟩ := by rfl

@[simp]
theorem simpleCycleMap_length {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (γ : SimpleGraph.SimpleCycle G) :
    (simpleCycleMap f hf γ).length = γ.length := by
  simp [SimpleGraph.SimpleCycle.length_def, simpleCycleMap_edges]

@[simp]
theorem simpleCycleMap_ofWalk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    simpleCycleMap f hf (SimpleGraph.SimpleCycle.ofWalk c hc) =
      SimpleGraph.SimpleCycle.ofWalk (c.map f) (hc.map hf) := by
  ext e
  simp only [simpleCycleMap_edges, Finset.mem_map, Function.Embedding.coeFn_mk,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_map, List.mem_map]

theorem simpleCycleMap_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) :
    Function.Injective (simpleCycleMap f hf) := by
  intro γ₁ γ₂ h
  apply SimpleGraph.SimpleCycle.ext
  exact Finset.map_injective ⟨Sym2.map f, sym2_map_inj hf⟩
    (congrArg SimpleGraph.SimpleCycle.edges h)

/-- Product of two graph homomorphisms as a homomorphism on the Cartesian box product. -/
@[expose] def boxProdHom {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ →g G₂) (g : H₁ →g H₂) :
    (G₁ □ H₁) →g (G₂ □ H₂) where
  toFun p := (f p.1, g p.2)
  map_rel' {p q} h := by
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hf, h2⟩ | ⟨hg, h1⟩
    · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨f.map_rel hf, congrArg g h2⟩)
    · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨g.map_rel hg, congrArg f h1⟩)

@[simp]
theorem boxProdHom_apply {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ →g G₂) (g : H₁ →g H₂) (p : V₁ × W₁) :
    boxProdHom f g p = (f p.1, g p.2) := rfl

theorem boxProdHom_injective {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {f : G₁ →g G₂} {g : H₁ →g H₂}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (boxProdHom f g) := by
  intro p q h
  exact Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))

theorem ofBoxProdLeft_map_boxProdHom {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableEq W₁] [DecidableEq W₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : G₁ →g G₂) (g : H₁ →g H₂) :
    ∀ {p q : V₁ × W₁} (w : (G₁ □ H₁).Walk p q),
      (w.map (boxProdHom f g)).ofBoxProdLeft = w.ofBoxProdLeft.map f
  | _, _, .nil => rfl
  | p, _, .cons (v := q) h w => by
    have ih := ofBoxProdLeft_map_boxProdHom f g w
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG₁, h2⟩ | ⟨hH₁, h1⟩
    · dsimp only at hG₁ h2
      subst h2
      have hG₂ : G₂.Adj (f p1) (f q1) := f.map_rel hG₁
      have hL : (SimpleGraph.Walk.cons h w).ofBoxProdLeft =
          SimpleGraph.Walk.cons hG₁ w.ofBoxProdLeft := by
        simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases, hG₁]
      have hR : ((SimpleGraph.Walk.cons h w).map (boxProdHom f g)).ofBoxProdLeft =
          SimpleGraph.Walk.cons hG₂ (w.map (boxProdHom f g)).ofBoxProdLeft := by
        simp [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases, hG₂]
      rw [hL, hR, SimpleGraph.Walk.map_cons, ih]; rfl
    · dsimp only at hH₁ h1
      subst h1
      have hL : (SimpleGraph.Walk.cons h w).ofBoxProdLeft = w.ofBoxProdLeft := by
        simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases]
      have hR : ((SimpleGraph.Walk.cons h w).map (boxProdHom f g)).ofBoxProdLeft =
          (w.map (boxProdHom f g)).ofBoxProdLeft := by
        simp [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases]
      rw [hL, hR, ih]

theorem ofBoxProdRight_map_boxProdHom {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (f : G₁ →g G₂) (g : H₁ →g H₂) :
    ∀ {p q : V₁ × W₁} (w : (G₁ □ H₁).Walk p q),
      (w.map (boxProdHom f g)).ofBoxProdRight = w.ofBoxProdRight.map g
  | _, _, .nil => rfl
  | p, _, .cons (v := q) h w => by
    have ih := ofBoxProdRight_map_boxProdHom f g w
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG₁, h2⟩ | ⟨hH₁, h1⟩
    · dsimp only at hG₁ h2
      subst h2
      have hL : (SimpleGraph.Walk.cons h w).ofBoxProdRight = w.ofBoxProdRight := by
        simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]
      have hR : ((SimpleGraph.Walk.cons h w).map (boxProdHom f g)).ofBoxProdRight =
          (w.map (boxProdHom f g)).ofBoxProdRight := by
        simp [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]
      rw [hL, hR, ih]
    · dsimp only at hH₁ h1
      subst h1
      have hH₂ : H₂.Adj (g p2) (g q2) := g.map_rel hH₁
      have hL : (SimpleGraph.Walk.cons h w).ofBoxProdRight =
          SimpleGraph.Walk.cons hH₁ w.ofBoxProdRight := by
        simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases, hH₁]
      have hR : ((SimpleGraph.Walk.cons h w).map (boxProdHom f g)).ofBoxProdRight =
          SimpleGraph.Walk.cons hH₂ (w.map (boxProdHom f g)).ofBoxProdRight := by
        simp [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.ofBoxProdRight, Or.by_cases, hH₂]
      rw [hL, hR, SimpleGraph.Walk.map_cons, ih]; rfl

private theorem walk_pullback_aux {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ →g G₂) (hφ : Function.Injective φ) :
    ∀ {u v : V₂} (w : G₂.Walk u v) {x y : V₁} (hu : φ x = u) (hv : φ y = v),
      (∀ e ∈ w.edges, ∃ a b : V₁, G₁.Adj a b ∧ s(φ a, φ b) = e) →
      ∃ w₁ : G₁.Walk x y, w₁.map φ = w.copy hu.symm hv.symm
  | u, _, .nil, x, y, hu, hv, _ => by
    obtain rfl : x = y := hφ (hu.trans hv.symm)
    subst hu
    exact ⟨.nil, rfl⟩
  | u, v, .cons (v := z) h rest, x, y, hu, hv, he => by
    subst hu
    obtain ⟨a, b, hab, hsym⟩ := he s(φ x, z) (by simp)
    have hnext : ∃ z₁ : V₁, φ z₁ = z ∧ G₁.Adj x z₁ := by
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hax, hbz⟩ | ⟨haz, hbx⟩
      · obtain rfl : x = a := hφ hax.symm
        exact ⟨b, hbz, hab⟩
      · obtain rfl : x = b := hφ hbx.symm
        exact ⟨a, haz, hab.symm⟩
    rcases hnext with ⟨z₁, hz₁, hxz⟩
    obtain ⟨rest₁, hrest⟩ := walk_pullback_aux φ hφ rest hz₁ hv fun e he' ↦ he e (by simp [he'])
    refine ⟨.cons hxz rest₁, ?_⟩
    subst hz₁; subst hv
    simpa [SimpleGraph.Walk.map_cons] using hrest

/-- Pull back a walk along an injective graph homomorphism `φ : G₁ →g G₂` when every edge of `w`
lifts to an adjacency in `G₁`. -/
theorem walk_pullback_of_hom {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ →g G₂) (hφ : Function.Injective φ) {x y : V₁} (w : G₂.Walk (φ x) (φ y))
    (he : ∀ e ∈ w.edges, ∃ a b : V₁, G₁.Adj a b ∧ s(φ a, φ b) = e) :
    ∃ w₁ : G₁.Walk x y, w₁.map φ = w :=
  walk_pullback_aux φ hφ w rfl rfl he

/-- Pull back a closed simple cycle along an injective graph homomorphism `φ : G₁ →g G₂`. -/
theorem isCycle_pullback_of_hom {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ →g G₂) (hφ : Function.Injective φ) {x : V₁} (w : G₂.Walk (φ x) (φ x))
    (hw : w.IsCycle) (he : ∀ e ∈ w.edges, ∃ a b : V₁, G₁.Adj a b ∧ s(φ a, φ b) = e) :
    ∃ (w₁ : G₁.Walk x x) (hw₁ : w₁.IsCycle),
      simpleCycleMap φ hφ (SimpleGraph.SimpleCycle.ofWalk w₁ hw₁) =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
  obtain ⟨w₁, hw₁_map⟩ := walk_pullback_of_hom φ hφ w he
  have hnodup : w₁.support.tail.Nodup := by
    have ht : (w₁.support.tail).map φ = w.support.tail := by
      rw [← hw₁_map, SimpleGraph.Walk.support_map, List.map_tail]
    exact List.Nodup.of_map φ (ht ▸ hw.support_nodup)
  have hlen : 3 ≤ w₁.length := by
    simpa [← hw₁_map, SimpleGraph.Walk.length_map] using hw.three_le_length
  have hw₁ : w₁.IsCycle := isCycle_of_len_ge_three_nodup w₁ hlen hnodup
  refine ⟨w₁, hw₁, ?_⟩
  rw [simpleCycleMap_ofWalk]
  ext e
  simp [← hw₁_map]

/-- Vertex support inclusion for `ofBoxProdLeft` and `ofBoxProdRight`. -/
theorem mem_support_ofBoxProd_of_mem_support {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q) {x : V × W},
      x ∈ w.support → x.1 ∈ w.ofBoxProdLeft.support ∧ x.2 ∈ w.ofBoxProdRight.support
  | p, _, .nil, x, hx => by
    have hxp : x = p := by simpa using hx
    subst hxp
    simp [SimpleGraph.Walk.ofBoxProdLeft, SimpleGraph.Walk.ofBoxProdRight]
  | p, _, .cons (v := q) h w, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨SimpleGraph.Walk.start_mem_support _, SimpleGraph.Walk.start_mem_support _⟩
    · have ih := mem_support_ofBoxProd_of_mem_support w hx'
      rcases p with ⟨p1, p2⟩
      rcases q with ⟨q1, q2⟩
      rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
      · dsimp only at hG h2
        subst h2
        have hL : (SimpleGraph.Walk.cons h w).ofBoxProdLeft =
            SimpleGraph.Walk.cons hG w.ofBoxProdLeft := by
          simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases, hG]
        have hR : (SimpleGraph.Walk.cons h w).ofBoxProdRight = w.ofBoxProdRight := by
          simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]
        rw [hL, hR]
        exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
      · dsimp only at hH h1
        subst h1
        have hL : (SimpleGraph.Walk.cons h w).ofBoxProdLeft = w.ofBoxProdLeft := by
          simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases]
        have hR : (SimpleGraph.Walk.cons h w).ofBoxProdRight =
            SimpleGraph.Walk.cons hH w.ofBoxProdRight := by
          simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases, hH]
        rw [hL, hR]
        exact ⟨ih.1, List.mem_cons_of_mem _ ih.2⟩

/-- For any closed non-nil walk `w`, the number of distinct vertices in `w.support` is at most
`w.length`. -/
theorem closedWalk_support_card_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (w : G.Walk u u) (hne : 0 < w.length) : w.support.toFinset.card ≤ w.length := by
  have hsub : w.support.toFinset ⊆ w.support.tail.toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv ⊢
    cases w with
    | nil => simp at hne
    | cons h q =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp
      · simp [hv']
  calc w.support.toFinset.card ≤ w.support.tail.toFinset.card := Finset.card_le_card hsub
    _ ≤ w.support.tail.length := List.toFinset_card_le _
    _ = w.length := by simp

/-- Every simple cycle `w` in `G □ H` satisfies
`w.length ≤ |supp(wL)| * |supp(wR)|`. -/
theorem boxProd_isCycle_length_le_prod_support {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {p : V × W} (w : (G □ H).Walk p p) (hw : w.IsCycle) :
    w.length ≤ w.ofBoxProdLeft.support.toFinset.card * w.ofBoxProdRight.support.toFinset.card := by
  have hsub : w.support.tail.toFinset ⊆
      w.ofBoxProdLeft.support.toFinset ×ˢ w.ofBoxProdRight.support.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have hmem := mem_support_ofBoxProd_of_mem_support w (List.mem_of_mem_tail hx)
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hmem.1, List.mem_toFinset.mpr hmem.2⟩
  have hcard : w.support.tail.toFinset.card = w.length := by
    rw [List.toFinset_card_of_nodup hw.support_nodup, List.length_tail,
      SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
  calc w.length = w.support.tail.toFinset.card := hcard.symm
    _ ≤ (w.ofBoxProdLeft.support.toFinset ×ˢ w.ofBoxProdRight.support.toFinset).card :=
      Finset.card_le_card hsub
    _ = w.ofBoxProdLeft.support.toFinset.card * w.ofBoxProdRight.support.toFinset.card :=
      Finset.card_product _ _

/-- Pull back `walkAltSum` along a side-preserving homomorphism between Tanner graphs. -/
theorem walkAltSum_map_sideHom {r₁ n₁ r₂ n₂ m : ℕ}
    {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (fL : Fin r₁ → Fin r₂) (fR : Fin n₁ → Fin n₂)
    (φ : tannerGraph H₁ →g tannerGraph H₂)
    (hL : ∀ i : Fin r₁, φ (Sum.inl i) = Sum.inl (fL i))
    (hR : ∀ j : Fin n₁, φ (Sum.inr j) = Sum.inr (fR j))
    (P : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1))) :
    ∀ {u v : Fin r₁ ⊕ Fin n₁} (w : (tannerGraph H₁).Walk u v),
      walkAltSum P (w.map φ) = walkAltSum (Matrix.of fun i j ↦ P (fL i) (fR j)) w
  | _, _, .nil => rfl
  | u, _, .cons h w => by
    have ih := walkAltSum_map_sideHom fL fR φ hL hR P w
    rw [SimpleGraph.Walk.map_cons, walkAltSum_cons, walkAltSum_cons, ih]
    congr 1
    rcases u with i | j <;> rename_i x <;> rcases x with i' | j'
    · exact absurd h (tannerGraph_adj_inl_inl H₁ i i')
    · rw [hL i, hR j']; simp
    · rw [hR j, hL i']; simp
    · exact absurd h (tannerGraph_adj_inr_inr H₁ j j')

/-- Every edge in `(tannerGraph H).edgeSet` has the form `s(Sum.inl i, Sum.inr j)` with
`H i j = 1`. -/
theorem exists_mem_tannerGraph_edgeSet {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {e : Sym2 (Fin r ⊕ Fin n)} (he : e ∈ (tannerGraph H).edgeSet) :
    ∃ (i : Fin r) (j : Fin n), H i j = 1 ∧ e = s(Sum.inl i, Sum.inr j) := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases u with i | j <;> rcases v with i' | j'
    · exact absurd he (tannerGraph_adj_inl_inl H i i')
    · exact ⟨i, j', (tannerGraph_adj_inl_inr H i j').mp he, rfl⟩
    · exact ⟨i', j, (tannerGraph_adj_inr_inl H j i').mp he, Sym2.eq_swap⟩
    · exact absurd he (tannerGraph_adj_inr_inr H j j')

/-- The edge set of `tannerGraph H` has cardinality `numEdges H`. -/
theorem tannerGraph_edgeFinset_card {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    [Fintype (tannerGraph H).edgeSet] :
    (tannerGraph H).edgeFinset.card = numEdges H := by
  classical
  rw [numEdges_def]
  refine (Finset.card_bij (fun (p : Fin r × Fin n) _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact SimpleGraph.mem_edgeFinset.mpr ((tannerGraph_adj_inl_inr H p.1 p.2).mpr hp)
  · intro p q _ _ hpq
    rw [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 (by simp)
  · intro e he
    obtain ⟨i, j, hij, rfl⟩ := exists_mem_tannerGraph_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

end BoxProdPullbackHelpers

end Papers.arxiv_2305_00137
