module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19314.TotallyMinimax
public import Mathlib.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Metric

/-!
# Fractional Matching and Cover Duality in Infinite Hypergraphs (Section 4.3)

This module formalizes Section 4.3 of Ron Holzman, *"The minimax property in infinite two-person
win-lose games"* (`arXiv:2310.19314v1`), establishing the reciprocal relationship between the
fractional matching and cover numbers $\nu^*(H), \tau^*(H)$ of a hypergraph $H$ and the upper
and lower values of its associated vertex-edge game $G(H)$, and characterizing those hypergraphs
all of whose partial sub-hypergraphs satisfy weak duality $\nu^*(H') = \tau^*(H')$.

## Main declarations

- `WinLoseGame.Arxiv231019314.IsFractionalMatching`,
  `WinLoseGame.Arxiv231019314.IsFractionalCover`: fractional matchings and covers on $H$.
- `WinLoseGame.Arxiv231019314.fractionalMatchingNumber`,
  `WinLoseGame.Arxiv231019314.fractionalCoverNumber`: invariants $\nu^*(H)$ and $\tau^*(H)$ in
  $[0, \infty]$.
- `WinLoseGame.Arxiv231019314.HasWeakDuality`: weak duality property $\nu^*(H) = \tau^*(H)$
  (`def:46`).
- `WinLoseGame.Arxiv231019314.hypergraphGame`: vertex-edge win-lose game $G(H)$.
- `WinLoseGame.Arxiv231019314.partialSubHypergraph`,
  `WinLoseGame.Arxiv231019314.IsPartialSubhypergraph`,
  `WinLoseGame.Arxiv231019314.tailHypergraph`: partial sub-hypergraphs and the tail hypergraph.
- `WinLoseGame.Arxiv231019314.hypergraphGame_lowerValue_eq_inv_cover`,
  `WinLoseGame.Arxiv231019314.hypergraphGame_upperValue_eq_inv_matching`: value identities
  $\underline{v}(G(H)) = \tau^*(H)^{-1}$ and $\overline{v}(G(H)) = \nu^*(H)^{-1}$ (`eq13`).
- `WinLoseGame.Arxiv231019314.forall_partialSub_hasWeakDuality_iff`: every partial
  sub-hypergraph of $H$ satisfies weak duality if and only if no partial sub-hypergraph is
  isomorphic to the tail hypergraph (`thm:47`).

## Source correspondence

- `\label{def:46}`: `WinLoseGame.Arxiv231019314.HasWeakDuality`.
- `\label{thm:47}`:
  `WinLoseGame.Arxiv231019314.hypergraphGame_lowerValue_eq_inv_cover`,
  `WinLoseGame.Arxiv231019314.hypergraphGame_upperValue_eq_inv_matching`,
  `WinLoseGame.Arxiv231019314.forall_partialSub_hasWeakDuality_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal
open Set Hypergraph

namespace WinLoseGame.Arxiv231019314

/-! ### Shared PMF and payoff helpers -/

private lemma pmf_summable_toReal_hyp {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_hyp {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma bddBelow_range_mixedPayoff_right_hyp {S T : Type*} (G : Game S T) (p : PMF S) :
    BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩

private lemma bddAbove_range_mixedPayoff_left_hyp {S T : Type*} (G : Game S T) (q : PMF T) :
    BddAbove (Set.range fun p : PMF S ↦ G.mixedPayoff p q) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact G.mixedPayoff_le_one p q⟩

private lemma bddAbove_range_inf_hyp {S T : Type*} [Nonempty T] (G : Game S T) :
    BddAbove (Set.range fun p : PMF S ↦
      sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (csInf_le (bddBelow_range_mixedPayoff_right_hyp G p)
    ⟨pure (Classical.arbitrary T), rfl⟩).trans (G.mixedPayoff_le_one _ _)

private lemma bddBelow_range_sup_hyp {S T : Type*} [Nonempty S] (G : Game S T) :
    BddBelow (Set.range fun q : PMF T ↦
      sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q).trans
    (le_csSup (bddAbove_range_mixedPayoff_left_hyp G q) ⟨pure (Classical.arbitrary S), rfl⟩)

/-! ### Fractional matchings, covers, and weak duality -/

/-- A *fractional matching* in a hypergraph $H = (V, \mathcal{E})$ is a function
$f : \mathcal{E} \to \mathbb{R}_{\ge 0}$ such that $\sum_{E \ni v} f(E) \le 1$ for every vertex
$v \in V$. -/
def IsFractionalMatching {V : Type*} (H : Hypergraph V) (f : E(H) → ℝ≥0) : Prop :=
  ∀ v : V(H), (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1) ≤ 1

/-- Definitional unfolding of `IsFractionalMatching`. -/
lemma isFractionalMatching_def {V : Type*} (H : Hypergraph V) (f : E(H) → ℝ≥0) :
    IsFractionalMatching H f =
      (∀ v : V(H), (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1) ≤ 1) := rfl

/-- A *fractional cover* in a hypergraph $H = (V, \mathcal{E})$ is a function
$g : V \to \mathbb{R}_{\ge 0}$ such that $\sum_{v \in E} g(v) \ge 1$ for every edge
$E \in \mathcal{E}$. -/
def IsFractionalCover {V : Type*} (H : Hypergraph V) (g : V(H) → ℝ≥0) : Prop :=
  ∀ e : E(H), 1 ≤ (∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ≥0∞)) v.1)

/-- Definitional unfolding of `IsFractionalCover`. -/
lemma isFractionalCover_def {V : Type*} (H : Hypergraph V) (g : V(H) → ℝ≥0) :
    IsFractionalCover H g =
      (∀ e : E(H), 1 ≤ (∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ≥0∞)) v.1)) := rfl

/-- The total weight $|f| = \sum_{E \in \mathcal{E}} f(E) \in [0, \infty]$ of a fractional
matching $f$. -/
noncomputable def fracMatchingSize {V : Type*} (H : Hypergraph V) (f : E(H) → ℝ≥0) : ℝ≥0∞ :=
  ∑' e : E(H), (f e : ℝ≥0∞)

/-- Definitional unfolding of `fracMatchingSize`. -/
lemma fracMatchingSize_def {V : Type*} (H : Hypergraph V) (f : E(H) → ℝ≥0) :
    fracMatchingSize H f = ∑' e : E(H), (f e : ℝ≥0∞) := rfl

/-- The total weight $|g| = \sum_{v \in V} g(v) \in [0, \infty]$ of a fractional cover $g$. -/
noncomputable def fracCoverSize {V : Type*} (H : Hypergraph V) (g : V(H) → ℝ≥0) : ℝ≥0∞ :=
  ∑' v : V(H), (g v : ℝ≥0∞)

/-- Definitional unfolding of `fracCoverSize`. -/
lemma fracCoverSize_def {V : Type*} (H : Hypergraph V) (g : V(H) → ℝ≥0) :
    fracCoverSize H g = ∑' v : V(H), (g v : ℝ≥0∞) := rfl

/-- The fractional matching number $\nu^*(H) = \sup \{ |f| : f \text{ fractional matching} \}
\in [0, \infty]$. -/
noncomputable def fractionalMatchingNumber {V : Type*} (H : Hypergraph V) : ℝ≥0∞ :=
  ⨆ (f : E(H) → ℝ≥0) (_ : IsFractionalMatching H f), fracMatchingSize H f

/-- Definitional unfolding of `fractionalMatchingNumber`. -/
lemma fractionalMatchingNumber_def {V : Type*} (H : Hypergraph V) :
    fractionalMatchingNumber H =
      ⨆ (f : E(H) → ℝ≥0) (_ : IsFractionalMatching H f), fracMatchingSize H f := rfl

/-- The fractional cover number $\tau^*(H) = \inf \{ |g| : g \text{ fractional cover} \}
\in [0, \infty]$. -/
noncomputable def fractionalCoverNumber {V : Type*} (H : Hypergraph V) : ℝ≥0∞ :=
  ⨅ (g : V(H) → ℝ≥0) (_ : IsFractionalCover H g), fracCoverSize H g

/-- Definitional unfolding of `fractionalCoverNumber`. -/
lemma fractionalCoverNumber_def {V : Type*} (H : Hypergraph V) :
    fractionalCoverNumber H =
      ⨅ (g : V(H) → ℝ≥0) (_ : IsFractionalCover H g), fracCoverSize H g := rfl

/-- A hypergraph $H$ satisfies the *weak duality property* if $\nu^*(H) = \tau^*(H)$. -/
def HasWeakDuality {V : Type*} (H : Hypergraph V) : Prop :=
  fractionalMatchingNumber H = fractionalCoverNumber H

/-- Definitional unfolding of `HasWeakDuality`. -/
lemma hasWeakDuality_def {V : Type*} (H : Hypergraph V) :
    HasWeakDuality H = (fractionalMatchingNumber H = fractionalCoverNumber H) := rfl

/-- The win-lose game $G(H) = (V(H), E(H), \pi)$ associated with a hypergraph $H$, where
player 1 chooses a vertex $v \in V(H)$, player 2 chooses an edge $E \in E(H)$, and player 1
wins if and only if $v \in E$. -/
noncomputable def hypergraphGame {V : Type*} (H : Hypergraph V) : Game V(H) E(H) where
  payoff v e := e.1.indicator (fun _ ↦ (1 : Fin 2)) v.1

/-- Payoff evaluation in `hypergraphGame H`. -/
@[simp]
theorem hypergraphGame_payoff {V : Type*} (H : Hypergraph V) (v : V(H)) (e : E(H)) :
    (hypergraphGame H).payoff v e = e.1.indicator (fun _ ↦ (1 : Fin 2)) v.1 := rfl

/-- Partial sub-hypergraph $(V', \{E \cap V' : E \in \mathcal{E}_0\})$ determined by a vertex
subset $V'$ and an edge subfamily $\mathcal{E}_0$. -/
def partialSubHypergraph {V : Type*} (V' : Set V) (E₀ : Set (Set V)) : Hypergraph V where
  vertexSet := V'
  edgeSet := (fun E ↦ E ∩ V') '' E₀
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨E, -, rfl⟩
    exact Set.inter_subset_right

/-- Vertex set of `partialSubHypergraph`. -/
@[simp]
theorem partialSubHypergraph_vertexSet {V : Type*} (V' : Set V) (E₀ : Set (Set V)) :
    V(partialSubHypergraph V' E₀) = V' := rfl

/-- Edge set of `partialSubHypergraph`. -/
@[simp]
theorem partialSubHypergraph_edgeSet {V : Type*} (V' : Set V) (E₀ : Set (Set V)) :
    E(partialSubHypergraph V' E₀) = (fun E ↦ E ∩ V') '' E₀ := rfl

/-- Predicate asserting that $H'$ is a partial sub-hypergraph of $H$. -/
def IsPartialSubhypergraph {V : Type*} (H H' : Hypergraph V) : Prop :=
  ∃ (V' : Set V) (E₀ : Set (Set V)),
    V' ⊆ V(H) ∧ E₀ ⊆ E(H) ∧ H' = partialSubHypergraph V' E₀

/-- Definitional unfolding of `IsPartialSubhypergraph`. -/
lemma isPartialSubhypergraph_def {V : Type*} (H H' : Hypergraph V) :
    IsPartialSubhypergraph H H' =
      (∃ (V' : Set V) (E₀ : Set (Set V)),
        V' ⊆ V(H) ∧ E₀ ⊆ E(H) ∧ H' = partialSubHypergraph V' E₀) := rfl

/-- The *tail hypergraph* $(\mathbb{N}, \{E_j : j \in \mathbb{N}\})$ with $E_j = \{i \in \mathbb{N}
: j \le i\}$. -/
def tailHypergraph : Hypergraph ℕ where
  vertexSet := Set.univ
  edgeSet := Set.range fun j : ℕ ↦ {i : ℕ | j ≤ i}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Vertex set of `tailHypergraph`. -/
@[simp]
theorem tailHypergraph_vertexSet : V(tailHypergraph) = Set.univ := rfl

/-- Edge set of `tailHypergraph`. -/
@[simp]
theorem tailHypergraph_edgeSet :
    E(tailHypergraph) = Set.range fun j : ℕ ↦ {i : ℕ | j ≤ i} := rfl

/-- A hypergraph isomorphism induces a game isomorphism between the associated vertex-edge
games. -/
def hypergraphIsoToGameIso {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) : Game.Iso (hypergraphGame H₁) (hypergraphGame H₂) where
  fstEquiv := φ.toEquiv
  sndEquiv := φ.edgeEquiv
  map_payoff := fun v e ↦ by
    simp only [hypergraphGame_payoff, Hypergraph.Iso.edgeEquiv_apply]
    by_cases hv : v.1 ∈ e.1
    · rw [Set.indicator_of_mem (φ.apply_mem_mapSet_iff.mpr hv), Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem (fun h ↦ hv (φ.apply_mem_mapSet_iff.mp h)),
        Set.indicator_of_notMem hv]

private lemma hasWeakDuality_of_isEmpty_edgeSet {V : Type*} (H : Hypergraph V) [IsEmpty E(H)] :
    HasWeakDuality H := by
  rw [hasWeakDuality_def]
  have hnu : fractionalMatchingNumber H = 0 := by
    rw [fractionalMatchingNumber_def]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun f _ ↦ ?_
    rw [fracMatchingSize_def]
    simp
  have htau : fractionalCoverNumber H = 0 := by
    rw [fractionalCoverNumber_def]
    refine le_antisymm ?_ bot_le
    refine iInf₂_le_of_le (fun _ : V(H) ↦ 0) (fun e ↦ IsEmpty.elim inferInstance e) ?_
    rw [fracCoverSize_def]
    simp
  rw [hnu, htau]

private lemma hasWeakDuality_of_isEmpty_vertexSet {V : Type*} (H : Hypergraph V)
    [IsEmpty V(H)] [Nonempty E(H)] :
    HasWeakDuality H := by
  rw [hasWeakDuality_def]
  have hnu : fractionalMatchingNumber H = ⊤ := by
    rw [fractionalMatchingNumber_def]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    let e₀ : E(H) := Classical.arbitrary E(H)
    classical
    let f : E(H) → ℝ≥0 := fun e ↦ if e = e₀ then r else 0
    have hf : IsFractionalMatching H f := fun v ↦ IsEmpty.elim inferInstance v
    refine le_iSup₂_of_le f hf ?_
    rw [fracMatchingSize_def, tsum_eq_single e₀]
    · simp [f]
    · intro e he
      simp [f, he]
  have htau : fractionalCoverNumber H = ⊤ := by
    rw [fractionalCoverNumber_def]
    refine eq_top_iff.mpr (le_iInf₂ fun g hg ↦ ?_)
    exfalso
    have h1 := hg (Classical.arbitrary E(H))
    simp at h1
  rw [hnu, htau]

private lemma one_le_fractionalCoverNumber {V : Type*} (H : Hypergraph V) [Nonempty E(H)] :
    1 ≤ fractionalCoverNumber H := by
  rw [fractionalCoverNumber_def]
  refine le_iInf₂ fun g hg ↦ ?_
  let e₀ : E(H) := Classical.arbitrary E(H)
  calc (1 : ℝ≥0∞)
      ≤ ∑' v : V(H), e₀.1.indicator (fun _ ↦ (g v : ℝ≥0∞)) v.1 := hg e₀
    _ ≤ ∑' v : V(H), (g v : ℝ≥0∞) :=
        tsum_le_tsum fun v ↦
          e₀.1.indicator_le_self (fun _ ↦ (g v : ℝ≥0∞)) v.1
    _ = fracCoverSize H g := rfl

private lemma mixedPayoff_hypergraphGame_pure_right {V : Type*} (H : Hypergraph V)
    (p : PMF V(H)) (e : E(H)) :
    (hypergraphGame H).mixedPayoff p (pure e) =
      ∑' v : V(H), e.1.indicator (fun _ ↦ (p v).toReal) v.1 := by
  rw [(hypergraphGame H).mixedPayoff_pure_right]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v.1 ∈ e.1 <;> simp [hv]

private lemma mixedPayoff_hypergraphGame_pure_left {V : Type*} (H : Hypergraph V)
    (v : V(H)) (q : PMF E(H)) :
    (hypergraphGame H).mixedPayoff (pure v) q =
      ∑' e : E(H), e.1.indicator (fun _ ↦ (q e).toReal) v.1 := by
  rw [(hypergraphGame H).mixedPayoff_pure_left]
  refine tsum_congr fun e ↦ ?_
  by_cases hv : v.1 ∈ e.1 <;> simp [hv]

private lemma tsum_ennreal_div_pmf {α : Type*} (p : PMF α) {c : ℝ} (hc : 0 < c) :
    (∑' a : α, ENNReal.ofReal ((p a).toReal / c)) = ENNReal.ofReal (1 / c) := by
  have hsum : Summable fun a : α ↦ (p a).toReal / c := (pmf_summable_toReal_hyp p).div_const c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ div_nonneg ENNReal.toReal_nonneg hc.le) hsum,
    tsum_div_const, pmf_tsum_toReal_hyp]

private lemma tsum_ennreal_mul_pmf {α : Type*} (p : PMF α) {c : ℝ} (hc : 0 ≤ c) :
    (∑' a : α, ENNReal.ofReal ((p a).toReal * c)) = ENNReal.ofReal c := by
  have hsum : Summable fun a : α ↦ (p a).toReal * c := (pmf_summable_toReal_hyp p).mul_right c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg ENNReal.toReal_nonneg hc) hsum,
    tsum_mul_right, pmf_tsum_toReal_hyp, one_mul]

/-- For every hypergraph $H$ with nonempty vertex and edge sets, the lower value of its
vertex-edge game equals the reciprocal fractional cover number:
$\underline{v}(G(H)) = \tau^*(H)^{-1}$ in $[0, \infty]$. -/
theorem hypergraphGame_lowerValue_eq_inv_cover {V : Type*} (H : Hypergraph V)
    [Nonempty V(H)] [Nonempty E(H)] :
    ENNReal.ofReal (hypergraphGame H).lowerValue = (fractionalCoverNumber H)⁻¹ := by
  let G := hypergraphGame H
  refine le_antisymm ?_ ?_
  · have hlow_real : G.lowerValue ≤ ((fractionalCoverNumber H)⁻¹).toReal := by
      rw [G.lowerValue_def]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      set α : ℝ := sInf (Set.range fun q : PMF E(H) ↦ G.mixedPayoff p q)
      have hα_nonneg : 0 ≤ α := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨q, rfl⟩
        exact G.mixedPayoff_nonneg p q
      rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
      · rw [← hα0]
        exact ENNReal.toReal_nonneg
      · let g : V(H) → ℝ≥0 := fun v ↦
          ⟨(p v).toReal / α, div_nonneg ENNReal.toReal_nonneg hα_pos.le⟩
        have hg_coe : ∀ v : V(H), (g v : ℝ≥0∞) = ENNReal.ofReal ((p v).toReal / α) := fun v ↦
          (ENNReal.ofReal_eq_coe_nnreal _).symm
        have hg : IsFractionalCover H g := by
          intro e
          have hα_le : α ≤ G.mixedPayoff p (pure e) :=
            csInf_le (bddBelow_range_mixedPayoff_right_hyp G p) ⟨pure e, rfl⟩
          rw [mixedPayoff_hypergraphGame_pure_right] at hα_le
          have hdiv1 : 1 ≤ ∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ)) v.1 := by
            have h1 : 1 ≤ (∑' v : V(H), e.1.indicator (fun _ ↦ (p v).toReal) v.1) / α :=
              (one_le_div hα_pos).mpr hα_le
            refine h1.trans_eq ?_
            rw [← tsum_div_const]
            refine tsum_congr fun v ↦ ?_
            by_cases hv : v.1 ∈ e.1
            · simp only [Set.indicator_of_mem hv]; rfl
            · simp [hv]
          have hfin_g : (∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ≥0∞)) v.1) ≠ ⊤ := by
            have hle : (∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ≥0∞)) v.1) ≤
                ENNReal.ofReal (1 / α) := by
              calc (∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ≥0∞)) v.1)
                  ≤ ∑' v : V(H), (g v : ℝ≥0∞) :=
                    tsum_le_tsum fun v ↦
                      e.1.indicator_le_self (fun _ ↦ (g v : ℝ≥0∞)) v.1
                _ = ∑' v : V(H), ENNReal.ofReal ((p v).toReal / α) :=
                    tsum_congr hg_coe
                _ = ENNReal.ofReal (1 / α) := tsum_ennreal_div_pmf p hα_pos
            exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
          rw [← ENNReal.ofReal_one]
          refine (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin_g).mp ?_
          rw [ENNReal.toReal_ofReal zero_le_one, ENNReal.tsum_toReal_eq (fun v ↦
            ((e.1.indicator_le_self (fun _ ↦ (g v : ℝ≥0∞)) v.1).trans_lt
              ENNReal.coe_lt_top).ne)]
          refine hdiv1.trans_eq (tsum_congr fun v ↦ ?_)
          by_cases hv : v.1 ∈ e.1 <;> simp [hv]
        have htau_le : fractionalCoverNumber H ≤ fracCoverSize H g :=
          iInf₂_le g hg
        have hsize_eq : fracCoverSize H g = (ENNReal.ofReal α)⁻¹ := by
          rw [fracCoverSize_def]
          calc (∑' v : V(H), (g v : ℝ≥0∞))
              = ∑' v : V(H), ENNReal.ofReal ((p v).toReal / α) := tsum_congr hg_coe
            _ = ENNReal.ofReal (1 / α) := tsum_ennreal_div_pmf p hα_pos
            _ = (ENNReal.ofReal α)⁻¹ := by rw [← ENNReal.ofReal_inv_of_pos hα_pos, one_div]
        have hinv_le : ENNReal.ofReal α ≤ (fractionalCoverNumber H)⁻¹ := by
          rw [ENNReal.le_inv_iff_le_inv, ← hsize_eq]
          exact htau_le
        have hinv_ne_top : (fractionalCoverNumber H)⁻¹ ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top
            (ENNReal.inv_le_one.mpr (one_le_fractionalCoverNumber H))
        have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hinv_ne_top).mpr hinv_le
        rwa [ENNReal.toReal_ofReal hα_nonneg] at htr
    have hinv_ne_top : (fractionalCoverNumber H)⁻¹ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (ENNReal.inv_le_one.mpr (one_le_fractionalCoverNumber H))
    rw [← ENNReal.ofReal_toReal hinv_ne_top]
    exact ENNReal.ofReal_le_ofReal hlow_real
  · rw [ENNReal.inv_le_iff_inv_le, fractionalCoverNumber_def]
    refine le_iInf₂ fun g hg ↦ ?_
    by_cases htop : fracCoverSize H g = ⊤
    · rw [htop]
      exact le_top
    · have h1_le : 1 ≤ fracCoverSize H g := by
        let e₀ : E(H) := Classical.arbitrary E(H)
        exact (hg e₀).trans
          (tsum_le_tsum fun v ↦
            e₀.1.indicator_le_self (fun _ ↦ (g v : ℝ≥0∞)) v.1)
      have hpos : 0 < fracCoverSize H g := zero_lt_one.trans_le h1_le
      let S_g : ℝ := (fracCoverSize H g).toReal
      have hS_pos : 0 < S_g := ENNReal.toReal_pos hpos.ne' htop
      let p : PMF V(H) :=
        ⟨fun v : V(H) ↦ (g v : ℝ≥0∞) * (fracCoverSize H g)⁻¹,
          CompleteLattice.summable.hasSum_iff.mpr (by
            rw [ENNReal.tsum_mul_right]
            exact ENNReal.mul_inv_cancel hpos.ne' htop)⟩
      have hp_toReal : ∀ v : V(H), (p v).toReal = (g v : ℝ) / S_g := by
        intro v
        change ((g v : ℝ≥0∞) * (fracCoverSize H g)⁻¹).toReal = (g v : ℝ) / S_g
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv, div_eq_mul_inv]
      have hpay_ge : ∀ e : E(H), 1 / S_g ≤ G.mixedPayoff p (pure e) := by
        intro e
        rw [mixedPayoff_hypergraphGame_pure_right]
        have hcover_e : (1 : ℝ) ≤ ∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ)) v.1 := by
          have he := hg e
          have hne_top : (∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ≥0∞)) v.1) ≠ ⊤ :=
            ne_top_of_le_ne_top htop
              (tsum_le_tsum fun v ↦
                e.1.indicator_le_self (fun _ ↦ (g v : ℝ≥0∞)) v.1)
          have htr := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hne_top).mpr he
          rw [ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun v ↦
            ((e.1.indicator_le_self (fun _ ↦ (g v : ℝ≥0∞)) v.1).trans_lt
              ENNReal.coe_lt_top).ne)] at htr
          refine htr.trans_eq (tsum_congr fun v ↦ ?_)
          by_cases hv : v.1 ∈ e.1 <;> simp [hv]
        calc 1 / S_g
            ≤ (∑' v : V(H), e.1.indicator (fun _ ↦ (g v : ℝ)) v.1) / S_g :=
              div_le_div_of_nonneg_right hcover_e hS_pos.le
          _ = ∑' v : V(H), (e.1.indicator (fun _ ↦ (g v : ℝ)) v.1) / S_g :=
              tsum_div_const.symm
          _ = ∑' v : V(H), e.1.indicator (fun _ ↦ (p v).toReal) v.1 := by
              refine tsum_congr fun v ↦ ?_
              by_cases hv : v.1 ∈ e.1 <;> simp [hv, hp_toReal v]
      have hlow_ge : 1 / S_g ≤ G.lowerValue := by
        rw [G.lowerValue_def]
        refine le_trans ?_ (le_csSup (bddAbove_range_inf_hyp G) ⟨p, rfl⟩)
        dsimp only
        rw [G.sInf_mixedPayoff_eq_pure p]
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨e, rfl⟩
        exact hpay_ge e
      have hof : (fracCoverSize H g)⁻¹ ≤ ENNReal.ofReal G.lowerValue := by
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_inv_of_pos hS_pos, ← one_div]
        exact ENNReal.ofReal_le_ofReal hlow_ge
      exact ENNReal.inv_le_iff_inv_le.mp hof

private lemma upperValue_hypergraphGame_le_inv_size {V : Type*} (H : Hypergraph V)
    [Nonempty V(H)] (f : E(H) → ℝ≥0) (hf : IsFractionalMatching H f)
    (hpos : 0 < fracMatchingSize H f) (htop : fracMatchingSize H f ≠ ⊤) :
    (hypergraphGame H).upperValue ≤ 1 / (fracMatchingSize H f).toReal := by
  let G := hypergraphGame H
  let S_f : ℝ := (fracMatchingSize H f).toReal
  have hS_pos : 0 < S_f := ENNReal.toReal_pos hpos.ne' htop
  let q : PMF E(H) :=
    ⟨fun e : E(H) ↦ (f e : ℝ≥0∞) * (fracMatchingSize H f)⁻¹,
      CompleteLattice.summable.hasSum_iff.mpr (by
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_inv_cancel hpos.ne' htop)⟩
  have hq_toReal : ∀ e : E(H), (q e).toReal = (f e : ℝ) / S_f := by
    intro e
    change ((f e : ℝ≥0∞) * (fracMatchingSize H f)⁻¹).toReal = (f e : ℝ) / S_f
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv, div_eq_mul_inv]
  have hpay_le : ∀ v : V(H), G.mixedPayoff (pure v) q ≤ 1 / S_f := by
    intro v
    rw [mixedPayoff_hypergraphGame_pure_left]
    have hmatch_v : (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ)) v.1) ≤ 1 := by
      have hv := hf v
      have hne_top : (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1) ≠ ⊤ :=
        ne_top_of_le_ne_top htop
          (tsum_le_tsum fun e ↦
            e.1.indicator_le_self (fun _ ↦ (f e : ℝ≥0∞)) v.1)
      have htr := (ENNReal.toReal_le_toReal hne_top ENNReal.one_ne_top).mpr hv
      rw [ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun e ↦
        ((e.1.indicator_le_self (fun _ ↦ (f e : ℝ≥0∞)) v.1).trans_lt
          ENNReal.coe_lt_top).ne)] at htr
      refine (tsum_congr fun e ↦ ?_).trans_le htr
      by_cases hv' : v.1 ∈ e.1 <;> simp [hv']
    calc ∑' e : E(H), e.1.indicator (fun _ ↦ (q e).toReal) v.1
        = ∑' e : E(H), (e.1.indicator (fun _ ↦ (f e : ℝ)) v.1) / S_f := by
          refine tsum_congr fun e ↦ ?_
          by_cases hv' : v.1 ∈ e.1 <;> simp [hv', hq_toReal e]
      _ = (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ)) v.1) / S_f := tsum_div_const
      _ ≤ 1 / S_f := div_le_div_of_nonneg_right hmatch_v hS_pos.le
  rw [G.upperValue_def]
  refine (csInf_le (bddBelow_range_sup_hyp G) ⟨q, rfl⟩).trans ?_
  dsimp only
  rw [G.sSup_mixedPayoff_eq_pure q]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨v, rfl⟩
  exact hpay_le v

/-- For every hypergraph $H$ with nonempty vertex and edge sets, the upper value of its
vertex-edge game equals the reciprocal fractional matching number:
$\overline{v}(G(H)) = \nu^*(H)^{-1}$ in $[0, \infty]$. -/
theorem hypergraphGame_upperValue_eq_inv_matching {V : Type*} (H : Hypergraph V)
    [Nonempty V(H)] [Nonempty E(H)] :
    ENNReal.ofReal (hypergraphGame H).upperValue = (fractionalMatchingNumber H)⁻¹ := by
  let G := hypergraphGame H
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_inv_iff_le_inv, fractionalMatchingNumber_def]
    refine iSup₂_le fun f hf ↦ ?_
    rcases eq_or_lt_of_le (zero_le (a := fracMatchingSize H f)) with h0 | hpos
    · rw [← h0]
      exact zero_le
    · by_cases htop : fracMatchingSize H f = ⊤
      · have hu0 : G.upperValue = 0 := by
          refine le_antisymm ?_ G.upperValue_nonneg
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          rw [zero_add]
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          have hlt_sup : ((N + 1 : ℕ) : ℝ≥0∞) < fracMatchingSize H f := by
            rw [htop]
            exact ENNReal.natCast_lt_top (N + 1)
          rw [fracMatchingSize_def, tsum_eq_iSup_sum] at hlt_sup
          obtain ⟨F, hF⟩ := lt_iSup_iff.mp hlt_sup
          classical
          let fF : E(H) → ℝ≥0 := fun e ↦ if e ∈ F then f e else 0
          have hfF : IsFractionalMatching H fF := by
            intro v
            refine le_trans ?_ (hf v)
            refine tsum_le_tsum fun e ↦ ?_
            by_cases hv : v.1 ∈ e.1 <;> by_cases heF : e ∈ F <;> simp [fF, hv, heF]
          have hF_size : fracMatchingSize H fF = ∑ e ∈ F, (f e : ℝ≥0∞) := by
            rw [fracMatchingSize_def, tsum_eq_sum (s := F)]
            · refine Finset.sum_congr rfl fun e he ↦ ?_
              simp [fF, he]
            · intro e he
              simp [fF, he]
          have hF_pos : 0 < fracMatchingSize H fF := by
            rw [hF_size]
            exact lt_of_le_of_lt (zero_le) hF
          have hF_ne_top : fracMatchingSize H fF ≠ ⊤ := by
            rw [hF_size]
            exact ENNReal.sum_ne_top.mpr fun e _ ↦ ENNReal.coe_ne_top
          have hup_le := upperValue_hypergraphGame_le_inv_size H fF hfF hF_pos hF_ne_top
          have htr_gt : (N : ℝ) + 1 < (fracMatchingSize H fF).toReal := by
            have htr := (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top (N + 1)) hF_ne_top).mpr
              (hF_size ▸ hF)
            rw [ENNReal.toReal_natCast, Nat.cast_add_one] at htr
            exact htr
          have hF_real_pos : 0 < (fracMatchingSize H fF).toReal := by linarith
          have hinv_le : 1 / (fracMatchingSize H fF).toReal ≤ ε := by
            rw [one_div_le hF_real_pos hε]
            linarith
          exact hup_le.trans hinv_le
        rw [hu0, ENNReal.ofReal_zero, ENNReal.inv_zero]
        exact le_top
      · have hup_le := upperValue_hypergraphGame_le_inv_size H f hf hpos htop
        have hS_pos : 0 < (fracMatchingSize H f).toReal := ENNReal.toReal_pos hpos.ne' htop
        have hof : ENNReal.ofReal G.upperValue ≤ (fracMatchingSize H f)⁻¹ := by
          rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_inv_of_pos hS_pos, ← one_div]
          exact ENNReal.ofReal_le_ofReal hup_le
        exact ENNReal.le_inv_iff_le_inv.mp hof
  · rcases eq_or_lt_of_le G.upperValue_nonneg with hu0 | hu_pos
    · rw [ENNReal.inv_le_iff_inv_le, ← hu0, ENNReal.ofReal_zero, ENNReal.inv_zero, top_le_iff,
        fractionalMatchingNumber_def]
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      let n : ℕ := Nat.ceil (r : ℝ)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : G.upperValue < 1 / ((n : ℝ) + 1) := by
        rw [← hu0]
        positivity
      rw [G.upperValue_def] at hlt
      obtain ⟨_, ⟨q, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
      dsimp only at hq_lt
      let f : E(H) → ℝ≥0 := fun e ↦
        ⟨(q e).toReal * ((n : ℝ) + 1), mul_nonneg ENNReal.toReal_nonneg hn_pos.le⟩
      have hf_coe : ∀ e : E(H), (f e : ℝ≥0∞) = ENNReal.ofReal ((q e).toReal * ((n : ℝ) + 1)) :=
        fun e ↦ (ENNReal.ofReal_eq_coe_nnreal _).symm
      have hf : IsFractionalMatching H f := by
        intro v
        have hpay_le : G.mixedPayoff (pure v) q ≤ 1 / ((n : ℝ) + 1) := by
          refine le_trans ?_ hq_lt.le
          exact le_csSup (bddAbove_range_mixedPayoff_left_hyp G q) ⟨pure v, rfl⟩
        rw [mixedPayoff_hypergraphGame_pure_left] at hpay_le
        have hfin_f : (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1) ≠ ⊤ := by
          have hle : (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1) ≤
              ENNReal.ofReal ((n : ℝ) + 1) := by
            calc (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1)
                ≤ ∑' e : E(H), (f e : ℝ≥0∞) :=
                  tsum_le_tsum fun e ↦
                    e.1.indicator_le_self (fun _ ↦ (f e : ℝ≥0∞)) v.1
              _ = ∑' e : E(H), ENNReal.ofReal ((q e).toReal * ((n : ℝ) + 1)) :=
                  tsum_congr hf_coe
              _ = ENNReal.ofReal ((n : ℝ) + 1) := tsum_ennreal_mul_pmf q hn_pos.le
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        rw [← ENNReal.ofReal_one]
        refine (ENNReal.toReal_le_toReal hfin_f ENNReal.ofReal_ne_top).mp ?_
        rw [ENNReal.toReal_ofReal zero_le_one, ENNReal.tsum_toReal_eq (fun e ↦
          ((e.1.indicator_le_self (fun _ ↦ (f e : ℝ≥0∞)) v.1).trans_lt
            ENNReal.coe_lt_top).ne)]
        calc ∑' e : E(H), (e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1).toReal
            = ∑' e : E(H), (e.1.indicator (fun _ ↦ (q e).toReal) v.1) * ((n : ℝ) + 1) := by
              refine tsum_congr fun e ↦ ?_
              by_cases hv : v.1 ∈ e.1
              · simp only [Set.indicator_of_mem hv, hf_coe]
                exact ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hn_pos.le)
              · simp [hv]
          _ = (∑' e : E(H), e.1.indicator (fun _ ↦ (q e).toReal) v.1) * ((n : ℝ) + 1) :=
              tsum_mul_right
          _ ≤ (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hpay_le hn_pos.le
          _ = 1 := one_div_mul_cancel hn_pos.ne'
      have hsize : fracMatchingSize H f = ENNReal.ofReal ((n : ℝ) + 1) := by
        rw [fracMatchingSize_def]
        calc (∑' e : E(H), (f e : ℝ≥0∞))
            = ∑' e : E(H), ENNReal.ofReal ((q e).toReal * ((n : ℝ) + 1)) := tsum_congr hf_coe
          _ = ENNReal.ofReal ((n : ℝ) + 1) := tsum_ennreal_mul_pmf q hn_pos.le
      have hr_le : (r : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hceil := Nat.le_ceil (r : ℝ)
        linarith
      exact hr_le.trans (hsize ▸ le_iSup₂_of_le f hf le_rfl)
    · have hne_top : (fractionalMatchingNumber H)⁻¹ ≠ ⊤ := by
        have hge1 : 1 ≤ fractionalMatchingNumber H := by
          classical
          let e₀ : E(H) := Classical.arbitrary E(H)
          let f₀ : E(H) → ℝ≥0 := fun e ↦ if e = e₀ then 1 else 0
          have hf₀ : IsFractionalMatching H f₀ := by
            intro v
            rw [tsum_eq_single e₀]
            · by_cases hv : v.1 ∈ e₀.1 <;> simp [f₀, hv]
            · intro e he
              simp [f₀, he]
          rw [fractionalMatchingNumber_def]
          refine le_trans ?_ (le_iSup₂_of_le f₀ hf₀ le_rfl)
          rw [fracMatchingSize_def, tsum_eq_single e₀]
          · simp [f₀]
          · intro e he
            simp [f₀, he]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hge1)
      rw [← ENNReal.ofReal_toReal hne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let β : ℝ := G.upperValue + ε
      have hβ_pos : 0 < β := by linarith
      have hlt : G.upperValue < β := by linarith
      rw [G.upperValue_def] at hlt
      obtain ⟨_, ⟨q, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
      dsimp only at hq_lt
      let f : E(H) → ℝ≥0 := fun e ↦
        ⟨(q e).toReal / β, div_nonneg ENNReal.toReal_nonneg hβ_pos.le⟩
      have hf_coe : ∀ e : E(H), (f e : ℝ≥0∞) = ENNReal.ofReal ((q e).toReal / β) := fun e ↦
        (ENNReal.ofReal_eq_coe_nnreal _).symm
      have hf : IsFractionalMatching H f := by
        intro v
        have hpay_le : G.mixedPayoff (pure v) q ≤ β := by
          refine le_trans ?_ hq_lt.le
          exact le_csSup (bddAbove_range_mixedPayoff_left_hyp G q) ⟨pure v, rfl⟩
        rw [mixedPayoff_hypergraphGame_pure_left] at hpay_le
        have hfin_f : (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1) ≠ ⊤ := by
          have hle : (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1) ≤
              ENNReal.ofReal (1 / β) := by
            calc (∑' e : E(H), e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1)
                ≤ ∑' e : E(H), (f e : ℝ≥0∞) :=
                  tsum_le_tsum fun e ↦
                    e.1.indicator_le_self (fun _ ↦ (f e : ℝ≥0∞)) v.1
              _ = ∑' e : E(H), ENNReal.ofReal ((q e).toReal / β) :=
                  tsum_congr hf_coe
              _ = ENNReal.ofReal (1 / β) := tsum_ennreal_div_pmf q hβ_pos
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        rw [← ENNReal.ofReal_one]
        refine (ENNReal.toReal_le_toReal hfin_f ENNReal.ofReal_ne_top).mp ?_
        rw [ENNReal.toReal_ofReal zero_le_one, ENNReal.tsum_toReal_eq (fun e ↦
          ((e.1.indicator_le_self (fun _ ↦ (f e : ℝ≥0∞)) v.1).trans_lt
            ENNReal.coe_lt_top).ne)]
        calc ∑' e : E(H), (e.1.indicator (fun _ ↦ (f e : ℝ≥0∞)) v.1).toReal
            = ∑' e : E(H), (e.1.indicator (fun _ ↦ (q e).toReal) v.1) / β := by
              refine tsum_congr fun e ↦ ?_
              by_cases hv : v.1 ∈ e.1
              · simp only [Set.indicator_of_mem hv, hf_coe]
                exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hβ_pos.le)
              · simp [hv]
          _ = (∑' e : E(H), e.1.indicator (fun _ ↦ (q e).toReal) v.1) / β := tsum_div_const
          _ ≤ β / β := div_le_div_of_nonneg_right hpay_le hβ_pos.le
          _ = 1 := div_self hβ_pos.ne'
      have hsize : fracMatchingSize H f = (ENNReal.ofReal β)⁻¹ := by
        rw [fracMatchingSize_def]
        calc (∑' e : E(H), (f e : ℝ≥0∞))
            = ∑' e : E(H), ENNReal.ofReal ((q e).toReal / β) := tsum_congr hf_coe
          _ = ENNReal.ofReal (1 / β) := tsum_ennreal_div_pmf q hβ_pos
          _ = (ENNReal.ofReal β)⁻¹ := by rw [← ENNReal.ofReal_inv_of_pos hβ_pos, one_div]
      have hnu_ge : (ENNReal.ofReal β)⁻¹ ≤ fractionalMatchingNumber H := by
        rw [← hsize, fractionalMatchingNumber_def]
        exact le_iSup₂_of_le f hf le_rfl
      have hinv_le' : (fractionalMatchingNumber H)⁻¹ ≤ ENNReal.ofReal β :=
        ENNReal.inv_le_iff_inv_le.mp hnu_ge
      have htr := (ENNReal.toReal_le_toReal hne_top ENNReal.ofReal_ne_top).mpr hinv_le'
      rwa [ENNReal.toReal_ofReal hβ_pos.le] at htr

/-- Weak duality of a hypergraph $H$ with nonempty vertex and edge sets is equivalent to the
minimax property of its associated vertex-edge game $G(H)$. -/
theorem hasWeakDuality_iff_hypergraphGame_hasMinimaxProperty {V : Type*} (H : Hypergraph V)
    [Nonempty V(H)] [Nonempty E(H)] :
    HasWeakDuality H ↔ (hypergraphGame H).HasMinimaxProperty := by
  rw [hasWeakDuality_def, (hypergraphGame H).hasMinimaxProperty_def]
  constructor
  · intro hwd
    have hinv : (fractionalCoverNumber H)⁻¹ = (fractionalMatchingNumber H)⁻¹ := by rw [hwd]
    rw [← hypergraphGame_lowerValue_eq_inv_cover H,
      ← hypergraphGame_upperValue_eq_inv_matching H] at hinv
    exact (ENNReal.ofReal_eq_ofReal_iff (hypergraphGame H).lowerValue_nonneg
      (hypergraphGame H).upperValue_nonneg).mp hinv
  · intro hmin
    have hof : ENNReal.ofReal (hypergraphGame H).lowerValue =
        ENNReal.ofReal (hypergraphGame H).upperValue := by rw [hmin]
    rw [hypergraphGame_lowerValue_eq_inv_cover H,
      hypergraphGame_upperValue_eq_inv_matching H] at hof
    exact (inv_inj.mp hof).symm

/-- Let $H = (V, \mathcal{E})$ be a hypergraph. Every partial sub-hypergraph $H'$ of $H$
satisfies the weak duality property $\nu^*(H') = \tau^*(H')$ if and only if $H$ has no
partial sub-hypergraph $H'$ isomorphic to the tail hypergraph. -/
theorem forall_partialSub_hasWeakDuality_iff {V : Type*} (H : Hypergraph V) :
    (∀ H' : Hypergraph V, IsPartialSubhypergraph H H' → HasWeakDuality H') ↔
      ¬ ∃ H' : Hypergraph V, IsPartialSubhypergraph H H' ∧
        Nonempty (H'.Iso tailHypergraph) := by
  classical
  constructor
  · rintro hall ⟨H', hsub, ⟨φ⟩⟩
    have hwd : HasWeakDuality H' := hall H' hsub
    have hV' : Nonempty V(H') := ⟨φ.toEquiv.symm ⟨0, trivial⟩⟩
    have hE' : Nonempty E(H') := ⟨φ.edgeEquiv.symm ⟨{i : ℕ | 0 ≤ i}, ⟨0, rfl⟩⟩⟩
    have : Nonempty V(tailHypergraph) := ⟨⟨0, trivial⟩⟩
    have : Nonempty E(tailHypergraph) := ⟨⟨{i : ℕ | 0 ≤ i}, ⟨0, rfl⟩⟩⟩
    have hmin' : (hypergraphGame H').HasMinimaxProperty :=
      (hasWeakDuality_iff_hypergraphGame_hasMinimaxProperty H').mp hwd
    have hmin_tail : (hypergraphGame tailHypergraph).HasMinimaxProperty :=
      (hypergraphIsoToGameIso φ).hasMinimaxProperty_iff.mpr hmin'
    have htail_iso : Game.Iso (hypergraphGame tailHypergraph) largerNumberGame :=
      { fstEquiv := Equiv.Set.univ ℕ
        sndEquiv :=
          { toFun := fun e ↦ Classical.choose e.2
            invFun := fun j ↦ ⟨{i : ℕ | j ≤ i}, ⟨j, rfl⟩⟩
            left_inv := fun e ↦ by
              apply Subtype.ext
              exact Classical.choose_spec e.2
            right_inv := fun j ↦ by
              have hspec :=
                Classical.choose_spec (⟨j, rfl⟩ : {i : ℕ | j ≤ i} ∈ E(tailHypergraph))
              dsimp only at hspec
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hmem :
                    Classical.choose (⟨j, rfl⟩ : {i : ℕ | j ≤ i} ∈ E(tailHypergraph)) ∈
                    {i : ℕ |
                      Classical.choose (⟨j, rfl⟩ : {i : ℕ | j ≤ i} ∈ E(tailHypergraph)) ≤ i} := by
                  simp
                rw [hspec] at hmem
                exact not_le.mpr hlt hmem
              · have hmem : j ∈ {i : ℕ | j ≤ i} := by simp
                rw [← hspec] at hmem
                exact not_le.mpr hgt hmem }
        map_payoff := fun v e ↦ by
          have hspec := Classical.choose_spec e.2
          dsimp only at hspec
          dsimp only [hypergraphGame_payoff, largerNumberGame_payoff]
          by_cases hle : Classical.choose e.2 ≤ v.1
          · have hv : v.1 ∈ e.1 := by rw [← hspec]; exact hle
            rw [Set.indicator_of_mem hv, ite_eq_left_iff]
            exact fun h ↦ False.elim (h hle)
          · have hv : v.1 ∉ e.1 := by rw [← hspec]; exact hle
            rw [Set.indicator_of_notMem hv, ite_eq_right_iff]
            exact fun h ↦ False.elim (hle h) }
    exact not_largerNumberGame_hasMinimaxProperty (htail_iso.hasMinimaxProperty_iff.mpr hmin_tail)
  · intro hno H' hsub
    by_cases hV' : Nonempty V(H')
    · by_cases hE' : Nonempty E(H')
      · rw [hasWeakDuality_iff_hypergraphGame_hasMinimaxProperty H']
        refine hasMinimaxProperty_of_isLNGFree (hypergraphGame H') ?_
        rw [Game.isLNGFree_iff_not_exists_seq]
        rintro ⟨vSeq, eSeq, hseq⟩
        rcases hsub with ⟨V', E₀, hV'sub, hE₀sub, rfl⟩
        have hv_inj : Function.Injective vSeq := by
          intro i₁ i₂ heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hseq i₁ i₂
            have h2 := hseq i₂ i₂
            rw [heq, h2] at h1
            simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h1
            exact absurd h1 (by decide)
          · have h1 := hseq i₂ i₁
            have h2 := hseq i₁ i₁
            rw [← heq, h2] at h1
            simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h1
            exact absurd h1 (by decide)
        have hmem_iff : ∀ i j : ℕ, (vSeq i).1 ∈ (eSeq j).1 ↔ j ≤ i := by
          intro i j
          have h := hseq i j
          simp only [hypergraphGame_payoff] at h
          by_cases hji : j ≤ i
          · refine iff_of_true ?_ hji
            simp only [hji, ↓reduceIte] at h
            by_contra hnot
            rw [Set.indicator_of_notMem hnot] at h
            exact absurd h (by decide)
          · refine iff_of_false ?_ hji
            simp only [hji, ↓reduceIte] at h
            intro hyes
            rw [Set.indicator_of_mem hyes] at h
            exact absurd h (by decide)
        have hE_ex : ∀ j : ℕ, ∃ E ∈ E₀, E ∩ V' = (eSeq j).1 := by
          intro j
          simpa [partialSubHypergraph_edgeSet] using (eSeq j).2
        choose E_j hE_j_mem hE_j_eq using hE_ex
        let V'' : Set V := Set.range fun i : ℕ ↦ (vSeq i).1
        have hV''_sub : V'' ⊆ V(H) := by
          rintro _ ⟨i, rfl⟩
          exact hV'sub (vSeq i).2
        let E₁ : Set (Set V) := Set.range E_j
        have hE₁_sub : E₁ ⊆ E(H) := by
          rintro _ ⟨j, rfl⟩
          exact hE₀sub (hE_j_mem j)
        let H'' : Hypergraph V := partialSubHypergraph V'' E₁
        have hE_inter : ∀ j : ℕ, E_j j ∩ V'' = {x : V | ∃ i : ℕ, j ≤ i ∧ x = (vSeq i).1} := by
          intro j
          ext x
          constructor
          · rintro ⟨hxE, i, rfl⟩
            have hx_inter : (vSeq i).1 ∈ E_j j ∩ V' := ⟨hxE, (vSeq i).2⟩
            rw [hE_j_eq j] at hx_inter
            exact ⟨i, (hmem_iff i j).mp hx_inter, rfl⟩
          · rintro ⟨i, hji, rfl⟩
            have hx_inter : (vSeq i).1 ∈ E_j j ∩ V' := by
              rw [hE_j_eq j]
              exact (hmem_iff i j).mpr hji
            exact ⟨hx_inter.1, i, rfl⟩
        let eV : V(H'') ≃ V(tailHypergraph) :=
          (Equiv.ofInjective (fun i : ℕ ↦ (vSeq i).1)
            (Subtype.val_injective.comp hv_inj)).symm.trans (Equiv.Set.univ ℕ).symm
        have heV_apply : ∀ i : ℕ, eV ⟨(vSeq i).1, ⟨i, rfl⟩⟩ = ⟨i, trivial⟩ := by
          intro i
          apply Subtype.ext
          change ((Equiv.ofInjective (fun k : ℕ ↦ (vSeq k).1)
            (Subtype.val_injective.comp hv_inj)).symm ⟨(vSeq i).1, ⟨i, rfl⟩⟩ : ℕ) = i
          exact (Equiv.ofInjective (fun k : ℕ ↦ (vSeq k).1)
            (Subtype.val_injective.comp hv_inj)).symm_apply_apply i
        have heV_symm : ∀ i : ℕ, eV.symm ⟨i, trivial⟩ = ⟨(vSeq i).1, ⟨i, rfl⟩⟩ := by
          intro i
          exact eV.symm_apply_eq.mpr (heV_apply i).symm
        have hmap : ∀ e ∈ E(H''), Hypergraph.mapSet eV e ∈ E(tailHypergraph) := by
          rintro _ ⟨_, ⟨j₀, rfl⟩, rfl⟩
          refine ⟨j₀, ?_⟩
          ext k
          simp only [Set.mem_ofPred_eq, Hypergraph.mem_mapSet_iff]
          constructor
          · intro hjk
            refine ⟨⟨(vSeq k).1, ⟨k, rfl⟩⟩, ?_, ?_⟩
            · rw [hE_inter j₀]
              exact ⟨k, hjk, rfl⟩
            · rw [heV_apply k]
          · rintro ⟨x, hx, hxk⟩
            have hx_rng : x.1 ∈ Set.range (fun i : ℕ ↦ (vSeq i).1) := x.2
            obtain ⟨i, hi_eq⟩ := hx_rng
            have hx_sub : x = ⟨(vSeq i).1, ⟨i, rfl⟩⟩ := Subtype.ext hi_eq.symm
            rw [hx_sub, heV_apply i] at hxk
            dsimp only at hxk
            subst hxk
            rw [hx_sub, hE_inter j₀] at hx
            rcases hx with ⟨i', hji', hi'_eq⟩
            have hii' : i' = i := hv_inj (Subtype.ext hi'_eq.symm)
            rwa [← hii']
        have hsymm : ∀ f ∈ E(tailHypergraph), Hypergraph.mapSet eV.symm f ∈ E(H'') := by
          rintro _ ⟨j₀, rfl⟩
          refine ⟨E_j j₀, ⟨j₀, rfl⟩, ?_⟩
          ext x
          change x ∈ E_j j₀ ∩ V'' ↔ x ∈ Hypergraph.mapSet eV.symm {i : ℕ | j₀ ≤ i}
          rw [hE_inter j₀, Hypergraph.mem_mapSet_iff]
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨i, hji, rfl⟩
            refine ⟨⟨i, trivial⟩, hji, ?_⟩
            rw [heV_symm i]
          · rintro ⟨y, hjy, hyx⟩
            have hy_eq : y = ⟨y.1, trivial⟩ := rfl
            rw [hy_eq, heV_symm y.1] at hyx
            exact ⟨y.1, hjy, hyx.symm⟩
        refine hno ⟨H'', ⟨V'', E₁, hV''_sub, hE₁_sub, rfl⟩,
          ⟨Hypergraph.Iso.ofBijectiveEdges eV hmap hsymm⟩⟩
      · have : IsEmpty E(H') := not_nonempty_iff.mp hE'
        exact hasWeakDuality_of_isEmpty_edgeSet H'
    · have : IsEmpty V(H') := not_nonempty_iff.mp hV'
      by_cases hE' : Nonempty E(H')
      · exact hasWeakDuality_of_isEmpty_vertexSet H'
      · have : IsEmpty E(H') := not_nonempty_iff.mp hE'
        exact hasWeakDuality_of_isEmpty_edgeSet H'

end WinLoseGame.Arxiv231019314
