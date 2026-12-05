module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2305_17014.SpectralGirthFour

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Eigenvalue Extremality, Tree-Walk Polynomials, and Even-Girth Spectral Bounds

Formalization of Remark 3.10, Definition 3.11, Proposition 3.12, Remark 3.13, and Theorem 3.14
from `main.tex` (`\label{four}`, lines 237–301), together with
the closed-walk moment decompositions at lengths $\ell \le g + 1$ used for odd-girth bounds.
No source discrepancies apply.
-/

public section

open scoped BigOperators Finset Polynomial
open SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 1. Converse Four-Eigenvalue Extremality for Connected Bipartite Girth-Four EGR Graphs -/

section FourEigenvalueExtremality

private lemma sq_eq_of_neg_closed {A : Finset ℝ} (hneg : ∀ x ∈ A, -x ∈ A)
    (hcard : A.card ≤ 2) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : x ^ 2 = y ^ 2 := by
  by_contra hne; wlog hx0 : x ≠ 0
  · exact this hneg hcard hy hx (Ne.symm hne) fun hy0 ↦ hne (by simp_all)
  have := Finset.card_le_card (show ({x, -x, y} : Finset ℝ) ⊆ A by
    simp [Finset.insert_subset_iff, hx, hy, hneg x hx])
  rw [Finset.card_insert_of_notMem (by
      simp [show x ≠ -x from fun h ↦ hx0 (by linarith), show x ≠ y from (hne <| · ▸ rfl)]),
    Finset.card_pair (show -x ≠ y from (hne <| by rw [← ·, neg_sq]))] at this; omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k lam : ℕ}

/-- If a connected bipartite $\mathrm{egr}(n, k, 4, \lambda)$ graph has $\le 4$ distinct real
eigenvalues, then $n = \frac{2 (k^3 - 2 k^2 + 2 k - 1 + \lambda)}{\lambda + k - 1}$. -/
theorem IsBipartiteEGR.order_eq_of_card_spectrum_le_four (h : IsBipartiteEGR G n k 4 lam)
    (hconn : G.Connected) (hspec : (Set.range G.adjEigenvalues).ncard ≤ 4) :
    (n : ℝ) = 2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1) := by
  have hn4 := h.2.girth_le_order; have hk2 := h.2.two_le_degree; have hlam1 := h.2.one_le_lam
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr h.2.nonempty_vertex⟩
  let iₙ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt i₀.2 Nat.one_pos⟩
  let S₂ : Finset (Fin (Fintype.card V)) := (Finset.univ.erase i₀).erase iₙ
  have hne : iₙ ≠ i₀ := Fin.ne_of_val_ne (by have := h.2.1; dsimp [iₙ, i₀]; omega)
  have hS₂_nat : S₂.card = n - 2 := by simp [S₂, Finset.card_erase_of_mem, hne, h.2.1]; omega
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
  have hmp := eigenvalueMultiplicity_regular_eq_one_of_connected h.2.2.1 hconn
  have hmn := (h.1.eigenvalueMultiplicity_neg (k : ℝ)).trans hmp
  have huniq : ∀ x j₀, G.eigenvalueMultiplicity x = 1 → G.adjEigenvalues j₀ = x →
      ∀ i, i ≠ j₀ → G.adjEigenvalues i ≠ x := fun x j₀ hm hj₀ i hij heq ↦ hij
    (Finset.card_le_one.mp (by rw [← G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues, hm])
      i (by simp [heq]) j₀ (by simp [hj₀]))
  let Img : Finset ℝ := Finset.univ.image G.adjEigenvalues
  have hA_card : (S₂.image G.adjEigenvalues).card ≤ 2 := by
    have hle := Finset.card_le_card (show S₂.image G.adjEigenvalues ⊆
        (Img.erase (k : ℝ)).erase (-(k : ℝ)) from fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨huniq _ iₙ hmn h.adjEigenvalues_last_eq i
        (Finset.mem_erase.mp hi).1, Finset.mem_erase.mpr ⟨huniq _ i₀ hmp
        h.2.adjEigenvalues_zero_eq i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩)
    have hnk : -(k : ℝ) ∈ Img.erase (k : ℝ) := Finset.mem_erase.mpr
      ⟨by exact_mod_cast (by omega : -(k : ℤ) ≠ k),
        Finset.mem_image.mpr ⟨iₙ, Finset.mem_univ _, h.adjEigenvalues_last_eq⟩⟩
    have hk : (k : ℝ) ∈ Img :=
      Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, h.2.adjEigenvalues_zero_eq⟩
    have hImg : Img.card ≤ 4 := by
      rwa [← Set.ncard_coe_finset, show (Img : Set ℝ) = Set.range G.adjEigenvalues by
        ext; simp [Img]]
    rw [Finset.card_erase_of_mem hnk, Finset.card_erase_of_mem hk] at hle; omega
  have hA_neg : ∀ x ∈ S₂.image G.adjEigenvalues, -x ∈ S₂.image G.adjEigenvalues := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨Fin.rev i, Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
      Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩⟩,
      (isBipartite_iff_spectrum_symm G).mp h.1 i⟩
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1 (Fin.ext (by
        have := congrArg Fin.val heq; have := i.isLt; dsimp [i₀, iₙ] at *; omega))
    · exact (Finset.mem_erase.mp hi).1 (Fin.ext (by
        have := congrArg Fin.val heq; have := i.isLt; dsimp [i₀, iₙ] at *; omega))
  obtain ⟨j₀, hj₀⟩ := id hS₂_ne
  have hcsq : ∀ j ∈ S₂, G.adjEigenvalues j ^ 2 = G.adjEigenvalues j₀ ^ 2 := fun j hj ↦
    sq_eq_of_neg_closed hA_neg hA_card
      (Finset.mem_image_of_mem _ hj) (Finset.mem_image_of_mem _ hj₀)
  have hcs := (sq_sum_eq_card_mul_sum_sq_iff hS₂_ne (fun j ↦ G.adjEigenvalues j ^ 2)).mpr
    fun i hi ↦ by rw [hcsq i hi, Finset.sum_congr rfl fun j hj ↦ hcsq j hj, Finset.sum_const,
      nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hS₂_ne.card_pos).ne']
  have hsq : ∑ j ∈ S₂, G.adjEigenvalues j ^ 2 = (n : ℝ) * k - 2 * k ^ 2 := by
    have hs := h.sum_erase_zero_last_adjEigenvalues_pow 2
    rw [neg_sq, h.2.sum_adjEigenvalues_sq_eq] at hs; change ∑ j ∈ S₂, _ = _ at hs; linarith
  have hp4 : ∑ j ∈ S₂, (G.adjEigenvalues j ^ 2) ^ 2 =
      (n : ℝ) * k * (lam + 2 * k - 1) - 2 * (k : ℝ) ^ 4 := by
    have hs := h.sum_erase_zero_last_adjEigenvalues_pow 4
    rw [show (-(k : ℝ)) ^ 4 = (k : ℝ) ^ 4 by ring, sum_adjEigenvalues_pow_four_of_isEGR_four h.2]
      at hs; change ∑ j ∈ S₂, G.adjEigenvalues j ^ 4 = _ at hs; simp only [← pow_mul]; linarith
  rw [show (S₂.card : ℝ) = (n : ℝ) - 2 by rw [hS₂_nat, Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_ofNat], hsq, hp4] at hcs
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
  have hlin := (mul_eq_zero.mp (by nlinarith : (n : ℝ) * k * ((n : ℝ) * (lam + k - 1) -
    2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam)) = 0)).resolve_left (by positivity)
  rw [eq_div_iff (by linarith)]; linarith

/-- **Converse four-eigenvalue extremality**: a connected bipartite
$\mathrm{egr}(n, k, 4, \lambda)$ graph with $\le 4$ distinct eigenvalues is extremal. -/
theorem IsBipartiteEGR.isExtremalBipartiteEGR_of_card_spectrum_le_four
    (h : IsBipartiteEGR G n k 4 lam) (hconn : G.Connected)
    (hspec : (Set.range G.adjEigenvalues).ncard ≤ 4) : IsExtremalBipartiteEGR G n k 4 lam :=
  h.isExtremalBipartiteEGR_of_order_eq (h.order_eq_of_card_spectrum_le_four hconn hspec)

/-- **Four-eigenvalue extremality**: a connected bipartite $\mathrm{egr}(n, k, 4, \lambda)$
graph with $4$ distinct real eigenvalues is extremal. -/
theorem IsBipartiteEGR.isExtremalBipartiteEGR_of_card_spectrum_eq_four
    (h : IsBipartiteEGR G n k 4 lam) (hconn : G.Connected)
    (hspec : (Set.range G.adjEigenvalues).ncard = 4) : IsExtremalBipartiteEGR G n k 4 lam :=
  h.isExtremalBipartiteEGR_of_card_spectrum_le_four hconn hspec.le

end FourEigenvalueExtremality

/-! ### 2. Traversed-Edge Subgraphs and Cycle-Free Closed Walks -/

section WalkEdgeGraph

/-- The simple graph on $V$ whose edges are precisely the edges traversed by $w$. -/
@[expose] def walkEdgeGraph {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    SimpleGraph V where
  Adj x y := s(x, y) ∈ w.edges; symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun _ h ↦ G.not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet h) rfl⟩

/-- Unfolding lemma for `walkEdgeGraph`. -/
lemma walkEdgeGraph_def {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    walkEdgeGraph w = SimpleGraph.mk (fun x y ↦ s(x, y) ∈ w.edges)
      ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
      ⟨fun _ h ↦ G.not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet h) rfl⟩ := rfl

/-- Adjacency characterization for `walkEdgeGraph`. -/
@[simp, grind =] lemma walkEdgeGraph_adj {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (w : G.Walk u v) : (walkEdgeGraph w).Adj x y ↔ s(x, y) ∈ w.edges := Iff.rfl

/-- `walkEdgeGraph w` is always a spanning subgraph of $G$. -/
lemma walkEdgeGraph_le {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    walkEdgeGraph w ≤ G := fun _ _ h ↦ (G.mem_edgeSet).mp (w.edges_subset_edgeSet h)

private lemma mem_edgeSet_walkEdgeGraph {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {e : Sym2 V} : e ∈ (walkEdgeGraph w).edgeSet ↔ e ∈ w.edges := by
  induction e using Sym2.ind with | _ x y => simp

private lemma transfer_isCycle {V : Type*} {G H : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hp : ∀ e ∈ c.edges, e ∈ H.edgeSet) : (c.transfer H hp).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_transfer, Walk.support_transfer]
  refine ⟨hc.isTrail.edges_nodup, fun hnil ↦ ?_, hc.support_nodup⟩
  have hlen := Walk.length_transfer (p := c) (H := H) hp
  rw [hnil, Walk.length_nil] at hlen; have := hc.three_le_length; omega

/-- `walkEdgeGraph w` is acyclic iff no simple cycle of $G$ has all edges in $w$'s edges. -/
theorem walkEdgeGraph_isAcyclic_iff_forall_simpleCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    (walkEdgeGraph w).IsAcyclic ↔ ∀ γ : SimpleCycle G, ¬ γ.edges ⊆ w.edges.toFinset := by
  refine ⟨fun hacyc γ hsub ↦ ?_, fun hno u₀ c₀ hc₀ ↦ ?_⟩
  · obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have hp : ∀ e ∈ c.edges, e ∈ (walkEdgeGraph w).edgeSet := fun e he ↦
      (mem_edgeSet_walkEdgeGraph w).mpr
        (List.mem_toFinset.mp (hsub ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he)))
    exact hacyc (c.transfer _ hp) (transfer_isCycle hc hp)
  · have hp : ∀ e ∈ c₀.edges, e ∈ G.edgeSet := fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
      exact (G.mem_edgeSet).mpr ((walkEdgeGraph_le w) ((walkEdgeGraph_adj w).mpr
        ((mem_edgeSet_walkEdgeGraph w).mp (c₀.edges_subset_edgeSet he))))
    refine hno (SimpleCycle.ofWalk (c₀.transfer G hp) (transfer_isCycle hc₀ hp)) fun e he ↦ ?_
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_transfer] at he
    exact List.mem_toFinset.mpr ((mem_edgeSet_walkEdgeGraph w).mp (c₀.edges_subset_edgeSet he))

private lemma natCard_walk_filter_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (m : ℕ) (P : G.Walk u v → Prop) [DecidablePred P] :
    Nat.card {w : G.Walk u v // w.length = m ∧ P w} =
      ((G.finsetWalkLength m u v).filter P).card := by
  rw [Nat.card_congr (⟨fun w ↦ ⟨w.1, Finset.mem_filter.mpr
      ⟨G.mem_finsetWalkLength_iff.mpr w.2.1, w.2.2⟩⟩, fun w ↦ ⟨w.1, G.mem_finsetWalkLength_iff.mp
        (Finset.mem_filter.mp w.2).1, (Finset.mem_filter.mp w.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {w : G.Walk u v // w.length = m ∧ P w} ≃ (G.finsetWalkLength m u v).filter P),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Number of cycle-free (`(walkEdgeGraph w).IsAcyclic`) closed walks of length $\ell$ at $v$. -/
noncomputable def acyclicClosedWalkCount {V : Type*} (G : SimpleGraph V) (v : V) (ℓ : ℕ) : ℕ :=
  Nat.card {w : G.Walk v v // w.length = ℓ ∧ (walkEdgeGraph w).IsAcyclic}

/-- Unfolding lemma for `acyclicClosedWalkCount`. -/
lemma acyclicClosedWalkCount_def {V : Type*} (G : SimpleGraph V) (v : V) (ℓ : ℕ) :
    acyclicClosedWalkCount G v ℓ =
      Nat.card {w : G.Walk v v // w.length = ℓ ∧ (walkEdgeGraph w).IsAcyclic} := by rfl

/-- Filter-cardinality characterization of `acyclicClosedWalkCount`. -/
lemma acyclicClosedWalkCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (ℓ : ℕ) :
    acyclicClosedWalkCount G v ℓ =
      (@Finset.filter _ (fun w : G.Walk v v ↦ (walkEdgeGraph w).IsAcyclic) (Classical.decPred _)
        (G.finsetWalkLength ℓ v v)).card := by classical
  simpa [acyclicClosedWalkCount_def] using
    natCard_walk_filter_eq G v v ℓ (fun w ↦ (walkEdgeGraph w).IsAcyclic)

/-- Base case `acyclicClosedWalkCount G v 0 = 1`. -/
@[simp, grind =] lemma acyclicClosedWalkCount_zero {V : Type*} (G : SimpleGraph V) (v : V) :
    acyclicClosedWalkCount G v 0 = 1 := by
  have hacyc : (walkEdgeGraph (Walk.nil : G.Walk v v)).IsAcyclic := by
    rw [show walkEdgeGraph (Walk.nil : G.Walk v v) = ⊥ by ext; simp]; exact isAcyclic_bot
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun ⟨w₁, hw₁, _⟩ ⟨w₂, hw₂, _⟩ ↦ Subtype.ext (by
        cases w₁ with
        | nil => cases w₂ with | nil => rfl | cons _ _ => simp at hw₂
        | cons _ _ => simp at hw₁)⟩,
      ⟨⟨.nil, rfl, hacyc⟩⟩⟩

/-- For odd $\ell$, `acyclicClosedWalkCount G v ℓ = 0` on every graph $G$ and vertex $v$. -/
theorem acyclicClosedWalkCount_odd {V : Type*} (G : SimpleGraph V) (v : V) {ℓ : ℕ}
    (hℓ : Odd ℓ) : acyclicClosedWalkCount G v ℓ = 0 := by
  rw [acyclicClosedWalkCount_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨w, hlen, hacyc⟩ ↦ ?_⟩)
  have heven : Even (w.transfer _ fun _ he ↦ (mem_edgeSet_walkEdgeGraph w).mpr he).length :=
    isBipartite_iff_forall_walk_even.mp hacyc.isBipartite v _
  rw [Walk.length_transfer, hlen] at heven; exact (Nat.not_even_iff_odd.mpr hℓ) heven

end WalkEdgeGraph

/-! ### 3. Universal Tree-Walk Polynomials, Catalan Leading Coefficients, and Small Values -/

section TreeWalkPolynomial

/-- Binomial difference formula $C_s = \binom{2 s}{s} - \binom{2 s}{s + 1}$. -/
theorem catalan_eq_choose_sub_choose (s : ℕ) :
    catalan s = (2 * s).choose s - (2 * s).choose (s + 1) := by
  have hcat : (s + 1) * catalan s = (2 * s).choose s := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have hsucc := Nat.choose_succ_right_eq (2 * s) s; rw [show 2 * s - s = s by omega] at hsucc
  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s) (by linarith : (s + 1) * (catalan s +
    (2 * s).choose (s + 1)) = (s + 1) * (2 * s).choose s); omega

/-- Integer-cast form of $C_s = \binom{2 s}{s} - \binom{2 s}{s + 1}$. -/
theorem catalan_cast_int_eq_choose_sub_choose (s : ℕ) :
    (catalan s : ℤ) = ((2 * s).choose s : ℤ) - ((2 * s).choose (s + 1) : ℤ) := by
  have hsucc := Nat.choose_succ_right_eq (2 * s) s; rw [show 2 * s - s = s by omega] at hsucc
  rw [catalan_eq_choose_sub_choose, Nat.cast_sub
    (Nat.le_of_mul_le_mul_left (c := s + 1) (by nlinarith) (Nat.succ_pos s))]

/-- Number of returns to height $0$ of a Dyck word $p$, via `p.outsidePart`. -/
def dyckZeroReturns (p : DyckWord) : ℕ :=
  if hp : p = 0 then 0 else 1 + dyckZeroReturns p.outsidePart
termination_by p.semilength decreasing_by exact p.semilength_outsidePart_lt hp

/-- Zero returns of the empty Dyck word. -/
@[simp, grind =] lemma dyckZeroReturns_zero : dyckZeroReturns 0 = 0 := by simp [dyckZeroReturns]

/-- Recursive step for `dyckZeroReturns` on nonempty Dyck words. -/
lemma dyckZeroReturns_of_ne_zero {p : DyckWord} (hp : p ≠ 0) :
    dyckZeroReturns p = 1 + dyckZeroReturns p.outsidePart := by rw [dyckZeroReturns]; simp [hp]

/-- Zero returns of a nested Dyck word `p.nest` is `1`. -/
@[simp, grind =] lemma dyckZeroReturns_nest (p : DyckWord) : dyckZeroReturns p.nest = 1 := by
  rw [dyckZeroReturns_of_ne_zero p.nest_ne_zero, p.outsidePart_nest, dyckZeroReturns_zero]

/-- Additivity of `dyckZeroReturns` under Dyck-word concatenation. -/
@[simp, grind =] lemma dyckZeroReturns_add (p q : DyckWord) :
    dyckZeroReturns (p + q) = dyckZeroReturns p + dyckZeroReturns q := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpq : p + q ≠ 0 := fun h0 ↦ by
      have hs : (p + q).semilength = 0 := by rw [h0, DyckWord.semilength_zero]
      have hp_pos := DyckWord.strictMono_semilength (DyckWord.pos_iff_ne_zero.mpr hp)
      rw [DyckWord.semilength_zero] at hp_pos; rw [DyckWord.semilength_add] at hs; omega
    rw [dyckZeroReturns_of_ne_zero hpq, DyckWord.outsidePart_add hp,
      dyckZeroReturns_of_ne_zero hp, dyckZeroReturns_add p.outsidePart q, add_assoc]
termination_by p.semilength decreasing_by exact p.semilength_outsidePart_lt hp

/-- Every nonempty Dyck word has at least `1` zero return. -/
lemma dyckZeroReturns_pos {p : DyckWord} (hp : p ≠ 0) : 1 ≤ dyckZeroReturns p := by
  rw [dyckZeroReturns_of_ne_zero hp]; omega

/-- Zero returns never exceed semilength. -/
lemma dyckZeroReturns_le_semilength (p : DyckWord) : dyckZeroReturns p ≤ p.semilength := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [dyckZeroReturns_of_ne_zero hp]; have := dyckZeroReturns_le_semilength p.outsidePart
    have := p.semilength_insidePart_add_semilength_outsidePart_add_one hp; omega
termination_by p.semilength decreasing_by exact p.semilength_outsidePart_lt hp

/-- Universal tree-walk polynomial $c(\ell, X) \in \mathbb{Z}[X]$ of length $\ell$. -/
noncomputable def treeWalkPoly (ℓ : ℕ) : Polynomial ℤ :=
  if ℓ % 2 = 0 then ∑ p : {p : DyckWord // p.semilength = ℓ / 2},
    Polynomial.X ^ dyckZeroReturns p.1 * (Polynomial.X - 1) ^ (ℓ / 2 - dyckZeroReturns p.1)
  else 0

/-- Unfolding lemma for `treeWalkPoly`. -/
lemma treeWalkPoly_def (ℓ : ℕ) :
    treeWalkPoly ℓ = if ℓ % 2 = 0 then ∑ p : {p : DyckWord // p.semilength = ℓ / 2},
      Polynomial.X ^ dyckZeroReturns p.1 * (Polynomial.X - 1) ^ (ℓ / 2 - dyckZeroReturns p.1)
    else 0 := by rfl

/-- Dyck-word sum formula for `treeWalkPoly (2 * s)`. -/
theorem treeWalkPoly_two_mul (s : ℕ) :
    treeWalkPoly (2 * s) = ∑ p : {p : DyckWord // p.semilength = s},
      Polynomial.X ^ dyckZeroReturns p.1 * (Polynomial.X - 1) ^ (s - dyckZeroReturns p.1) := by
  have hmod : (2 * s) % 2 = 0 := Nat.mul_mod_right 2 s
  have hdiv : (2 * s) / 2 = s := Nat.mul_div_right s two_pos
  rw [treeWalkPoly_def, ite_eq_left_iff.mpr fun h ↦ (h hmod).elim]; revert hdiv; intro h; rw [h]

/-- Base case `treeWalkPoly 0 = 1`. -/
@[simp, grind =] theorem treeWalkPoly_zero : treeWalkPoly 0 = 1 := by
  simpa using (treeWalkPoly_two_mul 0).trans (by
    have huniq : ∀ p : {p : DyckWord // p.semilength = 0}, p = ⟨0, DyckWord.semilength_zero⟩ :=
      fun ⟨p, hp⟩ ↦ Subtype.ext (by_contra fun hne ↦ by
        have hpos := DyckWord.strictMono_semilength (DyckWord.pos_iff_ne_zero.mpr hne)
        rw [DyckWord.semilength_zero, hp] at hpos; omega)
    rw [Finset.sum_eq_single ⟨0, DyckWord.semilength_zero⟩
      (fun b _ hb ↦ (hb (huniq b)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp)

/-- For odd $\ell$, `treeWalkPoly ℓ = 0`. -/
theorem treeWalkPoly_odd {ℓ : ℕ} (hℓ : Odd ℓ) : treeWalkPoly ℓ = 0 := by
  rw [treeWalkPoly_def, ite_eq_right_iff]
  exact fun hmod ↦ absurd (Nat.even_iff.mpr hmod) (Nat.not_even_iff_odd.mpr hℓ)

/-- Catalan convolution recurrence for `treeWalkPoly (2 * (s + 1))`. -/
theorem treeWalkPoly_two_mul_succ (s : ℕ) :
    treeWalkPoly (2 * (s + 1)) = ∑ i ∈ Finset.range (s + 1),
      (catalan i : ℤ) • (Polynomial.X * (Polynomial.X - 1) ^ i * treeWalkPoly (2 * (s - i))) := by
  classical
  rw [treeWalkPoly_two_mul]
  let term : {p : DyckWord // p.semilength = s + 1} → Polynomial ℤ := fun p ↦
    Polynomial.X ^ dyckZeroReturns p.1 * (Polynomial.X - 1) ^ (s + 1 - dyckZeroReturns p.1)
  have hp0 : ∀ p : {p : DyckWord // p.semilength = s + 1}, p.1 ≠ 0 :=
    fun p h0 ↦ by have := p.2; rw [h0, DyckWord.semilength_zero] at this; omega
  have hmaps : ∀ p ∈ (Finset.univ : Finset {p : DyckWord // p.semilength = s + 1}),
      p.1.insidePart.semilength ∈ Finset.range (s + 1) := fun p _ ↦ Finset.mem_range.mpr (by
    have := p.1.semilength_insidePart_add_semilength_outsidePart_add_one (hp0 p)
    have := p.2; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps term]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt := Finset.mem_range.mp hi
  let F := Finset.univ.filter fun q : {p : DyckWord // p.semilength = s + 1} ↦
    q.1.insidePart.semilength = i
  let heqv : ({a : DyckWord // a.semilength = i} × {b : DyckWord // b.semilength = s - i}) ≃ F :=
    { toFun := fun ⟨a, b⟩ ↦ ⟨⟨a.1.nest + b.1, by
          rw [DyckWord.semilength_add, DyckWord.semilength_nest, a.2, b.2]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [DyckWord.insidePart_add a.1.nest_ne_zero, DyckWord.insidePart_nest, a.2]⟩⟩
      invFun := fun ⟨q, hm⟩ ↦ (⟨q.1.insidePart, (Finset.mem_filter.mp hm).2⟩, ⟨q.1.outsidePart, by
        have := q.1.semilength_insidePart_add_semilength_outsidePart_add_one (hp0 q)
        have := q.2; have := (Finset.mem_filter.mp hm).2; omega⟩)
      left_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ ↦ by
        ext1 <;> simp [DyckWord.insidePart_add a.nest_ne_zero,
          DyckWord.outsidePart_add a.nest_ne_zero]
      right_inv := fun ⟨q, _⟩ ↦
        Subtype.ext (Subtype.ext (q.1.nest_insidePart_add_outsidePart (hp0 q))) }
  rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp heqv]
  have hterm : ∀ ab : {a : DyckWord // a.semilength = i} × {b : DyckWord // b.semilength = s - i},
      term (heqv ab).1 = (Polynomial.X * (Polynomial.X - 1) ^ i) *
        (Polynomial.X ^ dyckZeroReturns ab.2.1 *
          (Polynomial.X - 1) ^ ((s - i) - dyckZeroReturns ab.2.1)) := fun ⟨⟨_, _⟩, ⟨b, hb⟩⟩ ↦ by
    change Polynomial.X ^ dyckZeroReturns (_ + b) *
      (Polynomial.X - 1) ^ (s + 1 - dyckZeroReturns (_ + b)) = _
    have := (dyckZeroReturns_le_semilength b).trans_eq hb
    rw [dyckZeroReturns_add, dyckZeroReturns_nest,
      show s + 1 - (1 + dyckZeroReturns b) = i + ((s - i) - dyckZeroReturns b) by omega,
      pow_add, pow_one, pow_add]; ring
  simp_rw [hterm, Fintype.sum_prod_type, ← Finset.mul_sum, ← treeWalkPoly_two_mul,
    Finset.sum_const, Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan,
    nsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast]; ring

private lemma catalan_pos (s : ℕ) : 0 < catalan s := by
  have h := succ_mul_catalan_eq_centralBinom s; have := Nat.centralBinom_pos s; nlinarith

private lemma dyckSummand_monic_natDegree {s : ℕ} (p : {p : DyckWord // p.semilength = s}) :
    (Polynomial.X ^ dyckZeroReturns p.1 *
      (Polynomial.X - 1 : Polynomial ℤ) ^ (s - dyckZeroReturns p.1)).Monic ∧
    (Polynomial.X ^ dyckZeroReturns p.1 *
      (Polynomial.X - 1 : Polynomial ℤ) ^ (s - dyckZeroReturns p.1)).natDegree = s := by
  rw [← Polynomial.C_1]
  refine ⟨(Polynomial.monic_X.pow _).mul ((Polynomial.monic_X_sub_C (1 : ℤ)).pow _), ?_⟩
  have hle := (dyckZeroReturns_le_semilength p.1).trans_eq p.2
  rw [(Polynomial.monic_X.pow _).natDegree_mul ((Polynomial.monic_X_sub_C (1 : ℤ)).pow _),
    Polynomial.natDegree_X_pow, (Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_pow,
    Polynomial.natDegree_X_sub_C, mul_one, Nat.add_sub_of_le hle]

private lemma coeff_treeWalkPoly_two_mul_self (s : ℕ) :
    (treeWalkPoly (2 * s)).coeff s = (catalan s : ℤ) := by
  rw [treeWalkPoly_two_mul, Polynomial.finsetSum_coeff]
  have h1 : ∀ p : {p : DyckWord // p.semilength = s}, (Polynomial.X ^ dyckZeroReturns p.1 *
      (Polynomial.X - 1) ^ (s - dyckZeroReturns p.1) : Polynomial ℤ).coeff s = 1 := fun p ↦ by
    have h := dyckSummand_monic_natDegree p; have := h.1.leadingCoeff
    rwa [Polynomial.leadingCoeff, h.2] at this
  simp_rw [h1, Finset.sum_const, Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan,
    nsmul_one]

/-- For every $s \in \mathbb{N}$, `treeWalkPoly (2 * s)` has degree $s$. -/
theorem natDegree_treeWalkPoly_two_mul (s : ℕ) : (treeWalkPoly (2 * s)).natDegree = s := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_
    (by rw [coeff_treeWalkPoly_two_mul_self]; exact Nat.cast_ne_zero.mpr (catalan_pos s).ne')
  rw [treeWalkPoly_two_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun p _ ↦
    (dyckSummand_monic_natDegree p).2.le

/-- The leading coefficient of `treeWalkPoly (2 * s)` is `(catalan s : ℤ)`. -/
theorem leadingCoeff_treeWalkPoly_two_mul (s : ℕ) :
    (treeWalkPoly (2 * s)).leadingCoeff = (catalan s : ℤ) := by
  rw [Polynomial.leadingCoeff, natDegree_treeWalkPoly_two_mul, coeff_treeWalkPoly_two_mul_self]

/-- Natural-number evaluation $c(\ell, k)$ of the universal tree-walk polynomial at degree $k$. -/
noncomputable def treeWalkCount (ℓ k : ℕ) : ℕ := ((treeWalkPoly ℓ).eval (k : ℤ)).toNat

/-- Unfolding lemma for `treeWalkCount`. -/
lemma treeWalkCount_def (ℓ k : ℕ) :
    treeWalkCount ℓ k = ((treeWalkPoly ℓ).eval (k : ℤ)).toNat := by rfl

private lemma eval_dyckSummand_eq_natCast (s k : ℕ) (p : {p : DyckWord // p.semilength = s}) :
    (k : ℤ) ^ dyckZeroReturns p.1 * ((k : ℤ) - 1) ^ (s - dyckZeroReturns p.1) =
      ((k ^ dyckZeroReturns p.1 * (k - 1) ^ (s - dyckZeroReturns p.1) : ℕ) : ℤ) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rcases s.eq_zero_or_pos with rfl | _
    · simp [Nat.eq_zero_of_le_zero ((dyckZeroReturns_le_semilength p.1).trans_eq p.2)]
    · have hp0 : p.1 ≠ 0 :=
        fun h0 ↦ by have := p.2; rw [h0, DyckWord.semilength_zero] at this; omega
      simp [zero_pow (by have := dyckZeroReturns_pos hp0; omega : dyckZeroReturns p.1 ≠ 0)]
  · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hk, Nat.cast_one]

/-- `(treeWalkPoly ℓ).eval (k : ℤ)` is nonnegative for all $\ell, k \in \mathbb{N}$. -/
theorem eval_treeWalkPoly_nonneg (ℓ k : ℕ) : 0 ≤ (treeWalkPoly ℓ).eval (k : ℤ) := by
  rcases Nat.even_or_odd ℓ with ⟨s, rfl⟩ | hodd
  · rw [← two_mul, treeWalkPoly_two_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, eval_dyckSummand_eq_natCast]; exact Nat.cast_nonneg _
  · rw [treeWalkPoly_odd hodd, Polynomial.eval_zero]

/-- Integer cast of `treeWalkCount ℓ k` equals `(treeWalkPoly ℓ).eval (k : ℤ)`. -/
theorem treeWalkCount_cast_int (ℓ k : ℕ) :
    ((treeWalkCount ℓ k : ℕ) : ℤ) = (treeWalkPoly ℓ).eval (k : ℤ) := by
  rw [treeWalkCount_def]; exact Int.toNat_of_nonneg (eval_treeWalkPoly_nonneg ℓ k)

/-- Real cast of `treeWalkCount ℓ k` equals `Polynomial.aeval (k : ℝ) (treeWalkPoly ℓ)`. -/
theorem treeWalkCount_cast_real (ℓ k : ℕ) :
    ((treeWalkCount ℓ k : ℕ) : ℝ) = Polynomial.aeval (k : ℝ) (treeWalkPoly ℓ) := by
  have hint := congrArg (Int.cast (R := ℝ)) (treeWalkCount_cast_int ℓ k)
  rw [Int.cast_natCast] at hint
  rw [hint, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; simp

/-- Dyck-word sum formula for `treeWalkCount (2 * s) k`. -/
theorem treeWalkCount_two_mul_eq_sum (s k : ℕ) :
    treeWalkCount (2 * s) k = ∑ p : {p : DyckWord // p.semilength = s},
      k ^ dyckZeroReturns p.1 * (k - 1) ^ (s - dyckZeroReturns p.1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [treeWalkCount_cast_int, treeWalkPoly_two_mul, Polynomial.eval_finsetSum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [eval_dyckSummand_eq_natCast]

/-- Base case `treeWalkCount 0 k = 1`. -/
@[simp, grind =] theorem treeWalkCount_zero (k : ℕ) : treeWalkCount 0 k = 1 := by
  apply Nat.cast_injective (R := ℤ); rw [treeWalkCount_cast_int, treeWalkPoly_zero]; simp

/-- For odd $\ell$, `treeWalkCount ℓ k = 0` for every $k \in \mathbb{N}$. -/
theorem treeWalkCount_odd {ℓ : ℕ} (hℓ : Odd ℓ) (k : ℕ) : treeWalkCount ℓ k = 0 := by
  apply Nat.cast_injective (R := ℤ); rw [treeWalkCount_cast_int, treeWalkPoly_odd hℓ]; simp

/-- Lower bound $C_s k (k - 1)^{s - 1} \le c(2 s, k)$ for $s \ge 1$. -/
theorem catalan_mul_le_treeWalkCount_two_mul {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    catalan s * k * (k - 1) ^ (s - 1) ≤ treeWalkCount (2 * s) k := by
  rw [treeWalkCount_two_mul_eq_sum]
  calc catalan s * k * (k - 1) ^ (s - 1)
      = ∑ _p : {p : DyckWord // p.semilength = s}, k * (k - 1) ^ (s - 1) := by
          rw [Finset.sum_const, Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan,
            smul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun p _ ↦ by
        have hp0 : p.1 ≠ 0 :=
          fun h0 ↦ by have := p.2; rw [h0, DyckWord.semilength_zero] at this; omega
        have := dyckZeroReturns_pos hp0; have := (dyckZeroReturns_le_semilength p.1).trans_eq p.2
        have h2 := Nat.mul_le_mul_left k (Nat.mul_le_mul_right ((k - 1) ^
          (s - dyckZeroReturns p.1)) (Nat.pow_le_pow_left (Nat.sub_le k 1)
          (dyckZeroReturns p.1 - 1)))
        rw [← mul_assoc] at h2; rw [show s - 1 = (dyckZeroReturns p.1 - 1) +
          (s - dyckZeroReturns p.1) by omega, pow_add, ← mul_assoc]
        exact h2.trans_eq (by rw [← mul_assoc, ← pow_succ',
          show dyckZeroReturns p.1 - 1 + 1 = dyckZeroReturns p.1 by omega])

/-- Upper bound $c(2 s, k) \le C_s k^s$. -/
theorem treeWalkCount_two_mul_le_catalan_mul (s k : ℕ) :
    treeWalkCount (2 * s) k ≤ catalan s * k ^ s := by
  rw [treeWalkCount_two_mul_eq_sum]
  calc _ ≤ ∑ _p : {p : DyckWord // p.semilength = s}, k ^ s := Finset.sum_le_sum fun p _ ↦ by
          have hrs := (dyckZeroReturns_le_semilength p.1).trans_eq p.2
          exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le k 1) _)).trans_eq
            (by rw [← pow_add, Nat.add_sub_of_le hrs])
    _ = catalan s * k ^ s := by rw [Finset.sum_const, Finset.card_univ,
          DyckWord.card_dyckWord_semilength_eq_catalan, smul_eq_mul]

/-- Supermultiplicativity $c(s, k)^2 \le c(2 s, k)$ via Dyck-word concatenation. -/
theorem treeWalkCount_sq_le (s k : ℕ) : treeWalkCount s k ^ 2 ≤ treeWalkCount (2 * s) k := by
  rcases Nat.even_or_odd s with ⟨r, rfl⟩ | hodd
  · rw [← two_mul, treeWalkCount_two_mul_eq_sum r k,
      treeWalkCount_two_mul_eq_sum (2 * r) k, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    let emb : {p : DyckWord // p.semilength = r} × {q : DyckWord // q.semilength = r} ↪
        {u : DyckWord // u.semilength = 2 * r} :=
      ⟨fun pq ↦ ⟨pq.1.1 + pq.2.1, by rw [DyckWord.semilength_add, pq.1.2, pq.2.2, two_mul]⟩,
       fun ⟨⟨p₁, hp₁⟩, ⟨q₁, _⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨q₂, _⟩⟩ heq ↦ by
        obtain ⟨hl, hr⟩ := List.append_inj
          (congrArg (fun u : {u : DyckWord // u.semilength = 2 * r} ↦ u.1.toList) heq)
          (by simp only [← DyckWord.two_mul_semilength_eq_length, hp₁, hp₂])
        ext1; exacts [Subtype.ext (DyckWord.ext hl), Subtype.ext (DyckWord.ext hr)]⟩
    let g : {u : DyckWord // u.semilength = 2 * r} → ℕ :=
      fun u ↦ k ^ dyckZeroReturns u.1 * (k - 1) ^ (2 * r - dyckZeroReturns u.1)
    have hterm : ∀ pq : {p : DyckWord // p.semilength = r} × {q : DyckWord // q.semilength = r},
        (k ^ dyckZeroReturns pq.1.1 * (k - 1) ^ (r - dyckZeroReturns pq.1.1)) *
          (k ^ dyckZeroReturns pq.2.1 * (k - 1) ^ (r - dyckZeroReturns pq.2.1)) = g (emb pq) := by
      rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      change _ = k ^ dyckZeroReturns (p + q) * (k - 1) ^ (2 * r - dyckZeroReturns (p + q))
      have := (dyckZeroReturns_le_semilength p).trans_eq hp
      have := (dyckZeroReturns_le_semilength q).trans_eq hq
      rw [dyckZeroReturns_add, pow_add, show 2 * r - (dyckZeroReturns p + dyckZeroReturns q) =
        (r - dyckZeroReturns p) + (r - dyckZeroReturns q) by omega, pow_add]; ring
    simp_rw [hterm]; rw [← Finset.sum_map Finset.univ emb g]
    exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
  · rw [treeWalkCount_odd hodd k]; simp

/-- Explicit formula $c(2, X) = X$ in $\mathbb{Z}[X]$. -/
theorem treeWalkPoly_two : treeWalkPoly 2 = Polynomial.X := by
  simpa [catalan_zero, treeWalkPoly_zero] using treeWalkPoly_two_mul_succ 0

/-- Explicit formula $c(4, X) = 2 X^2 - X$ in $\mathbb{Z}[X]$. -/
theorem treeWalkPoly_four : treeWalkPoly 4 = 2 * Polynomial.X ^ 2 - Polynomial.X := by
  rw [show (4 : ℕ) = 2 * (1 + 1) from rfl, treeWalkPoly_two_mul_succ]
  simp [Finset.sum_range_succ, catalan_one, treeWalkPoly_two]; ring

/-- Explicit formula $c(6, X) = 5 X^3 - 6 X^2 + 2 X$ in $\mathbb{Z}[X]$. -/
theorem treeWalkPoly_six :
    treeWalkPoly 6 = 5 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
  rw [show (6 : ℕ) = 2 * (2 + 1) from rfl, treeWalkPoly_two_mul_succ]
  simp [Finset.sum_range_succ, catalan_one, catalan_two, treeWalkPoly_four, treeWalkPoly_two]
  ring

/-- Explicit formula $c(8, X) = 14 X^4 - 28 X^3 + 20 X^2 - 5 X$ in $\mathbb{Z}[X]$. -/
theorem treeWalkPoly_eight :
    treeWalkPoly 8 = 14 * Polynomial.X ^ 4 - 28 * Polynomial.X ^ 3 +
      20 * Polynomial.X ^ 2 - 5 * Polynomial.X := by
  rw [show (8 : ℕ) = 2 * (3 + 1) from rfl, treeWalkPoly_two_mul_succ]
  simp [Finset.sum_range_succ, catalan_one, catalan_two, catalan_three,
    treeWalkPoly_six, treeWalkPoly_four, treeWalkPoly_two]; ring

private lemma treeWalkCount_eq_of_int {ℓ k n : ℕ}
    (h : (treeWalkPoly ℓ).eval (k : ℤ) = (n : ℤ)) : treeWalkCount ℓ k = n :=
  Nat.cast_injective (R := ℤ) ((treeWalkCount_cast_int ℓ k).trans h)

/-- Natural-number evaluation $c(2, k) = k$. -/
@[simp, grind =] theorem treeWalkCount_two (k : ℕ) : treeWalkCount 2 k = k :=
  treeWalkCount_eq_of_int (by simp [treeWalkPoly_two])

/-- Real evaluation $c(2, k) = k$. -/
theorem treeWalkCount_two_real (k : ℕ) : (treeWalkCount 2 k : ℝ) = (k : ℝ) := by simp

/-- Natural-number evaluation $c(4, k) = 2 k^2 - k$. -/
theorem treeWalkCount_four (k : ℕ) : treeWalkCount 4 k = 2 * k ^ 2 - k :=
  treeWalkCount_eq_of_int (by
    rw [treeWalkPoly_four, Nat.cast_sub (by nlinarith : k ≤ 2 * k ^ 2)]; push_cast; simp)

/-- Real evaluation $c(4, k) = 2 k^2 - k$. -/
theorem treeWalkCount_four_real (k : ℕ) :
    (treeWalkCount 4 k : ℝ) = 2 * (k : ℝ) ^ 2 - (k : ℝ) := by
  rw [treeWalkCount_cast_real, treeWalkPoly_four]; simp [map_ofNat]

/-- Real evaluation $c(6, k) = 5 k^3 - 6 k^2 + 2 k$. -/
theorem treeWalkCount_six_real (k : ℕ) :
    (treeWalkCount 6 k : ℝ) = 5 * (k : ℝ) ^ 3 - 6 * (k : ℝ) ^ 2 + 2 * (k : ℝ) := by
  rw [treeWalkCount_cast_real, treeWalkPoly_six]; simp [map_ofNat]

/-- Natural-number evaluation $c(6, k) = 5 k^3 - 6 k^2 + 2 k$ for $k \ge 2$. -/
theorem treeWalkCount_six {k : ℕ} (hk : 2 ≤ k) :
    treeWalkCount 6 k = 5 * k ^ 3 - 6 * k ^ 2 + 2 * k := treeWalkCount_eq_of_int (by
  rw [treeWalkPoly_six, Nat.cast_add, Nat.cast_sub (by nlinarith : 6 * k ^ 2 ≤ 5 * k ^ 3)]
  push_cast; simp)

/-- Real evaluation $c(8, k) = 14 k^4 - 28 k^3 + 20 k^2 - 5 k$. -/
theorem treeWalkCount_eight_real (k : ℕ) :
    (treeWalkCount 8 k : ℝ) =
      14 * (k : ℝ) ^ 4 - 28 * (k : ℝ) ^ 3 + 20 * (k : ℝ) ^ 2 - 5 * (k : ℝ) := by
  rw [treeWalkCount_cast_real, treeWalkPoly_eight]; simp [map_ofNat]

/-- Natural-number evaluation $c(8, k) = 14 k^4 - 28 k^3 + 20 k^2 - 5 k$ for $k \ge 2$. -/
theorem treeWalkCount_eight {k : ℕ} (hk : 2 ≤ k) :
    treeWalkCount 8 k = 14 * k ^ 4 - 28 * k ^ 3 + 20 * k ^ 2 - 5 * k :=
  treeWalkCount_eq_of_int (by
    have : 28 * k ^ 3 ≤ 14 * k ^ 4 := by nlinarith [Nat.pow_le_pow_left hk 3]
    rw [treeWalkPoly_eight, Nat.cast_sub (by nlinarith), Nat.cast_add, Nat.cast_sub this]
    push_cast; simp)

end TreeWalkPolynomial

/-! ### 4. Stack Reduction, Vertex-Independence, and Closed-Walk Moment Decompositions -/

section StackReductionAndMoments

section StackProps

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private def runStack {v u z : V} (σ : G.Walk u v) (w : G.Walk u z) : G.Walk z v × List DyckStep :=
  match w with | .nil => (σ, []) | @Walk.cons _ _ _ y _ hadj w' => match σ with
    | .nil => let r := runStack (.cons hadj.symm .nil) w'; (r.1, .U :: r.2)
    | @Walk.cons _ _ _ p _ h_up σ' =>
      if hy : y = p then let r := runStack σ' (w'.copy hy rfl); (r.1, .D :: r.2)
      else let r := runStack (.cons hadj.symm (.cons h_up σ')) w'; (r.1, .U :: r.2)

private lemma runStack_isChain {v u z : V} {σ : G.Walk u v} (hσ : List.IsChain (· ≠ ·) σ.edges)
    (w : G.Walk u z) : List.IsChain (· ≠ ·) (runStack σ w).1.edges := by
  induction w with | nil => simpa [runStack] using hσ | @cons u y z hadj w' ih =>
    cases σ with | nil => simp only [runStack]; exact ih (by simp) | @cons _ p _ h_up σ' =>
      by_cases hy : y = p
      · subst hy; simp only [runStack, ↓reduceDIte, Walk.copy_rfl_rfl]
        exact ih (List.isChain_cons.mp (Walk.edges_cons _ _ ▸ hσ)).2
      · simp only [runStack, hy, ↓reduceDIte]; refine ih ?_
        simp only [Walk.edges_cons, List.isChain_cons_cons]; refine ⟨fun heq ↦ ?_, hσ⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> [exact hadj.ne rfl; exact hy rfl]

private lemma runStack_edges_subset {v u z : V} (σ : G.Walk u v) (w : G.Walk u z) :
    ∀ e ∈ (runStack σ w).1.edges, e ∈ σ.edges ∨ e ∈ w.edges := by
  induction w with | nil => simp [runStack] | @cons u y z hadj w' ih => cases σ with
    | nil =>
      simp only [runStack]; intro e he; rcases ih (.cons hadj.symm .nil) e he with hm | hm
      · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hm
        exact Or.inr (by simp [hm, Sym2.eq_swap])
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    | @cons _ p _ h_up σ' =>
      by_cases hy : y = p
      · subst hy; simp only [runStack, ↓reduceDIte, Walk.copy_rfl_rfl]; intro e he
        exact (ih σ' e he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · simp only [runStack, hy, ↓reduceDIte]; intro e he
        rcases ih (.cons hadj.symm (.cons h_up σ')) e he with hm | hm
        · exact (List.mem_cons.mp hm).elim (fun h ↦ Or.inr (by simp [h, Sym2.eq_swap])) Or.inl
        · exact Or.inr (List.mem_cons_of_mem _ hm)

private lemma pref_step {s : ℕ} {L : List DyckStep} {c : DyckStep} {a : ℕ}
    (h : ∀ i, (L.take i).count .D ≤ a + (L.take i).count .U)
    (hc : (c = .U ∧ a ≤ s + 1) ∨ (c = .D ∧ a ≤ s)) (i : ℕ) :
    ((c :: L).take i).count .D ≤ s + (if c = .U then 0 else 1) + ((c :: L).take i).count .U := by
  cases i with | zero => simp | succ j =>
    have := h j; rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [List.take_succ_cons, List.count_cons_of_ne (by decide : DyckStep.U ≠ .D),
        List.count_cons_of_ne (by decide : DyckStep.D ≠ .U)] <;> omega

private lemma runStack_counts {v u z : V} (σ : G.Walk u v) (w : G.Walk u z) :
    σ.length + (runStack σ w).2.count .U = (runStack σ w).1.length + (runStack σ w).2.count .D ∧
      w.length = (runStack σ w).2.count .U + (runStack σ w).2.count .D ∧
      ∀ i, ((runStack σ w).2.take i).count .D ≤
        σ.length + ((runStack σ w).2.take i).count .U := by
  have hDU : ∀ L : List DyckStep, (DyckStep.U :: L).count .D = L.count .D :=
    fun _ ↦ List.count_cons_of_ne (by decide)
  have hUD : ∀ L : List DyckStep, (DyckStep.D :: L).count .U = L.count .U :=
    fun _ ↦ List.count_cons_of_ne (by decide)
  induction w with | nil => simp [runStack] | @cons u y z hadj w' ih => cases σ with
    | nil =>
      rcases ih (.cons hadj.symm .nil) with ⟨hb, _, hp⟩
      simp only [runStack, Walk.length_cons, Walk.length_nil, zero_add,
        List.count_cons_self, hDU] at hb hp ⊢
      exact ⟨by omega, by omega, fun i ↦ by simpa using pref_step hp (Or.inl ⟨rfl, le_rfl⟩) i⟩
    | @cons _ p _ h_up σ' =>
      by_cases hy : y = p
      · subst hy; rcases ih σ' with ⟨hb, _, hp⟩
        simp only [runStack, ↓reduceDIte, Walk.copy_rfl_rfl, Walk.length_cons,
          List.count_cons_self, hUD]
        exact ⟨by omega, by omega, fun i ↦ by simpa using pref_step hp (Or.inr ⟨rfl, le_rfl⟩) i⟩
      · rcases ih (.cons hadj.symm (.cons h_up σ')) with ⟨hb, _, hp⟩
        simp only [runStack, hy, ↓reduceDIte, Walk.length_cons, List.count_cons_self, hDU]
          at hb hp ⊢
        exact ⟨by omega, by omega, fun i ↦ by
          simpa using pref_step (s := σ'.length + 1) hp (Or.inl ⟨rfl, le_rfl⟩) i⟩

private lemma runStack_card_toFinset_le {v u z : V} (σ : G.Walk u v) (w : G.Walk u z) :
    (σ.edges ++ w.edges).toFinset.card ≤ (runStack σ w).1.length + (runStack σ w).2.count .D := by
  induction w with
  | nil => simpa [runStack] using (List.toFinset_card_le σ.edges).trans_eq σ.length_edges
  | @cons u y z hadj w' ih => cases σ with
    | nil =>
      simp only [runStack, List.count_cons_of_ne (by decide : DyckStep.U ≠ .D)]
      rw [show ((Walk.nil : G.Walk v v).edges ++ (Walk.cons hadj w').edges).toFinset =
          ((Walk.cons hadj.symm Walk.nil).edges ++ w'.edges).toFinset by ext; simp [Sym2.eq_swap]]
      exact ih (.cons hadj.symm .nil)
    | @cons _ p _ h_up σ' =>
      by_cases hy : y = p
      · subst hy; simp only [runStack, ↓reduceDIte, Walk.copy_rfl_rfl, List.count_cons_self]
        rw [show ((Walk.cons h_up σ').edges ++ (Walk.cons hadj w').edges).toFinset =
            insert s(u, y) (σ'.edges ++ w'.edges).toFinset by ext; simp]
        have := ih σ'; have := Finset.card_insert_le s(u, y) (σ'.edges ++ w'.edges).toFinset
        omega
      · simp only [runStack, hy, ↓reduceDIte, List.count_cons_of_ne (by decide : DyckStep.U ≠ .D)]
        rw [show ((Walk.cons h_up σ').edges ++ (Walk.cons hadj w').edges).toFinset =
            ((Walk.cons hadj.symm (Walk.cons h_up σ')).edges ++ w'.edges).toFinset by
              ext; simp [Sym2.eq_swap]; tauto]
        exact ih (.cons hadj.symm (.cons h_up σ'))

private lemma runStack_eq_reverse_append_of_count_D_eq_zero {v u z : V} (σ : G.Walk u v)
    (w : G.Walk u z) (hd : (runStack σ w).2.count .D = 0) :
    (runStack σ w).1 = w.reverse.append σ := by
  induction w with | nil => simp [runStack] | @cons u y z hadj w' ih => cases σ with
    | nil =>
      simp only [runStack, List.count_cons_of_ne (by decide : DyckStep.U ≠ .D)] at hd ⊢
      rw [ih (.cons hadj.symm .nil) hd, Walk.reverse_cons]; simp
    | @cons _ p _ h_up σ' =>
      by_cases hy : y = p
      · subst hy; simp only [runStack, ↓reduceDIte, List.count_cons_self] at hd; omega
      · simp only [runStack, hy, ↓reduceDIte, List.count_cons_of_ne (by decide : DyckStep.U ≠ .D)]
          at hd ⊢
        rw [ih (.cons hadj.symm (.cons h_up σ')) hd, Walk.reverse_cons, ← Walk.append_assoc]; rfl

private lemma isAcyclic_walkEdgeGraph_of_card_lt_egirth {u v : V} {w : G.Walk u v}
    (hlt : (w.edges.toFinset.card : ℕ∞) < G.egirth) : (walkEdgeGraph w).IsAcyclic := by
  rw [walkEdgeGraph_isAcyclic_iff_forall_simpleCycle]; intro γ hsub
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq; exact not_le_of_gt hlt (hc.egirth_le_length.trans
    (Nat.cast_le.mpr (SimpleCycle.length_ofWalk c hc ▸ Finset.card_le_card hsub)))

private lemma isAcyclic_iff_runStack_eq_nil {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) {v : V}
    {w : G.Walk v v} (hlen : w.length < 2 * g) :
    (walkEdgeGraph w).IsAcyclic ↔ (runStack .nil w).1 = .nil := by
  refine ⟨fun hacyc ↦ ?_, fun hnil ↦ ?_⟩
  · have hsub : ∀ e ∈ (runStack (.nil : G.Walk v v) w).1.edges,
        e ∈ (walkEdgeGraph w).edgeSet := fun e he ↦ (mem_edgeSet_walkEdgeGraph w).mpr
      ((runStack_edges_subset (.nil : G.Walk v v) w e he).resolve_left (by simp))
    have hpath := (hacyc.isPath_iff_isChain ((runStack (.nil : G.Walk v v) w).1.transfer
      (walkEdgeGraph w) hsub)).mpr
      (by rw [Walk.edges_transfer]; exact runStack_isChain (by simp) w)
    have hlen0 : (runStack (.nil : G.Walk v v) w).1.length = 0 := by
      rw [← Walk.length_transfer (p := (runStack (.nil : G.Walk v v) w).1) (H := walkEdgeGraph w)
        hsub, Walk.length_eq_zero_iff]; exact Walk.isPath_iff_nil.mp hpath
    generalize (runStack (.nil : G.Walk v v) w).1 = σ at hlen0
    cases σ with | nil => rfl | cons _ _ => simp at hlen0
  · have hcard := runStack_card_toFinset_le (.nil : G.Walk v v) w
    rcases runStack_counts (.nil : G.Walk v v) w with ⟨hbal, _, _⟩
    rw [hnil, Walk.length_nil, zero_add] at hbal hcard
    simp only [Walk.edges_nil, List.nil_append] at hcard
    exact isAcyclic_walkEdgeGraph_of_card_lt_egirth
      (lt_of_lt_of_le (Nat.cast_lt.mpr (lt_of_le_of_lt hcard (by omega))) hg)

end StackProps

private lemma isPath_of_isChain_of_lt_egirth {V : Type*} {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hch : List.IsChain (· ≠ ·) p.edges) (hlt : (p.length : ℕ∞) < G.egirth) :
    p.IsPath := by classical
  have hacyc := isAcyclic_walkEdgeGraph_of_card_lt_egirth (lt_of_le_of_lt
    (Nat.cast_le.mpr ((List.toFinset_card_le p.edges).trans_eq p.length_edges)) hlt)
  have hp_mem : ∀ e ∈ p.edges, e ∈ (walkEdgeGraph p).edgeSet :=
    fun _ he ↦ (mem_edgeSet_walkEdgeGraph p).mpr he
  have hp' := (hacyc.isPath_iff_isChain (p.transfer (walkEdgeGraph p) hp_mem)).mpr
    (by rw [Walk.edges_transfer]; exact hch)
  rw [Walk.isPath_def, ← Walk.support_transfer (p := p) (H := walkEdgeGraph p) hp_mem]
  exact hp'.support_nodup

private lemma le_length_of_isChain_closed {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth) {v : V} {w : G.Walk v v} (hch : List.IsChain (· ≠ ·) w.edges)
    (hne : w ≠ .nil) : g ≤ w.length := by
  by_contra hlt
  have h0 : w.length = 0 := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp
    (isPath_of_isChain_of_lt_egirth hch (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hg)))
  cases w with | nil => exact hne rfl | cons _ _ => simp at h0

private lemma isCycle_of_isChain_of_le_girth_add_one {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (_hg3 : 3 ≤ g) (hg : (g : ℕ∞) ≤ G.egirth) {v : V} {w : G.Walk v v}
    (hch : List.IsChain (· ≠ ·) w.edges) (hlen_pos : 1 ≤ w.length) (hlen_le : w.length ≤ g + 1) :
    w.IsCycle := by
  cases w with | nil => simp at hlen_pos | @cons _ u _ h_vu p =>
    have hg_le := le_length_of_isChain_closed hg hch (by simp)
    have hp_ch := (List.isChain_cons.mp (Walk.edges_cons _ _ ▸ hch)).2
    have hp_len_le : p.length ≤ g := by simp only [Walk.length_cons] at hlen_le; omega
    have hp_len_ge : 2 ≤ p.length := by simp only [Walk.length_cons] at hg_le; omega
    have hp_path : p.IsPath := by
      rcases hp_len_le.eq_or_lt with hp_eq | hp_lt
      · cases p with | nil => simp at hp_len_ge | @cons _ x _ h_ux r =>
          have hr_ch := (List.isChain_cons.mp (Walk.edges_cons _ _ ▸ hp_ch)).2
          rw [Walk.cons_isPath_iff]; refine ⟨isPath_of_isChain_of_lt_egirth hr_ch
            (lt_of_lt_of_le (Nat.cast_lt.mpr (by simp only [Walk.length_cons] at hp_eq; omega))
              hg), fun hu_mem ↦ ?_⟩
          obtain ⟨a, b, rfl⟩ := r.mem_support_iff_exists_append.mp hu_mem
          cases b with | nil => exact h_vu.ne rfl | cons hb b' =>
            have ha_ch : List.IsChain (· ≠ ·) (Walk.cons h_ux a).edges := by
              rw [show (Walk.cons h_ux (a.append (Walk.cons hb b'))).edges =
                (Walk.cons h_ux a).edges ++ (Walk.cons hb b').edges by
                  simp [Walk.edges_append]] at hp_ch; exact hp_ch.left_of_append
            exact Walk.not_nil_cons (Walk.isPath_iff_nil.mp (isPath_of_isChain_of_lt_egirth ha_ch
              (lt_of_lt_of_le (Nat.cast_lt.mpr (by
                simp only [Walk.length_cons, Walk.length_append] at hp_eq ⊢; omega)) hg)))
      · exact isPath_of_isChain_of_lt_egirth hp_ch (lt_of_lt_of_le (Nat.cast_lt.mpr hp_lt) hg)
    rw [Walk.cons_isCycle_iff]; refine ⟨hp_path, fun hmem ↦ ?_⟩
    have hv_snd := hp_path.eq_snd_of_mem_edges (by rwa [Sym2.eq_swap] at hmem)
    cases p with | nil => simp at hp_len_ge | @cons _ x _ _ r =>
      simp only [Walk.snd_cons] at hv_snd; subst hv_snd
      have hr_nil := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp_path.of_cons)
      simp only [Walk.length_cons, hr_nil] at hp_len_ge; omega

/-- **Closed-walk dichotomy up to length $g + 1$**: when $g \ge 3$ and $g \le \mathrm{egirth}(G)$,
every closed walk $w$ of length $\le g + 1$ is disjointly either a simple cycle or cycle-free. -/
theorem closedWalk_isCycle_or_isAcyclic_of_le_girth_add_one {V : Type*} {G : SimpleGraph V}
    {g : ℕ} (hg3 : 3 ≤ g) (hg : (g : ℕ∞) ≤ G.egirth) {v : V} (w : G.Walk v v)
    (hlen : w.length ≤ g + 1) :
    (w.IsCycle ∨ (walkEdgeGraph w).IsAcyclic) ∧ ¬ (w.IsCycle ∧ (walkEdgeGraph w).IsAcyclic) := by
  classical
  have hw_mem : ∀ e ∈ w.edges, e ∈ (walkEdgeGraph w).edgeSet :=
    fun _ he ↦ (mem_edgeSet_walkEdgeGraph w).mpr he
  refine ⟨?_, fun ⟨hc, hacyc⟩ ↦ hacyc (w.transfer _ hw_mem) (transfer_isCycle hc hw_mem)⟩
  rcases eq_or_ne (runStack .nil w).1 .nil with hnil | hne
  · exact Or.inr ((isAcyclic_iff_runStack_eq_nil hg (by omega)).mpr hnil)
  · left; have hσ_ch := runStack_isChain (σ := (.nil : G.Walk v v)) (by simp) w
    have hg_le_σ := le_length_of_isChain_closed hg hσ_ch hne
    rcases runStack_counts (.nil : G.Walk v v) w with ⟨hbal, _, _⟩
    rw [Walk.length_nil, zero_add] at hbal
    rw [runStack_eq_reverse_append_of_count_D_eq_zero (.nil : G.Walk v v) w (by omega),
      Walk.append_nil] at hσ_ch hg_le_σ
    have hw_ch : List.IsChain (· ≠ ·) w.edges :=
      List.isChain_reverse.mp (Walk.edges_reverse w ▸ hσ_ch.imp fun _ _ ↦ Ne.symm)
    rw [Walk.length_reverse] at hg_le_σ
    exact isCycle_of_isChain_of_le_girth_add_one hg3 hg hw_ch (by omega) hlen

/-- Every closed walk of length $< \mathrm{egirth}(G)$ has an acyclic traversed-edge graph. -/
theorem closedWalk_isAcyclic_of_lt_egirth {V : Type*} {G : SimpleGraph V} {v : V}
    {w : G.Walk v v} (hlt : (w.length : ℕ∞) < G.egirth) : (walkEdgeGraph w).IsAcyclic := by
  classical
  exact isAcyclic_walkEdgeGraph_of_card_lt_egirth (lt_of_le_of_lt
    (Nat.cast_le.mpr ((List.toFinset_card_le w.edges).trans_eq w.length_edges)) hlt)

private def ballotWeight (k : ℕ) : ℕ → List DyckStep → ℕ
  | h, [] => if h = 0 then 1 else 0
  | 0, .U :: L => k * ballotWeight k 1 L
  | h + 1, .U :: L => (k - 1) * ballotWeight k (h + 2) L
  | 0, .D :: _ => 0
  | h + 1, .D :: L => ballotWeight k h L

private lemma dyckWord_toList_decomp {q : DyckWord} (hq : q ≠ 0) :
    q.toList = .U :: (q.insidePart.toList ++ (.D :: q.outsidePart.toList)) :=
  (congrArg DyckWord.toList (q.nest_insidePart_add_outsidePart hq).symm).trans
    (by change (.U :: (q.insidePart.toList ++ [.D])) ++ q.outsidePart.toList = _; simp)

private lemma ballotWeight_dyck_append (k : ℕ) (q : DyckWord) :
    ∀ (h : ℕ) (L₂ : List DyckStep), ballotWeight k (h + 1) (q.toList ++ L₂) =
      (k - 1) ^ q.semilength * ballotWeight k (h + 1) L₂ := by
  by_cases hq : q = 0
  · subst hq; intro h L₂; rw [DyckWord.toList_eq_nil.mpr rfl]; simp
  · intro h L₂; have hsemi := q.semilength_insidePart_add_semilength_outsidePart_add_one hq
    rw [dyckWord_toList_decomp hq]; simp only [List.cons_append, List.append_assoc]
    change (k - 1) * ballotWeight k (h + 2)
        (q.insidePart.toList ++ (.D :: (q.outsidePart.toList ++ L₂))) = _
    rw [ballotWeight_dyck_append k q.insidePart (h + 1) (.D :: (q.outsidePart.toList ++ L₂))]
    change (k - 1) * ((k - 1) ^ q.insidePart.semilength *
        ballotWeight k (h + 1) (q.outsidePart.toList ++ L₂)) = _
    rw [ballotWeight_dyck_append k q.outsidePart h L₂, ← hsemi, pow_add, pow_add, pow_one]; ring
termination_by q.semilength
decreasing_by exacts [q.semilength_insidePart_lt hq, q.semilength_outsidePart_lt hq]

private lemma ballotWeight_dyckWord (k : ℕ) (p : DyckWord) :
    ballotWeight k 0 p.toList =
      k ^ dyckZeroReturns p * (k - 1) ^ (p.semilength - dyckZeroReturns p) := by
  by_cases hp : p = 0
  · subst hp; simp [ballotWeight]
  · have hsemi := p.semilength_insidePart_add_semilength_outsidePart_add_one hp
    have hr_le := dyckZeroReturns_le_semilength p.outsidePart
    rw [dyckWord_toList_decomp hp, dyckZeroReturns_of_ne_zero hp]
    change k * ballotWeight k 1 (p.insidePart.toList ++ (.D :: p.outsidePart.toList)) = _
    rw [ballotWeight_dyck_append k p.insidePart 0 (.D :: p.outsidePart.toList)]
    change k * ((k - 1) ^ p.insidePart.semilength * ballotWeight k 0 p.outsidePart.toList) = _
    rw [ballotWeight_dyckWord k p.outsidePart,
      show p.semilength - (1 + dyckZeroReturns p.outsidePart) = p.insidePart.semilength +
        (p.outsidePart.semilength - dyckZeroReturns p.outsidePart) by omega,
      pow_add, pow_one, pow_add]; ring
termination_by p.semilength decreasing_by exact p.semilength_outsidePart_lt hp

private lemma card_filter_finsetWalkLength_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (u v : V)
    (P : G.Walk u v → Prop) [DecidablePred P] :
    ((G.finsetWalkLength (n + 1) u v).filter P).card =
      ∑ y : G.neighborSet u, ((G.finsetWalkLength n y.1 v).filter fun w' ↦
        P (.cons ((G.mem_neighborSet u y.1).mp y.2) w')).card := by
  let f : G.neighborSet u → Finset (G.Walk u v) := fun y ↦
    (G.finsetWalkLength n y.1 v).map ⟨fun p ↦ Walk.cons y.2 p, fun _ _ h ↦ by cases h; rfl⟩
  change (((Finset.univ : Finset (G.neighborSet u)).biUnion f).filter P).card = _
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [f, Finset.filter_map, Finset.card_map]; rfl
  · intro y₁ _ y₂ _ hne; exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hw₁).1
      obtain ⟨p₂, _, heq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hw₂).1
      have hsp := (List.cons.inj (congrArg Walk.support (heq : Walk.cons y₂.2 p₂ = _))).2
      rw [← p₂.cons_tail_support, ← p₁.cons_tail_support] at hsp
      exact hne (Subtype.ext (List.cons.inj hsp).1.symm)

private lemma card_filter_runStack_eq_ballotWeight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {v u : V} (σ : G.Walk u v) (L : List DyckStep) :
    ((G.finsetWalkLength L.length u v).filter fun w ↦ runStack σ w = (.nil, L)).card =
      ballotWeight k σ.length L := by
  induction L generalizing u σ with
  | nil => cases σ with
    | nil => simp [finsetWalkLength, Finset.filter_singleton, runStack, ballotWeight]
    | @cons _ p _ h_up σ' =>
      simp only [List.length_nil, Walk.length_cons, ballotWeight, Nat.succ_ne_zero, ↓reduceIte,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw hrun; have := G.mem_finsetWalkLength_iff.mp hw
      cases w with | nil => simp [runStack] at hrun | cons _ _ => simp at this
  | cons step L' ih =>
    simp only [List.length_cons]; rw [card_filter_finsetWalkLength_succ]
    have hsf : ∀ {u₁ u₂ : V} (σ₁ : G.Walk u₁ v) (σ₂ : G.Walk u₂ v) (s₁ : DyckStep)
        (f : G.Walk u₂ v → G.Walk u₁ v),
        (∀ w', runStack σ₁ (f w') = (let r := runStack σ₂ w'; (r.1, s₁ :: r.2))) →
        ((G.finsetWalkLength L'.length u₂ v).filter fun w' ↦
          runStack σ₁ (f w') = (.nil, step :: L')).card =
          if s₁ = step then ballotWeight k σ₂.length L' else 0 := by
      intro u₁ u₂ σ₁ σ₂ s₁ f hf; by_cases hs : s₁ = step
      · subst hs; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact (congrArg Finset.card (by ext w'; simp [hf w', Prod.ext_iff])).trans (ih σ₂)
      · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w' _ hrun; rw [hf w', Prod.mk.injEq, List.cons.injEq] at hrun; exact hs hrun.2.1
    cases σ with
    | nil =>
      simp_rw [fun y : G.neighborSet v ↦ hsf (.nil : G.Walk v v)
        (.cons ((G.mem_neighborSet v y.1).mp y.2).symm .nil) .U
        (fun w' ↦ Walk.cons ((G.mem_neighborSet v y.1).mp y.2) w') (fun _ ↦ by simp [runStack])]
      cases step <;> simp [Finset.sum_const, G.card_neighborSet_eq_degree, hreg v, ballotWeight]
    | @cons _ p _ h_up σ' =>
      let p₀ : G.neighborSet u := ⟨p, (G.mem_neighborSet u p).mpr h_up⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀),
        hsf (.cons h_up σ') σ' .D (fun w' ↦ Walk.cons h_up w') (fun _ ↦ by simp [runStack])]
      have ho : ∀ y ∈ (Finset.univ : Finset (G.neighborSet u)).erase p₀,
          ((G.finsetWalkLength L'.length y.1 v).filter fun w' ↦
            runStack (.cons h_up σ') (.cons ((G.mem_neighborSet u y.1).mp y.2) w') =
              (.nil, step :: L')).card =
            if DyckStep.U = step then ballotWeight k (σ'.length + 2) L' else 0 := fun y hy ↦
        have hne : y.1 ≠ p := fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h)
        hsf (.cons h_up σ') (.cons ((G.mem_neighborSet u y.1).mp y.2).symm (.cons h_up σ')) .U
          (fun w' ↦ Walk.cons ((G.mem_neighborSet u y.1).mp y.2) w')
          (fun _ ↦ by simp [runStack, hne])
      rw [Finset.sum_congr rfl ho]; dsimp only [p₀]
      cases step <;> simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        G.card_neighborSet_eq_degree, hreg u, ballotWeight]

/-- **Vertex-independence and polynomial formula**: when $g \ge 3$ and $g \le \mathrm{egirth}(G)$
in a $k$-regular graph, `acyclicClosedWalkCount G v ℓ = treeWalkCount ℓ k` ($\ell \le g+1$). -/
theorem acyclicClosedWalkCount_eq_treeWalkCount_of_le_egirth {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k g ℓ : ℕ} (hreg : G.IsRegularOfDegree k)
    (_hg3 : 3 ≤ g) (hg : (g : ℕ∞) ≤ G.egirth) (hℓ : ℓ ≤ g + 1) (v : V) :
    acyclicClosedWalkCount G v ℓ = treeWalkCount ℓ k := by classical
  rcases Nat.even_or_odd ℓ with ⟨s, rfl⟩ | hodd
  · rw [← two_mul] at hℓ ⊢
    rw [acyclicClosedWalkCount_eq_card_filter, treeWalkCount_two_mul_eq_sum]
    let W₀ := (G.finsetWalkLength (2 * s) v v).filter fun w ↦ (runStack .nil w).1 = .nil
    rw [show ((G.finsetWalkLength (2 * s) v v).filter fun w ↦ (walkEdgeGraph w).IsAcyclic) = W₀ by
      ext w; simp only [W₀, Finset.mem_filter]; exact and_congr_right fun hw ↦
        isAcyclic_iff_runStack_eq_nil hg ((G.mem_finsetWalkLength_iff.mp hw) ▸ (by omega))]
    let d₀ : {p : DyckWord // p.semilength = s} := Classical.choice (Fintype.card_pos_iff.mp
      (by rw [DyckWord.card_dyckWord_semilength_eq_catalan]; exact catalan_pos s))
    let toDyck : ∀ w ∈ W₀, {p : DyckWord // p.semilength = s} := fun w hw ↦
      have hm := Finset.mem_filter.mp hw; have hc := runStack_counts (.nil : G.Walk v v) w
      have hb : (runStack (.nil : G.Walk v v) w).2.count .U =
          (runStack (.nil : G.Walk v v) w).2.count .D := by
        have := hc.1; simp only [hm.2, Walk.length_nil, zero_add] at this; exact this
      ⟨⟨(runStack .nil w).2, hb, fun i ↦ by simpa using hc.2.2 i⟩, by
        have ht := hc.2.1; rw [G.mem_finsetWalkLength_iff.mp hm.1, hb] at ht
        change (runStack (.nil : G.Walk v v) w).2.count .U = s; omega⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ if hw : w ∈ W₀ then toDyck w hw else d₀)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hplen : p.1.toList.length = 2 * s := by rw [← DyckWord.two_mul_semilength_eq_length, p.2]
    rw [show (W₀.filter fun w ↦ (if hw : w ∈ W₀ then toDyck w hw else d₀) = p) =
        ((G.finsetWalkLength p.1.toList.length v v).filter
          fun w ↦ runStack (.nil : G.Walk v v) w = (.nil, p.1.toList)) by
        rw [hplen]; ext w; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hw, heq⟩ ↦ ?_, fun ⟨hw, hr⟩ ↦ ?_⟩
        · simp only [hw, ↓reduceDIte] at heq; exact ⟨(Finset.mem_filter.mp hw).1, Prod.ext
            (Finset.mem_filter.mp hw).2
            (congrArg (fun q : {p : DyckWord // p.semilength = s} ↦ q.1.toList) heq)⟩
        · have hw' : w ∈ W₀ := Finset.mem_filter.mpr ⟨hw, congrArg Prod.fst hr⟩
          refine ⟨hw', ?_⟩; simp only [hw', ↓reduceDIte]
          exact Subtype.ext (DyckWord.ext (congrArg Prod.snd hr)),
      card_filter_runStack_eq_ballotWeight hreg (.nil : G.Walk v v) p.1.toList,
      Walk.length_nil, ballotWeight_dyckWord, p.2]
  · rw [acyclicClosedWalkCount_odd G v hodd, treeWalkCount_odd hodd k]

/-- Specialization of `acyclicClosedWalkCount_eq_treeWalkCount_of_le_egirth` to `IsEGR`. -/
theorem IsEGR.acyclicClosedWalkCount_eq_treeWalkCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam ℓ : ℕ} (h : IsEGR G n k g lam) (hℓ : ℓ ≤ g + 1) (v : V) :
    acyclicClosedWalkCount G v ℓ = treeWalkCount ℓ k :=
  acyclicClosedWalkCount_eq_treeWalkCount_of_le_egirth h.2.1 h.three_le_girth
    (le_of_eq h.egirth_eq.symm) hℓ v

/-- Cycle walks of length $m$ at $v$ count $2 \cdot \mathrm{vertexCycleCount}(G, m, v)$. -/
theorem card_isCycle_closedWalks_at_vert {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (m : ℕ) :
    Nat.card {w : G.Walk v v // w.length = m ∧ w.IsCycle} = 2 * vertexCycleCount G m v := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let Wc := (G.finsetWalkLength m v v).filter Walk.IsCycle
  let Cv := (G.cyclesOfLength m).filter fun γ ↦ ∃ e ∈ γ.edges, v ∈ e
  rw [natCard_walk_filter_eq G v v m Walk.IsCycle, vertexCycleCount_eq_card_filter]
  change Wc.card = 2 * Cv.card
  let φ : G.Walk v v → Option (SimpleCycle G) :=
    fun w ↦ if hw : w.IsCycle then some (SimpleCycle.ofWalk w hw) else none
  let emb : SimpleCycle G ↪ Option (SimpleCycle G) := ⟨some, Option.some_injective _⟩
  have hmaps : ∀ w ∈ Wc, φ w ∈ Cv.map emb := fun w hw ↦ by
    have hwc := (Finset.mem_filter.mp hw).2
    have hlen := G.mem_finsetWalkLength_iff.mp (Finset.mem_filter.mp hw).1
    rw [Finset.mem_map]; refine ⟨SimpleCycle.ofWalk w hwc, ?_, by simp [φ, emb, hwc]⟩
    rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk]
    cases w with | nil => exact (hwc.ne_nil rfl).elim | @cons _ y _ _ _ => exact ⟨hlen, s(v, y),
      (SimpleCycle.mem_edges_ofWalk_iff _ hwc _).mpr (by simp), Sym2.mem_mk_left v y⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_map]
  have hfib2 : ∀ γ ∈ Cv, (Wc.filter fun w ↦ φ w = emb γ).card = 2 := fun γ hγ ↦ by
    obtain ⟨hlen_γ, e₀, he₀, hve₀⟩ := Finset.mem_filter.mp hγ
    rw [mem_cyclesOfLength] at hlen_γ; obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have hvc : v ∈ c.support := by
      rw [SimpleCycle.mem_edges_ofWalk_iff] at he₀
      induction e₀ using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hve₀ with rfl | rfl
        exacts [c.fst_mem_support_of_mem_edges he₀, c.snd_mem_support_of_mem_edges he₀]
    let c₀ : G.Walk v v := c.rotate v hvc; have hc₀ : c₀.IsCycle := hc.rotate hvc
    have hc₀_of : SimpleCycle.ofWalk c₀ hc₀ = SimpleCycle.ofWalk c hc :=
      SimpleCycle.ofWalk_rotate c hc hvc
    have hc₀_len : c₀.length = m := by
      rw [← SimpleCycle.length_ofWalk c₀ hc₀, hc₀_of]; exact hlen_γ
    have hpair : (Wc.filter fun w ↦ φ w = some (SimpleCycle.ofWalk c hc)) = {c₀, c₀.reverse} := by
      ext w; simp only [Wc, Finset.mem_filter, G.mem_finsetWalkLength_iff, Finset.mem_insert,
        Finset.mem_singleton]; refine ⟨fun ⟨⟨_, hwc⟩, hφ⟩ ↦ ?_, ?_⟩
      · simp only [φ, hwc, ↓reduceDIte, Option.some.injEq, ← hc₀_of] at hφ
        obtain ⟨_, hw_eq⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₀ hc₀ w hwc).mp hφ.symm
        simpa [Walk.rotate] using hw_eq
      · rintro (rfl | rfl)
        · exact ⟨⟨hc₀_len, hc₀⟩, by simp [φ, hc₀, hc₀_of]⟩
        · exact ⟨⟨by simp [hc₀_len], hc₀.reverse⟩, by
            simp [φ, hc₀.reverse, (SimpleCycle.ofWalk_reverse c₀ hc₀).trans hc₀_of]⟩
    have hne_rev : c₀ ≠ c₀.reverse :=
      fun heq ↦ hc₀.snd_ne_penultimate ((congrArg Walk.snd heq).trans (c₀.getVert_reverse 1))
    change (Wc.filter fun w ↦ φ w = some (SimpleCycle.ofWalk c hc)).card = 2
    rw [hpair, Finset.card_pair hne_rev]
  rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_vertexCycleCount_eq_mul_cycleCount_aux {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) : ∑ v : V, vertexCycleCount G m v = m * G.cycleCount m := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have htot := G.card_isCycle_closedWalks_eq_two_mul m
  rw [Nat.card_congr (⟨fun ⟨⟨u, w⟩, h⟩ ↦ ⟨u, ⟨w, h⟩⟩, fun ⟨u, ⟨w, h⟩⟩ ↦ ⟨⟨u, w⟩, h⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {x : Σ u : V, {w : G.Walk u u // w.length = m} // x.2.1.IsCycle} ≃
        Σ u : V, {w : {w : G.Walk u u // w.length = m} // w.1.IsCycle}),
    Nat.card_eq_fintype_card, Fintype.card_sigma] at htot
  have hfib : ∀ u : V, Fintype.card {w : {w : G.Walk u u // w.length = m} // w.1.IsCycle} =
      2 * vertexCycleCount G m u := fun u ↦ by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (⟨fun ⟨⟨w, hlen⟩, h⟩ ↦ ⟨w, hlen, h⟩,
      fun ⟨w, hlen, h⟩ ↦ ⟨⟨w, hlen⟩, h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {w : {w : G.Walk u u // w.length = m} // w.1.IsCycle} ≃
          {w : G.Walk u u // w.length = m ∧ w.IsCycle}), card_isCycle_closedWalks_at_vert]
  simp_rw [hfib, ← Finset.mul_sum] at htot
  exact Nat.eq_of_mul_eq_mul_left two_pos (htot.trans (mul_assoc 2 m (G.cycleCount m)))

/-- For $\ell \le g + 1$ in a $k$-regular graph of girth $\ge g \ge 3$, closed walks at $v$ count
`treeWalkCount ℓ k + 2 * vertexCycleCount G ℓ v`. -/
theorem card_closedWalks_eq_add_two_mul_vertexCycleCount_of_le_egirth {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k g ℓ : ℕ}
    (hreg : G.IsRegularOfDegree k) (hg3 : 3 ≤ g) (hg : (g : ℕ∞) ≤ G.egirth) (hℓ : ℓ ≤ g + 1)
    (v : V) :
    Fintype.card {w : G.Walk v v // w.length = ℓ} =
      treeWalkCount ℓ k + 2 * vertexCycleCount G ℓ v := by classical
  have hW : Fintype.card {w : G.Walk v v // w.length = ℓ} = (G.finsetWalkLength ℓ v v).card := by
    rw [← Nat.card_eq_fintype_card]; simpa using natCard_walk_filter_eq G v v ℓ (fun _ ↦ True)
  let Wa := (G.finsetWalkLength ℓ v v).filter fun w ↦ (walkEdgeGraph w).IsAcyclic
  let Wc := (G.finsetWalkLength ℓ v v).filter Walk.IsCycle
  have hunion : Wa ∪ Wc = G.finsetWalkLength ℓ v v := by
    ext w; simp only [Wa, Wc, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hw ↦
      (closedWalk_isCycle_or_isAcyclic_of_le_girth_add_one hg3 hg w
        ((G.mem_finsetWalkLength_iff.mp hw).le.trans hℓ)).1.symm.imp (⟨hw, ·⟩) (⟨hw, ·⟩)⟩
  have hdisj : Disjoint Wa Wc := Finset.disjoint_left.mpr fun w hwa hwc ↦
    (closedWalk_isCycle_or_isAcyclic_of_le_girth_add_one hg3 hg w
      ((G.mem_finsetWalkLength_iff.mp (Finset.mem_filter.mp hwa).1).le.trans hℓ)).2
      ⟨(Finset.mem_filter.mp hwc).2, (Finset.mem_filter.mp hwa).2⟩
  have hWa : Wa.card = treeWalkCount ℓ k := by
    have ha := acyclicClosedWalkCount_eq_treeWalkCount_of_le_egirth hreg hg3 hg hℓ v
    rw [acyclicClosedWalkCount_eq_card_filter] at ha
    exact (congrArg Finset.card (by ext w; simp [Wa])).trans ha
  have hWc : Wc.card = 2 * vertexCycleCount G ℓ v := by
    rw [← natCard_walk_filter_eq G v v ℓ Walk.IsCycle, card_isCycle_closedWalks_at_vert]
  rw [hW, ← hunion, Finset.card_union_of_disjoint hdisj, hWa, hWc]

section EGRMoments

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k g lam ℓ : ℕ}

/-- In $\mathrm{egr}(n, k, g, \lambda)$, for $\ell < g$, each vertex has $c(\ell, k)$ walks. -/
theorem IsEGR.card_closedWalks_lt_girth (h : IsEGR G n k g lam) (hℓ : ℓ < g) (v : V) :
    Fintype.card {w : G.Walk v v // w.length = ℓ} = treeWalkCount ℓ k := by
  rw [card_closedWalks_eq_add_two_mul_vertexCycleCount_of_le_egirth h.2.1 h.three_le_girth
    (le_of_eq h.egirth_eq.symm) (by omega)]
  have hv0 : vertexCycleCount G ℓ v = 0 := by
    rw [vertexCycleCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro γ hγ _; obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have := (mem_cyclesOfLength G ℓ (SimpleCycle.ofWalk c hc)).mp hγ
    rw [SimpleCycle.length_ofWalk] at this
    exact absurd (Nat.cast_le.mp (h.egirth_eq ▸ hc.egirth_le_length)) (by omega)
  rw [hv0, mul_zero, add_zero]

/-- Spectral moment $\sum_i \lambda_i^\ell = n c(\ell, k) + 2 \ell \mathrm{cycleCount}(G, \ell)$
for $\ell \le g + 1$. -/
theorem IsEGR.sum_adjEigenvalues_pow_le_girth_add_one (h : IsEGR G n k g lam) (hℓ : ℓ ≤ g + 1) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ =
      (n : ℝ) * (treeWalkCount ℓ k : ℝ) + 2 * (ℓ : ℝ) * (G.cycleCount ℓ : ℝ) := by
  rw [sum_adjEigenvalues_pow_eq_closedWalkCount]
  exact_mod_cast show ∑ v : V, Fintype.card {w : G.Walk v v // w.length = ℓ} =
      n * treeWalkCount ℓ k + 2 * ℓ * G.cycleCount ℓ by
    simp_rw [card_closedWalks_eq_add_two_mul_vertexCycleCount_of_le_egirth h.2.1 h.three_le_girth
      (le_of_eq h.egirth_eq.symm) hℓ]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, h.1, smul_eq_mul,
      ← Finset.mul_sum, sum_vertexCycleCount_eq_mul_cycleCount_aux, ← mul_assoc]

/-- Spectral moment $\sum_i \lambda_i^\ell = n \, c(\ell, k)$ for $\ell < g$. -/
theorem IsEGR.sum_adjEigenvalues_pow_lt_girth (h : IsEGR G n k g lam) (hℓ : ℓ < g) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ = (n : ℝ) * (treeWalkCount ℓ k : ℝ) := by
  rw [sum_adjEigenvalues_pow_eq_closedWalkCount]
  exact_mod_cast show ∑ v : V, Fintype.card {w : G.Walk v v // w.length = ℓ} =
      n * treeWalkCount ℓ k by
    simp_rw [h.card_closedWalks_lt_girth hℓ, Finset.sum_const, Finset.card_univ, h.1, smul_eq_mul]

/-- Spectral moment $\sum_i \lambda_i^g = n (c(g, k) + k \lambda)$ at length $\ell = g$. -/
theorem IsEGR.sum_adjEigenvalues_pow_girth (h : IsEGR G n k g lam) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ g =
      (n : ℝ) * ((treeWalkCount g k : ℝ) + (k : ℝ) * lam) := by
  rw [h.sum_adjEigenvalues_pow_le_girth_add_one (Nat.le_succ g),
    show 2 * (g : ℝ) * (G.cycleCount g : ℝ) = (n : ℝ) * k * lam from by
      exact_mod_cast h.two_mul_girth_mul_cycleCount_girth]; ring

/-- For odd girth $g$, $\sum_i \lambda_i^g = n k \lambda$. -/
theorem IsEGR.sum_adjEigenvalues_pow_girth_of_odd (h : IsEGR G n k g lam) (hg : Odd g) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ g = (n : ℝ) * k * lam := by
  rw [h.sum_adjEigenvalues_pow_girth, treeWalkCount_odd hg k, Nat.cast_zero, zero_add, mul_assoc]

/-- Spectral moment at $\ell = g + 1$:
$\sum_i \lambda_i^{g + 1} = n c(g + 1, k) + 2 (g + 1) \mathrm{cycleCount}(G, g + 1)$. -/
theorem IsEGR.sum_adjEigenvalues_pow_girth_add_one (h : IsEGR G n k g lam) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ (g + 1) =
      (n : ℝ) * (treeWalkCount (g + 1) k : ℝ) +
        2 * ((g + 1 : ℕ) : ℝ) * (G.cycleCount (g + 1) : ℝ) :=
  h.sum_adjEigenvalues_pow_le_girth_add_one le_rfl

/-- Vertex-sum form of the $(g + 1)$-st spectral moment of $\mathrm{egr}(n, k, g, \lambda)$. -/
theorem IsEGR.sum_adjEigenvalues_pow_girth_add_one_eq_sum_vertexCycleCount
    (h : IsEGR G n k g lam) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ (g + 1) =
      (n : ℝ) * (treeWalkCount (g + 1) k : ℝ) +
        2 * ∑ v : V, (vertexCycleCount G (g + 1) v : ℝ) := by
  rw [h.sum_adjEigenvalues_pow_girth_add_one, show ∑ v : V, (vertexCycleCount G (g + 1) v : ℝ) =
      ((g + 1 : ℕ) : ℝ) * (G.cycleCount (g + 1) : ℝ) from by
        exact_mod_cast sum_vertexCycleCount_eq_mul_cycleCount_aux G (g + 1), mul_assoc]

end EGRMoments

end StackReductionAndMoments

/-! ### 5. Even-Girth Spectral Order Lower Bounds -/

section EvenGirthSpectralBounds

/-- Positivity of $c(g, k) - c(g / 2, k)^2 + k \lambda$ for even $g$ when $k, \lambda \ge 1$. -/
theorem evenGirth_denom_pos {k g lam : ℕ} (hk : 1 ≤ k) (hlam : 1 ≤ lam) (hg : Even g) :
    0 < (treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam := by
  obtain ⟨s, rfl⟩ := hg; rw [← two_mul, Nat.mul_div_right s two_pos]
  have : (treeWalkCount s k : ℝ) ^ 2 ≤ (treeWalkCount (2 * s) k : ℝ) := by
    exact_mod_cast treeWalkCount_sq_le s k
  nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk, show (1 : ℝ) ≤ lam by exact_mod_cast hlam]

/-- Strict positivity of $c(g, k) + k \lambda$ when $k, \lambda \ge 1$. -/
theorem evenGirth_mod_two_denom_pos {k g lam : ℕ} (hk : 1 ≤ k) (hlam : 1 ≤ lam) :
    0 < (treeWalkCount g k : ℝ) + (k : ℝ) * lam := by
  nlinarith [show (0 : ℝ) ≤ treeWalkCount g k from Nat.cast_nonneg _,
    show (1 : ℝ) ≤ k by exact_mod_cast hk, show (1 : ℝ) ≤ lam by exact_mod_cast hlam]

private lemma evenGirth_quad_div_le {n k g lam : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hlam : 1 ≤ lam)
    (hg : Even g) (m : ℝ)
    (hcs : ((n : ℝ) * (treeWalkCount (g / 2) k : ℝ) - m * (k : ℝ) ^ (g / 2)) ^ 2 ≤
      ((n : ℝ) - m) * ((n : ℝ) * ((treeWalkCount g k : ℝ) + (k : ℝ) * lam) - m * (k : ℝ) ^ g)) :
    m * ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
        2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
      ((treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) ≤
        (n : ℝ) := by
  have hgs : g = 2 * (g / 2) := by obtain ⟨r, rfl⟩ := hg; omega
  have hpow : ((k : ℝ) ^ (g / 2)) ^ 2 = (k : ℝ) ^ g := by rw [← pow_mul, mul_comm, ← hgs]
  have hnum : 0 ≤ (n : ℝ) * ((n : ℝ) * ((treeWalkCount g k : ℝ) -
      (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) -
      m * ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
      2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2))) := by
    linear_combination hcs - m ^ 2 * hpow
  rw [div_le_iff₀ (evenGirth_denom_pos hk hlam hg)]
  linarith [nonneg_of_mul_nonneg_right hnum (by exact_mod_cast hn : (0 : ℝ) < n)]

section GraphBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}

/-- Unified even-girth spectral order lower bound for $\mathrm{egr}(n, k, g, \lambda)$. -/
theorem IsEGR.order_ge_spectral_even (h : IsEGR G n k g lam) (hg : Even g) :
    ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
        2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
      ((treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) ≤
        (n : ℝ) := by classical
  have := h.three_le_girth; have := h.girth_le_order; have := h.two_le_degree
  have hgs : g = 2 * (g / 2) := by obtain ⟨r, rfl⟩ := hg; omega
  have hcs := h.sq_sum_adjEigenvalues_pow_sub_le (g / 2)
  rw [← hgs, h.sum_adjEigenvalues_pow_lt_girth (by omega : g / 2 < g),
    h.sum_adjEigenvalues_pow_girth] at hcs
  simpa using evenGirth_quad_div_le (by omega) (by omega) h.one_le_lam hg 1 (by simpa using hcs)

/-- **Even-girth spectral lower bound ($g \equiv 0 \pmod 4$)** for `IsEGR`. -/
theorem IsEGR.order_ge_spectral_mod_four_zero (h : IsEGR G n k g lam) (hg4 : g % 4 = 0) :
    ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
        2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
      ((treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) ≤
        (n : ℝ) := h.order_ge_spectral_even (Nat.even_iff.mpr (by omega))

/-- Extremal-order form of `order_ge_spectral_mod_four_zero` for `IsExtremalEGR`. -/
theorem IsExtremalEGR.extremalOrder_ge_spectral_mod_four_zero (h : IsExtremalEGR G n k g lam)
    (hg4 : g % 4 = 0) :
    ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
        2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
      ((treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) ≤
        (extremalOrder k g lam : ℝ) :=
  h.extremalOrder_eq ▸ h.1.order_ge_spectral_mod_four_zero hg4

/-- **Bipartite even-girth spectral lower bound ($g \equiv 0 \pmod 4$)**. -/
theorem IsBipartiteEGR.order_ge_bipartite_spectral_mod_four_zero (h : IsBipartiteEGR G n k g lam)
    (hg4 : g % 4 = 0) :
    2 * ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
        2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
      ((treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) ≤
        (n : ℝ) := by classical
  have := h.2.three_le_girth; have := h.2.girth_le_order; have := h.2.two_le_degree
  have hgs : g = 2 * (g / 2) := by omega
  have hs_even : Even (g / 2) := ⟨g / 4, by omega⟩
  have hcs := h.sq_sum_adjEigenvalues_pow_sub_le (g / 2)
  rw [← hgs, h.2.sum_adjEigenvalues_pow_lt_girth (by omega : g / 2 < g),
    h.2.sum_adjEigenvalues_pow_girth, hs_even.neg_pow] at hcs
  exact evenGirth_quad_div_le (by omega) (by omega) h.2.one_le_lam (Nat.even_iff.mpr (by omega))
    2 (by convert hcs using 2; ring)

/-- Extremal-order form of `order_ge_bipartite_spectral_mod_four_zero`. -/
theorem IsExtremalBipartiteEGR.extremalBipartiteOrder_ge_spectral_mod_four_zero
    (h : IsExtremalBipartiteEGR G n k g lam) (hg4 : g % 4 = 0) :
    2 * ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
        2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
      ((treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) ≤
        (extremalBipartiteOrder k g lam : ℝ) :=
  h.extremalBipartiteOrder_eq ▸ h.1.order_ge_bipartite_spectral_mod_four_zero hg4

/-- **Even-girth spectral lower bound ($g \equiv 2 \pmod 4$)** for `IsEGR`. -/
theorem IsEGR.order_ge_spectral_mod_four_two (h : IsEGR G n k g lam) (hg2 : g % 4 = 2) :
    ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g) /
      ((treeWalkCount g k : ℝ) + (k : ℝ) * lam) ≤ (n : ℝ) := by
  have hev := h.order_ge_spectral_even (Nat.even_iff.mpr (by omega))
  have hodd : Odd (g / 2) := ⟨g / 4, by omega⟩
  rw [treeWalkCount_odd hodd k, Nat.cast_zero] at hev; convert hev using 2 <;> ring

/-- Extremal-order form of `order_ge_spectral_mod_four_two` for `IsExtremalEGR`. -/
theorem IsExtremalEGR.extremalOrder_ge_spectral_mod_four_two (h : IsExtremalEGR G n k g lam)
    (hg2 : g % 4 = 2) :
    ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g) /
      ((treeWalkCount g k : ℝ) + (k : ℝ) * lam) ≤ (extremalOrder k g lam : ℝ) :=
  h.extremalOrder_eq ▸ h.1.order_ge_spectral_mod_four_two hg2

/-- **Bipartite even-girth spectral lower bound ($g \equiv 2 \pmod 4$)**. -/
theorem IsBipartiteEGR.order_ge_bipartite_spectral_mod_four_two (h : IsBipartiteEGR G n k g lam)
    (hg2 : g % 4 = 2) :
    2 * (k : ℝ) ^ g / ((treeWalkCount g k : ℝ) + (k : ℝ) * lam) ≤ (n : ℝ) := by classical
  have := h.2.three_le_girth; have := h.2.girth_le_order; have := h.2.two_le_degree
  have hgs : g = 2 * (g / 2) := by omega
  have hs_odd : Odd (g / 2) := ⟨g / 4, by omega⟩
  have hcs := h.sq_sum_adjEigenvalues_pow_sub_le (g / 2)
  rw [← hgs, h.2.sum_adjEigenvalues_pow_lt_girth (by omega : g / 2 < g),
    h.2.sum_adjEigenvalues_pow_girth, treeWalkCount_odd hs_odd k, hs_odd.neg_pow] at hcs
  rw [show ((n : ℝ) * (0 : ℕ) - (k : ℝ) ^ (g / 2) - -(k : ℝ) ^ (g / 2)) ^ 2 = 0 by
    push_cast; ring] at hcs
  have hdiff := nonneg_of_mul_nonneg_right hcs
    (sub_pos.mpr (by exact_mod_cast (by omega : 2 < n) : (2 : ℝ) < n))
  rw [div_le_iff₀ (evenGirth_mod_two_denom_pos (k := k) (g := g) (lam := lam)
    (by omega) h.2.one_le_lam)]; linarith

/-- Extremal-order form of `order_ge_bipartite_spectral_mod_four_two`. -/
theorem IsExtremalBipartiteEGR.extremalBipartiteOrder_ge_spectral_mod_four_two
    (h : IsExtremalBipartiteEGR G n k g lam) (hg2 : g % 4 = 2) :
    2 * (k : ℝ) ^ g / ((treeWalkCount g k : ℝ) + (k : ℝ) * lam) ≤
      (extremalBipartiteOrder k g lam : ℝ) :=
  h.extremalBipartiteOrder_eq ▸ h.1.order_ge_bipartite_spectral_mod_four_two hg2

end GraphBounds

/-- Extremal-order form of the $g \equiv 0 \pmod 4$ spectral lower bound on $n(k, g, \lambda)$. -/
theorem extremalOrder_ge_spectral_mod_four_zero {k g lam : ℕ} (hg4 : g % 4 = 0)
    (h : ∃ n, ExistsEGR n k g lam) :
    ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
        2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
      ((treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) ≤
        (extremalOrder k g lam : ℝ) :=
  let ⟨_, _, hG⟩ := existsEGR_extremalOrder h; hG.order_ge_spectral_mod_four_zero hg4

/-- Extremal-order $g \equiv 0 \pmod 4$ spectral lower bound on $n_2(k, g, \lambda)$. -/
theorem extremalBipartiteOrder_ge_spectral_mod_four_zero {k g lam : ℕ} (hg4 : g % 4 = 0)
    (h : ∃ n, ExistsBipartiteEGR n k g lam) :
    2 * ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g -
        2 * (treeWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
      ((treeWalkCount g k : ℝ) - (treeWalkCount (g / 2) k : ℝ) ^ 2 + (k : ℝ) * lam) ≤
        (extremalBipartiteOrder k g lam : ℝ) :=
  let ⟨_, _, hG⟩ := existsBipartiteEGR_extremalBipartiteOrder h
  hG.order_ge_bipartite_spectral_mod_four_zero hg4

/-- Extremal-order form of the $g \equiv 2 \pmod 4$ spectral lower bound on $n(k, g, \lambda)$. -/
theorem extremalOrder_ge_spectral_mod_four_two {k g lam : ℕ} (hg2 : g % 4 = 2)
    (h : ∃ n, ExistsEGR n k g lam) :
    ((treeWalkCount g k : ℝ) + (k : ℝ) * lam + (k : ℝ) ^ g) /
      ((treeWalkCount g k : ℝ) + (k : ℝ) * lam) ≤ (extremalOrder k g lam : ℝ) :=
  let ⟨_, _, hG⟩ := existsEGR_extremalOrder h; hG.order_ge_spectral_mod_four_two hg2

/-- Extremal-order $g \equiv 2 \pmod 4$ spectral lower bound on $n_2(k, g, \lambda)$. -/
theorem extremalBipartiteOrder_ge_spectral_mod_four_two {k g lam : ℕ} (hg2 : g % 4 = 2)
    (h : ∃ n, ExistsBipartiteEGR n k g lam) :
    2 * (k : ℝ) ^ g / ((treeWalkCount g k : ℝ) + (k : ℝ) * lam) ≤
      (extremalBipartiteOrder k g lam : ℝ) :=
  let ⟨_, _, hG⟩ := existsBipartiteEGR_extremalBipartiteOrder h
  hG.order_ge_bipartite_spectral_mod_four_two hg2

end EvenGirthSpectralBounds

end Papers.arxiv_2305_17014
