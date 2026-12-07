module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Fang and Xiying Yuan,
   "Turán problems for linear forests and cliques", arXiv:2304.11645v2,
   https://arxiv.org/abs/2304.11645v2. Original paper copyright (c) 2023 Tao Fang and Xiying Yuan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11645.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sound Lower Bound and Disproof of Theorem 1.5 for `arXiv:2304.11645v2`

This module formalizes two results concerning Theorem 1.5 of Tao Fang and Xiying Yuan,
*"Turán problems for linear forests and cliques"* (`arXiv:2304.11645v2`), entirely under
standard Lean axioms:

1. **Sound Lower Bound (Section 3)**: Both extremal constructions from Section 3—the Turán graph
   with isolated vertices $T(s, r) \cup E_{n - s}$ (`turanIsolatedGraph`) and the join
   $T(\lfloor (s-1)/2 \rfloor, r - 1) \vee E_{n - \lfloor (s-1)/2 \rfloor}$
   (`turanJoinEmptyGraph`)—are $\{K_{r+1}, \mathcal{L}_{n,s}\}$-free, establishing
   `mainThm_lower_bound`.
2. **Disproof of Theorem 1.5**: For every even $s = 2m \ge 4$, $r \ge m + 1$, and
   $n \ge 2s + 1$, the graph $K_{m-1} \vee (K_2 \cup E_{n - m - 1})$ (`evenCounterexampleGraph`)
   is $\{K_{r+1}, \mathcal{L}_{n,2m}\}$-free and has strictly more edges than the claimed formula
   in Theorem 1.5 (`mainThm_counterexample_family`). The smallest instance $(n, r, s) = (9, 3, 4)$
   yields $9 \le \mathrm{ex}(9, \{K_4, \mathcal{L}_{9,4}\})$ versus the claimed value $8$,
   refuting Theorem 1.5 (`not_mainThm`, `not_mainThm_pos`) alongside a non-vacuity witness
   (`mainThm_hypotheses_nonvacuous`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2304_11645

section ClaimedBound

/-- The right-hand side formula claimed for $\mathrm{ex}(n, \{K_{r+1}, \mathcal{L}_{n,s}\})$ in
Theorem 1.5:
$\max\{e(T(s, r)),\, e(T(\lfloor (s-1)/2 \rfloor, r - 1)) +
(n - \lfloor (s-1)/2 \rfloor)\lfloor (s-1)/2 \rfloor\}$. -/
def mainThmClaimedBound (n r s : ℕ) : ℕ :=
  max (SimpleGraph.turanNumber s r)
    (SimpleGraph.turanNumber ((s - 1) / 2) (r - 1) +
      (n - (s - 1) / 2) * ((s - 1) / 2))

/-- Definitional unfolding of `mainThmClaimedBound`. -/
@[simp] theorem mainThmClaimedBound_def (n r s : ℕ) :
    mainThmClaimedBound n r s =
      max (SimpleGraph.turanNumber s r)
        (SimpleGraph.turanNumber ((s - 1) / 2) (r - 1) +
          (n - (s - 1) / 2) * ((s - 1) / 2)) := by
  rfl

end ClaimedBound

section PrivateHelpers

private lemma card_filter_lt_le (n k : ℕ) :
    (Finset.univ.filter (fun v : Fin n ↦ v.1 < k)).card ≤ k := by
  have hinj : ∀ a ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < k),
      ∀ b ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < k),
        a.1 = b.1 → a = b := fun _ _ _ _ h ↦ Fin.ext h
  have himg : (Finset.univ.filter (fun v : Fin n ↦ v.1 < k)).image Fin.val ⊆ Finset.range k := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [Finset.mem_filter] at hv
    exact Finset.mem_range.mpr hv.2
  calc
    (Finset.univ.filter (fun v : Fin n ↦ v.1 < k)).card
        = ((Finset.univ.filter (fun v : Fin n ↦ v.1 < k)).image Fin.val).card :=
      (Finset.card_image_of_injOn (fun a ha b hb h ↦ hinj a ha b hb h)).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card himg
    _ = k := Finset.card_range k

private lemma card_filter_incident_le_sum_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    [DecidablePred (fun e : Sym2 V ↦ ∃ v ∈ S, v ∈ e)] :
    (H.edgeFinset.filter (fun e ↦ ∃ v ∈ S, v ∈ e)).card ≤ ∑ v ∈ S, H.degree v := by
  classical
  have hsub : H.edgeFinset.filter (fun e ↦ ∃ v ∈ S, v ∈ e) ⊆
      S.biUnion (fun v ↦ H.incidenceFinset v) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨heH, v, hvS, hve⟩ := he
    rw [Finset.mem_biUnion]
    refine ⟨v, hvS, ?_⟩
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp heH, hve⟩
  calc
    (H.edgeFinset.filter (fun e ↦ ∃ v ∈ S, v ∈ e)).card
        ≤ (S.biUnion (fun v ↦ H.incidenceFinset v)).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (H.incidenceFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ S, H.degree v := by
      refine Finset.sum_congr rfl fun v _ ↦ SimpleGraph.card_incidenceFinset_eq_degree H v

private lemma card_cross_edges {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    [DecidablePred (fun e : Sym2 (Fin n) ↦ (∃ u ∈ e, u.1 < k) ∧ (∃ v ∈ e, k ≤ v.1))]
    (hcross : ∀ u v : Fin n,
      (u.1 < k ∧ k ≤ v.1) ∨ (k ≤ u.1 ∧ v.1 < k) → G.Adj u v) :
    (G.edgeFinset.filter (fun e ↦
      (∃ u ∈ e, u.1 < k) ∧ (∃ v ∈ e, k ≤ v.1))).card = (n - k) * k := by
  have hcard : (Finset.univ : Finset (Fin (n - k) × Fin k)).card = (n - k) * k := by
    simp [Fintype.card_prod]
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun (p : Fin (n - k) × Fin k) _ ↦ s(⟨p.1.1 + k, by omega⟩, ⟨p.2.1, by omega⟩))
    ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨hcross _ _ (Or.inr ⟨by simp, p.2.2⟩), ?_, ?_⟩
    · exact ⟨⟨p.2.1, by omega⟩, Sym2.mem_mk_right _ _, p.2.2⟩
    · exact ⟨⟨p.1.1 + k, by omega⟩, Sym2.mem_mk_left _ _, by simp⟩
  · intro p₁ _ p₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have h1' : p₁.1.1 = p₂.1.1 := by
        have := congrArg Fin.val h1
        dsimp at this
        omega
      have h2' : p₁.2.1 = p₂.2.1 := by
        have := congrArg Fin.val h2
        simpa using this
      exact Prod.ext (Fin.ext h1') (Fin.ext h2')
    · have h1' := congrArg Fin.val h1
      dsimp at h1'
      omega
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, ⟨x, hx, hxk⟩, ⟨y, hy, hky⟩⟩ := he
      simp only [Sym2.mem_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · omega
      · refine ⟨(⟨y.1 - k, by omega⟩, ⟨x.1, hxk⟩), Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap]
        congr 1; exact Fin.ext (by dsimp; omega)
      · refine ⟨(⟨y.1 - k, by omega⟩, ⟨x.1, hxk⟩), Finset.mem_univ _, ?_⟩
        congr 1; exact Fin.ext (by dsimp; omega)
      · omega

private lemma turanNumber_zero_left (r : ℕ) : SimpleGraph.turanNumber 0 r = 0 := by
  change (SimpleGraph.turanGraph 0 r).edgeFinset.card = 0
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e
  induction e using Sym2.ind with
  | _ u _ => exact Fin.elim0 u

private lemma turanNumber_le_choose_two (m r : ℕ) :
    SimpleGraph.turanNumber m r ≤ m.choose 2 := by
  classical
  change (SimpleGraph.turanGraph m r).edgeFinset.card ≤ m.choose 2
  have hsub : (SimpleGraph.turanGraph m r).edgeFinset ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono le_top he
  calc
    (SimpleGraph.turanGraph m r).edgeFinset.card
        ≤ (⊤ : SimpleGraph (Fin m)).edgeFinset.card := Finset.card_le_card hsub
    _ = (Fintype.card (Fin m)).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
    _ = m.choose 2 := by rw [Fintype.card_fin]

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  obtain ⟨t, ht⟩ := Nat.even_mul_pred_self k
  omega

end PrivateHelpers

section LowerBoundConstructions

/-- First extremal construction from Section 3: the Turán graph $T(s, r)$ placed on vertices
`{v : Fin n | v.1 < s}` together with `n - s` isolated vertices. -/
def turanIsolatedGraph (n r s : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 < s ∧ v.1 < s ∧ u.1 % r ≠ v.1 % r
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

/-- Decidable adjacency for `turanIsolatedGraph`. -/
instance instDecidableRelTuranIsolatedGraph (n r s : ℕ) :
    DecidableRel (turanIsolatedGraph n r s).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 < s ∧ v.1 < s ∧ u.1 % r ≠ v.1 % r))

/-- Adjacency characterization of `turanIsolatedGraph`. -/
@[simp] theorem turanIsolatedGraph_adj (n r s : ℕ) (u v : Fin n) :
    (turanIsolatedGraph n r s).Adj u v ↔ u.1 < s ∧ v.1 < s ∧ u.1 % r ≠ v.1 % r := by
  rfl

/-- `turanIsolatedGraph n r s` is `(r + 1)`-clique-free whenever `1 ≤ r`. -/
theorem turanIsolatedGraph_cliqueFree {n r s : ℕ} (hr : 1 ≤ r) :
    (turanIsolatedGraph n r s).CliqueFree (r + 1) := by
  have hc : (turanIsolatedGraph n r s).Colorable r := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ ⟨v.1 % r, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro u v hadj heq
    rw [turanIsolatedGraph_adj] at hadj
    exact hadj.2.2 (congrArg Fin.val heq)
  exact hc.cliqueFree (Nat.lt_succ_self r)

/-- `turanIsolatedGraph n r s` is $\mathcal{L}_{n,s}$-free whenever `1 ≤ s`. -/
theorem turanIsolatedGraph_linearForestFree {n r s : ℕ} (hs : 1 ≤ s) :
    LinearForestFree n s (turanIsolatedGraph n r s) := by
  classical
  rw [linearForestFree_fin_iff]
  intro H _ hHG hHlf
  by_cases hn : n = 0
  · subst hn
    have hemp : H.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    rw [hemp, Finset.card_empty]
    omega
  · let S : Set (Fin n) := {v : Fin n | v.1 < s}
    have hne : Nonempty S := ⟨⟨⟨0, by omega⟩, by change 0 < s; omega⟩⟩
    have hacyc : H.IsAcyclic := (isLinearForest_iff_isAcyclic_and_degree_le_two H).mp hHlf |>.1
    have hind : (H.induce S).IsAcyclic := hacyc.induce S
    have hbound : (H.induce S).edgeSet.ncard + 1 ≤ Nat.card S :=
      hind.ncard_edgeSet_add_one_le_card
    have hcardS : Nat.card S ≤ s := by
      have hfin : S = ↑(Finset.univ.filter (fun v : Fin n ↦ v.1 < s)) := by
        ext v
        simp [S]
      rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact card_filter_lt_le n s
    have hsub : H.edgeSet ⊆ Sym2.map Subtype.val '' (H.induce S).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        have hadjG : (turanIsolatedGraph n r s).Adj u v := hHG he
        rw [turanIsolatedGraph_adj] at hadjG
        refine ⟨s(⟨u, hadjG.1⟩, ⟨v, hadjG.2.1⟩), he, rfl⟩
    have hedge : H.edgeFinset.card ≤ (H.induce S).edgeSet.ncard := by
      calc
        H.edgeFinset.card = H.edgeSet.ncard := by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        _ ≤ (Sym2.map Subtype.val '' (H.induce S).edgeSet).ncard :=
          Set.ncard_le_ncard hsub
        _ ≤ (H.induce S).edgeSet.ncard := Set.ncard_image_le
    omega

/-- Edge count of `turanIsolatedGraph n r s`: equals `turanNumber s r` whenever `s ≤ n`. -/
theorem turanIsolatedGraph_card_edgeFinset {n r s : ℕ} (hs : s ≤ n) :
    (turanIsolatedGraph n r s).edgeFinset.card = SimpleGraph.turanNumber s r := by
  change (turanIsolatedGraph n r s).edgeFinset.card = (SimpleGraph.turanGraph s r).edgeFinset.card
  symm
  let f : Fin s ↪ Fin n := Fin.castLEEmb hs
  refine Finset.card_bij (fun e _ ↦ Sym2.map f e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.turanGraph_adj] at he
      change (turanIsolatedGraph n r s).Adj (f u) (f v)
      rw [turanIsolatedGraph_adj]
      exact ⟨u.2, v.2, he⟩
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective f.injective heq
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, turanIsolatedGraph_adj] at he
      refine ⟨s(⟨u.1, he.1⟩, ⟨v.1, he.2.1⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.turanGraph_adj]
      exact he.2.2

/-- Second extremal construction from Section 3: the join $T(k, r - 1) \vee E_{n - k}$ on `Fin n`,
with the Turán graph $T(k, r - 1)$ on `{v | v.1 < k}` joined completely to the independent set
`{v | k ≤ v.1}`. -/
def turanJoinEmptyGraph (n r k : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.1 < k ∧ v.1 < k ∧ u.1 % (r - 1) ≠ v.1 % (r - 1)) ∨
    (u.1 < k ∧ k ≤ v.1) ∨
    (k ≤ u.1 ∧ v.1 < k)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hmod⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hv, hu, hmod.symm⟩
    · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hmod⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hmod rfl
    · omega
    · omega⟩

/-- Decidable adjacency for `turanJoinEmptyGraph`. -/
instance instDecidableRelTuranJoinEmptyGraph (n r k : ℕ) :
    DecidableRel (turanJoinEmptyGraph n r k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 < k ∧ v.1 < k ∧ u.1 % (r - 1) ≠ v.1 % (r - 1)) ∨
      (u.1 < k ∧ k ≤ v.1) ∨ (k ≤ u.1 ∧ v.1 < k)))

/-- Adjacency characterization of `turanJoinEmptyGraph`. -/
@[simp] theorem turanJoinEmptyGraph_adj (n r k : ℕ) (u v : Fin n) :
    (turanJoinEmptyGraph n r k).Adj u v ↔
      (u.1 < k ∧ v.1 < k ∧ u.1 % (r - 1) ≠ v.1 % (r - 1)) ∨
      (u.1 < k ∧ k ≤ v.1) ∨
      (k ≤ u.1 ∧ v.1 < k) := by
  rfl

/-- `turanJoinEmptyGraph n r k` is `(r + 1)`-clique-free whenever `2 ≤ r`. -/
theorem turanJoinEmptyGraph_cliqueFree {n r k : ℕ} (hr : 2 ≤ r) :
    (turanJoinEmptyGraph n r k).CliqueFree (r + 1) := by
  have hc : (turanJoinEmptyGraph n r k).Colorable r := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ if v.1 < k then
          ⟨v.1 % (r - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
        else ⟨r - 1, by omega⟩) ?_⟩
    intro u v hadj heq
    rw [turanJoinEmptyGraph_adj] at hadj
    have hval := congrArg Fin.val heq
    rcases hadj with ⟨hu, hv, hmod⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp only [hu, hv, ↓reduceIte] at hval
      exact hmod hval
    · have hnv : ¬ v.1 < k := by omega
      simp only [hu, hnv, ↓reduceIte] at hval
      have hlt : u.1 % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
      omega
    · have hnu : ¬ u.1 < k := by omega
      simp only [hnu, hv, ↓reduceIte] at hval
      have hlt : v.1 % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
      omega
  exact hc.cliqueFree (Nat.lt_succ_self r)

/-- `turanJoinEmptyGraph n r ((s - 1) / 2)` is $\mathcal{L}_{n,s}$-free whenever `1 ≤ s`. -/
theorem turanJoinEmptyGraph_linearForestFree {n r s : ℕ} (hs : 1 ≤ s) :
    LinearForestFree n s (turanJoinEmptyGraph n r ((s - 1) / 2)) := by
  rw [linearForestFree_fin_iff]
  intro H _ hHG hHlf
  let k := (s - 1) / 2
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.1 < k)
  have hdeg : ∀ v : Fin n, H.degree v ≤ 2 :=
    (isLinearForest_iff_isAcyclic_and_degree_le_two H).mp hHlf |>.2
  have hall : H.edgeFinset.filter (fun e ↦ ∃ v ∈ S, v ∈ e) = H.edgeFinset := by
    rw [Finset.filter_eq_self]
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hadj : (turanJoinEmptyGraph n r k).Adj u v := hHG he
      rw [turanJoinEmptyGraph_adj] at hadj
      rcases hadj with ⟨hu, _, _⟩ | ⟨hu, _⟩ | ⟨_, hv⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Sym2.mem_mk_left _ _⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Sym2.mem_mk_left _ _⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Sym2.mem_mk_right _ _⟩
  have hle1 : H.edgeFinset.card ≤ ∑ v ∈ S, H.degree v := by
    rw [← hall]
    exact card_filter_incident_le_sum_degree H S
  have hle2 : ∑ v ∈ S, H.degree v ≤ 2 * S.card := by
    calc
      ∑ v ∈ S, H.degree v ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * S.card := Nat.mul_comm _ _
  have hS : S.card ≤ k := card_filter_lt_le n k
  omega

/-- Edge count of `turanJoinEmptyGraph n r k`: equals `turanNumber k (r - 1) + (n - k) * k`
whenever `k ≤ n`. -/
theorem turanJoinEmptyGraph_card_edgeFinset {n r k : ℕ} (hk : k ≤ n) :
    (turanJoinEmptyGraph n r k).edgeFinset.card =
      SimpleGraph.turanNumber k (r - 1) + (n - k) * k := by
  classical
  let G := turanJoinEmptyGraph n r k
  have hpart :
      (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v.1 < k)).card +
      (G.edgeFinset.filter (fun e ↦ ¬ ∀ v ∈ e, v.1 < k)).card = G.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  rw [← hpart]
  congr 1
  · change (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v.1 < k)).card =
      (SimpleGraph.turanGraph k (r - 1)).edgeFinset.card
    symm
    let f : Fin k ↪ Fin n := Fin.castLEEmb hk
    refine Finset.card_bij (fun e _ ↦ Sym2.map f e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.turanGraph_adj] at he
        refine ⟨?_, ?_⟩
        · change (turanJoinEmptyGraph n r k).Adj (f u) (f v)
          rw [turanJoinEmptyGraph_adj]
          exact Or.inl ⟨u.2, v.2, he⟩
        · intro w hw
          change w ∈ s(f u, f v) at hw
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact u.2
          · exact v.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective f.injective heq
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, turanJoinEmptyGraph_adj] at he
        have hu : u.1 < k := he.2 u (Sym2.mem_mk_left _ _)
        have hv : v.1 < k := he.2 v (Sym2.mem_mk_right _ _)
        have hmod : u.1 % (r - 1) ≠ v.1 % (r - 1) := by
          rcases he.1 with ⟨_, _, hmod⟩ | ⟨_, hge⟩ | ⟨hge, _⟩
          · exact hmod
          · omega
          · omega
        refine ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.turanGraph_adj]
        exact hmod
  · have hcross_eq :
        G.edgeFinset.filter (fun e ↦ ¬ ∀ v ∈ e, v.1 < k) =
        G.edgeFinset.filter (fun e ↦ (∃ u ∈ e, u.1 < k) ∧ (∃ v ∈ e, k ≤ v.1)) := by
      ext e
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, turanJoinEmptyGraph_adj] at he
        constructor
        · intro hnot
          have hge : k ≤ u.1 ∨ k ≤ v.1 := by
            by_contra h
            push Not at h
            apply hnot
            intro w hw
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> omega
          rcases he with ⟨hu, hv, _⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · omega
          · exact ⟨⟨u, Sym2.mem_mk_left _ _, hu⟩, ⟨v, Sym2.mem_mk_right _ _, hv⟩⟩
          · exact ⟨⟨v, Sym2.mem_mk_right _ _, hv⟩, ⟨u, Sym2.mem_mk_left _ _, hu⟩⟩
        · rintro ⟨_, ⟨w, hw, hwk⟩⟩ hall
          have := hall w hw
          omega
    rw [hcross_eq]
    exact card_cross_edges hk G (fun u v h ↦ by
      rw [turanJoinEmptyGraph_adj]
      rcases h with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2))

/-- **Sound lower bound from Section 3**: for all `n, r, s : ℕ` with `2 * s ≤ n` and `2 ≤ r`,
`mainThmClaimedBound n r s ≤ exCliqueLinearForest n r s`. -/
theorem mainThm_lower_bound {n r s : ℕ} (hn : 2 * s ≤ n) (hr : 2 ≤ r) :
    mainThmClaimedBound n r s ≤ exCliqueLinearForest n r s := by
  by_cases hs : s = 0
  · subst hs
    rw [mainThmClaimedBound_def]
    simp [turanNumber_zero_left]
  · have hs1 : 1 ≤ s := by omega
    rw [mainThmClaimedBound_def]
    refine max_le ?_ ?_
    · rw [← turanIsolatedGraph_card_edgeFinset (n := n) (r := r) (by omega)]
      exact card_edgeFinset_le_exCliqueLinearForest
        (cliqueLinearForestFree_iff _ _ _ _ |>.mpr
          ⟨turanIsolatedGraph_cliqueFree (by omega), turanIsolatedGraph_linearForestFree hs1⟩)
    · rw [← turanJoinEmptyGraph_card_edgeFinset (n := n) (r := r) (k := (s - 1) / 2) (by omega)]
      exact card_edgeFinset_le_exCliqueLinearForest
        (cliqueLinearForestFree_iff _ _ _ _ |>.mpr
          ⟨turanJoinEmptyGraph_cliqueFree hr, turanJoinEmptyGraph_linearForestFree hs1⟩)

end LowerBoundConstructions

section TheoremRefutation

/-- Counterexample graph $K_{m - 1} \vee (K_2 \cup E_{n - m - 1})$ on `Fin n` for even $s = 2m$:
vertices `< m - 1` form a clique joined to all other vertices, and the vertices `m - 1` and `m`
are joined by one additional edge. -/
def evenCounterexampleGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ (u.1 < m - 1 ∨ v.1 < m - 1 ∨
      (u.1 = m - 1 ∧ v.1 = m) ∨ (u.1 = m ∧ v.1 = m - 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `evenCounterexampleGraph`. -/
instance instDecidableRelEvenCounterexampleGraph (n m : ℕ) :
    DecidableRel (evenCounterexampleGraph n m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (u ≠ v ∧ (u.1 < m - 1 ∨ v.1 < m - 1 ∨
      (u.1 = m - 1 ∧ v.1 = m) ∨ (u.1 = m ∧ v.1 = m - 1))))

/-- Adjacency characterization of `evenCounterexampleGraph`. -/
@[simp] theorem evenCounterexampleGraph_adj (n m : ℕ) (u v : Fin n) :
    (evenCounterexampleGraph n m).Adj u v ↔
      u ≠ v ∧ (u.1 < m - 1 ∨ v.1 < m - 1 ∨
        (u.1 = m - 1 ∧ v.1 = m) ∨ (u.1 = m ∧ v.1 = m - 1)) := by
  rfl

/-- `evenCounterexampleGraph n m` is `(r + 1)`-clique-free whenever `2 ≤ m` and `m + 1 ≤ r`. -/
theorem evenCounterexampleGraph_cliqueFree {n r m : ℕ} (hm : 2 ≤ m) (hr : m + 1 ≤ r) :
    (evenCounterexampleGraph n m).CliqueFree (r + 1) := by
  have hc : (evenCounterexampleGraph n m).Colorable (m + 1) := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ if h : v.1 ≤ m then ⟨v.1, by omega⟩ else ⟨m - 1, by omega⟩) ?_⟩
    intro u v hadj heq
    rw [evenCounterexampleGraph_adj] at hadj
    have hval := congrArg Fin.val heq
    obtain ⟨hne, hdisj⟩ := hadj
    have hneval : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
    by_cases hu : u.1 ≤ m <;> by_cases hv : v.1 ≤ m
    · simp only [hu, hv, ↓reduceDIte] at hval
      exact hneval hval
    · simp only [hu, hv, ↓reduceDIte] at hval
      rcases hdisj with h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · simp only [hu, hv, ↓reduceDIte] at hval
      rcases hdisj with h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rcases hdisj with h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact hc.cliqueFree (by omega)

/-- `evenCounterexampleGraph n m` is $\mathcal{L}_{n, 2m}$-free whenever `2 ≤ m`. -/
theorem evenCounterexampleGraph_linearForestFree {n m : ℕ} (hm : 2 ≤ m) :
    LinearForestFree n (2 * m) (evenCounterexampleGraph n m) := by
  rw [linearForestFree_fin_iff]
  intro H _ hHG hHlf
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.1 < m - 1)
  have hdeg : ∀ v : Fin n, H.degree v ≤ 2 :=
    (isLinearForest_iff_isAcyclic_and_degree_le_two H).mp hHlf |>.2
  have hsum : ∑ v ∈ S, H.degree v ≤ 2 * (m - 1) := by
    calc
      ∑ v ∈ S, H.degree v ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * S.card := Nat.mul_comm _ _
      _ ≤ 2 * (m - 1) := Nat.mul_le_mul_left 2 (card_filter_lt_le n (m - 1))
  by_cases hn : m + 1 ≤ n
  · let e₀ : Sym2 (Fin n) := s(⟨m - 1, by omega⟩, ⟨m, by omega⟩)
    have hsub : H.edgeFinset ⊆
        (H.edgeFinset.filter (fun e ↦ ∃ v ∈ S, v ∈ e)) ∪ {e₀} := by
      intro e he
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      have heG : e ∈ (evenCounterexampleGraph n m).edgeSet :=
        SimpleGraph.edgeSet_mono hHG (SimpleGraph.mem_edgeFinset.mp he)
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, evenCounterexampleGraph_adj] at heG
        obtain ⟨_, hdisj⟩ := heG
        rcases hdisj with hu | hv | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨he, u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            Sym2.mem_mk_left _ _⟩
        · exact Or.inl ⟨he, v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
            Sym2.mem_mk_right _ _⟩
        · refine Or.inr ?_
          congr 1 <;> exact Fin.ext (by assumption)
        · refine Or.inr ?_
          rw [Sym2.eq_swap]
          congr 1 <;> exact Fin.ext (by assumption)
    have hcard : H.edgeFinset.card ≤ (H.edgeFinset.filter (fun e ↦ ∃ v ∈ S, v ∈ e)).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hinc := card_filter_incident_le_sum_degree H S
    omega
  · have hall : H.edgeFinset.filter (fun e ↦ ∃ v ∈ S, v ∈ e) = H.edgeFinset := by
      rw [Finset.filter_eq_self]
      intro e he
      have heG : e ∈ (evenCounterexampleGraph n m).edgeSet :=
        SimpleGraph.edgeSet_mono hHG (SimpleGraph.mem_edgeFinset.mp he)
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, evenCounterexampleGraph_adj] at heG
        obtain ⟨_, hdisj⟩ := heG
        rcases hdisj with hu | hv | ⟨_, hv⟩ | ⟨hu, _⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Sym2.mem_mk_left _ _⟩
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Sym2.mem_mk_right _ _⟩
        · omega
        · omega
    have hinc : H.edgeFinset.card ≤ ∑ v ∈ S, H.degree v := by
      rw [← hall]
      exact card_filter_incident_le_sum_degree H S
    omega

/-- Edge count of `evenCounterexampleGraph n m`: equals
`(m - 1).choose 2 + (m - 1) * (n - (m - 1)) + 1` whenever `2 ≤ m` and `m + 1 ≤ n`. -/
theorem evenCounterexampleGraph_card_edgeFinset {n m : ℕ} (hm : 2 ≤ m) (hn : m + 1 ≤ n) :
    (evenCounterexampleGraph n m).edgeFinset.card =
      (m - 1).choose 2 + (m - 1) * (n - (m - 1)) + 1 := by
  classical
  let k := m - 1
  let G := evenCounterexampleGraph n m
  have hk : k ≤ n := by omega
  let E₁ := G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v.1 < k)
  let E₂ := G.edgeFinset.filter (fun e ↦ (∃ u ∈ e, u.1 < k) ∧ (∃ v ∈ e, k ≤ v.1))
  let E₃ := G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, k ≤ v.1)
  have hpart1 : E₁.card + (G.edgeFinset.filter (fun e ↦ ¬ ∀ v ∈ e, v.1 < k)).card =
      G.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hpart2 :
      (G.edgeFinset.filter (fun e ↦ ¬ ∀ v ∈ e, v.1 < k)) = E₂ ∪ E₃ := by
    ext e
    simp only [E₂, E₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨he, hnot⟩
      have hex : ∃ v ∈ e, k ≤ v.1 := by
        by_contra h
        push Not at h
        exact hnot h
      by_cases hlt : ∃ u ∈ e, u.1 < k
      · exact Or.inl ⟨he, hlt, hex⟩
      · refine Or.inr ⟨he, fun v hv ↦ ?_⟩
        by_contra hvk
        exact hlt ⟨v, hv, by omega⟩
    · rintro (⟨he, _, ⟨v, hv, hvk⟩⟩ | ⟨he, hall⟩)
      · exact ⟨he, fun h ↦ by have := h v hv; omega⟩
      · refine ⟨he, fun h ↦ ?_⟩
        induction e using Sym2.ind with
        | _ u _ =>
          have h1 := h u (Sym2.mem_mk_left _ _)
          have h2 := hall u (Sym2.mem_mk_left _ _)
          omega
  have hdisj : Disjoint E₂ E₃ := by
    rw [Finset.disjoint_left]
    intro e he₂ he₃
    rw [Finset.mem_filter] at he₂ he₃
    obtain ⟨_, ⟨u, hu, huk⟩, _⟩ := he₂
    have := he₃.2 u hu
    omega
  have hE₁ : E₁.card = k.choose 2 := by
    have htop : (⊤ : SimpleGraph (Fin k)).edgeFinset.card = k.choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rw [← htop]
    symm
    let f : Fin k ↪ Fin n := Fin.castLEEmb hk
    refine Finset.card_bij (fun e _ ↦ Sym2.map f e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        have huv : u ≠ v := he
        refine ⟨?_, ?_⟩
        · change (evenCounterexampleGraph n m).Adj (f u) (f v)
          rw [evenCounterexampleGraph_adj]
          exact ⟨fun h ↦ huv (f.injective h), Or.inl u.2⟩
        · intro w hw
          change w ∈ s(f u, f v) at hw
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact u.2
          · exact v.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective f.injective heq
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, evenCounterexampleGraph_adj] at he
        have hu : u.1 < k := he.2 u (Sym2.mem_mk_left _ _)
        have hv : v.1 < k := he.2 v (Sym2.mem_mk_right _ _)
        refine ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        change (⟨u.1, hu⟩ : Fin k) ≠ ⟨v.1, hv⟩
        intro heq
        exact he.1.1 (Fin.ext (by simpa using congrArg Fin.val heq))
  have hE₂ : E₂.card = k * (n - k) := by
    rw [Nat.mul_comm]
    exact card_cross_edges hk G (fun u v h ↦ by
      rw [evenCounterexampleGraph_adj]
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨fun heq ↦ by subst heq; omega, Or.inl hu⟩
      · exact ⟨fun heq ↦ by subst heq; omega, Or.inr (Or.inl hv)⟩)
  have hE₃ : E₃.card = 1 := by
    have hsing : E₃ = {s(⟨m - 1, by omega⟩, ⟨m, by omega⟩)} := by
      ext e
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, evenCounterexampleGraph_adj]
        constructor
        · rintro ⟨⟨_, hdisj⟩, hall⟩
          have hu : k ≤ u.1 := hall u (Sym2.mem_mk_left _ _)
          have hv : k ≤ v.1 := hall v (Sym2.mem_mk_right _ _)
          rcases hdisj with h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · omega
          · congr 1 <;> exact Fin.ext (by assumption)
          · rw [Sym2.eq_swap]
            congr 1 <;> exact Fin.ext (by assumption)
        · intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
              Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, fun w hw ↦ ?_⟩
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> dsimp [k] <;> omega
          · refine ⟨⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
              Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, fun w hw ↦ ?_⟩
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> dsimp [k] <;> omega
    rw [hsing, Finset.card_singleton]
  rw [← hpart1, hpart2, Finset.card_union_of_disjoint hdisj, hE₁, hE₂, hE₃]
  dsimp only [k]
  omega

/-- Infinite counterexample family to Theorem 1.5: for every `m ≥ 2`, `r ≥ m + 1`, and
`n ≥ 4m + 1`, the claimed bound for `s = 2m` is strictly smaller than
`exCliqueLinearForest n r (2 * m)`. -/
theorem mainThm_counterexample_family {n r m : ℕ} (hm : 2 ≤ m) (hr : m + 1 ≤ r)
    (hn : 2 * (2 * m) + 1 ≤ n) :
    mainThmClaimedBound n r (2 * m) < exCliqueLinearForest n r (2 * m) := by
  have hfree : CliqueLinearForestFree n r (2 * m) (evenCounterexampleGraph n m) :=
    cliqueLinearForestFree_iff _ _ _ _ |>.mpr
      ⟨evenCounterexampleGraph_cliqueFree hm hr, evenCounterexampleGraph_linearForestFree hm⟩
  refine lt_exCliqueLinearForest_of_exists hfree ?_
  rw [evenCounterexampleGraph_card_edgeFinset hm (by omega), mainThmClaimedBound_def]
  have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
  rw [hdiv]
  refine max_lt ?_ ?_
  · have hle : SimpleGraph.turanNumber (2 * m) r ≤ (2 * m).choose 2 :=
      turanNumber_le_choose_two (2 * m) r
    have h1 : 2 * (2 * m).choose 2 = (2 * m) * (2 * m - 1) := two_mul_choose_two (2 * m)
    have h2 : 2 * (m - 1).choose 2 = (m - 1) * (m - 1 - 1) := two_mul_choose_two (m - 1)
    have hstrict : (2 * m).choose 2 < (m - 1).choose 2 + (m - 1) * (n - (m - 1)) + 1 := by
      have hsub1 : (m - 1) + 1 = m := by omega
      have hsub2 : (m - 1 - 1) + 2 = m := by omega
      have hsub3 : (2 * m - 1) + 1 = 2 * m := by omega
      have hn1 : 3 * m + 2 ≤ n - (m - 1) := by omega
      have hmul : (m - 1) * (3 * m + 2) ≤ (m - 1) * (n - (m - 1)) :=
        Nat.mul_le_mul_left (m - 1) hn1
      nlinarith
    exact lt_of_le_of_lt hle hstrict
  · have htop : SimpleGraph.turanGraph (m - 1) (r - 1) = ⊤ :=
      SimpleGraph.turanGraph_eq_top.mpr (Or.inr (by omega))
    have hturan : SimpleGraph.turanNumber (m - 1) (r - 1) = (m - 1).choose 2 := by
      change (SimpleGraph.turanGraph (m - 1) (r - 1)).edgeFinset.card = (m - 1).choose 2
      classical
      have heq : (SimpleGraph.turanGraph (m - 1) (r - 1)).edgeFinset =
          (⊤ : SimpleGraph (Fin (m - 1))).edgeFinset := by
        ext e
        simp [SimpleGraph.mem_edgeFinset, htop]
      rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rw [hturan, Nat.mul_comm (n - (m - 1)) (m - 1)]
    omega

/-- Explicit evaluation of the claimed bound at the minimal counterexample `(n, r, s) = (9, 3, 4)`:
`mainThmClaimedBound 9 3 4 = 8`. -/
theorem mainThmClaimedBound_9_3_4 : mainThmClaimedBound 9 3 4 = 8 := by
  rw [mainThmClaimedBound_def]
  have h1 : SimpleGraph.turanNumber 4 3 = 5 := by
    rw [SimpleGraph.turanNumber_eq]
    norm_num
  have h2 : SimpleGraph.turanNumber 1 2 = 0 := by
    rw [SimpleGraph.turanNumber_eq]
    norm_num
  norm_num [h1, h2]

/-- Explicit lower bound at `(n, r, s) = (9, 3, 4)` witnessed by `evenCounterexampleGraph 9 2`:
`9 ≤ exCliqueLinearForest 9 3 4`. -/
theorem nine_le_exCliqueLinearForest_9_3_4 : 9 ≤ exCliqueLinearForest 9 3 4 := by
  have hfree : CliqueLinearForestFree 9 3 4 (evenCounterexampleGraph 9 2) :=
    cliqueLinearForestFree_iff _ _ _ _ |>.mpr
      ⟨evenCounterexampleGraph_cliqueFree (by omega) (by omega),
        evenCounterexampleGraph_linearForestFree (m := 2) (by omega)⟩
  have hcard : (evenCounterexampleGraph 9 2).edgeFinset.card = 9 := by
    rw [evenCounterexampleGraph_card_edgeFinset (by omega) (by omega)]
    norm_num
  calc
    9 = (evenCounterexampleGraph 9 2).edgeFinset.card := hcard.symm
    _ ≤ exCliqueLinearForest 9 3 4 := card_edgeFinset_le_exCliqueLinearForest hfree

/-- Minimal counterexample to Theorem 1.5 at `(n, r, s) = (9, 3, 4)`: satisfies all hypotheses
`2 * 4 + 1 ≤ 9` and `2 ≤ 3` with `mainThmClaimedBound 9 3 4 < exCliqueLinearForest 9 3 4`. -/
theorem mainThm_counterexample_9_3_4 :
    2 * 4 + 1 ≤ 9 ∧ 2 ≤ 3 ∧ mainThmClaimedBound 9 3 4 < exCliqueLinearForest 9 3 4 := by
  refine ⟨by omega, by omega, ?_⟩
  rw [mainThmClaimedBound_9_3_4]
  have h := nine_le_exCliqueLinearForest_9_3_4
  omega

/-- Disproof of Theorem 1.5 under its stated hypotheses (`2 * s + 1 ≤ n`, `2 ≤ r`). -/
theorem not_mainThm :
    ¬ (∀ n r s : ℕ, 2 * s + 1 ≤ n → 2 ≤ r →
      exCliqueLinearForest n r s =
        max (SimpleGraph.turanNumber s r)
          (SimpleGraph.turanNumber ((s - 1) / 2) (r - 1) +
            (n - (s - 1) / 2) * ((s - 1) / 2))) := by
  intro h
  have h9 := h 9 3 4 (by omega) (by omega)
  have hlt := mainThm_counterexample_9_3_4.2.2
  rw [mainThmClaimedBound_def] at hlt
  omega

/-- Disproof of Theorem 1.5 even with the tacit positivity hypothesis `1 ≤ s` made explicit. -/
theorem not_mainThm_pos :
    ¬ (∀ n r s : ℕ, 1 ≤ s → 2 * s + 1 ≤ n → 2 ≤ r →
      exCliqueLinearForest n r s =
        max (SimpleGraph.turanNumber s r)
          (SimpleGraph.turanNumber ((s - 1) / 2) (r - 1) +
            (n - (s - 1) / 2) * ((s - 1) / 2))) := by
  intro h
  have h9 := h 9 3 4 (by omega) (by omega) (by omega)
  have hlt := mainThm_counterexample_9_3_4.2.2
  rw [mainThmClaimedBound_def] at hlt
  omega

/-- Non-vacuity witness showing that the standing and local hypotheses of Theorem 1.5 are jointly
inhabited by a nontrivial $\{K_{r+1}, \mathcal{L}_{n,s}\}$-free graph with positive edge count. -/
theorem mainThm_hypotheses_nonvacuous :
    ∃ n r s : ℕ, 1 ≤ s ∧ 2 * s + 1 ≤ n ∧ 2 ≤ r ∧
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        CliqueLinearForestFree n r s G ∧ 0 < G.edgeFinset.card := by
  refine ⟨9, 3, 4, by omega, by omega, by omega, evenCounterexampleGraph 9 2, inferInstance,
    cliqueLinearForestFree_iff _ _ _ _ |>.mpr
      ⟨evenCounterexampleGraph_cliqueFree (by omega) (by omega),
        evenCounterexampleGraph_linearForestFree (m := 2) (by omega)⟩, ?_⟩
  rw [evenCounterexampleGraph_card_edgeFinset (by omega) (by omega)]
  norm_num

end TheoremRefutation

end Papers.arxiv_2304_11645
