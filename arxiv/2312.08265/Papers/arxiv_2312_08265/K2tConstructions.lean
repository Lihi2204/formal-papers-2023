module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, Benjamin Gunby, Bhargav
   Narayanan, Sam Spiro, "Clique Supersaturation", arXiv:2312.08265,
   https://arxiv.org/abs/2312.08265, DOI: https://doi.org/10.1137/24m1642172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08265.BipartiteCliques
public import Papers.arxiv_2312_08265.Defs
public import Papers.arxiv_2312_08265.K2tSupersaturation
public import Papers.arxiv_2312_08265.RandomCliques

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Bipartite Clique-Graph Constructions and Upper Bounds for `K_{2, t}` (`arXiv:2312.08265`)

This module completes Subsection 3.2 and Theorem 1.5 of Dubroff–Gunby–Narayanan–Spiro, *Clique
Supersaturation*
(`Temp_Clique_Supersaturation.tex`, `arXiv:2312.08265`,
SIAM J. Discrete Math. 2025), isolated inside `namespace Papers.arxiv_2312_08265`:

1. **From dense `𝒫_{≤ 4}^{ℓ + 1}`-free bipartite graphs to clique-saturated graphs
   (`exists_graph_from_dense_bipartite_p4_free`)**: pruning high-degree
   vertices in `U` and forming `cliqueGraph B'` yields `n`-vertex graphs with
   `Ω_c(n ^ (3 / 2 + (r - 2) * ε))` copies of `K_r` and `O_c(n ^ (3 / 2 + t * ε))` copies of
   `K_{2, t}`.
2. **Unconditional upper bound for `K_{2, t}`
(`k2t_clique_supersaturation_upper_unconditional`)**: applies
`exists_graph_twoBalanced_clique_supersat` to `K_{2, t}` to construct `n`-vertex graphs with
   `Ω(k n ^ (3 / 2))` copies of `K_r` and
   `O(k ^ (2 t² / ((2 t - 1)(r - 2) + t)) n ^ (((3 t - 2)(r - 2) + 2 t) / ((2 t - 1)(r - 2) + t)))`
   copies of `K_{2, t}`.
3. **Conditional upper bound and full theorem for `K_{2, t}`
   (`k2t_clique_supersaturation_upper_conditional`, `k2t_clique_supersaturation`)**: combines
   the random-clique construction for
   `k ≥ n ^ ((r - 2) / (2 t))`, the bipartite clique-graph construction for
   `k < n ^ ((r - 2) / (2 t))`, and the lower bound `k2t_clique_supersaturation_lower` from
   `K2tSupersaturation.lean`.

## Main declarations

- `exists_graph_from_dense_bipartite_p4_free`
- `k2t_clique_supersaturation_upper_unconditional`
- `k2t_clique_supersaturation_upper_conditional`
- `k2t_clique_supersaturation`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph
open scoped Topology Asymptotics

/-! ### 1. Induced Subgraphs, Clique-Graph Lower Bounds & `\label{lem:BipToSatgraph}` -/

section BipartiteToSatGraph

private lemma finite_walk_isPath_length_le_four_aux {V : Type*} [Finite V]
    {G : SimpleGraph V} (x y : V) :
    Finite {p : G.Walk x y // p.IsPath ∧ p.length ≤ 4} := by
  let f : {p : G.Walk x y // p.IsPath ∧ p.length ≤ 4} →
      Fin 5 × V × V × V × V × V := fun q ↦
    (⟨q.1.length, Nat.lt_succ_of_le q.2.2⟩,
     q.1.support.getD 0 x, q.1.support.getD 1 x,
     q.1.support.getD 2 x, q.1.support.getD 3 x,
     q.1.support.getD 4 x)
  refine Finite.of_injective f fun q₁ q₂ h ↦ Subtype.ext (Walk.support_injective ?_)
  have hlen : q₁.1.length = q₂.1.length := congrArg (fun z ↦ z.1.1) h
  have hlen_sup : q₁.1.support.length = q₂.1.support.length := by
    simp [Walk.length_support, hlen]
  refine List.ext_getElem hlen_sup fun i hi₁ hi₂ ↦ ?_
  have hi5 : i < 5 := by
    have : q₁.1.support.length ≤ 5 := by simp [Walk.length_support]; omega
    omega
  have h0 := congrArg (fun z ↦ z.2.1) h
  have h1 := congrArg (fun z ↦ z.2.2.1) h
  have h2 := congrArg (fun z ↦ z.2.2.2.1) h
  have h3 := congrArg (fun z ↦ z.2.2.2.2.1) h
  have h4 := congrArg (fun z ↦ z.2.2.2.2.2) h
  interval_cases i
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h0
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h1
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h2
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h3
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h4

private lemma card_commonNeighborsU_le_of_avoidsP4Power_aux {U V : Type*} [Finite U] [Finite V]
    {B : SimpleGraph (U ⊕ V)} {ℓ : ℕ} (hav : AvoidsP4Power B ℓ) {v₁ v₂ : V} (hv : v₁ ≠ v₂) :
    Set.ncard {u : U | B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)} ≤ ℓ := by
  classical
  have := Fintype.ofFinite U
  let S := Finset.univ.filter fun u : U ↦
    B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)
  let toWalk : S → {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} := fun u ↦
    let hu := (Finset.mem_filter.mp u.2).2
    let p : B.Walk (Sum.inr v₁) (Sum.inr v₂) :=
      Walk.cons hu.1.symm (Walk.cons hu.2 Walk.nil)
    ⟨p, ⟨by
      dsimp only [p]
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil,
        List.nodup_cons, List.nodup_cons]
      refine ⟨by simp [hv], by simp, by simp⟩,
      by dsimp only [p]; simp⟩⟩
  have hinj : Function.Injective toWalk := by
    intro u₁ u₂ h
    have hsup := congrArg (fun q ↦ q.1.support.getD 1 (Sum.inr v₁)) h
    simp only [toWalk, Walk.support_cons, Walk.support_nil, List.getD_cons_succ,
      List.getD_cons_zero] at hsup
    exact Subtype.ext (Sum.inl.inj hsup)
  have : Finite {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} :=
    finite_walk_isPath_length_le_four_aux (Sum.inr v₁) (Sum.inr v₂)
  have hle := Nat.card_le_card_of_injective toWalk hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hset : {u : U | B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)} =
      (S : Set U) := by
    ext u; simp [S]
  rw [hset, Set.ncard_coe_finset]
  exact hle.trans (hav.2 v₁ v₂ hv)

private lemma card_bipartite_edges_eq_ncard_aux {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) [DecidableRel B.Adj] (hbip : IsBipartiteOnSum B) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : U × V ↦
      B.Adj (Sum.inl p.1) (Sum.inr p.2)).card = B.edgeSet.ncard := by
  let E_uv := (Finset.univ ×ˢ Finset.univ).filter fun p : U × V ↦ B.Adj (Sum.inl p.1) (Sum.inr p.2)
  let emb : E_uv → B.edgeSet := fun p ↦
    ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), (Finset.mem_filter.mp p.2).2⟩
  have hbij : Function.Bijective emb := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have heq := congrArg Subtype.val h
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · exact absurd h1 (by simp)
    · induction e using Sym2.ind with | _ x y =>
      rcases hbip x y he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨u, rfl⟩ := Sum.isLeft_iff.mp hx
        obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hy
        exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩, rfl⟩
      · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hx
        obtain ⟨u, rfl⟩ := Sum.isLeft_iff.mp hy
        exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩⟩,
          Subtype.ext (Sym2.eq_swap)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective emb hbij),
    Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma bipartite_edgeSet_ncard_le_mul_aux {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) (hbip : IsBipartiteOnSum B) :
    B.edgeSet.ncard ≤ Fintype.card U * Fintype.card V := by
  classical
  rw [← card_bipartite_edges_eq_ncard_aux B hbip]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma sum_degree_left_eq_ncard_edgeSet_aux {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) [DecidableRel B.Adj] (hbip : IsBipartiteOnSum B) :
    ∑ u : U, B.degree (Sum.inl u) = B.edgeSet.ncard := by
  classical
  rw [← card_bipartite_edges_eq_ncard_aux B hbip]
  let E_uv := (Finset.univ ×ˢ Finset.univ).filter fun p : U × V ↦ B.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hfib : E_uv.card = ∑ u : U, (E_uv.filter fun p : U × V ↦ p.1 = u).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ ↦ Finset.mem_univ p.1)
  rw [hfib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun p _ ↦ Sum.inr p.2) ?_ ?_ ?_).symm
  · intro p hp
    obtain ⟨hpE, rfl⟩ := Finset.mem_filter.mp hp
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hpE).2
  · intro p₁ hp₁ p₂ hp₂ h2
    have h1 := (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm
    exact Prod.ext h1 (Sum.inr.inj h2)
  · intro y hy
    have hadj : B.Adj (Sum.inl u) y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
    rcases hbip _ _ hadj with ⟨_, hyR⟩ | ⟨hL, _⟩
    · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hyR
      exact ⟨(u, v), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩, rfl⟩
    · simp at hL

private lemma avoidsP4Power_comap_sumMap {s m n ℓ : ℕ}
    {B : SimpleGraph (Fin m ⊕ Fin n)} (hav : AvoidsP4Power B ℓ) (f : Fin s ↪ Fin m) :
    AvoidsP4Power (B.comap (Sum.map f id)) ℓ := by
  let emb : (B.comap (Sum.map f id)) ↪g B :=
    { toEmbedding := ⟨Sum.map f id, Sum.map_injective.mpr ⟨f.injective, Function.injective_id⟩⟩
      map_rel_iff' := Iff.rfl }
  refine ⟨fun x y hadj ↦ ?_, fun v₁ v₂ hv12 ↦ ?_⟩
  · have h := hav.1 (Sum.map f id x) (Sum.map f id y) (emb.map_rel_iff.mpr hadj)
    rcases x with u | v <;> rcases y with u' | v' <;> simp at h ⊢
  · let mapWalk :
        {p : (B.comap (Sum.map f id)).Walk (Sum.inr v₁) (Sum.inr v₂) //
          p.IsPath ∧ p.length ≤ 4} →
        {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} := fun q ↦
      ⟨q.1.map emb.toHom, q.2.1.map emb.injective, by
        have hlen : (q.1.map emb.toHom).length = q.1.length := Walk.length_map emb.toHom q.1
        exact hlen.le.trans q.2.2⟩
    have hinj : Function.Injective mapWalk := by
      intro q₁ q₂ h
      have hmap : q₁.1.map emb.toHom = q₂.1.map emb.toHom := congrArg Subtype.val h
      have hsup : q₁.1.support.map emb = q₂.1.support.map emb := by
        simpa [Walk.support_map] using congrArg Walk.support hmap
      exact Subtype.ext (Walk.support_injective (List.map_injective_iff.mpr emb.injective hsup))
    have : Finite {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} :=
      finite_walk_isPath_length_le_four_aux (Sum.inr v₁) (Sum.inr v₂)
    exact (Nat.card_le_card_of_injective mapWalk hinj).trans (hav.2 v₁ v₂ hv12)

private lemma degree_comap_sumMap_inl {s m n : ℕ}
    {B : SimpleGraph (Fin m ⊕ Fin n)} (f : Fin s ↪ Fin m) [DecidableRel B.Adj]
    [DecidableRel (B.comap (Sum.map f id)).Adj]
    (hbip : IsBipartiteOnSum B) (i : Fin s) :
    (B.comap (Sum.map f id)).degree (Sum.inl i) = B.degree (Sum.inl (f i)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ Sum.map f id y) ?_ ?_ ?_
  · intro y hy
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
  · intro y₁ _ y₂ _ h
    exact Sum.map_injective.mpr ⟨f.injective, Function.injective_id⟩ h
  · intro y hy
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
    rcases hbip _ _ hadj with ⟨_, hyR⟩ | ⟨hL, _⟩
    · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hyR
      exact ⟨Sum.inr v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
    · simp at hL

private lemma mul_half_pow_le_factorial_mul_choose {d r : ℕ} {x : ℝ}
    (hr : 1 ≤ r) (hx : 2 * (r : ℝ) ≤ x) (hd : x ≤ (d : ℝ)) :
    (d : ℝ) * (x / 2) ^ (r - 1) ≤ (r.factorial : ℝ) * (d.choose r : ℝ) := by
  have hx_nn : 0 ≤ x := by
    have : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
    linarith
  have hr_pos : 1 ≤ d := by
    have h1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
    exact Nat.one_le_cast.mp hd1
  have hdesc : (x / 2) ^ (r - 1) ≤ (((d - 1).descFactorial (r - 1) : ℕ) : ℝ) := by
    have hgen : ∀ k ≤ r - 1, (x / 2) ^ k ≤ (((d - 1).descFactorial k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [pow_succ, Nat.descFactorial_succ, mul_comm (d - 1 - k), Nat.cast_mul]
        have hr_le_d : r ≤ d := by
          have h1 : (r : ℝ) ≤ (d : ℝ) := by
            have : (0 : ℝ) ≤ (r : ℝ) := by positivity
            linarith
          exact Nat.cast_le.mp h1
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega : k + 1 ≤ r)
        have hkd : k + 1 ≤ d := by omega
        have hstep : x / 2 ≤ ((d - 1 - k : ℕ) : ℝ) := by
          have hd_eq : (d - 1 - k : ℕ) + (k + 1) = d := by omega
          have hd_cast : ((d - 1 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (d : ℝ) := by
            exact_mod_cast hd_eq
          linarith
        have hih := ih (by omega)
        gcongr
    exact hgen (r - 1) le_rfl
  have hfac_eq : ((r.factorial * d.choose r : ℕ) : ℝ) =
      (d : ℝ) * (((d - 1).descFactorial (r - 1) : ℕ) : ℝ) := by
    have hdesc_left : ∀ a b : ℕ, (a + 1).descFactorial (b + 1) = (a + 1) * a.descFactorial b := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
        rw [Nat.descFactorial_succ (a + 1), Nat.descFactorial_succ a, ih]
        have : a + 1 - (b + 1) = a - b := by omega
        rw [this]; ring
    have h1 : (r - 1) + 1 = r := by omega
    have h2 : (d - 1) + 1 = d := by omega
    have hnat : r.factorial * d.choose r = d * (d - 1).descFactorial (r - 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, ← h1, ← h2, hdesc_left]
      simp only [Nat.add_sub_cancel]
    exact_mod_cast hnat
  rw [← Nat.cast_mul, hfac_eq]
  exact mul_le_mul_of_nonneg_left hdesc (by positivity)

private lemma cliqueCount_cliqueGraph_lower_of_high_deg {m' n r ℓ : ℕ}
    (B' : SimpleGraph (Fin m' ⊕ Fin n)) [DecidableRel B'.Adj]
    (hav' : AvoidsP4Power B' ℓ) (hr : 3 ≤ r)
    (U_hi : Finset (Fin m')) {x : ℝ} (hx : 2 * (r : ℝ) ≤ x)
    (hdeg_hi : ∀ u ∈ U_hi, x ≤ (B'.degree (Sum.inl u) : ℝ)) :
    (∑ u ∈ U_hi, (B'.degree (Sum.inl u) : ℝ)) * (x / 2) ^ (r - 1) ≤
      (r.factorial : ℝ) * (ℓ : ℝ) * (cliqueCount (cliqueGraph B') r : ℝ) := by
  classical
  let K := cliqueGraph B'
  let N_V (u : Fin m') : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n ↦ B'.Adj (Sum.inl u) (Sum.inr v)
  have hN_card (u : Fin m') : (N_V u).card = B'.degree (Sum.inl u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ ↦ Sum.inr v) ?_ ?_ ?_
    · intro v hv
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).2
    · intro _ _ _ _ h; exact Sum.inr.inj h
    · intro y hy
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
      rcases hav'.1 _ _ hadj with ⟨_, hyR⟩ | ⟨hL, _⟩
      · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hyR
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      · simp at hL
  let Pairs := U_hi.sigma fun u ↦ (N_V u).powersetCard r
  let Cliques := Finset.univ.filter fun S : Finset (Fin n) ↦ K.IsNClique r S
  have hPairs_le : Pairs.card ≤ ℓ * Cliques.card := by
    have hfib : Pairs.card = ∑ S ∈ Cliques, (Pairs.filter fun p ↦ p.2 = S).card :=
      Finset.card_eq_sum_card_fiberwise fun ⟨u, S⟩ hp ↦ by
        obtain ⟨_, hS⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, hS_card⟩⟩
        exact ⟨hne, u, (Finset.mem_filter.mp (hS_sub hv₁)).2,
          (Finset.mem_filter.mp (hS_sub hv₂)).2⟩
    rw [hfib]
    calc ∑ S ∈ Cliques, (Pairs.filter fun p ↦ p.2 = S).card
        ≤ ∑ _S ∈ Cliques, ℓ := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hclq : K.IsNClique r S := (Finset.mem_filter.mp hS).2
          obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ :=
            Finset.one_lt_card.mp (by rw [hclq.2]; omega : 1 < S.card)
          have hinj : (Pairs.filter fun p ↦ p.2 = S).card ≤
              (Finset.univ.filter fun u : Fin m' ↦
                B'.Adj (Sum.inl u) (Sum.inr v₁) ∧ B'.Adj (Sum.inl u) (Sum.inr v₂)).card := by
            refine Finset.card_le_card_of_injOn (fun p ↦ p.1) ?_ ?_
            · intro ⟨u, S'⟩ hp
              obtain ⟨hpP, rfl⟩ := Finset.mem_filter.mp hp
              obtain ⟨_, hS⟩ := Finset.mem_sigma.mp hpP
              have hsub := (Finset.mem_powersetCard.mp hS).1
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (hsub hv₁)).2, (Finset.mem_filter.mp (hsub hv₂)).2⟩)
            · intro ⟨u₁, S₁⟩ hp₁ ⟨u₂, S₂⟩ hp₂ hu_eq
              have hS1 := (Finset.mem_filter.mp hp₁).2
              have hS2 := (Finset.mem_filter.mp hp₂).2
              exact Sigma.ext hu_eq (heq_of_eq (hS1.trans hS2.symm))
          refine hinj.trans ?_
          rw [← Set.ncard_coe_finset]
          have hset : ((Finset.univ.filter fun u : Fin m' ↦
              B'.Adj (Sum.inl u) (Sum.inr v₁) ∧ B'.Adj (Sum.inl u) (Sum.inr v₂) :
              Finset (Fin m')) : Set (Fin m')) =
              {u : Fin m' | B'.Adj (Sum.inl u) (Sum.inr v₁) ∧ B'.Adj (Sum.inl u) (Sum.inr v₂)} := by
            ext u; simp
          rw [hset]
          exact card_commonNeighborsU_le_of_avoidsP4Power_aux hav' hv12
      _ = Cliques.card * ℓ := by simp
      _ = ℓ * Cliques.card := mul_comm _ _
  have hPairs_eq : Pairs.card = ∑ u ∈ U_hi, (B'.degree (Sum.inl u)).choose r := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_powersetCard, hN_card]
  have hCliques_eq : Cliques.card = cliqueCount K r := by
    rw [cliqueCount_eq_card_cliqueFinset]
    rfl
  have hnat_bound : ∑ u ∈ U_hi, (B'.degree (Sum.inl u)).choose r ≤ ℓ * cliqueCount K r := by
    rw [← hPairs_eq, ← hCliques_eq]; exact hPairs_le
  have hcast_bound : (r.factorial : ℝ) * ∑ u ∈ U_hi, ((B'.degree (Sum.inl u)).choose r : ℝ) ≤
      (r.factorial : ℝ) * (ℓ : ℝ) * (cliqueCount K r : ℝ) := by
    have h1 : (∑ u ∈ U_hi, ((B'.degree (Sum.inl u)).choose r : ℝ)) ≤
        (ℓ : ℝ) * (cliqueCount K r : ℝ) := by exact_mod_cast hnat_bound
    calc (r.factorial : ℝ) * ∑ u ∈ U_hi, ((B'.degree (Sum.inl u)).choose r : ℝ)
        ≤ (r.factorial : ℝ) * ((ℓ : ℝ) * (cliqueCount K r : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (r.factorial : ℝ) * (ℓ : ℝ) * (cliqueCount K r : ℝ) := by ring
  calc (∑ u ∈ U_hi, (B'.degree (Sum.inl u) : ℝ)) * (x / 2) ^ (r - 1)
      = ∑ u ∈ U_hi, (B'.degree (Sum.inl u) : ℝ) * (x / 2) ^ (r - 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ u ∈ U_hi, (r.factorial : ℝ) * ((B'.degree (Sum.inl u)).choose r : ℝ) :=
        Finset.sum_le_sum fun u hu ↦
          mul_half_pow_le_factorial_mul_choose (by omega) hx (hdeg_hi u hu)
    _ = (r.factorial : ℝ) * ∑ u ∈ U_hi, ((B'.degree (Sum.inl u)).choose r : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (r.factorial : ℝ) * (ℓ : ℝ) * (cliqueCount K r : ℝ) := hcast_bound

private lemma exists_graph_from_bipartite_witness {r ℓ t n : ℕ}
    (hr : 3 ≤ r) (hℓ : 1 ≤ ℓ) (htℓ : ℓ < t) (htr : r - 2 < t)
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 ≤ ε)
    (hε_max : ε ≤ ((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ)))
    (hn2 : 2 ≤ n)
    (hn_large : 100 * (n : ℝ) < (c / 2) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε))
    (hε_deg : 2 * (r : ℝ) ≤ (c / 2) * (n : ℝ) ^ ε)
    (B : SimpleGraph (Fin ⌊(n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)⌋₊ ⊕ Fin n))
    (hav : AvoidsP4Power B ℓ)
    (hB_edges : 2 * c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) < (B.edgeSet.ncard : ℝ)) :
    let D := max 200 (⌈25 * (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) / c ^ 2⌉₊ + 1)
    let c₁ := c ^ r / ((4 : ℝ) ^ r * (r.factorial : ℝ) * (ℓ : ℝ))
    let c₂ := (2 * (ℓ : ℝ)) ^ t * ((D : ℝ) * (ℓ : ℝ)) ^ (2 + t)
    ∃ G : SimpleGraph (Fin n),
      c₁ * (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε) ≤ (cliqueCount G r : ℝ) ∧
      (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
        c₂ * (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε) := by
  intro D c₁ c₂
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓR_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hD_ge200 : 200 ≤ D := le_max_left _ _
  have hDR_ge200 : (200 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge200
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hε_lt_half : ε < (1 : ℝ) / 2 := by
    have hrt : ((r - 2 : ℕ) : ℝ) < (t : ℝ) := by exact_mod_cast htr
    have h1 : ((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ)) < (1 : ℝ) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let m := ⌊(n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)⌋₊
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) := Nat.floor_le (by positivity)
  have hD_large : 4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20 < c ^ 2 * (D : ℝ) / 25 := by
    have h1 : 25 * (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) / c ^ 2 ≤
        (⌈25 * (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) / c ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈25 * (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) / c ^ 2⌉₊ : ℝ) + 1 ≤ (D : ℝ) := by
      exact_mod_cast le_max_right 200 _
    rw [div_le_iff₀ (by positivity)] at h1
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  let W : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦
    (D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε < (B.degree (Sum.inl u) : ℝ)
  let U' : Finset (Fin m) := Finset.univ \ W
  have hU'_edges : c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) <
      ∑ u ∈ U', (B.degree (Sum.inl u) : ℝ) := by
    by_contra hle
    push Not at hle
    have htot : ∑ u : Fin m, (B.degree (Sum.inl u) : ℝ) = (B.edgeSet.ncard : ℝ) := by
      exact_mod_cast sum_degree_left_eq_ncard_edgeSet_aux B hav.1
    have hpart := Finset.sum_sdiff (f := fun u : Fin m ↦ (B.degree (Sum.inl u) : ℝ))
      (Finset.subset_univ W)
    rw [htot] at hpart
    have hW_edges : c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) <
        ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) := by
      change ∑ u ∈ U', (B.degree (Sum.inl u) : ℝ) + ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) = _ at hpart
      linarith
    let s := W.card
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hs0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hs0, Finset.sum_empty] at hW_edges
      have : 0 < c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by positivity
      linarith
    have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hne_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_ge1 hε0
    have hW_deg_lb : (s : ℝ) * ((D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε) ≤
        ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) := by
      calc (s : ℝ) * ((D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε)
          = ∑ _u ∈ W, ((D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
    have h100s : 100 * (s : ℝ) ≤ (∑ u ∈ W, (B.degree (Sum.inl u) : ℝ)) / 2 := by
      have h200 : (200 : ℝ) ≤ (D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε := by
        calc (200 : ℝ) = 200 * 1 * 1 := by ring
          _ ≤ (D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε := by gcongr
      nlinarith
    have h100n : 100 * (n : ℝ) < (∑ u ∈ W, (B.degree (Sum.inl u) : ℝ)) / 2 := by linarith
    let eW_nat : ℕ := ∑ u ∈ W, B.degree (Sum.inl u)
    have heW_cast : (eW_nat : ℝ) = ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) := by
      exact_mod_cast rfl
    let eqW : Fin s ≃ W := (Fintype.equivFinOfCardEq (by simp [s])).symm
    let fW : Fin s ↪ Fin m :=
      ⟨fun i ↦ (eqW i).1, Subtype.val_injective.comp eqW.injective⟩
    let BW : SimpleGraph (Fin s ⊕ Fin n) := B.comap (Sum.map fW id)
    have havW : AvoidsP4Power BW ℓ := avoidsP4Power_comap_sumMap hav fW
    have hBW_edges : BW.edgeSet.ncard = eW_nat := by
      rw [← sum_degree_left_eq_ncard_edgeSet_aux BW havW.1]
      have hsum_eq : ∑ i : Fin s, BW.degree (Sum.inl i) = ∑ i : Fin s, B.degree (Sum.inl (fW i)) :=
        Finset.sum_congr rfl fun i _ ↦ degree_comap_sumMap_inl fW hav.1 i
      rw [hsum_eq]
      refine Finset.sum_bij (fun i _ ↦ (eqW i).1) (fun i _ ↦ (eqW i).2) ?_ ?_ (fun _ _ ↦ rfl)
      · intro i₁ _ i₂ _ h
        exact eqW.injective (Subtype.ext h)
      · intro u hu
        exact ⟨eqW.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩
    have hBW_le_ex : (eW_nat : ℝ) ≤ (bipartiteP4ExtremalNumber s n ℓ : ℝ) := by
      rw [← hBW_edges]
      refine Nat.cast_le.mpr (le_csSup ⟨s * n, ?_⟩ ⟨BW, havW, rfl⟩)
      rintro e ⟨B₀, hav₀, rfl⟩
      simpa using bipartite_edgeSet_ncard_le_mul_aux B₀ hav₀.1
    have hex_lt := hBW_le_ex.trans_lt (bipartiteP4ExtremalNumber_lt hs_pos (by omega : 1 ≤ n) ℓ)
    rw [heW_cast] at hex_lt
    have h9_10 : (9 / 10 : ℝ) * ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) <
        4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 2) := by
      linarith
    have hsq1 : ((9 / 10 : ℝ) * ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ)) ^ 2 <
        (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_lt_pow_left₀ h9_10 (by positivity) (by decide)
    have hsq_rhs :
        (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 =
          16 * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast ((ℓ : ℝ) ^ ((1 : ℝ) / 4)) 2,
        ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 4)) 2,
        ← Real.rpow_natCast ((s : ℝ) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hℓR_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hsR_pos.le]
      norm_num
    have hsq_lhs : (c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε)) ^ 2 <
        (∑ u ∈ W, (B.degree (Sum.inl u) : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hW_edges (by positivity) (by decide)
    have hsq_c : (c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε)) ^ 2 =
        c ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2 - ε)) 2,
        ← Real.rpow_mul hn_pos.le, mul_assoc (c ^ 2), ← Real.rpow_add hn_pos]
      congr 2; ring
    have hs_lb : c ^ 2 / (25 * (ℓ : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) <
        (s : ℝ) := by
      rw [hsq_rhs] at hsq1
      rw [hsq_c] at hsq_lhs
      have h1 : ((81 / 100 : ℝ) * (c ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε))) *
          (n : ℝ) ^ ((3 : ℝ) / 2) <
          (16 * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (s : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
        calc ((81 / 100 : ℝ) * (c ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε))) *
                (n : ℝ) ^ ((3 : ℝ) / 2)
            = ((9 / 10 : ℝ) * (c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε))) ^ 2 := by
                rw [mul_pow, hsq_c]; ring
          _ < ((9 / 10 : ℝ) * ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ)) ^ 2 := by gcongr
          _ < 16 * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) := hsq1
          _ = (16 * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (s : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2) := by ring
      have h2 : (81 / 100 : ℝ) * (c ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) <
          16 * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (s : ℝ) :=
        lt_of_mul_lt_mul_right h1 (by positivity)
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hpos_Bs : 0 < (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (s : ℝ) := by positivity
      linarith
    have heW_lb : (c ^ 2 * (D : ℝ) / 25) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) <
        ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) := by
      have hℓ_split : (ℓ : ℝ) = (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (ℓ : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hℓR_pos]; norm_num
      have hn_split : (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) * (n : ℝ) ^ ε =
          (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hge1_ℓ : (1 : ℝ) ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hℓR_ge1 (by norm_num)
      have h_alg : (c ^ 2 * (D : ℝ) / 25) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) * (ℓ : ℝ) ^ ((1 : ℝ) / 2) =
          (c ^ 2 / (25 * (ℓ : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) *
            ((D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε) := by
        have h_alg' :
            (c ^ 2 * (D : ℝ) / 25) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) * (ℓ : ℝ) ^ ((1 : ℝ) / 2) =
              (c ^ 2 / (25 * (ℓ : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) *
                ((D : ℝ) * ((ℓ : ℝ) ^ ((1 : ℝ) / 2) * (ℓ : ℝ) ^ ((1 : ℝ) / 2)) *
                  (n : ℝ) ^ ε) := by
          rw [← hn_split]; field_simp
        rw [← hℓ_split] at h_alg'
        exact h_alg'
      calc (c ^ 2 * (D : ℝ) / 25) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε)
          ≤ (c ^ 2 * (D : ℝ) / 25) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) * (ℓ : ℝ) ^ ((1 : ℝ) / 2) :=
            le_mul_of_one_le_right (by positivity) hge1_ℓ
        _ = (c ^ 2 / (25 * (ℓ : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) *
              ((D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε) := h_alg
        _ < (s : ℝ) * ((D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε) :=
            mul_lt_mul_of_pos_right hs_lb (by positivity)
        _ ≤ ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) := hW_deg_lb
    have hs_le_m : (s : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) :=
      (Nat.cast_le.mpr (Finset.card_le_univ W)).trans
        ((Nat.cast_le.mpr (Fintype.card_fin m).le).trans hm_le)
    have hn_le_exp : (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hs_le_exp : (s : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - ε) :=
      hs_le_m.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
    have hprod_le : (n : ℝ) ^ ((3 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 2) ≤
        (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by
      calc (n : ℝ) ^ ((3 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * ((n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) ^ ((1 : ℝ) / 2) := by
            gcongr
        _ = (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by
            rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
    have heW_ub : ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ) <
        (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by
      calc ∑ u ∈ W, (B.degree (Sum.inl u) : ℝ)
          < 4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 2) +
              10 * (s : ℝ) + 10 * (n : ℝ) := hex_lt
        _ = 4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ ((3 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 2)) +
              10 * (s : ℝ) + 10 * (n : ℝ) := by ring
        _ ≤ 4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) +
              10 * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) + 10 * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by
            gcongr
        _ = (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by ring
    have hlt := heW_lb.trans heW_ub
    have hgt : (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) <
        (c ^ 2 * (D : ℝ) / 25) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) :=
      mul_lt_mul_of_pos_right hD_large (by positivity)
    exact lt_asymm hlt hgt
  let m' := U'.card
  have hm'_pos : 1 ≤ m' := by
    by_contra h0
    have hU0 : U' = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hU0, Finset.sum_empty] at hU'_edges
    have : 0 < c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by positivity
    linarith
  have hm'R_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
  have hm'_le : (m' : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) :=
    (Nat.cast_le.mpr (Finset.card_le_univ U')).trans
      ((Nat.cast_le.mpr (Fintype.card_fin m).le).trans hm_le)
  let eqU' : Fin m' ≃ U' := (Fintype.equivFinOfCardEq (by simp [m'])).symm
  let f' : Fin m' ↪ Fin m :=
    ⟨fun i ↦ (eqU' i).1, Subtype.val_injective.comp eqU'.injective⟩
  let B' : SimpleGraph (Fin m' ⊕ Fin n) := B.comap (Sum.map f' id)
  have hav' : AvoidsP4Power B' ℓ := avoidsP4Power_comap_sumMap hav f'
  refine ⟨cliqueGraph B', ?_, ?_⟩
  · let e' : ℕ := ∑ i : Fin m', B'.degree (Sum.inl i)
    have he'_eq : (e' : ℝ) = ∑ u ∈ U', (B.degree (Sum.inl u) : ℝ) := by
      have he'_nat : e' = ∑ u ∈ U', B.degree (Sum.inl u) := by
        dsimp only [e']
        have hsum_eq : ∑ i : Fin m', B'.degree (Sum.inl i) =
            ∑ i : Fin m', B.degree (Sum.inl (f' i)) :=
          Finset.sum_congr rfl fun i _ ↦ degree_comap_sumMap_inl f' hav.1 i
        rw [hsum_eq]
        refine Finset.sum_bij (fun i _ ↦ (eqU' i).1) (fun i _ ↦ (eqU' i).2) ?_ ?_ (fun _ _ ↦ rfl)
        · intro i₁ _ i₂ _ h
          exact eqU'.injective (Subtype.ext h)
        · intro u hu
          exact ⟨eqU'.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩
      exact_mod_cast he'_nat
    have he'_gt : c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) < (e' : ℝ) := by linarith
    let x : ℝ := (e' : ℝ) / (2 * (m' : ℝ))
    have hx_gt : (c / 2) * (n : ℝ) ^ ε < x := by
      dsimp only [x]
      rw [lt_div_iff₀ (by positivity)]
      have hsplit : (n : ℝ) ^ ((3 : ℝ) / 2 - ε) =
          (n : ℝ) ^ ε * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc (c / 2) * (n : ℝ) ^ ε * (2 * (m' : ℝ))
          = c * ((n : ℝ) ^ ε * (m' : ℝ)) := by ring
        _ ≤ c * ((n : ℝ) ^ ε * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) := by gcongr
        _ = c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by rw [← hsplit]
        _ < (e' : ℝ) := he'_gt
    let U_hi := Finset.univ.filter fun i : Fin m' ↦ x ≤ (B'.degree (Sum.inl i) : ℝ)
    have hU_hi_sum : (m' : ℝ) * x ≤ ∑ i ∈ U_hi, (B'.degree (Sum.inl i) : ℝ) := by
      have hcompl : ∑ i ∈ Finset.univ \ U_hi, (B'.degree (Sum.inl i) : ℝ) ≤ (e' : ℝ) / 2 := by
        calc ∑ i ∈ Finset.univ \ U_hi, (B'.degree (Sum.inl i) : ℝ)
            ≤ ∑ _i ∈ Finset.univ \ U_hi, x := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hnot : ¬ x ≤ (B'.degree (Sum.inl i) : ℝ) := by
                intro hle
                exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
              linarith
          _ = ((Finset.univ \ U_hi).card : ℝ) * x := by simp
          _ ≤ (m' : ℝ) * x := by
              gcongr
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m')
          _ = (e' : ℝ) / 2 := by dsimp only [x]; field_simp
      have hpart := Finset.sum_sdiff (f := fun i : Fin m' ↦ (B'.degree (Sum.inl i) : ℝ))
        (Finset.subset_univ U_hi)
      have htot' : ∑ i : Fin m', (B'.degree (Sum.inl i) : ℝ) = (e' : ℝ) := by
        exact_mod_cast rfl
      rw [htot'] at hpart
      have hmx : (m' : ℝ) * x = (e' : ℝ) / 2 := by dsimp only [x]; field_simp
      linarith
    have hclq_low := cliqueCount_cliqueGraph_lower_of_high_deg B' hav' hr U_hi
      (hε_deg.trans hx_gt.le) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    have hstep1 : (m' : ℝ) * (x / 2) ^ r ≤
        (r.factorial : ℝ) * (ℓ : ℝ) * (cliqueCount (cliqueGraph B') r : ℝ) := by
      have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg e') (by positivity)
      have hpow_nn : 0 ≤ (x / 2) ^ (r - 1) := pow_nonneg (div_nonneg hx_nn (by norm_num)) _
      have hmx_nn : 0 ≤ (m' : ℝ) * (x / 2) ^ r :=
        mul_nonneg hm'R_pos.le (pow_nonneg (div_nonneg hx_nn (by norm_num)) _)
      calc (m' : ℝ) * (x / 2) ^ r
          ≤ 2 * ((m' : ℝ) * (x / 2) ^ r) := by linarith
        _ = ((m' : ℝ) * x) * (x / 2) ^ (r - 1) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
            ring
        _ ≤ (∑ i ∈ U_hi, (B'.degree (Sum.inl i) : ℝ)) * (x / 2) ^ (r - 1) :=
            mul_le_mul_of_nonneg_right hU_hi_sum hpow_nn
        _ ≤ (r.factorial : ℝ) * (ℓ : ℝ) * (cliqueCount (cliqueGraph B') r : ℝ) := hclq_low
    have hstep2 : (c ^ r / (4 : ℝ) ^ r) * (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε) ≤
        (m' : ℝ) * (x / 2) ^ r := by
      have hx2_ge : (c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε)) / (4 * (m' : ℝ)) ≤ x / 2 := by
        dsimp only [x]
        rw [div_div, show (2 : ℝ) * (m' : ℝ) * 2 = 4 * (m' : ℝ) by ring]
        gcongr
      have hr_pow : r = (r - 1) + 1 := by omega
      have hm'_pow_split : (m' : ℝ) ^ r = (m' : ℝ) ^ (r - 1) * (m' : ℝ) := by
        conv_lhs => rw [hr_pow, pow_succ]
      have hpow_m' : (m' : ℝ) * ((c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε)) / (4 * (m' : ℝ))) ^ r =
          (c / 4) ^ r * ((n : ℝ) ^ ((3 : ℝ) / 2 - ε)) ^ r / (m' : ℝ) ^ (r - 1) := by
        rw [div_pow, mul_pow, mul_pow, hm'_pow_split]
        field_simp
        rw [← mul_pow]
        ring
      have hm'_pow_le : (m' : ℝ) ^ (r - 1) ≤
          ((n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) ^ (r - 1) :=
        pow_le_pow_left₀ hm'R_pos.le hm'_le (r - 1)
      have hexp_id : (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε) *
          ((n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) ^ (r - 1) =
          ((n : ℝ) ^ ((3 : ℝ) / 2 - ε)) ^ r := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) (r - 1),
          ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2 - ε)) r,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
        congr 1
        rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 1 ≤ r)]
        push_cast
        ring
      have hnum_nn : 0 ≤ (c / 4) ^ r * ((n : ℝ) ^ ((3 : ℝ) / 2 - ε)) ^ r :=
        mul_nonneg (pow_nonneg (by positivity) r) (pow_nonneg (Real.rpow_nonneg hn_pos.le _) r)
      have hx2_nn : 0 ≤ (c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε)) / (4 * (m' : ℝ)) :=
        div_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hn_pos.le _))
          (mul_nonneg (by norm_num) hm'R_pos.le)
      calc (c ^ r / (4 : ℝ) ^ r) * (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε)
          = ((c / 4) ^ r * ((n : ℝ) ^ ((3 : ℝ) / 2 - ε)) ^ r) /
              ((n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) ^ (r - 1) := by
            rw [div_pow, ← hexp_id]
            field_simp
        _ ≤ (c / 4) ^ r * ((n : ℝ) ^ ((3 : ℝ) / 2 - ε)) ^ r / (m' : ℝ) ^ (r - 1) :=
            div_le_div_of_nonneg_left hnum_nn (pow_pos hm'R_pos (r - 1)) hm'_pow_le
        _ = (m' : ℝ) * ((c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε)) / (4 * (m' : ℝ))) ^ r :=
            hpow_m'.symm
        _ ≤ (m' : ℝ) * (x / 2) ^ r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx2_nn hx2_ge r) hm'R_pos.le
    dsimp only [c₁]
    have hden_pos : 0 < (4 : ℝ) ^ r * (r.factorial : ℝ) * (ℓ : ℝ) :=
      mul_pos (mul_pos (pow_pos (by norm_num) r) (Nat.cast_pos.mpr r.factorial_pos)) hℓR_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hcomb := hstep2.trans hstep1
    have hdiv_eq : (c ^ r / (4 : ℝ) ^ r) * (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε) =
        c ^ r * (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε) / (4 : ℝ) ^ r := by ring
    rw [hdiv_eq, div_le_iff₀ (pow_pos (by norm_num) r)] at hcomb
    linarith
  · let d := ⌊(D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε⌋₊
    have hdeg' : ∀ i : Fin m', B'.degree (Sum.inl i) ≤ d := by
      intro i
      rw [degree_comap_sumMap_inl f' hav.1]
      have hiW : f' i ∉ W := (Finset.mem_sdiff.mp (eqU' i).2).2
      have hle : (B.degree (Sum.inl (f' i)) : ℝ) ≤ (D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε := by
        by_contra hgt
        push Not at hgt
        exact hiW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact Nat.le_floor hle
    have hk2t_nat := cliqueGraph_k2t_copyCount_le_of_one_le B' hdeg' hav' htℓ
    simp only [Fintype.card_fin] at hk2t_nat
    have hk2t_cast : ((cliqueGraph B').copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
        (2 * (ℓ : ℝ)) ^ t * (d : ℝ) ^ (2 + t) * (m' : ℝ) := by
      exact_mod_cast hk2t_nat
    have hd_le : (d : ℝ) ≤ (D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε := Nat.floor_le (by positivity)
    have hexp_k2t : ((n : ℝ) ^ ε) ^ (2 + t) * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) =
        (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ε) (2 + t), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos]
      congr 1; push_cast; ring
    have hbase_nn : 0 ≤ (D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε :=
      mul_nonneg (mul_nonneg hD_pos.le hℓR_pos.le) (Real.rpow_nonneg hn_pos.le _)
    calc ((cliqueGraph B').copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)
        ≤ (2 * (ℓ : ℝ)) ^ t * (d : ℝ) ^ (2 + t) * (m' : ℝ) := hk2t_cast
      _ ≤ (2 * (ℓ : ℝ)) ^ t * ((D : ℝ) * (ℓ : ℝ) * (n : ℝ) ^ ε) ^ (2 + t) *
            (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le (2 + t))
              (pow_nonneg (by positivity) t))
            hm'_le hm'R_pos.le
            (mul_nonneg (pow_nonneg (by positivity) t) (pow_nonneg hbase_nn (2 + t)))
      _ = c₂ * (((n : ℝ) ^ ε) ^ (2 + t) * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) := by
          dsimp only [c₂]
          ring
      _ = c₂ * (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε) := by rw [hexp_k2t]

/-- **From dense `𝒫_{≤ 4}^{ℓ + 1}`-free bipartite graphs to clique-saturated graphs**:
fix `r ≥ 3`, `ℓ ≥ 1`, `t > ℓ`, `t > r - 2`, and `c > 0`. Assuming that for sufficiently large `n`
and all `0 ≤ ε ≤ (r - 2) / (2 t)` we have
`ex(⌊n ^ (3 / 2 - 2 ε)⌋, n, 𝒫_{≤ 4}^{ℓ + 1}) > 2 c n ^ (3 / 2 - ε)`, there exist `c₁ > 0` and
`c₂ > 0` such that for sufficiently large `n` and all `0 ≤ ε ≤ (r - 2) / (2 t)`, there exists an
`n`-vertex graph `G` with at least `c₁ * n ^ (3 / 2 + (r - 2) ε)` copies of `K_r` and at most
`c₂ * n ^ (3 / 2 + t ε)` copies of `K_{2, t}`. -/
theorem exists_graph_from_dense_bipartite_p4_free {r ℓ t : ℕ}
    (hr : 3 ≤ r) (hℓ : 1 ≤ ℓ) (htℓ : ℓ < t) (htr : r - 2 < t)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ)) →
        2 * c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) <
          (bipartiteP4ExtremalNumber ⌊(n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)⌋₊ n ℓ : ℝ)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ ((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ)) →
          ∃ G : SimpleGraph (Fin n),
            c₁ * (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε) ≤
              (cliqueCount G r : ℝ) ∧
            (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
              c₂ * (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let D := max 200 (⌈25 * (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) / c ^ 2⌉₊ + 1)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℝ := max 1 (4 * (r : ℝ) / c)
  have hM_ge1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  let c₁ := c ^ r / ((4 : ℝ) ^ r * (r.factorial : ℝ) * (ℓ : ℝ))
  let c₂_raw := (2 * (ℓ : ℝ)) ^ t * ((D : ℝ) * (ℓ : ℝ)) ^ (2 + t)
  let c₂ := c₂_raw * M ^ t
  let ε_max : ℝ := ((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ))
  have hε_max_pos : 0 < ε_max := by
    dsimp only [ε_max]
    have hr2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega : 0 < r - 2)
    positivity
  have hε_max_lt : ε_max < (1 : ℝ) / 2 := by
    dsimp only [ε_max]
    have hrt : ((r - 2 : ℕ) : ℝ) < (t : ℝ) := by exact_mod_cast htr
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨c₁, by positivity, c₂, by positivity, ?_⟩
  have hev_n_large : ∀ᶠ n : ℕ in Filter.atTop,
      100 * (n : ℝ) < (c / 2) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε_max) := by
    have hl := (tendsto_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 - ε_max by linarith)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [hl.eventually_gt_atTop (200 / c), Filter.eventually_ge_atTop 1] with n hn hn1
    dsimp only [Function.comp_apply] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsplit : (n : ℝ) ^ ((3 : ℝ) / 2 - ε_max) =
        (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - ε_max) := by
      conv_lhs => rw [show (3 : ℝ) / 2 - ε_max = 1 + ((1 : ℝ) / 2 - ε_max) by ring]
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [div_lt_iff₀ hc] at hn
    rw [hsplit]
    nlinarith
  have hev_M_le : ∀ᶠ n : ℕ in Filter.atTop, M ≤ (n : ℝ) ^ ε_max := by
    have hl := (tendsto_rpow_atTop hε_max_pos).comp tendsto_natCast_atTop_atTop
    exact hl.eventually_ge_atTop M
  filter_upwards [hex, Filter.eventually_ge_atTop 2, hev_n_large, hev_M_le] with
    n hex_n hn2 hn_large hM_le ε hε0 hε_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let ε₀ : ℝ := Real.log M / Real.log (n : ℝ)
  have hε₀_nn : 0 ≤ ε₀ := div_nonneg (Real.log_nonneg hM_ge1) hlogn_pos.le
  have hn_ε₀ : (n : ℝ) ^ ε₀ = M := by
    rw [Real.rpow_def_of_pos hn_pos]
    dsimp only [ε₀]
    rw [mul_div_cancel₀ _ hlogn_pos.ne', Real.exp_log hM_pos]
  have hε₀_le : ε₀ ≤ ε_max := by
    by_contra hgt
    push Not at hgt
    have hpow := Real.rpow_lt_rpow_of_exponent_lt
      (show (1 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 1 < n)) hgt
    rw [hn_ε₀] at hpow
    linarith
  let ε' : ℝ := max ε ε₀
  have hε'0 : 0 ≤ ε' := hε0.trans (le_max_left _ _)
  have hε'_le : ε' ≤ ε_max := max_le hε_le hε₀_le
  have hn_large' : 100 * (n : ℝ) < (c / 2) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε') := by
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 2 - ε_max) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - ε') :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    nlinarith
  have hε'_deg : 2 * (r : ℝ) ≤ (c / 2) * (n : ℝ) ^ ε' := by
    have hM_le_pow : M ≤ (n : ℝ) ^ ε' := by
      rw [← hn_ε₀]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_max_right _ _)
    have h4r : 4 * (r : ℝ) / c ≤ (n : ℝ) ^ ε' := (le_max_right _ _).trans hM_le_pow
    rw [div_le_iff₀ hc] at h4r
    linarith
  have hex' := hex_n ε' hε'0 hε'_le
  let m := ⌊(n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε')⌋₊
  let S := {e : ℕ | ∃ B : SimpleGraph (Fin m ⊕ Fin n), AvoidsP4Power B ℓ ∧ B.edgeSet.ncard = e}
  have hS_ne : S.Nonempty := by
    refine ⟨0, ⊥, ⟨fun _ _ h ↦ False.elim h, fun v₁ v₂ hv12 ↦ ?_⟩, by simp⟩
    have : IsEmpty
        {p : (⊥ : SimpleGraph (Fin m ⊕ Fin n)).Walk (Sum.inr v₁) (Sum.inr v₂) //
          p.IsPath ∧ p.length ≤ 4} := ⟨fun p ↦ by
      cases p with
      | mk p _ =>
        cases p with
        | nil => exact absurd rfl hv12
        | cons h _ => exact False.elim h⟩
    simp
  have hS_bdd : BddAbove S := ⟨m * n, by
    rintro e ⟨B, hav, rfl⟩
    simpa using bipartite_edgeSet_ncard_le_mul_aux B hav.1⟩
  obtain ⟨B, hav, hB_eq⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hB_edges : 2 * c * (n : ℝ) ^ ((3 : ℝ) / 2 - ε') < (B.edgeSet.ncard : ℝ) := by
    rw [hB_eq]; exact hex'
  obtain ⟨G, hG_clq, hG_copy⟩ :=
    exists_graph_from_bipartite_witness hr hℓ htℓ htr hc hε'0 hε'_le hn2 hn_large' hε'_deg B hav
      hB_edges
  refine ⟨G, ?_, ?_⟩
  · have hclq_mono :
        (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε) ≤
          (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε') :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
        have hle : ε ≤ ε' := le_max_left _ _
        nlinarith [Nat.cast_nonneg (α := ℝ) (r - 2)])
    exact (mul_le_mul_of_nonneg_left hclq_mono (by positivity)).trans hG_clq
  · have hnε'_le : (n : ℝ) ^ ε' ≤ M * (n : ℝ) ^ ε := by
      dsimp only [ε']
      rcases le_total ε ε₀ with hle | hle
      · rw [max_eq_right hle, hn_ε₀]
        have : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_ge1 hε0
        nlinarith
      · rw [max_eq_left hle]
        have : (0 : ℝ) ≤ (n : ℝ) ^ ε := Real.rpow_nonneg hn_pos.le _
        nlinarith
    have hpow_le : (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε') ≤
        M ^ t * (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε) := by
      rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, mul_comm (t : ℝ) ε',
        mul_comm (t : ℝ) ε, Real.rpow_mul hn_pos.le, Real.rpow_mul hn_pos.le,
        Real.rpow_natCast, Real.rpow_natCast]
      have h1 : ((n : ℝ) ^ ε') ^ t ≤ (M * (n : ℝ) ^ ε) ^ t :=
        pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hnε'_le t
      rw [mul_pow] at h1
      calc (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) ^ ε') ^ t
          ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * (M ^ t * ((n : ℝ) ^ ε) ^ t) := by gcongr
        _ = M ^ t * ((n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) ^ ε) ^ t) := by ring
    calc (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)
        ≤ c₂_raw * (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε') := hG_copy
      _ ≤ c₂_raw * (M ^ t * (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε)) := by gcongr
      _ = c₂ * (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε) := by dsimp only [c₂]; ring

end BipartiteToSatGraph

/-! ### 2. Unconditional & Conditional Upper Bounds for `K_{2, t}` -/

section K2tUpperAndCombined

private lemma k2t_term_two_le_term_one {t r : ℕ} {n k : ℝ}
    (ht : 2 ≤ t) (hr : 2 < r) (hr2 : r < 2 + t)
    (hn1 : 1 ≤ n) (hk_ge : n ^ (((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ))) ≤ k) :
    k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
        n ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
          (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) ≤
      k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * n ^ ((3 : ℝ) / 2) := by
  let a : ℝ := ((r - 2 : ℕ) : ℝ)
  let D : ℝ := (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)
  let N_exp : ℝ := (((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega : 0 < r - 2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega : 0 < (2 * t - 1) * (r - 2) + t)
  have hD_eq : D = (2 * (t : ℝ) - 1) * a + (t : ℝ) := by
    dsimp only [D, a]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * t), Nat.cast_mul]
    push_cast; ring
  have hN_eq : N_exp = (3 * (t : ℝ) - 2) * a + 2 * (t : ℝ) := by
    dsimp only [N_exp, a]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 3 * t), Nat.cast_mul]
    push_cast; ring
  have hat_pos : 0 < (t : ℝ) - a := by
    have : a < (t : ℝ) := by dsimp only [a]; exact_mod_cast (by omega : r - 2 < t)
    linarith
  have hk_pos : 0 < k := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hk_ge
  let δ : ℝ := (t : ℝ) * ((t : ℝ) - a) / (a * D)
  have hδ_pos : 0 < δ := by positivity
  have hexp_k : (2 * (t : ℝ) ^ 2) / D + δ = (t : ℝ) / a := by
    dsimp only [δ]; field_simp; rw [hD_eq]; ring
  have hexp_n : N_exp / D = (3 : ℝ) / 2 + (a / (2 * (t : ℝ))) * δ := by
    dsimp only [δ]; field_simp; rw [hD_eq, hN_eq]; ring
  have hk_δ : n ^ ((a / (2 * (t : ℝ))) * δ) ≤ k ^ δ := by
    rw [Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow (by positivity) hk_ge hδ_pos.le
  calc k ^ ((2 * (t : ℝ) ^ 2) / D) * n ^ (N_exp / D)
      = k ^ ((2 * (t : ℝ) ^ 2) / D) * (n ^ ((3 : ℝ) / 2) * n ^ ((a / (2 * (t : ℝ))) * δ)) := by
        rw [hexp_n, Real.rpow_add (by linarith)]
    _ = (k ^ ((2 * (t : ℝ) ^ 2) / D) * n ^ ((a / (2 * (t : ℝ))) * δ)) * n ^ ((3 : ℝ) / 2) := by
        ring
    _ ≤ (k ^ ((2 * (t : ℝ) ^ 2) / D) * k ^ δ) * n ^ ((3 : ℝ) / 2) := by gcongr
    _ = k ^ ((t : ℝ) / a) * n ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hk_pos, hexp_k]

private lemma k2t_term_one_le_term_two {t r : ℕ} {n k : ℝ}
    (ht : 2 ≤ t) (hr : 2 < r) (hr2 : r < 2 + t)
    (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) (hk_le : k ≤ n ^ (((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ)))) :
    k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * n ^ ((3 : ℝ) / 2) ≤
      k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
        n ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
          (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) := by
  let a : ℝ := ((r - 2 : ℕ) : ℝ)
  let D : ℝ := (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)
  let N_exp : ℝ := (((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega : 0 < r - 2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega : 0 < (2 * t - 1) * (r - 2) + t)
  have hD_eq : D = (2 * (t : ℝ) - 1) * a + (t : ℝ) := by
    dsimp only [D, a]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * t), Nat.cast_mul]
    push_cast; ring
  have hN_eq : N_exp = (3 * (t : ℝ) - 2) * a + 2 * (t : ℝ) := by
    dsimp only [N_exp, a]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 3 * t), Nat.cast_mul]
    push_cast; ring
  have hat_pos : 0 < (t : ℝ) - a := by
    have : a < (t : ℝ) := by dsimp only [a]; exact_mod_cast (by omega : r - 2 < t)
    linarith
  have hk_pos : 0 < k := by linarith
  let δ : ℝ := (t : ℝ) * ((t : ℝ) - a) / (a * D)
  have hδ_pos : 0 < δ := by positivity
  have hexp_k : (2 * (t : ℝ) ^ 2) / D + δ = (t : ℝ) / a := by
    dsimp only [δ]; field_simp; rw [hD_eq]; ring
  have hexp_n : N_exp / D = (3 : ℝ) / 2 + (a / (2 * (t : ℝ))) * δ := by
    dsimp only [δ]; field_simp; rw [hD_eq, hN_eq]; ring
  have hk_δ : k ^ δ ≤ n ^ ((a / (2 * (t : ℝ))) * δ) := by
    rw [Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow (by linarith) hk_le hδ_pos.le
  calc k ^ ((t : ℝ) / a) * n ^ ((3 : ℝ) / 2)
      = (k ^ ((2 * (t : ℝ) ^ 2) / D) * k ^ δ) * n ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hk_pos, hexp_k]
    _ ≤ (k ^ ((2 * (t : ℝ) ^ 2) / D) * n ^ ((a / (2 * (t : ℝ))) * δ)) * n ^ ((3 : ℝ) / 2) := by
        gcongr
    _ = k ^ ((2 * (t : ℝ) ^ 2) / D) * n ^ (N_exp / D) := by
        rw [hexp_n, Real.rpow_add (by linarith)]; ring

/-- **Unconditional upper bound for `K_{2, t}`** (`\label{thm:graphK2t}`, second part):
for all `t ≥ 2` and `2 < r < 2 + t`, there exist `c₁ > 0` and `c₂ > 0` such that for all
`1 ≤ k ≤ n.choose r / n ^ (3 / 2)`, there exists an `n`-vertex graph `G` with
`c₁ * k * n ^ (3 / 2)` copies of `K_r` and at most
`c₂ * k ^ (2 t² / ((2 t - 1)(r - 2) + t)) * n ^ (((3 t - 2)(r - 2) + 2 t) / ((2 t - 1)(r - 2) + t))`
copies of `K_{2, t}`. -/
theorem k2t_clique_supersaturation_upper_unconditional {t r : ℕ}
    (ht : 2 ≤ t) (hr : 2 < r) (hr2 : r < 2 + t) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, ∀ k : ℝ,
        1 ≤ k →
        k * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n.choose r : ℝ) →
        ∃ G : SimpleGraph (Fin n),
          c₁ * (k * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ (cliqueCount G r : ℝ) ∧
          (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
            c₂ * (k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
              (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
                (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ))) := by
  let F := completeBipartiteGraph (Fin 2) (Fin t)
  have hbal : IsTwoBalanced F :=
    isTwoBalanced_completeBipartiteGraph t (by omega)
  have he_eq : F.edgeSet.ncard = 2 * t := by
    rw [Set.ncard_def, encard_edgeSet_completeBipartiteGraph]; simp
  have he2 : 2 ≤ F.edgeSet.ncard := by omega
  have hv_eq : Fintype.card (Fin 2 ⊕ Fin t) = 2 + t := by simp
  obtain ⟨c₁, hc₁, c₂_raw, hc₂_raw, hsup⟩ :=
    exists_graph_twoBalanced_clique_supersat hbal he2
      (by omega : 2 ≤ r) (by omega : r < Fintype.card _)
  let β : ℝ := betaParam r F
  have hβ_eq : β = (t : ℝ) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ) := by
    dsimp only [β]
    rw [betaParam_def, Nat.card_eq_fintype_card, hv_eq, he_eq]
    have hden_cast : (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ) =
        ((r - 2 : ℕ) : ℝ) * ((2 * t - 1 : ℕ) : ℝ) + (t : ℝ) := by
      have : ((2 * t - 1) * (r - 2) + t : ℕ) = (r - 2) * (2 * t - 1) + t := by ring
      exact_mod_cast this
    rw [hden_cast, Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ r),
      Nat.cast_sub (by omega : 1 ≤ 2 * t)]
    push_cast; ring
  have hβ_nn : 0 ≤ β := by
    rw [hβ_eq]; positivity
  refine ⟨c₁, hc₁, c₂_raw * (2 : ℝ) ^ ((2 * t : ℕ) * β), by positivity, ?_⟩
  intro n k hk1 hkn
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨⊥, ?_, ?_⟩
    · have hcl : cliqueCount (⊥ : SimpleGraph (Fin 0)) r = 0 :=
        cliqueCount_bot (by omega : 2 ≤ r)
      simp [hcl, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
    · have hcp : (⊥ : SimpleGraph (Fin 0)).copyCount F = 0 := by
        rw [SimpleGraph.copyCount_eq_zero]
        intro ⟨f⟩
        exact IsEmpty.false (f (Sum.inl 0))
      rw [hcp, Nat.cast_zero]
      positivity
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  have hkn_ge1 : 1 ≤ k * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hnR_ge1 (by norm_num)
    nlinarith
  let N := ⌈k * (n : ℝ) ^ ((3 : ℝ) / 2)⌉₊
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith))
  have hNn : N ≤ n.choose r := Nat.ceil_le.mpr hkn
  have hN_ge : k * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 2 * (k * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ k * (n : ℝ) ^ ((3 : ℝ) / 2) by positivity)
    linarith
  obtain ⟨G, hG_clq, hG_copy⟩ := hsup n N hN1 hNn
  refine ⟨G, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hN_ge hc₁.le).trans hG_clq
  · rw [he_eq, hv_eq] at hG_copy
    let D : ℝ := (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)
    let N_exp : ℝ := (((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ)
    have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega : 0 < (2 * t - 1) * (r - 2) + t)
    have hD_eq : D = (2 * (t : ℝ) - 1) * ((r - 2 : ℕ) : ℝ) + (t : ℝ) := by
      dsimp only [D]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * t),
        Nat.cast_sub (by omega : 2 ≤ r)]
      push_cast; ring
    have hN_eq : N_exp = (3 * (t : ℝ) - 2) * ((r - 2 : ℕ) : ℝ) + 2 * (t : ℝ) := by
      dsimp only [N_exp]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 3 * t),
        Nat.cast_sub (by omega : 2 ≤ r)]
      push_cast; ring
    have heβ_eq : ((2 * t : ℕ) : ℝ) * β = (2 * (t : ℝ) ^ 2) / D := by
      rw [hβ_eq]; dsimp only [D]; push_cast; ring
    have hexp_n_eq : ((3 : ℝ) / 2 - (r : ℝ)) * ((2 * (t : ℝ) ^ 2) / D) + ((2 + t : ℕ) : ℝ) =
        N_exp / D := by
      have hr2_cast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ r)
      field_simp
      rw [hD_eq, hN_eq, hr2_cast]
      push_cast
      ring
    have hbase_le : (N : ℝ) * (n : ℝ) ^ (-(r : ℝ)) ≤
        2 * (k * (n : ℝ) ^ ((3 : ℝ) / 2 - (r : ℝ))) := by
      calc (N : ℝ) * (n : ℝ) ^ (-(r : ℝ))
          ≤ (2 * (k * (n : ℝ) ^ ((3 : ℝ) / 2))) * (n : ℝ) ^ (-(r : ℝ)) := by gcongr
        _ = 2 * (k * ((n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-(r : ℝ)))) := by ring
        _ = 2 * (k * (n : ℝ) ^ ((3 : ℝ) / 2 - (r : ℝ))) := by
            rw [← Real.rpow_add hnR_pos, sub_eq_add_neg]
    have hpow_le := Real.rpow_le_rpow (by positivity) hbase_le
      (by positivity : 0 ≤ ((2 * t : ℕ) : ℝ) * β)
    calc (G.copyCount F : ℝ)
        ≤ c₂_raw * ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ (((2 * t : ℕ) : ℝ) * β) *
            (n : ℝ) ^ (2 + t : ℕ) := hG_copy
      _ ≤ c₂_raw * (2 * (k * (n : ℝ) ^ ((3 : ℝ) / 2 - (r : ℝ)))) ^ (((2 * t : ℕ) : ℝ) * β) *
            (n : ℝ) ^ (2 + t : ℕ) := by gcongr
      _ = (c₂_raw * (2 : ℝ) ^ ((2 * t : ℕ) * β)) *
            (k ^ ((2 * (t : ℝ) ^ 2) / D) *
              ((n : ℝ) ^ ((3 : ℝ) / 2 - (r : ℝ))) ^ ((2 * (t : ℝ) ^ 2) / D) *
              (n : ℝ) ^ ((2 + t : ℕ) : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), heβ_eq, Real.rpow_natCast]
          ring
      _ = (c₂_raw * (2 : ℝ) ^ ((2 * t : ℕ) * β)) *
            (k ^ ((2 * (t : ℝ) ^ 2) / D) * (n : ℝ) ^ (N_exp / D)) := by
          rw [← Real.rpow_mul hnR_pos.le, mul_assoc (k ^ _), ← Real.rpow_add hnR_pos, hexp_n_eq]

/-- **Conditional upper bound for `K_{2, t}`** (`\label{thm:graphK2t}`, third part):
for `t ≥ 2` and `2 < r < 2 + t`, conditional on the existence of bipartite graphs `B` on `U ∪ V`
with `|U| = ⌊k ^ (-2 / (r - 2)) n ^ (3 / 2)⌋`, `|V| = n`, `e(B) > 2 c_B k ^ (-1 / (r - 2))
n ^ (3 / 2)`, and fewer than `t` paths of length at most `4` between any two vertices of `V` for
`1 ≤ k ≤ n ^ ((r - 2) / (2 t))`, there exist `c₁ > 0` and `c₂ > 0` such that for sufficiently
large `n` and all `1 ≤ k ≤ n.choose r / n ^ (3 / 2)`, there exists an `n`-vertex graph `G` with
`c₁ * k * n ^ (3 / 2)` copies of `K_r` and at most
`c₂ * min (k ^ (t / (r - 2)) n ^ (3 / 2)) (k ^ (2 t² / ((2 t - 1)(r - 2) + t)) n ^
(((3 t - 2)(r - 2) + 2 t) / ((2 t - 1)(r - 2) + t)))` copies of `K_{2, t}`. -/
theorem k2t_clique_supersaturation_upper_conditional {t r : ℕ}
    (ht : 2 ≤ t) (hr : 2 < r) (hr2 : r < 2 + t)
    (h_bip : ∃ c_B : ℝ, 0 < c_B ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ k : ℝ, 1 ≤ k → k ≤ (n : ℝ) ^ (((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ))) →
          ∃ B : SimpleGraph
              (Fin ⌊k ^ ((-2 : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ ⊕ Fin n),
            AvoidsP4Power B (t - 1) ∧
            2 * c_B * (k ^ ((-1 : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)) <
              (B.edgeSet.ncard : ℝ)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ k : ℝ, 1 ≤ k →
          k * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n.choose r : ℝ) →
          ∃ G : SimpleGraph (Fin n),
            c₁ * (k * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ (cliqueCount G r : ℝ) ∧
            (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
              c₂ * min
                (k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2))
                (k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
                  (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
                    (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ))) := by
  obtain ⟨c_B, hc_B, hn_bip⟩ := h_bip
  obtain ⟨c₁_u, hc₁_u, c₂_u, hc₂_u, huncond⟩ :=
    k2t_clique_supersaturation_upper_unconditional ht hr hr2
  let ℓ := t - 1
  have hℓ : 1 ≤ ℓ := by omega
  have htℓ : ℓ < t := by omega
  have htr : r - 2 < t := by omega
  let D := max 200 (⌈25 * (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) + 20) / c_B ^ 2⌉₊ + 1)
  let c₁_b := c_B ^ r / ((4 : ℝ) ^ r * (r.factorial : ℝ) * (ℓ : ℝ))
  let c₂_b := (2 * (ℓ : ℝ)) ^ t * ((D : ℝ) * (ℓ : ℝ)) ^ (2 + t)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc₁_b_pos : 0 < c₁_b := by positivity
  have hc₂_b_pos : 0 < c₂_b := by positivity
  let k₀ : ℝ := max 1 ((4 * (r : ℝ) / c_B) ^ (r - 2))
  have hk₀_ge1 : 1 ≤ k₀ := le_max_left _ _
  have hk₀_pos : 0 < k₀ := zero_lt_one.trans_le hk₀_ge1
  let c₂_b' := c₂_b * k₀ ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ))
  let ε_max : ℝ := ((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ))
  have hε_max_pos : 0 < ε_max := by
    dsimp only [ε_max]
    have hr2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega : 0 < r - 2)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    positivity
  have hε_max_lt : ε_max < (1 : ℝ) / 2 := by
    dsimp only [ε_max]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hrt : ((r - 2 : ℕ) : ℝ) < (t : ℝ) := by exact_mod_cast htr
    linarith
  have hev_n_large : ∀ᶠ n : ℕ in Filter.atTop,
      100 * (n : ℝ) < (c_B / 2) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε_max) := by
    have hl := (tendsto_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 - ε_max by linarith)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [hl.eventually_gt_atTop (200 / c_B), Filter.eventually_ge_atTop 1] with n hn hn1
    dsimp only [Function.comp_apply] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsplit : (n : ℝ) ^ ((3 : ℝ) / 2 - ε_max) =
        (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - ε_max) := by
      conv_lhs => rw [show (3 : ℝ) / 2 - ε_max = 1 + ((1 : ℝ) / 2 - ε_max) by ring]
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [div_lt_iff₀ hc_B] at hn
    rw [hsplit]
    nlinarith
  have hev_k₀_le : ∀ᶠ n : ℕ in Filter.atTop, k₀ ≤ (n : ℝ) ^ ε_max := by
    have hl := (tendsto_rpow_atTop hε_max_pos).comp tendsto_natCast_atTop_atTop
    exact hl.eventually_ge_atTop k₀
  refine ⟨min c₁_u c₁_b, lt_min hc₁_u hc₁_b_pos, max c₂_u c₂_b',
    lt_of_lt_of_le hc₂_u (le_max_left _ _), ?_⟩
  filter_upwards [hn_bip, Filter.eventually_ge_atTop 2, hev_n_large, hev_k₀_le] with
    n hB_n hn2 hn_large hk₀_le_n k hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases hk_big : (n : ℝ) ^ ε_max ≤ k
  · obtain ⟨G, hG_clq, hG_copy⟩ := huncond n k hk1 hkn
    have hmin_eq :
        min (k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2))
          (k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
            (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
              (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ))) =
        k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
          (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
            (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) :=
      min_eq_right (k2t_term_two_le_term_one ht hr hr2 hn_ge1 hk_big)
    refine ⟨G, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hG_clq
    · rw [hmin_eq]
      exact hG_copy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hk_big
    let k' : ℝ := max k k₀
    have hk_le_k' : k ≤ k' := le_max_left _ _
    have hk₀_le_k' : k₀ ≤ k' := le_max_right _ _
    have hk'1 : 1 ≤ k' := hk₀_ge1.trans hk₀_le_k'
    have hk'_le_n : k' ≤ (n : ℝ) ^ ε_max := max_le hk_big.le hk₀_le_n
    let a : ℝ := ((r - 2 : ℕ) : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega : 0 < r - 2)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let ε : ℝ := Real.log k' / (a * Real.log (n : ℝ))
    have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg hk'1) (by positivity)
    have hnε_eq : (n : ℝ) ^ ε = k' ^ ((1 : ℝ) / a) := by
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by linarith : 0 < k')]
      congr 1
      dsimp only [ε]
      field_simp
    have hn_aε : (n : ℝ) ^ (a * ε) = k' := by
      rw [mul_comm a ε, Real.rpow_mul hn_pos.le, hnε_eq,
        ← Real.rpow_mul (by linarith : 0 ≤ k'), one_div_mul_cancel ha_pos.ne', Real.rpow_one]
    have hε_le : ε ≤ ε_max := by
      by_contra hgt
      push Not at hgt
      have ha_ge1 : (1 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast (by omega : 1 ≤ r - 2)
      have hε_le_aε : ε ≤ a * ε := by nlinarith
      have hpow_lt : (n : ℝ) ^ ε_max < (n : ℝ) ^ (a * ε) :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n))
          (hgt.trans_le hε_le_aε)
      rw [hn_aε] at hpow_lt
      linarith
    have hn_large_ε : 100 * (n : ℝ) < (c_B / 2) * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) := by
      have hexp_le : (3 : ℝ) / 2 - ε_max ≤ (3 : ℝ) / 2 - ε := by linarith
      have hpow_le := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
      nlinarith
    have hε_deg : 2 * (r : ℝ) ≤ (c_B / 2) * (n : ℝ) ^ ε := by
      have hk'_ge : (4 * (r : ℝ) / c_B) ^ (r - 2) ≤ k' := (le_max_right _ _).trans hk₀_le_k'
      have hbase_nn : 0 ≤ 4 * (r : ℝ) / c_B := by positivity
      have hpow_ge : 4 * (r : ℝ) / c_B ≤ k' ^ ((1 : ℝ) / a) := by
        calc 4 * (r : ℝ) / c_B
            = ((4 * (r : ℝ) / c_B) ^ (r - 2)) ^ ((1 : ℝ) / a) := by
              rw [← Real.rpow_natCast (4 * (r : ℝ) / c_B) (r - 2),
                ← Real.rpow_mul hbase_nn]
              dsimp only [a]
              rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : r - 2 ≠ 0)),
                Real.rpow_one]
          _ ≤ k' ^ ((1 : ℝ) / a) := Real.rpow_le_rpow (by positivity) hk'_ge (by positivity)
      rw [div_le_iff₀ hc_B] at hpow_ge
      rw [hnε_eq]
      linarith
    have hm_eq : (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) =
        k' ^ ((-2 : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (n : ℝ) ^ ((-2 : ℝ) * ε) = k' ^ ((-2 : ℝ) / a) := by
        rw [mul_comm (-2 : ℝ) ε, Real.rpow_mul hn_pos.le, hnε_eq,
          ← Real.rpow_mul (by linarith : 0 ≤ k')]
        congr 1; ring
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, show -(2 * ε) = (-2 : ℝ) * ε by ring, h1]
      dsimp only [a]; ring
    have he_eq : (n : ℝ) ^ ((3 : ℝ) / 2 - ε) =
        k' ^ ((-1 : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (n : ℝ) ^ (-ε) = k' ^ ((-1 : ℝ) / a) := by
        rw [Real.rpow_neg hn_pos.le, hnε_eq, neg_div,
          Real.rpow_neg (by linarith : 0 ≤ k')]
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, h1]
      dsimp only [a]; ring
    obtain ⟨B, hav, hB_edges⟩ := hB_n k' hk'1 hk'_le_n
    have hm_nat_eq : ⌊(n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)⌋₊ =
        ⌊k' ^ ((-2 : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ := by
      rw [hm_eq]
    let eU : Fin ⌊(n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)⌋₊ ≃
        Fin ⌊k' ^ ((-2 : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ :=
      finCongr hm_nat_eq
    let B' : SimpleGraph (Fin ⌊(n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)⌋₊ ⊕ Fin n) :=
      B.comap (Sum.map eU id)
    have hav' : AvoidsP4Power B' ℓ := avoidsP4Power_comap_sumMap hav eU.toEmbedding
    have hB'_edges : 2 * c_B * (n : ℝ) ^ ((3 : ℝ) / 2 - ε) < (B'.edgeSet.ncard : ℝ) := by
      let isoB : B' ≃g B :=
        { toEquiv := Equiv.sumCongr eU (Equiv.refl (Fin n))
          map_rel_iff' := Iff.rfl }
      have hnc : B'.edgeSet.ncard = B.edgeSet.ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr (isoB.mapEdgeSet)
      rw [hnc, he_eq]; exact hB_edges
    obtain ⟨G, hG_clq, hG_copy⟩ :=
      exists_graph_from_bipartite_witness hr hℓ htℓ htr hc_B hε0 hε_le hn2 hn_large_ε hε_deg
        B' hav' hB'_edges
    have hclq_rhs : (n : ℝ) ^ ((3 : ℝ) / 2 + ((r - 2 : ℕ) : ℝ) * ε) =
        k' * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.rpow_add hn_pos, hn_aε]; ring
    have hcopy_rhs : (n : ℝ) ^ ((3 : ℝ) / 2 + (t : ℝ) * ε) =
        k' ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (n : ℝ) ^ ((t : ℝ) * ε) = k' ^ ((t : ℝ) / a) := by
        rw [mul_comm (t : ℝ) ε, Real.rpow_mul hn_pos.le, hnε_eq,
          ← Real.rpow_mul (by linarith : 0 ≤ k')]
        congr 1; ring
      rw [Real.rpow_add hn_pos, h1]; dsimp only [a]; ring
    have hk'_le_mul : k' ≤ k₀ * k := by
      dsimp only [k']
      exact max_le (le_mul_of_one_le_left (zero_le_one.trans hk1) hk₀_ge1)
        (le_mul_of_one_le_right hk₀_pos.le hk1)
    have hk'_pow_le : k' ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) ≤
        k₀ ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) := by
      calc k' ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ))
          ≤ (k₀ * k) ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by linarith) hk'_le_mul (by positivity)
        _ = k₀ ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) :=
            Real.mul_rpow hk₀_pos.le (by linarith)
    have hmin_eq :
        min (k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2))
          (k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
            (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
              (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ))) =
        k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
      min_eq_left (k2t_term_one_le_term_two ht hr hr2 hn_ge1 hk1 hk_big.le)
    rw [hclq_rhs] at hG_clq
    rw [hcopy_rhs] at hG_copy
    refine ⟨G, ?_, ?_⟩
    · calc min c₁_u c₁_b * (k * (n : ℝ) ^ ((3 : ℝ) / 2))
          ≤ c₁_b * (k * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ c₁_b * (k' * (n : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr
        _ ≤ (cliqueCount G r : ℝ) := hG_clq
    · rw [hmin_eq]
      calc (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)
          ≤ c₂_b * (k' ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)) := hG_copy
        _ ≤ c₂_b * (k₀ ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) *
              k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr
        _ = c₂_b' * (k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
            dsimp only [c₂_b']; ring
        _ ≤ max c₂_u c₂_b' * (k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Clique supersaturation for `K_{2, t}`**:
combines the lower bound (`k2t_clique_supersaturation_lower`), the unconditional upper bound
(`k2t_clique_supersaturation_upper_unconditional`), and the conditional upper bound from dense
`𝒫_{≤ 4}^{t}`-free bipartite graphs (`k2t_clique_supersaturation_upper_conditional`). -/
theorem k2t_clique_supersaturation {t r : ℕ}
    (ht : 2 ≤ t) (hr : 2 < r) (hr2 : r < 2 + t) :
    (∃ k₀ : ℝ, 0 < k₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
          k₀ ≤ k →
          (cliqueCount G r : ℝ) = k * (n : ℝ) ^ ((3 : ℝ) / 2) →
          c * min
              (k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2))
              (k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
                (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
                  (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ))) ≤
            (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, ∀ k : ℝ,
        1 ≤ k →
        k * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n.choose r : ℝ) →
        ∃ G : SimpleGraph (Fin n),
          c₁ * (k * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ (cliqueCount G r : ℝ) ∧
          (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
            c₂ * (k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
              (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
                (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)))) ∧
    ((∃ c_B : ℝ, 0 < c_B ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ k : ℝ, 1 ≤ k → k ≤ (n : ℝ) ^ (((r - 2 : ℕ) : ℝ) / (2 * (t : ℝ))) →
          ∃ B : SimpleGraph
              (Fin ⌊k ^ ((-2 : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ ⊕ Fin n),
            AvoidsP4Power B (t - 1) ∧
            2 * c_B * (k ^ ((-1 : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2)) <
              (B.edgeSet.ncard : ℝ)) →
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          ∀ k : ℝ, 1 ≤ k →
            k * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n.choose r : ℝ) →
            ∃ G : SimpleGraph (Fin n),
              c₁ * (k * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ (cliqueCount G r : ℝ) ∧
              (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
                c₂ * min
                  (k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2))
                  (k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
                    (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
                      (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)))) :=
  ⟨k2t_clique_supersaturation_lower ht hr hr2,
   k2t_clique_supersaturation_upper_unconditional ht hr hr2,
   k2t_clique_supersaturation_upper_conditional ht hr hr2⟩

end K2tUpperAndCombined

end Papers.arxiv_2312_08265
