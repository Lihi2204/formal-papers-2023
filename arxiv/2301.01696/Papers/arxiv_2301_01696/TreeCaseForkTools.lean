module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseForkInv

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.3 (`TreeCaseForkExt`): External `2`-Paths, `lem:anotherlongRays` & `lem:longRays`

This module provides:
1. General tree `2`-path utilities: `rayLeaves`, `twoPathPairs`, isomorphism invariance,
   `tree_extend_twoPath` (extending any degree-2-interior path to a maximal `2`-path), and
   `tree_ray_unique_of_leaf` / `tree_twoPath_unique_of_deg2`.
2. External `2`-paths `IsExternalS` (`def:hi`) and the unified downward-induction step
   `fork_external_step` (serving `lem:anotherlongRays`, `lem:longRays`, and Claims 1 & 2).
3. `lem_anotherlongRays` and `lem_longRays` (`arXiv:2301.01696`, Section 4.3, `main.tex:1729-1809`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. General Tree `2`-Path Sets, Extension & Uniqueness -/

section TreeTwoPathTools

/-- Leaves `ℓ` of length-`t` rays in a finite graph `G`. -/
@[expose] noncomputable def rayLeaves {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (t : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun ℓ => ∃ (s : V) (p : G.Walk s ℓ), IsRay G t p

theorem rayLeaves_def {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ)
    [DecidablePred fun ℓ => ∃ (s : V) (p : G.Walk s ℓ), IsRay G t p] :
    rayLeaves G t =
      Finset.univ.filter fun ℓ => ∃ (s : V) (p : G.Walk s ℓ), IsRay G t p := by
  classical unfold rayLeaves; congr 1

/-- Endpoint pairs `(u, v)` of non-ray length-`t` `2`-paths (both endpoints of degree `≥ 3`). -/
@[expose] noncomputable def twoPathPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (t : ℕ) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun uv =>
    ∃ p : G.Walk uv.1 uv.2, IsTwoPath G t p ∧ 3 ≤ G.degree uv.1 ∧ 3 ≤ G.degree uv.2

theorem twoPathPairs_def {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ)
    [DecidablePred fun uv : V × V =>
      ∃ p : G.Walk uv.1 uv.2, IsTwoPath G t p ∧ 3 ≤ G.degree uv.1 ∧ 3 ≤ G.degree uv.2] :
    twoPathPairs G t =
      Finset.univ.filter fun uv =>
        ∃ p : G.Walk uv.1 uv.2, IsTwoPath G t p ∧ 3 ≤ G.degree uv.1 ∧ 3 ≤ G.degree uv.2 := by
  classical unfold twoPathPairs; congr 1

/-- Transport `IsRay` across a graph isomorphism. -/
theorem iso_isRay {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) {s ℓ : V} {t : ℕ} (p : G.Walk s ℓ) :
    IsRay H t (p.map e.toHom) ↔ IsRay G t p := by
  simp only [IsRay_def, IsSource_def]
  have hs : H.degree (e.toHom s) = G.degree s := e.degree_eq s
  have hℓ : H.degree (e.toHom ℓ) = G.degree ℓ := e.degree_eq ℓ
  rw [iso_isTwoPath e, hs, hℓ]

theorem iso_rayLeaves_card {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (t : ℕ) : (rayLeaves G t).card = (rayLeaves H t).card := by
  classical
  refine Finset.card_bij (fun ℓ _ => e ℓ) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro ℓ hℓ
    simp only [rayLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    rcases hℓ with ⟨s, p, hp⟩
    exact ⟨e s, p.map e.toHom, (iso_isRay e p).mpr hp⟩
  · intro ℓ hℓ
    simp only [rayLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    rcases hℓ with ⟨s, p, hp⟩
    refine ⟨e.symm ℓ, ⟨e.symm s, p.map e.symm.toHom, (iso_isRay e.symm p).mpr hp⟩,
      e.apply_symm_apply ℓ⟩

theorem iso_twoPathPairs_card {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (t : ℕ) : (twoPathPairs G t).card = (twoPathPairs H t).card := by
  classical
  refine Finset.card_bij (fun uv _ => (e uv.1, e uv.2)) ?_
    (fun _ _ _ _ h => Prod.ext (e.injective (congrArg Prod.fst h))
      (e.injective (congrArg Prod.snd h))) ?_
  · intro uv huv
    simp only [twoPathPairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
    rcases huv with ⟨p, hp, hu, hv⟩
    exact ⟨p.map e.toHom, (iso_isTwoPath e).mpr hp,
      by rw [e.degree_eq]; exact hu, by rw [e.degree_eq]; exact hv⟩
  · intro uv huv
    simp only [twoPathPairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
    rcases huv with ⟨p, hp, hu, hv⟩
    refine ⟨(e.symm uv.1, e.symm uv.2),
      ⟨p.map e.symm.toHom, (iso_isTwoPath e.symm).mpr hp,
        by dsimp only; rw [e.symm.degree_eq]; exact hu,
        by dsimp only; rw [e.symm.degree_eq]; exact hv⟩,
      Prod.ext (e.apply_symm_apply uv.1) (e.apply_symm_apply uv.2)⟩

/-- Helper: in any finite connected graph with a vertex of degree `≥ 3`, a simple path with all
internal vertices of degree `2` cannot have BOTH endpoints of degree `1`. -/
theorem tree_path_not_both_leaves {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hsrc : ∃ z : V, 3 ≤ G.degree z)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hint : ∀ i, 0 < i → i < p.length → G.degree (p.getVert i) = 2)
    (hu1 : G.degree u = 1) (hv1 : G.degree v = 1) : False := by
  classical
  -- Every neighbour of every vertex in `p.support` lies in `p.support`!
  have hclosed : ∀ a b : V, a ∈ p.support → G.Adj a b → b ∈ p.support := by
    intro a b ha hab
    obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
    subst hi_eq
    by_cases h0 : i = 0
    · subst h0
      have hdeg1 : (G.neighborFinset (p.getVert 0)).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, p.getVert_zero]; exact hu1
      have h1_adj : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      rcases Finset.card_eq_one.mp hdeg1 with ⟨c, hc⟩
      have hb_m : b ∈ ({c} : Finset V) := by
        rw [← hc]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hab
      have h1_m : p.getVert 1 ∈ ({c} : Finset V) := by
        rw [← hc]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h1_adj
      rw [Finset.mem_singleton] at hb_m h1_m
      rw [hb_m, ← h1_m]; exact p.getVert_mem_support 1
    · by_cases hL : i = p.length
      · subst hL
        have hdeg1 : (G.neighborFinset (p.getVert p.length)).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, p.getVert_length]; exact hv1
        have hp_adj : G.Adj (p.getVert p.length) (p.getVert (p.length - 1)) := by
          have := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
          rwa [show p.length - 1 + 1 = p.length by omega] at this
        rcases Finset.card_eq_one.mp hdeg1 with ⟨c, hc⟩
        have hb_m : b ∈ ({c} : Finset V) := by
          rw [← hc]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hab
        have h1_m : p.getVert (p.length - 1) ∈ ({c} : Finset V) := by
          rw [← hc]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hp_adj
        rw [Finset.mem_singleton] at hb_m h1_m
        rw [hb_m, ← h1_m]; exact p.getVert_mem_support _
      · have hdeg2 : (G.neighborFinset (p.getVert i)).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hint i (by omega) (by omega)
        have hprev : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
          have := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
          rwa [show i - 1 + 1 = i by omega] at this
        have hnext : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
        have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h => by
          rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at h
          have := hp.support_nodup.getElem_inj_iff.mp h; omega
        have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆
            G.neighborFinset (p.getVert i) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hprev
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hnext
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hdeg2])
        have hb_m : b ∈ ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) := by
          rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_m
        rcases hb_m with rfl | rfl <;> exact p.getVert_mem_support _
  rcases hsrc with ⟨z, hz3⟩
  obtain ⟨W⟩ := hconn u z
  have hz_in : z ∈ p.support := by
    have hwalk : ∀ {a b : V} (Q : G.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b Q
      induction Q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed _ _ ha hadj)
    exact hwalk W p.start_mem_support
  obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz_in
  subst hi_eq
  by_cases h0 : i = 0
  · subst h0; rw [p.getVert_zero] at hz3; omega
  · by_cases hL : i = p.length
    · subst hL; rw [p.getVert_length] at hz3; omega
    · have := hint i (by omega) (by omega); omega

/-- **Maximal `2`-Path Extension**: in any finite tree `G` with at least one source, any simple
path `p : G.Walk u v` of length `t ≥ 1` whose internal vertices all have degree `2` extends to a
maximal `2`-path `q : G.Walk u' v'` (`IsTwoPath G q.length q`) with `p.support ⊆ q.support`,
fixing any endpoint of degree `≠ 2`, and having STRICTLY greater length whenever `G.degree u = 2`
or `G.degree v = 2`! -/
theorem tree_extend_twoPath {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (hsrc : ∃ z : V, 3 ≤ G.degree z)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hint : ∀ i, 0 < i → i < p.length → G.degree (p.getVert i) = 2) :
    ∃ (u' v' : V) (q : G.Walk u' v'),
      IsTwoPath G q.length q ∧
      p.length ≤ q.length ∧
      p.support ⊆ q.support ∧
      (G.degree u ≠ 2 → u' = u) ∧
      (G.degree v ≠ 2 → v' = v) ∧
      (G.degree u = 2 ∨ G.degree v = 2 → p.length < q.length) ∧
      (IsRay G q.length q ∨ IsRay G q.length q.reverse ∨
        (3 ≤ G.degree u' ∧ 3 ≤ G.degree v')) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Strong induction on `n = Fintype.card V - p.length`!
  suffices ∀ n : ℕ, ∀ {u v : V} (p : G.Walk u v), p.IsPath → 1 ≤ p.length →
      (∀ i, 0 < i → i < p.length → G.degree (p.getVert i) = 2) →
      Fintype.card V - p.length ≤ n →
      ∃ (u' v' : V) (q : G.Walk u' v'),
        IsTwoPath G q.length q ∧
        p.length ≤ q.length ∧
        p.support ⊆ q.support ∧
        (G.degree u ≠ 2 → u' = u) ∧
        (G.degree v ≠ 2 → v' = v) ∧
        (G.degree u = 2 ∨ G.degree v = 2 → p.length < q.length) ∧
        (IsRay G q.length q ∨ IsRay G q.length q.reverse ∨
          (3 ≤ G.degree u' ∧ 3 ≤ G.degree v')) from
    this (Fintype.card V - p.length) p hp hlen hint le_rfl
  intro n
  induction n with
  | zero =>
    intro u v p hp hlen hint hle
    have hcard : p.support.length ≤ Fintype.card V := by
      have := List.toFinset_card_of_nodup hp.support_nodup
      have hsub := Finset.card_le_univ p.support.toFinset
      rw [this, SimpleGraph.Walk.length_support] at hsub
      omega
    have hlen_lt : p.length < Fintype.card V := by
      rw [SimpleGraph.Walk.length_support] at hcard; omega
    omega
  | succ n ih =>
    intro u v p hp hlen hint hle
    have hstep_left : ∀ {a b : V} (W : G.Walk a b), W.IsPath → 1 ≤ W.length → G.degree a = 2 →
        ∃ (a₁ : V) (hadj : G.Adj a₁ a), a₁ ∉ W.support := by
      intro a b W hW hWl hda
      have hcard2 : (G.neighborFinset a).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hda
      have h1_adj : G.Adj a (W.getVert 1) := by
        simpa [W.getVert_zero] using W.adj_getVert_succ (i := 0) (by omega)
      have h1_mem : W.getVert 1 ∈ G.neighborFinset a :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr h1_adj
      have her : ((G.neighborFinset a).erase (W.getVert 1)).card = 1 := by
        rw [Finset.card_erase_of_mem h1_mem, hcard2]
      rcases Finset.card_eq_one.mp her with ⟨a₁, ha1_eq⟩
      have ha1_er : a₁ ∈ (G.neighborFinset a).erase (W.getVert 1) := by
        rw [ha1_eq]; exact Finset.mem_singleton_self a₁
      have ha1_ne : a₁ ≠ W.getVert 1 := (Finset.mem_erase.mp ha1_er).1
      have ha1_adj : G.Adj a₁ a :=
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp ha1_er).2).symm
      refine ⟨a₁, ha1_adj, fun hmem => ?_⟩
      -- If `a₁ ∈ W.support`, then `W.takeUntil a₁` is a path from `a` to `a₁` starting with
      -- `W.getVert 1`,
      -- while `cons ha1_adj.symm nil` is a length-1 path from `a` to `a₁`, contradicting tree path
      -- uniqueness!
      have ht := hW.takeUntil hmem
      have h1path : (SimpleGraph.Walk.cons ha1_adj.symm SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by rw [SimpleGraph.Walk.support_nil, List.mem_singleton]; exact G.ne_of_adj ha1_adj.symm)
      have heq_w : W.takeUntil a₁ hmem = SimpleGraph.Walk.cons ha1_adj.symm SimpleGraph.Walk.nil :=
        (hG.uniquePath_eq_of_isPath ht).trans (hG.uniquePath_eq_of_isPath h1path).symm
      have hgv1 : (W.takeUntil a₁ hmem).getVert 1 = a₁ := by rw [heq_w]; rfl
      have hlen1 : (W.takeUntil a₁ hmem).length = 1 := by rw [heq_w]; rfl
      have happ := SimpleGraph.Walk.take_spec W hmem
      have hgv_W : W.getVert 1 = (W.takeUntil a₁ hmem).getVert 1 := by
        conv_lhs => rw [← happ]
        rw [SimpleGraph.Walk.getVert_append]
        simp only [hlen1, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
          SimpleGraph.Walk.getVert_zero, hgv1]
      exact ha1_ne (hgv_W.trans hgv1).symm
    by_cases hu2 : G.degree u = 2
    · obtain ⟨u₁, hadj, hu1_not⟩ := hstep_left p hp hlen hu2
      let p' : G.Walk u₁ v := SimpleGraph.Walk.cons hadj p
      have hp' : p'.IsPath := SimpleGraph.Walk.IsPath.cons hp hu1_not
      have hint' : ∀ i, 0 < i → i < p'.length → G.degree (p'.getVert i) = 2 := by
        intro i hi1 hi2
        rcases i with _ | i
        · omega
        · by_cases hi0 : i = 0
          · subst hi0
            have hgv0 : p'.getVert 1 = u := by
              simp only [p', SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
            rw [congrArg (fun v => G.degree v) hgv0]
            exact hu2
          · simp only [p', SimpleGraph.Walk.getVert_cons_succ]
            exact hint i (by omega) (by simp only [p', SimpleGraph.Walk.length_cons] at hi2; omega)
      have hle' : Fintype.card V - p'.length ≤ n := by
        simp only [p', SimpleGraph.Walk.length_cons]; omega
      obtain ⟨u', v', q, hq2, hqlen, hqsub, _, hqv, _, hqclass⟩ :=
        ih p' hp' (by simp only [p', SimpleGraph.Walk.length_cons]; omega) hint' hle'
      refine ⟨u', v', q, hq2, by simp only [p', SimpleGraph.Walk.length_cons] at hqlen; omega,
        fun x hx => hqsub (List.mem_cons_of_mem _ hx), fun h => absurd hu2 h, hqv,
        fun _ => by simp only [p', SimpleGraph.Walk.length_cons] at hqlen; omega, hqclass⟩
    · by_cases hv2 : G.degree v = 2
      · have hrev_int : ∀ i, 0 < i → i < p.reverse.length →
            G.degree (p.reverse.getVert i) = 2 := by
          intro i hi1 hi2
          rw [SimpleGraph.Walk.length_reverse] at hi2
          rw [congrArg (fun v => G.degree v) (SimpleGraph.Walk.getVert_reverse p i)]
          exact hint (p.length - i) (by omega) (by omega)
        obtain ⟨v₁, hadj, hv1_not⟩ := hstep_left p.reverse hp.reverse
          (by rw [SimpleGraph.Walk.length_reverse]; exact hlen) hv2
        let p' : G.Walk u v₁ := (SimpleGraph.Walk.cons hadj p.reverse).reverse
        have hp' : p'.IsPath := (SimpleGraph.Walk.IsPath.cons hp.reverse hv1_not).reverse
        have hp'_len : p'.length = p.length + 1 := by
          simp only [p', SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]
        have hint' : ∀ i, 0 < i → i < p'.length → G.degree (p'.getVert i) = 2 := by
          intro i hi1 hi2
          have hgv1 : p'.getVert i =
              (SimpleGraph.Walk.cons hadj p.reverse).getVert
                ((SimpleGraph.Walk.cons hadj p.reverse).length - i) :=
            SimpleGraph.Walk.getVert_reverse (SimpleGraph.Walk.cons hadj p.reverse) i
          have hlen_c : (SimpleGraph.Walk.cons hadj p.reverse).length = p.length + 1 := by
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
          have hsub : (SimpleGraph.Walk.cons hadj p.reverse).length - i = (p.length - i) + 1 := by
            omega
          have hgv2 : p'.getVert i = p.reverse.getVert (p.length - i) := by
            rw [hgv1, hsub, SimpleGraph.Walk.getVert_cons_succ]
          by_cases hil : i = p.length
          · subst hil
            have hgv3 : p'.getVert p.length = v := by
              rw [hgv2, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
            rw [congrArg (fun v => G.degree v) hgv3]; exact hv2
          · have hgv3 : p'.getVert i = p.getVert i := by
              rw [hgv2, SimpleGraph.Walk.getVert_reverse p (p.length - i),
                show p.length - (p.length - i) = i by omega]
            rw [congrArg (fun v => G.degree v) hgv3]
            exact hint i hi1 (by omega)
        have hsub_p : p.support ⊆ p'.support := fun x hx => by
          dsimp only [p']
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (by
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hx)
        obtain ⟨u', v', q, hq2, hqlen, hqsub, hqu, _, _, hqclass⟩ :=
          ih p' hp' (by omega) hint' (by omega)
        refine ⟨u', v', q, hq2, by omega, fun x hx => hqsub (hsub_p hx), hqu,
          fun h => absurd hv2 h, fun _ => by omega, hqclass⟩
      · -- Both `u` and `v` have degree `≠ 2`!
        have hp2 : IsTwoPath G p.length p := ⟨hp, rfl, hlen, hu2, hv2, hint⟩
        have hpos_u : 1 ≤ G.degree u := by
          have : G.Adj u (p.getVert 1) := by
            simpa [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨p.getVert 1, (SimpleGraph.mem_neighborFinset _ _ _).mpr this⟩
        have hpos_v : 1 ≤ G.degree v := by
          have : G.Adj v (p.getVert (p.length - 1)) := by
            have := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
            rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at this
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr
            ⟨p.getVert (p.length - 1), (SimpleGraph.mem_neighborFinset _ _ _).mpr this⟩
        refine ⟨u, v, p, hp2, le_rfl, fun _ h => h, fun _ => rfl, fun _ => rfl,
          fun h => by rcases h with h | h <;> contradiction, ?_⟩
        by_cases hu1 : G.degree u = 1
        · by_cases hv1 : G.degree v = 1
          · exact absurd (tree_path_not_both_leaves hG.1 hsrc p hp hlen hint hu1 hv1) id
          · right; left
            refine ⟨⟨hp.reverse, by simp, hlen, hv2, hu2, fun i hi1 hi2 => by
              rw [congrArg (fun v => G.degree v) (SimpleGraph.Walk.getVert_reverse p i)]
              exact hint (p.length -
                i) (by omega) (by omega)⟩, by simp only [IsSource_def]; omega, hu1⟩
        · by_cases hv1 : G.degree v = 1
          · left; exact ⟨hp2, by simp only [IsSource_def]; omega, hv1⟩
          · right; right; omega

/-- Helper: in any finite tree, two rays ending at the SAME leaf `ℓ` MUST have the same length
and the same source! -/
theorem tree_ray_unique_of_leaf {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {s₁ s₂ ℓ : V} {t₁ t₂ : ℕ} {p₁ : G.Walk s₁ ℓ} {p₂ : G.Walk s₂ ℓ}
    (hr₁ : IsRay G t₁ p₁) (hr₂ : IsRay G t₂ p₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  classical
  -- Step backwards from `ℓ` (`p₁.reverse` and `p₂.reverse` start at `ℓ` and match at every step
  -- `j ≤ min t₁ t₂` because `deg ℓ = 1` and every internal vertex has `deg = 2`!).
  have hmatch : ∀ j, j ≤ t₁ → j ≤ t₂ → p₁.reverse.getVert j = p₂.reverse.getVert j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj1 hj2
      match j with
      | 0 => simp
      | 1 =>
        have hlen1 : p₁.reverse.length = t₁ := by
          rw [SimpleGraph.Walk.length_reverse]; exact hr₁.1.2.1
        have hlen2 : p₂.reverse.length = t₂ := by
          rw [SimpleGraph.Walk.length_reverse]; exact hr₂.1.2.1
        have hadj1 : G.Adj (p₁.reverse.getVert 0) (p₁.reverse.getVert 1) :=
          p₁.reverse.adj_getVert_succ (i := 0) (by omega)
        have hadj2 : G.Adj (p₁.reverse.getVert 0) (p₂.reverse.getVert 1) := by
          have h0 : p₁.reverse.getVert 0 = p₂.reverse.getVert 0 := by simp
          rw [h0]; exact p₂.reverse.adj_getVert_succ (i := 0) (by omega)
        have hdeg1 : (G.neighborFinset (p₁.reverse.getVert 0)).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, p₁.reverse.getVert_zero]; exact hr₁.2.2
        rcases Finset.card_eq_one.mp hdeg1 with ⟨c, hc⟩
        have m1 : p₁.reverse.getVert 1 ∈ ({c} : Finset V) := by
          rw [← hc]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj1
        have m2 : p₂.reverse.getVert 1 ∈ ({c} : Finset V) := by
          rw [← hc]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj2
        rw [Finset.mem_singleton] at m1 m2
        exact m1.trans m2.symm
      | j' + 2 =>
        have hlen1 : p₁.reverse.length = t₁ := by
          rw [SimpleGraph.Walk.length_reverse]; exact hr₁.1.2.1
        have hlen2 : p₂.reverse.length = t₂ := by
          rw [SimpleGraph.Walk.length_reverse]; exact hr₂.1.2.1
        have hprev := ih (j' + 1) (by omega) (by omega) (by omega)
        have hpprev := ih j' (by omega) (by omega) (by omega)
        have hadj1 : G.Adj (p₁.reverse.getVert (j' + 1)) (p₁.reverse.getVert (j' + 2)) :=
          p₁.reverse.adj_getVert_succ (i := j' + 1) (by omega)
        have hadj2 : G.Adj (p₁.reverse.getVert (j' + 1)) (p₂.reverse.getVert (j' + 2)) := by
          rw [hprev]; exact p₂.reverse.adj_getVert_succ (i := j' + 1) (by omega)
        have hdeg2 : (G.neighborFinset (p₁.reverse.getVert (j' + 1))).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            congrArg (fun v => G.degree v) (SimpleGraph.Walk.getVert_reverse p₁ (j' + 1))]
          exact hr₁.1.2.2.2.2.2 (p₁.length - (j' + 1)) (by rw [hr₁.1.2.1]; omega)
            (by rw [hr₁.1.2.1]; omega)
        have hback1 : G.Adj (p₁.reverse.getVert (j' + 1)) (p₁.reverse.getVert j') :=
          (p₁.reverse.adj_getVert_succ (i := j') (by omega)).symm
        have hne1 : p₁.reverse.getVert j' ≠ p₁.reverse.getVert (j' + 2) := fun h => by
          rw [SimpleGraph.Walk.getVert_eq_support_getElem p₁.reverse (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem p₁.reverse (by omega)] at h
          have := hr₁.1.1.reverse.support_nodup.getElem_inj_iff.mp h; omega
        have hne2 : p₁.reverse.getVert j' ≠ p₂.reverse.getVert (j' + 2) := by
          rw [hpprev]
          intro h
          rw [SimpleGraph.Walk.getVert_eq_support_getElem p₂.reverse (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem p₂.reverse (by omega)] at h
          have := hr₂.1.1.reverse.support_nodup.getElem_inj_iff.mp h; omega
        have hsub : ({p₁.reverse.getVert j', p₁.reverse.getVert (j' + 2)} : Finset V) ⊆
            G.neighborFinset (p₁.reverse.getVert (j' + 1)) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hback1
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj1
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne1, hdeg2])
        have m2 : p₂.reverse.getVert (j' + 2) ∈
            ({p₁.reverse.getVert j', p₁.reverse.getVert (j' + 2)} : Finset V) := by
          rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj2
        simp only [Finset.mem_insert, Finset.mem_singleton] at m2
        rcases m2 with h | h
        · exact absurd h.symm hne2
        · exact h.symm
  have ht_eq : t₁ = t₂ := by
    have ht1_pos : 1 ≤ t₁ := hr₁.1.2.2.1
    have ht2_pos : 1 ≤ t₂ := hr₂.1.2.2.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := hmatch t₁ le_rfl (by omega)
      have h1 : p₁.reverse.getVert t₁ = s₁ := by
        rw [← hr₁.1.2.1, ← SimpleGraph.Walk.length_reverse p₁, SimpleGraph.Walk.getVert_length]
      have h2 := SimpleGraph.Walk.getVert_reverse p₂ t₁
      rw [h1, h2] at hm
      have hd2 := hr₂.1.2.2.2.2.2 (p₂.length - t₁) (by rw [hr₂.1.2.1]; omega)
        (by rw [hr₂.1.2.1]; omega)
      have h3 : 3 ≤ G.degree s₁ := hr₁.2.1
      rw [hm] at h3; omega
    · have hm := hmatch t₂ (by omega) le_rfl
      have h2 : p₂.reverse.getVert t₂ = s₂ := by
        rw [← hr₂.1.2.1, ← SimpleGraph.Walk.length_reverse p₂, SimpleGraph.Walk.getVert_length]
      have h1 := SimpleGraph.Walk.getVert_reverse p₁ t₂
      rw [h2, h1] at hm
      have hd1 := hr₁.1.2.2.2.2.2 (p₁.length - t₂) (by rw [hr₁.1.2.1]; omega)
        (by rw [hr₁.1.2.1]; omega)
      have h3 : 3 ≤ G.degree s₂ := hr₂.2.1
      rw [← hm] at h3; omega
  subst ht_eq
  refine ⟨rfl, ?_⟩
  have hm := hmatch t₁ le_rfl le_rfl
  have h1 : p₁.reverse.getVert t₁ = s₁ := by
    rw [← hr₁.1.2.1, ← SimpleGraph.Walk.length_reverse p₁, SimpleGraph.Walk.getVert_length]
  have h2 : p₂.reverse.getVert t₁ = s₂ := by
    rw [← hr₂.1.2.1, ← SimpleGraph.Walk.length_reverse p₂, SimpleGraph.Walk.getVert_length]
  rw [h1, h2] at hm
  exact hm

/-- Helper: in any finite tree, two `2`-paths sharing an internal vertex `w` (`G.degree w = 2`)
MUST have the same length! -/
theorem tree_twoPath_len_eq_of_common_deg2 {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {u₁ v₁ u₂ v₂ : V} {t₁ t₂ : ℕ}
    {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂}
    (hp₁ : IsTwoPath G t₁ p₁) (hp₂ : IsTwoPath G t₂ p₂)
    {w : V} (hw₁ : w ∈ p₁.support) (hw₂ : w ∈ p₂.support) (hdw : G.degree w = 2) :
    t₁ = t₂ := by
  classical
  have hdir : ∀ {a₁ b₁ a₂ b₂ : V} {k₁ k₂ : ℕ} (q₁ : G.Walk a₁ b₁) (q₂ : G.Walk a₂ b₂),
      IsTwoPath G k₁ q₁ → IsTwoPath G k₂ q₂ →
      ∀ i₁ i₂, 0 < i₁ → i₁ < k₁ → 0 < i₂ → i₂ < k₂ →
        q₁.getVert i₁ = q₂.getVert i₂ →
        q₁.getVert (i₁ + 1) = q₂.getVert (i₂ + 1) →
        k₁ - i₁ = k₂ - i₂ := by
    intro a₁ b₁ a₂ b₂ k₁ k₂ q₁ q₂ hq₁ hq₂ i₁ i₂ hi1a hi1b hi2a hi2b heq0 heq1
    have hstep : ∀ d, i₁ + d ≤ k₁ → i₂ + d ≤ k₂ →
        q₁.getVert (i₁ + d) = q₂.getVert (i₂ + d) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro hd1 hd2
        match d with
        | 0 => simpa using heq0
        | 1 => simpa using heq1
        | d' + 2 =>
          have hcur := ih (d' + 1) (by omega) (by omega) (by omega)
          have hprv := ih d' (by omega) (by omega) (by omega)
          have hdeg2 : (G.neighborFinset (q₁.getVert (i₁ + (d' + 1)))).card = 2 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact hq₁.2.2.2.2.2 (i₁ + (d' + 1)) (by omega) (by omega)
          have hadj_prv : G.Adj (q₁.getVert (i₁ + (d' + 1))) (q₁.getVert (i₁ + d')) := by
            have := (q₁.adj_getVert_succ (i := i₁ + d') (by rw [hq₁.2.1]; omega)).symm
            rwa [show i₁ + d' + 1 = i₁ + (d' + 1) by omega] at this
          have hadj_nxt1 : G.Adj (q₁.getVert (i₁ + (d' + 1))) (q₁.getVert (i₁ + (d' + 2))) := by
            have := q₁.adj_getVert_succ (i := i₁ + (d' + 1)) (by rw [hq₁.2.1]; omega)
            rwa [show i₁ + (d' + 1) + 1 = i₁ + (d' + 2) by omega] at this
          have hadj_nxt2 : G.Adj (q₁.getVert (i₁ + (d' + 1))) (q₂.getVert (i₂ + (d' + 2))) := by
            rw [hcur]
            have := q₂.adj_getVert_succ (i := i₂ + (d' + 1)) (by rw [hq₂.2.1]; omega)
            rwa [show i₂ + (d' + 1) + 1 = i₂ + (d' + 2) by omega] at this
          have hne1 : q₁.getVert (i₁ + d') ≠ q₁.getVert (i₁ + (d' + 2)) := fun h => by
            rw [SimpleGraph.Walk.getVert_eq_support_getElem q₁ (by rw [hq₁.2.1]; omega),
              SimpleGraph.Walk.getVert_eq_support_getElem q₁ (by rw [hq₁.2.1]; omega)] at h
            have := hq₁.1.support_nodup.getElem_inj_iff.mp h; omega
          have hne2 : q₁.getVert (i₁ + d') ≠ q₂.getVert (i₂ + (d' + 2)) := by
            rw [hprv]; intro h
            rw [SimpleGraph.Walk.getVert_eq_support_getElem q₂ (by rw [hq₂.2.1]; omega),
              SimpleGraph.Walk.getVert_eq_support_getElem q₂ (by rw [hq₂.2.1]; omega)] at h
            have := hq₂.1.support_nodup.getElem_inj_iff.mp h; omega
          have hsub : ({q₁.getVert (i₁ + d'), q₁.getVert (i₁ + (d' + 2))} : Finset V) ⊆
              G.neighborFinset (q₁.getVert (i₁ + (d' + 1))) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_prv
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_nxt1
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne1, hdeg2])
          have hm2 : q₂.getVert (i₂ + (d' + 2)) ∈
              ({q₁.getVert (i₁ + d'), q₁.getVert (i₁ + (d' + 2))} : Finset V) := by
            rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_nxt2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
          rcases hm2 with h | h
          · exact absurd h.symm hne2
          · exact h.symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := hstep (k₁ - i₁) (by omega) (by omega)
      have h1 : q₁.getVert (i₁ + (k₁ - i₁)) = b₁ := by
        rw [show i₁ + (k₁ - i₁) = q₁.length by rw [hq₁.2.1]; omega, q₁.getVert_length]
      rw [h1] at hm
      exact hq₁.2.2.2.2.1 (hm ▸ hq₂.2.2.2.2.2 (i₂ + (k₁ - i₁)) (by omega) (by omega))
    · have hm := hstep (k₂ - i₂) (by omega) (by omega)
      have h2 : q₂.getVert (i₂ + (k₂ - i₂)) = b₂ := by
        rw [show i₂ + (k₂ - i₂) = q₂.length by rw [hq₂.2.1]; omega, q₂.getVert_length]
      rw [h2] at hm
      exact hq₂.2.2.2.2.1 (hm ▸ hq₁.2.2.2.2.2 (i₁ + (k₂ - i₂)) (by omega) (by omega))
  obtain ⟨i₁, hi1_eq, hi1_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw₁
  obtain ⟨i₂, hi2_eq, hi2_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw₂
  have hi1_0 : 0 < i₁ := by
    by_contra h; have h0 : i₁ = 0 := by omega
    subst h0; rw [p₁.getVert_zero] at hi1_eq; exact hp₁.2.2.2.1 (hi1_eq ▸ hdw)
  have hi1_L : i₁ < t₁ := by
    have hlen1 := hp₁.2.1
    by_contra h; have hL : i₁ = p₁.length := by omega
    subst hL; rw [p₁.getVert_length] at hi1_eq; exact hp₁.2.2.2.2.1 (hi1_eq ▸ hdw)
  have hi2_0 : 0 < i₂ := by
    by_contra h; have h0 : i₂ = 0 := by omega
    subst h0; rw [p₂.getVert_zero] at hi2_eq; exact hp₂.2.2.2.1 (hi2_eq ▸ hdw)
  have hi2_L : i₂ < t₂ := by
    have hlen2 := hp₂.2.1
    by_contra h; have hL : i₂ = p₂.length := by omega
    subst hL; rw [p₂.getVert_length] at hi2_eq; exact hp₂.2.2.2.2.1 (hi2_eq ▸ hdw)
  -- The two neighbours of `w` are `{p₁[i₁-1], p₁[i₁+1]} = {p₂[i₂-1], p₂[i₂+1]}`!
  have hrev_tp : ∀ {a b : V} {k : ℕ} (q : G.Walk a b), IsTwoPath G k q → IsTwoPath G k q.reverse :=
    fun q hq => ⟨hq.1.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hq.2.1, hq.2.2.1,
      hq.2.2.2.2.1, hq.2.2.2.1, fun i hi1 hi2 => by
        rw [congrArg (fun v => G.degree v) (SimpleGraph.Walk.getVert_reverse q i)]
        exact hq.2.2.2.2.2 (q.length - i) (by rw [hq.2.1]; omega) (by rw [hq.2.1]; omega)⟩
  have hnbr2 : p₁.getVert (i₁ + 1) = p₂.getVert (i₂ + 1) ∨
      p₁.getVert (i₁ + 1) = p₂.getVert (i₂ - 1) := by
    have hdeg2 : (G.neighborFinset w).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdw
    have hadj_a : G.Adj w (p₂.getVert (i₂ - 1)) := by
      rw [← hi2_eq]; have := (p₂.adj_getVert_succ (i := i₂ - 1) (by rw [hp₂.2.1]; omega)).symm
      rwa [show i₂ - 1 + 1 = i₂ by omega] at this
    have hadj_b : G.Adj w (p₂.getVert (i₂ + 1)) := by
      rw [← hi2_eq]; exact p₂.adj_getVert_succ (by rw [hp₂.2.1]; omega)
    have hadj_c : G.Adj w (p₁.getVert (i₁ + 1)) := by
      rw [← hi1_eq]; exact p₁.adj_getVert_succ (by rw [hp₁.2.1]; omega)
    have hne : p₂.getVert (i₂ - 1) ≠ p₂.getVert (i₂ + 1) := fun h => by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem p₂ (by rw [hp₂.2.1]; omega),
        SimpleGraph.Walk.getVert_eq_support_getElem p₂ (by rw [hp₂.2.1]; omega)] at h
      have := hp₂.1.support_nodup.getElem_inj_iff.mp h; omega
    have hsub : ({p₂.getVert (i₂ - 1), p₂.getVert (i₂ + 1)} : Finset V) ⊆ G.neighborFinset w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_a
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_b
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hdeg2])
    have hm : p₁.getVert (i₁ + 1) ∈ ({p₂.getVert (i₂ - 1), p₂.getVert (i₂ + 1)} : Finset V) := by
      rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_c
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hnbr_prev : ∀ {x y : V}, G.Adj w x → G.Adj w y → x ≠ y →
      p₁.getVert (i₁ - 1) = x ∨ p₁.getVert (i₁ - 1) = y := by
    intro x y hwx hwy hxy
    have hdeg2 : (G.neighborFinset w).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdw
    have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hwy
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, hdeg2])
    have hadj_p : G.Adj w (p₁.getVert (i₁ - 1)) := by
      rw [← hi1_eq]; have := (p₁.adj_getVert_succ (i := i₁ - 1) (by rw [hp₁.2.1]; omega)).symm
      rwa [show i₁ - 1 + 1 = i₁ by omega] at this
    have hm : p₁.getVert (i₁ - 1) ∈ ({x, y} : Finset V) := by
      rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_p
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hne1 : p₁.getVert (i₁ - 1) ≠ p₁.getVert (i₁ + 1) := fun h => by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p₁ (by rw [hp₁.2.1]; omega),
      SimpleGraph.Walk.getVert_eq_support_getElem p₁ (by rw [hp₁.2.1]; omega)] at h
    have := hp₁.1.support_nodup.getElem_inj_iff.mp h; omega
  have hne2 : p₂.getVert (i₂ - 1) ≠ p₂.getVert (i₂ + 1) := fun h => by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p₂ (by rw [hp₂.2.1]; omega),
      SimpleGraph.Walk.getVert_eq_support_getElem p₂ (by rw [hp₂.2.1]; omega)] at h
    have := hp₂.1.support_nodup.getElem_inj_iff.mp h; omega
  have hadj2_m : G.Adj w (p₂.getVert (i₂ - 1)) := by
    rw [← hi2_eq]; have := (p₂.adj_getVert_succ (i := i₂ - 1) (by rw [hp₂.2.1]; omega)).symm
    rwa [show i₂ - 1 + 1 = i₂ by omega] at this
  have hadj2_p : G.Adj w (p₂.getVert (i₂ + 1)) := by
    rw [← hi2_eq]; exact p₂.adj_getVert_succ (by rw [hp₂.2.1]; omega)
  rcases hnbr2 with hfwd | hrev
  · have htail := hdir p₁ p₂ hp₁ hp₂ i₁ i₂ hi1_0 hi1_L hi2_0 hi2_L (hi1_eq.trans hi2_eq.symm) hfwd
    have hback_eq : p₁.getVert (i₁ - 1) = p₂.getVert (i₂ - 1) := by
      rcases hnbr_prev hadj2_m hadj2_p hne2 with h | h
      · exact h
      · exact absurd (h.trans hfwd.symm) hne1
    have hhead := hdir p₁.reverse p₂.reverse (hrev_tp p₁ hp₁) (hrev_tp p₂ hp₂)
      (t₁ - i₁) (t₂ - i₂) (by omega) (by omega) (by omega) (by omega)
      (by
        rw [SimpleGraph.Walk.getVert_reverse p₁ (t₁ - i₁),
          SimpleGraph.Walk.getVert_reverse p₂ (t₂ - i₂),
          show p₁.length - (t₁ - i₁) = i₁ by rw [hp₁.2.1]; omega,
          show p₂.length - (t₂ - i₂) = i₂ by rw [hp₂.2.1]; omega]
        exact hi1_eq.trans hi2_eq.symm)
      (by
        rw [SimpleGraph.Walk.getVert_reverse p₁ (t₁ - i₁ + 1),
          SimpleGraph.Walk.getVert_reverse p₂ (t₂ - i₂ + 1),
          show p₁.length - (t₁ - i₁ + 1) = i₁ - 1 by rw [hp₁.2.1]; omega,
          show p₂.length - (t₂ - i₂ + 1) = i₂ - 1 by rw [hp₂.2.1]; omega]
        exact hback_eq)
    omega
  · have htail := hdir p₁ p₂.reverse hp₁ (hrev_tp p₂ hp₂) i₁ (t₂ - i₂) hi1_0 hi1_L
      (by omega) (by omega)
      (by
        rw [SimpleGraph.Walk.getVert_reverse p₂ (t₂ - i₂),
          show p₂.length - (t₂ - i₂) = i₂ by rw [hp₂.2.1]; omega]
        exact hi1_eq.trans hi2_eq.symm)
      (by
        rw [SimpleGraph.Walk.getVert_reverse p₂ (t₂ - i₂ + 1),
          show p₂.length - (t₂ - i₂ + 1) = i₂ - 1 by rw [hp₂.2.1]; omega]
        exact hrev)
    have hback_eq : p₁.getVert (i₁ - 1) = p₂.getVert (i₂ + 1) := by
      rcases hnbr_prev hadj2_m hadj2_p hne2 with h | h
      · exact absurd (h.trans hrev.symm) hne1
      · exact h
    have hhead := hdir p₁.reverse p₂ (hrev_tp p₁ hp₁) hp₂ (t₁ - i₁) i₂
      (by omega) (by omega) hi2_0 hi2_L
      (by
        rw [SimpleGraph.Walk.getVert_reverse p₁ (t₁ - i₁),
          show p₁.length - (t₁ - i₁) = i₁ by rw [hp₁.2.1]; omega]
        exact hi1_eq.trans hi2_eq.symm)
      (by
        rw [SimpleGraph.Walk.getVert_reverse p₁ (t₁ - i₁ + 1),
          show p₁.length - (t₁ - i₁ + 1) = i₁ - 1 by rw [hp₁.2.1]; omega]
        exact hback_eq)
    omega

end TreeTwoPathTools

end Papers.arxiv_2301_01696
