module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v2), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07467.SublinearExpander
public import Papers.arxiv_2301_07467.WheelAndChain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Papers.arxiv_2301_07467.ChainClose

/-!
# Long Chains and Wheels in Sublinear Expanders (`arXiv:2301.07467v2`)

This module formalizes under standard Lean axioms the second and third steps of the wheel
construction in Komlós–Szemerédi `(ε₁, 15)`-sublinear expanders from `arXiv:2301.07467v2`:

1. **Prefix truncation of $\ell$-chains (`Chain.take`)**: truncating any `Chain G l` to its first
   `m ≤ l` cycle nodes and `m - 1` linking paths while preserving spine nodup and cycle-spine
   disjointness.
2. **Cycle depth-first search (`exists_long_chain_of_disjoint_cycles`)**: exploring a family of at
   least `t = n / p ^ 10` pairwise vertex-disjoint simple cycles of length in `[p ^ 5, p ^ 6]`
   via short expander paths of length at most `r = (2 / ε₁) * (log n) ^ 3` to construct an
   `l`-chain with `l ≥ t / p ^ 3`.
3. **Closing long chains into wheels (`exists_wheel_of_chain`)**: connecting the prefix and suffix
   halves of an `m`-chain (`m ≥ t / p ^ 3`) by a short path avoiding the middle cycles and all
   linking paths, then invoking `Chain.closeToWheel` to obtain an `l`-wheel with `l ≥ 2 * t / p ^ 6`
   (and combining both steps into `exists_wheel_of_disjoint_cycles`).

## Main declarations

- `Papers.«arxiv-2301.07467».Chain.take`
- `Papers.«arxiv-2301.07467».exists_long_chain_of_disjoint_cycles`,
  `Papers.«arxiv-2301.07467».exists_exact_chain_of_disjoint_cycles`,
  `Papers.«arxiv-2301.07467».exists_long_chain_of_disjoint_hamiltonianSubsets`
- `Papers.«arxiv-2301.07467».exists_wheel_of_chain`,
  `Papers.«arxiv-2301.07467».exists_wheel_of_exact_chain`,
  `Papers.«arxiv-2301.07467».exists_wheel_of_disjoint_cycles`,
  `Papers.«arxiv-2301.07467».exists_wheel_of_disjoint_hamiltonianSubsets`

## Source correspondence

- Section 3, Step 2 (`main.tex`, `arXiv:2301.07467v2`, lines 556–606, Proposition 3.2
  `\label{find chain}`):
  `exists_long_chain_of_disjoint_cycles`, `exists_exact_chain_of_disjoint_cycles`,
  `exists_long_chain_of_disjoint_hamiltonianSubsets`.
- Section 3, Step 3 (`main.tex`, `arXiv:2301.07467v2`, lines 609–634, Proposition 3.3
  `\label{prop:wheel}`):
  `exists_wheel_of_chain`, `exists_wheel_of_exact_chain`, `exists_wheel_of_disjoint_cycles`,
  `exists_wheel_of_disjoint_hamiltonianSubsets`.
-/

@[expose] public section

open Finset Function SimpleGraph
open scoped BigOperators Nat

namespace Papers.arxiv_2301_07467

universe u

/-! ### 1. Prefix Truncation of $\ell$-Chains and Minimal Subpath Helpers -/

section ChainTakeAndWalkHelpers

variable {V : Type*}

private lemma internalVertsList_copy {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    CycleNode.internalVertsList (p.copy hu hv) = CycleNode.internalVertsList p := by
  subst hu hv; rfl

private lemma walk_dropLast_eq_cons_internalVertsList {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : ¬p.Nil) :
    p.support.dropLast = u :: CycleNode.internalVertsList p := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hne
  | cons _ q => exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)

private lemma head_mem_dropLast_of_not_nil {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hne : ¬p.Nil) : u ∈ p.support.dropLast := by
  rw [walk_dropLast_eq_cons_internalVertsList p hne]; exact List.mem_cons_self

private lemma singleton_sublist_of_mem {α : Type*} {x : α} {l : List α} (hx : x ∈ l) :
    [x].Sublist l := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact List.cons_sublist_cons.mpr (List.nil_sublist t)
    · exact List.Sublist.cons a (ih hmem)

private def prefixChainSeg {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (m : ℕ) (hm : m ≤ l)
    (i : Fin m) : List V :=
  (C.nodes (Fin.castLE hm i)).inV ::
    if hi : i.1 + 1 < m then
      (C.links (Fin.castLE hm i) (lt_of_lt_of_le hi hm)).support.dropLast
    else [(C.nodes (Fin.castLE hm i)).outV]

private lemma prefixChainSeg_step_sublist {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    {k : ℕ} (hk : k + 1 ≤ l) :
    (List.flatten (List.ofFn (prefixChainSeg C k (Nat.le_of_succ_le hk)))).Sublist
      (List.flatten (List.ofFn (prefixChainSeg C (k + 1) hk))) := by
  cases k with
  | zero => simp
  | succ d =>
    have hk_d : d + 1 ≤ l := Nat.le_of_succ_le hk
    rw [List.ofFn_succ' (f := prefixChainSeg C (d + 1) hk_d),
      List.ofFn_succ' (f := prefixChainSeg C (d + 2) hk),
      List.ofFn_succ' (f := fun i : Fin (d + 1) ↦ prefixChainSeg C (d + 2) hk i.castSucc),
      List.concat_eq_append, List.concat_eq_append, List.concat_eq_append,
      List.flatten_append, List.flatten_append, List.flatten_append, List.append_assoc]
    have hpre : (fun i : Fin d ↦ prefixChainSeg C (d + 1) hk_d i.castSucc) =
        (fun i : Fin d ↦ prefixChainSeg C (d + 2) hk i.castSucc.castSucc) := by
      funext i
      have h1 : i.1 + 1 < d + 1 := Nat.add_lt_add_right i.2 1
      have h2 : i.1 + 1 < d + 2 := by omega
      simp only [prefixChainSeg, Fin.val_castSucc, h1, h2, ↓reduceDIte]; rfl
    rw [hpre]
    refine List.Sublist.append (List.Sublist.refl _) ?_
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    have hnot1 : ¬((Fin.last d).1 + 1 < d + 1) := by simp
    have hlt2 : ((Fin.last d).castSucc : Fin (d + 2)).1 + 1 < d + 2 := by simp
    have hleft : prefixChainSeg C (d + 1) hk_d (Fin.last d) =
        [(C.nodes ⟨d, by omega⟩).inV, (C.nodes ⟨d, by omega⟩).outV] := by
      simp only [prefixChainSeg, hnot1, ↓reduceDIte]; rfl
    have hmid : prefixChainSeg C (d + 2) hk (Fin.last d).castSucc =
        (C.nodes ⟨d, by omega⟩).inV ::
          (C.links ⟨d, by omega⟩ (by simp; omega)).support.dropLast := by
      simp only [prefixChainSeg, hlt2, ↓reduceDIte]; rfl
    obtain ⟨tl, hlast⟩ : ∃ tl, prefixChainSeg C (d + 2) hk (Fin.last (d + 1)) =
        (C.nodes ⟨d + 1, hk⟩).inV :: tl := ⟨_, rfl⟩
    rw [hleft, hmid, hlast, List.cons_append]
    refine List.cons_sublist_cons.mpr ?_
    let lnk := C.links ⟨d, by omega⟩ (show (⟨d, by omega⟩ : Fin l).1 + 1 < l by simp; omega)
    by_cases hnil : lnk.Nil
    · exact singleton_sublist_of_mem
        (List.mem_append_right _ (hnil.eq ▸ List.mem_cons_self))
    · exact singleton_sublist_of_mem
        (List.mem_append_left _ (head_mem_dropLast_of_not_nil lnk hnil))

private lemma take_spine_sublist {G : SimpleGraph V} {l : ℕ} (C : Chain G l) {m : ℕ}
    (hm : m ≤ l) :
    (List.flatten (List.ofFn (prefixChainSeg C m hm))).Sublist
      (List.flatten (List.ofFn fun i : Fin l ↦
        (C.nodes i).inV ::
          if hi : i.1 + 1 < l then (C.links i hi).support.dropLast else [(C.nodes i).outV])) := by
  have hind : ∀ k : ℕ, (hk : m ≤ k) → (hkl : k ≤ l) →
      (List.flatten (List.ofFn (prefixChainSeg C m (le_trans hk hkl)))).Sublist
        (List.flatten (List.ofFn (prefixChainSeg C k hkl))) := fun k hk ↦ by
    induction hk with
    | refl => exact fun _ ↦ List.Sublist.refl _
    | step _ ih =>
      exact fun hbl ↦ (ih (Nat.le_of_succ_le hbl)).trans (prefixChainSeg_step_sublist C hbl)
  exact hind l hm le_rfl

namespace Chain

/-- Truncate an $\ell$-chain `C : Chain G l` to its prefix of `m ≤ l` cycle nodes and `m - 1`
linking paths. -/
def take {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (m : ℕ) (hm : m ≤ l) : Chain G m where
  nodes i := C.nodes (Fin.castLE hm i)
  links i hi := C.links (Fin.castLE hm i) (lt_of_lt_of_le hi hm)
  links_isPath i hi := by exact C.links_isPath (Fin.castLE hm i) (lt_of_lt_of_le hi hm)
  spine_nodup := by exact C.spine_nodup.sublist (take_spine_sublist C hm)
  disjoint_cycle_spine i v hv hsp := by
    exact C.disjoint_cycle_spine (Fin.castLE hm i) v hv ((take_spine_sublist C hm).subset hsp)
  disjoint_cycles i j hij v hvi hvj := by
    exact C.disjoint_cycles (Fin.castLE hm i) (Fin.castLE hm j)
      (fun heq ↦ hij (Fin.castLE_injective hm heq)) v hvi hvj

/-- Cycle nodes of `C.take m hm` restrict `C.nodes` via `Fin.castLE`. -/
@[simp, grind =]
theorem take_nodes {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (m : ℕ) (hm : m ≤ l) (i : Fin m) :
    (C.take m hm).nodes i = C.nodes (Fin.castLE hm i) := rfl

/-- Linking paths of `C.take m hm` restrict `C.links` via `Fin.castLE`. -/
@[simp, grind =]
theorem take_links {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (m : ℕ) (hm : m ≤ l)
    (i : Fin m) (hi : i.1 + 1 < m) :
    (C.take m hm).links i hi = C.links (Fin.castLE hm i) (lt_of_lt_of_le hi hm) := rfl

/-- The vertex set of `C.take m hm` is contained in `C.verts`. -/
theorem verts_take_subset [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    (m : ℕ) (hm : m ≤ l) : (C.take m hm).verts ⊆ C.verts := by
  intro v hv
  rw [mem_verts_iff] at hv ⊢
  rcases hv with ⟨i, hcyc | ⟨hi, hlnk⟩⟩
  · exact ⟨Fin.castLE hm i, Or.inl hcyc⟩
  · exact ⟨Fin.castLE hm i, Or.inr ⟨lt_of_lt_of_le hi hm, hlnk⟩⟩

end Chain

private lemma mem_internalVertsList_iff {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {x : V} :
    x ∈ CycleNode.internalVertsList p ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  refine ⟨fun hx ↦ ⟨CycleNode.internalVertsList_subset_support p x hx,
    CycleNode.mem_internalVertsList_ne_endpoints hp hx⟩, ?_⟩
  rintro ⟨hx_sup, hxu, hxv⟩
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx_sup
    exact absurd hx_sup hxu
  | cons _ q =>
    change x ∈ q.support.dropLast
    simp only [Walk.support_cons, List.mem_cons] at hx_sup
    have hxq : x ∈ q.support := hx_sup.resolve_left hxu
    rw [← List.dropLast_append_getLast (Walk.support_ne_nil q), List.mem_append,
      List.mem_singleton, Walk.getLast_support] at hxq
    exact hxq.resolve_right hxv

private lemma card_internalVertsList_toFinset_le [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : #((CycleNode.internalVertsList p).toFinset) ≤ p.length := by
  calc #((CycleNode.internalVertsList p).toFinset)
      ≤ p.support.tail.dropLast.length := List.toFinset_card_le _
    _ = p.length - 1 := by
        rw [List.length_dropLast, List.length_tail, Walk.length_support]; omega
    _ ≤ p.length := Nat.sub_le _ _

private lemma card_cycle_support_toFinset [DecidableEq V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : #(c.support.toFinset) = c.length := by
  have hto : c.support.toFinset = c.support.tail.toFinset := by
    ext v
    rw [List.mem_toFinset, List.mem_toFinset, ← c.cons_tail_support, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ c.end_mem_tail_support hc.not_nil) id, Or.inr⟩
  rw [hto, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
  omega

private lemma exists_mem_support_ne_of_isCycle {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (v : V) : ∃ w ∈ c.support, w ≠ v := by
  classical
  have hcard : 3 ≤ #(c.support.toFinset) := by
    rw [card_cycle_support_toFinset hc]; exact hc.three_le_length
  have hne : (c.support.toFinset.erase v).Nonempty := by
    rw [← Finset.card_pos]
    have hge : #(c.support.toFinset) - 1 ≤ #(c.support.toFinset.erase v) :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨w, hw⟩ := hne
  exact ⟨w, List.mem_toFinset.mp (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩

private lemma exists_minimal_subpath_between {G : SimpleGraph V}
    {A B : Finset V} {u₀ v₀ : V} (P : G.Walk u₀ v₀) (hP : P.IsPath)
    (hu₀ : u₀ ∈ A) (hv₀ : v₀ ∈ B) :
    ∃ (u v : V) (Q : G.Walk u v),
      u ∈ A ∧ v ∈ B ∧ Q.IsPath ∧ Q.length ≤ P.length ∧
      (∀ w ∈ Q.support, w ∈ P.support) ∧
      (∀ w ∈ Q.support, w ≠ u → w ≠ v → w ∉ A ∧ w ∉ B) := by
  classical
  suffices ∀ n : ℕ, ∀ {u₀ v₀ : V} (P : G.Walk u₀ v₀), P.length = n →
      P.IsPath → u₀ ∈ A → v₀ ∈ B →
      ∃ (u v : V) (Q : G.Walk u v),
        u ∈ A ∧ v ∈ B ∧ Q.IsPath ∧ Q.length ≤ P.length ∧
        (∀ w ∈ Q.support, w ∈ P.support) ∧
        (∀ w ∈ Q.support, w ≠ u → w ≠ v → w ∉ A ∧ w ∉ B) from
    this P.length P rfl hP hu₀ hv₀
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u₀ v₀ P hn hP hu₀ hv₀
    by_cases hex : ∃ w ∈ P.support, w ≠ u₀ ∧ w ≠ v₀ ∧ (w ∈ A ∨ w ∈ B)
    · obtain ⟨w, hw, hwu, hwv, hwAB⟩ := hex
      let P₁ := P.takeUntil w hw
      let P₂ := P.dropUntil w hw
      have hsum : P₁.length + P₂.length = P.length := by
        rw [← Walk.length_append, P.take_spec hw]
      have h₁_pos : 0 < P₁.length := Nat.pos_iff_ne_zero.mpr fun h0 ↦
        hwu (Walk.length_eq_zero_iff.mp h0).eq.symm
      have h₂_pos : 0 < P₂.length := Nat.pos_iff_ne_zero.mpr fun h0 ↦
        hwv (Walk.length_eq_zero_iff.mp h0).eq
      rcases hwAB with hwA | hwB
      · obtain ⟨u, v, Q, hu, hv, hQ, hQlen, hQsup, hQint⟩ :=
          ih P₂.length (by omega) P₂ rfl (hP.dropUntil hw) hwA hv₀
        exact ⟨u, v, Q, hu, hv, hQ, by omega,
          fun x hx ↦ P.support_dropUntil_subset_support hw (hQsup x hx), hQint⟩
      · obtain ⟨u, v, Q, hu, hv, hQ, hQlen, hQsup, hQint⟩ :=
          ih P₁.length (by omega) P₁ rfl (hP.takeUntil hw) hu₀ hwB
        exact ⟨u, v, Q, hu, hv, hQ, by omega,
          fun x hx ↦ P.support_takeUntil_subset_support hw (hQsup x hx), hQint⟩
    · exact ⟨u₀, v₀, P, hu₀, hv₀, hP, le_rfl, fun _ hx ↦ hx, fun w hw hwu hwv ↦
        ⟨fun hwA ↦ hex ⟨w, hw, hwu, hwv, Or.inl hwA⟩,
          fun hwB ↦ hex ⟨w, hw, hwu, hwv, Or.inr hwB⟩⟩⟩

private lemma exists_short_walk_avoiding_finset [Fintype V]
    {H : SimpleGraph V} {ε₁ x : ℝ} {X X' W : Finset V}
    (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1) (hexp : IsSublinearExpander H ε₁ 15)
    (hx8 : 8 ≤ x) (hxX : x ≤ (#X : ℝ)) (hxX' : x ≤ (#X' : ℝ))
    (hW : (#W : ℝ) ≤ (1 / 4) * sublinearEps x ε₁ 15 * x) :
    ∃ (u v : V) (P : H.Walk u v),
      u ∈ X ∧ v ∈ X' ∧ P.IsPath ∧
      (P.length : ℝ) ≤ (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 ∧
      (∀ w ∈ P.support, w ∉ W) ∧
      (∀ w ∈ P.support, w ≠ u → w ≠ v → w ∉ X ∧ w ∉ X') := by
  classical
  obtain ⟨u₀, v₀, p₀, hu₀, hv₀, hp₀, hp₀_len⟩ :=
    exists_short_path_avoiding hε₀ hε₁ hexp hx8 hxX hxX' hW
  let f : H.induce (Wᶜ : Set V) →g H := (Embedding.induce (G := H) (Wᶜ : Set V)).toHom
  let P₀ := p₀.map f
  have hP₀_sup : P₀.support = p₀.support.map Subtype.val := Walk.support_map f p₀
  have hP₀_path : P₀.IsPath :=
    Walk.IsPath.mk' (hP₀_sup ▸ hp₀.support_nodup.map Subtype.val_injective)
  have hP₀_len : (P₀.length : ℝ) ≤ (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 := by
    dsimp [P₀]; rw [Walk.length_map]; exact hp₀_len
  have hP₀_avoid : ∀ w ∈ P₀.support, w ∉ W := fun w hw ↦ by
    rw [hP₀_sup, List.mem_map] at hw; obtain ⟨z, _, rfl⟩ := hw; exact z.2
  obtain ⟨u, v, Q, hu, hv, hQ, hQ_le, hQ_sup, hQ_int⟩ :=
    exists_minimal_subpath_between P₀ hP₀_path hu₀ hv₀
  exact ⟨u, v, Q, hu, hv, hQ, le_trans (Nat.cast_le.mpr hQ_le) hP₀_len,
    fun w hw ↦ hP₀_avoid w (hQ_sup w hw), hQ_int⟩

private lemma card_biUnion_ge_of_pairwiseDisjoint [DecidableEq V] {ι : Type*} (s : Finset ι)
    (f : ι → Finset V) {b : ℝ} (hdisj : Set.PairwiseDisjoint (s : Set ι) f)
    (hge : ∀ i ∈ s, b ≤ (#(f i) : ℝ)) : (#s : ℝ) * b ≤ (#(s.biUnion f) : ℝ) := by
  rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  calc (#s : ℝ) * b = ∑ _i ∈ s, b := by simp
    _ ≤ ∑ i ∈ s, (#(f i) : ℝ) := Finset.sum_le_sum hge

private lemma card_biUnion_le_mul [DecidableEq V] {ι : Type*} (s : Finset ι)
    (f : ι → Finset V) {b : ℝ} (hle : ∀ i ∈ s, (#(f i) : ℝ) ≤ b) :
    (#(s.biUnion f) : ℝ) ≤ (#s : ℝ) * b := by
  calc (#(s.biUnion f) : ℝ) ≤ ∑ i ∈ s, (#(f i) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, b := Finset.sum_le_sum hle
    _ = (#s : ℝ) * b := by simp

end ChainTakeAndWalkHelpers

/-! ### 2. Asymptotic Order Threshold and Polylogarithmic Parameter Inequalities -/

section ParameterBounds

private noncomputable def expanderLogCutoff (ε₁ : ℝ) : ℝ :=
  max (200 / ε₁ ^ 2) (100 * (17 ! : ℝ) * (20 / ε₁) ^ 16)

private noncomputable def expanderWheelThreshold (ε₁ : ℝ) : ℕ :=
  max 2 ⌈Real.exp (expanderLogCutoff ε₁)⌉₊

private lemma log_ge_expanderLogCutoff {ε₁ n : ℝ} {N : ℕ}
    (hN : expanderWheelThreshold ε₁ ≤ N) (hn_eq : n = (N : ℝ)) :
    expanderLogCutoff ε₁ ≤ Real.log n := by
  have hexp_le : Real.exp (expanderLogCutoff ε₁) ≤ n :=
    hn_eq ▸ le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
  simpa using Real.log_le_log (Real.exp_pos _) hexp_le

private lemma two_hundred_div_sq_le_log {ε₁ n : ℝ} {N : ℕ}
    (hN : expanderWheelThreshold ε₁ ≤ N) (hn_eq : n = (N : ℝ)) : 200 / ε₁ ^ 2 ≤ Real.log n :=
  le_trans (le_max_left _ _) (log_ge_expanderLogCutoff hN hn_eq)

private lemma four_thousand_le_p {ε₁ n : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) {N : ℕ}
    (hN : expanderWheelThreshold ε₁ ≤ N) (hn_eq : n = (N : ℝ)) :
    4000 ≤ (20 / ε₁) * Real.log n := by
  have hL := two_hundred_div_sq_le_log hN hn_eq
  have h1 : 200 ≤ 200 / ε₁ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : 20 ≤ 20 / ε₁ := by rw [le_div_iff₀ hε₀]; linarith
  nlinarith

private lemma four_thousand_mul_r_le_p_cube {ε₁ L : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) (hL : 0 ≤ L) :
    4000 * ((2 / ε₁) * L ^ 3) ≤ ((20 / ε₁) * L) ^ 3 := by
  have hpow : ε₁ ^ 3 ≤ ε₁ ^ 1 := pow_le_pow_of_le_one hε₀.le hε₁.le (by decide)
  have hdiv : 1 / ε₁ ≤ 1 / ε₁ ^ 3 := by
    rw [div_le_div_iff₀ hε₀ (by positivity)]; linarith [pow_one ε₁]
  have hL3 : 0 ≤ L ^ 3 := pow_nonneg hL 3
  calc 4000 * ((2 / ε₁) * L ^ 3) = 8000 * L ^ 3 * (1 / ε₁) := by ring
    _ ≤ 8000 * L ^ 3 * (1 / ε₁ ^ 3) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = ((20 / ε₁) * L) ^ 3 := by ring

private lemma hundred_mul_p_pow_sixteen_le_n {ε₁ n : ℝ} (hε₀ : 0 < ε₁) {N : ℕ}
    (hN : expanderWheelThreshold ε₁ ≤ N) (hn_eq : n = (N : ℝ)) :
    100 * ((20 / ε₁) * Real.log n) ^ 16 ≤ n := by
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hn_pos : 0 < n := by rw [hn_eq]; exact_mod_cast (show 0 < N by omega)
  let L := Real.log n
  have hL_cut : 100 * (17 ! : ℝ) * (20 / ε₁) ^ 16 ≤ L :=
    le_trans (le_max_right _ _) (log_ge_expanderLogCutoff hN hn_eq)
  have hL_nonneg : 0 ≤ L := le_trans (by positivity) hL_cut
  have hexp : L ^ 17 / (17 ! : ℝ) ≤ n := by
    simpa [L, Real.exp_log hn_pos] using Real.pow_div_factorial_le_exp L hL_nonneg 17
  have hfac_pos : (0 : ℝ) < (17 ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 17)
  have hdiv : 100 * (20 / ε₁) ^ 16 ≤ L / (17 ! : ℝ) := by rw [le_div_iff₀ hfac_pos]; linarith
  calc 100 * ((20 / ε₁) * L) ^ 16 = (100 * (20 / ε₁) ^ 16) * L ^ 16 := by ring
    _ ≤ (L / (17 ! : ℝ)) * L ^ 16 := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hL_nonneg 16)
    _ = L ^ 17 / (17 ! : ℝ) := by ring
    _ ≤ n := hexp

private lemma hundred_mul_K_mul_p_cube_le_quarter_sublinearEps {ε₁ n K : ℝ}
    (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) (hn1 : 1 < n) (hK : 0 < K)
    (hx8 : 8 ≤ K * ((20 / ε₁) * Real.log n) ^ 5) (hxn : K * ((20 / ε₁) * Real.log n) ^ 5 ≤ n) :
    100 * K * ((20 / ε₁) * Real.log n) ^ 3 ≤
      (1 / 4) * sublinearEps (K * ((20 / ε₁) * Real.log n) ^ 5) ε₁ 15 *
        (K * ((20 / ε₁) * Real.log n) ^ 5) := by
  let L := Real.log n; let p := (20 / ε₁) * L; let x := K * p ^ 5
  have hL_pos : 0 < L := Real.log_pos hn1
  have hx_ge : (15 : ℝ) / 5 ≤ x := by change (15 : ℝ) / 5 ≤ K * p ^ 5; linarith
  have hsub : sublinearEps x ε₁ 15 = ε₁ / (Real.log x) ^ 2 := by
    rw [sublinearEps_of_ge hx_ge, show 15 * x / 15 = x by ring]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by change 1 < K * p ^ 5; linarith)
  have hdiv_ge : ε₁ / L ^ 2 ≤ ε₁ / (Real.log x) ^ 2 :=
    div_le_div_of_nonneg_left hε₀.le (by positivity)
      (pow_le_pow_left₀ hlogx_pos.le (Real.log_le_log (by positivity) hxn) 2)
  calc 100 * K * p ^ 3 ≤ 100 * K * p ^ 3 * (1 / ε₁) :=
        le_mul_of_one_le_right (by positivity) (one_lt_one_div hε₀ hε₁).le
    _ = (1 / 4) * (ε₁ / L ^ 2) * (K * ((20 / ε₁) * L) ^ 5) := by
        dsimp [p]; field_simp [hε₀.ne', hL_pos.ne']; ring
    _ ≤ (1 / 4) * (ε₁ / (Real.log x) ^ 2) * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_ge (by positivity))
          (by positivity)
    _ = (1 / 4) * sublinearEps x ε₁ 15 * x := by rw [hsub]

end ParameterBounds

/-! ### 3. Cycle Depth-First Search and Long Chains -/

section CycleDFSAndChain

variable {V : Type*}

private structure CycleDFSState (H : SimpleGraph V) (T₀ : ℕ) where
  (s : ℕ) (idx : Fin s → Fin T₀) (inV outV : Fin s → V)
  links : (j : Fin s) → (hj : j.1 + 1 < s) → H.Walk (outV j) (inV ⟨j.1 + 1, hj⟩)
  (U X : Finset (Fin T₀)) (entryX : Fin T₀ → V) (usedInt : Finset V)

private def CycleDFSState.stackSet {H : SimpleGraph V} {T₀ : ℕ}
    (st : CycleDFSState H T₀) : Finset (Fin T₀) := Finset.univ.image st.idx

private def CycleDFSState.potential {H : SimpleGraph V} {T₀ : ℕ}
    (st : CycleDFSState H T₀) : ℕ := 2 * #st.X + st.s

private structure CycleDFSValid [DecidableEq V] {H : SimpleGraph V} {T₀ : ℕ}
    (cRoot : Fin T₀ → V) (cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i))
    (r : ℝ) (st : CycleDFSState H T₀) : Prop where
  idx_injective : Injective st.idx
  disjoint_X_U : Disjoint st.X st.U
  disjoint_X_S : Disjoint st.X st.stackSet
  disjoint_S_U : Disjoint st.stackSet st.U
  partition_univ : st.X ∪ st.stackSet ∪ st.U = Finset.univ
  inV_mem : ∀ j : Fin st.s, st.inV j ∈ (cWalk (st.idx j)).support
  outV_mem : ∀ j : Fin st.s, j.1 + 1 < st.s → st.outV j ∈ (cWalk (st.idx j)).support
  outV_ne : ∀ j : Fin st.s, j.1 + 1 < st.s → st.outV j ≠ st.inV j
  links_isPath : ∀ (j : Fin st.s) (hj : j.1 + 1 < st.s), (st.links j hj).IsPath
  links_len : ∀ (j : Fin st.s) (hj : j.1 + 1 < st.s), ((st.links j hj).length : ℝ) ≤ r
  links_int_sub : ∀ (j : Fin st.s) (hj : j.1 + 1 < st.s),
    ∀ w ∈ CycleNode.internalVertsList (st.links j hj),
      w ∈ st.usedInt ∧ ∀ i : Fin T₀, w ∉ (cWalk i).support
  links_int_disj : ∀ (j₁ j₂ : Fin st.s) (hj₁ : j₁.1 + 1 < st.s) (hj₂ : j₂.1 + 1 < st.s),
    j₁ ≠ j₂ →
    (CycleNode.internalVertsList (st.links j₁ hj₁)).Disjoint
      (CycleNode.internalVertsList (st.links j₂ hj₂))
  entryX_mem : ∀ i : Fin T₀, st.entryX i ∈ (cWalk i).support
  usedInt_card : #st.usedInt ≤ (T₀ - #st.U) * ⌊r⌋₊
  no_cross_path : ∀ c ∈ st.X, ∀ c' ∈ st.U,
    ∀ u ∈ (cWalk c).support, u ≠ st.entryX c →
    ∀ v ∈ (cWalk c').support, ∀ P : H.Walk u v,
      P.IsPath → (P.length : ℝ) ≤ r →
      ¬(∀ w ∈ CycleNode.internalVertsList P,
        w ∉ st.usedInt ∧ ∀ i : Fin T₀, w ∉ (cWalk i).support)

private lemma CycleDFSValid.card_stackSet [DecidableEq V] {H : SimpleGraph V} {T₀ : ℕ}
    {cRoot : Fin T₀ → V} {cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i)}
    {r : ℝ} {st : CycleDFSState H T₀} (hv : CycleDFSValid cRoot cWalk r st) :
    #st.stackSet = st.s := by
  rw [CycleDFSState.stackSet, Finset.card_image_of_injective _ hv.idx_injective, Finset.card_fin]

private lemma CycleDFSValid.card_partition [DecidableEq V] {H : SimpleGraph V} {T₀ : ℕ}
    {cRoot : Fin T₀ → V} {cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i)}
    {r : ℝ} {st : CycleDFSState H T₀} (hv : CycleDFSValid cRoot cWalk r st) :
    #st.X + st.s + #st.U = T₀ := by
  have h1 : #(st.X ∪ st.stackSet ∪ st.U) = T₀ := by rw [hv.partition_univ, Finset.card_fin]
  have hd_XS_U : Disjoint (st.X ∪ st.stackSet) st.U :=
    Finset.disjoint_union_left.mpr ⟨hv.disjoint_X_U, hv.disjoint_S_U⟩
  rw [Finset.card_union_of_disjoint hd_XS_U,
    Finset.card_union_of_disjoint hv.disjoint_X_S, hv.card_stackSet] at h1
  exact h1

private lemma CycleDFSValid.potential_le [DecidableEq V] {H : SimpleGraph V} {T₀ : ℕ}
    {cRoot : Fin T₀ → V} {cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i)}
    {r : ℝ} {st : CycleDFSState H T₀} (hv : CycleDFSValid cRoot cWalk r st) :
    st.potential ≤ 2 * T₀ := by
  have := hv.card_partition; rw [CycleDFSState.potential]; omega

private def cycleDFSInit {H : SimpleGraph V} {T₀ : ℕ} (cRoot : Fin T₀ → V) :
    CycleDFSState H T₀ :=
  { s := 0, idx := Fin.elim0, inV := Fin.elim0, outV := Fin.elim0, links := fun j ↦ Fin.elim0 j,
    U := Finset.univ, X := ∅, entryX := cRoot, usedInt := ∅ }

private lemma cycleDFSValid_init [DecidableEq V] {H : SimpleGraph V} {T₀ : ℕ}
    (cRoot : Fin T₀ → V) (cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i)) (r : ℝ) :
    CycleDFSValid cRoot cWalk r (cycleDFSInit cRoot) :=
  { idx_injective := fun a ↦ Fin.elim0 a, disjoint_X_U := Finset.disjoint_empty_left _,
    disjoint_X_S := Finset.disjoint_empty_left _,
    disjoint_S_U := Finset.disjoint_left.mpr fun _ hx ↦ by
      simp [CycleDFSState.stackSet, cycleDFSInit] at hx,
    partition_univ := by simp [CycleDFSState.stackSet, cycleDFSInit],
    inV_mem := fun j ↦ Fin.elim0 j, outV_mem := fun j ↦ Fin.elim0 j,
    outV_ne := fun j ↦ Fin.elim0 j, links_isPath := fun j ↦ Fin.elim0 j,
    links_len := fun j ↦ Fin.elim0 j, links_int_sub := fun j ↦ Fin.elim0 j,
    links_int_disj := fun j ↦ Fin.elim0 j, entryX_mem := fun i ↦ (cWalk i).start_mem_support,
    usedInt_card := by simp [cycleDFSInit],
    no_cross_path := fun _ hc ↦ by simp [cycleDFSInit] at hc }

private lemma cycleDFS_exists_step [DecidableEq V] {H : SimpleGraph V} {T₀ : ℕ}
    {cRoot : Fin T₀ → V} {cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i)}
    {r : ℝ} {st : CycleDFSState H T₀}
    (hv : CycleDFSValid cRoot cWalk r st) (hU_ne : st.U.Nonempty) :
    ∃ st' : CycleDFSState H T₀,
      CycleDFSValid cRoot cWalk r st' ∧ st'.potential = st.potential + 1 ∧
      (#st'.U = #st.U ∨ #st'.U + 1 = #st.U) := by
  classical
  rcases Nat.eq_zero_or_pos st.s with hs0 | hs_pos
  · obtain ⟨c₀, hc₀⟩ := hU_ne
    have hc₀_not_X : c₀ ∉ st.X := Finset.disjoint_right.mp hv.disjoint_X_U hc₀
    have hS_emp : st.stackSet = ∅ := by
      ext x; simp only [CycleDFSState.stackSet, Finset.mem_image, Finset.notMem_empty, iff_false]
      rintro ⟨j, _, _⟩; exact absurd j.2 (by omega)
    let st' : CycleDFSState H T₀ :=
      { s := 1, idx := fun _ ↦ c₀, inV := fun _ ↦ cRoot c₀, outV := fun _ ↦ cRoot c₀,
        links := fun _ hj ↦ absurd hj (by omega), U := st.U.erase c₀, X := st.X,
        entryX := st.entryX, usedInt := st.usedInt }
    have hs' : st'.s = 1 := rfl
    have hS'_eq : st'.stackSet = {c₀} := by ext x; simp [CycleDFSState.stackSet, st']
    refine ⟨st', ?_, by simp [CycleDFSState.potential, st', hs0],
      Or.inr (Finset.card_erase_add_one hc₀)⟩
    refine
      { idx_injective := fun a b _ ↦ Subsingleton.elim a b,
        disjoint_X_U := hv.disjoint_X_U.mono_right (Finset.erase_subset _ _),
        disjoint_X_S := by rw [hS'_eq, Finset.disjoint_singleton_right]; exact hc₀_not_X,
        disjoint_S_U := by
          rw [hS'_eq, Finset.disjoint_singleton_left]; exact Finset.notMem_erase _ _,
        partition_univ := by
          rw [hS'_eq]; ext x; have hp := Finset.ext_iff.mp hv.partition_univ x
          simp only [hS_emp, Finset.union_empty, Finset.mem_union, Finset.mem_univ, iff_true] at hp
          simp only [st', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
            iff_true]
          by_cases hxc : x = c₀ <;> [subst hxc; skip] <;> tauto,
        inV_mem := fun _ ↦ (cWalk c₀).start_mem_support,
        outV_mem := fun _ hj ↦ absurd hj (by omega), outV_ne := fun _ hj ↦ absurd hj (by omega),
        links_isPath := fun _ hj ↦ absurd hj (by omega),
        links_len := fun _ hj ↦ absurd hj (by omega),
        links_int_sub := fun _ hj ↦ absurd hj (by omega),
        links_int_disj := fun _ _ hj₁ ↦ absurd hj₁ (by omega), entryX_mem := hv.entryX_mem,
        usedInt_card := le_trans hv.usedInt_card
          (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left Finset.card_erase_le T₀)),
        no_cross_path := fun c hc c' hc' ↦ hv.no_cross_path c hc c' (Finset.mem_of_mem_erase hc') }
  · let top : Fin st.s := ⟨st.s - 1, by omega⟩
    let topC : Fin T₀ := st.idx top
    let topIn : V := st.inV top
    by_cases hex : ∃ c' ∈ st.U, ∃ u ∈ (cWalk topC).support, u ≠ topIn ∧
        ∃ v ∈ (cWalk c').support, ∃ P : H.Walk u v, P.IsPath ∧ (P.length : ℝ) ≤ r ∧
          ∀ w ∈ CycleNode.internalVertsList P,
            w ∉ st.usedInt ∧ ∀ i : Fin T₀, w ∉ (cWalk i).support
    · obtain ⟨c', hc', u, hu_mem, hu_ne, v, hv_mem, P, hP_path, hP_len, hP_int⟩ := hex
      have hc'_not_X : c' ∉ st.X := Finset.disjoint_right.mp hv.disjoint_X_U hc'
      have hc'_not_S : c' ∉ st.stackSet := Finset.disjoint_right.mp hv.disjoint_S_U hc'
      let idx' : Fin (st.s + 1) → Fin T₀ := fun j ↦
        if hj : j.1 < st.s then st.idx ⟨j.1, hj⟩ else c'
      let inV' : Fin (st.s + 1) → V := fun j ↦
        if hj : j.1 < st.s then st.inV ⟨j.1, hj⟩ else v
      let outV' : Fin (st.s + 1) → V := fun j ↦
        if hj : j.1 + 1 < st.s then st.outV ⟨j.1, by omega⟩ else u
      have hout_old : ∀ (j : Fin (st.s + 1)) (hj : j.1 + 1 < st.s),
          st.outV ⟨j.1, by omega⟩ = outV' j := fun j hj ↦ by simp [outV', hj]
      have hin_old : ∀ (j : Fin (st.s + 1)) (hj : j.1 + 1 < st.s) (hj1 : j.1 + 1 < st.s + 1),
          st.inV ⟨j.1 + 1, hj⟩ = inV' ⟨j.1 + 1, hj1⟩ := fun j hj _ ↦ by simp [inV', hj]
      have hout_new : ∀ (j : Fin (st.s + 1)), ¬(j.1 + 1 < st.s) → u = outV' j :=
        fun j hj ↦ by simp [outV', hj]
      have hin_new : ∀ (j : Fin (st.s + 1)) (hj1 : j.1 + 1 < st.s + 1),
          ¬(j.1 + 1 < st.s) → v = inV' ⟨j.1 + 1, hj1⟩ := fun j _ hj ↦ by simp [inV', hj]
      let links' : (j : Fin (st.s + 1)) → (hj1 : j.1 + 1 < st.s + 1) →
          H.Walk (outV' j) (inV' ⟨j.1 + 1, hj1⟩) := fun j hj1 ↦
        if hj : j.1 + 1 < st.s then
          (st.links ⟨j.1, by omega⟩ hj).copy (hout_old j hj) (hin_old j hj hj1)
        else P.copy (hout_new j hj) (hin_new j hj1 hj)
      let st' : CycleDFSState H T₀ :=
        { s := st.s + 1, idx := idx', inV := inV', outV := outV', links := links',
          U := st.U.erase c', X := st.X, entryX := st.entryX,
          usedInt := st.usedInt ∪ (CycleNode.internalVertsList P).toFinset }
      have hs' : st'.s = st.s + 1 := rfl
      have hS'_eq : st'.stackSet = insert c' st.stackSet := by
        ext x
        simp only [CycleDFSState.stackSet, st', Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert]
        refine ⟨fun ⟨j, hj_eq⟩ ↦ ?_, ?_⟩
        · by_cases hj : j.1 < st.s
          · exact Or.inr ⟨⟨j.1, hj⟩, by simpa [idx', hj] using hj_eq⟩
          · exact Or.inl (by simpa [idx', hj] using hj_eq.symm)
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨⟨st.s, by omega⟩, by simp [idx']⟩
          · exact ⟨⟨j.1, by omega⟩, by simp [idx', j.2]⟩
      refine ⟨st', ?_, by simp [CycleDFSState.potential, st']; omega,
        Or.inr (Finset.card_erase_add_one hc')⟩
      refine
        { idx_injective := fun a b hab ↦ by
            have ha_lt := a.2; have hb_lt := b.2
            dsimp [st', idx'] at hab
            by_cases ha : a.1 < st.s <;> by_cases hb : b.1 < st.s
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact Fin.ext (Fin.mk.inj (hv.idx_injective hab))
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact absurd (hab ▸ Finset.mem_image_of_mem st.idx
                (Finset.mem_univ (⟨a.1, ha⟩ : Fin st.s))) hc'_not_S
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact absurd (hab.symm ▸ Finset.mem_image_of_mem st.idx
                (Finset.mem_univ (⟨b.1, hb⟩ : Fin st.s))) hc'_not_S
            · exact Fin.ext (by omega)
          disjoint_X_U := hv.disjoint_X_U.mono_right (Finset.erase_subset _ _)
          disjoint_X_S := by
            rw [hS'_eq, Finset.disjoint_insert_right]; exact ⟨hc'_not_X, hv.disjoint_X_S⟩
          disjoint_S_U := by
            rw [hS'_eq, Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase _ _, hv.disjoint_S_U.mono_right (Finset.erase_subset _ _)⟩
          partition_univ := by
            rw [hS'_eq]; ext x
            have hp := Finset.ext_iff.mp hv.partition_univ x
            simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hp
            simp only [st', Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
              iff_true]
            by_cases hxc : x = c'
            · subst hxc; tauto
            · tauto
          inV_mem := fun j ↦ by
            by_cases hj : j.1 < st.s
            · have hi_eq : st'.idx j = st.idx ⟨j.1, hj⟩ := by simp [st', idx', hj]
              have hv_eq : st'.inV j = st.inV ⟨j.1, hj⟩ := by simp [st', inV', hj]
              rw [hi_eq, hv_eq]; exact hv.inV_mem ⟨j.1, hj⟩
            · have hi_eq : st'.idx j = c' := by simp [st', idx', hj]
              have hv_eq : st'.inV j = v := by simp [st', inV', hj]
              rw [hi_eq, hv_eq]; exact hv_mem
          outV_mem := fun j hj1 ↦ by
            have hj_lt_s1 : j.1 + 1 < st.s + 1 := hj1
            have hlt : j.1 < st.s := by omega
            have hi_eq : st'.idx j = st.idx ⟨j.1, hlt⟩ := by simp [st', idx', hlt]
            rw [hi_eq]
            by_cases hj : j.1 + 1 < st.s
            · have ho_eq : st'.outV j = st.outV ⟨j.1, hlt⟩ := by simp [st', outV', hj]
              rw [ho_eq]; exact hv.outV_mem ⟨j.1, hlt⟩ hj
            · have ho_eq : st'.outV j = u := by simp [st', outV', hj]
              have htop_eq : (⟨j.1, hlt⟩ : Fin st.s) = top := Fin.ext (by dsimp [top]; omega)
              rw [ho_eq, htop_eq]; exact hu_mem
          outV_ne := fun j hj1 ↦ by
            have hj_lt_s1 : j.1 + 1 < st.s + 1 := hj1
            change outV' ⟨j.1, j.2⟩ ≠ inV' ⟨j.1, j.2⟩
            have hlt : j.1 < st.s := by omega
            by_cases hj : j.1 + 1 < st.s
            · simp only [inV', outV', hj, hlt, ↓reduceDIte]; exact hv.outV_ne ⟨j.1, hlt⟩ hj
            · have htop_eq : (⟨j.1, hlt⟩ : Fin st.s) = top := Fin.ext (by dsimp [top]; omega)
              simp only [inV', outV', hj, hlt, ↓reduceDIte, htop_eq]; exact hu_ne
          links_isPath := fun j _ ↦ by
            dsimp [st', links']; split_ifs with hj
            · simp [hv.links_isPath ⟨j.1, by omega⟩ hj]
            · simp [hP_path]
          links_len := fun j _ ↦ by
            dsimp [st', links']; split_ifs with hj
            · simp [hv.links_len ⟨j.1, by omega⟩ hj]
            · simp [hP_len]
          links_int_sub := fun j _ w hw ↦ by
            dsimp [st', links'] at hw ⊢; split_ifs at hw with hj
            · rw [internalVertsList_copy] at hw
              obtain ⟨hw_used, hw_cyc⟩ := hv.links_int_sub ⟨j.1, by omega⟩ hj w hw
              exact ⟨Finset.mem_union_left _ hw_used, hw_cyc⟩
            · rw [internalVertsList_copy] at hw
              exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hw), (hP_int w hw).2⟩
          links_int_disj := fun j₁ j₂ hj₁ hj₂ hne w hw₁ hw₂ ↦ by
            have hj₁_s1 : j₁.1 + 1 < st.s + 1 := hj₁
            have hj₂_s1 : j₂.1 + 1 < st.s + 1 := hj₂
            dsimp [st', links'] at hw₁ hw₂
            by_cases h₁ : j₁.1 + 1 < st.s <;> by_cases h₂ : j₂.1 + 1 < st.s
            · simp only [h₁, ↓reduceDIte, internalVertsList_copy] at hw₁
              simp only [h₂, ↓reduceDIte, internalVertsList_copy] at hw₂
              exact hv.links_int_disj _ _ h₁ h₂
                (fun heq ↦ hne (Fin.ext (Fin.mk.inj heq))) hw₁ hw₂
            · simp only [h₁, ↓reduceDIte, internalVertsList_copy] at hw₁
              simp only [h₂, ↓reduceDIte, internalVertsList_copy] at hw₂
              exact (hP_int w hw₂).1 (hv.links_int_sub ⟨j₁.1, by omega⟩ h₁ w hw₁).1
            · simp only [h₁, ↓reduceDIte, internalVertsList_copy] at hw₁
              simp only [h₂, ↓reduceDIte, internalVertsList_copy] at hw₂
              exact (hP_int w hw₁).1 (hv.links_int_sub ⟨j₂.1, by omega⟩ h₂ w hw₂).1
            · exact hne (Fin.ext (by omega))
          entryX_mem := hv.entryX_mem
          usedInt_card := by
            have hP_card : #((CycleNode.internalVertsList P).toFinset) ≤ ⌊r⌋₊ :=
              le_trans (card_internalVertsList_toFinset_le P) (Nat.le_floor hP_len)
            have hU_lt : #st.U ≤ T₀ := by have := hv.card_partition; omega
            have hc'_card := Finset.card_erase_add_one hc'
            have hsub_eq : T₀ - #st'.U = (T₀ - #st.U) + 1 := by dsimp [st']; omega
            calc #st'.usedInt ≤ #st.usedInt + #((CycleNode.internalVertsList P).toFinset) :=
                  Finset.card_union_le _ _
              _ ≤ (T₀ - #st.U) * ⌊r⌋₊ + ⌊r⌋₊ := add_le_add hv.usedInt_card hP_card
              _ = (T₀ - #st'.U) * ⌊r⌋₊ := by rw [hsub_eq]; ring
          no_cross_path := fun c hc c'' hc'' u' hu' hu'_ne v' hv' Q hQ hQ_len hQ_int ↦
            hv.no_cross_path c hc c'' (Finset.mem_of_mem_erase hc'') u' hu' hu'_ne v' hv'
              Q hQ hQ_len fun w hw ↦
                ⟨fun hw_old ↦ (hQ_int w hw).1 (Finset.mem_union_left _ hw_old), (hQ_int w hw).2⟩ }
    · push Not at hex
      have htop_mem_S : topC ∈ st.stackSet :=
        Finset.mem_image_of_mem st.idx (Finset.mem_univ top)
      have htop_not_X : topC ∉ st.X := Finset.disjoint_right.mp hv.disjoint_X_S htop_mem_S
      have htop_not_U : topC ∉ st.U := Finset.disjoint_left.mp hv.disjoint_S_U htop_mem_S
      let st' : CycleDFSState H T₀ :=
        { s := st.s - 1, idx := fun j ↦ st.idx ⟨j.1, by omega⟩,
          inV := fun j ↦ st.inV ⟨j.1, by omega⟩, outV := fun j ↦ st.outV ⟨j.1, by omega⟩,
          links := fun j hj ↦ st.links ⟨j.1, by omega⟩ (by simp; omega), U := st.U,
          X := insert topC st.X, entryX := Function.update st.entryX topC topIn,
          usedInt := st.usedInt }
      have hs' : st'.s = st.s - 1 := rfl
      have hS'_eq : st'.stackSet = st.stackSet.erase topC := by
        ext x
        simp only [CycleDFSState.stackSet, st', Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_erase]
        refine ⟨fun ⟨j, hj_eq⟩ ↦ ?_, fun ⟨hne, ⟨j, hj_eq⟩⟩ ↦ ?_⟩
        · refine ⟨fun htx ↦ ?_, ⟨⟨j.1, by omega⟩, hj_eq⟩⟩
          have hj_val := Fin.mk.inj (hv.idx_injective (hj_eq.trans htx))
          have := j.2; have htop_v : top.1 = st.s - 1 := rfl; omega
        · have hj_lt : j.1 < st.s - 1 := by
            by_contra hge; have := j.2
            have hjeq : j = top := Fin.ext (by change j.1 = st.s - 1; omega)
            exact hne (hj_eq.symm.trans (congrArg st.idx hjeq))
          exact ⟨⟨j.1, hj_lt⟩, hj_eq⟩
      refine ⟨st', ?_,
        by simp only [CycleDFSState.potential, st', Finset.card_insert_of_notMem htop_not_X]; omega,
        Or.inl rfl⟩
      refine
        { idx_injective := fun a b hab ↦ Fin.ext (Fin.mk.inj (hv.idx_injective hab))
          disjoint_X_U := Finset.disjoint_insert_left.mpr ⟨htop_not_U, hv.disjoint_X_U⟩
          disjoint_X_S := by
            rw [hS'_eq]; exact Finset.disjoint_insert_left.mpr
              ⟨Finset.notMem_erase _ _, hv.disjoint_X_S.mono_right (Finset.erase_subset _ _)⟩
          disjoint_S_U := by rw [hS'_eq]; exact hv.disjoint_S_U.mono_left (Finset.erase_subset _ _)
          partition_univ := by
            rw [hS'_eq]; ext x; have hp := Finset.ext_iff.mp hv.partition_univ x
            simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hp
            simp only [st', Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
              iff_true]
            by_cases hxc : x = topC <;> [subst hxc; skip] <;> tauto
          inV_mem := fun j ↦ hv.inV_mem ⟨j.1, by have := j.2; omega⟩
          outV_mem := fun j hj ↦ hv.outV_mem ⟨j.1, by have := j.2; omega⟩ (by simp; omega)
          outV_ne := fun j hj ↦ hv.outV_ne ⟨j.1, by have := j.2; omega⟩ (by simp; omega)
          links_isPath := fun j hj ↦ hv.links_isPath ⟨j.1, by have := j.2; omega⟩ (by simp; omega)
          links_len := fun j hj ↦ hv.links_len ⟨j.1, by have := j.2; omega⟩ (by simp; omega)
          links_int_sub := fun j hj ↦ hv.links_int_sub ⟨j.1, by have := j.2; omega⟩ (by simp; omega)
          links_int_disj := fun j₁ j₂ hj₁ hj₂ hne ↦
            hv.links_int_disj ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ (by simp; omega) (by simp; omega)
              (fun heq ↦ hne (Fin.ext (Fin.mk.inj heq)))
          entryX_mem := fun i ↦ by
            dsimp [st']; by_cases hi : i = topC
            · subst hi; simp [topC, topIn, hv.inV_mem top]
            · simp [hi, hv.entryX_mem i]
          usedInt_card := hv.usedInt_card
          no_cross_path := fun c hc c' hc' u hu hu_ne v hv_c' P hP hP_len hP_int ↦ by
            rcases Finset.mem_insert.mp hc with rfl | hc_old
            · simp only [st', Function.update_self] at hu_ne
              obtain ⟨w, hw, hw_bad⟩ := hex c' hc' u hu hu_ne v hv_c' P hP hP_len
              obtain ⟨i, hwi⟩ := hw_bad (hP_int w hw).1
              exact (hP_int w hw).2 i hwi
            · have hc_ne : c ≠ topC := fun heq ↦ htop_not_X (heq ▸ hc_old)
              simp only [st', Function.update_of_ne hc_ne] at hu_ne
              exact hv.no_cross_path c hc_old c' hc' u hu hu_ne v hv_c' P hP hP_len hP_int }

private lemma exists_cycleDFS_card_U_eq_div_three [DecidableEq V] {H : SimpleGraph V} {T₀ : ℕ}
    (cRoot : Fin T₀ → V) (cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i)) (r : ℝ) :
    ∃ st : CycleDFSState H T₀,
      CycleDFSValid cRoot cWalk r st ∧ #st.U = T₀ / 3 := by
  suffices ∀ rem : ℕ, ∀ st : CycleDFSState H T₀,
      CycleDFSValid cRoot cWalk r st → 2 * T₀ - st.potential = rem → T₀ / 3 ≤ #st.U →
      ∃ st' : CycleDFSState H T₀, CycleDFSValid cRoot cWalk r st' ∧ #st'.U = T₀ / 3 from
    this (2 * T₀ - (cycleDFSInit cRoot).potential) (cycleDFSInit cRoot)
      (cycleDFSValid_init cRoot cWalk r) rfl
      (by simp only [cycleDFSInit, Finset.card_univ, Fintype.card_fin]; exact Nat.div_le_self T₀ 3)
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro st hv hrem hU_ge
    rcases eq_or_lt_of_le hU_ge with heq | hlt
    · exact ⟨st, hv, heq.symm⟩
    · obtain ⟨st₁, hv₁, hpot₁, hU₁⟩ :=
        cycleDFS_exists_step hv (Finset.card_pos.mp (by omega))
      have hpot_le : st₁.potential ≤ 2 * T₀ := hv₁.potential_le
      exact ih (2 * T₀ - st₁.potential) (by omega) st₁ hv₁ rfl (by omega)

private noncomputable def buildChainFromCycleDFS [DecidableEq V] {H : SimpleGraph V} {T₀ : ℕ}
    {cRoot : Fin T₀ → V} {cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i)}
    (hcyc : ∀ i, (cWalk i).IsCycle)
    (hdisj : ∀ i j, i ≠ j → ∀ v ∈ (cWalk i).support, v ∉ (cWalk j).support)
    {r : ℝ} {st : CycleDFSState H T₀} (hv : CycleDFSValid cRoot cWalk r st) :
    Σ' C : Chain H st.s,
      (∀ j : Fin st.s, (C.nodes j).cycle.length = (cWalk (st.idx j)).length) ∧
      (∀ (j : Fin st.s) (hj : j.1 + 1 < st.s), ((C.links j hj).length : ℝ) ≤ r) := by
  classical
  let outChoice : Fin st.s → V := fun j ↦
    if hj : j.1 + 1 < st.s then st.outV j
    else Classical.choose (exists_mem_support_ne_of_isCycle (hcyc (st.idx j)) (st.inV j))
  have hout_spec : ∀ j : Fin st.s,
      outChoice j ∈ (cWalk (st.idx j)).support ∧ st.inV j ≠ outChoice j := fun j ↦ by
    dsimp [outChoice]; split_ifs with hj
    · exact ⟨hv.outV_mem j hj, (hv.outV_ne j hj).symm⟩
    · have hs := Classical.choose_spec
        (exists_mem_support_ne_of_isCycle (hcyc (st.idx j)) (st.inV j))
      exact ⟨hs.1, hs.2.symm⟩
  have hne_succ : ∀ (j : Fin st.s) (hj : j.1 + 1 < st.s), st.idx j ≠ st.idx ⟨j.1 + 1, hj⟩ :=
    fun j _ h ↦ absurd (congrArg Fin.val (hv.idx_injective h)) (by simp)
  let nodes : Fin st.s → CycleNode H := fun j ↦
    { inV := st.inV j, outV := outChoice j,
      cycle := (cWalk (st.idx j)).rotate (st.inV j) (hv.inV_mem j),
      isCycle := (hcyc (st.idx j)).rotate (hv.inV_mem j),
      outV_mem := ((cWalk (st.idx j)).mem_support_rotate_iff _ _).mpr (hout_spec j).1,
      ne := (hout_spec j).2 }
  let links : (j : Fin st.s) → (hj : j.1 + 1 < st.s) →
      H.Walk (nodes j).outV (nodes ⟨j.1 + 1, hj⟩).inV := fun j hj ↦
    (st.links j hj).copy (by simp [nodes, outChoice, hj]) rfl
  let seg : Fin st.s → List V := fun j ↦
    (nodes j).inV ::
      if hj : j.1 + 1 < st.s then (links j hj).support.dropLast else [(nodes j).outV]
  have hseg_char : ∀ (j : Fin st.s) {v : V}, v ∈ seg j →
      (v = st.inV j ∨ v = outChoice j) ∨
        ∃ hj : j.1 + 1 < st.s, v ∈ CycleNode.internalVertsList (st.links j hj) := by
    intro j v hv_seg; rcases List.mem_cons.mp hv_seg with rfl | htail
    · exact Or.inl (Or.inl rfl)
    · by_cases hj : j.1 + 1 < st.s
      · simp only [hj, ↓reduceDIte, links, Walk.support_copy] at htail
        have hnot_nil : ¬(st.links j hj).Nil := fun hnil ↦
          hdisj _ _ (hne_succ j hj) (st.outV j) (hv.outV_mem j hj)
            (hnil.eq ▸ hv.inV_mem ⟨j.1 + 1, hj⟩)
        rw [walk_dropLast_eq_cons_internalVertsList (st.links j hj) hnot_nil,
          List.mem_cons] at htail
        exact htail.elim (fun h ↦ Or.inl (Or.inr (by simpa [outChoice, hj] using h)))
          fun hint ↦ Or.inr ⟨hj, hint⟩
      · simp only [hj, ↓reduceDIte, List.mem_singleton] at htail; exact Or.inl (Or.inr htail)
  have hseg_nodup : ∀ j : Fin st.s, (seg j).Nodup := fun j ↦ by
    dsimp [seg]; split_ifs with hj
    · rw [List.nodup_cons]; simp only [links, Walk.support_copy]
      refine ⟨fun hmem ↦ ?_, (hv.links_isPath j hj).support_nodup.sublist (List.dropLast_sublist _)⟩
      have hv_sup := List.mem_of_mem_dropLast hmem
      by_cases heq_out : st.inV j = st.outV j
      · exact (hv.outV_ne j hj) heq_out.symm
      · by_cases heq_in1 : st.inV j = st.inV ⟨j.1 + 1, hj⟩
        · exact hdisj _ _ (hne_succ j hj) (st.inV j) (hv.inV_mem j)
            (heq_in1 ▸ hv.inV_mem ⟨j.1 + 1, hj⟩)
        · exact (hv.links_int_sub j hj _
            ((mem_internalVertsList_iff (hv.links_isPath j hj)).mpr ⟨hv_sup, heq_out, heq_in1⟩)).2
            (st.idx j) (hv.inV_mem j)
    · rw [List.nodup_cons, List.mem_singleton]; exact ⟨(hout_spec j).2, List.nodup_singleton _⟩
  have hseg_disj : ∀ a b : Fin st.s, a ≠ b → (seg a).Disjoint (seg b) := by
    intro a b hab v hva hvb
    have hne_idx : st.idx a ≠ st.idx b := fun h ↦ hab (hv.idx_injective h)
    have hcyc_mem : ∀ c : Fin st.s, v = st.inV c ∨ v = outChoice c →
        v ∈ (cWalk (st.idx c)).support := fun c ↦ by
      rintro (rfl | rfl); exacts [hv.inV_mem c, (hout_spec c).1]
    rcases hseg_char a hva with ha | ⟨hja, haint⟩ <;>
      rcases hseg_char b hvb with hb | ⟨hjb, hbint⟩
    · exact hdisj _ _ hne_idx v (hcyc_mem a ha) (hcyc_mem b hb)
    · exact (hv.links_int_sub b hjb v hbint).2 (st.idx a) (hcyc_mem a ha)
    · exact (hv.links_int_sub a hja v haint).2 (st.idx b) (hcyc_mem b hb)
    · exact hv.links_int_disj a b hja hjb hab haint hbint
  have hspine_nodup : (List.flatten (List.ofFn seg)).Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl; exact hseg_nodup j, ?_⟩
    rw [List.ofFn_eq_map, List.pairwise_map]
    exact (List.nodup_finRange st.s).pairwise_of_forall_ne fun a _ b _ hab ↦ hseg_disj a b hab
  let C : Chain H st.s :=
    { nodes := nodes, links := links,
      links_isPath := fun j hj ↦ by simp [links, hv.links_isPath j hj],
      spine_nodup := hspine_nodup,
      disjoint_cycle_spine := fun i v hv_cyc hv_sp ↦ by
        have hv_orig := ((cWalk (st.idx i)).mem_support_rotate_iff _ _).mp hv_cyc
        rw [List.mem_flatten] at hv_sp
        obtain ⟨_, hl, hv_seg⟩ := hv_sp
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
        rcases hseg_char j hv_seg with (hj_in | hj_out) | ⟨hj_lt, hj_int⟩
        · by_cases hij : i = j
          · subst hij; exact Or.inl hj_in
          · exact absurd (hj_in ▸ hv.inV_mem j)
              (hdisj _ _ (fun h ↦ hij (hv.idx_injective h)) v hv_orig)
        · by_cases hij : i = j
          · subst hij; exact Or.inr hj_out
          · exact absurd (hj_out ▸ (hout_spec j).1)
              (hdisj _ _ (fun h ↦ hij (hv.idx_injective h)) v hv_orig)
        · exact absurd hv_orig ((hv.links_int_sub j hj_lt v hj_int).2 (st.idx i)),
      disjoint_cycles := fun i j hij v hvi hvj ↦
        absurd (((cWalk (st.idx j)).mem_support_rotate_iff _ _).mp hvj)
          (hdisj _ _ (fun h ↦ hij (hv.idx_injective h)) v
            (((cWalk (st.idx i)).mem_support_rotate_iff _ _).mp hvi)) }
  exact ⟨C, fun j ↦ by simp [C, nodes], fun j hj ↦ by simp [C, links, hv.links_len j hj]⟩

/-- Existence of a long $\ell$-chain in a Komlós–Szemerédi `(ε₁, 15)`-sublinear expander from a
family of pairwise vertex-disjoint cycles: for `0 < ε₁ < 1`, there exists `N₀ : ℕ` such that for
every finite simple graph `H : SimpleGraph V` on `n ≥ N₀` vertices satisfying
`IsSublinearExpander H ε₁ 15`, letting `p = (20 / ε₁) * log n`, `t = n / p ^ 10`, and
`r = (2 / ε₁) * (log n) ^ 3`, if `H` contains at least `t` pairwise vertex-disjoint simple cycles
each of length in `[p ^ 5, p ^ 6]`, then `H` contains an `l`-chain `C : Chain H l` with
`t / p ^ 3 ≤ l`, all cycle lengths in `[p ^ 5, p ^ 6]`, and all linking paths of length `≤ r`. -/
theorem exists_long_chain_of_disjoint_cycles {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V →
      IsSublinearExpander H ε₁ 15 →
      ∀ {m_cyc : ℕ} (roots : Fin m_cyc → V)
        (cycles : (i : Fin m_cyc) → H.Walk (roots i) (roots i)),
        (Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10 ≤ (m_cyc : ℝ) →
        (∀ i : Fin m_cyc, (cycles i).IsCycle) →
        (∀ i : Fin m_cyc,
          ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ ((cycles i).length : ℝ) ∧
          ((cycles i).length : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) →
        (∀ i j : Fin m_cyc, i ≠ j → ∀ v ∈ (cycles i).support, v ∉ (cycles j).support) →
        ∃ (l : ℕ) (C : Chain H l),
          ((Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10) /
            ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3 ≤ (l : ℝ) ∧
          (∀ j : Fin l,
            ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ ((C.nodes j).cycle.length : ℝ) ∧
            ((C.nodes j).cycle.length : ℝ) ≤
              ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) ∧
          (∀ (j : Fin l) (hj : j.1 + 1 < l),
            ((C.links j hj).length : ℝ) ≤
              (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3) := by
  refine ⟨expanderWheelThreshold ε₁, ?_⟩
  intro V _ H hN hexp m_cyc roots cycles hm_cyc hcyc hlen hdisj
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  let L : ℝ := Real.log n
  let p : ℝ := (20 / ε₁) * L
  let t : ℝ := n / p ^ 10
  let r : ℝ := (2 / ε₁) * L ^ 3
  have hp4000 : 4000 ≤ p := four_thousand_le_p hε₀ hε₁ hN rfl
  have hp_ne : p ≠ 0 := by linarith
  have hn_p16 : 100 * p ^ 16 ≤ n := hundred_mul_p_pow_sixteen_le_n hε₀ hN rfl
  have hL_nonneg : 0 ≤ L := le_trans (by positivity) (two_hundred_div_sq_le_log hN rfl)
  have hr_pos : 0 ≤ r := by positivity
  have hr_p3 : 4000 * r ≤ p ^ 3 := four_thousand_mul_r_le_p_cube hε₀ hε₁ hL_nonneg
  have ht_ge_p6 : 100 * p ^ 6 ≤ t := by
    dsimp [t]; rw [le_div_iff₀ (by positivity)]
    calc 100 * p ^ 6 * p ^ 10 = 100 * p ^ 16 := by ring
      _ ≤ n := hn_p16
  have ht100 : 100 ≤ t := by nlinarith [one_le_pow₀ (n := 6) (show (1 : ℝ) ≤ p by linarith)]
  have hn1 : 1 < n := by
    have hN2 : 2 ≤ Fintype.card V := le_trans (le_max_left _ _) hN
    dsimp [n]; exact_mod_cast (show 1 < Fintype.card V by omega)
  let T₀ : ℕ := ⌈t⌉₊
  have hT₀_le_m : T₀ ≤ m_cyc := Nat.ceil_le.mpr hm_cyc
  have ht_le_T₀ : t ≤ (T₀ : ℝ) := Nat.le_ceil t
  have hT₀_lt : (T₀ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by positivity)
  let cRoot : Fin T₀ → V := fun i ↦ roots (Fin.castLE hT₀_le_m i)
  let cWalk : (i : Fin T₀) → H.Walk (cRoot i) (cRoot i) := fun i ↦ cycles (Fin.castLE hT₀_le_m i)
  have hcWalk_cyc : ∀ i : Fin T₀, (cWalk i).IsCycle := fun i ↦ hcyc (Fin.castLE hT₀_le_m i)
  have hcWalk_len : ∀ i : Fin T₀, p ^ 5 ≤ ((cWalk i).length : ℝ) ∧
      ((cWalk i).length : ℝ) ≤ p ^ 6 := fun i ↦ hlen (Fin.castLE hT₀_le_m i)
  have hcWalk_disj : ∀ i j : Fin T₀, i ≠ j →
      ∀ v ∈ (cWalk i).support, v ∉ (cWalk j).support :=
    fun i j hij ↦ hdisj (Fin.castLE hT₀_le_m i) (Fin.castLE hT₀_le_m j)
      (fun heq ↦ hij (Fin.castLE_injective hT₀_le_m heq))
  let cVerts : Fin T₀ → Finset V := fun i ↦ (cWalk i).support.toFinset
  have hcVerts_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin T₀))) cVerts :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦
      hcWalk_disj i j hij v (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)
  have hcVerts_card : ∀ i : Fin T₀, #(cVerts i) = (cWalk i).length :=
    fun i ↦ card_cycle_support_toFinset (hcWalk_cyc i)
  obtain ⟨st, hv, hU_card⟩ := exists_cycleDFS_card_U_eq_div_three cRoot cWalk r
  have hs_ge : t / p ^ 3 ≤ (st.s : ℝ) := by
    by_contra hs_lt; push Not at hs_lt
    let A_X : Finset V := st.X.biUnion fun c ↦ (cVerts c).erase (st.entryX c)
    let A_U : Finset V := st.U.biUnion cVerts
    let W_forbid : Finset V := st.usedInt ∪ st.stackSet.biUnion cVerts ∪ st.X.image st.entryX
    let x : ℝ := (t / 4) * p ^ 5
    have hp5_ge : (10 : ℝ) ≤ p ^ 5 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp4000 5)
    have hx8 : 8 ≤ x := by dsimp [x]; nlinarith
    have hx_le_n : x ≤ n := by
      calc x = n / (4 * p ^ 5) := by dsimp [x, t]; field_simp [hp_ne]
        _ ≤ n / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
        _ = n := div_one n
    have hU_real_ge : t / 4 ≤ (#st.U : ℝ) := by
      have hdiv_real : (T₀ : ℝ) ≤ 3 * (#st.U : ℝ) + 2 := by
        rw [hU_card]; exact_mod_cast (show T₀ ≤ 3 * (T₀ / 3) + 2 by omega)
      linarith
    have hx_AU : x ≤ (#A_U : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hU_real_ge (by positivity))
        (card_biUnion_ge_of_pairwiseDisjoint st.U cVerts
          (hcVerts_disj.subset (Finset.coe_subset.mpr (Finset.subset_univ st.U)))
          fun c _ ↦ by rw [hcVerts_card]; exact (hcWalk_len c).1)
    have hX_real_ge : t / 3 ≤ (#st.X : ℝ) := by
      have hpart_real : (#st.X : ℝ) + (st.s : ℝ) + (#st.U : ℝ) = (T₀ : ℝ) := by
        exact_mod_cast hv.card_partition
      have hU_le : (#st.U : ℝ) ≤ (T₀ : ℝ) / 3 := by
        rw [hU_card]
        have hcast : 3 * ((T₀ / 3 : ℕ) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast Nat.mul_div_le T₀ 3
        linarith
      have hp3_ge : (100 : ℝ) ≤ p ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp4000 3)
      linarith [div_le_div_of_nonneg_left (show 0 ≤ t by positivity) (by norm_num) hp3_ge]
    have hx_AX : x ≤ (#A_X : ℝ) := by
      have hdisj_X : Set.PairwiseDisjoint (st.X : Set (Fin T₀))
          (fun c ↦ (cVerts c).erase (st.entryX c)) := fun a _ b _ hab ↦
        (hcVerts_disj (Finset.mem_univ a) (Finset.mem_univ b) hab).mono
          (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hsum_ge := card_biUnion_ge_of_pairwiseDisjoint st.X
        (fun c ↦ (cVerts c).erase (st.entryX c)) hdisj_X fun c _ ↦
          (show (9 / 10) * p ^ 5 ≤ (#((cVerts c).erase (st.entryX c)) : ℝ) by
            have h1 := Finset.card_erase_add_one (List.mem_toFinset.mpr (hv.entryX_mem c))
            have hcast : (#((cVerts c).erase (st.entryX c)) : ℝ) + 1 = ((cWalk c).length : ℝ) := by
              rw [← hcVerts_card]; exact_mod_cast h1
            linarith [(hcWalk_len c).1])
      have h3_10 : x ≤ (t / 3) * ((9 / 10) * p ^ 5) := by
        dsimp [x]; nlinarith [show 0 ≤ t * p ^ 5 by positivity]
      exact le_trans h3_10 (le_trans (mul_le_mul_of_nonneg_right hX_real_ge (by positivity))
        hsum_ge)
    have hW_bound : (#W_forbid : ℝ) ≤ (1 / 4) * sublinearEps x ε₁ 15 * x := by
      have h_used_le : (#st.usedInt : ℝ) ≤ 2 * t * p ^ 3 := by
        have h1 : (#st.usedInt : ℝ) ≤ ((T₀ - #st.U : ℕ) : ℝ) * (⌊r⌋₊ : ℝ) := by
          exact_mod_cast hv.usedInt_card
        have h2 : ((T₀ - #st.U : ℕ) : ℝ) ≤ (T₀ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        calc (#st.usedInt : ℝ) ≤ (T₀ : ℝ) * r :=
              le_trans h1 (mul_le_mul h2 (Nat.floor_le hr_pos)
                (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ ≤ (2 * t) * p ^ 3 := mul_le_mul (by linarith) (by linarith) hr_pos (by positivity)
          _ = 2 * t * p ^ 3 := by ring
      have h_S_le : (#(st.stackSet.biUnion cVerts) : ℝ) ≤ t * p ^ 3 := by
        have hsum_le := card_biUnion_le_mul st.stackSet cVerts (b := p ^ 6) fun c _ ↦ by
          rw [hcVerts_card]; exact (hcWalk_len c).2
        rw [hv.card_stackSet] at hsum_le
        calc (#(st.stackSet.biUnion cVerts) : ℝ) ≤ (st.s : ℝ) * p ^ 6 := hsum_le
          _ ≤ (t / p ^ 3) * p ^ 6 := mul_le_mul_of_nonneg_right hs_lt.le (by positivity)
          _ = t * p ^ 3 := by field_simp [hp_ne]
      have h_img_le : (#(st.X.image st.entryX) : ℝ) ≤ 2 * t * p ^ 3 := by
        have h1 : #(st.X.image st.entryX) ≤ T₀ :=
          le_trans Finset.card_image_le (by have := hv.card_partition; omega)
        have hcast : (#(st.X.image st.entryX) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast h1
        have hp3_ge1 : (1 : ℝ) ≤ p ^ 3 := one_le_pow₀ (by linarith)
        calc (#(st.X.image st.entryX) : ℝ) ≤ 2 * t := le_trans hcast (by linarith)
          _ = 2 * t * 1 := by ring
          _ ≤ 2 * t * p ^ 3 := mul_le_mul_of_nonneg_left hp3_ge1 (by positivity)
      have hW_5 : (#W_forbid : ℝ) ≤ 5 * t * p ^ 3 := by
        have hu1 := Finset.card_union_le (st.usedInt ∪ st.stackSet.biUnion cVerts)
          (st.X.image st.entryX)
        have hu2 := Finset.card_union_le st.usedInt (st.stackSet.biUnion cVerts)
        have htot : (#W_forbid : ℝ) ≤ (#st.usedInt : ℝ) +
            (#(st.stackSet.biUnion cVerts) : ℝ) + (#(st.X.image st.entryX) : ℝ) := by
          exact_mod_cast le_trans hu1 (Nat.add_le_add_right hu2 _)
        linarith
      have hbound : 100 * (t / 4) * p ^ 3 ≤ (1 / 4) * sublinearEps x ε₁ 15 * x :=
        hundred_mul_K_mul_p_cube_le_quarter_sublinearEps
          (K := t / 4) hε₀ hε₁ hn1 (by positivity) hx8 hx_le_n
      linarith [show 0 ≤ t * p ^ 3 by positivity]
    obtain ⟨u, v, P, hu_AX, hv_AU, hP_path, hP_len, hP_noW, hP_intAB⟩ :=
      exists_short_walk_avoiding_finset hε₀ hε₁.le hexp hx8 hx_AX hx_AU hW_bound
    obtain ⟨c, hcX, hu_c⟩ := Finset.mem_biUnion.mp hu_AX
    obtain ⟨c', hc'U, hv_c'⟩ := Finset.mem_biUnion.mp hv_AU
    refine hv.no_cross_path c hcX c' hc'U u
      (List.mem_toFinset.mp (Finset.mem_of_mem_erase hu_c)) (Finset.ne_of_mem_erase hu_c)
      v (List.mem_toFinset.mp hv_c') P hP_path hP_len ?_
    intro w hw_int
    obtain ⟨hw_sup, hwu, hwv⟩ := (mem_internalVertsList_iff hP_path).mp hw_int
    have hw_notW : w ∉ W_forbid := hP_noW w hw_sup
    obtain ⟨hw_notAX, hw_notAU⟩ := hP_intAB w hw_sup hwu hwv
    refine ⟨fun hw_used ↦ hw_notW (Finset.mem_union_left _ (Finset.mem_union_left _ hw_used)), ?_⟩
    intro i hwi
    have hwi_fin : w ∈ cVerts i := List.mem_toFinset.mpr hwi
    have hi_univ : i ∈ st.X ∪ st.stackSet ∪ st.U :=
      hv.partition_univ.symm ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp hi_univ with hi_XS | hi_U
    · rcases Finset.mem_union.mp hi_XS with hi_X | hi_S
      · by_cases hweq : w = st.entryX i
        · exact hw_notW (Finset.mem_union_right _ (hweq ▸ Finset.mem_image_of_mem _ hi_X))
        · exact hw_notAX (Finset.mem_biUnion.mpr ⟨i, hi_X, Finset.mem_erase.mpr ⟨hweq, hwi_fin⟩⟩)
      · exact hw_notW (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hi_S, hwi_fin⟩)))
    · exact hw_notAU (Finset.mem_biUnion.mpr ⟨i, hi_U, hwi_fin⟩)
  let ⟨C, hC_len, hC_lnk⟩ := buildChainFromCycleDFS hcWalk_cyc hcWalk_disj hv
  exact ⟨st.s, C, hs_ge, fun j ↦ by rw [hC_len j]; exact hcWalk_len (st.idx j), hC_lnk⟩

/-- Exact-length specialization of `exists_long_chain_of_disjoint_cycles`: under the same
hypotheses, truncating via `Chain.take` produces a chain of exact length `⌈t / p ^ 3⌉₊`. -/
theorem exists_exact_chain_of_disjoint_cycles {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      ∀ {m_cyc : ℕ} (roots : Fin m_cyc → V) (cycles : (i : Fin m_cyc) → H.Walk (roots i) (roots i)),
        (Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10 ≤ (m_cyc : ℝ) →
        (∀ i : Fin m_cyc, (cycles i).IsCycle) →
        (∀ i : Fin m_cyc,
          ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ ((cycles i).length : ℝ) ∧
          ((cycles i).length : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) →
        (∀ i j : Fin m_cyc, i ≠ j → ∀ v ∈ (cycles i).support, v ∉ (cycles j).support) →
        ∃ C : Chain H ⌈((Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10) /
            ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3⌉₊,
          (∀ j, ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ ((C.nodes j).cycle.length : ℝ) ∧
            ((C.nodes j).cycle.length : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) ∧
          (∀ (j) (hj : j.1 + 1 < _),
            ((C.links j hj).length : ℝ) ≤ (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3) := by
  obtain ⟨N₀, hN₀⟩ := exists_long_chain_of_disjoint_cycles.{u} hε₀ hε₁
  refine ⟨N₀, fun {V} _ H hN hexp {m_cyc} roots cycles hm hcyc hlen hdisj ↦ ?_⟩
  obtain ⟨l, C, hl_ge, hC_len, hC_lnk⟩ := hN₀ H hN hexp roots cycles hm hcyc hlen hdisj
  have hm₀_le := Nat.ceil_le.mpr hl_ge
  exact ⟨C.take _ hm₀_le, fun j ↦ hC_len (Fin.castLE hm₀_le j),
    fun j hj ↦ hC_lnk (Fin.castLE hm₀_le j) (lt_of_lt_of_le hj hm₀_le)⟩

end CycleDFSAndChain

private lemma unpack_disjoint_hamiltonianSubsets {V : Type*} {H : SimpleGraph V} {m_cyc : ℕ}
    (A : Fin m_cyc → Finset V) (hA : ∀ i, IsHamiltonianSubset H (A i))
    (hdisj : Pairwise (Disjoint on A)) :
    ∃ (roots : Fin m_cyc → V) (cycles : (i : Fin m_cyc) → H.Walk (roots i) (roots i)),
      (∀ i, (cycles i).IsCycle) ∧ (∀ i, (cycles i).length = #(A i)) ∧
      (∀ i j, i ≠ j → ∀ v ∈ (cycles i).support, v ∉ (cycles j).support) := by
  classical
  let roots : Fin m_cyc → V := fun i ↦ Classical.choose (hA i)
  let cycles : (i : Fin m_cyc) → H.Walk (roots i) (roots i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (hA i))
  have hspec : ∀ i, (cycles i).IsCycle ∧ ∀ v, v ∈ (cycles i).support.tail ↔ v ∈ A i :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hA i))
  have hmem : ∀ i v, v ∈ (cycles i).support ↔ v ∈ A i := fun i v ↦ by
    rw [← (cycles i).cons_tail_support, List.mem_cons]
    refine ⟨?_, fun hv ↦ Or.inr (((hspec i).2 v).mpr hv)⟩
    rintro (rfl | hv)
    · exact ((hspec i).2 _).mp ((cycles i).end_mem_tail_support (hspec i).1.not_nil)
    · exact ((hspec i).2 v).mp hv
  refine ⟨roots, cycles, fun i ↦ (hspec i).1, fun i ↦ ?_, fun i j hij v hvi hvj ↦
    Finset.disjoint_left.mp (hdisj hij) ((hmem i v).mp hvi) ((hmem j v).mp hvj)⟩
  have hto : (cycles i).support.toFinset = A i := by ext v; simp [hmem i]
  rw [← hto, card_cycle_support_toFinset (hspec i).1]

/-- Variant of `exists_long_chain_of_disjoint_cycles` accepting a family of pairwise-disjoint
`Finset V` Hamiltonian subsets of cardinalities in `[p ^ 5, p ^ 6]`. -/
theorem exists_long_chain_of_disjoint_hamiltonianSubsets {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      ∀ {m_cyc : ℕ} (A : Fin m_cyc → Finset V),
        (Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10 ≤ (m_cyc : ℝ) →
        (∀ i : Fin m_cyc, IsHamiltonianSubset H (A i)) →
        (∀ i : Fin m_cyc,
          ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ (#(A i) : ℝ) ∧
          (#(A i) : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) →
        Pairwise (Disjoint on A) →
        ∃ (l : ℕ) (C : Chain H l),
          ((Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10) /
            ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3 ≤ (l : ℝ) ∧
          (∀ j : Fin l,
            ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ ((C.nodes j).cycle.length : ℝ) ∧
            ((C.nodes j).cycle.length : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) ∧
          (∀ (j : Fin l) (hj : j.1 + 1 < l),
            ((C.links j hj).length : ℝ) ≤ (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3) := by
  obtain ⟨N₀, hN₀⟩ := exists_long_chain_of_disjoint_cycles.{u} hε₀ hε₁
  refine ⟨N₀, fun {V} _ H hN hexp {m_cyc} A hm hA hlen hdisj ↦ ?_⟩
  obtain ⟨roots, cycles, hcyc, hclen, hcdisj⟩ := unpack_disjoint_hamiltonianSubsets A hA hdisj
  exact hN₀ H hN hexp roots cycles hm hcyc (fun i ↦ by rw [hclen i]; exact hlen i) hcdisj

/-! ### 4. Closing Long Chains into Wheels -/

section WheelFromChain

/-- Existence of a long $\ell$-wheel from a long chain in a Komlós–Szemerédi `(ε₁, 15)`-sublinear
expander: for `0 < ε₁ < 1`, there exists `N₀ : ℕ` such that for every finite simple graph
`H : SimpleGraph V` on `n ≥ N₀` vertices satisfying `IsSublinearExpander H ε₁ 15`, letting
`p = (20 / ε₁) * log n`, `t = n / p ^ 10`, and `r = (2 / ε₁) * (log n) ^ 3`, if `H` contains an
`m`-chain `C_in : Chain H m` with `t / p ^ 3 ≤ m`, all cycle lengths in `[p ^ 5, p ^ 6]`, and all
linking paths of length `≤ r`, then `H` contains an `l`-wheel `W : Wheel H l` with
`2 * t / p ^ 6 ≤ l`. -/
theorem exists_wheel_of_chain {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      ∀ {m : ℕ} (C_in : Chain H m),
        ((Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10) /
          ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3 ≤ (m : ℝ) →
        (∀ i : Fin m,
          ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ ((C_in.nodes i).cycle.length : ℝ) ∧
          ((C_in.nodes i).cycle.length : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) →
        (∀ (i : Fin m) (hi : i.1 + 1 < m),
          ((C_in.links i hi).length : ℝ) ≤ (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3) →
        ∃ (l : ℕ) (_ : Wheel H l),
          2 * ((Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10) /
            ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6 ≤ (l : ℝ) := by
  refine ⟨expanderWheelThreshold ε₁, fun {V} _ H hN hexp {m} C_in hm_ge hlen_in hlink_in ↦ ?_⟩
  classical
  let n : ℝ := (Fintype.card V : ℝ); let L : ℝ := Real.log n
  let p : ℝ := (20 / ε₁) * L; let t : ℝ := n / p ^ 10; let r : ℝ := (2 / ε₁) * L ^ 3
  have hp4000 : 4000 ≤ p := four_thousand_le_p hε₀ hε₁ hN rfl
  have hp_ne : p ≠ 0 := by linarith
  have hn_p16 : 100 * p ^ 16 ≤ n := hundred_mul_p_pow_sixteen_le_n hε₀ hN rfl
  have hL_nonneg : 0 ≤ L := le_trans (by positivity) (two_hundred_div_sq_le_log hN rfl)
  have hr_p3 : 4000 * r ≤ p ^ 3 := four_thousand_mul_r_le_p_cube hε₀ hε₁ hL_nonneg
  have ht_div_p6_ge100 : 100 ≤ t / p ^ 6 := by
    dsimp [t]; rw [div_div, le_div_iff₀ (by positivity)]; simpa [← pow_add] using hn_p16
  have hn1 : 1 < n := by
    have hN2 : 2 ≤ Fintype.card V := le_trans (le_max_left _ _) hN
    dsimp [n]; exact_mod_cast (show 1 < Fintype.card V by omega)
  let m₀ : ℕ := ⌈t / p ^ 3⌉₊
  have hm₀_le_m : m₀ ≤ m := Nat.ceil_le.mpr hm_ge
  let C : Chain H m₀ := C_in.take m₀ hm₀_le_m
  have hlen : ∀ i : Fin m₀, p ^ 5 ≤ ((C.nodes i).cycle.length : ℝ) ∧
      ((C.nodes i).cycle.length : ℝ) ≤ p ^ 6 := fun i ↦ hlen_in (Fin.castLE hm₀_le_m i)
  have hlink : ∀ (i : Fin m₀) (hi : i.1 + 1 < m₀), ((C.links i hi).length : ℝ) ≤ r :=
    fun i hi ↦ hlink_in (Fin.castLE hm₀_le_m i) (lt_of_lt_of_le hi hm₀_le_m)
  have hm₀_ge : t / p ^ 3 ≤ (m₀ : ℝ) := Nat.le_ceil _
  have hm₀_lt : (m₀ : ℝ) < t / p ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht_p6_eq : t / p ^ 6 = (t / p ^ 3) / p ^ 3 := by field_simp [hp_ne]
  have hm₀_div_p3_ge100 : 100 ≤ (m₀ : ℝ) / p ^ 3 :=
    le_trans ht_div_p6_ge100 (ht_p6_eq ▸ div_le_div_of_nonneg_right hm₀_ge (by positivity))
  have hm₀_ge_10000 : 10000 ≤ m₀ := by
    have hp3_ge100 : (100 : ℝ) ≤ p ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp4000 3)
    have h1 := hm₀_div_p3_ge100; rw [le_div_iff₀ (by positivity)] at h1
    exact_mod_cast (show (10000 : ℝ) ≤ (m₀ : ℝ) by nlinarith)
  let δ : ℕ := ⌈t / p ^ 6⌉₊ + 1
  have hδ_ge101 : 101 ≤ δ := by
    have h100 : (100 : ℕ) ≤ ⌈t / p ^ 6⌉₊ := by
      exact_mod_cast le_trans ht_div_p6_ge100 (Nat.le_ceil _)
    omega
  have hδ_lt : (δ : ℝ) < (m₀ : ℝ) / p ^ 3 + 2 := by
    have hceil : (⌈t / p ^ 6⌉₊ : ℝ) < t / p ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht_le_m₀ : t / p ^ 6 ≤ (m₀ : ℝ) / p ^ 3 :=
      ht_p6_eq ▸ div_le_div_of_nonneg_right hm₀_ge (by positivity)
    dsimp [δ]; push_cast; linarith
  have hδ_nat_small : 20 * δ ≤ m₀ := by
    have hp3_4000 : (4000 : ℝ) ≤ p ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp4000 3)
    have h1 : (m₀ : ℝ) / p ^ 3 ≤ (m₀ : ℝ) / 4000 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hp3_4000
    have h2 : (10000 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge_10000
    exact_mod_cast (show 20 * (δ : ℝ) ≤ (m₀ : ℝ) by linarith)
  let I₁ : Finset (Fin m₀) := Finset.univ.filter fun i ↦ i.1 ≤ m₀ / 2 - δ
  let I_mid : Finset (Fin m₀) := Finset.univ.filter fun i ↦ m₀ / 2 - δ < i.1 ∧ i.1 ≤ m₀ / 2 + δ
  let I₂ : Finset (Fin m₀) := Finset.univ.filter fun i ↦ m₀ / 2 + δ < i.1
  have hI₁_card : (4 / 10) * (m₀ : ℝ) ≤ (#I₁ : ℝ) := by
    let k₁ : ℕ := m₀ / 2 - δ + 1
    have hk₁ : k₁ ≤ m₀ := by omega
    have hsub : Finset.univ.map (Fin.castLEEmb hk₁) ⊆ I₁ := fun i hi ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castLEEmb_apply,
        Fin.val_castLE]; omega
    have hreal : (k₁ : ℝ) ≤ (#I₁ : ℝ) := Nat.cast_le.mpr (by simpa using Finset.card_le_card hsub)
    have hk₁_r : 4 * (m₀ : ℝ) ≤ 10 * (k₁ : ℝ) := by exact_mod_cast (show 4 * m₀ ≤ 10 * k₁ by omega)
    linarith
  have hI₂_card : (4 / 10) * (m₀ : ℝ) ≤ (#I₂ : ℝ) := by
    let k₂ : ℕ := m₀ - (m₀ / 2 + δ + 1)
    let e₂ : Fin k₂ ↪ Fin m₀ :=
      ⟨fun a ↦ ⟨m₀ / 2 + δ + 1 + a.1, by omega⟩, fun a b h ↦ Fin.ext (by simp at h; omega)⟩
    have hsub : Finset.univ.map e₂ ⊆ I₂ := fun i hi ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
      simp only [I₂, e₂, Finset.mem_filter, Finset.mem_univ, true_and]; change _ < _ + _; omega
    have hreal : (k₂ : ℝ) ≤ (#I₂ : ℝ) := Nat.cast_le.mpr (by simpa using Finset.card_le_card hsub)
    have hk₂_r : 4 * (m₀ : ℝ) ≤ 10 * (k₂ : ℝ) := by exact_mod_cast (show 4 * m₀ ≤ 10 * k₂ by omega)
    linarith
  have hImid_card : #I_mid ≤ 2 * δ := by
    have hsub : I_mid.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Icc (m₀ / 2 - δ + 1) (m₀ / 2 + δ) :=
      fun k hk ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
        have hi' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Icc.mpr ⟨by dsimp; omega, hi'.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Nat.card_Icc] at hle; omega
  let nodeInt : Fin m₀ → Finset V :=
    fun i ↦ (((C.nodes i).cycle.support.toFinset).erase (C.nodes i).inV).erase (C.nodes i).outV
  have hnodeInt_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m₀))) nodeInt := by
    intro i _ j _ hij; refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
    have hvi1 := Finset.mem_of_mem_erase hvi
    have hvi_sup := List.mem_toFinset.mp (Finset.mem_of_mem_erase hvi1)
    have hvj_sup := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvj))
    exact (C.disjoint_cycles i j hij v hvi_sup hvj_sup).1.elim
      (Finset.ne_of_mem_erase hvi1) (Finset.ne_of_mem_erase hvi)
  have hp5_ge : (20 : ℝ) ≤ p ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp4000 5)
  have hnodeInt_card : ∀ i : Fin m₀, (9 / 10) * p ^ 5 ≤ (#(nodeInt i) : ℝ) := fun i ↦ by
    have hcyc_card := card_cycle_support_toFinset (C.nodes i).isCycle
    have h1 : #((C.nodes i).cycle.support.toFinset) - 2 ≤ #(nodeInt i) := by
      have ha := Finset.pred_card_le_card_erase (s := (C.nodes i).cycle.support.toFinset)
        (a := (C.nodes i).inV)
      have hb := Finset.pred_card_le_card_erase
        (s := ((C.nodes i).cycle.support.toFinset).erase (C.nodes i).inV) (a := (C.nodes i).outV)
      dsimp [nodeInt]; omega
    have h3 : 3 ≤ #((C.nodes i).cycle.support.toFinset) :=
      hcyc_card ▸ (C.nodes i).isCycle.three_le_length
    have hcast : ((C.nodes i).cycle.length : ℝ) - 2 ≤ (#(nodeInt i) : ℝ) := by
      have h2 := Nat.cast_le (α := ℝ).mpr h1
      rw [Nat.cast_sub (by omega), hcyc_card] at h2; exact h2
    linarith [(hlen i).1]
  let X₁ : Finset V := I₁.biUnion nodeInt
  let X₂ : Finset V := I₂.biUnion nodeInt
  let W_mid : Finset V := I_mid.biUnion fun i ↦ (C.nodes i).cycle.support.toFinset
  let W_links : Finset V := Finset.univ.biUnion fun i : Fin m₀ ↦
    {(C.nodes i).inV, (C.nodes i).outV} ∪
      (if hi : i.1 + 1 < m₀ then (C.links i hi).support.toFinset else ∅)
  let W_forbid : Finset V := W_mid ∪ W_links
  let x : ℝ := ((m₀ : ℝ) / 3) * p ^ 5
  have hx8 : 8 ≤ x := by
    have hm₀_3 : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (show 3 ≤ m₀ by omega)
    change 8 ≤ ((m₀ : ℝ) / 3) * p ^ 5; nlinarith
  have hx_le_n : x ≤ n := by
    have ht_ge1 : 1 ≤ t / p ^ 3 := by
      have hp3_ge1 : (1 : ℝ) ≤ p ^ 3 := one_le_pow₀ (by linarith)
      calc (1 : ℝ) ≤ 100 * 1 := by norm_num
        _ ≤ (t / p ^ 6) * p ^ 3 := mul_le_mul ht_div_p6_ge100 hp3_ge1 zero_le_one (by positivity)
        _ = t / p ^ 3 := by field_simp [hp_ne]
    have hm₀_2t : (m₀ : ℝ) ≤ 2 * (t / p ^ 3) := by linarith
    have hn_div : n / p ^ 8 ≤ n := div_le_self (by positivity) (one_le_pow₀ (by linarith))
    have hx_2 : x ≤ (2 / 3) * (n / p ^ 8) := by
      calc x ≤ ((2 * (t / p ^ 3)) / 3) * p ^ 5 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm₀_2t (by norm_num))
              (by positivity)
        _ = (2 / 3) * (n / p ^ 8) := by dsimp [t]; field_simp [hp_ne]
    linarith [show 0 ≤ n / p ^ 8 by positivity]
  have h36 : x ≤ ((4 / 10) * (m₀ : ℝ)) * ((9 / 10) * p ^ 5) := by
    dsimp [x]; nlinarith [show 0 ≤ (m₀ : ℝ) * p ^ 5 by positivity]
  have hx_X₁ : x ≤ (#X₁ : ℝ) :=
    le_trans h36 (le_trans (mul_le_mul_of_nonneg_right hI₁_card (by positivity))
      (card_biUnion_ge_of_pairwiseDisjoint I₁ nodeInt
        (hnodeInt_disj.subset (Finset.coe_subset.mpr (Finset.subset_univ I₁)))
        fun i _ ↦ hnodeInt_card i))
  have hx_X₂ : x ≤ (#X₂ : ℝ) :=
    le_trans h36 (le_trans (mul_le_mul_of_nonneg_right hI₂_card (by positivity))
      (card_biUnion_ge_of_pairwiseDisjoint I₂ nodeInt
        (hnodeInt_disj.subset (Finset.coe_subset.mpr (Finset.subset_univ I₂)))
        fun i _ ↦ hnodeInt_card i))
  have hW_bound : (#W_forbid : ℝ) ≤ (1 / 4) * sublinearEps x ε₁ 15 * x := by
    have hW_mid_le : (#W_mid : ℝ) ≤ 3 * (m₀ : ℝ) * p ^ 3 := by
      have hsum := card_biUnion_le_mul I_mid (fun i ↦ (C.nodes i).cycle.support.toFinset)
        (b := p ^ 6) fun i _ ↦ by
          rw [card_cycle_support_toFinset (C.nodes i).isCycle]; exact (hlen i).2
      have hImid_r : (#I_mid : ℝ) ≤ 2 * (δ : ℝ) := by exact_mod_cast hImid_card
      have h4p6 : 4 * p ^ 6 ≤ (m₀ : ℝ) * p ^ 3 := by
        have h100 := hm₀_div_p3_ge100; rw [le_div_iff₀ (by positivity)] at h100
        nlinarith [show 0 ≤ p ^ 3 by positivity, show p ^ 6 = p ^ 3 * p ^ 3 by ring]
      calc (#W_mid : ℝ) ≤ (2 * (δ : ℝ)) * p ^ 6 :=
            le_trans hsum (mul_le_mul_of_nonneg_right hImid_r (by positivity))
        _ ≤ (2 * ((m₀ : ℝ) / p ^ 3 + 2)) * p ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (m₀ : ℝ) * p ^ 3 + 4 * p ^ 6 := by field_simp [hp_ne]; ring
        _ ≤ 3 * (m₀ : ℝ) * p ^ 3 := by linarith
    have hW_links_le : (#W_links : ℝ) ≤ (m₀ : ℝ) * p ^ 3 := by
      have hsum := card_biUnion_le_mul Finset.univ
        (fun i : Fin m₀ ↦ {(C.nodes i).inV, (C.nodes i).outV} ∪
          (if hi : i.1 + 1 < m₀ then (C.links i hi).support.toFinset else ∅))
        (b := p ^ 3) fun i _ ↦ by
          have hp3_ge10 : (10 : ℝ) ≤ p ^ 3 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp4000 3)
          have hpair : #({(C.nodes i).inV, (C.nodes i).outV} : Finset V) ≤ 2 :=
            le_trans (Finset.card_insert_le _ _) (by simp)
          split_ifs with hi
          · have hlnk_card : #((C.links i hi).support.toFinset) ≤ (C.links i hi).length + 1 :=
              (List.toFinset_card_le _).trans_eq (Walk.length_support _)
            have hu_nat : #({(C.nodes i).inV, (C.nodes i).outV} ∪
                (C.links i hi).support.toFinset) ≤ (C.links i hi).length + 3 :=
              le_trans (Finset.card_union_le _ _) (by omega)
            have hc : (#({(C.nodes i).inV, (C.nodes i).outV} ∪
                (C.links i hi).support.toFinset) : ℝ) ≤ ((C.links i hi).length : ℝ) + 3 := by
              exact_mod_cast hu_nat
            linarith [hlink i hi, hr_p3, show 0 ≤ r by positivity]
          · rw [Finset.union_empty]
            have hpair_r : (#({(C.nodes i).inV, (C.nodes i).outV} : Finset V) : ℝ) ≤ 2 := by
              exact_mod_cast hpair
            linarith
      rw [Finset.card_univ, Fintype.card_fin] at hsum; exact hsum
    have htot : (#W_forbid : ℝ) ≤ (#W_mid : ℝ) + (#W_links : ℝ) := by
      exact_mod_cast Finset.card_union_le W_mid W_links
    have hm₀_pos : 0 < (m₀ : ℝ) / 3 := by
      have : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (show 0 < m₀ by omega)
      positivity
    have hb : 100 * ((m₀ : ℝ) / 3) * p ^ 3 ≤ (1 / 4) * sublinearEps x ε₁ 15 * x :=
      hundred_mul_K_mul_p_cube_le_quarter_sublinearEps
        (K := (m₀ : ℝ) / 3) hε₀ hε₁ hn1 hm₀_pos hx8 hx_le_n
    linarith [show 0 ≤ (m₀ : ℝ) * p ^ 3 by positivity]
  obtain ⟨u₁, u₂, P, hu₁_X₁, hu₂_X₂, hP_path, _, hP_noW, hP_intX⟩ :=
    exists_short_walk_avoiding_finset hε₀ hε₁.le hexp hx8 hx_X₁ hx_X₂ hW_bound
  obtain ⟨i₀, hi₀_I₁, hu₁_ni⟩ := Finset.mem_biUnion.mp hu₁_X₁
  obtain ⟨j₀, hj₀_I₂, hu₂_nj⟩ := Finset.mem_biUnion.mp hu₂_X₂
  have hi₀_le : i₀.1 ≤ m₀ / 2 - δ := (Finset.mem_filter.mp hi₀_I₁).2
  have hj₀_gt : m₀ / 2 + δ < j₀.1 := (Finset.mem_filter.mp hj₀_I₂).2
  have hij : i₀.1 + 3 ≤ j₀.1 := by omega
  have hu₁_sup : u₁ ∈ (C.nodes i₀).cycle.support :=
    List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₁_ni))
  have hu₂_sup : u₂ ∈ (C.nodes j₀).cycle.support :=
    List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₂_nj))
  have hverts_cov : C.verts ⊆ X₁ ∪ X₂ ∪ W_forbid := by
    intro v hv; rw [Chain.mem_verts_iff] at hv
    rcases hv with ⟨k, hk_cyc | ⟨hk_lt, hk_lnk⟩⟩
    · by_cases h_io : v = (C.nodes k).inV ∨ v = (C.nodes k).outV
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_union_left _ (by simpa)⟩))
      · push Not at h_io
        have hv_ni : v ∈ nodeInt k := Finset.mem_erase.mpr
          ⟨h_io.2, Finset.mem_erase.mpr ⟨h_io.1, List.mem_toFinset.mpr hk_cyc⟩⟩
        by_cases hk1 : k.1 ≤ m₀ / 2 - δ
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1⟩, hv_ni⟩))
        · by_cases hk2 : k.1 ≤ m₀ / 2 + δ
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega, hk2⟩,
                List.mem_toFinset.mpr hk_cyc⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩, hv_ni⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ k, Finset.mem_union_right _ (by simp [hk_lt, hk_lnk])⟩))
  have hP_avoid : ∀ v ∈ P.support, v ∉ C.verts ∨ v = u₁ ∨ v = u₂ := fun v hv ↦ by
    by_cases hv1 : v = u₁
    · exact Or.inr (Or.inl hv1)
    · by_cases hv2 : v = u₂
      · exact Or.inr (Or.inr hv2)
      · left; intro hvC; obtain ⟨hnX₁, hnX₂⟩ := hP_intX v hv hv1 hv2
        exact (Finset.mem_union.mp (hverts_cov hvC)).elim
          (fun h ↦ (Finset.mem_union.mp h).elim hnX₁ hnX₂) (hP_noW v hv)
  let ⟨l', W, hl'_ge, _⟩ := C.closeToWheel hij hu₁_sup hu₂_sup P hP_path hP_avoid
  refine ⟨l', W, ?_⟩
  have hl'_real : 2 * (δ : ℝ) ≤ (l' : ℝ) := by exact_mod_cast (show 2 * δ ≤ l' by omega)
  have hδ_ge_tp6 : t / p ^ 6 ≤ (δ : ℝ) := by
    have := Nat.le_ceil (t / p ^ 6); dsimp [δ]; push_cast; linarith
  linarith [show 2 * t / p ^ 6 = 2 * (t / p ^ 6) by ring]

/-- Exact-length specialization of `exists_wheel_of_chain` for chains of exact length
`m = ⌈t / p ^ 3⌉₊`. -/
theorem exists_wheel_of_exact_chain {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      ∀ (C : Chain H ⌈((Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10) /
          ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3⌉₊),
        (∀ i, ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ ((C.nodes i).cycle.length : ℝ) ∧
          ((C.nodes i).cycle.length : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) →
        (∀ (i) (hi : i.1 + 1 < _),
          ((C.links i hi).length : ℝ) ≤ (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3) →
        ∃ (l : ℕ) (_ : Wheel H l),
          2 * ((Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10) /
            ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6 ≤ (l : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_wheel_of_chain.{u} hε₀ hε₁
  exact ⟨N₀, fun {V} _ H hN hexp C hlen hlink ↦ hN₀ H hN hexp C (Nat.le_ceil _) hlen hlink⟩

/-- Combined chain-and-wheel step: in a large `(ε₁, 15)`-sublinear expander `H` (`0 < ε₁ < 1`),
at least `t = n / p ^ 10` pairwise vertex-disjoint simple cycles of lengths in `[p ^ 5, p ^ 6]`
yield an `l`-wheel `W : Wheel H l` with `(ε₁ / 20) ^ 16 * (2 * n / (log n) ^ 16) ≤ l`. -/
theorem exists_wheel_of_disjoint_cycles {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      ∀ {m_cyc : ℕ} (roots : Fin m_cyc → V) (cycles : (i : Fin m_cyc) → H.Walk (roots i) (roots i)),
        (Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10 ≤ (m_cyc : ℝ) →
        (∀ i : Fin m_cyc, (cycles i).IsCycle) →
        (∀ i : Fin m_cyc,
          ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ ((cycles i).length : ℝ) ∧
          ((cycles i).length : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) →
        (∀ i j : Fin m_cyc, i ≠ j → ∀ v ∈ (cycles i).support, v ∉ (cycles j).support) →
        ∃ (l : ℕ) (_ : Wheel H l),
          (ε₁ / 20) ^ 16 *
            (2 * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 16) ≤ (l : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := exists_long_chain_of_disjoint_cycles.{u} hε₀ hε₁
  obtain ⟨N₂, hN₂⟩ := exists_wheel_of_chain.{u} hε₀ hε₁
  refine ⟨max 2 (max N₁ N₂), fun {V} _ H hN hexp {m_cyc} roots cycles hm hcyc hlen hdisj ↦ ?_⟩
  obtain ⟨m, C, hm_ge, hC_len, hC_lnk⟩ :=
    hN₁ H (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN) hexp
      roots cycles hm hcyc hlen hdisj
  obtain ⟨l, W, hl_ge⟩ :=
    hN₂ H (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN) hexp C hm_ge hC_len hC_lnk
  refine ⟨l, W, le_trans ?_ hl_ge⟩
  have hn1 : 1 < (Fintype.card V : ℝ) := by
    have : 2 ≤ Fintype.card V := le_trans (le_max_left _ _) hN
    exact_mod_cast (show 1 < Fintype.card V by omega)
  have hL_ne : Real.log (Fintype.card V : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  apply le_of_eq; field_simp [hε₀.ne', hL_ne]

/-- Variant of `exists_wheel_of_disjoint_cycles` accepting pairwise-disjoint `Finset V`
Hamiltonian subsets of cardinalities in `[p ^ 5, p ^ 6]`. -/
theorem exists_wheel_of_disjoint_hamiltonianSubsets {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      ∀ {m_cyc : ℕ} (A : Fin m_cyc → Finset V),
        (Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 10 ≤ (m_cyc : ℝ) →
        (∀ i : Fin m_cyc, IsHamiltonianSubset H (A i)) →
        (∀ i : Fin m_cyc,
          ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 ≤ (#(A i) : ℝ) ∧
          (#(A i) : ℝ) ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6) →
        Pairwise (Disjoint on A) →
        ∃ (l : ℕ) (_ : Wheel H l),
          (ε₁ / 20) ^ 16 *
            (2 * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 16) ≤ (l : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_wheel_of_disjoint_cycles.{u} hε₀ hε₁
  refine ⟨N₀, fun {V} _ H hN hexp {m_cyc} A hm hA hlen hdisj ↦ ?_⟩
  obtain ⟨roots, cycles, hcyc, hclen, hcdisj⟩ := unpack_disjoint_hamiltonianSubsets A hA hdisj
  exact hN₀ H hN hexp roots cycles hm hcyc (fun i ↦ by rw [hclen i]; exact hlen i) hcdisj

end WheelFromChain

end Papers.arxiv_2301_07467
