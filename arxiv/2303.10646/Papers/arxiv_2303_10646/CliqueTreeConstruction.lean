module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10646.CliqueTree

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange

/-!
# Construction of Nice Clique Trees from Perfect Elimination Orderings (`arXiv:2303.10646`, §2.1)

Constructs a nice clique tree rooted at `{r}` of size at most `3 * ω * n` for any finite connected
chordal graph `G` on `n` vertices with clique number `ω = G.cliqueNum`, providing the sharp
repaired versions of Lemmas `tree_dec_inter` and `tree_dec` (`main.tex:188-210`):

- `peoBag`, `peoParent`, `peoTree`: the `n`-node clique tree directly from a perfect elimination
  ordering `σ : Fin n ≃ V` (via `connected_induce_peoSuffix`).
- `niceCliqueTreeOfPEO`: computable conversion of `(peoTree, peoBag)` re-rooted at `σ.symm r` into
  an algebraic `NiceCliqueTree V` with root bag `{r}` and at most `3 * G.cliqueNum * n` nodes.
- `exists_niceCliqueTree_rooted`, `exists_isNiceCliqueTreeDecomp`,
  `exists_isNiceCliqueTreeDecomp_rooted`: existence of algebraic and graph-theoretic nice clique
  trees of size `≤ 3 * G.cliqueNum * Fintype.card V`.
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph

/-! ### PEO suffix connectivity and parent clique tree -/

section PEOCliqueTree

variable {V : Type*} {n : ℕ}

/-- Deleting a simplicial vertex preserves connectedness; hence every suffix `{σ j | m ≤ j}` of a
perfect elimination ordering of a connected graph induces a connected subgraph. -/
theorem connected_induce_peoSuffix {G : SimpleGraph V} (hconn : G.Connected) {σ : Fin n ≃ V}
    (hpeo : G.IsPerfectElimination σ) (m : ℕ) (hm : m < n) :
    (G.induce {v : V | m ≤ (σ.symm v).1}).Connected := by
  induction m with
  | zero =>
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨σ ⟨0, hm⟩, by simp⟩⟩⟩
    obtain ⟨w⟩ := hconn a.1 b.1
    exact ⟨w.induce _ fun z _ ↦ Nat.zero_le _⟩
  | succ m ih =>
    have hprev := ih (by omega)
    let S : Set V := {v : V | m ≤ (σ.symm v).1}
    let S' : Set V := {v : V | m + 1 ≤ (σ.symm v).1}
    let v₀ : V := σ ⟨m, by omega⟩
    have hv₀_symm : σ.symm v₀ = ⟨m, by omega⟩ := σ.symm_apply_apply _
    have hmemS' : ∀ {x : V}, x ∈ S → x ≠ v₀ → x ∈ S' := by
      intro x hx hne
      have hne_idx : (σ.symm x).1 ≠ m := fun heq ↦
        hne (by rw [← σ.apply_symm_apply x]; exact congrArg σ (Fin.ext heq))
      change m + 1 ≤ (σ.symm x).1
      change m ≤ (σ.symm x).1 at hx
      omega
    have hwalk : ∀ (len : ℕ) (x y : S) (hx : x.1 ≠ v₀) (hy : y.1 ≠ v₀)
        (p : (G.induce S).Walk x y), p.length = len →
        (G.induce S').Reachable ⟨x.1, hmemS' x.2 hx⟩ ⟨y.1, hmemS' y.2 hy⟩ := by
      intro len
      induction len using Nat.strongRecOn with
      | ind len ihlen =>
        intro x y hx hy p hp
        cases p with
        | nil => exact Reachable.refl _
        | @cons _ w _ hadj q =>
          by_cases hw : w.1 = v₀
          · cases q with
            | nil => exact (hy hw).elim
            | @cons _ u _ hadj2 q' =>
              have hu_ne : u.1 ≠ v₀ := fun heq ↦ by
                have hloop : G.Adj v₀ v₀ := by
                  have h' : G.Adj w.1 u.1 := hadj2
                  rw [hw, heq] at h'
                  exact h'
                exact G.loopless.irrefl v₀ hloop
              have hq'_len : q'.length < len := by simp [← hp]
              have hreach_uz := ihlen q'.length hq'_len u y hu_ne hy q' rfl
              by_cases hxu : x.1 = u.1
              · have hxe : (⟨x.1, hmemS' x.2 hx⟩ : S') = ⟨u.1, hmemS' u.2 hu_ne⟩ :=
                  Subtype.ext hxu
                exact hxe ▸ hreach_uz
              · have h_mx : (⟨m, by omega⟩ : Fin n) < σ.symm x.1 := by
                  have := hmemS' x.2 hx; exact this
                have h_mu : (⟨m, by omega⟩ : Fin n) < σ.symm u.1 := by
                  have := hmemS' u.2 hu_ne; exact this
                have h_xu_idx : σ.symm x.1 ≠ σ.symm u.1 := fun h ↦ hxu (σ.symm.injective h)
                have hadj_v₀x : G.Adj (σ ⟨m, by omega⟩) (σ (σ.symm x.1)) := by
                  rw [σ.apply_symm_apply]
                  change G.Adj v₀ x.1
                  rw [← hw]
                  exact hadj.symm
                have hadj_v₀u : G.Adj (σ ⟨m, by omega⟩) (σ (σ.symm u.1)) := by
                  rw [σ.apply_symm_apply]
                  change G.Adj v₀ u.1
                  rw [← hw]
                  exact hadj2
                have hadj_xu : G.Adj x.1 u.1 := by
                  have := hpeo h_mx h_mu h_xu_idx hadj_v₀x hadj_v₀u
                  simpa [σ.apply_symm_apply] using this
                have hadj_S' : (G.induce S').Adj ⟨x.1, hmemS' x.2 hx⟩ ⟨u.1, hmemS' u.2 hu_ne⟩ :=
                  hadj_xu
                exact (Adj.reachable hadj_S').trans hreach_uz
          · have hq_len : q.length < len := by simp [← hp]
            have hadj_S' : (G.induce S').Adj ⟨x.1, hmemS' x.2 hx⟩ ⟨w.1, hmemS' w.2 hw⟩ := hadj
            exact (Adj.reachable hadj_S').trans (ihlen q.length hq_len w y hw hy q rfl)
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨σ ⟨m + 1, hm⟩, by simp⟩⟩⟩
    have haS : a.1 ∈ S := Nat.le_of_succ_le a.2
    have hbS : b.1 ∈ S := Nat.le_of_succ_le b.2
    have ha_ne : a.1 ≠ v₀ := fun h ↦ by
      have ha2 : m + 1 ≤ (σ.symm a.1).1 := a.2
      rw [h, hv₀_symm] at ha2; dsimp only at ha2; omega
    have hb_ne : b.1 ≠ v₀ := fun h ↦ by
      have hb2 : m + 1 ≤ (σ.symm b.1).1 := b.2
      rw [h, hv₀_symm] at hb2; dsimp only at hb2; omega
    obtain ⟨p⟩ := hprev ⟨a.1, haS⟩ ⟨b.1, hbS⟩
    exact hwalk p.length ⟨a.1, haS⟩ ⟨b.1, hbS⟩ ha_ne hb_ne p rfl

variable [Fintype V] [DecidableEq V]

/-- The PEO bag at index `i : Fin n`: `σ i` together with its later neighbors `{σ j | i < j}`. -/
@[expose, nolint defsWithUnderscore]
def peoBag (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) : Finset V :=
  insert (σ i) (Finset.univ.filter fun u ↦ i < σ.symm u ∧ G.Adj (σ i) u)

/-- Membership characterization for `peoBag`. -/
theorem mem_peoBag_iff {G : SimpleGraph V} [DecidableRel G.Adj] {σ : Fin n ≃ V} {i : Fin n}
    {u : V} : u ∈ peoBag G σ i ↔ u = σ i ∨ (i < σ.symm u ∧ G.Adj (σ i) u) := by
  simp [peoBag]

/-- Every `peoBag` is nonempty (contains `σ i`). -/
theorem peoBag_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    (peoBag G σ i).Nonempty :=
  ⟨σ i, Finset.mem_insert_self _ _⟩

/-- Every `peoBag` of a perfect elimination ordering is a clique of `G`. -/
theorem peoBag_isClique {G : SimpleGraph V} [DecidableRel G.Adj] {σ : Fin n ≃ V}
    (hpeo : G.IsPerfectElimination σ) (i : Fin n) : G.IsClique (peoBag G σ i : Set V) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_peoBag_iff] at hu hv
  rcases hu with rfl | ⟨hiu, hadju⟩
  · rcases hv with rfl | ⟨-, hadjv⟩
    · exact (huv rfl).elim
    · exact hadjv
  · rcases hv with rfl | ⟨hiv, hadjv⟩
    · exact hadju.symm
    · have hne : σ.symm u ≠ σ.symm v := fun h ↦ huv (σ.symm.injective h)
      have := hpeo hiu hiv hne (by simpa using hadju) (by simpa using hadjv)
      simpa using this

/-- Every `peoBag` has cardinality at most `G.cliqueNum`. -/
theorem peoBag_card_le_cliqueNum {G : SimpleGraph V} [DecidableRel G.Adj] {σ : Fin n ≃ V}
    (hpeo : G.IsPerfectElimination σ) (i : Fin n) : (peoBag G σ i).card ≤ G.cliqueNum :=
  (peoBag_isClique hpeo i).card_le_cliqueNum

omit [Fintype V] [DecidableEq V] in
/-- The parent index of `i : Fin n` in the PEO clique tree: the smallest `j > i` such that
`G.Adj (σ i) (σ j)`, or `i` itself when no such `j` exists. -/
@[expose, nolint defsWithUnderscore]
def peoParent (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) : Fin n :=
  let s := Finset.univ.filter fun j : Fin n ↦ i < j ∧ G.Adj (σ i) (σ j)
  if h : s.Nonempty then s.min' h else i

omit [Fintype V] [DecidableEq V] in
/-- In a connected graph with PEO `σ`, every non-last vertex `i` (`i.1 + 1 < n`) has a later
neighbor, and `peoParent G σ i` is the minimum such neighbor. -/
theorem peoParent_spec {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {σ : Fin n ≃ V} (hpeo : G.IsPerfectElimination σ) {i : Fin n} (hi : i.1 + 1 < n) :
    i < peoParent G σ i ∧ G.Adj (σ i) (σ (peoParent G σ i)) ∧
      ∀ j : Fin n, i < j → G.Adj (σ i) (σ j) → peoParent G σ i ≤ j := by
  let s := Finset.univ.filter fun j : Fin n ↦ i < j ∧ G.Adj (σ i) (σ j)
  have hs : s.Nonempty := by
    have hcs := connected_induce_peoSuffix hconn hpeo i.1 (by omega)
    let a : {v : V | i.1 ≤ (σ.symm v).1} := ⟨σ i, by simp⟩
    let b : {v : V | i.1 ≤ (σ.symm v).1} :=
      ⟨σ ⟨n - 1, by omega⟩, by simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]; omega⟩
    have hab : a ≠ b := fun h ↦ by
      have hv := congrArg Subtype.val h
      have hi_eq := congrArg Fin.val (σ.injective hv)
      dsimp at hi_eq; omega
    obtain ⟨p⟩ := hcs a b
    have hfirst : ∀ (x y : {v : V | i.1 ≤ (σ.symm v).1}), x.1 = σ i → x ≠ y →
        (G.induce {v : V | i.1 ≤ (σ.symm v).1}).Walk x y → s.Nonempty := by
      intro x y hx hxy q
      cases q with
      | nil => exact (hxy rfl).elim
      | @cons _ w _ hadj _ =>
        have hw_ne : w.1 ≠ σ i := fun h ↦ hadj.ne (Subtype.ext (hx.trans h.symm))
        have hw_gt : i < σ.symm w.1 := by
          have hle : i.1 ≤ (σ.symm w.1).1 := w.2
          have hne : (σ.symm w.1).1 ≠ i.1 := fun h ↦
            hw_ne (by rw [← σ.apply_symm_apply w.1]; exact congrArg σ (Fin.ext h))
          exact Nat.lt_of_le_of_ne hle hne.symm
        refine ⟨σ.symm w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_gt, ?_⟩⟩
        have hadj' : G.Adj (σ i) w.1 := hx ▸ hadj
        simpa using hadj'
    exact hfirst a b rfl hab p
  have hmem := Finset.mem_filter.mp (Finset.min'_mem s hs)
  refine ⟨?_, ?_, ?_⟩
  · simp only [peoParent, s, hs, ↓reduceDIte]; exact hmem.2.1
  · simp only [peoParent, s, hs, ↓reduceDIte]; exact hmem.2.2
  · intro j hij hadj
    simp only [peoParent, s, hs, ↓reduceDIte]
    exact Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hadj⟩)

omit [Fintype V] [DecidableEq V] in
/-- The `n`-node undirected PEO clique tree on `Fin n` induced by `peoParent`. -/
@[expose, nolint defsWithUnderscore]
def peoTree (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ peoParent G σ i = j) ∨ (j < i ∧ peoParent G σ j = i)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl i hlt⟩

omit [Fintype V] [DecidableEq V] in
@[nolint defsWithUnderscore]
instance instDecidableRelPeoTree (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) :
    DecidableRel (peoTree G σ).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ < _ ∧ _ = _) ∨ (_ < _ ∧ _ = _)))

omit [Fintype V] [DecidableEq V] in
/-- The PEO clique graph is a tree on `Fin n`. -/
theorem peoTree_isTree {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {σ : Fin n ≃ V} (hpeo : G.IsPerfectElimination σ) (hn : 0 < n) :
    (peoTree G σ).IsTree := by
  have hreach_last : ∀ i : Fin n, (peoTree G σ).Reachable i ⟨n - 1, by omega⟩ := by
    intro i
    generalize hd : n - 1 - i.1 = d
    induction d using Nat.strongRecOn generalizing i with
    | ind d ih =>
      by_cases hi : i.1 + 1 < n
      · have hspec := peoParent_spec hconn hpeo hi
        have hstep : (peoTree G σ).Adj i (peoParent G σ i) := Or.inl ⟨hspec.1, rfl⟩
        have hlt : n - 1 - (peoParent G σ i).1 < d := by
          have := hspec.1; have := (peoParent G σ i).2; omega
        exact (Adj.reachable hstep).trans (ih _ hlt (peoParent G σ i) rfl)
      · have hi2 := i.2
        have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by change i.1 = n - 1; omega)
        rw [heq]
  refine ⟨(connected_iff _).mpr ⟨fun u v ↦ (hreach_last u).trans (hreach_last v).symm,
    ⟨⟨n - 1, by omega⟩⟩⟩, ?_⟩
  intro u c hc
  have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_min⟩ := c.support.toFinset.exists_min_image Fin.val hne
  have hw_supp : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let cr := c.rotate w hw_supp
  have hcr : cr.IsCycle := hc.rotate hw_supp
  have h1 : (peoTree G σ).Adj w cr.snd := cr.adj_snd hcr.not_nil
  have h2 : (peoTree G σ).Adj cr.penultimate w := cr.adj_penultimate hcr.not_nil
  have hsnd_ge : w.1 ≤ cr.snd.1 := hw_min _ (List.mem_toFinset.mpr
    ((Walk.mem_support_rotate_iff c w hw_supp).mp (cr.getVert_mem_support 1)))
  have hpen_ge : w.1 ≤ cr.penultimate.1 := hw_min _ (List.mem_toFinset.mpr
    ((Walk.mem_support_rotate_iff c w hw_supp).mp (cr.getVert_mem_support (cr.length - 1))))
  have hsnd_eq : peoParent G σ w = cr.snd := by
    rcases h1 with ⟨_, hpw⟩ | ⟨hlt, _⟩
    · exact hpw
    · exfalso; exact not_lt.mpr hsnd_ge hlt
  have hpen_eq : peoParent G σ w = cr.penultimate := by
    rcases h2 with ⟨hlt, _⟩ | ⟨_, hpw⟩
    · exfalso; exact not_lt.mpr hpen_ge hlt
    · exact hpw
  exact hcr.snd_ne_penultimate (hsnd_eq.symm.trans hpen_eq)

/-- `(peoTree G σ, peoBag G σ)` is a tree decomposition of `G`. -/
theorem peoTree_isTreeDecomposition {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {σ : Fin n ≃ V} (hpeo : G.IsPerfectElimination σ) (hn : 0 < n) :
    G.IsTreeDecomposition (peoTree G σ) (fun i ↦ (peoBag G σ i : Set V)) := by
  refine ⟨peoTree_isTree hconn hpeo hn, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨σ.symm v, by rw [mem_peoBag_iff]; exact Or.inl (σ.apply_symm_apply v).symm⟩
  · intro u v hadj
    rcases lt_trichotomy (σ.symm u) (σ.symm v) with hlt | heq | hgt
    · refine ⟨σ.symm u, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_peoBag_iff]; exact Or.inl (σ.apply_symm_apply u).symm
      · rw [Finset.mem_coe, mem_peoBag_iff]
        exact Or.inr ⟨hlt, by simpa using hadj⟩
    · exact (hadj.ne (σ.symm.injective heq)).elim
    · refine ⟨σ.symm v, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_peoBag_iff]
        exact Or.inr ⟨hgt, by simpa using hadj.symm⟩
      · rw [Finset.mem_coe, mem_peoBag_iff]; exact Or.inl (σ.apply_symm_apply v).symm
  · intro v
    let k := σ.symm v
    have hk_mem : v ∈ (peoBag G σ k : Set V) := by
      rw [Finset.mem_coe, mem_peoBag_iff]; exact Or.inl (σ.apply_symm_apply v).symm
    have to_k : ∀ (i : Fin n) (hi : v ∈ (peoBag G σ i : Set V)),
        ((peoTree G σ).induce {t : Fin n | v ∈ (peoBag G σ t : Set V)}).Reachable
          ⟨i, hi⟩ ⟨k, hk_mem⟩ := by
      intro i hi
      have hik : i.1 ≤ k.1 := by
        rw [Finset.mem_coe, mem_peoBag_iff] at hi
        rcases hi with rfl | ⟨hlt, -⟩
        · simp [k]
        · exact Nat.le_of_lt hlt
      generalize hd : k.1 - i.1 = d
      induction d using Nat.strongRecOn generalizing i with
      | ind d ih =>
        by_cases heq : i = k
        · subst heq; exact Reachable.refl _
        · have hlt : i < k := Nat.lt_of_le_of_ne hik (fun h ↦ heq (Fin.ext h))
          have hi_lt : i.1 + 1 < n := by have := k.2; omega
          have hadj_iv : G.Adj (σ i) v := by
            rw [Finset.mem_coe, mem_peoBag_iff] at hi
            rcases hi with hv | ⟨-, hadj⟩
            · exfalso; exact heq (by simp [k, hv])
            · exact hadj
          have hspec := peoParent_spec hconn hpeo hi_lt
          let p := peoParent G σ i
          have hpk : p ≤ k := hspec.2.2 k hlt (by simpa [k] using hadj_iv)
          have hp_mem : v ∈ (peoBag G σ p : Set V) := by
            rw [Finset.mem_coe, mem_peoBag_iff]
            rcases eq_or_lt_of_le hpk with hpeq | hp_lt
            · rw [hpeq]; exact Or.inl (σ.apply_symm_apply v).symm
            · refine Or.inr ⟨hp_lt, ?_⟩
              have := hpeo hspec.1 hlt (ne_of_lt hp_lt) hspec.2.1 (by simpa [k] using hadj_iv)
              simpa [k] using this
          have hstep : ((peoTree G σ).induce {t | v ∈ (peoBag G σ t : Set V)}).Adj
              ⟨i, hi⟩ ⟨p, hp_mem⟩ := Or.inl ⟨hspec.1, rfl⟩
          have hd' : k.1 - p.1 < d := by have := hspec.1; omega
          exact (Adj.reachable hstep).trans (ih _ hd' p hp_mem hpk rfl)
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact (to_k a ha).trans (to_k b hb).symm

/-- Adjacent bags in `peoTree G σ` always intersect (contain `σ (peoParent G σ i)`). -/
theorem peoBag_inter_nonempty_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin n ≃ V} (hconn : G.Connected) (hpeo : G.IsPerfectElimination σ)
    {i j : Fin n} (hadj : (peoTree G σ).Adj i j) :
    (peoBag G σ i ∩ peoBag G σ j).Nonempty := by
  rcases hadj with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
  · have hi_lt : i.1 + 1 < n := by have := (peoParent G σ i).2; omega
    have hspec := peoParent_spec hconn hpeo hi_lt
    refine ⟨σ (peoParent G σ i), Finset.mem_inter.mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
    rw [mem_peoBag_iff]
    exact Or.inr ⟨by simpa using hspec.1, hspec.2.1⟩
  · have hj_lt : j.1 + 1 < n := by have := (peoParent G σ j).2; omega
    have hspec := peoParent_spec hconn hpeo hj_lt
    refine ⟨σ (peoParent G σ j), Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩⟩
    rw [mem_peoBag_iff]
    exact Or.inr ⟨by simpa using hspec.1, hspec.2.1⟩

end PEOCliqueTree

/-! ### Computable conversion from a rooted clique tree to `NiceCliqueTree` -/

section NiceConversion

variable {V : Type*} [DecidableEq V]

/-- Computable canonical listing of a `Finset V` along an enumeration `σ : Fin n ≃ V`. -/
@[expose, nolint defsWithUnderscore]
def finsetToList {n : ℕ} (σ : Fin n ≃ V) (s : Finset V) : List V :=
  ((List.finRange n).map σ).filter (· ∈ s)

theorem finsetToList_nodup {n : ℕ} (σ : Fin n ≃ V) (s : Finset V) :
    (finsetToList σ s).Nodup :=
  ((List.nodup_finRange n).map σ.injective).filter _

theorem mem_finsetToList {n : ℕ} (σ : Fin n ≃ V) (s : Finset V) {x : V} :
    x ∈ finsetToList σ s ↔ x ∈ s := by
  simp only [finsetToList, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨σ.symm x, σ.apply_symm_apply x⟩, hx⟩⟩

theorem toFinset_finsetToList {n : ℕ} (σ : Fin n ≃ V) (s : Finset V) :
    (finsetToList σ s).toFinset = s := by
  ext x; simp [mem_finsetToList]

theorem length_finsetToList {n : ℕ} (σ : Fin n ≃ V) (s : Finset V) :
    (finsetToList σ s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (finsetToList_nodup σ s), toFinset_finsetToList]

/-- Wrap `t` in a sequence of `forget` nodes for vertices in `vs`. -/
@[expose, nolint defsWithUnderscore]
def forgetList (vs : List V) (t : NiceCliqueTree V) : NiceCliqueTree V :=
  vs.foldl (fun acc v ↦ .forget v acc) t

/-- Wrap `t` in a sequence of `introduce` nodes for vertices in `vs`. -/
@[expose, nolint defsWithUnderscore]
def introduceList (vs : List V) (t : NiceCliqueTree V) : NiceCliqueTree V :=
  vs.foldl (fun acc v ↦ .introduce v acc) t

/-- Combine a nonempty list of `NiceCliqueTree`s via binary `join` nodes. -/
@[expose, nolint defsWithUnderscore]
def joinList (t₀ : NiceCliqueTree V) (ts : List (NiceCliqueTree V)) : NiceCliqueTree V :=
  ts.foldl .join t₀

omit [DecidableEq V] in
private lemma forgetList_cons (v : V) (vs : List V) (t : NiceCliqueTree V) :
    forgetList (v :: vs) t = forgetList vs (.forget v t) := rfl

omit [DecidableEq V] in
private lemma introduceList_cons (v : V) (vs : List V) (t : NiceCliqueTree V) :
    introduceList (v :: vs) t = introduceList vs (.introduce v t) := rfl

omit [DecidableEq V] in
private lemma joinList_cons (t₀ t : NiceCliqueTree V) (ts : List (NiceCliqueTree V)) :
    joinList t₀ (t :: ts) = joinList (.join t₀ t) ts := rfl

theorem bag_forgetList (vs : List V) (t : NiceCliqueTree V) :
    (forgetList vs t).bag = t.bag \ vs.toFinset := by
  induction vs generalizing t with
  | nil => simp [forgetList]
  | cons v vs ih =>
    rw [forgetList_cons, ih, NiceCliqueTree.bag_forget, List.toFinset_cons]
    ext x; simp [and_assoc, and_left_comm]

theorem subtreeVerts_forgetList (vs : List V) (t : NiceCliqueTree V) :
    (forgetList vs t).subtreeVerts = t.subtreeVerts := by
  induction vs generalizing t with
  | nil => rfl
  | cons v vs ih =>
    rw [forgetList_cons, ih, NiceCliqueTree.subtreeVerts_forget]

omit [DecidableEq V] in
theorem size_forgetList (vs : List V) (t : NiceCliqueTree V) :
    (forgetList vs t).size = t.size + vs.length := by
  induction vs generalizing t with
  | nil => simp [forgetList]
  | cons v vs ih =>
    rw [forgetList_cons, ih, NiceCliqueTree.size_forget, List.length_cons]; omega

theorem localValid_forgetList {G : SimpleGraph V} {vs : List V} {t : NiceCliqueTree V}
    (hnodup : vs.Nodup) (hsub : vs.toFinset ⊆ t.bag)
    (hne : (t.bag \ vs.toFinset).Nonempty) (ht : t.LocalValid G) :
    (forgetList vs t).LocalValid G := by
  induction vs generalizing t with
  | nil => exact ht
  | cons v vs ih =>
    obtain ⟨hv_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hv_bag : v ∈ t.bag := hsub (by simp)
    obtain ⟨w, hw⟩ := hne
    have hw_bag : w ∈ t.bag := (Finset.mem_sdiff.mp hw).1
    have hw_ne : w ≠ v := fun heq ↦ (Finset.mem_sdiff.mp hw).2 (by simp [heq])
    have hcard2 : 2 ≤ t.bag.card := Finset.one_lt_card.mpr ⟨w, hw_bag, v, hv_bag, hw_ne⟩
    have ht1 : (NiceCliqueTree.forget v t).LocalValid G := ⟨hv_bag, hcard2, ht⟩
    have hsub' : vs.toFinset ⊆ (NiceCliqueTree.forget v t).bag := by
      intro x hx
      rw [NiceCliqueTree.bag_forget, Finset.mem_erase]
      exact ⟨fun hxv ↦ hv_not (hxv ▸ List.mem_toFinset.mp hx),
        hsub (by simp [List.mem_toFinset.mp hx])⟩
    have hne' : ((NiceCliqueTree.forget v t).bag \ vs.toFinset).Nonempty := by
      refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, hw_bag⟩, ?_⟩⟩
      intro hmem
      exact (Finset.mem_sdiff.mp hw).2 (by simp [List.mem_toFinset.mp hmem])
    simpa [forgetList] using ih hnodup' hsub' hne' ht1

theorem coversPair_forgetList {vs : List V} {t : NiceCliqueTree V} {u w : V}
    (h : t.CoversPair u w) : (forgetList vs t).CoversPair u w := by
  induction vs generalizing t with
  | nil => exact h
  | cons v vs ih => exact ih (Or.inr h)

theorem bag_introduceList (vs : List V) (t : NiceCliqueTree V) :
    (introduceList vs t).bag = t.bag ∪ vs.toFinset := by
  induction vs generalizing t with
  | nil => simp [introduceList]
  | cons v vs ih =>
    rw [introduceList_cons, ih, NiceCliqueTree.bag_introduce, List.toFinset_cons]
    ext x; simp

theorem subtreeVerts_introduceList (vs : List V) (t : NiceCliqueTree V) :
    (introduceList vs t).subtreeVerts = t.subtreeVerts ∪ vs.toFinset := by
  induction vs generalizing t with
  | nil => simp [introduceList]
  | cons v vs ih =>
    rw [introduceList_cons, ih, NiceCliqueTree.subtreeVerts_introduce, List.toFinset_cons]
    ext x; simp

omit [DecidableEq V] in
theorem size_introduceList (vs : List V) (t : NiceCliqueTree V) :
    (introduceList vs t).size = t.size + vs.length := by
  induction vs generalizing t with
  | nil => simp [introduceList]
  | cons v vs ih =>
    rw [introduceList_cons, ih, NiceCliqueTree.size_introduce, List.length_cons]; omega

theorem localValid_introduceList {G : SimpleGraph V} {vs : List V} {t : NiceCliqueTree V}
    (hnodup : vs.Nodup) (hdisj : Disjoint vs.toFinset t.subtreeVerts)
    (hcl : G.IsClique ((t.bag ∪ vs.toFinset : Finset V) : Set V)) (ht : t.LocalValid G) :
    (introduceList vs t).LocalValid G := by
  induction vs generalizing t with
  | nil => exact ht
  | cons v vs ih =>
    obtain ⟨hv_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hv_sub : v ∉ t.subtreeVerts := Finset.disjoint_left.mp hdisj (by simp)
    have hv_adj : ∀ u ∈ t.bag, G.Adj v u := fun u hu ↦
      hcl (by simp) (by simp [hu]) (fun hvu ↦ hv_sub (hvu ▸ t.bag_subset_subtreeVerts hu))
    have ht1 : (NiceCliqueTree.introduce v t).LocalValid G := ⟨hv_sub, hv_adj, ht⟩
    have hdisj' : Disjoint vs.toFinset (NiceCliqueTree.introduce v t).subtreeVerts := by
      rw [Finset.disjoint_left]
      intro x hx hmem
      rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem'
      · exact hv_not (List.mem_toFinset.mp hx)
      · exact Finset.disjoint_left.mp hdisj (by simp [List.mem_toFinset.mp hx]) hmem'
    have hcl' :
        G.IsClique (((NiceCliqueTree.introduce v t).bag ∪ vs.toFinset : Finset V) : Set V) := by
      convert hcl using 1
      ext x; simp
    simpa [introduceList] using ih hnodup' hdisj' hcl' ht1

theorem coversPair_introduceList {vs : List V} {t : NiceCliqueTree V} {u w : V}
    (h : t.CoversPair u w) : (introduceList vs t).CoversPair u w := by
  induction vs generalizing t with
  | nil => exact h
  | cons v vs ih => exact ih (Or.inr h)

theorem coversPair_of_mem_bag {t : NiceCliqueTree V} {u w : V}
    (hu : u ∈ t.bag) (hw : w ∈ t.bag) : t.CoversPair u w := by
  cases t with
  | leaf _ => exact ⟨hu, hw⟩
  | introduce _ _ => exact Or.inl ⟨hu, hw⟩
  | forget _ _ => exact Or.inl ⟨hu, hw⟩
  | join _ _ => exact Or.inl ⟨hu, hw⟩

theorem bag_joinList (t₀ : NiceCliqueTree V) (ts : List (NiceCliqueTree V)) :
    (joinList t₀ ts).bag = t₀.bag := by
  induction ts generalizing t₀ with
  | nil => rfl
  | cons t ts ih => simpa [joinList] using ih (.join t₀ t)

theorem mem_subtreeVerts_joinList {t₀ : NiceCliqueTree V} {ts : List (NiceCliqueTree V)} {x : V} :
    x ∈ (joinList t₀ ts).subtreeVerts ↔ x ∈ t₀.subtreeVerts ∨ ∃ t ∈ ts, x ∈ t.subtreeVerts := by
  induction ts generalizing t₀ with
  | nil => simp [joinList]
  | cons t ts ih =>
    rw [joinList_cons, ih, NiceCliqueTree.subtreeVerts_join, Finset.mem_union]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨s, hs, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, Or.inl rfl, h⟩
      · exact Or.inr ⟨s, Or.inr hs, hx⟩
    · rintro (h | ⟨s, rfl | hs, hx⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨s, hs, hx⟩

omit [DecidableEq V] in
theorem size_joinList (t₀ : NiceCliqueTree V) (ts : List (NiceCliqueTree V)) :
    (joinList t₀ ts).size = t₀.size + (ts.map NiceCliqueTree.size).sum + ts.length := by
  induction ts generalizing t₀ with
  | nil => simp [joinList]
  | cons t ts ih =>
    rw [joinList_cons, ih, NiceCliqueTree.size_join, List.map_cons, List.sum_cons,
      List.length_cons]; omega

theorem coversPair_joinList {t₀ : NiceCliqueTree V} {ts : List (NiceCliqueTree V)} {u w : V}
    (h : t₀.CoversPair u w ∨ ∃ t ∈ ts, t.CoversPair u w) :
    (joinList t₀ ts).CoversPair u w := by
  induction ts generalizing t₀ with
  | nil =>
    rcases h with h0 | ⟨_, hmem, _⟩
    · exact h0
    · cases hmem
  | cons t ts ih =>
    refine ih ?_
    rcases h with h0 | ⟨s, hs, hcov⟩
    · exact Or.inl (Or.inr (Or.inl h0))
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact Or.inl (Or.inr (Or.inr hcov))
      · exact Or.inr ⟨s, hs', hcov⟩

theorem localValid_joinList {G : SimpleGraph V} {B : Finset V} {t₀ : NiceCliqueTree V}
    {ts : List (NiceCliqueTree V)}
    (hbag0 : t₀.bag = B) (hval0 : t₀.LocalValid G)
    (hbag : ∀ t ∈ ts, t.bag = B) (hval : ∀ t ∈ ts, t.LocalValid G)
    (hdisj0 : ∀ t ∈ ts, Disjoint (t₀.subtreeVerts \ B) t.subtreeVerts)
    (hpair : ts.Pairwise fun a b ↦ Disjoint (a.subtreeVerts \ B) b.subtreeVerts) :
    (joinList t₀ ts).LocalValid G := by
  induction ts generalizing t₀ with
  | nil => exact hval0
  | cons t ts ih =>
    obtain ⟨hpair_t, hpair'⟩ := List.pairwise_cons.mp hpair
    have hbag_t : t.bag = B := hbag t (List.mem_cons_self ..)
    have hval_t : t.LocalValid G := hval t (List.mem_cons_self ..)
    have hdisj_t : Disjoint (t₀.subtreeVerts \ t₀.bag) t.subtreeVerts := by
      rw [hbag0]; exact hdisj0 t (List.mem_cons_self ..)
    have hjoin_val : (NiceCliqueTree.join t₀ t).LocalValid G :=
      ⟨hbag0.trans hbag_t.symm, hdisj_t, hval0, hval_t⟩
    refine ih hbag0 hjoin_val (fun s hs ↦ hbag s (List.mem_cons_of_mem _ hs))
      (fun s hs ↦ hval s (List.mem_cons_of_mem _ hs)) (fun s hs ↦ ?_) hpair'
    rw [Finset.disjoint_left]
    intro x hx hxs
    obtain ⟨hx_sub, hx_nb⟩ := Finset.mem_sdiff.mp hx
    rw [NiceCliqueTree.subtreeVerts_join, Finset.mem_union] at hx_sub
    rcases hx_sub with hxl | hxr
    · exact Finset.disjoint_left.mp (hdisj0 s (List.mem_cons_of_mem _ hs))
        (Finset.mem_sdiff.mpr ⟨hxl, hx_nb⟩) hxs
    · exact Finset.disjoint_left.mp (hpair_t s hs) (Finset.mem_sdiff.mpr ⟨hxr, hx_nb⟩) hxs

/-- Transition a `NiceCliqueTree` whose root bag is `src` to one whose root bag is `dst`,
forgetting `src \ dst` and introducing `dst \ src`. -/
@[expose, nolint defsWithUnderscore]
def transitionBag {n : ℕ} (σ : Fin n ≃ V) (src dst : Finset V) (t : NiceCliqueTree V) :
    NiceCliqueTree V :=
  introduceList (finsetToList σ (dst \ src)) (forgetList (finsetToList σ (src \ dst)) t)

/-- Computable recursive conversion of a rooted tree `(adj, bag)` on `Fin n` into a
`NiceCliqueTree V`. -/
@[expose, nolint defsWithUnderscore]
def buildNiceSubtree {n : ℕ} (σ : Fin n ≃ V) (adj : Fin n → List (Fin n))
    (bag : Fin n → Finset V) : ℕ → Fin n → Option (Fin n) → NiceCliqueTree V
  | 0, u, _ => .leaf (σ u)
  | fuel + 1, u, parent =>
    let cs := (adj u).filter fun w ↦ some w ≠ parent
    match cs with
    | [] =>
      match finsetToList σ (bag u) with
      | [] => .leaf (σ u)
      | x :: rest => introduceList rest (.leaf x)
    | c :: rest =>
      let mkChild (w : Fin n) : NiceCliqueTree V :=
        transitionBag σ (bag w) (bag u) (buildNiceSubtree σ adj bag fuel w (some u))
      joinList (mkChild c) (rest.map mkChild)

/-- Adjacency list of `peoTree G σ`. -/
@[expose, nolint defsWithUnderscore]
def peoAdj {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun w ↦ (peoTree G σ).Adj u w

omit [DecidableEq V] in
theorem mem_peoAdj_iff {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (u w : Fin n) : w ∈ peoAdj G σ u ↔ (peoTree G σ).Adj u w := by
  simp [peoAdj]

/-- Computable nice clique tree of `G` rooted at `{r}` built from a PEO `σ : Fin n ≃ V`. -/
@[expose, nolint defsWithUnderscore]
def niceCliqueTreeOfPEO [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) (r : V) : NiceCliqueTree V :=
  let root₀ := σ.symm r
  let t₀ := buildNiceSubtree σ (peoAdj G σ) (peoBag G σ) n root₀ none
  forgetList (finsetToList σ ((peoBag G σ root₀).erase r)) t₀

theorem niceCliqueTreeOfPEO_eq [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) (r : V) :
    niceCliqueTreeOfPEO G σ r =
      forgetList (finsetToList σ ((peoBag G σ (σ.symm r)).erase r))
        (buildNiceSubtree σ (peoAdj G σ) (peoBag G σ) n (σ.symm r) none) := rfl

/-! ### Correctness and `≤ 3 * ω * n` size bound for `buildNiceSubtree` -/

private lemma sector_mem_uniquePath_of_child {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {root u c j : I} (hc : hT.IsChild root u c) (hj : hT.IsAncestor root c j) :
    c ∈ (hT.uniquePath u j).support := by
  have h2 : (hT.uniquePath root c).append (hT.uniquePath c j) = hT.uniquePath root j :=
    hT.uniquePath_append_of_mem_support hj
  have hpath_uj : (Walk.cons hc.adj (hT.uniquePath c j)).IsPath := by
    have hnot : u ∉ (hT.uniquePath c j).support := by
      intro hu
      have hnod := (hT.uniquePath_isPath root j).support_nodup
      rw [← h2, Walk.support_append] at hnod
      have hu_tail : u ∈ (hT.uniquePath c j).support.tail := by
        cases hp' : hT.uniquePath c j with
        | nil =>
          rw [hp', Walk.support_nil, List.mem_singleton] at hu
          exact (hc.ne hu).elim
        | cons _ q' =>
          rw [hp', Walk.support_cons, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact (hc.ne rfl).elim
          · simpa using hu'
      exact (List.nodup_append.mp hnod).2.2 u hc.isAncestor u hu_tail rfl
    exact Walk.IsPath.cons (hT.uniquePath_isPath c j) hnot
  have heq : hT.uniquePath u j = Walk.cons hc.adj (hT.uniquePath c j) :=
    (hT.uniquePath_eq_of_isPath hpath_uj).symm
  rw [heq, Walk.support_cons, List.mem_cons]
  exact Or.inr (Walk.start_mem_support _)

private lemma mem_uniquePath_of_distinct_children {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {root u c₁ c₂ j₁ j₂ : I} (h1 : hT.IsChild root u c₁) (h2 : hT.IsChild root u c₂)
    (hne : c₁ ≠ c₂) (hj₁ : hT.IsAncestor root c₁ j₁) (hj₂ : hT.IsAncestor root c₂ j₂) :
    u ∈ (hT.uniquePath j₁ j₂).support := by
  classical
  have hdisj := hT.disjoint_sector_of_isChild_ne h1 h2 hne
  have h1_path : hT.uniquePath u j₁ = Walk.cons h1.adj (hT.uniquePath c₁ j₁) := by
    have hnot : u ∉ (hT.uniquePath c₁ j₁).support := by
      intro hu
      have hlen : (hT.uniquePath root c₁).append (hT.uniquePath c₁ j₁) = hT.uniquePath root j₁ :=
        hT.uniquePath_append_of_mem_support hj₁
      have hnod := (hT.uniquePath_isPath root j₁).support_nodup
      rw [← hlen, Walk.support_append] at hnod
      have hu_tail : u ∈ (hT.uniquePath c₁ j₁).support.tail := by
        cases hp' : hT.uniquePath c₁ j₁ with
        | nil =>
          rw [hp', Walk.support_nil, List.mem_singleton] at hu
          exact (h1.ne hu).elim
        | cons _ q' =>
          rw [hp', Walk.support_cons, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact (h1.ne rfl).elim
          · simpa using hu'
      exact (List.nodup_append.mp hnod).2.2 u h1.isAncestor u hu_tail rfl
    exact (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons (hT.uniquePath_isPath c₁ j₁) hnot)).symm
  have h2_path : hT.uniquePath u j₂ = Walk.cons h2.adj (hT.uniquePath c₂ j₂) := by
    have hnot : u ∉ (hT.uniquePath c₂ j₂).support := by
      intro hu
      have hlen : (hT.uniquePath root c₂).append (hT.uniquePath c₂ j₂) = hT.uniquePath root j₂ :=
        hT.uniquePath_append_of_mem_support hj₂
      have hnod := (hT.uniquePath_isPath root j₂).support_nodup
      rw [← hlen, Walk.support_append] at hnod
      have hu_tail : u ∈ (hT.uniquePath c₂ j₂).support.tail := by
        cases hp' : hT.uniquePath c₂ j₂ with
        | nil =>
          rw [hp', Walk.support_nil, List.mem_singleton] at hu
          exact (h2.ne hu).elim
        | cons _ q' =>
          rw [hp', Walk.support_cons, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact (h2.ne rfl).elim
          · simpa using hu'
      exact (List.nodup_append.mp hnod).2.2 u h2.isAncestor u hu_tail rfl
    exact (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons (hT.uniquePath_isPath c₂ j₂) hnot)).symm
  have hmem_sector : ∀ {c j x : I}, hT.IsAncestor root c j → x ∈ (hT.uniquePath c j).support →
      x ∈ hT.sector root c := by
    intro c j x hcj hx
    by_cases hxc : x = c
    · rw [hxc]; exact hT.self_mem_sector root c
    · rw [IsTree.mem_sector_iff, IsTree.isAncestor_def]
      have h3 : (hT.uniquePath root c).append (hT.uniquePath c j) = hT.uniquePath root j :=
        hT.uniquePath_append_of_mem_support hcj
      have h4 : (hT.uniquePath root c).append ((hT.uniquePath c j).takeUntil x hx) =
          hT.uniquePath root x := by
        refine hT.uniquePath_eq_of_isPath ?_
        rw [Walk.isPath_def, Walk.support_append]
        have hnod_j := (hT.uniquePath_isPath root j).support_nodup
        rw [← h3, Walk.support_append] at hnod_j
        have htake_path := (hT.uniquePath_isPath c j).takeUntil hx
        refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath root c).support_nodup,
          htake_path.support_nodup.tail, fun z hz1 y hy2 hzy ↦ ?_⟩
        subst hzy
        have hz_ne_c : z ≠ c := by
          intro hzc
          subst hzc
          have hnod_t := htake_path.support_nodup
          cases hp' : (hT.uniquePath z j).takeUntil x hx with
          | nil => rw [hp', Walk.support_nil, List.tail_cons] at hy2; cases hy2
          | cons _ q' =>
            rw [hp', Walk.support_cons, List.nodup_cons] at hnod_t
            rw [hp', Walk.support_cons, List.tail_cons] at hy2
            exact hnod_t.1 hy2
        have hz_in_cj : z ∈ (hT.uniquePath c j).support :=
          Walk.support_takeUntil_subset_support _ hx (List.mem_of_mem_tail hy2)
        have hz_tail : z ∈ (hT.uniquePath c j).support.tail := by
          cases hp' : hT.uniquePath c j with
          | nil =>
            rw [hp', Walk.support_nil, List.mem_singleton] at hz_in_cj
            exact (hz_ne_c hz_in_cj).elim
          | cons _ q' =>
            rw [hp', Walk.support_cons, List.mem_cons] at hz_in_cj
            rcases hz_in_cj with rfl | hz'
            · exact (hz_ne_c rfl).elim
            · simpa using hz'
        exact (List.nodup_append.mp hnod_j).2.2 z hz1 z hz_tail rfl
      rw [← h4, Walk.mem_support_append_iff]
      exact Or.inl (Walk.end_mem_support _)
  have hcomb : ((hT.uniquePath u j₁).reverse.append (hT.uniquePath u j₂)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_reverse]
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (hT.uniquePath_isPath u j₁).support_nodup,
      (hT.uniquePath_isPath u j₂).support_nodup.tail, fun x hx1 y hy2 hxy ↦ ?_⟩
    subst hxy
    rw [h2_path, Walk.support_cons, List.tail_cons] at hy2
    rw [List.mem_reverse, h1_path, Walk.support_cons, List.mem_cons] at hx1
    have hx_s2 : x ∈ hT.sector root c₂ := hmem_sector hj₂ hy2
    rcases hx1 with rfl | hx1'
    · exact hT.notMem_sector_of_isChild h2 hx_s2
    · exact Set.disjoint_left.mp hdisj (hmem_sector hj₁ hx1') hx_s2
  have heq : hT.uniquePath j₁ j₂ = (hT.uniquePath u j₁).reverse.append (hT.uniquePath u j₂) :=
    (hT.uniquePath_eq_of_isPath hcomb).symm
  rw [heq, Walk.mem_support_append_iff]
  exact Or.inr (Walk.start_mem_support _)

private lemma buildNiceSubtree_spec {n : ℕ} {G : SimpleGraph V} (σ : Fin n ≃ V)
    {T₀ : SimpleGraph (Fin n)} (hT₀ : T₀.IsTree) {bag : Fin n → Finset V}
    (hTD : G.IsTreeDecomposition T₀ (fun i ↦ (bag i : Set V)))
    (hnonempty : ∀ i, (bag i).Nonempty)
    (hclique : ∀ i, G.IsClique (bag i : Set V))
    (hinter : ∀ i j, T₀.Adj i j → (bag i ∩ bag j).Nonempty)
    {ω : ℕ} (hω_pos : 1 ≤ ω) (hω : ∀ i, (bag i).card ≤ ω)
    {adj : Fin n → List (Fin n)}
    (hadj_nodup : ∀ u, (adj u).Nodup)
    (hadj_mem : ∀ u w, w ∈ adj u ↔ T₀.Adj u w)
    (root₀ : Fin n) [DecidableRel (hT₀.IsAncestor root₀)] :
    ∀ (fuel : ℕ) (u : Fin n) (parent : Option (Fin n)),
      (∀ w : Fin n, parent = some w ↔ hT₀.IsChild root₀ w u) →
      (Finset.univ.filter fun j : Fin n ↦ hT₀.IsAncestor root₀ u j).card ≤ fuel →
      let t := buildNiceSubtree σ adj bag fuel u parent
      t.bag = bag u ∧
      t.subtreeVerts =
        (Finset.univ.filter fun j : Fin n ↦ hT₀.IsAncestor root₀ u j).biUnion bag ∧
      t.LocalValid G ∧
      (∀ v w, (∃ j, hT₀.IsAncestor root₀ u j ∧ v ∈ bag j ∧ w ∈ bag j) → t.CoversPair v w) ∧
      t.size + 2 * ω ≤
        3 * ω * (Finset.univ.filter fun j : Fin n ↦ hT₀.IsAncestor root₀ u j).card := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro u _ _ hle
    have hu : u ∈ Finset.univ.filter (fun j : Fin n ↦ hT₀.IsAncestor root₀ u j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀.isAncestor_refl root₀ u⟩
    have hpos : 0 < (Finset.univ.filter (fun j : Fin n ↦ hT₀.IsAncestor root₀ u j)).card :=
      Finset.card_pos.mpr ⟨u, hu⟩
    omega
  | succ fuel ih =>
    intro u parent hpar hle
    let sec (z : Fin n) : Finset (Fin n) := Finset.univ.filter fun j ↦ hT₀.IsAncestor root₀ z j
    let cs := (adj u).filter fun w ↦ some w ≠ parent
    have hcs_nodup : cs.Nodup := (hadj_nodup u).filter _
    have hcs_mem : ∀ w : Fin n, w ∈ cs ↔ hT₀.IsChild root₀ u w := by
      intro w
      simp only [cs, List.mem_filter, decide_eq_true_eq, hadj_mem]
      constructor
      · rintro ⟨hadj, hne⟩
        rcases hT₀.adj_iff_isChild_or_isChild.mp hadj with hc | hp
        · exact hc
        · exact (hne ((hpar w).mpr hp).symm).elim
      · intro hc
        refine ⟨hc.adj, fun heq ↦ ?_⟩
        have hpu := (hpar w).mp heq.symm
        exact hc.ne (hT₀.isAncestor_antisymm hc.isAncestor hpu.isAncestor)
    have hsec_eq : sec u = insert u (cs.toFinset.biUnion sec) := by
      ext j
      simp only [sec, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_biUnion, List.mem_toFinset, hcs_mem]
      constructor
      · intro huj
        by_cases hju : j = u
        · exact Or.inl hju
        · right
          -- Walk down from `j` to `u` along `uniquePath u j`; its second vertex is a child of `u`.
          let p := hT₀.uniquePath u j
          have hp_nnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hju)
          let c := p.snd
          have hadj_uc : T₀.Adj u c := p.adj_snd hp_nnil
          have hc_child : hT₀.IsChild root₀ u c := by
            rcases hT₀.adj_iff_isChild_or_isChild.mp hadj_uc with hch | hpa
            · exact hch
            · exfalso
              have h1 : (hT₀.uniquePath root₀ u).append (hT₀.uniquePath u j) =
                  hT₀.uniquePath root₀ j := hT₀.uniquePath_append_of_mem_support huj
              have hnod := (hT₀.uniquePath_isPath root₀ j).support_nodup
              rw [← h1, Walk.support_append] at hnod
              have hc_mem_ru : c ∈ (hT₀.uniquePath root₀ u).support := hpa.isAncestor
              have hc_mem_tail : c ∈ (hT₀.uniquePath u j).support.tail := by
                cases hp' : hT₀.uniquePath u j with
                | nil => exact (hp_nnil (by simp [p])).elim
                | @cons _ v' _ h' q =>
                  have hc_eq : c = v' := by simp [c, p, hp']
                  rw [hc_eq, Walk.support_cons, List.tail_cons]
                  exact Walk.start_mem_support q
              exact (List.nodup_append.mp hnod).2.2 c hc_mem_ru c hc_mem_tail rfl
          refine ⟨c, hc_child, ?_⟩
          have h1 : (hT₀.uniquePath root₀ u).append (hT₀.uniquePath u j) =
              hT₀.uniquePath root₀ j := hT₀.uniquePath_append_of_mem_support huj
          rw [IsTree.isAncestor_def, ← h1, Walk.mem_support_append_iff]
          exact Or.inr (p.getVert_mem_support 1)
      · rintro (hju | ⟨c, hc, hcj⟩)
        · subst hju; exact hT₀.isAncestor_refl root₀ j
        · exact hT₀.isAncestor_trans hc.isAncestor hcj
    have hu_not_biUnion : u ∉ cs.toFinset.biUnion sec := by
      simp only [Finset.mem_biUnion, List.mem_toFinset, hcs_mem, sec, Finset.mem_filter,
        Finset.mem_univ, true_and, not_exists, not_and]
      intro c hc hcu
      exact hT₀.notMem_sector_of_isChild hc hcu
    have hsec_disj : (cs.toFinset : Set (Fin n)).PairwiseDisjoint sec := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Finset.mem_coe, List.mem_toFinset, hcs_mem] at hc₁ hc₂
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [sec, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact Set.disjoint_left.mp (hT₀.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hj₁ hj₂
    have hsec_card : (sec u).card = 1 + ∑ c ∈ cs.toFinset, (sec c).card := by
      rw [hsec_eq, Finset.card_insert_of_notMem hu_not_biUnion, Finset.card_biUnion hsec_disj]
      omega
    have hchild_spec : ∀ c ∈ cs,
        let tc := buildNiceSubtree σ adj bag fuel c (some u)
        tc.bag = bag c ∧
        tc.subtreeVerts = (sec c).biUnion bag ∧
        tc.LocalValid G ∧
        (∀ v w, (∃ j, hT₀.IsAncestor root₀ c j ∧ v ∈ bag j ∧ w ∈ bag j) → tc.CoversPair v w) ∧
        tc.size + 2 * ω ≤ 3 * ω * (sec c).card := by
      intro c hc_mem
      have hc_child : hT₀.IsChild root₀ u c := (hcs_mem c).mp hc_mem
      have hpar_c : ∀ w : Fin n, some u = some w ↔ hT₀.IsChild root₀ w c := by
        intro w
        rw [Option.some.injEq]
        exact ⟨fun h ↦ h ▸ hc_child, fun hw ↦ hc_child.unique_parent hw⟩
      have hle_c : (sec c).card ≤ fuel := by
        have hsum_le : (sec c).card ≤ ∑ w ∈ cs.toFinset, (sec w).card :=
          Finset.single_le_sum (f := fun w ↦ (sec w).card)
            (fun _ _ ↦ Nat.zero_le _) (List.mem_toFinset.mpr hc_mem)
        have hsec_le : (sec u).card ≤ fuel + 1 := hle
        omega
      exact ih c (some u) hpar_c hle_c
    -- Now case split on `cs`.
    have hcs_def : (adj u).filter (fun w ↦ some w ≠ parent) = cs := rfl
    simp only [buildNiceSubtree, hcs_def]
    cases hcs_eq : cs with
    | nil =>
      simp only
      have hsec_sing : sec u = {u} := by
        rw [hsec_eq, hcs_eq]; simp
      have hlist_ne : finsetToList σ (bag u) ≠ [] := by
        intro hemp
        obtain ⟨x, hx⟩ := hnonempty u
        have hmem := (mem_finsetToList σ (bag u)).mpr hx
        rw [hemp] at hmem; cases hmem
      cases hxs : finsetToList σ (bag u) with
      | nil => exact (hlist_ne hxs).elim
      | cons x rest =>
        have hnodup_xs : (x :: rest).Nodup := hxs ▸ finsetToList_nodup σ (bag u)
        obtain ⟨hx_not, hnodup_rest⟩ := List.nodup_cons.mp hnodup_xs
        have hfin_eq : insert x rest.toFinset = bag u := by
          rw [← List.toFinset_cons, ← hxs, toFinset_finsetToList]
        have hbag_eq : (introduceList rest (.leaf x)).bag = bag u := by
          rw [bag_introduceList, NiceCliqueTree.bag_leaf]
          ext y; rw [← hfin_eq]; simp
        have hsub_eq : (introduceList rest (.leaf x)).subtreeVerts = (sec u).biUnion bag := by
          rw [subtreeVerts_introduceList, NiceCliqueTree.subtreeVerts_leaf, hsec_sing,
            Finset.singleton_biUnion]
          ext y; rw [← hfin_eq]; simp
        have hdisj : Disjoint rest.toFinset (NiceCliqueTree.leaf x).subtreeVerts := by
          rw [NiceCliqueTree.subtreeVerts_leaf, Finset.disjoint_singleton_right]
          exact fun h ↦ hx_not (List.mem_toFinset.mp h)
        have hcl :
            G.IsClique (((NiceCliqueTree.leaf x).bag ∪ rest.toFinset : Finset V) : Set V) := by
          have : (NiceCliqueTree.leaf x).bag ∪ rest.toFinset = bag u := by
            rw [NiceCliqueTree.bag_leaf]; ext y; rw [← hfin_eq]; simp
          rw [this]; exact hclique u
        have hval : (introduceList rest (.leaf x)).LocalValid G :=
          localValid_introduceList hnodup_rest hdisj hcl trivial
        have hcov : ∀ v w, (∃ j, hT₀.IsAncestor root₀ u j ∧ v ∈ bag j ∧ w ∈ bag j) →
            (introduceList rest (.leaf x)).CoversPair v w := by
          rintro v w ⟨j, hj, hv, hw⟩
          have hju : j = u := by
            have : j ∈ sec u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            rw [hsec_sing, Finset.mem_singleton] at this; exact this
          subst hju
          exact coversPair_of_mem_bag (hbag_eq ▸ hv) (hbag_eq ▸ hw)
        have hsz : (introduceList rest (.leaf x)).size + 2 * ω ≤ 3 * ω * (sec u).card := by
          rw [size_introduceList, NiceCliqueTree.size_leaf, hsec_sing, Finset.card_singleton,
            mul_one]
          have hlen : rest.length + 1 = (bag u).card := by
            have := length_finsetToList σ (bag u)
            rw [hxs, List.length_cons] at this; exact this
          have hcard := hω u
          omega
        exact ⟨hbag_eq, hsub_eq, hval, hcov, hsz⟩
    | cons c₀ rest =>
      let mkChild (w : Fin n) : NiceCliqueTree V :=
        transitionBag σ (bag w) (bag u) (buildNiceSubtree σ adj bag fuel w (some u))
      have hmk : ∀ w ∈ c₀ :: rest,
          (mkChild w).bag = bag u ∧
          (mkChild w).subtreeVerts = (sec w).biUnion bag ∪ bag u ∧
          (mkChild w).LocalValid G ∧
          (∀ v₁ v₂, (∃ j, hT₀.IsAncestor root₀ w j ∧ v₁ ∈ bag j ∧ v₂ ∈ bag j) →
            (mkChild w).CoversPair v₁ v₂) ∧
          (mkChild w).size + 2 ≤ 3 * ω * (sec w).card := by
        intro w hw
        have hw_cs : w ∈ cs := hcs_eq ▸ hw
        have hw_child : hT₀.IsChild root₀ u w := (hcs_mem w).mp hw_cs
        obtain ⟨hbag_w, hsub_w, hval_w, hcov_w, hsz_w⟩ := hchild_spec w hw_cs
        let tw := buildNiceSubtree σ adj bag fuel w (some u)
        let tf := forgetList (finsetToList σ (bag w \ bag u)) tw
        have hbag_tf : tf.bag = bag w ∩ bag u := by
          rw [bag_forgetList, toFinset_finsetToList, hbag_w]
          ext x; simp
        have hsub_tf : tf.subtreeVerts = (sec w).biUnion bag := by
          rw [subtreeVerts_forgetList, hsub_w]
        have hval_tf : tf.LocalValid G := by
          refine localValid_forgetList (finsetToList_nodup σ _) ?_ ?_ hval_w
          · rw [toFinset_finsetToList, hbag_w]; exact Finset.sdiff_subset
          · rw [toFinset_finsetToList, hbag_w]
            have : bag w \ (bag w \ bag u) = bag w ∩ bag u := by ext x; simp
            rw [this]
            exact hinter w u hw_child.adj.symm
        have hdisj_intro : Disjoint (finsetToList σ (bag u \ bag w)).toFinset tf.subtreeVerts := by
          rw [toFinset_finsetToList, hsub_tf, Finset.disjoint_left]
          intro x hx hmem
          obtain ⟨hxu, hxnw⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hmem
          simp only [sec, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hw_on_path := sector_mem_uniquePath_of_child hT₀ hw_child hj
          have hpre := (hT₀.preconnected_induce_iff_forall_isPath_subset).mp
            (hTD.preconnected_fiber x)
          have hx_in_w := hpre hxu hxj (hT₀.uniquePath_isPath u j) hw_on_path
          exact hxnw hx_in_w
        have hbag_mk : (mkChild w).bag = bag u := by
          change (introduceList (finsetToList σ (bag u \ bag w)) tf).bag = bag u
          rw [bag_introduceList, toFinset_finsetToList, hbag_tf]
          ext x; simp; tauto
        have hsub_mk : (mkChild w).subtreeVerts = (sec w).biUnion bag ∪ bag u := by
          change (introduceList (finsetToList σ (bag u \ bag w)) tf).subtreeVerts = _
          rw [subtreeVerts_introduceList, toFinset_finsetToList, hsub_tf]
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨h1, _⟩)
            · exact Or.inl h
            · exact Or.inr h1
          · rintro (h | h)
            · exact Or.inl h
            · by_cases hxw : x ∈ bag w
              · exact Or.inl (Finset.mem_biUnion.mpr
                  ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀.isAncestor_refl root₀ w⟩, hxw⟩)
              · exact Or.inr ⟨h, hxw⟩
        have hval_mk : (mkChild w).LocalValid G := by
          refine localValid_introduceList (finsetToList_nodup σ _) hdisj_intro ?_ hval_tf
          have : tf.bag ∪ (finsetToList σ (bag u \ bag w)).toFinset = bag u := by
            rw [hbag_tf, toFinset_finsetToList]; ext x; simp; tauto
          rw [this]; exact hclique u
        have hcov_mk : ∀ v₁ v₂, (∃ j, hT₀.IsAncestor root₀ w j ∧ v₁ ∈ bag j ∧ v₂ ∈ bag j) →
            (mkChild w).CoversPair v₁ v₂ :=
          fun v₁ v₂ h ↦ coversPair_introduceList (coversPair_forgetList (hcov_w v₁ v₂ h))
        have hsz_mk : (mkChild w).size + 2 ≤ 3 * ω * (sec w).card := by
          change (introduceList (finsetToList σ (bag u \ bag w)) tf).size + 2 ≤ _
          rw [size_introduceList, size_forgetList, length_finsetToList, length_finsetToList]
          have htw_sz : tw.size + 2 * ω ≤ 3 * ω * (sec w).card := hsz_w
          have hinter_pos : 1 ≤ (bag w ∩ bag u).card :=
            Finset.card_pos.mpr (hinter w u hw_child.adj.symm)
          have h1 : (bag w \ bag u).card + (bag w ∩ bag u).card = (bag w).card :=
            Finset.card_sdiff_add_card_inter (bag w) (bag u)
          have h2 : (bag u \ bag w).card + (bag u ∩ bag w).card = (bag u).card :=
            Finset.card_sdiff_add_card_inter (bag u) (bag w)
          have hcomm : (bag u ∩ bag w).card = (bag w ∩ bag u).card := by
            rw [Finset.inter_comm]
          have hw_le := hω w
          have hu_le := hω u
          omega
        exact ⟨hbag_mk, hsub_mk, hval_mk, hcov_mk, hsz_mk⟩
      have hdisj_children : ∀ w₁ w₂, w₁ ∈ c₀ :: rest → w₂ ∈ c₀ :: rest → w₁ ≠ w₂ →
          Disjoint ((mkChild w₁).subtreeVerts \ bag u) (mkChild w₂).subtreeVerts := by
        intro w₁ w₂ hw₁ hw₂ hne
        rw [(hmk w₁ hw₁).2.1, (hmk w₂ hw₂).2.1, Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨hx₁_u, hx_nb⟩ := Finset.mem_sdiff.mp hx₁
        have hx₁_s : x ∈ (sec w₁).biUnion bag := by
          rcases Finset.mem_union.mp hx₁_u with h | h
          · exact h
          · exact (hx_nb h).elim
        have hx₂_s : x ∈ (sec w₂).biUnion bag := by
          rcases Finset.mem_union.mp hx₂ with h | h
          · exact h
          · exact (hx_nb h).elim
        obtain ⟨j₁, hj₁, hxj₁⟩ := Finset.mem_biUnion.mp hx₁_s
        obtain ⟨j₂, hj₂, hxj₂⟩ := Finset.mem_biUnion.mp hx₂_s
        simp only [sec, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hc₁ : hT₀.IsChild root₀ u w₁ := (hcs_mem w₁).mp (hcs_eq ▸ hw₁)
        have hc₂ : hT₀.IsChild root₀ u w₂ := (hcs_mem w₂).mp (hcs_eq ▸ hw₂)
        have hu_on := mem_uniquePath_of_distinct_children hT₀ hc₁ hc₂ hne hj₁ hj₂
        have hpre := (hT₀.preconnected_induce_iff_forall_isPath_subset).mp
          (hTD.preconnected_fiber x)
        exact hx_nb (hpre hxj₁ hxj₂ (hT₀.uniquePath_isPath j₁ j₂) hu_on)
      have hbag_res : (joinList (mkChild c₀) (rest.map mkChild)).bag = bag u := by
        rw [bag_joinList, (hmk c₀ (List.mem_cons_self ..)).1]
      have hsub_res : (joinList (mkChild c₀) (rest.map mkChild)).subtreeVerts =
          (sec u).biUnion bag := by
        ext x
        rw [mem_subtreeVerts_joinList, hsec_eq, Finset.biUnion_insert, Finset.biUnion_biUnion,
          Finset.mem_union, Finset.mem_biUnion]
        simp only [List.mem_map, exists_exists_and_eq_and, hcs_eq, List.mem_toFinset,
          List.mem_cons]
        constructor
        · rintro (h | ⟨w, hw, h⟩)
          · rw [(hmk c₀ (List.mem_cons_self ..)).2.1, Finset.mem_union] at h
            rcases h with h | h
            · exact Or.inr ⟨c₀, Or.inl rfl, h⟩
            · exact Or.inl h
          · rw [(hmk w (List.mem_cons_of_mem _ hw)).2.1, Finset.mem_union] at h
            rcases h with h | h
            · exact Or.inr ⟨w, Or.inr hw, h⟩
            · exact Or.inl h
        · rintro (h | ⟨w, rfl | hw, h⟩)
          · left; rw [(hmk c₀ (List.mem_cons_self ..)).2.1]; exact Finset.mem_union_right _ h
          · left; rw [(hmk w (List.mem_cons_self ..)).2.1]; exact Finset.mem_union_left _ h
          · right; refine ⟨w, hw, ?_⟩
            rw [(hmk w (List.mem_cons_of_mem _ hw)).2.1]; exact Finset.mem_union_left _ h
      have hval_res : (joinList (mkChild c₀) (rest.map mkChild)).LocalValid G := by
        have hnod_cr : (c₀ :: rest).Nodup := hcs_eq ▸ hcs_nodup
        obtain ⟨hc₀_not, hnod_rest⟩ := List.nodup_cons.mp hnod_cr
        refine localValid_joinList (hmk c₀ (List.mem_cons_self ..)).1
          (hmk c₀ (List.mem_cons_self ..)).2.2.1 ?_ ?_ ?_ ?_
        · intro t ht
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          exact (hmk w (List.mem_cons_of_mem _ hw)).1
        · intro t ht
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          exact (hmk w (List.mem_cons_of_mem _ hw)).2.2.1
        · intro t ht
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          exact hdisj_children c₀ w (List.mem_cons_self ..) (List.mem_cons_of_mem _ hw)
            (fun h ↦ hc₀_not (h ▸ hw))
        · rw [List.pairwise_map]
          have hpw_of : ∀ l : List (Fin n), (∀ w ∈ l, w ∈ c₀ :: rest) → l.Pairwise (· ≠ ·) →
              l.Pairwise fun a b ↦
                Disjoint ((mkChild a).subtreeVerts \ bag u) (mkChild b).subtreeVerts := by
            intro l hsub hpw
            induction l with
            | nil => exact List.Pairwise.nil
            | cons a as ih' =>
              obtain ⟨ha_ne, has_pw⟩ := List.pairwise_cons.mp hpw
              refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih' (fun w hw ↦ hsub w
                (List.mem_cons_of_mem _ hw)) has_pw⟩
              exact hdisj_children a b (hsub a (List.mem_cons_self ..))
                (hsub b (List.mem_cons_of_mem _ hb)) (ha_ne b hb)
          exact hpw_of rest (fun _ hw ↦ List.mem_cons_of_mem _ hw)
            (List.nodup_iff_pairwise_ne.mp hnod_rest)
      have hcov_res : ∀ v₁ v₂, (∃ j, hT₀.IsAncestor root₀ u j ∧ v₁ ∈ bag j ∧ v₂ ∈ bag j) →
          (joinList (mkChild c₀) (rest.map mkChild)).CoversPair v₁ v₂ := by
        rintro v₁ v₂ ⟨j, hj, hv₁, hv₂⟩
        have hj_in : j ∈ sec u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        rw [hsec_eq, Finset.mem_insert, Finset.mem_biUnion] at hj_in
        rcases hj_in with rfl | ⟨w, hw, hjw⟩
        · exact coversPair_of_mem_bag (hbag_res ▸ hv₁) (hbag_res ▸ hv₂)
        · rw [List.mem_toFinset, hcs_eq, List.mem_cons] at hw
          simp only [sec, Finset.mem_filter, Finset.mem_univ, true_and] at hjw
          apply coversPair_joinList
          rcases hw with rfl | hw'
          · exact Or.inl ((hmk w (List.mem_cons_self ..)).2.2.2.1 v₁ v₂ ⟨j, hjw, hv₁, hv₂⟩)
          · exact Or.inr ⟨mkChild w, List.mem_map_of_mem hw',
              (hmk w (List.mem_cons_of_mem _ hw')).2.2.2.1 v₁ v₂ ⟨j, hjw, hv₁, hv₂⟩⟩
      have hsz_res : (joinList (mkChild c₀) (rest.map mkChild)).size + 2 * ω ≤
          3 * ω * (sec u).card := by
        rw [size_joinList, List.length_map, List.map_map]
        have hsum_list : (mkChild c₀).size + (rest.map (NiceCliqueTree.size ∘ mkChild)).sum +
            rest.length ≤ (∑ w ∈ (c₀ :: rest).toFinset, 3 * ω * (sec w).card) - 1 := by
          have hnod_cr : (c₀ :: rest).Nodup := hcs_eq ▸ hcs_nodup
          have hsum_each : ∀ l : List (Fin n), l.Nodup → (∀ w ∈ l, w ∈ c₀ :: rest) →
              (l.map (NiceCliqueTree.size ∘ mkChild)).sum + l.length ≤
                ∑ w ∈ l.toFinset, (3 * ω * (sec w).card) := by
            intro l hnod hsub
            induction l with
            | nil => simp
            | cons a as ihl =>
              obtain ⟨ha_not, hnod'⟩ := List.nodup_cons.mp hnod
              have ha_sz := (hmk a (hsub a (List.mem_cons_self ..))).2.2.2.2
              have hrest_sz := ihl hnod' (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw))
              rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha_not)]
              simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons]
              omega
          have hfull := hsum_each (c₀ :: rest) hnod_cr (fun _ hw ↦ hw)
          have hc0_sz := (hmk c₀ (List.mem_cons_self ..)).2.2.2.2
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons] at hfull
          omega
        have hcs_sum : ∑ w ∈ (c₀ :: rest).toFinset, 3 * ω * (sec w).card =
            3 * ω * ∑ w ∈ cs.toFinset, (sec w).card := by
          rw [hcs_eq, ← Finset.mul_sum]
        rw [hsec_card, mul_add, mul_one]
        omega
      exact ⟨hbag_res, hsub_res, hval_res, hcov_res, hsz_res⟩

/-- **Correctness and size bound of `niceCliqueTreeOfPEO`**: given a connected graph `G`, a PEO
`σ : Fin n ≃ V`, and a root vertex `r : V`, `niceCliqueTreeOfPEO G σ r` is a valid nice clique
tree of `G` rooted at `{r}` with at most `3 * G.cliqueNum * n` nodes. -/
theorem niceCliqueTreeOfPEO_spec [Fintype V] {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {σ : Fin n ≃ V} (hpeo : G.IsPerfectElimination σ) (r : V) :
    (niceCliqueTreeOfPEO G σ r).IsNiceCliqueTreeRootedAt G r ∧
      (niceCliqueTreeOfPEO G σ r).size ≤ 3 * G.cliqueNum * n := by
  classical
  have hn : 0 < n := by
    have : Nonempty (Fin n) := ⟨σ.symm r⟩
    exact Fin.pos (σ.symm r)
  have hT₀ := peoTree_isTree hconn hpeo hn
  have hTD := peoTree_isTreeDecomposition hconn hpeo hn
  have hω_pos : 1 ≤ G.cliqueNum := by
    have hcl : G.IsClique (({r} : Finset V) : Set V) := by simp
    simpa using hcl.card_le_cliqueNum
  let root₀ := σ.symm r
  have hadj_nodup : ∀ u, (peoAdj G σ u).Nodup := fun _ ↦ (List.nodup_finRange n).filter _
  have hadj_mem : ∀ u w, w ∈ peoAdj G σ u ↔ (peoTree G σ).Adj u w := by
    intro u w; simp [peoAdj]
  have hsec_root : (Finset.univ.filter fun j : Fin n ↦ hT₀.IsAncestor root₀ root₀ j) =
      Finset.univ := by
    ext j; simp
  have hspec := buildNiceSubtree_spec σ hT₀ hTD (peoBag_nonempty G σ)
    (peoBag_isClique hpeo) (fun _ _ h ↦ peoBag_inter_nonempty_of_adj hconn hpeo h)
    hω_pos (peoBag_card_le_cliqueNum hpeo) hadj_nodup hadj_mem root₀ n root₀ none
    (fun w ↦ ⟨fun h ↦ (Option.some_ne_none w h.symm).elim,
      fun h ↦ (IsTree.IsChild.ne_root h rfl).elim⟩)
    (by rw [hsec_root, Finset.card_univ, Fintype.card_fin])
  obtain ⟨hbag₀, hsub₀, hval₀, hcov₀, hsz₀⟩ := hspec
  let t₀ := buildNiceSubtree σ (peoAdj G σ) (peoBag G σ) n root₀ none
  have hr_bag : r ∈ peoBag G σ root₀ := by
    rw [mem_peoBag_iff]; exact Or.inl (σ.apply_symm_apply r).symm
  have hbag_fin : (niceCliqueTreeOfPEO G σ r).bag = {r} := by
    dsimp only [niceCliqueTreeOfPEO]
    rw [bag_forgetList, toFinset_finsetToList, hbag₀]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hnot⟩
      by_contra hne
      exact hnot ⟨hne, hx⟩
    · rintro rfl
      exact ⟨hr_bag, fun h ↦ h.1 rfl⟩
  have hsub_fin : (niceCliqueTreeOfPEO G σ r).subtreeVerts = Finset.univ := by
    dsimp only [niceCliqueTreeOfPEO]
    rw [subtreeVerts_forgetList, hsub₀, hsec_root]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm v, by rw [mem_peoBag_iff]; exact Or.inl (σ.apply_symm_apply v).symm⟩
  have hval_fin : (niceCliqueTreeOfPEO G σ r).LocalValid G := by
    dsimp only [niceCliqueTreeOfPEO]
    refine localValid_forgetList (finsetToList_nodup σ _) ?_ ?_ hval₀
    · rw [toFinset_finsetToList, hbag₀]; exact Finset.erase_subset _ _
    · rw [toFinset_finsetToList, hbag₀]
      exact ⟨r, Finset.mem_sdiff.mpr ⟨hr_bag, Finset.notMem_erase r _⟩⟩
  have hcov_fin : ∀ ⦃u v : V⦄, G.Adj u v → (niceCliqueTreeOfPEO G σ r).CoversPair u v := by
    intro u v hadj
    obtain ⟨j, hu, hv⟩ := hTD.exists_bag_of_adj hadj
    exact coversPair_forgetList (hcov₀ u v ⟨j, hT₀.isAncestor_root root₀ j, hu, hv⟩)
  have hsz_fin : (niceCliqueTreeOfPEO G σ r).size ≤ 3 * G.cliqueNum * n := by
    dsimp only [niceCliqueTreeOfPEO]
    rw [size_forgetList, length_finsetToList]
    rw [hsec_root, Finset.card_univ, Fintype.card_fin] at hsz₀
    have hcard_er : ((peoBag G σ root₀).erase r).card + 1 = (peoBag G σ root₀).card :=
      Finset.card_erase_add_one hr_bag
    have hcard_le := peoBag_card_le_cliqueNum hpeo root₀
    dsimp only [root₀] at hsz₀ hcard_er hcard_le
    omega
  exact ⟨⟨⟨hval_fin, hsub_fin, hcov_fin⟩, hbag_fin⟩, hsz_fin⟩

/-- **Existence of an algebraic nice clique tree rooted at `{r}`** (repaired Lemma `tree_dec`,
`arXiv:2303.10646`, `main.tex:201-210`): every finite connected chordal graph `G` on `n` vertices
with clique number `ω` and root vertex `r` admits a nice clique tree rooted at `{r}` with at most
`3 * ω * n` nodes. -/
theorem exists_niceCliqueTree_rooted [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hchord : G.IsChordal) (r : V) :
    ∃ T : NiceCliqueTree V,
      T.IsNiceCliqueTreeRootedAt G r ∧ T.size ≤ 3 * G.cliqueNum * Fintype.card V := by
  classical
  obtain ⟨σ, hpeo⟩ := SimpleGraph.isChordal_iff_exists_isPerfectElimination.mp hchord
  exact ⟨niceCliqueTreeOfPEO G σ r, niceCliqueTreeOfPEO_spec hconn hpeo r⟩

omit [DecidableEq V] in
/-- **Repaired Lemma `tree_dec_inter` (`arXiv:2303.10646`, `main.tex:188-197`)**: every finite
connected chordal graph `G` on `n` vertices with clique number `ω` admits a graph-theoretic nice
clique tree decomposition on `Fin m` with `m ≤ 3 * ω * n`. (The literal `≤ 4n` bound of
`main.tex:189` is refuted in `Counterexamples.lean`.) -/
theorem exists_isNiceCliqueTreeDecomp [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hchord : G.IsChordal) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (X : Fin m → Set V) (root : Fin m),
      IsNiceCliqueTreeDecomp G T X root ∧ m ≤ 3 * G.cliqueNum * Fintype.card V := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨T, hT, hsz⟩ := exists_niceCliqueTree_rooted hconn hchord r
  obtain ⟨tree, X, hdec, -⟩ := hT.1.toIsNiceCliqueTreeDecomp
  exact ⟨T.size, tree, X, ⟨0, T.size_pos⟩, hdec, hsz⟩

omit [DecidableEq V] in
/-- **Repaired Lemma `tree_dec` (`arXiv:2303.10646`, `main.tex:201-210`)**: every finite connected
chordal graph `G` on `n` vertices with clique number `ω` and chosen vertex `r` admits a
graph-theoretic nice clique tree decomposition on `Fin m` rooted at a node with bag `{r}` and
`m ≤ 3 * ω * n`. (The literal `≤ 7n` bound of `main.tex:202` is refuted in
`Counterexamples.lean`.) -/
theorem exists_isNiceCliqueTreeDecomp_rooted [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hchord : G.IsChordal) (r : V) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (X : Fin m → Set V) (root : Fin m),
      IsNiceCliqueTreeDecomp G T X root ∧ X root = {r} ∧ m ≤ 3 * G.cliqueNum * Fintype.card V := by
  classical
  obtain ⟨T, hT, hsz⟩ := exists_niceCliqueTree_rooted hconn hchord r
  obtain ⟨tree, X, hdec, hroot⟩ := hT.1.toIsNiceCliqueTreeDecomp
  exact ⟨T.size, tree, X, ⟨0, T.size_pos⟩, hdec, by rw [hroot, hT.2, Finset.coe_singleton], hsz⟩

end NiceConversion

end Papers.arxiv_2303_10646
