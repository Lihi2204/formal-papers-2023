module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.JoinTreeSurgery

import Mathlib.Tactic.Linarith

/-!
# Hypergraph Dichotomy for Acyclic & Free-Connex CQs (BFMY & Bagan–Durand–Grandjean)

Pure finite hypergraph combinatorics (zero axioms) underpinning the conditional lower bounds of
Section 6.1 and Appendix B:

1. **Strong Dirac Theorem (`strong_dirac`)**: Every finite chordal graph is either a clique or has
   two non-adjacent simplicial vertices.
2. **BFMY Acyclicity Dichotomy (`not_acyclic_dichotomy`)**: Every non-α-acyclic hypergraph
   contains either an induced chordless cycle of length `ℓ ≥ 4` or a minimal uncovered clique `K`
   of size `|K| ≥ 3`.
3. **Bagan–Durand–Grandjean Free-Path Lemma (`acyclic_not_freeConnex_has_freePath`)**: Every
   acyclic, non-free-connex CQ contains a chordless free-path `x - y₁ - ... - y_m - z` (`m ≥ 1`)
   between two non-co-occurring free variables `x, z` through bound variables `y_i`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Primal Graph, Paths, Chordality, and Strong Dirac -/

section PrimalAndDirac

private theorem getElem_eq_of_eq {α : Type*} {l : List α} {i j : ℕ}
    (h : i = j) {hi : i < l.length} : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

/-- Primal graph of a finite family of bags `B : Fin n → Finset Var`. -/
@[expose] public def primalGraph {n : ℕ} (B : Fin n → Finset Var) : SimpleGraph Var where
  Adj x y := x ≠ y ∧ ∃ i : Fin n, x ∈ B i ∧ y ∈ B i
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨i, hx, hy⟩ := h.2; ⟨i, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Union of all bags `⋃_i B i`. -/
@[expose] public def bagVerts {n : ℕ} (B : Fin n → Finset Var) : Finset Var :=
  Finset.univ.biUnion B

/-- A clique on `T : Finset Var` in `G`. -/
@[expose] public def IsCliqueOn (G : SimpleGraph Var) (T : Finset Var) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y

/-- A vertex `v ∈ S` is simplicial in `G[S]` if its neighbors in `S` form a clique. -/
@[expose] public def IsSimplicialIn (G : SimpleGraph Var) (S : Finset Var) (v : Var) : Prop :=
  v ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj v x → G.Adj v y → G.Adj x y

/-- Induced chordless cycle of length `l ≥ 4` inside `S`. -/
@[expose] public def IsInducedCycleOn (G : SimpleGraph Var) (S : Finset Var)
    (l : ℕ) (_hl : 4 ≤ l) (c : Fin l → Var) : Prop :=
  (∀ i, c i ∈ S) ∧
  Function.Injective c ∧
  ∀ i j : Fin l,
    G.Adj (c i) (c j) ↔ ((i.val + 1) % l = j.val ∨ (j.val + 1) % l = i.val)

/-- `G[S]` is chordal: it contains no induced cycle of length `≥ 4`. -/
@[expose] public def IsChordalOn (G : SimpleGraph Var) (S : Finset Var) : Prop :=
  ∀ (l : ℕ) (hl : 4 ≤ l) (c : Fin l → Var), ¬ IsInducedCycleOn G S l hl c

/-- A walk in `G` staying inside `U : Finset Var`, represented as a nonempty list of vertices. -/
@[expose] public def IsListPath (G : SimpleGraph Var) (U : Finset Var) (a b : Var)
    (l : List Var) : Prop :=
  ∃ (hne : l ≠ []),
    l[0]'(List.length_pos_of_ne_nil hne) = a ∧
    l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = b ∧
    (∀ v ∈ l, v ∈ U) ∧
    ∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]

/-- Reachability inside `U`. -/
@[expose] public def ReachIn (G : SimpleGraph Var) (U : Finset Var) (a b : Var) : Prop :=
  ∃ l, IsListPath G U a b l

public theorem isListPath_singleton (G : SimpleGraph Var) {U : Finset Var} {a : Var}
    (ha : a ∈ U) : IsListPath G U a a [a] :=
  ⟨List.cons_ne_nil _ _, rfl, rfl, fun _ h => (List.mem_singleton.mp h) ▸ ha,
    fun _ hi => by simp at hi⟩

public theorem isListPath_pair (G : SimpleGraph Var) {U : Finset Var} {a b : Var}
    (ha : a ∈ U) (hb : b ∈ U) (hab : G.Adj a b) : IsListPath G U a b [a, b] :=
  ⟨List.cons_ne_nil _ _, rfl, rfl,
    fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ha
      · exact (List.mem_singleton.mp hv') ▸ hb,
    fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hab⟩

private theorem isListPath_reverse {G : SimpleGraph Var} {U : Finset Var} {a b : Var}
    {l : List Var} (hl : IsListPath G U a b l) : IsListPath G U b a l.reverse := by
  rcases hl with ⟨hne, h0, hlast, hU, hadj⟩
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hne' : l.reverse ≠ [] := by simp [hne]
  refine ⟨hne', ?_, ?_, fun v hv => hU v (List.mem_reverse.mp hv), fun i hi => ?_⟩
  · rw [List.getElem_reverse]; simpa using hlast
  · rw [List.getElem_reverse]; simp only [List.length_reverse]
    have hidx : l.length - 1 - (l.length - 1) = 0 := by omega
    simpa [hidx] using h0
  · have h1 : l.reverse[i]'(by omega) = l[l.length - 1 - i]'(by simp at hi; omega) :=
      List.getElem_reverse ..
    have h2 : l.reverse[i + 1]'hi = l[l.length - 1 - (i + 1)]'(by simp at hi; omega) :=
      List.getElem_reverse ..
    rw [h1, h2]
    simp only [List.length_reverse] at hi
    have hlt : l.length - 1 - (i + 1) + 1 < l.length := by omega
    have hstep : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
    have h := hadj (l.length - 1 - (i + 1)) hlt
    have heq : l[l.length - 1 - (i + 1) + 1]'hlt = l[l.length - 1 - i]'(by omega) :=
      getElem_eq_of_eq hstep
    rw [heq] at h
    exact SimpleGraph.Adj.symm h

private theorem isListPath_append {G : SimpleGraph Var} {U : Finset Var} {a b c : Var}
    {l₁ l₂ : List Var} (h1 : IsListPath G U a b l₁) (h2 : IsListPath G U b c l₂) :
    IsListPath G U a c (l₁ ++ l₂.tail) := by
  rcases h1 with ⟨hne1, h01, hlast1, hU1, hadj1⟩
  rcases h2 with ⟨hne2, h02, hlast2, hU2, hadj2⟩
  have hpos1 : 0 < l₁.length := List.length_pos_of_ne_nil hne1
  have hpos2 : 0 < l₂.length := List.length_pos_of_ne_nil hne2
  have hne : l₁ ++ l₂.tail ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hlen_tail : l₂.tail.length = l₂.length - 1 := List.length_tail
  refine ⟨hne, ?_, ?_, fun v hv => ?_, fun i hi => ?_⟩
  · rw [List.getElem_append_left hpos1]; exact h01
  · by_cases ht : l₂.tail.length = 0
    · have hlen2 : l₂.length = 1 := by omega
      have hbc : b = c := by rw [← h02, ← hlast2]; congr 1; omega
      have hlen_app : (l₁ ++ l₂.tail).length = l₁.length := by simp [ht]
      rw [List.getElem_append_left (by omega)]
      simpa [hlen_app, hbc] using hlast1
    · rw [List.getElem_append_right (by simp; omega)]
      rw [List.getElem_tail]
      have hidx : (l₁ ++ l₂.tail).length - 1 - l₁.length + 1 = l₂.length - 1 := by
        simp [hlen_tail]; omega
      exact (getElem_eq_of_eq hidx).trans hlast2
  · rcases List.mem_append.mp hv with hv1 | hv2
    · exact hU1 v hv1
    · exact hU2 v (List.mem_of_mem_tail hv2)
  · simp only [List.length_append, hlen_tail] at hi
    by_cases h1lt : i + 1 < l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1lt]
      exact hadj1 i h1lt
    · by_cases heq : i + 1 = l₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hi_eq : i = l₁.length - 1 := by omega
        have hzero : i + 1 - l₁.length = 0 := by omega
        rw [List.getElem_tail]
        have h1' : l₁[i]'(by omega) = b := (getElem_eq_of_eq hi_eq).trans hlast1
        rw [h1', ← h02]
        have h2' := hadj2 0 (by omega)
        rwa [← getElem_eq_of_eq (show i + 1 - l₁.length + 1 = 0 + 1 by omega)] at h2'
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        rw [List.getElem_tail, List.getElem_tail]
        have hidx : i + 1 - l₁.length + 1 = (i - l₁.length + 1) + 1 := by omega
        have h2' := hadj2 (i - l₁.length + 1) (by omega)
        rwa [← getElem_eq_of_eq hidx] at h2'

public theorem reachIn_trans {G : SimpleGraph Var} {U : Finset Var} {a b c : Var}
    (h1 : ReachIn G U a b) (h2 : ReachIn G U b c) : ReachIn G U a c :=
  let ⟨_, hl₁⟩ := h1; let ⟨_, hl₂⟩ := h2; ⟨_, isListPath_append hl₁ hl₂⟩

private theorem reachIn_symm {G : SimpleGraph Var} {U : Finset Var} {a b : Var}
    (h : ReachIn G U a b) : ReachIn G U b a :=
  let ⟨_, hl⟩ := h; ⟨_, isListPath_reverse hl⟩

private theorem reachIn_mono {G : SimpleGraph Var} {U₁ U₂ : Finset Var} (hsub : U₁ ⊆ U₂)
    {a b : Var} (h : ReachIn G U₁ a b) : ReachIn G U₂ a b :=
  let ⟨l, hne, h0, hl, hU, ha⟩ := h
  ⟨l, hne, h0, hl, fun v hv => hsub (hU v hv), ha⟩

/-- Any shortest path from `a` to `b` in `U` (with respect to an arbitrary extra condition preserved
by taking shortcuts `l.take (i+1) ++ l.drop j`) is simple and chordless! -/
public theorem shortest_path_chordless {G : SimpleGraph Var} {U : Finset Var} {a b : Var}
    {l : List Var} (hl : IsListPath G U a b l)
    (hmin : ∀ l', IsListPath G U a b l' → l.length ≤ l'.length) :
    l.Nodup ∧ ∀ (i j : Fin l.length), i.val + 1 < j.val → ¬ G.Adj l[i] l[j] := by
  rcases hl with ⟨hne, h0, hlast, hU, hadj⟩
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hshortcut : ∀ (i j : Fin l.length), i.val < j.val →
      (l[i] = l[j] ∨ (i.val + 1 < j.val ∧ G.Adj l[i] l[j])) → False := by
    intro i j hij hcond
    rcases hcond with heq | ⟨hgap, hgr⟩
    · -- Remove cycle `l[i..j)` -> `l.take i ++ l.drop j`
      let l' := l.take i.val ++ l.drop j.val
      have hlen' : l'.length = i.val + (l.length - j.val) := by
        simp [l']
      have hlt' : l'.length < l.length := by omega
      have hne' : l' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hp' : IsListPath G U a b l' := by
        refine ⟨hne', ?_, ?_, fun v hv => ?_, fun k hk => ?_⟩
        · by_cases hi0 : i.val = 0
          · rw [List.getElem_append_right (by simp [hi0])]
            simp only [List.getElem_drop]
            have hidx : j.val + (0 - (l.take i.val).length) = j.val := by omega
            have h1 : l[0]'hpos = l[i.val] := getElem_eq_of_eq hi0.symm
            exact (getElem_eq_of_eq hidx).trans (heq.symm.trans (h1.symm.trans h0))
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            exact h0
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          have hidx : j.val + (l'.length - 1 - (l.take i.val).length) = l.length - 1 := by
            simp only [hlen', List.length_take, Nat.min_eq_left (Nat.le_of_lt i.isLt)]; omega
          exact (getElem_eq_of_eq hidx).trans hlast
        · rcases List.mem_append.mp hv with hv1 | hv2
          · exact hU v (List.mem_of_mem_take hv1)
          · exact hU v (List.mem_of_mem_drop hv2)
        · have htk : (l.take i.val).length = i.val := by
            simp
          by_cases hk1 : k + 1 < i.val
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
            exact hadj k (by omega)
          · by_cases hkeq : k + 1 = i.val
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop]
              have hidx : j.val + (k + 1 - (l.take i.val).length) = j.val := by omega
              have h2 : l[j.val + (k + 1 - (l.take i.val).length)]'(by omega) = l[i.val] :=
                (getElem_eq_of_eq hidx).trans heq.symm
              rw [h2]
              have hstep := hadj k (by omega)
              rwa [getElem_eq_of_eq hkeq] at hstep
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
              have hidx : j.val + (k + 1 - (l.take i.val).length) =
                  (j.val + (k - (l.take i.val).length)) + 1 := by omega
              have hstep := hadj (j.val + (k - (l.take i.val).length)) (by omega)
              rwa [← getElem_eq_of_eq hidx] at hstep
      have := hmin l' hp'; omega
    · -- Shortcut edge `l[i] - l[j]` -> `l.take (i + 1) ++ l.drop j`
      let l' := l.take (i.val + 1) ++ l.drop j.val
      have hlen' : l'.length = (i.val + 1) + (l.length - j.val) := by
        simp [l']
      have hlt' : l'.length < l.length := by omega
      have hne' : l' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hp' : IsListPath G U a b l' := by
        refine ⟨hne', ?_, ?_, fun v hv => ?_, fun k hk => ?_⟩
        · rw [List.getElem_append_left (by simp), List.getElem_take]; exact h0
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          have hidx : j.val + (l'.length - 1 - (l.take (i.val + 1)).length) = l.length - 1 := by
            simp only [hlen', List.length_take,
              Nat.min_eq_left (show i.val + 1 ≤ l.length by omega)]; omega
          exact (getElem_eq_of_eq hidx).trans hlast
        · rcases List.mem_append.mp hv with hv1 | hv2
          · exact hU v (List.mem_of_mem_take hv1)
          · exact hU v (List.mem_of_mem_drop hv2)
        · have htk : (l.take (i.val + 1)).length = i.val + 1 := by
            simp
          by_cases hk1 : k + 1 < i.val + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
            exact hadj k (by omega)
          · by_cases hkeq : k = i.val
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop]
              have hidx : j.val + (k + 1 - (l.take (i.val + 1)).length) = j.val := by omega
              rw [getElem_eq_of_eq hkeq, getElem_eq_of_eq hidx]
              exact hgr
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
              have hidx : j.val + (k + 1 - (l.take (i.val + 1)).length) =
                  (j.val + (k - (l.take (i.val + 1)).length)) + 1 := by omega
              have hstep := hadj (j.val + (k - (l.take (i.val + 1)).length)) (by omega)
              rwa [← getElem_eq_of_eq hidx] at hstep
      have := hmin l' hp'; omega
  refine ⟨List.nodup_iff_injective_getElem.mpr fun i j heq => ?_, fun i j hgap hgr =>
    hshortcut i j (by omega) (Or.inr ⟨hgap, hgr⟩)⟩
  by_contra hne_ij
  rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hgt
  · exact hshortcut i j hlt (Or.inl heq)
  · exact hshortcut j i hgt (Or.inl heq.symm)

/-- Existence of a shortest path whenever `ReachIn G U a b` holds. -/
private theorem exists_shortest_path {G : SimpleGraph Var} {U : Finset Var} {a b : Var}
    (hr : ReachIn G U a b) :
    ∃ l, IsListPath G U a b l ∧ ∀ l', IsListPath G U a b l' → l.length ≤ l'.length := by
  classical
  have hex : ∃ n, ∃ l, l.length = n ∧ IsListPath G U a b l :=
    let ⟨l, hl⟩ := hr; ⟨l.length, l, rfl, hl⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨l, hlen, hl⟩
  exact ⟨l, hl, fun l' hl' => hlen ▸ Nat.find_min' hex ⟨l', rfl, hl'⟩⟩

/-- **Minimal Separator Lemma in Chordal Graphs**: if `X ⊆ S \ {a, b}` is an inclusion-minimal
`a`-`b` separator in `G[S]` and `G[S]` is chordal, then `X` is a clique in `G`. -/
private theorem minimal_separator_isClique {G : SimpleGraph Var} {S X : Finset Var} {a b : Var}
    (hch : IsChordalOn G S) (_ha : a ∈ S) (_hb : b ∈ S) (_hab : a ≠ b) (_hnab : ¬ G.Adj a b)
    (hXsub : X ⊆ S) (haX : a ∉ X) (hbX : b ∉ X)
    (hsep : ¬ ReachIn G (S \ X) a b)
    (hmin : ∀ X' ⊂ X, ReachIn G (S \ X') a b) :
    IsCliqueOn G X := by
  classical
  intro x hx y hy hxy
  by_contra hnxy
  let A : Finset Var := S.filter fun u => u ∉ X ∧ ReachIn G (S \ X) a u
  let B : Finset Var := S.filter fun u => u ∉ X ∧ ReachIn G (S \ X) b u
  have hA_sub : A ⊆ S \ X := fun u hu =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
  have hB_sub : B ⊆ S \ X := fun u hu =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
  have hAB_disj : ∀ u ∈ A, ∀ v ∈ B, u ≠ v ∧ ¬ G.Adj u v := by
    intro u hu v hv
    have huR := (Finset.mem_filter.mp hu).2.2
    have hvR := (Finset.mem_filter.mp hv).2.2
    refine ⟨fun heq => hsep (reachIn_trans huR (heq ▸ reachIn_symm hvR)), fun hadj => ?_⟩
    exact hsep (reachIn_trans huR (reachIn_trans ⟨[u, v], isListPath_pair G (hA_sub hu) (hB_sub hv)
      hadj⟩ (reachIn_symm hvR)))
  -- Every `z ∈ X` has a neighbor in `A` and a neighbor in `B`
  have hex_nbrs : ∀ z ∈ X, (∃ u ∈ A, G.Adj z u) ∧ (∃ v ∈ B, G.Adj z v) := by
    intro z hz
    have hsub : X.erase z ⊂ X := Finset.erase_ssubset hz
    rcases exists_shortest_path (hmin (X.erase z) hsub) with ⟨l, hl, _⟩
    rcases hl with ⟨hne, h0, hlast, hU, hadj⟩
    have hz_mem : z ∈ l := by
      by_contra hnz
      apply hsep
      refine ⟨l, hne, h0, hlast, fun v hv => ?_, hadj⟩
      have hv' := hU v hv
      rw [Finset.mem_sdiff] at hv' ⊢
      refine ⟨hv'.1, fun hvX => hv'.2 (Finset.mem_erase.mpr ⟨fun h => hnz (h ▸ hv), hvX⟩)⟩
    -- Take first occurrence `i` and last occurrence `j` of `z` in `l`
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
    have hex_i : ∃ i, ∃ hi : i < l.length, l[i] = z := by
      rcases List.getElem_of_mem hz_mem with ⟨i, hi, hli⟩; exact ⟨i, hi, hli⟩
    let i := Nat.find hex_i
    have hi_spec := Nat.find_spec hex_i
    have hi_lt : i < l.length := hi_spec.1
    have hli : l[i] = z := hi_spec.2
    have hi_pos : 0 < i := by
      by_contra h0i
      have hi0 : i = 0 := by omega
      have : a = z := by rw [← h0]; simpa [hi0] using hli
      exact haX (this ▸ hz)
    -- `l[i - 1] ∈ A` because `l.take i` avoids `z` (hence stays in `S \ X`)
    have huA : l[i - 1]'(by omega) ∈ A := by
      have hmem_SX : ∀ k, (hk : k < i) → l[k]'(by omega) ∈ S \ X := fun k hk => by
        have hk_lt : k < l.length := by omega
        have hkU := hU _ (List.getElem_mem hk_lt)
        rw [Finset.mem_sdiff] at hkU ⊢
        refine ⟨hkU.1, fun hkX => hkU.2 (Finset.mem_erase.mpr ⟨fun hkz => ?_, hkX⟩)⟩
        exact Nat.find_min hex_i hk ⟨hk_lt, hkz⟩
      have hmem_u := hmem_SX (i - 1) (by omega)
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmem_u).1, (Finset.mem_sdiff.mp hmem_u).2,
        l.take i, ?_⟩
      have htk_len : (l.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi_lt)
      refine ⟨List.ne_nil_of_length_pos (by omega),
        by rw [List.getElem_take]; exact h0,
        by rw [List.getElem_take]; exact getElem_eq_of_eq (by omega),
        fun v hv => ?_, fun k hk => ?_⟩
      · rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
        rw [List.getElem_take]; exact hmem_SX k (by omega)
      · rw [List.getElem_take, List.getElem_take]; exact hadj k (by omega)
    -- Symmetrically, last occurrence via `l.reverse` gives a neighbor in `B`
    have hl_rev := isListPath_reverse ⟨hne, h0, hlast, hU, hadj⟩
    rcases hl_rev with ⟨hne_r, h0_r, hlast_r, hU_r, hadj_r⟩
    have hz_mem_r : z ∈ l.reverse := List.mem_reverse.mpr hz_mem
    have hex_j : ∃ j, ∃ hj : j < l.reverse.length, l.reverse[j] = z := by
      rcases List.getElem_of_mem hz_mem_r with ⟨j, hj, hlj⟩; exact ⟨j, hj, hlj⟩
    let j := Nat.find hex_j
    have hj_spec := Nat.find_spec hex_j
    have hj_lt : j < l.reverse.length := hj_spec.1
    have hlj : l.reverse[j] = z := hj_spec.2
    have hj_pos : 0 < j := by
      by_contra h0j
      have hj0 : j = 0 := by omega
      have : b = z := by rw [← h0_r]; simpa [hj0] using hlj
      exact hbX (this ▸ hz)
    have hvB : l.reverse[j - 1]'(by omega) ∈ B := by
      have hmem_SX : ∀ k, (hk : k < j) → l.reverse[k]'(by omega) ∈ S \ X := fun k hk => by
        have hk_lt : k < l.reverse.length := by omega
        have hkU := hU_r _ (List.getElem_mem hk_lt)
        rw [Finset.mem_sdiff] at hkU ⊢
        refine ⟨hkU.1, fun hkX => hkU.2 (Finset.mem_erase.mpr ⟨fun hkz => ?_, hkX⟩)⟩
        exact Nat.find_min hex_j hk ⟨hk_lt, hkz⟩
      have hmem_v := hmem_SX (j - 1) (by omega)
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmem_v).1, (Finset.mem_sdiff.mp hmem_v).2,
        l.reverse.take j, ?_⟩
      have htk_len : (l.reverse.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
      refine ⟨List.ne_nil_of_length_pos (by omega),
        by rw [List.getElem_take]; exact h0_r,
        by rw [List.getElem_take]; exact getElem_eq_of_eq (by omega),
        fun v hv => ?_, fun k hk => ?_⟩
      · rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
        rw [List.getElem_take]; exact hmem_SX k (by omega)
      · rw [List.getElem_take, List.getElem_take]; exact hadj_r k (by omega)
    have hadj_zu : G.Adj z (l[i - 1]'(by omega)) := by
      have hstep := hadj (i - 1) (by omega)
      have h1 : l[i - 1 + 1]'(by omega) = z :=
        (getElem_eq_of_eq (Nat.sub_add_cancel hi_pos)).trans hli
      rw [h1] at hstep; exact SimpleGraph.Adj.symm hstep
    have hadj_zv : G.Adj z (l.reverse[j - 1]'(by omega)) := by
      have hstep := hadj_r (j - 1) (by omega)
      have h1 : l.reverse[j - 1 + 1]'(by omega) = z :=
        (getElem_eq_of_eq (Nat.sub_add_cancel hj_pos)).trans hlj
      rw [h1] at hstep; exact SimpleGraph.Adj.symm hstep
    exact ⟨⟨l[i - 1]'(by omega), huA, hadj_zu⟩, ⟨l.reverse[j - 1]'(by omega), hvB, hadj_zv⟩⟩
  -- Build shortest chordless paths `P` in `A ∪ {x, y}` and `Q` in `B ∪ {x, y}`
  rcases hex_nbrs x hx with ⟨⟨ax, haxA, hax⟩, ⟨bx, hbxB, hbx⟩⟩
  rcases hex_nbrs y hy with ⟨⟨ay, hayA, hay⟩, ⟨by_, hbyB, hby⟩⟩
  have hReachA : ReachIn G (A ∪ {x, y}) x y := by
    have hax_ay : ReachIn G A ax ay := by
      have h1 := reachIn_symm (Finset.mem_filter.mp haxA).2.2
      have h2 := (Finset.mem_filter.mp hayA).2.2
      rcases reachIn_trans h1 h2 with ⟨l, hne, h0, hl, hU, ha'⟩
      refine ⟨l, hne, h0, hl, fun v hv => ?_, ha'⟩
      have hvSX := hU v hv
      rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvSX).1, (Finset.mem_sdiff.mp hvSX).2,
        reachIn_trans (Finset.mem_filter.mp haxA).2.2 ⟨l.take (k + 1), ?_⟩⟩
      have htk : (l.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
      refine ⟨List.ne_nil_of_length_pos (by omega),
        by rw [List.getElem_take]; exact h0,
        by rw [List.getElem_take]; congr 1; omega,
        fun w hw => hU w (List.mem_of_mem_take hw),
        fun m hm => by rw [List.getElem_take, List.getElem_take]; exact ha' m (by omega)⟩
    have hsub : A ⊆ A ∪ {x, y} := Finset.subset_union_left
    have hxU : x ∈ A ∪ {x, y} := Finset.mem_union_right _ (by simp)
    have hyU : y ∈ A ∪ {x, y} := Finset.mem_union_right _ (by simp)
    exact reachIn_trans ⟨[x, ax], isListPath_pair G hxU (hsub haxA) hax⟩
      (reachIn_trans (reachIn_mono hsub hax_ay)
        ⟨[ay, y], isListPath_pair G (hsub hayA) hyU (SimpleGraph.Adj.symm hay)⟩)
  have hReachB : ReachIn G (B ∪ {x, y}) y x := by
    have hby_bx : ReachIn G B by_ bx := by
      have h1 := reachIn_symm (Finset.mem_filter.mp hbyB).2.2
      have h2 := (Finset.mem_filter.mp hbxB).2.2
      rcases reachIn_trans h1 h2 with ⟨l, hne, h0, hl, hU, ha'⟩
      refine ⟨l, hne, h0, hl, fun v hv => ?_, ha'⟩
      have hvSX := hU v hv
      rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvSX).1, (Finset.mem_sdiff.mp hvSX).2,
        reachIn_trans (Finset.mem_filter.mp hbyB).2.2 ⟨l.take (k + 1), ?_⟩⟩
      have htk : (l.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
      refine ⟨List.ne_nil_of_length_pos (by omega),
        by rw [List.getElem_take]; exact h0,
        by rw [List.getElem_take]; congr 1; omega,
        fun w hw => hU w (List.mem_of_mem_take hw),
        fun m hm => by rw [List.getElem_take, List.getElem_take]; exact ha' m (by omega)⟩
    have hsub : B ⊆ B ∪ {x, y} := Finset.subset_union_left
    have hxU : x ∈ B ∪ {x, y} := Finset.mem_union_right _ (by simp)
    have hyU : y ∈ B ∪ {x, y} := Finset.mem_union_right _ (by simp)
    exact reachIn_trans ⟨[y, by_], isListPath_pair G hyU (hsub hbyB) hby⟩
      (reachIn_trans (reachIn_mono hsub hby_bx)
        ⟨[bx, x], isListPath_pair G (hsub hbxB) hxU (SimpleGraph.Adj.symm hbx)⟩)
  rcases exists_shortest_path hReachA with ⟨P, hP, hPmin⟩
  rcases exists_shortest_path hReachB with ⟨Q, hQ, hQmin⟩
  rcases shortest_path_chordless hP hPmin with ⟨hPnd, hPch⟩
  rcases shortest_path_chordless hQ hQmin with ⟨hQnd, hQch⟩
  rcases hP with ⟨hPne, hP0, hPlast, hPU, hPadj⟩
  rcases hQ with ⟨hQne, hQ0, hQlast, hQU, hQadj⟩
  have hPlen : 3 ≤ P.length := by
    have hpos : 0 < P.length := List.length_pos_of_ne_nil hPne
    by_contra hlt
    have hle : P.length = 1 ∨ P.length = 2 := by omega
    rcases hle with h1 | h2
    · exact hxy (hP0.symm.trans (by simpa [h1] using hPlast))
    · have h01 := hPadj 0 (by omega)
      have h1y : P[1]'(by omega) = y := (getElem_eq_of_eq (by omega)).trans hPlast
      rw [hP0, h1y] at h01; exact hnxy h01
  have hQlen : 3 ≤ Q.length := by
    have hpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
    by_contra hlt
    have hle : Q.length = 1 ∨ Q.length = 2 := by omega
    rcases hle with h1 | h2
    · exact hxy.symm (hQ0.symm.trans (by simpa [h1] using hQlast))
    · have h01 := hQadj 0 (by omega)
      have h1x : Q[1]'(by omega) = x := (getElem_eq_of_eq (by omega)).trans hQlast
      rw [hQ0, h1x] at h01; exact hnxy (SimpleGraph.Adj.symm h01)
  -- Internal vertices of `P` lie in `A`, internal vertices of `Q` lie in `B`
  have hPint : ∀ (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < P.length), P[i]'(by omega) ∈ A := by
    intro i hi1 hi2
    have hmem := hPU (P[i]'(by omega)) (List.getElem_mem _)
    rcases Finset.mem_union.mp hmem with hA | hxy'
    · exact hA
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
      exfalso
      rcases hxy' with heq | heq
      · have := (List.Nodup.getElem_inj_iff hPnd).mp (heq.trans hP0.symm); omega
      · have := (List.Nodup.getElem_inj_iff hPnd).mp (heq.trans hPlast.symm); omega
  have hQint : ∀ (j : ℕ) (hj1 : 0 < j) (hj2 : j + 1 < Q.length), Q[j]'(by omega) ∈ B := by
    intro j hj1 hj2
    have hmem := hQU (Q[j]'(by omega)) (List.getElem_mem _)
    rcases Finset.mem_union.mp hmem with hB | hxy'
    · exact hB
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
      exfalso
      rcases hxy' with heq | heq
      · have := (List.Nodup.getElem_inj_iff hQnd).mp (heq.trans hQlast.symm); omega
      · have := (List.Nodup.getElem_inj_iff hQnd).mp (heq.trans hQ0.symm); omega
  -- Assemble the induced cycle `c` of length `L := (P.length - 1) + (Q.length - 1) ≥ 4`
  let p := P.length - 1
  let q := Q.length - 1
  let L := p + q
  have hL4 : 4 ≤ L := by omega
  let c : Fin L → Var := fun i =>
    if h : i.val < p then P[i.val]'(by omega) else Q[i.val - p]'(by omega)
  apply hch L hL4 c
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · dsimp only [c]; split_ifs with h
    · have hm := hPU (P[i.val]'(by omega)) (List.getElem_mem _)
      rcases Finset.mem_union.mp hm with hA | hxy'
      · exact (Finset.mem_sdiff.mp (hA_sub hA)).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
        rcases hxy' with heq | heq
        · rw [heq]; exact hXsub hx
        · rw [heq]; exact hXsub hy
    · have hm := hQU (Q[i.val - p]'(by omega)) (List.getElem_mem _)
      rcases Finset.mem_union.mp hm with hB | hxy'
      · exact (Finset.mem_sdiff.mp (hB_sub hB)).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
        rcases hxy' with heq | heq
        · rw [heq]; exact hXsub hx
        · rw [heq]; exact hXsub hy
  · dsimp only [c] at hij
    split_ifs at hij with hi hj
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hPnd).mp hij)
    · exfalso
      by_cases hi0 : i.val = 0
      · by_cases hjp : j.val = p
        · have : x = y := by
            rw [← hP0, ← hQ0]
            simpa [hi0, hjp] using hij
          exact hxy this
        · have hB := hQint (j.val - p) (by omega) (by omega)
          have : x ∈ B := by
            have h1 : P[i.val]'(by omega) = x := (getElem_eq_of_eq hi0).trans hP0
            rwa [← h1, hij]
          exact (Finset.mem_sdiff.mp (hB_sub this)).2 hx
      · have hA := hPint i.val (by omega) (by omega)
        by_cases hjp : j.val = p
        · have : y ∈ A := by
            have h1 : Q[j.val - p]'(by omega) = y := (getElem_eq_of_eq (by omega)).trans hQ0
            rwa [← h1, ← hij]
          exact (Finset.mem_sdiff.mp (hA_sub this)).2 hy
        · exact (hAB_disj _ hA _ (hQint (j.val - p) (by omega) (by omega))).1 hij
    · exfalso
      by_cases hj0 : j.val = 0
      · by_cases hip : i.val = p
        · have : y = x := by rw [← hQ0, ← hP0]; simpa [hip, hj0] using hij
          exact hxy this.symm
        · have hB := hQint (i.val - p) (by omega) (by omega)
          have : x ∈ B := by
            have h1 : P[j.val]'(by omega) = x := (getElem_eq_of_eq hj0).trans hP0
            rwa [← h1, ← hij]
          exact (Finset.mem_sdiff.mp (hB_sub this)).2 hx
      · have hA := hPint j.val (by omega) (by omega)
        by_cases hip : i.val = p
        · have : y ∈ A := by
            have h1 : Q[i.val - p]'(by omega) = y := (getElem_eq_of_eq (by omega)).trans hQ0
            rwa [← h1, hij]
          exact (Finset.mem_sdiff.mp (hA_sub this)).2 hy
        · exact (hAB_disj _ hA _ (hQint (i.val - p) (by omega) (by omega))).1 hij.symm
    · have := (List.Nodup.getElem_inj_iff hQnd).mp hij
      exact Fin.ext (by omega)
  · -- Exact adjacency characterization on `c`
    have hstep : ∀ k : Fin L, G.Adj (c k) (c ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro k
      by_cases hk1 : k.val + 1 < p
      · have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [c, show k.val < p by omega, ↓reduceDIte, hmod, hk1]
        exact hPadj k.val (by omega)
      · by_cases hkp : k.val + 1 = p
        · have hmod : (k.val + 1) % L = p := by rw [hkp, Nat.mod_eq_of_lt (by omega)]
          simp only [c, show k.val < p by omega, ↓reduceDIte, hmod, lt_irrefl, Nat.sub_self]
          rw [hQ0, ← hPlast]
          simpa [p, hkp] using hPadj k.val (by omega)
        · by_cases hkL : k.val + 1 < L
          · have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hkL
            simp only [c, show ¬ k.val < p by omega, show ¬ k.val + 1 < p by omega, ↓reduceDIte,
              hmod]
            have hidx : k.val + 1 - p = (k.val - p) + 1 := by omega
            simpa [hidx] using hQadj (k.val - p) (by omega)
          · have hkeq : k.val + 1 = L := by omega
            have hmod : (k.val + 1) % L = 0 := by rw [hkeq, Nat.mod_self]
            simp only [c, show ¬ k.val < p by omega, ↓reduceDIte, hmod, show 0 < p by omega]
            rw [hP0, ← hQlast]
            have hidx : k.val - p + 1 = Q.length - 1 := by omega
            simpa [hidx] using hQadj (k.val - p) (by omega)
    constructor
    · intro hadj_ij
      by_contra hnot_cyc
      push Not at hnot_cyc
      rcases hnot_cyc with ⟨h1, h2⟩
      have hne_ij : i ≠ j := fun h => G.loopless.irrefl _ (h ▸ hadj_ij)
      -- Both in `P` (including `p = y` as `P[p]`)?
      by_cases hiP : i.val ≤ p
      · by_cases hjP : j.val ≤ p
        · have hci : c i = P[i.val]'(by omega) := by
            dsimp only [c]; split_ifs with h; · rfl
            · have : i.val = p := by omega
              simp only [this, Nat.sub_self, hQ0, ← hPlast]; rfl
          have hcj : c j = P[j.val]'(by omega) := by
            dsimp only [c]; split_ifs with h; · rfl
            · have : j.val = p := by omega
              simp only [this, Nat.sub_self, hQ0, ← hPlast]; rfl
          rw [hci, hcj] at hadj_ij
          rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hgt
          · have hgap : i.val + 1 < j.val := by
              by_contra hg
              have heq : i.val + 1 = j.val := by omega
              exact h1 (by rw [heq, Nat.mod_eq_of_lt j.isLt])
            exact hPch ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hgap hadj_ij
          · have hgap : j.val + 1 < i.val := by
              by_contra hg
              have heq : j.val + 1 = i.val := by omega
              exact h2 (by rw [heq, Nat.mod_eq_of_lt i.isLt])
            exact hPch ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hgap (SimpleGraph.Adj.symm hadj_ij)
        · -- `i ≤ p`, `j > p` (so `c j ∈ B`)
          have hB := hQint (j.val - p) (by omega) (by omega)
          have hcj : c j = Q[j.val - p]'(by omega) := by
            simp only [c, show ¬ j.val < p by omega, ↓reduceDIte]
          rw [hcj] at hadj_ij
          by_cases hi0 : i.val = 0
          · -- `c i = x = Q[q]`, so `Q[j - p]` is adjacent to `Q[q]`
            have hci : c i = Q[q]'(by omega) := by
              simp only [c, hi0, show 0 < p by omega, ↓reduceDIte, hP0, ← hQlast]; rfl
            rw [hci] at hadj_ij
            have hgap : j.val - p + 1 < q := by
              by_contra hg
              have heq : j.val + 1 = L := by omega
              exact h2 (by rw [heq, Nat.mod_self, hi0])
            exact hQch ⟨j.val - p, by omega⟩ ⟨q, by omega⟩ hgap (SimpleGraph.Adj.symm hadj_ij)
          · by_cases hip : i.val = p
            · -- `c i = y = Q[0]`
              have hci : c i = Q[0]'(by omega) := by
                simp only [c, hip, lt_irrefl, ↓reduceDIte, Nat.sub_self]
              rw [hci] at hadj_ij
              have hgap : 0 + 1 < j.val - p := by
                by_contra hg
                have heq : i.val + 1 = j.val := by omega
                exact h1 (by rw [heq, Nat.mod_eq_of_lt j.isLt])
              exact hQch ⟨0, by omega⟩ ⟨j.val - p, by omega⟩ hgap hadj_ij
            · -- `0 < i < p`, so `c i ∈ A` and `c j ∈ B`!
              have hA := hPint i.val (by omega) (by omega)
              have hci : c i = P[i.val]'(by omega) := by
                simp only [c, show i.val < p by omega, ↓reduceDIte]
              rw [hci] at hadj_ij
              exact (hAB_disj _ hA _ hB).2 hadj_ij
      · -- `i > p` (so `c i ∈ B`)
        have hBi := hQint (i.val - p) (by omega) (by omega)
        have hci : c i = Q[i.val - p]'(by omega) := by
          simp only [c, show ¬ i.val < p by omega, ↓reduceDIte]
        by_cases hjP : j.val ≤ p
        · rw [hci] at hadj_ij
          by_cases hj0 : j.val = 0
          · have hcj : c j = Q[q]'(by omega) := by
              simp only [c, hj0, show 0 < p by omega, ↓reduceDIte, hP0, ← hQlast]; rfl
            rw [hcj] at hadj_ij
            have hgap : i.val - p + 1 < q := by
              by_contra hg
              have heq : i.val + 1 = L := by omega
              exact h1 (by rw [heq, Nat.mod_self, hj0])
            exact hQch ⟨i.val - p, by omega⟩ ⟨q, by omega⟩ hgap hadj_ij
          · by_cases hjp : j.val = p
            · have hcj : c j = Q[0]'(by omega) := by
                simp only [c, hjp, lt_irrefl, ↓reduceDIte, Nat.sub_self]
              rw [hcj] at hadj_ij
              have hgap : 0 + 1 < i.val - p := by
                by_contra hg
                have heq : j.val + 1 = i.val := by omega
                exact h2 (by rw [heq, Nat.mod_eq_of_lt i.isLt])
              exact hQch ⟨0, by omega⟩ ⟨i.val - p, by omega⟩ hgap (SimpleGraph.Adj.symm hadj_ij)
            · have hA := hPint j.val (by omega) (by omega)
              have hcj : c j = P[j.val]'(by omega) := by
                simp only [c, show j.val < p by omega, ↓reduceDIte]
              rw [hcj] at hadj_ij
              exact (hAB_disj _ hA _ hBi).2 (SimpleGraph.Adj.symm hadj_ij)
        · -- Both `i > p` and `j > p`
          have hcj : c j = Q[j.val - p]'(by omega) := by
            simp only [c, show ¬ j.val < p by omega, ↓reduceDIte]
          rw [hci, hcj] at hadj_ij
          rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hgt
          · have hgap : i.val - p + 1 < j.val - p := by
              by_contra hg
              have heq : i.val + 1 = j.val := by omega
              exact h1 (by rw [heq, Nat.mod_eq_of_lt j.isLt])
            exact hQch ⟨i.val - p, by omega⟩ ⟨j.val - p, by omega⟩ hgap hadj_ij
          · have hgap : j.val - p + 1 < i.val - p := by
              by_contra hg
              have heq : j.val + 1 = i.val := by omega
              exact h2 (by rw [heq, Nat.mod_eq_of_lt i.isLt])
            exact hQch ⟨j.val - p, by omega⟩ ⟨i.val - p, by omega⟩
              hgap (SimpleGraph.Adj.symm hadj_ij)
    · rintro (h1 | h2)
      · have hj_eq : j = ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
        rw [hj_eq]; exact hstep i
      · have hi_eq : i = ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
        rw [hi_eq]; exact SimpleGraph.Adj.symm (hstep j)

/-- **Strong Dirac Theorem**: Every finite chordal graph `G[S]` is either a clique or has two
non-adjacent simplicial vertices. -/
public theorem strong_dirac (G : SimpleGraph Var) :
    ∀ (n : ℕ) (S : Finset Var), S.card ≤ n → IsChordalOn G S →
      IsCliqueOn G S ∨
      ∃ u v, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        IsSimplicialIn G S u ∧ IsSimplicialIn G S v := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard _
    left; intro x hx; have := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [this] at hx; cases hx
  | succ n ih =>
    intro S hcard hch
    by_cases hclq : IsCliqueOn G S
    · exact Or.inl hclq
    · right
      -- Pick non-adjacent `a, b ∈ S`
      have hex_nab : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
        unfold IsCliqueOn at hclq; push Not at hclq; exact hclq
      rcases hex_nab with ⟨a, ha, b, hb, hab, hnab⟩
      -- Pick a minimum-cardinality `a`-`b` separator `X ⊆ S \ {a, b}`
      let isSep : Finset Var → Prop := fun X =>
        X ⊆ S ∧ a ∉ X ∧ b ∉ X ∧ ¬ ReachIn G (S \ X) a b
      have hsep_all : isSep ((S.erase a).erase b) := by
        refine ⟨fun u hu => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu),
          fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl,
          fun h => (Finset.mem_erase.mp h).1 rfl, ?_⟩
        rintro ⟨l, hne, h0, hl, hU, hadj⟩
        have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
        have hlen2 : 2 ≤ l.length := by
          by_contra hlt
          have h1 : l.length = 1 := by omega
          exact hab (h0.symm.trans (by simpa [h1] using hl))
        have hmem1 : l[1]'(by omega) ∈ S \ ((S.erase a).erase b) := hU _ (List.getElem_mem _)
        have h1_ab : l[1]'(by omega) = a ∨ l[1]'(by omega) = b := by
          rcases Finset.mem_sdiff.mp hmem1 with ⟨h1S, h1n⟩
          by_cases h1b : l[1]'(by omega) = b
          · exact Or.inr h1b
          · by_cases h1a : l[1]'(by omega) = a
            · exact Or.inl h1a
            · exfalso; exact h1n (Finset.mem_erase.mpr ⟨h1b, Finset.mem_erase.mpr ⟨h1a, h1S⟩⟩)
        have h01 : G.Adj a (l[1]'(by omega)) := by rw [← h0]; exact hadj 0 (by omega)
        rcases h1_ab with h1a | h1b
        · exact G.loopless.irrefl a (h1a ▸ h01)
        · exact hnab (h1b ▸ h01)
      have hex_k : ∃ k, ∃ X, X.card = k ∧ isSep X := ⟨_, _, rfl, hsep_all⟩
      let k := Nat.find hex_k
      rcases Nat.find_spec hex_k with ⟨X, hXcard, hXsub, haX, hbX, hXsep⟩
      have hXmin : ∀ X' ⊂ X, ReachIn G (S \ X') a b := by
        intro X' hss
        by_contra hnr
        have hsub' : X' ⊆ X := hss.1
        have hlt' : X'.card < k := by
          change X'.card < Nat.find hex_k; rw [← hXcard]; exact Finset.card_lt_card hss
        exact Nat.find_min hex_k hlt' ⟨X', rfl, hsub'.trans hXsub,
          fun h => haX (hsub' h), fun h => hbX (hsub' h), hnr⟩
      have hXclq : IsCliqueOn G X :=
        minimal_separator_isClique hch ha hb hab hnab hXsub haX hbX hXsep hXmin
      -- Components `A` of `a` and `B` of `b` in `S \ X`
      let A : Finset Var := S.filter fun u => u ∉ X ∧ ReachIn G (S \ X) a u
      let B : Finset Var := S.filter fun u => u ∉ X ∧ ReachIn G (S \ X) b u
      have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, haX, [a],
        isListPath_singleton G (Finset.mem_sdiff.mpr ⟨ha, haX⟩)⟩
      have hbB : b ∈ B := Finset.mem_filter.mpr ⟨hb, hbX, [b],
        isListPath_singleton G (Finset.mem_sdiff.mpr ⟨hb, hbX⟩)⟩
      have hA_closed : ∀ u ∈ A, ∀ w ∈ S, G.Adj u w → w ∈ A ∪ X := by
        intro u hu w hw hadj
        by_cases hwX : w ∈ X
        · exact Finset.mem_union_right _ hwX
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwX, ?_⟩)
          have huSX : u ∈ S \ X :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
          have hwSX : w ∈ S \ X := Finset.mem_sdiff.mpr ⟨hw, hwX⟩
          exact reachIn_trans (Finset.mem_filter.mp hu).2.2
            ⟨[u, w], isListPath_pair G huSX hwSX hadj⟩
      have hB_closed : ∀ u ∈ B, ∀ w ∈ S, G.Adj u w → w ∈ B ∪ X := by
        intro u hu w hw hadj
        by_cases hwX : w ∈ X
        · exact Finset.mem_union_right _ hwX
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwX, ?_⟩)
          have huSX : u ∈ S \ X :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
          have hwSX : w ∈ S \ X := Finset.mem_sdiff.mpr ⟨hw, hwX⟩
          exact reachIn_trans (Finset.mem_filter.mp hu).2.2
            ⟨[u, w], isListPath_pair G huSX hwSX hadj⟩
      have hAX_sub : A ∪ X ⊆ S :=
        Finset.union_subset (fun _ hu => (Finset.mem_filter.mp hu).1) hXsub
      have hBX_sub : B ∪ X ⊆ S :=
        Finset.union_subset (fun _ hu => (Finset.mem_filter.mp hu).1) hXsub
      have hb_not_AX : b ∉ A ∪ X := by
        intro h; rcases Finset.mem_union.mp h with hA | hX
        · exact hXsep (Finset.mem_filter.mp hA).2.2
        · exact hbX hX
      have ha_not_BX : a ∉ B ∪ X := by
        intro h; rcases Finset.mem_union.mp h with hB | hX
        · exact hXsep (reachIn_symm (Finset.mem_filter.mp hB).2.2)
        · exact haX hX
      have hAX_card : (A ∪ X).card ≤ n := by
        have hss : A ∪ X ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hAX_sub, fun h => hb_not_AX (h ▸ hb)⟩
        have := Finset.card_lt_card hss; omega
      have hBX_card : (B ∪ X).card ≤ n := by
        have hss : B ∪ X ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hBX_sub, fun h => ha_not_BX (h ▸ ha)⟩
        have := Finset.card_lt_card hss; omega
      have hch_sub : ∀ T ⊆ S, IsChordalOn G T := fun T hT l hl c ⟨hcT, hinj, hadj⟩ =>
        hch l hl c ⟨fun i => hT (hcT i), hinj, hadj⟩
      -- Extract a simplicial vertex `uA ∈ A`
      have hex_uA : ∃ u ∈ A, IsSimplicialIn G S u := by
        rcases ih (A ∪ X) hAX_card (hch_sub _ hAX_sub) with
          hcl | ⟨u₁, u₂, hu₁, hu₂, hne, hna, hs₁, hs₂⟩
        · refine ⟨a, haA, ha, fun x hx y hy hxy hax hay =>
            hcl x (hA_closed a haA x hx hax) y (hA_closed a haA y hy hay) hxy⟩
        · have hor : u₁ ∈ A ∨ u₂ ∈ A := by
            by_contra hno; push Not at hno
            have hu₁X : u₁ ∈ X := (Finset.mem_union.mp hu₁).resolve_left hno.1
            have hu₂X : u₂ ∈ X := (Finset.mem_union.mp hu₂).resolve_left hno.2
            exact hna (hXclq u₁ hu₁X u₂ hu₂X hne)
          rcases hor with hu₁A | hu₂A
          · exact ⟨u₁, hu₁A, hAX_sub hu₁, fun x hx y hy hxy h1 h2 =>
              hs₁.2 x (hA_closed u₁ hu₁A x hx h1) y (hA_closed u₁ hu₁A y hy h2) hxy h1 h2⟩
          · exact ⟨u₂, hu₂A, hAX_sub hu₂, fun x hx y hy hxy h1 h2 =>
              hs₂.2 x (hA_closed u₂ hu₂A x hx h1) y (hA_closed u₂ hu₂A y hy h2) hxy h1 h2⟩
      -- Extract a simplicial vertex `vB ∈ B`
      have hex_vB : ∃ v ∈ B, IsSimplicialIn G S v := by
        rcases ih (B ∪ X) hBX_card (hch_sub _ hBX_sub) with
          hcl | ⟨v₁, v₂, hv₁, hv₂, hne, hna, hs₁, hs₂⟩
        · refine ⟨b, hbB, hb, fun x hx y hy hxy hbx hby =>
            hcl x (hB_closed b hbB x hx hbx) y (hB_closed b hbB y hy hby) hxy⟩
        · have hor : v₁ ∈ B ∨ v₂ ∈ B := by
            by_contra hno; push Not at hno
            have hv₁X : v₁ ∈ X := (Finset.mem_union.mp hv₁).resolve_left hno.1
            have hv₂X : v₂ ∈ X := (Finset.mem_union.mp hv₂).resolve_left hno.2
            exact hna (hXclq v₁ hv₁X v₂ hv₂X hne)
          rcases hor with hv₁B | hv₂B
          · exact ⟨v₁, hv₁B, hBX_sub hv₁, fun x hx y hy hxy h1 h2 =>
              hs₁.2 x (hB_closed v₁ hv₁B x hx h1) y (hB_closed v₁ hv₁B y hy h2) hxy h1 h2⟩
          · exact ⟨v₂, hv₂B, hBX_sub hv₂, fun x hx y hy hxy h1 h2 =>
              hs₂.2 x (hB_closed v₂ hv₂B x hx h1) y (hB_closed v₂ hv₂B y hy h2) hxy h1 h2⟩
      rcases hex_uA with ⟨u, huA, hsu⟩
      rcases hex_vB with ⟨v, hvB, hsv⟩
      have huv_disj : u ≠ v ∧ ¬ G.Adj u v := by
        have huR := (Finset.mem_filter.mp huA).2.2
        have hvR := (Finset.mem_filter.mp hvB).2.2
        have huSX : u ∈ S \ X := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp huA).1,
          (Finset.mem_filter.mp huA).2.1⟩
        have hvSX : v ∈ S \ X := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hvB).1,
          (Finset.mem_filter.mp hvB).2.1⟩
        exact ⟨fun h => hXsep (reachIn_trans huR (h ▸ reachIn_symm hvR)),
          fun hadj => hXsep (reachIn_trans huR (reachIn_trans ⟨[u, v],
            isListPath_pair G huSX hvSX hadj⟩ (reachIn_symm hvR)))⟩
      exact ⟨u, v, (Finset.mem_filter.mp huA).1, (Finset.mem_filter.mp hvB).1,
        huv_disj.1, huv_disj.2, hsu, hsv⟩

public theorem primalGraph_adj {n : ℕ} (B : Fin n → Finset Var) (x y : Var) :
    (primalGraph B).Adj x y ↔ x ≠ y ∧ ∃ i : Fin n, x ∈ B i ∧ y ∈ B i := Iff.rfl
public theorem bagVerts_eq {n : ℕ} (B : Fin n → Finset Var) :
    bagVerts B = Finset.univ.biUnion B := rfl
public theorem isChordalOn_iff (G : SimpleGraph Var) (S : Finset Var) :
    IsChordalOn G S ↔
      ∀ (l : ℕ) (hl : 4 ≤ l) (c : Fin l → Var), ¬ IsInducedCycleOn G S l hl c := Iff.rfl

end PrimalAndDirac


end

end Papers.arxiv_2310_04118
