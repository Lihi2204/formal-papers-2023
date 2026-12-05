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


public import Papers.arxiv_2310_04118.ChordalDirac

import Mathlib.Tactic.Linarith

/-!
# Hypergraph Dichotomy for Acyclic & Free-Connex CQs (BFMY & Bagan–Durand–Grandjean)

1. **BFMY Acyclicity Dichotomy (`not_acyclic_dichotomy`)**: Every non-α-acyclic hypergraph
   contains either an induced chordless cycle of length `ℓ ≥ 4` or a minimal uncovered clique `K`
   of size `|K| ≥ 3`.
2. **Bagan–Durand–Grandjean Free-Path Lemma (`acyclic_not_freeConnex_has_freePath`)**: Every
   acyclic, non-free-connex CQ contains a free-path `w = [w₀, ..., w_{L-1}]` (`L ≥ 3`)
   between two non-co-occurring free variables `w₀, w_{L-1}` through bound variables.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 2. BFMY Acyclicity Dichotomy (`not_acyclic_dichotomy`) -/

section BFMY

/-- A minimal uncovered clique `K` of a bag family `B`: `|K| ≥ 3`, `K` is a clique in
`primalGraph B`, no bag contains `K`, and every proper subset of `K` is contained in some bag. -/
@[expose] public def IsMinUncoveredClique {n : ℕ} (B : Fin n → Finset Var)
    (K : Finset Var) : Prop :=
  3 ≤ K.card ∧
  IsCliqueOn (primalGraph B) K ∧
  (∀ i : Fin n, ¬ K ⊆ B i) ∧
  ∀ K' ⊂ K, ∃ i : Fin n, K' ⊆ B i

/-- Conformality: every clique in `primalGraph B` (inside `bagVerts B`) is contained in some bag. -/
private def IsConformal {n : ℕ} (B : Fin n → Finset Var) : Prop :=
  ∀ K : Finset Var, K ⊆ bagVerts B → IsCliqueOn (primalGraph B) K → ∃ i : Fin n, K ⊆ B i

/-- **BFMY Sufficiency**: if `B : Fin n → Finset Var` (`n ≥ 1`) has a chordal primal graph and is
conformal, then `B` admits a join tree! -/
private theorem chordal_conformal_has_joinTree :
    ∀ (m : ℕ) {n : ℕ}, 0 < n → ∀ (B : Fin n → Finset Var),
      (bagVerts B).card + n ≤ m →
      IsChordalOn (primalGraph B) (bagVerts B) →
      IsConformal B →
      ∃ T : SimpleGraph (Fin n), IsJoinTreeOn B T := by
  classical
  intro m
  induction m with
  | zero => intro n hn _ hm; omega
  | succ m ih =>
    intro n hn B hm hch hconf
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨⊥, ⟨⟨fun u v => by
          have : u = v := Subsingleton.elim u v; subst this; exact SimpleGraph.Reachable.refl u⟩,
        fun _ p hp => by
          cases p with
          | nil => exact hp.ne_nil rfl
          | cons h _ => exact h⟩,
        fun z i j hi _ => by
          have : i = j := Subsingleton.elim i j; subst this
          exact ⟨.nil, fun u hu => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu; exact hi⟩⟩
    · -- Case 1: some bag `B i` is contained in another bag `B j` (`i ≠ j`)
      by_cases hsub : ∃ i j : Fin n, i ≠ j ∧ B i ⊆ B j
      · rcases hsub with ⟨i, j, hij, hBij⟩
        let V' := { u : Fin n // u ≠ i }
        have hcardV' : Fintype.card V' = n - 1 := by
          simp [V', Fintype.card_subtype_compl]
        let e : Fin (n - 1) ≃ V' := (Fintype.equivFinOfCardEq hcardV').symm
        let B' : Fin (n - 1) → Finset Var := fun k => B (e k).1
        have hverts_eq : bagVerts B' = bagVerts B := by
          ext v; simp only [bagVerts_eq, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk⟩; exact ⟨(e k).1, hk⟩
          · rintro ⟨u, hu⟩
            by_cases hui : u = i
            · subst hui; exact ⟨e.symm ⟨j, hij.symm⟩, by simpa [B'] using hBij hu⟩
            · exact ⟨e.symm ⟨u, hui⟩, by simpa [B'] using hu⟩
        have hprimal_eq : primalGraph B' = primalGraph B := by
          ext x y; simp only [primalGraph_adj]
          constructor
          · rintro ⟨hne, k, hx, hy⟩; exact ⟨hne, (e k).1, hx, hy⟩
          · rintro ⟨hne, u, hx, hy⟩
            by_cases hui : u = i
            · subst hui
              exact ⟨hne, e.symm ⟨j, hij.symm⟩, by simpa [B'] using hBij hx,
                by simpa [B'] using hBij hy⟩
            · exact ⟨hne, e.symm ⟨u, hui⟩, by simpa [B'] using hx, by simpa [B'] using hy⟩
        have hch' : IsChordalOn (primalGraph B') (bagVerts B') := by
          rwa [hprimal_eq, hverts_eq]
        have hconf' : IsConformal B' := by
          intro K hKv hKcl
          rw [hverts_eq] at hKv; rw [hprimal_eq] at hKcl
          rcases hconf K hKv hKcl with ⟨u, hu⟩
          by_cases hui : u = i
          · subst hui; exact ⟨e.symm ⟨j, hij.symm⟩, by simpa [B'] using hu.trans hBij⟩
          · exact ⟨e.symm ⟨u, hui⟩, by simpa [B'] using hu⟩
        rcases ih (by omega) B' (by rw [hverts_eq]; omega) hch' hconf' with ⟨T', hT'⟩
        -- Attach leaf `i` to `j` via `addLeafGraph_isJoinTreeOn`
        let eOpt : Option (Fin (n - 1)) ≃ Fin n :=
          { toFun := fun o => match o with | none => i | some k => (e k).1
            invFun := fun u => if h : u = i then none else some (e.symm ⟨u, h⟩)
            left_inv := fun o => by
              cases o with
              | none => simp
              | some k => simp [(e k).2]
            right_inv := fun u => by
              by_cases h : u = i <;> simp [h] }
        let Bopt : Option (Fin (n - 1)) → Finset Var := fun o => B (eOpt o)
        have hTopt := addLeafGraph_isJoinTreeOn (bags := B') (G := T') hT'
          (e.symm ⟨j, hij.symm⟩) (B i) (fun z hz _ => by simpa [B'] using hBij hz)
        have hBopt_eq : Option.elim' (B i) B' = Bopt := by
          funext o; cases o <;> rfl
        rw [hBopt_eq] at hTopt
        refine ⟨(addLeafGraph T' (e.symm ⟨j, hij.symm⟩)).map eOpt.toEmbedding, ?_⟩
        have hmap := hTopt.mapEquiv eOpt
        convert hmap using 1; funext u; simp [Bopt]
      · -- Case 2: bags are pairwise incomparable (`∀ i ≠ j, ¬ B i ⊆ B j`)
        push Not at hsub
        have hVne : (bagVerts B).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hi0 : B ⟨0, hn⟩ = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx
            have : x ∈ bagVerts B := Finset.mem_biUnion.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, hx⟩
            rw [hempty] at this; cases this
          have h1 : (⟨0, hn⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by cases h
          exact hsub _ _ h1 (by rw [hi0]; exact Finset.empty_subset _)
        -- Pick a simplicial vertex `v ∈ bagVerts B` via `strong_dirac`
        have hex_simp : ∃ v, IsSimplicialIn (primalGraph B) (bagVerts B) v := by
          rcases strong_dirac (primalGraph B) (bagVerts B).card (bagVerts B) le_rfl hch with
            hcl | ⟨u, _, _, _, _, _, hsu, _⟩
          · rcases hVne with ⟨v, hv⟩
            exact ⟨v, hv, fun x hx y hy hxy _ _ => hcl x hx y hy hxy⟩
          · exact ⟨u, hsu⟩
        rcases hex_simp with ⟨v, hvV, hv_simp⟩
        let Nv : Finset Var := (bagVerts B).filter fun u => u = v ∨ (primalGraph B).Adj v u
        have hNv_clq : IsCliqueOn (primalGraph B) Nv := by
          intro x hx y hy hxy
          rcases Finset.mem_filter.mp hx with ⟨hxV, rfl | hxv⟩ <;>
          rcases Finset.mem_filter.mp hy with ⟨hyV, rfl | hyv⟩
          · exact absurd rfl hxy
          · exact hyv
          · exact SimpleGraph.Adj.symm hxv
          · exact hv_simp x hxV y hyV hxy hxv hyv
        have hNv_sub : Nv ⊆ bagVerts B := Finset.filter_subset _ _
        rcases hconf Nv hNv_sub hNv_clq with ⟨i₀, hi₀⟩
        -- `i₀` is the UNIQUE bag containing `v`!
        have hv_uniq : ∀ j : Fin n, v ∈ B j → j = i₀ := by
          intro j hvj
          by_contra hne
          apply hsub j i₀ hne
          intro u huj
          apply hi₀
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, huj⟩, ?_⟩
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨Ne.symm huv, j, hvj, huj⟩
        -- Erase `v` from all bags (`B' k := (B k).erase v`)
        let B' : Fin n → Finset Var := fun k => (B k).erase v
        have hV'_eq : bagVerts B' = (bagVerts B).erase v := by
          ext u; simp only [bagVerts_eq, B', Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_erase]
          constructor
          · rintro ⟨k, hne, hk⟩; exact ⟨hne, k, hk⟩
          · rintro ⟨hne, k, hk⟩; exact ⟨k, hne, hk⟩
        have hV'_card : (bagVerts B').card + n ≤ m := by
          rw [hV'_eq, Finset.card_erase_of_mem hvV]
          have : 0 < (bagVerts B).card := Finset.card_pos.mpr ⟨v, hvV⟩
          omega
        have hadj' : ∀ x ∈ bagVerts B', ∀ y ∈ bagVerts B',
            (primalGraph B').Adj x y ↔ (primalGraph B).Adj x y := by
          intro x hx y hy
          rw [hV'_eq] at hx hy
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
          simp [primalGraph_adj, B', hxv, hyv]
        have hch' : IsChordalOn (primalGraph B') (bagVerts B') := by
          intro l hl c ⟨hcV, hinj, hadj⟩
          apply hch l hl c
          refine ⟨fun k => Finset.mem_of_mem_erase (hV'_eq ▸ hcV k), hinj, fun i j => ?_⟩
          rw [← hadj' _ (hcV i) _ (hcV j)]; exact hadj i j
        have hconf' : IsConformal B' := by
          intro K hKV hKcl
          have hKv : v ∉ K := fun hvK => (Finset.mem_erase.mp (hV'_eq ▸ hKV hvK)).1 rfl
          have hKcl0 : IsCliqueOn (primalGraph B) K := fun x hx y hy hxy =>
            (hadj' x (hKV hx) y (hKV hy)).mp (hKcl x hx y hy hxy)
          rcases hconf K (fun u hu => Finset.mem_of_mem_erase (hV'_eq ▸ hKV hu)) hKcl0 with ⟨j, hj⟩
          exact ⟨j, fun u hu => Finset.mem_erase.mpr ⟨fun h => hKv (h ▸ hu), hj hu⟩⟩
        rcases ih hn B' hV'_card hch' hconf' with ⟨T, hT⟩
        refine ⟨T, hT.1, fun z i j hi hj => ?_⟩
        by_cases hzv : z = v
        · subst hzv
          have hi_eq := hv_uniq i hi; have hj_eq := hv_uniq j hj
          subst hi_eq; subst hj_eq
          exact ⟨.nil, fun u hu => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu; exact hi⟩
        · rcases hT.2 z i j (Finset.mem_erase.mpr ⟨hzv, hi⟩) (Finset.mem_erase.mpr ⟨hzv, hj⟩) with
            ⟨p, hp⟩
          exact ⟨p, fun u hu => Finset.mem_of_mem_erase (hp u hu)⟩

/-- **BFMY Acyclicity Dichotomy**: Every non-acyclic CQ `Q` contains either an induced chordless
cycle of length `≥ 4` or a minimal uncovered clique `K` of size `|K| ≥ 3` in its bag hypergraph. -/
public theorem not_acyclic_dichotomy {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (hnot : ¬ Q.IsAcyclic) :
    let B : Fin Q.atoms.length → Finset Var := fun i => (Q.atoms[i]).vars
    (∃ (l : ℕ) (hl : 4 ≤ l) (c : Fin l → Var),
      IsInducedCycleOn (primalGraph B) (bagVerts B) l hl c) ∨
    (∃ K : Finset Var, K ⊆ bagVerts B ∧ IsMinUncoveredClique B K) := by
  classical
  intro B
  by_cases hch : IsChordalOn (primalGraph B) (bagVerts B)
  · right
    have hnot_conf : ¬ IsConformal B := fun hconf => by
      have hn : 0 < Q.atoms.length := List.length_pos_of_ne_nil Q.atoms_nonempty
      rcases chordal_conformal_has_joinTree ((bagVerts B).card + Q.atoms.length) hn B le_rfl
          hch hconf with ⟨T, hT⟩
      exact hnot ⟨T, isJoinTreeOn_iff_cq.mp hT⟩
    unfold IsConformal at hnot_conf; push Not at hnot_conf
    have hex_k : ∃ k, ∃ K : Finset Var, K.card = k ∧ K ⊆ bagVerts B ∧
        IsCliqueOn (primalGraph B) K ∧ ∀ i, ¬ K ⊆ B i :=
      let ⟨K, hKv, hKcl, hKno⟩ := hnot_conf; ⟨K.card, K, rfl, hKv, hKcl, hKno⟩
    let k := Nat.find hex_k
    rcases Nat.find_spec hex_k with ⟨K, hKcard, hKv, hKcl, hKno⟩
    have hKmin : ∀ K' ⊂ K, ∃ i, K' ⊆ B i := by
      intro K' hss
      by_contra hno; push Not at hno
      have hlt : K'.card < Nat.find hex_k := by rw [← hKcard]; exact Finset.card_lt_card hss
      exact Nat.find_min hex_k hlt ⟨K', rfl, hss.1.trans hKv,
        fun x hx y hy hxy => hKcl x (hss.1 hx) y (hss.1 hy) hxy, hno⟩
    have hK3 : 3 ≤ K.card := by
      by_contra hlt
      have hle2 : K.card ≤ 2 := by omega
      rcases Nat.eq_zero_or_pos K.card with h0 | hpos
      · have hKe : K = ∅ := Finset.card_eq_zero.mp h0
        have hn : 0 < Q.atoms.length := List.length_pos_of_ne_nil Q.atoms_nonempty
        exact hKno ⟨0, hn⟩ (hKe ▸ Finset.empty_subset _)
      · by_cases h1 : K.card = 1
        · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
          have hxV : x ∈ bagVerts B := hKv (Finset.mem_singleton_self x)
          rcases Finset.mem_biUnion.mp hxV with ⟨i, _, hxi⟩
          exact hKno i (Finset.singleton_subset_iff.mpr hxi)
        · have h2 : K.card = 2 := by omega
          rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, rfl⟩
          rcases (hKcl x (by simp) y (by simp) hxy).2 with ⟨i, hxi, hyi⟩
          exact hKno i (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption)
    exact ⟨K, hKv, hK3, hKcl, hKno, hKmin⟩
  · left
    rw [isChordalOn_iff] at hch; push Not at hch; exact hch

end BFMY

/-! ## 3. Helly Property & Bagan–Durand–Grandjean Free-Path Lemma -/

section FreePath

/-- In any join tree `T`, every vertex on the unique path between `u` and `v` contains every
variable shared by `B u` and `B v`. -/
private theorem joinTree_var_on_treePath {V : Type*} {B : V → Finset Var} {T : SimpleGraph V}
    (hT : IsJoinTreeOn B T) {u v m : V} {x : Var} (hu : x ∈ B u) (hv : x ∈ B v)
    (hm : m ∈ (treePath hT.1 u v).1.support) : x ∈ B m := by
  classical
  rcases hT.2 x u v hu hv with ⟨p, hp⟩
  have heq : treePath hT.1 u v = p.toPath := (treePath_unique hT.1 p.toPath).symm
  rw [heq] at hm
  exact hp m (SimpleGraph.Walk.support_toPath_subset_support _ hm)

/-- Helly property for subtrees of a finite tree: if `S` is a finite nonempty set of variables
whose pairwise occurrences intersect in bags of a join tree `T`, then some single bag contains
all of `S`. -/
private theorem joinTree_clique_in_bag {V : Type*} {B : V → Finset Var} {T : SimpleGraph V}
    (hT : IsJoinTreeOn B T) :
    ∀ (n : ℕ) (S : Finset Var), S.card ≤ n → S.Nonempty →
      (∀ x ∈ S, ∃ v : V, x ∈ B v) →
      (∀ x ∈ S, ∀ y ∈ S, ∃ v : V, x ∈ B v ∧ y ∈ B v) →
      ∃ v : V, S ⊆ B v := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard hSne _ _
    have := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact absurd this (Finset.nonempty_iff_ne_empty.mp hSne)
  | succ n ih =>
    intro S hcard hSne hocc hpair
    by_cases hle2 : S.card ≤ 2
    · by_cases h1 : S.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
        rcases hocc a (Finset.mem_singleton_self a) with ⟨v, hv⟩
        exact ⟨v, Finset.singleton_subset_iff.mpr hv⟩
      · have hpos : 0 < S.card := Finset.card_pos.mpr hSne
        have h2 : S.card = 2 := by omega
        rcases Finset.card_eq_two.mp h2 with ⟨a, b, _, rfl⟩
        rcases hpair a (by simp) b (by simp) with ⟨v, hav, hbv⟩
        exact ⟨v, by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption⟩
    · have hge3 : 3 ≤ S.card := by omega
      rcases hSne with ⟨a, ha⟩
      have hSa_card : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      rcases Finset.card_pos.mp (show 0 < (S.erase a).card by omega) with ⟨b, hb'⟩
      have hba : b ≠ a := (Finset.mem_erase.mp hb').1
      have hb : b ∈ S := (Finset.mem_erase.mp hb').2
      have hSab_card : 1 ≤ ((S.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem hb']; omega
      rcases Finset.card_pos.mp (show 0 < ((S.erase a).erase b).card by omega) with ⟨c, hc'⟩
      have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
      have hc : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
      have hErase : ∀ u ∈ S, ∃ v : V, S.erase u ⊆ B v := fun u hu =>
        ih (S.erase u) (by rw [Finset.card_erase_of_mem hu]; omega)
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega))
          (fun x hx => hocc x (Finset.mem_of_mem_erase hx))
          (fun x hx y hy => hpair x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      rcases hErase a ha with ⟨v₁, hv₁⟩
      rcases hErase b hb with ⟨v₂, hv₂⟩
      rcases hErase c hc with ⟨v₃, hv₃⟩
      rcases tree_median hT.1 v₁ v₂ v₃ with ⟨m, hm12, hm13, hm23⟩
      refine ⟨m, fun x hx => ?_⟩
      by_cases hxa : x = a
      · subst hxa
        exact joinTree_var_on_treePath hT
          (hv₂ (Finset.mem_erase.mpr ⟨hba.symm, ha⟩))
          (hv₃ (Finset.mem_erase.mpr ⟨hca.symm, ha⟩)) hm23
      · by_cases hxb : x = b
        · subst hxb
          exact joinTree_var_on_treePath hT
            (hv₁ (Finset.mem_erase.mpr ⟨hba, hb⟩))
            (hv₃ (Finset.mem_erase.mpr ⟨hcb.symm, hb⟩)) hm13
        · exact joinTree_var_on_treePath hT
            (hv₁ (Finset.mem_erase.mpr ⟨hxa, hx⟩))
            (hv₂ (Finset.mem_erase.mpr ⟨hxb, hx⟩)) hm12

/-- A **free-path** in the bag hypergraph `B` with respect to free-variable set `F`: a simple path
`w = [w₀, w₁, ..., w_{L-1}]` (`L ≥ 3`) in `primalGraph B` whose endpoints `w₀ ≠ w_{L-1}` are
non-adjacent members of `F` and whose interior vertices all lie outside `F`. -/
@[expose] public def IsFreePath {n : ℕ} (B : Fin n → Finset Var) (F : Finset Var)
    (w : List Var) : Prop :=
  ∃ hlen : 3 ≤ w.length,
    w.Nodup ∧
    w[0]'(by omega) ∈ F ∧
    w[w.length - 1]'(by omega) ∈ F ∧
    w[0]'(by omega) ≠ w[w.length - 1]'(by omega) ∧
    ¬ (primalGraph B).Adj (w[0]'(by omega)) (w[w.length - 1]'(by omega)) ∧
    (∀ k (hk : k < w.length), 0 < k → k < w.length - 1 → w[k] ∉ F) ∧
    (∀ k (hk : k + 1 < w.length), (primalGraph B).Adj w[k] w[k + 1])

/-- Helper: lift a walk along a subgraph inclusion `H ≤ G`. -/
private def walkLift {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {u v : V}, H.Walk u v → G.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons h rest => .cons (hle h) (walkLift hle rest)

private theorem walkLift_support {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {u v : V} (p : H.Walk u v), (walkLift hle p).support = p.support
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [walkLift, walkLift_support hle rest]

private theorem walkLift_edges {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {u v : V} (p : H.Walk u v), (walkLift hle p).edges = p.edges
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [walkLift, walkLift_edges hle rest]

private theorem walkLift_isPath {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {u v : V} {p : H.Walk u v} (hp : p.IsPath) : (walkLift hle p).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, walkLift_support]
  exact hp.support_nodup

/-- Helper: if a `G`-walk `p` stays inside a subset where every step is an `H`-edge, we can
unlift `p` to an `H`-walk with the same support. -/
private theorem walk_exists_sub {V : Type*} {H G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v),
      (∀ (a b : V), G.Adj a b → a ∈ p.support → b ∈ p.support →
        (∀ s : H.Walk u v, s.support = p.support → True) → H.Adj a b) →
      ∃ q : H.Walk u v, q.support = p.support
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | u, _, .cons (v := w) huw rest, h => by
    have h1 : H.Adj u w := h u w huw (by simp) (by simp) (fun _ _ => trivial)
    rcases walk_exists_sub rest (fun a b hab ha hb _ =>
      h a b hab (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) (fun _ _ => trivial)) with
      ⟨q, hq⟩
    exact ⟨.cons h1 q, by simp [hq]⟩

/-- Helper: lift a walk along an injective graph homomorphism `f : Fin n → Fin (n + 1)`. -/
private def walkMap {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : V → W) (hf : ∀ {a b}, H.Adj a b → G.Adj (f a) (f b)) :
    ∀ {u v : V}, H.Walk u v → G.Walk (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .cons h rest => .cons (hf h) (walkMap f hf rest)

private theorem walkMap_support {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : V → W) (hf : ∀ {a b}, H.Adj a b → G.Adj (f a) (f b)) :
    ∀ {u v : V} (p : H.Walk u v), (walkMap f hf p).support = p.support.map f
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [walkMap, walkMap_support f hf rest]

/-- Given a `T`-path `p` from `w ∉ C` to `u ∈ C`, find the first vertex `r ∈ C` on `p` with
prefix path `q` from `w` to `r` whose support is contained in `p.support` and whose vertices
strictly before `r` all lie outside `C`. -/
private theorem first_entry_in_set' {V : Type*} {T : SimpleGraph V} (C : Finset V) :
    ∀ {w u : V} (p : T.Walk w u), p.IsPath → w ∉ C → u ∈ C →
      ∃ (r : V) (q : T.Walk w r), r ∈ C ∧ q.IsPath ∧
        (∀ z ∈ q.support, z ∈ p.support) ∧
        (∀ z ∈ q.support, z ≠ r → z ∉ C)
  | _, _, .nil, _, hw, hu => absurd hu hw
  | w, u, .cons (v := next) hwn rest, hp, hw, hu => by
    classical
    by_cases hnext : next ∈ C
    · refine ⟨next, .cons hwn .nil, hnext, ?_, fun z hz => ?_, fun z hz hzr => ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]; simp [T.ne_of_adj hwn]
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact SimpleGraph.Walk.start_mem_support _
        · exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hw
        · exact absurd rfl hzr
    · rcases first_entry_in_set' C rest hp.of_cons hnext hu with ⟨r, q, hrC, hqP, hqSub, hqOut⟩
      have hwq : w ∉ q.support := fun hw_mem =>
        (List.nodup_cons.mp hp.support_nodup).1 (hqSub w hw_mem)
      exact ⟨r, .cons hwn q, hrC, hqP.cons hwq,
        fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hqSub z hz'),
        fun z hz hzr => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hw
          · exact hqOut z hz' hzr⟩

/-- Helper: appending two paths that intersect ONLY at the junction vertex produces a path. -/
private theorem walk_append_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {a b c : V} (p : G.Walk a b) (q : G.Walk b c),
      p.IsPath → q.IsPath →
      (∀ z ∈ p.support, z ∈ q.support → z = b) →
      (p.append q).IsPath
  | _, _, _, .nil, q, _, hq, _ => hq
  | a, b, c, .cons (v := next) han rest, q, hp, hq, hinter => by
    have hrest : (rest.append q).IsPath :=
      walk_append_isPath rest q hp.of_cons hq
        (fun z hz1 hz2 => hinter z (List.mem_cons_of_mem _ hz1) hz2)
    have ha_not : a ∉ (rest.append q).support := by
      intro hmem
      rcases (SimpleGraph.Walk.mem_support_append_iff rest q).mp hmem with h1 | h2
      · exact (List.nodup_cons.mp hp.support_nodup).1 h1
      · have hab : a = b := hinter a (List.mem_cons_self) h2
        subst hab
        exact (List.nodup_cons.mp hp.support_nodup).1 (SimpleGraph.Walk.end_mem_support rest)
    exact hrest.cons ha_not

/-- **Bagan–Durand–Grandjean Free-Path Lemma**: Every acyclic CQ `Q` that is not free-connex
contains a free-path `w = [w₀, w₁, ..., w_{L-1}]` (`L ≥ 3`) in its bag hypergraph. -/
public theorem acyclic_not_freeConnex_has_freePath {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (hacyc : Q.IsAcyclic) (hnotfc : ¬ Q.IsFreeConnex) :
    let B : Fin Q.atoms.length → Finset Var := fun i => (Q.atoms[i]).vars
    ∃ w : List Var, IsFreePath B Q.freeVars w := by
  classical
  intro B
  by_contra hno
  push Not at hno
  rcases hacyc with ⟨T, hT_cq⟩
  have hT : IsJoinTreeOn B T := isJoinTreeOn_iff_cq.mpr hT_cq
  let n := Q.atoms.length
  let G := primalGraph B
  -- Subforest `F ≤ T` retaining edges whose intersection contains a bound (non-free) variable
  let F : SimpleGraph (Fin n) := {
    Adj := fun u v => T.Adj u v ∧ ∃ z, z ∈ B u ∧ z ∈ B v ∧ z ∉ Q.freeVars
    symm := ⟨fun _ _ ⟨hadj, z, hu, hv, hnf⟩ => ⟨SimpleGraph.Adj.symm hadj, z, hv, hu, hnf⟩⟩
    loopless := ⟨fun u ⟨hadj, _⟩ => T.loopless.irrefl u hadj⟩
  }
  have hFT : F ≤ T := fun _ _ h => h.1
  -- Claim 1: Any two distinct free variables in the same `F`-component are `G`-adjacent
  have hcomp_clique : ∀ u v : Fin n, F.Reachable u v →
      ∀ x ∈ B u, x ∈ Q.freeVars → ∀ y ∈ B v, y ∈ Q.freeVars → x ≠ y → G.Adj x y := by
    intro u v hreach x hxu hxF y hyv hyF hxy
    by_contra hnotadj
    rcases hreach with ⟨p⟩
    -- Extract the sequence of non-free edge witnesses along `p`
    have hex_bound_path : ∀ {a b : Fin n} (q : F.Walk a b),
        (a = b ∧ True) ∨
        ∃ (z₀ z₁ : Var), z₀ ∈ B a ∧ z₀ ∉ Q.freeVars ∧ z₁ ∈ B b ∧ z₁ ∉ Q.freeVars ∧
          ReachIn G (bagVerts B \ Q.freeVars) z₀ z₁ := by
      intro a b q
      induction q with
      | nil => exact Or.inl ⟨rfl, trivial⟩
      | @cons s t c hst rest ih =>
        rcases hst.2 with ⟨z, hzs, hzt, hznf⟩
        have hzU : z ∈ bagVerts B \ Q.freeVars :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hzs⟩, hznf⟩
        rcases ih with ⟨rfl, _⟩ | ⟨z₀, z₁, hz₀t, hz₀nf, hz₁c, hz₁nf, hrz⟩
        · exact Or.inr ⟨z, z, hzs, hznf, hzt, hznf,
            [z], isListPath_singleton G hzU⟩
        · have hz₀U : z₀ ∈ bagVerts B \ Q.freeVars :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hz₀t⟩, hz₀nf⟩
          have hr_zz₀ : ReachIn G (bagVerts B \ Q.freeVars) z z₀ := by
            by_cases heq : z = z₀
            · subst heq; exact ⟨[z], isListPath_singleton G hzU⟩
            · exact ⟨[z, z₀], isListPath_pair G hzU hz₀U ⟨heq, t, hzt, hz₀t⟩⟩
          exact Or.inr ⟨z, z₁, hzs, hznf, hz₁c, hz₁nf, reachIn_trans hr_zz₀ hrz⟩
    rcases hex_bound_path p with ⟨rfl, _⟩ | ⟨z₀, z₁, hz₀u, hz₀nf, hz₁v, hz₁nf, hrz⟩
    · exact hnotadj ⟨hxy, u, hxu, hyv⟩
    · have hex_len : ∃ len, ∃ l, l.length = len ∧
          IsListPath G (bagVerts B \ Q.freeVars) z₀ z₁ l :=
        let ⟨l0, hl0⟩ := hrz; ⟨l0.length, l0, rfl, hl0⟩
      rcases Nat.find_spec hex_len with ⟨l, hllen, hlpath⟩
      have hlmin : ∀ l', IsListPath G (bagVerts B \ Q.freeVars) z₀ z₁ l' →
          l.length ≤ l'.length := fun l' hl' => by
        rw [hllen]; exact Nat.find_min' hex_len ⟨l', rfl, hl'⟩
      rcases shortest_path_chordless hlpath hlmin with ⟨hlnd, _⟩
      rcases hlpath with ⟨hlne, hl0, hllast, hlU, hladj⟩
      let w : List Var := x :: l ++ [y]
      have hlen : 3 ≤ w.length := by
        have := List.length_pos_of_ne_nil hlne; simp [w]; omega
      have hxl : x ∉ l := fun h => (Finset.mem_sdiff.mp (hlU x h)).2 hxF
      have hyl : y ∉ l := fun h => (Finset.mem_sdiff.mp (hlU y h)).2 hyF
      have hwnd : w.Nodup := by
        have h1 : (l ++ [y]).Nodup := by
          rw [List.nodup_append]; exact ⟨hlnd, List.nodup_singleton y, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; exact fun h => hyl (h ▸ ha)⟩
        exact List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h' | h'
          · exact hxl h'
          · simp only [List.mem_singleton] at h'; exact hxy h', h1⟩
      have hw0 : w[0]'(by omega) = x := rfl
      have hwlast : w[w.length - 1]'(by omega) = y := by
        have : w.length - 1 = (x :: l).length := by simp [w]
        have hget : w[(x :: l).length]'(by simp [w]) = y := by
          change ((x :: l) ++ [y])[(x :: l).length]'(by simp) = y
          rw [List.getElem_append_right (le_refl _)]; simp
        simpa [this] using hget
      have hxz₀ : G.Adj x z₀ := ⟨fun h => hz₀nf (h ▸ hxF), u, hxu, hz₀u⟩
      have hz₁y : G.Adj z₁ y := ⟨fun h => hz₁nf (h.symm ▸ hyF), v, hz₁v, hyv⟩
      have hw_get : ∀ m (hm : m < l.length), w[m + 1]'(by simp [w]; omega) = l[m] := by
        intro m hm
        change (l ++ [y])[m]'(by simp; omega) = l[m]
        rw [List.getElem_append_left hm]
      have hw_int : ∀ k (hk : k < w.length), 0 < k → k < w.length - 1 → w[k] ∉ Q.freeVars := by
        intro k hk hk0 hkl
        have hk' : k - 1 < l.length := by simp [w] at hk hkl; omega
        have hget : w[k] = l[k - 1] := by
          have h1 : w[k] = w[(k - 1) + 1]'(by simp [w]; omega) := by congr 1; omega
          rw [h1, hw_get (k - 1) hk']
        rw [hget]
        exact (Finset.mem_sdiff.mp (hlU _ (List.getElem_mem hk'))).2
      have hw_adj : ∀ k (hk : k + 1 < w.length), G.Adj w[k] w[k + 1] := by
        intro k hk
        have hlpos : 0 < l.length := List.length_pos_of_ne_nil hlne
        by_cases hk0 : k = 0
        · subst hk0
          have hget1 : w[1]'(by omega) = l[0] := hw_get 0 hlpos
          rw [hw0, hget1, hl0]; exact hxz₀
        · by_cases hklast : k + 1 = w.length - 1
          · have hk_eq : k - 1 = l.length - 1 := by simp [w] at hklast; omega
            have hgetk : w[k]'(by omega) = l[l.length - 1]'(by omega) := by
              have h1 : w[k]'(by omega) = w[(k - 1) + 1]'(by simp [w]; omega) := by congr 1; omega
              rw [h1, hw_get (k - 1) (by omega)]
              congr 1
            have hgetk1 : w[k + 1] = y := by
              calc w[k + 1] = w[w.length - 1]'(by omega) := by congr 1
                _ = y := hwlast
            rw [hgetk, hllast, hgetk1]; exact hz₁y
          · have hk' : k < l.length := by simp [w] at hk hklast; omega
            have hgetk : w[k]'(by omega) = l[k - 1]'(by omega) := by
              have h1 : w[k]'(by omega) = w[(k - 1) + 1]'(by simp [w]; omega) := by congr 1; omega
              rw [h1, hw_get (k - 1) (by omega)]
            have hgetk1 : w[k + 1] = l[k]'hk' := hw_get k hk'
            rw [hgetk, hgetk1]
            have hstep := hladj (k - 1) (by omega)
            have hk_eq : k - 1 + 1 = k := by omega
            simpa [hk_eq] using hstep
      exact hno w ⟨hlen, hwnd, hw0 ▸ hxF, hwlast ▸ hyF, hw0 ▸ hwlast ▸ hxy,
        hw0 ▸ hwlast ▸ hnotadj, hw_int, hw_adj⟩
  -- For each `F`-component `C`, `treePath hT.1 u v` stays inside `C` for `u, v ∈ C`
  have hpath_in_comp : ∀ (u v : Fin n), F.Reachable u v →
      ∀ z ∈ (treePath hT.1 u v).1.support, F.Reachable u z := by
    intro u v ⟨p⟩ z hz
    let pP := p.toPath
    have heq : treePath hT.1 u v = ⟨walkLift hFT pP.1, walkLift_isPath hFT pP.2⟩ :=
      (treePath_unique hT.1 ⟨walkLift hFT pP.1, walkLift_isPath hFT pP.2⟩).symm
    rw [heq, walkLift_support] at hz
    have hz' : z ∈ p.support := SimpleGraph.Walk.support_toPath_subset_support _ hz
    exact ⟨p.takeUntil z hz'⟩
  -- Connected component Finset of `u` in `F`
  let comp : Fin n → Finset (Fin n) := fun u => Finset.univ.filter fun v => F.Reachable u v
  have hcomp_mem : ∀ u v, v ∈ comp u ↔ F.Reachable u v := fun u v => by simp [comp]
  have hcomp_eq : ∀ u v, F.Reachable u v → comp u = comp v := fun u v huv => by
    ext w; simp only [hcomp_mem]
    exact ⟨fun huw => huv.symm.trans huw, fun hvw => huv.trans hvw⟩
  -- Claim 2: Each `F`-component `C` has `r ∈ C` covering `(C.biUnion B) ∩ freeVars`
  have hex_rep : ∀ C : Finset (Fin n), (∃ u, C = comp u) →
      ∃ r ∈ C, ∀ v ∈ C, ∀ x ∈ B v, x ∈ Q.freeVars → x ∈ B r := by
    rintro C ⟨u₀, rfl⟩
    let S : Finset Var := (comp u₀).biUnion B ∩ Q.freeVars
    by_cases hSne : S.Nonempty
    · have hocc : ∀ x ∈ S, ∃ v : Fin n, x ∈ B v := fun x hx => by
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1 with ⟨v, _, hxv⟩
        exact ⟨v, hxv⟩
      have hpair : ∀ x ∈ S, ∀ y ∈ S, ∃ v : Fin n, x ∈ B v ∧ y ∈ B v := fun x hx y hy => by
        by_cases hxy : x = y
        · subst hxy; rcases hocc x hx with ⟨v, hv⟩; exact ⟨v, hv, hv⟩
        · rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1 with ⟨vx, hvx, hxvx⟩
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hy).1 with ⟨vy, hvy, hyvy⟩
          have hreach : F.Reachable vx vy :=
            ((hcomp_mem u₀ vx).mp hvx).symm.trans ((hcomp_mem u₀ vy).mp hvy)
          rcases (hcomp_clique vx vy hreach x hxvx (Finset.mem_inter.mp hx).2
            y hyvy (Finset.mem_inter.mp hy).2 hxy).2 with ⟨w, hxw, hyw⟩
          exact ⟨w, hxw, hyw⟩
      rcases joinTree_clique_in_bag hT S.card S le_rfl hSne hocc hpair with ⟨w, hwS⟩
      by_cases hwC : w ∈ comp u₀
      · refine ⟨w, hwC, fun v hv x hxv hxF => hwS (Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨v, hv, hxv⟩, hxF⟩)⟩
      · have hu₀C : u₀ ∈ comp u₀ := (hcomp_mem u₀ u₀).mpr (SimpleGraph.Reachable.refl u₀)
        rcases first_entry_in_set' (comp u₀) (treePath hT.1 w u₀).1 (treePath hT.1 w u₀).2
            hwC hu₀C with ⟨r, q, hrC, hqP, _, hqOut⟩
        refine ⟨r, hrC, fun v hv x hxv hxF => ?_⟩
        have hxw : x ∈ B w :=
          hwS (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, hxv⟩, hxF⟩)
        have hrv : F.Reachable r v :=
          ((hcomp_mem u₀ r).mp hrC).symm.trans ((hcomp_mem u₀ v).mp hv)
        let q2 := treePath hT.1 r v
        have hq2_in : ∀ z ∈ q2.1.support, z ∈ comp u₀ := fun z hz =>
          (hcomp_mem u₀ z).mpr (((hcomp_mem u₀ r).mp hrC).trans (hpath_in_comp r v hrv z hz))
        have hcombP : (q.append q2.1).IsPath :=
          walk_append_isPath q q2.1 hqP q2.2 fun z hzq hzq2 => by
            by_contra hzr
            exact hqOut z hzq hzr (hq2_in z hzq2)
        have heq_wv : treePath hT.1 w v = ⟨q.append q2.1, hcombP⟩ :=
          (treePath_unique hT.1 ⟨q.append q2.1, hcombP⟩).symm
        have hr_mem : r ∈ (treePath hT.1 w v).1.support := by
          rw [heq_wv]
          exact (SimpleGraph.Walk.mem_support_append_iff q q2.1).mpr
            (Or.inr (SimpleGraph.Walk.start_mem_support _))
        exact joinTree_var_on_treePath hT hxw hxv hr_mem
    · refine ⟨u₀, (hcomp_mem u₀ u₀).mpr (SimpleGraph.Reachable.refl u₀),
        fun v hv x hxv hxF => ?_⟩
      exfalso; exact hSne ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, hxv⟩, hxF⟩⟩
  -- Choose canonical representative `rep u` for each component `comp u`
  let repOf : ∀ C : Finset (Fin n), Fin n := fun C =>
    if h : ∃ u, C = comp u then Classical.choose (hex_rep C h)
    else ⟨0, List.length_pos_of_ne_nil Q.atoms_nonempty⟩
  let rep : Fin n → Fin n := fun u => repOf (comp u)
  have hrep_spec : ∀ u, rep u ∈ comp u ∧
      ∀ v ∈ comp u, ∀ x ∈ B v, x ∈ Q.freeVars → x ∈ B (rep u) := fun u => by
    have h : ∃ u', comp u = comp u' := ⟨u, rfl⟩
    simpa [rep, repOf, h] using Classical.choose_spec (hex_rep (comp u) h)
  have hrep_eq : ∀ u v, F.Reachable u v → rep u = rep v := fun u v huv => by
    simp [rep, hcomp_eq u v huv]
  have hrep_idem : ∀ u, rep (rep u) = rep u := fun u =>
    hrep_eq (rep u) u ((hcomp_mem u (rep u)).mp (hrep_spec u).1).symm
  -- Claim 3: Construct join tree `T'` on `Fin (n + 1)` for `Q.headExtBags`
  let h : Fin (n + 1) := Fin.last n
  let T' : SimpleGraph (Fin (n + 1)) := {
    Adj := fun a b =>
      (∃ u v : Fin n, a = Fin.castSucc u ∧ b = Fin.castSucc v ∧ F.Adj u v) ∨
      (∃ u : Fin n, rep u = u ∧ ((a = h ∧ b = Fin.castSucc u) ∨ (a = Fin.castSucc u ∧ b = h)))
    symm := ⟨by
      rintro a b (⟨u, v, rfl, rfl, huv⟩ | ⟨u, hru, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl ⟨v, u, rfl, rfl, SimpleGraph.Adj.symm huv⟩
      · exact Or.inr ⟨u, hru, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨u, hru, Or.inl ⟨rfl, rfl⟩⟩⟩
    loopless := ⟨by
      rintro a (⟨u, v, h1, h2, huv⟩ | ⟨u, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · have : u = v := Fin.castSucc_injective _ (h1.symm.trans h2)
        subst this; exact F.loopless.irrefl u huv
      · exact Fin.castSucc_ne_last u (h2.symm.trans h1)
      · exact Fin.castSucc_ne_last u (h1.symm.trans h2)⟩
  }
  have hF_to_T' : ∀ {u v : Fin n}, F.Adj u v → T'.Adj (Fin.castSucc u) (Fin.castSucc v) :=
    fun huv => Or.inl ⟨_, _, rfl, rfl, huv⟩
  have hT'_conn : T'.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto_h : ∀ x : Fin (n + 1), T'.Reachable x h := fun x => by
      refine Fin.lastCases (SimpleGraph.Reachable.refl h) (fun u => ?_) x
      rcases (hcomp_mem u (rep u)).mp (hrep_spec u).1 with ⟨p⟩
      have h1 : T'.Reachable (Fin.castSucc u) (Fin.castSucc (rep u)) :=
        ⟨walkMap Fin.castSucc hF_to_T' p⟩
      have h2 : T'.Adj (Fin.castSucc (rep u)) h :=
        Or.inr ⟨rep u, hrep_idem u, Or.inr ⟨rfl, rfl⟩⟩
      exact h1.trans ⟨SimpleGraph.Walk.cons h2 .nil⟩
    exact (hto_h a).trans (hto_h b).symm
  -- Helper: any `T'`-walk avoiding `h` projects to an `F`-walk preserving support and edges
  have hT'_avoid_h : ∀ {a b : Fin (n + 1)} (p : T'.Walk a b), h ∉ p.support →
      ∀ (u v : Fin n), a = Fin.castSucc u → b = Fin.castSucc v →
        ∃ q : F.Walk u v, q.support.map Fin.castSucc = p.support ∧
          q.edges.map (Sym2.map Fin.castSucc) = p.edges := by
    intro a b p
    induction p with
    | nil =>
      intro _ u v hu hv
      have : u = v := Fin.castSucc_injective _ (hu.symm.trans hv)
      subst this; exact ⟨.nil, by simp [hu], rfl⟩
    | @cons x y c hxy rest ih =>
      intro hnh u v hx hc
      have hnh_rest : h ∉ rest.support := fun hm => hnh (List.mem_cons_of_mem _ hm)
      have hy_ne_h : y ≠ h := fun hyh =>
        hnh (List.mem_cons_of_mem _ (hyh ▸ SimpleGraph.Walk.start_mem_support _))
      rcases hxy with ⟨u₁, u₂, hx1, hy2, hu12⟩ | ⟨u₁, _, ⟨hx1, _⟩ | ⟨_, hy2⟩⟩
      · have hu_eq : u = u₁ := Fin.castSucc_injective _ (hx.symm.trans hx1)
        subst hu_eq
        rcases ih hnh_rest u₂ v hy2 hc with ⟨q, hq_sup, hq_edg⟩
        exact ⟨.cons hu12 q, by simp [hq_sup, hx1], by simp [hq_edg, hx1, hy2]⟩
      · exact absurd (hx1.symm.trans hx).symm (Fin.castSucc_ne_last u)
      · exact absurd hy2 hy_ne_h
  have hT'_acyc : T'.IsAcyclic := by
    intro v c hc
    by_cases hh : h ∈ c.support
    · let c' := c.rotate h hh
      have hc' : c'.IsCycle := hc.rotate hh
      cases hc'_eq : c' with
      | nil => exact hc'.ne_nil hc'_eq
      | cons h1 rest1 =>
        rename_i w1
        cases hrest1_eq : rest1 with
        | nil =>
          have hlen := hc'.three_le_length
          rw [hc'_eq, hrest1_eq] at hlen; simp at hlen
        | cons h2 rest2 =>
          rename_i w2
          have hrev_eq : (SimpleGraph.Walk.cons h2 rest2).reverse.length ≥ 1 := by
            simp
          cases hrev : (SimpleGraph.Walk.cons h2 rest2).reverse with
          | nil => rw [hrev] at hrev_eq; simp at hrev_eq
          | cons hlast mid_rev =>
            rename_i wlast
            have hw1_rep : ∃ u1 : Fin n, w1 = Fin.castSucc u1 ∧ rep u1 = u1 := by
              rcases h1 with ⟨_, _, hh1, _, _⟩ | ⟨u1, hru1, ⟨_, hw1⟩ | ⟨hh1, _⟩⟩
              · exact absurd hh1.symm (Fin.castSucc_ne_last _)
              · exact ⟨u1, hw1, hru1⟩
              · exact absurd hh1.symm (Fin.castSucc_ne_last _)
            have hwlast_rep : ∃ u2 : Fin n, wlast = Fin.castSucc u2 ∧ rep u2 = u2 := by
              rcases hlast with ⟨_, _, hh1, _, _⟩ | ⟨u2, hru2, ⟨_, hw2⟩ | ⟨hh1, _⟩⟩
              · exact absurd hh1.symm (Fin.castSucc_ne_last _)
              · exact ⟨u2, hw2, hru2⟩
              · exact absurd hh1.symm (Fin.castSucc_ne_last _)
            rcases hw1_rep with ⟨u1, hw1_eq, hru1⟩
            rcases hwlast_rep with ⟨u2, hwlast_eq, hru2⟩
            have hsup_c' : c'.support = h :: (mid_rev.reverse.support ++ [h]) := by
              have h1s : (SimpleGraph.Walk.cons h2 rest2) =
                  (SimpleGraph.Walk.cons hlast mid_rev).reverse := by
                rw [← hrev, SimpleGraph.Walk.reverse_reverse]
              rw [hc'_eq, hrest1_eq, h1s]
              simp [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse]
            have htail_nd : (mid_rev.reverse.support ++ [h]).Nodup := by
              have hnd := hc'.support_nodup
              rw [hsup_c'] at hnd; exact hnd
            have hnh_mid : h ∉ mid_rev.support := by
              intro hm
              have hm' : h ∈ mid_rev.reverse.support := by
                simpa [SimpleGraph.Walk.support_reverse] using hm
              rw [List.nodup_append] at htail_nd
              exact htail_nd.2.2 h hm' h (by simp) rfl
            have hw1_ne_wlast : w1 ≠ wlast := by
              intro heq
              have hmid_len : mid_rev.length = 0 → False := by
                intro h0
                have hclen : c'.length = 2 := by
                  have h1s : (SimpleGraph.Walk.cons h2 rest2).length = mid_rev.length + 1 := by
                    rw [← SimpleGraph.Walk.length_reverse, hrev]; rfl
                  rw [hc'_eq, hrest1_eq]; simp [h1s, h0]
                have := hc'.three_le_length; omega
              cases hmid_c : mid_rev with
              | nil => exact hmid_len (by rw [hmid_c]; rfl)
              | cons ha rb =>
                have hnd_mid : mid_rev.reverse.support.Nodup :=
                  (List.nodup_append.mp htail_nd).1
                have hnd_mid' : mid_rev.support.Nodup := by
                  simpa [SimpleGraph.Walk.support_reverse] using hnd_mid
                rw [hmid_c] at hnd_mid'
                have hw1_in : wlast ∈ rb.support := by
                  have h' := SimpleGraph.Walk.end_mem_support rb
                  exact heq ▸ h'
                exact (List.nodup_cons.mp hnd_mid').1 hw1_in
            rcases hT'_avoid_h mid_rev hnh_mid u2 u1 hwlast_eq hw1_eq with ⟨qF, _, _⟩
            have hu_eq : u2 = u1 := by
              calc u2 = rep u2 := hru2.symm
                _ = rep u1 := hrep_eq u2 u1 ⟨qF⟩
                _ = u1 := hru1
            exact hw1_ne_wlast (hw1_eq.trans (hwlast_eq.trans (congrArg Fin.castSucc hu_eq)).symm)
    · -- `c` avoids `h`, so `c` projects to a cycle in `F ≤ T`!
      have hv_ne_h : v ≠ h := fun hvh => hh (hvh ▸ SimpleGraph.Walk.start_mem_support c)
      rcases Fin.exists_castSucc_eq.mpr hv_ne_h with ⟨u, rfl⟩
      rcases hT'_avoid_h c hh u u rfl rfl with ⟨qF, hqF_sup, hqF_edg⟩
      let qT : T.Walk u u := walkLift hFT qF
      have hqT_cyc : qT.IsCycle := by
        have hlen_eq : qT.length = c.length := by
          have h1 : qF.support.length = c.support.length := by
            simpa using congrArg List.length hqF_sup
          have h2 : qT.support.length = qF.support.length := by
            rw [walkLift_support]
          simp only [SimpleGraph.Walk.length_support] at h1 h2
          omega
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · rw [walkLift_edges]
          exact List.Nodup.of_map (Sym2.map Fin.castSucc) (hqF_edg.symm ▸ hc.edges_nodup)
        · intro hnil
          rw [hnil] at hlen_eq
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => simp at hlen_eq
        · rw [walkLift_support]
          have htail : qF.support.tail.map Fin.castSucc = c.support.tail := by
            rw [List.map_tail, hqF_sup]
          exact List.Nodup.of_map Fin.castSucc (htail.symm ▸ hc.support_nodup)
      exact hT.1.isAcyclic qT hqT_cyc
  -- Running intersection property of `T'` for `Q.headExtBags`
  have hT'_rip : ∀ (z : Var) (a b : Fin (n + 1)),
      z ∈ Q.headExtBags a → z ∈ Q.headExtBags b →
      ∃ p : T'.Walk a b, ∀ w ∈ p.support, z ∈ Q.headExtBags w := by
    intro z a b ha hb
    have hhead_last : Q.headExtBags h = Q.freeVars :=
      Fin.snoc_last (α := fun _ => Finset Var) _ _
    by_cases hzF : z ∈ Q.freeVars
    · -- Connect both `a` and `b` to `h` via `F`-walk to `rep` + single edge to `h`
      have hto_h : ∀ x : Fin (n + 1), z ∈ Q.headExtBags x →
          ∃ p : T'.Walk x h, ∀ w ∈ p.support, z ∈ Q.headExtBags w := by
        intro x hx
        revert hx
        refine Fin.lastCases (fun hx => ⟨.nil, fun w hw => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
            subst hw; exact hx⟩)
          (fun u hx => ?_) x
        have hzu : z ∈ B u := by
          have : Q.headExtBags (Fin.castSucc u) = B u := by simp [CQ.headExtBags_eq, B]
          rw [← this]; exact hx
        have hzrep : z ∈ B (rep u) :=
          (hrep_spec u).2 u ((hcomp_mem u u).mpr (SimpleGraph.Reachable.refl u)) z hzu hzF
        have hreach : F.Reachable u (rep u) := (hcomp_mem u (rep u)).mp (hrep_spec u).1
        rcases hreach with ⟨pF⟩
        let pP := pF.toPath
        have heq_tp : treePath hT.1 u (rep u) = ⟨walkLift hFT pP.1, walkLift_isPath hFT pP.2⟩ :=
          (treePath_unique hT.1 ⟨walkLift hFT pP.1, walkLift_isPath hFT pP.2⟩).symm
        let q1 : T'.Walk (Fin.castSucc u) (Fin.castSucc (rep u)) :=
          walkMap Fin.castSucc hF_to_T' pP.1
        have hedge : T'.Adj (Fin.castSucc (rep u)) h :=
          Or.inr ⟨rep u, hrep_idem u, Or.inr ⟨rfl, rfl⟩⟩
        refine ⟨q1.append (.cons hedge .nil), fun w hw => ?_⟩
        rcases (SimpleGraph.Walk.mem_support_append_iff q1 (.cons hedge .nil)).mp hw with hw1 | hw2
        · rw [walkMap_support] at hw1
          rcases List.mem_map.mp hw1 with ⟨v, hv, rfl⟩
          have hv_tp : v ∈ (treePath hT.1 u (rep u)).1.support := by
            rw [heq_tp, walkLift_support]; exact hv
          have hzv : z ∈ B v := joinTree_var_on_treePath hT hzu hzrep hv_tp
          simpa [CQ.headExtBags_eq, B] using hzv
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hw2
          rcases hw2 with rfl | rfl
          · simpa [CQ.headExtBags_eq, B] using hzrep
          · rw [hhead_last]; exact hzF
      rcases hto_h a ha with ⟨pa, hpa⟩
      rcases hto_h b hb with ⟨pb, hpb⟩
      refine ⟨pa.append pb.reverse, fun w hw => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff pa pb.reverse).mp hw with h1 | h2
      · exact hpa w h1
      · exact hpb w (by simpa [SimpleGraph.Walk.support_reverse] using h2)
    · -- `z ∉ Q.freeVars`: `a = castSucc u`, `b = castSucc v`, `treePath hT.1 u v` lies in `F`
      have ha_ne : a ≠ h := fun hah => hzF (by rw [← hhead_last, ← hah]; exact ha)
      have hb_ne : b ≠ h := fun hbh => hzF (by rw [← hhead_last, ← hbh]; exact hb)
      rcases Fin.exists_castSucc_eq.mpr ha_ne with ⟨u, rfl⟩
      rcases Fin.exists_castSucc_eq.mpr hb_ne with ⟨v, rfl⟩
      have hzu : z ∈ B u := by simpa [CQ.headExtBags_eq, B] using ha
      have hzv : z ∈ B v := by simpa [CQ.headExtBags_eq, B] using hb
      let pT := (treePath hT.1 u v).1
      rcases walk_exists_sub (H := F) pT (fun x y hxy hx hy _ =>
        ⟨hxy, z, joinTree_var_on_treePath hT hzu hzv hx,
          joinTree_var_on_treePath hT hzu hzv hy, hzF⟩) with ⟨pF, hpF_sup⟩
      refine ⟨walkMap Fin.castSucc hF_to_T' pF, fun w hw => ?_⟩
      rw [walkMap_support, hpF_sup] at hw
      rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
      simpa [CQ.headExtBags_eq, B] using joinTree_var_on_treePath hT hzu hzv hx
  exact hnotfc ⟨⟨T, hT_cq⟩, T', ⟨hT'_conn, hT'_acyc⟩, hT'_rip⟩

end FreePath

end

end Papers.arxiv_2310_04118
