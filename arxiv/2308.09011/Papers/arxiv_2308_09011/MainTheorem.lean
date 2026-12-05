module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernández, Marija Maksimović, Sanja
   Rukavina, "Characterizing bipartite distance-regularized graphs with vertices of eccentricity
   4", arXiv:2308.09011, https://arxiv.org/abs/2308.09011. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09011.Characterization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Main Characterization Theorem and Non-Vacuity Witnesses

This module completes the formalization of Section 5 of Fernández, Maksimović, and Rukavina
(`arXiv:2308.09011`):

1. **Complete bipartite subdivision designs (`kNNDesignMembership`,
   `kNNDesign_isQuasiSymmetricSPBIBD`, `kNNDesignLeviIso`)**:
   constructs the $(2n, n^2, n, 2, 1, 0)$ quasi-symmetric SPBIBD of type $(1, 1)$ for every
   $n \ge 2$ and proves its incidence graph is canonically isomorphic (preserving `Set.range
   Sum.inl`) to `subdivisionGraph (completeBipartiteGraph n n)`.
2. **Eccentricity equality (`eccentRight_eq_four_of_eccentLeft_eq_four_of_cRight_two_eq_one`)**:
   shows that in any $2$-$Y$-homogeneous $(Y, Y')$-bipartite distance-regularized graph with
   $D = 4$ and $c'_2 = 1$, double counting $|Y|$ and $|Y'|$ rules out $D' = 3$ and $D' \ge 5$,
   forcing $D' = 4$.
3. **Main characterization (`isTwoYHomogeneous_eccentLeft_four_cRight_two_iff_subdivision_knn`,
   Theorem on line 672)**:
   a $(Y, Y')$-bipartite distance-regularized graph $\Gamma$ is $2$-$Y$-homogeneous with $D = 4$
   and $c'_2 = 1$ if and only if $\Gamma$ is isomorphic (mapping $Y$ to `Set.range Sum.inl`) to
   the subdivision graph of $K_{n,n}$ for some $n \ge 2$.

All declarations live inside `namespace Papers.arxiv_2308_09011`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset

section CompleteBipartiteSubdivision

/-- Incidence relation on the `K_{n,n}` subdivision design with point set `Fin n ⊕ Fin n`
and block set `Fin n × Fin n`, where block `(a, b)` is incident with `Sum.inl a` and
`Sum.inr b`. -/
@[instance_reducible]
def kNNDesignMembership (n : ℕ) : Membership (Fin n ⊕ Fin n) (Fin n × Fin n) where
  mem e p := p = Sum.inl e.1 ∨ p = Sum.inr e.2

scoped[Papers.arxiv_2308_09011] attribute [instance] kNNDesignMembership

@[local simp]
lemma mem_kNNDesign_iff {n : ℕ} (p : Fin n ⊕ Fin n) (e : Fin n × Fin n) :
    p ∈ e ↔ p = Sum.inl e.1 ∨ p = Sum.inr e.2 := Iff.rfl

/-- For `n ≥ 2`, `(Fin n ⊕ Fin n, Fin n × Fin n)` is a quasi-symmetric
`(2n, n^2, n, 2, 1, 0)` SPBIBD of type `(1, 1)` with intersection numbers `x = 0` and `y = 1`,
providing a non-degenerate intended-domain witness for all `n ≥ 2`. -/
theorem kNNDesign_isQuasiSymmetricSPBIBD {n : ℕ} (hn : 2 ≤ n) :
    IsSPBIBD (Fin n ⊕ Fin n) (Fin n × Fin n) (2 * n) (n * n) n 2 1 0 (2 - 1) 1 ∧
      IsQuasiSymmetricDesign (Fin n ⊕ Fin n) (Fin n × Fin n) 0 1 := by
  classical
  have hplc_cases : ∀ p q : Fin n ⊕ Fin n, p ≠ q →
      (∃ a b : Fin n, (p = Sum.inl a ∧ q = Sum.inr b) ∨ (p = Sum.inr b ∧ q = Sum.inl a)) ∧
        Configuration.pairLineCount (Fin n × Fin n) p q = 1 ∨
      ((∃ a₁ a₂ : Fin n, p = Sum.inl a₁ ∧ q = Sum.inl a₂) ∨
        (∃ b₁ b₂ : Fin n, p = Sum.inr b₁ ∧ q = Sum.inr b₂)) ∧
        Configuration.pairLineCount (Fin n × Fin n) p q = 0 := by
    intro p q hpq
    cases p with
    | inl a₁ =>
      cases q with
      | inl a₂ =>
        right
        refine ⟨Or.inl ⟨a₁, a₂, rfl, rfl⟩, ?_⟩
        rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨e, hp, hq⟩ ↦ ?_⟩
        simp only [mem_kNNDesign_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hp hq
        exact hpq (congrArg Sum.inl (hp.trans hq.symm))
      | inr b₂ =>
        left
        refine ⟨⟨a₁, b₂, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
        rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
        refine Fintype.card_eq_one_iff.mpr ⟨⟨(a₁, b₂), Or.inl rfl, Or.inr rfl⟩, ?_⟩
        rintro ⟨⟨a, b⟩, hp, hq⟩
        simp only [mem_kNNDesign_iff, Sum.inl.injEq, reduceCtorEq, or_false,
          Sum.inr.injEq, false_or] at hp hq
        exact Subtype.ext (Prod.ext hp.symm hq.symm)
    | inr b₁ =>
      cases q with
      | inl a₂ =>
        left
        refine ⟨⟨a₂, b₁, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
        rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
        refine Fintype.card_eq_one_iff.mpr ⟨⟨(a₂, b₁), Or.inr rfl, Or.inl rfl⟩, ?_⟩
        rintro ⟨⟨a, b⟩, hp, hq⟩
        simp only [mem_kNNDesign_iff, Sum.inr.injEq, reduceCtorEq, false_or,
          Sum.inl.injEq, or_false] at hp hq
        exact Subtype.ext (Prod.ext hq.symm hp.symm)
      | inr b₂ =>
        right
        refine ⟨Or.inr ⟨b₁, b₂, rfl, rfl⟩, ?_⟩
        rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨e, hp, hq⟩ ↦ ?_⟩
        simp only [mem_kNNDesign_iff, Sum.inr.injEq, reduceCtorEq, false_or] at hp hq
        exact hpq (congrArg Sum.inr (hp.trans hq.symm))
  refine ⟨?_, ?_⟩
  · refine
      { card_points := by simp [two_mul]
        card_lines := by simp
        isTactical :=
          { pointCount_eq := fun e ↦ by
              rw [Configuration.pointCount, Nat.card_eq_fintype_card]
              have hcard : Fintype.card {p : Fin n ⊕ Fin n // p ∈ e} =
                  ({Sum.inl e.1, Sum.inr e.2} : Finset (Fin n ⊕ Fin n)).card := by
                refine Fintype.card_congr
                  ({ toFun := fun p ↦ ⟨p.1, by
                       rcases p.2 with h1 | h2
                       · simp [h1]
                       · simp [h2]⟩
                     invFun := fun p ↦ ⟨p.1, by
                       have hp := p.2
                       simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                       exact hp⟩
                     left_inv := fun _ ↦ rfl
                     right_inv := fun _ ↦ rfl } :
                    {p : Fin n ⊕ Fin n // p ∈ e} ≃
                      ({Sum.inl e.1, Sum.inr e.2} : Finset (Fin n ⊕ Fin n)))
              rw [hcard, Finset.card_pair Sum.inl_ne_inr]
            lineCount_eq := fun p ↦ by
              rw [Configuration.lineCount, Nat.card_eq_fintype_card]
              cases p with
              | inl a =>
                rw [Fintype.card_congr
                  ({ toFun := fun e ↦ e.1.2
                     invFun := fun b ↦ ⟨(a, b), Or.inl rfl⟩
                     left_inv := fun ⟨⟨a', b'⟩, h⟩ ↦ by
                       simp only [mem_kNNDesign_iff, Sum.inl.injEq, reduceCtorEq, or_false] at h
                       subst h; rfl
                     right_inv := fun _ ↦ rfl } :
                    {e : Fin n × Fin n // Sum.inl a ∈ e} ≃ Fin n), Fintype.card_fin]
              | inr b =>
                rw [Fintype.card_congr
                  ({ toFun := fun e ↦ e.1.1
                     invFun := fun a ↦ ⟨(a, b), Or.inr rfl⟩
                     left_inv := fun ⟨⟨a', b'⟩, h⟩ ↦ by
                       simp only [mem_kNNDesign_iff, Sum.inr.injEq, reduceCtorEq, false_or] at h
                       subst h; rfl
                     right_inv := fun _ ↦ rfl } :
                    {e : Fin n × Fin n // Sum.inr b ∈ e} ≃ Fin n), Fintype.card_fin] }
        pair_count_mem := fun {p q} hpq ↦ by
          rcases hplc_cases p q hpq with ⟨_, h1⟩ | ⟨_, h0⟩
          · exact Or.inl h1
          · exact Or.inr h0
        flag_assoc_count := fun {p e} hp ↦ by
          rw [Set.ncard_eq_toFinset_card']
          rcases hp with rfl | rfl
          · have hset : {q : Fin n ⊕ Fin n | q ∈ e ∧ q ≠ Sum.inl e.1 ∧
                Configuration.pairLineCount (Fin n × Fin n) (Sum.inl e.1) q = 1}.toFinset =
                {Sum.inr e.2} := by
              ext q
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_kNNDesign_iff,
                Finset.mem_singleton]
              constructor
              · rintro ⟨h1 | h2, hne, _⟩
                · exact absurd h1 hne
                · exact h2
              · rintro rfl
                refine ⟨Or.inr rfl, Sum.inr_ne_inl, ?_⟩
                rcases hplc_cases (Sum.inl e.1) (Sum.inr e.2) Sum.inl_ne_inr with
                  ⟨_, h1⟩ | ⟨hbad, _⟩
                · exact h1
                · exfalso
                  rcases hbad with ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩
                  · exact Sum.inr_ne_inl h
                  · exact Sum.inl_ne_inr h
            rw [hset, Finset.card_singleton]
          · have hset : {q : Fin n ⊕ Fin n | q ∈ e ∧ q ≠ Sum.inr e.2 ∧
                Configuration.pairLineCount (Fin n × Fin n) (Sum.inr e.2) q = 1}.toFinset =
                {Sum.inl e.1} := by
              ext q
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_kNNDesign_iff,
                Finset.mem_singleton]
              constructor
              · rintro ⟨h1 | h2, hne, _⟩
                · exact h1
                · exact absurd h2 hne
              · rintro rfl
                refine ⟨Or.inl rfl, Sum.inl_ne_inr, ?_⟩
                rcases hplc_cases (Sum.inr e.2) (Sum.inl e.1) Sum.inr_ne_inl with
                  ⟨_, h1⟩ | ⟨hbad, _⟩
                · exact h1
                · exfalso
                  rcases hbad with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
                  · exact Sum.inr_ne_inl h
                  · exact Sum.inl_ne_inr h
            rw [hset, Finset.card_singleton]
        nonflag_assoc_count := fun {p e} hp ↦ by
          rw [Set.ncard_eq_toFinset_card']
          cases p with
          | inl a =>
            have ha : a ≠ e.1 := fun h ↦ hp (Or.inl (congrArg Sum.inl h))
            have hset : {q : Fin n ⊕ Fin n | q ∈ e ∧ q ≠ Sum.inl a ∧
                Configuration.pairLineCount (Fin n × Fin n) (Sum.inl a) q = 1}.toFinset =
                {Sum.inr e.2} := by
              ext q
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_kNNDesign_iff,
                Finset.mem_singleton]
              constructor
              · rintro ⟨h1 | h2, _, hplc⟩
                · subst h1
                  rcases hplc_cases (Sum.inl a) (Sum.inl e.1) (Sum.inl_injective.ne ha) with
                    ⟨hbad, _⟩ | ⟨_, h0⟩
                  · exfalso
                    rcases hbad with ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩
                    · exact Sum.inl_ne_inr h
                    · exact Sum.inl_ne_inr h
                  · omega
                · exact h2
              · rintro rfl
                refine ⟨Or.inr rfl, Sum.inr_ne_inl, ?_⟩
                rcases hplc_cases (Sum.inl a) (Sum.inr e.2) Sum.inl_ne_inr with
                  ⟨_, h1⟩ | ⟨hbad, _⟩
                · exact h1
                · exfalso
                  rcases hbad with ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩
                  · exact Sum.inr_ne_inl h
                  · exact Sum.inl_ne_inr h
            rw [hset, Finset.card_singleton]
          | inr b =>
            have hb : b ≠ e.2 := fun h ↦ hp (Or.inr (congrArg Sum.inr h))
            have hset : {q : Fin n ⊕ Fin n | q ∈ e ∧ q ≠ Sum.inr b ∧
                Configuration.pairLineCount (Fin n × Fin n) (Sum.inr b) q = 1}.toFinset =
                {Sum.inl e.1} := by
              ext q
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_kNNDesign_iff,
                Finset.mem_singleton]
              constructor
              · rintro ⟨h1 | h2, _, hplc⟩
                · exact h1
                · subst h2
                  rcases hplc_cases (Sum.inr b) (Sum.inr e.2) (Sum.inr_injective.ne hb) with
                    ⟨hbad, _⟩ | ⟨_, h0⟩
                  · exfalso
                    rcases hbad with ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩⟩
                    · exact Sum.inr_ne_inl h
                    · exact Sum.inr_ne_inl h
                  · omega
              · rintro rfl
                refine ⟨Or.inl rfl, Sum.inl_ne_inr, ?_⟩
                rcases hplc_cases (Sum.inr b) (Sum.inl e.1) Sum.inr_ne_inl with
                  ⟨_, h1⟩ | ⟨hbad, _⟩
                · exact h1
                · exfalso
                  rcases hbad with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
                  · exact Sum.inr_ne_inl h
                  · exact Sum.inl_ne_inr h
            rw [hset, Finset.card_singleton] }
  · refine
      { lt := Nat.zero_lt_one
        inter_count_mem := fun {e₁ e₂} hne ↦ by
          rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
          by_cases ha : e₁.1 = e₂.1
          · have hb : e₁.2 ≠ e₂.2 := fun h ↦ hne (Prod.ext ha h)
            right
            refine Fintype.card_eq_one_iff.mpr
              ⟨⟨Sum.inl e₁.1, Or.inl rfl, Or.inl (congrArg Sum.inl ha)⟩, ?_⟩
            rintro ⟨p, h1, h2⟩
            rcases h1 with rfl | rfl
            · rfl
            · rcases h2 with h2' | h2'
              · exact absurd h2' Sum.inr_ne_inl
              · exact absurd (Sum.inr.inj h2') hb
          · by_cases hb : e₁.2 = e₂.2
            · right
              refine Fintype.card_eq_one_iff.mpr
                ⟨⟨Sum.inr e₁.2, Or.inr rfl, Or.inr (congrArg Sum.inr hb)⟩, ?_⟩
              rintro ⟨p, h1, h2⟩
              rcases h1 with rfl | rfl
              · rcases h2 with h2' | h2'
                · exact absurd (Sum.inl.inj h2') ha
                · exact absurd h2' Sum.inl_ne_inr
              · rfl
            · left
              refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨p, h1, h2⟩ ↦ ?_⟩
              rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
              · exact ha (Sum.inl.inj h2')
              · exact Sum.inl_ne_inr h2'
              · exact Sum.inr_ne_inl h2'
              · exact hb (Sum.inr.inj h2')
        exists_inter_eq_left := by
          let z0 : Fin n := ⟨0, by omega⟩
          let z1 : Fin n := ⟨1, by omega⟩
          have hz01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
          refine ⟨(z0, z0), (z1, z1), fun h ↦ hz01 (congrArg Prod.fst h), ?_⟩
          rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card,
            Fintype.card_eq_zero_iff]
          refine ⟨fun ⟨p, h1, h2⟩ ↦ ?_⟩
          rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
          · exact hz01 (Sum.inl.inj h2')
          · exact Sum.inl_ne_inr h2'
          · exact Sum.inr_ne_inl h2'
          · exact hz01 (Sum.inr.inj h2')
        exists_inter_eq_right := by
          let z0 : Fin n := ⟨0, by omega⟩
          let z1 : Fin n := ⟨1, by omega⟩
          have hz01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
          refine ⟨(z0, z0), (z0, z1), fun h ↦ hz01 (congrArg Prod.snd h), ?_⟩
          rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
          refine Fintype.card_eq_one_iff.mpr ⟨⟨Sum.inl z0, Or.inl rfl, Or.inl rfl⟩, ?_⟩
          rintro ⟨p, h1, h2⟩
          rcases h1 with rfl | rfl
          · rfl
          · rcases h2 with h2' | h2'
            · exact absurd h2' Sum.inr_ne_inl
            · exact absurd (Sum.inr.inj h2') hz01 }

/-- Canonical graph isomorphism between the incidence graph of `kNNDesignMembership n`
and `subdivisionGraph (completeBipartiteGraph n n)`, preserving `Set.range Sum.inl`. -/
def kNNDesignLeviIso (n : ℕ) :
    Configuration.leviGraph (Fin n ⊕ Fin n) (Fin n × Fin n) ≃g
      subdivisionGraph (completeBipartiteGraph n n) where
  toFun := Sum.map id fun ij ↦ ⟨s(Sum.inl ij.1, Sum.inr ij.2), trivial⟩
  invFun := Sum.map id fun e ↦
    Sym2.lift ⟨fun a b ↦ match a, b with
      | Sum.inl i, Sum.inr j => (i, j)
      | Sum.inr j, Sum.inl i => (i, j)
      | Sum.inl i, Sum.inl _ =>
          (⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩, ⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩)
      | Sum.inr i, Sum.inr _ =>
          (⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩, ⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩),
      by intro a b; cases a <;> cases b <;> rfl⟩ e.1
  left_inv u := by
    cases u with
    | inl p => rfl
    | inr ij => rfl
  right_inv u := by
    cases u with
    | inl s => rfl
    | inr e =>
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        cases a with
        | inl i =>
          cases b with
          | inl _ => exact False.elim hs
          | inr j => rfl
        | inr j =>
          cases b with
          | inl i =>
            apply congrArg Sum.inr
            apply Subtype.ext
            change s(Sum.inl i, Sum.inr j) = s(Sum.inr j, Sum.inl i)
            exact Sym2.eq_swap
          | inr _ => exact False.elim hs
  map_rel_iff' {u v} := by
    cases u with
    | inl p =>
      cases v with
      | inl q =>
        simp only [Equiv.coe_fn_mk, Sum.map_inl, id_eq,
          subdivisionGraph_adj_inl_inl, Configuration.not_leviGraph_adj_inl_inl]
      | inr ij =>
        simp only [Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr,
          id_eq, subdivisionGraph_adj_inl_inr, Configuration.leviGraph_adj_inl_inr, Sym2.mem_iff]
        aesop
    | inr ij =>
      cases v with
      | inl q =>
        simp only [Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr,
          id_eq, subdivisionGraph_adj_inr_inl, Configuration.leviGraph_adj_inr_inl, Sym2.mem_iff]
        aesop
      | inr ij' =>
        simp only [Equiv.coe_fn_mk, Sum.map_inr,
          subdivisionGraph_adj_inr_inr, Configuration.not_leviGraph_adj_inr_inr]

lemma kNNDesignLeviIso_image_inl (n : ℕ) :
    (kNNDesignLeviIso n) '' Set.range (Sum.inl : (Fin n ⊕ Fin n) →
      (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)) =
    Set.range (Sum.inl : (Fin n ⊕ Fin n) →
      (Fin n ⊕ Fin n) ⊕ (completeBipartiteGraph n n).edgeSet) := by
  ext x
  simp only [kNNDesignLeviIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Set.mem_image, Set.mem_range,
    exists_exists_eq_and, Sum.map_inl, id_eq]

/-- In any `(Y, Y')`-bipartite distance-regularized graph `G` which is `2`-`Y`-homogeneous with
`D = 4` and `c'_2 = 1`, every vertex in `Y'` also has eccentricity `D' = 4`. -/
lemma IsBipartiteDistanceRegularized.eccentRight_eq_four_of_eccentLeft_eq_four_of_cRight_two_eq_one
    {V : Type*} [Finite V] {G : SimpleGraph V} {Y Y' : Set V}
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hhom : IsTwoYHomogeneous G Y Y')
    (hD : eccentLeft G Y Y' = 4) (hc'2 : cRight G Y Y' 2 = 1) :
    eccentRight G Y Y' = 4 := by
  have := Fintype.ofFinite V
  classical
  have hD'_ge3 : 3 ≤ eccentRight G Y Y' := hG.three_le_eccentRight_of_three_le_eccentLeft (by omega)
  have hD'_le4 : eccentRight G Y Y' ≤ 4 := by
    by_contra hgt4
    obtain ⟨y', hy'⟩ := hG.symm.1.2.2.1
    have hy'_reg : IsDistanceRegularizedAt G y' := hG.2.2 y'
    have h5_le : 5 ≤ eccentVal G y' := by rw [← hG.eccentRight_eq hy']; omega
    obtain ⟨z, hz⟩ := hy'_reg.exists_dist_eq (i := 5) h5_le
    have hd5 : G.dist y' z = 5 := hG.2.1.mem_distSphere_iff.mp hz
    have hzY : z ∈ Y := by
      rcases hG.1.mem_or_mem z with hz1 | hz2
      · exact hz1
      · exfalso
        have hev : Even (G.dist y' z) :=
          (hG.symm.1.even_dist_iff hG.2.1 y' z).mpr ⟨fun _ ↦ hz2, fun _ ↦ hy'⟩
        rw [hd5] at hev
        revert hev
        decide
    have hz_reg : IsDistanceRegularizedAt G z := hG.2.2 z
    have hle4 : G.dist z y' ≤ 4 := by
      have := hz_reg.dist_le_eccentVal y'
      rwa [← hG.eccentLeft_eq hzY, hD] at this
    rw [dist_comm] at hd5
    linarith
  by_cases hD'3 : eccentRight G Y Y' = 3
  · exfalso
    set b0 := bLeft G Y Y' 0
    set b1 := bLeft G Y Y' 1
    set b2 := bLeft G Y Y' 2
    set b3 := bLeft G Y Y' 3
    set c2 := cLeft G Y Y' 2
    set c3 := cLeft G Y Y' 3
    set c4 := cLeft G Y Y' 4
    have hb1_pos : 0 < b1 := hG.pos_bLeft (by omega)
    have hb3_pos : 0 < b3 := hG.pos_bLeft (by omega)
    have hc2_eq1 : c2 = 1 := by
      have h4 := hG.four_cycle_param_eq (by omega)
      rw [hc'2, Nat.sub_self, mul_zero] at h4
      have hc2_pos : 0 < c2 := hG.pos_cLeft (by decide) (by omega)
      rcases mul_eq_zero.mp h4.symm with h | h
      · omega
      · omega
    have hb0_ge2 : 2 ≤ b0 := by
      have hodd := hG.cLeft_add_bLeft_eq_bRight_zero (by omega : 1 ≤ eccentLeft G Y Y')
        (by decide : Odd 1)
      have hev := hG.cLeft_add_bLeft_eq_bLeft_zero (by omega : 2 ≤ eccentLeft G Y Y')
        (by decide : Even 2)
      have hb2_pos : 0 < b2 := hG.pos_bLeft (by omega)
      omega
    have hc3_add_b3 : c3 + b3 = 1 + b1 := by
      have hodd1 := hG.cLeft_add_bLeft_eq_bRight_zero (by omega : 1 ≤ eccentLeft G Y Y')
        (by decide : Odd 1)
      have hodd3 := hG.cLeft_add_bLeft_eq_bRight_zero (by omega : 3 ≤ eccentLeft G Y Y')
        (by decide : Odd 3)
      rw [hG.cLeft_one (by omega : 1 ≤ eccentLeft G Y Y')] at hodd1
      omega
    have hc4_eq_b0 : c4 = b0 := by
      have hev4 := hG.cLeft_add_bLeft_eq_bLeft_zero (by omega : 4 ≤ eccentLeft G Y Y')
        (by decide : Even 4)
      have hb4_zero : bLeft G Y Y' 4 = 0 := by
        obtain ⟨x₀, hx₀⟩ := hG.1.2.2.1
        rw [hG.bLeft_eq hx₀]
        have hecc4 : eccentVal G x₀ = 4 := by rw [← hG.eccentLeft_eq hx₀, hD]
        exact hecc4 ▸ (hG.2.2 x₀).bParam_self
      omega
    have hb'0_eq : bRight G Y Y' 0 = 1 + b1 := by
      have hodd1 := hG.cLeft_add_bLeft_eq_bRight_zero (by omega : 1 ≤ eccentLeft G Y Y')
        (by decide : Odd 1)
      rw [hG.cLeft_one (by omega : 1 ≤ eccentLeft G Y Y')] at hodd1
      omega
    have hb'1_eq : bRight G Y Y' 1 = b0 - 1 := by
      rw [eccentRight_eq_eccentLeft_swap] at hD'3
      have hodd1 := hG.symm.cLeft_add_bLeft_eq_bRight_zero (by omega : 1 ≤ eccentLeft G Y' Y)
        (by decide : Odd 1)
      rw [hG.symm.cLeft_one (by omega : 1 ≤ eccentLeft G Y' Y),
        ← bRight_eq_bLeft_swap, bRight_eq_bLeft_swap (Y := Y') (Y' := Y)] at hodd1
      omega
    have hb'2_eq : bRight G Y Y' 2 = b1 := by
      rw [eccentRight_eq_eccentLeft_swap] at hD'3
      have hev2 := hG.symm.cLeft_add_bLeft_eq_bLeft_zero (by omega : 2 ≤ eccentLeft G Y' Y)
        (by decide : Even 2)
      rw [← cRight_eq_cLeft_swap, ← bRight_eq_bLeft_swap, ← bRight_eq_bLeft_swap,
        hc'2, hb'0_eq] at hev2
      omega
    have hc'3_eq : cRight G Y Y' 3 = b0 := by
      have hb'3_zero : bRight G Y Y' 3 = 0 := by
        obtain ⟨y₀', hy₀'⟩ := hG.symm.1.2.2.1
        rw [hG.bRight_eq hy₀']
        have hecc3 : eccentVal G y₀' = 3 := by
          rw [← hG.eccentRight_eq hy₀', hD'3]
        exact hecc3 ▸ (hG.2.2 y₀').bParam_self
      rw [eccentRight_eq_eccentLeft_swap] at hD'3
      have hodd3 := hG.symm.cLeft_add_bLeft_eq_bRight_zero (by omega : 3 ≤ eccentLeft G Y' Y)
        (by decide : Odd 3)
      rw [← cRight_eq_cLeft_swap, ← bRight_eq_bLeft_swap, bRight_eq_bLeft_swap (Y := Y') (Y' := Y),
        hb'3_zero] at hodd3
      omega
    -- Double-count `Y.ncard` and `Y'.ncard` from `x₀ ∈ Y` vs `y₀' ∈ Y'`
    obtain ⟨x₀, hx₀⟩ := hG.1.2.2.1
    obtain ⟨y₀', hy₀'⟩ := hG.symm.1.2.2.1
    have hx₀_reg := hG.2.2 x₀
    have hy₀'_reg := hG.2.2 y₀'
    have hecc_x₀ : eccentVal G x₀ = 4 := by rw [← hG.eccentLeft_eq hx₀, hD]
    have hecc_y₀' : eccentVal G y₀' = 3 := by rw [← hG.eccentRight_eq hy₀', hD'3]
    have hs2 : (G.distSphere x₀ 2).ncard = b0 * b1 := by
      have h := hx₀_reg.ncard_distSphere_succ_mul_cParam (i := 1) (by omega)
      rw [distSphere_one, hG.ncard_neighborSet_eq_bLeft_zero hx₀,
        ← hG.bLeft_eq hx₀ 1, ← hG.cLeft_eq hx₀ 2] at h
      rw [show cLeft G Y Y' 2 = 1 from hc2_eq1, mul_one] at h
      exact h
    have hs3_mul : (G.distSphere x₀ 3).ncard * c3 = b0 * b1 * b2 := by
      have h := hx₀_reg.ncard_distSphere_succ_mul_cParam (i := 2) (by omega)
      rw [hs2, ← hG.bLeft_eq hx₀ 2, ← hG.cLeft_eq hx₀ 3] at h
      exact h
    have hs4_mul : (G.distSphere x₀ 4).ncard * b0 = (G.distSphere x₀ 3).ncard * b3 := by
      have h := hx₀_reg.ncard_distSphere_succ_mul_cParam (i := 3) (by omega)
      rw [← hG.bLeft_eq hx₀ 3, ← hG.cLeft_eq hx₀ 4, show cLeft G Y Y' 4 = b0 from hc4_eq_b0] at h
      exact h
    have hs'2 : (G.distSphere y₀' 2).ncard = (1 + b1) * (b0 - 1) := by
      have h := hy₀'_reg.ncard_distSphere_succ_mul_cParam (i := 1) (by omega)
      rw [distSphere_one, hG.ncard_neighborSet_eq_bRight_zero hy₀',
        ← hG.bRight_eq hy₀' 1, ← hG.cRight_eq hy₀' 2,
        hb'0_eq, hb'1_eq, hc'2, mul_one] at h
      exact h
    have hs'3_mul : (G.distSphere y₀' 3).ncard * b0 = (1 + b1) * (b0 - 1) * b1 := by
      have h := hy₀'_reg.ncard_distSphere_succ_mul_cParam (i := 2) (by omega)
      rw [hs'2, ← hG.bRight_eq hy₀' 2, ← hG.cRight_eq hy₀' 3, hb'2_eq, hc'3_eq] at h
      exact h
    have hdisj_x : ∀ i j : ℕ, i ≠ j → Disjoint (G.distSphere x₀ i) (G.distSphere x₀ j) := by
      intro i j hij; rw [Set.disjoint_left]; intro u h1 h2
      rw [hG.2.1.mem_distSphere_iff] at h1 h2; exact hij (h1.symm.trans h2)
    have hdisj_y : ∀ i j : ℕ, i ≠ j → Disjoint (G.distSphere y₀' i) (G.distSphere y₀' j) := by
      intro i j hij; rw [Set.disjoint_left]; intro u h1 h2
      rw [hG.2.1.mem_distSphere_iff] at h1 h2; exact hij (h1.symm.trans h2)
    have hY_x : Y.ncard = 1 + b0 * b1 + (G.distSphere x₀ 4).ncard := by
      have hY_eq : Y = G.distSphere x₀ 0 ∪ G.distSphere x₀ 2 ∪ G.distSphere x₀ 4 := by
        ext u; simp only [Set.mem_union, hG.2.1.mem_distSphere_iff]
        have hx_iff : u ∈ Y ↔ Even (G.dist x₀ u) := by
          rw [hG.1.even_dist_iff hG.2.1 x₀ u]
          simp only [hx₀, true_iff]
        rw [hx_iff]
        have hle : G.dist x₀ u ≤ 4 := hecc_x₀ ▸ hx₀_reg.dist_le_eccentVal u
        constructor
        · intro hev
          obtain ⟨k, hk⟩ := hev
          omega
        · rintro ((h0 | h2) | h4)
          · rw [h0]; decide
          · rw [h2]; decide
          · rw [h4]; decide
      rw [hY_eq,
        Set.ncard_union_eq (Set.disjoint_union_left.mpr
          ⟨hdisj_x 0 4 (by omega), hdisj_x 2 4 (by omega)⟩) (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq (hdisj_x 0 2 (by omega)) (Set.toFinite _) (Set.toFinite _),
        SimpleGraph.distSphere_zero G, Set.ncard_singleton, hs2]
    have hY'_x : Y'.ncard = b0 + (G.distSphere x₀ 3).ncard := by
      have hY'_eq : Y' = G.distSphere x₀ 1 ∪ G.distSphere x₀ 3 := by
        ext u; simp only [Set.mem_union, hG.2.1.mem_distSphere_iff]
        have hor := hG.1.mem_or_mem u
        have hdisj := hG.1.1.1
        have hev := (hG.1.even_dist_iff hG.2.1 x₀ u).mp
        have hle : G.dist x₀ u ≤ 4 := hecc_x₀ ▸ hx₀_reg.dist_le_eccentVal u
        constructor
        · intro huY'
          have hne_ev : ¬ Even (G.dist x₀ u) := fun h ↦
            Set.disjoint_right.mp hdisj huY' ((hev h).mp hx₀)
          interval_cases hd : G.dist x₀ u
          · exact absurd (by decide : Even 0) hne_ev
          · exact Or.inl rfl
          · exact absurd (by decide : Even 2) hne_ev
          · exact Or.inr rfl
          · exact absurd (by decide : Even 4) hne_ev
        · rintro (h1 | h3) <;> rcases hor with huY | huY'
          · exfalso
            have he := (hG.1.even_dist_iff hG.2.1 x₀ u).mpr ⟨fun _ ↦ huY, fun _ ↦ hx₀⟩
            simp only [h1] at he
            exact absurd he (by decide)
          · exact huY'
          · exfalso
            have he := (hG.1.even_dist_iff hG.2.1 x₀ u).mpr ⟨fun _ ↦ huY, fun _ ↦ hx₀⟩
            simp only [h3] at he
            exact absurd he (by decide)
          · exact huY'
      rw [hY'_eq, Set.ncard_union_eq (hdisj_x 1 3 (by omega)) (Set.toFinite _) (Set.toFinite _),
        distSphere_one, hG.ncard_neighborSet_eq_bLeft_zero hx₀]
    have hY_y : Y.ncard = (1 + b1) + (G.distSphere y₀' 3).ncard := by
      have hY_eq : Y = G.distSphere y₀' 1 ∪ G.distSphere y₀' 3 := by
        ext u; simp only [Set.mem_union, hG.2.1.mem_distSphere_iff]
        have hor := hG.1.mem_or_mem u
        have hdisj := hG.1.1.1
        have hev := (hG.symm.1.even_dist_iff hG.2.1 y₀' u).mp
        have hle : G.dist y₀' u ≤ 3 := hecc_y₀' ▸ hy₀'_reg.dist_le_eccentVal u
        constructor
        · intro huY
          have hne_ev : ¬ Even (G.dist y₀' u) := fun h ↦
            Set.disjoint_left.mp hdisj huY ((hev h).mp hy₀')
          interval_cases hd : G.dist y₀' u
          · exact absurd (by decide : Even 0) hne_ev
          · exact Or.inl rfl
          · exact absurd (by decide : Even 2) hne_ev
          · exact Or.inr rfl
        · rintro (h1 | h3) <;> rcases hor with huY | huY'
          · exact huY
          · exfalso
            have he := (hG.symm.1.even_dist_iff hG.2.1 y₀' u).mpr ⟨fun _ ↦ huY', fun _ ↦ hy₀'⟩
            simp only [h1] at he
            exact absurd he (by decide)
          · exact huY
          · exfalso
            have he := (hG.symm.1.even_dist_iff hG.2.1 y₀' u).mpr ⟨fun _ ↦ huY', fun _ ↦ hy₀'⟩
            simp only [h3] at he
            exact absurd he (by decide)
      rw [hY_eq, Set.ncard_union_eq (hdisj_y 1 3 (by omega)) (Set.toFinite _) (Set.toFinite _),
        distSphere_one, hG.ncard_neighborSet_eq_bRight_zero hy₀', hb'0_eq]
    have hY'_y : Y'.ncard = 1 + (1 + b1) * (b0 - 1) := by
      have hY'_eq : Y' = G.distSphere y₀' 0 ∪ G.distSphere y₀' 2 := by
        ext u; simp only [Set.mem_union, hG.2.1.mem_distSphere_iff]
        have hy_iff : u ∈ Y' ↔ Even (G.dist y₀' u) := by
          rw [hG.symm.1.even_dist_iff hG.2.1 y₀' u]
          simp only [hy₀', true_iff]
        rw [hy_iff]
        have hle : G.dist y₀' u ≤ 3 := hecc_y₀' ▸ hy₀'_reg.dist_le_eccentVal u
        constructor
        · intro hev
          obtain ⟨k, hk⟩ := hev
          omega
        · rintro (h0 | h2)
          · rw [h0]; decide
          · rw [h2]; decide
      rw [hY'_eq, Set.ncard_union_eq (hdisj_y 0 2 (by omega)) (Set.toFinite _) (Set.toFinite _),
        SimpleGraph.distSphere_zero G, Set.ncard_singleton, hs'2]
    have hs3_eq : (G.distSphere x₀ 3).ncard = b1 * (b0 - 1) := by
      have h1 : b0 + (G.distSphere x₀ 3).ncard = 1 + (1 + b1) * (b0 - 1) := by
        rw [← hY'_x, hY'_y]
      have h1z := congrArg (Nat.cast : ℕ → ℤ) h1
      push_cast at h1z
      rw [Nat.cast_sub (by omega : 1 ≤ b0)] at h1z
      have hresz : ((G.distSphere x₀ 3).ncard : ℤ) = (b1 : ℤ) * ((b0 : ℤ) - 1) := by
        linear_combination h1z
      zify [show 1 ≤ b0 by omega]
      exact hresz
    have hc3_rel : (b0 - 1) * c3 = b0 * b2 := by
      have h1 : b1 * ((b0 - 1) * c3) = b1 * (b0 * b2) := by
        calc b1 * ((b0 - 1) * c3)
            = (b1 * (b0 - 1)) * c3 := by ring
          _ = (G.distSphere x₀ 3).ncard * c3 := by rw [← hs3_eq]
          _ = b0 * b1 * b2 := hs3_mul
          _ = b1 * (b0 * b2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hb1_pos h1
    have hb2_eq : b2 = b0 - 1 := by
      have hY_eq : 1 + b0 * b1 + (G.distSphere x₀ 4).ncard =
          (1 + b1) + (G.distSphere y₀' 3).ncard := by
        rw [← hY_x, hY_y]
      have hmul_b0 := congrArg (· * b0) hY_eq
      have hb3_z : (b3 : ℤ) = 1 + (b1 : ℤ) - c3 := by omega
      have h_s4_b0 : ((G.distSphere x₀ 4).ncard : ℤ) * b0 =
          (b1 : ℤ) * ((b0 : ℤ) - 1) * (1 + (b1 : ℤ)) - (b1 : ℤ) * (b0 : ℤ) * b2 := by
        have h1 : ((G.distSphere x₀ 4).ncard : ℤ) * b0 =
            ((G.distSphere x₀ 3).ncard : ℤ) * b3 := by exact_mod_cast hs4_mul
        have h2 : ((G.distSphere x₀ 3).ncard : ℤ) = (b1 : ℤ) * ((b0 : ℤ) - 1) := by
          have := congrArg (Nat.cast : ℕ → ℤ) hs3_eq
          push_cast at this
          rw [Nat.cast_sub (by omega)] at this
          exact this
        have h3 : ((b0 : ℤ) - 1) * c3 = (b0 : ℤ) * b2 := by
          have := congrArg (Nat.cast : ℕ → ℤ) hc3_rel
          push_cast at this
          rw [Nat.cast_sub (by omega)] at this
          exact this
        rw [h1, h2, hb3_z]
        linear_combination -(b1 : ℤ) * h3
      have h_s'3_b0 : ((G.distSphere y₀' 3).ncard : ℤ) * b0 =
          (1 + (b1 : ℤ)) * ((b0 : ℤ) - 1) * b1 := by
        have := congrArg (Nat.cast : ℕ → ℤ) hs'3_mul
        push_cast at this
        rw [Nat.cast_sub (by omega)] at this
        exact this
      have hcast := congrArg (Nat.cast : ℕ → ℤ) hmul_b0
      push_cast at hcast
      have hprod_z : (b0 : ℤ) * (b1 : ℤ) * ((b0 : ℤ) - 1 - b2) = 0 := by
        linear_combination hcast - h_s4_b0 + h_s'3_b0
      have hb0b1_ne : (b0 : ℤ) * (b1 : ℤ) ≠ 0 := by positivity
      have hdiff0 : (b0 : ℤ) - 1 - b2 = 0 :=
        (mul_eq_zero.mp hprod_z).resolve_left hb0b1_ne
      omega
    have hc3_eq_b0 : c3 = b0 := by
      rw [hb2_eq, mul_comm b0 (b0 - 1)] at hc3_rel
      exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hb0_ge2) hc3_rel
    have hd2 := (hG.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega)).mp hhom
      2 le_rfl (by omega)
    simp only [deltaScalar_def, show Even 2 by decide, ↓reduceIte, hc'2, Nat.cast_one, sub_self,
      mul_zero, sub_zero, mul_eq_zero] at hd2
    rcases hd2 with hb1_1 | hc3_1
    · have hb1_eq1 : b1 = 1 := by
        have h : (b1 : ℤ) - 1 = 0 := hb1_1
        omega
      omega
    · have hc3_eq1 : c3 = 1 := by
        have h : (c3 : ℤ) - 1 = 0 := hc3_1
        omega
      omega
  omega

/-- **Main Characterization Theorem (Section 5, line 672)**:
Let `G` be a `(Y, Y')`-bipartite distance-regularized graph. The following are equivalent:
1. `G` is `2`-`Y`-homogeneous with `D = 4` and `c'_2 = 1`;
2. `G` is isomorphic (via a graph isomorphism mapping `Y` to `Set.range Sum.inl`) to the
   subdivision graph of the complete bipartite graph $K_{n,n}$ for some $n \ge 2$. -/
theorem isTwoYHomogeneous_eccentLeft_four_cRight_two_iff_subdivision_knn
    {V : Type*} [Finite V] {G : SimpleGraph V} {Y Y' : Set V}
    (hG : IsBipartiteDistanceRegularized G Y Y') :
    (IsTwoYHomogeneous G Y Y' ∧ eccentLeft G Y Y' = 4 ∧ cRight G Y Y' 2 = 1) ↔
      ∃ n : ℕ, 2 ≤ n ∧
        ∃ e : G ≃g subdivisionGraph (completeBipartiteGraph n n),
          e '' Y = Set.range (Sum.inl : (Fin n ⊕ Fin n) →
            (Fin n ⊕ Fin n) ⊕ (completeBipartiteGraph n n).edgeSet) := by
  have := Fintype.ofFinite V
  classical
  let _ := bipartitePartMembership G Y Y'
  constructor
  · rintro ⟨hhom, hD, hc'2⟩
    have hD' : eccentRight G Y Y' = 4 :=
      hG.eccentRight_eq_four_of_eccentLeft_eq_four_of_cRight_two_eq_one hhom hD hc'2
    obtain ⟨hsp, hQS, _, _, ht_lt, _⟩ :=
      isBipartiteDistanceRegularized_to_quasiSymmetric_spbibd hG hD hD'
    rw [hc'2] at hQS
    set b0 := bLeft G Y Y' 0
    set b1 := bLeft G Y Y' 1
    set c2 := cLeft G Y Y' 2
    set c3 := cLeft G Y Y' 3
    set b0' := b1 + 1
    have hsp' : IsSPBIBD (BipartitePart Y) (BipartitePart Y')
        (1 + b0 * b1 / c2 + b0 * b1 * bLeft G Y Y' 2 * bLeft G Y Y' 3 /
          (c2 * c3 * cLeft G Y Y' 4))
        (b0 + b0 * b1 * bLeft G Y Y' 2 / (c2 * c3))
        b0 b0' c2 0 (b0' - 1) c3 := by
      simpa only [b0', Nat.add_sub_cancel] using hsp
    let he_iso := hG.1.leviGraphIso
    have heY : he_iso '' Set.range Sum.inl = Y := hG.1.leviGraphIso_image_inl
    have heY' : he_iso '' Set.range Sum.inr = Y' := hG.1.leviGraphIso_image_inr
    have hhom_levi : IsTwoYHomogeneous
        (Configuration.leviGraph (BipartitePart Y) (BipartitePart Y'))
        (Set.range (Sum.inl : BipartitePart Y → BipartitePart Y ⊕ BipartitePart Y'))
        (Set.range (Sum.inr : BipartitePart Y' → BipartitePart Y ⊕ BipartitePart Y')) := by
      have h1 := Iso.isTwoYHomogeneous he_iso.symm
        (fun x₁ x₂ hx₁ hx₂ ↦ by rw [← hG.eccentLeft_eq hx₁, ← hG.eccentLeft_eq hx₂]) hhom
      have himg1 : he_iso.symm '' Y =
          Set.range (Sum.inl : BipartitePart Y → BipartitePart Y ⊕ BipartitePart Y') := by
        calc he_iso.symm '' Y
            = he_iso.symm '' (he_iso '' Set.range Sum.inl) := congrArg (he_iso.symm '' ·) heY.symm
          _ = Set.range Sum.inl := by rw [Set.image_image]; simp
      have himg2 : he_iso.symm '' Y' =
          Set.range (Sum.inr : BipartitePart Y' → BipartitePart Y ⊕ BipartitePart Y') := by
        calc he_iso.symm '' Y'
            = he_iso.symm '' (he_iso '' Set.range Sum.inr) := congrArg (he_iso.symm '' ·) heY'.symm
          _ = Set.range Sum.inr := by rw [Set.image_image]; simp
      rwa [himg1, himg2] at h1
    have hb1_pos : 0 < b1 := hG.pos_bLeft (by rw [hD]; omega)
    have h1_lt_b0' : 1 < b0' := by
      dsimp only [b0']
      exact Nat.succ_lt_succ hb1_pos
    have hb0'_eq2 : b0' = 2 := by
      by_contra hne2
      exact (prop_P1_almost_and_not_twoYHomogeneous hsp' hQS (by omega : 3 ≤ b0')
        ht_lt.ne).2 hhom_levi
    obtain ⟨hk2_iff, _⟩ := prop_k2_iff_subdivisionGraph_krr hsp' hQS h1_lt_b0' ht_lt.ne
    obtain ⟨hb0_ge2, e_sub, he_sub⟩ := hk2_iff.mp hb0'_eq2
    refine ⟨b0, hb0_ge2, he_iso.symm.trans e_sub, ?_⟩
    have htrans_fn : ((he_iso.symm.trans e_sub :
        G ≃g subdivisionGraph (completeBipartiteGraph b0 b0)) : V → _) = e_sub ∘ he_iso.symm :=
      rfl
    rw [htrans_fn, Set.image_comp]
    have himg1 : he_iso.symm '' Y = Set.range Sum.inl := by
      calc he_iso.symm '' Y
          = he_iso.symm '' (he_iso '' Set.range Sum.inl) := congrArg (he_iso.symm '' ·) heY.symm
        _ = Set.range Sum.inl := by rw [Set.image_image]; simp
    rw [himg1, he_sub]
  · rintro ⟨n, hn2, e, heY⟩
    obtain ⟨hsp, hQS⟩ := kNNDesign_isQuasiSymmetricSPBIBD hn2
    obtain ⟨hbip_k, hp_params, hB_params⟩ :=
      isBipartiteDistanceRegularized_leviGraph hsp hQS Nat.one_pos (by decide) (by decide)
    have hhom_k : IsTwoYHomogeneous
        (Configuration.leviGraph (Fin n ⊕ Fin n) (Fin n × Fin n))
        (Set.range (Sum.inl : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)))
        (Set.range (Sum.inr : (Fin n × Fin n) → (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n))) :=
      prop_k2_isTwoYHomogeneous hsp hQS (by decide)
    let iso_k := kNNDesignLeviIso n
    let H := subdivisionGraph (completeBipartiteGraph n n)
    let Y_H : Set ((Fin n ⊕ Fin n) ⊕ (completeBipartiteGraph n n).edgeSet) :=
      Set.range Sum.inl
    let Y'_H : Set ((Fin n ⊕ Fin n) ⊕ (completeBipartiteGraph n n).edgeSet) :=
      Set.range Sum.inr
    have hiso_inr : iso_k '' Set.range (Sum.inr : (Fin n × Fin n) →
        (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)) = Y'_H := by
      ext x
      simp only [iso_k, kNNDesignLeviIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Y'_H,
        Set.mem_image, Set.mem_range, exists_exists_eq_and, Sum.map_inr]
      constructor
      · rintro ⟨ij, rfl⟩
        exact ⟨⟨s(Sum.inl ij.1, Sum.inr ij.2), trivial⟩, rfl⟩
      · rintro ⟨edge, rfl⟩
        rcases edge with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b =>
          cases a with
          | inl i =>
            cases b with
            | inl _ => exact False.elim hs
            | inr j => exact ⟨(i, j), rfl⟩
          | inr j =>
            cases b with
            | inl i => exact ⟨(i, j), by simp [Sym2.eq_swap]⟩
            | inr _ => exact False.elim hs
    have heY' : e '' Y' = Y'_H := by
      have hpart_H : IsBipartitePartition H Y_H Y'_H :=
        subdivisionGraph_isBipartitePartition (completeBipartiteGraph n n)
          ⟨Sum.inl ⟨0, by omega⟩⟩
          ⟨s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩),
            by simp [SimpleGraph.mem_edgeSet]⟩
      ext x
      constructor
      · rintro ⟨u, huY', rfl⟩
        rcases hpart_H.mem_or_mem (e u) with hxY | hxY'
        · exfalso
          dsimp only [Y_H] at hxY
          rw [← heY] at hxY
          obtain ⟨w, hwY, hwu⟩ := hxY
          have hweq : w = u := e.injective hwu
          exact Set.disjoint_left.mp hG.1.1.1 (hweq ▸ hwY) huY'
        · exact hxY'
      · intro hxY'
        rcases hG.1.mem_or_mem (e.symm x) with huY | huY'
        · exfalso
          have hxY : x ∈ Y_H := by
            dsimp only [Y_H]
            rw [← heY]
            exact ⟨e.symm x, huY, e.apply_symm_apply x⟩
          exact Set.disjoint_left.mp hpart_H.1.1 hxY hxY'
        · exact ⟨e.symm x, huY', e.apply_symm_apply x⟩
    let phi : Configuration.leviGraph (Fin n ⊕ Fin n) (Fin n × Fin n) ≃g G :=
      iso_k.trans e.symm
    have hphi_fn : (phi : (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n) → V) =
        e.symm ∘ iso_k := rfl
    have hphi_inl : phi '' Set.range (Sum.inl : (Fin n ⊕ Fin n) →
        (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)) = Y := by
      rw [hphi_fn, Set.image_comp, kNNDesignLeviIso_image_inl, ← heY, Set.image_image]
      simp
    have hphi_inr : phi '' Set.range (Sum.inr : (Fin n × Fin n) →
        (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)) = Y' := by
      rw [hphi_fn, Set.image_comp, hiso_inr, ← heY', Set.image_image]
      simp
    let p₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
    let B₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hp₀Y : phi (Sum.inl p₀) ∈ Y := hphi_inl ▸ ⟨Sum.inl p₀, ⟨p₀, rfl⟩, rfl⟩
    have hB₀Y' : phi (Sum.inr B₀) ∈ Y' := hphi_inr ▸ ⟨Sum.inr B₀, ⟨B₀, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hphi_inl, ← hphi_inr]
      exact Iso.isTwoYHomogeneous phi
        (fun x₁ x₂ hx₁ hx₂ ↦ by rw [← hbip_k.eccentLeft_eq hx₁, ← hbip_k.eccentLeft_eq hx₂]) hhom_k
    · have h1 := Iso.eccentVal_eq phi (Sum.inl p₀)
      rw [hG.eccentLeft_eq hp₀Y, h1, (hp_params p₀).1]
    · rw [hG.cRight_eq hB₀Y', Iso.cParam_eq phi (hbip_k.2.2 (Sum.inr B₀)) (i := 2)
        (by rw [(hB_params B₀).1]; decide)]
      exact (hB_params B₀).2.2.2.1

end CompleteBipartiteSubdivision

end Papers.arxiv_2308_09011
