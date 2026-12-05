module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2312_11446.TwoRecursiveTCM
public import Papers.arxiv_2312_11446.ZeroImplications

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Good Choices, Triangular Choice Multigraph Reduction, and Uniformly Directed Lifts

This module formalizes Section 3.1 (and the lower-bound half of Theorem 1.5) of Wallace Peaslee,
Attila Sali, and Jun Yan, *An intermediate case of exponential multivalued forbidden matrix
configuration* (`arXiv:2312.11446v1`), under standard Lean axioms:

- **Strongly connected component counts (`sccCount`, `sccNonEdgeCount`, `nonEdgeCount`)**:
  exact valid `(0,1)`-column count `valid01Count_eq_scc` (`c(B, X) = n_t(B, X) + t(B, X) + 1`),
  upper bound `valid01Count_le` (`c(B, X) ≤ n(B, X) + |X| + 1`), and singleton-SCC / acyclic
  equality criteria `valid01Count_eq_of_scc_singleton` and `valid01Count_eq_of_isAcyclic`
  (Lemma 3.1).
- **Associated triangular choice multigraph (`Choice.toTCM`)**: Definition 3.2 associating a
  triangular choice multigraph `G_B` to every good choice `B`, edge-multiplicity and non-edge
  characterizations, and surjectivity `exists_goodChoice_toTCM`.
- **Sum rewrite identity (`sum_nonEdgeCount_mul_pow`)**: Lemma 3.3 rewriting
  `∑ X, n(B, X) (r - 2)^{m - |X|}` in terms of `(B.toTCM hB).tcmWeight ((r - 1) / (r - 2))`.
- **Good-choice upper bound and 2-recursive lower bound**: `forbChoice_isGood_le`, uniformly
  directed choices `Choice.IsUniformlyDirected`, `exists_perm_uniformlyDirected_goodChoice`, and
  the lower bound `forb_targetM_ge_maxTwoRecWeight` of Theorem 1.5.

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`):

- Lemma 3.1: `sccCount`, `sccNonEdgeCount`, `nonEdgeCount`,
  `valid01Count_eq_scc`, `valid01Count_le`, `valid01Count_eq_of_scc_singleton`,
  `valid01Count_eq_of_isAcyclic`.
- Equation (4): `forbChoice_le_add_sum_nonEdgeCount`,
  `forbChoice_eq_add_sum_nonEdgeCount_of_forall_isAcyclic`.
- Definition 3.2: `Choice.toTCM`, `Choice.toTCM_choice_eq_iff`,
  `exists_goodChoice_toTCM`.
- Lemma 3.3: `sum_nonEdgeCount_mul_pow`.
- Section 3.1 proof of Theorem 1.5: `forbChoice_isGood_le`,
  `Choice.IsUniformlyDirected`, `exists_perm_uniformlyDirected_goodChoice`,
  `forb_targetM_ge_maxTwoRecWeight`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2312_11446

section GoodChoiceSCC

private lemma card_triple {V : Type*} [DecidableEq V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ({i, j, k} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private lemma zeroImpDigraph_adj_iff_exists {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (i j : ↥X) :
    (zeroImpDigraph B X).Adj i j ↔
      ∃ k : ↥X, ∃ (hij : i.1 ≠ j.1) (hik : i.1 ≠ k.1) (hjk : j.1 ≠ k.1),
        let s : Finset (Fin m) := {i.1, j.1, k.1}
        let hs : s.card = 3 := card_triple hij hik hjk
        B.forbidsZeroAt s hs ⟨i.1, by simp [s]⟩ = true ∧
        B.forbidsZeroAt s hs ⟨j.1, by simp [s]⟩ = false := by
  classical
  rw [zeroImpDigraph_adj]
  change 0 < (Finset.univ.filter _).card ↔ _
  rw [Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma adj_of_restrict_true_false {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {s : Finset ↥X} (hs : s.card = 3) {a b : ↥s}
    (ha : (B.restrict X).forbidsZeroAt s hs a = true)
    (hb : (B.restrict X).forbidsZeroAt s hs b = false) :
    (zeroImpDigraph B X).Adj a.1 b.1 := by
  have hab_sub : a ≠ b := fun h ↦ by rw [← h, ha] at hb; exact Bool.noConfusion hb
  have hab : a.1 ≠ b.1 := fun h ↦ hab_sub (Subtype.ext h)
  have hsub : ({a.1, b.1} : Finset ↥X) ⊆ s :=
    Finset.insert_subset_iff.2 ⟨a.2, Finset.singleton_subset_iff.2 b.2⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1
    (by rw [Finset.card_sdiff_of_subset hsub, hs, Finset.card_pair hab])
  obtain ⟨hzs, hzn⟩ := Finset.mem_sdiff.1 (hz ▸ Finset.mem_singleton_self z)
  have hab_v : a.1.1 ≠ b.1.1 := Subtype.coe_ne_coe.2 hab
  have haz_v : a.1.1 ≠ z.1 := fun h ↦ hzn (by simp [Subtype.ext h.symm])
  have hbz_v : b.1.1 ≠ z.1 := fun h ↦ hzn (by simp [Subtype.ext h.symm])
  have hmap_card : (s.map ⟨Subtype.val, Subtype.val_injective⟩).card = 3 := by simpa using hs
  have hseq : ({a.1.1, b.1.1, z.1} : Finset (Fin m)) =
      s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [card_triple hab_v haz_v hbz_v, hmap_card])
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · exact Finset.mem_map.2 ⟨a.1, a.2, rfl⟩
    · rcases Finset.mem_insert.1 hx1 with rfl | hx2
      · exact Finset.mem_map.2 ⟨b.1, b.2, rfl⟩
      · rw [Finset.mem_singleton.1 hx2]; exact Finset.mem_map.2 ⟨z, hzs, rfl⟩
  rw [Choice.restrict_forbidsZeroAt] at ha hb
  exact (zeroImpDigraph_adj_iff_exists B X a.1 b.1).2 ⟨z, hab_v, haz_v, hbz_v,
    (B.forbidsZeroAt_congr hseq (card_triple hab_v haz_v hbz_v) hmap_card rfl).trans ha,
    (B.forbidsZeroAt_congr hseq (card_triple hab_v haz_v hbz_v) hmap_card rfl).trans hb⟩

private lemma mem_valid01Set_iff_zeroImpDigraph {m : ℕ} {B : Choice (Fin m)} (hB : B.IsGood)
    (X : Finset (Fin m)) (c : ↥X → Fin 2) :
    c ∈ valid01Set B X ↔ ∀ u v : ↥X, (zeroImpDigraph B X).Adj u v → c u = 0 → c v = 0 := by
  refine ⟨fun hc u v hadj ↦ (zeroImpDigraph_adj_imp_hasZeroImplication B X hadj).2 c hc,
    fun himp ↦ mem_valid01Set.2 fun s hs u ↦ ?_⟩
  by_contra hall; push Not at hall
  obtain ⟨⟨wT, hwT⟩, ⟨wF, hwF⟩⟩ := (hB.restrict X) s hs
  cases hbu : (B.restrict X).forbidsZeroAt s hs u with
  | true =>
    have hcu : c u.1 = 0 := Fin.ext (by have := hall u; simpa [forbTripleVec_apply, hbu] using this)
    have hwu : wF ≠ u := fun h ↦ by rw [h, hbu] at hwF; exact Bool.noConfusion hwF
    have hcw : c wF.1 = 1 :=
      Fin.ext (by have := hall wF; simpa [forbTripleVec_apply, hbu, hwu] using this)
    have h0 := himp u.1 wF.1 (adj_of_restrict_true_false hs hbu hwF) hcu
    rw [h0] at hcw; exact absurd hcw (by decide)
  | false =>
    have hcu : c u.1 = 1 := Fin.ext (by have := hall u; simpa [forbTripleVec_apply, hbu] using this)
    have hwu : wT ≠ u := fun h ↦ by rw [h, hbu] at hwT; exact Bool.noConfusion hwT
    have hcw : c wT.1 = 0 :=
      Fin.ext (by have := hall wT; simpa [forbTripleVec_apply, hbu, hwu] using this)
    have h0 := himp wT.1 u.1 (adj_of_restrict_true_false hs hwT hbu) hcw
    rw [h0] at hcu; exact absurd hcu (by decide)

/-- The number `t(B, X)` of strongly connected components of `zeroImpDigraph B X`. -/
@[expose] noncomputable def sccCount {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) : ℕ :=
  Nat.card (@Quiver.StronglyConnectedComponent ↥X ⟨(zeroImpDigraph B X).AdjHom⟩)

theorem sccCount_def {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    sccCount B X =
      Nat.card (@Quiver.StronglyConnectedComponent ↥X ⟨(zeroImpDigraph B X).AdjHom⟩) := rfl

/-- The number `n_t(B, X)` of unordered pairs of distinct strongly connected components of
`zeroImpDigraph B X` having no directed edge between them in either direction. -/
@[expose] noncomputable def sccNonEdgeCount {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) : ℕ :=
  {e : Sym2 (@Quiver.StronglyConnectedComponent ↥X ⟨(zeroImpDigraph B X).AdjHom⟩) |
    ¬ e.IsDiag ∧ ∀ C₁ C₂, e = s(C₁, C₂) →
      ∀ u v : ↥X,
        @Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩ u = C₁ →
        @Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩ v = C₂ →
        ¬ (zeroImpDigraph B X).Adj u v ∧ ¬ (zeroImpDigraph B X).Adj v u}.ncard

theorem sccNonEdgeCount_def {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    sccNonEdgeCount B X =
      {e : Sym2 (@Quiver.StronglyConnectedComponent ↥X ⟨(zeroImpDigraph B X).AdjHom⟩) |
        ¬ e.IsDiag ∧ ∀ C₁ C₂, e = s(C₁, C₂) →
          ∀ u v : ↥X,
            @Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩ u = C₁ →
            @Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩ v = C₂ →
            ¬ (zeroImpDigraph B X).Adj u v ∧ ¬ (zeroImpDigraph B X).Adj v u}.ncard := rfl

/-- The number `n(B, X)` of unordered pairs of distinct vertices in `X` having no directed edge
between them in either direction in `zeroImpDigraph B X`. -/
@[expose] noncomputable def nonEdgeCount {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) : ℕ :=
  {e : Sym2 ↥X |
    ¬ e.IsDiag ∧ ∀ u v : ↥X, e = s(u, v) →
      ¬ (zeroImpDigraph B X).Adj u v ∧ ¬ (zeroImpDigraph B X).Adj v u}.ncard

theorem nonEdgeCount_def {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    nonEdgeCount B X =
      {e : Sym2 ↥X |
        ¬ e.IsDiag ∧ ∀ u v : ↥X, e = s(u, v) →
          ¬ (zeroImpDigraph B X).Adj u v ∧ ¬ (zeroImpDigraph B X).Adj v u}.ncard := rfl

private lemma scc_no_edge_iff_condensation {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    {C₁ C₂ : @Quiver.StronglyConnectedComponent ↥X ⟨(zeroImpDigraph B X).AdjHom⟩}
    (hne : C₁ ≠ C₂) :
    (∀ u v : ↥X,
      @Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩ u = C₁ →
      @Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩ v = C₂ →
      ¬ (zeroImpDigraph B X).Adj u v ∧ ¬ (zeroImpDigraph B X).Adj v u) ↔
    ¬ (zeroImpDigraph B X).condensation.Adj C₁ C₂ ∧
      ¬ (zeroImpDigraph B X).condensation.Adj C₂ C₁ :=
  ⟨fun h ↦ ⟨fun ⟨_, u, v, hu, hv, hadj⟩ ↦ (h u v hu hv).1 hadj,
      fun ⟨_, v, u, hv, hu, hadj⟩ ↦ (h u v hu hv).2 hadj⟩,
    fun ⟨h1, h2⟩ u v hu hv ↦ ⟨fun hadj ↦ h1 ⟨hne, u, v, hu, hv, hadj⟩,
      fun hadj ↦ h2 ⟨hne.symm, v, u, hv, hu, hadj⟩⟩⟩

private lemma valid01_const_on_scc {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    {c : ↥X → Fin 2} (hc : c ∈ valid01Set B X) {u v : ↥X}
    (huv : @Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩ u =
      @Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩ v) :
    c u = c v := by
  obtain ⟨h1, h2⟩ := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff).1 huv
  have hreach : ∀ {a b : ↥X}, ReflTransGen (zeroImpDigraph B X).Adj a b → c a = 0 → c b = 0 := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hadj ih =>
      exact fun hca ↦ (zeroImpDigraph_adj_imp_hasZeroImplication B X hadj).2 c hc (ih hca)
  rcases fin2_eq_zero_or_one (c u) with hu0 | hu1
  · exact hu0.trans (hreach h1 hu0).symm
  · rcases fin2_eq_zero_or_one (c v) with hv0 | hv1
    · exact absurd (hreach h2 hv0) (by rw [hu1]; decide)
    · exact hu1.trans hv1.symm

private lemma good_trichotomy_mid {m : ℕ} {B : Choice (Fin m)} (hB : B.IsGood)
    {X : Finset (Fin m)} {x y z : ↥X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (zeroImpDigraph B X).Adj x z ∨ (zeroImpDigraph B X).Adj z x ∨
      (zeroImpDigraph B X).Adj y x ∨ (zeroImpDigraph B X).Adj z y := by
  classical
  let s : Finset ↥X := {x, y, z}
  have hs : s.card = 3 := card_triple hxy hxz hyz
  obtain ⟨⟨uT, huT⟩, ⟨uF, huF⟩⟩ := (hB.restrict X) s hs
  have hmT : uT.1 = x ∨ uT.1 = y ∨ uT.1 = z := by
    simpa only [s, Finset.mem_insert, Finset.mem_singleton] using uT.2
  have hmF : uF.1 = x ∨ uF.1 = y ∨ uF.1 = z := by
    simpa only [s, Finset.mem_insert, Finset.mem_singleton] using uF.2
  cases hbx : (B.restrict X).forbidsZeroAt s hs ⟨x, by simp [s]⟩ <;>
    cases hby : (B.restrict X).forbidsZeroAt s hs ⟨y, by simp [s]⟩ <;>
    cases hbz : (B.restrict X).forbidsZeroAt s hs ⟨z, by simp [s]⟩
  · rcases hmT with h | h | h
    · have : uT = ⟨x, by simp [s]⟩ := Subtype.ext h; rw [this, hbx] at huT; cases huT
    · have : uT = ⟨y, by simp [s]⟩ := Subtype.ext h; rw [this, hby] at huT; cases huT
    · have : uT = ⟨z, by simp [s]⟩ := Subtype.ext h; rw [this, hbz] at huT; cases huT
  · exact Or.inr (Or.inl (adj_of_restrict_true_false hs hbz hbx))
  · exact Or.inr (Or.inr (Or.inl (adj_of_restrict_true_false hs hby hbx)))
  · exact Or.inr (Or.inl (adj_of_restrict_true_false hs hbz hbx))
  · exact Or.inl (adj_of_restrict_true_false hs hbx hbz)
  · exact Or.inr (Or.inr (Or.inr (adj_of_restrict_true_false hs hbz hby)))
  · exact Or.inl (adj_of_restrict_true_false hs hbx hbz)
  · rcases hmF with h | h | h
    · have : uF = ⟨x, by simp [s]⟩ := Subtype.ext h; rw [this, hbx] at huF; cases huF
    · have : uF = ⟨y, by simp [s]⟩ := Subtype.ext h; rw [this, hby] at huF; cases huF
    · have : uF = ⟨z, by simp [s]⟩ := Subtype.ext h; rw [this, hbz] at huF; cases huF

/-- For every good choice `B` on `Fin m` and `X ⊆ [m]`, `c(B, X) = n_t(B, X) + t(B, X) + 1`. -/
theorem valid01Count_eq_scc {m : ℕ} {B : Choice (Fin m)} (hB : B.IsGood)
    (X : Finset (Fin m)) :
    valid01Count B X = sccNonEdgeCount B X + sccCount B X + 1 := by
  let D := zeroImpDigraph B X
  let mk : ↥X → @Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩ :=
    @Quiver.StronglyConnectedComponent.mk ↥X ⟨D.AdjHom⟩
  have hsurj : Function.Surjective mk :=
    @Quiver.StronglyConnectedComponent.mk_surjective ↥X ⟨D.AdjHom⟩
  rcases @nonempty_fintype (@Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩)
    (Finite.of_surjective mk hsurj) with ⟨_⟩
  classical
  let t := Fintype.card (@Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩)
  have ht_eq : sccCount B X = t := by
    rw [sccCount_def]; exact Nat.card_eq_fintype_card
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin).1 (Digraph.isAcyclic_condensation D)
  let C : Fin t ≃ @Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩ := σ.symm
  have hord : ∀ ⦃a b : Fin t⦄, D.condensation.Adj (C a) (C b) → a < b := fun _ _ hadj ↦ by
    simpa [C] using hσ hadj
  have hord_mk : ∀ ⦃u v : ↥X⦄, D.Adj u v → σ (mk u) ≤ σ (mk v) := fun u v hadj ↦ by
    by_cases heq : mk u = mk v
    · exact le_of_eq (congrArg σ heq)
    · exact le_of_lt (hσ ⟨heq, u, v, rfl, rfl, hadj⟩)
  let S : Finset (Fin t × Fin t) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ ¬ D.condensation.Adj (C p.1) (C p.2)
  have hS_consec : ∀ ⦃a b : Fin t⦄, (a, b) ∈ S → b.1 = a.1 + 1 := by
    intro a b hp
    obtain ⟨hab, hno⟩ := (Finset.mem_filter.1 hp).2
    have hab_val : a.1 < b.1 := Fin.lt_def.1 hab
    by_contra hne
    have hlt : a.1 + 1 < b.1 := by omega
    let mid : Fin t := ⟨a.1 + 1, by have := b.2; omega⟩
    have ham : a < mid := Fin.lt_def.2 (by dsimp [mid]; omega)
    have hmb : mid < b := Fin.lt_def.2 hlt
    obtain ⟨x, hx⟩ := hsurj (C a)
    obtain ⟨y, hy⟩ := hsurj (C mid)
    obtain ⟨z, hz⟩ := hsurj (C b)
    have hxy : x ≠ y := fun h ↦ ham.ne (C.injective (hx.symm.trans (h ▸ hy)))
    have hxz : x ≠ z := fun h ↦ hab.ne (C.injective (hx.symm.trans (h ▸ hz)))
    have hyz : y ≠ z := fun h ↦ hmb.ne (C.injective (hy.symm.trans (h ▸ hz)))
    rcases good_trichotomy_mid hB hxy hxz hyz with hadj | hadj | hadj | hadj
    · exact hno ⟨C.injective.ne hab.ne, x, z, hx, hz, hadj⟩
    · exact not_lt_of_gt hab (hord ⟨C.injective.ne hab.ne', z, x, hz, hx, hadj⟩)
    · exact not_lt_of_gt ham (hord ⟨C.injective.ne ham.ne', y, x, hy, hx, hadj⟩)
    · exact not_lt_of_gt hmb (hord ⟨C.injective.ne hmb.ne', z, y, hz, hy, hadj⟩)
  have hS_card : S.card = sccNonEdgeCount B X := by
    rw [sccNonEdgeCount_def]
    let E : Finset (Sym2 (@Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩)) :=
      Finset.univ.filter fun e ↦
        ¬ e.IsDiag ∧ ∀ C₁ C₂, e = s(C₁, C₂) →
          ∀ u v : ↥X, mk u = C₁ → mk v = C₂ → ¬ D.Adj u v ∧ ¬ D.Adj v u
    have hset : {e : Sym2 (@Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩) |
        ¬ e.IsDiag ∧ ∀ C₁ C₂, e = s(C₁, C₂) →
          ∀ u v : ↥X, mk u = C₁ → mk v = C₂ → ¬ D.Adj u v ∧ ¬ D.Adj v u} =
        (E : Set (Sym2 (@Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩))) := by
      ext e; simp [E]
    rw [hset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun p _ ↦ s(C p.1, C p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hlt, hno⟩ := (Finset.mem_filter.1 hp).2
      have hne : C p.1 ≠ C p.2 := C.injective.ne hlt.ne
      have hboth := (scc_no_edge_iff_condensation B X hne).2
        ⟨hno, fun hadj ↦ not_lt_of_gt hlt (hord hadj)⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.2 hne, ?_⟩
      intro C₁ C₂ heq u v hu hv
      rcases Sym2.eq_iff.1 heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hboth u v hu hv
      · exact (hboth v u hv hu).symm
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.1 hp₁).2.1
      have h2 := (Finset.mem_filter.1 hp₂).2.1
      rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (C.injective ha) (C.injective hb)
      · have hab := C.injective ha; have hba := C.injective hb; omega
    · intro e he
      obtain ⟨hnd, hno_v⟩ := (Finset.mem_filter.1 he).2
      induction e using Sym2.ind with | _ c₁ c₂ =>
        have hne : c₁ ≠ c₂ := Sym2.mk_isDiag_iff.not.1 hnd
        have hboth := (scc_no_edge_iff_condensation B X hne).1 (hno_v c₁ c₂ rfl)
        rcases lt_or_gt_of_ne (σ.injective.ne hne) with hlt | hgt
        · exact ⟨(σ c₁, σ c₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt,
            by dsimp only [C]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hboth.1⟩,
            by simp [C]⟩
        · exact ⟨(σ c₂, σ c₁), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt,
            by dsimp only [C]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hboth.2⟩,
            by simp [C, Sym2.eq_swap]⟩
  let colAll1 : ↥X → Fin 2 := fun _ ↦ 1
  let colThresh : Fin t → (↥X → Fin 2) := fun i u ↦ if σ (mk u) < i then 1 else 0
  let colSwap : ↥S → (↥X → Fin 2) := fun p u ↦
    if σ (mk u) < p.1.1 ∨ σ (mk u) = p.1.2 then 1 else 0
  have hall1_mem : colAll1 ∈ valid01Set B X :=
    (mem_valid01Set_iff_zeroImpDigraph hB X _).2 fun _ _ _ h0 ↦ absurd h0 (by decide)
  have hthresh_mem : ∀ i : Fin t, colThresh i ∈ valid01Set B X := fun i ↦
    (mem_valid01Set_iff_zeroImpDigraph hB X _).2 fun u v hadj hcu ↦ by
      have hge : i ≤ σ (mk u) := not_lt.1 fun hlt ↦ by simp [colThresh, hlt] at hcu
      simp [colThresh, not_lt_of_ge (hge.trans (hord_mk hadj))]
  have hswap_mem : ∀ p : ↥S, colSwap p ∈ valid01Set B X := fun p ↦
    (mem_valid01Set_iff_zeroImpDigraph hB X _).2 fun u v hadj hcu ↦ by
      have hconsec : p.1.2.1 = p.1.1.1 + 1 := hS_consec p.2
      obtain ⟨hlt_p, hno_p⟩ := (Finset.mem_filter.1 p.2).2
      have hle := hord_mk hadj
      have hu_ge : p.1.1 ≤ σ (mk u) := not_lt.1 fun hlt ↦ by simp [colSwap, hlt] at hcu
      have hu_ne : σ (mk u) ≠ p.1.2 := fun heq ↦ by simp [colSwap, heq] at hcu
      by_contra hcv_ne
      have hcv1 : colSwap p v = 1 := by omega
      have hv_cond : σ (mk v) < p.1.1 ∨ σ (mk v) = p.1.2 := by
        by_contra hnot; simp [colSwap, hnot] at hcv1
      rcases hv_cond with hv_lt | hv_eq
      · exact not_lt_of_ge (hu_ge.trans hle) hv_lt
      · have hu_le_b : (σ (mk u)).1 ≤ p.1.2.1 := Fin.le_def.1 (hv_eq ▸ hle)
        have hu_ge_a : p.1.1.1 ≤ (σ (mk u)).1 := Fin.le_def.1 hu_ge
        have hu_ne_b : (σ (mk u)).1 ≠ p.1.2.1 := fun h ↦ hu_ne (Fin.ext h)
        have hu_eq_a : σ (mk u) = p.1.1 := Fin.ext (by omega)
        exact hno_p ⟨C.injective.ne hlt_p.ne, u, v,
          by simpa [C] using congrArg C hu_eq_a, by simpa [C] using congrArg C hv_eq, hadj⟩
  let toCol : Option (Fin t ⊕ ↥S) → ↥(valid01Set B X)
    | none => ⟨colAll1, hall1_mem⟩
    | some (Sum.inl i) => ⟨colThresh i, hthresh_mem i⟩
    | some (Sum.inr p) => ⟨colSwap p, hswap_mem p⟩
  have hbij : Function.Bijective toCol := by
    have hval_on_C : ∀ k : Fin t, ∃ u : ↥X, σ (mk u) = k := fun k ↦ by
      obtain ⟨u, hu⟩ := hsurj (C k); exact ⟨u, by simp [hu, C]⟩
    constructor
    · intro x₁ x₂ heq
      have hfun : (toCol x₁).1 = (toCol x₂).1 := congrArg Subtype.val heq
      rcases x₁ with _ | (i₁ | p₁) <;> rcases x₂ with _ | (i₂ | p₂)
      · rfl
      · obtain ⟨u, hu⟩ := hval_on_C i₂
        have h := congrFun hfun u; simp [toCol, colAll1, colThresh, hu] at h
      · obtain ⟨u, hu⟩ := hval_on_C p₂.1.1
        have h := congrFun hfun u
        simp [toCol, colAll1, colSwap, hu, (Finset.mem_filter.1 p₂.2).2.1.ne] at h
      · obtain ⟨u, hu⟩ := hval_on_C i₁
        have h := congrFun hfun u; simp [toCol, colAll1, colThresh, hu] at h
      · congr 2; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨u, hu⟩ := hval_on_C i₁
          have h := congrFun hfun u; simp [toCol, colThresh, hu, hlt] at h
        · obtain ⟨u, hu⟩ := hval_on_C i₂
          have h := congrFun hfun u; simp [toCol, colThresh, hu, hgt] at h
      · exfalso
        have hlt_p := (Finset.mem_filter.1 p₂.2).2.1
        by_cases hi : p₂.1.1 < i₁
        · obtain ⟨u, hu⟩ := hval_on_C p₂.1.1
          have h := congrFun hfun u; simp [toCol, colThresh, colSwap, hu, hi, hlt_p.ne] at h
        · obtain ⟨u, hu⟩ := hval_on_C p₂.1.2
          have h := congrFun hfun u
          simp [toCol, colThresh, colSwap, hu, not_lt_of_ge ((not_lt.1 hi).trans hlt_p.le)] at h
      · obtain ⟨u, hu⟩ := hval_on_C p₁.1.1
        have h := congrFun hfun u
        simp [toCol, colAll1, colSwap, hu, (Finset.mem_filter.1 p₁.2).2.1.ne] at h
      · exfalso
        have hlt_p := (Finset.mem_filter.1 p₁.2).2.1
        by_cases hi : p₁.1.1 < i₂
        · obtain ⟨u, hu⟩ := hval_on_C p₁.1.1
          have h := congrFun hfun u; simp [toCol, colThresh, colSwap, hu, hi, hlt_p.ne] at h
        · obtain ⟨u, hu⟩ := hval_on_C p₁.1.2
          have h := congrFun hfun u
          simp [toCol, colThresh, colSwap, hu, not_lt_of_ge ((not_lt.1 hi).trans hlt_p.le)] at h
      · congr 2; apply Subtype.ext
        have h1_lt := (Finset.mem_filter.1 p₁.2).2.1
        have h2_lt := (Finset.mem_filter.1 p₂.2).2.1
        have ha : p₁.1.1 = p₂.1.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨u, hu⟩ := hval_on_C p₁.1.1
            have h := congrFun hfun u
            simp [toCol, colSwap, hu, hlt, h1_lt.ne, (hlt.trans h2_lt).ne] at h
          · obtain ⟨u, hu⟩ := hval_on_C p₂.1.1
            have h := congrFun hfun u
            simp [toCol, colSwap, hu, hgt, h2_lt.ne, (hgt.trans h1_lt).ne] at h
        have hb : p₁.1.2 = p₂.1.2 := Fin.ext (by
          have c1 : p₁.1.2.1 = p₁.1.1.1 + 1 := hS_consec p₁.2
          have c2 : p₂.1.2.1 = p₂.1.1.1 + 1 := hS_consec p₂.2
          rw [c1, c2, ha])
        exact Prod.ext ha hb
    · rintro ⟨c, hc⟩
      let g : Fin t → Fin 2 := fun k ↦ c (Function.surjInv hsurj (C k))
      have hg : ∀ u : ↥X, c u = g (σ (mk u)) := fun u ↦ by
        apply valid01_const_on_scc B X hc
        change mk u = mk (Function.surjInv hsurj (C (σ (mk u))))
        rw [Equiv.symm_apply_apply σ (mk u)]
        exact (Function.surjInv_eq hsurj (mk u)).symm
      let Z : Finset (Fin t) := Finset.univ.filter fun k ↦ g k = 0
      by_cases hZ : Z.Nonempty
      · let i : Fin t := Z.min' hZ
        have hgi : g i = 0 := (Finset.mem_filter.1 (Finset.min'_mem Z hZ)).2
        have hlt_one : ∀ k : Fin t, k < i → g k = 1 := fun k hlt ↦
          (fin2_eq_zero_or_one (g k)).resolve_left fun hk0 ↦
            not_le_of_gt hlt (Finset.min'_le Z k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩))
        have hgt_zero_of_not_S : ∀ k : Fin t, i < k → (i, k) ∉ S → g k = 0 := fun k hlt hnS ↦ by
          have hadj_c : D.condensation.Adj (C i) (C k) :=
            Classical.byContradiction fun hno ↦
              hnS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hno⟩)
          obtain ⟨_, u, v, hu, hv, hadj⟩ := hadj_c
          have hcu : c u = 0 := by
            rw [hg u, show σ (mk u) = i by simpa [C] using congrArg σ hu, hgi]
          have hcv : c v = 0 := (zeroImpDigraph_adj_imp_hasZeroImplication B X hadj).2 c hc hcu
          rwa [hg v, show σ (mk v) = k by simpa [C] using congrArg σ hv] at hcv
        by_cases hex : ∃ b : Fin t, (i, b) ∈ S ∧ g b = 1
        · obtain ⟨b, hbS, hgb⟩ := hex
          refine ⟨some (Sum.inr ⟨(i, b), hbS⟩), Subtype.ext (funext fun u ↦ ?_)⟩
          dsimp only [toCol, colSwap]; rw [hg u]
          rcases lt_trichotomy (σ (mk u)) i with hlt | heq | hgt
          · simp [hlt, hlt_one _ hlt]
          · simp [heq, (Finset.mem_filter.1 hbS).2.1.ne, hgi]
          · by_cases hub : σ (mk u) = b
            · simp [hub, hgb]
            · have hnS : (i, σ (mk u)) ∉ S := fun hm ↦ hub (Fin.ext (by
                have c1 := hS_consec hm; have c2 := hS_consec hbS; omega))
              simp [not_lt_of_gt hgt, hub, hgt_zero_of_not_S _ hgt hnS]
        · push Not at hex
          refine ⟨some (Sum.inl i), Subtype.ext (funext fun u ↦ ?_)⟩
          dsimp only [toCol, colThresh]; rw [hg u]
          rcases lt_trichotomy (σ (mk u)) i with hlt | heq | hgt
          · simp [hlt, hlt_one _ hlt]
          · simp [heq, hgi]
          · by_cases hm : (i, σ (mk u)) ∈ S
            · rcases fin2_eq_zero_or_one (g (σ (mk u))) with h0 | h1
              · simp [not_lt_of_gt hgt, h0]
              · exact (hex _ hm h1).elim
            · simp [not_lt_of_gt hgt, hgt_zero_of_not_S _ hgt hm]
      · refine ⟨none, Subtype.ext (funext fun u ↦ ?_)⟩
        dsimp only [toCol, colAll1]; rw [hg u]
        exact ((fin2_eq_zero_or_one (g (σ (mk u)))).resolve_left fun h0 ↦
          hZ ⟨σ (mk u), Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩).symm
  have hcard : (valid01Set B X).card = Fintype.card (Option (Fin t ⊕ ↥S)) := by
    rw [← Fintype.card_coe]; exact (Fintype.card_of_bijective hbij).symm
  change (valid01Set B X).card = _
  rw [hcard, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    hS_card, ht_eq]
  omega

theorem sccCount_le_card {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    sccCount B X ≤ X.card := by
  rw [sccCount_def]
  simpa using Nat.card_le_card_of_surjective
    (@Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩)
    (@Quiver.StronglyConnectedComponent.mk_surjective ↥X ⟨(zeroImpDigraph B X).AdjHom⟩)

theorem sccNonEdgeCount_le_nonEdgeCount {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    sccNonEdgeCount B X ≤ nonEdgeCount B X := by
  let D := zeroImpDigraph B X
  let SCC := @Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩
  let mk : ↥X → SCC := @Quiver.StronglyConnectedComponent.mk ↥X ⟨D.AdjHom⟩
  have hsurj : Function.Surjective mk :=
    @Quiver.StronglyConnectedComponent.mk_surjective ↥X ⟨D.AdjHom⟩
  let rep : SCC → ↥X := Function.surjInv hsurj
  have hrep_inj : Function.Injective rep := Function.injective_surjInv hsurj
  rw [sccNonEdgeCount_def, nonEdgeCount_def]
  let A : Set (Sym2 SCC) := {e : Sym2 SCC |
    ¬ e.IsDiag ∧ ∀ C₁ C₂, e = s(C₁, C₂) →
      ∀ u v : ↥X, mk u = C₁ → mk v = C₂ → ¬ D.Adj u v ∧ ¬ D.Adj v u}
  let E : Set (Sym2 ↥X) := {e : Sym2 ↥X |
    ¬ e.IsDiag ∧ ∀ u v : ↥X, e = s(u, v) → ¬ D.Adj u v ∧ ¬ D.Adj v u}
  have hinj : Set.InjOn (Sym2.map rep) A :=
    fun _ _ _ _ h ↦ Sym2.map.injective hrep_inj h
  rw [← hinj.ncard_image]
  refine Set.ncard_le_ncard (fun e' ⟨e, ⟨hnd, hno⟩, heq⟩ ↦ ?_) (Set.toFinite E)
  subst heq
  induction e using Sym2.ind with | _ C₁ C₂ =>
    have hne : C₁ ≠ C₂ := Sym2.mk_isDiag_iff.not.1 hnd
    refine ⟨Sym2.mk_isDiag_iff.not.2 (hrep_inj.ne hne), fun u v huv ↦ ?_⟩
    have hboth := hno C₁ C₂ rfl (rep C₁) (rep C₂)
      (Function.surjInv_eq hsurj C₁) (Function.surjInv_eq hsurj C₂)
    rcases Sym2.eq_iff.1 huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hboth, hboth.symm]

/-- For every good choice `B` on `Fin m` and `X ⊆ [m]`, `c(B, X) ≤ n(B, X) + |X| + 1`. -/
theorem valid01Count_le {m : ℕ} {B : Choice (Fin m)} (hB : B.IsGood) (X : Finset (Fin m)) :
    valid01Count B X ≤ nonEdgeCount B X + X.card + 1 := by
  rw [valid01Count_eq_scc hB]
  have h1 := sccNonEdgeCount_le_nonEdgeCount B X
  have h2 := sccCount_le_card B X
  omega

/-- If every strongly connected component of `zeroImpDigraph B X` is a singleton, then
`c(B, X) = n(B, X) + |X| + 1`. -/
theorem valid01Count_eq_of_scc_singleton {m : ℕ} {B : Choice (Fin m)} (hB : B.IsGood)
    {X : Finset (Fin m)}
    (hsing : Function.Injective
      (@Quiver.StronglyConnectedComponent.mk ↥X ⟨(zeroImpDigraph B X).AdjHom⟩)) :
    valid01Count B X = nonEdgeCount B X + X.card + 1 := by
  let D := zeroImpDigraph B X
  let SCC := @Quiver.StronglyConnectedComponent ↥X ⟨D.AdjHom⟩
  let mk : ↥X → SCC := @Quiver.StronglyConnectedComponent.mk ↥X ⟨D.AdjHom⟩
  let eqv : ↥X ≃ SCC := Equiv.ofBijective mk
    ⟨hsing, @Quiver.StronglyConnectedComponent.mk_surjective ↥X ⟨D.AdjHom⟩⟩
  have ht : sccCount B X = X.card := by rw [sccCount_def, ← Nat.card_congr eqv]; simp
  have hn : sccNonEdgeCount B X = nonEdgeCount B X := by
    rw [sccNonEdgeCount_def, nonEdgeCount_def]
    let E : Set (Sym2 ↥X) := {e : Sym2 ↥X |
      ¬ e.IsDiag ∧ ∀ u v : ↥X, e = s(u, v) → ¬ D.Adj u v ∧ ¬ D.Adj v u}
    have hinj : Set.InjOn (Sym2.map eqv) E :=
      fun _ _ _ _ h ↦ Sym2.map.injective eqv.injective h
    rw [← hinj.ncard_image]
    refine congrArg Set.ncard (Set.ext fun e' ↦ ⟨fun ⟨hnd, hno⟩ ↦ ?_, fun ⟨e, ⟨hnd, hno⟩, he⟩ ↦ ?_⟩)
    · refine ⟨e'.map eqv.symm, ⟨by rwa [Sym2.isDiag_map eqv.symm.injective], fun u v huv ↦ ?_⟩,
        by simp [Sym2.map_map]⟩
      have he' : e' = s(eqv u, eqv v) := by
        simpa [Sym2.map_map] using congrArg (Sym2.map eqv) huv
      exact hno (eqv u) (eqv v) he' u v rfl rfl
    · subst he
      refine ⟨by rwa [Sym2.isDiag_map eqv.injective], fun C₁ C₂ heq u v hu hv ↦ ?_⟩
      exact hno u v (Sym2.map.injective eqv.injective (by
        have hu' : eqv u = C₁ := hu; have hv' : eqv v = C₂ := hv; simpa [hu', hv'] using heq))
  rw [valid01Count_eq_scc hB, hn, ht]

/-- If `zeroImpDigraph B X` is acyclic, then `c(B, X) = n(B, X) + |X| + 1`. -/
theorem valid01Count_eq_of_isAcyclic {m : ℕ} {B : Choice (Fin m)} (hB : B.IsGood)
    {X : Finset (Fin m)} (hacyc : (zeroImpDigraph B X).IsAcyclic) :
    valid01Count B X = nonEdgeCount B X + X.card + 1 :=
  valid01Count_eq_of_scc_singleton hB fun _ _ huv ↦
    let ⟨h1, h2⟩ := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff).1 huv
    hacyc.eq_of_reflTransGen h1 h2

end GoodChoiceSCC

section GoodChoiceToTCM

/-- On every 3-subset `T`, a good choice `B` admits a unique non-diagonal unordered pair `e` in `T`
whose two endpoints share the same `B.forbidsZeroAt` value. -/
theorem Choice.existsUnique_sym2_same_forbidsZeroAt {V : Type*} {B : Choice V} (hB : B.IsGood)
    (T : Finset V) (hT : T.card = 3) :
    ∃! e : Sym2 V, ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ T) ∧
      ∀ u v : ↥T, e = s(u.1, v.1) → B.forbidsZeroAt T hT u = B.forbidsZeroAt T hT v := by
  classical
  let P := T.attach.filter fun u ↦ B.forbidsZeroAt T hT u = true
  let Q := T.attach.filter fun u ↦ B.forbidsZeroAt T hT u = false
  have hdisj : Disjoint P Q := Finset.disjoint_left.2 fun u h1 h2 ↦ by
    have b1 := (Finset.mem_filter.1 h1).2; have b2 := (Finset.mem_filter.1 h2).2
    rw [b1] at b2; exact Bool.noConfusion b2
  have hunion : P ∪ Q = T.attach := Finset.ext fun u ↦ by
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_attach, true_and, iff_true]
    cases B.forbidsZeroAt T hT u <;> simp
  have hsum : P.card + Q.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_attach, hT]
  obtain ⟨⟨uT, huT⟩, ⟨uF, huF⟩⟩ := hB T hT
  have hP1 : 1 ≤ P.card := Finset.card_pos.2 ⟨uT, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, huT⟩⟩
  have hQ1 : 1 ≤ Q.card := Finset.card_pos.2 ⟨uF, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, huF⟩⟩
  let R := if P.card = 2 then P else Q
  have hR_card : R.card = 2 := by dsimp [R]; split_ifs with hp <;> omega
  have hR_iff : ∀ u v : ↥T, u ≠ v →
      (B.forbidsZeroAt T hT u = B.forbidsZeroAt T hT v ↔ u ∈ R ∧ v ∈ R) := by
    intro u v huv
    dsimp [R]; split_ifs with hp
    · have hQ_eq1 : Q.card = 1 := by omega
      constructor
      · intro hfeq
        cases hbu : B.forbidsZeroAt T hT u
        · exfalso
          have huQ : u ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hbu⟩
          have hvQ : v ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hfeq.symm.trans hbu⟩
          exact absurd (Finset.card_le_card (Finset.insert_subset_iff.2
            ⟨huQ, Finset.singleton_subset_iff.2 hvQ⟩)) (by rw [Finset.card_pair huv, hQ_eq1]; omega)
        · exact ⟨Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hbu⟩,
            Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hfeq.symm.trans hbu⟩⟩
      · rintro ⟨huP, hvP⟩
        exact (Finset.mem_filter.1 huP).2.trans (Finset.mem_filter.1 hvP).2.symm
    · have hP_eq1 : P.card = 1 := by omega
      constructor
      · intro hfeq
        cases hbu : B.forbidsZeroAt T hT u
        · exact ⟨Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hbu⟩,
            Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hfeq.symm.trans hbu⟩⟩
        · exfalso
          have huP : u ∈ P := Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hbu⟩
          have hvP : v ∈ P := Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hfeq.symm.trans hbu⟩
          exact absurd (Finset.card_le_card (Finset.insert_subset_iff.2
            ⟨huP, Finset.singleton_subset_iff.2 hvP⟩)) (by rw [Finset.card_pair huv, hP_eq1]; omega)
      · rintro ⟨huQ, hvQ⟩
        exact (Finset.mem_filter.1 huQ).2.trans (Finset.mem_filter.1 hvQ).2.symm
  obtain ⟨a, b, hab, hR_eq⟩ := Finset.card_eq_two.1 hR_card
  have haR : a ∈ R := hR_eq ▸ Finset.mem_insert_self a {b}
  have hbR : b ∈ R := hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  refine ⟨s(a.1, b.1), ⟨Sym2.mk_isDiag_iff.not.2 (Subtype.coe_ne_coe.2 hab),
      fun v hv ↦ by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> [exact a.2; exact b.2],
      fun u v heq ↦ ?_⟩,
    fun e ⟨hnd, hm, hfeq⟩ ↦ ?_⟩
  · rcases Sym2.eq_iff.1 heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (Subtype.ext hx : a = u) ▸ (Subtype.ext hy : b = v) ▸ (hR_iff a b hab).2 ⟨haR, hbR⟩
    · exact ((Subtype.ext hx : a = v) ▸ (Subtype.ext hy : b = u) ▸
        (hR_iff a b hab).2 ⟨haR, hbR⟩).symm
  · induction e using Sym2.ind with | _ x y =>
      have hxT : x ∈ T := hm x (Sym2.mem_mk_left x y)
      have hyT : y ∈ T := hm y (Sym2.mem_mk_right x y)
      have hxy : (⟨x, hxT⟩ : ↥T) ≠ ⟨y, hyT⟩ :=
        fun h ↦ Sym2.mk_isDiag_iff.not.1 hnd (congrArg Subtype.val h)
      obtain ⟨hxR, hyR⟩ := (hR_iff ⟨x, hxT⟩ ⟨y, hyT⟩ hxy).1 (hfeq ⟨x, hxT⟩ ⟨y, hyT⟩ rfl)
      rw [hR_eq] at hxR hyR
      rcases Finset.mem_insert.1 hxR with hx_a | hx_b <;>
        rcases Finset.mem_insert.1 hyR with hy_a | hy_b
      · exact (hxy (hx_a.trans hy_a.symm)).elim
      · rw [Finset.mem_singleton] at hy_b
        exact congrArg₂ (fun p q : ↥T ↦ s(p.1, q.1)) hx_a hy_b
      · rw [Finset.mem_singleton] at hx_b
        exact (congrArg₂ (fun p q : ↥T ↦ s(p.1, q.1)) hx_b hy_a).trans Sym2.eq_swap
      · rw [Finset.mem_singleton] at hx_b hy_b
        exact (hxy (hx_b.trans hy_b.symm)).elim

/-- The triangular choice multigraph `G_B` associated to a good choice `B`, selecting on each
3-element subset `T` the unique pair `{u, v} ⊂ T` whose third vertex creates the two common-vertex
0-implications (equivalently, where `B.forbidsZeroAt` takes equal values at `u` and `v`). -/
@[expose] noncomputable def Choice.toTCM {V : Type*} (B : Choice V) (hB : B.IsGood) : TCM V where
  choice T hT := (B.existsUnique_sym2_same_forbidsZeroAt hB T hT).choose
  choice_mem T hT := (B.existsUnique_sym2_same_forbidsZeroAt hB T hT).choose_spec.1.2.1
  not_isDiag T hT := (B.existsUnique_sym2_same_forbidsZeroAt hB T hT).choose_spec.1.1

/-- Characterization of the chosen edge `(B.toTCM hB).choice T hT = s(u, v)`. -/
theorem Choice.toTCM_choice_eq_iff {V : Type*} {B : Choice V} (hB : B.IsGood)
    {T : Finset V} (hT : T.card = 3) {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) :
    (B.toTCM hB).choice T hT = s(u, v) ↔
      B.forbidsZeroAt T hT ⟨u, hu⟩ = B.forbidsZeroAt T hT ⟨v, hv⟩ := by
  have hspec := (B.existsUnique_sym2_same_forbidsZeroAt hB T hT).choose_spec
  change (B.existsUnique_sym2_same_forbidsZeroAt hB T hT).choose = s(u, v) ↔ _
  constructor
  · exact fun heq ↦ hspec.1.2.2 ⟨u, hu⟩ ⟨v, hv⟩ heq
  · intro hfeq
    refine (hspec.2 s(u, v) ⟨Sym2.mk_isDiag_iff.not.2 huv, fun w hw ↦ ?_, fun x y hxy ↦ ?_⟩).symm
    · rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
    · rcases Sym2.eq_iff.1 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact (Subtype.ext hx : (⟨u, hu⟩ : ↥T) = x) ▸ (Subtype.ext hy : (⟨v, hv⟩ : ↥T) = y) ▸ hfeq
      · exact ((Subtype.ext hx : (⟨u, hu⟩ : ↥T) = y) ▸
          (Subtype.ext hy : (⟨v, hv⟩ : ↥T) = x) ▸ hfeq).symm

/-- Every triangular choice multigraph `G` arises as `B.toTCM hB` for some good choice `B`. -/
theorem exists_goodChoice_toTCM {V : Type*} (G : TCM V) :
    ∃ (B : Choice V) (hB : B.IsGood), B.toTCM hB = G := by
  classical
  let B : Choice V := ⟨fun s hs u ↦ decide (u.1 ∉ G.choice s hs)⟩
  have hB : B.IsGood := fun s hs ↦ by
    generalize he : G.choice s hs = e
    induction e using Sym2.ind with | _ a b =>
      have ha : a ∈ s := G.choice_mem s hs a (he ▸ Sym2.mem_mk_left a b)
      have hb : b ∈ s := G.choice_mem s hs b (he ▸ Sym2.mem_mk_right a b)
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.1 (he ▸ G.not_isDiag s hs)
      have hsub : {a, b} ⊆ s := Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1
        (by rw [Finset.card_sdiff_of_subset hsub, hs, Finset.card_pair hab])
      obtain ⟨hcs, hcn⟩ := Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)
      refine ⟨⟨⟨c, hcs⟩, ?_⟩, ⟨⟨a, ha⟩, by simp [B, he]⟩⟩
      simp [B, he, Sym2.mem_iff, show c ≠ a from fun h ↦ hcn (by simp [h]),
        show c ≠ b from fun h ↦ hcn (by simp [h])]
  refine ⟨B, hB, TCM.ext fun T hT ↦ ?_⟩
  generalize he : G.choice T hT = e
  induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ T := G.choice_mem T hT a (he ▸ Sym2.mem_mk_left a b)
    have hb : b ∈ T := G.choice_mem T hT b (he ▸ Sym2.mem_mk_right a b)
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.1 (he ▸ G.not_isDiag T hT)
    rw [B.toTCM_choice_eq_iff hB hT ha hb hab]; simp [B, he]

/-- The multiplicity of an unordered pair `{x, y}` (`x ≠ y`) in `B.toTCM hB` equals the number of
third vertices `z ∉ {x, y}` on whose triple `{x, y, z}` `B.forbidsZeroAt` assigns equal values to
`x` and `y` (equivalently, `z` creates no 0-implication between `x` and `y`). -/
theorem Choice.edgeMult_toTCM_eq {V : Type*} [Fintype V] [DecidableEq V] {B : Choice V}
    (hB : B.IsGood) {x y : V} (hxy : x ≠ y) :
    (B.toTCM hB).edgeMult x y =
      ((Finset.univ \ {x, y}).filter fun z ↦
        ∀ h3 : ({x, y, z} : Finset V).card = 3,
          B.forbidsZeroAt {x, y, z} h3 ⟨x, by simp⟩ =
            B.forbidsZeroAt {x, y, z} h3 ⟨y, by simp⟩).card := by
  rw [(B.toTCM hB).edgeMult_eq_card_third hxy]
  refine congrArg Finset.card (Finset.filter_congr fun z hz ↦ ?_)
  obtain ⟨_, hzn⟩ := Finset.mem_sdiff.1 hz
  have h3 : ({x, y, z} : Finset V).card = 3 :=
    card_triple hxy (fun h : x = z ↦ hzn (by simp [h])) (fun h : y = z ↦ hzn (by simp [h]))
  refine ⟨fun h _ ↦ (B.toTCM_choice_eq_iff hB h3 (by simp) (by simp) hxy).1 ?_,
    fun h ↦ ?_⟩
  · simpa only [h3, ↓reduceDIte] using h
  · simp only [h3, ↓reduceDIte]
    exact (B.toTCM_choice_eq_iff hB h3 (by simp) (by simp) hxy).2 (h h3)

/-- A pair of distinct vertices `x, y ∈ X` is a non-edge in `zeroImpDigraph B X` iff every third
vertex `z ∈ X \ {x, y}` chooses edge `s(x, y)` in `B.toTCM hB`. -/
theorem nonEdge_zeroImpDigraph_iff_forall_toTCM {m : ℕ} {B : Choice (Fin m)} (hB : B.IsGood)
    {X : Finset (Fin m)} {x y : ↥X} (hxy : x ≠ y) :
    (¬ (zeroImpDigraph B X).Adj x y ∧ ¬ (zeroImpDigraph B X).Adj y x) ↔
      ∀ z ∈ X \ {x.1, y.1}, ∀ h3 : ({x.1, y.1, z} : Finset (Fin m)).card = 3,
        (B.toTCM hB).choice {x.1, y.1, z} h3 = s(x.1, y.1) := by
  have hxy_val : x.1 ≠ y.1 := Subtype.coe_ne_coe.2 hxy
  rw [zeroImpDigraph_adj_iff_exists, zeroImpDigraph_adj_iff_exists]
  constructor
  · rintro ⟨h1, h2⟩ z hz h3
    obtain ⟨hzX, hzn⟩ := Finset.mem_sdiff.1 hz
    have hzx : x.1 ≠ z := fun h ↦ hzn (by simp [h])
    have hzy : y.1 ≠ z := fun h ↦ hzn (by simp [h])
    rw [B.toTCM_choice_eq_iff hB h3 (by simp) (by simp) hxy_val]
    cases hbx : B.forbidsZeroAt {x.1, y.1, z} h3 ⟨x.1, by simp⟩ <;>
      cases hby : B.forbidsZeroAt {x.1, y.1, z} h3 ⟨y.1, by simp⟩
    · rfl
    · exfalso
      have hset : ({y.1, x.1, z} : Finset (Fin m)) = {x.1, y.1, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact h2 ⟨⟨z, hzX⟩, hxy_val.symm, hzy, hzx,
        (B.forbidsZeroAt_congr hset (card_triple hxy_val.symm hzy hzx) h3 rfl).trans hby,
        (B.forbidsZeroAt_congr hset (card_triple hxy_val.symm hzy hzx) h3 rfl).trans hbx⟩
    · exact (h1 ⟨⟨z, hzX⟩, hxy_val, hzx, hzy, hbx, hby⟩).elim
    · rfl
  · intro hall
    refine ⟨fun ⟨z, _, hxz, hyz, hbx, hby⟩ ↦ ?_, fun ⟨z, _, hyz, hxz, hby, hbx⟩ ↦ ?_⟩
    · have hz_mem : z.1 ∈ X \ {x.1, y.1} := Finset.mem_sdiff.2 ⟨z.2, by simp [hxz.symm, hyz.symm]⟩
      have hch := hall z.1 hz_mem (card_triple hxy_val hxz hyz)
      rw [B.toTCM_choice_eq_iff hB _ (by simp) (by simp) hxy_val, hbx, hby] at hch
      exact Bool.noConfusion hch
    · have hz_mem : z.1 ∈ X \ {x.1, y.1} := Finset.mem_sdiff.2 ⟨z.2, by simp [hxz.symm, hyz.symm]⟩
      have h3 := card_triple hxy_val hxz hyz
      have hset : ({y.1, x.1, z.1} : Finset (Fin m)) = {x.1, y.1, z.1} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hch := hall z.1 hz_mem h3
      rw [B.toTCM_choice_eq_iff hB h3 (by simp) (by simp) hxy_val] at hch
      have hby' : B.forbidsZeroAt {x.1, y.1, z.1} h3 ⟨y.1, by simp⟩ = true :=
        (B.forbidsZeroAt_congr hset.symm h3 (card_triple hxy_val.symm hyz hxz) rfl).trans hby
      have hbx' : B.forbidsZeroAt {x.1, y.1, z.1} h3 ⟨x.1, by simp⟩ = false :=
        (B.forbidsZeroAt_congr hset.symm h3 (card_triple hxy_val.symm hyz hxz) rfl).trans hbx
      rw [hbx', hby'] at hch; exact Bool.noConfusion hch

end GoodChoiceToTCM

section RewriteSumAndBounds

private lemma sum_powerset_sub_eq (m a : ℕ) :
    ∑ X : Finset (Fin m), a ^ (m - X.card) = (a + 1) ^ m := by
  simpa [add_comm 1 a] using Fintype.sum_pow_mul_eq_add_pow (Fin m) 1 a

private lemma sum_powerset_card_mul_sub_eq (m a : ℕ) :
    ∑ X : Finset (Fin m), X.card * a ^ (m - X.card) = m * (a + 1) ^ (m - 1) := by
  rcases m with _ | m
  · simp only [Nat.zero_mul, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    intro X; rw [Finset.eq_empty_of_isEmpty X]; simp
  · have hpart : (Finset.univ : Finset (Finset (Fin (m + 1)))) =
        (Finset.range (m + 2)).biUnion fun k ↦ Finset.powersetCard k Finset.univ := by
      ext X
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        true_iff]
      exact ⟨X.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ X),
        Finset.subset_univ X, rfl⟩
    have hdisj :
        (Finset.range (m + 2) : Set ℕ).PairwiseDisjoint
          fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin (m + 1))) :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.2 fun _ hi hj ↦
        hij ((Finset.mem_powersetCard.1 hi).2.symm.trans (Finset.mem_powersetCard.1 hj).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    calc
      ∑ x ∈ Finset.range (m + 2),
          ∑ X ∈ Finset.powersetCard x Finset.univ, X.card * a ^ (m + 1 - X.card)
          = ∑ x ∈ Finset.range (m + 2),
              ∑ _X ∈ Finset.powersetCard x Finset.univ, x * a ^ (m + 1 - x) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun X hX ↦ by
          rw [(Finset.mem_powersetCard.1 hX).2]
      _ = ∑ x ∈ Finset.range (m + 2), (m + 1).choose x * (x * a ^ (m + 1 - x)) := by
        simp [Finset.sum_const, Finset.card_powersetCard]
      _ = ∑ k ∈ Finset.range (m + 1),
            (m + 1).choose (k + 1) * ((k + 1) * a ^ (m + 1 - (k + 1))) := by
        rw [Finset.sum_range_succ']; simp
      _ = ∑ k ∈ Finset.range (m + 1), (m + 1) * (m.choose k * a ^ (m - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← Nat.add_one_mul_choose_eq m k,
          mul_assoc, mul_comm (m.choose k)]
      _ = (m + 1) * ∑ k ∈ Finset.range (m + 1), m.choose k * a ^ (m - k) := by
        rw [← Finset.mul_sum]
      _ = (m + 1) * (a + 1) ^ m := by
        have hbin := add_pow 1 a m
        simp only [one_pow, one_mul] at hbin
        rw [add_comm a 1, hbin]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- For `2 ≤ r` and a good choice `B` on `Fin m`,
`forbChoice m r B ≤ (r - 1) ^ m + m * (r - 1) ^ (m - 1) + ∑ X, n(B, X) * (r - 2) ^ (m - |X|)`. -/
theorem forbChoice_le_add_sum_nonEdgeCount {m r : ℕ} (hr : 2 ≤ r) {B : Choice (Fin m)}
    (hB : B.IsGood) :
    forbChoice m r B ≤
      (r - 1) ^ m + m * (r - 1) ^ (m - 1) +
        ∑ X : Finset (Fin m), nonEdgeCount B X * (r - 2) ^ (m - X.card) := by
  rw [forbChoice_eq_sum_mul hr]
  calc
    ∑ X : Finset (Fin m), valid01Count B X * (r - 2) ^ (m - X.card)
        ≤ ∑ X : Finset (Fin m),
            (nonEdgeCount B X + X.card + 1) * (r - 2) ^ (m - X.card) :=
      Finset.sum_le_sum fun X _ ↦ Nat.mul_le_mul_right _ (valid01Count_le hB X)
    _ = (∑ X : Finset (Fin m), nonEdgeCount B X * (r - 2) ^ (m - X.card)) +
        (∑ X : Finset (Fin m), X.card * (r - 2) ^ (m - X.card)) +
        (∑ X : Finset (Fin m), (r - 2) ^ (m - X.card)) := by
      simp_rw [Nat.add_mul, one_mul, Finset.sum_add_distrib]
    _ = (r - 1) ^ m + m * (r - 1) ^ (m - 1) +
        ∑ X : Finset (Fin m), nonEdgeCount B X * (r - 2) ^ (m - X.card) := by
      rw [sum_powerset_card_mul_sub_eq, sum_powerset_sub_eq, show r - 2 + 1 = r - 1 by omega]
      ring

/-- If `zeroImpDigraph B X` is acyclic for every `X ⊆ [m]`, equality holds in
`forbChoice_le_add_sum_nonEdgeCount`. -/
theorem forbChoice_eq_add_sum_nonEdgeCount_of_forall_isAcyclic {m r : ℕ} (hr : 2 ≤ r)
    {B : Choice (Fin m)} (hB : B.IsGood)
    (hacyc : ∀ X : Finset (Fin m), (zeroImpDigraph B X).IsAcyclic) :
    forbChoice m r B =
      (r - 1) ^ m + m * (r - 1) ^ (m - 1) +
        ∑ X : Finset (Fin m), nonEdgeCount B X * (r - 2) ^ (m - X.card) := by
  rw [forbChoice_eq_sum_mul hr]
  calc
    ∑ X : Finset (Fin m), valid01Count B X * (r - 2) ^ (m - X.card)
        = ∑ X : Finset (Fin m),
            (nonEdgeCount B X + X.card + 1) * (r - 2) ^ (m - X.card) :=
      Finset.sum_congr rfl fun X _ ↦ by rw [valid01Count_eq_of_isAcyclic hB (hacyc X)]
    _ = (∑ X : Finset (Fin m), nonEdgeCount B X * (r - 2) ^ (m - X.card)) +
        (∑ X : Finset (Fin m), X.card * (r - 2) ^ (m - X.card)) +
        (∑ X : Finset (Fin m), (r - 2) ^ (m - X.card)) := by
      simp_rw [Nat.add_mul, one_mul, Finset.sum_add_distrib]
    _ = (r - 1) ^ m + m * (r - 1) ^ (m - 1) +
        ∑ X : Finset (Fin m), nonEdgeCount B X * (r - 2) ^ (m - X.card) := by
      rw [sum_powerset_card_mul_sub_eq, sum_powerset_sub_eq, show r - 2 + 1 = r - 1 by omega]
      ring

/-- For every `m : ℕ`, `3 ≤ r`, and good choice `B` on `Fin m`,
`∑ X, n(B, X) * (r - 2) ^ (m - |X|) = (r - 2) ^ (m - 2) * w(G_B, (r - 1) / (r - 2))`. -/
theorem sum_nonEdgeCount_mul_pow {m r : ℕ} (hr : 3 ≤ r) {B : Choice (Fin m)} (hB : B.IsGood) :
    ∑ X : Finset (Fin m), (nonEdgeCount B X : ℝ) * ((r : ℝ) - 2) ^ (m - X.card) =
      ((r : ℝ) - 2) ^ (m - 2) * (B.toTCM hB).tcmWeight (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
  classical
  let G := B.toTCM hB
  let Dpair : Finset (Sym2 (Fin m)) := (Finset.univ : Finset (Sym2 (Fin m))).filter (¬ ·.IsDiag)
  by_cases hm2 : m < 2
  · have hDempty : Dpair = ∅ := by
      ext e
      simp only [Dpair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Classical.not_not]
      induction e using Sym2.ind with | _ u v =>
        simp only [Sym2.mk_isDiag_iff]; omega
    have hnonEdge0 : ∀ X : Finset (Fin m), nonEdgeCount B X = 0 := fun X ↦ by
      rw [nonEdgeCount_def, Set.ncard_eq_zero]
      refine Set.eq_empty_iff_forall_notMem.2 fun e ⟨hnd, _⟩ ↦ ?_
      induction e using Sym2.ind with | _ u v =>
        exact Sym2.mk_isDiag_iff.not.1 hnd
          (Subtype.ext (Fin.ext (by have := u.1.2; have := v.1.2; omega)))
    simp only [hnonEdge0, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    rw [TCM.tcmWeight_def]
    change 0 = _ * ∑ e ∈ Dpair, _
    rw [hDempty, Finset.sum_empty, mul_zero]
  · have hm : 2 ≤ m := not_lt.1 hm2
    let a : ℝ := (r : ℝ) - 2
    have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have ha_ne : a ≠ 0 := ha_pos.ne'
    let IsNonEdgeIn : Sym2 (Fin m) → Finset (Fin m) → Prop := fun e X ↦
      ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ X) ∧
        ∀ (u v : ↥X), e = s(u.1, v.1) →
          ¬ (zeroImpDigraph B X).Adj u v ∧ ¬ (zeroImpDigraph B X).Adj v u
    have hcount : ∀ X : Finset (Fin m),
        nonEdgeCount B X = (Dpair.filter fun e ↦ IsNonEdgeIn e X).card := fun X ↦ by
      rw [nonEdgeCount_def]
      let EX : Finset (Sym2 ↥X) := Finset.univ.filter fun e ↦
        ¬ e.IsDiag ∧ ∀ u v : ↥X, e = s(u, v) →
          ¬ (zeroImpDigraph B X).Adj u v ∧ ¬ (zeroImpDigraph B X).Adj v u
      have hset : {e : Sym2 ↥X | ¬ e.IsDiag ∧ ∀ u v : ↥X, e = s(u, v) →
          ¬ (zeroImpDigraph B X).Adj u v ∧ ¬ (zeroImpDigraph B X).Adj v u} =
          (EX : Set (Sym2 ↥X)) := by ext e; simp [EX]
      rw [hset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_
      · intro e he
        obtain ⟨hnd, hno⟩ := (Finset.mem_filter.1 he).2
        have hnd' : ¬ (e.map Subtype.val).IsDiag := by
          rwa [Sym2.isDiag_map Subtype.val_injective]
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hnd'⟩, hnd',
          fun v hv ↦ by obtain ⟨w, _, rfl⟩ := Sym2.mem_map.1 hv; exact w.2, fun u v huv ↦ ?_⟩
        exact hno u v (Sym2.map.injective Subtype.val_injective (by simpa using huv))
      · intro e' he'
        obtain ⟨_, hnd', hmem', hno'⟩ := Finset.mem_filter.1 he'
        induction e' using Sym2.ind with | _ x y =>
          have hx : x ∈ X := hmem' x (Sym2.mem_mk_left x y)
          have hy : y ∈ X := hmem' y (Sym2.mem_mk_right x y)
          have hne : (⟨x, hx⟩ : ↥X) ≠ ⟨y, hy⟩ :=
            fun h ↦ Sym2.mk_isDiag_iff.not.1 hnd' (congrArg Subtype.val h)
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), Finset.mem_filter.2
            ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.2 hne, fun u v huv ↦
              hno' u v (by simpa using congrArg (Sym2.map Subtype.val) huv)⟩, by simp⟩
    calc
      ∑ X : Finset (Fin m), (nonEdgeCount B X : ℝ) * a ^ (m - X.card)
          = ∑ X : Finset (Fin m),
              ∑ e ∈ Dpair, if IsNonEdgeIn e X then a ^ (m - X.card) else 0 := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [hcount X, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ e ∈ Dpair,
            ∑ X : Finset (Fin m), if IsNonEdgeIn e X then a ^ (m - X.card) else 0 :=
        Finset.sum_comm
      _ = a ^ (m - 2) * G.tcmWeight (((r : ℝ) - 1) / a) := by
        rw [TCM.tcmWeight_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hnd : ¬ e.IsDiag := (Finset.mem_filter.1 he).2
        induction e using Sym2.ind with | _ x y =>
          have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.1 hnd
          let Mxy : Finset (Fin m) := (Finset.univ \ {x, y}).filter fun z ↦
            if h3 : ({x, y, z} : Finset (Fin m)).card = 3 then
              G.choice {x, y, z} h3 = s(x, y) else False
          have hMcard : Mxy.card = G.sym2Mult s(x, y) := by
            rw [← G.edgeMult_def, G.edgeMult_eq_card_third hxy]
          have hMle : Mxy.card ≤ m - 2 := by
            rw [hMcard, ← G.edgeMult_def]; simpa using G.edgeMult_le_card_sub_two hxy
          have hdisj_xy : Disjoint ({x, y} : Finset (Fin m)) Mxy :=
            Finset.disjoint_left.2 fun w hw hm ↦
              (Finset.mem_sdiff.1 (Finset.mem_filter.1 hm).1).2 hw
          have hchar : ∀ X : Finset (Fin m),
              IsNonEdgeIn s(x, y) X ↔ ({x, y} ⊆ X ∧ X \ {x, y} ⊆ Mxy) := fun X ↦ by
            constructor
            · rintro ⟨_, hmem, hno⟩
              have hx : x ∈ X := hmem x (Sym2.mem_mk_left x y)
              have hy : y ∈ X := hmem y (Sym2.mem_mk_right x y)
              refine ⟨Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩,
                fun z hz ↦ ?_⟩
              obtain ⟨_, hzn⟩ := Finset.mem_sdiff.1 hz
              have h3 := card_triple hxy (fun h : x = z ↦ hzn (by simp [h]))
                (fun h : y = z ↦ hzn (by simp [h]))
              have hne_sub : (⟨x, hx⟩ : ↥X) ≠ ⟨y, hy⟩ := Subtype.coe_ne_coe.1 hxy
              have hch : G.choice {x, y, z} h3 = s(x, y) :=
                (nonEdge_zeroImpDigraph_iff_forall_toTCM hB hne_sub).1
                  (hno ⟨x, hx⟩ ⟨y, hy⟩ rfl) z hz h3
              refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hzn⟩, ?_⟩
              simp only [h3, ↓reduceDIte]; exact hch
            · rintro ⟨hsub, hsdiff⟩
              have hx : x ∈ X := hsub (by simp)
              have hy : y ∈ X := hsub (by simp)
              have hne_sub : (⟨x, hx⟩ : ↥X) ≠ ⟨y, hy⟩ := Subtype.coe_ne_coe.1 hxy
              have hboth : ¬ (zeroImpDigraph B X).Adj ⟨x, hx⟩ ⟨y, hy⟩ ∧
                  ¬ (zeroImpDigraph B X).Adj ⟨y, hy⟩ ⟨x, hx⟩ := by
                rw [nonEdge_zeroImpDigraph_iff_forall_toTCM hB hne_sub]
                intro z hz h3
                have hzm := (Finset.mem_filter.1 (hsdiff hz)).2
                simpa [h3] using hzm
              refine ⟨hnd, fun v hv ↦ by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption,
                fun u v huv ↦ ?_⟩
              rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hboth, hboth.symm]
          rw [← Finset.sum_filter]
          have hbij_pow : ∑ X ∈ Finset.univ.filter (fun X ↦ IsNonEdgeIn s(x, y) X),
              a ^ (m - X.card) =
              ∑ s : Finset ↥Mxy, a ^ (m - 2 - Mxy.card) * a ^ (Mxy.card - s.card) := by
            refine (Finset.sum_bij
              (fun (s : Finset ↥Mxy) _ ↦ {x, y} ∪ s.map ⟨Subtype.val, Subtype.val_injective⟩)
              ?_ ?_ ?_ ?_).symm
            · intro s _
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hchar _).2
                ⟨Finset.subset_union_left, fun z hz ↦ ?_⟩⟩
              obtain ⟨hzu, hzn⟩ := Finset.mem_sdiff.1 hz
              obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 ((Finset.mem_union.1 hzu).resolve_left hzn)
              exact w.2
            · intro s₁ _ s₂ _ heq
              have hd1 : Disjoint ({x, y} : Finset (Fin m))
                  (s₁.map ⟨Subtype.val, Subtype.val_injective⟩) :=
                hdisj_xy.mono_right fun z hz ↦ by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hz; exact w.2
              have hd2 : Disjoint ({x, y} : Finset (Fin m))
                  (s₂.map ⟨Subtype.val, Subtype.val_injective⟩) :=
                hdisj_xy.mono_right fun z hz ↦ by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hz; exact w.2
              exact Finset.map_inj.1 ((Finset.union_sdiff_cancel_left hd1).symm.trans
                ((congrArg (· \ {x, y}) heq).trans (Finset.union_sdiff_cancel_left hd2)))
            · intro X hX
              obtain ⟨hsub, hsdiff⟩ := (hchar X).1 (Finset.mem_filter.1 hX).2
              let s : Finset ↥Mxy := (X \ {x, y}).subtype (· ∈ Mxy)
              have hmap : s.map ⟨Subtype.val, Subtype.val_injective⟩ = X \ {x, y} := by
                ext z
                simp only [s, Finset.mem_map, Finset.mem_subtype, Embedding.coeFn_mk,
                  Subtype.exists, exists_and_right, exists_eq_right]
                exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hsdiff hz, hz⟩⟩
              exact ⟨s, Finset.mem_univ _, by rw [hmap, Finset.union_sdiff_of_subset hsub]⟩
            · intro s _
              have hd : Disjoint ({x, y} : Finset (Fin m))
                  (s.map ⟨Subtype.val, Subtype.val_injective⟩) :=
                hdisj_xy.mono_right fun z hz ↦ by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hz; exact w.2
              have hc : ({x, y} ∪ s.map ⟨Subtype.val, Subtype.val_injective⟩).card =
                  2 + s.card := by
                rw [Finset.card_union_of_disjoint hd, Finset.card_pair hxy, Finset.card_map]
              have hs_le : s.card ≤ Mxy.card := by simpa using Finset.card_le_univ s
              rw [hc, ← pow_add, show m - 2 - Mxy.card + (Mxy.card - s.card) = m - (2 + s.card) by
                omega]
          rw [hbij_pow, ← Finset.mul_sum]
          have hbin : ∑ s : Finset ↥Mxy, a ^ (Mxy.card - s.card) = ((r : ℝ) - 1) ^ Mxy.card := by
            have h := Fintype.sum_pow_mul_eq_add_pow ↥Mxy (1 : ℝ) a
            simp only [one_pow, one_mul, Fintype.card_coe] at h
            rw [h]; congr 1; dsimp [a]; ring
          rw [hbin, hMcard, div_pow, ← mul_div_assoc]
          rw [eq_div_iff_mul_eq (pow_ne_zero _ ha_ne), mul_assoc,
            mul_comm (((r : ℝ) - 1) ^ G.sym2Mult s(x, y)), ← mul_assoc, ← pow_add,
            Nat.sub_add_cancel (hMcard ▸ hMle)]

/-- **Good-choice upper bound**: for `3 ≤ r` and every good choice `B` on `Fin m`,
`forb(m, r, B) ≤ (r - 1)^m + m(r - 1)^{m - 1} + H(m, (r - 1)/(r - 2)) (r - 2)^{m - 2}`. -/
theorem forbChoice_isGood_le {m r : ℕ} (hr : 3 ≤ r) {B : Choice (Fin m)} (hB : B.IsGood) :
    (forbChoice m r B : ℝ) ≤
      ((r : ℝ) - 1) ^ m + (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) +
        maxTCMWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) * ((r : ℝ) - 2) ^ (m - 2) := by
  have hnat := forbChoice_le_add_sum_nonEdgeCount (by omega : 2 ≤ r) hB
  have hreal : (forbChoice m r B : ℝ) ≤
      (((r - 1) ^ m + m * (r - 1) ^ (m - 1) +
        ∑ X : Finset (Fin m), nonEdgeCount B X * (r - 2) ^ (m - X.card) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  push_cast at hreal
  rw [hr1, hr2, sum_nonEdgeCount_mul_pow hr hB] at hreal
  have hw_le := tcmWeight_le_maxTCMWeight (B.toTCM hB) (((r : ℝ) - 1) / ((r : ℝ) - 2))
  have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpow_nonneg : 0 ≤ ((r : ℝ) - 2) ^ (m - 2) := pow_nonneg (by linarith) _
  nlinarith

/-- A choice `B` on `Fin m` is *uniformly directed* if every directed edge in
`zeroImpDigraph B Finset.univ` goes from a smaller index to a larger index. -/
@[expose] def Choice.IsUniformlyDirected {m : ℕ} (B : Choice (Fin m)) : Prop :=
  ∀ i j : Fin m,
    (zeroImpDigraph B Finset.univ).Adj ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ → i < j

theorem Choice.isUniformlyDirected_iff {m : ℕ} (B : Choice (Fin m)) :
    B.IsUniformlyDirected ↔
      ∀ i j : Fin m,
        (zeroImpDigraph B Finset.univ).Adj ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ →
          i < j := Iff.rfl

/-- Every uniformly directed choice induces an acyclic `zeroImpDigraph B X` on every `X ⊆ [m]`. -/
theorem Choice.IsUniformlyDirected.isAcyclic_zeroImpDigraph {m : ℕ} {B : Choice (Fin m)}
    (hunif : B.IsUniformlyDirected) (X : Finset (Fin m)) :
    (zeroImpDigraph B X).IsAcyclic := by
  have hstep : ∀ {u v : ↥X}, (zeroImpDigraph B X).Adj u v → u.1 < v.1 := fun {u v} hadj ↦ by
    obtain ⟨k, hij, hik, hjk, h1, h2⟩ := (zeroImpDigraph_adj_iff_exists B X u v).1 hadj
    exact hunif u.1 v.1 ((zeroImpDigraph_adj_iff_exists B Finset.univ _ _).2
      ⟨⟨k.1, Finset.mem_univ _⟩, hij, hik, hjk, h1, h2⟩)
  have htrans : ∀ {u v : ↥X}, TransGen (zeroImpDigraph B X).Adj u v → u.1 < v.1 := by
    intro u v ht; induction ht with
    | single h => exact hstep h
    | tail _ h ih => exact ih.trans (hstep h)
  exact fun v hv ↦ lt_irrefl v.1 (htrans hv)

/-- For every 2-recursive TCM `G` on `Fin m`, there exist a vertex permutation `σ` and a uniformly
directed good choice `B` on `Fin m` whose associated TCM `B.toTCM hB` equals `G.comap σ`. -/
theorem exists_perm_uniformlyDirected_goodChoice {m : ℕ} {G : TCM (Fin m)}
    (hG : G.IsTwoRecursive) :
    ∃ (σ : Equiv.Perm (Fin m)) (B : Choice (Fin m)) (hB : B.IsGood),
      B.IsUniformlyDirected ∧ B.toTCM hB = G.comap σ.toEmbedding := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ 2
    · have hno3 : ∀ s : Finset (Fin m), s.card ≠ 3 := fun s hs ↦ by
        have := Finset.card_le_univ s; rw [Fintype.card_fin] at this; omega
      let B : Choice (Fin m) := ⟨fun _ _ _ ↦ false⟩
      have hB : B.IsGood := fun s hs ↦ (hno3 s hs).elim
      refine ⟨Equiv.refl (Fin m), B, hB, fun i j hadj ↦ ?_,
        TCM.ext fun T hT ↦ (hno3 T hT).elim⟩
      obtain ⟨k, hij, hik, hjk, _⟩ := (zeroImpDigraph_adj_iff_exists B Finset.univ _ _).1 hadj
      exact (hno3 {i, j, k.1} (card_triple hij hik hjk)).elim
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨V₁, V₂, hV₁, hV₂, hdisj, huniv, hrec₁, hrec₂, hleft, hright⟩ :=
        (TCM.isTwoRecursive_iff G (by simpa using hm3)).1 hG
      let m₁ := V₁.card
      let m₂ := V₂.card
      have hm₁_pos : 0 < m₁ := Finset.card_pos.2 hV₁
      have hm₂_pos : 0 < m₂ := Finset.card_pos.2 hV₂
      have hm_sum : m₁ + m₂ = m := by
        have h := Finset.card_union_of_disjoint hdisj
        rw [huniv, Finset.card_univ, Fintype.card_fin] at h
        exact h.symm
      let e₁ : Fin m₁ ≃ ↥V₁ := V₁.equivFin.symm
      let e₂ : Fin m₂ ≃ ↥V₂ := V₂.equivFin.symm
      let G₁ : TCM (Fin m₁) := (G.restrict (V₁ : Set (Fin m))).comap e₁.toEmbedding
      let G₂ : TCM (Fin m₂) := (G.restrict (V₂ : Set (Fin m))).comap e₂.toEmbedding
      obtain ⟨σ₁, B₁, hB₁, hunif₁, hto₁⟩ := ih m₁ (by omega)
        ((TCM.isTwoRecursive_comap_equiv e₁ (G.restrict (V₁ : Set (Fin m)))).2 hrec₁)
      obtain ⟨σ₂, B₂, hB₂, hunif₂, hto₂⟩ := ih m₂ (by omega)
        ((TCM.isTwoRecursive_comap_equiv e₂ (G.restrict (V₂ : Set (Fin m)))).2 hrec₂)
      let σFun : Fin m → Fin m := fun i ↦
        if hi : i.1 < m₁ then (e₁ (σ₁ ⟨i.1, hi⟩)).1 else (e₂ (σ₂ ⟨i.1 - m₁, by omega⟩)).1
      have hσFun_inj : Function.Injective σFun := fun a b hab ↦ by
        dsimp [σFun] at hab
        split_ifs at hab with ha hb
        · exact Fin.ext (Fin.mk.inj (σ₁.injective (e₁.injective (Subtype.ext hab))))
        · exact (Finset.disjoint_left.1 hdisj (e₁ _).2 (hab ▸ (e₂ _).2)).elim
        · exact (Finset.disjoint_left.1 hdisj (hab ▸ (e₁ _).2) (e₂ _).2).elim
        · have hv := Fin.mk.inj (σ₂.injective (e₂.injective (Subtype.ext hab)))
          exact Fin.ext (by omega)
      let σ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).2
          ⟨hσFun_inj, rfl⟩)
      have hσ_left : ∀ (i : Fin m) (hi : i.1 < m₁), σ i = (e₁ (σ₁ ⟨i.1, hi⟩)).1 :=
        fun i hi ↦ by simp [σ, σFun, hi]
      have hσ_right : ∀ (i : Fin m) (hi : m₁ ≤ i.1),
          σ i = (e₂ (σ₂ ⟨i.1 - m₁, by omega⟩)).1 := fun i hi ↦ by
        have hn : ¬ i.1 < m₁ := not_lt_of_ge hi
        simp [σ, σFun, hn]
      let emb₁ : {x : Fin m // x.1 < m₁} ↪ Fin m₁ :=
        ⟨fun x ↦ ⟨x.1.1, x.2⟩,
          fun a b h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))⟩
      let emb₂ : {x : Fin m // m₁ ≤ x.1} ↪ Fin m₂ :=
        ⟨fun x ↦ ⟨x.1.1 - m₁, by have := x.1.2; have := x.2; omega⟩,
          fun a b h ↦ Subtype.ext (Fin.ext (by
            have hv := Fin.mk.inj h
            have := a.2; have := b.2; omega))⟩
      let B : Choice (Fin m) := ⟨fun s hs u ↦
        if h1 : ∀ x ∈ s, x.1 < m₁ then
          B₁.forbidsZeroAt ((s.subtype (fun x : Fin m ↦ x.1 < m₁)).map emb₁)
            (by rw [Finset.card_map, Finset.card_subtype,
                  Finset.filter_true_of_mem fun x hx ↦ h1 x hx]; exact hs)
            ⟨⟨u.1.1, h1 u.1 u.2⟩,
              Finset.mem_map.2 ⟨⟨u.1, h1 u.1 u.2⟩, Finset.mem_subtype.2 u.2, rfl⟩⟩
        else if h2 : ∀ x ∈ s, m₁ ≤ x.1 then
          B₂.forbidsZeroAt ((s.subtype (fun x : Fin m ↦ m₁ ≤ x.1)).map emb₂)
            (by rw [Finset.card_map, Finset.card_subtype,
                  Finset.filter_true_of_mem fun x hx ↦ h2 x hx]; exact hs)
            ⟨⟨u.1.1 - m₁, by have := u.1.2; have := h2 u.1 u.2; omega⟩,
              Finset.mem_map.2 ⟨⟨u.1, h2 u.1 u.2⟩, Finset.mem_subtype.2 u.2, rfl⟩⟩
        else
          decide (u.1.1 < m₁)⟩
      have hB_left : ∀ (s : Finset (Fin m)) (hs : s.card = 3) (h1 : ∀ x ∈ s, x.1 < m₁) (u : ↥s),
          B.forbidsZeroAt s hs u =
            B₁.forbidsZeroAt ((s.subtype (fun x : Fin m ↦ x.1 < m₁)).map emb₁)
              (by rw [Finset.card_map, Finset.card_subtype,
                    Finset.filter_true_of_mem fun x hx ↦ h1 x hx]; exact hs)
              ⟨⟨u.1.1, h1 u.1 u.2⟩,
                Finset.mem_map.2 ⟨⟨u.1, h1 u.1 u.2⟩, Finset.mem_subtype.2 u.2, rfl⟩⟩ :=
        fun s hs h1 u ↦ by dsimp only [B]; split_ifs; rfl
      have hB_right : ∀ (s : Finset (Fin m)) (hs : s.card = 3) (h1 : ¬ ∀ x ∈ s, x.1 < m₁)
          (h2 : ∀ x ∈ s, m₁ ≤ x.1) (u : ↥s),
          B.forbidsZeroAt s hs u =
            B₂.forbidsZeroAt ((s.subtype (fun x : Fin m ↦ m₁ ≤ x.1)).map emb₂)
              (by rw [Finset.card_map, Finset.card_subtype,
                    Finset.filter_true_of_mem fun x hx ↦ h2 x hx]; exact hs)
              ⟨⟨u.1.1 - m₁, by have := u.1.2; have := h2 u.1 u.2; omega⟩,
                Finset.mem_map.2 ⟨⟨u.1, h2 u.1 u.2⟩, Finset.mem_subtype.2 u.2, rfl⟩⟩ :=
        fun s hs h1 h2 u ↦ by dsimp only [B]; split_ifs; rfl
      have hB_cross : ∀ (s : Finset (Fin m)) (hs : s.card = 3) (h1 : ¬ ∀ x ∈ s, x.1 < m₁)
          (h2 : ¬ ∀ x ∈ s, m₁ ≤ x.1) (u : ↥s),
          B.forbidsZeroAt s hs u = decide (u.1.1 < m₁) :=
        fun s hs h1 h2 u ↦ by dsimp only [B]; split_ifs; rfl
      have hB : B.IsGood := fun s hs ↦ by
        by_cases h1 : ∀ x ∈ s, x.1 < m₁
        · let s₁ := (s.subtype (fun x : Fin m ↦ x.1 < m₁)).map emb₁
          have hs₁ : s₁.card = 3 := by
            rw [Finset.card_map, Finset.card_subtype,
              Finset.filter_true_of_mem fun x hx ↦ h1 x hx]; exact hs
          obtain ⟨⟨uT, huT⟩, ⟨uF, huF⟩⟩ := hB₁ s₁ hs₁
          obtain ⟨aT, haT, haT_eq⟩ := Finset.mem_map.1 uT.2
          obtain ⟨aF, haF, haF_eq⟩ := Finset.mem_map.1 uF.2
          refine ⟨⟨⟨aT.1, Finset.mem_subtype.1 haT⟩, ?_⟩,
            ⟨⟨aF.1, Finset.mem_subtype.1 haF⟩, ?_⟩⟩
          · rw [hB_left s hs h1]
            exact (congrArg (B₁.forbidsZeroAt s₁ hs₁) (Subtype.ext haT_eq)).trans huT
          · rw [hB_left s hs h1]
            exact (congrArg (B₁.forbidsZeroAt s₁ hs₁) (Subtype.ext haF_eq)).trans huF
        · by_cases h2 : ∀ x ∈ s, m₁ ≤ x.1
          · let s₂ := (s.subtype (fun x : Fin m ↦ m₁ ≤ x.1)).map emb₂
            have hs₂ : s₂.card = 3 := by
              rw [Finset.card_map, Finset.card_subtype,
                Finset.filter_true_of_mem fun x hx ↦ h2 x hx]; exact hs
            obtain ⟨⟨uT, huT⟩, ⟨uF, huF⟩⟩ := hB₂ s₂ hs₂
            obtain ⟨aT, haT, haT_eq⟩ := Finset.mem_map.1 uT.2
            obtain ⟨aF, haF, haF_eq⟩ := Finset.mem_map.1 uF.2
            refine ⟨⟨⟨aT.1, Finset.mem_subtype.1 haT⟩, ?_⟩,
              ⟨⟨aF.1, Finset.mem_subtype.1 haF⟩, ?_⟩⟩
            · rw [hB_right s hs h1 h2]
              exact (congrArg (B₂.forbidsZeroAt s₂ hs₂) (Subtype.ext haT_eq)).trans huT
            · rw [hB_right s hs h1 h2]
              exact (congrArg (B₂.forbidsZeroAt s₂ hs₂) (Subtype.ext haF_eq)).trans huF
          · have hexF : ∃ x ∈ s, m₁ ≤ x.1 := by
              by_contra hc; exact h1 fun x hx ↦ lt_of_not_ge fun hge ↦ hc ⟨x, hx, hge⟩
            have hexT : ∃ x ∈ s, x.1 < m₁ := by
              by_contra hc; exact h2 fun x hx ↦ le_of_not_gt fun hlt ↦ hc ⟨x, hx, hlt⟩
            obtain ⟨xF, hxF, hxF_ge⟩ := hexF
            obtain ⟨xT, hxT, hxT_lt⟩ := hexT
            refine ⟨⟨⟨xT, hxT⟩, ?_⟩, ⟨⟨xF, hxF⟩, ?_⟩⟩
            · rw [hB_cross s hs h1 h2]; exact decide_eq_true hxT_lt
            · rw [hB_cross s hs h1 h2]; exact decide_eq_false (not_lt_of_ge hxF_ge)
      have hunif : B.IsUniformlyDirected := fun i j hadj ↦ by
        obtain ⟨k, hij, hik, hjk, htr, hfl⟩ :=
          (zeroImpDigraph_adj_iff_exists B Finset.univ _ _).1 hadj
        change i ≠ j at hij
        change i ≠ k.1 at hik
        change j ≠ k.1 at hjk
        let s : Finset (Fin m) := {i, j, k.1}
        have hs : s.card = 3 := card_triple hij hik hjk
        have hi_s : i ∈ s := Finset.mem_insert_self i _
        have hj_s : j ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self j _)
        have hk_s : k.1 ∈ s :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self k.1))
        change B.forbidsZeroAt s hs ⟨i, hi_s⟩ = true at htr
        change B.forbidsZeroAt s hs ⟨j, hj_s⟩ = false at hfl
        by_cases h1 : ∀ x ∈ s, x.1 < m₁
        · let i' : Fin m₁ := ⟨i.1, h1 i hi_s⟩
          let j' : Fin m₁ := ⟨j.1, h1 j hj_s⟩
          let k' : Fin m₁ := ⟨k.1.1, h1 k.1 hk_s⟩
          have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext (Fin.mk.inj h))
          have hik' : i' ≠ k' := fun h ↦ hik (Fin.ext (Fin.mk.inj h))
          have hjk' : j' ≠ k' := fun h ↦ hjk (Fin.ext (Fin.mk.inj h))
          have hs₁_card : ((s.subtype (fun x : Fin m ↦ x.1 < m₁)).map emb₁).card = 3 := by
            rw [Finset.card_map, Finset.card_subtype,
              Finset.filter_true_of_mem fun x hx ↦ h1 x hx]; exact hs
          have hmap1 : {i', j', k'} = (s.subtype (fun x : Fin m ↦ x.1 < m₁)).map emb₁ := by
            refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
              (by rw [card_triple hij' hik' hjk', hs₁_card])
            rcases Finset.mem_insert.1 hz with rfl | hz1
            · exact Finset.mem_map.2 ⟨⟨i, h1 i hi_s⟩, Finset.mem_subtype.2 hi_s, rfl⟩
            · rcases Finset.mem_insert.1 hz1 with rfl | hz2
              · exact Finset.mem_map.2 ⟨⟨j, h1 j hj_s⟩, Finset.mem_subtype.2 hj_s, rfl⟩
              · rw [Finset.mem_singleton.1 hz2]
                exact Finset.mem_map.2 ⟨⟨k.1, h1 k.1 hk_s⟩, Finset.mem_subtype.2 hk_s, rfl⟩
          rw [hB_left s hs h1] at htr hfl
          exact Fin.lt_def.2 (Fin.lt_def.1 (hunif₁ i' j'
            ((zeroImpDigraph_adj_iff_exists B₁ Finset.univ _ _).2
              ⟨⟨k', Finset.mem_univ _⟩, hij', hik', hjk',
                (B₁.forbidsZeroAt_congr hmap1 (card_triple hij' hik' hjk') hs₁_card rfl).trans htr,
                (B₁.forbidsZeroAt_congr hmap1 (card_triple hij' hik' hjk') hs₁_card rfl).trans
                  hfl⟩)))
        · by_cases h2 : ∀ x ∈ s, m₁ ≤ x.1
          · have hi := h2 i hi_s
            have hj := h2 j hj_s
            have hk := h2 k.1 hk_s
            let i' : Fin m₂ := ⟨i.1 - m₁, by have := i.2; omega⟩
            let j' : Fin m₂ := ⟨j.1 - m₁, by have := j.2; omega⟩
            let k' : Fin m₂ := ⟨k.1.1 - m₁, by have := k.1.2; omega⟩
            have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext (by
              have hv : i'.1 = j'.1 := congrArg Fin.val h
              dsimp only [i', j'] at hv; omega))
            have hik' : i' ≠ k' := fun h ↦ hik (Fin.ext (by
              have hv : i'.1 = k'.1 := congrArg Fin.val h
              dsimp only [i', k'] at hv; omega))
            have hjk' : j' ≠ k' := fun h ↦ hjk (Fin.ext (by
              have hv : j'.1 = k'.1 := congrArg Fin.val h
              dsimp only [j', k'] at hv; omega))
            have hs₂_card : ((s.subtype (fun x : Fin m ↦ m₁ ≤ x.1)).map emb₂).card = 3 := by
              rw [Finset.card_map, Finset.card_subtype,
                Finset.filter_true_of_mem fun x hx ↦ h2 x hx]; exact hs
            have hmap2 : {i', j', k'} = (s.subtype (fun x : Fin m ↦ m₁ ≤ x.1)).map emb₂ := by
              refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
                (by rw [card_triple hij' hik' hjk', hs₂_card])
              rcases Finset.mem_insert.1 hz with rfl | hz1
              · exact Finset.mem_map.2 ⟨⟨i, hi⟩, Finset.mem_subtype.2 hi_s, rfl⟩
              · rcases Finset.mem_insert.1 hz1 with rfl | hz2
                · exact Finset.mem_map.2 ⟨⟨j, hj⟩, Finset.mem_subtype.2 hj_s, rfl⟩
                · rw [Finset.mem_singleton.1 hz2]
                  exact Finset.mem_map.2 ⟨⟨k.1, hk⟩, Finset.mem_subtype.2 hk_s, rfl⟩
            rw [hB_right s hs h1 h2] at htr hfl
            have hlt₂ := Fin.lt_def.1 (hunif₂ i' j'
              ((zeroImpDigraph_adj_iff_exists B₂ Finset.univ _ _).2
                ⟨⟨k', Finset.mem_univ _⟩, hij', hik', hjk',
                  (B₂.forbidsZeroAt_congr hmap2 (card_triple hij' hik' hjk') hs₂_card rfl).trans
                    htr,
                  (B₂.forbidsZeroAt_congr hmap2 (card_triple hij' hik' hjk') hs₂_card rfl).trans
                    hfl⟩))
            dsimp only [i', j'] at hlt₂; exact Fin.lt_def.2 (by omega)
          · rw [hB_cross s hs h1 h2, decide_eq_true_eq] at htr
            rw [hB_cross s hs h1 h2, decide_eq_false_iff_not] at hfl
            dsimp only at htr hfl
            exact Fin.lt_def.2 (by omega)
      refine ⟨σ, B, hB, hunif, TCM.ext fun T hT ↦ ?_⟩
      by_cases h1 : ∀ x ∈ T, x.1 < m₁
      · let T₁ := (T.subtype (fun x : Fin m ↦ x.1 < m₁)).map emb₁
        have hT₁ : T₁.card = 3 := by
          rw [Finset.card_map, Finset.card_subtype,
            Finset.filter_true_of_mem fun x hx ↦ h1 x hx]; exact hT
        generalize he1 : (B₁.toTCM hB₁).choice T₁ hT₁ = c1
        induction c1 using Sym2.ind with | _ a b =>
          have ha₁ : a ∈ T₁ := (B₁.toTCM hB₁).choice_mem T₁ hT₁ a (he1 ▸ Sym2.mem_mk_left a b)
          have hb₁ : b ∈ T₁ := (B₁.toTCM hB₁).choice_mem T₁ hT₁ b (he1 ▸ Sym2.mem_mk_right a b)
          have hab₁ : a ≠ b := Sym2.mk_isDiag_iff.not.1 (he1 ▸ (B₁.toTCM hB₁).not_isDiag T₁ hT₁)
          obtain ⟨xa, hxa, rfl⟩ := Finset.mem_map.1 ha₁
          obtain ⟨xb, hxb, rfl⟩ := Finset.mem_map.1 hb₁
          have hxaT : xa.1 ∈ T := Finset.mem_subtype.1 hxa
          have hxbT : xb.1 ∈ T := Finset.mem_subtype.1 hxb
          have hxab : xa.1 ≠ xb.1 := fun h ↦ hab₁ (congrArg emb₁ (Subtype.ext h))
          have htoB : (B.toTCM hB).choice T hT = s(xa.1, xb.1) := by
            rw [B.toTCM_choice_eq_iff hB hT hxaT hxbT hxab, hB_left T hT h1, hB_left T hT h1]
            exact (B₁.toTCM_choice_eq_iff hB₁ hT₁ ha₁ hb₁ hab₁).1 he1
          rw [htoB]; symm; rw [TCM.comap_choice_eq_iff]
          have hG1_eq : (G₁.comap σ₁.toEmbedding).choice T₁ hT₁ = s(emb₁ xa, emb₁ xb) :=
            hto₁ ▸ he1
          rw [TCM.comap_choice_eq_iff, TCM.comap_choice_eq_iff,
            TCM.restrict_choice_eq_iff] at hG1_eq
          convert hG1_eq using 2
          · ext z; constructor
            · intro hz
              obtain ⟨w, hwT, rfl⟩ := Finset.mem_map.1 hz
              have hw1 : w.1 < m₁ := h1 w hwT
              change σ w ∈ _
              rw [hσ_left w hw1]
              change (e₁ (σ₁ (emb₁ ⟨w, hw1⟩))).1 ∈ _
              exact Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _
                (Finset.mem_map_of_mem _ (Finset.mem_map_of_mem emb₁ (Finset.mem_subtype.2 hwT))))
            · intro hz
              obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.1 hz
              obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.1 hy₁
              obtain ⟨y₃, hy₃, rfl⟩ := Finset.mem_map.1 hy₂
              obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy₃
              change (e₁ (σ₁ (emb₁ w))).1 ∈ T.map σ.toEmbedding
              rw [show (e₁ (σ₁ (emb₁ w))).1 = σ w.1 from (hσ_left w.1 w.2).symm]
              exact Finset.mem_map_of_mem _ (Finset.mem_subtype.1 hw)
          · exact hσ_left xa.1 xa.2
          · exact hσ_left xb.1 xb.2
      · by_cases h2 : ∀ x ∈ T, m₁ ≤ x.1
        · let T₂ := (T.subtype (fun x : Fin m ↦ m₁ ≤ x.1)).map emb₂
          have hT₂ : T₂.card = 3 := by
            rw [Finset.card_map, Finset.card_subtype,
              Finset.filter_true_of_mem fun x hx ↦ h2 x hx]; exact hT
          generalize he2 : (B₂.toTCM hB₂).choice T₂ hT₂ = c2
          induction c2 using Sym2.ind with | _ a b =>
            have ha₂ : a ∈ T₂ := (B₂.toTCM hB₂).choice_mem T₂ hT₂ a (he2 ▸ Sym2.mem_mk_left a b)
            have hb₂ : b ∈ T₂ := (B₂.toTCM hB₂).choice_mem T₂ hT₂ b (he2 ▸ Sym2.mem_mk_right a b)
            have hab₂ : a ≠ b := Sym2.mk_isDiag_iff.not.1 (he2 ▸ (B₂.toTCM hB₂).not_isDiag T₂ hT₂)
            obtain ⟨xa, hxa, rfl⟩ := Finset.mem_map.1 ha₂
            obtain ⟨xb, hxb, rfl⟩ := Finset.mem_map.1 hb₂
            have hxaT : xa.1 ∈ T := Finset.mem_subtype.1 hxa
            have hxbT : xb.1 ∈ T := Finset.mem_subtype.1 hxb
            have hxab : xa.1 ≠ xb.1 := fun h ↦ hab₂ (congrArg emb₂ (Subtype.ext h))
            have htoB : (B.toTCM hB).choice T hT = s(xa.1, xb.1) := by
              rw [B.toTCM_choice_eq_iff hB hT hxaT hxbT hxab, hB_right T hT h1 h2,
                hB_right T hT h1 h2]
              exact (B₂.toTCM_choice_eq_iff hB₂ hT₂ ha₂ hb₂ hab₂).1 he2
            rw [htoB]; symm; rw [TCM.comap_choice_eq_iff]
            have hG2_eq : (G₂.comap σ₂.toEmbedding).choice T₂ hT₂ = s(emb₂ xa, emb₂ xb) :=
              hto₂ ▸ he2
            rw [TCM.comap_choice_eq_iff, TCM.comap_choice_eq_iff,
              TCM.restrict_choice_eq_iff] at hG2_eq
            convert hG2_eq using 2
            · ext z; constructor
              · intro hz
                obtain ⟨w, hwT, rfl⟩ := Finset.mem_map.1 hz
                have hw2 : m₁ ≤ w.1 := h2 w hwT
                change σ w ∈ _
                rw [hσ_right w hw2]
                change (e₂ (σ₂ (emb₂ ⟨w, hw2⟩))).1 ∈ _
                exact Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _
                  (Finset.mem_map_of_mem _ (Finset.mem_map_of_mem emb₂ (Finset.mem_subtype.2 hwT))))
              · intro hz
                obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.1 hz
                obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.1 hy₁
                obtain ⟨y₃, hy₃, rfl⟩ := Finset.mem_map.1 hy₂
                obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy₃
                change (e₂ (σ₂ (emb₂ w))).1 ∈ T.map σ.toEmbedding
                rw [show (e₂ (σ₂ (emb₂ w))).1 = σ w.1 from (hσ_right w.1 w.2).symm]
                exact Finset.mem_map_of_mem _ (Finset.mem_subtype.1 hw)
            · exact hσ_right xa.1 xa.2
            · exact hσ_right xb.1 xb.2
        · obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.1 hT
          have hmemT : ∀ w, w ∈ T ↔ w = x ∨ w = y ∨ w = z := fun w ↦ by simp [hTeq]
          have hσV1 : ∀ w : Fin m, w.1 < m₁ → σ w ∈ V₁ := fun w hw ↦ by
            rw [hσ_left w hw]; exact (e₁ _).2
          have hσV2 : ∀ w : Fin m, m₁ ≤ w.1 → σ w ∈ V₂ := fun w hw ↦ by
            rw [hσ_right w hw]; exact (e₂ _).2
          have hcross_left : ∀ u v w : Fin m, u ∈ T → v ∈ T → w ∈ T →
              u.1 < m₁ → v.1 < m₁ → m₁ ≤ w.1 → u ≠ v →
              (B.toTCM hB).choice T hT = (G.comap σ.toEmbedding).choice T hT := by
            intro u v w hu hv hw hu1 hv1 hw2 huv
            have heq_f : B.forbidsZeroAt T hT ⟨u, hu⟩ = B.forbidsZeroAt T hT ⟨v, hv⟩ := by
              rw [hB_cross T hT h1 h2, hB_cross T hT h1 h2, decide_eq_true hu1,
                decide_eq_true hv1]
            rw [(B.toTCM_choice_eq_iff hB hT hu hv huv).2 heq_f]
            symm; rw [TCM.comap_choice_eq_iff]
            exact hleft (T.map σ.toEmbedding) ((Finset.card_map _).trans hT) (σ u) (σ v) (σ w)
              (Finset.mem_map_of_mem _ hu) (Finset.mem_map_of_mem _ hv)
              (Finset.mem_map_of_mem _ hw) (hσV1 u hu1) (hσV1 v hv1) (hσV2 w hw2)
              (σ.injective.ne huv)
          have hcross_right : ∀ u v w : Fin m, u ∈ T → v ∈ T → w ∈ T →
              u.1 < m₁ → m₁ ≤ v.1 → m₁ ≤ w.1 → v ≠ w →
              (B.toTCM hB).choice T hT = (G.comap σ.toEmbedding).choice T hT := by
            intro u v w hu hv hw hu1 hv2 hw2 hvw
            have heq_f : B.forbidsZeroAt T hT ⟨v, hv⟩ = B.forbidsZeroAt T hT ⟨w, hw⟩ := by
              rw [hB_cross T hT h1 h2, hB_cross T hT h1 h2, decide_eq_false (not_lt_of_ge hv2),
                decide_eq_false (not_lt_of_ge hw2)]
            rw [(B.toTCM_choice_eq_iff hB hT hv hw hvw).2 heq_f]
            symm; rw [TCM.comap_choice_eq_iff]
            exact hright (T.map σ.toEmbedding) ((Finset.card_map _).trans hT) (σ u) (σ v) (σ w)
              (Finset.mem_map_of_mem _ hu) (Finset.mem_map_of_mem _ hv)
              (Finset.mem_map_of_mem _ hw) (hσV1 u hu1) (hσV2 v hv2) (hσV2 w hw2)
              (σ.injective.ne hvw)
          have hxT : x ∈ T := (hmemT x).2 (Or.inl rfl)
          have hyT : y ∈ T := (hmemT y).2 (Or.inr (Or.inl rfl))
          have hzT : z ∈ T := (hmemT z).2 (Or.inr (Or.inr rfl))
          rcases lt_or_ge x.1 m₁ with hx1 | hx2 <;>
            rcases lt_or_ge y.1 m₁ with hy1 | hy2 <;>
            rcases lt_or_ge z.1 m₁ with hz1 | hz2
          · exact (h1 fun w hw ↦ by rcases (hmemT w).1 hw with rfl | rfl | rfl <;> assumption).elim
          · exact hcross_left x y z hxT hyT hzT hx1 hy1 hz2 hxy
          · exact hcross_left x z y hxT hzT hyT hx1 hz1 hy2 hxz
          · exact hcross_right x y z hxT hyT hzT hx1 hy2 hz2 hyz
          · exact hcross_left y z x hyT hzT hxT hy1 hz1 hx2 hyz
          · exact hcross_right y x z hyT hxT hzT hy1 hx2 hz2 hxz
          · exact hcross_right z x y hzT hxT hyT hz1 hx2 hy2 hxy
          · exact (h2 fun w hw ↦ by rcases (hmemT w).1 hw with rfl | rfl | rfl <;> assumption).elim

/-- For every `m : ℕ` and `3 ≤ r`,
`H_2(m, (r - 1)/(r - 2)) * (r - 2)^{m - 2} ≤ forb(m, r, M) - (r - 1)^m - m(r - 1)^{m - 1}`. -/
theorem forb_targetM_ge_maxTwoRecWeight {m r : ℕ} (hr : 3 ≤ r) :
    maxTwoRecWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) * ((r : ℝ) - 2) ^ (m - 2) ≤
      (forb m r (targetMR r (by omega)) : ℝ) - ((r : ℝ) - 1) ^ m -
        (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) := by
  let α : ℝ := ((r : ℝ) - 1) / ((r : ℝ) - 2)
  obtain ⟨G, hGrec, hGw⟩ := exists_extremal_twoRecursive m α
  obtain ⟨σ, B, hB, hunif, hto⟩ := exists_perm_uniformlyDirected_goodChoice hGrec
  have hle_forb : forbChoice m r B ≤ forb m r (targetMR r (by omega)) := by
    rw [forb_targetM_eq_max_forbChoice (by omega : 2 ≤ r)]
    exact Finset.le_sup (f := forbChoice m r) (Finset.mem_univ B)
  have heq_B := forbChoice_eq_add_sum_nonEdgeCount_of_forall_isAcyclic (by omega : 2 ≤ r) hB
    hunif.isAcyclic_zeroImpDigraph
  have hreal : (((r - 1) ^ m + m * (r - 1) ^ (m - 1) +
      ∑ X : Finset (Fin m), nonEdgeCount B X * (r - 2) ^ (m - X.card) : ℕ) : ℝ) ≤
      (forb m r (targetMR r (by omega)) : ℝ) := by
    rw [← heq_B]; exact_mod_cast hle_forb
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  push_cast at hreal
  rw [hr1, hr2, sum_nonEdgeCount_mul_pow hr hB, hto, TCM.tcmWeight_comap_equiv, hGw] at hreal
  dsimp [α] at hreal
  linarith

end RewriteSumAndBounds

end Papers.arxiv_2312_11446
