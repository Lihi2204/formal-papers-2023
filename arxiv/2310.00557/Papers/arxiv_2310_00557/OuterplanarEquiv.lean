module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00557.Defs

import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# Equivalence of Combinatorial and Topological Outerplanarity

This module proves that a finite simple graph `G` is combinatorially outerplanar (`G.IsOuterplanar`,
excluding `K_4` and `K_{2,3}` minors) if and only if `G` admits an outerplanar plane drawing
`(ν, γ)` in `ℂ`, via non-crossing `Fin n` orderings and parabolic straight-line drawings.

## Main declarations

- `Papers.arxiv_2310_00557.IsOuterplanar.exists_hasNoncrossingEdges_equiv`
- `Papers.arxiv_2310_00557.HasNoncrossingEdges.exists_isOuterplanarDrawing`
- `Papers.arxiv_2310_00557.IsOuterplanarDrawing.isOuterplanar`
- `Papers.arxiv_2310_00557.isOuterplanar_iff_exists_isOuterplanarDrawing`

## Source correspondence

- `outerplanarck.tex`, lines 66–76.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Bornology Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Combinatorial non-crossing orderings and equivalence with `IsOuterplanarDrawing` -/

section OuterplanarEquivalence

variable {W V : Type*}

private lemma hasNoncrossingEdges_of_vertex_cut_induce {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {G : SimpleGraph V} {S₁ S₂ : Set V} {v : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {v})
    (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y)
    {e₁ : Fin m₁ ≃ S₁} {e₂ : Fin m₂ ≃ S₂}
    (he₁0 : (e₁ ⟨0, hm₁⟩).1 = v) (he₂0 : (e₂ ⟨0, hm₂⟩).1 = v)
    (hnc₁ : ((G.induce S₁).comap e₁.toEmbedding).HasNoncrossingEdges)
    (hnc₂ : ((G.induce S₂).comap e₂.toEmbedding).HasNoncrossingEdges) :
    ∃ (e : Fin (m₁ + m₂ - 1) ≃ V),
      e ⟨0, by omega⟩ = v ∧ (G.comap e.toEmbedding).HasNoncrossingEdges := by
  classical
  let f : Fin (m₁ + m₂ - 1) → V := fun i ↦
    if hi : i.val < m₁ then (e₁ ⟨i.val, hi⟩).1
    else (e₂ ⟨i.val - m₁ + 1, by have := i.isLt; omega⟩).1
  have hf_left : ∀ (i : Fin (m₁ + m₂ - 1)) (hi : i.val < m₁),
      f i = (e₁ ⟨i.val, hi⟩).1 := fun i hi ↦ dite_eq_left hi
  have hf_right : ∀ (i : Fin (m₁ + m₂ - 1)) (hi : m₁ ≤ i.val),
      f i = (e₂ ⟨i.val - m₁ + 1, by have := i.isLt; omega⟩).1 :=
    fun i hi ↦ dite_eq_right (not_lt.mpr hi)
  have hf_inj : Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (e₁.injective (Subtype.ext hij)))
    · exfalso
      have hj_ne0 : (⟨j.val - m₁ + 1, by have := j.isLt; omega⟩ : Fin m₂) ≠ ⟨0, hm₂⟩ := by
        intro h; exact Nat.succ_ne_zero _ (Fin.mk.inj h)
      have hjv : (e₂ ⟨j.val - m₁ + 1, by have := j.isLt; omega⟩).1 ≠ v :=
        fun h ↦ hj_ne0 (e₂.injective (Subtype.ext (h.trans he₂0.symm)))
      exact hjv (mem_singleton_iff.mp (hint ▸ ⟨hij ▸ (e₁ ⟨i.val, hi⟩).2,
        (e₂ ⟨j.val - m₁ + 1, by have := j.isLt; omega⟩).2⟩))
    · exfalso
      have hi_ne0 : (⟨i.val - m₁ + 1, by have := i.isLt; omega⟩ : Fin m₂) ≠ ⟨0, hm₂⟩ := by
        intro h; exact Nat.succ_ne_zero _ (Fin.mk.inj h)
      have hiv : (e₂ ⟨i.val - m₁ + 1, by have := i.isLt; omega⟩).1 ≠ v :=
        fun h ↦ hi_ne0 (e₂.injective (Subtype.ext (h.trans he₂0.symm)))
      exact hiv (mem_singleton_iff.mp (hint ▸ ⟨hij.symm ▸ (e₁ ⟨j.val, hj⟩).2,
        (e₂ ⟨i.val - m₁ + 1, by have := i.isLt; omega⟩).2⟩))
    · have hidx := Fin.mk.inj (e₂.injective (Subtype.ext hij))
      have := i.isLt; have := j.isLt
      exact Fin.ext (by omega)
  have hf_surj : Surjective f := by
    intro x
    rcases (Set.ext_iff.mp hcov x).mpr trivial with hx₁ | hx₂
    · let a := e₁.symm ⟨x, hx₁⟩
      have ha_lt := a.isLt
      refine ⟨⟨a.val, by omega⟩, ?_⟩
      rw [hf_left _ ha_lt]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨x, hx₁⟩)
    · by_cases hxv : x = v
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hf_left _ hm₁]
        exact he₁0.trans hxv.symm
      · let b := e₂.symm ⟨x, hx₂⟩
        have hb_lt := b.isLt
        have hb0 : b.val ≠ 0 := by
          intro h0
          have hb_eq : b = ⟨0, hm₂⟩ := Fin.ext h0
          have hx_eq : x = v :=
            (congrArg Subtype.val (e₂.apply_symm_apply ⟨x, hx₂⟩)).symm.trans
              (congrArg (Subtype.val ∘ e₂) hb_eq |>.trans he₂0)
          exact hxv hx_eq
        refine ⟨⟨m₁ + b.val - 1, by omega⟩, ?_⟩
        rw [hf_right _ (by change m₁ ≤ m₁ + b.val - 1; omega)]
        have hsub : (⟨(m₁ + b.val - 1) - m₁ + 1, by omega⟩ : Fin m₂) = b :=
          Fin.ext (by change (m₁ + b.val - 1) - m₁ + 1 = b.val; omega)
        rw [hsub]
        exact congrArg Subtype.val (e₂.apply_symm_apply ⟨x, hx₂⟩)
  let e : Fin (m₁ + m₂ - 1) ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he0 : e ⟨0, by omega⟩ = v := (hf_left ⟨0, by omega⟩ hm₁).trans he₁0
  refine ⟨e, he0, ?_⟩
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  change G.Adj (f i) (f k) at hik
  change G.Adj (f j) (f l) at hjl
  have hno_cross_idx : ∀ a b : Fin (m₁ + m₂ - 1),
      0 < a.val → a.val < m₁ → m₁ ≤ b.val → ¬ G.Adj (f a) (f b) := by
    intro a b ha0 ham₁ hbm₁ hadj
    have hfa : f a ∈ S₁ \ {v} := by
      rw [hf_left a ham₁]
      refine ⟨(e₁ ⟨a.val, ham₁⟩).2, fun hEq ↦ ?_⟩
      have := Fin.mk.inj (e₁.injective (Subtype.ext (hEq.trans he₁0.symm)))
      omega
    have hfb : f b ∈ S₂ \ {v} := by
      rw [hf_right b hbm₁]
      refine ⟨(e₂ ⟨b.val - m₁ + 1, by have := b.isLt; omega⟩).2, fun hEq ↦ ?_⟩
      have := Fin.mk.inj (e₂.injective (Subtype.ext (hEq.trans he₂0.symm)))
      omega
    exact hno_cross (f a) hfa (f b) hfb hadj
  have hj_pos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
  have hi_bound := i.isLt; have hj_bound := j.isLt
  have hk_bound := k.isLt; have hl_bound := l.isLt
  have hij_val : i.val < j.val := hij
  have hjk_val : j.val < k.val := hjk
  have hkl_val : k.val < l.val := hkl
  by_cases hl_lt : l.val < m₁
  · have hi_lt : i.val < m₁ := by omega
    have hj_lt : j.val < m₁ := by omega
    have hk_lt : k.val < m₁ := by omega
    have hik₁ : ((G.induce S₁).comap e₁.toEmbedding).Adj ⟨i.val, hi_lt⟩ ⟨k.val, hk_lt⟩ := by
      rwa [hf_left i hi_lt, hf_left k hk_lt] at hik
    have hjl₁ : ((G.induce S₁).comap e₁.toEmbedding).Adj ⟨j.val, hj_lt⟩ ⟨l.val, hl_lt⟩ := by
      rwa [hf_left j hj_lt, hf_left l hl_lt] at hjl
    exact hnc₁ ⟨⟨i.val, hi_lt⟩, ⟨j.val, hj_lt⟩, ⟨k.val, hk_lt⟩, ⟨l.val, hl_lt⟩,
      hij, hjk, hkl, hik₁, hjl₁⟩
  · have hl_ge : m₁ ≤ l.val := by omega
    have hj_ge : m₁ ≤ j.val := by
      by_contra hj_lt
      exact hno_cross_idx j l hj_pos (by omega) hl_ge hjl
    have hk_ge : m₁ ≤ k.val := by omega
    by_cases hi_lt : i.val < m₁
    · have hi0 : i.val = 0 := by
        by_contra hi_ne0
        exact hno_cross_idx i k (by omega) hi_lt hk_ge hik
      have hfi : f i = (e₂ ⟨0, hm₂⟩).1 := by
        rw [hf_left i hi_lt]
        have : (⟨i.val, hi_lt⟩ : Fin m₁) = ⟨0, hm₁⟩ := Fin.ext hi0
        rw [this, he₁0, he₂0]
      have hik₂ : ((G.induce S₂).comap e₂.toEmbedding).Adj
          ⟨0, hm₂⟩ ⟨k.val - m₁ + 1, by omega⟩ := by
        change G.Adj (e₂ ⟨0, hm₂⟩).1 (e₂ ⟨k.val - m₁ + 1, by omega⟩).1
        rwa [← hfi, ← hf_right k hk_ge]
      have hjl₂ : ((G.induce S₂).comap e₂.toEmbedding).Adj
          ⟨j.val - m₁ + 1, by omega⟩ ⟨l.val - m₁ + 1, by omega⟩ := by
        rwa [hf_right j hj_ge, hf_right l hl_ge] at hjl
      exact hnc₂ ⟨⟨0, hm₂⟩, ⟨j.val - m₁ + 1, by omega⟩, ⟨k.val - m₁ + 1, by omega⟩,
        ⟨l.val - m₁ + 1, by omega⟩,
        Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega),
        hik₂, hjl₂⟩
    · have hi_ge : m₁ ≤ i.val := by omega
      have hik₂ : ((G.induce S₂).comap e₂.toEmbedding).Adj
          ⟨i.val - m₁ + 1, by omega⟩ ⟨k.val - m₁ + 1, by omega⟩ := by
        rwa [hf_right i hi_ge, hf_right k hk_ge] at hik
      have hjl₂ : ((G.induce S₂).comap e₂.toEmbedding).Adj
          ⟨j.val - m₁ + 1, by omega⟩ ⟨l.val - m₁ + 1, by omega⟩ := by
        rwa [hf_right j hj_ge, hf_right l hl_ge] at hjl
      exact hnc₂ ⟨⟨i.val - m₁ + 1, by omega⟩, ⟨j.val - m₁ + 1, by omega⟩,
        ⟨k.val - m₁ + 1, by omega⟩, ⟨l.val - m₁ + 1, by omega⟩,
        Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega),
        hik₂, hjl₂⟩

private lemma hasNoncrossingEdges_of_disjoint_induce {m₁ m₂ : ℕ}
    {G : SimpleGraph V} {S : Set V}
    (hno_cross : ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ G.Adj x y)
    {e₁ : Fin m₁ ≃ S} {e₂ : Fin m₂ ≃ (Sᶜ : Set V)}
    (hnc₁ : ((G.induce S).comap e₁.toEmbedding).HasNoncrossingEdges)
    (hnc₂ : ((G.induce Sᶜ).comap e₂.toEmbedding).HasNoncrossingEdges) :
    ∃ (e : Fin (m₁ + m₂) ≃ V),
      (∀ (h1 : 0 < m₁), e ⟨0, by omega⟩ = (e₁ ⟨0, h1⟩).1) ∧
      (G.comap e.toEmbedding).HasNoncrossingEdges := by
  classical
  let f : Fin (m₁ + m₂) → V := fun i ↦
    if hi : i.val < m₁ then (e₁ ⟨i.val, hi⟩).1 else (e₂ ⟨i.val - m₁, by have := i.isLt; omega⟩).1
  have hf_left : ∀ (i : Fin (m₁ + m₂)) (hi : i.val < m₁), f i = (e₁ ⟨i.val, hi⟩).1 :=
    fun i hi ↦ dite_eq_left hi
  have hf_right : ∀ (i : Fin (m₁ + m₂)) (hi : m₁ ≤ i.val),
      f i = (e₂ ⟨i.val - m₁, by have := i.isLt; omega⟩).1 :=
    fun i hi ↦ dite_eq_right (not_lt.mpr hi)
  have hf_inj : Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (e₁.injective (Subtype.ext hij)))
    · exact ((e₂ ⟨j.val - m₁, by have := j.isLt; omega⟩).2 (hij ▸ (e₁ ⟨i.val, hi⟩).2)).elim
    · exact ((e₂ ⟨i.val - m₁, by have := i.isLt; omega⟩).2 (hij.symm ▸ (e₁ ⟨j.val, hj⟩).2)).elim
    · have hidx := Fin.mk.inj (e₂.injective (Subtype.ext hij))
      have := i.isLt; have := j.isLt
      exact Fin.ext (by omega)
  have hf_surj : Surjective f := by
    intro x
    by_cases hx : x ∈ S
    · let a := e₁.symm ⟨x, hx⟩
      have ha_lt := a.isLt
      refine ⟨⟨a.val, by omega⟩, ?_⟩
      rw [hf_left _ ha_lt]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨x, hx⟩)
    · let b := e₂.symm ⟨x, hx⟩
      have hb_lt := b.isLt
      refine ⟨⟨m₁ + b.val, by omega⟩, ?_⟩
      rw [hf_right _ (by change m₁ ≤ m₁ + b.val; omega)]
      have hsub : (⟨(m₁ + b.val) - m₁, by omega⟩ : Fin m₂) = b :=
        Fin.ext (by change (m₁ + b.val) - m₁ = b.val; omega)
      rw [hsub]
      exact congrArg Subtype.val (e₂.apply_symm_apply ⟨x, hx⟩)
  let e : Fin (m₁ + m₂) ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e, fun h1 ↦ hf_left ⟨0, by omega⟩ h1, ?_⟩
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  change G.Adj (f i) (f k) at hik
  change G.Adj (f j) (f l) at hjl
  have hno_cross_idx : ∀ a b : Fin (m₁ + m₂), a.val < m₁ → m₁ ≤ b.val → ¬ G.Adj (f a) (f b) := by
    intro a b ha hb hadj
    rw [hf_left a ha, hf_right b hb] at hadj
    exact hno_cross _ (e₁ ⟨a.val, ha⟩).2 _ (e₂ ⟨b.val - m₁, by have := b.isLt; omega⟩).2 hadj
  have hi_bound := i.isLt; have hj_bound := j.isLt
  have hk_bound := k.isLt; have hl_bound := l.isLt
  have hij_val : i.val < j.val := hij
  have hjk_val : j.val < k.val := hjk
  have hkl_val : k.val < l.val := hkl
  by_cases hl_lt : l.val < m₁
  · have hi_lt : i.val < m₁ := by omega
    have hj_lt : j.val < m₁ := by omega
    have hk_lt : k.val < m₁ := by omega
    have hik₁ : ((G.induce S).comap e₁.toEmbedding).Adj ⟨i.val, hi_lt⟩ ⟨k.val, hk_lt⟩ := by
      rwa [hf_left i hi_lt, hf_left k hk_lt] at hik
    have hjl₁ : ((G.induce S).comap e₁.toEmbedding).Adj ⟨j.val, hj_lt⟩ ⟨l.val, hl_lt⟩ := by
      rwa [hf_left j hj_lt, hf_left l hl_lt] at hjl
    exact hnc₁ ⟨⟨i.val, hi_lt⟩, ⟨j.val, hj_lt⟩, ⟨k.val, hk_lt⟩, ⟨l.val, hl_lt⟩,
      hij, hjk, hkl, hik₁, hjl₁⟩
  · have hl_ge : m₁ ≤ l.val := by omega
    have hj_ge : m₁ ≤ j.val := by
      by_contra hj_lt; exact hno_cross_idx j l (by omega) hl_ge hjl
    have hk_ge : m₁ ≤ k.val := by omega
    have hi_ge : m₁ ≤ i.val := by
      by_contra hi_lt; exact hno_cross_idx i k (by omega) hk_ge hik
    have hik₂ : ((G.induce Sᶜ).comap e₂.toEmbedding).Adj
        ⟨i.val - m₁, by omega⟩ ⟨k.val - m₁, by omega⟩ := by
      rwa [hf_right i hi_ge, hf_right k hk_ge] at hik
    have hjl₂ : ((G.induce Sᶜ).comap e₂.toEmbedding).Adj
        ⟨j.val - m₁, by omega⟩ ⟨l.val - m₁, by omega⟩ := by
      rwa [hf_right j hj_ge, hf_right l hl_ge] at hjl
    exact hnc₂ ⟨⟨i.val - m₁, by omega⟩, ⟨j.val - m₁, by omega⟩,
      ⟨k.val - m₁, by omega⟩, ⟨l.val - m₁, by omega⟩,
      Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega),
      hik₂, hjl₂⟩

private lemma exists_noncrossing_equiv_aux :
    ∀ (n : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsOuterplanar →
      (hn_pos : 0 < n) → ∀ v₀ : V, ∃ e : Fin n ≃ V, e ⟨0, hn_pos⟩ = v₀ ∧
        (G.comap e.toEmbedding).HasNoncrossingEdges := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hO hn_pos v₀
    classical
    let _ : Fintype V := Fintype.ofFinite V
    by_cases hn3 : n ≤ 3
    · have hf : ∃ e : Fin n ≃ V, e ⟨0, hn_pos⟩ = v₀ := by
        have hcard' : Fintype.card (Fin n) = Fintype.card V := by
          rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
        let e₁ : Fin n ≃ V := Fintype.equivOfCardEq hcard'
        let i₀ := e₁.symm v₀
        let swap := Equiv.swap (⟨0, hn_pos⟩ : Fin n) i₀
        refine ⟨swap.trans e₁, ?_⟩
        simp [swap, i₀]
      obtain ⟨e, he0⟩ := hf
      refine ⟨e, he0, ?_⟩
      rintro ⟨i, j, k, l, hij, hjk, hkl, _, _⟩
      have hij_v : i.val < j.val := hij
      have hjk_v : j.val < k.val := hjk
      have hkl_v : k.val < l.val := hkl
      have := l.isLt; omega
    · have hn4 : 4 ≤ n := by omega
      by_cases hconn : G.Connected
      · by_cases hcut : ∃ v : V, G.IsCutVertex v
        · obtain ⟨v, hv⟩ := hcut
          obtain ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hnc, _⟩ := hv.exists_vertex_cut_union
          have hv₁ : v ∈ S₁ := ((Set.ext_iff.mp hint v).mpr rfl).1
          have hv₂ : v ∈ S₂ := ((Set.ext_iff.mp hint v).mpr rfl).2
          let m₁ := Nat.card S₁
          let m₂ := Nat.card S₂
          have hm_sum : m₁ + m₂ = n + 1 := by
            have h1 : (S₁ ∪ S₂).ncard + (S₁ ∩ S₂).ncard = S₁.ncard + S₂.ncard :=
              Set.ncard_union_add_ncard_inter S₁ S₂ (Set.toFinite S₁) (Set.toFinite S₂)
            rw [hcov, hint, Set.ncard_univ, hcard, Set.ncard_singleton,
              ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h1
            exact h1.symm
          have hm₁_ge2 : 2 ≤ m₁ := by
            obtain ⟨x, hx₁, hxv⟩ := hne₁
            have hne_sub : (⟨x, hx₁⟩ : S₁) ≠ ⟨v, hv₁⟩ := fun h ↦ hxv (congrArg Subtype.val h)
            have : Nontrivial S₁ := ⟨⟨⟨x, hx₁⟩, ⟨v, hv₁⟩, hne_sub⟩⟩
            exact Finite.one_lt_card
          have hm₂_ge2 : 2 ≤ m₂ := by
            obtain ⟨y, hy₂, hyv⟩ := hne₂
            have hne_sub : (⟨y, hy₂⟩ : S₂) ≠ ⟨v, hv₂⟩ := fun h ↦ hyv (congrArg Subtype.val h)
            have : Nontrivial S₂ := ⟨⟨⟨y, hy₂⟩, ⟨v, hv₂⟩, hne_sub⟩⟩
            exact Finite.one_lt_card
          obtain ⟨e₁, he₁0, hnc₁⟩ := ih m₁ (by omega) rfl (hO.induce S₁) (by omega) ⟨v, hv₁⟩
          obtain ⟨e₂, he₂0, hnc₂⟩ := ih m₂ (by omega) rfl (hO.induce S₂) (by omega) ⟨v, hv₂⟩
          obtain ⟨e_raw, _, hnc_raw⟩ := hasNoncrossingEdges_of_vertex_cut_induce
            (by omega) (by omega) hcov hint hnc (congrArg Subtype.val he₁0)
            (congrArg Subtype.val he₂0) hnc₁ hnc₂
          let e_cast : Fin n ≃ V := (finCongr (by omega : n = m₁ + m₂ - 1)).trans e_raw
          have hnc_cast : (G.comap e_cast.toEmbedding).HasNoncrossingEdges := by
            let oemb : Fin n ↪o Fin (m₁ + m₂ - 1) :=
              OrderEmbedding.ofStrictMono (finCongr (by omega)) fun a b hab ↦ hab
            exact hnc_raw.comap_orderEmb oemb
          let _ : NeZero n := ⟨by omega⟩
          let s : Fin n := e_cast.symm v₀
          let e_final : Fin n ≃ V := (finCycle s).trans e_cast
          have he_final0 : e_final ⟨0, hn_pos⟩ = v₀ := by
            change e_cast (finCycle s ⟨0, hn_pos⟩) = v₀
            have h0 : (⟨0, hn_pos⟩ : Fin n) = 0 := rfl
            rw [h0]
            simp [finCycle, s]
          exact ⟨e_final, he_final0, hnc_cast.comap_finCycle s⟩
        · push Not at hcut
          obtain ⟨e₀, he₀0, hNI, _⟩ :=
            IsOuterplanar.exists_noncrossingInterval_equiv_of_not_isCutVertex hO hconn hcut
              (by omega) v₀
          let ec : Fin n ≃ Fin (Nat.card V) := finCongr hcard.symm
          let oemb : Fin n ↪o Fin (Nat.card V) := OrderEmbedding.ofStrictMono ec fun a b h ↦ h
          refine ⟨ec.trans e₀, ?_, hNI.hasNoncrossingEdges.comap_orderEmb oemb⟩
          change e₀ (ec ⟨0, hn_pos⟩) = v₀
          have hec0 : ec ⟨0, hn_pos⟩ = ⟨0, by omega⟩ := rfl
          rw [hec0, he₀0]
      · let S : Set V := {w : V | G.Reachable v₀ w}
        have hv₀S : v₀ ∈ S := SimpleGraph.Reachable.refl v₀
        have hSc_ne : Sᶜ.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
          refine hconn (@SimpleGraph.Connected.mk _ G (fun a b ↦ ?_) ⟨v₀⟩)
          have ha : G.Reachable v₀ a := by change a ∈ S; rw [hempty]; trivial
          have hb : G.Reachable v₀ b := by change b ∈ S; rw [hempty]; trivial
          exact ha.symm.trans hb
        have hno_cross : ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ G.Adj x y :=
          fun x hx y hy hxy ↦ hy (hx.trans hxy.reachable)
        let m₁ := Nat.card S
        let m₂ := Nat.card (Sᶜ : Set V)
        have hm₁_eq : m₁ = S.ncard := Nat.card_coe_set_eq S
        have hm₂_eq : m₂ = Sᶜ.ncard := Nat.card_coe_set_eq Sᶜ
        have hm_sum : m₁ + m₂ = n := by
          rw [hm₁_eq, hm₂_eq, ← hcard]
          exact Set.ncard_add_ncard_compl S
        have hm₁_pos : 0 < m₁ := by
          rw [hm₁_eq]
          exact (Set.ncard_pos (Set.toFinite S)).mpr ⟨v₀, hv₀S⟩
        have hm₂_pos : 0 < m₂ := by
          rw [hm₂_eq]
          exact (Set.ncard_pos (Set.toFinite Sᶜ)).mpr hSc_ne
        obtain ⟨x₂, hx₂⟩ := hSc_ne
        obtain ⟨e₁, he₁0, hnc₁⟩ := ih m₁ (by omega) rfl (hO.induce S) hm₁_pos ⟨v₀, hv₀S⟩
        obtain ⟨e₂, _, hnc₂⟩ := ih m₂ (by omega) rfl (hO.induce Sᶜ) hm₂_pos ⟨x₂, hx₂⟩
        obtain ⟨e_raw, he_raw0, hnc_raw⟩ := hasNoncrossingEdges_of_disjoint_induce
          hno_cross hnc₁ hnc₂
        let ec : Fin n ≃ Fin (m₁ + m₂) := finCongr hm_sum.symm
        let oemb : Fin n ↪o Fin (m₁ + m₂) := OrderEmbedding.ofStrictMono ec fun a b h ↦ h
        refine ⟨ec.trans e_raw, ?_, hnc_raw.comap_orderEmb oemb⟩
        change e_raw (ec ⟨0, hn_pos⟩) = v₀
        have hec0 : ec ⟨0, hn_pos⟩ = ⟨0, by omega⟩ := rfl
        rw [hec0, he_raw0 hm₁_pos, he₁0]

/-- Every finite outerplanar simple graph `G` admits a vertex bijection `e : Fin (Nat.card V) ≃ V`
whose pullback `G.comap e.toEmbedding` has non-crossing edges (`HasNoncrossingEdges`). -/
theorem IsOuterplanar.exists_hasNoncrossingEdges_equiv [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) :
    ∃ e : Fin (Nat.card V) ≃ V, (G.comap e.toEmbedding).HasNoncrossingEdges := by
  classical
  by_cases h0 : Nat.card V = 0
  · have hempty : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact (Nat.card_pos.ne' h0).elim
    let e0 : Fin 0 ≃ V :=
      { toFun := Fin.elim0
        invFun := fun v ↦ hempty.false v |>.elim
        left_inv := fun i ↦ Fin.elim0 i
        right_inv := fun v ↦ hempty.false v |>.elim }
    let e : Fin (Nat.card V) ≃ V := (finCongr h0).trans e0
    refine ⟨e, ?_⟩
    rintro ⟨i, _, _, _, _, _, _, _, _⟩
    exact Fin.elim0 (finCongr h0 i)
  · have hpos : 0 < Nat.card V := Nat.pos_of_ne_zero h0
    obtain ⟨v₀⟩ := (Nat.card_pos_iff.mp hpos).1
    obtain ⟨e, _, hnc⟩ := exists_noncrossing_equiv_aux (Nat.card V) rfl hO hpos v₀
    exact ⟨e, hnc⟩

/-! #### Parabolic straight-line outerplanar drawing of any `HasNoncrossingEdges` graph -/

private def parabolaPoint (x : ℝ) : ℂ := ⟨x, x ^ 2⟩

private lemma parabola_chord_im (a b t : ℝ) :
    ((1 - t) • parabolaPoint a + t • parabolaPoint b).im -
      (((1 - t) • parabolaPoint a + t • parabolaPoint b).re) ^ 2 =
      t * (1 - t) * (b - a) ^ 2 := by
  simp only [parabolaPoint, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

private lemma parabola_chord_pos {a b t : ℝ} (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    (((1 - t) • parabolaPoint a + t • parabolaPoint b).re) ^ 2 <
      ((1 - t) • parabolaPoint a + t • parabolaPoint b).im := by
  have h := parabola_chord_im a b t
  have hpos : 0 < t * (1 - t) * (b - a) ^ 2 :=
    mul_pos (mul_pos ht0 (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm))
  linarith

private lemma parabola_segments_intersect_iff {a c b d s t : ℝ}
    (hac : a < c) (hbd : b < d)
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (heq : (1 - s) • parabolaPoint a + s • parabolaPoint c =
      (1 - t) • parabolaPoint b + t • parabolaPoint d) :
    (a < b ∧ b < c ∧ c < d) ∨ (b < a ∧ a < d ∧ d < c) ∨ (a = b ∧ c = d) := by
  have hre : (1 - s) * a + s * c = (1 - t) * b + t * d := by
    simpa [parabolaPoint, Complex.real_smul] using congrArg Complex.re heq
  have him : (1 - s) * a ^ 2 + s * c ^ 2 = (1 - t) * b ^ 2 + t * d ^ 2 := by
    simpa [parabolaPoint, Complex.real_smul] using congrArg Complex.im heq
  set x := (1 - s) * a + s * c
  have hx_bd : x = (1 - t) * b + t * d := hre
  have hxa : a < x := by dsimp [x]; nlinarith
  have hxc : x < c := by dsimp [x]; nlinarith
  have hxb : b < x := by rw [hx_bd]; nlinarith
  have hxd : x < d := by rw [hx_bd]; nlinarith
  have hprod1 : (1 - s) * a ^ 2 + s * c ^ 2 - x ^ 2 = (c - x) * (x - a) := by
    dsimp [x]; ring
  have hprod2 : (1 - t) * b ^ 2 + t * d ^ 2 - x ^ 2 = (d - x) * (x - b) := by
    rw [hx_bd]; ring
  have hprod_eq : (c - x) * (x - a) = (d - x) * (x - b) := by linarith
  rcases lt_trichotomy a b with hab | rfl | hba
  · left
    refine ⟨hab, hxb.trans hxc, ?_⟩
    by_contra hcd
    have hdc : d ≤ c := le_of_not_gt hcd
    have hlt1 : d - x ≤ c - x := by linarith
    have hlt2 : x - b < x - a := by linarith
    have h1 : (d - x) * (x - b) < (c - x) * (x - a) := by
      calc (d - x) * (x - b) ≤ (c - x) * (x - b) :=
            mul_le_mul_of_nonneg_right hlt1 (by linarith)
        _ < (c - x) * (x - a) := mul_lt_mul_of_pos_left hlt2 (by linarith)
    linarith
  · right; right
    refine ⟨rfl, ?_⟩
    have hxa_pos : 0 < x - a := by linarith
    have hcx : c - x = d - x := mul_right_cancel₀ hxa_pos.ne' hprod_eq
    linarith
  · right; left
    refine ⟨hba, hxa.trans hxd, ?_⟩
    by_contra hdc
    have hcd : c ≤ d := le_of_not_gt hdc
    have hlt1 : c - x ≤ d - x := by linarith
    have hlt2 : x - a < x - b := by linarith
    have h1 : (c - x) * (x - a) < (d - x) * (x - b) := by
      calc (c - x) * (x - a) ≤ (d - x) * (x - a) :=
            mul_le_mul_of_nonneg_right hlt1 (by linarith)
        _ < (d - x) * (x - b) := mul_lt_mul_of_pos_left hlt2 (by linarith)
    linarith

/-- Every graph `H` on `Fin m` with non-crossing edges admits an explicit straight-line outerplanar
drawing in `ℂ` along the parabola `i ↦ (i, i²)`. -/
theorem HasNoncrossingEdges.exists_isOuterplanarDrawing {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) :
    ∃ (ν : Fin m → ℂ) (γ : ∀ ⦃u v : Fin m⦄, H.Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing H ν γ := by
  let ν : Fin m → ℂ := fun i ↦ parabolaPoint (i.val : ℝ)
  let γ : ∀ ⦃u v : Fin m⦄, H.Adj u v → _root_.Path (ν u) (ν v) :=
    fun u v _ ↦ _root_.Path.segment (ν u) (ν v)
  have hν_inj : Injective ν := fun i j hij ↦ by
    have hre : (i.val : ℝ) = (j.val : ℝ) := congrArg Complex.re hij
    exact Fin.ext (Nat.cast_injective hre)
  have hγ_eval : ∀ (u v : Fin m) (h : H.Adj u v) (t : unitInterval),
      γ h t = (1 - (t : ℝ)) • ν u + (t : ℝ) • ν v := fun u v _ t ↦ by
    simp [γ, AffineMap.lineMap_apply_module]
  have hD : H.IsPlanarDrawing ν γ := by
    rw [isPlanarDrawing_iff]
    refine ⟨hν_inj, fun u v h ↦ _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne),
      fun u v h ↦ ?_, fun u v h w ↦ ?_, fun u v u' v' h h' hne ↦ ?_⟩
    · dsimp [γ]
      rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
    · rintro ⟨t, ⟨ht0, ht1⟩, htw⟩
      have ht0' : (0 : ℝ) < t := Subtype.mk_lt_mk.mp ht0
      have ht1' : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht1
      rw [hγ_eval u v h t] at htw
      have hpos := parabola_chord_pos (Nat.cast_injective.ne (Fin.val_ne_of_ne h.ne)) ht0' ht1'
      rw [htw] at hpos
      simp [ν, parabolaPoint] at hpos
    · refine Set.disjoint_left.mpr fun z ⟨s, hs, hzs⟩ ⟨t, ht, hzt⟩ ↦ ?_
      have hs0 : (0 : ℝ) < s := Subtype.mk_lt_mk.mp hs.1
      have hs1 : (s : ℝ) < 1 := Subtype.mk_lt_mk.mp hs.2
      have ht0 : (0 : ℝ) < t := Subtype.mk_lt_mk.mp ht.1
      have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
      rw [hγ_eval u v h s] at hzs
      rw [hγ_eval u' v' h' t] at hzt
      have heq_seg : (1 - (s : ℝ)) • ν u + (s : ℝ) • ν v =
          (1 - (t : ℝ)) • ν u' + (t : ℝ) • ν v' := hzs.trans hzt.symm
      let a := min u v
      let c := max u v
      let b := min u' v'
      let d := max u' v'
      have hac : a < c := by
        rcases lt_or_gt_of_ne h.ne with huv | hvu
        · simpa [a, c, min_eq_left huv.le, max_eq_right huv.le] using huv
        · simpa [a, c, min_eq_right hvu.le, max_eq_left hvu.le] using hvu
      have hbd : b < d := by
        rcases lt_or_gt_of_ne h'.ne with huv' | hvu'
        · simpa [b, d, min_eq_left huv'.le, max_eq_right huv'.le] using huv'
        · simpa [b, d, min_eq_right hvu'.le, max_eq_left hvu'.le] using hvu'
      have hadj_ac : H.Adj a c := by
        rcases le_total u v with huv | hvu
        · simpa [a, c, min_eq_left huv, max_eq_right huv] using h
        · simpa [a, c, min_eq_right hvu, max_eq_left hvu] using h.symm
      have hadj_bd : H.Adj b d := by
        rcases le_total u' v' with huv' | hvu'
        · simpa [b, d, min_eq_left huv', max_eq_right huv'] using h'
        · simpa [b, d, min_eq_right hvu', max_eq_left hvu'] using h'.symm
      have hne_pair : ¬ (a = b ∧ c = d) := by
        rintro ⟨hab, hcd⟩
        have hs1_eq : s(u, v) = s(a, c) := by
          rcases le_total u v with huv | hvu
          · simp [a, c, min_eq_left huv, max_eq_right huv]
          · simp [a, c, min_eq_right hvu, max_eq_left hvu, Sym2.eq_swap]
        have hs2_eq : s(u', v') = s(b, d) := by
          rcases le_total u' v' with huv' | hvu'
          · simp [b, d, min_eq_left huv', max_eq_right huv']
          · simp [b, d, min_eq_right hvu', max_eq_left hvu', Sym2.eq_swap]
        have hac_bd : s(a, c) = s(b, d) := by rw [hab, hcd]
        exact hne (hs1_eq.trans (hac_bd.trans hs2_eq.symm))
      obtain ⟨s', hs'0, hs'1, hLHS⟩ : ∃ s' : ℝ, 0 < s' ∧ s' < 1 ∧
          (1 - s') • ν a + s' • ν c = (1 - (s : ℝ)) • ν u + (s : ℝ) • ν v := by
        rcases le_total u v with huv | hvu
        · exact ⟨s, hs0, hs1, by simp [a, c, min_eq_left huv, max_eq_right huv]⟩
        · refine ⟨1 - s, by linarith, by linarith, ?_⟩
          simp only [a, c, min_eq_right hvu, max_eq_left hvu, sub_sub_cancel]
          exact add_comm _ _
      obtain ⟨t', ht'0, ht'1, hRHS⟩ : ∃ t' : ℝ, 0 < t' ∧ t' < 1 ∧
          (1 - t') • ν b + t' • ν d = (1 - (t : ℝ)) • ν u' + (t : ℝ) • ν v' := by
        rcases le_total u' v' with huv' | hvu'
        · exact ⟨t, ht0, ht1, by simp [b, d, min_eq_left huv', max_eq_right huv']⟩
        · refine ⟨1 - t, by linarith, by linarith, ?_⟩
          simp only [b, d, min_eq_right hvu', max_eq_left hvu', sub_sub_cancel]
          exact add_comm _ _
      have hac_cast : (a.val : ℝ) < (c.val : ℝ) := Nat.cast_lt.mpr hac
      have hbd_cast : (b.val : ℝ) < (d.val : ℝ) := Nat.cast_lt.mpr hbd
      rcases parabola_segments_intersect_iff hac_cast hbd_cast hs'0 hs'1 ht'0 ht'1
          (hLHS.trans (heq_seg.trans hRHS.symm)) with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact hH ⟨a, b, c, d, Nat.cast_lt.mp h1, Nat.cast_lt.mp h2, Nat.cast_lt.mp h3,
          hadj_ac, hadj_bd⟩
      · exact hH ⟨b, a, d, c, Nat.cast_lt.mp h1, Nat.cast_lt.mp h2, Nat.cast_lt.mp h3,
          hadj_bd, hadj_ac⟩
      · exact hne_pair ⟨Fin.ext (Nat.cast_injective h1), Fin.ext (Nat.cast_injective h2)⟩
  have htrace_para : ∀ z ∈ planarDrawingSet H ν γ, z.re ^ 2 ≤ z.im := by
    intro z hz
    rw [mem_planarDrawingSet_iff] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨u, v, hadj, t, rfl⟩
    · simp [ν, parabolaPoint]
    · rw [hγ_eval u v hadj t]
      have h := parabola_chord_im (u.val : ℝ) (v.val : ℝ) (t : ℝ)
      have hnonneg : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) * ((v.val : ℝ) - (u.val : ℝ)) ^ 2 :=
        mul_nonneg (mul_nonneg t.2.1 (by linarith [t.2.2])) (sq_nonneg _)
      change (((1 - (t : ℝ)) • parabolaPoint (u.val : ℝ) +
        (t : ℝ) • parabolaPoint (v.val : ℝ)).re) ^ 2 ≤
        ((1 - (t : ℝ)) • parabolaPoint (u.val : ℝ) +
          (t : ℝ) • parabolaPoint (v.val : ℝ)).im
      linarith
  have hbelow_outer : ∀ w : ℂ, w.im < w.re ^ 2 → w ∈ outerFace H ν γ := by
    intro w hw
    rw [mem_outerFace_iff, TauCeti.mem_filledHull_iff]
    intro hbdd
    let ray : ℝ → ℂ := fun r ↦ w - (r : ℂ) * Complex.I
    have hray_cont : Continuous ray := by dsimp [ray]; fun_prop
    have hray_sub : ray '' Ici (0 : ℝ) ⊆ (planarDrawingSet H ν γ)ᶜ := by
      rintro _ ⟨r, hr, rfl⟩ hzD
      have hle := htrace_para (ray r) hzD
      have hre : (ray r).re = w.re := by simp [ray]
      have him : (ray r).im = w.im - r := by simp [ray]
      rw [hre, him] at hle
      have hr0 : 0 ≤ r := hr
      linarith
    have hw_ray : w ∈ ray '' Ici (0 : ℝ) := ⟨0, le_rfl, by simp [ray]⟩
    have hsub_comp : ray '' Ici (0 : ℝ) ⊆ connectedComponentIn (planarDrawingSet H ν γ)ᶜ w :=
      (isPreconnected_Ici.image ray hray_cont.continuousOn).subset_connectedComponentIn
        hw_ray hray_sub
    obtain ⟨R, hR⟩ := (hbdd.subset hsub_comp).subset_closedBall 0
    let r₀ : ℝ := |w.im| + |R| + 1
    have hr₀ : 0 ≤ r₀ := by positivity
    have hmem := mem_closedBall_zero_iff.mp (hR ⟨r₀, hr₀, rfl⟩)
    have hge : |(ray r₀).im| ≤ ‖ray r₀‖ := Complex.abs_im_le_norm (ray r₀)
    have him_r₀ : (ray r₀).im = w.im - r₀ := by simp [ray]
    rw [him_r₀] at hge
    have hw_le : w.im ≤ |w.im| := le_abs_self w.im
    have hR_nonneg : 0 ≤ |R| := abs_nonneg R
    have hpos : 0 < |w.im| + |R| + 1 - w.im := by linarith
    have hneg : w.im - r₀ = -(|w.im| + |R| + 1 - w.im) := by dsimp [r₀]; ring
    rw [hneg, abs_neg, abs_of_pos hpos] at hge
    linarith [le_abs_self R, neg_abs_le w.im]
  refine ⟨ν, γ, hD, fun i ↦ ⟨?_, notMem_interior_outerFace_of_mem_planarDrawingSet
    (mem_planarDrawingSet_iff.mpr (Or.inl ⟨i, rfl⟩))⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let z : ℂ := ν i - ((ε / 2 : ℝ) : ℂ) * Complex.I
  have hz_re : z.re = (i.val : ℝ) := by simp [z, ν, parabolaPoint]
  have hz_im : z.im = (i.val : ℝ) ^ 2 - ε / 2 := by simp [z, ν, parabolaPoint]
  refine ⟨z, hbelow_outer z (by rw [hz_re, hz_im]; linarith), ?_⟩
  rw [dist_eq_norm]
  have hdiff : ν i - z = ((ε / 2 : ℝ) : ℂ) * Complex.I := by simp [z]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
    Complex.norm_I, mul_one]
  linarith

/-! #### Converse: every `IsOuterplanarDrawing` graph is outerplanar -/

private lemma mid_mem_trans_image_Ioo {x y z : ℂ} (α : _root_.Path x y) (β : _root_.Path y z) :
    y ∈ (α.trans β) '' Ioo (0 : unitInterval) 1 := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, ?_⟩
  rw [_root_.Path.trans_apply, dite_eq_left (by norm_num)]
  have h1 : (⟨2 * (1 / 2 : ℝ), by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
  rw [h1, α.target]

private lemma vertex_notMem_jordanInside_of_subset_planarDrawingSet {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) {C : Set ℂ} (hJC : TauCeti.IsJordanCurve C)
    (hCD : C ⊆ planarDrawingSet G ν γ) (v : V) :
    ν v ∉ TauCeti.filledHull C \ C := by
  rw [← TauCeti.jordanInside_def]
  intro hv_in
  obtain ⟨z, hz_in, hz_out⟩ := _root_.mem_closure_iff.mp (h.vertex_mem_closure_outerFace v)
    (TauCeti.jordanInside C) hJC.isOpen_jordanInside hv_in
  exact hz_out (TauCeti.filledHull_mono hCD (TauCeti.mem_jordanInside_iff.mp hz_in).1)

private lemma not_isOuterplanarDrawing_completeGraph_fin4 :
    ¬ ∃ (ν : Fin 4 → ℂ)
      (γ : ∀ ⦃u v : Fin 4⦄, (completeGraph (Fin 4)).Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing (completeGraph (Fin 4)) ν γ := by
  rintro ⟨ν, γ, hO⟩
  have hD := hO.isPlanarDrawing
  have hadj : ∀ {i j : Fin 4}, i ≠ j → (completeGraph (Fin 4)).Adj i j := fun h ↦ h
  have htheta_excl : ∀ (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hcb : c ≠ b) (hdb : d ≠ b) (hcd : c ≠ d),
      range (γ (hadj hab)) ∩ range ((γ (hadj hac)).trans (γ (hadj hcb))) = {ν a, ν b} ∧
      range (γ (hadj hab)) ∩ range ((γ (hadj had)).trans (γ (hadj hdb))) = {ν a, ν b} ∧
      γ (hadj hab) '' Ioo (0 : unitInterval) 1 ⊆
        TauCeti.filledHull
          (range ((γ (hadj hac)).trans (γ (hadj hcb))) ∪
            range ((γ (hadj had)).trans (γ (hadj hdb)))) \
          (range ((γ (hadj hac)).trans (γ (hadj hcb))) ∪
            range ((γ (hadj had)).trans (γ (hadj hdb)))) := by
    intro a b c d hab hac had hcb hdb hcd
    let P₁ : _root_.Path (ν a) (ν b) := γ (hadj hab)
    let P₂ : _root_.Path (ν a) (ν b) := (γ (hadj hac)).trans (γ (hadj hcb))
    let P₃ : _root_.Path (ν a) (ν b) := (γ (hadj had)).trans (γ (hadj hdb))
    have hinter1 : ∀ {x : Fin 4} (hax : a ≠ x) (hxb : x ≠ b),
        range P₁ ∩ range ((γ (hadj hax)).trans (γ (hadj hxb))) = {ν a, ν b} := by
      intro x hax hxb
      have hne1 : s(a, b) ≠ s(a, x) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun e ↦ hxb e.2.symm) (fun e ↦ hab e.2.symm)
      have hne2 : s(a, b) ≠ s(x, b) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun e ↦ hax e.1) (fun e ↦ hab e.1)
      refine Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_
      · rw [_root_.Path.trans_range] at hz2
        rcases hz2 with hz2 | hz2
        · obtain ⟨rfl | rfl, heq | heq⟩ :=
            hD.endpoints_of_mem_inter_range (hadj hab) (hadj hax) hne1 hz1 hz2
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact (hab (hD.injective_vertex heq.symm)).elim
          · exact (hxb (hD.injective_vertex heq.symm)).elim
        · obtain ⟨rfl | rfl, heq | heq⟩ :=
            hD.endpoints_of_mem_inter_range (hadj hab) (hadj hxb) hne2 hz1 hz2
          · exact (hax (hD.injective_vertex heq)).elim
          · exact Or.inl rfl
          · exact (hxb (hD.injective_vertex heq.symm)).elim
          · exact Or.inr rfl
      · rintro _ (rfl | rfl)
        · exact ⟨P₁.source_mem_range, ((γ (hadj hax)).trans (γ (hadj hxb))).source_mem_range⟩
        · exact ⟨P₁.target_mem_range, ((γ (hadj hax)).trans (γ (hadj hxb))).target_mem_range⟩
    have hinter₁₂ := hinter1 hac hcb
    have hinter₁₃ := hinter1 had hdb
    have hinter₂₃ := hD.range_trans_inter_eq_pair (hadj hac) (hadj hcb) (hadj had) (hadj hdb) hcd
    have hTheta : TauCeti.IsThetaTriad P₁ P₂ P₃ :=
      TauCeti.isThetaTriad_iff.mpr
        ⟨hD.injective_arc (hadj hab), hD.injective_trans_of_ne _ _ hab,
          hD.injective_trans_of_ne _ _ hab, hinter₁₂, hinter₂₃, hinter₁₃⟩
    have hP₁_sub : range P₁ ⊆ planarDrawingSet (completeGraph (Fin 4)) ν γ :=
      fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hadj hab, hz⟩)
    have hP₂_sub : range P₂ ⊆ planarDrawingSet (completeGraph (Fin 4)) ν γ := by
      dsimp [P₂]; rw [_root_.Path.trans_range]
      exact union_subset (fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, c, hadj hac, hz⟩))
        (fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨c, b, hadj hcb, hz⟩))
    have hP₃_sub : range P₃ ⊆ planarDrawingSet (completeGraph (Fin 4)) ν γ := by
      dsimp [P₃]; rw [_root_.Path.trans_range]
      exact union_subset (fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, d, hadj had, hz⟩))
        (fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨d, b, hadj hdb, hz⟩))
    refine ⟨hinter₁₂, hinter₁₃, ?_⟩
    rcases hTheta.crosscut_trichotomy with hc₂ | hc₃ | hc₁
    · exact (vertex_notMem_jordanInside_of_subset_planarDrawingSet hO
        hTheta.isJordanCurve_union_right (union_subset hP₁_sub hP₃_sub) c
        (hc₂ (mid_mem_trans_image_Ioo _ _))).elim
    · exact (vertex_notMem_jordanInside_of_subset_planarDrawingSet hO
        hTheta.isJordanCurve_union_left (union_subset hP₁_sub hP₂_sub) d
        (hc₃ (mid_mem_trans_image_Ioo _ _))).elim
    · exact hc₁
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h03' : (0 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  obtain ⟨_, _, hc01⟩ := htheta_excl 0 1 2 3 h01 h02 h03 h21 h31 h23
  obtain ⟨_, _, hc23⟩ := htheta_excl 2 3 0 1 h23 h20 h21 h03' h13 h01
  let P₂ : _root_.Path (ν 0) (ν 1) := (γ (hadj h02)).trans (γ (hadj h21))
  let P₃ : _root_.Path (ν 0) (ν 1) := (γ (hadj h03)).trans (γ (hadj h31))
  let C : Set ℂ := range P₂ ∪ range P₃
  have hC_alt : range ((γ (hadj h20)).trans (γ (hadj h03'))) ∪
      range ((γ (hadj h21)).trans (γ (hadj h13))) = C := by
    dsimp [C, P₂, P₃]
    rw [_root_.Path.trans_range, _root_.Path.trans_range, _root_.Path.trans_range,
      _root_.Path.trans_range, hD.range_symm (hadj h02), hD.range_symm (hadj h31)]
    ext z; simp only [mem_union]; tauto
  rw [hC_alt] at hc23
  have hinter₂₃ : range P₂ ∩ range P₃ = {ν 0, ν 1} :=
    hD.range_trans_inter_eq_pair (hadj h02) (hadj h21) (hadj h03) (hadj h31) h23
  have hJC : TauCeti.IsJordanCurve C :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
      (hD.injective_trans_of_ne _ _ h01) (hD.injective_trans_of_ne _ _ h01) hinter₂₃
  have hsep : TauCeti.CurveSeparates C (ν 0) (ν 1) (ν 2) (ν 3) := by
    refine TauCeti.curveSeparates_of_isClosed_cover
      (isCompact_range P₂.continuous).isClosed (isCompact_range P₃.continuous).isClosed rfl
      hinter₂₃.subset (Or.inl P₂.source_mem_range) (Or.inl P₂.target_mem_range)
      (hD.injective_vertex.ne h01) (image_subset_range _ _ (mid_mem_trans_image_Ioo _ _)) ?_
      (image_subset_range _ _ (mid_mem_trans_image_Ioo _ _)) ?_
    · rintro (heq | heq) <;> exact absurd (hD.injective_vertex heq) (by decide)
    · rintro (heq | heq) <;> exact absurd (hD.injective_vertex heq) (by decide)
  have hne := hJC.image_Ioo_inter_nonempty_of_curveSeparates_inside hsep hc01 hc23
  exact (hD.disjoint_image_Ioo (hadj h01) (hadj h23) (by decide)).notMem_of_mem_left
    hne.some_mem.1 hne.some_mem.2

private lemma not_isOuterplanarDrawing_completeBipartiteGraph_fin2_fin3 :
    ¬ ∃ (ν : Fin 2 ⊕ Fin 3 → ℂ)
      (γ : ∀ ⦃u v : Fin 2 ⊕ Fin 3⦄,
        (completeBipartiteGraph (Fin 2) (Fin 3)).Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing (completeBipartiteGraph (Fin 2) (Fin 3)) ν γ := by
  rintro ⟨ν, γ, hO⟩
  have hD := hO.isPlanarDrawing
  let a : Fin 2 → Fin 2 ⊕ Fin 3 := Sum.inl
  let b : Fin 3 → Fin 2 ⊕ Fin 3 := Sum.inr
  have hadj : ∀ (i : Fin 2) (j : Fin 3),
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (a i) (b j) := fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  let P : Fin 3 → _root_.Path (ν (a 0)) (ν (a 1)) :=
    fun j ↦ (γ (hadj 0 j)).trans (γ (hadj 1 j).symm)
  have ha01 : a 0 ≠ a 1 := by decide
  have hTheta : TauCeti.IsThetaTriad (P 0) (P 1) (P 2) :=
    TauCeti.isThetaTriad_iff.mpr
      ⟨hD.injective_trans_of_ne _ _ ha01, hD.injective_trans_of_ne _ _ ha01,
        hD.injective_trans_of_ne _ _ ha01,
        hD.range_trans_inter_eq_pair (hadj 0 0) (hadj 1 0).symm (hadj 0 1) (hadj 1 1).symm
          (by decide),
        hD.range_trans_inter_eq_pair (hadj 0 1) (hadj 1 1).symm (hadj 0 2) (hadj 1 2).symm
          (by decide),
        hD.range_trans_inter_eq_pair (hadj 0 0) (hadj 1 0).symm (hadj 0 2) (hadj 1 2).symm
          (by decide)⟩
  have hP_sub : ∀ j : Fin 3,
      range (P j) ⊆ planarDrawingSet (completeBipartiteGraph (Fin 2) (Fin 3)) ν γ := by
    intro j; dsimp [P]; rw [_root_.Path.trans_range]
    exact union_subset
      (fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨a 0, b j, hadj 0 j, hz⟩))
      (fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨b j, a 1, (hadj 1 j).symm, hz⟩))
  rcases hTheta.crosscut_trichotomy with hc₁ | hc₂ | hc₀
  · exact vertex_notMem_jordanInside_of_subset_planarDrawingSet hO
      hTheta.isJordanCurve_union_right (union_subset (hP_sub 0) (hP_sub 2)) (b 1)
      (hc₁ (mid_mem_trans_image_Ioo _ _))
  · exact vertex_notMem_jordanInside_of_subset_planarDrawingSet hO
      hTheta.isJordanCurve_union_left (union_subset (hP_sub 0) (hP_sub 1)) (b 2)
      (hc₂ (mid_mem_trans_image_Ioo _ _))
  · exact vertex_notMem_jordanInside_of_subset_planarDrawingSet hO
      hTheta.isJordanCurve_union_mid (union_subset (hP_sub 1) (hP_sub 2)) (b 0)
      (hc₀ (mid_mem_trans_image_Ioo _ _))

private lemma exists_isOuterplanarDrawing_of_topologicalMinorModel
    {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V} (hf : IsTopologicalMinorModel H G f)
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) :
    ∃ (νH : W → ℂ) (γH : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (νH u) (νH v)),
      IsOuterplanarDrawing H νH γH := by
  classical
  rw [isTopologicalMinorModel_iff] at hf
  rcases hf with ⟨hf_inj, P, _, hP_path, hP_avoid, hP_disj⟩
  have hD := hO.isPlanarDrawing
  let νH : W → ℂ := ν ∘ f
  let γ_raw : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (νH u) (νH v) :=
    fun _ _ h ↦ walkPath γ (P h)
  let δ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (νH u) (νH v) := fun u v h ↦
    if (Quot.out s(u, v)).1 = u then γ_raw h else (γ_raw h.symm).symm
  have hγ_inj : ∀ ⦃u v : W⦄ (h : H.Adj u v), Injective (γ_raw h) :=
    fun _ _ h ↦ hD.injective_walkPath (hP_path h) (hf_inj.ne h.ne)
  have hδ_or : ∀ ⦃u v : W⦄ (h : H.Adj u v), δ h = γ_raw h ∨ δ h = (γ_raw h.symm).symm :=
    fun u v h ↦ by dsimp [δ]; split_ifs <;> simp
  have hδ_ioo : ∀ ⦃u v : W⦄ (h : H.Adj u v),
      δ h '' Ioo (0 : unitInterval) 1 = γ_raw h '' Ioo (0 : unitInterval) 1 ∨
        δ h '' Ioo (0 : unitInterval) 1 = γ_raw h.symm '' Ioo (0 : unitInterval) 1 := by
    intro u v h
    rcases hδ_or h with h1 | h2
    · exact Or.inl (by rw [h1])
    · refine Or.inr ?_
      rw [h2, ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
        ((_root_.Path.injective_symm_iff _).mpr (hγ_inj h.symm)),
        ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hγ_inj h.symm),
        _root_.Path.symm_range, pair_comm]
  have havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W),
      νH w ∉ γ_raw h '' Ioo (0 : unitInterval) 1 := by
    intro u v h w
    rw [hD.mem_walkPath_image_Ioo_iff (hP_path h) (hf_inj.ne h.ne)]
    rintro (⟨x, hx, hxu, hxv, heq⟩ | ⟨a, b, hab, _, hioo⟩)
    · obtain rfl := hD.injective_vertex heq
      exact (hP_avoid h w hx).elim (fun e ↦ hxu (congrArg f e)) (fun e ↦ hxv (congrArg f e))
    · exact hD.vertex_notMem_image_Ioo hab (f w) hioo
  have hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (γ_raw h₁ '' Ioo (0 : unitInterval) 1)
          (γ_raw h₂ '' Ioo (0 : unitInterval) 1) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [hD.mem_walkPath_image_Ioo_iff (hP_path h₁) (hf_inj.ne h₁.ne)] at hz₁
    rw [hD.mem_walkPath_image_Ioo_iff (hP_path h₂) (hf_inj.ne h₂.ne)] at hz₂
    rcases hz₁ with ⟨x₁, hx₁, hx₁u, hx₁v, rfl⟩ | ⟨a₁, b₁, hab₁, he₁, hioo₁⟩
    · rcases hz₂ with ⟨x₂, hx₂, _, _, heq⟩ | ⟨a₂, b₂, hab₂, _, hioo₂⟩
      · obtain rfl := hD.injective_vertex heq
        exact (hP_disj h₁ h₂ hne x₁ hx₁ hx₂).1.elim hx₁u hx₁v
      · exact hD.vertex_notMem_image_Ioo hab₂ x₁ hioo₂
    · rcases hz₂ with ⟨x₂, _, _, _, rfl⟩ | ⟨a₂, b₂, hab₂, he₂, hioo₂⟩
      · exact hD.vertex_notMem_image_Ioo hab₁ x₂ hioo₁
      · by_cases heq_edge : s(a₁, b₁) = s(a₂, b₂)
        · have he₂' : s(a₁, b₁) ∈ (P h₂).edges := heq_edge ▸ he₂
          obtain ⟨ha_end1, ha_end2⟩ := hP_disj h₁ h₂ hne a₁
            ((P h₁).fst_mem_support_of_mem_edges he₁) ((P h₂).fst_mem_support_of_mem_edges he₂')
          obtain ⟨hb_end1, hb_end2⟩ := hP_disj h₁ h₂ hne b₁
            ((P h₁).snd_mem_support_of_mem_edges he₁) ((P h₂).snd_mem_support_of_mem_edges he₂')
          have hpair : ∀ {x y : V}, (a₁ = x ∨ a₁ = y) → (b₁ = x ∨ b₁ = y) →
              s(a₁, b₁) = s(x, y) := by
            intro x y ha hb
            rcases ha with rfl | rfl <;> rcases hb with h | h
            · exact (hab₁.ne h.symm).elim
            · rw [h]
            · rw [h, Sym2.eq_swap]
            · exact (hab₁.ne h.symm).elim
          rcases Sym2.eq_iff.mp ((hpair ha_end1 hb_end1).symm.trans (hpair ha_end2 hb_end2)) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (by rw [hf_inj h1, hf_inj h2])
          · exact hne (by rw [hf_inj h1, hf_inj h2, Sym2.eq_swap])
        · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hab₁ hab₂ heq_edge) hioo₁ hioo₂
  have hDH : H.IsPlanarDrawing νH δ := by
    rw [isPlanarDrawing_iff]
    refine ⟨hD.injective_vertex.comp hf_inj, ?_, ?_, ?_, ?_⟩
    · intro u v h
      rcases hδ_or h with h1 | h2
      · rw [h1]; exact hγ_inj h
      · rw [h2]; exact (_root_.Path.injective_symm_iff _).mpr (hγ_inj h.symm)
    · intro u v h
      have hmem : (Quot.out s(u, v)).1 = u ∨ (Quot.out s(u, v)).1 = v :=
        Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, v))
      have hcomm : s(v, u) = s(u, v) := Sym2.eq_swap
      dsimp [δ]; rw [hcomm]
      rcases hmem with h1 | h2
      · rw [ite_eq_left h1, ite_eq_right (h1.trans_ne h.ne), _root_.Path.symm_range]
      · rw [ite_eq_left h2, ite_eq_right (h2.trans_ne h.ne.symm), _root_.Path.symm_range]
    · intro u v h w
      rcases hδ_ioo h with h1 | h2
      · rw [h1]; exact havoid h w
      · rw [h2]; exact havoid h.symm w
    · intro u v u' v' h h' hne
      rcases hδ_ioo h with h1 | h1 <;> rcases hδ_ioo h' with h2 | h2 <;> rw [h1, h2]
      · exact hdisj h h' hne
      · exact hdisj h h'.symm (by rwa [Sym2.eq_swap (a := v')])
      · exact hdisj h.symm h' (by rwa [Sym2.eq_swap (a := v)])
      · exact hdisj h.symm h'.symm (by rwa [Sym2.eq_swap (a := v), Sym2.eq_swap (a := v')])
  have hwalk_sub : ∀ {a b : V} (q : G.Walk a b),
      range (walkPath γ q) ⊆ planarDrawingSet G ν γ := by
    intro a b q z hz
    rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD] at hz
    rcases hz with rfl | ⟨x, y, hxy, _, hzxy⟩
    · exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨a, rfl⟩)
    · exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨x, y, hxy, hzxy⟩)
  have htrace_sub : planarDrawingSet H νH δ ⊆ planarDrawingSet G ν γ := by
    intro z hz
    rw [mem_planarDrawingSet_iff] at hz
    rcases hz with ⟨w, rfl⟩ | ⟨u, v, h, hz⟩
    · exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨f w, rfl⟩)
    · rcases hδ_or h with h1 | h2
      · rw [h1] at hz; exact hwalk_sub (P h) hz
      · rw [h2, _root_.Path.symm_range] at hz; exact hwalk_sub (P h.symm) hz
  have hout_sub : outerFace G ν γ ⊆ outerFace H νH δ :=
    compl_subset_compl.mpr (TauCeti.filledHull_mono htrace_sub)
  refine ⟨νH, δ, hDH, fun w ↦ ⟨?_, notMem_interior_outerFace_of_mem_planarDrawingSet
    (mem_planarDrawingSet_iff.mpr (Or.inl ⟨w, rfl⟩))⟩⟩
  exact closure_mono hout_sub (hO.vertex_mem_closure_outerFace (f w))

/-- Every graph `G` admitting an outerplanar plane drawing in `ℂ` is combinatorially outerplanar
(`G.IsOuterplanar`). -/
theorem IsOuterplanarDrawing.isOuterplanar {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) : G.IsOuterplanar := by
  rw [isOuterplanar_iff_not_isTopologicalMinor]
  refine ⟨fun ⟨_, hf⟩ ↦ not_isOuterplanarDrawing_completeGraph_fin4
    (exists_isOuterplanarDrawing_of_topologicalMinorModel hf hO),
    fun ⟨_, hf⟩ ↦ not_isOuterplanarDrawing_completeBipartiteGraph_fin2_fin3
      (exists_isOuterplanarDrawing_of_topologicalMinorModel hf hO)⟩

/-- **Topological characterization of finite outerplanar graphs**: a finite simple graph `G` is
outerplanar (`G.IsOuterplanar`) if and only if it admits an outerplanar plane drawing
(`IsOuterplanarDrawing G ν γ`) in `ℂ`. -/
theorem isOuterplanar_iff_exists_isOuterplanarDrawing [Finite V] {G : SimpleGraph V} :
    G.IsOuterplanar ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsOuterplanarDrawing G ν γ := by
  refine ⟨fun hO ↦ ?_, fun ⟨_, _, hD⟩ ↦ hD.isOuterplanar⟩
  obtain ⟨e, hnc⟩ := IsOuterplanar.exists_hasNoncrossingEdges_equiv hO
  obtain ⟨ν₀, γ₀, hD₀⟩ := HasNoncrossingEdges.exists_isOuterplanarDrawing hnc
  let iso : G ≃g G.comap e.toEmbedding :=
    { toEquiv := e.symm
      map_rel_iff' := by
        intro a b
        change (G.comap e.toEmbedding).Adj (e.symm a) (e.symm b) ↔ G.Adj a b
        simp }
  exact ⟨_, _, hD₀.comap_copy iso.toCopy⟩

end OuterplanarEquivalence

end Papers.arxiv_2310_00557
