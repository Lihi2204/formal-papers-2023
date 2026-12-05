module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiutao Zhu, Yaojun Chen, "Extremal Problems
   for a Matching and Any Other Graph", arXiv:2307.11983 (v1), https://arxiv.org/abs/2307.11983,
   DOI: https://doi.org/10.1002/jgt.23210. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.MaQiuTheorem
public import Papers.arxiv_2307_11983.GeneralTheorem

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Applications of the General Matching–Graph Extremal Theorem

This module formalizes Section 2 of Xiutao Zhu and Yaojun Chen, *Extremal problems for a matching
and any other graph* (`arXiv:2307.11983v1`), deriving exact and asymptotic consequences of the
general matching–graph theorem under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_11983.corollary5_exact_and_unique`
- `Papers.arxiv_2307_11983.corollary6_bipartite_asymptotic`,
  `Papers.arxiv_2307_11983.corollary6_isBigO`
- `Papers.arxiv_2307_11983.theorem7_colorCritical`
- `Papers.arxiv_2307_11983.alon_frankl_colorCritical`

## Source correspondence

Corresponds to `arXiv:2307.11983v1` (`main.tex`, Sections 1 and 2):
- Corollary 1 (`main.tex:136–143`): `corollary5_exact_and_unique`.
- Corollary 2 (`main.tex:146–150`) and Theorem 2 (`\label{Gerbner}`, `main.tex:95–97`):
  `corollary6_bipartite_asymptotic`, `corollary6_isBigO`.
- Theorem 5 (`main.tex:154–175`, invoking Ma–Qiu Theorem 6 `main.tex:166–168`):
  `theorem7_colorCritical`.
- Theorem 1(2) (`\label{alon}`, `main.tex:89–91` and `main.tex:152`):
  `alon_frankl_colorCritical`.

## Formalization Notes

None in this module (in Corollary 2, the hypothesis $1 \le p(F)$ excludes the degenerate edgeless
case $p(F) = 0$ where $p(F) - 1$ would underflow in $\mathbb{N}$).
-/

@[expose] public section

namespace Papers.arxiv_2307_11983

open Filter Finset SimpleGraph
open scoped Asymptotics

/-! ### 1. Counting and Covering-Family Helpers -/

section Helpers

private lemma copyCount_top_fin_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin r)) = #(G.cliqueFinset r) := by
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin r)) =
      r.factorial * #(G.cliqueFinset r) := by
    simpa only [Fintype.card_fin] using G.labelledCopyCount_top (V := Fin r)
  have haut : Nat.card ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) =
      r.factorial := by
    let e : ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) ≃ Equiv.Perm (Fin r) :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin r))
  rw [hlab, haut] at horb
  exact Nat.mul_left_cancel (Nat.factorial_pos r) horb.symm

private lemma copyCount_top_fin_one (m : ℕ) (H : SimpleGraph (Fin m)) :
    H.copyCount (⊤ : SimpleGraph (Fin 1)) = m := by
  classical
  rw [copyCount_top_fin_eq_card_cliqueFinset]
  have huniv : H.cliqueFinset 1 = (Finset.univ : Finset (Fin m)).map
      ⟨fun u ↦ ({u} : Finset (Fin m)), fun _ _ h ↦ Finset.singleton_injective h⟩ := by
    ext K
    simp only [mem_cliqueFinset_iff, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro ⟨_, hcard⟩
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_singleton u⟩
      exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  rw [huniv, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma copyCount_top_fin_le_pow (s r : ℕ) (H : SimpleGraph (Fin s)) :
    H.copyCount (⊤ : SimpleGraph (Fin r)) ≤ s ^ r := by
  classical
  rw [copyCount_top_fin_eq_card_cliqueFinset]
  have hsub : H.cliqueFinset r ⊆ (Finset.univ : Finset (Fin s)).powersetCard r := fun K hK ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, (mem_cliqueFinset_iff.mp hK).2⟩
  exact ((Finset.card_le_card hsub).trans (by simp)).trans (Nat.choose_le_pow s r)

private lemma isFamilyFree_coveringFamily_bot {W : Type*} [Fintype W]
    {F : SimpleGraph W} {p : ℕ} (hp : (p : ℕ∞) < minIndepCovering F) :
    IsFamilyFree (coveringFamily F p) (⊥ : SimpleGraph (Fin p)) := by
  by_cases hex : ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p
  · rw [coveringFamily_of_exists F p hex]
    rintro _ ⟨S, ⟨hScov, hScard⟩, rfl⟩ ⟨f⟩
    let g : Copy (F.induce (S : Set W)) (⊥ : SimpleGraph (Fin p)) :=
      f.comp (toFinGraphIso (F.induce (S : Set W))).toCopy
    have hind : F.IsIndepSet (S : Set W) := by
      intro u hu v hv _ hadj
      exact g.toHom.map_adj (show (F.induce (S : Set W)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
    exact not_isCovering_of_lt_minIndepCovering hp ⟨S, ⟨hScov, hind⟩, hScard⟩
  · rw [coveringFamily_of_not_exists F p hex]
    rintro _ rfl ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle
    omega

private lemma familyGeneralizedExtremalNumber_top_fin_one_coveringFamily {W : Type*} [Fintype W]
    (F : SimpleGraph W) {p : ℕ} (hp : (p : ℕ∞) < minIndepCovering F) :
    familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 1)) (coveringFamily F p) = p := by
  apply le_antisymm
  · rw [familyGeneralizedExtremalNumber_le_iff]
    intro H _
    rw [copyCount_top_fin_one]
  · obtain ⟨H₀, hH₀_free, hH₀_cnt⟩ := exists_isFamilyFree_copyCount_eq
      (H := (⊤ : SimpleGraph (Fin 1)))
      ⟨(⊥ : SimpleGraph (Fin p)), isFamilyFree_coveringFamily_bot hp⟩
    rw [← hH₀_cnt, copyCount_top_fin_one]

private def joinEmptyGraph_iso_congr {s n : ℕ} {H₁ H₂ : SimpleGraph (Fin s)} (e : H₁ ≃g H₂) :
    joinEmptyGraph H₁ n ≃g joinEmptyGraph H₂ n where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin (n - s)))
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [joinEmptyGraph_adj_inl, e.map_rel_iff]

end Helpers

/-! ### 2. Classical Turán Bounds for $p(F) \ge s + 1$ and $p(F) \le s$ -/

section ClassicalTuranApplications

/-- When $p(F) \ge s + 1$ and $n$ is sufficiently large,
$\mathrm{ex}(n, \{M_{s+1}, F\}) = s(n - s) + \mathrm{ex}(s, \mathcal{F}[s])$, and every extremal
graph is isomorphic to $G(n, s, H)$ for an $\mathcal{F}[s]$-free extremal graph $H$ on $s$
vertices. -/
theorem corollary5_exact_and_unique {W : Type*} [Fintype W] (F : SimpleGraph W) {s : ℕ}
    (hsp : ((s + 1 : ℕ) : ℕ∞) ≤ minIndepCovering F) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} =
        s * (n - s) + familyExtremalNumber s (coveringFamily F s) ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsFamilyFree {matchingGraph (s + 1), toFinGraph F} G →
        #G.edgeFinset = familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} →
        ∃ (H : SimpleGraph (Fin s)) (_ : DecidableRel H.Adj),
          IsFamilyFree (coveringFamily F s) H ∧
          #H.edgeFinset = familyExtremalNumber s (coveringFamily F s) ∧
          Nonempty (G ≃g joinEmptyGraph H n) := by
  classical
  obtain ⟨N₀, hN₀⟩ := theorem3_exact_r_eq_two F hsp
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hex_eq, huniq⟩ := hN₀ n hn
  refine ⟨hex_eq, fun G _ hG hedge_eq ↦ ?_⟩
  have hcopy_eq : G.copyCount (⊤ : SimpleGraph (Fin 2)) =
      familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} := by
    rw [copyCount_top_fin_two G, hedge_eq]
  obtain ⟨H, hH_free, ⟨e⟩⟩ := huniq G hG hcopy_eq
  refine ⟨H, inferInstance, hH_free, ?_, ⟨e⟩⟩
  have hle : #H.edgeFinset ≤ familyExtremalNumber s (coveringFamily F s) :=
    card_edgeFinset_le_familyExtremalNumber (Fintype.card_fin s) hH_free
  have hedge_join : #G.edgeFinset = #H.edgeFinset + s * (n - s) := by
    rw [e.card_edgeFinset_eq, card_edgeFinset_joinEmptyGraph]
  have hsum : #H.edgeFinset + s * (n - s) =
      s * (n - s) + familyExtremalNumber s (coveringFamily F s) := by
    rw [← hedge_join, hedge_eq, hex_eq]
  omega

/-- Explicit upper and lower bounds showing
$\mathrm{ex}(n, \{M_{s+1}, F\}) = (p(F) - 1) n + O(1)$ whenever $1 \le p(F) \le s$. -/
theorem corollary6_bipartite_asymptotic {W : Type*} [Fintype W] (F : SimpleGraph W) {s : ℕ}
    (hpos : (1 : ℕ∞) ≤ minIndepCovering F) (hle : minIndepCovering F ≤ (s : ℕ∞)) :
    ∃ C : ℕ,
      (∀ n : ℕ, (minIndepCovering F).toNat - 1 + Fintype.card W ≤ n →
        ((minIndepCovering F).toNat - 1) * (n - ((minIndepCovering F).toNat - 1)) ≤
          familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F}) ∧
      (∀ n : ℕ,
        familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} ≤
          ((minIndepCovering F).toNat - 1) * n + C) := by
  let pF := (minIndepCovering F).toNat
  have hlt_top : minIndepCovering F < ⊤ := hle.trans_lt (ENat.natCast_lt_top s)
  have hpF_cast : (pF : ℕ∞) = minIndepCovering F := ENat.natCast_toNat hlt_top.ne
  have hpF_ge1 : 1 ≤ pF := Nat.cast_le.mp (hpF_cast ▸ hpos)
  have hpF_le_s : pF ≤ s := Nat.cast_le.mp (hpF_cast ▸ hle)
  let t := pF - 1
  have hts : t < s + 1 := by omega
  have htp : (t : ℕ∞) < minIndepCovering F := by
    rw [← hpF_cast]; exact ENat.natCast_lt_natCast.mpr (by omega)
  have htmax : ∀ p : ℕ, p < s + 1 → (p : ℕ∞) < minIndepCovering F →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (2 - 1))) (coveringFamily F p) ≤
        familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (2 - 1))) (coveringFamily F t) := by
    intro p _ hp
    change familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 1)) (coveringFamily F p) ≤
      familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin 1)) (coveringFamily F t)
    rw [familyGeneralizedExtremalNumber_top_fin_one_coveringFamily F hp,
      familyGeneralizedExtremalNumber_top_fin_one_coveringFamily F htp]
    have hp_lt : p < pF := ENat.natCast_lt_natCast.mp (hpF_cast ▸ hp)
    omega
  obtain ⟨C, hlow, hhigh⟩ := theorem3_asymptotic_bounds F (r := 2) le_rfl hts htp htmax
  have hext :
      familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (2 - 1))) (coveringFamily F t) =
        t :=
    familyGeneralizedExtremalNumber_top_fin_one_coveringFamily F htp
  refine ⟨C, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · rw [familyExtremalNumber_def]
    have h1 := hlow n hn
    rw [hext] at h1
    exact h1
  · rw [familyExtremalNumber_def]
    have h2 := hhigh n
    rw [hext] at h2
    exact h2

/-- Big-$O$ asymptotic formula
$\mathrm{ex}(n, \{M_{s+1}, F\}) - (p(F) - 1) n = O(1)$ as $n \to \infty$ when $1 \le p(F) \le s$. -/
theorem corollary6_isBigO {W : Type*} [Fintype W] (F : SimpleGraph W) {s : ℕ}
    (hpos : (1 : ℕ∞) ≤ minIndepCovering F) (hle : minIndepCovering F ≤ (s : ℕ∞)) :
    (fun n : ℕ ↦
      (familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} : ℝ) -
      (((minIndepCovering F).toNat - 1 : ℕ) : ℝ) * (n : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  let pF := (minIndepCovering F).toNat
  have hlt_top : minIndepCovering F < ⊤ := hle.trans_lt (ENat.natCast_lt_top s)
  have hpF_cast : (pF : ℕ∞) = minIndepCovering F := ENat.natCast_toNat hlt_top.ne
  have hpF_ge1 : 1 ≤ pF := Nat.cast_le.mp (hpF_cast ▸ hpos)
  have hpF_le_s : pF ≤ s := Nat.cast_le.mp (hpF_cast ▸ hle)
  let t := pF - 1
  have hts : t < s + 1 := by omega
  have htp : (t : ℕ∞) < minIndepCovering F := by
    rw [← hpF_cast]; exact ENat.natCast_lt_natCast.mpr (by omega)
  have htmax : ∀ p : ℕ, p < s + 1 → (p : ℕ∞) < minIndepCovering F →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (2 - 1))) (coveringFamily F p) ≤
        familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (2 - 1))) (coveringFamily F t) := by
    intro p _ hp
    change familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 1)) (coveringFamily F p) ≤
      familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin 1)) (coveringFamily F t)
    rw [familyGeneralizedExtremalNumber_top_fin_one_coveringFamily F hp,
      familyGeneralizedExtremalNumber_top_fin_one_coveringFamily F htp]
    have hp_lt : p < pF := ENat.natCast_lt_natCast.mp (hpF_cast ▸ hp)
    omega
  have hbig := theorem3_isBigO F (r := 2) le_rfl hts htp htmax
  have hext :
      familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (2 - 1))) (coveringFamily F t) =
        t :=
    familyGeneralizedExtremalNumber_top_fin_one_coveringFamily F htp
  simpa only [familyExtremalNumber_def, hext, t, pF] using hbig

end ClassicalTuranApplications

/-! ### 3. Generalized Turán Number for Color-Critical Graphs -/

section ColorCriticalApplication

private lemma isEdgeCritical_top_fin {k : ℕ} (hk : 3 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).IsEdgeCritical := by
  have hχ : (⊤ : SimpleGraph (Fin k)).chromaticNumber = ((k - 1 + 1 : ℕ) : ℕ∞) := by
    rw [show k - 1 + 1 = k by omega, chromaticNumber_top, Fintype.card_fin]
  rw [isEdgeCritical_iff_exists_adj_colorable hχ]
  let u₀ : Fin k := ⟨0, by omega⟩
  let u₁ : Fin k := ⟨1, by omega⟩
  refine ⟨u₀, u₁, by simp [u₀, u₁, Fin.ext_iff], ⟨Coloring.mk
    (fun i : Fin k ↦ if i.val ≤ 1 then ⟨0, by omega⟩ else ⟨i.val - 1, by omega⟩) ?_⟩⟩
  intro a b hab
  simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
  rcases hab with ⟨hne, hnot⟩
  have hne' : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
  by_cases ha : a.val ≤ 1 <;> by_cases hb : b.val ≤ 1
  · exfalso
    apply hnot
    by_cases ha0 : a.val = 0
    · left; exact ⟨Fin.ext ha0, Fin.ext (by dsimp [u₁]; omega)⟩
    · right; exact ⟨Fin.ext (by dsimp [u₁]; omega), Fin.ext (by dsimp [u₀]; omega)⟩
  · simp only [ha, hb, ↓reduceIte, ne_eq, Fin.mk.injEq]; omega
  · simp only [ha, hb, ↓reduceIte, ne_eq, Fin.mk.injEq]; omega
  · simp only [ha, hb, ↓reduceIte, ne_eq, Fin.mk.injEq]; omega

private lemma exists_covering_edgeCritical_induce {W : Type*} [Finite W] (F : SimpleGraph W)
    (hcrit : F.IsEdgeCritical) {k : ℕ} (hk : 3 ≤ k)
    (hχ : F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ S : Finset W, IsCovering F S ∧
      (F.induce (S : Set W)).IsEdgeCritical ∧
      (F.induce (S : Set W)).chromaticNumber = (k : ℕ∞) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨u, v, huv, ⟨col⟩⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ).mp hcrit
  let c₀Val : ℕ :=
    if (col u).val ≠ 0 ∧ (col v).val ≠ 0 then 0
    else if (col u).val ≠ 1 ∧ (col v).val ≠ 1 then 1
    else 2
  have hc₀_lt : c₀Val < k := by dsimp only [c₀Val]; split_ifs <;> omega
  let c₀ : Fin k := ⟨c₀Val, hc₀_lt⟩
  have hcu : col u ≠ c₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [c₀, c₀Val] at hv
    split_ifs at hv <;> omega
  have hcv : col v ≠ c₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [c₀, c₀Val] at hv
    split_ifs at hv <;> omega
  let S : Finset W := Finset.univ.filter fun w ↦ col w ≠ c₀
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩
  have hScov : IsCovering F S := by
    intro x y hxy
    by_contra hnot
    rw [not_or] at hnot
    have hx_c₀ : col x = c₀ := by
      have hx_not : x ∉ S := hnot.1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx_not
      exact hx_not
    have hy_c₀ : col y = c₀ := by
      have hy_not : y ∉ S := hnot.2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy_not
      exact hy_not
    have hadj_del : (F.deleteEdges {s(u, v)}).Adj x y := by
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨hxy, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hcu hx_c₀
      · exact hcv hx_c₀
    exact col.valid hadj_del (hx_c₀.trans hy_c₀.symm)
  let F' : SimpleGraph (S : Set W) := F.induce (S : Set W)
  let u' : (S : Set W) := ⟨u, huS⟩
  let v' : (S : Set W) := ⟨v, hvS⟩
  have huv' : F'.Adj u' v' := huv
  have hF'_del_col : (F'.deleteEdges {s(u', v')}).Colorable (k - 1) := by
    have hcard_compl : Fintype.card {c : Fin k // c ≠ c₀} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    let eCol : {c : Fin k // c ≠ c₀} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard_compl
    refine ⟨Coloring.mk
      (fun x : (S : Set W) ↦ eCol ⟨col x.1, (Finset.mem_filter.mp x.2).2⟩)
      fun {x y} hxy ↦ ?_⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
    have hadj_del : (F.deleteEdges {s(u, v)}).Adj x.1 y.1 := by
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨hxy.1, ?_⟩
      rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact hxy.2 (Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩)
      · exact hxy.2 (Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩)
    intro heq
    have hsub := congrArg Subtype.val (eCol.injective heq)
    exact col.valid hadj_del hsub
  have hF'_col_k : F'.Colorable k := by
    obtain ⟨c'⟩ := hF'_del_col
    refine ⟨Coloring.mk
      (fun x : (S : Set W) ↦
        if x = u' then ⟨k - 1, by omega⟩ else ⟨(c' x).val, by have := (c' x).isLt; omega⟩)
      fun {x y} hxy ↦ ?_⟩
    by_cases hxu : x = u' <;> by_cases hyu : y = u'
    · subst hxu; subst hyu; exact (F'.loopless.irrefl _ hxy).elim
    · simp only [hxu, hyu, ↓reduceIte, ne_eq, Fin.mk.injEq]; have := (c' y).isLt; omega
    · simp only [hxu, hyu, ↓reduceIte, ne_eq, Fin.mk.injEq]; have := (c' x).isLt; omega
    · simp only [hxu, hyu, ↓reduceIte, ne_eq, Fin.mk.injEq]
      have hadj_del : (F'.deleteEdges {s(u', v')}).Adj x y := by
        rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hxy, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hxu h1
        · exact hyu h2
      intro hval
      exact c'.valid hadj_del (Fin.ext hval)
  have hF'_χ : F'.chromaticNumber = (k : ℕ∞) := by
    apply le_antisymm hF'_col_k.chromaticNumber_le
    have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ F'.chromaticNumber + 1 :=
      hχ ▸ chromaticNumber_le_chromaticNumber_induce_add_one hScov
    have hne : F'.chromaticNumber ≠ ⊤ :=
      (hF'_col_k.chromaticNumber_le.trans_lt (ENat.natCast_lt_top k)).ne
    have hcast : ((F'.chromaticNumber.toNat : ℕ) : ℕ∞) = F'.chromaticNumber :=
      ENat.natCast_toNat hne
    rw [← hcast, ← Nat.cast_add_one, Nat.cast_le] at h1
    rw [← hcast, Nat.cast_le]
    omega
  have hF'_crit : F'.IsEdgeCritical := by
    have hχ' : F'.chromaticNumber = ((k - 1 + 1 : ℕ) : ℕ∞) := by
      rw [show k - 1 + 1 = k by omega, hF'_χ]
    exact (isEdgeCritical_iff_exists_adj_colorable hχ').mpr ⟨u', v', huv', hF'_del_col⟩
  exact ⟨S, hScov, hF'_crit, hF'_χ⟩

private lemma isFamilyFree_coveringFamily_turanGraph {W : Type*} [Fintype W]
    (F : SimpleGraph W) {k : ℕ} (hk : 3 ≤ k)
    (hχ : F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) (p : ℕ) :
    IsFamilyFree (coveringFamily F p) (turanGraph p (k - 1)) := by
  have : NeZero (k - 1) := ⟨by omega⟩
  by_cases hex : ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p
  · rw [coveringFamily_of_exists F p hex]
    rintro _ ⟨S, ⟨hScov, _⟩, rfl⟩ ⟨f⟩
    obtain ⟨cT⟩ := Colorable.turanGraph p (k - 1)
    let φ := f.comp (toFinGraphIso (F.induce (S : Set W))).toCopy
    let col : (F.induce (S : Set W)).Coloring (Fin (k - 1)) :=
      Coloring.mk (fun x ↦ cT (φ x)) fun {a b} hab ↦ cT.valid (φ.toHom.map_adj hab)
    have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ (F.induce (S : Set W)).chromaticNumber + 1 :=
      hχ ▸ chromaticNumber_le_chromaticNumber_induce_add_one hScov
    have hcol : (F.induce (S : Set W)).Colorable (k - 1) := ⟨col⟩
    have h2 : (F.induce (S : Set W)).chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) :=
      hcol.chromaticNumber_le
    have h3 : ((k + 1 : ℕ) : ℕ∞) ≤ ((k - 1 + 1 : ℕ) : ℕ∞) :=
      h1.trans (by rw [Nat.cast_add_one]; exact add_le_add_left h2 1)
    have h4 := Nat.cast_le.mp h3
    omega
  · rw [coveringFamily_of_not_exists F p hex]
    rintro _ rfl ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle
    omega

private lemma turanGraph_cliqueFinset_mono {p₁ p₂ ℓ m : ℕ} (hp : p₁ ≤ p₂) :
    ((turanGraph p₁ ℓ).cliqueFinset m).card ≤ ((turanGraph p₂ ℓ).cliqueFinset m).card := by
  classical
  let emb : Fin p₁ ↪ Fin p₂ := Fin.castLEEmb hp
  refine Finset.card_le_card_of_injOn (fun K ↦ K.map emb) (fun K hK ↦ ?_)
    (fun _ _ _ _ heq ↦ Finset.map_inj.mp heq)
  obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hK
  rw [Finset.mem_coe, mem_cliqueFinset_iff]
  refine ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_map, hcard]⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
  exact hclq ha' hb' fun h ↦ hab (congrArg emb h)

private lemma turanGraph_cliqueFinset_strictMono_succ {p ℓ m : ℕ}
    (hm1 : 1 ≤ m) (hmℓ : m ≤ ℓ) (hp : ℓ ≤ p) :
    ((turanGraph p ℓ).cliqueFinset m).card < ((turanGraph (p + 1) ℓ).cliqueFinset m).card := by
  classical
  let emb : Fin p ↪ Fin (p + 1) := Fin.castSuccEmb
  let f : Finset (Fin p) → Finset (Fin (p + 1)) := fun K ↦ K.map emb
  have hsub : ((turanGraph p ℓ).cliqueFinset m).image f ⊆
      (turanGraph (p + 1) ℓ).cliqueFinset m := by
    intro K' hK'
    rcases Finset.mem_image.mp hK' with ⟨K, hK, rfl⟩
    obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hK
    rw [mem_cliqueFinset_iff]
    refine ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_map, hcard]⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
    exact hclq ha' hb' fun h ↦ hab (congrArg emb h)
  let c0 : Fin ℓ := ⟨p % ℓ, Nat.mod_lt p (by omega)⟩
  have hcard_erase : (Finset.univ.erase c0).card = ℓ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
  obtain ⟨I, hIsub, hIcard⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ.erase c0) (by omega : m - 1 ≤ _)
  let embI : Fin ℓ ↪ Fin (p + 1) := Fin.castLEEmb (by omega)
  let x : Fin (p + 1) := Fin.last p
  let K₀ : Finset (Fin (p + 1)) := insert x (I.map embI)
  have hx_not : x ∉ I.map embI := by
    simp only [Finset.mem_map, embI, Fin.castLEEmb_apply, x, Fin.ext_iff, Fin.val_castLE,
      Fin.val_last]
    rintro ⟨c, _, hc⟩
    have := c.isLt
    omega
  have hK₀_mem : K₀ ∈ (turanGraph (p + 1) ℓ).cliqueFinset m := by
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · rcases Finset.mem_map.mp hb with ⟨c, hc, rfl⟩
        have hc_ne : c.val ≠ p % ℓ := fun h ↦
          (Finset.mem_erase.mp (hIsub hc)).1 (Fin.ext h)
        simp only [turanGraph_adj, x, Fin.val_last, embI, Fin.castLEEmb_apply, Fin.val_castLE,
          Nat.mod_eq_of_lt c.isLt]
        exact Ne.symm hc_ne
      · rcases Finset.mem_map.mp ha with ⟨c, hc, rfl⟩
        have hc_ne : c.val ≠ p % ℓ := fun h ↦
          (Finset.mem_erase.mp (hIsub hc)).1 (Fin.ext h)
        simp only [turanGraph_adj, x, Fin.val_last, embI, Fin.castLEEmb_apply, Fin.val_castLE,
          Nat.mod_eq_of_lt c.isLt]
        exact hc_ne
      · rcases Finset.mem_map.mp ha with ⟨c₁, _, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨c₂, _, rfl⟩
        simp only [turanGraph_adj, embI, Fin.castLEEmb_apply, Fin.val_castLE,
          Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₂.isLt]
        exact fun h ↦ hab (congrArg embI (Fin.ext h))
    · change #(insert x (I.map embI)) = m
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_map, hIcard]
      omega
  have hK₀_not_img : K₀ ∉ ((turanGraph p ℓ).cliqueFinset m).image f := by
    rw [Finset.mem_image]
    rintro ⟨K, _, hKeq⟩
    have hxK₀ : x ∈ K₀ := Finset.mem_insert_self x _
    rw [← hKeq, Finset.mem_map] at hxK₀
    rcases hxK₀ with ⟨y, _, hy⟩
    have hval := congrArg Fin.val hy
    simp only [emb, Fin.castSuccEmb_apply, Fin.val_castSucc, x, Fin.val_last] at hval
    have := y.isLt
    omega
  have hssub : ((turanGraph p ℓ).cliqueFinset m).image f ⊂
      (turanGraph (p + 1) ℓ).cliqueFinset m :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hK₀_not_img (heq ▸ hK₀_mem)⟩
  rw [← Finset.card_image_of_injective _ (Finset.map_injective emb)]
  exact Finset.card_lt_card hssub

private lemma div_le_card_cliqueFinset_turanGraph {p ℓ m : ℕ}
    (hm1 : 1 ≤ m) (hmℓ : m ≤ ℓ) :
    p / ℓ ≤ ((turanGraph p ℓ).cliqueFinset m).card := by
  classical
  let g : Fin (p / ℓ) → Finset (Fin p) := fun q ↦
    (Finset.univ : Finset (Fin m)).image fun i ↦
      ⟨q.val * ℓ + i.val, by
        have hq1 : (q.val + 1) * ℓ ≤ p :=
          (Nat.mul_le_mul_right ℓ q.isLt).trans (Nat.div_mul_le_self p ℓ)
        have hi : i.val < ℓ := lt_of_lt_of_le i.isLt hmℓ
        nlinarith⟩
  have hginj : Function.Injective g := by
    intro q₁ q₂ heq
    let i₀ : Fin m := ⟨0, by omega⟩
    let v₀ : Fin p := ⟨q₁.val * ℓ + i₀.val, by
      have hq1 : (q₁.val + 1) * ℓ ≤ p :=
        (Nat.mul_le_mul_right ℓ q₁.isLt).trans (Nat.div_mul_le_self p ℓ)
      have hi : i₀.val < ℓ := lt_of_lt_of_le i₀.isLt hmℓ
      nlinarith⟩
    have hv₀ : v₀ ∈ g q₂ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
    rcases Finset.mem_image.mp hv₀ with ⟨i₂, _, hi₂⟩
    have hval := congrArg Fin.val hi₂
    dsimp only [v₀, i₀] at hval
    have hi₂_lt : i₂.val < ℓ := lt_of_lt_of_le i₂.isLt hmℓ
    have hdiv := congrArg (· / ℓ) hval
    rw [mul_comm q₂.val ℓ, Nat.mul_add_div (by omega : 0 < ℓ),
      Nat.div_eq_of_lt hi₂_lt, add_zero, add_zero, Nat.mul_div_cancel _ (by omega : 0 < ℓ)] at hdiv
    exact Fin.ext hdiv.symm
  rw [← Fintype.card_fin (p / ℓ), ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn g (fun q _ ↦ ?_) (fun q₁ _ q₂ _ h ↦ hginj h)
  rw [Finset.mem_coe, mem_cliqueFinset_iff]
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨i₂, _, rfl⟩
    have hi₁_lt : i₁.val < ℓ := lt_of_lt_of_le i₁.isLt hmℓ
    have hi₂_lt : i₂.val < ℓ := lt_of_lt_of_le i₂.isLt hmℓ
    simp only [turanGraph_adj]
    rw [mul_comm q.val ℓ, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi₁_lt,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi₂_lt]
    intro hmod
    exact hab (Fin.ext (by dsimp only; omega))
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i₁ i₂ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    exact Fin.ext (by omega)

private lemma turanGraph_exists_isNClique_mem {s ℓ m : ℕ} (hm1 : 1 ≤ m) (hmℓ : m ≤ ℓ)
    (hℓs : ℓ ≤ s) (u : Fin s) :
    ∃ C : Finset (Fin s), (turanGraph s ℓ).IsNClique m C ∧ u ∈ C := by
  classical
  let cu : Fin ℓ := ⟨u.val % ℓ, Nat.mod_lt u.val (by omega)⟩
  have hcard_erase : (Finset.univ.erase cu).card = ℓ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ cu), Finset.card_univ, Fintype.card_fin]
  obtain ⟨I, hIsub, hIcard⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ.erase cu) (by omega : m - 1 ≤ _)
  let embI : Fin ℓ ↪ Fin s := Fin.castLEEmb hℓs
  let C : Finset (Fin s) := insert u (I.map embI)
  have hu_not : u ∉ I.map embI := by
    rw [Finset.mem_map]
    rintro ⟨c, hc, hcu⟩
    have hc_ne : c ≠ cu := (Finset.mem_erase.mp (hIsub hc)).1
    apply hc_ne
    ext
    have hv := congrArg Fin.val hcu
    simp only [embI, Fin.castLEEmb_apply, Fin.val_castLE] at hv
    dsimp only [cu]
    rw [← hv, Nat.mod_eq_of_lt c.isLt]
  refine ⟨C, ⟨?_, ?_⟩, Finset.mem_insert_self u _⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with ha_eq | ha <;> rcases hb with hb_eq | hb
    · exact (hab (ha_eq.trans hb_eq.symm)).elim
    · rcases Finset.mem_map.mp hb with ⟨c, hc, rfl⟩
      have hc_ne : c.val ≠ u.val % ℓ := fun h ↦
        (Finset.mem_erase.mp (hIsub hc)).1 (Fin.ext h)
      rw [ha_eq]
      simp only [turanGraph_adj, embI, Fin.castLEEmb_apply, Fin.val_castLE,
        Nat.mod_eq_of_lt c.isLt]
      exact Ne.symm hc_ne
    · rcases Finset.mem_map.mp ha with ⟨c, hc, rfl⟩
      have hc_ne : c.val ≠ u.val % ℓ := fun h ↦
        (Finset.mem_erase.mp (hIsub hc)).1 (Fin.ext h)
      rw [hb_eq]
      simp only [turanGraph_adj, embI, Fin.castLEEmb_apply, Fin.val_castLE,
        Nat.mod_eq_of_lt c.isLt]
      exact hc_ne
    · rcases Finset.mem_map.mp ha with ⟨c₁, _, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨c₂, _, rfl⟩
      simp only [turanGraph_adj, embI, Fin.castLEEmb_apply, Fin.val_castLE,
        Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₂.isLt]
      exact fun h ↦ hab (congrArg embI (Fin.ext h))
  · change #(insert u (I.map embI)) = m
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_map, hIcard]
    omega

/-- For every finite edge-critical graph $F$ with $\chi(F) = k + 1 \ge \max\{r + 1, 4\}$
($r \ge 2$), there exists $c$ such that for every $s \ge c$ and all sufficiently large $n$,
$$\mathrm{ex}(n, K_r, \{M_{s+1}, F\}) =
  \mathrm{ex}(s, K_{r-1}, K_k)(n - s) + \mathrm{ex}(s, K_r, K_k),$$
and $G(n, s, T_{k-1}(s))$ is the unique extremal graph up to isomorphism. -/
theorem theorem7_colorCritical {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hcrit : F.IsEdgeCritical) {k r : ℕ} (hr : 2 ≤ r) (hk : max (r + 1) 4 ≤ k + 1)
    (hχ : F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ c : ℕ, ∀ s : ℕ, c ≤ s → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph (s + 1), toFinGraph F} =
      generalizedExtremalNumber s (⊤ : SimpleGraph (Fin (r - 1))) (⊤ : SimpleGraph (Fin k)) *
          (n - s) +
        generalizedExtremalNumber s (⊤ : SimpleGraph (Fin r)) (⊤ : SimpleGraph (Fin k)) ∧
      ∀ G : SimpleGraph (Fin n),
        IsFamilyFree {matchingGraph (s + 1), toFinGraph F} G →
        G.copyCount (⊤ : SimpleGraph (Fin r)) =
          familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
            {matchingGraph (s + 1), toFinGraph F} →
        Nonempty (G ≃g joinEmptyGraph (turanGraph s (k - 1)) n) := by
  classical
  have hrk : r ≤ k := by have := (le_max_left (r + 1) 4).trans hk; omega
  have hk3 : 3 ≤ k := by have := (le_max_right (r + 1) 4).trans hk; omega
  let ℓ : ℕ := k - 1
  have hℓ2 : 2 ≤ ℓ := by omega
  have hr1_ge1 : 1 ≤ r - 1 := by omega
  have hr1_le_ℓ : r - 1 ≤ ℓ := by omega
  have hnot_bip : ¬ F.IsBipartite := by
    intro hbip
    have hle2 : F.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) := hbip.chromaticNumber_le
    rw [hχ] at hle2
    have := Nat.cast_le.mp hle2
    omega
  have hpF_top : minIndepCovering F = ⊤ :=
    (minIndepCovering_eq_top_iff_not_isBipartite F).mpr hnot_bip
  obtain ⟨S, hScov, hF'_crit, hF'_χ⟩ := exists_covering_edgeCritical_induce F hcrit hk3 hχ
  let F' : SimpleGraph (S : Set W) := F.induce (S : Set W)
  have hKk_crit : (⊤ : SimpleGraph (Fin k)).IsEdgeCritical := isEdgeCritical_top_fin hk3
  have hKk_χ : (⊤ : SimpleGraph (Fin k)).chromaticNumber = (k : ℕ∞) := by
    rw [chromaticNumber_top, Fintype.card_fin]
  have h_r_Kk : ∃ N_r : ℕ, ∀ s : ℕ, N_r ≤ s →
      generalizedExtremalNumber s (⊤ : SimpleGraph (Fin r)) (⊤ : SimpleGraph (Fin k)) =
        (turanGraph s ℓ).copyCount (⊤ : SimpleGraph (Fin r)) := by
    by_cases hr_lt : r < k
    · obtain ⟨N_r, hN_r⟩ := exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
        (⊤ : SimpleGraph (Fin k)) hKk_crit (k := k) (m := r) hr hr_lt hKk_χ
      exact ⟨N_r, fun s hs ↦ (hN_r s hs).1⟩
    · have hr_eq : r = k := by omega
      subst hr_eq
      refine ⟨0, fun s _ ↦ ?_⟩
      have hfree_Kk : (⊤ : SimpleGraph (Fin r)).Free (turanGraph s ℓ) :=
        free_turanGraph_of_chromaticNumber_eq (by omega)
          (by rw [show ℓ + 1 = r by dsimp only [ℓ]; omega]; exact hKk_χ) s
      have hcnt0 : (turanGraph s ℓ).copyCount (⊤ : SimpleGraph (Fin r)) = 0 := by
        rw [copyCount_top_fin_eq_card_cliqueFinset]
        apply Finset.card_eq_zero.mpr
        rw [Finset.eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hC
        let e : Fin r ≃ C := (C.equivFinOfCardEq hcard).symm
        refine hfree_Kk
          ⟨⟨fun i ↦ (e i).1,
            fun {a b} hab ↦ hclq (e a).2 (e b).2 (fun h ↦ hab (e.injective (Subtype.ext h)))⟩,
            fun a b h ↦ e.injective (Subtype.ext h)⟩
      have hex0 : generalizedExtremalNumber s (⊤ : SimpleGraph (Fin r))
          (⊤ : SimpleGraph (Fin r)) = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        rw [generalizedExtremalNumber_le_iff]
        intro H hH
        rw [copyCount_top_fin_eq_card_cliqueFinset]
        apply le_of_eq
        apply Finset.card_eq_zero.mpr
        rw [Finset.eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hC
        let e : Fin r ≃ C := (C.equivFinOfCardEq hcard).symm
        refine hH
          ⟨⟨fun i ↦ (e i).1,
            fun {a b} hab ↦ hclq (e a).2 (e b).2 (fun h ↦ hab (e.injective (Subtype.ext h)))⟩,
            fun a b h ↦ e.injective (Subtype.ext h)⟩
      exact hex0.trans hcnt0.symm
  have h_r1_props : ∃ N₁ : ℕ, ∀ p : ℕ, N₁ ≤ p →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p) =
        (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin (r - 1))) ∧
      generalizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (⊤ : SimpleGraph (Fin k)) =
        (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin (r - 1))) ∧
      (∀ H : SimpleGraph (Fin p), IsFamilyFree (coveringFamily F p) H →
        H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) =
          (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin (r - 1))) →
        H.copyCount (⊤ : SimpleGraph (Fin r)) ≤
          (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin r)) ∧
        (H.copyCount (⊤ : SimpleGraph (Fin r)) =
          (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin r)) →
          Nonempty (H ≃g turanGraph p ℓ))) := by
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨N_F'_2, hN_F'_2⟩ :=
        exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
          F' hF'_crit (k := k) (m := 2) le_rfl (by omega) hF'_χ
      refine ⟨max (Fintype.card W) N_F'_2, fun p hp ↦ ?_⟩
      have hpW : Fintype.card W ≤ p := (le_max_left _ _).trans hp
      have hpF' : N_F'_2 ≤ p := (le_max_right _ _).trans hp
      have hp_lt : (p : ℕ∞) < minIndepCovering F := by rw [hpF_top]; exact ENat.natCast_lt_top p
      have h1 : familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 1))
          (coveringFamily F p) = p :=
        familyGeneralizedExtremalNumber_top_fin_one_coveringFamily F hp_lt
      have h2 : (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin 1)) = p :=
        copyCount_top_fin_one p _
      have h3 : generalizedExtremalNumber p (⊤ : SimpleGraph (Fin 1))
          (⊤ : SimpleGraph (Fin k)) = p := by
        apply le_antisymm
        · rw [generalizedExtremalNumber_le_iff]
          intro H _
          rw [copyCount_top_fin_one]
        · have hfree_Kk : (⊤ : SimpleGraph (Fin k)).Free (turanGraph p ℓ) :=
            free_turanGraph_of_chromaticNumber_eq (by omega)
              (by rw [show ℓ + 1 = k by dsimp only [ℓ]; omega, hKk_χ]) p
          have hle := copyCount_le_generalizedExtremalNumber
            (H := (⊤ : SimpleGraph (Fin 1))) (Fintype.card_fin p) hfree_Kk
          rwa [h2] at hle
      refine ⟨h1.trans h2.symm, h3.trans h2.symm, fun H hH _ ↦ ?_⟩
      have hScard : S.card ≤ p := (Finset.card_le_univ S).trans hpW
      have hmem : toFinGraph F' ∈ coveringFamily F p := by
        rw [coveringFamily_of_exists F p ⟨S, hScov, hScard⟩]
        exact ⟨S, ⟨hScov, hScard⟩, rfl⟩
      have hH_free_F' : F'.Free H :=
        (free_congr (toFinGraphIso F') .refl).mpr (hH _ hmem)
      have hH_r_le : H.copyCount (⊤ : SimpleGraph (Fin 2)) ≤
          (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin 2)) := by
        rw [← (hN_F'_2 p hpF').1]
        exact copyCount_le_generalizedExtremalNumber (Fintype.card_fin p) hH_free_F'
      refine ⟨hH_r_le, fun hH_r_eq ↦ ?_⟩
      exact (hN_F'_2 p hpF').2 H hH_free_F' (hH_r_eq.trans (hN_F'_2 p hpF').1.symm)
    · have hr3 : 3 ≤ r := by omega
      obtain ⟨N_F'_r1, hN_F'_r1⟩ :=
        exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
          F' hF'_crit (k := k) (m := r - 1) (by omega) (by omega) hF'_χ
      obtain ⟨N_Kk_r1, hN_Kk_r1⟩ :=
        exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
          (⊤ : SimpleGraph (Fin k)) hKk_crit (k := k) (m := r - 1) (by omega) (by omega) hKk_χ
      refine ⟨max (Fintype.card W) (max N_F'_r1 N_Kk_r1), fun p hp ↦ ?_⟩
      have hpW : Fintype.card W ≤ p := (le_max_left _ _).trans hp
      have hpF' : N_F'_r1 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
      have hpKk : N_Kk_r1 ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
      have hScard : S.card ≤ p := (Finset.card_le_univ S).trans hpW
      have hmem : toFinGraph F' ∈ coveringFamily F p := by
        rw [coveringFamily_of_exists F p ⟨S, hScov, hScard⟩]
        exact ⟨S, ⟨hScov, hScard⟩, rfl⟩
      have hex_F'_eq : generalizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) F' =
          (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin (r - 1))) := (hN_F'_r1 p hpF').1
      have hex_fam_eq :
          familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p) =
            (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin (r - 1))) := by
        apply le_antisymm
        · calc
            familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p)
              ≤ familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) {toFinGraph F'} :=
                familyGeneralizedExtremalNumber_anti (Set.singleton_subset_iff.mpr hmem)
            _ = generalizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (toFinGraph F').2 :=
                familyGeneralizedExtremalNumber_singleton p _ _
            _ = generalizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) F' :=
                generalizedExtremalNumber_iso_congr .refl (toFinGraphIso F').symm
            _ = (turanGraph p ℓ).copyCount (⊤ : SimpleGraph (Fin (r - 1))) := hex_F'_eq
        · exact copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_fin p)
            (isFamilyFree_coveringFamily_turanGraph F hk3 hχ p)
      refine ⟨hex_fam_eq, (hN_Kk_r1 p hpKk).1, fun H hH hHcnt ↦ ?_⟩
      have hH_free_F' : F'.Free H :=
        (free_congr (toFinGraphIso F') .refl).mpr (hH _ hmem)
      obtain ⟨isoH⟩ := (hN_F'_r1 p hpF').2 H hH_free_F' (hHcnt.trans hex_F'_eq.symm)
      exact ⟨(copyCount_iso_congr isoH .refl).le, fun _ ↦ ⟨isoH⟩⟩
  obtain ⟨N_r, hN_r⟩ := h_r_Kk
  obtain ⟨N₁, hN₁⟩ := h_r1_props
  let P₀ : ℕ := max (Fintype.card W) (max N₁ ℓ)
  let M_small : ℕ := P₀.choose (r - 1)
  let c : ℕ := max (max P₀ N_r) ((M_small + 1) * ℓ)
  refine ⟨c, fun s hs ↦ ?_⟩
  have hs_P₀ : P₀ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hs_N₁ : N₁ ≤ s := (le_max_left N₁ ℓ).trans ((le_max_right _ _).trans hs_P₀)
  have hs_ℓ : ℓ ≤ s := (le_max_right N₁ ℓ).trans ((le_max_right _ _).trans hs_P₀)
  have hs_Nr : N_r ≤ s := (le_max_right P₀ N_r).trans ((le_max_left _ _).trans hs)
  have hs_big : (M_small + 1) * ℓ ≤ s := (le_max_right _ _).trans hs
  have hsp : ((s + 1 : ℕ) : ℕ∞) ≤ minIndepCovering F := by rw [hpF_top]; exact le_top
  have hsmax : ∀ p : ℕ, p < s →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p) <
        familyGeneralizedExtremalNumber s (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F s) := by
    intro p hp
    rw [(hN₁ s hs_N₁).1]
    by_cases hpP₀ : P₀ ≤ p
    · have hp_N₁ : N₁ ≤ p := (le_max_left N₁ ℓ).trans ((le_max_right _ _).trans hpP₀)
      have hp_ℓ : ℓ ≤ p := (le_max_right N₁ ℓ).trans ((le_max_right _ _).trans hpP₀)
      rw [(hN₁ p hp_N₁).1, copyCount_top_fin_eq_card_cliqueFinset,
        copyCount_top_fin_eq_card_cliqueFinset]
      exact (turanGraph_cliqueFinset_strictMono_succ hr1_ge1 hr1_le_ℓ hp_ℓ).trans_le
        (turanGraph_cliqueFinset_mono hp)
    · have hp_lt_P₀ : p < P₀ := Nat.lt_of_not_ge hpP₀
      have hsmall_le :
          familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p) ≤
            M_small := by
        rw [familyGeneralizedExtremalNumber_le_iff]
        intro H _
        rw [copyCount_top_fin_eq_card_cliqueFinset]
        have hsub : H.cliqueFinset (r - 1) ⊆
            (Finset.univ : Finset (Fin p)).powersetCard (r - 1) := fun K hK ↦
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, (mem_cliqueFinset_iff.mp hK).2⟩
        exact ((Finset.card_le_card hsub).trans (by simp)).trans
          (Nat.choose_le_choose (r - 1) hp_lt_P₀.le)
      have hlarge_ge : M_small + 1 ≤
          (turanGraph s ℓ).copyCount (⊤ : SimpleGraph (Fin (r - 1))) := by
        rw [copyCount_top_fin_eq_card_cliqueFinset]
        have hdiv_ge : M_small + 1 ≤ s / ℓ :=
          (Nat.le_div_iff_mul_le (by omega : 0 < ℓ)).mpr hs_big
        exact hdiv_ge.trans (div_le_card_cliqueFinset_turanGraph hr1_ge1 hr1_le_ℓ)
      omega
  obtain ⟨N₀_thm3, hthm3⟩ := theorem3_exact_and_unique F hr hsp hsmax
  refine ⟨max N₀_thm3 (s + s ^ r + 1), fun n hn ↦ ?_⟩
  obtain ⟨hex_sSup, huniq_thm3⟩ := hthm3 n ((le_max_left _ _).trans hn)
  have hns_ge : s ^ r + 1 ≤ n - s := by
    have := (le_max_right N₀_thm3 (s + s ^ r + 1)).trans hn
    omega
  let T_s := turanGraph s ℓ
  have hTs_free : IsFamilyFree (coveringFamily F s) T_s :=
    isFamilyFree_coveringFamily_turanGraph F hk3 hχ s
  have hex_r1_eq :
      generalizedExtremalNumber s (⊤ : SimpleGraph (Fin (r - 1))) (⊤ : SimpleGraph (Fin k)) =
        T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) := (hN₁ s hs_N₁).2.1
  have hex_r_eq :
      generalizedExtremalNumber s (⊤ : SimpleGraph (Fin r)) (⊤ : SimpleGraph (Fin k)) =
        T_s.copyCount (⊤ : SimpleGraph (Fin r)) := hN_r s hs_Nr
  have hH_bound : ∀ H : SimpleGraph (Fin s), IsFamilyFree (coveringFamily F s) H →
      H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)) ≤
      T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        T_s.copyCount (⊤ : SimpleGraph (Fin r)) ∧
      (H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)) =
       T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        T_s.copyCount (⊤ : SimpleGraph (Fin r)) →
       Nonempty (H ≃g T_s)) := by
    intro H hH
    have h1 : H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) ≤
        T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) := by
      rw [← (hN₁ s hs_N₁).1]
      exact copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_fin s) hH
    rcases lt_or_eq_of_le h1 with hlt1 | heq1
    · have hHr_le : H.copyCount (⊤ : SimpleGraph (Fin r)) ≤ s ^ r :=
        copyCount_top_fin_le_pow s r H
      have hmul_lt :
          H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) + (n - s) ≤
            T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) := by
        calc
          H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) + (n - s)
            = (H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) + 1) * (n - s) := by ring
          _ ≤ T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) :=
              Nat.mul_le_mul_right (n - s) hlt1
      have hstrict :
          H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
            H.copyCount (⊤ : SimpleGraph (Fin r)) <
          T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
            T_s.copyCount (⊤ : SimpleGraph (Fin r)) := by
        omega
      exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne⟩
    · obtain ⟨h2, h2_iso⟩ := (hN₁ s hs_N₁).2.2 H hH heq1
      refine ⟨Nat.add_le_add (Nat.mul_le_mul_right (n - s) heq1.le) h2, fun heq ↦ ?_⟩
      rw [heq1] at heq
      have h2_eq : H.copyCount (⊤ : SimpleGraph (Fin r)) =
          T_s.copyCount (⊤ : SimpleGraph (Fin r)) := by omega
      exact h2_iso h2_eq
  let 𝒮 := {k_1 : ℕ | ∃ H : SimpleGraph (Fin s), IsFamilyFree (coveringFamily F s) H ∧
    H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
      H.copyCount (⊤ : SimpleGraph (Fin r)) = k_1}
  have hbdd : BddAbove 𝒮 :=
    ((Set.finite_range (fun H : SimpleGraph (Fin s) ↦
      H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)))).subset
      (by rintro _ ⟨H, _, rfl⟩; exact ⟨H, rfl⟩)).bddAbove
  have hsSup_val : sSup 𝒮 =
      T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        T_s.copyCount (⊤ : SimpleGraph (Fin r)) := by
    apply le_antisymm
    · refine csSup_le ⟨_, T_s, hTs_free, rfl⟩ ?_
      rintro _ ⟨H, hH, rfl⟩
      exact (hH_bound H hH).1
    · exact le_csSup hbdd ⟨T_s, hTs_free, rfl⟩
  have hgoal_eq :
      familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph (s + 1), toFinGraph F} =
      generalizedExtremalNumber s (⊤ : SimpleGraph (Fin (r - 1))) (⊤ : SimpleGraph (Fin k)) *
          (n - s) +
        generalizedExtremalNumber s (⊤ : SimpleGraph (Fin r)) (⊤ : SimpleGraph (Fin k)) := by
    rw [hex_sSup]
    change sSup 𝒮 = _
    rw [hsSup_val, hex_r1_eq, hex_r_eq]
  refine ⟨hgoal_eq, fun G hG hG_eq ↦ ?_⟩
  obtain ⟨H, hH_free, e, hle_join, hG_iso⟩ := huniq_thm3 G hG hG_eq
  have hH_le_sSup :
      H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)) ≤ sSup 𝒮 :=
    le_csSup hbdd ⟨H, hH_free, rfl⟩
  have hsSup_le_G : sSup 𝒮 ≤ G.copyCount (⊤ : SimpleGraph (Fin r)) := by
    have h1 : sSup 𝒮 = familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph (s + 1), toFinGraph F} := hex_sSup.symm
    exact (h1.trans hG_eq.symm).le
  have hG_le_H : G.copyCount (⊤ : SimpleGraph (Fin r)) ≤
      H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)) := by
    let G' : SimpleGraph (Fin n) := (joinEmptyGraph H n).comap e
    let isoG' : G' ≃g joinEmptyGraph H n :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    have hG_le_G' : G.copyCount (⊤ : SimpleGraph (Fin r)) ≤
        G'.copyCount (⊤ : SimpleGraph (Fin r)) := by
      rw [copyCount_top_fin_eq_card_cliqueFinset, copyCount_top_fin_eq_card_cliqueFinset]
      refine Finset.card_le_card fun K hK ↦ ?_
      obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hK
      exact mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ hle_join (hclq ha hb hab), hcard⟩
    calc
      G.copyCount (⊤ : SimpleGraph (Fin r))
        ≤ G'.copyCount (⊤ : SimpleGraph (Fin r)) := hG_le_G'
      _ = (joinEmptyGraph H n).copyCount (⊤ : SimpleGraph (Fin r)) :=
          copyCount_iso_congr isoG' .refl
      _ = H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
            H.copyCount (⊤ : SimpleGraph (Fin r)) :=
          copyCount_top_joinEmptyGraph H n r hr (by omega)
  have hH_eq_Ts :
      H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)) =
      T_s.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        T_s.copyCount (⊤ : SimpleGraph (Fin r)) := by
    have heq_sSup :
        H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
          H.copyCount (⊤ : SimpleGraph (Fin r)) = sSup 𝒮 :=
      le_antisymm hH_le_sSup (hsSup_le_G.trans hG_le_H)
    exact heq_sSup.trans hsSup_val
  obtain ⟨isoH⟩ := (hH_bound H hH_free).2 hH_eq_Ts
  have hclq_cover : ∀ u : Fin s, ∃ C : Finset (Fin s), H.IsNClique (r - 1) C ∧ u ∈ C := by
    intro u
    obtain ⟨C, ⟨hclq, hcard⟩, huC⟩ :=
      turanGraph_exists_isNClique_mem hr1_ge1 hr1_le_ℓ hs_ℓ (isoH u)
    refine ⟨C.map isoH.symm.toEquiv.toEmbedding, ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
      exact isoH.symm.map_rel_iff.mpr
        (hclq ha' hb' fun h ↦ hab (congrArg isoH.symm h))
    · rw [Finset.card_map, hcard]
    · exact Finset.mem_map.mpr ⟨isoH u, huC, isoH.symm_apply_apply u⟩
  obtain ⟨isoG⟩ := hG_iso hclq_cover
  exact ⟨isoG.trans (joinEmptyGraph_iso_congr isoH)⟩

/-- For every finite edge-critical graph $F$ with $\chi(F) = k + 1 \ge 3$, there exists $c$ such
that for every $s \ge c$ and all sufficiently large $n$,
$\mathrm{ex}(n, \{M_{s+1}, F\}) = s(n - s) + |E(T_{k-1}(s))|$ and $G(n, s, T_{k-1}(s))$ is the
unique extremal graph up to isomorphism. -/
theorem alon_frankl_colorCritical {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hcrit : F.IsEdgeCritical) {k : ℕ} (hk : 3 ≤ k + 1)
    (hχ : F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ c : ℕ, ∀ s : ℕ, c ≤ s → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} =
        s * (n - s) + #(turanGraph s (k - 1)).edgeFinset ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsFamilyFree {matchingGraph (s + 1), toFinGraph F} G →
        #G.edgeFinset = familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} →
        Nonempty (G ≃g joinEmptyGraph (turanGraph s (k - 1)) n) := by
  classical
  by_cases hk3 : 3 ≤ k
  · obtain ⟨c, hc⟩ := theorem7_colorCritical F hcrit (r := 2) le_rfl (by omega) hχ
    refine ⟨c, fun s hs ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := hc s hs
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    obtain ⟨_, huniq⟩ := hN₀ n ((le_max_left N₀ 1).trans hn)
    have hbot_free :
        IsFamilyFree {matchingGraph (s + 1), toFinGraph F} (⊥ : SimpleGraph (Fin n)) := by
      rw [isFamilyFree_pair]
      refine ⟨?_, ?_⟩
      · rintro ⟨f⟩
        exact f.toHom.map_adj
          ((matchingGraph_adj (s + 1) ⟨0, by omega⟩ ⟨1, by omega⟩).mpr
            ⟨by simp, by simp⟩)
      · rintro ⟨f⟩
        obtain ⟨u, v, huv, _⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ).mp hcrit
        let g : Copy F (⊥ : SimpleGraph (Fin n)) := f.comp (toFinGraphIso F).toCopy
        exact g.toHom.map_adj huv
    obtain ⟨G₀, hG₀_free, hG₀_eq⟩ :=
      exists_isFamilyFree_copyCount_eq (H := (⊤ : SimpleGraph (Fin 2))) ⟨⊥, hbot_free⟩
    obtain ⟨e₀⟩ := huniq G₀ hG₀_free hG₀_eq
    have hex_val :
        familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} =
          s * (n - s) + #(turanGraph s (k - 1)).edgeFinset := by
      rw [familyExtremalNumber_def, ← hG₀_eq, copyCount_top_fin_two, e₀.card_edgeFinset_eq,
        card_edgeFinset_joinEmptyGraph, add_comm]
    refine ⟨hex_val, fun G _ hG hG_edge ↦ huniq G hG ?_⟩
    rw [copyCount_top_fin_two, hG_edge, familyExtremalNumber_def]
  · have hk2 : k = 2 := by omega
    subst hk2
    have hnot_bip : ¬ F.IsBipartite := by
      intro hbip
      have hle2 : F.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) := hbip.chromaticNumber_le
      rw [hχ] at hle2
      exact absurd (Nat.cast_le.mp hle2) (by omega)
    have hmin_top : minIndepCovering F = ⊤ :=
      (minIndepCovering_eq_top_iff_not_isBipartite F).mpr hnot_bip
    obtain ⟨u, v, huv, ⟨col⟩⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ).mp hcrit
    have hcol_eq : col u = col v := by
      by_contra hne
      have hFcol2 : F.Colorable 2 := by
        refine ⟨Coloring.mk col fun {x y} hxy ↦ ?_⟩
        by_cases heq : s(x, y) = s(u, v)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hne, fun h ↦ hne h.symm]
        · exact col.valid (by rw [deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hxy, heq⟩)
      have hle2 : F.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) := hFcol2.chromaticNumber_le
      rw [hχ] at hle2
      exact absurd (Nat.cast_le.mp hle2) (by omega)
    let S : Finset W := Finset.univ.filter fun w ↦ col w = col u
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcol_eq.symm⟩
    have hScov : IsCovering F S := by
      intro x y hxy
      by_cases heq : s(x, y) = s(u, v)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl huS, Or.inl hvS]
      · have hdel : (F.deleteEdges {s(u, v)}).Adj x y := by
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hxy, heq⟩
        have hne : (col x).val ≠ (col y).val := fun h ↦ col.valid hdel (Fin.ext h)
        have hx2 : (col x).val < 2 := (col x).isLt
        have hy2 : (col y).val < 2 := (col y).isLt
        have hu2 : (col u).val < 2 := (col u).isLt
        rcases (by omega : (col x).val = (col u).val ∨ (col y).val = (col u).val) with hx | hy
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.ext hx⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Fin.ext hy⟩)
    refine ⟨Fintype.card W, fun s hs ↦ ?_⟩
    have hScard_le : S.card ≤ s := (Finset.card_le_univ S).trans hs
    have hmem_cov : toFinGraph (F.induce (S : Set W)) ∈ coveringFamily F s := by
      rw [coveringFamily_of_exists F s ⟨S, hScov, hScard_le⟩]
      exact ⟨S, ⟨hScov, hScard_le⟩, rfl⟩
    have hH_bot : ∀ H : SimpleGraph (Fin s), IsFamilyFree (coveringFamily F s) H → H = ⊥ := by
      intro H hH_free
      ext a b
      simp only [bot_adj, iff_false]
      intro hab
      have hFS_free : (F.induce (S : Set W)).Free H :=
        (free_congr (toFinGraphIso (F.induce (S : Set W))) .refl).mpr (hH_free _ hmem_cov)
      have huv_ne : u ≠ v := huv.ne
      have hab_ne : a ≠ b := hab.ne
      let S' : Finset W := (S.erase v).erase u
      let T' : Finset (Fin s) := (Finset.univ.erase b).erase a
      have hrem_le : Fintype.card S' ≤ Fintype.card T' := by
        rw [Fintype.card_coe, Fintype.card_coe,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne, huS⟩),
          Finset.card_erase_of_mem hvS,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩),
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
        omega
      let embR : S' ↪ T' :=
        ((Fintype.equivFin S').toEmbedding.trans (Fin.castLEEmb hrem_le)).trans
          (Fintype.equivFin T').symm.toEmbedding
      let f : ↥(S : Set W) → Fin s := fun x ↦
        if hxu : x.1 = u then a
        else if hxv : x.1 = v then b
        else (embR ⟨x.1, Finset.mem_erase.mpr ⟨hxu, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩⟩).1
      have hf_u : ∀ x : ↥(S : Set W), x.1 = u → f x = a := fun x h ↦ by
        simp only [f, h, ↓reduceDIte]
      have hf_v : ∀ x : ↥(S : Set W), x.1 = v → f x = b := fun x h ↦ by
        simp only [f, h, huv_ne.symm, ↓reduceDIte]
      have hf_rem : ∀ (x : ↥(S : Set W)) (hu : x.1 ≠ u) (hv : x.1 ≠ v),
          f x = (embR ⟨x.1, Finset.mem_erase.mpr ⟨hu, Finset.mem_erase.mpr ⟨hv, x.2⟩⟩⟩).1 :=
        fun x hu hv ↦ by
          simp only [f, hu, hv, ↓reduceDIte]
      have hfinj : Function.Injective f := by
        intro x y hxy
        by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
        · exact Subtype.ext (hxu.trans hyu.symm)
        · by_cases hyv : y.1 = v
          · rw [hf_u x hxu, hf_v y hyv] at hxy
            exact (hab_ne hxy).elim
          · rw [hf_u x hxu, hf_rem y hyu hyv] at hxy
            exact ((Finset.mem_erase.mp (embR _).2).1 hxy.symm).elim
        · by_cases hxv : x.1 = v
          · rw [hf_v x hxv, hf_u y hyu] at hxy
            exact (hab_ne hxy.symm).elim
          · rw [hf_rem x hxu hxv, hf_u y hyu] at hxy
            exact ((Finset.mem_erase.mp (embR _).2).1 hxy).elim
        · by_cases hxv : x.1 = v <;> by_cases hyv : y.1 = v
          · exact Subtype.ext (hxv.trans hyv.symm)
          · rw [hf_v x hxv, hf_rem y hyu hyv] at hxy
            exact ((Finset.mem_erase.mp (Finset.mem_erase.mp (embR _).2).2).1 hxy.symm).elim
          · rw [hf_rem x hxu hxv, hf_v y hyv] at hxy
            exact ((Finset.mem_erase.mp (Finset.mem_erase.mp (embR _).2).2).1 hxy).elim
          · rw [hf_rem x hxu hxv, hf_rem y hyu hyv] at hxy
            have hv := congrArg Subtype.val (embR.injective (Subtype.ext hxy))
            exact Subtype.ext hv
      refine hFS_free
        ⟨{ toHom := { toFun := f, map_rel' := fun {x y} hxy ↦ ?_ }, injective' := hfinj }⟩
      have heq_uv : s(x.1, y.1) = s(u, v) := by
        by_contra hne_uv
        have hdel : (F.deleteEdges {s(u, v)}).Adj x.1 y.1 := by
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hxy, hne_uv⟩
        exact col.valid hdel ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm)
      rw [Sym2.eq_iff] at heq_uv
      rcases heq_uv with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hf_u x hx, hf_v y hy]
        exact hab
      · rw [hf_v x hx, hf_u y hy]
        exact hab.symm
    have hturan_bot : turanGraph s (2 - 1) = (⊥ : SimpleGraph (Fin s)) := by
      ext a b
      simp
    have hex_s_zero : familyExtremalNumber s (coveringFamily F s) = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      rw [familyExtremalNumber_def, familyGeneralizedExtremalNumber_le_iff]
      intro H hH
      rw [copyCount_top_fin_two, hH_bot H hH]
      simp
    have hsp : ((s + 1 : ℕ) : ℕ∞) ≤ minIndepCovering F := by rw [hmin_top]; exact le_top
    obtain ⟨N₀, hN₀⟩ := corollary5_exact_and_unique F hsp
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨hex_eq, huniq⟩ := hN₀ n hn
    have hturan_card : #(turanGraph s (2 - 1)).edgeFinset = 0 := by
      rw [← copyCount_top_fin_two (turanGraph s (2 - 1)), hturan_bot, copyCount_top_fin_two]
      simp
    refine ⟨by rw [hex_eq, hex_s_zero, hturan_card], fun G _ hG hG_edge ↦ ?_⟩
    obtain ⟨H, _, hH_free, _, ⟨e⟩⟩ := huniq G hG hG_edge
    rw [hH_bot H hH_free, ← hturan_bot] at e
    exact ⟨e⟩

end ColorCriticalApplication

end Papers.arxiv_2307_11983

end
