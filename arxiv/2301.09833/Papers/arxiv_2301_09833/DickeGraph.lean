module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09833.Defs
public import Papers.arxiv_2301_09833.SymmetryBreaking

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Appendix B: Sparse Dicke-State Graphs (`DickeGraph(n, k)`)

Formalizes Appendix B (`mainPaper.tex:549-579`) of Vardi and Zhang (2023), `arXiv:2301.09833v2`:

- **`DickeGraph(n, k)` (`dickeGraph`)**: vertex partition `V₁ = {v : Fin n | v.1 < k}` and
  `V₂ = {v : Fin n | k ≤ v.1}`, with red-blue (`(0, 1)`) and blue-red (`(1, 0)`) edges between
  `V₁` and `V₂`, and monochromatic blue (`(1, 1)`) edges within `V₂`.
- **Proposition 4 (`dickeGraph_satisfiesForallPMVC`)**: when `Even n` and `2 * k ≤ n`,
  `DickeGraph(n, k)` satisfies `FORALL-PMVC` w.r.t. `Dicke(n, k)`.
- **Proposition 5 (`dickeGraph_all_pms_legal`)**: when `k ≤ n`, every perfect matching of
  `DickeGraph(n, k)` has a legal Dicke coloring (`colorCount c 0 = k`).
- **Proposition 6 discrepancy, counterexample, sharp repair, and boundary**:
  - `dickeGraph_erase_blue_red_satisfiesForallPMVC`, `not_dickeGraph_erase_blue_red_violates_6_2`,
    and `not_dickeGraph_erase_blue_red_violates`: for all `Even n` and `2 * k < n` (including
    `DickeGraph(6, 2)`), removing `{(u, blue), (v, red)}` (`v ∈ V₁, u ∈ V₂`) preserves
    `FORALL-PMVC` for `Dicke(n, k)`.
  - `dickeGraph_erase_red_blue_violates`: sharp repair matching the paper's proof
    (`mainPaper.tex:575`), showing removing `{(u, red), (v, blue)}` (`v ∈ V₁, u ∈ V₂`) always
    violates `FORALL-PMVC`.
  - `dickeGraph_erase_blue_red_violates_of_eq`: at the boundary `n = 2 * k`, removing
    `{(u, blue), (v, red)}` also violates `FORALL-PMVC`.
- **Line 578 remark (`dickeGraphNoBlue_satisfiesForallPMVC`)**: removing all `V₂`-`V₂` blue edges
  from `DickeGraph(2 * k, k)` preserves `FORALL-PMVC`.
- **Symmetry breaking (`dickeGraph_symmetric_V1`, `dickeGraph_symmetric_V2`)**: instantiates
  `IsSymmetricVertexSet` from Section 5.3.2 on `V₁` and `V₂`.

## Source correspondence

- `mainPaper.tex`:
  - Appendix B (`mainPaper.tex:549-579`): `dickeGraph`, `dickeGraph_satisfiesForallPMVC`,
    `dickeGraph_all_pms_legal`, `dickeGraph_erase_blue_red_satisfiesForallPMVC`,
    `not_dickeGraph_erase_blue_red_violates_6_2`, `not_dickeGraph_erase_blue_red_violates`,
    `dickeGraph_erase_red_blue_violates`, `dickeGraph_erase_blue_red_violates_of_eq`,
    `dickeGraphNoBlue_satisfiesForallPMVC`.

## Formalization notes

1. Proposition 6 (`mainPaper.tex:571-576`) states that removing `{(u, blue), (v, red)}`
   (`v ∈ V₁, u ∈ V₂`) causes `DickeGraph(n, k)` to violate `FORALL-PMVC`, whereas its proof
   colors `u` red and `v` blue (matching `{(u, red), (v, blue)}`). Disproved for `Even n`,
   `2 * k < n` (including `DickeGraph(6, 2)`) in `dickeGraph_erase_blue_red_satisfiesForallPMVC`
   and `not_dickeGraph_erase_blue_red_violates_6_2`, and repaired in
   `dickeGraph_erase_red_blue_violates`.
-/

public section

namespace Papers.arxiv_2301_09833

open Set Finset
open scoped Graph

/-! ### 1. Definition of `DickeGraph(n, k)` and Edge Variants -/

/-- Edge set of `DickeGraph(n, k)` (`mainPaper.tex:550-555`): red-blue and blue-red edges
between `V₁ = {u | u.1 < k}` and `V₂ = {v | k ≤ v.1}`, plus blue-blue edges inside `V₂`. -/
def dickeGraphEdges (n k : ℕ) : Set (Sym2 (Fin n × Fin 2)) :=
  { e | ∃ u v : Fin n, u ≠ v ∧
    ((u.1 < k ∧ k ≤ v.1 ∧ (e = s((u, 0), (v, 1)) ∨ e = s((u, 1), (v, 0)))) ∨
     (k ≤ u.1 ∧ k ≤ v.1 ∧ e = s((u, 1), (v, 1)))) }

/-- Edge set of `DickeGraph(n, k)` with all `V₂`-`V₂` blue edges removed (`mainPaper.tex:578`). -/
def dickeGraphNoBlueEdges (n k : ℕ) : Set (Sym2 (Fin n × Fin 2)) :=
  { e | ∃ u v : Fin n, u ≠ v ∧
    u.1 < k ∧ k ≤ v.1 ∧ (e = s((u, 0), (v, 1)) ∨ e = s((u, 1), (v, 0))) }

private lemma dickeGraphEdges_loopless {n k : ℕ} (E : Set (Sym2 (Fin n × Fin 2)))
    (hsub : E ⊆ dickeGraphEdges n k) :
    ∀ p q : Fin n × Fin 2, s(p, q) ∈ E → p.1 ≠ q.1 := by
  intro p q hpq hp
  obtain ⟨u, v, huv, h⟩ := hsub hpq
  have hor : (s(p, q) = s((u, 0), (v, 1)) ∨ s(p, q) = s((u, 1), (v, 0))) ∨
      s(p, q) = s((u, 1), (v, 1)) := by
    rcases h with ⟨_, _, h1⟩ | ⟨_, _, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hor with (heq | heq) | heq <;>
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact huv ((congrArg Prod.fst h1).symm.trans (hp ▸ congrArg Prod.fst h2))
      · exact huv ((congrArg Prod.fst h2).symm.trans (hp.symm ▸ congrArg Prod.fst h1))

/-- The bicolored graph `DickeGraph(n, k)` (`mainPaper.tex:550-555`). -/
noncomputable def dickeGraph (n k : ℕ) : BicoloredGraph (Fin n) (Sym2 (Fin n × Fin 2)) 2 :=
  BicoloredGraph.ofSym2Edges (Fin n) 2 (dickeGraphEdges n k)
    (dickeGraphEdges_loopless (dickeGraphEdges n k) Subset.rfl)

/-- `DickeGraph(n, k)` with all `V₂`-`V₂` blue edges removed (`mainPaper.tex:578`). -/
noncomputable def dickeGraphNoBlue (n k : ℕ) : BicoloredGraph (Fin n) (Sym2 (Fin n × Fin 2)) 2 :=
  BicoloredGraph.ofSym2Edges (Fin n) 2 (dickeGraphNoBlueEdges n k)
    (dickeGraphEdges_loopless _ fun _ ⟨u, v, huv, hu, hv, h⟩ ↦ ⟨u, v, huv, Or.inl ⟨hu, hv, h⟩⟩)

/-- `DickeGraph(n, k)` with a single edge `eBad` deleted. -/
noncomputable def dickeGraphErase (n k : ℕ) (eBad : Sym2 (Fin n × Fin 2)) :
    BicoloredGraph (Fin n) (Sym2 (Fin n × Fin 2)) 2 :=
  BicoloredGraph.ofSym2Edges (Fin n) 2 (dickeGraphEdges n k \ {eBad})
    (dickeGraphEdges_loopless _ Set.sdiff_subset)

/-! ### 2. Bipartite and Within-`V₂` Matching Construction Helpers -/

private lemma card_fin_lt_eq (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ u.1 < k).card = k := by
  have hfilt : (Finset.univ.filter fun u : Fin n ↦ u.1 < k) =
      (Finset.range k).attach.map ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩,
        fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun hu ↦ ⟨u.1, hu, rfl⟩, fun ⟨_, hu, h⟩ ↦ h ▸ hu⟩
  rw [hfilt, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma exists_pairings_between {n : ℕ}
    (A B : Finset (Fin n)) (hle : A.card ≤ B.card) (hdisj : Disjoint A B) :
    ∃ (Bsub : Finset (Fin n)) (f g : Fin A.card → Fin n),
      Bsub ⊆ B ∧
      Bsub.card = A.card ∧
      (∀ i, f i ∈ A) ∧ (∀ i, g i ∈ Bsub) ∧
      (∀ x ∈ A, ∃! i, f i = x) ∧
      (∀ y ∈ Bsub, ∃! i, g i = y) ∧
      ∀ i, f i ≠ g i := by
  classical
  obtain ⟨Bsub, hBsub, hcard⟩ := Finset.exists_subset_card_eq hle
  let eA := (Finset.equivFin A).symm
  let eB := ((Finset.equivFin Bsub).trans (Fin.castOrderIso hcard).toEquiv).symm
  refine ⟨Bsub, fun i ↦ (eA i).1, fun i ↦ (eB i).1, hBsub, hcard,
    fun i ↦ (eA i).2, fun i ↦ (eB i).2, fun x hx ↦ ?_, fun y hy ↦ ?_, fun i heq ↦ ?_⟩
  · refine ⟨eA.symm ⟨x, hx⟩, by simp [eA], fun j hj ↦ eA.injective (Subtype.ext ?_)⟩
    simpa [eA] using hj
  · refine ⟨eB.symm ⟨y, hy⟩, by simp [eB], fun j hj ↦ eB.injective (Subtype.ext ?_)⟩
    simpa [eB] using hj
  · change (eA i).1 = (eB i).1 at heq
    have hmemB : (eA i).1 ∈ B := heq ▸ hBsub (eB i).2
    exact Finset.disjoint_left.mp hdisj (eA i).2 hmemB

private lemma exists_even_pairings {n : ℕ} (S : Finset (Fin n)) (heven : Even S.card) :
    ∃ (m : ℕ) (p₁ p₂ : Fin m → Fin n),
      2 * m = S.card ∧
      (∀ i, p₁ i ∈ S ∧ p₂ i ∈ S ∧ p₁ i ≠ p₂ i) ∧
      (∀ x ∈ S, (∃! i, p₁ i = x) ∧ (∀ i, p₂ i ≠ x) ∨
                (∃! i, p₂ i = x) ∧ (∀ i, p₁ i ≠ x)) := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hcard : S.card = 2 * m := by omega
  let e := ((Finset.equivFin S).trans (Fin.castOrderIso hcard).toEquiv).symm
  let p₁ : Fin m → Fin n := fun i ↦ (e ⟨2 * i.1, by omega⟩).1
  let p₂ : Fin m → Fin n := fun i ↦ (e ⟨2 * i.1 + 1, by omega⟩).1
  refine ⟨m, p₁, p₂, hcard.symm, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · refine ⟨(e _).2, (e _).2, fun heq ↦ ?_⟩
    have hfin := congrArg Fin.val (e.injective (Subtype.ext heq))
    dsimp only at hfin
    omega
  · let k := e.symm ⟨x, hx⟩
    have hkx : (e k).1 = x := by simp [k]
    by_cases hpar : k.1 % 2 = 0
    · left
      let i₀ : Fin m := ⟨k.1 / 2, by omega⟩
      have hk0 : (⟨2 * i₀.1, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp [i₀]; omega)
      refine ⟨⟨i₀, by dsimp [p₁]; rw [hk0, hkx], fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
      · have hfin := congrArg Fin.val (e.injective (Subtype.ext (hj.trans hkx.symm)))
        dsimp only at hfin
        ext; dsimp [i₀]; omega
      · have hfin := congrArg Fin.val (e.injective (Subtype.ext (hj.trans hkx.symm)))
        dsimp only at hfin
        omega
    · right
      let i₀ : Fin m := ⟨k.1 / 2, by omega⟩
      have hk1 : (⟨2 * i₀.1 + 1, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp [i₀]; omega)
      refine ⟨⟨i₀, by dsimp [p₂]; rw [hk1, hkx], fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
      · have hfin := congrArg Fin.val (e.injective (Subtype.ext (hj.trans hkx.symm)))
        dsimp only at hfin
        ext; dsimp [i₀]; omega
      · have hfin := congrArg Fin.val (e.injective (Subtype.ext (hj.trans hkx.symm)))
        dsimp only at hfin
        omega

private lemma dickeGraph_matching_core {n k : ℕ}
    (E : Set (Sym2 (Fin n × Fin 2)))
    (hloopless : ∀ p q : Fin n × Fin 2, s(p, q) ∈ E → p.1 ≠ q.1)
    (heven : Even n) (hk : 2 * k ≤ n) (c : Fin n → Fin 2) (hc : c ∈ dickeColorings (Fin n) k)
    (hB₂_ok : ∀ (R₁ B₂ : Finset (Fin n)),
      (∀ u ∈ R₁, u.1 < k ∧ c u = 0) →
      (∀ v ∈ B₂, k ≤ v.1 ∧ c v = 1) →
      R₁.card + (n - 2 * k) ≤ B₂.card →
      ∃ (B₂' : Finset (Fin n)) (f₁ g₁ : Fin R₁.card → Fin n),
        B₂' ⊆ B₂ ∧ B₂'.card = R₁.card ∧
        (∀ i, f₁ i ∈ R₁ ∧ g₁ i ∈ B₂' ∧ s((f₁ i, 0), (g₁ i, 1)) ∈ E) ∧
        (∀ x ∈ R₁, ∃! i, f₁ i = x) ∧ (∀ y ∈ B₂', ∃! i, g₁ i = y))
    (h_b1_r2 : ∀ u v : Fin n, u.1 < k → k ≤ v.1 → s((u, 1), (v, 0)) ∈ E)
    (h_b2_b2 : n = 2 * k ∨ ∀ u v : Fin n, k ≤ u.1 → k ≤ v.1 → u ≠ v → s((u, 1), (v, 1)) ∈ E) :
    (BicoloredGraph.ofSym2Edges (Fin n) 2 E hloopless).HasPerfectMatchingWithColoring c := by
  classical
  let G := BicoloredGraph.ofSym2Edges (Fin n) 2 E hloopless
  let R₁ := Finset.univ.filter fun u : Fin n ↦ u.1 < k ∧ c u = 0
  let B₁ := Finset.univ.filter fun u : Fin n ↦ u.1 < k ∧ c u = 1
  let R₂ := Finset.univ.filter fun v : Fin n ↦ k ≤ v.1 ∧ c v = 0
  let B₂ := Finset.univ.filter fun v : Fin n ↦ k ≤ v.1 ∧ c v = 1
  have hV₁ : (Finset.univ.filter fun u : Fin n ↦ u.1 < k).card = k :=
    card_fin_lt_eq n k (by omega)
  have hR₁B₁ : R₁.card + B₁.card = k := by
    rw [← hV₁]
    have hun : R₁ ∪ B₁ = Finset.univ.filter fun u : Fin n ↦ u.1 < k := by
      ext u; simp only [R₁, B₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Fin.exists_fin_two.mp ⟨c u, rfl⟩ with h | h <;> simp [h]
    have hdisj : Disjoint R₁ B₁ := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [R₁, B₁, Finset.mem_filter] at h1 h2; omega
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  have hR₁R₂ : R₁.card + R₂.card = k := by
    have hcc : (Finset.univ.filter fun u : Fin n ↦ c u = 0).card = k := by
      rw [mem_dickeColorings_iff, colorCount_eq_card] at hc
      convert hc
    rw [← hcc]
    have hun : R₁ ∪ R₂ = Finset.univ.filter fun u : Fin n ↦ c u = 0 := by
      ext u; simp only [R₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint R₁ R₂ := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [R₁, R₂, Finset.mem_filter] at h1 h2; omega
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  have hB₁R₂ : B₁.card = R₂.card := by omega
  have htot : R₁.card + B₁.card + (R₂.card + B₂.card) = n := by
    have hV₂ : (Finset.univ.filter fun v : Fin n ↦ k ≤ v.1).card + k = n := by
      have hsum := Finset.card_filter_add_card_filter_not (fun u : Fin n ↦ u.1 < k)
        (s := Finset.univ)
      simp only [not_lt, Finset.card_univ, Fintype.card_fin, hV₁] at hsum
      omega
    have hun₂ : R₂ ∪ B₂ = Finset.univ.filter fun v : Fin n ↦ k ≤ v.1 := by
      ext v; simp only [R₂, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Fin.exists_fin_two.mp ⟨c v, rfl⟩ with h | h <;> simp [h]
    have hdisj₂ : Disjoint R₂ B₂ := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [R₂, B₂, Finset.mem_filter] at h1 h2; omega
    rw [hR₁B₁, ← Finset.card_union_of_disjoint hdisj₂, hun₂]; omega
  have hB₂_card : B₂.card = n - 2 * k + R₁.card := by omega
  have hR₁_le_B₂ : R₁.card + (n - 2 * k) ≤ B₂.card := by omega
  obtain ⟨B₂', f₁, g₁, hB₂'sub, hB₂'card, hf₁g₁, hf₁u, hg₁u⟩ :=
    hB₂_ok R₁ B₂ (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
      hR₁_le_B₂
  have hdisj_B₁R₂ : Disjoint B₁ R₂ := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [B₁, R₂, Finset.mem_filter] at h1 h2; omega
  obtain ⟨R₂', f₂, g₂, hR₂'sub, hR₂'card, hf₂m, hg₂m, hf₂u, hg₂u, _⟩ :=
    exists_pairings_between B₁ R₂ (le_of_eq hB₁R₂) hdisj_B₁R₂
  have hR₂'_eq : R₂' = R₂ := Finset.eq_of_subset_of_card_le hR₂'sub (by omega)
  let B₂'' := B₂ \ B₂'
  have hB₂''_card : B₂''.card = n - 2 * k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₂'sub, hB₂_card, hB₂'card]; omega
  have hB₂''_even : Even B₂''.card := by
    rw [hB₂''_card]
    obtain ⟨q, rfl⟩ := heven
    refine ⟨q - k, by omega⟩
  obtain ⟨m, p₁, p₂, hmcard, hp_mem, hp_cov⟩ := exists_even_pairings B₂'' hB₂''_even
  let e₁ : Fin R₁.card → Sym2 (Fin n × Fin 2) := fun i ↦ s((f₁ i, 0), (g₁ i, 1))
  let e₂ : Fin B₁.card → Sym2 (Fin n × Fin 2) := fun i ↦ s((f₂ i, 1), (g₂ i, 0))
  let e₃ : Fin m → Sym2 (Fin n × Fin 2) := fun i ↦ s((p₁ i, 1), (p₂ i, 1))
  let M_sym2 : Set (Sym2 (Fin n × Fin 2)) := Set.range e₁ ∪ Set.range e₂ ∪ Set.range e₃
  let Gc := (G.inducedColorGraph c).toGraph
  have mk_Gc_edge : ∀ {u v : Fin n} {a b : Fin 2}, u ≠ v →
      s((u, a), (v, b)) ∈ E → c u = a → c v = b → s((u, a), (v, b)) ∈ E(Gc) := by
    intro u v a b huv heE hcu hcv
    rw [BicoloredGraph.inducedColorGraph_edgeSet, BicoloredGraph.ofSym2Edges_edgeSet]
    refine ⟨heE, fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hx
    rw [BicoloredGraph.ofSym2Edges_isLink] at hy
    obtain ⟨_, a', b', heq⟩ := hy
    change s((u, a), (v, b)) = s((x, a'), (y, b')) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hxu : x = u := (congrArg Prod.fst h1).symm
      rw [hxu, BicoloredGraph.ofSym2Edges_endpointColor, sym2EndpointColor_mk_left huv, hcu]
    · have hxv : x = v := (congrArg Prod.fst h2).symm
      rw [hxv, BicoloredGraph.ofSym2Edges_endpointColor, sym2EndpointColor_mk_right huv, hcv]
  have he₁_Gc : ∀ i, e₁ i ∈ E(Gc) := fun i ↦ by
    obtain ⟨hfR, hgB, hmemE⟩ := hf₁g₁ i
    have hu := (Finset.mem_filter.mp hfR).2
    have hv := (Finset.mem_filter.mp (hB₂'sub hgB)).2
    exact mk_Gc_edge (by omega) hmemE hu.2 hv.2
  have he₂_Gc : ∀ i, e₂ i ∈ E(Gc) := fun i ↦ by
    have hu := (Finset.mem_filter.mp (hf₂m i)).2
    have hv := (Finset.mem_filter.mp (hR₂'sub (hg₂m i))).2
    exact mk_Gc_edge (by omega) (h_b1_r2 _ _ hu.1 hv.1) hu.2 hv.2
  have he₃_Gc : ∀ i, e₃ i ∈ E(Gc) := fun i ↦ by
    rcases h_b2_b2 with rfl | hblue
    · exact Fin.elim0 (Fin.cast (by omega) i)
    · obtain ⟨hp1, hp2, hpne⟩ := hp_mem i
      have hu := (Finset.mem_filter.mp (Finset.sdiff_subset hp1)).2
      have hv := (Finset.mem_filter.mp (Finset.sdiff_subset hp2)).2
      exact mk_Gc_edge hpne (hblue _ _ hu.1 hv.1 hpne) hu.2 hv.2
  have hM_Gc : ∀ e ∈ M_sym2, e ∈ E(Gc) := by
    rintro e ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact he₁_Gc i
    · exact he₂_Gc i
    · exact he₃_Gc i
  have mk_Gc_inc : ∀ {u v x : Fin n} {a b : Fin 2},
      s((u, a), (v, b)) ∈ E(Gc) → (x = u ∨ x = v) → Gc.Inc s((u, a), (v, b)) x := by
    intro u v x a b heGc hxv
    have heGc' := heGc
    rw [BicoloredGraph.inducedColorGraph_edgeSet] at heGc'
    have heE : s((u, a), (v, b)) ∈ E := by
      rw [← BicoloredGraph.ofSym2Edges_edgeSet E hloopless]; exact heGc'.1
    rcases hxv with rfl | rfl
    · refine ⟨v, (G.inducedColorGraph_isLink_iff c).mpr
        ⟨(BicoloredGraph.ofSym2Edges_isLink E hloopless).mpr ⟨heE, a, b, rfl⟩, ?_, ?_⟩⟩
      · exact heGc'.2 x ((BicoloredGraph.ofSym2Edges_isLink E hloopless).mpr
          ⟨heE, a, b, rfl⟩).inc_left
      · exact heGc'.2 v ((BicoloredGraph.ofSym2Edges_isLink E hloopless).mpr
          ⟨heE, b, a, Sym2.eq_swap⟩).inc_left
    · refine ⟨u, (G.inducedColorGraph_isLink_iff c).mpr
        ⟨(BicoloredGraph.ofSym2Edges_isLink E hloopless).mpr ⟨heE, b, a, Sym2.eq_swap⟩, ?_, ?_⟩⟩
      · exact heGc'.2 x ((BicoloredGraph.ofSym2Edges_isLink E hloopless).mpr
          ⟨heE, b, a, Sym2.eq_swap⟩).inc_left
      · exact heGc'.2 u ((BicoloredGraph.ofSym2Edges_isLink E hloopless).mpr
          ⟨heE, a, b, rfl⟩).inc_left
  have inc_endpoints : ∀ {u v x : Fin n} {a b : Fin 2},
      Gc.Inc s((u, a), (v, b)) x → x = u ∨ x = v := by
    intro u v x a b ⟨y, hy⟩
    rw [BicoloredGraph.inducedColorGraph_isLink_iff, BicoloredGraph.ofSym2Edges_isLink] at hy
    obtain ⟨a', b', heq⟩ := hy.1.2
    change s((u, a), (v, b)) = s((x, a'), (y, b')) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl (congrArg Prod.fst h1).symm
    · exact Or.inr (congrArg Prod.fst h2).symm
  have huniq : ∀ x : Fin n, ∃ e₀ ∈ M_sym2, Gc.Inc e₀ x ∧
      ∀ e ∈ M_sym2, Gc.Inc e x → e = e₀ := fun x ↦ by
    have e₁_inc_mem : ∀ j, Gc.Inc (e₁ j) x → x = f₁ j ∧ x ∈ R₁ ∨ x = g₁ j ∧ x ∈ B₂' := fun j h ↦ by
      rcases inc_endpoints h with rfl | rfl
      · exact Or.inl ⟨rfl, (hf₁g₁ j).1⟩
      · exact Or.inr ⟨rfl, (hf₁g₁ j).2.1⟩
    have e₂_inc_mem : ∀ j, Gc.Inc (e₂ j) x → x = f₂ j ∧ x ∈ B₁ ∨ x = g₂ j ∧ x ∈ R₂ := fun j h ↦ by
      rcases inc_endpoints h with rfl | rfl
      · exact Or.inl ⟨rfl, hf₂m j⟩
      · exact Or.inr ⟨rfl, hR₂'sub (hg₂m j)⟩
    have e₃_inc_mem : ∀ j, Gc.Inc (e₃ j) x → (x = p₁ j ∨ x = p₂ j) ∧ x ∈ B₂'' := fun j h ↦ by
      rcases inc_endpoints h with rfl | rfl
      · exact ⟨Or.inl rfl, (hp_mem j).1⟩
      · exact ⟨Or.inr rfl, (hp_mem j).2.1⟩
    have mem_R₁ : x ∈ R₁ → x.1 < k ∧ c x = 0 := fun h ↦ (Finset.mem_filter.mp h).2
    have mem_B₁ : x ∈ B₁ → x.1 < k ∧ c x = 1 := fun h ↦ (Finset.mem_filter.mp h).2
    have mem_R₂ : x ∈ R₂ → k ≤ x.1 ∧ c x = 0 := fun h ↦ (Finset.mem_filter.mp h).2
    have mem_B₂' : x ∈ B₂' → k ≤ x.1 ∧ c x = 1 := fun h ↦ (Finset.mem_filter.mp (hB₂'sub h)).2
    have mem_B₂'' : x ∈ B₂'' → k ≤ x.1 ∧ c x = 1 ∧ x ∉ B₂' := fun h ↦
      ⟨(Finset.mem_filter.mp (Finset.sdiff_subset h)).2.1,
       (Finset.mem_filter.mp (Finset.sdiff_subset h)).2.2, (Finset.mem_sdiff.mp h).2⟩
    by_cases hxk : x.1 < k
    · rcases Fin.exists_fin_two.mp ⟨c x, rfl⟩ with hcx | hcx
      · have hx : x ∈ R₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk, hcx⟩
        obtain ⟨i₀, hi₀, hi₀u⟩ := hf₁u x hx
        refine ⟨e₁ i₀, Or.inl (Or.inl ⟨i₀, rfl⟩), mk_Gc_inc (he₁_Gc i₀) (Or.inl hi₀.symm),
          fun e he hinc ↦ ?_⟩
        rcases he with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · rcases e₁_inc_mem j hinc with ⟨hj, _⟩ | ⟨_, hB⟩
          · exact congrArg e₁ (hi₀u j hj.symm)
          · exfalso; have := (mem_B₂' hB).1; omega
        · rcases e₂_inc_mem j hinc with ⟨_, hB⟩ | ⟨_, hR⟩
          · exfalso; have := (mem_B₁ hB).2; omega
          · exfalso; have := (mem_R₂ hR).1; omega
        · exfalso; have := (mem_B₂'' (e₃_inc_mem j hinc).2).1; omega
      · have hx : x ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk, hcx⟩
        obtain ⟨i₀, hi₀, hi₀u⟩ := hf₂u x hx
        refine ⟨e₂ i₀, Or.inl (Or.inr ⟨i₀, rfl⟩), mk_Gc_inc (he₂_Gc i₀) (Or.inl hi₀.symm),
          fun e he hinc ↦ ?_⟩
        rcases he with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · rcases e₁_inc_mem j hinc with ⟨_, hR⟩ | ⟨_, hB⟩
          · exfalso; have := (mem_R₁ hR).2; omega
          · exfalso; have := (mem_B₂' hB).1; omega
        · rcases e₂_inc_mem j hinc with ⟨hj, _⟩ | ⟨_, hR⟩
          · exact congrArg e₂ (hi₀u j hj.symm)
          · exfalso; have := (mem_R₂ hR).1; omega
        · exfalso; have := (mem_B₂'' (e₃_inc_mem j hinc).2).1; omega
    · have hxk' : k ≤ x.1 := Nat.le_of_not_lt hxk
      rcases Fin.exists_fin_two.mp ⟨c x, rfl⟩ with hcx | hcx
      · have hx : x ∈ R₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk', hcx⟩
        have hx' : x ∈ R₂' := hR₂'_eq ▸ hx
        obtain ⟨i₀, hi₀, hi₀u⟩ := hg₂u x hx'
        refine ⟨e₂ i₀, Or.inl (Or.inr ⟨i₀, rfl⟩), mk_Gc_inc (he₂_Gc i₀) (Or.inr hi₀.symm),
          fun e he hinc ↦ ?_⟩
        rcases he with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · rcases e₁_inc_mem j hinc with ⟨_, hR⟩ | ⟨_, hB⟩
          · exfalso; have := (mem_R₁ hR).1; omega
          · exfalso; have := (mem_B₂' hB).2; omega
        · rcases e₂_inc_mem j hinc with ⟨_, hB⟩ | ⟨hj, _⟩
          · exfalso; have := (mem_B₁ hB).1; omega
          · exact congrArg e₂ (hi₀u j hj.symm)
        · exfalso; have := (mem_B₂'' (e₃_inc_mem j hinc).2).2.1; omega
      · have hxB₂ : x ∈ B₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk', hcx⟩
        by_cases hx' : x ∈ B₂'
        · obtain ⟨i₀, hi₀, hi₀u⟩ := hg₁u x hx'
          refine ⟨e₁ i₀, Or.inl (Or.inl ⟨i₀, rfl⟩), mk_Gc_inc (he₁_Gc i₀) (Or.inr hi₀.symm),
            fun e he hinc ↦ ?_⟩
          rcases he with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
          · rcases e₁_inc_mem j hinc with ⟨_, hR⟩ | ⟨hj, _⟩
            · exfalso; have := (mem_R₁ hR).1; omega
            · exact congrArg e₁ (hi₀u j hj.symm)
          · rcases e₂_inc_mem j hinc with ⟨_, hB⟩ | ⟨_, hR⟩
            · exfalso; have := (mem_B₁ hB).1; omega
            · exfalso; have := (mem_R₂ hR).2; omega
          · exact absurd hx' (mem_B₂'' (e₃_inc_mem j hinc).2).2.2
        · have hx'' : x ∈ B₂'' := Finset.mem_sdiff.mpr ⟨hxB₂, hx'⟩
          rcases hp_cov x hx'' with ⟨⟨i₀, hi₀, hi₀u⟩, hno2⟩ | ⟨⟨i₀, hi₀, hi₀u⟩, hno1⟩
          · refine ⟨e₃ i₀, Or.inr ⟨i₀, rfl⟩, mk_Gc_inc (he₃_Gc i₀) (Or.inl hi₀.symm),
              fun e he hinc ↦ ?_⟩
            rcases he with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
            · rcases e₁_inc_mem j hinc with ⟨_, hR⟩ | ⟨_, hB⟩
              · exfalso; have := (mem_R₁ hR).1; omega
              · exact absurd hB hx'
            · rcases e₂_inc_mem j hinc with ⟨_, hB⟩ | ⟨_, hR⟩
              · exfalso; have := (mem_B₁ hB).1; omega
              · exfalso; have := (mem_R₂ hR).2; omega
            · rcases (e₃_inc_mem j hinc).1 with hj | hj
              · exact congrArg e₃ (hi₀u j hj.symm)
              · exact absurd hj.symm (hno2 j)
          · refine ⟨e₃ i₀, Or.inr ⟨i₀, rfl⟩, mk_Gc_inc (he₃_Gc i₀) (Or.inr hi₀.symm),
              fun e he hinc ↦ ?_⟩
            rcases he with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
            · rcases e₁_inc_mem j hinc with ⟨_, hR⟩ | ⟨_, hB⟩
              · exfalso; have := (mem_R₁ hR).1; omega
              · exact absurd hB hx'
            · rcases e₂_inc_mem j hinc with ⟨_, hB⟩ | ⟨_, hR⟩
              · exfalso; have := (mem_B₁ hB).1; omega
              · exfalso; have := (mem_R₂ hR).2; omega
            · rcases (e₃_inc_mem j hinc).1 with hj | hj
              · exact absurd hj.symm (hno1 j)
              · exact congrArg e₃ (hi₀u j hj.symm)
  rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph]
  let M : Set E(Gc) := {e | e.1 ∈ M_sym2}
  refine ⟨M, ?_⟩
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hl ↦ (G.inducedColorGraph c).loopless.not_isLoopAt e.1 x hl,
      fun f₁ hf₁ f₂ hf₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_⟩, fun v ↦ ?_⟩
  · obtain ⟨e₀, _, _, he_uniq⟩ := huniq x
    exact hne (Subtype.ext ((he_uniq f₁.1 hf₁ hx₁).trans (he_uniq f₂.1 hf₂ hx₂).symm))
  · obtain ⟨e₀, he₀M, hinc₀, _⟩ := huniq v.1
    exact ⟨⟨e₀, hM_Gc e₀ he₀M⟩, he₀M, hinc₀⟩

/-! ### 3. Propositions 4 and 5: `FORALL-PMVC` and Legality of All Perfect Matchings -/

/-- **Proposition 4 (Appendix B, `mainPaper.tex:556-561`)**: when `Even n` and `2 * k ≤ n`,
`DickeGraph(n, k)` satisfies `FORALL-PMVC` w.r.t. `dickeColorings (Fin n) k`. -/
theorem dickeGraph_satisfiesForallPMVC {n k : ℕ} (heven : Even n) (hk : 2 * k ≤ n) :
    (dickeGraph n k).SatisfiesForallPMVC (dickeColorings (Fin n) k) := by
  rw [BicoloredGraph.satisfiesForallPMVC_iff]
  intro c hc
  refine dickeGraph_matching_core (dickeGraphEdges n k)
    (dickeGraphEdges_loopless _ Subset.rfl) heven hk c hc
    (fun R₁ B₂ hR₁ hB₂ hle ↦ ?_)
    (fun u v hu hv ↦ ⟨u, v, by omega, Or.inl ⟨hu, hv, Or.inr rfl⟩⟩)
    (Or.inr fun u v hu hv huv ↦ ⟨u, v, huv, Or.inr ⟨hu, hv, rfl⟩⟩)
  have hdisj : Disjoint R₁ B₂ := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (hR₁ x h1).1; have := (hB₂ x h2).1; omega
  obtain ⟨B₂', f₁, g₁, hB₂'sub, hB₂'card, hf₁m, hg₁m, hf₁u, hg₁u, _⟩ :=
    exists_pairings_between R₁ B₂ (by omega) hdisj
  refine ⟨B₂', f₁, g₁, hB₂'sub, hB₂'card, fun i ↦ ?_, hf₁u, hg₁u⟩
  have hu := (hR₁ (f₁ i) (hf₁m i)).1
  have hv := (hB₂ (g₁ i) (hB₂'sub (hg₁m i))).1
  exact ⟨hf₁m i, hg₁m i, ⟨f₁ i, g₁ i, by omega, Or.inl ⟨hu, hv, Or.inl rfl⟩⟩⟩

/-- **Proposition 5 (Appendix B, `mainPaper.tex:563-568`)**: whenever `k ≤ n`, every perfect
matching of `DickeGraph(n, k)` has a legal `Dicke(n, k)` inherited vertex coloring. -/
theorem dickeGraph_all_pms_legal {n k : ℕ} (hk : k ≤ n)
    {M : Set E((dickeGraph n k).toGraph)}
    (hM : (dickeGraph n k).toGraph.IsPerfectMatching M) :
    (dickeGraph n k).inheritedColor hM ∈ dickeColorings (Fin n) k := by
  classical
  let G := dickeGraph n k
  have hedge_props : ∀ {e : E(G.toGraph)} {u w : Fin n},
      G.toGraph.IsLink e.1 u w → e ∈ M →
      (u.1 < k → k ≤ w.1 ∧
        ((G.inheritedColor hM u = 0 ∧ G.inheritedColor hM w = 1) ∨
         (G.inheritedColor hM u = 1 ∧ G.inheritedColor hM w = 0))) ∧
      (k ≤ u.1 → G.inheritedColor hM u = 0 → w.1 < k ∧ G.inheritedColor hM w = 1) := by
    intro e u w hlink heM
    have hlink' : (dickeGraph n k).toGraph.IsLink e.1 u w := hlink
    rw [dickeGraph, BicoloredGraph.ofSym2Edges_isLink] at hlink'
    obtain ⟨heE, a', b', heab⟩ := hlink'
    obtain ⟨x, y, hxy, hcase⟩ := heE
    have hcu : G.inheritedColor hM u = G.endpointColor e.1 u :=
      G.inheritedColor_eq_of_mem_inc hM heM ⟨w, hlink⟩
    have hcw : G.inheritedColor hM w = G.endpointColor e.1 w :=
      G.inheritedColor_eq_of_mem_inc hM heM ⟨u, hlink.symm⟩
    have sym2_match : ∀ {p q : Fin n} {ca cb : Fin 2}, p ≠ q → e.1 = s((p, ca), (q, cb)) →
        (u = p ∧ w = q ∧ G.inheritedColor hM u = ca ∧ G.inheritedColor hM w = cb) ∨
        (u = q ∧ w = p ∧ G.inheritedColor hM u = cb ∧ G.inheritedColor hM w = ca) := by
      intro p q ca cb hpq heq
      have hsym := heq.symm.trans heab
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu : u = p := (congrArg Prod.fst h1).symm
        have hw : w = q := (congrArg Prod.fst h2).symm
        refine Or.inl ⟨hu, hw, ?_, ?_⟩
        · rw [hcu, heq, hu, show G = dickeGraph n k from rfl, dickeGraph,
            BicoloredGraph.ofSym2Edges_endpointColor, sym2EndpointColor_mk_left hpq]
        · rw [hcw, heq, hw, show G = dickeGraph n k from rfl, dickeGraph,
            BicoloredGraph.ofSym2Edges_endpointColor, sym2EndpointColor_mk_right hpq]
      · have hu : u = q := (congrArg Prod.fst h2).symm
        have hw : w = p := (congrArg Prod.fst h1).symm
        refine Or.inr ⟨hu, hw, ?_, ?_⟩
        · rw [hcu, heq, hu, show G = dickeGraph n k from rfl, dickeGraph,
            BicoloredGraph.ofSym2Edges_endpointColor, sym2EndpointColor_mk_right hpq]
        · rw [hcw, heq, hw, show G = dickeGraph n k from rfl, dickeGraph,
            BicoloredGraph.ofSym2Edges_endpointColor, sym2EndpointColor_mk_left hpq]
    rcases hcase with ⟨hxk, hyk, he0 | he0⟩ | ⟨hxk, hyk, he0⟩
    · rcases sym2_match hxy he0 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
      · exact ⟨fun _ ↦ ⟨hyk, Or.inl ⟨h1, h2⟩⟩, fun hku _ ↦ by omega⟩
      · exact ⟨fun hu ↦ by omega, fun _ h0 ↦ by rw [h1] at h0; cases h0⟩
    · rcases sym2_match hxy he0 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
      · exact ⟨fun _ ↦ ⟨hyk, Or.inr ⟨h1, h2⟩⟩, fun hku _ ↦ by omega⟩
      · exact ⟨fun hu ↦ by omega, fun _ _ ↦ ⟨hxk, h2⟩⟩
    · rcases sym2_match hxy he0 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
      · exact ⟨fun hu ↦ by omega, fun _ h0 ↦ by rw [h1] at h0; cases h0⟩
      · exact ⟨fun hu ↦ by omega, fun _ h0 ↦ by rw [h1] at h0; cases h0⟩
  let mate : Fin n → Fin n := fun u ↦
    (hM.existsUnique_inc ⟨u, G.mem_vertexSet u⟩).choose_spec.1.2.choose
  have hmate_symm : ∀ {u w : Fin n}, mate u = w → mate w = u := by
    intro u w huw
    have hu_ex := hM.existsUnique_inc ⟨u, G.mem_vertexSet u⟩
    have hw_ex := hM.existsUnique_inc ⟨w, G.mem_vertexSet w⟩
    have hlink_u : G.toGraph.IsLink hu_ex.choose.1 u (mate u) := hu_ex.choose_spec.1.2.choose_spec
    have hlink_w : G.toGraph.IsLink hw_ex.choose.1 w (mate w) := hw_ex.choose_spec.1.2.choose_spec
    have he_eq : hw_ex.choose = hu_ex.choose :=
      (hw_ex.choose_spec.2 hu_ex.choose ⟨hu_ex.choose_spec.1.1, ⟨u, huw ▸ hlink_u.symm⟩⟩).symm
    have hlink_u' : G.toGraph.IsLink hw_ex.choose.1 w u := he_eq ▸ (huw ▸ hlink_u.symm)
    exact (hlink_w.right_unique hlink_u')
  have hmate_V₁ : ∀ {u : Fin n}, u.1 < k →
      k ≤ (mate u).1 ∧
        ((G.inheritedColor hM u = 0 ∧ G.inheritedColor hM (mate u) = 1) ∨
         (G.inheritedColor hM u = 1 ∧ G.inheritedColor hM (mate u) = 0)) := fun {u} hu ↦ by
    have hex := hM.existsUnique_inc ⟨u, G.mem_vertexSet u⟩
    exact (hedge_props hex.choose_spec.1.2.choose_spec hex.choose_spec.1.1).1 hu
  have hmate_red_V₂ : ∀ {v : Fin n}, k ≤ v.1 → G.inheritedColor hM v = 0 →
      (mate v).1 < k ∧ G.inheritedColor hM (mate v) = 1 := fun {v} hv h0 ↦ by
    have hex := hM.existsUnique_inc ⟨v, G.mem_vertexSet v⟩
    exact (hedge_props hex.choose_spec.1.2.choose_spec hex.choose_spec.1.1).2 hv h0
  let φ : {u : Fin n // u.1 < k} → {v : Fin n // G.inheritedColor hM v = 0} := fun u ↦
    if h : G.inheritedColor hM u.1 = 0 then ⟨u.1, h⟩
    else ⟨mate u.1, by
      rcases (hmate_V₁ u.2).2 with ⟨h0, _⟩ | ⟨_, h0⟩
      · exact (h h0).elim
      · exact h0⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro u₁ u₂ heq
      have hval : (φ u₁).1 = (φ u₂).1 := congrArg Subtype.val heq
      by_cases h1 : G.inheritedColor hM u₁.1 = 0 <;> by_cases h2 : G.inheritedColor hM u₂.1 = 0
      · simp only [φ, h1, h2, ↓reduceDIte] at hval
        exact Subtype.ext hval
      · simp only [φ, h1, h2, ↓reduceDIte] at hval
        have := (hmate_V₁ u₂.2).1; have := u₁.2; omega
      · simp only [φ, h1, h2, ↓reduceDIte] at hval
        have := (hmate_V₁ u₁.2).1; have := u₂.2; omega
      · simp only [φ, h1, h2, ↓reduceDIte] at hval
        exact Subtype.ext ((hmate_symm rfl).symm.trans (hval ▸ hmate_symm rfl))
    · intro ⟨v, hv⟩
      by_cases hvk : v.1 < k
      · refine ⟨⟨v, hvk⟩, Subtype.ext ?_⟩
        simp [φ, hv]
      · have hvk' : k ≤ v.1 := Nat.le_of_not_lt hvk
        obtain ⟨huk, h1⟩ := hmate_red_V₂ hvk' hv
        refine ⟨⟨mate v, huk⟩, Subtype.ext ?_⟩
        have hne0 : G.inheritedColor hM (mate v) ≠ 0 := by rw [h1]; decide
        simp only [φ, hne0, ↓reduceDIte]
        exact hmate_symm rfl
  rw [mem_dickeColorings_iff, colorCount_eq_card]
  have hcard1 : (Finset.univ.filter fun v : Fin n ↦ G.inheritedColor hM v = 0).card =
      (Finset.univ.filter fun u : Fin n ↦ u.1 < k).card := by
    symm
    refine Finset.card_bij (fun u hu ↦ (φ ⟨u, (Finset.mem_filter.mp hu).2⟩).1)
      (fun u hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (φ ⟨u, (Finset.mem_filter.mp hu).2⟩).2⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (hφ_bij.1 (Subtype.ext heq)))
      fun v hv ↦ by
        obtain ⟨⟨u, huk⟩, hu_eq⟩ := hφ_bij.2 ⟨v, (Finset.mem_filter.mp hv).2⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk⟩, congrArg Subtype.val hu_eq⟩
  convert hcard1.trans (card_fin_lt_eq n k hk)

/-! ### 4. Proposition 6 Discrepancy, Sharp Repair, Boundary, and Line 578 Remark -/

/-- **Proposition 6 Counterexample (general form)**: for all `Even n` and `2 * k < n`, removing
an edge `{(u, blue), (v, red)}` with `u ∈ V₂` (in particular any `v ∈ V₁`) from `DickeGraph(n, k)`
still yields a graph satisfying `FORALL-PMVC` for `Dicke(n, k)`. -/
theorem dickeGraph_erase_blue_red_satisfiesForallPMVC {n k : ℕ}
    (heven : Even n) (hk : 2 * k < n) (u v : Fin n) (hu : k ≤ u.1) :
    (dickeGraphErase n k s((u, 1), (v, 0))).SatisfiesForallPMVC (dickeColorings (Fin n) k) := by
  rw [BicoloredGraph.satisfiesForallPMVC_iff]
  intro c hc
  let eBad : Sym2 (Fin n × Fin 2) := s((u, 1), (v, 0))
  refine dickeGraph_matching_core (dickeGraphEdges n k \ {eBad})
    (dickeGraphEdges_loopless _ Set.sdiff_subset) heven (by omega) c hc
    (fun R₁ B₂ hR₁ hB₂ hle ↦ ?_)
    (fun x y hx hy ↦ ?_)
    (Or.inr fun x y hx hy hxy ↦ ?_)
  · let B₂avail : Finset (Fin n) := B₂.erase u
    have hdisj : Disjoint R₁ B₂avail := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have := (hR₁ z hz1).1
      have := (hB₂ z (Finset.erase_subset _ _ hz2)).1
      omega
    have hle_avail : R₁.card ≤ B₂avail.card := by
      have h1 : B₂.card - 1 ≤ B₂avail.card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨B₂', f₁, g₁, hB₂'sub, hB₂'card, hf₁m, hg₁m, hf₁u, hg₁u, _⟩ :=
      exists_pairings_between R₁ B₂avail hle_avail hdisj
    refine ⟨B₂', f₁, g₁, hB₂'sub.trans (Finset.erase_subset _ _), hB₂'card, fun i ↦ ?_,
      hf₁u, hg₁u⟩
    have hx := (hR₁ (f₁ i) (hf₁m i)).1
    have hy := (hB₂ (g₁ i) (Finset.erase_subset _ _ (hB₂'sub (hg₁m i)))).1
    have hgu : g₁ i ≠ u := (Finset.mem_erase.mp (hB₂'sub (hg₁m i))).1
    refine ⟨hf₁m i, hg₁m i, ⟨f₁ i, g₁ i, by omega, Or.inl ⟨hx, hy, Or.inl rfl⟩⟩, ?_⟩
    simp only [Set.mem_singleton_iff, eBad]
    intro hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
    · have h01 := congrArg Prod.snd h1; cases h01
    · exact hgu (congrArg Prod.fst h2)
  · refine ⟨⟨x, y, by omega, Or.inl ⟨hx, hy, Or.inr rfl⟩⟩, ?_⟩
    simp only [Set.mem_singleton_iff, eBad]
    intro hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hxu := congrArg (fun p : Fin n × Fin 2 ↦ p.1.1) h1
      dsimp only at hxu
      omega
    · have h10 := congrArg Prod.snd h1; cases h10
  · refine ⟨⟨x, y, hxy, Or.inr ⟨hx, hy, rfl⟩⟩, ?_⟩
    simp only [Set.mem_singleton_iff, eBad]
    intro hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
    · have h10 := congrArg Prod.snd h2; cases h10
    · have h10 := congrArg Prod.snd h1; cases h10

/-- Explicit counterexample on `DickeGraph(6, 2)` (`mainPaper.tex:555, 571`): deleting the
edge `{(2, 1), (0, 0)}` (`v = 0 ∈ V₁`, `u = 2 ∈ V₂`) does not break `FORALL-PMVC`. -/
theorem not_dickeGraph_erase_blue_red_violates_6_2 :
    (dickeGraphErase 6 2
      s(((2 : Fin 6), (1 : Fin 2)), ((0 : Fin 6), (0 : Fin 2)))).SatisfiesForallPMVC
      (dickeColorings (Fin 6) 2) :=
  dickeGraph_erase_blue_red_satisfiesForallPMVC ⟨3, rfl⟩ (by omega) 2 0 (by decide)

/-- Refutation of the literal universal statement of Proposition 6 (`mainPaper.tex:571`). -/
theorem not_dickeGraph_erase_blue_red_violates :
    ¬ ∀ (n k : ℕ) (_ : Even n) (_ : 2 * k ≤ n) (u v : Fin n),
        v.1 < k → k ≤ u.1 →
        ¬ (dickeGraphErase n k s((u, 1), (v, 0))).SatisfiesForallPMVC
            (dickeColorings (Fin n) k) := by
  intro hall
  exact hall 6 2 ⟨3, rfl⟩ (by omega) 2 0 (by decide) (by decide)
    not_dickeGraph_erase_blue_red_violates_6_2

private lemma dickeGraphErase_red_blue_witness_colorCount {n k : ℕ}
    (u v : Fin n) (hv : v.1 < k) (hu : k ≤ u.1) :
    let c : Fin n → Fin 2 := fun x ↦
      if x.1 < k then (if x = v then 1 else 0) else (if x = u then 0 else 1)
    c ∈ dickeColorings (Fin n) k := by
  classical
  intro c
  rw [mem_dickeColorings_iff, colorCount_eq_card]
  have hk_le : k ≤ n := le_trans hu u.2.le
  let V₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ x.1 < k
  have hV₁_card : V₁.card = k := card_fin_lt_eq n k hk_le
  have hvV₁ : v ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have huV₁ : u ∉ V₁ := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
  have hR_eq : (Finset.univ.filter fun x : Fin n ↦ c x = 0) = insert u (V₁.erase v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      V₁, c]
    by_cases hxk : x.1 < k <;> by_cases hxv : x = v <;> by_cases hxu : x = u <;> simp_all
  have hu_erase : u ∉ V₁.erase v := fun h ↦ huV₁ (Finset.erase_subset _ _ h)
  have hcard : (Finset.univ.filter fun x : Fin n ↦ c x = 0).card = k := by
    rw [hR_eq, Finset.card_insert_of_notMem hu_erase, Finset.card_erase_of_mem hvV₁, hV₁_card]
    omega
  convert hcard

/-- **Proposition 6 Sharp Repair (`mainPaper.tex:571-576`)**: removing `{(u, red), (v, blue)}`
(`v ∈ V₁`, `u ∈ V₂`) from `DickeGraph(n, k)` always violates `FORALL-PMVC` for `Dicke(n, k)`,
since `v` becomes isolated under the coloring from `mainPaper.tex:575`. -/
theorem dickeGraph_erase_red_blue_violates {n k : ℕ} (u v : Fin n)
    (hv : v.1 < k) (hu : k ≤ u.1) :
    ¬ (dickeGraphErase n k s((u, 0), (v, 1))).SatisfiesForallPMVC (dickeColorings (Fin n) k) := by
  classical
  let c : Fin n → Fin 2 := fun x ↦
    if x.1 < k then (if x = v then 1 else 0) else (if x = u then 0 else 1)
  have hc : c ∈ dickeColorings (Fin n) k := dickeGraphErase_red_blue_witness_colorCount u v hv hu
  intro hforall
  rw [BicoloredGraph.satisfiesForallPMVC_iff_inducedColorGraph] at hforall
  obtain ⟨M, hM⟩ := hforall c hc
  obtain ⟨e, _, hev⟩ := (Graph.isPerfectMatching_def.mp hM).2
    ⟨v, ((dickeGraphErase n k s((u, 0), (v, 1))).inducedColorGraph c).mem_vertexSet v⟩
  obtain ⟨y, hy⟩ := hev
  rw [BicoloredGraph.inducedColorGraph_isLink_iff] at hy
  obtain ⟨hlink, hcv, hcy⟩ := hy
  let e0 : Sym2 (Fin n × Fin 2) := e.1
  change (dickeGraphErase n k s((u, 0), (v, 1))).toGraph.IsLink e0 v y at hlink
  change (dickeGraphErase n k s((u, 0), (v, 1))).endpointColor e0 v = c v at hcv
  change (dickeGraphErase n k s((u, 0), (v, 1))).endpointColor e0 y = c y at hcy
  simp only [dickeGraphErase, BicoloredGraph.ofSym2Edges_isLink] at hlink
  obtain ⟨⟨⟨x₁, y₁, _, hcase⟩, hne⟩, a', b', heab⟩ := hlink
  have hcv1 : c v = 1 := by simp [c, hv]
  rcases hcase with ⟨hxk, hyk, he0 | he0⟩ | ⟨hxk, hyk, he0⟩
  · have hsym := he0.symm.trans heab
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have hvx : v = x₁ := (congrArg Prod.fst h1).symm
      have hyy : y = y₁ := (congrArg Prod.fst h2).symm
      have ha0 : a' = 0 := (congrArg Prod.snd h1).symm
      have hvy : v ≠ y := hvx ▸ hyy ▸ ‹x₁ ≠ y₁›
      have hep : (dickeGraphErase n k s((u, 0), (v, 1))).endpointColor e0 v = 0 := by
        rw [heab, dickeGraphErase, BicoloredGraph.ofSym2Edges_endpointColor,
          sym2EndpointColor_mk_left hvy, ha0]
      rw [hep, hcv1] at hcv
      cases hcv
    · have h2' := congrArg (fun p : Fin n × Fin 2 ↦ p.1.1) h2
      dsimp only at h2'; omega
  · have hsym := he0.symm.trans heab
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have hvx : v = x₁ := (congrArg Prod.fst h1).symm
      have hyy : y = y₁ := (congrArg Prod.fst h2).symm
      have hb0 : b' = 0 := (congrArg Prod.snd h2).symm
      have hvy : v ≠ y := hvx ▸ hyy ▸ ‹x₁ ≠ y₁›
      have hep_y : (dickeGraphErase n k s((u, 0), (v, 1))).endpointColor e0 y = 0 := by
        rw [heab, dickeGraphErase, BicoloredGraph.ofSym2Edges_endpointColor,
          sym2EndpointColor_mk_right hvy, hb0]
      rw [hep_y] at hcy
      have hyu : y = u := by
        have hnotk : ¬ y.1 < k := by rw [hyy]; exact not_lt.mpr hyk
        simpa [c, hnotk] using hcy.symm
      apply hne
      simp only [Set.mem_singleton_iff]
      rw [he0, ← hvx, ← hyy, hyu]
      exact Sym2.eq_swap
    · have h2' := congrArg (fun p : Fin n × Fin 2 ↦ p.1.1) h2
      dsimp only at h2'; omega
  · have hsym := he0.symm.trans heab
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
    · have h1' := congrArg (fun p : Fin n × Fin 2 ↦ p.1.1) h1
      dsimp only at h1'; omega
    · have h2' := congrArg (fun p : Fin n × Fin 2 ↦ p.1.1) h2
      dsimp only at h2'; omega

/-- **Proposition 6 Boundary (`n = 2 * k`)**: when `n = 2 * k`, deleting `{(u, blue), (v, red)}`
(`v ∈ V₁`, `u ∈ V₂`) does violate `FORALL-PMVC` for `Dicke(2 * k, k)`. -/
theorem dickeGraph_erase_blue_red_violates_of_eq {k : ℕ} (u v : Fin (2 * k))
    (hv : v.1 < k) (hu : k ≤ u.1) :
    ¬ (dickeGraphErase (2 * k) k s((u, 1), (v, 0))).SatisfiesForallPMVC
        (dickeColorings (Fin (2 * k)) k) := by
  classical
  let c : Fin (2 * k) → Fin 2 := fun x ↦
    if x.1 < k then (if x = v then 0 else 1) else (if x = u then 1 else 0)
  have hc : c ∈ dickeColorings (Fin (2 * k)) k := by
    rw [mem_dickeColorings_iff, colorCount_eq_card]
    let V₂ : Finset (Fin (2 * k)) := Finset.univ.filter fun x ↦ k ≤ x.1
    have hV₁ : (Finset.univ.filter fun x : Fin (2 * k) ↦ x.1 < k).card = k :=
      card_fin_lt_eq (2 * k) k (by omega)
    have hV₂_card : V₂.card = k := by
      have hsum := Finset.card_filter_add_card_filter_not (fun x : Fin (2 * k) ↦ x.1 < k)
        (s := Finset.univ)
      simp only [not_lt, Finset.card_univ, Fintype.card_fin, hV₁] at hsum
      change k + V₂.card = 2 * k at hsum
      omega
    have huV₂ : u ∈ V₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hvV₂ : v ∉ V₂ := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
    have hv_erase : v ∉ V₂.erase u := fun h ↦ hvV₂ (Finset.erase_subset _ _ h)
    have hR_eq : (Finset.univ.filter fun x : Fin (2 * k) ↦ c x = 0) = insert v (V₂.erase u) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
        V₂, c]
      by_cases hxk : x.1 < k <;> by_cases hxv : x = v <;> by_cases hxu : x = u <;> simp_all
    have hcard : (Finset.univ.filter fun x : Fin (2 * k) ↦ c x = 0).card = k := by
      rw [hR_eq, Finset.card_insert_of_notMem hv_erase, Finset.card_erase_of_mem huV₂, hV₂_card]
      omega
    convert hcard
  intro hforall
  rw [BicoloredGraph.satisfiesForallPMVC_iff_inducedColorGraph] at hforall
  obtain ⟨M, hM⟩ := hforall c hc
  obtain ⟨e, _, hev⟩ := (Graph.isPerfectMatching_def.mp hM).2
    ⟨v, ((dickeGraphErase (2 * k) k s((u, 1), (v, 0))).inducedColorGraph c).mem_vertexSet v⟩
  obtain ⟨y, hy⟩ := hev
  rw [BicoloredGraph.inducedColorGraph_isLink_iff] at hy
  obtain ⟨hlink, hcv, hcy⟩ := hy
  let e0 : Sym2 (Fin (2 * k) × Fin 2) := e.1
  change (dickeGraphErase (2 * k) k s((u, 1), (v, 0))).toGraph.IsLink e0 v y at hlink
  change (dickeGraphErase (2 * k) k s((u, 1), (v, 0))).endpointColor e0 v = c v at hcv
  change (dickeGraphErase (2 * k) k s((u, 1), (v, 0))).endpointColor e0 y = c y at hcy
  simp only [dickeGraphErase, BicoloredGraph.ofSym2Edges_isLink] at hlink
  obtain ⟨⟨⟨x₁, y₁, _, hcase⟩, hne⟩, a', b', heab⟩ := hlink
  have hcv0 : c v = 0 := by simp [c, hv]
  rcases hcase with ⟨hxk, hyk, he0 | he0⟩ | ⟨hxk, hyk, he0⟩
  · have hsym := he0.symm.trans heab
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have hvx : v = x₁ := (congrArg Prod.fst h1).symm
      have hyy : y = y₁ := (congrArg Prod.fst h2).symm
      have hb1 : b' = 1 := (congrArg Prod.snd h2).symm
      have hvy : v ≠ y := hvx ▸ hyy ▸ ‹x₁ ≠ y₁›
      have hep_y : (dickeGraphErase (2 * k) k s((u, 1), (v, 0))).endpointColor e0 y = 1 := by
        rw [heab, dickeGraphErase, BicoloredGraph.ofSym2Edges_endpointColor,
          sym2EndpointColor_mk_right hvy, hb1]
      rw [hep_y] at hcy
      have hyu : y = u := by
        have hnotk : ¬ y.1 < k := by rw [hyy]; exact not_lt.mpr hyk
        simpa [c, hnotk] using hcy.symm
      apply hne
      simp only [Set.mem_singleton_iff]
      rw [he0, ← hvx, ← hyy, hyu]
      exact Sym2.eq_swap
    · have h2' := congrArg (fun p : Fin (2 * k) × Fin 2 ↦ p.1.1) h2
      dsimp only at h2'; omega
  · have hsym := he0.symm.trans heab
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have hvx : v = x₁ := (congrArg Prod.fst h1).symm
      have hyy : y = y₁ := (congrArg Prod.fst h2).symm
      have ha1 : a' = 1 := (congrArg Prod.snd h1).symm
      have hvy : v ≠ y := hvx ▸ hyy ▸ ‹x₁ ≠ y₁›
      have hep : (dickeGraphErase (2 * k) k s((u, 1), (v, 0))).endpointColor e0 v = 1 := by
        rw [heab, dickeGraphErase, BicoloredGraph.ofSym2Edges_endpointColor,
          sym2EndpointColor_mk_left hvy, ha1]
      rw [hep, hcv0] at hcv
      cases hcv
    · have h2' := congrArg (fun p : Fin (2 * k) × Fin 2 ↦ p.1.1) h2
      dsimp only at h2'; omega
  · have hsym := he0.symm.trans heab
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
    · have h1' := congrArg (fun p : Fin (2 * k) × Fin 2 ↦ p.1.1) h1
      dsimp only at h1'; omega
    · have h2' := congrArg (fun p : Fin (2 * k) × Fin 2 ↦ p.1.1) h2
      dsimp only at h2'; omega

/-- **Appendix B Line 578 Remark (`mainPaper.tex:578`)**: removing all `V₂`-`V₂` blue edges from
`DickeGraph(2 * k, k)` still preserves `FORALL-PMVC` for `Dicke(2 * k, k)`. -/
theorem dickeGraphNoBlue_satisfiesForallPMVC (k : ℕ) :
    (dickeGraphNoBlue (2 * k) k).SatisfiesForallPMVC (dickeColorings (Fin (2 * k)) k) := by
  rw [BicoloredGraph.satisfiesForallPMVC_iff]
  intro c hc
  refine dickeGraph_matching_core (dickeGraphNoBlueEdges (2 * k) k)
    (dickeGraphEdges_loopless _ fun _ ⟨u, v, huv, hu, hv, h⟩ ↦ ⟨u, v, huv, Or.inl ⟨hu, hv, h⟩⟩)
    ⟨k, by omega⟩ (le_refl _) c hc
    (fun R₁ B₂ hR₁ hB₂ hle ↦ ?_)
    (fun u v hu hv ↦ ⟨u, v, by omega, hu, hv, Or.inr rfl⟩)
    (Or.inl rfl)
  have hdisj : Disjoint R₁ B₂ := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (hR₁ x h1).1; have := (hB₂ x h2).1; omega
  obtain ⟨B₂', f₁, g₁, hB₂'sub, hB₂'card, hf₁m, hg₁m, hf₁u, hg₁u, _⟩ :=
    exists_pairings_between R₁ B₂ (by omega) hdisj
  refine ⟨B₂', f₁, g₁, hB₂'sub, hB₂'card, fun i ↦ ?_, hf₁u, hg₁u⟩
  have hu := (hR₁ (f₁ i) (hf₁m i)).1
  have hv := (hB₂ (g₁ i) (hB₂'sub (hg₁m i))).1
  exact ⟨hf₁m i, hg₁m i, ⟨f₁ i, g₁ i, by omega, hu, hv, Or.inl rfl⟩⟩

/-! ### 5. Section 5.3.2 Symmetry Breaking Instantiations on `DickeGraph(n, k)` -/

private lemma dickeGraph_aut_of_partition {n k : ℕ} (π : Equiv.Perm (Fin n))
    (hV₁ : ∀ v : Fin n, v.1 < k → (π v).1 < k)
    (hV₂ : ∀ v : Fin n, k ≤ v.1 → k ≤ (π v).1) :
    IsBicoloredAut (dickeGraph n k) π ∧
      ∀ c ∈ dickeColorings (Fin n) k, c ∘ π.symm ∈ dickeColorings (Fin n) k := by
  have hV₁_symm : ∀ v : Fin n, v.1 < k → (π.symm v).1 < k := fun v hv ↦ by
    by_contra hnot
    have h1 := hV₂ (π.symm v) (Nat.le_of_not_lt hnot)
    rw [π.apply_symm_apply] at h1
    omega
  have hV₂_symm : ∀ v : Fin n, k ≤ v.1 → k ≤ (π.symm v).1 := fun v hv ↦ by
    by_contra hnot
    have h1 := hV₁ (π.symm v) (Nat.lt_of_not_le hnot)
    rw [π.apply_symm_apply] at h1
    omega
  let mapSym2 (σ : Equiv.Perm (Fin n)) : Sym2 (Fin n × Fin 2) → Sym2 (Fin n × Fin 2) :=
    Sym2.map fun p ↦ (σ p.1, p.2)
  have mapSym2_pres : ∀ (σ : Equiv.Perm (Fin n)),
      (∀ v : Fin n, v.1 < k → (σ v).1 < k) → (∀ v : Fin n, k ≤ v.1 → k ≤ (σ v).1) →
      ∀ e ∈ dickeGraphEdges n k, mapSym2 σ e ∈ dickeGraphEdges n k := by
    intro σ h1 h2 e he
    obtain ⟨u, v, huv, hcase⟩ := he
    refine ⟨σ u, σ v, fun h ↦ huv (σ.injective h), ?_⟩
    rcases hcase with ⟨hu, hv, rfl | rfl⟩ | ⟨hu, hv, rfl⟩
    · exact Or.inl ⟨h1 u hu, h2 v hv, Or.inl rfl⟩
    · exact Or.inl ⟨h1 u hu, h2 v hv, Or.inr rfl⟩
    · exact Or.inr ⟨h2 u hu, h2 v hv, rfl⟩
  have hmap_left : ∀ e, mapSym2 π.symm (mapSym2 π e) = e := fun e ↦ by
    induction e using Sym2.ind with | _ p q => simp [mapSym2]
  have hmap_right : ∀ e, mapSym2 π (mapSym2 π.symm e) = e := fun e ↦ by
    induction e using Sym2.ind with | _ p q => simp [mapSym2]
  have he_mem (x : Sym2 (Fin n × Fin 2)) :
      x ∈ E((dickeGraph n k).toGraph) ↔ x ∈ dickeGraphEdges n k := by
    rw [dickeGraph, BicoloredGraph.ofSym2Edges_edgeSet]
  let πE : E((dickeGraph n k).toGraph) ≃ E((dickeGraph n k).toGraph) :=
    { toFun := fun e ↦ ⟨mapSym2 π e.1,
        (he_mem _).mpr (mapSym2_pres π hV₁ hV₂ e.1 ((he_mem _).mp e.2))⟩
      invFun := fun e ↦ ⟨mapSym2 π.symm e.1,
        (he_mem _).mpr (mapSym2_pres π.symm hV₁_symm hV₂_symm e.1 ((he_mem _).mp e.2))⟩
      left_inv := fun e ↦ Subtype.ext (hmap_left e.1)
      right_inv := fun e ↦ Subtype.ext (hmap_right e.1) }
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [isBicoloredAut_iff]
    refine ⟨πE, fun e u v ↦ ?_, fun e u hinc ↦ ?_⟩
    · simp only [dickeGraph, BicoloredGraph.ofSym2Edges_isLink, πE]
      constructor
      · rintro ⟨he, a, b, heq⟩
        refine ⟨(he_mem _).mp (πE e).2, a, b, ?_⟩
        change mapSym2 π e.1 = s((π u, a), (π v, b))
        rw [heq]; rfl
      · rintro ⟨_, a, b, heq⟩
        refine ⟨(he_mem e.1).mp e.2, a, b, ?_⟩
        have heq' : mapSym2 π.symm (mapSym2 π e.1) = mapSym2 π.symm s((π u, a), (π v, b)) :=
          congrArg (mapSym2 π.symm) heq
        rw [hmap_left] at heq'
        simpa [mapSym2] using heq'
    · obtain ⟨v, hlink⟩ := hinc
      let e0 : Sym2 (Fin n × Fin 2) := e.1
      have hlink' : (dickeGraph n k).toGraph.IsLink e0 u v := hlink
      rw [dickeGraph, BicoloredGraph.ofSym2Edges_isLink] at hlink'
      obtain ⟨a, b, heq⟩ := hlink'.2
      have huv : u ≠ v := fun h ↦ (dickeGraph n k).loopless.not_isLoopAt e.1 u (h ▸ hlink)
      have hπuv : π u ≠ π v := fun h ↦ huv (π.injective h)
      have heq' : (πE e).1 = s((π u, a), (π v, b)) := by
        change mapSym2 π e0 = s((π u, a), (π v, b))
        rw [heq]; rfl
      change (dickeGraph n k).endpointColor (πE e).1 (π u) =
        (dickeGraph n k).endpointColor e0 u
      rw [heq', heq]
      simp [dickeGraph, sym2EndpointColor_mk_left huv, sym2EndpointColor_mk_left hπuv]
  · rw [mem_dickeColorings_iff, colorCount_eq_card] at hc ⊢
    have hc' : (Finset.univ.filter fun v ↦ c v = 0).card = k := by convert hc
    have hbij : (Finset.univ.filter fun v ↦ (c ∘ π.symm) v = 0).card =
        (Finset.univ.filter fun v ↦ c v = 0).card := by
      refine Finset.card_bij (fun v _ ↦ π.symm v)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ π.symm.injective h)
        fun w hw ↦ ⟨π w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hw).2⟩, π.symm_apply_apply w⟩
    convert hbij.trans hc'

/-- Symmetry breaking (`Section 5.3.2`) applies to `V₁ = {v : Fin n | v.1 < k}` in
`DickeGraph(n, k)`. -/
theorem dickeGraph_symmetric_V1 (n k : ℕ) :
    IsSymmetricVertexSet (dickeGraph n k) (dickeColorings (Fin n) k)
      {v : Fin n | v.1 < k} := by
  rw [isSymmetricVertexSet_iff]
  intro π hfix
  refine dickeGraph_aut_of_partition π ?_ fun v hv ↦ by rw [hfix v (by simpa using hv)]; exact hv
  intro v hv
  by_contra hnot
  have h1 : π (π v) = π v := hfix (π v) (by simpa using hnot)
  have h2 := π.injective h1
  omega

/-- Symmetry breaking (`Section 5.3.2`) applies to `V₂ = {v : Fin n | k ≤ v.1}` in
`DickeGraph(n, k)`. -/
theorem dickeGraph_symmetric_V2 (n k : ℕ) :
    IsSymmetricVertexSet (dickeGraph n k) (dickeColorings (Fin n) k)
      {v : Fin n | k ≤ v.1} := by
  rw [isSymmetricVertexSet_iff]
  intro π hfix
  refine dickeGraph_aut_of_partition π (fun v hv ↦ by rw [hfix v (by simpa using hv)]; exact hv) ?_
  intro v hv
  by_contra hnot
  have h1 : π (π v) = π v := hfix (π v) (by simpa using hnot)
  have h2 := π.injective h1
  omega

end Papers.arxiv_2301_09833
