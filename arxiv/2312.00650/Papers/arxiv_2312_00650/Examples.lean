module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Bašić, Paul Ellis, Dana C. Ernst,
   Danijela Popović, Nándor Sieben, "Categories of impartial rulegraphs and gamegraphs",
   arXiv:2312.00650, https://arxiv.org/abs/2312.00650v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2312_00650.OptionPreserving

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Concrete Option- and Source-Preserving Game Morphisms

This module formalizes the four concrete game-theoretic examples of option-preserving and
source-preserving morphisms from Section 4 of `arXiv:2312.00650`:

1. **Multi-pile and `(3, 2)` NIM**: the tuple-to-multiset quotient `α(a₁, …, aₙ) = {a₁, …, aₙ}`
   between `nimTupleRulegraph n` and `nimMultisetRulegraph n`, and its specialization to `(3, 2)`.
2. **Wythoff `(1, 2)` to subtraction `≤ 2`**: `wythoffRulegraph` on unordered stone pairs `Sym2 ℕ`,
   its subgamegraph from `{1, 2}`, the non-symmetry morphism `{a, b} ↦ a + b` into subtraction `≤ 2`
   from `3`, and failure at `{1, 3}`.
3. **Grundy's game from `7`**: `grundyRulegraph` on `Multiset ℕ`, filtering out inert heaps of size
   `< 3` globally via `grundyFilterMap`, and the further `8 → 7` quotient `β` identifying `{4}` and
   `{3, 3}`.
4. **Geodetic achievement on `Pₘ □ Pₙ`**: `geodeticClosure` on finite graphs, exact geodesic
   characterization on `gridGraph m n`, reduction to the `3 × 3` unchosen-count matrix game for
   `2 ≤ m, 2 ≤ n`, and checks on the three stages on `P₄ □ P₃`.

## Source correspondence

- `main.tex`:
  - `\label{ex:44}` / `\label{fig:ex of morphism}`: `nimTupleRulegraph`, `nimMultisetRulegraph`,
    `nimTupleToMultiset_isOptionPreserving`, `nim32TupleGamegraph`, `nim32MultisetGamegraph`.
  - `\label{fig:Wythoff morphism}`: `wythoffRulegraph`, `subtractionLE2Rulegraph`,
    `wythoff12Gamegraph`, `subtraction3Gamegraph`, `wythoff12Map_isOptionPreserving`.
  - `\label{ex:grundy}` / `\label{fig:Grundy morphism}`: `grundyRulegraph`,
    `grundyFilteredRulegraph`, `grundyFilterMap_isOptionPreserving`, `grundy7Gamegraph`,
    `grundy7ReducedGamegraph`, `grundy7QuotientGamegraph`, `grundy7Beta_isOptionPreserving`.
  - `\label{ex:47}` / `\label{fig:geodetic}`: `geodeticInterval`, `geodeticClosure`, `gridGraph`,
    `geodeticRulegraph`, `geodeticGamegraph`, `geodeticMatrixRulegraph`, `geodeticMatrixGamegraph`,
    `geodeticMatrixMap_isOptionPreserving`, `fig6_geodetic_checks`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_00650

/-! ### 1. Multi-pile NIM: tuple representation vs multiset representation -/

section NimExamples

/-- Digraph of `n`-pile NIM positions modeled as `n`-tuples `Fin n → ℕ`. -/
def nimTupleDigraph (n : ℕ) : Digraph (Fin n → ℕ) where
  Adj a b := ∃ i : Fin n, b i < a i ∧ ∀ j : Fin n, j ≠ i → b j = a j

/-- `n`-pile NIM rulegraph on tuples `Fin n → ℕ`. -/
def nimTupleRulegraph (n : ℕ) : Rulegraph.{0} where
  carrier := Fin n → ℕ
  digraph := nimTupleDigraph n
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun a ↦ ∑ j : Fin n, a j)
    fun {a b} ⟨i, hi, hrest⟩ ↦ by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, hi⟩
      by_cases hji : j = i
      · subst hji; exact hi.le
      · exact (hrest j hji).le

/-- Digraph of `n`-pile NIM positions modeled as size-`n` multisets
`{m : Multiset ℕ // m.card = n}`. -/
def nimMultisetDigraph (n : ℕ) : Digraph {m : Multiset ℕ // m.card = n} where
  Adj m m' := ∃ x ∈ m.1, ∃ y : ℕ, y < x ∧ m'.1 = y ::ₘ m.1.erase x

/-- `n`-pile NIM rulegraph on size-`n` multisets. -/
def nimMultisetRulegraph (n : ℕ) : Rulegraph.{0} where
  carrier := {m : Multiset ℕ // m.card = n}
  digraph := nimMultisetDigraph n
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun m ↦ m.1.sum)
    fun {m m'} ⟨x, hx, y, hyx, hm'⟩ ↦ by
      rw [hm', Multiset.sum_cons]
      have hsum : x + (m.1.erase x).sum = m.1.sum := by
        simpa [add_comm] using congrArg Multiset.sum (Multiset.cons_erase hx)
      omega

/-- The tuple-to-multiset projection `a ↦ {a₀, …, aₙ₋₁}`. -/
def nimTupleToMultiset (n : ℕ) (a : Fin n → ℕ) : {m : Multiset ℕ // m.card = n} :=
  ⟨(Finset.univ : Finset (Fin n)).val.map a, by simp⟩

private lemma multiset_map_univ_eq_cons_erase {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (Finset.univ : Finset (Fin n)).val.map a = a i ::ₘ (Finset.univ.erase i).val.map a := by
  have h1 : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  have hmem : i ∉ Finset.univ.erase i := Finset.notMem_erase i Finset.univ
  have hval : (Finset.univ : Finset (Fin n)).val = i ::ₘ (Finset.univ.erase i).val := by
    conv_lhs => rw [h1, Finset.insert_val, Multiset.ndinsert_of_notMem hmem]
  rw [hval, Multiset.map_cons]

/-- The tuple-to-multiset projection `nimTupleToMultiset n` is option preserving for every `n`. -/
theorem nimTupleToMultiset_isOptionPreserving (n : ℕ) :
    IsOptionPreserving (nimTupleRulegraph n).digraph (nimMultisetRulegraph n).digraph
      (nimTupleToMultiset n) := by
  intro (a : Fin n → ℕ); ext (m' : {m : Multiset ℕ // m.card = n})
  change (∃ x ∈ (Finset.univ : Finset (Fin n)).val.map a, ∃ y : ℕ, y < x ∧
      m'.1 = y ::ₘ ((Finset.univ : Finset (Fin n)).val.map a).erase x) ↔
    ∃ b : Fin n → ℕ, (∃ i : Fin n, b i < a i ∧ ∀ j, j ≠ i → b j = a j) ∧
      nimTupleToMultiset n b = m'
  constructor
  · rintro ⟨x, hx, y, hyx, hm'⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    refine ⟨Function.update a i y, ⟨i, ?_, ?_⟩, Subtype.ext ?_⟩
    · simp only [Function.update_self]; exact hyx
    · intro j hji; exact Function.update_of_ne hji y a
    · change (Finset.univ : Finset (Fin n)).val.map (Function.update a i y) = m'.1
      rw [hm', multiset_map_univ_eq_cons_erase (Function.update a i y) i,
        multiset_map_univ_eq_cons_erase a i, Multiset.erase_cons_head]
      simp only [Function.update_self]
      congr 1
      refine Multiset.map_congr rfl fun (j : Fin n) hj ↦ ?_
      have hjf : j ∈ Finset.univ.erase i := hj
      exact Function.update_of_ne (Finset.ne_of_mem_erase hjf) y a
  · rintro ⟨b, ⟨i, hbi, hrest⟩, rfl⟩
    refine ⟨a i, Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, b i, hbi, ?_⟩
    change (Finset.univ : Finset (Fin n)).val.map b =
      b i ::ₘ ((Finset.univ : Finset (Fin n)).val.map a).erase (a i)
    rw [multiset_map_univ_eq_cons_erase b i, multiset_map_univ_eq_cons_erase a i,
      Multiset.erase_cons_head]
    congr 1
    refine Multiset.map_congr rfl fun (j : Fin n) hj ↦ ?_
    have hjf : j ∈ Finset.univ.erase i := hj
    exact hrest j (Finset.ne_of_mem_erase hjf)

/-- The `2`-pile `(3, 2)` NIM gamegraph on tuples `Fin 2 → ℕ`. -/
def nim32TupleGamegraph : Gamegraph.{0} :=
  (nimTupleRulegraph 2).subgamegraph ![3, 2]

/-- The `2`-pile `{3, 2}` NIM gamegraph on size-`2` multisets. -/
def nim32MultisetGamegraph : Gamegraph.{0} :=
  (nimMultisetRulegraph 2).subgamegraph (nimTupleToMultiset 2 ![3, 2])

/-- The option- and source-preserving quotient map from `(3, 2)` NIM tuples to `{3, 2}` multisets.
-/
def nim32Map : nim32TupleGamegraph → nim32MultisetGamegraph :=
  (nimTupleToMultiset_isOptionPreserving 2).subgamegraphMap ![3, 2]

/-- `nim32Map` is option preserving, source preserving, surjective, and equates the nim-numbers
of `nim32TupleGamegraph` and `nim32MultisetGamegraph`. -/
theorem nim32Map_properties :
    IsOptionPreserving nim32TupleGamegraph.digraph nim32MultisetGamegraph.digraph nim32Map ∧
    IsSourcePreserving nim32TupleGamegraph nim32MultisetGamegraph nim32Map ∧
    Function.Surjective nim32Map ∧
    nim32TupleGamegraph.nimNumber = nim32MultisetGamegraph.nimNumber := by
  have hopt : IsOptionPreserving nim32TupleGamegraph.digraph
      nim32MultisetGamegraph.digraph nim32Map :=
    (nimTupleToMultiset_isOptionPreserving 2).subgamegraphMap_isOptionPreserving ![3, 2]
  have hsrc : IsSourcePreserving nim32TupleGamegraph nim32MultisetGamegraph nim32Map :=
    (nimTupleToMultiset_isOptionPreserving 2).subgamegraphMap_isSourcePreserving ![3, 2]
  exact ⟨hopt, hsrc, (isSourcePreserving_iff_surjective hopt).mp hsrc,
    (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving hopt hsrc).1⟩

end NimExamples

/-! ### 2. Wythoff `(1, 2)` to subtraction-at-most-2 -/

section WythoffExample

/-- Total stone count of an unordered pair of heaps `Sym2 ℕ`. -/
def wythoffSum : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b ↦ a + b, fun a b ↦ Nat.add_comm a b⟩

/-- Computation of `wythoffSum` on `s(a, b)`. -/
@[simp] theorem wythoffSum_mk (a b : ℕ) : wythoffSum s(a, b) = a + b := rfl

/-- Move digraph of Wythoff's game on unordered heap pairs `Sym2 ℕ`. -/
def wythoffDigraph : Digraph (Sym2 ℕ) where
  Adj s t := ∃ a b : ℕ, s = s(a, b) ∧
    ((∃ a' < a, t = s(a', b)) ∨
      (∃ k : ℕ, 0 < k ∧ k ≤ a ∧ k ≤ b ∧ t = s(a - k, b - k)))

/-- Wythoff's game rulegraph on `Sym2 ℕ`. -/
def wythoffRulegraph : Rulegraph.{0} where
  carrier := Sym2 ℕ
  digraph := wythoffDigraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := wythoffSum)
    fun {s t} ⟨a, b, hs, hmove⟩ ↦ by
      subst hs
      rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩
      · simp only [wythoffSum_mk]; omega
      · simp only [wythoffSum_mk]; omega

/-- Move digraph of the subtraction game taking `1` or `2` stones (`≤ 2`). -/
def subtractionLE2Digraph : Digraph ℕ where
  Adj n m := m < n ∧ n - m ≤ 2

/-- Rulegraph of the subtraction-at-most-2 game on `ℕ`. -/
def subtractionLE2Rulegraph : Rulegraph.{0} where
  carrier := ℕ
  digraph := subtractionLE2Digraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := id) fun {_ _} h ↦ h.1

/-- Wythoff's game starting from `s(1, 2)` (`5` positions). -/
def wythoff12Gamegraph : Gamegraph.{0} :=
  wythoffRulegraph.subgamegraph (s(1, 2) : Sym2 ℕ)

/-- Subtraction-at-most-2 game starting from `3` (`4` positions). -/
def subtraction3Gamegraph : Gamegraph.{0} :=
  subtractionLE2Rulegraph.subgamegraph (3 : ℕ)

private lemma wythoff12_adj_cases {s t : Sym2 ℕ}
    (hs : s = s(1, 2) ∨ s = s(1, 1) ∨ s = s(0, 2) ∨ s = s(0, 1) ∨ s = s(0, 0))
    (hst : wythoffDigraph.Adj s t) :
    (t = s(1, 1) ∨ t = s(0, 2) ∨ t = s(0, 1) ∨ t = s(0, 0)) ∧
      wythoffSum t < wythoffSum s ∧ wythoffSum s - wythoffSum t ≤ 2 := by
  rcases hst with ⟨a, b, hab, hmove⟩
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · have hpair : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
      simpa using hab.symm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩
      · have ha0 : a' = 0 := by omega
        subst ha0; exact ⟨.inr (.inl rfl), by simp, by simp⟩
      · have hk1 : k = 1 := by omega
        subst hk1; exact ⟨.inr (.inr (.inl rfl)), by simp, by simp⟩
    · rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩
      · have ha01 : a' = 0 ∨ a' = 1 := by omega
        rcases ha01 with rfl | rfl
        · exact ⟨.inr (.inr (.inl rfl)), by simp, by simp⟩
        · exact ⟨.inl rfl, by simp, by simp⟩
      · have hk1 : k = 1 := by omega
        subst hk1; exact ⟨.inr (.inr (.inl (by simp))), by simp, by simp⟩
  · have hpair : a = 1 ∧ b = 1 := by simpa [Sym2.eq_iff] using hab.symm
    rcases hpair with ⟨rfl, rfl⟩
    rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩
    · have ha0 : a' = 0 := by omega
      subst ha0; exact ⟨.inr (.inr (.inl rfl)), by simp, by simp⟩
    · have hk1 : k = 1 := by omega
      subst hk1; exact ⟨.inr (.inr (.inr rfl)), by simp, by simp⟩
  · have hpair : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
      simpa using hab.symm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩ <;> omega
    · rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩
      · have ha01 : a' = 0 ∨ a' = 1 := by omega
        rcases ha01 with rfl | rfl
        · exact ⟨.inr (.inr (.inr rfl)), by simp, by simp⟩
        · exact ⟨.inr (.inr (.inl (by simp))), by simp, by simp⟩
      · omega
  · have hpair : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
      simpa [Sym2.eq_iff] using hab.symm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩ <;> omega
    · rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩
      · have ha0 : a' = 0 := by omega
        subst ha0; exact ⟨.inr (.inr (.inr rfl)), by simp, by simp⟩
      · omega
  · have hpair : a = 0 ∧ b = 0 := by simpa [Sym2.eq_iff] using hab.symm
    rcases hpair with ⟨rfl, rfl⟩
    rcases hmove with ⟨a', ha', rfl⟩ | ⟨k, hk, hka, hkb, rfl⟩ <;> omega

private lemma wythoff12_mem_cases (p : wythoff12Gamegraph) :
    let s := Rulegraph.subgamegraphVal p
    s = s(1, 2) ∨ s = s(1, 1) ∨ s = s(0, 2) ∨ s = s(0, 1) ∨ s = s(0, 0) := by
  have hp : Relation.ReflTransGen wythoffDigraph.Adj s(1, 2) (Rulegraph.subgamegraphVal p) :=
    Rulegraph.subgamegraphProp p
  generalize hs : Rulegraph.subgamegraphVal p = x at hp ⊢
  clear hs p
  induction hp with
  | refl => exact .inl rfl
  | @tail b c _ hbc ih => exact .inr (wythoff12_adj_cases ih hbc).1

/-- The option- and source-preserving map `wythoff12Gamegraph → subtraction3Gamegraph` sending
`{a, b} ↦ a + b`. -/
def wythoff12Map (p : wythoff12Gamegraph) : subtraction3Gamegraph :=
  Rulegraph.subgamegraphMk (R := subtractionLE2Rulegraph) (p := (3 : ℕ))
    (wythoffSum (Rulegraph.subgamegraphVal p)) (by
      rcases wythoff12_mem_cases p with h | h | h | h | h <;> rw [h, wythoffSum_mk]
      · exact .refl
      · exact .single (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 3 2)
      · exact .single (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 3 2)
      · exact .single (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 3 1)
      · exact Relation.ReflTransGen.tail
          (.single (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 3 2))
          (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 2 0))

/-- `wythoff12Map` is option preserving and source preserving, equates
`wythoff12Gamegraph.nimNumber` and `subtraction3Gamegraph.nimNumber` at `0`, while `wythoffSum`
fails option preservation at `{1, 3}`. -/
theorem wythoff12Map_properties :
    IsOptionPreserving wythoff12Gamegraph.digraph subtraction3Gamegraph.digraph wythoff12Map ∧
    IsSourcePreserving wythoff12Gamegraph subtraction3Gamegraph wythoff12Map ∧
    wythoff12Gamegraph.nimNumber = 0 ∧
    subtraction3Gamegraph.nimNumber = 0 ∧
    ¬ IsOptionPreserving wythoffRulegraph.digraph subtractionLE2Rulegraph.digraph wythoffSum := by
  have hadjW : ∀ x y : wythoff12Gamegraph, wythoff12Gamegraph.digraph.Adj x y ↔
      wythoffDigraph.Adj (Rulegraph.subgamegraphVal x) (Rulegraph.subgamegraphVal y) :=
    fun x y ↦ Rulegraph.subgamegraph_adj_iff wythoffRulegraph (s(1, 2) : Sym2 ℕ) x y
  have hadjS : ∀ x y : subtraction3Gamegraph, subtraction3Gamegraph.digraph.Adj x y ↔
      subtractionLE2Digraph.Adj (Rulegraph.subgamegraphVal x)
        (Rulegraph.subgamegraphVal y) :=
    fun x y ↦ Rulegraph.subgamegraph_adj_iff subtractionLE2Rulegraph (3 : ℕ) x y
  have hopt : IsOptionPreserving wythoff12Gamegraph.digraph
      subtraction3Gamegraph.digraph wythoff12Map := by
    intro p; ext w
    change subtraction3Gamegraph.digraph.Adj (wythoff12Map p) w ↔
      ∃ q : wythoff12Gamegraph, wythoff12Gamegraph.digraph.Adj p q ∧ wythoff12Map q = w
    rw [hadjS]
    simp only [hadjW]
    have hp := wythoff12_mem_cases p
    change subtractionLE2Digraph.Adj (wythoffSum (Rulegraph.subgamegraphVal p))
        (Rulegraph.subgamegraphVal w) ↔
      ∃ q : wythoff12Gamegraph,
        wythoffDigraph.Adj (Rulegraph.subgamegraphVal p) (Rulegraph.subgamegraphVal q) ∧
        wythoff12Map q = w
    constructor
    · intro hsub
      let nw : ℕ := Rulegraph.subgamegraphVal w
      rcases hp with h | h | h | h | h <;> rw [h, wythoffSum_mk] at hsub
      · have h1' : nw < 3 := hsub.1
        have h2' : 3 - nw ≤ 2 := hsub.2
        have hw : nw = 1 ∨ nw = 2 := by omega
        rcases hw with hw1 | hw2
        · refine ⟨Rulegraph.subgamegraphMk s(0, 1) (.single
              ⟨1, 2, rfl, .inr ⟨1, by decide, by decide, by decide, rfl⟩⟩),
            ?_, ?_⟩
          · rw [h]; exact ⟨1, 2, rfl, .inr ⟨1, by decide, by decide, by decide, rfl⟩⟩
          · apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
            change wythoffSum s(0, 1) = nw; rw [hw1]; rfl
        · refine ⟨Rulegraph.subgamegraphMk s(1, 1) (.single
              ⟨2, 1, Sym2.eq_swap, .inl ⟨1, by decide, rfl⟩⟩),
            ?_, ?_⟩
          · rw [h]; exact ⟨2, 1, Sym2.eq_swap, .inl ⟨1, by decide, rfl⟩⟩
          · apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
            change wythoffSum s(1, 1) = nw; rw [hw2]; rfl
      · have h1' : nw < 2 := hsub.1
        have h2' : 2 - nw ≤ 2 := hsub.2
        have hw : nw = 0 ∨ nw = 1 := by omega
        rcases hw with hw0 | hw1
        · refine ⟨Rulegraph.subgamegraphMk s(0, 0) (by
              have h1 : wythoffDigraph.Adj s(1, 2) s(1, 1) :=
                ⟨2, 1, Sym2.eq_swap, .inl ⟨1, by decide, rfl⟩⟩
              have h2 : wythoffDigraph.Adj s(1, 1) s(0, 0) :=
                ⟨1, 1, rfl, .inr ⟨1, by decide, by decide, by decide, rfl⟩⟩
              exact Relation.ReflTransGen.tail (.single h1) h2),
            ?_, ?_⟩
          · rw [h]; exact ⟨1, 1, rfl, .inr ⟨1, by decide, by decide, by decide, rfl⟩⟩
          · apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
            change wythoffSum s(0, 0) = nw; rw [hw0]; rfl
        · refine ⟨Rulegraph.subgamegraphMk s(0, 1) (.single
              ⟨1, 2, rfl, .inr ⟨1, by decide, by decide, by decide, rfl⟩⟩),
            ?_, ?_⟩
          · rw [h]; exact ⟨1, 1, rfl, .inl ⟨0, by decide, rfl⟩⟩
          · apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
            change wythoffSum s(0, 1) = nw; rw [hw1]; rfl
      · have h1' : nw < 2 := hsub.1
        have h2' : 2 - nw ≤ 2 := hsub.2
        have hw : nw = 0 ∨ nw = 1 := by omega
        rcases hw with hw0 | hw1
        · refine ⟨Rulegraph.subgamegraphMk s(0, 0) (by
              have h1 : wythoffDigraph.Adj s(1, 2) s(0, 2) :=
                ⟨1, 2, rfl, .inl ⟨0, by decide, rfl⟩⟩
              have h2 : wythoffDigraph.Adj s(0, 2) s(0, 0) :=
                ⟨2, 0, Sym2.eq_swap, .inl ⟨0, by decide, rfl⟩⟩
              exact Relation.ReflTransGen.tail (.single h1) h2),
            ?_, ?_⟩
          · rw [h]; exact ⟨2, 0, Sym2.eq_swap, .inl ⟨0, by decide, rfl⟩⟩
          · apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
            change wythoffSum s(0, 0) = nw; rw [hw0]; rfl
        · refine ⟨Rulegraph.subgamegraphMk s(0, 1) (.single
              ⟨1, 2, rfl, .inr ⟨1, by decide, by decide, by decide, rfl⟩⟩),
            ?_, ?_⟩
          · rw [h]; exact ⟨2, 0, Sym2.eq_swap, .inl ⟨1, by decide, Sym2.eq_swap⟩⟩
          · apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
            change wythoffSum s(0, 1) = nw; rw [hw1]; rfl
      · have h1' : nw < 1 := hsub.1
        have hw0 : nw = 0 := by omega
        refine ⟨Rulegraph.subgamegraphMk s(0, 0) (by
            have h1 : wythoffDigraph.Adj s(1, 2) s(0, 1) :=
              ⟨1, 2, rfl, .inr ⟨1, by decide, by decide, by decide, rfl⟩⟩
            have h2 : wythoffDigraph.Adj s(0, 1) s(0, 0) :=
              ⟨1, 0, Sym2.eq_swap, .inl ⟨0, by decide, rfl⟩⟩
            exact Relation.ReflTransGen.tail (.single h1) h2),
          ?_, ?_⟩
        · rw [h]; exact ⟨1, 0, Sym2.eq_swap, .inl ⟨0, by decide, rfl⟩⟩
        · apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
          change wythoffSum s(0, 0) = nw; rw [hw0]; rfl
      · have h1' : nw < 0 := hsub.1; omega
    · rintro ⟨q, hpq, rfl⟩
      have hval := wythoff12_adj_cases hp hpq
      change subtractionLE2Digraph.Adj (wythoffSum (Rulegraph.subgamegraphVal p))
        (wythoffSum (Rulegraph.subgamegraphVal q))
      exact ⟨hval.2.1, hval.2.2⟩
  have hsrc : IsSourcePreserving wythoff12Gamegraph subtraction3Gamegraph wythoff12Map := by
    apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext; rfl
  have hnim3 : subtraction3Gamegraph.nimNumber = 0 := by
    have h0_prop : Relation.ReflTransGen subtractionLE2Rulegraph.digraph.Adj (3 : ℕ) (0 : ℕ) :=
      Relation.ReflTransGen.tail
        (.single (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 3 2))
        (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 2 0)
    have h1_prop : Relation.ReflTransGen subtractionLE2Rulegraph.digraph.Adj (3 : ℕ) (1 : ℕ) :=
      .single (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 3 1)
    have h2_prop : Relation.ReflTransGen subtractionLE2Rulegraph.digraph.Adj (3 : ℕ) (2 : ℕ) :=
      .single (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 3 2)
    let p0 : subtraction3Gamegraph := Rulegraph.subgamegraphMk (0 : ℕ) h0_prop
    let p1 : subtraction3Gamegraph := Rulegraph.subgamegraphMk (1 : ℕ) h1_prop
    let p2 : subtraction3Gamegraph := Rulegraph.subgamegraphMk (2 : ℕ) h2_prop
    have hs0 : subtraction3Gamegraph.toRulegraph.IsTerminal p0 := by
      intro q hq; rw [hadjS] at hq
      let nq : ℕ := Rulegraph.subgamegraphVal q
      have hlt : nq < 0 := hq.1; omega
    have h0 : subtraction3Gamegraph.toRulegraph.nimNumber p0 = 0 :=
      Rulegraph.nimNumber_eq_zero_of_isSink hs0
    have h1 : subtraction3Gamegraph.toRulegraph.nimNumber p1 = 1 :=
      Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ by
        rw [hadjS] at hq
        let nq : ℕ := Rulegraph.subgamegraphVal q
        have hlt : nq < 1 := hq.1
        have hq0 : nq = 0 := by omega
        have hqeq : q = p0 := (Rulegraph.subgamegraphEquiv _ _).injective (Subtype.ext hq0)
        rw [hqeq, h0]; exact zero_ne_one, fun c hc ↦ by
        rw [Order.lt_one_iff.mp hc]
        exact ⟨p0, (hadjS p1 p0).mpr (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 1 0), h0⟩⟩
    have h2 : subtraction3Gamegraph.toRulegraph.nimNumber p2 = 2 :=
      Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ by
        rw [hadjS] at hq
        let nq : ℕ := Rulegraph.subgamegraphVal q
        have hlt : nq < 2 := hq.1
        have hq01 : nq = 0 ∨ nq = 1 := by omega
        rcases hq01 with hq0 | hq1
        · have hqeq : q = p0 := (Rulegraph.subgamegraphEquiv _ _).injective (Subtype.ext hq0)
          rw [hqeq, h0]; exact fun h ↦ absurd (by exact_mod_cast h : (0 : ℕ) = 2) (by decide)
        · have hqeq : q = p1 := (Rulegraph.subgamegraphEquiv _ _).injective (Subtype.ext hq1)
          rw [hqeq, h1]; exact fun h ↦ absurd (by exact_mod_cast h : (1 : ℕ) = 2) (by decide),
        fun c hc ↦ by
        obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hc.le
        have hm : m < 2 := Nat.cast_lt.mp hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rw [Nat.lt_one_iff.mp hlt]
          exact ⟨p0, (hadjS p2 p0).mpr (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 2 0),
            h0⟩
        · exact ⟨p1, (hadjS p2 p1).mpr (⟨by decide, by decide⟩ : subtractionLE2Digraph.Adj 2 1),
            by simpa using h1⟩⟩
    have hstart : Rulegraph.subgamegraphVal subtraction3Gamegraph.start = (3 : ℕ) := rfl
    refine Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ ?_, fun _ hc ↦ ?_⟩
    · rw [hadjS, hstart] at hq
      let nq : ℕ := Rulegraph.subgamegraphVal q
      have h1' : nq < 3 := hq.1
      have h2' : 3 - nq ≤ 2 := hq.2
      have hq12 : nq = 1 ∨ nq = 2 := by omega
      rcases hq12 with hq1 | hq2
      · have hqeq : q = p1 := (Rulegraph.subgamegraphEquiv _ _).injective (Subtype.ext hq1)
        rw [hqeq, h1]; exact one_ne_zero
      · have hqeq : q = p2 := (Rulegraph.subgamegraphEquiv _ _).injective (Subtype.ext hq2)
        rw [hqeq, h2]; exact fun h ↦ absurd (by exact_mod_cast h : (2 : ℕ) = 0) (by decide)
    · exact (hc.not_ge zero_le).elim
  have hnim12 : wythoff12Gamegraph.nimNumber = 0 :=
    (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving hopt hsrc).1.trans hnim3
  exact ⟨hopt, hsrc, hnim12, hnim3, by
    intro h
    have h41 : wythoffDigraph.Adj s(1, 3) s(1, 0) :=
      ⟨3, 1, Sym2.eq_swap, .inl ⟨0, by decide, by simp⟩⟩
    have hnot : ¬ subtractionLE2Digraph.Adj (wythoffSum s(1, 3)) (wythoffSum s(1, 0)) := by
      simp only [wythoffSum_mk, subtractionLE2Digraph]; decide
    exact hnot (h.map_adj h41)⟩

/-- Sharpness of the `(1, 2)` Wythoff morphism: `wythoffSum` is not option preserving on
`wythoffRulegraph` (nor on the subgamegraph from `s(1, 3)`), since `s(1, 3)` has Wythoff option
`s(1, 0)` with sum `1`, while `4 - 1 = 3 > 2`. -/
theorem wythoff_sum_not_optionPreserving :
    ¬ IsOptionPreserving wythoffRulegraph.digraph subtractionLE2Rulegraph.digraph wythoffSum := by
  intro h
  have h41 : wythoffDigraph.Adj s(1, 3) s(1, 0) :=
    ⟨3, 1, Sym2.eq_swap, .inl ⟨0, by decide, by simp⟩⟩
  have hnot : ¬ subtractionLE2Digraph.Adj (wythoffSum s(1, 3)) (wythoffSum s(1, 0)) := by
    simp only [wythoffSum_mk, subtractionLE2Digraph]; decide
  exact hnot (h.map_adj h41)

end WythoffExample

/-! ### 3. Grundy's game from `{7}` -/

section GrundyExample

/-- Move digraph of Grundy's game on finite heap multisets `Multiset ℕ`: split one heap `x` into
two unequal positive heaps `a, b` with `a + b = x`. -/
def grundyDigraph : Digraph (Multiset ℕ) where
  Adj A B := ∃ x ∈ A, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = x ∧
    B = a ::ₘ b ::ₘ A.erase x

private lemma grundy_sq_sum_lt {A : Multiset ℕ} {x a b : ℕ} (hx : x ∈ A)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = x) :
    ((a ::ₘ b ::ₘ A.erase x).map (fun z ↦ z * z)).sum < (A.map (fun z ↦ z * z)).sum := by
  have hcons := Multiset.cons_erase hx
  have hsumA : (A.map (fun z ↦ z * z)).sum =
      x * x + ((A.erase x).map (fun z ↦ z * z)).sum := by
    conv_lhs => rw [← hcons, Multiset.map_cons, Multiset.sum_cons]
  have hsumB : ((a ::ₘ b ::ₘ A.erase x).map (fun z ↦ z * z)).sum =
      a * a + (b * b + ((A.erase x).map (fun z ↦ z * z)).sum) := by
    simp [Multiset.map_cons, Multiset.sum_cons]
  have hsq : a * a + b * b < x * x := by
    subst hab
    nlinarith
  omega

/-- Rulegraph of Grundy's game on `Multiset ℕ`. -/
def grundyRulegraph : Rulegraph.{0} where
  carrier := Multiset ℕ
  digraph := grundyDigraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure
    (f := fun A : Multiset ℕ ↦ (A.map (fun z ↦ z * z)).sum)
    fun {_ _} ⟨x, hx, a, b, ha, hb, _, hab, hB⟩ ↦ by
      rw [hB]; exact grundy_sq_sum_lt hx ha hb hab

/-- Reduced Grundy rulegraph on multisets whose heaps all have size `≥ 3` (`{A // ∀ x ∈ A, 3 ≤ x}`).
-/
def grundyFilteredDigraph : Digraph {A : Multiset ℕ // ∀ x ∈ A, 3 ≤ x} where
  Adj A B := ∃ x ∈ A.1, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = x ∧
    B.1 = (a ::ₘ b ::ₘ A.1.erase x).filter (3 ≤ ·)

private lemma multiset_filter_sq_sum_le (p : ℕ → Prop) [DecidablePred p] (M : Multiset ℕ) :
    ((M.filter p).map (fun z ↦ z * z)).sum ≤ (M.map (fun z ↦ z * z)).sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons x M ih =>
    by_cases hx : p x
    · rw [Multiset.filter_cons_of_pos M hx, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_cons, Multiset.sum_cons]
      omega
    · rw [Multiset.filter_cons_of_neg M hx, Multiset.map_cons, Multiset.sum_cons]
      omega

/-- Reduced Grundy rulegraph on heaps of size `≥ 3`. -/
def grundyFilteredRulegraph : Rulegraph.{0} where
  carrier := {A : Multiset ℕ // ∀ x ∈ A, 3 ≤ x}
  digraph := grundyFilteredDigraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure
    (f := fun A : {A : Multiset ℕ // ∀ x ∈ A, 3 ≤ x} ↦ (A.1.map (fun z ↦ z * z)).sum)
    fun {_ _} ⟨x, hx, a, b, ha, hb, _, hab, hB⟩ ↦ by
      rw [hB]
      exact lt_of_le_of_lt (multiset_filter_sq_sum_le _ _) (grundy_sq_sum_lt hx ha hb hab)

/-- Natural projection dropping inert heaps of size `1` and `2`. -/
def grundyFilterMap (A : Multiset ℕ) : {A : Multiset ℕ // ∀ x ∈ A, 3 ≤ x} :=
  ⟨A.filter (3 ≤ ·), fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩

private lemma multiset_erase_filter_ge3 {x : ℕ} (hx : 3 ≤ x) (A : Multiset ℕ) :
    (A.erase x).filter (3 ≤ ·) = (A.filter (3 ≤ ·)).erase x := by
  ext y
  rw [Multiset.count_filter]
  by_cases hy3 : 3 ≤ y
  · simp only [hy3, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx; simp [Multiset.count_erase_self, hx]
    · simp [Multiset.count_erase_of_ne hyx, hy3]
  · simp only [hy3, ↓reduceIte]
    have hnot : ¬ (3 ≤ y) := hy3
    symm
    rw [Multiset.count_eq_zero]
    intro hy
    exact hnot (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy)).2

/-- Dropping heaps of size `< 3` is globally option preserving on `grundyRulegraph`. -/
theorem grundyFilterMap_isOptionPreserving :
    IsOptionPreserving grundyRulegraph.digraph grundyFilteredRulegraph.digraph grundyFilterMap := by
  intro (A : Multiset ℕ); ext B'
  change (∃ x ∈ A.filter (3 ≤ ·), ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = x ∧
      B'.1 = (a ::ₘ b ::ₘ (A.filter (3 ≤ ·)).erase x).filter (3 ≤ ·)) ↔
    ∃ B : Multiset ℕ, (∃ x ∈ A, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = x ∧
      B = a ::ₘ b ::ₘ A.erase x) ∧ grundyFilterMap B = B'
  constructor
  · rintro ⟨x, hx, a, b, ha, hb, hne, hab, hB'⟩
    have hxA : x ∈ A := (Multiset.mem_filter.mp hx).1
    have hx3 : 3 ≤ x := (Multiset.mem_filter.mp hx).2
    refine ⟨a ::ₘ b ::ₘ A.erase x, ⟨x, hxA, a, b, ha, hb, hne, hab, rfl⟩, Subtype.ext ?_⟩
    change (a ::ₘ b ::ₘ A.erase x).filter (3 ≤ ·) = B'.1
    rw [hB']
    ext y
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hy3 : 3 ≤ y
    · simp only [hy3, ↓reduceIte]
      have hcount := congrArg (Multiset.count y) (multiset_erase_filter_ge3 hx3 A)
      simp only [Multiset.count_filter, hy3, ↓reduceIte] at hcount
      simp only [Multiset.count_cons, hcount]
    · simp only [hy3, ↓reduceIte]
  · rintro ⟨B, ⟨x, hxA, a, b, ha, hb, hne, hab, rfl⟩, rfl⟩
    have hx3 : 3 ≤ x := by omega
    refine ⟨x, Multiset.mem_filter.mpr ⟨hxA, hx3⟩, a, b, ha, hb, hne, hab, ?_⟩
    change (a ::ₘ b ::ₘ A.erase x).filter (3 ≤ ·) =
      (a ::ₘ b ::ₘ (A.filter (3 ≤ ·)).erase x).filter (3 ≤ ·)
    ext y
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hy3 : 3 ≤ y
    · simp only [hy3, ↓reduceIte]
      have hcount := congrArg (Multiset.count y) (multiset_erase_filter_ge3 hx3 A)
      simp only [Multiset.count_filter, hy3, ↓reduceIte] at hcount
      simp only [Multiset.count_cons, hcount]
    · simp only [hy3, ↓reduceIte]

/-- Grundy's game starting from a single heap `{7}`. -/
def grundy7Gamegraph : Gamegraph.{0} :=
  grundyRulegraph.subgamegraph ({7} : Multiset ℕ)

/-- Reduced Grundy gamegraph from `{7}` with heaps `< 3` dropped (`8` vertices). -/
def grundy7ReducedGamegraph : Gamegraph.{0} :=
  grundyFilteredRulegraph.subgamegraph (⟨{7}, by simp⟩ : {A : Multiset ℕ // ∀ x ∈ A, 3 ≤ x})

/-- The natural option- and source-preserving map `α : grundy7Gamegraph → grundy7ReducedGamegraph`.
-/
def grundy7Alpha : grundy7Gamegraph → grundy7ReducedGamegraph :=
  grundyFilterMap_isOptionPreserving.subgamegraphMap ({7} : Multiset ℕ)

/-- Digraph for the `7`-vertex further quotient `K` of `grundy7ReducedGamegraph`. -/
def grundy7QuotientDigraph : Digraph (Fin 7) where
  Adj u v := (u = 6 ∧ (v = 5 ∨ v = 4 ∨ v = 3)) ∨ (u = 5 ∧ (v = 4 ∨ v = 2)) ∨
    (u = 4 ∧ (v = 2 ∨ v = 1)) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- The `7`-vertex quotient gamegraph `K` of Grundy's game from `{7}` (`6` is `{7}`, `2` merges
`{4}` and `{3, 3}`). -/
def grundy7QuotientGamegraph : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := Fin 7
      digraph := grundy7QuotientDigraph
      wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide }
    6
    (fun u hu ↦ by
      rcases hu with ⟨_, h | h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        cases h)
    (fun s hs ↦ by
      fin_cases s
      · exact (hs 1 (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))).elim
      · exact (hs 2 (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))).elim
      · exact (hs 3 (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))).elim
      · exact (hs 6 (.inl ⟨rfl, .inr (.inr rfl)⟩)).elim
      · exact (hs 6 (.inl ⟨rfl, .inr (.inl rfl)⟩)).elim
      · exact (hs 6 (.inl ⟨rfl, .inl rfl⟩)).elim
      · rfl)

private lemma multiset_filter_singleton_ge3 {x : ℕ} (hx : 3 ≤ x) :
    ({x} : Multiset ℕ).filter (3 ≤ ·) = {x} := by
  rw [← Multiset.cons_zero, Multiset.filter_cons_of_pos _ hx, Multiset.filter_zero]

private lemma filter_pair_pos_neg {a b : ℕ} (ha : 3 ≤ a) (hb : ¬ 3 ≤ b) :
    (a ::ₘ b ::ₘ 0).filter (3 ≤ ·) = {a} := by
  rw [Multiset.filter_cons_of_pos _ ha, Multiset.filter_cons_of_neg _ hb, Multiset.filter_zero]; rfl
private lemma filter_pair_neg_pos {a b : ℕ} (ha : ¬ 3 ≤ a) (hb : 3 ≤ b) :
    (a ::ₘ b ::ₘ 0).filter (3 ≤ ·) = {b} := by
  rw [Multiset.filter_cons_of_neg _ ha, Multiset.filter_cons_of_pos _ hb, Multiset.filter_zero]; rfl
private lemma filter_pair_neg_neg {a b : ℕ} (ha : ¬ 3 ≤ a) (hb : ¬ 3 ≤ b) :
    (a ::ₘ b ::ₘ 0).filter (3 ≤ ·) = 0 := by
  rw [Multiset.filter_cons_of_neg _ ha, Multiset.filter_cons_of_neg _ hb, Multiset.filter_zero]
private lemma filter_triple_pos_neg {a b c : ℕ} (ha : 3 ≤ a) (hb : ¬ 3 ≤ b) (hc : 3 ≤ c) :
    (a ::ₘ b ::ₘ {c}).filter (3 ≤ ·) = {a, c} := by
  rw [Multiset.filter_cons_of_pos _ ha, Multiset.filter_cons_of_neg _ hb,
    multiset_filter_singleton_ge3 hc]; rfl
private lemma filter_triple_neg_neg {a b c : ℕ} (ha : ¬ 3 ≤ a) (hb : ¬ 3 ≤ b) (hc : 3 ≤ c) :
    (a ::ₘ b ::ₘ {c}).filter (3 ≤ ·) = {c} := by
  rw [Multiset.filter_cons_of_neg _ ha, Multiset.filter_cons_of_neg _ hb,
    multiset_filter_singleton_ge3 hc]

private lemma grundy_filtered_step_cases {A B : {M : Multiset ℕ // ∀ x ∈ M, 3 ≤ x}}
    (hA : A.1 = {7} ∨ A.1 = {6} ∨ A.1 = {5} ∨ A.1 = {4, 3} ∨
      A.1 = {4} ∨ A.1 = {3, 3} ∨ A.1 = {3} ∨ A.1 = 0)
    (hAB : grundyFilteredDigraph.Adj A B) :
    (A.1 = {7} ∧ (B.1 = {6} ∨ B.1 = {5} ∨ B.1 = {4, 3})) ∨
    (A.1 = {6} ∧ (B.1 = {5} ∨ B.1 = {4})) ∨
    (A.1 = {5} ∧ (B.1 = {4} ∨ B.1 = {3})) ∨
    (A.1 = {4, 3} ∧ (B.1 = {4} ∨ B.1 = {3, 3})) ∨
    (A.1 = {4} ∧ B.1 = {3}) ∨
    (A.1 = {3, 3} ∧ B.1 = {3}) ∨
    (A.1 = {3} ∧ B.1 = 0) := by
  rcases hAB with ⟨x, hx, a, b, ha, hb, hne, hab, hB⟩
  rcases hA with h | h | h | h | h | h | h | h <;> rw [h] at hx hB
  · have hx7 : x = 7 := by simpa using hx
    subst hx7; rw [Multiset.erase_singleton] at hB
    have hsplit : (a = 6 ∧ b = 1) ∨ (a = 1 ∧ b = 6) ∨ (a = 5 ∧ b = 2) ∨
        (a = 2 ∧ b = 5) ∨ (a = 4 ∧ b = 3) ∨ (a = 3 ∧ b = 4) := by omega
    rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [filter_pair_pos_neg (by decide) (by decide)] at hB; exact .inl ⟨h, .inl hB⟩
    · rw [filter_pair_neg_pos (by decide) (by decide)] at hB; exact .inl ⟨h, .inl hB⟩
    · rw [filter_pair_pos_neg (by decide) (by decide)] at hB; exact .inl ⟨h, .inr (.inl hB)⟩
    · rw [filter_pair_neg_pos (by decide) (by decide)] at hB; exact .inl ⟨h, .inr (.inl hB)⟩
    · rw [Multiset.filter_cons_of_pos _ (by decide), Multiset.filter_cons_of_pos _ (by decide),
        Multiset.filter_zero] at hB
      exact .inl ⟨h, .inr (.inr hB)⟩
    · rw [Multiset.filter_cons_of_pos _ (by decide), Multiset.filter_cons_of_pos _ (by decide),
        Multiset.filter_zero] at hB
      exact .inl ⟨h, .inr (.inr (hB.trans (Multiset.cons_swap 3 4 0)))⟩
  · have hx6 : x = 6 := by simpa using hx
    subst hx6; rw [Multiset.erase_singleton] at hB
    have hsplit : (a = 5 ∧ b = 1) ∨ (a = 1 ∧ b = 5) ∨ (a = 4 ∧ b = 2) ∨ (a = 2 ∧ b = 4) := by
      omega
    rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [filter_pair_pos_neg (by decide) (by decide)] at hB; exact .inr (.inl ⟨h, .inl hB⟩)
    · rw [filter_pair_neg_pos (by decide) (by decide)] at hB; exact .inr (.inl ⟨h, .inl hB⟩)
    · rw [filter_pair_pos_neg (by decide) (by decide)] at hB; exact .inr (.inl ⟨h, .inr hB⟩)
    · rw [filter_pair_neg_pos (by decide) (by decide)] at hB; exact .inr (.inl ⟨h, .inr hB⟩)
  · have hx5 : x = 5 := by simpa using hx
    subst hx5; rw [Multiset.erase_singleton] at hB
    have hsplit : (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 4) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by
      omega
    rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [filter_pair_pos_neg (by decide) (by decide)] at hB
      exact .inr (.inr (.inl ⟨h, .inl hB⟩))
    · rw [filter_pair_neg_pos (by decide) (by decide)] at hB
      exact .inr (.inr (.inl ⟨h, .inl hB⟩))
    · rw [filter_pair_pos_neg (by decide) (by decide)] at hB
      exact .inr (.inr (.inl ⟨h, .inr hB⟩))
    · rw [filter_pair_neg_pos (by decide) (by decide)] at hB
      exact .inr (.inr (.inl ⟨h, .inr hB⟩))
  · have hx43 : x = 4 ∨ x = 3 := by simpa using hx
    rcases hx43 with rfl | rfl
    · have her : ({4, 3} : Multiset ℕ).erase 4 = {3} := by simp
      rw [her] at hB
      have hsplit : (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) := by omega
      rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [filter_triple_pos_neg (by decide) (by decide) (by decide)] at hB
        exact .inr (.inr (.inr (.inl ⟨h, .inr hB⟩)))
      · rw [Multiset.filter_cons_of_neg _ (by decide), Multiset.filter_cons_of_pos _ (by decide),
          multiset_filter_singleton_ge3 (by decide)] at hB
        exact .inr (.inr (.inr (.inl ⟨h, .inr hB⟩)))
    · have her : ({4, 3} : Multiset ℕ).erase 3 = {4} := by simp [Multiset.erase_cons_tail]
      rw [her] at hB
      have hsplit : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
      rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [filter_triple_neg_neg (by decide) (by decide) (by decide)] at hB
        exact .inr (.inr (.inr (.inl ⟨h, .inl hB⟩)))
  · have hx4 : x = 4 := by simpa using hx
    subst hx4; rw [Multiset.erase_singleton] at hB
    have hsplit : (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) := by omega
    rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [filter_pair_pos_neg (by decide) (by decide)] at hB
      exact .inr (.inr (.inr (.inr (.inl ⟨h, hB⟩))))
    · rw [filter_pair_neg_pos (by decide) (by decide)] at hB
      exact .inr (.inr (.inr (.inr (.inl ⟨h, hB⟩))))
  · have hx3 : x = 3 := by simpa using hx
    subst hx3
    have her : ({3, 3} : Multiset ℕ).erase 3 = {3} := by simp
    rw [her] at hB
    have hsplit : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
    rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [filter_triple_neg_neg (by decide) (by decide) (by decide)] at hB
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h, hB⟩)))))
  · have hx3 : x = 3 := by simpa using hx
    subst hx3; rw [Multiset.erase_singleton] at hB
    have hsplit : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
    rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [filter_pair_neg_neg (by decide) (by decide)] at hB
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h, hB⟩)))))
  · simp at hx

private lemma grundy7Reduced_mem_cases (p : grundy7ReducedGamegraph) :
    let A := (Rulegraph.subgamegraphVal p).1
    A = {7} ∨ A = {6} ∨ A = {5} ∨ A = {4, 3} ∨ A = {4} ∨ A = {3, 3} ∨ A = {3} ∨ A = 0 := by
  have hp := Rulegraph.subgamegraphProp p
  generalize hx : Rulegraph.subgamegraphVal p = X at hp ⊢
  clear hx p
  induction hp with
  | refl => exact .inl rfl
  | @tail b c _ hbc ih =>
    rcases grundy_filtered_step_cases ih hbc with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · rcases h with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inl h))))
    · rcases h with h | h
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · rcases h with h | h
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- The further quotient map `β : grundy7ReducedGamegraph → grundy7QuotientGamegraph` collapsing
`{4}` and `{3, 3}` to `2`, realized on the eight reachable multisets via `(A.sum, A.card)`. -/
def grundy7Beta (p : grundy7ReducedGamegraph) : Fin 7 :=
  let A := (Rulegraph.subgamegraphVal p).1
  match A.sum, A.card with
  | 7, 1 => 6 | 6, 1 => 5 | 5, 1 => 4 | 7, 2 => 3
  | 4, 1 => 2 | 6, 2 => 2 | 3, 1 => 1 | _, _ => 0

private lemma grundy7Beta_eq_of_val {p : grundy7ReducedGamegraph} {A : Multiset ℕ}
    (h : (Rulegraph.subgamegraphVal p).1 = A) :
    grundy7Beta p = match A.sum, A.card with
      | 7, 1 => 6 | 6, 1 => 5 | 5, 1 => 4 | 7, 2 => 3
      | 4, 1 => 2 | 6, 2 => 2 | 3, 1 => 1 | _, _ => 0 := by
  simp only [grundy7Beta, h]

private lemma grundy_filtered_mk_6 : grundyFilteredDigraph.Adj ⟨{7}, by simp⟩ ⟨{6}, by simp⟩ :=
  ⟨7, by simp, 6, 1, by decide, by decide, by decide, rfl, by simp⟩
private lemma grundy_filtered_mk_5 : grundyFilteredDigraph.Adj ⟨{7}, by simp⟩ ⟨{5}, by simp⟩ :=
  ⟨7, by simp, 5, 2, by decide, by decide, by decide, rfl, by simp⟩
private lemma grundy_filtered_mk_43 :
    grundyFilteredDigraph.Adj ⟨{7}, by simp⟩ ⟨{4, 3}, by simp⟩ :=
  ⟨7, by simp, 4, 3, by decide, by decide, by decide, rfl, by
    change ({4, 3} : Multiset ℕ) = (4 ::ₘ 3 ::ₘ ({7} : Multiset ℕ).erase 7).filter (3 ≤ ·)
    rw [Multiset.erase_singleton, Multiset.filter_cons_of_pos _ (by decide),
      Multiset.filter_cons_of_pos _ (by decide), Multiset.filter_zero]; rfl⟩
private lemma grundy_filtered_mk_65 : grundyFilteredDigraph.Adj ⟨{6}, by simp⟩ ⟨{5}, by simp⟩ :=
  ⟨6, by simp, 5, 1, by decide, by decide, by decide, rfl, by simp⟩
private lemma grundy_filtered_mk_64 : grundyFilteredDigraph.Adj ⟨{6}, by simp⟩ ⟨{4}, by simp⟩ :=
  ⟨6, by simp, 4, 2, by decide, by decide, by decide, rfl, by simp⟩
private lemma grundy_filtered_mk_54 : grundyFilteredDigraph.Adj ⟨{5}, by simp⟩ ⟨{4}, by simp⟩ :=
  ⟨5, by simp, 4, 1, by decide, by decide, by decide, rfl, by simp⟩
private lemma grundy_filtered_mk_53 : grundyFilteredDigraph.Adj ⟨{5}, by simp⟩ ⟨{3}, by simp⟩ :=
  ⟨5, by simp, 3, 2, by decide, by decide, by decide, rfl, by simp⟩
private lemma grundy_filtered_mk_434 :
    grundyFilteredDigraph.Adj ⟨{4, 3}, by simp⟩ ⟨{4}, by simp⟩ :=
  ⟨3, by simp, 2, 1, by decide, by decide, by decide, rfl, by
    change ({4} : Multiset ℕ) = (2 ::ₘ 1 ::ₘ ({4, 3} : Multiset ℕ).erase 3).filter (3 ≤ ·)
    have her : ({4, 3} : Multiset ℕ).erase 3 = {4} := by simp [Multiset.erase_cons_tail]
    rw [her, filter_triple_neg_neg (by decide) (by decide) (by decide)]⟩
private lemma grundy_filtered_mk_4333 :
    grundyFilteredDigraph.Adj ⟨{4, 3}, by simp⟩ ⟨{3, 3}, by simp⟩ :=
  ⟨4, by simp, 3, 1, by decide, by decide, by decide, rfl, by
    change ({3, 3} : Multiset ℕ) = (3 ::ₘ 1 ::ₘ ({4, 3} : Multiset ℕ).erase 4).filter (3 ≤ ·)
    have her : ({4, 3} : Multiset ℕ).erase 4 = {3} := by simp
    rw [her, filter_triple_pos_neg (by decide) (by decide) (by decide)]⟩
private lemma grundy_filtered_mk_430 :
    grundyFilteredDigraph.Adj ⟨{4}, by simp⟩ ⟨{3}, by simp⟩ :=
  ⟨4, by simp, 3, 1, by decide, by decide, by decide, rfl, by
    change ({3} : Multiset ℕ) = (3 ::ₘ 1 ::ₘ ({4} : Multiset ℕ).erase 4).filter (3 ≤ ·)
    rw [Multiset.erase_singleton, filter_pair_pos_neg (by decide) (by decide)]⟩
private lemma grundy_filtered_mk_333 :
    grundyFilteredDigraph.Adj ⟨{3, 3}, by simp⟩ ⟨{3}, by simp⟩ :=
  ⟨3, by simp, 2, 1, by decide, by decide, by decide, rfl, by
    change ({3} : Multiset ℕ) = (2 ::ₘ 1 ::ₘ ({3, 3} : Multiset ℕ).erase 3).filter (3 ≤ ·)
    have her : ({3, 3} : Multiset ℕ).erase 3 = {3} := by simp
    rw [her, filter_triple_neg_neg (by decide) (by decide) (by decide)]⟩
private lemma grundy_filtered_mk_30 :
    grundyFilteredDigraph.Adj ⟨{3}, by simp⟩ ⟨0, by simp⟩ :=
  ⟨3, by simp, 2, 1, by decide, by decide, by decide, rfl, by
    change (0 : Multiset ℕ) = (2 ::ₘ 1 ::ₘ ({3} : Multiset ℕ).erase 3).filter (3 ≤ ·)
    rw [Multiset.erase_singleton, filter_pair_neg_neg (by decide) (by decide)]⟩

/-- `grundy7Beta`, `grundy7Alpha`, and their composition `grundy7Beta ∘ grundy7Alpha` are option
and source preserving, and all three Grundy gamegraphs from `{7}` have nim-number `0`. -/
theorem grundy7_morphisms_and_nimNumber :
    IsOptionPreserving grundy7ReducedGamegraph.digraph grundy7QuotientGamegraph.digraph
      grundy7Beta ∧
    IsSourcePreserving grundy7ReducedGamegraph grundy7QuotientGamegraph grundy7Beta ∧
    IsOptionPreserving grundy7Gamegraph.digraph grundy7QuotientGamegraph.digraph
      (grundy7Beta ∘ grundy7Alpha) ∧
    IsSourcePreserving grundy7Gamegraph grundy7QuotientGamegraph (grundy7Beta ∘ grundy7Alpha) ∧
    grundy7QuotientGamegraph.nimNumber = 0 ∧
    grundy7ReducedGamegraph.nimNumber = 0 ∧
    grundy7Gamegraph.nimNumber = 0 := by
  have haOpt : IsOptionPreserving grundy7Gamegraph.digraph
      grundy7ReducedGamegraph.digraph grundy7Alpha :=
    grundyFilterMap_isOptionPreserving.subgamegraphMap_isOptionPreserving ({7} : Multiset ℕ)
  have haSrc : IsSourcePreserving grundy7Gamegraph grundy7ReducedGamegraph grundy7Alpha :=
    grundyFilterMap_isOptionPreserving.subgamegraphMap_isSourcePreserving ({7} : Multiset ℕ)
  let r7 : {A : Multiset ℕ // ∀ x ∈ A, 3 ≤ x} := ⟨{7}, by simp⟩
  have hadj : ∀ x y : grundy7ReducedGamegraph, grundy7ReducedGamegraph.digraph.Adj x y ↔
      grundyFilteredDigraph.Adj (Rulegraph.subgamegraphVal x) (Rulegraph.subgamegraphVal y) :=
    fun x y ↦ Rulegraph.subgamegraph_adj_iff grundyFilteredRulegraph r7 x y
  have hbOpt : IsOptionPreserving grundy7ReducedGamegraph.digraph
      grundy7QuotientGamegraph.digraph grundy7Beta := by
    intro p; ext (w : Fin 7)
    change grundy7QuotientDigraph.Adj (grundy7Beta p) w ↔
      ∃ q : grundy7ReducedGamegraph, grundy7ReducedGamegraph.digraph.Adj p q ∧ grundy7Beta q = w
    simp only [hadj]
    have hp := grundy7Reduced_mem_cases p
    constructor
    · intro hw
      rcases hp with h | h | h | h | h | h | h | h
      · have hpv : Rulegraph.subgamegraphVal p = ⟨{7}, by simp⟩ := Subtype.ext h
        rw [show grundy7Beta p = 6 by simp [grundy7Beta, h]] at hw
        rcases hw with ⟨-, rfl | rfl | rfl⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
        · exact ⟨Rulegraph.subgamegraphMk ⟨{6}, by simp⟩ (.single grundy_filtered_mk_6),
            by rw [hpv]; exact grundy_filtered_mk_6, grundy7Beta_eq_of_val (A := {6}) rfl⟩
        · exact ⟨Rulegraph.subgamegraphMk ⟨{5}, by simp⟩ (.single grundy_filtered_mk_5),
            by rw [hpv]; exact grundy_filtered_mk_5, grundy7Beta_eq_of_val (A := {5}) rfl⟩
        · exact ⟨Rulegraph.subgamegraphMk ⟨{4, 3}, by simp⟩ (.single grundy_filtered_mk_43),
            by rw [hpv]; exact grundy_filtered_mk_43, grundy7Beta_eq_of_val (A := {4, 3}) rfl⟩
        all_goals exact absurd ht (by decide)
      · have hpv : Rulegraph.subgamegraphVal p = ⟨{6}, by simp⟩ := Subtype.ext h
        rw [show grundy7Beta p = 5 by simp [grundy7Beta, h]] at hw
        rcases hw with ⟨ht, _⟩ | ⟨-, rfl | rfl⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
        · exact absurd ht (by decide)
        · exact ⟨Rulegraph.subgamegraphMk ⟨{5}, by simp⟩ (.single grundy_filtered_mk_5),
            by rw [hpv]; exact grundy_filtered_mk_65, grundy7Beta_eq_of_val (A := {5}) rfl⟩
        · exact ⟨Rulegraph.subgamegraphMk ⟨{4}, by simp⟩
            (.tail (.single grundy_filtered_mk_6) grundy_filtered_mk_64),
            by rw [hpv]; exact grundy_filtered_mk_64, grundy7Beta_eq_of_val (A := {4}) rfl⟩
        all_goals exact absurd ht (by decide)
      · have hpv : Rulegraph.subgamegraphVal p = ⟨{5}, by simp⟩ := Subtype.ext h
        rw [show grundy7Beta p = 4 by simp [grundy7Beta, h]] at hw
        rcases hw with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨-, rfl | rfl⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
        · exact absurd ht (by decide)
        · exact absurd ht (by decide)
        · exact ⟨Rulegraph.subgamegraphMk ⟨{4}, by simp⟩
            (.tail (.single grundy_filtered_mk_5) grundy_filtered_mk_54),
            by rw [hpv]; exact grundy_filtered_mk_54, grundy7Beta_eq_of_val (A := {4}) rfl⟩
        · exact ⟨Rulegraph.subgamegraphMk ⟨{3}, by simp⟩
            (.tail (.single grundy_filtered_mk_5) grundy_filtered_mk_53),
            by rw [hpv]; exact grundy_filtered_mk_53, grundy7Beta_eq_of_val (A := {3}) rfl⟩
        all_goals exact absurd ht (by decide)
      · have hpv : Rulegraph.subgamegraphVal p = ⟨{4, 3}, by simp⟩ := Subtype.ext h
        rw [show grundy7Beta p = 3 by simp [grundy7Beta, h]] at hw
        rcases hw with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨-, rfl⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
        · exact absurd ht (by decide)
        · exact absurd ht (by decide)
        · exact absurd ht (by decide)
        · exact ⟨Rulegraph.subgamegraphMk ⟨{4}, by simp⟩
            (.tail (.single grundy_filtered_mk_43) grundy_filtered_mk_434),
            by rw [hpv]; exact grundy_filtered_mk_434, grundy7Beta_eq_of_val (A := {4}) rfl⟩
        all_goals exact absurd ht (by decide)
      · have hpv : Rulegraph.subgamegraphVal p = ⟨{4}, by simp⟩ := Subtype.ext h
        rw [show grundy7Beta p = 2 by simp [grundy7Beta, h]] at hw
        rcases hw with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨-, rfl⟩ | ⟨ht, _⟩
        all_goals try exact absurd ht (by decide)
        exact ⟨Rulegraph.subgamegraphMk ⟨{3}, by simp⟩
          (.tail (.single grundy_filtered_mk_5) grundy_filtered_mk_53),
          by rw [hpv]; exact grundy_filtered_mk_430, grundy7Beta_eq_of_val (A := {3}) rfl⟩
      · have hpv : Rulegraph.subgamegraphVal p = ⟨{3, 3}, by simp⟩ := Subtype.ext h
        rw [show grundy7Beta p = 2 by simp [grundy7Beta, h]] at hw
        rcases hw with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨-, rfl⟩ | ⟨ht, _⟩
        all_goals try exact absurd ht (by decide)
        exact ⟨Rulegraph.subgamegraphMk ⟨{3}, by simp⟩
          (.tail (.single grundy_filtered_mk_5) grundy_filtered_mk_53),
          by rw [hpv]; exact grundy_filtered_mk_333, grundy7Beta_eq_of_val (A := {3}) rfl⟩
      · have hpv : Rulegraph.subgamegraphVal p = ⟨{3}, by simp⟩ := Subtype.ext h
        rw [show grundy7Beta p = 1 by simp [grundy7Beta, h]] at hw
        rcases hw with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨-, rfl⟩
        all_goals try exact absurd ht (by decide)
        exact ⟨Rulegraph.subgamegraphMk ⟨0, by simp⟩
          (.tail (.tail (.single grundy_filtered_mk_5) grundy_filtered_mk_53)
            grundy_filtered_mk_30),
          by rw [hpv]; exact grundy_filtered_mk_30, grundy7Beta_eq_of_val (A := 0) rfl⟩
      · rw [show grundy7Beta p = 0 by simp [grundy7Beta, h]] at hw
        rcases hw with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ <;>
          exact absurd ht (by decide)
    · rintro ⟨q, hpq, rfl⟩
      rcases grundy_filtered_step_cases hp hpq with
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [grundy7Beta, ha]
        rcases hb with hb | hb | hb <;> simp [hb, grundy7QuotientDigraph]
      · simp only [grundy7Beta, ha]; rcases hb with hb | hb <;> simp [hb, grundy7QuotientDigraph]
      · simp only [grundy7Beta, ha]; rcases hb with hb | hb <;> simp [hb, grundy7QuotientDigraph]
      · simp only [grundy7Beta, ha]; rcases hb with hb | hb <;> simp [hb, grundy7QuotientDigraph]
      · simp only [grundy7Beta, ha, hb, grundy7QuotientDigraph]; simp
      · simp only [grundy7Beta, ha, hb, grundy7QuotientDigraph]; simp
      · simp only [grundy7Beta, ha, hb, grundy7QuotientDigraph]; simp
  have hbSrc : IsSourcePreserving grundy7ReducedGamegraph grundy7QuotientGamegraph grundy7Beta := by
    have hstart : (Rulegraph.subgamegraphVal grundy7ReducedGamegraph.start).1 =
        ({7} : Multiset ℕ) := rfl
    change grundy7Beta grundy7ReducedGamegraph.start = (6 : Fin 7)
    simp [grundy7Beta, hstart]
  have habOpt := hbOpt.comp haOpt
  have habSrc := hbSrc.comp haSrc
  have hnimK : grundy7QuotientGamegraph.nimNumber = 0 := by
    have h0 : grundy7QuotientGamegraph.toRulegraph.nimNumber (0 : Fin 7) = 0 :=
      Rulegraph.nimNumber_eq_zero_of_isSink fun (q : Fin 7) hq ↦ by
        change grundy7QuotientDigraph.Adj 0 q at hq
        rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    have h1 : grundy7QuotientGamegraph.toRulegraph.nimNumber (1 : Fin 7) = 1 :=
      Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ by
        change grundy7QuotientDigraph.Adj 1 q at hq
        rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩
        all_goals try simp at h
        rw [h0]; exact zero_ne_one, fun c hc ↦ by
        rw [Order.lt_one_iff.mp hc]
        exact ⟨(0 : Fin 7), .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), h0⟩⟩
    have h2 : grundy7QuotientGamegraph.toRulegraph.nimNumber (2 : Fin 7) = 0 :=
      Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ by
        change grundy7QuotientDigraph.Adj 2 q at hq
        rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ | ⟨h, _⟩
        all_goals try simp at h
        rw [h1]; exact one_ne_zero, fun _ hc ↦ (hc.not_ge zero_le).elim⟩
    have h3 : grundy7QuotientGamegraph.toRulegraph.nimNumber (3 : Fin 7) = 1 :=
      Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ by
        change grundy7QuotientDigraph.Adj 3 q at hq
        rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try simp at h
        rw [h2]; exact zero_ne_one, fun c hc ↦ by
        rw [Order.lt_one_iff.mp hc]
        exact ⟨(2 : Fin 7), .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))), h2⟩⟩
    have h4 : grundy7QuotientGamegraph.toRulegraph.nimNumber (4 : Fin 7) = 2 :=
      Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ by
        change grundy7QuotientDigraph.Adj 4 q at hq
        rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try simp at h
        · rw [h2]; exact fun h' ↦ absurd (by exact_mod_cast h' : (0 : ℕ) = 2) (by decide)
        · rw [h1]; exact fun h' ↦ absurd (by exact_mod_cast h' : (1 : ℕ) = 2) (by decide),
        fun c hc ↦ by
        obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hc.le
        have hm : m < 2 := Nat.cast_lt.mp hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rw [Nat.lt_one_iff.mp hlt]
          exact ⟨(2 : Fin 7), .inr (.inr (.inl ⟨rfl, .inl rfl⟩)), h2⟩
        · exact ⟨(1 : Fin 7), .inr (.inr (.inl ⟨rfl, .inr rfl⟩)), by simpa using h1⟩⟩
    have h5 : grundy7QuotientGamegraph.toRulegraph.nimNumber (5 : Fin 7) = 1 :=
      Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ by
        change grundy7QuotientDigraph.Adj 5 q at hq
        rcases hq with ⟨h, _⟩ | ⟨-, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try simp at h
        · rw [h4]; exact fun h' ↦ absurd (by exact_mod_cast h' : (2 : ℕ) = 1) (by decide)
        · rw [h2]; exact zero_ne_one, fun c hc ↦ by
        rw [Order.lt_one_iff.mp hc]
        exact ⟨(2 : Fin 7), .inr (.inl ⟨rfl, .inr rfl⟩), h2⟩⟩
    change grundy7QuotientGamegraph.toRulegraph.nimNumber (6 : Fin 7) = 0
    refine Rulegraph.nimNumber_eq_iff.mpr ⟨fun q hq ↦ ?_, fun _ hc ↦ ?_⟩
    · change grundy7QuotientDigraph.Adj 6 q at hq
      rcases hq with ⟨-, rfl | rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals try simp at h
      · rw [h5]; exact one_ne_zero
      · rw [h4]; exact fun h' ↦ absurd (by exact_mod_cast h' : (2 : ℕ) = 0) (by decide)
      · rw [h3]; exact one_ne_zero
    · exact (hc.not_ge zero_le).elim
  have hnimH :=
    (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving hbOpt hbSrc).1.trans hnimK
  have hnimG :=
    (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving habOpt habSrc).1.trans hnimK
  exact ⟨hbOpt, hbSrc, habOpt, habSrc, hnimK, hnimH, hnimG⟩

end GrundyExample

/-! ### 4. Geodetic achievement on `Pₘ □ Pₙ` via the `3 × 3` unchosen matrix game -/

section GeodeticExample

/-- A vertex `w` lies on a geodesic (shortest path) between `u` and `v` in a simple graph `G`. -/
def isOnGeodesic {V : Type*} (G : SimpleGraph V) (u v w : V) : Prop :=
  G.edist u v ≠ ⊤ ∧ G.edist u w + G.edist w v = G.edist u v

/-- Closed geodesic interval `I[u, v]` in a simple graph `G`. -/
def geodeticInterval {V : Type*} (G : SimpleGraph V) (u v : V) : Set V :=
  {w : V | isOnGeodesic G u v w}

/-- Geodetic closure `I[S]` of a vertex set `S` in a simple graph `G`. -/
def geodeticClosure {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  ⋃ u ∈ S, ⋃ v ∈ S, geodeticInterval G u v

/-- The `m × n` grid graph `Pₘ □ Pₙ` on `Fin m × Fin n`. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n

private lemma pathGraph_walk_of_add {n k : ℕ} :
    ∀ (u v : Fin n), u.1 + k = v.1 →
      ∃ w : (SimpleGraph.pathGraph n).Walk u v, w.length = k := by
  induction k with
  | zero =>
    intro u v h; have : u = v := Fin.ext (by omega); subst this; exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro u v huv
    let u' : Fin n := ⟨u.1 + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph n).Adj u u' :=
      SimpleGraph.pathGraph_adj.mpr (.inl rfl)
    obtain ⟨w, hw⟩ := ih u' v (by dsimp only [u']; omega)
    exact ⟨.cons hadj w, by simp [hw]⟩

/-- Symmetric integer distance `(a - b) + (b - a)` on `ℕ`. -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

private lemma natDist_le_pathGraph_walk_length {n : ℕ} {u v : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk u v) : natDist u.1 v.1 ≤ w.length := by
  induction w with
  | nil => simp [natDist]
  | @cons a b c hab w ih =>
    have hstep := SimpleGraph.pathGraph_adj.mp hab
    have hd : natDist a.1 b.1 ≤ 1 := by simp only [natDist]; omega
    have htri : natDist a.1 c.1 ≤ natDist a.1 b.1 + natDist b.1 c.1 := by
      simp only [natDist]; omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Exact extended distance in the path graph `Pₙ`. -/
theorem edist_pathGraph {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).edist u v = (natDist u.1 v.1 : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rcases le_total u.1 v.1 with h | h
    · obtain ⟨w, hw⟩ := pathGraph_walk_of_add (k := v.1 - u.1) u v (by omega)
      have hdist : natDist u.1 v.1 = v.1 - u.1 := by simp only [natDist]; omega
      rw [hdist, ← hw]; exact w.edist_le
    · obtain ⟨w, hw⟩ := pathGraph_walk_of_add (k := u.1 - v.1) v u (by omega)
      have hdist : natDist u.1 v.1 = u.1 - v.1 := by simp only [natDist]; omega
      rw [hdist, SimpleGraph.edist_comm, ← hw]; exact w.edist_le
  · refine le_iInf fun w ↦ ?_
    exact_mod_cast natDist_le_pathGraph_walk_length w

/-- Exact Manhattan extended distance in the grid graph `Pₘ □ Pₙ`. -/
theorem edist_gridGraph {m n : ℕ} (u v : Fin m × Fin n) :
    (gridGraph m n).edist u v = (natDist u.1.1 v.1.1 + natDist u.2.1 v.2.1 : ℕ∞) := by
  simp only [gridGraph, SimpleGraph.edist_boxProd, edist_pathGraph]

/-- Exact characterization of the geodesic interval `I[u, v]` in `Pₘ □ Pₙ` as the coordinatewise
bounding box. -/
theorem mem_geodeticInterval_gridGraph_iff {m n : ℕ} {u v w : Fin m × Fin n} :
    w ∈ geodeticInterval (gridGraph m n) u v ↔
      (min u.1.1 v.1.1 ≤ w.1.1 ∧ w.1.1 ≤ max u.1.1 v.1.1) ∧
      (min u.2.1 v.2.1 ≤ w.2.1 ∧ w.2.1 ≤ max u.2.1 v.2.1) := by
  simp only [geodeticInterval, Set.mem_ofPred_eq, isOnGeodesic, edist_gridGraph]
  have hne : (↑(natDist u.1.1 v.1.1) + ↑(natDist u.2.1 v.2.1) : ℕ∞) ≠ ⊤ := by
    rw [← Nat.cast_add]; exact ENat.natCast_ne_top _
  simp only [hne, ne_eq, not_false_eq_true, true_and]
  have hcast :
      ((natDist u.1.1 w.1.1 : ℕ∞) + natDist u.2.1 w.2.1 +
          (natDist w.1.1 v.1.1 + natDist w.2.1 v.2.1) =
        natDist u.1.1 v.1.1 + natDist u.2.1 v.2.1) ↔
      (natDist u.1.1 w.1.1 + natDist u.2.1 w.2.1 +
          (natDist w.1.1 v.1.1 + natDist w.2.1 v.2.1) =
        natDist u.1.1 v.1.1 + natDist u.2.1 v.2.1) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj]
  rw [hcast]
  simp only [natDist]
  omega

/-- A vertex set `S` in `Pₘ □ Pₙ` has full geodetic closure iff it meets all four boundary edges
(`x = 0`, `x = m - 1`, `y = 0`, `y = n - 1`). -/
theorem geodeticClosure_gridGraph_eq_univ_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : Set (Fin m × Fin n)) :
    geodeticClosure (gridGraph m n) S = Set.univ ↔
      (∃ v ∈ S, v.1.1 = 0) ∧ (∃ v ∈ S, v.1.1 + 1 = m) ∧
      (∃ v ∈ S, v.2.1 = 0) ∧ (∃ v ∈ S, v.2.1 + 1 = n) := by
  constructor
  · intro hS
    have hmem : ∀ z : Fin m × Fin n, z ∈ geodeticClosure (gridGraph m n) S := by
      intro z; rw [hS]; trivial
    have h00 := hmem (⟨0, hm⟩, ⟨0, hn⟩)
    simp only [geodeticClosure, Set.mem_iUnion, exists_prop,
      mem_geodeticInterval_gridGraph_iff] at h00
    rcases h00 with ⟨u₁, hu₁, v₁, hv₁, hx00, hy00⟩
    have hmn := hmem (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
    simp only [geodeticClosure, Set.mem_iUnion, exists_prop,
      mem_geodeticInterval_gridGraph_iff] at hmn
    rcases hmn with ⟨u₂, hu₂, v₂, hv₂, hxmn, hymn⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : u₁.1.1 = 0 ∨ v₁.1.1 = 0 := by omega
      rcases h0 with h | h
      · exact ⟨u₁, hu₁, h⟩
      · exact ⟨v₁, hv₁, h⟩
    · have hm1 : u₂.1.1 + 1 = m ∨ v₂.1.1 + 1 = m := by omega
      rcases hm1 with h | h
      · exact ⟨u₂, hu₂, h⟩
      · exact ⟨v₂, hv₂, h⟩
    · have h0 : u₁.2.1 = 0 ∨ v₁.2.1 = 0 := by omega
      rcases h0 with h | h
      · exact ⟨u₁, hu₁, h⟩
      · exact ⟨v₁, hv₁, h⟩
    · have hn1 : u₂.2.1 + 1 = n ∨ v₂.2.1 + 1 = n := by omega
      rcases hn1 with h | h
      · exact ⟨u₂, hu₂, h⟩
      · exact ⟨v₂, hv₂, h⟩
  · rintro ⟨⟨L, hL, hLx⟩, ⟨R, hR, hRx⟩, ⟨B, hB, hBy⟩, ⟨T, hT, hTy⟩⟩
    ext ⟨x, y⟩
    simp only [Set.mem_univ, iff_true, geodeticClosure, Set.mem_iUnion, exists_prop,
      mem_geodeticInterval_gridGraph_iff]
    rcases le_total y.1 (max L.2.1 R.2.1) with hyle | hygt
    · rcases le_total (min L.2.1 R.2.1) y.1 with hyge | hylt
      · exact ⟨L, hL, R, hR, ⟨by omega, by omega⟩, ⟨hyge, hyle⟩⟩
      · rcases le_total x.1 B.1.1 with hxle | hxge
        · exact ⟨L, hL, B, hB, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · exact ⟨B, hB, R, hR, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rcases le_total x.1 T.1.1 with hxle | hxge
      · exact ⟨L, hL, T, hT, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · exact ⟨T, hT, R, hR, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Move digraph of the geodetic achievement game on a simple graph `G`. -/
def geodeticDigraph {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    Digraph (Finset V) where
  Adj S S' := geodeticClosure G (S : Set V) ≠ Set.univ ∧ ∃ v ∉ S, S' = insert v S

/-- Geodetic achievement rulegraph on a finite simple graph `G`. -/
def geodeticRulegraph {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Rulegraph.{0} where
  carrier := Finset V
  digraph := geodeticDigraph G
  wellFounded_flip := Digraph.wellFounded_flip_of_measure
    (f := fun S : Finset V ↦ Fintype.card V - S.card)
    fun {S S'} ⟨_, v, hv, hS'⟩ ↦ by
      subst hS'
      have hcard : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hv
      have hle : (insert v S).card ≤ Fintype.card V := Finset.card_le_univ _
      omega

/-- Geodetic achievement gamegraph starting from `∅` on a finite simple graph `G`. -/
def geodeticGamegraph {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Gamegraph.{0} :=
  (geodeticRulegraph G).subgamegraph (∅ : Finset V)

/-- Matrix row index (`0` = top `y = n - 1`, `1` = middle, `2` = bottom `y = 0`) for the `3 × 3`
grid region partition. -/
def geodeticRow (n : ℕ) (y : Fin n) : Fin 3 :=
  if y.1 + 1 = n then 0 else if y.1 = 0 then 2 else 1

/-- Matrix column index (`0` = left `x = 0`, `1` = middle, `2` = right `x = m - 1`) for the `3 × 3`
grid region partition. -/
def geodeticCol (m : ℕ) (x : Fin m) : Fin 3 :=
  if x.1 = 0 then 0 else if x.1 + 1 = m then 2 else 1

/-- The `3 × 3` region coordinates of a vertex `(x, y)` in `Fin m × Fin n`. -/
def geodeticRegion (m n : ℕ) (v : Fin m × Fin n) : Fin 3 × Fin 3 :=
  (geodeticRow n v.2, geodeticCol m v.1)

/-- Number of vertices of `Fin m × Fin n` in region `(i, j)`. -/
def geodeticCap (m n : ℕ) (i j : Fin 3) : ℕ :=
  (Finset.univ.filter fun v : Fin m × Fin n ↦ geodeticRegion m n v = (i, j)).card

/-- Number of unchosen vertices (outside `S`) in each of the nine grid regions. -/
def geodeticUnchosenMatrix (m n : ℕ) (S : Finset (Fin m × Fin n)) : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    (Finset.univ.filter fun v : Fin m × Fin n ↦ v ∉ S ∧ geodeticRegion m n v = (i, j)).card

/-- Each entry of `geodeticUnchosenMatrix m n S` is bounded by `geodeticCap m n i j`. -/
lemma geodeticUnchosen_le_cap (m n : ℕ) (S : Finset (Fin m × Fin n)) (i j : Fin 3) :
    geodeticUnchosenMatrix m n S i j ≤ geodeticCap m n i j := by
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.2

/-- Terminal condition for the `3 × 3` geodetic matrix game: each of the four border strips
(top row `0`, bottom row `2`, left column `0`, right column `2`) has strictly fewer unchosen
vertices than its capacity. -/
def isGeodeticMatrixTerminal (m n : ℕ) (M : Matrix (Fin 3) (Fin 3) ℕ) : Prop :=
  (∑ j : Fin 3, M 0 j < ∑ j : Fin 3, geodeticCap m n 0 j) ∧
  (∑ j : Fin 3, M 2 j < ∑ j : Fin 3, geodeticCap m n 2 j) ∧
  (∑ i : Fin 3, M i 0 < ∑ i : Fin 3, geodeticCap m n i 0) ∧
  (∑ i : Fin 3, M i 2 < ∑ i : Fin 3, geodeticCap m n i 2)

/-- Bounded `3 × 3` matrices of unchosen region counts for the `m × n` grid. -/
abbrev GeodeticMatrixPos (m n : ℕ) : Type :=
  {M : Matrix (Fin 3) (Fin 3) ℕ // ∀ i j : Fin 3, M i j ≤ geodeticCap m n i j}

/-- Move digraph of the `3 × 3` unchosen-count matrix game. -/
def geodeticMatrixDigraph (m n : ℕ) : Digraph (GeodeticMatrixPos m n) where
  Adj M M' := ¬ isGeodeticMatrixTerminal m n M.1 ∧
    ∃ i j : Fin 3, 0 < M.1 i j ∧ M'.1 i j + 1 = M.1 i j ∧
      ∀ i' j' : Fin 3, (i', j') ≠ (i, j) → M'.1 i' j' = M.1 i' j'

/-- Rulegraph of the `3 × 3` unchosen-count matrix game. -/
def geodeticMatrixRulegraph (m n : ℕ) : Rulegraph.{0} where
  carrier := GeodeticMatrixPos m n
  digraph := geodeticMatrixDigraph m n
  wellFounded_flip := Digraph.wellFounded_flip_of_measure
    (f := fun M : GeodeticMatrixPos m n ↦ ∑ i : Fin 3, ∑ j : Fin 3, M.1 i j)
    fun {M M'} ⟨_, i, j, _, hij, hrest⟩ ↦ by
      refine Finset.sum_lt_sum (fun i' _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · refine Finset.sum_le_sum fun j' _ ↦ ?_
        by_cases h : (i', j') = (i, j)
        · cases h; omega
        · exact (hrest i' j' h).le
      · refine Finset.sum_lt_sum (fun j' _ ↦ ?_) ⟨j, Finset.mem_univ j, by omega⟩
        by_cases h : j' = j
        · subst h; omega
        · exact (hrest i j' (by simp [h])).le

/-- Map from chosen vertex sets `Finset (Fin m × Fin n)` to bounded `3 × 3` matrices of unchosen
counts. -/
def geodeticMatrixMap (m n : ℕ) (S : Finset (Fin m × Fin n)) : GeodeticMatrixPos m n :=
  ⟨geodeticUnchosenMatrix m n S, geodeticUnchosen_le_cap m n S⟩

private lemma geodetic_sum_unchosen_row_lt_iff {m n : ℕ} (S : Finset (Fin m × Fin n))
    (i : Fin 3) :
    (∑ j : Fin 3, geodeticUnchosenMatrix m n S i j < ∑ j : Fin 3, geodeticCap m n i j) ↔
      ∃ v ∈ S, geodeticRow n v.2 = i := by
  have hle : ∀ j : Fin 3, geodeticUnchosenMatrix m n S i j ≤ geodeticCap m n i j :=
    geodeticUnchosen_le_cap m n S i
  have hlt_iff :
      (∑ j : Fin 3, geodeticUnchosenMatrix m n S i j < ∑ j : Fin 3, geodeticCap m n i j) ↔
        ∃ j : Fin 3, geodeticUnchosenMatrix m n S i j < geodeticCap m n i j := by
    constructor
    · intro hlt; by_contra hno; push Not at hno
      exact hlt.not_ge (Finset.sum_le_sum fun j _ ↦ hno j)
    · rintro ⟨j, hj⟩
      exact Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨j, Finset.mem_univ j, hj⟩
  rw [hlt_iff]
  constructor
  · rintro ⟨j, hj⟩
    by_contra hno; push Not at hno
    have heq : geodeticUnchosenMatrix m n S i j = geodeticCap m n i j := by
      simp only [geodeticUnchosenMatrix, geodeticCap, Matrix.of_apply]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, geodeticRegion, Prod.mk.injEq]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hr, hc⟩ ↦ ⟨fun hvS ↦ hno v hvS hr, hr, hc⟩⟩
    omega
  · rintro ⟨v, hvS, hvrow⟩
    refine ⟨geodeticCol m v.1, Finset.card_lt_card ⟨fun w hw ↦ ?_, ?_⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.2
    · intro hsub
      have hmem : v ∈ Finset.univ.filter fun w ↦
          w ∉ S ∧ geodeticRegion m n w = (i, geodeticCol m v.1) :=
        hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Prod.ext hvrow rfl⟩)
      exact (Finset.mem_filter.mp hmem).2.1 hvS

private lemma geodetic_sum_unchosen_col_lt_iff {m n : ℕ} (S : Finset (Fin m × Fin n))
    (j : Fin 3) :
    (∑ i : Fin 3, geodeticUnchosenMatrix m n S i j < ∑ i : Fin 3, geodeticCap m n i j) ↔
      ∃ v ∈ S, geodeticCol m v.1 = j := by
  have hle : ∀ i : Fin 3, geodeticUnchosenMatrix m n S i j ≤ geodeticCap m n i j :=
    fun i ↦ geodeticUnchosen_le_cap m n S i j
  have hlt_iff :
      (∑ i : Fin 3, geodeticUnchosenMatrix m n S i j < ∑ i : Fin 3, geodeticCap m n i j) ↔
        ∃ i : Fin 3, geodeticUnchosenMatrix m n S i j < geodeticCap m n i j := by
    constructor
    · intro hlt; by_contra hno; push Not at hno
      exact hlt.not_ge (Finset.sum_le_sum fun i _ ↦ hno i)
    · rintro ⟨i, hi⟩
      exact Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hi⟩
  rw [hlt_iff]
  constructor
  · rintro ⟨i, hi⟩
    by_contra hno; push Not at hno
    have heq : geodeticUnchosenMatrix m n S i j = geodeticCap m n i j := by
      simp only [geodeticUnchosenMatrix, geodeticCap, Matrix.of_apply]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, geodeticRegion, Prod.mk.injEq]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hr, hc⟩ ↦ ⟨fun hvS ↦ hno v hvS hc, hr, hc⟩⟩
    omega
  · rintro ⟨v, hvS, hvcol⟩
    refine ⟨geodeticRow n v.2, Finset.card_lt_card ⟨fun w hw ↦ ?_, ?_⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.2
    · intro hsub
      have hmem : v ∈ Finset.univ.filter fun w ↦
          w ∉ S ∧ geodeticRegion m n w = (geodeticRow n v.2, j) :=
        hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Prod.ext rfl hvcol⟩)
      exact (Finset.mem_filter.mp hmem).2.1 hvS

private lemma isGeodeticMatrixTerminal_iff_closure {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (S : Finset (Fin m × Fin n)) :
    isGeodeticMatrixTerminal m n (geodeticUnchosenMatrix m n S) ↔
      geodeticClosure (gridGraph m n) (S : Set (Fin m × Fin n)) = Set.univ := by
  have hr0 : ∀ y : Fin n, geodeticRow n y = 0 ↔ y.1 + 1 = n := fun y ↦ by
    simp only [geodeticRow]; split_ifs with h1 h2
    · simp [h1]
    · simp [h1]
    · simp [h1]
  have hr2 : ∀ y : Fin n, geodeticRow n y = 2 ↔ y.1 = 0 := fun y ↦ by
    simp only [geodeticRow]; split_ifs with h1 h2
    · simp only [Fin.reduceEq, false_iff]; omega
    · simp [h2]
    · simp [h2]
  have hc0 : ∀ x : Fin m, geodeticCol m x = 0 ↔ x.1 = 0 := fun x ↦ by
    simp only [geodeticCol]; split_ifs with h1 h2
    · simp [h1]
    · simp [h1]
    · simp [h1]
  have hc2 : ∀ x : Fin m, geodeticCol m x = 2 ↔ x.1 + 1 = m := fun x ↦ by
    simp only [geodeticCol]; split_ifs with h1 h2
    · simp only [Fin.reduceEq, false_iff]; omega
    · simp [h2]
    · simp [h2]
  rw [geodeticClosure_gridGraph_eq_univ_iff (by omega) (by omega), isGeodeticMatrixTerminal,
    geodetic_sum_unchosen_row_lt_iff, geodetic_sum_unchosen_row_lt_iff,
    geodetic_sum_unchosen_col_lt_iff, geodetic_sum_unchosen_col_lt_iff]
  simp only [hr0, hr2, hc0, hc2, Finset.mem_coe]
  exact ⟨fun ⟨ht, hb, hl, hr⟩ ↦ ⟨hl, hr, hb, ht⟩, fun ⟨hl, hr, hb, ht⟩ ↦ ⟨ht, hb, hl, hr⟩⟩

/-- For every `m ≥ 2` and `n ≥ 2`, the `3 × 3` unchosen-count map `geodeticMatrixMap m n` is option
preserving from the geodetic achievement rulegraph on `Pₘ □ Pₙ` to `geodeticMatrixRulegraph m n`.
-/
theorem geodeticMatrixMap_isOptionPreserving {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsOptionPreserving (geodeticRulegraph (gridGraph m n)).digraph
      (geodeticMatrixRulegraph m n).digraph (geodeticMatrixMap m n) := by
  intro (S : Finset (Fin m × Fin n)); ext M'
  change (¬ isGeodeticMatrixTerminal m n (geodeticUnchosenMatrix m n S) ∧
      ∃ i j : Fin 3, 0 < geodeticUnchosenMatrix m n S i j ∧
        M'.1 i j + 1 = geodeticUnchosenMatrix m n S i j ∧
        ∀ i' j', (i', j') ≠ (i, j) → M'.1 i' j' = geodeticUnchosenMatrix m n S i' j') ↔
    ∃ S' : Finset (Fin m × Fin n),
      (geodeticClosure (gridGraph m n) (S : Set (Fin m × Fin n)) ≠ Set.univ ∧
        ∃ v ∉ S, S' = insert v S) ∧ geodeticMatrixMap m n S' = M'
  have hdec : ∀ v : Fin m × Fin n, v ∉ S →
      geodeticUnchosenMatrix m n (insert v S)
        (geodeticRegion m n v).1 (geodeticRegion m n v).2 + 1 =
      geodeticUnchosenMatrix m n S (geodeticRegion m n v).1 (geodeticRegion m n v).2 ∧
      ∀ i' j', (i', j') ≠ geodeticRegion m n v →
        geodeticUnchosenMatrix m n (insert v S) i' j' = geodeticUnchosenMatrix m n S i' j' := by
    intro v hv
    refine ⟨?_, fun i' j' hne ↦ ?_⟩
    · simp only [geodeticUnchosenMatrix, Matrix.of_apply]
      have hset : (Finset.univ.filter fun w ↦
          w ∉ S ∧ geodeticRegion m n w = geodeticRegion m n v) =
          insert v (Finset.univ.filter fun w ↦
            w ∉ insert v S ∧ geodeticRegion m n w = geodeticRegion m n v) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and]
        by_cases hwv : w = v
        · subst hwv; simp [hv]
        · simp [hwv]
      have hv_not : v ∉ Finset.univ.filter fun w ↦
          w ∉ insert v S ∧ geodeticRegion m n w = geodeticRegion m n v := by simp
      rw [hset, Finset.card_insert_of_notMem hv_not]
    · simp only [geodeticUnchosenMatrix, Matrix.of_apply]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
      refine ⟨fun ⟨⟨_, hwS⟩, hreg⟩ ↦ ⟨hwS, hreg⟩, fun ⟨hwS, hreg⟩ ↦ ⟨⟨?_, hwS⟩, hreg⟩⟩
      rintro rfl; exact hne hreg.symm
  constructor
  · rintro ⟨hnt, i, j, hpos, hdec1, hrest⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    obtain ⟨hvS, hvreg⟩ := (Finset.mem_filter.mp hv).2
    refine ⟨insert v S, ⟨(isGeodeticMatrixTerminal_iff_closure hm hn S).not.mp hnt,
      v, hvS, rfl⟩, Subtype.ext (Matrix.ext fun i' j' ↦ ?_)⟩
    change geodeticUnchosenMatrix m n (insert v S) i' j' = M'.1 i' j'
    have ⟨hd, hr⟩ := hdec v hvS
    have hri : (geodeticRegion m n v).1 = i := congrArg Prod.fst hvreg
    have hrj : (geodeticRegion m n v).2 = j := congrArg Prod.snd hvreg
    rw [hri, hrj] at hd
    by_cases h : (i', j') = (i, j)
    · cases h; omega
    · rw [hr i' j' (by simpa [hvreg] using h), hrest i' j' h]
  · rintro ⟨S', ⟨hnc, v, hvS, rfl⟩, rfl⟩
    refine ⟨(isGeodeticMatrixTerminal_iff_closure hm hn S).not.mpr hnc,
      (geodeticRegion m n v).1, (geodeticRegion m n v).2,
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, rfl⟩⟩,
      (hdec v hvS).1, (hdec v hvS).2⟩

/-- The `3 × 3` matrix gamegraph starting at the full capacity matrix `geodeticMatrixMap m n ∅`. -/
def geodeticMatrixGamegraph (m n : ℕ) : Gamegraph.{0} :=
  (geodeticMatrixRulegraph m n).subgamegraph (geodeticMatrixMap m n ∅)

/-- The option- and source-preserving gamegraph map from geodetic achievement on `Pₘ □ Pₙ` to
the `3 × 3` matrix gamegraph. -/
def geodeticMatrixSubgamegraphMap {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    geodeticGamegraph (gridGraph m n) → geodeticMatrixGamegraph m n :=
  (geodeticMatrixMap_isOptionPreserving hm hn).subgamegraphMap (∅ : Finset (Fin m × Fin n))

/-- `geodeticMatrixSubgamegraphMap hm hn` is option preserving, source preserving, and equates the
nim-numbers of the `Pₘ □ Pₙ` geodetic achievement game and the `3 × 3` matrix game. -/
theorem geodeticMatrixSubgamegraphMap_properties {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsOptionPreserving (geodeticGamegraph (gridGraph m n)).digraph
      (geodeticMatrixGamegraph m n).digraph (geodeticMatrixSubgamegraphMap hm hn) ∧
    IsSourcePreserving (geodeticGamegraph (gridGraph m n))
      (geodeticMatrixGamegraph m n) (geodeticMatrixSubgamegraphMap hm hn) ∧
    (geodeticGamegraph (gridGraph m n)).nimNumber = (geodeticMatrixGamegraph m n).nimNumber := by
  have hopt := (geodeticMatrixMap_isOptionPreserving hm hn).subgamegraphMap_isOptionPreserving
    (∅ : Finset (Fin m × Fin n))
  have hsrc := (geodeticMatrixMap_isOptionPreserving hm hn).subgamegraphMap_isSourcePreserving
    (∅ : Finset (Fin m × Fin n))
  exact ⟨hopt, hsrc, (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving hopt hsrc).1⟩

private lemma geodeticUnchosenMatrix_eval_eq {m n : ℕ} (S : Finset (Fin m × Fin n))
    (i j : Fin 3) :
    geodeticUnchosenMatrix m n S i j =
      (Finset.univ.filter fun v : Fin m × Fin n ↦
        v ∉ S ∧ geodeticRegion m n v = (i, j)).card := rfl

/-- Verification of the start, middle, and terminal stages of the `P₄ □ P₃` geodetic achievement
game and their `3 × 3` matrix images (`[![1,2,1], ![1,2,1], ![1,2,1]]`,
`[![1,1,1], ![0,1,1], ![1,2,1]]`, `[![1,1,1], ![0,1,1], ![1,0,0]]`). -/
theorem fig6_geodetic_checks :
    geodeticUnchosenMatrix 4 3 ∅ = Matrix.of ![![1, 2, 1], ![1, 2, 1], ![1, 2, 1]] ∧
    geodeticUnchosenMatrix 4 3 {(0, 1), (1, 1), (2, 2)} =
      Matrix.of ![![1, 1, 1], ![0, 1, 1], ![1, 2, 1]] ∧
    geodeticUnchosenMatrix 4 3 {(0, 1), (1, 1), (2, 2), (1, 0), (2, 0), (3, 0)} =
      Matrix.of ![![1, 1, 1], ![0, 1, 1], ![1, 0, 0]] ∧
    geodeticClosure (gridGraph 4 3)
      ({(0, 1), (1, 1), (2, 2), (1, 0), (2, 0), (3, 0)} : Finset (Fin 4 × Fin 3)) =
        Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; rw [geodeticUnchosenMatrix_eval_eq]; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; rw [geodeticUnchosenMatrix_eval_eq]; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; rw [geodeticUnchosenMatrix_eval_eq]; fin_cases i <;> fin_cases j <;> rfl
  · rw [geodeticClosure_gridGraph_eq_univ_iff (by decide) (by decide)]
    refine ⟨⟨(0, 1), ?_, rfl⟩, ⟨(3, 0), ?_, rfl⟩, ⟨(1, 0), ?_, rfl⟩, ⟨(2, 2), ?_, rfl⟩⟩ <;> simp

end GeodeticExample

end Papers.arxiv_2312_00650

