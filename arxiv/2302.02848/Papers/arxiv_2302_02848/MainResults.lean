module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Arianne Meijer - van de
   Griend, Veli Mäkinen, "From Bit-Parallelism to Quantum String Matching for Labelled Graphs",
   arXiv:2302.02848, https://arxiv.org/abs/2302.02848. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02848.Defs
public import Papers.arxiv_2302_02848.AmplitudeAmplification
public import Papers.arxiv_2302_02848.PlainText
public import Papers.arxiv_2302_02848.LevelDAG
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results for Quantum SMLG on Level DAGs (Theorems 2 & 3, Appendix A)

This module completes the formalization of `arXiv:2302.02848` by proving:

## Main results

- **Appendix A classical `$`-padding reduction** (`smlg_dollarPadding_reduction`,
  `card_dollarPadLabeled`, `main.tex:546`): equivalence between matching `P$...$` in the
  `$`-padded level DAG and matching `P` in `G`.
- **Refutations of Theorems 2 & 3 (`main.tex:518–532`)**:
  - `theorem_quantumSMLG_naiveGrover_refutation`: decoupled Grover diffusion acting solely on
    register `J` fails to amplify `R_{n - 1}` beyond `1 / 32` on `pathDAG1 32`.
  - `theorem_quantumSMLG_singlePass_refutation`: universal one-sided impossibility for any
    `(G, P)`-independent linear isometry `V` applied to Algorithm 2's single-pass state
    (`pathDAG0 32` vs. `pathDAG1 32`, `p ≤ 1 / 16`, `c`-trial success `< 1 - (7 / 8)^c`).
  - `theorem_quantumSMLG_singlePass_twoSided_refutation`: universal two-sided impossibility on
    `c = 6` tensor copies (`pathDAG0 (2^18)` vs. `pathDAG1 (2^18)`).
  - `theorem_quantumSMLG_uniformGuess_refutation`: refutation of uniform solution-count guessing
    (`main.tex:388–389`) on `pathDAG1 1024`.
- **Repaired Theorem 2** (`theorem_quantumSMLG_repaired_no_match`,
  `theorem_quantumSMLG_repaired_has_match`): genuine Brassard–Høyer–Mosca–Tapp amplitude
  amplification with BBHT random iteration count achieves zero false positives and success
  probability `≥ 1 - (3 / 4)^c > 1 - (7 / 8)^c` for every `c ≥ 1`.
- **Theorem 3** (`theorem_quantumSMLG_spaceComplexity`,
  `theorem_quantumSMLG_prepTimeComplexity`, `theorem_quantumSMLG_repairedTimeComplexity`):
  exact `O(|E| + |V|)` qubit complexity, `O(|E| + |V|)` single-pass preparation time, and
  multiplicative `O(c · (|E| + |V|) · √|P|)` repaired total Word-QRAM time.
- **Joint non-vacuity witness** (`smlg_nonvacuity`): concrete branching 5-vertex, 3-level
  diamond DAG over a 3-symbol alphabet with non-power-of-two pattern length `|P| = 3`.
-/

public section

namespace Papers.arxiv_2302_02848

open Finset

/-! ### Appendix A: Classical `$`-Padding Reduction (`main.tex:546`) -/

/-- Classical `$`-padding level-DAG construction (`main.tex:546`):
over `Option α` (`none` = `$`, `some a` = original symbol), attaches one `$` vertex at every
layer `1 ≤ l ≤ L + m` with edges from all original vertices of layer `l - 1` and from the
previous `$` vertex, forming a `Cslib.LayeredDigraph`. -/
def dollarPadLayered {α : Type*} (G : IndexedLevelDAG α) (m : ℕ) :
    Cslib.LayeredDigraph (Fin G.numVertices ⊕ Fin (G.numLevels + m)) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => G.toLayered.Adj a b
    | Sum.inl a, Sum.inr k => G.toLayered.layer a + 1 = k.val + 1
    | Sum.inr k₁, Sum.inr k₂ => k₁.val + 1 = k₂.val
    | Sum.inr _, Sum.inl _ => False
  layer
    | Sum.inl a => G.toLayered.layer a
    | Sum.inr k => k.val + 1
  layer_adj {u v} h := by
    match u, v, h with
    | Sum.inl _, Sum.inl _, h => exact G.toLayered.layer_adj h
    | Sum.inl _, Sum.inr _, h => exact h.symm
    | Sum.inr _, Sum.inr _, h => dsimp at h ⊢; omega
    | Sum.inr _, Sum.inl _, h => exact False.elim h

/-- Labeled `$`-padded level DAG over `Option α` (`none` = `$`, `some a` = original symbol). -/
def dollarPadLabeled {α : Type*} (G : IndexedLevelDAG α) (m : ℕ) :
    LabeledDigraph (Fin G.numVertices ⊕ Fin (G.numLevels + m)) (Option α) where
  Adj := (dollarPadLayered G m).Adj
  label
    | Sum.inl a => some (G.label a)
    | Sum.inr _ => none

/-- **Appendix A classical `$`-padding reduction (`main.tex:546`)**:
for any nonempty pattern `P` and any padding length `r ≤ m`, the padded pattern
`P.map some ++ List.replicate r none` occurs in `dollarPadLabeled G m` if and only if `P` occurs
in `G`. -/
theorem smlg_dollarPadding_reduction {α : Type*} (G : IndexedLevelDAG α) (P : List α)
    (hP : 0 < P.length) (m r : ℕ) (hrm : r ≤ m) :
    HasGraphMatch (dollarPadLabeled G m) (P.map some ++ List.replicate r none) ↔
      HasGraphMatch G.toLabeledDigraph P := by
  have hpath_inl : ∀ {u v : Fin G.numVertices ⊕ Fin (G.numLevels + m)}
      (p : (dollarPadLabeled G m).Path u v) (w : List α),
      p.word = w.map some →
      ∃ (a b : Fin G.numVertices) (q : G.toLabeledDigraph.Path a b),
        u = Sum.inl a ∧ v = Sum.inl b ∧ q.word = w := by
    intro u v p
    induction p with
    | nil =>
      intro w hw
      cases u with
      | inr k =>
        rw [LabeledDigraph.Path.word_nil] at hw
        cases w with
        | nil => simp at hw
        | cons x xs =>
          simp only [dollarPadLabeled, List.map_cons] at hw
          cases (List.cons.inj hw).1
      | inl a =>
        rw [LabeledDigraph.Path.word_nil] at hw
        cases w with
        | nil => simp at hw
        | cons x xs =>
          simp only [dollarPadLabeled, List.map_cons] at hw
          have ⟨hx, hxs⟩ := List.cons.inj hw
          have hxs' : xs = [] := List.map_eq_nil_iff.mp hxs.symm
          subst hxs'
          exact ⟨a, a, @Quiver.Path.nil _ (digraphQuiver G.toLabeledDigraph.toDigraph) a,
            rfl, rfl, by simp [Option.some.inj hx]⟩
    | cons p e ih =>
      intro w hw
      rw [LabeledDigraph.Path.word_cons] at hw
      cases w with
      | nil =>
        have hlen := congrArg List.length hw
        simp at hlen
      | cons x xs =>
        have hne : x :: xs ≠ [] := List.cons_ne_nil _ _
        have hw_split : (x :: xs) = (x :: xs).dropLast ++ [(x :: xs).getLast hne] :=
          (List.dropLast_append_getLast hne).symm
        rw [hw_split, List.map_append, List.map_singleton] at hw
        have hleft := List.append_inj_left' hw rfl
        have hright := List.append_inj_right' hw rfl
        obtain ⟨a, b, q, rfl, hb_eq, hq⟩ := ih _ hleft
        subst hb_eq
        rename_i c
        cases c with
        | inr k =>
          have hnone := (List.cons.inj hright).1
          simp [dollarPadLabeled] at hnone
        | inl c =>
          have hlbl : G.label c = (x :: xs).getLast hne :=
            Option.some.inj (List.cons.inj hright).1
          have hadj : G.toLabeledDigraph.Adj b c := e.down
          refine ⟨a, c,
            @Quiver.Path.cons _ (digraphQuiver G.toLabeledDigraph.toDigraph) a b c q ⟨hadj⟩,
            rfl, rfl, ?_⟩
          rw [LabeledDigraph.Path.word_cons, IndexedLevelDAG.toLabeledDigraph_label,
            hq, hlbl, ← hw_split]
  have hlift : ∀ {a b : Fin G.numVertices} (q : G.toLabeledDigraph.Path a b),
      ∃ p : (dollarPadLabeled G m).Path (Sum.inl a) (Sum.inl b), p.word = q.word.map some := by
    intro a b q
    induction q with
    | nil =>
      refine ⟨@Quiver.Path.nil _ (digraphQuiver (dollarPadLabeled G m).toDigraph) (Sum.inl a), ?_⟩
      rw [LabeledDigraph.Path.word_nil, LabeledDigraph.Path.word_nil]
      rfl
    | cons q e ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨@Quiver.Path.cons _ (digraphQuiver (dollarPadLabeled G m).toDigraph) _ _ _ p ⟨e.down⟩,
        ?_⟩
      rw [LabeledDigraph.Path.word_cons, LabeledDigraph.Path.word_cons, hp, List.map_append,
        List.map_singleton]
      rfl
  have hextend : ∀ (b : Fin G.numVertices) (k : ℕ) (hkm : k ≤ m),
      ∃ (v : Fin G.numVertices ⊕ Fin (G.numLevels + m))
        (p : (dollarPadLabeled G m).Path (Sum.inl b) v),
        p.word = some (G.label b) :: List.replicate k none ∧
        (k = 0 → v = Sum.inl b) ∧
        (∀ hk : 0 < k, v = Sum.inr ⟨G.toLayered.layer b + (k - 1),
          by have := G.layer_lt b; omega⟩) := by
    intro b k
    induction k with
    | zero =>
      intro _
      refine ⟨Sum.inl b,
        @Quiver.Path.nil _ (digraphQuiver (dollarPadLabeled G m).toDigraph) (Sum.inl b),
        ?_, fun _ ↦ rfl, fun h ↦ by omega⟩
      rw [LabeledDigraph.Path.word_nil]
      rfl
    | succ k ih =>
      intro hkm
      obtain ⟨v, p, hp, h0, hpos⟩ := ih (by omega)
      have hidx : G.toLayered.layer b + k < G.numLevels + m := by
        have := G.layer_lt b; omega
      let next : Fin (G.numLevels + m) := ⟨G.toLayered.layer b + k, hidx⟩
      have hadj : (dollarPadLabeled G m).Adj v (Sum.inr next) := by
        cases k with
        | zero =>
          rw [h0 rfl]
          change G.toLayered.layer b + 1 = next.val + 1
          simp [next]
        | succ k' =>
          rw [hpos (Nat.succ_pos k')]
          change G.toLayered.layer b + k' + 1 = next.val
          simp [next, Nat.add_assoc]
      refine ⟨Sum.inr next,
        @Quiver.Path.cons _ (digraphQuiver (dollarPadLabeled G m).toDigraph) _ _ _ p ⟨hadj⟩,
        ?_, fun h ↦ by omega, fun _ ↦ rfl⟩
      rw [LabeledDigraph.Path.word_cons, hp, List.replicate_succ', List.cons_append]
      rfl
  rw [hasGraphMatch_iff, hasGraphMatch_iff]
  constructor
  · have hstrip : ∀ (s : ℕ) {u v : Fin G.numVertices ⊕ Fin (G.numLevels + m)}
        (p : (dollarPadLabeled G m).Path u v),
        p.word = P.map some ++ List.replicate s none →
        ∃ (a b : Fin G.numVertices) (q : G.toLabeledDigraph.Path a b), q.word = P := by
      intro s
      induction s with
      | zero =>
        intro u v p hp
        simp only [List.replicate_zero, List.append_nil] at hp
        obtain ⟨a, b, q, _, _, hq⟩ := hpath_inl p P hp
        exact ⟨a, b, q, hq⟩
      | succ s ih =>
        intro u v p hp
        cases p with
        | nil =>
          have hlen := congrArg List.length hp
          simp only [LabeledDigraph.Path.word_nil, List.length_singleton, List.length_append,
            List.length_map, List.length_replicate] at hlen
          omega
        | cons p' e =>
          rw [LabeledDigraph.Path.word_cons, List.replicate_succ', ← List.append_assoc] at hp
          exact ih p' (List.append_inj_left' hp rfl)
    rintro ⟨v, hmatch⟩
    rw [hasGraphMatchEndingAt_iff] at hmatch
    obtain ⟨u, p, hp⟩ := hmatch
    obtain ⟨a, b, q, hq⟩ := hstrip r p hp
    exact ⟨b, (hasGraphMatchEndingAt_iff _ _ _).mpr ⟨a, q, hq⟩⟩
  · rintro ⟨b, hmatch⟩
    rw [hasGraphMatchEndingAt_iff] at hmatch
    obtain ⟨a, q, hq⟩ := hmatch
    obtain ⟨p₁, hp₁⟩ := hlift q
    obtain ⟨v, p₂, hp₂, _, _⟩ := hextend b r hrm
    refine ⟨v, (hasGraphMatchEndingAt_iff _ _ _).mpr ⟨Sum.inl a,
      @Quiver.Path.comp _ (digraphQuiver (dollarPadLabeled G m).toDigraph) _ _ _ p₁ p₂, ?_⟩⟩
    have hcomp_word : ∀ {x y z : Fin G.numVertices ⊕ Fin (G.numLevels + m)}
        (r₁ : (dollarPadLabeled G m).Path x y) (r₂ : (dollarPadLabeled G m).Path y z),
        LabeledDigraph.Path.word (G := dollarPadLabeled G m)
          (@Quiver.Path.comp _ (digraphQuiver (dollarPadLabeled G m).toDigraph) x y z r₁ r₂) =
          r₁.word ++ r₂.word.tail := by
      intro x y z r₁ r₂
      induction r₂ with
      | nil => simp
      | cons r₂ e ih =>
        change LabeledDigraph.Path.word (G := dollarPadLabeled G m)
          (@Quiver.Path.cons _ (digraphQuiver _) _ _ _
            (@Quiver.Path.comp _ (digraphQuiver _) _ _ _ r₁ r₂) e) = _
        rw [LabeledDigraph.Path.word_cons, ih, LabeledDigraph.Path.word_cons,
          List.tail_append_of_ne_nil (LabeledDigraph.Path.word_ne_nil r₂), List.append_assoc]
    rw [hcomp_word, hp₁, hq, hp₂, List.tail_cons]

/-- Vertex count of `dollarPadLabeled G m`: `|V| + L + m`. -/
theorem card_dollarPadLabeled {α : Type*} (G : IndexedLevelDAG α) (m : ℕ) :
    Fintype.card (Fin G.numVertices ⊕ Fin (G.numLevels + m)) =
      G.numVertices + G.numLevels + m := by
  simp [Nat.add_assoc]

/-! ### Counterexample Path Level-DAG Family for Theorems 2 & 3 -/

/-- Directed path level DAG `0 → 1 → ... → m - 1` with `m` vertices, `m` levels, and
arbitrary Boolean labeling `lbl`. -/
def pathLevelDAG (m : ℕ) (lbl : Fin m → Bool) : IndexedLevelDAG Bool where
  numVertices := m
  numLevels := m
  toLayered :=
    { Adj := fun u v ↦ u.val + 1 = v.val
      layer := fun v ↦ v.val
      layer_adj := fun h ↦ h.symm }
  label := lbl
  layer_lt v := v.isLt
  layer_mono h := h
  source_iff_layer_zero v := by
    constructor
    · intro hv u hu
      dsimp at hv hu
      omega
    · intro hall
      by_contra hv
      dsimp at hv
      exact hall ⟨v.val - 1, by omega⟩ (by dsimp; omega)
  decAdj u v := inferInstanceAs (Decidable (u.val + 1 = v.val))

@[simp] theorem pathLevelDAG_numVertices (m : ℕ) (lbl : Fin m → Bool) :
    (pathLevelDAG m lbl).numVertices = m := by
  rfl

/-- All-`false` directed path level DAG of length `m` (matches `List.replicate m false`). -/
def pathDAG1 (m : ℕ) : IndexedLevelDAG Bool :=
  pathLevelDAG m (fun _ ↦ false)

@[simp] theorem pathDAG1_numVertices (m : ℕ) : (pathDAG1 m).numVertices = m := by
  rfl

/-- Directed path level DAG of length `m` labeled `true` at source `0` and `false` elsewhere
(no match for `List.replicate m false`), sharing the exact topology and `inDeg` of `pathDAG1 m`. -/
abbrev pathDAG0 (m : ℕ) : IndexedLevelDAG Bool :=
  (pathDAG1 m).withLabel (fun v ↦ decide (v.val = 0))

/-- In any `IndexedLevelDAG` whose edges advance the vertex index by `1`, a path from `u` to `v`
has word length `v - u + 1` and starts with `G.label u`. -/
private theorem path_word_spec_of_adj_succ {α : Type*} (G : IndexedLevelDAG α)
    (hsucc : ∀ {a b : Fin G.numVertices}, G.toLayered.Adj a b → a.val + 1 = b.val)
    {u v : Fin G.numVertices} (p : G.toLabeledDigraph.Path u v) :
    u.val + p.word.length = v.val + 1 ∧
      p.word[0]'(List.length_pos_of_ne_nil (LabeledDigraph.Path.word_ne_nil p)) = G.label u := by
  induction p with
  | nil =>
    refine ⟨?_, ?_⟩
    · rw [LabeledDigraph.Path.word_nil, List.length_singleton]
    · simp only [LabeledDigraph.Path.word_nil, List.getElem_singleton]
      rfl
  | cons p e ih =>
    have hadj : _ + 1 = _ := hsucc e.down
    refine ⟨?_, ?_⟩
    · rw [LabeledDigraph.Path.word_cons, List.length_append, List.length_singleton]
      omega
    · have hlen := List.length_pos_of_ne_nil (LabeledDigraph.Path.word_ne_nil p)
      simp only [LabeledDigraph.Path.word_cons, List.getElem_append_left hlen]
      exact ih.2

/-- `pathDAG0 m` has no match for the all-`false` pattern `List.replicate m false` (`m : ℕ`). -/
theorem not_hasGraphMatch_pathDAG0 (m : ℕ) :
    ¬ HasGraphMatch (pathDAG0 m).toLabeledDigraph (List.replicate m false) := by
  rw [hasGraphMatch_iff]
  rintro ⟨v, hmatch⟩
  rw [hasGraphMatchEndingAt_iff] at hmatch
  obtain ⟨u, p, hp⟩ := hmatch
  have hspec := path_word_spec_of_adj_succ (pathDAG0 m) (fun h ↦ h) p
  have hlen : p.word.length = m := by rw [hp, List.length_replicate]
  have hvlt : v.val < m := v.isLt
  have hu0 : u.val = 0 := by omega
  have hpos : 0 < p.word.length := List.length_pos_of_ne_nil (LabeledDigraph.Path.word_ne_nil p)
  have hhead : p.word[0]'hpos = true := by
    rw [hspec.2]
    change decide (u.val = 0) = true
    simp [hu0]
  have hhead_false : p.word[0]'hpos = false := by
    simp [hp]
  rw [hhead] at hhead_false
  exact Bool.noConfusion hhead_false

/-- `pathDAG1 m` has a match for `List.replicate m false` (`m ≥ 1`). -/
theorem hasGraphMatch_pathDAG1 {m : ℕ} (hm : 0 < m) :
    HasGraphMatch (pathDAG1 m).toLabeledDigraph (List.replicate m false) := by
  have hV : (pathDAG1 m).numVertices = m := rfl
  have hprefix : ∀ (k : ℕ) (hk : k < (pathDAG1 m).numVertices),
      ∃ p : (pathDAG1 m).toLabeledDigraph.Path ⟨0, by omega⟩ ⟨k, hk⟩,
        p.word = List.replicate (k + 1) false := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨@Quiver.Path.nil _ (digraphQuiver (pathDAG1 m).toLabeledDigraph.toDigraph)
        ⟨0, by omega⟩, ?_⟩
      rw [LabeledDigraph.Path.word_nil]
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (pathDAG1 m).toLabeledDigraph.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := rfl
      refine ⟨@Quiver.Path.cons _ (digraphQuiver (pathDAG1 m).toLabeledDigraph.toDigraph)
        _ _ _ p ⟨hadj⟩, ?_⟩
      rw [LabeledDigraph.Path.word_cons, hp, List.replicate_succ' (n := k + 1)]
      rfl
  obtain ⟨p, hp⟩ := hprefix (m - 1) (by omega)
  rw [Nat.sub_add_cancel hm] at hp
  exact (hasGraphMatch_iff _ _).mpr
    ⟨⟨m - 1, by omega⟩, (hasGraphMatchEndingAt_iff _ _ _).mpr ⟨⟨0, by omega⟩, p, hp⟩⟩

/-- On `pathDAG1 m` (`m ≥ 2`), the final flag qubit `R_{m - 1}` is `true` in branch `j₀ : Fin m`
if and only if `j₀ = 0`. -/
theorem pathDAG1_finalBranch_flag_iff {m : ℕ} (hm : 2 ≤ m) (j₀ : Fin m) :
    (smlgFinalBranch (pathDAG1 m) (List.replicate m false) (by omega) j₀).regR
      ⟨(pathDAG1 m).numVertices - 1, by rw [pathDAG1_numVertices]; omega⟩ = true ↔
        j₀ = ⟨0, by omega⟩ := by
  have hV : (pathDAG1 m).numVertices = m := rfl
  have hVpos : 0 < (pathDAG1 m).numVertices := by omega
  have hP2 : 2 ≤ (List.replicate m false).length := by simp [hm]
  have hPN : (List.replicate m false).length ≤ m := by simp
  have hno0 : ∀ j : Fin m,
      (smlgFinalBranch (pathDAG0 m) (List.replicate m false) (by omega) j).regR
        ⟨(pathDAG0 m).numVertices - 1, by simpa using hVpos⟩ = false := by
    intro j
    rw [Bool.eq_false_iff]
    intro ht
    have hm0 := (smlg_final_flag_iff_hasMatch (pathDAG0 m) (List.replicate m false)
      (by omega) hVpos hP2 hPN).mp ⟨j, ht⟩
    exact not_hasGraphMatch_pathDAG0 m hm0
  have hagree : ∀ j : Fin m, j.val ≠ 0 →
      smlgFinalBranch (pathDAG0 m) (List.replicate m false) (by omega) j =
        smlgFinalBranch (pathDAG1 m) (List.replicate m false) (by omega) j := by
    intro j hj
    exact smlgFinalBranch_withLabel_eq_of_ne_zero (pathDAG1 m) (fun v ↦ decide (v.val = 0))
      (List.replicate m false) (by omega) hVpos (by simp; omega)
      (fun v hv ↦ by simpa [pathDAG1, pathLevelDAG] using hv) j hj
  have hne0_false : ∀ j : Fin m, j.val ≠ 0 →
      (smlgFinalBranch (pathDAG1 m) (List.replicate m false) (by omega) j).regR
        ⟨(pathDAG1 m).numVertices - 1, by omega⟩ = false := by
    intro j hj
    rw [← hagree j hj]
    exact hno0 j
  have h0_true : (smlgFinalBranch (pathDAG1 m) (List.replicate m false) (by omega : 0 < m)
      (⟨0, by omega⟩ : Fin m)).regR ⟨(pathDAG1 m).numVertices - 1, by omega⟩ = true := by
    obtain ⟨j, hj⟩ := (smlg_final_flag_iff_hasMatch (pathDAG1 m) (List.replicate m false)
      (by omega) hVpos hP2 hPN).mpr (hasGraphMatch_pathDAG1 (by omega))
    have hj0 : j.val = 0 := by
      by_contra hne
      have hf := hne0_false j hne
      rw [hf] at hj
      exact Bool.noConfusion hj
    have hjeq : j = (⟨0, by omega⟩ : Fin m) := Fin.ext hj0
    rwa [← hjeq]
  constructor
  · intro ht
    by_contra hne
    have hval : j₀.val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
    rw [hne0_false j₀ hval] at ht
    exact Bool.noConfusion ht
  · rintro rfl
    exact h0_true

/-- Exact squared Euclidean distance between Algorithm 2's prepared quantum states on `pathDAG1 m`
and `pathDAG0 m`: `‖ψ(pathDAG1 m) - ψ(pathDAG0 m)‖² = 2 / m` for every `m ≥ 2`. -/
theorem norm_sq_sub_smlgPrepState_pathDAG {m : ℕ} (hm : 2 ≤ m) :
    ‖smlgPrepState (pathDAG1 m) (List.replicate m false) (by omega : 0 < m) -
      smlgPrepState (pathDAG0 m) (List.replicate m false) (by omega : 0 < m)‖ ^ 2 =
      2 / (m : ℝ) := by
  have hV : (pathDAG1 m).numVertices = m := rfl
  have hVpos : 0 < (pathDAG1 m).numVertices := by omega
  have hP2 : 2 ≤ (List.replicate m false).length := by simp [hm]
  have hPN : (List.replicate m false).length ≤ m := by simp
  rw [smlgPrepState_eq_uniformBranchState, smlgPrepState_eq_uniformBranchState]
  refine norm_sq_sub_uniformBranchState_of_agree_except_one (j₀ := ⟨0, by omega⟩) ?_ ?_
  · intro j hj
    have hval : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
    exact (smlgFinalBranch_withLabel_eq_of_ne_zero (pathDAG1 m) (fun v ↦ decide (v.val = 0))
      (List.replicate m false) (by omega) hVpos (by simp; omega)
      (fun v hv ↦ by simpa [pathDAG1, pathLevelDAG] using hv) j hval).symm
  · intro heq
    have htrue := (pathDAG1_finalBranch_flag_iff hm ⟨0, by omega⟩).mpr rfl
    rw [heq] at htrue
    have hm0 := (smlg_final_flag_iff_hasMatch (pathDAG0 m) (List.replicate m false)
      (by omega) hVpos hP2 hPN).mp ⟨⟨0, by omega⟩, htrue⟩
    exact not_hasGraphMatch_pathDAG0 m hm0

/-! ### Case-2 Refutations of Theorems 2 & 3 (`main.tex:518–532`) -/

/-- Final flag predicate testing `R_{n - 1} = true` in an `SMLGConfig`. -/
def smlgMarked {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} (hn : 0 < n)
    (cfg : SMLGConfig n inDeg α N_sup) : Bool :=
  cfg.regR ⟨n - 1, by omega⟩

/-- Any `k`-iteration Grover loop whose diffusion operator acts solely on register `J` leaves the
measurement probability of `smlgMarked` strictly invariant on every `SMLGConfig` state. -/
private theorem measureProb_smlg_decoupled_grover_invariant {n : ℕ} {inDeg : Fin n → ℕ}
    {α : Type*} [Fintype α] {N_sup : ℕ} (hn : 0 < n)
    (U_J : EuclideanSpace ℂ (Fin N_sup) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N_sup))
    (ψ : EuclideanSpace ℂ (SMLGConfig n inDeg α N_sup)) (k : ℕ) :
    let e := SMLGConfig.splitRegJ n inDeg α N_sup
    let D : EuclideanSpace ℂ (SMLGConfig n inDeg α N_sup) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (SMLGConfig n inDeg α N_sup) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
        ((actOnFst U_J).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).symm)
    let marked := smlgMarked (n := n) (inDeg := inDeg) (α := α) (N_sup := N_sup) hn
    Cslib.Quantum.measureProb ((((phaseFlip marked).trans D)^[k]) ψ)
        (univ.filter fun cfg ↦ marked cfg = true) =
      Cslib.Quantum.measureProb ψ (univ.filter fun cfg ↦ marked cfg = true) := by
  intro e D marked
  classical
  have hD : ∀ φ : EuclideanSpace ℂ (SMLGConfig n inDeg α N_sup),
      Cslib.Quantum.measureProb (D φ) (univ.filter fun cfg ↦ marked cfg = true) =
        Cslib.Quantum.measureProb φ (univ.filter fun cfg ↦ marked cfg = true) := by
    intro φ
    have hmap : ∀ χ : EuclideanSpace ℂ (SMLGConfig n inDeg α N_sup),
        Cslib.Quantum.measureProb χ (univ.filter fun cfg ↦ marked cfg = true) =
          Cslib.Quantum.measureProb (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e χ)
            (univ.filter fun q ↦ q.2.2.2.2.2.2.2.2.1 ⟨n - 1, by omega⟩ = true) := by
      intro χ
      rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb]
      refine Finset.sum_nbij' (fun cfg ↦ e cfg) (fun q ↦ e.symm q) ?_ ?_ ?_ ?_ ?_
      · intro cfg hcfg
        simpa [e, SMLGConfig.splitRegJ_apply, marked, smlgMarked] using hcfg
      · intro q hq
        rcases q with ⟨j, i, c, m, a, b, v, v', r, r', ed⟩
        simpa [e, SMLGConfig.splitRegJ_symm_regR, marked, smlgMarked] using hq
      · intro cfg _; exact e.symm_apply_apply cfg
      · intro q _; exact e.apply_symm_apply q
      · intro cfg _
        simp [LinearIsometryEquiv.piLpCongrLeft]
    rw [hmap (D φ), hmap φ]
    have hcancel : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (D φ) =
        actOnFst U_J (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e φ) := by
      dsimp only [D]
      exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).apply_symm_apply _
    rw [hcancel]
    exact measureProb_actOnFst_snd_invariant U_J _
      (fun r : Fin (n + 1) × Option α × Bool × Bool × Bool ×
          (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) ×
          ((i : Fin n) → Fin (inDeg i) → Bool) ↦ r.2.2.2.2.2.2.2.1 ⟨n - 1, by omega⟩)
  exact measureProb_decoupled_grover_invariant marked D hD ψ k

/-- **Refutation of Algorithm 2's decoupled post-preparation Grover step (`main.tex:388, 518`)**:
on `pathDAG1 32` (`m = 32 = 2^5`, `P = 0^{32}`), any `k`-iteration Grover loop whose diffusion
operator acts solely on register `J` leaves the `R_{31} = true` measurement probability strictly
invariant at `1 / 32`, giving `c`-trial success probability `< 1 - (7 / 8)^c` for every `c ≥ 1`. -/
theorem theorem_quantumSMLG_naiveGrover_refutation
    (U_J : EuclideanSpace ℂ (Fin 32) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 32))
    (k : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    let G := pathDAG1 32
    let e := SMLGConfig.splitRegJ G.numVertices G.inDeg Bool 32
    let D : EuclideanSpace ℂ (SMLGConfig G.numVertices G.inDeg Bool 32) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (SMLGConfig G.numVertices G.inDeg Bool 32) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
        ((actOnFst U_J).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).symm)
    let marked := smlgMarked (n := G.numVertices) (inDeg := G.inDeg) (α := Bool) (N_sup := 32)
      (by rw [pathDAG1_numVertices]; decide)
    let ψ := smlgPrepState G (List.replicate 32 false) (by decide : 0 < 32)
    let p := Cslib.Quantum.measureProb
      ((((phaseFlip marked).trans D)^[k]) ψ)
      (univ.filter fun cfg ↦ marked cfg = true)
    p = 1 / 32 ∧ repeatedSuccessProb p c < 1 - (7 / 8 : ℝ) ^ c := by
  intro G e D marked ψ p
  have hp_eq : p = Cslib.Quantum.measureProb ψ (univ.filter fun cfg ↦ marked cfg = true) :=
    measureProb_smlg_decoupled_grover_invariant
      (n := G.numVertices) (inDeg := G.inDeg) (by rw [pathDAG1_numVertices]; decide) U_J ψ k
  have hp_val : p = 1 / 32 := by
    rw [hp_eq, show ψ = uniformBranchState (smlgFinalBranch G (List.replicate 32 false)
        (by decide : 0 < 32)) from smlgPrepState_eq_uniformBranchState _ _ _,
      measureProb_uniformBranchState (smlgFinalBranch_injective _ _ _)]
    have hfilt : (univ.filter fun j : Fin 32 ↦
        smlgFinalBranch G (List.replicate 32 false) (by decide : 0 < 32) j ∈
          univ.filter fun cfg ↦ marked cfg = true) = {⟨0, by decide⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, marked, smlgMarked]
      exact pathDAG1_finalBranch_flag_iff (by decide : 2 ≤ 32) j
    rw [hfilt, card_singleton]
    norm_num
  exact ⟨hp_val, repeatedSuccessProb_lt_one_sub_seven_eighths_pow hc (by rw [hp_val]; norm_num)⟩

/-- **Universal one-sided refutation of Theorems 2 & 3's single-pass architecture
(`main.tex:518–532`)**: for ANY `(G, P)`-independent post-preparation linear isometry `V` and ANY
accepting measurement set `S` returning `false` with probability `1` on `pathDAG0 32` (zero false
positives), the single-trial acceptance probability on `pathDAG1 32` is at most `1 / 16`, so `c`
independent trials succeed with probability `< 1 - (7 / 8)^c` for every `c ≥ 1`. -/
theorem theorem_quantumSMLG_singlePass_refutation {κ : Type*} [Fintype κ]
    (V : EuclideanSpace ℂ
        (SMLGConfig (pathDAG1 32).numVertices (pathDAG1 32).inDeg Bool 32) →ₗᵢ[ℂ]
      EuclideanSpace ℂ κ)
    (S : Finset κ)
    (hzero : Cslib.Quantum.measureProb
      (V (smlgPrepState (pathDAG0 32) (List.replicate 32 false) (by decide : 0 < 32))) S = 0)
    {c : ℕ} (hc : 1 ≤ c) :
    let p := Cslib.Quantum.measureProb
      (V (smlgPrepState (pathDAG1 32) (List.replicate 32 false) (by decide : 0 < 32))) S
    p ≤ 1 / 16 ∧ repeatedSuccessProb p c < 1 - (7 / 8 : ℝ) ^ c := by
  intro p
  have hle : p ≤ 1 / 16 := by
    have h1 := measureProb_le_norm_sq_sub_of_zero V
      (ψ₁ := smlgPrepState (pathDAG1 32) (List.replicate 32 false) (by decide : 0 < 32)) hzero
    rw [norm_sq_sub_smlgPrepState_pathDAG (by decide : 2 ≤ 32)] at h1
    linarith
  exact ⟨hle, repeatedSuccessProb_lt_one_sub_seven_eighths_pow hc (by linarith)⟩

/-- **Universal two-sided refutation of Theorems 2 & 3's single-pass architecture
(`main.tex:518–532`)**: even allowing arbitrary entangled post-processing `V` and two-sided error
on `c = 6` tensor copies of Algorithm 2's single-pass prepared state (`m = 2^18`), `V` cannot
simultaneously accept `pathDAG1 (2^18)` with probability `> 1 - (7 / 8)^6` and reject
`pathDAG0 (2^18)` with probability `> 1 - (7 / 8)^6`. -/
theorem theorem_quantumSMLG_singlePass_twoSided_refutation {κ : Type*} [Fintype κ]
    (V : EuclideanSpace ℂ
        (Fin 6 → SMLGConfig (pathDAG1 (2 ^ 18)).numVertices
          (pathDAG1 (2 ^ 18)).inDeg Bool (2 ^ 18)) →ₗᵢ[ℂ]
      EuclideanSpace ℂ κ)
    (S : Finset κ) :
    let ψ₀ := smlgPrepState (pathDAG0 (2 ^ 18)) (List.replicate (2 ^ 18) false)
      (by positivity : 0 < 2 ^ 18)
    let ψ₁ := smlgPrepState (pathDAG1 (2 ^ 18)) (List.replicate (2 ^ 18) false)
      (by positivity : 0 < 2 ^ 18)
    ¬ (1 - (7 / 8 : ℝ) ^ 6 < Cslib.Quantum.measureProb (V (tensorPow ψ₁ 6)) S ∧
        Cslib.Quantum.measureProb (V (tensorPow ψ₀ 6)) S < (7 / 8 : ℝ) ^ 6) := by
  intro ψ₀ ψ₁ ⟨hacc, hrej⟩
  have hn0 : ‖ψ₀‖ = 1 := by
    rw [show ψ₀ = uniformBranchState _ from smlgPrepState_eq_uniformBranchState _ _ _]
    exact norm_uniformBranchState (by positivity) (smlgFinalBranch_injective _ _ _)
  have hn1 : ‖ψ₁‖ = 1 := by
    rw [show ψ₁ = uniformBranchState _ from smlgPrepState_eq_uniformBranchState _ _ _]
    exact norm_uniformBranchState (by positivity) (smlgFinalBranch_injective _ _ _)
  have hgap := abs_measureProb_tensorPow_sub_le V hn0 hn1 S
  have hdist_sq : ‖ψ₁ - ψ₀‖ ^ 2 = 2 / ((2 ^ 18 : ℕ) : ℝ) :=
    norm_sq_sub_smlgPrepState_pathDAG (by norm_num : 2 ≤ 2 ^ 18)
  have hdist : ‖ψ₁ - ψ₀‖ ≤ 1 / 256 := by
    have hsq : ‖ψ₁ - ψ₀‖ ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by rw [hdist_sq]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have habs_le : Cslib.Quantum.measureProb (V (tensorPow ψ₁ 6)) S -
      Cslib.Quantum.measureProb (V (tensorPow ψ₀ 6)) S ≤ 12 / 256 := by
    have h1 := (abs_le.mp hgap).2
    norm_num at h1 ⊢
    linarith
  norm_num at hacc hrej habs_le
  linarith

/-- **Refutation of uniform solution-count guessing in Algorithm 2 (`main.tex:388–389`)**:
on `pathDAG1 1024` (`N = 1024 = 2^10`, unique marked branch `M = 1`), uniformly guessing the
solution count `K ∈ {1, ..., 1024}` and running `optimalGroverIters 1024 K` iterates achieves
single-trial success probability `< 1 / 8`, hence `< 1 - (7 / 8)^c` over `c ≥ 1` trials. -/
theorem theorem_quantumSMLG_uniformGuess_refutation {c : ℕ} (hc : 1 ≤ c) :
    (univ.filter fun j : Fin 1024 ↦
      (smlgFinalBranch (pathDAG1 1024) (List.replicate 1024 false) (by norm_num : 0 < 1024) j).regR
        ⟨(pathDAG1 1024).numVertices - 1, by rw [pathDAG1_numVertices]; norm_num⟩ = true).card = 1 ∧
    uniformSolutionGuessProb 1024 1 < 1 / 8 ∧
    repeatedSuccessProb (uniformSolutionGuessProb 1024 1) c < 1 - (7 / 8 : ℝ) ^ c := by
  have hcard : (univ.filter fun j : Fin 1024 ↦
      (smlgFinalBranch (pathDAG1 1024) (List.replicate 1024 false) (by norm_num : 0 < 1024) j).regR
        ⟨(pathDAG1 1024).numVertices - 1,
          by rw [pathDAG1_numVertices]; norm_num⟩ = true).card = 1 := by
    have hfilt : (univ.filter fun j : Fin 1024 ↦
        (smlgFinalBranch (pathDAG1 1024) (List.replicate 1024 false) (by norm_num) j).regR
          ⟨(pathDAG1 1024).numVertices - 1, by rw [pathDAG1_numVertices]; norm_num⟩ = true) =
        {⟨0, by norm_num⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact pathDAG1_finalBranch_flag_iff (by norm_num : 2 ≤ 1024) j
    rw [hfilt, card_singleton]
  exact ⟨hcard, uniformSolutionGuessProb_lt_one_eighth le_rfl,
    repeatedSuccessProb_lt_one_sub_seven_eighths_pow hc
      (uniformSolutionGuessProb_lt_one_eighth le_rfl)⟩

/-! ### Repaired Theorem 2: Genuine Amplitude Amplification + BBHT (`main.tex:518–526`) -/

/-- **Repaired Theorem 2 (No-match case)**: when `P` (`2 ≤ |P| ≤ N_sup`) does not match any path
in `G`, genuine Brassard–Høyer–Mosca–Tapp amplitude amplification (`reflectAbout (smlgPrepState …)`
composed with `phaseFlip (smlgMarked hV)`) with BBHT random iteration count returns `false` with
probability `1` (acceptance probability `0`) for every `c`. -/
theorem theorem_quantumSMLG_repaired_no_match {α : Type*} [Fintype α] [DecidableEq α]
    (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (hV : 0 < G.numVertices) (hP : 2 ≤ P.length) (hPN : P.length ≤ N_sup)
    (hnone : ¬ HasGraphMatch G.toLabeledDigraph P) (c : ℕ) :
    repeatedSuccessProb
      (bbhtSingleTrialProb (smlgPrepState G P (by omega : 0 < N_sup))
        (smlgMarked hV) (Nat.sqrt N_sup + 1)) c = 0 := by
  have hN : 0 < N_sup := by omega
  rw [smlgPrepState_eq_uniformBranchState,
    bbhtSingleTrialProb_eq_zero_of_none hN (smlgFinalBranch_injective G P hN)]
  · exact repeatedSuccessProb_zero c
  · intro j₀
    rw [smlgMarked, Bool.eq_false_iff]
    intro ht
    exact hnone ((smlg_final_flag_iff_hasMatch G P hN hV hP hPN).mp ⟨j₀, ht⟩)

/-- **Repaired Theorem 2 (Match case)**: when `P` (`2 ≤ |P| ≤ N_sup`) has at least one match in
`G` and `c ≥ 1`, `c` independent trials of genuine amplitude amplification with BBHT random
iteration count in `{0, ..., ⌊√N_sup⌋}` succeed with probability
`≥ 1 - (3 / 4)^c > 1 - (7 / 8)^c`. -/
theorem theorem_quantumSMLG_repaired_has_match {α : Type*} [Fintype α] [DecidableEq α]
    (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (hV : 0 < G.numVertices) (hP : 2 ≤ P.length) (hPN : P.length ≤ N_sup)
    (hex : HasGraphMatch G.toLabeledDigraph P) {c : ℕ} (hc : 1 ≤ c) :
    1 - (7 / 8 : ℝ) ^ c <
      repeatedSuccessProb
        (bbhtSingleTrialProb (smlgPrepState G P (by omega : 0 < N_sup))
          (smlgMarked hV) (Nat.sqrt N_sup + 1)) c := by
  have hN : 0 < N_sup := by omega
  rw [smlgPrepState_eq_uniformBranchState]
  refine bbhtRepeatedProb_gt_one_sub_seven_eighths_pow hN
    (smlgFinalBranch_injective G P hN) (smlgMarked hV) ?_ hc
  exact (smlg_final_flag_iff_hasMatch G P hN hV hP hPN).mpr hex

/-! ### Theorem 3: Space Complexity, Preparation Time, and Repaired Time (`main.tex:529–533`) -/

/-- Exact explicit qubit count of Algorithm 2 (excluding the three Word-QRAM index/character
registers `I, J, C`): `4 |V|` node qubits (`V_i, V'_i, R_i, R'_i`), `|E|` edge-OR qubits
(`E_{i, d}`), and `3` auxiliary qubits (`M, A, B`), matching `main.tex:298, 530`. -/
def smlgSpaceQubitCount {α : Type*} (G : IndexedLevelDAG α) : ℕ :=
  4 * G.numVertices + G.numEdges + 3

/-- **Theorem 3 (Space complexity, `main.tex:530`)**: Algorithm 2 uses exactly
`4 |V| + |E| + 3` explicit qubits (plus the 3 Word-QRAM registers `I, J, C`), i.e.,
`O(|E| + |V|)` space. -/
theorem theorem_quantumSMLG_spaceComplexity {α : Type*} (G : IndexedLevelDAG α) :
    smlgSpaceQubitCount G =
      4 * G.numVertices + (∑ v : Fin G.numVertices, G.inDeg v) + 3 := by
  rw [smlgSpaceQubitCount, G.numEdges_eq]

/-- Exact Word-QRAM operation count of one middle-loop node step (`smlgNodeStep`) on vertex `v`:
`ReadLabel` (1) + `ReadMatrix` (1) + edge-OR loop (`D_v`) + `OrWithA` (1) + `OperationTwo` (1) +
`OperationThree` (2) + `IncreaseI` (3) `= D_v + 9`. -/
def smlgNodeOpCount {α : Type*} (G : IndexedLevelDAG α) (v : Fin G.numVertices) : ℕ :=
  G.inDeg v + 9

/-- Exact Word-QRAM operation count of Algorithm 2's single-pass state preparation
(`main.tex:365–386`): Hadamard on `J` (1), `SourceNodesInit` (`2 + 6 |L_0|`), initial `IncreaseJ`
(5), and for each level `1 ≤ l < L`, `∑_{v ∈ L_l} (D_v + 9)` node ops plus `IncreaseJ` (5). -/
def smlgPrepOpCount {α : Type*} (G : IndexedLevelDAG α) : ℕ :=
  1 + (2 + 6 * (G.levelVertices 0).length) + 5 +
    ((List.range' 1 (G.numLevels - 1)).map fun l ↦
      ((G.levelVertices l).map (smlgNodeOpCount G)).sum + 5).sum

/-- **Theorem 3 (Single-pass preparation time, `main.tex:531–532`)**:
Algorithm 2's state-preparation circuit uses at most `9 |V| + |E| + 5 L + 8` Word-QRAM operations
(and at most `14 |V| + |E| + 8` when `L ≤ |V|`, e.g., when every level is nonempty), i.e.,
`O(|E| + |V|)`. -/
theorem theorem_quantumSMLG_prepTimeComplexity {α : Type*} (G : IndexedLevelDAG α) :
    smlgPrepOpCount G ≤ 9 * G.numVertices + G.numEdges + 5 * G.numLevels + 8 := by
  have hsum_all :
      ((List.range G.numLevels).map fun l ↦ ((G.levelVertices l).map (smlgNodeOpCount G)).sum).sum =
        G.numEdges + 9 * G.numVertices := by
    have hflat : ((List.range G.numLevels).flatMap G.levelVertices).map (smlgNodeOpCount G) =
        (List.finRange G.numVertices).map (smlgNodeOpCount G) := by
      rw [G.flatMap_levelVertices_eq_finRange]
    have hsum_flatMap : ∀ (xs : List ℕ) (f : ℕ → List ℕ),
        (xs.flatMap f).sum = (xs.map fun x ↦ (f x).sum).sum := by
      intro xs f
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih]
    have hlhs : ((List.range G.numLevels).map fun l ↦
        ((G.levelVertices l).map (smlgNodeOpCount G)).sum).sum =
        (((List.range G.numLevels).flatMap G.levelVertices).map (smlgNodeOpCount G)).sum := by
      rw [List.map_flatMap, hsum_flatMap]
    rw [hlhs, hflat]
    have hfin : ((List.finRange G.numVertices).map (smlgNodeOpCount G)).sum =
        ∑ v : Fin G.numVertices, smlgNodeOpCount G v := by
      rw [← Fin.sum_univ_def]
    rw [hfin]
    simp only [smlgNodeOpCount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm _ 9, G.numEdges_eq]
  have hsplit_sum :
      ((List.range' 1 (G.numLevels - 1)).map fun l ↦
          ((G.levelVertices l).map (smlgNodeOpCount G)).sum + 5).sum =
        ((List.range' 1 (G.numLevels - 1)).map fun l ↦
          ((G.levelVertices l).map (smlgNodeOpCount G)).sum).sum +
        5 * (G.numLevels - 1) := by
    have hgen : ∀ (xs : List ℕ) (f : ℕ → ℕ),
        (xs.map fun l ↦ f l + 5).sum = (xs.map f).sum + 5 * xs.length := by
      intro xs f
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
        omega
    simpa [List.length_range'] using hgen (List.range' 1 (G.numLevels - 1))
      (fun l ↦ ((G.levelVertices l).map (smlgNodeOpCount G)).sum)
  have h0_bound : 6 * (G.levelVertices 0).length +
      ((List.range' 1 (G.numLevels - 1)).map fun l ↦
        ((G.levelVertices l).map (smlgNodeOpCount G)).sum).sum ≤
      G.numEdges + 9 * G.numVertices := by
    cases hL : G.numLevels with
    | zero =>
      have hV0 : G.numVertices = 0 := by
        by_contra hne
        have := G.layer_lt ⟨0, by omega⟩
        omega
      have hl0 : (G.levelVertices 0).length = 0 := by
        rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
        intro v _
        exact absurd v.isLt (by omega)
      simp [hl0]
    | succ L' =>
      have hrange : List.range (L' + 1) = 0 :: List.range' 1 L' := by
        rw [List.range_eq_range', List.range'_succ]
      rw [hL, hrange, List.map_cons, List.sum_cons] at hsum_all
      have h0le : 6 * (G.levelVertices 0).length ≤
          ((G.levelVertices 0).map (smlgNodeOpCount G)).sum := by
        have hgen : ∀ (xs : List (Fin G.numVertices)),
            6 * xs.length ≤ (xs.map (smlgNodeOpCount G)).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons, smlgNodeOpCount]
            omega
        exact hgen (G.levelVertices 0)
      simp only [Nat.add_sub_cancel]
      omega
  rw [smlgPrepOpCount, hsplit_sum]
  omega

/-- Corollary of `theorem_quantumSMLG_prepTimeComplexity` when every level is nonempty
(`L ≤ |V|`): `smlgPrepOpCount G ≤ 14 |V| + |E| + 8`. -/
theorem theorem_quantumSMLG_prepTimeComplexity_nonemptyLevels {α : Type*} (G : IndexedLevelDAG α)
    (hne : ∀ l < G.numLevels, 0 < (G.levelVertices l).length) :
    smlgPrepOpCount G ≤ 14 * G.numVertices + G.numEdges + 8 := by
  have hLV : G.numLevels ≤ G.numVertices := by
    rw [← G.sum_levelVertices_length]
    have hgen : ∀ (k : ℕ), (∀ l < k, 0 < (G.levelVertices l).length) →
        k ≤ ((List.range k).map fun l ↦ (G.levelVertices l).length).sum := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        have h1 := ih fun l hl ↦ hk l (by omega)
        have h2 := hk k (by omega)
        omega
    exact hgen G.numLevels hne
  have hbase := theorem_quantumSMLG_prepTimeComplexity G
  omega

/-- Worst-case Word-QRAM operation count of `c` trials of repaired Algorithm 2 using genuine
amplitude amplification (`Q = - U_prep S_0 U_prep† S_flag`) with BBHT random iteration count
`k ≤ ⌊√N_sup⌋`. -/
def smlgRepairedOpCount {α : Type*} (G : IndexedLevelDAG α) (N_sup c : ℕ) : ℕ :=
  c * (smlgPrepOpCount G + Nat.sqrt N_sup * (2 * smlgPrepOpCount G + 2) + 1)

/-- **Repaired Theorem 3 (Total Word-QRAM time complexity)**:
with `N_sup ≤ 2 |P|` (the power-of-two choice `|P| ≤ 2^x < 2 |P|`) and nonempty levels (`L ≤ |V|`),
`c` trials of repaired Algorithm 2 run in multiplicative `O(c · (|E| + |V|) · √|P|)` Word-QRAM
operations (as opposed to the refuted additive `O(|E| + |V| + √|P|)` bound of `main.tex:531`). -/
theorem theorem_quantumSMLG_repairedTimeComplexity {α : Type*} (G : IndexedLevelDAG α)
    (P : List α) {N_sup c : ℕ} (hNle : N_sup ≤ 2 * P.length)
    (hne : ∀ l < G.numLevels, 0 < (G.levelVertices l).length) :
    (smlgRepairedOpCount G N_sup c : ℝ) ≤
      c * ((28 * (G.numVertices : ℝ) + 2 * (G.numEdges : ℝ) + 18) * Real.sqrt (2 * P.length) +
        14 * (G.numVertices : ℝ) + (G.numEdges : ℝ) + 9) := by
  have hprep_nat : smlgPrepOpCount G ≤ 14 * G.numVertices + G.numEdges + 8 :=
    theorem_quantumSMLG_prepTimeComplexity_nonemptyLevels G hne
  have hprep : (smlgPrepOpCount G : ℝ) ≤ 14 * G.numVertices + G.numEdges + 8 := by
    exact_mod_cast hprep_nat
  have hsqrt : (Nat.sqrt N_sup : ℝ) ≤ Real.sqrt (2 * P.length) := by
    calc (Nat.sqrt N_sup : ℝ) ≤ Real.sqrt N_sup := Real.nat_sqrt_le_real_sqrt
      _ ≤ Real.sqrt (2 * P.length) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast hNle
  have hcast : (smlgRepairedOpCount G N_sup c : ℝ) =
      c * ((2 * (smlgPrepOpCount G : ℝ) + 2) * (Nat.sqrt N_sup : ℝ) +
        (smlgPrepOpCount G : ℝ) + 1) := by
    simp only [smlgRepairedOpCount]
    push_cast
    ring
  rw [hcast]
  have h1 : 2 * (smlgPrepOpCount G : ℝ) + 2 ≤
      28 * (G.numVertices : ℝ) + 2 * (G.numEdges : ℝ) + 18 := by linarith
  have h2 : (0 : ℝ) ≤ 2 * (smlgPrepOpCount G : ℝ) + 2 := by positivity
  have h3 : (0 : ℝ) ≤ (Nat.sqrt N_sup : ℝ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ Real.sqrt (2 * P.length) := Real.sqrt_nonneg _
  have hprod : (2 * (smlgPrepOpCount G : ℝ) + 2) * (Nat.sqrt N_sup : ℝ) ≤
      (28 * (G.numVertices : ℝ) + 2 * (G.numEdges : ℝ) + 18) * Real.sqrt (2 * P.length) := by
    calc (2 * (smlgPrepOpCount G : ℝ) + 2) * (Nat.sqrt N_sup : ℝ)
        ≤ (2 * (smlgPrepOpCount G : ℝ) + 2) * Real.sqrt (2 * P.length) :=
          mul_le_mul_of_nonneg_left hsqrt h2
      _ ≤ (28 * (G.numVertices : ℝ) + 2 * (G.numEdges : ℝ) + 18) * Real.sqrt (2 * P.length) :=
          mul_le_mul_of_nonneg_right h1 h4
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith

/-! ### Standing-Hypothesis Joint Non-Vacuity Witness -/

/-- Branching 5-vertex, 3-level diamond DAG over alphabet `Fin 3`:
- `L_0 = {0, 1}` (two sources, labels `0, 1`);
- `L_1 = {2, 3}` (labels `2, 1`, edges `0 → 2`, `0 → 3`, `1 → 3`);
- `L_2 = {4}` (label `2`, edges `2 → 4`, `3 → 4`, in-degree `2`). -/
def diamondWitnessDAG : IndexedLevelDAG (Fin 3) where
  numVertices := 5
  numLevels := 3
  toLayered :=
    { Adj := fun u v ↦
        (u.val = 0 ∧ v.val = 2) ∨ (u.val = 0 ∧ v.val = 3) ∨
        (u.val = 1 ∧ v.val = 3) ∨ (u.val = 2 ∧ v.val = 4) ∨
        (u.val = 3 ∧ v.val = 4)
      layer := fun v ↦
        if v.val < 2 then 0 else if v.val < 4 then 1 else 2
      layer_adj := by
        intro u v h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] }
  label v :=
    match v.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 1
    | _ => 2
  layer_lt v := by
    dsimp
    split_ifs <;> omega
  layer_mono := by
    intro u v h
    dsimp
    have hval : u.val ≤ v.val := h
    split_ifs <;> omega
  source_iff_layer_zero v := by
    fin_cases v <;> decide
  decAdj u v := by
    dsimp
    infer_instance

@[simp] theorem diamondWitnessDAG_numVertices : diamondWitnessDAG.numVertices = 5 := by rfl

@[simp] theorem diamondWitnessDAG_numLevels : diamondWitnessDAG.numLevels = 3 := by rfl

/-- **Standing-hypothesis joint non-vacuity witness**:
on `diamondWitnessDAG` (5 vertices, 3 nonempty levels, 5 edges, fan-in `2`, alphabet `Fin 3`)
and non-power-of-two pattern `P = [1, 1, 2]` padded to `N_sup = 2^2 = 4`, all standing hypotheses
of Lemmas 2 & 3, classical Shift-And, Appendix A padded-QRAM reduction, and Repaired Theorems 2 & 3
hold simultaneously. -/
theorem smlg_nonvacuity :
    let G := diamondWitnessDAG
    let P : List (Fin 3) := [1, 1, 2]
    let hV : 0 < G.numVertices := by rw [diamondWitnessDAG_numVertices]; decide
    G.numVertices = 5 ∧ G.numEdges = 5 ∧
      G.inDeg ⟨4, by rw [diamondWitnessDAG_numVertices]; decide⟩ = 2 ∧
      (∀ l < G.numLevels, 0 < (G.levelVertices l).length) ∧
      HasGraphMatch G.toLabeledDigraph P ∧
      classicalShiftAndDAG G P ⟨4, by rw [diamondWitnessDAG_numVertices]; decide⟩
        ⟨2, by decide⟩ = true ∧
      (∃ j₀ : Fin (2 ^ 2),
        (smlgFinalBranch G P (by decide : 0 < 2 ^ 2) j₀).regR
          ⟨4, by rw [diamondWitnessDAG_numVertices]; decide⟩ = true) ∧
      1 - (7 / 8 : ℝ) ^ 2 <
        repeatedSuccessProb
          (bbhtSingleTrialProb (smlgPrepState G P (by decide : 0 < 2 ^ 2))
            (smlgMarked hV) (Nat.sqrt (2 ^ 2) + 1)) 2 := by
  intro G P hV
  have hmatch4 :
      HasGraphMatchEndingAt G.toLabeledDigraph P
        ⟨4, by rw [diamondWitnessDAG_numVertices]; decide⟩ := by
    have e1 : G.toLabeledDigraph.Adj ⟨1, by decide⟩ ⟨3, by decide⟩ :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have e2 : G.toLabeledDigraph.Adj ⟨3, by decide⟩ ⟨4, by decide⟩ :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    let p0 : G.toLabeledDigraph.Path ⟨1, by decide⟩ ⟨1, by decide⟩ :=
      @Quiver.Path.nil _ (digraphQuiver G.toLabeledDigraph.toDigraph) ⟨1, by decide⟩
    let p1 : G.toLabeledDigraph.Path ⟨1, by decide⟩ ⟨3, by decide⟩ :=
      @Quiver.Path.cons _ (digraphQuiver G.toLabeledDigraph.toDigraph) _ _ _ p0 ⟨e1⟩
    let p2 : G.toLabeledDigraph.Path ⟨1, by decide⟩ ⟨4, by decide⟩ :=
      @Quiver.Path.cons _ (digraphQuiver G.toLabeledDigraph.toDigraph) _ _ _ p1 ⟨e2⟩
    refine (hasGraphMatchEndingAt_iff _ _ _).mpr ⟨⟨1, by decide⟩, p2, ?_⟩
    rw [show p2 = @Quiver.Path.cons _ (digraphQuiver G.toLabeledDigraph.toDigraph)
        _ _ _ p1 ⟨e2⟩ from rfl,
      LabeledDigraph.Path.word_cons,
      show p1 = @Quiver.Path.cons _ (digraphQuiver G.toLabeledDigraph.toDigraph)
        _ _ _ p0 ⟨e1⟩ from rfl,
      LabeledDigraph.Path.word_cons,
      show p0 = @Quiver.Path.nil _ (digraphQuiver G.toLabeledDigraph.toDigraph) _ from rfl,
      LabeledDigraph.Path.word_nil]
    rfl
  have hmatch : HasGraphMatch G.toLabeledDigraph P :=
    (hasGraphMatch_iff _ _).mpr ⟨⟨4, by rw [diamondWitnessDAG_numVertices]; decide⟩, hmatch4⟩
  refine ⟨rfl, ?_, by decide, ?_, hmatch, ?_, ?_, ?_⟩
  · rw [G.numEdges_eq]; decide
  · intro l hl
    rw [diamondWitnessDAG_numLevels] at hl
    interval_cases l <;> decide
  · rw [classicalShiftAndDAG_correct]
    exact (hasPrefixMatchEndingAt_last_iff G.toLabeledDigraph P (by decide : 0 < P.length) _).mpr
      hmatch4
  · exact (smlg_paddedQRAM_correctness G P hV (by decide) 2 (by decide)).mpr hmatch
  · exact theorem_quantumSMLG_repaired_has_match G P hV (by decide) (by decide) hmatch
      (by decide)

end Papers.arxiv_2302_02848

end
