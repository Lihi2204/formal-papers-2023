module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, "Some new results concerning the valences
of (super) edge-magic graphs", arXiv:2306.15986 (v1), https://arxiv.org/abs/2306.15986v1. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2306_15986.IsomorphicLabelings

import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.FinCases

/-!
# Isomorphism Classes and Valence Formulas on Stars with Isolated Vertices

Formalization under standard Lean axioms of the structural properties, valence and characteristic
identities, and isomorphism-class enumeration of super edge-magic labelings on stars with isolated
vertices $K_{1, n} \sqcup lK_1$ in Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, *Some new
results concerning the valences of (super) edge-magic graphs* (`arXiv:2306.15986v1`):
- structural properties of $K_{1, n} \sqcup lK_1$ (`starUnion n l`), leaf-label consecutiveness,
  strict order reversal of vertex-label sequences under complementary super edge-magic labelings,
  valence formulas, consecutive-valence characterizations, and low/high characteristic formulas;
- constructive parameterization and enumeration of non-isomorphic super edge-magic labelings of
  $K_{1, n} \sqcup lK_1$, including the $n = 1, l = 1$ symmetry counterexample ($3 \neq 6$) and the
  sharp $(l + 1)(l + 2)$ count for all $n \ge 2$ and $l \ge 0$.

## Main declarations

- **Carrier, leaf intervals, complementary monotonicity, valences & characteristics**:
  `Papers.arxiv_2306_15986.starUnion`, `Papers.arxiv_2306_15986.leafLabels`,
  `Papers.arxiv_2306_15986.leafMin`, `Papers.arxiv_2306_15986.leafMax`,
  `Papers.arxiv_2306_15986.leafLabels_eq_Icc`,
  `Papers.arxiv_2306_15986.strictAnti_complSuperEdgeMagicLabeling_of_strictMono`,
  `Papers.arxiv_2306_15986.valence_eq_center_add_leafMin`,
  `Papers.arxiv_2306_15986.valence_eq_center_add_leafMax`,
  `Papers.arxiv_2306_15986.valence_consecutive_iff_center_add_leafMin`,
  `Papers.arxiv_2306_15986.valence_consecutive_iff_center_add_leafMax`,
  `Papers.arxiv_2306_15986.lowCharacteristic_starUnion_eq`, and
  `Papers.arxiv_2306_15986.highCharacteristic_starUnion_eq`.
- **Isomorphism-class enumeration on $K_{1, n} \sqcup lK_1$**:
  `Papers.arxiv_2306_15986.SuperEdgeMagicSet`, `Papers.arxiv_2306_15986.superEdgeMagicSetoid`,
  `Papers.arxiv_2306_15986.exists_superEdgeMagicLabeling_starUnion_of_params`,
  `Papers.arxiv_2306_15986.counterexample_starUnion_one_one_valence_leafMax`,
  `Papers.arxiv_2306_15986.counterexample_starUnion_one_one_iso_classes`, and
  `Papers.arxiv_2306_15986.card_nonIsomorphicSuperEdgeMagic_starUnion`.

## Source correspondence

Corresponds to Section 3 (lines 471–543) of
`valence_6_28_2023-arxiv.tex` (`arXiv:2306.15986v1`):
- Enumeration of non-isomorphic super edge-magic labelings of $K_{1, n} \cup lK_1$ (lines 471–491).
- Consecutiveness of leaf labels (lines 493–495) and strict order reversal of vertex labels under
  complementary super edge-magic labelings (lines 497–512).
- Valence formulas, consecutive-valence characterizations (Fact 2, lines 514–540), and
  low/high characteristics $\gamma, \Gamma$ (lines 541–543).

## Formalization Notes

1. **Enumeration at $n = 1$ (Section 3, lines 471–491)**: For $n = 1$, $K_{1, 1} \cong K_2$ admits
   an automorphism swapping its two adjacent vertices, identifying pairs of labelings counted as
   distinct in the proof. Thus $K_{1, 1} \cup lK_1$ has $(l + 1)(l + 2)/2$ isomorphism classes
   rather than $(l + 1)(l + 2)$ (for $n = 1, l = 1$, $3 \neq 6$, proved in
   `counterexample_starUnion_one_one_iso_classes`). For all $n \ge 2$ and $l \ge 0$, the center has
   unique degree $n \ge 2$ and the formula $(l + 1)(l + 2)$ holds unconditionally
   (`card_nonIsomorphicSuperEdgeMagic_starUnion`).
2. **Valence in terms of $f(y_n)$ (Section 3, line 517)**: Substituting $f(y_n) = f(y_1) + n - 1$
   into $\mathrm{val}(f) = f(x) + f(y_1) + 2n + l + 1$ yields
   $\mathrm{val}(f) = f(x) + f(y_n) + l + n + 2$ (`valence_eq_center_add_leafMax`), whereas line
   517 omits $+ l$ (`counterexample_starUnion_one_one_valence_leafMax`). Because $+ l$ cancels on
   both sides, Fact 2 (lines 525–540) holds verbatim. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_15986

open SimpleGraph

/-! ### 1. Carrier $K_{1, n} \sqcup lK_1$, Leaf Intervals, Valences, and Characteristics -/

section StarHelpers

/-- Canonical simple graph carrier for $K_{1, n} \sqcup lK_1$: the disjoint union of the star
`completeBipartiteGraph Unit (Fin n)` (center `.inl (.inl ())` and leaves `.inl (.inr i)`) with `l`
isolated vertices `(⊥ : SimpleGraph (Fin l))` (`.inr j`). -/
@[nolint defsWithUnderscore]
abbrev starUnion (n l : ℕ) : SimpleGraph ((Unit ⊕ Fin n) ⊕ Fin l) :=
  completeBipartiteGraph Unit (Fin n) ⊕g (⊥ : SimpleGraph (Fin l))

/-- Number of vertices of `starUnion n l`: `n + l + 1`. -/
lemma card_starUnion (n l : ℕ) :
    Fintype.card ((Unit ⊕ Fin n) ⊕ Fin l) = n + l + 1 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Adjacency characterization on `starUnion n l`: every edge connects the center `.inl (.inl ())`
with a leaf `.inl (.inr i)`. -/
lemma starUnion_adj_iff {n l : ℕ} {u v : (Unit ⊕ Fin n) ⊕ Fin l} :
    (starUnion n l).Adj u v ↔
      (∃ i : Fin n, u = .inl (.inl ()) ∧ v = .inl (.inr i)) ∨
      (∃ i : Fin n, u = .inl (.inr i) ∧ v = .inl (.inl ())) := by
  rcases u with (⟨⟨⟩⟩ | i) | j <;> rcases v with (⟨⟨⟩⟩ | i') | j' <;>
    simp [starUnion, completeBipartiteGraph]

/-- Number of edges of `starUnion n l`: `n`. -/
lemma ncard_edgeSet_starUnion (n l : ℕ) :
    (starUnion n l).edgeSet.ncard = n := by
  have heq : (starUnion n l).edgeSet =
      (fun i : Fin n ↦ s(Sum.inl (Sum.inl ()), Sum.inl (Sum.inr i))) '' Set.univ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeSet, starUnion_adj_iff, Set.mem_image, Set.mem_univ, true_and,
        Sym2.eq_iff]
      exact ⟨by rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩);
                  exacts [⟨i, Or.inl ⟨rfl, rfl⟩⟩, ⟨i, Or.inr ⟨rfl, rfl⟩⟩],
             by rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩;
                  exacts [Or.inl ⟨i, rfl, rfl⟩, Or.inr ⟨i, rfl, rfl⟩]⟩
  rw [heq, Set.ncard_image_of_injective]
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro i j h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr_injective (Sum.inl_injective h2)
    · nomatch h1

/-- Nonemptiness of `(starUnion n l).edgeSet` when `1 ≤ n`. -/
lemma nonempty_edgeSet_starUnion {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (starUnion n l).edgeSet.Nonempty :=
  ⟨s(.inl (.inl ()), .inl (.inr ⟨0, hn⟩)), by simp [starUnion, completeBipartiteGraph]⟩

/-- Degree of the center `.inl (.inl ())` in `starUnion n l` is `n`. -/
lemma degree_center_starUnion (n l : ℕ) :
    ((starUnion n l).neighborSet (.inl (.inl ()))).ncard = n := by
  have heq : (starUnion n l).neighborSet (.inl (.inl ())) =
      (fun i : Fin n ↦ (Sum.inl (Sum.inr i) : (Unit ⊕ Fin n) ⊕ Fin l)) '' Set.univ := by
    ext v; rcases v with (⟨⟨⟩⟩ | i) | j <;> simp [mem_neighborSet]
  rw [heq, Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr_injective (Sum.inl_injective h)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Degree of each leaf `.inl (.inr i)` in `starUnion n l` is `1`. -/
lemma degree_leaf_starUnion {n l : ℕ} (i : Fin n) :
    ((starUnion n l).neighborSet (.inl (.inr i))).ncard = 1 := by
  have heq : (starUnion n l).neighborSet (.inl (.inr i)) = {.inl (.inl ())} := by
    ext v; rcases v with (⟨⟨⟩⟩ | i') | j <;> simp [mem_neighborSet]
  rw [heq, Set.ncard_singleton]

/-- Degree of each isolated vertex `.inr j` in `starUnion n l` is `0`. -/
lemma degree_isolated_starUnion {n l : ℕ} (j : Fin l) :
    ((starUnion n l).neighborSet (.inr j)).ncard = 0 := by
  have heq : (starUnion n l).neighborSet (.inr j) = ∅ := by
    ext v; rcases v with (⟨⟨⟩⟩ | i') | j' <;> simp [mem_neighborSet]
  rw [heq, Set.ncard_empty]

/-- Induced edge sums on `starUnion n l` under a vertex map `v`. -/
lemma inducedEdgeSums_starUnion (n l : ℕ) (v : (Unit ⊕ Fin n) ⊕ Fin l → ℕ) :
    (starUnion n l).inducedEdgeSums v =
      (fun i : Fin n ↦ v (.inl (.inl ())) + v (.inl (.inr i))) '' Set.univ := by
  ext s
  simp only [mem_inducedEdgeSums_iff, starUnion_adj_iff, Set.mem_image, Set.mem_univ, true_and]
  exact ⟨by rintro ⟨a, b, (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩), rfl⟩;
              exacts [⟨i, rfl⟩, ⟨i, Nat.add_comm _ _⟩],
         by rintro ⟨i, rfl⟩; exact ⟨.inl (.inl ()), .inl (.inr i), Or.inl ⟨i, rfl, rfl⟩, rfl⟩⟩

/-- The set of labels assigned to the $n$ leaves of `starUnion n l` by a labeling `f`. -/
@[nolint defsWithUnderscore]
def leafLabels {n l : ℕ} (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) : Set ℕ :=
  Set.range fun i : Fin n ↦ f (.inl (.inl (.inr i)))

lemma leafLabels_def {n l : ℕ} (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) :
    leafLabels f = Set.range fun i : Fin n ↦ f (.inl (.inl (.inr i))) := by rfl

@[simp, grind =]
lemma mem_leafLabels_iff {n l : ℕ}
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {y : ℕ} :
    y ∈ leafLabels f ↔ ∃ i : Fin n, f (.inl (.inl (.inr i))) = y := Iff.rfl

/-- Minimum leaf label $y_{\min}(f)$ on `starUnion n l` (`0` when `n = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def leafMin {n l : ℕ}
    (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) : ℕ :=
  sInf (leafLabels f)

lemma leafMin_def {n l : ℕ} (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) :
    leafMin f = sInf (leafLabels f) := by rfl

/-- Maximum leaf label $y_{\max}(f)$ on `starUnion n l` (`0` when `n = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def leafMax {n l : ℕ}
    (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) : ℕ :=
  sSup (leafLabels f)

lemma leafMax_def {n l : ℕ} (f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ) :
    leafMax f = sSup (leafLabels f) := by rfl

/-- Consecutiveness of leaf labels on `starUnion n l`: for every super edge-magic labeling `f` of
`starUnion n l` with `1 ≤ n`, the leaf-label set `leafLabels f` is an interval of `n` consecutive
integers `[leafMin f, leafMin f + n - 1]` with `1 ≤ leafMin f ≤ l + 2` and
`leafMax f = leafMin f + n - 1`, and the center label `f (.inl (.inl ()))` lies outside
`leafLabels f`. -/
theorem leafLabels_eq_Icc {n l : ℕ} (hn : 1 ≤ n)
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k : ℕ}
    (hf : (starUnion n l).IsSuperEdgeMagicLabeling f k) :
    leafLabels f = Set.Icc (leafMin f) (leafMin f + n - 1) ∧
    leafMax f = leafMin f + n - 1 ∧
    1 ≤ leafMin f ∧ leafMin f ≤ l + 2 ∧
    f (.inl (.inl (.inl ()))) ∉ leafLabels f := by
  have hne := nonempty_edgeSet_starUnion hn l
  have hsums := hf.inducedEdgeSums_eq_Icc hne
  rw [card_starUnion, ncard_edgeSet_starUnion, inducedEdgeSums_starUnion] at hsums
  dsimp only [Function.comp_apply] at hsums
  have hk_lo := hf.valence_ge_card_add_ncard_add_three hne
  rw [card_starUnion, ncard_edgeSet_starUnion] at hk_lo
  set c := f (.inl (.inl (.inl ())))
  set s₀ := k - (n + l + 1 + n)
  have hs₀_eq : k - (n + l + 1 + 1) = s₀ + n - 1 := by omega
  rw [hs₀_eq] at hsums
  have hs₀_mem : s₀ ∈ (fun i : Fin n ↦ c + f (.inl (.inl (.inr i)))) '' Set.univ := by
    rw [hsums]; exact ⟨le_rfl, by omega⟩
  obtain ⟨i₀, -, hi₀⟩ := hs₀_mem
  have hleaf_ge1 : 1 ≤ f (.inl (.inl (.inr i₀))) := hf.one_le_vertex (.inl (.inr i₀))
  have hc_lt : c < s₀ := by dsimp at hi₀; omega
  let m := s₀ - c
  have hleaf_Icc : leafLabels f = Set.Icc m (m + n - 1) := by
    ext y; simp only [leafLabels_def, Set.mem_range, Set.mem_Icc]
    refine ⟨fun ⟨i, hy⟩ ↦ ?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
    · subst hy
      have hmem : c + f (.inl (.inl (.inr i))) ∈ Set.Icc s₀ (s₀ + n - 1) := by
        rw [← hsums]; exact ⟨i, trivial, rfl⟩
      rw [Set.mem_Icc] at hmem; dsimp [m]; omega
    · have hmem : c + y ∈ (fun i : Fin n ↦ c + f (.inl (.inl (.inr i)))) '' Set.univ := by
        rw [hsums, Set.mem_Icc]; dsimp [m] at hy1 hy2; omega
      obtain ⟨i, -, hi⟩ := hmem
      exact ⟨i, by dsimp at hi; omega⟩
  have hmin : leafMin f = m := by
    rw [leafMin_def, hleaf_Icc]
    exact le_antisymm (Nat.sInf_le ⟨le_rfl, by omega⟩)
      (le_csInf ⟨m, ⟨le_rfl, by omega⟩⟩ fun _ hx ↦ hx.1)
  have hmax : leafMax f = m + n - 1 := by
    rw [leafMax_def, hleaf_Icc]
    exact le_antisymm (csSup_le ⟨m + n - 1, ⟨by omega, le_rfl⟩⟩ fun _ hx ↦ hx.2)
      (le_csSup (Set.finite_Icc _ _).bddAbove ⟨by omega, le_rfl⟩)
  have hmax_mem : m + n - 1 ∈ leafLabels f := by rw [hleaf_Icc]; exact ⟨by omega, le_rfl⟩
  obtain ⟨imax, himax⟩ := mem_leafLabels_iff.mp hmax_mem
  have himax_le := hf.vertex_le_card (.inl (.inr imax))
  rw [card_starUnion, himax] at himax_le
  have hnot_mem : c ∉ leafLabels f := fun ⟨i, hi⟩ ↦ by
    have heq := hf.bijOn_vertex.injOn (Set.mem_univ _) (Set.mem_univ _) hi
    nomatch heq
  exact ⟨by rw [hmin]; exact hleaf_Icc, by rw [hmin]; exact hmax,
    by rw [hmin]; dsimp [m]; omega, by rw [hmin]; omega, hnot_mem⟩

/-- For any super edge-magic labeling `f` of a finite simple graph `G`, if an indexed family of
vertices `g : ι → V` has strictly increasing vertex labels under `f`, then it has strictly
decreasing vertex labels under the complementary super edge-magic labeling
`G.complSuperEdgeMagicLabeling f`. -/
theorem strictAnti_complSuperEdgeMagicLabeling_of_strictMono
    {V ι : Type*} [Fintype V] [Preorder ι] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsSuperEdgeMagicLabeling f k)
    {g : ι → V} (hmono : StrictMono fun i ↦ f (.inl (g i))) :
    StrictAnti fun i ↦ G.complSuperEdgeMagicLabeling f (.inl (g i)) := by
  intro i j hij
  simp only [complSuperEdgeMagicLabeling_inl]
  have hlt : f (.inl (g i)) < f (.inl (g j)) := hmono hij
  have hle : f (.inl (g j)) ≤ Fintype.card V := hf.vertex_le_card (g j)
  omega

/-- Valence of a super edge-magic labeling of `starUnion n l` in terms of the center label and
minimum leaf label: `k = f(x) + y_min(f) + 2n + l + 1`. -/
theorem valence_eq_center_add_leafMin {n l : ℕ} (hn : 1 ≤ n)
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k : ℕ}
    (hf : (starUnion n l).IsSuperEdgeMagicLabeling f k) :
    k = f (.inl (.inl (.inl ()))) + leafMin f + 2 * n + l + 1 := by
  have hne := nonempty_edgeSet_starUnion hn l
  obtain ⟨hIcc, -, -, -, -⟩ := leafLabels_eq_Icc hn hf
  have hval := hf.valence_eq_add_lowCharacteristic hne
  rw [card_starUnion, ncard_edgeSet_starUnion] at hval
  have hlow : (starUnion n l).lowCharacteristic (f ∘ .inl) =
      f (.inl (.inl (.inl ()))) + leafMin f := by
    have hmem_min : leafMin f ∈ leafLabels f := by rw [hIcc]; exact ⟨le_rfl, by omega⟩
    obtain ⟨i₀, hi₀⟩ := mem_leafLabels_iff.mp hmem_min
    refine le_antisymm ?_ ?_
    · rw [← hi₀]
      exact (starUnion n l).lowCharacteristic_le ((mem_inducedEdgeSums_iff _ _).mpr
        ⟨.inl (.inl ()), .inl (.inr i₀), starUnion_adj_iff.mpr (Or.inl ⟨i₀, rfl, rfl⟩), rfl⟩)
    · rw [lowCharacteristic_def]
      refine le_csInf ((starUnion n l).inducedEdgeSums_nonempty hne (f ∘ .inl)) fun s hs ↦ ?_
      rw [inducedEdgeSums_starUnion] at hs
      obtain ⟨i, -, rfl⟩ := hs
      have hi_mem : f (.inl (.inl (.inr i))) ∈ Set.Icc (leafMin f) (leafMin f + n - 1) := by
        rw [← hIcc]; exact ⟨i, rfl⟩
      rw [Set.mem_Icc] at hi_mem; dsimp; omega
  rw [hlow] at hval; omega

/-- Valence of a super edge-magic labeling of `starUnion n l` in terms of the center label and
maximum leaf label: `k = f(x) + y_max(f) + l + n + 2`. -/
theorem valence_eq_center_add_leafMax {n l : ℕ} (hn : 1 ≤ n)
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k : ℕ}
    (hf : (starUnion n l).IsSuperEdgeMagicLabeling f k) :
    k = f (.inl (.inl (.inl ()))) + leafMax f + l + n + 2 := by
  have h1 := valence_eq_center_add_leafMin hn hf
  obtain ⟨-, h2, hm1, -, -⟩ := leafLabels_eq_Icc hn hf
  rw [h1, h2]; omega

/-- Minimum-leaf characterization of consecutive valences: two super edge-magic labelings of
`starUnion n l` (`1 ≤ n`) have consecutive valences `k₁ + 1 = k₂` if and only if
`f₁(x) + y_min(f₁) + 1 = f₂(x) + y_min(f₂)`. -/
theorem valence_consecutive_iff_center_add_leafMin {n l : ℕ} (hn : 1 ≤ n)
    {f₁ f₂ : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hf₁ : (starUnion n l).IsSuperEdgeMagicLabeling f₁ k₁)
    (hf₂ : (starUnion n l).IsSuperEdgeMagicLabeling f₂ k₂) :
    k₁ + 1 = k₂ ↔
      f₁ (.inl (.inl (.inl ()))) + leafMin f₁ + 1 =
        f₂ (.inl (.inl (.inl ()))) + leafMin f₂ := by
  have h1 := valence_eq_center_add_leafMin hn hf₁
  have h2 := valence_eq_center_add_leafMin hn hf₂
  omega

/-- Maximum-leaf characterization of consecutive valences: two super edge-magic labelings of
`starUnion n l` (`1 ≤ n`) have consecutive valences `k₁ + 1 = k₂` if and only if
`f₁(x) + y_max(f₁) + 1 = f₂(x) + y_max(f₂)`. -/
theorem valence_consecutive_iff_center_add_leafMax {n l : ℕ} (hn : 1 ≤ n)
    {f₁ f₂ : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hf₁ : (starUnion n l).IsSuperEdgeMagicLabeling f₁ k₁)
    (hf₂ : (starUnion n l).IsSuperEdgeMagicLabeling f₂ k₂) :
    k₁ + 1 = k₂ ↔
      f₁ (.inl (.inl (.inl ()))) + leafMax f₁ + 1 =
        f₂ (.inl (.inl (.inl ()))) + leafMax f₂ := by
  have h1 := valence_eq_center_add_leafMax hn hf₁
  have h2 := valence_eq_center_add_leafMax hn hf₂
  omega

/-- Low characteristic of a super edge-magic labeling on `starUnion n l` (`1 ≤ n`):
`γ(f) = f(x) + y_min(f)`. -/
theorem lowCharacteristic_starUnion_eq {n l : ℕ} (hn : 1 ≤ n)
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k : ℕ}
    (hf : (starUnion n l).IsSuperEdgeMagicLabeling f k) :
    (starUnion n l).lowCharacteristic (f ∘ .inl) =
      f (.inl (.inl (.inl ()))) + leafMin f := by
  have hne := nonempty_edgeSet_starUnion hn l
  have h1 := hf.valence_eq_add_lowCharacteristic hne
  rw [card_starUnion, ncard_edgeSet_starUnion] at h1
  have h2 := valence_eq_center_add_leafMin hn hf
  omega

/-- High characteristic of a super edge-magic labeling on `starUnion n l` (`1 ≤ n`):
`Γ(f) = f(x) + y_max(f)`. -/
theorem highCharacteristic_starUnion_eq {n l : ℕ} (hn : 1 ≤ n)
    {f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ} {k : ℕ}
    (hf : (starUnion n l).IsSuperEdgeMagicLabeling f k) :
    (starUnion n l).highCharacteristic (f ∘ .inl) =
      f (.inl (.inl (.inl ()))) + leafMax f := by
  have hne := nonempty_edgeSet_starUnion hn l
  have hhigh := hf.highCharacteristic_eq hne
  have hk := valence_eq_center_add_leafMax hn hf
  rw [card_starUnion, hk] at hhigh
  omega

end StarHelpers

/-! ### 2. Constructive Parameterization and Non-Isomorphic Enumeration -/

section Enumeration

/-- Explicit construction of a super edge-magic labeling of `starUnion n l` with center label `c`
and leaf-label interval `[m, m + n - 1]` whenever `1 ≤ n`, `1 ≤ m ≤ l + 2`,
`1 ≤ c ≤ n + l + 1`, and `c ∉ [m, m + n - 1]`. -/
theorem exists_superEdgeMagicLabeling_starUnion_of_params {n l m c : ℕ}
    (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ l + 2)
    (hc1 : 1 ≤ c) (hc2 : c ≤ n + l + 1) (hc_out : c ∉ Set.Icc m (m + n - 1)) :
    ∃ f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ,
      (starUnion n l).IsSuperEdgeMagicLabeling f (c + m + 2 * n + l + 1) ∧
      f (.inl (.inl (.inl ()))) = c ∧
      (∀ i : Fin n, f (.inl (.inl (.inr i))) = m + i.val) ∧
      leafMin f = m := by
  classical
  have hne := nonempty_edgeSet_starUnion hn l
  let rem : Finset ℕ := (Finset.Icc 1 (n + l + 1) \ Finset.Icc m (m + n - 1)).erase c
  have hsub_Icc : Finset.Icc m (m + n - 1) ⊆ Finset.Icc 1 (n + l + 1) := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx ⊢; omega
  have hc_mem_sdiff : c ∈ Finset.Icc 1 (n + l + 1) \ Finset.Icc m (m + n - 1) := by
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]; exact ⟨⟨hc1, hc2⟩, hc_out⟩
  have hrem_card : rem.card = l := by
    rw [Finset.card_erase_of_mem hc_mem_sdiff, Finset.card_sdiff_of_subset hsub_Icc,
      Nat.card_Icc, Nat.card_Icc]; omega
  let isoRem : Fin l ≃ {x // x ∈ rem} := (Finset.equivFinOfCardEq hrem_card).symm
  let v : (Unit ⊕ Fin n) ⊕ Fin l → ℕ :=
    Sum.elim (Sum.elim (fun _ ↦ c) (fun i ↦ m + i.val)) (fun j ↦ (isoRem j).val)
  have hrem_prop : ∀ j : Fin l, (isoRem j).val ≠ c ∧
      (isoRem j).val ∈ Set.Icc 1 (n + l + 1) ∧ (isoRem j).val ∉ Set.Icc m (m + n - 1) := fun j ↦ by
    have hj := (isoRem j).property
    rwa [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
  have hv_bij : Set.BijOn v Set.univ (Set.Icc 1 (Fintype.card ((Unit ⊕ Fin n) ⊕ Fin l))) := by
    rw [card_starUnion]
    refine ⟨?_, ?_, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rintro ((⟨⟩ | i) | j) _
      · exact ⟨hc1, hc2⟩
      · have := i.isLt; change m + i.val ∈ Set.Icc 1 (n + l + 1); rw [Set.mem_Icc]; omega
      · exact (hrem_prop j).2.1
    · rintro ((⟨⟩ | i₁) | j₁) _ ((⟨⟩ | i₂) | j₂) _ hxy
      · rfl
      · exfalso; apply hc_out; change c = m + i₂.val at hxy
        have := i₂.isLt; rw [Set.mem_Icc]; omega
      · exact ((hrem_prop j₂).1 (by simpa [v] using hxy.symm)).elim
      · exfalso; apply hc_out; change m + i₁.val = c at hxy
        have := i₁.isLt; rw [Set.mem_Icc]; omega
      · change m + i₁.val = m + i₂.val at hxy
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
      · exfalso; change m + i₁.val = (isoRem j₂).val at hxy
        have := i₁.isLt; exact (hrem_prop j₂).2.2 (by rw [Set.mem_Icc]; omega)
      · exact ((hrem_prop j₁).1 hxy).elim
      · exfalso; change (isoRem j₁).val = m + i₂.val at hxy
        have := i₂.isLt; exact (hrem_prop j₁).2.2 (by rw [Set.mem_Icc]; omega)
      · exact congrArg Sum.inr (isoRem.injective (Subtype.ext hxy))
    · by_cases hy_eq : y = c
      · exact ⟨.inl (.inl ()), trivial, hy_eq.symm⟩
      · by_cases hy_in : y ∈ Set.Icc m (m + n - 1)
        · rw [Set.mem_Icc] at hy_in
          exact ⟨.inl (.inr ⟨y - m, by omega⟩), trivial, by change m + (y - m) = y; omega⟩
        · have hy_rem : y ∈ rem := by
            rw [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
            exact ⟨hy_eq, ⟨hy1, hy2⟩, hy_in⟩
          refine ⟨.inr (isoRem.symm ⟨y, hy_rem⟩), trivial, ?_⟩
          change (isoRem (isoRem.symm ⟨y, hy_rem⟩)).val = y; rw [isoRem.apply_symm_apply]
  have hsums : (starUnion n l).inducedEdgeSums v =
      Set.Icc (c + m) ((c + m) + (starUnion n l).edgeSet.ncard - 1) := by
    rw [ncard_edgeSet_starUnion, inducedEdgeSums_starUnion]
    ext s; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc]
    refine ⟨?_, fun ⟨hs1, hs2⟩ ↦ ⟨⟨s - (c + m), by omega⟩, by dsimp [v]; omega⟩⟩
    rintro ⟨i, rfl⟩; have := i.isLt; dsimp [v]; omega
  obtain ⟨f, ⟨hf_ext, hf_sem⟩, -⟩ :=
    (starUnion n l).exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hv_bij hsums
  rw [card_starUnion, ncard_edgeSet_starUnion] at hf_sem
  have hf_sem' : (starUnion n l).IsSuperEdgeMagicLabeling f (c + m + 2 * n + l + 1) := by
    convert hf_sem using 1; omega
  have hfc : f (.inl (.inl (.inl ()))) = c := congrFun hf_ext (.inl (.inl ()))
  have hfl : ∀ i : Fin n, f (.inl (.inl (.inr i))) = m + i.val :=
    fun i ↦ congrFun hf_ext (.inl (.inr i))
  have hlmin : leafMin f = m := by
    have hval := valence_eq_center_add_leafMin hn hf_sem'; rw [hfc] at hval; omega
  exact ⟨f, hf_sem', hfc, hfl, hlmin⟩

/-- On `starUnion 1 1` ($K_{1, 1} \sqcup K_1$), there exists a super edge-magic labeling `f` of
valence `7` with `f(x) = 1` and `y_max(f) = 2`, so `7 ≠ f(x) + y_max(f) + 1 + 2` (showing that the
`+ l` summand in `k = f(x) + y_max(f) + l + n + 2` is non-redundant when `l ≥ 1`). -/
theorem counterexample_starUnion_one_one_valence_leafMax :
    ∃ f : ((Unit ⊕ Fin 1) ⊕ Fin 1) ⊕ (starUnion 1 1).edgeSet → ℕ,
      (starUnion 1 1).IsSuperEdgeMagicLabeling f 7 ∧
      7 ≠ f (.inl (.inl (.inl ()))) + leafMax f + 1 + 2 := by
  obtain ⟨f, hf, hfc, -, hlmin⟩ := exists_superEdgeMagicLabeling_starUnion_of_params
    (n := 1) (l := 1) (m := 2) (c := 1) le_rfl (by omega) (by omega) le_rfl (by omega)
    (by rw [Set.mem_Icc]; omega)
  obtain ⟨-, hmax, -, -, -⟩ := leafLabels_eq_Icc (n := 1) (l := 1) le_rfl hf
  exact ⟨f, hf, by rw [hfc, hmax, hlmin]; omega⟩

/-- Subtype of all super edge-magic labelings of a finite simple graph `G`. -/
@[nolint defsWithUnderscore]
abbrev SuperEdgeMagicSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Type _ :=
  {f : V ⊕ G.edgeSet → ℕ // ∃ k, G.IsSuperEdgeMagicLabeling f k}

/-- Setoid of super edge-magic labelings of `G` modulo `AreIsomorphicLabelings G`. -/
@[nolint defsWithUnderscore]
def superEdgeMagicSetoid {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Setoid (SuperEdgeMagicSet G) where
  r a b := AreIsomorphicLabelings G a.1 b.1
  iseqv :=
    ⟨fun a ↦ (areIsomorphicLabelings_equiv G).1 a.1,
     fun h ↦ (areIsomorphicLabelings_equiv G).2 h,
     fun h₁ h₂ ↦ (areIsomorphicLabelings_equiv G).3 h₁ h₂⟩

lemma superEdgeMagicSetoid_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    superEdgeMagicSetoid G =
      ⟨fun a b ↦ AreIsomorphicLabelings G a.1 b.1,
        ⟨fun a ↦ (areIsomorphicLabelings_equiv G).1 a.1,
         fun h ↦ (areIsomorphicLabelings_equiv G).2 h,
         fun h₁ h₂ ↦ (areIsomorphicLabelings_equiv G).3 h₁ h₂⟩⟩ := by rfl

@[simp, grind =]
lemma superEdgeMagicSetoid_rel {V : Type*} [Fintype V] {G : SimpleGraph V}
    (a b : SuperEdgeMagicSet G) :
    (superEdgeMagicSetoid G).r a b ↔ AreIsomorphicLabelings G a.1 b.1 := by rfl

private lemma ncard_neighborSet_iso {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (u : V) :
    (G.neighborSet (φ u)).ncard = (G.neighborSet u).ncard := by
  have heq : G.neighborSet (φ u) = φ '' G.neighborSet u := by
    ext w; simp only [mem_neighborSet, Set.mem_image]
    exact ⟨fun hw ↦ ⟨φ.symm w, φ.map_rel_iff.mp (by rwa [φ.apply_symm_apply]),
      φ.apply_symm_apply w⟩, fun ⟨z, hz, hw⟩ ↦ hw ▸ φ.map_rel_iff.mpr hz⟩
  rw [heq, Set.ncard_image_of_injective _ φ.injective]

private lemma isolated_unique_starUnion_one_one {g : ((Unit ⊕ Fin 1) ⊕ Fin 1) ⊕
    (starUnion 1 1).edgeSet → ℕ} {kg : ℕ}
    (hg : (starUnion 1 1).IsSuperEdgeMagicLabeling g kg) :
    g (.inl (.inl (.inl ()))) + g (.inl (.inl (.inr 0))) + g (.inl (.inr 0)) = 6 := by
  have h1 := hg.one_le_vertex (.inl (.inl ())); have h2 := hg.vertex_le_card (.inl (.inl ()))
  have h3 := hg.one_le_vertex (.inl (.inr 0)); have h4 := hg.vertex_le_card (.inl (.inr 0))
  have h5 := hg.one_le_vertex (.inr 0); have h6 := hg.vertex_le_card (.inr 0)
  rw [card_starUnion] at h2 h4 h6
  have hinj := Set.injOn_univ.mp hg.bijOn_vertex.injOn
  have ne12 : g (.inl (.inl (.inl ()))) ≠ g (.inl (.inl (.inr 0))) :=
    fun h ↦ absurd (hinj h) (by decide)
  have ne13 : g (.inl (.inl (.inl ()))) ≠ g (.inl (.inr 0)) := fun h ↦ absurd (hinj h) (by decide)
  have ne23 : g (.inl (.inl (.inr 0))) ≠ g (.inl (.inr 0)) := fun h ↦ absurd (hinj h) (by decide)
  omega

/-- For `n = 1` and `l = 1`, `starUnion 1 1` ($K_{1, 1} \sqcup K_1$) admits `3` isomorphism
classes of super edge-magic labelings rather than `(1 + 1) * (1 + 2) = 6`, because swapping the
two adjacent vertices of $K_{1, 1}$ is a graph automorphism. -/
theorem counterexample_starUnion_one_one_iso_classes :
    Nat.card (Quotient (superEdgeMagicSetoid (starUnion 1 1))) = 3 ∧
    3 ≠ (1 + 1) * (1 + 2) := by
  let G := starUnion 1 1
  let isoLabel : Quotient (superEdgeMagicSetoid G) → Fin 3 :=
    Quotient.lift
      (fun a : SuperEdgeMagicSet G ↦
        ⟨a.1 (.inl (.inr 0)) - 1, by
          obtain ⟨k, ha⟩ := a.2
          have h1 := ha.one_le_vertex (.inr 0); have h2 := ha.vertex_le_card (.inr 0)
          rw [card_starUnion] at h2; omega⟩)
      (fun a b hab ↦ by
        obtain ⟨ka, ha⟩ := a.2; obtain ⟨kb, hb⟩ := b.2
        obtain ⟨φ, hφ⟩ :=
          (areIsomorphicLabelings_iff_exists_vertex_iso_of_isSuperEdgeMagic ha hb).mp hab
        have hdeg_φ : (G.neighborSet (φ (.inr 0))).ncard = 0 := by
          rw [ncard_neighborSet_iso, degree_isolated_starUnion]
        have hfix : φ (.inr 0) = .inr 0 := by
          rcases h : φ (.inr 0) with (⟨⟨⟩⟩ | i) | j
          · rw [h, degree_center_starUnion] at hdeg_φ; omega
          · rw [h, degree_leaf_starUnion] at hdeg_φ; omega
          · fin_cases j; rfl
        apply Fin.ext; dsimp; rw [hφ (.inr 0), hfix])
  have hbij : Function.Bijective isoLabel := by
    refine ⟨?_, fun z ↦ ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quotient.ind with | _ a =>
      induction q₂ using Quotient.ind with | _ b =>
        apply Quotient.sound; apply (superEdgeMagicSetoid_rel a b).mpr
        obtain ⟨ka, ha⟩ := a.2; obtain ⟨kb, hb⟩ := b.2
        apply (areIsomorphicLabelings_iff_exists_vertex_iso_of_isSuperEdgeMagic ha hb).mpr
        have hza1 := ha.one_le_vertex (.inr 0); have hzb1 := hb.one_le_vertex (.inr 0)
        have hfeq : a.1 (.inl (.inr 0)) = b.1 (.inl (.inr 0)) := by
          have hv := congrArg Fin.val hq; dsimp [isoLabel] at hv; omega
        have ha6 := isolated_unique_starUnion_one_one ha
        have hb6 := isolated_unique_starUnion_one_one hb
        by_cases hsame : b.1 (.inl (.inl (.inl ()))) = a.1 (.inl (.inl (.inl ())))
        · refine ⟨Iso.refl, fun u ↦ ?_⟩
          rcases u with (⟨⟨⟩⟩ | i) | j
          · exact hsame
          · fin_cases i; change b.1 (.inl (.inl (.inr 0))) = a.1 (.inl (.inl (.inr 0))); omega
          · fin_cases j; exact hfeq.symm
        · let swapInl : Unit ⊕ Fin 1 ≃ Unit ⊕ Fin 1 :=
            { toFun := Sum.elim (fun _ ↦ .inr 0) (fun _ ↦ .inl ())
              invFun := Sum.elim (fun _ ↦ .inr 0) (fun _ ↦ .inl ())
              left_inv := by rintro (⟨⟩ | i) <;> [rfl; (fin_cases i; rfl)]
              right_inv := by rintro (⟨⟩ | i) <;> [rfl; (fin_cases i; rfl)] }
          let ψ : G ≃g G :=
            { toEquiv := swapInl.sumCongr (Equiv.refl (Fin 1))
              map_rel_iff' := by
                rintro ((⟨⟩ | i) | j) ((⟨⟩ | i') | j') <;>
                  simp [G, swapInl, completeBipartiteGraph] }
          have hinj_a := Set.injOn_univ.mp ha.bijOn_vertex.injOn
          have hinj_b := Set.injOn_univ.mp hb.bijOn_vertex.injOn
          have hac1 := ha.one_le_vertex (.inl (.inl ()))
          have hal1 := ha.one_le_vertex (.inl (.inr 0))
          have hbc1 := hb.one_le_vertex (.inl (.inl ()))
          have hbl1 := hb.one_le_vertex (.inl (.inr 0))
          have hne_ac : a.1 (.inl (.inl (.inl ()))) ≠ a.1 (.inl (.inr 0)) :=
            fun h ↦ absurd (hinj_a h) (by decide)
          have hne_al : a.1 (.inl (.inl (.inr 0))) ≠ a.1 (.inl (.inr 0)) :=
            fun h ↦ absurd (hinj_a h) (by decide)
          have hne_bc : b.1 (.inl (.inl (.inl ()))) ≠ b.1 (.inl (.inr 0)) :=
            fun h ↦ absurd (hinj_b h) (by decide)
          have hne_bl : b.1 (.inl (.inl (.inr 0))) ≠ b.1 (.inl (.inr 0)) :=
            fun h ↦ absurd (hinj_b h) (by decide)
          refine ⟨ψ, fun u ↦ ?_⟩
          rcases u with (⟨⟨⟩⟩ | i) | j
          · change b.1 (.inl (.inl (.inl ()))) = a.1 (.inl (.inl (.inr 0))); omega
          · fin_cases i; change b.1 (.inl (.inl (.inr 0))) = a.1 (.inl (.inl (.inl ()))); omega
          · fin_cases j; exact hfeq.symm
    · have mk_wit : ∀ (m c z₀ : ℕ),
          (1 ≤ m ∧ m ≤ 3 ∧ 1 ≤ c ∧ c ≤ 3 ∧ c ≠ m ∧ c + m + (z₀ + 1) = 6) →
          (hz : z₀ < 3) → ∃ q, isoLabel q = ⟨z₀, hz⟩ := by
        rintro m c z₀ ⟨hm1, hm2, hc1, hc2, hcm, hsum⟩ hz
        obtain ⟨f, hf, hfc, hfl, -⟩ := exists_superEdgeMagicLabeling_starUnion_of_params
          (n := 1) (l := 1) (m := m) (c := c) le_rfl hm1 hm2 hc1 hc2 (by rw [Set.mem_Icc]; omega)
        refine ⟨⟦⟨f, _, hf⟩⟧, Fin.ext ?_⟩
        change f (.inl (.inr 0)) - 1 = z₀
        have := isolated_unique_starUnion_one_one hf; have := hfl 0; omega
      fin_cases z
      · exact mk_wit 3 2 0 (by omega) (by omega)
      · exact mk_wit 3 1 1 (by omega) (by omega)
      · exact mk_wit 2 1 2 (by omega) (by omega)
  exact ⟨(Nat.card_congr (Equiv.ofBijective isoLabel hbij)).trans (Nat.card_fin 3), by decide⟩

/-- Sharp enumeration of non-isomorphic super edge-magic labelings of $K_{1, n} \sqcup lK_1$: for
every $n \ge 2$ and every $l \ge 0$, `starUnion n l` admits exactly `(l + 1) * (l + 2)` isomorphism
classes of super edge-magic labelings. -/
theorem card_nonIsomorphicSuperEdgeMagic_starUnion {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    Nat.card (Quotient (superEdgeMagicSetoid (starUnion n l))) = (l + 1) * (l + 2) := by
  classical
  let G := starUnion n l
  have hn1 : 1 ≤ n := by omega
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (l + 2)).biUnion fun m ↦
      (Finset.Icc 1 (n + l + 1) \ Finset.Icc m (m + n - 1)).map
        ⟨fun c ↦ (m, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hP_card : P.card = (l + 1) * (l + 2) := by
    rw [Finset.card_biUnion]
    · have hconst : ∀ m ∈ Finset.Icc 1 (l + 2),
          ((Finset.Icc 1 (n + l + 1) \ Finset.Icc m (m + n - 1)).map
            ⟨fun c ↦ (m, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card = l + 1 := by
        intro m hm; rw [Finset.mem_Icc] at hm
        have hsub : Finset.Icc m (m + n - 1) ⊆ Finset.Icc 1 (n + l + 1) := fun x hx ↦ by
          rw [Finset.mem_Icc] at hx ⊢; omega
        rw [Finset.card_map, Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]; omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      rw [show l + 2 + 1 - 1 = l + 2 by omega, Nat.mul_comm]
    · intro m₁ _ m₂ _ hne_m; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp1 hp2; rw [Finset.mem_map] at hp1 hp2
      obtain ⟨c₁, -, rfl⟩ := hp1; obtain ⟨c₂, -, heq⟩ := hp2
      exact hne_m (Prod.mk.inj heq).1.symm
  have iso_fix_center : ∀ φ : G ≃g G, φ (.inl (.inl ())) = .inl (.inl ()) := fun φ ↦ by
    have hdeg : (G.neighborSet (φ (.inl (.inl ())))).ncard = n := by
      rw [ncard_neighborSet_iso, degree_center_starUnion]
    rcases h : φ (.inl (.inl ())) with (⟨⟨⟩⟩ | i) | j
    · rfl
    · rw [h, degree_leaf_starUnion] at hdeg; omega
    · rw [h, degree_isolated_starUnion] at hdeg; omega
  have iso_leaf_mem : ∀ (φ : G ≃g G) (i : Fin n),
      ∃ i' : Fin n, φ (.inl (.inr i)) = .inl (.inr i') := fun φ i ↦ by
    have hadj : G.Adj (φ (.inl (.inl ()))) (φ (.inl (.inr i))) :=
      φ.map_rel_iff.mpr (starUnion_adj_iff.mpr (Or.inl ⟨i, rfl, rfl⟩))
    rw [iso_fix_center φ, starUnion_adj_iff] at hadj
    rcases hadj with ⟨i', -, h2⟩ | ⟨i', h1, -⟩
    · exact ⟨i', h2⟩
    · nomatch h1
  let toParam : Quotient (superEdgeMagicSetoid G) → {p // p ∈ P} :=
    Quotient.lift
      (fun a : SuperEdgeMagicSet G ↦
        ⟨(leafMin a.1, a.1 (.inl (.inl (.inl ())))), by
          obtain ⟨k, ha⟩ := a.2
          obtain ⟨hIcc, -, hm1, hm2, hnot⟩ := leafLabels_eq_Icc hn1 ha
          rw [hIcc] at hnot
          have hc1 := ha.one_le_vertex (.inl (.inl ()))
          have hc2 := ha.vertex_le_card (.inl (.inl ())); rw [card_starUnion] at hc2
          rw [Finset.mem_biUnion]
          refine ⟨leafMin a.1, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, Finset.mem_map.mpr ?_⟩
          refine ⟨a.1 (.inl (.inl (.inl ()))), ?_, rfl⟩
          rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]; exact ⟨⟨hc1, hc2⟩, hnot⟩⟩)
      (fun a b hab ↦ by
        obtain ⟨ka, ha⟩ := a.2; obtain ⟨kb, hb⟩ := b.2
        obtain ⟨φ, hφ⟩ :=
          (areIsomorphicLabelings_iff_exists_vertex_iso_of_isSuperEdgeMagic ha hb).mp hab
        apply Subtype.ext; apply Prod.ext
        · have hset : leafLabels b.1 = leafLabels a.1 := by
            ext y; simp only [mem_leafLabels_iff]
            refine ⟨fun ⟨i, hy⟩ ↦ ?_, fun ⟨i', hy⟩ ↦ ?_⟩
            · obtain ⟨i', hi'⟩ := iso_leaf_mem φ i; exact ⟨i', by rw [← hy, hφ, hi']⟩
            · obtain ⟨i, hi⟩ := iso_leaf_mem φ.symm i'
              exact ⟨i, by rw [← hy, hφ, ← hi, φ.apply_symm_apply]⟩
          simp only [leafMin_def, hset]
        · change a.1 (.inl (.inl (.inl ()))) = b.1 (.inl (.inl (.inl ())))
          rw [hφ (.inl (.inl ())), iso_fix_center φ])
  have hbij : Function.Bijective toParam := by
    have match_iso : ∀ {f g : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ G.edgeSet → ℕ} {kf kg : ℕ},
        G.IsSuperEdgeMagicLabeling f kf → G.IsSuperEdgeMagicLabeling g kg →
        f (.inl (.inl (.inl ()))) = g (.inl (.inl (.inl ()))) →
        leafLabels f = leafLabels g →
        ∀ j : Fin l, ∃ j' : Fin l, f (.inl (.inr j')) = g (.inl (.inr j)) :=
      fun hf hg hc hleaf j ↦ by
        have hinj_g := Set.injOn_univ.mp hg.bijOn_vertex.injOn
        obtain ⟨u, -, hu⟩ := hf.bijOn_vertex.2.2 (hg.bijOn_vertex.mapsTo (Set.mem_univ (.inr j)))
        rcases u with (⟨⟨⟩⟩ | i') | j'
        · exact (Sum.inl_ne_inr (hinj_g (hc.symm.trans hu))).elim
        · exfalso
          obtain ⟨i₀, hi₀⟩ := mem_leafLabels_iff.mp (hleaf ▸ (mem_leafLabels_iff.mpr ⟨i', hu⟩))
          exact Sum.inl_ne_inr (hinj_g hi₀)
        · exact ⟨j', hu⟩
    refine ⟨?_, fun ⟨⟨m, c⟩, hp⟩ ↦ ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quotient.ind with | _ a =>
      induction q₂ using Quotient.ind with | _ b =>
        apply Quotient.sound; apply (superEdgeMagicSetoid_rel a b).mpr
        obtain ⟨ka, ha⟩ := a.2; obtain ⟨kb, hb⟩ := b.2
        have hpair := congrArg Subtype.val hq; dsimp [toParam] at hpair
        have hm_eq : leafMin a.1 = leafMin b.1 := (Prod.mk.inj hpair).1
        have hc_eq : a.1 (.inl (.inl (.inl ()))) = b.1 (.inl (.inl (.inl ()))) :=
          (Prod.mk.inj hpair).2
        have hinj_a := Set.injOn_univ.mp ha.bijOn_vertex.injOn
        have hinj_b := Set.injOn_univ.mp hb.bijOn_vertex.injOn
        obtain ⟨hIcc_a, -, -, -, -⟩ := leafLabels_eq_Icc hn1 ha
        obtain ⟨hIcc_b, -, -, -, -⟩ := leafLabels_eq_Icc hn1 hb
        have hleaf_eq : leafLabels a.1 = leafLabels b.1 := by rw [hIcc_a, hIcc_b, hm_eq]
        have hexL : ∀ i : Fin n, ∃ i' : Fin n,
            a.1 (.inl (.inl (.inr i'))) = b.1 (.inl (.inl (.inr i))) := fun i ↦ by
          rw [← mem_leafLabels_iff, hleaf_eq, mem_leafLabels_iff]; exact ⟨i, rfl⟩
        have hexL_inv : ∀ i' : Fin n, ∃ i : Fin n,
            b.1 (.inl (.inl (.inr i))) = a.1 (.inl (.inl (.inr i'))) := fun i' ↦ by
          rw [← mem_leafLabels_iff, ← hleaf_eq, mem_leafLabels_iff]; exact ⟨i', rfl⟩
        let eL : Fin n ≃ Fin n :=
          { toFun := fun i ↦ (hexL i).choose
            invFun := fun i' ↦ (hexL_inv i').choose
            left_inv := fun i ↦ Sum.inr_injective (Sum.inl_injective
              (hinj_b ((hexL_inv (hexL i).choose).choose_spec.trans (hexL i).choose_spec)))
            right_inv := fun i' ↦ Sum.inr_injective (Sum.inl_injective
              (hinj_a ((hexL (hexL_inv i').choose).choose_spec.trans (hexL_inv i').choose_spec))) }
        have hexI := match_iso ha hb hc_eq hleaf_eq
        have hexI_inv := match_iso hb ha hc_eq.symm hleaf_eq.symm
        let eI : Fin l ≃ Fin l :=
          { toFun := fun j ↦ (hexI j).choose
            invFun := fun j' ↦ (hexI_inv j').choose
            left_inv := fun j ↦ Sum.inr_injective
              (hinj_b ((hexI_inv (hexI j).choose).choose_spec.trans (hexI j).choose_spec))
            right_inv := fun j' ↦ Sum.inr_injective
              (hinj_a ((hexI (hexI_inv j').choose).choose_spec.trans (hexI_inv j').choose_spec)) }
        let φ : G ≃g G :=
          { toEquiv := ((Equiv.refl Unit).sumCongr eL).sumCongr eI
            map_rel_iff' := by rintro ((⟨⟩ | i₁) | j₁) ((⟨⟩ | i₂) | j₂) <;> simp [G] }
        refine (areIsomorphicLabelings_iff_exists_vertex_iso_of_isSuperEdgeMagic ha hb).mpr ⟨φ, ?_⟩
        rintro ((⟨⟩ | i) | j)
        exacts [hc_eq.symm, (hexL i).choose_spec.symm, (hexI j).choose_spec.symm]
    · obtain ⟨m', hm', hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨c', hc', heq⟩ := Finset.mem_map.mp hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [Finset.mem_Icc] at hm'
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hc'
      obtain ⟨f, hf, hfc, -, hlmin⟩ := exists_superEdgeMagicLabeling_starUnion_of_params
        hn1 hm'.1 hm'.2 hc'.1.1 hc'.1.2 hc'.2
      exact ⟨⟦⟨f, _, hf⟩⟧, Subtype.ext (Prod.ext hlmin hfc)⟩
  exact (Nat.card_congr (Equiv.ofBijective toParam hbij)).trans
    (Nat.card_eq_fintype_card.trans ((Fintype.card_coe P).trans hP_card))

end Enumeration

end Papers.arxiv_2306_15986
