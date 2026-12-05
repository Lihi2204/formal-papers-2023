module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.Simplification
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases

/-!
# Figure `fig:SimplifiedGraph` Two-Step Graph Simplification (Section 6.2)

Formalizes Section 6.2 (`arXiv:2302.01227v1`, `fig:SimplifiedGraph`, `SimpGraph.png`,
`Networks.tex`, lines 678–688) on the 11-vertex network (`0 = k`): Step 1 condenses
`{4, 5, 6, 7, 8}` across cut `3` into `{4 (wt 3), 8 (wt 2)}`; Step 2 simplifies `{9, 10}` across
cut `2` into `(2, 9)` (`5`) and `(2, 10)` (`4`), removing `(9, 10)`, preserving `allPairsVitality`
for `S ⊆ {0, 1, 2, 3}`, and reducing unordered non-key pairs from `45` to `19` (`38` ordered).
(`Networks.tex` line 687 prose says "weight 4" for `(4, 1)` vs line 674's `w 4 * w 1 = 3 * 1 = 3`.)

## Main declarations

`simpGraphWeight`, `SimpGraphHom`, `simpGraphCap`, `simpGraphLeft`, `simpGraphRight`,
`simpGraphReps`, `simpGraphRep`,
`weightedAllPairsVitality_simpGraphCondensedCap_{eq,deleteVertsCap}`,
`simpGraphCore`, `simpGraphLeft₂`, `simpGraphRight₂`, `SimpGraphCondensedHom`,
`SimpGraphSimplifiedHom`, `simpGraph_condensed_isComponentBridgeCut`, `simpGraphSimplifiedCap`,
`simpGraphRightWeight`, `sum_simpGraphSimplifiedCap_edge`, `simpGraphCondensedVert_card`,
`maxFlowVal_simpGraphCondensedCap_{nine_two,two_nine,ten_two,two_ten}`,
`condenseWeight_simpGraphRep_eq`, `simpGraphSimplifiedHom_isEmpty_{nine_ten,ten_nine}`,
`weightedAllPairsVitality_simpGraphSimplifiedCap_{eq,deleteVertsCap}`,
`pairVitality_simpGraphSimplifiedCap_{four_eight,eight_four,nine_ten,ten_nine}`,
`simpGraphOrigPairs`, `simpGraphActiveOrderedPairs`, `simpGraphActivePairs`,
`weightedAllPairsVitality_simpGraphSimplifiedCap_eq_sum_activeOrderedPairs`,
`weightedAllPairsVitality_simpGraphSimplifiedCap_eq_two_smul_sum_activePairs`.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset
open scoped Papers.arxiv_2302_01227

section SimpGraphExample

/-- Undirected edge capacities of the 11-vertex network (`0 = k`, `1..10 = 1..10`) in
`arXiv:2302.01227v1`, Figure `fig:SimplifiedGraph` (`SimpGraph.png`). -/
def simpGraphWeight : Fin 11 → Fin 11 → ℤ
  | 0, 1 | 1, 0 | 4, 5 | 5, 4 | 5, 7 | 7, 5 => 1
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 4, 6 | 6, 4 | 7, 8 | 8, 7 => 2
  | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 6, 7 | 7, 6 => 3
  | 9, 10 | 10, 9 => 4 | 2, 9 | 9, 2 => 5 | _, _ => 0

/-- Directed arc family of Figure `fig:SimplifiedGraph` (`SimpGraph.png`). -/
abbrev SimpGraphHom (u v : Fin 11) : Type := { _u : Unit // 0 < simpGraphWeight u v }

/-- Edge capacity assignment of Figure `fig:SimplifiedGraph` (`SimpGraph.png`). -/
def simpGraphCap : Assignment SimpGraphHom ℤ := fun u v _ ↦ simpGraphWeight u v

theorem simpGraphCap_nonneg : 0 ≤ simpGraphCap := fun _ _ e ↦ le_of_lt e.2

/-- Left component `{0, 1, 2, 3, 9, 10}` containing key vertex `0` and cut vertex `3`. -/
abbrev simpGraphLeft : Set (Fin 11) := ↑({0, 1, 2, 3, 9, 10} : Finset (Fin 11))

/-- Right component `{4, 5, 6, 7, 8}` separated from `simpGraphLeft` by cut vertex `3`. -/
abbrev simpGraphRight : Set (Fin 11) := ↑({4, 5, 6, 7, 8} : Finset (Fin 11))

/-- Condensed representative vertices `{4, 8}` for the two right-component equivalence classes. -/
def simpGraphReps : Finset (Fin 11) := {4, 8}

/-- Component condensation map: `{4, 6, 7} ↦ 4` (wt `3`), `{5, 8} ↦ 8` (wt `2`), others fixed.
-/
def simpGraphRep : Fin 11 → Fin 11
  | 4 | 6 | 7 => 4 | 5 | 8 => 8 | x => x

private lemma simpGraph_isComponentBridgeCut :
    IsComponentBridgeCut SimpGraphHom 3 simpGraphLeft simpGraphRight where
  mem_cut := by decide
  union_eq := by
    ext x; simp only [Set.mem_union, simpGraphLeft, simpGraphRight, Finset.mem_coe,
      Set.mem_univ, iff_true]; fin_cases x <;> decide
  disjoint := Set.disjoint_left.mpr fun x h1 h2 ↦ (by decide : ∀ a : Fin 11,
    a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) →
    a ∈ ({4, 5, 6, 7, 8} : Finset (Fin 11)) → False) x h1 h2
  no_arrow_left_right := fun x h1 hx y h2 ↦ ⟨fun e ↦ (by decide : ∀ a b : Fin 11,
    a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) → a ≠ 3 →
    b ∈ ({4, 5, 6, 7, 8} : Finset (Fin 11)) → 0 < simpGraphWeight a b → False) x y h1 hx h2 e.2⟩
  no_arrow_right_left := fun x h2 y h1 hy ↦ ⟨fun e ↦ (by decide : ∀ a b : Fin 11,
    a ∈ ({4, 5, 6, 7, 8} : Finset (Fin 11)) → b ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) →
    b ≠ 3 → 0 < simpGraphWeight a b → False) x y h2 h1 hy e.2⟩

private lemma sum_simpGraphHom_edge (u v : Fin 11) :
    (∑ e : SimpGraphHom u v, simpGraphCap e) = simpGraphWeight u v := by
  by_cases h : 0 < simpGraphWeight u v
  · have : Unique (SimpGraphHom u v) := ⟨⟨⟨(), h⟩⟩, fun ⟨(), _⟩ ↦ rfl⟩
    rw [Fintype.sum_unique]; rfl
  · have : IsEmpty (SimpGraphHom u v) := ⟨fun e ↦ h e.2⟩
    rw [Fintype.sum_empty]
    fin_cases u <;> fin_cases v <;> first | exact False.elim (h (by decide)) | rfl

private lemma arrowSum_simpGraphCap_eq (S : Finset (Fin 11)) :
    arrowSum simpGraphCap S Sᶜ =
      ∑ u : Fin 11, ∑ v : Fin 11, if u ∈ S ∧ v ∉ S then simpGraphWeight u v else 0 := by
  rw [arrowSum_eq_sum_ite]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u ∈ S ∧ v ∉ S
  · simp [huv, mem_compl.mpr huv.2, sum_simpGraphHom_edge]
  · simp [huv]

private def rightCutSum (S : Finset (Fin 11)) : ℤ :=
  let rc (u v : Fin 11) (w : ℤ) := if u ∈ S ∧ v ∉ S then w else 0
  rc 3 4 3 + rc 4 3 3 + rc 4 5 1 + rc 5 4 1 + rc 4 6 2 + rc 6 4 2 +
  rc 5 7 1 + rc 7 5 1 + rc 6 7 3 + rc 7 6 3 + rc 7 8 2 + rc 8 7 2

private lemma rightCutSum_le_arrowSum (S : Finset (Fin 11)) :
    rightCutSum S ≤ arrowSum simpGraphCap S Sᶜ := by
  let E : Finset (Fin 11 × Fin 11) := {(3, 4), (4, 3), (4, 5), (5, 4), (4, 6), (6, 4),
    (5, 7), (7, 5), (6, 7), (7, 6), (7, 8), (8, 7)}
  have hSub : rightCutSum S = ∑ p ∈ E, if p.1 ∈ S ∧ p.2 ∉ S then simpGraphWeight p.1 p.2 else 0 :=
    by simp [E, rightCutSum, simpGraphWeight, add_assoc]
  rw [arrowSum_simpGraphCap_eq, hSub]
  refine (sum_le_univ_sum_of_nonneg fun ⟨u, v⟩ ↦ ?_).trans_eq (Fintype.sum_prod_type _)
  split_ifs; · fin_cases u <;> fin_cases v <;> decide
  · exact le_rfl

private lemma rightCutSum_ge_of_mem {S : Finset (Fin 11)} :
    (∀ t ∈ ({4, 6, 7} : Finset (Fin 11)),
      (t ∈ S → 3 ∉ S → 3 ≤ rightCutSum S) ∧ (3 ∈ S → t ∉ S → 3 ≤ rightCutSum S)) ∧
    (∀ t ∈ ({5, 8} : Finset (Fin 11)),
      (t ∈ S → 3 ∉ S → 2 ≤ rightCutSum S) ∧ (3 ∈ S → t ∉ S → 2 ≤ rightCutSum S)) := by
  by_cases b3 : (3 : Fin 11) ∈ S <;> by_cases b4 : (4 : Fin 11) ∈ S <;>
    by_cases b5 : (5 : Fin 11) ∈ S <;> by_cases b6 : (6 : Fin 11) ∈ S <;>
    by_cases b7 : (7 : Fin 11) ∈ S <;> by_cases b8 : (8 : Fin 11) ∈ S <;> simp_all [rightCutSum]

private lemma maxFlowVal_simpGraphCap_right :
    (∀ t ∈ ({4, 6, 7} : Finset (Fin 11)),
      maxFlowVal simpGraphCap t 3 = 3 ∧ maxFlowVal simpGraphCap 3 t = 3) ∧
    (∀ t ∈ ({5, 8} : Finset (Fin 11)),
      maxFlowVal simpGraphCap t 3 = 2 ∧ maxFlowVal simpGraphCap 3 t = 2) := by
  have hM {a b : Fin 11} {k : ℤ} (hab : a ≠ b) (C : Finset (Fin 11))
      (hLB : ∀ S, a ∈ S → b ∉ S → k ≤ rightCutSum S) (ha : a ∈ C) (hb : b ∉ C)
      (hc : arrowSum simpGraphCap C Cᶜ = k) : maxFlowVal simpGraphCap a b = k :=
    (maxFlowVal_eq_iff_forall_le_and_exists_le simpGraphCap_nonneg hab k).mpr
      ⟨fun S h1 h2 ↦ (hLB S h1 h2).trans (rightCutSum_le_arrowSum S), ⟨C, ha, hb, hc.le⟩⟩
  refine ⟨fun t ht ↦ ⟨hM (by fin_cases ht <;> decide) {4, 5, 6, 7, 8}
      (fun S ↦ (rightCutSum_ge_of_mem.1 t ht).1) (by fin_cases ht <;> decide) (by decide)
      (by rw [arrowSum_simpGraphCap_eq]; decide),
    hM (by fin_cases ht <;> decide) {0, 1, 2, 3, 9, 10}
      (fun S ↦ (rightCutSum_ge_of_mem.1 t ht).2) (by decide) (by fin_cases ht <;> decide)
      (by rw [arrowSum_simpGraphCap_eq]; decide)⟩,
    fun t ht ↦ ⟨hM (by fin_cases ht <;> decide) {t} (fun S ↦ (rightCutSum_ge_of_mem.2 t ht).1)
      (mem_singleton_self t) (by fin_cases ht <;> decide)
      (by rw [arrowSum_simpGraphCap_eq]; fin_cases ht <;> decide),
    hM (by fin_cases ht <;> decide) {t}ᶜ (fun S ↦ (rightCutSum_ge_of_mem.2 t ht).2)
      (by fin_cases ht <;> decide) (by fin_cases ht <;> decide)
      (by rw [arrowSum_simpGraphCap_eq]; fin_cases ht <;> decide)⟩⟩

/-- **Figure `fig:SimplifiedGraph` Step-1 Deletion Equivalence (`arXiv:2302.01227v1`,
Section 6.2)**: for `S ⊆ simpGraphLeft`, Step-1 condensation preserves key `0` vitality. -/
theorem weightedAllPairsVitality_simpGraphCondensedCap_deleteVertsCap
    {S : Set (Fin 11)} (hSub : S ⊆ simpGraphLeft) :
    weightedAllPairsVitality
      (deleteVertsCap (condensedBridgeCap simpGraphCap 3 (by decide) simpGraphReps)
        { x : CondensedVert simpGraphLeft simpGraphReps | x.1 ∈ S })
      (condenseWeight simpGraphRep)
      (⟨0, Or.inl (by decide)⟩ : CondensedVert simpGraphLeft simpGraphReps) =
      allPairsVitality (deleteVertsCap simpGraphCap S) 0 := by
  obtain ⟨h3, h2⟩ := maxFlowVal_simpGraphCap_right
  rw [condenseWeight_eq_condenseWeightSum, ← weightedAllPairsVitality_ones]
  refine weightedAllPairsVitality_condense_deleteVertsCap simpGraphCap_nonneg
    simpGraph_isComponentBridgeCut (by decide) (by decide) simpGraphReps
    (fun r hr ↦ by fin_cases hr <;> decide) simpGraphRep
    (fun x hx ↦ by simp only [simpGraphLeft, Finset.mem_coe] at hx; fin_cases hx <;> decide)
    (fun t ht ↦ ?_) (fun _ ↦ 1) hSub
  simp only [simpGraphRight, Finset.mem_coe] at ht
  fin_cases ht <;> simp only [simpGraphReps, simpGraphRep, Finset.mem_insert,
    Finset.mem_singleton, or_true, true_or, true_and, h3 4 (by decide), h3 6 (by decide),
    h3 7 (by decide), h2 5 (by decide), h2 8 (by decide)]

/-- **Figure `fig:SimplifiedGraph` Step-1 Vitality Equivalence (`arXiv:2302.01227v1`,
Section 6.2)**: Step-1 condensation preserves key `0` all-pairs vitality. -/
theorem weightedAllPairsVitality_simpGraphCondensedCap_eq : weightedAllPairsVitality
    (condensedBridgeCap simpGraphCap 3 (by decide) simpGraphReps) (condenseWeight simpGraphRep)
    (⟨0, Or.inl (by decide)⟩ : CondensedVert simpGraphLeft simpGraphReps) =
    allPairsVitality simpGraphCap 0 := by
  have h := weightedAllPairsVitality_simpGraphCondensedCap_deleteVertsCap (Set.empty_subset _)
  rwa [show { x : CondensedVert simpGraphLeft simpGraphReps | x.1 ∈ (∅ : Set (Fin 11)) } = ∅ from
    by ext x; simp, deleteVertsCap_empty, deleteVertsCap_empty] at h

/-! ### Step 2: Simplifying `{9, 10}` Across Cut Vertex `2` and `45 → 19` Pair Reduction -/

private abbrev CV := CondensedVert simpGraphLeft simpGraphReps
private abbrev cv₂ : CV := ⟨2, Or.inl (by decide)⟩
private abbrev cv₉ : CV := ⟨9, Or.inl (by decide)⟩
private abbrev cv₁₀ : CV := ⟨10, Or.inl (by decide)⟩

/-- Unsimplified core `{0, 1, 2, 3}` lying outside both `{4, 5, 6, 7, 8}` and `{9, 10}`. -/
abbrev simpGraphCore : Set (Fin 11) := ↑({0, 1, 2, 3} : Finset (Fin 11))

/-- Left side `{0, 1, 2, 3, 4, 8}` of the Step-2 cut at vertex `2`. -/
abbrev simpGraphLeft₂ : Set (CondensedVert simpGraphLeft simpGraphReps) :=
  { x | x.1 ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 11)) }

/-- Right component `{9, 10}` separated from `simpGraphLeft₂` by cut vertex `2`. -/
abbrev simpGraphRight₂ : Set (CondensedVert simpGraphLeft simpGraphReps) :=
  { x | x.1 ∈ ({9, 10} : Finset (Fin 11)) }

/-- Directed arc family of the Step-1 condensed 8-vertex network before Step-2 simplification. -/
abbrev SimpGraphCondensedHom : CondensedVert simpGraphLeft simpGraphReps →
    CondensedVert simpGraphLeft simpGraphReps → Type :=
  SimplifiedBridgeHom (fun a b : CondensedVert simpGraphLeft simpGraphReps ↦ SimpGraphHom a.1 b.1)
    ⟨3, Or.inl (by decide)⟩ { a : CondensedVert simpGraphLeft simpGraphReps | a.1 ∉ simpGraphLeft }

/-- Directed arc family of the full two-step simplified 8-vertex network (`SimpGraph.png` right). -/
abbrev SimpGraphSimplifiedHom : CondensedVert simpGraphLeft simpGraphReps →
    CondensedVert simpGraphLeft simpGraphReps → Type :=
  SimplifiedBridgeHom SimpGraphCondensedHom ⟨2, Or.inl (by decide)⟩ simpGraphRight₂

private lemma simplifiedBridgeHom_elim {V₀ : Type*} {Q₀ : V₀ → V₀ → Type*} {v₀ : V₀}
    {T₂₀ : Set V₀} {x y : V₀} (e : SimplifiedBridgeHom Q₀ v₀ T₂₀ x y)
    (hO : x ∉ T₂₀ → y ∉ T₂₀ → ¬ (x = v₀ ∧ y = v₀) → Q₀ x y → False)
    (hT : x ∈ T₂₀ → y = v₀ → False) (hF : x = v₀ → y ∈ T₂₀ → False) : False := by
  cases e <;> [exact hO ‹_› ‹_› ‹_› ‹_›; exact hT ‹_› rfl; exact hF rfl ‹_›]

private lemma isEmpty_simplifiedBridgeHom {V₀ : Type*} {Q₀ : V₀ → V₀ → Type*}
    {v₀ : V₀} {T₂₀ : Set V₀} (hv₀ : v₀ ∉ T₂₀) {x y : V₀}
    (h : (x ∈ T₂₀ ∧ y ≠ v₀) ∨ (y ∈ T₂₀ ∧ x ≠ v₀) ∨ (x = v₀ ∧ y = v₀)) :
    IsEmpty (SimplifiedBridgeHom Q₀ v₀ T₂₀ x y) :=
  ⟨fun e ↦ simplifiedBridgeHom_elim e
    (fun hx hy hvv _ ↦ h.elim (·.1 |> hx) (·.elim (·.1 |> hy) hvv))
    (fun hx hy ↦ h.elim (·.2 hy) (·.elim (fun h' ↦ hv₀ (hy ▸ h'.1)) (fun h' ↦ hv₀ (h'.1 ▸ hx))))
    (fun hx hy ↦ h.elim (fun h' ↦ hv₀ (hx ▸ h'.1)) (·.elim (·.2 hx) (fun h' ↦ hv₀ (h'.2 ▸ hy))))⟩

private lemma sum_simplifiedBridgeHom_empty {V₀ : Type*} {Q₀ : V₀ → V₀ → Type*}
    [∀ x y, Fintype (Q₀ x y)] {v₀ : V₀} {T₂₀ : Set V₀} (hv₀ : v₀ ∉ T₂₀) {x y : V₀}
    (h : (x ∈ T₂₀ ∧ y ≠ v₀) ∨ (y ∈ T₂₀ ∧ x ≠ v₀) ∨ (x = v₀ ∧ y = v₀))
    (f : SimplifiedBridgeHom Q₀ v₀ T₂₀ x y → ℤ) : (∑ e, f e) = 0 := by
  let _ := isEmpty_simplifiedBridgeHom (Q₀ := Q₀) hv₀ h; exact Fintype.sum_empty f

private lemma sum_simplifiedBridgeHom_orig {V₀ : Type*} {Q₀ : V₀ → V₀ → Type*}
    [∀ x y, Fintype (Q₀ x y)] {v₀ : V₀} {T₂₀ : Set V₀} {x y : V₀} (hx : x ∉ T₂₀)
    (hy : y ∉ T₂₀) (hvv : ¬ (x = v₀ ∧ y = v₀)) (f : SimplifiedBridgeHom Q₀ v₀ T₂₀ x y → ℤ) :
    (∑ e, f e) = ∑ e₀ : Q₀ x y, f (.orig hx hy hvv e₀) :=
  (Fintype.sum_equiv ⟨.orig hx hy hvv,
    fun | .orig _ _ _ e₀ => e₀ | .toCut h => False.elim (hx h) | .fromCut h => False.elim (hy h),
    fun _ ↦ rfl, fun e ↦ by cases e <;> first | rfl | (exfalso; contradiction)⟩
    (fun e₀ ↦ f (.orig hx hy hvv e₀)) f fun _ ↦ rfl).symm

private lemma sum_simplifiedBridgeHom_toCut {V₀ : Type*} {Q₀ : V₀ → V₀ → Type*}
    [∀ x y, Fintype (Q₀ x y)] {v₀ : V₀} {T₂₀ : Set V₀} (hv₀ : v₀ ∉ T₂₀) {x : V₀}
    (hx : x ∈ T₂₀) (f : SimplifiedBridgeHom Q₀ v₀ T₂₀ x v₀ → ℤ) : (∑ e, f e) = f (.toCut hx) :=
  let _ : Unique (SimplifiedBridgeHom Q₀ v₀ T₂₀ x v₀) :=
    ⟨⟨.toCut hx⟩, fun e ↦ by cases e <;> first | rfl | (exfalso; contradiction)⟩
  (Fintype.sum_unique f).trans (congrArg f (Subsingleton.elim _ _))

private lemma sum_simplifiedBridgeHom_fromCut {V₀ : Type*} {Q₀ : V₀ → V₀ → Type*}
    [∀ x y, Fintype (Q₀ x y)] {v₀ : V₀} {T₂₀ : Set V₀} (hv₀ : v₀ ∉ T₂₀) {y : V₀}
    (hy : y ∈ T₂₀) (f : SimplifiedBridgeHom Q₀ v₀ T₂₀ v₀ y → ℤ) : (∑ e, f e) = f (.fromCut hy) :=
  let _ : Unique (SimplifiedBridgeHom Q₀ v₀ T₂₀ v₀ y) :=
    ⟨⟨.fromCut hy⟩, fun e ↦ by cases e <;> first | rfl | (exfalso; contradiction)⟩
  (Fintype.sum_unique f).trans (congrArg f (Subsingleton.elim _ _))

/-- Cut vertex `2` separates `simpGraphLeft₂` from `simpGraphRight₂` in `SimpGraphCondensedHom`.
-/
theorem simpGraph_condensed_isComponentBridgeCut :
    IsComponentBridgeCut SimpGraphCondensedHom
      ⟨2, Or.inl (by decide)⟩ simpGraphLeft₂ simpGraphRight₂ where
  mem_cut := by decide
  union_eq := by
    ext ⟨x, hx⟩; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ (by decide : ∀ a : Fin 11,
      (a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) ∨ a ∈ ({4, 8} : Finset (Fin 11))) →
      a ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 11)) ∨ a ∈ ({9, 10} : Finset (Fin 11))) x hx⟩
  disjoint := Set.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 ↦ (by decide : ∀ a : Fin 11,
    a ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 11)) →
    a ∈ ({9, 10} : Finset (Fin 11)) → False) x h1 h2
  no_arrow_left_right := fun ⟨x, _⟩ h1 hx ⟨y, _⟩ h2 ↦ ⟨fun e ↦ simplifiedBridgeHom_elim e
    (fun _ _ _ e₀ ↦ (by decide : ∀ a b : Fin 11, a ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 11)) →
      a ≠ 2 → b ∈ ({9, 10} : Finset (Fin 11)) → 0 < simpGraphWeight a b → False)
      x y h1 (fun h ↦ hx (Subtype.ext h)) h2 e₀.2)
    (fun _ h3 ↦ (by decide : (3 : Fin 11) ∉ ({9, 10} : Finset (Fin 11)))
      ((show y = 3 from congrArg Subtype.val h3) ▸ h2))
    (fun _ hy ↦ hy ((by decide : ∀ a : Fin 11, a ∈ ({9, 10} : Finset (Fin 11)) →
      a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11))) y h2))⟩
  no_arrow_right_left := fun ⟨x, _⟩ h2 ⟨y, _⟩ h1 hy ↦ ⟨fun e ↦ simplifiedBridgeHom_elim e
    (fun _ _ _ e₀ ↦ (by decide : ∀ a b : Fin 11, a ∈ ({9, 10} : Finset (Fin 11)) →
      b ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 11)) → b ≠ 2 → 0 < simpGraphWeight a b → False)
      x y h2 h1 (fun h ↦ hy (Subtype.ext h)) e₀.2)
    (fun hx _ ↦ hx ((by decide : ∀ a : Fin 11, a ∈ ({9, 10} : Finset (Fin 11)) →
      a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11))) x h2))
    (fun h3 _ ↦ (by decide : (3 : Fin 11) ∉ ({9, 10} : Finset (Fin 11)))
      ((show x = 3 from congrArg Subtype.val h3) ▸ h2))⟩

/-- Full two-step simplified capacity assignment of `fig:SimplifiedGraph` (`SimpGraph.png`, right).
-/
noncomputable def simpGraphSimplifiedCap : Assignment SimpGraphSimplifiedHom ℤ :=
  simplifiedBridgeCap (condensedBridgeCap simpGraphCap 3 (by decide) simpGraphReps)
    ⟨2, Or.inl (by decide)⟩ simpGraphRight₂

theorem simpGraphSimplifiedCap_nonneg : 0 ≤ simpGraphSimplifiedCap :=
  simplifiedBridgeCap_nonneg
    (condensedBridgeCap_nonneg simpGraphCap_nonneg 3 (by decide) simpGraphReps) _ _

private def simpGraphMidWeight : Fin 11 → Fin 11 → ℤ
  | 0, 1 | 1, 0 => 1 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 3, 8 | 8, 3 => 2
  | 2, 3 | 3, 2 | 3, 4 | 4, 3 => 3 | 9, 10 | 10, 9 => 4 | 2, 9 | 9, 2 => 5 | _, _ => 0

/-- Undirected edge capacities of the final simplified 8-vertex network in `SimpGraph.png` right:
`(0,1)=1`, `(0,3)=2`, `(1,2)=2`, `(2,3)=3`, `(3,4)=3`, `(3,8)=2`, `(2,9)=5`, `(2,10)=4` (no
`9–10` edge). -/
def simpGraphRightWeight : Fin 11 → Fin 11 → ℤ
  | 0, 1 | 1, 0 => 1 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 3, 8 | 8, 3 => 2
  | 2, 3 | 3, 2 | 3, 4 | 4, 3 => 3 | 2, 10 | 10, 2 => 4 | 2, 9 | 9, 2 => 5 | _, _ => 0

private lemma mem_four_eight {a : Fin 11} (ha : a ∈ ({4, 8} : Finset (Fin 11))) : a = 4 ∨ a = 8 :=
  (by decide : ∀ x : Fin 11, x ∈ ({4, 8} : Finset (Fin 11)) → x = 4 ∨ x = 8) a ha

private lemma sum_simpGraphCondensedCap_edge (u v : CV) :
    (∑ e : SimpGraphCondensedHom u v,
      condensedBridgeCap simpGraphCap 3 (by decide) simpGraphReps e) =
      simpGraphMidWeight u.1 v.1 := by
  let v₃ : CV := ⟨3, Or.inl (by decide)⟩
  have hv3 : v₃ ∉ ({ a : CV | a.1 ∉ simpGraphLeft }) := by simp [v₃, simpGraphLeft]
  obtain ⟨h3, h2⟩ := maxFlowVal_simpGraphCap_right
  by_cases huL : u.1 ∈ simpGraphLeft
  · by_cases hvL : v.1 ∈ simpGraphLeft
    · by_cases huv : u = v₃ ∧ v = v₃
      · rw [huv.1, huv.2]; exact sum_simplifiedBridgeHom_empty hv3 (Or.inr (Or.inr ⟨rfl, rfl⟩)) _
      · refine (sum_simplifiedBridgeHom_orig (not_not.mpr huL) (not_not.mpr hvL) huv _).trans ?_
        simp only [condensedBridgeCap_orig]
        exact (sum_simpGraphHom_edge u.1 v.1).trans ((by decide : ∀ a b : Fin 11,
          a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) → b ∈ ({0, 1, 2, 3, 9, 10} :
          Finset (Fin 11)) → simpGraphWeight a b = simpGraphMidWeight a b) u.1 v.1 huL hvL)
    · have hvR : v.1 ∈ ({4, 8} : Finset (Fin 11)) := v.2.resolve_left hvL
      rcases eq_or_ne u v₃ with rfl | hu3
      · refine (sum_simplifiedBridgeHom_fromCut hv3 hvL _).trans ?_
        simp only [condensedBridgeCap_fromCut]
        rcases mem_four_eight hvR with h | h <;>
          simp [v₃, h, h3 4 (by decide), h2 8 (by decide), simpGraphMidWeight]
      · exact (sum_simplifiedBridgeHom_empty hv3 (Or.inr (Or.inl ⟨hvL, hu3⟩)) _).trans
          ((by decide : ∀ a b : Fin 11, a ≠ 3 → b ∈ ({4, 8} : Finset (Fin 11)) →
            simpGraphMidWeight a b = 0) u.1 v.1 (fun h ↦ hu3 (Subtype.ext h)) hvR).symm
  · have huR : u.1 ∈ ({4, 8} : Finset (Fin 11)) := u.2.resolve_left huL
    rcases eq_or_ne v v₃ with rfl | hv3'
    · refine (sum_simplifiedBridgeHom_toCut hv3 huL _).trans ?_
      simp only [condensedBridgeCap_toCut]
      rcases mem_four_eight huR with h | h <;>
        simp [v₃, h, h3 4 (by decide), h2 8 (by decide), simpGraphMidWeight]
    · exact (sum_simplifiedBridgeHom_empty hv3 (Or.inl ⟨huL, hv3'⟩) _).trans
        ((by decide : ∀ a b : Fin 11, a ∈ ({4, 8} : Finset (Fin 11)) → b ≠ 3 →
          simpGraphMidWeight a b = 0) u.1 v.1 huR fun h ↦ hv3' (Subtype.ext h)).symm

private lemma arrowSum_simpGraphCondensedCap_eq (C : Finset CV) :
    arrowSum (condensedBridgeCap simpGraphCap 3 (by decide) simpGraphReps) C Cᶜ =
      ∑ u ∈ C, ∑ v ∈ Cᶜ, simpGraphMidWeight u.1 v.1 := by
  rw [arrowSum_def]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ sum_simpGraphCondensedCap_edge u v

private lemma maxFlowVal_symm_of_edge_sum_symm {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ x y, Fintype (Q x y)] {cap : Assignment Q ℤ} (hcap : 0 ≤ cap)
    (hSymm : ∀ u v, (∑ e : Q u v, cap e) = (∑ e : Q v u, cap e)) (s t : V) :
    maxFlowVal cap s t = maxFlowVal cap t s := by
  classical
  have hCut : ∀ C : Finset V, arrowSum cap Cᶜ (Cᶜ)ᶜ = arrowSum cap C Cᶜ := fun C ↦ by
    rw [compl_compl, arrowSum_def, arrowSum_def, sum_comm]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ hSymm v u
  have hDir : ∀ a b, a ≠ b → maxFlowVal cap a b ≤ maxFlowVal cap b a := fun a b hab ↦ by
    obtain ⟨C, hbC, haC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hab.symm hcap
    exact (maxFlowVal_le_arrowSum hcap (mem_compl.mpr haC) (by simp [hbC])).trans_eq
      ((hCut C).trans hC.symm)
  rcases eq_or_ne s t with rfl | hst; · rfl
  exact le_antisymm (hDir s t hst) (hDir t s hst.symm)

private noncomputable abbrev sgCap₁ : Assignment SimpGraphCondensedHom ℤ :=
  condensedBridgeCap (T₁ := simpGraphLeft) simpGraphCap 3 (by decide) simpGraphReps

private lemma sgCap₁_nonneg : 0 ≤ sgCap₁ :=
  condensedBridgeCap_nonneg simpGraphCap_nonneg 3 (by decide) simpGraphReps

private lemma maxFlowVal_simpGraphCondensedCap_symm (s t : CV) :
    maxFlowVal sgCap₁ s t = maxFlowVal sgCap₁ t s :=
  maxFlowVal_symm_of_edge_sum_symm sgCap₁_nonneg (fun u v ↦ by
    rw [sum_simpGraphCondensedCap_edge, sum_simpGraphCondensedCap_edge]
    exact (by decide : ∀ a b : Fin 11, simpGraphMidWeight a b = simpGraphMidWeight b a) u.1 v.1) s t

private def sgArc92 : SimpGraphCondensedHom cv₉ cv₂ :=
  .orig (by simp [simpGraphLeft]) (by simp [simpGraphLeft]) (by simp [Subtype.ext_iff]) ⟨(),
    by decide⟩

private lemma sgArc92_cap : sgCap₁ sgArc92 = 5 := by
  dsimp only [sgCap₁, sgArc92]; rw [condensedBridgeCap_orig]; rfl

/-- Maximum `9 → 2` flow value in the Step-1 condensed graph equals `5`. -/
theorem maxFlowVal_simpGraphCondensedCap_nine_two :
    maxFlowVal (condensedBridgeCap (T₁ := simpGraphLeft) simpGraphCap 3 (by decide) simpGraphReps)
      ⟨9, Or.inl (by decide)⟩ ⟨2, Or.inl (by decide)⟩ = 5 := by
  have h2Not : cv₂ ∉ ({cv₉, cv₁₀} : Finset _) := by
    simp only [mem_insert, mem_singleton, Subtype.ext_iff, cv₂, cv₉, cv₁₀]; decide
  refine (maxFlowVal_eq_iff_forall_le_and_exists_le sgCap₁_nonneg
    (fun h ↦ (by decide : (9 : Fin 11) ≠ 2) (congrArg Subtype.val h)) 5).mpr
    ⟨fun S h9S h2S ↦ sgArc92_cap ▸ single_le_arrowSum sgCap₁_nonneg h9S (mem_compl.mpr h2S) sgArc92,
      ⟨{cv₉, cv₁₀}, mem_insert_self _ _, h2Not, le_of_eq ?_⟩⟩
  rw [arrowSum_simpGraphCondensedCap_eq,
    sum_pair (fun h ↦ (by decide : (9 : Fin 11) ≠ 10) (congrArg Subtype.val h)),
    sum_eq_single cv₂ (fun v hv hv2 ↦ (by decide : ∀ x : Fin 11, x ≠ 2 → x ≠ 10 →
      simpGraphMidWeight 9 x = 0) v.1 (fun h ↦ hv2 (Subtype.ext h)) fun h ↦
        mem_compl.mp hv (mem_insert_of_mem (mem_singleton.mpr (Subtype.ext h))))
      (fun h ↦ absurd (mem_compl.mpr h2Not) h),
    sum_eq_zero (fun v hv ↦ (by decide : ∀ x : Fin 11, x ≠ 9 → simpGraphMidWeight 10 x = 0)
      v.1 fun h ↦ mem_compl.mp hv (mem_insert.mpr (Or.inl (Subtype.ext h))))]
  decide

/-- Maximum `2 → 9` flow value in the Step-1 condensed graph equals `5`. -/
theorem maxFlowVal_simpGraphCondensedCap_two_nine :
    maxFlowVal (condensedBridgeCap (T₁ := simpGraphLeft) simpGraphCap 3 (by decide) simpGraphReps)
      ⟨2, Or.inl (by decide)⟩ ⟨9, Or.inl (by decide)⟩ = 5 :=
  (maxFlowVal_simpGraphCondensedCap_symm _ _).trans maxFlowVal_simpGraphCondensedCap_nine_two

/-- Maximum `10 → 2` flow value in the Step-1 condensed graph equals `4`. -/
theorem maxFlowVal_simpGraphCondensedCap_ten_two :
    maxFlowVal (condensedBridgeCap (T₁ := simpGraphLeft) simpGraphCap 3 (by decide) simpGraphReps)
      ⟨10, Or.inl (by decide)⟩ ⟨2, Or.inl (by decide)⟩ = 4 := by
  let arc109 : SimpGraphCondensedHom cv₁₀ cv₉ := .orig (by simp [simpGraphLeft])
    (by simp [simpGraphLeft]) (by simp [Subtype.ext_iff]) ⟨(), by decide⟩
  have hc109 : sgCap₁ arc109 = 4 := by
    dsimp only [sgCap₁, arc109]; rw [condensedBridgeCap_orig]; rfl
  have h2Not : cv₂ ∉ ({cv₁₀} : Finset _) := by
    simp only [mem_singleton, Subtype.ext_iff, cv₂, cv₁₀]; decide
  refine (maxFlowVal_eq_iff_forall_le_and_exists_le sgCap₁_nonneg
    (fun h ↦ (by decide : (10 : Fin 11) ≠ 2) (congrArg Subtype.val h)) 4).mpr ⟨fun S h10S h2S ↦ ?_,
      ⟨{cv₁₀}, mem_singleton_self cv₁₀, h2Not, le_of_eq ?_⟩⟩
  · by_cases h9S : cv₉ ∈ S
    · exact le_trans (by decide : (4 : ℤ) ≤ 5)
        (sgArc92_cap ▸ single_le_arrowSum sgCap₁_nonneg h9S (mem_compl.mpr h2S) sgArc92)
    · exact hc109 ▸ single_le_arrowSum sgCap₁_nonneg h10S (mem_compl.mpr h9S) arc109
  · rw [arrowSum_simpGraphCondensedCap_eq, sum_singleton, sum_eq_single cv₉ (fun v _ hv9 ↦
      (by decide : ∀ x : Fin 11, x ≠ 9 → simpGraphMidWeight 10 x = 0)
        v.1 fun h ↦ hv9 (Subtype.ext h)) (fun h ↦ by simp [cv₉, cv₁₀, Subtype.ext_iff] at h)]
    decide

/-- Maximum `2 → 10` flow value in the Step-1 condensed graph equals `4`. -/
theorem maxFlowVal_simpGraphCondensedCap_two_ten :
    maxFlowVal (condensedBridgeCap (T₁ := simpGraphLeft) simpGraphCap 3 (by decide) simpGraphReps)
      ⟨2, Or.inl (by decide)⟩ ⟨10, Or.inl (by decide)⟩ = 4 :=
  (maxFlowVal_simpGraphCondensedCap_symm _ _).trans maxFlowVal_simpGraphCondensedCap_ten_two

private lemma mem_nine_ten {a : Fin 11} (ha : a ∈ ({9, 10} : Finset (Fin 11))) : a = 9 ∨ a = 10 :=
  (by decide : ∀ x : Fin 11, x ∈ ({9, 10} : Finset (Fin 11)) → x = 9 ∨ x = 10) a ha

/-- Directed arc capacity sum in `simpGraphSimplifiedCap` matches `simpGraphRightWeight` for
every pair of vertices `u, v : CondensedVert simpGraphLeft simpGraphReps`. -/
theorem sum_simpGraphSimplifiedCap_edge (u v : CondensedVert simpGraphLeft simpGraphReps) :
    (∑ e : SimpGraphSimplifiedHom u v, simpGraphSimplifiedCap e) =
      simpGraphRightWeight u.1 v.1 := by
  have hv2 : cv₂ ∉ simpGraphRight₂ := by decide
  by_cases huR : u ∈ simpGraphRight₂
  · rcases eq_or_ne v cv₂ with rfl | hv2'
    · refine (sum_simplifiedBridgeHom_toCut hv2 huR _).trans ?_
      simp only [simpGraphSimplifiedCap, simplifiedBridgeCap_toCut]
      rcases mem_nine_ten huR with h | h
      · rw [show u = cv₉ from Subtype.ext h, maxFlowVal_simpGraphCondensedCap_nine_two]; rfl
      · rw [show u = cv₁₀ from Subtype.ext h, maxFlowVal_simpGraphCondensedCap_ten_two]; rfl
    · exact (sum_simplifiedBridgeHom_empty hv2 (Or.inl ⟨huR, hv2'⟩) _).trans
        ((by decide : ∀ a b : Fin 11, a ∈ ({9, 10} : Finset (Fin 11)) → b ≠ 2 →
          simpGraphRightWeight a b = 0) u.1 v.1 huR fun h ↦ hv2' (Subtype.ext h)).symm
  · by_cases hvR : v ∈ simpGraphRight₂
    · rcases eq_or_ne u cv₂ with rfl | hu2
      · refine (sum_simplifiedBridgeHom_fromCut hv2 hvR _).trans ?_
        simp only [simpGraphSimplifiedCap, simplifiedBridgeCap_fromCut]
        rcases mem_nine_ten hvR with h | h
        · rw [show v = cv₉ from Subtype.ext h, maxFlowVal_simpGraphCondensedCap_two_nine]; rfl
        · rw [show v = cv₁₀ from Subtype.ext h, maxFlowVal_simpGraphCondensedCap_two_ten]; rfl
      · exact (sum_simplifiedBridgeHom_empty hv2 (Or.inr (Or.inl ⟨hvR, hu2⟩)) _).trans
          ((by decide : ∀ a b : Fin 11, a ≠ 2 → b ∈ ({9, 10} : Finset (Fin 11)) →
            simpGraphRightWeight a b = 0) u.1 v.1 (fun h ↦ hu2 (Subtype.ext h)) hvR).symm
    · by_cases huv : u = cv₂ ∧ v = cv₂
      · rw [huv.1, huv.2]; exact sum_simplifiedBridgeHom_empty hv2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) _
      · refine (sum_simplifiedBridgeHom_orig huR hvR huv _).trans ?_
        simp only [simpGraphSimplifiedCap, simplifiedBridgeCap_orig]
        exact (sum_simpGraphCondensedCap_edge u v).trans ((by decide : ∀ a b : Fin 11,
          a ∉ ({9, 10} : Finset (Fin 11)) → b ∉ ({9, 10} : Finset (Fin 11)) →
          simpGraphMidWeight a b = simpGraphRightWeight a b) u.1 v.1 huR hvR)

private lemma simpGraphSimplifiedHom_pos_weight {u v : CV} (e : SimpGraphSimplifiedHom u v) :
    0 < simpGraphRightWeight u.1 v.1 := by
  cases e with
  | orig hu hv _ e₀ =>
    cases e₀ with
    | orig hu₁ hv₁ _ e₁ =>
      exact (by decide : ∀ a b : Fin 11, a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) →
        b ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) → a ∉ ({9, 10} : Finset (Fin 11)) →
        b ∉ ({9, 10} : Finset (Fin 11)) → 0 < simpGraphWeight a b →
        0 < simpGraphRightWeight a b) u.1 v.1 (not_not.mp hu₁) (not_not.mp hv₁) hu hv e₁.2
    | toCut hu₁ =>
      exact (by decide : ∀ a : Fin 11, (a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) ∨
        a ∈ ({4, 8} : Finset (Fin 11))) → a ∉ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) →
        0 < simpGraphRightWeight a 3) u.1 u.2 hu₁
    | fromCut hv₁ =>
      exact (by decide : ∀ b : Fin 11, (b ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) ∨
        b ∈ ({4, 8} : Finset (Fin 11))) → b ∉ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) →
        0 < simpGraphRightWeight 3 b) v.1 v.2 hv₁
  | toCut hu =>
    exact (by decide : ∀ a : Fin 11, a ∈ ({9, 10} : Finset (Fin 11)) →
      0 < simpGraphRightWeight a 2) u.1 hu
  | fromCut hv =>
    exact (by decide : ∀ b : Fin 11, b ∈ ({9, 10} : Finset (Fin 11)) →
      0 < simpGraphRightWeight 2 b) v.1 hv

/-- The simplified graph in `SimpGraph.png` right has `8` vertices (`{0, 1, 2, 3, 4, 8, 9, 10}`).
-/
theorem simpGraphCondensedVert_card :
    Fintype.card (CondensedVert simpGraphLeft simpGraphReps) = 8 := by
  rw [Fintype.card_of_subtype ({0, 1, 2, 3, 4, 8, 9, 10} : Finset (Fin 11)) fun x ↦ by
    simpa [simpGraphLeft, simpGraphReps] using (by decide : ∀ a : Fin 11,
      a ∈ ({0, 1, 2, 3, 4, 8, 9, 10} : Finset (Fin 11)) ↔
        a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) ∨ a ∈ ({4, 8} : Finset (Fin 11))) x]; decide

/-- Explicit vertex weights of `fig:SimplifiedGraph` (`SimpGraph.png`, right): `4 ↦ 3`, `8 ↦ 2`,
and `1` for `{0, 1, 2, 3, 9, 10}`. -/
theorem condenseWeight_simpGraphRep_eq (y : CondensedVert simpGraphLeft simpGraphReps) :
    condenseWeight simpGraphRep y = if y.1 = 4 then 3 else if y.1 = 8 then 2 else 1 := by
  rw [condenseWeight_def]
  exact (by decide : ∀ a : Fin 11,
    (a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) ∨ a ∈ ({4, 8} : Finset (Fin 11))) →
    (univ.filter fun x : Fin 11 ↦ simpGraphRep x = a).card =
      if a = 4 then 3 else if a = 8 then 2 else 1) y.1 y.2

theorem condenseWeight_simpGraphRep_four : condenseWeight simpGraphRep
    (⟨4, Or.inr (by decide)⟩ : CondensedVert simpGraphLeft simpGraphReps) = 3 := by
  rw [condenseWeight_simpGraphRep_eq]; decide

theorem condenseWeight_simpGraphRep_eight : condenseWeight simpGraphRep
    (⟨8, Or.inr (by decide)⟩ : CondensedVert simpGraphLeft simpGraphReps) = 2 := by
  rw [condenseWeight_simpGraphRep_eq]; decide

theorem condenseWeight_simpGraphRep_of_mem_left
    {y : CondensedVert simpGraphLeft simpGraphReps} (hy : y.1 ∈ simpGraphLeft) :
    condenseWeight simpGraphRep y = 1 := by
  rw [condenseWeight_simpGraphRep_eq]; have h48 := (by decide : ∀ a : Fin 11,
    a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) → a ≠ 4 ∧ a ≠ 8) y.1 hy; simp [h48.1, h48.2]

/-- No arcs remain within `simpGraphRight₂ = {9, 10}` after Step-2 bridge simplification. -/
theorem simpGraphSimplifiedHom_isEmpty_of_mem_right₂
    {x y : CondensedVert simpGraphLeft simpGraphReps}
    (hx : x ∈ simpGraphRight₂) (hy : y ∈ simpGraphRight₂) : IsEmpty (SimpGraphSimplifiedHom x y) :=
  ⟨fun e ↦ (by decide : ∀ a b : Fin 11, a ∈ ({9, 10} : Finset (Fin 11)) →
    b ∈ ({9, 10} : Finset (Fin 11)) → 0 < simpGraphRightWeight a b → False)
    x.1 y.1 hx hy (simpGraphSimplifiedHom_pos_weight e)⟩

theorem simpGraphSimplifiedHom_isEmpty_nine_ten : IsEmpty (SimpGraphSimplifiedHom
    ⟨9, Or.inl (by decide)⟩ ⟨10, Or.inl (by decide)⟩) :=
  simpGraphSimplifiedHom_isEmpty_of_mem_right₂ (by decide) (by decide)

theorem simpGraphSimplifiedHom_isEmpty_ten_nine : IsEmpty (SimpGraphSimplifiedHom
    ⟨10, Or.inl (by decide)⟩ ⟨9, Or.inl (by decide)⟩) :=
  simpGraphSimplifiedHom_isEmpty_of_mem_right₂ (by decide) (by decide)

/-- **Figure `fig:SimplifiedGraph` Full-Figure Deletion Equivalence (`arXiv:2302.01227v1`,
Section 6.2)**: for `S ⊆ simpGraphCore`, deleting `S` preserves key vertex `0` vitality. -/
theorem weightedAllPairsVitality_simpGraphSimplifiedCap_deleteVertsCap
    {S : Set (Fin 11)} (hSub : S ⊆ simpGraphCore) :
    weightedAllPairsVitality (deleteVertsCap simpGraphSimplifiedCap { x | x.1 ∈ S })
      (condenseWeight simpGraphRep) ⟨0, Or.inl (by decide)⟩ =
      allPairsVitality (deleteVertsCap simpGraphCap S) 0 :=
  (weightedAllPairsVitality_simplifiedBridgeCap_deleteVertsCap sgCap₁_nonneg
    simpGraph_condensed_isComponentBridgeCut (by decide) (fun h ↦ (by decide : (2 : Fin 11) ≠ 0)
      (congrArg Subtype.val h)) (condenseWeight simpGraphRep) fun x hx ↦ (by decide :
        ∀ a : Fin 11, a ∈ ({0, 1, 2, 3} : Finset (Fin 11)) →
          a ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 11))) x.1 (hSub hx)).trans
    (weightedAllPairsVitality_simpGraphCondensedCap_deleteVertsCap fun x hx ↦ (by decide :
      ∀ a : Fin 11, a ∈ ({0, 1, 2, 3} : Finset (Fin 11)) →
        a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11))) x (hSub hx))

/-- **Figure `fig:SimplifiedGraph` Full-Figure Vitality Equivalence (`arXiv:2302.01227v1`,
Section 6.2)**: weighted all-pairs vitality of `0` in the 8-vertex graph equals original `0`
vitality. -/
theorem weightedAllPairsVitality_simpGraphSimplifiedCap_eq :
    weightedAllPairsVitality simpGraphSimplifiedCap (condenseWeight simpGraphRep)
      ⟨0, Or.inl (by decide)⟩ = allPairsVitality simpGraphCap 0 := by
  have h := weightedAllPairsVitality_simpGraphSimplifiedCap_deleteVertsCap (Set.empty_subset _)
  rwa [show { x : CV | x.1 ∈ (∅ : Set (Fin 11)) } = ∅ from by ext x; simp,
    deleteVertsCap_empty, deleteVertsCap_empty] at h

private lemma simpGraphSimplified_cut3 : IsCutVertexSeparation SimpGraphSimplifiedHom
    ⟨3, Or.inl (by decide)⟩ { x : CV | x.1 ∈ ({4, 8} : Finset (Fin 11)) }
    { x : CV | x.1 ∈ ({0, 1, 2, 9, 10} : Finset (Fin 11)) } where
  union_eq := by
    ext ⟨x, hx⟩; simpa [Subtype.ext_iff] using (by decide : ∀ a : Fin 11,
      (a ∈ ({0, 1, 2, 3, 9, 10} : Finset (Fin 11)) ∨ a ∈ ({4, 8} : Finset (Fin 11))) →
      (a ∈ ({4, 8} : Finset (Fin 11)) ∨ a ∈ ({0, 1, 2, 9, 10} : Finset (Fin 11)) ↔ a ≠ 3)) x hx
  disjoint := Set.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 ↦ (by decide : ∀ a : Fin 11,
    a ∈ ({4, 8} : Finset (Fin 11)) → a ∈ ({0, 1, 2, 9, 10} : Finset (Fin 11)) → False) x h1 h2
  no_arrow_left_right := fun ⟨x, _⟩ h1 ⟨y, _⟩ h2 ↦ ⟨fun e ↦ (by decide : ∀ a b : Fin 11,
    a ∈ ({4, 8} : Finset (Fin 11)) → b ∈ ({0, 1, 2, 9, 10} : Finset (Fin 11)) →
    0 < simpGraphRightWeight a b → False) x y h1 h2 (simpGraphSimplifiedHom_pos_weight e)⟩
  no_arrow_right_left := fun ⟨x, _⟩ h1 ⟨y, _⟩ h2 ↦ ⟨fun e ↦ (by decide : ∀ a b : Fin 11,
    a ∈ ({0, 1, 2, 9, 10} : Finset (Fin 11)) → b ∈ ({4, 8} : Finset (Fin 11)) →
    0 < simpGraphRightWeight a b → False) x y h1 h2 (simpGraphSimplifiedHom_pos_weight e)⟩

private lemma pairVitality_simpGraphSimplifiedCap_zero_of_four_eight {s t : CV}
    (hs : s.1 ∈ ({4, 8} : Finset (Fin 11))) (ht : t.1 ∈ ({4, 8} : Finset (Fin 11))) :
    pairVitality simpGraphSimplifiedCap ⟨0, Or.inl (by decide)⟩ s t = 0 := by
  rw [pairVitality_def, maxFlowVal_deleteVertsCap_eq_of_cutVertex_side simpGraphSimplifiedCap_nonneg
    simpGraphSimplified_cut3 (Set.mem_insert_of_mem _ hs) (Set.mem_insert_of_mem _ ht)
    (by decide), sub_self]

private lemma pairVitality_simpGraphSimplifiedCap_zero_of_nine_ten {s t : CV}
    (hs : s ∈ simpGraphRight₂) (ht : t ∈ simpGraphRight₂) :
    pairVitality simpGraphSimplifiedCap ⟨0, Or.inl (by decide)⟩ s t = 0 := by
  have hB := (simplifiedBridgeHom_isComponentBridgeCut
    simpGraph_condensed_isComponentBridgeCut).toCutVertexSeparation
  have hCut2 : IsCutVertexSeparation SimpGraphSimplifiedHom cv₂ simpGraphRight₂
      (simpGraphLeft₂ \ {cv₂}) := ⟨Set.union_comm _ _ ▸ hB.union_eq, hB.disjoint.symm,
    hB.no_arrow_right_left, hB.no_arrow_left_right⟩
  rw [pairVitality_def, maxFlowVal_deleteVertsCap_eq_of_cutVertex_side simpGraphSimplifiedCap_nonneg
    hCut2 (Set.mem_insert_of_mem _ hs) (Set.mem_insert_of_mem _ ht)
    ⟨by decide, fun h ↦ (by decide : (0 : Fin 11) ≠ 2) (congrArg Subtype.val h)⟩, sub_self]

theorem pairVitality_simpGraphSimplifiedCap_four_eight : pairVitality simpGraphSimplifiedCap
    ⟨0, Or.inl (by decide)⟩ ⟨4, Or.inr (by decide)⟩ ⟨8, Or.inr (by decide)⟩ = 0 :=
  pairVitality_simpGraphSimplifiedCap_zero_of_four_eight (by decide) (by decide)

theorem pairVitality_simpGraphSimplifiedCap_eight_four : pairVitality simpGraphSimplifiedCap
    ⟨0, Or.inl (by decide)⟩ ⟨8, Or.inr (by decide)⟩ ⟨4, Or.inr (by decide)⟩ = 0 :=
  pairVitality_simpGraphSimplifiedCap_zero_of_four_eight (by decide) (by decide)

theorem pairVitality_simpGraphSimplifiedCap_nine_ten : pairVitality simpGraphSimplifiedCap
    ⟨0, Or.inl (by decide)⟩ ⟨9, Or.inl (by decide)⟩ ⟨10, Or.inl (by decide)⟩ = 0 :=
  pairVitality_simpGraphSimplifiedCap_zero_of_nine_ten (by decide) (by decide)

theorem pairVitality_simpGraphSimplifiedCap_ten_nine : pairVitality simpGraphSimplifiedCap
    ⟨0, Or.inl (by decide)⟩ ⟨10, Or.inl (by decide)⟩ ⟨9, Or.inl (by decide)⟩ = 0 :=
  pairVitality_simpGraphSimplifiedCap_zero_of_nine_ten (by decide) (by decide)

private lemma pairVitality_simpGraphSimplifiedCap_symm (s t : CV) :
    pairVitality simpGraphSimplifiedCap ⟨0, Or.inl (by decide)⟩ s t =
      pairVitality simpGraphSimplifiedCap ⟨0, Or.inl (by decide)⟩ t s := by
  have hE : ∀ u v : CV, (∑ e : SimpGraphSimplifiedHom u v, simpGraphSimplifiedCap e) =
      (∑ e : SimpGraphSimplifiedHom v u, simpGraphSimplifiedCap e) := fun u v ↦ by
    rw [sum_simpGraphSimplifiedCap_edge, sum_simpGraphSimplifiedCap_edge]
    exact (by decide : ∀ a b : Fin 11, simpGraphRightWeight a b = simpGraphRightWeight b a) u.1 v.1
  have hD : ∀ u v : CV, (∑ e : SimpGraphSimplifiedHom u v, deleteVertsCap simpGraphSimplifiedCap
      {⟨0, Or.inl (by decide)⟩} e) = (∑ e : SimpGraphSimplifiedHom v u,
        deleteVertsCap simpGraphSimplifiedCap {⟨0, Or.inl (by decide)⟩} e) := fun u v ↦ by
    by_cases hu : u ∈ ({⟨0, Or.inl (by decide)⟩} : Set CV)
    · exact (sum_eq_zero fun e _ ↦ deleteVertsCap_apply_of_mem_left _ hu e).trans
        (sum_eq_zero fun e _ ↦ deleteVertsCap_apply_of_mem_right _ hu e).symm
    · by_cases hv : v ∈ ({⟨0, Or.inl (by decide)⟩} : Set CV)
      · exact (sum_eq_zero fun e _ ↦ deleteVertsCap_apply_of_mem_right _ hv e).trans
          (sum_eq_zero fun e _ ↦ deleteVertsCap_apply_of_mem_left _ hv e).symm
      · exact (sum_congr rfl fun e _ ↦ deleteVertsCap_apply_of_notMem _ hu hv e).trans
          ((hE u v).trans (sum_congr rfl fun e _ ↦ (deleteVertsCap_apply_of_notMem _ hv hu e).symm))
  rw [pairVitality_def, pairVitality_def,
    maxFlowVal_symm_of_edge_sum_symm simpGraphSimplifiedCap_nonneg hE s t,
    maxFlowVal_symm_of_edge_sum_symm (deleteVertsCap_nonneg simpGraphSimplifiedCap_nonneg _) hD s t]

/-- Original `C(10, 2) = 45` unordered non-key vertex pairs in `Fin 11`. -/
def simpGraphOrigPairs : Finset (Sym2 (Fin 11)) :=
  (univ.erase (0 : Fin 11)).offDiag.image Sym2.mk.uncurry

theorem simpGraphOrigPairs_card : simpGraphOrigPairs.card = 45 := by
  rw [simpGraphOrigPairs, Sym2.card_image_offDiag, card_erase_of_mem (mem_univ (0 : Fin 11)),
    card_fin]; decide

/-- The `4` ordered intra-component pairs `(4, 8), (8, 4), (9, 10), (10, 9)`. -/
def simpGraphIgnoredOrderedPairs : Finset (CondensedVert simpGraphLeft simpGraphReps ×
    CondensedVert simpGraphLeft simpGraphReps) :=
  {(⟨4, Or.inr (by decide)⟩, ⟨8, Or.inr (by decide)⟩),
   (⟨8, Or.inr (by decide)⟩, ⟨4, Or.inr (by decide)⟩),
   (⟨9, Or.inl (by decide)⟩, ⟨10, Or.inl (by decide)⟩),
   (⟨10, Or.inl (by decide)⟩, ⟨9, Or.inl (by decide)⟩)}

/-- The `38` active ordered non-key pairs outside `{4, 8}` and `{9, 10}`. -/
def simpGraphActiveOrderedPairs : Finset (CondensedVert simpGraphLeft simpGraphReps ×
    CondensedVert simpGraphLeft simpGraphReps) :=
  (univ.erase ⟨0, Or.inl (by decide)⟩).offDiag \ simpGraphIgnoredOrderedPairs

/-- The `2` unordered intra-component pairs `{4, 8}` and `{9, 10}`. -/
def simpGraphIgnoredPairs : Finset (Sym2 (CondensedVert simpGraphLeft simpGraphReps)) :=
  {s(⟨4, Or.inr (by decide)⟩, ⟨8, Or.inr (by decide)⟩),
   s(⟨9, Or.inl (by decide)⟩, ⟨10, Or.inl (by decide)⟩)}

/-- The `19` active unordered non-key pairs in the simplified graph (`C(7, 2) - 2 = 19`). -/
def simpGraphActivePairs : Finset (Sym2 (CondensedVert simpGraphLeft simpGraphReps)) :=
  (univ.erase ⟨0, Or.inl (by decide)⟩).offDiag.image Sym2.mk.uncurry \ simpGraphIgnoredPairs

private lemma mem_simpGraphIgnoredOrderedPairs_iff (a b : CV) :
    (a, b) ∈ simpGraphIgnoredOrderedPairs ↔ s(a, b) ∈ simpGraphIgnoredPairs := by
  simp only [simpGraphIgnoredOrderedPairs, simpGraphIgnoredPairs, mem_insert, mem_singleton,
    Sym2.eq_iff, Prod.ext_iff]; tauto

private lemma simpGraphIgnoredOrderedPairs_subset :
    simpGraphIgnoredOrderedPairs ⊆ (univ.erase ⟨0, Or.inl (by decide)⟩).offDiag := fun p hp ↦ by
  simp only [simpGraphIgnoredOrderedPairs, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [mem_offDiag, mem_erase, Subtype.ext_iff]

theorem simpGraphActiveOrderedPairs_card : simpGraphActiveOrderedPairs.card = 38 := by
  have hO : ((univ.erase (⟨0, Or.inl (by decide)⟩ : CV)).offDiag).card = 42 := by
    rw [offDiag_card, card_erase_of_mem (mem_univ _), card_univ, simpGraphCondensedVert_card]
  rw [simpGraphActiveOrderedPairs, card_sdiff_of_subset simpGraphIgnoredOrderedPairs_subset, hO,
    (by decide : simpGraphIgnoredOrderedPairs.card = 4)]

theorem simpGraphActivePairs_card : simpGraphActivePairs.card = 19 := by
  have hS : simpGraphIgnoredPairs ⊆
      (univ.erase (⟨0, Or.inl (by decide)⟩ : CV)).offDiag.image Sym2.mk.uncurry := fun z hz ↦ by
    rcases (by simpa [simpGraphIgnoredPairs] using hz) with rfl | rfl
    · exact mem_image.mpr ⟨(⟨4, Or.inr (by decide)⟩, ⟨8, Or.inr (by decide)⟩),
        by simp [mem_offDiag, mem_erase, Subtype.ext_iff], rfl⟩
    · exact mem_image.mpr ⟨(cv₉, cv₁₀), by simp [mem_offDiag, mem_erase, Subtype.ext_iff], rfl⟩
  have hM : ((univ.erase (⟨0, Or.inl (by decide)⟩ : CV)).offDiag.image
      Sym2.mk.uncurry).card = 21 := by
    rw [Sym2.card_image_offDiag, card_erase_of_mem (mem_univ _), card_univ,
      simpGraphCondensedVert_card]; decide
  rw [simpGraphActivePairs, card_sdiff_of_subset hS, hM,
    (by decide : simpGraphIgnoredPairs.card = 2)]

private noncomputable def simpGraphPairTerm (p : CV × CV) : ℤ :=
  (condenseWeight simpGraphRep p.1 * condenseWeight simpGraphRep p.2) •
    pairVitality simpGraphSimplifiedCap ⟨0, Or.inl (by decide)⟩ p.1 p.2

/-- Weighted pairwise vitality in `simpGraphSimplifiedCap` evaluated on an unordered pair. -/
noncomputable def simpGraphSimplifiedPairVitality :
    Sym2 (CondensedVert simpGraphLeft simpGraphReps) → ℤ :=
  Sym2.lift ⟨fun s t ↦ simpGraphPairTerm (s, t), fun s t ↦ by
    simp only [simpGraphPairTerm]; rw [Nat.mul_comm, pairVitality_simpGraphSimplifiedCap_symm]⟩

/-- Weighted all-pairs vitality in `simpGraphSimplifiedCap` equals the sum over the `38` active
ordered pairs in `simpGraphActiveOrderedPairs`. -/
theorem weightedAllPairsVitality_simpGraphSimplifiedCap_eq_sum_activeOrderedPairs :
    weightedAllPairsVitality simpGraphSimplifiedCap (condenseWeight simpGraphRep)
      ⟨0, Or.inl (by decide)⟩ = ∑ p ∈ simpGraphActiveOrderedPairs,
        (condenseWeight simpGraphRep p.1 * condenseWeight simpGraphRep p.2) •
          pairVitality simpGraphSimplifiedCap ⟨0, Or.inl (by decide)⟩ p.1 p.2 := by
  let v₀ : CV := ⟨0, Or.inl (by decide)⟩
  have hD0 (s : CV) : simpGraphPairTerm (s, s) = 0 := by simp [simpGraphPairTerm]
  have hO : ∑ p ∈ (univ.erase v₀).offDiag, simpGraphPairTerm p =
      ∑ s ∈ univ.erase v₀, ∑ t ∈ (univ.erase v₀).erase s, simpGraphPairTerm (s, t) := by
    rw [show (univ.erase v₀).offDiag = ((univ.erase v₀) ×ˢ (univ.erase v₀)).filter
      (fun p ↦ p.1 ≠ p.2) from by ext ⟨a, b⟩; simp [mem_offDiag, and_assoc],
      sum_filter, sum_product]
    exact sum_congr rfl fun s _ ↦ (sum_congr rfl fun t _ ↦ by
      by_cases h : s = t <;> simp [h, hD0]).trans
        (sum_erase (univ.erase v₀) (f := fun t ↦ simpGraphPairTerm (s, t)) (hD0 s)).symm
  have hI : (∑ p ∈ simpGraphIgnoredOrderedPairs, simpGraphPairTerm p) = 0 :=
    sum_eq_zero fun p hp ↦ by
      rcases (by simpa [simpGraphIgnoredOrderedPairs] using hp) with rfl | rfl | rfl | rfl <;>
        simp [simpGraphPairTerm, pairVitality_simpGraphSimplifiedCap_four_eight,
          pairVitality_simpGraphSimplifiedCap_eight_four,
          pairVitality_simpGraphSimplifiedCap_nine_ten,
            pairVitality_simpGraphSimplifiedCap_ten_nine]
  rw [weightedAllPairsVitality_eq_sum]
  change (∑ s ∈ univ.erase v₀, ∑ t ∈ (univ.erase v₀).erase s, simpGraphPairTerm (s, t)) =
    ∑ p ∈ simpGraphActiveOrderedPairs, simpGraphPairTerm p
  rw [← hO, ← sum_sdiff simpGraphIgnoredOrderedPairs_subset, hI, add_zero]; rfl

/-- Weighted all-pairs vitality in `simpGraphSimplifiedCap` equals twice the sum over the `19`
active unordered pairs in `simpGraphActivePairs`. -/
theorem weightedAllPairsVitality_simpGraphSimplifiedCap_eq_two_smul_sum_activePairs :
    weightedAllPairsVitality simpGraphSimplifiedCap (condenseWeight simpGraphRep)
      ⟨0, Or.inl (by decide)⟩ =
      2 • ∑ z ∈ simpGraphActivePairs, simpGraphSimplifiedPairVitality z := by
  have hM : ∀ p ∈ simpGraphActiveOrderedPairs, Sym2.mk.uncurry p ∈ simpGraphActivePairs :=
    fun ⟨a, b⟩ hp ↦ mem_sdiff.mpr ⟨mem_image.mpr ⟨(a, b), (mem_sdiff.mp hp).1, rfl⟩,
      fun h ↦ (mem_sdiff.mp hp).2 ((mem_simpGraphIgnoredOrderedPairs_iff a b).mpr h)⟩
  rw [weightedAllPairsVitality_simpGraphSimplifiedCap_eq_sum_activeOrderedPairs]
  change (∑ p ∈ simpGraphActiveOrderedPairs, simpGraphPairTerm p) =
    2 • ∑ z ∈ simpGraphActivePairs, simpGraphSimplifiedPairVitality z
  rw [← sum_fiberwise_of_maps_to hM simpGraphPairTerm, two_nsmul, ← sum_add_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  obtain ⟨hzImg, hzNot⟩ := mem_sdiff.mp hz; obtain ⟨⟨a, b⟩, habOff, hza⟩ := mem_image.mp hzImg
  rw [show Function.uncurry Sym2.mk (a, b) = s(a, b) from rfl] at hza; subst hza
  have habNe : a ≠ b := (mem_offDiag.mp habOff).2.2
  have hF : simpGraphActiveOrderedPairs.filter (fun p ↦ Sym2.mk.uncurry p = s(a, b)) =
      {(a, b), (b, a)} := by
    ext ⟨x, y⟩; simp only [mem_filter, mem_insert, mem_singleton, Prod.ext_iff]
    rw [show Function.uncurry Sym2.mk (x, y) = s(x, y) from rfl, Sym2.eq_iff]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [simpGraphActiveOrderedPairs, mem_sdiff,
      mem_simpGraphIgnoredOrderedPairs_iff]
    · exact ⟨habOff, hzNot⟩
    · exact ⟨mem_offDiag.mpr ⟨(mem_offDiag.mp habOff).2.1, (mem_offDiag.mp habOff).1,
        habNe.symm⟩, fun h' ↦ hzNot (Sym2.eq_swap ▸ h')⟩
  have hS : simpGraphPairTerm (b, a) = simpGraphPairTerm (a, b) := by
    simp only [simpGraphPairTerm]; rw [Nat.mul_comm, pairVitality_simpGraphSimplifiedCap_symm]
  rw [hF, sum_pair (fun h ↦ habNe (congrArg Prod.fst h)), hS,
    simpGraphSimplifiedPairVitality, Sym2.lift_mk]

end SimpGraphExample

end Papers.arxiv_2302_01227
