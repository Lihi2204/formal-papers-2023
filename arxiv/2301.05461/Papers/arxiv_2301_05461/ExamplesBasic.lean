module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05461.Defs

/-!
# Hypergraph Horn Functions: Equivalence, Non-Sperner, and Union-Closure Examples

Concrete examples and separating families from Section 3 of *Hypergraph Horn Functions*
(`hypergraph_horn.tex`, `arXiv:2301.05461v1`), placed strictly
inside `Papers.arxiv_2301_05461`.

## Main declarations

- **Equivalence relation example**: `eqRelHypergraphH`, `eqRelHypergraphG`,
  `evalHornCNF_circularCNF_eqRel_eq`.
- **Sperner vs. non-Sperner circular equivalence and non-circular implicate (`Fin 8`)**:
  `ex1H1`–`ex1H7`, `ex1H`, `ex1H'`, `evalHornCNF_circularCNF_ex1_eq`, `isAntichain_ex1H`,
  `not_isAntichain_ex1H'`, `isHornImplicate_ex1_noncircular`, `not_isCircularHornImplicate_ex1`.
- **Implicate sets beyond the union closure (`Fin n × Bool`)**:
  `beyondUnionPairs`, `beyondUnionUnprimed`, `beyondUnionHypergraph`, `beyondUnionTransversals`,
  `implicateSets_beyondUnionHypergraph`, `card_sdiff_beyondUnionHypergraph_unionClosure_ge`,
  `exists_beyondUnionHypergraph_sdiff_fin_three`.
- **Non-vacuous intended-domain witnesses (`Fin 8`)**:
  `exists_sperner_eq_not_sperner_circularCNF_fin_eight`,
  `exists_noncircular_hornImplicate_fin_eight`.
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Finset

/-! ### Private Set-Difference Helpers for Circular Evaluation -/

private lemma card_sdiff_ne_one_iff {V : Type*} [DecidableEq V] {E X : Finset V} :
    (E \ X).card ≠ 1 ↔ ∀ v ∈ E, E.erase v ⊆ X → v ∈ X := by
  constructor
  · intro hcard v hvE hsub
    by_contra hvX
    have hEq : E \ X = {v} := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨fun ⟨huE, huX⟩ ↦ ?_, fun hu ↦ hu ▸ ⟨hvE, hvX⟩⟩
      by_contra hne; exact huX (hsub (Finset.mem_erase.mpr ⟨hne, huE⟩))
    exact hcard (by rw [hEq, Finset.card_singleton])
  · intro hall hcard
    obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨hvE, hvX⟩ := Finset.mem_sdiff.mp (hvEq ▸ Finset.mem_singleton_self v)
    refine hvX (hall v hvE fun u hu ↦ ?_)
    obtain ⟨hne, huE⟩ := Finset.mem_erase.mp hu
    by_contra huX
    have humem : u ∈ E \ X := Finset.mem_sdiff.mpr ⟨huE, huX⟩
    rw [hvEq, Finset.mem_singleton] at humem; exact hne humem

private lemma mem_of_sdiff_ne_one_2 {V : Type*} [DecidableEq V] {E X : Finset V}
    (hcard : (E \ X).card ≠ 1) (a b v : V) (ha : a ∈ X) (hb : b ∈ X)
    (hvE : v ∈ E := by decide) (hES : E.erase v ⊆ {a, b} := by decide) : v ∈ X :=
  card_sdiff_ne_one_iff.mp hcard v hvE
    (hES.trans (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩))

private lemma mem_of_sdiff_ne_one_3 {V : Type*} [DecidableEq V] {E X : Finset V}
    (hcard : (E \ X).card ≠ 1) (a b c v : V) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hvE : v ∈ E := by decide) (hES : E.erase v ⊆ {a, b, c} := by decide) : v ∈ X :=
  card_sdiff_ne_one_iff.mp hcard v hvE (hES.trans (Finset.insert_subset_iff.mpr
    ⟨ha, Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩))

private lemma mem_of_sdiff_ne_one_4 {V : Type*} [DecidableEq V] {E X : Finset V}
    (hcard : (E \ X).card ≠ 1) (a b c d v : V) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hvE : v ∈ E := by decide) (hES : E.erase v ⊆ {a, b, c, d} := by decide) : v ∈ X :=
  card_sdiff_ne_one_iff.mp hcard v hvE (hES.trans (Finset.insert_subset_iff.mpr
    ⟨ha, Finset.insert_subset_iff.mpr
      ⟨hb, Finset.insert_subset_iff.mpr ⟨hc, Finset.singleton_subset_iff.mpr hd⟩⟩⟩))

private lemma card_pair_sdiff_ne_one_iff {V : Type*} [DecidableEq V] {a b : V} (hab : a ≠ b)
    {X : Finset V} : (({a, b} : Finset V) \ X).card ≠ 1 ↔ (a ∈ X ↔ b ∈ X) := by
  rw [card_sdiff_ne_one_iff]
  refine ⟨fun h ↦ ⟨fun ha ↦ h b (by simp) ?_, fun hb ↦ h a (by simp) ?_⟩, fun heq v hv hsub ↦ ?_⟩
  · intro x hx; rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx.2 with rfl | rfl <;> [exact ha; exact absurd rfl hx.1]
  · intro x hx; rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx.2 with rfl | rfl <;> [exact absurd rfl hx.1; exact hb]
  · rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact heq.mpr (hsub (Finset.mem_erase.mpr ⟨hab.symm, by simp⟩))
    · exact heq.mp (hsub (Finset.mem_erase.mpr ⟨hab, by simp⟩))

private lemma sup_mem_implicateSets_ex {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → Bool} {S : Finset (Finset V)} (hS : S ⊆ implicateSets f) :
    S.sup id ∈ implicateSets f := by
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_implicateSets f
  | insert I s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact union_mem_implicateSets (hS (Finset.mem_insert_self I s))
      (ih fun J hJ ↦ hS (Finset.mem_insert_of_mem hJ))

/-! ### 1. Equivalence Relation Example on `Fin 5` -/

/-- First 2-uniform hypergraph on `Fin 5` representing `{{0, 1, 2}, {3, 4}}`. -/
def eqRelHypergraphH : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {3, 4}}

lemma eqRelHypergraphH_def :
    eqRelHypergraphH = ({{0, 1}, {1, 2}, {3, 4}} : Finset (Finset (Fin 5))) := by
  unfold eqRelHypergraphH; rfl

/-- Second 2-uniform hypergraph on `Fin 5` representing `{{0, 1, 2}, {3, 4}}`. -/
def eqRelHypergraphG : Finset (Finset (Fin 5)) := {{0, 1}, {0, 2}, {3, 4}}

lemma eqRelHypergraphG_def :
    eqRelHypergraphG = ({{0, 1}, {0, 2}, {3, 4}} : Finset (Finset (Fin 5))) := by
  unfold eqRelHypergraphG; rfl

/-- Distinct 2-uniform hypergraphs `eqRelHypergraphH` and `eqRelHypergraphG` define the same
hypergraph Horn Boolean function on `Fin 5`. -/
theorem evalHornCNF_circularCNF_eqRel_eq :
    evalHornCNF (circularCNF eqRelHypergraphH) = evalHornCNF (circularCNF eqRelHypergraphG) := by
  ext X
  rw [Bool.eq_iff_iff, evalHornCNF_circularCNF_eq_true_iff, evalHornCNF_circularCNF_eq_true_iff,
    eqRelHypergraphH_def, eqRelHypergraphG_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  rw [card_pair_sdiff_ne_one_iff (by decide : (0 : Fin 5) ≠ 1),
    card_pair_sdiff_ne_one_iff (by decide : (1 : Fin 5) ≠ 2),
    card_pair_sdiff_ne_one_iff (by decide : (3 : Fin 5) ≠ 4),
    card_pair_sdiff_ne_one_iff (by decide : (0 : Fin 5) ≠ 2)]
  tauto

/-! ### 2. Non-Sperner Circular Equivalence and Non-Circular Implicate on `Fin 8` -/

/-- Hyperedge `H₁ = {0, 1, 4}` (shifted from `{1, 2, 5}`) in the `Fin 8` example. -/
def ex1H1 : Finset (Fin 8) := {0, 1, 4}

lemma ex1H1_def : ex1H1 = ({0, 1, 4} : Finset (Fin 8)) := by unfold ex1H1; rfl

/-- Hyperedge `H₂ = {3, 4, 5}` (shifted from `{4, 5, 6}`) in the `Fin 8` example. -/
def ex1H2 : Finset (Fin 8) := {3, 4, 5}

lemma ex1H2_def : ex1H2 = ({3, 4, 5} : Finset (Fin 8)) := by unfold ex1H2; rfl

/-- Hyperedge `H₃ = {2, 3, 6}` (shifted from `{3, 4, 7}`) in the `Fin 8` example. -/
def ex1H3 : Finset (Fin 8) := {2, 3, 6}

lemma ex1H3_def : ex1H3 = ({2, 3, 6} : Finset (Fin 8)) := by unfold ex1H3; rfl

/-- Hyperedge `H₄ = {1, 6, 7}` (shifted from `{2, 7, 8}`) in the `Fin 8` example. -/
def ex1H4 : Finset (Fin 8) := {1, 6, 7}

lemma ex1H4_def : ex1H4 = ({1, 6, 7} : Finset (Fin 8)) := by unfold ex1H4; rfl

/-- Hyperedge `H₅ = {0, 1, 2, 3}` (shifted from `{1, 2, 3, 4}`) in the `Fin 8` example. -/
def ex1H5 : Finset (Fin 8) := {0, 1, 2, 3}

lemma ex1H5_def : ex1H5 = ({0, 1, 2, 3} : Finset (Fin 8)) := by unfold ex1H5; rfl

/-- Hyperedge `H₆ = {0, 1, 2, 4, 5}` (shifted from `{1, 2, 3, 5, 6}`) in the `Fin 8` example. -/
def ex1H6 : Finset (Fin 8) := {0, 1, 2, 4, 5}

lemma ex1H6_def : ex1H6 = ({0, 1, 2, 4, 5} : Finset (Fin 8)) := by unfold ex1H6; rfl

/-- Hyperedge `H₇ = {0, 2, 3, 6, 7}` (shifted from `{1, 3, 4, 7, 8}`) in the `Fin 8` example. -/
def ex1H7 : Finset (Fin 8) := {0, 2, 3, 6, 7}

lemma ex1H7_def : ex1H7 = ({0, 2, 3, 6, 7} : Finset (Fin 8)) := by unfold ex1H7; rfl

/-- Sperner hypergraph `ex1H = {H₁, H₂, H₃, H₄, H₅}` on `Fin 8`. -/
def ex1H : Finset (Finset (Fin 8)) := {ex1H1, ex1H2, ex1H3, ex1H4, ex1H5}

lemma ex1H_def : ex1H = {ex1H1, ex1H2, ex1H3, ex1H4, ex1H5} := by unfold ex1H; rfl

/-- Non-Sperner hypergraph `ex1H' = {H₁, H₂, H₃, H₄, H₆, H₇}` on `Fin 8`. -/
def ex1H' : Finset (Finset (Fin 8)) := {ex1H1, ex1H2, ex1H3, ex1H4, ex1H6, ex1H7}

lemma ex1H'_def : ex1H' = {ex1H1, ex1H2, ex1H3, ex1H4, ex1H6, ex1H7} := by unfold ex1H'; rfl

private lemma ex1H'_implies_ex1H5 {X : Finset (Fin 8)}
    (h1 : (ex1H1 \ X).card ≠ 1) (h2 : (ex1H2 \ X).card ≠ 1)
    (h3 : (ex1H3 \ X).card ≠ 1) (h4 : (ex1H4 \ X).card ≠ 1)
    (h6 : (ex1H6 \ X).card ≠ 1) (h7 : (ex1H7 \ X).card ≠ 1) :
    (ex1H5 \ X).card ≠ 1 := by
  rw [card_sdiff_ne_one_iff]
  intro v hv hsub
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [ex1H5] using hv
  rcases hv' with rfl | rfl | rfl | rfl
  · have h6m := mem_of_sdiff_ne_one_2 h3 2 3 6 (hsub (by decide)) (hsub (by decide))
    have h7m := mem_of_sdiff_ne_one_2 h4 1 6 7 (hsub (by decide)) h6m
    exact mem_of_sdiff_ne_one_4 h7 2 3 6 7 0 (hsub (by decide)) (hsub (by decide)) h6m h7m
  · have h6m := mem_of_sdiff_ne_one_2 h3 2 3 6 (hsub (by decide)) (hsub (by decide))
    have h7m := mem_of_sdiff_ne_one_4 h7 0 2 3 6 7 (hsub (by decide)) (hsub (by decide))
      (hsub (by decide)) h6m
    exact mem_of_sdiff_ne_one_2 h4 6 7 1 h6m h7m
  · have h4m := mem_of_sdiff_ne_one_2 h1 0 1 4 (hsub (by decide)) (hsub (by decide))
    have h5m := mem_of_sdiff_ne_one_2 h2 3 4 5 (hsub (by decide)) h4m
    exact mem_of_sdiff_ne_one_4 h6 0 1 4 5 2 (hsub (by decide)) (hsub (by decide)) h4m h5m
  · have h4m := mem_of_sdiff_ne_one_2 h1 0 1 4 (hsub (by decide)) (hsub (by decide))
    have h5m := mem_of_sdiff_ne_one_4 h6 0 1 2 4 5 (hsub (by decide)) (hsub (by decide))
      (hsub (by decide)) h4m
    exact mem_of_sdiff_ne_one_2 h2 4 5 3 h4m h5m

private lemma ex1H_implies_ex1H6 {X : Finset (Fin 8)}
    (h1 : (ex1H1 \ X).card ≠ 1) (h2 : (ex1H2 \ X).card ≠ 1) (h5 : (ex1H5 \ X).card ≠ 1) :
    (ex1H6 \ X).card ≠ 1 := by
  rw [card_sdiff_ne_one_iff]
  intro v hv hsub
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5 := by simpa [ex1H6] using hv
  rcases hv' with rfl | rfl | rfl | rfl | rfl
  · have h3m := mem_of_sdiff_ne_one_2 h2 4 5 3 (hsub (by decide)) (hsub (by decide))
    exact mem_of_sdiff_ne_one_3 h5 1 2 3 0 (hsub (by decide)) (hsub (by decide)) h3m
  · exact mem_of_sdiff_ne_one_2 h1 0 4 1 (hsub (by decide)) (hsub (by decide))
  · have h3m := mem_of_sdiff_ne_one_2 h2 4 5 3 (hsub (by decide)) (hsub (by decide))
    exact mem_of_sdiff_ne_one_3 h5 0 1 3 2 (hsub (by decide)) (hsub (by decide)) h3m
  · exact mem_of_sdiff_ne_one_2 h1 0 1 4 (hsub (by decide)) (hsub (by decide))
  · have h3m := mem_of_sdiff_ne_one_3 h5 0 1 2 3 (hsub (by decide)) (hsub (by decide))
      (hsub (by decide))
    exact mem_of_sdiff_ne_one_2 h2 3 4 5 h3m (hsub (by decide))

private lemma ex1H_implies_ex1H7 {X : Finset (Fin 8)}
    (h3 : (ex1H3 \ X).card ≠ 1) (h4 : (ex1H4 \ X).card ≠ 1) (h5 : (ex1H5 \ X).card ≠ 1) :
    (ex1H7 \ X).card ≠ 1 := by
  rw [card_sdiff_ne_one_iff]
  intro v hv hsub
  have hv' : v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 6 ∨ v = 7 := by simpa [ex1H7] using hv
  rcases hv' with rfl | rfl | rfl | rfl | rfl
  · have h1m := mem_of_sdiff_ne_one_2 h4 6 7 1 (hsub (by decide)) (hsub (by decide))
    exact mem_of_sdiff_ne_one_3 h5 1 2 3 0 h1m (hsub (by decide)) (hsub (by decide))
  · have h1m := mem_of_sdiff_ne_one_2 h4 6 7 1 (hsub (by decide)) (hsub (by decide))
    exact mem_of_sdiff_ne_one_3 h5 0 1 3 2 (hsub (by decide)) h1m (hsub (by decide))
  · exact mem_of_sdiff_ne_one_2 h3 2 6 3 (hsub (by decide)) (hsub (by decide))
  · exact mem_of_sdiff_ne_one_2 h3 2 3 6 (hsub (by decide)) (hsub (by decide))
  · have h1m := mem_of_sdiff_ne_one_3 h5 0 2 3 1 (hsub (by decide)) (hsub (by decide))
      (hsub (by decide))
    exact mem_of_sdiff_ne_one_2 h4 1 6 7 h1m (hsub (by decide))

/-- The Sperner hypergraph `ex1H` and non-Sperner hypergraph `ex1H'` represent the exact same
hypergraph Horn function on `Fin 8`. -/
theorem evalHornCNF_circularCNF_ex1_eq :
    evalHornCNF (circularCNF ex1H) = evalHornCNF (circularCNF ex1H') := by
  ext X
  rw [Bool.eq_iff_iff, evalHornCNF_circularCNF_eq_true_iff, evalHornCNF_circularCNF_eq_true_iff]
  simp only [ex1H, ex1H', Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ?_, fun ⟨h1, h2, h3, h4, h6, h7⟩ ↦ ?_⟩
  · exact ⟨h1, h2, h3, h4, ex1H_implies_ex1H6 h1 h2 h5, ex1H_implies_ex1H7 h3 h4 h5⟩
  · exact ⟨h1, h2, h3, h4, ex1H'_implies_ex1H5 h1 h2 h3 h4 h6 h7⟩

private lemma ex1H_not_subset_of_ne {A B : Finset (Fin 8)}
    (hA : A ∈ ex1H) (hB : B ∈ ex1H) (hne : A ≠ B) : ¬ A ⊆ B := by
  simp only [ex1H, Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | decide

/-- `ex1H` is a Sperner antichain under inclusion. -/
theorem isAntichain_ex1H : IsAntichain (· ⊆ ·) (ex1H : Set (Finset (Fin 8))) :=
  fun _ hA _ hB hne hsub ↦ ex1H_not_subset_of_ne hA hB hne hsub

/-- `ex1H'` is not a Sperner antichain under inclusion (`ex1H1 ⊂ ex1H6`). -/
theorem not_isAntichain_ex1H' : ¬ IsAntichain (· ⊆ ·) (ex1H' : Set (Finset (Fin 8))) := by
  intro h
  exact h (Finset.mem_coe.mpr (by simp [ex1H'])) (Finset.mem_coe.mpr (by simp [ex1H']))
    (by decide : ex1H1 ≠ ex1H6) (by decide : ex1H1 ⊆ ex1H6)

/-- The hypergraph Horn function `evalHornCNF (circularCNF ex1H)` admits a non-circular Horn
implicate: `{0, 4, 5} → 2` is an implicate, whereas `{2, 4, 5} → 0` is not. -/
theorem isHornImplicate_ex1_noncircular :
    IsHornImplicate (evalHornCNF (circularCNF ex1H)) ({0, 4, 5}, 2) ∧
      ¬ IsHornImplicate (evalHornCNF (circularCNF ex1H)) ({2, 4, 5}, 0) := by
  refine ⟨?_, ?_⟩
  · rw [isHornImplicate_iff]
    refine ⟨by decide, fun T hT hsub ↦ ?_⟩
    rw [mem_trueFinset_iff, evalHornCNF_circularCNF_eq_true_iff] at hT
    have h1 := mem_of_sdiff_ne_one_2 (hT ex1H1 (by simp [ex1H])) 0 4 1
      (hsub (by decide)) (hsub (by decide))
    have h3 := mem_of_sdiff_ne_one_2 (hT ex1H2 (by simp [ex1H])) 4 5 3
      (hsub (by decide)) (hsub (by decide))
    exact mem_of_sdiff_ne_one_3 (hT ex1H5 (by simp [ex1H])) 0 1 3 2 (hsub (by decide)) h1 h3
  · intro him
    rw [isHornImplicate_iff] at him
    have htrue : ({2, 3, 4, 5, 6} : Finset (Fin 8)) ∈
        trueFinset (evalHornCNF (circularCNF ex1H)) := by
      rw [mem_trueFinset_iff, evalHornCNF_circularCNF_eq_true_iff]
      intro E hE; simp only [ex1H, Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl <;> decide
    exact absurd (him.2 {2, 3, 4, 5, 6} htrue (by decide)) (by decide)

/-- `{0, 4, 5} → 2` is not a circular Horn implicate of `evalHornCNF (circularCNF ex1H)`. -/
theorem not_isCircularHornImplicate_ex1 :
    ¬ IsCircularHornImplicate (evalHornCNF (circularCNF ex1H)) ({0, 4, 5}, 2) := by
  intro hcirc
  rw [isCircularHornImplicate_iff] at hcirc
  have him := hcirc.2 0 (by decide)
  have heq : (insert (2 : Fin 8) ({0, 4, 5} : Finset (Fin 8))).erase 0 = {2, 4, 5} := by decide
  rw [heq] at him
  exact isHornImplicate_ex1_noncircular.2 him

/-! ### 3. Exponential Separation of Implicate Sets Beyond Union Closure (`Fin n × Bool`) -/

/-- The `n` matching pairs `{(i, false), (i, true)}` on `Fin n × Bool`. -/
def beyondUnionPairs (n : ℕ) : Finset (Finset (Fin n × Bool)) :=
  Finset.univ.image fun i ↦ {(i, false), (i, true)}

lemma beyondUnionPairs_def (n : ℕ) :
    beyondUnionPairs n = Finset.univ.image fun i : Fin n ↦ {(i, false), (i, true)} := by
  unfold beyondUnionPairs; rfl

@[simp, grind =]
lemma mem_beyondUnionPairs_iff {n : ℕ} {E : Finset (Fin n × Bool)} :
    E ∈ beyondUnionPairs n ↔ ∃ i : Fin n, {(i, false), (i, true)} = E := by
  simp [beyondUnionPairs_def]

/-- The unprimed vertex set `{(i, false) | i : Fin n}` on `Fin n × Bool`. -/
def beyondUnionUnprimed (n : ℕ) : Finset (Fin n × Bool) :=
  Finset.univ.image fun i ↦ (i, false)

lemma beyondUnionUnprimed_def (n : ℕ) :
    beyondUnionUnprimed n = Finset.univ.image fun i ↦ (i, false) := by
  unfold beyondUnionUnprimed; rfl

@[simp, grind =]
lemma mem_beyondUnionUnprimed_iff {n : ℕ} {x : Fin n × Bool} :
    x ∈ beyondUnionUnprimed n ↔ x.2 = false := by
  rcases x with ⟨i, b⟩; cases b <;> simp [beyondUnionUnprimed_def]

/-- The defining hypergraph `beyondUnionHypergraph n` with `n + 1` hyperedges on `Fin n × Bool`. -/
def beyondUnionHypergraph (n : ℕ) : Finset (Finset (Fin n × Bool)) :=
  insert (beyondUnionUnprimed n) (beyondUnionPairs n)

lemma beyondUnionHypergraph_def (n : ℕ) :
    beyondUnionHypergraph n = insert (beyondUnionUnprimed n) (beyondUnionPairs n) := by
  unfold beyondUnionHypergraph; rfl

@[simp, grind =]
lemma mem_beyondUnionHypergraph_iff {n : ℕ} {E : Finset (Fin n × Bool)} :
    E ∈ beyondUnionHypergraph n ↔ E = beyondUnionUnprimed n ∨ E ∈ beyondUnionPairs n := by
  simp [beyondUnionHypergraph_def]

/-- The family of transversals of `beyondUnionPairs n` on `Fin n × Bool`. -/
def beyondUnionTransversals (n : ℕ) : Finset (Finset (Fin n × Bool)) :=
  Finset.univ.filter fun Z ↦ ∀ i : Fin n, (i, false) ∈ Z ∨ (i, true) ∈ Z

lemma beyondUnionTransversals_def (n : ℕ) :
    beyondUnionTransversals n =
      Finset.univ.filter fun Z ↦ ∀ i : Fin n, (i, false) ∈ Z ∨ (i, true) ∈ Z := by
  unfold beyondUnionTransversals; rfl

@[simp, grind =]
lemma mem_beyondUnionTransversals_iff {n : ℕ} {Z : Finset (Fin n × Bool)} :
    Z ∈ beyondUnionTransversals n ↔ ∀ i : Fin n, (i, false) ∈ Z ∨ (i, true) ∈ Z := by
  simp [beyondUnionTransversals_def]

private lemma evalHornCNF_beyondUnion_true_iff {n : ℕ} {T : Finset (Fin n × Bool)} :
    evalHornCNF (circularCNF (beyondUnionHypergraph n)) T = true ↔
      (∀ i : Fin n, (i, false) ∈ T ↔ (i, true) ∈ T) ∧
        (beyondUnionUnprimed n \ T).card ≠ 1 := by
  rw [evalHornCNF_circularCNF_eq_true_iff]
  refine ⟨fun hall ↦ ⟨fun i ↦ (card_pair_sdiff_ne_one_iff (by simp)).mp
      (hall _ (mem_beyondUnionHypergraph_iff.mpr (Or.inr (mem_beyondUnionPairs_iff.mpr ⟨i, rfl⟩)))),
      hall _ (mem_beyondUnionHypergraph_iff.mpr (Or.inl rfl))⟩, fun ⟨hpairs, hunp⟩ E hE ↦ ?_⟩
  rcases mem_beyondUnionHypergraph_iff.mp hE with rfl | hpair
  · exact hunp
  · obtain ⟨i, rfl⟩ := mem_beyondUnionPairs_iff.mp hpair
    exact (card_pair_sdiff_ne_one_iff (by simp)).mpr (hpairs i)

private lemma sup_filter_beyondUnionPairs {n : ℕ} {S : Finset (Fin n × Bool)}
    (hpairs : ∀ i : Fin n, (i, false) ∈ S ↔ (i, true) ∈ S) :
    ((beyondUnionPairs n).filter (· ⊆ S)).sup id = S := by
  ext ⟨i, b⟩
  simp only [Finset.mem_sup, id_eq, Finset.mem_filter, mem_beyondUnionPairs_iff]
  refine ⟨fun ⟨_, ⟨_, hsub⟩, hmem⟩ ↦ hsub hmem, fun hmem ↦ ⟨{(i, false), (i, true)},
    ⟨⟨i, rfl⟩, fun x hx ↦ ?_⟩, by cases b <;> simp⟩⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · cases b <;> [exact hmem; exact (hpairs i).mpr hmem]
  · cases b <;> [exact (hpairs i).mp hmem; exact hmem]

private lemma mem_unionClosure_beyondUnion_iff {n : ℕ} {S : Finset (Fin n × Bool)} :
    S ∈ (beyondUnionHypergraph n ∪ beyondUnionTransversals n).unionClosure ↔
      (∀ i : Fin n, (i, false) ∈ S ↔ (i, true) ∈ S) ∨
        ∀ i : Fin n, (i, false) ∈ S ∨ (i, true) ∈ S := by
  rw [mem_unionClosure_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩
    by_cases hex : ∃ Z ∈ F, ∀ i : Fin n, (i, false) ∈ Z ∨ (i, true) ∈ Z
    · obtain ⟨Z, hZF, hZ⟩ := hex
      exact Or.inr fun i ↦ (hZ i).imp (fun h ↦ Finset.le_sup (f := id) hZF h)
        (fun h ↦ Finset.le_sup (f := id) hZF h)
    · push Not at hex; refine Or.inl fun i ↦ ?_
      have hpair : ∀ E ∈ F, (i, false) ∈ E ↔ (i, true) ∈ E := by
        intro E hEF
        rcases Finset.mem_union.mp (hF hEF) with hH | htr
        · rcases mem_beyondUnionHypergraph_iff.mp hH with rfl | hp
          · exfalso; obtain ⟨j, hj⟩ := hex _ hEF; exact hj.1 (mem_beyondUnionUnprimed_iff.mpr rfl)
          · obtain ⟨j, rfl⟩ := mem_beyondUnionPairs_iff.mp hp; simp
        · exfalso; obtain ⟨j, hj⟩ := hex _ hEF
          rcases mem_beyondUnionTransversals_iff.mp htr j with h1 | h2
          · exact hj.1 h1
          · exact hj.2 h2
      simp only [Finset.mem_sup, id_eq]
      exact ⟨fun ⟨E, hEF, hE⟩ ↦ ⟨E, hEF, (hpair E hEF).mp hE⟩,
        fun ⟨E, hEF, hE⟩ ↦ ⟨E, hEF, (hpair E hEF).mpr hE⟩⟩
  · rintro (hpairs | htr)
    · exact ⟨(beyondUnionPairs n).filter (· ⊆ S), fun E hE ↦ Finset.mem_union_left _
        (mem_beyondUnionHypergraph_iff.mpr (Or.inr (Finset.mem_filter.mp hE).1)),
        sup_filter_beyondUnionPairs hpairs⟩
    · exact ⟨{S}, Finset.singleton_subset_iff.mpr
        (Finset.mem_union_right _ (mem_beyondUnionTransversals_iff.mpr htr)), Finset.sup_singleton⟩

private lemma beyondUnionTransversals_subset_implicateSets (n : ℕ) :
    beyondUnionTransversals n ⊆
      implicateSets (evalHornCNF (circularCNF (beyondUnionHypergraph n))) := by
  intro Z hZ; rw [mem_beyondUnionTransversals_iff] at hZ
  rw [mem_implicateSets_iff, isImplicateSet_iff]
  rintro ⟨i₀, b₀⟩ hi₀; rw [isHornImplicate_iff]
  refine ⟨Finset.notMem_erase _ _, fun T hT hsub ↦ ?_⟩
  rw [mem_trueFinset_iff, evalHornCNF_beyondUnion_true_iff] at hT
  by_contra hi₀T
  have hfalse0 : (i₀, false) ∉ T := fun h ↦ by
    cases b₀ <;> [exact hi₀T h; exact hi₀T ((hT.1 i₀).mp h)]
  have hother : ∀ j : Fin n, j ≠ i₀ → (j, false) ∈ T := by
    intro j hj
    rcases hZ j with hjf | hjt
    · exact hsub (Finset.mem_erase.mpr ⟨fun h ↦ hj (congrArg Prod.fst h), hjf⟩)
    · exact (hT.1 j).mpr (hsub (Finset.mem_erase.mpr ⟨fun h ↦ hj (congrArg Prod.fst h), hjt⟩))
  have hEq : beyondUnionUnprimed n \ T = {(i₀, false)} := by
    ext ⟨j, c⟩
    simp only [Finset.mem_sdiff, mem_beyondUnionUnprimed_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hjT⟩; refine ⟨?_, rfl⟩; by_contra hne; exact hjT (hother j hne)
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, hfalse0⟩
  exact hT.2 (by rw [hEq, Finset.card_singleton])

/-- Exact characterization of all implicate sets of
`evalHornCNF (circularCNF (beyondUnionHypergraph n))` for every `n : ℕ`. -/
theorem implicateSets_beyondUnionHypergraph (n : ℕ) :
    implicateSets (evalHornCNF (circularCNF (beyondUnionHypergraph n))) =
      (beyondUnionHypergraph n ∪ beyondUnionTransversals n).unionClosure := by
  ext I; rw [mem_unionClosure_beyondUnion_iff]
  constructor
  · intro hI
    by_cases htr : ∀ i : Fin n, (i, false) ∈ I ∨ (i, true) ∈ I
    · exact Or.inr htr
    · push Not at htr; obtain ⟨i₀, hi₀f, hi₀t⟩ := htr
      refine Or.inl fun i ↦ ?_
      have hstep : ∀ b : Bool, (i, b) ∈ I → (i, !b) ∈ I := by
        intro b hib
        have hne : i ≠ i₀ := fun heq ↦ by subst heq; cases b <;> [exact hi₀f hib; exact hi₀t hib]
        let T : Finset (Fin n × Bool) :=
          Finset.univ.filter fun p : Fin n × Bool ↦ p.1 ≠ i ∧ p.1 ≠ i₀
        have hTmem : T ∈ trueFinset (evalHornCNF (circularCNF (beyondUnionHypergraph n))) := by
          rw [mem_trueFinset_iff, evalHornCNF_beyondUnion_true_iff]
          refine ⟨fun j ↦ by simp [T], ?_⟩
          have hEq : beyondUnionUnprimed n \ T = {(i, false), (i₀, false)} := by
            ext ⟨j, c⟩
            simp only [T, Finset.mem_sdiff, mem_beyondUnionUnprimed_iff, Finset.mem_filter,
              Finset.mem_univ, true_and, not_and, not_not, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, hj⟩
              by_cases hji : j = i
              · exact Or.inl ⟨hji, rfl⟩
              · exact Or.inr ⟨hj hji, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hne.symm]
          rw [hEq, Finset.card_pair (by intro h; exact hne (congrArg Prod.fst h))]; decide
        by_contra hnot
        have hsub : I.erase (i, b) ⊆ T := by
          rintro ⟨j, c⟩ hj; obtain ⟨hjc, hjI⟩ := Finset.mem_erase.mp hj
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hji ↦ ?_, fun hji₀ ↦ ?_⟩
          · subst hji; cases b <;> cases c <;> first | exact absurd rfl hjc | exact absurd hjI hnot
          · subst hji₀; cases c <;> [exact hi₀f hjI; exact hi₀t hjI]
        have hibT : (i, b) ∈ T :=
          (isHornImplicate_iff.mp ((mem_implicateSets_iff.mp hI) (i, b) hib)).2 T hTmem hsub
        simp [T] at hibT
      exact ⟨fun hf ↦ hstep false hf, fun ht ↦ hstep true ht⟩
  · rintro (hpairs | htr)
    · rw [← sup_filter_beyondUnionPairs hpairs]
      exact sup_mem_implicateSets_ex fun E hE ↦ subset_implicateSets_circularCNF _
        (mem_beyondUnionHypergraph_iff.mpr (Or.inr (Finset.mem_filter.mp hE).1))
    · exact beyondUnionTransversals_subset_implicateSets n
        (mem_beyondUnionTransversals_iff.mpr htr)

private lemma mem_beyondUnionHypergraph_unionClosure_imp {n : ℕ} {S : Finset (Fin n × Bool)}
    (hS : S ∈ (beyondUnionHypergraph n).unionClosure) :
    ∀ i : Fin n, (i, true) ∈ S → (i, false) ∈ S := by
  obtain ⟨F, hFH, rfl⟩ := mem_unionClosure_iff.mp hS
  intro i hi; simp only [Finset.mem_sup, id_eq] at hi ⊢
  obtain ⟨E, hEF, hiE⟩ := hi; refine ⟨E, hEF, ?_⟩
  rcases mem_beyondUnionHypergraph_iff.mp (hFH hEF) with rfl | hp
  · have hfalse := mem_beyondUnionUnprimed_iff.mp hiE; simp at hfalse
  · obtain ⟨j, rfl⟩ := mem_beyondUnionPairs_iff.mp hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hiE
    rcases hiE with h | h
    · have hfalse := congrArg Prod.snd h; simp at hfalse
    · have hji : j = i := (congrArg Prod.fst h).symm; subst hji; simp

private def beyondUnionLift {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n × Bool) :=
  Finset.univ.image fun i ↦ (i, decide (i ∈ A))

private lemma beyondUnionLift_injective (n : ℕ) :
    Function.Injective (beyondUnionLift (n := n)) := by
  intro A B hEq; ext i
  have hmem : (i, true) ∈ beyondUnionLift A ↔ (i, true) ∈ beyondUnionLift B := by rw [hEq]
  simpa [beyondUnionLift] using hmem

/-- Exponential separation for `beyondUnionHypergraph n`: at least `2 ^ n - 1` implicate sets do
not lie in the union closure of the defining hypergraph. -/
theorem card_sdiff_beyondUnionHypergraph_unionClosure_ge (n : ℕ) :
    2 ^ n - 1 ≤
      (implicateSets (evalHornCNF (circularCNF (beyondUnionHypergraph n))) \
        (beyondUnionHypergraph n).unionClosure).card := by
  let fam : Finset (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).erase ∅
  have hcard_fam : fam.card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hsub : fam.image beyondUnionLift ⊆
      implicateSets (evalHornCNF (circularCNF (beyondUnionHypergraph n))) \
        (beyondUnionHypergraph n).unionClosure := by
    intro Z hZ; obtain ⟨A, hAfam, rfl⟩ := Finset.mem_image.mp hZ
    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hAfam).1
    rw [Finset.mem_sdiff]; refine ⟨?_, ?_⟩
    · rw [implicateSets_beyondUnionHypergraph, mem_unionClosure_beyondUnion_iff]
      refine Or.inr fun i ↦ ?_
      by_cases hiA : i ∈ A
      · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hiA]⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hiA]⟩)
    · intro huc; obtain ⟨i, hiA⟩ := hAne
      have hif := mem_beyondUnionHypergraph_unionClosure_imp huc i
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hiA]⟩)
      rw [beyondUnionLift, Finset.mem_image] at hif
      obtain ⟨j, -, hj⟩ := hif; obtain ⟨rfl, hdec⟩ := Prod.mk.inj hj; simp [hiA] at hdec
  calc
    2 ^ n - 1 = fam.card := hcard_fam.symm
    _ = (fam.image beyondUnionLift).card :=
        (Finset.card_image_of_injective fam (beyondUnionLift_injective n)).symm
    _ ≤ (implicateSets (evalHornCNF (circularCNF (beyondUnionHypergraph n))) \
          (beyondUnionHypergraph n).unionClosure).card := Finset.card_le_card hsub

/-- Concrete `n = 3` witness for `beyondUnionHypergraph`: `{(0, true), (1, true), (2, true)}` is
an implicate set outside `(beyondUnionHypergraph 3).unionClosure`, and at least `7` implicate sets
lie outside the union closure. -/
theorem exists_beyondUnionHypergraph_sdiff_fin_three :
    ∃ Z : Finset (Fin 3 × Bool),
      Z ∈ implicateSets (evalHornCNF (circularCNF (beyondUnionHypergraph 3))) ∧
        Z ∉ (beyondUnionHypergraph 3).unionClosure ∧
        7 ≤ (implicateSets (evalHornCNF (circularCNF (beyondUnionHypergraph 3))) \
          (beyondUnionHypergraph 3).unionClosure).card := by
  refine ⟨Finset.univ.image fun i : Fin 3 ↦ (i, true), ?_, ?_, ?_⟩
  · rw [implicateSets_beyondUnionHypergraph, mem_unionClosure_beyondUnion_iff]
    exact Or.inr fun i ↦ Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · intro huc
    have hfalse := mem_beyondUnionHypergraph_unionClosure_imp huc 0
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    simp at hfalse
  · simpa using card_sdiff_beyondUnionHypergraph_unionClosure_ge 3

/-! ### 4. Non-Vacuous Intended-Domain Witnesses (`Fin 8`) -/

/-- Joint intended-domain witness on `Fin 8`: there exist hypergraphs `H` and `H'` with `H`
Sperner, `H'` non-Sperner, and both defining the same non-constant hypergraph Horn function. -/
theorem exists_sperner_eq_not_sperner_circularCNF_fin_eight :
    ∃ H H' : Finset (Finset (Fin 8)),
      IsAntichain (· ⊆ ·) (H : Set (Finset (Fin 8))) ∧
        ¬ IsAntichain (· ⊆ ·) (H' : Set (Finset (Fin 8))) ∧
        evalHornCNF (circularCNF H) = evalHornCNF (circularCNF H') ∧
        evalHornCNF (circularCNF H) ∅ = true ∧
        evalHornCNF (circularCNF H) {0, 1} = false :=
  ⟨ex1H, ex1H', isAntichain_ex1H, not_isAntichain_ex1H', evalHornCNF_circularCNF_ex1_eq,
    by
      rw [evalHornCNF_circularCNF_eq_true_iff]; intro E hE
      simp only [ex1H, Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl <;> decide,
    by rw [evalHornCNF_circularCNF_eq_false_iff]; exact ⟨ex1H1, by simp [ex1H], by decide⟩⟩

/-- Joint intended-domain witness on `Fin 8`: there exists a hypergraph Horn function `h`
admitting a non-circular Horn implicate `(B, v)` (`u ∈ B` with `((B ∪ {v}) \ {u}, u)` not an
implicate, hence `¬ IsCircularHornImplicate h (B, v)`). -/
theorem exists_noncircular_hornImplicate_fin_eight :
    ∃ (h : Finset (Fin 8) → Bool) (B : Finset (Fin 8)) (v u : Fin 8),
      IsHypergraphHorn h ∧ u ∈ B ∧
        IsHornImplicate h (B, v) ∧ ¬ IsHornImplicate h ((insert v B).erase u, u) ∧
        ¬ IsCircularHornImplicate h (B, v) :=
  ⟨evalHornCNF (circularCNF ex1H), {0, 4, 5}, 2, 0, ⟨ex1H, rfl⟩, by decide,
    isHornImplicate_ex1_noncircular.1, by
      have heq : (insert (2 : Fin 8) ({0, 4, 5} : Finset (Fin 8))).erase 0 = {2, 4, 5} := by decide
      rw [heq]; exact isHornImplicate_ex1_noncircular.2,
    not_isCircularHornImplicate_ex1⟩

end Papers.arxiv_2301_05461
