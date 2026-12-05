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

public import Mathlib.Combinatorics.Matroid.Circuit
public import Papers.arxiv_2301_05461.Defs
public import Papers.arxiv_2301_05461.RealizersAndGenerators

/-!
# Hypergraph Horn Functions: Non-Matroid Self Implicate-Dual Example on `Fin 5`

Formalization of Example `\label{ex-fi=f}` from Section 4 of *Hypergraph Horn Functions*
(`hypergraph_horn.tex`, `arXiv:2301.05461v1`), placed strictly
inside `Papers.arxiv_2301_05461`.

## Main declarations

- **Hypergraph definition**: `exSelfDualH`, `exSelfDualH_def`.
- **True sets, implicate sets, and self implicate-duality**:
  `trueFinset_exSelfDualH`, `implicateSets_exSelfDualH`, `implicateDual_exSelfDualH`.
- **Failure of Sperner and matroid circuit representations**:
  `not_exists_isAntichain_circularCNF_exSelfDualH`,
  `not_circuitAxiomC_standardGenerator_exSelfDualH`,
  `not_exists_circuitAxiomC_circularCNF_exSelfDualH`,
  `not_exists_isMatroidCircuitFamily_circularCNF_exSelfDualH`,
  `not_exists_matroid_circularCNF_exSelfDualH`.
- **Joint intended-domain witness**: `exists_nontrivial_selfImplicateDual_fin_five`.
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Finset

/-! ### Private Set-Difference and `Fin 5` Helpers -/

private lemma compl_eq_iff_eq_compl {α : Type*} [Fintype α] [DecidableEq α] {A B : Finset α} :
    Aᶜ = B ↔ A = Bᶜ :=
  ⟨fun h ↦ by rw [← compl_compl A, h], fun h ↦ by rw [h, compl_compl]⟩

private lemma card_sdiff_ne_one_iff {V : Type*} [DecidableEq V] {E X : Finset V} :
    (E \ X).card ≠ 1 ↔ ∀ v ∈ E, E.erase v ⊆ X → v ∈ X := by
  constructor
  · intro hcard v hvE hsub
    by_contra hvX
    have hEq : E \ X = {v} := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨fun ⟨huE, huX⟩ ↦ ?_, fun hu ↦ hu ▸ ⟨hvE, hvX⟩⟩
      by_contra hne
      exact huX (hsub (Finset.mem_erase.mpr ⟨hne, huE⟩))
    exact hcard (by rw [hEq, Finset.card_singleton])
  · intro hall hcard
    obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨hvE, hvX⟩ := Finset.mem_sdiff.mp (hvEq ▸ Finset.mem_singleton_self v)
    refine hvX (hall v hvE fun u hu ↦ ?_)
    obtain ⟨hne, huE⟩ := Finset.mem_erase.mp hu
    by_contra huX
    have humem : u ∈ E \ X := Finset.mem_sdiff.mpr ⟨huE, huX⟩
    rw [hvEq, Finset.mem_singleton] at humem
    exact hne humem

private lemma mem_of_sdiff_ne_one_2 {V : Type*} [DecidableEq V] {E X : Finset V}
    {a b v : V} (hcard : (E \ X).card ≠ 1) (ha : a ∈ X) (hb : b ∈ X)
    (hvE : v ∈ E) (hES : E.erase v ⊆ {a, b}) :
    v ∈ X :=
  card_sdiff_ne_one_iff.mp hcard v hvE
    (hES.trans (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩))

private lemma mem_of_sdiff_ne_one_3 {V : Type*} [DecidableEq V] {E X : Finset V}
    {a b c v : V} (hcard : (E \ X).card ≠ 1) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hvE : v ∈ E) (hES : E.erase v ⊆ {a, b, c}) :
    v ∈ X :=
  card_sdiff_ne_one_iff.mp hcard v hvE (hES.trans (Finset.insert_subset_iff.mpr
    ⟨ha, Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩))

private lemma card_pair_sdiff_ne_one_iff {V : Type*} [DecidableEq V] {a b : V} (hab : a ≠ b)
    {X : Finset V} :
    (({a, b} : Finset V) \ X).card ≠ 1 ↔ (a ∈ X ↔ b ∈ X) := by
  rw [card_sdiff_ne_one_iff]
  constructor
  · intro h
    refine ⟨fun ha ↦ h b (by simp) ?_, fun hb ↦ h a (by simp) ?_⟩
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.2 with rfl | rfl
      · exact ha
      · exact absurd rfl hx.1
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.2 with rfl | rfl
      · exact absurd rfl hx.1
      · exact hb
  · intro heq v hv hsub
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact heq.mpr (hsub (Finset.mem_erase.mpr ⟨hab.symm, by simp⟩))
    · exact heq.mp (hsub (Finset.mem_erase.mpr ⟨hab, by simp⟩))

private lemma fin_five_eq_of_mem_pred {T : Finset (Fin 5)}
    (p0 p1 p2 p3 p4 : Prop)
    (h0 : (0 : Fin 5) ∈ T ↔ p0) (h1 : (1 : Fin 5) ∈ T ↔ p1) (h2 : (2 : Fin 5) ∈ T ↔ p2)
    (h3 : (3 : Fin 5) ∈ T ↔ p3) (h4 : (4 : Fin 5) ∈ T ↔ p4)
    {S : Finset (Fin 5)}
    (hs0 : (0 : Fin 5) ∈ S ↔ p0) (hs1 : (1 : Fin 5) ∈ S ↔ p1) (hs2 : (2 : Fin 5) ∈ S ↔ p2)
    (hs3 : (3 : Fin 5) ∈ S ↔ p3) (hs4 : (4 : Fin 5) ∈ S ↔ p4) :
    T = S := by
  ext x
  fin_cases x <;> simp [h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4]

/-! ### Example `\label{ex-fi=f}`: Self Implicate-Dual Hypergraph on `Fin 5` -/

/-- Self implicate-dual hypergraph `exSelfDualH` on `Fin 5` (elements `1..5` shifted to `0..4`). -/
def exSelfDualH : Finset (Finset (Fin 5)) :=
  {∅, {0, 1, 2}, {3, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}, Finset.univ}

lemma exSelfDualH_def :
    exSelfDualH =
      ({∅, {0, 1, 2}, {3, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}, Finset.univ} :
        Finset (Finset (Fin 5))) := by
  unfold exSelfDualH; rfl

private lemma mem_complFamily_exSelfDualH_iff {T : Finset (Fin 5)} :
    T ∈ exSelfDualH.complFamily ↔
      T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {0, 1, 2} ∨ T = {3, 4} ∨ T = Finset.univ := by
  rw [mem_complFamily_iff]
  simp only [exSelfDualH, Finset.mem_insert, Finset.mem_singleton, compl_eq_iff_eq_compl]
  have h0 : (∅ : Finset (Fin 5))ᶜ = Finset.univ := by decide
  have h1 : ({0, 1, 2} : Finset (Fin 5))ᶜ = {3, 4} := by decide
  have h2 : ({3, 4} : Finset (Fin 5))ᶜ = {0, 1, 2} := by decide
  have h3 : ({0, 1, 3, 4} : Finset (Fin 5))ᶜ = {2} := by decide
  have h4 : ({0, 2, 3, 4} : Finset (Fin 5))ᶜ = {1} := by decide
  have h5 : ({1, 2, 3, 4} : Finset (Fin 5))ᶜ = {0} := by decide
  have h6 : (Finset.univ : Finset (Fin 5))ᶜ = ∅ := by decide
  rw [h0, h1, h2, h3, h4, h5, h6]
  tauto

/-- The family of true sets of `evalHornCNF (circularCNF exSelfDualH)` equals
`exSelfDualH.complFamily`. -/
theorem trueFinset_exSelfDualH :
    trueFinset (evalHornCNF (circularCNF exSelfDualH)) = exSelfDualH.complFamily := by
  ext T
  rw [mem_trueFinset_iff, mem_complFamily_exSelfDualH_iff]
  constructor
  · intro hT
    rw [evalHornCNF_circularCNF_eq_true_iff] at hT
    have h34 : (3 : Fin 5) ∈ T ↔ (4 : Fin 5) ∈ T :=
      (card_pair_sdiff_ne_one_iff (by decide : (3 : Fin 5) ≠ 4)).mp
        (hT {3, 4} (by simp [exSelfDualH]))
    by_cases h3 : (3 : Fin 5) ∈ T
    · have h4 : (4 : Fin 5) ∈ T := h34.mp h3
      have h0134 : (({0, 1, 3, 4} : Finset (Fin 5)) \ T).card ≠ 1 :=
        hT {0, 1, 3, 4} (by simp [exSelfDualH])
      have h0234 : (({0, 2, 3, 4} : Finset (Fin 5)) \ T).card ≠ 1 :=
        hT {0, 2, 3, 4} (by simp [exSelfDualH])
      have h01 : (0 : Fin 5) ∈ T ↔ (1 : Fin 5) ∈ T :=
        ⟨fun h0 ↦ mem_of_sdiff_ne_one_3 h0134 h0 h3 h4 (by decide) (by decide),
          fun h1 ↦ mem_of_sdiff_ne_one_3 h0134 h1 h3 h4 (by decide) (by decide)⟩
      have h02 : (0 : Fin 5) ∈ T ↔ (2 : Fin 5) ∈ T :=
        ⟨fun h0 ↦ mem_of_sdiff_ne_one_3 h0234 h0 h3 h4 (by decide) (by decide),
          fun h2 ↦ mem_of_sdiff_ne_one_3 h0234 h2 h3 h4 (by decide) (by decide)⟩
      by_cases h0 : (0 : Fin 5) ∈ T
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
        exact fin_five_eq_of_mem_pred True True True True True
          (by simp [h0]) (by simp [h01.mp h0]) (by simp [h02.mp h0]) (by simp [h3]) (by simp [h4])
          (by simp) (by simp) (by simp) (by simp) (by simp)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        exact fin_five_eq_of_mem_pred False False False True True
          (by simp [h0]) (by simp [mt h01.mpr h0]) (by simp [mt h02.mpr h0])
          (by simp [h3]) (by simp [h4])
          (by decide) (by decide) (by decide) (by decide) (by decide)
    · have h4 : (4 : Fin 5) ∉ T := fun h ↦ h3 (h34.mpr h)
      have h012 : (({0, 1, 2} : Finset (Fin 5)) \ T).card ≠ 1 :=
        hT {0, 1, 2} (by simp [exSelfDualH])
      by_cases h0 : (0 : Fin 5) ∈ T <;>
        by_cases h1 : (1 : Fin 5) ∈ T <;>
        by_cases h2 : (2 : Fin 5) ∈ T
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        exact fin_five_eq_of_mem_pred True True True False False
          (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4])
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (mem_of_sdiff_ne_one_2 h012 h0 h1 (by decide) (by decide)) h2
      · exact absurd (mem_of_sdiff_ne_one_2 h012 h0 h2 (by decide) (by decide)) h1
      · refine Or.inr (Or.inl ?_)
        exact fin_five_eq_of_mem_pred True False False False False
          (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4])
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (mem_of_sdiff_ne_one_2 h012 h1 h2 (by decide) (by decide)) h0
      · refine Or.inr (Or.inr (Or.inl ?_))
        exact fin_five_eq_of_mem_pred False True False False False
          (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4])
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        exact fin_five_eq_of_mem_pred False False True False False
          (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4])
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · refine Or.inl ?_
        exact fin_five_eq_of_mem_pred False False False False False
          (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4])
          (by decide) (by decide) (by decide) (by decide) (by decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [evalHornCNF_circularCNF_eq_true_iff] <;> decide

private lemma card_sdiff_ne_one_of_true_exSelfDualH {I T : Finset (Fin 5)}
    (hI : I ∈ implicateSets (evalHornCNF (circularCNF exSelfDualH)))
    (hT : T ∈ exSelfDualH.complFamily) :
    (I \ T).card ≠ 1 :=
  card_sdiff_ne_one_of_mem_implicateSets hI (trueFinset_exSelfDualH ▸ hT)

private lemma mem_exSelfDualH_of_sdiff_ne_one {I : Finset (Fin 5)}
    (h012 : (I \ {0, 1, 2}).card ≠ 1) (h0 : (I \ {0}).card ≠ 1)
    (h1 : (I \ {1}).card ≠ 1) (h34 : (I \ {3, 4}).card ≠ 1) :
    I ∈ exSelfDualH := by
  have h3_iff_4 : (3 : Fin 5) ∈ I ↔ (4 : Fin 5) ∈ I := by
    constructor
    · intro hi3
      by_contra hi4
      have hEq : I \ {0, 1, 2} = {3} := by
        ext x
        fin_cases x <;> simp [hi3, hi4]
      exact h012 (by rw [hEq, Finset.card_singleton])
    · intro hi4
      by_contra hi3
      have hEq : I \ {0, 1, 2} = {4} := by
        ext x
        fin_cases x <;> simp [hi3, hi4]
      exact h012 (by rw [hEq, Finset.card_singleton])
  by_cases hi3 : (3 : Fin 5) ∈ I
  · have hi4 : (4 : Fin 5) ∈ I := h3_iff_4.mp hi3
    by_cases hi0 : (0 : Fin 5) ∈ I <;>
      by_cases hi1 : (1 : Fin 5) ∈ I <;>
      by_cases hi2 : (2 : Fin 5) ∈ I
    · have : I = Finset.univ := fin_five_eq_of_mem_pred True True True True True
        (by simp [hi0]) (by simp [hi1]) (by simp [hi2]) (by simp [hi3]) (by simp [hi4])
        (by simp) (by simp) (by simp) (by simp) (by simp)
      subst this; simp [exSelfDualH]
    · have : I = {0, 1, 3, 4} := fin_five_eq_of_mem_pred True True False True True
        (by simp [hi0]) (by simp [hi1]) (by simp [hi2]) (by simp [hi3]) (by simp [hi4])
        (by decide) (by decide) (by decide) (by decide) (by decide)
      subst this; simp [exSelfDualH]
    · have : I = {0, 2, 3, 4} := fin_five_eq_of_mem_pred True False True True True
        (by simp [hi0]) (by simp [hi1]) (by simp [hi2]) (by simp [hi3]) (by simp [hi4])
        (by decide) (by decide) (by decide) (by decide) (by decide)
      subst this; simp [exSelfDualH]
    · exfalso
      have hEq : I \ {3, 4} = {0} := by
        ext x
        fin_cases x <;> simp [hi0, hi1, hi2]
      exact h34 (by rw [hEq, Finset.card_singleton])
    · have : I = {1, 2, 3, 4} := fin_five_eq_of_mem_pred False True True True True
        (by simp [hi0]) (by simp [hi1]) (by simp [hi2]) (by simp [hi3]) (by simp [hi4])
        (by decide) (by decide) (by decide) (by decide) (by decide)
      subst this; simp [exSelfDualH]
    · exfalso
      have hEq : I \ {3, 4} = {1} := by
        ext x
        fin_cases x <;> simp [hi0, hi1, hi2]
      exact h34 (by rw [hEq, Finset.card_singleton])
    · exfalso
      have hEq : I \ {3, 4} = {2} := by
        ext x
        fin_cases x <;> simp [hi0, hi1, hi2]
      exact h34 (by rw [hEq, Finset.card_singleton])
    · have : I = {3, 4} := fin_five_eq_of_mem_pred False False False True True
        (by simp [hi0]) (by simp [hi1]) (by simp [hi2]) (by simp [hi3]) (by simp [hi4])
        (by decide) (by decide) (by decide) (by decide) (by decide)
      subst this; simp [exSelfDualH]
  · have hi4 : (4 : Fin 5) ∉ I := fun h ↦ hi3 (h3_iff_4.mpr h)
    have h1_iff_2 : (1 : Fin 5) ∈ I ↔ (2 : Fin 5) ∈ I := by
      constructor
      · intro hi1
        by_contra hi2
        have hEq : I \ {0} = {1} := by
          ext x
          fin_cases x <;> simp [hi1, hi2, hi3, hi4]
        exact h0 (by rw [hEq, Finset.card_singleton])
      · intro hi2
        by_contra hi1
        have hEq : I \ {0} = {2} := by
          ext x
          fin_cases x <;> simp [hi1, hi2, hi3, hi4]
        exact h0 (by rw [hEq, Finset.card_singleton])
    have h0_iff_2 : (0 : Fin 5) ∈ I ↔ (2 : Fin 5) ∈ I := by
      constructor
      · intro hi0
        by_contra hi2
        have hEq : I \ {1} = {0} := by
          ext x
          fin_cases x <;> simp [hi0, hi2, hi3, hi4]
        exact h1 (by rw [hEq, Finset.card_singleton])
      · intro hi2
        by_contra hi0
        have hEq : I \ {1} = {2} := by
          ext x
          fin_cases x <;> simp [hi0, hi2, hi3, hi4]
        exact h1 (by rw [hEq, Finset.card_singleton])
    by_cases hi2 : (2 : Fin 5) ∈ I
    · have : I = {0, 1, 2} := fin_five_eq_of_mem_pred True True True False False
        (by simp [h0_iff_2.mpr hi2]) (by simp [h1_iff_2.mpr hi2]) (by simp [hi2])
        (by simp [hi3]) (by simp [hi4])
        (by decide) (by decide) (by decide) (by decide) (by decide)
      subst this; simp [exSelfDualH]
    · have : I = ∅ := fin_five_eq_of_mem_pred False False False False False
        (by simp [mt h0_iff_2.mp hi2]) (by simp [mt h1_iff_2.mp hi2]) (by simp [hi2])
        (by simp [hi3]) (by simp [hi4])
        (by decide) (by decide) (by decide) (by decide) (by decide)
      subst this; simp [exSelfDualH]

/-- The family of implicate sets of `evalHornCNF (circularCNF exSelfDualH)` coincides with
`exSelfDualH`. -/
theorem implicateSets_exSelfDualH :
    implicateSets (evalHornCNF (circularCNF exSelfDualH)) = exSelfDualH := by
  refine Finset.Subset.antisymm (fun I hI ↦ ?_) (subset_implicateSets_circularCNF exSelfDualH)
  exact mem_exSelfDualH_of_sdiff_ne_one
    (card_sdiff_ne_one_of_true_exSelfDualH hI (mem_complFamily_exSelfDualH_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (card_sdiff_ne_one_of_true_exSelfDualH hI (mem_complFamily_exSelfDualH_iff.mpr
      (Or.inr (Or.inl rfl))))
    (card_sdiff_ne_one_of_true_exSelfDualH hI (mem_complFamily_exSelfDualH_iff.mpr
      (Or.inr (Or.inr (Or.inl rfl)))))
    (card_sdiff_ne_one_of_true_exSelfDualH hI (mem_complFamily_exSelfDualH_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))

/-- `evalHornCNF (circularCNF exSelfDualH)` is self implicate-dual: `f^i = f`. -/
theorem implicateDual_exSelfDualH :
    implicateDual (evalHornCNF (circularCNF exSelfDualH)) =
      evalHornCNF (circularCNF exSelfDualH) := by
  rw [← trueFinset_inj, trueFinset_implicateDual, implicateSets_exSelfDualH, trueFinset_exSelfDualH]

/-! ### Non-Matroid and Non-Sperner Obstructions for `exSelfDualH` -/

/-- No Sperner antichain hypergraph `C` has circular CNF equal to
`evalHornCNF (circularCNF exSelfDualH)`. -/
theorem not_exists_isAntichain_circularCNF_exSelfDualH :
    ¬ ∃ C : Finset (Finset (Fin 5)),
      IsAntichain (· ⊆ ·) (C : Set (Finset (Fin 5))) ∧
        evalHornCNF (circularCNF C) = evalHornCNF (circularCNF exSelfDualH) := by
  rintro ⟨C, hC_anti, hC_eq⟩
  have hC_sub : C ⊆ exSelfDualH := by
    rw [← implicateSets_exSelfDualH, ← hC_eq]
    exact subset_implicateSets_circularCNF C
  have hfalse3 : evalHornCNF (circularCNF C) {3} = false := by
    rw [hC_eq, evalHornCNF_circularCNF_eq_false_iff]
    exact ⟨{3, 4}, by simp [exSelfDualH], by decide⟩
  obtain ⟨E₁, hE₁C, hcard₁⟩ := evalHornCNF_circularCNF_eq_false_iff.mp hfalse3
  have hE₁_eq : E₁ = {3, 4} := by
    have hE₁_mem := hC_sub hE₁C
    simp only [exSelfDualH, Finset.mem_insert, Finset.mem_singleton] at hE₁_mem
    rcases hE₁_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hcard₁ (by decide)
    · exact absurd hcard₁ (by decide)
    · rfl
    · exact absurd hcard₁ (by decide)
    · exact absurd hcard₁ (by decide)
    · exact absurd hcard₁ (by decide)
    · exact absurd hcard₁ (by decide)
  have h34C : ({3, 4} : Finset (Fin 5)) ∈ C := hE₁_eq ▸ hE₁C
  have hfalse034 : evalHornCNF (circularCNF C) {0, 3, 4} = false := by
    rw [hC_eq, evalHornCNF_circularCNF_eq_false_iff]
    exact ⟨{0, 1, 3, 4}, by simp [exSelfDualH], by decide⟩
  obtain ⟨E₂, hE₂C, hcard₂⟩ := evalHornCNF_circularCNF_eq_false_iff.mp hfalse034
  have hE₂_mem := hC_sub hE₂C
  simp only [exSelfDualH, Finset.mem_insert, Finset.mem_singleton] at hE₂_mem
  rcases hE₂_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcard₂ (by decide)
  · exact absurd hcard₂ (by decide)
  · exact absurd hcard₂ (by decide)
  · exact hC_anti (Finset.mem_coe.mpr h34C) (Finset.mem_coe.mpr hE₂C)
      (by decide : ({3, 4} : Finset (Fin 5)) ≠ {0, 1, 3, 4})
      (by decide : ({3, 4} : Finset (Fin 5)) ⊆ {0, 1, 3, 4})
  · exact hC_anti (Finset.mem_coe.mpr h34C) (Finset.mem_coe.mpr hE₂C)
      (by decide : ({3, 4} : Finset (Fin 5)) ≠ {0, 2, 3, 4})
      (by decide : ({3, 4} : Finset (Fin 5)) ⊆ {0, 2, 3, 4})
  · exact absurd hcard₂ (by decide)
  · exact absurd hcard₂ (by decide)

/-- The standard generator `standardGenerator (evalHornCNF (circularCNF exSelfDualH))` fails
the matroid circuit axiom `CircuitAxiomC`. -/
theorem not_circuitAxiomC_standardGenerator_exSelfDualH :
    ¬ CircuitAxiomC (standardGenerator (evalHornCNF (circularCNF exSelfDualH))) := by
  intro hC
  rw [circuitAxiomC_iff] at hC
  have h34 : ({3, 4} : Finset (Fin 5)) ∈
      standardGenerator (evalHornCNF (circularCNF exSelfDualH)) := by
    rw [mem_standardGenerator_iff, implicateSets_exSelfDualH]
    refine ⟨by simp [exSelfDualH], ?_⟩
    rintro ⟨S, hS, hsup⟩
    have hsub34 : ∀ E ∈ S, E ⊆ (∅ : Finset (Fin 5)) := by
      intro E hES
      have hEmem := hS hES
      rw [Finset.mem_erase] at hEmem
      have hEsub : E ⊆ {3, 4} := hsup ▸ Finset.le_sup (f := id) hES
      have hE_ex := hEmem.2
      simp only [exSelfDualH, Finset.mem_insert, Finset.mem_singleton] at hE_ex
      rcases hE_ex with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Subset.rfl
      · exact absurd hEsub (Finset.not_subset.mpr ⟨0, by decide, by decide⟩)
      · exact absurd rfl hEmem.1
      · exact absurd hEsub (Finset.not_subset.mpr ⟨0, by decide, by decide⟩)
      · exact absurd hEsub (Finset.not_subset.mpr ⟨0, by decide, by decide⟩)
      · exact absurd hEsub (Finset.not_subset.mpr ⟨1, by decide, by decide⟩)
      · exact absurd hEsub (Finset.not_subset.mpr ⟨0, Finset.mem_univ 0, by decide⟩)
    have hsup_sub : S.sup id ⊆ (∅ : Finset (Fin 5)) := Finset.sup_le hsub34
    rw [hsup] at hsup_sub
    exact absurd hsup_sub (Finset.not_subset.mpr ⟨3, by decide, by decide⟩)
  have h0134 : ({0, 1, 3, 4} : Finset (Fin 5)) ∈
      standardGenerator (evalHornCNF (circularCNF exSelfDualH)) := by
    rw [mem_standardGenerator_iff, implicateSets_exSelfDualH]
    refine ⟨by simp [exSelfDualH], ?_⟩
    rintro ⟨S, hS, hsup⟩
    have hsub34 : ∀ E ∈ S, E ⊆ ({3, 4} : Finset (Fin 5)) := by
      intro E hES
      have hEmem := hS hES
      rw [Finset.mem_erase] at hEmem
      have hEsub : E ⊆ {0, 1, 3, 4} := hsup ▸ Finset.le_sup (f := id) hES
      have hE_ex := hEmem.2
      simp only [exSelfDualH, Finset.mem_insert, Finset.mem_singleton] at hE_ex
      rcases hE_ex with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.empty_subset _
      · exact absurd hEsub (Finset.not_subset.mpr ⟨2, by decide, by decide⟩)
      · exact Subset.rfl
      · exact absurd rfl hEmem.1
      · exact absurd hEsub (Finset.not_subset.mpr ⟨2, by decide, by decide⟩)
      · exact absurd hEsub (Finset.not_subset.mpr ⟨2, by decide, by decide⟩)
      · exact absurd hEsub (Finset.not_subset.mpr ⟨2, Finset.mem_univ 2, by decide⟩)
    have hsup_sub : S.sup id ⊆ ({3, 4} : Finset (Fin 5)) := Finset.sup_le hsub34
    rw [hsup] at hsup_sub
    exact absurd hsup_sub (Finset.not_subset.mpr ⟨0, by decide, by decide⟩)
  exact hC.2.2.1 (Finset.mem_coe.mpr h34) (Finset.mem_coe.mpr h0134)
    (by decide : ({3, 4} : Finset (Fin 5)) ≠ {0, 1, 3, 4})
    (by decide : ({3, 4} : Finset (Fin 5)) ⊆ {0, 1, 3, 4})

/-- No matroid circuit family `C` (satisfying `CircuitAxiomC`) has circular CNF equal to
`evalHornCNF (circularCNF exSelfDualH)`. -/
theorem not_exists_circuitAxiomC_circularCNF_exSelfDualH :
    ¬ ∃ C : Finset (Finset (Fin 5)),
      CircuitAxiomC C ∧ evalHornCNF (circularCNF C) = evalHornCNF (circularCNF exSelfDualH) := by
  rintro ⟨C, hC, hEq⟩
  exact not_exists_isAntichain_circularCNF_exSelfDualH
    ⟨C, (circuitAxiomC_iff.mp hC).2.2.1, hEq⟩

/-- No matroid circuit family `C` (satisfying `IsMatroidCircuitFamily`, including the empty
family of the free matroid) has circular CNF equal to
`evalHornCNF (circularCNF exSelfDualH)`. -/
theorem not_exists_isMatroidCircuitFamily_circularCNF_exSelfDualH :
    ¬ ∃ C : Finset (Finset (Fin 5)),
      IsMatroidCircuitFamily C ∧
        evalHornCNF (circularCNF C) = evalHornCNF (circularCNF exSelfDualH) := by
  rintro ⟨C, hC, hEq⟩
  exact not_exists_isAntichain_circularCNF_exSelfDualH
    ⟨C, (isMatroidCircuitFamily_iff.mp hC).2.1, hEq⟩

/-- No Mathlib `Matroid (Fin 5)` on `Set.univ` has circuit family whose circular CNF represents
`evalHornCNF (circularCNF exSelfDualH)`. -/
theorem not_exists_matroid_circularCNF_exSelfDualH :
    ¬ ∃ M : Matroid (Fin 5), M.E = Set.univ ∧
      ∃ _ : DecidablePred (fun C : Finset (Fin 5) ↦ M.IsCircuit (C : Set (Fin 5))),
        evalHornCNF (circularCNF (Finset.univ.filter fun C : Finset (Fin 5) ↦
            M.IsCircuit (C : Set (Fin 5)))) =
          evalHornCNF (circularCNF exSelfDualH) := by
  rintro ⟨M, -, _, hEq⟩
  refine not_exists_isAntichain_circularCNF_exSelfDualH
    ⟨Finset.univ.filter fun C : Finset (Fin 5) ↦ M.IsCircuit (C : Set (Fin 5)), ?_, hEq⟩
  intro C₁ hC₁ C₂ hC₂ hne hsub
  rw [Finset.mem_coe, Finset.mem_filter] at hC₁ hC₂
  exact M.isCircuit_antichain hC₁.2 hC₂.2 (Finset.coe_inj.not.mpr hne) (Finset.coe_subset.mpr hsub)

/-! ### Non-Vacuous Joint Intended-Domain Witness -/

/-- Joint intended-domain witness on `Fin 5`: there exists a non-constant hypergraph Horn
Boolean function that is self implicate-dual (`implicateDual h = h`) and admits no Sperner
circular representation. -/
theorem exists_nontrivial_selfImplicateDual_fin_five :
    ∃ h : Finset (Fin 5) → Bool,
      IsHypergraphHorn h ∧ implicateDual h = h ∧ h ∅ = true ∧ h {3} = false ∧
        ¬ ∃ C : Finset (Finset (Fin 5)),
          IsAntichain (· ⊆ ·) (C : Set (Finset (Fin 5))) ∧ evalHornCNF (circularCNF C) = h :=
  ⟨evalHornCNF (circularCNF exSelfDualH), ⟨exSelfDualH, rfl⟩, implicateDual_exSelfDualH,
    by rw [evalHornCNF_circularCNF_eq_true_iff]; decide,
    by rw [evalHornCNF_circularCNF_eq_false_iff]; exact ⟨{3, 4}, by simp [exSelfDualH], by decide⟩,
    not_exists_isAntichain_circularCNF_exSelfDualH⟩

end Papers.arxiv_2301_05461
