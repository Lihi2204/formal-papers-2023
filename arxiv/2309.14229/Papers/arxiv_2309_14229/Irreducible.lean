module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14229.SubsetNegentropy

import PaperLib.Combinatorics.SetFamily.Sunflower

/-!
# Irreducible Function Families, Low Conditional Negentropy, and Sunflower Bounds

Formalization of irreducible subfamilies, partition reductions, low conditional negentropy outside
the irreducible support, and Erdős–Rado sunflower cardinality bounds on dense subsets of
`{0, 1}^ι` from Section 2.2 of Thomas Karam's preprint `arXiv:2309.14229v1`.

## Main declarations

- `IsIrreducibleSubfamily`, `ReducesToPartition`, `ReducesToEmpty`, `irreducibleSubfamilies`,
  `irreducibleSupport`, `coordBoolFamily`, `xorPairSet`, `xorPairSet_irreducible_benchmark`.
- `subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport_sharp`,
  `subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport`,
  `subsetFamilyNegentropy_le_of_disjoint_irreducibleSupport`.
- `coordPlusExtCod`, `coordPlusExtFamily`, `coordPlusFuncFamily`, `coordPlusFormsFamily`,
  `le_subsetFamilyNegentropy_of_card_irreducibleSubfamilies`,
  `subsetFamilyNegentropy_coordPlusExtFamily_le`,
  `card_irreducibleSubfamilies_coordPlusExtFamily_le`,
  `subsetFamilyNegentropy_coordPlusFuncFamily_le`,
  `le_subsetFamilyNegentropy_coordPlusFuncFamily`,
  `card_irreducibleSubfamilies_coordPlusFuncFamily_le`,
  `card_irreducibleSubfamilies_coordPlusFormsFamily_le`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Section 2.2):
  - `\label{Irreducible family}`: `IsIrreducibleSubfamily`, `ReducesToPartition`,
    `ReducesToEmpty`, `irreducibleSubfamilies`, `irreducibleSupport`,
    `xorPairSet_irreducible_benchmark`.
  - `\label{Low conditional negentropy}`:
    `subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport_sharp`,
    `subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport`,
    `subsetFamilyNegentropy_le_of_disjoint_irreducibleSupport`.
  - `\label{Bounded number of irreducible sets}`:
    `subsetFamilyNegentropy_coordPlusFuncFamily_le`,
    `le_subsetFamilyNegentropy_coordPlusFuncFamily`,
    `card_irreducibleSubfamilies_coordPlusFuncFamily_le`,
    `card_irreducibleSubfamilies_coordPlusFormsFamily_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset ProbabilityTheory

namespace Papers.arxiv_2309_14229

open BooleanCube

/-! ### 2. Irreducible Subfamilies, Reductions, and the XOR Benchmark -/

section IrreducibleDefinitions

/-- A nonempty subfamily `T : Finset κ` is *irreducible* at threshold `η`. -/
def IsIrreducibleSubfamily {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (η : ℝ) (T : Finset κ) : Prop := by
  classical
  exact T.Nonempty ∧ ((∃ a, T = {a} ∧ η ≤ subsetFamilyNegentropy A hA f T) ∨
    (1 < #T ∧ ∀ (t : ℕ) (P : Fin t → Finset κ), 2 ≤ t → (∀ i, (P i).Nonempty) →
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) → Finset.univ.biUnion P = T →
      η ≤ subsetFamilyNegentropy A hA f T - ∑ i : Fin t, subsetFamilyNegentropy A hA f (P i)))
lemma isIrreducibleSubfamily_def {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (η : ℝ) (T : Finset κ) : IsIrreducibleSubfamily A hA f η T = by
      classical
      exact T.Nonempty ∧ ((∃ a, T = {a} ∧ η ≤ subsetFamilyNegentropy A hA f T) ∨
        (1 < #T ∧ ∀ (t : ℕ) (P : Fin t → Finset κ), 2 ≤ t → (∀ i, (P i).Nonempty) →
          Pairwise (fun i j ↦ Disjoint (P i) (P j)) → Finset.univ.biUnion P = T →
          η ≤ subsetFamilyNegentropy A hA f T -
            ∑ i : Fin t, subsetFamilyNegentropy A hA f (P i))) := rfl
@[grind =] lemma isIrreducibleSubfamily_iff {ι κ : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (η : ℝ) (T : Finset κ) :
    IsIrreducibleSubfamily A hA f η T ↔ T.Nonempty ∧
      ((∃ a, T = {a} ∧ η ≤ subsetFamilyNegentropy A hA f T) ∨
       (1 < #T ∧ ∀ (t : ℕ) (P : Fin t → Finset κ), 2 ≤ t → (∀ i, (P i).Nonempty) →
         Pairwise (fun i j ↦ Disjoint (P i) (P j)) → Finset.univ.biUnion P = T →
         η ≤ subsetFamilyNegentropy A hA f T -
           ∑ i : Fin t, subsetFamilyNegentropy A hA f (P i))) := by
  rw [isIrreducibleSubfamily_def]
  refine and_congr_right fun _ ↦ or_congr_right <| and_congr_right fun _ ↦ forall_congr' fun t ↦
    forall_congr' fun P ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ by rw [show @Finset.biUnion (Fin t) κ (Classical.decEq κ)
        Finset.univ P = Finset.univ.biUnion P from by ext x; simp]
lemma IsIrreducibleSubfamily.nonempty {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    {A : Finset (ι → Bool)} {hA : A.Nonempty} {f : ∀ a : κ, (ι → Bool) → D a}
    {η : ℝ} {T : Finset κ} (hT : IsIrreducibleSubfamily A hA f η T) : T.Nonempty := by
  classical
  exact ((isIrreducibleSubfamily_iff A hA f η T).mp hT).1
@[simp] lemma isIrreducibleSubfamily_singleton_iff {ι κ : Type*} {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (η : ℝ) (a : κ) :
    IsIrreducibleSubfamily A hA f η {a} ↔ η ≤ subsetFamilyNegentropy A hA f {a} := by
  classical
  rw [isIrreducibleSubfamily_iff]
  refine ⟨?_, fun hη ↦ ⟨Finset.singleton_nonempty a, Or.inl ⟨a, rfl, hη⟩⟩⟩
  rintro ⟨_, ⟨b, _, hη⟩ | ⟨hlt, _⟩⟩ <;> [exact hη; simp at hlt]

/-- Predicate stating that `T` reduces at threshold `η` to `P : Fin t → Finset κ`. -/
def ReducesToPartition {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (η : ℝ) (T : Finset κ) (t : ℕ) (P : Fin t → Finset κ) : Prop := by
  classical
  exact 1 < #T ∧ 2 ≤ t ∧ (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    Finset.univ.biUnion P = T ∧
    subsetFamilyNegentropy A hA f T - ∑ i : Fin t, subsetFamilyNegentropy A hA f (P i) < η
lemma reducesToPartition_def {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (η : ℝ) (T : Finset κ) (t : ℕ) (P : Fin t → Finset κ) :
    ReducesToPartition A hA f η T t P = by
      classical
      exact 1 < #T ∧ 2 ≤ t ∧ (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        Finset.univ.biUnion P = T ∧
        subsetFamilyNegentropy A hA f T - ∑ i : Fin t, subsetFamilyNegentropy A hA f (P i) < η :=
  rfl
@[grind =] lemma reducesToPartition_iff {ι κ : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (η : ℝ) (T : Finset κ) (t : ℕ) (P : Fin t → Finset κ) :
    ReducesToPartition A hA f η T t P ↔ 1 < #T ∧ 2 ≤ t ∧ (∀ i, (P i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = T ∧
      subsetFamilyNegentropy A hA f T - ∑ i : Fin t, subsetFamilyNegentropy A hA f (P i) < η := by
  rw [reducesToPartition_def, show @Finset.biUnion (Fin t) κ (Classical.decEq κ) Finset.univ P =
    Finset.univ.biUnion P from by ext x; simp]

/-- Predicate stating that a singleton `T` reduces to the empty set at threshold `η`. -/
def ReducesToEmpty {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (η : ℝ) (T : Finset κ) : Prop := (∃ a, T = {a}) ∧ subsetFamilyNegentropy A hA f T < η
lemma reducesToEmpty_def {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (η : ℝ) (T : Finset κ) : ReducesToEmpty A hA f η T =
      ((∃ a, T = {a}) ∧ subsetFamilyNegentropy A hA f T < η) := rfl

/-- A nonempty `T` fails to be irreducible iff it reduces to empty or a nontrivial partition. -/
lemma not_isIrreducibleSubfamily_iff_reduces {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (η : ℝ) {T : Finset κ} (hT : T.Nonempty) :
    ¬ IsIrreducibleSubfamily A hA f η T ↔ ReducesToEmpty A hA f η T ∨
      ∃ (t : ℕ) (P : Fin t → Finset κ), ReducesToPartition A hA f η T t P := by
  classical
  rw [isIrreducibleSubfamily_iff, reducesToEmpty_def]; simp_rw [reducesToPartition_iff]
  rcases (by have := hT.card_pos; omega : #T = 1 ∨ 1 < #T) with h1 | hgt
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨fun hn ↦ Or.inl ⟨⟨a, rfl⟩, lt_of_not_ge fun hle ↦ hn ⟨hT, Or.inl ⟨a, rfl, hle⟩⟩⟩, ?_⟩
    rintro (⟨_, hlt⟩ | ⟨t, P, h1lt, _⟩)
    · rintro ⟨_, ⟨b, _, hle⟩ | ⟨h1lt, _⟩⟩ <;> [linarith; simp at h1lt]
    · simp at h1lt
  · refine ⟨fun hn ↦ ?_, ?_⟩
    · right; by_contra hall; push Not at hall
      exact hn ⟨hT, Or.inr ⟨hgt, fun t P ht hne hdj hU ↦ hall t P hgt ht hne hdj hU⟩⟩
    · rintro (⟨⟨a, rfl⟩, _⟩ | ⟨t, P, _, ht, hne, hdj, hU, hlt⟩)
      · simp at hgt
      · rintro ⟨_, ⟨a, rfl, _⟩ | ⟨_, hall⟩⟩ <;>
          [simp at hgt; exact absurd (hall t P ht hne hdj hU) (not_le_of_gt hlt)]

/-- The finite family $\mathcal{I}_{\le k}(\mathcal{A}, \mathcal{F}, \eta)$ of irreducible
subfamilies of size at most `k`. -/
noncomputable def irreducibleSubfamilies {ι κ : Type*} [Fintype κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (k : ℕ) (η : ℝ) : Finset (Finset κ) := by
  classical
  exact Finset.univ.filter fun T ↦ #T ≤ k ∧ IsIrreducibleSubfamily A hA f η T
lemma irreducibleSubfamilies_def {ι κ : Type*} [Fintype κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (k : ℕ) (η : ℝ) : irreducibleSubfamilies A hA f k η = by
      classical
      exact Finset.univ.filter fun T ↦ #T ≤ k ∧ IsIrreducibleSubfamily A hA f η T := rfl
@[simp, grind =] lemma mem_irreducibleSubfamilies_iff {ι κ : Type*} [Fintype κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] {A : Finset (ι → Bool)} {hA : A.Nonempty}
    {f : ∀ a : κ, (ι → Bool) → D a} {k : ℕ} {η : ℝ} {T : Finset κ} :
    T ∈ irreducibleSubfamilies A hA f k η ↔ #T ≤ k ∧ IsIrreducibleSubfamily A hA f η T := by
  classical
  simp [irreducibleSubfamilies_def]

/-- The irreducible support $I_{\le k}(\mathcal{A}, \mathcal{F}, \eta) =
\bigcup_{T \in \mathcal{I}_{\le k}(\mathcal{A}, \mathcal{F}, \eta)} T$. -/
noncomputable def irreducibleSupport {ι κ : Type*} [Fintype κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (k : ℕ) (η : ℝ) : Finset κ := by
  classical
  exact (irreducibleSubfamilies A hA f k η).biUnion id
lemma irreducibleSupport_def {ι κ : Type*} [Fintype κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (k : ℕ) (η : ℝ) : irreducibleSupport A hA f k η = by
      classical
      exact (irreducibleSubfamilies A hA f k η).biUnion id := rfl
@[simp, grind =] lemma mem_irreducibleSupport_iff {ι κ : Type*} [Fintype κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] {A : Finset (ι → Bool)} {hA : A.Nonempty}
    {f : ∀ a : κ, (ι → Bool) → D a} {k : ℕ} {η : ℝ} {a : κ} :
    a ∈ irreducibleSupport A hA f k η ↔ ∃ T ∈ irreducibleSubfamilies A hA f k η, a ∈ T := by
  classical
  rw [irreducibleSupport_def, Finset.mem_biUnion]; simp only [id_eq]
lemma card_irreducibleSupport_le {ι κ : Type*} [Fintype κ] {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a) (k : ℕ) (η : ℝ) :
    #(irreducibleSupport A hA f k η) ≤ k * #(irreducibleSubfamilies A hA f k η) := by
  classical
  calc #(irreducibleSupport A hA f k η)
      = #((irreducibleSubfamilies A hA f k η).biUnion id) := by rw [irreducibleSupport_def]
    _ ≤ ∑ T ∈ irreducibleSubfamilies A hA f k η, #T := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ irreducibleSubfamilies A hA f k η, k :=
          Finset.sum_le_sum fun T hT ↦ (mem_irreducibleSubfamilies_iff.mp hT).1
    _ = k * #(irreducibleSubfamilies A hA f k η) := by
          simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every irreducible subfamily `T` satisfies `η ≤ J_A(T)`. -/
lemma eta_le_subsetFamilyNegentropy_of_isIrreducibleSubfamily {ι κ : Type*} {D : κ → Type*}
    [∀ a, Fintype (D a)] {A : Finset (ι → Bool)} {hA : A.Nonempty}
    {f : ∀ a : κ, (ι → Bool) → D a} {η : ℝ} {T : Finset κ}
    (hT : IsIrreducibleSubfamily A hA f η T) : η ≤ subsetFamilyNegentropy A hA f T := by
  classical
  rcases (isIrreducibleSubfamily_iff A hA f η T).mp hT with ⟨⟨a, haT⟩, ⟨_, _, hη⟩ | ⟨_, hall⟩⟩
  · exact hη
  · let P : Fin 2 → Finset κ := fun i ↦ if i = 0 then {a} else T.erase a
    have hineq := hall 2 P le_rfl (fun i ↦ by
        fin_cases i
        · exact ⟨a, Finset.mem_singleton_self a⟩
        · refine Finset.card_pos.mp ?_
          rw [show P ⟨1, by omega⟩ = P 1 from rfl, show P 1 = T.erase a by simp [P],
            Finset.card_erase_of_mem haT]; omega)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [P])
      (by ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two, P,
            ↓reduceIte, Fin.isValue, one_ne_zero, Finset.mem_singleton, Finset.mem_erase]
          exact ⟨by rintro (rfl | ⟨_, hxT⟩) <;> assumption,
            fun hxT ↦ by by_cases hxa : x = a <;> simp [hxa, hxT]⟩)
    rw [Fin.sum_univ_two] at hineq
    linarith [subsetFamilyNegentropy_nonneg A hA f (P 0),
      subsetFamilyNegentropy_nonneg A hA f (P 1)]

/-- If `F₁` and `F₂` are disjoint nonempty subsets and `F₁ ∪ F₂` is irreducible at `η`, then
`J_A(F₂) + η ≤ J_A(F₂ | F₁)` and `η ≤ J_A(F₂ | F₁)`. -/
lemma eta_le_subsetFamilyCondNegentropy_of_union_irreducible {ι κ : Type*} [DecidableEq κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] {A : Finset (ι → Bool)} {hA : A.Nonempty}
    {f : ∀ a : κ, (ι → Bool) → D a} {η : ℝ} {F₁ F₂ : Finset κ}
    (hdisj : Disjoint F₁ F₂) (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty)
    (hirr : IsIrreducibleSubfamily A hA f η (F₁ ∪ F₂)) :
    subsetFamilyNegentropy A hA f F₂ + η ≤ subsetFamilyCondNegentropy A hA f F₂ F₁ ∧
      η ≤ subsetFamilyCondNegentropy A hA f F₂ F₁ := by
  have h1lt : 1 < #(F₁ ∪ F₂) := by
    rw [Finset.card_union_of_disjoint hdisj]; have := hF₁.card_pos; have := hF₂.card_pos; omega
  rcases (isIrreducibleSubfamily_iff A hA f η (F₁ ∪ F₂)).mp hirr with
    ⟨_, ⟨a, ha, _⟩ | ⟨_, hall⟩⟩
  · have := congrArg Finset.card ha; rw [Finset.card_singleton] at this; omega
  · let P : Fin 2 → Finset κ := fun i ↦ if i = 0 then F₁ else F₂
    have hineq := hall 2 P le_rfl (fun i ↦ by fin_cases i <;> assumption)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [P, hdisj.symm])
      (by ext x; simp [Fin.exists_fin_two, P])
    rw [Fin.sum_univ_two] at hineq; simp only [P, ↓reduceIte, Fin.isValue, one_ne_zero] at hineq
    have hcond : subsetFamilyCondNegentropy A hA f F₂ F₁ =
        subsetFamilyNegentropy A hA f (F₁ ∪ F₂) - subsetFamilyNegentropy A hA f F₁ := by
      rw [subsetFamilyCondNegentropy_eq_sub A hA f hdisj.symm, Finset.union_comm F₂ F₁]
    exact ⟨by linarith, by linarith [subsetFamilyNegentropy_nonneg A hA f F₂]⟩

end IrreducibleDefinitions

section XORBenchmark

/-- The canonical coordinate family `x ↦ x i` on `ι → Bool`. -/
def coordBoolFamily (ι : Type*) : ∀ _i : ι, (ι → Bool) → Bool := fun i x ↦ x i
lemma coordBoolFamily_def (ι : Type*) : coordBoolFamily ι = fun i (x : ι → Bool) ↦ x i := rfl
@[simp, grind =] lemma coordBoolFamily_apply {ι : Type*} (i : ι) (x : ι → Bool) :
    coordBoolFamily ι i x = x i := rfl

/-- The XOR-paired subset `{x ∈ {0,1}³ : x₀ ⊕ x₁ = 1}` of the `3`-cube. -/
def xorPairSet : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ xor (x 0) (x 1) = true
lemma xorPairSet_def :
    xorPairSet = Finset.univ.filter fun x : Fin 3 → Bool ↦ xor (x 0) (x 1) = true := rfl
lemma xorPairSet_nonempty : xorPairSet.Nonempty := ⟨fun i ↦ decide (i = 0), by decide⟩
lemma card_xorPairSet : #xorPairSet = 4 := by decide
private lemma xorPairSet_singleton_negentropy_zero (i : Fin 3) :
    subsetFamilyNegentropy xorPairSet xorPairSet_nonempty (coordBoolFamily (Fin 3)) {i} = 0 := by
  rw [subsetFamilyNegentropy_singleton, subsetNegentropy_eq_zero_iff]; ext b
  rw [subsetUniformPMF_map_apply_ennreal, PMF.uniformFintype_apply, Fintype.card_bool,
    show #(xorPairSet.filter fun x ↦ coordBoolFamily (Fin 3) i x = b) = 2 by
      fin_cases i <;> cases b <;> decide, card_xorPairSet]
  simp only [Nat.cast_ofNat]
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
private lemma xorPairSet_pair_negentropy :
    subsetFamilyNegentropy xorPairSet xorPairSet_nonempty
      (coordBoolFamily (Fin 3)) ({0, 1} : Finset (Fin 3)) = Real.log 2 := by
  let e : (∀ a : ({0, 1} : Finset (Fin 3)), Bool) ≃ Bool × Bool :=
    { toFun := fun g ↦ (g ⟨0, by simp⟩, g ⟨1, by simp⟩)
      invFun := fun p a ↦ if a.1 = 0 then p.1 else p.2
      left_inv := fun g ↦ by
        ext ⟨a, ha⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcomp : (e ∘ fun x (a : ({0, 1} : Finset (Fin 3))) ↦ coordBoolFamily (Fin 3) a.1 x) =
      fun x ↦ (x 0, x 1) := rfl
  rw [subsetFamilyNegentropy_eq_subsetNegentropy, ← subsetNegentropy_comp_equiv _ _ _ e, hcomp,
    subsetNegentropy_eq_log_card_sub, subsetEntropy_def,
    InformationTheory.pmfShannonEntropyReal_def, Fintype.card_prod, Fintype.card_bool]
  have hprob : ∀ p : Bool × Bool,
      (((subsetUniformPMF xorPairSet xorPairSet_nonempty).map fun x ↦ (x 0, x 1)) p).toReal =
        if xor p.1 p.2 = true then (2 : ℝ)⁻¹ else 0 := fun ⟨b₀, b₁⟩ ↦ by
    rw [subsetUniformPMF_map_apply_toReal, card_xorPairSet]; cases b₀ <;> cases b₁
    · rw [show #(xorPairSet.filter fun x ↦ (x 0, x 1) = (false, false)) = 0 by decide]; norm_num
    · rw [show #(xorPairSet.filter fun x ↦ (x 0, x 1) = (false, true)) = 2 by decide]; norm_num
    · rw [show #(xorPairSet.filter fun x ↦ (x 0, x 1) = (true, false)) = 2 by decide]; norm_num
    · rw [show #(xorPairSet.filter fun x ↦ (x 0, x 1) = (true, true)) = 0 by decide]; norm_num
  simp_rw [hprob, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Real.negMulLog_zero, Bool.xor_true,
    Bool.not_false, Bool.not_true, zero_add, add_zero]
  rw [Real.negMulLog, Real.log_inv, show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
private lemma xorPairSet_univ_negentropy :
    subsetFamilyNegentropy xorPairSet xorPairSet_nonempty
      (coordBoolFamily (Fin 3)) ({0, 1, 2} : Finset (Fin 3)) = Real.log 2 := by
  let e : (∀ a : ({0, 1, 2} : Finset (Fin 3)), Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun g i ↦ g ⟨i, by fin_cases i <;> decide⟩
      invFun := fun x a ↦ x a.1, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [subsetFamilyNegentropy_eq_subsetNegentropy, ← subsetNegentropy_comp_equiv _ _ _ e,
    show (e ∘ fun x (a : ({0, 1, 2} : Finset (Fin 3))) ↦ coordBoolFamily (Fin 3) a.1 x) = id by
      funext x i; rfl, subsetNegentropy_eq_log_card_sub,
    subsetEntropy_of_injOn _ _ id (fun _ _ _ _ h ↦ h), card_xorPairSet, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, show ((2 ^ 3 : ℕ) : ℝ) = 2 ^ 3 by norm_num,
    show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow]; ring

/-- Motivating XOR benchmark on `{x ∈ {0,1}³ : x₀ ⊕ x₁ = 1}`: for `η ∈ (0, log 2]` and `k ≥ 3`,
`{0}` is reducible (`J({0}) = 0`), `{0, 1}` is irreducible, and `{0, 1, 2}` is reducible. -/
theorem xorPairSet_irreducible_benchmark {η : ℝ} (hη : η ∈ Set.Ioc 0 (Real.log 2))
    {k : ℕ} (hk : 3 ≤ k) :
    subsetFamilyNegentropy xorPairSet xorPairSet_nonempty (coordBoolFamily (Fin 3)) {0} = 0 ∧
    ({0} : Finset (Fin 3)) ∉
      irreducibleSubfamilies xorPairSet xorPairSet_nonempty (coordBoolFamily (Fin 3)) k η ∧
    ({0, 1} : Finset (Fin 3)) ∈
      irreducibleSubfamilies xorPairSet xorPairSet_nonempty (coordBoolFamily (Fin 3)) k η ∧
    ({0, 1, 2} : Finset (Fin 3)) ∉
      irreducibleSubfamilies xorPairSet xorPairSet_nonempty (coordBoolFamily (Fin 3)) k η := by
  have h0 := xorPairSet_singleton_negentropy_zero 0
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [mem_irreducibleSubfamilies_iff, isIrreducibleSubfamily_singleton_iff, h0]
    rintro ⟨_, hle⟩; linarith [hη.1]
  · rw [mem_irreducibleSubfamilies_iff, isIrreducibleSubfamily_iff]
    refine ⟨by simp; omega, ⟨by decide, Or.inr ⟨by decide, fun t P ht hne hdj hU ↦ ?_⟩⟩⟩
    have hP_sub : ∀ i : Fin t, P i = {0} ∨ P i = {1} := fun i ↦ by
      obtain ⟨j, hji⟩ : ∃ j : Fin t, j ≠ i := ⟨if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
        by intro h; split_ifs at h with h0 <;> simp_all [Fin.ext_iff]⟩
      have hPi_sub : P i ⊆ {0, 1} := hU ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)
      have hPj_sub : P j ⊆ {0, 1} := hU ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ j)
      have hsum_card : #(P i) + #(P j) ≤ 2 := by
        rw [← Finset.card_union_of_disjoint (hdj hji.symm)]
        exact (Finset.card_le_card (Finset.union_subset hPi_sub hPj_sub)).trans (by decide)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
        (by have := (hne i).card_pos; have := (hne j).card_pos; omega : #(P i) = 1)
      have ha01 := hPi_sub (ha ▸ Finset.mem_singleton_self a)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha01
      rcases ha01 with rfl | rfl <;> [exact Or.inl ha; exact Or.inr ha]
    rw [Finset.sum_eq_zero fun i _ ↦ by rcases hP_sub i with hi | hi <;>
        rw [hi, xorPairSet_singleton_negentropy_zero], xorPairSet_pair_negentropy, sub_zero]
    exact hη.2
  · rw [mem_irreducibleSubfamilies_iff, isIrreducibleSubfamily_iff]
    rintro ⟨_, _, ⟨a, ha, _⟩ | ⟨_, hall⟩⟩
    · have := congrArg Finset.card ha; simp at this
    · let P : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {2}
      have hineq := hall 2 P le_rfl (fun i ↦ by fin_cases i <;> decide)
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [P])
        (by ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two, P,
              ↓reduceIte, Fin.isValue, one_ne_zero]; fin_cases x <;> decide)
      rw [Fin.sum_univ_two] at hineq; simp only [P, ↓reduceIte, Fin.isValue, one_ne_zero] at hineq
      rw [xorPairSet_univ_negentropy, xorPairSet_pair_negentropy,
        xorPairSet_singleton_negentropy_zero 2] at hineq; linarith [hη.1]

end XORBenchmark

/-! ### 3. Low Conditional Negentropy Outside the Irreducible Support -/

section LowConditionalNegentropy

/-- Inductive decomposition into pairwise-disjoint irreducible subfamilies inside `S`. -/
lemma exists_pairwiseDisjoint_irreducible_sum_le {ι κ : Type*} [Fintype κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    {k : ℕ} {η : ℝ} (hη : 0 < η) : ∀ (m : ℕ) (S : Finset κ), #S ≤ m → #S ≤ k →
      ∃ ℬ : Finset (Finset κ), ℬ ⊆ irreducibleSubfamilies A hA f k η ∧ (∀ C ∈ ℬ, C ⊆ S) ∧
        (ℬ : Set (Finset κ)).Pairwise Disjoint ∧ subsetFamilyNegentropy A hA f S ≤
          (∑ C ∈ ℬ, subsetFamilyNegentropy A hA f C) + max 0 (2 * (#S : ℝ) - 1) * η := by
  classical
  intro m; induction m with
  | zero =>
    intro S hSm _; obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSm)
    exact ⟨∅, Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp,
      by simp [subsetFamilyNegentropy_empty]⟩
  | succ m ih =>
    intro S hSm hSk; rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp,
        by simp [subsetFamilyNegentropy_empty]⟩
    · have hS1 : (1 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hSne.card_pos
      have hmaxS : max (0 : ℝ) (2 * (#S : ℝ) - 1) = 2 * (#S : ℝ) - 1 := max_eq_right (by linarith)
      by_cases hirr : IsIrreducibleSubfamily A hA f η S
      · refine ⟨{S}, Finset.singleton_subset_iff.mpr (mem_irreducibleSubfamilies_iff.mpr
          ⟨hSk, hirr⟩), fun C hC ↦ (Finset.mem_singleton.mp hC).symm ▸ Finset.Subset.rfl, by simp,
          ?_⟩
        rw [Finset.sum_singleton, hmaxS]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (#S : ℝ) - 1) hη.le]
      · rcases (not_isIrreducibleSubfamily_iff_reduces A hA f η hSne).mp hirr with
          ⟨⟨a, rfl⟩, hJlt⟩ | ⟨t, P, hred⟩
        · refine ⟨∅, Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
            by simp, ?_⟩
          rw [Finset.sum_empty, zero_add, hmaxS, Finset.card_singleton, Nat.cast_one]; linarith
        · obtain ⟨_, ht, hPne, hPdj, hPU, hJlt⟩ := (reducesToPartition_iff A hA f η S t P).mp hred
          have hPi_lt : ∀ i : Fin t, #(P i) ≤ m := fun i ↦ by
            obtain ⟨j, hji⟩ : ∃ j : Fin t, j ≠ i := ⟨if i.1 = 0 then ⟨1, by omega⟩ else
              ⟨0, by omega⟩, by intro h; split_ifs at h <;> simp_all [Fin.ext_iff]⟩
            have hsum_le : #(P i) + #(P j) ≤ #S := by
              rw [← Finset.card_union_of_disjoint (hPdj hji.symm)]
              exact Finset.card_le_card (hPU ▸ Finset.union_subset
                (Finset.subset_biUnion_of_mem P (Finset.mem_univ i))
                (Finset.subset_biUnion_of_mem P (Finset.mem_univ j)))
            have := (hPne j).card_pos; omega
          choose ℬfam hℬsub hℬcov hℬdj hℬbound using
            fun i ↦ ih (P i) (hPi_lt i) ((hPU ▸ Finset.card_le_card
              (Finset.subset_biUnion_of_mem P (Finset.mem_univ i))).trans hSk)
          let ℬ := Finset.univ.biUnion ℬfam
          have hℬ_dj : ∀ i j : Fin t, i ≠ j → Disjoint (ℬfam i) (ℬfam j) := fun i j hij ↦ by
            rw [Finset.disjoint_left]; intro C hCi hCj
            have hCsub : C ⊆ P i ∩ P j := Finset.subset_inter (hℬcov i C hCi) (hℬcov j C hCj)
            rw [Finset.disjoint_iff_inter_eq_empty.mp (hPdj hij)] at hCsub
            exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.subset_empty.mp hCsub)
              ((mem_irreducibleSubfamilies_iff.mp (hℬsub i hCi)).2).nonempty
          refine ⟨ℬ, Finset.biUnion_subset.mpr fun i _ ↦ hℬsub i, fun C hC ↦ ?_,
            fun C₁ h₁ C₂ h₂ hne ↦ ?_, ?_⟩
          · obtain ⟨i, _, hCi⟩ := Finset.mem_biUnion.mp hC
            exact (hℬcov i C hCi).trans (hPU ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i))
          · obtain ⟨i, _, hC₁i⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h₁)
            obtain ⟨j, _, hC₂j⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h₂)
            rcases eq_or_ne i j with rfl | hij
            · exact hℬdj i hC₁i hC₂j hne
            · exact Disjoint.mono (hℬcov i C₁ hC₁i) (hℬcov j C₂ hC₂j) (hPdj hij)
          · have hmax_Pi : ∀ i : Fin t,
                max (0 : ℝ) (2 * (#(P i) : ℝ) - 1) = 2 * (#(P i) : ℝ) - 1 := fun i ↦
              max_eq_right (by have : (1 : ℝ) ≤ #(P i) := by exact_mod_cast (hPne i).card_pos
                               linarith)
            have hsum_err : (∑ i : Fin t, max (0 : ℝ) (2 * (#(P i) : ℝ) - 1) * η) + η ≤
                max (0 : ℝ) (2 * (#S : ℝ) - 1) * η := by
              simp_rw [hmax_Pi]; rw [← Finset.sum_mul, hmaxS,
                show (∑ i : Fin t, (2 * (#(P i) : ℝ) - 1)) * η + η =
                  ((∑ i : Fin t, (2 * (#(P i) : ℝ) - 1)) + 1) * η by ring]
              refine mul_le_mul_of_nonneg_right ?_ hη.le
              rw [show (∑ i : Fin t, (2 * (#(P i) : ℝ) - 1)) =
                  2 * ((∑ i : Fin t, #(P i) : ℕ) : ℝ) - (t : ℝ) by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum],
                (Finset.card_biUnion fun i _ j _ hij ↦ hPdj hij).symm.trans
                  (congrArg Finset.card hPU)]
              have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
              linarith
            have hsum_J : ∑ i : Fin t, subsetFamilyNegentropy A hA f (P i) ≤
                (∑ C ∈ ℬ, subsetFamilyNegentropy A hA f C) +
                  ∑ i : Fin t, max (0 : ℝ) (2 * (#(P i) : ℝ) - 1) * η := by
              rw [Finset.sum_biUnion fun i _ j _ hij ↦ hℬ_dj i j hij, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun i _ ↦ hℬbound i
            linarith

/-- Sharper conditional negentropy bound in terms of `#T + #U`: for disjoint `T, U : Finset κ` with
`1 ≤ #T + #U ≤ k`, `0 < η`, and `T` disjoint from `irreducibleSupport A hA f k η`,
`J_A(T | U) ≤ (2 * (#T + #U) - 1) * η`. -/
theorem subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport_sharp {ι κ : Type*}
    [Fintype κ] {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    {k : ℕ} {η : ℝ} (hη : 0 < η) {T U : Finset κ} (hTU : Disjoint T U) (h1 : 1 ≤ #T + #U)
    (hk : #T + #U ≤ k) (hTdisj : Disjoint T (irreducibleSupport A hA f k η)) :
    subsetFamilyCondNegentropy A hA f T U ≤ (2 * ((#T + #U : ℕ) : ℝ) - 1) * η := by
  classical
  have hcardU : #(T ∪ U) = #T + #U := Finset.card_union_of_disjoint hTU
  obtain ⟨ℬ, hℬsub, hℬcov, hℬdj, hℬbound⟩ :=
    exists_pairwiseDisjoint_irreducible_sum_le A hA f hη (#(T ∪ U)) (T ∪ U) le_rfl (hcardU ▸ hk)
  have hℬ_in_U : ∀ C ∈ ℬ, C ⊆ U := fun C hC a haC ↦
    (Finset.mem_union.mp (hℬcov C hC haC)).resolve_left
      (Finset.disjoint_right.mp hTdisj (mem_irreducibleSupport_iff.mpr ⟨C, hℬsub hC, haC⟩))
  have hsum_le_U : ∑ C ∈ ℬ, subsetFamilyNegentropy A hA f C ≤ subsetFamilyNegentropy A hA f U :=
    (sum_subsetFamilyNegentropy_le_biUnion A hA f ℬ id hℬdj).trans
      (subsetFamilyNegentropy_mono A hA f (Finset.biUnion_subset.mpr hℬ_in_U))
  have hmax : max (0 : ℝ) (2 * (#(T ∪ U) : ℝ) - 1) = 2 * ((#T + #U : ℕ) : ℝ) - 1 := by
    rw [hcardU]; have : (1 : ℝ) ≤ (#T + #U : ℕ) := by exact_mod_cast h1
    exact max_eq_right (by linarith)
  rw [hmax] at hℬbound; rw [subsetFamilyCondNegentropy_eq_sub A hA f hTU]; linarith

/-- Sharper conditional negentropy bound written in terms of `#(T ∪ U)`: for disjoint
`T, U : Finset κ` with `1 ≤ #T + #U ≤ k`, `0 < η`, and `T` disjoint from
`irreducibleSupport A hA f k η`, `J_A(T | U) ≤ (2 * #(T ∪ U) - 1) * η`. -/
theorem subsetFamilyCondNegentropy_le_union_of_disjoint_irreducibleSupport {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    {k : ℕ} {η : ℝ} (hη : 0 < η) {T U : Finset κ} (hTU : Disjoint T U) (h1 : 1 ≤ #T + #U)
    (hk : #T + #U ≤ k) (hTdisj : Disjoint T (irreducibleSupport A hA f k η)) :
    subsetFamilyCondNegentropy A hA f T U ≤ (2 * (#(T ∪ U) : ℝ) - 1) * η := by
  rw [Finset.card_union_of_disjoint hTU]
  exact subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport_sharp
    A hA f hη hTU h1 hk hTdisj

/-- **Low conditional negentropy**: if `T, U : Finset κ` are disjoint with `1 ≤ #T + #U ≤ k`,
`0 < η`, and `Disjoint T (irreducibleSupport A hA f k η)`, then `J_A(T | U) ≤ (2k - 1)η`. -/
theorem subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport {ι κ : Type*} [Fintype κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) {k : ℕ} {η : ℝ} (hη : 0 < η) {T U : Finset κ}
    (hTU : Disjoint T U) (h1 : 1 ≤ #T + #U) (hk : #T + #U ≤ k)
    (hTdisj : Disjoint T (irreducibleSupport A hA f k η)) :
    subsetFamilyCondNegentropy A hA f T U ≤ (2 * (k : ℝ) - 1) * η :=
  (subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport_sharp
    A hA f hη hTU h1 hk hTdisj).trans (mul_le_mul_of_nonneg_right (by
      have : ((#T + #U : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      linarith) hη.le)

/-- Unconditional low-negentropy corollary outside the irreducible support. -/
theorem subsetFamilyNegentropy_le_of_disjoint_irreducibleSupport {ι κ : Type*} [Fintype κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) {k : ℕ} (hk1 : 1 ≤ k) {η : ℝ} (hη : 0 < η) {T : Finset κ}
    (hTk : #T ≤ k) (hTdisj : Disjoint T (irreducibleSupport A hA f k η)) :
    subsetFamilyNegentropy A hA f T ≤ (2 * (k : ℝ) - 1) * η := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · rw [subsetFamilyNegentropy_empty]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    exact mul_nonneg (by linarith) hη.le
  · simpa using subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport A hA f hη
      (Finset.disjoint_empty_right T) (by simpa using hTne.card_pos) (by simpa using hTk) hTdisj
end LowConditionalNegentropy

/-! ### 4. Cardinality Bounds via Erdős–Rado Sunflowers -/

section ExtensionsAndSunflowers

/-- Universe-polymorphic codomain family for the coordinate projections `ι → ULift Bool` together
with `E : α → Type v`. -/
def coordPlusExtCod.{u, w, v} (ι : Type u) {α : Type w} (E : α → Type v) : ι ⊕ α → Type v :=
  Sum.elim (fun _ ↦ ULift.{v} Bool) E
lemma coordPlusExtCod_inl.{u, w, v} (ι : Type u) {α : Type w} (E : α → Type v) (i : ι) :
    coordPlusExtCod ι E (Sum.inl i) = ULift.{v} Bool := rfl
lemma coordPlusExtCod_inr.{u, w, v} (ι : Type u) {α : Type w} (E : α → Type v) (a : α) :
    coordPlusExtCod ι E (Sum.inr a) = E a := rfl
instance instFintypeCoordPlusExtCod.{u, w, v} {ι : Type u} {α : Type w} {E : α → Type v}
    [∀ a, Fintype (E a)] (z : ι ⊕ α) : Fintype (coordPlusExtCod ι E z) := match z with
  | Sum.inl _ => inferInstanceAs (Fintype (ULift.{v} Bool))
  | Sum.inr a => inferInstanceAs (Fintype (E a))
@[simp] lemma card_coordPlusExtCod_inl.{u, w, v} (ι : Type u) {α : Type w} (E : α → Type v)
    [∀ a, Fintype (E a)] (i : ι) : Fintype.card (coordPlusExtCod ι E (Sum.inl i)) = 2 :=
  (Fintype.card_ulift Bool).trans Fintype.card_bool
@[simp] lemma card_coordPlusExtCod_inr.{u, w, v} (ι : Type u) {α : Type w} (E : α → Type v)
    [∀ a, Fintype (E a)] (a : α) :
    Fintype.card (coordPlusExtCod ι E (Sum.inr a)) = Fintype.card (E a) := rfl
/-- Heterogeneous family `F₀ ∪ {g a : a ∈ α}` combining lifted Boolean coordinates with `g`. -/
def coordPlusExtFamily {ι α : Type*} {E : α → Type*} (g : ∀ a : α, (ι → Bool) → E a) :
    ∀ z : ι ⊕ α, (ι → Bool) → coordPlusExtCod ι E z :=
  fun z x ↦ match z with | Sum.inl i => ULift.up (x i) | Sum.inr a => g a x
lemma coordPlusExtFamily_def {ι α : Type*} {E : α → Type*} (g : ∀ a : α, (ι → Bool) → E a) :
    coordPlusExtFamily g =
      fun z x ↦ match z with | Sum.inl i => ULift.up (x i) | Sum.inr a => g a x := rfl
@[simp, grind =] lemma coordPlusExtFamily_inl {ι α : Type*} {E : α → Type*}
    (g : ∀ a : α, (ι → Bool) → E a) (i : ι) (x : ι → Bool) :
    coordPlusExtFamily g (Sum.inl i) x = ULift.up (x i) := rfl
@[simp, grind =] lemma coordPlusExtFamily_inr {ι α : Type*} {E : α → Type*}
    (g : ∀ a : α, (ι → Bool) → E a) (a : α) (x : ι → Bool) :
    coordPlusExtFamily g (Sum.inr a) x = g a x := rfl
/-- Specialization of `coordPlusExtFamily` to a single appended function `f : (ι → Bool) → D`. -/
def coordPlusFuncFamily {ι D : Type*} (f : (ι → Bool) → D) :
    ∀ z : ι ⊕ Unit, (ι → Bool) → coordPlusExtCod ι (fun _ : Unit ↦ D) z :=
  coordPlusExtFamily (fun _ : Unit ↦ f)
lemma coordPlusFuncFamily_def {ι D : Type*} (f : (ι → Bool) → D) :
    coordPlusFuncFamily f = coordPlusExtFamily (fun _ : Unit ↦ f) := rfl
@[simp, grind =] lemma coordPlusFuncFamily_inl {ι D : Type*} (f : (ι → Bool) → D) (i : ι)
    (x : ι → Bool) : coordPlusFuncFamily f (Sum.inl i) x = ULift.up (x i) := rfl
@[simp, grind =] lemma coordPlusFuncFamily_inr {ι D : Type*} (f : (ι → Bool) → D) (u : Unit)
    (x : ι → Bool) : coordPlusFuncFamily f (Sum.inr u) x = f x := rfl
/-- Specialization of `coordPlusExtFamily` to a finite set `Φ` of mod-`p` linear forms. -/
def coordPlusFormsFamily {ι : Type*} (p : ℕ) (Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)) :
    ∀ z : ι ⊕ ↥Φ, (ι → Bool) → coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) z :=
  coordPlusExtFamily (fun ψ : ↥Φ ↦ fun x ↦ ψ.1 (cubeVec p x))
lemma coordPlusFormsFamily_def {ι : Type*} (p : ℕ) (Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)) :
    coordPlusFormsFamily p Φ = coordPlusExtFamily (fun ψ : ↥Φ ↦ fun x ↦ ψ.1 (cubeVec p x)) := rfl
@[simp, grind =] lemma coordPlusFormsFamily_inl {ι : Type*} (p : ℕ)
    (Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)) (i : ι) (x : ι → Bool) :
    coordPlusFormsFamily p Φ (Sum.inl i) x = ULift.up (x i) := rfl
@[simp, grind =] lemma coordPlusFormsFamily_inr {ι : Type*} (p : ℕ)
    (Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)) (ψ : ↥Φ) (x : ι → Bool) :
    coordPlusFormsFamily p Φ (Sum.inr ψ) x = ψ.1 (cubeVec p x) := rfl

/-- **General Sunflower Lower Bound**: for any finite heterogeneous family
`f : ∀ a : κ, (ι → Bool) → D a`, `1 ≤ k`, and `0 < η`,
`η * ((#(irreducibleSubfamilies A hA f k η) / k) / k!) ^ (1 / k) ≤ J_A(Finset.univ)`. -/
theorem le_subsetFamilyNegentropy_of_card_irreducibleSubfamilies {ι κ : Type*} [Fintype κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    η * (((#(irreducibleSubfamilies A hA f k η) : ℝ) / (k : ℝ)) / (k.factorial : ℝ)) ^
        ((1 : ℝ) / (k : ℝ)) ≤ subsetFamilyNegentropy A hA f Finset.univ := by
  classical
  set ℱ := irreducibleSubfamilies A hA f k η; set K := #ℱ
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [hK0, Nat.cast_zero, zero_div, zero_div, Real.zero_rpow (by positivity), mul_zero]
    exact subsetFamilyNegentropy_nonneg A hA f Finset.univ
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hslice_ex : ∃ l ∈ Finset.Icc 1 k,
        (K : ℝ) / (k : ℝ) ≤ (#(ℱ.filter fun T ↦ #T = l) : ℝ) := by
      by_contra! hlt
      have hcov : ℱ ⊆ (Finset.Icc 1 k).biUnion fun l ↦ ℱ.filter fun T ↦ #T = l := fun T hT ↦
        Finset.mem_biUnion.mpr ⟨#T, Finset.mem_Icc.mpr
          ⟨(mem_irreducibleSubfamilies_iff.mp hT).2.nonempty.card_pos,
           (mem_irreducibleSubfamilies_iff.mp hT).1⟩, Finset.mem_filter.mpr ⟨hT, rfl⟩⟩
      have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩ hlt
      rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul,
        mul_div_cancel₀ _ hk_pos.ne'] at hsum_lt
      linarith [(by exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le :
        (K : ℝ) ≤ ∑ l ∈ Finset.Icc 1 k, (#(ℱ.filter fun T ↦ #T = l) : ℝ))]
    obtain ⟨l, hl_Icc, hl_card⟩ := hslice_ex; obtain ⟨_, hlk⟩ := Finset.mem_Icc.mp hl_Icc
    let ℱl := ℱ.filter fun T ↦ #T = l
    have hℱl_sized : (ℱl : Set (Finset κ)).Sized l := fun T hT ↦ (Finset.mem_filter.mp hT).2
    let x : ℝ := (((K : ℝ) / (k : ℝ)) / (k.factorial : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
    have hx_pos : 0 < x := Real.rpow_pos_of_pos (div_pos (div_pos (Nat.cast_pos.mpr hKpos) hk_pos)
      (Nat.cast_pos.mpr (Nat.factorial_pos k))) _
    let r : ℕ := Nat.ceil x; have hxr : x ≤ (r : ℝ) := Nat.le_ceil x
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos)) with hr1 | hr2
    · obtain ⟨T, hT⟩ := Finset.card_pos.mp hKpos
      have hηT := eta_le_subsetFamilyNegentropy_of_isIrreducibleSubfamily
        (mem_irreducibleSubfamilies_iff.mp hT).2
      have hTu := subsetFamilyNegentropy_mono A hA f (Finset.subset_univ T)
      linarith [mul_le_mul_of_nonneg_left
        (hxr.trans (by exact_mod_cast hr1.symm.le : (r : ℝ) ≤ 1)) hη.le]
    · have hr_lt_x : ((r - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.mp (by omega)
      have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
      have hpow_lt : ((r - 1 : ℕ) : ℝ) ^ k < (K : ℝ) / (k : ℝ) / (k.factorial : ℝ) := by
        have h1 := Real.rpow_lt_rpow hr1_pos.le hr_lt_x hk_pos
        rw [Real.rpow_natCast, show x ^ (k : ℝ) = (K : ℝ) / (k : ℝ) / (k.factorial : ℝ) by
          dsimp only [x]; rw [one_div]; exact Real.rpow_inv_rpow
            (div_nonneg (div_nonneg (Nat.cast_nonneg _) hk_pos.le) (Nat.cast_nonneg _))
            hk_pos.ne'] at h1
        exact h1
      have hnat_lt : (r - 1) ^ l * l.factorial < #ℱl := by
        exact_mod_cast show (((r - 1) ^ l * l.factorial : ℕ) : ℝ) < (#ℱl : ℝ) from by
          push_cast; exact ((mul_le_mul (pow_le_pow_right₀
              (by exact_mod_cast (by omega : 1 ≤ r - 1)) hlk)
            (by exact_mod_cast Nat.factorial_le hlk) (Nat.cast_nonneg _)
            (pow_nonneg hr1_pos.le _)).trans_lt
            ((lt_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hpow_lt)).trans_le hl_card
      obtain ⟨𝒮, h𝒮_sub, h𝒮_card, h𝒮_sun⟩ :=
        PaperLib.Finset.exists_sunflower_of_sized_of_card_lt hℱl_sized hnat_lt
      rw [PaperLib.Sunflower.isSunflower_def] at h𝒮_sun; obtain ⟨T₀, hT₀⟩ := h𝒮_sun
      have h𝒮_nt : (𝒮 : Set (Finset κ)).Nontrivial := Finset.one_lt_card.mp (h𝒮_card ▸ hr2)
      have hT₀_sub : ∀ S ∈ 𝒮, T₀ ⊆ S := fun S hS ↦
        hT₀.core_le_of_nontrivial h𝒮_nt (Finset.mem_coe.mpr hS)
      have hpetals_dj := (PaperLib.Sunflower.isSunflowerWithCore_iff_pairwise_disjoint_sdiff
        (s := (𝒮 : Set (Finset κ))) (c := T₀) hT₀_sub).mp hT₀
      have hpetals_ne : ∀ S ∈ 𝒮, (S \ T₀).Nonempty := fun S hS ↦ by
        by_contra hnot
        obtain ⟨S', hS', hSS'⟩ := h𝒮_nt.exists_ne S
        exact hSS'.symm (Finset.eq_of_subset_of_card_le ((Finset.sdiff_eq_empty_iff_subset.mp
            (Finset.not_nonempty_iff_eq_empty.mp hnot)).trans (hT₀_sub S' hS'))
          ((hℱl_sized (h𝒮_sub hS)).trans (hℱl_sized (h𝒮_sub hS')).symm).symm.le)
      have hxr_mul : η * x ≤ (r : ℝ) * η :=
        mul_comm (r : ℝ) η ▸ mul_le_mul_of_nonneg_left hxr hη.le
      rcases T₀.eq_empty_or_nonempty with rfl | hT₀ne
      · have hsum_η : (r : ℝ) * η ≤ ∑ S ∈ 𝒮, subsetFamilyNegentropy A hA f S := by
          rw [show (r : ℝ) * η = ∑ _S ∈ 𝒮, η by rw [Finset.sum_const, h𝒮_card, nsmul_eq_mul]]
          exact Finset.sum_le_sum fun S hS ↦ eta_le_subsetFamilyNegentropy_of_isIrreducibleSubfamily
            (mem_irreducibleSubfamilies_iff.mp (Finset.mem_filter.mp (h𝒮_sub hS)).1).2
        have hsup := sum_subsetFamilyNegentropy_le_biUnion A hA f 𝒮 id fun S₁ h₁ S₂ h₂ hne ↦ by
          have h := hpetals_dj h₁ h₂ hne; simp only [Finset.sdiff_empty] at h; exact h
        dsimp only [id_eq] at hsup
        linarith [subsetFamilyNegentropy_mono A hA f (Finset.subset_univ (𝒮.biUnion id))]
      · have hsum_η : (r : ℝ) * η ≤ ∑ S ∈ 𝒮, subsetFamilyCondNegentropy A hA f (S \ T₀) T₀ := by
          rw [show (r : ℝ) * η = ∑ _S ∈ 𝒮, η by rw [Finset.sum_const, h𝒮_card, nsmul_eq_mul]]
          exact Finset.sum_le_sum fun S hS ↦ (eta_le_subsetFamilyCondNegentropy_of_union_irreducible
            disjoint_sdiff_self_right hT₀ne (hpetals_ne S hS) (by
              rw [Finset.union_sdiff_of_subset (hT₀_sub S hS)]
              exact (mem_irreducibleSubfamilies_iff.mp
                (Finset.mem_filter.mp (h𝒮_sub hS)).1).2)).2
        have hsup := sum_subsetFamilyCondNegentropy_le_biUnion A hA f 𝒮 (fun S ↦ S \ T₀) T₀
          hpetals_dj
        have hcond_le : subsetFamilyCondNegentropy A hA f (𝒮.biUnion fun S ↦ S \ T₀) T₀ ≤
            subsetFamilyNegentropy A hA f Finset.univ := by
          rw [subsetFamilyCondNegentropy_eq_sub A hA f ((Finset.disjoint_biUnion_left 𝒮
            (fun S ↦ S \ T₀) T₀).mpr fun _ _ ↦ Finset.sdiff_disjoint)]
          linarith [subsetFamilyNegentropy_nonneg A hA f T₀, subsetFamilyNegentropy_mono A hA f
            (Finset.subset_univ ((𝒮.biUnion fun S ↦ S \ T₀) ∪ T₀))]
        linarith

/-- **General Extension Upper Bound**: for any finite coordinate index type `ι`, finite extension
index type `α`, family `g : ∀ a : α, (ι → Bool) → E a` into finite types `E a`, and nonempty subset
`A : Finset (ι → Bool)` of density at least `δ > 0`,
`J_A(coordPlusExtFamily g) ≤ log δ⁻¹ + ∑ a, log |E a|`. -/
theorem subsetFamilyNegentropy_coordPlusExtFamily_le {ι α : Type*} [Fintype ι] [Fintype α]
    {E : α → Type*} [∀ a, Fintype (E a)] (g : ∀ a : α, (ι → Bool) → E a)
    {A : Finset (ι → Bool)} (hA : A.Nonempty) {δ : ℝ} (hδ : 0 < δ) (hAδ : δ ≤ subsetDensity A) :
    subsetFamilyNegentropy A hA (coordPlusExtFamily g) Finset.univ ≤
      Real.log δ⁻¹ + ∑ a : α, Real.log (Fintype.card (E a)) := by
  classical
  let _ : ∀ z, Nonempty (coordPlusExtCod ι E z) := fun z ↦ ⟨coordPlusExtFamily g z (fun _ ↦ false)⟩
  let _ : ∀ a, Nonempty (E a) := fun a ↦ ⟨g a (fun _ ↦ false)⟩
  have hcard_eq : Real.log (Fintype.card (∀ z : (Finset.univ : Finset (ι ⊕ α)),
      coordPlusExtCod ι E z.1)) =
      (Fintype.card ι : ℝ) * Real.log 2 + ∑ a : α, Real.log (Fintype.card (E a)) := by
    rw [Fintype.card_pi, Finset.prod_coe_sort (Finset.univ : Finset (ι ⊕ α))
        (fun z ↦ Fintype.card (coordPlusExtCod ι E z)),
      Nat.cast_prod, Real.log_prod fun z _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
      Fintype.sum_sum_type]; simp only [card_coordPlusExtCod_inl, card_coordPlusExtCod_inr,
      Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hJ_eq : subsetFamilyNegentropy A hA (coordPlusExtFamily g) Finset.univ =
      (Fintype.card ι : ℝ) * Real.log 2 + ∑ a : α, Real.log (Fintype.card (E a)) -
        Real.log (#A : ℝ) := by
    rw [subsetFamilyNegentropy_eq_subsetNegentropy, subsetNegentropy_eq_log_card_sub, hcard_eq,
      subsetEntropy_of_injOn A hA _ fun x _ y _ hxy ↦ funext fun i ↦
        congrArg ULift.down (congrFun hxy ⟨Sum.inl i, Finset.mem_univ _⟩)]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hlog_le : Real.log δ + (Fintype.card ι : ℝ) * Real.log 2 ≤ Real.log (#A : ℝ) := by
    rw [subsetDensity_def] at hAδ
    have h1 := Real.log_le_log (mul_pos hδ hpow_pos) ((le_div_iff₀ hpow_pos).mp hAδ)
    rwa [Real.log_mul hδ.ne' hpow_pos.ne', Real.log_pow] at h1
  rw [hJ_eq, Real.log_inv]; linarith

/-- **General Extension Cardinality Bound**: for any finite coordinate index type `ι`, finite
extension index type `α`, family `g : ∀ a : α, (ι → Bool) → E a` into finite types `E a`, nonempty
`A : Finset (ι → Bool)` of density at least `δ > 0`, `1 ≤ k`, and `0 < η`, the number of
`(≤ k, η)`-irreducible subfamilies of `coordPlusExtFamily g` on `A` is at most
`(k + 1)! * (η⁻¹ * (log δ⁻¹ + ∑ a, log |E a|)) ^ k`. -/
theorem card_irreducibleSubfamilies_coordPlusExtFamily_le {ι α : Type*} [Fintype ι] [Fintype α]
    {E : α → Type*} [∀ a, Fintype (E a)] (g : ∀ a : α, (ι → Bool) → E a)
    {A : Finset (ι → Bool)} (hA : A.Nonempty) {k : ℕ} (hk : 1 ≤ k) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hAδ : δ ≤ subsetDensity A) :
    (#(irreducibleSubfamilies A hA (coordPlusExtFamily g) k η) : ℝ) ≤
      ((k + 1).factorial : ℝ) *
        (η⁻¹ * (Real.log δ⁻¹ + ∑ a : α, Real.log (Fintype.card (E a)))) ^ k := by
  set K : ℕ := #(irreducibleSubfamilies A hA (coordPlusExtFamily g) k η)
  have hdiv : (((K : ℝ) / (k : ℝ)) / (k.factorial : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
      η⁻¹ * (Real.log δ⁻¹ + ∑ a : α, Real.log (Fintype.card (E a))) := by
    rw [inv_mul_eq_div, le_div_iff₀' hη]
    exact (le_subsetFamilyNegentropy_of_card_irreducibleSubfamilies A hA _ hk hη).trans
      (subsetFamilyNegentropy_coordPlusExtFamily_le g hA hδ hAδ)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hdiv hkpos.le
  rw [one_div, Real.rpow_inv_rpow (by positivity) hkpos.ne', Real.rpow_natCast] at hpow_le
  have hK_le : (K : ℝ) ≤ (k : ℝ) * (k.factorial : ℝ) *
      (η⁻¹ * (Real.log δ⁻¹ + ∑ a : α, Real.log (Fintype.card (E a)))) ^ k := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le
      (mul_pos hkpos (Nat.cast_pos.mpr (Nat.factorial_pos k))).le
    rwa [show (k : ℝ) * (k.factorial : ℝ) * (((K : ℝ) / (k : ℝ)) / (k.factorial : ℝ)) =
      (K : ℝ) by field_simp [hkpos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]] at h1
  have hlog_nn : 0 ≤ Real.log δ⁻¹ + ∑ a : α, Real.log (Fintype.card (E a)) := by
    have hlogδ := Real.log_nonneg ((one_le_inv₀ hδ).mpr (hAδ.trans (subsetDensity_le_one A)))
    have hsum_nn : 0 ≤ ∑ a : α, Real.log (Fintype.card (E a)) := Finset.sum_nonneg fun a _ ↦ by
      have _ : Nonempty (E a) := ⟨g a (fun _ ↦ false)⟩
      exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := E a))
    linarith
  exact hK_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by
      rw [Nat.factorial_succ]; exact Nat.mul_le_mul_right _ (Nat.le_succ k) :
      k * k.factorial ≤ (k + 1).factorial))
    (pow_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) hlog_nn) k))

/-- **Negentropy upper bound for coordinates plus one function**: for any finite index type `ι`,
finite codomain `D`, function `f : (ι → Bool) → D`, and nonempty subset `A : Finset (ι → Bool)` of
density at least `δ > 0`, the joint negentropy of `coordPlusFuncFamily f` on `A` satisfies
`J_A(F₀ ∪ {f}) ≤ log δ⁻¹ + log |D|`. -/
theorem subsetFamilyNegentropy_coordPlusFuncFamily_le {ι D : Type*} [Fintype ι] [Fintype D]
    (f : (ι → Bool) → D) {A : Finset (ι → Bool)} (hA : A.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hAδ : δ ≤ subsetDensity A) :
    subsetFamilyNegentropy A hA (coordPlusFuncFamily f) Finset.univ ≤
      Real.log δ⁻¹ + Real.log (Fintype.card D) := by
  simpa [coordPlusFuncFamily_def] using
    subsetFamilyNegentropy_coordPlusExtFamily_le (fun _ : Unit ↦ f) hA hδ hAδ

/-- **Sunflower negentropy lower bound for coordinates plus one function**: for any finite index
type `ι`, finite codomain `D`, function `f : (ι → Bool) → D`, nonempty subset
`A : Finset (ι → Bool)`, `1 ≤ k`, and `0 < η`, if `K` is the number of `(≤ k, η)`-irreducible
subfamilies of `coordPlusFuncFamily f` on `A`, then
`η * ((K / k) / k!) ^ (1 / k) ≤ J_A(F₀ ∪ {f})`. -/
theorem le_subsetFamilyNegentropy_coordPlusFuncFamily {ι D : Type*} [Fintype ι] [Fintype D]
    (f : (ι → Bool) → D) (A : Finset (ι → Bool)) (hA : A.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    η * (((#(irreducibleSubfamilies A hA (coordPlusFuncFamily f) k η) : ℝ) / (k : ℝ)) /
        (k.factorial : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
      subsetFamilyNegentropy A hA (coordPlusFuncFamily f) Finset.univ :=
  le_subsetFamilyNegentropy_of_card_irreducibleSubfamilies A hA (coordPlusFuncFamily f) hk hη

/-- **Bounded number of irreducible subfamilies for coordinates plus one function**: for any finite
index type `ι`, finite codomain `D`, function `f : (ι → Bool) → D`, nonempty subset
`A : Finset (ι → Bool)` of density at least `δ > 0`, `1 ≤ k`, and `0 < η`, the number of
`(≤ k, η)`-irreducible subfamilies of `coordPlusFuncFamily f` on `A` is at most
`(k + 1)! * (η⁻¹ * log (δ⁻¹ * |D|)) ^ k`. -/
theorem card_irreducibleSubfamilies_coordPlusFuncFamily_le {ι D : Type*} [Fintype ι] [Fintype D]
    (f : (ι → Bool) → D) {A : Finset (ι → Bool)} (hA : A.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hAδ : δ ≤ subsetDensity A) :
    (#(irreducibleSubfamilies A hA (coordPlusFuncFamily f) k η) : ℝ) ≤
      ((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (δ⁻¹ * Fintype.card D)) ^ k := by
  have h := card_irreducibleSubfamilies_coordPlusExtFamily_le (fun _ : Unit ↦ f) hA hk hδ hη hAδ
  have _ : Nonempty D := ⟨f (fun _ ↦ false)⟩
  rw [Finset.univ_unique, Finset.sum_singleton, ← Real.log_mul (inv_ne_zero hδ.ne')
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h; exact h

/-- **Bounded number of irreducible subfamilies for coordinates plus mod-$p$ linear forms**: for any
finite index type `ι`, positive modulus `p` (`[NeZero p]`), finite set `Φ` of mod-`p` linear forms,
nonempty subset `A : Finset (ι → Bool)` of density at least `δ > 0`, `1 ≤ k`, and `0 < η`, the
number of `(≤ k, η)`-irreducible subfamilies of `coordPlusFormsFamily p Φ` on `A` is at most
`(k + 1)! * (η⁻¹ * log (δ⁻¹ * p ^ #Φ)) ^ k`. -/
theorem card_irreducibleSubfamilies_coordPlusFormsFamily_le {ι : Type*} [Fintype ι]
    {p : ℕ} [NeZero p] (Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p))
    {A : Finset (ι → Bool)} (hA : A.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hAδ : δ ≤ subsetDensity A) :
    (#(irreducibleSubfamilies A hA (coordPlusFormsFamily p Φ) k η) : ℝ) ≤
      ((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (δ⁻¹ * (p : ℝ) ^ #Φ)) ^ k := by
  have h := card_irreducibleSubfamilies_coordPlusExtFamily_le
    (fun ψ : ↥Φ ↦ fun x ↦ ψ.1 (cubeVec p x)) hA hk hδ hη hAδ
  have hsum : (∑ _ψ : ↥Φ, Real.log (Fintype.card (ZMod p))) = Real.log ((p : ℝ) ^ #Φ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, ZMod.card, nsmul_eq_mul,
      ← Real.log_pow]
  rw [hsum, ← Real.log_mul (inv_ne_zero hδ.ne')
    (pow_ne_zero _ (Nat.cast_pos.mpr (NeZero.pos p)).ne')] at h; exact h
end ExtensionsAndSunflowers

end Papers.arxiv_2309_14229
