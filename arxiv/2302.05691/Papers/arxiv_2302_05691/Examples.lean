module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zanyar A. Ameen, Baravan A. Asaad, and Ramadhan A Mohammed, "Methods of generating soft topologies
and soft separation axioms", arXiv:2302.05691, https://arxiv.org/abs/2302.05691. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_05691/README.md. -/

public import PaperLib.Topology.SoftTopology.Basic
public import PaperLib.Topology.SoftTopology.Generation
public import PaperLib.Topology.SoftTopology.Separation
public import PaperLib.Topology.Order.SorgenfreyLine

import Mathlib.Tactic.FinCases

/-!
# Separation Counterexamples and Sorgenfrey Witness (Section 5)

This module formalizes the counterexamples and separation witnesses from Section 5 of
Zanyar A. Ameen, Baravan A. Asaad, and Ramadhan A Mohammed,
*Methods of generating soft topologies and soft separation axioms*
(`main.tex`, lines 311--469):

1. **Soft $T_0$ without crisp $T_0$ (`ex1Tau`, `ex1_softT0Space`)**: a two-parameter crisp family
   on $\mathrm{Fin}\,3$ over $\mathrm{Bool}$ where neither slice topology is $T_0$, yet the
   Formula 1 soft topology is soft $T_0$ (with the 16-set characterization `ex1_formula1_mem_iff`
   and erratum soft set `ex1H10`).
2. **Soft $T_1$ without crisp $T_1$ (`exam2Tau`, `exam2_softT1Space`)**: a two-parameter crisp
   family on $\mathrm{Fin}\,2$ over $\mathrm{Bool}$ where neither slice topology is $T_1$, yet the
   9-element Formula 1 soft topology is soft $T_1$.
3. **Crisp regularity without soft regularity on a singleton (`examRegUnitTau`)**: the trivial
   indiscrete topologies on $\mathrm{Unit}$ indexed by $\mathrm{Bool}$ are regular, while their
   4-element Formula 1 soft topology fails soft regularity (`examRegUnit_not_softRegular`).
4. **Euclidean–Sorgenfrey witness on $\mathbb{R}$ (`realSorgenfreyTopology`,
   `examRegSorgenfreyTau`)**: pairing Euclidean $\mathbb{R}$ with the Sorgenfrey line yields crisp
   regular slices whose Formula 1 soft topology fails soft regularity at
   `F = {(false, [a, b]), (true, [c, d))}` whenever $x \in [a, b]$ and $x \notin [c, d)$
   (`examRegSorgenfrey_cannot_separate`, `examRegSorgenfrey_not_softRegular`).
5. **Soft normality without crisp normality (`examSoftNormalSigma`)**: an explicit 11-element soft
   topology on $\mathrm{Fin}\,3$ over $\mathrm{Bool}$ that is soft normal because every pair of
   nonempty soft closed sets intersects (`examSoftNormal_softNormalSpace`), while its `false` crisp
   slice fails normality (`examSoftNormal_not_crispNormal_false`).
6. **Non-normal crisp slice destroying Formula 1 soft normality (`milan2Tau`)**: combining the
   indiscrete topology with the included-point topology at $0$ on $\mathrm{Fin}\,3$ produces one
   normal and one non-normal crisp slice whose 10-element Formula 1 soft topology fails soft
   normality (`milan2_not_softNormal`).

## Main declarations

- `Papers.arxiv_2302_05691.ex1Tau`, `Papers.arxiv_2302_05691.ex1Tau_def`,
  `Papers.arxiv_2302_05691.isOpen_ex1Tau_false_iff`,
  `Papers.arxiv_2302_05691.isOpen_ex1Tau_true_iff`,
  `Papers.arxiv_2302_05691.ex1H10`, `Papers.arxiv_2302_05691.ex1H10_def`,
  `Papers.arxiv_2302_05691.ex1H10_apply`, `Papers.arxiv_2302_05691.ex1_not_t0_false`,
  `Papers.arxiv_2302_05691.ex1_not_t0_true`,
  `Papers.arxiv_2302_05691.ex1_formula1_slice_iff`,
  `Papers.arxiv_2302_05691.ex1_formula1_mem_iff`, `Papers.arxiv_2302_05691.ex1_softT0Space`.
- `Papers.arxiv_2302_05691.exam2Tau`, `Papers.arxiv_2302_05691.exam2Tau_def`,
  `Papers.arxiv_2302_05691.isOpen_exam2Tau_false_iff`,
  `Papers.arxiv_2302_05691.isOpen_exam2Tau_true_iff`,
  `Papers.arxiv_2302_05691.exam2_not_t1_false`,
  `Papers.arxiv_2302_05691.exam2_not_t1_true`,
  `Papers.arxiv_2302_05691.exam2_formula1_mem_iff`,
  `Papers.arxiv_2302_05691.exam2_softT1Space`.
- `Papers.arxiv_2302_05691.examRegUnitTau`, `Papers.arxiv_2302_05691.examRegUnitTau_def`,
  `Papers.arxiv_2302_05691.examRegUnitTau_apply`,
  `Papers.arxiv_2302_05691.examRegUnit_crisp_regular`,
  `Papers.arxiv_2302_05691.examRegUnit_formula1_mem_iff`,
  `Papers.arxiv_2302_05691.examRegUnit_not_softRegular`.
- `Papers.arxiv_2302_05691.realSorgenfreyTopology`,
  `Papers.arxiv_2302_05691.realSorgenfreyTopology_def`,
  `Papers.arxiv_2302_05691.isOpen_realSorgenfreyTopology_iff`,
  `Papers.arxiv_2302_05691.isClosed_realSorgenfreyTopology_Ico`,
  `Papers.arxiv_2302_05691.isOpen_realSorgenfreyTopology_Ico`,
  `Papers.arxiv_2302_05691.isOpen_realSorgenfreyTopology_iff_Ico`,
  `Papers.arxiv_2302_05691.examRegSorgenfreyTau`,
  `Papers.arxiv_2302_05691.examRegSorgenfreyTau_def`,
  `Papers.arxiv_2302_05691.examRegSorgenfreyTau_apply`,
  `Papers.arxiv_2302_05691.examRegSorgenfrey_crisp_regular`,
  `Papers.arxiv_2302_05691.examRegSorgenfrey_cannot_separate`,
  `Papers.arxiv_2302_05691.examRegSorgenfrey_not_softRegular`.
- `Papers.arxiv_2302_05691.mem_examSoftNormalList_iff`,
  `Papers.arxiv_2302_05691.examSoftNormalSigma`,
  `Papers.arxiv_2302_05691.examSoftNormalSigma_def`,
  `Papers.arxiv_2302_05691.isSoftOpen_examSoftNormalSigma_iff`,
  `Papers.arxiv_2302_05691.isSoftOpen_examSoftNormalSigma_slice_iff`,
  `Papers.arxiv_2302_05691.examSoftNormal_softNormalSpace`,
  `Papers.arxiv_2302_05691.examSoftNormal_not_crispNormal_false`,
  `Papers.arxiv_2302_05691.exists_softNormalSpace_not_normalSpace_crispTopology`.
- `Papers.arxiv_2302_05691.milan2Tau`, `Papers.arxiv_2302_05691.milan2Tau_def`,
  `Papers.arxiv_2302_05691.isOpen_milan2Tau_false_iff`,
  `Papers.arxiv_2302_05691.isOpen_milan2Tau_true_iff`,
  `Papers.arxiv_2302_05691.milan2_normal_false`,
  `Papers.arxiv_2302_05691.milan2_not_normal_true`,
  `Papers.arxiv_2302_05691.milan2_formula1_mem_iff`,
  `Papers.arxiv_2302_05691.milan2_not_softNormal`.

## Source correspondence

Anchored to `main.tex` (Section 5, lines 311--469):

- Example `\ref{ex1}` (lines 312--337): `ex1Tau`, `ex1H10`, `ex1_not_t0_false`, `ex1_not_t0_true`,
  `ex1_formula1_mem_iff`, `ex1_softT0Space`.
- Example `\ref{exam2}` (lines 348--365): `exam2Tau`, `exam2_not_t1_false`, `exam2_not_t1_true`,
  `exam2_formula1_mem_iff`, `exam2_softT1Space`.
- Unnumbered singleton regularity example (lines 409--411): `examRegUnitTau`,
  `examRegUnit_crisp_regular`, `examRegUnit_formula1_mem_iff`, `examRegUnit_not_softRegular`.
- Unnumbered Sorgenfrey regularity example (lines 415--417): `realSorgenfreyTopology`,
  `isOpen_realSorgenfreyTopology_Ico`, `isOpen_realSorgenfreyTopology_iff_Ico`,
  `examRegSorgenfreyTau`, `examRegSorgenfrey_crisp_regular`, `examRegSorgenfrey_cannot_separate`,
  `examRegSorgenfrey_not_softRegular`.
- Unnumbered soft-normal / non-crisp-normal example (lines 433--449): `examSoftNormalSigma`,
  `examSoftNormal_softNormalSpace`, `examSoftNormal_not_crispNormal_false`,
  `exists_softNormalSpace_not_normalSpace_crispTopology`.
- Example `\ref{milan2}` (lines 453--468): `milan2Tau`, `milan2_normal_false`,
  `milan2_not_normal_true`, `milan2_formula1_mem_iff`, `milan2_not_softNormal`.

## Formalization Notes

- Example `\ref{ex1}` (`main.tex`, line 329) lists a 17th set
  $(H_{10}, E) = \{(e_1, \{x_1\}), (e_2, \{x_2\})\}$ (`ex1H10`) as an element of
  $\mathcal{T}(\Sigma)$, which is not in `formula1 ex1Tau` because $\{x_2\} \notin \Sigma_{e_2}$
  (the true Formula 1 topology has $|\Sigma_{e_1}| \cdot |\Sigma_{e_2}| = 4 \cdot 4 = 16$ soft open
  sets). The repaired 16-element topology `formula1 ex1Tau` (`ex1_formula1_mem_iff`) still
  witnesses soft $T_0$ (`ex1_softT0Space`).
-/

@[expose] public section

namespace Papers.arxiv_2302_05691

open SoftTopologicalSpace

open scoped Topology

section Helpers

private lemma not_t0Space_of_forall_isOpen_iff {X : Type*} (τ : TopologicalSpace X) {a b : X}
    (hab : a ≠ b) (h : ∀ U : Set X, IsOpen[τ] U → (a ∈ U ↔ b ∈ U)) : ¬ @T0Space X τ := by
  intro hT0
  exact hab (@Inseparable.eq X τ hT0 a b ((@inseparable_iff_forall_isOpen X τ a b).mpr h))

private lemma not_t1Space_of_not_isOpen_compl_singleton {X : Type*} (τ : TopologicalSpace X)
    {a : X} (h : ¬ IsOpen[τ] ({a}ᶜ : Set X)) : ¬ @T1Space X τ := by
  intro hT1
  have hclosed : IsClosed[τ] ({a} : Set X) := @isClosed_singleton _ τ hT1 a
  exact h hclosed.isOpen_compl

private lemma not_normalSpace_of_focal_point {X : Type*} (τ : TopologicalSpace X)
    {A B : Set X} (hA : IsClosed[τ] A) (hB : IsClosed[τ] B) (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (x₀ : X) (hx : ∀ U : Set X, IsOpen[τ] U → U.Nonempty → x₀ ∈ U) : ¬ @NormalSpace X τ := by
  intro hNorm
  let _ := τ
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation hA hB hAB
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  exact Set.disjoint_left.mp huv (hx u hu ⟨a, hau ha⟩) (hx v hv ⟨b, hbv hb⟩)

end Helpers

section Example1

/-- The parameter-indexed crisp topologies on $\mathrm{Fin}\,3$ over $\mathrm{Bool}$:
`false` carries open sets $\{\emptyset, \{0\}, \{1, 2\}, \mathrm{univ}\}$ and `true` carries open
sets $\{\emptyset, \{2\}, \{0, 1\}, \mathrm{univ}\}$. -/
@[instance_reducible]
def ex1Tau (e : Bool) : TopologicalSpace (Fin 3) :=
  if !e then
    { IsOpen := fun U ↦ (1 : Fin 3) ∈ U ↔ (2 : Fin 3) ∈ U
      isOpen_univ := iff_of_true (Set.mem_univ _) (Set.mem_univ _)
      isOpen_inter := fun _ _ hU hV ↦ by simp only [Set.mem_inter_iff]; exact and_congr hU hV
      isOpen_sUnion := fun _ hS ↦ by
        simp only [Set.mem_sUnion]
        exact exists_congr fun U ↦ and_congr_right fun hUS ↦ hS U hUS }
  else
    { IsOpen := fun U ↦ (0 : Fin 3) ∈ U ↔ (1 : Fin 3) ∈ U
      isOpen_univ := iff_of_true (Set.mem_univ _) (Set.mem_univ _)
      isOpen_inter := fun _ _ hU hV ↦ by simp only [Set.mem_inter_iff]; exact and_congr hU hV
      isOpen_sUnion := fun _ hS ↦ by
        simp only [Set.mem_sUnion]
        exact exists_congr fun U ↦ and_congr_right fun hUS ↦ hS U hUS }

/-- Definitional unfolding of `ex1Tau`. -/
lemma ex1Tau_def (e : Bool) :
    IsOpen[ex1Tau e] = fun U : Set (Fin 3) ↦
      if !e then ((1 : Fin 3) ∈ U ↔ (2 : Fin 3) ∈ U)
      else ((0 : Fin 3) ∈ U ↔ (1 : Fin 3) ∈ U) := by
  cases e <;> rfl

/-- Open-set characterization for `ex1Tau false`:
$\{\emptyset, \{0\}, \{1, 2\}, \mathrm{univ}\}$. -/
@[simp, grind =]
lemma isOpen_ex1Tau_false_iff {U : Set (Fin 3)} :
    IsOpen[ex1Tau false] U ↔ U ∈ ({∅, {0}, {1, 2}, Set.univ} : Set (Set (Fin 3))) := by
  have hdef : IsOpen[ex1Tau false] U ↔ ((1 : Fin 3) ∈ U ↔ (2 : Fin 3) ∈ U) := Iff.rfl
  rw [hdef]
  constructor
  · intro h12
    by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U
    · have h2 : (2 : Fin 3) ∈ U := h12.mp h1
      right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
    · have h2 : (2 : Fin 3) ∉ U := mt h12.mpr h1
      right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
    · have h2 : (2 : Fin 3) ∈ U := h12.mp h1
      right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
    · have h2 : (2 : Fin 3) ∉ U := mt h12.mpr h1
      left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Open-set characterization for `ex1Tau true`: $\{\emptyset, \{2\}, \{0, 1\}, \mathrm{univ}\}$. -/
@[simp, grind =]
lemma isOpen_ex1Tau_true_iff {U : Set (Fin 3)} :
    IsOpen[ex1Tau true] U ↔ U ∈ ({∅, {2}, {0, 1}, Set.univ} : Set (Set (Fin 3))) := by
  have hdef : IsOpen[ex1Tau true] U ↔ ((0 : Fin 3) ∈ U ↔ (1 : Fin 3) ∈ U) := Iff.rfl
  rw [hdef]
  constructor
  · intro h01
    by_cases h2 : (2 : Fin 3) ∈ U <;> by_cases h0 : (0 : Fin 3) ∈ U
    · have h1 : (1 : Fin 3) ∈ U := h01.mp h0
      right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
    · have h1 : (1 : Fin 3) ∉ U := mt h01.mpr h0
      right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
    · have h1 : (1 : Fin 3) ∈ U := h01.mp h0
      right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
    · have h1 : (1 : Fin 3) ∉ U := mt h01.mpr h0
      left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- The soft set `false ↦ {0}`, `true ↦ {1}` on $\mathrm{Fin}\,3$ over $\mathrm{Bool}$, which does
not belong to `formula1 ex1Tau`. -/
def ex1H10 : SoftSet (Fin 3) Bool :=
  ⟨fun e ↦ if !e then {0} else {1}⟩

/-- Definitional unfolding of `ex1H10`. -/
lemma ex1H10_def :
    ex1H10 = (⟨fun e ↦ if !e then {0} else {1}⟩ : SoftSet (Fin 3) Bool) := rfl

/-- Evaluation of `ex1H10` at parameter `e : Bool`. -/
@[simp]
lemma ex1H10_apply (e : Bool) : ex1H10 e = if !e then {0} else {1} := rfl

/-- The crisp topology `ex1Tau false` is not $T_0$. -/
theorem ex1_not_t0_false : ¬ @T0Space (Fin 3) (ex1Tau false) :=
  not_t0Space_of_forall_isOpen_iff (ex1Tau false) (by decide : (1 : Fin 3) ≠ 2) fun U hU ↦ by
    rcases isOpen_ex1Tau_false_iff.mp hU with rfl | rfl | rfl | rfl <;> simp

/-- The crisp topology `ex1Tau true` is not $T_0$. -/
theorem ex1_not_t0_true : ¬ @T0Space (Fin 3) (ex1Tau true) :=
  not_t0Space_of_forall_isOpen_iff (ex1Tau true) (by decide : (0 : Fin 3) ≠ 1) fun U hU ↦ by
    rcases isOpen_ex1Tau_true_iff.mp hU with rfl | rfl | rfl | rfl <;> simp

/-- Slicewise characterization of soft openness in `formula1 ex1Tau`. -/
theorem ex1_formula1_slice_iff (F : SoftSet (Fin 3) Bool) :
    (formula1 ex1Tau).IsSoftOpen F ↔
      F false ∈ ({∅, {0}, {1, 2}, Set.univ} : Set (Set (Fin 3))) ∧
        F true ∈ ({∅, {2}, {0, 1}, Set.univ} : Set (Set (Fin 3))) := by
  rw [isSoftOpen_formula1_iff, Bool.forall_bool, isOpen_ex1Tau_false_iff, isOpen_ex1Tau_true_iff]

/-- Exact 16-element enumeration of the soft open sets of `formula1 ex1Tau`. -/
theorem ex1_formula1_mem_iff (F : SoftSet (Fin 3) Bool) :
    (formula1 ex1Tau).IsSoftOpen F ↔
      F ∈ ({∅,
        ⟨fun e ↦ if !e then Set.univ else ∅⟩,
        ⟨fun e ↦ if !e then {0} else ∅⟩,
        ⟨fun e ↦ if !e then {1, 2} else ∅⟩,
        ⟨fun e ↦ if !e then ∅ else Set.univ⟩,
        ⟨fun e ↦ if !e then {0} else Set.univ⟩,
        ⟨fun e ↦ if !e then {1, 2} else Set.univ⟩,
        ⟨fun e ↦ if !e then ∅ else {0, 1}⟩,
        ⟨fun e ↦ if !e then Set.univ else {0, 1}⟩,
        ⟨fun e ↦ if !e then {0} else {0, 1}⟩,
        ⟨fun e ↦ if !e then {1, 2} else {0, 1}⟩,
        ⟨fun e ↦ if !e then ∅ else {2}⟩,
        ⟨fun e ↦ if !e then Set.univ else {2}⟩,
        ⟨fun e ↦ if !e then {0} else {2}⟩,
        ⟨fun e ↦ if !e then {1, 2} else {2}⟩,
        SoftSet.univ} : Set (SoftSet (Fin 3) Bool)) := by
  rw [ex1_formula1_slice_iff]
  constructor
  · rintro ⟨hf, ht⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ht ⊢
    rcases hf with hf | hf | hf | hf <;> rcases ht with ht | ht | ht | ht <;>
      simp only [SoftSet.ext_iff, Bool.forall_bool, SoftSet.empty_apply, SoftSet.univ_apply,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hf, ht,
        true_and, and_true, true_or, or_true]
  · intro hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The Formula 1 soft topology `formula1 ex1Tau` is soft $T_0$, even though neither crisp slice
topology is $T_0$. -/
theorem ex1_softT0Space : @SoftT0Space (Fin 3) Bool (formula1 ex1Tau) := by
  let _ := formula1 ex1Tau
  refine softT0Space_iff.mpr fun x y hxy ↦ ?_
  have hH5 : (formula1 ex1Tau).IsSoftOpen (SoftSet.coSingleAt false {0}) :=
    isSoftOpen_formula1_coSingleAt (isOpen_ex1Tau_false_iff.mpr (by simp))
  have hH8 : (formula1 ex1Tau).IsSoftOpen (SoftSet.coSingleAt true {0, 1}) :=
    isSoftOpen_formula1_coSingleAt (isOpen_ex1Tau_true_iff.mpr (by simp))
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact Or.inl ⟨SoftSet.coSingleAt false {0}, hH5, by simp, by simp⟩
  · exact Or.inl ⟨SoftSet.coSingleAt false {0}, hH5, by simp, by simp⟩
  · exact Or.inr ⟨SoftSet.coSingleAt false {0}, hH5, by simp, by simp⟩
  · exact absurd rfl hxy
  · exact Or.inl ⟨SoftSet.coSingleAt true {0, 1}, hH8, by simp, by simp⟩
  · exact Or.inr ⟨SoftSet.coSingleAt false {0}, hH5, by simp, by simp⟩
  · exact Or.inr ⟨SoftSet.coSingleAt true {0, 1}, hH8, by simp, by simp⟩
  · exact absurd rfl hxy

end Example1

section Example2

/-- The parameter-indexed crisp topologies on $\mathrm{Fin}\,2$ over $\mathrm{Bool}$:
`false` carries open sets $\{\emptyset, \{0\}, \mathrm{univ}\}$ and `true` carries open sets
$\{\emptyset, \{1\}, \mathrm{univ}\}$. -/
@[instance_reducible]
def exam2Tau (e : Bool) : TopologicalSpace (Fin 2) :=
  if !e then
    { IsOpen := fun U ↦ (1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U
      isOpen_univ := fun _ ↦ Set.mem_univ 0
      isOpen_inter := fun _ _ hU hV ⟨h1U, h1V⟩ ↦ ⟨hU h1U, hV h1V⟩
      isOpen_sUnion := fun _ hS ⟨U, hUS, h1U⟩ ↦ ⟨U, hUS, hS U hUS h1U⟩ }
  else
    { IsOpen := fun U ↦ (0 : Fin 2) ∈ U → (1 : Fin 2) ∈ U
      isOpen_univ := fun _ ↦ Set.mem_univ 1
      isOpen_inter := fun _ _ hU hV ⟨h0U, h0V⟩ ↦ ⟨hU h0U, hV h0V⟩
      isOpen_sUnion := fun _ hS ⟨U, hUS, h0U⟩ ↦ ⟨U, hUS, hS U hUS h0U⟩ }

/-- Definitional unfolding of `exam2Tau`. -/
lemma exam2Tau_def (e : Bool) :
    IsOpen[exam2Tau e] = fun U : Set (Fin 2) ↦
      if !e then ((1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U)
      else ((0 : Fin 2) ∈ U → (1 : Fin 2) ∈ U) := by
  cases e <;> rfl

/-- Open-set characterization for `exam2Tau false`: $\{\emptyset, \{0\}, \mathrm{univ}\}$. -/
@[simp, grind =]
lemma isOpen_exam2Tau_false_iff {U : Set (Fin 2)} :
    IsOpen[exam2Tau false] U ↔ U ∈ ({∅, {0}, Set.univ} : Set (Set (Fin 2))) := by
  have hdef : IsOpen[exam2Tau false] U ↔ ((1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U) := Iff.rfl
  rw [hdef]
  constructor
  · intro h10
    by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
    · right; right; ext x; fin_cases x <;> simp [h0, h1]
    · right; left; ext x; fin_cases x <;> simp [h0, h1]
    · exact False.elim (h0 (h10 h1))
    · left; ext x; fin_cases x <;> simp [h0, h1]
  · rintro (rfl | rfl | rfl) <;> simp

/-- Open-set characterization for `exam2Tau true`: $\{\emptyset, \{1\}, \mathrm{univ}\}$. -/
@[simp, grind =]
lemma isOpen_exam2Tau_true_iff {U : Set (Fin 2)} :
    IsOpen[exam2Tau true] U ↔ U ∈ ({∅, {1}, Set.univ} : Set (Set (Fin 2))) := by
  have hdef : IsOpen[exam2Tau true] U ↔ ((0 : Fin 2) ∈ U → (1 : Fin 2) ∈ U) := Iff.rfl
  rw [hdef]
  constructor
  · intro h01
    by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
    · right; right; ext x; fin_cases x <;> simp [h0, h1]
    · exact False.elim (h1 (h01 h0))
    · right; left; ext x; fin_cases x <;> simp [h0, h1]
    · left; ext x; fin_cases x <;> simp [h0, h1]
  · rintro (rfl | rfl | rfl) <;> simp

/-- The crisp topology `exam2Tau false` is not $T_1$. -/
theorem exam2_not_t1_false : ¬ @T1Space (Fin 2) (exam2Tau false) :=
  not_t1Space_of_not_isOpen_compl_singleton (exam2Tau false) (by
    rw [isOpen_exam2Tau_false_iff]
    have h1 : (1 : Fin 2) ∈ ({0}ᶜ : Set (Fin 2)) := by decide
    rintro (h | h | h)
    · rw [h] at h1; exact h1
    · rw [h] at h1; exact (by decide : (1 : Fin 2) ≠ 0) h1
    · have h0 : (0 : Fin 2) ∈ ({0}ᶜ : Set (Fin 2)) := h.symm ▸ Set.mem_univ 0
      exact h0 rfl)

/-- The crisp topology `exam2Tau true` is not $T_1$. -/
theorem exam2_not_t1_true : ¬ @T1Space (Fin 2) (exam2Tau true) :=
  not_t1Space_of_not_isOpen_compl_singleton (exam2Tau true) (by
    rw [isOpen_exam2Tau_true_iff]
    have h0 : (0 : Fin 2) ∈ ({1}ᶜ : Set (Fin 2)) := by decide
    rintro (h | h | h)
    · rw [h] at h0; exact h0
    · rw [h] at h0; exact (by decide : (0 : Fin 2) ≠ 1) h0
    · have h1 : (1 : Fin 2) ∈ ({1}ᶜ : Set (Fin 2)) := h.symm ▸ Set.mem_univ 1
      exact h1 rfl)

/-- Exact 9-element enumeration of the soft open sets of `formula1 exam2Tau`. -/
theorem exam2_formula1_mem_iff (F : SoftSet (Fin 2) Bool) :
    (formula1 exam2Tau).IsSoftOpen F ↔
      F ∈ ({∅,
        ⟨fun e ↦ if !e then ∅ else Set.univ⟩,
        ⟨fun e ↦ if !e then Set.univ else ∅⟩,
        ⟨fun e ↦ if !e then ∅ else {1}⟩,
        ⟨fun e ↦ if !e then Set.univ else {1}⟩,
        ⟨fun e ↦ if !e then {0} else ∅⟩,
        ⟨fun e ↦ if !e then {0} else Set.univ⟩,
        ⟨fun e ↦ if !e then {0} else {1}⟩,
        SoftSet.univ} : Set (SoftSet (Fin 2) Bool)) := by
  rw [isSoftOpen_formula1_iff, Bool.forall_bool, isOpen_exam2Tau_false_iff,
    isOpen_exam2Tau_true_iff]
  constructor
  · rintro ⟨hf, ht⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ht ⊢
    rcases hf with hf | hf | hf <;> rcases ht with ht | ht | ht <;>
      simp only [SoftSet.ext_iff, Bool.forall_bool, SoftSet.empty_apply, SoftSet.univ_apply,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hf, ht,
        true_and, and_true, true_or, or_true]
  · intro hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The Formula 1 soft topology `formula1 exam2Tau` is soft $T_1$, even though neither crisp slice
topology is $T_1$. -/
theorem exam2_softT1Space : @SoftT1Space (Fin 2) Bool (formula1 exam2Tau) := by
  let _ := formula1 exam2Tau
  refine softT1Space_iff.mpr fun x y hxy ↦ ?_
  have hH6 : (formula1 exam2Tau).IsSoftOpen (SoftSet.coSingleAt false {0}) :=
    isSoftOpen_formula1_coSingleAt (isOpen_exam2Tau_false_iff.mpr (by simp))
  have hH4 : (formula1 exam2Tau).IsSoftOpen (SoftSet.coSingleAt true {1}) :=
    isSoftOpen_formula1_coSingleAt (isOpen_exam2Tau_true_iff.mpr (by simp))
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact ⟨⟨SoftSet.coSingleAt false {0}, hH6, by simp, by simp⟩,
      ⟨SoftSet.coSingleAt true {1}, hH4, by simp, by simp⟩⟩
  · exact ⟨⟨SoftSet.coSingleAt true {1}, hH4, by simp, by simp⟩,
      ⟨SoftSet.coSingleAt false {0}, hH6, by simp, by simp⟩⟩
  · exact absurd rfl hxy

end Example2

section ExamRegUnit

/-- The constant indiscrete crisp family on $\mathrm{Unit}$ indexed by $\mathrm{Bool}$. -/
@[instance_reducible]
def examRegUnitTau : Bool → TopologicalSpace Unit :=
  fun _ ↦ ⊤

/-- Definitional unfolding of `examRegUnitTau`. -/
lemma examRegUnitTau_def : examRegUnitTau = (fun _ : Bool ↦ (⊤ : TopologicalSpace Unit)) := rfl

/-- Evaluation of `examRegUnitTau` at parameter `e : Bool`. -/
@[simp]
lemma examRegUnitTau_apply (e : Bool) : examRegUnitTau e = ⊤ := rfl

/-- Every crisp slice topology `examRegUnitTau e` is regular on $\mathrm{Unit}$. -/
theorem examRegUnit_crisp_regular (e : Bool) : @RegularSpace Unit (examRegUnitTau e) := by
  let _ := examRegUnitTau e
  refine ⟨fun {s a} _ ha ↦ ?_⟩
  have hse : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ha (Subsingleton.elim x a ▸ hx)
  rw [hse, nhdsSet_empty]
  exact disjoint_bot_left

/-- Exact 4-element enumeration of the soft open sets of `formula1 examRegUnitTau`. -/
theorem examRegUnit_formula1_mem_iff (F : SoftSet Unit Bool) :
    (formula1 examRegUnitTau).IsSoftOpen F ↔
      F ∈ ({∅,
        ⟨fun e ↦ if !e then ∅ else Set.univ⟩,
        ⟨fun e ↦ if !e then Set.univ else ∅⟩,
        SoftSet.univ} : Set (SoftSet Unit Bool)) := by
  rw [isSoftOpen_formula1_iff, Bool.forall_bool, examRegUnitTau_apply, examRegUnitTau_apply,
    TopologicalSpace.isOpen_top_iff, TopologicalSpace.isOpen_top_iff]
  constructor
  · rintro ⟨hf, ht⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hf with hf | hf <;> rcases ht with ht | ht <;>
      simp only [SoftSet.ext_iff, Bool.forall_bool, SoftSet.empty_apply, SoftSet.univ_apply,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hf, ht,
        true_and, and_true, true_or, or_true]
  · intro hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp

/-- The Formula 1 soft topology `formula1 examRegUnitTau` on $\mathrm{Unit}$ over $\mathrm{Bool}$
is not soft regular, even though every crisp slice topology is regular. -/
theorem examRegUnit_not_softRegular :
    ¬ @SoftRegularSpace Unit Bool (formula1 examRegUnitTau) := by
  intro hReg
  have hF1 : (formula1 examRegUnitTau).IsSoftOpen (SoftSet.singleAt true Set.univ) :=
    isSoftOpen_formula1_singleAt (@isOpen_univ _ (examRegUnitTau true))
  have hconst := @isSoftOpen_const_of_softRegular Unit Bool (formula1 examRegUnitTau) hReg
    (SoftSet.singleAt true Set.univ) hF1 true false
  rw [SoftSet.singleAt_self, SoftSet.singleAt_ne (by decide)] at hconst
  have hmem : () ∈ (∅ : Set Unit) := hconst ▸ Set.mem_univ ()
  exact hmem

end ExamRegUnit

section ExamRegSorgenfrey

/-- The Sorgenfrey (lower-limit) topology on $\mathbb{R}$, induced from
`TopologicalSpace.SorgenfreyLine` via `SorgenfreyLine.ofReal`. -/
@[instance_reducible]
def realSorgenfreyTopology : TopologicalSpace ℝ :=
  TopologicalSpace.induced TopologicalSpace.SorgenfreyLine.ofReal
    TopologicalSpace.SorgenfreyLine.instTopologicalSpace

/-- Definitional unfolding of `realSorgenfreyTopology`. -/
lemma realSorgenfreyTopology_def :
    realSorgenfreyTopology =
      TopologicalSpace.induced TopologicalSpace.SorgenfreyLine.ofReal
        TopologicalSpace.SorgenfreyLine.instTopologicalSpace :=
  rfl

/-- Characterization of open sets in `realSorgenfreyTopology`. -/
lemma isOpen_realSorgenfreyTopology_iff {U : Set ℝ} :
    IsOpen[realSorgenfreyTopology] U ↔
      ∃ V : Set TopologicalSpace.SorgenfreyLine,
        IsOpen V ∧ TopologicalSpace.SorgenfreyLine.ofReal ⁻¹' V = U :=
  isOpen_induced_iff

/-- Every half-open interval $[c, d)$ is closed in `realSorgenfreyTopology`. -/
lemma isClosed_realSorgenfreyTopology_Ico (c d : ℝ) :
    IsClosed[realSorgenfreyTopology] (Set.Ico c d) := by
  let _ := realSorgenfreyTopology
  rw [realSorgenfreyTopology_def, isClosed_induced_iff]
  refine ⟨Set.Ico (TopologicalSpace.SorgenfreyLine.ofReal c)
      (TopologicalSpace.SorgenfreyLine.ofReal d),
    TopologicalSpace.SorgenfreyLine.isClosed_Ico _ _, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_Ico,
    TopologicalSpace.SorgenfreyLine.ofReal_le_ofReal,
    TopologicalSpace.SorgenfreyLine.ofReal_lt_ofReal]

/-- Every half-open interval $[a, b)$ is open in `realSorgenfreyTopology`. -/
lemma isOpen_realSorgenfreyTopology_Ico (a b : ℝ) :
    IsOpen[realSorgenfreyTopology] (Set.Ico a b) := by
  rw [isOpen_realSorgenfreyTopology_iff]
  refine ⟨Set.Ico (TopologicalSpace.SorgenfreyLine.ofReal a)
      (TopologicalSpace.SorgenfreyLine.ofReal b),
    TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_Ico,
    TopologicalSpace.SorgenfreyLine.ofReal_le_ofReal,
    TopologicalSpace.SorgenfreyLine.ofReal_lt_ofReal]

/-- Open-set characterization for `realSorgenfreyTopology` via half-open intervals $[x, b)$. -/
lemma isOpen_realSorgenfreyTopology_iff_Ico {U : Set ℝ} :
    IsOpen[realSorgenfreyTopology] U ↔ ∀ x ∈ U, ∃ b : ℝ, x < b ∧ Set.Ico x b ⊆ U := by
  rw [isOpen_realSorgenfreyTopology_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩ x hx
    obtain ⟨b, hxb, hbV⟩ :=
      TopologicalSpace.SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hV _ hx
    refine ⟨b.toReal, ?_, fun y hy ↦ hbV ⟨?_, ?_⟩⟩
    · rw [← TopologicalSpace.SorgenfreyLine.ofReal_toReal b,
        TopologicalSpace.SorgenfreyLine.ofReal_lt_ofReal] at hxb
      exact hxb
    · exact TopologicalSpace.SorgenfreyLine.ofReal_le_ofReal.mpr hy.1
    · rw [← TopologicalSpace.SorgenfreyLine.ofReal_toReal b,
        TopologicalSpace.SorgenfreyLine.ofReal_lt_ofReal]
      exact hy.2
  · intro h
    refine ⟨TopologicalSpace.SorgenfreyLine.toReal ⁻¹' U,
      TopologicalSpace.SorgenfreyLine.isOpen_iff_forall_exists_Ico.mpr fun x hx ↦ ?_, ?_⟩
    · obtain ⟨b, hxb, hbU⟩ := h x.toReal hx
      refine ⟨TopologicalSpace.SorgenfreyLine.ofReal b, ?_, fun y hy ↦ hbU ⟨?_, ?_⟩⟩
      · rw [← TopologicalSpace.SorgenfreyLine.ofReal_toReal x,
          TopologicalSpace.SorgenfreyLine.ofReal_lt_ofReal]
        exact hxb
      · exact TopologicalSpace.SorgenfreyLine.toReal_le_toReal.mpr hy.1
      · have hy' := TopologicalSpace.SorgenfreyLine.toReal_lt_toReal.mpr hy.2
        rwa [TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hy'
    · ext y
      simp only [Set.mem_preimage, TopologicalSpace.SorgenfreyLine.toReal_ofReal]

/-- The two-parameter crisp family on $\mathbb{R}$ over $\mathrm{Bool}$ pairing the Euclidean
topology (`false`) with the Sorgenfrey topology (`true`). -/
@[instance_reducible]
def examRegSorgenfreyTau (e : Bool) : TopologicalSpace ℝ :=
  if !e then (inferInstance : TopologicalSpace ℝ) else realSorgenfreyTopology

/-- Definitional unfolding of `examRegSorgenfreyTau`. -/
lemma examRegSorgenfreyTau_def (e : Bool) :
    examRegSorgenfreyTau e =
      if !e then (inferInstance : TopologicalSpace ℝ) else realSorgenfreyTopology := rfl

/-- Evaluation of `examRegSorgenfreyTau` at parameter `e : Bool`. -/
@[simp]
lemma examRegSorgenfreyTau_apply (e : Bool) :
    examRegSorgenfreyTau e =
      if !e then (inferInstance : TopologicalSpace ℝ) else realSorgenfreyTopology := rfl

/-- Both crisp slice topologies in `examRegSorgenfreyTau` (Euclidean $\mathbb{R}$ and the
Sorgenfrey line) are regular spaces. -/
theorem examRegSorgenfrey_crisp_regular (e : Bool) :
    @RegularSpace ℝ (examRegSorgenfreyTau e) := by
  cases e
  · change @RegularSpace ℝ (inferInstance : TopologicalSpace ℝ)
    infer_instance
  · change @RegularSpace ℝ realSorgenfreyTopology
    rw [realSorgenfreyTopology_def]
    exact regularSpace_induced TopologicalSpace.SorgenfreyLine.ofReal

/-- For any $x \in [a, b]$ with $x \notin [c, d)$, the soft set
$F = \{(\mathrm{false}, [a, b]), (\mathrm{true}, [c, d))\}$ is soft closed in
`formula1 examRegSorgenfreyTau` with $x \notin F$, yet no disjoint soft open sets can separate $x$
and $F$. -/
theorem examRegSorgenfrey_cannot_separate (x a b c d : ℝ)
    (hxab : x ∈ Set.Icc a b) (hxcd : x ∉ Set.Ico c d) :
    (let F : SoftSet ℝ Bool := ⟨fun e ↦ if !e then Set.Icc a b else Set.Ico c d⟩
    @IsSoftClosed ℝ Bool (formula1 examRegSorgenfreyTau) F ∧ x ∉ F ∧
      ¬ ∃ U V, (formula1 examRegSorgenfreyTau).IsSoftOpen U ∧
        (formula1 examRegSorgenfreyTau).IsSoftOpen V ∧ x ∈ U ∧ F ⊆ V ∧ U ∩ V = ∅) := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · rw [isSoftClosed_formula1_iff, Bool.forall_bool]
    have hF0 : F false = Set.Icc a b := rfl
    have hF1 : F true = Set.Ico c d := rfl
    have ht0 : examRegSorgenfreyTau false = (inferInstance : TopologicalSpace ℝ) := rfl
    have ht1 : examRegSorgenfreyTau true = realSorgenfreyTopology := rfl
    refine ⟨?_, ?_⟩
    · rw [hF0, ht0]; exact isClosed_Icc
    · rw [hF1, ht1]; exact isClosed_realSorgenfreyTopology_Ico c d
  · rw [SoftSet.notMem_iff]
    exact ⟨true, by simpa [F] using hxcd⟩
  · rintro ⟨U, V, _, _, hxU, hFV, hUV⟩
    have hxUf : x ∈ U false := SoftSet.mem_iff.mp hxU false
    have hxVf : x ∈ V false := (SoftSet.subset_def F V ▸ hFV) false hxab
    have hmem : x ∈ (U ∩ V) false := ⟨hxUf, hxVf⟩
    rw [hUV, SoftSet.empty_apply] at hmem
    exact hmem

/-- The Formula 1 soft topology `formula1 examRegSorgenfreyTau` fails soft regularity, even though
both the Euclidean topology and the Sorgenfrey line are regular spaces. -/
theorem examRegSorgenfrey_not_softRegular :
    ¬ @SoftRegularSpace ℝ Bool (formula1 examRegSorgenfreyTau) := by
  intro hReg
  have hsep := examRegSorgenfrey_cannot_separate 0 0 1 1 2 ⟨le_rfl, zero_le_one⟩ (by simp)
  dsimp only at hsep
  exact hsep.2.2 (@SoftRegularSpace.softRegular ℝ Bool (formula1 examRegSorgenfreyTau) hReg
    _ 0 hsep.1 hsep.2.1)

end ExamRegSorgenfrey

section ExamSoftNormal

/-- Slicewise equivalence for the 11-element soft set collection defining `examSoftNormalSigma`. -/
lemma mem_examSoftNormalList_iff (F : SoftSet (Fin 3) Bool) :
    F ∈ ({∅,
      ⟨fun e ↦ if !e then ∅ else {2}⟩,
      ⟨fun e ↦ if !e then {2} else ∅⟩,
      ⟨fun e ↦ if !e then {1, 2} else ∅⟩,
      ⟨fun e ↦ if !e then Set.univ else ∅⟩,
      ⟨fun e ↦ if !e then {0, 2} else ∅⟩,
      ⟨fun e ↦ if !e then {2} else {2}⟩,
      ⟨fun e ↦ if !e then {1, 2} else {2}⟩,
      ⟨fun e ↦ if !e then Set.univ else {2}⟩,
      ⟨fun e ↦ if !e then {0, 2} else {2}⟩,
      SoftSet.univ} : Set (SoftSet (Fin 3) Bool)) ↔
      F = SoftSet.univ ∨
        ((F false = ∅ ∨ (2 : Fin 3) ∈ F false) ∧ F true ⊆ ({2} : Set (Fin 3))) := by
  have hf :
      F false ∈ ({∅, {2}, {1, 2}, {0, 2}, Set.univ} : Set (Set (Fin 3))) ↔
        (F false = ∅ ∨ (2 : Fin 3) ∈ F false) := by
    constructor
    · rintro (h | h | h | h | h) <;> rw [h] <;> simp
    · rintro (h | h2)
      · left; exact h
      · by_cases h0 : (0 : Fin 3) ∈ F false <;> by_cases h1 : (1 : Fin 3) ∈ F false
        · right; right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
        · right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
        · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
        · right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  have ht : F true ∈ ({∅, {2}} : Set (Set (Fin 3))) ↔ F true ⊆ ({2} : Set (Fin 3)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h) <;> simp [h]
    · intro hsub
      by_cases h2 : (2 : Fin 3) ∈ F true
      · right; ext x; exact ⟨fun hx ↦ hsub hx, fun hx ↦ hx ▸ h2⟩
      · left; ext x; exact ⟨fun hx ↦ h2 ((Set.mem_singleton_iff.mp (hsub hx)) ▸ hx), False.elim⟩
  constructor
  · intro hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right; exact ⟨Or.inl rfl, Set.empty_subset _⟩
    · right; exact ⟨Or.inl rfl, Set.Subset.rfl⟩
    · right; exact ⟨Or.inr (by simp), Set.empty_subset _⟩
    · right; exact ⟨Or.inr (by simp), Set.empty_subset _⟩
    · right; exact ⟨Or.inr (by simp), Set.empty_subset _⟩
    · right; exact ⟨Or.inr (by simp), Set.empty_subset _⟩
    · right; exact ⟨Or.inr (by simp), Set.Subset.rfl⟩
    · right; exact ⟨Or.inr (by simp), Set.Subset.rfl⟩
    · right; exact ⟨Or.inr (by simp), Set.Subset.rfl⟩
    · right; exact ⟨Or.inr (by simp), Set.Subset.rfl⟩
    · left; rfl
  · rintro (rfl | ⟨hFf, hFt⟩)
    · simp
    · have hFf' := hf.mpr hFf
      have hFt' := ht.mpr hFt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hFf' hFt' ⊢
      rcases hFf' with hFf' | hFf' | hFf' | hFf' | hFf' <;> rcases hFt' with hFt' | hFt' <;>
        simp only [SoftSet.ext_iff, Bool.forall_bool, SoftSet.empty_apply, SoftSet.univ_apply,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hFf', hFt',
          true_and, and_true, true_or, or_true]

/-- The 11-element soft topology on $\mathrm{Fin}\,3$ over $\mathrm{Bool}$ whose nonempty soft
closed sets pairwise intersect. -/
@[instance_reducible]
def examSoftNormalSigma : SoftTopologicalSpace (Fin 3) Bool where
  IsSoftOpen F :=
    F ∈ ({∅,
      ⟨fun e ↦ if !e then ∅ else {2}⟩,
      ⟨fun e ↦ if !e then {2} else ∅⟩,
      ⟨fun e ↦ if !e then {1, 2} else ∅⟩,
      ⟨fun e ↦ if !e then Set.univ else ∅⟩,
      ⟨fun e ↦ if !e then {0, 2} else ∅⟩,
      ⟨fun e ↦ if !e then {2} else {2}⟩,
      ⟨fun e ↦ if !e then {1, 2} else {2}⟩,
      ⟨fun e ↦ if !e then Set.univ else {2}⟩,
      ⟨fun e ↦ if !e then {0, 2} else {2}⟩,
      SoftSet.univ} : Set (SoftSet (Fin 3) Bool))
  isSoftOpen_empty := Or.inl rfl
  isSoftOpen_univ := (mem_examSoftNormalList_iff SoftSet.univ).mpr (Or.inl rfl)
  isSoftOpen_inter F G hF hG := by
    rw [mem_examSoftNormalList_iff] at hF hG ⊢
    rcases hF with rfl | ⟨hFf, hFt⟩
    · rw [SoftSet.univ_inter]
      exact hG
    · rcases hG with rfl | ⟨hGf, hGt⟩
      · rw [SoftSet.inter_univ]
        exact Or.inr ⟨hFf, hFt⟩
      · right
        refine ⟨?_, ?_⟩
        · rcases hFf with hF0 | hF2
          · left; rw [SoftSet.inter_apply, hF0, Set.empty_inter]
          · rcases hGf with hG0 | hG2
            · left; rw [SoftSet.inter_apply, hG0, Set.inter_empty]
            · right; exact ⟨hF2, hG2⟩
        · rw [SoftSet.inter_apply]
          exact Set.inter_subset_left.trans hFt
  isSoftOpen_sUnion S hS := by
    rw [mem_examSoftNormalList_iff]
    classical
    by_cases huniv : SoftSet.univ ∈ S
    · left
      exact SoftSet.subset_antisymm (fun _ _ _ ↦ Set.mem_univ _)
        (SoftSet.subset_sUnion_of_mem huniv)
    · right
      have hS' : ∀ F ∈ S,
          (F false = ∅ ∨ (2 : Fin 3) ∈ F false) ∧ F true ⊆ ({2} : Set (Fin 3)) := by
        intro F hFS
        rcases (mem_examSoftNormalList_iff F).mp (hS F hFS) with rfl | hF
        · exact False.elim (huniv hFS)
        · exact hF
      refine ⟨?_, ?_⟩
      · by_cases hex : ∃ F ∈ S, (2 : Fin 3) ∈ F false
        · right
          rcases hex with ⟨F, hFS, hF2⟩
          exact Set.mem_iUnion₂.mpr ⟨F, hFS, hF2⟩
        · left
          ext x
          simp only [SoftSet.sUnion_apply, Set.mem_iUnion₂, Set.mem_empty_iff_false, iff_false,
            not_exists]
          intro F hFS hxF
          rcases (hS' F hFS).1 with hF0 | hF2
          · rw [hF0] at hxF; exact hxF
          · exact hex ⟨F, hFS, hF2⟩
      · rw [SoftSet.sUnion_apply]
        exact Set.iUnion₂_subset fun F hFS ↦ (hS' F hFS).2

/-- Definitional unfolding of `examSoftNormalSigma`. -/
lemma examSoftNormalSigma_def (F : SoftSet (Fin 3) Bool) :
    examSoftNormalSigma.IsSoftOpen F =
      (F ∈ ({∅,
        ⟨fun e ↦ if !e then ∅ else {2}⟩,
        ⟨fun e ↦ if !e then {2} else ∅⟩,
        ⟨fun e ↦ if !e then {1, 2} else ∅⟩,
        ⟨fun e ↦ if !e then Set.univ else ∅⟩,
        ⟨fun e ↦ if !e then {0, 2} else ∅⟩,
        ⟨fun e ↦ if !e then {2} else {2}⟩,
        ⟨fun e ↦ if !e then {1, 2} else {2}⟩,
        ⟨fun e ↦ if !e then Set.univ else {2}⟩,
        ⟨fun e ↦ if !e then {0, 2} else {2}⟩,
        SoftSet.univ} : Set (SoftSet (Fin 3) Bool))) := rfl

/-- Exact 11-element enumeration of the soft open sets of `examSoftNormalSigma`. -/
lemma isSoftOpen_examSoftNormalSigma_iff (F : SoftSet (Fin 3) Bool) :
    examSoftNormalSigma.IsSoftOpen F ↔
      F ∈ ({∅,
        ⟨fun e ↦ if !e then ∅ else {2}⟩,
        ⟨fun e ↦ if !e then {2} else ∅⟩,
        ⟨fun e ↦ if !e then {1, 2} else ∅⟩,
        ⟨fun e ↦ if !e then Set.univ else ∅⟩,
        ⟨fun e ↦ if !e then {0, 2} else ∅⟩,
        ⟨fun e ↦ if !e then {2} else {2}⟩,
        ⟨fun e ↦ if !e then {1, 2} else {2}⟩,
        ⟨fun e ↦ if !e then Set.univ else {2}⟩,
        ⟨fun e ↦ if !e then {0, 2} else {2}⟩,
        SoftSet.univ} : Set (SoftSet (Fin 3) Bool)) :=
  Iff.rfl

/-- Slicewise characterization of soft openness in `examSoftNormalSigma`. -/
lemma isSoftOpen_examSoftNormalSigma_slice_iff (F : SoftSet (Fin 3) Bool) :
    examSoftNormalSigma.IsSoftOpen F ↔
      F = SoftSet.univ ∨
        ((F false = ∅ ∨ (2 : Fin 3) ∈ F false) ∧ F true ⊆ ({2} : Set (Fin 3))) :=
  (isSoftOpen_examSoftNormalSigma_iff F).trans (mem_examSoftNormalList_iff F)

/-- The soft topology `examSoftNormalSigma` is soft normal because any two nonempty soft closed
sets contain $0$ at parameter `true`. -/
theorem examSoftNormal_softNormalSpace :
    @SoftNormalSpace (Fin 3) Bool examSoftNormalSigma := by
  let _ := examSoftNormalSigma
  refine softNormalSpace_iff.mpr fun F D hF hD hFD ↦ ?_
  have hmem0 : ∀ {A : SoftSet (Fin 3) Bool},
      @IsSoftClosed (Fin 3) Bool examSoftNormalSigma A → A ≠ ∅ → (0 : Fin 3) ∈ A true := by
    intro A hA hAne
    rw [isSoftClosed_def, isSoftOpen_examSoftNormalSigma_slice_iff] at hA
    rcases hA with hAu | ⟨_, hAt⟩
    · exact False.elim (hAne (by rw [← SoftSet.compl_compl A, hAu, SoftSet.compl_univ]))
    · by_contra h0
      have h0c : (0 : Fin 3) ∈ Aᶜ true := h0
      have h02 : (0 : Fin 3) = 2 := Set.mem_singleton_iff.mp (hAt h0c)
      exact absurd h02 (by decide)
  by_cases hFe : F = ∅
  · subst hFe
    exact ⟨∅, SoftSet.univ, examSoftNormalSigma.isSoftOpen_empty,
      examSoftNormalSigma.isSoftOpen_univ, SoftSet.subset_refl ∅,
      fun _ _ _ ↦ Set.mem_univ _, SoftSet.empty_inter _⟩
  · by_cases hDe : D = ∅
    · subst hDe
      exact ⟨SoftSet.univ, ∅, examSoftNormalSigma.isSoftOpen_univ,
        examSoftNormalSigma.isSoftOpen_empty, fun _ _ _ ↦ Set.mem_univ _,
        SoftSet.subset_refl ∅, SoftSet.inter_empty _⟩
    · have h0F : (0 : Fin 3) ∈ F true := hmem0 hF hFe
      have h0D : (0 : Fin 3) ∈ D true := hmem0 hD hDe
      have h0FD : (0 : Fin 3) ∈ (F ∩ D) true := ⟨h0F, h0D⟩
      rw [hFD, SoftSet.empty_apply] at h0FD
      exact False.elim h0FD

/-- The crisp topology `examSoftNormalSigma.crispTopology false` is not normal: $\{0\}$ and
$\{1\}$ are disjoint closed sets that cannot be separated. -/
theorem examSoftNormal_not_crispNormal_false :
    ¬ @NormalSpace (Fin 3) (examSoftNormalSigma.crispTopology false) := by
  have hopen_iff : ∀ U : Set (Fin 3),
      IsOpen[examSoftNormalSigma.crispTopology false] U ↔ U = ∅ ∨ (2 : Fin 3) ∈ U := by
    intro U
    rw [isOpen_crispTopology_iff]
    constructor
    · rintro ⟨F, hF, rfl⟩
      rcases (isSoftOpen_examSoftNormalSigma_slice_iff F).mp hF with rfl | ⟨hFf, _⟩
      · right; exact Set.mem_univ 2
      · exact hFf
    · intro hU
      refine ⟨⟨fun e ↦ if !e then U else ∅⟩, ?_, rfl⟩
      rw [isSoftOpen_examSoftNormalSigma_slice_iff]
      exact Or.inr ⟨hU, Set.empty_subset _⟩
  have hA : IsClosed[examSoftNormalSigma.crispTopology false] ({0} : Set (Fin 3)) := by
    rw [← @isOpen_compl_iff _ ({0} : Set (Fin 3)) (examSoftNormalSigma.crispTopology false),
      hopen_iff]
    right; exact Set.mem_compl_singleton_iff.mpr (by decide)
  have hB : IsClosed[examSoftNormalSigma.crispTopology false] ({1} : Set (Fin 3)) := by
    rw [← @isOpen_compl_iff _ ({1} : Set (Fin 3)) (examSoftNormalSigma.crispTopology false),
      hopen_iff]
    right; exact Set.mem_compl_singleton_iff.mpr (by decide)
  refine not_normalSpace_of_focal_point (examSoftNormalSigma.crispTopology false) hA hB
    (Set.disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 1)) ⟨0, rfl⟩ ⟨1, rfl⟩ 2 ?_
  intro U hU hUne
  rcases (hopen_iff U).mp hU with rfl | h2
  · exact False.elim (Set.not_nonempty_empty hUne)
  · exact h2

/-- Witness to the Section 5 remark: a soft normal space `(X, τ, E)` need not have every
parameterized crisp topology `τ.crispTopology e` normal. -/
theorem exists_softNormalSpace_not_normalSpace_crispTopology :
    ∃ (X E : Type) (τ : SoftTopologicalSpace X E),
      @SoftNormalSpace X E τ ∧ ∃ e : E, ¬ @NormalSpace X (τ.crispTopology e) :=
  ⟨Fin 3, Bool, examSoftNormalSigma, examSoftNormal_softNormalSpace,
    false, examSoftNormal_not_crispNormal_false⟩

end ExamSoftNormal

section Milan2

/-- The parameter-indexed crisp topologies on $\mathrm{Fin}\,3$ over $\mathrm{Bool}$: `false` is
the indiscrete topology $\top$ and `true` is the included-point topology at $0$ with open sets
$\{\emptyset, \{0\}, \{0, 1\}, \{0, 2\}, \mathrm{univ}\}$. -/
@[instance_reducible]
def milan2Tau (e : Bool) : TopologicalSpace (Fin 3) :=
  if !e then ⊤
  else
    { IsOpen := fun U ↦ U = ∅ ∨ (0 : Fin 3) ∈ U
      isOpen_univ := Or.inr (Set.mem_univ 0)
      isOpen_inter := fun U V hU hV ↦ by
        rcases hU with rfl | h0U
        · left; exact Set.empty_inter V
        · rcases hV with rfl | h0V
          · left; exact Set.inter_empty U
          · right; exact ⟨h0U, h0V⟩
      isOpen_sUnion := fun S hS ↦ by
        classical
        by_cases h : ∃ U ∈ S, (0 : Fin 3) ∈ U
        · right; exact Set.mem_sUnion.mpr h
        · left
          ext x
          simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists]
          intro U ⟨hUS, hxU⟩
          rcases hS U hUS with rfl | h0U
          · exact hxU
          · exact h ⟨U, hUS, h0U⟩ }

/-- Definitional unfolding of `milan2Tau`. -/
lemma milan2Tau_def (e : Bool) :
    IsOpen[milan2Tau e] = fun U : Set (Fin 3) ↦
      if !e then IsOpen[⊤] U else (U = ∅ ∨ (0 : Fin 3) ∈ U) := by
  cases e <;> rfl

/-- Open-set characterization for `milan2Tau false`: $\{\emptyset, \mathrm{univ}\}$. -/
@[simp, grind =]
lemma isOpen_milan2Tau_false_iff {U : Set (Fin 3)} :
    IsOpen[milan2Tau false] U ↔ U ∈ ({∅, Set.univ} : Set (Set (Fin 3))) := by
  have hdef : IsOpen[milan2Tau false] U ↔ IsOpen[⊤] U := Iff.rfl
  rw [hdef, TopologicalSpace.isOpen_top_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Open-set characterization for `milan2Tau true`:
$\{\emptyset, \{0\}, \{0, 1\}, \{0, 2\}, \mathrm{univ}\}$. -/
@[simp, grind =]
lemma isOpen_milan2Tau_true_iff {U : Set (Fin 3)} :
    IsOpen[milan2Tau true] U ↔
      U ∈ ({∅, {0}, {0, 1}, {0, 2}, Set.univ} : Set (Set (Fin 3))) := by
  have hdef : IsOpen[milan2Tau true] U ↔ U = ∅ ∨ (0 : Fin 3) ∈ U := Iff.rfl
  rw [hdef]
  constructor
  · rintro (rfl | h0)
    · left; rfl
    · by_cases h1 : (1 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U
      · right; right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
      · right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
      · right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

/-- The indiscrete slice `milan2Tau false` is normal. -/
theorem milan2_normal_false : @NormalSpace (Fin 3) (milan2Tau false) := by
  let _ := milan2Tau false
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  have hcl : ∀ u : Set (Fin 3), IsClosed[milan2Tau false] u → u = ∅ ∨ u = Set.univ := by
    intro u hu
    rw [← @isOpen_compl_iff _ u (milan2Tau false), isOpen_milan2Tau_false_iff] at hu
    rcases hu with huc | huc
    · right; rw [← compl_compl u, huc, Set.compl_empty]
    · left; rw [← compl_compl u, huc, Set.compl_univ]
  rcases hcl s hs with rfl | rfl
  · exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Set.empty_subset _, Set.subset_univ _,
      disjoint_bot_left⟩
  · rcases hcl t ht with rfl | rfl
    · exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, Set.subset_univ _, Set.empty_subset _,
        disjoint_bot_right⟩
    · exact False.elim (Set.disjoint_left.mp hst (Set.mem_univ (0 : Fin 3)) (Set.mem_univ 0))

/-- The included-point slice `milan2Tau true` is not normal: $\{1\}$ and $\{2\}$ are disjoint
closed sets that cannot be separated. -/
theorem milan2_not_normal_true : ¬ @NormalSpace (Fin 3) (milan2Tau true) := by
  have h1 : IsClosed[milan2Tau true] ({1} : Set (Fin 3)) := by
    rw [← @isOpen_compl_iff _ ({1} : Set (Fin 3)) (milan2Tau true), isOpen_milan2Tau_true_iff]
    right; right; right; left
    ext x; fin_cases x <;> simp
  have h2 : IsClosed[milan2Tau true] ({2} : Set (Fin 3)) := by
    rw [← @isOpen_compl_iff _ ({2} : Set (Fin 3)) (milan2Tau true), isOpen_milan2Tau_true_iff]
    right; right; left
    ext x; fin_cases x <;> simp
  refine not_normalSpace_of_focal_point (milan2Tau true) h1 h2
    (Set.disjoint_singleton.mpr (by decide : (1 : Fin 3) ≠ 2)) ⟨1, rfl⟩ ⟨2, rfl⟩ 0 ?_
  intro U hU hUne
  rcases isOpen_milan2Tau_true_iff.mp hU with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (Set.not_nonempty_empty hUne)
  · simp
  · simp
  · simp
  · simp

/-- Exact 10-element enumeration of the soft open sets of `formula1 milan2Tau`. -/
theorem milan2_formula1_mem_iff (F : SoftSet (Fin 3) Bool) :
    (formula1 milan2Tau).IsSoftOpen F ↔
      F ∈ ({∅,
        ⟨fun e ↦ if !e then ∅ else {0}⟩,
        ⟨fun e ↦ if !e then ∅ else {0, 1}⟩,
        ⟨fun e ↦ if !e then ∅ else {0, 2}⟩,
        ⟨fun e ↦ if !e then ∅ else Set.univ⟩,
        ⟨fun e ↦ if !e then Set.univ else ∅⟩,
        ⟨fun e ↦ if !e then Set.univ else {0}⟩,
        ⟨fun e ↦ if !e then Set.univ else {0, 1}⟩,
        ⟨fun e ↦ if !e then Set.univ else {0, 2}⟩,
        SoftSet.univ} : Set (SoftSet (Fin 3) Bool)) := by
  rw [isSoftOpen_formula1_iff, Bool.forall_bool, isOpen_milan2Tau_false_iff,
    isOpen_milan2Tau_true_iff]
  constructor
  · rintro ⟨hf, ht⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ht ⊢
    rcases hf with hf | hf <;> rcases ht with ht | ht | ht | ht | ht <;>
      simp only [SoftSet.ext_iff, Bool.forall_bool, SoftSet.empty_apply, SoftSet.univ_apply,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hf, ht,
        true_and, and_true, true_or, or_true]
  · intro hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The Formula 1 soft topology `formula1 milan2Tau` fails soft normality, witnessed by the disjoint
soft closed sets $\{(\mathrm{false}, \emptyset), (\mathrm{true}, \{2\})\}$ and
$\{(\mathrm{false}, \mathrm{univ}), (\mathrm{true}, \{1\})\}$. -/
theorem milan2_not_softNormal : ¬ @SoftNormalSpace (Fin 3) Bool (formula1 milan2Tau) := by
  intro hNorm
  let A : SoftSet (Fin 3) Bool := SoftSet.singleAt true {2}
  let B : SoftSet (Fin 3) Bool := SoftSet.coSingleAt true {1}
  have hAc : @IsSoftClosed (Fin 3) Bool (formula1 milan2Tau) A := by
    rw [isSoftClosed_formula1_iff, Bool.forall_bool]
    refine ⟨?_, ?_⟩
    · rw [SoftSet.singleAt_ne (by decide), ← @isOpen_compl_iff _ ∅ (milan2Tau false),
        Set.compl_empty, isOpen_milan2Tau_false_iff]
      simp
    · rw [SoftSet.singleAt_self, ← @isOpen_compl_iff _ ({2} : Set (Fin 3)) (milan2Tau true),
        isOpen_milan2Tau_true_iff]
      right; right; left
      ext x; fin_cases x <;> simp
  have hBc : @IsSoftClosed (Fin 3) Bool (formula1 milan2Tau) B := by
    rw [isSoftClosed_formula1_iff, Bool.forall_bool]
    refine ⟨?_, ?_⟩
    · rw [SoftSet.coSingleAt_ne (by decide), ← @isOpen_compl_iff _ Set.univ (milan2Tau false),
        Set.compl_univ, isOpen_milan2Tau_false_iff]
      simp
    · rw [SoftSet.coSingleAt_self, ← @isOpen_compl_iff _ ({1} : Set (Fin 3)) (milan2Tau true),
        isOpen_milan2Tau_true_iff]
      right; right; right; left
      ext x; fin_cases x <;> simp
  have hAB : A ∩ B = ∅ := by
    apply SoftSet.singleAt_inter_coSingleAt_eq_empty
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro rfl
    decide
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    @SoftNormalSpace.softNormal (Fin 3) Bool (formula1 milan2Tau) hNorm A B hAc hBc hAB
  have hmem0 : ∀ {W : SoftSet (Fin 3) Bool}, (formula1 milan2Tau).IsSoftOpen W →
      (W true).Nonempty → (0 : Fin 3) ∈ W true := by
    intro W hW hWne
    rcases isOpen_milan2Tau_true_iff.mp (isSoftOpen_formula1_iff.mp hW true) with
      h | h | h | h | h
    · rw [h] at hWne; exact False.elim (Set.not_nonempty_empty hWne)
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
  have h0U : (0 : Fin 3) ∈ U true := hmem0 hU ⟨2, (SoftSet.subset_def A U ▸ hAU) true (by simp [A])⟩
  have h0V : (0 : Fin 3) ∈ V true := hmem0 hV ⟨1, (SoftSet.subset_def B V ▸ hBV) true (by simp [B])⟩
  have h0UV : (0 : Fin 3) ∈ (U ∩ V) true := ⟨h0U, h0V⟩
  rw [hUV, SoftSet.empty_apply] at h0UV
  exact h0UV

end Milan2

end Papers.arxiv_2302_05691

end
