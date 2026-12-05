module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06511.AdmissibleMeshes
public import Papers.arxiv_2311_06511.LagrangeVandermonde

/-!
# Greedy Continuum, Discrete, and Pseudo-Leja Interpolation Sequences

This module formalizes greedy Leja-type interpolation point sequences and their continuum,
discrete, and pseudo-Leja specializations from `main.tex`
(`arXiv:2311.06511v1`, Section 2, `main.tex:318-322`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* General greedy Leja nodal products `lejaProduct` and predicates `IsGreedyLejaOn`, together with
  inductive existence on compact separating candidate sets `exists_isGreedyLejaOn`, prefix
  heredity `isGreedyLejaOn_take`, and automatic distinctness `injective_of_isGreedyLejaOn`.
* Continuum Leja sequences `IsContinuumLejaSequence` on compact polynomially determining planar
  sets `K ⊆ ℂ`, discrete Leja sequences `IsDiscreteLejaSequence` on finite candidate meshes
  `Z : Finset ℂ`, and pseudo-Leja sequences `IsPseudoLejaSequence` across graded mesh levels
  `Z_j^m`, including existence, injectivity, prefix heredity, and `maxIm` initialization on
  admissible polynomial meshes.
* Concrete positive and negative witnesses: exact characterization of the `n = 1` continuum Leja
  sequence on `Metric.closedBall (0 : ℂ) 1` starting at `1` (uniquely selecting `-1`), existence
  of `maxIm`-initialized pseudo-Leja nodal projections on the unit circle mesh for both
  `Metric.sphere (0 : ℂ) 1` and `Metric.closedBall (0 : ℂ) 1`, and the cardinality obstruction
  showing that discrete Leja sequences on fewer than `n + 1` points (such as `{0}` at degree `1`)
  cannot be injective.

## Main declarations

* `Papers.arxiv_2311_06511.lejaProduct`,
  `Papers.arxiv_2311_06511.lejaProduct_def`,
  `Papers.arxiv_2311_06511.lejaProduct_zero`,
  `Papers.arxiv_2311_06511.lejaProduct_nonneg`,
  `Papers.arxiv_2311_06511.lejaProduct_apply_self`,
  `Papers.arxiv_2311_06511.IsGreedyLejaOn`,
  `Papers.arxiv_2311_06511.isGreedyLejaOn_def`,
  `Papers.arxiv_2311_06511.isGreedyLejaOn_iff`,
  `Papers.arxiv_2311_06511.exists_isGreedyLejaOn`,
  `Papers.arxiv_2311_06511.isGreedyLejaOn_take`,
  `Papers.arxiv_2311_06511.injective_of_isGreedyLejaOn`
* `Papers.arxiv_2311_06511.IsContinuumLejaSequence`,
  `Papers.arxiv_2311_06511.isContinuumLejaSequence_def`,
  `Papers.arxiv_2311_06511.isContinuumLejaSequence_iff`,
  `Papers.arxiv_2311_06511.isContinuumLejaSequence_take`,
  `Papers.arxiv_2311_06511.IsDiscreteLejaSequence`,
  `Papers.arxiv_2311_06511.isDiscreteLejaSequence_def`,
  `Papers.arxiv_2311_06511.isDiscreteLejaSequence_iff`,
  `Papers.arxiv_2311_06511.isDiscreteLejaSequence_take`,
  `Papers.arxiv_2311_06511.IsPseudoLejaSequence`,
  `Papers.arxiv_2311_06511.isPseudoLejaSequence_def`,
  `Papers.arxiv_2311_06511.isPseudoLejaSequence_iff`,
  `Papers.arxiv_2311_06511.isPseudoLejaSequence_take`,
  `Papers.arxiv_2311_06511.exists_injective_continuumLejaSequence`,
  `Papers.arxiv_2311_06511.exists_injective_discreteLejaSequence`,
  `Papers.arxiv_2311_06511.exists_injective_pseudoLejaSequence_maxIm`
* `Papers.arxiv_2311_06511.continuumLeja_closedBall_linear_witness`,
  `Papers.arxiv_2311_06511.pseudoLeja_unitCircle_closedBall_witness`,
  `Papers.arxiv_2311_06511.not_injective_of_isDiscreteLejaSequence_of_card_lt`,
  `Papers.arxiv_2311_06511.discreteLeja_singleton_zero_not_injective`

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`), Section 2 (`main.tex:318-322`):
* Continuum Leja iteration (`\xi_j = \arg\max_{z \in K} \prod_{k=1}^{j-1} |z - \xi_k|`) and
  prefix sequence property (`main.tex:318`): `lejaProduct`, `IsGreedyLejaOn`,
  `exists_isGreedyLejaOn`, `isGreedyLejaOn_take`, `injective_of_isGreedyLejaOn`,
  `IsContinuumLejaSequence`, `isContinuumLejaSequence_take`,
  `exists_injective_continuumLejaSequence`.
* Discrete Leja iteration on a fixed mesh `Z_n^m` (`main.tex:320-321`): `IsDiscreteLejaSequence`,
  `isDiscreteLejaSequence_take`, `exists_injective_discreteLejaSequence`.
* Pseudo-Leja iteration across graded meshes `Z_{j-1}^m` with `maxIm` start in `Z_1^m`
  (`main.tex:321`): `IsPseudoLejaSequence`, `isPseudoLejaSequence_take`,
  `exists_injective_pseudoLejaSequence_maxIm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology Polynomial.Chebyshev
open scoped Polynomial

/-! ### 1. Greedy Leja Products and General Existence, Heredity, and Distinctness -/

section GreedyLeja

/-- The nodal distance product `∏ i : Fin k, ‖z - ξ i‖` defining greedy Leja sequences. -/
noncomputable def lejaProduct {k : ℕ} (ξ : Fin k → ℂ) (z : ℂ) : ℝ :=
  ∏ i : Fin k, ‖z - ξ i‖

/-- Definitional formula for `lejaProduct`. -/
theorem lejaProduct_def {k : ℕ} (ξ : Fin k → ℂ) (z : ℂ) :
    lejaProduct ξ z = ∏ i : Fin k, ‖z - ξ i‖ := by
  rfl

@[simp, grind =]
theorem lejaProduct_zero (ξ : Fin 0 → ℂ) (z : ℂ) : lejaProduct ξ z = 1 := by
  simp [lejaProduct_def]

/-- `lejaProduct` is always nonnegative. -/
theorem lejaProduct_nonneg {k : ℕ} (ξ : Fin k → ℂ) (z : ℂ) : 0 ≤ lejaProduct ξ z :=
  Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

@[simp]
theorem lejaProduct_apply_self {k : ℕ} (ξ : Fin k → ℂ) (i : Fin k) :
    lejaProduct ξ (ξ i) = 0 := by
  rw [lejaProduct_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Predicate asserting that `ξ : Fin (n + 1) → ℂ` is a greedy Leja-type sequence on candidate
sets `S : Fin (n + 1) → Set ℂ`: each `ξ j ∈ S j`, and for `j : Fin n`, `ξ j.succ` maximizes
`lejaProduct` of the prefix `ξ 0, ..., ξ j` over `S j.succ`. -/
def IsGreedyLejaOn {n : ℕ} (S : Fin (n + 1) → Set ℂ) (ξ : Fin (n + 1) → ℂ) : Prop :=
  (∀ j : Fin (n + 1), ξ j ∈ S j) ∧
    ∀ (j : Fin n) (z : ℂ), z ∈ S j.succ →
      lejaProduct (fun i : Fin (j : ℕ).succ ↦
        ξ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)) z ≤
      lejaProduct (fun i : Fin (j : ℕ).succ ↦
        ξ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)) (ξ j.succ)

/-- Definitional characterization of `IsGreedyLejaOn`. -/
theorem isGreedyLejaOn_def {n : ℕ} (S : Fin (n + 1) → Set ℂ) (ξ : Fin (n + 1) → ℂ) :
    IsGreedyLejaOn S ξ ↔ (∀ j : Fin (n + 1), ξ j ∈ S j) ∧
      ∀ (j : Fin n) (z : ℂ), z ∈ S j.succ →
        lejaProduct (fun i : Fin (j : ℕ).succ ↦
          ξ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)) z ≤
        lejaProduct (fun i : Fin (j : ℕ).succ ↦
          ξ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)) (ξ j.succ) :=
  Iff.rfl

@[simp, grind =]
theorem isGreedyLejaOn_iff {n : ℕ} {S : Fin (n + 1) → Set ℂ} {ξ : Fin (n + 1) → ℂ} :
    IsGreedyLejaOn S ξ ↔ (∀ j : Fin (n + 1), ξ j ∈ S j) ∧
      ∀ (j : Fin n) (z : ℂ), z ∈ S j.succ →
        lejaProduct (fun i : Fin (j : ℕ).succ ↦
          ξ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)) z ≤
        lejaProduct (fun i : Fin (j : ℕ).succ ↦
          ξ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)) (ξ j.succ) :=
  Iff.rfl

/-- **Existence and pairwise distinctness of greedy Leja sequences**: for compact candidate sets
`S : Fin (n + 1) → Set ℂ` with `ξ₀ ∈ S 0` such that every `S j.succ` separates any `(j + 1)`-point
prefix, there exists an injective `ξ : Fin (n + 1) → ℂ` with `ξ 0 = ξ₀` and
`IsGreedyLejaOn S ξ`. -/
theorem exists_isGreedyLejaOn {n : ℕ} {S : Fin (n + 1) → Set ℂ}
    (hS_comp : ∀ j : Fin n, IsCompact (S j.succ))
    (hS_sep : ∀ (j : Fin n) (η : Fin (j : ℕ).succ → ℂ), ∃ z ∈ S j.succ, z ∉ Set.range η)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ S 0) :
    ∃ ξ : Fin (n + 1) → ℂ, ξ 0 = ξ₀ ∧ IsGreedyLejaOn S ξ ∧ Function.Injective ξ := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ξ₀, rfl,
      isGreedyLejaOn_iff.mpr ⟨fun j ↦ by fin_cases j; exact hξ₀, fun j ↦ Fin.elim0 j⟩, ?_⟩
    intro i j _
    fin_cases i
    fin_cases j
    rfl
  | succ m ih =>
    have hsucc_eq : ∀ j : Fin m, (j.succ).castSucc = j.castSucc.succ := Fin.succ_castSucc
    obtain ⟨ξ', hξ'0, hξ'_leja, hξ'_inj⟩ := ih (S := fun k ↦ S k.castSucc)
      (fun j ↦ by rw [hsucc_eq j]; exact hS_comp j.castSucc)
      (fun j η ↦ by rw [hsucc_eq j]; exact hS_sep j.castSucc η) hξ₀
    rcases isGreedyLejaOn_iff.mp hξ'_leja with ⟨hξ'_mem, hξ'_max⟩
    let jLast : Fin (m + 1) := Fin.last m
    obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := hS_sep jLast ξ'
    have hcont : ContinuousOn (lejaProduct ξ') (S jLast.succ) := by
      have heq : lejaProduct ξ' = fun z ↦ ∏ i : Fin (m + 1), ‖z - ξ' i‖ :=
        funext (lejaProduct_def ξ')
      rw [heq]
      fun_prop
    obtain ⟨zMax, hzMax_mem, hzMax_max⟩ := (hS_comp jLast).exists_isMaxOn ⟨z₀, hz₀_mem⟩ hcont
    have hz₀_pos : 0 < lejaProduct ξ' z₀ := by
      rw [lejaProduct_def]
      exact Finset.prod_pos fun i _ ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz₀_not ⟨i, h.symm⟩)
    have hzMax_pos : 0 < lejaProduct ξ' zMax := hz₀_pos.trans_le (hzMax_max hz₀_mem)
    let ξ : Fin (m + 2) → ℂ := Fin.snoc ξ' zMax
    have hsnoc_cast : ∀ i : Fin (m + 1), ξ i.castSucc = ξ' i := fun i ↦ by simp [ξ]
    have hsnoc_last : ξ (Fin.last (m + 1)) = zMax := by simp [ξ]
    refine ⟨ξ, (hsnoc_cast 0).trans hξ'0, isGreedyLejaOn_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro k
      cases k using Fin.lastCases
      · rw [hsnoc_last]
        exact hzMax_mem
      · rw [hsnoc_cast]
        exact hξ'_mem _
    · intro j z hz
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.val_last]
        have hpref : ∀ (hle : m + 1 ≤ m + 2),
            (fun i : Fin (m + 1) ↦ ξ (Fin.castLE hle i)) = ξ' :=
          fun _ ↦ funext hsnoc_cast
        have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hpref, hlast_succ, hsnoc_last]
        exact hzMax_max hz
      | cast j' =>
        simp only [Fin.val_castSucc]
        have hpref : ∀ (hle : (j' : ℕ).succ ≤ m + 2),
            (fun i : Fin (j' : ℕ).succ ↦ ξ (Fin.castLE hle i)) =
            (fun i : Fin (j' : ℕ).succ ↦ ξ' (Fin.castLE (Nat.succ_le_succ j'.isLt.le) i)) :=
          fun _ ↦ funext fun i ↦ hsnoc_cast (Fin.castLE (Nat.succ_le_succ j'.isLt.le) i)
        rw [hpref, ← hsucc_eq j', hsnoc_cast]
        rw [← hsucc_eq j'] at hz
        exact hξ'_max j' z hz
    · intro a b hab
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rfl
      · rw [hsnoc_last, hsnoc_cast] at hab
        exact False.elim (lt_irrefl (0 : ℝ) (by rwa [hab, lejaProduct_apply_self] at hzMax_pos))
      · rw [hsnoc_cast, hsnoc_last] at hab
        exact False.elim (lt_irrefl (0 : ℝ) (by rwa [← hab, lejaProduct_apply_self] at hzMax_pos))
      · rw [hsnoc_cast, hsnoc_cast] at hab
        exact congrArg Fin.castSucc (hξ'_inj hab)

/-- Prefix heredity: the first `ℓ + 1` points (`ℓ ≤ n`) of a greedy Leja sequence on `S` form a
greedy Leja sequence for degree `ℓ` on the restricted candidate sets. -/
theorem isGreedyLejaOn_take {ℓ n : ℕ} (hℓ : ℓ ≤ n) {S : Fin (n + 1) → Set ℂ}
    {ξ : Fin (n + 1) → ℂ} (h : IsGreedyLejaOn S ξ) :
    IsGreedyLejaOn (fun i : Fin (ℓ + 1) ↦ S (Fin.castLE (Nat.succ_le_succ hℓ) i))
      (fun i : Fin (ℓ + 1) ↦ ξ (Fin.castLE (Nat.succ_le_succ hℓ) i)) := by
  rcases isGreedyLejaOn_iff.mp h with ⟨hmem, hmax⟩
  exact isGreedyLejaOn_iff.mpr ⟨fun _ ↦ hmem _, fun j z hz ↦ hmax (Fin.castLE hℓ j) z hz⟩

/-- Automatic pairwise distinctness of greedy Leja sequences whenever `S j.succ` contains a point
outside the preceding `(j + 1)`-point prefix. -/
theorem injective_of_isGreedyLejaOn {n : ℕ} {S : Fin (n + 1) → Set ℂ} {ξ : Fin (n + 1) → ℂ}
    (h : IsGreedyLejaOn S ξ) (hsep : ∀ j : Fin n, ∃ w ∈ S j.succ,
      w ∉ Set.range (fun i : Fin (j : ℕ).succ ↦ ξ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i))) :
    Function.Injective ξ := by
  have hlt_ne : ∀ ⦃a b : Fin (n + 1)⦄, a < b → ξ a ≠ ξ b := fun a b hab heq ↦ by
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hab)
    obtain ⟨w, hwS, hw_not⟩ := hsep j
    let pref : Fin (j : ℕ).succ → ℂ := fun i ↦ ξ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)
    have hw_pos : 0 < lejaProduct pref w :=
      lejaProduct_def pref w ▸
        Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 ↦ hw_not ⟨i, h0.symm⟩)
    have hmax_pos := hw_pos.trans_le ((isGreedyLejaOn_iff.mp h).2 j w hwS)
    let i₀ : Fin (j : ℕ).succ := ⟨a.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ (Fin.lt_def.mp hab))⟩
    have ha_eq : pref i₀ = ξ j.succ := by simpa [pref, i₀] using heq
    exact lt_irrefl (0 : ℝ) (by rwa [← ha_eq, lejaProduct_apply_self] at hmax_pos)
  exact fun a b hab ↦ (lt_trichotomy a b).elim (fun h ↦ (hlt_ne h hab).elim)
    (fun h ↦ h.elim id fun h' ↦ (hlt_ne h' hab.symm).elim)

end GreedyLeja

/-! ### 2. Continuum Leja, Discrete Leja, and Pseudo-Leja Sequences (`main.tex:318-322`) -/

section PaperLejaVariants

/-- Continuum Leja sequence on `K ⊆ ℂ`: greedy maximizer of `∏_{k ≤ j} ‖z - ξ k‖` on `K`. -/
def IsContinuumLejaSequence (K : Set ℂ) {n : ℕ} (ξ : Fin (n + 1) → ℂ) : Prop :=
  IsGreedyLejaOn (fun _ ↦ K) ξ

/-- Definitional characterization of `IsContinuumLejaSequence`. -/
theorem isContinuumLejaSequence_def (K : Set ℂ) {n : ℕ} (ξ : Fin (n + 1) → ℂ) :
    IsContinuumLejaSequence K ξ ↔ IsGreedyLejaOn (fun _ ↦ K) ξ :=
  Iff.rfl

@[simp, grind =]
theorem isContinuumLejaSequence_iff {K : Set ℂ} {n : ℕ} {ξ : Fin (n + 1) → ℂ} :
    IsContinuumLejaSequence K ξ ↔ IsGreedyLejaOn (fun _ ↦ K) ξ :=
  Iff.rfl

/-- Prefix heredity for continuum Leja sequences on `K`: the first `ℓ + 1` points (`ℓ ≤ n`) form
a degree-`ℓ` continuum Leja sequence on `K`. -/
theorem isContinuumLejaSequence_take {ℓ n : ℕ} (hℓ : ℓ ≤ n) {K : Set ℂ} {ξ : Fin (n + 1) → ℂ}
    (h : IsContinuumLejaSequence K ξ) :
    IsContinuumLejaSequence K (fun i : Fin (ℓ + 1) ↦ ξ (Fin.castLE (Nat.succ_le_succ hℓ) i)) :=
  isGreedyLejaOn_take hℓ (isContinuumLejaSequence_iff.mp h)

/-- Discrete Leja sequence on `Z : Finset ℂ`: greedy maximizer of `∏_{k ≤ j} ‖z - ξ k‖` on `Z`. -/
def IsDiscreteLejaSequence (Z : Finset ℂ) {n : ℕ} (ξ : Fin (n + 1) → ℂ) : Prop :=
  IsGreedyLejaOn (fun _ ↦ (Z : Set ℂ)) ξ

/-- Definitional characterization of `IsDiscreteLejaSequence`. -/
theorem isDiscreteLejaSequence_def (Z : Finset ℂ) {n : ℕ} (ξ : Fin (n + 1) → ℂ) :
    IsDiscreteLejaSequence Z ξ ↔ IsGreedyLejaOn (fun _ ↦ (Z : Set ℂ)) ξ :=
  Iff.rfl

@[simp, grind =]
theorem isDiscreteLejaSequence_iff {Z : Finset ℂ} {n : ℕ} {ξ : Fin (n + 1) → ℂ} :
    IsDiscreteLejaSequence Z ξ ↔ IsGreedyLejaOn (fun _ ↦ (Z : Set ℂ)) ξ :=
  Iff.rfl

/-- Prefix heredity for discrete Leja sequences on a fixed finite mesh `Z`. -/
theorem isDiscreteLejaSequence_take {ℓ n : ℕ} (hℓ : ℓ ≤ n) {Z : Finset ℂ} {ξ : Fin (n + 1) → ℂ}
    (h : IsDiscreteLejaSequence Z ξ) :
    IsDiscreteLejaSequence Z (fun i : Fin (ℓ + 1) ↦ ξ (Fin.castLE (Nat.succ_le_succ hℓ) i)) :=
  isGreedyLejaOn_take hℓ (isDiscreteLejaSequence_iff.mp h)

/-- Pseudo-Leja sequence on `Z : ℕ → Finset ℂ`: `ξ 0 ∈ Z 1` and `ξ j.succ` greedily maximizes
`∏_{k ≤ j} ‖z - ξ k‖` over `Z ((j : ℕ) + 1)`. -/
def IsPseudoLejaSequence (Z : ℕ → Finset ℂ) {n : ℕ} (ξ : Fin (n + 1) → ℂ) : Prop :=
  IsGreedyLejaOn (Fin.cases (Z 1 : Set ℂ) (fun j : Fin n ↦ (Z ((j : ℕ) + 1) : Set ℂ))) ξ

/-- Definitional characterization of `IsPseudoLejaSequence`. -/
theorem isPseudoLejaSequence_def (Z : ℕ → Finset ℂ) {n : ℕ} (ξ : Fin (n + 1) → ℂ) :
    IsPseudoLejaSequence Z ξ ↔
      IsGreedyLejaOn (Fin.cases (Z 1 : Set ℂ) (fun j : Fin n ↦ (Z ((j : ℕ) + 1) : Set ℂ))) ξ :=
  Iff.rfl

@[simp, grind =]
theorem isPseudoLejaSequence_iff {Z : ℕ → Finset ℂ} {n : ℕ} {ξ : Fin (n + 1) → ℂ} :
    IsPseudoLejaSequence Z ξ ↔
      IsGreedyLejaOn (Fin.cases (Z 1 : Set ℂ) (fun j : Fin n ↦ (Z ((j : ℕ) + 1) : Set ℂ))) ξ :=
  Iff.rfl

/-- Prefix heredity for pseudo-Leja sequences on `Z : ℕ → Finset ℂ`: the first `ℓ + 1` points
(`ℓ ≤ n`) form a degree-`ℓ` pseudo-Leja sequence on `Z`. -/
theorem isPseudoLejaSequence_take {ℓ n : ℕ} (hℓ : ℓ ≤ n) {Z : ℕ → Finset ℂ}
    {ξ : Fin (n + 1) → ℂ} (h : IsPseudoLejaSequence Z ξ) :
    IsPseudoLejaSequence Z (fun i : Fin (ℓ + 1) ↦ ξ (Fin.castLE (Nat.succ_le_succ hℓ) i)) := by
  have htake := isGreedyLejaOn_take hℓ (isPseudoLejaSequence_iff.mp h)
  have hS : (fun i : Fin (ℓ + 1) ↦
      Fin.cases (Z 1 : Set ℂ) (fun j : Fin n ↦ (Z ((j : ℕ) + 1) : Set ℂ))
        (Fin.castLE (Nat.succ_le_succ hℓ) i)) =
      Fin.cases (Z 1 : Set ℂ) (fun j : Fin ℓ ↦ (Z ((j : ℕ) + 1) : Set ℂ)) := by
    ext i z
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have hcast : Fin.castLE (Nat.succ_le_succ hℓ) j.succ = (Fin.castLE hℓ j).succ := rfl
      rw [hcast, Fin.cases_succ, Fin.cases_succ]
      rfl
  rwa [isPseudoLejaSequence_iff, ← hS]

private lemma exists_mem_finset_notMem_range {k : ℕ} {Z : Finset ℂ} (hcard : k + 1 ≤ Z.card)
    (η : Fin k → ℂ) : ∃ w ∈ (Z : Set ℂ), w ∉ Set.range η := by
  classical
  obtain ⟨w, hwZ, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Finset.univ.image η)
    (lt_of_le_of_lt (Finset.card_image_le.trans_eq (by simp)) (Nat.lt_of_succ_le hcard))
  exact ⟨w, hwZ, fun ⟨i, hi⟩ ↦ hwnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩

/-- Existence and automatic injectivity of continuum Leja sequences on compact polynomially
determining sets `K ⊆ ℂ`, together with the induced Lagrange nodal polynomial projection. -/
theorem exists_injective_continuumLejaSequence {K : Set ℂ} [CompactSpace K]
    (hdet : IsPolynomiallyDetermining K) (n : ℕ) {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ K) :
    (∀ ξ : Fin (n + 1) → ℂ, IsContinuumLejaSequence K ξ → Function.Injective ξ) ∧
    ∃ ξ : Fin (n + 1) → ℂ, ξ 0 = ξ₀ ∧ IsContinuumLejaSequence K ξ ∧ Function.Injective ξ ∧
      ∃ hmem : ∀ i, ξ i ∈ K, IsNodalPolyProjection K n Finset.univ (fun i ↦ ⟨ξ i, hmem i⟩)
        (Lagrange.basis Finset.univ ξ) := by
  have hsep : ∀ (j : Fin n) (η : Fin (j : ℕ).succ → ℂ), ∃ z ∈ K, z ∉ Set.range η :=
    fun _ η ↦ (hdet.infinite.sdiff (Set.finite_range η)).nonempty
  obtain ⟨ξ, hξ0, hleja, hinj⟩ := exists_isGreedyLejaOn (S := fun _ ↦ K)
    (fun _ ↦ isCompact_iff_compactSpace.mpr inferInstance) hsep hξ₀
  exact ⟨fun η hη ↦ injective_of_isGreedyLejaOn (isContinuumLejaSequence_iff.mp hη)
    fun j ↦ hsep j _, ξ, hξ0, isContinuumLejaSequence_iff.mpr hleja, hinj,
    (isGreedyLejaOn_iff.mp hleja).1,
    isNodalPolyProjection_lagrange fun i j hij ↦ hinj (congrArg Subtype.val hij)⟩

/-- Existence and automatic injectivity of discrete Leja sequences on a finite set `Z` with
`n + 1 ≤ Z.card`. -/
theorem exists_injective_discreteLejaSequence {Z : Finset ℂ} {n : ℕ} (hcard : n + 1 ≤ Z.card)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ Z) :
    (∀ ξ : Fin (n + 1) → ℂ, IsDiscreteLejaSequence Z ξ → Function.Injective ξ) ∧
    ∃ ξ : Fin (n + 1) → ℂ, ξ 0 = ξ₀ ∧ IsDiscreteLejaSequence Z ξ ∧
      Function.Injective ξ ∧ ∀ i : Fin (n + 1), ξ i ∈ Z := by
  have hsep : ∀ (j : Fin n) (η : Fin (j : ℕ).succ → ℂ), ∃ z ∈ (Z : Set ℂ), z ∉ Set.range η :=
    fun j η ↦ exists_mem_finset_notMem_range ((Nat.succ_le_succ j.isLt).trans hcard) η
  obtain ⟨ξ, hξ0, hleja, hinj⟩ := exists_isGreedyLejaOn (S := fun _ ↦ (Z : Set ℂ))
    (fun _ ↦ Z.finite_toSet.isCompact) hsep (Finset.mem_coe.mpr hξ₀)
  exact ⟨fun η hη ↦ injective_of_isGreedyLejaOn (isDiscreteLejaSequence_iff.mp hη)
    fun j ↦ hsep j _, ξ, hξ0, isDiscreteLejaSequence_iff.mpr hleja, hinj,
    fun i ↦ Finset.mem_coe.mp ((isGreedyLejaOn_iff.mp hleja).1 i)⟩

/-- On any admissible mesh `Z` on `K`, pseudo-Leja sequences are automatically injective and exist
starting from a point `ξ 0 ∈ Z 1` maximizing imaginary part `Complex.im`. -/
theorem exists_injective_pseudoLejaSequence_maxIm {K : Set ℂ} [CompactSpace K]
    {Z : ℕ → Finset ℂ} {c α : ℝ} (hmesh : IsAdmissibleMesh K Z c α) (n : ℕ) :
    (Z 1).Nonempty ∧ (∀ ξ : Fin (n + 1) → ℂ, IsPseudoLejaSequence Z ξ → Function.Injective ξ) ∧
    ∃ ξ : Fin (n + 1) → ℂ, ξ 0 ∈ Z 1 ∧ (∀ w ∈ Z 1, w.im ≤ (ξ 0).im) ∧
      IsPseudoLejaSequence Z ξ ∧ Function.Injective ξ ∧ ∃ hmem : ∀ i : Fin (n + 1), ξ i ∈ K,
        IsNodalPolyProjection K n Finset.univ (fun i ↦ ⟨ξ i, hmem i⟩)
          (Lagrange.basis Finset.univ ξ) := by
  have hZ1 : (Z 1).Nonempty := Finset.card_pos.mp (by linarith [hmesh.card_ge_succ le_rfl])
  let S : Fin (n + 1) → Set ℂ := Fin.cases (Z 1 : Set ℂ) fun j ↦ (Z ((j : ℕ) + 1) : Set ℂ)
  have hsep : ∀ (j : Fin n) (η : Fin (j : ℕ).succ → ℂ), ∃ z ∈ S j.succ, z ∉ Set.range η :=
    fun j η ↦ exists_mem_finset_notMem_range (hmesh.card_ge_succ (Nat.le_add_left 1 (j : ℕ))) η
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_max⟩ := Finset.exists_max_image (Z 1) Complex.im hZ1
  obtain ⟨ξ, hξ0, hleja, hinj⟩ := exists_isGreedyLejaOn (S := S)
    (fun j ↦ (Z ((j : ℕ) + 1)).finite_toSet.isCompact) hsep (Finset.mem_coe.mpr hξ₀_mem)
  have hZ_sub : ∀ k, 1 ≤ k → (Z k : Set ℂ) ⊆ K :=
    fun k hk ↦ (isDegreeLENorming_iff.mp ((isAdmissibleMesh_iff.mp hmesh).2.2.2.2.1 k hk)).1
  have hmem : ∀ i : Fin (n + 1), ξ i ∈ K := Fin.cases
    (hZ_sub 1 le_rfl ((isGreedyLejaOn_iff.mp hleja).1 0)) fun j ↦ hZ_sub ((j : ℕ) + 1)
      (Nat.le_add_left 1 _) ((isGreedyLejaOn_iff.mp hleja).1 j.succ)
  exact ⟨hZ1, fun η hη ↦ injective_of_isGreedyLejaOn (isPseudoLejaSequence_iff.mp hη)
    fun j ↦ hsep j _, ξ, hξ0.symm ▸ hξ₀_mem, hξ0.symm ▸ hξ₀_max,
    isPseudoLejaSequence_iff.mpr hleja, hinj, hmem,
    isNodalPolyProjection_lagrange fun i j hij ↦ hinj (congrArg Subtype.val hij)⟩

end PaperLejaVariants

/-! ### 3. Positive and Negative Witnesses -/

section Witnesses

private lemma unitCircle_trigPoly_deg_one :
    Complex.IsTrigPolyDegLE 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) ∧
      ¬ Complex.IsTrigPolyDegLE 0 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) := by
  have hdeg : Complex.IsTrigPolyDegLE 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) := by
    refine (Complex.isTrigPolyDegLE_cos_sin (le_rfl : 1 ≤ 1) 1 Complex.I).congr fun t ↦ ?_
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I]
    simp only [Nat.cast_one, one_mul, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hnc : ¬ Complex.IsTrigPolyDegLE 0 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) := by
    rw [Complex.isTrigPolyDegLE_zero_iff]
    rintro ⟨a, ha⟩
    have h := (ha 0).trans (ha Real.pi).symm
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm Complex.I,
      Complex.exp_pi_mul_I] at h
    norm_num at h
  exact ⟨hdeg, hnc⟩

private lemma exists_mem_Icc_two_pi_exp_eq {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (t : ℂ)) = u := by
  have hexp : Complex.exp (Complex.I * (u.arg : ℂ)) = u := by
    simpa [hu, mul_comm] using Complex.norm_mul_exp_arg_mul_I u
  rcases le_or_gt 0 u.arg with hnn | hneg
  · exact ⟨u.arg, ⟨hnn, (Complex.arg_le_pi u).trans (by linarith [Real.pi_pos])⟩, hexp⟩
  · refine ⟨u.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩, ?_⟩
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp,
      show Complex.I * ↑(2 * Real.pi) = 2 * ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]

/-- Positive witness: on `K = Metric.closedBall (0 : ℂ) 1` at degree `n = 1`, `![(1 : ℂ), -1]`
is an injective continuum Leja sequence inducing a Lagrange nodal polynomial projection on `K`,
and `-1` is the unique second continuum Leja point starting from `ξ 0 = 1`. -/
theorem continuumLeja_closedBall_linear_witness :
    let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
    let ξ : Fin 2 → ℂ := ![1, -1]
    IsContinuumLejaSequence K ξ ∧ Function.Injective ξ ∧
    (∃ hmem : ∀ i, ξ i ∈ K, IsNodalPolyProjection K 1 Finset.univ (fun i ↦ ⟨ξ i, hmem i⟩)
      (Lagrange.basis Finset.univ ξ)) ∧
    ∀ η : Fin 2 → ℂ, IsContinuumLejaSequence K η → η 0 = 1 → η = ξ := by
  intro K ξ
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hmem_ξ : ∀ i : Fin 2, ξ i ∈ K := fun i ↦ by
    fin_cases i <;> simp [K, ξ, Metric.mem_closedBall, dist_zero_right]
  have hleja_ξ : IsContinuumLejaSequence K ξ := by
    refine isContinuumLejaSequence_iff.mpr (isGreedyLejaOn_iff.mpr ⟨hmem_ξ, fun j z hz ↦ ?_⟩)
    fin_cases j
    have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    rw [lejaProduct_def, lejaProduct_def, Fin.prod_univ_one, Fin.prod_univ_one]
    have h0 : ξ (Fin.castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le) 0) = 1 := rfl
    have h1 : ξ (0 : Fin 1).succ = -1 := rfl
    change ‖z - ξ (Fin.castLE _ 0)‖ ≤ ‖ξ (0 : Fin 1).succ - ξ (Fin.castLE _ 0)‖
    rw [h0, h1]
    have hnorm2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
    rw [hnorm2]
    exact (norm_sub_le z 1).trans (by linarith [norm_one (α := ℂ)])
  have hinj_ξ : Function.Injective ξ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (dsimp [ξ] at hab; norm_num at hab)
  refine ⟨hleja_ξ, hinj_ξ, ⟨hmem_ξ, isNodalPolyProjection_lagrange fun i j hij ↦
    hinj_ξ (congrArg Subtype.val hij)⟩, fun η hη hη0 ↦ ?_⟩
  rcases isGreedyLejaOn_iff.mp (isContinuumLejaSequence_iff.mp hη) with ⟨hη_mem, hη_max⟩
  have h1_norm : ‖η 1‖ ≤ 1 := mem_closedBall_zero_iff.mp (hη_mem 1)
  have hneg1_mem : (-1 : ℂ) ∈ K := by simp [K]
  have hmax := hη_max 0 (-1) hneg1_mem
  rw [lejaProduct_def, lejaProduct_def] at hmax
  change ∏ i : Fin 1, ‖(-1 : ℂ) - η (Fin.castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le) i)‖ ≤
    ∏ i : Fin 1, ‖η 1 - η (Fin.castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le) i)‖ at hmax
  rw [Fin.prod_univ_one, Fin.prod_univ_one] at hmax
  have h0 : η (Fin.castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le) 0) = 1 := hη0
  rw [h0] at hmax
  have hnorm2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
  rw [hnorm2] at hmax
  have hsq1 : Complex.normSq (η 1) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (η 1)]
  have hsq2 : 4 ≤ Complex.normSq (η 1 - 1) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  rw [Complex.normSq_apply] at hsq1
  rw [Complex.normSq_sub, Complex.normSq_one, Complex.normSq_apply] at hsq2
  simp only [map_one, mul_one] at hsq2
  have hre_le : (η 1).re ≤ -1 := by linarith
  have hre : (η 1).re = -1 := by nlinarith [sq_nonneg ((η 1).re + 1), sq_nonneg (η 1).im]
  have him : (η 1).im = 0 := by nlinarith [sq_nonneg ((η 1).re + 1), sq_nonneg (η 1).im]
  have hη1 : η 1 = -1 := Complex.ext (by simpa using hre) (by simpa using him)
  ext i
  fin_cases i <;> simp [ξ, hη0, hη1]

/-- Positive witness: on the trigonometric unit circle mesh
`Z := trigCurveMesh kind 0 (2 * Real.pi) m 1 (fun t ↦ exp (I * t))` (`1 < m`), `Z` is an
optimal admissible mesh for both `Metric.sphere (0 : ℂ) 1` and `Metric.closedBall (0 : ℂ) 1`, and
`maxIm`-initialized pseudo-Leja sequences of any degree `n` exist, are injective, lie on the
unit circle, and induce Lagrange nodal polynomial projections on `Metric.closedBall (0 : ℂ) 1`. -/
theorem pseudoLeja_unitCircle_closedBall_witness (kind : ChebyshevNodeKind) {m : ℝ} (hm : 1 < m)
    (n : ℕ) :
    let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
    let Z : ℕ → Finset ℂ := trigCurveMesh kind 0 (2 * Real.pi) m 1 u
    IsOptimalAdmissibleMesh (Metric.sphere (0 : ℂ) 1) Z (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (Metric.closedBall (0 : ℂ) 1) Z (chebyshevMeshConst m) ∧
    (Z 1).Nonempty ∧ (∀ ξ : Fin (n + 1) → ℂ, IsPseudoLejaSequence Z ξ → Function.Injective ξ) ∧
    ∃ ξ : Fin (n + 1) → ℂ, ξ 0 ∈ Z 1 ∧ (∀ w ∈ Z 1, w.im ≤ (ξ 0).im) ∧
      IsPseudoLejaSequence Z ξ ∧ Function.Injective ξ ∧
      (∀ i : Fin (n + 1), ξ i ∈ Metric.sphere (0 : ℂ) 1) ∧
      ∃ hmem : ∀ i : Fin (n + 1), ξ i ∈ Metric.closedBall (0 : ℂ) 1,
        IsNodalPolyProjection (Metric.closedBall (0 : ℂ) 1) n Finset.univ
          (fun i ↦ ⟨ξ i, hmem i⟩) (Lagrange.basis Finset.univ ξ) := by
  intro u Z
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have htrace : trigCurveImage 0 (2 * Real.pi) u = Metric.sphere (0 : ℂ) 1 := by
    ext w
    rw [mem_trigCurveImage_iff, mem_sphere_zero_iff_norm]
    exact ⟨by rintro ⟨t, -, rfl⟩; exact Complex.norm_exp_I_mul_ofReal t,
      exists_mem_Icc_two_pi_exp_eq⟩
  obtain ⟨hdeg, hnc⟩ := unitCircle_trigPoly_deg_one
  have hopt_sph : IsOptimalAdmissibleMesh (Metric.sphere (0 : ℂ) 1) Z (chebyshevMeshConst m) := by
    rw [← htrace]
    exact isOptimalAdmissibleMesh_trigCurveMesh kind (by positivity) (by simp) hdeg hnc hm
  have hopt_ball :
      IsOptimalAdmissibleMesh (Metric.closedBall (0 : ℂ) 1) Z (chebyshevMeshConst m) :=
    hopt_sph.of_outerBoundary_subset (isCompact_closedBall 0 1)
      (by rw [Complex.outerBoundary_closedBall]) Metric.sphere_subset_closedBall
  obtain ⟨hZ1, hinj_all, ξ, hξ0_mem, hξ0_max, hleja, hinj, hmem_sph, _⟩ :=
    exists_injective_pseudoLejaSequence_maxIm (isOptimalAdmissibleMesh_iff.mp hopt_sph) n
  have hmem_ball : ∀ i : Fin (n + 1), ξ i ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun i ↦ Metric.sphere_subset_closedBall (hmem_sph i)
  exact ⟨hopt_sph, hopt_ball, hZ1, hinj_all, ξ, hξ0_mem, hξ0_max, hleja, hinj, hmem_sph,
    hmem_ball, isNodalPolyProjection_lagrange fun i j hij ↦ hinj (congrArg Subtype.val hij)⟩

/-- Negative witness (cardinality obstruction): if `Z.card < n + 1`, no injective sequence
`Fin (n + 1) → Z` exists, and every discrete Leja sequence `ξ : Fin (n + 1) → ℂ` on `Z` fails
injectivity. -/
theorem not_injective_of_isDiscreteLejaSequence_of_card_lt {Z : Finset ℂ} {n : ℕ}
    (hlt : Z.card < n + 1) :
    (¬ ∃ f : Fin (n + 1) → Z, Function.Injective f) ∧
    ∀ ξ : Fin (n + 1) → ℂ, IsDiscreteLejaSequence Z ξ → ¬ Function.Injective ξ := by
  refine ⟨?_, fun ξ hξ hinj ↦ ?_⟩
  · rintro ⟨f, hf⟩
    have hle := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  · have hmem := (isGreedyLejaOn_iff.mp (isDiscreteLejaSequence_iff.mp hξ)).1
    have hle := Fintype.card_le_of_injective (fun i ↦ (⟨ξ i, hmem i⟩ : Z))
      fun a b hab ↦ hinj (congrArg Subtype.val hab)
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega

/-- Negative witness on singleton `{0}` at degree `n = 1`: `({0} : Finset ℂ).card < 2`, the
constant sequence `![(0 : ℂ), 0]` is a discrete Leja sequence on `{0}`, and any discrete Leja
sequence `ξ : Fin 2 → ℂ` on `{0}` satisfies `ξ 0 = ξ 1` and fails injectivity. -/
theorem discreteLeja_singleton_zero_not_injective :
    ({0} : Finset ℂ).card < 2 ∧
    IsDiscreteLejaSequence ({0} : Finset ℂ) ![0, 0] ∧
    ∀ ξ : Fin 2 → ℂ, IsDiscreteLejaSequence ({0} : Finset ℂ) ξ →
      ξ 0 = 0 ∧ ξ 1 = 0 ∧ ξ 0 = ξ 1 ∧ ¬ Function.Injective ξ := by
  refine ⟨by simp, isDiscreteLejaSequence_iff.mpr (isGreedyLejaOn_iff.mpr ⟨?_, ?_⟩), ?_⟩
  · intro j
    fin_cases j <;> simp
  · intro j z hz
    fin_cases j
    simp only [Finset.mem_coe, Finset.mem_singleton] at hz
    subst hz
    simp [lejaProduct_def]
  · intro ξ hξ
    have hmem := (isGreedyLejaOn_iff.mp (isDiscreteLejaSequence_iff.mp hξ)).1
    have h0 : ξ 0 = 0 := by simpa using hmem 0
    have h1 : ξ 1 = 0 := by simpa using hmem 1
    refine ⟨h0, h1, h0.trans h1.symm, fun hinj ↦ ?_⟩
    have h01 : (0 : Fin 2) = 1 := hinj (h0.trans h1.symm)
    norm_num at h01

end Witnesses

end Papers.arxiv_2311_06511
end
