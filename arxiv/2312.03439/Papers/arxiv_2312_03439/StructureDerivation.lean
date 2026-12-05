module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03439.StructureTableFormulas

/-!
# Carter's Relations and the 116-Step Structure-Constant Derivation for Type $F_4$

This module formalizes Carter's four structure-constant relations on the 48 roots of $F_4$ (in both
Euclidean inner-product division form and exact integer form), the complete 116-step derivation of
all non-zero structure constants from the twenty extraspecial pairs, the directed dependency graph
of the six derivation diagrams, the non-root counterexamples and repaired identity for step `(050)`,
and the inductive uniqueness proof showing that any integer table satisfying Carter's four relations
and matching Table 2 on the twenty extraspecial pairs equals `f4StructureConstant`, all under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».carterQuadTerm`, `carterIntQuadTerm`, `NoOppositePair`,
  `carterQuadTerm_denominators_ne_zero`: Euclidean inner-product and integer summands of Carter's
  four-root identity, with non-vanishing denominators whenever no pair is opposite.
* `Papers.«arxiv-2312.03439».IsCarterF4System`, `IsCarterF4System.cyclic_div`,
  `IsCarterF4System.jacobi_int_quad`, `isCarterF4System_f4StructureConstant`: Carter's four
  structure-constant relations and their verification for `f4StructureConstant s`.
* `Papers.«arxiv-2312.03439».F4DerivationStep`, `f4DerivationStep`, `f4StepSpec`, `f4StepDeps`,
  `f4PictureEdges`, `f4RepairedPictureEdges`, `f4StepDeps_lt`, `f4PictureEdges_discrepancies`,
  `f4RepairedPictureEdges_mem_deps_and_lt`, `mem_f4StepDeps_iff_repairedPictureEdges`: the 116
  derivation descriptors, topological acyclicity, and exact diagram analysis.
* `Papers.«arxiv-2312.03439».step050_printedFirstSubscript_notMem_f4EuclideanRoots`,
  `step050_printedSecondSubscript_notMem_f4EuclideanRoots`, `step050_repaired_identity`: non-root
  counterexamples and repaired cyclic identity for step `(050)`.
* `Papers.«arxiv-2312.03439».f4StepEquation`, `f4StepEquation_f4StructureConstant`,
  `eq_f4StructureConstant_of_isCarterF4System`: verification of all 116 step equations and complete
  uniqueness from Carter's four relations and the twenty extraspecial values.

## Source correspondence

* §1.2, Carter's relations (i)–(iv) (lines 378–410 of `arXiv:2312.03439v1`, citing Carter [Car72,
  Theorem 4.1.2]).
* §1.2, numbered derivation formulas `(001)`–`(116)` (lines 412–1825 of `arXiv:2312.03439v1`) and
  Pictures 1–6 (lines 1834–2216 of `arXiv:2312.03439v1`).

## Formalization notes

* In §1.2, step `050.` (line 908 of `arXiv:2312.03439v1`), after correctly writing
  $(a+b) + (a+2b+4c+2d) + (-2a-3b-4c-2d) = 0$ on line 906, the displayed equation `(050)` prints
  subscripts $a+2b+4c+2b$ ($= a+4b+4c \notin F_4$) and $-2a-3b-4c-2b$ ($= -2a-5b-4c \notin F_4$)
  instead of $a+2b+4c+2d$ and $-2a-3b-4c-2d$. Both non-root facts and the repaired identity are
  proved here.
* In §1.2, lines 412–415 and 417–420 duplicate item `001.`, and line 785 omits the leading zero in
  header `41.`.
* In §1.2, Pictures 1 and 3 (lines 1855, 1912, 2033, and 2070 of `arXiv:2312.03439v1`), four arrows
  differ from the text citations: Picture 1 prints `53 → 34` (reversed from `34 → 53`) and a
  self-loop `45 → 45` at `(450, 300)` (where the circled node label is `$45$` instead of `$16$`),
  while Picture 3 prints `26 → 46` (instead of `26 → 45`) and `16 → 33` at `(360, 310)` (instead of
  `15 → 33`), and isolated base steps `19`, `28` and terminal steps `14`, `116` are omitted.
-/

public section

namespace Papers.arxiv_2312_03439

open scoped RealInnerProductSpace
open TauCeti TauCeti.DynkinType

/-! ### 1. Carter's Four Structure-Constant Relations for Type $F_4$ -/

/-- Single summand $\frac{N_{u,v} N_{w,z}}{(u+v, u+v)}$ in the four-root relation over `ℝ`, using
the Euclidean inner product on `f4TauCetiEuclideanRoot`. -/
noncomputable def carterQuadTerm (N : Fin 48 → Fin 48 → ℤ) (u v w z : Fin 48) : ℝ :=
  ((N u v * N w z : ℤ) : ℝ) /
    ⟪f4TauCetiEuclideanRoot u + f4TauCetiEuclideanRoot v,
      f4TauCetiEuclideanRoot u + f4TauCetiEuclideanRoot v⟫

/-- Exact integer cleared-denominator summand $2 \cdot \frac{N_{u,v} N_{w,z}}{(u+v, u+v)}$ when
$u + v$ is a root of length `1` or `2` (multiplying by `3 - f4Length γ = 2 / f4Length γ`), and `0`
when $u + v$ is not a root. -/
def carterIntQuadTerm (N : Fin 48 → Fin 48 → ℤ) (u v w z : Fin 48) : ℤ :=
  match f4AddRoot u v with
  | some γ => (3 - f4Length γ) * N u v * N w z
  | none => 0

/-- Unfolding identity for `carterIntQuadTerm`. -/
theorem carterIntQuadTerm_def (N : Fin 48 → Fin 48 → ℤ) (u v w z : Fin 48) :
    carterIntQuadTerm N u v w z =
      match f4AddRoot u v with
      | some γ => (3 - f4Length γ) * N u v * N w z
      | none => 0 := by rfl

private theorem f4OppositeRootIndex_eq_shift (α : Fin 48) :
    f4OppositeRootIndex α = α + 24 := by
  rw [f4OppositeRootIndex_eq_reflectionPerm, f4SimplyConnectedRootDatum_reflectionPerm]
  revert α; decide

private theorem f4Root_opposite_eq_neg (α : Fin 48) :
    f4Root (f4OppositeRootIndex α) = -f4Root α := by
  rw [← f4SimplyConnectedRootDatum_root, f4OppositeRootIndex_eq_reflectionPerm,
    f4SimplyConnectedRootDatum.root_reflectionPerm,
    f4SimplyConnectedRootDatum.reflection_apply_self, f4SimplyConnectedRootDatum_root]

private theorem f4Root_eq_neg_iff_opposite (α β : Fin 48) :
    f4Root α + f4Root β = 0 ↔ α = f4OppositeRootIndex β := by
  constructor
  · intro h
    apply f4Root.injective
    rw [f4Root_opposite_eq_neg]
    exact eq_neg_of_add_eq_zero_left h
  · rintro rfl
    rw [f4Root_opposite_eq_neg, neg_add_cancel]

private theorem inner_add_self_ne_zero_of_ne_opposite {u v : Fin 48}
    (huv : u ≠ f4OppositeRootIndex v) :
    ⟪f4TauCetiEuclideanRoot u + f4TauCetiEuclideanRoot v,
      f4TauCetiEuclideanRoot u + f4TauCetiEuclideanRoot v⟫ ≠ 0 := by
  intro hzero
  rw [inner_self_eq_zero] at hzero
  apply huv
  have h1 : f4TauCetiEuclideanRoot u = -f4TauCetiEuclideanRoot v :=
    eq_neg_of_add_eq_zero_left hzero
  rw [← f4TauCetiEuclideanRoot_opposite] at h1
  exact f4TauCetiEuclideanRoot_injective h1

/-- Twice `carterQuadTerm` equals the integer cast of `carterIntQuadTerm` whenever `N` vanishes on
non-root sums. -/
theorem two_mul_carterQuadTerm_eq_intCast {N : Fin 48 → Fin 48 → ℤ}
    (hzero : ∀ α β, f4AddRoot α β = none → N α β = 0) (u v w z : Fin 48) :
    2 * carterQuadTerm N u v w z = (carterIntQuadTerm N u v w z : ℝ) := by
  dsimp only [carterQuadTerm, carterIntQuadTerm]
  cases h : f4AddRoot u v with
  | none => simp [hzero u v h]
  | some γ =>
    have hroot := (f4AddRoot_eq_some_iff_root u v γ).mp h
    have heuc : f4TauCetiEuclideanRoot γ =
        f4TauCetiEuclideanRoot u + f4TauCetiEuclideanRoot v :=
      (f4TauCetiEuclideanRoot_eq_add_iff u v γ).mpr hroot
    rw [← heuc, inner_f4TauCetiEuclideanRoot_self]
    rcases f4Length_eq_one_or_eq_two γ with hlen | hlen <;>
      · push_cast; rw [hlen]; ring

/-- Predicate expressing that four roots of $F_4$ have pairwise non-opposite entries ($r_i + r_j
\ne 0$ for distinct positions). -/
def NoOppositePair (r₁ r₂ r₃ r₄ : Fin 48) : Prop :=
  r₁ ≠ f4OppositeRootIndex r₂ ∧ r₁ ≠ f4OppositeRootIndex r₃ ∧ r₁ ≠ f4OppositeRootIndex r₄ ∧
    r₂ ≠ f4OppositeRootIndex r₃ ∧ r₂ ≠ f4OppositeRootIndex r₄ ∧ r₃ ≠ f4OppositeRootIndex r₄

/-- Unfolding equivalence for `NoOppositePair`. -/
theorem noOppositePair_iff (r₁ r₂ r₃ r₄ : Fin 48) :
    NoOppositePair r₁ r₂ r₃ r₄ ↔
      r₁ ≠ f4OppositeRootIndex r₂ ∧ r₁ ≠ f4OppositeRootIndex r₃ ∧
        r₁ ≠ f4OppositeRootIndex r₄ ∧ r₂ ≠ f4OppositeRootIndex r₃ ∧
        r₂ ≠ f4OppositeRootIndex r₄ ∧ r₃ ≠ f4OppositeRootIndex r₄ := by rfl

/-- Every denominator in the three-term four-root sum is strictly non-zero whenever no pair among
the four roots is opposite. -/
theorem carterQuadTerm_denominators_ne_zero {r₁ r₂ r₃ r₄ : Fin 48}
    (hnopp : NoOppositePair r₁ r₂ r₃ r₄) :
    ⟪f4TauCetiEuclideanRoot r₁ + f4TauCetiEuclideanRoot r₂,
      f4TauCetiEuclideanRoot r₁ + f4TauCetiEuclideanRoot r₂⟫ ≠ 0 ∧
    ⟪f4TauCetiEuclideanRoot r₂ + f4TauCetiEuclideanRoot r₃,
      f4TauCetiEuclideanRoot r₂ + f4TauCetiEuclideanRoot r₃⟫ ≠ 0 ∧
    ⟪f4TauCetiEuclideanRoot r₃ + f4TauCetiEuclideanRoot r₁,
      f4TauCetiEuclideanRoot r₃ + f4TauCetiEuclideanRoot r₁⟫ ≠ 0 := by
  refine ⟨inner_add_self_ne_zero_of_ne_opposite hnopp.1,
    inner_add_self_ne_zero_of_ne_opposite hnopp.2.2.2.1,
    inner_add_self_ne_zero_of_ne_opposite fun h31 ↦ hnopp.2.1 ?_⟩
  rw [← f4Root_eq_neg_iff_opposite, add_comm, f4Root_eq_neg_iff_opposite]
  exact h31

/-- Axiomatic package of Carter's four structure-constant relations on the 48 roots of $F_4$,
together with vanishing when the sum of two roots is not a root. -/
structure IsCarterF4System (N : Fin 48 → Fin 48 → ℤ) : Prop where
  /-- Structure constants vanish on pairs whose sum is not a root. -/
  eq_zero_of_add_none : ∀ α β, f4AddRoot α β = none → N α β = 0
  /-- Skew-symmetry $N_{s,r} = -N_{r,s}$. -/
  skew : ∀ r s, N s r = -N r s
  /-- Cyclic length relation $N_{r_1,r_2} (r_1,r_1) = N_{r_2,r_3} (r_3,r_3)$ when
  $r_1 + r_2 + r_3 = 0$. -/
  cyclic_length : ∀ r₁ r₂ r₃, f4Root r₁ + f4Root r₂ + f4Root r₃ = 0 →
    N r₁ r₂ * f4Length r₁ = N r₂ r₃ * f4Length r₃
  /-- Opposite-root product $N_{r,s} N_{-r,-s} = -(p + 1)^2$ when $r + s$ is a root. -/
  mul_opposite : ∀ r s γ, f4AddRoot r s = some γ →
    N r s * N (f4OppositeRootIndex r) (f4OppositeRootIndex s) =
      -((f4SimplyConnectedRootDatum.chainBotCoeff r s + 1 : ℤ) ^ 2)
  /-- Four-root Jacobi identity when $r_1 + r_2 + r_3 + r_4 = 0$ and no pair is opposite. -/
  jacobi_quad : ∀ r₁ r₂ r₃ r₄, f4Root r₁ + f4Root r₂ + f4Root r₃ + f4Root r₄ = 0 →
    NoOppositePair r₁ r₂ r₃ r₄ →
    carterQuadTerm N r₁ r₂ r₃ r₄ + carterQuadTerm N r₂ r₃ r₁ r₄ +
      carterQuadTerm N r₃ r₁ r₂ r₄ = 0

/-- Euclidean inner-product ratio form of the cyclic three-root identity:
$\frac{N_{r_1,r_2}}{(r_3,r_3)} = \frac{N_{r_2,r_3}}{(r_1,r_1)} = \frac{N_{r_3,r_1}}{(r_2,r_2)}$
whenever $r_1 + r_2 + r_3 = 0$. -/
theorem IsCarterF4System.cyclic_div {N : Fin 48 → Fin 48 → ℤ} (hN : IsCarterF4System N)
    {r₁ r₂ r₃ : Fin 48} (hsum : f4Root r₁ + f4Root r₂ + f4Root r₃ = 0) :
    (N r₁ r₂ : ℝ) / ⟪f4TauCetiEuclideanRoot r₃, f4TauCetiEuclideanRoot r₃⟫ =
      (N r₂ r₃ : ℝ) / ⟪f4TauCetiEuclideanRoot r₁, f4TauCetiEuclideanRoot r₁⟫ ∧
    (N r₂ r₃ : ℝ) / ⟪f4TauCetiEuclideanRoot r₁, f4TauCetiEuclideanRoot r₁⟫ =
      (N r₃ r₁ : ℝ) / ⟪f4TauCetiEuclideanRoot r₂, f4TauCetiEuclideanRoot r₂⟫ := by
  have hsum' : f4Root r₂ + f4Root r₃ + f4Root r₁ = 0 := by rw [← hsum]; abel
  have h1 := congr_arg (Int.cast (R := ℝ)) (hN.cyclic_length r₁ r₂ r₃ hsum)
  have h2 := congr_arg (Int.cast (R := ℝ)) (hN.cyclic_length r₂ r₃ r₁ hsum')
  push_cast at h1 h2
  have l1 : (f4Length r₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (f4Length_pos r₁).ne'
  have l2 : (f4Length r₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (f4Length_pos r₂).ne'
  have l3 : (f4Length r₃ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (f4Length_pos r₃).ne'
  simp only [inner_f4TauCetiEuclideanRoot_self]
  exact ⟨by rw [div_eq_div_iff l3 l1]; exact h1, by rw [div_eq_div_iff l1 l2]; exact h2⟩

/-- Cleared-denominator integer form of the four-root Jacobi relation for any `IsCarterF4System`. -/
theorem IsCarterF4System.jacobi_int_quad {N : Fin 48 → Fin 48 → ℤ} (hN : IsCarterF4System N)
    {r₁ r₂ r₃ r₄ : Fin 48} (hsum : f4Root r₁ + f4Root r₂ + f4Root r₃ + f4Root r₄ = 0)
    (hnopp : NoOppositePair r₁ r₂ r₃ r₄) :
    carterIntQuadTerm N r₁ r₂ r₃ r₄ + carterIntQuadTerm N r₂ r₃ r₁ r₄ +
      carterIntQuadTerm N r₃ r₁ r₂ r₄ = 0 := by
  have hreal := congr_arg (2 * ·) (hN.jacobi_quad r₁ r₂ r₃ r₄ hsum hnopp)
  rw [mul_zero, mul_add, mul_add, two_mul_carterQuadTerm_eq_intCast hN.eq_zero_of_add_none,
    two_mul_carterQuadTerm_eq_intCast hN.eq_zero_of_add_none,
    two_mul_carterQuadTerm_eq_intCast hN.eq_zero_of_add_none] at hreal
  exact_mod_cast hreal

private def f4LenFast (α : Fin 48) : ℤ :=
  match α.1 % 24 with
  | 0 | 1 | 7 | 9 | 10 | 13 | 15 | 16 | 18 | 21 | 22 | 23 => 2
  | _ => 1

private theorem f4Length_eq_f4LenFast (α : Fin 48) : f4Length α = f4LenFast α := by
  rw [f4Length_def]; revert α; decide

private def f4PosRow (i j : Fin 24) : ℤ :=
  match i.1, j.1 with
  | 0, 1 => 1 | 0, 4 => 1 | 0, 6 => 1 | 0, 7 => 2 | 0, 11 => 1 | 0, 13 => 1 | 0, 14 => 2
  | 0, 16 => 1 | 0, 17 => 2 | 0, 19 => 1
  | 1, 0 => -1 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 1 | 1, 10 => 1 | 1, 11 => 2 | 1, 12 => 1
  | 1, 17 => 1 | 1, 18 => 1 | 1, 20 => 2
  | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 2 | 2, 10 => 1 | 2, 11 => 1 | 2, 12 => 2 | 2, 16 => -1
  | 2, 17 => -1 | 2, 19 => -2
  | 3, 1 => -1 | 3, 2 => -1 | 3, 9 => 1 | 3, 13 => 1 | 3, 14 => 1 | 3, 15 => 1 | 3, 21 => 1
  | 4, 0 => -1 | 4, 1 => -2 | 4, 2 => -1 | 4, 9 => 1 | 4, 11 => -2 | 4, 12 => -1 | 4, 14 => 1
  | 4, 15 => 1 | 4, 20 => -2
  | 5, 1 => -1 | 5, 2 => -2 | 5, 9 => 1 | 5, 11 => -1 | 5, 12 => -2 | 5, 13 => -1 | 5, 14 => -1
  | 5, 19 => 2
  | 6, 0 => -1 | 6, 9 => 1 | 6, 10 => 1 | 6, 12 => -1 | 6, 15 => 1 | 6, 18 => 1
  | 7, 0 => -2 | 7, 9 => 1 | 7, 10 => 1 | 7, 11 => 1 | 7, 12 => -1 | 7, 14 => -2 | 7, 17 => -2
  | 8, 9 => 1 | 8, 10 => 1 | 8, 11 => 1 | 8, 13 => 1 | 8, 16 => 1
  | 9, 3 => -1 | 9, 4 => -1 | 9, 5 => -1 | 9, 6 => -1 | 9, 7 => -1 | 9, 8 => -1 | 9, 22 => 1
  | 10, 1 => -1 | 10, 2 => -1 | 10, 6 => -1 | 10, 7 => -1 | 10, 8 => -1 | 10, 21 => -1
  | 11, 0 => -1 | 11, 1 => -2 | 11, 2 => -1 | 11, 4 => 2 | 11, 5 => 1 | 11, 7 => -1
  | 11, 8 => -1 | 11, 20 => 2
  | 12, 1 => -1 | 12, 2 => -2 | 12, 4 => 1 | 12, 5 => 2 | 12, 6 => 1 | 12, 7 => 1
  | 12, 19 => -2
  | 13, 0 => -1 | 13, 3 => -1 | 13, 5 => 1 | 13, 8 => -1 | 13, 18 => -1
  | 14, 0 => -2 | 14, 3 => -1 | 14, 4 => -1 | 14, 5 => 1 | 14, 7 => 2 | 14, 17 => 2
  | 15, 3 => -1 | 15, 4 => -1 | 15, 6 => -1 | 15, 16 => -1
  | 16, 0 => -1 | 16, 2 => 1 | 16, 8 => -1 | 16, 15 => 1
  | 17, 0 => -2 | 17, 1 => -1 | 17, 2 => 1 | 17, 7 => 2 | 17, 14 => -2
  | 18, 1 => -1 | 18, 6 => -1 | 18, 13 => 1
  | 19, 0 => -1 | 19, 2 => 2 | 19, 5 => -2 | 19, 12 => 2
  | 20, 1 => -2 | 20, 4 => 2 | 20, 11 => -2
  | 21, 3 => -1 | 21, 10 => 1
  | 22, 9 => -1
  | _, _ => 0

private theorem f4Table5_eq_f4PosRow (i j : Fin 24) : f4Table5 i j = f4PosRow i j := by
  fin_cases i <;> (revert j; decide)

private def f4MixRow (i j : Fin 24) : ℤ :=
  match i.1, j.1 with
  | 0, 2 => -1 | 0, 5 => -1 | 0, 7 => -2 | 0, 8 => -1 | 0, 12 => -1 | 0, 14 => -2 | 0, 15 => -1
  | 0, 17 => -2 | 0, 18 => -1 | 0, 20 => -1
  | 1, 2 => 1 | 1, 4 => -2 | 1, 6 => -1 | 1, 7 => -1 | 1, 11 => -2 | 1, 13 => -1 | 1, 14 => -1
  | 1, 19 => -1 | 1, 20 => -2 | 1, 21 => -1
  | 2, 5 => -2 | 2, 7 => -1 | 2, 8 => -1 | 2, 12 => -2 | 2, 14 => -1 | 2, 15 => -1 | 2, 19 => 2
  | 2, 20 => 1 | 2, 21 => 1
  | 3, 4 => 1 | 3, 5 => 1 | 3, 10 => -1 | 3, 16 => -1 | 3, 17 => -1 | 3, 18 => -1 | 3, 22 => -1
  | 4, 5 => 1 | 4, 6 => 1 | 4, 7 => 1 | 4, 11 => -2 | 4, 16 => 1 | 4, 17 => 1 | 4, 19 => -1
  | 4, 20 => -2 | 4, 22 => 1
  | 5, 7 => 1 | 5, 8 => 1 | 5, 12 => -2 | 5, 17 => 1 | 5, 18 => 1 | 5, 19 => 2 | 5, 20 => 1
  | 5, 22 => -1
  | 6, 7 => 1 | 6, 13 => -1 | 6, 16 => -1 | 6, 19 => 1 | 6, 21 => -1 | 6, 22 => -1
  | 7, 8 => 1 | 7, 14 => -2 | 7, 17 => -2 | 7, 19 => -1 | 7, 20 => 1 | 7, 21 => 1 | 7, 22 => 1
  | 8, 15 => -1 | 8, 18 => -1 | 8, 20 => -1 | 8, 21 => -1 | 8, 22 => -1
  | 9, 10 => 1 | 9, 11 => 1 | 9, 12 => 1 | 9, 13 => 1 | 9, 14 => 1 | 9, 15 => 1 | 9, 23 => -1
  | 10, 11 => 1 | 10, 12 => 1 | 10, 16 => 1 | 10, 17 => 1 | 10, 18 => 1 | 10, 23 => 1
  | 11, 12 => 1 | 11, 13 => 1 | 11, 14 => 1 | 11, 16 => -1 | 11, 17 => -1 | 11, 19 => 1
  | 11, 20 => 2 | 11, 23 => -1
  | 12, 14 => 1 | 12, 15 => 1 | 12, 17 => -1 | 12, 18 => -1 | 12, 19 => -2 | 12, 20 => -1
  | 12, 23 => 1
  | 13, 14 => 1 | 13, 16 => 1 | 13, 19 => -1 | 13, 21 => 1 | 13, 23 => 1
  | 14, 15 => 1 | 14, 17 => 2 | 14, 19 => 1 | 14, 20 => -1 | 14, 21 => -1 | 14, 23 => -1
  | 15, 18 => 1 | 15, 20 => 1 | 15, 21 => 1 | 15, 23 => 1
  | 16, 17 => 1 | 16, 19 => -1 | 16, 22 => 1 | 16, 23 => -1
  | 17, 18 => 1 | 17, 19 => 1 | 17, 20 => -1 | 17, 22 => -1 | 17, 23 => 1
  | 18, 20 => 1 | 18, 22 => 1 | 18, 23 => -1
  | 19, 20 => 1 | 19, 21 => -1 | 19, 22 => 1 | 19, 23 => -1
  | 20, 21 => 1 | 20, 22 => -1 | 20, 23 => 1
  | 21, 22 => 1 | 21, 23 => -1
  | 22, 23 => 1
  | _, _ => 0

private theorem f4Table6_eq_f4MixRow (i j : Fin 24) : f4Table6 i j = f4MixRow i j := by
  fin_cases i <;> (revert j; decide)

private def posToLexFast (i : Fin 24) : Fin 24 :=
  match i.1 with
  | 0 => 9   | 1 => 3   | 2 => 1   | 3 => 0   | 4 => 2   | 5 => 4   | 6 => 5   | 7 => 6
  | 8 => 7   | 9 => 8   | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 15
  | 16 => 16 | 17 => 17 | 18 => 18 | 19 => 19 | 20 => 20 | 21 => 21 | 22 => 22 | _ => 23

private theorem f4PosToLex_eq_fast (i : Fin 24) : f4PosToLex i = posToLexFast i := by
  fin_cases i <;> rfl

private def f4PosSCFast (α β : Fin 48) : ℤ :=
  if hα : α.1 < 24 then
    let i := posToLexFast ⟨α.1, hα⟩
    if hβ : β.1 < 24 then
      f4PosRow i (posToLexFast ⟨β.1, hβ⟩)
    else
      let j := posToLexFast ⟨β.1 - 24, by omega⟩
      if i ≤ j then f4MixRow i j else f4MixRow j i
  else
    let i := posToLexFast ⟨α.1 - 24, by omega⟩
    if hβ : β.1 < 24 then
      let j := posToLexFast ⟨β.1, hβ⟩
      if j ≤ i then -f4MixRow j i else -f4MixRow i j
    else
      -f4PosRow i (posToLexFast ⟨β.1 - 24, by omega⟩)

private theorem f4PosStructureConstant_eq_fast (α β : Fin 48) :
    f4PosStructureConstant α β = f4PosSCFast α β := by
  rw [f4PosStructureConstant_def]
  dsimp only [f4PosSCFast]
  have hs (x : Fin 48) : f4LexEquiv.symm x = if hx : x.1 < 24 then
      Fin.castAdd 24 (f4PosToLex ⟨x.1, hx⟩)
    else Fin.addNat (f4PosToLex ⟨x.1 - 24, by omega⟩) 24 := rfl
  rw [hs α, hs β]
  by_cases hα : α.1 < 24 <;> by_cases hβ : β.1 < 24
  · simp [hα, hβ, f4PosToLex_eq_fast, f4Table5_eq_f4PosRow,
      -f4PosToLex_eq_table1ToTauCetiPos_symm]
  · simp [hα, hβ, f4PosToLex_eq_fast, f4Table6_eq_f4MixRow,
      -f4PosToLex_eq_table1ToTauCetiPos_symm]
  · simp [hα, hβ, f4PosToLex_eq_fast, f4Table6_eq_f4MixRow,
      -f4PosToLex_eq_table1ToTauCetiPos_symm]
  · simp [hα, hβ, f4PosToLex_eq_fast, f4Table5_eq_f4PosRow,
      -f4PosToLex_eq_table1ToTauCetiPos_symm]

private def fastQuadTerm (u v w z : Fin 48) : ℤ :=
  match f4AddRoot u v with
  | some γ => (3 - f4LenFast γ) * f4PosSCFast u v * f4PosSCFast w z
  | none => 0

private theorem fastQuadTerm_eq (u v w z : Fin 48) :
    fastQuadTerm u v w z = carterIntQuadTerm f4PosStructureConstant u v w z := by
  dsimp only [fastQuadTerm, carterIntQuadTerm]
  cases f4AddRoot u v with
  | none => rfl
  | some γ =>
    dsimp only
    rw [f4Length_eq_f4LenFast, f4PosStructureConstant_eq_fast, f4PosStructureConstant_eq_fast]

private def posCarterCyclicCheck (r₁ r₂ : Fin 48) : Bool :=
  match f4AddRoot r₁ r₂ with
  | some γ =>
    let r₃ := γ + 24
    f4PosSCFast r₁ r₂ * f4LenFast r₁ == f4PosSCFast r₂ r₃ * f4LenFast r₃
  | none => true

private theorem posCarterCyclicCheck_eq_true (r₁ r₂ : Fin 48) :
    posCarterCyclicCheck r₁ r₂ = true := by
  fin_cases r₁ <;> (revert r₂; decide)

private def posCarterQuadCheck (r₁ r₂ r₃ : Fin 48) : Bool :=
  if r₁ == r₂ + 24 || r₁ == r₃ + 24 || r₂ == r₃ + 24 then true
  else
    let v₁ := f4Root4 r₁
    let v₂ := f4Root4 r₂
    let v₃ := f4Root4 r₃
    let x₀ := -v₁.1 - v₂.1 - v₃.1
    if x₀ < -2 || 2 < x₀ then true else
    let x₁ := -v₁.2.1 - v₂.2.1 - v₃.2.1
    if x₁ < -2 || 2 < x₁ then true else
    let x₂ := -v₁.2.2.1 - v₂.2.2.1 - v₃.2.2.1
    if x₂ < -2 || 2 < x₂ then true else
    let x₃ := -v₁.2.2.2 - v₂.2.2.2 - v₃.2.2.2
    if x₃ < -2 || 2 < x₃ then true else
    let neg4 := (x₀, x₁, x₂, x₃)
    let r₄ := candRoot4 neg4
    if f4Root4 r₄ == neg4 && r₁ != r₄ + 24 && r₂ != r₄ + 24 && r₃ != r₄ + 24 then
      fastQuadTerm r₁ r₂ r₃ r₄ + fastQuadTerm r₂ r₃ r₁ r₄ + fastQuadTerm r₃ r₁ r₂ r₄ == 0
    else true

private def posCarterQuadSortedRow (r₁ : Fin 48) : Bool :=
  (List.finRange 48).all fun r₂ ↦
    if r₁ < r₂ then
      (List.finRange 48).all fun r₃ ↦
        if r₂ < r₃ then posCarterQuadCheck r₁ r₂ r₃ else true
    else true

private theorem posCarterQuadSortedRow_eq_true (r₁ : Fin 48) :
    posCarterQuadSortedRow r₁ = true := by
  have hall : (List.finRange 48).all posCarterQuadSortedRow = true := by decide +kernel
  exact List.all_eq_true.mp hall r₁ (List.mem_finRange r₁)

private theorem posCarterQuadCheck_lt {r₁ r₂ r₃ : Fin 48} (h12 : r₁ < r₂) (h23 : r₂ < r₃) :
    posCarterQuadCheck r₁ r₂ r₃ = true := by
  have hrow := posCarterQuadSortedRow_eq_true r₁
  have h2 := List.all_eq_true.mp hrow r₂ (List.mem_finRange r₂)
  simp only [h12, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 r₃ (List.mem_finRange r₃)
  simpa only [h23, ↓reduceIte] using h3

private theorem f4Root4_eq_tuple (α : Fin 48) :
    f4Root4 α = (f4Root α 0, f4Root α 1, f4Root α 2, f4Root α 3) := by
  revert α; decide

private theorem candRoot4_f4Root4_eq (α : Fin 48) : candRoot4 (f4Root4 α) = α := by
  revert α; decide

private theorem f4Root4_bounds (α : Fin 48) :
    ¬(f4Root4 α).1 < -2 ∧ ¬2 < (f4Root4 α).1 ∧
      ¬(f4Root4 α).2.1 < -2 ∧ ¬2 < (f4Root4 α).2.1 ∧
      ¬(f4Root4 α).2.2.1 < -2 ∧ ¬2 < (f4Root4 α).2.2.1 ∧
      ¬(f4Root4 α).2.2.2 < -2 ∧ ¬2 < (f4Root4 α).2.2.2 := by
  revert α; decide

private def posQuadSum (r₁ r₂ r₃ r₄ : Fin 48) : ℤ :=
  carterIntQuadTerm f4PosStructureConstant r₁ r₂ r₃ r₄ +
    carterIntQuadTerm f4PosStructureConstant r₂ r₃ r₁ r₄ +
    carterIntQuadTerm f4PosStructureConstant r₃ r₁ r₂ r₄

private theorem carterIntQuadTerm_pos_swap_left (u v w z : Fin 48) :
    carterIntQuadTerm f4PosStructureConstant v u w z =
      -carterIntQuadTerm f4PosStructureConstant u v w z := by
  dsimp only [carterIntQuadTerm]
  rw [f4AddRoot_comm v u]
  cases f4AddRoot u v with
  | none => simp
  | some γ => rw [f4PosStructureConstant_skew u v]; ring

private theorem posQuadSum_cyc (r₁ r₂ r₃ r₄ : Fin 48) :
    posQuadSum r₂ r₃ r₁ r₄ = posQuadSum r₁ r₂ r₃ r₄ := by
  dsimp only [posQuadSum]; ring

private theorem posQuadSum_swap12 (r₁ r₂ r₃ r₄ : Fin 48) :
    posQuadSum r₂ r₁ r₃ r₄ = -posQuadSum r₁ r₂ r₃ r₄ := by
  dsimp only [posQuadSum]
  rw [carterIntQuadTerm_pos_swap_left r₁ r₂, carterIntQuadTerm_pos_swap_left r₃ r₁,
    carterIntQuadTerm_pos_swap_left r₂ r₃]
  ring

private theorem posQuadSum_eq_zero_of_lt {r₁ r₂ r₃ r₄ : Fin 48}
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hsum : f4Root r₁ + f4Root r₂ + f4Root r₃ + f4Root r₄ = 0)
    (hnopp : NoOppositePair r₁ r₂ r₃ r₄) :
    posQuadSum r₁ r₂ r₃ r₄ = 0 := by
  have hc := posCarterQuadCheck_lt h12 h23
  have h0 := congr_fun hsum 0; have h1 := congr_fun hsum 1
  have h2 := congr_fun hsum 2; have h3 := congr_fun hsum 3
  simp only [Pi.add_apply, Pi.zero_apply] at h0 h1 h2 h3
  have hx₀ : -(f4Root4 r₁).1 - (f4Root4 r₂).1 - (f4Root4 r₃).1 = (f4Root4 r₄).1 := by
    simp only [f4Root4_eq_tuple]; omega
  have hx₁ : -(f4Root4 r₁).2.1 - (f4Root4 r₂).2.1 - (f4Root4 r₃).2.1 = (f4Root4 r₄).2.1 := by
    simp only [f4Root4_eq_tuple]; omega
  have hx₂ : -(f4Root4 r₁).2.2.1 - (f4Root4 r₂).2.2.1 - (f4Root4 r₃).2.2.1 =
      (f4Root4 r₄).2.2.1 := by
    simp only [f4Root4_eq_tuple]; omega
  have hx₃ : -(f4Root4 r₁).2.2.2 - (f4Root4 r₂).2.2.2 - (f4Root4 r₃).2.2.2 =
      (f4Root4 r₄).2.2.2 := by
    simp only [f4Root4_eq_tuple]; omega
  rcases f4Root4_bounds r₄ with ⟨hb0l, hb0u, hb1l, hb1u, hb2l, hb2u, hb3l, hb3u⟩
  rcases hnopp with ⟨h12', h13', h14', h23', h24', h34'⟩
  rw [f4OppositeRootIndex_eq_shift] at h12' h13' h14' h23' h24' h34'
  dsimp only [posCarterQuadCheck] at hc
  have hnot_or {a : ℤ} (hl : ¬a < -2) (hu : ¬2 < a) : ¬((a < -2 || 2 < a) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨hl, hu⟩
  rw [beq_false_of_ne h12', beq_false_of_ne h13', beq_false_of_ne h23',
    Bool.false_or, Bool.false_or, ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp)),
    hx₀, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_or hb0l hb0u)),
    hx₁, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_or hb1l hb1u)),
    hx₂, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_or hb2l hb2u)),
    hx₃, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_or hb3l hb3u))] at hc
  have hr4 : candRoot4 ((f4Root4 r₄).1, (f4Root4 r₄).2.1, (f4Root4 r₄).2.2.1,
      (f4Root4 r₄).2.2.2) = r₄ := candRoot4_f4Root4_eq r₄
  have hneg4 : (f4Root4 r₄ == ((f4Root4 r₄).1, (f4Root4 r₄).2.1, (f4Root4 r₄).2.2.1,
      (f4Root4 r₄).2.2.2)) = true := by simp
  rw [hr4, hneg4, bne_iff_ne.mpr h14', bne_iff_ne.mpr h24', bne_iff_ne.mpr h34'] at hc
  simpa [posQuadSum, fastQuadTerm_eq] using hc

private theorem nopp_symm {a b : Fin 48} (h : a ≠ f4OppositeRootIndex b) :
    b ≠ f4OppositeRootIndex a := by
  intro hba; apply h
  rw [← f4Root_eq_neg_iff_opposite, add_comm, f4Root_eq_neg_iff_opposite]
  exact hba

private theorem posQuadSum_eq_zero (r₁ r₂ r₃ r₄ : Fin 48)
    (hsum : f4Root r₁ + f4Root r₂ + f4Root r₃ + f4Root r₄ = 0)
    (hnopp : NoOppositePair r₁ r₂ r₃ r₄) :
    posQuadSum r₁ r₂ r₃ r₄ = 0 := by
  have noEq : ∀ a b c : Fin 48,
      (a = b ∨ a = c ∨ b = c) → posQuadSum a b c r₄ = 0 := by
    rintro a b c (rfl | rfl | rfl)
    · have h := posQuadSum_swap12 a a c r₄; omega
    · have h1 := posQuadSum_cyc a a b r₄
      have h2 := posQuadSum_swap12 a a b r₄
      omega
    · have h1 := posQuadSum_cyc a b b r₄
      have h2 := posQuadSum_swap12 b b a r₄
      omega
  rcases hnopp with ⟨h12', h13', h14', h23', h24', h34'⟩
  have h21' := nopp_symm h12'
  have h31' := nopp_symm h13'
  have h32' := nopp_symm h23'
  rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
  · rcases lt_trichotomy r₂ r₃ with h23 | rfl | h32
    · exact posQuadSum_eq_zero_of_lt h12 h23 hsum ⟨h12', h13', h14', h23', h24', h34'⟩
    · exact noEq _ _ _ (Or.inr (Or.inr rfl))
    · rcases lt_trichotomy r₁ r₃ with h13 | rfl | h31
      · rw [← neg_eq_zero, ← posQuadSum_cyc r₁ r₂ r₃ r₄, ← posQuadSum_swap12 r₂ r₃ r₁ r₄,
          posQuadSum_cyc r₁ r₃ r₂ r₄]
        exact posQuadSum_eq_zero_of_lt h13 h32 (by rw [← hsum]; abel)
          ⟨h13', h12', h14', h32', h34', h24'⟩
      · exact noEq _ _ _ (Or.inr (Or.inl rfl))
      · rw [posQuadSum_cyc r₃ r₁ r₂ r₄]
        exact posQuadSum_eq_zero_of_lt h31 h12 (by rw [← hsum]; abel)
          ⟨h31', h32', h34', h12', h14', h24'⟩
  · exact noEq _ _ _ (Or.inl rfl)
  · rcases lt_trichotomy r₂ r₃ with h23 | rfl | h32
    · rcases lt_trichotomy r₁ r₃ with h13 | rfl | h31
      · rw [← neg_eq_zero, ← posQuadSum_swap12 r₁ r₂ r₃ r₄]
        exact posQuadSum_eq_zero_of_lt h21 h13 (by rw [← hsum]; abel)
          ⟨h21', h23', h24', h13', h14', h34'⟩
      · exact noEq _ _ _ (Or.inr (Or.inl rfl))
      · rw [← posQuadSum_cyc r₁ r₂ r₃ r₄]
        exact posQuadSum_eq_zero_of_lt h23 h31 (by rw [← hsum]; abel)
          ⟨h23', h21', h24', h31', h34', h14'⟩
    · exact noEq _ _ _ (Or.inr (Or.inr rfl))
    · rw [← neg_eq_zero, ← posQuadSum_cyc r₁ r₂ r₃ r₄, ← posQuadSum_swap12 r₂ r₃ r₁ r₄]
      exact posQuadSum_eq_zero_of_lt h32 h21 (by rw [← hsum]; abel)
        ⟨h32', h31', h34', h21', h24', h14'⟩

/-- For every choice of extraspecial signs `s`, `f4StructureConstant s` satisfies Carter's four
relations (`IsCarterF4System`). -/
theorem isCarterF4System_f4StructureConstant (s : ExtraspecialSigns) :
    IsCarterF4System (f4StructureConstant s) where
  eq_zero_of_add_none := f4StructureConstant_eq_zero_of_add_none s
  skew := f4StructureConstant_skew s
  cyclic_length r₁ r₂ r₃ hsum := by
    have hγ : f4AddRoot r₁ r₂ = some (f4OppositeRootIndex r₃) := by
      rw [f4AddRoot_eq_some_iff, f4Root_opposite_eq_neg]
      ext m; have hm := congr_fun hsum m; simp at hm ⊢; omega
    have hγ' : f4AddRoot r₂ r₃ = some (f4OppositeRootIndex r₁) := by
      rw [f4AddRoot_eq_some_iff, f4Root_opposite_eq_neg]
      ext m; have hm := congr_fun hsum m; simp at hm ⊢; omega
    have hc := posCarterCyclicCheck_eq_true r₁ r₂
    have hopp3 : f4OppositeRootIndex r₃ + 24 = r₃ := by
      rw [← f4OppositeRootIndex_eq_shift, f4OppositeRootIndex_f4OppositeRootIndex]
    simp only [posCarterCyclicCheck, hγ, hopp3, ← f4Length_eq_f4LenFast,
      ← f4PosStructureConstant_eq_fast, beq_iff_eq] at hc
    rw [f4StructureConstant_of_add_some s hγ, f4StructureConstant_of_add_some s hγ',
      ExtraspecialSigns.rootSign_opposite, ExtraspecialSigns.rootSign_opposite]
    linear_combination (s.rootSign r₁ : ℤ) * (s.rootSign r₂ : ℤ) * (s.rootSign r₃ : ℤ) * hc
  mul_opposite r₁ r₂ γ hγ := by
    rw [f4StructureConstant_opposite]
    have habs := abs_f4StructureConstant_of_add_some s hγ
    have hsq : (f4StructureConstant s r₁ r₂) ^ 2 =
        (f4SimplyConnectedRootDatum.chainBotCoeff r₁ r₂ + 1 : ℤ) ^ 2 := by
      rw [← sq_abs, habs]
    linear_combination -hsq
  jacobi_quad r₁ r₂ r₃ r₄ hsum hnopp := by
    suffices hint : carterIntQuadTerm (f4StructureConstant s) r₁ r₂ r₃ r₄ +
        carterIntQuadTerm (f4StructureConstant s) r₂ r₃ r₁ r₄ +
        carterIntQuadTerm (f4StructureConstant s) r₃ r₁ r₂ r₄ = 0 by
      have hcast := congr_arg (Int.cast (R := ℝ)) hint
      rw [Int.cast_zero, Int.cast_add, Int.cast_add,
        ← two_mul_carterQuadTerm_eq_intCast (f4StructureConstant_eq_zero_of_add_none s),
        ← two_mul_carterQuadTerm_eq_intCast (f4StructureConstant_eq_zero_of_add_none s),
        ← two_mul_carterQuadTerm_eq_intCast (f4StructureConstant_eq_zero_of_add_none s)] at hcast
      linarith
    have hscale (u v w z : Fin 48) (huvwz : f4Root u + f4Root v + f4Root w + f4Root z = 0) :
        carterIntQuadTerm (f4StructureConstant s) u v w z =
          (s.rootSign u : ℤ) * (s.rootSign v : ℤ) * (s.rootSign w : ℤ) * (s.rootSign z : ℤ) *
            carterIntQuadTerm f4PosStructureConstant u v w z := by
      dsimp only [carterIntQuadTerm]
      cases huv : f4AddRoot u v with
      | none => simp
      | some γ =>
        have hwz : f4AddRoot w z = some (f4OppositeRootIndex γ) := by
          have h1 := (f4AddRoot_eq_some_iff u v γ).mp huv
          rw [f4AddRoot_eq_some_iff, f4Root_opposite_eq_neg, h1]
          ext m; have hm := congr_fun huvwz m; simp at hm ⊢; omega
        rw [f4StructureConstant_of_add_some s huv, f4StructureConstant_of_add_some s hwz,
          ExtraspecialSigns.rootSign_opposite]
        have hsq := s.val_rootSign_mul_self γ
        linear_combination (s.rootSign u : ℤ) * (s.rootSign v : ℤ) * (s.rootSign w : ℤ) *
          (s.rootSign z : ℤ) * (3 - f4Length γ) * f4PosStructureConstant u v *
          f4PosStructureConstant w z * hsq
    rw [hscale r₁ r₂ r₃ r₄ hsum, hscale r₂ r₃ r₁ r₄ (by rw [← hsum]; abel),
      hscale r₃ r₁ r₂ r₄ (by rw [← hsum]; abel)]
    have hpos := posQuadSum_eq_zero r₁ r₂ r₃ r₄ hsum hnopp
    dsimp only [posQuadSum] at hpos
    linear_combination (s.rootSign r₁ : ℤ) * (s.rootSign r₂ : ℤ) * (s.rootSign r₃ : ℤ) *
      (s.rootSign r₄ : ℤ) * hpos

/-! ### 2. The 116 Derivation Formulas, Diagram DAG, Step Erratum, and Uniqueness -/

/-- Descriptor of each of the 116 numbered derivation steps: either a three-root cyclic step
`.tri r₁ r₂ r₃ unscaled` ($r_1 + r_2 + r_3 = 0$) or a four-root Jacobi step
`.quad r₁ r₂ r₃ r₄ solveThirdFourth` ($r_1 + r_2 + r_3 + r_4 = 0$). -/
inductive F4DerivationStep where
  /-- Three-root cyclic ratio step; `unscaled = true` when the step displays $N_{r_i,r_j}$ directly
  without division by $(r_k, r_k)$. -/
  | tri (r₁ r₂ r₃ : Fin 48) (unscaled : Bool)
  /-- Four-root Jacobi step; `solveThirdFourth = true` when solving for $N_{r_3,r_4}$ rather than
  $N_{r_1,r_2}$. -/
  | quad (r₁ r₂ r₃ r₄ : Fin 48) (solveThirdFourth : Bool)
  deriving DecidableEq, Repr

/-- Complete table of the 116 derivation steps (`0..115`). -/
def f4DerivationStep (k : Fin 116) : F4DerivationStep :=
  match k.1 with
  | 0 => .tri 3 2 28 true       | 1 => .tri 2 1 29 false      | 2 => .tri 3 5 30 true
  | 3 => .tri 2 5 31 false      | 4 => .tri 3 7 32 false      | 5 => .tri 3 8 33 false
  | 6 => .quad 3 2 1 30 true    | 7 => .tri 4 1 30 false      | 8 => .quad 4 5 31 27 false
  | 9 => .tri 4 5 32 true       | 10 => .quad 2 6 29 28 false | 11 => .tri 2 6 32 true
  | 12 => .quad 4 6 32 27 false | 13 => .tri 4 6 33 false     | 14 => .tri 3 11 36 true
  | 15 => .tri 3 13 38 false    | 16 => .tri 3 14 39 false    | 17 => .tri 3 16 41 false
  | 18 => .tri 3 17 42 false    | 19 => .tri 3 19 44 true     | 20 => .tri 2 10 35 false
  | 21 => .tri 2 11 37 false    | 22 => .tri 2 17 43 true     | 23 => .tri 2 20 45 false
  | 24 => .tri 1 0 34 true      | 25 => .tri 1 13 40 true     | 26 => .tri 1 21 46 true
  | 27 => .tri 0 22 47 true     | 28 => .quad 2 3 10 36 true  | 29 => .tri 10 36 4 false
  | 30 => .quad 4 11 27 37 false | 31 => .tri 4 11 38 true    | 32 => .quad 2 12 27 37 false
  | 33 => .tri 2 12 38 true     | 34 => .quad 4 16 26 41 false | 35 => .tri 4 16 43 false
  | 36 => .quad 4 17 27 43 false | 37 => .tri 4 17 44 true    | 38 => .quad 4 19 26 44 false
  | 39 => .tri 4 19 45 false    | 40 => .quad 5 0 26 34 false | 41 => .tri 5 0 35 false
  | 42 => .quad 5 11 25 37 false | 43 => .tri 5 11 40 false   | 44 => .quad 1 14 27 40 false
  | 45 => .tri 1 14 41 false    | 46 => .quad 5 20 25 45 false | 47 => .tri 5 20 46 false
  | 48 => .quad 10 21 24 46 false | 49 => .tri 10 21 47 true  | 50 => .quad 6 0 27 35 false
  | 51 => .tri 6 0 36 false     | 52 => .quad 4 12 27 38 false | 53 => .tri 4 12 39 false
  | 54 => .quad 1 15 27 41 false | 55 => .tri 1 15 42 true    | 56 => .quad 5 12 27 40 false
  | 57 => .tri 5 12 41 true     | 58 => .quad 6 11 27 40 false | 59 => .tri 6 11 41 true
  | 60 => .quad 6 12 27 41 false | 61 => .tri 6 12 42 false   | 62 => .quad 6 13 26 41 false
  | 63 => .tri 6 13 43 false    | 64 => .quad 5 14 26 41 false | 65 => .tri 5 14 43 true
  | 66 => .quad 5 15 27 43 false | 67 => .tri 5 15 44 false   | 68 => .quad 6 14 27 43 false
  | 69 => .tri 6 14 44 true     | 70 => .quad 6 19 25 45 false | 71 => .tri 6 19 46 false
  | 72 => .quad 7 0 26 35 false | 73 => .tri 7 0 37 true      | 74 => .quad 7 10 25 37 false
  | 75 => .tri 7 10 40 true     | 76 => .quad 7 12 26 41 false | 77 => .tri 7 12 43 false
  | 78 => .quad 7 15 26 44 false | 79 => .tri 7 15 45 true    | 80 => .quad 7 18 25 45 false
  | 81 => .tri 7 18 46 true     | 82 => .quad 8 0 27 37 false | 83 => .tri 8 0 38 false
  | 84 => .quad 8 10 27 40 false | 85 => .tri 8 10 41 false   | 86 => .quad 8 11 26 41 false
  | 87 => .tri 8 11 43 true     | 88 => .quad 8 12 27 43 false | 89 => .tri 8 12 44 true
  | 90 => .quad 8 14 26 44 false | 91 => .tri 8 14 45 false   | 92 => .quad 8 17 25 45 false
  | 93 => .tri 8 17 46 false    | 94 => .quad 9 0 27 38 false | 95 => .tri 9 0 39 true
  | 96 => .quad 9 10 27 41 false | 97 => .tri 9 10 42 true    | 98 => .quad 9 11 27 43 false
  | 99 => .tri 9 11 44 false    | 100 => .quad 9 13 26 44 false | 101 => .tri 9 13 45 true
  | 102 => .quad 9 16 25 45 false | 103 => .tri 9 16 46 true  | 104 => .quad 11 20 24 46 false
  | 105 => .tri 11 20 47 false  | 106 => .quad 12 19 24 46 false | 107 => .tri 12 19 47 false
  | 108 => .quad 13 18 24 46 false | 109 => .tri 13 18 47 true | 110 => .quad 14 17 24 46 false
  | 111 => .tri 14 17 47 false  | 112 => .quad 15 16 24 46 false | 113 => .tri 15 16 47 true
  | 114 => .quad 2 18 30 38 false | _ => .tri 2 18 44 false

/-- Signed integer prefactor and 20-bit extraspecial parity mask evaluated by each of the 116
derivation steps (`0..115`). -/
def f4StepSpec (k : Fin 116) : ℤ × BitVec 20 :=
  match k.1 with
  | 0 => (1, 0x1#20)          | 1 => (1, 0x400#20)        | 2 => (1, 0x2#20)
  | 3 => (1, 0x800#20)        | 4 => (1, 0x4#20)          | 5 => (1, 0x8#20)
  | 6 => (1, 0x403#20)        | 7 => (1, 0x403#20)        | 8 => (1, 0x805#20)
  | 9 => (1, 0x805#20)        | 10 => (1, 0x806#20)       | 11 => (1, 0x806#20)
  | 12 => (2, 0x80f#20)       | 13 => (1, 0x80f#20)       | 14 => (1, 0x10#20)
  | 15 => (1, 0x20#20)        | 16 => (1, 0x40#20)        | 17 => (1, 0x80#20)
  | 18 => (1, 0x100#20)       | 19 => (1, 0x200#20)       | 20 => (1, 0x1000#20)
  | 21 => (1, 0x2000#20)      | 22 => (1, 0x4000#20)      | 23 => (1, 0x8000#20)
  | 24 => (1, 0x10000#20)     | 25 => (1, 0x20000#20)     | 26 => (1, 0x40000#20)
  | 27 => (1, 0x80000#20)     | 28 => (1, 0x1011#20)      | 29 => (1, 0x1011#20)
  | 30 => (1, 0x2021#20)      | 31 => (1, 0x2021#20)      | 32 => (1, 0x2030#20)
  | 33 => (1, 0x2030#20)      | 34 => (-1, 0x4081#20)     | 35 => (-1, 0x4081#20)
  | 36 => (-1, 0x4201#20)     | 37 => (-1, 0x4201#20)     | 38 => (-2, 0x8201#20)
  | 39 => (-1, 0x8201#20)     | 40 => (1, 0x11400#20)     | 41 => (1, 0x11400#20)
  | 42 => (-2, 0x22400#20)    | 43 => (-1, 0x22400#20)    | 44 => (1, 0x200a0#20)
  | 45 => (1, 0x200a0#20)     | 46 => (-2, 0x48400#20)    | 47 => (-1, 0x48400#20)
  | 48 => (-1, 0xd0000#20)    | 49 => (-1, 0xd0000#20)    | 50 => (1, 0x11412#20)
  | 51 => (1, 0x11412#20)     | 52 => (2, 0x2071#20)      | 53 => (1, 0x2071#20)
  | 54 => (1, 0x201e0#20)     | 55 => (1, 0x201e0#20)     | 56 => (-1, 0x22490#20)
  | 57 => (-1, 0x22490#20)    | 58 => (-1, 0x22482#20)    | 59 => (-1, 0x22482#20)
  | 60 => (-2, 0x22592#20)    | 61 => (-1, 0x22592#20)    | 62 => (-1, 0x24482#20)
  | 63 => (-1, 0x24482#20)    | 64 => (1, 0x244a0#20)     | 65 => (1, 0x244a0#20)
  | 66 => (1, 0x246e0#20)     | 67 => (1, 0x246e0#20)     | 68 => (-1, 0x246a2#20)
  | 69 => (-1, 0x246a2#20)    | 70 => (2, 0x48602#20)     | 71 => (1, 0x48602#20)
  | 72 => (1, 0x13c00#20)     | 73 => (1, 0x13c00#20)     | 74 => (1, 0x23c00#20)
  | 75 => (1, 0x23c00#20)     | 76 => (-1, 0x26c90#20)    | 77 => (-1, 0x26c90#20)
  | 78 => (1, 0x2cee0#20)     | 79 => (1, 0x2cee0#20)     | 80 => (1, 0x4cf00#20)
  | 81 => (1, 0x4cf00#20)     | 82 => (1, 0x13c24#20)     | 83 => (1, 0x13c24#20)
  | 84 => (1, 0x23c84#20)     | 85 => (1, 0x23c84#20)     | 86 => (1, 0x26c84#20)
  | 87 => (1, 0x26c84#20)     | 88 => (-1, 0x26e94#20)    | 89 => (-1, 0x26e94#20)
  | 90 => (-2, 0x2cea4#20)    | 91 => (-1, 0x2cea4#20)    | 92 => (-2, 0x4ce04#20)
  | 93 => (-1, 0x4ce04#20)    | 94 => (1, 0x13c6c#20)     | 95 => (1, 0x13c6c#20)
  | 96 => (1, 0x23d8c#20)     | 97 => (1, 0x23d8c#20)     | 98 => (1, 0x26e8c#20)
  | 99 => (1, 0x26e8c#20)     | 100 => (1, 0x2ce8c#20)    | 101 => (1, 0x2ce8c#20)
  | 102 => (1, 0x4ce8c#20)    | 103 => (1, 0x4ce8c#20)    | 104 => (2, 0xd9000#20)
  | 105 => (1, 0xd9000#20)    | 106 => (-2, 0xd9210#20)   | 107 => (-1, 0xd9210#20)
  | 108 => (-1, 0xdf300#20)   | 109 => (-1, 0xdf300#20)   | 110 => (2, 0xdf220#20)
  | 111 => (1, 0xdf220#20)    | 112 => (-1, 0xdf2e0#20)   | 113 => (-1, 0xdf2e0#20)
  | 114 => (1, 0x4300#20)     | _ => (1, 0x4300#20)

/-- Exact formula-citation dependency list for each of the 116 steps (`0..115`); the twenty
extraspecial base steps have empty dependency list `[]`. -/
def f4StepDeps (k : Fin 116) : List (Fin 116) :=
  match k.1 with
  | 6 => [2]                | 7 => [6]                | 8 => [0, 3]             | 9 => [8]
  | 10 => [0, 1, 2, 7, 8]   | 11 => [10]              | 12 => [0, 2, 9, 11]     | 13 => [12]
  | 28 => [14]              | 29 => [28]              | 30 => [0, 21]           | 31 => [30]
  | 32 => [14, 21]          | 33 => [32]              | 34 => [0, 17]           | 35 => [34]
  | 36 => [0, 17, 22, 35]   | 37 => [36]              | 38 => [0, 19, 22, 37]   | 39 => [38]
  | 40 => [1, 24]           | 41 => [40]              | 42 => [1, 21]           | 43 => [42]
  | 44 => [15, 25]          | 45 => [44]              | 46 => [1, 23]           | 47 => [46]
  | 48 => [24, 26]          | 49 => [48]              | 50 => [2, 41]           | 51 => [50]
  | 52 => [0, 14, 31, 33]   | 53 => [52]              | 54 => [16, 45]          | 55 => [54]
  | 56 => [14, 43]          | 57 => [56]              | 58 => [2, 43]           | 59 => [58]
  | 60 => [2, 14, 57, 59]   | 61 => [60]              | 62 => [21, 59]          | 63 => [62]
  | 64 => [1, 33, 45, 57]   | 65 => [64]              | 66 => [16, 65]          | 67 => [66]
  | 68 => [2, 15, 63, 65]   | 69 => [68]              | 70 => [6, 39]           | 71 => [70]
  | 72 => [3, 41]           | 73 => [72]              | 74 => [24, 73]          | 75 => [74]
  | 76 => [3, 57]           | 77 => [76]              | 78 => [3, 67]           | 79 => [78]
  | 80 => [55, 79]          | 81 => [80]              | 82 => [4, 73]           | 83 => [82]
  | 84 => [4, 75]           | 85 => [84]              | 86 => [11, 20, 59, 85]  | 87 => [86]
  | 88 => [4, 14, 77, 87]   | 89 => [88]              | 90 => [11, 33, 69, 89]  | 91 => [90]
  | 92 => [45, 91]          | 93 => [92]              | 94 => [5, 83]           | 95 => [94]
  | 96 => [5, 85]           | 97 => [96]              | 98 => [5, 87]           | 99 => [98]
  | 100 => [21, 99]         | 101 => [100]            | 102 => [25, 101]        | 103 => [102]
  | 104 => [41, 47]         | 105 => [104]            | 106 => [51, 71]         | 107 => [106]
  | 108 => [73, 81]         | 109 => [108]            | 110 => [83, 93]         | 111 => [110]
  | 112 => [95, 103]        | 113 => [112]            | 114 => [33, 61, 68]     | 115 => [114]
  | _ => []

/-- Directed edges literally printed in the six dependency diagrams (`0..5`, zero-indexed step
numbers `0..115`). -/
def f4PictureEdges (p : Fin 6) : List (Fin 116 × Fin 116) :=
  match p.1 with
  | 0 =>
    [(21, 42), (42, 43), (43, 58), (58, 59), (59, 60), (60, 61), (61, 114), (15, 68),
     (14, 52), (1, 42), (2, 58), (14, 60), (57, 60), (2, 60), (33, 114), (52, 33), (52, 53),
     (14, 56), (56, 57), (21, 32), (32, 33), (31, 52), (0, 52), (43, 56), (14, 32), (21, 30),
     (30, 31), (0, 30), (33, 64), (65, 68), (68, 114), (2, 68), (57, 64), (64, 65), (1, 64),
     (63, 68), (21, 62), (45, 64), (62, 63), (59, 62), (25, 44), (44, 45), (44, 44)]
  | 1 =>
    [(40, 41), (41, 72), (72, 73), (73, 74), (74, 75), (24, 74), (24, 40), (1, 42), (1, 40),
     (3, 72), (75, 84), (21, 42), (42, 43), (43, 58), (4, 84), (84, 85), (5, 96), (2, 58),
     (58, 59), (59, 86), (85, 96), (85, 86), (96, 97), (0, 12), (86, 87), (87, 98), (98, 99),
     (99, 100), (100, 101), (101, 102), (102, 103), (103, 112), (2, 12), (9, 12), (11, 86),
     (11, 12), (20, 86), (5, 98), (21, 100), (112, 113), (25, 102), (0, 8), (8, 9), (8, 10),
     (10, 11), (2, 10), (95, 112), (3, 8), (7, 10), (0, 10), (1, 10), (4, 82), (94, 95),
     (5, 94), (2, 6), (6, 7), (73, 82), (82, 83), (83, 94)]
  | 2 =>
    [(1, 42), (42, 43), (14, 56), (3, 76), (25, 44), (21, 42), (43, 56), (56, 57), (76, 77),
     (15, 44), (44, 45), (45, 64), (57, 76), (57, 64), (77, 88), (21, 32), (32, 33), (33, 64),
     (64, 65), (14, 88), (88, 89), (87, 88), (25, 45), (2, 58), (14, 32), (1, 64), (65, 68),
     (4, 88), (89, 90), (45, 92), (43, 58), (58, 59), (59, 62), (62, 63), (63, 68), (68, 69),
     (69, 90), (90, 91), (91, 92), (92, 93), (93, 110), (21, 62), (2, 68), (15, 68), (33, 90),
     (11, 90), (110, 111), (15, 32), (1, 40), (3, 72), (83, 110), (24, 40), (40, 41),
     (41, 72), (72, 73), (73, 82), (82, 83), (4, 82)]
  | 3 =>
    [(21, 42), (14, 56), (45, 64), (16, 66), (15, 44), (44, 45), (25, 44), (1, 42), (42, 43),
     (43, 56), (56, 57), (57, 64), (64, 65), (65, 66), (66, 67), (67, 78), (78, 79), (3, 78),
     (14, 32), (32, 33), (33, 64), (1, 64), (79, 80), (21, 32), (55, 80), (80, 81), (81, 108),
     (45, 54), (54, 55), (16, 54), (108, 109), (24, 40), (40, 41), (41, 72), (72, 73),
     (73, 108), (1, 40), (3, 72)]
  | 4 =>
    [(2, 6), (6, 70), (70, 71), (71, 106), (106, 107), (51, 106), (39, 70), (2, 50), (50, 51),
     (0, 38), (38, 39), (19, 38), (41, 50), (37, 38), (22, 38), (1, 40), (40, 41), (17, 36),
     (36, 37), (0, 36), (24, 40), (22, 36), (35, 36), (17, 34), (34, 35), (0, 34)]
  | _ =>
    [(48, 49), (26, 48), (24, 48), (28, 29), (14, 28), (1, 46), (46, 47), (47, 104), (23, 46),
     (104, 105), (41, 104), (40, 41), (1, 40), (24, 40)]

/-- Repaired directed edges of the six dependency diagrams after correcting `(52, 33) ↦ (33, 52)`
and `(44, 44) ↦ (15, 44)` in the first diagram and `(25, 45) ↦ (25, 44)` and `(15, 32) ↦ (14, 32)`
in the third diagram. -/
def f4RepairedPictureEdges (p : Fin 6) : List (Fin 116 × Fin 116) :=
  (f4PictureEdges p).map fun e ↦
    if p = 0 ∧ e = (52, 33) then (33, 52)
    else if p = 0 ∧ e = (44, 44) then (15, 44)
    else if p = 2 ∧ e = (25, 45) then (25, 44)
    else if p = 2 ∧ e = (15, 32) then (14, 32)
    else e

private theorem f4StepDeps_lt_bool (i : Fin 116) :
    (f4StepDeps i).all (fun j ↦ decide (j < i)) = true := by
  revert i; decide

/-- Every formula dependency in `f4StepDeps` strictly precedes the target step (`j < i`), proving
that the numbering `0..115` is a topological ordering of the derivation DAG. -/
theorem f4StepDeps_lt {i j : Fin 116} (hj : j ∈ f4StepDeps i) : j < i :=
  of_decide_eq_true (List.all_eq_true.mp (f4StepDeps_lt_bool i) j hj)

/-- The twenty base steps with `f4StepDeps i = []` correspond bijectively to the twenty
extraspecial root pairs. -/
theorem card_filter_f4StepDeps_isEmpty :
    ((List.finRange 116).filter (fun i ↦ (f4StepDeps i).isEmpty)).length = 20 := by decide

/-- The literal first diagram contains the self-loop `(44, 44)` and reversed edge `(52, 33)`, and
the literal third diagram contains `(25, 45)` and `(15, 32)`, none of which belong to
`f4StepDeps`. -/
theorem f4PictureEdges_discrepancies :
    ((44 : Fin 116), (44 : Fin 116)) ∈ f4PictureEdges 0 ∧
      ((52 : Fin 116), (33 : Fin 116)) ∈ f4PictureEdges 0 ∧
      ((25 : Fin 116), (45 : Fin 116)) ∈ f4PictureEdges 2 ∧
      ((15 : Fin 116), (32 : Fin 116)) ∈ f4PictureEdges 2 ∧
      (44 : Fin 116) ∉ f4StepDeps 44 ∧ (52 : Fin 116) ∉ f4StepDeps 33 ∧
      (25 : Fin 116) ∉ f4StepDeps 45 ∧ (15 : Fin 116) ∉ f4StepDeps 32 := by
  simp [f4PictureEdges, f4StepDeps]

private theorem f4RepairedPictureEdges_valid_bool (p : Fin 6) :
    (f4RepairedPictureEdges p).all (fun e ↦ decide (e.1 ∈ f4StepDeps e.2 ∧ e.1 < e.2)) = true := by
  revert p; decide

/-- Every directed edge `(u, v)` in all six repaired diagrams belongs to `f4StepDeps v` and
satisfies `u < v`. -/
theorem f4RepairedPictureEdges_mem_deps_and_lt {p : Fin 6} {u v : Fin 116}
    (h : (u, v) ∈ f4RepairedPictureEdges p) : u ∈ f4StepDeps v ∧ u < v :=
  of_decide_eq_true (List.all_eq_true.mp (f4RepairedPictureEdges_valid_bool p) (u, v) h)

private def edgeInAnyRepairedPic (u v : Fin 116) : Bool :=
  (List.finRange 6).any fun p ↦
    (f4RepairedPictureEdges p).any fun e ↦ e.1 == u && e.2 == v

private theorem deps_sub_repaired_bool :
    (List.finRange 116).all (fun v ↦
      (f4StepDeps v).all (fun u ↦
        edgeInAnyRepairedPic u v || (u == 12 && v == 13) || (u == 114 && v == 115))) = true := by
  decide

/-- `u ∈ f4StepDeps v` holds if and only if `(u, v)` occurs in one of the six repaired diagrams or
is one of the two terminal three-root steps `(12, 13)` and `(114, 115)`. -/
theorem mem_f4StepDeps_iff_repairedPictureEdges (u v : Fin 116) :
    u ∈ f4StepDeps v ↔
      (∃ p : Fin 6, (u, v) ∈ f4RepairedPictureEdges p) ∨
        (u, v) = (12, 13) ∨ (u, v) = (114, 115) := by
  constructor
  · intro hu
    have hv := List.all_eq_true.mp deps_sub_repaired_bool v (List.mem_finRange v)
    have h := List.all_eq_true.mp hv u hu
    simp only [edgeInAnyRepairedPic, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.any_eq_true, List.mem_finRange, true_and, Prod.mk.injEq] at h ⊢
    rcases h with ((⟨p, ⟨a, b⟩, he, rfl, rfl⟩ | h12) | h114)
    · exact Or.inl ⟨p, he⟩
    · exact Or.inr (Or.inl h12)
    · exact Or.inr (Or.inr h114)
  · rintro (⟨p, hp⟩ | h12 | h114)
    · exact (f4RepairedPictureEdges_mem_deps_and_lt hp).1
    · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩; decide
    · rcases Prod.mk.inj h114 with ⟨rfl, rfl⟩; decide

/-- The first printed subscript vector $a + 2b + 4c + 2b = a + 4b + 4c$ in the fiftieth derivation
step is not a root of $F_4$. -/
theorem step050_printedFirstSubscript_notMem_f4EuclideanRoots :
    f4FundA + (2 : ℝ) • f4FundB + (4 : ℝ) • f4FundC + (2 : ℝ) • f4FundB ∉
      f4EuclideanRoots := by
  set v : EuclideanSpace ℝ (Fin 4) :=
    f4FundA + (2 : ℝ) • f4FundB + (4 : ℝ) • f4FundC + (2 : ℝ) • f4FundB
  have hnorm : ⟪v, v⟫ = 10 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v, f4FundA_def, f4FundB_def, f4FundC_def]; norm_num
  intro hv
  rcases inner_self_eq_one_or_two_of_mem_f4EuclideanRoots hv with h1 | h2 <;> linarith

/-- The second printed subscript vector $-2a - 3b - 4c - 2b = -2a - 5b - 4c$ in the fiftieth
derivation step is not a root of $F_4$. -/
theorem step050_printedSecondSubscript_notMem_f4EuclideanRoots :
    (-2 : ℝ) • f4FundA - (3 : ℝ) • f4FundB - (4 : ℝ) • f4FundC - (2 : ℝ) • f4FundB ∉
      f4EuclideanRoots := by
  set v : EuclideanSpace ℝ (Fin 4) :=
    (-2 : ℝ) • f4FundA - (3 : ℝ) • f4FundB - (4 : ℝ) • f4FundC - (2 : ℝ) • f4FundB
  have hnorm : ⟪v, v⟫ = 14 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v, f4FundA_def, f4FundB_def, f4FundC_def]; norm_num
  intro hv
  rcases inner_self_eq_one_or_two_of_mem_f4EuclideanRoots hv with h1 | h2 <;> linarith

/-- Repaired cyclic identity for $(a+b) + (a+2b+4c+2d) + (-2a-3b-4c-2d) = 0$: all three cyclic
structure constants equal $-\gamma_1 \gamma_3 \alpha_1$. -/
theorem step050_repaired_identity (s : ExtraspecialSigns) :
    let r₁ := f4LexEquiv (Fin.castAdd 24 10)
    let r₂ := f4LexEquiv (Fin.castAdd 24 21)
    let r₃ := f4LexEquiv (Fin.addNat 23 24)
    f4StructureConstant s r₁ r₂ = -((s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) ∧
      f4StructureConstant s r₂ r₃ = -((s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) ∧
      f4StructureConstant s r₃ r₁ = -((s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) := by
  have hval (α β : Fin 48) (hpos : f4PosStructureConstant α β = -1)
      (hmask : (List.finRange 20).filter (fun m ↦ (coboundaryMask α β).getLsbD m.1) =
        [16, 18, 19]) :
      f4StructureConstant s α β = -((s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) := by
    rw [f4StructureConstant_eq_evalMask, ExtraspecialSigns.evalMask_eq_evalList, hpos, hmask]
    simp only [ExtraspecialSigns.evalList_cons, ExtraspecialSigns.evalList_nil, mul_one,
      Units.val_mul]
    change (((s.γ₁ : ℤ) * ((s.γ₃ : ℤ) * (s.α₁ : ℤ))) * (-1)) = _
    ring
  exact ⟨hval _ _ (by decide) (by decide), hval _ _ (by decide) (by decide),
    hval _ _ (by decide) (by decide)⟩

/-- Equation asserted at derivation step `k : Fin 116` for an integer structure-constant table `N`
and extraspecial sign choice `s`. -/
def f4StepEquation (N : Fin 48 → Fin 48 → ℤ) (s : ExtraspecialSigns) (k : Fin 116) : Prop :=
  let (c, m) := f4StepSpec k
  let val : ℤ := c * (s.evalMask m : ℤ)
  match f4DerivationStep k with
  | .tri r₁ r₂ r₃ true =>
    N r₁ r₂ = val ∧ N r₂ r₃ = val ∧ N r₃ r₁ = val
  | .tri r₁ r₂ r₃ false =>
    N r₁ r₂ = f4Length r₃ * val ∧ N r₂ r₃ = f4Length r₁ * val ∧ N r₃ r₁ = f4Length r₂ * val
  | .quad r₁ r₂ _ _ false => N r₁ r₂ = val
  | .quad _ _ r₃ r₄ true => N r₃ r₄ = val

private def stepSpecValidBool (k : Fin 116) : Bool :=
  let c := (f4StepSpec k).1
  let m := (f4StepSpec k).2
  match f4DerivationStep k with
  | .tri r₁ r₂ r₃ true =>
    f4PosStructureConstant r₁ r₂ == c && coboundaryMask r₁ r₂ == m &&
    f4PosStructureConstant r₂ r₃ == c && coboundaryMask r₂ r₃ == m &&
    f4PosStructureConstant r₃ r₁ == c && coboundaryMask r₃ r₁ == m
  | .tri r₁ r₂ r₃ false =>
    f4PosStructureConstant r₁ r₂ == f4LenFast r₃ * c && coboundaryMask r₁ r₂ == m &&
    f4PosStructureConstant r₂ r₃ == f4LenFast r₁ * c && coboundaryMask r₂ r₃ == m &&
    f4PosStructureConstant r₃ r₁ == f4LenFast r₂ * c && coboundaryMask r₃ r₁ == m
  | .quad r₁ r₂ _ _ false =>
    f4PosStructureConstant r₁ r₂ == c && coboundaryMask r₁ r₂ == m
  | .quad _ _ r₃ r₄ true =>
    f4PosStructureConstant r₃ r₄ == c && coboundaryMask r₃ r₄ == m

private theorem stepSpecValidBool_eq_true (k : Fin 116) : stepSpecValidBool k = true := by
  fin_cases k <;> decide

/-- `f4StructureConstant s` satisfies all 116 derivation equations for every
`s : ExtraspecialSigns`. -/
theorem f4StepEquation_f4StructureConstant (s : ExtraspecialSigns) (k : Fin 116) :
    f4StepEquation (f4StructureConstant s) s k := by
  have hv := stepSpecValidBool_eq_true k
  dsimp only [f4StepEquation, stepSpecValidBool] at hv ⊢
  rcases hstep : f4DerivationStep k with ⟨r₁, r₂, r₃, unscaled⟩ |
      ⟨r₁, r₂, r₃, r₄, solveThirdFourth⟩
  · rw [hstep] at hv
    cases unscaled
    · dsimp only at hv ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, ← f4Length_eq_f4LenFast] at hv
      rcases hv with ⟨⟨⟨⟨⟨hp1, hm1⟩, hp2⟩, hm2⟩, hp3⟩, hm3⟩
      simp only [f4StructureConstant_eq_evalMask, hp1, hm1, hp2, hm2, hp3, hm3]
      exact ⟨by ring, by ring, by ring⟩
    · dsimp only at hv ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨hp1, hm1⟩, hp2⟩, hm2⟩, hp3⟩, hm3⟩
      simp only [f4StructureConstant_eq_evalMask, hp1, hm1, hp2, hm2, hp3, hm3]
      exact ⟨by ring, by ring, by ring⟩
  · rw [hstep] at hv
    cases solveThirdFourth
    · dsimp only at hv ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      rw [f4StructureConstant_eq_evalMask, hv.1, hv.2, mul_comm]
    · dsimp only at hv ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      rw [f4StructureConstant_eq_evalMask, hv.1, hv.2, mul_comm]

private theorem sym_propagate {N M : Fin 48 → Fin 48 → ℤ}
    (hN : IsCarterF4System N) (hM : IsCarterF4System M) {u v γ : Fin 48}
    (hγ : f4AddRoot u v = some γ) (hMne : M u v ≠ 0) (heq : N u v = M u v) :
    N v u = M v u ∧ N (f4OppositeRootIndex u) (f4OppositeRootIndex v) =
        M (f4OppositeRootIndex u) (f4OppositeRootIndex v) ∧
      N (f4OppositeRootIndex v) (f4OppositeRootIndex u) =
        M (f4OppositeRootIndex v) (f4OppositeRootIndex u) := by
  have hvu : N v u = M v u := by rw [hN.skew, hM.skew, heq]
  have hopp : N (f4OppositeRootIndex u) (f4OppositeRootIndex v) =
      M (f4OppositeRootIndex u) (f4OppositeRootIndex v) := by
    have h1 := hN.mul_opposite u v γ hγ
    have h2 := hM.mul_opposite u v γ hγ
    rw [heq, ← h2] at h1
    exact mul_left_cancel₀ hMne h1
  exact ⟨hvu, hopp, by rw [hN.skew, hM.skew, hopp]⟩

private def isSym4 (u v α β : Fin 48) : Bool :=
  (α == u && β == v) || (α == v && β == u) ||
    (α == u + 24 && β == v + 24) || (α == v + 24 && β == u + 24)

private def stepOutPair (k : Fin 116) (α β : Fin 48) : Bool :=
  match f4DerivationStep k with
  | .tri r₁ r₂ r₃ _ => isSym4 r₁ r₂ α β || isSym4 r₂ r₃ α β || isSym4 r₃ r₁ α β
  | .quad r₁ r₂ r₃ r₄ solveThirdFourth =>
    if solveThirdFourth then isSym4 r₃ r₄ α β else isSym4 r₁ r₂ α β

private def isExtraspecialSymPair (α β : Fin 48) : Bool :=
  (List.finRange 20).any fun m ↦
    isSym4 (Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt m).1))
      (Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt m).2)) α β

private def depOrEspPair (k : Fin 116) (α β : Fin 48) : Bool :=
  isExtraspecialSymPair α β || (f4StepDeps k).any fun j ↦ stepOutPair j α β

private def stepPremisesValidBool (k : Fin 116) : Bool :=
  match f4DerivationStep k with
  | .tri r₁ r₂ r₃ _ =>
    (f4Root4 r₁).1 + (f4Root4 r₂).1 + (f4Root4 r₃).1 == 0 &&
    (f4Root4 r₁).2.1 + (f4Root4 r₂).2.1 + (f4Root4 r₃).2.1 == 0 &&
    (f4Root4 r₁).2.2.1 + (f4Root4 r₂).2.2.1 + (f4Root4 r₃).2.2.1 == 0 &&
    (f4Root4 r₁).2.2.2 + (f4Root4 r₂).2.2.2 + (f4Root4 r₃).2.2.2 == 0 &&
    (f4AddRoot r₁ r₂).isSome && (f4AddRoot r₂ r₃).isSome && (f4AddRoot r₃ r₁).isSome &&
    (depOrEspPair k r₁ r₂ || depOrEspPair k r₂ r₃ || depOrEspPair k r₃ r₁)
  | .quad r₁ r₂ r₃ r₄ solveThirdFourth =>
    (f4Root4 r₁).1 + (f4Root4 r₂).1 + (f4Root4 r₃).1 + (f4Root4 r₄).1 == 0 &&
    (f4Root4 r₁).2.1 + (f4Root4 r₂).2.1 + (f4Root4 r₃).2.1 + (f4Root4 r₄).2.1 == 0 &&
    (f4Root4 r₁).2.2.1 + (f4Root4 r₂).2.2.1 + (f4Root4 r₃).2.2.1 + (f4Root4 r₄).2.2.1 == 0 &&
    (f4Root4 r₁).2.2.2 + (f4Root4 r₂).2.2.2 + (f4Root4 r₃).2.2.2 + (f4Root4 r₄).2.2.2 == 0 &&
    r₁ != r₂ + 24 && r₁ != r₃ + 24 && r₁ != r₄ + 24 &&
    r₂ != r₃ + 24 && r₂ != r₄ + 24 && r₃ != r₄ + 24 &&
    (f4AddRoot r₁ r₂).isSome && (f4AddRoot r₃ r₄).isSome &&
    (if solveThirdFourth then depOrEspPair k r₁ r₂ else depOrEspPair k r₃ r₄) &&
    ((f4AddRoot r₂ r₃).isNone || (depOrEspPair k r₂ r₃ && depOrEspPair k r₁ r₄)) &&
    ((f4AddRoot r₃ r₁).isNone || (depOrEspPair k r₃ r₁ && depOrEspPair k r₂ r₄))

private theorem stepPremisesValidBool_all :
    (List.finRange 116).all stepPremisesValidBool = true := by
  decide

private theorem stepPremisesValidBool_eq_true (k : Fin 116) :
    stepPremisesValidBool k = true :=
  List.all_eq_true.mp stepPremisesValidBool_all k (List.mem_finRange k)

private theorem allRootPairsCovered (α β : Fin 48) :
    (f4AddRoot α β).isSome = true →
      ((List.finRange 116).any fun k ↦ stepOutPair k α β) = true := by
  fin_cases α <;> (revert β; decide)

private theorem f4StructureConstant_ne_zero_of_isSome (s : ExtraspecialSigns) {u v : Fin 48}
    (h : (f4AddRoot u v).isSome = true) : f4StructureConstant s u v ≠ 0 := by
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp h
  have habs := abs_f4StructureConstant_of_add_some s hγ
  intro hz
  rw [hz, abs_zero] at habs
  omega

private theorem isSym4_sound {N : Fin 48 → Fin 48 → ℤ} {s : ExtraspecialSigns}
    (hN : IsCarterF4System N) {u v α β : Fin 48} (huv : (f4AddRoot u v).isSome = true)
    (heq : N u v = f4StructureConstant s u v) (hsym : isSym4 u v α β = true) :
    N α β = f4StructureConstant s α β := by
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp huv
  obtain ⟨hvu, hopp, hopp_vu⟩ := sym_propagate hN (isCarterF4System_f4StructureConstant s) hγ
    (f4StructureConstant_ne_zero_of_isSome s huv) heq
  rw [f4OppositeRootIndex_eq_shift, f4OppositeRootIndex_eq_shift] at hopp hopp_vu
  simp only [isSym4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsym
  rcases hsym with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact heq
  · exact hvu
  · exact hopp
  · exact hopp_vu

private theorem esp_isSome (m : Fin 20) :
    (f4AddRoot (Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt m).1))
      (Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt m).2))).isSome = true := by
  revert m; decide

private theorem root_sum3_of_f4Root4 {r₁ r₂ r₃ : Fin 48}
    (h : ((f4Root4 r₁).1 + (f4Root4 r₂).1 + (f4Root4 r₃).1 == 0 &&
      (f4Root4 r₁).2.1 + (f4Root4 r₂).2.1 + (f4Root4 r₃).2.1 == 0 &&
      (f4Root4 r₁).2.2.1 + (f4Root4 r₂).2.2.1 + (f4Root4 r₃).2.2.1 == 0 &&
      (f4Root4 r₁).2.2.2 + (f4Root4 r₂).2.2.2 + (f4Root4 r₃).2.2.2 == 0) = true) :
    f4Root r₁ + f4Root r₂ + f4Root r₃ = 0 := by
  simp only [f4Root4_eq_tuple, Bool.and_eq_true, beq_iff_eq] at h
  ext m; fin_cases m <;> simp [h.1.1.1, h.1.1.2, h.1.2, h.2]

/-- Any integer structure-constant table `N : Fin 48 → Fin 48 → ℤ` satisfying Carter's four
relations (`IsCarterF4System N`) and matching `f4Table2Formula s` on the twenty extraspecial root
pairs equals `f4StructureConstant s` on all $48 \times 48$ root pairs. -/
theorem eq_f4StructureConstant_of_isCarterF4System {N : Fin 48 → Fin 48 → ℤ}
    (hN : IsCarterF4System N) (s : ExtraspecialSigns)
    (htable2 : ∀ k : Fin 20,
      N (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)) = f4Table2Formula s k) :
    ∀ α β : Fin 48, N α β = f4StructureConstant s α β := by
  have hM := isCarterF4System_f4StructureConstant s
  have hesp_sym {u v : Fin 48} (h : isExtraspecialSymPair u v = true) :
      N u v = f4StructureConstant s u v := by
    simp only [isExtraspecialSymPair, List.any_eq_true] at h
    rcases h with ⟨m, _, hsym⟩
    have hlex (i : Fin 24) :
        Fin.castAdd 24 (f4LexToPos i) = f4LexEquiv (Fin.castAdd 24 i) := by simp
    have heq : N (Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt m).1))
        (Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt m).2)) =
        f4StructureConstant s (Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt m).1))
          (Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt m).2)) := by
      rw [hlex, hlex, htable2 m, f4Table2Formula_eq s m]
    exact isSym4_sound hN (esp_isSome m) heq hsym
  have hstep : ∀ n (hn : n < 116) (α β : Fin 48),
      stepOutPair ⟨n, hn⟩ α β = true → N α β = f4StructureConstant s α β := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let k : Fin 116 := ⟨n, hn⟩
      have prev_eq {u v : Fin 48} (hp : depOrEspPair k u v = true) :
          N u v = f4StructureConstant s u v := by
        simp only [depOrEspPair, Bool.or_eq_true, List.any_eq_true] at hp
        rcases hp with hesp | ⟨j, hj_mem, hj_out⟩
        · exact hesp_sym hesp
        · exact ih j.1 (f4StepDeps_lt hj_mem) j.2 u v hj_out
      have hwf := stepPremisesValidBool_eq_true k
      change ∀ α β : Fin 48, stepOutPair k α β = true → N α β = f4StructureConstant s α β
      dsimp only [stepOutPair, stepPremisesValidBool] at hwf ⊢
      rcases hst : f4DerivationStep k with ⟨r₁, r₂, r₃, unscaled⟩ |
          ⟨r₁, r₂, r₃, r₄, solveThirdFourth⟩
      · rw [hst] at hwf
        dsimp only at hwf ⊢
        simp only [Bool.and_eq_true] at hwf
        rcases hwf with ⟨⟨⟨⟨⟨⟨⟨h0_0, h0_1⟩, h0_2⟩, h0_3⟩, hs12⟩, hs23⟩, hs31⟩, hany⟩
        have h0 : ((f4Root4 r₁).1 + (f4Root4 r₂).1 + (f4Root4 r₃).1 == 0 &&
             (f4Root4 r₁).2.1 + (f4Root4 r₂).2.1 + (f4Root4 r₃).2.1 == 0 &&
             (f4Root4 r₁).2.2.1 + (f4Root4 r₂).2.2.1 + (f4Root4 r₃).2.2.1 == 0 &&
             (f4Root4 r₁).2.2.2 + (f4Root4 r₂).2.2.2 + (f4Root4 r₃).2.2.2 == 0) = true := by
          simp only [Bool.and_eq_true]; exact ⟨⟨⟨h0_0, h0_1⟩, h0_2⟩, h0_3⟩
        have hsum := root_sum3_of_f4Root4 h0
        have hsum2 : f4Root r₂ + f4Root r₃ + f4Root r₁ = 0 := by rw [← hsum]; abel
        have hsum3 : f4Root r₃ + f4Root r₁ + f4Root r₂ = 0 := by rw [← hsum]; abel
        have cyc {a b c : Fin 48} (hs : f4Root a + f4Root b + f4Root c = 0)
            (hab : N a b = f4StructureConstant s a b) : N b c = f4StructureConstant s b c := by
          have e1 := hN.cyclic_length a b c hs
          have e2 := hM.cyclic_length a b c hs
          rw [hab, e2] at e1
          exact (mul_right_cancel₀ (f4Length_pos c).ne' e1).symm
        simp only [Bool.or_eq_true] at hany
        have tall : N r₁ r₂ = f4StructureConstant s r₁ r₂ ∧
            N r₂ r₃ = f4StructureConstant s r₂ r₃ ∧
            N r₃ r₁ = f4StructureConstant s r₃ r₁ := by
          rcases hany with (h1 | h2) | h3
          · have e1 := prev_eq h1; have e2 := cyc hsum e1; exact ⟨e1, e2, cyc hsum2 e2⟩
          · have e2 := prev_eq h2; have e3 := cyc hsum2 e2; exact ⟨cyc hsum3 e3, e2, e3⟩
          · have e3 := prev_eq h3; have e1 := cyc hsum3 e3; exact ⟨e1, cyc hsum e1, e3⟩
        intro α β hout
        simp only [Bool.or_eq_true] at hout
        rcases hout with (hs1 | hs2) | hs3
        · exact isSym4_sound hN hs12 tall.1 hs1
        · exact isSym4_sound hN hs23 tall.2.1 hs2
        · exact isSym4_sound hN hs31 tall.2.2 hs3
      · rw [hst] at hwf
        dsimp only at hwf ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hwf
        rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h4_0, h4_1⟩, h4_2⟩, h4_3⟩, n12⟩, n13⟩, n14⟩, n23⟩,
          n24⟩, n34⟩, hs12⟩, hs34⟩, hknown⟩, hok23⟩, hok31⟩
        have hsum : f4Root r₁ + f4Root r₂ + f4Root r₃ + f4Root r₄ = 0 := by
          simp only [f4Root4_eq_tuple] at h4_0 h4_1 h4_2 h4_3
          ext m; fin_cases m <;> simp [h4_0, h4_1, h4_2, h4_3]
        have hnopp : NoOppositePair r₁ r₂ r₃ r₄ := by
          simp only [NoOppositePair, f4OppositeRootIndex_eq_shift]
          exact ⟨n12, n13, n14, n23, n24, n34⟩
        have term_eq {u v w z : Fin 48}
            (hok : ((f4AddRoot u v).isNone || (depOrEspPair k u v && depOrEspPair k w z)) =
              true) :
            carterIntQuadTerm N u v w z = carterIntQuadTerm (f4StructureConstant s) u v w z := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
          rcases hok with hnone | ⟨huv, hwz⟩
          · simp [carterIntQuadTerm, hnone]
          · dsimp only [carterIntQuadTerm]; rw [prev_eq huv, prev_eq hwz]
        obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp hs12
        have h3len : 3 - f4Length γ ≠ 0 := by
          rcases f4Length_eq_one_or_eq_two γ with h | h <;> omega
        have hjN := hN.jacobi_int_quad hsum hnopp
        have hjM := hM.jacobi_int_quad hsum hnopp
        rw [term_eq hok23, term_eq hok31] at hjN
        have hd : carterIntQuadTerm N r₁ r₂ r₃ r₄ =
            carterIntQuadTerm (f4StructureConstant s) r₁ r₂ r₃ r₄ := by linarith
        dsimp only [carterIntQuadTerm] at hd
        rw [hγ] at hd
        cases solveThirdFourth
        · simp only [Bool.false_eq_true, ↓reduceIte] at hknown ⊢
          rw [prev_eq hknown] at hd
          have heq12 : N r₁ r₂ = f4StructureConstant s r₁ r₂ := by
            apply mul_right_cancel₀ (f4StructureConstant_ne_zero_of_isSome s hs34)
            apply mul_left_cancel₀ h3len
            linarith
          intro α β hsym
          exact isSym4_sound hN hs12 heq12 hsym
        · simp only [↓reduceIte] at hknown ⊢
          rw [prev_eq hknown] at hd
          have heq34 : N r₃ r₄ = f4StructureConstant s r₃ r₄ :=
            mul_left_cancel₀
              (mul_ne_zero h3len (f4StructureConstant_ne_zero_of_isSome s hs12)) hd
          intro α β hsym
          exact isSym4_sound hN hs34 heq34 hsym
  intro α β
  cases h : f4AddRoot α β with
  | none => rw [hN.eq_zero_of_add_none α β h, hM.eq_zero_of_add_none α β h]
  | some γ =>
    have hcov := allRootPairsCovered α β (by simp [h])
    simp only [List.any_eq_true] at hcov
    rcases hcov with ⟨k, _, hk⟩
    exact hstep k.1 k.2 α β hk

end Papers.arxiv_2312_03439
