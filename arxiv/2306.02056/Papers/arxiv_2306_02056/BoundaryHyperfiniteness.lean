module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Naryshkin, Andrea Vaccaro,
   "Hyperfiniteness and Borel asymptotic dimension of boundary actions of hyperbolic groups",
   arXiv:2306.02056, https://arxiv.org/abs/2306.02056, DOI:
   https://doi.org/10.1007/s00208-024-03075-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02056.FreeGroupShift

import PaperLib.GroupTheory.Index.FiniteIndexRigidity
import PaperLib.SetTheory.Descriptive.FiniteIndexHyperfinite
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
import PaperLib.SetTheory.Descriptive.QuasiPolishColimit
import PaperLib.SetTheory.Descriptive.ShiftAsymptoticDim

/-!
# Hyperfiniteness and Borel Asymptotic Dimension of Hyperbolic Boundary Actions

This module completes the formalization of Petr Naryshkin and Andrea Vaccaro, *Hyperfiniteness and
Borel asymptotic dimension of boundary actions of hyperbolic groups* (`arXiv:2306.02056`), under
standard Lean axioms inside `namespace Papers.«arxiv-2306.02056»`:

1. **Main boundary action theorems on `CayleyBoundary`**:
   - `theorem_main_part1`: the orbit equivalence relation
     `MulAction.orbitRel G (CayleyBoundary ...)` is hyperfinite Borel (`Setoid.IsHyperfiniteBorel`).
   - `theorem_main_part2`: `actionBorelAsymptoticDim S (CayleyBoundary hS hG) ≤ 2 * M ^ 2 - 1`
     whenever `SimpleGraph.mulCayley S` is $\delta$-hyperbolic and every closed $5\delta$-ball has
     cardinality at most `M`.
2. **Free group $\mathbb{F}_2$ specialization**:
   - `isHyperfiniteBorel_orbitRel_freeGroupFin2` and `actionBorelAsymptoticDim_le_one_freeGroupFin2`
     derive hyperfiniteness and `actionBorelAsymptoticDim ≤ 1` on `∂𝔽₂` directly from the shift
     embedding on `freeGroupFin2ReducedGenSet`.
3. **General Gromov boundary formulations**:
   - `theorem_A`, `theorem_A_of_isWordHyperbolicGroup`, `theorem_B`, and
     `theorem_B_of_isWordHyperbolicGroup` transport the results to `@Metric.GromovBoundary` for any
     finite symmetric generating set and basepoint via `gromovBoundaryHomeomorph`.
4. **Joint non-vacuity on `FreeGroup (Fin 2)`**:
   - `nontrivial_cayleyBoundary_freeGroupFin2` and `freeGroupFin2_boundary_nonvacuity` witness
     that all hypotheses of the main theorems hold jointly on a non-elementary word-hyperbolic
     group with a nontrivial Gromov boundary.

## Main declarations

- `Papers.«arxiv-2306.02056».ncard_closedBall_mulCayley_eq`
- `Papers.«arxiv-2306.02056».theorem_main_part1`,
  `Papers.«arxiv-2306.02056».theorem_main_part2`
- `Papers.«arxiv-2306.02056».isHyperfiniteBorel_orbitRel_freeGroupFin2`,
  `Papers.«arxiv-2306.02056».actionBorelAsymptoticDim_le_one_freeGroupFin2`
- `Papers.«arxiv-2306.02056».theorem_A`,
  `Papers.«arxiv-2306.02056».theorem_A_of_isWordHyperbolicGroup`,
  `Papers.«arxiv-2306.02056».theorem_B`,
  `Papers.«arxiv-2306.02056».theorem_B_of_isWordHyperbolicGroup`
- `Papers.«arxiv-2306.02056».nontrivial_cayleyBoundary_freeGroupFin2`,
  `Papers.«arxiv-2306.02056».freeGroupFin2_boundary_nonvacuity`

## Source correspondence

Corresponds to `main.tex`:
- Section 1, Theorem A (`\label{theorem:HF}`, lines 186–188):
  `theorem_A`, `theorem_A_of_isWordHyperbolicGroup`.
- Section 1, Theorem B (`\label{theorem:asdim}`, lines 201–203):
  `theorem_B`, `theorem_B_of_isWordHyperbolicGroup`.
- Section 4, Theorem 4.2 (`\label{thm:main}`, lines 497–506, proof lines 581–654):
  `theorem_main_part1`, `theorem_main_part2`.
- Section 4, free group $\mathbb{F}_2$ discussion (lines 516–526):
  `isHyperfiniteBorel_orbitRel_freeGroupFin2`, `actionBorelAsymptoticDim_le_one_freeGroupFin2`.

-/

public section

open Descriptive Filter Function MeasureTheory Set SimpleGraph TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2306_02056

section Helpers

/-- Left-multiplication invariance of closed-ball cardinality in `SimpleGraph.mulCayley S`. -/
lemma ncard_closedBall_mulCayley_eq {G : Type*} [Group G] (S : Set G) (x : G) (R : ℝ) :
    {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ R}.ncard =
      {y : G | ((SimpleGraph.mulCayley S).dist (1 : G) y : ℝ) ≤ R}.ncard := by
  have himg : {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ R} =
      (fun y : G ↦ x * y) '' {y : G | ((SimpleGraph.mulCayley S).dist (1 : G) y : ℝ) ≤ R} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
      have htr := dist_mulCayley_mul_left S x (1 : G) (x⁻¹ * y)
      rw [mul_one, mul_inv_cancel_left] at htr
      simpa [htr] using hy
    · rintro ⟨z, hz, rfl⟩
      have htr := dist_mulCayley_mul_left S x (1 : G) z
      rw [mul_one] at htr
      simpa [htr] using hz
  rw [himg]
  exact Set.ncard_image_of_injective _ (mul_right_injective x)

private lemma encard_classesMeeting_comap_le {X Y : Type*} (F : Setoid Y) (f : X → Y)
    (B : Set X) :
    (Descriptive.classesMeeting (F.comap f) B).encard ≤
      (Descriptive.classesMeeting F (f '' B)).encard := by
  classical
  let φ : Set X → Set Y := fun C ↦
    if hC : C.Nonempty then {τ : Y | F (f hC.some) τ} else ∅
  have hsub_inj : φ '' Descriptive.classesMeeting (F.comap f) B ⊆
      Descriptive.classesMeeting F (f '' B) := by
    rintro _ ⟨C, ⟨x, hxB, rfl⟩, rfl⟩
    have hCne : {z : X | (F.comap f) x z}.Nonempty := ⟨x, F.refl (f x)⟩
    have hC_eq : {τ : Y | F (f hCne.some) τ} = {τ : Y | F (f x) τ} :=
      (Descriptive.equivClass_eq_iff F.iseqv).mpr (F.symm hCne.some_mem)
    refine ⟨f x, ⟨x, hxB, rfl⟩, ?_⟩
    simp only [φ, hCne, ↓reduceDIte]
    exact hC_eq.symm
  have hinj : Set.InjOn φ (Descriptive.classesMeeting (F.comap f) B) := by
    rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ heq
    have h1 : {z : X | (F.comap f) x₁ z}.Nonempty := ⟨x₁, F.refl (f x₁)⟩
    have h2 : {z : X | (F.comap f) x₂ z}.Nonempty := ⟨x₂, F.refl (f x₂)⟩
    simp only [φ, h1, h2, ↓reduceDIte] at heq
    have hrel_some : F (f h1.some) (f h2.some) :=
      (Descriptive.equivClass_eq_iff F.iseqv).mp heq
    have hrel : (F.comap f) x₁ x₂ :=
      F.trans h1.some_mem (F.trans hrel_some (F.symm h2.some_mem))
    exact (Descriptive.equivClass_eq_iff (F.comap f).iseqv).mpr hrel
  rw [← hinj.encard_image]
  exact Set.encard_le_encard hsub_inj

end Helpers

/-! ### 1. Main Theorems on `CayleyBoundary` -/

section MainTheorem

private lemma theorem_main_part1_aux {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    (MulAction.orbitRel G (CayleyBoundary hS hG)).IsHyperfiniteBorel := by
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  have _ : Finite S := hS.finite
  have _ : PolishSpace S := Descriptive.polishSpace_of_countable_discrete S
  have _ : StandardBorelSpace S := inferInstance
  let E : Setoid (CayleyBoundary hS hG) := MulAction.orbitRel G (CayleyBoundary hS hG)
  let R : Setoid (ℕ → S) := PiNat.shiftTailEquivSetoid S
  have hR_hyp : R.IsHyperfiniteBorel := PiNat.isHyperfiniteBorel_shiftTailEquivSetoid
  let R₀ : Setoid (CayleyBoundary hS hG) := R.comap (boundaryTypeMap hS hG)
  have hR₀_hyp : R₀.IsHyperfiniteBorel :=
    Setoid.IsHyperfiniteBorel.of_injective_borelReduction
      (measurable_boundaryTypeMap hS hG) (injective_boundaryTypeMap hS hG)
      (fun _ _ ↦ Iff.rfl) hR_hyp
  have _ : Countable G := hS.countable
  have hE_cnt : E.IsCountableBorel := inferInstance
  have hE_borel : E.IsBorel := hE_cnt.isBorel
  let R₁ : Setoid (CayleyBoundary hS hG) := R₀ ⊓ E
  have hR₁_hyp : R₁.IsHyperfiniteBorel := hR₀_hyp.inf_right hE_borel
  have hR₁_le : R₁ ≤ E := inf_le_right
  obtain ⟨δ, hδ⟩ := (exists_isGraphDeltaHyperbolic_mulCayley_iff hS).mpr hG
  let M : ℕ := {y : G | ((SimpleGraph.mulCayley S).dist (1 : G) y : ℝ) ≤ 5 * δ}.ncard
  have hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M :=
    fun x ↦ (ncard_closedBall_mulCayley_eq S x (5 * δ)).le
  refine Setoid.IsHyperfiniteBorel.of_meetsAtMostClasses (M := M ^ 2) hE_borel hR₁_hyp hR₁_le
    fun η ↦ ?_
  have hOrb := meetsAtMostClasses_shiftTailEquiv_image_orbit hS hG hδ hM η
  rw [Descriptive.meetsAtMostClasses_iff] at hOrb ⊢
  have hR₁_eq : (Descriptive.classesMeeting R₁ {ζ : CayleyBoundary hS hG | E η ζ}).encard ≤
      (Descriptive.classesMeeting R₀ {ζ : CayleyBoundary hS hG | E η ζ}).encard := by
    classical
    let ψ : Set (CayleyBoundary hS hG) → Set (CayleyBoundary hS hG) := fun C ↦
      if hC : C.Nonempty then {z : CayleyBoundary hS hG | R₀ hC.some z} else ∅
    have hsub : ψ '' Descriptive.classesMeeting R₁ {ζ | E η ζ} ⊆
        Descriptive.classesMeeting R₀ {ζ | E η ζ} := by
      rintro _ ⟨C, ⟨ζ, hζ, rfl⟩, rfl⟩
      have hCne : {z : CayleyBoundary hS hG | R₁ ζ z}.Nonempty := ⟨ζ, R₁.refl ζ⟩
      refine ⟨ζ, hζ, ?_⟩
      simp only [ψ, hCne, ↓reduceDIte]
      exact (Descriptive.equivClass_eq_iff R₀.iseqv).mpr hCne.some_mem.1
    have hinj : Set.InjOn ψ (Descriptive.classesMeeting R₁ {ζ | E η ζ}) := by
      rintro C₁ ⟨ζ₁, hζ₁, rfl⟩ C₂ ⟨ζ₂, hζ₂, rfl⟩ heq
      have h1 : {z : CayleyBoundary hS hG | R₁ ζ₁ z}.Nonempty := ⟨ζ₁, R₁.refl ζ₁⟩
      have h2 : {z : CayleyBoundary hS hG | R₁ ζ₂ z}.Nonempty := ⟨ζ₂, R₁.refl ζ₂⟩
      simp only [ψ, h1, h2, ↓reduceDIte] at heq
      have hR₀_12 : R₀ ζ₁ ζ₂ :=
        R₀.trans h1.some_mem.1
          (R₀.trans ((Descriptive.equivClass_eq_iff R₀.iseqv).mp heq) (R₀.symm h2.some_mem.1))
      have hE_12 : E ζ₁ ζ₂ := E.trans (E.symm hζ₁) hζ₂
      exact (Descriptive.equivClass_eq_iff R₁.iseqv).mpr ⟨hR₀_12, hE_12⟩
    rw [← hinj.encard_image]
    exact Set.encard_le_encard hsub
  exact hR₁_eq.trans ((encard_classesMeeting_comap_le R (boundaryTypeMap hS hG) _).trans hOrb)

/-- For a word-hyperbolic group `G` with finite symmetric generating set `S`, the orbit
equivalence relation of `G` acting on `CayleyBoundary hS hG` is hyperfinite Borel. -/
theorem theorem_main_part1 {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) :
    (MulAction.orbitRel G (CayleyBoundary hS hG)).IsHyperfiniteBorel := by
  have _ : Finite S := hS.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let _ : LinearOrder S := LinearOrder.lift' e e.injective
  exact theorem_main_part1_aux hS hG

private lemma theorem_main_part2_aux {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) {M : ℕ}
    (hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M) :
    actionBorelAsymptoticDim S (CayleyBoundary hS hG) ≤ ((2 * M ^ 2 - 1 : ℕ) : ℕ∞) := by
  classical
  have hM_pos : 1 ≤ M := hS.one_le_ball_bound (by positivity [hδ.pos]) hM
  have h2M : (2 * M ^ 2 - 1) + 1 = 2 * M ^ 2 := by
    have : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM_pos
    omega
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  have _ : Finite S := hS.finite
  have _ : PolishSpace S := Descriptive.polishSpace_of_countable_discrete S
  have _ : StandardBorelSpace S := inferInstance
  rw [actionBorelAsymptoticDim_le_nat_iff, SimpleGraph.hasBorelAsymptoticDimLe_iff,
    Descriptive.hasBorelAsymptoticDimLe_iff_nnreal]
  intro r hr
  let T : ℕ := ⌈8 * ((r : ℝ) + 3 * δ + 2)⌉₊
  obtain ⟨F, hF_borel, D, hD_lt, hF_diam, hF_ball⟩ :=
    PiNat.hasBorelAsymptoticDimLe_one_shiftFunctionalGraph (S := S) (T : ℝ≥0∞)
      (ENNReal.natCast_lt_top T)
  let E₀ : Setoid (CayleyBoundary hS hG) := F.comap (boundaryTypeMap hS hG)
  have hE₀_borel : E₀.IsBorel := hF_borel.comap (measurable_boundaryTypeMap hS hG)
  refine ⟨E₀, hE₀_borel, D.toNNReal, fun η ζ hηζ ↦ ?_, fun η ↦ ?_⟩
  · calc (schreierGraph S (CayleyBoundary hS hG)).pathEDist η ζ
        ≤ (PiNat.shiftFunctionalGraph S).pathEDist
            (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ) :=
          pathEDist_schreierGraph_le_shiftFunctionalGraph hS hG η ζ
      _ ≤ D := hF_diam hηζ
      _ = (D.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hD_lt.ne).symm
  · have hr_real : (0 : ℝ) < (r : ℝ) := hr
    have hr_eq : (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    obtain ⟨P, hP_card, hP_ne, _, hP_union, hP_diam⟩ :=
      exists_partition_boundaryTypeMap_rhoBall hS hG hδ hM η hr_real
    have h8_le_T : ENNReal.ofReal (8 * ((r : ℝ) + 3 * δ + 2)) ≤ (T : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    have hA_meets : ∀ A ∈ P, Descriptive.MeetsAtMostClasses F A 2 := by
      intro A hA
      have hAne := hP_ne A hA
      refine (hF_ball hAne.some).subset fun σ hσ ↦ ?_
      rw [Descriptive.mem_rhoBall_iff]
      exact (hP_diam A hA hAne.some_mem hσ).le.trans h8_le_T
    have hA_fin : ∀ A ∈ P, (Descriptive.classesMeeting F A).Finite :=
      fun A hA ↦ (Descriptive.meetsAtMostClasses_iff_finite_and_ncard_le.mp (hA_meets A hA)).1
    have hA_card : ∀ A ∈ P, (Descriptive.classesMeeting F A).ncard ≤ 2 :=
      fun A hA ↦ (Descriptive.meetsAtMostClasses_iff_finite_and_ncard_le.mp (hA_meets A hA)).2
    let U : Finset (Set (ℕ → S)) := P.attach.biUnion fun ⟨A, hA⟩ ↦ (hA_fin A hA).toFinset
    have hsub_U : Descriptive.classesMeeting F
        (boundaryTypeMap hS hG ''
          Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS hG)).pathEDist
            η (r : ℝ≥0∞)) ⊆ (U : Set (Set (ℕ → S))) := by
      rintro _ ⟨σ, hσ, rfl⟩
      rw [hr_eq, ← hP_union] at hσ
      obtain ⟨A, hAP, hσA⟩ := Set.mem_iUnion₂.mp hσ
      refine Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨⟨A, hAP⟩, Finset.mem_attach P ⟨A, hAP⟩, ?_⟩)
      exact (hA_fin A hAP).mem_toFinset.mpr ⟨σ, hσA, rfl⟩
    have hU_card : U.card ≤ 2 * M ^ 2 := by
      calc U.card
          ≤ ∑ A ∈ P.attach, ((hA_fin A.1 A.2).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ P.attach, 2 := Finset.sum_le_sum fun A _ ↦ by
            rw [← Set.ncard_eq_toFinset_card _ (hA_fin A.1 A.2)]
            exact hA_card A.1 A.2
        _ = P.attach.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = P.card * 2 := by rw [Finset.card_attach]
        _ ≤ M ^ 2 * 2 := Nat.mul_le_mul_right 2 hP_card
        _ = 2 * M ^ 2 := by ring
    rw [Descriptive.meetsAtMostClasses_iff, h2M]
    calc (Descriptive.classesMeeting E₀
          (Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS hG)).pathEDist
            η (r : ℝ≥0∞))).encard
        ≤ (Descriptive.classesMeeting F
            (boundaryTypeMap hS hG ''
              Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS hG)).pathEDist
                η (r : ℝ≥0∞))).encard :=
          encard_classesMeeting_comap_le F (boundaryTypeMap hS hG) _
      _ ≤ (U : Set (Set (ℕ → S))).encard := Set.encard_le_encard hsub_U
      _ = (U.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((2 * M ^ 2 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr hU_card

/-- If `SimpleGraph.mulCayley S` is $\delta$-hyperbolic and every closed $5\delta$-ball in
`SimpleGraph.mulCayley S` has at most `M` elements, then
`actionBorelAsymptoticDim S (CayleyBoundary hS hG) ≤ 2 * M ^ 2 - 1`. -/
theorem theorem_main_part2 {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) {M : ℕ}
    (hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M) :
    actionBorelAsymptoticDim S (CayleyBoundary hS hG) ≤ ((2 * M ^ 2 - 1 : ℕ) : ℕ∞) := by
  have _ : Finite S := hS.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let _ : LinearOrder S := LinearOrder.lift' e e.injective
  exact theorem_main_part2_aux hS hG hδ hM

end MainTheorem

/-! ### 2. Free Group `FreeGroup (Fin 2)` Specialization -/

section FreeGroupBoundary

/-- Direct hyperfiniteness of the boundary orbit equivalence relation on
`CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG` via reduction to shift tail equivalence
on `ℕ → freeGroupFin2ReducedGenSet`. -/
theorem isHyperfiniteBorel_orbitRel_freeGroupFin2
    (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2))) :
    (MulAction.orbitRel (FreeGroup (Fin 2))
      (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG)).IsHyperfiniteBorel := by
  have _ : Finite freeGroupFin2ReducedGenSet := isFinSymmGen_freeGroupFin2ReducedGenSet.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin freeGroupFin2ReducedGenSet
  let ord : LinearOrder freeGroupFin2ReducedGenSet := LinearOrder.lift' e e.injective
  let _ := ord
  let _ : TopologicalSpace freeGroupFin2ReducedGenSet := ⊥
  have _ : DiscreteTopology freeGroupFin2ReducedGenSet := ⟨rfl⟩
  let _ : MeasurableSpace freeGroupFin2ReducedGenSet := borel freeGroupFin2ReducedGenSet
  have _ : BorelSpace freeGroupFin2ReducedGenSet := ⟨rfl⟩
  have _ : PolishSpace freeGroupFin2ReducedGenSet :=
    Descriptive.polishSpace_of_countable_discrete freeGroupFin2ReducedGenSet
  have _ : StandardBorelSpace freeGroupFin2ReducedGenSet := inferInstance
  exact Setoid.IsHyperfiniteBorel.of_injective_borelReduction
    (measurable_boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG)
    (injective_boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG)
    (orbitRel_freeGroupFin2_iff_shiftTailEquiv ord hG)
    PiNat.isHyperfiniteBorel_shiftTailEquivSetoid

/-- On `CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG`, the boundary action of
`FreeGroup (Fin 2)` has Borel asymptotic dimension at most `1`. -/
theorem actionBorelAsymptoticDim_le_one_freeGroupFin2
    (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2))) :
    actionBorelAsymptoticDim freeGroupFin2ReducedGenSet
      (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG) ≤ 1 := by
  have _ : Finite freeGroupFin2ReducedGenSet := isFinSymmGen_freeGroupFin2ReducedGenSet.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin freeGroupFin2ReducedGenSet
  let ord : LinearOrder freeGroupFin2ReducedGenSet := LinearOrder.lift' e e.injective
  let _ := ord
  let _ : TopologicalSpace freeGroupFin2ReducedGenSet := ⊥
  have _ : DiscreteTopology freeGroupFin2ReducedGenSet := ⟨rfl⟩
  let _ : MeasurableSpace freeGroupFin2ReducedGenSet := borel freeGroupFin2ReducedGenSet
  have _ : BorelSpace freeGroupFin2ReducedGenSet := ⟨rfl⟩
  have _ : PolishSpace freeGroupFin2ReducedGenSet :=
    Descriptive.polishSpace_of_countable_discrete freeGroupFin2ReducedGenSet
  have _ : StandardBorelSpace freeGroupFin2ReducedGenSet := inferInstance
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, actionBorelAsymptoticDim_le_nat_iff,
    SimpleGraph.hasBorelAsymptoticDimLe_iff]
  intro r hr
  obtain ⟨F, hF_borel, D, hD_lt, hF_diam, hF_ball⟩ :=
    PiNat.hasBorelAsymptoticDimLe_one_shiftFunctionalGraph
      (S := freeGroupFin2ReducedGenSet) r hr
  let Φ := boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG
  let E₀ := F.comap Φ
  have hE₀_borel : E₀.IsBorel :=
    hF_borel.comap (measurable_boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG)
  refine ⟨E₀, hE₀_borel, D, hD_lt, fun η ζ hηζ ↦ ?_, fun η ↦ ?_⟩
  · rw [pathEDist_schreierGraph_freeGroupFin2_eq ord hG η ζ]
    exact hF_diam hηζ
  · have himg_sub : Φ '' Descriptive.rhoBall
        (schreierGraph freeGroupFin2ReducedGenSet
          (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG)).pathEDist η r ⊆
        Descriptive.rhoBall (PiNat.shiftFunctionalGraph freeGroupFin2ReducedGenSet).pathEDist
          (Φ η) r := by
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [Descriptive.mem_rhoBall_iff] at hζ ⊢
      rwa [← pathEDist_schreierGraph_freeGroupFin2_eq ord hG η ζ]
    rw [Descriptive.meetsAtMostClasses_iff]
    calc (Descriptive.classesMeeting E₀
          (Descriptive.rhoBall
            (schreierGraph freeGroupFin2ReducedGenSet
              (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG)).pathEDist η r)).encard
        ≤ (Descriptive.classesMeeting F
            (Φ '' Descriptive.rhoBall
              (schreierGraph freeGroupFin2ReducedGenSet
                (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG)).pathEDist
              η r)).encard := encard_classesMeeting_comap_le F Φ _
      _ ≤ (Descriptive.classesMeeting F
            (Descriptive.rhoBall
              (PiNat.shiftFunctionalGraph freeGroupFin2ReducedGenSet).pathEDist
              (Φ η) r)).encard :=
          Set.encard_le_encard (Set.image_mono himg_sub)
      _ ≤ ((1 + 1 : ℕ) : ℕ∞) := (Descriptive.meetsAtMostClasses_iff.mp (hF_ball (Φ η)))

end FreeGroupBoundary

/-! ### 3. General Gromov Boundary Formulations (Theorems A and B) -/

section GromovBoundaryMain

/-- For any finitely generated word-hyperbolic group `G`, any finite symmetric generating set `S`
with `1 ∈ S`, and any basepoint `o : G`, the orbit equivalence relation induced by `G` acting on
`@Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace o (hG.isGromovHyperbolic hS)` is
hyperfinite Borel. -/
theorem theorem_A {G : Type*} [Group G] (hG : TauCeti.IsWordHyperbolicGroup G) {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (o : G) :
    let m := hS.wordMetricSpace.toPseudoMetricSpace
    let _ := @MulAction.instMulActionGromovBoundary G G _ m _
      hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) o
    (MulAction.orbitRel G
      (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS))).IsHyperfiniteBorel := by
  intro m act
  let _ := act
  let hS_gen : IsFinSymmGen S := IsFinSymmGen.of_isFiniteSymmGenSet hS
  let e : (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS)) ≃ᵐ
      CayleyBoundary hS_gen hG :=
    (hS.gromovBoundaryHomeomorph hS_gen.insert_one hG o (1 : G)).toMeasurableEquiv
  have he_smul : ∀ (g : G) (ξ : @Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS)),
      e (g • ξ) = g • e ξ :=
    hS.gromovBoundaryHomeomorph_smul hS_gen.insert_one hG o (1 : G)
  have hred : ∀ ξ₁ ξ₂ : @Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS),
      MulAction.orbitRel G (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS)) ξ₁ ξ₂ ↔
        MulAction.orbitRel G (CayleyBoundary hS_gen hG) (e ξ₁) (e ξ₂) := by
    intro ξ₁ ξ₂
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (he_smul g ξ₂).symm⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, e.injective ?_⟩
      change e (act.smul g ξ₂) = e ξ₁
      rw [show e (act.smul g ξ₂) = g • e ξ₂ from he_smul g ξ₂]
      exact hg
  exact Setoid.IsHyperfiniteBorel.of_measurableEquiv e hred (theorem_main_part1 hS_gen hG)

/-- Existential formulation of hyperfiniteness of the boundary orbit equivalence relation for any
word-hyperbolic group `G`. -/
theorem theorem_A_of_isWordHyperbolicGroup {G : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) :
    ∃ (S : Set G) (hS : Group.IsFiniteSymmGenSet S),
      let m := hS.wordMetricSpace.toPseudoMetricSpace
      let _ := @MulAction.instMulActionGromovBoundary G G _ m _
        hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) (1 : G)
      (MulAction.orbitRel G
        (@Metric.GromovBoundary G m (1 : G) (hG.isGromovHyperbolic hS))).IsHyperfiniteBorel := by
  have _ : Group.FG G := hG.1
  obtain ⟨S, hS⟩ := Group.exists_isFiniteSymmGenSet G
  exact ⟨S, hS, theorem_A hG hS (1 : G)⟩

/-- For any finitely generated word-hyperbolic group `G`, any finite symmetric generating sets
`S` (with `1 ∈ S`) and `S'` (`IsFinSymmGen S'`), and any basepoint `o : G`, the boundary action of
`G` on `@Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace o
(hG.isGromovHyperbolic hS)` has finite Borel asymptotic dimension (`< ⊤`). -/
theorem theorem_B {G : Type*} [Group G] (hG : TauCeti.IsWordHyperbolicGroup G) {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {S' : Set G} (hS' : IsFinSymmGen S') (o : G) :
    let m := hS.wordMetricSpace.toPseudoMetricSpace
    let _ := @MulAction.instMulActionGromovBoundary G G _ m _
      hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) o
    actionBorelAsymptoticDim S' (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS)) < ⊤ := by
  intro m act
  let _ := act
  let hS_gen : IsFinSymmGen S := IsFinSymmGen.of_isFiniteSymmGenSet hS
  let e : (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS)) ≃ᵐ
      CayleyBoundary hS_gen hG :=
    (hS.gromovBoundaryHomeomorph hS_gen.insert_one hG o (1 : G)).toMeasurableEquiv
  have he_smul : ∀ (g : G) (ξ : @Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS)),
      e (g • ξ) = g • e ξ :=
    hS.gromovBoundaryHomeomorph_smul hS_gen.insert_one hG o (1 : G)
  let iso : (schreierGraph S (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS))) ≃g
      schreierGraph S (CayleyBoundary hS_gen hG) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {ξ₁ ξ₂} ↦ by
        simp only [schreierGraph_adj hS_gen.inv_eq_self]
        change (e ξ₁ ≠ e ξ₂ ∧ ∃ s ∈ S, s • e ξ₁ = e ξ₂) ↔
          (ξ₁ ≠ ξ₂ ∧ ∃ s ∈ S, s • ξ₁ = ξ₂)
        constructor
        · rintro ⟨hne, s, hs, hse⟩
          exact ⟨fun h ↦ hne (congrArg e h), s, hs, e.injective ((he_smul s ξ₁).trans hse)⟩
        · rintro ⟨hne, s, hs, rfl⟩
          exact ⟨fun h ↦ hne (e.injective h), s, hs, (he_smul s ξ₁).symm⟩ }
  have hdist_eq : ∀ ξ₁ ξ₂ : @Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS),
      (schreierGraph S (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS))).pathEDist ξ₁ ξ₂ =
        (schreierGraph S (CayleyBoundary hS_gen hG)).pathEDist (e ξ₁) (e ξ₂) := fun ξ₁ ξ₂ ↦ by
    rw [SimpleGraph.pathEDist_apply, SimpleGraph.pathEDist_apply, ← iso.edist_eq ξ₁ ξ₂]
    rfl
  obtain ⟨δ, hδ⟩ := (exists_isGraphDeltaHyperbolic_mulCayley_iff hS_gen).mpr hG
  let M : ℕ := {y : G | ((SimpleGraph.mulCayley S).dist (1 : G) y : ℝ) ≤ 5 * δ}.ncard
  have hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M :=
    fun x ↦ (ncard_closedBall_mulCayley_eq S x (5 * δ)).le
  have hmain := theorem_main_part2 hS_gen hG hδ hM
  rw [actionBorelAsymptoticDim_eq_of_isFinSymmGen hS' hS_gen, actionBorelAsymptoticDim_lt_top_iff,
    SimpleGraph.hasFiniteBorelAsymptoticDim_iff]
  refine ⟨2 * M ^ 2 - 1, fun r hr ↦ ?_⟩
  rw [actionBorelAsymptoticDim_le_nat_iff, SimpleGraph.hasBorelAsymptoticDimLe_iff] at hmain
  obtain ⟨F, hF_borel, D, hD_lt, hF_diam, hF_ball⟩ := hmain r hr
  refine ⟨F.comap e, hF_borel.comap e.measurable, D, hD_lt, fun ξ₁ ξ₂ hξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [hdist_eq ξ₁ ξ₂]
    exact hF_diam hξ
  · have himg_sub : e '' Descriptive.rhoBall
        (schreierGraph S (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS))).pathEDist
          ξ r ⊆
        Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS_gen hG)).pathEDist (e ξ) r := by
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [Descriptive.mem_rhoBall_iff] at hζ ⊢
      rwa [← hdist_eq ξ ζ]
    rw [Descriptive.meetsAtMostClasses_iff]
    calc (Descriptive.classesMeeting (F.comap e)
          (Descriptive.rhoBall
            (schreierGraph S (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS))).pathEDist
              ξ r)).encard
        ≤ (Descriptive.classesMeeting F
            (e '' Descriptive.rhoBall
              (schreierGraph S
                (@Metric.GromovBoundary G m o (hG.isGromovHyperbolic hS))).pathEDist
                ξ r)).encard := encard_classesMeeting_comap_le F e _
      _ ≤ (Descriptive.classesMeeting F
            (Descriptive.rhoBall
              (schreierGraph S (CayleyBoundary hS_gen hG)).pathEDist (e ξ) r)).encard :=
          Set.encard_le_encard (Set.image_mono himg_sub)
      _ ≤ ((2 * M ^ 2 - 1 + 1 : ℕ) : ℕ∞) :=
          Descriptive.meetsAtMostClasses_iff.mp (hF_ball (e ξ))

/-- Existential formulation of finite Borel asymptotic dimension of the boundary action for any
word-hyperbolic group `G`. -/
theorem theorem_B_of_isWordHyperbolicGroup {G : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) :
    ∃ (S : Set G) (hS : Group.IsFiniteSymmGenSet S),
      let m := hS.wordMetricSpace.toPseudoMetricSpace
      let _ := @MulAction.instMulActionGromovBoundary G G _ m _
        hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) (1 : G)
      actionBorelAsymptoticDim S
        (@Metric.GromovBoundary G m (1 : G) (hG.isGromovHyperbolic hS)) < ⊤ := by
  have _ : Group.FG G := hG.1
  obtain ⟨S, hS⟩ := Group.exists_isFiniteSymmGenSet G
  exact ⟨S, hS, theorem_B hG hS (IsFinSymmGen.of_isFiniteSymmGenSet hS) (1 : G)⟩

end GromovBoundaryMain

/-! ### 4. Joint Non-Vacuity on `FreeGroup (Fin 2)` -/

section NonVacuity

private lemma natAbs_hom_le_dist_mulCayley (f : FreeGroup (Fin 2) →* Multiplicative ℤ)
    (hf : ∀ s ∈ freeGroupFin2ReducedGenSet, ((f s).toAdd).natAbs ≤ 1) :
    ∀ {u v : FreeGroup (Fin 2)},
      ((f v).toAdd - (f u).toAdd).natAbs ≤
        (SimpleGraph.mulCayley freeGroupFin2ReducedGenSet).dist u v := by
  have hwalk : ∀ {u v : FreeGroup (Fin 2)}
      (p : (SimpleGraph.mulCayley freeGroupFin2ReducedGenSet).Walk u v),
      ((f v).toAdd - (f u).toAdd).natAbs ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons x y z hadj q ih =>
      have hxy := ((mulCayley_adj_iff_mem
        isFinSymmGen_freeGroupFin2ReducedGenSet.inv_eq_self).mp hadj).2
      have hstep : ((f y).toAdd - (f x).toAdd).natAbs ≤ 1 := by
        have heq : (f y).toAdd - (f x).toAdd = (f (x⁻¹ * y)).toAdd := by
          simp [map_mul, map_inv, toAdd_mul, toAdd_inv]; ring
        rw [heq]
        exact hf (x⁻¹ * y) hxy
      have htri : ((f z).toAdd - (f x).toAdd).natAbs ≤
          ((f z).toAdd - (f y).toAdd).natAbs + ((f y).toAdd - (f x).toAdd).natAbs := by
        have heq : (f z).toAdd - (f x).toAdd =
            ((f z).toAdd - (f y).toAdd) + ((f y).toAdd - (f x).toAdd) := by ring
        rw [heq]
        exact Int.natAbs_add_le _ _
      rw [SimpleGraph.Walk.length_cons]
      omega
  intro u v
  obtain ⟨p, hp_len⟩ :=
    (isFinSymmGen_freeGroupFin2ReducedGenSet.connected_mulCayley u v).exists_walk_length_eq_dist
  exact (hwalk p).trans_eq hp_len

private lemma isCombGeodesicRay_freeGroup_of_pow (i : Fin 2) :
    (SimpleGraph.mulCayley freeGroupFin2ReducedGenSet).IsCombGeodesicRay
      (fun n : ℕ ↦ (FreeGroup.of i) ^ n) := by
  have hadj : ∀ n : ℕ,
      (SimpleGraph.mulCayley freeGroupFin2ReducedGenSet).Adj
        ((FreeGroup.of i) ^ n) ((FreeGroup.of i) ^ (n + 1)) := by
    intro n
    rw [mulCayley_adj_iff_mem isFinSymmGen_freeGroupFin2ReducedGenSet.inv_eq_self]
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (FreeGroup.of i : FreeGroup (Fin 2)) = 1 := by
        simpa [pow_succ] using congrArg (fun x ↦ ((FreeGroup.of i) ^ n)⁻¹ * x) heq
      exact one_notMem_freeGroupFin2ReducedGenSet
        (mem_freeGroupFin2ReducedGenSet_iff.mpr (Or.inl ⟨i, h1⟩))
    · have hpow : ((FreeGroup.of i) ^ n)⁻¹ * (FreeGroup.of i) ^ (n + 1) = FreeGroup.of i := by
        rw [pow_succ, inv_mul_cancel_left]
      rw [hpow, mem_freeGroupFin2ReducedGenSet_iff]
      exact Or.inl ⟨i, rfl⟩
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun j ↦ Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)
  have hf_bdd : ∀ s ∈ freeGroupFin2ReducedGenSet, ((f s).toAdd).natAbs ≤ 1 := by
    intro s hs
    rw [mem_freeGroupFin2ReducedGenSet_iff] at hs
    rcases hs with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [f, FreeGroup.lift_apply_of, toAdd_ofAdd]
      split_ifs <;> omega
    · simp only [f, map_inv, FreeGroup.lift_apply_of, toAdd_inv, toAdd_ofAdd, Int.natAbs_neg]
      split_ifs <;> omega
  have hf_pow : ∀ n : ℕ, (f ((FreeGroup.of i) ^ n)).toAdd = (n : ℤ) := by
    intro n
    simp [f, map_pow, FreeGroup.lift_apply_of]
  rw [SimpleGraph.isCombGeodesicRay_iff]
  intro a b
  wlog hab : a ≤ b generalizing a b
  · rw [SimpleGraph.dist_comm, Nat.dist_comm, this b a (le_of_not_ge hab)]
  rw [Nat.dist_eq_sub_of_le hab]
  apply le_antisymm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      have htri := isFinSymmGen_freeGroupFin2ReducedGenSet.connected_mulCayley.dist_triangle
        (u := (FreeGroup.of i) ^ a) (v := (FreeGroup.of i) ^ (a + d))
        (w := (FreeGroup.of i) ^ (a + (d + 1)))
      have hd1 : (SimpleGraph.mulCayley freeGroupFin2ReducedGenSet).dist
          ((FreeGroup.of i) ^ (a + d)) ((FreeGroup.of i) ^ (a + (d + 1))) = 1 := by
        rw [← Nat.add_assoc]
        exact SimpleGraph.dist_eq_one_iff_adj.mpr (hadj (a + d))
      omega
  · have hlb := natAbs_hom_le_dist_mulCayley f hf_bdd (u := (FreeGroup.of i) ^ a)
      (v := (FreeGroup.of i) ^ b)
    rw [hf_pow a, hf_pow b] at hlb
    have hsub : ((b : ℤ) - (a : ℤ)).natAbs = b - a := by omega
    rwa [hsub] at hlb

/-- Non-degeneracy of the Gromov boundary of `FreeGroup (Fin 2)`: `(FreeGroup.of 0)^n` and
`(FreeGroup.of 1)^n` converge to distinct points in
`CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG`. -/
theorem nontrivial_cayleyBoundary_freeGroupFin2
    (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2))) :
    Nontrivial (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG) := by
  let hγ₀ := isCombGeodesicRay_freeGroup_of_pow 0
  let hγ₁ := isCombGeodesicRay_freeGroup_of_pow 1
  refine ⟨⟨cayleyRayLimit isFinSymmGen_freeGroupFin2ReducedGenSet hG hγ₀,
    cayleyRayLimit isFinSymmGen_freeGroupFin2ReducedGenSet hG hγ₁, ?_⟩⟩
  intro heq
  obtain ⟨C, hC⟩ := (cayleyRayLimit_eq_iff_bdd_dist
    isFinSymmGen_freeGroupFin2ReducedGenSet hG hγ₀ hγ₁).mp heq
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun j ↦ Multiplicative.ofAdd (if j = (0 : Fin 2) then (1 : ℤ) else 0)
  have hf_bdd : ∀ s ∈ freeGroupFin2ReducedGenSet, ((f s).toAdd).natAbs ≤ 1 := by
    intro s hs
    rw [mem_freeGroupFin2ReducedGenSet_iff] at hs
    rcases hs with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [f, FreeGroup.lift_apply_of, toAdd_ofAdd]
      split_ifs <;> omega
    · simp only [f, map_inv, FreeGroup.lift_apply_of, toAdd_inv, toAdd_ofAdd, Int.natAbs_neg]
      split_ifs <;> omega
  have hlb := natAbs_hom_le_dist_mulCayley f hf_bdd
    (u := (FreeGroup.of (0 : Fin 2)) ^ (C + 1)) (v := (FreeGroup.of (1 : Fin 2)) ^ (C + 1))
  have hf0 : (f ((FreeGroup.of (0 : Fin 2)) ^ (C + 1))).toAdd = ((C + 1 : ℕ) : ℤ) := by
    simp [f, map_pow, FreeGroup.lift_apply_of]
  have hf1 : (f ((FreeGroup.of (1 : Fin 2)) ^ (C + 1))).toAdd = 0 := by
    simp [f, map_pow, FreeGroup.lift_apply_of]
  rw [hf0, hf1] at hlb
  have hC1 := hC (C + 1)
  omega

/-- Joint non-vacuity witness on `FreeGroup (Fin 2)`: all hypotheses of the main theorems are
jointly satisfied on a non-elementary word-hyperbolic group with nontrivial Gromov boundary,
hyperfinite boundary orbit equivalence relation, and Borel asymptotic dimension at most `1`. -/
theorem freeGroupFin2_boundary_nonvacuity :
    ∃ (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2))),
      Nontrivial (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG) ∧
      (MulAction.orbitRel (FreeGroup (Fin 2))
        (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG)).IsHyperfiniteBorel ∧
      actionBorelAsymptoticDim freeGroupFin2ReducedGenSet
        (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG) ≤ 1 ∧
      (let m := Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet.wordMetricSpace.toPseudoMetricSpace
       let _ := @MulAction.instMulActionGromovBoundary (FreeGroup (Fin 2)) (FreeGroup (Fin 2)) _ m
         _ Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet.isIsometricSMul_wordMetricSpace
         (hG.isGromovHyperbolic Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet)
         (1 : FreeGroup (Fin 2))
       (MulAction.orbitRel (FreeGroup (Fin 2))
         (@Metric.GromovBoundary (FreeGroup (Fin 2)) m (1 : FreeGroup (Fin 2))
           (hG.isGromovHyperbolic
             Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet))).IsHyperfiniteBorel ∧
       actionBorelAsymptoticDim Group.freeGroupFin2SymmGenSet
         (@Metric.GromovBoundary (FreeGroup (Fin 2)) m (1 : FreeGroup (Fin 2))
           (hG.isGromovHyperbolic Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet)) < ⊤) := by
  let hG := Group.isNonElementaryWordHyperbolic_freeGroup_fin_two.isWordHyperbolicGroup
  refine ⟨hG, nontrivial_cayleyBoundary_freeGroupFin2 hG,
    isHyperfiniteBorel_orbitRel_freeGroupFin2 hG,
    actionBorelAsymptoticDim_le_one_freeGroupFin2 hG, ?_⟩
  refine ⟨theorem_A hG Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet (1 : FreeGroup (Fin 2)),
    theorem_B hG Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet
      (IsFinSymmGen.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet)
      (1 : FreeGroup (Fin 2))⟩

end NonVacuity

end Papers.arxiv_2306_02056
