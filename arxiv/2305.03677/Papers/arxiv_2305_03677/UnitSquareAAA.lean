module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2305_03677.UnitSquareGeometry
public import Papers.arxiv_2305_03677.UnitDiskAAALoop

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuum AAA on the Unit Square (`aaas`) and Corner Conformality

This module formalizes the Section 5 unit-square continuum AAA algorithm (`aaas`), pole-filtering
invariants, and corner right-angle preservation for `(f - r)` (Figure 16 of Driscoll, Nakatsukasa,
and Trefethen, `arXiv:2305.03677`), building on `Papers.arxiv_2305_03677.UnitSquareGeometry`.

1. **Opposite-corner initialization and `AaasReachable` loop**: opposite-corner pole-free
   initialization (`![0, 4]` with `![1, -1]`), periodic parameter insertion `insertSquareParam`,
   `mero` pole filtering `HasBadPoleInSquare`, `AaasEarlyExit`, `AaasShouldStop`,
   `AaasReachable.invariant`, `AaasReachable.step_or_stop`, and the non-vacuity witness
   `aaasReachable_init_witness`.
2. **Corner conformality of `(f - r)`**: general conformal right-angle preservation
   `conformal_preserves_right_angle`, application to `cos (a * z) - r(z)` at all four square
   corners (`square_corner_error_preserves_right_angle` and
   `square_corner_error_reval_preserves_right_angle`), and the `cos (2 * z)` non-critical corner
   witness `square_corner_cos_two_noncritical_witness`.

## Source correspondence

`p.tex`: Section 5 (lines 897–940, Fig. 16).

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Polynomial Set
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis

/-! ### 1. Opposite-Corner Initialization and Periodic Parameter Insertion -/

section SquareInitAndInsertion

/-- Initial two-parameter square subdivision `![0, 4]` (opposite corners `1 - I` and `-1 + I`). -/
def squareInitParams : Fin 2 → ℝ := ![0, 4]

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareInitParams`. -/
theorem squareInitParams_def : squareInitParams = ![0, (4 : ℝ)] := by rfl

/-- `squareInitParams` satisfies `IsStrictSquareParams`. -/
theorem isStrictSquareParams_squareInitParams : IsStrictSquareParams squareInitParams :=
  isStrictSquareParams_iff.mpr
    ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [squareInitParams_def],
      by simp [squareInitParams_def], by norm_num [squareInitParams_def]⟩

/-- Initial two opposite-corner support nodes `![1 - I, -1 + I]`. -/
def squareInitNodes : Fin 2 → ℂ := ![1 - Complex.I, -1 + Complex.I]

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareInitNodes`. -/
theorem squareInitNodes_def : squareInitNodes = ![1 - Complex.I, -1 + Complex.I] := by rfl

/-- Initial two opposite barycentric weights `![1, -1]`. -/
def squareInitWeights : Fin 2 → ℂ := ![1, (-1 : ℂ)]

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareInitWeights`. -/
theorem squareInitWeights_def : squareInitWeights = ![1, (-1 : ℂ)] := by rfl

/-- `squareNode squareInitParams` coincides with `squareInitNodes`. -/
theorem squareNode_squareInitParams_eq : squareNode squareInitParams = squareInitNodes := by
  ext j
  fin_cases j
  · rw [squareNode_apply, squareInitParams_def, squareInitNodes_def]
    change squareArcParam (![0, 4] 0) = ![1 - Complex.I, -1 + Complex.I] 0
    rw [Matrix.cons_val_zero, Matrix.cons_val_zero,
      squareArcParam_eq_base_of_mem_Ico (by norm_num),
      squareArcParamBase_eq_right (by norm_num)]
    exact Complex.ext (by norm_num) (by norm_num)
  · rw [squareNode_apply, squareInitParams_def, squareInitNodes_def]
    change squareArcParam (![0, 4] 1) = ![1 - Complex.I, -1 + Complex.I] 1
    rw [Matrix.cons_val_one, Matrix.cons_val_one,
      squareArcParam_eq_base_of_mem_Ico (by norm_num),
      squareArcParamBase_eq_left (by norm_num) (by norm_num)]
    exact Complex.ext (by norm_num) (by norm_num)

/-- Every weight of `squareInitWeights` is nonzero. -/
theorem activeSupport_squareInitWeights : activeSupport squareInitWeights = Finset.univ := by
  ext j; fin_cases j <;> simp [squareInitWeights_def]

/-- The initial opposite-corner fallback has constant nonzero cleared denominator
`C (2 - 2 * I)`. -/
theorem clearedDenomPoly_squareInit :
    barycentricDenPoly Finset.univ squareInitNodes squareInitWeights =
      Polynomial.C (2 - 2 * Complex.I) := by
  rw [squareInitNodes_def, squareInitWeights_def, barycentricDenPoly_fin_two_one_neg_one]
  congr 1
  ring

/-- The initial opposite-corner denominator never vanishes on `ℂ`. -/
theorem eval_clearedDenomPoly_squareInit (z : ℂ) :
    (barycentricDenPoly Finset.univ squareInitNodes squareInitWeights).eval z =
        2 - 2 * Complex.I ∧
      (barycentricDenPoly Finset.univ squareInitNodes squareInitWeights).eval z ≠ 0 := by
  rw [clearedDenomPoly_squareInit, Polynomial.eval_C]
  refine ⟨rfl, fun h ↦ ?_⟩
  have hre := congrArg Complex.re h
  norm_num at hre

/-- Insert `τNew` into periodic segment `i` of `τ`, wrapping `τNew ≥ 8` to `τNew - 8` at `0`. -/
noncomputable def insertSquareParam {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (τNew : ℝ) : Fin (n + 2) → ℝ :=
  if h : i.1 + 1 < n + 1 then Fin.insertNth ⟨i.1 + 1, Nat.lt_succ_of_lt h⟩ τNew τ
  else if τNew < 8 then Fin.insertNth (Fin.last (n + 1)) τNew τ
  else Fin.cons (τNew - 8) τ

/-- Definitional expansion of `Papers.arxiv_2305_03677.insertSquareParam`. -/
theorem insertSquareParam_def {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (τNew : ℝ) :
    insertSquareParam τ i τNew =
      if h : i.1 + 1 < n + 1 then Fin.insertNth ⟨i.1 + 1, Nat.lt_succ_of_lt h⟩ τNew τ
      else if τNew < 8 then Fin.insertNth (Fin.last (n + 1)) τNew τ
      else Fin.cons (τNew - 8) τ := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.insertSquareParam`. -/
@[simp, grind =]
theorem insertSquareParam_apply {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (τNew : ℝ) (k : Fin (n + 2)) :
    insertSquareParam τ i τNew k =
      ((if h : i.1 + 1 < n + 1 then Fin.insertNth ⟨i.1 + 1, Nat.lt_succ_of_lt h⟩ τNew τ
        else if τNew < 8 then Fin.insertNth (Fin.last (n + 1)) τNew τ
        else Fin.cons (τNew - 8) τ) : Fin (n + 2) → ℝ) k := by rfl

private lemma strictMono_insertNth_real_sq {n : ℕ} {f : Fin (n + 1) → ℝ} (hf : StrictMono f)
    (idx : Fin (n + 2)) {a : ℝ} (hlo : ∀ k : Fin (n + 1), k.1 < idx.1 → f k < a)
    (hhi : ∀ k : Fin (n + 1), idx.1 ≤ k.1 → a < f k) :
    StrictMono (Fin.insertNth (α := fun _ ↦ ℝ) idx a f) := by
  have hlt : ∀ k : Fin (n + 1), idx.succAbove k < idx → k.1 < idx.1 := fun k hk ↦ by
    by_contra! h
    rw [Fin.succAbove_of_le_castSucc idx k (Fin.le_def.mpr h)] at hk
    exact absurd hk (not_lt.mpr (Fin.le_def.mpr (by simp; omega)))
  have hgt : ∀ k : Fin (n + 1), idx < idx.succAbove k → idx.1 ≤ k.1 := fun k hk ↦ by
    by_contra! h
    rw [Fin.succAbove_of_castSucc_lt idx k (Fin.lt_def.mpr h)] at hk
    exact absurd hk (not_lt.mpr (Fin.le_def.mpr (by simp; omega)))
  intro p q hpq
  by_cases hp : p = idx
  · subst hp
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hpq.ne'
    simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hhi k (hgt k hpq)
  · by_cases hq : q = idx
    · subst hq
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hp
      simpa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using hlo k (hlt k hpq)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hp
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
      simpa [Fin.insertNth_apply_succAbove] using
        hf ((Fin.strictMono_succAbove idx).lt_iff_lt.mp hpq)

/-- Inserting `τNew ∈ (τ i, squareArcUpper τ i)` preserves `IsStrictSquareParams`. -/
theorem isStrictSquareParams_insertSquareParam {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : IsStrictSquareParams τ) (i : Fin (n + 1)) {τNew : ℝ}
    (hNew : τNew ∈ Set.Ioo (τ i) (squareArcUpper τ i)) :
    IsStrictSquareParams (insertSquareParam τ i τNew) := by
  rw [insertSquareParam_def]
  by_cases hi : i.1 + 1 < n + 1
  · rw [dite_eq_left hi, squareArcUpper_of_lt τ hi, Set.mem_Ioo] at *
    let idx : Fin (n + 2) := ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩
    have h0 : idx.succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt idx 0 (Fin.lt_def.mpr (by simp [idx]))
    have hl : idx.succAbove (Fin.last n) = Fin.last (n + 1) :=
      Fin.succAbove_of_le_castSucc idx (Fin.last n) (Fin.le_def.mpr (by simp [idx]; omega))
    refine isStrictSquareParams_iff.mpr ⟨strictMono_insertNth_real_sq hτ.strictMono idx
        (fun k hk ↦
          (hτ.strictMono.monotone (Fin.le_def.mpr (by dsimp [idx] at hk; omega))).trans_lt
            hNew.1)
        (fun k hk ↦ hNew.2.trans_le (hτ.strictMono.monotone (Fin.le_def.mpr hk))),
      by rw [← h0, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; exact hτ.zero_le,
      by rw [← hl, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; exact hτ.last_lt⟩
  · have hilast : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [dite_eq_right hi]
    subst hilast
    rw [squareArcUpper_last, Set.mem_Ioo] at hNew
    by_cases hlt : τNew < 8
    · rw [ite_eq_left hlt]
      let idx := Fin.last (n + 1)
      have h0 : idx.succAbove 0 = 0 :=
        Fin.succAbove_of_castSucc_lt idx 0 (Fin.lt_def.mpr (by simp [idx]))
      refine isStrictSquareParams_iff.mpr ⟨strictMono_insertNth_real_sq hτ.strictMono idx
          (fun k _ ↦ (hτ.strictMono.monotone (Fin.le_last k)).trans_lt hNew.1)
          (fun k hk ↦ absurd hk (by simp [idx]; omega)),
        by rw [← h0, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; exact hτ.zero_le,
        by rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]; exact hlt⟩
    · rw [ite_eq_right hlt]
      refine isStrictSquareParams_iff.mpr ⟨Fin.strictMono_iff_lt_succ.mpr fun p ↦ ?_,
        by simpa using sub_nonneg.mpr (not_lt.mp hlt), ?_⟩
      · induction p using Fin.cases with
        | zero =>
          simp only [Fin.castSucc_zero, Fin.cons_zero (α := fun _ ↦ ℝ), Fin.cons_succ]
          linarith [hNew.2]
        | succ q =>
          simp only [Fin.castSucc_succ, Fin.cons_succ]
          exact hτ.strictMono Fin.castSucc_lt_succ
      · rw [show Fin.last (n + 1) = (Fin.last n).succ from Fin.ext rfl, Fin.cons_succ]
        exact hτ.last_lt

private lemma range_fin_insertNth_sq {n : ℕ} (idx : Fin (n + 2)) (a : ℝ) (f : Fin (n + 1) → ℝ) :
    Set.range (Fin.insertNth idx a f) = insert a (Set.range f) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k = idx
    · exact Or.inl (hk ▸ Fin.insertNth_apply_same (α := fun _ ↦ ℝ) idx a f)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      exact Or.inr ⟨j, (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) idx a f j).symm⟩
  · rintro (hx | ⟨j, rfl⟩)
    · exact ⟨idx, hx ▸ Fin.insertNth_apply_same (α := fun _ ↦ ℝ) idx a f⟩
    · exact ⟨_, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) idx a f j⟩

/-- Support-node range identity for `insertSquareParam`, invariant under `8`-periodicity. -/
theorem range_squareNode_insertSquareParam {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (τNew : ℝ) :
    Set.range (squareNode (insertSquareParam τ i τNew)) =
      insert (squareArcParam τNew) (Set.range (squareNode τ)) := by
  have hr : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
      Set.range (squareNode g) = squareArcParam '' Set.range g :=
    fun _ _ ↦ by ext z; simp [squareNode_apply]
  rw [hr, hr, insertSquareParam_def]
  by_cases hi : i.1 + 1 < n + 1
  · rw [dite_eq_left hi, range_fin_insertNth_sq, Set.image_insert_eq]
  · rw [dite_eq_right hi]
    by_cases hlt : τNew < 8
    · rw [ite_eq_left hlt, range_fin_insertNth_sq, Set.image_insert_eq]
    · rw [ite_eq_right hlt, show Set.range (Fin.cons (τNew - 8) τ) =
          insert (τNew - 8) (Set.range τ) by ext y; simp [Fin.exists_fin_succ],
        Set.image_insert_eq, squareArcParam_sub_eight]

end SquareInitAndInsertion

/-! ### 2. `aaas` Bad-Pole Filter, Loop Invariant, and Non-Vacuity Witness -/

section AaasLoop

/-- `aaas` `mero`-selected bad-pole predicate: on `unitSquareBoundary` if `mero = true`, and on
`unitSquareClosed` if `mero = false`. -/
def HasBadPoleInSquare (mero : Bool) {m : ℕ} (s w : Fin m → ℂ) : Prop :=
  ∃ z ∈ (if mero then unitSquareBoundary else unitSquareClosed),
    (barycentricDenPoly (activeSupport w) s w).eval z = 0

/-- Definitional expansion of `Papers.arxiv_2305_03677.HasBadPoleInSquare`. -/
theorem hasBadPoleInSquare_def (mero : Bool) {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleInSquare mero s w =
      ∃ z ∈ (if mero then unitSquareBoundary else unitSquareClosed),
        (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by rfl

/-- When `mero = false`, `HasBadPoleInSquare false` checks `unitSquareClosed`. -/
@[simp, grind =]
theorem hasBadPoleInSquare_false_iff {m : ℕ} {s w : Fin m → ℂ} :
    HasBadPoleInSquare false s w ↔
      ∃ z ∈ unitSquareClosed, (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by
  rw [hasBadPoleInSquare_def]; simp

/-- When `mero = true`, `HasBadPoleInSquare true` checks `unitSquareBoundary`. -/
@[simp, grind =]
theorem hasBadPoleInSquare_true_iff {m : ℕ} {s w : Fin m → ℂ} :
    HasBadPoleInSquare true s w ↔
      ∃ z ∈ unitSquareBoundary, (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by
  rw [hasBadPoleInSquare_def]; simp

/-- The zero weight vector always satisfies `HasBadPoleInSquare`. -/
theorem hasBadPoleInSquare_zero_weights (mero : Bool) {m : ℕ} (s : Fin m → ℂ) :
    HasBadPoleInSquare mero s 0 := by
  cases mero
  · exact hasBadPoleInSquare_false_iff.mpr
      ⟨0, by simp, by simp [activeSupport_zero]⟩
  · exact hasBadPoleInSquare_true_iff.mpr
      ⟨1, by simp, by simp [activeSupport_zero]⟩

/-- Absence of bad poles in the square forces nonzero weights and nonempty active support. -/
theorem w_ne_zero_of_not_hasBadPoleInSquare (mero : Bool) {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ HasBadPoleInSquare mero s w) : w ≠ 0 ∧ (activeSupport w).Nonempty :=
  have hw : w ≠ 0 := fun h0 ↦ hpole (h0 ▸ hasBadPoleInSquare_zero_weights mero s)
  ⟨hw, activeSupport_nonempty_of_ne_zero hw⟩

private lemma not_hasBadPoleInSquare_boundary_of_not (mero : Bool) {m : ℕ} {s w : Fin m → ℂ}
    (h : ¬ HasBadPoleInSquare mero s w) :
    ∀ z ∈ unitSquareBoundary, (barycentricDenPoly (activeSupport w) s w).eval z ≠ 0 := by
  cases mero
  · rw [hasBadPoleInSquare_false_iff] at h
    exact fun z hz h0 ↦ h ⟨z, unitSquareBoundary_subset_unitSquareClosed hz, h0⟩
  · rw [hasBadPoleInSquare_true_iff] at h
    exact fun z hz h0 ↦ h ⟨z, hz, h0⟩

/-- The opposite-corner initialization `(squareNode squareInitParams, squareInitWeights)` has no
bad poles for either `mero` setting. -/
theorem not_hasBadPoleInSquare_squareInit (mero : Bool) :
    ¬ HasBadPoleInSquare mero (squareNode squareInitParams) squareInitWeights := by
  rw [squareNode_squareInitParams_eq]
  cases mero <;> [rw [hasBadPoleInSquare_false_iff]; rw [hasBadPoleInSquare_true_iff]] <;>
    rintro ⟨z, -, hz⟩ <;> rw [activeSupport_squareInitWeights] at hz <;>
    exact (eval_clearedDenomPoly_squareInit z).2 hz

/-- Pole-freeness yields an open neighborhood of `unitSquareClosed` (for `mero = false`) or
`unitSquareBoundary` (for `mero = true`) on which `barycentricPolyQuot (activeSupport w)` is
analytic. -/
theorem analyticOnNhd_eval_of_not_hasBadPoleInSquare (mero : Bool) {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ HasBadPoleInSquare mero s w) (f : Fin m → ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧
      (if mero then unitSquareBoundary else unitSquareClosed) ⊆ U ∧
      AnalyticOnNhd ℂ (barycentricPolyQuot (activeSupport w) s w f) U := by
  refine ⟨{z : ℂ | (barycentricDenPoly (activeSupport w) s w).eval z ≠ 0},
    isOpen_ne.preimage (barycentricDenPoly (activeSupport w) s w).continuous, ?_,
    fun _ hz ↦ analyticAt_barycentricPolyQuot f hz⟩
  cases mero
  · rw [hasBadPoleInSquare_false_iff] at hpole
    exact fun z hz h0 ↦ hpole ⟨z, hz, h0⟩
  · rw [hasBadPoleInSquare_true_iff] at hpole
    exact fun z hz h0 ↦ hpole ⟨z, hz, h0⟩

/-- Flattened periodic square sample grid `Fin ((n + 1) * aaaxSamplePerInterval (n + 1)) → ℂ`. -/
noncomputable def aaasSampleFlat {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    Fin ((n + 1) * aaaxSamplePerInterval (n + 1)) → ℂ :=
  squareSampleGrid τ (aaaxSamplePerInterval (n + 1)) ∘ finProdFinEquiv.symm

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasSampleFlat`. -/
theorem aaasSampleFlat_def {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    aaasSampleFlat τ =
      squareSampleGrid τ (aaaxSamplePerInterval (n + 1)) ∘ finProdFinEquiv.symm := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.aaasSampleFlat`. -/
@[simp, grind =]
theorem aaasSampleFlat_apply {n : ℕ} (τ : Fin (n + 1) → ℝ)
    (r : Fin ((n + 1) * aaaxSamplePerInterval (n + 1))) :
    aaasSampleFlat τ r =
      squareSampleGrid τ (aaaxSamplePerInterval (n + 1)) (finProdFinEquiv.symm r) := by rfl

/-- Unit-norm complex Loewner minimal singular-vector weights on `n + 1` square support nodes. -/
noncomputable def aaasWeights {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℂ :=
  (barycentricLoewnerMinimizer (aaasSampleFlat τ) (f ∘ aaasSampleFlat τ)
    (squareNode τ) (f ∘ squareNode τ)).ofLp

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasWeights`. -/
theorem aaasWeights_def {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) :
    aaasWeights f τ =
      (barycentricLoewnerMinimizer (aaasSampleFlat τ) (f ∘ aaasSampleFlat τ)
        (squareNode τ) (f ∘ squareNode τ)).ofLp := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.aaasWeights`. -/
@[simp, grind =]
theorem aaasWeights_apply {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    aaasWeights f τ j =
      (barycentricLoewnerMinimizer (aaasSampleFlat τ) (f ∘ aaasSampleFlat τ)
        (squareNode τ) (f ∘ squareNode τ)).ofLp j := by rfl

/-- `aaasWeights f τ` has unit Euclidean `2`-norm. -/
theorem norm_toLp_aaasWeights {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) :
    ‖WithLp.toLp 2 (aaasWeights f τ)‖ = 1 :=
  norm_barycentricLoewnerMinimizer _ _ _ _

/-- Greedy index maximizing `‖f(z) - r(z)‖` over `Fin (n + 1) × Fin p` on the unit square. -/
noncomputable def aaasGreedyIndex {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℂ) (p : ℕ) (hp : 0 < p) : Fin (n + 1) × Fin p :=
  @Classical.choose _ _ (@exists_eq_circleGridMaxError (Fin (n + 1) × Fin p) _ ⟨(0, ⟨0, hp⟩)⟩ f
    (barycentricReval (activeSupport w) (squareNode τ) w (f ∘ squareNode τ))
    (squareSampleGrid τ p))

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasGreedyIndex`. -/
theorem aaasGreedyIndex_def {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℂ)
    (p : ℕ) (hp : 0 < p) :
    aaasGreedyIndex f τ w p hp =
      @Classical.choose _ _ (@exists_eq_circleGridMaxError (Fin (n + 1) × Fin p) _ ⟨(0, ⟨0, hp⟩)⟩
        f (barycentricReval (activeSupport w) (squareNode τ) w (f ∘ squareNode τ))
        (squareSampleGrid τ p)) := by rfl

/-- `aaasGreedyIndex` maximizes the sample error over `squareSampleGrid τ p`. -/
theorem aaasGreedyIndex_maximizes {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℂ) (p : ℕ) (hp : 0 < p) (ik' : Fin (n + 1) × Fin p) :
    ‖f (squareSampleGrid τ p ik') - barycentricReval (activeSupport w) (squareNode τ) w
        (f ∘ squareNode τ) (squareSampleGrid τ p ik')‖ ≤
      ‖f (squareSampleGrid τ p (aaasGreedyIndex f τ w p hp)) - barycentricReval (activeSupport w)
        (squareNode τ) w (f ∘ squareNode τ)
        (squareSampleGrid τ p (aaasGreedyIndex f τ w p hp))‖ := by
  have hs := @Classical.choose_spec _ _ (@exists_eq_circleGridMaxError (Fin (n + 1) × Fin p) _
    ⟨(0, ⟨0, hp⟩)⟩ f (barycentricReval (activeSupport w) (squareNode τ) w (f ∘ squareNode τ))
    (squareSampleGrid τ p))
  rw [← aaasGreedyIndex_def f τ w p hp] at hs
  rw [hs]
  exact @norm_sub_le_circleGridMaxError (Fin (n + 1) × Fin p) _ ⟨(0, ⟨0, hp⟩)⟩ _ _ _ ik'

/-- `∞`-norm sample error at step `n + 1` via `barycentricReval (activeSupport (aaasWeights f τ))`.
-/
noncomputable def aaasStepError {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) : ℝ :=
  @circleGridMaxError _ _ ⟨(0, ⟨0, aaaxSamplePerInterval_pos (n + 1)⟩)⟩ f
    (barycentricReval (activeSupport (aaasWeights f τ)) (squareNode τ) (aaasWeights f τ)
      (f ∘ squareNode τ)) (squareSampleGrid τ (aaaxSamplePerInterval (n + 1)))

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasStepError`. -/
theorem aaasStepError_def {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) :
    aaasStepError f τ =
      @circleGridMaxError _ _ ⟨(0, ⟨0, aaaxSamplePerInterval_pos (n + 1)⟩)⟩ f
        (barycentricReval (activeSupport (aaasWeights f τ)) (squareNode τ) (aaasWeights f τ)
          (f ∘ squareNode τ)) (squareSampleGrid τ (aaaxSamplePerInterval (n + 1))) := by rfl

/-- `aaasStepError f τ` is nonnegative. -/
theorem aaasStepError_nonneg {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) :
    0 ≤ aaasStepError f τ :=
  @circleGridMaxError_nonneg _ _ ⟨(0, ⟨0, aaaxSamplePerInterval_pos (n + 1)⟩)⟩ _ _ _

/-- Combined support and sample function values at step `n + 1` for `aaas`. -/
noncomputable def aaasGridVals {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) :
    Fin (n + 1) ⊕ (Fin (n + 1) × Fin (aaaxSamplePerInterval (n + 1))) → ℂ :=
  Sum.elim (f ∘ squareNode τ) (f ∘ squareSampleGrid τ (aaaxSamplePerInterval (n + 1)))

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasGridVals`. -/
theorem aaasGridVals_def {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) :
    aaasGridVals f τ =
      Sum.elim (f ∘ squareNode τ) (f ∘ squareSampleGrid τ (aaaxSamplePerInterval (n + 1))) := by
  rfl

/-- Running maximum magnitude `fmax` over square support and sample nodes at step `n + 1`. -/
noncomputable def aaasFmax {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ.image fun r ↦ ‖aaasGridVals f τ r‖).max' (Finset.univ_nonempty.image _)

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasFmax`. -/
theorem aaasFmax_def {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ) :
    aaasFmax f τ =
      (Finset.univ.image fun r ↦ ‖aaasGridVals f τ r‖).max' (Finset.univ_nonempty.image _) := by
  rfl

/-- Every support value `‖f (squareNode τ j)‖` is bounded by `aaasFmax f τ`. -/
theorem norm_apply_support_le_aaasFmax {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ‖f (squareNode τ j)‖ ≤ aaasFmax f τ :=
  aaasFmax_def f τ ▸ Finset.le_max' _ (‖aaasGridVals f τ (Sum.inl j)‖)
    (Finset.mem_image.mpr ⟨Sum.inl j, Finset.mem_univ _, rfl⟩)

/-- Every sample value is bounded by `aaasFmax f τ`. -/
theorem norm_apply_sample_le_aaasFmax {n : ℕ} (f : ℂ → ℂ) (τ : Fin (n + 1) → ℝ)
    (ik : Fin (n + 1) × Fin (aaaxSamplePerInterval (n + 1))) :
    ‖f (squareSampleGrid τ (aaaxSamplePerInterval (n + 1)) ik)‖ ≤ aaasFmax f τ :=
  aaasFmax_def f τ ▸ Finset.le_max' _ (‖aaasGridVals f τ (Sum.inr ik)‖)
    (Finset.mem_image.mpr ⟨Sum.inr ik, Finset.mem_univ _, rfl⟩)

/-- Initial 12-point grid (`squareInitParams`, `p = 5`) on `unitSquareBoundary`. -/
noncomputable def aaasInitGrid : Fin 2 ⊕ (Fin 2 × Fin 5) → ℂ :=
  Sum.elim (squareNode squareInitParams) (squareSampleGrid squareInitParams 5)

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasInitGrid`. -/
theorem aaasInitGrid_def :
    aaasInitGrid =
      Sum.elim (squareNode squareInitParams) (squareSampleGrid squareInitParams 5) := by rfl

/-- Every point of `aaasInitGrid` lies on `unitSquareBoundary`. -/
theorem aaasInitGrid_mem_unitSquareBoundary (r : Fin 2 ⊕ (Fin 2 × Fin 5)) :
    aaasInitGrid r ∈ unitSquareBoundary := by
  cases r with
  | inl j => exact squareNode_mem_unitSquareBoundary _ j
  | inr ik => exact squareSampleGrid_mem_unitSquareBoundary _ 5 ik

/-- Mean of `f` over the 12-point initial unit-square grid `aaasInitGrid`. -/
noncomputable def aaasInitMean (f : ℂ → ℂ) : ℂ :=
  (∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), f (aaasInitGrid r)) / 12

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasInitMean`. -/
theorem aaasInitMean_def (f : ℂ → ℂ) :
    aaasInitMean f = (∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), f (aaasInitGrid r)) / 12 := by rfl

/-- Sample standard deviation of `f` over the 12-point initial grid `aaasInitGrid`. -/
noncomputable def aaasInitStd (f : ℂ → ℂ) : ℝ :=
  Real.sqrt ((∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), ‖f (aaasInitGrid r) - aaasInitMean f‖ ^ 2) / 11)

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaasInitStd`. -/
theorem aaasInitStd_def (f : ℂ → ℂ) :
    aaasInitStd f =
      Real.sqrt ((∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), ‖f (aaasInitGrid r) - aaasInitMean f‖ ^ 2) / 11) :=
  by rfl

/-- `aaasInitStd f` is always nonnegative. -/
theorem aaasInitStd_nonneg (f : ℂ → ℂ) : 0 ≤ aaasInitStd f := Real.sqrt_nonneg _

/-- `aaasInitStd f = 0` iff `f` takes the constant value `aaasInitMean f` on `aaasInitGrid`. -/
theorem aaasInitStd_eq_zero_iff (f : ℂ → ℂ) :
    aaasInitStd f = 0 ↔ ∀ r, f (aaasInitGrid r) = aaasInitMean f := by
  have hnn : 0 ≤ (∑ r, ‖f (aaasInitGrid r) - aaasInitMean f‖ ^ 2) / 11 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  rw [aaasInitStd_def, Real.sqrt_eq_zero hnn, div_eq_zero_iff, or_iff_left (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Pre-loop constant early-exit condition for `aaas`. -/
def AaasEarlyExit (deg : ℕ) (tol : ℝ) (f : ℂ → ℂ) : Prop :=
  deg = 0 ∨ aaasInitStd f = 0 ∨ aaasInitStd f ≤ tol * ‖aaasInitMean f‖

/-- Definitional expansion of `Papers.arxiv_2305_03677.AaasEarlyExit`. -/
theorem aaasEarlyExit_def (deg : ℕ) (tol : ℝ) (f : ℂ → ℂ) :
    AaasEarlyExit deg tol f =
      (deg = 0 ∨ aaasInitStd f = 0 ∨ aaasInitStd f ≤ tol * ‖aaasInitMean f‖) := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.AaasEarlyExit`. -/
@[simp, grind =]
theorem aaasEarlyExit_iff {deg : ℕ} {tol : ℝ} {f : ℂ → ℂ} :
    AaasEarlyExit deg tol f ↔
      deg = 0 ∨ aaasInitStd f = 0 ∨ aaasInitStd f ≤ tol * ‖aaasInitMean f‖ := by rfl

/-- Constant degree-`0` approximant on `AaasEarlyExit` with `¬ HasBadPoleInSquare mero ![1] ![1]`.
-/
theorem aaasEarlyExit_const_approximant (mero : Bool) {deg : ℕ} {tol : ℝ} {f : ℂ → ℂ}
    (h : AaasEarlyExit deg tol f) :
    let s : Fin 1 → ℂ := ![1]
    let w : Fin 1 → ℂ := ![1]
    let r : ℂ → ℂ := barycentricPolyQuot (activeSupport w) s w (fun _ ↦ aaasInitMean f)
    let rReval : ℂ → ℂ := barycentricReval (activeSupport w) s w (fun _ ↦ aaasInitMean f)
    ¬ HasBadPoleInSquare mero s w ∧
      (barycentricNumPoly (activeSupport w) s w (fun _ ↦ aaasInitMean f)).natDegree = 0 ∧
      (barycentricDenPoly (activeSupport w) s w).natDegree = 0 ∧
      (∀ z : ℂ, r z = aaasInitMean f) ∧ (∀ z : ℂ, rReval z = aaasInitMean f) ∧
      (∀ z : ℂ, AnalyticAt ℂ r z) ∧
      (deg = 0 ∨ (∀ i, r (aaasInitGrid i) = f (aaasInitGrid i)) ∨
        (aaasInitStd f ≤ tol * ‖aaasInitMean f‖ ∧
          ∀ i, ‖f (aaasInitGrid i) - r (aaasInitGrid i)‖ ≤ Real.sqrt 11 * aaasInitStd f)) := by
  intro s w r rReval
  have hsup : activeSupport w = Finset.univ := by ext j; fin_cases j; simp [w]
  have hden : ∀ z : ℂ, (barycentricDenPoly (activeSupport w) s w).eval z = 1 :=
    fun z ↦ by rw [hsup, barycentricDenPoly_def]; simp [s, w]
  have hbad : ¬ HasBadPoleInSquare mero s w := by
    cases mero <;> [rw [hasBadPoleInSquare_false_iff]; rw [hasBadPoleInSquare_true_iff]] <;>
      rintro ⟨z, -, hz⟩ <;> exact one_ne_zero (hden z ▸ hz)
  have hr : ∀ z : ℂ, r z = aaasInitMean f :=
    fun z ↦ barycentricPolyQuot_const _ (by rw [hden z]; exact one_ne_zero)
  refine ⟨hbad, hsup ▸ Nat.eq_zero_of_le_zero ((barycentricNumPoly_natDegree_le _ _ _ _).trans
      (by simp)), hsup ▸ Nat.eq_zero_of_le_zero ((barycentricDenPoly_natDegree_le _ _ _).trans
      (by simp)), hr, fun z ↦ (barycentricReval_activeSupport_eq_barycentricPolyQuot
      (fun a _ b _ _ ↦ Subsingleton.elim a b) _ z).trans (hr z),
    fun z ↦ analyticAt_barycentricPolyQuot _ (by rw [hden z]; exact one_ne_zero), ?_⟩
  rcases h with hdeg | h0 | hrel
  · exact Or.inl hdeg
  · exact Or.inr (Or.inl fun i ↦ by rw [hr, (aaasInitStd_eq_zero_iff f).mp h0 i])
  · refine Or.inr (Or.inr ⟨hrel, fun i ↦ ?_⟩)
    rw [hr, aaasInitStd_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11),
      mul_div_cancel₀ _ (by norm_num : (11 : ℝ) ≠ 0), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j ↦ ‖f (aaasInitGrid j) - aaasInitMean f‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))

/-- Stopping criterion for `aaas` main loop, reusing `AaaxShouldStop`. -/
def AaasShouldStop (deg : ℕ) (tol : ℝ) (m m0 : ℕ) (bad : Prop) (err err0 fmax : ℝ) : Prop :=
  AaaxShouldStop deg tol m m0 bad err err0 fmax

/-- Definitional expansion of `Papers.arxiv_2305_03677.AaasShouldStop`. -/
theorem aaasShouldStop_def (deg : ℕ) (tol : ℝ) (m m0 : ℕ) (bad : Prop) (err err0 fmax : ℝ) :
    AaasShouldStop deg tol m m0 bad err err0 fmax =
      AaaxShouldStop deg tol m m0 bad err err0 fmax := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.AaasShouldStop`. -/
@[simp, grind =]
theorem aaasShouldStop_iff {deg : ℕ} {tol : ℝ} {m m0 : ℕ} {bad : Prop}
    {err err0 fmax : ℝ} :
    AaasShouldStop deg tol m m0 bad err err0 fmax ↔
      (¬ bad ∧ 0 < fmax ∧ err ≤ tol * fmax) ∨ m = deg + 1 ∨
        (m - m0 ≥ 10 ∧ 0 < fmax ∧ 100 * err0 < fmax) := by
  rw [aaasShouldStop_def, aaaxShouldStop_iff]

/-- Reachability for `aaas` states `(n, τ, n0, τ0, w0, err0)`. -/
inductive AaasReachable (f : ℂ → ℂ) (mero : Bool) (deg : ℕ) (tol : ℝ) :
    ∀ (n : ℕ), (Fin (n + 1) → ℝ) → ∀ (n0 : ℕ), (Fin (n0 + 1) → ℝ) → (Fin (n0 + 1) → ℂ) → ℝ → Prop
  | init (hloop : ¬ AaasEarlyExit deg tol f) :
      AaasReachable f mero deg tol 1 squareInitParams 1 squareInitParams squareInitWeights
        (aaasInitStd f)
  | step_save {n : ℕ} {τ : Fin (n + 1) → ℝ} {n0 : ℕ} {τ0 : Fin (n0 + 1) → ℝ}
      {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
      (hreach : AaasReachable f mero deg tol n τ n0 τ0 w0 err0)
      (hgood : ¬ HasBadPoleInSquare mero (squareNode τ) (aaasWeights f τ))
      (herr : aaasStepError f τ < err0)
      (hcont : ¬ AaasShouldStop deg tol (n + 1) (n + 1) False
        (aaasStepError f τ) (aaasStepError f τ) (aaasFmax f τ)) :
      AaasReachable f mero deg tol (n + 1) (insertSquareParam τ
        (aaasGreedyIndex f τ (aaasWeights f τ) (aaaxSamplePerInterval (n + 1))
          (aaaxSamplePerInterval_pos (n + 1))).1
        (squareSampleParam τ (aaaxSamplePerInterval (n + 1)) (aaasGreedyIndex f τ (aaasWeights f τ)
          (aaaxSamplePerInterval (n + 1)) (aaaxSamplePerInterval_pos (n + 1)))))
        n τ (aaasWeights f τ) (aaasStepError f τ)
  | step_keep {n : ℕ} {τ : Fin (n + 1) → ℝ} {n0 : ℕ} {τ0 : Fin (n0 + 1) → ℝ}
      {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
      (hreach : AaasReachable f mero deg tol n τ n0 τ0 w0 err0)
      (hskip : HasBadPoleInSquare mero (squareNode τ) (aaasWeights f τ) ∨
        err0 ≤ aaasStepError f τ)
      (hcont : ¬ AaasShouldStop deg tol (n + 1) (n0 + 1)
        (HasBadPoleInSquare mero (squareNode τ) (aaasWeights f τ))
        (aaasStepError f τ) err0 (aaasFmax f τ)) :
      AaasReachable f mero deg tol (n + 1) (insertSquareParam τ
        (aaasGreedyIndex f τ (aaasWeights f τ) (aaaxSamplePerInterval (n + 1))
          (aaaxSamplePerInterval_pos (n + 1))).1
        (squareSampleParam τ (aaaxSamplePerInterval (n + 1)) (aaasGreedyIndex f τ (aaasWeights f τ)
          (aaaxSamplePerInterval (n + 1)) (aaaxSamplePerInterval_pos (n + 1)))))
        n0 τ0 w0 err0
  | finish_save {n : ℕ} {τ : Fin (n + 1) → ℝ} {n0 : ℕ} {τ0 : Fin (n0 + 1) → ℝ}
      {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
      (hreach : AaasReachable f mero deg tol n τ n0 τ0 w0 err0)
      (hgood : ¬ HasBadPoleInSquare mero (squareNode τ) (aaasWeights f τ))
      (herr : aaasStepError f τ < err0) :
      AaasReachable f mero deg tol n τ n τ (aaasWeights f τ) (aaasStepError f τ)

/-- **Continuum Unit-Square AAA Invariant Theorem** for `AaasReachable`. -/
theorem AaasReachable.invariant {f : ℂ → ℂ} {mero : Bool} {deg : ℕ} {tol : ℝ} {n : ℕ}
    {τ : Fin (n + 1) → ℝ} {n0 : ℕ} {τ0 : Fin (n0 + 1) → ℝ} {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
    (h : AaasReachable f mero deg tol n τ n0 τ0 w0 err0) :
    ¬ AaasEarlyExit deg tol f ∧ 1 ≤ n ∧ n ≤ deg ∧ IsStrictSquareParams τ ∧
      (∀ (ik : Fin (n + 1) × Fin (aaaxSamplePerInterval (n + 1))) (j : Fin (n + 1)),
        squareSampleGrid τ (aaaxSamplePerInterval (n + 1)) ik ∈ unitSquareBoundary ∧
          squareSampleGrid τ (aaaxSamplePerInterval (n + 1)) ik ≠ squareNode τ j) ∧
      1 ≤ n0 ∧ n0 ≤ n ∧ IsStrictSquareParams τ0 ∧ 0 ≤ err0 ∧ err0 ≤ aaasInitStd f ∧
      ¬ HasBadPoleInSquare mero (squareNode τ0) w0 ∧ w0 ≠ 0 ∧ (activeSupport w0).Nonempty ∧
      (∀ j : Fin (n0 + 1), w0 j ≠ 0 →
        barycentricReval (activeSupport w0) (squareNode τ0) w0 (f ∘ squareNode τ0)
          (squareNode τ0 j) = f (squareNode τ0 j)) ∧
      (∀ (p : ℕ) (ik : Fin (n0 + 1) × Fin p),
        barycentricDen Finset.univ (squareNode τ0) w0 (squareSampleGrid τ0 p ik) ≠ 0) ∧
      (if mero then
        (∃ U : Set ℂ, IsOpen U ∧ unitSquareBoundary ⊆ U ∧ AnalyticOnNhd ℂ
          (barycentricReval (activeSupport w0) (squareNode τ0) w0 (f ∘ squareNode τ0)) U) ∧
          ContinuousOn (barycentricReval (activeSupport w0) (squareNode τ0) w0
            (f ∘ squareNode τ0)) unitSquareBoundary
      else
        (∃ U : Set ℂ, IsOpen U ∧ unitSquareClosed ⊆ U ∧ AnalyticOnNhd ℂ
          (barycentricReval (activeSupport w0) (squareNode τ0) w0 (f ∘ squareNode τ0)) U) ∧
          ContinuousOn (barycentricReval (activeSupport w0) (squareNode τ0) w0
            (f ∘ squareNode τ0)) unitSquareClosed) := by
  have hcore : ¬ AaasEarlyExit deg tol f ∧ 1 ≤ n ∧ n ≤ deg ∧ IsStrictSquareParams τ ∧
      1 ≤ n0 ∧ n0 ≤ n ∧ IsStrictSquareParams τ0 ∧ 0 ≤ err0 ∧ err0 ≤ aaasInitStd f ∧
      ¬ HasBadPoleInSquare mero (squareNode τ0) w0 := by
    induction h with
    | init hloop =>
      exact ⟨hloop, le_rfl, Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hloop (Or.inl h0),
        isStrictSquareParams_squareInitParams, le_rfl, le_rfl,
        isStrictSquareParams_squareInitParams, aaasInitStd_nonneg f, le_rfl,
        not_hasBadPoleInSquare_squareInit mero⟩
    | @step_save m τc _ _ _ _ _ hgood herr hcont ih =>
      rcases ih with ⟨hloop, hm, hdeg, hτ, _, _, _, _, herr0, _⟩
      have hne : m + 1 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      exact ⟨hloop, by omega, by omega, isStrictSquareParams_insertSquareParam hτ _
        (squareSampleParam_mem_Ioo hτ _ _),
        hm, Nat.le_succ m, hτ, aaasStepError_nonneg f τc, herr.le.trans herr0, hgood⟩
    | @step_keep m τc _ _ _ _ _ _ hcont ih =>
      rcases ih with ⟨hloop, hm, hdeg, hτ, hn0, hle, hτ0, herr0_nn, herr0, hgood0⟩
      have hne : m + 1 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      exact ⟨hloop, by omega, by omega, isStrictSquareParams_insertSquareParam hτ _
        (squareSampleParam_mem_Ioo hτ _ _),
        hn0, Nat.le_succ_of_le hle, hτ0, herr0_nn, herr0, hgood0⟩
    | finish_save _ hgood herr ih =>
      rcases ih with ⟨hloop, hm, hdeg, hτ, _, _, _, _, herr0, _⟩
      exact ⟨hloop, hm, hdeg, hτ, hm, le_rfl, hτ,
        aaasStepError_nonneg f _, herr.le.trans herr0, hgood⟩
  rcases hcore with ⟨hloop, hn, hdeg, hτ, hn0, hle, hτ0, herr0_nn, herr0, hgood0⟩
  obtain ⟨hw_ne, hsupp⟩ := w_ne_zero_of_not_hasBadPoleInSquare mero hgood0
  have hinj0 : Set.InjOn (squareNode τ0) (activeSupport w0) := hτ0.node_injective.injOn
  have hreq : barycentricReval (activeSupport w0) (squareNode τ0) w0 (f ∘ squareNode τ0) =
      barycentricPolyQuot (activeSupport w0) (squareNode τ0) w0 (f ∘ squareNode τ0) :=
    funext (barycentricReval_activeSupport_eq_barycentricPolyQuot hinj0 (f ∘ squareNode τ0))
  have hden : ∀ (p : ℕ) (ik : Fin (n0 + 1) × Fin p),
      barycentricDen Finset.univ (squareNode τ0) w0 (squareSampleGrid τ0 p ik) ≠ 0 := fun p ik ↦ by
    have hp : (barycentricDenPoly (activeSupport w0) (squareNode τ0) w0).eval
        (squareSampleGrid τ0 p ik) ≠ 0 :=
      not_hasBadPoleInSquare_boundary_of_not mero hgood0 _
        (squareSampleGrid_mem_unitSquareBoundary τ0 p ik)
    have hn' : squareSampleGrid τ0 p ik ∉ squareNode τ0 '' ↑(activeSupport w0) := fun ⟨j, _, hj⟩ ↦
      squareSampleGrid_ne_squareNode hτ0 p ik j hj.symm
    have hd := mt (barycentricDenPoly_eval_eq_zero_iff w0 hn').mpr hp
    rwa [barycentricDen_activeSupport] at hd
  refine ⟨hloop, hn, hdeg, hτ, fun ik j ↦ ⟨squareSampleGrid_mem_unitSquareBoundary τ _ ik,
      squareSampleGrid_ne_squareNode hτ _ ik j⟩,
    hn0, hle, hτ0, herr0_nn, herr0, hgood0, hw_ne, hsupp,
    fun j hwj ↦ barycentricReval_activeSupport_node hinj0 (f ∘ squareNode τ0) hwj, hden, ?_⟩
  obtain ⟨U, hUo, hUs, hUa⟩ :=
    analyticOnNhd_eval_of_not_hasBadPoleInSquare mero hgood0 (f ∘ squareNode τ0)
  cases mero with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hUs ⊢
    rw [hreq]
    exact ⟨⟨U, hUo, hUs, hUa⟩, (hUa.mono hUs).continuousOn⟩
  | true =>
    simp only [↓reduceIte] at hUs ⊢
    rw [hreq]
    exact ⟨⟨U, hUo, hUs, hUa⟩, (hUa.mono hUs).continuousOn⟩

/-- Progress-or-termination dichotomy for `AaasReachable`. -/
theorem AaasReachable.step_or_stop {f : ℂ → ℂ} {mero : Bool} {deg : ℕ} {tol : ℝ} {n : ℕ}
    {τ : Fin (n + 1) → ℝ} {n0 : ℕ} {τ0 : Fin (n0 + 1) → ℝ} {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
    (h : AaasReachable f mero deg tol n τ n0 τ0 w0 err0) :
    (∃ (n0' : ℕ) (τ0' : Fin (n0' + 1) → ℝ) (w0' : Fin (n0' + 1) → ℂ) (err0' : ℝ),
        AaasReachable f mero deg tol n τ n0' τ0' w0' err0' ∧
        AaasShouldStop deg tol (n + 1) (n0' + 1)
          (HasBadPoleInSquare mero (squareNode τ) (aaasWeights f τ))
          (aaasStepError f τ) err0' (aaasFmax f τ)) ∨
      ∃ (τ' : Fin (n + 2) → ℝ) (n0' : ℕ) (τ0' : Fin (n0' + 1) → ℝ)
          (w0' : Fin (n0' + 1) → ℂ) (err0' : ℝ),
        AaasReachable f mero deg tol (n + 1) τ' n0' τ0' w0' err0' := by
  let err := aaasStepError f τ
  let bad := HasBadPoleInSquare mero (squareNode τ) (aaasWeights f τ)
  by_cases hc : ¬ bad ∧ err < err0
  · by_cases hs : AaasShouldStop deg tol (n + 1) (n + 1) bad err err (aaasFmax f τ)
    · exact Or.inl ⟨n, τ, aaasWeights f τ, err, AaasReachable.finish_save h hc.1 hc.2, hs⟩
    · exact Or.inr ⟨_, _, _, _, _, AaasReachable.step_save h hc.1 hc.2
        (by rw [eq_false hc.1] at hs; exact hs)⟩
  · have hskip : bad ∨ err0 ≤ err := by rwa [not_and_or, not_not, not_lt] at hc
    by_cases hs : AaasShouldStop deg tol (n + 1) (n0 + 1) bad err err0 (aaasFmax f τ)
    · exact Or.inl ⟨n0, τ0, w0, err0, h, hs⟩
    · exact Or.inr ⟨_, _, _, _, _, AaasReachable.step_keep h hskip hs⟩

private lemma squareSampleGrid_init_neg (p : ℕ) (k : Fin p) :
    squareSampleGrid squareInitParams p (1, k) =
      -squareSampleGrid squareInitParams p (0, k) := by
  simp only [squareSampleGrid_apply, squareSampleParam_apply, squareArcGap_apply]
  rw [squareArcUpper_of_lt _ (by decide : (0 : Fin 2).1 + 1 < 2),
    show (1 : Fin 2) = Fin.last 1 from rfl, squareArcUpper_last]
  have h0 : squareInitParams 0 = 0 := by rw [squareInitParams_def]; rfl
  have h1 : squareInitParams (Fin.last 1) = 4 := by rw [squareInitParams_def]; rfl
  have h0' : squareInitParams ⟨(0 : Fin 2).1 + 1, by decide⟩ = 4 := h1
  rw [h0, h1, h0']
  rw [show (4 : ℝ) + ((k.1 : ℝ) + 1) / ((p : ℝ) + 1) * (0 + 8 - 4) =
      0 + ((k.1 : ℝ) + 1) / ((p : ℝ) + 1) * (4 - 0) + 4 by ring]
  exact squareArcParam_add_four _

private lemma one_le_norm_of_mem_unitSquareBoundary {z : ℂ} (hz : z ∈ unitSquareBoundary) :
    1 ≤ ‖z‖ := by
  have h := (mem_unitSquareBoundary_iff z).mp hz
  rcases max_eq_iff.mp h with ⟨hr, _⟩ | ⟨hi, _⟩
  · exact hr ▸ Complex.abs_re_le_norm z
  · exact hi ▸ Complex.abs_im_le_norm z

/-- Non-vacuity witness for `AaasReachable.init` with `f = id`: `aaasInitMean id = 0`,
`√(12 / 11) ≤ aaasInitStd id`, and `AaasReachable id mero deg tol` holds for all `deg ≥ 1`. -/
theorem aaasReachable_init_witness (mero : Bool) (deg : ℕ) (hdeg : 1 ≤ deg) (tol : ℝ) :
    aaasInitMean id = 0 ∧ Real.sqrt (12 / 11) ≤ aaasInitStd id ∧ 0 < aaasInitStd id ∧
      ¬ AaasEarlyExit deg tol id ∧
      AaasReachable id mero deg tol 1 squareInitParams 1 squareInitParams
        squareInitWeights (aaasInitStd id) := by
  have hm : aaasInitMean id = 0 := by
    rw [aaasInitMean_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    simp only [aaasInitGrid_def, Sum.elim_inl, Sum.elim_inr, squareNode_squareInitParams_eq,
      squareInitNodes_def, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq,
      squareSampleGrid_init_neg 5, Finset.sum_neg_distrib]
    ring_nf
  have h12 : Real.sqrt (12 / 11) ≤ aaasInitStd id := by
    rw [aaasInitStd_def, hm]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
    have hpt : ∀ r, (1 : ℝ) ≤ ‖(id (aaasInitGrid r) : ℂ) - 0‖ ^ 2 := fun r ↦ by
      rw [id_eq, sub_zero]
      exact one_le_pow₀
        (one_le_norm_of_mem_unitSquareBoundary (aaasInitGrid_mem_unitSquareBoundary r))
    calc (12 : ℝ) = ∑ _r : Fin 2 ⊕ (Fin 2 × Fin 5), (1 : ℝ) := by simp
      _ ≤ ∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), ‖(id (aaasInitGrid r) : ℂ) - 0‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hpt r
  have hpos : 0 < aaasInitStd id := lt_of_lt_of_le (by positivity) h12
  have hloop : ¬ AaasEarlyExit deg tol id := by
    rw [aaasEarlyExit_iff, hm, norm_zero, mul_zero]
    push Not
    exact ⟨by omega, hpos.ne', hpos⟩
  exact ⟨hm, h12, hpos, hloop, AaasReachable.init hloop⟩

end AaasLoop

/-! ### 3. Corner Conformality of `(f - r)` (Figure 16) -/

section CornerConformality

private lemma real_inner_complex_mul_mul (c u v : ℂ) :
    inner ℝ (c * u) (c * v) = ‖c‖ ^ 2 * inner ℝ u v := by
  have hmul : (c * v) * starRingEnd ℂ (c * u) =
      (Complex.normSq c : ℂ) * (v * starRingEnd ℂ u) := by
    rw [map_mul, Complex.normSq_eq_conj_mul_self]
    ring
  rw [Complex.inner, Complex.inner, hmul, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

/-- **Conformal right-angle preservation**: any map `h : ℂ → ℂ` with `DifferentiableAt ℂ h z₀`
and `deriv h z₀ ≠ 0` maps smooth orthogonal tangent rays at `z₀` to smooth curves meeting at
`h z₀` at angle `π / 2`. -/
theorem conformal_preserves_right_angle {h : ℂ → ℂ} {z₀ u v : ℂ} {γ₁ γ₂ : ℝ → ℂ}
    (hd : DifferentiableAt ℂ h z₀) (hdz : deriv h z₀ ≠ 0)
    (hγ₁0 : γ₁ 0 = z₀) (hγ₂0 : γ₂ 0 = z₀)
    (hγ₁ : HasDerivAt γ₁ u 0) (hγ₂ : HasDerivAt γ₂ v 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) :
    HasDerivAt (h ∘ γ₁) (deriv h z₀ * u) 0 ∧
      HasDerivAt (h ∘ γ₂) (deriv h z₀ * v) 0 ∧
      deriv h z₀ * u ≠ 0 ∧ deriv h z₀ * v ≠ 0 ∧
      inner ℝ (deriv h z₀ * u) (deriv h z₀ * v) = 0 ∧
      InnerProductGeometry.angle (deriv h z₀ * u) (deriv h z₀ * v) = Real.pi / 2 := by
  have hc1 : HasDerivAt (h ∘ γ₁) (deriv h z₀ * u) 0 := by
    rw [mul_comm]
    exact hd.hasDerivAt.scomp_of_eq 0 hγ₁ hγ₁0.symm
  have hc2 : HasDerivAt (h ∘ γ₂) (deriv h z₀ * v) 0 := by
    rw [mul_comm]
    exact hd.hasDerivAt.scomp_of_eq 0 hγ₂ hγ₂0.symm
  have hdu : deriv h z₀ * u ≠ 0 := mul_ne_zero hdz hu
  have hdv : deriv h z₀ * v ≠ 0 := mul_ne_zero hdz hv
  have hinn : inner ℝ (deriv h z₀ * u) (deriv h z₀ * v) = 0 := by
    rw [real_inner_complex_mul_mul, huv, mul_zero]
  have hang : InnerProductGeometry.angle (deriv h z₀ * u) (deriv h z₀ * v) = Real.pi / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp hinn
  exact ⟨hc1, hc2, hdu, hdv, hinn, hang⟩

private lemma corner_mem_unitSquareClosed {z₀ : ℂ}
    (hz₀ : z₀ ∈ ({1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I} : Set ℂ)) :
    z₀ ∈ unitSquareClosed := by
  rw [mem_unitSquareClosed_iff]
  rcases hz₀ with rfl | rfl | rfl | rfl <;> norm_num

private lemma hasDerivAt_ray (z₀ u : ℂ) :
    HasDerivAt (fun t : ℝ ↦ z₀ + (t : ℂ) * u) u 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
  convert (hasDerivAt_const (0 : ℝ) z₀).add (h1.mul_const u) using 1
  simp

private lemma real_inner_horiz_vert {u v : ℂ} (hu : u ∈ ({1, -1} : Set ℂ))
    (hv : v ∈ ({Complex.I, -Complex.I} : Set ℂ)) :
    u ≠ 0 ∧ v ≠ 0 ∧ inner ℝ u v = 0 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [Complex.inner, Complex.I_ne_zero]

/-- **Corner conformality of `(cos(a * z) - r(z))` (`barycentricPolyQuot`)**: when
`¬ HasBadPoleInSquare false s w` and `deriv h z₀ ≠ 0` at a corner `z₀` of the unit square,
horizontal and vertical edge rays map to smooth curves meeting at `h z₀` at a right angle. -/
theorem square_corner_error_preserves_right_angle {m : ℕ} {s w y : Fin m → ℂ} (a : ℂ)
    (hpole : ¬ HasBadPoleInSquare false s w) {z₀ u v : ℂ}
    (hz₀ : z₀ ∈ ({1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I} : Set ℂ))
    (hu : u ∈ ({1, -1} : Set ℂ)) (hv : v ∈ ({Complex.I, -Complex.I} : Set ℂ))
    (hdz : deriv (fun z ↦ Complex.cos (a * z) -
      barycentricPolyQuot (activeSupport w) s w y z) z₀ ≠ 0) :
    let h : ℂ → ℂ := fun z ↦ Complex.cos (a * z) - barycentricPolyQuot (activeSupport w) s w y z
    HasDerivAt (fun t : ℝ ↦ h (z₀ + (t : ℂ) * u)) (deriv h z₀ * u) 0 ∧
      HasDerivAt (fun t : ℝ ↦ h (z₀ + (t : ℂ) * v)) (deriv h z₀ * v) 0 ∧
      deriv h z₀ * u ≠ 0 ∧ deriv h z₀ * v ≠ 0 ∧
      inner ℝ (deriv h z₀ * u) (deriv h z₀ * v) = 0 ∧
      InnerProductGeometry.angle (deriv h z₀ * u) (deriv h z₀ * v) = Real.pi / 2 := by
  have hden : (barycentricDenPoly (activeSupport w) s w).eval z₀ ≠ 0 := by
    rw [hasBadPoleInSquare_false_iff] at hpole
    exact fun h0 ↦ hpole ⟨z₀, corner_mem_unitSquareClosed hz₀, h0⟩
  have hdcos : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.cos (a * z)) z₀ :=
    (Complex.differentiableAt_cos).comp z₀ (differentiableAt_id.const_mul a)
  have hdrat : DifferentiableAt ℂ (barycentricPolyQuot (activeSupport w) s w y) z₀ :=
    differentiableAt_barycentricPolyQuot y hden
  obtain ⟨hu0, hv0, huv⟩ := real_inner_horiz_vert hu hv
  exact conformal_preserves_right_angle (hdcos.sub hdrat) hdz (by simp) (by simp)
    (hasDerivAt_ray z₀ u) (hasDerivAt_ray z₀ v) hu0 hv0 huv

/-- **Corner conformality of `(cos(a * z) - r(z))` (`barycentricReval`)** when
`Set.InjOn s (activeSupport w)`. -/
theorem square_corner_error_reval_preserves_right_angle {m : ℕ} {s w y : Fin m → ℂ} (a : ℂ)
    (hinj : Set.InjOn s (activeSupport w)) (hpole : ¬ HasBadPoleInSquare false s w) {z₀ u v : ℂ}
    (hz₀ : z₀ ∈ ({1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I} : Set ℂ))
    (hu : u ∈ ({1, -1} : Set ℂ)) (hv : v ∈ ({Complex.I, -Complex.I} : Set ℂ))
    (hdz : deriv (fun z ↦ Complex.cos (a * z) -
      barycentricReval (activeSupport w) s w y z) z₀ ≠ 0) :
    let h : ℂ → ℂ := fun z ↦ Complex.cos (a * z) - barycentricReval (activeSupport w) s w y z
    HasDerivAt (fun t : ℝ ↦ h (z₀ + (t : ℂ) * u)) (deriv h z₀ * u) 0 ∧
      HasDerivAt (fun t : ℝ ↦ h (z₀ + (t : ℂ) * v)) (deriv h z₀ * v) 0 ∧
      deriv h z₀ * u ≠ 0 ∧ deriv h z₀ * v ≠ 0 ∧
      inner ℝ (deriv h z₀ * u) (deriv h z₀ * v) = 0 ∧
      InnerProductGeometry.angle (deriv h z₀ * u) (deriv h z₀ * v) = Real.pi / 2 := by
  have hfun : barycentricReval (activeSupport w) s w y =
      barycentricPolyQuot (activeSupport w) s w y :=
    (barycentricPolyQuot_eq_barycentricReval_fun hinj
      (fun _ hj ↦ mem_activeSupport.mp hj) y).symm
  simpa only [hfun] using square_corner_error_preserves_right_angle a hpole hz₀ hu hv
    (by simpa only [hfun] using hdz)

/-- Concrete corner non-critical witness (`cos(2 * z)` with constant `r = 0` at `z₀ = 1 + I`):
`deriv h (1 + I) = -2 * sin(2 + 2 * I) ≠ 0` and incident edge rays preserve the right angle. -/
theorem square_corner_cos_two_noncritical_witness :
    let s : Fin 1 → ℂ := ![1]
    let w : Fin 1 → ℂ := ![1]
    let y : Fin 1 → ℂ := ![0]
    let z₀ : ℂ := 1 + Complex.I
    let h : ℂ → ℂ := fun z ↦ Complex.cos (2 * z) - barycentricPolyQuot (activeSupport w) s w y z
    ¬ HasBadPoleInSquare false s w ∧
      deriv h z₀ = -2 * Complex.sin (2 + 2 * Complex.I) ∧
      deriv h z₀ ≠ 0 ∧
      InnerProductGeometry.angle (deriv h z₀ * (-1)) (deriv h z₀ * (-Complex.I)) = Real.pi / 2 := by
  intro s w y z₀ h
  have hsup : activeSupport w = Finset.univ := by ext j; fin_cases j; simp [w]
  have hden : ∀ z : ℂ, (barycentricDenPoly (activeSupport w) s w).eval z = 1 :=
    fun z ↦ by rw [hsup, barycentricDenPoly_def]; simp [s, w]
  have hpole : ¬ HasBadPoleInSquare false s w := by
    rw [hasBadPoleInSquare_false_iff]
    rintro ⟨z, -, hz⟩
    exact one_ne_zero (hden z ▸ hz)
  have hy0 : y = fun _ ↦ (0 : ℂ) := by ext j; fin_cases j; rfl
  have hr : ∀ z : ℂ, barycentricPolyQuot (activeSupport w) s w y z = 0 := fun z ↦ by
    rw [hy0]
    exact barycentricPolyQuot_const (s := activeSupport w) (z := s) (w := w) (0 : ℂ)
      (by rw [hden z]; exact one_ne_zero)
  have heq : h = fun z : ℂ ↦ Complex.cos (2 * z) := funext fun z ↦ by
    change Complex.cos (2 * z) - barycentricPolyQuot (activeSupport w) s w y z = Complex.cos (2 * z)
    rw [hr z, sub_zero]
  have hd : HasDerivAt h (-2 * Complex.sin (2 + 2 * Complex.I)) z₀ := by
    rw [heq]
    have hmul : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 z₀ := by
      simpa using (hasDerivAt_id z₀).const_mul (2 : ℂ)
    have hcomp : HasDerivAt (fun z : ℂ ↦ Complex.cos (2 * z))
        (-Complex.sin (2 * z₀) * 2) z₀ :=
      (Complex.hasDerivAt_cos (2 * z₀)).comp z₀ hmul
    convert hcomp using 1
    rw [show (2 : ℂ) * z₀ = 2 + 2 * Complex.I by dsimp only [z₀]; ring]
    ring
  have hderiv : deriv h z₀ = -2 * Complex.sin (2 + 2 * Complex.I) := hd.deriv
  have hsin : Complex.sin (2 + 2 * Complex.I) ≠ 0 := by
    intro h0
    rcases Complex.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    norm_num at him
  have hdz : deriv h z₀ ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero (by norm_num) hsin
  have hconf := square_corner_error_preserves_right_angle (m := 1) (s := s) (w := w) (y := y) 2
    hpole (z₀ := z₀) (u := -1) (v := -Complex.I) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hdz
  exact ⟨hpole, hderiv, hdz, hconf.2.2.2.2.2⟩

end CornerConformality

end Papers.arxiv_2305_03677
