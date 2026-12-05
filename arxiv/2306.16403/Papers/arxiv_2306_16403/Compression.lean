module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Blanchard, Alexandra Carpentier,
   Oleksandr Zadorozhnyi, "Moment inequalities for sums of weakly dependent random fields",
   arXiv:2306.16403v1 (2023; Bernoulli, 2024), https://arxiv.org/abs/2306.16403v1,
   DOI: https://doi.org/10.3150/23-bej1682.
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16403.DyadicOrder
public import Papers.arxiv_2306_16403.FramedCompression
public import Papers.arxiv_2306_16403.WeakDependence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Field Shifting, Coordinate Compression, and Zero-Padding

Formalizes the field-transformation arguments used in the proof of the main moment inequalities
and in Section 1 of the paper under standard Lean axioms:

1. **1-based to 0-based rectangle shift**: `shiftField` reduces `centeredSum` over `rectOne N`
   to `rectZero N` while preserving `IsWeakDep` and `IsWeakDepStrict`.
2. **Coordinate compression**: `compressProcess` compresses a random field supported on a product
   set `Fintype.piFinset A` onto `compressRect A`, preserving `centeredSum` and `IsWeakDep`.
3. **Zero-padding on a subdomain**: `padZero` extends a domain-restricted weakly dependent random
   field `D ⊆ Fin d → ℤ` by zero outside `D` while preserving `IsWeakDep`.

## Main declarations

* `Papers.arxiv_2306_16403.shiftField`,
  `Papers.arxiv_2306_16403.centeredSum_rectOne_eq_shiftField`,
  `Papers.arxiv_2306_16403.orthantComplSigma_shiftField`,
  `Papers.arxiv_2306_16403.isWeakDep_shiftField`,
  `Papers.arxiv_2306_16403.isWeakDepStrict_shiftField`
* `Papers.arxiv_2306_16403.compressProcess`,
  `Papers.arxiv_2306_16403.centeredSum_compressProcess_eq`,
  `Papers.arxiv_2306_16403.orthantComplSigma_compressProcess_le`,
  `Papers.arxiv_2306_16403.isWeakDep_compressProcess`
* `Papers.arxiv_2306_16403.padZero`,
  `Papers.arxiv_2306_16403.orthantComplSigma_padZero`,
  `Papers.arxiv_2306_16403.isWeakDep_padZero`

## Source correspondence

Source: `rev_bernoulli_dependentspatialsprocesses.tex`
(`arXiv:2306.16403v1`):

* Section 1 (L327–331): `padZero`, `orthantComplSigma_padZero`, `isWeakDep_padZero`.
* Section 4 (L837–839): `shiftField`, `centeredSum_rectOne_eq_shiftField`,
  `orthantComplSigma_shiftField`, `isWeakDep_shiftField`.
* Section 4.1 (compressed set definition and Lemma 3):
  `compressProcess`, `centeredSum_compressProcess_eq`, `orthantComplSigma_compressProcess_le`,
  `isWeakDep_compressProcess`.
-/

public section

namespace Papers.arxiv_2306_16403

open Filter MeasureTheory
open scoped BigOperators ENNReal Finset

/-! ### 1-based to 0-based rectangle shift -/

section ShiftField

/-- Coordinatewise `+ 1` index shift `(shiftField X) t = X (t + 1)` reducing 1-based
rectangles `rectOne N` to 0-based rectangles `rectZero N`. -/
def shiftField {Ω : Type*} {d : ℕ} (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) (ω : Ω) : ℝ :=
  X (fun i ↦ t i + 1) ω

theorem shiftField_def {Ω : Type*} {d : ℕ} (X : (Fin d → ℤ) → Ω → ℝ) :
    shiftField X = fun t ω ↦ X (fun i ↦ t i + 1) ω := (rfl)

@[simp, grind =]
theorem shiftField_apply {Ω : Type*} {d : ℕ} (X : (Fin d → ℤ) → Ω → ℝ)
    (t : Fin d → ℤ) (ω : Ω) :
    shiftField X t ω = X (fun i ↦ t i + 1) ω := (rfl)

theorem measurable_shiftField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ u, Measurable (X u)) (t : Fin d → ℤ) :
    Measurable (shiftField X t) :=
  hX (fun i ↦ t i + 1)

theorem memLp_shiftField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : (Fin d → ℤ) → Ω → ℝ} {p : ℝ≥0∞} {P : Measure Ω}
    (hX : ∀ u, MemLp (X u) p P) (t : Fin d → ℤ) :
    MemLp (shiftField X t) p P :=
  hX (fun i ↦ t i + 1)

/-- Centered partial sum over the 1-based rectangle `rectOne N` equals the centered partial sum
of `shiftField X` over `rectZero N` embedded into `Fin d → ℤ`. -/
theorem centeredSum_rectOne_eq_shiftField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (N : Fin d → ℕ) (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) :
    centeredSum (rectOne N) X P =
      centeredSum ((rectZero N).image fun t i ↦ (t i : ℤ)) (shiftField X) P := by
  have h_rect : rectOne N = (rectZero N).image shiftToOne := by
    ext u
    simp only [Finset.mem_image, mem_rectOne, mem_rectZero]
    refine ⟨fun hu ↦ ⟨shiftToZero u, fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨t, ht, heq⟩ i ↦ ?_⟩
    · have := hu i; simp only [shiftToZero_apply]; omega
    · have := hu i; simp only [shiftToOne_apply, shiftToZero_apply]; omega
    · rw [← heq]; simp only [shiftToOne_apply]; have := ht i; omega
  have hinj_shift : Function.Injective (shiftToOne (d := d)) := fun t u h ↦ funext fun i ↦ by
    have := congrFun h i; simp only [shiftToOne_apply] at this; omega
  have hinj_cast : Function.Injective (fun (t : Fin d → ℕ) i ↦ (t i : ℤ)) :=
    fun t u h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)
  ext ω
  simp only [centeredSum_def]
  rw [h_rect, Finset.sum_image fun t _ u _ h ↦ hinj_shift h,
    Finset.sum_image fun t _ u _ h ↦ hinj_cast h]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [shiftToOne_def, shiftField_apply]

/-- Orthant-complement $\sigma$-algebra of `shiftField X` at `t` equals that of `X` at
`fun i ↦ t i + 1`. -/
theorem orthantComplSigma_shiftField {Ω : Type*} {d : ℕ} (X : (Fin d → ℤ) → Ω → ℝ)
    (t : Fin d → ℤ) (r : ℝ) :
    orthantComplSigma (shiftField X) t r = orthantComplSigma X (fun i ↦ t i + 1) r := by
  rw [orthantComplSigma_def, orthantComplSigma_def, fieldSigma_def, fieldSigma_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u ⟨i, hi⟩ ↦ ?_
    refine le_iSup_of_le (fun j ↦ u j + 1) (le_iSup_of_le ⟨i, ?_⟩ le_rfl)
    push_cast
    linarith
  · refine iSup₂_le fun v ⟨i, hi⟩ ↦ ?_
    refine le_iSup_of_le (fun j ↦ v j - 1) (le_iSup_of_le ⟨i, ?_⟩ ?_)
    · push_cast at hi ⊢; linarith
    · have heq : shiftField X (fun j ↦ v j - 1) = X v := by
        ext ω; simp [shiftField_apply]
      rw [heq]

/-- Shifting a random field by `+ 1` in every coordinate preserves `IsWeakDep`. -/
theorem isWeakDep_shiftField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞} {M : ℝ} {φ : ℝ → ℝ}
    (h : IsWeakDep X P p M φ) : IsWeakDep (shiftField X) P p M φ := by
  refine ⟨measurable_shiftField h.measurable, memLp_shiftField h.memLp,
    h.phi_antitone, h.phi_zero, fun t r hr ↦ ?_⟩
  rw [orthantComplSigma_shiftField]
  exact h.condExp_sub_le (fun i ↦ t i + 1) r hr

/-- Shifting a random field by `+ 1` in every coordinate preserves `IsWeakDepStrict`. -/
theorem isWeakDepStrict_shiftField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞} {M : ℝ} {φ : ℝ → ℝ}
    (h : IsWeakDepStrict X P p M φ) : IsWeakDepStrict (shiftField X) P p M φ := by
  refine ⟨measurable_shiftField h.measurable, memLp_shiftField h.memLp,
    h.phi_antitone, h.phi_zero, fun t r hr ↦ ?_⟩
  rw [orthantComplSigma_shiftField]
  exact h.condExp_sub_le (fun i ↦ t i + 1) r hr

end ShiftField

/-! ### Coordinate compression -/

section Compression

/-- Compressed random field $\widetilde{X}^{(\mathbf{A})}_t$ on `Fin d → ℤ`, mapping points in
`compressRect A` to `Fintype.piFinset A` via `embedPoint A` and zero outside. -/
def compressProcess {Ω : Type*} {d : ℕ} (A : Fin d → Finset ℕ)
    (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) (ω : Ω) : ℝ :=
  if ∀ i, 0 ≤ t i ∧ (t i).toNat < (A i).card then
    X (fun i ↦ (embedPoint A (fun j ↦ (t j).toNat) i : ℤ)) ω
  else 0

theorem compressProcess_def {Ω : Type*} {d : ℕ} (A : Fin d → Finset ℕ)
    (X : (Fin d → ℤ) → Ω → ℝ) :
    compressProcess A X = fun t ω ↦
      if ∀ i, 0 ≤ t i ∧ (t i).toNat < (A i).card then
        X (fun i ↦ (embedPoint A (fun j ↦ (t j).toNat) i : ℤ)) ω
      else 0 := (rfl)

theorem mem_image_compressRect_iff {d : ℕ} {A : Fin d → Finset ℕ} {t : Fin d → ℤ} :
    t ∈ (compressRect A).image (fun u i ↦ (u i : ℤ)) ↔
      ∀ i, 0 ≤ t i ∧ (t i).toNat < (A i).card := by
  rw [Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    intro i
    exact ⟨Int.natCast_nonneg _, by simpa using mem_compressRect.mp hu i⟩
  · intro ht
    refine ⟨fun i ↦ (t i).toNat, mem_compressRect.mpr fun i ↦ (ht i).2, ?_⟩
    exact funext fun i ↦ Int.toNat_of_nonneg (ht i).1

theorem compressProcess_apply_of_mem {Ω : Type*} {d : ℕ} {A : Fin d → Finset ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) {t : Fin d → ℤ}
    (ht : t ∈ (compressRect A).image fun u i ↦ (u i : ℤ)) (ω : Ω) :
    compressProcess A X t ω =
      X (fun i ↦ (embedPoint A (fun j ↦ (t j).toNat) i : ℤ)) ω := by
  rw [compressProcess_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact False.elim (h (mem_image_compressRect_iff.mp ht))

theorem compressProcess_apply_of_notMem {Ω : Type*} {d : ℕ} {A : Fin d → Finset ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) {t : Fin d → ℤ}
    (ht : t ∉ (compressRect A).image fun u i ↦ (u i : ℤ)) (ω : Ω) :
    compressProcess A X t ω = 0 := by
  rw [compressProcess_def]
  dsimp only
  split_ifs with h
  · exact False.elim (ht (mem_image_compressRect_iff.mpr h))
  · rfl

@[simp]
theorem compressProcess_apply_natCast {Ω : Type*} {d : ℕ} {A : Fin d → Finset ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) {u : Fin d → ℕ} (hu : u ∈ compressRect A) (ω : Ω) :
    compressProcess A X (fun i ↦ (u i : ℤ)) ω = X (fun i ↦ (embedPoint A u i : ℤ)) ω := by
  rw [compressProcess_def]
  dsimp only
  split_ifs with h
  · simp
  · exact False.elim (h fun i ↦ ⟨Int.natCast_nonneg _, by simpa using mem_compressRect.mp hu i⟩)

theorem compressProcess_eq_zero_of_notMem {Ω : Type*} {d : ℕ} {A : Fin d → Finset ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) {t : Fin d → ℤ}
    (ht : t ∉ (compressRect A).image fun u i ↦ (u i : ℤ)) :
    compressProcess A X t = 0 :=
  funext fun ω ↦ compressProcess_apply_of_notMem X ht ω

theorem measurable_compressProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A : Fin d → Finset ℕ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ u, Measurable (X u)) (t : Fin d → ℤ) :
    Measurable (compressProcess A X t) := by
  by_cases ht : t ∈ (compressRect A).image fun u i ↦ (u i : ℤ)
  · have heq : compressProcess A X t =
        X (fun i ↦ (embedPoint A (fun j ↦ (t j).toNat) i : ℤ)) :=
      funext fun ω ↦ compressProcess_apply_of_mem X ht ω
    rw [heq]
    exact hX _
  · rw [compressProcess_eq_zero_of_notMem X ht]
    exact measurable_const

theorem memLp_compressProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A : Fin d → Finset ℕ) {X : (Fin d → ℤ) → Ω → ℝ} {p : ℝ≥0∞} {P : Measure Ω}
    (hX : ∀ u, MemLp (X u) p P) (t : Fin d → ℤ) :
    MemLp (compressProcess A X t) p P := by
  by_cases ht : t ∈ (compressRect A).image fun u i ↦ (u i : ℤ)
  · have heq : compressProcess A X t =
        X (fun i ↦ (embedPoint A (fun j ↦ (t j).toNat) i : ℤ)) :=
      funext fun ω ↦ compressProcess_apply_of_mem X ht ω
    rw [heq]
    exact hX _
  · rw [compressProcess_eq_zero_of_notMem X ht]
    exact MemLp.zero

/-- Centered partial sum of `compressProcess A X` over `compressRect A` equals the centered
partial sum of `X` over `Fintype.piFinset A`. -/
theorem centeredSum_compressProcess_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A : Fin d → Finset ℕ) (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) :
    centeredSum ((compressRect A).image fun t i ↦ (t i : ℤ)) (compressProcess A X) P =
      centeredSum ((Fintype.piFinset A).image fun t i ↦ (t i : ℤ)) X P := by
  have hinj_cast : Function.Injective (fun (t : Fin d → ℕ) i ↦ (t i : ℤ)) :=
    fun t u h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)
  have himg : (compressRect A).image (embedPoint A) = Fintype.piFinset A := by
    rw [← Finset.coe_inj, Finset.coe_image]
    exact (bijOn_embedPoint A).image_eq
  ext ω
  simp only [centeredSum_def]
  rw [Finset.sum_image fun t _ u _ h ↦ hinj_cast h,
    Finset.sum_image fun t _ u _ h ↦ hinj_cast h, ← himg,
    Finset.sum_image fun t ht u hu h ↦ injOn_embedPoint A ht hu h]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp only [compressProcess_apply_natCast X hu]

/-- Monotonicity of orthant-complement $\sigma$-algebras under coordinate compression (`r ≥ 0`). -/
theorem orthantComplSigma_compressProcess_le {Ω : Type*} {d : ℕ}
    (A : Fin d → Finset ℕ) (X : (Fin d → ℤ) → Ω → ℝ) {u : Fin d → ℕ}
    (hu : u ∈ compressRect A) {r : ℝ} (hr : 0 ≤ r) :
    orthantComplSigma (compressProcess A X) (fun i ↦ (u i : ℤ)) r ≤
      orthantComplSigma X (fun i ↦ (embedPoint A u i : ℤ)) r := by
  rw [orthantComplSigma_def, orthantComplSigma_def]
  refine (fieldSigma_le_of_eq_zero (compressProcess A X)
    (T := {w : Fin d → ℤ |
      w ∈ (compressRect A).image (fun v i ↦ (v i : ℤ)) ∧
        ∃ i : Fin d, r ≤ ((u i : ℤ) : ℝ) - (w i : ℝ)})
    fun w hw hnot ↦ compressProcess_eq_zero_of_notMem X fun hmem ↦ hnot ⟨hmem, hw⟩).trans ?_
  rw [fieldSigma_def, fieldSigma_def]
  refine iSup₂_le fun w ⟨hw_mem, i, hi⟩ ↦ ?_
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hw_mem
  have h_le : u' i ≤ u i := by
    have hsub : (0 : ℝ) ≤ ((u i : ℤ) : ℝ) - (((fun j ↦ (u' j : ℤ)) i) : ℝ) := hr.trans hi
    exact_mod_cast (by simpa using hsub : (u' i : ℝ) ≤ (u i : ℝ))
  have h_gap : r ≤ ((embedPoint A u i : ℤ) : ℝ) - ((embedPoint A u' i : ℤ) : ℝ) := by
    rcases h_le.eq_or_lt with heq | hlt
    · have h1 : (u' i : ℝ) = (u i : ℝ) := congrArg Nat.cast heq
      have h2 : embedPoint A u' i = embedPoint A u i := by
        rw [embedPoint_apply_of_lt (mem_compressRect.mp hu' i),
          embedPoint_apply_of_lt (mem_compressRect.mp hu i)]
        simp only [heq]
      simpa [h1, h2] using hi
    · have hsub_nat := sub_le_embedPoint_sub hu hu' hlt
      have h_lt_emb : embedPoint A u' i < embedPoint A u i := by
        by_contra hcon
        push Not at hcon
        have h0 : embedPoint A u i - embedPoint A u' i = 0 := Nat.sub_eq_zero_of_le hcon
        omega
      have h_cast1 : ((u i : ℤ) : ℝ) - ((u' i : ℤ) : ℝ) = ((u i - u' i : ℕ) : ℝ) := by
        rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub h_le]
      have h_cast2 : ((embedPoint A u i : ℤ) : ℝ) - ((embedPoint A u' i : ℤ) : ℝ) =
          ((embedPoint A u i - embedPoint A u' i : ℕ) : ℝ) := by
        rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub h_lt_emb.le]
      refine hi.trans ?_
      rw [h_cast1, h_cast2]
      exact_mod_cast hsub_nat
  have heq_fn : compressProcess A X (fun j ↦ (u' j : ℤ)) =
      X (fun j ↦ (embedPoint A u' j : ℤ)) :=
    funext fun ω ↦ compressProcess_apply_natCast X hu' ω
  rw [heq_fn]
  exact le_iSup_of_le (fun j ↦ (embedPoint A u' j : ℤ)) (le_iSup_of_le ⟨i, h_gap⟩ le_rfl)

/-- Coordinate compression preserves `IsWeakDep` for `1 ≤ p`. -/
theorem isWeakDep_compressProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A : Fin d → Finset ℕ) {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ≥0∞} (hp : 1 ≤ p) {M : ℝ} {φ : ℝ → ℝ}
    (h : IsWeakDep X P p M φ) : IsWeakDep (compressProcess A X) P p M φ := by
  refine ⟨measurable_compressProcess A h.measurable, memLp_compressProcess A h.memLp,
    h.phi_antitone, h.phi_zero, fun t r hr ↦ ?_⟩
  by_cases ht : t ∈ (compressRect A).image fun u i ↦ (u i : ℤ)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have heq : compressProcess A X (fun i ↦ (u i : ℤ)) =
        X (fun i ↦ (embedPoint A u i : ℤ)) :=
      funext fun ω ↦ compressProcess_apply_natCast X hu ω
    rw [heq]
    exact h.condExp_sub_le_of_le hp hr (orthantComplSigma_compressProcess_le A X hu hr)
  · rw [compressProcess_eq_zero_of_notMem X ht]
    simp only [condExp_zero, Pi.zero_apply, integral_zero, sub_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, lpNorm_zero]
    exact h.mul_phi_nonneg hr

/-- Coordinate compression preserves `IsWeakDepStrict` for `1 ≤ p`. -/
theorem isWeakDepStrict_compressProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A : Fin d → Finset ℕ) {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ≥0∞} (hp : 1 ≤ p) {M : ℝ} {φ : ℝ → ℝ}
    (h : IsWeakDepStrict X P p M φ) : IsWeakDepStrict (compressProcess A X) P p M φ := by
  refine ⟨measurable_compressProcess A h.measurable, memLp_compressProcess A h.memLp,
    h.phi_antitone, h.phi_zero, fun t r hr ↦ ?_⟩
  by_cases ht : t ∈ (compressRect A).image fun u i ↦ (u i : ℤ)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have heq : compressProcess A X (fun i ↦ (u i : ℤ)) =
        X (fun i ↦ (embedPoint A u i : ℤ)) :=
      funext fun ω ↦ compressProcess_apply_natCast X hu ω
    rw [heq]
    have hm := orthantComplSigma_compressProcess_le A X hu hr.le
    refine (lpNorm_condExp_sub_integral_le_of_le hm
      (orthantComplSigma_le h.measurable _ r) hp (h.memLp _)).trans ?_
    exact h.condExp_sub_le (fun i ↦ (embedPoint A u i : ℤ)) r hr
  · rw [compressProcess_eq_zero_of_notMem X ht]
    simp only [condExp_zero, Pi.zero_apply, integral_zero, sub_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, lpNorm_zero]
    exact lpNorm_nonneg.trans (h.condExp_sub_le 0 r hr)

end Compression

/-! ### Zero-padding on a subdomain -/

section PadZero

/-- Zero-padded extension of a random field `X` from a subdomain `D ⊆ Fin d → ℤ` to all of
`Fin d → ℤ`. -/
noncomputable def padZero {Ω : Type*} {d : ℕ} (D : Set (Fin d → ℤ))
    (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) (ω : Ω) : ℝ := by
  classical exact if t ∈ D then X t ω else 0

theorem padZero_def {Ω : Type*} {d : ℕ} (D : Set (Fin d → ℤ))
    (X : (Fin d → ℤ) → Ω → ℝ) :
    padZero D X = fun t ω ↦ by classical exact if t ∈ D then X t ω else 0 := (rfl)

@[simp]
theorem padZero_apply_of_mem {Ω : Type*} {d : ℕ} {D : Set (Fin d → ℤ)}
    (X : (Fin d → ℤ) → Ω → ℝ) {t : Fin d → ℤ} (ht : t ∈ D) (ω : Ω) :
    padZero D X t ω = X t ω := by
  rw [padZero_def]
  dsimp only
  split_ifs
  rfl

@[simp]
theorem padZero_apply_of_notMem {Ω : Type*} {d : ℕ} {D : Set (Fin d → ℤ)}
    (X : (Fin d → ℤ) → Ω → ℝ) {t : Fin d → ℤ} (ht : t ∉ D) (ω : Ω) :
    padZero D X t ω = 0 := by
  rw [padZero_def]
  dsimp only
  split_ifs
  rfl

theorem padZero_eq_of_mem {Ω : Type*} {d : ℕ} {D : Set (Fin d → ℤ)}
    (X : (Fin d → ℤ) → Ω → ℝ) {t : Fin d → ℤ} (ht : t ∈ D) :
    padZero D X t = X t :=
  funext fun ω ↦ padZero_apply_of_mem X ht ω

theorem padZero_eq_zero_of_notMem {Ω : Type*} {d : ℕ} {D : Set (Fin d → ℤ)}
    (X : (Fin d → ℤ) → Ω → ℝ) {t : Fin d → ℤ} (ht : t ∉ D) :
    padZero D X t = 0 :=
  funext fun ω ↦ padZero_apply_of_notMem X ht ω

theorem measurable_padZero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {D : Set (Fin d → ℤ)} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ t ∈ D, Measurable (X t)) (t : Fin d → ℤ) :
    Measurable (padZero D X t) := by
  by_cases ht : t ∈ D
  · rw [padZero_eq_of_mem X ht]; exact hX t ht
  · rw [padZero_eq_zero_of_notMem X ht]; exact measurable_const

theorem memLp_padZero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {D : Set (Fin d → ℤ)} {X : (Fin d → ℤ) → Ω → ℝ} {p : ℝ≥0∞} {P : Measure Ω}
    (hX : ∀ t ∈ D, MemLp (X t) p P) (t : Fin d → ℤ) :
    MemLp (padZero D X t) p P := by
  by_cases ht : t ∈ D
  · rw [padZero_eq_of_mem X ht]; exact hX t ht
  · rw [padZero_eq_zero_of_notMem X ht]; exact MemLp.zero

/-- On `padZero D X`, the orthant-complement $\sigma$-algebra $\mathcal{M}_{t,r}$ coincides
with the $\sigma$-algebra generated by `{X_u : u ∈ D, ∃ i, r ≤ t_i - u_i}`. -/
theorem orthantComplSigma_padZero {Ω : Type*} {d : ℕ} (D : Set (Fin d → ℤ))
    (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) (r : ℝ) :
    orthantComplSigma (padZero D X) t r =
      fieldSigma X {u : Fin d → ℤ | u ∈ D ∧ ∃ i : Fin d, r ≤ (t i : ℝ) - (u i : ℝ)} := by
  rw [orthantComplSigma_def]
  refine le_antisymm ?_ ?_
  · refine (fieldSigma_le_of_eq_zero (padZero D X)
      (T := {u : Fin d → ℤ | u ∈ D ∧ ∃ i : Fin d, r ≤ (t i : ℝ) - (u i : ℝ)})
      fun u hu hnot ↦ padZero_eq_zero_of_notMem X fun huD ↦ hnot ⟨huD, hu⟩).trans ?_
    rw [fieldSigma_def, fieldSigma_def]
    refine iSup₂_le fun u ⟨huD, hi⟩ ↦ ?_
    rw [padZero_eq_of_mem X huD]
    exact le_iSup_of_le u (le_iSup_of_le ⟨huD, hi⟩ le_rfl)
  · rw [fieldSigma_def, fieldSigma_def]
    refine iSup₂_le fun u ⟨huD, hi⟩ ↦ ?_
    rw [← padZero_eq_of_mem X huD]
    exact le_iSup_of_le u (le_iSup_of_le hi le_rfl)

/-- Extending a field `X` satisfying the domain-restricted projective weak-dependence condition on
`D` by zero outside `D` yields a random field on `Fin d → ℤ` satisfying `IsWeakDep`. -/
theorem isWeakDep_padZero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (D : Set (Fin d → ℤ))
    {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞} {M : ℝ} {φ : ℝ → ℝ}
    (hmeas : ∀ t ∈ D, Measurable (X t)) (hLp : ∀ t ∈ D, MemLp (X t) p P)
    (hM : 0 ≤ M) (hanti : AntitoneOn φ (Set.Ici 0)) (hzero : φ 0 = 1)
    (hφ : ∀ r : ℝ, 0 ≤ r → 0 ≤ φ r)
    (hwd : ∀ t ∈ D, ∀ r : ℝ, 0 ≤ r →
      lpNorm (fun ω ↦
        P[X t | fieldSigma X {u : Fin d → ℤ |
          u ∈ D ∧ ∃ i : Fin d, r ≤ (t i : ℝ) - (u i : ℝ)}] ω -
        ∫ ω', X t ω' ∂P) p P ≤ M * φ r) :
    IsWeakDep (padZero D X) P p M φ := by
  refine ⟨measurable_padZero hmeas, memLp_padZero hLp, hanti, hzero, fun t r hr ↦ ?_⟩
  by_cases ht : t ∈ D
  · rw [padZero_eq_of_mem X ht, orthantComplSigma_padZero]
    exact hwd t ht r hr
  · rw [padZero_eq_zero_of_notMem X ht]
    simp only [condExp_zero, Pi.zero_apply, integral_zero, sub_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, lpNorm_zero]
    exact mul_nonneg hM (hφ r hr)

/-- On any finite subset `S ⊆ D`, the centered partial sum of `padZero D X` agrees with that
of `X`. -/
theorem centeredSum_padZero_of_subset {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {D : Set (Fin d → ℤ)} {S : Finset (Fin d → ℤ)} (hSD : (S : Set (Fin d → ℤ)) ⊆ D)
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) :
    centeredSum S (padZero D X) P = centeredSum S X P := by
  ext ω
  simp only [centeredSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [padZero_eq_of_mem X (hSD ht)]

end PadZero

end Papers.arxiv_2306_16403
