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

public import Papers.arxiv_2305_03677.UnitDiskAAA
public import Papers.arxiv_2305_03677.IntervalLawson

/-!
# Unit-Circle/Disk Continuum AAA Loop, Complex AAA-Lawson, and Winding Bridge

Section 3 `aaaz` algorithm, complex circle AAA-Lawson minimax IRLS step, Trefethen winding
near-optimality bridge, and non-vacuity / `mero` separation witnesses (`arXiv:2305.03677`).

## Source correspondence & errata

`p.tex`: Sec. 1 Fig. 2 (199--240), Sec. 3 (579--682). Errata: None.
-/

public section

open Filter Matrix Metric PaperLib Polynomial Set
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis

/-! ### 1. Periodic Circle Angle Subdivisions and Insertion -/

section CircleAngleSubdivision

/-- Strict angular subdivision of `[0, 2π)`. -/
def IsStrictCircleAngles {n : ℕ} (θ : Fin (n + 1) → ℝ) : Prop :=
  StrictMono θ ∧ 0 ≤ θ 0 ∧ θ (Fin.last n) < 2 * Real.pi
theorem isStrictCircleAngles_def {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    IsStrictCircleAngles θ = (StrictMono θ ∧ 0 ≤ θ 0 ∧ θ (Fin.last n) < 2 * Real.pi) := by rfl
@[simp, grind =] theorem isStrictCircleAngles_iff {n : ℕ} {θ : Fin (n + 1) → ℝ} :
    IsStrictCircleAngles θ ↔ StrictMono θ ∧ 0 ≤ θ 0 ∧ θ (Fin.last n) < 2 * Real.pi := by rfl
theorem IsStrictCircleAngles.strictMono {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (h : IsStrictCircleAngles θ) : StrictMono θ := h.1
theorem IsStrictCircleAngles.zero_le {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (h : IsStrictCircleAngles θ) : 0 ≤ θ 0 := h.2.1
theorem IsStrictCircleAngles.last_lt {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (h : IsStrictCircleAngles θ) : θ (Fin.last n) < 2 * Real.pi := h.2.2
theorem IsStrictCircleAngles.node_injective {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (h : IsStrictCircleAngles θ) : Function.Injective (circleNode θ) :=
  circleNode_injective h.strictMono h.zero_le h.last_lt

/-- Initial two-angle circle subdivision `![0, π]`. -/
noncomputable def circleInitAngles : Fin 2 → ℝ := ![0, Real.pi]
theorem circleInitAngles_def : circleInitAngles = ![0, Real.pi] := by rfl
theorem isStrictCircleAngles_circleInitAngles : IsStrictCircleAngles circleInitAngles :=
  ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simp [circleInitAngles_def, Real.pi_pos],
    by simp [circleInitAngles_def], by simp [circleInitAngles_def, Real.pi_pos]⟩
theorem circleNode_circleInitAngles_eq : circleNode circleInitAngles = circleInitNodes := by
  ext j; fin_cases j <;> simp [circleNode_def, circleInitAngles_def, circleInitNodes_def]

/-- Insert `θNew` into periodic arc `i` of `θ`, wrapping `θNew ≥ 2π` to `θNew - 2π` at `0`. -/
noncomputable def insertCircleAngle {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (θNew : ℝ) : Fin (n + 2) → ℝ :=
  if h : i.1 + 1 < n + 1 then Fin.insertNth ⟨i.1 + 1, Nat.lt_succ_of_lt h⟩ θNew θ
  else if θNew < 2 * Real.pi then Fin.insertNth (Fin.last (n + 1)) θNew θ
  else Fin.cons (θNew - 2 * Real.pi) θ
theorem insertCircleAngle_def {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (θNew : ℝ) :
    insertCircleAngle θ i θNew = if h : i.1 + 1 < n + 1 then Fin.insertNth
      ⟨i.1 + 1, Nat.lt_succ_of_lt h⟩ θNew θ else if θNew < 2 * Real.pi then
        Fin.insertNth (Fin.last (n + 1)) θNew θ else Fin.cons (θNew - 2 * Real.pi) θ := by rfl

private lemma strictMono_insertNth_real {n : ℕ} {f : Fin (n + 1) → ℝ} (hf : StrictMono f)
    (idx : Fin (n + 2)) {a : ℝ} (hlo : ∀ k : Fin (n + 1), k.1 < idx.1 → f k < a)
    (hhi : ∀ k : Fin (n + 1), idx.1 ≤ k.1 → a < f k) :
    StrictMono (Fin.insertNth (α := fun _ ↦ ℝ) idx a f) := by
  have hlt : ∀ k : Fin (n + 1), idx.succAbove k < idx → k.1 < idx.1 := fun k hk ↦ by
    by_contra! h; rw [Fin.succAbove_of_le_castSucc idx k (Fin.le_def.mpr h)] at hk
    exact absurd hk (not_lt.mpr (Fin.le_def.mpr (by simp; omega)))
  have hgt : ∀ k : Fin (n + 1), idx < idx.succAbove k → idx.1 ≤ k.1 := fun k hk ↦ by
    by_contra! h; rw [Fin.succAbove_of_castSucc_lt idx k (Fin.lt_def.mpr h)] at hk
    exact absurd hk (not_lt.mpr (Fin.le_def.mpr (by simp; omega)))
  intro p q hpq; by_cases hp : p = idx
  · subst hp; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hpq.ne'
    simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hhi k (hgt k hpq)
  · by_cases hq : q = idx
    · subst hq; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hp
      simpa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using hlo k (hlt k hpq)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hp; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
      simpa [Fin.insertNth_apply_succAbove] using
        hf ((Fin.strictMono_succAbove idx).lt_iff_lt.mp hpq)

/-- Inserting `θNew ∈ (θ i, circleArcUpper θ i)` preserves `IsStrictCircleAngles`. -/
theorem isStrictCircleAngles_insertCircleAngle {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ : IsStrictCircleAngles θ) (i : Fin (n + 1)) {θNew : ℝ}
    (hNew : θNew ∈ Set.Ioo (θ i) (circleArcUpper θ i)) :
    IsStrictCircleAngles (insertCircleAngle θ i θNew) := by
  rw [insertCircleAngle_def]; by_cases hi : i.1 + 1 < n + 1
  · rw [dite_eq_left hi, circleArcUpper_of_lt θ hi, mem_Ioo] at *
    let idx : Fin (n + 2) := ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩
    have h0 : idx.succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt idx 0 (Fin.lt_def.mpr (by simp [idx]))
    have hl : idx.succAbove (Fin.last n) = Fin.last (n + 1) :=
      Fin.succAbove_of_le_castSucc idx (Fin.last n) (Fin.le_def.mpr (by simp [idx]; omega))
    refine ⟨strictMono_insertNth_real hθ.strictMono idx
      (fun k hk ↦ (hθ.strictMono.monotone (Fin.le_def.mpr (by dsimp [idx] at hk; omega))).trans_lt
        hNew.1) (fun k hk ↦ hNew.2.trans_le (hθ.strictMono.monotone (Fin.le_def.mpr hk))),
      by rw [← h0, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; exact hθ.zero_le,
      by rw [← hl, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; exact hθ.last_lt⟩
  · have hilast : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [dite_eq_right hi]; subst hilast; rw [circleArcUpper_last, mem_Ioo] at hNew
    by_cases hlt : θNew < 2 * Real.pi
    · rw [ite_eq_left hlt]; let idx := Fin.last (n + 1)
      have h0 : idx.succAbove 0 = 0 :=
        Fin.succAbove_of_castSucc_lt idx 0 (Fin.lt_def.mpr (by simp [idx]))
      refine ⟨strictMono_insertNth_real hθ.strictMono idx
        (fun k _ ↦ (hθ.strictMono.monotone (Fin.le_last k)).trans_lt hNew.1)
        (fun k hk ↦ absurd hk (by simp [idx]; omega)),
        by rw [← h0, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; exact hθ.zero_le,
        by rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]; exact hlt⟩
    · rw [ite_eq_right hlt]; refine ⟨Fin.strictMono_iff_lt_succ.mpr fun p ↦ ?_,
        by simpa using sub_nonneg.mpr (not_lt.mp hlt), ?_⟩
      · induction p using Fin.cases with
        | zero => simp only [Fin.castSucc_zero, Fin.cons_zero (α := fun _ ↦ ℝ), Fin.cons_succ]
                  linarith [hNew.2]
        | succ q => simp only [Fin.castSucc_succ, Fin.cons_succ]
                    exact hθ.strictMono Fin.castSucc_lt_succ
      · rw [show Fin.last (n + 1) = (Fin.last n).succ from Fin.ext rfl, Fin.cons_succ]
        exact hθ.last_lt

private lemma range_fin_insertNth {n : ℕ} (idx : Fin (n + 2)) (a : ℝ) (f : Fin (n + 1) → ℝ) :
    Set.range (Fin.insertNth idx a f) = insert a (Set.range f) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩; by_cases hk : k = idx
    · exact Or.inl (hk ▸ Fin.insertNth_apply_same (α := fun _ ↦ ℝ) idx a f)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      exact Or.inr ⟨j, (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) idx a f j).symm⟩
  · rintro (hx | ⟨j, rfl⟩)
    · exact ⟨idx, hx ▸ Fin.insertNth_apply_same (α := fun _ ↦ ℝ) idx a f⟩
    · exact ⟨_, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) idx a f j⟩

/-- Support-node range identity for `insertCircleAngle`, invariant under `2 * π` wrapping. -/
theorem range_circleNode_insertCircleAngle {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (θNew : ℝ) : Set.range (circleNode (insertCircleAngle θ i θNew)) =
      insert (Complex.exp ((θNew : ℂ) * Complex.I)) (Set.range (circleNode θ)) := by
  have hr : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ), Set.range (circleNode g) =
      (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) '' Set.range g :=
    fun _ _ ↦ by ext z; simp [circleNode_def]
  rw [hr, hr, insertCircleAngle_def]; by_cases hi : i.1 + 1 < n + 1
  · rw [dite_eq_left hi, range_fin_insertNth, Set.image_insert_eq]
  · rw [dite_eq_right hi]; by_cases hlt : θNew < 2 * Real.pi
    · rw [ite_eq_left hlt, range_fin_insertNth, Set.image_insert_eq]
    · rw [ite_eq_right hlt]
      have hx : Complex.exp (((θNew - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θNew : ℂ) * Complex.I) := by
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, div_one]
      rw [show Set.range (Fin.cons (θNew - 2 * Real.pi) θ) = insert (θNew - 2 * Real.pi)
        (Set.range θ) by ext y; simp [Fin.exists_fin_succ], Set.image_insert_eq, hx]

end CircleAngleSubdivision

/-! ### 2. `aaaz` Adaptive Step Definitions, Early Exit, and Stopping -/

section AaazStepDefs

/-- Flattened periodic circle sample grid `Fin ((n + 1) * aaaxSamplePerInterval (n + 1)) → ℂ`. -/
noncomputable def aaazSampleFlat {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    Fin ((n + 1) * aaaxSamplePerInterval (n + 1)) → ℂ :=
  circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ∘ finProdFinEquiv.symm
theorem aaazSampleFlat_def {n : ℕ} (θ : Fin (n + 1) → ℝ) : aaazSampleFlat θ =
    circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ∘ finProdFinEquiv.symm := by rfl
@[simp, grind =] theorem aaazSampleFlat_apply {n : ℕ} (θ : Fin (n + 1) → ℝ)
    (r : Fin ((n + 1) * aaaxSamplePerInterval (n + 1))) : aaazSampleFlat θ r =
      circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) (finProdFinEquiv.symm r) := by rfl

/-- Unit-norm complex Loewner minimal singular-vector weights on `n + 1` circle support nodes. -/
noncomputable def aaazWeights {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℂ :=
  (barycentricLoewnerMinimizer (aaazSampleFlat θ) (f ∘ aaazSampleFlat θ)
    (circleNode θ) (f ∘ circleNode θ)).ofLp
theorem aaazWeights_def {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) : aaazWeights f θ =
    (barycentricLoewnerMinimizer (aaazSampleFlat θ) (f ∘ aaazSampleFlat θ)
      (circleNode θ) (f ∘ circleNode θ)).ofLp := by rfl
@[simp, grind =] theorem norm_toLp_aaazWeights {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) :
    ‖WithLp.toLp 2 (aaazWeights f θ)‖ = 1 := norm_barycentricLoewnerMinimizer _ _ _ _

section MaxError
variable {κ : Type*} [Fintype κ] [Nonempty κ]
/-- Discrete `∞`-norm approximation error `max_{i : κ} ‖f (z i) - r (z i)‖`. -/
noncomputable def circleGridMaxError (f r : ℂ → ℂ) (z : κ → ℂ) : ℝ :=
  (Finset.univ.image fun i : κ ↦ ‖f (z i) - r (z i)‖).max' (Finset.univ_nonempty.image _)
theorem circleGridMaxError_def (f r : ℂ → ℂ) (z : κ → ℂ) : circleGridMaxError f r z =
    (Finset.univ.image fun i : κ ↦ ‖f (z i) - r (z i)‖).max' (Finset.univ_nonempty.image _) :=
  by rfl
theorem norm_sub_le_circleGridMaxError (f r : ℂ → ℂ) (z : κ → ℂ) (i : κ) :
    ‖f (z i) - r (z i)‖ ≤ circleGridMaxError f r z := circleGridMaxError_def f r z ▸
  Finset.le_max' _ (‖f (z i) - r (z i)‖) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
theorem circleGridMaxError_nonneg (f r : ℂ → ℂ) (z : κ → ℂ) : 0 ≤ circleGridMaxError f r z :=
  let ⟨i⟩ := ‹Nonempty κ›; (norm_nonneg _).trans (norm_sub_le_circleGridMaxError f r z i)
theorem exists_eq_circleGridMaxError (f r : ℂ → ℂ) (z : κ → ℂ) :
    ∃ i : κ, ‖f (z i) - r (z i)‖ = circleGridMaxError f r z := by
  rcases Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image fun i : κ ↦ ‖f (z i) - r (z i)‖)
    (Finset.univ_nonempty.image _)) with ⟨i, -, hi⟩; exact ⟨i, hi⟩
end MaxError

/-- Greedy index maximizing `‖f(z) - r(z)‖` over `Fin (n + 1) × Fin p` via `barycentricReval`. -/
noncomputable def aaazGreedyIndex {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℂ) (p : ℕ) (hp : 0 < p) : Fin (n + 1) × Fin p :=
  @Classical.choose _ _ (@exists_eq_circleGridMaxError (Fin (n + 1) × Fin p) _ ⟨(0, ⟨0, hp⟩)⟩ f
    (barycentricReval (activeSupport w) (circleNode θ) w (f ∘ circleNode θ))
    (circleSampleGrid θ p))
theorem aaazGreedyIndex_def {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℂ)
    (p : ℕ) (hp : 0 < p) : aaazGreedyIndex f θ w p hp = @Classical.choose _ _
      (@exists_eq_circleGridMaxError (Fin (n + 1) × Fin p) _ ⟨(0, ⟨0, hp⟩)⟩ f
        (barycentricReval (activeSupport w) (circleNode θ) w (f ∘ circleNode θ))
        (circleSampleGrid θ p)) := by rfl
theorem aaazGreedyIndex_maximizes {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℂ) (p : ℕ) (hp : 0 < p) (ik' : Fin (n + 1) × Fin p) :
    ‖f (circleSampleGrid θ p ik') - barycentricReval (activeSupport w) (circleNode θ) w
        (f ∘ circleNode θ) (circleSampleGrid θ p ik')‖ ≤
      ‖f (circleSampleGrid θ p (aaazGreedyIndex f θ w p hp)) - barycentricReval (activeSupport w)
        (circleNode θ) w (f ∘ circleNode θ)
        (circleSampleGrid θ p (aaazGreedyIndex f θ w p hp))‖ := by
  have hs := @Classical.choose_spec _ _ (@exists_eq_circleGridMaxError (Fin (n + 1) × Fin p) _
    ⟨(0, ⟨0, hp⟩)⟩ f (barycentricReval (activeSupport w) (circleNode θ) w (f ∘ circleNode θ))
    (circleSampleGrid θ p))
  rw [← aaazGreedyIndex_def f θ w p hp] at hs; rw [hs]
  exact @norm_sub_le_circleGridMaxError (Fin (n + 1) × Fin p) _ ⟨(0, ⟨0, hp⟩)⟩ _ _ _ ik'

/-- `∞`-norm sample error at step `n + 1` via `barycentricReval (activeSupport (aaazWeights f θ))`.
-/
noncomputable def aaazStepError {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) : ℝ :=
  @circleGridMaxError _ _ ⟨(0, ⟨0, aaaxSamplePerInterval_pos (n + 1)⟩)⟩ f
    (barycentricReval (activeSupport (aaazWeights f θ)) (circleNode θ) (aaazWeights f θ)
      (f ∘ circleNode θ)) (circleSampleGrid θ (aaaxSamplePerInterval (n + 1)))
theorem aaazStepError_def {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) : aaazStepError f θ =
    @circleGridMaxError _ _ ⟨(0, ⟨0, aaaxSamplePerInterval_pos (n + 1)⟩)⟩ f
      (barycentricReval (activeSupport (aaazWeights f θ)) (circleNode θ) (aaazWeights f θ)
        (f ∘ circleNode θ)) (circleSampleGrid θ (aaaxSamplePerInterval (n + 1))) := by rfl
theorem aaazStepError_nonneg {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) : 0 ≤ aaazStepError f θ :=
  @circleGridMaxError_nonneg _ _ ⟨(0, ⟨0, aaaxSamplePerInterval_pos (n + 1)⟩)⟩ _ _ _
theorem aaazStepError_le {n : ℕ} {f : ℂ → ℂ} {θ : Fin (n + 1) → ℝ} {B : ℝ}
    (hB : ∀ ik, ‖f (circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ik) -
      barycentricReval (activeSupport (aaazWeights f θ)) (circleNode θ) (aaazWeights f θ)
        (f ∘ circleNode θ) (circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ik)‖ ≤ B) :
    aaazStepError f θ ≤ B := by
  rw [aaazStepError_def, @circleGridMaxError_def _ _ ⟨(0, ⟨0, aaaxSamplePerInterval_pos (n + 1)⟩)⟩]
  exact Finset.max'_le _ _ _ fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨ik, -, rfl⟩; exact hB ik
theorem le_aaazStepError {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ)
    (ik : Fin (n + 1) × Fin (aaaxSamplePerInterval (n + 1))) :
    ‖f (circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ik) -
      barycentricReval (activeSupport (aaazWeights f θ)) (circleNode θ) (aaazWeights f θ)
        (f ∘ circleNode θ) (circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ik)‖ ≤
      aaazStepError f θ :=
  @norm_sub_le_circleGridMaxError _ _ ⟨(0, ⟨0, aaaxSamplePerInterval_pos (n + 1)⟩)⟩ _ _ _ ik

/-- Combined support and sample function values, and running maximum `fmax` at step `n + 1`. -/
noncomputable def aaazGridVals {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) :
    Fin (n + 1) ⊕ (Fin (n + 1) × Fin (aaaxSamplePerInterval (n + 1))) → ℂ :=
  Sum.elim (f ∘ circleNode θ) (f ∘ circleSampleGrid θ (aaaxSamplePerInterval (n + 1)))
/-- Running maximum magnitude `fmax` over circle support and sample nodes at step `n + 1`. -/
noncomputable def aaazFmax {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ.image fun r ↦ ‖aaazGridVals f θ r‖).max' (Finset.univ_nonempty.image _)
theorem aaazFmax_def {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) : aaazFmax f θ =
    (Finset.univ.image fun r ↦ ‖aaazGridVals f θ r‖).max' (Finset.univ_nonempty.image _) := by rfl
theorem norm_apply_support_le_aaazFmax {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ‖f (circleNode θ j)‖ ≤ aaazFmax f θ :=
  aaazFmax_def f θ ▸ Finset.le_max' _ (‖aaazGridVals f θ (Sum.inl j)‖)
    (Finset.mem_image.mpr ⟨Sum.inl j, Finset.mem_univ _, rfl⟩)
theorem norm_apply_sample_le_aaazFmax {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ)
    (ik : Fin (n + 1) × Fin (aaaxSamplePerInterval (n + 1))) :
    ‖f (circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ik)‖ ≤ aaazFmax f θ :=
  aaazFmax_def f θ ▸ Finset.le_max' _ (‖aaazGridVals f θ (Sum.inr ik)‖)
    (Finset.mem_image.mpr ⟨Sum.inr ik, Finset.mem_univ _, rfl⟩)

/-- Initial 12-point grid (`circleInitAngles`, `p = 5`), mean, std, and early exit. -/
noncomputable def aaazInitGrid : Fin 2 ⊕ (Fin 2 × Fin 5) → ℂ :=
  Sum.elim (circleNode circleInitAngles) (circleSampleGrid circleInitAngles 5)
theorem aaazInitGrid_def : aaazInitGrid =
    Sum.elim (circleNode circleInitAngles) (circleSampleGrid circleInitAngles 5) := by rfl
theorem aaazInitGrid_mem_sphere (r : Fin 2 ⊕ (Fin 2 × Fin 5)) :
    aaazInitGrid r ∈ sphere (0 : ℂ) 1 := by
  cases r with
  | inl j => exact circleNode_mem_sphere _ j | inr ik => exact circleSampleGrid_mem_sphere _ 5 ik
/-- Mean of `f` over the 12-point initial unit-circle grid `aaazInitGrid`. -/
noncomputable def aaazInitMean (f : ℂ → ℂ) : ℂ :=
  (∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), f (aaazInitGrid r)) / 12
theorem aaazInitMean_def (f : ℂ → ℂ) :
    aaazInitMean f = (∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), f (aaazInitGrid r)) / 12 := by rfl
/-- Sample standard deviation of `f` over the 12-point initial grid `aaazInitGrid`. -/
noncomputable def aaazInitStd (f : ℂ → ℂ) : ℝ :=
  Real.sqrt ((∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), ‖f (aaazInitGrid r) - aaazInitMean f‖ ^ 2) / 11)
theorem aaazInitStd_def (f : ℂ → ℂ) : aaazInitStd f = Real.sqrt
    ((∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), ‖f (aaazInitGrid r) - aaazInitMean f‖ ^ 2) / 11) := by rfl
theorem aaazInitStd_nonneg (f : ℂ → ℂ) : 0 ≤ aaazInitStd f := Real.sqrt_nonneg _
theorem aaazInitStd_eq_zero_iff (f : ℂ → ℂ) :
    aaazInitStd f = 0 ↔ ∀ r, f (aaazInitGrid r) = aaazInitMean f := by
  have hnn : 0 ≤ (∑ r, ‖f (aaazInitGrid r) - aaazInitMean f‖ ^ 2) / 11 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  rw [aaazInitStd_def, Real.sqrt_eq_zero hnn, div_eq_zero_iff, or_iff_left (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _]; simp [sub_eq_zero]
/-- Pre-loop constant early-exit condition for `aaaz`. -/
def AaazEarlyExit (deg : ℕ) (tol : ℝ) (f : ℂ → ℂ) : Prop :=
  deg = 0 ∨ aaazInitStd f = 0 ∨ aaazInitStd f ≤ tol * ‖aaazInitMean f‖
theorem aaazEarlyExit_def (deg : ℕ) (tol : ℝ) (f : ℂ → ℂ) : AaazEarlyExit deg tol f =
    (deg = 0 ∨ aaazInitStd f = 0 ∨ aaazInitStd f ≤ tol * ‖aaazInitMean f‖) := by rfl
@[simp, grind =] theorem aaazEarlyExit_iff {deg : ℕ} {tol : ℝ} {f : ℂ → ℂ} :
    AaazEarlyExit deg tol f ↔
      deg = 0 ∨ aaazInitStd f = 0 ∨ aaazInitStd f ≤ tol * ‖aaazInitMean f‖ := by rfl

/-- Constant degree-`0` approximant on `AaazEarlyExit` with `¬ HasBadPole mero ![1] ![1]`. -/
theorem aaazEarlyExit_const_approximant (mero : Bool) {deg : ℕ} {tol : ℝ} {f : ℂ → ℂ}
    (h : AaazEarlyExit deg tol f) :
    let s : Fin 1 → ℂ := ![1]; let w : Fin 1 → ℂ := ![1]
    let r : ℂ → ℂ := barycentricPolyQuot (activeSupport w) s w (fun _ ↦ aaazInitMean f)
    let rReval : ℂ → ℂ := barycentricReval (activeSupport w) s w (fun _ ↦ aaazInitMean f)
    ¬ HasBadPole mero s w ∧
      (barycentricNumPoly (activeSupport w) s w (fun _ ↦ aaazInitMean f)).natDegree = 0 ∧
      (barycentricDenPoly (activeSupport w) s w).natDegree = 0 ∧
      (∀ z : ℂ, r z = aaazInitMean f) ∧ (∀ z : ℂ, rReval z = aaazInitMean f) ∧
      (∀ z : ℂ, AnalyticAt ℂ r z) ∧
      (deg = 0 ∨ (∀ i, r (aaazInitGrid i) = f (aaazInitGrid i)) ∨
        (aaazInitStd f ≤ tol * ‖aaazInitMean f‖ ∧
          ∀ i, ‖f (aaazInitGrid i) - r (aaazInitGrid i)‖ ≤ Real.sqrt 11 * aaazInitStd f)) := by
  intro s w r rReval
  have hsup : activeSupport w = Finset.univ := by ext j; fin_cases j; simp [w]
  have hden : ∀ z : ℂ, (barycentricDenPoly (activeSupport w) s w).eval z = 1 :=
    fun z ↦ by rw [hsup, barycentricDenPoly_def]; simp [s, w]
  have hbad : ¬ HasBadPole mero s w := by
    cases mero <;> [rw [hasBadPole_false_iff]; rw [hasBadPole_true_iff]] <;>
      rintro ⟨z, -, hz⟩ <;> exact one_ne_zero (hden z ▸ hz)
  have hr : ∀ z : ℂ, r z = aaazInitMean f :=
    fun z ↦ barycentricPolyQuot_const _ (by rw [hden z]; exact one_ne_zero)
  refine ⟨hbad, hsup ▸ Nat.eq_zero_of_le_zero ((barycentricNumPoly_natDegree_le _ _ _ _).trans
      (by simp)), hsup ▸ Nat.eq_zero_of_le_zero ((barycentricDenPoly_natDegree_le _ _ _).trans
      (by simp)), hr, fun z ↦ (barycentricReval_activeSupport_eq_barycentricPolyQuot
      (fun a _ b _ _ ↦ Subsingleton.elim a b) _ z).trans (hr z),
    fun z ↦ analyticAt_barycentricPolyQuot _ (by rw [hden z]; exact one_ne_zero), ?_⟩
  rcases h with hdeg | h0 | hrel
  · exact Or.inl hdeg
  · exact Or.inr (Or.inl fun i ↦ by rw [hr, (aaazInitStd_eq_zero_iff f).mp h0 i])
  · refine Or.inr (Or.inr ⟨hrel, fun i ↦ ?_⟩)
    rw [hr, aaazInitStd_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11),
      mul_div_cancel₀ _ (by norm_num : (11 : ℝ) ≠ 0), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j ↦ ‖f (aaazInitGrid j) - aaazInitMean f‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))

/-- Stopping criterion for `aaaz` main loop, reusing `AaaxShouldStop`. -/
def AaazShouldStop (deg : ℕ) (tol : ℝ) (m m0 : ℕ) (bad : Prop) (err err0 fmax : ℝ) : Prop :=
  AaaxShouldStop deg tol m m0 bad err err0 fmax
theorem aaazShouldStop_def (deg : ℕ) (tol : ℝ) (m m0 : ℕ) (bad : Prop) (err err0 fmax : ℝ) :
    AaazShouldStop deg tol m m0 bad err err0 fmax =
      AaaxShouldStop deg tol m m0 bad err err0 fmax := by rfl
@[simp, grind =] theorem aaazShouldStop_iff {deg : ℕ} {tol : ℝ} {m m0 : ℕ} {bad : Prop}
    {err err0 fmax : ℝ} : AaazShouldStop deg tol m m0 bad err err0 fmax ↔
      (¬ bad ∧ 0 < fmax ∧ err ≤ tol * fmax) ∨ m = deg + 1 ∨
        (m - m0 ≥ 10 ∧ 0 < fmax ∧ 100 * err0 < fmax) := by
  rw [aaazShouldStop_def, aaaxShouldStop_iff]

end AaazStepDefs

/-! ### 3. `AaazReachable` Inductive Loop, Invariant, `step_or_stop`, and Fine-Grid Check -/

section AaazLoop

/-- Reachability for `aaaz` states `(n, θ, n0, θ0, w0, err0)`. -/
inductive AaazReachable (f : ℂ → ℂ) (mero : Bool) (deg : ℕ) (tol : ℝ) :
    ∀ (n : ℕ), (Fin (n + 1) → ℝ) → ∀ (n0 : ℕ), (Fin (n0 + 1) → ℝ) → (Fin (n0 + 1) → ℂ) → ℝ → Prop
  | init (hloop : ¬ AaazEarlyExit deg tol f) :
      AaazReachable f mero deg tol 1 circleInitAngles 1 circleInitAngles circleInitWeights
        (aaazInitStd f)
  | step_save {n : ℕ} {θ : Fin (n + 1) → ℝ} {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ}
      {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ} (hreach : AaazReachable f mero deg tol n θ n0 θ0 w0 err0)
      (hgood : ¬ HasBadPole mero (circleNode θ) (aaazWeights f θ))
      (herr : aaazStepError f θ < err0) (hcont : ¬ AaazShouldStop deg tol (n + 1) (n + 1) False
        (aaazStepError f θ) (aaazStepError f θ) (aaazFmax f θ)) :
      AaazReachable f mero deg tol (n + 1) (insertCircleAngle θ
        (aaazGreedyIndex f θ (aaazWeights f θ) (aaaxSamplePerInterval (n + 1))
          (aaaxSamplePerInterval_pos (n + 1))).1
        (circleSampleAngle θ (aaaxSamplePerInterval (n + 1)) (aaazGreedyIndex f θ (aaazWeights f θ)
          (aaaxSamplePerInterval (n + 1)) (aaaxSamplePerInterval_pos (n + 1)))))
        n θ (aaazWeights f θ) (aaazStepError f θ)
  | step_keep {n : ℕ} {θ : Fin (n + 1) → ℝ} {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ}
      {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ} (hreach : AaazReachable f mero deg tol n θ n0 θ0 w0 err0)
      (hskip : HasBadPole mero (circleNode θ) (aaazWeights f θ) ∨ err0 ≤ aaazStepError f θ)
      (hcont : ¬ AaazShouldStop deg tol (n + 1) (n0 + 1)
        (HasBadPole mero (circleNode θ) (aaazWeights f θ))
        (aaazStepError f θ) err0 (aaazFmax f θ)) :
      AaazReachable f mero deg tol (n + 1) (insertCircleAngle θ
        (aaazGreedyIndex f θ (aaazWeights f θ) (aaaxSamplePerInterval (n + 1))
          (aaaxSamplePerInterval_pos (n + 1))).1
        (circleSampleAngle θ (aaaxSamplePerInterval (n + 1)) (aaazGreedyIndex f θ (aaazWeights f θ)
          (aaaxSamplePerInterval (n + 1)) (aaaxSamplePerInterval_pos (n + 1))))) n0 θ0 w0 err0
  | finish_save {n : ℕ} {θ : Fin (n + 1) → ℝ} {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ}
      {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ} (hreach : AaazReachable f mero deg tol n θ n0 θ0 w0 err0)
      (hgood : ¬ HasBadPole mero (circleNode θ) (aaazWeights f θ))
      (herr : aaazStepError f θ < err0) :
      AaazReachable f mero deg tol n θ n θ (aaazWeights f θ) (aaazStepError f θ)

private lemma not_hasBadPoleOnCircle_of_not_hasBadPole (mero : Bool) {m : ℕ} {s w : Fin m → ℂ}
    (h : ¬ HasBadPole mero s w) : ¬ HasBadPoleOnCircle s w := by
  cases mero <;> [rw [hasBadPole_false_iff] at h; rw [hasBadPole_true_iff] at h]
  · exact fun hc ↦ h ((hasBadPoleInClosedDisk_iff_open_or_circle s w).mpr (Or.inr hc))
  · exact h

/-- **Continuum Circle/Disk AAA Invariant Theorem** for `AaazReachable`. -/
theorem AaazReachable.invariant {f : ℂ → ℂ} {mero : Bool} {deg : ℕ} {tol : ℝ} {n : ℕ}
    {θ : Fin (n + 1) → ℝ} {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ} {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
    (h : AaazReachable f mero deg tol n θ n0 θ0 w0 err0) :
    ¬ AaazEarlyExit deg tol f ∧ 1 ≤ n ∧ n ≤ deg ∧ IsStrictCircleAngles θ ∧
      (∀ (ik : Fin (n + 1) × Fin (aaaxSamplePerInterval (n + 1))) (j : Fin (n + 1)),
        circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ik ∈ sphere (0 : ℂ) 1 ∧
          circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ik ≠ circleNode θ j) ∧
      1 ≤ n0 ∧ n0 ≤ n ∧ IsStrictCircleAngles θ0 ∧ 0 ≤ err0 ∧ err0 ≤ aaazInitStd f ∧
      ¬ HasBadPole mero (circleNode θ0) w0 ∧ w0 ≠ 0 ∧ (activeSupport w0).Nonempty ∧
      (∀ j : Fin (n0 + 1), w0 j ≠ 0 →
        barycentricReval (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0)
          (circleNode θ0 j) = f (circleNode θ0 j)) ∧
      (∀ (p : ℕ) (ik : Fin (n0 + 1) × Fin p),
        barycentricDen Finset.univ (circleNode θ0) w0 (circleSampleGrid θ0 p ik) ≠ 0) ∧
      (if mero then
        (∃ U : Set ℂ, IsOpen U ∧ sphere (0 : ℂ) 1 ⊆ U ∧ AnalyticOnNhd ℂ
          (barycentricReval (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0)) U) ∧
          ContinuousOn (barycentricReval (activeSupport w0) (circleNode θ0) w0
            (f ∘ circleNode θ0)) (sphere (0 : ℂ) 1)
      else
        (∃ U : Set ℂ, IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧ AnalyticOnNhd ℂ
          (barycentricReval (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0)) U) ∧
          ContinuousOn (barycentricReval (activeSupport w0) (circleNode θ0) w0
            (f ∘ circleNode θ0)) (closedBall (0 : ℂ) 1)) ∧
      (mero = false → ∃ hgood0 : ¬ HasBadPoleInClosedDisk (circleNode θ0) w0,
        Complex.IsDiskAnalyticRational n0 n0
          (barycentricDiskAlgebra (circleNode θ0) w0 (f ∘ circleNode θ0) hgood0)) := by
  have hcore : ¬ AaazEarlyExit deg tol f ∧ 1 ≤ n ∧ n ≤ deg ∧ IsStrictCircleAngles θ ∧
      1 ≤ n0 ∧ n0 ≤ n ∧ IsStrictCircleAngles θ0 ∧ 0 ≤ err0 ∧ err0 ≤ aaazInitStd f ∧
      ¬ HasBadPole mero (circleNode θ0) w0 := by
    induction h with
    | init hloop =>
      have hp : ¬ HasBadPole mero (circleNode circleInitAngles) circleInitWeights := by
        rw [circleNode_circleInitAngles_eq]
        cases mero <;> [rw [hasBadPole_false_iff]; rw [hasBadPole_true_iff]]
        · exact not_hasBadPoleInClosedDisk_circleInit
        · exact fun hc ↦ not_hasBadPoleInClosedDisk_circleInit
            ((hasBadPoleInClosedDisk_iff_open_or_circle _ _).mpr (Or.inr hc))
      exact ⟨hloop, le_rfl, Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hloop (Or.inl h0),
        isStrictCircleAngles_circleInitAngles, le_rfl, le_rfl,
        isStrictCircleAngles_circleInitAngles, aaazInitStd_nonneg f, le_rfl, hp⟩
    | @step_save m θc _ _ _ _ _ hgood herr hcont ih =>
      rcases ih with ⟨hloop, hm, hdeg, hθ, _, _, _, _, herr0, _⟩
      have hne : m + 1 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      exact ⟨hloop, by omega, by omega, isStrictCircleAngles_insertCircleAngle hθ _
        (circleSampleAngle_mem_Ioo hθ.strictMono hθ.zero_le hθ.last_lt _ _),
        hm, Nat.le_succ m, hθ, aaazStepError_nonneg f θc, herr.le.trans herr0, hgood⟩
    | @step_keep m θc _ _ _ _ _ _ hcont ih =>
      rcases ih with ⟨hloop, hm, hdeg, hθ, hn0, hle, hθ0, herr0_nn, herr0, hgood0⟩
      have hne : m + 1 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      exact ⟨hloop, by omega, by omega, isStrictCircleAngles_insertCircleAngle hθ _
        (circleSampleAngle_mem_Ioo hθ.strictMono hθ.zero_le hθ.last_lt _ _),
        hn0, Nat.le_succ_of_le hle, hθ0, herr0_nn, herr0, hgood0⟩
    | finish_save _ hgood herr ih =>
      rcases ih with ⟨hloop, hm, hdeg, hθ, _, _, _, _, herr0, _⟩
      exact ⟨hloop, hm, hdeg, hθ, hm, le_rfl, hθ,
        aaazStepError_nonneg f _, herr.le.trans herr0, hgood⟩
  rcases hcore with ⟨hloop, hn, hdeg, hθ, hn0, hle, hθ0, herr0_nn, herr0, hgood0⟩
  obtain ⟨hw_ne, hsupp⟩ := w_ne_zero_of_not_hasBadPole mero hgood0
  have hinj0 : Set.InjOn (circleNode θ0) (activeSupport w0) := hθ0.node_injective.injOn
  have hreq : barycentricReval (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0) =
      barycentricPolyQuot (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0) :=
    funext (barycentricReval_activeSupport_eq_barycentricPolyQuot hinj0 (f ∘ circleNode θ0))
  have hden : ∀ (p : ℕ) (ik : Fin (n0 + 1) × Fin p),
      barycentricDen Finset.univ (circleNode θ0) w0 (circleSampleGrid θ0 p ik) ≠ 0 := fun p ik ↦ by
    have hp : (barycentricDenPoly (activeSupport w0) (circleNode θ0) w0).eval
        (circleSampleGrid θ0 p ik) ≠ 0 :=
      fun h0 ↦ not_hasBadPoleOnCircle_of_not_hasBadPole mero hgood0
        ⟨_, circleSampleGrid_mem_sphere θ0 p ik, h0⟩
    have hn' : circleSampleGrid θ0 p ik ∉ circleNode θ0 '' ↑(activeSupport w0) := fun ⟨j, _, hj⟩ ↦
      circleSampleGrid_ne_circleNode hθ0.strictMono hθ0.zero_le hθ0.last_lt p ik j hj.symm
    have hd := mt (barycentricDenPoly_eval_eq_zero_iff w0 hn').mpr hp
    rwa [barycentricDen_activeSupport] at hd
  refine ⟨hloop, hn, hdeg, hθ, fun ik j ↦ ⟨circleSampleGrid_mem_sphere θ _ ik,
      circleSampleGrid_ne_circleNode hθ.strictMono hθ.zero_le hθ.last_lt _ ik j⟩,
    hn0, hle, hθ0, herr0_nn, herr0, hgood0, hw_ne, hsupp,
    fun j hwj ↦ barycentricReval_activeSupport_node hinj0 (f ∘ circleNode θ0) hwj, hden, ?_, ?_⟩
  · cases mero with
    | false =>
      have hb : ¬ HasBadPoleInClosedDisk (circleNode θ0) w0 := by simpa using hgood0
      obtain ⟨U, hUo, hUs, hUa⟩ :=
        analyticOnNhd_eval_of_not_hasBadPoleInClosedDisk hb (f ∘ circleNode θ0)
      rw [ite_eq_right_iff.mpr (by simp), hreq]
      exact ⟨⟨U, hUo, hUs, hUa⟩, (hUa.mono hUs).continuousOn⟩
    | true =>
      have hb : ¬ HasBadPoleOnCircle (circleNode θ0) w0 := by simpa using hgood0
      obtain ⟨U, hUo, hUs, hUa⟩ :=
        analyticOnNhd_eval_of_not_hasBadPoleOnCircle hb (f ∘ circleNode θ0)
      rw [ite_eq_left_iff.mpr (by simp), hreq]
      exact ⟨⟨U, hUo, hUs, hUa⟩, (hUa.mono hUs).continuousOn⟩
  · intro hm; subst hm
    have hb : ¬ HasBadPoleInClosedDisk (circleNode θ0) w0 := by simpa using hgood0
    exact ⟨hb, by
      simpa using isDiskAnalyticRational_barycentric (circleNode θ0) w0 (f ∘ circleNode θ0) hb⟩

theorem AaazReachable.not_hasBadPoleInClosedDisk {f : ℂ → ℂ} {deg : ℕ} {tol : ℝ} {n : ℕ}
    {θ : Fin (n + 1) → ℝ} {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ} {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
    (h : AaazReachable f false deg tol n θ n0 θ0 w0 err0) :
    ¬ HasBadPoleInClosedDisk (circleNode θ0) w0 := by
  simpa only [hasBadPole_false_iff] using h.invariant.2.2.2.2.2.2.2.2.2.2.1

/-- Progress-or-termination dichotomy for `AaazReachable`. -/
theorem AaazReachable.step_or_stop {f : ℂ → ℂ} {mero : Bool} {deg : ℕ} {tol : ℝ} {n : ℕ}
    {θ : Fin (n + 1) → ℝ} {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ} {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
    (h : AaazReachable f mero deg tol n θ n0 θ0 w0 err0) :
    (∃ (n0' : ℕ) (θ0' : Fin (n0' + 1) → ℝ) (w0' : Fin (n0' + 1) → ℂ) (err0' : ℝ),
        AaazReachable f mero deg tol n θ n0' θ0' w0' err0' ∧
        AaazShouldStop deg tol (n + 1) (n0' + 1) (HasBadPole mero (circleNode θ) (aaazWeights f θ))
          (aaazStepError f θ) err0' (aaazFmax f θ)) ∨
      ∃ (θ' : Fin (n + 2) → ℝ) (n0' : ℕ) (θ0' : Fin (n0' + 1) → ℝ)
          (w0' : Fin (n0' + 1) → ℂ) (err0' : ℝ),
        AaazReachable f mero deg tol (n + 1) θ' n0' θ0' w0' err0' := by
  let err := aaazStepError f θ; let bad := HasBadPole mero (circleNode θ) (aaazWeights f θ)
  by_cases hc : ¬ bad ∧ err < err0
  · by_cases hs : AaazShouldStop deg tol (n + 1) (n + 1) bad err err (aaazFmax f θ)
    · exact Or.inl ⟨n, θ, aaazWeights f θ, err, AaazReachable.finish_save h hc.1 hc.2, hs⟩
    · exact Or.inr ⟨_, _, _, _, _, AaazReachable.step_save h hc.1 hc.2
        (by rw [eq_false hc.1] at hs; exact hs)⟩
  · have hskip : bad ∨ err0 ≤ err := by rwa [not_and_or, not_not, not_lt] at hc
    by_cases hs : AaazShouldStop deg tol (n + 1) (n0 + 1) bad err err0 (aaazFmax f θ)
    · exact Or.inl ⟨n0, θ0, w0, err0, h, hs⟩
    · exact Or.inr ⟨_, _, _, _, _, AaazReachable.step_keep h hskip hs⟩

/-- A-posteriori finer grid `[circleNode θ; circleSampleGrid θ 30]` and `∞`-norm error. -/
noncomputable def aaazFineGrid {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    Fin (n + 1) ⊕ (Fin (n + 1) × Fin 30) → ℂ := Sum.elim (circleNode θ) (circleSampleGrid θ 30)
theorem aaazFineGrid_def {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    aaazFineGrid θ = Sum.elim (circleNode θ) (circleSampleGrid θ 30) := by rfl
@[simp, grind =] theorem aaazFineGrid_inl {n : ℕ} (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    aaazFineGrid θ (Sum.inl j) = circleNode θ j := by rfl
@[simp, grind =] theorem aaazFineGrid_inr {n : ℕ} (θ : Fin (n + 1) → ℝ)
    (ik : Fin (n + 1) × Fin 30) : aaazFineGrid θ (Sum.inr ik) = circleSampleGrid θ 30 ik := by rfl
/-- A-posteriori `∞`-norm error over `aaazFineGrid θ` via `barycentricReval`. -/
noncomputable def aaazFinalError {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℂ) :
    ℝ := circleGridMaxError f
  (barycentricReval (activeSupport w) (circleNode θ) w (f ∘ circleNode θ)) (aaazFineGrid θ)
theorem aaazFinalError_def {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℂ) :
    aaazFinalError f θ w = circleGridMaxError f
      (barycentricReval (activeSupport w) (circleNode θ) w (f ∘ circleNode θ))
      (aaazFineGrid θ) := by rfl
theorem norm_sub_le_aaazFinalError {n : ℕ} (f : ℂ → ℂ) (θ : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℂ)
    (ik : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 30)) :
    ‖f (aaazFineGrid θ ik) - barycentricReval (activeSupport w) (circleNode θ) w
        (f ∘ circleNode θ) (aaazFineGrid θ ik)‖ ≤ aaazFinalError f θ w :=
  norm_sub_le_circleGridMaxError _ _ _ ik

/-- **A-posteriori fine-grid invariant** for `AaazReachable`. -/
theorem AaazReachable.finalGrid_invariant {f : ℂ → ℂ} {mero : Bool} {deg : ℕ} {tol : ℝ} {n : ℕ}
    {θ : Fin (n + 1) → ℝ} {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ} {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
    (h : AaazReachable f mero deg tol n θ n0 θ0 w0 err0) :
    let r := barycentricReval (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0)
    w0 ≠ 0 ∧ (∀ ik : Fin (n0 + 1) × Fin 30,
        (barycentricDenPoly (activeSupport w0) (circleNode θ0) w0).eval
            (aaazFineGrid θ0 (Sum.inr ik)) ≠ 0 ∧
          barycentricDen Finset.univ (circleNode θ0) w0 (aaazFineGrid θ0 (Sum.inr ik)) ≠ 0) ∧
      (∀ ik : Fin (n0 + 1) ⊕ (Fin (n0 + 1) × Fin 30),
        ‖f (aaazFineGrid θ0 ik) - r (aaazFineGrid θ0 ik)‖ ≤ aaazFinalError f θ0 w0) ∧
      (∀ j : Fin (n0 + 1), w0 j ≠ 0 → ‖f (circleNode θ0 j) - r (circleNode θ0 j)‖ = 0) := by
  rcases h.invariant with ⟨_, _, _, _, _, _, _, _, _, _, hgood0, hw0, _, heval, hden, _, _⟩
  refine ⟨hw0, fun ik ↦ ?_, fun ik ↦ norm_sub_le_aaazFinalError f θ0 w0 ik,
    fun j hwj ↦ by rw [heval j hwj, sub_self, norm_zero]⟩
  rw [aaazFineGrid_inr]
  exact ⟨fun h0 ↦ not_hasBadPoleOnCircle_of_not_hasBadPole mero hgood0
    ⟨_, circleSampleGrid_mem_sphere θ0 30 ik, h0⟩, hden 30 ik⟩

end AaazLoop

/-! ### 4. Complex Circle AAA-Lawson Minimax IRLS and Trefethen Winding Bridge -/

section CircleLawsonAndWinding

section CircleLawsonMatrices
variable {κ ι : Type*} [DecidableEq ι]

/-- Stacked complex numerator-basis matrix `[C; I]` of size `(κ ⊕ ι) × ι`. -/
noncomputable def circleLawsonBasisMatrix (x : κ → ℂ) (s : ι → ℂ) : Matrix (κ ⊕ ι) ι ℂ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl i => Matrix.cauchy x (-s) i j | Sum.inr k => if k = j then 1 else 0
theorem circleLawsonBasisMatrix_def (x : κ → ℂ) (s : ι → ℂ) : circleLawsonBasisMatrix x s =
    Matrix.of fun r j ↦ match r with
      | Sum.inl i => Matrix.cauchy x (-s) i j | Sum.inr k => if k = j then 1 else 0 := by rfl
@[simp, grind =] theorem circleLawsonBasisMatrix_inl (x : κ → ℂ) (s : ι → ℂ) (i : κ) (j : ι) :
    circleLawsonBasisMatrix x s (Sum.inl i) j = (x i - s j)⁻¹ := by
  simp only [circleLawsonBasisMatrix_def, Matrix.of_apply, Matrix.cauchy_apply, Pi.neg_apply,
    ← sub_eq_add_neg]
@[simp, grind =] theorem circleLawsonBasisMatrix_inr (x : κ → ℂ) (s : ι → ℂ) (k j : ι) :
    circleLawsonBasisMatrix x s (Sum.inr k) j = if k = j then 1 else 0 := by rfl

/-- Stacked complex function-weighted matrix `[diag(F) * C; diag(fS)]`. -/
noncomputable def circleLawsonWeightedMatrix (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ) :
    Matrix (κ ⊕ ι) ι ℂ := Matrix.of fun r j ↦ match r with
  | Sum.inl i => F i * Matrix.cauchy x (-s) i j | Sum.inr k => if k = j then fS k else 0
theorem circleLawsonWeightedMatrix_def (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ) :
    circleLawsonWeightedMatrix x s F fS = Matrix.of fun r j ↦ match r with
      | Sum.inl i => F i * Matrix.cauchy x (-s) i j | Sum.inr k => if k = j then fS k else 0 :=
  by rfl
@[simp, grind =] theorem circleLawsonWeightedMatrix_inl (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ)
    (fS : ι → ℂ) (i : κ) (j : ι) :
    circleLawsonWeightedMatrix x s F fS (Sum.inl i) j = F i * (x i - s j)⁻¹ := by
  simp only [circleLawsonWeightedMatrix_def, Matrix.of_apply, Matrix.cauchy_apply, Pi.neg_apply,
    ← sub_eq_add_neg]
@[simp, grind =] theorem circleLawsonWeightedMatrix_inr (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ)
    (fS : ι → ℂ) (k j : ι) :
    circleLawsonWeightedMatrix x s F fS (Sum.inr k) j = if k = j then fS k else 0 := by rfl

/-- Complex weighted `(κ ⊕ ι) × (ι ⊕ ι)` AAA-Lawson matrix `sqrt(wt) .* [A, B / fmax]`. -/
noncomputable def circleLawsonMatrix (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) : Matrix (κ ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.of fun r c ↦ (Real.sqrt (wt r) : ℂ) * match c with
    | Sum.inl j => circleLawsonBasisMatrix x s r j
    | Sum.inr j => circleLawsonWeightedMatrix x s F fS r j / (fmax : ℂ)
theorem circleLawsonMatrix_def (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    circleLawsonMatrix x s F fS wt fmax = Matrix.of fun r c ↦ (Real.sqrt (wt r) : ℂ) * match c with
      | Sum.inl j => circleLawsonBasisMatrix x s r j
      | Sum.inr j => circleLawsonWeightedMatrix x s F fS r j / (fmax : ℂ) := by rfl

theorem circleLawsonMatrix_mulVec_inl [Fintype ι] (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (wt : κ ⊕ ι → ℝ) {fmax : ℝ} (hfmax : fmax ≠ 0) (a w : ι → ℂ) (i : κ) :
    (circleLawsonMatrix x s F fS wt fmax *ᵥ Sum.elim a (fun j ↦ -(fmax : ℂ) * w j)) (Sum.inl i) =
      (Real.sqrt (wt (Sum.inl i)) : ℂ) *
        (barycentricDen Finset.univ s a (x i) - F i * barycentricDen Finset.univ s w (x i)) := by
  have hfc : (fmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfmax
  rw [mulVec, dotProduct, Fintype.sum_sum_type, barycentricDen_def, barycentricDen_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [circleLawsonMatrix_def, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    circleLawsonBasisMatrix_inl, circleLawsonWeightedMatrix_inl]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hfc]; ring

theorem circleLawsonMatrix_mulVec_inr [Fintype ι] (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (wt : κ ⊕ ι → ℝ) {fmax : ℝ} (hfmax : fmax ≠ 0) (a w : ι → ℂ) (k : ι) :
    (circleLawsonMatrix x s F fS wt fmax *ᵥ Sum.elim a (fun j ↦ -(fmax : ℂ) * w j)) (Sum.inr k) =
      (Real.sqrt (wt (Sum.inr k)) : ℂ) * (a k - fS k * w k) := by
  have hfc : (fmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfmax
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [circleLawsonMatrix_def, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    circleLawsonBasisMatrix_inr, circleLawsonWeightedMatrix_inr, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, ite_div, zero_div, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp [hfc]; ring

/-- **Exact squared weighted residual norm identity for complex circle AAA-Lawson (cleared)**. -/
theorem norm_toLp_circleLawsonMatrix_mulVec_sq [Fintype κ] [Fintype ι] (x : κ → ℂ) (s : ι → ℂ)
    (F : κ → ℂ) (fS : ι → ℂ) {wt : κ ⊕ ι → ℝ} (hwt : ∀ r, 0 ≤ wt r) {fmax : ℝ}
    (hfmax : fmax ≠ 0) (a w : ι → ℂ) :
    ‖WithLp.toLp 2 (circleLawsonMatrix x s F fS wt fmax *ᵥ
        Sum.elim a (fun j ↦ -(fmax : ℂ) * w j))‖ ^ 2 =
      (∑ i : κ, wt (Sum.inl i) *
          ‖barycentricDen Finset.univ s a (x i) - F i * barycentricDen Finset.univ s w (x i)‖ ^ 2) +
        ∑ k : ι, wt (Sum.inr k) * ‖a k - fS k * w k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; congr 1 <;>
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · rw [WithLp.ofLp_toLp, circleLawsonMatrix_mulVec_inl _ _ _ _ _ hfmax, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hwt _)]
  · rw [WithLp.ofLp_toLp, circleLawsonMatrix_mulVec_inr _ _ _ _ _ hfmax, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hwt _)]

/-- Minimum weighted complex linearized residual on the unit sphere of `EuclideanSpace ℂ (ι ⊕ ι)`.
-/
noncomputable def circleMinLawsonResidual [Fintype κ] [Fintype ι] (x : κ → ℂ) (s : ι → ℂ)
    (F : κ → ℂ) (fS : ι → ℂ) (wt : κ ⊕ ι → ℝ) (fmax : ℝ) : ℝ :=
  sInf ((fun u : EuclideanSpace ℂ (ι ⊕ ι) ↦
    ‖WithLp.toLp 2 (circleLawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖) ''
    Metric.sphere (0 : EuclideanSpace ℂ (ι ⊕ ι)) 1)
theorem circleMinLawsonResidual_def [Fintype κ] [Fintype ι] (x : κ → ℂ) (s : ι → ℂ)
    (F : κ → ℂ) (fS : ι → ℂ) (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    circleMinLawsonResidual x s F fS wt fmax = sInf ((fun u : EuclideanSpace ℂ (ι ⊕ ι) ↦
      ‖WithLp.toLp 2 (circleLawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖) ''
      Metric.sphere (0 : EuclideanSpace ℂ (ι ⊕ ι)) 1) := by rfl

end CircleLawsonMatrices

private lemma circle_sphere_sum_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] :
    (Metric.sphere (0 : EuclideanSpace ℂ (ι ⊕ ι)) 1).Nonempty := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℂ (ι ⊕ ι) :=
    WithLp.toLp 2 (fun c : ι ⊕ ι ↦ if c = Sum.inl j₀ then (1 : ℂ) else 0)
  refine ⟨u, ?_⟩; rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  have hs : (∑ c : ι ⊕ ι, ‖u.ofLp c‖ ^ 2) = 1 := by
    have ht : ∀ c : ι ⊕ ι, ‖u.ofLp c‖ ^ 2 = if c = Sum.inl j₀ then (1 : ℝ) else 0 :=
      fun c ↦ by dsimp only [u]; split_ifs <;> simp
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hs, Real.sqrt_one]

/-- Numerator-side weights `a j = u (Sum.inl j)` extracted from a complex Lawson vector `u`. -/
def circleLawsonNumWeights {ι : Type*} (u : EuclideanSpace ℂ (ι ⊕ ι)) (j : ι) : ℂ :=
  u.ofLp (Sum.inl j)
/-- Denominator-side weights `w j = -u (Sum.inr j) / fmax` extracted from a Lawson vector `u`. -/
noncomputable def circleLawsonDenomWeights {ι : Type*} (fmax : ℝ)
    (u : EuclideanSpace ℂ (ι ⊕ ι)) (j : ι) : ℂ := -(u.ofLp (Sum.inr j)) / (fmax : ℂ)
theorem sum_elim_circleLawsonWeights_eq {ι : Type*} {fmax : ℝ} (hfmax : fmax ≠ 0)
    (u : EuclideanSpace ℂ (ι ⊕ ι)) : Sum.elim (circleLawsonNumWeights u)
      (fun j ↦ -(fmax : ℂ) * circleLawsonDenomWeights fmax u j) = u.ofLp := by
  have hfc : (fmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfmax
  ext c; cases c with
  | inl j => rfl
  | inr j => simp only [Sum.elim_inr, circleLawsonDenomWeights]; field_simp [hfc]

section CircleLawsonIter
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Compact unit-sphere attainment for the complex circle AAA-Lawson weighted least-squares step. -/
theorem exists_unit_circleLawsonStepMinimizer (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    ∃ uStar : EuclideanSpace ℂ (ι ⊕ ι), ‖uStar‖ = 1 ∧
      ‖WithLp.toLp 2 (circleLawsonMatrix x s F fS wt fmax *ᵥ uStar.ofLp)‖ =
        circleMinLawsonResidual x s F fS wt fmax ∧
      ∀ u : EuclideanSpace ℂ (ι ⊕ ι), ‖u‖ = 1 →
        ‖WithLp.toLp 2 (circleLawsonMatrix x s F fS wt fmax *ᵥ uStar.ofLp)‖ ≤
          ‖WithLp.toLp 2 (circleLawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖ := by
  let φ : EuclideanSpace ℂ (ι ⊕ ι) → ℝ := fun u ↦
    ‖WithLp.toLp 2 (circleLawsonMatrix x s F fS wt fmax *ᵥ u.ofLp)‖
  have hc : Continuous φ := continuous_norm.comp
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanLin (circleLawsonMatrix x s F fS wt fmax)))
  obtain ⟨uStar, hmem, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (ι ⊕ ι)) 1).exists_isMinOn
    circle_sphere_sum_nonempty hc.continuousOn
  have hle : ∀ u : EuclideanSpace ℂ (ι ⊕ ι), ‖u‖ = 1 → φ uStar ≤ φ u :=
    fun u hu ↦ hmin (by simpa [Metric.mem_sphere, dist_zero_right] using hu)
  refine ⟨uStar, by simpa [Metric.mem_sphere, dist_zero_right] using hmem, ?_, hle⟩
  rw [circleMinLawsonResidual_def]
  exact le_antisymm (le_csInf (circle_sphere_sum_nonempty.image φ) fun _ ⟨u, hu, h⟩ ↦
      h ▸ hle u (by simpa [Metric.mem_sphere, dist_zero_right] using hu))
    (csInf_le ⟨0, by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _⟩ ⟨uStar, hmem, rfl⟩)

/-- Canonical unit-sphere minimizer and extracted weights `(a, w)` for complex circle AAA-Lawson. -/
noncomputable def circleLawsonStepMinimizer (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) : EuclideanSpace ℂ (ι ⊕ ι) :=
  (exists_unit_circleLawsonStepMinimizer x s F fS wt fmax).choose
@[simp, grind =] theorem norm_circleLawsonStepMinimizer (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ)
    (fS : ι → ℂ) (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    ‖circleLawsonStepMinimizer x s F fS wt fmax‖ = 1 :=
  (exists_unit_circleLawsonStepMinimizer x s F fS wt fmax).choose_spec.1
@[simp, grind =] theorem norm_circleLawsonMatrix_mulVec_minimizer (x : κ → ℂ) (s : ι → ℂ)
    (F : κ → ℂ) (fS : ι → ℂ) (wt : κ ⊕ ι → ℝ) (fmax : ℝ) :
    ‖WithLp.toLp 2 (circleLawsonMatrix x s F fS wt fmax *ᵥ
        (circleLawsonStepMinimizer x s F fS wt fmax).ofLp)‖ =
      circleMinLawsonResidual x s F fS wt fmax :=
  (exists_unit_circleLawsonStepMinimizer x s F fS wt fmax).choose_spec.2.1

/-- Cleared barycentric rational approximant produced by one complex circle AAA-Lawson step. -/
noncomputable def circleLawsonStepEval (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) (z : ℂ) : ℂ :=
  let u := circleLawsonStepMinimizer x s F fS wt fmax
  (barycentricDenPoly Finset.univ s (circleLawsonNumWeights u)).eval z /
    (barycentricDenPoly Finset.univ s (circleLawsonDenomWeights fmax u)).eval z
theorem circleLawsonStepEval_def (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (wt : κ ⊕ ι → ℝ) (fmax : ℝ) (z : ℂ) :
    circleLawsonStepEval x s F fS wt fmax z =
      let u := circleLawsonStepMinimizer x s F fS wt fmax
      (barycentricDenPoly Finset.univ s (circleLawsonNumWeights u)).eval z /
        (barycentricDenPoly Finset.univ s (circleLawsonDenomWeights fmax u)).eval z := by rfl

theorem circleMinLawsonResidual_sq_eq (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    {wt : κ ⊕ ι → ℝ} (hwt : ∀ r, 0 ≤ wt r) {fmax : ℝ} (hfmax : fmax ≠ 0) :
    let u := circleLawsonStepMinimizer x s F fS wt fmax
    circleMinLawsonResidual x s F fS wt fmax ^ 2 =
      (∑ i : κ, wt (Sum.inl i) * ‖barycentricDen Finset.univ s (circleLawsonNumWeights u) (x i) -
          F i * barycentricDen Finset.univ s (circleLawsonDenomWeights fmax u) (x i)‖ ^ 2) +
        ∑ k : ι, wt (Sum.inr k) *
          ‖circleLawsonNumWeights u k - fS k * circleLawsonDenomWeights fmax u k‖ ^ 2 := by
  dsimp only; let u := circleLawsonStepMinimizer x s F fS wt fmax
  rw [← norm_circleLawsonMatrix_mulVec_minimizer x s F fS wt fmax,
    ← sum_elim_circleLawsonWeights_eq hfmax u]
  exact norm_toLp_circleLawsonMatrix_mulVec_sq x s F fS hwt hfmax _ _

/-- Complex circle AAA-Lawson IRLS weight iteration reusing `lawsonNextWeights`. -/
noncomputable def circleLawsonIterWeights (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (fmax : ℝ) : ℕ → (κ ⊕ ι → ℝ)
  | 0 => fun _ ↦ 1
  | n + 1 =>
    let wt := circleLawsonIterWeights x s F fS fmax n
    lawsonNextWeights wt
      (fun r ↦ ‖Sum.elim F fS r - circleLawsonStepEval x s F fS wt fmax (Sum.elim x s r)‖) 0

theorem circleLawsonIterWeights_mem_Icc (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ)
    (fmax : ℝ) (n : ℕ) (r : κ ⊕ ι) :
    circleLawsonIterWeights x s F fS fmax n r ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing r with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ k ih => exact lawsonNextWeights_mem_Icc ih _ _ r

/-- End-to-end unconditional complex circle AAA-Lawson step theorem reusing `lawsonWeightUpdate`. -/
theorem circleLawsonIter_step_spec (x : κ → ℂ) (s : ι → ℂ) (F : κ → ℂ) (fS : ι → ℂ) {fmax : ℝ}
    (hfmax : fmax ≠ 0) (n : ℕ) :
    let wt := circleLawsonIterWeights x s F fS fmax n
    let u := circleLawsonStepMinimizer x s F fS wt fmax
    let a := circleLawsonNumWeights u; let w := circleLawsonDenomWeights fmax u
    let r := circleLawsonStepEval x s F fS wt fmax
    circleMinLawsonResidual x s F fS wt fmax ^ 2 =
      (∑ i : κ, wt (Sum.inl i) *
          ‖barycentricDen Finset.univ s a (x i) - F i * barycentricDen Finset.univ s w (x i)‖ ^ 2) +
        ∑ k : ι, wt (Sum.inr k) * ‖a k - fS k * w k‖ ^ 2 ∧
      (∀ idx : κ ⊕ ι, 0 < wt idx → Sum.elim F fS idx ≠ r (Sum.elim x s idx) →
        circleLawsonIterWeights x s F fS fmax (n + 1) =
          lawsonWeightUpdate wt (fun z ↦ ‖Sum.elim F fS z - r (Sum.elim x s z)‖) 0) := by
  intro wt u a w r
  refine ⟨circleMinLawsonResidual_sq_eq x s F fS
      (fun idx ↦ (circleLawsonIterWeights_mem_Icc x s F fS fmax n idx).1) hfmax,
    fun idx hpos hne ↦ lawsonNextWeights_eq_lawsonWeightUpdate
      (lawsonInfNorm_rawUpdate_pos idx hpos (by simpa [sub_eq_zero] using hne))⟩

end CircleLawsonIter

/-- **Trefethen winding near-optimality bridge** for `mero = false` `AaazReachable` states. -/
theorem aaazReachable_near_optimal_of_winding_ge {f : ℂ → ℂ} {deg : ℕ} {tol : ℝ} {n : ℕ}
    {θ : Fin (n + 1) → ℝ} {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ} {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
    (h : AaazReachable f false deg tol n θ n0 θ0 w0 err0) {f_c : C(UnitAddCircle, ℂ)}
    (hw : 2 * (n0 + 1 : ℤ) - 1 ≤ TauCeti.circleWindingNumber (f_c - Complex.diskBoundary
      (barycentricDiskAlgebra (circleNode θ0) w0 (f ∘ circleNode θ0)
        h.not_hasBadPoleInClosedDisk))) :
    let r := barycentricDiskAlgebra (circleNode θ0) w0 (f ∘ circleNode θ0)
      h.not_hasBadPoleInClosedDisk
    0 < sInf (Set.range fun t : UnitAddCircle ↦
          ‖f_c t - barycentricReval (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0)
            (fourier (T := 1) 1 t)‖) ∧
      sInf (Set.range fun t : UnitAddCircle ↦
          ‖f_c t - barycentricReval (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0)
            (fourier (T := 1) 1 t)‖) ≤
        Complex.bestDiskRationalError n0 n0 f_c ∧
      Complex.bestDiskRationalError n0 n0 f_c ≤ ‖f_c - Complex.diskBoundary r‖ := by
  have hθ0 := h.invariant.2.2.2.2.2.2.2.1
  have hrev : ∀ t : UnitAddCircle,
      barycentricReval (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0)
          (fourier (T := 1) 1 t) =
        barycentricPolyQuot (activeSupport w0) (circleNode θ0) w0 (f ∘ circleNode θ0)
          (fourier (T := 1) 1 t) := fun t ↦
    barycentricReval_activeSupport_eq_barycentricPolyQuot hθ0.node_injective.injOn _ _
  have hw' : 2 * ((n0 + 1 : ℕ) : ℤ) - 1 ≤ TauCeti.circleWindingNumber (f_c - Complex.diskBoundary
      (barycentricDiskAlgebra (circleNode θ0) w0 (f ∘ circleNode θ0)
        h.not_hasBadPoleInClosedDisk)) := by push_cast; exact hw
  simpa only [Nat.succ_sub_one, hrev] using
    barycentric_sInf_norm_sub_le_bestDiskRationalError_diagonal (Nat.succ_pos n0)
      h.not_hasBadPoleInClosedDisk hw'

end CircleLawsonAndWinding

/-! ### 5. Non-Vacuity and `mero` Separation Witnesses -/

section CircleWitnesses

private lemma circleSampleGrid_congr_p {n p₁ p₂ : ℕ} (hp : p₁ = p₂) (θ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (k : Fin p₁) :
    circleSampleGrid θ p₁ (i, k) = circleSampleGrid θ p₂ (i, Fin.cast hp k) := by subst hp; rfl

private lemma circleSampleGrid_init_neg (p : ℕ) (k : Fin p) :
    circleSampleGrid circleInitAngles p (1, k) = -circleSampleGrid circleInitAngles p (0, k) := by
  rw [circleSampleGrid_def, circleSampleGrid_def, circleSampleAngle_def, circleSampleAngle_def,
    circleArcGap_def, circleArcGap_def,
    circleArcUpper_of_lt _ (by decide : (0 : Fin 2).1 + 1 < 2),
    show (1 : Fin 2) = Fin.last 1 from rfl, circleArcUpper_last]
  simp only [circleInitAngles_def, Matrix.cons_val_zero]
  have hx : ∀ α : ℝ, Complex.exp (((Real.pi + α : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((α : ℂ) * Complex.I) := fun α ↦ by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  simpa [show (2 * Real.pi - Real.pi : ℝ) = Real.pi by ring] using
    hx (((k.1 : ℝ) + 1) / ((p : ℝ) + 1) * Real.pi)

private lemma aaazInitMean_of_odd {f : ℂ → ℂ} (hodd : ∀ z, f (-z) = -f z) :
    aaazInitMean f = 0 := by
  rw [aaazInitMean_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp only [aaazInitGrid_def, Sum.elim_inl, Sum.elim_inr, circleNode_circleInitAngles_eq,
    circleInitNodes_def, Matrix.cons_val_zero, Matrix.cons_val_one, circleSampleGrid_init_neg 5,
    hodd, Finset.sum_neg_distrib, add_neg_cancel, zero_add, zero_div]

private lemma not_aaazEarlyExit_of_mean_zero {f : ℂ → ℂ} (deg : ℕ) (hdeg : 1 ≤ deg) (tol : ℝ)
    (hm : aaazInitMean f = 0) (hs : 0 < aaazInitStd f) : ¬ AaazEarlyExit deg tol f := by
  rw [aaazEarlyExit_iff, hm, norm_zero, mul_zero]; push Not; exact ⟨by omega, hs.ne', hs⟩

private lemma aaazWeights_init_symm {f : ℂ → ℂ} (p q : ℂ → ℂ)
    (hp : ∀ z, p (-z) = p z) (hq : ∀ z, q (-z) = -q z) (hf1 : f 1 = 1) (hfn1 : f (-1) = -1)
    (hcol : ∀ ik : Fin 2 × Fin 14, let z := circleSampleGrid circleInitAngles 14 ik
      (f z - 1) / (z - 1) = p z + q z ∧ (f z + 1) / (z + 1) = p z - q z) :
    let Sp := ∑ ik : Fin 2 × Fin 14, ‖p (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2
    let Sq := ∑ ik : Fin 2 × Fin 14, ‖q (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2
    (Sq < Sp → aaazWeights f circleInitAngles 1 = -aaazWeights f circleInitAngles 0) ∧
      (Sp < Sq → aaazWeights f circleInitAngles 1 = aaazWeights f circleInitAngles 0) := by
  intro Sp Sq
  let g := circleSampleGrid circleInitAngles 14; let x := aaazSampleFlat circleInitAngles
  let M := barycentricLoewnerMatrix x (f ∘ x) (circleNode circleInitAngles)
    (f ∘ circleNode circleInitAngles)
  let e : Fin (2 * aaaxSamplePerInterval 2) ≃ Fin 2 × Fin 14 :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (finCongr aaaxSamplePerInterval_two))
  have heq : ∀ r, x r = g (e r) := fun r ↦ circleSampleGrid_congr_p aaaxSamplePerInterval_two _ _ _
  have horth : ∑ ik : Fin 2 × Fin 14, p (g ik) * starRingEnd ℂ (q (g ik)) = 0 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [g, circleSampleGrid_init_neg 14, hp, hq, map_neg, mul_neg, Finset.sum_neg_distrib,
      add_neg_cancel]
  have hnorm : ∀ v : Fin 2 → ℂ,
      ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = ‖v 0 + v 1‖ ^ 2 * Sp + ‖v 0 - v 1‖ ^ 2 * Sq := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have hmul : ∀ r, (M *ᵥ v) r = (v 0 + v 1) * p (x r) + (v 0 - v 1) * q (x r) := fun r ↦ by
      obtain ⟨h0, h1⟩ := hcol (e r)
      dsimp only [M]; rw [mulVec, dotProduct, Fin.sum_univ_two, barycentricLoewnerMatrix_apply,
        barycentricLoewnerMatrix_apply, circleNode_circleInitAngles_eq, circleInitNodes_def]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf1, hfn1,
        sub_neg_eq_add]
      rw [heq r, h0, h1]; ring
    have hs : (∑ r, ‖(WithLp.toLp 2 (M *ᵥ v)).ofLp r‖ ^ 2) =
        ∑ ik : Fin 2 × Fin 14, ‖(v 0 + v 1) * p (g ik) + (v 0 - v 1) * q (g ik)‖ ^ 2 := by
      simp only [hmul]; exact Fintype.sum_equiv e _ _ fun r ↦ by rw [heq r]
    have ht : ∀ ik, ‖(v 0 + v 1) * p (g ik) + (v 0 - v 1) * q (g ik)‖ ^ 2 =
        ‖v 0 + v 1‖ ^ 2 * ‖p (g ik)‖ ^ 2 + ‖v 0 - v 1‖ ^ 2 * ‖q (g ik)‖ ^ 2 +
          2 * ((v 0 + v 1) * starRingEnd ℂ (v 0 - v 1) *
            (p (g ik) * starRingEnd ℂ (q (g ik)))).re := fun ik ↦ by
      have hre : ((v 0 + v 1) * p (g ik) * starRingEnd ℂ ((v 0 - v 1) * q (g ik))).re =
          ((v 0 + v 1) * starRingEnd ℂ (v 0 - v 1) *
            (p (g ik) * starRingEnd ℂ (q (g ik)))).re := by congr 1; rw [map_mul]; ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hre]
    rw [hs]; simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, horth,
      mul_zero, Complex.zero_re, add_zero]; rfl
  let w := aaazWeights f circleInitAngles
  have hw2 : ‖w 0 + w 1‖ ^ 2 + ‖w 0 - w 1‖ ^ 2 = 2 := by
    have h1 : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by simp [w]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_toLp] at h1
    have hp2 : ‖w 0 + w 1‖ ^ 2 + ‖w 0 - w 1‖ ^ 2 = 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
    rw [hp2, h1, mul_one]
  let c : ℝ := 1 / Real.sqrt 2
  have hv_cmp : ∀ s : ℝ, s = -1 ∨ s = 1 →
      ‖w 0 + w 1‖ ^ 2 * Sp + ‖w 0 - w 1‖ ^ 2 * Sq ≤
        ‖(c : ℂ) + ((s * c : ℝ) : ℂ)‖ ^ 2 * Sp + ‖(c : ℂ) - ((s * c : ℝ) : ℂ)‖ ^ 2 * Sq := by
    intro s hs
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hv : ‖WithLp.toLp 2 ![(c : ℂ), ((s * c : ℝ) : ℂ)]‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow, hs2, c]
      norm_num
    have hmin := pow_le_pow_left₀ (norm_nonneg _)
      (norm_barycentricLoewnerMinimizer_le_of_norm_eq_one x (f ∘ x) (circleNode circleInitAngles)
        (f ∘ circleNode circleInitAngles) hv) 2
    change ‖WithLp.toLp 2 (M *ᵥ w)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (M *ᵥ ![(c : ℂ), ((s * c : ℝ) : ℂ)])‖ ^ 2 at hmin
    rw [hnorm w, hnorm _] at hmin; simpa using hmin
  have hc2 : ‖(2 * c : ℝ)‖ ^ 2 = 2 := by
    rw [Real.norm_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hmin := hv_cmp (-1) (Or.inl rfl)
    rw [show (c : ℂ) + ((-1 * c : ℝ) : ℂ) = 0 by push_cast; ring, norm_zero, zero_pow two_ne_zero,
      zero_mul, zero_add, show (c : ℂ) - ((-1 * c : ℝ) : ℂ) = ((2 * c : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, hc2, ← hw2] at hmin
    exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_left (by linarith) (sub_pos.mpr hlt)) (sq_nonneg _))))
  · have hmin := hv_cmp 1 (Or.inr rfl)
    rw [show (c : ℂ) - ((1 * c : ℝ) : ℂ) = 0 by push_cast; ring, norm_zero, zero_pow two_ne_zero,
      zero_mul, add_zero, show (c : ℂ) + ((1 * c : ℝ) : ℂ) = ((2 * c : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, hc2, ← hw2] at hmin
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_left (by linarith) (sub_pos.mpr hlt))
        (sq_nonneg _))))).symm

private lemma circleSampleGrid_init_ne_one_neg_one (ik : Fin 2 × Fin 14) :
    circleSampleGrid circleInitAngles 14 ik - 1 ≠ 0 ∧
      circleSampleGrid circleInitAngles 14 ik + 1 ≠ 0 := by
  have h0 := circleSampleGrid_ne_circleNode isStrictCircleAngles_circleInitAngles.strictMono
    isStrictCircleAngles_circleInitAngles.zero_le isStrictCircleAngles_circleInitAngles.last_lt
    14 ik 0
  have h1 := circleSampleGrid_ne_circleNode isStrictCircleAngles_circleInitAngles.strictMono
    isStrictCircleAngles_circleInitAngles.zero_le isStrictCircleAngles_circleInitAngles.last_lt
    14 ik 1
  simp only [circleNode_circleInitAngles_eq, circleInitNodes_def, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  exact ⟨fun h ↦ h0 (sub_eq_zero.mp h), fun h ↦ h1 (eq_neg_of_add_eq_zero_left h)⟩

private lemma aaazInit_symm_setup {f : ℂ → ℂ} (hf1 : f 1 = 1) (hfn1 : f (-1) = -1)
    {c : ℂ} (hc : ‖c‖ = 1) {w : Fin (1 + 1) → ℂ} (hw : w 1 = c * w 0)
    (hnorm1 : ‖WithLp.toLp 2 w‖ ^ 2 = 1) :
    w 0 ≠ 0 ∧ 2 * w 0 ≠ 0 ∧ activeSupport w = Finset.univ ∧
      (∀ z : ℂ, (barycentricDenPoly (activeSupport w) (circleNode circleInitAngles) w).eval z =
        w 0 * (z + 1 + c * (z - 1))) ∧
      (∀ z : ℂ, barycentricReval (activeSupport w) (circleNode circleInitAngles) w
          (f ∘ circleNode circleInitAngles) z =
        (w 0 * (z + 1 - c * (z - 1))) / (w 0 * (z + 1 + c * (z - 1)))) := by
  have hc0 : c ≠ 0 := fun h ↦ by rw [h, norm_zero] at hc; norm_num at hc
  have hw0 : w 0 ≠ 0 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_toLp, hw, norm_mul, hc,
      one_mul] at hnorm1
    intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
  have hsupp : activeSupport w = Finset.univ := by ext j; fin_cases j <;> simp [hw, hw0, hc0]
  have he0 : (Finset.univ.erase (0 : Fin (1 + 1))) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin (1 + 1))) = {0} := by decide
  have hden : ∀ z : ℂ,
      (barycentricDenPoly (activeSupport w) (circleNode circleInitAngles) w).eval z =
        w 0 * (z + 1 + c * (z - 1)) := fun z ↦ by
    rw [hsupp, circleNode_circleInitAngles_eq, circleInitNodes_def, barycentricDenPoly_def,
      Polynomial.eval_finsetSum, Fin.sum_univ_two, he0, he1, hw]; simp; ring
  have hnum : (f ∘ circleNode circleInitAngles) = ![1, (-1 : ℂ)] := by
    ext j; fin_cases j <;> simp [circleNode_circleInitAngles_eq, circleInitNodes_def, hf1, hfn1]
  refine ⟨hw0, mul_ne_zero (by norm_num) hw0, hsupp, hden, fun z ↦ ?_⟩
  rw [barycentricReval_activeSupport_eq_barycentricPolyQuot
      isStrictCircleAngles_circleInitAngles.node_injective.injOn, barycentricPolyQuot_def,
    hden, hnum, hsupp, circleNode_circleInitAngles_eq, circleInitNodes_def,
    barycentricNumPoly_def, Polynomial.eval_finsetSum, Fin.sum_univ_two, he0, he1, hw]
  simp; ring

private lemma aaazInit_pi_div_three_aux :
    let z₀ := circleSampleGrid circleInitAngles 14 (0, 4)
    z₀ ≠ 0 ∧ 1 / z₀ = starRingEnd ℂ z₀ ∧ ‖z₀ - starRingEnd ℂ z₀‖ = Real.sqrt 3 := by
  have ha : circleSampleAngle circleInitAngles 14 (0, 4) = Real.pi / 3 := by
    rw [circleSampleAngle_def, circleArcGap_def,
      circleArcUpper_of_lt _ (by decide : (0 : Fin 2).1 + 1 < 2), circleInitAngles_def]
    norm_num; ring
  have hz : circleSampleGrid circleInitAngles 14 (0, 4) =
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by rw [circleSampleGrid_def, ha]
  have h1 : ‖circleSampleGrid circleInitAngles 14 (0, 4)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere circleInitAngles 14 (0, 4))
  have hz0 : circleSampleGrid circleInitAngles 14 (0, 4) ≠ 0 :=
    fun h0 ↦ by rw [h0, norm_zero] at h1; norm_num at h1
  have hinv : 1 / circleSampleGrid circleInitAngles 14 (0, 4) =
      starRingEnd ℂ (circleSampleGrid circleInitAngles 14 (0, 4)) := by
    rw [one_div, inv_eq_of_mul_eq_one_right
      (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, one_pow]; rfl)]
  have hsub : circleSampleGrid circleInitAngles 14 (0, 4) -
      starRingEnd ℂ (circleSampleGrid circleInitAngles 14 (0, 4)) =
        ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    have him : (circleSampleGrid circleInitAngles 14 (0, 4)).im = Real.sqrt 3 / 2 := by
      rw [hz, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, him] <;> ring
  refine ⟨hz0, hinv, ?_⟩
  rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma aaazFmax_init_le {f : ℂ → ℂ} {B : ℝ}
    (hB : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ B) : aaazFmax f circleInitAngles ≤ B := by
  rw [aaazFmax_def]; refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨r, -, rfl⟩
  cases r with
  | inl j => exact hB _ (circleNode_mem_sphere circleInitAngles j)
  | inr ik => exact hB _ (circleSampleGrid_mem_sphere circleInitAngles _ ik)

private lemma not_aaazShouldStop_init {f : ℂ → ℂ} (tol B lb : ℝ) (htol0 : 0 ≤ tol)
    (hB : aaazFmax f circleInitAngles ≤ B) (hprod : tol * B < lb)
    (hlb : lb < aaazStepError f circleInitAngles) :
    ¬ AaazShouldStop 10 tol 2 2 False (aaazStepError f circleInitAngles)
      (aaazStepError f circleInitAngles) (aaazFmax f circleInitAngles) := by
  rw [aaazShouldStop_iff]; push Not
  exact ⟨fun _ _ ↦ ((mul_le_mul_of_nonneg_left hB htol0).trans_lt hprod).trans hlb, by decide,
    fun _ ↦ by omega⟩

private lemma le_aaazStepError_init_pi_div_three (f : ℂ → ℂ) :
    ‖f (circleSampleGrid circleInitAngles 14 (0, 4)) -
      barycentricReval (activeSupport (aaazWeights f circleInitAngles))
        (circleNode circleInitAngles) (aaazWeights f circleInitAngles)
        (f ∘ circleNode circleInitAngles) (circleSampleGrid circleInitAngles 14 (0, 4))‖ ≤
      aaazStepError f circleInitAngles := by
  let k₄ : Fin (aaaxSamplePerInterval 2) := ⟨4, by rw [aaaxSamplePerInterval_two]; decide⟩
  have hg := (circleSampleGrid_congr_p aaaxSamplePerInterval_two circleInitAngles 0 k₄).trans
    (by rw [show Fin.cast aaaxSamplePerInterval_two k₄ = (4 : Fin 14) from Fin.ext rfl])
  simpa only [hg] using le_aaazStepError f circleInitAngles (0, k₄)

private lemma aaazInitStd_gt_of_sum_ge {f : ℂ → ℂ} {B S : ℝ}
    (hB0 : 0 ≤ B) (hBS : B ^ 2 * 11 < S)
    (hsum : S ≤ ∑ r : Fin 2 ⊕ (Fin 2 × Fin 5), ‖f (aaazInitGrid r) - aaazInitMean f‖ ^ 2) :
    B < aaazInitStd f := by
  have hs : B < Real.sqrt (S / 11) := by
    rw [← Real.sqrt_sq hB0]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  exact lt_of_lt_of_le hs (Real.sqrt_le_sqrt (by linarith))

/-- Non-vacuity witness 1 (`f z = z`): `AaazReachable.init` with `aaazInitMean id = 0` and
`aaazInitStd id = √(12 / 11)`. -/
theorem aaazReachable_init_witness (mero : Bool) (deg : ℕ) (hdeg : 1 ≤ deg) (tol : ℝ) :
    aaazInitMean id = 0 ∧ aaazInitStd id = Real.sqrt (12 / 11) ∧ ¬ AaazEarlyExit deg tol id ∧
      AaazReachable id mero deg tol 1 circleInitAngles 1 circleInitAngles circleInitWeights
        (aaazInitStd id) := by
  have hm : aaazInitMean id = 0 := aaazInitMean_of_odd fun _ ↦ rfl
  have hs : aaazInitStd id = Real.sqrt (12 / 11) := by
    rw [aaazInitStd_def, hm]
    have h1 : ∀ r, ‖(id (aaazInitGrid r) : ℂ) - 0‖ ^ 2 = (1 : ℝ) := fun r ↦ by
      rw [id_eq, sub_zero, mem_sphere_zero_iff_norm.mp (aaazInitGrid_mem_sphere r), one_pow]
    rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_const, Finset.card_univ]; norm_num
  have hloop := not_aaazEarlyExit_of_mean_zero deg hdeg tol hm (by rw [hs]; positivity)
  exact ⟨hm, hs, hloop, AaazReachable.init hloop⟩

/-- Non-vacuity witness 2 (`f z = (4/5)*z + (1/5)*z^3`, `deg = 10`, `tol = 1e-13`): `w 1 = -w 0`,
`r₁(z) = z`, pole-free for both `mero`, hitting `step_save`. -/
theorem aaazReachable_step_save_witness (mero : Bool) :
    let f : ℂ → ℂ := fun z ↦ (4 / 5 : ℂ) * z + (1 / 5 : ℂ) * z ^ 3
    let tol : ℝ := (10 : ℝ) ^ (-13 : ℤ); let w := aaazWeights f circleInitAngles
    w 1 = -w 0 ∧ w 0 ≠ 0 ∧ ¬ HasBadPole mero (circleNode circleInitAngles) w ∧
      (∀ z : ℂ, barycentricReval (activeSupport w) (circleNode circleInitAngles) w
        (f ∘ circleNode circleInitAngles) z = z) ∧
      Real.sqrt 3 / 5 ≤ aaazStepError f circleInitAngles ∧
      aaazStepError f circleInitAngles ≤ 2 / 5 ∧ aaazStepError f circleInitAngles < aaazInitStd f ∧
      ∃ θ' : Fin 3 → ℝ, AaazReachable f mero 10 tol 2 θ' 1 circleInitAngles w
        (aaazStepError f circleInitAngles) := by
  intro f tol w
  have hf1 : f 1 = 1 := by dsimp only [f]; norm_num
  have hfn1 : f (-1) = -1 := by dsimp only [f]; norm_num
  let p : ℂ → ℂ := fun z ↦ (z ^ 2 + 5) / 5; let q : ℂ → ℂ := fun z ↦ z / 5
  have hsym := aaazWeights_init_symm p q (fun z ↦ by dsimp only [p]; ring)
    (fun z ↦ by dsimp only [q]; ring) hf1 hfn1 fun ik ↦ by
    obtain ⟨hm1, hp1⟩ := circleSampleGrid_init_ne_one_neg_one ik
    dsimp only [f, p, q]; constructor <;> [field_simp [hm1]; field_simp [hp1]] <;> ring
  have hSq : (∑ ik : Fin 2 × Fin 14, ‖q (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2) =
      28 / 25 := by
    have ht : ∀ ik, ‖q (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2 = (1 / 25 : ℝ) := fun ik ↦ by
      have hz := mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere circleInitAngles 14 ik)
      dsimp only [q]; rw [norm_div, hz]; norm_num
    rw [Finset.sum_congr rfl fun ik _ ↦ ht ik, Finset.sum_const, Finset.card_univ]; norm_num
  have hSp : 448 / 25 ≤
      ∑ ik : Fin 2 × Fin 14, ‖p (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2 := by
    have ht : ∀ ik, (16 / 25 : ℝ) ≤ ‖p (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2 := fun ik ↦ by
      have hz := mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere circleInitAngles 14 ik)
      have htri : (4 : ℝ) ≤ ‖circleSampleGrid circleInitAngles 14 ik ^ 2 + 5‖ := by
        have h := norm_sub_norm_le (5 : ℂ) (-(circleSampleGrid circleInitAngles 14 ik ^ 2))
        rw [sub_neg_eq_add, add_comm, norm_neg, norm_pow, hz, one_pow,
          show ‖(5 : ℂ)‖ = 5 by norm_num] at h; linarith
      have hn : (4 / 5 : ℝ) ≤ ‖p (circleSampleGrid circleInitAngles 14 ik)‖ := by
        dsimp only [p]; rw [norm_div, show ‖(5 : ℂ)‖ = 5 by norm_num]; linarith
      nlinarith
    have hs := Finset.sum_le_sum fun ik (_ : ik ∈ Finset.univ) ↦ ht ik
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at hs; linarith
  have hw_eq : w 1 = -w 0 := hsym.1 (by linarith)
  obtain ⟨hw0, h2w, hsupp, hden', hreval'⟩ := aaazInit_symm_setup hf1 hfn1
    (by norm_num : ‖(-1 : ℂ)‖ = 1) (by simpa [neg_one_mul] using hw_eq) (by simp [w])
  have hden : ∀ z : ℂ, (barycentricDenPoly (activeSupport w) (circleNode circleInitAngles) w).eval
      z = 2 * w 0 := fun z ↦ by rw [hden' z]; ring
  have hgood : ¬ HasBadPole mero (circleNode circleInitAngles) w := by
    cases mero <;> [rw [hasBadPole_false_iff]; rw [hasBadPole_true_iff]] <;>
      rintro ⟨z, -, hz⟩ <;> exact h2w (hden z ▸ hz)
  have hreval : ∀ z : ℂ, barycentricReval (activeSupport w) (circleNode circleInitAngles) w
      (f ∘ circleNode circleInitAngles) z = z := fun z ↦ by
    rw [hreval' z, show (w 0 * (z + 1 - -1 * (z - 1))) / (w 0 * (z + 1 + -1 * (z - 1))) =
      (2 * w 0) / (2 * w 0) * z by ring, div_self h2w, one_mul]
  have herr_le : aaazStepError f circleInitAngles ≤ 2 / 5 := aaazStepError_le fun ik ↦ by
    have hz := mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere circleInitAngles _ ik)
    rw [hreval, show f _ - _ = (1 / 5 : ℂ) * _ * (_ ^ 2 - 1) by dsimp only [f]; ring, norm_mul,
      norm_mul, hz, mul_one, show ‖(1 / 5 : ℂ)‖ = 1 / 5 by norm_num]
    have htri : ‖circleSampleGrid circleInitAngles _ ik ^ 2 - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow]; norm_num)
    linarith
  have herr_ge : Real.sqrt 3 / 5 ≤ aaazStepError f circleInitAngles := by
    have hn : ‖(circleSampleGrid circleInitAngles 14 (0, 4)) ^ 2 - 1‖ = Real.sqrt 3 := by
      have hz0 := aaazInit_pi_div_three_aux.1
      rw [show (circleSampleGrid circleInitAngles 14 (0, 4)) ^ 2 - 1 =
        circleSampleGrid circleInitAngles 14 (0, 4) *
          (circleSampleGrid circleInitAngles 14 (0, 4) -
            1 / circleSampleGrid circleInitAngles 14 (0, 4)) by field_simp [hz0],
        norm_mul, mem_sphere_zero_iff_norm.mp
          (circleSampleGrid_mem_sphere circleInitAngles 14 (0, 4)),
        one_mul, aaazInit_pi_div_three_aux.2.1, aaazInit_pi_div_three_aux.2.2]
    have hv : ‖f (circleSampleGrid circleInitAngles 14 (0, 4)) -
        circleSampleGrid circleInitAngles 14 (0, 4)‖ = Real.sqrt 3 / 5 := by
      rw [show f _ - _ = (1 / 5 : ℂ) * _ * (_ ^ 2 - 1) by dsimp only [f]; ring, norm_mul, norm_mul,
        mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere circleInitAngles 14 (0, 4)),
        mul_one, show ‖(1 / 5 : ℂ)‖ = 1 / 5 by norm_num, hn]; ring
    have hle := le_aaazStepError_init_pi_div_three f; rwa [hreval, hv] at hle
  have hm : aaazInitMean f = 0 := aaazInitMean_of_odd fun z ↦ by dsimp only [f]; ring
  have hstd_gt : 2 / 5 < aaazInitStd f := by
    refine aaazInitStd_gt_of_sum_ge (by norm_num) (by norm_num : (2 / 5 : ℝ) ^ 2 * 11 < 2) ?_
    have hl := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun r : Fin 2 ⊕ (Fin 2 × Fin 5) ↦ ‖f (aaazInitGrid r) - aaazInitMean f‖ ^ 2)
      (Finset.subset_univ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2 × Fin 5)))
      fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair (by decide)] at hl
    have hv0 : ‖f (aaazInitGrid (Sum.inl 0)) - aaazInitMean f‖ ^ 2 = 1 := by
      simp [hm, aaazInitGrid_def, circleNode_circleInitAngles_eq, circleInitNodes_def, hf1]
    have hv1 : ‖f (aaazInitGrid (Sum.inl 1)) - aaazInitMean f‖ ^ 2 = 1 := by
      simp [hm, aaazInitGrid_def, circleNode_circleInitAngles_eq, circleInitNodes_def, hfn1]
    linarith
  have herr_lt := lt_of_le_of_lt herr_le hstd_gt
  have hloop :=
    not_aaazEarlyExit_of_mean_zero 10 (by decide) tol hm (lt_trans (by norm_num) hstd_gt)
  have hfmax_le := aaazFmax_init_le (f := f) fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    calc ‖(4 / 5 : ℂ) * z + (1 / 5 : ℂ) * z ^ 3‖ ≤ ‖(4 / 5 : ℂ) * z‖ + ‖(1 / 5 : ℂ) * z ^ 3‖ :=
        norm_add_le _ _
      _ = 1 := by rw [norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, mul_one]; norm_num
  have hge5 : 1 / 5 < aaazStepError f circleInitAngles := lt_of_lt_of_le
    (by rw [← Real.sqrt_one]; linarith [Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 3)])
    herr_ge
  have hcont := not_aaazShouldStop_init tol 1 (1 / 5) (by norm_num [tol]) hfmax_le
    (by norm_num [tol]) hge5
  exact ⟨hw_eq, hw0, hgood, hreval, herr_ge, herr_le, herr_lt, _,
    AaazReachable.step_save (AaazReachable.init hloop) hgood herr_lt hcont⟩

/-- Non-vacuity & `mero` separation witness 3 (`f z = 2/z - z`, `deg = 10`, `tol = 1e-13`): pole
at `0 ∈ closedBall 0 1` triggers `step_keep` (`mero = false`) vs `step_save` (`mero = true`). -/
theorem aaazReachable_mero_separation_witness :
    let f : ℂ → ℂ := fun z ↦ (2 : ℂ) / z - z; let tol : ℝ := (10 : ℝ) ^ (-13 : ℤ)
    let w := aaazWeights f circleInitAngles
    w 1 = w 0 ∧ w 0 ≠ 0 ∧
      (barycentricDenPoly (activeSupport w) (circleNode circleInitAngles) w).eval 0 = 0 ∧
      HasBadPole false (circleNode circleInitAngles) w ∧
      ¬ HasBadPole true (circleNode circleInitAngles) w ∧
      aaazStepError f circleInitAngles ≤ 2 ∧ 2 < aaazInitStd f ∧
      (∃ θ' : Fin 3 → ℝ, AaazReachable f false 10 tol 2 θ' 1 circleInitAngles circleInitWeights
        (aaazInitStd f)) ∧
      (∃ θ' : Fin 3 → ℝ, AaazReachable f true 10 tol 2 θ' 1 circleInitAngles w
        (aaazStepError f circleInitAngles)) := by
  intro f tol w
  have hodd : ∀ z, f (-z) = -f z := fun z ↦ by dsimp only [f]; ring
  have hf1 : f 1 = 1 := by dsimp only [f]; norm_num
  have hfn1 : f (-1) = -1 := by dsimp only [f]; norm_num
  let p : ℂ → ℂ := fun _ ↦ -1; let q : ℂ → ℂ := fun z ↦ -2 / z
  have hsym := aaazWeights_init_symm p q (fun _ ↦ rfl) (fun z ↦ by dsimp only [q]; ring) hf1 hfn1
    fun ik ↦ by
      have hz0 : circleSampleGrid circleInitAngles 14 ik ≠ 0 := fun h0 ↦ by
        have hn := mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere circleInitAngles 14 ik)
        rw [h0, norm_zero] at hn; norm_num at hn
      obtain ⟨hm1, hp1⟩ := circleSampleGrid_init_ne_one_neg_one ik
      dsimp only [f, p, q]; constructor <;> [field_simp [hz0, hm1]; field_simp [hz0, hp1]] <;> ring
  have hSp : (∑ ik : Fin 2 × Fin 14, ‖p (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2) = 28 := by
    simp [p]
  have hSq : (∑ ik : Fin 2 × Fin 14, ‖q (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2) = 112 := by
    have ht : ∀ ik, ‖q (circleSampleGrid circleInitAngles 14 ik)‖ ^ 2 = (4 : ℝ) := fun ik ↦ by
      have hz := mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere circleInitAngles 14 ik)
      dsimp only [q]; rw [norm_div, hz]; norm_num
    rw [Finset.sum_congr rfl fun ik _ ↦ ht ik, Finset.sum_const, Finset.card_univ]; norm_num
  have hw_eq : w 1 = w 0 := hsym.2 (by linarith)
  obtain ⟨hw0, h2w, hsupp, hden', hreval'⟩ := aaazInit_symm_setup hf1 hfn1 norm_one
    (by simpa [one_mul] using hw_eq) (by simp [w])
  have hden : ∀ z : ℂ, (barycentricDenPoly (activeSupport w) (circleNode circleInitAngles) w).eval
      z = 2 * w 0 * z := fun z ↦ by rw [hden' z]; ring
  have hden0 : (barycentricDenPoly (activeSupport w) (circleNode circleInitAngles) w).eval 0 = 0 :=
    by rw [hden, mul_zero]
  have hbad_false : HasBadPole false (circleNode circleInitAngles) w :=
    hasBadPole_false_iff.mpr ⟨0, mem_closedBall_self zero_le_one, hden0⟩
  have hgood_true : ¬ HasBadPole true (circleNode circleInitAngles) w := by
    rw [hasBadPole_true_iff]; rintro ⟨z, hz, h0⟩; rw [hden] at h0
    rcases mul_eq_zero.mp h0 with h2w' | rfl
    · exact h2w h2w'
    · simp at hz
  have hreval : ∀ z : ℂ, z ≠ 0 → barycentricReval (activeSupport w) (circleNode circleInitAngles) w
      (f ∘ circleNode circleInitAngles) z = 1 / z := fun z _ ↦ by
    rw [hreval' z, show (w 0 * (z + 1 - 1 * (z - 1))) / (w 0 * (z + 1 + 1 * (z - 1))) =
      (2 * w 0) / (2 * w 0) / z by ring, div_self h2w]
  have herr_le : aaazStepError f circleInitAngles ≤ 2 := aaazStepError_le fun ik ↦ by
    have hn := mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere circleInitAngles _ ik)
    have hz0 : circleSampleGrid circleInitAngles _ ik ≠ 0 :=
      fun h0 ↦ by rw [h0, norm_zero] at hn; norm_num at hn
    rw [hreval _ hz0, show f _ - 1 / _ = 1 / _ - _ by dsimp only [f]; ring]
    exact (norm_sub_le _ _).trans (by rw [norm_div, norm_one, hn]; norm_num)
  have herr_ge : Real.sqrt 3 ≤ aaazStepError f circleInitAngles := by
    have hv : ‖f (circleSampleGrid circleInitAngles 14 (0, 4)) -
        1 / circleSampleGrid circleInitAngles 14 (0, 4)‖ = Real.sqrt 3 := by
      rw [show f (circleSampleGrid circleInitAngles 14 (0, 4)) -
          1 / circleSampleGrid circleInitAngles 14 (0, 4) =
        -(circleSampleGrid circleInitAngles 14 (0, 4) -
          1 / circleSampleGrid circleInitAngles 14 (0, 4)) by dsimp only [f]; ring,
        norm_neg, aaazInit_pi_div_three_aux.2.1, aaazInit_pi_div_three_aux.2.2]
    have hle := le_aaazStepError_init_pi_div_three f
    rwa [hreval _ aaazInit_pi_div_three_aux.1, hv] at hle
  have hm : aaazInitMean f = 0 := aaazInitMean_of_odd hodd
  have hstd_gt : 2 < aaazInitStd f := by
    refine aaazInitStd_gt_of_sum_ge (by norm_num) (by norm_num : (2 : ℝ) ^ 2 * 11 < 46) ?_
    have hnorm_exp : ∀ x : ℝ, ‖f (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 =
        1 + 8 * Real.sin x ^ 2 := fun x ↦ by
      let z := Complex.exp ((x : ℂ) * Complex.I)
      have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I x
      have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
        calc z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by rw [Complex.normSq_apply]; ring
          _ = 1 := by rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
      have hi : (2 : ℂ) / z - z = 2 * starRingEnd ℂ z - z := by
        rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right
          (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num)]
      dsimp only [f]; change ‖(2 : ℂ) / z - z‖ ^ 2 = _
      rw [hi, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
      rw [← Complex.exp_ofReal_mul_I_im x]; nlinarith [hns]
    have hpt : ∀ k : Fin 5, ‖f (aaazInitGrid (Sum.inr (0, k))) - aaazInitMean f‖ ^ 2 =
        1 + 8 * Real.sin (((k.1 : ℝ) + 1) / 6 * Real.pi) ^ 2 := fun k ↦ by
      have ha : circleSampleAngle circleInitAngles 5 (0, k) = ((k.1 : ℝ) + 1) / 6 * Real.pi := by
        rw [circleSampleAngle_def, circleArcGap_def,
          circleArcUpper_of_lt _ (by decide : (0 : Fin 2).1 + 1 < 2), circleInitAngles_def]
        norm_num
      simp only [hm, sub_zero, aaazInitGrid_def, Sum.elim_inr, circleSampleGrid_def, ha, hnorm_exp]
    have h02 : ‖f (aaazInitGrid (Sum.inr (0, 2))) - aaazInitMean f‖ ^ 2 = 9 := by
      rw [hpt, show (((2 : Fin 5).1 : ℝ) + 1) / 6 * Real.pi = Real.pi / 2 by norm_num; ring,
        Real.sin_pi_div_two]; norm_num
    have h01 : ‖f (aaazInitGrid (Sum.inr (0, 1))) - aaazInitMean f‖ ^ 2 = 7 := by
      rw [hpt, show (((1 : Fin 5).1 : ℝ) + 1) / 6 * Real.pi = Real.pi / 3 by norm_num; ring,
        Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h03 : ‖f (aaazInitGrid (Sum.inr (0, 3))) - aaazInitMean f‖ ^ 2 = 7 := by
      rw [hpt, (show (((3 : Fin 5).1 : ℝ) + 1) / 6 * Real.pi = Real.pi - Real.pi / 3 by
          norm_num; ring),
        Real.sin_pi_sub, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hneg : ∀ ik : Fin 5, ‖f (aaazInitGrid (Sum.inr (1, ik))) - aaazInitMean f‖ ^ 2 =
        ‖f (aaazInitGrid (Sum.inr (0, ik))) - aaazInitMean f‖ ^ 2 := fun ik ↦ by
      simp only [hm, sub_zero, aaazInitGrid_def, Sum.elim_inr, circleSampleGrid_init_neg 5, hodd,
        norm_neg]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_five, Fin.sum_univ_five, hneg 1, hneg 2, hneg 3, h01, h02, h03]
    nlinarith [sq_nonneg ‖f (aaazInitGrid (Sum.inl 0)) - aaazInitMean f‖,
      sq_nonneg ‖f (aaazInitGrid (Sum.inl 1)) - aaazInitMean f‖,
      sq_nonneg ‖f (aaazInitGrid (Sum.inr (0, 0))) - aaazInitMean f‖,
      sq_nonneg ‖f (aaazInitGrid (Sum.inr (0, 4))) - aaazInitMean f‖,
      sq_nonneg ‖f (aaazInitGrid (Sum.inr (1, 0))) - aaazInitMean f‖,
      sq_nonneg ‖f (aaazInitGrid (Sum.inr (1, 4))) - aaazInitMean f‖]
  have herr_lt := lt_of_le_of_lt herr_le hstd_gt
  have hloop :=
    not_aaazEarlyExit_of_mean_zero 10 (by decide) tol hm (lt_trans (by norm_num) hstd_gt)
  have hfmax_le := aaazFmax_init_le (f := f) fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    calc ‖(2 : ℂ) / z - z‖ ≤ ‖(2 : ℂ) / z‖ + ‖z‖ := norm_sub_le _ _
      _ = 3 := by rw [norm_div, hz]; norm_num
  have hcf : ¬ AaazShouldStop 10 tol 2 2 (HasBadPole false (circleNode circleInitAngles) w)
      (aaazStepError f circleInitAngles) (aaazInitStd f) (aaazFmax f circleInitAngles) := by
    rw [aaazShouldStop_iff]; push Not
    exact ⟨fun hn ↦ (hn hbad_false).elim, by decide, fun _ ↦ by omega⟩
  have hge1 : 1 < aaazStepError f circleInitAngles := lt_of_lt_of_le
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)) herr_ge
  have hct := not_aaazShouldStop_init tol 3 1 (by norm_num [tol]) hfmax_le (by norm_num [tol]) hge1
  exact ⟨hw_eq, hw0, hden0, hbad_false, hgood_true, herr_le, hstd_gt,
    ⟨_, AaazReachable.step_keep (AaazReachable.init hloop) (Or.inl hbad_false) hcf⟩,
    ⟨_, AaazReachable.step_save (AaazReachable.init hloop) hgood_true herr_lt hct⟩⟩

end CircleWitnesses

end Papers.arxiv_2305_03677
