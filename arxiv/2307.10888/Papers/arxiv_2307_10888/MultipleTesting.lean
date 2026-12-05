module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v1), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10888.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Papers.arxiv_2307_10888.OneDimCentered
import Papers.arxiv_2307_10888.OneDimUnknownDrift

/-!
# Multiple Testing Extension via Bonferroni Correction (`arXiv:2307.10888v1`, Section 4)

Formalization of the multiple-testing Bonferroni procedure for multi-dimensional
diagonal-diffusion stochastic differential equations under standard Lean axioms:
- General Bonferroni family-wise error control: if `d ≥ 1` coordinate events each have measure at
  most `α / d`, then their union has measure at most `α`.
- Multi-dimensional diagonal-diffusion SDE carrier `IsTimeDriftSDED` on `EuclideanSpace ℝ (Fin d)`
  with coordinate projections to `IsTimeDriftSDE1D` and equivalence with `IsTimeDriftSDE2D` when
  `d = 2`.
- Coordinate-wise exact per-coordinate Type I error `= α / d` and global Bonferroni Type I error
  `≤ α` for both known-drift 1D tests (`testCentered1DReject`) and unknown-linear-drift 1D tests
  (`testEst1DReject`, using `exists_orthonormal_factor_one_sub_estProjMatrix1D` from
  `OneDimUnknownDrift`) in arbitrary dimension `d ≥ 1`.

## Main declarations

* `Papers.«arxiv-2307.10888».measureReal_iUnion_le_of_le_div`: Bonferroni union bound at level
  `α / d`.
* `Papers.«arxiv-2307.10888».IsTimeDriftSDED`: `d`-dimensional diagonal-diffusion SDE model.
* `Papers.«arxiv-2307.10888».measureReal_coord_testCentered1DReject_eq_div`,
  `Papers.«arxiv-2307.10888».measureReal_iUnion_testCentered1DReject_le_alpha`,
  `Papers.«arxiv-2307.10888».measureReal_coord_testEst1DReject_eq_div`,
  `Papers.«arxiv-2307.10888».measureReal_iUnion_testEst1DReject_le_alpha`: coordinate-wise size
  `α / d` and global family-wise Type I error bounds `≤ α`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v1`): Section 4 (L829–858).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped NNReal ENNReal BigOperators

namespace Papers.arxiv_2307_10888

/-! ### General Bonferroni family-wise error control -/

section Bonferroni

/-- **Bonferroni inequality**: for any measure `P` and `d ≥ 1` events `R j` each with
`P.real (R j) ≤ α / d`, the union has `P.real (⋃ j, R j) ≤ α`. -/
theorem measureReal_iUnion_le_of_le_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {α : ℝ} (R : Fin d → Set Ω)
    (hR : ∀ j : Fin d, P.real (R j) ≤ α / (d : ℝ)) :
    P.real (⋃ j : Fin d, R j) ≤ α := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  calc P.real (⋃ j : Fin d, R j)
      ≤ ∑ j : Fin d, P.real (R j) := measureReal_iUnion_fintype_le R
    _ ≤ ∑ _j : Fin d, (α / (d : ℝ)) := Finset.sum_le_sum fun j _ ↦ hR j
    _ = (d : ℝ) * (α / (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = α := mul_div_cancel₀ α hd_pos.ne'

end Bonferroni

/-! ### Multi-dimensional diagonal-diffusion SDE carrier -/

section MultiDimSDE

variable {Ω : Type*}

/-- `d`-dimensional diagonal-diffusion SDE `dX_t = b_t dt + diag(σ) dW_t` on
`EuclideanSpace ℝ (Fin d)`. -/
def IsTimeDriftSDED {d : ℕ} (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : Ω → EuclideanSpace ℝ (Fin d)) (b : ℝ → EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ j : Fin d, ∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable (fun s ↦ b s j) volume a c) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω, ∀ j : Fin d,
      X t ω j = x₀ ω j + (∫ s in (0 : ℝ)..t, b s j) + σ j * W t ω j

theorem isTimeDriftSDED_def {d : ℕ} (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : Ω → EuclideanSpace ℝ (Fin d)) (b : ℝ → EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsTimeDriftSDED X x₀ b σ W =
      ((∀ j : Fin d, ∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable (fun s ↦ b s j) volume a c) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω, ∀ j : Fin d,
          X t ω j = x₀ ω j + (∫ s in (0 : ℝ)..t, b s j) + σ j * W t ω j) := by rfl

@[simp, grind =]
theorem isTimeDriftSDED_iff {d : ℕ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} {b : ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : Fin d → ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsTimeDriftSDED X x₀ b σ W ↔
      (∀ j : Fin d, ∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable (fun s ↦ b s j) volume a c) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω, ∀ j : Fin d,
          X t ω j = x₀ ω j + (∫ s in (0 : ℝ)..t, b s j) + σ j * W t ω j := by rfl

/-- Coordinate projection of `IsTimeDriftSDED` to the 1D carrier `IsTimeDriftSDE1D`. -/
theorem IsTimeDriftSDED.coord {d : ℕ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} {b : ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : Fin d → ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsTimeDriftSDED X x₀ b σ W) (j : Fin d) :
    IsTimeDriftSDE1D (fun t ω ↦ X t ω j) (fun ω ↦ x₀ ω j) (fun s ↦ b s j) (σ j)
      (fun (t : ℝ≥0) ω ↦ W t ω j) := by
  rw [isTimeDriftSDED_iff] at hX
  rw [isTimeDriftSDE1D_iff]
  exact ⟨hX.1 j, fun t ht ω ↦ by simpa [Real.coe_toNNReal t ht] using hX.2 t ht ω j⟩

/-- Equivalence between `IsTimeDriftSDE2D` and `IsTimeDriftSDED` for `d = 2`. -/
theorem isTimeDriftSDE2D_iff_isTimeDriftSDED {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin 2)} {b : ℝ → EuclideanSpace ℝ (Fin 2)}
    {σ₁ σ₂ : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} :
    IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W ↔ IsTimeDriftSDED X x₀ b ![σ₁, σ₂] W := by
  rw [isTimeDriftSDE2D_iff, isTimeDriftSDED_iff]
  constructor
  · rintro ⟨hint, hpath⟩
    refine ⟨hint, fun t ht ω j ↦ ?_⟩
    fin_cases j
    · exact (hpath t ht ω).1
    · exact (hpath t ht ω).2
  · rintro ⟨hint, hpath⟩
    exact ⟨hint, fun t ht ω ↦ ⟨hpath t ht ω 0, hpath t ht ω 1⟩⟩

end MultiDimSDE

/-! ### Section 4: `d`-dimensional coordinate-wise Bonferroni tests -/

section MultiDimTests

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Coordinate-wise exact Type I error for the known-drift test**: under `IsTimeDriftSDED` with
null coordinate variances `σ j ^ 2 = σ₀ j ^ 2`, testing coordinate `j` at Bonferroni level `α / d`
has exact rejection probability `α / d`. -/
theorem measureReal_coord_testCentered1DReject_eq_div {d : ℕ} (hd : 1 ≤ d)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : ℝ → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsTimeDriftSDED X x₀ b σ W) (hW : IsStandardBrownianVec W P)
    {n : ℕ} (hn : 1 ≤ n) {Δ : ℝ≥0} (hΔ : 0 < Δ) {σ₀ : Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo 0 1) (j : Fin d) (hσ₀ : σ₀ j ≠ 0) (hσ : σ j ^ 2 = σ₀ j ^ 2) :
    P.real {ω | testCentered1DReject (fun s ↦ b s j) n Δ (σ₀ j) (α / (d : ℝ))
      (fun t ω ↦ X t ω j) ω} = α / (d : ℝ) := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hαd : α / (d : ℝ) ∈ Ioo 0 1 :=
    ⟨div_pos hα.1 hd_pos, (div_lt_one hd_pos).mpr (hα.2.trans_le hd_ge)⟩
  have hσj_ne : σ j ≠ 0 := by
    intro h0
    have hsq0 : σ₀ j ^ 2 = 0 := by rw [← hσ, h0, sq_eq_zero_iff]
    exact hσ₀ (sq_eq_zero_iff.mp hsq0)
  have hset : {ω | testCentered1DReject (fun s ↦ b s j) n Δ (σ₀ j) (α / (d : ℝ))
        (fun t ω ↦ X t ω j) ω} =
      {ω | testCentered1DReject (fun s ↦ b s j) n Δ (σ j) (α / (d : ℝ))
        (fun t ω ↦ X t ω j) ω} := by
    ext ω
    simp [testCentered1DReject_iff, thresholdCentered1D_def, hσ]
  rw [hset]
  exact prop_centeredstat_driftknown_typeI (hX.coord j) (hW.coord_preBrownian j)
    (NNReal.coe_pos.mpr hΔ) hσj_ne hn hαd

/-- **Global Bonferroni Type I error control for `d`-dimensional known-drift testing**: rejecting
`H₀ : ∀ j, σ_j² = σ_{j,0}²` whenever at least one coordinate test `testCentered1DReject` at level
`α / d` rejects achieves global Type I error at most `α`. -/
theorem measureReal_iUnion_testCentered1DReject_le_alpha {d : ℕ} (hd : 1 ≤ d)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : ℝ → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsTimeDriftSDED X x₀ b σ W) (hW : IsStandardBrownianVec W P)
    {n : ℕ} (hn : 1 ≤ n) {Δ : ℝ≥0} (hΔ : 0 < Δ) {σ₀ : Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo 0 1) (hσ₀ : ∀ j : Fin d, σ₀ j ≠ 0) (hσ : ∀ j : Fin d, σ j ^ 2 = σ₀ j ^ 2) :
    P.real (⋃ j : Fin d, {ω | testCentered1DReject (fun s ↦ b s j) n Δ (σ₀ j) (α / (d : ℝ))
      (fun t ω ↦ X t ω j) ω}) ≤ α :=
  measureReal_iUnion_le_of_le_div hd _ fun j ↦
    (measureReal_coord_testCentered1DReject_eq_div hd hX hW hn hΔ hα j (hσ₀ j) (hσ j)).le

/-- **Coordinate-wise exact Type I error for the unknown-linear-drift test**: under
`IsTimeDriftSDED` with linear drift `b_s j = θ j * f_s j` and null coordinate variance
`σ j ^ 2 = σ₀ j ^ 2`, testing coordinate `j` via `testEst1DReject` at level `α / d` has exact
rejection probability `α / d`. -/
theorem measureReal_coord_testEst1DReject_eq_div {d : ℕ} (hd : 1 ≤ d)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {θ σ : Fin d → ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsTimeDriftSDED X x₀ (fun s ↦ WithLp.toLp 2 fun j ↦ θ j * f s j) σ W)
    (hW : IsStandardBrownianVec W P)
    {n : ℕ} (hn : 2 ≤ n) {Δ : ℝ≥0} (hΔ : 0 < Δ) {σ₀ : Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo 0 1) (j : Fin d) (hσ₀ : σ₀ j ≠ 0) (hσ : σ j ^ 2 = σ₀ j ^ 2)
    (hZ : driftBasisVec (fun s ↦ f s j) n Δ ≠ 0)
    (C : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (hCCt : C * Cᵀ = 1 - estProjMatrix1D (fun s ↦ f s j) n Δ) (hCtC : Cᵀ * C = 1) :
    P.real {ω | testEst1DReject C (fun s ↦ f s j) Δ (σ₀ j) (α / (d : ℝ))
      (fun t ω ↦ X t ω j) ω} = α / (d : ℝ) := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hαd : α / (d : ℝ) ∈ Ioo 0 1 :=
    ⟨div_pos hα.1 hd_pos, (div_lt_one hd_pos).mpr (hα.2.trans_le hd_ge)⟩
  have hσj_ne : σ j ≠ 0 := by
    intro h0
    have hsq0 : σ₀ j ^ 2 = 0 := by rw [← hσ, h0, sq_eq_zero_iff]
    exact hσ₀ (sq_eq_zero_iff.mp hsq0)
  have hset : {ω | testEst1DReject C (fun s ↦ f s j) Δ (σ₀ j) (α / (d : ℝ))
        (fun t ω ↦ X t ω j) ω} =
      {ω | testEst1DReject C (fun s ↦ f s j) Δ (σ j) (α / (d : ℝ))
        (fun t ω ↦ X t ω j) ω} := by
    ext ω
    simp [testEst1DReject_iff, thresholdEst1D_def, hσ]
  rw [hset]
  exact prop_centeredstat_driftunknown_typeI (hX.coord j) (hW.coord_preBrownian j)
    (NNReal.coe_pos.mpr hΔ) hσj_ne hn hZ hCtC hCCt hαd

/-- **Global Bonferroni Type I error control for `d`-dimensional unknown-linear-drift testing**:
rejecting `H₀ : ∀ j, σ_j² = σ_{j,0}²` whenever at least one coordinate test `testEst1DReject` at
level `α / d` rejects achieves global Type I error at most `α`. -/
theorem measureReal_iUnion_testEst1DReject_le_alpha {d : ℕ} (hd : 1 ≤ d)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {θ σ : Fin d → ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsTimeDriftSDED X x₀ (fun s ↦ WithLp.toLp 2 fun j ↦ θ j * f s j) σ W)
    (hW : IsStandardBrownianVec W P)
    {n : ℕ} (hn : 2 ≤ n) {Δ : ℝ≥0} (hΔ : 0 < Δ) {σ₀ : Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo 0 1) (hσ₀ : ∀ j : Fin d, σ₀ j ≠ 0) (hσ : ∀ j : Fin d, σ j ^ 2 = σ₀ j ^ 2)
    (hZ : ∀ j : Fin d, driftBasisVec (fun s ↦ f s j) n Δ ≠ 0)
    (C : Fin d → Matrix (Fin n) (Fin (n - 1)) ℝ)
    (hCCt : ∀ j : Fin d, C j * (C j)ᵀ = 1 - estProjMatrix1D (fun s ↦ f s j) n Δ)
    (hCtC : ∀ j : Fin d, (C j)ᵀ * C j = 1) :
    P.real (⋃ j : Fin d, {ω | testEst1DReject (C j) (fun s ↦ f s j) Δ (σ₀ j) (α / (d : ℝ))
      (fun t ω ↦ X t ω j) ω}) ≤ α :=
  measureReal_iUnion_le_of_le_div hd _ fun j ↦
    (measureReal_coord_testEst1DReject_eq_div hd hX hW hn hΔ hα j (hσ₀ j) (hσ j) (hZ j)
      (C j) (hCCt j) (hCtC j)).le

end MultiDimTests

end Papers.arxiv_2307_10888
