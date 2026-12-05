module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems",
   arXiv:2304.01540 (v1), https://arxiv.org/abs/2304.01540v1, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.09.021. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01540.EquilibriumStability

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Type-`(2, 2)` Recessive-Lethal (Hemophilia) Gonosomal Dynamics

Formalization of Section 5.3 (lines 1843–2052, equation `(5.2)` and Propositions 18–20) of
U. A. Rozikov, S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time
dynamical systems* (`arXiv:2304.01540v1`).

## Main declarations

- `hemophiliaFemaleConst`, `hemophiliaMaleConst`, `HemophiliaAlgebra`, `hemophiliaBasis`,
  `hemophiliaRateBasis`, `hemophiliaPt`, `isStochastic_hemophiliaRateBasis`,
  `gonosomalOp_hemophilia_eq`: type-`(2, 2)` model, basis, stochasticity, and system `(5.2)`.
- `fixedPoints_hemophilia_one_one`, `fixedPoints_hemophilia_one_left`, `hemophiliaFixedPt`,
  `fixedPoints_hemophilia_right_one`: Proposition 18.
- `iterate_gonosomalOp_hemophilia_one_one`, `iterate_gonosomalOp_hemophilia_one_left`,
  `hemophiliaScaleFactor`, `hemophiliaNormFixedPt`, `iterate_gonosomalOp_hemophilia_right_one`,
  `tendsto_gonosomalOp_hemophilia_right_one_zero`,
  `tendsto_gonosomalOp_hemophilia_right_one_fixedPt`,
  `tendsto_l1Norm_gonosomalOp_hemophilia_right_one_atTop`,
  `hemophiliaScaleFactor_bounds_of_mem_simplex`,
  `normalizedOp_hemophilia_right_one_of_inl_zero_eq_zero`,
  `iterate_normalizedOp_hemophilia_right_one`,
  `iterate_normalizedOp_hemophilia_right_one_of_mem_interiorSimplex`: Proposition 19.
- `hemophiliaLyapunov`, `antitone_hemophiliaLyapunov_iterate`, `hemophiliaLyapunov_iterate_le`,
  `coord_iterate_succ_bounds_hemophiliaLyapunov`, `l1Norm_iterate_succ_le_two_pow`,
  `l1Norm_iterate_le_pow`, `tendsto_gonosomalOp_hemophilia_zero`: Proposition 20.

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`), lines 1843–2052 (`(5.2)` at
  , lines 1889–1914, where `\nu` at lines 1884/1895 denotes `\eta`;
  Propositions 18–20 at lines 1916–2051).

## Formalization Notes

In Proposition 19(c) (`main.tex` lines 1961–1971 and 2018–2031): for `η = 1` and `n ≥ 2`,
`W_{μ, 1}^[n](z) = Q(z)^(2^(n - 2)) • z*` (`Q = hemophiliaScaleFactor μ`,
`z* = hemophiliaFixedPt μ`), converging to `0` if `|Q(z)| < 1`, equaling `z*` for `n ≥ 3` if
`|Q(z)| = 1` (`Q(z*) = 1`, whereas line 1962 fails at `z*`), and satisfying `‖W_{μ, 1}^[n](z)‖₁ →
+∞` if `|Q(z)| > 1` (on `S^3`, `0 ≤ Q(z) < 1`, so `W_{μ, 1}^[n](z) → 0`). For `V_{μ, 1}` (line
1970), `V_{μ, 1}^[n](z) = hemophiliaNormFixedPt μ` holds for `n ≥ 2` when `x₁ + x₂ ≠ 0` and
`Q(z) ≠ 0` (`Q(z) ≠ 0` on `ℝ₊^4`, and unconditionally on `S^{2, 2}`), and at `n = 1` when `x₁ = 0`
and `x₂ (y₁ + y₂) ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Type-`(2, 2)` structure constants, carrier, basis, and evolution equations `(5.2)` -/

/-- Female structure constants `γ_{ipk}` of the type-`(2, 2)` hemophilia gonosomal algebra. -/
noncomputable def hemophiliaFemaleConst (μ η : ℝ) (i p k : Fin 2) : ℝ :=
  if i = 0 then if p = 0 then
    if k = 0 then (1 - μ) * (1 - η) / (2 - μ * η) else (μ + η - 2 * μ * η) / (2 - μ * η)
  else if k = 0 then 0 else (1 - μ) / (2 - μ)
  else if p = 0 then
    if k = 0 then (1 - μ) * (1 - η) / (4 - (1 + μ) * η) else (1 + μ - 2 * μ * η) / (4 - (1 + μ) * η)
  else if k = 0 then 0 else (1 - μ) / (3 - μ)

/-- Male structure constants `γ̃_{ipr}` of the type-`(2, 2)` hemophilia gonosomal algebra. -/
noncomputable def hemophiliaMaleConst (μ η : ℝ) (i p r : Fin 2) : ℝ :=
  if i = 0 then if p = 0 then if r = 0 then (1 - μ) / (2 - μ * η) else μ / (2 - μ * η)
  else if r = 0 then (1 - μ) / (2 - μ) else μ / (2 - μ)
  else if p = 0 then if r = 0 then (1 - μ) / (4 - (1 + μ) * η) else (1 + μ) / (4 - (1 + μ) * η)
  else if r = 0 then (1 - μ) / (3 - μ) else (1 + μ) / (3 - μ)

@[simp] theorem hemophiliaFemaleConst_apply (μ η : ℝ) (i p k : Fin 2) :
    hemophiliaFemaleConst μ η i p k =
      if i = 0 then if p = 0 then
        if k = 0 then (1 - μ) * (1 - η) / (2 - μ * η) else (μ + η - 2 * μ * η) / (2 - μ * η)
      else if k = 0 then 0 else (1 - μ) / (2 - μ)
      else if p = 0 then
        if k = 0 then (1 - μ) * (1 - η) / (4 - (1 + μ) * η)
        else (1 + μ - 2 * μ * η) / (4 - (1 + μ) * η)
      else if k = 0 then 0 else (1 - μ) / (3 - μ) := rfl

@[simp] theorem hemophiliaMaleConst_apply (μ η : ℝ) (i p r : Fin 2) :
    hemophiliaMaleConst μ η i p r =
      if i = 0 then if p = 0 then if r = 0 then (1 - μ) / (2 - μ * η) else μ / (2 - μ * η)
      else if r = 0 then (1 - μ) / (2 - μ) else μ / (2 - μ)
      else if p = 0 then if r = 0 then (1 - μ) / (4 - (1 + μ) * η) else (1 + μ) / (4 - (1 + μ) * η)
      else if r = 0 then (1 - μ) / (3 - μ) else (1 + μ) / (3 - μ) := rfl

/-- Canonical coordinate `ℝ`-algebra model of type `(2, 2)` for hemophilia dynamics. -/
abbrev HemophiliaAlgebra (μ η : ℝ) : Type :=
  GonosomalModel (hemophiliaFemaleConst μ η) (hemophiliaMaleConst μ η)

private lemma forall_fin_two {P : Fin 2 → Prop} : (∀ i : Fin 2, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ⟨i, hi⟩ ↦ by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption⟩

/-- Four-coordinate constructor `x₁ e₁ + x₂ e₂ + y₁ ẽ₁ + y₂ ẽ₂` in `HemophiliaAlgebra μ η`. -/
noncomputable def hemophiliaPt (μ η x₁ x₂ y₁ y₂ : ℝ) : HemophiliaAlgebra μ η :=
  GonosomalModel.ofPair (hemophiliaFemaleConst μ η) (hemophiliaMaleConst μ η)
    (fun i ↦ if i = 0 then x₁ else x₂) (fun p ↦ if p = 0 then y₁ else y₂)

theorem hemophiliaPt_def (μ η x₁ x₂ y₁ y₂ : ℝ) :
    hemophiliaPt μ η x₁ x₂ y₁ y₂ =
      GonosomalModel.ofPair (hemophiliaFemaleConst μ η) (hemophiliaMaleConst μ η)
        (fun i ↦ if i = 0 then x₁ else x₂) (fun p ↦ if p = 0 then y₁ else y₂) := rfl
@[simp] theorem hemophiliaPt_inl (μ η x₁ x₂ y₁ y₂ : ℝ) (i : Fin 2) :
    hemophiliaPt μ η x₁ x₂ y₁ y₂ (.inl i) = if i = 0 then x₁ else x₂ := by
  rw [hemophiliaPt_def, GonosomalModel.ofPair_inl]
@[simp] theorem hemophiliaPt_inr (μ η x₁ x₂ y₁ y₂ : ℝ) (p : Fin 2) :
    hemophiliaPt μ η x₁ x₂ y₁ y₂ (.inr p) = if p = 0 then y₁ else y₂ := by
  rw [hemophiliaPt_def, GonosomalModel.ofPair_inr]

theorem hemophilia_ext {μ η : ℝ} {u v : HemophiliaAlgebra μ η} (hx0 : u (.inl 0) = v (.inl 0))
    (hx1 : u (.inl 1) = v (.inl 1)) (hy0 : u (.inr 0) = v (.inr 0))
    (hy1 : u (.inr 1) = v (.inr 1)) : u = v := by
  ext (i | p)
  · exact (forall_fin_two (P := fun i ↦ u (.inl i) = v (.inl i))).mpr ⟨hx0, hx1⟩ i
  · exact (forall_fin_two (P := fun p ↦ u (.inr p) = v (.inr p))).mpr ⟨hy0, hy1⟩ p

@[simp] theorem hemophiliaPt_zero (μ η : ℝ) : hemophiliaPt μ η 0 0 0 0 = 0 :=
  hemophilia_ext (by simp) (by simp) (by simp) (by simp)
theorem hemophiliaPt_smul (μ η c x₁ x₂ y₁ y₂ : ℝ) :
    c • hemophiliaPt μ η x₁ x₂ y₁ y₂ = hemophiliaPt μ η (c * x₁) (c * x₂) (c * y₁) (c * y₂) :=
  hemophilia_ext (by simp) (by simp) (by simp) (by simp)
@[simp] theorem hemophiliaPt_inj (μ η a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    hemophiliaPt μ η a₁ a₂ b₁ b₂ = hemophiliaPt μ η c₁ c₂ d₁ d₂ ↔
      a₁ = c₁ ∧ a₂ = c₂ ∧ b₁ = d₁ ∧ b₂ = d₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun z : HemophiliaAlgebra μ η ↦ z (.inl 0)) h,
    by simpa using congrArg (fun z : HemophiliaAlgebra μ η ↦ z (.inl 1)) h,
    by simpa using congrArg (fun z : HemophiliaAlgebra μ η ↦ z (.inr 0)) h,
    by simpa using congrArg (fun z : HemophiliaAlgebra μ η ↦ z (.inr 1)) h⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ by rw [h1, h2, h3, h4]⟩

theorem hemophilia_sum {μ η : ℝ} (hμ : μ ≠ 2 ∧ μ ≠ 3) (hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4) :
    ∀ i p : Fin 2, (∑ k : Fin 2, hemophiliaFemaleConst μ η i p k) +
      (∑ r : Fin 2, hemophiliaMaleConst μ η i p r) = 1 := by
  have h1 : 2 - μ * η ≠ 0 := sub_ne_zero.mpr hμη.1.symm
  have h2 : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ.1.symm
  have h3 : 4 - (1 + μ) * η ≠ 0 := sub_ne_zero.mpr hμη.2.symm
  have h4 : 3 - μ ≠ 0 := sub_ne_zero.mpr hμ.2.symm
  rw [forall_fin_two]; constructor <;> rw [forall_fin_two] <;> constructor <;>
    simp only [Fin.sum_univ_two, hemophiliaFemaleConst_apply, hemophiliaMaleConst_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
  · rw [← add_div, ← add_div, ← add_div]; exact div_eq_one_iff_eq h1 |>.mpr (by ring)
  · rw [zero_add, ← add_div, ← add_div]; exact div_eq_one_iff_eq h2 |>.mpr (by ring)
  · rw [← add_div, ← add_div, ← add_div]; exact div_eq_one_iff_eq h3 |>.mpr (by ring)
  · rw [zero_add, ← add_div, ← add_div]; exact div_eq_one_iff_eq h4 |>.mpr (by ring)

/-- Canonical gonosomal basis of type `(2, 2)` on `HemophiliaAlgebra μ η`. -/
noncomputable def hemophiliaBasis (μ η : ℝ) (hμ : μ ≠ 2 ∧ μ ≠ 3)
    (hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4) : GonosomalBasis ℝ (HemophiliaAlgebra μ η) 2 2 :=
  GonosomalModel.gonosomalBasis (hemophiliaFemaleConst μ η) (hemophiliaMaleConst μ η)
    (Nat.succ_pos 1) (Nat.succ_pos 1) (hemophilia_sum hμ hμη)

theorem hemophiliaBasis_def (μ η : ℝ) (hμ : μ ≠ 2 ∧ μ ≠ 3) (hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4) :
    hemophiliaBasis μ η hμ hμη = GonosomalModel.gonosomalBasis (hemophiliaFemaleConst μ η)
      (hemophiliaMaleConst μ η) (Nat.succ_pos 1) (Nat.succ_pos 1) (hemophilia_sum hμ hμη) := rfl

theorem isGonosomalAlgebra_hemophilia {μ η : ℝ} (hμ : μ ≠ 2 ∧ μ ≠ 3)
    (hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4) : IsGonosomalAlgebra ℝ (HemophiliaAlgebra μ η) 2 2 :=
  ⟨hemophiliaBasis μ η hμ hμη⟩

/-- Specialized gonosomal basis constructor for mutation rates `(μ, η) ∈ [0, 1]²`. -/
noncomputable abbrev hemophiliaRateBasis (μ η : ℝ) (hμ : 0 ≤ μ ∧ μ ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    GonosomalBasis ℝ (HemophiliaAlgebra μ η) 2 2 :=
  hemophiliaBasis μ η ⟨by linarith, by linarith⟩ ⟨by nlinarith, by nlinarith⟩

@[simp] theorem femaleCoord_hemophiliaBasis {μ η : ℝ} {hμ : μ ≠ 2 ∧ μ ≠ 3}
    {hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4} (z : HemophiliaAlgebra μ η) (i : Fin 2) :
    (hemophiliaBasis μ η hμ hμη).femaleCoord z i = z (.inl i) := by
  rw [hemophiliaBasis_def, GonosomalModel.femaleCoord_gonosomalBasis]
@[simp] theorem maleCoord_hemophiliaBasis {μ η : ℝ} {hμ : μ ≠ 2 ∧ μ ≠ 3}
    {hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4} (z : HemophiliaAlgebra μ η) (p : Fin 2) :
    (hemophiliaBasis μ η hμ hμη).maleCoord z p = z (.inr p) := by
  rw [hemophiliaBasis_def, GonosomalModel.maleCoord_gonosomalBasis]
@[simp] theorem femaleConst_hemophiliaBasis {μ η : ℝ} {hμ : μ ≠ 2 ∧ μ ≠ 3}
    {hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4} (i p k : Fin 2) :
    (hemophiliaBasis μ η hμ hμη).femaleConst i p k = hemophiliaFemaleConst μ η i p k := by
  rw [hemophiliaBasis_def, GonosomalModel.femaleConst_gonosomalBasis]
@[simp] theorem maleConst_hemophiliaBasis {μ η : ℝ} {hμ : μ ≠ 2 ∧ μ ≠ 3}
    {hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4} (i p r : Fin 2) :
    (hemophiliaBasis μ η hμ hμη).maleConst i p r = hemophiliaMaleConst μ η i p r := by
  rw [hemophiliaBasis_def, GonosomalModel.maleConst_gonosomalBasis]
@[simp] theorem femaleWeight_hemophiliaBasis {μ η : ℝ} {hμ : μ ≠ 2 ∧ μ ≠ 3}
    {hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4} (z : HemophiliaAlgebra μ η) :
    (hemophiliaBasis μ η hμ hμη).femaleWeight z = z (.inl 0) + z (.inl 1) := by
  simp [GonosomalBasis.femaleWeight_apply, Fin.sum_univ_two]
@[simp] theorem maleWeight_hemophiliaBasis {μ η : ℝ} {hμ : μ ≠ 2 ∧ μ ≠ 3}
    {hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4} (z : HemophiliaAlgebra μ η) :
    (hemophiliaBasis μ η hμ hμη).maleWeight z = z (.inr 0) + z (.inr 1) := by
  simp [GonosomalBasis.maleWeight_apply, Fin.sum_univ_two]
@[simp] theorem weight_hemophiliaBasis {μ η : ℝ} {hμ : μ ≠ 2 ∧ μ ≠ 3}
    {hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4} (z : HemophiliaAlgebra μ η) :
    (hemophiliaBasis μ η hμ hμη).weight z =
      (z (.inl 0) + z (.inl 1)) + (z (.inr 0) + z (.inr 1)) := by
  simp [GonosomalBasis.weight_apply, Fin.sum_univ_two]
@[simp] theorem l1Norm_hemophiliaBasis {μ η : ℝ} {hμ : μ ≠ 2 ∧ μ ≠ 3}
    {hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4} (z : HemophiliaAlgebra μ η) :
    (hemophiliaBasis μ η hμ hμη).l1Norm z =
      (|z (.inl 0)| + |z (.inl 1)|) + (|z (.inr 0)| + |z (.inr 1)|) := by
  simp [GonosomalBasis.l1Norm_def, Fin.sum_univ_two]

/-- For mutation rates `0 ≤ μ ≤ 1` and `0 ≤ η ≤ 1`, `hemophiliaRateBasis` is stochastic. -/
theorem isStochastic_hemophiliaRateBasis {μ η : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (hemophiliaRateBasis μ η hμ hη).IsStochastic := by
  rw [GonosomalBasis.isStochastic_def]
  have : 0 < 2 - μ * η := by nlinarith
  have : 0 < 2 - μ := by linarith
  have : 0 < 4 - (1 + μ) * η := by nlinarith
  have : 0 < 3 - μ := by linarith
  have : 0 ≤ μ + η - 2 * μ * η := by nlinarith
  have : 0 ≤ 1 + μ - 2 * μ * η := by nlinarith
  have : 0 ≤ 1 - μ := by linarith
  have : 0 ≤ 1 - η := by linarith
  have : 0 ≤ μ := hμ.1
  refine ⟨?_, ?_⟩ <;> {
    rw [forall_fin_two]; constructor <;> rw [forall_fin_two] <;> constructor <;>
      rw [forall_fin_two] <;> simp only [femaleConst_hemophiliaBasis, maleConst_hemophiliaBasis,
        hemophiliaFemaleConst_apply, hemophiliaMaleConst_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero] <;> constructor <;> positivity }

@[simp] theorem gonosomalOp_hemophilia_inl_zero (μ η : ℝ) (z : HemophiliaAlgebra μ η) :
    gonosomalOp (K := ℝ) z (.inl 0) = (1 - μ) * (1 - η) / (2 - μ * η) * z (.inl 0) * z (.inr 0) +
      (1 - μ) * (1 - η) / (4 - (1 + μ) * η) * z (.inl 1) * z (.inr 0) := by
  rw [gonosomalOp_def, GonosomalModel.smul_apply]; simp [GonosomalModel.mul_inl, Fin.sum_univ_two]
  ring
@[simp] theorem gonosomalOp_hemophilia_inl_one (μ η : ℝ) (z : HemophiliaAlgebra μ η) :
    gonosomalOp (K := ℝ) z (.inl 1) = (μ + η - 2 * μ * η) / (2 - μ * η) * z (.inl 0) * z (.inr 0) +
      (1 - μ) / (2 - μ) * z (.inl 0) * z (.inr 1) +
      (1 + μ - 2 * μ * η) / (4 - (1 + μ) * η) * z (.inl 1) * z (.inr 0) +
      (1 - μ) / (3 - μ) * z (.inl 1) * z (.inr 1) := by
  rw [gonosomalOp_def, GonosomalModel.smul_apply]; simp [GonosomalModel.mul_inl, Fin.sum_univ_two]
  ring
@[simp] theorem gonosomalOp_hemophilia_inr_zero (μ η : ℝ) (z : HemophiliaAlgebra μ η) :
    gonosomalOp (K := ℝ) z (.inr 0) = (1 - μ) / (2 - μ * η) * z (.inl 0) * z (.inr 0) +
      (1 - μ) / (2 - μ) * z (.inl 0) * z (.inr 1) +
      (1 - μ) / (4 - (1 + μ) * η) * z (.inl 1) * z (.inr 0) +
      (1 - μ) / (3 - μ) * z (.inl 1) * z (.inr 1) := by
  rw [gonosomalOp_def, GonosomalModel.smul_apply]; simp [GonosomalModel.mul_inr, Fin.sum_univ_two]
  ring
@[simp] theorem gonosomalOp_hemophilia_inr_one (μ η : ℝ) (z : HemophiliaAlgebra μ η) :
    gonosomalOp (K := ℝ) z (.inr 1) = μ / (2 - μ * η) * z (.inl 0) * z (.inr 0) +
      μ / (2 - μ) * z (.inl 0) * z (.inr 1) +
      (1 + μ) / (4 - (1 + μ) * η) * z (.inl 1) * z (.inr 0) +
      (1 + μ) / (3 - μ) * z (.inl 1) * z (.inr 1) := by
  rw [gonosomalOp_def, GonosomalModel.smul_apply]; simp [GonosomalModel.mul_inr, Fin.sum_univ_two]
  ring

/-- Explicit four-coordinate quadratic evolution formula on `HemophiliaAlgebra μ η`. -/
theorem gonosomalOp_hemophilia_eq (μ η : ℝ) (z : HemophiliaAlgebra μ η) :
    gonosomalOp (K := ℝ) z = hemophiliaPt μ η
      ((1 - μ) * (1 - η) / (2 - μ * η) * z (.inl 0) * z (.inr 0) +
        (1 - μ) * (1 - η) / (4 - (1 + μ) * η) * z (.inl 1) * z (.inr 0))
      ((μ + η - 2 * μ * η) / (2 - μ * η) * z (.inl 0) * z (.inr 0) +
        (1 - μ) / (2 - μ) * z (.inl 0) * z (.inr 1) +
        (1 + μ - 2 * μ * η) / (4 - (1 + μ) * η) * z (.inl 1) * z (.inr 0) +
        (1 - μ) / (3 - μ) * z (.inl 1) * z (.inr 1))
      ((1 - μ) / (2 - μ * η) * z (.inl 0) * z (.inr 0) +
        (1 - μ) / (2 - μ) * z (.inl 0) * z (.inr 1) +
        (1 - μ) / (4 - (1 + μ) * η) * z (.inl 1) * z (.inr 0) +
        (1 - μ) / (3 - μ) * z (.inl 1) * z (.inr 1))
      (μ / (2 - μ * η) * z (.inl 0) * z (.inr 0) + μ / (2 - μ) * z (.inl 0) * z (.inr 1) +
        (1 + μ) / (4 - (1 + μ) * η) * z (.inl 1) * z (.inr 0) +
        (1 + μ) / (3 - μ) * z (.inl 1) * z (.inr 1)) :=
  hemophilia_ext (by simp) (by simp) (by simp) (by simp)

/-! ### 2. Fixed points of `W_{1, 1}`, `W_{1, η}`, and `W_{μ, 1}` -/

/-- Nonzero fixed point `(0, (3 - μ)/2, (3 - μ)/2, (1 + μ)(3 - μ)/(2(1 - μ)))` of `W_{μ, 1}`. -/
noncomputable def hemophiliaFixedPt (μ : ℝ) : HemophiliaAlgebra μ 1 :=
  hemophiliaPt μ 1 0 ((3 - μ) / 2) ((3 - μ) / 2) ((1 + μ) * (3 - μ) / (2 * (1 - μ)))

theorem hemophiliaFixedPt_def (μ : ℝ) : hemophiliaFixedPt μ =
    hemophiliaPt μ 1 0 ((3 - μ) / 2) ((3 - μ) / 2) ((1 + μ) * (3 - μ) / (2 * (1 - μ))) := rfl
@[simp] theorem hemophiliaFixedPt_inl (μ : ℝ) (i : Fin 2) :
    hemophiliaFixedPt μ (.inl i) = if i = 0 then 0 else (3 - μ) / 2 := by
  simp [hemophiliaFixedPt_def]
@[simp] theorem hemophiliaFixedPt_inr (μ : ℝ) (p : Fin 2) :
    hemophiliaFixedPt μ (.inr p) =
      if p = 0 then (3 - μ) / 2 else (1 + μ) * (3 - μ) / (2 * (1 - μ)) := by
  simp [hemophiliaFixedPt_def]

theorem hemophiliaFixedPt_ne_zero {μ : ℝ} (hμ3 : μ ≠ 3) : hemophiliaFixedPt μ ≠ 0 := fun h0 ↦
  hμ3 (by have : (3 - μ) / 2 = 0 := by
            simpa using congrArg (fun z : HemophiliaAlgebra μ 1 ↦ z (.inl 1)) h0
          linarith)

private lemma gonosomalOp_hemophilia_one_left_eq {η : ℝ} (hη : η ≠ 2)
    (z : HemophiliaAlgebra 1 η) :
    gonosomalOp (K := ℝ) z = hemophiliaPt 1 η 0
      (((1 - η) / (2 - η)) * (z (.inl 0) + z (.inl 1)) * z (.inr 0)) 0
      ((z (.inl 0) + z (.inl 1)) * (z (.inr 0) + z (.inr 1)) -
        ((1 - η) / (2 - η)) * (z (.inl 0) + z (.inl 1)) * z (.inr 0)) := by
  have h2η : 2 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  refine hemophilia_ext (by simp) ?_ (by simp) ?_
  · rw [gonosomalOp_hemophilia_inl_one]; simp only [hemophiliaPt_inl, Fin.isValue, one_ne_zero,
      ↓reduceIte, one_mul]
    rw [show (4 : ℝ) - (1 + 1) * η = 2 * (2 - η) by ring]; field_simp [h2η]; ring
  · rw [gonosomalOp_hemophilia_inr_one]; simp only [hemophiliaPt_inr, Fin.isValue, one_ne_zero,
      ↓reduceIte, one_mul]
    rw [show (4 : ℝ) - (1 + 1) * η = 2 * (2 - η) by ring]; field_simp [h2η]; ring

/-- For every `η ≠ 2`, the zero vector is the unique fixed point of `W_{1, η}`. -/
theorem fixedPoints_hemophilia_one_left {η : ℝ} (hη : η ≠ 2) :
    Function.fixedPoints (gonosomalOp (K := ℝ) (A := HemophiliaAlgebra 1 η)) = {0} := by
  ext z; simp only [Function.mem_fixedPoints, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ gonosomalOp_zero⟩
  have hW := (gonosomalOp_hemophilia_one_left_eq hη z).symm.trans hz.eq
  have hx0 : z (.inl 0) = 0 := by
    simpa using (congrArg (fun u : HemophiliaAlgebra 1 η ↦ u (.inl 0)) hW).symm
  have hy0 : z (.inr 0) = 0 := by
    simpa using (congrArg (fun u : HemophiliaAlgebra 1 η ↦ u (.inr 0)) hW).symm
  have hx1 : z (.inl 1) = 0 := by
    simpa [hx0, hy0] using (congrArg (fun u : HemophiliaAlgebra 1 η ↦ u (.inl 1)) hW).symm
  exact hemophilia_ext hx0 hx1 hy0
    (by simpa [hx0, hx1, hy0] using (congrArg (fun u ↦ u (.inr 1)) hW).symm)

/-- The zero vector is the unique fixed point of `W_{1, 1}`. -/
theorem fixedPoints_hemophilia_one_one :
    Function.fixedPoints (gonosomalOp (K := ℝ) (A := HemophiliaAlgebra 1 1)) = {0} :=
  fixedPoints_hemophilia_one_left (by norm_num)

private lemma gonosomalOp_hemophilia_right_one {μ : ℝ} (hμ2 : μ ≠ 2) (hμ3 : μ ≠ 3)
    (z : HemophiliaAlgebra μ 1) :
    gonosomalOp (K := ℝ) z = hemophiliaPt μ 1 0
      ((1 - μ) * ((3 - μ) * z (.inl 0) + (2 - μ) * z (.inl 1)) / ((2 - μ) * (3 - μ)) *
        (z (.inr 0) + z (.inr 1)))
      ((1 - μ) * ((3 - μ) * z (.inl 0) + (2 - μ) * z (.inl 1)) / ((2 - μ) * (3 - μ)) *
        (z (.inr 0) + z (.inr 1)))
      ((μ * (3 - μ) * z (.inl 0) + (1 + μ) * (2 - μ) * z (.inl 1)) / ((2 - μ) * (3 - μ)) *
        (z (.inr 0) + z (.inr 1))) := by
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ2.symm
  have h3μ : 3 - μ ≠ 0 := sub_ne_zero.mpr hμ3.symm
  have hd : 2 - μ * 1 = 2 - μ ∧ 4 - (1 + μ) * 1 = 3 - μ := ⟨by ring, by ring⟩
  refine hemophilia_ext (by simp) ?_ ?_ ?_
  · rw [gonosomalOp_hemophilia_inl_one, hemophiliaPt_inl, hd.1, hd.2]; simp
    field_simp [h2μ, h3μ]; ring
  · rw [gonosomalOp_hemophilia_inr_zero, hemophiliaPt_inr, hd.1, hd.2]; simp
    field_simp [h2μ, h3μ]; ring
  · rw [gonosomalOp_hemophilia_inr_one, hemophiliaPt_inr, hd.1, hd.2]; simp
    field_simp [h2μ, h3μ]; ring

theorem isFixedPt_hemophiliaFixedPt {μ : ℝ} (hμ1 : μ ≠ 1) (hμ2 : μ ≠ 2) (hμ3 : μ ≠ 3) :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) (hemophiliaFixedPt μ) := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ2.symm
  have h3μ : 3 - μ ≠ 0 := sub_ne_zero.mpr hμ3.symm
  change gonosomalOp (K := ℝ) (hemophiliaFixedPt μ) = hemophiliaFixedPt μ
  rw [gonosomalOp_hemophilia_right_one hμ2 hμ3, hemophiliaFixedPt_def, hemophiliaPt_inj]
  simp only [hemophiliaPt_inl, hemophiliaPt_inr, Fin.isValue, ↓reduceIte, one_ne_zero,
    mul_zero, zero_add, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> { field_simp [h1μ, h2μ, h3μ]; ring }

/-- When `μ ∉ {1, 2, 3}`, the fixed points of `W_{μ, 1}` are `0` and `hemophiliaFixedPt μ`. -/
theorem fixedPoints_hemophilia_right_one {μ : ℝ} (hμ1 : μ ≠ 1) (hμ2 : μ ≠ 2) (hμ3 : μ ≠ 3) :
    Function.fixedPoints (gonosomalOp (K := ℝ) (A := HemophiliaAlgebra μ 1)) =
      {0, hemophiliaFixedPt μ} := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ2.symm
  have h3μ : 3 - μ ≠ 0 := sub_ne_zero.mpr hμ3.symm
  ext z; simp only [Function.mem_fixedPoints, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ gonosomalOp_zero)
    (fun h1 ↦ h1 ▸ isFixedPt_hemophiliaFixedPt hμ1 hμ2 hμ3)⟩
  have hW := (gonosomalOp_hemophilia_right_one hμ2 hμ3 z).symm.trans hz.eq
  have hx0 : z (.inl 0) = 0 := by
    simpa using (congrArg (fun u : HemophiliaAlgebra μ 1 ↦ u (.inl 0)) hW).symm
  let s := (z (.inl 1) / (3 - μ)) * (z (.inr 0) + z (.inr 1))
  have hred1 : ((3 - μ) * z (.inl 0) + (2 - μ) * z (.inl 1)) / ((2 - μ) * (3 - μ)) =
      z (.inl 1) / (3 - μ) := by rw [hx0]; field_simp [h2μ, h3μ]; ring
  have hred2 : (μ * (3 - μ) * z (.inl 0) + (1 + μ) * (2 - μ) * z (.inl 1)) / ((2 - μ) * (3 - μ)) =
      (1 + μ) * (z (.inl 1) / (3 - μ)) := by rw [hx0]; field_simp [h2μ, h3μ]; ring
  have hx1 : z (.inl 1) = (1 - μ) * s := by
    have h := (congrArg (fun u : HemophiliaAlgebra μ 1 ↦ u (.inl 1)) hW).symm
    simp only [hemophiliaPt_inl, Fin.isValue, one_ne_zero, ↓reduceIte] at h
    rw [h]; dsimp [s]; linear_combination (1 - μ) * (z (.inr 0) + z (.inr 1)) * hred1
  have hy0 : z (.inr 0) = (1 - μ) * s := by
    have h := (congrArg (fun u : HemophiliaAlgebra μ 1 ↦ u (.inr 0)) hW).symm
    simp only [hemophiliaPt_inr, ↓reduceIte] at h
    rw [h]; dsimp [s]; linear_combination (1 - μ) * (z (.inr 0) + z (.inr 1)) * hred1
  have hy1 : z (.inr 1) = (1 + μ) * s := by
    have h := (congrArg (fun u : HemophiliaAlgebra μ 1 ↦ u (.inr 1)) hW).symm
    simp only [hemophiliaPt_inr, Fin.isValue, one_ne_zero, ↓reduceIte] at h
    rw [h]; dsimp [s]; linear_combination (z (.inr 0) + z (.inr 1)) * hred2
  by_cases hs : s = 0
  · exact Or.inl (hemophilia_ext hx0 (by simp [hx1, hs]) (by simp [hy0, hs]) (by simp [hy1, hs]))
  · right
    have hsub : s = ((1 - μ) * s / (3 - μ)) * (2 * s) :=
      calc s = (z (.inl 1) / (3 - μ)) * (z (.inr 0) + z (.inr 1)) := rfl
        _ = ((1 - μ) * s / (3 - μ)) * (2 * s) := by rw [hx1, hy0, hy1]; ring
    field_simp [h3μ, hs] at hsub
    have hs_val : s = (3 - μ) / (2 * (1 - μ)) := by field_simp [h1μ]; linarith
    rw [hs_val] at hx1 hy0 hy1
    exact hemophilia_ext (by simp [hx0]) (by rw [hx1]; simp; field_simp [h1μ])
      (by rw [hy0]; simp; field_simp [h1μ]) (by rw [hy1]; simp; ring)

theorem mem_normalizableFixedPoints_hemophiliaFixedPt {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    hemophiliaFixedPt μ ∈
      (hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩).normalizableFixedPoints := by
  rw [GonosomalBasis.mem_normalizableFixedPoints_iff, GonosomalBasis.mem_nonnegCone_iff,
    forall_fin_two, forall_fin_two, weight_hemophiliaBasis]
  simp only [femaleCoord_hemophiliaBasis, maleCoord_hemophiliaBasis, hemophiliaFixedPt_inl,
    hemophiliaFixedPt_inr, Fin.isValue, ↓reduceIte, one_ne_zero]
  have : 0 < 1 - μ := by linarith
  have : 0 < 3 - μ := by linarith
  exact ⟨⟨⟨le_rfl, by positivity⟩, ⟨by positivity, by positivity⟩⟩, by positivity,
    isFixedPt_hemophiliaFixedPt hμ1.ne (by linarith) (by linarith)⟩

/-! ### 3. Finite-step extinction and `W_{μ, 1}` / `V_{μ, 1}` asymptotics -/

private lemma iterate_eq_zero_of_ge {α : Type*} [Zero α] {f : α → α} (hf0 : f 0 = 0) {z : α}
    {m n : ℕ} (hm : f^[m] z = 0) (hmn : m ≤ n) : f^[n] z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact hm
  | succ k ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), hf0]

/-- Nilpotence of `W_{1, 1}`: `W_{1, 1}^[n](z) = 0` for all `n ≥ 2`. -/
theorem iterate_gonosomalOp_hemophilia_one_one (z : HemophiliaAlgebra 1 1) {n : ℕ} (hn : 2 ≤ n) :
    (gonosomalOp (K := ℝ))^[n] z = 0 := by
  refine iterate_eq_zero_of_ge gonosomalOp_zero ?_ hn
  rw [Function.iterate_succ_apply', Function.iterate_one, show gonosomalOp (K := ℝ) z =
    hemophiliaPt 1 1 0 0 0 ((z (.inl 0) + z (.inl 1)) * (z (.inr 0) + z (.inr 1))) from
    hemophilia_ext (by simp) (by simp; ring) (by simp) (by simp; ring)]
  exact hemophilia_ext (by simp) (by simp) (by simp) (by simp)

/-- Nilpotence of `W_{1, η}` (`η ≠ 2`): `W_{1, η}^[n](z) = 0` for all `n ≥ 3`. -/
theorem iterate_gonosomalOp_hemophilia_one_left {η : ℝ} (hη : η ≠ 2) (z : HemophiliaAlgebra 1 η)
    {n : ℕ} (hn : 3 ≤ n) : (gonosomalOp (K := ℝ))^[n] z = 0 := by
  refine iterate_eq_zero_of_ge gonosomalOp_zero ?_ hn
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
    gonosomalOp_hemophilia_one_left_eq hη z, gonosomalOp_hemophilia_one_left_eq hη,
    gonosomalOp_hemophilia_one_left_eq hη]
  exact hemophilia_ext (by simp) (by simp) (by simp) (by simp)

/-- Exact quadratic ray scale factor `Q(z)` in `W_{μ, 1}^[2](z) = Q(z) • hemophiliaFixedPt μ`. -/
noncomputable def hemophiliaScaleFactor (μ : ℝ) (z : HemophiliaAlgebra μ 1) : ℝ :=
  (2 * (1 - μ) ^ 2 / (3 - μ) ^ 2) * (z (.inl 0) / (2 - μ) + z (.inl 1) / (3 - μ)) *
    (z (.inl 0) / (2 - μ) + 2 * z (.inl 1) / (3 - μ)) * (z (.inr 0) + z (.inr 1)) ^ 2

theorem hemophiliaScaleFactor_def (μ : ℝ) (z : HemophiliaAlgebra μ 1) : hemophiliaScaleFactor μ z =
    (2 * (1 - μ) ^ 2 / (3 - μ) ^ 2) * (z (.inl 0) / (2 - μ) + z (.inl 1) / (3 - μ)) *
      (z (.inl 0) / (2 - μ) + 2 * z (.inl 1) / (3 - μ)) * (z (.inr 0) + z (.inr 1)) ^ 2 := rfl

/-- Normalized equilibrium `(0, (1 - μ)/(3 - μ), (1 - μ)/(3 - μ), (1 + μ)/(3 - μ))`. -/
noncomputable def hemophiliaNormFixedPt (μ : ℝ) : HemophiliaAlgebra μ 1 :=
  hemophiliaPt μ 1 0 ((1 - μ) / (3 - μ)) ((1 - μ) / (3 - μ)) ((1 + μ) / (3 - μ))

theorem hemophiliaNormFixedPt_def (μ : ℝ) : hemophiliaNormFixedPt μ =
    hemophiliaPt μ 1 0 ((1 - μ) / (3 - μ)) ((1 - μ) / (3 - μ)) ((1 + μ) / (3 - μ)) := rfl

theorem gonosomalOp_sq_hemophilia_right_one {μ : ℝ} (hμ1 : μ ≠ 1) (hμ2 : μ ≠ 2) (hμ3 : μ ≠ 3)
    (z : HemophiliaAlgebra μ 1) :
    (gonosomalOp (K := ℝ))^[2] z = hemophiliaScaleFactor μ z • hemophiliaFixedPt μ := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ2.symm
  have h3μ : 3 - μ ≠ 0 := sub_ne_zero.mpr hμ3.symm
  rw [Function.iterate_succ_apply', Function.iterate_one,
    gonosomalOp_hemophilia_right_one hμ2 hμ3 z, gonosomalOp_hemophilia_right_one hμ2 hμ3,
    hemophiliaFixedPt_def, hemophiliaPt_smul, hemophiliaScaleFactor_def]
  simp only [hemophiliaPt_inl, hemophiliaPt_inr, Fin.isValue, ↓reduceIte, one_ne_zero,
    mul_zero, zero_add]
  rw [hemophiliaPt_inj]; refine ⟨rfl, ?_, ?_, ?_⟩ <;> { field_simp [h1μ, h2μ, h3μ]; ring }

/-- Closed-form iterates `W_{μ, 1}^[n](z) = Q(z)^(2^(n - 2)) • hemophiliaFixedPt μ` for `n ≥ 2`
(`μ ∉ {1, 2, 3}`). -/
theorem iterate_gonosomalOp_hemophilia_right_one {μ : ℝ} (hμ1 : μ ≠ 1) (hμ2 : μ ≠ 2) (hμ3 : μ ≠ 3)
    (z : HemophiliaAlgebra μ 1) {n : ℕ} (hn : 2 ≤ n) :
    (gonosomalOp (K := ℝ))^[n] z =
      (hemophiliaScaleFactor μ z) ^ (2 ^ (n - 2)) • hemophiliaFixedPt μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 2 = k by omega, Function.iterate_add_apply,
    gonosomalOp_sq_hemophilia_right_one hμ1 hμ2 hμ3 z,
    gonosomalOp_iterate_smul_of_isFixedPt (isFixedPt_hemophiliaFixedPt hμ1 hμ2 hμ3)]

/-- Subcritical convergence: when `|hemophiliaScaleFactor μ z| < 1` (`μ ∉ {1, 2, 3}`),
`W_{μ, 1}^[n](z) → 0`. -/
theorem tendsto_gonosomalOp_hemophilia_right_one_zero {μ : ℝ} (hμ1 : μ ≠ 1) (hμ2 : μ ≠ 2)
    (hμ3 : μ ≠ 3) {z : HemophiliaAlgebra μ 1} (hQ : |hemophiliaScaleFactor μ z| < 1) :
    Filter.Tendsto (fun n ↦ (gonosomalOp (K := ℝ))^[n] z) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (hemophiliaScaleFactor μ z) ^ (2 ^ k))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, show (fun k : ℕ ↦ ‖(hemophiliaScaleFactor μ z) ^
      (2 ^ k)‖) = fun k : ℕ ↦ |hemophiliaScaleFactor μ z| ^ (2 ^ k) from
      funext fun _ ↦ by simp [Real.norm_eq_abs]]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hQ).comp
      (Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id)
  refine (Filter.tendsto_add_atTop_iff_nat 2).mp ?_
  rw [show (fun k : ℕ ↦ (gonosomalOp (K := ℝ))^[k + 2] z) =
      fun k : ℕ ↦ (hemophiliaScaleFactor μ z) ^ (2 ^ k) • hemophiliaFixedPt μ from funext fun k ↦ by
    simpa using iterate_gonosomalOp_hemophilia_right_one hμ1 hμ2 hμ3 z (n := k + 2) (by omega)]
  simpa using hpow.smul_const (hemophiliaFixedPt μ)

/-- Critical convergence: when `|hemophiliaScaleFactor μ z| = 1` (`μ ∉ {1, 2, 3}`),
`W_{μ, 1}^[n](z)` equals `hemophiliaFixedPt μ` for all `n ≥ 3` and converges to
`hemophiliaFixedPt μ`. -/
theorem tendsto_gonosomalOp_hemophilia_right_one_fixedPt {μ : ℝ} (hμ1 : μ ≠ 1) (hμ2 : μ ≠ 2)
    (hμ3 : μ ≠ 3) {z : HemophiliaAlgebra μ 1} (hQ : |hemophiliaScaleFactor μ z| = 1) :
    (∀ n ≥ 3, (gonosomalOp (K := ℝ))^[n] z = hemophiliaFixedPt μ) ∧
      Filter.Tendsto (fun n ↦ (gonosomalOp (K := ℝ))^[n] z) Filter.atTop
        (nhds (hemophiliaFixedPt μ)) := by
  have hsq : (hemophiliaScaleFactor μ z) ^ 2 = 1 := by rw [← sq_abs, hQ, one_pow]
  have heq : ∀ n ≥ 3, (gonosomalOp (K := ℝ))^[n] z = hemophiliaFixedPt μ := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [iterate_gonosomalOp_hemophilia_right_one hμ1 hμ2 hμ3 z (by omega),
      show k + 3 - 2 = k + 1 by omega, pow_succ', pow_mul, hsq, one_pow, one_smul]
  refine ⟨heq, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn; exact (heq n hn).symm

/-- Supercritical divergence: when `1 < |hemophiliaScaleFactor μ z|` (`0 ≤ μ < 1`),
`‖W_{μ, 1}^[n](z)‖₁ → +∞`. -/
theorem tendsto_l1Norm_gonosomalOp_hemophilia_right_one_atTop {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {z : HemophiliaAlgebra μ 1} (hQ : 1 < |hemophiliaScaleFactor μ z|) :
    Filter.Tendsto (fun n ↦ (hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩).l1Norm
      ((gonosomalOp (K := ℝ))^[n] z)) Filter.atTop Filter.atTop := by
  let B := hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩
  have hzs := mem_normalizableFixedPoints_hemophiliaFixedPt hμ0 hμ1
  have hnorm_pos : 0 < B.l1Norm (hemophiliaFixedPt μ) :=
    B.l1Norm_eq_weight_of_mem_nonnegCone hzs.1 ▸ hzs.2.1
  refine (Filter.tendsto_add_atTop_iff_nat 2).mp ?_
  rw [show (fun k : ℕ ↦ B.l1Norm ((gonosomalOp (K := ℝ))^[k + 2] z)) =
      fun k : ℕ ↦ |hemophiliaScaleFactor μ z| ^ (2 ^ k) * B.l1Norm (hemophiliaFixedPt μ) from
    funext fun k ↦ by
      rw [iterate_gonosomalOp_hemophilia_right_one hμ1.ne (by linarith) (by linarith) z (by omega),
        show k + 2 - 2 = k by omega, B.l1Norm_smul, abs_pow]]
  exact ((tendsto_pow_atTop_atTop_of_one_lt hQ).comp
    (Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id)).atTop_mul_const
    hnorm_pos

/-- On `S^3`, `0 ≤ hemophiliaScaleFactor μ z < 1` (`0 ≤ μ < 1`), so `W_{μ, 1}^[n](z) → 0`. -/
theorem hemophiliaScaleFactor_bounds_of_mem_simplex {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {z : HemophiliaAlgebra μ 1}
    (hz : z ∈ (hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩).simplex) :
    0 ≤ hemophiliaScaleFactor μ z ∧ hemophiliaScaleFactor μ z < 1 ∧
      Filter.Tendsto (fun n ↦ (gonosomalOp (K := ℝ))^[n] z) Filter.atTop (nhds 0) := by
  have hx : 0 ≤ z (.inl 0) ∧ 0 ≤ z (.inl 1) ∧ 0 ≤ z (.inr 0) ∧ 0 ≤ z (.inr 1) :=
    ⟨by simpa using hz.1.1 0, by simpa using hz.1.1 1,
      by simpa using hz.1.2 0, by simpa using hz.1.2 1⟩
  have hw : (z (.inl 0) + z (.inl 1)) + (z (.inr 0) + z (.inr 1)) = 1 := by
    simpa [hemophiliaRateBasis] using hz.2
  have hd2 : 1 < 2 - μ := by linarith
  have hd3 : 2 < 3 - μ := by linarith
  have h1μ : 0 < 1 - μ := by linarith
  have ⟨hx0, hx1, hy0, hy1⟩ := hx
  have hf1_nn : 0 ≤ z (.inl 0) / (2 - μ) + z (.inl 1) / (3 - μ) := by positivity
  have hf2_nn : 0 ≤ z (.inl 0) / (2 - μ) + 2 * z (.inl 1) / (3 - μ) := by positivity
  have hf1_le1 : z (.inl 0) / (2 - μ) + z (.inl 1) / (3 - μ) ≤ 1 := by
    linarith [div_le_self hx0 hd2.le, div_le_self hx1 (by linarith : (1 : ℝ) ≤ 3 - μ)]
  have hf2_le1 : z (.inl 0) / (2 - μ) + 2 * z (.inl 1) / (3 - μ) ≤ 1 := by
    have : 2 * z (.inl 1) / (3 - μ) ≤ z (.inl 1) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith [div_le_self hx0 hd2.le]
  have hy_sq : (z (.inr 0) + z (.inr 1)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hQ_nn : 0 ≤ hemophiliaScaleFactor μ z := by rw [hemophiliaScaleFactor_def]; positivity
  have hQ_lt1 : hemophiliaScaleFactor μ z < 1 := by
    refine lt_of_le_of_lt ?_ (show 2 * (1 - μ) ^ 2 / (3 - μ) ^ 2 < 1 by
      rw [div_lt_one (by positivity)]; nlinarith)
    rw [hemophiliaScaleFactor_def]; simpa using (show (2 * (1 - μ) ^ 2 / (3 - μ) ^ 2) *
      (z (.inl 0) / (2 - μ) + z (.inl 1) / (3 - μ)) * (z (.inl 0) / (2 - μ) +
      2 * z (.inl 1) / (3 - μ)) * (z (.inr 0) + z (.inr 1)) ^ 2 ≤
      (2 * (1 - μ) ^ 2 / (3 - μ) ^ 2) * 1 * 1 * 1 by gcongr)
  exact ⟨hQ_nn, hQ_lt1, tendsto_gonosomalOp_hemophilia_right_one_zero hμ1.ne (by linarith)
    (by linarith) (by rwa [abs_of_nonneg hQ_nn])⟩

private lemma normalizedOp_eq_normFixedPt_of_gonosomalOp_smul {μ : ℝ} (hμ1 : μ ≠ 1)
    (hμ : μ ≠ 2 ∧ μ ≠ 3) (hμη : μ * 1 ≠ 2 ∧ (1 + μ) * 1 ≠ 4) {u : HemophiliaAlgebra μ 1}
    {c : ℝ} (hc : c ≠ 0) (hu : gonosomalOp (K := ℝ) u = c • hemophiliaFixedPt μ) :
    (hemophiliaBasis μ 1 hμ hμη).normalizedOp u = hemophiliaNormFixedPt μ := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  have h3μ : 3 - μ ≠ 0 := sub_ne_zero.mpr hμ.2.symm
  have hw : (hemophiliaBasis μ 1 hμ hμη).weight (hemophiliaFixedPt μ) =
      (3 - μ) ^ 2 / (2 * (1 - μ)) := by
    rw [weight_hemophiliaBasis]; simp only [hemophiliaFixedPt_inl, hemophiliaFixedPt_inr,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_add]; field_simp [h1μ]; ring
  have hw_ne : (hemophiliaBasis μ 1 hμ hμη).weight (hemophiliaFixedPt μ) ≠ 0 :=
    hw ▸ div_ne_zero (pow_ne_zero 2 h3μ) (mul_ne_zero two_ne_zero h1μ)
  have hcancel : (c * (hemophiliaBasis μ 1 hμ hμη).weight (hemophiliaFixedPt μ))⁻¹ * c =
      ((hemophiliaBasis μ 1 hμ hμη).weight (hemophiliaFixedPt μ))⁻¹ := by field_simp [hc, hw_ne]
  rw [GonosomalBasis.normalizedOp_def, hu, map_smul, smul_eq_mul, smul_smul, hcancel, hw,
    hemophiliaFixedPt_def, hemophiliaNormFixedPt_def, hemophiliaPt_smul, mul_zero, hemophiliaPt_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> field_simp [h1μ, h3μ]

/-- Single-step normalization `V_{μ, 1}(z) = hemophiliaNormFixedPt μ` when `x₁ = 0` and
`x₂ (y₁ + y₂) ≠ 0`. -/
theorem normalizedOp_hemophilia_right_one_of_inl_zero_eq_zero {μ : ℝ} (hμ1 : μ ≠ 1)
    (hμ : μ ≠ 2 ∧ μ ≠ 3) (hμη : μ * 1 ≠ 2 ∧ (1 + μ) * 1 ≠ 4) {z : HemophiliaAlgebra μ 1}
    (hx0 : z (.inl 0) = 0) (hne : z (.inl 1) * (z (.inr 0) + z (.inr 1)) ≠ 0) :
    (hemophiliaBasis μ 1 hμ hμη).normalizedOp z = hemophiliaNormFixedPt μ := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ.1.symm
  have h3μ : 3 - μ ≠ 0 := sub_ne_zero.mpr hμ.2.symm
  refine normalizedOp_eq_normFixedPt_of_gonosomalOp_smul hμ1 hμ hμη
    (c := 2 * (1 - μ) / (3 - μ) ^ 2 * (z (.inl 1) * (z (.inr 0) + z (.inr 1))))
    (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero h1μ) (pow_ne_zero 2 h3μ)) hne) ?_
  rw [gonosomalOp_hemophilia_right_one hμ.1 hμ.2, hx0, hemophiliaFixedPt_def, hemophiliaPt_smul,
    hemophiliaPt_inj]; simp only [mul_zero, zero_add, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [h1μ, h2μ, h3μ]

/-- Normalized trajectory `V_{μ, 1}^[n](z) = hemophiliaNormFixedPt μ` for all `n ≥ 2` whenever
`x₁ + x₂ ≠ 0` and `hemophiliaScaleFactor μ z ≠ 0`. -/
theorem iterate_normalizedOp_hemophilia_right_one {μ : ℝ} (hμ1 : μ ≠ 1) (hμ : μ ≠ 2 ∧ μ ≠ 3)
    (hμη : μ * 1 ≠ 2 ∧ (1 + μ) * 1 ≠ 4) {z : HemophiliaAlgebra μ 1}
    (hxf : z (.inl 0) + z (.inl 1) ≠ 0) (hQ : hemophiliaScaleFactor μ z ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (hemophiliaBasis μ 1 hμ hμη).normalizedOp^[n] z = hemophiliaNormFixedPt μ := by
  let B := hemophiliaBasis μ 1 hμ hμη
  have hy_ne : z (.inr 0) + z (.inr 1) ≠ 0 := fun h0 ↦
    hQ (by rw [hemophiliaScaleFactor_def, h0]; ring)
  have hw1_ne : B.weight (gonosomalOp (K := ℝ) z) ≠ 0 := by
    rw [B.weight_gonosomalOp, femaleWeight_hemophiliaBasis, maleWeight_hemophiliaBasis]
    exact mul_ne_zero hxf hy_ne
  have hV2 : B.normalizedOp^[2] z = hemophiliaNormFixedPt μ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, GonosomalBasis.normalizedOp_def B z,
      B.normalizedOp_smul (inv_ne_zero hw1_ne)]
    exact normalizedOp_eq_normFixedPt_of_gonosomalOp_smul hμ1 hμ hμη hQ
      (gonosomalOp_sq_hemophilia_right_one hμ1 hμ.1 hμ.2 z)
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  have h3μ : 3 - μ ≠ 0 := sub_ne_zero.mpr hμ.2.symm
  have hfix : Function.IsFixedPt B.normalizedOp (hemophiliaNormFixedPt μ) := by
    refine normalizedOp_hemophilia_right_one_of_inl_zero_eq_zero hμ1 hμ hμη
      (by simp [hemophiliaNormFixedPt_def]) ?_
    simp only [hemophiliaNormFixedPt_def, hemophiliaPt_inl, hemophiliaPt_inr, Fin.isValue,
      one_ne_zero, ↓reduceIte]
    rw [show (1 - μ) / (3 - μ) + (1 + μ) / (3 - μ) = 2 / (3 - μ) by ring]
    exact mul_ne_zero (div_ne_zero h1μ h3μ) (div_ne_zero two_ne_zero h3μ)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Function.iterate_add_apply, hV2]
  exact hfix.iterate k

/-- On `ℝ₊^4`, `hemophiliaScaleFactor μ z ≠ 0` suffices for `V_{μ, 1}^[n](z) =
hemophiliaNormFixedPt μ` (`n ≥ 2`). -/
theorem iterate_normalizedOp_hemophilia_right_one_of_mem_nonnegCone {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {z : HemophiliaAlgebra μ 1}
    (hz : z ∈ (hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩).nonnegCone)
    (hQ : hemophiliaScaleFactor μ z ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩).normalizedOp^[n] z =
      hemophiliaNormFixedPt μ := by
  refine iterate_normalizedOp_hemophilia_right_one hμ1.ne _ _ (fun hsum ↦ ?_) hQ hn
  have hx0 : 0 ≤ z (.inl 0) := by simpa using hz.1 0
  have hx1 : 0 ≤ z (.inl 1) := by simpa using hz.1 1
  exact hQ (by rw [hemophiliaScaleFactor_def, show z (.inl 0) = 0 by linarith,
    show z (.inl 1) = 0 by linarith]; simp)

/-- On `S^{2, 2}` (`0 ≤ μ < 1`), `V_{μ, 1}^[n](z) = hemophiliaNormFixedPt μ` for all `n ≥ 2`. -/
theorem iterate_normalizedOp_hemophilia_right_one_of_mem_interiorSimplex {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {z : HemophiliaAlgebra μ 1}
    (hz : z ∈ (hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩).interiorSimplex)
    {n : ℕ} (hn : 2 ≤ n) :
    (hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩).normalizedOp^[n] z =
      hemophiliaNormFixedPt μ := by
  obtain ⟨hf_pos, hm_pos, _⟩ :=
    (hemophiliaRateBasis μ 1 ⟨hμ0, hμ1.le⟩ ⟨zero_le_one, le_rfl⟩).weights_pos_of_mem_interiorSimplex
      hz
  rw [femaleWeight_hemophiliaBasis] at hf_pos; rw [maleWeight_hemophiliaBasis] at hm_pos
  have hx0_nn : 0 ≤ z (.inl 0) := by simpa using hz.1.1.1 0
  have hx1_nn : 0 ≤ z (.inl 1) := by simpa using hz.1.1.1 1
  have h2μ : 0 < 2 - μ := by linarith
  have h3μ : 0 < 3 - μ := by linarith
  have h1μ : 0 < 1 - μ := by linarith
  have hf1_pos : 0 < z (.inl 0) / (2 - μ) + z (.inl 1) / (3 - μ) :=
    lt_of_lt_of_le (div_pos hf_pos h3μ) (by
      rw [add_div]; exact add_le_add (div_le_div_of_nonneg_left hx0_nn h2μ (by linarith)) le_rfl)
  have hf2_pos : 0 < z (.inl 0) / (2 - μ) + 2 * z (.inl 1) / (3 - μ) := by
    linarith [div_nonneg hx1_nn h3μ.le,
      show 2 * z (.inl 1) / (3 - μ) = z (.inl 1) / (3 - μ) + z (.inl 1) / (3 - μ) by ring]
  exact iterate_normalizedOp_hemophilia_right_one_of_mem_nonnegCone hμ0 hμ1 hz.1.1
    (by rw [hemophiliaScaleFactor_def]; positivity) hn

/-! ### 4. Quadratic Lyapunov function and super-exponential convergence on `[0, 1]²` -/

/-- Quadratic Lyapunov function `F(z) = (x₁ + x₂)(y₁ + y₂)` on `HemophiliaAlgebra μ η`. -/
def hemophiliaLyapunov (μ η : ℝ) (z : HemophiliaAlgebra μ η) : ℝ :=
  (z (.inl 0) + z (.inl 1)) * (z (.inr 0) + z (.inr 1))

theorem hemophiliaLyapunov_def (μ η : ℝ) (z : HemophiliaAlgebra μ η) :
    hemophiliaLyapunov μ η z = (z (.inl 0) + z (.inl 1)) * (z (.inr 0) + z (.inr 1)) := rfl
theorem hemophiliaLyapunov_eq_weights (μ η : ℝ) (hμ : μ ≠ 2 ∧ μ ≠ 3)
    (hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4) (z : HemophiliaAlgebra μ η) : hemophiliaLyapunov μ η z =
      (hemophiliaBasis μ η hμ hμη).femaleWeight z * (hemophiliaBasis μ η hμ hμη).maleWeight z := by
  rw [hemophiliaLyapunov_def, femaleWeight_hemophiliaBasis, maleWeight_hemophiliaBasis]
theorem hemophiliaLyapunov_eq_weight_gonosomalOp (μ η : ℝ) (hμ : μ ≠ 2 ∧ μ ≠ 3)
    (hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4) (z : HemophiliaAlgebra μ η) :
    hemophiliaLyapunov μ η z = (hemophiliaBasis μ η hμ hμη).weight (gonosomalOp (K := ℝ) z) := by
  rw [hemophiliaLyapunov_eq_weights μ η hμ hμη, (hemophiliaBasis μ η hμ hμη).weight_gonosomalOp]

/-- One-step Lyapunov identity `F(W(z)) = (y₁' + y₂') F(z) - (y₁' + y₂')²`. -/
theorem hemophiliaLyapunov_gonosomalOp (μ η : ℝ) (hμ : μ ≠ 2 ∧ μ ≠ 3)
    (hμη : μ * η ≠ 2 ∧ (1 + μ) * η ≠ 4) (z : HemophiliaAlgebra μ η) :
    hemophiliaLyapunov μ η (gonosomalOp (K := ℝ) z) =
      (hemophiliaBasis μ η hμ hμη).maleWeight (gonosomalOp (K := ℝ) z) *
        hemophiliaLyapunov μ η z -
      ((hemophiliaBasis μ η hμ hμη).maleWeight (gonosomalOp (K := ℝ) z)) ^ 2 := by
  let B := hemophiliaBasis μ η hμ hμη
  rw [hemophiliaLyapunov_eq_weights μ η hμ hμη (gonosomalOp (K := ℝ) z),
    hemophiliaLyapunov_eq_weight_gonosomalOp μ η hμ hμη z]
  change B.femaleWeight (gonosomalOp (K := ℝ) z) * B.maleWeight (gonosomalOp (K := ℝ) z) =
    B.maleWeight (gonosomalOp (K := ℝ) z) * B.weight (gonosomalOp (K := ℝ) z) -
      (B.maleWeight (gonosomalOp (K := ℝ) z)) ^ 2
  rw [B.weight_eq_add]; ring

/-- Monotonicity (`Antitone`) of `n ↦ F(W^[n](z))` along trajectories starting in `S^3`. -/
theorem antitone_hemophiliaLyapunov_iterate {μ η : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1)
    {z : HemophiliaAlgebra μ η} (hz : z ∈ (hemophiliaRateBasis μ η hμ hη).simplex) :
    Antitone (fun n : ℕ ↦ hemophiliaLyapunov μ η ((gonosomalOp (K := ℝ))^[n] z)) := by
  have hant := (isStochastic_hemophiliaRateBasis hμ hη).antitone_weight_iterate hz.1
    (by linarith [hz.2])
  intro a b hab; dsimp only
  rw [hemophiliaLyapunov_eq_weight_gonosomalOp _ _ _ _,
    hemophiliaLyapunov_eq_weight_gonosomalOp _ _ _ _,
    ← Function.iterate_succ_apply' (gonosomalOp (K := ℝ)) a z,
    ← Function.iterate_succ_apply' (gonosomalOp (K := ℝ)) b z]
  exact hant (Nat.add_le_add_right hab 1)

private lemma mul_le_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ (a + b) ^ 2 := by
  nlinarith

/-- Doubly-exponential Lyapunov decay `F(W^[n](z)) ≤ (1 / 4) ^ (2 ^ n)` on the simplex `S^3`. -/
theorem hemophiliaLyapunov_iterate_le {μ η : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1)
    {z : HemophiliaAlgebra μ η} (hz : z ∈ (hemophiliaRateBasis μ η hμ hη).simplex) (n : ℕ) :
    hemophiliaLyapunov μ η ((gonosomalOp (K := ℝ))^[n] z) ≤ (1 / 4 : ℝ) ^ (2 ^ n) := by
  let B := hemophiliaRateBasis μ η hμ hη
  have hB := isStochastic_hemophiliaRateBasis hμ hη
  induction n with
  | zero =>
    rw [pow_zero, pow_one, Function.iterate_zero_apply,
      hemophiliaLyapunov_eq_weight_gonosomalOp _ _ _ _]
    exact B.weight_gonosomalOp_le_quarter_of_mem_simplex hz
  | succ n ih =>
    have hnn := hB.iterate_mem_nonnegCone hz.1 (n + 1)
    have hw_eq : B.weight ((gonosomalOp (K := ℝ))^[n + 1] z) =
        hemophiliaLyapunov μ η ((gonosomalOp (K := ℝ))^[n] z) := by
      rw [Function.iterate_succ_apply', hemophiliaLyapunov_eq_weight_gonosomalOp]
    have hstep : hemophiliaLyapunov μ η ((gonosomalOp (K := ℝ))^[n + 1] z) ≤
        (hemophiliaLyapunov μ η ((gonosomalOp (K := ℝ))^[n] z)) ^ 2 := by
      rw [hemophiliaLyapunov_eq_weights _ _ _ _, ← hw_eq, B.weight_eq_add]
      exact mul_le_add_sq (B.femaleWeight_nonneg hnn) (B.maleWeight_nonneg hnn)
    rw [pow_succ, pow_mul]
    exact le_trans hstep (pow_le_pow_left₀ (hw_eq ▸ B.weight_nonneg hnn) ih 2)

/-- Coordinatewise bounds `0 ≤ z_idx^{(n + 1)} ≤ F(z^{(n)})` for simplex trajectories. -/
theorem coord_iterate_succ_bounds_hemophiliaLyapunov {μ η : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (hη : 0 ≤ η ∧ η ≤ 1) {z : HemophiliaAlgebra μ η}
    (hz : z ∈ (hemophiliaRateBasis μ η hμ hη).simplex) (n : ℕ) (idx : Fin 2 ⊕ Fin 2) :
    0 ≤ (gonosomalOp (K := ℝ))^[n + 1] z idx ∧
      (gonosomalOp (K := ℝ))^[n + 1] z idx ≤
        hemophiliaLyapunov μ η ((gonosomalOp (K := ℝ))^[n] z) := by
  have hnn := (isStochastic_hemophiliaRateBasis hμ hη).iterate_mem_nonnegCone hz.1 (n + 1)
  let u := (gonosomalOp (K := ℝ))^[n + 1] z
  have ⟨hx0, hx1, hy0, hy1⟩ : 0 ≤ u (.inl 0) ∧ 0 ≤ u (.inl 1) ∧ 0 ≤ u (.inr 0) ∧ 0 ≤ u (.inr 1) :=
    ⟨by simpa [u] using hnn.1 0, by simpa [u] using hnn.1 1,
      by simpa [u] using hnn.2 0, by simpa [u] using hnn.2 1⟩
  have hsum : hemophiliaLyapunov μ η ((gonosomalOp (K := ℝ))^[n] z) =
      (u (.inl 0) + u (.inl 1)) + (u (.inr 0) + u (.inr 1)) := by
    rw [hemophiliaLyapunov_eq_weight_gonosomalOp _ _ ⟨by linarith, by linarith⟩
      ⟨by nlinarith, by nlinarith⟩, ← Function.iterate_succ_apply' (gonosomalOp (K := ℝ)) n z]
    exact weight_hemophiliaBasis u
  change 0 ≤ u idx ∧ u idx ≤ hemophiliaLyapunov μ η ((gonosomalOp (K := ℝ))^[n] z)
  rcases idx with i | p
  · exact (forall_fin_two (P := fun i ↦ 0 ≤ u (.inl i) ∧ u (.inl i) ≤ _)).mpr
      ⟨⟨hx0, by linarith⟩, ⟨hx1, by linarith⟩⟩ i
  · exact (forall_fin_two (P := fun p ↦ 0 ≤ u (.inr p) ∧ u (.inr p) ≤ _)).mpr
      ⟨⟨hy0, by linarith⟩, ⟨hy1, by linarith⟩⟩ p

/-- Super-exponential `ℓ¹` decay `‖W^[n + 1](z)‖₁ ≤ (1 / 4) ^ (2 ^ n)` on the simplex. -/
theorem l1Norm_iterate_succ_le_two_pow {μ η : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1)
    {z : HemophiliaAlgebra μ η} (hz : z ∈ (hemophiliaRateBasis μ η hμ hη).simplex) (n : ℕ) :
    (hemophiliaRateBasis μ η hμ hη).l1Norm ((gonosomalOp (K := ℝ))^[n + 1] z) ≤
      (1 / 4 : ℝ) ^ (2 ^ n) := by
  rw [(hemophiliaRateBasis μ η hμ hη).l1Norm_eq_weight_of_mem_nonnegCone
    ((isStochastic_hemophiliaRateBasis hμ hη).iterate_mem_nonnegCone hz.1 (n + 1)),
    Function.iterate_succ_apply', ← hemophiliaLyapunov_eq_weight_gonosomalOp]
  exact hemophiliaLyapunov_iterate_le hμ hη hz n

/-- Exponential `ℓ¹` decay `‖W^[n](z)‖₁ ≤ (1 / 4) ^ n` for all `n ≥ 1` on the simplex. -/
theorem l1Norm_iterate_le_pow {μ η : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1)
    {z : HemophiliaAlgebra μ η} (hz : z ∈ (hemophiliaRateBasis μ η hμ hη).simplex)
    {n : ℕ} (hn : 1 ≤ n) :
    (hemophiliaRateBasis μ η hμ hη).l1Norm ((gonosomalOp (K := ℝ))^[n] z) ≤ (1 / 4 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hexp : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ j ih => have := Nat.one_le_pow j 2 (by omega); rw [pow_succ]; omega
  exact le_trans (l1Norm_iterate_succ_le_two_pow hμ hη hz k)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp)

/-- For `0 ≤ μ, η ≤ 1`, every simplex trajectory of `W_{μ, η}` converges to `0`, and `0` is
exponentially stable on `S^{2, 2}`. -/
theorem tendsto_gonosomalOp_hemophilia_zero {μ η : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∀ z ∈ (hemophiliaRateBasis μ η hμ hη).simplex,
        Filter.Tendsto (fun n ↦ (gonosomalOp (K := ℝ))^[n] z) Filter.atTop (nhds 0)) ∧
      (hemophiliaRateBasis μ η hμ hη).IsExponentiallyStableOn (gonosomalOp (K := ℝ))
        (hemophiliaRateBasis μ η hμ hη).interiorSimplex 0 := by
  have hB := isStochastic_hemophiliaRateBasis hμ hη
  refine ⟨fun z hz ↦ hB.tendsto_gonosomalOp_zero_of_weight_lt_four hz.1 (by linarith [hz.2]), ?_⟩
  rw [GonosomalBasis.isExponentiallyStableOn_def]; intro _
  refine ⟨2, by norm_num, 1, zero_lt_one, 1 / 4, by norm_num, by norm_num,
    fun z hz _ t _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · rw [sub_zero, sub_zero,
      (hemophiliaRateBasis μ η hμ hη).l1Norm_eq_weight_of_mem_nonnegCone hz.1.1, hz.1.2,
      mul_one, one_mul]
    exact l1Norm_iterate_le_pow hμ hη hz.1 ht_pos

end Papers.arxiv_2304_01540

end
