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
# Type-`(1, 1)` Dominant-Lethal Gonosomal Dynamics and Transverse Section Witness

Formalization of Section 5.1 (lines 1095–1183, Propositions 15–16, Remark 3, and the mutation-rate
application) of U. A. Rozikov, S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and
associated discrete-time dynamical systems* (`arXiv:2304.01540v1`), plus a concrete transverse
projective section witnessing Theorem 2(a)–(d).

## Main declarations

- `Papers.arxiv_2304_01540.DominantLethalAlgebra`, `dominantLethalBasis`, `dominantLethalPt`,
  `isStochastic_dominantLethalBasis_iff`: type-`(1, 1)` model, basis, and `0 ≤ γ ∧ γ ≤ 1`.
- `Papers.arxiv_2304_01540.fixedPoints_dominantLethal_of_eq_zero_or_one`,
  `fixedPoints_dominantLethal_of_ne_zero_ne_one`: Proposition 15.
- `Papers.arxiv_2304_01540.iterate_gonosomalOp_dominantLethalPt`,
  `tendsto_gonosomalOp_dominantLethalPt_zero`, `tendsto_gonosomalOp_dominantLethalPt_fixedPt`,
  `tendsto_l1Norm_gonosomalOp_dominantLethalPt_atTop`,
  `iterate_normalizedOp_dominantLethalPt_of_ne_zero`,
  `iterate_normalizedOp_dominantLethal_of_mem_interiorSimplex`: Proposition 16 (with step exponent
  `2^{t - 1}` for `t ≥ 1` on `iterate_gonosomalOp_dominantLethalPt` and domain `S^{1, 1}` or
  `x₀ ≠ 0 ∧ y₀ ≠ 0` on `V^t`).
- `Papers.arxiv_2304_01540.remark3_dominantLethal_converse_fails`, `dominantLethalSection`,
  `isProjectiveSectionThrough_dominantLethalSection`, `theorem2_witness_dominantLethal`: Remark 3
  and Theorem 2(a)–(d) witness.
- `Papers.arxiv_2304_01540.mutationRateGamma`, `gametogenesis_survival_frequencies`,
  `iterate_normalizedOp_mutationRateGamma`, `mutationRateGamma_le_maleFreq`,
  `mutationRateGamma_lt_maleFreq`: Section 5.1 mutation-rate application (`η < 1` for interior
  simplex membership `0 < γ < 1`).

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`), lines 1095–1183:
  - Proposition 15 (lines 1106–1131), Proposition 16 (, lines 1132–1160),
    Remark 3 (lines 1161–1167), and Application (lines 1169–1182).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Type-`(1, 1)` dominant-lethal algebra, basis, coordinates, and stochasticity -/

/-- Female structure constant `γ_{1,1,1} = γ` of the type-`(1, 1)` dominant-lethal algebra. -/
def dominantLethalFemaleConst (γ : ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ γ

/-- Male structure constant `γ̃_{1,1,1} = 1 - γ` of the type-`(1, 1)` dominant-lethal algebra. -/
def dominantLethalMaleConst (γ : ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1 - γ

theorem dominantLethalFemaleConst_def (γ : ℝ) : dominantLethalFemaleConst γ = fun _ _ _ ↦ γ := rfl
theorem dominantLethalMaleConst_def (γ : ℝ) : dominantLethalMaleConst γ = fun _ _ _ ↦ 1 - γ := rfl

@[simp] theorem dominantLethalFemaleConst_apply (γ : ℝ) (i p k : Fin 1) :
    dominantLethalFemaleConst γ i p k = γ := rfl

@[simp] theorem dominantLethalMaleConst_apply (γ : ℝ) (i p r : Fin 1) :
    dominantLethalMaleConst γ i p r = 1 - γ := rfl

/-- Canonical coordinate `ℝ`-algebra model `ℝ⟨e, ẽ⟩` with `e * ẽ = γ e + (1 - γ) ẽ`. -/
abbrev DominantLethalAlgebra (γ : ℝ) : Type :=
  GonosomalModel (dominantLethalFemaleConst γ) (dominantLethalMaleConst γ)

theorem dominantLethal_sum (γ : ℝ) (i p : Fin 1) :
    (∑ k : Fin 1, dominantLethalFemaleConst γ i p k) +
      (∑ r : Fin 1, dominantLethalMaleConst γ i p r) = 1 := by simp

/-- Canonical gonosomal basis `(e, ẽ)` of type `(1, 1)` on `DominantLethalAlgebra γ`. -/
noncomputable def dominantLethalBasis (γ : ℝ) : GonosomalBasis ℝ (DominantLethalAlgebra γ) 1 1 :=
  GonosomalModel.gonosomalBasis (dominantLethalFemaleConst γ) (dominantLethalMaleConst γ)
    Nat.one_pos Nat.one_pos (dominantLethal_sum γ)

theorem dominantLethalBasis_def (γ : ℝ) :
    dominantLethalBasis γ =
      GonosomalModel.gonosomalBasis (dominantLethalFemaleConst γ) (dominantLethalMaleConst γ)
        Nat.one_pos Nat.one_pos (dominantLethal_sum γ) := rfl

theorem isGonosomalAlgebra_dominantLethal (γ : ℝ) :
    IsGonosomalAlgebra ℝ (DominantLethalAlgebra γ) 1 1 := ⟨dominantLethalBasis γ⟩

/-- Pair constructor `x e + y ẽ` in `DominantLethalAlgebra γ`. -/
def dominantLethalPt (γ x y : ℝ) : DominantLethalAlgebra γ :=
  GonosomalModel.ofPair (dominantLethalFemaleConst γ) (dominantLethalMaleConst γ)
    (fun _ ↦ x) (fun _ ↦ y)

theorem dominantLethalPt_def (γ x y : ℝ) :
    dominantLethalPt γ x y =
      GonosomalModel.ofPair (dominantLethalFemaleConst γ) (dominantLethalMaleConst γ)
        (fun _ ↦ x) (fun _ ↦ y) := rfl

@[simp] theorem dominantLethalPt_inl (γ x y : ℝ) (i : Fin 1) :
    dominantLethalPt γ x y (.inl i) = x := by rw [dominantLethalPt_def, GonosomalModel.ofPair_inl]

@[simp] theorem dominantLethalPt_inr (γ x y : ℝ) (p : Fin 1) :
    dominantLethalPt γ x y (.inr p) = y := by rw [dominantLethalPt_def, GonosomalModel.ofPair_inr]

theorem dominantLethal_eq_pt (γ : ℝ) (z : DominantLethalAlgebra γ) :
    z = dominantLethalPt γ (z (.inl 0)) (z (.inr 0)) := by
  ext (i | p)
  · rw [Subsingleton.elim i 0, dominantLethalPt_inl]
  · rw [Subsingleton.elim p 0, dominantLethalPt_inr]

theorem dominantLethal_ext {γ : ℝ} {u v : DominantLethalAlgebra γ}
    (hx : u (.inl 0) = v (.inl 0)) (hy : u (.inr 0) = v (.inr 0)) : u = v := by
  rw [dominantLethal_eq_pt γ u, dominantLethal_eq_pt γ v, hx, hy]

@[simp] theorem dominantLethalPt_zero (γ : ℝ) : dominantLethalPt γ 0 0 = 0 :=
  dominantLethal_ext (by simp) (by simp)

theorem dominantLethalPt_smul (γ c x y : ℝ) :
    c • dominantLethalPt γ x y = dominantLethalPt γ (c * x) (c * y) :=
  dominantLethal_ext (by simp) (by simp)

@[simp] theorem dominantLethalPt_inj (γ x₁ y₁ x₂ y₂ : ℝ) :
    dominantLethalPt γ x₁ y₁ = dominantLethalPt γ x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  · simpa using congrArg (fun z : DominantLethalAlgebra γ ↦ z (.inl 0)) h
  · simpa using congrArg (fun z : DominantLethalAlgebra γ ↦ z (.inr 0)) h

@[simp] theorem femaleCoord_dominantLethalBasis (γ : ℝ) (z : DominantLethalAlgebra γ) (i : Fin 1) :
    (dominantLethalBasis γ).femaleCoord z i = z (.inl 0) := by
  rw [dominantLethalBasis_def, GonosomalModel.femaleCoord_gonosomalBasis, Subsingleton.elim i 0]

@[simp] theorem maleCoord_dominantLethalBasis (γ : ℝ) (z : DominantLethalAlgebra γ) (p : Fin 1) :
    (dominantLethalBasis γ).maleCoord z p = z (.inr 0) := by
  rw [dominantLethalBasis_def, GonosomalModel.maleCoord_gonosomalBasis, Subsingleton.elim p 0]

@[simp] theorem femaleConst_dominantLethalBasis (γ : ℝ) (i p k : Fin 1) :
    (dominantLethalBasis γ).femaleConst i p k = γ := by
  rw [dominantLethalBasis_def, GonosomalModel.femaleConst_gonosomalBasis,
    dominantLethalFemaleConst_apply]

@[simp] theorem maleConst_dominantLethalBasis (γ : ℝ) (i p r : Fin 1) :
    (dominantLethalBasis γ).maleConst i p r = 1 - γ := by
  rw [dominantLethalBasis_def, GonosomalModel.maleConst_gonosomalBasis,
    dominantLethalMaleConst_apply]

@[simp] theorem femaleWeight_dominantLethalBasis (γ : ℝ) (z : DominantLethalAlgebra γ) :
    (dominantLethalBasis γ).femaleWeight z = z (.inl 0) := by
  simp [GonosomalBasis.femaleWeight_apply]

@[simp] theorem maleWeight_dominantLethalBasis (γ : ℝ) (z : DominantLethalAlgebra γ) :
    (dominantLethalBasis γ).maleWeight z = z (.inr 0) := by
  simp [GonosomalBasis.maleWeight_apply]

@[simp] theorem weight_dominantLethalBasis (γ : ℝ) (z : DominantLethalAlgebra γ) :
    (dominantLethalBasis γ).weight z = z (.inl 0) + z (.inr 0) := by
  simp [GonosomalBasis.weight_apply]

@[simp] theorem l1Norm_dominantLethalBasis (γ : ℝ) (z : DominantLethalAlgebra γ) :
    (dominantLethalBasis γ).l1Norm z = |z (.inl 0)| + |z (.inr 0)| := by
  simp [GonosomalBasis.l1Norm_def]

theorem mem_nonnegCone_dominantLethalBasis_iff {γ : ℝ} {z : DominantLethalAlgebra γ} :
    z ∈ (dominantLethalBasis γ).nonnegCone ↔ 0 ≤ z (.inl 0) ∧ 0 ≤ z (.inr 0) := by
  simp [GonosomalBasis.mem_nonnegCone_iff]

theorem mem_interiorSimplex_dominantLethalBasis_iff {γ : ℝ} {z : DominantLethalAlgebra γ} :
    z ∈ (dominantLethalBasis γ).interiorSimplex ↔
      0 < z (.inl 0) ∧ 0 < z (.inr 0) ∧ z (.inl 0) + z (.inr 0) = 1 := by
  rw [GonosomalBasis.mem_interiorSimplex_iff, GonosomalBasis.mem_simplex_iff,
    mem_nonnegCone_dominantLethalBasis_iff, weight_dominantLethalBasis,
    GonosomalBasis.mem_extinctionSet_iff]
  simp only [Fin.forall_fin_one, femaleCoord_dominantLethalBasis, maleCoord_dominantLethalBasis]
  refine ⟨fun ⟨⟨⟨hx, hy⟩, hsum⟩, hne⟩ ↦ ?_, fun ⟨hx, hy, hsum⟩ ↦ ⟨⟨⟨hx.le, hy.le⟩, hsum⟩, ?_⟩⟩
  · push Not at hne
    exact ⟨lt_of_le_of_ne hx hne.1.symm, lt_of_le_of_ne hy hne.2.symm, hsum⟩
  · rintro (h0 | h0) <;> linarith

/-- Stochasticity characterization `0 ≤ γ ∧ γ ≤ 1` for `dominantLethalBasis γ`. -/
@[simp] theorem isStochastic_dominantLethalBasis_iff (γ : ℝ) :
    (dominantLethalBasis γ).IsStochastic ↔ 0 ≤ γ ∧ γ ≤ 1 := by
  rw [GonosomalBasis.isStochastic_def]
  simp only [Fin.forall_fin_one, femaleConst_dominantLethalBasis, maleConst_dominantLethalBasis]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩⟩

@[simp] theorem gonosomalOp_dominantLethal_inl (γ : ℝ) (z : DominantLethalAlgebra γ) (i : Fin 1) :
    gonosomalOp (K := ℝ) z (.inl i) = γ * z (.inl 0) * z (.inr 0) := by
  have h := (dominantLethalBasis γ).femaleCoord_gonosomalOp z i
  simp only [femaleCoord_dominantLethalBasis, maleCoord_dominantLethalBasis,
    femaleConst_dominantLethalBasis, Fin.sum_univ_one] at h
  rw [Subsingleton.elim i 0]; linarith

@[simp] theorem gonosomalOp_dominantLethal_inr (γ : ℝ) (z : DominantLethalAlgebra γ) (p : Fin 1) :
    gonosomalOp (K := ℝ) z (.inr p) = (1 - γ) * z (.inl 0) * z (.inr 0) := by
  have h := (dominantLethalBasis γ).maleCoord_gonosomalOp z p
  simp only [femaleCoord_dominantLethalBasis, maleCoord_dominantLethalBasis,
    maleConst_dominantLethalBasis, Fin.sum_univ_one] at h
  rw [Subsingleton.elim p 0]; linarith

@[simp] theorem gonosomalOp_dominantLethalPt (γ x y : ℝ) :
    gonosomalOp (K := ℝ) (dominantLethalPt γ x y) =
      dominantLethalPt γ (γ * x * y) ((1 - γ) * x * y) :=
  dominantLethal_ext (by simp) (by simp)

@[simp] theorem normalizedOp_dominantLethal_inl (γ : ℝ) (z : DominantLethalAlgebra γ) (i : Fin 1) :
    (dominantLethalBasis γ).normalizedOp z (.inl i) =
      (γ * (z (.inl 0) * z (.inr 0))) / (z (.inl 0) * z (.inr 0)) := by
  simpa [Subsingleton.elim i 0] using (dominantLethalBasis γ).femaleCoord_normalizedOp z i

@[simp] theorem normalizedOp_dominantLethal_inr (γ : ℝ) (z : DominantLethalAlgebra γ) (p : Fin 1) :
    (dominantLethalBasis γ).normalizedOp z (.inr p) =
      ((1 - γ) * (z (.inl 0) * z (.inr 0))) / (z (.inl 0) * z (.inr 0)) := by
  simpa [Subsingleton.elim p 0] using (dominantLethalBasis γ).maleCoord_normalizedOp z p

theorem normalizedOp_dominantLethal_of_ne_zero (γ : ℝ) {z : DominantLethalAlgebra γ}
    (hx : z (.inl 0) ≠ 0) (hy : z (.inr 0) ≠ 0) :
    (dominantLethalBasis γ).normalizedOp z = dominantLethalPt γ γ (1 - γ) := by
  have hxy : z (.inl 0) * z (.inr 0) ≠ 0 := mul_ne_zero hx hy
  exact dominantLethal_ext
    (by rw [normalizedOp_dominantLethal_inl, dominantLethalPt_inl, mul_div_cancel_right₀ _ hxy])
    (by rw [normalizedOp_dominantLethal_inr, dominantLethalPt_inr, mul_div_cancel_right₀ _ hxy])

theorem normalizedOp_dominantLethalPt_of_ne_zero (γ : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (dominantLethalBasis γ).normalizedOp (dominantLethalPt γ x y) = dominantLethalPt γ γ (1 - γ) :=
  normalizedOp_dominantLethal_of_ne_zero γ (by simpa using hx) (by simpa using hy)

/-! ### 2. Proposition 15: Fixed points of `gonosomalOp` -/

theorem isFixedPt_dominantLethalPt_iff {γ x y : ℝ} :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) (dominantLethalPt γ x y) ↔
      γ * x * y = x ∧ (1 - γ) * x * y = y := by
  change gonosomalOp (K := ℝ) (dominantLethalPt γ x y) = dominantLethalPt γ x y ↔ _
  rw [gonosomalOp_dominantLethalPt, dominantLethalPt_inj]

theorem isFixedPt_dominantLethal_nonzero {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) (dominantLethalPt γ (1 / (1 - γ)) (1 / γ)) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  exact isFixedPt_dominantLethalPt_iff.mpr ⟨by field_simp [hγ0, h1γ], by field_simp [hγ0, h1γ]⟩

/-- When `γ = 0 ∨ γ = 1`, the zero vector is the unique fixed point of `gonosomalOp` on
`DominantLethalAlgebra γ`. -/
theorem fixedPoints_dominantLethal_of_eq_zero_or_one {γ : ℝ} (hγ : γ = 0 ∨ γ = 1) :
    Function.fixedPoints (gonosomalOp (K := ℝ) (A := DominantLethalAlgebra γ)) = {0} := by
  ext z
  simp only [Function.mem_fixedPoints, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; exact gonosomalOp_zero⟩
  rw [dominantLethal_eq_pt γ z] at hz ⊢
  rw [isFixedPt_dominantLethalPt_iff] at hz
  rcases hγ with rfl | rfl
  · have hx : z (.inl 0) = 0 := by linarith [hz.1]
    rw [hx, show z (.inr 0) = 0 by rw [hx] at hz; linarith [hz.2], dominantLethalPt_zero]
  · have hy : z (.inr 0) = 0 := by linarith [hz.2]
    rw [show z (.inl 0) = 0 by rw [hy] at hz; linarith [hz.1], hy, dominantLethalPt_zero]

/-- When `γ ≠ 0` and `γ ≠ 1`, the fixed-point set of `gonosomalOp` on `DominantLethalAlgebra γ`
consists of `0` and `(1 / (1 - γ), 1 / γ)`. -/
theorem fixedPoints_dominantLethal_of_ne_zero_ne_one {γ : ℝ} (hγ : γ ≠ 0 ∧ γ ≠ 1) :
    Function.fixedPoints (gonosomalOp (K := ℝ) (A := DominantLethalAlgebra γ)) =
      {0, dominantLethalPt γ (1 / (1 - γ)) (1 / γ)} := by
  rcases hγ with ⟨hγ0, hγ1⟩
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  ext z
  simp only [Function.mem_fixedPoints, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ gonosomalOp_zero)
    (fun h1 ↦ h1 ▸ isFixedPt_dominantLethal_nonzero hγ0 hγ1)⟩
  rw [dominantLethal_eq_pt γ z] at hz ⊢
  rw [isFixedPt_dominantLethalPt_iff] at hz
  by_cases hx : z (.inl 0) = 0
  · exact Or.inl (by rw [hx, show z (.inr 0) = 0 by rw [hx] at hz; linarith [hz.2]]; simp)
  · right
    have hy0 : (γ * z (.inr 0) - 1) * z (.inl 0) = 0 := by linarith [hz.1]
    have hy_eq : γ * z (.inr 0) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_right hx)
    have hy : z (.inr 0) = 1 / γ := by field_simp [hγ0]; linarith
    have hy_ne : z (.inr 0) ≠ 0 := by rw [hy]; exact one_div_ne_zero hγ0
    have hx0 : ((1 - γ) * z (.inl 0) - 1) * z (.inr 0) = 0 := by linarith [hz.2]
    have hx_eq : (1 - γ) * z (.inl 0) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_right hy_ne)
    have hx_val : z (.inl 0) = 1 / (1 - γ) := by field_simp [h1γ]; linarith
    rw [hx_val, hy]

/-! ### 3. Closed-form iterates and asymptotic behavior -/

/-- Exact iterate formula for `gonosomalOp` on `DominantLethalAlgebra γ` (`t ≥ 1`). -/
theorem iterate_gonosomalOp_dominantLethalPt {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1)
    (x₀ y₀ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (gonosomalOp (K := ℝ))^[t] (dominantLethalPt γ x₀ y₀) =
      dominantLethalPt γ ((1 / (1 - γ)) * (γ * (1 - γ) * x₀ * y₀) ^ (2 ^ (t - 1)))
        ((1 / γ) * (γ * (1 - γ) * x₀ * y₀) ^ (2 ^ (t - 1))) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hstep1 : gonosomalOp (K := ℝ) (dominantLethalPt γ x₀ y₀) =
      (γ * (1 - γ) * x₀ * y₀) • dominantLethalPt γ (1 / (1 - γ)) (1 / γ) := by
    rw [gonosomalOp_dominantLethalPt, dominantLethalPt_smul, dominantLethalPt_inj]
    exact ⟨by field_simp [h1γ], by field_simp [hγ0]⟩
  rw [Nat.add_sub_cancel, Function.iterate_succ_apply, hstep1,
    gonosomalOp_iterate_smul_of_isFixedPt (isFixedPt_dominantLethal_nonzero hγ0 hγ1),
    dominantLethalPt_smul]
  congr 1 <;> ring

private lemma tendsto_pow_two_pow_zero {c : ℝ} (hc : |c| < 1) :
    Filter.Tendsto (fun k : ℕ ↦ c ^ (2 ^ k)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have habs : (fun k : ℕ ↦ ‖c ^ (2 ^ k)‖) = fun k : ℕ ↦ |c| ^ (2 ^ k) :=
    funext fun _ ↦ by simp [Real.norm_eq_abs]
  rw [habs]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg c) hc).comp
    (Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id)

/-- Subcritical convergence: when `|x₀ * y₀| < 1 / (γ * (1 - γ))`, `W^[t](x₀, y₀) → 0`. -/
theorem tendsto_gonosomalOp_dominantLethalPt_zero {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x₀ y₀ : ℝ} (hxy : |x₀ * y₀| < 1 / (γ * (1 - γ))) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] (dominantLethalPt γ x₀ y₀))
      Filter.atTop (nhds 0) := by
  have hb_pos : 0 < γ * (1 - γ) := mul_pos hγ0 (sub_pos.mpr hγ1)
  let c := γ * (1 - γ) * x₀ * y₀
  have hc_lt : |c| < 1 := by
    have heq : |c| = γ * (1 - γ) * |x₀ * y₀| := by
      dsimp [c]; rw [mul_assoc (γ * (1 - γ)) x₀ y₀, abs_mul, abs_of_pos hb_pos]
    rw [heq]; exact (lt_div_iff₀' hb_pos).mp (by simpa [one_div] using hxy)
  let zStar := dominantLethalPt γ (1 / (1 - γ)) (1 / γ)
  have hshift : (fun k : ℕ ↦ (gonosomalOp (K := ℝ))^[k + 1] (dominantLethalPt γ x₀ y₀)) =
      fun k : ℕ ↦ (c ^ (2 ^ k)) • zStar := funext fun k ↦ by
    rw [iterate_gonosomalOp_dominantLethalPt hγ0.ne' hγ1.ne x₀ y₀ (by omega),
      Nat.add_sub_cancel, dominantLethalPt_smul]
    dsimp [c, zStar]; congr 1 <;> ring
  refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
  rw [hshift]; simpa using (tendsto_pow_two_pow_zero hc_lt).smul_const zStar

/-- Critical stationarity from step `t = 2` when `|x₀ * y₀| = 1 / (γ * (1 - γ))`. -/
theorem iterate_gonosomalOp_dominantLethalPt_eq_of_abs_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x₀ y₀ : ℝ} (hxy : |x₀ * y₀| = 1 / (γ * (1 - γ))) {t : ℕ} (ht : 2 ≤ t) :
    (gonosomalOp (K := ℝ))^[t] (dominantLethalPt γ x₀ y₀) =
      dominantLethalPt γ (1 / (1 - γ)) (1 / γ) := by
  have hb_pos : 0 < γ * (1 - γ) := mul_pos hγ0 (sub_pos.mpr hγ1)
  let c := γ * (1 - γ) * x₀ * y₀
  have hc_sq : c ^ 2 = 1 := by
    have hc_abs : |c| = 1 := by
      dsimp [c]; rw [mul_assoc (γ * (1 - γ)) x₀ y₀, abs_mul, abs_of_pos hb_pos, hxy]
      field_simp [hb_pos.ne']
    rw [← sq_abs, hc_abs, one_pow]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [iterate_gonosomalOp_dominantLethalPt hγ0.ne' hγ1.ne x₀ y₀ (by omega)]
  have hpow : (γ * (1 - γ) * x₀ * y₀) ^ (2 ^ (k + 2 - 1)) = 1 := by
    change c ^ (2 ^ (k + 2 - 1)) = 1
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ', pow_mul, hc_sq, one_pow]
  rw [hpow, mul_one, mul_one]

/-- Critical convergence: when `|x₀ * y₀| = 1 / (γ * (1 - γ))`,
`W^[t](x₀, y₀) → (1 / (1 - γ), 1 / γ)`. -/
theorem tendsto_gonosomalOp_dominantLethalPt_fixedPt {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x₀ y₀ : ℝ} (hxy : |x₀ * y₀| = 1 / (γ * (1 - γ))) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] (dominantLethalPt γ x₀ y₀))
      Filter.atTop (nhds (dominantLethalPt γ (1 / (1 - γ)) (1 / γ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with t ht
  exact (iterate_gonosomalOp_dominantLethalPt_eq_of_abs_eq hγ0 hγ1 hxy ht).symm

/-- Supercritical divergence: when `|x₀ * y₀| > 1 / (γ * (1 - γ))`, `‖W^[t](x₀, y₀)‖₁ → +∞`. -/
theorem tendsto_l1Norm_gonosomalOp_dominantLethalPt_atTop {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x₀ y₀ : ℝ} (hxy : 1 / (γ * (1 - γ)) < |x₀ * y₀|) :
    Filter.Tendsto
      (fun t ↦ (dominantLethalBasis γ).l1Norm
        ((gonosomalOp (K := ℝ))^[t] (dominantLethalPt γ x₀ y₀)))
      Filter.atTop Filter.atTop := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hb_pos : 0 < γ * (1 - γ) := mul_pos hγ0 h1γ_pos
  let c := γ * (1 - γ) * x₀ * y₀
  have hc_gt : 1 < |c| := by
    have heq : |c| = γ * (1 - γ) * |x₀ * y₀| := by
      dsimp [c]; rw [mul_assoc (γ * (1 - γ)) x₀ y₀, abs_mul, abs_of_pos hb_pos]
    rw [heq]; exact (div_lt_iff₀' hb_pos).mp hxy
  let zStar := dominantLethalPt γ (1 / (1 - γ)) (1 / γ)
  have hnorm_pos : 0 < (dominantLethalBasis γ).l1Norm zStar := by
    simp only [zStar, l1Norm_dominantLethalBasis, dominantLethalPt_inl, dominantLethalPt_inr,
      abs_of_pos (one_div_pos.mpr h1γ_pos), abs_of_pos (one_div_pos.mpr hγ0)]; positivity
  have hshift : (fun k : ℕ ↦ (dominantLethalBasis γ).l1Norm
        ((gonosomalOp (K := ℝ))^[k + 1] (dominantLethalPt γ x₀ y₀))) =
      fun k : ℕ ↦ |c| ^ (2 ^ k) * (dominantLethalBasis γ).l1Norm zStar := funext fun k ↦ by
    have hit : (gonosomalOp (K := ℝ))^[k + 1] (dominantLethalPt γ x₀ y₀) =
        (c ^ (2 ^ k)) • zStar := by
      rw [iterate_gonosomalOp_dominantLethalPt hγ0.ne' hγ1.ne x₀ y₀ (by omega),
        Nat.add_sub_cancel, dominantLethalPt_smul]; dsimp [c, zStar]; congr 1 <;> ring
    rw [hit, (dominantLethalBasis γ).l1Norm_smul, abs_pow]
  refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
  rw [hshift]
  exact ((tendsto_pow_atTop_atTop_of_one_lt hc_gt).comp
    (Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id)).atTop_mul_const
    hnorm_pos

/-- For `x₀ ≠ 0`, `y₀ ≠ 0`, and `t ≥ 1`, every normalized iterate `V^[t](x₀, y₀)` equals
`(γ, 1 - γ)`. -/
theorem iterate_normalizedOp_dominantLethalPt_of_ne_zero {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    (dominantLethalBasis γ).normalizedOp^[t] (dominantLethalPt γ x₀ y₀) =
      dominantLethalPt γ γ (1 - γ) := by
  have hfix : Function.IsFixedPt (dominantLethalBasis γ).normalizedOp
      (dominantLethalPt γ γ (1 - γ)) :=
    normalizedOp_dominantLethalPt_of_ne_zero γ hγ0.ne' (sub_pos.mpr hγ1).ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Function.iterate_succ_apply, normalizedOp_dominantLethalPt_of_ne_zero γ hx₀ hy₀]
  exact hfix.iterate k

/-- On `S^{1, 1}`, every normalized iterate `V^[t](z₀)` (`t ≥ 1`) equals `(γ, 1 - γ)`. -/
theorem iterate_normalizedOp_dominantLethal_of_mem_interiorSimplex {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {z₀ : DominantLethalAlgebra γ}
    (hz₀ : z₀ ∈ (dominantLethalBasis γ).interiorSimplex) {t : ℕ} (ht : 1 ≤ t) :
    (dominantLethalBasis γ).normalizedOp^[t] z₀ = dominantLethalPt γ γ (1 - γ) := by
  obtain ⟨hx, hy, _⟩ := mem_interiorSimplex_dominantLethalBasis_iff.mp hz₀
  rw [dominantLethal_eq_pt γ z₀]
  exact iterate_normalizedOp_dominantLethalPt_of_ne_zero hγ0 hγ1 hx.ne' hy.ne' ht

/-! ### 4. Stability converse obstruction and transverse projective section witness -/

theorem not_isStableOn_univ_dominantLethalFixedPt {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ (dominantLethalBasis γ).IsStableOn (gonosomalOp (K := ℝ)) Set.univ
      (dominantLethalPt γ (1 / (1 - γ)) (1 / γ)) := by
  refine (dominantLethalBasis γ).not_isStableOn_univ_of_ne_zero_isFixedPt ?_
    (isFixedPt_dominantLethal_nonzero hγ0.ne' hγ1.ne)
  intro h0
  exact (one_div_ne_zero hγ0.ne')
    (by simpa using congrArg (fun z : DominantLethalAlgebra γ ↦ z (.inr 0)) h0)

theorem isUniformlyStableOn_normalizedOp_dominantLethal {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (dominantLethalBasis γ).IsUniformlyStableOn (dominantLethalBasis γ).normalizedOp
      (dominantLethalBasis γ).interiorSimplex (dominantLethalPt γ γ (1 - γ)) := by
  rw [GonosomalBasis.isUniformlyStableOn_def]
  intro ε hε
  refine ⟨ε, hε, fun z hz hdist t ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact hdist
  · rw [iterate_normalizedOp_dominantLethal_of_mem_interiorSimplex hγ0 hγ1 hz ht_pos, sub_self,
      (dominantLethalBasis γ).l1Norm_zero]; exact hε

/-- On `DominantLethalAlgebra γ` (`0 < γ < 1`), `(1 / (1 - γ), 1 / γ)` is not Lyapunov stable for
`W` on `ℝ²`, whereas its normalization `(γ, 1 - γ)` is uniformly Lyapunov stable for `V` on
`S^{1, 1}`. -/
theorem remark3_dominantLethal_converse_fails {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ (dominantLethalBasis γ).IsStableOn (gonosomalOp (K := ℝ)) Set.univ
        (dominantLethalPt γ (1 / (1 - γ)) (1 / γ)) ∧
      (dominantLethalBasis γ).IsUniformlyStableOn (dominantLethalBasis γ).normalizedOp
        (dominantLethalBasis γ).interiorSimplex (dominantLethalPt γ γ (1 - γ)) :=
  ⟨not_isStableOn_univ_dominantLethalFixedPt hγ0 hγ1,
    isUniformlyStableOn_normalizedOp_dominantLethal hγ0 hγ1⟩

/-- Explicit transverse projective section `σ(z) = (√(γ(1 - γ) x y))⁻¹ • z` through
`z* = (1 / (1 - γ), 1 / γ)`. -/
noncomputable def dominantLethalSection (γ : ℝ) (z : DominantLethalAlgebra γ) :
    DominantLethalAlgebra γ :=
  (Real.sqrt (γ * (1 - γ) * z (.inl 0) * z (.inr 0)))⁻¹ • z

theorem dominantLethalSection_def (γ : ℝ) (z : DominantLethalAlgebra γ) :
    dominantLethalSection γ z =
      (Real.sqrt (γ * (1 - γ) * z (.inl 0) * z (.inr 0)))⁻¹ • z := rfl

theorem mem_normalizableFixedPoints_dominantLethal {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    dominantLethalPt γ (1 / (1 - γ)) (1 / γ) ∈
      (dominantLethalBasis γ).normalizableFixedPoints := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [GonosomalBasis.mem_normalizableFixedPoints_iff, mem_nonnegCone_dominantLethalBasis_iff,
    weight_dominantLethalBasis, dominantLethalPt_inl, dominantLethalPt_inr]
  exact ⟨⟨by positivity, by positivity⟩, by positivity,
    isFixedPt_dominantLethal_nonzero hγ0.ne' hγ1.ne⟩

theorem inv_weight_smul_dominantLethalFixedPt {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    ((dominantLethalBasis γ).weight (dominantLethalPt γ (1 / (1 - γ)) (1 / γ)))⁻¹ •
      dominantLethalPt γ (1 / (1 - γ)) (1 / γ) = dominantLethalPt γ γ (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  rw [weight_dominantLethalBasis, dominantLethalPt_inl, dominantLethalPt_inr,
    dominantLethalPt_smul, dominantLethalPt_inj]
  have hw : 1 / (1 - γ) + 1 / γ = 1 / (γ * (1 - γ)) := by field_simp [hγ0, h1γ]; ring
  rw [hw, one_div, inv_inv]
  exact ⟨by field_simp [h1γ], by field_simp [hγ0]⟩

theorem gonosomalOp_dominantLethalSection_of_mem_interiorSimplex {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {z : DominantLethalAlgebra γ}
    (hz : z ∈ (dominantLethalBasis γ).interiorSimplex) :
    gonosomalOp (K := ℝ) (dominantLethalSection γ z) =
      dominantLethalPt γ (1 / (1 - γ)) (1 / γ) := by
  obtain ⟨hx, hy, _⟩ := mem_interiorSimplex_dominantLethalBasis_iff.mp hz
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hrad_pos : 0 < γ * (1 - γ) * z (.inl 0) * z (.inr 0) := by positivity
  rw [dominantLethalSection_def, gonosomalOp_smul, inv_pow, Real.sq_sqrt hrad_pos.le]
  exact dominantLethal_ext
    (by rw [GonosomalModel.smul_apply, gonosomalOp_dominantLethal_inl, dominantLethalPt_inl]
        field_simp [hγ0.ne', h1γ.ne', hx.ne', hy.ne'])
    (by rw [GonosomalModel.smul_apply, gonosomalOp_dominantLethal_inr, dominantLethalPt_inr]
        field_simp [hγ0.ne', h1γ.ne', hx.ne', hy.ne'])

theorem iterate_gonosomalOp_dominantLethalSection_of_mem_interiorSimplex {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {z : DominantLethalAlgebra γ}
    (hz : z ∈ (dominantLethalBasis γ).interiorSimplex) {t : ℕ} (ht : 1 ≤ t) :
    (gonosomalOp (K := ℝ))^[t] (dominantLethalSection γ z) =
      dominantLethalPt γ (1 / (1 - γ)) (1 / γ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Function.iterate_succ_apply,
    gonosomalOp_dominantLethalSection_of_mem_interiorSimplex hγ0 hγ1 hz]
  exact (isFixedPt_dominantLethal_nonzero hγ0.ne' hγ1.ne).iterate k

/-- `dominantLethalSection γ` is a Lipschitz positively projective transverse section through
`z* = (1 / (1 - γ), 1 / γ)` over `S^{1, 1}`. -/
theorem isProjectiveSectionThrough_dominantLethalSection {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (dominantLethalBasis γ).IsProjectiveSectionThrough (dominantLethalSection γ)
      (dominantLethalPt γ (1 / (1 - γ)) (1 / γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let b := γ * (1 - γ)
  have hb_pos : 0 < b := mul_pos hγ0 h1γ
  let zStar := dominantLethalPt γ (1 / (1 - γ)) (1 / γ)
  let uStar := dominantLethalPt γ γ (1 - γ)
  have huStar : ((dominantLethalBasis γ).weight zStar)⁻¹ • zStar = uStar :=
    inv_weight_smul_dominantLethalFixedPt hγ0.ne' hγ1.ne
  refine ⟨?_, min γ (1 - γ) / 2, by positivity, 2 / b + 2 / b ^ 2, by positivity,
    fun z hz hdist ↦ ?_⟩
  · rw [huStar, dominantLethalSection_def]
    simp only [uStar, dominantLethalPt_inl, dominantLethalPt_inr]
    rw [show γ * (1 - γ) * γ * (1 - γ) = b ^ 2 by dsimp [b]; ring, Real.sqrt_sq hb_pos.le,
      dominantLethalPt_smul]
    dsimp [b, zStar]; rw [dominantLethalPt_inj]
    exact ⟨by field_simp [hγ0.ne', h1γ.ne'], by field_simp [hγ0.ne', h1γ.ne']⟩
  · rw [huStar] at hdist ⊢
    obtain ⟨hx_pos, hy_pos, hsum⟩ := mem_interiorSimplex_dominantLethalBasis_iff.mp hz
    let x := z (.inl 0); let y := z (.inr 0); let a := Real.sqrt (b * x * y)
    have hrad_pos : 0 < b * x * y := mul_pos (mul_pos hb_pos hx_pos) hy_pos
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hrad_pos
    have ha_sq : a ^ 2 = b * x * y := Real.sq_sqrt hrad_pos.le
    have hσ_eq : dominantLethalSection γ z = a⁻¹ • z := rfl
    have hw_σ : (dominantLethalBasis γ).weight (dominantLethalSection γ z) = a⁻¹ := by
      rw [hσ_eq, map_smul, smul_eq_mul, hz.1.2, mul_one]
    refine ⟨hσ_eq ▸ (dominantLethalBasis γ).smul_mem_nonnegCone (inv_nonneg.mpr ha_pos.le) hz.1.1,
      hw_σ ▸ inv_pos.mpr ha_pos,
      by rw [hw_σ, hσ_eq, inv_inv, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul], ?_⟩
    have hd_eq : (dominantLethalBasis γ).l1Norm (z - uStar) = |x - γ| + |y - (1 - γ)| := by
      simp [uStar, x, y]
    have hx_ge : γ / 2 ≤ x := by
      have hx_d : |x - γ| ≤ min γ (1 - γ) / 2 := by linarith [abs_nonneg (y - (1 - γ)), hd_eq]
      linarith [(abs_le.mp hx_d).1,
        div_le_div_of_nonneg_right (min_le_left γ (1 - γ)) (by norm_num : (0 : ℝ) ≤ 2)]
    have hy_ge : (1 - γ) / 2 ≤ y := by
      have hy_d : |y - (1 - γ)| ≤ min γ (1 - γ) / 2 := by linarith [abs_nonneg (x - γ), hd_eq]
      linarith [(abs_le.mp hy_d).1,
        div_le_div_of_nonneg_right (min_le_right γ (1 - γ)) (by norm_num : (0 : ℝ) ≤ 2)]
    have ha_ge : b / 2 ≤ a := by
      have h1 : (b / 2) ^ 2 ≤ b * x * y :=
        calc (b / 2) ^ 2 = b * (γ / 2) * ((1 - γ) / 2) := by dsimp [b]; ring
          _ ≤ b * x * ((1 - γ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_ge hb_pos.le) (by positivity)
          _ ≤ b * x * y := mul_le_mul_of_nonneg_left hy_ge (by positivity)
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ b / 2)] using Real.sqrt_le_sqrt h1
    have hzStar_eq : zStar = b⁻¹ • uStar := by
      dsimp [zStar, uStar, b]; rw [dominantLethalPt_smul, dominantLethalPt_inj]
      exact ⟨by field_simp [hγ0.ne', h1γ.ne'], by field_simp [hγ0.ne', h1γ.ne']⟩
    have hdecomp : dominantLethalSection γ z - zStar =
        a⁻¹ • (z - uStar) + (a⁻¹ - b⁻¹) • uStar := by
      rw [hσ_eq, hzStar_eq, smul_sub, sub_smul]; abel
    have htri := (dominantLethalBasis γ).l1Norm_triangle
      (a⁻¹ • (z - uStar)) ((a⁻¹ - b⁻¹) • uStar)
    have hu_norm : (dominantLethalBasis γ).l1Norm uStar = 1 := by
      simp only [uStar, l1Norm_dominantLethalBasis, dominantLethalPt_inl, dominantLethalPt_inr,
        abs_of_pos hγ0, abs_of_pos h1γ]; ring
    rw [← hdecomp, (dominantLethalBasis γ).l1Norm_smul, (dominantLethalBasis γ).l1Norm_smul,
      abs_of_pos (inv_pos.mpr ha_pos), hu_norm, mul_one] at htri
    have hainv_le : a⁻¹ ≤ 2 / b := by
      simpa [one_div] using inv_anti₀ (by positivity : 0 < b / 2) ha_ge
    have hdiff_id : a⁻¹ - b⁻¹ = (γ * (1 - γ) - x * y) / (a * (a + b)) := by
      have hne_ab : a + b ≠ 0 := by positivity
      field_simp [ha_pos.ne', hb_pos.ne', hne_ab]
      calc (b - a) * (a + b) = b ^ 2 - a ^ 2 := by ring
        _ = b ^ 2 - b * x * y := by rw [ha_sq]
        _ = b * (γ * (1 - γ) - x * y) := by dsimp [b]; ring
    have hnum_le : |γ * (1 - γ) - x * y| ≤ (dominantLethalBasis γ).l1Norm (z - uStar) := by
      have hy_sub : y = 1 - x := by dsimp only [x, y]; linarith
      have hx_le1 : x ≤ 1 := by dsimp only [x]; linarith
      have hx_nn : 0 ≤ x := hx_pos.le
      have hsum_abs : |x + γ - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show γ * (1 - γ) - x * y = (x - γ) * (x + γ - 1) by rw [hy_sub]; ring, abs_mul]
      calc |x - γ| * |x + γ - 1| ≤ |x - γ| * 1 :=
            mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
        _ ≤ (dominantLethalBasis γ).l1Norm (z - uStar) := by
            rw [mul_one, hd_eq]; linarith [abs_nonneg (y - (1 - γ))]
    have hden_ge : b ^ 2 / 2 ≤ a * (a + b) :=
      calc b ^ 2 / 2 = (b / 2) * b := by ring
        _ ≤ a * b := mul_le_mul_of_nonneg_right ha_ge hb_pos.le
        _ ≤ a * (a + b) := mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
    have habs_inv : |a⁻¹ - b⁻¹| ≤ (2 / b ^ 2) * (dominantLethalBasis γ).l1Norm (z - uStar) := by
      rw [hdiff_id, abs_div, abs_of_pos (by positivity : 0 < a * (a + b))]
      calc |γ * (1 - γ) - x * y| / (a * (a + b))
          ≤ (dominantLethalBasis γ).l1Norm (z - uStar) / (a * (a + b)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ (dominantLethalBasis γ).l1Norm (z - uStar) / (b ^ 2 / 2) :=
            div_le_div_of_nonneg_left ((dominantLethalBasis γ).l1Norm_nonneg _)
              (by positivity) hden_ge
        _ = (2 / b ^ 2) * (dominantLethalBasis γ).l1Norm (z - uStar) := by field_simp [hb_pos.ne']
    have hterm1 : a⁻¹ * (dominantLethalBasis γ).l1Norm (z - uStar) ≤
        (2 / b) * (dominantLethalBasis γ).l1Norm (z - uStar) :=
      mul_le_mul_of_nonneg_right hainv_le ((dominantLethalBasis γ).l1Norm_nonneg _)
    linarith

theorem isUniformlyStableOn_gonosomalOp_dominantLethalSection {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (dominantLethalBasis γ).IsUniformlyStableOn (gonosomalOp (K := ℝ))
      ((dominantLethalSection γ) '' (dominantLethalBasis γ).interiorSimplex)
      (dominantLethalPt γ (1 / (1 - γ)) (1 / γ)) := by
  rw [GonosomalBasis.isUniformlyStableOn_def]
  intro ε hε; refine ⟨ε, hε, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hdist t
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact hdist
  · rw [iterate_gonosomalOp_dominantLethalSection_of_mem_interiorSimplex hγ0 hγ1 hz ht_pos,
      sub_self, (dominantLethalBasis γ).l1Norm_zero]; exact hε

theorem isAsymptoticallyStableOn_gonosomalOp_dominantLethalSection {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (dominantLethalBasis γ).IsAsymptoticallyStableOn (gonosomalOp (K := ℝ))
      ((dominantLethalSection γ) '' (dominantLethalBasis γ).interiorSimplex)
      (dominantLethalPt γ (1 / (1 - γ)) (1 / γ)) := by
  rw [GonosomalBasis.isAsymptoticallyStableOn_def]
  refine ⟨?_, ?_⟩
  · rw [GonosomalBasis.isAttractiveOn_def]; refine ⟨1, zero_lt_one, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    rw [iterate_gonosomalOp_dominantLethalSection_of_mem_interiorSimplex hγ0 hγ1 hz ht,
      sub_self, (dominantLethalBasis γ).l1Norm_zero]
  · rw [GonosomalBasis.isStableOn_def]
    intro _ ε hε
    obtain ⟨δ, hδ, hU⟩ := isUniformlyStableOn_gonosomalOp_dominantLethalSection hγ0 hγ1 ε hε
    exact ⟨δ, hδ, fun w hw hd t _ ↦ hU w hw hd t⟩

theorem isExponentiallyStableOn_gonosomalOp_dominantLethalSection {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (dominantLethalBasis γ).IsExponentiallyStableOn (gonosomalOp (K := ℝ))
      ((dominantLethalSection γ) '' (dominantLethalBasis γ).interiorSimplex)
      (dominantLethalPt γ (1 / (1 - γ)) (1 / γ)) := by
  rw [GonosomalBasis.isExponentiallyStableOn_def]
  intro _
  refine ⟨1, zero_lt_one, 1, zero_lt_one, 1 / 2, by norm_num, by norm_num, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ t _
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · rw [iterate_gonosomalOp_dominantLethalSection_of_mem_interiorSimplex hγ0 hγ1 hz ht_pos,
      sub_self, (dominantLethalBasis γ).l1Norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (by norm_num) t))
      ((dominantLethalBasis γ).l1Norm_nonneg _)

/-- Concrete non-vacuity witness establishing stochasticity, normalizable fixed-point membership,
transverse projective section regularity, and uniform, asymptotic, and exponential stability of the
normalized equilibrium `(γ, 1 - γ)` on `DominantLethalAlgebra γ` (`0 < γ < 1`). -/
theorem theorem2_witness_dominantLethal {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let B := dominantLethalBasis γ
    let zStar := dominantLethalPt γ (1 / (1 - γ)) (1 / γ)
    let uStar := dominantLethalPt γ γ (1 - γ)
    B.IsStochastic ∧ zStar ∈ B.normalizableFixedPoints ∧
      B.IsProjectiveSectionThrough (dominantLethalSection γ) zStar ∧
      B.IsUniformlyStableOn B.normalizedOp B.interiorSimplex uStar ∧
      B.IsAsymptoticallyStableOn B.normalizedOp B.interiorSimplex uStar ∧
      B.IsExponentiallyStableOn B.normalizedOp B.interiorSimplex uStar := by
  have hB := (isStochastic_dominantLethalBasis_iff γ).mpr ⟨hγ0.le, hγ1.le⟩
  have hzs := mem_normalizableFixedPoints_dominantLethal hγ0 hγ1
  have hsec := isProjectiveSectionThrough_dominantLethalSection hγ0 hγ1
  have hu := inv_weight_smul_dominantLethalFixedPt hγ0.ne' hγ1.ne
  exact ⟨hB, hzs, hsec,
    hu ▸ hB.uniformlyStable_normalizedOp_of_section hzs hsec
      (isUniformlyStableOn_gonosomalOp_dominantLethalSection hγ0 hγ1),
    hu ▸ hB.asymptoticallyStable_normalizedOp_of_section hzs hsec
      (isAsymptoticallyStableOn_gonosomalOp_dominantLethalSection hγ0 hγ1),
    hu ▸ hB.exponentiallyStable_normalizedOp_of_section hzs hsec
      (isExponentiallyStableOn_gonosomalOp_dominantLethalSection hγ0 hγ1)⟩

/-! ### 5. Application: Sex-linked lethal mutation rates -/

/-- Post-reproduction female frequency parameter `γ(η) = (1 - η) / (2 - η)` induced by paternal
`X → X*` mutation rate `η` (independent of maternal mutation rate `μ`). -/
noncomputable def mutationRateGamma (η : ℝ) : ℝ := (1 - η) / (2 - η)

theorem mutationRateGamma_def (η : ℝ) : mutationRateGamma η = (1 - η) / (2 - η) := rfl

theorem one_sub_mutationRateGamma {η : ℝ} (hη : η ≠ 2) :
    1 - mutationRateGamma η = 1 / (2 - η) := by
  have h2 : 2 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  rw [mutationRateGamma_def]; field_simp [h2]; ring

theorem mutationRateGamma_mem_Ioo {η : ℝ} (hη1 : η < 1) :
    0 < mutationRateGamma η ∧ mutationRateGamma η < 1 := by
  rw [mutationRateGamma_def]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem mutationRateGamma_le_half {η : ℝ} (hη0 : 0 ≤ η) (hη2 : η < 2) :
    mutationRateGamma η ≤ 1 / 2 := by
  rw [mutationRateGamma_def, div_le_iff₀ (by linarith)]; linarith

/-- Gametogenesis survival normalization: dividing surviving female `(1 - μ)(1 - η)/2` and male
`(1 - μ)/2` zygote proportions by their sum yields `(mutationRateGamma η, 1 / (2 - η))`. -/
theorem gametogenesis_survival_frequencies {μ η : ℝ} (hμ : μ ≠ 1) (hη : η ≠ 2) :
    ((1 - μ) * ((1 - η) / 2)) / ((1 - μ) * ((1 - η) / 2) + (1 - μ) * (1 / 2)) =
        mutationRateGamma η ∧
      ((1 - μ) * (1 / 2)) / ((1 - μ) * ((1 - η) / 2) + (1 - μ) * (1 / 2)) =
        1 / (2 - η) := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have h2η : 2 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  have hsum : (1 - μ) * ((1 - η) / 2) + (1 - μ) * (1 / 2) = (1 - μ) * (2 - η) / 2 := by ring
  rw [hsum, mutationRateGamma_def]
  exact ⟨by field_simp [h1μ, h2η], by field_simp [h1μ, h2η]⟩

/-- Stationary genotype distribution under sex-linked lethal mutation (`η < 1`): for every
`z₀ ∈ S^{1, 1}` and `t ≥ 1`, the normalized distribution equals
`((1 - η) / (2 - η), 1 / (2 - η))`. -/
theorem iterate_normalizedOp_mutationRateGamma {η : ℝ} (hη1 : η < 1)
    {z₀ : DominantLethalAlgebra (mutationRateGamma η)}
    (hz₀ : z₀ ∈ (dominantLethalBasis (mutationRateGamma η)).interiorSimplex)
    {t : ℕ} (ht : 1 ≤ t) :
    (dominantLethalBasis (mutationRateGamma η)).normalizedOp^[t] z₀ =
      dominantLethalPt (mutationRateGamma η) ((1 - η) / (2 - η)) (1 / (2 - η)) := by
  obtain ⟨hγ0, hγ1⟩ := mutationRateGamma_mem_Ioo hη1
  rw [iterate_normalizedOp_dominantLethal_of_mem_interiorSimplex hγ0 hγ1 hz₀ ht,
     one_sub_mutationRateGamma (by linarith), mutationRateGamma_def]

/-- Female frequency `(1 - η) / (2 - η)` does not exceed male frequency `1 / (2 - η)` when
`0 ≤ η < 2`. -/
theorem mutationRateGamma_le_maleFreq {η : ℝ} (hη0 : 0 ≤ η) (hη2 : η < 2) :
    (1 - η) / (2 - η) ≤ 1 / (2 - η) :=
  div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Strict inequality `(1 - η) / (2 - η)` is less than `1 / (2 - η)` whenever `0 < η < 2`. -/
theorem mutationRateGamma_lt_maleFreq {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2) :
    (1 - η) / (2 - η) < 1 / (2 - η) :=
  div_lt_div_of_pos_right (by linarith) (by linarith)

end Papers.arxiv_2304_01540

end
