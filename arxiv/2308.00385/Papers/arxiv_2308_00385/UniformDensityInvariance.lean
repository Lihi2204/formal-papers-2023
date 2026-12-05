module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Perturbation Stability and Invariance of Uniform Beurling Density

This module establishes separation stability under small and exponentially decaying perturbations,
invariance of uniform distribution (`IsUniformlyDistributed`) under uniform closeness
(`IsUniformlyClose`), exponentially decaying `IsFClose` perturbations, translations, reflections,
dilations, disjoint unions, and set differences, together with exact density formulas for planar
lattices and the square, index-2 diagonal, and quadrant-column sublattices used in the Gabor
phase-retrieval density lower bounds (`arXiv:2308.00385`, `main.tex:107-131, 1567, 1572-1636`).

## Main declarations

- Separation under perturbation: `isUniformlyDiscreteWith_of_perturbed`,
  `isUniformlyDiscreteWith_range_of_perturbed`, `isUniformlyDiscreteWith_of_perturbed_exp_lt`,
  `isUniformlyDiscrete_union_finite`, `isUniformlyDiscrete_of_fClose_exp`,
  `isUniformlyDiscrete_range_of_fClose_exp`.
- Uniform distribution invariance: `isUniformlyDistributed_of_beurlingDensity_eq`,
  `isUniformlyDistributed_iff_beurlingDensity_eq`, `hasBoundedDiskCounts_of_isUniformlyClose`,
  `isUniformlyDistributed_of_isUniformlyClose`, `isUniformlyDistributed_of_isFClose_exp`,
  `isUniformlyDistributed_image_add`, `isUniformlyDistributed_image_sub`,
  `isUniformlyDistributed_image_conj`, `isUniformlyDistributed_image_neg`,
  `isUniformlyDistributed_image_mul`, `isUniformlyDistributed_union_disjoint`,
  `isUniformlyDistributed_sdiff`.
- Lattice and sublattice densities: `isUniformlyDistributed_span_int_pair`,
  `isUniformlyDistributed_realMatrixLattice`, `isUniformlyDistributed_squareLattice`,
  `isUniformlyDistributed_shifted_squareLattice`, `isUniformlyDistributed_diagSym_square`,
  `isUniformlyDistributed_shifted_diagSym_square`, `halfImagShift_diagSym_partition`,
  `quarterLatticePoint`, `quarterSublattice`, `quarterSublattice_partition`,
  `isUniformlyDistributed_quarterSublattice`, `isUniformlyDistributed_sdiff_quarterSublattice`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 1 (`main.tex:107-131`): `isUniformlyDistributed_iff_beurlingDensity_eq`,
  `isUniformlyDistributed_span_int_pair`, `isUniformlyDistributed_realMatrixLattice`.
- Section 6.5 (`main.tex:1567`, `1572-1636`): `isUniformlyDistributed_of_isUniformlyClose`,
  `isUniformlyDistributed_of_isFClose_exp`, `isUniformlyDistributed_union_disjoint`,
  `halfImagShift_diagSym_partition`, `quarterLatticePoint`, `quarterSublattice`,
  `quarterSublattice_partition`, `isUniformlyDistributed_quarterSublattice`,
  `isUniformlyDistributed_sdiff_quarterSublattice`.

## Formalization notes

None.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Separation Under Small and Exponentially Decaying Perturbations -/

/-- A bounded perturbation of an injective `δ`-uniformly discrete family with displacement `Δ`
satisfying `2 * Δ < δ` remains `(δ - 2 * Δ)`-uniformly discrete and injective. -/
theorem isUniformlyDiscreteWith_of_perturbed {ι : Type*} {a b : ι → ℂ} {δ Δ : ℝ}
    (hb : Metric.IsUniformlyDiscreteWith δ (Set.range b)) (hinj : Function.Injective b)
    (hΔ : ∀ j : ι, ‖a j - b j‖ ≤ Δ) (h2Δ : 2 * Δ < δ) :
    Metric.IsUniformlyDiscreteWith (δ - 2 * Δ) (Set.range a) ∧ Function.Injective a := by
  have hsep : ∀ j₁ j₂ : ι, j₁ ≠ j₂ → δ - 2 * Δ ≤ dist (a j₁) (a j₂) := fun j₁ j₂ hne ↦ by
    have hb_dist : δ ≤ dist (b j₁) (b j₂) :=
      hb.le_dist (mem_range_self j₁) (mem_range_self j₂) (hinj.ne hne)
    have htri : dist (b j₁) (b j₂) ≤
        dist (b j₁) (a j₁) + dist (a j₁) (a j₂) + dist (a j₂) (b j₂) :=
      dist_triangle4 (b j₁) (a j₁) (a j₂) (b j₂)
    rw [dist_comm (b j₁) (a j₁), dist_eq_norm (a j₁) (b j₁),
      dist_eq_norm (a j₂) (b j₂)] at htri
    linarith [hΔ j₁, hΔ j₂]
  have hpos : 0 < δ - 2 * Δ := sub_pos.mpr h2Δ
  have ha_inj : Function.Injective a := fun j₁ j₂ haeq ↦ by
    by_contra hne
    have hle := hsep j₁ j₂ hne
    rw [haeq, dist_self] at hle
    linarith
  refine ⟨Metric.isUniformlyDiscreteWith_iff.mpr ⟨hpos, ?_⟩, ha_inj⟩
  rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
  exact hsep j₁ j₂ fun h ↦ hne (congrArg a h)

/-- Set-indexed specialization of `isUniformlyDiscreteWith_of_perturbed`. -/
theorem isUniformlyDiscreteWith_range_of_perturbed {B : Set ℂ} {a : B → ℂ} {δ Δ : ℝ}
    (hb : Metric.IsUniformlyDiscreteWith δ B) (hΔ : ∀ z : B, ‖a z - (z : ℂ)‖ ≤ Δ)
    (h2Δ : 2 * Δ < δ) :
    Metric.IsUniformlyDiscreteWith (δ - 2 * Δ) (Set.range a) ∧ Function.Injective a :=
  isUniformlyDiscreteWith_of_perturbed (Subtype.range_val.symm ▸ hb) Subtype.val_injective hΔ h2Δ

/-- Perturbations satisfying `‖a j - b j‖ ≤ κ * exp (-γ ‖b j‖²)` with `κ < δ / 2` and `0 ≤ γ`
stay `(δ - 2 * κ)`-uniformly discrete and injective. -/
theorem isUniformlyDiscreteWith_of_perturbed_exp_lt {ι : Type*} {a b : ι → ℂ} {δ κ γ : ℝ}
    (hb : Metric.IsUniformlyDiscreteWith δ (Set.range b)) (hinj : Function.Injective b)
    (hκδ : κ < δ / 2) (hγ : 0 ≤ γ)
    (hf : ∀ j : ι, ‖a j - b j‖ ≤ κ * Real.exp (-γ * ‖b j‖ ^ 2)) :
    Metric.IsUniformlyDiscreteWith (δ - 2 * κ) (Set.range a) ∧ Function.Injective a := by
  by_cases hne : Nonempty ι
  · obtain ⟨j₀⟩ := hne
    have hκ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf j₀)) (Real.exp_pos _)
    refine isUniformlyDiscreteWith_of_perturbed hb hinj (fun j ↦ ?_) (by linarith)
    have hexp : Real.exp (-γ * ‖b j‖ ^ 2) ≤ 1 := by
      rw [neg_mul]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ (sq_nonneg _)))
    exact (hf j).trans (by nlinarith)
  · have hemp := not_nonempty_iff.mp hne
    exact isUniformlyDiscreteWith_of_perturbed hb hinj (fun j ↦ (hemp.false j).elim) (by linarith)

/-- Adding a finite set of points preserves uniform discreteness in `ℂ`. -/
theorem isUniformlyDiscrete_union_finite {F S : Set ℂ} (hF : F.Finite)
    (hS : Metric.IsUniformlyDiscrete S) : Metric.IsUniformlyDiscrete (F ∪ S) := by
  obtain ⟨δ, hδ⟩ := hS
  let T : Set ℂ := F ∪ ⋃ x ∈ F, (S ∩ Metric.closedBall x 1)
  have hT_fin : T.Finite := hF.union (hF.biUnion fun x _ ↦ hδ.finite_inter_closedBall x 1)
  obtain ⟨δ₁, hδ₁⟩ := hT_fin.isUniformlyDiscrete
  refine ⟨min δ (min δ₁ 1), lt_min hδ.pos (lt_min hδ₁.pos zero_lt_one), ?_⟩
  intro u hu v hv huv
  rcases hu with huF | huS <;> rcases hv with hvF | hvS
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (hδ₁.le_dist (subset_union_left huF) (subset_union_left hvF) huv))
  · rcases le_or_gt (dist u v) 1 with hle | hgt
    · have hvT : v ∈ T := subset_union_right
        (mem_iUnion₂.mpr ⟨u, huF, hvS, mem_closedBall.mpr (dist_comm u v ▸ hle)⟩)
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (hδ₁.le_dist (subset_union_left huF) hvT huv))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans hgt.le)
  · rcases le_or_gt (dist v u) 1 with hle | hgt
    · have huT : u ∈ T := subset_union_right
        (mem_iUnion₂.mpr ⟨v, hvF, huS, mem_closedBall.mpr (dist_comm v u ▸ hle)⟩)
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (hδ₁.le_dist huT (subset_union_left hvF) huv))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (dist_comm v u ▸ hgt.le))
  · exact (min_le_left _ _).trans (hδ.le_dist huS hvS huv)

/-- Exponentially decaying perturbations (`exp (-γ ‖·‖²)` with `γ > 0`) of an injective
uniformly discrete family remain uniformly discrete. -/
theorem isUniformlyDiscrete_of_fClose_exp {ι : Type*} {a b : ι → ℂ} {γ : ℝ}
    (hb : Metric.IsUniformlyDiscrete (Set.range b)) (hb_inj : Function.Injective b)
    (hγ : 0 < γ) (hf : IsFClose a b (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2))) :
    Metric.IsUniformlyDiscrete (Set.range a) := by
  obtain ⟨δ, hδ⟩ := hb
  have hδ_pos : 0 < δ := hδ.pos
  obtain ⟨κ, hκ, hbound⟩ := isFClose_iff.mp hf
  let R : ℝ := Real.sqrt (4 * κ / (γ * δ)) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_sq : 4 * κ / (γ * δ) ≤ R ^ 2 := by
    have h0 : 0 ≤ 4 * κ / (γ * δ) := by positivity
    have hsq : (Real.sqrt (4 * κ / (γ * δ))) ^ 2 = 4 * κ / (γ * δ) := Real.sq_sqrt h0
    have hle : Real.sqrt (4 * κ / (γ * δ)) ≤ R := by dsimp only [R]; linarith
    nlinarith [Real.sqrt_nonneg (4 * κ / (γ * δ))]
  let ι_in : Set ι := {j | ‖b j‖ ≤ R}
  let ι_out : Set ι := {j | R < ‖b j‖}
  have hin_fin : ι_in.Finite := by
    have hsub : b '' ι_in ⊆ Set.range b ∩ Metric.closedBall 0 R := by
      rintro _ ⟨j, hj, rfl⟩
      have hjb : ‖b j‖ ≤ R := hj
      exact ⟨mem_range_self j, mem_closedBall.mpr (by simpa [dist_zero_right] using hjb)⟩
    exact ((hδ.finite_inter_closedBall 0 R).subset hsub).of_finite_image hb_inj.injOn
  have hout_ud : Metric.IsUniformlyDiscrete (a '' ι_out) := by
    have hsub_ud : Metric.IsUniformlyDiscreteWith δ (Set.range (fun j : ι_out ↦ b j.1)) :=
      hδ.subset (by rintro _ ⟨j, rfl⟩; exact mem_range_self j.1)
    have hΔ : ∀ j : ι_out, ‖a j.1 - b j.1‖ ≤ δ / 4 := fun j ↦ by
      have hjR : R ≤ ‖b j.1‖ := le_of_lt j.2
      have hsq : R ^ 2 ≤ ‖b j.1‖ ^ 2 := by nlinarith [hR_pos]
      have hexp_ge : 4 * κ / δ ≤ Real.exp (γ * ‖b j.1‖ ^ 2) := by
        have h1 : 4 * κ / δ ≤ γ * R ^ 2 := by
          calc 4 * κ / δ = γ * (4 * κ / (γ * δ)) := by field_simp [hγ.ne']
            _ ≤ γ * R ^ 2 := mul_le_mul_of_nonneg_left hR_sq hγ.le
        have h2 : γ * R ^ 2 ≤ γ * ‖b j.1‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hγ.le
        have h3 : γ * ‖b j.1‖ ^ 2 ≤ Real.exp (γ * ‖b j.1‖ ^ 2) := by
          linarith [Real.add_one_le_exp (γ * ‖b j.1‖ ^ 2)]
        exact h1.trans (h2.trans h3)
      have hexp_le : Real.exp (-γ * ‖b j.1‖ ^ 2) ≤ δ / (4 * κ) := by
        rw [neg_mul, Real.exp_neg]
        have hpos4 : 0 < 4 * κ / δ := div_pos (mul_pos (by norm_num) hκ) hδ.pos
        have hinv := inv_anti₀ hpos4 hexp_ge
        rwa [inv_div] at hinv
      have hmul : κ * Real.exp (-γ * ‖b j.1‖ ^ 2) ≤ δ / 4 := by
        calc κ * Real.exp (-γ * ‖b j.1‖ ^ 2) ≤ κ * (δ / (4 * κ)) :=
              mul_le_mul_of_nonneg_left hexp_le hκ.le
          _ = δ / 4 := by field_simp [hκ.ne']
      exact (hbound j.1).trans hmul
    have hres := (isUniformlyDiscreteWith_of_perturbed hsub_ud
      (hb_inj.comp Subtype.val_injective) hΔ (by linarith [hδ.pos])).1
    have hrng : Set.range (fun j : ι_out ↦ a j.1) = a '' ι_out := by
      ext z; simp [ι_out]
    exact hrng ▸ hres.isUniformlyDiscrete
  have hunion : Set.range a = (a '' ι_in) ∪ (a '' ι_out) := by
    ext z
    simp only [mem_range, mem_union, mem_image, ι_in, ι_out, mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      rcases le_or_gt ‖b j‖ R with h | h
      · exact Or.inl ⟨j, h, rfl⟩
      · exact Or.inr ⟨j, h, rfl⟩
    · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> exact ⟨j, rfl⟩
  rw [hunion]
  exact isUniformlyDiscrete_union_finite (hin_fin.image a) hout_ud

/-- Set-indexed specialization of `isUniformlyDiscrete_of_fClose_exp`. -/
theorem isUniformlyDiscrete_range_of_fClose_exp {B : Set ℂ} {a : B → ℂ} {γ : ℝ}
    (hb : Metric.IsUniformlyDiscrete B) (hγ : 0 < γ)
    (hf : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2))) :
    Metric.IsUniformlyDiscrete (Set.range a) :=
  isUniformlyDiscrete_of_fClose_exp (Subtype.range_val.symm ▸ hb) Subtype.val_injective hγ hf

/-! ### 2. Invariance of `IsUniformlyDistributed` Under Closeness and Bounded Displacements -/

/-- A set with bounded disk counts whose lower and upper Beurling densities both equal `d` is
uniformly distributed with density `d`. -/
theorem isUniformlyDistributed_of_beurlingDensity_eq {U : Set ℂ} {d : ℝ}
    (hB : Complex.HasBoundedDiskCounts U)
    (hlow : Complex.lowerBeurlingDensity U = d)
    (hupp : Complex.upperBeurlingDensity U = d) :
    IsUniformlyDistributed U d := by
  have hd0 : 0 ≤ d := hlow ▸ Complex.lowerBeurlingDensity_nonneg hB
  let u : ℝ → ℝ := fun r ↦ (Complex.minDiskCount U r : ℝ) / (Real.pi * r ^ 2)
  let v : ℝ → ℝ := fun r ↦ (Complex.maxDiskCount U r : ℝ) / (Real.pi * r ^ 2)
  have hu_le : IsBoundedUnder (· ≤ ·) atTop u := hB.isBoundedUnder_le_minDiskCount_ratio
  have hu_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    Complex.HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio U
  have hv_le : IsBoundedUnder (· ≤ ·) atTop v := hB.isBoundedUnder_le_maxDiskCount_ratio
  have hv_ge : IsBoundedUnder (· ≥ ·) atTop v :=
    Complex.HasBoundedDiskCounts.isBoundedUnder_ge_maxDiskCount_ratio U
  have huv : ∀ᶠ r : ℝ in atTop, u r ≤ v r :=
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Complex.minDiskCount_le_maxDiskCount hB hr)) (by positivity)
  have hsup_uv : limsup u atTop ≤ limsup v atTop :=
    limsup_le_limsup huv hu_ge.isCobounded_flip hv_le
  have hinf_uv : liminf u atTop ≤ liminf v atTop :=
    liminf_le_liminf huv hu_ge hv_le.isCobounded_flip
  have hlim_u : Tendsto u atTop (𝓝 d) :=
    tendsto_of_le_liminf_of_limsup_le hlow.symm.le (hsup_uv.trans hupp.le) hu_le hu_ge
  have hlim_v : Tendsto v atTop (𝓝 d) :=
    tendsto_of_le_liminf_of_limsup_le (hlow.symm.le.trans hinf_uv) hupp.le hv_le hv_ge
  exact isUniformlyDistributed_iff.mpr ⟨hd0, hB, hlim_u, hlim_v⟩

/-- Characterization of `IsUniformlyDistributed` via `HasBoundedDiskCounts` and equality of lower
and upper Beurling densities. -/
theorem isUniformlyDistributed_iff_beurlingDensity_eq {U : Set ℂ} {d : ℝ} :
    IsUniformlyDistributed U d ↔
      Complex.HasBoundedDiskCounts U ∧
        Complex.lowerBeurlingDensity U = d ∧ Complex.upperBeurlingDensity U = d :=
  ⟨fun hU ↦ ⟨(isUniformlyDistributed_iff.mp hU).2.1, hU.beurlingDensity_eq⟩,
    fun ⟨hB, hlow, hupp⟩ ↦ isUniformlyDistributed_of_beurlingDensity_eq hB hlow hupp⟩

/-- Symmetry of `IsUniformlyClose`. -/
theorem isUniformlyClose_symm {A B : Set ℂ} (h : IsUniformlyClose A B) :
    IsUniformlyClose B A := by
  obtain ⟨ι, a, b, Δ, hΔ, hdist⟩ := isUniformlyClose_iff.mp h
  exact isUniformlyClose_iff.mpr ⟨ι, b, a, Δ, hΔ, fun j ↦ by simpa [norm_sub_rev] using hdist j⟩

/-- `HasBoundedDiskCounts` is preserved under `IsUniformlyClose`. -/
theorem hasBoundedDiskCounts_of_isUniformlyClose {A B : Set ℂ}
    (hAB : IsUniformlyClose A B) (hB : Complex.HasBoundedDiskCounts B) :
    Complex.HasBoundedDiskCounts A := by
  classical
  obtain ⟨ι, a, b, Δ, hΔ, hdist⟩ := isUniformlyClose_iff.mp hAB
  obtain ⟨K, hK⟩ := hB.forall_radius (R := 1 + Δ) (by positivity)
  refine Complex.hasBoundedDiskCounts_iff.mpr ⟨1, zero_lt_one, K, fun z ↦ ?_⟩
  let f : ℂ → ℂ := fun x ↦ if hx : x ∈ A then (b (a.symm ⟨x, hx⟩) : ℂ) else x
  have hmap : MapsTo f (A ∩ Metric.closedBall z 1) (B ∩ Metric.closedBall z (1 + Δ)) := by
    intro x ⟨hxA, hxB⟩
    have hfx : f x = (b (a.symm ⟨x, hxA⟩) : ℂ) := dite_eq_left hxA
    rw [hfx]
    refine ⟨(b (a.symm ⟨x, hxA⟩)).2, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hxB ⊢
    have ha_eq : (a (a.symm ⟨x, hxA⟩) : ℂ) = x := by simp
    have hdist_x : ‖(a (a.symm ⟨x, hxA⟩) : ℂ) - (b (a.symm ⟨x, hxA⟩) : ℂ)‖ ≤ Δ :=
      hdist (a.symm ⟨x, hxA⟩)
    rw [ha_eq] at hdist_x
    have htri : ‖(b (a.symm ⟨x, hxA⟩) : ℂ) - z‖ ≤
        ‖(b (a.symm ⟨x, hxA⟩) : ℂ) - (a (a.symm ⟨x, hxA⟩) : ℂ)‖ +
          ‖(a (a.symm ⟨x, hxA⟩) : ℂ) - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (b (a.symm ⟨x, hxA⟩) : ℂ) (a (a.symm ⟨x, hxA⟩) : ℂ), ha_eq] at htri
    linarith
  have hinj : InjOn f (A ∩ Metric.closedBall z 1) := by
    intro x₁ ⟨hx₁, _⟩ x₂ ⟨hx₂, _⟩ hfeq
    dsimp only [f] at hfeq
    rw [dite_eq_left hx₁, dite_eq_left hx₂] at hfeq
    have hsub := a.symm.injective (b.injective (Subtype.ext hfeq))
    exact congrArg Subtype.val hsub
  refine ⟨(hK z).1.of_injOn hmap hinj, ?_⟩
  exact (Set.ncard_le_ncard_of_injOn f hmap hinj (hK z).1).trans (hK z).2

/-- `IsUniformlyDistributed` is invariant under `IsUniformlyClose`. -/
theorem isUniformlyDistributed_of_isUniformlyClose {A B : Set ℂ} {d : ℝ}
    (hB : IsUniformlyDistributed B d) (hAB : IsUniformlyClose A B) :
    IsUniformlyDistributed A d := by
  have hB_bdd : Complex.HasBoundedDiskCounts B := (isUniformlyDistributed_iff.mp hB).2.1
  have hA_bdd : Complex.HasBoundedDiskCounts A :=
    hasBoundedDiskCounts_of_isUniformlyClose hAB hB_bdd
  obtain ⟨ι, a, b, Δ, hΔ, hdist⟩ := isUniformlyClose_iff.mp hAB
  let e : B ≃ A := b.symm.trans a
  have he : ∀ x : B, ‖(e x : ℂ) - (x : ℂ)‖ ≤ Δ := fun x ↦ by
    simpa [e] using hdist (b.symm x)
  have hlow := Complex.lowerBeurlingDensity_eq_of_bounded_displacement hB_bdd hA_bdd e hΔ he
  have hupp := Complex.upperBeurlingDensity_eq_of_bounded_displacement hB_bdd hA_bdd e hΔ he
  exact isUniformlyDistributed_of_beurlingDensity_eq hA_bdd
    (hlow.trans hB.beurlingDensity_eq.1) (hupp.trans hB.beurlingDensity_eq.2)

/-- Bounded `IsFClose` injective sequences have uniformly close ranges. -/
theorem isUniformlyClose_of_isFClose_bddAbove {ι : Type*} {a b : ι → ℂ} {f : ℂ → ℝ} {M : ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hM : 0 ≤ M) (hf_bdd : ∀ j : ι, f (b j) ≤ M) (hf : IsFClose a b f) :
    IsUniformlyClose (Set.range a) (Set.range b) := by
  obtain ⟨κ, hκ, hbound⟩ := isFClose_iff.mp hf
  let ea : (Set.range b) ≃ Set.range a :=
    (Equiv.ofInjective b hb).symm.trans (Equiv.ofInjective a ha)
  let eb : (Set.range b) ≃ Set.range b := Equiv.refl _
  refine isUniformlyClose_iff.mpr ⟨Set.range b, ea, eb, κ * M, mul_nonneg hκ.le hM, fun x ↦ ?_⟩
  let j := (Equiv.ofInjective b hb).symm x
  have hbj : b j = x.1 := congrArg Subtype.val ((Equiv.ofInjective b hb).apply_symm_apply x)
  have haj : a j = (ea x).1 := rfl
  change ‖(ea x : ℂ) - (eb x : ℂ)‖ ≤ κ * M
  rw [← haj, show (eb x : ℂ) = x.1 from rfl, ← hbj]
  exact (hbound j).trans (mul_le_mul_of_nonneg_left (hf_bdd j) hκ.le)

/-- `IsDeltaUniformlyClose` injective sequences have uniformly close ranges. -/
theorem isUniformlyClose_of_isDeltaUniformlyClose {ι : Type*} {a b : ι → ℂ} {Δ : ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hΔ : IsDeltaUniformlyClose Δ a b) :
    IsUniformlyClose (Set.range a) (Set.range b) := by
  obtain ⟨hΔ0, hdist⟩ := isDeltaUniformlyClose_iff.mp hΔ
  exact isUniformlyClose_of_isFClose_bddAbove (f := fun _ ↦ Δ) ha hb hΔ0 (fun _ ↦ le_rfl)
    (isFClose_iff.mpr ⟨1, zero_lt_one, fun j ↦ by simpa using hdist j⟩)

/-- Exponentially decaying `IsFClose` injective sequences (`0 ≤ γ`) have uniformly close
ranges. -/
theorem isUniformlyClose_of_isFClose_exp {ι : Type*} {a b : ι → ℂ} {γ : ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) (hγ : 0 ≤ γ)
    (hf : IsFClose a b (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2))) :
    IsUniformlyClose (Set.range a) (Set.range b) :=
  isUniformlyClose_of_isFClose_bddAbove ha hb zero_le_one (fun j ↦ by
    rw [neg_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ (sq_nonneg _)))) hf

/-- `IsUniformlyDistributed` is preserved under exponentially decaying `IsFClose` perturbations
for injective sequences. -/
theorem isUniformlyDistributed_of_isFClose_exp {ι : Type*} {a b : ι → ℂ} {d γ : ℝ}
    (hB : IsUniformlyDistributed (Set.range b) d)
    (ha : Function.Injective a) (hb : Function.Injective b) (hγ : 0 ≤ γ)
    (hf : IsFClose a b (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2))) :
    IsUniformlyDistributed (Set.range a) d :=
  isUniformlyDistributed_of_isUniformlyClose hB (isUniformlyClose_of_isFClose_exp ha hb hγ hf)

/-- Set-indexed specialization of `isUniformlyDistributed_of_isFClose_exp`. -/
theorem isUniformlyDistributed_range_of_isFClose_exp {B : Set ℂ} {a : B → ℂ} {d γ : ℝ}
    (hB : IsUniformlyDistributed B d) (ha : Function.Injective a) (hγ : 0 ≤ γ)
    (hf : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2))) :
    IsUniformlyDistributed (Set.range a) d :=
  isUniformlyDistributed_of_isFClose_exp
    (Subtype.range_val.symm ▸ hB) ha Subtype.val_injective hγ hf

/-- `IsUniformlyDistributed` is preserved under `IsDeltaUniformlyClose` for injective
sequences. -/
theorem isUniformlyDistributed_of_isDeltaUniformlyClose {ι : Type*} {a b : ι → ℂ} {d Δ : ℝ}
    (hB : IsUniformlyDistributed (Set.range b) d)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hΔ : IsDeltaUniformlyClose Δ a b) :
    IsUniformlyDistributed (Set.range a) d :=
  isUniformlyDistributed_of_isUniformlyClose hB
    (isUniformlyClose_of_isDeltaUniformlyClose ha hb hΔ)

/-! ### 3. Translations, Symmetries, Dilations, Disjoint Unions, and Set Differences -/

/-- Left translation invariance of `IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_image_add (Λ : Set ℂ) (w : ℂ) (d : ℝ) :
    IsUniformlyDistributed ((w + ·) '' Λ) d ↔ IsUniformlyDistributed Λ d := by
  constructor
  · intro h
    obtain ⟨hB, hlow, hupp⟩ := isUniformlyDistributed_iff_beurlingDensity_eq.mp h
    have himg : (-w + ·) '' ((w + ·) '' Λ) = Λ := by
      ext z; simp [add_left_comm]
    rw [← himg]
    exact isUniformlyDistributed_of_beurlingDensity_eq (hB.image_add_left (-w))
      ((Complex.lowerBeurlingDensity_image_add_left _ (-w)).trans hlow)
      ((Complex.upperBeurlingDensity_image_add_left _ (-w)).trans hupp)
  · intro h
    obtain ⟨hB, hlow, hupp⟩ := isUniformlyDistributed_iff_beurlingDensity_eq.mp h
    exact isUniformlyDistributed_of_beurlingDensity_eq (hB.image_add_left w)
      ((Complex.lowerBeurlingDensity_image_add_left Λ w).trans hlow)
      ((Complex.upperBeurlingDensity_image_add_left Λ w).trans hupp)

/-- Right translation invariance of `IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_image_add_right (Λ : Set ℂ) (w : ℂ) (d : ℝ) :
    IsUniformlyDistributed ((· + w) '' Λ) d ↔ IsUniformlyDistributed Λ d := by
  simpa [add_comm] using isUniformlyDistributed_image_add Λ w d

/-- Subtraction-shift invariance of `IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_image_sub (Λ : Set ℂ) (w : ℂ) (d : ℝ) :
    IsUniformlyDistributed ((· - w) '' Λ) d ↔ IsUniformlyDistributed Λ d := by
  simpa [sub_eq_add_neg] using isUniformlyDistributed_image_add_right Λ (-w) d

private lemma image_conj_inter_closedBall (Λ : Set ℂ) (z : ℂ) (r : ℝ) :
    ((starRingEnd ℂ : ℂ → ℂ) '' Λ) ∩ Metric.closedBall z r =
      (starRingEnd ℂ : ℂ → ℂ) '' (Λ ∩ Metric.closedBall (starRingEnd ℂ z) r) := by
  ext u
  simp only [mem_inter_iff, mem_image, mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hd⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact hd
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact hd

private lemma diskCount_image_conj_set (Λ : Set ℂ) (r : ℝ) :
    ((fun z : ℂ ↦ (((starRingEnd ℂ : ℂ → ℂ) '' Λ) ∩ Metric.closedBall z r).ncard) '' univ) =
      ((fun z : ℂ ↦ (Λ ∩ Metric.closedBall z r).ncard) '' univ) := by
  ext n
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨starRingEnd ℂ z, ?_⟩
    rwa [image_conj_inter_closedBall,
      Set.ncard_image_of_injective _ (starRingEnd ℂ).injective] at hz
  · rintro ⟨z, hz⟩
    refine ⟨starRingEnd ℂ z, ?_⟩
    rw [image_conj_inter_closedBall, Complex.conj_conj,
      Set.ncard_image_of_injective _ (starRingEnd ℂ).injective, hz]

/-- Complex conjugation invariance of `IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_image_conj (Λ : Set ℂ) (d : ℝ) :
    IsUniformlyDistributed ((starRingEnd ℂ : ℂ → ℂ) '' Λ) d ↔ IsUniformlyDistributed Λ d := by
  have hmin : ∀ r : ℝ,
      Complex.minDiskCount ((starRingEnd ℂ : ℂ → ℂ) '' Λ) r = Complex.minDiskCount Λ r :=
    fun r ↦ by simp only [Complex.minDiskCount_def, diskCount_image_conj_set]
  have hmax : ∀ r : ℝ,
      Complex.maxDiskCount ((starRingEnd ℂ : ℂ → ℂ) '' Λ) r = Complex.maxDiskCount Λ r :=
    fun r ↦ by simp only [Complex.maxDiskCount_def, diskCount_image_conj_set]
  have hB_iff : Complex.HasBoundedDiskCounts ((starRingEnd ℂ : ℂ → ℂ) '' Λ) ↔
      Complex.HasBoundedDiskCounts Λ := by
    constructor
    · intro h
      have hconj : ((starRingEnd ℂ : ℂ → ℂ) '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ)) = Λ := by
        ext z; simp
      rw [← hconj]
      exact Complex.hasBoundedDiskCounts_image_conj h
    · exact Complex.hasBoundedDiskCounts_image_conj
  simp only [isUniformlyDistributed_iff, hB_iff, hmin, hmax]

/-- Complex dilation and rotation covariance of `IsUniformlyDistributed`:
`IsUniformlyDistributed ((c * ·) '' Λ) (‖c‖⁻¹ ^ 2 * d) ↔ IsUniformlyDistributed Λ d` for
`c ≠ 0`. -/
theorem isUniformlyDistributed_image_mul {Λ : Set ℂ} {d : ℝ} {c : ℂ} (hc : c ≠ 0) :
    IsUniformlyDistributed ((c * ·) '' Λ) (‖c‖⁻¹ ^ 2 * d) ↔ IsUniformlyDistributed Λ d := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsq_pos : 0 < ‖c‖⁻¹ ^ 2 := by positivity
  constructor
  · intro h
    obtain ⟨hB, hlow, hupp⟩ := isUniformlyDistributed_iff_beurlingDensity_eq.mp h
    have himg : (c⁻¹ * ·) '' ((c * ·) '' Λ) = Λ := by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hzx⟩
        rw [← hzx, inv_mul_cancel_left₀ hc]
        exact hx
      · intro hz
        exact ⟨c * z, ⟨z, hz, rfl⟩, inv_mul_cancel_left₀ hc z⟩
    have hB' : Complex.HasBoundedDiskCounts Λ := himg ▸ hB.image_mul_left (inv_ne_zero hc)
    have hlow' : Complex.lowerBeurlingDensity Λ = d := by
      have h1 := Complex.lowerBeurlingDensity_image_mul_left hB' hc
      rw [hlow] at h1
      exact mul_left_cancel₀ hsq_pos.ne' h1.symm
    have hupp' : Complex.upperBeurlingDensity Λ = d := by
      have h1 := Complex.upperBeurlingDensity_image_mul_left hB' hc
      rw [hupp] at h1
      exact mul_left_cancel₀ hsq_pos.ne' h1.symm
    exact isUniformlyDistributed_of_beurlingDensity_eq hB' hlow' hupp'
  · intro h
    obtain ⟨hB, hlow, hupp⟩ := isUniformlyDistributed_iff_beurlingDensity_eq.mp h
    exact isUniformlyDistributed_of_beurlingDensity_eq (hB.image_mul_left hc)
      ((Complex.lowerBeurlingDensity_image_mul_left hB hc).trans (by rw [hlow]))
      ((Complex.upperBeurlingDensity_image_mul_left hB hc).trans (by rw [hupp]))

/-- Negation invariance of `IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_image_neg (Λ : Set ℂ) (d : ℝ) :
    IsUniformlyDistributed (Neg.neg '' Λ) d ↔ IsUniformlyDistributed Λ d := by
  have himg : Neg.neg '' Λ = ((-1 : ℂ) * ·) '' Λ := by
    ext z; simp
  rw [himg]
  simpa using isUniformlyDistributed_image_mul (Λ := Λ) (d := d) (c := (-1 : ℂ)) (by norm_num)

/-- Finite disjoint union additivity of `IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_union_disjoint {A B : Set ℂ} {d₁ d₂ : ℝ}
    (hdisj : Disjoint A B) (hA : IsUniformlyDistributed A d₁)
    (hB : IsUniformlyDistributed B d₂) :
    IsUniformlyDistributed (A ∪ B) (d₁ + d₂) := by
  have hA_prop := isUniformlyDistributed_iff.mp hA
  have hB_prop := isUniformlyDistributed_iff.mp hB
  refine isUniformlyDistributed_of_uniform_closedBall_sub (add_nonneg hA_prop.1 hB_prop.1)
    (hA_prop.2.1.union hB_prop.2.1) fun ε hε ↦ ?_
  obtain ⟨R₁, hR₁, ho₁⟩ := hA.tendsto_uniform_closedBall_sub (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂, ho₂⟩ := hB.tendsto_uniform_closedBall_sub (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun r hr z ↦ ?_⟩
  have hfinA : (A ∩ Metric.closedBall z r).Finite := hA_prop.2.1.finite_inter_closedBall z r
  have hfinB : (B ∩ Metric.closedBall z r).Finite := hB_prop.2.1.finite_inter_closedBall z r
  have hdisj_ball : Disjoint (A ∩ Metric.closedBall z r) (B ∩ Metric.closedBall z r) :=
    hdisj.mono inter_subset_left inter_subset_left
  have hncard : ((A ∪ B) ∩ Metric.closedBall z r).ncard =
      (A ∩ Metric.closedBall z r).ncard + (B ∩ Metric.closedBall z r).ncard := by
    rw [union_inter_distrib_right, Set.ncard_union_eq hdisj_ball hfinA hfinB]
  rw [hncard, Nat.cast_add]
  have h1 := ho₁ r ((le_max_left _ _).trans hr) z
  have h2 := ho₂ r ((le_max_right _ _).trans hr) z
  have hsplit : ((A ∩ Metric.closedBall z r).ncard : ℝ) +
        ((B ∩ Metric.closedBall z r).ncard : ℝ) - (d₁ + d₂) * (Real.pi * r ^ 2) =
      (((A ∩ Metric.closedBall z r).ncard : ℝ) - d₁ * (Real.pi * r ^ 2)) +
        (((B ∩ Metric.closedBall z r).ncard : ℝ) - d₂ * (Real.pi * r ^ 2)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Set-difference subtraction law for `IsUniformlyDistributed`: if `B ⊆ A`, then
`IsUniformlyDistributed (A \ B) (d₁ - d₂)`. -/
theorem isUniformlyDistributed_sdiff {A B : Set ℂ} {d₁ d₂ : ℝ}
    (hsub : B ⊆ A) (hA : IsUniformlyDistributed A d₁) (hB : IsUniformlyDistributed B d₂) :
    IsUniformlyDistributed (A \ B) (d₁ - d₂) := by
  have hA_prop := isUniformlyDistributed_iff.mp hA
  have hB_prop := isUniformlyDistributed_iff.mp hB
  have hd_le : d₂ ≤ d₁ := by
    rw [← hB.beurlingDensity_eq.1, ← hA.beurlingDensity_eq.1]
    exact Complex.lowerBeurlingDensity_mono hsub hA_prop.2.1
  refine isUniformlyDistributed_of_uniform_closedBall_sub (sub_nonneg.mpr hd_le)
    (hA_prop.2.1.subset sdiff_subset) fun ε hε ↦ ?_
  obtain ⟨R₁, hR₁, ho₁⟩ := hA.tendsto_uniform_closedBall_sub (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂, ho₂⟩ := hB.tendsto_uniform_closedBall_sub (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun r hr z ↦ ?_⟩
  have hfinAB : ((A \ B) ∩ Metric.closedBall z r).Finite :=
    (hA_prop.2.1.subset sdiff_subset).finite_inter_closedBall z r
  have hfinB : (B ∩ Metric.closedBall z r).Finite := hB_prop.2.1.finite_inter_closedBall z r
  have hdisj_ball : Disjoint ((A \ B) ∩ Metric.closedBall z r) (B ∩ Metric.closedBall z r) :=
    disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left
  have hunion : ((A \ B) ∩ Metric.closedBall z r) ∪ (B ∩ Metric.closedBall z r) =
      A ∩ Metric.closedBall z r := by
    rw [← union_inter_distrib_right, sdiff_union_of_subset hsub]
  have hncard : ((A \ B) ∩ Metric.closedBall z r).ncard + (B ∩ Metric.closedBall z r).ncard =
      (A ∩ Metric.closedBall z r).ncard := by
    rw [← Set.ncard_union_eq hdisj_ball hfinAB hfinB, hunion]
  have hreal : (((A \ B) ∩ Metric.closedBall z r).ncard : ℝ) =
      ((A ∩ Metric.closedBall z r).ncard : ℝ) - ((B ∩ Metric.closedBall z r).ncard : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hncard
    rw [Nat.cast_add] at this
    linarith
  rw [hreal]
  have h1 := ho₁ r ((le_max_left _ _).trans hr) z
  have h2 := ho₂ r ((le_max_right _ _).trans hr) z
  have hsplit : (((A ∩ Metric.closedBall z r).ncard : ℝ) -
        ((B ∩ Metric.closedBall z r).ncard : ℝ)) - (d₁ - d₂) * (Real.pi * r ^ 2) =
      (((A ∩ Metric.closedBall z r).ncard : ℝ) - d₁ * (Real.pi * r ^ 2)) -
        (((B ∩ Metric.closedBall z r).ncard : ℝ) - d₂ * (Real.pi * r ^ 2)) := by ring
  rw [hsplit]
  exact (abs_sub _ _).trans (by linarith)

/-! ### 4. Planar Lattices and Sublattice Density Specializations -/

/-- Every non-degenerate two-generator planar lattice `Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)` is
uniformly distributed with uniform density `(latticeArea ω₁ ω₂)⁻¹`. -/
theorem isUniformlyDistributed_span_int_pair {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    IsUniformlyDistributed (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)
      (latticeArea ω₁ ω₂)⁻¹ := by
  rw [latticeArea_apply]
  exact isUniformlyDistributed_of_beurlingDensity_eq
    (Complex.hasBoundedDiskCounts_span_int_pair hω)
    (Complex.lowerBeurlingDensity_span_int_pair hω)
    (Complex.upperBeurlingDensity_span_int_pair hω)

private lemma im_conj_mul_realMatrixLattice_cols (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (starRingEnd ℂ ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) *
      ((A 0 1 : ℂ) + (A 1 1 : ℂ) * Complex.I)).im = A.det := by
  rw [Matrix.det_fin_two, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_add]
  ring

/-- Every invertible real `2 × 2` matrix lattice `Complex.realMatrixLattice A` is uniformly
distributed with uniform density `|A.det|⁻¹`. -/
theorem isUniformlyDistributed_realMatrixLattice {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) :
    IsUniformlyDistributed (Complex.realMatrixLattice A) |A.det|⁻¹ := by
  rw [Complex.realMatrixLattice_eq_span_int_pair]
  have hω : (starRingEnd ℂ ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) *
      ((A 0 1 : ℂ) + (A 1 1 : ℂ) * Complex.I)).im ≠ 0 := by
    rwa [im_conj_mul_realMatrixLattice_cols]
  rw [← im_conj_mul_realMatrixLattice_cols A, ← latticeArea_apply]
  exact isUniformlyDistributed_span_int_pair hω

/-- Scaled Gaussian lattice `Submodule.span ℤ ({a, i * a} : Set ℂ)` is uniformly distributed with
density `‖a‖⁻¹ ^ 2` for `a ≠ 0`. -/
theorem isUniformlyDistributed_span_int_I_mul {a : ℂ} (ha : a ≠ 0) :
    IsUniformlyDistributed (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ)
      (‖a‖⁻¹ ^ 2) :=
  isUniformlyDistributed_of_beurlingDensity_eq
    (Complex.hasBoundedDiskCounts_span_int_I_mul ha)
    (Complex.lowerBeurlingDensity_span_int_I_mul ha)
    (Complex.upperBeurlingDensity_span_int_I_mul ha)

/-- Every lattice in `reflectionInvariantLattices` is uniformly discrete. -/
theorem isUniformlyDiscrete_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) : Metric.IsUniformlyDiscrete Λ := by
  rcases mem_reflectionInvariantLattices_iff.mp hΛ with ⟨p, q, hp, hq, rfl | rfl⟩
  · exact Complex.isUniformlyDiscrete_realMatrixLattice (by simp [hp, hq])
  · exact Complex.isUniformlyDiscrete_realMatrixLattice (by simp [hp, hq])

/-- Every lattice in `reflectionInvariantLattices` is uniformly distributed with density
`Complex.lowerBeurlingDensity Λ`. -/
theorem isUniformlyDistributed_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) :
    IsUniformlyDistributed Λ (Complex.lowerBeurlingDensity Λ) := by
  rcases mem_reflectionInvariantLattices_iff.mp hΛ with ⟨p, q, hp, hq, rfl | rfl⟩
  · have hdet : (rectLatticeMatrix p q).det ≠ 0 := by simp [hp, hq]
    simpa [Complex.lowerBeurlingDensity_realMatrixLattice hdet] using
      isUniformlyDistributed_realMatrixLattice hdet
  · have hdet : (diagSymLatticeMatrix p q).det ≠ 0 := by simp [hp, hq]
    simpa [Complex.lowerBeurlingDensity_realMatrixLattice hdet] using
      isUniformlyDistributed_realMatrixLattice hdet

/-- Uniform distribution of `Complex.realMatrixLattice (rectLatticeMatrix p q)` with density
`|p * q|⁻¹`. -/
theorem isUniformlyDistributed_rectLatticeMatrix {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsUniformlyDistributed (Complex.realMatrixLattice (rectLatticeMatrix p q)) |p * q|⁻¹ := by
  have hdet : (rectLatticeMatrix p q).det ≠ 0 := by simp [hp, hq]
  simpa using isUniformlyDistributed_realMatrixLattice hdet

/-- Uniform distribution of `Complex.realMatrixLattice (diagSymLatticeMatrix p q)` with density
`(2 * |p * q|)⁻¹`. -/
theorem isUniformlyDistributed_diagSymLatticeMatrix {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsUniformlyDistributed (Complex.realMatrixLattice (diagSymLatticeMatrix p q))
      (2 * |p * q|)⁻¹ := by
  have hdet : (diagSymLatticeMatrix p q).det ≠ 0 := by simp [hp, hq]
  have h := isUniformlyDistributed_realMatrixLattice hdet
  have habs : |(diagSymLatticeMatrix p q).det| = 2 * |p * q| := by
    rw [det_diagSymLatticeMatrix, show -2 * p * q = (-2) * (p * q) by ring, abs_mul]
    norm_num
  rwa [habs] at h

/-- Equivalence between `Submodule.span ℤ ({(v : ℂ), I * (v : ℂ)} : Set ℂ)` and the explicit
square-lattice set `{z : ℂ | ∃ m n : ℤ, z = (v : ℂ) * ((m : ℂ) + (n : ℂ) * I)}`. -/
theorem span_int_I_mul_real_eq_set (v : ℝ) :
    (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ) =
      {z : ℂ | ∃ m n : ℤ, z = (v : ℂ) * ((m : ℂ) + (n : ℂ) * Complex.I)} := by
  ext z
  simp only [SetLike.mem_coe, Complex.mem_span_int_pair_iff, mem_ofPred_eq]
  constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨m, n, by ring⟩

/-- Equivalence between `Complex.realMatrixLattice ![![v, 0], ![0, v]]` and
`Submodule.span ℤ ({(v : ℂ), I * (v : ℂ)} : Set ℂ)`. -/
theorem realMatrixLattice_diag_eq_span (v : ℝ) :
    Complex.realMatrixLattice ![![v, 0], ![0, v]] =
      (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ) := by
  rw [span_int_I_mul_real_eq_set]
  ext z
  simp only [mem_ofPred_eq]
  constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨m, n, by push_cast; ring⟩

/-- Exact `v`-uniform discreteness of the square lattice `v (ℤ + i ℤ)` for `0 < v`. -/
theorem isUniformlyDiscreteWith_squareLattice {v : ℝ} (hv : 0 < v) :
    Metric.IsUniformlyDiscreteWith v
      (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ) := by
  have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hnorm : ‖(v : ℂ)‖ = v := by simp [Real.norm_eq_abs, abs_of_pos hv]
  nth_rw 1 [← hnorm]
  exact Complex.isUniformlyDiscreteWith_span_int_I_mul hv_ne

/-- Exact `v`-uniform discreteness of any translate `(w + ·) '' (v (ℤ + i ℤ))` for `0 < v`. -/
theorem isUniformlyDiscreteWith_shifted_squareLattice {v : ℝ} (hv : 0 < v) (w : ℂ) :
    Metric.IsUniformlyDiscreteWith v
      ((w + ·) '' (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)) := by
  have hsq := isUniformlyDiscreteWith_squareLattice hv
  rw [Metric.isUniformlyDiscreteWith_iff] at hsq ⊢
  refine ⟨hsq.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hne : x ≠ y := fun h ↦ hxy (by rw [h])
  simpa [dist_eq_norm, add_sub_add_left_eq_sub] using hsq.2 x hx y hy hne

/-- Uniform distribution of the square lattice `v (ℤ + i ℤ)` with density `v⁻¹ ^ 2` for
`0 < v`. -/
theorem isUniformlyDistributed_squareLattice {v : ℝ} (hv : 0 < v) :
    IsUniformlyDistributed
      (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ) (v⁻¹ ^ 2) := by
  have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hnorm : ‖(v : ℂ)‖ = v := by simp [Real.norm_eq_abs, abs_of_pos hv]
  simpa [hnorm] using isUniformlyDistributed_span_int_I_mul hv_ne

/-- Set-comprehension form of `isUniformlyDistributed_squareLattice`. -/
theorem isUniformlyDistributed_squareLattice_set {v : ℝ} (hv : 0 < v) :
    IsUniformlyDistributed
      {z : ℂ | ∃ m n : ℤ, z = (v : ℂ) * ((m : ℂ) + (n : ℂ) * Complex.I)} (v⁻¹ ^ 2) :=
  span_int_I_mul_real_eq_set v ▸ isUniformlyDistributed_squareLattice hv

/-- Uniform distribution of the left-shifted square lattice `(w + ·) '' (v (ℤ + i ℤ))`. -/
theorem isUniformlyDistributed_shifted_squareLattice {v : ℝ} (hv : 0 < v) (w : ℂ) :
    IsUniformlyDistributed
      ((w + ·) '' (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ))
      (v⁻¹ ^ 2) :=
  (isUniformlyDistributed_image_add _ w _).mpr (isUniformlyDistributed_squareLattice hv)

/-- Set-comprehension form of `isUniformlyDistributed_shifted_squareLattice`. -/
theorem isUniformlyDistributed_shifted_squareLattice_set {v : ℝ} (hv : 0 < v) (w : ℂ) :
    IsUniformlyDistributed
      ((w + ·) '' {z : ℂ | ∃ m n : ℤ, z = (v : ℂ) * ((m : ℂ) + (n : ℂ) * Complex.I)})
      (v⁻¹ ^ 2) :=
  span_int_I_mul_real_eq_set v ▸ isUniformlyDistributed_shifted_squareLattice hv w

/-- Uniform distribution of the right-shifted square lattice `(· + w) '' (v (ℤ + i ℤ))`. -/
theorem isUniformlyDistributed_squareLattice_add_right {v : ℝ} (hv : 0 < v) (w : ℂ) :
    IsUniformlyDistributed
      ((· + w) '' (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ))
      (v⁻¹ ^ 2) :=
  (isUniformlyDistributed_image_add_right _ w _).mpr (isUniformlyDistributed_squareLattice hv)

/-- Explicit set identity for the index-2 diagonal lattice
`{v * ((m + n : ℝ) + (m - n : ℝ) * I) | m n : ℤ}`. -/
theorem realMatrixLattice_diagSym_eq_set (v : ℝ) :
    Complex.realMatrixLattice ![![v, v], ![v, -v]] =
      {z : ℂ | ∃ m n : ℤ,
        z = (v : ℂ) * (((m + n : ℝ) : ℂ) + ((m - n : ℝ) : ℂ) * Complex.I)} := by
  ext z
  simp only [mem_ofPred_eq]
  constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨m, n, by push_cast; ring⟩

/-- Inclusion of `Complex.realMatrixLattice ![![v, v], ![v, -v]]` inside the square lattice
`v (ℤ + i ℤ)`. -/
theorem realMatrixLattice_diagSym_subset_squareLattice (v : ℝ) :
    Complex.realMatrixLattice ![![v, v], ![v, -v]] ⊆
      (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ) := by
  rw [realMatrixLattice_diagSym_eq_set, span_int_I_mul_real_eq_set]
  rintro _ ⟨m, n, rfl⟩
  exact ⟨m + n, m - n, by push_cast; ring⟩

/-- Uniform distribution of the index-2 sublattice `v {m(1 + i) + n(1 - i)}` with density
`(2 * v ^ 2)⁻¹` for `0 < v`. -/
theorem isUniformlyDistributed_diagSym_square {v : ℝ} (hv : 0 < v) :
    IsUniformlyDistributed (Complex.realMatrixLattice ![![v, v], ![v, -v]]) (2 * v ^ 2)⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![v, v], ![v, -v]]
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have h := isUniformlyDistributed_realMatrixLattice hdet
  have habs : |A.det| = 2 * v ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show v * -v - v * v = -(2 * v ^ 2) by ring, abs_neg, abs_of_pos (by positivity)]
  rwa [habs] at h

/-- Set-comprehension form of `isUniformlyDistributed_diagSym_square`. -/
theorem isUniformlyDistributed_diagSym_square_set {v : ℝ} (hv : 0 < v) :
    IsUniformlyDistributed
      {z : ℂ | ∃ m n : ℤ,
        z = (v : ℂ) * (((m + n : ℝ) : ℂ) + ((m - n : ℝ) : ℂ) * Complex.I)}
      (2 * v ^ 2)⁻¹ :=
  realMatrixLattice_diagSym_eq_set v ▸ isUniformlyDistributed_diagSym_square hv

/-- Uniform distribution of any translate of the index-2 sublattice `v {m(1 + i) + n(1 - i)}`. -/
theorem isUniformlyDistributed_shifted_diagSym_square {v : ℝ} (hv : 0 < v) (w : ℂ) :
    IsUniformlyDistributed ((w + ·) '' Complex.realMatrixLattice ![![v, v], ![v, -v]])
      (2 * v ^ 2)⁻¹ :=
  (isUniformlyDistributed_image_add _ w _).mpr (isUniformlyDistributed_diagSym_square hv)

/-- Right-translate set-comprehension form `{v * ((m + n) + (m - n) i)} + (v / 2) i`. -/
theorem isUniformlyDistributed_shifted_diagSym_square_set {v : ℝ} (hv : 0 < v) :
    IsUniformlyDistributed
      ((· + ((v / 2 : ℝ) : ℂ) * Complex.I) ''
        {z : ℂ | ∃ m n : ℤ,
          z = (v : ℂ) * (((m + n : ℝ) : ℂ) + ((m - n : ℝ) : ℂ) * Complex.I)})
      (2 * v ^ 2)⁻¹ := by
  rw [← realMatrixLattice_diagSym_eq_set]
  exact (isUniformlyDistributed_image_add_right _ _ _).mpr
    (isUniformlyDistributed_diagSym_square hv)

/-- Exact `v`-uniform discreteness of any translate of the index-2 sublattice. -/
theorem isUniformlyDiscreteWith_shifted_diagSym_square {v : ℝ} (hv : 0 < v) (w : ℂ) :
    Metric.IsUniformlyDiscreteWith v
      ((w + ·) '' Complex.realMatrixLattice ![![v, v], ![v, -v]]) :=
  (isUniformlyDiscreteWith_shifted_squareLattice hv w).subset
    (image_mono (realMatrixLattice_diagSym_subset_squareLattice v))

/-- Disjoint partition `Λ = Λ' ⊔ conj '' Λ'` for `Λ = v (ℤ + i ℤ) + (v / 2) i` and
`Λ' = v {m(1 + i) + n(1 - i)} + (v / 2) i` when `v ≠ 0`. -/
theorem halfImagShift_diagSym_partition {v : ℝ} (hv : v ≠ 0) :
    let shift : ℂ := ((v / 2 : ℝ) : ℂ) * Complex.I
    let Λ : Set ℂ :=
      (shift + ·) '' (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)
    let Λ' : Set ℂ := (shift + ·) '' Complex.realMatrixLattice ![![v, v], ![v, -v]]
    Λ' ⊆ Λ ∧ Disjoint Λ' ((starRingEnd ℂ : ℂ → ℂ) '' Λ') ∧
      Λ' ∪ (starRingEnd ℂ : ℂ → ℂ) '' Λ' = Λ := by
  intro shift Λ Λ'
  let pt : ℤ → ℤ → ℂ := fun m n ↦
    ((v * (m : ℝ) : ℝ) : ℂ) + ((v * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I
  have hpt_inj : ∀ {m₁ n₁ m₂ n₂ : ℤ}, pt m₁ n₁ = pt m₂ n₂ → m₁ = m₂ ∧ n₁ = n₂ := by
    intro m₁ n₁ m₂ n₂ h
    have hre : v * (m₁ : ℝ) = v * (m₂ : ℝ) := by simpa [pt] using congrArg Complex.re h
    have him : v * ((n₁ : ℝ) + 1 / 2) = v * ((n₂ : ℝ) + 1 / 2) := by
      simpa [pt] using congrArg Complex.im h
    exact ⟨Int.cast_injective (mul_left_cancel₀ hv hre),
      Int.cast_injective (add_right_cancel (mul_left_cancel₀ hv him))⟩
  have hmem_Λ : ∀ z : ℂ, z ∈ Λ ↔ ∃ m n : ℤ, z = pt m n := fun z ↦ by
    simp only [Λ, span_int_I_mul_real_eq_set, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨m, n, rfl⟩, rfl⟩
      refine ⟨m, n, Complex.ext (by simp [pt, shift]) (by simp [pt, shift]; ring)⟩
    · rintro ⟨m, n, rfl⟩
      refine ⟨(v : ℂ) * ((m : ℂ) + (n : ℂ) * Complex.I), ⟨m, n, rfl⟩,
        Complex.ext (by simp [pt, shift]) (by simp [pt, shift]; ring)⟩
  have hmem_Λ' : ∀ m n : ℤ, pt m n ∈ Λ' ↔ ∃ k : ℤ, m + n = 2 * k := fun m n ↦ by
    simp only [Λ', realMatrixLattice_diagSym_eq_set, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨a, b, rfl⟩, heq⟩
      have hpt_eq : pt (a + b) (a - b) = pt m n := by
        calc pt (a + b) (a - b) =
              shift + (v : ℂ) * (((a + b : ℝ) : ℂ) + ((a - b : ℝ) : ℂ) * Complex.I) :=
                Complex.ext (by simp [pt, shift]) (by simp [pt, shift]; ring)
          _ = pt m n := heq
      obtain ⟨hm, hn⟩ := hpt_inj hpt_eq
      exact ⟨a, by omega⟩
    · rintro ⟨k, hk⟩
      refine ⟨(v : ℂ) * (((k + (k - n) : ℝ) : ℂ) + ((k - (k - n) : ℝ) : ℂ) * Complex.I),
        ⟨k, k - n, by push_cast; ring⟩, Complex.ext ?_ ?_⟩
      · have hmk : (k : ℝ) + ((k : ℝ) - (n : ℝ)) = m := by
          exact_mod_cast (by omega : k + (k - n) = m)
        simp only [pt, shift, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
          zero_add]
        rw [hmk]
      · simp only [pt, shift, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero,
          zero_add, mul_one]
        ring
  have hconj_pt : ∀ m n : ℤ, starRingEnd ℂ (pt m n) = pt m (-n - 1) := fun m n ↦
    Complex.ext (by simp [pt]) (by simp [pt]; ring)
  have hsub : Λ' ⊆ Λ := image_mono (realMatrixLattice_diagSym_subset_squareLattice v)
  have hmem_conj_Λ' : ∀ m n : ℤ, pt m n ∈ (starRingEnd ℂ : ℂ → ℂ) '' Λ' ↔
      ∃ k : ℤ, m + (-n - 1) = 2 * k := fun m n ↦ by
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      obtain ⟨m₀, n₀, rfl⟩ := (hmem_Λ w).mp (hsub hw)
      rw [hconj_pt] at hw_eq
      obtain ⟨hm, hn⟩ := hpt_inj hw_eq
      have hn₀ : n₀ = -n - 1 := by omega
      rw [hm, hn₀] at hw
      exact (hmem_Λ' m (-n - 1)).mp hw
    · intro hk
      refine ⟨pt m (-n - 1), (hmem_Λ' m (-n - 1)).mpr hk, ?_⟩
      rw [hconj_pt]
      congr 1
      omega
  refine ⟨hsub, Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_, ?_⟩
  · obtain ⟨m, n, rfl⟩ := (hmem_Λ z).mp (hsub hz1)
    obtain ⟨k₁, hk₁⟩ := (hmem_Λ' m n).mp hz1
    obtain ⟨k₂, hk₂⟩ := (hmem_conj_Λ' m n).mp hz2
    omega
  · ext z
    simp only [mem_union]
    constructor
    · rintro (hz | ⟨w, hw, rfl⟩)
      · exact hsub hz
      · obtain ⟨m, n, rfl⟩ := (hmem_Λ w).mp (hsub hw)
        rw [hconj_pt]
        exact (hmem_Λ _).mpr ⟨m, -n - 1, rfl⟩
    · intro hz
      obtain ⟨m, n, rfl⟩ := (hmem_Λ z).mp hz
      rcases Int.even_or_odd (m + n) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ((hmem_Λ' m n).mpr ⟨k, by omega⟩)
      · exact Or.inr ((hmem_conj_Λ' m n).mpr ⟨m - k - 1, by omega⟩)

/-! ### 5. Quadrant-Column Quarter-Density Sublattice (`main.tex:1605-1636`) -/

/-- Shifted square lattice point `λ_{m,n} = v m + v / 2 + i (v n + v / 2)`. -/
def quarterLatticePoint (v : ℝ) (m n : ℤ) : ℂ :=
  ((v * (m : ℝ) + v / 2 : ℝ) : ℂ) + ((v * (n : ℝ) + v / 2 : ℝ) : ℂ) * Complex.I

/-- Definitional equation for `quarterLatticePoint`. -/
theorem quarterLatticePoint_def (v : ℝ) (m n : ℤ) :
    quarterLatticePoint v m n =
      ((v * (m : ℝ) + v / 2 : ℝ) : ℂ) + ((v * (n : ℝ) + v / 2 : ℝ) : ℂ) * Complex.I := by
  rfl

/-- Real part of `quarterLatticePoint`. -/
@[simp]
theorem quarterLatticePoint_re (v : ℝ) (m n : ℤ) :
    (quarterLatticePoint v m n).re = v * (m : ℝ) + v / 2 := by
  rw [quarterLatticePoint_def]
  simp

/-- Imaginary part of `quarterLatticePoint`. -/
@[simp]
theorem quarterLatticePoint_im (v : ℝ) (m n : ℤ) :
    (quarterLatticePoint v m n).im = v * (n : ℝ) + v / 2 := by
  rw [quarterLatticePoint_def]
  simp

/-- Injectivity of `(m, n) ↦ quarterLatticePoint v m n` when `v ≠ 0`. -/
theorem quarterLatticePoint_inj {v : ℝ} (hv : v ≠ 0) {m₁ n₁ m₂ n₂ : ℤ}
    (h : quarterLatticePoint v m₁ n₁ = quarterLatticePoint v m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hre : v * (m₁ : ℝ) + v / 2 = v * (m₂ : ℝ) + v / 2 := by
    simpa using congrArg Complex.re h
  have him : v * (n₁ : ℝ) + v / 2 = v * (n₂ : ℝ) + v / 2 := by
    simpa using congrArg Complex.im h
  exact ⟨Int.cast_injective (mul_left_cancel₀ hv (add_right_cancel hre)),
    Int.cast_injective (mul_left_cancel₀ hv (add_right_cancel him))⟩

/-- Conjugation acts on `quarterLatticePoint v m n` by `n ↦ -n - 1`. -/
@[simp]
theorem quarterLatticePoint_conj (v : ℝ) (m n : ℤ) :
    starRingEnd ℂ (quarterLatticePoint v m n) = quarterLatticePoint v m (-n - 1) := by
  apply Complex.ext
  · simp
  · simp; ring

/-- Negation acts on `quarterLatticePoint v m n` by `(m, n) ↦ (-m - 1, -n - 1)`. -/
@[simp]
theorem quarterLatticePoint_neg (v : ℝ) (m n : ℤ) :
    -(quarterLatticePoint v m n) = quarterLatticePoint v (-m - 1) (-n - 1) := by
  apply Complex.ext <;> simp <;> ring

/-- Negative conjugation acts on `quarterLatticePoint v m n` by `m ↦ -m - 1`. -/
theorem quarterLatticePoint_neg_conj (v : ℝ) (m n : ℤ) :
    -(starRingEnd ℂ (quarterLatticePoint v m n)) = quarterLatticePoint v (-m - 1) n := by
  rw [quarterLatticePoint_conj, quarterLatticePoint_neg]
  simp

/-- First-quadrant column subset `Q₁ = {λ_{4m, n} : m, n ≥ 0}`. -/
def quarterSublatticeQ1 (v : ℝ) : Set ℂ :=
  {z | ∃ m n : ℕ, z = quarterLatticePoint v (4 * (m : ℤ)) n}

/-- Second-quadrant column subset `Q₂ = {λ_{-2 - 4m, n} : m, n ≥ 0}`. -/
def quarterSublatticeQ2 (v : ℝ) : Set ℂ :=
  {z | ∃ m n : ℕ, z = quarterLatticePoint v (-2 - 4 * (m : ℤ)) n}

/-- Third-quadrant column subset `Q₃ = {λ_{-3 - 4m, -n - 1} : m, n ≥ 0}`. -/
def quarterSublatticeQ3 (v : ℝ) : Set ℂ :=
  {z | ∃ m n : ℕ, z = quarterLatticePoint v (-3 - 4 * (m : ℤ)) (-(n : ℤ) - 1)}

/-- Fourth-quadrant column subset `Q₄ = {λ_{3 + 4m, -n - 1} : m, n ≥ 0}`. -/
def quarterSublatticeQ4 (v : ℝ) : Set ℂ :=
  {z | ∃ m n : ℕ, z = quarterLatticePoint v (3 + 4 * (m : ℤ)) (-(n : ℤ) - 1)}

/-- Quadrant-column `1/4`-sublattice `Λ' = Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄`. -/
def quarterSublattice (v : ℝ) : Set ℂ :=
  quarterSublatticeQ1 v ∪ quarterSublatticeQ2 v ∪ quarterSublatticeQ3 v ∪ quarterSublatticeQ4 v

/-- Membership characterization for `quarterSublatticeQ1`. -/
theorem mem_quarterSublatticeQ1_iff {v : ℝ} {z : ℂ} :
    z ∈ quarterSublatticeQ1 v ↔ ∃ m n : ℕ, z = quarterLatticePoint v (4 * (m : ℤ)) n := by rfl

/-- Membership characterization for `quarterSublatticeQ2`. -/
theorem mem_quarterSublatticeQ2_iff {v : ℝ} {z : ℂ} :
    z ∈ quarterSublatticeQ2 v ↔
      ∃ m n : ℕ, z = quarterLatticePoint v (-2 - 4 * (m : ℤ)) n := by rfl

/-- Membership characterization for `quarterSublatticeQ3`. -/
theorem mem_quarterSublatticeQ3_iff {v : ℝ} {z : ℂ} :
    z ∈ quarterSublatticeQ3 v ↔
      ∃ m n : ℕ, z = quarterLatticePoint v (-3 - 4 * (m : ℤ)) (-(n : ℤ) - 1) := by rfl

/-- Membership characterization for `quarterSublatticeQ4`. -/
theorem mem_quarterSublatticeQ4_iff {v : ℝ} {z : ℂ} :
    z ∈ quarterSublatticeQ4 v ↔
      ∃ m n : ℕ, z = quarterLatticePoint v (3 + 4 * (m : ℤ)) (-(n : ℤ) - 1) := by rfl

/-- Definitional equation for `quarterSublattice`. -/
theorem quarterSublattice_def (v : ℝ) :
    quarterSublattice v =
      quarterSublatticeQ1 v ∪ quarterSublatticeQ2 v ∪ quarterSublatticeQ3 v ∪
        quarterSublatticeQ4 v := by rfl

/-- Characterization of the shifted full square lattice `v (ℤ + i ℤ) + (v / 2)(1 + i)`. -/
theorem quarterSublattice_full_eq (v : ℝ) :
    ((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
        (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ) =
      {z : ℂ | ∃ m n : ℤ, z = quarterLatticePoint v m n} := by
  rw [span_int_I_mul_real_eq_set]
  ext z
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨m, n, rfl⟩, rfl⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩ <;> simp <;> ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨(v : ℂ) * ((m : ℂ) + (n : ℂ) * Complex.I), ⟨m, n, rfl⟩,
      Complex.ext ?_ ?_⟩ <;> simp <;> ring

/-- Inclusion `quarterSublattice v ⊆ v (ℤ + i ℤ) + (v / 2)(1 + i)`. -/
theorem quarterSublattice_subset_full (v : ℝ) :
    quarterSublattice v ⊆
      ((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
        (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ) := by
  rw [quarterSublattice_full_eq]
  intro z hz
  rw [quarterSublattice_def] at hz
  rcases hz with ((h1 | h2) | h3) | h4
  · obtain ⟨m, n, rfl⟩ := mem_quarterSublatticeQ1_iff.mp h1; exact ⟨4 * (m : ℤ), n, rfl⟩
  · obtain ⟨m, n, rfl⟩ := mem_quarterSublatticeQ2_iff.mp h2; exact ⟨-2 - 4 * (m : ℤ), n, rfl⟩
  · obtain ⟨m, n, rfl⟩ := mem_quarterSublatticeQ3_iff.mp h3
    exact ⟨-3 - 4 * (m : ℤ), -(n : ℤ) - 1, rfl⟩
  · obtain ⟨m, n, rfl⟩ := mem_quarterSublatticeQ4_iff.mp h4
    exact ⟨3 + 4 * (m : ℤ), -(n : ℤ) - 1, rfl⟩

private def inQuarterIdx (a b : ℤ) : Prop :=
  (0 ≤ a ∧ 0 ≤ b ∧ a % 4 = 0) ∨ (a < 0 ∧ 0 ≤ b ∧ a % 4 = 2) ∨
    (a < 0 ∧ b < 0 ∧ a % 4 = 1) ∨ (0 ≤ a ∧ b < 0 ∧ a % 4 = 3)

private def quarterTag (a b : ℤ) : Fin 4 :=
  if 0 ≤ a then
    if 0 ≤ b then
      if a % 4 = 0 then 0 else if a % 4 = 1 then 3 else if a % 4 = 2 then 2 else 1
    else
      if a % 4 = 0 then 1 else if a % 4 = 1 then 2 else if a % 4 = 2 then 3 else 0
  else
    if 0 ≤ b then
      if a % 4 = 0 then 2 else if a % 4 = 1 then 1 else if a % 4 = 2 then 0 else 3
    else
      if a % 4 = 0 then 3 else if a % 4 = 1 then 0 else if a % 4 = 2 then 1 else 2

private lemma inQuarterIdx_iff_quarterTag_eq_zero (a b : ℤ) :
    inQuarterIdx a b ↔ quarterTag a b = 0 := by
  have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm <;>
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
    simp [inQuarterIdx, quarterTag, ha, hb, hm, show ¬ a < 0 ↔ 0 ≤ a from not_lt,
      show ¬ b < 0 ↔ 0 ≤ b from not_lt] <;> omega

private lemma quarterTag_conj (a b : ℤ) :
    quarterTag a (-b - 1) = ![1, 0, 3, 2] (quarterTag a b) := by
  have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm <;>
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hb' : 0 ≤ -b - 1 <;>
    first
    | omega
    | (simp only [quarterTag, ha, hb, hb', hm, ↓reduceIte]; decide)

private lemma quarterTag_neg (a b : ℤ) :
    quarterTag (-a - 1) (-b - 1) = ![2, 3, 0, 1] (quarterTag a b) := by
  have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hm' : (-a - 1) % 4 = 3 := by omega
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
      by_cases ha' : 0 ≤ -a - 1 <;> by_cases hb' : 0 ≤ -b - 1 <;>
      first | omega | (simp only [quarterTag, ha, hb, ha', hb', hm, hm', ↓reduceIte]; decide)
  · have hm' : (-a - 1) % 4 = 2 := by omega
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
      by_cases ha' : 0 ≤ -a - 1 <;> by_cases hb' : 0 ≤ -b - 1 <;>
      first | omega | (simp only [quarterTag, ha, hb, ha', hb', hm, hm', ↓reduceIte]; decide)
  · have hm' : (-a - 1) % 4 = 1 := by omega
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
      by_cases ha' : 0 ≤ -a - 1 <;> by_cases hb' : 0 ≤ -b - 1 <;>
      first | omega | (simp only [quarterTag, ha, hb, ha', hb', hm, hm', ↓reduceIte]; decide)
  · have hm' : (-a - 1) % 4 = 0 := by omega
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
      by_cases ha' : 0 ≤ -a - 1 <;> by_cases hb' : 0 ≤ -b - 1 <;>
      first | omega | (simp only [quarterTag, ha, hb, ha', hb', hm, hm', ↓reduceIte]; decide)

private lemma quarterTag_neg_conj (a b : ℤ) :
    quarterTag (-a - 1) b = ![3, 2, 1, 0] (quarterTag a b) := by
  have h := quarterTag_conj (-a - 1) (-b - 1)
  rw [show -(-b - 1) - 1 = b by omega, quarterTag_neg] at h
  rcases (by decide : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) (quarterTag a b) with
    hq | hq | hq | hq <;>
    (rw [hq] at h ⊢; exact h.trans (by decide))

private lemma quarterLatticePoint_mem_quarterSublattice_iff {v : ℝ} (hv : v ≠ 0) (a b : ℤ) :
    quarterLatticePoint v a b ∈ quarterSublattice v ↔ quarterTag a b = 0 := by
  rw [← inQuarterIdx_iff_quarterTag_eq_zero, quarterSublattice_def]
  simp only [mem_union, mem_quarterSublatticeQ1_iff, mem_quarterSublatticeQ2_iff,
    mem_quarterSublatticeQ3_iff, mem_quarterSublatticeQ4_iff]
  constructor
  · rintro (((⟨m, n, h⟩ | ⟨m, n, h⟩) | ⟨m, n, h⟩) | ⟨m, n, h⟩)
    · obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv h; left; omega
    · obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv h; right; left; omega
    · obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv h; right; right; left; omega
    · obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv h; right; right; right; omega
  · rintro (⟨ha, hb, hmod⟩ | ⟨ha, hb, hmod⟩ | ⟨ha, hb, hmod⟩ | ⟨ha, hb, hmod⟩)
    · left; left; left
      refine ⟨(a / 4).toNat, b.toNat, ?_⟩
      congr 1 <;> omega
    · left; left; right
      refine ⟨((-2 - a) / 4).toNat, b.toNat, ?_⟩
      congr 1 <;> omega
    · left; right
      refine ⟨((-3 - a) / 4).toNat, (-b - 1).toNat, ?_⟩
      congr 1 <;> omega
    · right
      refine ⟨((a - 3) / 4).toNat, (-b - 1).toNat, ?_⟩
      congr 1 <;> omega

/-- Exact 4-way disjoint partition `Λ = Λ' ⊔ conj Λ' ⊔ (-Λ') ⊔ (-conj Λ')` for
`Λ = v (ℤ + i ℤ) + (v / 2)(1 + i)` and `Λ' = quarterSublattice v` when `v ≠ 0`. -/
theorem quarterSublattice_partition {v : ℝ} (hv : v ≠ 0) :
    let Λ : Set ℂ := ((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
      (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)
    let Λ' : Set ℂ := quarterSublattice v
    Disjoint Λ' ((starRingEnd ℂ : ℂ → ℂ) '' Λ') ∧
      Disjoint Λ' (Neg.neg '' Λ') ∧
      Disjoint Λ' (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ')) ∧
      Disjoint ((starRingEnd ℂ : ℂ → ℂ) '' Λ') (Neg.neg '' Λ') ∧
      Disjoint ((starRingEnd ℂ : ℂ → ℂ) '' Λ') (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ')) ∧
      Disjoint (Neg.neg '' Λ') (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ')) ∧
      Λ' ∪ ((starRingEnd ℂ : ℂ → ℂ) '' Λ') ∪ (Neg.neg '' Λ') ∪
        (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ')) = Λ := by
  intro Λ Λ'
  have hfull : Λ = {z : ℂ | ∃ m n : ℤ, z = quarterLatticePoint v m n} :=
    quarterSublattice_full_eq v
  have hsub : Λ' ⊆ Λ := quarterSublattice_subset_full v
  have hpt : ∀ z ∈ Λ, ∃ a b : ℤ, z = quarterLatticePoint v a b := fun z hz ↦ by
    rw [hfull] at hz; exact hz
  have hmem0 : ∀ a b : ℤ, quarterLatticePoint v a b ∈ Λ' ↔ quarterTag a b = 0 :=
    quarterLatticePoint_mem_quarterSublattice_iff hv
  have hmem1 : ∀ a b : ℤ,
      quarterLatticePoint v a b ∈ (starRingEnd ℂ : ℂ → ℂ) '' Λ' ↔ quarterTag a b = 1 := by
    intro a b
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      obtain ⟨a', b', rfl⟩ := hpt w (hsub hw)
      rw [quarterLatticePoint_conj] at hw_eq
      obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv hw_eq
      have hb' : b' = -b - 1 := by omega
      rw [ha, hb'] at hw
      have ht := (hmem0 a (-b - 1)).mp hw
      rw [quarterTag_conj] at ht
      rcases (by decide : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) (quarterTag a b) with
        hq | hq | hq | hq <;> simp [hq] at ht ⊢
    · intro h
      refine ⟨quarterLatticePoint v a (-b - 1), (hmem0 a (-b - 1)).mpr ?_, ?_⟩
      · rw [quarterTag_conj, h]; rfl
      · simp
  have hmem2 : ∀ a b : ℤ,
      quarterLatticePoint v a b ∈ Neg.neg '' Λ' ↔ quarterTag a b = 2 := by
    intro a b
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      obtain ⟨a', b', rfl⟩ := hpt w (hsub hw)
      rw [quarterLatticePoint_neg] at hw_eq
      obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv hw_eq
      have ha' : a' = -a - 1 := by omega
      have hb' : b' = -b - 1 := by omega
      rw [ha', hb'] at hw
      have ht := (hmem0 (-a - 1) (-b - 1)).mp hw
      rw [quarterTag_neg] at ht
      rcases (by decide : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) (quarterTag a b) with
        hq | hq | hq | hq <;> simp [hq] at ht ⊢
    · intro h
      refine ⟨quarterLatticePoint v (-a - 1) (-b - 1), (hmem0 (-a - 1) (-b - 1)).mpr ?_, ?_⟩
      · rw [quarterTag_neg, h]; rfl
      · simp
  have hmem3 : ∀ a b : ℤ,
      quarterLatticePoint v a b ∈ Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ') ↔
        quarterTag a b = 3 := by
    intro a b
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, hu_eq⟩
      obtain ⟨a', b', rfl⟩ := hpt u (hsub hu)
      rw [quarterLatticePoint_neg_conj] at hu_eq
      obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv hu_eq
      have ha' : a' = -a - 1 := by omega
      rw [ha', hb] at hu
      have ht := (hmem0 (-a - 1) b).mp hu
      rw [quarterTag_neg_conj] at ht
      rcases (by decide : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) (quarterTag a b) with
        hq | hq | hq | hq <;> simp [hq] at ht ⊢
    · intro h
      refine ⟨starRingEnd ℂ (quarterLatticePoint v (-a - 1) b),
        ⟨quarterLatticePoint v (-a - 1) b, (hmem0 (-a - 1) b).mpr ?_, rfl⟩, ?_⟩
      · rw [quarterTag_neg_conj, h]; rfl
      · simp
  have hsub_conj : (starRingEnd ℂ : ℂ → ℂ) '' Λ' ⊆ Λ := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, b, rfl⟩ := hpt w (hsub hw)
    rw [quarterLatticePoint_conj, hfull]
    exact ⟨a, -b - 1, rfl⟩
  have hsub_neg : Neg.neg '' Λ' ⊆ Λ := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, b, rfl⟩ := hpt w (hsub hw)
    rw [quarterLatticePoint_neg, hfull]
    exact ⟨-a - 1, -b - 1, rfl⟩
  have hsub_neg_conj : Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ') ⊆ Λ := by
    rintro _ ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨a, b, rfl⟩ := hpt u (hsub hu)
    rw [quarterLatticePoint_neg_conj, hfull]
    exact ⟨-a - 1, b, rfl⟩
  refine ⟨Set.disjoint_left.mpr fun z h1 h2 ↦ ?_, Set.disjoint_left.mpr fun z h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun z h1 h2 ↦ ?_, Set.disjoint_left.mpr fun z h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun z h1 h2 ↦ ?_, Set.disjoint_left.mpr fun z h1 h2 ↦ ?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ := hpt z (hsub h1)
    have i1 := (hmem0 a b).mp h1; have i2 := (hmem1 a b).mp h2; omega
  · obtain ⟨a, b, rfl⟩ := hpt z (hsub h1)
    have i1 := (hmem0 a b).mp h1; have i2 := (hmem2 a b).mp h2; omega
  · obtain ⟨a, b, rfl⟩ := hpt z (hsub h1)
    have i1 := (hmem0 a b).mp h1; have i2 := (hmem3 a b).mp h2; omega
  · obtain ⟨a, b, rfl⟩ := hpt z (hsub_conj h1)
    have i1 := (hmem1 a b).mp h1; have i2 := (hmem2 a b).mp h2; omega
  · obtain ⟨a, b, rfl⟩ := hpt z (hsub_conj h1)
    have i1 := (hmem1 a b).mp h1; have i2 := (hmem3 a b).mp h2; omega
  · obtain ⟨a, b, rfl⟩ := hpt z (hsub_neg h1)
    have i1 := (hmem2 a b).mp h1; have i2 := (hmem3 a b).mp h2; omega
  · ext z
    simp only [mem_union]
    constructor
    · rintro (((hz | hz) | hz) | hz)
      · exact hsub hz
      · exact hsub_conj hz
      · exact hsub_neg hz
      · exact hsub_neg_conj hz
    · intro hz
      obtain ⟨a, b, rfl⟩ := hpt z hz
      rcases (by decide : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) (quarterTag a b) with
        hq | hq | hq | hq
      · exact Or.inl (Or.inl (Or.inl ((hmem0 a b).mpr hq)))
      · exact Or.inl (Or.inl (Or.inr ((hmem1 a b).mpr hq)))
      · exact Or.inl (Or.inr ((hmem2 a b).mpr hq))
      · exact Or.inr ((hmem3 a b).mpr hq)

/-- Complement identity `Λ \ Λ' = conj Λ' ∪ (-Λ') ∪ (-conj Λ')` for `v ≠ 0`. -/
theorem quarterSublattice_sdiff_eq {v : ℝ} (hv : v ≠ 0) :
    let Λ : Set ℂ := ((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
      (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)
    let Λ' : Set ℂ := quarterSublattice v
    Λ \ Λ' = ((starRingEnd ℂ : ℂ → ℂ) '' Λ') ∪ (Neg.neg '' Λ') ∪
      (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ')) := by
  intro Λ Λ'
  obtain ⟨hd01, hd02, hd03, _, _, _, hunion⟩ := quarterSublattice_partition hv
  ext z
  simp only [Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨hzΛ, hznot⟩
    have hz' : z ∈ Λ' ∪ ((starRingEnd ℂ : ℂ → ℂ) '' Λ') ∪ (Neg.neg '' Λ') ∪
        (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ')) := hunion.symm ▸ hzΛ
    rcases hz' with ((h0 | h1) | h2) | h3
    · exact absurd h0 hznot
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  · rintro ((h1 | h2) | h3)
    · refine ⟨by dsimp only [Λ, Λ'] at h1 ⊢; rw [← hunion]; exact Or.inl (Or.inl (Or.inr h1)),
        fun h0 ↦ hd01.notMem_of_mem_left h0 h1⟩
    · refine ⟨by dsimp only [Λ, Λ'] at h2 ⊢; rw [← hunion]; exact Or.inl (Or.inr h2),
        fun h0 ↦ hd02.notMem_of_mem_left h0 h2⟩
    · refine ⟨by dsimp only [Λ, Λ'] at h3 ⊢; rw [← hunion]; exact Or.inr h3,
        fun h0 ↦ hd03.notMem_of_mem_left h0 h3⟩

private def quarterShiftIdx (k n : ℤ) : ℤ :=
  if 0 ≤ k ∧ 0 ≤ n then 4 * k
  else if k < 0 ∧ 0 ≤ n then 4 * k + 2
  else if k < 0 ∧ n < 0 then 4 * k + 1
  else 4 * k + 3

/-- `quarterSublattice v` is uniformly close (within `3 * v`) to the shifted rectangular lattice
`Complex.realMatrixLattice ![![4 * v, 0], ![0, v]]` for `0 < v`. -/
theorem isUniformlyClose_quarterSublattice_rect {v : ℝ} (hv : 0 < v) :
    IsUniformlyClose (quarterSublattice v)
      (((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
        Complex.realMatrixLattice ![![4 * v, 0], ![0, v]]) := by
  let Γ : Set ℂ := ((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
    Complex.realMatrixLattice ![![4 * v, 0], ![0, v]]
  have hmem_Γ : ∀ z : ℂ, z ∈ Γ ↔ ∃ k n : ℤ, z = quarterLatticePoint v (4 * k) n := fun z ↦ by
    simp only [Γ, mem_image]
    constructor
    · rintro ⟨w, ⟨k, n, rfl⟩, rfl⟩
      refine ⟨k, n, Complex.ext ?_ ?_⟩ <;> simp <;> ring
    · rintro ⟨k, n, rfl⟩
      refine ⟨((4 * v * (k : ℝ) + 0 * (n : ℝ) : ℝ) : ℂ) +
        ((0 * (k : ℝ) + v * (n : ℝ) : ℝ) : ℂ) * Complex.I, ⟨k, n, rfl⟩,
        Complex.ext ?_ ?_⟩ <;> simp <;> ring
  have hin_Q : ∀ k n : ℤ, inQuarterIdx (quarterShiftIdx k n) n := fun k n ↦ by
    dsimp only [inQuarterIdx, quarterShiftIdx]
    split_ifs <;> omega
  have ha_mem : ∀ p : ℤ × ℤ, quarterLatticePoint v (quarterShiftIdx p.1 p.2) p.2 ∈
      quarterSublattice v := fun p ↦
    (quarterLatticePoint_mem_quarterSublattice_iff hv.ne' _ _).mpr
      ((inQuarterIdx_iff_quarterTag_eq_zero _ _).mp (hin_Q p.1 p.2))
  have ha_bij : Function.Bijective (fun p : ℤ × ℤ ↦
      (⟨quarterLatticePoint v (quarterShiftIdx p.1 p.2) p.2, ha_mem p⟩ :
        quarterSublattice v)) := by
    constructor
    · intro p₁ p₂ h
      obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv.ne' (congrArg Subtype.val h)
      have h1 : p₁.1 = p₂.1 := by
        dsimp only [quarterShiftIdx] at ha
        split_ifs at ha <;> omega
      exact Prod.ext h1 hb
    · rintro ⟨z, hz⟩
      obtain ⟨a, b, rfl⟩ := (quarterSublattice_full_eq v) ▸ quarterSublattice_subset_full v hz
      have hidx := (inQuarterIdx_iff_quarterTag_eq_zero a b).mpr
        ((quarterLatticePoint_mem_quarterSublattice_iff hv.ne' a b).mp hz)
      dsimp only [inQuarterIdx] at hidx
      rcases hidx with ⟨ha, hb, hmod⟩ | ⟨ha, hb, hmod⟩ | ⟨ha, hb, hmod⟩ | ⟨ha, hb, hmod⟩
      · refine ⟨(a / 4, b), Subtype.ext ?_⟩
        have h1 : 0 ≤ a / 4 := Int.ediv_nonneg ha (by norm_num)
        have h2 : quarterShiftIdx (a / 4) b = a := by
          simp only [quarterShiftIdx, h1, hb, and_self, ↓reduceIte]; omega
        dsimp only; rw [h2]
      · refine ⟨((a - 2) / 4, b), Subtype.ext ?_⟩
        have h1 : (a - 2) / 4 < 0 := by omega
        have h2 : quarterShiftIdx ((a - 2) / 4) b = a := by
          simp only [quarterShiftIdx, h1, hb, and_self, ↓reduceIte, not_le.mpr h1, false_and]
          omega
        dsimp only; rw [h2]
      · refine ⟨((a - 1) / 4, b), Subtype.ext ?_⟩
        have h1 : (a - 1) / 4 < 0 := by omega
        have h2 : quarterShiftIdx ((a - 1) / 4) b = a := by
          simp only [quarterShiftIdx, h1, hb, and_self, ↓reduceIte, not_le.mpr h1,
            not_le.mpr hb, and_false]
          omega
        dsimp only; rw [h2]
      · refine ⟨((a - 3) / 4, b), Subtype.ext ?_⟩
        have h1 : 0 ≤ (a - 3) / 4 := by omega
        have h2 : quarterShiftIdx ((a - 3) / 4) b = a := by
          simp only [quarterShiftIdx, h1, not_le.mpr hb, and_false, ↓reduceIte,
            not_lt.mpr h1, false_and]
          omega
        dsimp only; rw [h2]
  have hb_mem : ∀ p : ℤ × ℤ, quarterLatticePoint v (4 * p.1) p.2 ∈ Γ := fun p ↦
    (hmem_Γ _).mpr ⟨p.1, p.2, rfl⟩
  have hb_bij : Function.Bijective (fun p : ℤ × ℤ ↦
      (⟨quarterLatticePoint v (4 * p.1) p.2, hb_mem p⟩ : Γ)) := by
    constructor
    · intro p₁ p₂ h
      obtain ⟨ha, hb⟩ := quarterLatticePoint_inj hv.ne' (congrArg Subtype.val h)
      exact Prod.ext (by omega) hb
    · rintro ⟨z, hz⟩
      obtain ⟨k, n, rfl⟩ := (hmem_Γ z).mp hz
      exact ⟨(k, n), rfl⟩
  refine isUniformlyClose_iff.mpr ⟨ℤ × ℤ, Equiv.ofBijective _ ha_bij,
    Equiv.ofBijective _ hb_bij, 3 * v, by positivity, fun p ↦ ?_⟩
  simp only [Equiv.ofBijective_apply]
  have hdiff : quarterLatticePoint v (quarterShiftIdx p.1 p.2) p.2 -
      quarterLatticePoint v (4 * p.1) p.2 =
      ((v * ((quarterShiftIdx p.1 p.2 - 4 * p.1 : ℤ) : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hv]
  have hle3 : |(quarterShiftIdx p.1 p.2 - 4 * p.1 : ℤ)| ≤ 3 := by
    dsimp only [quarterShiftIdx]
    split_ifs <;> norm_num
  have hle3r : |(quarterShiftIdx p.1 p.2 - 4 * p.1 : ℤ)| ≤ (3 : ℝ) := by exact_mod_cast hle3
  have hcast : |((quarterShiftIdx p.1 p.2 - 4 * p.1 : ℤ) : ℝ)| =
      ((|(quarterShiftIdx p.1 p.2 - 4 * p.1 : ℤ)| : ℤ) : ℝ) := by
    rw [Int.cast_abs]
  rw [hcast]
  nlinarith

/-- Exact `v`-uniform discreteness of `quarterSublattice v` for `0 < v`. -/
theorem isUniformlyDiscreteWith_quarterSublattice {v : ℝ} (hv : 0 < v) :
    Metric.IsUniformlyDiscreteWith v (quarterSublattice v) :=
  (isUniformlyDiscreteWith_shifted_squareLattice hv _).subset (quarterSublattice_subset_full v)

/-- Exact `v`-uniform discreteness of the complement `Λ \ Λ'` for `0 < v`. -/
theorem isUniformlyDiscreteWith_sdiff_quarterSublattice {v : ℝ} (hv : 0 < v) :
    Metric.IsUniformlyDiscreteWith v
      ((((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
        (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)) \
          quarterSublattice v) :=
  (isUniformlyDiscreteWith_shifted_squareLattice hv _).subset sdiff_subset

/-- Uniform distribution of the quadrant-column sublattice `Λ' = Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄` with
density `(4 * v ^ 2)⁻¹` for `0 < v`. -/
theorem isUniformlyDistributed_quarterSublattice {v : ℝ} (hv : 0 < v) :
    IsUniformlyDistributed (quarterSublattice v) (4 * v ^ 2)⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![4 * v, 0], ![0, v]]
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hrect : IsUniformlyDistributed
      (((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
        Complex.realMatrixLattice A) (4 * v ^ 2)⁻¹ := by
    rw [isUniformlyDistributed_image_add]
    have h := isUniformlyDistributed_realMatrixLattice hdet
    have harea : |A.det| = 4 * v ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show 4 * v * v - 0 * 0 = 4 * v ^ 2 by ring, abs_of_pos (by positivity)]
    rwa [harea] at h
  exact isUniformlyDistributed_of_isUniformlyClose hrect
    (isUniformlyClose_quarterSublattice_rect hv)

/-- Uniform distribution of `Λ \ Λ'` with density `3 / (4 * v ^ 2)` for `0 < v`. -/
theorem isUniformlyDistributed_sdiff_quarterSublattice {v : ℝ} (hv : 0 < v) :
    IsUniformlyDistributed
      ((((((v / 2 : ℝ) : ℂ) * (1 + Complex.I)) + ·) ''
        (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)) \
          quarterSublattice v)
      (3 / (4 * v ^ 2)) := by
  have hdiff : v⁻¹ ^ 2 - (4 * v ^ 2)⁻¹ = 3 / (4 * v ^ 2) := by
    field_simp [hv.ne']; ring
  rw [← hdiff]
  exact isUniformlyDistributed_sdiff (quarterSublattice_subset_full v)
    (isUniformlyDistributed_shifted_squareLattice hv _)
    (isUniformlyDistributed_quarterSublattice hv)

end Papers.arxiv_2308_00385
