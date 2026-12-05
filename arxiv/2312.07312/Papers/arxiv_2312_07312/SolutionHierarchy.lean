module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07312.ScalarFieldCodazziParallelR
public import Papers.arxiv_2312_07312.VacuumHarmonic

import Mathlib.Basic.Real.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Section 4 Solution-Space Hierarchy (`eq:solution-spaces`)

Formalization of the Section 4 strict solution-space hierarchy (`sec:discussion`,
`eq:solution-spaces`, `aff_inflation.tex:687-693`) of *Inflationary scenarios in an effective
polynomial affine model of gravity* (`arXiv:2312.07312v1`), under standard Lean axioms.

## Source correspondence

- `aff_inflation.tex` (`eq:solution-spaces`, `:689-693`):
  - General inclusions $\mathcal{M}_{(i)} \subseteq \mathcal{M}_{(ii)} \subseteq
    \mathcal{M}_{(iii)}$ (`solSpaceVanishing_subset_solSpaceParallel`,
    `solSpaceParallel_subset_solSpaceCodazzi`).
  - Strict inclusions $\mathcal{M}_{(i)} \subset \mathcal{M}_{(ii)} \subset
    \mathcal{M}_{(iii)}$ for both the vacuum Ricci tensor $\mathcal{R}$ on $\mathbb{R} \times S^3$
    (`vacuumRicci_solution_hierarchy_sphere3`) and the scalar-coupled tensor $\mathcal{S}$ on
    $\mathbb{R} \times \mathbb{R}^3$ (`scalarField_solution_hierarchy_euclidean3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07312

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

/-! ### 1. Solution Spaces `M_(i)`, `M_(ii)`, and `M_(iii)` (`eq:solution-spaces`) -/

section GeneralSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Solution space `M_(i)` of vanishing bilinear tensor fields `B = 0` (`eq:solution-spaces`,
`aff_inflation.tex:689`). -/
def solSpaceVanishing :
    Set (CovariantDerivative I E (fun x : M ↦ TangentSpace I x) ×
      ((x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  {p | p.2 = 0}

omit [FiniteDimensional ℝ E] in
theorem solSpaceVanishing_def :
    solSpaceVanishing (I := I) (M := M) = {p | p.2 = 0} := by rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem mem_solSpaceVanishing_iff
    (p : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) ×
      ((x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :
    p ∈ solSpaceVanishing ↔ p.2 = 0 := by rfl

/-- Solution space `M_(ii)` of parallel bilinear tensor fields `IsParallelBilin cov B`
(`eq:solution-spaces`, `aff_inflation.tex:689`). -/
def solSpaceParallel :
    Set (CovariantDerivative I E (fun x : M ↦ TangentSpace I x) ×
      ((x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  {p | IsParallelBilin p.1 p.2}

/-- Solution space `M_(iii)` of Codazzi bilinear tensor fields `IsCodazziBilin cov B`
(`eq:solution-spaces`, `aff_inflation.tex:689`). -/
def solSpaceCodazzi :
    Set (CovariantDerivative I E (fun x : M ↦ TangentSpace I x) ×
      ((x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  {p | IsCodazziBilin p.1 p.2}

theorem solSpaceParallel_def :
    solSpaceParallel (I := I) (M := M) = {p | IsParallelBilin p.1 p.2} := by rfl

theorem solSpaceCodazzi_def :
    solSpaceCodazzi (I := I) (M := M) = {p | IsCodazziBilin p.1 p.2} := by rfl

@[simp, grind =]
theorem mem_solSpaceParallel_iff
    (p : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) ×
      ((x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :
    p ∈ solSpaceParallel ↔ IsParallelBilin p.1 p.2 := by rfl

@[simp, grind =]
theorem mem_solSpaceCodazzi_iff
    (p : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) ×
      ((x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :
    p ∈ solSpaceCodazzi ↔ IsCodazziBilin p.1 p.2 := by rfl

/-- Inclusion `M_(i) ⊆ M_(ii)` (`eq:solution-spaces`, `aff_inflation.tex:689`). -/
theorem solSpaceVanishing_subset_solSpaceParallel :
    solSpaceVanishing (I := I) (M := M) ⊆ solSpaceParallel (I := I) (M := M) :=
  fun _ hp ↦ isParallelBilin_of_eq_zero hp

/-- Inclusion `M_(ii) ⊆ M_(iii)` (`eq:solution-spaces`, `aff_inflation.tex:689`). -/
theorem solSpaceParallel_subset_solSpaceCodazzi :
    solSpaceParallel (I := I) (M := M) ⊆ solSpaceCodazzi (I := I) (M := M) :=
  fun _ hp ↦ isCodazziBilin_of_isParallelBilin hp

end GeneralSpaces

/-! ### 2. Strict Vacuum and Scalar-Coupled Hierarchies (`aff_inflation.tex:689-693`) -/

section StrictHierarchies

/-- **Strict solution-space hierarchy for the vacuum Ricci tensor `R` on `ℝ × S³`
(`eq:solution-spaces`, `aff_inflation.tex:689-693`)**:
`M_(i) ⊂ M_(ii) ⊂ M_(iii)` strictly, witnessed by `g = -2 t, h = 0` (`∈ M_(i)`),
`g = sinh(2 t)/2, h = tanh` (`∈ M_(ii) \ M_(i)`), and `g = -1/2, h = 1` (`∈ M_(iii) \ M_(ii)`). -/
theorem vacuumRicci_solution_hierarchy_sphere3 :
    let S₃ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1;
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩;
    let _ : IsManifold (𝓡 3) ∞ S₃ := IsManifold.of_le (m := ∞) le_top;
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : S₃ ↦ TangentSpace (𝓡 3) y) := IsContMDiffRiemannianBundle.of_le le_top;
    let cov₁ := cosmologicalConn (I := 𝓡 3) (S := S₃) 0 (fun t ↦ -2 * t) (fun _ ↦ 0);
    let cov₂ := cosmologicalConn (I := 𝓡 3) (S := S₃) 0
      (fun s ↦ Real.sinh (2 * s) / 2) Real.tanh;
    let cov₃ := cosmologicalConn (I := 𝓡 3) (S := S₃) 0 (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1);
    let _ : ContMDiffCovariantDerivative cov₁ ∞ :=
      contMDiffCovariantDerivative_cosmologicalConn (I := 𝓡 3) (S := S₃)
        (f := 0) (g := fun t ↦ -2 * t) (h := fun _ ↦ 0)
        contDiff_const (contDiff_const.mul contDiff_id) contDiff_const;
    let _ : ContMDiffCovariantDerivative cov₂ ∞ :=
      contMDiffCovariantDerivative_cosmologicalConn (I := 𝓡 3) (S := S₃)
        (f := 0) (g := fun s ↦ Real.sinh (2 * s) / 2) (h := Real.tanh)
        contDiff_const ((Real.contDiff_sinh (n := ∞)).comp (contDiff_const.mul contDiff_id)
          |>.div_const 2) (Real.contDiff_tanh (n := ∞));
    let _ : ContMDiffCovariantDerivative cov₃ ∞ :=
      contMDiffCovariantDerivative_cosmologicalConn (I := 𝓡 3) (S := S₃)
        (f := 0) (g := fun _ ↦ (-1 / 2 : ℝ)) (h := fun _ ↦ 1)
        contDiff_const contDiff_const contDiff_const;
    let R₁ : (p : ℝ × S₃) → TangentSpace (𝓘(ℝ).prod (𝓡 3)) p →L[ℝ]
        TangentSpace (𝓘(ℝ).prod (𝓡 3)) p →L[ℝ] ℝ :=
      fun p ↦ (cov₁.ricciTensor p).toContinuousBilinearMap;
    let R₂ : (p : ℝ × S₃) → TangentSpace (𝓘(ℝ).prod (𝓡 3)) p →L[ℝ]
        TangentSpace (𝓘(ℝ).prod (𝓡 3)) p →L[ℝ] ℝ :=
      fun p ↦ (cov₂.ricciTensor p).toContinuousBilinearMap;
    let R₃ : (p : ℝ × S₃) → TangentSpace (𝓘(ℝ).prod (𝓡 3)) p →L[ℝ]
        TangentSpace (𝓘(ℝ).prod (𝓡 3)) p →L[ℝ] ℝ :=
      fun p ↦ (cov₃.ricciTensor p).toContinuousBilinearMap;
    (solSpaceVanishing (I := 𝓘(ℝ).prod (𝓡 3)) (M := ℝ × S₃) ⊂
        solSpaceParallel (I := 𝓘(ℝ).prod (𝓡 3)) (M := ℝ × S₃)) ∧
      (solSpaceParallel (I := 𝓘(ℝ).prod (𝓡 3)) (M := ℝ × S₃) ⊂
        solSpaceCodazzi (I := 𝓘(ℝ).prod (𝓡 3)) (M := ℝ × S₃)) ∧
      (cov₁, R₁) ∈ solSpaceVanishing ∧
      (cov₂, R₂) ∈ solSpaceParallel \ solSpaceVanishing ∧
      (cov₃, R₃) ∈ solSpaceCodazzi \ solSpaceParallel := by
  intro S₃ _ _ _ cov₁ cov₂ cov₃ _ _ _ R₁ R₂ R₃
  have _ := sphere3_nonempty
  have h1 := sphere3_vanishing_and_emergent_witnesses
  have hR₁ : (cov₁, R₁) ∈ solSpaceVanishing := by
    rw [mem_solSpaceVanishing_iff]; funext p; ext u v
    change (cov₁.ricciTensor p) u v = 0; rw [h1.1]; rfl
  have hg₂ : ContDiff ℝ ∞ (fun s ↦ Real.sinh (2 * s) / 2) :=
    ((Real.contDiff_sinh (n := ∞)).comp (contDiff_const.mul contDiff_id)).div_const 2
  have hh₂ : ContDiff ℝ ∞ Real.tanh := Real.contDiff_tanh (n := ∞)
  have hpar₂ : IsParallelBilin cov₂ R₂ := by
    refine (isParallelBilin_cosmologicalConn_ricci_iff (I := 𝓡 3) (S := S₃)
      hg₂ hh₂ sphere3_finrank sphere3_ricciTensor).mpr fun t ↦ ?_
    simpa [Real.sqrt_one] using parallelRicciODEs_pos_sol (c₀ := 1) one_pos 1 0 t
  have hne₂ : R₂ ≠ 0 := fun hz ↦ by
    obtain ⟨y⟩ := sphere3_nonempty
    let e₀ : TangentSpace (𝓘(ℝ).prod (𝓡 3)) ((0 : ℝ), y) :=
      (tangentSpaceProdEquiv ((0 : ℝ), y)).symm ((tangentSpaceCastModel 𝓘(ℝ) 0).symm 1, 0)
    have hval := congrArg (fun B ↦ B e₀ e₀) (congrFun hz (0, y))
    have heq := emergentRicciMetricPos_eq_ricciTensor (I := 𝓡 3) (S := S₃)
      one_pos one_ne_zero 0 sphere3_finrank sphere3_ricciTensor (0, y) e₀ e₀
    simp only [Real.sqrt_one, one_mul, mul_one, sub_zero] at heq
    have hR2_val : R₂ (0, y) e₀ e₀ = emergentRicciMetricPos (I := 𝓡 3) (S := S₃)
        one_pos one_ne_zero 0 (0, y) e₀ e₀ := by
      simpa only [R₂, LinearMap.toContinuousBilinearMap_apply] using heq.symm
    rw [hR2_val, emergentRicciMetricPos_apply] at hval
    simp only [e₀, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero, add_zero,
      mul_one, Pi.zero_apply, zero_apply] at hval
    norm_num at hval
  have h3 := proper_codazzi_ricci_sphere3
  have hm₂ : (cov₂, R₂) ∈ solSpaceParallel \ solSpaceVanishing := ⟨hpar₂, hne₂⟩
  have hm₃ : (cov₃, R₃) ∈ solSpaceCodazzi \ solSpaceParallel := ⟨h3.1, h3.2.1⟩
  exact ⟨(Set.ssubset_iff_subset_ne.mpr ⟨solSpaceVanishing_subset_solSpaceParallel, fun h ↦
      hm₂.2 (h ▸ hm₂.1)⟩),
    (Set.ssubset_iff_subset_ne.mpr ⟨solSpaceParallel_subset_solSpaceCodazzi, fun h ↦
      hm₃.2 (h ▸ hm₃.1)⟩),
    hR₁, hm₂, hm₃⟩

private lemma ricciTensor_eq_of_isLC_hierarchy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (m : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (hLC : m.IsLeviCivitaConnection cov) (x : M) :
    m.leviCivitaConnection.ricciTensor x = cov.ricciTensor x := by
  have hu {Y : Π y : M, TangentSpace I y} {y : M} (hY : MDiffAt (T% Y) y)
      (v₀ : TangentSpace I y) : cov Y y v₀ = m.leviCivitaConnection Y y v₀ :=
    hLC.uniqueness m.isLeviCivitaConnection_leviCivitaConnection hY v₀
  have hcurv (w u v : TangentSpace I x) :
      m.leviCivitaConnection.curvatureTensor x w u v = cov.curvatureTensor x w u v := by
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    rw [m.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
      cov.curvatureTensor_apply x hX hY hZ,
      m.leviCivitaConnection.curvatureOperator_apply, cov.curvatureOperator_apply]
    have hZY : (fun y ↦ m.leviCivitaConnection Z y (Y y)) = fun y ↦ cov Z y (Y y) :=
      funext fun y ↦ (hu (Y := Z) ((hZ y).mdifferentiableAt (by simp)) (Y y)).symm
    have hZX : (fun y ↦ m.leviCivitaConnection Z y (X y)) = fun y ↦ cov Z y (X y) :=
      funext fun y ↦ (hu (Y := Z) ((hZ y).mdifferentiableAt (by simp)) (X y)).symm
    have hmZY : MDiffAt (T% (fun y ↦ cov Z y (Y y))) x :=
      (cov.contMDiff_apply hY hZ).mdifferentiableAt (by simp)
    have hmZX : MDiffAt (T% (fun y ↦ cov Z y (X y))) x :=
      (cov.contMDiff_apply hX hZ).mdifferentiableAt (by simp)
    rw [hZY, hZX, ← hu (Y := fun y ↦ cov Z y (Y y)) hmZY (X x),
      ← hu (Y := fun y ↦ cov Z y (X y)) hmZX (Y x),
      ← hu (Y := Z) ((hZ x).mdifferentiableAt (by simp)) (mlieBracket I X Y x)]
  ext u v; rw [m.leviCivitaConnection.ricciTensor_apply, cov.ricciTensor_apply]
  congr 1; ext w; exact hcurv w u v

/-- **Strict solution-space hierarchy for the scalar-coupled tensor `S` (`scalarFieldBilin`) on
`ℝ × EuclideanSpace ℝ (Fin 3)` (`eq:solution-spaces`, `aff_inflation.tex:689-693`)**:
`M_(i) ⊂ M_(ii) ⊂ M_(iii)` strictly, witnessed by `scalarFieldBilin_const_h_eq_zero` (`∈ M_(i)`),
`parallel_scalarField_frw_witness` (`∈ M_(ii) \ M_(i)`), `proper_codazzi_scalarFieldBilin_witness`,
and `quintessence_codazziParallelR_witness` (`∈ M_(iii) \ M_(ii)`). -/
theorem scalarField_solution_hierarchy_euclidean3 :
    let E₃ := EuclideanSpace ℝ (Fin 3);
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E₃) ∞ E₃
        (fun y : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) y) := IsContMDiffRiemannianBundle.of_le le_top;
    let a₂ : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 / 2);
    let g₂ : ℝ → ℝ := fun t ↦ a₂ t * deriv a₂ t;
    let h₂ : ℝ → ℝ := fun t ↦ deriv a₂ t / a₂ t;
    let V₂ : ℝ → ℝ := fun s ↦ 1 + 3 * s ^ 2;
    let φ₂ : ℝ → ℝ := fun t ↦ t;
    let a₃ : ℝ → ℝ := Real.exp;
    let g₃ : ℝ → ℝ := fun t ↦ a₃ t * deriv a₃ t;
    let h₃ : ℝ → ℝ := fun t ↦ deriv a₃ t / a₃ t;
    let cov₁ := cosmologicalConn (I := 𝓘(ℝ, E₃)) (S := E₃) 0 (fun _ ↦ 0) (fun _ ↦ 1);
    let cov₂ := cosmologicalConn (I := 𝓘(ℝ, E₃)) (S := E₃) 0 g₂ h₂;
    let cov₃ := cosmologicalConn (I := 𝓘(ℝ, E₃)) (S := E₃) 0 g₃ h₃;
    let cov₄ := cosmologicalConn (I := 𝓘(ℝ, E₃)) (S := E₃) 0
      (fun τ ↦ 1 * Real.exp (2 * 1 * τ)) (fun _ ↦ 1);
    let S₁ := scalarFieldBilin (I := 𝓘(ℝ, E₃)) (S := E₃) (-3) (fun _ ↦ 1) (fun t ↦ t)
      (fun _ ↦ 0) (fun _ ↦ 1) 0;
    let S₂ := scalarFieldBilin (I := 𝓘(ℝ, E₃)) (S := E₃) (-2) V₂ φ₂ g₂ h₂ 0;
    let S₃ := scalarFieldBilin (I := 𝓘(ℝ, E₃)) (S := E₃) (-3) Real.exp id g₃ h₃ 0;
    let S₄ := scalarFieldBilin (I := 𝓘(ℝ, E₃)) (S := E₃) 3 (fun x ↦ 1 * Real.exp (-1 * x))
      (fun t ↦ 0 + (3 * 1 * 1 / 3) * t) (fun τ ↦ 1 * Real.exp (2 * 1 * τ)) (fun _ ↦ 1) 0;
    (solSpaceVanishing (I := 𝓘(ℝ).prod 𝓘(ℝ, E₃)) (M := ℝ × E₃) ⊂
        solSpaceParallel (I := 𝓘(ℝ).prod 𝓘(ℝ, E₃)) (M := ℝ × E₃)) ∧
      (solSpaceParallel (I := 𝓘(ℝ).prod 𝓘(ℝ, E₃)) (M := ℝ × E₃) ⊂
        solSpaceCodazzi (I := 𝓘(ℝ).prod 𝓘(ℝ, E₃)) (M := ℝ × E₃)) ∧
      (cov₁, S₁) ∈ solSpaceVanishing ∧
      (cov₂, S₂) ∈ solSpaceParallel \ solSpaceVanishing ∧
      (cov₃, S₃) ∈ solSpaceCodazzi \ solSpaceParallel ∧
      (cov₄, S₄) ∈ solSpaceCodazzi \ solSpaceParallel := by
  intro E₃ _ a₂ g₂ h₂ V₂ φ₂ a₃ g₃ h₃ cov₁ cov₂ cov₃ cov₄ S₁ S₂ S₃ S₄
  have hdim1 : 1 ≤ Module.finrank ℝ E₃ := by rw [euclidean3_finrank]; norm_num
  have hS₁ : (cov₁, S₁) ∈ solSpaceVanishing := by
    rw [mem_solSpaceVanishing_iff]
    simpa [S₁] using scalarFieldBilin_const_h_eq_zero (I := 𝓘(ℝ, E₃)) (S := E₃) hdim1
      (C := -3) (κ := 0) (φ₀ := 0) (g₀ := 0) (h₀ := 1) (s := 1) (V := fun _ ↦ 1)
      (by norm_num) one_ne_zero (Or.inl rfl) (fun _ ↦ one_ne_zero)
  have hp₂ := parallel_scalarField_frw_witness
  have hS₂_ne : S₂ ≠ 0 := fun hz ↦ by
    have ha₂_cd : ContDiff ℝ ∞ a₂ := (contDiff_id.pow 2 |>.div_const 2).exp
    have ha₂_ne : ∀ t, a₂ t ≠ 0 := fun _ ↦ Real.exp_ne_zero _
    let m := frwMetric (I := 𝓘(ℝ, E₃)) (S := E₃) a₂ ha₂_cd ha₂_ne
    have hg₂_cd : ContDiff ℝ ∞ g₂ := ha₂_cd.mul (ha₂_cd.deriv' (n := ∞))
    have hh₂_cd : ContDiff ℝ ∞ h₂ := (ha₂_cd.deriv' (n := ∞)).div ha₂_cd ha₂_ne
    have _ := contMDiffCovariantDerivative_cosmologicalConn (I := 𝓘(ℝ, E₃)) (S := E₃)
      (f := 0) contDiff_const hg₂_cd hh₂_cd
    have hLC := (frwMetric_isLeviCivitaConnection (I := 𝓘(ℝ, E₃)) (S := E₃) hdim1 ha₂_cd
      ha₂_ne).mpr (fun _ ↦ ⟨rfl, rfl⟩)
    let p : ℝ × E₃ := (0, 0)
    let e₀ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E₃)) p :=
      (tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) 0).symm 1, 0)
    have hric : m.leviCivitaConnection.ricciTensor p = cov₂.ricciTensor p :=
      ricciTensor_eq_of_isLC_hierarchy m cov₂ hLC p
    have hmS := hp₂.2.1 p e₀ e₀
    rw [manifoldS_apply, hric] at hmS
    have hsb := scalarFieldBilin_eq_ricciTensor_sub (I := 𝓘(ℝ, E₃)) (S := E₃) (-2) V₂
      hg₂_cd hh₂_cd euclidean3_finrank euclidean3_ricciTensor (p := p) differentiableAt_id e₀ e₀
    change S₂ p e₀ e₀ = _ at hsb
    have hS₂_eq : S₂ p e₀ e₀ = 1 * m p e₀ e₀ := hsb.trans hmS
    rw [hz, Pi.zero_apply, zero_apply, frwMetric_apply] at hS₂_eq
    simp only [e₀, p, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero,
      add_zero, mul_one] at hS₂_eq
    norm_num at hS₂_eq
  have hp₃ := proper_codazzi_scalarFieldBilin_witness (I := 𝓘(ℝ, E₃)) (S := E₃) hdim1
  have hp₄ := quintessence_codazziParallelR_witness
  have hm₂ : (cov₂, S₂) ∈ solSpaceParallel \ solSpaceVanishing := ⟨hp₂.1, hS₂_ne⟩
  have hm₃ : (cov₃, S₃) ∈ solSpaceCodazzi \ solSpaceParallel := ⟨hp₃.2.1, hp₃.2.2⟩
  have hm₄ : (cov₄, S₄) ∈ solSpaceCodazzi \ solSpaceParallel := ⟨hp₄.2.1, hp₄.2.2.2⟩
  exact ⟨(Set.ssubset_iff_subset_ne.mpr ⟨solSpaceVanishing_subset_solSpaceParallel, fun h ↦
      hm₂.2 (h ▸ hm₂.1)⟩),
    (Set.ssubset_iff_subset_ne.mpr ⟨solSpaceParallel_subset_solSpaceCodazzi, fun h ↦
      hm₃.2 (h ▸ hm₃.1)⟩),
    hS₁, hm₂, hm₃, hm₄⟩

end StrictHierarchies

end Papers.arxiv_2312_07312

end

end
