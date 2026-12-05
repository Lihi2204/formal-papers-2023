module

public import Papers.arxiv_2310_06206.HomothetyGroup

import PaperLib.Topology.Instances.AddCircle
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Topology.Circle.AddCircle

/-!
# Complex Homothetic Projections and Rigidity of Unbounded Convex Projections

This module formalizes Section 4 projection reconstruction (Lemma 5), line-projection
homothety characterization (Lemma 6), and the main projection theorem (Theorem 3)
for Arocha–Bracho–Montejano,
*Complex homothetic sections and projections through a Helly type theorem for cosets of
$\mathbb{S}^1$* (`main.tex`), together with cone-rigidity results
for unbounded closed convex sets, a dimension-zero counterexample to Lemma 5, and
non-degenerate unbounded-convex and finite witnesses in `EuclideanSpace ℂ (Fin 3)`.

## Main declarations

- **Dimension-zero counterexample (Lemma 5)**:
  `lemA_counterexample_dim_zero`.
- **Line-projection reconstruction (Lemma 5)**:
  `lemA_convex_closure_on_submodule`, `lemA_convex_closure_general`, `lemA_convex_general`,
  `lemA_finite_general`, `lemA_finite_closure_general`, `lemA_closure`, `lemA`.
- **Line-projection homothety characterization (Lemma 6)**:
  `lemI_subgroup_general`, `lemI_set_general`, `lemI_closure_set_general`,
  `lemI_subgroup`, `lemI_set`, `lemI_closure_set`, `lemI`.
- **Cone rigidity for unbounded closed convex sets**:
  `cone_invariant_of_isClosed_convex_exists_norm_gt_one`,
  `cone_invariant_on_line_of_isClosed_convex_exists_norm_gt_one`.
- **Main projection theorem (Theorem 3)**:
  `mainproj`, `mainproj_convex`, `mainproj_finite`.
- **Concrete witnesses in `EuclideanSpace ℂ (Fin 3)`**:
  `convexProjWitness₁`, `convexProjWitness₂`, `mainproj_convex_witness`,
  `finiteProjWitness₁`, `finiteProjWitness₂`, `mainproj_finite_witness`.

## Source correspondence

- `main.tex`:
  - Lemma 5 (lines 287–296): `lemA`, `lemA_closure`, `lemA_convex_closure_general`,
    `lemA_convex_general`, `lemA_convex_closure_on_submodule`, `lemA_finite_general`,
    `lemA_finite_closure_general`.
  - Lemma 6 (lines 298–315): `lemI`, `lemI_subgroup`, `lemI_set`, `lemI_closure_set`,
    `lemI_subgroup_general`, `lemI_set_general`, `lemI_closure_set_general`.
  - Theorem 3 (lines 134–140, proof lines 319–332): `mainproj`, `mainproj_convex`,
    `mainproj_finite`, using `cone_invariant_of_isClosed_convex_exists_norm_gt_one` and
    `cone_invariant_on_line_of_isClosed_convex_exists_norm_gt_one`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2310_06206

/-! ### Basic projection, normalization, and scaling helpers -/

section Helpers

private lemma convex_real_smul_complex {E : Type*} [AddCommGroup E] [Module ℂ E]
    {s : Set E} (hs : Convex ℝ s) (c : ℂ) : Convex ℝ (c • s) := by
  let f : E →ₗ[ℝ] E := (c • LinearMap.id (R := ℂ) (M := E)).restrictScalars ℝ
  have himg : f '' s = c • s := by
    ext x
    simp [f, Set.mem_smul_set]
  rw [← himg]
  exact hs.linear_image f

private lemma complex_smul_image_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Δ : Submodule ℂ E) [Δ.HasOrthogonalProjection] (c : ℂ) (K : Set E) :
    c • (Δ.starProjection '' K) = Δ.starProjection '' (c • K) := by
  ext y
  simp only [Set.mem_smul_set, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, ⟨x, hx, rfl⟩, (smul_starProjection Δ c x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Δ.starProjection x, ⟨x, hx, rfl⟩, smul_starProjection Δ c x⟩

private lemma circle_smul_image_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Δ : Submodule ℂ E) [Δ.HasOrthogonalProjection] (z : Circle) (K : Set E) :
    z • (Δ.starProjection '' K) = Δ.starProjection '' (z • K) := by
  rw [Circle.smul_def, complex_smul_image_proj, ← Circle.smul_def]

private lemma isClosed_smul_circle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Set E} (hK : IsClosed K) (z : Circle) : IsClosed (z • K) :=
  Circle.smul_def z K ▸ hK.smul_of_ne_zero z.coe_ne_zero

private lemma convex_smul_circle {E : Type*} [AddCommGroup E] [Module ℂ E]
    {K : Set E} (hK : Convex ℝ K) (z : Circle) : Convex ℝ (z • K) :=
  Circle.smul_def z K ▸ convex_real_smul_complex hK (z : ℂ)

private lemma finite_smul_circle {E : Type*} [AddCommGroup E] [Module ℂ E]
    {K : Set E} (hK : K.Finite) (z : Circle) : (z • K).Finite :=
  Circle.smul_def z K ▸ hK.smul_set

private lemma nontrivial_euclidean_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℂ (Fin n)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨⟨EuclideanSpace.single i0 (1 : ℂ), 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i0) h
  simp [i0] at h0

private noncomputable def unitCircleOfNeZero {z : ℂ} (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne'])⟩

private lemma unitCircleOfNeZero_mul_norm {z : ℂ} (hz : z ≠ 0) :
    (unitCircleOfNeZero hz : ℂ) * (‖z‖ : ℂ) = z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  simp [unitCircleOfNeZero, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

end Helpers

/-! ### Dimension-zero counterexample and line-projection reconstruction (Lemma 5) -/

section LemmaA

/-- Counterexample demonstrating that Lemma 5 requires ambient dimension `n ≥ 1`: in
`EuclideanSpace ℂ (Fin 0)`, `∅` and `{0}` are both closed convex and finite, have vacuously equal
orthogonal projections onto all 1-dimensional complex subspaces (since none exist), yet `∅ ≠ {0}`.
-/
theorem lemA_counterexample_dim_zero :
    (IsClosed (∅ : Set (EuclideanSpace ℂ (Fin 0))) ∧
        Convex ℝ (∅ : Set (EuclideanSpace ℂ (Fin 0))) ∧
        IsClosed ({0} : Set (EuclideanSpace ℂ (Fin 0))) ∧
        Convex ℝ ({0} : Set (EuclideanSpace ℂ (Fin 0)))) ∧
      ((∅ : Set (EuclideanSpace ℂ (Fin 0))).Finite ∧
        ({0} : Set (EuclideanSpace ℂ (Fin 0))).Finite) ∧
      (∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin 0)), Module.finrank ℂ L = 1 →
        L.starProjection '' (∅ : Set (EuclideanSpace ℂ (Fin 0))) =
          L.starProjection '' ({0} : Set (EuclideanSpace ℂ (Fin 0)))) ∧
      (∅ : Set (EuclideanSpace ℂ (Fin 0))) ≠ {0} := by
  refine ⟨⟨isClosed_empty, convex_empty, isClosed_singleton, convex_singleton 0⟩,
    ⟨Set.finite_empty, Set.finite_singleton 0⟩, ?_, Set.empty_ne_singleton 0⟩
  intro L hL
  have hle : Module.finrank ℂ L ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 0)) :=
    Submodule.finrank_le L
  rw [finrank_euclideanSpace_fin, hL] at hle
  omega

private lemma lemA_convex_closure_subset_on_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Λ : Submodule ℂ E} [Λ.HasOrthogonalProjection]
    (hΛ : Λ ≠ ⊥) {S₁ S₂ : Set E} (hS₁_sub : S₁ ⊆ (Λ : Set E)) (hS₂_sub : S₂ ⊆ (Λ : Set E))
    (hS₂c : IsClosed S₂) (hS₂v : Convex ℝ S₂)
    (hproj : ∀ (L : Submodule ℂ E) [L.HasOrthogonalProjection],
      L ≤ Λ → Module.finrank ℂ L = 1 →
        closure (L.starProjection '' S₁) ⊆ closure (L.starProjection '' S₂)) :
    S₁ ⊆ S₂ := by
  intro x hx₁
  by_contra hx₂
  rcases S₂.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · obtain ⟨w, hwΛ, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΛ
    have hempty := hproj (ℂ ∙ w) ((Submodule.span_singleton_le_iff_mem w Λ).mpr hwΛ)
      (finrank_span_singleton hw0) (subset_closure ⟨x, hx₁, rfl⟩)
    simp at hempty
  · obtain ⟨f, u, hsep₂, hsepx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hS₂v hS₂c hx₂
    have hsepx' : u < (f x).re := hsepx
    let v : E := (InnerProductSpace.toDual ℂ E).symm f
    let vΛ : E := Λ.starProjection v
    have hvΛ_mem : vΛ ∈ Λ := Submodule.starProjection_apply_mem Λ v
    have hf_eq_inner : ∀ y ∈ Λ, f y = inner ℂ vΛ y := fun y hy ↦ by
      calc f y = inner ℂ v y := (InnerProductSpace.toDual_symm_apply (x := y) (y := f)).symm
        _ = inner ℂ v (Λ.starProjection y) := by rw [Submodule.starProjection_eq_self_iff.mpr hy]
        _ = inner ℂ vΛ y := (Submodule.inner_starProjection_left_eq_right Λ v y).symm
    have hvΛ_ne : vΛ ≠ 0 := by
      intro h0
      have hfx0 : f x = 0 := by rw [hf_eq_inner x (hS₁_sub hx₁), h0, inner_zero_left]
      have hfy0 : f y₀ = 0 := by rw [hf_eq_inner y₀ (hS₂_sub hy₀), h0, inner_zero_left]
      have hlt1 : (f y₀).re < u := hsep₂ y₀ hy₀
      rw [hfy0] at hlt1
      rw [hfx0] at hsepx'
      linarith
    let L : Submodule ℂ E := ℂ ∙ vΛ
    have hL_le : L ≤ Λ := (Submodule.span_singleton_le_iff_mem vΛ Λ).mpr hvΛ_mem
    have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hvΛ_ne
    have hf_proj : ∀ w ∈ Λ, f (L.starProjection w) = f w := fun w hw ↦ by
      have hLw : L.starProjection w ∈ Λ := hL_le (Submodule.starProjection_apply_mem L w)
      rw [hf_eq_inner _ hLw, ← Submodule.inner_starProjection_left_eq_right L vΛ w,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self vΛ),
        ← hf_eq_inner w hw]
    have hclosed_half : IsClosed {z : E | (f z).re ≤ u} :=
      isClosed_Iic.preimage (Complex.continuous_re.comp f.continuous)
    have hsub₂ : L.starProjection '' S₂ ⊆ {z : E | (f z).re ≤ u} := by
      rintro _ ⟨a, ha, rfl⟩
      change (f (L.starProjection a)).re ≤ u
      rw [hf_proj a (hS₂_sub ha)]
      exact (hsep₂ a ha).le
    have hclos₂ : closure (L.starProjection '' S₂) ⊆ {z : E | (f z).re ≤ u} :=
      closure_minimal hsub₂ hclosed_half
    have hle : (f (L.starProjection x)).re ≤ u :=
      hclos₂ (hproj L hL_le hL_dim (subset_closure ⟨x, hx₁, rfl⟩))
    rw [hf_proj x (hS₁_sub hx₁)] at hle
    linarith

/-- Two closed real-convex subsets of a nontrivial closed subspace `Λ` of a complex Hilbert space
whose projections onto every 1-dimensional subspace of `Λ` have equal closures must be equal. -/
theorem lemA_convex_closure_on_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Λ : Submodule ℂ E} [Λ.HasOrthogonalProjection]
    (hΛ : Λ ≠ ⊥) {S₁ S₂ : Set E} (hS₁_sub : S₁ ⊆ (Λ : Set E)) (hS₂_sub : S₂ ⊆ (Λ : Set E))
    (hS₁c : IsClosed S₁) (hS₁v : Convex ℝ S₁)
    (hS₂c : IsClosed S₂) (hS₂v : Convex ℝ S₂)
    (hproj : ∀ (L : Submodule ℂ E) [L.HasOrthogonalProjection],
      L ≤ Λ → Module.finrank ℂ L = 1 →
        closure (L.starProjection '' S₁) = closure (L.starProjection '' S₂)) :
    S₁ = S₂ :=
  Set.Subset.antisymm
    (lemA_convex_closure_subset_on_submodule hΛ hS₁_sub hS₂_sub hS₂c hS₂v
      fun L _ hL_le hL_dim ↦ (hproj L hL_le hL_dim).subset)
    (lemA_convex_closure_subset_on_submodule hΛ hS₂_sub hS₁_sub hS₁c hS₁v
      fun L _ hL_le hL_dim ↦ (hproj L hL_le hL_dim).symm.subset)

/-- Two closed real-convex subsets of a nontrivial complex Hilbert space whose orthogonal
projections onto every 1-dimensional complex line have equal closures must be equal. -/
theorem lemA_convex_closure_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {K₁ K₂ : Set E}
    (hK₁c : IsClosed K₁) (hK₁v : Convex ℝ K₁) (hK₂c : IsClosed K₂) (hK₂v : Convex ℝ K₂)
    (hproj : ∀ (L : Submodule ℂ E) [L.HasOrthogonalProjection], Module.finrank ℂ L = 1 →
      closure (L.starProjection '' K₁) = closure (L.starProjection '' K₂)) :
    K₁ = K₂ :=
  lemA_convex_closure_on_submodule (Λ := ⊤) top_ne_bot (Set.subset_univ K₁) (Set.subset_univ K₂)
    hK₁c hK₁v hK₂c hK₂v fun L _ _ hL_dim ↦ hproj L hL_dim

/-- Two closed real-convex subsets of a nontrivial complex Hilbert space with equal orthogonal
projections onto every 1-dimensional complex line are equal. -/
theorem lemA_convex_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {K₁ K₂ : Set E}
    (hK₁c : IsClosed K₁) (hK₁v : Convex ℝ K₁) (hK₂c : IsClosed K₂) (hK₂v : Convex ℝ K₂)
    (hproj : ∀ (L : Submodule ℂ E) [L.HasOrthogonalProjection], Module.finrank ℂ L = 1 →
      L.starProjection '' K₁ = L.starProjection '' K₂) :
    K₁ = K₂ :=
  lemA_convex_closure_general hK₁c hK₁v hK₂c hK₂v fun L _ hL ↦ congrArg closure (hproj L hL)

private lemma exists_ne_zero_forall_apply_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [Nontrivial E] (s : Finset (StrongDual ℂ E))
    (hs : ∀ f ∈ s, f ≠ 0) : ∃ v : E, v ≠ 0 ∧ ∀ f ∈ s, f v ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨v, hv, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert f s _ ih =>
    obtain ⟨v, _, hvs⟩ := ih fun g hg ↦ hs g (Finset.mem_insert_of_mem hg)
    have hf0 : f ≠ 0 := hs f (Finset.mem_insert_self f s)
    obtain ⟨w, hw⟩ : ∃ w : E, f w ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (ContinuousLinearMap.ext h)
    let bad : Finset ℂ := insert (-(f v) / f w) (s.image fun g ↦ -(g v) / g w)
    obtain ⟨c, -, hc_bad⟩ :=
      (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).exists_notMem_finset bad
    have hfv_ne : f (v + c • w) ≠ 0 := by
      intro h0
      rw [map_add, map_smul, smul_eq_mul] at h0
      have hc_eq : c = -(f v) / f w := eq_div_of_mul_eq hw (by linear_combination h0)
      exact hc_bad (Finset.mem_insert.mpr (Or.inl hc_eq))
    refine ⟨v + c • w, fun h0 ↦ hfv_ne (by rw [h0, map_zero]), fun g hg ↦ ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hgs
    · exact hfv_ne
    · intro h0
      rw [map_add, map_smul, smul_eq_mul] at h0
      by_cases hgw : g w = 0
      · rw [hgw, mul_zero, add_zero] at h0
        exact hvs g hgs h0
      · have hc_eq : c = -(g v) / g w := eq_div_of_mul_eq hgw (by linear_combination h0)
        exact hc_bad (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g, hgs, hc_eq.symm⟩))

/-- Two finite subsets of a nontrivial complex inner product space (not assumed complete or
finite-dimensional) with equal orthogonal projections onto every 1-dimensional complex line are
equal. -/
theorem lemA_finite_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] {K₁ K₂ : Set E} (hK₁ : K₁.Finite) (hK₂ : K₂.Finite)
    (hproj : ∀ (L : Submodule ℂ E) [L.HasOrthogonalProjection], Module.finrank ℂ L = 1 →
      L.starProjection '' K₁ = L.starProjection '' K₂) :
    K₁ = K₂ := by
  classical
  let T : Finset E := (hK₁.union hK₂).toFinset
  let s : Finset (StrongDual ℂ E) :=
    ((T ×ˢ T).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ InnerProductSpace.toDualMap ℂ E (p.1 - p.2)
  have hs : ∀ f ∈ s, f ≠ 0 := by
    rintro f hf
    obtain ⟨⟨y, z⟩, hpairs, rfl⟩ := Finset.mem_image.mp hf
    have hyz : y ≠ z := (Finset.mem_filter.mp hpairs).2
    intro h0
    have heval := DFunLike.congr_fun h0 (y - z)
    simp only [InnerProductSpace.toDualMap_apply_apply, zero_apply,
      inner_self_eq_zero, sub_eq_zero] at heval
    exact hyz heval
  obtain ⟨v, hv0, hvs⟩ := exists_ne_zero_forall_apply_ne_zero s hs
  let L : Submodule ℂ E := ℂ ∙ v
  have hinj : Set.InjOn L.starProjection (K₁ ∪ K₂) := by
    intro y hy z hz hproj_eq
    by_contra hyz
    have hyT : y ∈ T := (hK₁.union hK₂).mem_toFinset.mpr hy
    have hzT : z ∈ T := (hK₁.union hK₂).mem_toFinset.mpr hz
    have hmem_s : InnerProductSpace.toDualMap ℂ E (y - z) ∈ s :=
      Finset.mem_image.mpr ⟨(y, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyT, hzT⟩, hyz⟩,
        rfl⟩
    have hsub_proj : L.starProjection (y - z) = 0 := by rw [map_sub, hproj_eq, sub_self]
    have horth : y - z ∈ Lᗮ := (Submodule.starProjection_apply_eq_zero_iff L).mp hsub_proj
    exact hvs _ hmem_s ((Submodule.mem_orthogonal' L (y - z)).mp horth v
      (Submodule.mem_span_singleton_self v))
  have heq := hproj L (finrank_span_singleton hv0)
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx₁
    have hmem : L.starProjection x ∈ L.starProjection '' K₂ := heq ▸ ⟨x, hx₁, rfl⟩
    obtain ⟨y, hy₂, hy_eq⟩ := hmem
    exact hinj (Or.inl hx₁) (Or.inr hy₂) hy_eq.symm ▸ hy₂
  · intro y hy₂
    have hmem : L.starProjection y ∈ L.starProjection '' K₁ := heq.symm ▸ ⟨y, hy₂, rfl⟩
    obtain ⟨x, hx₁, hx_eq⟩ := hmem
    exact hinj (Or.inr hy₂) (Or.inl hx₁) hx_eq.symm ▸ hx₁

/-- Closure form of `lemA_finite_general`. -/
theorem lemA_finite_closure_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] {K₁ K₂ : Set E} (hK₁ : K₁.Finite) (hK₂ : K₂.Finite)
    (hproj : ∀ (L : Submodule ℂ E) [L.HasOrthogonalProjection], Module.finrank ℂ L = 1 →
      closure (L.starProjection '' K₁) = closure (L.starProjection '' K₂)) :
    K₁ = K₂ :=
  lemA_finite_general hK₁ hK₂ fun L _ hL ↦ by
    have h1 : IsClosed (L.starProjection '' K₁) := (hK₁.image L.starProjection).isClosed
    have h2 : IsClosed (L.starProjection '' K₂) := (hK₂.image L.starProjection).isClosed
    have hc := hproj L hL
    rwa [h1.closure_eq, h2.closure_eq] at hc

/-- Closure-of-projections reconstruction lemma (Lemma 5) in `EuclideanSpace ℂ (Fin n)`
for `n ≥ 1`: two sets `K₁, K₂` that are either both closed and real-convex or both finite are equal
if the closures of their orthogonal projections onto every complex line coincide. -/
theorem lemA_closure {n : ℕ} (hn : 1 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite))
    (hproj : ∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ L = 1 →
      closure (L.starProjection '' K₁) = closure (L.starProjection '' K₂)) :
    K₁ = K₂ := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclidean_of_one_le hn
  rcases hpair with ⟨h1c, h1v, h2c, h2v⟩ | ⟨h1f, h2f⟩
  · exact lemA_convex_closure_general h1c h1v h2c h2v fun L _ hL ↦ hproj L hL
  · exact lemA_finite_closure_general h1f h2f fun L _ hL ↦ hproj L hL

/-- Line-projection reconstruction lemma (Lemma 5) in `EuclideanSpace ℂ (Fin n)` for
`n ≥ 1`: two sets `K₁, K₂` that are either both closed and real-convex or both finite are equal if
their orthogonal projections onto every complex line coincide. -/
theorem lemA {n : ℕ} (hn : 1 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite))
    (hproj : ∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ L = 1 →
      L.starProjection '' K₁ = L.starProjection '' K₂) :
    K₁ = K₂ :=
  lemA_closure hn hpair fun L hL ↦ congrArg closure (hproj L hL)

end LemmaA

/-! ### Line-projection homothety characterization (Lemma 6) -/

section LemmaI

/-- Unconditional closure-of-projection characterization of `homothetySet` on a nontrivial complex
Hilbert space. -/
theorem lemI_closure_set_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {K₁ K₂ : Set E}
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite)) :
    homothetySet K₁ K₂ =
      ⋂ L : {L : ClosedSubmodule ℂ E // Module.finrank ℂ L = 1},
        homothetySet (closure ((L.1 : Submodule ℂ E).starProjection '' K₁))
          (closure ((L.1 : Submodule ℂ E).starProjection '' K₂)) := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun L ↦
      homothetySet_subset_closure_image_starProjection (L.1 : Submodule ℂ E) K₁ K₂) ?_
  intro z hz
  rw [Set.mem_iInter] at hz
  rw [mem_homothetySet_iff]
  have hproj : ∀ (L : Submodule ℂ E) [L.HasOrthogonalProjection], Module.finrank ℂ L = 1 →
      closure (L.starProjection '' (z • K₁)) = closure (L.starProjection '' K₂) := by
    intro L _ hL
    have hL_closed : IsClosed (L : Set E) := by
      have hfin : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
      exact L.isClosed_of_finiteDimensional
    let Lc : {M : ClosedSubmodule ℂ E // Module.finrank ℂ M = 1} := ⟨⟨L, hL_closed⟩, hL⟩
    have hzL := hz Lc
    rw [mem_homothetySet_iff] at hzL
    have hproj_eq : L.starProjection = (Lc.1 : Submodule ℂ E).starProjection := by congr 1
    rw [hproj_eq, ← circle_smul_image_proj (Lc.1 : Submodule ℂ E) z K₁]
    rw [Circle.smul_def, closure_smul₀' z.coe_ne_zero, ← Circle.smul_def, hzL]
  rcases hpair with ⟨h1c, h1v, h2c, h2v⟩ | ⟨h1f, h2f⟩
  · exact lemA_convex_closure_general (isClosed_smul_circle h1c z) (convex_smul_circle h1v z)
      h2c h2v hproj
  · exact lemA_finite_closure_general (finite_smul_circle h1f z) h2f hproj

/-- Unconditional line-projection characterization of `homothetySet` on a nontrivial complex Hilbert
space. -/
theorem lemI_set_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {K₁ K₂ : Set E}
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite)) :
    homothetySet K₁ K₂ =
      ⋂ L : {L : ClosedSubmodule ℂ E // Module.finrank ℂ L = 1},
        homothetySet ((L.1 : Submodule ℂ E).starProjection '' K₁)
          ((L.1 : Submodule ℂ E).starProjection '' K₂) := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun L ↦
      homothetySet_subset_image_starProjection (L.1 : Submodule ℂ E) K₁ K₂) ?_
  intro z hz
  rw [Set.mem_iInter] at hz
  rw [lemI_closure_set_general hpair, Set.mem_iInter]
  intro L
  have hzL := hz L
  rw [mem_homothetySet_iff] at hzL ⊢
  rw [Circle.smul_def, ← closure_smul₀' z.coe_ne_zero, ← Circle.smul_def, hzL]

/-- Line-projection characterization of `homothetySubgroup` on a nontrivial complex Hilbert
space. -/
theorem lemI_subgroup_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {K : Set E}
    (hK : (IsClosed K ∧ Convex ℝ K) ∨ K.Finite) :
    homothetySubgroup K =
      ⨅ L : {L : ClosedSubmodule ℂ E // Module.finrank ℂ L = 1},
        homothetySubgroup ((L.1 : Submodule ℂ E).starProjection '' K) := by
  have hpair : (IsClosed K ∧ Convex ℝ K ∧ IsClosed K ∧ Convex ℝ K) ∨ (K.Finite ∧ K.Finite) :=
    hK.elim (fun ⟨hc, hv⟩ ↦ Or.inl ⟨hc, hv, hc, hv⟩) (fun hf ↦ Or.inr ⟨hf, hf⟩)
  ext z
  simpa [homothetySet_self, Subgroup.mem_iInf] using Set.ext_iff.mp (lemI_set_general hpair) z

/-- Closure-of-projection characterization of `homothetySet` in `EuclideanSpace ℂ (Fin n)`
(`n ≥ 1`), proved unconditionally without assuming `homothetySet K₁ K₂` is nonempty. -/
theorem lemI_closure_set {n : ℕ} (hn : 1 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite)) :
    homothetySet K₁ K₂ =
      ⋂ L : {L : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // Module.finrank ℂ L = 1},
        homothetySet (closure (L.1.starProjection '' K₁)) (closure (L.1.starProjection '' K₂)) := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun L ↦ homothetySet_subset_closure_image_starProjection L.1 K₁ K₂) ?_
  intro z hz
  rw [Set.mem_iInter] at hz
  rw [mem_homothetySet_iff]
  have hproj : ∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ L = 1 →
      closure (L.starProjection '' (z • K₁)) = closure (L.starProjection '' K₂) := by
    intro L hL
    have hzL := hz ⟨L, hL⟩
    rw [mem_homothetySet_iff] at hzL
    rw [← circle_smul_image_proj L z K₁, Circle.smul_def, closure_smul₀' z.coe_ne_zero,
      ← Circle.smul_def, hzL]
  rcases hpair with ⟨h1c, h1v, h2c, h2v⟩ | ⟨h1f, h2f⟩
  · exact lemA_closure hn (Or.inl ⟨isClosed_smul_circle h1c z, convex_smul_circle h1v z, h2c, h2v⟩)
      hproj
  · exact lemA_closure hn (Or.inr ⟨finite_smul_circle h1f z, h2f⟩) hproj

/-- Unconditional line-projection characterization of `homothetySet` in `EuclideanSpace ℂ (Fin n)`
for `n ≥ 1`. -/
theorem lemI_set {n : ℕ} (hn : 1 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite)) :
    homothetySet K₁ K₂ =
      ⋂ L : {L : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // Module.finrank ℂ L = 1},
        homothetySet (L.1.starProjection '' K₁) (L.1.starProjection '' K₂) := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun L ↦ homothetySet_subset_image_starProjection L.1 K₁ K₂) ?_
  intro z hz
  rw [Set.mem_iInter] at hz
  rw [lemI_closure_set hn hpair, Set.mem_iInter]
  intro L
  have hzL := hz L
  rw [mem_homothetySet_iff] at hzL ⊢
  rw [Circle.smul_def, ← closure_smul₀' z.coe_ne_zero, ← Circle.smul_def, hzL]

/-- Line-projection characterization of `homothetySubgroup` in `EuclideanSpace ℂ (Fin n)` for
`n ≥ 1`. -/
theorem lemI_subgroup {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℂ (Fin n))}
    (hK : (IsClosed K ∧ Convex ℝ K) ∨ K.Finite) :
    homothetySubgroup K =
      ⨅ L : {L : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // Module.finrank ℂ L = 1},
        homothetySubgroup (L.1.starProjection '' K) := by
  have hpair : (IsClosed K ∧ Convex ℝ K ∧ IsClosed K ∧ Convex ℝ K) ∨ (K.Finite ∧ K.Finite) :=
    hK.elim (fun ⟨hc, hv⟩ ↦ Or.inl ⟨hc, hv, hc, hv⟩) (fun hf ↦ Or.inr ⟨hf, hf⟩)
  ext z
  simpa [homothetySet_self, Subgroup.mem_iInf] using Set.ext_iff.mp (lemI_set hn hpair) z

/-- Line-projection homothety lemma (Lemma 6) in `EuclideanSpace ℂ (Fin n)` (`n ≥ 3`):
both `homothetySubgroup K` and `homothetySet K₁ K₂` are determined unconditionally by all
1-dimensional orthogonal projections. -/
theorem lemI {n : ℕ} (hn : 3 ≤ n) {K K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hK : (IsClosed K ∧ Convex ℝ K) ∨ K.Finite)
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite)) :
    homothetySubgroup K =
        (⨅ L : {L : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // Module.finrank ℂ L = 1},
          homothetySubgroup (L.1.starProjection '' K)) ∧
      homothetySet K₁ K₂ =
        (⋂ L : {L : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // Module.finrank ℂ L = 1},
          homothetySet (L.1.starProjection '' K₁) (L.1.starProjection '' K₂)) :=
  ⟨lemI_subgroup (by omega) hK, lemI_set (by omega) hpair⟩

end LemmaI

/-! ### Cone rigidity on `ℂ` and 1-dimensional complex subspaces -/

section ConeRigidity

private lemma zero_mem_of_isClosed_smul_norm_gt_one {A : Set ℂ} (hAc : IsClosed A)
    (hne : (A \ {0}).Nonempty) {ζ : ℂ} (hζ : 1 < ‖ζ‖) (hinv : ζ • A = A) :
    (0 : ℂ) ∈ A := by
  obtain ⟨a, ha, -⟩ := hne
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hζ; norm_num at hζ
  have hinv' : ζ⁻¹ • A = A := by nth_rw 1 [← hinv]; exact inv_smul_smul₀ hζ0 A
  have hseq : ∀ m : ℕ, (ζ⁻¹) ^ m • a ∈ A := fun m ↦ by
    induction m with
    | zero => simpa using ha
    | succ m ih => rw [pow_succ', mul_smul, ← hinv']; exact Set.smul_mem_smul_set ih
  have hnorm_lt : ‖ζ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
  have htend : Filter.Tendsto (fun m : ℕ ↦ (ζ⁻¹) ^ m • a) Filter.atTop (nhds (0 : ℂ)) := by
    simpa [smul_eq_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_lt).mul_const a
  exact hAc.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)

private lemma cone_invariant_finite_order {A : Set ℂ} (hAv : Convex ℝ A) (h0 : (0 : ℂ) ∈ A)
    {ζ : ℂ} (hζ : 1 < ‖ζ‖) (hinv : ζ • A = A) {u : Circle} (hu_eq : (u : ℂ) * (‖ζ‖ : ℂ) = ζ)
    (hord : orderOf u ≠ 0) :
    ∀ r : ℝ, 0 < r → (r : ℂ) • A = A := by
  set d : ℕ := orderOf u
  have hζ_pow : ζ ^ d = ((‖ζ‖ ^ d : ℝ) : ℂ) := by
    calc ζ ^ d = ((u : ℂ) * (‖ζ‖ : ℂ)) ^ d := by rw [hu_eq]
      _ = ((u ^ d : Circle) : ℂ) * (‖ζ‖ : ℂ) ^ d := by rw [mul_pow, Circle.coe_pow]
      _ = ((‖ζ‖ ^ d : ℝ) : ℂ) := by
        rw [pow_orderOf_eq_one u, Circle.coe_one, one_mul, Complex.ofReal_pow]
  have hpow_ζ : ∀ m : ℕ, ζ ^ m • A = A := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, hinv, ih]
  have hsub_all : ∀ r : ℝ, 0 < r → (r : ℂ) • A ⊆ A := fun r hr ↦ by
    have hRd_gt : 1 < ‖ζ‖ ^ d := one_lt_pow₀ hζ hord
    obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hRd_gt).eventually_ge_atTop r |>.exists
    set s : ℝ := (‖ζ‖ ^ d) ^ k
    have hs_pos : 0 < s := pow_pos (pow_pos (zero_lt_one.trans hζ) d) k
    have hs_smul : (s : ℂ) • A = A := by
      rw [show (s : ℂ) = ζ ^ (d * k) by rw [pow_mul, hζ_pow, ← Complex.ofReal_pow]]
      exact hpow_ζ (d * k)
    rintro _ ⟨x, hx, rfl⟩
    have hmem : (r / s) • ((s : ℂ) • x) ∈ A := hAv.smul_mem_of_zero_mem h0
      (hs_smul ▸ Set.smul_mem_smul_set hx) ⟨div_nonneg hr.le hs_pos.le, (div_le_one hs_pos).mpr hk⟩
    have heq : (r / s) • ((s : ℂ) • x) = (r : ℂ) • x := by
      rw [Complex.real_smul, smul_eq_mul, smul_eq_mul]
      push_cast
      rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
    dsimp only; rw [← heq]; exact hmem
  intro r hr
  refine Set.Subset.antisymm (hsub_all r hr) fun x hx ↦ ?_
  refine ⟨((r⁻¹ : ℝ) : ℂ) • x, hsub_all r⁻¹ (inv_pos.mpr hr) ⟨x, hx, rfl⟩, ?_⟩
  dsimp only
  rw [← mul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]

private lemma cramer_coeff_bound {a₁ a₂ w₁ w₂ M Δ : ℝ} (hM : 0 < M)
    (hΔ : (7 / 8 : ℝ) * (M * M) < Δ)
    (ha₁ : |a₁| ≤ 17 * M / 16) (ha₂ : |a₂| ≤ M / 16)
    (hw₁ : |w₁| ≤ 3 * M / 16) (hw₂ : |w₂| ≤ 3 * M / 16) :
    |(w₁ * a₁ - a₂ * w₂) / Δ| < 1 / 2 := by
  have hΔ_pos : 0 < Δ := lt_trans (by positivity) hΔ
  have hp1 : |w₁| * |a₁| ≤ (3 * M / 16) * (17 * M / 16) :=
    mul_le_mul hw₁ ha₁ (abs_nonneg _) (by positivity)
  have hp2 : |a₂| * |w₂| ≤ (M / 16) * (3 * M / 16) :=
    mul_le_mul ha₂ hw₂ (abs_nonneg _) (by positivity)
  have hnum : |w₁ * a₁ - a₂ * w₂| ≤ (54 / 256 : ℝ) * (M * M) := by
    have htri := abs_sub (w₁ * a₁) (a₂ * w₂); rw [abs_mul, abs_mul] at htri; linarith
  rw [abs_div, abs_of_pos hΔ_pos, div_lt_iff₀ hΔ_pos]
  have hMM : 0 < M * M := mul_pos hM hM
  linarith

private lemma dense_tail_powers_circle {u : Circle} (hord : orderOf u = 0) (N : ℕ) :
    Dense (Set.range fun n : ℕ ↦ u ^ (N + n)) := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let α : UnitAddCircle := e.symm u
  have hα_apply : AddCircle.toCircle α = u :=
    (AddCircle.homeomorphCircle_apply one_ne_zero α).symm.trans (e.apply_symm_apply u)
  have hα_ord : ∀ n : ℕ, 1 ≤ n → n • α ≠ 0 := fun n hn h0 ↦
    orderOf_eq_zero_iff'.mp hord n hn (by
      rw [← hα_apply, ← AddCircle.toCircle_nsmul, h0, AddCircle.toCircle_zero])
  have hdense_add : Dense (Set.range fun n : ℕ ↦ N • α + n • α) :=
    AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr
      (addOrderOf_eq_zero_iff'.mpr hα_ord) (N • α)
  refine (e.surjective.denseRange.dense_image e.continuous hdense_add).mono ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨n, ?_⟩
  dsimp only
  rw [AddCircle.homeomorphCircle_apply, ← add_nsmul, AddCircle.toCircle_nsmul, hα_apply]

private lemma approx_circle_target_mem {A : Set ℂ} (hAv : Convex ℝ A) (h0 : (0 : ℂ) ∈ A)
    {a : ℂ} (ha : a ∈ A) (ha0 : a ≠ 0) {ζ : ℂ} (hζ : 1 < ‖ζ‖) (hinv : ζ • A = A)
    {u : Circle} (hu_eq : (u : ℂ) * (‖ζ‖ : ℂ) = ζ) (hord : orderOf u = 0)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : M ≤ ‖ζ‖ ^ N * ‖a‖) (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ v ∈ A, ‖v - (M : ℂ) * w‖ < M / 16 := by
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let w_unit : Circle := unitCircleOfNeZero ha0
  let w_tgt : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  let tgt : Circle := w_tgt * w_unit⁻¹
  obtain ⟨_, hball, ⟨n, rfl⟩⟩ := (dense_tail_powers_circle hord N).inter_open_nonempty
    (Metric.ball tgt (1 / 16)) Metric.isOpen_ball ⟨tgt, Metric.mem_ball_self (by norm_num)⟩
  have hdist : ‖((u ^ (N + n) : Circle) : ℂ) - (tgt : ℂ)‖ < 1 / 16 := by
    rw [← Complex.dist_eq]
    exact Metric.mem_ball.mp hball
  have hnorm_diff : ‖((u ^ (N + n) * w_unit : Circle) : ℂ) - w‖ < 1 / 16 := by
    have htgt_mul : (tgt : ℂ) * (w_unit : ℂ) = w := by
      rw [← Circle.coe_mul]
      change ((w_tgt * w_unit⁻¹ * w_unit : Circle) : ℂ) = w
      rw [inv_mul_cancel_right]
    have hmul : ((u ^ (N + n) * w_unit : Circle) : ℂ) - w =
        (((u ^ (N + n) : Circle) : ℂ) - (tgt : ℂ)) * (w_unit : ℂ) := by
      rw [Circle.coe_mul, sub_mul, htgt_mul]
    rw [hmul, norm_mul, Circle.norm_coe, mul_one]
    exact hdist
  have hζ_pow_mem : ζ ^ (N + n) • a ∈ A := by
    have hpow_ζ : ∀ m : ℕ, ζ ^ m • A = A := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, mul_smul, hinv, ih]
    rw [← hpow_ζ (N + n)]
    exact Set.smul_mem_smul_set ha
  let S : ℝ := ‖ζ‖ ^ (N + n) * ‖a‖
  have hS_ge : M ≤ S :=
    hN.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hζ.le (Nat.le_add_right N n))
      ha_norm.le)
  have hS_pos : 0 < S := lt_of_lt_of_le hM hS_ge
  let v : ℂ := (M / S) • (ζ ^ (N + n) • a)
  have hv_mem : v ∈ A := hAv.smul_mem_of_zero_mem h0 hζ_pow_mem
    ⟨div_nonneg hM.le hS_pos.le, (div_le_one hS_pos).mpr hS_ge⟩
  have hv_eq : v = (M : ℂ) * ((u ^ (N + n) * w_unit : Circle) : ℂ) := by
    have hζ_pow_eq : ζ ^ (N + n) = ((u ^ (N + n) : Circle) : ℂ) * (‖ζ‖ : ℂ) ^ (N + n) := by
      conv_lhs => rw [← hu_eq]
      rw [mul_pow, Circle.coe_pow]
    have ha_eq : a = (w_unit : ℂ) * (‖a‖ : ℂ) := (unitCircleOfNeZero_mul_norm ha0).symm
    have hS0 : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
    dsimp [v]
    rw [hζ_pow_eq, ha_eq]
    push_cast
    calc (M : ℂ) / (S : ℂ) * ((((u ^ (N + n) : Circle) : ℂ) * (‖ζ‖ : ℂ) ^ (N + n)) *
          ((w_unit : ℂ) * (‖a‖ : ℂ)))
        = ((M : ℂ) * (((u ^ (N + n) : Circle) : ℂ) * (w_unit : ℂ))) *
            (((‖ζ‖ : ℂ) ^ (N + n) * (‖a‖ : ℂ)) / (S : ℂ)) := by ring
      _ = (M : ℂ) * ((u ^ (N + n) * w_unit : Circle) : ℂ) := by
        have hSc : (‖ζ‖ : ℂ) ^ (N + n) * (‖a‖ : ℂ) = (S : ℂ) := by dsimp [S]; push_cast; rfl
        rw [hSc, div_self hS0, mul_one, Circle.coe_mul]
  refine ⟨v, hv_mem, ?_⟩
  rw [hv_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  calc M * ‖((u ^ (N + n) * w_unit : Circle) : ℂ) - w‖ < M * (1 / 16) :=
        mul_lt_mul_of_pos_left hnorm_diff hM
    _ = M / 16 := by ring

private lemma univ_of_infinite_order {A : Set ℂ} (hAv : Convex ℝ A) (h0 : (0 : ℂ) ∈ A)
    {a : ℂ} (ha : a ∈ A) (ha0 : a ≠ 0) {ζ : ℂ} (hζ : 1 < ‖ζ‖) (hinv : ζ • A = A)
    {u : Circle} (hu_eq : (u : ℂ) * (‖ζ‖ : ℂ) = ζ) (hord : orderOf u = 0) :
    A = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro p
  set M : ℝ := 8 * (‖p‖ + 1)
  have hM : 0 < M := by positivity
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  obtain ⟨N, hN_ge⟩ :=
    (tendsto_pow_atTop_atTop_of_one_lt hζ).eventually_ge_atTop (M / ‖a‖) |>.exists
  have hapx := fun w hw ↦ approx_circle_target_mem hAv h0 ha ha0 hζ hinv hu_eq hord hM
    ((div_le_iff₀ ha_norm).mp hN_ge) w hw
  obtain ⟨v₀, hv₀, h0_err⟩ := hapx 1 (by simp)
  obtain ⟨v₁, hv₁, h1_err⟩ := hapx Complex.I Complex.norm_I
  obtain ⟨v₂, hv₂, h2_err⟩ := hapx (-1) (by simp)
  obtain ⟨v₃, hv₃, h3_err⟩ := hapx (-Complex.I) (by simp)
  let m : ℂ := (v₀ + v₁ + v₂ + v₃) / 4
  let d₁ : ℂ := (v₀ - v₂) / 2
  let d₂ : ℂ := (v₁ - v₃) / 2
  let w : ℂ := p - m
  have h0' : ‖v₀ - (M : ℂ)‖ < M / 16 := by simpa using h0_err
  have hm_norm : ‖m‖ < M / 16 := by
    have hm_eq : m = ((v₀ - M) + (v₁ - M * Complex.I) + (v₂ - M * (-1)) +
        (v₃ - M * (-Complex.I))) / 4 := by dsimp [m]; ring
    rw [hm_eq, norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le
      ((v₀ - M) + (v₁ - M * Complex.I) + (v₂ - M * (-1))) (v₃ - M * (-Complex.I))
    have h2 := norm_add_le ((v₀ - M) + (v₁ - M * Complex.I)) (v₂ - M * (-1))
    have h3 := norm_add_le (v₀ - M) (v₁ - M * Complex.I)
    linarith
  have hw_norm : ‖w‖ < 3 * M / 16 := by
    have hp_lt : ‖p‖ < M / 8 := by dsimp [M]; linarith
    have htri := norm_sub_le p m
    linarith
  have hd₁_err : ‖d₁ - M‖ < M / 16 := by
    have h_eq : d₁ - M = ((v₀ - M) - (v₂ - M * (-1))) / 2 := by dsimp [d₁]; ring
    rw [h_eq, norm_div, Complex.norm_ofNat]
    have htri := norm_sub_le (v₀ - M) (v₂ - M * (-1))
    linarith
  have hd₂_err : ‖d₂ - M * Complex.I‖ < M / 16 := by
    have h_eq : d₂ - M * Complex.I = ((v₁ - M * Complex.I) - (v₃ - M * (-Complex.I))) / 2 := by
      dsimp [d₂]; ring
    rw [h_eq, norm_div, Complex.norm_ofNat]
    have htri := norm_sub_le (v₁ - M * Complex.I) (v₃ - M * (-Complex.I))
    linarith
  have hw_re : |w.re| ≤ 3 * M / 16 := (Complex.abs_re_le_norm w).trans hw_norm.le
  have hw_im : |w.im| ≤ 3 * M / 16 := (Complex.abs_im_le_norm w).trans hw_norm.le
  have hd₁_re_err : |d₁.re - M| < M / 16 :=
    (Complex.abs_re_le_norm (d₁ - M)).trans_lt (by simpa using hd₁_err)
  have hd₁_im_err : |d₁.im| < M / 16 := by
    simpa using (Complex.abs_im_le_norm (d₁ - M)).trans_lt hd₁_err
  have hd₂_re_err : |d₂.re| < M / 16 := by
    simpa using (Complex.abs_re_le_norm (d₂ - M * Complex.I)).trans_lt hd₂_err
  have hd₂_im_err : |d₂.im - M| < M / 16 := by
    simpa using (Complex.abs_im_le_norm (d₂ - M * Complex.I)).trans_lt hd₂_err
  have hd₁_re_abs : |d₁.re| ≤ 17 * M / 16 := abs_le.mpr (by
    have h := abs_lt.mp hd₁_re_err; constructor <;> linarith)
  have hd₂_im_abs : |d₂.im| ≤ 17 * M / 16 := abs_le.mpr (by
    have h := abs_lt.mp hd₂_im_err; constructor <;> linarith)
  let Δ : ℝ := d₁.re * d₂.im - d₂.re * d₁.im
  have hΔ_gt : (7 / 8 : ℝ) * (M * M) < Δ := by
    have h1 := mul_lt_mul'' (by linarith [(abs_lt.mp hd₁_re_err).1] : 15 * M / 16 < d₁.re)
      (by linarith [(abs_lt.mp hd₂_im_err).1] : 15 * M / 16 < d₂.im) (by positivity) (by positivity)
    have h2 : |d₂.re * d₁.im| < (M / 16) * (M / 16) := by
      rw [abs_mul]; exact mul_lt_mul'' hd₂_re_err hd₁_im_err (abs_nonneg _) (abs_nonneg _)
    have h2' := (abs_lt.mp h2).2
    dsimp [Δ]; linarith
  have hΔ_ne : Δ ≠ 0 := (lt_trans (by positivity) hΔ_gt).ne'
  let t₁ : ℝ := (w.re * d₂.im - d₂.re * w.im) / Δ
  let t₂ : ℝ := (d₁.re * w.im - w.re * d₁.im) / Δ
  have ht₁_abs := abs_lt.mp (cramer_coeff_bound hM hΔ_gt hd₂_im_abs hd₂_re_err.le hw_re hw_im)
  have ht₂_bound : |t₂| < 1 / 2 := by
    have h := cramer_coeff_bound hM hΔ_gt hd₁_re_abs hd₁_im_err.le hw_im hw_re
    have hnum_eq : |d₁.re * w.im - w.re * d₁.im| = |w.im * d₁.re - d₁.im * w.re| := by
      rw [mul_comm d₁.re w.im, mul_comm w.re d₁.im]
    dsimp [t₂]
    rwa [abs_div, hnum_eq, ← abs_div]
  have ht₂_abs := abs_lt.mp ht₂_bound
  let u₁ : ℂ := (1 / 2 + t₁) • v₀ + (1 / 2 - t₁) • v₂
  let u₂ : ℂ := (1 / 2 + t₂) • v₁ + (1 / 2 - t₂) • v₃
  have hu₁ : u₁ ∈ A := hAv hv₀ hv₂ (by linarith) (by linarith) (by ring)
  have hu₂ : u₂ ∈ A := hAv hv₁ hv₃ (by linarith) (by linarith) (by ring)
  have hp_combo : p = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ := by
    have hc₁ : t₁ * d₁.re + t₂ * d₂.re = w.re := by
      dsimp [t₁, t₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ_ne]
      dsimp [Δ]; ring
    have hc₂ : t₁ * d₁.im + t₂ * d₂.im = w.im := by
      dsimp [t₁, t₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ_ne]
      dsimp [Δ]; ring
    have hw_eq : (t₁ : ℝ) • d₁ + (t₂ : ℝ) • d₂ = w := by
      apply Complex.ext <;> simpa [Complex.real_smul] using ‹_›
    have hcomb : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ = m + ((t₁ : ℝ) • d₁ + (t₂ : ℝ) • d₂) := by
      dsimp [u₁, u₂, m, d₁, d₂]; push_cast; ring
    rw [hcomb, hw_eq]
    dsimp [w]; ring
  rw [hp_combo]
  exact hAv hu₁ hu₂ (by norm_num) (by norm_num) (by norm_num)

/-- **Cone rigidity on `ℂ`**: if `A ⊆ ℂ` is closed, `ℝ`-convex, contains a nonzero point, and is
invariant under multiplication by some `ζ : ℂ` with `1 < ‖ζ‖`, then `A` is invariant under all
positive real dilations `(r : ℂ) • A = A`. -/
theorem cone_invariant_of_isClosed_convex_exists_norm_gt_one {A : Set ℂ}
    (hAc : IsClosed A) (hAv : Convex ℝ A) (hne : (A \ {0}).Nonempty)
    {ζ : ℂ} (hζ : 1 < ‖ζ‖) (hinv : ζ • A = A) :
    ∀ r : ℝ, 0 < r → (r : ℂ) • A = A := by
  have h0 : (0 : ℂ) ∈ A := zero_mem_of_isClosed_smul_norm_gt_one hAc hne hζ hinv
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hζ; norm_num at hζ
  let u : Circle := unitCircleOfNeZero hζ0
  have hu_eq : (u : ℂ) * (‖ζ‖ : ℂ) = ζ := unitCircleOfNeZero_mul_norm hζ0
  by_cases hord : orderOf u = 0
  · obtain ⟨a, ha, ha_ne⟩ := hne
    have huniv : A = Set.univ :=
      univ_of_infinite_order hAv h0 ha (by simpa using ha_ne) hζ hinv hu_eq hord
    intro r hr
    rw [huniv]
    ext x
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨(r⁻¹ : ℂ) • x, Set.mem_univ _, ?_⟩⟩
    dsimp only
    rw [← mul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
  · exact cone_invariant_finite_order hAv h0 hζ hinv hu_eq hord

/-- Lift of `cone_invariant_of_isClosed_convex_exists_norm_gt_one` to any 1-dimensional complex
subspace `L`. -/
theorem cone_invariant_on_line_of_isClosed_convex_exists_norm_gt_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Submodule ℂ E}
    (hL : Module.finrank ℂ L = 1) {K : Set E} (hK_sub : K ⊆ (L : Set E))
    (hKc : IsClosed K) (hKv : Convex ℝ K) (hne : (K \ {0}).Nonempty)
    {ζ : ℂ} (hζ : 1 < ‖ζ‖) (hinv : ζ • K = K) :
    ∀ r : ℝ, 0 < r → (r : ℂ) • K = K := by
  have hL_ne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL; omega
  obtain ⟨v₀, hv₀L, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
  have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀0
  let u₀ : E := (‖v₀‖⁻¹ : ℂ) • v₀
  have hu₀L : u₀ ∈ L := L.smul_mem _ hv₀L
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv₀_norm.le,
      inv_mul_cancel₀ hv₀_norm.ne']
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  let φ : ℂ →ₗᵢ[ℂ] E :=
    { toLinearMap :=
        { toFun := fun c ↦ c • u₀
          map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ u₀
          map_smul' := fun c₁ c₂ ↦ smul_assoc c₁ c₂ u₀ }
      norm_map' := fun c ↦ by simp [norm_smul, hu₀_norm] }
  have hφ_range : Set.range φ = (L : Set E) := by
    have hfin : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
    have hspan_eq : ℂ ∙ u₀ = L :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u₀ L).mpr hu₀L)
        (by rw [finrank_span_singleton hu₀_ne, hL])
    ext x
    rw [Set.mem_range]
    change (∃ c, c • u₀ = x) ↔ x ∈ (L : Set E)
    rw [SetLike.mem_coe, ← hspan_eq, Submodule.mem_span_singleton]
  let A : Set ℂ := φ ⁻¹' K
  have hAne : (A \ {0}).Nonempty := by
    obtain ⟨x, hxK, hx0⟩ := hne
    obtain ⟨c, rfl⟩ := hφ_range.symm ▸ hK_sub hxK
    refine ⟨c, hxK, fun hc0 ↦ hx0 ?_⟩
    rw [Set.mem_singleton_iff.mp hc0, map_zero, Set.mem_singleton_iff]
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hζ; norm_num at hζ
  have hAinv : ζ • A = A := by
    ext c
    simp only [A, Set.mem_smul_set_iff_inv_smul_mem₀ hζ0, Set.mem_preimage]
    rw [φ.map_smul ζ⁻¹ c, ← Set.mem_smul_set_iff_inv_smul_mem₀ hζ0, hinv]
  have hA_cone := cone_invariant_of_isClosed_convex_exists_norm_gt_one
    (hKc.preimage φ.continuous) (hKv.linear_preimage (φ.toLinearMap.restrictScalars ℝ))
    hAne hζ hAinv
  have hK_eq : K = φ '' A := by
    ext x
    simp only [A, Set.mem_image, Set.mem_preimage]
    exact ⟨fun hx ↦ let ⟨c, hc⟩ := hφ_range.symm ▸ hK_sub hx; ⟨c, hc ▸ hx, hc⟩,
      fun ⟨c, hc, hcx⟩ ↦ hcx ▸ hc⟩
  intro r hr
  rw [hK_eq]
  have himg : (r : ℂ) • (φ '' A) = φ '' ((r : ℂ) • A) := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_image]
    exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, h⟩ ↦ ⟨(r : ℂ) • c, ⟨c, hc, rfl⟩, h ▸ (φ.map_smul (r : ℂ) c)⟩,
      fun ⟨_, ⟨c, hc, rfl⟩, h⟩ ↦ ⟨φ c, ⟨c, hc, rfl⟩, h ▸ (φ.map_smul (r : ℂ) c).symm⟩⟩
  rw [himg, hA_cone r hr]

end ConeRigidity

/-! ### Main projection theorem (Theorem 3) -/

section MainProj

private lemma not_coneInvariant_of_finite_of_diff_singleton_nonempty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Set E} (hAf : A.Finite)
    (hne : (A \ {0}).Nonempty) :
    ¬ (∀ r : ℝ, 0 < r → (r : ℂ) • A = A) := by
  intro hcone
  obtain ⟨a, ha, ha0⟩ := hne
  have ha_ne : a ≠ 0 := by simpa using ha0
  have hmem : ∀ m : ℕ, ((m + 1 : ℝ) : ℂ) • a ∈ A := fun m ↦ by
    rw [← hcone (m + 1 : ℝ) (by positivity)]
    exact Set.smul_mem_smul_set ha
  have hinj : Function.Injective (fun m : ℕ ↦ ((m + 1 : ℝ) : ℂ) • a) := by
    intro m₁ m₂ heq
    have hnorm := congrArg norm heq
    dsimp only at hnorm
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hnorm
    have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    have hreal : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := (mul_left_inj' ha_norm.ne').mp hnorm
    exact_mod_cast (by linarith : (m₁ : ℝ) = m₂)
  exact (Set.infinite_range_of_injective hinj) (hAf.subset (Set.range_subset_iff.mpr hmem))

private lemma norm_eq_or_coneInvariant_of_smul_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {L : Submodule ℂ E} (hL : Module.finrank ℂ L = 1)
    {A : Set E} (hA_sub : A ⊆ (L : Set E))
    (hA_type : (IsClosed A ∧ Convex ℝ A) ∨ A.Finite)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (heq : z₁ • A = z₂ • A) :
    ‖z₁‖ = ‖z₂‖ ∨ (∀ r : ℝ, 0 < r → (r : ℂ) • A = A) := by
  by_cases hnorm : ‖z₁‖ = ‖z₂‖
  · exact Or.inl hnorm
  · right
    by_cases hne : (A \ {0}).Nonempty
    · have hswap : ∀ {w₁ w₂ : ℂ}, w₁ ≠ 0 → ‖w₁‖ < ‖w₂‖ → w₁ • A = w₂ • A →
          ∀ r : ℝ, 0 < r → (r : ℂ) • A = A := fun {w₁ w₂} hw₁ hlt hweq ↦ by
        let ζ : ℂ := w₂ / w₁
        have hζ : 1 < ‖ζ‖ := by rw [norm_div, one_lt_div (norm_pos_iff.mpr hw₁)]; exact hlt
        have hinv : ζ • A = A := by
          calc ζ • A = w₁⁻¹ • (w₂ • A) := by simp [ζ, div_eq_inv_mul, mul_smul]
            _ = w₁⁻¹ • (w₁ • A) := by rw [← hweq]
            _ = A := inv_smul_smul₀ hw₁ A
        rcases hA_type with ⟨hAc, hAv⟩ | hAf
        · exact cone_invariant_on_line_of_isClosed_convex_exists_norm_gt_one hL hA_sub hAc hAv hne
            hζ hinv
        · exfalso
          obtain ⟨a, ha, ha0⟩ := hne
          have hpow : ∀ k : ℕ, ζ ^ k • A = A := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, mul_smul, hinv, ih]
          have hinj : Function.Injective (fun m : ℕ ↦ ζ ^ m • a) := fun m₁ m₂ heq_m ↦ by
            have hn_eq := congrArg norm heq_m
            rw [norm_smul, norm_smul, norm_pow, norm_pow] at hn_eq
            have hpow_eq := (mul_left_inj' (norm_pos_iff.mpr (by simpa using ha0)).ne').mp hn_eq
            exact (pow_right_strictMono₀ hζ).injective hpow_eq
          exact (Set.infinite_range_of_injective hinj)
            (hAf.subset (Set.range_subset_iff.mpr fun m ↦ hpow m ▸ Set.smul_mem_smul_set ha))
      rcases lt_or_gt_of_ne hnorm with hlt | hgt
      · exact hswap hz₁ hlt heq
      · exact hswap hz₂ hgt heq.symm
    · intro r hr
      have hsub : A ⊆ {0} := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hne)
      rcases Set.subset_singleton_iff_eq.mp hsub with rfl | rfl
      · simp
      · simp

private lemma smul_image_starProjection_eq_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U Δ : Submodule ℂ E} [U.HasOrthogonalProjection]
    [Δ.HasOrthogonalProjection] (hU : U ≤ Δ) (K : Set E) :
    U.starProjection '' (Δ.starProjection '' K) = U.starProjection '' K := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx,
      (DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hU) x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Δ.starProjection x, ⟨x, hx, rfl⟩,
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hU) x⟩

private lemma closure_image_closure_starProjection_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U Δ : Submodule ℂ E} [U.HasOrthogonalProjection]
    [Δ.HasOrthogonalProjection] (hU : U ≤ Δ) (K : Set E) :
    closure (U.starProjection '' closure (Δ.starProjection '' K)) =
      closure (U.starProjection '' K) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_closure
    have himg := image_closure_subset_closure_image U.starProjection.continuous
      (s := Δ.starProjection '' K)
    rwa [smul_image_starProjection_eq_of_le hU K] at himg
  · refine closure_mono ?_
    rw [← smul_image_starProjection_eq_of_le hU K]
    exact Set.image_mono subset_closure

private lemma mainproj_starProjection_eq_singleton_zero_iff {n : ℕ}
    {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hK₁_ne : K₁.Nonempty) (hy₀ : ∃ y₀ ∈ K₂, y₀ ≠ 0)
    (hproj : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • (Λ.starProjection '' K₁) = Λ.starProjection '' K₂)
    {Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hΛ : Module.finrank ℂ Λ = 2) :
    Λ.starProjection '' K₁ = {0} ↔ Λ.starProjection '' K₂ = {0} := by
  constructor
  · intro h1
    obtain ⟨z, hz⟩ := hproj Λ hΛ
    rw [← hz, h1]
    simp
  · intro h2
    by_contra h1_ne
    obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := hy₀
    have hy₀_proj : Λ.starProjection y₀ = 0 := by
      have hmem : Λ.starProjection y₀ ∈ ({0} : Set (EuclideanSpace ℂ (Fin n))) :=
        h2 ▸ ⟨y₀, hy₀_mem, rfl⟩
      simpa using hmem
    have hy₀_orth : y₀ ∈ Λᗮ := (Submodule.starProjection_apply_eq_zero_iff Λ).mp hy₀_proj
    have h1_exists : ∃ a ∈ K₁, Λ.starProjection a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h1_ne
      ext w
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨a, ha, hwa⟩ ↦ hwa ▸ hall a ha,
        fun hw ↦ ⟨hK₁_ne.some, hK₁_ne.some_mem, by rw [hall _ hK₁_ne.some_mem, hw]⟩⟩
    obtain ⟨a, ha, ha_proj_ne⟩ := h1_exists
    obtain ⟨L₁, L₂, hL₁_dim, hL₂_dim, hL₁_le, hL₂_le, _, hsplit⟩ :=
      orthogonal_line_split_of_finrank_eq_two hΛ
    have h_or : L₁.starProjection a ≠ 0 ∨ L₂.starProjection a ≠ 0 := by
      by_contra hboth; push Not at hboth; exact ha_proj_ne ((hsplit a).mpr hboth)
    have hbranch : ∀ (L : Submodule ℂ (EuclideanSpace ℂ (Fin n))),
        Module.finrank ℂ L = 1 → L ≤ Λ → L.starProjection a ≠ 0 → False :=
        fun L hL_dim hL_le hLa_ne ↦ by
      have hy₀_notMem : y₀ ∉ L := fun hyL ↦
        hy₀_ne (inner_self_eq_zero.mp (hy₀_orth y₀ (hL_le hyL)))
      let Δ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := L ⊔ (ℂ ∙ y₀)
      have hΔ_dim : Module.finrank ℂ Δ = 2 := by
        rw [Submodule.finrank_sup_span_singleton hy₀_notMem, hL_dim]
      obtain ⟨zΔ, hzΔ⟩ := hproj Δ hΔ_dim
      have hzΔ_ne : zΔ ≠ 0 := by
        intro hz0
        have heq_y := congrArg (fun S ↦ (ℂ ∙ y₀).starProjection '' S) hzΔ
        rw [← complex_smul_image_proj (ℂ ∙ y₀) zΔ,
          smul_image_starProjection_eq_of_le (le_sup_right : ℂ ∙ y₀ ≤ Δ),
          smul_image_starProjection_eq_of_le (le_sup_right : ℂ ∙ y₀ ≤ Δ), hz0] at heq_y
        have hy_self : (ℂ ∙ y₀).starProjection y₀ = y₀ :=
          Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self y₀)
        have hmem_y : y₀ ∈ (0 : ℂ) • ((ℂ ∙ y₀).starProjection '' K₁) :=
          heq_y ▸ ⟨y₀, hy₀_mem, hy_self⟩
        obtain ⟨_, _, h0⟩ := hmem_y
        dsimp only at h0
        rw [zero_smul] at h0
        exact hy₀_ne h0.symm
      have heq_L := congrArg (fun S ↦ L.starProjection '' S) hzΔ
      rw [← complex_smul_image_proj L zΔ,
        smul_image_starProjection_eq_of_le (le_sup_left : L ≤ Δ),
        smul_image_starProjection_eq_of_le (le_sup_left : L ≤ Δ)] at heq_L
      have hL_K₂ : L.starProjection '' K₂ = {0} := by
        rw [← smul_image_starProjection_eq_of_le hL_le K₂, h2]
        ext w; simp
      rw [hL_K₂] at heq_L
      have hLa_mem : zΔ • L.starProjection a ∈ ({0} : Set (EuclideanSpace ℂ (Fin n))) :=
        heq_L ▸ Set.smul_mem_smul_set ⟨a, ha, rfl⟩
      simp only [Set.mem_singleton_iff, smul_eq_zero] at hLa_mem
      exact hLa_mem.elim hzΔ_ne hLa_ne
    exact h_or.elim (hbranch L₁ hL₁_dim hL₁_le) (hbranch L₂ hL₂_dim hL₂_le)

private lemma mainproj_empty_or_singleton_zero {n : ℕ} (hn : 3 ≤ n)
    {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hdeg : K₁ = ∅ ∨ K₂ = ∅ ∨ K₁ ⊆ {0} ∨ K₂ ⊆ {0})
    (hproj : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • (Λ.starProjection '' K₁) = Λ.starProjection '' K₂) :
    ∃ z : ℂ, z • K₁ = K₂ := by
  let E := EuclideanSpace ℂ (Fin n)
  have hdim : 2 ≤ Module.finrank ℂ E := by rw [finrank_euclideanSpace_fin]; omega
  have hnt : Nontrivial E := nontrivial_euclidean_of_one_le (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  obtain ⟨Λ₀, hΛ₀, _⟩ := exists_finrank_eq_two_of_ne_zero hdim hv₀
  have hiff_empty : K₁ = ∅ ↔ K₂ = ∅ := by
    obtain ⟨z, hz⟩ := hproj Λ₀ hΛ₀
    constructor
    · intro h1; rw [h1, Set.image_empty, Set.smul_set_empty] at hz
      exact Set.eq_empty_of_forall_notMem fun y hy ↦ by
        have hmem : Λ₀.starProjection y ∈ (∅ : Set E) := hz.symm ▸ ⟨y, hy, rfl⟩
        exact hmem
    · intro h2; rw [h2, Set.image_empty, Set.smul_set_eq_empty] at hz
      exact Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have hmem : Λ₀.starProjection x ∈ (∅ : Set E) := hz ▸ ⟨x, hx, rfl⟩
        exact hmem
  by_cases h1e : K₁ = ∅
  · exact ⟨1, by rw [h1e, hiff_empty.mp h1e, Set.smul_set_empty]⟩
  · have h2e : K₂ ≠ ∅ := mt hiff_empty.mpr h1e
    obtain ⟨x₁, hx₁⟩ := Set.nonempty_iff_ne_empty.mpr h1e
    obtain ⟨y₁, hy₁⟩ := Set.nonempty_iff_ne_empty.mpr h2e
    have eq_zero_of_sub : ∀ {K : Set E}, K.Nonempty → K ⊆ {0} → K = {0} :=
      fun ⟨a, ha⟩ hsub ↦ Set.Subset.antisymm hsub
        (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hsub ha) ▸ ha))
    rcases hdeg with rfl | rfl | hK₁0 | hK₂0
    · exact (h1e rfl).elim
    · exact (h2e rfl).elim
    · have hK₁_eq := eq_zero_of_sub ⟨x₁, hx₁⟩ hK₁0
      have hK₂_sub : K₂ ⊆ {0} := fun y hy ↦ by
        by_contra hy0
        obtain ⟨Λ, hΛ, hyΛ⟩ := exists_finrank_eq_two_of_ne_zero hdim hy0
        obtain ⟨z, hz⟩ := hproj Λ hΛ
        have h1 : Λ.starProjection '' K₁ = {0} := by rw [hK₁_eq]; simp
        rw [h1, Set.smul_set_singleton, smul_zero] at hz
        have hmem : Λ.starProjection y ∈ ({0} : Set E) := hz ▸ ⟨y, hy, rfl⟩
        rw [Submodule.starProjection_eq_self_iff.mpr hyΛ, Set.mem_singleton_iff] at hmem
        exact hy0 hmem
      exact ⟨1, by simp [hK₁_eq, eq_zero_of_sub ⟨y₁, hy₁⟩ hK₂_sub]⟩
    · have hK₂_eq := eq_zero_of_sub ⟨y₁, hy₁⟩ hK₂0
      exact ⟨0, Set.Subset.antisymm (fun _ ⟨_, _, hx⟩ ↦ by simp [← hx, hK₂_eq])
        (fun y hy ↦ ⟨x₁, hx₁, by rw [hK₂_eq, Set.mem_singleton_iff] at hy; simp [hy]⟩)⟩

private lemma plane_closure_homothety_of_nontriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {K₁ K₂ : Set E} (hK₁_ne : K₁.Nonempty)
    {Λ : Submodule ℂ E} [Λ.HasOrthogonalProjection]
    (hnot0 : Λ.starProjection '' K₁ ≠ {0})
    (hiff : Λ.starProjection '' K₁ = {0} ↔ Λ.starProjection '' K₂ = {0})
    (hz_ex : ∃ z : ℂ, z • (Λ.starProjection '' K₁) = Λ.starProjection '' K₂) :
    ∃ z : ℂ, z ≠ 0 ∧ z • closure (Λ.starProjection '' K₁) = closure (Λ.starProjection '' K₂) := by
  obtain ⟨z, hz⟩ := hz_ex
  have hz0 : z ≠ 0 := by
    intro h0
    apply hnot0
    rw [hiff, ← hz, h0]
    ext w
    simp only [Set.mem_smul_set, Set.mem_image, zero_smul, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm,
      fun h ↦ ⟨Λ.starProjection hK₁_ne.some, ⟨_, hK₁_ne.some_mem, rfl⟩, h.symm⟩⟩
  exact ⟨z, hz0, by rw [← closure_smul₀' hz0, hz]⟩

private lemma projClosure_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Δ : Submodule ℂ E) [Δ.HasOrthogonalProjection] {c : ℂ} (hc : c ≠ 0) (K : Set E) :
    closure (Δ.starProjection '' (c • K)) = c • closure (Δ.starProjection '' K) := by
  rw [← complex_smul_image_proj Δ c K, closure_smul₀' hc]

private lemma projClosure_cone_of_no_rigid_subline {n : ℕ}
    {K₁ : Set (EuclideanSpace ℂ (Fin n))} (hK₁_ne : K₁.Nonempty)
    (hpair_K₁ : (IsClosed K₁ ∧ Convex ℝ K₁) ∨ K₁.Finite)
    {Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hΛ : Module.finrank ℂ Λ = 2)
    (hΛ0 : Λ.starProjection '' K₁ ≠ {0})
    (hno_rigid : ∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), L ≤ Λ → Module.finrank ℂ L = 1 →
      (closure (L.starProjection '' K₁) \ {0}).Nonempty →
      ∀ r : ℝ, 0 < r →
        (r : ℂ) • closure (L.starProjection '' K₁) = closure (L.starProjection '' K₁)) :
    ∀ r : ℝ, 0 < r →
      (r : ℂ) • closure (Λ.starProjection '' K₁) = closure (Λ.starProjection '' K₁) := by
  intro r hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rcases hpair_K₁ with ⟨_, h1v⟩ | h1f
  · have hΛ_ne : Λ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hΛ; omega
    have hP_sub_Λ : closure (Λ.starProjection '' K₁) ⊆ (Λ : Set (EuclideanSpace ℂ (Fin n))) :=
      closure_minimal (Set.image_subset_iff.mpr fun x _ ↦ Λ.starProjection_apply_mem x)
        Λ.isClosed_of_finiteDimensional
    have hP_smul_sub : (r : ℂ) • closure (Λ.starProjection '' K₁) ⊆
        (Λ : Set (EuclideanSpace ℂ (Fin n))) := by
      rintro _ ⟨y, hy, rfl⟩
      exact Λ.smul_mem (r : ℂ) (hP_sub_Λ hy)
    have hP_cv : Convex ℝ (closure (Λ.starProjection '' K₁)) :=
      (h1v.linear_image (Λ.starProjection.toLinearMap.restrictScalars ℝ)).closure
    refine lemA_convex_closure_on_submodule hΛ_ne hP_smul_sub hP_sub_Λ
      (isClosed_closure.smul_of_ne_zero hr0) (convex_real_smul_complex hP_cv (r : ℂ))
      isClosed_closure hP_cv fun L _ hL_le hL_dim ↦ ?_
    rw [← complex_smul_image_proj L (r : ℂ), closure_smul₀' hr0,
      closure_image_closure_starProjection_of_le hL_le K₁]
    by_cases hL_diff : (closure (L.starProjection '' K₁) \ {0}).Nonempty
    · exact hno_rigid L hL_le hL_dim hL_diff r hr
    · have hsub : closure (L.starProjection '' K₁) ⊆ {0} :=
        Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hL_diff)
      rcases Set.subset_singleton_iff_eq.mp hsub with h0 | h0
      · rw [h0, Set.smul_set_empty]
      · rw [h0, Set.smul_set_singleton, smul_zero]
  · exfalso
    obtain ⟨y, hy_mem, hy_ne⟩ : ∃ y ∈ Λ.starProjection '' K₁, y ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hΛ0; ext w
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨a, ha, hw⟩ ↦ hw ▸ hnone _ ⟨a, ha, rfl⟩,
        fun hw ↦ hw ▸ ⟨hK₁_ne.some, hK₁_ne.some_mem, hnone _ ⟨_, hK₁_ne.some_mem, rfl⟩⟩⟩
    let L : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := ℂ ∙ y
    have hL_le : L ≤ Λ := (Submodule.span_singleton_le_iff_mem y Λ).mpr
      (let ⟨a, _, ha⟩ := hy_mem; ha ▸ Λ.starProjection_apply_mem a)
    have hLy : y ∈ L.starProjection '' K₁ := by
      obtain ⟨a, ha, rfl⟩ := hy_mem
      refine ⟨a, ha, ?_⟩
      have h1 := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hL_le) a
      dsimp at h1
      rw [← h1]
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _)
    have hP_fin : (closure (L.starProjection '' K₁)).Finite :=
      (h1f.image L.starProjection).subset (by rw [(h1f.image L.starProjection).isClosed.closure_eq])
    exact not_coneInvariant_of_finite_of_diff_singleton_nonempty hP_fin
      ⟨y, subset_closure hLy, hy_ne⟩ (hno_rigid L hL_le (finrank_span_singleton hy_ne)
        ⟨y, subset_closure hLy, hy_ne⟩)

private lemma plane_exists_unit_homothety {n : ℕ} (hn : 3 ≤ n)
    {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite))
    (hx₀ : (K₁ \ {0}).Nonempty) (hy₀ : (K₂ \ {0}).Nonempty)
    (hproj : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • (Λ.starProjection '' K₁) = Λ.starProjection '' K₂) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
        ∃ u : Circle, u • closure (Λ.starProjection '' ((r₀ : ℂ) • K₁)) =
          closure (Λ.starProjection '' K₂) := by
  classical
  let E := EuclideanSpace ℂ (Fin n)
  let IsRigid : Submodule ℂ E → Prop := fun L ↦
    Module.finrank ℂ L = 1 ∧ (closure (L.starProjection '' K₁) \ {0}).Nonempty ∧
      ¬ (∀ r : ℝ, 0 < r →
        (r : ℂ) • closure (L.starProjection '' K₁) = closure (L.starProjection '' K₁))
  have hK₁_ne : K₁.Nonempty := ⟨hx₀.choose, hx₀.choose_spec.1⟩
  have hpair_K₁ : (IsClosed K₁ ∧ Convex ℝ K₁) ∨ K₁.Finite :=
    hpair.elim (fun h ↦ Or.inl ⟨h.1, h.2.1⟩) (fun h ↦ Or.inr h.1)
  have hnot0_of_diff : ∀ (Δ : Submodule ℂ E) {L : Submodule ℂ E}, L ≤ Δ →
      (closure (L.starProjection '' K₁) \ {0}).Nonempty → Δ.starProjection '' K₁ ≠ {0} := by
    intro Δ L hL ⟨w, hw, hw0⟩ h0
    have hL0 : L.starProjection '' K₁ = {0} := by
      rw [← smul_image_starProjection_eq_of_le hL K₁, h0]; ext _; simp
    rw [hL0, isClosed_singleton.closure_eq] at hw
    exact hw0 hw
  have hiff : ∀ Λ : Submodule ℂ E, Module.finrank ℂ Λ = 2 →
      (Λ.starProjection '' K₁ = {0} ↔ Λ.starProjection '' K₂ = {0}) := fun Λ hΛ ↦
    mainproj_starProjection_eq_singleton_zero_iff hK₁_ne hy₀ hproj hΛ
  have hdim : 2 ≤ Module.finrank ℂ E := by rw [finrank_euclideanSpace_fin]; omega
  by_cases hrigid : ∃ L₀ : Submodule ℂ E, IsRigid L₀
  · obtain ⟨L₀, hL₀_dim, hL₀_diff, hL₀_noncone⟩ := hrigid
    obtain ⟨Λ₀, hΛ₀_dim, hL₀_le, _⟩ := exists_finrank_eq_two_sup_lines hdim hL₀_dim hL₀_dim
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := plane_closure_homothety_of_nontriv hK₁_ne
      (hnot0_of_diff Λ₀ hL₀_le hL₀_diff) (hiff Λ₀ hΛ₀_dim) (hproj Λ₀ hΛ₀_dim)
    have hr₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
    have hnorm_eq_on_rigid : ∀ {L Λ₁ Λ₂ : Submodule ℂ E}, IsRigid L → L ≤ Λ₁ → L ≤ Λ₂ →
        ∀ {z₁ z₂ : ℂ}, z₁ ≠ 0 → z₂ ≠ 0 →
          z₁ • closure (Λ₁.starProjection '' K₁) = closure (Λ₁.starProjection '' K₂) →
          z₂ • closure (Λ₂.starProjection '' K₁) = closure (Λ₂.starProjection '' K₂) →
          ‖z₁‖ = ‖z₂‖ := by
      intro L Λ₁ Λ₂ ⟨hL_dim, _, hL_nc⟩ h1 h2 z₁ z₂ hz₁ hz₂ heq₁ heq₂
      have hproj_L : ∀ {Λ : Submodule ℂ E} {z : ℂ}, L ≤ Λ → z ≠ 0 →
          z • closure (Λ.starProjection '' K₁) = closure (Λ.starProjection '' K₂) →
          z • closure (L.starProjection '' K₁) = closure (L.starProjection '' K₂) := by
        intro Λ z hLΛ hz heq
        have hcongr := congrArg (fun S ↦ closure (L.starProjection '' S)) heq
        rwa [← complex_smul_image_proj L z, closure_smul₀' hz,
          closure_image_closure_starProjection_of_le hLΛ K₁,
          closure_image_closure_starProjection_of_le hLΛ K₂] at hcongr
      have hP_sub : closure (L.starProjection '' K₁) ⊆ (L : Set E) := closure_minimal
        (Set.image_subset_iff.mpr fun x _ ↦ L.starProjection_apply_mem x)
        L.isClosed_of_finiteDimensional
      have hP_type : (IsClosed (closure (L.starProjection '' K₁)) ∧
          Convex ℝ (closure (L.starProjection '' K₁))) ∨
          (closure (L.starProjection '' K₁)).Finite :=
        hpair_K₁.elim (fun ⟨_, hv⟩ ↦ Or.inl ⟨isClosed_closure,
          (hv.linear_image (L.starProjection.toLinearMap.restrictScalars ℝ)).closure⟩)
          (fun hf ↦ Or.inr (by
            rw [(hf.image L.starProjection).isClosed.closure_eq]; exact hf.image _))
      exact (norm_eq_or_coneInvariant_of_smul_eq hL_dim hP_sub hP_type hz₁ hz₂
        ((hproj_L h1 hz₁ heq₁).trans (hproj_L h2 hz₂ heq₂).symm)).resolve_right hL_nc
    refine ⟨‖z₀‖, hr₀_pos, fun Λ hΛ ↦ ?_⟩
    by_cases hΛ0 : Λ.starProjection '' K₁ = {0}
    · refine ⟨1, ?_⟩
      rw [Circle.smul_def, Circle.coe_one, one_smul,
        projClosure_smul Λ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')]
      simp [hΛ0, (hiff Λ hΛ).mp hΛ0]
    · obtain ⟨zΛ, hzΛ, hzΛ_eq⟩ :=
        plane_closure_homothety_of_nontriv hK₁_ne hΛ0 (hiff Λ hΛ) (hproj Λ hΛ)
      have hzΛ_pos : 0 < ‖zΛ‖ := norm_pos_iff.mpr hzΛ
      let uΛ : Circle := unitCircleOfNeZero hzΛ
      refine ⟨uΛ, ?_⟩
      rw [Circle.smul_def, projClosure_smul Λ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')]
      by_cases hΛ_rigid : ∃ L ≤ Λ, IsRigid L
      · obtain ⟨L, hL_le, hL_rig⟩ := hΛ_rigid
        obtain ⟨Λ', hΛ'_dim, hL₀_le', hL_le'⟩ :=
          exists_finrank_eq_two_sup_lines hdim hL₀_dim hL_rig.1
        obtain ⟨z', hz', hz'_eq⟩ := plane_closure_homothety_of_nontriv hK₁_ne
          (hnot0_of_diff Λ' hL₀_le' hL₀_diff) (hiff Λ' hΛ'_dim) (hproj Λ' hΛ'_dim)
        have hnorm_eq : ‖z₀‖ = ‖zΛ‖ :=
          (hnorm_eq_on_rigid ⟨hL₀_dim, hL₀_diff, hL₀_noncone⟩ hL₀_le hL₀_le' hz₀ hz'
            hz₀_eq hz'_eq).trans
            (hnorm_eq_on_rigid hL_rig hL_le' hL_le hz' hzΛ hz'_eq hzΛ_eq)
        rw [hnorm_eq, ← mul_smul, unitCircleOfNeZero_mul_norm hzΛ, hzΛ_eq]
      · have hPΛ_cone := projClosure_cone_of_no_rigid_subline hK₁_ne hpair_K₁ hΛ hΛ0
          (fun L hL_le hL_dim hL_diff ↦ by
            by_contra hnc
            exact hΛ_rigid ⟨L, hL_le, hL_dim, hL_diff, hnc⟩)
        rw [hPΛ_cone ‖z₀‖ hr₀_pos, ← hPΛ_cone ‖zΛ‖ hzΛ_pos, ← mul_smul,
          unitCircleOfNeZero_mul_norm hzΛ, hzΛ_eq]
  · have hK₁_cone : ∀ r : ℝ, 0 < r → (r : ℂ) • K₁ = K₁ := fun r hr ↦ by
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hproj_eq : ∀ L : Submodule ℂ E, Module.finrank ℂ L = 1 →
          closure (L.starProjection '' ((r : ℂ) • K₁)) = closure (L.starProjection '' K₁) := by
        intro L hL_dim
        rw [projClosure_smul L hr0 K₁]
        by_cases hL_diff : (closure (L.starProjection '' K₁) \ {0}).Nonempty
        · have hnot_nc : ¬ ¬ (∀ s : ℝ, 0 < s →
              (s : ℂ) • closure (L.starProjection '' K₁) = closure (L.starProjection '' K₁)) :=
            fun hnc ↦ hrigid ⟨L, hL_dim, hL_diff, hnc⟩
          push Not at hnot_nc
          exact hnot_nc r hr
        · have hsub : closure (L.starProjection '' K₁) ⊆ {0} :=
            Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hL_diff)
          rcases Set.subset_singleton_iff_eq.mp hsub with h0 | h0
          · rw [h0, Set.smul_set_empty]
          · rw [h0, Set.smul_set_singleton, smul_zero]
      rcases hpair with ⟨h1c, h1v, _, _⟩ | ⟨h1f, _⟩
      · exact lemA_closure (by omega : 1 ≤ n)
          (Or.inl ⟨h1c.smul_of_ne_zero hr0, convex_real_smul_complex h1v _, h1c, h1v⟩) hproj_eq
      · exact lemA_closure (by omega : 1 ≤ n) (Or.inr ⟨h1f.smul_set, h1f⟩) hproj_eq
    refine ⟨1, one_pos, fun Λ hΛ ↦ ?_⟩
    by_cases hΛ0 : Λ.starProjection '' K₁ = {0}
    · refine ⟨1, ?_⟩
      simp [hΛ0, (hiff Λ hΛ).mp hΛ0]
    · obtain ⟨zΛ, hzΛ, hzΛ_eq⟩ :=
        plane_closure_homothety_of_nontriv hK₁_ne hΛ0 (hiff Λ hΛ) (hproj Λ hΛ)
      have hzΛ_pos : 0 < ‖zΛ‖ := norm_pos_iff.mpr hzΛ
      refine ⟨unitCircleOfNeZero hzΛ, ?_⟩
      rw [Complex.ofReal_one, one_smul, Circle.smul_def]
      have hscale : (‖zΛ‖ : ℂ) • closure (Λ.starProjection '' K₁) =
          closure (Λ.starProjection '' K₁) := by
        rw [← projClosure_smul Λ (Complex.ofReal_ne_zero.mpr hzΛ_pos.ne'),
          hK₁_cone ‖zΛ‖ hzΛ_pos]
      rw [← hscale, ← mul_smul, unitCircleOfNeZero_mul_norm hzΛ, hzΛ_eq]

/-- **Main projection theorem (Theorem 3)**: let `K₁, K₂ ⊆ EuclideanSpace ℂ (Fin n)`
(`n ≥ 3`) be either two closed real-convex sets or two finite sets. If for every 2-dimensional
complex subspace `Λ` there exists `z : ℂ` with
`z • (Λ.starProjection '' K₁) = Λ.starProjection '' K₂`, then there exists a global `z : ℂ` with
`z • K₁ = K₂`. -/
theorem mainproj {n : ℕ} (hn : 3 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hpair : (IsClosed K₁ ∧ Convex ℝ K₁ ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨ (K₁.Finite ∧ K₂.Finite))
    (hproj : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • (Λ.starProjection '' K₁) = Λ.starProjection '' K₂) :
    ∃ z : ℂ, z • K₁ = K₂ := by
  by_cases hdeg : K₁ = ∅ ∨ K₂ = ∅ ∨ K₁ ⊆ {0} ∨ K₂ ⊆ {0}
  · exact mainproj_empty_or_singleton_zero hn hdeg hproj
  · push Not at hdeg
    rcases hdeg with ⟨_, _, hK₁_sub, hK₂_sub⟩
    have hx₀ : (K₁ \ {0}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt Set.sdiff_eq_empty.mp hK₁_sub)
    have hy₀ : (K₂ \ {0}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt Set.sdiff_eq_empty.mp hK₂_sub)
    obtain ⟨r₀, hr₀, hunit⟩ := plane_exists_unit_homothety hn hpair hx₀ hy₀ hproj
    let E := EuclideanSpace ℂ (Fin n)
    let K₁' : Set E := (r₀ : ℂ) • K₁
    have hdim : 2 ≤ Module.finrank ℂ E := by rw [finrank_euclideanSpace_fin]; omega
    let ι := {L : Submodule ℂ E // Module.finrank ℂ L = 1}
    let C : ι → Set Circle := fun L ↦
      homothetySet (closure (L.1.starProjection '' K₁')) (closure (L.1.starProjection '' K₂))
    have hpair_C : ∀ L₁ L₂ : ι, (C L₁ ∩ C L₂).Nonempty := fun L₁ L₂ ↦ by
      obtain ⟨Λ, hΛ_dim, hL₁_le, hL₂_le⟩ := exists_finrank_eq_two_sup_lines hdim L₁.2 L₂.2
      obtain ⟨u, hu⟩ := hunit Λ hΛ_dim
      have hmem : u ∈ homothetySet (closure (Λ.starProjection '' K₁'))
          (closure (Λ.starProjection '' K₂)) := mem_homothetySet_iff.mpr hu
      refine ⟨u, ?_, ?_⟩
      · have hsub := homothetySet_subset_closure_image_starProjection L₁.1
          (closure (Λ.starProjection '' K₁')) (closure (Λ.starProjection '' K₂)) hmem
        rwa [closure_image_closure_starProjection_of_le hL₁_le K₁',
          closure_image_closure_starProjection_of_le hL₁_le K₂] at hsub
      · have hsub := homothetySet_subset_closure_image_starProjection L₂.1
          (closure (Λ.starProjection '' K₁')) (closure (Λ.starProjection '' K₂)) hmem
        rwa [closure_image_closure_starProjection_of_le hL₂_le K₁',
          closure_image_closure_starProjection_of_le hL₂_le K₂] at hsub
    have hC : ∀ L : ι, Subgroup.IsMulCoset (C L) ∧ IsClosed (C L) := fun L ↦
      isMulCoset_and_isClosed_homothetySet isClosed_closure isClosed_closure
        (by obtain ⟨u, hu, _⟩ := hpair_C L L; exact ⟨u, hu⟩)
    obtain ⟨u, hu⟩ := helly_circle_cosets_iInter hC fun L₁ L₂ _ ↦ hpair_C L₁ L₂
    have hpair' : (IsClosed K₁' ∧ Convex ℝ K₁' ∧ IsClosed K₂ ∧ Convex ℝ K₂) ∨
        (K₁'.Finite ∧ K₂.Finite) := by
      have hr₀0 : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
      rcases hpair with ⟨h1c, h1v, h2c, h2v⟩ | ⟨h1f, h2f⟩
      · exact Or.inl ⟨h1c.smul_of_ne_zero hr₀0, convex_real_smul_complex h1v _, h2c, h2v⟩
      · exact Or.inr ⟨h1f.smul_set, h2f⟩
    rw [← lemI_closure_set (by omega : 1 ≤ n) hpair', mem_homothetySet_iff,
      Circle.smul_def, ← mul_smul] at hu
    exact ⟨(u : ℂ) * (r₀ : ℂ), hu⟩

/-- Closed real-convex specialization of `mainproj`. -/
theorem mainproj_convex {n : ℕ} (hn : 3 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hK₁c : IsClosed K₁) (hK₁v : Convex ℝ K₁) (hK₂c : IsClosed K₂) (hK₂v : Convex ℝ K₂)
    (hproj : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • (Λ.starProjection '' K₁) = Λ.starProjection '' K₂) :
    ∃ z : ℂ, z • K₁ = K₂ :=
  mainproj hn (Or.inl ⟨hK₁c, hK₁v, hK₂c, hK₂v⟩) hproj

/-- Finite-set specialization of `mainproj`. -/
theorem mainproj_finite {n : ℕ} (hn : 3 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hK₁ : K₁.Finite) (hK₂ : K₂.Finite)
    (hproj : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • (Λ.starProjection '' K₁) = Λ.starProjection '' K₂) :
    ∃ z : ℂ, z • K₁ = K₂ :=
  mainproj hn (Or.inr ⟨hK₁, hK₂⟩) hproj

end MainProj

/-! ### Concrete witnesses in `EuclideanSpace ℂ (Fin 3)` -/

section Witnesses

/-- Unbounded non-conical closed real-convex half-cylinder in `EuclideanSpace ℂ (Fin 3)`:
`{x | ‖x 0‖ ≤ 1 ∧ 1 ≤ (x 1).re ∧ ‖x 2‖ ≤ 2}`. -/
noncomputable def convexProjWitness₁ : Set (EuclideanSpace ℂ (Fin 3)) :=
  {x | ‖x 0‖ ≤ 1 ∧ 1 ≤ (x 1).re ∧ ‖x 2‖ ≤ 2}

/-- Scaled and rotated copy `(2 * Complex.I) • convexProjWitness₁` in `EuclideanSpace ℂ (Fin 3)`.
-/
noncomputable def convexProjWitness₂ : Set (EuclideanSpace ℂ (Fin 3)) :=
  (2 * Complex.I) • convexProjWitness₁

/-- Joint non-vacuity witness for `mainproj` on unbounded non-conical closed convex sets in
`EuclideanSpace ℂ (Fin 3)`. -/
theorem mainproj_convex_witness :
    IsClosed convexProjWitness₁ ∧ Convex ℝ convexProjWitness₁ ∧
      IsClosed convexProjWitness₂ ∧ Convex ℝ convexProjWitness₂ ∧
      ¬ Bornology.IsBounded convexProjWitness₁ ∧
      ¬ (∀ r : ℝ, 0 < r → (r : ℂ) • convexProjWitness₁ = convexProjWitness₁) ∧
      convexProjWitness₁ ≠ convexProjWitness₂ ∧
      (∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
        ∃ z : ℂ, z • (Λ.starProjection '' convexProjWitness₁) =
          Λ.starProjection '' convexProjWitness₂) ∧
      ∃ z : ℂ, z • convexProjWitness₁ = convexProjWitness₂ := by
  have hcoord : ∀ i : Fin 3, Continuous (fun x : EuclideanSpace ℂ (Fin 3) ↦ x i) := fun i ↦
    PiLp.continuous_apply 2 (fun _ ↦ ℂ) i
  have h1c : IsClosed convexProjWitness₁ := by
    have hs : convexProjWitness₁ =
        {x : EuclideanSpace ℂ (Fin 3) | ‖x 0‖ ≤ 1} ∩
          {x : EuclideanSpace ℂ (Fin 3) | 1 ≤ (x 1).re} ∩
          {x : EuclideanSpace ℂ (Fin 3) | ‖x 2‖ ≤ 2} := by
      ext x; simp [convexProjWitness₁, and_assoc]
    rw [hs]
    refine ((isClosed_le (hcoord 0).norm continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp (hcoord 1)))).inter
      (isClosed_le (hcoord 2).norm continuous_const)
  have h1v : Convex ℝ convexProjWitness₁ := by
    let f0 : EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] ℂ :=
      ⟨⟨fun x ↦ x 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let f1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] ℝ :=
      ⟨⟨fun x ↦ (x 1).re, fun x y ↦ Complex.add_re (x 1) (y 1)⟩, fun r x ↦ by simp⟩
    let f2 : EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] ℂ :=
      ⟨⟨fun x ↦ x 2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hs : convexProjWitness₁ =
        (f0 ⁻¹' Metric.closedBall 0 1) ∩ (f1 ⁻¹' Set.Ici 1) ∩ (f2 ⁻¹' Metric.closedBall 0 2) := by
      ext x
      simp only [convexProjWitness₁, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall,
        dist_zero_right, Set.mem_Ici, Set.mem_ofPred_eq, and_assoc]
      rfl
    rw [hs]
    exact (((convex_closedBall (0 : ℂ) 1).linear_preimage f0).inter
      ((convex_Ici (1 : ℝ)).linear_preimage f1)).inter
      ((convex_closedBall (0 : ℂ) 2).linear_preimage f2)
  have h2c : IsClosed convexProjWitness₂ := h1c.smul_of_ne_zero (by simp [Complex.I_ne_zero])
  have h2v : Convex ℝ convexProjWitness₂ := convex_real_smul_complex h1v (2 * Complex.I)
  have hunb : ¬ Bornology.IsBounded convexProjWitness₁ := by
    intro hb
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 3))).mp hb
    let t : ℝ := max R 0 + 1
    let xt : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 ((1 : ℂ) + (t : ℂ) * Complex.I)
    have hxt_norm : ‖xt‖ ≤ R := by
      simpa [dist_zero_right] using hR (by simp [convexProjWitness₁, xt])
    have h1 : ‖xt 1‖ ≤ ‖xt‖ := PiLp.norm_apply_le xt 1
    have him : |t| ≤ ‖xt 1‖ := by simpa [xt] using Complex.abs_im_le_norm (xt 1)
    linarith [le_abs_self t, le_max_left R 0]
  have hnoncone : ¬ (∀ r : ℝ, 0 < r → (r : ℂ) • convexProjWitness₁ = convexProjWitness₁) := by
    intro hcone
    let x : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    have hx' : ((1 / 2 : ℝ) : ℂ) • x ∈ convexProjWitness₁ :=
      hcone (1 / 2) (by norm_num) ▸ Set.smul_mem_smul_set (by simp [convexProjWitness₁, x])
    have hre : 1 ≤ ((((1 / 2 : ℝ) : ℂ) • x) 1).re := hx'.2.1
    simp [x] at hre
    linarith
  have hne : convexProjWitness₁ ≠ convexProjWitness₂ := by
    intro heq
    let w : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    have hw2 : (2 * Complex.I) • w ∈ convexProjWitness₁ :=
      heq ▸ Set.smul_mem_smul_set (by simp [convexProjWitness₁, w])
    have hnorm : ‖((2 * Complex.I) • w) 0‖ ≤ 1 := hw2.1
    simp [w, Complex.norm_I] at hnorm
  have hproj : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • (Λ.starProjection '' convexProjWitness₁) =
        Λ.starProjection '' convexProjWitness₂ := fun Λ _ ↦
    ⟨2 * Complex.I, complex_smul_image_proj Λ (2 * Complex.I) convexProjWitness₁⟩
  refine ⟨h1c, h1v, h2c, h2v, hunb, hnoncone, hne, hproj,
    mainproj (by decide : 3 ≤ 3) (Or.inl ⟨h1c, h1v, h2c, h2v⟩) hproj⟩

/-- Finite asymmetric non-centrally-symmetric three-point set in `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def finiteProjWitness₁ : Set (EuclideanSpace ℂ (Fin 3)) :=
  {EuclideanSpace.single 0 (1 : ℂ), EuclideanSpace.single 1 (1 : ℂ),
    EuclideanSpace.single 2 (2 : ℂ)}

/-- Scaled copy `(1 + Complex.I) • finiteProjWitness₁` in `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def finiteProjWitness₂ : Set (EuclideanSpace ℂ (Fin 3)) :=
  (1 + Complex.I) • finiteProjWitness₁

/-- Joint non-vacuity witness for `mainproj` on finite asymmetric non-centrally-symmetric sets in
`EuclideanSpace ℂ (Fin 3)`. -/
theorem mainproj_finite_witness :
    finiteProjWitness₁.Finite ∧ finiteProjWitness₂.Finite ∧
      (-1 : ℂ) • finiteProjWitness₁ ≠ finiteProjWitness₁ ∧
      homothetySubgroup finiteProjWitness₁ = ⊥ ∧
      finiteProjWitness₁ ≠ finiteProjWitness₂ ∧
      (∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
        ∃ z : ℂ, z • (Λ.starProjection '' finiteProjWitness₁) =
          Λ.starProjection '' finiteProjWitness₂) ∧
      ∃ z : ℂ, z • finiteProjWitness₁ = finiteProjWitness₂ := by
  have h1f : finiteProjWitness₁.Finite := ((Set.finite_singleton _).insert _).insert _
  have h2f : finiteProjWitness₂.Finite := h1f.smul_set
  have hnot_symm : (-1 : ℂ) • finiteProjWitness₁ ≠ finiteProjWitness₁ := by
    intro heq
    have hmem : (-1 : ℂ) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) ∈ finiteProjWitness₁ :=
      heq ▸ Set.smul_mem_smul_set (by simp [finiteProjWitness₁])
    simp only [finiteProjWitness₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ (v 0).re) h
      simp at h0; norm_num at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ (v 0).re) h; simp at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ (v 0).re) h; simp at h0
  have hsub_bot : homothetySubgroup finiteProjWitness₁ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [mem_homothetySubgroup_iff, Circle.smul_def] at hz
    have hmem : (z : ℂ) • EuclideanSpace.single (2 : Fin 3) (2 : ℂ) ∈ finiteProjWitness₁ :=
      hz ▸ Set.smul_mem_smul_set (by simp [finiteProjWitness₁])
    simp only [finiteProjWitness₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) h; simp at h2
    · have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) h; simp at h2
    · have h2 : (z : ℂ) * 2 = 2 := by
        simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) h
      have hz1 : (z : ℂ) = 1 := by linear_combination h2 / 2
      exact Subgroup.mem_bot.mpr (Circle.ext hz1)
  have hne : finiteProjWitness₁ ≠ finiteProjWitness₂ := by
    intro heq
    have hmem : (1 + Complex.I) • EuclideanSpace.single (2 : Fin 3) (2 : ℂ) ∈
        finiteProjWitness₁ := heq ▸ Set.smul_mem_smul_set (by simp [finiteProjWitness₁])
    simp only [finiteProjWitness₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;>
      · have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ (v 2).im) h; simp at h2
  have hproj : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • (Λ.starProjection '' finiteProjWitness₁) =
        Λ.starProjection '' finiteProjWitness₂ := fun Λ _ ↦
    ⟨1 + Complex.I, complex_smul_image_proj Λ (1 + Complex.I) finiteProjWitness₁⟩
  exact ⟨h1f, h2f, hnot_symm, hsub_bot, hne, hproj,
    mainproj (by decide : 3 ≤ 3) (Or.inr ⟨h1f, h2f⟩) hproj⟩

end Witnesses

end Papers.arxiv_2310_06206
