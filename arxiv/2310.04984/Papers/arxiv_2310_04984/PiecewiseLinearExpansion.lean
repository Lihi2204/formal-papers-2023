module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Berk, Simone Brugiapaglia, Yaniv
   Plan, Matthew Scott, Xia Sheng, Ozgur Yilmaz, "Model-adapted Fourier sampling for generative
   compressed sensing", arXiv:2310.04984 (v1), https://arxiv.org/abs/2310.04984. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Piecewise Linear Expansion of Cones

Formalizes the piecewise linear expansion operator $\Delta(\mathcal{C})$ for finite unions of
convex cones in real vector spaces, together with its decomposition independence, subspace covering,
sandwiching inclusions, and strict containment properties.

## Main declarations

- `Papers.arxiv_2310_04984.IsConvexCone`: predicate for a convex cone in a real module.
- `Papers.arxiv_2310_04984.piecewiseLinearExpansion`: the piecewise linear expansion
  $\Delta(\mathcal{C})$ of a set $\mathcal{C}$.
- `Papers.arxiv_2310_04984.piecewiseLinearExpansion_eq_iUnion_span`: identification of
  $\Delta(\mathcal{C})$ with $\bigcup_i \mathrm{span}(\mathcal{C}_i)$ for any finite decomposition
  into nonempty convex cones.
- `Papers.arxiv_2310_04984.piecewiseLinearExpansion_eq_iUnion_sub`: identification with
  $\bigcup_i (\mathcal{C}_i - \mathcal{C}_i)$.
- `Papers.arxiv_2310_04984.piecewiseLinearExpansion_eq_of_cone_cover`: independence of
  $\Delta(\mathcal{C})$ from the finite convex-cone decomposition.
- `Papers.arxiv_2310_04984.exists_finset_subspaces_piecewiseLinearExpansion`: finite union of
  bounded-dimension subspaces covering $\Delta(\mathcal{C})$.
- `Papers.arxiv_2310_04984.subset_piecewiseLinearExpansion` and
  `Papers.arxiv_2310_04984.piecewiseLinearExpansion_subset_sub`: sandwiching inclusions
  $\mathcal{C} \subseteq \Delta(\mathcal{C}) \subseteq \mathcal{C} - \mathcal{C}$.
- `Papers.arxiv_2310_04984.exists_ssubset_piecewiseLinearExpansion`: witness showing
  $\mathcal{C} \subsetneq \Delta(\mathcal{C})$ in $\mathbb{R}^2$.

## Source correspondence

- `ms.tex`: Definition `\label{piecewise_linear_expansion}`.
- `supp.tex`: Remark `\label{rmk:Delta-properties}`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2310_04984

section ConvexCone

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A subset `K` of a real module is a convex cone if it is convex and closed under multiplication
by nonnegative real scalars. -/
def IsConvexCone (K : Set E) : Prop :=
  Convex ℝ K ∧ ∀ x ∈ K, ∀ c : ℝ, 0 ≤ c → c • x ∈ K

/-- Definitional unfolding of `IsConvexCone`. -/
theorem isConvexCone_def (K : Set E) :
    IsConvexCone K ↔ Convex ℝ K ∧ ∀ x ∈ K, ∀ c : ℝ, 0 ≤ c → c • x ∈ K := by rfl

/-- A convex cone is closed under addition. -/
theorem IsConvexCone.add_mem {K : Set E} (hK : IsConvexCone K) {x y : E} (hx : x ∈ K)
    (hy : y ∈ K) : x + y ∈ K := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hconv := hK.1 hx hy hhalf hhalf (by norm_num)
  have htwo := hK.2 _ hconv 2 (by norm_num)
  simpa [smul_add, smul_smul] using htwo

/-- Every nonempty convex cone contains `0`. -/
theorem IsConvexCone.zero_mem {K : Set E} (hK : IsConvexCone K) (hne : K.Nonempty) :
    (0 : E) ∈ K := by
  obtain ⟨x, hx⟩ := hne
  simpa using hK.2 x hx 0 le_rfl

/-- Every real submodule is a convex cone. -/
theorem submodule_isConvexCone (V : Submodule ℝ E) : IsConvexCone (V : Set E) :=
  ⟨V.convex, fun _ hx c _ ↦ V.smul_mem c hx⟩

end ConvexCone

section Expansion

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The difference `K₁ - K₂` of two convex cones is a convex cone. -/
theorem IsConvexCone.sub {K₁ K₂ : Set E} (hK₁ : IsConvexCone K₁) (hK₂ : IsConvexCone K₂) :
    IsConvexCone (K₁ - K₂) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hK₁.1 hx₁ hx₂ ha hb hab,
      a • y₁ + b • y₂, hK₂.1 hy₁ hy₂ ha hb hab, ?_⟩
    simp only [smul_sub]
    abel
  · rintro _ ⟨x, hx, y, hy, rfl⟩ c hc
    exact ⟨c • x, hK₁.2 x hx c hc, c • y, hK₂.2 y hy c hc, (smul_sub c x y).symm⟩

/-- For any nonempty convex cone `K`, its linear span equals `K - K`. -/
theorem IsConvexCone.span_eq_sub {K : Set E} (hK : IsConvexCone K) (hne : K.Nonempty) :
    (Submodule.span ℝ K : Set E) = K - K := by
  refine le_antisymm ?_ ?_
  · let S : Submodule ℝ E :=
      { carrier := K - K
        add_mem' := by
          rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
          refine ⟨x₁ + x₂, hK.add_mem hx₁ hx₂, y₁ + y₂, hK.add_mem hy₁ hy₂, ?_⟩
          dsimp only
          abel
        zero_mem' := ⟨0, hK.zero_mem hne, 0, hK.zero_mem hne, sub_zero 0⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, y, hy, rfl⟩
          rcases le_total 0 c with hc | hc
          · exact ⟨c • x, hK.2 x hx c hc, c • y, hK.2 y hy c hc, (smul_sub c x y).symm⟩
          · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
            refine ⟨(-c) • y, hK.2 y hy (-c) hnc, (-c) • x, hK.2 x hx (-c) hnc, ?_⟩
            dsimp only
            rw [neg_smul, neg_smul, smul_sub]
            abel }
    have hKS : K ⊆ (S : Set E) := fun x hx ↦ ⟨x, hx, 0, hK.zero_mem hne, sub_zero x⟩
    exact Submodule.span_le.mpr hKS
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

/-- The piecewise linear expansion $\Delta(\mathcal{C})$ of a set $\mathcal{C}$, defined
intrinsically as the set of directions $v$ admitting a base point $y \in \mathcal{C}$ and
$\delta > 0$ with $y + s v \in \mathcal{C}$ for all $s \in (-\delta, \delta)$. -/
def piecewiseLinearExpansion (C : Set E) : Set E :=
  {v | ∃ y ∈ C, ∃ δ > (0 : ℝ), ∀ s ∈ Set.Ioo (-δ) δ, y + s • v ∈ C}

/-- Definitional unfolding of `piecewiseLinearExpansion`. -/
theorem piecewiseLinearExpansion_def (C : Set E) :
    piecewiseLinearExpansion C =
      {v | ∃ y ∈ C, ∃ δ > (0 : ℝ), ∀ s ∈ Set.Ioo (-δ) δ, y + s • v ∈ C} := by rfl

/-- Membership characterization of `piecewiseLinearExpansion`. -/
@[simp, grind =]
theorem mem_piecewiseLinearExpansion_iff (C : Set E) (v : E) :
    v ∈ piecewiseLinearExpansion C ↔
      ∃ y ∈ C, ∃ δ > (0 : ℝ), ∀ s ∈ Set.Ioo (-δ) δ, y + s • v ∈ C := by rfl

/-- For any finite family of nonempty convex cones covering `C`, `piecewiseLinearExpansion C`
equals the union of their linear spans. -/
theorem piecewiseLinearExpansion_eq_iUnion_span {ι : Type*} [Finite ι] {C : Set E}
    (K : ι → Set E) (hK : ∀ i, IsConvexCone (K i)) (hne : ∀ i, (K i).Nonempty)
    (hC : C = ⋃ i, K i) :
    piecewiseLinearExpansion C = ⋃ i, (Submodule.span ℝ (K i) : Set E) := by
  ext v
  simp only [mem_piecewiseLinearExpansion_iff, Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · rintro ⟨y, _, δ, hδ, hy⟩
    have hinf : (Set.Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
    have hmap : ∀ s : Set.Ioo (-δ) δ, ∃ i : ι, y + s.1 • v ∈ K i := fun s ↦ by
      have hs : y + s.1 • v ∈ C := hy s.1 s.2
      rwa [hC, Set.mem_iUnion] at hs
    choose f hf using hmap
    let _ : Infinite (Set.Ioo (-δ) δ) := hinf.to_subtype
    obtain ⟨s₁, s₂, hsne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hs12 : s₁.1 - s₂.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hsne)
    refine ⟨f s₁, ?_⟩
    have hdiff : (y + s₁.1 • v) - (y + s₂.1 • v) ∈ Submodule.span ℝ (K (f s₁)) :=
      Submodule.sub_mem _ (Submodule.subset_span (hf s₁))
        (Submodule.subset_span (hfeq ▸ hf s₂))
    have hsmul := Submodule.smul_mem (Submodule.span ℝ (K (f s₁))) (s₁.1 - s₂.1)⁻¹ hdiff
    have hv : (s₁.1 - s₂.1)⁻¹ • ((y + s₁.1 • v) - (y + s₂.1 • v)) = v := by
      have h1 : (y + s₁.1 • v) - (y + s₂.1 • v) = (s₁.1 - s₂.1) • v := by
        rw [sub_smul]
        abel
      rw [h1, smul_smul, inv_mul_cancel₀ hs12, one_smul]
    rwa [hv] at hsmul
  · rintro ⟨i, hv⟩
    rw [← SetLike.mem_coe, (hK i).span_eq_sub (hne i)] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := hv
    refine ⟨a + b, hC ▸ Set.mem_iUnion.mpr ⟨i, (hK i).add_mem ha hb⟩, 1, zero_lt_one,
      fun s hs ↦ ?_⟩
    have h1 : 0 ≤ 1 + s := by linarith [hs.1]
    have h2 : 0 ≤ 1 - s := by linarith [hs.2]
    have hmem : (1 + s) • a + (1 - s) • b ∈ K i :=
      (hK i).add_mem ((hK i).2 a ha (1 + s) h1) ((hK i).2 b hb (1 - s) h2)
    have heq : (a + b) + s • (a - b) = (1 + s) • a + (1 - s) • b := by
      simp only [add_smul, sub_smul, smul_sub, one_smul]
      abel
    rw [heq, hC]
    exact Set.mem_iUnion.mpr ⟨i, hmem⟩

/-- For any finite family of nonempty convex cones covering `C`, `piecewiseLinearExpansion C`
equals `⋃ i, (K i - K i)`. -/
theorem piecewiseLinearExpansion_eq_iUnion_sub {ι : Type*} [Finite ι] {C : Set E}
    (K : ι → Set E) (hK : ∀ i, IsConvexCone (K i)) (hne : ∀ i, (K i).Nonempty)
    (hC : C = ⋃ i, K i) :
    piecewiseLinearExpansion C = ⋃ i, (K i - K i) := by
  rw [piecewiseLinearExpansion_eq_iUnion_span K hK hne hC]
  exact Set.iUnion_congr fun i ↦ (hK i).span_eq_sub (hne i)

/-- **Decomposition independence of the piecewise linear expansion** (Remark A.1(1)): any two
finite decompositions of `C` into nonempty convex cones yield the same union of spans. -/
theorem piecewiseLinearExpansion_eq_of_cone_cover {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {C : Set E} (K₁ : ι₁ → Set E) (hK₁ : ∀ i, IsConvexCone (K₁ i)) (hne₁ : ∀ i, (K₁ i).Nonempty)
    (hC₁ : C = ⋃ i, K₁ i) (K₂ : ι₂ → Set E) (hK₂ : ∀ j, IsConvexCone (K₂ j))
    (hne₂ : ∀ j, (K₂ j).Nonempty) (hC₂ : C = ⋃ j, K₂ j) :
    (⋃ i, (Submodule.span ℝ (K₁ i) : Set E)) = ⋃ j, (Submodule.span ℝ (K₂ j) : Set E) := by
  rw [← piecewiseLinearExpansion_eq_iUnion_span K₁ hK₁ hne₁ hC₁,
    piecewiseLinearExpansion_eq_iUnion_span K₂ hK₂ hne₂ hC₂]

/-- **Subspace covering of the piecewise linear expansion** (Remark A.1(2)): if `C` is covered by a
finset `s` of nonempty convex cones whose spans have dimension at most `k`, then
`piecewiseLinearExpansion C` is covered by at most `s.card` subspaces of dimension at most `k`. -/
theorem exists_finset_subspaces_piecewiseLinearExpansion {ι : Type*} {C : Set E}
    (s : Finset ι) (K : ι → Set E) (hK : ∀ i ∈ s, IsConvexCone (K i))
    (hne : ∀ i ∈ s, (K i).Nonempty) (hC : C = ⋃ i ∈ s, K i) {k : ℕ}
    (hdim : ∀ i ∈ s, Module.finrank ℝ (Submodule.span ℝ (K i)) ≤ k) :
    ∃ S : Finset (Submodule ℝ E), S.card ≤ s.card ∧
      piecewiseLinearExpansion C = ⋃ V ∈ S, (V : Set E) ∧
      ∀ V ∈ S, Module.finrank ℝ V ≤ k := by
  classical
  let S : Finset (Submodule ℝ E) := s.image fun i ↦ Submodule.span ℝ (K i)
  refine ⟨S, Finset.card_image_le, ?_, ?_⟩
  · have hC' : C = ⋃ i : s, K i.1 := by
      rw [hC]
      ext x
      simp
    rw [piecewiseLinearExpansion_eq_iUnion_span (fun i : s ↦ K i.1) (fun i ↦ hK i.1 i.2)
      (fun i ↦ hne i.1 i.2) hC']
    ext x
    simp [S]
  · intro V hV
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hV
    exact hdim i hi

/-- **Lower sandwiching inclusion** (Remark A.1(3)): any union of cones `C` is contained in
`piecewiseLinearExpansion C`. -/
theorem subset_piecewiseLinearExpansion {C : Set E}
    (hcone : ∀ x ∈ C, ∀ c : ℝ, 0 ≤ c → c • x ∈ C) :
    C ⊆ piecewiseLinearExpansion C := fun x hx ↦
  ⟨x, hx, 1, zero_lt_one, fun s hs ↦ by
    have heq : x + s • x = (1 + s) • x := by rw [add_smul, one_smul]
    rw [heq]
    exact hcone x hx (1 + s) (by linarith [hs.1])⟩

/-- **Upper sandwiching inclusion** (Remark A.1(3)): for any cone `C`,
`piecewiseLinearExpansion C ⊆ C - C`. -/
theorem piecewiseLinearExpansion_subset_sub {C : Set E}
    (hcone : ∀ x ∈ C, ∀ c : ℝ, 0 ≤ c → c • x ∈ C) :
    piecewiseLinearExpansion C ⊆ C - C := by
  rintro v ⟨y, hy, δ, hδ, hmem⟩
  have hs : δ / 2 ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hpos : 0 ≤ 2 / δ := div_nonneg (by norm_num) hδ.le
  have hy1 : (2 / δ) • (y + (δ / 2) • v) ∈ C := hcone _ (hmem (δ / 2) hs) (2 / δ) hpos
  have hy2 : (2 / δ) • y ∈ C := hcone y hy (2 / δ) hpos
  refine ⟨(2 / δ) • (y + (δ / 2) • v), hy1, (2 / δ) • y, hy2, ?_⟩
  dsimp only
  rw [smul_add, smul_smul, show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], one_smul,
    add_sub_cancel_left]

/-- **Strict containment witness** (Remark A.1(4)): in $\mathbb{R}^2$, the nonnegative quadrant
is a single convex cone strictly contained in its piecewise linear expansion. -/
theorem exists_ssubset_piecewiseLinearExpansion :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      IsConvexCone C ∧ C ⊂ piecewiseLinearExpansion C := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  have hC : IsConvexCone C := by
    refine ⟨fun x hx y hy a b ha hb _ ↦ ⟨?_, ?_⟩, fun x hx c hc ↦ ⟨?_, ?_⟩⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
    · simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hc hx.1
    · simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hc hx.2
  refine ⟨C, hC, subset_piecewiseLinearExpansion hC.2, ?_⟩
  intro hsub
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 1]
  have hv_mem : v ∈ piecewiseLinearExpansion C := by
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 2]
    refine ⟨y, ⟨by simp [y], by simp [y]⟩, 1, zero_lt_one, fun s hs ↦ ⟨?_, ?_⟩⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y, v, Matrix.cons_val_zero]
      linarith [hs.1, hs.2]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y, v, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      linarith [hs.1, hs.2]
  have hvC := hsub hv_mem
  have hv0 : 0 ≤ v 0 := hvC.1
  simp only [v, Matrix.cons_val_zero] at hv0
  norm_num at hv0

end Expansion

end Papers.arxiv_2310_04984
