module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Dual Representations and Sphere Maximizers of Seminorms on Inner Product Spaces

This module formalizes Section 2 (`\section{Preliminaries}`) of Stefan Gerdjikov and
Nikolai Nikolov, *Some inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$*
(`arXiv:2303.03210v1`), working over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`):

1. **Supremum-of-inner-products seminorms**:
   For any subset `U : Set V` with pointwise bounded inner products, `supInner U hU` defines the
   seminorm `v ↦ sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)`, with finite-set specialization
   `finsetSupInner 𝕜 U`. We prove that `supInner U hU` is positive definite (`∀ v, f v = 0 → v = 0`)
   if and only if `(Submodule.span 𝕜 U)ᗮ = ⊥` (`supInner_eq_zero_imp_iff_orthogonal_eq_bot`), and
   establish invariance under translation by `(Submodule.span 𝕜 U)ᗮ`
   (`supInner_add_of_mem_orthogonal`) and under orthogonal projection onto `(Submodule.span 𝕜 U)ᗮᗮ`
   in a complete space (`supInner_starProjection_orthogonal`).
2. **Dual representation of sphere-bounded seminorms** (`\label{basic}` part (1)):
   On any complete inner product space `V` over `𝕜`, every seminorm `f : Seminorm 𝕜 V` bounded
   above on the unit sphere admits a nonempty norm-bounded representing set `U : Set V` such that
   `f v = sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)` for all `v : V` (`exists_eq_sSup_norm_inner`), yielding
   an unconditional corollary on every finite-dimensional inner product space
   (`exists_eq_sSup_norm_inner_of_finiteDimensional`).
3. **Lower bound at unit-sphere maximizers** (`\label{basic}` part (2)):
   On any (not necessarily complete) inner product space `V` over `𝕜`, if `v₀` lies on the unit
   sphere and maximizes `f` on the unit sphere, then `‖⟪u, v₀⟫_𝕜‖ * f v₀ ≤ f u` for all `u : V`
   (`norm_inner_mul_le_of_isMaxOn_sphere`, `norm_inner_left_mul_le_of_isMaxOn_sphere`,
   `norm_inner_mul_le_of_eq_sSup_sphere`).

## Main declarations

* `Papers.arxiv_2303_03210.supInner`, `Papers.arxiv_2303_03210.supInner_def`,
  `Papers.arxiv_2303_03210.supInner_apply`,
  `Papers.arxiv_2303_03210.bddAbove_image_norm_inner_of_isBounded`: supremum-of-inner-products
  seminorms.
* `Papers.arxiv_2303_03210.finsetSupInner`, `Papers.arxiv_2303_03210.finsetSupInner_def`,
  `Papers.arxiv_2303_03210.finsetSupInner_apply`,
  `Papers.arxiv_2303_03210.norm_inner_le_finsetSupInner`,
  `Papers.arxiv_2303_03210.finsetSupInner_le_iff`,
  `Papers.arxiv_2303_03210.exists_mem_eq_finsetSupInner`: finite-set specialization and attainment
  of the supremum.
* `Papers.arxiv_2303_03210.supInner_eq_zero_imp_iff_forall`,
  `Papers.arxiv_2303_03210.supInner_eq_zero_imp_iff_orthogonal_eq_bot`,
  `Papers.arxiv_2303_03210.finsetSupInner_eq_zero_imp_iff_orthogonal_eq_bot`,
  `Papers.arxiv_2303_03210.supInner_add_of_mem_orthogonal`,
  `Papers.arxiv_2303_03210.supInner_starProjection_orthogonal`: definiteness and
  orthogonal-complement invariance.
* `Papers.arxiv_2303_03210.exists_eq_sSup_norm_inner`,
  `Papers.arxiv_2303_03210.exists_eq_sSup_norm_inner_of_finiteDimensional`: Hahn-Banach /
  Fréchet-Riesz dual representation on Hilbert and finite-dimensional inner product spaces.
* `Papers.arxiv_2303_03210.norm_inner_mul_le_of_isMaxOn_sphere`,
  `Papers.arxiv_2303_03210.norm_inner_left_mul_le_of_isMaxOn_sphere`,
  `Papers.arxiv_2303_03210.norm_inner_mul_le_of_eq_sSup_sphere`: sharp inner-product lower bound
  at unit-sphere maximizers.

## Source correspondence

* `main.tex` (`\section{Preliminaries}`,
  lines 194–256):
  * `\label{seminorm}` (lines 243–254): `supInner`, `finsetSupInner`,
    `supInner_eq_zero_imp_iff_forall`, `supInner_eq_zero_imp_iff_orthogonal_eq_bot`,
    `finsetSupInner_eq_zero_imp_iff_orthogonal_eq_bot`, `supInner_add_of_mem_orthogonal`,
    `supInner_starProjection_orthogonal`.
  * `\label{basic}` part (1) (lines 202–208, 217–225): `exists_eq_sSup_norm_inner`,
    `exists_eq_sSup_norm_inner_of_finiteDimensional`.
  * `\label{basic}` part (2) (lines 209–213, 227–240): `norm_inner_mul_le_of_isMaxOn_sphere`,
    `norm_inner_left_mul_le_of_isMaxOn_sphere`, `norm_inner_mul_le_of_eq_sSup_sphere`.

## Formalization Notes

In `main.tex` (`arXiv:2303.03210v1`, lines 195–208, 217–225), part
(1) of `\label{basic}` states the dual representation `f v = sup_{u ∈ U} |⟪v, u⟫|` on an arbitrary
inner product space `V` without assuming completeness, invoking the Riesz representation of bounded
linear functionals on `V` at lines 219–221. Adding `[CompleteSpace V]` restores the statement in
full (`exists_eq_sSup_norm_inner`), and all finite-dimensional applications hold unconditionally
(`exists_eq_sSup_norm_inner_of_finiteDimensional`); the standing-assumption-compliant incomplete
pre-Hilbert counterexample is formalized in `Papers.arxiv_2303_03210.DualCounterexample` and
documented in `README.md#formalization-notes`. By contrast, part (2) of `\label{basic}` requires
neither completeness nor orthonormal bases and holds on every inner product space
(`norm_inner_mul_le_of_eq_sSup_sphere`).
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03210

section SupInner

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-! ### 1. Supremum-of-inner-products seminorms -/

/-- For a subset `U : Set V` whose inner products with every vector `v : V` are bounded above in
norm, `supInner U hU` is the `𝕜`-seminorm sending `v` to `sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)`. -/
noncomputable def supInner (U : Set V)
    (hU : ∀ v : V, BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)) : Seminorm 𝕜 V where
  toFun v := sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)
  map_zero' := by
    simp only [inner_zero_left, norm_zero]
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    · rw [hUne.image_const, csSup_singleton]
  add_le' x y := by
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    · refine csSup_le (hUne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      calc
        ‖⟪x + y, u⟫_𝕜‖ = ‖⟪x, u⟫_𝕜 + ⟪y, u⟫_𝕜‖ := by rw [inner_add_left]
        _ ≤ ‖⟪x, u⟫_𝕜‖ + ‖⟪y, u⟫_𝕜‖ := norm_add_le _ _
        _ ≤ sSup ((fun u ↦ ‖⟪x, u⟫_𝕜‖) '' U) + sSup ((fun u ↦ ‖⟪y, u⟫_𝕜‖) '' U) :=
          add_le_add (le_csSup (hU x) (Set.mem_image_of_mem _ hu))
            (le_csSup (hU y) (Set.mem_image_of_mem _ hu))
  neg' x := by
    simp only [inner_neg_left, norm_neg]
  smul' c x := by
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    · have h_img : (fun u ↦ ‖⟪c • x, u⟫_𝕜‖) '' U =
          (fun r ↦ ‖c‖ * r) '' ((fun u ↦ ‖⟪x, u⟫_𝕜‖) '' U) := by
        ext r
        simp only [Set.mem_image, inner_smul_left, norm_mul, RCLike.norm_conj]
        exact ⟨fun ⟨u, hu, hr⟩ ↦ ⟨‖⟪x, u⟫_𝕜‖, ⟨u, hu, rfl⟩, hr⟩,
          fun ⟨_, ⟨u, hu, rfl⟩, hr⟩ ↦ ⟨u, hu, hr⟩⟩
      rw [h_img]
      by_cases hc : c = 0
      · subst hc
        simp only [norm_zero, zero_mul, (hUne.image _).image_const, csSup_singleton]
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        refine le_antisymm ?_ ?_
        · refine csSup_le ((hUne.image _).image _) ?_
          rintro _ ⟨r, hr, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup (hU x) hr) hc_pos.le
        · have hle : sSup ((fun u ↦ ‖⟪x, u⟫_𝕜‖) '' U) ≤
              ‖c‖⁻¹ * sSup ((fun r ↦ ‖c‖ * r) '' ((fun u ↦ ‖⟪x, u⟫_𝕜‖) '' U)) := by
            refine csSup_le (hUne.image _) fun r hr ↦ ?_
            rw [le_inv_mul_iff₀ hc_pos]
            refine le_csSup ?_ (Set.mem_image_of_mem (fun t ↦ ‖c‖ * t) hr)
            obtain ⟨B, hB⟩ := hU x
            refine ⟨‖c‖ * B, ?_⟩
            rintro _ ⟨t, ht, rfl⟩
            exact mul_le_mul_of_nonneg_left (hB ht) hc_pos.le
          calc
            ‖c‖ * sSup ((fun u ↦ ‖⟪x, u⟫_𝕜‖) '' U)
              ≤ ‖c‖ * (‖c‖⁻¹ * sSup ((fun r ↦ ‖c‖ * r) '' ((fun u ↦ ‖⟪x, u⟫_𝕜‖) '' U))) :=
                mul_le_mul_of_nonneg_left hle hc_pos.le
            _ = sSup ((fun r ↦ ‖c‖ * r) '' ((fun u ↦ ‖⟪x, u⟫_𝕜‖) '' U)) :=
                mul_inv_cancel_left₀ hc_pos.ne' _

/-- Explicit function-coercion unfolding equation for `supInner`. -/
theorem supInner_def (U : Set V) (hU : ∀ v : V, BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)) :
    ⇑(supInner U hU) = fun v ↦ sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U) := by
  rfl

/-- Pointwise evaluation of `supInner`. -/
@[simp, grind =]
theorem supInner_apply (U : Set V) (hU : ∀ v : V, BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)) (v : V) :
    supInner U hU v = sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U) := by
  rfl

/-- If `U : Set V` is bounded in norm, then `{‖⟪v, u⟫_𝕜‖ | u ∈ U}` is bounded above for every
vector `v : V`. -/
theorem bddAbove_image_norm_inner_of_isBounded {U : Set V} (hU : Bornology.IsBounded U) (v : V) :
    BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U) := by
  obtain ⟨C, hC⟩ := hU.exists_norm_le
  refine ⟨‖v‖ * max C 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  calc
    ‖⟪v, u⟫_𝕜‖ ≤ ‖v‖ * ‖u‖ := norm_inner_le_norm v u
    _ ≤ ‖v‖ * max C 0 :=
      mul_le_mul_of_nonneg_left ((hC u hu).trans (le_max_left C 0)) (norm_nonneg v)

variable (𝕜) in
/-- For a finite set `U : Finset V`, `finsetSupInner 𝕜 U` is the `𝕜`-seminorm sending `v` to
`sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' (U : Set V))`. -/
noncomputable def finsetSupInner (U : Finset V) : Seminorm 𝕜 V :=
  supInner (U : Set V) (bddAbove_image_norm_inner_of_isBounded U.finite_toSet.isBounded)

variable (𝕜) in
/-- Explicit unfolding equation for `finsetSupInner` in terms of `supInner`. -/
theorem finsetSupInner_def (U : Finset V) :
    finsetSupInner 𝕜 U =
      supInner (U : Set V) (bddAbove_image_norm_inner_of_isBounded U.finite_toSet.isBounded) := by
  rfl

variable (𝕜) in
/-- Pointwise evaluation of `finsetSupInner`. -/
@[simp, grind =]
theorem finsetSupInner_apply (U : Finset V) (v : V) :
    finsetSupInner 𝕜 U v = sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' (U : Set V)) := by
  rfl

/-- Every element `u ∈ U` gives a lower bound `‖⟪v, u⟫_𝕜‖ ≤ finsetSupInner 𝕜 U v`. -/
theorem norm_inner_le_finsetSupInner {U : Finset V} {u : V} (hu : u ∈ U) (v : V) :
    ‖⟪v, u⟫_𝕜‖ ≤ finsetSupInner 𝕜 U v :=
  le_csSup (bddAbove_image_norm_inner_of_isBounded U.finite_toSet.isBounded v)
    (Set.mem_image_of_mem _ hu)

/-- For any nonnegative real bound `r`, `finsetSupInner 𝕜 U v ≤ r` holds if and only if
`‖⟪v, u⟫_𝕜‖ ≤ r` for all `u ∈ U`. -/
theorem finsetSupInner_le_iff {U : Finset V} {v : V} {r : ℝ} (hr : 0 ≤ r) :
    finsetSupInner 𝕜 U v ≤ r ↔ ∀ u ∈ U, ‖⟪v, u⟫_𝕜‖ ≤ r := by
  constructor
  · exact fun h u hu ↦ (norm_inner_le_finsetSupInner hu v).trans h
  · intro h
    rw [finsetSupInner_apply]
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simpa using hr
    · refine csSup_le ((U.coe_nonempty.mpr hUne).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact h u hu

/-- On a nonempty finite set `U : Finset V`, the supremum `finsetSupInner 𝕜 U v` is attained at
some vector `u ∈ U`. -/
theorem exists_mem_eq_finsetSupInner {U : Finset V} (hU : U.Nonempty) (v : V) :
    ∃ u ∈ U, ‖⟪v, u⟫_𝕜‖ = finsetSupInner 𝕜 U v := by
  obtain ⟨u, hu, hmax⟩ := U.exists_max_image (fun u ↦ ‖⟪v, u⟫_𝕜‖) hU
  exact ⟨u, hu, le_antisymm (norm_inner_le_finsetSupInner hu v)
    ((finsetSupInner_le_iff (norm_nonneg _)).mpr hmax)⟩

private lemma supInner_eq_zero_iff {U : Set V}
    (hU : ∀ v : V, BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)) (v : V) :
    supInner U hU v = 0 ↔ ∀ u ∈ U, ⟪u, v⟫_𝕜 = 0 := by
  constructor
  · intro hv u hu
    have hle : ‖⟪v, u⟫_𝕜‖ ≤ 0 := by
      rw [← hv, supInner_apply]
      exact le_csSup (hU v) (Set.mem_image_of_mem _ hu)
    exact inner_eq_zero_symm.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  · intro hv
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp [supInner_apply]
    · refine le_antisymm ?_ (apply_nonneg (supInner U hU) v)
      rw [supInner_apply]
      refine csSup_le (hUne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      rw [inner_eq_zero_symm.mpr (hv u hu), norm_zero]

private lemma mem_span_orthogonal_iff_forall {U : Set V} {v : V} :
    v ∈ (Submodule.span 𝕜 U)ᗮ ↔ ∀ u ∈ U, ⟪u, v⟫_𝕜 = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hv u hu ↦ hv u (Submodule.subset_span hu), fun hv w hw ↦ ?_⟩
  induction hw using Submodule.span_induction with
  | mem u hu => exact hv u hu
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- The seminorm `supInner U hU` is positive definite (hence defines a norm) if and only if the
only vector orthogonal to every `u ∈ U` is `0`. -/
theorem supInner_eq_zero_imp_iff_forall {U : Set V}
    (hU : ∀ v : V, BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)) :
    (∀ v : V, supInner U hU v = 0 → v = 0) ↔ ∀ v : V, (∀ u ∈ U, ⟪u, v⟫_𝕜 = 0) → v = 0 := by
  simp_rw [supInner_eq_zero_iff]

/-- The seminorm `supInner U hU` is positive definite if and only if the orthogonal complement
`(Submodule.span 𝕜 U)ᗮ` is trivial. -/
theorem supInner_eq_zero_imp_iff_orthogonal_eq_bot {U : Set V}
    (hU : ∀ v : V, BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)) :
    (∀ v : V, supInner U hU v = 0 → v = 0) ↔ (Submodule.span 𝕜 U)ᗮ = ⊥ := by
  rw [supInner_eq_zero_imp_iff_forall, Submodule.eq_bot_iff]
  simp_rw [mem_span_orthogonal_iff_forall]

/-- For a finite set `U : Finset V`, `finsetSupInner 𝕜 U` is positive definite if and only if
`(Submodule.span 𝕜 (U : Set V))ᗮ = ⊥`. -/
theorem finsetSupInner_eq_zero_imp_iff_orthogonal_eq_bot (U : Finset V) :
    (∀ v : V, finsetSupInner 𝕜 U v = 0 → v = 0) ↔ (Submodule.span 𝕜 (U : Set V))ᗮ = ⊥ :=
  supInner_eq_zero_imp_iff_orthogonal_eq_bot _

/-- Adding any vector `u ∈ (Submodule.span 𝕜 U)ᗮ` leaves `supInner U hU` unchanged. -/
theorem supInner_add_of_mem_orthogonal {U : Set V}
    (hU : ∀ v : V, BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)) (v' : V) {u : V}
    (hu : u ∈ (Submodule.span 𝕜 U)ᗮ) :
    supInner U hU (v' + u) = supInner U hU v' := by
  simp only [supInner_apply]
  congr 1
  refine Set.image_congr fun w hw ↦ ?_
  have huw : ⟪u, w⟫_𝕜 = 0 := inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal _ _).mp hu w
    (Submodule.subset_span hw))
  rw [inner_add_left, huw, add_zero]

/-- In a complete inner product space `V`, `supInner U hU` is invariant under orthogonal projection
onto the closed span `(Submodule.span 𝕜 U)ᗮᗮ`. -/
theorem supInner_starProjection_orthogonal [CompleteSpace V] {U : Set V}
    (hU : ∀ v : V, BddAbove ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)) (v : V) :
    supInner U hU ((Submodule.span 𝕜 U)ᗮᗮ.starProjection v) = supInner U hU v := by
  let K := (Submodule.span 𝕜 U)ᗮ
  have hmem : v - Kᗮ.starProjection v ∈ (Submodule.span 𝕜 U)ᗮ := by
    rw [← Submodule.triorthogonal_eq_orthogonal]
    exact Submodule.sub_starProjection_mem_orthogonal v
  simpa only [K, add_sub_cancel] using
    (supInner_add_of_mem_orthogonal hU (Kᗮ.starProjection v) hmem).symm

/-! ### 2. Dual representation of sphere-bounded seminorms -/

private lemma exists_dual_extension_of_ne_zero (f : Seminorm 𝕜 V) {v : V} (hv : v ≠ 0) :
    ∃ g : Module.Dual 𝕜 V, g v = (f v : 𝕜) ∧ ∀ x : V, ‖g x‖ ≤ f x := by
  let e := (LinearEquiv.toSpanNonzeroSingleton 𝕜 V v hv).symm
  let L₀ : Module.Dual 𝕜 (𝕜 ∙ v) := (f v : 𝕜) • e.toLinearMap
  have hL₀_le : ∀ x : 𝕜 ∙ v, ‖L₀ x‖ ≤ f x := fun x ↦ by
    have hx : (x : V) = e x • v := by simp [e]
    have hL₀_eq : ‖L₀ x‖ = f x := by
      calc
        ‖L₀ x‖ = ‖(f v : 𝕜) * e x‖ := rfl
        _ = ‖e x‖ * f v := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg f v), mul_comm]
        _ = f (e x • v) := (map_smul_eq_mul f (e x) v).symm
        _ = f x := congrArg f hx.symm
    exact hL₀_eq.le
  obtain ⟨g, hg_ext, hg_le⟩ := Module.Dual.exists_extension_of_le_seminorm (𝕜 ∙ v) L₀ hL₀_le
  have hv_mem : v ∈ (𝕜 ∙ v) := Submodule.mem_span_singleton_self v
  have he_v : e ⟨v, hv_mem⟩ = 1 := by
    apply e.symm.injective
    ext
    simp [e]
  refine ⟨g, ?_, hg_le⟩
  rw [hg_ext ⟨v, hv_mem⟩]
  change (f v : 𝕜) * e ⟨v, hv_mem⟩ = (f v : 𝕜)
  rw [he_v, mul_one]

/-- On a complete inner product space `V` over `𝕜`, every `𝕜`-seminorm `f` bounded above on the
unit sphere admits a nonempty norm-bounded subset `U : Set V` such that
`f v = sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)` for every `v : V`. -/
theorem exists_eq_sSup_norm_inner [CompleteSpace V] (f : Seminorm 𝕜 V)
    (hBdd : BddAbove (f '' Metric.sphere (0 : V) 1)) :
    ∃ U : Set V, U.Nonempty ∧ Bornology.IsBounded U ∧
      ∀ v : V, f v = sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U) := by
  obtain ⟨M₀, hM₀⟩ := hBdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hf_bound : ∀ x : V, f x ≤ M * ‖x‖ := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_ne_K : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hx_pos.ne'
      let y : V := (‖x‖ : 𝕜)⁻¹ • x
      have hy_sphere : y ∈ Metric.sphere (0 : V) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hfy : f y ≤ M := (hM₀ (Set.mem_image_of_mem f hy_sphere)).trans (le_max_left M₀ 0)
      have hx_eq : x = (‖x‖ : 𝕜) • y := by
        dsimp [y]
        rw [smul_smul, mul_inv_cancel₀ hx_ne_K, one_smul]
      calc
        f x = f ((‖x‖ : 𝕜) • y) := congrArg f hx_eq
        _ = ‖(‖x‖ : 𝕜)‖ * f y := map_smul_eq_mul f _ _
        _ = f y * ‖x‖ := by rw [RCLike.norm_ofReal, abs_of_pos hx_pos, mul_comm]
        _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right hfy hx_pos.le
  have hex : ∀ v : V, ∃ u : V, ‖u‖ ≤ M ∧ (∀ x : V, ‖⟪x, u⟫_𝕜‖ ≤ f x) ∧ ‖⟪v, u⟫_𝕜‖ = f v :=
    fun v ↦ by
      by_cases hv : v = 0
      · exact ⟨0, by simpa using hM_nonneg, fun x ↦ by simp [apply_nonneg], by simp [hv]⟩
      · obtain ⟨g, hgv, hg_le⟩ := exists_dual_extension_of_ne_zero f hv
        let g_cont : StrongDual 𝕜 V := g.mkContinuous M fun x ↦ (hg_le x).trans (hf_bound x)
        let u : V := (InnerProductSpace.toDual 𝕜 V).symm g_cont
        have hu_inner : ∀ x : V, ⟪u, x⟫_𝕜 = g x := fun x ↦ by simp [u, g_cont]
        refine ⟨u, ?_, fun x ↦ ?_, ?_⟩
        · rw [LinearIsometryEquiv.norm_map]
          exact LinearMap.mkContinuous_norm_le g hM_nonneg _
        · rw [norm_inner_symm, hu_inner]
          exact hg_le x
        · rw [norm_inner_symm, hu_inner, hgv, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg f v)]
  choose ustar hu_norm hu_le hu_eq using hex
  refine ⟨Set.range ustar, ⟨ustar 0, ⟨0, rfl⟩⟩, isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩,
    fun v ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hu_norm v
  · refine le_antisymm ?_ ?_
    · rw [← hu_eq v]
      refine le_csSup ⟨f v, ?_⟩ ⟨ustar v, ⟨v, rfl⟩, rfl⟩
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact hu_le w v
    · refine csSup_le ⟨‖⟪v, ustar 0⟫_𝕜‖, ustar 0, ⟨0, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact hu_le w v

/-- On a finite-dimensional inner product space `V` over `𝕜`, every `𝕜`-seminorm `f` admits a
nonempty norm-bounded subset `U : Set V` such that `f v = sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U)` for all
`v : V`. -/
theorem exists_eq_sSup_norm_inner_of_finiteDimensional [FiniteDimensional 𝕜 V]
    (f : Seminorm 𝕜 V) :
    ∃ U : Set V, U.Nonempty ∧ Bornology.IsBounded U ∧
      ∀ v : V, f v = sSup ((fun u ↦ ‖⟪v, u⟫_𝕜‖) '' U) := by
  have _ : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  obtain ⟨C, _, hC⟩ := f.bound_of_continuous_normedSpace f.continuous_of_finiteDimensional
  refine exists_eq_sSup_norm_inner f ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_norm : ‖x‖ = 1 := by simpa using hx
  simpa [hx_norm] using hC x

/-! ### 3. Lower bound at unit-sphere maximizers -/

/-- On any inner product space `V` over `𝕜`, if `v₀` lies on the unit sphere and maximizes a
`𝕜`-seminorm `f` on the unit sphere, then `‖⟪v₀, u⟫_𝕜‖ * f v₀ ≤ f u` for every `u : V`. -/
theorem norm_inner_mul_le_of_isMaxOn_sphere (f : Seminorm 𝕜 V) {v₀ : V}
    (hv₀ : v₀ ∈ Metric.sphere (0 : V) 1) (hmax : IsMaxOn f (Metric.sphere (0 : V) 1) v₀) (u : V) :
    ‖⟪v₀, u⟫_𝕜‖ * f v₀ ≤ f u := by
  have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
  obtain ⟨L, hLv₀, hL_le⟩ := exists_dual_extension_of_ne_zero f hv₀_ne
  let w : V := u - ⟪v₀, u⟫_𝕜 • v₀
  have hvw : ⟪v₀, w⟫_𝕜 = 0 := by simp [w, inner_sub_right, inner_smul_right, hv₀_norm]
  have hLw : L w = 0 := by
    by_contra hLw
    have hw_ne : w ≠ 0 := fun hw0 ↦ hLw (by rw [hw0, map_zero])
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let e : V := (‖w‖ : 𝕜)⁻¹ • w
    have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hw_pos.ne']
    have hve : ⟪v₀, e⟫_𝕜 = 0 := by simp [e, inner_smul_right, hvw]
    have hLe_ne : L e ≠ 0 := by simp [e, map_smul, RCLike.ofReal_ne_zero.mpr hw_pos.ne', hLw]
    let z : V := (f v₀ : 𝕜) • v₀ + star (L e) • e
    have horth : ⟪(f v₀ : 𝕜) • v₀, star (L e) • e⟫_𝕜 = 0 := by
      simp [inner_smul_left, inner_smul_right, hve]
    have hz_sq : ‖z‖ ^ 2 = f v₀ ^ 2 + ‖L e‖ ^ 2 := by
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        ((f v₀ : 𝕜) • v₀) (star (L e) • e) horth
      have h1 : ‖(f v₀ : 𝕜) • v₀‖ = f v₀ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg f v₀), hv₀_norm, mul_one]
      have h2 : ‖star (L e) • e‖ = ‖L e‖ := by rw [norm_smul, norm_star, he_norm, mul_one]
      rw [h1, h2] at hpyth
      simpa only [z, sq] using hpyth
    have hLe_sq_pos : 0 < ‖L e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hLe_ne)
    have hz_pos : 0 < ‖z‖ := by
      have hz_sq_pos : 0 < ‖z‖ ^ 2 := by nlinarith [sq_nonneg (f v₀)]
      nlinarith [norm_nonneg z]
    have hfv₀_lt_z : f v₀ < ‖z‖ := by nlinarith [apply_nonneg f v₀, norm_nonneg z]
    have hLz : L z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
      have hconj : star (L e) * L e = ((‖L e‖ ^ 2 : ℝ) : 𝕜) := by simpa using RCLike.conj_mul (L e)
      calc
        L z = (f v₀ : 𝕜) * L v₀ + star (L e) * L e := by simp [z]
        _ = (f v₀ : 𝕜) * (f v₀ : 𝕜) + ((‖L e‖ ^ 2 : ℝ) : 𝕜) := by rw [hLv₀, hconj]
        _ = ((f v₀ ^ 2 + ‖L e‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
        _ = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by rw [hz_sq]
    let z' : V := (‖z‖ : 𝕜)⁻¹ • z
    have hz'_sphere : z' ∈ Metric.sphere (0 : V) 1 := by
      simp [z', norm_smul, inv_mul_cancel₀ hz_pos.ne']
    have hLz' : ‖L z'‖ = ‖z‖ := by
      have hz_ne_K : (‖z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hz_pos.ne'
      have hLz'_val : L z' = (‖z‖ : 𝕜) := by
        calc
          L z' = (‖z‖ : 𝕜)⁻¹ * L z := by simp [z']
          _ = (‖z‖ : 𝕜)⁻¹ * ((‖z‖ : 𝕜) * (‖z‖ : 𝕜)) := by rw [hLz]; push_cast; ring
          _ = (‖z‖ : 𝕜) := inv_mul_cancel_left₀ hz_ne_K _
      rw [hLz'_val, RCLike.norm_ofReal, abs_of_pos hz_pos]
    have hle1 : ‖L z'‖ ≤ f z' := hL_le z'
    have hle2 : f z' ≤ f v₀ := hmax hz'_sphere
    linarith
  have hu_decomp : u = ⟪v₀, u⟫_𝕜 • v₀ + w := by simp [w]
  have hLu : L u = ⟪v₀, u⟫_𝕜 * (f v₀ : 𝕜) := by
    calc
      L u = L (⟪v₀, u⟫_𝕜 • v₀ + w) := congrArg L hu_decomp
      _ = ⟪v₀, u⟫_𝕜 * L v₀ + L w := by simp
      _ = ⟪v₀, u⟫_𝕜 * (f v₀ : 𝕜) := by rw [hLv₀, hLw, add_zero]
  calc
    ‖⟪v₀, u⟫_𝕜‖ * f v₀ = ‖⟪v₀, u⟫_𝕜 * (f v₀ : 𝕜)‖ := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg f v₀)]
    _ = ‖L u‖ := by rw [hLu]
    _ ≤ f u := hL_le u

/-- Left-inner-product form of `norm_inner_mul_le_of_isMaxOn_sphere`: if `v₀` lies on the unit
sphere and maximizes `f` on the unit sphere, then `‖⟪u, v₀⟫_𝕜‖ * f v₀ ≤ f u` for all `u : V`. -/
theorem norm_inner_left_mul_le_of_isMaxOn_sphere (f : Seminorm 𝕜 V) {v₀ : V}
    (hv₀ : v₀ ∈ Metric.sphere (0 : V) 1) (hmax : IsMaxOn f (Metric.sphere (0 : V) 1) v₀) (u : V) :
    ‖⟪u, v₀⟫_𝕜‖ * f v₀ ≤ f u := by
  rw [norm_inner_symm]
  exact norm_inner_mul_le_of_isMaxOn_sphere f hv₀ hmax u

/-- If `f : Seminorm 𝕜 V` is bounded above on the unit sphere and `v₀` is a unit vector attaining
`f v₀ = sSup (f '' Metric.sphere (0 : V) 1)`, then `‖⟪u, v₀⟫_𝕜‖ * f v₀ ≤ f u` for every `u : V`. -/
theorem norm_inner_mul_le_of_eq_sSup_sphere (f : Seminorm 𝕜 V)
    (hBdd : BddAbove (f '' Metric.sphere (0 : V) 1)) {v₀ : V}
    (hv₀ : v₀ ∈ Metric.sphere (0 : V) 1) (hmax : f v₀ = sSup (f '' Metric.sphere (0 : V) 1))
    (u : V) :
    ‖⟪u, v₀⟫_𝕜‖ * f v₀ ≤ f u := by
  refine norm_inner_left_mul_le_of_isMaxOn_sphere f hv₀ (fun v hv ↦ ?_) u
  change f v ≤ f v₀
  exact hmax.symm ▸ le_csSup hBdd (Set.mem_image_of_mem f hv)

end SupInner

end Papers.arxiv_2303_03210
