module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, "Groupoid morphisms as an
   algebraic structure for nonautonomous dynamics", arXiv:2306.17655,
   https://arxiv.org/abs/2306.17655. Original paper copyright (c) 2023 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2306_17655.ODECotranslation

/-!
# Partial Cotranslations, Invariant Projectors, and Conjugations

Algebraic, linear-algebraic, and topological theory of partial cotranslations
`W : G → G → (X →L[𝕜] X)`, invariant projector families, orthogonal decompositions, linear ODE
realizations, and continuous and bounded conjugations on topological and Banach spaces, formalizing
Section 5.1–5.16 (`lines 797–1041`) of Néstor Jara, *Groupoid morphisms as an algebraic structure
for nonautonomous dynamics* (`arXiv:2306.17655`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_17655`:
* **Partial cotranslations & rank**: `IsPartialCotranslation`, `IsAddPartialCotranslation`,
  `IsCotranslation.isPartialCotranslation`, `IsAddCotranslation.isAddPartialCotranslation`,
  `IsOrthogonalPartialCotranslations`, `IsPartialCotranslation.idempotent_one`,
  `IsPartialCotranslation.mul_one_right`, `IsPartialCotranslation.one_mul_left`,
  `IsPartialCotranslation.ker_eq`, `IsPartialCotranslation.finrank_range_eq_right`,
  `finrank_ker_le_of_ker_comp_eq_ker`, `IsPartialCotranslation.finrank_range_eq`,
  `partialCotranslationRank`, `IsPartialCotranslation.finrank_range_eq_partialCotranslationRank`.
* **Projectors & ODE subbundles**: `IsProjectorFamily`, `IsInvariantProjector`,
  `IsOrthogonalProjectors`, `IsInvariantProjector.one_sub`, `isOrthogonalProjectors_self_one_sub`,
  `unitProjector`, `IsPartialCotranslation.isInvariantProjector_unitProjector`,
  `continuous_unitProjector`, `IsPartialCotranslation.finrank_range_unitProjector_eq`,
  `IsInvariantProjector.apply_eq_of_isCotranslation`,
  `IsInvariantProjector.finrank_range_eq_of_isCotranslation`,
  `IsInvariantProjector.continuous_of_isCotranslation`, `rankJumpPartialCotranslation`,
  `rankJumpProjector`, `finrank_range_rankJumpProjector_ne`, `projPartialCotranslation`,
  `IsPartialCotranslation.projPartialCotranslation`, `continuous_projPartialCotranslation`,
  `continuous_of_invariantProjector_odeCotranslation`,
  `isPartialCotranslation_proj_odeCotranslation`, `continuous_proj_odeCotranslation`,
  `invariantProjector_comm_linearODEEvol`, `odeSolution_mem_range_of_invariantProjector`,
  `shearInvariantProj`, `shearPartialCotranslation`, `shearPartialCotranslation_props`.
* **Orthogonal sums & conjugations**: `IsPartialCotranslation.add`,
  `continuous_add_partialCotranslation`, `isInvariantProjector_add_unitProjector`,
  `projPartialCotranslation_add_unitProjector`,
  `isOrthogonalPartialCotranslations_projPartialCotranslation`, `IsConjugatedPartialCotranslation`,
  `AreConjugatedPartialCotranslations`, `AreContinuouslyConjugated`, `IsBoundedConjugation`,
  `isBoundedConjugation_iff_bddAbove_union`, `isBoundedConjugation_iff_bddAbove_range_max`,
  `AreBoundedlyConjugated`, `conjPartialCotranslation`,
  `IsPartialCotranslation.conjPartialCotranslation`,
  `partialCotranslationRank_conjPartialCotranslation`, `continuous_conjPartialCotranslation`,
  `IsOrthogonalPartialCotranslations.conjPartialCotranslation`.

## Source correspondence

Corresponds to `main.tex` (Section 5.1–5.16, `lines 797–1041`):
* Def. 5.1 (`803–811`), Lem. 5.2 (, `817–823`), Lem. 5.3 (, `828–836`),
  Prop. 5.4 (, `838–857`), & Def. 5.5 (, `861–863`):
  `IsPartialCotranslation`, `IsOrthogonalPartialCotranslations`,
  `IsPartialCotranslation.idempotent_one`, `IsPartialCotranslation.ker_eq`,
  `finrank_ker_le_of_ker_comp_eq_ker`, `IsPartialCotranslation.finrank_range_eq`,
  `partialCotranslationRank`.
* Def. 5.6 (, `867–877`), Lem. 5.7 (`880–892`), Lem. 5.8 (, `894–902`),
  rank-jump witness (`905–916`), Prop. 5.9 (, `920–937`), & Ex. 5.10 (,
  `940–950`): `IsProjectorFamily`, `IsInvariantProjector`,
  `IsOrthogonalProjectors`, `unitProjector`,
  `IsInvariantProjector.finrank_range_eq_of_isCotranslation`,
  `IsInvariantProjector.continuous_of_isCotranslation`, `rankJumpProjector`,
  `finrank_range_rankJumpProjector_ne`, `projPartialCotranslation`,
  `odeSolution_mem_range_of_invariantProjector`, `shearPartialCotranslation_props`.
* Lemmas 5.11 (, `953–967`), 5.12 (, `969–982`), 5.13 (`984–991`),
  Def. 5.14 (`995–1004`), Lem. 5.15 (, `1011–1026`), & Lem. 5.16 (,
  `1028–1040`): `IsPartialCotranslation.add`, `isInvariantProjector_add_unitProjector`,
  `projPartialCotranslation_add_unitProjector`,
  `isOrthogonalPartialCotranslations_projPartialCotranslation`,
  `IsConjugatedPartialCotranslation`, `AreConjugatedPartialCotranslations`,
  `AreContinuouslyConjugated`, `IsBoundedConjugation`, `AreBoundedlyConjugated`,
  `conjPartialCotranslation`, `IsPartialCotranslation.conjPartialCotranslation`,
  `partialCotranslationRank_conjPartialCotranslation`, `continuous_conjPartialCotranslation`,
  `IsOrthogonalPartialCotranslations.conjPartialCotranslation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_17655

open Function Set Topology
open Dynamics (linearODEEvol isLinearODEEvol_linearODEEvol)

/-! ### 1. Partial Cotranslations, Orthogonality, and Idempotent Units -/

section PartialCotranslationBasic
variable {G 𝕜 X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
/-- Partial cotranslation predicate: `W g (k * h) = W (h * g) k * W g h` for all `g, h, k : G`. -/
def IsPartialCotranslation (W : G → G → (X →L[𝕜] X)) : Prop :=
  ∀ g h k : G, W g (k * h) = W (h * g) k * W g h
lemma isPartialCotranslation_def (W : G → G → (X →L[𝕜] X)) :
    IsPartialCotranslation W = (∀ g h k : G, W g (k * h) = W (h * g) k * W g h) := rfl
@[simp, grind =] lemma isPartialCotranslation_iff {W : G → G → (X →L[𝕜] X)} :
    IsPartialCotranslation W ↔ ∀ g h k : G, W g (k * h) = W (h * g) k * W g h := Iff.rfl
/-- Every unit-valued cotranslation `Z : G → G → (X →L[𝕜] X)ˣ` lifts to `IsPartialCotranslation`. -/
theorem IsCotranslation.isPartialCotranslation {Z : G → G → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation Z) : IsPartialCotranslation (fun g h ↦ (Z g h : X →L[𝕜] X)) :=
  fun g h k ↦ by dsimp only; rw [hZ g h k, Units.val_mul]
/-- Mutual orthogonality: `W (h * g) k * V g h = 0 ∧ V (h * g) k * W g h = 0` for all `g, h, k`. -/
def IsOrthogonalPartialCotranslations (W V : G → G → (X →L[𝕜] X)) : Prop :=
  ∀ g h k : G, W (h * g) k * V g h = 0 ∧ V (h * g) k * W g h = 0
lemma isOrthogonalPartialCotranslations_def (W V : G → G → (X →L[𝕜] X)) :
    IsOrthogonalPartialCotranslations W V =
      (∀ g h k : G, W (h * g) k * V g h = 0 ∧ V (h * g) k * W g h = 0) := rfl
@[simp, grind =] lemma isOrthogonalPartialCotranslations_iff {W V : G → G → (X →L[𝕜] X)} :
    IsOrthogonalPartialCotranslations W V ↔
      ∀ g h k : G, W (h * g) k * V g h = 0 ∧ V (h * g) k * W g h = 0 := Iff.rfl
/-- Mutual orthogonality of partial cotranslations is symmetric. -/
theorem IsOrthogonalPartialCotranslations.symm {W V : G → G → (X →L[𝕜] X)}
    (horth : IsOrthogonalPartialCotranslations W V) : IsOrthogonalPartialCotranslations V W :=
  fun g h k ↦ ⟨(horth g h k).2, (horth g h k).1⟩
/-- For a partial cotranslation `W`, every unit-fiber operator `W g 1` is idempotent. -/
theorem IsPartialCotranslation.idempotent_one {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g : G) : IsIdempotentElem (W g 1) := by
  change W g 1 * W g 1 = W g 1; simpa using (hW g 1 1).symm
/-- Right absorption by the unit-fiber operator: `W g h * W g 1 = W g h`. -/
theorem IsPartialCotranslation.mul_one_right {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g h : G) : W g h * W g 1 = W g h := by
  simpa using (hW g 1 h).symm
/-- Left absorption by the shifted unit-fiber operator: `W (h * g) 1 * W g h = W g h`. -/
theorem IsPartialCotranslation.one_mul_left {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g h : G) : W (h * g) 1 * W g h = W g h := by
  simpa using (hW g h 1).symm
/-- For a partial cotranslation `W`, `ker (W h g) = ker (W h k)` for all `h, g, k : G`. -/
theorem IsPartialCotranslation.ker_eq {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (h g k : G) :
    LinearMap.ker (W h g).toLinearMap = LinearMap.ker (W h k).toLinearMap := by
  have hle : ∀ a b : G, LinearMap.ker (W h a).toLinearMap ≤ LinearMap.ker (W h b).toLinearMap :=
    fun a b ξ hξ ↦ by
      have hξ' : W h a ξ = 0 := LinearMap.mem_ker.mp hξ
      have hfac : W h b = W (a * h) (b * a⁻¹) * W h a := by
        simpa [inv_mul_cancel_right] using hW h a (b * a⁻¹)
      refine LinearMap.mem_ker.mpr ?_
      change W h b ξ = 0; rw [hfac]
      change W (a * h) (b * a⁻¹) (W h a ξ) = 0; rw [hξ', map_zero]
  exact le_antisymm (hle g k) (hle k g)
end PartialCotranslationBasic

section AddPartialCotranslation
variable {G 𝕜 X : Type*} [AddGroup G] [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
  [TopologicalSpace X]
/-- Additive-domain partial cotranslation: `W g (k + h) = W (h + g) k * W g h` for all `g, h, k`. -/
def IsAddPartialCotranslation (W : G → G → (X →L[𝕜] X)) : Prop :=
  ∀ g h k : G, W g (k + h) = W (h + g) k * W g h
lemma isAddPartialCotranslation_def (W : G → G → (X →L[𝕜] X)) :
    IsAddPartialCotranslation W = (∀ g h k : G, W g (k + h) = W (h + g) k * W g h) := rfl
@[simp, grind =] lemma isAddPartialCotranslation_iff {W : G → G → (X →L[𝕜] X)} :
    IsAddPartialCotranslation W ↔ ∀ g h k : G, W g (k + h) = W (h + g) k * W g h := Iff.rfl
/-- Bridge between `IsAddPartialCotranslation` and `Multiplicative G`. -/
theorem isPartialCotranslation_comp_toAdd_iff (W : G → G → (X →L[𝕜] X)) :
    IsPartialCotranslation (fun g h : Multiplicative G ↦ W g.toAdd h.toAdd) ↔
      IsAddPartialCotranslation W :=
  ⟨fun hW g h k ↦ by simpa using hW (.ofAdd g) (.ofAdd h) (.ofAdd k),
   fun hW g h k ↦ hW g.toAdd h.toAdd k.toAdd⟩
/-- Bridge between `IsPartialCotranslation` and `IsAddPartialCotranslation` on `Additive H`. -/
theorem isAddPartialCotranslation_comp_toMul_iff {H : Type*} [Group H] (W : H → H → (X →L[𝕜] X)) :
    IsAddPartialCotranslation (fun g h : Additive H ↦ W g.toMul h.toMul) ↔
      IsPartialCotranslation W :=
  ⟨fun hW g h k ↦ by simpa using hW (.ofMul g) (.ofMul h) (.ofMul k),
   fun hW g h k ↦ hW g.toMul h.toMul k.toMul⟩
/-- Every additive-domain cotranslation `Z` lifts to `IsAddPartialCotranslation`. -/
theorem IsAddCotranslation.isAddPartialCotranslation {Z : G → G → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) : IsAddPartialCotranslation (fun g h ↦ (Z g h : X →L[𝕜] X)) :=
  fun g h k ↦ by dsimp only; rw [hZ g h k, Units.val_mul]
/-- For an additive-domain partial cotranslation `W`, every `W g 0` is idempotent. -/
theorem IsAddPartialCotranslation.idempotent_zero {W : G → G → (X →L[𝕜] X)}
    (hW : IsAddPartialCotranslation W) (g : G) : IsIdempotentElem (W g 0) :=
  ((isPartialCotranslation_comp_toAdd_iff W).mpr hW).idempotent_one (.ofAdd g)
/-- Right zero absorption: `W g h * W g 0 = W g h`. -/
theorem IsAddPartialCotranslation.mul_zero_right {W : G → G → (X →L[𝕜] X)}
    (hW : IsAddPartialCotranslation W) (g h : G) : W g h * W g 0 = W g h :=
  ((isPartialCotranslation_comp_toAdd_iff W).mpr hW).mul_one_right (.ofAdd g) (.ofAdd h)
/-- Left zero absorption: `W (h + g) 0 * W g h = W g h`. -/
theorem IsAddPartialCotranslation.zero_mul_left {W : G → G → (X →L[𝕜] X)}
    (hW : IsAddPartialCotranslation W) (g h : G) : W (h + g) 0 * W g h = W g h :=
  ((isPartialCotranslation_comp_toAdd_iff W).mpr hW).one_mul_left (.ofAdd g) (.ofAdd h)
end AddPartialCotranslation

/-! ### 2. Constant Finite-Dimensional Rank -/

section RankConstancy
variable {G 𝕜 X : Type*} [Group G] [DivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X]
/-- Rank of a partial cotranslation `W : G → G → (X →L[𝕜] X)` on a finite-dimensional space `X`. -/
noncomputable def partialCotranslationRank (W : G → G → (X →L[𝕜] X)) : ℕ :=
  Module.finrank 𝕜 (LinearMap.range (W 1 1).toLinearMap)
lemma partialCotranslationRank_def (W : G → G → (X →L[𝕜] X)) :
    partialCotranslationRank W = Module.finrank 𝕜 (LinearMap.range (W 1 1).toLinearMap) := rfl

section FiniteDim
variable [FiniteDimensional 𝕜 X]
private lemma finrank_range_unit_mul_unit (u₁ u₂ : (X →L[𝕜] X)ˣ) (A : X →L[𝕜] X) :
    Module.finrank 𝕜 (LinearMap.range ((u₁ : X →L[𝕜] X) * A * (u₂ : X →L[𝕜] X)).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range A.toLinearMap) := by
  let e₁ : X ≃ₗ[𝕜] X := (ContinuousLinearEquiv.ofUnit u₁).toLinearEquiv
  let e₂ : X ≃ₗ[𝕜] X := (ContinuousLinearEquiv.ofUnit u₂).toLinearEquiv
  have hker : LinearMap.ker ((u₁ : X →L[𝕜] X) * A * (u₂ : X →L[𝕜] X)).toLinearMap =
      (LinearMap.ker A.toLinearMap).comap e₂.toLinearMap := by
    ext ξ; simp only [LinearMap.mem_ker, Submodule.mem_comap]
    change e₁ (A (e₂ ξ)) = 0 ↔ A (e₂ ξ) = 0; exact map_eq_zero_iff e₁ e₁.injective
  have hfin : Module.finrank 𝕜
      (LinearMap.ker ((u₁ : X →L[𝕜] X) * A * (u₂ : X →L[𝕜] X)).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.ker A.toLinearMap) := by
    rw [hker, Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq e₂.symm (LinearMap.ker A.toLinearMap)
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker
    ((u₁ : X →L[𝕜] X) * A * (u₂ : X →L[𝕜] X)).toLinearMap
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  omega
/-- On finite-dimensional `X`, `W h g` and `W h k` have the same rank for all `h, g, k`. -/
theorem IsPartialCotranslation.finrank_range_eq_right {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (h g k : G) :
    Module.finrank 𝕜 (LinearMap.range (W h g).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (W h k).toLinearMap) := by
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker (W h g).toLinearMap
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker (W h k).toLinearMap
  rw [hW.ker_eq h g k] at hrn₁; omega
/-- On finite-dimensional `X`, `ker (A * B) = ker B` implies `finrank (ker A) ≤ finrank (ker B)`. -/
theorem finrank_ker_le_of_ker_comp_eq_ker {A B : X →L[𝕜] X}
    (hker : LinearMap.ker (A * B).toLinearMap = LinearMap.ker B.toLinearMap) :
    Module.finrank 𝕜 (LinearMap.ker A.toLinearMap) ≤
      Module.finrank 𝕜 (LinearMap.ker B.toLinearMap) := by
  have hinf : LinearMap.ker A.toLinearMap ⊓ LinearMap.range B.toLinearMap = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxA, y, rfl⟩; rw [Submodule.mem_bot]
    have hyAB : y ∈ LinearMap.ker (A * B).toLinearMap :=
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hxA)
    rw [hker] at hyAB; exact LinearMap.mem_ker.mp hyAB
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker A.toLinearMap) (LinearMap.range B.toLinearMap)
  rw [hinf, finrank_bot, add_zero] at hsup
  have hle := Submodule.finrank_le (LinearMap.ker A.toLinearMap ⊔ LinearMap.range B.toLinearMap)
  have hrn := LinearMap.finrank_range_add_finrank_ker B.toLinearMap; omega
/-- On finite-dimensional `X`, a partial cotranslation `W` has constant rank across `G × G`. -/
theorem IsPartialCotranslation.finrank_range_eq {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g h k l : G) :
    Module.finrank 𝕜 (LinearMap.range (W g h).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (W k l).toLinearMap) := by
  have hswap : ∀ a b : G, Module.finrank 𝕜 (LinearMap.range (W (b * a) b⁻¹).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (W a b).toLinearMap) := fun a b ↦ by
    have h1 : W (b * a) b⁻¹ * W a b = W a 1 := by simpa [inv_mul_cancel] using (hW a b b⁻¹).symm
    have h2 : W a b * W (b * a) b⁻¹ = W (b * a) 1 := by
      simpa [inv_mul_cancel_left, mul_inv_cancel] using (hW (b * a) b⁻¹ b).symm
    have hle₁ := finrank_ker_le_of_ker_comp_eq_ker (by rw [h1]; exact hW.ker_eq a 1 b)
    have hle₂ := finrank_ker_le_of_ker_comp_eq_ker (by rw [h2]; exact hW.ker_eq (b * a) 1 b⁻¹)
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker (W (b * a) b⁻¹).toLinearMap
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker (W a b).toLinearMap; omega
  have hmid := hswap g (k * g⁻¹); rw [inv_mul_cancel_right, mul_inv_rev, inv_inv] at hmid
  exact (hW.finrank_range_eq_right g h (k * g⁻¹)).trans
    (hmid.symm.trans (hW.finrank_range_eq_right k (g * k⁻¹) l))
/-- Every fiber `W g h` on a finite-dimensional space has rank `partialCotranslationRank W`. -/
theorem IsPartialCotranslation.finrank_range_eq_partialCotranslationRank
    {W : G → G → (X →L[𝕜] X)} (hW : IsPartialCotranslation W) (g h : G) :
    Module.finrank 𝕜 (LinearMap.range (W g h).toLinearMap) = partialCotranslationRank W :=
  hW.finrank_range_eq g h 1 1
end FiniteDim
end RankConstancy

/-! ### 3. Projectors, Invariant Projectors, and Unit-Space Projectors -/

section ProjectorFamilies
variable {G 𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
/-- Projector family predicate: `P g` is idempotent for every `g : G`. -/
def IsProjectorFamily (P : G → (X →L[𝕜] X)) : Prop := ∀ g : G, IsIdempotentElem (P g)
lemma isProjectorFamily_def (P : G → (X →L[𝕜] X)) :
    IsProjectorFamily P = (∀ g : G, IsIdempotentElem (P g)) := rfl
@[simp, grind =] lemma isProjectorFamily_iff {P : G → (X →L[𝕜] X)} :
    IsProjectorFamily P ↔ ∀ g : G, IsIdempotentElem (P g) := Iff.rfl
/-- Mutual orthogonality of operator families: `P g * Q g = 0 ∧ Q g * P g = 0` for all `g : G`. -/
def IsOrthogonalProjectors (P Q : G → (X →L[𝕜] X)) : Prop :=
  ∀ g : G, P g * Q g = 0 ∧ Q g * P g = 0
lemma isOrthogonalProjectors_def (P Q : G → (X →L[𝕜] X)) :
    IsOrthogonalProjectors P Q = (∀ g : G, P g * Q g = 0 ∧ Q g * P g = 0) := rfl
@[simp, grind =] lemma isOrthogonalProjectors_iff {P Q : G → (X →L[𝕜] X)} :
    IsOrthogonalProjectors P Q ↔ ∀ g : G, P g * Q g = 0 ∧ Q g * P g = 0 := Iff.rfl
/-- Symmetry of `IsOrthogonalProjectors`. -/
theorem IsOrthogonalProjectors.symm {P Q : G → (X →L[𝕜] X)}
    (horth : IsOrthogonalProjectors P Q) : IsOrthogonalProjectors Q P :=
  fun g ↦ ⟨(horth g).2, (horth g).1⟩
/-- Operator family `W(g, h) = V(g, h) * P(g)` right-multiplied by a projector family `P`. -/
def projPartialCotranslation (V : G → G → (X →L[𝕜] X)) (P : G → (X →L[𝕜] X)) (g h : G) :
    X →L[𝕜] X := V g h * P g
lemma projPartialCotranslation_def (V : G → G → (X →L[𝕜] X)) (P : G → (X →L[𝕜] X)) (g h : G) :
    projPartialCotranslation V P g h = V g h * P g := rfl
@[simp, grind =] lemma projPartialCotranslation_apply (V : G → G → (X →L[𝕜] X))
    (P : G → (X →L[𝕜] X)) (g h : G) : projPartialCotranslation V P g h = V g h * P g := rfl
end ProjectorFamilies

section InvariantAndUnitProjectors
variable {G 𝕜 X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
/-- Invariant projector for `V`: `IsProjectorFamily P` and `P(hg) V(g,h) = V(g,h) P(g)`. -/
def IsInvariantProjector (V : G → G → (X →L[𝕜] X)) (P : G → (X →L[𝕜] X)) : Prop :=
  IsProjectorFamily P ∧ ∀ g h : G, P (h * g) * V g h = V g h * P g
lemma isInvariantProjector_def (V : G → G → (X →L[𝕜] X)) (P : G → (X →L[𝕜] X)) :
    IsInvariantProjector V P =
      (IsProjectorFamily P ∧ ∀ g h : G, P (h * g) * V g h = V g h * P g) := rfl
@[simp, grind =] lemma isInvariantProjector_iff {V : G → G → (X →L[𝕜] X)} {P : G → (X →L[𝕜] X)} :
    IsInvariantProjector V P ↔
      IsProjectorFamily P ∧ ∀ g h : G, P (h * g) * V g h = V g h * P g := Iff.rfl
/-- Projector of the units space `P(g) = W(g, 1)` associated to `W : G → G → (X →L[𝕜] X)`. -/
def unitProjector (W : G → G → (X →L[𝕜] X)) (g : G) : X →L[𝕜] X := W g 1
lemma unitProjector_def (W : G → G → (X →L[𝕜] X)) : unitProjector W = fun g ↦ W g 1 := rfl
@[simp, grind =] lemma unitProjector_apply (W : G → G → (X →L[𝕜] X)) (g : G) :
    unitProjector W g = W g 1 := rfl
/-- The unit-space projector of a partial cotranslation `W` is an invariant projector for `W`. -/
theorem IsPartialCotranslation.isInvariantProjector_unitProjector {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) : IsInvariantProjector W (unitProjector W) :=
  ⟨fun g ↦ hW.idempotent_one g, fun g h ↦ (hW.one_mul_left g h).trans (hW.mul_one_right g h).symm⟩
/-- Right-multiplying a partial cotranslation `V` by an invariant projector `P` yields a partial
cotranslation. -/
theorem IsPartialCotranslation.projPartialCotranslation {V : G → G → (X →L[𝕜] X)}
    (hV : IsPartialCotranslation V) {P : G → (X →L[𝕜] X)} (hP : IsInvariantProjector V P) :
    IsPartialCotranslation (arxiv_2306_17655.projPartialCotranslation V P) := fun g h k ↦ by
  simp only [projPartialCotranslation_apply]
  calc V g (k * h) * P g = V g (k * h) * (P g * P g) := by rw [(hP.1 g).eq]
    _ = (V (h * g) k * V g h) * (P g * P g) := by rw [hV g h k]
    _ = V (h * g) k * (V g h * P g) * P g := by simp only [mul_assoc]
    _ = V (h * g) k * (P (h * g) * V g h) * P g := by rw [hP.2 g h]
    _ = (V (h * g) k * P (h * g)) * (V g h * P g) := by simp only [mul_assoc]
/-- Conjugation formula `P g = Z 1 g * P 1 * Z g g⁻¹` for an invariant projector of `Z`. -/
theorem IsInvariantProjector.apply_eq_of_isCotranslation {Z : G → G → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation Z) {P : G → (X →L[𝕜] X)}
    (hP : IsInvariantProjector (fun g h ↦ (Z g h : X →L[𝕜] X)) P) (g : G) :
    P g = (Z 1 g : X →L[𝕜] X) * P 1 * (Z g g⁻¹ : X →L[𝕜] X) := by
  have hcomm : P 1 * (Z g g⁻¹ : X →L[𝕜] X) = (Z g g⁻¹ : X →L[𝕜] X) * P g := by
    simpa [inv_mul_cancel] using hP.2 g g⁻¹
  have hcancel : (Z 1 g : X →L[𝕜] X) * (Z g g⁻¹ : X →L[𝕜] X) = 1 := by
    have hmul := congrArg (fun u : (X →L[𝕜] X)ˣ ↦ (u : X →L[𝕜] X)) (hZ g g⁻¹ g)
    rw [mul_inv_cancel, inv_mul_cancel, hZ.apply_one g, Units.val_one, Units.val_mul] at hmul
    exact hmul.symm
  rw [mul_assoc, hcomm, ← mul_assoc, hcancel, one_mul]
end InvariantAndUnitProjectors

section ComplementaryProjector
variable {G 𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X]
/-- If `P` is a projector family, then `1 - P` is a projector family. -/
theorem IsProjectorFamily.one_sub {P : G → (X →L[𝕜] X)} (hP : IsProjectorFamily P) :
    IsProjectorFamily (1 - P) := fun g ↦ (hP g).one_sub
/-- Any projector family `P` and its complement `1 - P` are mutually orthogonal. -/
theorem isOrthogonalProjectors_self_one_sub {P : G → (X →L[𝕜] X)} (hP : IsProjectorFamily P) :
    IsOrthogonalProjectors P (1 - P) := fun g ↦ by
  simp only [Pi.sub_apply, Pi.one_apply, mul_sub, sub_mul, mul_one, one_mul, (hP g).eq, sub_self,
    and_self]
/-- If `P` is an invariant projector associated to `V`, then `1 - P` is also invariant for `V`. -/
theorem IsInvariantProjector.one_sub [Group G] {V : G → G → (X →L[𝕜] X)} {P : G → (X →L[𝕜] X)}
    (hP : IsInvariantProjector V P) : IsInvariantProjector V (1 - P) := by
  refine ⟨IsProjectorFamily.one_sub hP.1, fun g h ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.one_apply, sub_mul, mul_sub, one_mul, mul_one, hP.2 g h]
end ComplementaryProjector

section ProjectorRankAndContinuity
section ProjectorFiniteDim
variable {G 𝕜 X : Type*} [Group G] [DivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [FiniteDimensional 𝕜 X]
/-- On finite-dimensional `X`, `unitProjector W` has constant rank `partialCotranslationRank W`. -/
theorem IsPartialCotranslation.finrank_range_unitProjector_eq {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g : G) :
    Module.finrank 𝕜 (LinearMap.range (unitProjector W g).toLinearMap) =
      partialCotranslationRank W := hW.finrank_range_eq_partialCotranslationRank g 1
/-- On finite-dimensional `X`, an invariant projector `P` of `Z` has constant rank across `G`. -/
theorem IsInvariantProjector.finrank_range_eq_of_isCotranslation {Z : G → G → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation Z) {P : G → (X →L[𝕜] X)}
    (hP : IsInvariantProjector (fun g h ↦ (Z g h : X →L[𝕜] X)) P) (g h : G) :
    Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (P h).toLinearMap) := by
  have h1 : ∀ k : G, Module.finrank 𝕜 (LinearMap.range (P k).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (P 1).toLinearMap) := fun k ↦ by
    rw [hP.apply_eq_of_isCotranslation hZ k]; exact finrank_range_unit_mul_unit (Z 1 k) (Z k k⁻¹) _
  exact (h1 g).trans (h1 h).symm
end ProjectorFiniteDim

section NormedContinuity
variable {G 𝕜 X : Type*} [TopologicalSpace G] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- Joint continuity of `W` implies continuity of `unitProjector W`. -/
theorem continuous_unitProjector [Group G] {W : G → G → (X →L[𝕜] X)}
    (hW : Continuous (Function.uncurry W)) : Continuous (unitProjector W) :=
  hW.comp (continuous_id.prodMk continuous_const)
/-- Joint continuity of `projPartialCotranslation V P` from continuity of `V` and `P`. -/
theorem continuous_projPartialCotranslation {V : G → G → (X →L[𝕜] X)}
    (hV : Continuous (Function.uncurry V)) {P : G → (X →L[𝕜] X)} (hP : Continuous P) :
    Continuous (Function.uncurry (projPartialCotranslation V P)) := hV.mul (hP.comp continuous_fst)
/-- Joint continuity of the sum `W + V` of two continuous operator families. -/
theorem continuous_add_partialCotranslation {W V : G → G → (X →L[𝕜] X)}
    (hW : Continuous (Function.uncurry W)) (hV : Continuous (Function.uncurry V)) :
    Continuous (Function.uncurry (W + V)) := hW.add hV
/-- If `Z : G → G → (X →L[𝕜] X)ˣ` is jointly continuous on a topological group `G`, then every
invariant projector `P` associated to `Z` is continuous. -/
theorem IsInvariantProjector.continuous_of_isCotranslation [Group G] [IsTopologicalGroup G]
    {Z : G → G → (X →L[𝕜] X)ˣ} (hZ : IsCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (fun g h ↦ (Z g h : X →L[𝕜] X))))
    {P : G → (X →L[𝕜] X)} (hP : IsInvariantProjector (fun g h ↦ (Z g h : X →L[𝕜] X)) P) :
    Continuous P := by
  rw [funext (hP.apply_eq_of_isCotranslation hZ)]
  exact ((hZ_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
    (hZ_cont.comp (continuous_id.prodMk continuous_inv))
end NormedContinuity
end ProjectorRankAndContinuity
/-! ### 4. Non-Constant-Rank Invariant Projector Counterexample on `EuclideanSpace ℝ (Fin 2)` -/
private lemma finrank_range_coordProj (j : Fin 2) :
    Module.finrank ℝ (LinearMap.range ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).smulRight
      (EuclideanSpace.single j (1 : ℝ))).toLinearMap) = 1 := by
  have hrange : LinearMap.range ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).smulRight
      (EuclideanSpace.single j (1 : ℝ))).toLinearMap = ℝ ∙ EuclideanSpace.single j (1 : ℝ) := by
    ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Submodule.mem_span_singleton]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x j, by rw [← hx]; rfl⟩,
      fun ⟨c, hc⟩ ↦ ⟨c • EuclideanSpace.single j (1 : ℝ), ?_⟩⟩
    rw [← hc]; ext i; simp [EuclideanSpace.single]
  have hne : EuclideanSpace.single j (1 : ℝ) ≠ 0 := fun h0 ↦ by
    simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) h0
  rw [hrange, finrank_span_singleton hne]
section RankJumpCounterexample
/-- Coordinate projection `(x₀, x₁) ↦ (0, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coord1Proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
lemma coord1Proj_def : coord1Proj =
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := rfl
@[simp, grind =] lemma coord1Proj_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    coord1Proj x i = if i = 1 then x 1 else 0 := by
  fin_cases i <;> simp [coord1Proj_def, EuclideanSpace.single]
@[simp] lemma coord1Proj_mul_self : coord1Proj * coord1Proj = coord1Proj := by
  ext x i; fin_cases i <;> simp [ContinuousLinearMap.mul_def]
/-- Planar partial cotranslation `W(m, n) = diag(0, 2^n)` on `Multiplicative ℤ`. -/
noncomputable def rankJumpPartialCotranslation (_m n : Multiplicative ℤ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ((2 : ℝ) ^ n.toAdd) • coord1Proj
lemma rankJumpPartialCotranslation_def (m n : Multiplicative ℤ) :
    rankJumpPartialCotranslation m n = ((2 : ℝ) ^ n.toAdd) • coord1Proj := rfl
@[simp, grind =] lemma rankJumpPartialCotranslation_apply (m n : Multiplicative ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    rankJumpPartialCotranslation m n x i = if i = 1 then (2 : ℝ) ^ n.toAdd * x 1 else 0 := by
  simp [rankJumpPartialCotranslation_def, mul_ite, mul_zero]
/-- Parity-switching projector `P(n) = diag(0, 1)` on even `n` and `Id` on odd `n`. -/
noncomputable def rankJumpProjector (n : Multiplicative ℤ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if Even n.toAdd then coord1Proj else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
lemma rankJumpProjector_def (n : Multiplicative ℤ) : rankJumpProjector n =
    if Even n.toAdd then coord1Proj else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := rfl
/-- `rankJumpPartialCotranslation` is a partial cotranslation on `Multiplicative ℤ`. -/
theorem isPartialCotranslation_rankJumpPartialCotranslation :
    IsPartialCotranslation rankJumpPartialCotranslation := fun g h k ↦ by
  rw [rankJumpPartialCotranslation_def, rankJumpPartialCotranslation_def,
    rankJumpPartialCotranslation_def, toAdd_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    smul_smul, ← ContinuousLinearMap.mul_def, coord1Proj_mul_self]
/-- `rankJumpProjector` is an invariant projector for `rankJumpPartialCotranslation`. -/
theorem isInvariantProjector_rankJumpProjector :
    IsInvariantProjector rankJumpPartialCotranslation rankJumpProjector := by
  refine ⟨fun n ↦ ?_, fun g h ↦ ?_⟩
  · change rankJumpProjector n * rankJumpProjector n = rankJumpProjector n
    rw [rankJumpProjector_def]; split_ifs <;> simp [← ContinuousLinearMap.one_def]
  · have hleft : rankJumpProjector (h * g) * coord1Proj = coord1Proj := by
      rw [rankJumpProjector_def]; split_ifs <;> simp [← ContinuousLinearMap.one_def]
    have hright : coord1Proj * rankJumpProjector g = coord1Proj := by
      rw [rankJumpProjector_def]; split_ifs <;> simp [← ContinuousLinearMap.one_def]
    rw [rankJumpPartialCotranslation_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, hleft, hright]
/-- At `1` (even integer `0`), `rankJumpProjector 1` has rank `1`. -/
theorem finrank_range_rankJumpProjector_one :
    Module.finrank ℝ (LinearMap.range (rankJumpProjector 1).toLinearMap) = 1 := by
  rw [show rankJumpProjector 1 = coord1Proj by simp [rankJumpProjector_def], coord1Proj_def]
  exact finrank_range_coordProj 1
/-- At `Multiplicative.ofAdd 1` (odd integer `1`), `rankJumpProjector (.ofAdd 1)` has rank `2`. -/
theorem finrank_range_rankJumpProjector_ofAdd_one :
    Module.finrank ℝ (LinearMap.range (rankJumpProjector (.ofAdd 1)).toLinearMap) = 2 := by
  have heq : rankJumpProjector (.ofAdd 1) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp [rankJumpProjector_def, Int.not_even_one]
  have htop : LinearMap.range
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩
  rw [heq, htop, finrank_top, finrank_euclideanSpace_fin]
/-- Counterexample showing that an invariant projector of a partial cotranslation need not have
constant rank (`1 ≠ 2`). -/
theorem finrank_range_rankJumpProjector_ne :
    Module.finrank ℝ (LinearMap.range (rankJumpProjector 1).toLinearMap) ≠
      Module.finrank ℝ (LinearMap.range (rankJumpProjector (.ofAdd 1)).toLinearMap) := by
  rw [finrank_range_rankJumpProjector_one, finrank_range_rankJumpProjector_ofAdd_one]; decide
/-- The rank of `rankJumpPartialCotranslation` itself is `1`. -/
theorem partialCotranslationRank_rankJumpPartialCotranslation :
    partialCotranslationRank rankJumpPartialCotranslation = 1 := by
  rw [partialCotranslationRank_def, show rankJumpPartialCotranslation 1 1 = rankJumpProjector 1 by
    simp [rankJumpPartialCotranslation_def, rankJumpProjector_def],
    finrank_range_rankJumpProjector_one]
end RankJumpCounterexample

/-! ### 5. Linear Nonautonomous ODE Invariant Projectors and Planar Shear Witness -/

section LinearODEInvariantProjectors
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private lemma isCotranslation_ode_mul (A : ℝ → E →L[ℝ] E) (hA : Continuous A) :
    IsCotranslation (fun s t : Multiplicative ℝ ↦ odeCotranslation A hA s.toAdd t.toAdd) :=
  (isCotranslation_comp_toAdd_iff _).mpr (isAddCotranslation_odeCotranslation A hA)
private lemma continuous_uncurry_ode_mul (A : ℝ → E →L[ℝ] E) (hA : Continuous A) :
    Continuous (Function.uncurry
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E))) :=
  (continuous_uncurry_odeCotranslation A hA).comp
    ((continuous_toAdd.comp continuous_fst).prodMk (continuous_toAdd.comp continuous_snd))
/-- Every invariant projector `P` associated to `odeCotranslation A hA` is continuous. -/
theorem continuous_of_invariantProjector_odeCotranslation {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {P : Multiplicative ℝ → (E →L[ℝ] E)} (hP : IsInvariantProjector
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E)) P) :
    Continuous P :=
  hP.continuous_of_isCotranslation (isCotranslation_ode_mul A hA) (continuous_uncurry_ode_mul A hA)
/-- Right-multiplying `odeCotranslation A hA` by an invariant projector `P` gives a partial
cotranslation. -/
theorem isPartialCotranslation_proj_odeCotranslation {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {P : Multiplicative ℝ → (E →L[ℝ] E)} (hP : IsInvariantProjector
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E)) P) :
    IsPartialCotranslation (projPartialCotranslation
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E)) P) :=
  (isCotranslation_ode_mul A hA).isPartialCotranslation.projPartialCotranslation hP
/-- Right-multiplying `odeCotranslation A hA` by an invariant projector `P` is continuous. -/
theorem continuous_proj_odeCotranslation {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {P : Multiplicative ℝ → (E →L[ℝ] E)} (hP : IsInvariantProjector
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E)) P) :
    Continuous (Function.uncurry (projPartialCotranslation
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E)) P)) :=
  continuous_projPartialCotranslation (continuous_uncurry_ode_mul A hA)
    (continuous_of_invariantProjector_odeCotranslation hA hP)
/-- An invariant projector `P` for `odeCotranslation A hA` intertwines `linearODEEvol A`. -/
theorem invariantProjector_comm_linearODEEvol {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {P : Multiplicative ℝ → (E →L[ℝ] E)} (hP : IsInvariantProjector
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E)) P)
    (t s : ℝ) : P (.ofAdd t) * linearODEEvol A t s = linearODEEvol A t s * P (.ofAdd s) := by
  have h := hP.2 (.ofAdd s) (.ofAdd (t - s)); dsimp only at h
  rwa [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, coe_odeCotranslation, sub_add_cancel] at h
/-- Range invariance of `linearODEEvol A` under an invariant projector `P`. -/
theorem linearODEEvol_mem_range_of_invariantProjector {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {P : Multiplicative ℝ → (E →L[ℝ] E)} (hP : IsInvariantProjector
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E)) P)
    {s : ℝ} {ξ : E} (hξ : ξ ∈ LinearMap.range (P (.ofAdd s)).toLinearMap) (t : ℝ) :
    linearODEEvol A t s ξ ∈ LinearMap.range (P (.ofAdd t)).toLinearMap := by
  rcases hξ with ⟨v, rfl⟩
  exact ⟨linearODEEvol A t s v,
    DFunLike.congr_fun (invariantProjector_comm_linearODEEvol hA hP t s) v⟩
/-- Solutions of `x'(t) = A(t) x(t)` starting in `range (P (.ofAdd s))` stay in
`range (P (.ofAdd t))`. -/
theorem odeSolution_mem_range_of_invariantProjector {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {P : Multiplicative ℝ → (E →L[ℝ] E)} (hP : IsInvariantProjector
      (fun s t : Multiplicative ℝ ↦ (odeCotranslation A hA s.toAdd t.toAdd : E →L[ℝ] E)) P)
    {x : ℝ → E} (hx : IsODESolution (fun t ↦ (A t).toLinearMap) x) {s : ℝ}
    (hxs : x s ∈ LinearMap.range (P (.ofAdd s)).toLinearMap) (t : ℝ) :
    x t ∈ LinearMap.range (P (.ofAdd t)).toLinearMap := by
  have hev := isLinearODEEvol_linearODEEvol hA
  have hderiv0 : ∀ τ : ℝ, HasDerivAt (fun τ ↦ linearODEEvol A t τ (x τ)) 0 τ := fun τ ↦ by
    simpa [neg_apply, ContinuousLinearMap.comp_apply, neg_add_cancel] using
      (hev.hasDerivAt_snd hA t τ).clm_apply (hx τ)
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hderiv0 τ).differentiableAt)
    (fun τ ↦ (hderiv0 τ).deriv) t s
  rw [hev.diag t, ContinuousLinearMap.id_apply] at hconst; rw [hconst]
  exact linearODEEvol_mem_range_of_invariantProjector hA hP hxs t
end LinearODEInvariantProjectors

section ShearODEWitness
/-- Coordinate projection `(x₀, x₁) ↦ (x₀, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coord0Proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
lemma coord0Proj_def : coord0Proj =
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := rfl
@[simp, grind =] lemma coord0Proj_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    coord0Proj x i = if i = 0 then x 0 else 0 := by
  fin_cases i <;> simp [coord0Proj_def, EuclideanSpace.single]
/-- Time-dependent rank-1 invariant projector `P(t)(x₀, x₁) = (x₀ - (t^2 / 2) * x₁, 0)` for
`x'(t) = shearGenerator t x(t)`. -/
noncomputable def shearInvariantProj (t : Multiplicative ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  coord0Proj - shearCLM (t.toAdd ^ 2 / 2)
lemma shearInvariantProj_def (t : Multiplicative ℝ) :
    shearInvariantProj t = coord0Proj - shearCLM (t.toAdd ^ 2 / 2) := rfl
/-- Projected partial cotranslation associated to `shearGenerator` and `shearInvariantProj`. -/
noncomputable def shearPartialCotranslation : Multiplicative ℝ → Multiplicative ℝ →
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  projPartialCotranslation (fun s t : Multiplicative ℝ ↦
    (odeCotranslation shearGenerator continuous_shearGenerator s.toAdd t.toAdd :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) shearInvariantProj
/-- `shearInvariantProj` is invariant for the planar shear ODE cotranslation. -/
theorem isInvariantProjector_shearInvariantProj : IsInvariantProjector
    (fun s t : Multiplicative ℝ ↦
      (odeCotranslation shearGenerator continuous_shearGenerator s.toAdd t.toAdd :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) shearInvariantProj := by
  refine ⟨fun t ↦ ?_, fun s t ↦ ?_⟩
  · change shearInvariantProj t * shearInvariantProj t = shearInvariantProj t
    ext x i; fin_cases i <;> simp [shearInvariantProj_def, ContinuousLinearMap.mul_def]
  · dsimp only; rw [odeCotranslation_shearGenerator_apply]
    have h10 : ((1 : Fin 2) = 0) = False := eq_false (by decide)
    ext x i; fin_cases i
    · simp only [Fin.zero_eta, shearInvariantProj_def, toAdd_mul, mul_apply_eq_comp, add_apply,
        sub_apply, ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.sub_apply, coord0Proj_apply,
        shearCLM_apply, h10, ↓reduceIte]; ring
    · simp [shearInvariantProj_def, mul_apply_eq_comp, add_apply, sub_apply]
/-- Concrete witness: `shearInvariantProj` is continuous and non-constant, and
`shearPartialCotranslation` is a continuous rank-`1` partial cotranslation. -/
theorem shearPartialCotranslation_props :
    Continuous shearInvariantProj ∧ shearInvariantProj 1 ≠ shearInvariantProj (.ofAdd 1) ∧
      IsPartialCotranslation shearPartialCotranslation ∧
      Continuous (Function.uncurry shearPartialCotranslation) ∧
      partialCotranslationRank shearPartialCotranslation = 1 ∧
      ∀ t s : ℝ, shearInvariantProj (.ofAdd t) * linearODEEvol shearGenerator t s =
        linearODEEvol shearGenerator t s * shearInvariantProj (.ofAdd s) := by
  have hinv := isInvariantProjector_shearInvariantProj
  refine ⟨continuous_of_invariantProjector_odeCotranslation continuous_shearGenerator hinv,
    fun hconst ↦ ?_,
    isPartialCotranslation_proj_odeCotranslation continuous_shearGenerator hinv,
    continuous_proj_odeCotranslation continuous_shearGenerator hinv, ?_,
    invariantProjector_comm_linearODEEvol continuous_shearGenerator hinv⟩
  · have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) hconst
    simp [shearInvariantProj_def, EuclideanSpace.single] at hval
  · have h11 : shearPartialCotranslation 1 1 = coord0Proj := by
      change (odeCotranslation shearGenerator continuous_shearGenerator
          (1 : Multiplicative ℝ).toAdd (1 : Multiplicative ℝ).toAdd :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) *
        shearInvariantProj 1 = coord0Proj
      rw [odeCotranslation_shearGenerator_apply]; ext x i
      fin_cases i <;> simp [shearInvariantProj_def, mul_apply_eq_comp, add_apply, sub_apply]
    rw [partialCotranslationRank_def, h11, coord0Proj_def]; exact finrank_range_coordProj 0
end ShearODEWitness

/-! ### 6. Sums and Orthogonal Decompositions of Partial Cotranslations -/

section OrthogonalSums
section SemiringAdd
variable {G 𝕜 X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousAdd X]
/-- The sum `W + V` of mutually orthogonal partial cotranslations is a partial cotranslation. -/
theorem IsPartialCotranslation.add {W V : G → G → (X →L[𝕜] X)} (hW : IsPartialCotranslation W)
    (hV : IsPartialCotranslation V) (horth : IsOrthogonalPartialCotranslations W V) :
    IsPartialCotranslation (W + V) := fun g h k ↦ by
  simp only [Pi.add_apply, hW g h k, hV g h k, add_mul, mul_add, (horth g h k).1, (horth g h k).2,
    add_zero, zero_add]
/-- If `W` is a partial cotranslation and `W, V` are mutually orthogonal, then `unitProjector W` is
an invariant projector associated to `W + V`. -/
theorem isInvariantProjector_add_unitProjector {W V : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (horth : IsOrthogonalPartialCotranslations W V) :
    IsInvariantProjector (W + V) (unitProjector W) := by
  refine ⟨hW.isInvariantProjector_unitProjector.1, fun g h ↦ ?_⟩
  have h1 : W (h * g) 1 * V g h = 0 := (horth g h 1).1
  have h2 : V g h * W g 1 = 0 := by simpa [one_mul] using (horth g 1 h).2
  simp only [Pi.add_apply, unitProjector_apply, mul_add, add_mul, h1, h2, add_zero,
    hW.one_mul_left g h, hW.mul_one_right g h]
/-- Right-multiplying `W + V` by `unitProjector W` for mutually orthogonal `W, V` recovers `W`. -/
theorem projPartialCotranslation_add_unitProjector {W V : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (horth : IsOrthogonalPartialCotranslations W V) :
    projPartialCotranslation (W + V) (unitProjector W) = W := by
  ext g h : 2; have h2 : V g h * W g 1 = 0 := by simpa [one_mul] using (horth g 1 h).2
  simp only [projPartialCotranslation_apply, Pi.add_apply, unitProjector_apply, add_mul, h2,
    add_zero, hW.mul_one_right g h]
/-- Symmetric right-summand invariance: `unitProjector V` is invariant for `W + V`. -/
theorem isInvariantProjector_add_unitProjector_right {W V : G → G → (X →L[𝕜] X)}
    (hV : IsPartialCotranslation V) (horth : IsOrthogonalPartialCotranslations W V) :
    IsInvariantProjector (W + V) (unitProjector V) := by
  rw [add_comm]; exact isInvariantProjector_add_unitProjector hV horth.symm
/-- Symmetric right-summand recovery: `projPartialCotranslation (W + V) (unitProjector V) = V`. -/
theorem projPartialCotranslation_add_unitProjector_right {W V : G → G → (X →L[𝕜] X)}
    (hV : IsPartialCotranslation V) (horth : IsOrthogonalPartialCotranslations W V) :
    projPartialCotranslation (W + V) (unitProjector V) = V := by
  rw [add_comm]; exact projPartialCotranslation_add_unitProjector hV horth.symm
end SemiringAdd

section OrthogonalProjectionsAndConjugationAlgebra
variable {G 𝕜 X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
/-- Mutually orthogonal invariant projectors `P, Q` of `V` induce mutually orthogonal `V_P, V_Q`. -/
theorem isOrthogonalPartialCotranslations_projPartialCotranslation {V : G → G → (X →L[𝕜] X)}
    {P Q : G → (X →L[𝕜] X)} (hP : IsInvariantProjector V P) (hQ : IsInvariantProjector V Q)
    (horth : IsOrthogonalProjectors P Q) :
    IsOrthogonalPartialCotranslations
      (projPartialCotranslation V P) (projPartialCotranslation V Q) := by
  have hmul0 : ∀ {A B : G → (X →L[𝕜] X)}, IsInvariantProjector V A → (∀ g : G, A g * B g = 0) →
      ∀ g h k : G, projPartialCotranslation V A (h * g) k * projPartialCotranslation V B g h = 0 :=
    by
      intro A B hA hAB g h k
      calc V (h * g) k * A (h * g) * (V g h * B g)
          = V (h * g) k * (A (h * g) * V g h) * B g := by simp only [mul_assoc]
        _ = V (h * g) k * (V g h * A g) * B g := by rw [hA.2 g h]
        _ = V (h * g) k * V g h * (A g * B g) := by simp only [mul_assoc]
        _ = 0 := by rw [hAB g, mul_zero]
  exact fun g h k ↦
    ⟨hmul0 hP (fun x ↦ (horth x).1) g h k, hmul0 hQ (fun x ↦ (horth x).2) g h k⟩
/-- For mutually orthogonal invariant projectors `P, Q` of `V`, `V_P, V_Q` are mutually orthogonal
partial cotranslations. -/
theorem IsPartialCotranslation.projPartialCotranslation_orthogonal {V : G → G → (X →L[𝕜] X)}
    (hV : IsPartialCotranslation V) {P Q : G → (X →L[𝕜] X)} (hP : IsInvariantProjector V P)
    (hQ : IsInvariantProjector V Q) (horth : IsOrthogonalProjectors P Q) :
    IsPartialCotranslation (arxiv_2306_17655.projPartialCotranslation V P) ∧
      IsPartialCotranslation (arxiv_2306_17655.projPartialCotranslation V Q) ∧
      IsOrthogonalPartialCotranslations
        (arxiv_2306_17655.projPartialCotranslation V P)
        (arxiv_2306_17655.projPartialCotranslation V Q) :=
  ⟨hV.projPartialCotranslation hP, hV.projPartialCotranslation hQ,
    isOrthogonalPartialCotranslations_projPartialCotranslation hP hQ horth⟩

/-! ### 7. Conjugations of Partial Cotranslations -/

/-- `T` conjugates `W` to `V` if `(T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X)`. -/
def IsConjugatedPartialCotranslation (W V : G → G → (X →L[𝕜] X)) (T : G → (X →L[𝕜] X)ˣ) : Prop :=
  ∀ g h : G, (T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X)
lemma isConjugatedPartialCotranslation_def (W V : G → G → (X →L[𝕜] X)) (T : G → (X →L[𝕜] X)ˣ) :
    IsConjugatedPartialCotranslation W V T =
      (∀ g h : G, (T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X)) := rfl
@[simp, grind =] lemma isConjugatedPartialCotranslation_iff {W V : G → G → (X →L[𝕜] X)}
    {T : G → (X →L[𝕜] X)ˣ} : IsConjugatedPartialCotranslation W V T ↔
      ∀ g h : G, (T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X) := Iff.rfl
/-- `W` and `V` are conjugated if there exists a conjugation `T : G → (X →L[𝕜] X)ˣ` between them. -/
def AreConjugatedPartialCotranslations (W V : G → G → (X →L[𝕜] X)) : Prop :=
  ∃ T : G → (X →L[𝕜] X)ˣ, IsConjugatedPartialCotranslation W V T
lemma areConjugatedPartialCotranslations_def (W V : G → G → (X →L[𝕜] X)) :
    AreConjugatedPartialCotranslations W V =
      (∃ T : G → (X →L[𝕜] X)ˣ, IsConjugatedPartialCotranslation W V T) := rfl
@[simp, grind =] lemma areConjugatedPartialCotranslations_iff {W V : G → G → (X →L[𝕜] X)} :
    AreConjugatedPartialCotranslations W V ↔
      ∃ T : G → (X →L[𝕜] X)ˣ, IsConjugatedPartialCotranslation W V T := Iff.rfl
/-- Conjugated operator family `W_T(g, h) = (T(h * g))⁻¹ * W(g, h) * T(g)`. -/
def conjPartialCotranslation (W : G → G → (X →L[𝕜] X)) (T : G → (X →L[𝕜] X)ˣ) (g h : G) :
    X →L[𝕜] X := (((T (h * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * W g h * (T g : X →L[𝕜] X)
lemma conjPartialCotranslation_def (W : G → G → (X →L[𝕜] X)) (T : G → (X →L[𝕜] X)ˣ) (g h : G) :
    conjPartialCotranslation W T g h =
      (((T (h * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * W g h * (T g : X →L[𝕜] X) := rfl
@[simp, grind =] lemma conjPartialCotranslation_apply (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) (g h : G) : conjPartialCotranslation W T g h =
      (((T (h * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * W g h * (T g : X →L[𝕜] X) := rfl
/-- `T` conjugates `W` to `V` iff `V = conjPartialCotranslation W T`. -/
theorem isConjugatedPartialCotranslation_iff_eq_conjPartialCotranslation
    {W V : G → G → (X →L[𝕜] X)} {T : G → (X →L[𝕜] X)ˣ} :
    IsConjugatedPartialCotranslation W V T ↔ V = conjPartialCotranslation W T := by
  refine ⟨fun hconj ↦ ?_, fun h g h' ↦ ?_⟩
  · ext g h : 2
    have hmul := congrArg (fun L : X →L[𝕜] X ↦
      (((T (h * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * L) (hconj g h)
    simpa only [← mul_assoc, Units.inv_mul, one_mul, conjPartialCotranslation_apply] using hmul
  · rw [h]; simp only [conjPartialCotranslation_apply, ← mul_assoc, Units.mul_inv, one_mul]
/-- Every `T : G → (X →L[𝕜] X)ˣ` conjugates `W` to `conjPartialCotranslation W T`. -/
theorem isConjugatedPartialCotranslation_conjPartialCotranslation (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) : IsConjugatedPartialCotranslation W (conjPartialCotranslation W T) T :=
  isConjugatedPartialCotranslation_iff_eq_conjPartialCotranslation.mpr rfl
/-- `W` and `conjPartialCotranslation W T` are conjugated. -/
theorem areConjugatedPartialCotranslations_conjPartialCotranslation (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) :
    AreConjugatedPartialCotranslations W (conjPartialCotranslation W T) :=
  ⟨T, isConjugatedPartialCotranslation_conjPartialCotranslation W T⟩
/-- Reflexivity of `AreConjugatedPartialCotranslations`. -/
theorem AreConjugatedPartialCotranslations.refl (W : G → G → (X →L[𝕜] X)) :
    AreConjugatedPartialCotranslations W W := ⟨fun _ ↦ 1, fun g h ↦ by simp⟩
/-- If `T` conjugates `W` to `V`, then `g ↦ (T g)⁻¹` conjugates `V` to `W`. -/
theorem IsConjugatedPartialCotranslation.inv {W V : G → G → (X →L[𝕜] X)} {T : G → (X →L[𝕜] X)ˣ}
    (hconj : IsConjugatedPartialCotranslation W V T) :
    IsConjugatedPartialCotranslation V W (fun g ↦ (T g)⁻¹) := fun g h ↦ by
  rw [isConjugatedPartialCotranslation_iff_eq_conjPartialCotranslation.mp hconj]
  simp only [conjPartialCotranslation_apply, mul_assoc, Units.mul_inv, mul_one]
/-- Symmetry of `AreConjugatedPartialCotranslations`. -/
theorem AreConjugatedPartialCotranslations.symm {W V : G → G → (X →L[𝕜] X)}
    (h : AreConjugatedPartialCotranslations W V) : AreConjugatedPartialCotranslations V W :=
  let ⟨T, hT⟩ := h; ⟨fun g ↦ (T g)⁻¹, hT.inv⟩
/-- Composition of conjugations `T₁` and `T₂` yields a conjugation `g ↦ T₁ g * T₂ g`. -/
theorem IsConjugatedPartialCotranslation.mul {W U V : G → G → (X →L[𝕜] X)}
    {T₁ T₂ : G → (X →L[𝕜] X)ˣ} (h₁ : IsConjugatedPartialCotranslation W U T₁)
    (h₂ : IsConjugatedPartialCotranslation U V T₂) :
    IsConjugatedPartialCotranslation W V (fun g ↦ T₁ g * T₂ g) := fun g h ↦ by
  calc ((T₁ (h * g) * T₂ (h * g) : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * V g h
      = (T₁ (h * g) : X →L[𝕜] X) * ((T₂ (h * g) : X →L[𝕜] X) * V g h) := by
        rw [Units.val_mul, mul_assoc]
    _ = (T₁ (h * g) : X →L[𝕜] X) * U g h * (T₂ g : X →L[𝕜] X) := by rw [h₂ g h, mul_assoc]
    _ = W g h * ((T₁ g * T₂ g : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
        rw [h₁ g h, Units.val_mul, mul_assoc]
/-- Transitivity of `AreConjugatedPartialCotranslations`. -/
theorem AreConjugatedPartialCotranslations.trans {W U V : G → G → (X →L[𝕜] X)}
    (h₁ : AreConjugatedPartialCotranslations W U) (h₂ : AreConjugatedPartialCotranslations U V) :
    AreConjugatedPartialCotranslations W V :=
  let ⟨T₁, hT₁⟩ := h₁; let ⟨T₂, hT₂⟩ := h₂; ⟨fun g ↦ T₁ g * T₂ g, hT₁.mul hT₂⟩
/-- Unit-space projector of `conjPartialCotranslation W T`. -/
theorem unitProjector_conjPartialCotranslation (W : G → G → (X →L[𝕜] X)) (T : G → (X →L[𝕜] X)ˣ)
    (g : G) : unitProjector (conjPartialCotranslation W T) g =
      (((T g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * unitProjector W g * (T g : X →L[𝕜] X) := by
  simp [unitProjector_apply, conjPartialCotranslation_apply]
/-- Conjugating `conjPartialCotranslation W T` by `g ↦ (T g)⁻¹` recovers `W`. -/
@[simp, grind =] theorem conjPartialCotranslation_inv_cancel (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) :
    conjPartialCotranslation (conjPartialCotranslation W T) (fun g ↦ (T g)⁻¹) = W :=
  (isConjugatedPartialCotranslation_iff_eq_conjPartialCotranslation.mp
    (isConjugatedPartialCotranslation_conjPartialCotranslation W T).inv).symm
/-- Conjugation distributes over pointwise addition of operator families. -/
theorem conjPartialCotranslation_add [ContinuousAdd X] (W V : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) : conjPartialCotranslation (W + V) T =
      conjPartialCotranslation W T + conjPartialCotranslation V T := by
  ext g h : 2; simp only [conjPartialCotranslation_apply, Pi.add_apply, mul_add, add_mul]
/-- Conjugating a partial cotranslation `W` by `T : G → (X →L[𝕜] X)ˣ` preserves
`IsPartialCotranslation`. -/
theorem IsPartialCotranslation.conjPartialCotranslation {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (T : G → (X →L[𝕜] X)ˣ) :
    IsPartialCotranslation (arxiv_2306_17655.conjPartialCotranslation W T) := fun g h k ↦ by
  have hm : (T (h * g) : X →L[𝕜] X) * (((T (h * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) = 1 :=
    (T (h * g)).val_inv
  calc (((T ((k * h) * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * W g (k * h) * (T g : X →L[𝕜] X)
      = (((T (k * (h * g)))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
          (W (h * g) k * 1 * W g h) * (T g : X →L[𝕜] X) := by
        rw [mul_assoc k h g, hW g h k, mul_one]
    _ = arxiv_2306_17655.conjPartialCotranslation W T (h * g) k *
          arxiv_2306_17655.conjPartialCotranslation W T g h := by
        rw [← hm]; simp only [conjPartialCotranslation_apply, mul_assoc]
/-- Conjugation by any map `T : G → (X →L[𝕜] X)ˣ` preserves mutual orthogonality. -/
theorem IsOrthogonalPartialCotranslations.conjPartialCotranslation {W V : G → G → (X →L[𝕜] X)}
    (horth : IsOrthogonalPartialCotranslations W V) (T : G → (X →L[𝕜] X)ˣ) :
    IsOrthogonalPartialCotranslations
      (arxiv_2306_17655.conjPartialCotranslation W T)
      (arxiv_2306_17655.conjPartialCotranslation V T) := by
  have hzero : ∀ {A B : G → G → (X →L[𝕜] X)}, (∀ g h k : G, A (h * g) k * B g h = 0) →
      ∀ g h k : G, arxiv_2306_17655.conjPartialCotranslation A T (h * g) k *
        arxiv_2306_17655.conjPartialCotranslation B T g h = 0 := by
    intro A B hAB g h k
    have hm : (T (h * g) : X →L[𝕜] X) * (((T (h * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) = 1 :=
      (T (h * g)).val_inv
    calc (((T (k * (h * g)))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * A (h * g) k *
          (T (h * g) : X →L[𝕜] X) *
          ((((T (h * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * B g h * (T g : X →L[𝕜] X))
        = (((T (k * (h * g)))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * A (h * g) k *
          ((T (h * g) : X →L[𝕜] X) * (((T (h * g))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) *
          B g h * (T g : X →L[𝕜] X) := by simp only [mul_assoc]
      _ = (((T (k * (h * g)))⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
          (A (h * g) k * B g h) * (T g : X →L[𝕜] X) := by rw [hm, mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [hAB g h k, mul_zero, zero_mul]
  exact fun g h k ↦
    ⟨hzero (fun a b c ↦ (horth a b c).1) g h k, hzero (fun a b c ↦ (horth a b c).2) g h k⟩
end OrthogonalProjectionsAndConjugationAlgebra
end OrthogonalSums

section ConjugationRank
variable {G 𝕜 X : Type*} [Group G] [DivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [FiniteDimensional 𝕜 X]
/-- Pointwise rank invariance under `conjPartialCotranslation` on finite-dimensional `X`. -/
theorem finrank_range_conjPartialCotranslation (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) (g h : G) :
    Module.finrank 𝕜 (LinearMap.range (conjPartialCotranslation W T g h).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (W g h).toLinearMap) :=
  finrank_range_unit_mul_unit (T (h * g))⁻¹ (T g) (W g h)
/-- `partialCotranslationRank` is preserved by `conjPartialCotranslation` on finite-dimensional `X`.
-/
@[simp, grind =] theorem partialCotranslationRank_conjPartialCotranslation (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) :
    partialCotranslationRank (conjPartialCotranslation W T) = partialCotranslationRank W :=
  finrank_range_conjPartialCotranslation W T 1 1
/-- Conjugated operator families on finite-dimensional `X` have equal `partialCotranslationRank`. -/
theorem AreConjugatedPartialCotranslations.partialCotranslationRank_eq {W V : G → G → (X →L[𝕜] X)}
    (h : AreConjugatedPartialCotranslations W V) :
    partialCotranslationRank W = partialCotranslationRank V := by
  obtain ⟨T, hT⟩ := h
  rw [isConjugatedPartialCotranslation_iff_eq_conjPartialCotranslation.mp hT,
    partialCotranslationRank_conjPartialCotranslation]
end ConjugationRank

section ContinuousAndBoundedConjugation
variable {G 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- Continuous conjugation: `W, V` are jointly continuous and conjugated by operator-continuous `T`.
-/
def AreContinuouslyConjugated [Group G] [TopologicalSpace G] (W V : G → G → (X →L[𝕜] X)) : Prop :=
  Continuous (Function.uncurry W) ∧ Continuous (Function.uncurry V) ∧
    ∃ T : G → (X →L[𝕜] X)ˣ,
      Continuous (fun g ↦ (T g : X →L[𝕜] X)) ∧ IsConjugatedPartialCotranslation W V T
lemma areContinuouslyConjugated_def [Group G] [TopologicalSpace G] (W V : G → G → (X →L[𝕜] X)) :
    AreContinuouslyConjugated W V =
      (Continuous (Function.uncurry W) ∧ Continuous (Function.uncurry V) ∧ ∃ T : G → (X →L[𝕜] X)ˣ,
        Continuous (fun g ↦ (T g : X →L[𝕜] X)) ∧ IsConjugatedPartialCotranslation W V T) := rfl
@[simp, grind =] lemma areContinuouslyConjugated_iff [Group G] [TopologicalSpace G]
    {W V : G → G → (X →L[𝕜] X)} : AreContinuouslyConjugated W V ↔ Continuous (Function.uncurry W) ∧
      Continuous (Function.uncurry V) ∧ ∃ T : G → (X →L[𝕜] X)ˣ,
        Continuous (fun g ↦ (T g : X →L[𝕜] X)) ∧ IsConjugatedPartialCotranslation W V T := Iff.rfl
/-- Every continuous conjugation yields an algebraic conjugation. -/
theorem AreContinuouslyConjugated.areConjugatedPartialCotranslations [Group G] [TopologicalSpace G]
    {W V : G → G → (X →L[𝕜] X)} (h : AreContinuouslyConjugated W V) :
    AreConjugatedPartialCotranslations W V := let ⟨T, _, hT⟩ := h.2.2; ⟨T, hT⟩
/-- Reflexivity of `AreContinuouslyConjugated` for continuous operator families. -/
theorem AreContinuouslyConjugated.refl [Group G] [TopologicalSpace G] {W : G → G → (X →L[𝕜] X)}
    (hW : Continuous (Function.uncurry W)) : AreContinuouslyConjugated W W :=
  ⟨hW, hW, fun _ ↦ 1, continuous_const, fun g h ↦ by simp⟩
/-- Transitivity of `AreContinuouslyConjugated`. -/
theorem AreContinuouslyConjugated.trans [Group G] [TopologicalSpace G] {W U V : G → G → (X →L[𝕜] X)}
    (h₁ : AreContinuouslyConjugated W U) (h₂ : AreContinuouslyConjugated U V) :
    AreContinuouslyConjugated W V := by
  obtain ⟨hW, _, T₁, hT₁, hc₁⟩ := h₁; obtain ⟨_, hV, T₂, hT₂, hc₂⟩ := h₂
  exact ⟨hW, hV, fun g ↦ T₁ g * T₂ g, hT₁.mul hT₂, hc₁.mul hc₂⟩
/-- Bounded conjugation predicate: uniform operator-norm bound on both `T g` and `(T g)⁻¹`. -/
def IsBoundedConjugation (T : G → (X →L[𝕜] X)ˣ) : Prop :=
  ∃ C : ℝ, ∀ g : G, ‖(T g : X →L[𝕜] X)‖ ≤ C ∧ ‖(((T g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)‖ ≤ C
lemma isBoundedConjugation_def (T : G → (X →L[𝕜] X)ˣ) : IsBoundedConjugation T = (∃ C : ℝ, ∀ g : G,
    ‖(T g : X →L[𝕜] X)‖ ≤ C ∧ ‖(((T g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)‖ ≤ C) := rfl
@[simp, grind =] lemma isBoundedConjugation_iff {T : G → (X →L[𝕜] X)ˣ} :
    IsBoundedConjugation T ↔ ∃ C : ℝ, ∀ g : G,
      ‖(T g : X →L[𝕜] X)‖ ≤ C ∧ ‖(((T g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)‖ ≤ C := Iff.rfl
/-- Equivalence between `IsBoundedConjugation` and `BddAbove` of the union of norm ranges. -/
theorem isBoundedConjugation_iff_bddAbove_union (T : G → (X →L[𝕜] X)ˣ) :
    IsBoundedConjugation T ↔ BddAbove (Set.range (fun g ↦ ‖(T g : X →L[𝕜] X)‖) ∪
      Set.range (fun g ↦ ‖(((T g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)‖)) := by
  refine ⟨?_, fun ⟨C, hC⟩ ↦ ⟨C, fun g ↦ ⟨hC (Or.inl ⟨g, rfl⟩), hC (Or.inr ⟨g, rfl⟩)⟩⟩⟩
  rintro ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
  · exact (hC g).1
  · exact (hC g).2
/-- Equivalence between `IsBoundedConjugation` and `BddAbove` of `max ‖T g‖ ‖(T g)⁻¹‖`. -/
theorem isBoundedConjugation_iff_bddAbove_range_max (T : G → (X →L[𝕜] X)ˣ) :
    IsBoundedConjugation T ↔ BddAbove (Set.range fun g ↦
      max ‖(T g : X →L[𝕜] X)‖ ‖(((T g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)‖) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨g, rfl⟩; exact max_le (hC g).1 (hC g).2⟩,
   fun ⟨C, hC⟩ ↦ ⟨C, fun g ↦ max_le_iff.mp (hC ⟨g, rfl⟩)⟩⟩
/-- The constant identity map `g ↦ 1` is a bounded conjugation. -/
theorem isBoundedConjugation_one : IsBoundedConjugation (fun _ : G ↦ (1 : (X →L[𝕜] X)ˣ)) :=
  ⟨‖(1 : X →L[𝕜] X)‖, fun _ ↦ by simp⟩
/-- Pointwise inversion preserves `IsBoundedConjugation`. -/
theorem IsBoundedConjugation.inv {T : G → (X →L[𝕜] X)ˣ} (hT : IsBoundedConjugation T) :
    IsBoundedConjugation (fun g ↦ (T g)⁻¹) := by
  obtain ⟨C, hC⟩ := hT; exact ⟨C, fun g ↦ ⟨(hC g).2, by simpa using (hC g).1⟩⟩
/-- Pointwise multiplication preserves `IsBoundedConjugation`. -/
theorem IsBoundedConjugation.mul {T₁ T₂ : G → (X →L[𝕜] X)ˣ}
    (h₁ : IsBoundedConjugation T₁) (h₂ : IsBoundedConjugation T₂) :
    IsBoundedConjugation (fun g ↦ T₁ g * T₂ g) := by
  obtain ⟨C₁, hC₁⟩ := h₁; obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨max C₁ 0 * max C₂ 0, fun g ↦ ⟨?_, ?_⟩⟩
  · rw [Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul ((hC₁ g).1.trans (le_max_left _ _))
      ((hC₂ g).1.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
  · rw [mul_inv_rev, Units.val_mul]
    calc ‖(((T₂ g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * (((T₁ g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)‖
        ≤ max C₂ 0 * max C₁ 0 := (norm_mul_le _ _).trans (mul_le_mul
            ((hC₂ g).2.trans (le_max_left _ _)) ((hC₁ g).2.trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _))
      _ = max C₁ 0 * max C₂ 0 := mul_comm _ _
/-- Bounded conjugation relation between operator families `W` and `V`. -/
def AreBoundedlyConjugated [Group G] (W V : G → G → (X →L[𝕜] X)) : Prop :=
  ∃ T : G → (X →L[𝕜] X)ˣ, IsBoundedConjugation T ∧ IsConjugatedPartialCotranslation W V T
lemma areBoundedlyConjugated_def [Group G] (W V : G → G → (X →L[𝕜] X)) :
    AreBoundedlyConjugated W V =
      (∃ T : G → (X →L[𝕜] X)ˣ, IsBoundedConjugation T ∧ IsConjugatedPartialCotranslation W V T) :=
  rfl
@[simp, grind =] lemma areBoundedlyConjugated_iff [Group G] {W V : G → G → (X →L[𝕜] X)} :
    AreBoundedlyConjugated W V ↔
      ∃ T : G → (X →L[𝕜] X)ˣ, IsBoundedConjugation T ∧ IsConjugatedPartialCotranslation W V T :=
  Iff.rfl
/-- Every bounded conjugation yields an algebraic conjugation. -/
theorem AreBoundedlyConjugated.areConjugatedPartialCotranslations [Group G]
    {W V : G → G → (X →L[𝕜] X)} (h : AreBoundedlyConjugated W V) :
    AreConjugatedPartialCotranslations W V := let ⟨T, _, hT⟩ := h; ⟨T, hT⟩
/-- Reflexivity of `AreBoundedlyConjugated`. -/
theorem AreBoundedlyConjugated.refl [Group G] (W : G → G → (X →L[𝕜] X)) :
    AreBoundedlyConjugated W W := ⟨fun _ ↦ 1, isBoundedConjugation_one, fun g h ↦ by simp⟩
/-- Symmetry of `AreBoundedlyConjugated`. -/
theorem AreBoundedlyConjugated.symm [Group G] {W V : G → G → (X →L[𝕜] X)}
    (h : AreBoundedlyConjugated W V) : AreBoundedlyConjugated V W :=
  let ⟨T, hTb, hTc⟩ := h; ⟨fun g ↦ (T g)⁻¹, hTb.inv, hTc.inv⟩
/-- Transitivity of `AreBoundedlyConjugated`. -/
theorem AreBoundedlyConjugated.trans [Group G] {W U V : G → G → (X →L[𝕜] X)}
    (h₁ : AreBoundedlyConjugated W U) (h₂ : AreBoundedlyConjugated U V) :
    AreBoundedlyConjugated W V :=
  let ⟨T₁, hT₁b, hT₁c⟩ := h₁; let ⟨T₂, hT₂b, hT₂c⟩ := h₂
  ⟨fun g ↦ T₁ g * T₂ g, hT₁b.mul hT₂b, hT₁c.mul hT₂c⟩
/-- Operator-norm continuity of `g ↦ T g` on Banach `X` implies continuity of `g ↦ (T g)⁻¹`. -/
theorem continuous_inv_val_of_continuous_val [TopologicalSpace G] [CompleteSpace X]
    {T : G → (X →L[𝕜] X)ˣ} (hT : Continuous (fun g ↦ (T g : X →L[𝕜] X))) :
    Continuous (fun g ↦ (((T g)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) := by
  rw [continuous_iff_continuousAt]; intro g
  have heq : (fun k ↦ (((T k)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) =
      fun k ↦ Ring.inverse (T k : X →L[𝕜] X) := funext fun k ↦ (Ring.inverse_unit (T k)).symm
  rw [heq]
  exact (NormedRing.inverse_continuousAt (T g)).comp (f := fun k ↦ (T k : X →L[𝕜] X))
    hT.continuousAt
/-- Joint continuity of `conjPartialCotranslation W T` on a topological group `G` and Banach `X`. -/
theorem continuous_conjPartialCotranslation [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompleteSpace X] {W : G → G → (X →L[𝕜] X)} (hW : Continuous (Function.uncurry W))
    {T : G → (X →L[𝕜] X)ˣ} (hT : Continuous (fun g ↦ (T g : X →L[𝕜] X))) :
    Continuous (Function.uncurry (conjPartialCotranslation W T)) :=
  (((continuous_inv_val_of_continuous_val hT).comp (continuous_snd.mul continuous_fst)).mul hW).mul
    (hT.comp continuous_fst)
/-- Continuous conjugation between `W` and `conjPartialCotranslation W T` on a Banach space `X`. -/
theorem areContinuouslyConjugated_conjPartialCotranslation [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompleteSpace X] {W : G → G → (X →L[𝕜] X)}
    (hW : Continuous (Function.uncurry W)) {T : G → (X →L[𝕜] X)ˣ}
    (hT : Continuous (fun g ↦ (T g : X →L[𝕜] X))) :
    AreContinuouslyConjugated W (conjPartialCotranslation W T) :=
  ⟨hW, continuous_conjPartialCotranslation hW hT, T, hT,
    isConjugatedPartialCotranslation_conjPartialCotranslation W T⟩
/-- Symmetry of `AreContinuouslyConjugated` on a Banach space `X`. -/
theorem AreContinuouslyConjugated.symm [Group G] [TopologicalSpace G] [CompleteSpace X]
    {W V : G → G → (X →L[𝕜] X)} (h : AreContinuouslyConjugated W V) :
    AreContinuouslyConjugated V W := by
  obtain ⟨hW, hV, T, hT, hconj⟩ := h
  exact ⟨hV, hW, fun g ↦ (T g)⁻¹, continuous_inv_val_of_continuous_val hT, hconj.inv⟩
end ContinuousAndBoundedConjugation
end Papers.arxiv_2306_17655
