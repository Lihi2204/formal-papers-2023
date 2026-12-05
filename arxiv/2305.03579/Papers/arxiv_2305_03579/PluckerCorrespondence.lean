module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.GaussMap
public import PaperLib.LinearAlgebra.Grassmannian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Plücker Embedding and Ricci-Flat Lychagin–Rubtsov Quadric Correspondence

Formalizes the Plücker embedding of the Grassmannian $\mathrm{Gr}(2, V)$ into
$\mathbb{P}(\Lambda^2 V)$ and the projective quadric correspondence for the six-parameter family of
Ricci-flat Lychagin–Rubtsov pseudo-Riemannian metrics on $T^* M$ (Section 2.1.1 of
`arXiv:2305.03579`).

## Main declarations

- `Papers.arxiv_2305_03579.pluckerMap`, `Papers.arxiv_2305_03579.pluckerMap_eq_mk_of_span_eq`,
  `Papers.arxiv_2305_03579.pluckerMap_injective`: the basis-independent Plücker map
  $\mathrm{Gr}_K(2, V) \to \mathbb{P}(\Lambda^2 V)$ over any field $K$ and its injectivity.
- `Papers.arxiv_2305_03579.pluckerQuadric`,
  `Papers.arxiv_2305_03579.range_pluckerMap_eq_pluckerQuadric`,
  `Papers.arxiv_2305_03579.pluckerQuadraticForm_bivector4Equiv`: characterization of the image
  of `pluckerMap` for a $4$-dimensional space via the Plücker quadratic equation
  $p_{12} p_{34} - p_{13} p_{24} + p_{14} p_{23} = 0$.
- `Papers.arxiv_2305_03579.pluckerToRicciCoeffEquiv`,
  `Papers.arxiv_2305_03579.pluckerProjEquiv`,
  `Papers.arxiv_2305_03579.ricciFlatParamCond`,
  `Papers.arxiv_2305_03579.ricciFlatParamQuadric`,
  `Papers.arxiv_2305_03579.ricciFlatParamCond_pluckerToRicciCoeffEquiv_iff`,
  `Papers.arxiv_2305_03579.mem_range_pluckerMap_iff_ricciFlatParamCond`,
  `Papers.arxiv_2305_03579.pluckerGrassmannianToRicciQuadricEquiv`: the linear and projective
  coordinate identifications $c_1 = -p_{14}, c_2 = p_{12}, c_3 = -p_{13}, c_4 = p_{34},
  c_5 = p_{24}, c_6 = p_{23}$ and the bijection from $\mathrm{Gr}_{\mathbb{R}}(2, \mathbb{R}^4)$
  onto the projective quadric $\{[c] \in \mathbb{RP}^5 \mid c_2 c_4 + c_3 c_5 - c_1 c_6 = 0\}$.
- `Papers.arxiv_2305_03579.ricciFlatDenom`, `Papers.arxiv_2305_03579.ricciFlatD`,
  `Papers.arxiv_2305_03579.ricciScalarExpr`,
  `Papers.arxiv_2305_03579.ricciScalarExpr_ricciFlatD_eq`,
  `Papers.arxiv_2305_03579.ricciScalarExpr_ricciFlatD_eq_zero_iff`: direct computation of the
  Ricci scalar formula for $D(x, y, p, q) = (c_1 + c_2 x + c_3 y + c_4 p + c_5 q +
  c_6(xp + yq))^{-2}$ and its equivalence with $c_2 c_4 + c_3 c_5 - c_1 c_6 = 0$.
- `Papers.arxiv_2305_03579.exists_pluckerProjEquiv_mem_ricciFlatParamQuadric`,
  `Papers.arxiv_2305_03579.exists_notMem_ricciFlatParamQuadric`: non-vacuity witness from a
  concrete $2$-plane in $\mathbb{R}^4$ and negative witness outside the quadric.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - `\subsubsection{Plücker embedding}`, `\label{eq: Plucker embedding}`:
    `pluckerMap`, `pluckerMap_injective`, `pluckerQuadric`, `range_pluckerMap_eq_pluckerQuadric`,
    `pluckerQuadraticForm_bivector4Equiv`.
  - `\label{Plucker embedding corollary}`: `pluckerToRicciCoeffEquiv`, `pluckerProjEquiv`,
    `ricciFlatParamCond`, `ricciFlatParamQuadric`,
    `ricciFlatParamCond_pluckerToRicciCoeffEquiv_iff`,
    `mem_range_pluckerMap_iff_ricciFlatParamCond`, `pluckerGrassmannianToRicciQuadricEquiv`,
    `ricciScalarExpr_ricciFlatD_eq`, `ricciScalarExpr_ricciFlatD_eq_zero_iff`.

## Formalization Notes

In Section 2.1 (`\label{lemma: Ricci scalar for A,B,C = 0}` vs
`\label{Plucker embedding corollary}`), evaluating the differential expression
`(3 / D^3) (-D_q D_y + 2 D D_{yq} - D_p D_x + 2 D D_{xp})`
from Lemma 2.2 on `D(x, y, p, q) = (c₁ + c₂ x + c₃ y + c₄ p + c₅ q + c₆(xp + yq))^{-2}` yields
`+24 (c₂ c₄ + c₃ c₅ - c₁ c₆)`, whereas the actual Levi-Civita scalar curvature of `g_α` is the
negation `-ricciScalarExpr D z`, which evaluates to `-24 (c₂ c₄ + c₃ c₅ - c₁ c₆)` as written in the
proof of Corollary 2.3.1; the vanishing equivalence `R = 0 ↔ c₂ c₄ + c₃ c₅ - c₁ c₆ = 0` holds
identically.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2305_03579

/-! ### 1. The Plücker Embedding `Gr(2, V) → ℙ(⋀² V)` -/

section PluckerEmbedding

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (K V) in
/-- **The Plücker map** `Gr_K(2, V) → ℙ(⋀[K]^2 V)`, sending a `2`-dimensional subspace `W` to
the projective class of `b₀ ∧ b₁` for any basis `b` of `W`. -/
noncomputable def pluckerMap : Grassmannian K 2 V → ℙ K (⋀[K]^2 V) :=
  fun W ↦
    let b : Module.Basis (Fin 2) K W.submodule :=
      Module.finBasisOfFinrankEq K W.submodule W.finrank_submodule
    Projectivization.mk K (exteriorPower.ιMulti K 2 fun i ↦ (b i : V))
      ((exteriorPower.ιMulti_ne_zero_iff _).mpr
        (b.linearIndependent.map' W.submodule.subtype W.submodule.ker_subtype))

/-- Definitional unfolding of `pluckerMap`. -/
theorem pluckerMap_def (W : Grassmannian K 2 V) :
    pluckerMap K V W =
      let b : Module.Basis (Fin 2) K W.submodule :=
        Module.finBasisOfFinrankEq K W.submodule W.finrank_submodule
      Projectivization.mk K (exteriorPower.ιMulti K 2 fun i ↦ (b i : V))
        ((exteriorPower.ιMulti_ne_zero_iff _).mpr
          (b.linearIndependent.map' W.submodule.subtype W.submodule.ker_subtype)) := by
  rfl

private theorem span_coe_basis_eq (W : Grassmannian K 2 V)
    (b : Module.Basis (Fin 2) K W.submodule) :
    Submodule.span K (Set.range (fun i ↦ (b i : V))) = W.submodule := by
  have hcomp : (fun i ↦ (b i : V)) = W.submodule.subtype ∘ b := rfl
  rw [hcomp, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- **Basis independence of `pluckerMap`**: for any linearly independent pair `v : Fin 2 → V`
spanning `W.submodule`, `pluckerMap K V W` equals `[v 0 ∧ v 1]`. -/
theorem pluckerMap_eq_mk_of_span_eq {W : Grassmannian K 2 V} {v : Fin 2 → V}
    (hv : LinearIndependent K v) (hspan : Submodule.span K (Set.range v) = W.submodule) :
    pluckerMap K V W =
      Projectivization.mk K (exteriorPower.ιMulti K 2 v)
        ((exteriorPower.ιMulti_ne_zero_iff v).mpr hv) := by
  rw [pluckerMap_def]
  set b := Module.finBasisOfFinrankEq K W.submodule W.finrank_submodule
  let v' : Fin 2 → W.submodule := fun i ↦
    ⟨v i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hdet := congrArg (exteriorPower.map 2 W.submodule.subtype)
    (b.exteriorPower_ιMulti_eq_det_smul v')
  have hmap_v : exteriorPower.map 2 W.submodule.subtype (exteriorPower.ιMulti K 2 v') =
      exteriorPower.ιMulti K 2 v := by
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  have hmap_b : exteriorPower.map 2 W.submodule.subtype (exteriorPower.ιMulti K 2 ⇑b) =
      exteriorPower.ιMulti K 2 (fun i ↦ (b i : V)) := by
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  rw [hmap_v, map_smul, hmap_b] at hdet
  exact ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨b.det v', hdet.symm⟩).symm

/-- **Injectivity of the Plücker embedding**: `pluckerMap K V` is injective on `Grassmannian K 2 V`.
-/
theorem pluckerMap_injective : Function.Injective (pluckerMap K V) := by
  intro W₁ W₂ hW
  rw [pluckerMap_def, pluckerMap_def, Projectivization.mk_eq_mk_iff'] at hW
  obtain ⟨a, ha⟩ := hW
  set b₁ := Module.finBasisOfFinrankEq K W₁.submodule W₁.finrank_submodule
  set b₂ := Module.finBasisOfFinrankEq K W₂.submodule W₂.finrank_submodule
  let u₁ : Fin 2 → V := fun i ↦ (b₁ i : V)
  let u₂ : Fin 2 → V := fun i ↦ (b₂ i : V)
  have hu₁ : LinearIndependent K u₁ :=
    b₁.linearIndependent.map' W₁.submodule.subtype W₁.submodule.ker_subtype
  have hu₂ : LinearIndependent K u₂ :=
    b₂.linearIndependent.map' W₂.submodule.subtype W₂.submodule.ker_subtype
  have hspan₁ : Submodule.span K (Set.range u₁) = W₁.submodule := span_coe_basis_eq W₁ b₁
  have hspan₂ : Submodule.span K (Set.range u₂) = W₂.submodule := span_coe_basis_eq W₂ b₂
  have hle : W₂.submodule ≤ W₁.submodule := by
    intro x hx
    rw [← hspan₂, TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hu₂] at hx
    rw [← hspan₁, TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hu₁]
    have hcoe : (exteriorPower.ιMulti K 2 u₁ : ExteriorAlgebra K V) =
        a • (exteriorPower.ιMulti K 2 u₂ : ExteriorAlgebra K V) := by
      simpa [← Submodule.coe_smul] using congrArg Subtype.val ha.symm
    rw [hcoe, Algebra.mul_smul_comm, hx, smul_zero]
  exact Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
    (W₂.finrank_submodule.trans W₁.finrank_submodule.symm)).symm

/-- **The Plücker quadric** in `ℙ(⋀[K]^2 V)` relative to a `4`-element basis `b`, cut out by
`b.pluckerQuadraticForm`. -/
def pluckerQuadric (b : Module.Basis (Fin 4) K V) : Set (ℙ K (⋀[K]^2 V)) :=
  {p | b.pluckerQuadraticForm p.rep = 0}

/-- Definitional unfolding of `pluckerQuadric`. -/
theorem pluckerQuadric_def (b : Module.Basis (Fin 4) K V) :
    pluckerQuadric b = {p | b.pluckerQuadraticForm p.rep = 0} := by
  rfl

/-- Membership in `pluckerQuadric b` via a representative vector `p.rep`. -/
@[grind =]
theorem mem_pluckerQuadric_iff {b : Module.Basis (Fin 4) K V} {p : ℙ K (⋀[K]^2 V)} :
    p ∈ pluckerQuadric b ↔ b.pluckerQuadraticForm p.rep = 0 := by
  rfl

/-- Membership of `[ω]` in `pluckerQuadric b` holds if and only if `b.pluckerQuadraticForm ω = 0`.
-/
@[simp, grind =]
theorem mem_pluckerQuadric_mk_iff {b : Module.Basis (Fin 4) K V} {ω : ⋀[K]^2 V}
    (hω : ω ≠ 0) :
    Projectivization.mk K ω hω ∈ pluckerQuadric b ↔ b.pluckerQuadraticForm ω = 0 := by
  rw [mem_pluckerQuadric_iff]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K ω hω
  rw [← ha, Units.smul_def, b.pluckerQuadraticForm.map_smul, smul_eq_mul, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (mul_ne_zero a.ne_zero a.ne_zero), fun h ↦ Or.inr h⟩

/-- **Image of the Plücker embedding** in dimension `4`: `Set.range (pluckerMap K V)` equals the
Plücker quadric `pluckerQuadric b` cut out by `b.pluckerQuadraticForm ω = 0`. -/
theorem range_pluckerMap_eq_pluckerQuadric (b : Module.Basis (Fin 4) K V) :
    Set.range (pluckerMap K V) = pluckerQuadric b := by
  ext p
  induction p using Projectivization.ind with | h ω hω =>
  rw [mem_pluckerQuadric_mk_iff]
  refine ⟨?_, fun hQ ↦ ?_⟩
  · rintro ⟨W, hW⟩
    rw [pluckerMap_def, Projectivization.mk_eq_mk_iff] at hW
    obtain ⟨a, ha⟩ := hW
    set bw := Module.finBasisOfFinrankEq K W.submodule W.finrank_submodule
    have hvec : (fun i ↦ (bw i : V)) = ![(bw 0 : V), (bw 1 : V)] := by
      ext i
      fin_cases i <;> rfl
    have hq := congrArg b.pluckerQuadraticForm ha
    rw [Units.smul_def, b.pluckerQuadraticForm.map_smul, hvec, b.pluckerQuadraticForm_ιMulti,
      smul_eq_mul, mul_eq_zero] at hq
    exact hq.resolve_left (mul_ne_zero a.ne_zero a.ne_zero)
  · obtain ⟨u, w, huw⟩ := (b.exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero ω).mpr hQ
    have hli : LinearIndependent K ![u, w] :=
      (exteriorPower.ιMulti_ne_zero_iff _).mp (huw ▸ hω)
    have hfd : FiniteDimensional K (Submodule.span K (Set.range ![u, w])) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    let W : Grassmannian K 2 V :=
      ⟨Submodule.span K (Set.range ![u, w]),
        ⟨hfd, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩⟩
    refine ⟨W, ?_⟩
    rw [pluckerMap_eq_mk_of_span_eq hli rfl]
    simp only [huw]

/-- Characterization of `Projectivization.mk K ω hω ∈ Set.range (pluckerMap K V)` via
`b.pluckerQuadraticForm ω = 0`. -/
theorem mem_range_pluckerMap_iff_pluckerQuadraticForm_eq_zero (b : Module.Basis (Fin 4) K V)
    {ω : ⋀[K]^2 V} (hω : ω ≠ 0) :
    Projectivization.mk K ω hω ∈ Set.range (pluckerMap K V) ↔
      b.pluckerQuadraticForm ω = 0 := by
  rw [range_pluckerMap_eq_pluckerQuadric, mem_pluckerQuadric_mk_iff]

end PluckerEmbedding

/-! ### 2. Coordinate Identification and Ricci-Flat Quadric Correspondence -/

section RicciFlatQuadric

/-- In the standard basis `Pi.basisFun ℝ (Fin 4)`, `pluckerQuadraticForm ω` is
`p₀ * p₅ - p₁ * p₄ + p₂ * p₃` (`p₁₂ p₃₄ - p₁₃ p₂₄ + p₁₄ p₂₃`) on `p = bivector4Equiv ω`. -/
theorem pluckerQuadraticForm_bivector4Equiv (ω : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    (Pi.basisFun ℝ (Fin 4)).pluckerQuadraticForm ω =
      PseudoEuclidean.bivector4Equiv ω 0 * PseudoEuclidean.bivector4Equiv ω 5 -
        PseudoEuclidean.bivector4Equiv ω 1 * PseudoEuclidean.bivector4Equiv ω 4 +
        PseudoEuclidean.bivector4Equiv ω 2 * PseudoEuclidean.bivector4Equiv ω 3 := by
  rw [Module.Basis.pluckerQuadraticForm_apply,
    PseudoEuclidean.bivector4Equiv_apply_zero, PseudoEuclidean.bivector4Equiv_apply_one,
    PseudoEuclidean.bivector4Equiv_apply_two, PseudoEuclidean.bivector4Equiv_apply_three,
    PseudoEuclidean.bivector4Equiv_apply_four, PseudoEuclidean.bivector4Equiv_apply_five]

/-- **Linear coordinate identification** between Plücker bivector coordinates
`(p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄) : PseudoEuclidean.Bivector4` and the six-parameter family
`(c₁, c₂, c₃, c₄, c₅, c₆) : Fin 6 → ℝ` given by
`c₁ = -p₁₄`, `c₂ = p₁₂`, `c₃ = -p₁₃`, `c₄ = p₃₄`, `c₅ = p₂₄`, `c₆ = p₂₃`. -/
noncomputable def pluckerToRicciCoeffEquiv : PseudoEuclidean.Bivector4 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun p := ![-p 2, p 0, -p 1, p 5, p 4, p 3]
  invFun c := ![c 1, -c 2, -c 0, c 5, c 4, c 3]
  left_inv p := by ext k; fin_cases k <;> simp
  right_inv c := by ext k; fin_cases k <;> simp
  map_add' p q := by ext k; fin_cases k <;> simp <;> ring
  map_smul' a p := by ext k; fin_cases k <;> simp

/-- Definitional unfolding of `pluckerToRicciCoeffEquiv`. -/
theorem pluckerToRicciCoeffEquiv_def (p : PseudoEuclidean.Bivector4) :
    pluckerToRicciCoeffEquiv p = ![-p 2, p 0, -p 1, p 5, p 4, p 3] := by
  rfl

/-- Coordinate `0` (`c₁ = -p₁₄`) of `pluckerToRicciCoeffEquiv`. -/
@[simp, grind =]
theorem pluckerToRicciCoeffEquiv_apply_zero (p : PseudoEuclidean.Bivector4) :
    pluckerToRicciCoeffEquiv p 0 = -p 2 := by rfl

/-- Coordinate `1` (`c₂ = p₁₂`) of `pluckerToRicciCoeffEquiv`. -/
@[simp, grind =]
theorem pluckerToRicciCoeffEquiv_apply_one (p : PseudoEuclidean.Bivector4) :
    pluckerToRicciCoeffEquiv p 1 = p 0 := by rfl

/-- Coordinate `2` (`c₃ = -p₁₃`) of `pluckerToRicciCoeffEquiv`. -/
@[simp, grind =]
theorem pluckerToRicciCoeffEquiv_apply_two (p : PseudoEuclidean.Bivector4) :
    pluckerToRicciCoeffEquiv p 2 = -p 1 := by rfl

/-- Coordinate `3` (`c₄ = p₃₄`) of `pluckerToRicciCoeffEquiv`. -/
@[simp, grind =]
theorem pluckerToRicciCoeffEquiv_apply_three (p : PseudoEuclidean.Bivector4) :
    pluckerToRicciCoeffEquiv p 3 = p 5 := by rfl

/-- Coordinate `4` (`c₅ = p₂₄`) of `pluckerToRicciCoeffEquiv`. -/
@[simp, grind =]
theorem pluckerToRicciCoeffEquiv_apply_four (p : PseudoEuclidean.Bivector4) :
    pluckerToRicciCoeffEquiv p 4 = p 4 := by rfl

/-- Coordinate `5` (`c₆ = p₂₃`) of `pluckerToRicciCoeffEquiv`. -/
@[simp, grind =]
theorem pluckerToRicciCoeffEquiv_apply_five (p : PseudoEuclidean.Bivector4) :
    pluckerToRicciCoeffEquiv p 5 = p 3 := by rfl

/-- Inverse coordinate formula for `pluckerToRicciCoeffEquiv.symm`. -/
@[simp, grind =]
theorem pluckerToRicciCoeffEquiv_symm_apply (c : Fin 6 → ℝ) :
    pluckerToRicciCoeffEquiv.symm c = ![c 1, -c 2, -c 0, c 5, c 4, c 3] := by
  rfl

/-- **Ricci-flatness parameter condition** `c₂ c₄ + c₃ c₅ - c₁ c₆ = 0` (`c : Fin 6 → ℝ`). -/
def ricciFlatParamCond (c : Fin 6 → ℝ) : Prop :=
  c 1 * c 3 + c 2 * c 4 - c 0 * c 5 = 0

/-- Definitional unfolding of `ricciFlatParamCond`. -/
theorem ricciFlatParamCond_def (c : Fin 6 → ℝ) :
    ricciFlatParamCond c = (c 1 * c 3 + c 2 * c 4 - c 0 * c 5 = 0) := by
  rfl

/-- Characterization of `ricciFlatParamCond`. -/
@[simp, grind =]
theorem ricciFlatParamCond_iff (c : Fin 6 → ℝ) :
    ricciFlatParamCond c ↔ c 1 * c 3 + c 2 * c 4 - c 0 * c 5 = 0 := by
  rfl

/-- Scale invariance of `ricciFlatParamCond` under nonzero scalar multiples. -/
theorem ricciFlatParamCond_smul_iff {a : ℝ} (ha : a ≠ 0) (c : Fin 6 → ℝ) :
    ricciFlatParamCond (a • c) ↔ ricciFlatParamCond c := by
  rw [ricciFlatParamCond_iff, ricciFlatParamCond_iff]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hfac : (a * c 1) * (a * c 3) + (a * c 2) * (a * c 4) - (a * c 0) * (a * c 5) =
      (a * a) * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (mul_ne_zero ha ha)]

/-- **Equivalence between the Ricci-flat parameter equation and the Plücker equation**:
`ricciFlatParamCond` on `pluckerToRicciCoeffEquiv (bivector4Equiv ω)` holds if and only if
`(Pi.basisFun ℝ (Fin 4)).pluckerQuadraticForm ω = 0`. -/
theorem ricciFlatParamCond_pluckerToRicciCoeffEquiv_iff (ω : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    ricciFlatParamCond (pluckerToRicciCoeffEquiv (PseudoEuclidean.bivector4Equiv ω)) ↔
      (Pi.basisFun ℝ (Fin 4)).pluckerQuadraticForm ω = 0 := by
  rw [ricciFlatParamCond_iff, pluckerQuadraticForm_bivector4Equiv]
  simp only [pluckerToRicciCoeffEquiv_apply_zero, pluckerToRicciCoeffEquiv_apply_one,
    pluckerToRicciCoeffEquiv_apply_two, pluckerToRicciCoeffEquiv_apply_three,
    pluckerToRicciCoeffEquiv_apply_four, pluckerToRicciCoeffEquiv_apply_five]
  have hid :
      PseudoEuclidean.bivector4Equiv ω 0 * PseudoEuclidean.bivector4Equiv ω 5 +
        -(PseudoEuclidean.bivector4Equiv ω 1) * PseudoEuclidean.bivector4Equiv ω 4 -
        -(PseudoEuclidean.bivector4Equiv ω 2) * PseudoEuclidean.bivector4Equiv ω 3 =
      PseudoEuclidean.bivector4Equiv ω 0 * PseudoEuclidean.bivector4Equiv ω 5 -
        PseudoEuclidean.bivector4Equiv ω 1 * PseudoEuclidean.bivector4Equiv ω 4 +
        PseudoEuclidean.bivector4Equiv ω 2 * PseudoEuclidean.bivector4Equiv ω 3 := by ring
  rw [hid]

/-- **The Ricci-flat projective quadric** `{[c] ∈ ℝP⁵ | c₂ c₄ + c₃ c₅ - c₁ c₆ = 0}`. -/
def ricciFlatParamQuadric : Set (ℙ ℝ (Fin 6 → ℝ)) :=
  {q | ricciFlatParamCond q.rep}

/-- Definitional unfolding of `ricciFlatParamQuadric`. -/
theorem ricciFlatParamQuadric_def :
    ricciFlatParamQuadric = {q | ricciFlatParamCond q.rep} := by
  rfl

/-- Membership in `ricciFlatParamQuadric` via `q.rep`. -/
@[grind =]
theorem mem_ricciFlatParamQuadric_iff {q : ℙ ℝ (Fin 6 → ℝ)} :
    q ∈ ricciFlatParamQuadric ↔ ricciFlatParamCond q.rep := by
  rfl

/-- Membership of `[c]` in `ricciFlatParamQuadric` holds if and only if `ricciFlatParamCond c`. -/
@[simp, grind =]
theorem mem_ricciFlatParamQuadric_mk_iff {c : Fin 6 → ℝ} (hc : c ≠ 0) :
    Projectivization.mk ℝ c hc ∈ ricciFlatParamQuadric ↔ ricciFlatParamCond c := by
  rw [mem_ricciFlatParamQuadric_iff]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ c hc
  rw [← ha, Units.smul_def, ricciFlatParamCond_smul_iff a.ne_zero]

/-- **Projective coordinate equivalence** `ℙ(⋀[ℝ]^2 (Fin 4 → ℝ)) ≃ ℙ(Fin 6 → ℝ)` induced by
`pluckerToRicciCoeffEquiv ∘ₗ bivector4Equiv`. -/
noncomputable def pluckerProjEquiv :
    ℙ ℝ (⋀[ℝ]^2 (Fin 4 → ℝ)) ≃ ℙ ℝ (Fin 6 → ℝ) :=
  let e := PseudoEuclidean.bivector4Equiv.trans pluckerToRicciCoeffEquiv
  { toFun := Projectivization.map e.toLinearMap e.injective
    invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
    left_inv := fun p ↦ by
      induction p using Projectivization.ind with | h ω hω =>
      simp [Projectivization.map_mk]
    right_inv := fun q ↦ by
      induction q using Projectivization.ind with | h c hc =>
      simp [Projectivization.map_mk] }

/-- Evaluation of `pluckerProjEquiv` on `[ω]`. -/
@[simp]
theorem pluckerProjEquiv_mk (ω : ⋀[ℝ]^2 (Fin 4 → ℝ)) (hω : ω ≠ 0) :
    pluckerProjEquiv (Projectivization.mk ℝ ω hω) =
      Projectivization.mk ℝ (pluckerToRicciCoeffEquiv (PseudoEuclidean.bivector4Equiv ω))
        (pluckerToRicciCoeffEquiv.map_ne_zero_iff.mpr
          (PseudoEuclidean.bivector4Equiv.map_ne_zero_iff.mpr hω)) := by
  rfl

/-- Evaluation of `pluckerProjEquiv.symm` on `[c]`. -/
@[simp]
theorem pluckerProjEquiv_symm_mk (c : Fin 6 → ℝ) (hc : c ≠ 0) :
    pluckerProjEquiv.symm (Projectivization.mk ℝ c hc) =
      Projectivization.mk ℝ
        (PseudoEuclidean.bivector4Equiv.symm (pluckerToRicciCoeffEquiv.symm c))
        (PseudoEuclidean.bivector4Equiv.symm.map_ne_zero_iff.mpr
          (pluckerToRicciCoeffEquiv.symm.map_ne_zero_iff.mpr hc)) := by
  rfl

/-- **Projective quadric correspondence**: a point `p ∈ ℙ(⋀[ℝ]^2 (Fin 4 → ℝ))` lies in the
image of `pluckerMap` if and only if `pluckerProjEquiv p` lies in `ricciFlatParamQuadric`. -/
theorem mem_range_pluckerMap_iff_ricciFlatParamCond (p : ℙ ℝ (⋀[ℝ]^2 (Fin 4 → ℝ))) :
    p ∈ Set.range (pluckerMap ℝ (Fin 4 → ℝ)) ↔
      pluckerProjEquiv p ∈ ricciFlatParamQuadric := by
  induction p using Projectivization.ind with | h ω hω =>
  rw [mem_range_pluckerMap_iff_pluckerQuadraticForm_eq_zero (Pi.basisFun ℝ (Fin 4)),
    pluckerProjEquiv_mk, mem_ricciFlatParamQuadric_mk_iff,
    ricciFlatParamCond_pluckerToRicciCoeffEquiv_iff]

/-- **Bijection from `Gr(2, ℝ⁴)` onto the Ricci-flat quadric in `ℝP⁵`**: composing the Plücker
embedding with `pluckerProjEquiv` establishes an equivalence between `Grassmannian ℝ 2 (Fin 4 → ℝ)`
and `ricciFlatParamQuadric`. -/
noncomputable def pluckerGrassmannianToRicciQuadricEquiv :
    Grassmannian ℝ 2 (Fin 4 → ℝ) ≃ ricciFlatParamQuadric where
  toFun W :=
    ⟨pluckerProjEquiv (pluckerMap ℝ (Fin 4 → ℝ) W),
      (mem_range_pluckerMap_iff_ricciFlatParamCond _).mp ⟨W, rfl⟩⟩
  invFun q :=
    Classical.choose ((mem_range_pluckerMap_iff_ricciFlatParamCond
      (pluckerProjEquiv.symm q.1)).mpr (by rw [pluckerProjEquiv.apply_symm_apply]; exact q.2))
  left_inv W := by
    apply pluckerMap_injective
    have hspec := Classical.choose_spec
      ((mem_range_pluckerMap_iff_ricciFlatParamCond
        (pluckerProjEquiv.symm (pluckerProjEquiv (pluckerMap ℝ (Fin 4 → ℝ) W)))).mpr
        (by
          rw [pluckerProjEquiv.apply_symm_apply]
          exact (mem_range_pluckerMap_iff_ricciFlatParamCond _).mp ⟨W, rfl⟩))
    exact hspec.trans (pluckerProjEquiv.symm_apply_apply _)
  right_inv q := by
    ext1
    dsimp only
    have hspec := Classical.choose_spec ((mem_range_pluckerMap_iff_ricciFlatParamCond
      (pluckerProjEquiv.symm q.1)).mpr (by rw [pluckerProjEquiv.apply_symm_apply]; exact q.2))
    rw [hspec, pluckerProjEquiv.apply_symm_apply]

/-- Underlying projective image of `pluckerGrassmannianToRicciQuadricEquiv`. -/
@[simp]
theorem pluckerGrassmannianToRicciQuadricEquiv_coe_apply
    (W : Grassmannian ℝ 2 (Fin 4 → ℝ)) :
    (pluckerGrassmannianToRicciQuadricEquiv W : ℙ ℝ (Fin 6 → ℝ)) =
      pluckerProjEquiv (pluckerMap ℝ (Fin 4 → ℝ) W) := by
  rfl

end RicciFlatQuadric

/-! ### 3. Scalar Curvature Vanishing Equivalence on the Six-Parameter Family -/

section RicciScalarEquivalence

/-- Denominator linear-bilinear polynomial `L(x, y, p, q) = c₁ + c₂ x + c₃ y + c₄ p + c₅ q +
c₆ (xp + yq)` appearing in `D(x, y, p, q) = L(x, y, p, q)^{-2}`, with `z = ![x, y, p, q]`. -/
def ricciFlatDenom (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 0 * z 2 + z 1 * z 3)

/-- Definitional unfolding of `ricciFlatDenom`. -/
theorem ricciFlatDenom_def (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) :
    ricciFlatDenom c z =
      c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 0 * z 2 + z 1 * z 3) := by
  rfl

/-- Metric coefficient `D(x, y, p, q) = (c₁ + c₂ x + c₃ y + c₄ p + c₅ q + c₆(xp + yq))^{-2}` on
`Fin 4 → ℝ`. -/
noncomputable def ricciFlatD (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  ((ricciFlatDenom c z) ^ 2)⁻¹

/-- Definitional unfolding of `ricciFlatD`. -/
theorem ricciFlatD_def (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) :
    ricciFlatD c z = ((ricciFlatDenom c z) ^ 2)⁻¹ := by
  rfl

/-- Coordinate partial derivative `∂_i f(z)` on `Fin 4 → ℝ`. -/
noncomputable def coordDeriv (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  deriv (fun t ↦ f (Function.update z i t)) (z i)

/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ) :
    coordDeriv i f z = deriv (fun t ↦ f (Function.update z i t)) (z i) := by
  rfl

/-- The Ricci scalar differential expression
`(3 / D^3) (-D_q D_y + 2 D D_{yq} - D_p D_x + 2 D D_{xp})` for `D : (Fin 4 → ℝ) → ℝ`, with
coordinate indices `0 ↦ x`, `1 ↦ y`, `2 ↦ p`, `3 ↦ q`. -/
noncomputable def ricciScalarExpr (D : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  (3 / (D z) ^ 3) *
    (-(coordDeriv 3 D z * coordDeriv 1 D z) + 2 * D z * coordDeriv 3 (coordDeriv 1 D) z -
      coordDeriv 2 D z * coordDeriv 0 D z + 2 * D z * coordDeriv 2 (coordDeriv 0 D) z)

/-- Definitional unfolding of `ricciScalarExpr`. -/
theorem ricciScalarExpr_def (D : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ) :
    ricciScalarExpr D z =
      (3 / (D z) ^ 3) *
        (-(coordDeriv 3 D z * coordDeriv 1 D z) + 2 * D z * coordDeriv 3 (coordDeriv 1 D) z -
          coordDeriv 2 D z * coordDeriv 0 D z + 2 * D z * coordDeriv 2 (coordDeriv 0 D) z) := by
  rfl

private theorem ricciFlatDenom_update_zero (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) (t : ℝ) :
    ricciFlatDenom c (Function.update z 0 t) =
      (c 0 + c 2 * z 1 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 1 * z 3)) +
        (c 1 + c 5 * z 2) * t := by
  simp [ricciFlatDenom_def]; ring

private theorem ricciFlatDenom_update_one (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) (t : ℝ) :
    ricciFlatDenom c (Function.update z 1 t) =
      (c 0 + c 1 * z 0 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 0 * z 2)) +
        (c 2 + c 5 * z 3) * t := by
  simp [ricciFlatDenom_def]; ring

private theorem ricciFlatDenom_update_two (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) (t : ℝ) :
    ricciFlatDenom c (Function.update z 2 t) =
      (c 0 + c 1 * z 0 + c 2 * z 1 + c 4 * z 3 + c 5 * (z 1 * z 3)) +
        (c 3 + c 5 * z 0) * t := by
  simp [ricciFlatDenom_def]; ring

private theorem ricciFlatDenom_update_three (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) (t : ℝ) :
    ricciFlatDenom c (Function.update z 3 t) =
      (c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 5 * (z 0 * z 2)) +
        (c 4 + c 5 * z 1) * t := by
  simp [ricciFlatDenom_def]; ring

private theorem deriv_affine_inv_sq {A B t₀ : ℝ} (h : A + B * t₀ ≠ 0) :
    deriv (fun t ↦ ((A + B * t) ^ 2)⁻¹) t₀ = -2 * B * ((A + B * t₀) ^ 3)⁻¹ := by
  have h1 : HasDerivAt (fun t ↦ A + B * t) B t₀ := by
    simpa using (hasDerivAt_const t₀ A).fun_add ((hasDerivAt_id t₀).const_mul B)
  have h2 : HasDerivAt (fun t ↦ (A + B * t) ^ 2) (2 * (A + B * t₀) ^ 1 * B) t₀ :=
    h1.fun_pow 2
  have hsq : (A + B * t₀) ^ 2 ≠ 0 := pow_ne_zero 2 h
  rw [(h2.fun_inv hsq).deriv]
  field_simp [h]

private theorem deriv_affine_inv_cube {A B C D_lin t₀ : ℝ} (h : A + B * t₀ ≠ 0) :
    deriv (fun t ↦ -2 * (C + D_lin * t) * ((A + B * t) ^ 3)⁻¹) t₀ =
      -2 * D_lin * ((A + B * t₀) ^ 3)⁻¹ +
        6 * (C + D_lin * t₀) * B * ((A + B * t₀) ^ 4)⁻¹ := by
  have hCD : HasDerivAt (fun t ↦ -2 * (C + D_lin * t)) (-2 * D_lin) t₀ := by
    have h0 : HasDerivAt (fun t ↦ C + D_lin * t) D_lin t₀ := by
      simpa using (hasDerivAt_const t₀ C).fun_add ((hasDerivAt_id t₀).const_mul D_lin)
    exact h0.const_mul (-2)
  have hAB : HasDerivAt (fun t ↦ A + B * t) B t₀ := by
    simpa using (hasDerivAt_const t₀ A).fun_add ((hasDerivAt_id t₀).const_mul B)
  have hAB3 : HasDerivAt (fun t ↦ (A + B * t) ^ 3) (3 * (A + B * t₀) ^ 2 * B) t₀ :=
    hAB.fun_pow 3
  have hcube : (A + B * t₀) ^ 3 ≠ 0 := pow_ne_zero 3 h
  rw [(hCD.fun_mul (hAB3.fun_inv hcube)).deriv]
  field_simp [h]
  ring

private theorem coordDeriv_ricciFlatD_eq {c : Fin 6 → ℝ} {z : Fin 4 → ℝ}
    (hz : ricciFlatDenom c z ≠ 0) :
    coordDeriv 0 (ricciFlatD c) z =
        -2 * (c 1 + c 5 * z 2) * ((ricciFlatDenom c z) ^ 3)⁻¹ ∧
      coordDeriv 1 (ricciFlatD c) z =
        -2 * (c 2 + c 5 * z 3) * ((ricciFlatDenom c z) ^ 3)⁻¹ ∧
      coordDeriv 2 (ricciFlatD c) z =
        -2 * (c 3 + c 5 * z 0) * ((ricciFlatDenom c z) ^ 3)⁻¹ ∧
      coordDeriv 3 (ricciFlatD c) z =
        -2 * (c 4 + c 5 * z 1) * ((ricciFlatDenom c z) ^ 3)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : c 0 + c 2 * z 1 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 1 * z 3) +
        (c 1 + c 5 * z 2) * z 0 = ricciFlatDenom c z := by rw [ricciFlatDenom_def]; ring
    rw [coordDeriv_def, show (fun t ↦ ricciFlatD c (Function.update z 0 t)) =
      fun t ↦ ((c 0 + c 2 * z 1 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 1 * z 3) +
        (c 1 + c 5 * z 2) * t) ^ 2)⁻¹ from funext fun t ↦ by
      rw [ricciFlatD_def, ricciFlatDenom_update_zero],
      deriv_affine_inv_sq (hlin.symm ▸ hz), hlin]
  · have hlin : c 0 + c 1 * z 0 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 0 * z 2) +
        (c 2 + c 5 * z 3) * z 1 = ricciFlatDenom c z := by rw [ricciFlatDenom_def]; ring
    rw [coordDeriv_def, show (fun t ↦ ricciFlatD c (Function.update z 1 t)) =
      fun t ↦ ((c 0 + c 1 * z 0 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 0 * z 2) +
        (c 2 + c 5 * z 3) * t) ^ 2)⁻¹ from funext fun t ↦ by
      rw [ricciFlatD_def, ricciFlatDenom_update_one],
      deriv_affine_inv_sq (hlin.symm ▸ hz), hlin]
  · have hlin : c 0 + c 1 * z 0 + c 2 * z 1 + c 4 * z 3 + c 5 * (z 1 * z 3) +
        (c 3 + c 5 * z 0) * z 2 = ricciFlatDenom c z := by rw [ricciFlatDenom_def]; ring
    rw [coordDeriv_def, show (fun t ↦ ricciFlatD c (Function.update z 2 t)) =
      fun t ↦ ((c 0 + c 1 * z 0 + c 2 * z 1 + c 4 * z 3 + c 5 * (z 1 * z 3) +
        (c 3 + c 5 * z 0) * t) ^ 2)⁻¹ from funext fun t ↦ by
      rw [ricciFlatD_def, ricciFlatDenom_update_two],
      deriv_affine_inv_sq (hlin.symm ▸ hz), hlin]
  · have hlin : c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 5 * (z 0 * z 2) +
        (c 4 + c 5 * z 1) * z 3 = ricciFlatDenom c z := by rw [ricciFlatDenom_def]; ring
    rw [coordDeriv_def, show (fun t ↦ ricciFlatD c (Function.update z 3 t)) =
      fun t ↦ ((c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 5 * (z 0 * z 2) +
        (c 4 + c 5 * z 1) * t) ^ 2)⁻¹ from funext fun t ↦ by
      rw [ricciFlatD_def, ricciFlatDenom_update_three],
      deriv_affine_inv_sq (hlin.symm ▸ hz), hlin]

private theorem deriv_coordDeriv_zero_two {c : Fin 6 → ℝ} {z : Fin 4 → ℝ}
    (hz : ricciFlatDenom c z ≠ 0) :
    coordDeriv 2 (coordDeriv 0 (ricciFlatD c)) z =
      -2 * c 5 * ((ricciFlatDenom c z) ^ 3)⁻¹ +
        6 * (c 1 + c 5 * z 2) * (c 3 + c 5 * z 0) * ((ricciFlatDenom c z) ^ 4)⁻¹ := by
  have hlin : c 0 + c 1 * z 0 + c 2 * z 1 + c 4 * z 3 + c 5 * (z 1 * z 3) +
      (c 3 + c 5 * z 0) * z 2 = ricciFlatDenom c z := by rw [ricciFlatDenom_def]; ring
  have hfun : (fun t ↦ coordDeriv 0 (ricciFlatD c) (Function.update z 2 t)) =ᶠ[nhds (z 2)]
      fun t ↦ -2 * (c 1 + c 5 * t) *
        ((c 0 + c 1 * z 0 + c 2 * z 1 + c 4 * z 3 + c 5 * (z 1 * z 3) +
          (c 3 + c 5 * z 0) * t) ^ 3)⁻¹ := by
    have hcont : Continuous (fun t ↦ ricciFlatDenom c (Function.update z 2 t)) := by
      simp_rw [ricciFlatDenom_update_two]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have hne : ricciFlatDenom c (Function.update z 2 (z 2)) ≠ 0 := by
      simpa using hz
    filter_upwards [(hcont.continuousAt.eventually_ne hne)] with t ht
    rw [(coordDeriv_ricciFlatD_eq ht).1, ricciFlatDenom_update_two]
    simp
  rw [coordDeriv_def, hfun.deriv_eq, deriv_affine_inv_cube (hlin.symm ▸ hz), hlin]

private theorem deriv_coordDeriv_one_three {c : Fin 6 → ℝ} {z : Fin 4 → ℝ}
    (hz : ricciFlatDenom c z ≠ 0) :
    coordDeriv 3 (coordDeriv 1 (ricciFlatD c)) z =
      -2 * c 5 * ((ricciFlatDenom c z) ^ 3)⁻¹ +
        6 * (c 2 + c 5 * z 3) * (c 4 + c 5 * z 1) * ((ricciFlatDenom c z) ^ 4)⁻¹ := by
  have hlin : c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 5 * (z 0 * z 2) +
      (c 4 + c 5 * z 1) * z 3 = ricciFlatDenom c z := by rw [ricciFlatDenom_def]; ring
  have hfun : (fun t ↦ coordDeriv 1 (ricciFlatD c) (Function.update z 3 t)) =ᶠ[nhds (z 3)]
      fun t ↦ -2 * (c 2 + c 5 * t) *
        ((c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 5 * (z 0 * z 2) +
          (c 4 + c 5 * z 1) * t) ^ 3)⁻¹ := by
    have hcont : Continuous (fun t ↦ ricciFlatDenom c (Function.update z 3 t)) := by
      simp_rw [ricciFlatDenom_update_three]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have hne : ricciFlatDenom c (Function.update z 3 (z 3)) ≠ 0 := by
      simpa using hz
    filter_upwards [(hcont.continuousAt.eventually_ne hne)] with t ht
    rw [(coordDeriv_ricciFlatD_eq ht).2.1, ricciFlatDenom_update_three]
    simp
  rw [coordDeriv_def, hfun.deriv_eq, deriv_affine_inv_cube (hlin.symm ▸ hz), hlin]

/-- **Ricci scalar evaluation on `ricciFlatD c`**: wherever `ricciFlatDenom c z ≠ 0`,
`ricciScalarExpr (ricciFlatD c) z = 24 * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5)`. -/
theorem ricciScalarExpr_ricciFlatD_eq {c : Fin 6 → ℝ} {z : Fin 4 → ℝ}
    (hz : ricciFlatDenom c z ≠ 0) :
    ricciScalarExpr (ricciFlatD c) z = 24 * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5) := by
  obtain ⟨h0, h1, h2, h3⟩ := coordDeriv_ricciFlatD_eq hz
  have h20 := deriv_coordDeriv_zero_two hz
  have h31 := deriv_coordDeriv_one_three hz
  rw [ricciScalarExpr_def, h0, h1, h2, h3, h20, h31, ricciFlatD_def]
  have hL : c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 4 * z 3 +
      c 5 * (z 0 * z 2 + z 1 * z 3) = ricciFlatDenom c z := by
    rw [ricciFlatDenom_def]
  field_simp [hz]
  rw [← hL]
  ring

/-- **Equivalence with vanishing scalar curvature**: wherever `ricciFlatDenom c z ≠ 0`,
`ricciScalarExpr (ricciFlatD c) z = 0` holds if and only if `ricciFlatParamCond c`. -/
theorem ricciScalarExpr_ricciFlatD_eq_zero_iff {c : Fin 6 → ℝ} {z : Fin 4 → ℝ}
    (hz : ricciFlatDenom c z ≠ 0) :
    ricciScalarExpr (ricciFlatD c) z = 0 ↔ ricciFlatParamCond c := by
  rw [ricciScalarExpr_ricciFlatD_eq hz, mul_eq_zero, or_iff_right (by norm_num),
    ricciFlatParamCond_iff]

end RicciScalarEquivalence

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

private def stdBasisVec (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

private def witnessPlaneU : Fin 4 → ℝ := stdBasisVec 0 + stdBasisVec 1
private def witnessPlaneV : Fin 4 → ℝ := stdBasisVec 2 + stdBasisVec 3

private theorem linearIndependent_witnessPlane :
    LinearIndependent ℝ ![witnessPlaneU, witnessPlaneV] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h2 := congrFun hg 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, witnessPlaneU, witnessPlaneV, stdBasisVec,
    Pi.add_apply, Pi.single_apply, Fin.ext_iff] at h0 h2
  norm_num at h0 h2
  fin_cases i
  · exact h0
  · exact h2

/-- **Concrete `2`-plane witness on `Gr(2, ℝ⁴)`**: the `2`-plane
`span {e₁ + e₂, e₃ + e₄} ≤ ℝ⁴` maps under `pluckerProjEquiv ∘ pluckerMap` to a concrete nonzero
point in `ricciFlatParamQuadric` with coordinates `c = ![-1, 0, -1, 0, 1, 1]`. -/
theorem exists_pluckerProjEquiv_mem_ricciFlatParamQuadric :
    ∃ W : Grassmannian ℝ 2 (Fin 4 → ℝ),
      let c : Fin 6 → ℝ := ![-1, 0, -1, 0, 1, 1]
      ∃ hc : c ≠ 0,
        pluckerProjEquiv (pluckerMap ℝ (Fin 4 → ℝ) W) = Projectivization.mk ℝ c hc ∧
          Projectivization.mk ℝ c hc ∈ ricciFlatParamQuadric := by
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range ![witnessPlaneU, witnessPlaneV])) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let W : Grassmannian ℝ 2 (Fin 4 → ℝ) :=
    ⟨Submodule.span ℝ (Set.range ![witnessPlaneU, witnessPlaneV]),
      ⟨hfd, by rw [finrank_span_eq_card linearIndependent_witnessPlane, Fintype.card_fin]⟩⟩
  refine ⟨W, ?_⟩
  dsimp only
  let c : Fin 6 → ℝ := ![-1, 0, -1, 0, 1, 1]
  have hc : c ≠ 0 := fun h ↦ by simpa [c] using congrFun h 0
  refine ⟨hc, ?_, (mem_ricciFlatParamQuadric_mk_iff hc).mpr (by simp [ricciFlatParamCond_iff, c])⟩
  rw [pluckerMap_eq_mk_of_span_eq linearIndependent_witnessPlane rfl, pluckerProjEquiv_mk]
  congr 1
  ext k
  fin_cases k <;>
    simp [PseudoEuclidean.bivector4Equiv_apply_zero, PseudoEuclidean.bivector4Equiv_apply_one,
      PseudoEuclidean.bivector4Equiv_apply_two, PseudoEuclidean.bivector4Equiv_apply_three,
      PseudoEuclidean.bivector4Equiv_apply_four, PseudoEuclidean.bivector4Equiv_apply_five,
      witnessPlaneU, witnessPlaneV, stdBasisVec]

/-- **Negative witness outside the Ricci-flat quadric**: `c = ![1, 0, 0, 0, 0, 1]` determines a
point of `ℝP⁵` outside `ricciFlatParamQuadric`, hence outside the image of `pluckerMap` under
`pluckerProjEquiv`. -/
theorem exists_notMem_ricciFlatParamQuadric :
    ∃ q : ℙ ℝ (Fin 6 → ℝ),
      q ∉ ricciFlatParamQuadric ∧
        pluckerProjEquiv.symm q ∉ Set.range (pluckerMap ℝ (Fin 4 → ℝ)) := by
  let c : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1]
  have hc : c ≠ 0 := fun h ↦ by simpa [c] using congrFun h 0
  refine ⟨Projectivization.mk ℝ c hc, ?_, ?_⟩
  · rw [mem_ricciFlatParamQuadric_mk_iff]
    simp [ricciFlatParamCond_iff, c]
  · rw [mem_range_pluckerMap_iff_ricciFlatParamCond, pluckerProjEquiv.apply_symm_apply,
      mem_ricciFlatParamQuadric_mk_iff]
    simp [ricciFlatParamCond_iff, c]

end Witnesses

end Papers.arxiv_2305_03579

end
