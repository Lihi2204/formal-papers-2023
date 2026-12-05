module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.FanBalancing
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Normal Complexes and Nathanson–Ross Degree-Volume Theorem

Formalizes Section 3.1 of Clader–Damiolini–Eur–Huang–Li (`arXiv:2311.09314`, `CDEHLV2.tex`):
geometric realizations of pure-dimensional simplicial fans in finite-dimensional real inner product
spaces, normal polytopes (`eq:Psigma`), pseudo-cubical and cubical divisors (`def:cubical`), normal
complexes (`eq:defNCD`), dual-lattice normalized volume (`eq:volNCD`), star realizations, pyramid
volume recursion, and an unconditional proof of Nathanson–Ross Theorem 6.3 (`thm:NR23main`).

## Main declarations

- `RealizedFan`: geometric realization of a `SimplicialFan` in a real inner product space.
- `RealizedFan.coneOf`, `RealizedFan.coneInterior`, `RealizedFan.conePolytope`,
  `RealizedFan.IsPseudoCubical`, `RealizedFan.IsCubical`, `RealizedFan.maxCones`,
  `RealizedFan.normalComplex`.
- `RealizedFan.coneCoord`, `RealizedFan.coneNormVol`, `RealizedFan.coneNormVol_unitSimplex`,
  `RealizedFan.normalComplexVol`.
- `RealizedFan.divisorClass`, `RealizedFan.divisorClass_mem_piece_one`,
  `RealizedFan.divisorClass_pow_mem_piece`.
- `RealizedFan.facePoint`, `RealizedFan.starRealized`, `RealizedFan.starDivisor`,
  `RealizedFan.starPull_divisorClass`, `RealizedFan.isPseudoCubical_star`.
- `RealizedFan.conePolytope_eq_convexHull_facePoints`,
  `RealizedFan.coneNormVol_conePolytope_eq_sum_star`.
- `RealizedFan.nathansonRoss_degree_eq_normalComplexVol`.
-/

@[expose] public section

open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2311_09314

/-! ### 1. Realized Fans, Cones, Normal Polytopes, and Cubicality -/

/-- A geometric realization of a pure-dimensional simplicial fan `fan` in a finite-dimensional real
inner product space `N`, sending each ray `v : V` to `ray v : N` so every cone has linearly
independent rays and `fan.linForms` equals the inner-product evaluations `m ↦ (v ↦ ⟪m, ray v⟫)`. -/
structure RealizedFan (V : Type) [Fintype V] [DecidableEq V]
    (N : Type*) [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] where
  /-- The underlying abstract simplicial fan. -/
  fan : SimplicialFan V
  /-- The primitive ray generator vector in `N` for each ray `v : V`. -/
  ray : V → N
  /-- Ray generators of every cone are linearly independent over `ℝ`. -/
  cone_linIndep : ∀ σ ∈ fan.cones, LinearIndependent ℝ (fun v : ↥σ ↦ ray v.1)
  /-- Linear relations on `fan` coincide with inner-product evaluations against rays. -/
  linForms_eq :
    fan.linForms = LinearMap.range
      ({ toFun := fun (m : N) (v : V) ↦ ⟪m, ray v⟫
         map_add' := fun _ _ ↦ by ext; simp [inner_add_left]
         map_smul' := fun _ _ ↦ by ext; simp [real_inner_smul_left] } : N →ₗ[ℝ] (V → ℝ))

namespace RealizedFan

section Basic

variable {V : Type} [Fintype V] [DecidableEq V]
  {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

/-- Every ray vector of a realized fan is nonzero. -/
lemma ray_ne_zero (F : RealizedFan V N) (v : V) : F.ray v ≠ 0 :=
  (F.cone_linIndep {v} (F.fan.singleton_mem v)).ne_zero ⟨v, Finset.mem_singleton_self v⟩

/-- The squared norm of every ray vector is strictly positive. -/
lemma norm_ray_sq_pos (F : RealizedFan V N) (v : V) : 0 < ‖F.ray v‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (F.ray_ne_zero v))

/-- Characterization of linear forms on a realized fan via inner products in `N`. -/
lemma mem_linForms_iff (F : RealizedFan V N) {f : V → ℝ} :
    f ∈ F.fan.linForms ↔ ∃ m : N, ∀ v : V, ⟪m, F.ray v⟫ = f v := by
  rw [F.linForms_eq, LinearMap.mem_range]; simp [funext_iff]

/-- The linear span of the ray vectors of a cone `σ`. -/
def coneSpan (F : RealizedFan V N) (σ : Finset V) : Submodule ℝ N :=
  Submodule.span ℝ (Set.range fun v : ↥σ ↦ F.ray v.1)

/-- The closed polyhedral cone generated by the rays of `σ`. -/
def coneOf (F : RealizedFan V N) (σ : Finset V) : Set N :=
  {m : N | ∃ c : ↥σ → ℝ, (∀ v, 0 ≤ c v) ∧ m = ∑ v : ↥σ, c v • F.ray v.1}

/-- The relative interior `σ°` of the cone generated by `σ`. -/
def coneInterior (F : RealizedFan V N) (σ : Finset V) : Set N :=
  {m : N | ∃ c : ↥σ → ℝ, (∀ v, 0 < c v) ∧ m = ∑ v : ↥σ, c v • F.ray v.1}

lemma zero_mem_coneOf (F : RealizedFan V N) (σ : Finset V) : (0 : N) ∈ F.coneOf σ :=
  ⟨0, fun _ ↦ le_rfl, by simp⟩

lemma coneInterior_subset_coneOf (F : RealizedFan V N) (σ : Finset V) :
    F.coneInterior σ ⊆ F.coneOf σ :=
  fun _ ⟨c, hc, hEq⟩ ↦ ⟨c, fun v ↦ (hc v).le, hEq⟩

lemma coneOf_subset_coneSpan (F : RealizedFan V N) (σ : Finset V) :
    F.coneOf σ ⊆ (F.coneSpan σ : Set N) := by
  rintro _ ⟨c, _, rfl⟩
  exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

lemma smul_mem_coneOf (F : RealizedFan V N) (σ : Finset V) {t : ℝ} (ht : 0 ≤ t)
    {m : N} (hm : m ∈ F.coneOf σ) : t • m ∈ F.coneOf σ := by
  obtain ⟨c, hc, rfl⟩ := hm
  exact ⟨fun v ↦ t * c v, fun v ↦ mul_nonneg ht (hc v), by simp [Finset.smul_sum, mul_smul]⟩

lemma convex_coneOf (F : RealizedFan V N) (σ : Finset V) : Convex ℝ (F.coneOf σ) := by
  rintro _ ⟨c₁, h₁, rfl⟩ _ ⟨c₂, h₂, rfl⟩ a b ha hb _
  exact ⟨fun v ↦ a * c₁ v + b * c₂ v, fun v ↦ add_nonneg (mul_nonneg ha (h₁ v))
    (mul_nonneg hb (h₂ v)), by simp [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]⟩

/-- `coneOf` agrees with the `PointedCone.hull` generated by `F.ray '' σ`. -/
theorem coneOf_eq_pointedConeHull (F : RealizedFan V N) (σ : Finset V) :
    F.coneOf σ = (PointedCone.hull ℝ (F.ray '' (σ : Set V)) : Set N) := by
  let C : PointedCone ℝ N := PointedCone.ofConeComb (F.coneOf σ) ⟨0, F.zero_mem_coneOf σ⟩
    fun _ ⟨c₁, h₁, e₁⟩ _ ⟨c₂, h₂, e₂⟩ a ha b hb ↦
      ⟨fun v ↦ a * c₁ v + b * c₂ v, fun v ↦ add_nonneg (mul_nonneg ha (h₁ v))
        (mul_nonneg hb (h₂ v)), by
        simp [e₁, e₂, Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]⟩
  refine Set.Subset.antisymm ?_ (Submodule.span_le (p := C).mpr ?_)
  · rintro _ ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ ⟨c v, hc v⟩
      (PointedCone.subset_hull (R := ℝ) (s := F.ray '' (σ : Set V)) ⟨v.1, v.2, rfl⟩)
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨fun w ↦ if w = ⟨v, hv⟩ then 1 else 0, fun w ↦ by dsimp only; split_ifs <;> norm_num,
      by rw [Finset.sum_eq_single ⟨v, hv⟩] <;> simp +contextual⟩

lemma coneOf_mono (F : RealizedFan V N) {τ σ : Finset V} (hτσ : τ ⊆ σ) :
    F.coneOf τ ⊆ F.coneOf σ := by
  rw [coneOf_eq_pointedConeHull, coneOf_eq_pointedConeHull]
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hτσ))

/-- The normal polytope `P_{σ,*}(D)` associated to cone `σ` and divisor coefficients `a`
(`eq:Psigma`). -/
def conePolytope (F : RealizedFan V N) (σ : Finset V) (a : V → ℝ) : Set N :=
  {m ∈ F.coneOf σ | ∀ v ∈ σ, ⟪m, F.ray v⟫ ≤ a v}

lemma convex_conePolytope (F : RealizedFan V N) (σ : Finset V) (a : V → ℝ) :
    Convex ℝ (F.conePolytope σ a) := by
  rintro x ⟨hx, hxin⟩ y ⟨hy, hyin⟩ s t hs ht hst
  refine ⟨F.convex_coneOf σ hx hy hs ht hst, fun v hv ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc s * ⟪x, F.ray v⟫ + t * ⟪y, F.ray v⟫
      ≤ s * a v + t * a v := add_le_add (mul_le_mul_of_nonneg_left (hxin v hv) hs)
        (mul_le_mul_of_nonneg_left (hyin v hv) ht)
    _ = a v := by rw [← add_mul, hst, one_mul]

/-- A divisor `a : V → ℝ` is pseudo-cubical if for every cone `σ` the bounding hyperplanes
`{m | ⟪m, ray v⟫ = a v}` (`v ∈ σ`) meet inside `coneOf σ` (`def:cubical`). -/
def IsPseudoCubical (F : RealizedFan V N) (a : V → ℝ) : Prop :=
  ∀ σ ∈ F.fan.cones, ∃ m ∈ F.coneOf σ, ∀ v ∈ σ, ⟪m, F.ray v⟫ = a v

/-- A divisor `a : V → ℝ` is cubical if for every cone `σ` the bounding hyperplanes
`{m | ⟪m, ray v⟫ = a v}` (`v ∈ σ`) meet in the relative interior `coneInterior σ`
(`def:cubical`). -/
def IsCubical (F : RealizedFan V N) (a : V → ℝ) : Prop :=
  ∀ σ ∈ F.fan.cones, ∃ m ∈ F.coneInterior σ, ∀ v ∈ σ, ⟪m, F.ray v⟫ = a v

lemma IsCubical.isPseudoCubical {F : RealizedFan V N} {a : V → ℝ} (hc : F.IsCubical a) :
    F.IsPseudoCubical a :=
  fun σ hσ ↦ let ⟨m, hm, heq⟩ := hc σ hσ; ⟨m, F.coneInterior_subset_coneOf σ hm, heq⟩

/-- Every pseudo-cubical divisor has nonnegative ray coefficients. -/
lemma nonneg_of_isPseudoCubical {F : RealizedFan V N} {a : V → ℝ}
    (hpc : F.IsPseudoCubical a) (v : V) : 0 ≤ a v := by
  obtain ⟨_, ⟨c, hc, rfl⟩, hm⟩ := hpc {v} (F.fan.singleton_mem v)
  have h1 := hm v (Finset.mem_singleton_self v)
  rw [Finset.sum_eq_single ⟨v, Finset.mem_singleton_self v⟩] at h1
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    exact h1 ▸ mul_nonneg (hc _) (sq_nonneg _)
  · intro w _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp w.2)) hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The finite set of maximal cones of `F` (cones of cardinality `F.fan.dim`). -/
def maxCones (F : RealizedFan V N) : Finset (Finset V) :=
  F.fan.cones.filter (fun σ ↦ σ.card = F.fan.dim)

@[simp] lemma mem_maxCones_iff (F : RealizedFan V N) {σ : Finset V} :
    σ ∈ F.maxCones ↔ σ ∈ F.fan.cones ∧ σ.card = F.fan.dim := by
  rw [maxCones, Finset.mem_filter]

/-- The normal complex `C_{Σ,*}(D)` as the union of `conePolytope σ a` over maximal cones `σ`
(`eq:defNCD`). -/
def normalComplex (F : RealizedFan V N) (a : V → ℝ) : Set N :=
  ⋃ σ ∈ F.maxCones, F.conePolytope σ a

lemma normalComplex_def (F : RealizedFan V N) (a : V → ℝ) :
    F.normalComplex a = ⋃ σ ∈ F.maxCones, F.conePolytope σ a := rfl

/-! ### 2. Dual Coordinates, Normalized Volume, Unit Simplex, and Divisor Classes -/

/-- The dual-lattice coordinate map sending `m : N` to `(v ↦ ⟪m, ray v⟫)` on `↥σ → ℝ`. -/
def coneCoord (F : RealizedFan V N) (σ : Finset V) : N →ₗ[ℝ] (↥σ → ℝ) where
  toFun m v := ⟪m, F.ray v.1⟫
  map_add' _ _ := by ext; simp [inner_add_left]
  map_smul' _ _ := by ext; simp [real_inner_smul_left]

@[simp] lemma coneCoord_apply (F : RealizedFan V N) (σ : Finset V) (m : N) (v : ↥σ) :
    F.coneCoord σ m v = ⟪m, F.ray v.1⟫ := rfl

/-- On `coneSpan σ`, `coneCoord σ` is a linear isomorphism onto `↥σ → ℝ`. -/
noncomputable def coneCoordEquiv (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones) :
    F.coneSpan σ ≃ₗ[ℝ] (↥σ → ℝ) :=
  LinearEquiv.ofBijective ((F.coneCoord σ).comp (F.coneSpan σ).subtype) (by
    have hinj : Function.Injective ((F.coneCoord σ).comp (F.coneSpan σ).subtype) := by
      rw [injective_iff_map_eq_zero]
      intro m hm
      have horth : m.1 ∈ (F.coneSpan σ)ᗮ :=
        (Submodule.mem_orthogonal' (F.coneSpan σ) m.1).mpr fun u hu ↦
          Submodule.span_induction (s := Set.range fun v : ↥σ ↦ F.ray v.1)
            (p := fun y _ ↦ ⟪m.1, y⟫ = 0)
            (fun _ ⟨v, hEq⟩ ↦ by rw [← hEq]; exact congrFun hm v) (by simp)
            (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
            (fun r _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hu
      exact Subtype.ext (inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal' (F.coneSpan σ) m.1).mp horth m.1 m.2))
    have hfin : Module.finrank ℝ (F.coneSpan σ) = Module.finrank ℝ (↥σ → ℝ) := by
      rw [coneSpan, Module.finrank_eq_card_basis (Module.Basis.span (F.cone_linIndep σ hσ)),
        Module.finrank_pi_fintype]; simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩)

@[simp] lemma coneCoordEquiv_apply (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    (m : F.coneSpan σ) (v : ↥σ) : F.coneCoordEquiv hσ m v = ⟪(m : N), F.ray v.1⟫ := rfl

/-- The dual basis `{u_v^* | v ∈ σ}` inside `coneSpan σ` satisfying `⟪u_v^*, u_w⟫ = δ_{vw}`. -/
noncomputable def dualBasis (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    (v : ↥σ) : N :=
  ((F.coneCoordEquiv hσ).symm (Pi.single v (1 : ℝ)) : N)

lemma dualBasis_mem_coneSpan (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    (v : ↥σ) : F.dualBasis hσ v ∈ F.coneSpan σ :=
  ((F.coneCoordEquiv hσ).symm (Pi.single v (1 : ℝ))).2

@[simp] lemma coneCoord_dualBasis (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    (v : ↥σ) : F.coneCoord σ (F.dualBasis hσ v) = Pi.single v (1 : ℝ) :=
  (F.coneCoordEquiv hσ).apply_symm_apply (Pi.single v (1 : ℝ))

/-- Dual-lattice normalized volume of a subset `A ⊆ N` relative to a cone `σ`. -/
noncomputable def coneNormVol (F : RealizedFan V N) (σ : Finset V) (A : Set N) : ℝ :=
  (σ.card.factorial : ℝ) * MeasureTheory.volume.real (F.coneCoord σ '' A)

/-- Total normalized volume of the normal complex `C_{Σ,*}(D)` (`eq:volNCD`). -/
noncomputable def normalComplexVol (F : RealizedFan V N) (a : V → ℝ) : ℝ :=
  ∑ σ ∈ F.maxCones, F.coneNormVol σ (F.conePolytope σ a)

lemma normalComplexVol_def (F : RealizedFan V N) (a : V → ℝ) :
    F.normalComplexVol a = ∑ σ ∈ F.maxCones, F.coneNormVol σ (F.conePolytope σ a) := rfl

section MeasureHelpers

open MeasureTheory

private lemma card_subtype_ne_add_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Fintype.card {i : ι // i ≠ i₀} + 1 = Fintype.card ι := by
  have h := Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)
  have h1 : Fintype.card {i : ι // i ≠ i₀} = Fintype.card {i : ι // ¬ i = i₀} := rfl
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  simp only [Fintype.card_unique] at h; omega

private lemma lintegral_ofReal_pow_div_Ioc {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫⁻ s in Set.Ioc 0 a, ENNReal.ofReal ((s / a) ^ n) = ENNReal.ofReal (a / (n + 1 : ℕ)) := by
  have hint : IntegrableOn (fun s : ℝ ↦ (s / a) ^ n) (Set.Ioc 0 a) volume :=
    ((continuous_id.div_const a).pow n).integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 a)] fun s : ℝ ↦ (s / a) ^ n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact pow_nonneg (div_nonneg hs.1.le ha.le) n
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le ha.le]
  congr 1
  rw [show (fun s : ℝ ↦ (s / a) ^ n) = fun s ↦ (a ^ n)⁻¹ * s ^ n from
      funext fun s ↦ by rw [div_pow, div_eq_inv_mul],
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, Nat.cast_add, Nat.cast_one, pow_succ]
  have : (a ^ n : ℝ) ≠ 0 := pow_ne_zero n ha.ne'
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma isCompact_pyramid_pi {ι : Type*} (i₀ : ι) (a : ℝ)
    {B : Set ({i : ι // i ≠ i₀} → ℝ)} (hB : IsCompact B) :
    IsCompact {y : ι → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ B,
      y i₀ = t * a ∧ (fun j : {i : ι // i ≠ i₀} ↦ y j.1) = t • b} := by
  classical
  let e := Equiv.piSplitAt i₀ (fun _ : ι ↦ ℝ)
  have hEq : {y : ι → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ B,
        y i₀ = t * a ∧ (fun j : {i : ι // i ≠ i₀} ↦ y j.1) = t • b} =
      e.symm '' ((fun p : ℝ × ({i : ι // i ≠ i₀} → ℝ) ↦ (p.1 * a, p.1 • p.2)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ B)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]; constructor
    · rintro ⟨t, ht, b, hb, h1, h2⟩
      exact ⟨(t * a, t • b), ⟨(t, b), ⟨ht, hb⟩, rfl⟩,
        e.injective (by rw [e.apply_symm_apply]; exact Prod.ext h1.symm h2.symm)⟩
    · rintro ⟨_, ⟨⟨t, b⟩, ⟨ht, hb⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, b, hb, congrArg Prod.fst (e.apply_symm_apply _),
        congrArg Prod.snd (e.apply_symm_apply _)⟩
  have hcont : Continuous e.symm := continuous_pi fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa [e, Equiv.piSplitAt_symm_apply] using continuous_fst
    · simp only [e, Equiv.piSplitAt_symm_apply, hi, ↓reduceDIte]
      exact (continuous_apply (⟨i, hi⟩ : {j : ι // j ≠ i₀})).comp continuous_snd
  rw [hEq]
  exact ((isCompact_Icc.prod hB).image
    ((continuous_fst.mul continuous_const).prodMk (continuous_fst.smul continuous_snd))).image hcont

private lemma volume_pyramid_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {a : ℝ} (ha : 0 < a) {B : Set ({i : ι // i ≠ i₀} → ℝ)} (hB : IsCompact B) :
    volume {y : ι → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ B,
      y i₀ = t * a ∧ (fun j : {i : ι // i ≠ i₀} ↦ y j.1) = t • b} =
      ENNReal.ofReal (a / Fintype.card ι) * volume B := by
  let e := Equiv.piSplitAt i₀ (fun _ : ι ↦ ℝ)
  let S : Set (ℝ × ({i : ι // i ≠ i₀} → ℝ)) :=
    (fun p : ℝ × ({i : ι // i ≠ i₀} → ℝ) ↦ (p.1 * a, p.1 • p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ B)
  have hS_eq : e '' {y : ι → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ B,
      y i₀ = t * a ∧ (fun j : {i : ι // i ≠ i₀} ↦ y j.1) = t • b} = S := by
    ext ⟨s, y'⟩; constructor
    · rintro ⟨y, ⟨t, ht, b, hb, hs, hy'⟩, hEq⟩
      exact ⟨(t, b), ⟨ht, hb⟩, Prod.ext (hs.symm.trans (congrArg Prod.fst hEq))
        (hy'.symm.trans (congrArg Prod.snd hEq))⟩
    · rintro ⟨⟨t, b⟩, ⟨ht, hb⟩, hEq⟩
      exact ⟨e.symm (s, y'), ⟨t, ht, b, hb,
        (congrArg Prod.fst (e.apply_symm_apply _)).trans (congrArg Prod.fst hEq).symm,
        (congrArg Prod.snd (e.apply_symm_apply _)).trans (congrArg Prod.snd hEq).symm⟩,
        e.apply_symm_apply _⟩
  have hS_meas : MeasurableSet S := ((isCompact_Icc.prod hB).image
    ((continuous_fst.mul continuous_const).prodMk (continuous_fst.smul continuous_snd))).isClosed
    |>.measurableSet
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ (volume : Measure ℝ)) i₀
  have hvol : volume {y : ι → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ B,
      y i₀ = t * a ∧ (fun j : {i : ι // i ≠ i₀} ↦ y j.1) = t • b} = (volume.prod volume) S := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable hS_meas, ← hS_eq,
      Set.preimage_image_eq _ e.injective]
  rw [hvol, Measure.prod_apply hS_meas]
  have hfin : Module.finrank ℝ ({i : ι // i ≠ i₀} → ℝ) = Fintype.card {i : ι // i ≠ i₀} := by
    rw [Module.finrank_pi_fintype]; simp
  have hae : (fun s : ℝ ↦ volume (Prod.mk s ⁻¹' S)) =ᵐ[volume]
      (Set.Ioc 0 a).indicator
        (fun s ↦ ENNReal.ofReal ((s / a) ^ Fintype.card {i : ι // i ≠ i₀}) * volume B) := by
    have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with s hs0
    by_cases hs : s ∈ Set.Ioc 0 a
    · rw [Set.indicator_of_mem hs]
      have hslice : Prod.mk s ⁻¹' S = (s / a) • B := by
        ext y'; simp only [Set.mem_preimage, S, Set.mem_image, Set.mem_prod, Prod.exists,
          Prod.mk.injEq, Set.mem_smul_set]
        exact ⟨fun ⟨t, b, ⟨_, hb⟩, hta, hy'⟩ ↦
            ⟨b, hb, (by rw [← hta, mul_div_cancel_right₀ t ha.ne'] : t = s / a) ▸ hy'⟩,
          fun ⟨b, hb, hEq⟩ ↦ ⟨s / a, b, ⟨⟨div_nonneg hs.1.le ha.le, (div_le_one ha).mpr hs.2⟩, hb⟩,
            div_mul_cancel₀ s ha.ne', hEq⟩⟩
      rw [hslice, Measure.addHaar_smul_of_nonneg volume (div_nonneg hs.1.le ha.le) B, hfin]
    · rw [Set.indicator_of_notMem hs, show Prod.mk s ⁻¹' S = ∅ by
        ext y'; simp only [Set.mem_preimage, S, Set.mem_image, Set.mem_prod, Prod.exists,
          Prod.mk.injEq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro t b ⟨ht, _⟩ hta _
        exact hs ⟨lt_of_le_of_ne (by rw [← hta]; exact mul_nonneg ht.1 ha.le) hs0.symm,
          by rw [← hta]; exact mul_le_of_le_one_left ha.le ht.2⟩, measure_empty]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc,
    lintegral_mul_const _ (by measurability), lintegral_ofReal_pow_div_Ioc ha,
    card_subtype_ne_add_one i₀]

private lemma convexHull_stdSimplex_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    convexHull ℝ (insert (0 : ι → ℝ) (Set.range fun i : ι ↦ Pi.single i (1 : ℝ))) =
      {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ 1} := by
  refine Set.Subset.antisymm (convexHull_min ?_ fun x ⟨hx0, hxs⟩ y ⟨hy0, hys⟩ a b ha hb hab ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith⟩) ?_
  · rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, by simp⟩
    · exact ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩
  · intro y ⟨hy0, hys⟩
    let w : Option ι → ℝ := fun o ↦ match o with | none => 1 - ∑ i : ι, y i | some i => y i
    let z : Option ι → (ι → ℝ) := fun o ↦ match o with | none => 0 | some i => Pi.single i 1
    have hsum : ∑ o : Option ι, w o = 1 := by rw [Fintype.sum_option]; dsimp [w]; ring
    have hcm := Finset.centerMass_mem_convexHull (R := ℝ)
      (s := insert (0 : ι → ℝ) (Set.range fun i : ι ↦ Pi.single i (1 : ℝ)))
      (Finset.univ : Finset (Option ι)) (w := w) (z := z)
      (fun o _ ↦ by cases o with | none => dsimp [w]; linarith | some i => exact hy0 i)
      (by rw [hsum]; positivity)
      (fun o _ ↦ by
        cases o with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have heq : Finset.univ.centerMass w z = y := by
      rw [Finset.centerMass, hsum, inv_one, one_smul, Fintype.sum_option]
      dsimp [w, z]; rw [smul_zero, zero_add]
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j] <;> simp +contextual [Ne.symm]
    rwa [heq] at hcm

private lemma volume_stdSimplex_pi :
    ∀ (n : ℕ) (ι : Type*) [Fintype ι], Fintype.card ι = n →
      volume {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ 1} =
        ENNReal.ofReal ((n.factorial : ℝ)⁻¹) := by
  intro n
  induction n with
  | zero =>
    intro ι _ hcard
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    rw [show ({y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ 1} : Set (ι → ℝ)) = Set.univ by
      ext y; simp]
    change Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)) Set.univ = _
    rw [Measure.pi_univ]; simp
  | succ n ih =>
    intro ι _ hcard; classical
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hcard' : Fintype.card {i : ι // i ≠ i₀} = n := by
      have := card_subtype_ne_add_one i₀; omega
    let Δ' : Set ({i : ι // i ≠ i₀} → ℝ) := {y' | (∀ j, 0 ≤ y' j) ∧ ∑ j, y' j ≤ 1}
    let P : Set (ι → ℝ) := {y | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Δ',
      y i₀ = t * 1 ∧ (fun j : {i : ι // i ≠ i₀} ↦ y j.1) = t • b}
    have hΔ'_comp : IsCompact Δ' := by
      change IsCompact {y' : {i : ι // i ≠ i₀} → ℝ | (∀ j, 0 ≤ y' j) ∧ ∑ j, y' j ≤ 1}
      rw [← convexHull_stdSimplex_eq]
      exact ((Set.finite_range _).insert 0).isCompact_convexHull (𝕜 := ℝ)
    let flip : (ι → ℝ) → (ι → ℝ) := fun y i ↦ (if i = i₀ then fun x : ℝ ↦ 1 - x else id) (y i)
    have hmp : MeasurePreserving flip volume volume :=
      volume_preserving_pi (f := fun i ↦ if i = i₀ then fun x : ℝ ↦ 1 - x else id) fun i ↦ by
        split_ifs
        · exact volume.measurePreserving_sub_left (1 : ℝ)
        · exact MeasurePreserving.id volume
    have hpre : flip ⁻¹' P = {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
      ext y
      have hsum : ∑ i : ι, y i = y i₀ + ∑ j : {i : ι // i ≠ i₀}, y j.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        exact congrArg _ (Finset.sum_subtype (p := fun i ↦ i ≠ i₀) (Finset.univ.erase i₀)
          (fun i ↦ by simp [Finset.mem_erase]) y)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, Δ', flip, ite_true, mul_one]
      constructor
      · rintro ⟨t, ht, b, ⟨hb0, hbs⟩, hti, hyb⟩
        have hyj : ∀ j : {i : ι // i ≠ i₀}, y j.1 = t * b j := fun j ↦ by
          have := congrFun hyb j; simpa [j.2] using this
        refine ⟨fun i ↦ ?_, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; linarith [ht.2]
          · rw [hyj ⟨i, hi⟩]; exact mul_nonneg ht.1 (hb0 _)
        · have hs : ∑ j : {i : ι // i ≠ i₀}, y j.1 ≤ t := by
            calc ∑ j : {i : ι // i ≠ i₀}, y j.1 = t * ∑ j, b j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hyj j
              _ ≤ t * 1 := mul_le_mul_of_nonneg_left hbs ht.1
              _ = t := mul_one t
          linarith
      · rintro ⟨hy0, hys⟩
        have ht0 : 0 ≤ 1 - y i₀ := by
          linarith [hy0 i₀, Finset.sum_nonneg (s := (Finset.univ : Finset {i : ι // i ≠ i₀}))
            fun j _ ↦ hy0 j.1]
        refine ⟨1 - y i₀, ⟨ht0, by linarith [hy0 i₀]⟩, ?_⟩
        rcases ht0.eq_or_lt with h0 | hpos
        · refine ⟨0, ⟨fun _ ↦ le_rfl, by simp⟩, rfl, funext fun j ↦ ?_⟩
          simp only [j.2, ite_false, id_eq, ← h0, zero_smul, Pi.zero_apply]
          exact le_antisymm ((Finset.single_le_sum (fun k _ ↦ hy0 k.1)
            (Finset.mem_univ j)).trans (by linarith)) (hy0 j.1)
        · refine ⟨(1 - y i₀)⁻¹ • (fun j : {i : ι // i ≠ i₀} ↦ y j.1),
            ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hy0 j.1), by
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              rw [inv_mul_le_iff₀ hpos, mul_one]; linarith⟩, rfl,
            funext fun j ↦ by
              simp only [j.2, ite_false, id_eq, Pi.smul_apply, smul_eq_mul]
              rw [mul_inv_cancel_left₀ hpos.ne']⟩
    rw [← hpre, hmp.measure_preimage
        (isCompact_pyramid_pi i₀ 1 hΔ'_comp).isClosed.measurableSet.nullMeasurableSet,
      volume_pyramid_pi i₀ zero_lt_one hΔ'_comp, ih _ hcard', hcard,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp

private lemma measure_biUnion_finset_eq_sum {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) {f : β → Set α}
    (hmeas : ∀ b ∈ s, MeasurableSet (f b))
    (hinter : ∀ b₁ ∈ s, ∀ b₂ ∈ s, b₁ ≠ b₂ → μ (f b₁ ∩ f b₂) = 0) :
    μ (⋃ b ∈ s, f b) = ∑ b ∈ s, μ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hm_s : MeasurableSet (⋃ b ∈ s, f b) :=
      Finset.measurableSet_biUnion s fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
    have h0 : μ (f a ∩ ⋃ b ∈ s, f b) = 0 := by
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff s.countable_toSet).mpr fun b hb ↦ hinter a
        (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have hadd := measure_union_add_inter (μ := μ) (s := f a) (t := ⋃ b ∈ s, f b) hm_s
    rw [h0, add_zero] at hadd
    rw [hadd, ih (fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb))
      (fun b₁ hb₁ b₂ hb₂ hne ↦
        hinter b₁ (Finset.mem_insert_of_mem hb₁) b₂ (Finset.mem_insert_of_mem hb₂) hne)]

end MeasureHelpers

/-- Normalization check: the unimodular dual-lattice simplex of a cone `σ` has normalized volume
`1`. -/
theorem coneNormVol_unitSimplex (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones) :
    F.coneNormVol σ (convexHull ℝ (insert (0 : N) (Set.range (F.dualBasis hσ)))) = 1 := by
  rw [coneNormVol, LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
  have hcomp : F.coneCoord σ ∘ F.dualBasis hσ = fun v : ↥σ ↦ Pi.single v (1 : ℝ) :=
    funext fun v ↦ F.coneCoord_dualBasis hσ v
  rw [hcomp, convexHull_stdSimplex_eq ↥σ, MeasureTheory.measureReal_def,
    volume_stdSimplex_pi σ.card ↥σ (Fintype.card_coe σ),
    ENNReal.toReal_ofReal (by positivity)]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero σ.card))

/-- The Chow divisor class `D(a) = ∑ v, a v • x_v` in `F.fan.ChowRing`. -/
noncomputable def divisorClass (F : RealizedFan V N) (a : V → ℝ) : F.fan.ChowRing :=
  ∑ v : V, a v • F.fan.rayClass v

lemma divisorClass_mem_piece_one (F : RealizedFan V N) (a : V → ℝ) :
    F.divisorClass a ∈ F.fan.piece 1 :=
  Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (F.fan.rayClass_mem_one v)

lemma divisorClass_pow_mem_piece (F : RealizedFan V N) (a : V → ℝ) (k : ℕ) :
    (F.divisorClass a) ^ k ∈ F.fan.piece k := by
  induction k with
  | zero => simpa using (SetLike.GradedOne.one_mem : (1 : F.fan.ChowRing) ∈ F.fan.piece 0)
  | succ k ih =>
    rw [pow_succ']
    simpa [add_comm] using SetLike.GradedMul.mul_mem (F.divisorClass_mem_piece_one a) ih

/-! ### 3. Face Points, Star Realizations, and Star Pullbacks -/

/-- The unique point in `coneSpan σ` where all bounding hyperplanes `⟪p, ray v⟫ = a v` (`v ∈ σ`)
intersect. -/
noncomputable def facePoint (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    (a : V → ℝ) : N :=
  ((F.coneCoordEquiv hσ).symm (fun v : ↥σ ↦ a v.1) : N)

lemma facePoint_mem_coneSpan (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    (a : V → ℝ) : F.facePoint hσ a ∈ F.coneSpan σ :=
  ((F.coneCoordEquiv hσ).symm (fun v : ↥σ ↦ a v.1)).2

@[simp] lemma inner_facePoint_ray (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    (a : V → ℝ) {v : V} (hv : v ∈ σ) : ⟪F.facePoint hσ a, F.ray v⟫ = a v :=
  congrFun ((F.coneCoordEquiv hσ).apply_symm_apply (fun w : ↥σ ↦ a w.1)) ⟨v, hv⟩

lemma eq_facePoint_of_mem_coneSpan (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    {a : V → ℝ} {m : N} (hm : m ∈ F.coneSpan σ) (hEq : ∀ v ∈ σ, ⟪m, F.ray v⟫ = a v) :
    m = F.facePoint hσ a :=
  congrArg Subtype.val
    ((F.coneCoordEquiv hσ).eq_symm_apply (y := ⟨m, hm⟩).mpr (funext fun v ↦ hEq v.1 v.2))

@[simp] lemma facePoint_empty (F : RealizedFan V N) (a : V → ℝ) :
    F.facePoint F.fan.empty_mem a = 0 :=
  (F.eq_facePoint_of_mem_coneSpan F.fan.empty_mem (Submodule.zero_mem _)
    (fun _ hv ↦ absurd hv (Finset.notMem_empty _))).symm

lemma facePoint_singleton (F : RealizedFan V N) (v : V) (a : V → ℝ) :
    F.facePoint (F.fan.singleton_mem v) a = (a v / ‖F.ray v‖ ^ 2) • F.ray v := by
  symm
  refine F.eq_facePoint_of_mem_coneSpan (F.fan.singleton_mem v)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, Finset.mem_singleton_self v⟩, rfl⟩))
    fun w hw ↦ ?_
  rw [Finset.mem_singleton.mp hw, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (F.norm_ray_sq_pos v).ne']

lemma isPseudoCubical_iff_facePoint_mem_coneOf (F : RealizedFan V N) (a : V → ℝ) :
    F.IsPseudoCubical a ↔
      ∀ (σ : Finset V) (hσ : σ ∈ F.fan.cones), F.facePoint hσ a ∈ F.coneOf σ :=
  ⟨fun hpc σ hσ ↦ let ⟨_, hm, hEq⟩ := hpc σ hσ
    F.eq_facePoint_of_mem_coneSpan hσ (F.coneOf_subset_coneSpan σ hm) hEq ▸ hm,
   fun h σ hσ ↦ ⟨F.facePoint hσ a, h σ hσ, fun _ hv ↦ F.inner_facePoint_ray hσ a hv⟩⟩

lemma isCubical_iff_facePoint_mem_coneInterior (F : RealizedFan V N) (a : V → ℝ) :
    F.IsCubical a ↔
      ∀ (σ : Finset V) (hσ : σ ∈ F.fan.cones), F.facePoint hσ a ∈ F.coneInterior σ :=
  ⟨fun hc σ hσ ↦ let ⟨_, hm, hEq⟩ := hc σ hσ
    F.eq_facePoint_of_mem_coneSpan hσ
      (F.coneOf_subset_coneSpan σ (F.coneInterior_subset_coneOf σ hm)) hEq ▸ hm,
   fun h σ hσ ↦ ⟨F.facePoint hσ a, h σ hσ, fun _ hv ↦ F.inner_facePoint_ray hσ a hv⟩⟩

/-- For a pseudo-cubical divisor, every subface point `facePoint hτ a` (`τ ⊆ σ`) lies in
`conePolytope σ a`. -/
lemma facePoint_mem_conePolytope_of_subset {F : RealizedFan V N} {a : V → ℝ}
    (hpc : F.IsPseudoCubical a) {σ τ : Finset V} (hσ : σ ∈ F.fan.cones) (hτσ : τ ⊆ σ) :
    F.facePoint (F.fan.down_closed hσ hτσ) a ∈ F.conePolytope σ a := by
  have hτ : τ ∈ F.fan.cones := F.fan.down_closed hσ hτσ
  refine ⟨F.coneOf_mono hτσ ((F.isPseudoCubical_iff_facePoint_mem_coneOf a).mp hpc τ hτ),
    fun v hvσ ↦ ?_⟩
  by_cases hvτ : v ∈ τ
  · rw [F.inner_facePoint_ray hτ a hvτ]
  · have hτ₁ : insert v τ ∈ F.fan.cones :=
      F.fan.down_closed hσ (Finset.insert_subset_iff.mpr ⟨hvσ, hτσ⟩)
    obtain ⟨c, hc, hEq⟩ := (F.isPseudoCubical_iff_facePoint_mem_coneOf a).mp hpc (insert v τ) hτ₁
    let v' : ↥(insert v τ) := ⟨v, Finset.mem_insert_self v τ⟩
    let q : N := F.facePoint hτ₁ a - F.facePoint hτ a
    have hq_orth : q ∈ (F.coneSpan τ)ᗮ :=
      (Submodule.mem_orthogonal' (F.coneSpan τ) q).mpr fun u hu ↦
        Submodule.span_induction (s := Set.range fun w : ↥τ ↦ F.ray w.1)
          (p := fun y _ ↦ ⟪q, y⟫ = 0)
          (fun _ ⟨w, hEqw⟩ ↦ by
            rw [← hEqw]; dsimp only
            rw [inner_sub_left, F.inner_facePoint_ray hτ₁ a (Finset.mem_insert_of_mem w.2),
              F.inner_facePoint_ray hτ a w.2, sub_self]) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
          (fun s _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hu
    have hq_sub : q - c v' • F.ray v ∈ F.coneSpan τ := by
      have hp₁ : F.facePoint hτ₁ a = c v' • F.ray v + ∑ w ∈ Finset.univ.erase v', c w • F.ray w.1 :=
        hEq.trans (Finset.add_sum_erase _ _ (Finset.mem_univ v')).symm
      rw [show q - c v' • F.ray v = (∑ w ∈ Finset.univ.erase v', c w • F.ray w.1) -
        F.facePoint hτ a by simp only [q, hp₁]; abel]
      exact Submodule.sub_mem _ (Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨w.1, (Finset.mem_insert.mp w.2).resolve_left fun h ↦
          (Finset.mem_erase.mp hw).1 (Subtype.ext h)⟩, rfl⟩)) (F.facePoint_mem_coneSpan hτ a)
    have hcv_mul : c v' * ⟪q, F.ray v⟫ = ⟪q, q⟫ := by
      have h0 : ⟪q, q - c v' • F.ray v⟫ = 0 :=
        (Submodule.mem_orthogonal' (F.coneSpan τ) q).mp hq_orth _ hq_sub
      rw [inner_sub_right, real_inner_smul_right] at h0; linarith
    have hq_nn : 0 ≤ ⟪q, F.ray v⟫ := by
      rcases (hc v').eq_or_lt with h0 | hpos
      · have hq0 : q = 0 := inner_self_eq_zero.mp (by rw [← hcv_mul, ← h0, zero_mul])
        rw [hq0, inner_zero_left]
      · nlinarith [real_inner_self_nonneg (x := q)]
    have hval : ⟪q, F.ray v⟫ = a v - ⟪F.facePoint hτ a, F.ray v⟫ := by
      rw [inner_sub_left, F.inner_facePoint_ray hτ₁ a (Finset.mem_insert_self v τ)]
    linarith

/-- Orthogonal projection of `N` onto `(span {ray v})ᗮ`. -/
noncomputable def starProj (F : RealizedFan V N) (v : V) :
    N →ₗ[ℝ] (Submodule.span ℝ {F.ray v})ᗮ where
  toFun m := ⟨m - (⟪m, F.ray v⟫ / ‖F.ray v‖ ^ 2) • F.ray v,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (F.norm_ray_sq_pos v).ne', sub_self])⟩
  map_add' _ _ := by ext; simp [inner_add_left, add_div, add_smul]; abel
  map_smul' _ _ := by
    ext; simp only [RingHom.id_apply, SetLike.val_smul, real_inner_smul_left, mul_div_assoc,
      smul_sub, smul_smul]

@[simp] lemma starProj_coe (F : RealizedFan V N) (v : V) (m : N) :
    (F.starProj v m : N) = m - (⟪m, F.ray v⟫ / ‖F.ray v‖ ^ 2) • F.ray v := rfl

@[simp] lemma starProj_ray_self (F : RealizedFan V N) (v : V) : F.starProj v (F.ray v) = 0 := by
  ext; simp [div_self (F.norm_ray_sq_pos v).ne']

lemma inner_starProj_right (F : RealizedFan V N) (v : V)
    (x : (Submodule.span ℝ {F.ray v})ᗮ) (m : N) :
    ⟪x, F.starProj v m⟫ = ⟪(x : N), m⟫ := by
  change ⟪(x : N), (F.starProj v m : N)⟫ = ⟪(x : N), m⟫
  rw [starProj_coe, inner_sub_right, real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2, mul_zero, sub_zero]

lemma inner_starProj_starProj (F : RealizedFan V N) (v : V) (m n : N) :
    ⟪F.starProj v m, F.starProj v n⟫ =
      ⟪m, n⟫ - (⟪m, F.ray v⟫ * ⟪n, F.ray v⟫) / ‖F.ray v‖ ^ 2 := by
  rw [F.inner_starProj_right v, starProj_coe, inner_sub_left, real_inner_smul_left,
    real_inner_comm (F.ray v) n]; ring

private lemma sum_erase_starLift {M : Type*} [AddCommMonoid M] (F : RealizedFan V N) (v : V)
    (τ : Finset (F.fan.StarVert v)) (f : ↥(insert v (F.fan.starLift v τ)) → M) :
    ∑ x ∈ Finset.univ.erase (⟨v, Finset.mem_insert_self v _⟩ : ↥(insert v (F.fan.starLift v τ))),
        f x =
      ∑ w : ↥τ, f ⟨w.1.1, Finset.mem_insert_of_mem
        ((F.fan.mem_starLift_iff v τ w.1.1).mpr ⟨w.1, w.2, rfl⟩)⟩ := by
  let σ := insert v (F.fan.starLift v τ)
  refine (Finset.sum_nbij
    (fun w : ↥τ ↦ (⟨w.1.1, Finset.mem_insert_of_mem
      ((F.fan.mem_starLift_iff v τ w.1.1).mpr ⟨w.1, w.2, rfl⟩)⟩ : ↥σ))
    (fun w _ ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ w.1.2.1 (congrArg (Subtype.val : ↥σ → V) h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥σ → V) h)))
    (fun x hx ↦ by
      obtain ⟨w, hwτ, hwx⟩ := (F.fan.mem_starLift_iff v τ x.1).mp
        ((Finset.mem_insert.mp x.2).resolve_left fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h))
      exact ⟨⟨w, hwτ⟩, Finset.mem_univ _, Subtype.ext hwx⟩)
    (fun _ _ ↦ rfl)).symm

/-- The star realization of `F` at a ray `v : V`, living in `(span {ray v})ᗮ`. -/
noncomputable def starRealized (F : RealizedFan V N) (v : V) :
    RealizedFan (F.fan.StarVert v) (Submodule.span ℝ {F.ray v})ᗮ where
  fan := F.fan.star v
  ray w := F.starProj v (F.ray w.1)
  cone_linIndep τ hτ := by
    have hσ : insert v (F.fan.starLift v τ) ∈ F.fan.cones := (F.fan.mem_star_cones_iff v).mp hτ
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval : (∑ w : ↥τ, c w • (F.starProj v (F.ray w.1.1) : N)) = 0 := by
      simpa using congrArg Subtype.val hc
    simp only [starProj_coe, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul] at hval
    let σ := insert v (F.fan.starLift v τ)
    let c' : ↥σ → ℝ := fun x ↦
      if x.1 = v then -(∑ w : ↥τ, c w * (⟪F.ray w.1.1, F.ray v⟫ / ‖F.ray v‖ ^ 2))
      else if hmem : ∃ w : ↥τ, w.1.1 = x.1 then c hmem.choose else 0
    have hsum_eq : ∑ x : ↥σ, c' x • F.ray x.1 = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v, Finset.mem_insert_self v _⟩ : ↥σ)),
        F.sum_erase_starLift v τ]
      have hrest : ∑ w : ↥τ, c' ⟨w.1.1, Finset.mem_insert_of_mem
          ((F.fan.mem_starLift_iff v τ w.1.1).mpr ⟨w.1, w.2, rfl⟩)⟩ • F.ray w.1.1 =
          ∑ w : ↥τ, c w • F.ray w.1.1 := Finset.sum_congr rfl fun w _ ↦ by
        have hex : ∃ u : ↥τ, u.1.1 = w.1.1 := ⟨w, rfl⟩
        have hch : hex.choose = w := Subtype.ext (Subtype.ext hex.choose_spec)
        simp only [c', w.1.2.1, ↓reduceIte, hex, ↓reduceDIte, hch]
      rw [hrest, show c' ⟨v, Finset.mem_insert_self v _⟩ • F.ray v =
          -(∑ w : ↥τ, c w * (⟪F.ray w.1.1, F.ray v⟫ / ‖F.ray v‖ ^ 2)) • F.ray v by simp [c'],
        add_comm, neg_smul, ← sub_eq_add_neg]
      exact hval
    have hc'0 := Fintype.linearIndependent_iff.mp (F.cone_linIndep σ hσ) c' hsum_eq
    intro w
    have hex : ∃ u : ↥τ, u.1.1 = w.1.1 := ⟨w, rfl⟩
    have hch : hex.choose = w := Subtype.ext (Subtype.ext hex.choose_spec)
    have h0 := hc'0 ⟨w.1.1, Finset.mem_insert_of_mem
      ((F.fan.mem_starLift_iff v τ w.1.1).mpr ⟨w.1, w.2, rfl⟩)⟩
    simp only [c', w.1.2.1, ↓reduceIte, hex, ↓reduceDIte, hch] at h0
    exact h0
  linForms_eq := by
    ext g; rw [F.fan.mem_star_linForms_iff v, LinearMap.mem_range]; constructor
    · rintro ⟨f, hf, hfv, hgf⟩
      obtain ⟨m, hm⟩ := (F.mem_linForms_iff).mp hf
      have hm_orth : m ∈ (Submodule.span ℝ {F.ray v})ᗮ :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rw [hm v, hfv])
      refine ⟨⟨m, hm_orth⟩, funext fun w ↦ ?_⟩
      change ⟪(⟨m, hm_orth⟩ : (Submodule.span ℝ {F.ray v})ᗮ), F.starProj v (F.ray w.1)⟫ = g w
      rw [F.inner_starProj_right v, hm w.1, ← hgf w]
    · rintro ⟨x, rfl⟩
      exact ⟨fun u ↦ ⟪(x : N), F.ray u⟫, (F.mem_linForms_iff).mpr ⟨x.1, fun _ ↦ rfl⟩,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2,
        fun w ↦ F.inner_starProj_right v x (F.ray w.1)⟩

/-- The shifted divisor coefficients on `F.starRealized v` induced by `a : V → ℝ`. -/
noncomputable def starDivisor (F : RealizedFan V N) (v : V) (a : V → ℝ)
    (w : F.fan.StarVert v) : ℝ :=
  a w.1 - (⟪F.ray w.1, F.ray v⟫ / ‖F.ray v‖ ^ 2) * a v

/-- Star pullback of `F.divisorClass a` equals the divisor class of `F.starDivisor v a` on
`F.starRealized v`. -/
theorem starPull_divisorClass (F : RealizedFan V N) (v : V) (a : V → ℝ) :
    F.fan.starPull v (F.divisorClass a) = (F.starRealized v).divisorClass (F.starDivisor v a) := by
  let fv : V → ℝ := fun x ↦ ⟪(‖F.ray v‖ ^ 2)⁻¹ • F.ray v, F.ray x⟫
  have hfv : fv ∈ F.fan.linForms :=
    (F.mem_linForms_iff).mpr ⟨(‖F.ray v‖ ^ 2)⁻¹ • F.ray v, fun _ ↦ rfl⟩
  have hfv1 : fv v = 1 := by
    simp only [fv, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (F.norm_ray_sq_pos v).ne'
  let b : V → ℝ := fun x ↦ if x = v then 0 else a x
  have hsplit : F.divisorClass a = a v • F.fan.rayClass v + ∑ x : V, b x • F.fan.rayClass x := by
    rw [divisorClass, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun x ↦ b x • F.fan.rayClass x)
        (a := v) (Finset.mem_univ v)]
    simp only [b, ite_true, zero_smul, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx])
  rw [hsplit, map_add, map_smul, F.fan.starPull_rayClass_self_eq v hfv hfv1,
    F.fan.starPull_sum_smul_rayClass_of_zero v b (by simp [b]),
    smul_neg, Finset.smul_sum, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hfv_w : fv w.1 = ⟪F.ray w.1, F.ray v⟫ / ‖F.ray v‖ ^ 2 := by
    simp only [fv, real_inner_smul_left, real_inner_comm (F.ray v) (F.ray w.1), div_eq_inv_mul]
  simp only [b, w.2.1, ite_false, starRealized, starDivisor, hfv_w, smul_smul]
  change a w.1 • (F.fan.star v).rayClass w -
      (a v * (⟪F.ray w.1, F.ray v⟫ / ‖F.ray v‖ ^ 2)) • (F.fan.star v).rayClass w =
    (a w.1 - (⟪F.ray w.1, F.ray v⟫ / ‖F.ray v‖ ^ 2) * a v) • (F.fan.star v).rayClass w
  rw [sub_smul, mul_comm (a v)]

/-- Projecting a point in `coneOf (insert v (starLift v τ))` lands in the star cone `coneOf τ`. -/
lemma starProj_mem_coneOf (F : RealizedFan V N) (v : V) (τ : Finset (F.fan.StarVert v))
    {m : N} (hm : m ∈ F.coneOf (insert v (F.fan.starLift v τ))) :
    F.starProj v m ∈ (F.starRealized v).coneOf τ := by
  obtain ⟨c, hc, rfl⟩ := hm
  refine ⟨fun w : ↥τ ↦ c ⟨w.1.1, Finset.mem_insert_of_mem
      ((F.fan.mem_starLift_iff v τ w.1.1).mpr ⟨w.1, w.2, rfl⟩)⟩, fun w ↦ hc _, ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _
      (Finset.mem_univ (⟨v, Finset.mem_insert_self v _⟩ : ↥(insert v (F.fan.starLift v τ)))),
    map_smul, F.starProj_ray_self, smul_zero, zero_add, F.sum_erase_starLift v τ]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [map_smul]; rfl

/-- Projecting the face point of `insert v (starLift v τ)` gives the star face point of `τ`. -/
lemma starProj_facePoint (F : RealizedFan V N) (v : V) {τ : Finset (F.fan.StarVert v)}
    (hτ : τ ∈ (F.fan.star v).cones) (a : V → ℝ) :
    F.starProj v (F.facePoint ((F.fan.mem_star_cones_iff v).mp hτ) a) =
      (F.starRealized v).facePoint hτ (F.starDivisor v a) := by
  have hσ : insert v (F.fan.starLift v τ) ∈ F.fan.cones := (F.fan.mem_star_cones_iff v).mp hτ
  have hm : F.starProj v (F.facePoint hσ a) ∈ (F.starRealized v).coneSpan τ :=
    Submodule.span_induction
      (s := Set.range fun x : ↥(insert v (F.fan.starLift v τ)) ↦ F.ray x.1)
      (p := fun y _ ↦ F.starProj v y ∈ (F.starRealized v).coneSpan τ)
      (fun _ ⟨x, hEq⟩ ↦ by
        rw [← hEq]; dsimp only
        rcases Finset.mem_insert.mp x.2 with hxv | hx'
        · rw [hxv, F.starProj_ray_self]; exact Submodule.zero_mem _
        · obtain ⟨w, hwτ, hwx⟩ := (F.fan.mem_starLift_iff v τ x.1).mp hx'
          exact hwx ▸ Submodule.subset_span ⟨⟨w, hwτ⟩, rfl⟩)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha)
      (F.facePoint_mem_coneSpan hσ a)
  refine (F.starRealized v).eq_facePoint_of_mem_coneSpan hτ hm fun w hw ↦ ?_
  change ⟪F.starProj v (F.facePoint hσ a), F.starProj v (F.ray w.1)⟫ = F.starDivisor v a w
  rw [F.inner_starProj_starProj v,
    F.inner_facePoint_ray hσ a (Finset.mem_insert_of_mem
      ((F.fan.mem_starLift_iff v τ w.1).mpr ⟨w, hw, rfl⟩)),
    F.inner_facePoint_ray hσ a (Finset.mem_insert_self v _), starDivisor]; ring

/-- Pseudo-cubicality is preserved under passing to the star of any ray. -/
theorem isPseudoCubical_star {F : RealizedFan V N} {a : V → ℝ}
    (hpc : F.IsPseudoCubical a) (v : V) :
    (F.starRealized v).IsPseudoCubical (F.starDivisor v a) := by
  rw [isPseudoCubical_iff_facePoint_mem_coneOf]
  intro τ hτ
  rw [← F.starProj_facePoint v hτ a]
  exact F.starProj_mem_coneOf v τ
    ((F.isPseudoCubical_iff_facePoint_mem_coneOf a).mp hpc _ ((F.fan.mem_star_cones_iff v).mp hτ))

/-- The star cone `σ / v` of star vertices lying in `σ`. -/
def eraseStar (F : RealizedFan V N) (σ : Finset V) (v : V) : Finset (F.fan.StarVert v) :=
  Finset.univ.filter fun w : F.fan.StarVert v ↦ w.1 ∈ σ

@[simp] lemma mem_eraseStar_iff (F : RealizedFan V N) (σ : Finset V) (v : V)
    (w : F.fan.StarVert v) : w ∈ F.eraseStar σ v ↔ w.1 ∈ σ := by simp [eraseStar]

lemma starLift_eraseStar (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    {v : V} (hv : v ∈ σ) : F.fan.starLift v (F.eraseStar σ v) = σ.erase v := by
  ext x; simp only [SimplicialFan.mem_starLift_iff, mem_eraseStar_iff, Finset.mem_erase]
  exact ⟨fun ⟨w, hwσ, hEq⟩ ↦ hEq ▸ ⟨w.2.1, hwσ⟩, fun ⟨hxv, hxσ⟩ ↦
    ⟨⟨x, hxv, F.fan.down_closed hσ fun z hz ↦
      (Finset.mem_insert.mp hz).elim (· ▸ hv) (fun h ↦ Finset.mem_singleton.mp h ▸ hxσ)⟩,
      hxσ, rfl⟩⟩

lemma insert_starLift_eraseStar (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    {v : V} (hv : v ∈ σ) : insert v (F.fan.starLift v (F.eraseStar σ v)) = σ := by
  rw [F.starLift_eraseStar hσ hv, Finset.insert_erase hv]

lemma eraseStar_mem_star_cones (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    {v : V} (hv : v ∈ σ) : F.eraseStar σ v ∈ (F.fan.star v).cones := by
  rw [F.fan.mem_star_cones_iff, F.insert_starLift_eraseStar hσ hv]; exact hσ

lemma card_eraseStar (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones)
    {v : V} (hv : v ∈ σ) : (F.eraseStar σ v).card = σ.card - 1 := by
  rw [← F.fan.card_starLift v, F.starLift_eraseStar hσ hv, Finset.card_erase_of_mem hv]

@[simp] lemma eraseStar_insert_starLift (F : RealizedFan V N) (v : V)
    (τ : Finset (F.fan.StarVert v)) : F.eraseStar (insert v (F.fan.starLift v τ)) v = τ := by
  ext w; simp only [mem_eraseStar_iff, Finset.mem_insert, SimplicialFan.mem_starLift_iff, w.2.1,
    false_or]
  exact ⟨fun ⟨u, hu, hEq⟩ ↦ Subtype.ext hEq ▸ hu, fun hw ↦ ⟨w, hw, rfl⟩⟩

end Basic

/-! ### 4. Convex Hull of Face Points and Pyramid Volume Recursion -/

section PolytopeRecursion

universe u

private noncomputable def starFacetLift {V : Type} [Fintype V] [DecidableEq V]
    {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (F : RealizedFan V N) (v : V) (a : V → ℝ) :
    (Submodule.span ℝ {F.ray v})ᗮ →ᵃ[ℝ] N :=
  (Submodule.span ℝ {F.ray v})ᗮ.subtype.toAffineMap +
    AffineMap.const ℝ (Submodule.span ℝ {F.ray v})ᗮ ((a v / ‖F.ray v‖ ^ 2) • F.ray v)

private lemma starFacetLift_facePoint {V : Type} [Fintype V] [DecidableEq V]
    {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (F : RealizedFan V N) {v : V} {τ' : Finset (F.fan.StarVert v)}
    (hτ' : τ' ∈ (F.fan.star v).cones) (a : V → ℝ) :
    starFacetLift F v a ((F.starRealized v).facePoint hτ' (F.starDivisor v a)) =
      F.facePoint ((F.fan.mem_star_cones_iff v).mp hτ') a := by
  rw [← F.starProj_facePoint v hτ' a]
  change (F.starProj v _ : N) + (a v / ‖F.ray v‖ ^ 2) • F.ray v = _
  rw [starProj_coe, F.inner_facePoint_ray ((F.fan.mem_star_cones_iff v).mp hτ') a
    (Finset.mem_insert_self v _), sub_add_cancel]

private lemma facet_subset_starFacetLift_image {V : Type} [Fintype V] [DecidableEq V]
    {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones) (v : ↥σ) (a : V → ℝ) :
    {m ∈ F.conePolytope σ a | ⟪m, F.ray v.1⟫ = a v.1} ⊆
      starFacetLift F v.1 a ''
        (F.starRealized v.1).conePolytope (F.eraseStar σ v.1) (F.starDivisor v.1 a) := by
  rintro m ⟨⟨hm_cone, hm_le⟩, hmv⟩
  refine ⟨F.starProj v.1 m, ⟨F.starProj_mem_coneOf v.1 _
      (by rwa [F.insert_starLift_eraseStar hσ v.2]), fun u hu ↦ ?_⟩, ?_⟩
  · change ⟪F.starProj v.1 m, F.starProj v.1 (F.ray u.1)⟫ ≤ F.starDivisor v.1 a u
    rw [F.inner_starProj_starProj v.1, hmv, starDivisor]
    have hle := hm_le u.1 ((F.mem_eraseStar_iff σ v.1 u).mp hu)
    linarith [show (a v.1 * ⟪F.ray u.1, F.ray v.1⟫) / ‖F.ray v.1‖ ^ 2 =
      (⟪F.ray u.1, F.ray v.1⟫ / ‖F.ray v.1‖ ^ 2) * a v.1 by ring]
  · change (F.starProj v.1 m : N) + (a v.1 / ‖F.ray v.1‖ ^ 2) • F.ray v.1 = m
    rw [starProj_coe, hmv, sub_add_cancel]

private lemma exists_pyramid_scale {V : Type} [Fintype V] [DecidableEq V]
    {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    {F : RealizedFan V N} {a : V → ℝ} (hpc : F.IsPseudoCubical a)
    {σ : Finset V} {m : N} (hm : m ∈ F.conePolytope σ a) (hm0 : m ≠ 0) :
    ∃ (v : ↥σ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ x ∈ F.conePolytope σ a, ⟪x, F.ray v.1⟫ = a v.1 ∧ m = t • x := by
  obtain ⟨⟨c, hc, hEq⟩, hle⟩ := hm
  have hex_pos : ∃ w : ↥σ, 0 < ⟪m, F.ray w.1⟫ := by
    by_contra hall; push Not at hall
    have hle0 : ⟪m, m⟫ ≤ 0 := by
      calc ⟪m, m⟫ = ⟪m, ∑ w : ↥σ, c w • F.ray w.1⟫ := congrArg (⟪m, ·⟫) hEq
        _ = ∑ w : ↥σ, c w * ⟪m, F.ray w.1⟫ := by
            rw [inner_sum]; exact Finset.sum_congr rfl fun w _ ↦ real_inner_smul_right _ _ _
        _ ≤ 0 := Finset.sum_nonpos fun w _ ↦ mul_nonpos_of_nonneg_of_nonpos (hc w) (hall w)
    linarith [real_inner_self_pos.mpr hm0]
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image (σ.filter fun w ↦ 0 < ⟪m, F.ray w⟫)
    (fun w ↦ a w / ⟪m, F.ray w⟫) (let ⟨w, hw⟩ := hex_pos; ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw⟩⟩)
  obtain ⟨hvσ, hv_pos⟩ := Finset.mem_filter.mp hvS
  let lam : ℝ := a v / ⟪m, F.ray v⟫
  have hlam_ge1 : 1 ≤ lam := (one_le_div hv_pos).mpr (hle v hvσ)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  refine ⟨⟨v, hvσ⟩, lam⁻¹, ⟨inv_nonneg.mpr hlam_pos.le, inv_le_one_of_one_le₀ hlam_ge1⟩,
    lam • m, ⟨F.smul_mem_coneOf σ hlam_pos.le ⟨c, hc, hEq⟩, fun w hw ↦ ?_⟩,
    by rw [real_inner_smul_left]; exact div_mul_cancel₀ (a v) hv_pos.ne',
    by rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]⟩
  rw [real_inner_smul_left]
  by_cases hwp : 0 < ⟪m, F.ray w⟫
  · exact (le_div_iff₀ hwp).mp (hvmin w (Finset.mem_filter.mpr ⟨hw, hwp⟩))
  · push Not at hwp
    exact (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hwp).trans (nonneg_of_isPseudoCubical hpc w)

private lemma conePolytope_eq_convexHull_aux :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
      (F : RealizedFan V N) (a : V → ℝ), F.IsPseudoCubical a →
      ∀ {σ : Finset V} (hσ : σ ∈ F.fan.cones), σ.card = k →
        F.conePolytope σ a =
          convexHull ℝ {p : N | ∃ (τ : Finset V) (hτ : τ ⊆ σ),
            p = F.facePoint (F.fan.down_closed hσ hτ) a} := by
  intro k
  induction k with
  | zero =>
    intro V _ _ N _ _ _ F a _ σ hσ hcard
    obtain rfl : σ = ∅ := Finset.card_eq_zero.mp hcard
    rw [show {p : N | ∃ (τ : Finset V) (hτ : τ ⊆ ∅),
        p = F.facePoint (F.fan.down_closed hσ hτ) a} = {(0 : N)} by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨τ, hτ, hEq⟩ ↦ by
          obtain rfl := Finset.subset_empty.mp hτ; rw [hEq, facePoint_empty],
        fun h ↦ ⟨∅, Finset.Subset.rfl, by rw [h, facePoint_empty]⟩⟩, convexHull_singleton]
    ext m; simp only [conePolytope, coneOf, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨_, _, hEq⟩, _⟩ ↦ by simpa using hEq,
      fun h ↦ ⟨⟨0, fun _ ↦ le_rfl, by simp [h]⟩, fun _ hv ↦ absurd hv (Finset.notMem_empty _)⟩⟩
  | succ k ih =>
    intro V _ _ N _ _ _ F a hpc σ hσ hcard
    let Vσ : Set N := {p : N | ∃ (τ : Finset V) (hτ : τ ⊆ σ),
      p = F.facePoint (F.fan.down_closed hσ hτ) a}
    refine Set.Subset.antisymm ?_ (convexHull_min (fun _ ⟨τ, hτ, hEq⟩ ↦
      hEq ▸ F.facePoint_mem_conePolytope_of_subset hpc hσ hτ) (F.convex_conePolytope σ a))
    intro m hm
    have h0_mem : (0 : N) ∈ convexHull ℝ Vσ :=
      subset_convexHull ℝ Vσ ⟨∅, Finset.empty_subset σ, (F.facePoint_empty a).symm⟩
    by_cases hm0 : m = 0
    · rwa [hm0]
    · obtain ⟨v, t, ht, x, hxP, hxv, rfl⟩ := exists_pyramid_scale hpc hm hm0
      have hx_lift := facet_subset_starFacetLift_image F hσ v a ⟨hxP, hxv⟩
      rw [ih (F.starRealized v.1) (F.starDivisor v.1 a) (isPseudoCubical_star hpc v.1)
          (F.eraseStar_mem_star_cones hσ v.2) (by rw [F.card_eraseStar hσ v.2, hcard]; omega),
        AffineMap.image_convexHull] at hx_lift
      have hsub : starFacetLift F v.1 a ''
          {q | ∃ (τ' : Finset (F.fan.StarVert v.1)) (hτ' : τ' ⊆ F.eraseStar σ v.1),
            q = (F.starRealized v.1).facePoint
              ((F.fan.star v.1).down_closed (F.eraseStar_mem_star_cones hσ v.2) hτ')
              (F.starDivisor v.1 a)} ⊆ Vσ := by
        rintro _ ⟨q, ⟨τ', hτ', rfl⟩, rfl⟩
        have hτσ : insert v.1 (F.fan.starLift v.1 τ') ⊆ σ :=
          (Finset.insert_subset_insert v.1 (Finset.map_subset_map.mpr hτ')).trans
            (F.insert_starLift_eraseStar hσ v.2).le
        exact ⟨insert v.1 (F.fan.starLift v.1 τ'), hτσ,
          starFacetLift_facePoint F ((F.fan.star v.1).down_closed
            (F.eraseStar_mem_star_cones hσ v.2) hτ') a⟩
      rw [show t • x = (1 - t) • (0 : N) + t • x by simp]
      exact (convex_convexHull ℝ Vσ) h0_mem (convexHull_mono hsub hx_lift)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)

variable {V : Type} [Fintype V] [DecidableEq V]
  {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

/-- For a pseudo-cubical divisor, `conePolytope σ a` is the convex hull of the face points
`facePoint hτ a` over all subfaces `τ ⊆ σ`. -/
theorem conePolytope_eq_convexHull_facePoints {F : RealizedFan V N} {a : V → ℝ}
    (hpc : F.IsPseudoCubical a) {σ : Finset V} (hσ : σ ∈ F.fan.cones) :
    F.conePolytope σ a =
      convexHull ℝ {p : N | ∃ (τ : Finset V) (hτ : τ ⊆ σ),
        p = F.facePoint (F.fan.down_closed hσ hτ) a} :=
  conePolytope_eq_convexHull_aux σ.card F a hpc hσ rfl

/-- For a pseudo-cubical divisor, every normal polytope `conePolytope σ a` is compact. -/
lemma isCompact_conePolytope {F : RealizedFan V N} {a : V → ℝ}
    (hpc : F.IsPseudoCubical a) {σ : Finset V} (hσ : σ ∈ F.fan.cones) :
    IsCompact (F.conePolytope σ a) := by
  rw [F.conePolytope_eq_convexHull_facePoints hpc hσ]
  refine Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((Set.finite_range fun τ : ↥σ.powerset ↦
    F.facePoint (F.fan.down_closed hσ (Finset.mem_powerset.mp τ.2)) a).subset ?_)
  rintro _ ⟨τ, hτ, rfl⟩; exact ⟨⟨τ, Finset.mem_powerset.mpr hτ⟩, rfl⟩

private lemma facet_eq_starFacetLift_image {F : RealizedFan V N} {a : V → ℝ}
    (hpc : F.IsPseudoCubical a) {σ : Finset V} (hσ : σ ∈ F.fan.cones) (v : ↥σ) :
    {m ∈ F.conePolytope σ a | ⟪m, F.ray v.1⟫ = a v.1} =
      starFacetLift F v.1 a ''
        (F.starRealized v.1).conePolytope (F.eraseStar σ v.1) (F.starDivisor v.1 a) := by
  refine Set.Subset.antisymm (facet_subset_starFacetLift_image F hσ v a) ?_
  rw [(F.starRealized v.1).conePolytope_eq_convexHull_facePoints
    (isPseudoCubical_star hpc v.1) (F.eraseStar_mem_star_cones hσ v.2), AffineMap.image_convexHull]
  refine convexHull_min ?_ fun x ⟨hxP, hxv⟩ y ⟨hyP, hyv⟩ s t hs ht hst ↦
    ⟨F.convex_conePolytope σ a hxP hyP hs ht hst, by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxv, hyv, ← add_mul, hst,
        one_mul]⟩
  rintro _ ⟨q, ⟨τ', hτ', rfl⟩, rfl⟩
  have hτσ : insert v.1 (F.fan.starLift v.1 τ') ⊆ σ :=
    (Finset.insert_subset_insert v.1 (Finset.map_subset_map.mpr hτ')).trans
      (F.insert_starLift_eraseStar hσ v.2).le
  rw [starFacetLift_facePoint F ((F.fan.star v.1).down_closed
    (F.eraseStar_mem_star_cones hσ v.2) hτ') a]
  exact ⟨F.facePoint_mem_conePolytope_of_subset hpc hσ hτσ,
    F.inner_facePoint_ray (F.fan.down_closed hσ hτσ) a (Finset.mem_insert_self v.1 _)⟩

private def eraseStarEquiv (F : RealizedFan V N) {σ : Finset V} (hσ : σ ∈ F.fan.cones) (v : ↥σ) :
    {w : ↥σ // w ≠ v} ≃ ↥(F.eraseStar σ v.1) where
  toFun w := ⟨⟨w.1.1, fun h ↦ w.2 (Subtype.ext h), F.fan.down_closed hσ fun _ hz ↦
      (Finset.mem_insert.mp hz).elim (· ▸ v.2) (fun h ↦ Finset.mem_singleton.mp h ▸ w.1.2)⟩,
    (F.mem_eraseStar_iff σ v.1 _).mpr w.1.2⟩
  invFun u := ⟨⟨u.1.1, (F.mem_eraseStar_iff σ v.1 u.1).mp u.2⟩,
    fun h ↦ u.1.2.1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma volume_pyramid_facet_eq {F : RealizedFan V N} {a : V → ℝ}
    (hpc : F.IsPseudoCubical a) {σ : Finset V} (hσ : σ ∈ F.fan.cones) (v : ↥σ) (hav : 0 < a v.1) :
    MeasureTheory.volume
      (F.coneCoord σ '' {m : N | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ x ∈ F.conePolytope σ a, ⟪x, F.ray v.1⟫ = a v.1 ∧ m = t • x}) =
      ENNReal.ofReal (a v.1 / σ.card) *
        MeasureTheory.volume ((F.starRealized v.1).coneCoord (F.eraseStar σ v.1) ''
          (F.starRealized v.1).conePolytope (F.eraseStar σ v.1) (F.starDivisor v.1 a)) := by
  open MeasureTheory in
  let τ := F.eraseStar σ v.1
  let B₀ : Set (↥τ → ℝ) := (F.starRealized v.1).coneCoord τ ''
    (F.starRealized v.1).conePolytope τ (F.starDivisor v.1 a)
  let eidx := F.eraseStarEquiv hσ v
  let cshift : {w : ↥σ // w ≠ v} → ℝ :=
    fun w ↦ (a v.1 / ‖F.ray v.1‖ ^ 2) * ⟪F.ray v.1, F.ray w.1.1⟫
  let reidx : (↥τ → ℝ) ≃ ({w : ↥σ // w ≠ v} → ℝ) := Equiv.piCongrLeft (fun _ ↦ ℝ) eidx.symm
  let B₁ : Set ({w : ↥σ // w ≠ v} → ℝ) := reidx '' B₀
  let B : Set ({w : ↥σ // w ≠ v} → ℝ) := (fun z ↦ cshift + z) '' B₁
  have hreidx : ∀ (f : ↥τ → ℝ) (w : {w : ↥σ // w ≠ v}), reidx f w = f (eidx w) :=
    fun f w ↦ by simpa [reidx] using Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) eidx.symm f (eidx w)
  have hB₁_comp : IsCompact B₁ :=
    (((F.starRealized v.1).isCompact_conePolytope (isPseudoCubical_star hpc v.1)
      (F.eraseStar_mem_star_cones hσ v.2)).image
      (LinearMap.continuous_of_finiteDimensional _)).image
      (continuous_pi fun w ↦ by simpa [hreidx] using continuous_apply (eidx w))
  have hB_comp : IsCompact B := hB₁_comp.image (continuous_const.add continuous_id)
  have hcoord : ∀ x : (Submodule.span ℝ {F.ray v.1})ᗮ,
      F.coneCoord σ (starFacetLift F v.1 a x) v = a v.1 ∧
      (fun w : {w : ↥σ // w ≠ v} ↦ F.coneCoord σ (starFacetLift F v.1 a x) w.1) =
        cshift + reidx ((F.starRealized v.1).coneCoord τ x) := fun x ↦ by
    refine ⟨?_, funext fun w ↦ ?_⟩
    · change ⟪(x : N) + (a v.1 / ‖F.ray v.1‖ ^ 2) • F.ray v.1, F.ray v.1⟫ = a v.1
      rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (F.norm_ray_sq_pos v.1).ne']
    · change ⟪(x : N) + (a v.1 / ‖F.ray v.1‖ ^ 2) • F.ray v.1, F.ray w.1.1⟫ = _
      rw [inner_add_left, real_inner_smul_left, Pi.add_apply, hreidx, coneCoord_apply]
      change ⟪(x : N), F.ray w.1.1⟫ + cshift w = cshift w + ⟪x, F.starProj v.1 (F.ray w.1.1)⟫
      rw [F.inner_starProj_right v.1, add_comm]
  have hY_eq : F.coneCoord σ '' {m : N | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ x ∈ F.conePolytope σ a, ⟪x, F.ray v.1⟫ = a v.1 ∧ m = t • x} =
      {y : ↥σ → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ B,
        y v = t * a v.1 ∧ (fun w : {w : ↥σ // w ≠ v} ↦ y w.1) = t • b} := by
    have hFv := facet_eq_starFacetLift_image hpc hσ v
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨_, ⟨t, ht, m, hmP, hmv, rfl⟩, rfl⟩
      obtain ⟨x, hxP, rfl⟩ := (Set.ext_iff.mp hFv m).mp ⟨hmP, hmv⟩
      obtain ⟨h1, h2⟩ := hcoord x
      exact ⟨t, ht, cshift + reidx ((F.starRealized v.1).coneCoord τ x),
        ⟨_, ⟨_, ⟨x, hxP, rfl⟩, rfl⟩, rfl⟩,
        by rw [map_smul, Pi.smul_apply, smul_eq_mul, h1],
        funext fun w ↦ by rw [map_smul, Pi.smul_apply, Pi.smul_apply, ← h2]⟩
    · rintro ⟨t, ht, _, ⟨_, ⟨_, ⟨x, hxP, rfl⟩, rfl⟩, rfl⟩, hy1, hy2⟩
      obtain ⟨h1, h2⟩ := hcoord x
      obtain ⟨hmP, hmv⟩ := (Set.ext_iff.mp hFv _).mpr ⟨x, hxP, rfl⟩
      refine ⟨t • starFacetLift F v.1 a x, ⟨t, ht, _, hmP, hmv, rfl⟩, funext fun w ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [map_smul, Pi.smul_apply, smul_eq_mul, h1, hy1]
      · dsimp only at hy2
        rw [map_smul, Pi.smul_apply, congrFun h2 ⟨w, hwv⟩, ← Pi.smul_apply, ← congrFun hy2 ⟨w, hwv⟩]
  have hvol_B : volume B = volume B₀ := by
    have h1 : volume B = volume B₁ := by
      rw [show B = (fun z ↦ (-cshift) + z) ⁻¹' B₁ by
        ext z; simp only [B, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨u, hu, hEq⟩ ↦ by simpa [← hEq] using hu, fun hz ↦ ⟨(-cshift) + z, hz, by abel⟩⟩]
      exact measure_preimage_add volume (-cshift) B₁
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : {w : ↥σ // w ≠ v} ↦ ℝ) eidx.symm
    rw [h1, ← hmp.map_eq, Measure.map_apply hmp.measurable hB₁_comp.isClosed.measurableSet]
    exact congrArg volume (Set.preimage_image_eq B₀ reidx.injective)
  rw [hY_eq, volume_pyramid_pi v hav hB_comp, Fintype.card_coe, hvol_B]

/-- Pyramid volume recursion: for a pseudo-cubical divisor and any nonempty cone `σ`, the
normalized volume of `conePolytope σ a` equals the weighted sum of normalized volumes of its star
polytopes. -/
theorem coneNormVol_conePolytope_eq_sum_star {F : RealizedFan V N} {a : V → ℝ}
    (hpc : F.IsPseudoCubical a) {σ : Finset V} (hσ : σ ∈ F.fan.cones) (hne : σ.Nonempty) :
    F.coneNormVol σ (F.conePolytope σ a) =
      ∑ v : ↥σ, a v.1 *
        (F.starRealized v.1).coneNormVol (F.eraseStar σ v.1)
          ((F.starRealized v.1).conePolytope (F.eraseStar σ v.1) (F.starDivisor v.1 a)) := by
  open MeasureTheory in
  let Pyr (v : ↥σ) : Set N :=
    {m : N | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ F.conePolytope σ a, ⟪x, F.ray v.1⟫ = a v.1 ∧ m = t • x}
  let Y (v : ↥σ) : Set (↥σ → ℝ) := F.coneCoord σ '' Pyr v
  have hP_eq : F.conePolytope σ a = ⋃ v : ↥σ, Pyr v := by
    ext m; simp only [Set.mem_iUnion]; constructor
    · intro hm
      by_cases hm0 : m = 0
      · obtain ⟨v₀, hv₀⟩ := hne
        exact ⟨⟨v₀, hv₀⟩, 0, ⟨le_rfl, zero_le_one⟩, F.facePoint hσ a,
          F.facePoint_mem_conePolytope_of_subset hpc hσ Finset.Subset.rfl,
          F.inner_facePoint_ray hσ a hv₀, by simp [hm0]⟩
      · exact exists_pyramid_scale hpc hm hm0
    · rintro ⟨v, t, ht, x, hxP, _, rfl⟩
      rw [show t • x = (1 - t) • (0 : N) + t • x by simp]
      exact F.convex_conePolytope σ a
        ⟨F.zero_mem_coneOf σ, fun w _ ↦ by simp [nonneg_of_isPseudoCubical hpc w]⟩
        hxP (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hY_comp : ∀ v : ↥σ, IsCompact (Y v) := fun v ↦ by
    have hFv : IsCompact {m ∈ F.conePolytope σ a | ⟪m, F.ray v.1⟫ = a v.1} := by
      rw [facet_eq_starFacetLift_image hpc hσ v]
      exact ((F.starRealized v.1).isCompact_conePolytope (isPseudoCubical_star hpc v.1)
        (F.eraseStar_mem_star_cones hσ v.2)).image (continuous_subtype_val.add continuous_const)
    have hPyr : Pyr v = (fun p : ℝ × N ↦ p.1 • p.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ {m ∈ F.conePolytope σ a | ⟪m, F.ray v.1⟫ = a v.1}) := by
      ext m; simp only [Pyr, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨t, ht, x, hxP, hxv, hEq⟩ ↦ ⟨t, x, ⟨ht, hxP, hxv⟩, hEq.symm⟩,
        fun ⟨t, x, ⟨ht, hxP, hxv⟩, hEq⟩ ↦ ⟨t, ht, x, hxP, hxv, hEq.symm⟩⟩
    exact (hPyr ▸ (isCompact_Icc.prod hFv).image (continuous_fst.smul continuous_snd)).image
      (LinearMap.continuous_of_finiteDimensional (F.coneCoord σ))
  have hY0 : ∀ v : ↥σ, a v.1 = 0 → volume (Y v) = 0 := fun v hav0 ↦ by
    refine measure_mono_null (t := (LinearMap.ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : ↥σ ↦ ℝ) v) : Set (↥σ → ℝ))) ?_
      (Measure.addHaar_submodule volume _ fun htop ↦ one_ne_zero (α := ℝ) ?_)
    · rintro _ ⟨_, ⟨t, _, x, _, hxv, rfl⟩, rfl⟩
      change F.coneCoord σ (t • x) v = 0
      rw [coneCoord_apply, real_inner_smul_left, hxv, hav0, mul_zero]
    · have hmem : Pi.single v (1 : ℝ) ∈
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ↥σ ↦ ℝ) v) := htop ▸ trivial
      simp at hmem
  have hinter : ∀ v₁ ∈ (Finset.univ : Finset ↥σ), ∀ v₂ ∈ (Finset.univ : Finset ↥σ),
      v₁ ≠ v₂ → volume (Y v₁ ∩ Y v₂) = 0 := by
    intro v₁ _ v₂ _ hne'
    by_cases ha1 : a v₁.1 = 0
    · exact measure_mono_null Set.inter_subset_left (hY0 v₁ ha1)
    · let L : (↥σ → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y ↦ a v₂.1 * y v₁ - a v₁.1 * y v₂
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      refine measure_mono_null (t := (LinearMap.ker L : Set (↥σ → ℝ))) ?_
        (Measure.addHaar_submodule volume _ fun htop ↦ ha1 ?_)
      · rintro y ⟨⟨_, ⟨t₁, ht₁, x₁, ⟨_, hx₁le⟩, hx₁v, rfl⟩, hEq₁⟩,
          ⟨_, ⟨t₂, ht₂, x₂, ⟨_, hx₂le⟩, hx₂v, rfl⟩, hEq₂⟩⟩
        have hy1 : y v₁ = t₁ * a v₁.1 := by rw [← hEq₁, coneCoord_apply, real_inner_smul_left, hx₁v]
        have hy2 : y v₂ = t₂ * a v₂.1 := by rw [← hEq₂, coneCoord_apply, real_inner_smul_left, hx₂v]
        have hy2_le : y v₂ ≤ t₁ * a v₂.1 := by
          rw [← hEq₁, coneCoord_apply, real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (hx₁le v₂.1 v₂.2) ht₁.1
        have hy1_le : y v₁ ≤ t₂ * a v₁.1 := by
          rw [← hEq₂, coneCoord_apply, real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (hx₂le v₁.1 v₁.2) ht₂.1
        change a v₂.1 * y v₁ - a v₁.1 * y v₂ = 0
        nlinarith [nonneg_of_isPseudoCubical hpc v₁.1, nonneg_of_isPseudoCubical hpc v₂.1]
      · have hmem : Pi.single v₂ (1 : ℝ) ∈ LinearMap.ker L := htop ▸ trivial
        have hval : a v₂.1 * (Pi.single v₂ (1 : ℝ) : ↥σ → ℝ) v₁ -
            a v₁.1 * (Pi.single v₂ (1 : ℝ) : ↥σ → ℝ) v₂ = 0 := hmem
        simpa [Pi.single_eq_of_ne hne'] using hval
  have hvol_sum : volume (F.coneCoord σ '' F.conePolytope σ a) = ∑ v : ↥σ, volume (Y v) := by
    rw [hP_eq, Set.image_iUnion, show (⋃ v : ↥σ, Y v) = ⋃ v ∈ (Finset.univ : Finset ↥σ), Y v by
      ext y; simp]
    exact measure_biUnion_finset_eq_sum Finset.univ
      (fun v _ ↦ (hY_comp v).isClosed.measurableSet) hinter
  have hreal_sum : volume.real (F.coneCoord σ '' F.conePolytope σ a) =
      ∑ v : ↥σ, volume.real (Y v) := by
    simp only [MeasureTheory.measureReal_def, hvol_sum]
    exact ENNReal.toReal_sum fun v _ ↦ (hY_comp v).measure_lt_top.ne
  rw [coneNormVol, hreal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases (nonneg_of_isPseudoCubical hpc v.1).eq_or_lt with hav0 | hav
  · rw [← hav0, zero_mul, MeasureTheory.measureReal_def, hY0 v hav0.symm]; simp
  · have hcard_pos : 0 < σ.card := Finset.card_pos.mpr hne
    have hcard_eq : σ.card = (F.eraseStar σ v.1).card + 1 := by
      have := F.card_eraseStar hσ v.2; omega
    have hk : ((F.eraseStar σ v.1).card : ℝ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (F.eraseStar σ v.1).card
    rw [coneNormVol, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      volume_pyramid_facet_eq hpc hσ v hav, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg hav.le (Nat.cast_nonneg _)), hcard_eq,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    let Vstar : ℝ := (MeasureTheory.volume ((F.starRealized v.1).coneCoord (F.eraseStar σ v.1) ''
      (F.starRealized v.1).conePolytope (F.eraseStar σ v.1) (F.starDivisor v.1 a))).toReal
    calc (((F.eraseStar σ v.1).card : ℝ) + 1) * ((F.eraseStar σ v.1).card.factorial : ℝ) *
          (a v.1 / (((F.eraseStar σ v.1).card : ℝ) + 1) * Vstar)
        = (((F.eraseStar σ v.1).card : ℝ) + 1) *
            (a v.1 / (((F.eraseStar σ v.1).card : ℝ) + 1)) *
            (((F.eraseStar σ v.1).card.factorial : ℝ) * Vstar) := by ring
      _ = a v.1 * (((F.eraseStar σ v.1).card.factorial : ℝ) * Vstar) := by
          rw [mul_div_cancel₀ _ hk]

end PolytopeRecursion

/-! ### 5. Nathanson–Ross Theorem 6.3 (`thm:NR23main`) -/

section NathansonRoss

universe u

private theorem nathansonRoss_aux :
    ∀ (d : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
      (F : RealizedFan V N), F.fan.dim = d →
      ∀ (hbal : F.fan.IsBalanced) (a : V → ℝ), F.IsPseudoCubical a →
        F.fan.balancedDeg hbal
          ⟨(F.divisorClass a) ^ F.fan.dim, F.divisorClass_pow_mem_piece a _⟩ =
          F.normalComplexVol a := by
  intro d
  induction d with
  | zero =>
    intro V _ _ N _ _ _ F hd hbal a _
    have hL : (⟨(F.divisorClass a) ^ F.fan.dim, F.divisorClass_pow_mem_piece a _⟩ :
        F.fan.piece F.fan.dim) =
        ⟨F.fan.coneMonomial ∅, (by simp [hd] : (∅ : Finset V).card = F.fan.dim) ▸
          F.fan.coneMonomial_mem_piece ∅⟩ := by ext; simp [hd]
    rw [hL, F.fan.balancedDeg_coneMonomial hbal F.fan.empty_mem (by simp [hd])]
    rw [normalComplexVol, show F.maxCones = {∅} by
      ext σ; simp only [maxCones, Finset.mem_filter, Finset.mem_singleton, hd, Finset.card_eq_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ F.fan.empty_mem, h⟩⟩, Finset.sum_singleton, coneNormVol,
      show F.coneCoord ∅ '' F.conePolytope ∅ a = Set.univ by
        ext y; simp only [Set.mem_image, Set.mem_univ, iff_true]
        exact ⟨0, ⟨F.zero_mem_coneOf ∅, fun _ hv ↦ absurd hv (Finset.notMem_empty _)⟩,
          funext fun v ↦ absurd v.2 (Finset.notMem_empty _)⟩,
      MeasureTheory.measureReal_def]
    symm
    change ((Nat.factorial 0 : ℕ) : ℝ) *
      (MeasureTheory.Measure.pi (fun _ : ↥(∅ : Finset V) ↦
        (MeasureTheory.volume : MeasureTheory.Measure ℝ)) Set.univ).toReal = 1
    rw [MeasureTheory.Measure.pi_univ]; simp
  | succ d ih =>
    intro V _ _ N _ _ _ F hd hbal a hpc
    have hpos : 1 ≤ F.fan.dim := by omega
    have hpiece_eq : (⟨(F.divisorClass a) ^ F.fan.dim, F.divisorClass_pow_mem_piece a _⟩ :
        F.fan.piece F.fan.dim) =
        ∑ v : V, a v • (⟨F.fan.rayClass v * (F.divisorClass a) ^ (F.fan.dim - 1), by
            have hm := SetLike.GradedMul.mul_mem (F.fan.rayClass_mem_one v)
              (F.divisorClass_pow_mem_piece a (F.fan.dim - 1))
            rwa [Nat.add_sub_of_le hpos] at hm⟩ : F.fan.piece F.fan.dim) := by
      ext; simp only [Submodule.coe_sum, SetLike.val_smul]
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ', divisorClass, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ smul_mul_assoc _ _ _
    rw [hpiece_eq, map_sum]
    have hLHS : ∑ v : V, F.fan.balancedDeg hbal
        (a v • ⟨F.fan.rayClass v * (F.divisorClass a) ^ (F.fan.dim - 1), by
          have hm := SetLike.GradedMul.mul_mem (F.fan.rayClass_mem_one v)
            (F.divisorClass_pow_mem_piece a (F.fan.dim - 1))
          rwa [Nat.add_sub_of_le hpos] at hm⟩) =
        ∑ v : V, ∑ τ ∈ (F.starRealized v).maxCones,
          a v * (F.starRealized v).coneNormVol τ
            ((F.starRealized v).conePolytope τ (F.starDivisor v a)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_smul, smul_eq_mul, F.fan.balancedDeg_rayClass_mul hbal v
          ⟨(F.divisorClass a) ^ (F.fan.dim - 1), F.divisorClass_pow_mem_piece a _⟩]
      have hstar_eq : (⟨F.fan.starPull v ((F.divisorClass a) ^ (F.fan.dim - 1)),
          F.fan.starPull_mem_piece v (F.divisorClass_pow_mem_piece a _)⟩ :
          (F.fan.star v).piece (F.fan.star v).dim) =
          ⟨((F.starRealized v).divisorClass (F.starDivisor v a)) ^ (F.fan.star v).dim,
            (F.starRealized v).divisorClass_pow_mem_piece (F.starDivisor v a) _⟩ := by
        apply Subtype.ext
        change F.fan.starPull v ((F.divisorClass a) ^ (F.fan.dim - 1)) = _
        rw [map_pow, F.starPull_divisorClass v a]; rfl
      have hih := ih (F.starRealized v) (by simp [starRealized, hd]) (hbal.star v)
        (F.starDivisor v a) (isPseudoCubical_star hpc v)
      change (F.fan.star v).balancedDeg (hbal.star v)
          ⟨((F.starRealized v).divisorClass (F.starDivisor v a)) ^ (F.fan.star v).dim,
            (F.starRealized v).divisorClass_pow_mem_piece (F.starDivisor v a) _⟩ =
          (F.starRealized v).normalComplexVol (F.starDivisor v a) at hih
      rw [hstar_eq, hih, normalComplexVol, Finset.mul_sum]
    rw [hLHS, normalComplexVol]
    have hRHS : ∑ σ ∈ F.maxCones, F.coneNormVol σ (F.conePolytope σ a) =
        ∑ σ ∈ F.maxCones, ∑ v ∈ σ,
          a v * (F.starRealized v).coneNormVol (F.eraseStar σ v)
            ((F.starRealized v).conePolytope (F.eraseStar σ v) (F.starDivisor v a)) := by
      refine Finset.sum_congr rfl fun σ hσm ↦ ?_
      obtain ⟨hσ, hcard⟩ := Finset.mem_filter.mp hσm
      rw [F.coneNormVol_conePolytope_eq_sum_star hpc hσ (Finset.card_pos.mp (by omega))]
      exact Finset.sum_coe_sort σ fun v ↦
        a v * (F.starRealized v).coneNormVol (F.eraseStar σ v)
          ((F.starRealized v).conePolytope (F.eraseStar σ v) (F.starDivisor v a))
    rw [hRHS, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ v : V, Finset (F.fan.StarVert v) ↦
        (⟨insert p.1 (F.fan.starLift p.1 p.2), p.1⟩ : Σ _ : Finset V, V))
      (fun q : Σ _ : Finset V, V ↦
        (⟨q.2, F.eraseStar q.1 q.2⟩ : Σ v : V, Finset (F.fan.StarVert v)))
      (fun p hp ↦ by
        obtain ⟨hτ, hcard⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
        refine Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨(F.fan.mem_star_cones_iff p.1).mp hτ, ?_⟩,
            Finset.mem_insert_self p.1 _⟩
        rw [Finset.card_insert_of_notMem (F.fan.notMem_starLift p.1 p.2), F.fan.card_starLift,
          hcard]
        change F.fan.dim - 1 + 1 = F.fan.dim; omega)
      (fun q hq ↦ by
        obtain ⟨hσm, hvσ⟩ := Finset.mem_sigma.mp hq
        obtain ⟨hσ, hcard⟩ := Finset.mem_filter.mp hσm
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨F.eraseStar_mem_star_cones hσ hvσ, by rw [F.card_eraseStar hσ hvσ, hcard]; rfl⟩⟩)
      (fun p _ ↦ Sigma.ext rfl (heq_of_eq (F.eraseStar_insert_starLift p.1 p.2)))
      (fun q hq ↦ by
        obtain ⟨hσm, hvσ⟩ := Finset.mem_sigma.mp hq
        exact Sigma.ext (F.insert_starLift_eraseStar (Finset.mem_filter.mp hσm).1 hvσ) HEq.rfl)
      (fun p _ ↦ by simp [F.eraseStar_insert_starLift])

/-- **Nathanson–Ross Theorem 6.3 (`thm:NR23main`)**: for any balanced realized simplicial fan `F`
and any pseudo-cubical divisor `a : V → ℝ`, the balanced degree of `D(a)^d` equals the normalized
volume of the normal complex `C_{Σ,*}(D(a))`. -/
theorem nathansonRoss_degree_eq_normalComplexVol
    {V : Type} [Fintype V] [DecidableEq V]
    {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (F : RealizedFan V N) (hbal : F.fan.IsBalanced)
    (a : V → ℝ) (hpc : F.IsPseudoCubical a) :
    F.fan.balancedDeg hbal
      ⟨(F.divisorClass a) ^ F.fan.dim, F.divisorClass_pow_mem_piece a _⟩ =
      F.normalComplexVol a :=
  nathansonRoss_aux F.fan.dim F rfl hbal a hpc

end NathansonRoss

end RealizedFan

end Papers.arxiv_2311_09314
