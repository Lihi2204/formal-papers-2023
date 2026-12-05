module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finsupp.Antidiagonal
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Polydiscs, Multivariate Holomorphic Algebras, and Taylor Coefficients

This module sets up the polydisc domains $D_{\rho_1,\dots,\rho_N} \subset \mathbb{C}^N$ and
$D_{\rho_0,\rho_1,\dots,\rho_N} \subset \mathbb{C}^{N+1}$, the subalgebra
$\mathcal{O}(U) \subset C(U, \mathbb{C})$ of holomorphic functions on an open set
$U \subseteq \mathbb{C}^N$, and multivariate Taylor coefficients `taylorCoeff` built on
`Complex.holomorphicTaylorCoeff`, yielding the injective `ℂ`-algebra homomorphism
`toMvPowerSeries : HolomorphicPolydisc ρ →ₐ[ℂ] MvPowerSeries (Fin N) ℂ`.

## Main declarations

* `polydisc`, `minRadius`, `uniformPolydisc`, `spacetimePolydisc`: open polydisc domains centered
  at the origin in `Fin N → ℂ` and `Fin (N + 1) → ℂ`.
* `holomorphicFunctionsOn`, `HolomorphicPolydisc`, `HolomorphicOn.of`, `HolomorphicOn.extend`,
  `HolomorphicOn.restrict`: subalgebra of holomorphic functions on an open set `U`.
* `taylorCoeff`, `taylorCoeff_mul`, `norm_taylorCoeff_le`, `exists_cauchy_bound_taylorCoeff`,
  `toMvPowerSeries`, `toMvPowerSeries_injective`: Taylor series theory on polydiscs.

## Source correspondence

In `nonlinear_moment_PDE_V11.tex`:
* Notation (lines 146–153): `polydisc`, `uniformPolydisc`, `holomorphicFunctionsOn`,
  `HolomorphicPolydisc`.
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_01702

/-! ### Polydiscs -/

section Polydiscs

/-- The open polydisc `D_{ρ₁,…,ρ_N} = {z : Fin N → ℂ | ∀ d, ‖z d‖ < ρ d}` centered at `0`. -/
def polydisc {N : ℕ} (ρ : Fin N → ℝ) : Opens (Fin N → ℂ) where
  carrier := {z : Fin N → ℂ | ∀ d, ‖z d‖ < ρ d}
  is_open' := by
    have hEq : {z : Fin N → ℂ | ∀ d, ‖z d‖ < ρ d} =
        Set.univ.pi fun d ↦ ball (0 : ℂ) (ρ d) := by
      ext z
      simp [Set.mem_pi]
    rw [hEq]
    exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball

/-- Definitional unfolding of `polydisc`. -/
theorem polydisc_def {N : ℕ} (ρ : Fin N → ℝ) :
    (polydisc ρ : Set (Fin N → ℂ)) = {z : Fin N → ℂ | ∀ d, ‖z d‖ < ρ d} := by
  rw [polydisc]
  rfl

/-- Membership in `polydisc ρ`. -/
@[simp, grind =]
theorem mem_polydisc_iff {N : ℕ} {ρ : Fin N → ℝ} {z : Fin N → ℂ} :
    z ∈ polydisc ρ ↔ ∀ d, ‖z d‖ < ρ d := by
  rw [polydisc]
  rfl

/-- Product-of-balls representation of `polydisc ρ`. -/
theorem coe_polydisc {N : ℕ} (ρ : Fin N → ℝ) :
    (polydisc ρ : Set (Fin N → ℂ)) = Set.univ.pi fun d ↦ ball (0 : ℂ) (ρ d) := by
  ext z
  simp [Set.mem_pi]

/-- The origin lies in `polydisc ρ` when all radii are positive. -/
theorem zero_mem_polydisc {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) :
    (0 : Fin N → ℂ) ∈ polydisc ρ := by
  simpa using hρ

/-- A polydisc with positive radii is nonempty. -/
theorem nonempty_polydisc {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) :
    (polydisc ρ : Set (Fin N → ℂ)).Nonempty :=
  ⟨0, zero_mem_polydisc hρ⟩

/-- Every open polydisc centered at the origin is a complete Reinhardt domain. -/
theorem isCompleteReinhardt_polydisc {N : ℕ} (ρ : Fin N → ℝ) :
    Complex.IsCompleteReinhardt (polydisc ρ : Set (Fin N → ℂ)) := by
  refine Complex.isCompleteReinhardt_iff.mpr fun {z w} hz hw d ↦ ?_
  exact (hw d).trans_lt (mem_polydisc_iff.mp hz d)

/-- Monotonicity of polydiscs in their radius vector. -/
theorem polydisc_mono {N : ℕ} {ρ₁ ρ₂ : Fin N → ℝ} (h : ∀ d, ρ₁ d ≤ ρ₂ d) :
    polydisc ρ₁ ≤ polydisc ρ₂ :=
  fun _ hz d ↦ (mem_polydisc_iff.mp hz d).trans_le (h d)

/-- Minimal radius `min (ρ₁, …, ρ_N)` of a nonempty coordinate tuple `ρ : Fin N → ℝ`. -/
def minRadius {N : ℕ} [NeZero N] (ρ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty ρ

/-- Definitional unfolding of `minRadius`. -/
theorem minRadius_def {N : ℕ} [NeZero N] (ρ : Fin N → ℝ) :
    minRadius ρ = Finset.univ.inf' Finset.univ_nonempty ρ := by
  rw [minRadius]

/-- The minimal radius is at most every coordinate radius. -/
theorem minRadius_le {N : ℕ} [NeZero N] (ρ : Fin N → ℝ) (d : Fin N) :
    minRadius ρ ≤ ρ d := by
  rw [minRadius_def]
  exact Finset.inf'_le ρ (Finset.mem_univ d)

/-- Characterization of strict lower bounds on `minRadius ρ`. -/
theorem lt_minRadius_iff {N : ℕ} [NeZero N] {r : ℝ} {ρ : Fin N → ℝ} :
    r < minRadius ρ ↔ ∀ d, r < ρ d := by
  rw [minRadius_def]
  simp [Finset.lt_inf'_iff]

/-- Characterization of non-strict lower bounds on `minRadius ρ`. -/
theorem le_minRadius_iff {N : ℕ} [NeZero N] {r : ℝ} {ρ : Fin N → ℝ} :
    r ≤ minRadius ρ ↔ ∀ d, r ≤ ρ d := by
  rw [minRadius_def]
  simp [Finset.le_inf'_iff]

/-- Positivity of `minRadius ρ` when all coordinate radii are positive. -/
theorem minRadius_pos {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) :
    0 < minRadius ρ :=
  lt_minRadius_iff.mpr hρ

/-- The uniform polydisc `D_{r,…,r} ⊂ ℂ^N`. -/
def uniformPolydisc (N : ℕ) (r : ℝ) : Opens (Fin N → ℂ) :=
  polydisc (fun _ ↦ r)

/-- Definitional unfolding of `uniformPolydisc`. -/
theorem uniformPolydisc_def (N : ℕ) (r : ℝ) :
    uniformPolydisc N r = polydisc (fun _ ↦ r) := by
  rw [uniformPolydisc]

/-- Membership in `uniformPolydisc N r`. -/
@[simp, grind =]
theorem mem_uniformPolydisc_iff {N : ℕ} {r : ℝ} {z : Fin N → ℂ} :
    z ∈ uniformPolydisc N r ↔ ∀ d, ‖z d‖ < r := by
  rw [uniformPolydisc_def, mem_polydisc_iff]

/-- Inclusion `D_{r,…,r} ⊆ D_{ρ₁,…,ρ_N}` whenever `r ≤ min_d ρ_d`. -/
theorem uniformPolydisc_le_polydisc {N : ℕ} [NeZero N] {r : ℝ} {ρ : Fin N → ℝ}
    (hr : r ≤ minRadius ρ) :
    uniformPolydisc N r ≤ polydisc ρ := by
  rw [uniformPolydisc_def]
  exact polydisc_mono (le_minRadius_iff.mp hr)

/-- Inclusion of uniform polydiscs when `r₁ ≤ r₂`. -/
theorem uniformPolydisc_mono {N : ℕ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    uniformPolydisc N r₁ ≤ uniformPolydisc N r₂ := by
  rw [uniformPolydisc_def, uniformPolydisc_def]
  exact polydisc_mono fun _ ↦ h

/-- The spacetime polydisc `D_{ρ₀,ρ₁,…,ρ_N} ⊂ ℂ^{N+1}`, with time in coordinate `0`. -/
def spacetimePolydisc {N : ℕ} (ρ₀ : ℝ) (ρ : Fin N → ℝ) : Opens (Fin (N + 1) → ℂ) :=
  polydisc (Fin.cons ρ₀ ρ)

/-- Definitional unfolding of `spacetimePolydisc`. -/
theorem spacetimePolydisc_def {N : ℕ} (ρ₀ : ℝ) (ρ : Fin N → ℝ) :
    spacetimePolydisc ρ₀ ρ = polydisc (Fin.cons ρ₀ ρ) := by
  rw [spacetimePolydisc]

/-- Membership in `spacetimePolydisc ρ₀ ρ` in terms of `z 0` and `Fin.tail z`. -/
@[simp, grind =]
theorem mem_spacetimePolydisc_iff {N : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ} {z : Fin (N + 1) → ℂ} :
    z ∈ spacetimePolydisc ρ₀ ρ ↔ ‖z 0‖ < ρ₀ ∧ Fin.tail z ∈ polydisc ρ := by
  rw [spacetimePolydisc_def, mem_polydisc_iff, mem_polydisc_iff, Fin.forall_fin_succ]
  simp [Fin.tail]

end Polydiscs

/-! ### Algebras of Holomorphic Functions -/

section HolomorphicAlgebra

/-- The complex subalgebra `𝒪(U) ⊂ C(U, ℂ)` of holomorphic functions on an open set
`U ⊆ Fin N → ℂ`. -/
def holomorphicFunctionsOn {N : ℕ} (U : Opens (Fin N → ℂ)) :
    Subalgebra ℂ C(U, ℂ) where
  carrier := {f | ∃ g : (Fin N → ℂ) → ℂ, DifferentiableOn ℂ g U ∧ ∀ z : U, g z = f z}
  zero_mem' := ⟨0, differentiableOn_const _, fun _ ↦ rfl⟩
  one_mem' := ⟨1, differentiableOn_const _, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f h ⟨g, hg, hgf⟩ ⟨k, hk, hkh⟩
    exact ⟨g + k, hg.add hk, fun z ↦ by simp [hgf, hkh]⟩
  mul_mem' := by
    rintro f h ⟨g, hg, hgf⟩ ⟨k, hk, hkh⟩
    exact ⟨g * k, hg.mul hk, fun z ↦ by simp [hgf, hkh]⟩
  algebraMap_mem' c := ⟨fun _ ↦ c, differentiableOn_const _, fun _ ↦ rfl⟩

/-- The algebra `𝒪(D_{ρ₁,…,ρ_N})` of holomorphic functions on `polydisc ρ`. -/
abbrev HolomorphicPolydisc {N : ℕ} (ρ : Fin N → ℝ) : Type _ :=
  holomorphicFunctionsOn (polydisc ρ)

/-- Membership in `holomorphicFunctionsOn U`. -/
theorem mem_holomorphicFunctionsOn_iff {N : ℕ} {U : Opens (Fin N → ℂ)} {f : C(U, ℂ)} :
    f ∈ holomorphicFunctionsOn U ↔
      ∃ g : (Fin N → ℂ) → ℂ, DifferentiableOn ℂ g U ∧ ∀ z : U, g z = f z := by
  rw [holomorphicFunctionsOn]
  rfl

/-- Holomorphy on `U` depends only on the values on `U`. -/
theorem mem_holomorphicFunctionsOn_iff_of_eqOn {N : ℕ} {U : Opens (Fin N → ℂ)} {f : C(U, ℂ)}
    {g : (Fin N → ℂ) → ℂ} (hgf : ∀ z : U, g z = f z) :
    f ∈ holomorphicFunctionsOn U ↔ DifferentiableOn ℂ g U := by
  rw [mem_holomorphicFunctionsOn_iff]
  constructor
  · rintro ⟨k, hk, hkf⟩
    exact hk.congr fun z hz ↦ (hgf ⟨z, hz⟩).trans (hkf ⟨z, hz⟩).symm
  · exact fun hg ↦ ⟨g, hg, hgf⟩

/-- Holomorphy on `U` is equivalent to differentiability of the zero extension. -/
theorem mem_holomorphicFunctionsOn_iff_extend {N : ℕ} {U : Opens (Fin N → ℂ)} {f : C(U, ℂ)} :
    f ∈ holomorphicFunctionsOn U ↔
      DifferentiableOn ℂ (Function.extend Subtype.val f (fun _ ↦ 0)) U :=
  mem_holomorphicFunctionsOn_iff_of_eqOn fun z ↦
    Subtype.val_injective.extend_apply f (fun _ ↦ 0) z

namespace HolomorphicOn

variable {N : ℕ} {U V W : Opens (Fin N → ℂ)}

/-- Extensionality for elements of `holomorphicFunctionsOn U`. -/
theorem ext {f g : holomorphicFunctionsOn U} (h : ∀ z : U, f.val z = g.val z) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- Construct an element of `holomorphicFunctionsOn U` from an ambient holomorphic function. -/
def of (U : Opens (Fin N → ℂ)) (g : (Fin N → ℂ) → ℂ) (hg : DifferentiableOn ℂ g U) :
    holomorphicFunctionsOn U :=
  ⟨⟨fun z ↦ g z, hg.continuousOn.domRestrict⟩,
    mem_holomorphicFunctionsOn_iff.mpr ⟨g, hg, fun _ ↦ rfl⟩⟩

@[simp]
theorem of_apply (g : (Fin N → ℂ) → ℂ) (hg : DifferentiableOn ℂ g U) (z : U) :
    (of U g hg).val z = g z := by
  rw [of]
  rfl

/-- Ambient extension by zero outside `U` for `f : holomorphicFunctionsOn U`. -/
noncomputable def extend (f : holomorphicFunctionsOn U) : (Fin N → ℂ) → ℂ :=
  Function.extend Subtype.val f.val (fun _ ↦ 0)

/-- Definitional unfolding of `HolomorphicOn.extend`. -/
theorem extend_def (f : holomorphicFunctionsOn U) :
    extend f = Function.extend Subtype.val f.val (fun _ ↦ 0) := by
  rw [extend]

@[simp]
theorem extend_apply (f : holomorphicFunctionsOn U) (z : U) : extend f z = f.val z := by
  rw [extend_def]
  exact Subtype.val_injective.extend_apply _ _ _

@[simp]
theorem extend_apply_of_not_mem (f : holomorphicFunctionsOn U) {z : Fin N → ℂ} (hz : z ∉ U) :
    extend f z = 0 := by
  rw [extend_def, Function.extend_apply']
  rintro ⟨w, rfl⟩
  exact hz w.property

theorem differentiableOn_extend (f : holomorphicFunctionsOn U) :
    DifferentiableOn ℂ (extend f) U := by
  rw [extend_def]
  exact mem_holomorphicFunctionsOn_iff_extend.mp f.property

theorem analyticOnNhd_extend {s : Set (Fin N → ℂ)} (hs : s ⊆ U)
    (f : holomorphicFunctionsOn U) :
    AnalyticOnNhd ℂ (extend f) s :=
  ((differentiableOn_extend f).analyticOnNhd_of_finiteDimensional U.isOpen).mono hs

@[simp]
theorem of_extend (f : holomorphicFunctionsOn U) :
    of U (extend f) (differentiableOn_extend f) = f := by
  apply ext
  intro z
  simp

theorem extend_of_mem (g : (Fin N → ℂ) → ℂ) (hg : DifferentiableOn ℂ g U)
    {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (of U g hg) z = g z := by
  simpa using extend_apply (of U g hg) ⟨z, hz⟩

@[simp]
theorem extend_zero (z : Fin N → ℂ) : extend (0 : holomorphicFunctionsOn U) z = 0 := by
  by_cases hz : z ∈ U
  · simpa using extend_apply (0 : holomorphicFunctionsOn U) ⟨z, hz⟩
  · exact extend_apply_of_not_mem _ hz

@[simp]
theorem extend_one {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (1 : holomorphicFunctionsOn U) z = 1 := by
  simpa using extend_apply (1 : holomorphicFunctionsOn U) ⟨z, hz⟩

@[simp]
theorem extend_add (f g : holomorphicFunctionsOn U) {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (f + g) z = extend f z + extend g z := by
  have h1 := extend_apply (f + g) ⟨z, hz⟩
  have h2 := extend_apply f ⟨z, hz⟩
  have h3 := extend_apply g ⟨z, hz⟩
  simpa [Subalgebra.coe_add, ContinuousMap.add_apply] using
    h1.trans (congrArg₂ (· + ·) h2.symm h3.symm)

@[simp]
theorem extend_sub (f g : holomorphicFunctionsOn U) {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (f - g) z = extend f z - extend g z := by
  have h1 := extend_apply (f - g) ⟨z, hz⟩
  have h2 := extend_apply f ⟨z, hz⟩
  have h3 := extend_apply g ⟨z, hz⟩
  simpa [Subalgebra.coe_sub, ContinuousMap.sub_apply] using
    h1.trans (congrArg₂ (· - ·) h2.symm h3.symm)

@[simp]
theorem extend_neg (f : holomorphicFunctionsOn U) {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (-f) z = -extend f z := by
  have h1 := extend_apply (-f) ⟨z, hz⟩
  have h2 := extend_apply f ⟨z, hz⟩
  simpa [Subalgebra.coe_neg, ContinuousMap.neg_apply] using h1.trans (congrArg Neg.neg h2.symm)

@[simp]
theorem extend_mul (f g : holomorphicFunctionsOn U) {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (f * g) z = extend f z * extend g z := by
  have h1 := extend_apply (f * g) ⟨z, hz⟩
  have h2 := extend_apply f ⟨z, hz⟩
  have h3 := extend_apply g ⟨z, hz⟩
  simpa [Subalgebra.coe_mul, ContinuousMap.mul_apply] using
    h1.trans (congrArg₂ (· * ·) h2.symm h3.symm)

@[simp]
theorem extend_smul (c : ℂ) (f : holomorphicFunctionsOn U) {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (c • f) z = c * extend f z := by
  have h1 := extend_apply (c • f) ⟨z, hz⟩
  have h2 := extend_apply f ⟨z, hz⟩
  simpa [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul] using
    h1.trans (congrArg (c * ·) h2.symm)

@[simp]
theorem extend_pow (f : holomorphicFunctionsOn U) (k : ℕ) {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (f ^ k) z = (extend f z) ^ k := by
  have h1 := extend_apply (f ^ k) ⟨z, hz⟩
  have h2 := extend_apply f ⟨z, hz⟩
  simpa [Subalgebra.coe_pow, ContinuousMap.pow_apply] using h1.trans (congrArg (· ^ k) h2.symm)

@[simp]
theorem extend_algebraMap (c : ℂ) {z : Fin N → ℂ} (hz : z ∈ U) :
    extend (algebraMap ℂ (holomorphicFunctionsOn U) c) z = c := by
  simpa using extend_apply (algebraMap ℂ (holomorphicFunctionsOn U) c) ⟨z, hz⟩

theorem eq_of_extend_eqOn {f g : holomorphicFunctionsOn U}
    (h : EqOn (extend f) (extend g) U) : f = g := by
  apply ext
  intro z
  rw [← extend_apply f z, ← extend_apply g z]
  exact h z.property

/-- Restriction along an open inclusion `V ≤ U` as a `ℂ`-algebra homomorphism. -/
noncomputable def restrict (h : V ≤ U) :
    holomorphicFunctionsOn U →ₐ[ℂ] holomorphicFunctionsOn V :=
  ((ContinuousMap.compRightAlgHom ℂ ℂ
    ⟨Set.inclusion h, continuous_inclusion h⟩).comp (holomorphicFunctionsOn U).val).codRestrict
      (holomorphicFunctionsOn V) fun f ↦
        mem_holomorphicFunctionsOn_iff.mpr
          ⟨extend f, (differentiableOn_extend f).mono h, fun z ↦ extend_apply f (Set.inclusion h z)⟩

@[simp]
theorem restrict_apply (h : V ≤ U) (f : holomorphicFunctionsOn U) (z : V) :
    (restrict h f).val z = f.val (Set.inclusion h z) := by
  rw [restrict]
  rfl

@[simp]
theorem restrict_of (h : V ≤ U) (g : (Fin N → ℂ) → ℂ) (hg : DifferentiableOn ℂ g U) :
    restrict h (of U g hg) = of V g (hg.mono h) := by
  apply ext
  intro z
  simp

@[simp]
theorem extend_restrict (h : V ≤ U) (f : holomorphicFunctionsOn U) {z : Fin N → ℂ}
    (hz : z ∈ V) :
    extend (restrict h f) z = extend f z := by
  rw [extend_apply f ⟨z, h hz⟩]
  have hz' := extend_apply (restrict h f) ⟨z, hz⟩
  simpa using hz'

@[simp]
theorem restrict_refl : restrict (le_refl U) = AlgHom.id ℂ (holomorphicFunctionsOn U) := by
  ext f z
  simp

@[simp]
theorem restrict_comp (hVU : V ≤ U) (hWV : W ≤ V) :
    (restrict hWV).comp (restrict hVU) = restrict (hWV.trans hVU) := by
  ext f z
  simp

end HolomorphicOn

end HolomorphicAlgebra

/-! ### Multivariate Taylor Coefficients on Polydiscs -/

section TaylorTheory

/-- The multivariate Taylor coefficient `f_α` at `0` of `f : holomorphicFunctionsOn U`. -/
noncomputable def taylorCoeff {N : ℕ} {U : Opens (Fin N → ℂ)}
    (f : holomorphicFunctionsOn U) (α : Fin N → ℕ) : ℂ :=
  Complex.holomorphicTaylorCoeff (HolomorphicOn.extend f) 0 α

/-- Definitional unfolding of `taylorCoeff`. -/
theorem taylorCoeff_def {N : ℕ} {U : Opens (Fin N → ℂ)} (f : holomorphicFunctionsOn U)
    (α : Fin N → ℕ) :
    taylorCoeff f α = Complex.holomorphicTaylorCoeff (HolomorphicOn.extend f) 0 α := by
  rw [taylorCoeff]

@[simp]
theorem taylorCoeff_zero_fun {N : ℕ} {U : Opens (Fin N → ℂ)} (α : Fin N → ℕ) :
    taylorCoeff (0 : holomorphicFunctionsOn U) α = 0 := by
  rw [taylorCoeff_def]
  have hfun : HolomorphicOn.extend (0 : holomorphicFunctionsOn U) = 0 := by
    ext z
    simp
  rw [hfun]
  simp [Complex.holomorphicTaylorCoeff_def]

@[simp]
theorem taylorCoeff_zero_index {N : ℕ} {U : Opens (Fin N → ℂ)}
    (f : holomorphicFunctionsOn U) :
    taylorCoeff f 0 = HolomorphicOn.extend f 0 := by
  rw [taylorCoeff_def, Complex.holomorphicTaylorCoeff_zero]

/-- Monomial expansion at any point `z ∈ polydisc ρ`. -/
theorem hasSum_taylorCoeff {N : ℕ} {ρ : Fin N → ℝ}
    (f : HolomorphicPolydisc ρ) {z : Fin N → ℂ} (hz : z ∈ polydisc ρ) :
    HasSum (fun α : Fin N → ℕ ↦ (∏ d, z d ^ α d) * taylorCoeff f α)
      (HolomorphicOn.extend f z) := by
  simpa only [taylorCoeff_def, smul_eq_mul] using
    Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (polydisc ρ).isOpen (isCompleteReinhardt_polydisc ρ)
      (HolomorphicOn.differentiableOn_extend f) hz

/-- Uniqueness of the convergent monomial expansion on `polydisc ρ`. -/
theorem eq_taylorCoeff_of_hasSum {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    (f : HolomorphicPolydisc ρ) {c : (Fin N → ℕ) → ℂ}
    (hc : ∀ z ∈ polydisc ρ,
      HasSum (fun α : Fin N → ℕ ↦ (∏ d, z d ^ α d) * c α) (HolomorphicOn.extend f z)) :
    c = taylorCoeff f := by
  have hex := Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
    (nonempty_polydisc hρ) (polydisc ρ).isOpen (isCompleteReinhardt_polydisc ρ)
    (HolomorphicOn.differentiableOn_extend f)
  have h1 : ∀ z ∈ polydisc ρ,
      HasSum (fun α : Fin N → ℕ ↦ (∏ d, z d ^ α d) • taylorCoeff f α)
        (HolomorphicOn.extend f z) := fun z hz ↦ by
    simpa only [smul_eq_mul] using hasSum_taylorCoeff f hz
  have h2 : ∀ z ∈ polydisc ρ,
      HasSum (fun α : Fin N → ℕ ↦ (∏ d, z d ^ α d) • c α)
        (HolomorphicOn.extend f z) := fun z hz ↦ by
    simpa only [smul_eq_mul] using hc z hz
  exact hex.unique h2 h1

/-- Absolute summability of the Taylor series at every point of `polydisc ρ`. -/
theorem summable_norm_taylorCoeff {N : ℕ} {ρ : Fin N → ℝ}
    (f : HolomorphicPolydisc ρ) {z : Fin N → ℂ} (hz : z ∈ polydisc ρ) :
    Summable (fun α : Fin N → ℕ ↦ ‖(∏ d, z d ^ α d) * taylorCoeff f α‖) := by
  have hz' : z ∈ Complex.monomialConvDomain (E := ℂ)
      (Complex.holomorphicTaylorCoeff (HolomorphicOn.extend f) 0) :=
    Complex.logReinhardtHull_subset_monomialConvDomain
      (polydisc ρ).isOpen (isCompleteReinhardt_polydisc ρ)
      (HolomorphicOn.differentiableOn_extend f)
      (Complex.subset_logReinhardtHull (polydisc ρ).isOpen
        (isCompleteReinhardt_polydisc ρ).isReinhardt hz)
  simpa only [taylorCoeff_def, smul_eq_mul] using
    Complex.summable_norm_of_mem_monomialConvDomain hz'

/-- Weighted `L¹`-summability on any strictly smaller radii `0 ≤ r < ρ`. -/
theorem summable_prod_rpow_mul_norm_taylorCoeff {N : ℕ} {ρ r : Fin N → ℝ}
    (hr₀ : ∀ d, 0 ≤ r d) (hrρ : ∀ d, r d < ρ d)
    (f : HolomorphicPolydisc ρ) :
    Summable (fun α : Fin N → ℕ ↦ (∏ d, r d ^ α d) * ‖taylorCoeff f α‖) := by
  let w : Fin N → ℂ := fun d ↦ (r d : ℂ)
  have hw : w ∈ polydisc ρ := by
    intro d
    simpa [w, Complex.norm_real, Real.norm_of_nonneg (hr₀ d)] using hrρ d
  have hs := summable_norm_taylorCoeff f hw
  refine hs.congr fun α ↦ ?_
  simp [w, norm_prod, Real.norm_of_nonneg (hr₀ _)]

/-- Cauchy's inequality for `taylorCoeff` on a closed polydisc `closedBall 0 R ⊆ polydisc ρ`. -/
theorem norm_taylorCoeff_le {N : ℕ} {ρ R : Fin N → ℝ} {M : ℝ}
    (hR : ∀ d, 0 < R d) (hRρ : ∀ d, R d < ρ d) (f : HolomorphicPolydisc ρ)
    (hf : ∀ ζ ∈ Set.univ.pi (fun d ↦ sphere (0 : ℂ) (R d)),
      ‖HolomorphicOn.extend f ζ‖ ≤ M)
    (α : Fin N → ℕ) :
    ‖taylorCoeff f α‖ ≤ M * ∏ d, (R d)⁻¹ ^ α d := by
  have hsub : (Set.univ.pi fun d ↦ closedBall (0 : ℂ) (R d)) ⊆ polydisc ρ := by
    intro ζ hζ d
    exact (mem_closedBall_zero_iff.mp (hζ d trivial)).trans_lt (hRρ d)
  rw [taylorCoeff_def]
  exact Complex.norm_holomorphicTaylorCoeff_le (polydisc ρ).isOpen
    (HolomorphicOn.differentiableOn_extend f) hR hsub hf α

/-- Existence of a Cauchy constant on any sub-polydisc `0 < R d < ρ d`. -/
theorem exists_cauchy_bound_taylorCoeff {N : ℕ} {ρ R : Fin N → ℝ}
    (hR : ∀ d, 0 < R d) (hRρ : ∀ d, R d < ρ d) (f : HolomorphicPolydisc ρ) :
    ∃ M ≥ 0, ∀ α : Fin N → ℕ, ‖taylorCoeff f α‖ ≤ M * ∏ d, (R d)⁻¹ ^ α d := by
  have hsub : (Set.univ.pi fun d ↦ sphere (0 : ℂ) (R d)) ⊆ polydisc ρ := by
    intro ζ hζ d
    exact (mem_sphere_zero_iff_norm.mp (hζ d trivial)).le.trans_lt (hRρ d)
  have hK : IsCompact (Set.univ.pi fun d ↦ sphere (0 : ℂ) (R d)) :=
    isCompact_univ_pi fun d ↦ isCompact_sphere 0 (R d)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((HolomorphicOn.differentiableOn_extend f).continuousOn.mono hsub)
  refine ⟨max M 0, le_max_right _ _, fun α ↦ ?_⟩
  exact norm_taylorCoeff_le hR hRρ f (fun ζ hζ ↦ (hM ζ hζ).trans (le_max_left _ _)) α

/-- Taylor coefficients of `1 : HolomorphicPolydisc ρ`. -/
theorem taylorCoeff_one_fun {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (α : Fin N → ℕ) :
    taylorCoeff (1 : HolomorphicPolydisc ρ) α = if α = 0 then 1 else 0 := by
  have hEq : (fun α : Fin N → ℕ ↦ if α = 0 then (1 : ℂ) else 0) =
      taylorCoeff (1 : HolomorphicPolydisc ρ) := by
    refine eq_taylorCoeff_of_hasSum hρ (1 : HolomorphicPolydisc ρ) fun z hz ↦ ?_
    rw [HolomorphicOn.extend_one hz]
    refine (hasSum_ite_eq (0 : Fin N → ℕ) (1 : ℂ)).congr_fun fun α ↦ ?_
    by_cases hα : α = 0
    · subst hα; simp
    · simp [hα]
  exact (congrFun hEq α).symm

/-- Taylor coefficients preserve scalar multiplication by `c : ℂ`. -/
theorem taylorCoeff_smul {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    (c : ℂ) (f : HolomorphicPolydisc ρ) (α : Fin N → ℕ) :
    taylorCoeff (c • f) α = c * taylorCoeff f α := by
  have hEq : (fun α : Fin N → ℕ ↦ c * taylorCoeff f α) = taylorCoeff (c • f) := by
    refine eq_taylorCoeff_of_hasSum hρ (c • f) fun z hz ↦ ?_
    rw [HolomorphicOn.extend_smul c f hz]
    have hs := (hasSum_taylorCoeff f hz).mul_left c
    refine hs.congr_fun fun α ↦ ?_
    ring
  exact (congrFun hEq α).symm

/-- Taylor coefficients preserve addition. -/
theorem taylorCoeff_add {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    (f g : HolomorphicPolydisc ρ) (α : Fin N → ℕ) :
    taylorCoeff (f + g) α = taylorCoeff f α + taylorCoeff g α := by
  have hEq : (fun α : Fin N → ℕ ↦ taylorCoeff f α + taylorCoeff g α) = taylorCoeff (f + g) := by
    refine eq_taylorCoeff_of_hasSum hρ (f + g) fun z hz ↦ ?_
    rw [HolomorphicOn.extend_add f g hz]
    simpa only [mul_add] using (hasSum_taylorCoeff f hz).add (hasSum_taylorCoeff g hz)
  exact (congrFun hEq α).symm

/-- Taylor coefficients preserve negation. -/
theorem taylorCoeff_neg {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    (f : HolomorphicPolydisc ρ) (α : Fin N → ℕ) :
    taylorCoeff (-f) α = -taylorCoeff f α := by
  simpa using taylorCoeff_smul hρ (-1) f α

/-- Taylor coefficients preserve subtraction. -/
theorem taylorCoeff_sub {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    (f g : HolomorphicPolydisc ρ) (α : Fin N → ℕ) :
    taylorCoeff (f - g) α = taylorCoeff f α - taylorCoeff g α := by
  rw [sub_eq_add_neg, taylorCoeff_add hρ, taylorCoeff_neg hρ, sub_eq_add_neg]

/-- Taylor coefficients of `algebraMap ℂ (HolomorphicPolydisc ρ) c`. -/
theorem taylorCoeff_algebraMap {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    (c : ℂ) (α : Fin N → ℕ) :
    taylorCoeff (algebraMap ℂ (HolomorphicPolydisc ρ) c) α = if α = 0 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, taylorCoeff_smul hρ, taylorCoeff_one_fun hρ]
  split_ifs <;> simp

/-- Taylor coefficients satisfy the Cauchy product formula on `Fin N → ℕ`. -/
theorem taylorCoeff_mul {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    (f g : HolomorphicPolydisc ρ) (α : Fin N → ℕ) :
    taylorCoeff (f * g) α =
      ∑ p ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm α),
        taylorCoeff f p.1 * taylorCoeff g p.2 := by
  classical
  let e := Finsupp.equivFunOnFinite (α := Fin N) (M := ℕ)
  let c : (Fin N → ℕ) → ℂ := fun γ ↦
    ∑ p ∈ Finset.antidiagonal (e.symm γ), taylorCoeff f p.1 * taylorCoeff g p.2
  have hEq : c = taylorCoeff (f * g) := by
    refine eq_taylorCoeff_of_hasSum hρ (f * g) fun z hz ↦ ?_
    rw [HolomorphicOn.extend_mul f g hz]
    let u : (Fin N →₀ ℕ) → ℂ := fun β ↦ (∏ d, z d ^ β d) * taylorCoeff f β
    let v : (Fin N →₀ ℕ) → ℂ := fun γ ↦ (∏ d, z d ^ γ d) * taylorCoeff g γ
    have hu : Summable (fun β : Fin N →₀ ℕ ↦ ‖u β‖) :=
      e.summable_iff.mpr (summable_norm_taylorCoeff f hz)
    have hv : Summable (fun γ : Fin N →₀ ℕ ↦ ‖v γ‖) :=
      e.summable_iff.mpr (summable_norm_taylorCoeff g hz)
    have huv : Summable (fun p : (Fin N →₀ ℕ) × (Fin N →₀ ℕ) ↦ u p.1 * v p.2) :=
      summable_mul_of_summable_norm hu hv
    have hsum_u : HasSum u (HolomorphicOn.extend f z) :=
      e.hasSum_iff.mpr (hasSum_taylorCoeff f hz)
    have hsum_v : HasSum v (HolomorphicOn.extend g z) :=
      e.hasSum_iff.mpr (hasSum_taylorCoeff g hz)
    have htsum : HolomorphicOn.extend f z * HolomorphicOn.extend g z =
        ∑' n : Fin N →₀ ℕ, ∑ p ∈ Finset.antidiagonal n, u p.1 * v p.2 := by
      rw [← hsum_u.tsum_eq, ← hsum_v.tsum_eq]
      exact hsum_u.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsum_v.summable huv
    have hsumm : Summable (fun n : Fin N →₀ ℕ ↦
        ∑ p ∈ Finset.antidiagonal n, u p.1 * v p.2) :=
      summable_sum_mul_antidiagonal_of_summable_mul huv
    have hhas : HasSum (fun n : Fin N →₀ ℕ ↦ ∑ p ∈ Finset.antidiagonal n, u p.1 * v p.2)
        (HolomorphicOn.extend f z * HolomorphicOn.extend g z) := by
      rw [htsum]
      exact hsumm.hasSum
    have hhas' := (e.symm.hasSum_iff).mpr hhas
    refine hhas'.congr_fun fun γ ↦ ?_
    simp only [c, u, v, Function.comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : (p.1 : Fin N → ℕ) + (p.2 : Fin N → ℕ) = γ := by
      have hmem := congrArg e (Finset.mem_antidiagonal.mp hp)
      ext d
      simpa [e] using congrFun hmem d
    have hpow : (∏ d, z d ^ γ d) = (∏ d, z d ^ p.1 d) * (∏ d, z d ^ p.2 d) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      have hd := congrFun hp_sum d
      rw [← hd, Pi.add_apply, pow_add]
    rw [hpow]
    ring
  exact (congrFun hEq α).symm

/-- Identity principle on a polydisc: if all Taylor coefficients at `0` agree, the functions are
equal on `polydisc ρ`. -/
theorem eq_of_taylorCoeff_eq {N : ℕ} {ρ : Fin N → ℝ}
    {f g : HolomorphicPolydisc ρ} (h : ∀ α, taylorCoeff f α = taylorCoeff g α) : f = g := by
  refine HolomorphicOn.eq_of_extend_eqOn fun z hz ↦ ?_
  have hf := hasSum_taylorCoeff f hz
  have hg := hasSum_taylorCoeff g hz
  have hcongr : (fun α : Fin N → ℕ ↦ (∏ d, z d ^ α d) * taylorCoeff f α) =
      (fun α : Fin N → ℕ ↦ (∏ d, z d ^ α d) * taylorCoeff g α) := by
    ext α
    rw [h α]
  exact hf.unique (hcongr ▸ hg)

/-- `eq_zero_of_taylorCoeff_eq_zero`: vanishing Taylor coefficients imply `f = 0`. -/
theorem eq_zero_of_taylorCoeff_eq_zero {N : ℕ} {ρ : Fin N → ℝ}
    {f : HolomorphicPolydisc ρ} (h : ∀ α, taylorCoeff f α = 0) : f = 0 :=
  eq_of_taylorCoeff_eq fun α ↦ by rw [h α, taylorCoeff_zero_fun]

/-- Taylor coefficients are preserved by polydisc restriction. -/
@[simp]
theorem taylorCoeff_restrict {N : ℕ} {ρ₁ ρ₂ : Fin N → ℝ} (hρ₁ : ∀ d, 0 < ρ₁ d)
    (hle : ∀ d, ρ₁ d ≤ ρ₂ d) (f : HolomorphicPolydisc ρ₂) (α : Fin N → ℕ) :
    taylorCoeff (HolomorphicOn.restrict (polydisc_mono hle) f) α = taylorCoeff f α := by
  have hEq : taylorCoeff f = taylorCoeff (HolomorphicOn.restrict (polydisc_mono hle) f) := by
    refine eq_taylorCoeff_of_hasSum hρ₁ _ fun z hz ↦ ?_
    rw [HolomorphicOn.extend_restrict (polydisc_mono hle) f hz]
    exact hasSum_taylorCoeff f (polydisc_mono hle hz)
  exact (congrFun hEq α).symm

private noncomputable def toMvPowerSeriesFun {N : ℕ} {ρ : Fin N → ℝ}
    (f : HolomorphicPolydisc ρ) : MvPowerSeries (Fin N) ℂ :=
  fun α ↦ taylorCoeff f α

/-- Canonical `ℂ`-algebra embedding `𝒪(D_{ρ₁,…,ρ_N}) →ₐ[ℂ] MvPowerSeries (Fin N) ℂ`. -/
noncomputable def toMvPowerSeries {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) :
    HolomorphicPolydisc ρ →ₐ[ℂ] MvPowerSeries (Fin N) ℂ where
  toFun f := toMvPowerSeriesFun f
  map_one' := by
    ext α
    change taylorCoeff (1 : HolomorphicPolydisc ρ) α = MvPowerSeries.coeff α 1
    rw [taylorCoeff_one_fun hρ, MvPowerSeries.coeff_one]
    simp
  map_mul' f g := by
    classical
    ext α
    have h1 : MvPowerSeries.coeff α (toMvPowerSeriesFun (f * g)) =
        taylorCoeff (f * g) α := rfl
    have h2 : MvPowerSeries.coeff α (toMvPowerSeriesFun f * toMvPowerSeriesFun g) =
        ∑ p ∈ Finset.antidiagonal α,
          MvPowerSeries.coeff p.1 (toMvPowerSeriesFun f) *
            MvPowerSeries.coeff p.2 (toMvPowerSeriesFun g) :=
      MvPowerSeries.coeff_mul α _ _
    change MvPowerSeries.coeff α (toMvPowerSeriesFun (f * g)) =
      MvPowerSeries.coeff α (toMvPowerSeriesFun f * toMvPowerSeriesFun g)
    rw [h1, h2, taylorCoeff_mul hρ f g α]
    have he : Finsupp.equivFunOnFinite.symm (⇑α) = α :=
      Finsupp.equivFunOnFinite.symm_apply_apply α
    rw [he]
    rfl
  map_zero' := by
    ext α
    change taylorCoeff (0 : HolomorphicPolydisc ρ) α = MvPowerSeries.coeff α 0
    simp
  map_add' f g := by
    ext α
    change taylorCoeff (f + g) α =
      MvPowerSeries.coeff α (toMvPowerSeriesFun f + toMvPowerSeriesFun g)
    rw [taylorCoeff_add hρ f g α, map_add]
    rfl
  commutes' c := by
    ext α
    change taylorCoeff (algebraMap ℂ (HolomorphicPolydisc ρ) c) α =
      MvPowerSeries.coeff α (algebraMap ℂ (MvPowerSeries (Fin N) ℂ) c)
    rw [taylorCoeff_algebraMap hρ, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    have h0 : (⇑α = (0 : Fin N → ℕ)) ↔ α = 0 := by
      simp
    simp [h0]

@[simp]
theorem coeff_toMvPowerSeries {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    (f : HolomorphicPolydisc ρ) (α : Fin N →₀ ℕ) :
    MvPowerSeries.coeff α (toMvPowerSeries hρ f) = taylorCoeff f α := by
  rw [toMvPowerSeries]
  rfl

/-- Injectivity of `toMvPowerSeries` (identity theorem on polydiscs). -/
theorem toMvPowerSeries_injective {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) :
    Function.Injective (toMvPowerSeries hρ) := by
  intro f g hfg
  refine eq_of_taylorCoeff_eq fun α ↦ ?_
  have h := congrArg (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α)) hfg
  simp only [coeff_toMvPowerSeries] at h
  exact h

end TaylorTheory

end Papers.arxiv_2309_01702
