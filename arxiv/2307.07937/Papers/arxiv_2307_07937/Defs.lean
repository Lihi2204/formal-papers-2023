module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DoubleExtension
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Foundational Lemmas for Geodesic Orbit Nilmanifolds

This module defines the metric signature predicates, the algebraic geodesic orbit condition from
the Geodesic Lemma, $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariance, and the double-extension
quotient construction for finite-dimensional real metric nilpotent Lie algebras
$(\mathfrak{n}, \langle \cdot, \cdot \rangle, \mathfrak{h})$. It also establishes the foundational
lemmas of Sections 1 and 2: closure of $\mathfrak{h}$-invariant subspaces, Frattini generation of
nilpotent Lie algebras, non-null polynomial density, the nondegenerate-derived-algebra geodesic
orbit equations, the definite derived algebra case, and signature additivity / Witt bounds.

## Main declarations

* `Papers.arxiv_2307_07937.IsDefinite`, `Papers.arxiv_2307_07937.IsRiemannianMetric`,
  `Papers.arxiv_2307_07937.IsLorentzMetric`, `Papers.arxiv_2307_07937.IsTransLorentzMetric`:
  signature predicates on symmetric nondegenerate real bilinear forms.
* `Papers.arxiv_2307_07937.IsGeodesicOrbit`: algebraic geodesic orbit condition (`eq:golemma`).
* `Papers.arxiv_2307_07937.IsAdInvariant`: $\mathfrak{h}$-invariance of a subspace.
* `Papers.arxiv_2307_07937.IsDoubleExtensionPair`,
  `Papers.arxiv_2307_07937.doubleExtQuotient`,
  `Papers.arxiv_2307_07937.doubleExtQuotientForm`: double-extension quotient construction.
* `Papers.arxiv_2307_07937.isAdInvariant_orthogonal`,
  `Papers.arxiv_2307_07937.isAdInvariant_bracket`,
  `Papers.arxiv_2307_07937.isAdInvariant_transporter`: closure properties (`rem:adhinv`).
* `Papers.arxiv_2307_07937.geodesicOrbit_derived_skew_self`,
  `Papers.arxiv_2307_07937.geodesicOrbit_nondeg_split`: fundamental equations for nondegenerate
  derived algebra (`eq:YXX1`, `eq:TXX1`, `eq:AYY1`, `eq:AYX1`).
* `Papers.arxiv_2307_07937.atMostTwoStep_of_definite_derived`: definite derived algebra implies
  abelian or $2$-step nilpotent (`rem:n'def`).
* `Papers.arxiv_2307_07937.sigNeg_add_sigNeg_orthogonal`,
  `Papers.arxiv_2307_07937.finrank_rad_add_sigNeg_le`: signature splitting and Witt inequality.

## Source correspondence

In `main.tex` (`arXiv:2307.07937`):
* `GeoL` / `eq:golemma`: `IsGeodesicOrbit`, `geodesicOrbit_k_eq_zero_of_not_null`.
* `rem:adhinv`: `isAdInvariant_orthogonal`, `isAdInvariant_sup`, `isAdInvariant_inf`,
  `isAdInvariant_bracket`, `isAdInvariant_transporter`, `isAdInvariant_centralizer`,
  `isAdInvariant_normalizer`.
* `eq:gonondeg1`, `eq:YXX1`, `eq:TXX1`, `eq:AYY1`, `eq:AYX1`:
  `geodesicOrbit_nondeg_eq`, `geodesicOrbit_ortho_derived_skew`,
  `geodesicOrbit_derived_skew_self`, `geodesicOrbit_nondeg_split`.
* `rem:n'def`: `atMostTwoStep_of_definite_derived`, `atMostTwoStep_of_riemannian`.
* `l:de` (definitions): `IsDoubleExtensionPair`, `doubleExtIdeal`, `doubleExtCenterIdeal`,
  `doubleExtQuotient`, `doubleExtQuotientForm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

/-! ### Signature predicates and nilpotency-step equivalences -/

section SignatureDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A symmetric nondegenerate real bilinear form is *definite* if either its negative index or its
positive index of inertia vanishes. -/
def IsDefinite (B : BilinForm ℝ V) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ (sigNeg B.toQuadraticMap = 0 ∨ sigPos B.toQuadraticMap = 0)

theorem isDefinite_def (B : BilinForm ℝ V) :
    IsDefinite B =
      (B.IsSymm ∧ B.Nondegenerate ∧ (sigNeg B.toQuadraticMap = 0 ∨ sigPos B.toQuadraticMap = 0)) :=
  by rfl

@[simp]
theorem isDefinite_iff {B : BilinForm ℝ V} :
    IsDefinite B ↔
      B.IsSymm ∧ B.Nondegenerate ∧ (sigNeg B.toQuadraticMap = 0 ∨ sigPos B.toQuadraticMap = 0) :=
  Iff.rfl

/-- A symmetric nondegenerate real bilinear form has *Riemannian* (positive definite) signature
$(n, 0)$. -/
def IsRiemannianMetric (B : BilinForm ℝ V) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 0

theorem isRiemannianMetric_def (B : BilinForm ℝ V) :
    IsRiemannianMetric B = (B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 0) := by rfl

@[simp]
theorem isRiemannianMetric_iff {B : BilinForm ℝ V} :
    IsRiemannianMetric B ↔ B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 0 := Iff.rfl

/-- A symmetric nondegenerate real bilinear form has *Lorentz* signature $(n - 1, 1)$. -/
def IsLorentzMetric (B : BilinForm ℝ V) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 1

theorem isLorentzMetric_def (B : BilinForm ℝ V) :
    IsLorentzMetric B = (B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 1) := by rfl

@[simp]
theorem isLorentzMetric_iff {B : BilinForm ℝ V} :
    IsLorentzMetric B ↔ B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 1 := Iff.rfl

/-- A symmetric nondegenerate real bilinear form has *trans-Lorentz* signature $(n - 2, 2)$. -/
def IsTransLorentzMetric (B : BilinForm ℝ V) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 2

theorem isTransLorentzMetric_def (B : BilinForm ℝ V) :
    IsTransLorentzMetric B = (B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 2) := by rfl

@[simp]
theorem isTransLorentzMetric_iff {B : BilinForm ℝ V} :
    IsTransLorentzMetric B ↔ B.IsSymm ∧ B.Nondegenerate ∧ sigNeg B.toQuadraticMap = 2 := Iff.rfl

private theorem nondegenerate_neg_of_nondegenerate {B : BilinForm ℝ V} (hnd : B.Nondegenerate) :
    (-B).Nondegenerate :=
  ⟨fun x hx ↦ hnd.1 x (fun y ↦ by simpa using hx y),
   fun y hy ↦ hnd.2 y (fun x ↦ by simpa using hy x)⟩

/-- A definite form is anisotropic: every nonzero vector is non-null. -/
theorem IsDefinite.apply_self_ne_zero [FiniteDimensional ℝ V] {B : BilinForm ℝ V}
    (hB : IsDefinite B) {v : V} (hv : v ≠ 0) : B v v ≠ 0 := by
  rcases hB with ⟨hSymm, hnd, hneg | hpos⟩
  · have hpd : B.toQuadraticMap.PosDef :=
      (BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero B hSymm).mpr
        ⟨by rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hnd, finrank_bot], hneg⟩
    exact (hpd v hv).ne'
  · have hnd' : (-B).Nondegenerate := nondegenerate_neg_of_nondegenerate hnd
    have hpd : (-B).toQuadraticMap.PosDef :=
      (BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero (-B)
        hSymm.neg).mpr
        ⟨by rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hnd', finrank_bot],
          by rw [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]; exact hpos⟩
    have hlt : 0 < (-B).toQuadraticMap v := hpd v hv
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.neg_apply, neg_pos] at hlt
    exact hlt.ne

/-- A definite form is either positive definite or negative definite. -/
theorem IsDefinite.posDef_or_negPosDef [FiniteDimensional ℝ V] {B : BilinForm ℝ V}
    (hB : IsDefinite B) :
    B.toQuadraticMap.PosDef ∨ (-B).toQuadraticMap.PosDef := by
  rcases hB with ⟨hSymm, hnd, hneg | hpos⟩
  · left
    exact (BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero B hSymm).mpr
      ⟨by rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hnd, finrank_bot], hneg⟩
  · right
    have hnd' : (-B).Nondegenerate := nondegenerate_neg_of_nondegenerate hnd
    exact (BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero (-B)
      hSymm.neg).mpr
      ⟨by rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hnd', finrank_bot],
        by rw [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]; exact hpos⟩

/-- A symmetric nondegenerate bilinear form on a finite-dimensional real space is positive definite
iff it is Riemannian. -/
theorem isRiemannianMetric_iff_posDef [FiniteDimensional ℝ V] {B : BilinForm ℝ V}
    (hSymm : B.IsSymm) :
    IsRiemannianMetric B ↔ B.toQuadraticMap.PosDef := by
  rw [isRiemannianMetric_iff,
    BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero B hSymm,
    Submodule.finrank_eq_zero, ← BilinForm.nondegenerate_iff_ker_eq_bot]
  exact ⟨fun ⟨_, hnd, hneg⟩ ↦ ⟨hnd, hneg⟩, fun ⟨hnd, hneg⟩ ↦ ⟨hSymm, hnd, hneg⟩⟩

/-- Every Riemannian metric is definite. -/
theorem IsRiemannianMetric.isDefinite {B : BilinForm ℝ V} (hB : IsRiemannianMetric B) :
    IsDefinite B :=
  ⟨hB.1, hB.2.1, Or.inl hB.2.2⟩

end SignatureDefs

/-! ### Signature additivity and Witt inequality -/

section SignatureLemmas

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- On an orthogonal direct sum $V = W \oplus W^\perp$ (i.e. $B|_W$ nondegenerate), the positive
and negative indices of inertia are additive. -/
theorem sigPos_add_sigPos_orthogonal [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hSymm : B.IsSymm)
    {W : Submodule ℝ V} (hW : (B.restrict W).Nondegenerate) :
    sigPos (B.restrict W).toQuadraticMap +
      sigPos (B.restrict (B.orthogonal W)).toQuadraticMap = sigPos B.toQuadraticMap := by
  have hcompl : IsCompl W (B.orthogonal W) :=
    B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hW
  let e : (W × B.orthogonal W) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl W (B.orthogonal W) hcompl
  have heq : ((B.restrict W).toQuadraticMap.prod
      (B.restrict (B.orthogonal W)).toQuadraticMap).Equivalent B.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := e, map_app' := fun p ↦ ?_ }⟩
    change B (p.1.1 + p.2.1) (p.1.1 + p.2.1) = B p.1.1 p.1.1 + B p.2.1 p.2.1
    have h12 : B p.1.1 p.2.1 = 0 := (B.mem_orthogonal_iff.mp p.2.2) p.1.1 p.1.2
    have h21 : B p.2.1 p.1.1 = 0 := by rw [hSymm.eq]; exact h12
    simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add]
  rw [← QuadraticForm.sigPos_prod, heq.sigPos_eq]

/-- On an orthogonal direct sum $V = W \oplus W^\perp$ (i.e. $B|_W$ nondegenerate), the negative
indices of inertia are additive. -/
theorem sigNeg_add_sigNeg_orthogonal [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hSymm : B.IsSymm)
    {W : Submodule ℝ V} (hW : (B.restrict W).Nondegenerate) :
    sigNeg (B.restrict W).toQuadraticMap +
      sigNeg (B.restrict (B.orthogonal W)).toQuadraticMap = sigNeg B.toQuadraticMap := by
  have hcompl : IsCompl W (B.orthogonal W) :=
    B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hW
  let e : (W × B.orthogonal W) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl W (B.orthogonal W) hcompl
  have heq : ((B.restrict W).toQuadraticMap.prod
      (B.restrict (B.orthogonal W)).toQuadraticMap).Equivalent B.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := e, map_app' := fun p ↦ ?_ }⟩
    change B (p.1.1 + p.2.1) (p.1.1 + p.2.1) = B p.1.1 p.1.1 + B p.2.1 p.2.1
    have h12 : B p.1.1 p.2.1 = 0 := (B.mem_orthogonal_iff.mp p.2.2) p.1.1 p.1.2
    have h21 : B p.2.1 p.1.1 = 0 := by rw [hSymm.eq]; exact h12
    simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add]
  rw [← QuadraticForm.sigNeg_prod, heq.sigNeg_eq]

/-- For any subspace $W$ of a symmetric nondegenerate space $(V, B)$, the radical of $B|_W$
maps onto $W \cap W^\perp$. -/
theorem finrank_ker_restrict_eq_inf_orthogonal {B : BilinForm ℝ V} (hSymm : B.IsSymm)
    (W : Submodule ℝ V) :
    Module.finrank ℝ (LinearMap.ker (B.restrict W)) =
      Module.finrank ℝ (W ⊓ B.orthogonal W : Submodule ℝ V) := by
  have hmap : (LinearMap.ker (B.restrict W)).map W.subtype = W ⊓ B.orthogonal W := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      B.mem_orthogonal_iff]
    constructor
    · rintro ⟨⟨y, hyW⟩, hyk, rfl⟩
      refine ⟨hyW, fun z hzW ↦ ?_⟩
      have h0 : B.restrict W ⟨y, hyW⟩ ⟨z, hzW⟩ = 0 := by
        rw [hyk]; rfl
      rw [hSymm.eq]
      exact h0
    · rintro ⟨hxW, hxO⟩
      refine ⟨⟨x, hxW⟩, ?_, rfl⟩
      ext ⟨z, hzW⟩
      change B x z = 0
      rw [hSymm.eq]
      exact hxO z hzW
  rw [← hmap]
  exact (Submodule.finrank_map_subtype_eq W _).symm

/-- **Witt inequality (negative index)**: for any subspace $W$ of a symmetric nondegenerate real
space $(V, B)$, $\dim(W \cap W^\perp) + \mathrm{sigNeg}(B|_W) \le \mathrm{sigNeg}(B)$. -/
theorem finrank_rad_add_sigNeg_le [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hSymm : B.IsSymm)
    (hnd : B.Nondegenerate) (W : Submodule ℝ V) :
    Module.finrank ℝ (W ⊓ B.orthogonal W : Submodule ℝ V) +
      sigNeg (B.restrict W).toQuadraticMap ≤ sigNeg B.toQuadraticMap := by
  obtain ⟨U, hUrank, hUneg⟩ :=
    QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef (B.restrict W).toQuadraticMap
  let R : Submodule ℝ V := W ⊓ B.orthogonal W
  let U' : Submodule ℝ V := U.map W.subtype
  have hdisj : Disjoint R U' := by
    rw [Submodule.disjoint_def]
    intro x hxR hxU'
    rcases hxU' with ⟨⟨y, hyW⟩, hyU, rfl⟩
    by_contra hy0
    have hy0' : (⟨⟨y, hyW⟩, hyU⟩ : U) ≠ 0 := by
      intro h
      exact hy0 (congrArg (fun z : U ↦ z.1.1) h)
    have hlt : 0 < (-(B.restrict W).toQuadraticMap).restrict U ⟨⟨y, hyW⟩, hyU⟩ := hUneg _ hy0'
    change 0 < -(B y y) at hlt
    have hzero : B y y = 0 := (B.mem_orthogonal_iff.mp hxR.2) y hyW
    rw [hzero, neg_zero] at hlt
    exact lt_irrefl 0 hlt
  have hnonpos : ∀ x ∈ R ⊔ U', B.toQuadraticMap x ≤ 0 := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨r, hr, u, hu, rfl⟩
    rcases hu with ⟨⟨y, hyW⟩, hyU, rfl⟩
    have hrr : B r r = 0 := (B.mem_orthogonal_iff.mp hr.2) r hr.1
    have hyr : B y r = 0 := (B.mem_orthogonal_iff.mp hr.2) y hyW
    have hry : B r y = 0 := by rw [hSymm.eq]; exact hyr
    change B (r + y) (r + y) ≤ 0
    simp only [map_add, LinearMap.add_apply, hrr, hry, hyr, zero_add, add_zero]
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy0' : (⟨⟨y, hyW⟩, hyU⟩ : U) ≠ 0 := fun h ↦ hy0 (congrArg (fun z : U ↦ z.1.1) h)
      have hlt := hUneg ⟨⟨y, hyW⟩, hyU⟩ hy0'
      change 0 < -(B y y) at hlt
      linarith
  have hbound := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := B.toQuadraticMap) hnonpos
  have htot : sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = Module.finrank ℝ V := by
    apply QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    refine QuadraticMap.nondegenerate_polar_iff.mp ⟨fun x hx ↦ hnd.1 x fun y ↦ ?_,
      fun y hy ↦ hnd.2 y fun x ↦ ?_⟩
    · have h0 := hx y
      rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
        hSymm.eq y x] at h0
      linarith
    · have h0 := hy x
      rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
        hSymm.eq y x] at h0
      linarith
  have hdim : Module.finrank ℝ (R ⊔ U' : Submodule ℝ V) =
      Module.finrank ℝ R + Module.finrank ℝ U' := by
    have := Submodule.finrank_sup_add_finrank_inf_eq R U'
    rw [hdisj.eq_bot, finrank_bot, add_zero] at this
    exact this
  have hU'rank : Module.finrank ℝ U' = sigNeg (B.restrict W).toQuadraticMap := by
    rw [Submodule.finrank_map_subtype_eq, hUrank]
  change Module.finrank ℝ R + sigNeg (B.restrict W).toQuadraticMap ≤ sigNeg B.toQuadraticMap
  omega

/-- **Witt inequality (positive index)**: $\dim(W \cap W^\perp) + \mathrm{sigPos}(B|_W) \le
\mathrm{sigPos}(B)$. -/
theorem finrank_rad_add_sigPos_le [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hSymm : B.IsSymm)
    (hnd : B.Nondegenerate) (W : Submodule ℝ V) :
    Module.finrank ℝ (W ⊓ B.orthogonal W : Submodule ℝ V) +
      sigPos (B.restrict W).toQuadraticMap ≤ sigPos B.toQuadraticMap := by
  have hnd' : (-B).Nondegenerate := nondegenerate_neg_of_nondegenerate hnd
  have horth : (-B).orthogonal W = B.orthogonal W := by
    ext x
    simp [BilinForm.mem_orthogonal_iff]
  have h := finrank_rad_add_sigNeg_le hSymm.neg hnd' W
  rw [horth] at h
  have hres : ((-B).restrict W).toQuadraticMap = -(B.restrict W).toQuadraticMap := by
    ext x; rfl
  rw [hres, sigNeg_neg, LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg] at h
  exact h

/-- For a symmetric nondegenerate bilinear form $B$ and a vector $v$, if $B$ is nonzero on
$V$ (equivalently $V \neq 0$) then any polynomial identity of degree $\le 2$ vanishing on all
non-null vectors vanishes everywhere. Here stated as a concrete quadratic-density criterion:
if $Q(t) = a t^2 + b t + c$ vanishes whenever $p t^2 + q t + r \ne 0$ with $(p, q, r) \ne (0,0,0)$,
then $c = 0$. -/
theorem quad_zero_of_eq_zero_of_ne_zero {a b c p q r : ℝ} (hpqr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (h : ∀ t : ℝ, p * t ^ 2 + q * t + r ≠ 0 → a * t ^ 2 + b * t + c = 0) :
    c = 0 := by
  have hroot : ∀ s : Finset ℝ, s.card = 5 →
      ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ t₃ ∈ s, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
        p * t₁ ^ 2 + q * t₁ + r ≠ 0 ∧
        p * t₂ ^ 2 + q * t₂ + r ≠ 0 ∧
        p * t₃ ^ 2 + q * t₃ + r ≠ 0 := by
    intro s hs
    let bad := s.filter (fun t ↦ p * t ^ 2 + q * t + r = 0)
    have hbad : bad.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ :
          ∃ t₁ ∈ bad, ∃ t₂ ∈ bad, ∃ t₃ ∈ bad, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
        obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < bad.card)
        have h2 : 1 < (bad.erase t₁).card := by
          rw [Finset.card_erase_of_mem ht₁]; omega
        obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp (by omega : 0 < (bad.erase t₁).card)
        have h3 : 0 < ((bad.erase t₁).erase t₂).card := by
          rw [Finset.card_erase_of_mem ht₂]; omega
        obtain ⟨t₃, ht₃⟩ := Finset.card_pos.mp h3
        refine ⟨t₁, ht₁, t₂, Finset.mem_of_mem_erase ht₂, t₃,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht₃),
          (Finset.ne_of_mem_erase ht₂).symm,
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht₃)).symm,
          (Finset.ne_of_mem_erase ht₃).symm⟩
      have e1 : p * t₁ ^ 2 + q * t₁ + r = 0 := (Finset.mem_filter.mp ht₁).2
      have e2 : p * t₂ ^ 2 + q * t₂ + r = 0 := (Finset.mem_filter.mp ht₂).2
      have e3 : p * t₃ ^ 2 + q * t₃ + r = 0 := (Finset.mem_filter.mp ht₃).2
      have d12 : (t₁ - t₂) * (p * (t₁ + t₂) + q) = 0 := by linear_combination e1 - e2
      have d13 : (t₁ - t₃) * (p * (t₁ + t₃) + q) = 0 := by linear_combination e1 - e3
      have f12 : p * (t₁ + t₂) + q = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
      have f13 : p * (t₁ + t₃) + q = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
      have dp : p * (t₂ - t₃) = 0 := by linear_combination f12 - f13
      have hp0 : p = 0 := (mul_eq_zero.mp dp).resolve_right (sub_ne_zero.mpr h23)
      have hq0 : q = 0 := by linear_combination f12 - (t₁ + t₂) * hp0
      have hr0 : r = 0 := by linear_combination e1 - t₁ ^ 2 * hp0 - t₁ * hq0
      rcases hpqr with hp | hq | hr
      · exact hp hp0
      · exact hq hq0
      · exact hr hr0
    let good := s.filter (fun t ↦ p * t ^ 2 + q * t + r ≠ 0)
    have hgood : 3 ≤ good.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := s)
        (p := fun t ↦ p * t ^ 2 + q * t + r = 0)
      change bad.card + good.card = s.card at hsum
      omega
    obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
    have h2 : 1 < (good.erase t₁).card := by rw [Finset.card_erase_of_mem ht₁]; omega
    obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp (by omega : 0 < (good.erase t₁).card)
    have h3 : 0 < ((good.erase t₁).erase t₂).card := by rw [Finset.card_erase_of_mem ht₂]; omega
    obtain ⟨t₃, ht₃⟩ := Finset.card_pos.mp h3
    have m1 := Finset.mem_filter.mp ht₁
    have m2 := Finset.mem_filter.mp (Finset.mem_of_mem_erase ht₂)
    have m3 := Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht₃))
    exact ⟨t₁, m1.1, t₂, m2.1, t₃, m3.1,
      (Finset.ne_of_mem_erase ht₂).symm,
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht₃)).symm,
      (Finset.ne_of_mem_erase ht₃).symm, m1.2, m2.2, m3.2⟩
  have h5 : ({(0 : ℝ), 1, 2, 3, 4} : Finset ℝ).card = 5 := by norm_num
  obtain ⟨t₁, _, t₂, _, t₃, _, h12, h13, h23, g1, g2, g3⟩ := hroot _ h5
  have e1 := h t₁ g1
  have e2 := h t₂ g2
  have e3 := h t₃ g3
  have d12 : (t₁ - t₂) * (a * (t₁ + t₂) + b) = 0 := by linear_combination e1 - e2
  have d13 : (t₁ - t₃) * (a * (t₁ + t₃) + b) = 0 := by linear_combination e1 - e3
  have f12 : a * (t₁ + t₂) + b = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
  have f13 : a * (t₁ + t₃) + b = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
  have da : a * (t₂ - t₃) = 0 := by linear_combination f12 - f13
  have ha0 : a = 0 := (mul_eq_zero.mp da).resolve_right (sub_ne_zero.mpr h23)
  have hb0 : b = 0 := by linear_combination f12 - (t₁ + t₂) * ha0
  linear_combination e1 - t₁ ^ 2 * ha0 - t₁ * hb0

/-- If $(V, B)$ is a symmetric nondegenerate space and $V$ is nontrivial, there exists a vector
$u \in V$ with $B(u, u) \neq 0$. -/
theorem exists_nonnull_of_nondegenerate {B : BilinForm ℝ V} (hSymm : B.IsSymm)
    (hnd : B.Nondegenerate) [Nontrivial V] :
    ∃ u : V, B u u ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact hx (hnd.1 x fun y ↦ by
    have hxy := h (x + y)
    simp only [map_add, LinearMap.add_apply, h x, h y, zero_add, add_zero] at hxy
    rw [hSymm.eq y x] at hxy
    linarith)

end SignatureLemmas

/-! ### Lie algebra definitions, nilpotency step, and Frattini generation -/

section LieBasics

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- A Lie algebra has lower central series vanishing at step $2$ iff all triple brackets vanish. -/
theorem lowerCentralSeries_two_eq_bot_iff :
    LieModule.lowerCentralSeries ℝ N N 2 = ⊥ ↔ ∀ x y z : N, ⁅x, ⁅y, z⁆⁆ = 0 := by
  constructor
  · intro h x y z
    have hmem : ⁅x, ⁅y, z⁆⁆ ∈ LieModule.lowerCentralSeries ℝ N N 2 := by
      rw [LieModule.lowerCentralSeries_succ]
      refine LieSubmodule.lie_mem_lie trivial ?_
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie trivial trivial
    rw [h] at hmem
    exact (LieSubmodule.mem_bot (R := ℝ) (L := N) (M := N) ⁅x, ⁅y, z⁆⁆).mp hmem
  · intro h
    rw [eq_bot_iff]
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
    rw [LieSubmodule.lie_le_iff]
    intro x _ y hy
    change ⁅x, y⁆ ∈ (⊥ : LieSubmodule ℝ N N)
    rw [LieSubmodule.mem_bot]
    have hle : (⁅(⊤ : LieIdeal ℝ N), (⊤ : LieSubmodule ℝ N N)⁆ : LieSubmodule ℝ N N) ≤
        { toSubmodule := LinearMap.ker (LieAlgebra.ad ℝ N x)
          lie_mem := fun {a b} _ ↦ by
            change ⁅x, ⁅a, b⁆⁆ = 0
            exact h x a b } := by
      rw [LieSubmodule.lie_le_iff]
      intro a _ b _
      change ⁅x, ⁅a, b⁆⁆ = 0
      exact h x a b
    exact hle hy

/-- A Lie algebra is abelian or $2$-step nilpotent iff its lower central series vanishes
at step $2$. -/
theorem isLieAbelian_or_nilpotencyLength_eq_two_iff :
    (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2) ↔
      LieModule.lowerCentralSeries ℝ N N 2 = ⊥ := by
  constructor
  · rintro (hab | hlen)
    · rw [lowerCentralSeries_two_eq_bot_iff]
      intro x y z
      simp [trivial_lie_zero]
    · exact ((LieModule.nilpotencyLength_eq_succ_iff ℝ N N 1).mp hlen).1
  · intro h2
    by_cases h1 : LieModule.lowerCentralSeries ℝ N N 1 = ⊥
    · left
      exact (LieModule.trivial_iff_lower_central_eq_bot ℝ N N).mpr h1
    · right
      exact (LieModule.nilpotencyLength_eq_succ_iff ℝ N N 1).mpr ⟨h2, h1⟩

/-- **Frattini generation for nilpotent Lie algebras**: if $V \le \mathfrak{n}$ is a subspace
such that $V + [\mathfrak{n}, \mathfrak{n}] = \mathfrak{n}$, then $V$ generates $\mathfrak{n}$ as
a Lie algebra. -/
theorem lieSpan_eq_top_of_sup_derivedSeries_eq_top [LieRing.IsNilpotent N]
    {V : Submodule ℝ N} (hV : V ⊔ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) = ⊤) :
    LieSubalgebra.lieSpan ℝ N (V : Set N) = ⊤ := by
  let S : LieSubalgebra ℝ N := LieSubalgebra.lieSpan ℝ N (V : Set N)
  have hVS : V ≤ S.toSubmodule := fun v hv ↦ LieSubalgebra.subset_lieSpan hv
  have htop : ∀ k : ℕ,
      S.toSubmodule ⊔ (LieModule.lowerCentralSeries ℝ N N k : Submodule ℝ N) = ⊤ := by
    intro k
    induction k with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero]
      exact sup_top_eq _
    | succ k ih =>
      have hstep : ∀ (a : N) (b : N),
          b ∈ LieModule.lowerCentralSeries ℝ N N k →
          ⁅a, b⁆ ∈ S.toSubmodule ⊔ (LieModule.lowerCentralSeries ℝ N N (k + 1) : Submodule ℝ N) :=
        fun a b hb ↦ Submodule.mem_sup_right <| by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie trivial hb
      have hder : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤
          S.toSubmodule ⊔ (LieModule.lowerCentralSeries ℝ N N (k + 1) : Submodule ℝ N) := by
        rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
        rintro _ ⟨x, y, rfl⟩
        have hx : x ∈ S.toSubmodule ⊔ (LieModule.lowerCentralSeries ℝ N N k : Submodule ℝ N) := by
          rw [ih]; trivial
        have hy : y ∈ S.toSubmodule ⊔ (LieModule.lowerCentralSeries ℝ N N k : Submodule ℝ N) := by
          rw [ih]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨sx, hsx, zx, hzx, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨sy, hsy, zy, hzy, rfl⟩
        have hdecomp : ⁅sx + zx, sy + zy⁆ =
            ⁅sx, sy⁆ + (⁅sx, zy⁆ + (-⁅sy, zx⁆ + ⁅zx, zy⁆)) := by
          rw [add_lie, lie_add, lie_add, ← lie_skew sy zx]
          abel
        rw [hdecomp]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (S.lie_mem hsx hsy)) ?_
        refine Submodule.add_mem _ (hstep sx zy hzy) ?_
        refine Submodule.add_mem _ (Submodule.neg_mem _ (hstep sy zx hzx)) ?_
        exact hstep zx zy hzy
      rw [eq_top_iff, ← hV]
      exact sup_le (hVS.trans le_sup_left) hder
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ N N).mp inferInstance
  have hk' := htop k
  rw [hk] at hk'
  have hbot : ((⊥ : LieSubmodule ℝ N N) : Submodule ℝ N) = ⊥ := rfl
  rw [hbot, sup_bot_eq] at hk'
  exact LieSubalgebra.toSubmodule_injective hk'

/-- If $V$ generates $\mathfrak{n}$ as a Lie algebra and $z \in \mathfrak{n}$ commutes with every
element of $V$, then $z$ lies in the centre of $\mathfrak{n}$. -/
theorem lie_eq_zero_of_lieSpan_eq_top {V : Set N} (hV : LieSubalgebra.lieSpan ℝ N V = ⊤)
    {z : N} (hz : ∀ v ∈ V, ⁅z, v⁆ = 0) (x : N) : ⁅z, x⁆ = 0 := by
  let C : LieSubalgebra ℝ N :=
    { toSubmodule := LinearMap.ker (LieAlgebra.ad ℝ N z)
      lie_mem' := fun {a b} ha hb ↦ by
        change ⁅z, ⁅a, b⁆⁆ = 0
        have ha' : ⁅z, a⁆ = 0 := ha
        have hb' : ⁅z, b⁆ = 0 := hb
        rw [leibniz_lie, ha', hb', zero_lie, lie_zero, add_zero] }
  have hle : LieSubalgebra.lieSpan ℝ N V ≤ C := by
    rw [LieSubalgebra.lieSpan_le]
    intro v hv
    exact hz v hv
  rw [hV, top_le_iff] at hle
  have hx : x ∈ C := by rw [hle]; trivial
  exact hx

/-- Equivalently, if $V$ generates $\mathfrak{n}$ and $z \in \mathfrak{n}$ satisfies $[v, z] = 0$
for all $v \in V$, then $[x, z] = 0$ for all $x \in \mathfrak{n}$. -/
theorem lie_eq_zero_right_of_lieSpan_eq_top {V : Set N} (hV : LieSubalgebra.lieSpan ℝ N V = ⊤)
    {z : N} (hz : ∀ v ∈ V, ⁅v, z⁆ = 0) (x : N) : ⁅x, z⁆ = 0 := by
  have hz' : ∀ v ∈ V, ⁅z, v⁆ = 0 := fun v hv ↦ by rw [← lie_skew, hz v hv, neg_zero]
  rw [← lie_skew, lie_eq_zero_of_lieSpan_eq_top hV hz' x, neg_zero]

/-- If $V \le \mathfrak{n}$ generates $\mathfrak{n}$ and $I \trianglelefteq \mathfrak{n}$ is a Lie
ideal containing $[V, V]$, then $[\mathfrak{n}, \mathfrak{n}] \le I$. -/
theorem derivedSeries_one_le_ideal_of_lieSpan_eq_top {V : Set N}
    (hV : LieSubalgebra.lieSpan ℝ N V = ⊤) (I : LieIdeal ℝ N)
    (hI : ∀ u ∈ V, ∀ v ∈ V, ⁅u, v⁆ ∈ I) :
    LieAlgebra.derivedSeries ℝ N 1 ≤ I := by
  let S : LieSubalgebra ℝ N :=
    { toSubmodule := {
        carrier := {x : N | ∀ y : N, ⁅x, y⁆ ∈ I}
        add_mem' := fun hx hy y ↦ by rw [add_lie]; exact I.add_mem (hx y) (hy y)
        zero_mem' := fun y ↦ by rw [zero_lie]; exact I.zero_mem
        smul_mem' := fun r x hx y ↦ by rw [smul_lie]; exact I.smul_mem r (hx y) }
      lie_mem' := fun {a b} ha hb y ↦ by
        rw [lie_lie]
        exact I.sub_mem (I.lie_mem (hb y)) (I.lie_mem (ha y)) }
  have hVu : ∀ u ∈ V, ∀ y : N, ⁅u, y⁆ ∈ I := by
    intro u hu
    let Su : LieSubalgebra ℝ N :=
      { toSubmodule := {
          carrier := {y : N | ⁅u, y⁆ ∈ I}
          add_mem' := fun {a b} ha hb ↦ by
            change ⁅u, a + b⁆ ∈ I; rw [lie_add]; exact I.add_mem ha hb
          zero_mem' := by change ⁅u, 0⁆ ∈ I; rw [lie_zero]; exact I.zero_mem
          smul_mem' := fun r y hy ↦ by
            change ⁅u, r • y⁆ ∈ I; rw [lie_smul]; exact I.smul_mem r hy }
        lie_mem' := fun {a b} ha hb ↦ by
          change ⁅u, ⁅a, b⁆⁆ ∈ I
          rw [leibniz_lie]
          exact I.add_mem (by rw [← lie_skew]; exact I.neg_mem (I.lie_mem ha)) (I.lie_mem hb) }
    have hle : LieSubalgebra.lieSpan ℝ N V ≤ Su := by
      rw [LieSubalgebra.lieSpan_le]
      intro v hv
      exact hI u hu v hv
    rw [hV, top_le_iff] at hle
    intro y
    have hy : y ∈ Su := by rw [hle]; trivial
    exact hy
  have hS : LieSubalgebra.lieSpan ℝ N V ≤ S := by
    rw [LieSubalgebra.lieSpan_le]
    intro u hu y
    exact hVu u hu y
  rw [hV, top_le_iff] at hS
  change (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ (I : Submodule ℝ N)
  rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  have hx : x ∈ S := by rw [hS]; trivial
  exact hx y

end LieBasics

/-! ### Geodesic orbit condition and $\mathfrak{h}$-invariance -/

section GeodesicOrbit

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- Algebraic geodesic orbit condition (`eq:golemma` in `GeoL`): for every $T \in \mathfrak{n}$,
there exist $A \in \mathfrak{h}$ and $k \in \mathbb{R}$ such that
$\langle [T, T'] + A(T'), T \rangle = k \langle T, T' \rangle$ for all $T' \in \mathfrak{n}$. -/
def IsGeodesicOrbit (B : BilinForm ℝ N) (h : LieSubalgebra ℝ (LieDerivation ℝ N N)) : Prop :=
  ∀ T : N, ∃ A ∈ h, ∃ k : ℝ, ∀ T' : N, B (⁅T, T'⁆ + A T') T = k * B T T'

theorem isGeodesicOrbit_def (B : BilinForm ℝ N) (h : LieSubalgebra ℝ (LieDerivation ℝ N N)) :
    IsGeodesicOrbit B h =
      (∀ T : N, ∃ A ∈ h, ∃ k : ℝ, ∀ T' : N, B (⁅T, T'⁆ + A T') T = k * B T T') := by rfl

@[simp]
theorem isGeodesicOrbit_iff {B : BilinForm ℝ N} {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} :
    IsGeodesicOrbit B h ↔
      ∀ T : N, ∃ A ∈ h, ∃ k : ℝ, ∀ T' : N, B (⁅T, T'⁆ + A T') T = k * B T T' := Iff.rfl

/-- In `eq:golemma`, if $T$ is non-null ($B(T, T) \neq 0$), then $k(T) = 0$ (L221). -/
theorem geodesicOrbit_k_eq_zero_of_not_null {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    {T : N} (hT : B T T ≠ 0) {A : LieDerivation ℝ N N} (hA : A ∈ h) {k : ℝ}
    (hgo : ∀ T' : N, B (⁅T, T'⁆ + A T') T = k * B T T') : k = 0 := by
  have hTT := hgo T
  have hAskew : B (A T) T = 0 := by
    have h2 : B (A T) T + B T (A T) = 0 :=
      (LieDerivation.isBilinSkew_iff.mp (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))) T T
    rw [hSymm.eq T (A T)] at h2
    linarith
  rw [lie_self, zero_add, hAskew] at hTT
  exact (mul_eq_zero.mp hTT.symm).resolve_right hT

/-- Consequence of `eq:golemma` for non-null vectors: there exists $A \in \mathfrak{h}$ such that
$\langle [T, T'] + A(T'), T \rangle = 0$ for all $T' \in \mathfrak{n}$. -/
theorem IsGeodesicOrbit.exists_of_not_null {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) {T : N} (hT : B T T ≠ 0) :
    ∃ A ∈ h, ∀ T' : N, B (⁅T, T'⁆ + A T') T = 0 := by
  obtain ⟨A, hA, k, hgo⟩ := hGO T
  have hk := geodesicOrbit_k_eq_zero_of_not_null hSymm hh hT hA hgo
  refine ⟨A, hA, fun T' ↦ ?_⟩
  simpa [hk] using hgo T'

/-- A subspace $V \le \mathfrak{n}$ is $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant if
$A(v) \in V$ for all $A \in \mathfrak{h}$ and $v \in V$. -/
def IsAdInvariant (h : LieSubalgebra ℝ (LieDerivation ℝ N N)) (V : Submodule ℝ N) : Prop :=
  ∀ A ∈ h, ∀ v ∈ V, A v ∈ V

theorem isAdInvariant_def (h : LieSubalgebra ℝ (LieDerivation ℝ N N)) (V : Submodule ℝ N) :
    IsAdInvariant h V = (∀ A ∈ h, ∀ v ∈ V, A v ∈ V) := by rfl

@[simp]
theorem isAdInvariant_iff {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} {V : Submodule ℝ N} :
    IsAdInvariant h V ↔ ∀ A ∈ h, ∀ v ∈ V, A v ∈ V := Iff.rfl

/-- Remark `rem:adhinv` (1): the orthogonal complement $V_1^\perp$ of an $\mathfrak{h}$-invariant
subspace is $\mathfrak{h}$-invariant. -/
theorem isAdInvariant_orthogonal {B : BilinForm ℝ N}
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    {V : Submodule ℝ N} (hV : IsAdInvariant h V) :
    IsAdInvariant h (B.orthogonal V) := by
  intro A hA x hx
  rw [B.mem_orthogonal_iff] at hx ⊢
  intro v hv
  have hskew : B (A v) x + B v (A x) = 0 :=
    (LieDerivation.isBilinSkew_iff.mp (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))) v x
  have h1 : B (A v) x = 0 := hx (A v) (hV A hA v hv)
  linarith

/-- Remark `rem:adhinv` (2): the sum $V_1 + V_2$ of $\mathfrak{h}$-invariant subspaces is
$\mathfrak{h}$-invariant. -/
theorem isAdInvariant_sup {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {V₁ V₂ : Submodule ℝ N} (h₁ : IsAdInvariant h V₁) (h₂ : IsAdInvariant h V₂) :
    IsAdInvariant h (V₁ ⊔ V₂) := by
  intro A hA x hx
  rcases Submodule.mem_sup.mp hx with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup (h₁ A hA v₁ hv₁) (h₂ A hA v₂ hv₂)

/-- Remark `rem:adhinv` (3): the intersection $V_1 \cap V_2$ of $\mathfrak{h}$-invariant subspaces
is $\mathfrak{h}$-invariant. -/
theorem isAdInvariant_inf {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {V₁ V₂ : Submodule ℝ N} (h₁ : IsAdInvariant h V₁) (h₂ : IsAdInvariant h V₂) :
    IsAdInvariant h (V₁ ⊓ V₂) :=
  fun A hA x hx ↦ ⟨h₁ A hA x hx.1, h₂ A hA x hx.2⟩

/-- The span of brackets $[V_1, V_2]$ of two subspaces of a Lie algebra. -/
def bracketSubmodule (V₁ V₂ : Submodule ℝ N) : Submodule ℝ N :=
  Submodule.span ℝ {z : N | ∃ x ∈ V₁, ∃ y ∈ V₂, z = ⁅x, y⁆}

theorem bracketSubmodule_def (V₁ V₂ : Submodule ℝ N) :
    bracketSubmodule V₁ V₂ = Submodule.span ℝ {z : N | ∃ x ∈ V₁, ∃ y ∈ V₂, z = ⁅x, y⁆} := by rfl

theorem lie_mem_bracketSubmodule {V₁ V₂ : Submodule ℝ N} {x y : N} (hx : x ∈ V₁) (hy : y ∈ V₂) :
    ⁅x, y⁆ ∈ bracketSubmodule V₁ V₂ :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- Remark `rem:adhinv` (4): the bracket $[V_1, V_2]$ of $\mathfrak{h}$-invariant subspaces is
$\mathfrak{h}$-invariant. -/
theorem isAdInvariant_bracket {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {V₁ V₂ : Submodule ℝ N} (h₁ : IsAdInvariant h V₁) (h₂ : IsAdInvariant h V₂) :
    IsAdInvariant h (bracketSubmodule V₁ V₂) := by
  intro A hA z hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [LieDerivation.apply_lie_eq_add]
    exact Submodule.add_mem _ (lie_mem_bracketSubmodule hx (h₂ A hA y hy))
      (lie_mem_bracketSubmodule (h₁ A hA x hx) hy)
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- The transporter subspace $\{X \in \mathfrak{n} \mid [X, V_1] \subset V_2\}$. -/
def transporter (V₁ V₂ : Submodule ℝ N) : Submodule ℝ N where
  carrier := {x : N | ∀ v ∈ V₁, ⁅x, v⁆ ∈ V₂}
  add_mem' hx hy v hv := by rw [add_lie]; exact V₂.add_mem (hx v hv) (hy v hv)
  zero_mem' v _ := by rw [zero_lie]; exact V₂.zero_mem
  smul_mem' r x hx v hv := by rw [smul_lie]; exact V₂.smul_mem r (hx v hv)

@[simp]
theorem mem_transporter_iff {V₁ V₂ : Submodule ℝ N} {x : N} :
    x ∈ transporter V₁ V₂ ↔ ∀ v ∈ V₁, ⁅x, v⁆ ∈ V₂ := Iff.rfl

/-- Remark `rem:adhinv` (5): the transporter $\{X \in \mathfrak{n} \mid [X, V_1] \subset V_2\}$ of
two $\mathfrak{h}$-invariant subspaces is $\mathfrak{h}$-invariant. -/
theorem isAdInvariant_transporter {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {V₁ V₂ : Submodule ℝ N} (h₁ : IsAdInvariant h V₁) (h₂ : IsAdInvariant h V₂) :
    IsAdInvariant h (transporter V₁ V₂) := by
  intro A hA x hx v hv
  have hder : A ⁅x, v⁆ = ⁅x, A v⁆ + ⁅A x, v⁆ := LieDerivation.apply_lie_eq_add A x v
  have hEq : ⁅A x, v⁆ = A ⁅x, v⁆ - ⁅x, A v⁆ := by
    rw [hder]; abel
  rw [hEq]
  exact V₂.sub_mem (h₂ A hA _ (hx v hv)) (hx (A v) (h₁ A hA v hv))

/-- Remark `rem:adhinv` (centraliser): $\{X \in \mathfrak{n} \mid [X, V] = 0\}$ is
$\mathfrak{h}$-invariant when $V$ is $\mathfrak{h}$-invariant. -/
theorem isAdInvariant_centralizer {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {V : Submodule ℝ N} (hV : IsAdInvariant h V) :
    IsAdInvariant h (transporter V ⊥) :=
  isAdInvariant_transporter hV (fun A _ v hv ↦ by
    have hv0 : v = 0 := (Submodule.mem_bot ℝ).mp hv
    rw [hv0, map_zero]
    exact Submodule.zero_mem _)

/-- Remark `rem:adhinv` (normaliser): $\{X \in \mathfrak{n} \mid [X, V] \subset V\}$ is
$\mathfrak{h}$-invariant when $V$ is $\mathfrak{h}$-invariant. -/
theorem isAdInvariant_normalizer {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {V : Submodule ℝ N} (hV : IsAdInvariant h V) :
    IsAdInvariant h (transporter V V) :=
  isAdInvariant_transporter hV hV

/-- The derived algebra $\mathfrak{n}' = [\mathfrak{n}, \mathfrak{n}]$ is always
$\mathfrak{h}$-invariant. -/
theorem isAdInvariant_derivedSeries_one (h : LieSubalgebra ℝ (LieDerivation ℝ N N)) :
    IsAdInvariant h (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) := by
  have heq : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) = bracketSubmodule ⊤ ⊤ := by
    rw [LieAlgebra.coe_derivedSeries_one_eq, bracketSubmodule_def]
    congr 1; ext z; simp [eq_comm]
  rw [heq]
  exact isAdInvariant_bracket (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)

end GeodesicOrbit

/-! ### Fundamental equations when $B|_{\mathfrak{n}'}$ is nondegenerate -/

section NondegDerived

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- Equation `eq:gonondeg1`: when $\mathfrak{n}'$ is nondegenerate and
$\mathfrak{v} = (\mathfrak{n}')^\perp$, for $X \in \mathfrak{n}'$, $Y \in \mathfrak{v}$ with
$X + Y$ non-null, there exists $A \in \mathfrak{h}$ such that for all $X' \in \mathfrak{n}'$ and
$Y' \in \mathfrak{v}$, $\langle A X', X \rangle + \langle A Y', Y \rangle +
\langle [X, X'] + [Y, X'] + [X, Y'] + [Y, Y'], X \rangle = 0$. -/
theorem geodesicOrbit_nondeg_eq {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {X Y : N} (hX : X ∈ LieAlgebra.derivedSeries ℝ N 1)
    (hY : Y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hXY : B (X + Y) (X + Y) ≠ 0) :
    ∃ A ∈ h, ∀ X' ∈ LieAlgebra.derivedSeries ℝ N 1,
      ∀ Y' ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      B (A X') X + B (A Y') Y + B (⁅X, X'⁆ + ⁅Y, X'⁆ + ⁅X, Y'⁆ + ⁅Y, Y'⁆) X = 0 := by
  obtain ⟨A, hA, hgo⟩ := hGO.exists_of_not_null hSymm hh hXY
  have hinvN' : IsAdInvariant h (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) :=
    isAdInvariant_derivedSeries_one h
  have hinvV : IsAdInvariant h (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :=
    isAdInvariant_orthogonal hh hinvN'
  refine ⟨A, hA, fun X' hX' Y' hY' ↦ ?_⟩
  have h0 := hgo (X' + Y')
  have hbr : ⁅X + Y, X' + Y'⁆ = ⁅X, X'⁆ + ⁅Y, X'⁆ + ⁅X, Y'⁆ + ⁅Y, Y'⁆ := by
    simp only [add_lie, lie_add]; abel
  have hbr_mem : ⁅X + Y, X' + Y'⁆ ∈ LieAlgebra.derivedSeries ℝ N 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  have hbrY : B ⁅X + Y, X' + Y'⁆ Y = 0 := (B.mem_orthogonal_iff.mp hY) _ hbr_mem
  have hAX'Y : B (A X') Y = 0 := (B.mem_orthogonal_iff.mp hY) _ (hinvN' A hA X' hX')
  have hAY'X : B (A Y') X = 0 := by
    rw [hSymm.eq]
    exact (B.mem_orthogonal_iff.mp (hinvV A hA Y' hY')) X hX
  have hexp : B (⁅X + Y, X' + Y'⁆ + A (X' + Y')) (X + Y) =
      B ⁅X + Y, X' + Y'⁆ X + B ⁅X + Y, X' + Y'⁆ Y +
      B (A X') X + B (A X') Y + B (A Y') X + B (A Y') Y := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [hexp, hbrY, hAX'Y, hAY'X, hbr] at h0
  linarith

/-- Equation `eq:YXX1` (and `l:skewonn'` part (a)): $\langle [Y, X], X \rangle = 0$ for all
$Y \in \mathfrak{v} = (\mathfrak{n}')^\perp$ and $X \in \mathfrak{n}'$. -/
theorem geodesicOrbit_ortho_derived_skew {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {Y X : N} (hY : Y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hX : X ∈ LieAlgebra.derivedSeries ℝ N 1) :
    B ⁅Y, X⁆ X = 0 := by
  obtain ⟨A, hA, k, hgo⟩ := hGO X
  have h0 := hgo Y
  have hinvV : IsAdInvariant h (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :=
    isAdInvariant_orthogonal hh (isAdInvariant_derivedSeries_one h)
  have hXY_orth : B X Y = 0 := (B.mem_orthogonal_iff.mp hY) X hX
  have hAYX : B (A Y) X = 0 := by
    rw [hSymm.eq]
    exact (B.mem_orthogonal_iff.mp (hinvV A hA Y hY)) X hX
  rw [map_add, LinearMap.add_apply, hAYX, add_zero, hXY_orth, mul_zero] at h0
  have hsk : ⁅Y, X⁆ = -⁅X, Y⁆ := (lie_skew Y X).symm
  rw [hsk, map_neg, LinearMap.neg_apply, h0, neg_zero]

/-- Equation `eq:TXX1`: when $\mathfrak{n}$ is nilpotent and
$\langle \cdot, \cdot \rangle|_{\mathfrak{n}'}$ is nondegenerate,
$\langle [T, X], X \rangle = 0$ for all $T \in \mathfrak{n}$ and $X \in \mathfrak{n}'$. -/
theorem geodesicOrbit_derived_skew_self [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (T : N) {X : N} (hX : X ∈ LieAlgebra.derivedSeries ℝ N 1) :
    B ⁅T, X⁆ X = 0 := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have hcompl : IsCompl n' v := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
  have hv_gen : LieSubalgebra.lieSpan ℝ N (v : Set N) = ⊤ :=
    lieSpan_eq_top_of_sup_derivedSeries_eq_top (by rw [sup_comm]; exact hcompl.sup_eq_top)
  let S : LieSubalgebra ℝ N :=
    { toSubmodule := {
        carrier := {T : N | ∀ X ∈ n', B ⁅T, X⁆ X = 0}
        add_mem' := fun h1 h2 X hX ↦ by
          rw [add_lie, map_add, LinearMap.add_apply, h1 X hX, h2 X hX, add_zero]
        zero_mem' := fun X _ ↦ by simp
        smul_mem' := fun r T hT X hX ↦ by
          rw [smul_lie, map_smul, LinearMap.smul_apply, hT X hX, smul_zero] }
      lie_mem' := fun {T₁ T₂} h₁ h₂ X hX ↦ by
        have hpol : ∀ {T : N}, (∀ Z ∈ n', B ⁅T, Z⁆ Z = 0) →
            ∀ X₁ ∈ n', ∀ X₂ ∈ n', B ⁅T, X₁⁆ X₂ + B X₁ ⁅T, X₂⁆ = 0 := by
          intro T hT X₁ hX₁ X₂ hX₂
          have hsum := hT (X₁ + X₂) (n'.add_mem hX₁ hX₂)
          simp only [lie_add, map_add, LinearMap.add_apply, hT X₁ hX₁, hT X₂ hX₂,
            zero_add, add_zero] at hsum
          rw [hSymm.eq ⁅T, X₂⁆ X₁] at hsum
          linarith
        have hT₁X : ⁅T₁, X⁆ ∈ n' := by
          change ⁅T₁, X⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_zero]
          exact LieSubmodule.lie_mem_lie trivial trivial
        have hT₂X : ⁅T₂, X⁆ ∈ n' := by
          change ⁅T₂, X⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_zero]
          exact LieSubmodule.lie_mem_lie trivial trivial
        have hjac : ⁅⁅T₁, T₂⁆, X⁆ = ⁅T₁, ⁅T₂, X⁆⁆ - ⁅T₂, ⁅T₁, X⁆⁆ := by
          rw [lie_lie]
        rw [hjac, map_sub, LinearMap.sub_apply]
        have e1 := hpol h₁ ⁅T₂, X⁆ hT₂X X hX
        have e2 := hpol h₂ ⁅T₁, X⁆ hT₁X X hX
        have e3 := hSymm.eq ⁅T₂, X⁆ ⁅T₁, X⁆
        linarith }
  have hle : LieSubalgebra.lieSpan ℝ N (v : Set N) ≤ S := by
    rw [LieSubalgebra.lieSpan_le]
    intro Y hY Z hZ
    exact geodesicOrbit_ortho_derived_skew hSymm hh hGO hY hZ
  rw [hv_gen, top_le_iff] at hle
  have hTmem : T ∈ S := by rw [hle]; trivial
  exact hTmem X hX

/-- Polarized form of `eq:TXX1`: $\langle [T, X_1], X_2 \rangle + \langle X_1, [T, X_2] \rangle = 0$
for all $T \in \mathfrak{n}$ and $X_1, X_2 \in \mathfrak{n}'$. -/
theorem geodesicOrbit_derived_skew [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (T : N) {X₁ X₂ : N}
    (hX₁ : X₁ ∈ LieAlgebra.derivedSeries ℝ N 1) (hX₂ : X₂ ∈ LieAlgebra.derivedSeries ℝ N 1) :
    B ⁅T, X₁⁆ X₂ + B X₁ ⁅T, X₂⁆ = 0 := by
  have h1 := geodesicOrbit_derived_skew_self hSymm hnd' hh hGO T hX₁
  have h2 := geodesicOrbit_derived_skew_self hSymm hnd' hh hGO T hX₂
  have h12 := geodesicOrbit_derived_skew_self hSymm hnd' hh hGO T (Submodule.add_mem _ hX₁ hX₂)
  simp only [lie_add, map_add, LinearMap.add_apply, h1, h2, zero_add, add_zero] at h12
  rw [hSymm.eq ⁅T, X₂⁆ X₁] at h12
  linarith

/-- Equations `eq:AYY1` and `eq:AYX1`: when $\mathfrak{n}'$ is nondegenerate, for all
$X \in \mathfrak{n}'$ and $Y \in \mathfrak{v}$ with $X + Y$ non-null, there exists
$A \in \mathfrak{h}$ such that $\langle A(Y), Y' \rangle = \langle [Y, Y'], X \rangle$ for all
$Y' \in \mathfrak{v}$, and $A(X) + [Y, X] = 0$. -/
theorem geodesicOrbit_nondeg_split [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {X Y : N} (hX : X ∈ LieAlgebra.derivedSeries ℝ N 1)
    (hY : Y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hXY : B (X + Y) (X + Y) ≠ 0) :
    ∃ A ∈ h, (∀ Y' ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      B (A Y) Y' = B ⁅Y, Y'⁆ X) ∧ A X + ⁅Y, X⁆ = 0 := by
  obtain ⟨A, hA, heq⟩ := geodesicOrbit_nondeg_eq hSymm hh hGO hX hY hXY
  have hAskew : A.IsBilinSkew B := LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA)
  refine ⟨A, hA, ?_, ?_⟩
  · intro Y' hY'
    have h0 := heq 0 (Submodule.zero_mem _) Y' hY'
    simp only [map_zero, LinearMap.zero_apply, lie_zero, zero_add, add_zero] at h0
    have hXY' : B ⁅X, Y'⁆ X = 0 := by
      have hsk : ⁅X, Y'⁆ = -⁅Y', X⁆ := (lie_skew X Y').symm
      rw [hsk, map_neg, LinearMap.neg_apply,
        geodesicOrbit_ortho_derived_skew hSymm hh hGO hY' hX, neg_zero]
    rw [map_add, LinearMap.add_apply, hXY', zero_add] at h0
    have hskew : B (A Y') Y + B Y' (A Y) = 0 := (LieDerivation.isBilinSkew_iff.mp hAskew) Y' Y
    rw [hSymm.eq Y' (A Y)] at hskew
    linarith
  · have hmem : A X + ⁅Y, X⁆ ∈ LieAlgebra.derivedSeries ℝ N 1 := by
      refine Submodule.add_mem _ (isAdInvariant_derivedSeries_one h A hA X hX) ?_
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie trivial trivial
    have hker : (⟨A X + ⁅Y, X⁆, hmem⟩ :
        (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) ∈
        LinearMap.ker (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) := by
      rw [LinearMap.mem_ker]
      ext ⟨X', hX'⟩
      change B (A X + ⁅Y, X⁆) X' = 0
      have h0 := heq X' hX' 0 (Submodule.zero_mem _)
      simp only [map_zero, LinearMap.zero_apply, lie_zero, add_zero] at h0
      have hXX' : B ⁅X, X'⁆ X = 0 := by
        have hsk := geodesicOrbit_derived_skew hSymm hnd' hh hGO X hX' hX
        rw [lie_self, map_zero, add_zero] at hsk
        exact hsk
      have hYX' : B ⁅Y, X'⁆ X = -B X' ⁅Y, X⁆ := by
        have hsk := geodesicOrbit_derived_skew hSymm hnd' hh hGO Y hX' hX
        linarith
      have hAX' : B (A X') X = -B X' (A X) := by
        have hsk := (LieDerivation.isBilinSkew_iff.mp hAskew) X' X
        linarith
      rw [map_add, LinearMap.add_apply, hXX', zero_add] at h0
      rw [map_add, LinearMap.add_apply, hSymm.eq (A X) X', hSymm.eq ⁅Y, X⁆ X']
      linarith
    rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hnd'] at hker
    exact congrArg Subtype.val ((Submodule.mem_bot ℝ).mp hker)

/-- Remark `rem:n'def`: if $\langle \cdot, \cdot \rangle|_{\mathfrak{n}'}$ is definite (positive or
negative definite), then $[\mathfrak{n}, \mathfrak{n}'] = 0$, so $\mathfrak{n}$ is either abelian
or $2$-step nilpotent (regardless of the signature of $\langle \cdot, \cdot \rangle$ on
$\mathfrak{n}$). -/
theorem atMostTwoStep_of_definite_derived [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hdef : IsDefinite (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  rw [isLieAbelian_or_nilpotencyLength_eq_two_iff, lowerCentralSeries_two_eq_bot_iff]
  intro T y z
  have hX : ⁅y, z⁆ ∈ LieAlgebra.derivedSeries ℝ N 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  have hlie_mem : ∀ x ∈ n', ⁅T, x⁆ ∈ n' := fun _ _ ↦ by
    change ⁅T, _⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  let f : Module.End ℝ n' :=
    { toFun := fun x ↦ ⟨⁅T, x.1⁆, hlie_mem x.1 x.2⟩
      map_add' := fun a b ↦ Subtype.ext (lie_add T a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (lie_smul r T a.1) }
  have hf_skew : ∀ a b : n', B.restrict n' (f a) b + B.restrict n' a (f b) = 0 := fun a b ↦
    geodesicOrbit_derived_skew hSymm hdef.2.1 hh hGO T a.2 b.2
  have hf_nilp : IsNilpotent f := by
    obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) T
    refine ⟨k, ?_⟩
    ext ⟨x, hx⟩
    have hpow : ∀ m : ℕ, ((f ^ m) ⟨x, hx⟩).1 = ((LieModule.toEnd ℝ N N T) ^ m) x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change ⁅T, ((f ^ m) ⟨x, hx⟩).1⁆ = ⁅T, ((LieModule.toEnd ℝ N N T) ^ m) x⁆
        rw [ih]
    change ((f ^ k) ⟨x, hx⟩).1 = 0
    rw [hpow k, hk, LinearMap.zero_apply]
  have hf0 : f = 0 := by
    obtain ⟨k, hk⟩ := hf_nilp
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · rw [pow_zero] at hk
        ext a
        have ha : a = 0 := by simpa using LinearMap.congr_fun hk a
        simp [ha]
      · by_cases hk0 : k = 0
        · subst hk0; simpa using hk
        · have hstep : f ^ k = 0 := by
            ext a
            change ((f ^ k) a).1 = 0
            by_contra hfa
            have hfa' : (f ^ k) a ≠ 0 := fun h ↦ hfa (congrArg Subtype.val h)
            have h0 : B.restrict n' ((f ^ k) a) ((f ^ k) a) = 0 := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              have h1 := hf_skew ((f ^ k') a) ((f ^ (k' + 1)) a)
              have hleft : f ((f ^ k') a) = (f ^ (k' + 1)) a :=
                (by rw [pow_succ', mul_apply_eq_comp] : (f ^ (k' + 1)) a = f ((f ^ k') a)).symm
              have hright : f ((f ^ (k' + 1)) a) = 0 := by
                have h2 : f ((f ^ (k' + 1)) a) = (f ^ (k' + 1 + 1)) a :=
                  (by rw [pow_succ', mul_apply_eq_comp] :
                    (f ^ (k' + 1 + 1)) a = f ((f ^ (k' + 1)) a)).symm
                rw [h2, hk, LinearMap.zero_apply]
              rw [hleft, hright, map_zero, add_zero] at h1
              exact h1
            exact hdef.apply_self_ne_zero hfa' h0
          exact ih k (Nat.lt_succ_self k) hstep
  have h0 := LinearMap.congr_fun hf0 ⟨⁅y, z⁆, hX⟩
  exact congrArg Subtype.val h0

/-- Gordon's theorem (`[Gor, Theorem 2.2]`): every Riemannian geodesic orbit nilmanifold is
abelian or $2$-step nilpotent. -/
theorem atMostTwoStep_of_riemannian [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hR : IsRiemannianMetric B)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  have hpd : B.toQuadraticMap.PosDef := (isRiemannianMetric_iff_posDef hR.1).mp hR
  have hpd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).toQuadraticMap.PosDef :=
    fun x hx ↦ hpd x.1 (by simpa using hx)
  have hR' : IsRiemannianMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :=
    (isRiemannianMetric_iff_posDef (hR.1.restrict _)).mpr hpd'
  exact atMostTwoStep_of_definite_derived hR.1 hR'.isDefinite hh hGO

end NondegDerived

/-! ### Double-extension reduction pair and quotient metric Lie algebra (`l:de`) -/

section DoubleExtensionDefs

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- Conditions (i)–(iv) of Lemma `l:de` characterizing a double-extension reduction pair
$(\mathfrak{e}, \mathfrak{m}_1)$ of a metric nilpotent Lie algebra
$(\mathfrak{n}, B, \mathfrak{h})$. -/
def IsDoubleExtensionPair (B : BilinForm ℝ N) (h : LieSubalgebra ℝ (LieDerivation ℝ N N))
    (e m1 : Submodule ℝ N) : Prop :=
  e ≤ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ∧
  (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ m1 ∧
  IsAdInvariant h m1 ∧
  IsAdInvariant h e ∧
  (∀ x ∈ e, ∀ y ∈ m1, B x y = 0) ∧
  (∀ x ∈ e, ∀ y ∈ m1, ⁅x, y⁆ = 0) ∧
  Module.finrank ℝ m1 + Module.finrank ℝ e = Module.finrank ℝ N

theorem isDoubleExtensionPair_def (B : BilinForm ℝ N)
    (h : LieSubalgebra ℝ (LieDerivation ℝ N N)) (e m1 : Submodule ℝ N) :
    IsDoubleExtensionPair B h e m1 =
      (e ≤ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ∧
       (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ m1 ∧
       IsAdInvariant h m1 ∧
       IsAdInvariant h e ∧
       (∀ x ∈ e, ∀ y ∈ m1, B x y = 0) ∧
       (∀ x ∈ e, ∀ y ∈ m1, ⁅x, y⁆ = 0) ∧
       Module.finrank ℝ m1 + Module.finrank ℝ e = Module.finrank ℝ N) := by rfl

@[simp]
theorem isDoubleExtensionPair_iff {B : BilinForm ℝ N}
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} {e m1 : Submodule ℝ N} :
    IsDoubleExtensionPair B h e m1 ↔
      e ≤ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ∧
      (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ m1 ∧
      IsAdInvariant h m1 ∧
      IsAdInvariant h e ∧
      (∀ x ∈ e, ∀ y ∈ m1, B x y = 0) ∧
      (∀ x ∈ e, ∀ y ∈ m1, ⁅x, y⁆ = 0) ∧
      Module.finrank ℝ m1 + Module.finrank ℝ e = Module.finrank ℝ N := Iff.rfl

/-- Since $\mathfrak{n}' \le \mathfrak{m}_1$, the subspace $\mathfrak{m}_1$ is a Lie ideal of
$\mathfrak{n}$. -/
def doubleExtIdeal {B : BilinForm ℝ N} {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) : LieIdeal ℝ N where
  toSubmodule := m1
  lie_mem := fun {x y} _ ↦ hp.2.1 <| by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial

@[simp]
theorem coe_doubleExtIdeal {B : BilinForm ℝ N} {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    (doubleExtIdeal hp).toSubmodule = m1 := by rfl

/-- Since $\mathfrak{e} \le \mathfrak{m}_1$ and $[\mathfrak{e}, \mathfrak{m}_1] = 0$, the subspace
$\mathfrak{e}$ is a central Lie ideal of $\mathfrak{m}_1$. -/
def doubleExtCenterIdeal {B : BilinForm ℝ N} {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    LieIdeal ℝ (doubleExtIdeal hp) where
  toSubmodule := e.comap (doubleExtIdeal hp).toSubmodule.subtype
  lie_mem := fun {x y} hy ↦ by
    change ⁅x.1, y.1⁆ ∈ e
    have h0 : ⁅y.1, x.1⁆ = 0 := hp.2.2.2.2.2.1 y.1 hy x.1 x.2
    have hsk : ⁅x.1, y.1⁆ = -⁅y.1, x.1⁆ := (lie_skew x.1 y.1).symm
    rw [hsk, h0, neg_zero]
    exact e.zero_mem

@[simp]
theorem mem_doubleExtCenterIdeal_iff {B : BilinForm ℝ N}
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} {e m1 : Submodule ℝ N}
    (hp : IsDoubleExtensionPair B h e m1) (x : doubleExtIdeal hp) :
    x ∈ doubleExtCenterIdeal hp ↔ x.1 ∈ e := Iff.rfl

/-- The quotient Lie algebra $\mathfrak{m}_0 = \mathfrak{m}_1 / \mathfrak{e}$ of a double-extension
reduction pair. -/
abbrev doubleExtQuotient {B : BilinForm ℝ N} {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) : Type _ :=
  doubleExtIdeal hp ⧸ doubleExtCenterIdeal hp

/-- The bilinear form $\langle \cdot, \cdot \rangle_0$ on
$\mathfrak{m}_0 = \mathfrak{m}_1 / \mathfrak{e}$ induced from $B|_{\mathfrak{m}_1}$
(well-defined because $\langle \mathfrak{e}, \mathfrak{m}_1 \rangle = 0$). -/
def doubleExtQuotientForm {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} {e m1 : Submodule ℝ N}
    (hp : IsDoubleExtensionPair B h e m1) : BilinForm ℝ (doubleExtQuotient hp) :=
  let I : Submodule ℝ (doubleExtIdeal hp) := (doubleExtCenterIdeal hp).toSubmodule
  let B₁ : BilinForm ℝ (doubleExtIdeal hp) :=
    LinearMap.mk₂ ℝ (fun x y : doubleExtIdeal hp ↦ B x.1 y.1)
      (fun x₁ x₂ y ↦ by simp [map_add])
      (fun r x y ↦ by simp [map_smul])
      (fun x y₁ y₂ ↦ by simp [map_add])
      (fun r x y ↦ by simp [map_smul])
  let step1 : doubleExtIdeal hp →ₗ[ℝ] (doubleExtQuotient hp →ₗ[ℝ] ℝ) :=
    (Submodule.liftQ I B₁.flip (by
      intro y hy
      ext x
      change B x.1 y.1 = 0
      rw [hSymm.eq]
      exact hp.2.2.2.2.1 y.1 hy x.1 x.2)).flip
  Submodule.liftQ I step1 (by
    intro x hx
    ext y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      change B x.1 y.1 = 0
      exact hp.2.2.2.2.1 x.1 hx y.1 y.2)

@[simp]
theorem doubleExtQuotientForm_mk {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} {e m1 : Submodule ℝ N}
    (hp : IsDoubleExtensionPair B h e m1) (x y : doubleExtIdeal hp) :
    doubleExtQuotientForm hSymm hp (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) =
      B x.1 y.1 := by rfl

end DoubleExtensionDefs

end Papers.arxiv_2307_07937
