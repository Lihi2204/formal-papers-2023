module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov, "A topological perspective on singular canards
for critical sets with transverse intersections", arXiv:2304.10822 (v1),
https://arxiv.org/abs/2304.10822v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Defs

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Planar Polynomial Vector Fields, Critical Varieties, and Transverse Intersections

This module establishes the algebraic-geometric and differential-geometric foundations for
two-dimensional real polynomial slow-fast vector fields `X = X₀ + ε X₁` and their critical
varieties `𝒞 = {p ∈ ℝ² | X₀(p) = 0} = V(A) ∩ V(B)`.

## Main declarations

- **Planar polynomial evaluation and critical varieties**:
  - `Papers.arxiv_2304_10822.evalPlane`, `Papers.arxiv_2304_10822.PlanarPolyVF`,
    `Papers.arxiv_2304_10822.PlanarPolyVF.eval`, `Papers.arxiv_2304_10822.zeroLocus`,
    `Papers.arxiv_2304_10822.criticalVariety`,
    `Papers.arxiv_2304_10822.criticalVariety_eq_inter`.
- **Common components, real dimension 1, and singular perturbations**:
  - `Papers.arxiv_2304_10822.HasCommonComponent`,
    `Papers.arxiv_2304_10822.hasCommonComponent_iff_exists_associated`,
    `Papers.arxiv_2304_10822.HasRealDimOne`, `Papers.arxiv_2304_10822.IsSingularPerturbation`,
    `Papers.arxiv_2304_10822.interior_zeroLocus_eq_empty`,
    `Papers.arxiv_2304_10822.isSingularPerturbation_iff`,
    `Papers.arxiv_2304_10822.isSingularPerturbation_only_if`.
- **Exterior product, polynomial gradients, tangent lines, and transversality**:
  - `Papers.arxiv_2304_10822.wedge2`, `Papers.arxiv_2304_10822.wedge2_eq_zero_iff_collinear`,
    `Papers.arxiv_2304_10822.polyGrad`, `Papers.arxiv_2304_10822.polyGrad_mul`,
    `Papers.arxiv_2304_10822.polyGrad_finset_prod`,
    `Papers.arxiv_2304_10822.contDiff_evalPlane`,
    `Papers.arxiv_2304_10822.hasFDerivAt_evalPlane`,
    `Papers.arxiv_2304_10822.polyTangentVec`, `Papers.arxiv_2304_10822.polyTangentLine`,
    `Papers.arxiv_2304_10822.mem_polyTangentLine_iff`,
    `Papers.arxiv_2304_10822.wedge2_polyTangentVec_eq_zero_iff`.
- **Smooth points, singular loci, pairwise transversality, and embedded submanifolds**:
  - `Papers.arxiv_2304_10822.IsSmoothPoint`, `Papers.arxiv_2304_10822.singularLocus`,
    `Papers.arxiv_2304_10822.IsTransverseAt`,
    `Papers.arxiv_2304_10822.IsTransverseAt.isSmoothPoint_left`,
    `Papers.arxiv_2304_10822.IsTransverseAt.isSmoothPoint_right`,
    `Papers.arxiv_2304_10822.IsTransverseAt.mem_singularLocus_mul`,
    `Papers.arxiv_2304_10822.IsTransverseAt.inf_polyTangentLine_eq_bot`,
    `Papers.arxiv_2304_10822.IsTransverseAt.sup_polyTangentLine_eq_top`,
    `Papers.arxiv_2304_10822.IsTransverseAt.isolated_inter`,
    `Papers.arxiv_2304_10822.IsPairwiseTransverseAt`,
    `Papers.arxiv_2304_10822.singularLocus_finset_prod_inter`,
    `Papers.arxiv_2304_10822.isEmbeddedSubmanifold_zeroLocus_inter_open`,
    `Papers.arxiv_2304_10822.submanifoldTangentSubspace_zeroLocus_inter_open`.

## Source correspondence

- `sections/stratification.tex` (Section 2, `arXiv:2304.10822v1`):
  - Planar polynomial vector field `X₀ = (A, B)` and critical variety `𝒞 = V(A) ∩ V(B)`:
    `Papers.arxiv_2304_10822.PlanarPolyVF`, `Papers.arxiv_2304_10822.zeroLocus`,
    `Papers.arxiv_2304_10822.criticalVariety`.
  - Common component definition: `Papers.arxiv_2304_10822.HasCommonComponent`,
    `Papers.arxiv_2304_10822.hasCommonComponent_iff_exists_associated`.
  - Singular perturbation definition: `Papers.arxiv_2304_10822.HasRealDimOne`,
    `Papers.arxiv_2304_10822.IsSingularPerturbation`.
  - Characterization of singular perturbations via common components or standard form:
    `Papers.arxiv_2304_10822.isSingularPerturbation_iff`,
    `Papers.arxiv_2304_10822.isSingularPerturbation_only_if`.
  - Transverse and pairwise transverse intersections and singular locus
    of a finite product of curves: `Papers.arxiv_2304_10822.IsTransverseAt`,
    `Papers.arxiv_2304_10822.IsPairwiseTransverseAt`,
    `Papers.arxiv_2304_10822.singularLocus_finset_prod_inter`,
    `Papers.arxiv_2304_10822.isEmbeddedSubmanifold_zeroLocus_inter_open`.

## Formalization Notes

None.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2304_10822

/-! ### 1. Planar polynomial evaluation, vector fields, and zero loci -/

/-- Evaluate a real bivariate polynomial `f ∈ ℝ[X₀, X₁]` at a planar point `p = (x, y) ∈ ℝ²`. -/
@[expose] def evalPlane (p : ℝ × ℝ) (f : MvPolynomial (Fin 2) ℝ) : ℝ :=
  MvPolynomial.eval ![p.1, p.2] f

/-- Defining formula for `evalPlane`. -/
theorem evalPlane_def (p : ℝ × ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    evalPlane p f = MvPolynomial.eval ![p.1, p.2] f :=
  rfl

@[simp]
theorem evalPlane_zero (p : ℝ × ℝ) : evalPlane p 0 = 0 := by
  simp [evalPlane]

@[simp]
theorem evalPlane_one (p : ℝ × ℝ) : evalPlane p 1 = 1 := by
  simp [evalPlane]

@[simp]
theorem evalPlane_C (p : ℝ × ℝ) (c : ℝ) : evalPlane p (MvPolynomial.C c) = c := by
  simp [evalPlane]

@[simp]
theorem evalPlane_X_zero (p : ℝ × ℝ) : evalPlane p (MvPolynomial.X 0) = p.1 := by
  simp [evalPlane]

@[simp]
theorem evalPlane_X_one (p : ℝ × ℝ) : evalPlane p (MvPolynomial.X 1) = p.2 := by
  simp [evalPlane]

@[simp]
theorem evalPlane_add (p : ℝ × ℝ) (f g : MvPolynomial (Fin 2) ℝ) :
    evalPlane p (f + g) = evalPlane p f + evalPlane p g := by
  simp [evalPlane]

@[simp]
theorem evalPlane_sub (p : ℝ × ℝ) (f g : MvPolynomial (Fin 2) ℝ) :
    evalPlane p (f - g) = evalPlane p f - evalPlane p g := by
  simp [evalPlane]

@[simp]
theorem evalPlane_mul (p : ℝ × ℝ) (f g : MvPolynomial (Fin 2) ℝ) :
    evalPlane p (f * g) = evalPlane p f * evalPlane p g := by
  simp [evalPlane]

@[simp]
theorem evalPlane_neg (p : ℝ × ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    evalPlane p (-f) = -evalPlane p f := by
  simp [evalPlane]

@[simp]
theorem evalPlane_pow (p : ℝ × ℝ) (f : MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    evalPlane p (f ^ n) = evalPlane p f ^ n := by
  simp [evalPlane]

@[simp]
theorem evalPlane_finset_prod {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin 2) ℝ)
    (p : ℝ × ℝ) :
    evalPlane p (∏ i ∈ s, F i) = ∏ i ∈ s, evalPlane p (F i) := by
  simp [evalPlane]

/-- A planar real polynomial vector field `X₀ = A ∂/∂x + B ∂/∂y` given by its two polynomial
components `A, B ∈ ℝ[X₀, X₁]`. -/
@[ext]
structure PlanarPolyVF where
  /-- First (horizontal) polynomial component `A`. -/
  A : MvPolynomial (Fin 2) ℝ
  /-- Second (vertical) polynomial component `B`. -/
  B : MvPolynomial (Fin 2) ℝ

/-- Evaluate a planar polynomial vector field `X₀ = (A, B)` at `p ∈ ℝ²`. -/
@[expose] def PlanarPolyVF.eval (X₀ : PlanarPolyVF) (p : ℝ × ℝ) : ℝ × ℝ :=
  (evalPlane p X₀.A, evalPlane p X₀.B)

/-- Defining formula for `PlanarPolyVF.eval`. -/
theorem PlanarPolyVF.eval_def (X₀ : PlanarPolyVF) (p : ℝ × ℝ) :
    X₀.eval p = (evalPlane p X₀.A, evalPlane p X₀.B) :=
  rfl

@[simp]
theorem PlanarPolyVF.eval_fst (X₀ : PlanarPolyVF) (p : ℝ × ℝ) :
    (X₀.eval p).1 = evalPlane p X₀.A :=
  rfl

@[simp]
theorem PlanarPolyVF.eval_snd (X₀ : PlanarPolyVF) (p : ℝ × ℝ) :
    (X₀.eval p).2 = evalPlane p X₀.B :=
  rfl

/-- The real affine zero locus `V(f) = {p ∈ ℝ² | f(p) = 0}` of a planar polynomial `f`. -/
@[expose] def zeroLocus (f : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {p | evalPlane p f = 0}

/-- Defining formula for `zeroLocus`. -/
theorem zeroLocus_def (f : MvPolynomial (Fin 2) ℝ) :
    zeroLocus f = {p | evalPlane p f = 0} :=
  rfl

@[simp]
theorem mem_zeroLocus {f : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ} :
    p ∈ zeroLocus f ↔ evalPlane p f = 0 :=
  Iff.rfl

/-- The zero locus of a product of two polynomials is the union of their zero loci. -/
theorem zeroLocus_mul (f g : MvPolynomial (Fin 2) ℝ) :
    zeroLocus (f * g) = zeroLocus f ∪ zeroLocus g := by
  ext p
  simp [mul_eq_zero]

/-- The zero locus of a finite product of polynomials is the union of their zero loci. -/
theorem zeroLocus_finset_prod {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin 2) ℝ) :
    zeroLocus (∏ i ∈ s, F i) = ⋃ i ∈ s, zeroLocus (F i) := by
  ext p
  simp [Finset.prod_eq_zero_iff]

@[simp]
theorem zeroLocus_zero : zeroLocus (0 : MvPolynomial (Fin 2) ℝ) = Set.univ := by
  ext p
  simp

/-- Divisibility of polynomials induces inclusion of their real zero loci. -/
theorem zeroLocus_subset_of_dvd {f g : MvPolynomial (Fin 2) ℝ} (h : f ∣ g) :
    zeroLocus f ⊆ zeroLocus g := by
  rcases h with ⟨q, rfl⟩
  rw [zeroLocus_mul]
  exact subset_union_left

/-- Associated polynomials have identical real zero loci. -/
theorem zeroLocus_eq_of_associated {f g : MvPolynomial (Fin 2) ℝ} (h : Associated f g) :
    zeroLocus f = zeroLocus g :=
  subset_antisymm (zeroLocus_subset_of_dvd h.dvd) (zeroLocus_subset_of_dvd h.symm.dvd)

/-- The critical variety `𝒞 = {p ∈ ℝ² | X₀(p) = 0}` of a planar polynomial vector field `X₀`. -/
@[expose] def criticalVariety (X₀ : PlanarPolyVF) : Set (ℝ × ℝ) :=
  {p | X₀.eval p = 0}

/-- Defining formula for `criticalVariety`. -/
theorem criticalVariety_def (X₀ : PlanarPolyVF) :
    criticalVariety X₀ = {p | X₀.eval p = 0} :=
  rfl

@[simp]
theorem mem_criticalVariety {X₀ : PlanarPolyVF} {p : ℝ × ℝ} :
    p ∈ criticalVariety X₀ ↔ X₀.eval p = 0 :=
  Iff.rfl

/-- The critical variety of `X₀ = (A, B)` is the intersection `V(A) ∩ V(B)`. -/
theorem criticalVariety_eq_inter (X₀ : PlanarPolyVF) :
    criticalVariety X₀ = zeroLocus X₀.A ∩ zeroLocus X₀.B := by
  ext p
  simp [PlanarPolyVF.eval_def, Prod.mk_eq_zero]

/-! ### 2. Smoothness and Fréchet derivative of planar polynomial evaluation -/

/-- The planar polynomial evaluation map `q ↦ evalPlane q f` is `C^n` for every regularity order
`n : WithTop ℕ∞` (including `C^∞` and `C^ω`). -/
theorem contDiff_evalPlane (f : MvPolynomial (Fin 2) ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ evalPlane q f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simpa only [evalPlane_C] using contDiff_const
  | add f g hf hg =>
    simpa only [evalPlane_add] using hf.add hg
  | mul_X f i hf =>
    fin_cases i
    · change ContDiff ℝ n fun q : ℝ × ℝ ↦ evalPlane q (f * MvPolynomial.X 0)
      simpa only [evalPlane_mul, evalPlane_X_zero] using hf.mul contDiff_fst
    · change ContDiff ℝ n fun q : ℝ × ℝ ↦ evalPlane q (f * MvPolynomial.X 1)
      simpa only [evalPlane_mul, evalPlane_X_one] using hf.mul contDiff_snd

/-- Planar polynomial evaluation is continuous. -/
theorem continuous_evalPlane (f : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ evalPlane q f) :=
  (contDiff_evalPlane f 0).continuous

/-- Every planar algebraic zero locus `V(f)` is closed in `ℝ²`. -/
theorem isClosed_zeroLocus (f : MvPolynomial (Fin 2) ℝ) : IsClosed (zeroLocus f) :=
  isClosed_eq (continuous_evalPlane f) continuous_const

/-! ### 3. Common components, real dimension 1, and singular perturbations -/

/-- Two planar polynomials `A` and `B` have a common component if they share an irreducible
factor in `ℝ[X₀, X₁]`. -/
def HasCommonComponent (A B : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧ F ∣ A ∧ F ∣ B

/-- Defining characterization of `HasCommonComponent`. -/
theorem hasCommonComponent_def (A B : MvPolynomial (Fin 2) ℝ) :
    HasCommonComponent A B ↔
      ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧ F ∣ A ∧ F ∣ B :=
  Iff.rfl

/-- `A` and `B` have a common component if and only if they have associated irreducible factors. -/
theorem hasCommonComponent_iff_exists_associated (A B : MvPolynomial (Fin 2) ℝ) :
    HasCommonComponent A B ↔
      ∃ A_k B_l : MvPolynomial (Fin 2) ℝ,
        Irreducible A_k ∧ Irreducible B_l ∧ A_k ∣ A ∧ B_l ∣ B ∧ Associated A_k B_l := by
  constructor
  · rintro ⟨F, hF, hFA, hFB⟩
    exact ⟨F, F, hF, hF, hFA, hFB, Associated.refl F⟩
  · rintro ⟨A_k, B_l, hAk, _, hAkA, hBlB, hassoc⟩
    exact ⟨A_k, hAk, hAkA, dvd_trans hassoc.dvd hBlB⟩

/-- A planar subset `S ⊆ ℝ²` has real dimension 1 (in the algebraic curve sense used for planar
critical varieties) if it is infinite and has empty interior in `ℝ²`. -/
def HasRealDimOne (S : Set (ℝ × ℝ)) : Prop :=
  S.Infinite ∧ interior S = ∅

/-- Defining characterization of `HasRealDimOne`. -/
theorem hasRealDimOne_def (S : Set (ℝ × ℝ)) :
    HasRealDimOne S ↔ S.Infinite ∧ interior S = ∅ :=
  Iff.rfl

/-- A planar polynomial vector field `X₀` defines a singular perturbation problem if its critical
variety has real dimension 1. -/
def IsSingularPerturbation (X₀ : PlanarPolyVF) : Prop :=
  HasRealDimOne (criticalVariety X₀)

/-- Defining characterization of `IsSingularPerturbation`. -/
theorem isSingularPerturbation_def (X₀ : PlanarPolyVF) :
    IsSingularPerturbation X₀ ↔ HasRealDimOne (criticalVariety X₀) :=
  Iff.rfl

/-- The real zero locus of a nonzero bivariate real polynomial has empty interior in `ℝ²`. -/
theorem interior_zeroLocus_eq_empty {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    interior (zeroLocus f) = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hmem : zeroLocus f ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let s : Fin 2 → Set ℝ := ![Set.Ioo (p.1 - ε) (p.1 + ε), Set.Ioo (p.2 - ε) (p.2 + ε)]
  have hs_inf : ∀ i : Fin 2, (s i).Infinite := by
    intro i
    fin_cases i
    · exact Set.Ioo_infinite (by linarith)
    · exact Set.Ioo_infinite (by linarith)
  have hf_zero : f = 0 := by
    refine MvPolynomial.funext_set s hs_inf fun x hx ↦ ?_
    have h0 : x 0 ∈ Set.Ioo (p.1 - ε) (p.1 + ε) := hx 0 (Set.mem_univ 0)
    have h1 : x 1 ∈ Set.Ioo (p.2 - ε) (p.2 + ε) := hx 1 (Set.mem_univ 1)
    have hdist0 : dist (x 0) p.1 < ε := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
    have hdist1 : dist (x 1) p.2 < ε := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hball_pt : (x 0, x 1) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hdist0 hdist1
    have hzero : evalPlane (x 0, x 1) f = 0 := hball hball_pt
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by
      funext i
      fin_cases i <;> rfl
    simpa only [evalPlane_def, hvec, map_zero] using hzero
  exact hf hf_zero

private lemma finite_inter_zeroLocus_of_isRelPrime {f g : MvPolynomial (Fin 2) ℝ}
    (hfg : IsRelPrime f g) : (zeroLocus f ∩ zeroLocus g).Finite := by
  have hfin := MvPolynomial.IsRelPrime.finite_commonAffineZeros ℝ hfg
  let φ : (ℝ × ℝ) → (Fin 2 → ℝ) := fun p ↦ ![p.1, p.2]
  have hφ_inj : Function.Injective φ := fun p q hpq ↦ by
    apply Prod.ext
    · simpa [φ] using congrFun hpq 0
    · simpa [φ] using congrFun hpq 1
  refine hfin.preimage hφ_inj.injOn |>.subset ?_
  intro p ⟨hpf, hpg⟩
  exact ⟨by simpa [φ, evalPlane_def, MvPolynomial.aeval_eq_eval] using hpf,
    by simpa [φ, evalPlane_def, MvPolynomial.aeval_eq_eval] using hpg⟩

private lemma zeroLocus_subset_biUnion_factors {f : MvPolynomial (Fin 2) ℝ}
    {s : Multiset (MvPolynomial (Fin 2) ℝ)} (hassoc : Associated s.prod f) :
    zeroLocus f = ⋃ q ∈ s, zeroLocus q := by
  rw [← zeroLocus_eq_of_associated hassoc]
  ext p
  simp only [mem_zeroLocus, evalPlane_def, map_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.mem_map, mem_iUnion, exists_prop]

private lemma zeroLocus_unit_eq_empty {u : MvPolynomial (Fin 2) ℝ} (hu : IsUnit u) :
    zeroLocus u = ∅ := by
  rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
  ext p
  simp only [mem_zeroLocus, mem_empty_iff_false, iff_false]
  intro hp
  have h1 := congrArg (evalPlane p) hv
  simp [hp] at h1

private lemma exists_irreducible_common_factor_infinite {A B : MvPolynomial (Fin 2) ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hinf : (zeroLocus A ∩ zeroLocus B).Infinite) :
    ∃ F : MvPolynomial (Fin 2) ℝ,
      Irreducible F ∧ F ∣ A ∧ F ∣ B ∧ (zeroLocus F).Infinite := by
  obtain ⟨sA, hsA_irr, hsA_prod⟩ := WfDvdMonoid.exists_factors A hA
  obtain ⟨sB, hsB_irr, hsB_prod⟩ := WfDvdMonoid.exists_factors B hB
  have hA_eq := zeroLocus_subset_biUnion_factors hsA_prod
  have hB_eq := zeroLocus_subset_biUnion_factors hsB_prod
  have hcov : zeroLocus A ∩ zeroLocus B ⊆
      ⋃ p ∈ (sA.toFinset ×ˢ sB.toFinset), (zeroLocus p.1 ∩ zeroLocus p.2) := by
    intro x ⟨hxA, hxB⟩
    rw [hA_eq, mem_iUnion] at hxA
    rcases hxA with ⟨a, ha⟩
    rw [mem_iUnion] at ha
    rcases ha with ⟨hasA, hxa⟩
    rw [hB_eq, mem_iUnion] at hxB
    rcases hxB with ⟨b, hb⟩
    rw [mem_iUnion] at hb
    rcases hb with ⟨hbsB, hxb⟩
    refine mem_iUnion.mpr ⟨(a, b), mem_iUnion.mpr ⟨?_, ⟨hxa, hxb⟩⟩⟩
    exact Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hasA, Multiset.mem_toFinset.mpr hbsB⟩
  have hnot_all_fin : ¬ ∀ p ∈ (sA.toFinset ×ˢ sB.toFinset),
      (zeroLocus p.1 ∩ zeroLocus p.2).Finite := by
    intro hall
    exact hinf ((Finset.finite_toSet _).biUnion hall |>.subset hcov)
  push Not at hnot_all_fin
  obtain ⟨⟨a, b⟩, hab_mem, hab_inf⟩ := hnot_all_fin
  rw [Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_toFinset] at hab_mem
  have ha_irr : Irreducible a := hsA_irr a hab_mem.1
  have hb_irr : Irreducible b := hsB_irr b hab_mem.2
  have hnot_rel : ¬ IsRelPrime a b := fun hrel ↦
    hab_inf (finite_inter_zeroLocus_of_isRelPrime hrel)
  have hdvd_ab : a ∣ b := by
    by_contra hndvd
    apply hnot_rel
    intro d hda hdb
    rcases hda with ⟨c, hc⟩
    rcases ha_irr.isUnit_or_isUnit hc with hu | hc_unit
    · exact hu
    · rcases hc_unit with ⟨u, rfl⟩
      exact (hndvd (dvd_trans (show a ∣ d from
        ⟨(u⁻¹ : _), by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩) hdb)).elim
  have haA : a ∣ A := dvd_trans (Multiset.dvd_prod hab_mem.1) hsA_prod.dvd
  have haB : a ∣ B := dvd_trans hdvd_ab (dvd_trans (Multiset.dvd_prod hab_mem.2) hsB_prod.dvd)
  exact ⟨a, ha_irr, haA, haB, hab_inf.mono inter_subset_left⟩

/-- **Characterization of planar singular perturbations.** A planar polynomial vector field
`X₀ = (A, B)` defines a singular perturbation (`dim(𝒞) = 1`) if and only if either `A` and `B`
are both nonzero and share an irreducible common component `F` whose real zero locus has real
dimension 1, or one component vanishes identically while the other has a 1-dimensional zero
locus. -/
theorem isSingularPerturbation_iff (X₀ : PlanarPolyVF) :
    IsSingularPerturbation X₀ ↔
      (X₀.A ≠ 0 ∧ X₀.B ≠ 0 ∧
        ∃ F : MvPolynomial (Fin 2) ℝ,
          Irreducible F ∧ F ∣ X₀.A ∧ F ∣ X₀.B ∧ HasRealDimOne (zeroLocus F)) ∨
      (X₀.A = 0 ∧ HasRealDimOne (zeroLocus X₀.B)) ∨
      (X₀.B = 0 ∧ HasRealDimOne (zeroLocus X₀.A)) := by
  rw [isSingularPerturbation_def, criticalVariety_eq_inter]
  constructor
  · rintro ⟨hinf, hint⟩
    by_cases hA : X₀.A = 0
    · right; left
      rw [hA, zeroLocus_zero, univ_inter] at hinf hint
      exact ⟨hA, hinf, hint⟩
    · by_cases hB : X₀.B = 0
      · right; right
        rw [hB, zeroLocus_zero, inter_univ] at hinf hint
        exact ⟨hB, hinf, hint⟩
      · left
        obtain ⟨F, hF_irr, hFA, hFB, hF_inf⟩ :=
          exists_irreducible_common_factor_infinite hA hB hinf
        exact ⟨hA, hB, F, hF_irr, hFA, hFB, hF_inf, interior_zeroLocus_eq_empty hF_irr.ne_zero⟩
  · rintro (⟨hA, _, F, _, hFA, hFB, hF_inf, _⟩ | ⟨hA, hB_dim⟩ | ⟨hB, hA_dim⟩)
    · refine ⟨hF_inf.mono (subset_inter (zeroLocus_subset_of_dvd hFA)
        (zeroLocus_subset_of_dvd hFB)), ?_⟩
      exact eq_empty_of_subset_empty ((interior_mono inter_subset_left).trans_eq
        (interior_zeroLocus_eq_empty hA))
    · rw [hA, zeroLocus_zero, univ_inter]
      exact hB_dim
    · rw [hB, zeroLocus_zero, inter_univ]
      exact hA_dim

/-- Necessary condition for a planar singular perturbation: either `A` and `B` are nonzero with an
irreducible common component of real dimension 1, or one component vanishes identically and the
other has a 1-dimensional real zero locus. -/
theorem isSingularPerturbation_only_if {X₀ : PlanarPolyVF} (h : IsSingularPerturbation X₀) :
    (X₀.A ≠ 0 ∧ X₀.B ≠ 0 ∧
      ∃ F : MvPolynomial (Fin 2) ℝ,
        Irreducible F ∧ F ∣ X₀.A ∧ F ∣ X₀.B ∧ HasRealDimOne (zeroLocus F)) ∨
    (X₀.A = 0 ∧ HasRealDimOne (zeroLocus X₀.B)) ∨
    (X₀.B = 0 ∧ HasRealDimOne (zeroLocus X₀.A)) :=
  (isSingularPerturbation_iff X₀).mp h

/-! ### 4. Two-dimensional exterior product, polynomial gradient, and tangent lines -/

/-- The planar exterior product (2×2 determinant) `u ∧ v = u₁ v₂ - u₂ v₁` on `ℝ²`. -/
@[expose] def wedge2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Defining formula for `wedge2`. -/
theorem wedge2_def (u v : ℝ × ℝ) : wedge2 u v = u.1 * v.2 - u.2 * v.1 :=
  rfl

@[simp]
theorem wedge2_self (u : ℝ × ℝ) : wedge2 u u = 0 := by
  simp [wedge2, mul_comm]

theorem wedge2_anticomm (u v : ℝ × ℝ) : wedge2 u v = -wedge2 v u := by
  simp only [wedge2]
  ring

@[simp]
theorem wedge2_zero_left (v : ℝ × ℝ) : wedge2 0 v = 0 := by
  simp [wedge2]

@[simp]
theorem wedge2_zero_right (u : ℝ × ℝ) : wedge2 u 0 = 0 := by
  simp [wedge2]

@[simp]
theorem wedge2_add_left (u₁ u₂ v : ℝ × ℝ) :
    wedge2 (u₁ + u₂) v = wedge2 u₁ v + wedge2 u₂ v := by
  simp only [wedge2, Prod.fst_add, Prod.snd_add]
  ring

@[simp]
theorem wedge2_add_right (u v₁ v₂ : ℝ × ℝ) :
    wedge2 u (v₁ + v₂) = wedge2 u v₁ + wedge2 u v₂ := by
  simp only [wedge2, Prod.fst_add, Prod.snd_add]
  ring

@[simp]
theorem wedge2_sub_left (u₁ u₂ v : ℝ × ℝ) :
    wedge2 (u₁ - u₂) v = wedge2 u₁ v - wedge2 u₂ v := by
  simp only [wedge2, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp]
theorem wedge2_sub_right (u v₁ v₂ : ℝ × ℝ) :
    wedge2 u (v₁ - v₂) = wedge2 u v₁ - wedge2 u v₂ := by
  simp only [wedge2, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp]
theorem wedge2_smul_left (c : ℝ) (u v : ℝ × ℝ) :
    wedge2 (c • u) v = c * wedge2 u v := by
  simp only [wedge2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

@[simp]
theorem wedge2_smul_right (c : ℝ) (u v : ℝ × ℝ) :
    wedge2 u (c • v) = c * wedge2 u v := by
  simp only [wedge2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

@[simp]
theorem wedge2_neg_left (u v : ℝ × ℝ) : wedge2 (-u) v = -wedge2 u v := by
  simp only [wedge2, Prod.fst_neg, Prod.snd_neg]
  ring

@[simp]
theorem wedge2_neg_right (u v : ℝ × ℝ) : wedge2 u (-v) = -wedge2 u v := by
  simp only [wedge2, Prod.fst_neg, Prod.snd_neg]
  ring

/-- For a nonzero planar vector `v ≠ 0`, `wedge2 u v = 0` if and only if `u` is a scalar multiple
of `v`. -/
theorem wedge2_eq_zero_iff_collinear {u v : ℝ × ℝ} (hv : v ≠ 0) :
    wedge2 u v = 0 ↔ ∃ c : ℝ, u = c • v := by
  constructor
  · intro h
    have hdet : u.1 * v.2 = u.2 * v.1 := sub_eq_zero.mp h
    by_cases hv1 : v.1 ≠ 0
    · refine ⟨u.1 / v.1, Prod.ext ?_ ?_⟩
      · simp [div_mul_cancel₀ _ hv1]
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp [hv1]
        linarith
    · push Not at hv1
      have hv2 : v.2 ≠ 0 := fun hv2 ↦ hv (Prod.ext hv1 hv2)
      refine ⟨u.2 / v.2, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul, hv1, mul_zero]
        have : u.1 * v.2 = 0 := by simpa [hv1] using hdet
        exact (mul_eq_zero.mp this).resolve_right hv2
      · simp [div_mul_cancel₀ _ hv2]
  · rintro ⟨c, rfl⟩
    simp

/-- The formal polynomial gradient `∇f(p) = (∂f/∂x (p), ∂f/∂y (p))` of a bivariate polynomial `f`
at `p ∈ ℝ²`. -/
@[expose] noncomputable def polyGrad (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (evalPlane p (MvPolynomial.pderiv 0 f), evalPlane p (MvPolynomial.pderiv 1 f))

/-- Defining formula for `polyGrad`. -/
theorem polyGrad_def (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    polyGrad f p = (evalPlane p (MvPolynomial.pderiv 0 f), evalPlane p (MvPolynomial.pderiv 1 f)) :=
  rfl

@[simp]
theorem polyGrad_fst (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    (polyGrad f p).1 = evalPlane p (MvPolynomial.pderiv 0 f) :=
  rfl

@[simp]
theorem polyGrad_snd (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    (polyGrad f p).2 = evalPlane p (MvPolynomial.pderiv 1 f) :=
  rfl

@[simp]
theorem polyGrad_C (c : ℝ) (p : ℝ × ℝ) : polyGrad (MvPolynomial.C c) p = 0 := by
  simp [polyGrad]

@[simp]
theorem polyGrad_X_zero (p : ℝ × ℝ) : polyGrad (MvPolynomial.X 0) p = (1, 0) := by
  simp [polyGrad]

@[simp]
theorem polyGrad_X_one (p : ℝ × ℝ) : polyGrad (MvPolynomial.X 1) p = (0, 1) := by
  simp [polyGrad]

@[simp]
theorem polyGrad_add (f g : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    polyGrad (f + g) p = polyGrad f p + polyGrad g p := by
  apply Prod.ext <;> simp [polyGrad]

/-- Product rule for `polyGrad`. -/
theorem polyGrad_mul (f g : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    polyGrad (f * g) p = evalPlane p g • polyGrad f p + evalPlane p f • polyGrad g p := by
  apply Prod.ext
  · simp only [polyGrad, MvPolynomial.pderiv_mul, evalPlane_add, evalPlane_mul,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [polyGrad, MvPolynomial.pderiv_mul, evalPlane_add, evalPlane_mul,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

/-- Finite product rule for `polyGrad`. -/
theorem polyGrad_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    polyGrad (∏ i ∈ s, F i) p =
      ∑ i ∈ s, (∏ j ∈ s.erase i, evalPlane p (F j)) • polyGrad (F i) p := by
  induction s using Finset.induction_on with
  | empty =>
    simp [polyGrad]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, polyGrad_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      evalPlane_finset_prod, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), smul_smul]

/-- The linear functional `v ↦ ∇f(p) · v` representing the Fréchet derivative of `evalPlane · f`
at `p`. -/
@[expose] noncomputable def evalPlaneDeriv (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  (polyGrad f p).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (polyGrad f p).2 • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp]
theorem evalPlaneDeriv_apply (f : MvPolynomial (Fin 2) ℝ) (p v : ℝ × ℝ) :
    evalPlaneDeriv f p v = (polyGrad f p).1 * v.1 + (polyGrad f p).2 * v.2 := by
  simp [evalPlaneDeriv]

/-- The Fréchet derivative of `q ↦ evalPlane q f` at `p` is the dot product with `polyGrad f p`. -/
theorem hasFDerivAt_evalPlane (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ evalPlane q f) (evalPlaneDeriv f p) p := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h0 : evalPlaneDeriv (MvPolynomial.C c) p = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp
    rw [h0]
    simpa only [evalPlane_C] using hasFDerivAt_const c p
  | add f g hf hg =>
    have hadd : evalPlaneDeriv (f + g) p = evalPlaneDeriv f p + evalPlaneDeriv g p := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [evalPlaneDeriv_apply, polyGrad_add, Prod.fst_add, Prod.snd_add, add_apply]
      ring
    rw [hadd]
    simpa only [evalPlane_add] using hf.fun_add hg
  | mul_X f i hf =>
    fin_cases i
    · have hmul : evalPlaneDeriv (f * MvPolynomial.X 0) p =
          evalPlane p f • ContinuousLinearMap.fst ℝ ℝ ℝ +
            p.1 • evalPlaneDeriv f p := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [evalPlaneDeriv_apply, polyGrad_mul, polyGrad_X_zero, evalPlane_X_zero,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          add_apply, smul_apply, ContinuousLinearMap.coe_fst']
        ring
      change HasFDerivAt (fun q : ℝ × ℝ ↦ evalPlane q (f * MvPolynomial.X 0))
        (evalPlaneDeriv (f * MvPolynomial.X 0) p) p
      rw [hmul]
      simpa only [evalPlane_mul, evalPlane_X_zero] using hf.fun_mul (hasFDerivAt_fst (p := p))
    · have hmul : evalPlaneDeriv (f * MvPolynomial.X 1) p =
          evalPlane p f • ContinuousLinearMap.snd ℝ ℝ ℝ +
            p.2 • evalPlaneDeriv f p := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [evalPlaneDeriv_apply, polyGrad_mul, polyGrad_X_one, evalPlane_X_one,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          add_apply, smul_apply, ContinuousLinearMap.coe_snd']
        ring
      change HasFDerivAt (fun q : ℝ × ℝ ↦ evalPlane q (f * MvPolynomial.X 1))
        (evalPlaneDeriv (f * MvPolynomial.X 1) p) p
      rw [hmul]
      simpa only [evalPlane_mul, evalPlane_X_one] using hf.fun_mul (hasFDerivAt_snd (p := p))

/-- The canonical tangent vector `(-∂f/∂y (p), ∂f/∂x (p))` orthogonal to `∇f(p)`. -/
@[expose] noncomputable def polyTangentVec (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(polyGrad f p).2, (polyGrad f p).1)

/-- Defining formula for `polyTangentVec`. -/
theorem polyTangentVec_def (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    polyTangentVec f p = (-(polyGrad f p).2, (polyGrad f p).1) :=
  rfl

@[simp]
theorem polyTangentVec_fst (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    (polyTangentVec f p).1 = -(polyGrad f p).2 :=
  rfl

@[simp]
theorem polyTangentVec_snd (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    (polyTangentVec f p).2 = (polyGrad f p).1 :=
  rfl

/-- `polyTangentVec f p` vanishes if and only if `polyGrad f p` vanishes. -/
theorem polyTangentVec_ne_zero_iff (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    polyTangentVec f p ≠ 0 ↔ polyGrad f p ≠ 0 := by
  simp only [ne_eq, polyTangentVec_def, Prod.mk_eq_zero, neg_eq_zero]
  constructor
  · intro h h'
    exact h ⟨congrArg Prod.snd h', congrArg Prod.fst h'⟩
  · intro h h'
    exact h (Prod.ext h'.2 h'.1)

/-- The tangent line `T_p V(f) = span_ℝ {(-∂f/∂y (p), ∂f/∂x (p))}` to the curve `V(f)` at `p`. -/
@[expose] noncomputable def polyTangentLine (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    Submodule ℝ (ℝ × ℝ) :=
  Submodule.span ℝ {polyTangentVec f p}

/-- Defining formula for `polyTangentLine`. -/
theorem polyTangentLine_def (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    polyTangentLine f p = Submodule.span ℝ {polyTangentVec f p} :=
  rfl

/-- At a point with nonzero gradient `∇f(p) ≠ 0`, a vector `v ∈ ℝ²` lies in `polyTangentLine f p`
if and only if `∇f(p) · v = 0`. -/
theorem mem_polyTangentLine_iff {f : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (hg : polyGrad f p ≠ 0) (v : ℝ × ℝ) :
    v ∈ polyTangentLine f p ↔ (polyGrad f p).1 * v.1 + (polyGrad f p).2 * v.2 = 0 := by
  have htne : polyTangentVec f p ≠ 0 := (polyTangentVec_ne_zero_iff f p).mpr hg
  rw [polyTangentLine_def, Submodule.mem_span_singleton]
  have hwedge : wedge2 v (polyTangentVec f p) =
      (polyGrad f p).1 * v.1 + (polyGrad f p).2 * v.2 := by
    simp only [wedge2_def, polyTangentVec_def]
    ring
  rw [← hwedge, wedge2_eq_zero_iff_collinear htne]
  simp only [eq_comm]

/-- At a point with nonzero gradient `∇f(p) ≠ 0`, `v ∧ polyTangentVec f p = 0` if and only if
`v ∈ polyTangentLine f p`. -/
theorem wedge2_polyTangentVec_eq_zero_iff {f : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (hg : polyGrad f p ≠ 0) (v : ℝ × ℝ) :
    wedge2 v (polyTangentVec f p) = 0 ↔ v ∈ polyTangentLine f p := by
  rw [mem_polyTangentLine_iff hg]
  have hwedge : wedge2 v (polyTangentVec f p) =
      (polyGrad f p).1 * v.1 + (polyGrad f p).2 * v.2 := by
    simp only [wedge2_def, polyTangentVec_def]
    ring
  rw [hwedge]

/-- At a point with nonzero gradient `∇f(p) ≠ 0`, `polyTangentLine f p` equals the kernel of
`evalPlaneDeriv f p`. -/
theorem polyTangentLine_eq_ker_evalPlaneDeriv {f : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (hg : polyGrad f p ≠ 0) :
    polyTangentLine f p = LinearMap.ker (evalPlaneDeriv f p).toLinearMap := by
  ext v
  simp [mem_polyTangentLine_iff hg]

/-! ### 5. Smooth points, singular loci, and pairwise transverse intersections -/

/-- A point `p ∈ ℝ²` is a smooth point of `V(f)` if `f(p) = 0` and `∇f(p) ≠ 0`. -/
def IsSmoothPoint (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : Prop :=
  evalPlane p f = 0 ∧ polyGrad f p ≠ 0

/-- Defining characterization of `IsSmoothPoint`. -/
theorem isSmoothPoint_def (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    IsSmoothPoint f p ↔ evalPlane p f = 0 ∧ polyGrad f p ≠ 0 :=
  Iff.rfl

/-- The singular locus `Σ V(f) = {p ∈ ℝ² | f(p) = 0 ∧ ∇f(p) = 0}` of a planar polynomial `f`. -/
@[expose] def singularLocus (f : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {p | evalPlane p f = 0 ∧ polyGrad f p = 0}

/-- Defining formula for `singularLocus`. -/
theorem singularLocus_def (f : MvPolynomial (Fin 2) ℝ) :
    singularLocus f = {p | evalPlane p f = 0 ∧ polyGrad f p = 0} :=
  rfl

@[simp]
theorem mem_singularLocus {f : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ} :
    p ∈ singularLocus f ↔ evalPlane p f = 0 ∧ polyGrad f p = 0 :=
  Iff.rfl

/-- Two algebraic curves `V(f)` and `V(g)` intersect transversely at `p` (intersection number 1
at `p`) if `f(p) = 0`, `g(p) = 0`, and `∇f(p) ∧ ∇g(p) ≠ 0`. -/
@[expose] def IsTransverseAt (f g : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : Prop :=
  evalPlane p f = 0 ∧ evalPlane p g = 0 ∧ wedge2 (polyGrad f p) (polyGrad g p) ≠ 0

/-- Defining characterization of `IsTransverseAt`. -/
theorem isTransverseAt_def (f g : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    IsTransverseAt f g p ↔
      evalPlane p f = 0 ∧ evalPlane p g = 0 ∧ wedge2 (polyGrad f p) (polyGrad g p) ≠ 0 :=
  Iff.rfl

/-- Symmetry of transverse intersection at a point. -/
theorem IsTransverseAt.symm {f g : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (h : IsTransverseAt f g p) : IsTransverseAt g f p :=
  ⟨h.2.1, h.1, by rw [wedge2_anticomm]; exact neg_ne_zero.mpr h.2.2⟩

/-- At a transverse intersection point of `V(f)` and `V(g)`, `p` is a smooth point of `V(f)`. -/
theorem IsTransverseAt.isSmoothPoint_left {f g : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (h : IsTransverseAt f g p) : IsSmoothPoint f p :=
  ⟨h.1, fun h0 ↦ h.2.2 (by simp [h0])⟩

/-- At a transverse intersection point of `V(f)` and `V(g)`, `p` is a smooth point of `V(g)`. -/
theorem IsTransverseAt.isSmoothPoint_right {f g : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (h : IsTransverseAt f g p) : IsSmoothPoint g p :=
  h.symm.isSmoothPoint_left

/-- A transverse intersection point of `V(f)` and `V(g)` belongs to the singular locus of the
product `V(f * g)`. -/
theorem IsTransverseAt.mem_singularLocus_mul {f g : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (h : IsTransverseAt f g p) : p ∈ singularLocus (f * g) := by
  simp [mem_singularLocus, h.1, h.2.1, polyGrad_mul]

/-- At a transverse intersection point, the tangent lines `T_p V(f)` and `T_p V(g)` intersect
trivially. -/
theorem IsTransverseAt.inf_polyTangentLine_eq_bot {f g : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (h : IsTransverseAt f g p) :
    polyTangentLine f p ⊓ polyTangentLine g p = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hvf, hvg⟩
  simp only [SetLike.mem_coe, mem_polyTangentLine_iff h.isSmoothPoint_left.2] at hvf
  simp only [SetLike.mem_coe, mem_polyTangentLine_iff h.isSmoothPoint_right.2] at hvg
  set a := (polyGrad f p).1
  set b := (polyGrad f p).2
  set c := (polyGrad g p).1
  set d := (polyGrad g p).2
  have hdet : a * d - b * c ≠ 0 := h.2.2
  have hv1 : (a * d - b * c) * v.1 = 0 := by linear_combination d * hvf - b * hvg
  have hv2 : (a * d - b * c) * v.2 = 0 := by linear_combination -c * hvf + a * hvg
  rw [Submodule.mem_bot]
  exact Prod.ext ((mul_eq_zero.mp hv1).resolve_left hdet) ((mul_eq_zero.mp hv2).resolve_left hdet)

/-- At a transverse intersection point, the tangent lines `T_p V(f)` and `T_p V(g)` span `ℝ²`. -/
theorem IsTransverseAt.sup_polyTangentLine_eq_top {f g : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (h : IsTransverseAt f g p) :
    polyTangentLine f p ⊔ polyTangentLine g p = ⊤ := by
  rw [eq_top_iff]
  intro v _
  set a := (polyGrad f p).1
  set b := (polyGrad f p).2
  set c := (polyGrad g p).1
  set d := (polyGrad g p).2
  set Δ := a * d - b * c
  have hΔ : Δ ≠ 0 := h.2.2
  let α : ℝ := (c * v.1 + d * v.2) / Δ
  let β : ℝ := -(a * v.1 + b * v.2) / Δ
  have hv : v = α • polyTangentVec f p + β • polyTangentVec g p := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, polyTangentVec_fst, α, β]
      field_simp [hΔ]
      simp only [Δ, a, b, c, d]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, polyTangentVec_snd, α, β]
      field_simp [hΔ]
      simp only [Δ, a, b, c, d]
      ring
  rw [hv]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

/-- A transverse intersection point `p` of `V(f)` and `V(g)` is isolated in `V(f) ∩ V(g)`: there
is an open neighborhood `U` of `p` with `V(f) ∩ V(g) ∩ U = {p}`. -/
theorem IsTransverseAt.isolated_inter {f g : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ}
    (h : IsTransverseAt f g p) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ zeroLocus f ∩ zeroLocus g ∩ U = {p} := by
  let Φ : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (evalPlane q f, evalPlane q g)
  set a := (polyGrad f p).1
  set b := (polyGrad f p).2
  set c := (polyGrad g p).1
  set d := (polyGrad g p).2
  set Δ := a * d - b * c
  have hΔ : Δ ≠ 0 := h.2.2
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (evalPlaneDeriv f p).prod (evalPlaneDeriv g p)
  let Dinv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((d / Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-b / Δ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-c / Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a / Δ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hleft : ∀ v : ℝ × ℝ, Dinv (D v) = v := fun v ↦ by
    apply Prod.ext
    · simp only [Dinv, D, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        evalPlaneDeriv_apply, smul_eq_mul]
      field_simp [hΔ]
      simp only [Δ, a, b, c, d]
      ring
    · simp only [Dinv, D, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        evalPlaneDeriv_apply, smul_eq_mul]
      field_simp [hΔ]
      simp only [Δ, a, b, c, d]
      ring
  have hright : ∀ w : ℝ × ℝ, D (Dinv w) = w := fun w ↦ by
    apply Prod.ext
    · simp only [Dinv, D, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        evalPlaneDeriv_apply, smul_eq_mul]
      field_simp [hΔ]
      simp only [Δ, a, b, c, d]
      ring
    · simp only [Dinv, D, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        evalPlaneDeriv_apply, smul_eq_mul]
      field_simp [hΔ]
      simp only [Δ, a, b, c, d]
      ring
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse D Dinv hleft hright
  have hΦ_cd : ContDiff ℝ 1 Φ := (contDiff_evalPlane f 1).prodMk (contDiff_evalPlane g 1)
  have hΦ_fderiv : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    (hasFDerivAt_evalPlane f p).prodMk (hasFDerivAt_evalPlane g p)
  have hΦ_strict : HasStrictFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    have hs := hΦ_cd.hasStrictFDerivAt (x := p) one_ne_zero
    rwa [hΦ_fderiv.fderiv] at hs
  let e := hΦ_strict.toOpenPartialHomeomorph Φ
  refine ⟨e.source, e.open_source, hΦ_strict.mem_toOpenPartialHomeomorph_source, ?_⟩
  ext q
  simp only [mem_inter_iff, mem_zeroLocus, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hqf, hqg⟩, hqsrc⟩
    have hΦeq : Φ q = Φ p := Prod.ext (by simp [Φ, hqf, h.1]) (by simp [Φ, hqg, h.2.1])
    exact e.injOn hqsrc hΦ_strict.mem_toOpenPartialHomeomorph_source (by
      simpa [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hΦeq)
  · rintro rfl
    exact ⟨⟨h.1, h.2.1⟩, hΦ_strict.mem_toOpenPartialHomeomorph_source⟩

/-- A family of `N` planar algebraic curves `V(F i)` intersects pairwise transversely at `p` if
every pair of distinct curves `V(F i)` and `V(F j)` (`i ≠ j`) intersects transversely at `p`. -/
@[expose] def IsPairwiseTransverseAt {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ)
    (p : ℝ × ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → IsTransverseAt (F i) (F j) p

/-- Defining characterization of `IsPairwiseTransverseAt`. -/
theorem isPairwiseTransverseAt_def {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    IsPairwiseTransverseAt F p ↔ ∀ i j : Fin N, i ≠ j → IsTransverseAt (F i) (F j) p :=
  Iff.rfl

/-- On an open neighborhood `U` of a pairwise transverse intersection point `p_s` of `N ≥ 2`
curves where each `V(F i)` is smooth inside `U` and pairs intersect only at `p_s`, the singular
locus of the product `∏ i, F i` inside `U` is precisely `{p_s}`. -/
theorem singularLocus_finset_prod_inter {N : ℕ} (hN : 2 ≤ N)
    (F : Fin N → MvPolynomial (Fin 2) ℝ) {p_s : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hpU : p_s ∈ U)
    (hpt : IsPairwiseTransverseAt F p_s)
    (hsmooth : ∀ i : Fin N, singularLocus (F i) ∩ U = ∅)
    (hinter : ∀ i j : Fin N, i ≠ j → zeroLocus (F i) ∩ zeroLocus (F j) ∩ U = {p_s}) :
    singularLocus (∏ i : Fin N, F i) ∩ U = {p_s} := by
  have hi0 : 0 < N := by omega
  have hi1 : 1 < N := by omega
  let i₀ : Fin N := ⟨0, hi0⟩
  let i₁ : Fin N := ⟨1, hi1⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  have hall_zero_ps : ∀ i : Fin N, evalPlane p_s (F i) = 0 := fun i ↦ by
    by_cases h : i = i₀
    · subst h
      exact (hpt i₀ i₁ h01).1
    · exact (hpt i i₀ h).1
  ext q
  simp only [mem_inter_iff, mem_singularLocus, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hq_prod, hq_grad⟩, hqU⟩
    rw [evalPlane_finset_prod, Finset.prod_eq_zero_iff] at hq_prod
    obtain ⟨i, -, hqi⟩ := hq_prod
    have hgrad_i : polyGrad (F i) q ≠ 0 := by
      intro h0
      have hmem : q ∈ singularLocus (F i) ∩ U := ⟨⟨hqi, h0⟩, hqU⟩
      rw [hsmooth i] at hmem
      exact hmem
    have hgrad_eq : polyGrad (∏ k : Fin N, F k) q =
        (∏ j ∈ Finset.univ.erase i, evalPlane q (F j)) • polyGrad (F i) q := by
      rw [polyGrad_finset_prod]
      refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
      have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero hi_mem hqi, zero_smul]
    rw [hgrad_eq, smul_eq_zero] at hq_grad
    have hother_prod : ∏ j ∈ Finset.univ.erase i, evalPlane q (F j) = 0 :=
      hq_grad.resolve_right hgrad_i
    rw [Finset.prod_eq_zero_iff] at hother_prod
    obtain ⟨j, hj_mem, hqj⟩ := hother_prod
    have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
    have hmem_inter : q ∈ zeroLocus (F j) ∩ zeroLocus (F i) ∩ U := ⟨⟨hqj, hqi⟩, hqU⟩
    rwa [hinter j i hji, mem_singleton_iff] at hmem_inter
  · intro hq_eq
    rw [hq_eq]
    refine ⟨⟨?_, ?_⟩, hpU⟩
    · rw [evalPlane_finset_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hall_zero_ps i₀)
    · rw [polyGrad_finset_prod]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hex : ∃ j ∈ Finset.univ.erase i, evalPlane p_s (F j) = 0 := by
        by_cases h : i = i₀
        · subst h
          exact ⟨i₁, Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩, hall_zero_ps i₁⟩
        · exact ⟨i₀, Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ i₀⟩, hall_zero_ps i₀⟩
      rcases hex with ⟨j, hj, hzero⟩
      rw [Finset.prod_eq_zero hj hzero, zero_smul]

/-! ### 6. Regular planar zero loci as 1-dimensional smooth embedded submanifolds -/

private lemma finrank_prod_real : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  simp [Module.finrank_prod, Module.finrank_self]

private lemma evalPlane_submersion_data {f : MvPolynomial (Fin 2) ℝ} {U : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hgrad : polyGrad f q ≠ 0) :
    let g : (ℝ × ℝ) → (Fin 1 → ℝ) := fun p _ ↦ evalPlane p f
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) ⊤ g U ∧
    Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) g q) ∧
    Submodule.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toLinearMap
      (LinearMap.ker (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) g q).toLinearMap) =
      polyTangentLine f q := by
  let g : (ℝ × ℝ) → (Fin 1 → ℝ) := fun p _ ↦ evalPlane p f
  let ι : ℝ ≃L[ℝ] (Fin 1 → ℝ) := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ |>.symm
  have hg_cd : ContDiff ℝ ⊤ g := ι.contDiff.comp (contDiff_evalPlane f ⊤)
  have hg_cmd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) ⊤ g U := hg_cd.contMDiff.contMDiffOn
  have hg_fderiv : HasFDerivAt g ((ι : ℝ →L[ℝ] (Fin 1 → ℝ)).comp (evalPlaneDeriv f q)) q :=
    ι.hasFDerivAt.comp q (hasFDerivAt_evalPlane f q)
  have hg_mfderiv : ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (g q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) g q v) =
        ι (evalPlaneDeriv f q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v)) := fun v ↦ by
    rw [mfderiv_eq_fderiv, hg_fderiv.fderiv]
    rfl
  have hsurj_eval : Function.Surjective (evalPlaneDeriv f q) := by
    intro r
    set a := (polyGrad f q).1
    set b := (polyGrad f q).2
    have hnorm : a ^ 2 + b ^ 2 ≠ 0 := by
      intro h0
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact hgrad (Prod.ext ha hb)
    refine ⟨(r * a / (a ^ 2 + b ^ 2), r * b / (a ^ 2 + b ^ 2)), ?_⟩
    simp only [evalPlaneDeriv_apply]
    field_simp [hnorm]
    ring
  refine ⟨hg_cmd, ?_, ?_⟩
  · intro w
    obtain ⟨u, hu⟩ := hsurj_eval (ι.symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g q) w))
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u, ?_⟩
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g q)).injective
    rw [hg_mfderiv, ContinuousLinearEquiv.apply_symm_apply, hu,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [polyTangentLine_eq_ker_evalPlaneDeriv hgrad]
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h0 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (g q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) g q w) = 0 := by
        rw [hw, map_zero]
      rw [hg_mfderiv] at h0
      exact ι.injective (h0.trans (map_zero ι).symm)
    · intro hv
      refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v, ?_,
        ContinuousLinearEquiv.apply_symm_apply _ v⟩
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g q)).injective
      rw [hg_mfderiv, ContinuousLinearEquiv.apply_symm_apply, hv, map_zero, map_zero]

/-- If `U ⊆ ℝ²` is open and `∇f(q) ≠ 0` at every `q ∈ V(f) ∩ U`, then `V(f) ∩ U` is a
1-dimensional smooth (`C^ω`, hence `C^∞`) embedded submanifold of `ℝ²`. -/
theorem isEmbeddedSubmanifold_zeroLocus_inter_open {f : MvPolynomial (Fin 2) ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hreg : ∀ q ∈ zeroLocus f ∩ U, polyGrad f q ≠ 0) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ⊤ 1 (zeroLocus f ∩ U) := by
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion (hr := le_top)
    (by rw [finrank_prod_real]; omega) fun q hq ↦ ?_
  have hsub := evalPlane_submersion_data (U := U) (hreg q hq)
  let e : (Fin 1 → ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (finCongr (by rw [finrank_prod_real]))
  let g₀ : (ℝ × ℝ) → (Fin 1 → ℝ) := fun p _ ↦ evalPlane p f
  let g : (ℝ × ℝ) → (Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) := fun p ↦ e (g₀ p)
  have hg_cmd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) ⊤ g U :=
    e.contDiff.contMDiff.comp_contMDiffOn hsub.1
  have hg_set : (zeroLocus f ∩ U) ∩ U = {p ∈ U | g p = 0} := by
    ext p
    simp only [mem_inter_iff, mem_zeroLocus, mem_ofPred_eq, g, g₀,
      map_eq_zero_iff e e.injective, funext_iff, Pi.zero_apply]
    exact ⟨fun ⟨⟨hpf, hpU⟩, _⟩ ↦ ⟨hpU, fun _ ↦ hpf⟩,
      fun ⟨hpU, hpf⟩ ↦ ⟨⟨hpf 0, hpU⟩, hpU⟩⟩
  have hg_mfderiv :
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) g q =
        (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) e (g₀ q)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) g₀ q) := by
    have hg₀_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) g₀ q :=
      (hsub.1.contMDiffAt (hU.mem_nhds hq.2)).mdifferentiableAt (by simp)
    have he_mdiff : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ)
        𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) e (g₀ q) :=
      ((e.contDiff (n := ⊤)).contMDiff.contMDiffAt (x := g₀ q)).mdifferentiableAt (by simp)
    exact (he_mdiff.hasMFDerivAt.comp q hg₀_mdiff.hasMFDerivAt).mfderiv
  have he_surj : Function.Surjective
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) e (g₀ q)) := by
    intro w
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₀ q)).symm
      (e.symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (g₀ q)) w)), ?_⟩
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (g₀ q))).injective
    have hder : NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (g₀ q))
        (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) e (g₀ q)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₀ q)).symm
            (e.symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (g₀ q)) w)))) =
        e (e.symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (g₀ q)) w)) := by
      rw [mfderiv_eq_fderiv, e.fderiv]
      rfl
    rw [hder, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨U, g, hU, hq.2, hg_cmd, hg_set, ?_⟩
  rw [hg_mfderiv]
  exact he_surj.comp hsub.2.1

/-- At every point `q ∈ V(f) ∩ U` of a regular open piece of an algebraic curve `V(f)`, the
intrinsic submanifold tangent subspace (mapped into `ℝ × ℝ` via `NormedSpace.fromTangentSpace`)
coincides with `polyTangentLine f q`. -/
theorem submanifoldTangentSubspace_zeroLocus_inter_open {f : MvPolynomial (Fin 2) ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hreg : ∀ q ∈ zeroLocus f ∩ U, polyGrad f q ≠ 0)
    {q : ℝ × ℝ} (hq : q ∈ zeroLocus f ∩ U) :
    Submodule.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toLinearMap
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, ℝ × ℝ) (zeroLocus f ∩ U) q) =
      polyTangentLine f q := by
  have hsub := evalPlane_submersion_data (U := U) (hreg q hq)
  let g₀ : (ℝ × ℝ) → (Fin 1 → ℝ) := fun p _ ↦ evalPlane p f
  have hg_set : (zeroLocus f ∩ U) ∩ U = {p ∈ U | g₀ p = 0} := by
    ext p
    simp only [mem_inter_iff, mem_zeroLocus, mem_ofPred_eq, g₀, funext_iff, Pi.zero_apply]
    exact ⟨fun ⟨⟨hpf, hpU⟩, _⟩ ↦ ⟨hpU, fun _ ↦ hpf⟩,
      fun ⟨hpU, hpf⟩ ↦ ⟨⟨hpf 0, hpU⟩, hpU⟩⟩
  rw [Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
    (hr := le_top) hU hq.2 hq hsub.1 hg_set hsub.2.1, hsub.2.2]

end Papers.arxiv_2304_10822
