module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16607.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
public import TauCeti.Probability.Distributions.Dirichlet.Support

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Brownian Energy Process: Simplex, Differential Generator, IBP, and Poisson Intertwining

Formalizes the Brownian energy process ($\mathrm{BEP}(G, \alpha)$) differential generator on
polynomials (`bepPolyOp`) and smooth functions (`bepGen`), its basic properties on the standard
simplex $\Delta_V$ (`simplexSet`), Dirichlet integration by parts and formal self-adjointness on
polynomials, and the Gamma--Bernstein / Poisson intertwining operator $\Lambda_k$ connecting
$\mathrm{BEP}$ and $\mathrm{SIP}_k$, under standard Lean axioms.

## Main declarations

* `simplexSet`, `simplexInterior`: closed standard simplex $\Delta_V$ and its relative interior.
* `bepPolyDiff`, `bepPolyOp`, `totalDegree_bepPolyOp_le`: algebraic BEP differential generator.
* `bepDirDeriv`, `bepGen`, `bepGen_mvPolynomial_eval`, `bepGen_sum_eq_zero`,
  `bepGen_comp_smul`: analytic BEP generator and invariance properties.
* `integral_monomial_dirichlet_ibp`, `integral_mvPolynomial_dirichlet_ibp`,
  `integral_eval_mul_bepPolyOp`, `integral_eval_mul_bepPolyOp_comm`,
  `integral_eval_mul_neg_bepPolyOp_nonneg`, `integral_eval_mul_neg_bepPolyOp_eq_zero_iff`:
  Dirichlet measure IBP, carré-du-champ, symmetry, nonnegativity, and zero-eigenvalue simplicity.
* `bepLambdaPoly`, `bepLambda`, `bepPolyOp_bepLambdaPoly`, `bepGen_bepLambda`,
  `bepLambda_injOn_simplexSet`, `liftOne`, `bepLambda_liftOne`,
  `exists_bepLambda_eq_eval_on_simplex_of_totalDegree_le`: Poisson intertwining and surjectivity.
-/

public section

noncomputable section

open Convexity MeasureTheory
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2303_16607

/-! ### 1. Standard simplex $\Delta_V$ in `EuclideanSpace ℝ V` -/

section Simplex

/-- The standard probability simplex $\Delta_V$ in `EuclideanSpace ℝ V`. -/
@[expose] def simplexSet (V : Type*) : Set (EuclideanSpace ℝ V) :=
  (EuclideanSpace.equiv V ℝ) ⁻¹'
    Set.range (fun p : Convexity.StdSimplex ℝ V ↦ (p.weights : V → ℝ))

/-- Definitional expansion of `simplexSet`. -/
theorem simplexSet_def (V : Type*) :
    simplexSet V = (EuclideanSpace.equiv V ℝ) ⁻¹'
      Set.range (fun p : Convexity.StdSimplex ℝ V ↦ (p.weights : V → ℝ)) := rfl

/-- Coordinate characterization of membership in `simplexSet V`. -/
@[simp] theorem mem_simplexSet_iff {V : Type*} [Fintype V] (ζ : EuclideanSpace ℝ V) :
    ζ ∈ simplexSet V ↔ (∀ x : V, 0 ≤ ζ x) ∧ ∑ x : V, ζ x = 1 := by
  rw [simplexSet_def, Set.mem_preimage, Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl

/-- `simplexSet V` is closed in `EuclideanSpace ℝ V`. -/
theorem isClosed_simplexSet (V : Type*) [Finite V] : IsClosed (simplexSet V) := by
  have := Fintype.ofFinite V
  exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ V).isClosed_range.preimage
    (EuclideanSpace.equiv V ℝ).continuous

/-- `simplexSet V` is compact in `EuclideanSpace ℝ V`. -/
theorem isCompact_simplexSet (V : Type*) [Finite V] : IsCompact (simplexSet V) := by
  have := Fintype.ofFinite V
  have heq : simplexSet V = Set.range (fun p : Convexity.StdSimplex ℝ V ↦
      (EuclideanSpace.equiv V ℝ).symm (p.weights : V → ℝ)) := by
    ext ζ; simp only [simplexSet_def, Set.mem_preimage, Set.mem_range]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, (EuclideanSpace.equiv V ℝ).injective (by simp [hp])⟩,
      fun ⟨p, h⟩ ↦ ⟨p, by rw [← h, ContinuousLinearEquiv.apply_symm_apply]⟩⟩
  rw [heq]; exact isCompact_range ((EuclideanSpace.equiv V ℝ).symm.continuous.comp
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ V).continuous)

/-- `simplexSet V` is convex. -/
theorem convex_simplexSet (V : Type*) [Finite V] : Convex ℝ (simplexSet V) := by
  have := Fintype.ofFinite V
  intro ζ₁ h₁ ζ₂ h₂ a b ha hb hab; rw [mem_simplexSet_iff] at h₁ h₂ ⊢
  exact ⟨fun x ↦ add_nonneg (mul_nonneg ha (h₁.1 x)) (mul_nonneg hb (h₂.1 x)), by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₁.2, h₂.2, mul_one, hab]⟩

/-- The Dirichlet measure is concentrated on `simplexSet V`. -/
theorem ae_mem_simplexSet_dirichletMeasure {V : Type*} [Fintype V] (α : V → ℝ) :
    ∀ᵐ ζ ∂(TauCeti.Probability.dirichletMeasure α), ζ ∈ simplexSet V :=
  TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure

/-- For positive weights, the topological support of `dirichletMeasure α` is `simplexSet V`. -/
theorem support_dirichletMeasure_eq_simplexSet {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) : (TauCeti.Probability.dirichletMeasure α).support = simplexSet V :=
  TauCeti.Probability.support_dirichletMeasure hα

/-- Relative interior of `simplexSet V`: strictly positive coordinates summing to `1`. -/
@[expose] def simplexInterior (V : Type*) [Fintype V] : Set (EuclideanSpace ℝ V) :=
  {ζ | (∀ x : V, 0 < ζ x) ∧ ∑ x : V, ζ x = 1}

/-- Definitional expansion of `simplexInterior`. -/
theorem simplexInterior_def (V : Type*) [Fintype V] :
    simplexInterior V = {ζ | (∀ x : V, 0 < ζ x) ∧ ∑ x : V, ζ x = 1} := rfl

/-- Coordinate characterization of membership in `simplexInterior V`. -/
@[simp] theorem mem_simplexInterior_iff {V : Type*} [Fintype V] (ζ : EuclideanSpace ℝ V) :
    ζ ∈ simplexInterior V ↔ (∀ x : V, 0 < ζ x) ∧ ∑ x : V, ζ x = 1 := Iff.rfl

/-- Every point of `simplexInterior V` lies in `simplexSet V`. -/
theorem simplexInterior_subset_simplexSet (V : Type*) [Fintype V] :
    simplexInterior V ⊆ simplexSet V := fun ζ h ↦
  (mem_simplexSet_iff ζ).mpr ⟨fun x ↦ (h.1 x).le, h.2⟩

/-- `simplexInterior V` is convex. -/
theorem convex_simplexInterior (V : Type*) [Fintype V] : Convex ℝ (simplexInterior V) := by
  intro ζ₁ h₁ ζ₂ h₂ a b ha hb hab; rw [mem_simplexInterior_iff] at h₁ h₂ ⊢
  refine ⟨fun x ↦ ?_, by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h₁.2, h₂.2, mul_one, hab]⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_mul, zero_add]; exact mul_pos (by linarith) (h₂.1 x)
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁.1 x)) (mul_nonneg hb (h₂.1 x).le)

/-- Almost every point under `dirichletMeasure α` lies in `simplexInterior V`. -/
theorem ae_mem_simplexInterior_dirichletMeasure {V : Type*} [Fintype V] (α : V → ℝ) :
    ∀ᵐ ζ ∂(TauCeti.Probability.dirichletMeasure α), ζ ∈ simplexInterior V :=
  (TauCeti.Probability.ae_pos_dirichletMeasure).and
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure

private def uniformSimplexPoint (V : Type*) [Fintype V] : EuclideanSpace ℝ V :=
  (EuclideanSpace.equiv V ℝ).symm (fun _ ↦ (Fintype.card V : ℝ)⁻¹)

private theorem uniformSimplexPoint_mem (V : Type*) [Fintype V] [Nonempty V] :
    (∀ x : V, 0 < uniformSimplexPoint V x) ∧ ∑ x : V, uniformSimplexPoint V x = 1 :=
  ⟨fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos), by simp [uniformSimplexPoint]⟩

/-- Every point of `simplexSet V` lies in `closure (simplexInterior V)` when `Nonempty V`. -/
theorem closure_simplexInterior {V : Type*} [Fintype V] [Nonempty V] :
    simplexSet V ⊆ closure (simplexInterior V) := by
  intro ζ hζ; rw [mem_simplexSet_iff] at hζ
  obtain ⟨hu_pos, hu_sum⟩ := uniformSimplexPoint_mem V
  let seq : ℕ → EuclideanSpace ℝ V := fun k ↦
    (1 - ((k : ℝ) + 2)⁻¹) • ζ + (((k : ℝ) + 2)⁻¹) • uniformSimplexPoint V
  have hmem (k : ℕ) : seq k ∈ simplexInterior V := by
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    have hk_lt : ((k : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    rw [mem_simplexInterior_iff]; refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 := mul_nonneg (sub_nonneg.mpr hk_lt.le) (hζ.1 x)
      have h2 := mul_pos hk_pos (hu_pos x); linarith
    · simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hζ.2, hu_sum, mul_one]; ring
  have ht : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Filter.Tendsto seq Filter.atTop (𝓝 ζ) := by
    simpa [seq] using
      (((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) _ _).sub ht).smul_const ζ).add
        (ht.smul_const (uniformSimplexPoint V))
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)

/-- The closure of `simplexInterior V` equals `simplexSet V` when `V` is nonempty. -/
theorem closure_simplexInterior_eq {V : Type*} [Fintype V] [Nonempty V] :
    closure (simplexInterior V) = simplexSet V :=
  Set.Subset.antisymm
    ((isClosed_simplexSet V).closure_subset_iff.mpr (simplexInterior_subset_simplexSet V))
    closure_simplexInterior

end Simplex

/-! ### 2. Algebraic and analytic BEP generators `bepPolyOp` and `bepGen` -/

section DifferentialGenerator

/-- First-order difference derivation $\partial_{x} - \partial_{y}$ on `MvPolynomial V ℝ`. -/
@[expose] def bepPolyDiff {V : Type*} (x y : V) :
    Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ) :=
  MvPolynomial.pderiv x - MvPolynomial.pderiv y

/-- Definitional expansion of `bepPolyDiff`. -/
theorem bepPolyDiff_def {V : Type*} (x y : V) :
    bepPolyDiff x y = MvPolynomial.pderiv x - MvPolynomial.pderiv y := rfl

/-- Pointwise evaluation formula for `bepPolyDiff`. -/
@[simp] theorem bepPolyDiff_apply {V : Type*} (x y : V) (p : MvPolynomial V ℝ) :
    bepPolyDiff x y p = MvPolynomial.pderiv x p - MvPolynomial.pderiv y p := rfl

/-- `bepPolyDiff x x` vanishes identically. -/
theorem bepPolyDiff_self {V : Type*} (x : V) (p : MvPolynomial V ℝ) :
    bepPolyDiff x x p = 0 := by simp

/-- Antisymmetry of `bepPolyDiff` under swapping coordinates. -/
theorem bepPolyDiff_swap {V : Type*} (x y : V) (p : MvPolynomial V ℝ) :
    bepPolyDiff y x p = -bepPolyDiff x y p := by simp [neg_sub]

/-- Commutativity of `bepPolyDiff` and `MvPolynomial.pderiv`. -/
theorem pderiv_bepPolyDiff_comm {V : Type*} (x y z : V) (p : MvPolynomial V ℝ) :
    MvPolynomial.pderiv z (bepPolyDiff x y p) = bepPolyDiff x y (MvPolynomial.pderiv z p) := by
  simp only [bepPolyDiff_apply, map_sub, MvPolynomial.pderiv_comm]

/-- Commutativity of `bepPolyDiff` derivations. -/
theorem bepPolyDiff_comm {V : Type*} (x₁ y₁ x₂ y₂ : V) (p : MvPolynomial V ℝ) :
    bepPolyDiff x₁ y₁ (bepPolyDiff x₂ y₂ p) = bepPolyDiff x₂ y₂ (bepPolyDiff x₁ y₁ p) := by
  simp only [bepPolyDiff_apply, map_sub, MvPolynomial.pderiv_comm]; ring

/-- Algebraic BEP generator $\mathcal{L}$ acting on `MvPolynomial V ℝ`. -/
@[expose] def bepPolyOp {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    MvPolynomial V ℝ →ₗ[ℝ] MvPolynomial V ℝ where
  toFun p := (1 / 2 : ℝ) • ∑ x : V, ∑ y : V, MvPolynomial.C (c x y) *
    (-(MvPolynomial.C (α y) * MvPolynomial.X x - MvPolynomial.C (α x) * MvPolynomial.X y) *
        (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) +
      MvPolynomial.X x * MvPolynomial.X y *
        (MvPolynomial.pderiv x (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) -
          MvPolynomial.pderiv y (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p)))
  map_add' p q := by
    simp only [map_add, map_sub, ← smul_add]; congr 1
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  map_smul' r p := by
    simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_sub, MvPolynomial.pderiv_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Definitional expansion of `bepPolyOp`. -/
theorem bepPolyOp_def {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    ⇑(bepPolyOp c α) = fun p ↦ (1 / 2 : ℝ) • ∑ x : V, ∑ y : V, MvPolynomial.C (c x y) *
      (-(MvPolynomial.C (α y) * MvPolynomial.X x - MvPolynomial.C (α x) * MvPolynomial.X y) *
          (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) +
        MvPolynomial.X x * MvPolynomial.X y *
          (MvPolynomial.pderiv x (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) -
            MvPolynomial.pderiv y (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p))) := rfl

/-- Pointwise evaluation formula for `bepPolyOp`. -/
@[simp] theorem bepPolyOp_apply {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (p : MvPolynomial V ℝ) :
    bepPolyOp c α p = (1 / 2 : ℝ) • ∑ x : V, ∑ y : V, MvPolynomial.C (c x y) *
      (-(MvPolynomial.C (α y) * MvPolynomial.X x - MvPolynomial.C (α x) * MvPolynomial.X y) *
          (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) +
        MvPolynomial.X x * MvPolynomial.X y *
          (MvPolynomial.pderiv x (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) -
            MvPolynomial.pderiv y (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p))) := rfl

private theorem totalDegree_neg_eq {V : Type*} (p : MvPolynomial V ℝ) :
    (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by ext m; simp
  simp only [MvPolynomial.totalDegree, hsupp]

private theorem totalDegree_sub_le {V : Type*} (p q : MvPolynomial V ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans_eq (by rw [totalDegree_neg_eq])

/-- `bepPolyOp` vanishes on constant polynomials. -/
theorem bepPolyOp_C {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) (r : ℝ) :
    bepPolyOp c α (MvPolynomial.C r) = 0 := by simp [bepPolyOp_apply]

/-- Degree invariance: `bepPolyOp` does not increase `totalDegree`. -/
theorem totalDegree_bepPolyOp_le {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (p : MvPolynomial V ℝ) : (bepPolyOp c α p).totalDegree ≤ p.totalDegree := by
  by_cases hp0 : p.totalDegree = 0
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0, bepPolyOp_C]; simp
  · have hp1 : 1 ≤ p.totalDegree := Nat.pos_of_ne_zero hp0
    rw [bepPolyOp_apply]; refine (MvPolynomial.totalDegree_smul_le _ _).trans
      (MvPolynomial.totalDegree_finsetSum_le fun x _ ↦
        MvPolynomial.totalDegree_finsetSum_le fun y _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
    have hder : (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p).totalDegree ≤
        p.totalDegree - 1 := (totalDegree_sub_le _ _).trans
      (max_le (MvPolynomial.totalDegree_pderiv_le x p) (MvPolynomial.totalDegree_pderiv_le y p))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hlin : (-(MvPolynomial.C (α y) * MvPolynomial.X x -
          MvPolynomial.C (α x) * MvPolynomial.X y)).totalDegree ≤ 1 := by
        rw [totalDegree_neg_eq]; exact (totalDegree_sub_le _ _).trans
          (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
            ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
      have hle := add_le_add hlin hder; omega
    · by_cases hp1eq : p.totalDegree = 1
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          (Nat.le_zero.mp (hder.trans (by omega)))]; simp
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hquad : (MvPolynomial.X x * MvPolynomial.X y : MvPolynomial V ℝ).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        have hder2 : (MvPolynomial.pderiv x (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) -
            MvPolynomial.pderiv y (MvPolynomial.pderiv x p -
              MvPolynomial.pderiv y p)).totalDegree ≤ p.totalDegree - 2 :=
          (totalDegree_sub_le _ _).trans (max_le
            ((MvPolynomial.totalDegree_pderiv_le x _).trans (by omega))
            ((MvPolynomial.totalDegree_pderiv_le y _).trans (by omega)))
        have hle := add_le_add hquad hder2; omega

/-- Directional derivative $(\partial_{\zeta_x} - \partial_{\zeta_y}) F(\zeta)$. -/
@[expose] def bepDirDeriv {V : Type*} (F : EuclideanSpace ℝ V → ℝ) (x y : V)
    (ζ : EuclideanSpace ℝ V) : ℝ :=
  let _ := Classical.decEq V
  fderiv ℝ F ζ (EuclideanSpace.single x 1 - EuclideanSpace.single y 1)

/-- Definitional expansion of `bepDirDeriv`. -/
theorem bepDirDeriv_def {V : Type*} [DecidableEq V]
    (F : EuclideanSpace ℝ V → ℝ) (x y : V) :
    bepDirDeriv F x y =
      fun ζ ↦ fderiv ℝ F ζ (EuclideanSpace.single x 1 - EuclideanSpace.single y 1) := by
  ext ζ; simp only [bepDirDeriv]; congr!

/-- Pointwise evaluation formula for `bepDirDeriv`. -/
@[simp] theorem bepDirDeriv_apply {V : Type*} [DecidableEq V]
    (F : EuclideanSpace ℝ V → ℝ) (x y : V) (ζ : EuclideanSpace ℝ V) :
    bepDirDeriv F x y ζ =
      fderiv ℝ F ζ (EuclideanSpace.single x 1 - EuclideanSpace.single y 1) := by
  simp only [bepDirDeriv]; congr!

/-- Analytic BEP generator $\mathcal{L} F(\zeta)$ acting on `F : EuclideanSpace ℝ V → ℝ`. -/
@[expose] def bepGen {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (F : EuclideanSpace ℝ V → ℝ) (ζ : EuclideanSpace ℝ V) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y *
    (-(α y * ζ x - α x * ζ y) * bepDirDeriv F x y ζ +
      ζ x * ζ y * bepDirDeriv (bepDirDeriv F x y) x y ζ)

/-- Definitional expansion of `bepGen`. -/
theorem bepGen_def {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (F : EuclideanSpace ℝ V → ℝ) :
    bepGen c α F = fun ζ ↦ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y *
      (-(α y * ζ x - α x * ζ y) * bepDirDeriv F x y ζ +
        ζ x * ζ y * bepDirDeriv (bepDirDeriv F x y) x y ζ) := rfl

/-- Pointwise evaluation formula for `bepGen`. -/
@[simp] theorem bepGen_apply {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (F : EuclideanSpace ℝ V → ℝ) (ζ : EuclideanSpace ℝ V) :
    bepGen c α F ζ = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y *
      (-(α y * ζ x - α x * ζ y) * bepDirDeriv F x y ζ +
        ζ x * ζ y * bepDirDeriv (bepDirDeriv F x y) x y ζ) := rfl

/-- Expanded `fderiv` form of `bepGen`. -/
theorem bepGen_eq_fderiv {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (F : EuclideanSpace ℝ V → ℝ) (ζ : EuclideanSpace ℝ V) :
    bepGen c α F ζ = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y *
      (-(α y * ζ x - α x * ζ y) * bepDirDeriv F x y ζ +
        ζ x * ζ y * fderiv ℝ (fun η ↦ bepDirDeriv F x y η) ζ
          (EuclideanSpace.single x 1 - EuclideanSpace.single y 1)) := by
  simp only [bepGen_apply, bepDirDeriv_def, bepDirDeriv_apply]

/-- Fréchet derivative of polynomial evaluation on `EuclideanSpace ℝ V`. -/
theorem hasFDerivAt_eval_mvPolynomial {V : Type*} [Fintype V] (p : MvPolynomial V ℝ)
    (ζ : EuclideanSpace ℝ V) :
    HasFDerivAt (fun η : EuclideanSpace ℝ V ↦ MvPolynomial.eval (η : V → ℝ) p)
      (∑ z : V, (MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv z p)) •
        EuclideanSpace.proj (𝕜 := ℝ) z) ζ := by
  classical
  let df (q : MvPolynomial V ℝ) :=
    ∑ z : V, (MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv z q)) •
      EuclideanSpace.proj (𝕜 := ℝ) z
  change HasFDerivAt _ (df p) ζ; induction p using MvPolynomial.induction_on with
  | C r => simpa [df, MvPolynomial.pderiv_C] using hasFDerivAt_const r ζ
  | add p q hp hq =>
    have hsum : df (p + q) = df p + df q := by
      dsimp only [df]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by simp [map_add, add_smul]
    rw [hsum]; convert hp.add hq using 1; ext η; simp
  | mul_X p i hp =>
    have hderiv : df (p * MvPolynomial.X i) =
        MvPolynomial.eval (ζ : V → ℝ) p • EuclideanSpace.proj (𝕜 := ℝ) i + (ζ i) • df p := by
      ext v; simp only [df, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        map_add, map_mul, MvPolynomial.eval_X, apply_ite (MvPolynomial.eval (ζ : V → ℝ)),
        map_zero, FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply,
        EuclideanSpace.coe_proj, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum, add_comm]; congr 1; exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hderiv]; convert hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt using 1
    · ext η; simp
    · rfl

/-- Directional derivative of a polynomial evaluation equals evaluation of `bepPolyDiff`. -/
@[simp] theorem bepDirDeriv_mvPolynomial_eval {V : Type*} [Finite V] (p : MvPolynomial V ℝ)
    (x y : V) (ζ : EuclideanSpace ℝ V) :
    bepDirDeriv (fun η : EuclideanSpace ℝ V ↦ MvPolynomial.eval (η : V → ℝ) p) x y ζ =
      MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) := by
  classical
  have := Fintype.ofFinite V
  rw [bepDirDeriv_apply, (hasFDerivAt_eval_mvPolynomial p ζ).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.coe_proj,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, map_sub]

/-- Compatibility of `bepGen` with `bepPolyOp` on polynomial functions. -/
theorem bepGen_mvPolynomial_eval {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (p : MvPolynomial V ℝ) (ζ : EuclideanSpace ℝ V) :
    bepGen c α (fun η : EuclideanSpace ℝ V ↦ MvPolynomial.eval (η : V → ℝ) p) ζ =
      MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α p) := by
  have h1 (x y : V) :
      bepDirDeriv (fun η : EuclideanSpace ℝ V ↦ MvPolynomial.eval (η : V → ℝ) p) x y =
        fun η : EuclideanSpace ℝ V ↦
          MvPolynomial.eval (η : V → ℝ) (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) :=
    funext (bepDirDeriv_mvPolynomial_eval p x y)
  rw [bepGen_apply]; simp_rw [h1, bepDirDeriv_mvPolynomial_eval]
  simp only [bepPolyOp_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_sum,
    map_add, map_neg, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Total-energy conservation for `bepPolyOp`: `bepPolyOp c α (∑ z, X z) = 0`. -/
theorem bepPolyOp_sum_X_eq_zero {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepPolyOp c α (∑ z : V, MvPolynomial.X z) = 0 := by
  have hder (x : V) :
      MvPolynomial.pderiv x (∑ z : V, (MvPolynomial.X z : MvPolynomial V ℝ)) = 1 := by
    rw [map_sum, Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ x)).elim)] <;>
      simp +contextual
  rw [bepPolyOp_apply]; simp [hder]

/-- Total-energy conservation for `bepGen`: `bepGen c α (fun ζ ↦ ∑ z, ζ z) ζ = 0`. -/
theorem bepGen_sum_eq_zero {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (ζ : EuclideanSpace ℝ V) : bepGen c α (fun η : EuclideanSpace ℝ V ↦ ∑ z : V, η z) ζ = 0 := by
  rw [show (fun η : EuclideanSpace ℝ V ↦ ∑ z : V, η z) =
      fun η : EuclideanSpace ℝ V ↦ MvPolynomial.eval (η : V → ℝ) (∑ z : V, MvPolynomial.X z) by
    ext η; simp, bepGen_mvPolynomial_eval, bepPolyOp_sum_X_eq_zero, map_zero]

/-- Scaling invariance of `bepGen` at a $C^2$ point `s • ζ`. -/
theorem bepGen_comp_smul_of_contDiffAt {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    {F : EuclideanSpace ℝ V → ℝ} {s : ℝ} {ζ : EuclideanSpace ℝ V}
    (hF : ContDiffAt ℝ 2 F (s • ζ)) :
    bepGen c α (fun η ↦ F (s • η)) ζ = bepGen c α F (s • ζ) := by
  classical
  by_cases hs : s = 0
  · subst hs; have hdir (x y : V) : bepDirDeriv (fun _ : EuclideanSpace ℝ V ↦ F 0) x y =
        fun _ ↦ 0 := by ext η; simp [bepDirDeriv_apply]
    rw [show (fun η : EuclideanSpace ℝ V ↦ F ((0 : ℝ) • η)) = fun _ ↦ F 0 by ext η; simp,
      bepGen_apply]; simp [hdir]
  · obtain ⟨f', ⟨u, hu, hf'⟩, hf'_C1⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hF
    have hpre : (fun η : EuclideanSpace ℝ V ↦ s • η) ⁻¹' u ∈ 𝓝 ζ :=
      (continuous_id.const_smul s).continuousAt.preimage_mem_nhds hu
    let S := s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)
    have hdir_G (x y : V) : bepDirDeriv (fun η ↦ F (s • η)) x y =ᶠ[𝓝 ζ]
        fun η ↦ s * f' (s • η) (EuclideanSpace.single x 1 - EuclideanSpace.single y 1) := by
      filter_upwards [hpre] with η hη
      have hc : HasFDerivAt (fun ξ ↦ F (s • ξ)) ((f' (s • η)).comp S) η :=
        (hf' (s • η) hη).comp η S.hasFDerivAt
      rw [bepDirDeriv_apply, hc.fderiv]; simp [S, smul_apply, smul_eq_mul]
    have hdir_F (x y : V) : bepDirDeriv F x y =ᶠ[𝓝 (s • ζ)]
        fun w ↦ f' w (EuclideanSpace.single x 1 - EuclideanSpace.single y 1) := by
      filter_upwards [hu] with w hw; rw [bepDirDeriv_apply, (hf' w hw).fderiv]
    have hdir2 (x y : V) : bepDirDeriv (bepDirDeriv (fun η ↦ F (s • η)) x y) x y ζ =
        s * (s * bepDirDeriv (bepDirDeriv F x y) x y (s • ζ)) := by
      let v := EuclideanSpace.single x (1 : ℝ) - EuclideanSpace.single y (1 : ℝ)
      let evalV : (EuclideanSpace ℝ V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hderiv_f'V : HasFDerivAt (fun w ↦ f' w v) (evalV.comp (fderiv ℝ f' (s • ζ))) (s • ζ) :=
        evalV.hasFDerivAt.comp (s • ζ) hf'_C1.differentiableAt_one.hasFDerivAt
      have hcomp1 : HasFDerivAt (fun η ↦ f' (s • η) v)
          ((evalV.comp (fderiv ℝ f' (s • ζ))).comp S) ζ := hderiv_f'V.comp ζ S.hasFDerivAt
      rw [bepDirDeriv_apply, (hdir_G x y).fderiv_eq, (hcomp1.const_mul s).fderiv,
        bepDirDeriv_apply, (hdir_F x y).fderiv_eq, hderiv_f'V.fderiv]
      simp [S, evalV, smul_eq_mul]
    simp only [bepGen_apply, PiLp.smul_apply, smul_eq_mul]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [(hdir_G x y).self_of_nhds, (hdir_F x y).self_of_nhds, hdir2 x y]; ring

/-- Scaling invariance of `bepGen` for $C^2$ functions on `EuclideanSpace ℝ V`. -/
theorem bepGen_comp_smul {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    {F : EuclideanSpace ℝ V → ℝ} (hF : ContDiff ℝ 2 F) (s : ℝ) (ζ : EuclideanSpace ℝ V) :
    bepGen c α (fun η ↦ F (s • η)) ζ = bepGen c α F (s • ζ) :=
  bepGen_comp_smul_of_contDiffAt c α hF.contDiffAt

private theorem eq_zero_on_support_of_continuous_of_ae_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Continuous f) (hae : f =ᵐ[μ] 0) :
    ∀ x ∈ μ.support, f x = 0 := by
  intro x hx; by_contra hne
  have hpos := (Measure.mem_support_iff_forall x).mp hx _
    ((isClosed_singleton.isOpen_compl.preimage hf).mem_nhds hne)
  exact hpos.ne' ((show f ⁻¹' ({0}ᶜ : Set ℝ) = {a | ¬f a = 0} by ext a; simp) ▸ ae_iff.mp hae)

private theorem continuous_eval_mvPolynomial {V : Type*} (p : MvPolynomial V ℝ) :
    Continuous (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using continuous_const
  | add p q hp hq => convert hp.add hq using 1; ext ζ; simp
  | mul_X p i hp =>
    convert hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous using 1; ext ζ; simp

/-- A polynomial vanishing a.e. under `dirichletMeasure α` vanishes on all of `simplexSet V`. -/
theorem eval_eq_zero_on_simplexSet_of_ae_zero {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) {p : MvPolynomial V ℝ}
    (hp : (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p) =ᵐ[
      TauCeti.Probability.dirichletMeasure α] 0) :
    ∀ ζ ∈ simplexSet V, MvPolynomial.eval (ζ : V → ℝ) p = 0 := by
  rw [← support_dirichletMeasure_eq_simplexSet hα]
  exact eq_zero_on_support_of_continuous_of_ae_zero (continuous_eval_mvPolynomial p) hp

private theorem bepPolyDiff_eval_eq_zero_on_simplexInterior {V : Type*} [Fintype V]
    {q : MvPolynomial V ℝ}
    (hq : ∀ ζ ∈ simplexInterior V, MvPolynomial.eval (ζ : V → ℝ) q = 0) (x y : V) :
    ∀ ζ ∈ simplexInterior V,
      MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv x q - MvPolynomial.pderiv y q) = 0 := by
  classical
  intro ζ hζ
  let v : EuclideanSpace ℝ V := EuclideanSpace.single x 1 - EuclideanSpace.single y 1
  let γ : ℝ → EuclideanSpace ℝ V := fun t ↦ ζ + t • v
  have hv_sum : ∑ z : V, v z = 0 := by simp [v, PiLp.sub_apply, PiLp.single_apply]
  have hopen_pos : IsOpen {ξ : EuclideanSpace ℝ V | ∀ z : V, 0 < ξ z} := by
    rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun z ↦
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) z).continuous
  have hnhds :
      ∀ᶠ t in 𝓝 (0 : ℝ), MvPolynomial.eval ((γ t : EuclideanSpace ℝ V) : V → ℝ) q = 0 := by
    filter_upwards [(hopen_pos.preimage
      (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
      (by simpa [γ] using hζ.1)] with t ht
    exact hq _ ⟨ht, by simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hζ.2, hv_sum, mul_zero, add_zero]⟩
  have hcomp := (hasFDerivAt_eval_mvPolynomial q (γ 0)).comp_hasDerivAt 0
    (by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ)
  have hderiv_zero :
      deriv (fun t : ℝ ↦ MvPolynomial.eval ((γ t : EuclideanSpace ℝ V) : V → ℝ) q) 0 = 0 :=
    (Filter.EventuallyEq.deriv_eq hnhds).trans (by simp)
  rw [← Function.comp_def (fun η : EuclideanSpace ℝ V ↦ MvPolynomial.eval (η : V → ℝ) q) γ,
    hcomp.deriv] at hderiv_zero
  simpa [γ, v, ← (hasFDerivAt_eval_mvPolynomial q ζ).fderiv, ← bepDirDeriv_apply,
    bepDirDeriv_mvPolynomial_eval] using hderiv_zero

/-- If a polynomial vanishes a.e. under `dirichletMeasure α`, then `bepPolyOp c α p` also
vanishes everywhere on `simplexSet V`. -/
theorem bepPolyOp_eq_zero_on_simplexSet_of_ae_zero {V : Type*} [Fintype V] [Nonempty V]
    (c : V → V → ℝ) {α : V → ℝ} (hα : ∀ x : V, 0 < α x) {p : MvPolynomial V ℝ}
    (hp : (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p) =ᵐ[
      TauCeti.Probability.dirichletMeasure α] 0) :
    ∀ ζ ∈ simplexSet V, MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α p) = 0 := by
  have hp_int : ∀ ζ ∈ simplexInterior V, MvPolynomial.eval (ζ : V → ℝ) p = 0 := fun ζ hζ ↦
    eval_eq_zero_on_simplexSet_of_ae_zero hα hp ζ (simplexInterior_subset_simplexSet V hζ)
  have h1 (x y : V) := bepPolyDiff_eval_eq_zero_on_simplexInterior hp_int x y
  have h2 (x y : V) := bepPolyDiff_eval_eq_zero_on_simplexInterior (h1 x y) x y
  have hint : ∀ ζ ∈ simplexInterior V, MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α p) = 0 := by
    intro ζ hζ; simp only [bepPolyOp_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_mul, map_sum, map_add, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_, mul_zero]
    rw [h1 x y ζ hζ, h2 x y ζ hζ]; ring
  exact fun ζ hζ ↦ (isClosed_singleton.preimage
    (continuous_eval_mvPolynomial (bepPolyOp c α p))).closure_subset_iff.mpr hint
    (closure_simplexInterior hζ)

end DifferentialGenerator

/-! ### 3. Dirichlet measure integration by parts, symmetry, and nonnegativity -/

section DirichletIBP

/-- Every polynomial evaluation is integrable under `dirichletMeasure α`. -/
theorem integrable_eval_mvPolynomial_dirichletMeasure {V : Type*} [Fintype V] (α : V → ℝ)
    (p : MvPolynomial V ℝ) :
    Integrable (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p)
      (TauCeti.Probability.dirichletMeasure α) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => convert hp.add hq using 1; ext ζ; simp
  | monomial m a =>
    convert (TauCeti.Probability.integrable_prod_pow_dirichletMeasure α m).const_mul a using 2
      with ζ; rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private theorem integrable_eval_mul {V : Type*} [Fintype V] (α : V → ℝ)
    (p q : MvPolynomial V ℝ) : Integrable (fun ζ : EuclideanSpace ℝ V ↦
      MvPolynomial.eval (ζ : V → ℝ) p * MvPolynomial.eval (ζ : V → ℝ) q)
      (TauCeti.Probability.dirichletMeasure α) := by
  convert integrable_eval_mvPolynomial_dirichletMeasure α (p * q) using 2 with ζ; simp

private theorem integral_coord_mul_prod_pow_dirichletMeasure {V : Type*} [Fintype V]
    {α : V → ℝ} (hα : ∀ z : V, 0 < α z) (s : V → ℕ) (x : V) :
    ∫ ζ : EuclideanSpace ℝ V, ζ x * (∏ z : V, ζ z ^ s z)
        ∂(TauCeti.Probability.dirichletMeasure α) =
      ((α x + (s x : ℝ)) / (alphaSum α + ∑ z : V, (s z : ℝ))) *
        ∫ ζ : EuclideanSpace ℝ V, (∏ z : V, ζ z ^ s z)
          ∂(TauCeti.Probability.dirichletMeasure α) := by
  classical
  have : Nonempty V := ⟨x⟩; let s' : V → ℕ := fun z ↦ if z = x then s x + 1 else s z
  have hprod_eq (ζ : EuclideanSpace ℝ V) : ζ x * (∏ z : V, ζ z ^ s z) = ∏ z : V, ζ z ^ s' z := by
    have hr : ∏ z ∈ Finset.univ.erase x, ζ z ^ s z = ∏ z ∈ Finset.univ.erase x, ζ z ^ s' z :=
      Finset.prod_congr rfl fun z hz ↦ by simp [s', Finset.ne_of_mem_erase hz]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), hr]; simp [s', pow_succ', mul_assoc]
  simp_rw [hprod_eq]; rw [TauCeti.Probability.integral_prod_pow_dirichletMeasure hα s',
    TauCeti.Probability.integral_prod_pow_dirichletMeasure hα s]
  have hsum_s' : ∑ z : V, (s' z : ℝ) = (∑ z : V, (s z : ℝ)) + 1 := by
    have hr : ∑ z ∈ Finset.univ.erase x, (s' z : ℝ) = ∑ z ∈ Finset.univ.erase x, (s z : ℝ) :=
      Finset.sum_congr rfl fun z hz ↦ by simp [s', Finset.ne_of_mem_erase hz]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hr]; simp [s', Nat.cast_add]; ring
  have hprod_Gamma : ∏ z : V, Real.Gamma (α z + (s' z : ℝ)) / Real.Gamma (α z) =
      (α x + (s x : ℝ)) * ∏ z : V, Real.Gamma (α z + (s z : ℝ)) / Real.Gamma (α z) := by
    have hr : ∏ z ∈ Finset.univ.erase x, Real.Gamma (α z + (s' z : ℝ)) / Real.Gamma (α z) =
        ∏ z ∈ Finset.univ.erase x, Real.Gamma (α z + (s z : ℝ)) / Real.Gamma (α z) :=
      Finset.prod_congr rfl fun z hz ↦ by simp [s', Finset.ne_of_mem_erase hz]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), hr,
      show α x + (s' x : ℝ) = (α x + (s x : ℝ)) + 1 by simp [s', Nat.cast_add, add_assoc],
      Real.Gamma_add_one (by have := hα x; positivity)]; ring
  have hAs_pos : 0 < (∑ z : V, α z) + ∑ z : V, (s z : ℝ) := add_pos_of_pos_of_nonneg
    (Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty) (by positivity)
  have hG_ne := (Real.Gamma_pos_of_pos hAs_pos).ne'
  rw [hsum_s', ← add_assoc, Real.Gamma_add_one hAs_pos.ne', hprod_Gamma, alphaSum_apply]
  field_simp

/-- Fundamental Dirichlet integration by parts identity on a single monomial. -/
theorem integral_monomial_dirichlet_ibp {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ z : V, 0 < α z) (s : V → ℕ) (x y : V) :
    ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ)
        ((MvPolynomial.pderiv (R := ℝ) x - MvPolynomial.pderiv (R := ℝ) y)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm s) 1))
      ∂(TauCeti.Probability.dirichletMeasure α) =
    ∫ ζ : EuclideanSpace ℝ V, (α y * ζ x - α x * ζ y) * MvPolynomial.eval (ζ : V → ℝ)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm s) 1)
      ∂(TauCeti.Probability.dirichletMeasure α) := by
  classical
  have : Nonempty V := ⟨x⟩; let m : V →₀ ℕ := Finsupp.equivFunOnFinite.symm s
  let M : MvPolynomial V ℝ := MvPolynomial.monomial m (1 : ℝ)
  let π := TauCeti.Probability.dirichletMeasure α
  have hm_eval (ζ : EuclideanSpace ℝ V) :
      MvPolynomial.eval (ζ : V → ℝ) M = ∏ z : V, ζ z ^ s z := by
    dsimp only [M]; rw [MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
  let I : ℝ := ∫ ζ : EuclideanSpace ℝ V, (∏ z : V, ζ z ^ s z) ∂π
  let denom : ℝ := alphaSum α + ∑ z : V, (s z : ℝ)
  have h_one_step (u v : V) : ∫ ζ : EuclideanSpace ℝ V,
      (ζ u * ζ v) * MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv u M) ∂π =
      ((s u : ℝ) * (α v + (s v : ℝ)) / denom) * I := by
    dsimp only [M]; rw [MvPolynomial.pderiv_monomial, one_mul]
    have hm_u : (m u : ℝ) = (s u : ℝ) := rfl
    by_cases hsu : s u = 0
    · simp [hsu, hm_u]
    · have h1le : 1 ≤ s u := Nat.pos_of_ne_zero hsu
      have hfun (ζ : EuclideanSpace ℝ V) : (ζ u * ζ v) * MvPolynomial.eval (ζ : V → ℝ)
            (MvPolynomial.monomial (m - Finsupp.single u (1 : ℕ)) (m u : ℝ)) =
          (s u : ℝ) * (ζ v * ∏ z : V, ζ z ^ s z) := by
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hrest : ∏ z ∈ Finset.univ.erase u, ζ z ^ ((m - Finsupp.single u (1 : ℕ)) z) =
            ∏ z ∈ Finset.univ.erase u, ζ z ^ s z := Finset.prod_congr rfl fun z hz ↦ by
          change ζ z ^ (m z - Finsupp.single u (1 : ℕ) z) = _
          rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hz), Nat.sub_zero]; rfl
        rw [hm_u, ← show ζ u * ∏ z : V, ζ z ^ ((m - Finsupp.single u (1 : ℕ)) z) =
            ∏ z : V, ζ z ^ s z by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), hrest,
            show (m - Finsupp.single u (1 : ℕ)) u = s u - 1 by
              change m u - Finsupp.single u (1 : ℕ) u = s u - 1
              rw [Finsupp.single_eq_same]; rfl, ← mul_assoc]; congr 1
          conv_rhs => rw [← Nat.sub_add_cancel h1le, pow_succ']]; ring
      simp_rw [hfun]; rw [integral_const_mul, integral_coord_mul_prod_pow_dirichletMeasure hα s v]
      simp only [I, denom]; ring
  have hint_p (u : V) : Integrable (fun ζ : EuclideanSpace ℝ V ↦
      (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv u M)) π := by
    convert integrable_eval_mul α (MvPolynomial.X x * MvPolynomial.X y)
      (MvPolynomial.pderiv u M) using 2 with ζ; simp
  have hLHS : ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ)
        ((MvPolynomial.pderiv (R := ℝ) x - MvPolynomial.pderiv (R := ℝ) y) M) ∂π =
      (((s x : ℝ) * (α y + (s y : ℝ)) - (s y : ℝ) * (α x + (s x : ℝ))) / denom) * I := by
    have hsub := integral_sub (hint_p x) (hint_p y); dsimp only [Pi.sub_apply] at hsub
    rw [show (fun ζ : EuclideanSpace ℝ V ↦ (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ)
          ((MvPolynomial.pderiv (R := ℝ) x - MvPolynomial.pderiv (R := ℝ) y) M)) =
        fun ζ : EuclideanSpace ℝ V ↦
          (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv x M) -
            (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv y M) by
      ext ζ; change (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ)
        (MvPolynomial.pderiv x M - MvPolynomial.pderiv y M) = _; simp [mul_sub],
      hsub, integral_congr_ae (μ := π) (Filter.Eventually.of_forall fun ζ ↦
        show (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv y M) =
          (ζ y * ζ x) * MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv y M) by ring),
      h_one_step x y, h_one_step y x]; ring
  have hint_r (c0 : ℝ) (u : V) :
      Integrable (fun ζ : EuclideanSpace ℝ V ↦ c0 * (ζ u * ∏ z : V, ζ z ^ s z)) π := by
    convert integrable_eval_mul α (MvPolynomial.C c0 * MvPolynomial.X u) M using 2 with ζ
    simp [hm_eval, mul_assoc]
  have hRHS : ∫ ζ : EuclideanSpace ℝ V,
        (α y * ζ x - α x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) M ∂π =
      ((α y * (α x + (s x : ℝ)) - α x * (α y + (s y : ℝ))) / denom) * I := by
    have hsub := integral_sub (hint_r (α y) x) (hint_r (α x) y); dsimp only [Pi.sub_apply] at hsub
    rw [show (fun ζ : EuclideanSpace ℝ V ↦
          (α y * ζ x - α x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) M) =
        fun ζ : EuclideanSpace ℝ V ↦
          α y * (ζ x * ∏ z : V, ζ z ^ s z) - α x * (ζ y * ∏ z : V, ζ z ^ s z) by
      ext ζ; simp [hm_eval]; ring, hsub, integral_const_mul, integral_const_mul,
      integral_coord_mul_prod_pow_dirichletMeasure hα s x,
      integral_coord_mul_prod_pow_dirichletMeasure hα s y]; simp only [I, denom]; ring
  change _ = _; rw [hLHS, hRHS]; ring

/-- Dirichlet integration by parts identity for arbitrary multivariate polynomials `P`. -/
theorem integral_mvPolynomial_dirichlet_ibp {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ z : V, 0 < α z) (x y : V) (P : MvPolynomial V ℝ) :
    ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) *
      MvPolynomial.eval (ζ : V → ℝ)
        ((MvPolynomial.pderiv (R := ℝ) x - MvPolynomial.pderiv (R := ℝ) y) P)
      ∂(TauCeti.Probability.dirichletMeasure α) =
    ∫ ζ : EuclideanSpace ℝ V, (α y * ζ x - α x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) P
      ∂(TauCeti.Probability.dirichletMeasure α) := by
  let π := TauCeti.Probability.dirichletMeasure α
  let D := MvPolynomial.pderiv (R := ℝ) x - MvPolynomial.pderiv (R := ℝ) y
  change ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) (D P) ∂π = _
  have hint_l (Q : MvPolynomial V ℝ) : Integrable
      (fun ζ : EuclideanSpace ℝ V ↦ (ζ x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) (D Q)) π := by
    convert integrable_eval_mul α (MvPolynomial.X x * MvPolynomial.X y) (D Q) using 2 with ζ; simp
  have hint_r (Q : MvPolynomial V ℝ) : Integrable (fun ζ : EuclideanSpace ℝ V ↦
      (α y * ζ x - α x * ζ y) * MvPolynomial.eval (ζ : V → ℝ) Q) π := by
    convert integrable_eval_mul α (MvPolynomial.C (α y) * MvPolynomial.X x -
      MvPolynomial.C (α x) * MvPolynomial.X y) Q using 2 with ζ; simp
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    have hadd_l := integral_add (hint_l P) (hint_l Q)
    have hadd_r := integral_add (hint_r P) (hint_r Q)
    dsimp only [Pi.add_apply] at hadd_l hadd_r
    convert congrArg₂ (· + ·) hP hQ using 1 <;> [rw [← hadd_l]; rw [← hadd_r]] <;>
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_) <;>
      simp only [D, map_add, mul_add]
  | monomial m a =>
    rw [show MvPolynomial.monomial m a = a • MvPolynomial.monomial m (1 : ℝ) by
      simp [MvPolynomial.smul_monomial]]
    have hder : D (a • MvPolynomial.monomial m (1 : ℝ)) =
        MvPolynomial.C a * D (MvPolynomial.monomial m (1 : ℝ)) := by
      change MvPolynomial.pderiv x (a • MvPolynomial.monomial m 1) -
          MvPolynomial.pderiv y (a • MvPolynomial.monomial m 1) =
        MvPolynomial.C a * (MvPolynomial.pderiv x (MvPolynomial.monomial m 1) -
          MvPolynomial.pderiv y (MvPolynomial.monomial m 1))
      simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_sub]
    have hstep := congrArg (a * ·) (integral_monomial_dirichlet_ibp hα (fun z ↦ m z) x y)
    rw [show Finsupp.equivFunOnFinite.symm (fun z ↦ m z) = m by ext z; rfl] at hstep
    convert hstep using 1 <;> rw [← integral_const_mul] <;>
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    · dsimp only [D] at hder ⊢; rw [hder, map_mul, MvPolynomial.eval_C]; ring
    · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]; ring

/-- Dirichlet carré-du-champ identity for `bepPolyOp` under `dirichletMeasure α`. -/
theorem integral_eval_mul_bepPolyOp {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ z : V, 0 < α z) (c : V → V → ℝ) (p q : MvPolynomial V ℝ) :
    ∫ ζ : EuclideanSpace ℝ V,
      MvPolynomial.eval (ζ : V → ℝ) p * MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α q)
      ∂(TauCeti.Probability.dirichletMeasure α) =
    -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y *
      ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) *
        MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) *
        MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv x q - MvPolynomial.pderiv y q)
        ∂(TauCeti.Probability.dirichletMeasure α) := by
  let π := TauCeti.Probability.dirichletMeasure α
  let termPoly (x y : V) : MvPolynomial V ℝ :=
    -(MvPolynomial.C (α y) * MvPolynomial.X x - MvPolynomial.C (α x) * MvPolynomial.X y) *
        (p * (MvPolynomial.pderiv x q - MvPolynomial.pderiv y q)) +
      MvPolynomial.X x * MvPolynomial.X y *
        (p * (MvPolynomial.pderiv x (MvPolynomial.pderiv x q - MvPolynomial.pderiv y q) -
          MvPolynomial.pderiv y (MvPolynomial.pderiv x q - MvPolynomial.pderiv y q)))
  have hev_lhs : (fun ζ : EuclideanSpace ℝ V ↦
        MvPolynomial.eval (ζ : V → ℝ) p * MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α q)) =
      fun ζ : EuclideanSpace ℝ V ↦
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y * MvPolynomial.eval (ζ : V → ℝ) (termPoly x y) := by
    ext ζ; simp only [bepPolyOp_apply, termPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_mul, map_sum, map_add, map_neg, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hterm (x y : V) :
      ∫ ζ : EuclideanSpace ℝ V, MvPolynomial.eval (ζ : V → ℝ) (termPoly x y) ∂π =
      - ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) *
          MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) *
          MvPolynomial.eval (ζ : V → ℝ)
            (MvPolynomial.pderiv x q - MvPolynomial.pderiv y q) ∂π := by
    let D := bepPolyDiff (V := V) x y
    let P := p * D q
    let Q₁ := MvPolynomial.X x * MvPolynomial.X y * D P
    let Q₂ := (MvPolynomial.C (α y) * MvPolynomial.X x -
      MvPolynomial.C (α x) * MvPolynomial.X y) * P
    let Q₃ := MvPolynomial.X x * MvPolynomial.X y * D p * D q
    have hsplit_poly : termPoly x y = (Q₁ - Q₂) - Q₃ := by
      dsimp only [Q₁, Q₂, Q₃]; rw [show D P = D p * D q + p * D (D q) by
        change D (p * D q) = _; rw [D.leibniz]; simp only [smul_eq_mul]; ring]
      change -(MvPolynomial.C (α y) * MvPolynomial.X x -
          MvPolynomial.C (α x) * MvPolynomial.X y) * (p * D q) +
        MvPolynomial.X x * MvPolynomial.X y * (p * D (D q)) = _; ring
    have hint1 := integrable_eval_mvPolynomial_dirichletMeasure α Q₁
    have hint2 := integrable_eval_mvPolynomial_dirichletMeasure α Q₂
    have hint3 := integrable_eval_mvPolynomial_dirichletMeasure α Q₃
    have hsub12 := integral_sub hint1 hint2
    have hsub123 := integral_sub (hint1.sub hint2) hint3; dsimp only [Pi.sub_apply] at hsub123
    rw [hsplit_poly, show (fun ζ : EuclideanSpace ℝ V ↦
          MvPolynomial.eval (ζ : V → ℝ) ((Q₁ - Q₂) - Q₃)) =
        fun ζ : EuclideanSpace ℝ V ↦
          (MvPolynomial.eval (ζ : V → ℝ) Q₁ - MvPolynomial.eval (ζ : V → ℝ) Q₂) -
            MvPolynomial.eval (ζ : V → ℝ) Q₃ by ext ζ; simp, hsub123, hsub12,
      show ∫ ζ : EuclideanSpace ℝ V, MvPolynomial.eval (ζ : V → ℝ) Q₁ ∂π =
          ∫ ζ : EuclideanSpace ℝ V, MvPolynomial.eval (ζ : V → ℝ) Q₂ ∂π by
        simpa [Q₁, Q₂, D, bepPolyDiff_def, mul_assoc] using
          integral_mvPolynomial_dirichlet_ibp hα x y P, sub_self, zero_sub]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by
      simp only [Q₃, D, bepPolyDiff_apply, map_mul, MvPolynomial.eval_X, mul_assoc])
  have hinner (x : V) :
      ∫ ζ : EuclideanSpace ℝ V, ∑ y : V, c x y * MvPolynomial.eval (ζ : V → ℝ) (termPoly x y) ∂π =
        -∑ y : V, c x y * ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) *
          MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p) *
          MvPolynomial.eval (ζ : V → ℝ)
            (MvPolynomial.pderiv x q - MvPolynomial.pderiv y q) ∂π := by
    rw [integral_finsetSum _ fun y _ ↦
        (integrable_eval_mvPolynomial_dirichletMeasure α _).const_mul _,
      Finset.sum_congr rfl fun y _ ↦ by rw [integral_const_mul, hterm, mul_neg],
      Finset.sum_neg_distrib]
  change _ = _; rw [hev_lhs, integral_const_mul, integral_finsetSum _ fun x _ ↦
      integrable_finsetSum _ fun y _ ↦
        (integrable_eval_mvPolynomial_dirichletMeasure α _).const_mul _,
    Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_neg_distrib]; ring

/-- Formal self-adjointness (symmetry) of `bepPolyOp` with respect to `dirichletMeasure α`. -/
theorem integral_eval_mul_bepPolyOp_comm {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ z : V, 0 < α z) (c : V → V → ℝ) (p q : MvPolynomial V ℝ) :
    ∫ ζ : EuclideanSpace ℝ V,
      MvPolynomial.eval (ζ : V → ℝ) p * MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α q)
      ∂(TauCeti.Probability.dirichletMeasure α) =
    ∫ ζ : EuclideanSpace ℝ V,
      MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α p) * MvPolynomial.eval (ζ : V → ℝ) q
      ∂(TauCeti.Probability.dirichletMeasure α) := by
  rw [integral_eval_mul_bepPolyOp hα c p q]
  conv_rhs => arg 2; ext ζ; rw [mul_comm]
  rw [integral_eval_mul_bepPolyOp hα c q p]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by ring)

private theorem integral_eval_mul_neg_bepPolyOp_eq {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ z : V, 0 < α z) (c : V → V → ℝ) (p : MvPolynomial V ℝ) :
    ∫ ζ : EuclideanSpace ℝ V,
      MvPolynomial.eval (ζ : V → ℝ) p * (-MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α p))
      ∂(TauCeti.Probability.dirichletMeasure α) =
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y *
      ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) *
        (MvPolynomial.eval (ζ : V → ℝ) (MvPolynomial.pderiv x p - MvPolynomial.pderiv y p)) ^ 2
        ∂(TauCeti.Probability.dirichletMeasure α) := by
  simp_rw [mul_neg]; rw [integral_neg, integral_eval_mul_bepPolyOp hα c p p, neg_mul, neg_neg]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by ring)

/-- Nonnegativity of `-bepPolyOp` as a quadratic form in $L^2(\Delta_V, \pi)$. -/
theorem integral_eval_mul_neg_bepPolyOp_nonneg {V : Type*} [Fintype V] {c : V → V → ℝ}
    {α : V → ℝ} (hc : ∀ x y : V, 0 ≤ c x y) (hα : ∀ z : V, 0 < α z) (p : MvPolynomial V ℝ) :
    0 ≤ ∫ ζ : EuclideanSpace ℝ V,
      MvPolynomial.eval (ζ : V → ℝ) p * (-MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α p))
      ∂(TauCeti.Probability.dirichletMeasure α) := by
  rw [integral_eval_mul_neg_bepPolyOp_eq hα c p]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (hc x y) (integral_nonneg_of_ae ?_))
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure] with ζ hζ
  exact mul_nonneg (mul_nonneg (hζ x).le (hζ y).le) (sq_nonneg _)

/-- Simplicity of the zero eigenvalue of `bepPolyOp` on polynomials: the Dirichlet energy
vanishes if and only if `p` is constant on `simplexSet V`. -/
theorem integral_eval_mul_neg_bepPolyOp_eq_zero_iff {V : Type*} [Fintype V] {c : V → V → ℝ}
    {α : V → ℝ} (hG : (supportGraph c).Connected) (hc : ∀ x y : V, 0 ≤ c x y)
    (hα : ∀ z : V, 0 < α z) (p : MvPolynomial V ℝ) :
    (∫ ζ : EuclideanSpace ℝ V,
      MvPolynomial.eval (ζ : V → ℝ) p * (-MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α p))
      ∂(TauCeti.Probability.dirichletMeasure α)) = 0 ↔
      ∃ a : ℝ, ∀ ζ ∈ simplexSet V, MvPolynomial.eval (ζ : V → ℝ) p = a := by
  classical
  have : Nonempty V := hG.nonempty
  let π := TauCeti.Probability.dirichletMeasure α
  let Dp (x y : V) := MvPolynomial.pderiv x p - MvPolynomial.pderiv y p
  constructor
  · intro hzero; rw [integral_eval_mul_neg_bepPolyOp_eq hα c p] at hzero
    have hsum_zero : ∑ x : V, ∑ y : V, c x y *
        ∫ ζ : EuclideanSpace ℝ V, (ζ x * ζ y) * (MvPolynomial.eval (ζ : V → ℝ) (Dp x y)) ^ 2 ∂π =
        0 := by dsimp only [Dp]; linarith
    have hint_ae (x y : V) : 0 ≤ᵐ[π] fun ζ : EuclideanSpace ℝ V ↦
        (ζ x * ζ y) * (MvPolynomial.eval (ζ : V → ℝ) (Dp x y)) ^ 2 := by
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure] with ζ hζ
      exact mul_nonneg (mul_nonneg (hζ x).le (hζ y).le) (sq_nonneg _)
    have hterm_nonneg (x y : V) := mul_nonneg (hc x y) (integral_nonneg_of_ae (hint_ae x y))
    have houter := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nonneg x y)).mp hsum_zero
    have hadj_diff (x y : V) (hadj : (supportGraph c).Adj x y) :
        ∀ ζ ∈ simplexSet V, MvPolynomial.eval (ζ : V → ℝ) (Dp x y) = 0 := by
      have hy_term := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ hterm_nonneg x z)).mp
        (houter x (Finset.mem_univ x)) y (Finset.mem_univ y)
      have hint_zero := (mul_eq_zero.mp hy_term).resolve_left (supportGraph_adj_pos_left hadj).ne'
      have hint_int : Integrable (fun ζ : EuclideanSpace ℝ V ↦
          (ζ x * ζ y) * (MvPolynomial.eval (ζ : V → ℝ) (Dp x y)) ^ 2) π := by
        convert integrable_eval_mul α (MvPolynomial.X x * MvPolynomial.X y) (Dp x y ^ 2)
          using 2 with ζ; simp
      refine eval_eq_zero_on_simplexSet_of_ae_zero hα ?_
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (hint_ae x y) hint_int).mp hint_zero,
        TauCeti.Probability.ae_pos_dirichletMeasure] with ζ hζ0 hζpos
      exact sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hζ0).resolve_left (mul_pos (hζpos x) (hζpos y)).ne')
    have hgrad_const : ∀ η ∈ simplexInterior V, ∀ x y : V,
        MvPolynomial.eval (η : V → ℝ) (MvPolynomial.pderiv x p) =
          MvPolynomial.eval (η : V → ℝ) (MvPolynomial.pderiv y p) := by
      intro η hη x y; obtain ⟨w⟩ := hG x y
      induction w with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        have hsub := hadj_diff u v hadj η (simplexInterior_subset_simplexSet V hη)
        dsimp only [Dp] at hsub; rw [map_sub] at hsub; exact (sub_eq_zero.mp hsub).trans ih
    let u := uniformSimplexPoint V
    obtain ⟨hu_pos, hu_sum⟩ := uniformSimplexPoint_mem V
    have hint_const : ∀ ζ ∈ simplexInterior V,
        MvPolynomial.eval (ζ : V → ℝ) p = MvPolynomial.eval (u : V → ℝ) p := by
      intro ζ hζ
      let γ (t : ℝ) : EuclideanSpace ℝ V := (1 - t) • u + t • ζ
      let grad (η : EuclideanSpace ℝ V) (z : V) : ℝ :=
        MvPolynomial.eval (η : V → ℝ) (MvPolynomial.pderiv z p)
      let g : ℝ → ℝ := fun t ↦ MvPolynomial.eval ((γ t : EuclideanSpace ℝ V) : V → ℝ) p
      have hdiff (t : ℝ) : HasDerivAt g (∑ z : V, (ζ z - u z) * grad (γ t) z) t := by
        have hγ : HasDerivAt γ (ζ - u) t := by
          rw [show γ = fun s ↦ u + s • (ζ - u) by
            ext s; dsimp only [γ]; rw [sub_smul, one_smul, smul_sub, sub_eq_add_neg,
              sub_eq_add_neg, add_assoc, add_comm (-(s • u))]]
          simpa using ((hasDerivAt_id t).smul_const (ζ - u)).const_add u
        have hd := (hasFDerivAt_eval_mvPolynomial p (γ t)).comp_hasDerivAt t hγ
        rw [Function.comp_def] at hd
        rwa [show ((∑ z : V, grad (γ t) z • EuclideanSpace.proj (𝕜 := ℝ) z) (ζ - u)) =
            ∑ z : V, (ζ z - u z) * grad (γ t) z by
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.coe_proj,
            PiLp.sub_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _] at hd
      have hderiv_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
        intro t ht
        have hη : γ t ∈ simplexInterior V :=
          convex_simplexInterior V ⟨hu_pos, hu_sum⟩ hζ (sub_nonneg.mpr ht.2) ht.1 (by ring)
        obtain ⟨z₀⟩ := ‹Nonempty V›
        have hsum_z : ∑ z : V, (ζ z - u z) * grad (γ t) z = 0 := by
          calc ∑ z : V, (ζ z - u z) * grad (γ t) z
              = ∑ z : V, (ζ z - u z) * grad (γ t) z₀ :=
                Finset.sum_congr rfl fun z _ ↦ by dsimp only [grad]; rw [hgrad_const _ hη z z₀]
            _ = (∑ z : V, (ζ z - u z)) * grad (γ t) z₀ := (Finset.sum_mul ..).symm
            _ = 0 := by rw [Finset.sum_sub_distrib, hζ.2, hu_sum, sub_self, zero_mul]
        have ht' := hdiff t; rwa [hsum_z] at ht'
      obtain ⟨c₀, _, hc₀⟩ :=
        exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) (by norm_num : (0 : ℝ) < 1)
          (continuous_iff_continuousAt.mpr fun t ↦ (hdiff t).continuousAt).continuousOn
          (fun t ht ↦ hderiv_zero t (Set.Ioo_subset_Icc_self ht))
      have hg10 : g 1 = g 0 := by field_simp at hc₀; linarith
      simpa [g, γ] using hg10
    exact ⟨MvPolynomial.eval (u : V → ℝ) p, fun ζ hζ ↦
      (isClosed_singleton.preimage (continuous_eval_mvPolynomial p)).closure_subset_iff.mpr
        hint_const (closure_simplexInterior hζ)⟩
  · rintro ⟨a, ha⟩
    have hconst_ae :
        (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) (p - MvPolynomial.C a)) =ᵐ[π]
          0 := by filter_upwards [ae_mem_simplexSet_dirichletMeasure α] with ζ hζ; simp [ha ζ hζ]
    have hbep0 : ∀ ζ ∈ simplexSet V, MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α p) = 0 :=
      fun ζ hζ ↦ by simpa [map_sub, bepPolyOp_C] using
        bepPolyOp_eq_zero_on_simplexSet_of_ae_zero c hα hconst_ae ζ hζ
    rw [integral_congr_ae (g := (0 : EuclideanSpace ℝ V → ℝ)) ?_]; · simp
    filter_upwards [ae_mem_simplexSet_dirichletMeasure α] with ζ hζ
    simp only [Pi.zero_apply]; rw [hbep0 ζ hζ, neg_zero, mul_zero]

end DirichletIBP

/-! ### 4. Gamma--Bernstein / Poisson intertwining $\Lambda_k$, injectivity, and homogenization -/

section PoissonIntertwining

private def xiToFinsupp {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm η

private theorem xiToFinsupp_degree {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) :
    (xiToFinsupp η).degree = k := by
  rw [Finsupp.degree_eq_weight_one]; simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    mul_one]
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · exact η.sum_eq
  · intro x _ hx; exact Finsupp.notMem_support_iff.mp hx

private theorem xiToFinsupp_injective {V : Type*} [Fintype V] {k : ℕ} :
    Function.Injective (xiToFinsupp (V := V) (k := k)) := fun _ _ h ↦
  Xi.ext fun x ↦ congrArg (fun f : V →₀ ℕ ↦ f x) h

private def wPoly {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) : MvPolynomial V ℝ :=
  MvPolynomial.monomial (xiToFinsupp η) (∏ x : V, ((η x).factorial : ℝ)⁻¹)

private theorem wPoly_eq_prod {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) :
    wPoly η = ∏ x : V, MvPolynomial.C (((η x).factorial : ℝ)⁻¹) * MvPolynomial.X x ^ (η x) := by
  classical
  rw [wPoly, Finset.prod_mul_distrib, ← map_prod]
  have hsum (s : Finset V) : ∏ x ∈ s, MvPolynomial.monomial (Finsupp.single x (η x)) (1 : ℝ) =
      MvPolynomial.monomial (∑ x ∈ s, Finsupp.single x (η x)) (1 : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.monomial_mul_monomial,
        one_mul]
  have hpow : ∏ x : V, (MvPolynomial.X x : MvPolynomial V ℝ) ^ (η x) =
      MvPolynomial.monomial (xiToFinsupp η) (1 : ℝ) := by
    simp_rw [MvPolynomial.X_pow_eq_monomial, hsum]; congr 2; ext x
    change (Finsupp.applyAddHom x) (∑ c : V, Finsupp.single c (η c)) = _
    rw [map_sum]; simp [Finsupp.single_apply, xiToFinsupp]
  rw [hpow, MvPolynomial.C_mul_monomial, mul_one]

private theorem eval_wPoly {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) (ζ : V → ℝ) :
    MvPolynomial.eval ζ (wPoly η) = ∏ x : V, ζ x ^ (η x) / ((η x).factorial : ℝ) := by
  rw [wPoly_eq_prod, map_prod]; exact Finset.prod_congr rfl fun x _ ↦ by simp [div_eq_inv_mul]

private theorem pderiv_wPoly_of_one_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (η : Xi V (k + 1)) {x : V} (hx : 1 ≤ η x) :
    MvPolynomial.pderiv x (wPoly η) = wPoly (subSite η hx) := by
  rw [wPoly, MvPolynomial.pderiv_monomial, wPoly, show xiToFinsupp η - Finsupp.single x 1 =
      xiToFinsupp (subSite η hx) by
    ext z; by_cases hzx : z = x <;> [subst hzx; skip] <;>
      simp [xiToFinsupp, Finsupp.tsub_apply, *]]; congr 1
  have hrest : ∏ z ∈ Finset.univ.erase x, ((η z).factorial : ℝ)⁻¹ =
      ∏ z ∈ Finset.univ.erase x, ((subSite η hx z).factorial : ℝ)⁻¹ :=
    Finset.prod_congr rfl fun z hz ↦ by rw [subSite_of_ne η hx (Finset.ne_of_mem_erase hz)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), hrest]
  have hfac_eq : η x = (subSite η hx x) + 1 := by rw [subSite_self]; omega
  have hx_ne : (η x : ℝ) ≠ 0 := by positivity
  have hfac_ne := Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero (subSite η hx x))
  rw [show (((η x).factorial : ℕ) : ℝ) = (η x : ℝ) * (((subSite η hx x).factorial : ℕ) : ℝ) by
    conv_lhs => rw [hfac_eq, Nat.factorial_succ, Nat.cast_mul, ← hfac_eq],
    show xiToFinsupp η x = η x from rfl]; field_simp

private theorem pderiv_wPoly_of_zero {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) {x : V}
    (hx : η x = 0) : MvPolynomial.pderiv x (wPoly η) = 0 := by
  rw [wPoly, MvPolynomial.pderiv_monomial, show xiToFinsupp η x = 0 from hx]; simp

private theorem X_mul_wPoly {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (ξ : Xi V k)
    (x : V) :
    MvPolynomial.X x * wPoly ξ = MvPolynomial.C ((ξ x : ℝ) + 1) * wPoly (addSite ξ x) := by
  rw [wPoly, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, wPoly,
    MvPolynomial.C_mul_monomial, show Finsupp.single x 1 + xiToFinsupp ξ =
      xiToFinsupp (addSite ξ x) by
    ext z; by_cases h : z = x <;> [subst h; skip] <;> simp [xiToFinsupp, add_comm, *]]; congr 1
  have hrest : ∏ z ∈ Finset.univ.erase x, ((ξ z).factorial : ℝ)⁻¹ =
      ∏ z ∈ Finset.univ.erase x, ((addSite ξ x z).factorial : ℝ)⁻¹ :=
    Finset.prod_congr rfl fun z hz ↦ by rw [addSite_of_ne ξ (Finset.ne_of_mem_erase hz)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), hrest,
    addSite_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hx1 : (ξ x : ℝ) + 1 ≠ 0 := by positivity
  have hfac := Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero (ξ x)); field_simp

private theorem X_mul_pderiv_wPoly {V : Type*} [Fintype V] {k : ℕ} (ξ : Xi V k) (x : V) :
    MvPolynomial.X x * MvPolynomial.pderiv x (wPoly ξ) = MvPolynomial.C (ξ x : ℝ) * wPoly ξ := by
  rw [wPoly, MvPolynomial.X_mul_pderiv_monomial, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast]; rfl

private theorem sum_addSite_mul_wPoly {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (x : V) (H : Xi V (m + 1) → ℝ) :
    ∑ ξ : Xi V m, MvPolynomial.C (((ξ x : ℝ) + 1) * H (addSite ξ x)) * wPoly (addSite ξ x) =
      ∑ η : Xi V (m + 1), MvPolynomial.C ((η x : ℝ) * H η) * wPoly η := by
  let F (η : Xi V (m + 1)) := if 1 ≤ η x then MvPolynomial.C ((η x : ℝ) * H η) * wPoly η else 0
  rw [show (∑ ξ : Xi V m,
        MvPolynomial.C (((ξ x : ℝ) + 1) * H (addSite ξ x)) * wPoly (addSite ξ x)) =
      ∑ ξ : Xi V m, F (addSite ξ x) from Finset.sum_congr rfl fun ξ _ ↦ by
        simp only [F, addSite_self, Nat.le_add_left, ↓reduceIte, Nat.cast_add, Nat.cast_one],
    ← sum_filter_one_le_eq_sum_addSite m x F, Finset.sum_filter]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases hx : 1 ≤ η x
  · simp [F, hx]
  · simp [F, show η x = 0 by omega]

/-- Polynomial version of the Poisson / Gamma--Bernstein operator. -/
@[expose] def bepLambdaPoly (V : Type*) [Fintype V] (k : ℕ) :
    (Xi V k → ℝ) →ₗ[ℝ] MvPolynomial V ℝ where
  toFun f := let _ := Classical.decEq V
    ∑ η : Xi V k, MvPolynomial.C (f η) *
      ∏ x : V, MvPolynomial.C (((η x).factorial : ℝ)⁻¹) * MvPolynomial.X x ^ (η x)
  map_add' f g := by dsimp only; simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r f := by
    dsimp only; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.mul_sum, mul_assoc]

/-- Pointwise evaluation formula for `bepLambdaPoly`. -/
@[simp] theorem bepLambdaPoly_apply {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (f : Xi V k → ℝ) :
    bepLambdaPoly V k f = ∑ η : Xi V k, MvPolynomial.C (f η) *
      ∏ x : V, MvPolynomial.C (((η x).factorial : ℝ)⁻¹) * MvPolynomial.X x ^ (η x) := by
  dsimp only [bepLambdaPoly, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); congr 1; exact Subsingleton.elim _ _

/-- Definitional expansion of `bepLambdaPoly`. -/
theorem bepLambdaPoly_def (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    ⇑(bepLambdaPoly V k) = fun f ↦ ∑ η : Xi V k, MvPolynomial.C (f η) *
      ∏ x : V, MvPolynomial.C (((η x).factorial : ℝ)⁻¹) * MvPolynomial.X x ^ (η x) :=
  funext fun f ↦ bepLambdaPoly_apply k f

private theorem bepLambdaPoly_eq_sum_wPoly {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (f : Xi V k → ℝ) :
    bepLambdaPoly V k f = ∑ η : Xi V k, MvPolynomial.C (f η) * wPoly η := by
  rw [bepLambdaPoly_apply]; exact Finset.sum_congr rfl fun η _ ↦ by rw [wPoly_eq_prod]

/-- Every polynomial in the image of `bepLambdaPoly V k` is homogeneous of degree `k`. -/
theorem bepLambdaPoly_isHomogeneous {V : Type*} [Fintype V] (k : ℕ) (f : Xi V k → ℝ) :
    (bepLambdaPoly V k f).IsHomogeneous k := by
  classical
  rw [bepLambdaPoly_eq_sum_wPoly]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun η _ ↦ ?_
  rw [wPoly, MvPolynomial.C_mul_monomial]
  exact MvPolynomial.isHomogeneous_monomial _ (xiToFinsupp_degree η)

/-- Every polynomial in the image of `bepLambdaPoly V k` has total degree at most `k`. -/
theorem bepLambdaPoly_totalDegree_le {V : Type*} [Fintype V] (k : ℕ) (f : Xi V k → ℝ) :
    (bepLambdaPoly V k f).totalDegree ≤ k := (bepLambdaPoly_isHomogeneous k f).totalDegree_le

private theorem coeff_bepLambdaPoly {V : Type*} [Fintype V] (k : ℕ) (f : Xi V k → ℝ)
    (ξ : Xi V k) :
    (bepLambdaPoly V k f).coeff (xiToFinsupp ξ) = f ξ * ∏ x : V, ((ξ x).factorial : ℝ)⁻¹ := by
  classical
  rw [bepLambdaPoly_eq_sum_wPoly, MvPolynomial.coeff_sum,
    Finset.sum_eq_single ξ _ (fun h ↦ (h (Finset.mem_univ ξ)).elim)]
  · simp [wPoly, MvPolynomial.C_mul_monomial]
  · intro η _ hne
    have hne' : xiToFinsupp η ≠ xiToFinsupp ξ := fun h ↦ hne (xiToFinsupp_injective h)
    simp [wPoly, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, hne']

/-- Analytic Poisson / Gamma--Bernstein operator. -/
@[expose] def bepLambda (V : Type*) [Fintype V] (k : ℕ) :
    (Xi V k → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ V → ℝ) where
  toFun f ζ := let _ := Classical.decEq V
    ∑ η : Xi V k, (∏ x : V, ζ x ^ (η x) / ((η x).factorial : ℝ)) * f η
  map_add' f g := by dsimp only; ext ζ; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    dsimp only; ext ζ; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ ↦ by ring

/-- Pointwise evaluation formula for `bepLambda`. -/
@[simp] theorem bepLambda_apply {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (f : Xi V k → ℝ)
    (ζ : EuclideanSpace ℝ V) :
    bepLambda V k f ζ = ∑ η : Xi V k, (∏ x : V, ζ x ^ (η x) / ((η x).factorial : ℝ)) * f η := by
  dsimp only [bepLambda, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); congr 1; exact Subsingleton.elim _ _

/-- Definitional expansion of `bepLambda`. -/
theorem bepLambda_def (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    ⇑(bepLambda V k) = fun f ζ ↦
      ∑ η : Xi V k, (∏ x : V, ζ x ^ (η x) / ((η x).factorial : ℝ)) * f η :=
  funext fun f ↦ funext fun ζ ↦ bepLambda_apply k f ζ

/-- `bepLambda V k f` is the evaluation of the polynomial `bepLambdaPoly V k f`. -/
theorem bepLambda_eq_eval_bepLambdaPoly {V : Type*} [Fintype V] (k : ℕ) (f : Xi V k → ℝ)
    (ζ : EuclideanSpace ℝ V) :
    bepLambda V k f ζ = MvPolynomial.eval (ζ : V → ℝ) (bepLambdaPoly V k f) := by
  classical
  rw [bepLambda_apply, bepLambdaPoly_eq_sum_wPoly, map_sum]
  exact Finset.sum_congr rfl fun η _ ↦ by rw [map_mul, MvPolynomial.eval_C, eval_wPoly, mul_comm]

/-- `bepLambda V k f` is continuous on `EuclideanSpace ℝ V`. -/
theorem continuous_bepLambda {V : Type*} [Fintype V] (k : ℕ) (f : Xi V k → ℝ) :
    Continuous (bepLambda V k f) := by
  convert continuous_eval_mvPolynomial (bepLambdaPoly V k f) using 1
  exact funext (bepLambda_eq_eval_bepLambdaPoly k f)

/-- `bepLambda V k f` is integrable under `dirichletMeasure α`. -/
theorem integrable_bepLambda_dirichletMeasure {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ)
    (f : Xi V k → ℝ) : Integrable (bepLambda V k f) (TauCeti.Probability.dirichletMeasure α) := by
  convert integrable_eval_mvPolynomial_dirichletMeasure α (bepLambdaPoly V k f) using 1
  exact funext (bepLambda_eq_eval_bepLambdaPoly k f)

/-- Evaluation of `bepLambda V k` on a constant function via the multinomial theorem. -/
theorem bepLambda_const {V : Type*} [Fintype V] (k : ℕ) (r : ℝ) (ζ : EuclideanSpace ℝ V) :
    bepLambda V k (fun _ ↦ r) ζ = r * (∑ x : V, ζ x) ^ k / (k.factorial : ℝ) := by
  classical
  rw [bepLambda_apply, Finset.sum_pow_eq_sum_piAntidiag]
  have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  let e : Xi V k ≃ {m : V → ℕ // m ∈ Finset.piAntidiag Finset.univ k} :=
    { toFun := fun η ↦ ⟨η, Finset.mem_piAntidiag.mpr ⟨η.sum_eq, fun _ _ ↦ Finset.mem_univ _⟩⟩
      invFun := fun m ↦ ⟨m.1, (Finset.mem_piAntidiag.mp m.2).1⟩
      left_inv := fun _ ↦ by ext x; rfl
      right_inv := fun _ ↦ by ext x; rfl }
  rw [show ∑ m ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ m : ℝ) * ∏ x : V, ζ x ^ m x =
      ∑ η : Xi V k, (Nat.multinomial Finset.univ (η : V → ℕ) : ℝ) * ∏ x : V, ζ x ^ (η x) by
    rw [← Finset.sum_coe_sort (Finset.piAntidiag Finset.univ k)]
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hspecR :
      (∏ x : V, ((η x).factorial : ℝ)) * (Nat.multinomial Finset.univ (η : V → ℕ) : ℝ) =
        (k.factorial : ℝ) := by
    have h := Nat.multinomial_spec Finset.univ (η : V → ℕ); rw [η.sum_coe_eq] at h
    exact_mod_cast h
  have hmult_ne : (Nat.multinomial Finset.univ (η : V → ℕ) : ℝ) ≠ 0 := fun h0 ↦
    hkfac (by rw [h0, mul_zero] at hspecR; exact hspecR.symm)
  have hprod_ne : (∏ x : V, ((η x).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.prod_div_distrib, div_eq_mul_inv, ← show
    (Nat.multinomial Finset.univ (η : V → ℕ) : ℝ) / (k.factorial : ℝ) =
      (∏ x : V, ((η x).factorial : ℝ))⁻¹ by rw [← hspecR]; field_simp]; ring

/-- On the hyperplane `∑ x, ζ x = 1`, `bepLambda V k (fun _ ↦ 1) ζ = (k!)⁻¹`. -/
theorem bepLambda_one_on_simplex {V : Type*} [Fintype V] (k : ℕ) {ζ : EuclideanSpace ℝ V}
    (hζ : ∑ x : V, ζ x = 1) : bepLambda V k (fun _ ↦ 1) ζ = (k.factorial : ℝ)⁻¹ := by
  rw [bepLambda_const, hζ, one_pow, mul_one, one_div]

private theorem pderiv_bepLambdaPoly_succ {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (f : Xi V (m + 1) → ℝ) (z : V) :
    MvPolynomial.pderiv z (bepLambdaPoly V (m + 1) f) =
      ∑ ξ : Xi V m, MvPolynomial.C (f (addSite ξ z)) * wPoly ξ := by
  rw [bepLambdaPoly_eq_sum_wPoly, map_sum, show ∑ η : Xi V (m + 1),
      MvPolynomial.pderiv z (MvPolynomial.C (f η) * wPoly η) =
      ∑ η ∈ Finset.univ.filter (fun η : Xi V (m + 1) ↦ 1 ≤ η z),
        MvPolynomial.C (f η) * MvPolynomial.pderiv z (wPoly η) by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [MvPolynomial.pderiv_C_mul]; by_cases hz : 1 ≤ η z
    · simp [hz]
    · simp [hz, pderiv_wPoly_of_zero η (show η z = 0 by omega)], sum_filter_one_le_eq_sum_addSite]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [pderiv_wPoly_of_one_le (addSite ξ z) (show 1 ≤ addSite ξ z z by simp), subSite_addSite]

/-- Poisson intertwining on polynomials:
`bepPolyOp c α (bepLambdaPoly V k f) = bepLambdaPoly V k (sipGen c α k f)`. -/
theorem bepPolyOp_bepLambdaPoly {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (α : V → ℝ) (k : ℕ) (f : Xi V k → ℝ) :
    bepPolyOp c α (bepLambdaPoly V k f) = bepLambdaPoly V k (sipGen c α k f) := by
  cases k with
  | zero =>
    have h0 : bepLambdaPoly V 0 f = MvPolynomial.C (f default) := by
      rw [bepLambdaPoly_eq_sum_wPoly,
        Finset.sum_eq_single (default : Xi V 0) (fun η _ hne ↦ (hne (Unique.eq_default η)).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim), wPoly_eq_prod,
        Finset.prod_eq_one fun x _ ↦ by simp [Nat.le_zero.mp ((default : Xi V 0).le_total x)],
        mul_one]
    rw [h0, bepPolyOp_C, show sipGen c α 0 f = 0 by ext η; exact sipGen_zero c α f η, map_zero]
  | succ m =>
    let P := bepLambdaPoly V (m + 1) f
    let T₁ (x y : V) := MvPolynomial.C (c x y) *
      ((-(MvPolynomial.C (α y) * MvPolynomial.X x - MvPolynomial.C (α x) * MvPolynomial.X y)) *
        (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P))
    let T₂ (x y : V) := MvPolynomial.C (c x y) * (MvPolynomial.X x * MvPolynomial.X y *
      (MvPolynomial.pderiv x (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P) -
        MvPolynomial.pderiv y (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P)))
    let A (x y : V) := MvPolynomial.C (c x y * α y) *
      (MvPolynomial.X x * (MvPolynomial.pderiv y P - MvPolynomial.pderiv x P))
    let B (x y : V) := MvPolynomial.C (c x y) * (MvPolynomial.X x * MvPolynomial.X y *
      MvPolynomial.pderiv y (MvPolynomial.pderiv y P - MvPolynomial.pderiv x P))
    have hsym1 : ∑ x : V, ∑ y : V, T₁ x y = (2 : ℝ) • ∑ x : V, ∑ y : V, A x y := by
      rw [show ∑ x : V, ∑ y : V, T₁ x y = (∑ x : V, ∑ y : V, A x y) +
          ∑ x : V, ∑ y : V, MvPolynomial.C (c x y * α x) *
            (MvPolynomial.X y * (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P)) by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [T₁, A]; simp only [map_mul]; ring,
        show (∑ x : V, ∑ y : V, MvPolynomial.C (c x y * α x) *
            (MvPolynomial.X y * (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P))) =
          ∑ x : V, ∑ y : V, A x y by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun y _ ↦ by dsimp only [A]; rw [hc y x], ← two_smul ℝ]
    have hsym2 : ∑ x : V, ∑ y : V, T₂ x y = (2 : ℝ) • ∑ x : V, ∑ y : V, B x y := by
      rw [show ∑ x : V, ∑ y : V, T₂ x y =
          (∑ x : V, ∑ y : V, MvPolynomial.C (c x y) * (MvPolynomial.X x * MvPolynomial.X y *
            MvPolynomial.pderiv x (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P))) +
          (∑ x : V, ∑ y : V, B x y) by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [T₂, B]; rw [mul_sub, mul_sub, sub_eq_add_neg]; congr 1
        rw [← mul_neg, ← mul_neg]; congr 1; simp [map_sub],
        show (∑ x : V, ∑ y : V, MvPolynomial.C (c x y) * (MvPolynomial.X x * MvPolynomial.X y *
            MvPolynomial.pderiv x (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P))) =
          ∑ x : V, ∑ y : V, B x y by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun y _ ↦ by
            dsimp only [B]; rw [hc y x, mul_comm (MvPolynomial.X y) (MvPolynomial.X x)],
        ← two_smul ℝ]
    have hdiff (x y : V) : MvPolynomial.pderiv y P - MvPolynomial.pderiv x P =
        ∑ ξ : Xi V m, MvPolynomial.C (f (addSite ξ y) - f (addSite ξ x)) * wPoly ξ := by
      rw [pderiv_bepLambdaPoly_succ, pderiv_bepLambdaPoly_succ, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ξ _ ↦ by rw [map_sub, sub_mul]
    have hmv (ξ : Xi V m) (x y : V) : addSite ξ y = moveParticle (addSite ξ x) x y := by
      simpa using addSite_subSite_eq_moveParticle (addSite ξ x) (show 1 ≤ addSite ξ x x by simp) y
    have hpart1 (x y : V) : A x y = ∑ η : Xi V (m + 1),
        MvPolynomial.C ((η x : ℝ) * c x y * α y * (f (moveParticle η x y) - f η)) * wPoly η := by
      have hsum1 := sum_addSite_mul_wPoly x (fun η ↦ c x y * α y * (f (moveParticle η x y) - f η))
      simp only [← mul_assoc] at hsum1
      dsimp only [A]; rw [hdiff x y, Finset.mul_sum, Finset.mul_sum, ← hsum1]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [show MvPolynomial.X x *
            (MvPolynomial.C (f (addSite ξ y) - f (addSite ξ x)) * wPoly ξ) =
          MvPolynomial.C (f (addSite ξ y) - f (addSite ξ x)) *
            (MvPolynomial.X x * wPoly ξ) by ring, X_mul_wPoly]
      simp only [hmv ξ x y, ← mul_assoc, ← map_mul]; congr 2; ring
    have hpart2 (x y : V) : B x y = ∑ η : Xi V (m + 1),
        MvPolynomial.C ((η x : ℝ) * c x y * (η y : ℝ) * (f (moveParticle η x y) - f η)) *
          wPoly η := by
      by_cases hxy : x = y
      · subst hxy; dsimp only [B]; simp
      · have hsum2 :=
          sum_addSite_mul_wPoly x (fun η ↦ c x y * (η y : ℝ) * (f (moveParticle η x y) - f η))
        simp only [← mul_assoc] at hsum2
        dsimp only [B]; rw [hdiff x y, map_sum, Finset.mul_sum, Finset.mul_sum, ← hsum2]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [MvPolynomial.pderiv_C_mul, show MvPolynomial.X x * MvPolynomial.X y *
              (MvPolynomial.C (f (addSite ξ y) - f (addSite ξ x)) *
                MvPolynomial.pderiv y (wPoly ξ)) =
            MvPolynomial.C (f (addSite ξ y) - f (addSite ξ x)) *
              (MvPolynomial.X x * (MvPolynomial.X y * MvPolynomial.pderiv y (wPoly ξ))) by ring,
          X_mul_pderiv_wPoly, show MvPolynomial.X x * (MvPolynomial.C (ξ y : ℝ) * wPoly ξ) =
            MvPolynomial.C (ξ y : ℝ) * (MvPolynomial.X x * wPoly ξ) by ring, X_mul_wPoly]
        simp only [addSite_of_ne ξ (Ne.symm hxy), hmv ξ x y, ← mul_assoc, ← map_mul]
        congr 2; ring
    have hT (x y : V) :
        MvPolynomial.C (c x y) *
          (-(MvPolynomial.C (α y) * MvPolynomial.X x - MvPolynomial.C (α x) * MvPolynomial.X y) *
              (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P) +
            MvPolynomial.X x * MvPolynomial.X y *
              (MvPolynomial.pderiv x (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P) -
                MvPolynomial.pderiv y (MvPolynomial.pderiv x P - MvPolynomial.pderiv y P))) =
          T₁ x y + T₂ x y := by dsimp only [T₁, T₂]; ring
    change bepPolyOp c α P = _; rw [bepPolyOp_apply]; simp_rw [hT, Finset.sum_add_distrib]
    rw [hsym1, hsym2, smul_add, smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num]
    simp only [one_smul]; simp_rw [hpart1, hpart2]
    rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm, bepLambdaPoly_eq_sum_wPoly]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    simp only [← add_mul, ← map_add, ← Finset.sum_mul, ← map_sum, sipGen_apply, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Poisson intertwining on functions:
`bepGen c α (bepLambda V k f) ζ = bepLambda V k (sipGen c α k f) ζ`. -/
theorem bepGen_bepLambda {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (α : V → ℝ) (k : ℕ) (f : Xi V k → ℝ)
    (ζ : EuclideanSpace ℝ V) :
    bepGen c α (bepLambda V k f) ζ = bepLambda V k (sipGen c α k f) ζ := by
  rw [show bepLambda V k f = fun η : EuclideanSpace ℝ V ↦
      MvPolynomial.eval (η : V → ℝ) (bepLambdaPoly V k f) from
    funext (bepLambda_eq_eval_bepLambdaPoly k f),
    bepGen_mvPolynomial_eval, bepPolyOp_bepLambdaPoly hc α k f, ← bepLambda_eq_eval_bepLambdaPoly]

private theorem eval_smul_of_isHomogeneous {V : Type*} {k : ℕ} {p : MvPolynomial V ℝ}
    (hp : p.IsHomogeneous k) (s : ℝ) (y : V → ℝ) :
    MvPolynomial.eval (s • y) p = s ^ k * MvPolynomial.eval y p := by
  rw [← p.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ x ∈ d.support, d x = k := by
    have hmem := hp (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply] at hmem; simpa [Finsupp.sum, smul_eq_mul, mul_one] using hmem
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]; ring

/-- Injectivity of `bepLambda V k` on `simplexSet V`: if `bepLambda V k f` and `bepLambda V k g`
agree on `simplexSet V`, then `f = g`. -/
theorem bepLambda_injOn_simplexSet {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
    {f g : Xi V k → ℝ} (h : ∀ ζ ∈ simplexSet V, bepLambda V k f ζ = bepLambda V k g ζ) :
    f = g := by
  suffices hzero : ∀ h0 : Xi V k → ℝ, (∀ ζ ∈ simplexSet V, bepLambda V k h0 ζ = 0) → h0 = 0 from
    sub_eq_zero.mp (hzero (f - g) fun ζ hζ ↦ by
      simp only [map_sub, Pi.sub_apply, h ζ hζ, sub_self])
  intro h0 hh0; let p := bepLambdaPoly V k h0
  have hp_eval_pos : ∀ x ∈ Set.pi Set.univ (fun _ : V ↦ Set.Ioi (0 : ℝ)),
      MvPolynomial.eval x p = 0 := by
    intro x hx; have hx_pos : ∀ i : V, 0 < x i := fun i ↦ hx i (Set.mem_univ i)
    let s : ℝ := ∑ i : V, x i
    have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hx_pos i) Finset.univ_nonempty
    let ζ : EuclideanSpace ℝ V := (EuclideanSpace.equiv V ℝ).symm (fun i ↦ s⁻¹ * x i)
    have hζ : ζ ∈ simplexSet V := (mem_simplexSet_iff ζ).mpr
      ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hx_pos i).le,
        by simp [ζ, s, ← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne']⟩
    rw [show x = s • (ζ : V → ℝ) by ext i; simp [ζ, mul_inv_cancel_left₀ hs_pos.ne'],
      eval_smul_of_isHomogeneous (bepLambdaPoly_isHomogeneous k h0),
      ← bepLambda_eq_eval_bepLambdaPoly, hh0 ζ hζ, mul_zero]
  have hp0 : p = 0 := MvPolynomial.funext_set (fun _ ↦ Set.Ioi (0 : ℝ))
    (fun _ ↦ Set.Ioi_infinite 0) fun x hx ↦ by simpa using hp_eval_pos x hx
  ext ξ; have hcoeff := congrArg (fun q : MvPolynomial V ℝ ↦ q.coeff (xiToFinsupp ξ)) hp0
  rw [AddMonoidAlgebra.coeff_zero] at hcoeff
  change (bepLambdaPoly V k h0).coeff (xiToFinsupp ξ) = 0 at hcoeff
  rw [coeff_bepLambdaPoly] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_right (Finset.prod_ne_zero_iff.mpr fun x _ ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- Single-step degree-raising map `(Xi V k → ℝ) →ₗ[ℝ] (Xi V (k + 1) → ℝ)` given by the
annihilation operator formula `g ↦ (η ↦ ∑ x, if 1 ≤ η x then η x * g (subSite η hx) else 0)`. -/
@[expose] def liftOne {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    (Xi V k → ℝ) →ₗ[ℝ] (Xi V (k + 1) → ℝ) where
  toFun g η := ∑ x : V, if hx : 1 ≤ η x then (η x : ℝ) * g (subSite η hx) else 0
  map_add' f g := by
    ext η; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  map_smul' r g := by
    ext η; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

/-- Definitional expansion of `liftOne`. -/
theorem liftOne_def {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    ⇑(liftOne (V := V) k) = fun g η ↦
      ∑ x : V, if hx : 1 ≤ η x then (η x : ℝ) * g (subSite η hx) else 0 := by rfl

/-- Pointwise evaluation formula for `liftOne`. -/
@[simp] theorem liftOne_apply {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (g : Xi V k → ℝ)
    (η : Xi V (k + 1)) :
    liftOne k g η = ∑ x : V, if hx : 1 ≤ η x then (η x : ℝ) * g (subSite η hx) else 0 := rfl

/-- Polynomial degree-raising identity for `liftOne`. -/
theorem bepLambdaPoly_liftOne {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (g : Xi V k → ℝ) :
    bepLambdaPoly V (k + 1) (liftOne k g) =
      (∑ x : V, MvPolynomial.X x) * bepLambdaPoly V k g := by
  rw [bepLambdaPoly_eq_sum_wPoly, bepLambdaPoly_eq_sum_wPoly, Finset.sum_mul]
  let H (x : V) (η : Xi V (k + 1)) : ℝ := if hx : 1 ≤ η x then g (subSite η hx) else 0
  have hterm (x : V) : MvPolynomial.X x * ∑ ξ : Xi V k, MvPolynomial.C (g ξ) * wPoly ξ =
      ∑ η : Xi V (k + 1), MvPolynomial.C ((η x : ℝ) * H x η) * wPoly η := by
    rw [Finset.mul_sum, ← sum_addSite_mul_wPoly x (H x)]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hH : H x (addSite ξ x) = g ξ := by
      simp only [H, addSite_self, subSite_addSite]; exact dite_eq_left_iff.mpr fun h ↦ by omega
    rw [show MvPolynomial.X x * (MvPolynomial.C (g ξ) * wPoly ξ) =
        MvPolynomial.C (g ξ) * (MvPolynomial.X x * wPoly ξ) by ring,
      X_mul_wPoly, hH, ← mul_assoc, ← map_mul, mul_comm (g ξ)]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1; rw [liftOne_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : 1 ≤ η x
  · simp [H, hx]
  · dsimp only [H]; split_ifs; simp [show η x = 0 by omega]

/-- Degree-raising identity for `bepLambda` under `liftOne`. -/
theorem bepLambda_liftOne {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (g : Xi V k → ℝ)
    (ζ : EuclideanSpace ℝ V) :
    bepLambda V (k + 1) (liftOne k g) ζ = (∑ x : V, ζ x) * bepLambda V k g ζ := by
  rw [bepLambda_eq_eval_bepLambdaPoly, bepLambdaPoly_liftOne, map_mul, map_sum]
  simp_rw [MvPolynomial.eval_X, ← bepLambda_eq_eval_bepLambdaPoly]

/-- Degree-raising identity for `bepLambda` with explicit annihilation-sum formula. -/
theorem bepLambda_raise_eq {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (g : Xi V k → ℝ)
    (g' : Xi V (k + 1) → ℝ)
    (hg' : ∀ η : Xi V (k + 1),
      g' η = ∑ x : V, if hx : 1 ≤ η x then (η x : ℝ) * g (subSite η hx) else 0)
    (ζ : EuclideanSpace ℝ V) :
    bepLambda V (k + 1) g' ζ = (∑ x : V, ζ x) * bepLambda V k g ζ := by
  rw [show g' = liftOne k g from funext hg', bepLambda_liftOne]

/-- Degree-raising identity for `bepLambda` directly on the lambda expression. -/
theorem bepLambda_sum_mul_eq {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (g : Xi V k → ℝ)
    (ζ : EuclideanSpace ℝ V) :
    bepLambda V (k + 1)
        (fun η ↦ ∑ x : V, if hx : 1 ≤ η x then (η x : ℝ) * g (subSite η hx) else 0) ζ =
      (∑ x : V, ζ x) * bepLambda V k g ζ :=
  bepLambda_liftOne k g ζ

private def liftBy {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ m : ℕ, {ℓ : ℕ} → (Xi V ℓ → ℝ) →ₗ[ℝ] (Xi V (ℓ + m) → ℝ)
  | 0, _ => LinearMap.id
  | m + 1, ℓ => (liftOne (ℓ + m)).comp (liftBy m)

private theorem bepLambda_liftBy_on_simplex {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) {ℓ : ℕ} (g : Xi V ℓ → ℝ) {ζ : EuclideanSpace ℝ V},
      ∑ x : V, ζ x = 1 → bepLambda V (ℓ + m) (liftBy m g) ζ = bepLambda V ℓ g ζ
  | 0, _, _, _, _ => rfl
  | m + 1, ℓ, g, ζ, hζ => by
    change bepLambda V ((ℓ + m) + 1) (liftOne (ℓ + m) (liftBy m g)) ζ = bepLambda V ℓ g ζ
    rw [bepLambda_liftOne, hζ, one_mul, bepLambda_liftBy_on_simplex m g hζ]

private theorem exists_bepLambda_eq_eval_on_simplex_of_isHomogeneous {V : Type*} [Fintype V]
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) {q : MvPolynomial V ℝ} (hq : q.IsHomogeneous ℓ) :
    ∃ G : Xi V k → ℝ, ∀ ζ : EuclideanSpace ℝ V, ∑ x : V, ζ x = 1 →
      MvPolynomial.eval (ζ : V → ℝ) q = bepLambda V k G ζ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓk
  let H : Xi V ℓ → ℝ := fun η ↦ q.coeff (xiToFinsupp η) * ∏ x : V, ((η x).factorial : ℝ)
  have hpoly : bepLambdaPoly V ℓ H = q := by
    ext d; by_cases hd : d.degree = ℓ
    · have hsum_d : ∑ x : V, d x = ℓ := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] at hd
        simp only [Finsupp.sum, smul_eq_mul, mul_one] at hd
        rw [← Finset.sum_subset (Finset.subset_univ d.support)]
        · exact hd
        · intro x _ hx; exact Finsupp.notMem_support_iff.mp hx
      let ηd : Xi V ℓ := ⟨d, hsum_d⟩
      have hξ_d : xiToFinsupp ηd = d := by ext x; rfl
      rw [← hξ_d, coeff_bepLambdaPoly]; simp only [H, hξ_d, mul_assoc]
      rw [← Finset.prod_mul_distrib, Finset.prod_eq_one
        fun x _ ↦ mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]
    · rw [(bepLambdaPoly_isHomogeneous ℓ H).coeff_eq_zero hd, hq.coeff_eq_zero hd]
  refine ⟨liftBy m H, fun ζ hζ ↦ ?_⟩
  rw [bepLambda_liftBy_on_simplex m H hζ, bepLambda_eq_eval_bepLambdaPoly, hpoly]

/-- Polynomial surjectivity on the simplex: every polynomial of total degree at most `k` agrees
on the unit-sum hyperplane `∑ x, ζ x = 1` with `bepLambda V k G` for some `G : Xi V k → ℝ`. -/
theorem exists_bepLambda_eq_eval_on_simplex_of_totalDegree_le {V : Type*} [Fintype V] {k : ℕ}
    {p : MvPolynomial V ℝ} (hp : p.totalDegree ≤ k) :
    ∃ G : Xi V k → ℝ, ∀ ζ : EuclideanSpace ℝ V, ∑ x : V, ζ x = 1 →
      MvPolynomial.eval (ζ : V → ℝ) p = bepLambda V k G ζ := by
  choose G hG using fun ℓ : {ℓ : ℕ // ℓ ∈ Finset.range (p.totalDegree + 1)} ↦
    exists_bepLambda_eq_eval_on_simplex_of_isHomogeneous
      ((Nat.le_of_lt_succ (Finset.mem_range.mp ℓ.2)).trans hp)
      (MvPolynomial.homogeneousComponent_isHomogeneous ℓ.1 p)
  refine ⟨∑ ℓ : {ℓ : ℕ // ℓ ∈ Finset.range (p.totalDegree + 1)}, G ℓ, fun ζ hζ ↦ ?_⟩
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  rw [map_sum, map_sum, Finset.sum_apply,
    ← Finset.sum_coe_sort (Finset.range (p.totalDegree + 1))]
  exact Finset.sum_congr rfl fun ℓ _ ↦ hG ℓ ζ hζ

end PoissonIntertwining

end Papers.arxiv_2303_16607

end
