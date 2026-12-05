module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Calculus.Gradient

/-!
# Spaces, Simplices, KL Divergence, and Partial Derivatives for `arXiv:2306.14235`

This module defines the canonical Euclidean spaces (`LowerSpace`, `BlockSpace`, `UpperSpace`,
`JointSpace`), product-of-simplices constraint sets backed by `Convexity.StdSimplex`, Shannon
negative entropy and KL divergence, uniform interior margin constants (`nuMin`, `klMaxBound`), and
partial derivatives (`gradH`, `gradY`, `hessianH`, `crossHessianYH`) with Hessian symmetry.
-/

public section

namespace Papers.arxiv_2306_14235

open scoped InnerProductSpace Matrix Topology

section Spaces

variable {ι : Type*} {β : ι → Type*} {α : Type*}

/-- Lower-level Euclidean space `ℝ^{d_ℓ}` indexed by population-route pairs `Σ i, β i`. -/
abbrev LowerSpace (ι : Type*) (β : ι → Type*) := EuclideanSpace ℝ (Σ i, β i)

/-- Per-population Euclidean space `ℝ^{d_ℓ^i}` for population `i`. -/
abbrev BlockSpace (β : ι → Type*) (i : ι) := EuclideanSpace ℝ (β i)

/-- Upper-level Euclidean space `ℝ^{d_u}` indexed by `α`. -/
abbrev UpperSpace (α : Type*) := EuclideanSpace ℝ α

/-- Joint Euclidean space `ℝ^{d_ℓ + d_u}` carrying the Euclidean `ℓ²` norm on `(h, y)`. -/
abbrev JointSpace (ι : Type*) (β : ι → Type*) (α : Type*) :=
  EuclideanSpace ℝ ((Σ i, β i) ⊕ α)

/-- Embeds `(h, y)` into `JointSpace ι β α` preserving the Euclidean `ℓ²` norm. -/
def joinZY (h : LowerSpace ι β) (y : UpperSpace α) : JointSpace ι β α :=
  WithLp.toLp 2 (Sum.elim h.ofLp y.ofLp)

theorem joinZY_def (h : LowerSpace ι β) (y : UpperSpace α) :
    joinZY h y = WithLp.toLp 2 (Sum.elim h.ofLp y.ofLp) := (rfl)

@[simp] theorem joinZY_apply_inl (h : LowerSpace ι β) (y : UpperSpace α) (p : Σ i, β i) :
    (joinZY h y).ofLp (.inl p) = h.ofLp p := (rfl)

@[simp] theorem joinZY_apply_inr (h : LowerSpace ι β) (y : UpperSpace α) (a : α) :
    (joinZY h y).ofLp (.inr a) = y.ofLp a := (rfl)

/-- Projects a joint vector `z` onto its lower-level component `h`. -/
def fstLower (z : JointSpace ι β α) : LowerSpace ι β :=
  WithLp.toLp 2 (fun p ↦ z.ofLp (.inl p))

theorem fstLower_def (z : JointSpace ι β α) :
    fstLower z = WithLp.toLp 2 (fun p ↦ z.ofLp (.inl p)) := (rfl)

@[simp] theorem fstLower_apply (z : JointSpace ι β α) (p : Σ i, β i) :
    (fstLower z).ofLp p = z.ofLp (.inl p) := (rfl)

/-- Projects a joint vector `z` onto its upper-level component `y`. -/
def sndUpper (z : JointSpace ι β α) : UpperSpace α :=
  WithLp.toLp 2 (fun a ↦ z.ofLp (.inr a))

theorem sndUpper_def (z : JointSpace ι β α) :
    sndUpper z = WithLp.toLp 2 (fun a ↦ z.ofLp (.inr a)) := (rfl)

@[simp] theorem sndUpper_apply (z : JointSpace ι β α) (a : α) :
    (sndUpper z).ofLp a = z.ofLp (.inr a) := (rfl)

@[simp] theorem fstLower_joinZY (h : LowerSpace ι β) (y : UpperSpace α) :
    fstLower (joinZY h y) = h := by ext p; rfl

@[simp] theorem sndUpper_joinZY (h : LowerSpace ι β) (y : UpperSpace α) :
    sndUpper (joinZY h y) = y := by ext a; rfl

@[simp] theorem joinZY_fstLower_sndUpper (z : JointSpace ι β α) :
    joinZY (fstLower z) (sndUpper z) = z := by
  ext x; cases x <;> rfl

theorem joinZY_add (h₁ h₂ : LowerSpace ι β) (y₁ y₂ : UpperSpace α) :
    joinZY (h₁ + h₂) (y₁ + y₂) = joinZY h₁ y₁ + joinZY h₂ y₂ := by
  ext x; cases x <;> rfl

theorem joinZY_sub (h₁ h₂ : LowerSpace ι β) (y₁ y₂ : UpperSpace α) :
    joinZY (h₁ - h₂) (y₁ - y₂) = joinZY h₁ y₁ - joinZY h₂ y₂ := by
  ext x; cases x <;> rfl

theorem joinZY_smul (c : ℝ) (h : LowerSpace ι β) (y : UpperSpace α) :
    joinZY (c • h) (c • y) = c • joinZY h y := by
  ext x; cases x <;> rfl

/-- Extracts the `i`-th population block `h_i` from `h : LowerSpace ι β`. -/
def blockVec (h : LowerSpace ι β) (i : ι) : BlockSpace β i :=
  WithLp.toLp 2 (fun j ↦ h.ofLp ⟨i, j⟩)

theorem blockVec_def (h : LowerSpace ι β) (i : ι) :
    blockVec h i = WithLp.toLp 2 (fun j ↦ h.ofLp ⟨i, j⟩) := (rfl)

@[simp] theorem blockVec_apply (h : LowerSpace ι β) (i : ι) (j : β i) :
    (blockVec h i).ofLp j = h.ofLp ⟨i, j⟩ := (rfl)

/-- Assembles per-population vectors into `LowerSpace ι β`. -/
def assembleBlocks (v : ∀ i, BlockSpace β i) : LowerSpace ι β :=
  WithLp.toLp 2 (fun p ↦ (v p.1).ofLp p.2)

theorem assembleBlocks_def (v : ∀ i, BlockSpace β i) :
    assembleBlocks v = WithLp.toLp 2 (fun p ↦ (v p.1).ofLp p.2) := (rfl)

@[simp] theorem blockVec_assembleBlocks (v : ∀ i, BlockSpace β i) (i : ι) :
    blockVec (assembleBlocks v) i = v i := by
  ext j; rfl

@[simp] theorem assembleBlocks_blockVec (h : LowerSpace ι β) :
    assembleBlocks (blockVec h) = h := by
  ext ⟨i, j⟩; rfl

/-- Continuous linear map embedding `LowerSpace ι β` into the left block of `JointSpace`. -/
def joinZYLeftCLM : LowerSpace ι β →L[ℝ] JointSpace ι β α where
  toFun h := joinZY h 0
  map_add' h₁ h₂ := by ext x; cases x <;> simp
  map_smul' c h := by ext x; cases x <;> simp
  cont := by
    refine (EuclideanSpace.equiv ((Σ i, β i) ⊕ α) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun x ↦ ?_
    cases x with
    | inl p => exact (PiLp.continuous_apply 2 _ p).comp continuous_id
    | inr _ => exact continuous_const

@[simp] theorem joinZYLeftCLM_apply (h : LowerSpace ι β) :
    joinZYLeftCLM (α := α) h = joinZY h 0 := (rfl)

/-- Continuous linear map embedding `UpperSpace α` into the right block of `JointSpace`. -/
def joinZYRightCLM : UpperSpace α →L[ℝ] JointSpace ι β α where
  toFun y := joinZY 0 y
  map_add' y₁ y₂ := by ext x; cases x <;> simp
  map_smul' c y := by ext x; cases x <;> simp
  cont := by
    refine (EuclideanSpace.equiv ((Σ i, β i) ⊕ α) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun x ↦ ?_
    cases x with
    | inl _ => exact continuous_const
    | inr a => exact (PiLp.continuous_apply 2 _ a).comp continuous_id

@[simp] theorem joinZYRightCLM_apply (y : UpperSpace α) :
    joinZYRightCLM (ι := ι) (β := β) y = joinZY 0 y := (rfl)

theorem joinZY_eq_add_clm (h : LowerSpace ι β) (y : UpperSpace α) :
    joinZY h y = joinZYLeftCLM h + joinZYRightCLM y := by
  ext x; cases x <;> simp

/-- Continuous linear projection from `JointSpace` onto `LowerSpace`. -/
def fstLowerCLM : JointSpace ι β α →L[ℝ] LowerSpace ι β where
  toFun := fstLower
  map_add' z₁ z₂ := by ext p; rfl
  map_smul' c z := by ext p; rfl
  cont := (EuclideanSpace.equiv (Σ i, β i) ℝ).symm.continuous.comp
    (continuous_pi fun p ↦ PiLp.continuous_apply 2 (fun _ : (Σ i, β i) ⊕ α ↦ ℝ) (.inl p))

@[simp] theorem fstLowerCLM_apply (z : JointSpace ι β α) : fstLowerCLM z = fstLower z := (rfl)

/-- Continuous linear projection from `JointSpace` onto `UpperSpace`. -/
def sndUpperCLM : JointSpace ι β α →L[ℝ] UpperSpace α where
  toFun := sndUpper
  map_add' z₁ z₂ := by ext a; rfl
  map_smul' c z := by ext a; rfl
  cont := (EuclideanSpace.equiv α ℝ).symm.continuous.comp
    (continuous_pi fun a ↦ PiLp.continuous_apply 2 (fun _ : (Σ i, β i) ⊕ α ↦ ℝ) (.inr a))

@[simp] theorem sndUpperCLM_apply (z : JointSpace ι β α) : sndUpperCLM z = sndUpper z := (rfl)

section FiniteSpaces

variable [Fintype ι] [∀ i, Fintype (β i)] [Fintype α]

theorem norm_sq_joinZY (h : LowerSpace ι β) (y : UpperSpace α) :
    ‖joinZY h y‖ ^ 2 = ‖h‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  simp [joinZY_apply_inl, joinZY_apply_inr]

theorem inner_joinZY (h₁ h₂ : LowerSpace ι β) (y₁ y₂ : UpperSpace α) :
    ⟪joinZY h₁ y₁, joinZY h₂ y₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    joinZY_apply_inl, joinZY_apply_inr]

theorem norm_fstLower_le (z : JointSpace ι β α) : ‖fstLower z‖ ≤ ‖z‖ := by
  have h : ‖fstLower z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← joinZY_fstLower_sndUpper z, norm_sq_joinZY]
    linarith [sq_nonneg ‖sndUpper z‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem norm_sndUpper_le (z : JointSpace ι β α) : ‖sndUpper z‖ ≤ ‖z‖ := by
  have h : ‖sndUpper z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← joinZY_fstLower_sndUpper z, norm_sq_joinZY]
    linarith [sq_nonneg ‖fstLower z‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end FiniteSpaces

theorem norm_sq_lowerSpace_eq_sum_blockVec [Fintype ι] [∀ i, Fintype (β i)]
    (h : LowerSpace ι β) :
    ‖h‖ ^ 2 = ∑ i, ‖blockVec h i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, blockVec_apply]

theorem inner_lowerSpace_eq_sum_blockVec [Fintype ι] [∀ i, Fintype (β i)]
    (h₁ h₂ : LowerSpace ι β) :
    ⟪h₁, h₂⟫_ℝ = ∑ i, ⟪blockVec h₁ i, blockVec h₂ i⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sigma,
    blockVec_apply]

end Spaces

section Simplices

variable {ι : Type*} {β : ι → Type*}

/-- Standard simplex `ℋ_i ⊂ ℝ^{d_ℓ^i}` backed by `Mathlib`'s `Convexity.StdSimplex`. -/
def simplexBlock (β : ι → Type*) (i : ι) : Set (BlockSpace β i) :=
  {p | (p.ofLp : β i → ℝ) ∈ Set.range (fun t : Convexity.StdSimplex ℝ (β i) ↦
    (t.weights : β i → ℝ))}

theorem simplexBlock_def (i : ι) :
    simplexBlock β i = {p | (p.ofLp : β i → ℝ) ∈ Set.range
      (fun t : Convexity.StdSimplex ℝ (β i) ↦ (t.weights : β i → ℝ))} := (rfl)

@[simp] theorem mem_simplexBlock_iff [∀ i, Fintype (β i)] {i : ι} {p : BlockSpace β i} :
    p ∈ simplexBlock β i ↔ (∀ j, 0 ≤ p.ofLp j) ∧ ∑ j, p.ofLp j = 1 := by
  rw [simplexBlock_def, Set.mem_ofPred_eq, Convexity.StdSimplex.range_toFun_comp_weights]
  simp [Set.mem_iInter]

/-- Product of simplices `ℋ = ℋ₁ × ⋯ × ℋ_N ⊂ ℝ^{d_ℓ}`. -/
def simplexProd (ι : Type*) (β : ι → Type*) : Set (LowerSpace ι β) :=
  {h | ∀ i, blockVec h i ∈ simplexBlock β i}

theorem simplexProd_def :
    simplexProd ι β = {h | ∀ i, blockVec h i ∈ simplexBlock β i} := (rfl)

@[simp] theorem mem_simplexProd_iff [∀ i, Fintype (β i)] {h : LowerSpace ι β} :
    h ∈ simplexProd ι β ↔ ∀ i, (∀ j, 0 ≤ h.ofLp ⟨i, j⟩) ∧ ∑ j, h.ofLp ⟨i, j⟩ = 1 := by
  simp [simplexProd_def]

/-- Relative interior of the product of simplices `int(ℋ) = {h ∈ ℋ | ∀ p, 0 < h_p}`. -/
def posSimplexProd (ι : Type*) (β : ι → Type*) : Set (LowerSpace ι β) :=
  {h ∈ simplexProd ι β | ∀ p, 0 < h.ofLp p}

theorem posSimplexProd_def :
    posSimplexProd ι β = {h ∈ simplexProd ι β | ∀ p, 0 < h.ofLp p} := (rfl)

@[simp] theorem mem_posSimplexProd_iff {h : LowerSpace ι β} :
    h ∈ posSimplexProd ι β ↔ h ∈ simplexProd ι β ∧ ∀ p, 0 < h.ofLp p := Iff.rfl

/-- Nonnegative orthant `ℝ_{≥ 0}^{d_ℓ}` in `LowerSpace ι β`. -/
def nonnegOrthant (ι : Type*) (β : ι → Type*) : Set (LowerSpace ι β) :=
  {h | ∀ p, 0 ≤ h.ofLp p}

theorem nonnegOrthant_def : nonnegOrthant ι β = {h | ∀ p, 0 ≤ h.ofLp p} := (rfl)

@[simp] theorem mem_nonnegOrthant_iff {h : LowerSpace ι β} :
    h ∈ nonnegOrthant ι β ↔ ∀ p, 0 ≤ h.ofLp p := Iff.rfl

/-- Shrunk simplex `ℋ̃(ν) = {h ∈ ℋ | ∀ p, ν ≤ h_p}` parameterized by lower bound `ν`. -/
def nuMinSimplexProd (ι : Type*) (β : ι → Type*) (ν : ℝ) : Set (LowerSpace ι β) :=
  {h ∈ simplexProd ι β | ∀ p, ν ≤ h.ofLp p}

theorem nuMinSimplexProd_def (ν : ℝ) :
    nuMinSimplexProd ι β ν = {h ∈ simplexProd ι β | ∀ p, ν ≤ h.ofLp p} := (rfl)

@[simp] theorem mem_nuMinSimplexProd_iff {ν : ℝ} {h : LowerSpace ι β} :
    h ∈ nuMinSimplexProd ι β ν ↔ h ∈ simplexProd ι β ∧ ∀ p, ν ≤ h.ofLp p := Iff.rfl

section TopologyAndConvexity

theorem simplexProd_subset_nonnegOrthant [∀ i, Finite (β i)] :
    simplexProd ι β ⊆ nonnegOrthant ι β := by
  let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  intro h hh ⟨i, j⟩
  exact ((mem_simplexProd_iff.mp hh) i).1 j

theorem posSimplexProd_subset_simplexProd :
    posSimplexProd ι β ⊆ simplexProd ι β := fun _ h ↦ h.1

theorem nuMinSimplexProd_subset_posSimplexProd {ν : ℝ} (hν : 0 < ν) :
    nuMinSimplexProd ι β ν ⊆ posSimplexProd ι β :=
  fun _ h ↦ ⟨h.1, fun p ↦ lt_of_lt_of_le hν (h.2 p)⟩

theorem nuMinSimplexProd_subset_simplexProd (ν : ℝ) :
    nuMinSimplexProd ι β ν ⊆ simplexProd ι β := fun _ h ↦ h.1

theorem convex_nonnegOrthant : Convex ℝ (nonnegOrthant ι β) := by
  intro x hx y hy a b ha hb _ p
  exact add_nonneg (mul_nonneg ha (hx p)) (mul_nonneg hb (hy p))

theorem convex_simplexProd [∀ i, Finite (β i)] : Convex ℝ (simplexProd ι β) := by
  let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  intro x hx y hy a b ha hb hab
  rw [mem_simplexProd_iff] at hx hy ⊢
  intro i
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha ((hx i).1 j)) (mul_nonneg hb ((hy i).1 j)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, (hx i).2, (hy i).2, mul_one, hab]

theorem convex_nuMinSimplexProd [∀ i, Finite (β i)] (ν : ℝ) :
    Convex ℝ (nuMinSimplexProd ι β ν) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_simplexProd hx.1 hy.1 ha hb hab, fun p ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc ν = a * ν + b * ν := by rw [← add_mul, hab, one_mul]
    _ ≤ a * x.ofLp p + b * y.ofLp p :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 p) ha)
          (mul_le_mul_of_nonneg_left (hy.2 p) hb)

theorem isClosed_simplexProd [∀ i, Finite (β i)] : IsClosed (simplexProd ι β) := by
  let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have h1 : IsClosed (⋂ i : ι, ⋂ j : β i, {h : LowerSpace ι β | 0 ≤ h.ofLp ⟨i, j⟩}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Σ i, β i ↦ ℝ) ⟨i, j⟩)
  have hsum (i : ι) : Continuous (fun h : LowerSpace ι β ↦ ∑ j : β i, h.ofLp ⟨i, j⟩) := by
    classical
    have hs : ∀ s : Finset (β i),
        Continuous (fun h : LowerSpace ι β ↦ ∑ j ∈ s, h.ofLp ⟨i, j⟩) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
          have hfun : (fun h : LowerSpace ι β ↦ ∑ j ∈ insert a s, h.ofLp ⟨i, j⟩) =
              fun h ↦ h.ofLp ⟨i, a⟩ + ∑ j ∈ s, h.ofLp ⟨i, j⟩ :=
            funext fun h ↦ Finset.sum_insert ha
          rw [hfun]
          exact (PiLp.continuous_apply 2 (fun _ : Σ i, β i ↦ ℝ) ⟨i, a⟩).add ih
    exact hs Finset.univ
  have h2 : IsClosed (⋂ i : ι, {h : LowerSpace ι β | ∑ j : β i, h.ofLp ⟨i, j⟩ = 1}) :=
    isClosed_iInter fun i ↦ isClosed_eq (hsum i) continuous_const
  convert h1.inter h2 using 1
  ext h
  simp only [mem_simplexProd_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun H ↦ ⟨fun i j ↦ (H i).1 j, fun i ↦ (H i).2⟩, fun H i ↦ ⟨H.1 i, H.2 i⟩⟩

theorem mem_simplexProd_norm_sq_le [Fintype ι] [∀ i, Fintype (β i)]
    (h : LowerSpace ι β) (hh : h ∈ simplexProd ι β) :
    ‖h‖ ^ 2 ≤ (Fintype.card ι : ℝ) := by
  rw [norm_sq_lowerSpace_eq_sum_blockVec]
  calc ∑ i, ‖blockVec h i‖ ^ 2
      ≤ ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        have hi := (mem_simplexProd_iff.mp hh) i
        have hle : ∀ j, ‖h.ofLp ⟨i, j⟩‖ ^ 2 ≤ h.ofLp ⟨i, j⟩ := fun j ↦ by
          have hj0 : 0 ≤ h.ofLp ⟨i, j⟩ := hi.1 j
          have hj1 : h.ofLp ⟨i, j⟩ ≤ 1 := by
            simpa [hi.2] using Finset.single_le_sum (fun j' _ ↦ hi.1 j') (Finset.mem_univ j)
          rw [Real.norm_of_nonneg hj0, sq]
          exact mul_le_of_le_one_left hj0 hj1
        calc ∑ j : β i, ‖(blockVec h i).ofLp j‖ ^ 2
            ≤ ∑ j : β i, h.ofLp ⟨i, j⟩ := Finset.sum_le_sum fun j _ ↦ by simpa using hle j
          _ = 1 := hi.2
    _ = (Fintype.card ι : ℝ) := by simp

theorem isCompact_simplexProd [Finite ι] [∀ i, Finite (β i)] :
    IsCompact (simplexProd ι β) := by
  have := Fintype.ofFinite ι
  let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  refine Metric.isCompact_of_isClosed_isBounded isClosed_simplexProd ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : LowerSpace ι β)]
  refine ⟨Real.sqrt (Fintype.card ι : ℝ), fun h hh ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    ((mem_simplexProd_norm_sq_le h hh).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _)).symm)

/-- Uniform barycenter on the product of simplices `ℋ`. -/
noncomputable def barycenterSimplexProd (ι : Type*) (β : ι → Type*) [∀ i, Fintype (β i)] :
    LowerSpace ι β :=
  WithLp.toLp 2 (fun p ↦ (Fintype.card (β p.1) : ℝ)⁻¹)

theorem barycenterSimplexProd_def [∀ i, Fintype (β i)] :
    barycenterSimplexProd ι β = WithLp.toLp 2 (fun p ↦ (Fintype.card (β p.1) : ℝ)⁻¹) := (rfl)

@[simp] theorem barycenterSimplexProd_apply [∀ i, Fintype (β i)] (p : Σ i, β i) :
    (barycenterSimplexProd ι β).ofLp p = (Fintype.card (β p.1) : ℝ)⁻¹ := (rfl)

theorem barycenterSimplexProd_mem_simplexProd [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] :
    barycenterSimplexProd ι β ∈ simplexProd ι β := by
  rw [mem_simplexProd_iff]
  intro i
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  have hpos : (Fintype.card (β i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ∑ j : β i, (barycenterSimplexProd ι β).ofLp ⟨i, j⟩
      = ∑ _j : β i, (Fintype.card (β i) : ℝ)⁻¹ := rfl
    _ = (Fintype.card (β i) : ℝ) * (Fintype.card (β i) : ℝ)⁻¹ := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := mul_inv_cancel₀ hpos

theorem simplexProd_nonempty [∀ i, Finite (β i)] [∀ i, Nonempty (β i)] :
    (simplexProd ι β).Nonempty := by
  let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  exact ⟨barycenterSimplexProd ι β, barycenterSimplexProd_mem_simplexProd⟩

end TopologyAndConvexity

end Simplices

section EntropyAndKL

variable {ι : Type*} {β : ι → Type*}

/-- Negative Shannon entropy on a single block `ψ_H(p) = ∑ j, (p_j ln(p_j) - p_j)`. -/
noncomputable def shannonNegEntropy {κ : Type*} [Fintype κ] (p : EuclideanSpace ℝ κ) : ℝ :=
  ∑ j, (p.ofLp j * Real.log (p.ofLp j) - p.ofLp j)

theorem shannonNegEntropy_def {κ : Type*} [Fintype κ] (p : EuclideanSpace ℝ κ) :
    shannonNegEntropy p = ∑ j, (p.ofLp j * Real.log (p.ofLp j) - p.ofLp j) := (rfl)

/-- Total negative Shannon entropy `ψ̄_H(h) = ∑ i, ψ_H(h_i)` on the product of simplices. -/
noncomputable def prodNegEntropy [Fintype ι] [∀ i, Fintype (β i)] (h : LowerSpace ι β) : ℝ :=
  ∑ i, shannonNegEntropy (blockVec h i)

theorem prodNegEntropy_def [Fintype ι] [∀ i, Fintype (β i)] (h : LowerSpace ι β) :
    prodNegEntropy h = ∑ i, shannonNegEntropy (blockVec h i) := (rfl)

theorem continuous_prodNegEntropy [Fintype ι] [∀ i, Fintype (β i)] :
    Continuous (prodNegEntropy (ι := ι) (β := β)) := by
  classical
  have hterm (p : Σ i, β i) :
      Continuous (fun h : LowerSpace ι β ↦
        h.ofLp p * Real.log (h.ofLp p) - h.ofLp p) := by
    have hcoord : Continuous (fun h : LowerSpace ι β ↦ h.ofLp p) :=
      PiLp.continuous_apply 2 (fun _ : Σ i, β i ↦ ℝ) p
    exact (Real.continuous_mul_log.comp hcoord).sub hcoord
  have heq : (prodNegEntropy (ι := ι) (β := β)) =
      fun h ↦ ∑ p : Σ i, β i, (h.ofLp p * Real.log (h.ofLp p) - h.ofLp p) := by
    ext h
    simp [prodNegEntropy_def, shannonNegEntropy_def, blockVec_apply, Fintype.sum_sigma]
  rw [heq]
  have hc : ∀ s : Finset (Σ i, β i),
      Continuous (fun h : LowerSpace ι β ↦
        ∑ p ∈ s, (h.ofLp p * Real.log (h.ofLp p) - h.ofLp p)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert p s hp hs =>
        have hfun : (fun h : LowerSpace ι β ↦
            ∑ q ∈ insert p s, (h.ofLp q * Real.log (h.ofLp q) - h.ofLp q)) =
            fun h ↦ (h.ofLp p * Real.log (h.ofLp p) - h.ofLp p) +
              ∑ q ∈ s, (h.ofLp q * Real.log (h.ofLp q) - h.ofLp q) :=
          funext fun h ↦ Finset.sum_insert hp
        rw [hfun]
        exact (hterm p).add hs
  exact hc Finset.univ

/-- Block KL divergence `D_KL(p, q) = ∑ j, (p_j ln(p_j / q_j) - (p_j - q_j))`. -/
noncomputable def klDivBlock {κ : Type*} [Fintype κ] (p q : EuclideanSpace ℝ κ) : ℝ :=
  ∑ j, (p.ofLp j * Real.log (p.ofLp j / q.ofLp j) - (p.ofLp j - q.ofLp j))

theorem klDivBlock_def {κ : Type*} [Fintype κ] (p q : EuclideanSpace ℝ κ) :
    klDivBlock p q =
      ∑ j, (p.ofLp j * Real.log (p.ofLp j / q.ofLp j) - (p.ofLp j - q.ofLp j)) := (rfl)

/-- Product KL divergence `D̄_KL(h, h') = ∑ i, D_KL(h_i, h'_i)`. -/
noncomputable def klDivProd [Fintype ι] [∀ i, Fintype (β i)] (h h' : LowerSpace ι β) : ℝ :=
  ∑ i, klDivBlock (blockVec h i) (blockVec h' i)

theorem klDivProd_def [Fintype ι] [∀ i, Fintype (β i)] (h h' : LowerSpace ι β) :
    klDivProd h h' = ∑ i, klDivBlock (blockVec h i) (blockVec h' i) := (rfl)

end EntropyAndKL

section Constants

variable (ι : Type*) (β : ι → Type*) [Fintype ι] [∀ i, Fintype (β i)]

/-- Maximum block dimension `d_ℓ^{max} = max_{i ∈ [N]} d_ℓ^i`. -/
def qMax : ℕ := Finset.univ.sup (fun i ↦ Fintype.card (β i))

theorem qMax_def : qMax ι β = Finset.univ.sup (fun i ↦ Fintype.card (β i)) := (rfl)

theorem card_le_qMax (i : ι) : Fintype.card (β i) ≤ qMax ι β :=
  Finset.le_sup (f := fun i ↦ Fintype.card (β i)) (Finset.mem_univ i)

theorem one_le_qMax [Nonempty ι] [∀ i, Nonempty (β i)] : 1 ≤ qMax ι β := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_trans Fintype.card_pos (card_le_qMax ι β i)

theorem qMax_pos [Nonempty ι] [∀ i, Nonempty (β i)] : 0 < (qMax ι β : ℝ) := by
  exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_qMax ι β)

/-- Uniform interior margin `ν^{min} = exp(-2 Ω_g / η) / d_ℓ^{max}` from Lemma 14. -/
noncomputable def nuMin (Ωg η : ℝ) : ℝ := Real.exp (-2 * Ωg / η) / (qMax ι β : ℝ)

theorem nuMin_def (Ωg η : ℝ) :
    nuMin ι β Ωg η = Real.exp (-2 * Ωg / η) / (qMax ι β : ℝ) := (rfl)

theorem nuMin_pos [Nonempty ι] [∀ i, Nonempty (β i)] {Ωg η : ℝ} : 0 < nuMin ι β Ωg η :=
  div_pos (Real.exp_pos _) (qMax_pos ι β)

theorem nuMin_le_one [Nonempty ι] [∀ i, Nonempty (β i)] {Ωg η : ℝ}
    (hΩ : 0 ≤ Ωg) (hη : 0 < η) : nuMin ι β Ωg η ≤ 1 := by
  rw [nuMin_def]
  refine div_le_one_of_le₀ ?_ (qMax_pos ι β).le
  have hexp : Real.exp (-2 * Ωg / η) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  have hq : (1 : ℝ) ≤ qMax ι β := by exact_mod_cast one_le_qMax ι β
  linarith

theorem nuMin_lt_one [Nonempty ι] [∀ i, Nonempty (β i)] {Ωg η : ℝ}
    (hΩ : 0 < Ωg) (hη : 0 < η) : nuMin ι β Ωg η < 1 := by
  rw [nuMin_def, div_lt_one (qMax_pos ι β)]
  have hexp : Real.exp (-2 * Ωg / η) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hη)
  have hq : (1 : ℝ) ≤ qMax ι β := by exact_mod_cast one_le_qMax ι β
  linarith

/-- Shrunk simplex `ℋ̃ = {h ∈ ℋ | ∀ p, ν^{min} ≤ h_p}` for problem constants `(Ωg, η)`. -/
noncomputable def interiorSimplexProd (Ωg η : ℝ) : Set (LowerSpace ι β) :=
  nuMinSimplexProd ι β (nuMin ι β Ωg η)

theorem interiorSimplexProd_def (Ωg η : ℝ) :
    interiorSimplexProd ι β Ωg η = nuMinSimplexProd ι β (nuMin ι β Ωg η) := (rfl)

theorem barycenterSimplexProd_mem_interiorSimplexProd [∀ i, Nonempty (β i)]
    {Ωg η : ℝ} (hΩ : 0 ≤ Ωg) (hη : 0 < η) :
    barycenterSimplexProd ι β ∈ interiorSimplexProd ι β Ωg η := by
  refine ⟨barycenterSimplexProd_mem_simplexProd, fun ⟨i, j⟩ ↦ ?_⟩
  rw [barycenterSimplexProd_apply, nuMin_def]
  have hq : (Fintype.card (β i) : ℝ) ≤ qMax ι β := by exact_mod_cast card_le_qMax ι β i
  have hcard : (0 : ℝ) < Fintype.card (β i) := Nat.cast_pos.mpr Fintype.card_pos
  have hqpos : (0 : ℝ) < qMax ι β := lt_of_lt_of_le hcard hq
  have hexp : Real.exp (-2 * Ωg / η) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  calc Real.exp (-2 * Ωg / η) / (qMax ι β : ℝ)
      ≤ 1 / (qMax ι β : ℝ) := div_le_div_of_nonneg_right hexp hqpos.le
    _ ≤ (Fintype.card (β i) : ℝ)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hcard hq

/-- Global upper bound `D̄_KL^{max} = N ln(1/ν^{min}) + ν^{min} ∑_i d_ℓ^i ln(1/d_ℓ^i)`. -/
noncomputable def klMaxBound (Ωg η : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * Real.log (1 / nuMin ι β Ωg η) +
    nuMin ι β Ωg η * ∑ i, (Fintype.card (β i) : ℝ) * Real.log (1 / (Fintype.card (β i) : ℝ))

theorem klMaxBound_def (Ωg η : ℝ) :
    klMaxBound ι β Ωg η =
      (Fintype.card ι : ℝ) * Real.log (1 / nuMin ι β Ωg η) +
        nuMin ι β Ωg η *
          ∑ i, (Fintype.card (β i) : ℝ) * Real.log (1 / (Fintype.card (β i) : ℝ)) := (rfl)

end Constants

section CalculusHelpers

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [∀ i, Fintype (β i)] [Fintype α]

/-- Partial gradient `∇_h φ(h, y)` with respect to the lower-level variable `h`. -/
noncomputable def gradH (φ : JointSpace ι β α → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace α) : LowerSpace ι β :=
  fstLower (gradient φ (joinZY h y))

theorem gradH_def (φ : JointSpace ι β α → ℝ) (h : LowerSpace ι β) (y : UpperSpace α) :
    gradH φ h y = fstLower (gradient φ (joinZY h y)) := (rfl)

/-- Partial gradient `∇_y φ(h, y)` with respect to the upper-level variable `y`. -/
noncomputable def gradY (φ : JointSpace ι β α → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace α) : UpperSpace α :=
  sndUpper (gradient φ (joinZY h y))

theorem gradY_def (φ : JointSpace ι β α → ℝ) (h : LowerSpace ι β) (y : UpperSpace α) :
    gradY φ h y = sndUpper (gradient φ (joinZY h y)) := (rfl)

theorem gradient_joinZY_eq (φ : JointSpace ι β α → ℝ) (h : LowerSpace ι β) (y : UpperSpace α) :
    gradient φ (joinZY h y) = joinZY (gradH φ h y) (gradY φ h y) := by
  rw [gradH_def, gradY_def, joinZY_fstLower_sndUpper]

theorem gradH_eq_gradient (φ : JointSpace ι β α → ℝ)
    {h : LowerSpace ι β} {y : UpperSpace α} (hd : DifferentiableAt ℝ φ (joinZY h y)) :
    gradH φ h y = gradient (fun h' ↦ φ (joinZY h' y)) h := by
  have hc : HasGradientAt (fun h' ↦ φ (joinZY h' y)) (gradH φ h y) h := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun h' ↦ joinZY h' y) (joinZYLeftCLM (ι := ι) (β := β) (α := α)) h := by
      have heq : (fun h' ↦ joinZY h' y) =
          fun h' ↦ joinZYLeftCLM (ι := ι) (β := β) (α := α) h' + joinZYRightCLM y :=
        funext fun h' ↦ joinZY_eq_add_clm h' y
      rw [heq]
      exact (joinZYLeftCLM (ι := ι) (β := β) (α := α)).hasFDerivAt.add_const (joinZYRightCLM y)
    have hcomp := hd.hasFDerivAt.comp h h1
    refine hcomp.congr_fderiv ?_
    ext v
    have hg : fderiv ℝ φ (joinZY h y) (joinZY v 0) =
        ⟪gradient φ (joinZY h y), joinZY v 0⟫_ℝ :=
      (inner_gradient_left (f := φ) (x := joinZY h y) (y := joinZY v 0)).symm
    simp only [ContinuousLinearMap.comp_apply, joinZYLeftCLM_apply]
    rw [hg, gradient_joinZY_eq, inner_joinZY, inner_zero_right, add_zero,
      InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := LowerSpace ι β), real_inner_comm]
  exact hc.gradient.symm

theorem gradY_eq_gradient (φ : JointSpace ι β α → ℝ)
    {h : LowerSpace ι β} {y : UpperSpace α} (hd : DifferentiableAt ℝ φ (joinZY h y)) :
    gradY φ h y = gradient (fun y' ↦ φ (joinZY h y')) y := by
  have hc : HasGradientAt (fun y' ↦ φ (joinZY h y')) (gradY φ h y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y' ↦ joinZY h y') (joinZYRightCLM (ι := ι) (β := β) (α := α)) y := by
      have heq : (fun y' ↦ joinZY h y') =
          fun y' ↦ joinZYLeftCLM h + joinZYRightCLM (ι := ι) (β := β) (α := α) y' :=
        funext fun y' ↦ joinZY_eq_add_clm h y'
      rw [heq]
      exact (joinZYRightCLM (ι := ι) (β := β) (α := α)).hasFDerivAt.const_add (joinZYLeftCLM h)
    have hcomp := hd.hasFDerivAt.comp y h1
    refine hcomp.congr_fderiv ?_
    ext w
    have hg : fderiv ℝ φ (joinZY h y) (joinZY 0 w) =
        ⟪gradient φ (joinZY h y), joinZY 0 w⟫_ℝ :=
      (inner_gradient_left (f := φ) (x := joinZY h y) (y := joinZY 0 w)).symm
    simp only [ContinuousLinearMap.comp_apply, joinZYRightCLM_apply]
    rw [hg, gradient_joinZY_eq, inner_joinZY, inner_zero_right, zero_add,
      InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := UpperSpace α), real_inner_comm]
  exact hc.gradient.symm

section Hessians

/-- Lower-level Hessian matrix `∇²_h φ(h, y) ∈ ℝ^{d_ℓ × d_ℓ}`. -/
noncomputable def hessianH [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (φ : JointSpace ι β α → ℝ) (h : LowerSpace ι β) (y : UpperSpace α) :
    Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  Matrix.of fun p q ↦ (fderiv ℝ (fun h' ↦ gradH φ h' y) h (EuclideanSpace.single q 1)).ofLp p

theorem hessianH_def [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (φ : JointSpace ι β α → ℝ) (h : LowerSpace ι β) (y : UpperSpace α) :
    hessianH φ h y = Matrix.of fun p q ↦
      (fderiv ℝ (fun h' ↦ gradH φ h' y) h (EuclideanSpace.single q 1)).ofLp p := (rfl)

@[simp] theorem hessianH_apply [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (φ : JointSpace ι β α → ℝ) (h : LowerSpace ι β) (y : UpperSpace α) (p q : Σ i, β i) :
    hessianH φ h y p q =
      (fderiv ℝ (fun h' ↦ gradH φ h' y) h (EuclideanSpace.single q 1)).ofLp p := (rfl)

theorem hessianH_toEuclideanLin [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (φ : JointSpace ι β α → ℝ) (h : LowerSpace ι β) (y : UpperSpace α) :
    (hessianH φ h y).toEuclideanLin =
      (fderiv ℝ (fun h' ↦ gradH φ h' y) h).toLinearMap := by
  ext v p
  have hv : v = ∑ q : Σ i, β i, v.ofLp q • EuclideanSpace.single q (1 : ℝ) := by
    ext r; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [ContinuousLinearMap.coe_coe, map_sum, map_smul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hessianH_apply, mul_comm]

/-- Cross-Hessian matrix `∇_y ∇_h φ(h, y) ∈ ℝ^{d_ℓ × d_u}` (Jacobian of `y ↦ ∇_h φ(h, y)`). -/
noncomputable def crossHessianYH [DecidableEq α] (φ : JointSpace ι β α → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace α) : Matrix (Σ i, β i) α ℝ :=
  Matrix.of fun p a ↦ (fderiv ℝ (fun y' ↦ gradH φ h y') y (EuclideanSpace.single a 1)).ofLp p

theorem crossHessianYH_def [DecidableEq α] (φ : JointSpace ι β α → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace α) :
    crossHessianYH φ h y = Matrix.of fun p a ↦
      (fderiv ℝ (fun y' ↦ gradH φ h y') y (EuclideanSpace.single a 1)).ofLp p := (rfl)

@[simp] theorem crossHessianYH_apply [DecidableEq α] (φ : JointSpace ι β α → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace α) (p : Σ i, β i) (a : α) :
    crossHessianYH φ h y p a =
      (fderiv ℝ (fun y' ↦ gradH φ h y') y (EuclideanSpace.single a 1)).ofLp p := (rfl)

theorem crossHessianYH_toEuclideanLin [DecidableEq α] (φ : JointSpace ι β α → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace α) :
    (crossHessianYH φ h y).toEuclideanLin =
      (fderiv ℝ (fun y' ↦ gradH φ h y') y).toLinearMap := by
  ext v p
  have hv : v = ∑ a : α, v.ofLp a • EuclideanSpace.single a (1 : ℝ) := by
    ext b; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [ContinuousLinearMap.coe_coe, map_sum, map_smul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [crossHessianYH_apply, mul_comm]

theorem hessianH_isSymm [DecidableEq ι] [∀ i, DecidableEq (β i)] (φ : JointSpace ι β α → ℝ)
    {h : LowerSpace ι β} {y : UpperSpace α} (hφ : ContDiffAt ℝ 2 φ (joinZY h y)) :
    (hessianH φ h y).IsSymm := by
  let ψ : LowerSpace ι β → ℝ := fun h' ↦ φ (joinZY h' y)
  have hψ : ContDiffAt ℝ 2 ψ h := by
    have hin : ContDiffAt ℝ 2 (fun h' ↦ joinZYLeftCLM h' + joinZYRightCLM y) h :=
      (joinZYLeftCLM (ι := ι) (β := β) (α := α)).contDiff.contDiffAt.add contDiffAt_const
    have hcomp : ContDiffAt ℝ 2 (φ ∘ fun h' ↦ joinZYLeftCLM h' + joinZYRightCLM y) h := by
      have hφ' : ContDiffAt ℝ 2 φ (joinZYLeftCLM h + joinZYRightCLM y) := by
        rw [← joinZY_eq_add_clm]; exact hφ
      exact hφ'.comp h hin
    have hfun : ψ = φ ∘ fun h' ↦ joinZYLeftCLM h' + joinZYRightCLM y :=
      funext fun h' ↦ by dsimp [ψ]; rw [joinZY_eq_add_clm]
    rw [hfun]; exact hcomp
  have hsymm : IsSymmSndFDerivAt ℝ ψ h := hψ.isSymmSndFDerivAt (by simp)
  have hdiff : ∀ᶠ h' in 𝓝 h, DifferentiableAt ℝ φ (joinZY h' y) := by
    have hcont : Continuous (fun h' : LowerSpace ι β ↦ joinZY h' y) := by
      have : (fun h' : LowerSpace ι β ↦ joinZY h' y) =
          fun h' ↦ joinZYLeftCLM h' + joinZYRightCLM y := funext fun h' ↦ joinZY_eq_add_clm h' y
      rw [this]; exact joinZYLeftCLM.continuous.add continuous_const
    exact (hφ.eventually (by simp)).filter_mono hcont.continuousAt
      |>.mono fun h' hh' ↦ hh'.differentiableAt (by simp)
  have hgrad_eq : (fun h' ↦ gradH φ h' y) =ᶠ[𝓝 h] gradient ψ :=
    hdiff.mono fun h' hh' ↦ gradH_eq_gradient φ hh'
  have hfderiv_eq : fderiv ℝ (fun h' ↦ gradH φ h' y) h = fderiv ℝ (gradient ψ) h :=
    hgrad_eq.fderiv_eq
  ext p q
  simp only [Matrix.transpose_apply, hessianH_apply, hfderiv_eq]
  have hinner (u v : LowerSpace ι β) :
      ⟪fderiv ℝ (gradient ψ) h u, v⟫_ℝ = fderiv ℝ (fderiv ℝ ψ) h u v := by
    let L : LowerSpace ι β →L[ℝ] StrongDual ℝ (LowerSpace ι β) :=
      (InnerProductSpace.toDual ℝ (LowerSpace ι β)).toContinuousLinearMap
    have h1 : fderiv ℝ ψ = L ∘ gradient ψ :=
      funext fun x ↦ (toDual_gradient (𝕜 := ℝ) (F := LowerSpace ι β)).symm
    have hdiffG : DifferentiableAt ℝ (gradient ψ) h :=
      (hψ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hL : fderiv ℝ (fderiv ℝ ψ) h = L.comp (fderiv ℝ (gradient ψ) h) := by
      rw [h1]
      exact (L.hasFDerivAt.comp h hdiffG.hasFDerivAt).fderiv
    rw [hL, ContinuousLinearMap.comp_apply]
    change ⟪(fderiv ℝ (gradient ψ) h) u, v⟫_ℝ =
      (InnerProductSpace.toDual ℝ (LowerSpace ι β) ((fderiv ℝ (gradient ψ) h) u)) v
    exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := LowerSpace ι β)).symm
  have hinner_symm (u v : LowerSpace ι β) :
      ⟪fderiv ℝ (gradient ψ) h u, v⟫_ℝ = ⟪fderiv ℝ (gradient ψ) h v, u⟫_ℝ := by
    rw [hinner u v, hinner v u]
    exact hsymm.eq u v
  have hp : (fderiv ℝ (gradient ψ) h (EuclideanSpace.single q 1)).ofLp p =
      ⟪fderiv ℝ (gradient ψ) h (EuclideanSpace.single q 1), EuclideanSpace.single p 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  have hq : (fderiv ℝ (gradient ψ) h (EuclideanSpace.single p 1)).ofLp q =
      ⟪fderiv ℝ (gradient ψ) h (EuclideanSpace.single p 1), EuclideanSpace.single q 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hp, hq, hinner_symm]

end Hessians

end CalculusHelpers

end Papers.arxiv_2306_14235
