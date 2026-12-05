module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam M Tahir, "On the mixed monotonicity of
   polynomial functions", arXiv:2312.15517v2, https://arxiv.org/abs/2312.15517. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2312_15517.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Symmetric Matrix Decomposition and Mixed Monotonicity Preliminaries

This module formalizes Section II.C and Section III of Adam M. Tahir,
"On the mixed monotonicity of polynomial functions" (`arXiv:2312.15517v2`, `autosam.tex`):

- **Lemma 1** (`exists_posSemidef_sub_of_isSymm`): Every symmetric real matrix `A` decomposes as
  `A = U - V` with `U, V ⪰ 0`, proved via the spectral decomposition `A = ∑ λᵢ uᵢ uᵢᵀ`.
- **Remark 1** (`posSemidef_sub_add_right`, `not_unique_posSemidef_sub`): Non-uniqueness of the
  positive semidefinite difference decomposition by shifting both factors by any `R ⪰ 0`.
- **Bounding property, `\label{e:boundingproperty}`** (`IsMixedMonotoneDecomp.bounding`):
  `g x_lo x_hi ≤ f x = g x x ≤ g x_hi x_lo` for `x_lo ≤ x ≤ x_hi`.
- **Tight decomposition function, `\label{e:tight}`** (`tightDecomp`,
  `isMixedMonotoneDecomp_tightDecomp`, `tightDecomp_tight`): Construction and optimality of
  `opt_ξ^{(x, y)} f(ξ)` for continuous univariate functions.
- **Proposition 1** (`isMixedMonotoneDecomp_of_deriv_abs_le`): Jacobian-bound decomposition
  `g(x, y) = f(x) + L(x - y)` on convex domains `X ⊆ ℝ`.
-/

namespace Papers.arxiv_2312_15517

open Matrix Set

public section

/-! ### Section II.C: Lemma 1 and Remark 1 -/

/-- Lemma 1: Every symmetric real matrix `A` can be decomposed as `A = U - V`
where `U` and `V` are positive semidefinite.
Proved via the spectral decomposition `A = E * diag(λ) * Eᵀ` by taking
`U = E * diag(max(λ, 0)) * Eᵀ` and `V = E * diag(-min(λ, 0)) * Eᵀ`. -/
theorem exists_posSemidef_sub_of_isSymm {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∃ U V : Matrix n n ℝ, U.PosSemidef ∧ V.PosSemidef ∧ A = U - V := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  let E : Matrix n n ℝ := hH.eigenvectorUnitary
  let dPos : n → ℝ := fun i => max (hH.eigenvalues i) 0
  let dNeg : n → ℝ := fun i => -min (hH.eigenvalues i) 0
  let U : Matrix n n ℝ := E * diagonal dPos * Eᴴ
  let V : Matrix n n ℝ := E * diagonal dNeg * Eᴴ
  refine ⟨U, V, ?_, ?_, ?_⟩
  · exact (posSemidef_diagonal_iff.mpr fun i => le_max_right _ _).mul_mul_conjTranspose_same E
  · exact (posSemidef_diagonal_iff.mpr fun i =>
      neg_nonneg.mpr (min_le_right _ _)).mul_mul_conjTranspose_same E
  · have hspec : A = E * diagonal hH.eigenvalues * Eᴴ := by
      have hs := hH.spectral_theorem
      simpa [E, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
    have hdiag : diagonal hH.eigenvalues = diagonal dPos - diagonal dNeg := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, diagonal_apply_eq, dPos, dNeg]
        linarith [max_add_min (hH.eigenvalues i) 0]
      · simp [diagonal_apply_ne _ hij]
    rw [hspec, hdiag]
    simp only [U, V, Matrix.mul_sub, Matrix.sub_mul]

/-- Remark 1: If `A = U - V` with `U, V ⪰ 0`, then for any `R ⪰ 0`,
`U + R` and `V + R` are positive semidefinite and `A = (U + R) - (V + R)`. -/
theorem posSemidef_sub_add_right {n : Type*}
    {A U V R : Matrix n n ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hR : R.PosSemidef) (hA : A = U - V) :
    (U + R).PosSemidef ∧ (V + R).PosSemidef ∧ A = (U + R) - (V + R) := by
  refine ⟨hU.add hR, hV.add hR, ?_⟩
  rw [hA]
  abel

/-- Remark 1 (non-uniqueness): For any nonempty finite index type `n` and symmetric `A`, there exist
two distinct positive semidefinite decompositions `A = U₁ - V₁ = U₂ - V₂`. -/
theorem not_unique_posSemidef_sub {n : Type*} [Finite n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∃ U₁ V₁ U₂ V₂ : Matrix n n ℝ,
      U₁.PosSemidef ∧ V₁.PosSemidef ∧ A = U₁ - V₁ ∧
      U₂.PosSemidef ∧ V₂.PosSemidef ∧ A = U₂ - V₂ ∧
      (U₁, V₁) ≠ (U₂, V₂) := by
  classical
  obtain ⟨U, V, hU, hV, hEq⟩ := exists_posSemidef_sub_of_isSymm hA
  have h1 : (1 : Matrix n n ℝ).PosSemidef := Matrix.PosSemidef.one
  obtain ⟨hU2, hV2, hEq2⟩ := posSemidef_sub_add_right hU hV h1 hEq
  refine ⟨U, V, U + 1, V + 1, hU, hV, hEq, hU2, hV2, hEq2, ?_⟩
  intro hpair
  have hUeq : U = U + 1 := congrArg Prod.fst hpair
  have i0 : n := Classical.arbitrary n
  have hentry := congrArg (fun M : Matrix n n ℝ => M i0 i0) hUeq
  simp only [Matrix.add_apply, Matrix.one_apply_eq] at hentry
  linarith

/-! ### Section III: Bounding Property, Tight Decomposition Function, and Proposition 1 -/

/-- Equation (2): If `g` is a mixed monotone decomposition function
for `f` on `X`, then `g x_lo x_hi ≤ f x = g x x ≤ g x_hi x_lo` whenever `x_lo ≤ x ≤ x_hi` in `X`. -/
theorem IsMixedMonotoneDecomp.bounding {α β : Type*} [Preorder α] [Preorder β]
    {X : Set α} {f : α → β} {g : α → α → β}
    (hg : IsMixedMonotoneDecomp X f g)
    {x_lo x x_hi : α} (hlo : x_lo ∈ X) (hx : x ∈ X) (hhi : x_hi ∈ X)
    (h1 : x_lo ≤ x) (h2 : x ≤ x_hi) :
    g x_lo x_hi ≤ f x ∧ f x = g x x ∧ f x ≤ g x_hi x_lo := by
  rw [isMixedMonotoneDecomp_iff] at hg
  rcases hg with ⟨hdiag, hinc, hdec⟩
  have hfx : f x = g x x := (hdiag x hx).symm
  refine ⟨?_, hfx, ?_⟩
  · calc g x_lo x_hi ≤ g x x_hi := hinc x hx x_lo hlo x_hi hhi h1
      _ ≤ g x x := hdec x hx x_hi hhi x hx h2
      _ = f x := hdiag x hx
  · calc f x = g x x := hfx
      _ ≤ g x_hi x := hinc x_hi hhi x hx x hx h2
      _ ≤ g x_hi x_lo := hdec x_hi hhi x hx x_lo hlo h1

/-- Equation (3): The tight mixed monotone decomposition function
`opt_ξ^{(x, y)} f(ξ)` equal to `inf_{ξ ∈ [x, y]} f(ξ)` when `x ≤ y` and
`sup_{ξ ∈ [y, x]} f(ξ)` when `x > y`. -/
noncomputable def tightDecomp (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x ≤ y then sInf (f '' Icc x y) else sSup (f '' Icc y x)

theorem tightDecomp_def (f : ℝ → ℝ) (x y : ℝ) :
    tightDecomp f x y = if x ≤ y then sInf (f '' Icc x y) else sSup (f '' Icc y x) := by rfl

private lemma continuous_bddBelow_image_Icc {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    BddBelow (f '' Icc a b) :=
  (isCompact_Icc.image hf).bddBelow

private lemma continuous_bddAbove_image_Icc {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    BddAbove (f '' Icc a b) :=
  (isCompact_Icc.image hf).bddAbove

/-- For any continuous `f : ℝ → ℝ`, `tightDecomp f` is a mixed monotone decomposition function
for `f` on `ℝ`. -/
theorem isMixedMonotoneDecomp_tightDecomp {f : ℝ → ℝ} (hf : Continuous f) :
    IsMixedMonotoneDecomp (Set.univ : Set ℝ) f (tightDecomp f) := by
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    simp [tightDecomp, Icc_self]
  · intro x₁ _ x₂ _ y _ hx
    rw [tightDecomp, tightDecomp]
    split_ifs with h1 h2 h3
    · exact csInf_le_csInf (continuous_bddBelow_image_Icc hf x₂ y)
        (Nonempty.image f (nonempty_Icc.mpr h2)) (image_mono (Icc_subset_Icc_left hx))
    · have hyx₁ : y ≤ x₁ := le_of_not_ge h2
      calc sInf (f '' Icc x₂ y)
          ≤ f y := csInf_le (continuous_bddBelow_image_Icc hf x₂ y)
            ⟨y, ⟨h1, le_rfl⟩, rfl⟩
        _ ≤ sSup (f '' Icc y x₁) := le_csSup (continuous_bddAbove_image_Icc hf y x₁)
            ⟨y, ⟨le_rfl, hyx₁⟩, rfl⟩
    · exfalso
      exact h1 (le_trans hx h3)
    · have hyx₂ : y ≤ x₂ := le_of_not_ge h1
      exact csSup_le_csSup (continuous_bddAbove_image_Icc hf y x₁)
        (Nonempty.image f (nonempty_Icc.mpr hyx₂)) (image_mono (Icc_subset_Icc_right hx))
  · intro x _ y₁ _ y₂ _ hy
    rw [tightDecomp, tightDecomp]
    split_ifs with h1 h2 h3
    · exact csInf_le_csInf (continuous_bddBelow_image_Icc hf x y₁)
        (Nonempty.image f (nonempty_Icc.mpr h2)) (image_mono (Icc_subset_Icc_right hy))
    · have hy₂x : y₂ ≤ x := le_of_not_ge h2
      calc sInf (f '' Icc x y₁)
          ≤ f x := csInf_le (continuous_bddBelow_image_Icc hf x y₁)
            ⟨x, ⟨le_rfl, h1⟩, rfl⟩
        _ ≤ sSup (f '' Icc y₂ x) := le_csSup (continuous_bddAbove_image_Icc hf y₂ x)
            ⟨x, ⟨hy₂x, le_rfl⟩, rfl⟩
    · exfalso
      exact h1 (le_trans h3 hy)
    · have hy₁x : y₁ ≤ x := le_of_not_ge h1
      exact csSup_le_csSup (continuous_bddAbove_image_Icc hf y₂ x)
        (Nonempty.image f (nonempty_Icc.mpr hy₁x)) (image_mono (Icc_subset_Icc_left hy))

/-- Tightness of `tightDecomp`: for any `f : ℝ → ℝ`, any mixed monotone decomposition
function `g` of `f` on `ℝ`, and any `a ≤ b`, the interval `[tightDecomp f a b, tightDecomp f b a]`
is contained in `[g a b, g b a]`. -/
theorem tightDecomp_tight {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsMixedMonotoneDecomp (Set.univ : Set ℝ) f g) {a b : ℝ} (hab : a ≤ b) :
    g a b ≤ tightDecomp f a b ∧ tightDecomp f b a ≤ g b a := by
  constructor
  · simp only [tightDecomp, hab, ↓reduceIte]
    refine le_csInf (Nonempty.image f (nonempty_Icc.mpr hab)) ?_
    rintro _ ⟨ξ, ⟨h1, h2⟩, rfl⟩
    exact (hg.bounding (mem_univ a) (mem_univ ξ) (mem_univ b) h1 h2).1
  · rw [tightDecomp]
    split_ifs with hba
    · have heq : a = b := le_antisymm hab hba
      subst heq
      simp only [Icc_self, image_singleton, csInf_singleton]
      exact le_of_eq (((isMixedMonotoneDecomp_iff _ _ _).mp hg).1 a (mem_univ a)).symm
    · refine csSup_le (Nonempty.image f (nonempty_Icc.mpr hab)) ?_
      rintro _ ⟨ξ, ⟨h1, h2⟩, rfl⟩
      exact (hg.bounding (mem_univ a) (mem_univ ξ) (mem_univ b) h1 h2).2.2

/-- Proposition 1 (`\label{prop1}`, cf. Theorem 2 of [SuffMixMonotone]):
Suppose `f : ℝ → ℝ` is differentiable everywhere on a convex domain (interval) `X ⊆ ℝ` and
`|f'(x)| ≤ L` for all `x ∈ X`. Then `g(x, y) = f(x) + L(x - y)` is a mixed monotone decomposition
function for `f` on `X`. -/
theorem isMixedMonotoneDecomp_of_deriv_abs_le {X : Set ℝ} (hX : Convex ℝ X)
    {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hL : ∀ x ∈ X, |deriv f x| ≤ L) :
    IsMixedMonotoneDecomp X f (fun x y => f x + L * (x - y)) := by
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    simp
  · intro x₁ hx₁ x₂ hx₂ y _ hx
    have hmono : MonotoneOn (fun x => f x + L * x) X := by
      refine monotoneOn_of_deriv_nonneg hX ?_ ?_ ?_
      · exact ContinuousOn.add (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
          (continuous_const.mul continuous_id).continuousOn
      · intro x hx
        have hmem : x ∈ X := interior_subset hx
        exact ((hf x hmem).add ((differentiableAt_id).const_mul L)).differentiableWithinAt
      · intro x hx
        have hmem : x ∈ X := interior_subset hx
        have hd : HasDerivAt (fun t => f t + L * t) (deriv f x + L) x := by
          have h1 : HasDerivAt f (deriv f x) x := (hf x hmem).hasDerivAt
          have h2 : HasDerivAt (fun t => L * t) (L * 1) x := (hasDerivAt_id x).const_mul L
          simpa only [mul_one] using h1.fun_add h2
        rw [hd.deriv]
        have habs := (abs_le.mp (hL x hmem)).1
        linarith
    have hstep := hmono hx₂ hx₁ hx
    linarith
  · intro x hx y₁ _ y₂ _ hy
    have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL x hx)
    nlinarith

/-- Proposition 1 (`\label{prop1}`, `autosam.tex:225-227`) fails without a convexity /
connectedness hypothesis on `X`: on the disconnected domain `X = (-2, -1) ∪ (1, 2)`, the locally
constant function `f x = if x < 0 then 10 else 0` is differentiable everywhere on `X` with
`|deriv f x| = 0 ≤ 1`, yet `g(x, y) = f(x) + 1 * (x - y)` fails monotonicity in `x` across the
gap (`g(-3/2, 3/2) = 7 > 0 = g(3/2, 3/2)`). -/
theorem not_isMixedMonotoneDecomp_of_deriv_abs_le_nonconvex :
    ∃ (X : Set ℝ) (f : ℝ → ℝ) (L : ℝ),
      (∀ x ∈ X, DifferentiableAt ℝ f x) ∧
      (∀ x ∈ X, |deriv f x| ≤ L) ∧
      ¬ IsMixedMonotoneDecomp X f (fun x y => f x + L * (x - y)) := by
  let X : Set ℝ := Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo (1 : ℝ) 2
  let f : ℝ → ℝ := fun x => if x < 0 then 10 else 0
  have hf : ∀ x ∈ X, HasDerivAt f 0 x := by
    rintro x (⟨_, hx1⟩ | ⟨hx1, _⟩)
    · have hev : f =ᶠ[nhds x] fun _ : ℝ => (10 : ℝ) := by
        filter_upwards [Iio_mem_nhds (by linarith : x < 0)] with t ht
        simp only [f, Set.mem_Iio.mp ht, ↓reduceIte]
      exact (hasDerivAt_const x (10 : ℝ)).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[nhds x] fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith : 0 < x)] with t ht
        simp only [f, not_lt.mpr (Set.mem_Ioi.mp ht).le, ↓reduceIte]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  refine ⟨X, f, 1, fun x hx => (hf x hx).differentiableAt, fun x hx => ?_, fun h => ?_⟩
  · rw [(hf x hx).deriv, abs_zero]
    exact zero_le_one
  · have hm2 : (-(3 / 2 : ℝ)) ∈ X := Or.inl ⟨by norm_num, by norm_num⟩
    have hp2 : (3 / 2 : ℝ) ∈ X := Or.inr ⟨by norm_num, by norm_num⟩
    have hinc := ((isMixedMonotoneDecomp_iff _ _ _).mp h).2.1
      (3 / 2) hp2 (-(3 / 2)) hm2 (3 / 2) hp2 (by norm_num)
    simp only [f] at hinc
    norm_num at hinc

/-! ### Section III.A: Linear Combinations and Compositions (Lemmas 2 and 3) -/

/-- Any constant function `fun _ => c` has the constant mixed monotone decomposition function
`fun _ _ => c` on any domain `X`. -/
theorem IsMixedMonotoneDecomp.const {α β : Type*} [Preorder α] [Preorder β]
    (X : Set α) (c : β) :
    IsMixedMonotoneDecomp X (fun _ : α => c) (fun _ _ : α => c) := by
  rw [isMixedMonotoneDecomp_iff]
  exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ => le_rfl⟩

/-- Every constant function `fun _ => c` is mixed monotone on any domain `X`. -/
theorem IsMixedMonotoneOn.const {α β : Type*} [Preorder α] [Preorder β]
    (X : Set α) (c : β) :
    IsMixedMonotoneOn X (fun _ : α => c) := by
  rw [isMixedMonotoneOn_iff]
  exact ⟨fun _ _ => c, IsMixedMonotoneDecomp.const X c⟩

/-- Sum of two mixed monotone decomposition functions on `X`. -/
theorem IsMixedMonotoneDecomp.add {α β : Type*} [Preorder α]
    [Add β] [Preorder β] [AddLeftMono β] [AddRightMono β]
    {X : Set α} {f₁ f₂ : α → β} {g₁ g₂ : α → α → β}
    (hg₁ : IsMixedMonotoneDecomp X f₁ g₁) (hg₂ : IsMixedMonotoneDecomp X f₂ g₂) :
    IsMixedMonotoneDecomp X (fun x => f₁ x + f₂ x) (fun x y => g₁ x y + g₂ x y) := by
  rw [isMixedMonotoneDecomp_iff] at hg₁ hg₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hg₁.1 x hx, hg₂.1 x hx]
  · intro x₁ hx₁ x₂ hx₂ y hy hx
    exact add_le_add (hg₁.2.1 x₁ hx₁ x₂ hx₂ y hy hx) (hg₂.2.1 x₁ hx₁ x₂ hx₂ y hy hx)
  · intro x hx y₁ hy₁ y₂ hy₂ hy
    exact add_le_add (hg₁.2.2 x hx y₁ hy₁ y₂ hy₂ hy) (hg₂.2.2 x hx y₁ hy₁ y₂ hy₂ hy)

/-- Difference of two mixed monotone decomposition functions on `X`. -/
theorem IsMixedMonotoneDecomp.sub {α β : Type*} [Preorder α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {X : Set α} {f₁ f₂ : α → β} {g₁ g₂ : α → α → β}
    (hg₁ : IsMixedMonotoneDecomp X f₁ g₁) (hg₂ : IsMixedMonotoneDecomp X f₂ g₂) :
    IsMixedMonotoneDecomp X (fun x => f₁ x - f₂ x) (fun x y => g₁ x y - g₂ y x) := by
  rw [isMixedMonotoneDecomp_iff] at hg₁ hg₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hg₁.1 x hx, hg₂.1 x hx]
  · intro x₁ hx₁ x₂ hx₂ y hy hx
    exact sub_le_sub (hg₁.2.1 x₁ hx₁ x₂ hx₂ y hy hx) (hg₂.2.2 y hy x₁ hx₁ x₂ hx₂ hx)
  · intro x hx y₁ hy₁ y₂ hy₂ hy
    exact sub_le_sub (hg₁.2.2 x hx y₁ hy₁ y₂ hy₂ hy) (hg₂.2.1 y₁ hy₁ y₂ hy₂ x hx hy)

/-- Single-term scalar multiple of a mixed monotone decomposition function in an ordered
`ℝ`-module: `fun x y => max a 0 • g x y + min a 0 • g y x` decomposes `fun x => a • f x`. -/
theorem IsMixedMonotoneDecomp.smul {α β : Type*} [Preorder α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] [Module ℝ β] [PosSMulMono ℝ β]
    {X : Set α} {f : α → β} {g : α → α → β}
    (hg : IsMixedMonotoneDecomp X f g) (a : ℝ) :
    IsMixedMonotoneDecomp X (fun x => a • f x)
      (fun x y => max a 0 • g x y + min a 0 • g y x) := by
  rw [isMixedMonotoneDecomp_iff] at hg ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hg.1 x hx, ← add_smul, max_add_min, add_zero]
  · intro x₁ hx₁ x₂ hx₂ y hy hx
    refine add_le_add ?_ ?_
    · exact smul_le_smul_of_nonneg_left (hg.2.1 x₁ hx₁ x₂ hx₂ y hy hx) (le_max_right a 0)
    · exact smul_le_smul_of_nonpos_left (hg.2.2 y hy x₁ hx₁ x₂ hx₂ hx) (min_le_right a 0)
  · intro x hx y₁ hy₁ y₂ hy₂ hy
    refine add_le_add ?_ ?_
    · exact smul_le_smul_of_nonneg_left (hg.2.2 x hx y₁ hy₁ y₂ hy₂ hy) (le_max_right a 0)
    · exact smul_le_smul_of_nonpos_left (hg.2.1 y₁ hy₁ y₂ hy₂ x hx hy) (min_le_right a 0)

/-- Lemma 2, general ordered `ℝ`-module version (covering both `ℝ` and
vector-valued `Fin k → ℝ`): if each `g i` (`i ∈ s`) is a mixed monotone decomposition function for
`f i` on `X`, then
`g x y = ∑ i ∈ s, (max (a i) 0 • g i x y + min (a i) 0 • g i y x)`
is a mixed monotone decomposition function for `fun x => ∑ i ∈ s, a i • f i x` on `X`. -/
theorem IsMixedMonotoneDecomp.linearCombo {ι α β : Type*} [Preorder α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] [Module ℝ β] [PosSMulMono ℝ β]
    {X : Set α} {s : Finset ι} (a : ι → ℝ) {f : ι → α → β} {g : ι → α → α → β}
    (hg : ∀ i ∈ s, IsMixedMonotoneDecomp X (f i) (g i)) :
    IsMixedMonotoneDecomp X (fun x => ∑ i ∈ s, a i • f i x)
      (fun x y => ∑ i ∈ s, (max (a i) 0 • g i x y + min (a i) 0 • g i y x)) := by
  have hterm : ∀ i ∈ s, IsMixedMonotoneDecomp X (fun x => a i • f i x)
      (fun x y => max (a i) 0 • g i x y + min (a i) 0 • g i y x) :=
    fun i hi => (hg i hi).smul (a i)
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine Finset.sum_congr rfl fun i hi => ?_
    exact ((isMixedMonotoneDecomp_iff _ _ _).mp (hterm i hi)).1 x hx
  · intro x₁ hx₁ x₂ hx₂ y hy hx
    refine Finset.sum_le_sum fun i hi => ?_
    exact ((isMixedMonotoneDecomp_iff _ _ _).mp (hterm i hi)).2.1 x₁ hx₁ x₂ hx₂ y hy hx
  · intro x hx y₁ hy₁ y₂ hy₂ hy
    refine Finset.sum_le_sum fun i hi => ?_
    exact ((isMixedMonotoneDecomp_iff _ _ _).mp (hterm i hi)).2.2 x hx y₁ hy₁ y₂ hy₂ hy

/-- Existential form of Lemma 2 for ordered `ℝ`-modules: any finite
`ℝ`-linear combination of mixed monotone functions on `X` is mixed monotone on `X`. -/
theorem IsMixedMonotoneOn.linearCombo {ι α β : Type*} [Preorder α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] [Module ℝ β] [PosSMulMono ℝ β]
    {X : Set α} {s : Finset ι} (a : ι → ℝ) {f : ι → α → β}
    (hf : ∀ i ∈ s, IsMixedMonotoneOn X (f i)) :
    IsMixedMonotoneOn X (fun x => ∑ i ∈ s, a i • f i x) := by
  classical
  simp only [isMixedMonotoneOn_iff] at hf ⊢
  let g : ι → α → α → β := fun i =>
    if hi : i ∈ s then (hf i hi).choose else fun _ _ => 0
  have hg : ∀ i ∈ s, IsMixedMonotoneDecomp X (f i) (g i) := by
    intro i hi
    simpa only [g, hi, ↓reduceDIte] using (hf i hi).choose_spec
  exact ⟨_, IsMixedMonotoneDecomp.linearCombo a hg⟩

/-- Lemma 2, Equation `\eqref{e:linearcombodecomp}`, explicit `ℝ`-scalar
version: if each `g i` (`i ∈ s`) is a mixed monotone decomposition function for `f i : α → ℝ` on
`X`, then `fun x y => ∑ i ∈ s, (max (a i) 0 * g i x y + min (a i) 0 * g i y x)` is a mixed
monotone decomposition function for `fun x => ∑ i ∈ s, a i * f i x` on `X`. -/
theorem IsMixedMonotoneDecomp.linearCombo_real {ι α : Type*} [Preorder α]
    {X : Set α} {s : Finset ι} (a : ι → ℝ) {f : ι → α → ℝ} {g : ι → α → α → ℝ}
    (hg : ∀ i ∈ s, IsMixedMonotoneDecomp X (f i) (g i)) :
    IsMixedMonotoneDecomp X (fun x => ∑ i ∈ s, a i * f i x)
      (fun x y => ∑ i ∈ s, (max (a i) 0 * g i x y + min (a i) 0 * g i y x)) := by
  simpa only [smul_eq_mul] using IsMixedMonotoneDecomp.linearCombo a hg

/-- Existential form of Lemma 2 for `ℝ`-valued functions: if each `f i`
(`i ∈ s`) is mixed monotone on `X`, then `fun x => ∑ i ∈ s, a i * f i x` is mixed monotone on
`X`. -/
theorem IsMixedMonotoneOn.linearCombo_real {ι α : Type*} [Preorder α]
    {X : Set α} {s : Finset ι} (a : ι → ℝ) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, IsMixedMonotoneOn X (f i)) :
    IsMixedMonotoneOn X (fun x => ∑ i ∈ s, a i * f i x) := by
  simpa only [smul_eq_mul] using IsMixedMonotoneOn.linearCombo a hf

/-- Lemma 3, Equation `\eqref{e:compmmd}`:
Let `f₂ : X₁ → T₁` with `T₁ ⊆ X₂` and `f₁ : X₂ → T₂` be mixed monotone functions with
decomposition functions `g₂ : X₁ × X₁ → T₁ ⊆ X₂` and `g₁ : X₂ × X₂ → T₂`. Then `f₁ ∘ f₂` is mixed
monotone on `X₁` with decomposition function `fun x y => g₁ (g₂ x y) (g₂ y x)`.
(Note: `autosam.tex:279` swaps the indices `f₁ ↔ f₂` in the prose sentence "`f₁ : X₁ → T₁` and
`f₂ : X₂ → T₂` where `T₁ ⊆ X₂`", while writing `f₁ ∘ f₂ : X₁ → T₂`, `\label{e:compmmd}`
`g₁(g₂(x, y), g₂(y, x))`, and applying `f₂` first on `X₁` and `f₁` second on `X₂` in the proof;
by Definition 1, `g₂(X₁, X₁) ⊆ T₁ ⊆ X₂` is captured by `hmem`.) -/
theorem IsMixedMonotoneDecomp.comp
    {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {X₁ : Set α} {X₂ : Set β}
    {f₁ : β → γ} {g₁ : β → β → γ}
    {f₂ : α → β} {g₂ : α → α → β}
    (hg₁ : IsMixedMonotoneDecomp X₂ f₁ g₁)
    (hg₂ : IsMixedMonotoneDecomp X₁ f₂ g₂)
    (hmem : ∀ x ∈ X₁, ∀ y ∈ X₁, g₂ x y ∈ X₂) :
    IsMixedMonotoneDecomp X₁ (f₁ ∘ f₂) (fun x y => g₁ (g₂ x y) (g₂ y x)) := by
  rw [isMixedMonotoneDecomp_iff] at hg₁ hg₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hf2mem : f₂ x ∈ X₂ := by
      rw [← hg₂.1 x hx]
      exact hmem x hx x hx
    simp only [Function.comp_apply, hg₂.1 x hx, hg₁.1 (f₂ x) hf2mem]
  · intro x₁ hx₁ x₂ hx₂ y hy hx
    have hm21 : g₂ x₂ y ∈ X₂ := hmem x₂ hx₂ y hy
    have hm11 : g₂ x₁ y ∈ X₂ := hmem x₁ hx₁ y hy
    have hm_y2 : g₂ y x₂ ∈ X₂ := hmem y hy x₂ hx₂
    have hm_y1 : g₂ y x₁ ∈ X₂ := hmem y hy x₁ hx₁
    calc g₁ (g₂ x₂ y) (g₂ y x₂)
        ≤ g₁ (g₂ x₁ y) (g₂ y x₂) :=
          hg₁.2.1 (g₂ x₁ y) hm11 (g₂ x₂ y) hm21 (g₂ y x₂) hm_y2 (hg₂.2.1 x₁ hx₁ x₂ hx₂ y hy hx)
      _ ≤ g₁ (g₂ x₁ y) (g₂ y x₁) :=
          hg₁.2.2 (g₂ x₁ y) hm11 (g₂ y x₂) hm_y2 (g₂ y x₁) hm_y1 (hg₂.2.2 y hy x₁ hx₁ x₂ hx₂ hx)
  · intro x hx y₁ hy₁ y₂ hy₂ hy
    have hm_x1 : g₂ x y₁ ∈ X₂ := hmem x hx y₁ hy₁
    have hm_x2 : g₂ x y₂ ∈ X₂ := hmem x hx y₂ hy₂
    have hm_1x : g₂ y₁ x ∈ X₂ := hmem y₁ hy₁ x hx
    have hm_2x : g₂ y₂ x ∈ X₂ := hmem y₂ hy₂ x hx
    calc g₁ (g₂ x y₁) (g₂ y₁ x)
        ≤ g₁ (g₂ x y₂) (g₂ y₁ x) :=
          hg₁.2.1 (g₂ x y₂) hm_x2 (g₂ x y₁) hm_x1 (g₂ y₁ x) hm_1x (hg₂.2.2 x hx y₁ hy₁ y₂ hy₂ hy)
      _ ≤ g₁ (g₂ x y₂) (g₂ y₂ x) :=
          hg₁.2.2 (g₂ x y₂) hm_x2 (g₂ y₁ x) hm_1x (g₂ y₂ x) hm_2x (hg₂.2.1 y₁ hy₁ y₂ hy₂ x hx hy)

/-- Specialization of Lemma 3 when the outer domain is `Set.univ`. -/
theorem IsMixedMonotoneDecomp.comp_univ
    {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {X₁ : Set α}
    {f₁ : β → γ} {g₁ : β → β → γ}
    {f₂ : α → β} {g₂ : α → α → β}
    (hg₁ : IsMixedMonotoneDecomp (Set.univ : Set β) f₁ g₁)
    (hg₂ : IsMixedMonotoneDecomp X₁ f₂ g₂) :
    IsMixedMonotoneDecomp X₁ (f₁ ∘ f₂) (fun x y => g₁ (g₂ x y) (g₂ y x)) :=
  hg₁.comp hg₂ (fun _ _ _ _ => Set.mem_univ _)

/-- Existential form of Lemma 3 when the outer domain is `Set.univ`:
if `f₂` is mixed monotone on `X₁` and `f₁` is mixed monotone on `Set.univ`, then `f₁ ∘ f₂` is
mixed monotone on `X₁`. -/
theorem IsMixedMonotoneOn.comp_univ
    {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {X₁ : Set α} {f₁ : β → γ} {f₂ : α → β}
    (hf₁ : IsMixedMonotoneOn (Set.univ : Set β) f₁)
    (hf₂ : IsMixedMonotoneOn X₁ f₂) :
    IsMixedMonotoneOn X₁ (f₁ ∘ f₂) := by
  rw [isMixedMonotoneOn_iff] at hf₁ hf₂ ⊢
  obtain ⟨g₁, hg₁⟩ := hf₁
  obtain ⟨g₂, hg₂⟩ := hf₂
  exact ⟨fun x y => g₁ (g₂ x y) (g₂ y x), hg₁.comp_univ hg₂⟩

/-- Concrete instantiation of `IsMixedMonotoneDecomp.linearCombo` on the ordered `ℝ`-module
`Fin 2 → ℝ` with mixed-sign coefficients `![2, -3]`. -/
theorem linearCombo_fin2_witness :
    let a : Fin 2 → ℝ := ![2, -3]
    let f : Fin 2 → ℝ → (Fin 2 → ℝ) := ![fun x => ![x, 0], fun x => ![0, x]]
    let g : Fin 2 → ℝ → ℝ → (Fin 2 → ℝ) := ![fun x _ => ![x, 0], fun x _ => ![0, x]]
    IsMixedMonotoneDecomp (Set.univ : Set ℝ)
      (fun x => ∑ i : Fin 2, a i • f i x)
      (fun x y => ∑ i : Fin 2, (max (a i) 0 • g i x y + min (a i) 0 • g i y x)) := by
  intro a f g
  refine IsMixedMonotoneDecomp.linearCombo a fun i _ => ?_
  rw [isMixedMonotoneDecomp_iff]
  fin_cases i
  · refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro x₁ _ x₂ _ y _ hx j
      fin_cases j <;> simp [g, hx]
    · intro x _ y₁ _ y₂ _ _ j
      fin_cases j <;> simp [g]
  · refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro x₁ _ x₂ _ y _ hx j
      fin_cases j <;> simp [g, hx]
    · intro x _ y₁ _ y₂ _ _ j
      fin_cases j <;> simp [g]

/-- Unconditional non-degenerate joint-hypothesis witness for `IsMixedMonotoneDecomp.comp` on
bounded/non-`univ` intervals `X₁ = [0, 1]` and `X₂ = [1, ∞)` using strictly mixed decomposition
functions `g₂(x, y) = 2x - y + 2` and `g₁(u, v) = 3u - v`. -/
theorem comp_nonUniv_witness :
    let X₁ : Set ℝ := Set.Icc 0 1
    let X₂ : Set ℝ := Set.Ici 1
    let f₂ : ℝ → ℝ := fun x => x + 2
    let g₂ : ℝ → ℝ → ℝ := fun x y => 2 * x - y + 2
    let f₁ : ℝ → ℝ := fun y => 2 * y
    let g₁ : ℝ → ℝ → ℝ := fun u v => 3 * u - v
    IsMixedMonotoneDecomp X₂ f₁ g₁ ∧
    IsMixedMonotoneDecomp X₁ f₂ g₂ ∧
    (∀ x ∈ X₁, ∀ y ∈ X₁, g₂ x y ∈ X₂) ∧
    IsMixedMonotoneDecomp X₁ (f₁ ∘ f₂) (fun x y => g₁ (g₂ x y) (g₂ y x)) := by
  intro X₁ X₂ f₂ g₂ f₁ g₁
  have hg₁ : IsMixedMonotoneDecomp X₂ f₁ g₁ := by
    rw [isMixedMonotoneDecomp_iff]
    refine ⟨fun y _ => by dsimp [f₁, g₁]; ring,
      fun u₁ _ u₂ _ v _ hu => by dsimp [g₁]; linarith,
      fun u _ v₁ _ v₂ _ hv => by dsimp [g₁]; linarith⟩
  have hg₂ : IsMixedMonotoneDecomp X₁ f₂ g₂ := by
    rw [isMixedMonotoneDecomp_iff]
    refine ⟨fun x _ => by dsimp [f₂, g₂]; ring,
      fun x₁ _ x₂ _ y _ hx => by dsimp [g₂]; linarith,
      fun x _ y₁ _ y₂ _ hy => by dsimp [g₂]; linarith⟩
  have hmem : ∀ x ∈ X₁, ∀ y ∈ X₁, g₂ x y ∈ X₂ := by
    intro x hx y hy
    rcases hx with ⟨hx0, _⟩
    rcases hy with ⟨_, hy1⟩
    simp only [X₂, g₂, mem_Ici]
    linarith
  exact ⟨hg₁, hg₂, hmem, hg₁.comp hg₂ hmem⟩

end

end Papers.arxiv_2312_15517
