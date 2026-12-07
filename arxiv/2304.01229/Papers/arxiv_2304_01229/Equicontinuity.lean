module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ait Sadi Nassima and Chemlal Rezki,
"Dynamical properties of a cellular automaton model of language shift in Algeria",
arXiv:2304.01229 (v2), https://arxiv.org/abs/2304.01229. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import PaperLib.Dynamics.CellularAutomaton.Equicontinuity
public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import Papers.arxiv_2304_01229.Basin

/-!
# Blocking Patterns, Higher-Dimensional Counterexamples, and Almost Equicontinuity

This module formalizes the two-dimensional shift, radius-`r` Curtis–Hedlund–Lyndon theorem,
rectangular `(r, s)`-blocking and fully blocking patterns on `(ℤ × ℤ) → A`, the higher-dimensional
blocking-pattern counterexample, and the equicontinuity properties of `languageShiftCA Pz Pe`
studied by Ait Sadi and Chemlal (`arXiv:2304.01229v2`).

## Main declarations

* `shift_z2_apply`, `continuous_and_shift_comm_iff_exists_z2Box_slidingBlockCode`:
  `shift v x j = x (j + v)` and the centered-box Curtis–Hedlund–Lyndon theorem on `(ℤ × ℤ) → A`.
* `IsBlockingZ2Pattern`, `AdmitsBlockingZ2Pattern`, `IsFullyBlockingZ2Pattern`: `(r, s)`-blocking
  and full-support blocking patterns.
* `z2CoordEquiv`, `z2BoxEquivZdBox`, `z2ConfigEquiv`, `z2ConfigHomeomorph`,
  `zdChebyshevDist_z2ConfigEquiv`: shift-intertwining, Chebyshev-isometric homeomorphism
  `((ℤ × ℤ) → A) ≃ₜ ((Fin 2 → ℤ) → A)`.
* `admitsBlockingZ2Pattern_of_not_isSensitive`,
  `isAlmostEquicontinuous_of_isFullyBlockingZ2Pattern`: non-sensitivity blocking-pattern existence
  and Burkhead's fully blocking theorem on `(ℤ × ℤ) → A`.
* `routingBlockerLocalRule`, `routingBlockerCA`, `routingBlockerPat`,
  `isBlockingZ2Pattern_routingBlockerPat`, `admitsBlockingZ2Pattern_routingBlockerCA`,
  `isSensitiveWith_quarter_routingBlockerCA`, `isSensitive_routingBlockerCA`,
  `not_isAlmostEquicontinuous_routingBlockerCA`, `routingBlockerZdLocalRule`,
  `routingBlockerZdCA`, `routingBlockerZdPat`, `isBlockingZdPattern_routingBlockerZdPat`,
  `isSensitive_routingBlockerZdCA`, `not_isAlmostEquicontinuous_routingBlockerZdCA`: radius-`1`
  cellular automata with a `2 × 2` zero-offset `(1, 1)`-blocking pattern that are sensitive and not
  almost equicontinuous.
* `isFullyBlockingZ2Pattern_patThree1x1_languageShiftCA`,
  `isAlmostEquicontinuous_languageShiftCA`, `not_isSensitive_languageShiftCA`,
  `isEquicontinuousAt_languageShiftCA_allThreeConfig`,
  `isEquicontinuousIter_languageShiftCA_nine_nine`,
  `not_isEquicontinuousAt_languageShiftCA_one_one_allZeroConfig`,
  `not_isEquicontinuousIter_languageShiftCA_one_one`, `languageShiftCA_regime_summary`: almost
  equicontinuity, non-sensitivity, pointwise vs. global equicontinuity separation, and
  multi-parameter regime summary for `languageShiftCA`.

## Source correspondence

* `arXiv:2304.01229v2`, Section 2 (l. 141–227): `shift_z2_apply`,
  `continuous_and_shift_comm_iff_exists_z2Box_slidingBlockCode`.
* `arXiv:2304.01229v2`, Section 2.1 (l. 271–346): `IsBlockingZ2Pattern`,
  `AdmitsBlockingZ2Pattern`, `IsFullyBlockingZ2Pattern`,
  `admitsBlockingZ2Pattern_of_not_isSensitive`,
  `isAlmostEquicontinuous_of_isFullyBlockingZ2Pattern`, `routingBlockerCA`, `routingBlockerPat`,
  `isBlockingZ2Pattern_routingBlockerPat`, `admitsBlockingZ2Pattern_routingBlockerCA`,
  `isSensitiveWith_quarter_routingBlockerCA`, `isSensitive_routingBlockerCA`,
  `not_isAlmostEquicontinuous_routingBlockerCA`, `routingBlockerZdCA`, `routingBlockerZdPat`,
  `isBlockingZdPattern_routingBlockerZdPat`, `isSensitive_routingBlockerZdCA`,
  `not_isAlmostEquicontinuous_routingBlockerZdCA`.
* `arXiv:2304.01229v2`, Section 3.1, Proposition 7 (l. 604–612):
  `isFullyBlockingZ2Pattern_patThree1x1_languageShiftCA`,
  `isAlmostEquicontinuous_languageShiftCA`, `not_isSensitive_languageShiftCA`,
  `isEquicontinuousAt_languageShiftCA_allThreeConfig`,
  `isEquicontinuousIter_languageShiftCA_nine_nine`,
  `not_isEquicontinuousAt_languageShiftCA_one_one_allZeroConfig`,
  `not_isEquicontinuousIter_languageShiftCA_one_one`, `languageShiftCA_regime_summary`.

## Formalization Notes

* `arXiv:2304.01229v2`, Section 2.1 (l. 276 and Theorem 2, l. 332–346): line 276 abbreviates the
  definition of a fully blocking pattern by setting the offset `(p, q) = (0, 0)` in an
  `(r, s)`-blocking pattern of size `k × l`, without requiring `(r, s) = (k, l)` as in Burkhead's
  definition. Under the literal zero-offset reading (`IsBlockingZ2Pattern F r r 0 0 w` /
  `IsBlockingZdPattern F (fun _ ↦ r) 0 w` with `k ≥ r`), the multidimensional almost-equicontinuity
  statement on lines 332–346 does not hold: `routingBlockerCA` (and `routingBlockerZdCA`) admits the
  `2 × 2` pattern `routingBlockerPat` (`k = 2 ≥ r = 1`) as a `(1, 1)`-blocking pattern at offset
  `(0, 0)` (`isBlockingZ2Pattern_routingBlockerPat`, `isBlockingZdPattern_routingBlockerZdPat`), yet
  is sensitive with constant `1 / 4` and hence not almost equicontinuous
  (`isSensitiveWith_quarter_routingBlockerCA`, `not_isAlmostEquicontinuous_routingBlockerCA`,
  `not_isAlmostEquicontinuous_routingBlockerZdCA`). Requiring full-support blocking (`r = k`,
  `s = l`, `p = q = 0`, formalized as `IsFullyBlockingZ2Pattern` / `IsFullyBlockingZdPattern`)
  restores Burkhead's theorem (`isAlmostEquicontinuous_of_isFullyBlockingZ2Pattern`), and the
  `1 × 1` pattern `patThree1x1` in Proposition 7 satisfies `k = l = r = 1` so both readings coincide
  there (`isFullyBlockingZ2Pattern_patThree1x1_languageShiftCA`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01229

open Dynamics SymbolicDynamics.FullShift

/-! ### 1. Two-dimensional shift, radius-`r` Curtis–Hedlund–Lyndon theorem, and `(r, s)`-blocking -/

/-- Commutative evaluation formula `shift v x j = x (j + v)` for the shift on `(ℤ × ℤ) → A`. -/
theorem shift_z2_apply {A : Type*} (v j : ℤ × ℤ) (x : (ℤ × ℤ) → A) :
    shift v x j = x (j + v) := by rw [shift_apply, add_comm]

/-- **Curtis–Hedlund–Lyndon Theorem** (two-dimensional centered-box form): over a finite discrete
alphabet `A`, `F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)` is continuous and commutes with all shifts
`shift v` iff `F = slidingBlockCode (z2Box r) f` for some `r : ℕ` and `f`. -/
theorem continuous_and_shift_comm_iff_exists_z2Box_slidingBlockCode {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)) :
    (Continuous F ∧ ∀ (v : ℤ × ℤ) (x : (ℤ × ℤ) → A), F (shift v x) = shift v (F x)) ↔
      ∃ (r : ℕ) (f : (z2Box r → A) → A), F = slidingBlockCode (z2Box r) f := by
  rw [continuous_and_shift_comm_iff_exists_slidingBlockCode]
  refine ⟨fun ⟨U, fU, hF⟩ ↦ ?_, fun ⟨r, f, hF⟩ ↦ ⟨z2Box r, f, hF⟩⟩
  obtain ⟨r, hr⟩ := exists_subset_z2Box U
  refine ⟨r, fun w ↦ fU (fun u ↦ w ⟨u.1, hr u.2⟩), hF.trans ?_⟩
  ext x p; simp only [slidingBlockCode_apply]

/-- A rectangular pattern `w : Fin k × Fin l → A` is `(r, s)`-blocking with offset `(p, q)` for
`F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)` if `p + r ≤ k`, `q + s ≤ l`, and any two configurations in
`z2RectCylinder (0, 0) w` agree on `[p, p + r) × [q, q + s)` under all iterates `F^[n]`. -/
def IsBlockingZ2Pattern {A : Type*} (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)) (r s p q : ℕ) {k l : ℕ}
    (w : Fin k × Fin l → A) : Prop :=
  p + r ≤ k ∧ q + s ≤ l ∧
    ∀ x ∈ z2RectCylinder (0, 0) w, ∀ y ∈ z2RectCylinder (0, 0) w,
      ∀ n : ℕ, ∀ i j : ℕ, i < r → j < s → F^[n] x (p + i, q + j) = F^[n] y (p + i, q + j)

theorem isBlockingZ2Pattern_def {A : Type*} (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)) (r s p q : ℕ)
    {k l : ℕ} (w : Fin k × Fin l → A) :
    IsBlockingZ2Pattern F r s p q w = (p + r ≤ k ∧ q + s ≤ l ∧
      ∀ x ∈ z2RectCylinder (0, 0) w, ∀ y ∈ z2RectCylinder (0, 0) w,
        ∀ n : ℕ, ∀ i j : ℕ, i < r → j < s → F^[n] x (p + i, q + j) = F^[n] y (p + i, q + j)) := rfl

@[simp, grind =]
theorem isBlockingZ2Pattern_iff {A : Type*} {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} {r s p q k l : ℕ}
    {w : Fin k × Fin l → A} :
    IsBlockingZ2Pattern F r s p q w ↔ p + r ≤ k ∧ q + s ≤ l ∧
      ∀ x ∈ z2RectCylinder (0, 0) w, ∀ y ∈ z2RectCylinder (0, 0) w,
        ∀ n : ℕ, ∀ i j : ℕ, i < r → j < s → F^[n] x (p + i, q + j) = F^[n] y (p + i, q + j) :=
  Iff.rfl

/-- `F` admits an `(r, s)`-blocking pattern if there exist `k, l ≥ 1`, `w : Fin k × Fin l → A`, and
offsets `p, q : ℕ` satisfying `IsBlockingZ2Pattern F r s p q w`. -/
def AdmitsBlockingZ2Pattern {A : Type*} (r s : ℕ) (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)) : Prop :=
  ∃ (k l : ℕ) (w : Fin k × Fin l → A) (p q : ℕ), 1 ≤ k ∧ 1 ≤ l ∧ IsBlockingZ2Pattern F r s p q w

theorem admitsBlockingZ2Pattern_def {A : Type*} (r s : ℕ) (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)) :
    AdmitsBlockingZ2Pattern r s F =
      ∃ (k l : ℕ) (w : Fin k × Fin l → A) (p q : ℕ),
        1 ≤ k ∧ 1 ≤ l ∧ IsBlockingZ2Pattern F r s p q w := rfl

@[simp, grind =]
theorem admitsBlockingZ2Pattern_iff {A : Type*} {r s : ℕ} {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} :
    AdmitsBlockingZ2Pattern r s F ↔
      ∃ (k l : ℕ) (w : Fin k × Fin l → A) (p q : ℕ),
        1 ≤ k ∧ 1 ≤ l ∧ IsBlockingZ2Pattern F r s p q w := Iff.rfl

/-- A rectangular pattern `w : Fin k × Fin l → A` is *fully blocking* for `F` if it blocks its
entire `k × l` support at offset `(0, 0)` (`IsBlockingZ2Pattern F k l 0 0 w`). -/
def IsFullyBlockingZ2Pattern {A : Type*} (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)) {k l : ℕ}
    (w : Fin k × Fin l → A) : Prop := IsBlockingZ2Pattern F k l 0 0 w

theorem isFullyBlockingZ2Pattern_def {A : Type*} (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)) {k l : ℕ}
    (w : Fin k × Fin l → A) : IsFullyBlockingZ2Pattern F w = IsBlockingZ2Pattern F k l 0 0 w := rfl

@[simp, grind =]
theorem isFullyBlockingZ2Pattern_iff {A : Type*} {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} {k l : ℕ}
    {w : Fin k × Fin l → A} :
    IsFullyBlockingZ2Pattern F w ↔
      ∀ x ∈ z2RectCylinder (0, 0) w, ∀ y ∈ z2RectCylinder (0, 0) w,
        ∀ n : ℕ, ∀ (i : Fin k) (j : Fin l), F^[n] x (i.1, j.1) = F^[n] y (i.1, j.1) := by
  rw [isFullyBlockingZ2Pattern_def, isBlockingZ2Pattern_iff]
  refine ⟨fun ⟨_, _, h⟩ x hx y hy n i j ↦ ?_,
    fun h ↦ ⟨by omega, by omega, fun x hx y hy n i j hi hj ↦ ?_⟩⟩
  · simpa only [Nat.cast_zero, zero_add] using h x hx y hy n i.1 j.1 i.2 j.2
  · simpa only [Nat.cast_zero, zero_add] using h x hx y hy n ⟨i, hi⟩ ⟨j, hj⟩

/-! ### 2. Coordinate bridge `(ℤ × ℤ) ≃+ (Fin 2 → ℤ)` and 2D Burkhead theorems -/

/-- Additive equivalence `ℤ × ℤ ≃+ (Fin 2 → ℤ)` mapping `(a, b)` to `0 ↦ a, 1 ↦ b`. -/
def z2CoordEquiv : (ℤ × ℤ) ≃+ (Fin 2 → ℤ) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun u := (u 0, u 1)
  left_inv p := by ext <;> simp
  right_inv u := funext fun i ↦ by fin_cases i <;> simp
  map_add' p q := funext fun i ↦ by fin_cases i <;> simp

theorem z2CoordEquiv_def :
    z2CoordEquiv =
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun u ↦ (u 0, u 1)
        left_inv := z2CoordEquiv.left_inv
        right_inv := z2CoordEquiv.right_inv
        map_add' := z2CoordEquiv.map_add' } := rfl

@[simp, grind =] theorem z2CoordEquiv_apply_zero (p : ℤ × ℤ) : z2CoordEquiv p 0 = p.1 := rfl
@[simp, grind =] theorem z2CoordEquiv_apply_one (p : ℤ × ℤ) : z2CoordEquiv p 1 = p.2 := rfl
@[simp, grind =] theorem z2CoordEquiv_symm_apply (u : Fin 2 → ℤ) :
    z2CoordEquiv.symm u = (u 0, u 1) := rfl

theorem z2CoordEquiv_mem_zdBox_iff {r : ℕ} {p : ℤ × ℤ} :
    z2CoordEquiv p ∈ zdBox 2 r ↔ p ∈ z2Box r := by
  rw [mem_zdBox_iff, mem_z2Box_iff, Fin.forall_fin_two]; rfl

theorem z2CoordEquiv_symm_mem_z2Box_iff {r : ℕ} {u : Fin 2 → ℤ} :
    z2CoordEquiv.symm u ∈ z2Box r ↔ u ∈ zdBox 2 r := by
  rw [← z2CoordEquiv_mem_zdBox_iff, AddEquiv.apply_symm_apply]

/-- Equivalence `z2Box r ≃ zdBox 2 r` induced by `z2CoordEquiv`. -/
def z2BoxEquivZdBox (r : ℕ) : z2Box r ≃ zdBox 2 r where
  toFun u := ⟨z2CoordEquiv u.1, z2CoordEquiv_mem_zdBox_iff.mpr u.2⟩
  invFun v := ⟨z2CoordEquiv.symm v.1, z2CoordEquiv_symm_mem_z2Box_iff.mpr v.2⟩
  left_inv u := Subtype.ext (z2CoordEquiv.symm_apply_apply u.1)
  right_inv v := Subtype.ext (z2CoordEquiv.apply_symm_apply v.1)

theorem z2BoxEquivZdBox_def (r : ℕ) :
    z2BoxEquivZdBox r = { toFun := fun u ↦ ⟨z2CoordEquiv u.1, z2CoordEquiv_mem_zdBox_iff.mpr u.2⟩
                          invFun := fun v ↦ ⟨z2CoordEquiv.symm v.1,
                            z2CoordEquiv_symm_mem_z2Box_iff.mpr v.2⟩
                          left_inv := (z2BoxEquivZdBox r).left_inv
                          right_inv := (z2BoxEquivZdBox r).right_inv } := rfl

@[simp, grind =] theorem coe_z2BoxEquivZdBox_apply (r : ℕ) (u : z2Box r) :
    ((z2BoxEquivZdBox r u : zdBox 2 r) : Fin 2 → ℤ) = z2CoordEquiv u.1 := rfl
@[simp, grind =] theorem coe_z2BoxEquivZdBox_symm_apply (r : ℕ) (v : zdBox 2 r) :
    (((z2BoxEquivZdBox r).symm v : z2Box r) : ℤ × ℤ) = z2CoordEquiv.symm v.1 := rfl

/-- Configuration equivalence `((ℤ × ℤ) → A) ≃ ((Fin 2 → ℤ) → A)` induced by `z2CoordEquiv`. -/
def z2ConfigEquiv (A : Type*) : ((ℤ × ℤ) → A) ≃ ((Fin 2 → ℤ) → A) where
  toFun x u := x (z2CoordEquiv.symm u)
  invFun y p := y (z2CoordEquiv p)
  left_inv x := funext fun p ↦ congrArg x (z2CoordEquiv.symm_apply_apply p)
  right_inv y := funext fun u ↦ congrArg y (z2CoordEquiv.apply_symm_apply u)

theorem z2ConfigEquiv_def (A : Type*) :
    z2ConfigEquiv A = { toFun := fun x u ↦ x (z2CoordEquiv.symm u)
                        invFun := fun y p ↦ y (z2CoordEquiv p)
                        left_inv := (z2ConfigEquiv A).left_inv
                        right_inv := (z2ConfigEquiv A).right_inv } := rfl

@[simp, grind =] theorem z2ConfigEquiv_apply {A : Type*} (x : (ℤ × ℤ) → A) (u : Fin 2 → ℤ) :
    z2ConfigEquiv A x u = x (z2CoordEquiv.symm u) := rfl
@[simp, grind =] theorem z2ConfigEquiv_symm_apply {A : Type*} (y : (Fin 2 → ℤ) → A) (p : ℤ × ℤ) :
    (z2ConfigEquiv A).symm y p = y (z2CoordEquiv p) := rfl

/-- Product-topology homeomorphism `((ℤ × ℤ) → A) ≃ₜ ((Fin 2 → ℤ) → A)` induced by
`z2CoordEquiv`. -/
def z2ConfigHomeomorph (A : Type*) [TopologicalSpace A] : ((ℤ × ℤ) → A) ≃ₜ ((Fin 2 → ℤ) → A) where
  toEquiv := z2ConfigEquiv A
  continuous_toFun := continuous_pi fun u ↦ continuous_apply (z2CoordEquiv.symm u)
  continuous_invFun := continuous_pi fun p ↦ continuous_apply (z2CoordEquiv p)

theorem z2ConfigHomeomorph_def (A : Type*) [TopologicalSpace A] :
    z2ConfigHomeomorph A = { toEquiv := z2ConfigEquiv A
                             continuous_toFun := (z2ConfigHomeomorph A).continuous_toFun
                             continuous_invFun := (z2ConfigHomeomorph A).continuous_invFun } := rfl

@[simp, grind =] theorem coe_z2ConfigHomeomorph (A : Type*) [TopologicalSpace A] :
    ⇑(z2ConfigHomeomorph A) = ⇑(z2ConfigEquiv A) := rfl
@[simp, grind =] theorem coe_z2ConfigHomeomorph_symm (A : Type*) [TopologicalSpace A] :
    ⇑(z2ConfigHomeomorph A).symm = ⇑(z2ConfigEquiv A).symm := rfl

/-- `z2ConfigEquiv A` intertwines `shift v` on `(ℤ × ℤ) → A` with `shift (z2CoordEquiv v)`. -/
theorem z2ConfigEquiv_shift {A : Type*} (v : ℤ × ℤ) (x : (ℤ × ℤ) → A) :
    z2ConfigEquiv A (shift v x) = shift (z2CoordEquiv v) (z2ConfigEquiv A x) := by
  ext u; simp only [z2ConfigEquiv_apply, shift_apply, map_add, AddEquiv.symm_apply_apply]

/-- `(z2ConfigEquiv A).symm` intertwines `shift u` with `shift (z2CoordEquiv.symm u)`. -/
theorem z2ConfigEquiv_symm_shift {A : Type*} (u : Fin 2 → ℤ) (y : (Fin 2 → ℤ) → A) :
    (z2ConfigEquiv A).symm (shift u y) =
      shift (z2CoordEquiv.symm u) ((z2ConfigEquiv A).symm y) := by
  ext p; simp only [z2ConfigEquiv_symm_apply, shift_apply, map_add, AddEquiv.apply_symm_apply]

/-- `z2ConfigEquiv A` conjugates `slidingBlockCode (z2Box r)` to `slidingBlockCode (zdBox 2 r)`. -/
theorem z2ConfigEquiv_slidingBlockCode {A : Type*} (r : ℕ) (f : (z2Box r → A) → A)
    (x : (ℤ × ℤ) → A) :
    z2ConfigEquiv A (slidingBlockCode (z2Box r) f x) =
      slidingBlockCode (zdBox 2 r) (fun blk ↦ f (blk ∘ z2BoxEquivZdBox r)) (z2ConfigEquiv A x) := by
  ext u; simp only [z2ConfigEquiv_apply, slidingBlockCode_apply]
  exact congrArg f (funext fun v ↦ congrArg x <| by
    simp only [coe_z2BoxEquivZdBox_apply, map_add, AddEquiv.symm_apply_apply])

/-- `z2ConfigEquiv A` preserves Chebyshev distance between `(ℤ × ℤ) → A` and `(Fin 2 → ℤ) → A`. -/
@[simp, grind =]
theorem zdChebyshevDist_z2ConfigEquiv {A : Type*} (x y : (ℤ × ℤ) → A) :
    zdChebyshevDist (z2ConfigEquiv A x) (z2ConfigEquiv A y) = z2ChebyshevDist x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hne' : z2ConfigEquiv A x ≠ z2ConfigEquiv A y :=
      fun h ↦ hne ((z2ConfigEquiv A).injective h)
    rw [zdChebyshevDist_eq_inv_two_pow_of_ne hne', z2ChebyshevDist_eq_inv_two_pow_of_ne hne]
    by_contra hpow_ne
    have hh0 : (0 : ℝ) < 1 / 2 := by positivity
    have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
    rcases lt_or_gt_of_ne hpow_ne with hlt | hgt
    · have hr_gt := (pow_lt_pow_iff_right_of_lt_one₀ hh0 hh1).mp hlt
      have hbox_zd' : zdChebyshevDist (z2ConfigEquiv A x) (z2ConfigEquiv A y) <
          (1 / 2 : ℝ) ^ z2FirstDiffRadius x y := by
        rw [zdChebyshevDist_eq_inv_two_pow_of_ne hne']
        exact (pow_lt_pow_iff_right_of_lt_one₀ hh0 hh1).mpr hr_gt
      have hagree := zdChebyshevDist_lt_inv_two_pow_iff.mp hbox_zd'
      have hbox_z2 : z2ChebyshevDist x y < (1 / 2 : ℝ) ^ z2FirstDiffRadius x y :=
        z2ChebyshevDist_lt_inv_two_pow_iff.mpr fun p hp ↦ by
          simpa only [z2ConfigEquiv_apply, AddEquiv.symm_apply_apply] using
            hagree (z2CoordEquiv p) (z2CoordEquiv_mem_zdBox_iff.mpr hp)
      rw [z2ChebyshevDist_eq_inv_two_pow_of_ne hne] at hbox_z2; exact lt_irrefl _ hbox_z2
    · have hr_lt := (pow_lt_pow_iff_right_of_lt_one₀ hh0 hh1).mp hgt
      let R := zdFirstDiffRadius (z2ConfigEquiv A x) (z2ConfigEquiv A y)
      have hbox_z2 : z2ChebyshevDist x y < (1 / 2 : ℝ) ^ R := by
        rw [z2ChebyshevDist_eq_inv_two_pow_of_ne hne]
        exact (pow_lt_pow_iff_right_of_lt_one₀ hh0 hh1).mpr hr_lt
      have hagree := z2ChebyshevDist_lt_inv_two_pow_iff.mp hbox_z2
      have hbox_zd : zdChebyshevDist (z2ConfigEquiv A x) (z2ConfigEquiv A y) < (1 / 2 : ℝ) ^ R :=
        zdChebyshevDist_lt_inv_two_pow_iff.mpr fun u hu ↦
          hagree _ (z2CoordEquiv_symm_mem_z2Box_iff.mpr hu)
      rw [zdChebyshevDist_eq_inv_two_pow_of_ne hne'] at hbox_zd; exact lt_irrefl _ hbox_zd

private def conjZ2ToZd {A : Type*} (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)) :
    ((Fin 2 → ℤ) → A) → ((Fin 2 → ℤ) → A) :=
  fun y ↦ z2ConfigEquiv A (F ((z2ConfigEquiv A).symm y))

private lemma conjZ2ToZd_iterate_z2ConfigEquiv {A : Type*} (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A))
    (n : ℕ) (x : (ℤ × ℤ) → A) :
    (conjZ2ToZd F)^[n] (z2ConfigEquiv A x) = z2ConfigEquiv A (F^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (conjZ2ToZd F)^[n] (z2ConfigEquiv A (F ((z2ConfigEquiv A).symm (z2ConfigEquiv A x)))) = _
    rw [Equiv.symm_apply_apply, ih]

private def z2PatToZd {A : Type*} {k l : ℕ} (w : Fin k × Fin l → A) :
    (∀ d : Fin 2, Fin (if d = 0 then k else l)) → A := fun idx ↦ w (idx 0, idx 1)

private def zdPatToZ2 {A : Type*} {sz : Fin 2 → ℕ} (w : (∀ d : Fin 2, Fin (sz d)) → A) :
    Fin (sz 0) × Fin (sz 1) → A := fun p ↦ w (fun | 0 => p.1 | 1 => p.2)

private lemma z2ConfigEquiv_mem_zdRectCylinder_zero_iff {A : Type*} {k l : ℕ}
    {w : Fin k × Fin l → A} {x : (ℤ × ℤ) → A} :
    z2ConfigEquiv A x ∈ zdRectCylinder 0 (z2PatToZd w) ↔ x ∈ z2RectCylinder (0, 0) w := by
  rw [mem_zdRectCylinder_iff, mem_z2RectCylinder_iff]
  refine ⟨fun h i j ↦ h (fun | 0 => i | 1 => j), fun h idx ↦ ?_⟩
  simpa only [z2ConfigEquiv_apply, Pi.zero_apply, zero_add, z2CoordEquiv_symm_apply,
    z2PatToZd] using h (idx 0) (idx 1)

private lemma z2ConfigEquiv_symm_mem_z2RectCylinder_zero_iff {A : Type*} {sz : Fin 2 → ℕ}
    {w : (∀ d : Fin 2, Fin (sz d)) → A} {y : (Fin 2 → ℤ) → A} :
    (z2ConfigEquiv A).symm y ∈ z2RectCylinder (0, 0) (zdPatToZ2 w) ↔ y ∈ zdRectCylinder 0 w := by
  rw [mem_z2RectCylinder_iff, mem_zdRectCylinder_iff]
  refine ⟨fun h idx ↦ ?_, fun h i j ↦ ?_⟩
  · have h' := h (idx 0) (idx 1)
    simp only [z2ConfigEquiv_symm_apply, zero_add, zdPatToZ2] at h'
    have hlhs : (fun d : Fin 2 ↦ (0 : Fin 2 → ℤ) d + ((idx d : ℕ) : ℤ)) =
        z2CoordEquiv ((idx 0 : ℤ), (idx 1 : ℤ)) := funext fun d ↦ by fin_cases d <;> simp
    have hrhs : (fun | (0 : Fin 2) => idx 0 | 1 => idx 1) = idx :=
      funext fun d ↦ by fin_cases d <;> rfl
    rw [hlhs, h', hrhs]
  · let idx : ∀ d : Fin 2, Fin (sz d) := fun | 0 => i | 1 => j
    have h' := h idx; simp only [Pi.zero_apply, zero_add] at h'
    have hlhs : z2CoordEquiv ((0, 0).1 + (i.1 : ℤ), (0, 0).2 + (j.1 : ℤ)) =
        (fun d : Fin 2 ↦ ((idx d : ℕ) : ℤ)) := funext fun d ↦ by fin_cases d <;> simp [idx]
    rw [z2ConfigEquiv_symm_apply, hlhs, h', zdPatToZ2]

private lemma isBlockingZdPattern_conjZ2ToZd_iff {A : Type*} {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)}
    {r s p q k l : ℕ} {w : Fin k × Fin l → A} :
    IsBlockingZdPattern (conjZ2ToZd F) (fun d ↦ if d = 0 then r else s)
      (fun d ↦ if d = 0 then p else q) (z2PatToZd w) ↔ IsBlockingZ2Pattern F r s p q w := by
  rw [isBlockingZdPattern_iff, isBlockingZ2Pattern_iff, Fin.forall_fin_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  refine ⟨fun ⟨⟨hpr, hqs⟩, h⟩ ↦ ⟨hpr, hqs, fun x hx y hy n i j hi hj ↦ ?_⟩,
    fun ⟨hpr, hqs, h⟩ ↦ ⟨⟨hpr, hqs⟩, fun x hx y hy n u hu ↦ ?_⟩⟩
  · have h' := h (z2ConfigEquiv A x) (z2ConfigEquiv_mem_zdRectCylinder_zero_iff.mpr hx)
      (z2ConfigEquiv A y) (z2ConfigEquiv_mem_zdRectCylinder_zero_iff.mpr hy)
      n (z2CoordEquiv (p + i, q + j)) (Fin.forall_fin_two.mpr ⟨by simp; omega, by simp; omega⟩)
    simpa only [conjZ2ToZd_iterate_z2ConfigEquiv, z2ConfigEquiv_apply,
      AddEquiv.symm_apply_apply] using h'
  · obtain ⟨hu0, hu1⟩ := Fin.forall_fin_two.mp hu
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hu0 hu1
    let i : ℕ := (u 0 - p).toNat; let j : ℕ := (u 1 - q).toNat
    have h' := h ((z2ConfigEquiv A).symm x)
      (by rwa [← z2ConfigEquiv_mem_zdRectCylinder_zero_iff, Equiv.apply_symm_apply])
      ((z2ConfigEquiv A).symm y)
      (by rwa [← z2ConfigEquiv_mem_zdRectCylinder_zero_iff, Equiv.apply_symm_apply])
      n i j (by dsimp [i]; omega) (by dsimp [j]; omega)
    have hiter_x := conjZ2ToZd_iterate_z2ConfigEquiv F n ((z2ConfigEquiv A).symm x)
    have hiter_y := conjZ2ToZd_iterate_z2ConfigEquiv F n ((z2ConfigEquiv A).symm y)
    rw [Equiv.apply_symm_apply] at hiter_x hiter_y
    rw [hiter_x, hiter_y, z2ConfigEquiv_apply, z2ConfigEquiv_apply, z2CoordEquiv_symm_apply,
      show (u 0, u 1) = ((p : ℤ) + (i : ℤ), (q : ℤ) + (j : ℤ)) from
        Prod.ext (by dsimp [i]; omega) (by dsimp [j]; omega)]
    exact h'

section Z2MetricBridge

attribute [local instance] z2ShiftMetricSpace zdShiftMetricSpace

private lemma isSensitiveWith_conjZ2ToZd_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {ε : ℝ} {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} :
    IsSensitiveWith (conjZ2ToZd F) ε ↔ IsSensitiveWith F ε := by
  rw [isSensitiveWith_iff, isSensitiveWith_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x δ hδ ↦ ?_, fun h x δ hδ ↦ ?_⟩
  · obtain ⟨y, hyδ, n, hyn⟩ := h (z2ConfigEquiv A x) δ hδ
    refine ⟨(z2ConfigEquiv A).symm y, ?_, n, ?_⟩
    · rwa [z2ShiftMetricSpace_dist_eq, ← zdChebyshevDist_z2ConfigEquiv, Equiv.apply_symm_apply,
        ← zdShiftMetricSpace_dist_eq]
    · have hiter := conjZ2ToZd_iterate_z2ConfigEquiv F n ((z2ConfigEquiv A).symm y)
      rw [Equiv.apply_symm_apply] at hiter
      rwa [z2ShiftMetricSpace_dist_eq, ← zdChebyshevDist_z2ConfigEquiv,
        ← conjZ2ToZd_iterate_z2ConfigEquiv, ← hiter, ← zdShiftMetricSpace_dist_eq]
  · obtain ⟨y, hyδ, n, hyn⟩ := h ((z2ConfigEquiv A).symm x) δ hδ
    refine ⟨z2ConfigEquiv A y, ?_, n, ?_⟩
    · rwa [zdShiftMetricSpace_dist_eq, ← Equiv.apply_symm_apply (z2ConfigEquiv A) x,
        zdChebyshevDist_z2ConfigEquiv, ← z2ShiftMetricSpace_dist_eq]
    · have hiter := conjZ2ToZd_iterate_z2ConfigEquiv F n ((z2ConfigEquiv A).symm x)
      rw [Equiv.apply_symm_apply] at hiter
      rwa [zdShiftMetricSpace_dist_eq, hiter, conjZ2ToZd_iterate_z2ConfigEquiv,
        zdChebyshevDist_z2ConfigEquiv, ← z2ShiftMetricSpace_dist_eq]

private lemma isSensitive_conjZ2ToZd_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} :
    IsSensitive (conjZ2ToZd F) ↔ IsSensitive F :=
  exists_congr fun _ ↦ isSensitiveWith_conjZ2ToZd_iff

private lemma isEquicontinuousAt_conjZ2ToZd_iff {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} {x : (ℤ × ℤ) → A} :
    IsEquicontinuousAt (conjZ2ToZd F) (z2ConfigEquiv A x) ↔ IsEquicontinuousAt F x := by
  rw [isEquicontinuousAt_iff_dist, isEquicontinuousAt_iff_dist]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    ⟨fun h y hy n ↦ ?_, fun h y hy n ↦ ?_⟩
  · have hy' : dist (z2ConfigEquiv A x) (z2ConfigEquiv A y) < δ := by
      rwa [zdShiftMetricSpace_dist_eq, zdChebyshevDist_z2ConfigEquiv, ← z2ShiftMetricSpace_dist_eq]
    have hn := h (z2ConfigEquiv A y) hy' n
    rwa [zdShiftMetricSpace_dist_eq, conjZ2ToZd_iterate_z2ConfigEquiv,
      conjZ2ToZd_iterate_z2ConfigEquiv, zdChebyshevDist_z2ConfigEquiv,
      ← z2ShiftMetricSpace_dist_eq] at hn
  · have hy' : dist x ((z2ConfigEquiv A).symm y) < δ := by
      rwa [z2ShiftMetricSpace_dist_eq, ← zdChebyshevDist_z2ConfigEquiv, Equiv.apply_symm_apply,
        ← zdShiftMetricSpace_dist_eq]
    have hn := h ((z2ConfigEquiv A).symm y) hy' n
    have hiter := conjZ2ToZd_iterate_z2ConfigEquiv F n ((z2ConfigEquiv A).symm y)
    rw [Equiv.apply_symm_apply] at hiter
    rwa [zdShiftMetricSpace_dist_eq, conjZ2ToZd_iterate_z2ConfigEquiv, hiter,
      zdChebyshevDist_z2ConfigEquiv, ← z2ShiftMetricSpace_dist_eq]

private lemma homeomorph_preimage_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {S : Set Y} (hS : Dense S) : Dense (h ⁻¹' S) := by
  rw [dense_iff_inter_open] at hS ⊢
  intro V hV ⟨x, hx⟩
  obtain ⟨_, ⟨z, hzV, rfl⟩, hyS⟩ := hS (h '' V) (h.isOpenMap V hV) ⟨h x, ⟨x, hx, rfl⟩⟩
  exact ⟨z, hzV, hyS⟩

private lemma isAlmostEquicontinuous_conjZ2ToZd_iff {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} :
    IsAlmostEquicontinuous (conjZ2ToZd F) ↔ IsAlmostEquicontinuous F := by
  rw [isAlmostEquicontinuous_iff_exists_iInter_dense_isOpen,
    isAlmostEquicontinuous_iff_exists_iInter_dense_isOpen]
  let e := z2ConfigHomeomorph A
  refine ⟨fun ⟨U, hU, hSub⟩ ↦ ⟨fun n ↦ e ⁻¹' U n, fun n ↦
      ⟨(hU n).1.preimage e.continuous, homeomorph_preimage_dense e (hU n).2⟩, fun x hx ↦ ?_⟩,
    fun ⟨U, hU, hSub⟩ ↦ ⟨fun n ↦ e.symm ⁻¹' U n, fun n ↦
      ⟨(hU n).1.preimage e.symm.continuous, homeomorph_preimage_dense e.symm (hU n).2⟩,
      fun y hy ↦ ?_⟩⟩
  · have hmem : e x ∈ equicontinuityPoints (conjZ2ToZd F) :=
      hSub (Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hx n)
    rwa [mem_equicontinuityPoints_iff, coe_z2ConfigHomeomorph,
      isEquicontinuousAt_conjZ2ToZd_iff] at hmem
  · have hmem : e.symm y ∈ equicontinuityPoints F :=
      hSub (Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hy n)
    rwa [mem_equicontinuityPoints_iff, ← isEquicontinuousAt_conjZ2ToZd_iff,
      coe_z2ConfigHomeomorph_symm, Equiv.apply_symm_apply] at hmem

/-- Every non-sensitive shift-commuting self-map `F` on `(ℤ × ℤ) → A` over a nonempty discrete
alphabet admits an `(r, r)`-blocking pattern for every `r : ℕ`. -/
theorem admitsBlockingZ2Pattern_of_not_isSensitive {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] (r : ℕ) {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)}
    (hcomm : ∀ (v : ℤ × ℤ) (x : (ℤ × ℤ) → A), F (shift v x) = shift v (F x))
    (hns : ¬ IsSensitive F) : AdmitsBlockingZ2Pattern r r F := by
  have hcomm_zd : ∀ (u : Fin 2 → ℤ) (y : (Fin 2 → ℤ) → A),
      conjZ2ToZd F (shift u y) = shift u (conjZ2ToZd F y) := fun u y ↦ by
    dsimp only [conjZ2ToZd]
    rw [z2ConfigEquiv_symm_shift, hcomm, z2ConfigEquiv_shift, AddEquiv.apply_symm_apply]
  have hns_zd : ¬ IsSensitive (conjZ2ToZd F) := mt isSensitive_conjZ2ToZd_iff.mp hns
  obtain ⟨sz, w, off, hsz, hoff, hiter⟩ :=
    admitsBlockingZdPattern_of_not_isSensitive r hcomm_zd hns_zd
  refine ⟨sz 0, sz 1, zdPatToZ2 w, off 0, off 1, hsz 0, hsz 1, hoff 0, hoff 1,
    fun x hx y hy n i j hi hj ↦ ?_⟩
  have h' := hiter (z2ConfigEquiv A x)
    (by rwa [← z2ConfigEquiv_symm_mem_z2RectCylinder_zero_iff, Equiv.symm_apply_apply])
    (z2ConfigEquiv A y)
    (by rwa [← z2ConfigEquiv_symm_mem_z2RectCylinder_zero_iff, Equiv.symm_apply_apply])
    n (z2CoordEquiv (off 0 + i, off 1 + j))
    (Fin.forall_fin_two.mpr ⟨by simp; omega, by simp; omega⟩)
  simpa only [conjZ2ToZd_iterate_z2ConfigEquiv, z2ConfigEquiv_apply,
    AddEquiv.symm_apply_apply] using h'

/-- **Burkhead's Fully Blocking Theorem** on `(ℤ × ℤ) → A`: if a two-dimensional sliding-block code
on `z2Box r` over a discrete alphabet `A` admits a `k × k` fully blocking pattern `w` with `r ≤ k`,
then it is almost equicontinuous. -/
theorem isAlmostEquicontinuous_of_isFullyBlockingZ2Pattern {r k : ℕ} {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] (hrk : r ≤ k)
    (f : (z2Box r → A) → A) (w : Fin k × Fin k → A)
    (hw : IsFullyBlockingZ2Pattern (slidingBlockCode (z2Box r) f) w) :
    IsAlmostEquicontinuous (slidingBlockCode (z2Box r) f) := by
  rw [← isAlmostEquicontinuous_conjZ2ToZd_iff]
  have hconj : conjZ2ToZd (slidingBlockCode (z2Box r) f) =
      slidingBlockCode (zdBox 2 r) (fun blk ↦ f (blk ∘ z2BoxEquivZdBox r)) := by
    ext y u; dsimp only [conjZ2ToZd]
    rw [z2ConfigEquiv_slidingBlockCode, Equiv.apply_symm_apply]
  have h0 : (0 : Fin 2 → ℕ) = fun d ↦ if d = 0 then 0 else 0 := funext fun d ↦ by simp
  have hw_zd : IsFullyBlockingZdPattern (conjZ2ToZd (slidingBlockCode (z2Box r) f)) (z2PatToZd w) :=
    by rw [isFullyBlockingZdPattern_def, h0]; exact isBlockingZdPattern_conjZ2ToZd_iff.mpr hw
  rw [hconj] at hw_zd ⊢
  refine isAlmostEquicontinuous_of_isFullyBlockingZdPattern hrk _ (fun idx ↦ w (idx 0, idx 1)) ?_
  rw [isFullyBlockingZdPattern_iff] at hw_zd ⊢
  intro x hx y hy n idx
  have hx0 : x ∈ zdRectCylinder 0 (z2PatToZd w) := fun idx1 ↦ by
    simpa [z2PatToZd] using
      hx (fun d ↦ ⟨(idx1 d).1, by have := (idx1 d).2; split_ifs at this <;> exact this⟩)
  have hy0 : y ∈ zdRectCylinder 0 (z2PatToZd w) := fun idx1 ↦ by
    simpa [z2PatToZd] using
      hy (fun d ↦ ⟨(idx1 d).1, by have := (idx1 d).2; split_ifs at this <;> exact this⟩)
  exact hw_zd x hx0 y hy0 n (fun d ↦ ⟨(idx d).1, by split_ifs <;> exact (idx d).2⟩)

end Z2MetricBridge

/-! ### 3. Higher-dimensional counterexample: zero-offset `(1, 1)`-blocking vs. sensitivity -/

/-- Local rule on `z2Box 1 → Fin 4` for `routingBlockerCA`: the `/ 2` bit outputs `1` (state `2`)
iff `(0, 0)` has `/ 2 = 1` and `(1, 0)` has `/ 2 = 0`; otherwise the `% 2` bit is routed from
`(0, 1)` when `(0, 1)` has `/ 2 = 0` and from `(1, 1)` when `(0, 1)` has `/ 2 = 1`. -/
def routingBlockerLocalRule (blk : z2Box 1 → Fin 4) : Fin 4 :=
  if (blk ⟨(0, 0), by simp⟩).1 / 2 = 1 ∧ (blk ⟨(1, 0), by simp⟩).1 / 2 = 0 then 2
  else if (blk ⟨(0, 1), by simp⟩).1 / 2 = 0 then ⟨(blk ⟨(0, 1), by simp⟩).1 % 2, by omega⟩
  else ⟨(blk ⟨(1, 1), by simp⟩).1 % 2, by omega⟩

theorem routingBlockerLocalRule_def (blk : z2Box 1 → Fin 4) :
    routingBlockerLocalRule blk =
      if (blk ⟨(0, 0), by simp⟩).1 / 2 = 1 ∧ (blk ⟨(1, 0), by simp⟩).1 / 2 = 0 then 2
      else if (blk ⟨(0, 1), by simp⟩).1 / 2 = 0 then ⟨(blk ⟨(0, 1), by simp⟩).1 % 2, by omega⟩
      else ⟨(blk ⟨(1, 1), by simp⟩).1 % 2, by omega⟩ := rfl

/-- Radius-`1` cellular automaton on `(ℤ × ℤ) → Fin 4` admitting a `2 × 2` zero-offset
`(1, 1)`-blocking pattern while being sensitive to initial conditions. -/
def routingBlockerCA (x : (ℤ × ℤ) → Fin 4) : (ℤ × ℤ) → Fin 4 :=
  fun p ↦
    if (x (p.1, p.2)).1 / 2 = 1 ∧ (x (p.1 + 1, p.2)).1 / 2 = 0 then 2
    else if (x (p.1, p.2 + 1)).1 / 2 = 0 then ⟨(x (p.1, p.2 + 1)).1 % 2, by omega⟩
    else ⟨(x (p.1 + 1, p.2 + 1)).1 % 2, by omega⟩

theorem routingBlockerCA_def (x : (ℤ × ℤ) → Fin 4) :
    routingBlockerCA x = fun p ↦
      if (x (p.1, p.2)).1 / 2 = 1 ∧ (x (p.1 + 1, p.2)).1 / 2 = 0 then 2
      else if (x (p.1, p.2 + 1)).1 / 2 = 0 then ⟨(x (p.1, p.2 + 1)).1 % 2, by omega⟩
      else ⟨(x (p.1 + 1, p.2 + 1)).1 % 2, by omega⟩ := rfl

@[simp, grind =]
theorem routingBlockerCA_apply (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    routingBlockerCA x p =
      if (x (p.1, p.2)).1 / 2 = 1 ∧ (x (p.1 + 1, p.2)).1 / 2 = 0 then 2
      else if (x (p.1, p.2 + 1)).1 / 2 = 0 then ⟨(x (p.1, p.2 + 1)).1 % 2, by omega⟩
      else ⟨(x (p.1 + 1, p.2 + 1)).1 % 2, by omega⟩ := rfl

/-- `routingBlockerCA` coincides with the sliding-block code of `routingBlockerLocalRule`. -/
theorem routingBlockerCA_eq_slidingBlockCode :
    routingBlockerCA = slidingBlockCode (z2Box 1) routingBlockerLocalRule := by
  ext x ⟨i, j⟩
  simp only [routingBlockerCA_apply, slidingBlockCode_apply, routingBlockerLocalRule_def,
    Prod.mk_add_mk, add_zero]

/-- `2 × 2` pattern on `Fin 2 × Fin 2 → Fin 4` equal to `2` at `(0, 0)` and `0` elsewhere. -/
def routingBlockerPat : Fin 2 × Fin 2 → Fin 4 := fun p ↦ if p = (0, 0) then 2 else 0

theorem routingBlockerPat_def :
    routingBlockerPat = fun p : Fin 2 × Fin 2 ↦ if p = (0, 0) then (2 : Fin 4) else 0 := rfl

@[simp, grind =] theorem routingBlockerPat_apply (p : Fin 2 × Fin 2) :
    routingBlockerPat p = if p = (0, 0) then 2 else 0 := rfl

private lemma div_two_routingBlockerCA_apply (x : (ℤ × ℤ) → Fin 4) (i j : ℤ) :
    (routingBlockerCA x (i, j)).1 / 2 =
      if (x (i, j)).1 / 2 = 1 ∧ (x (i + 1, j)).1 / 2 = 0 then 1 else 0 := by
  rw [routingBlockerCA_apply]; dsimp only
  split_ifs
  · rfl
  · change ((x (i, j + 1)).1 % 2) / 2 = 0; omega
  · change ((x (i + 1, j + 1)).1 % 2) / 2 = 0; omega

private lemma mod_two_routingBlockerCA_apply (x : (ℤ × ℤ) → Fin 4) (i j : ℤ) :
    (routingBlockerCA x (i, j)).1 % 2 =
      if (x (i, j)).1 / 2 = 1 ∧ (x (i + 1, j)).1 / 2 = 0 then 0
      else if (x (i, j + 1)).1 / 2 = 0 then (x (i, j + 1)).1 % 2
      else (x (i + 1, j + 1)).1 % 2 := by
  rw [routingBlockerCA_apply]; dsimp only
  split_ifs
  · rfl
  · change ((x (i, j + 1)).1 % 2) % 2 = (x (i, j + 1)).1 % 2; omega
  · change ((x (i + 1, j + 1)).1 % 2) % 2 = (x (i + 1, j + 1)).1 % 2; omega

private lemma div_two_routingBlockerCA_iterate_succ (x : (ℤ × ℤ) → Fin 4) (t : ℕ) (i j : ℤ) :
    (routingBlockerCA^[t + 1] x (i, j)).1 / 2 = (routingBlockerCA x (i, j)).1 / 2 := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', div_two_routingBlockerCA_apply, ih i j, ih (i + 1) j,
      div_two_routingBlockerCA_apply x i j, div_two_routingBlockerCA_apply x (i + 1) j]
    by_cases h1 : (x (i, j)).1 / 2 = 1 <;> by_cases h2 : (x (i + 1, j)).1 / 2 = 0 <;>
      by_cases h3 : (x (i + 1 + 1, j)).1 / 2 = 0 <;> simp [h1, h2, h3]

private lemma routingBlockerCA_iterate_origin_eq_two {x : (ℤ × ℤ) → Fin 4}
    (hx : x ∈ z2RectCylinder (0, 0) routingBlockerPat) (n : ℕ) :
    routingBlockerCA^[n] x (0, 0) = 2 := by
  have hx00 : x (0, 0) = 2 := by simpa using hx 0 0
  have hx10 : x (1, 0) = 0 := by simpa using hx 1 0
  rcases n with _ | t
  · exact hx00
  · have h1 : routingBlockerCA x (0, 0) = 2 := by simp [routingBlockerCA_apply, hx00, hx10]
    have hdiv : (routingBlockerCA^[t + 1] x (0, 0)).1 / 2 = 1 := by
      rw [div_two_routingBlockerCA_iterate_succ, h1]; rfl
    have hmod : (routingBlockerCA^[t + 1] x (0, 0)).1 % 2 = 0 := by
      rcases t with _ | s
      · rw [Function.iterate_one, h1]; rfl
      · rw [Function.iterate_succ_apply' routingBlockerCA (s + 1), mod_two_routingBlockerCA_apply]
        have hd0 : (routingBlockerCA^[s + 1] x (0, 0)).1 / 2 = 1 := by
          rw [div_two_routingBlockerCA_iterate_succ, h1]; rfl
        have hd1 : (routingBlockerCA^[s + 1] x (0 + 1, 0)).1 / 2 = 0 := by
          rw [div_two_routingBlockerCA_iterate_succ, div_two_routingBlockerCA_apply, zero_add,
            hx10]; simp
        rw [ite_eq_left ⟨hd0, hd1⟩]
    exact Fin.ext (by omega)

/-- `routingBlockerPat` (`2 × 2`, `k = l = 2 ≥ r = 1`) is a `(1, 1)`-blocking pattern at offset
`(0, 0)` for `routingBlockerCA`. -/
theorem isBlockingZ2Pattern_routingBlockerPat :
    IsBlockingZ2Pattern routingBlockerCA 1 1 0 0 routingBlockerPat := by
  refine ⟨by omega, by omega, fun x hx y hy n i j hi hj ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  simp only [Nat.cast_zero, add_zero]
  rw [routingBlockerCA_iterate_origin_eq_two hx n, routingBlockerCA_iterate_origin_eq_two hy n]

/-- `routingBlockerCA` admits a `(1, 1)`-blocking pattern. -/
theorem admitsBlockingZ2Pattern_routingBlockerCA :
    AdmitsBlockingZ2Pattern 1 1 routingBlockerCA :=
  ⟨2, 2, routingBlockerPat, 0, 0, by omega, by omega, isBlockingZ2Pattern_routingBlockerPat⟩

private def flipLowBit (a : Fin 4) : Fin 4 := ⟨2 * (a.1 / 2) + (1 - a.1 % 2), by omega⟩
private lemma div_two_flipLowBit (a : Fin 4) : (flipLowBit a).1 / 2 = a.1 / 2 := by
  fin_cases a <;> rfl
private lemma mod_two_flipLowBit_ne (a : Fin 4) : (flipLowBit a).1 % 2 ≠ a.1 % 2 := by
  fin_cases a <;> decide

private def routingColSeq (z₁ : (ℤ × ℤ) → Fin 4) (i₀ : ℤ) : ℕ → ℤ
  | 0 => i₀
  | k + 1 =>
    let ik := routingColSeq z₁ i₀ k
    if (z₁ (ik, (k : ℤ) + 1)).1 / 2 = 0 then ik else ik + 1

private lemma div_two_routingBlockerCA_adj_zero (x : (ℤ × ℤ) → Fin 4) (i j : ℤ) :
    (routingBlockerCA x (i, j)).1 / 2 = 0 ∨ (routingBlockerCA x (i + 1, j)).1 / 2 = 0 := by
  rw [div_two_routingBlockerCA_apply, div_two_routingBlockerCA_apply]; split_ifs <;> omega

private lemma routingColSeq_div_two_eq_zero {x : (ℤ × ℤ) → Fin 4} {i₀ : ℤ}
    (hi₀ : (routingBlockerCA x (i₀, 0)).1 / 2 = 0) (k : ℕ) :
    (routingBlockerCA x (routingColSeq (routingBlockerCA x) i₀ k, (k : ℤ))).1 / 2 = 0 := by
  induction k with
  | zero => exact hi₀
  | succ k _ =>
    have hstep : routingColSeq (routingBlockerCA x) i₀ (k + 1) =
        if (routingBlockerCA x (routingColSeq (routingBlockerCA x) i₀ k, (k : ℤ) + 1)).1 / 2 = 0
        then routingColSeq (routingBlockerCA x) i₀ k
        else routingColSeq (routingBlockerCA x) i₀ k + 1 := rfl
    rw [hstep, show (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 by omega]
    by_cases h :
        (routingBlockerCA x (routingColSeq (routingBlockerCA x) i₀ k, (k : ℤ) + 1)).1 / 2 = 0
    · rwa [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (div_two_routingBlockerCA_adj_zero x _ ((k : ℤ) + 1)).resolve_left h

private lemma routingBlockerCA_div_two_congr {x y : (ℤ × ℤ) → Fin 4}
    (hdiv : ∀ p, (x p).1 / 2 = (y p).1 / 2) (t : ℕ) (p : ℤ × ℤ) :
    (routingBlockerCA^[t] x p).1 / 2 = (routingBlockerCA^[t] y p).1 / 2 := by
  rcases t with _ | s
  · exact hdiv p
  · obtain ⟨i, j⟩ := p
    rw [div_two_routingBlockerCA_iterate_succ, div_two_routingBlockerCA_iterate_succ,
      div_two_routingBlockerCA_apply, div_two_routingBlockerCA_apply, hdiv (i, j), hdiv (i + 1, j)]

private lemma routingBlockerCA_mod_two_propagate {x y : (ℤ × ℤ) → Fin 4} {i₀ : ℤ} {N : ℕ}
    (hdiv : ∀ p, (x p).1 / 2 = (y p).1 / 2)
    (hi₀ : (routingBlockerCA x (i₀, 0)).1 / 2 = 0)
    (hmod1 : (routingBlockerCA x (routingColSeq (routingBlockerCA x) i₀ N, (N : ℤ))).1 % 2 ≠
      (routingBlockerCA y (routingColSeq (routingBlockerCA x) i₀ N, (N : ℤ))).1 % 2)
    (m : ℕ) (hm : m ≤ N) :
    (routingBlockerCA^[m + 1] x
        (routingColSeq (routingBlockerCA x) i₀ (N - m), ((N - m : ℕ) : ℤ))).1 % 2 ≠
      (routingBlockerCA^[m + 1] y
        (routingColSeq (routingBlockerCA x) i₀ (N - m), ((N - m : ℕ) : ℤ))).1 % 2 := by
  induction m with
  | zero => simpa using hmod1
  | succ m ih =>
    let k := N - (m + 1)
    have hk_def : N - (m + 1) = k := rfl
    have ih' := ih (by omega)
    rw [show N - m = k + 1 by dsimp [k]; omega] at ih'
    rw [hk_def, Function.iterate_succ_apply' routingBlockerCA (m + 1),
      Function.iterate_succ_apply' routingBlockerCA (m + 1),
      mod_two_routingBlockerCA_apply, mod_two_routingBlockerCA_apply]
    let ik := routingColSeq (routingBlockerCA x) i₀ k
    have hdiv_eq := routingBlockerCA_div_two_congr hdiv (m + 1)
    have hdiv_z1 : ∀ a b : ℤ, (routingBlockerCA^[m + 1] x (a, b)).1 / 2 =
        (routingBlockerCA x (a, b)).1 / 2 := fun a b ↦ by
      rcases m with _ | m' <;> [rfl; exact div_two_routingBlockerCA_iterate_succ x (m' + 1) a b]
    rw [← hdiv_eq (ik, (k : ℤ)), ← hdiv_eq (ik + 1, (k : ℤ)), ← hdiv_eq (ik, (k : ℤ) + 1),
      hdiv_z1 ik (k : ℤ), hdiv_z1 (ik + 1) (k : ℤ), hdiv_z1 ik ((k : ℤ) + 1)]
    have hik0 := routingColSeq_div_two_eq_zero hi₀ k
    have hnot_blk : ¬ ((routingBlockerCA x (ik, (k : ℤ))).1 / 2 = 1 ∧
        (routingBlockerCA x (ik + 1, (k : ℤ))).1 / 2 = 0) :=
      fun ⟨h1, _⟩ ↦ by rw [hik0] at h1; omega
    rw [ite_eq_right hnot_blk, ite_eq_right hnot_blk]
    have hik1 : routingColSeq (routingBlockerCA x) i₀ (k + 1) =
        if (routingBlockerCA x (ik, (k : ℤ) + 1)).1 / 2 = 0 then ik else ik + 1 := rfl
    rw [hik1, show (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 by omega] at ih'
    by_cases hc2 : (routingBlockerCA x (ik, (k : ℤ) + 1)).1 / 2 = 0
    · rw [ite_eq_left hc2] at ih' ⊢; rwa [ite_eq_left hc2]
    · rw [ite_eq_right hc2] at ih' ⊢; rwa [ite_eq_right hc2]

section RoutingBlockerSensitivity

attribute [local instance] z2ShiftMetricSpace

/-- Under `z2ShiftMetricSpace (Fin 4)`, `routingBlockerCA` is sensitive with constant `1 / 4`. -/
theorem isSensitiveWith_quarter_routingBlockerCA : IsSensitiveWith routingBlockerCA (1 / 4) := by
  refine ⟨by norm_num, fun x δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨i₀, hi₀_mem, hi₀_div⟩ :
      ∃ i₀ : ℤ, (i₀ = 0 ∨ i₀ = 1) ∧ (routingBlockerCA x (i₀, 0)).1 / 2 = 0 := by
    rcases div_two_routingBlockerCA_adj_zero x 0 0 with h0 | h1
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨1, Or.inr rfl, by simpa using h1⟩
  let iN := routingColSeq (routingBlockerCA x) i₀ N
  let iStar : ℤ := if (x (iN, (N : ℤ) + 1)).1 / 2 = 0 then iN else iN + 1
  let qStar : ℤ × ℤ := (iStar, (N : ℤ) + 1)
  let y : (ℤ × ℤ) → Fin 4 := Function.update x qStar (flipLowBit (x qStar))
  refine ⟨y, ?_, N + 1, ?_⟩
  · rw [dist_comm]
    refine (z2ShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun p hp ↦ ?_).trans hN
    have hp2 : |p.2| ≤ (N : ℤ) := (mem_z2Box_iff.mp hp).2
    rw [abs_le] at hp2
    exact (Function.update_of_ne
      (fun h ↦ by have := congrArg Prod.snd h; dsimp [qStar] at this; omega) _ x).symm
  · have hdiv_xy : ∀ p, (x p).1 / 2 = (y p).1 / 2 := fun p ↦ by
      by_cases hp : p = qStar
      · subst hp; simp [y, div_two_flipLowBit]
      · simp [y, hp]
    have hmod1 : (routingBlockerCA x (iN, (N : ℤ))).1 % 2 ≠
        (routingBlockerCA y (iN, (N : ℤ))).1 % 2 := by
      have hiN_div0 := routingColSeq_div_two_eq_zero hi₀_div N
      have hx_not_blk : ¬ ((x (iN, (N : ℤ))).1 / 2 = 1 ∧ (x (iN + 1, (N : ℤ))).1 / 2 = 0) := by
        rw [div_two_routingBlockerCA_apply] at hiN_div0
        split_ifs at hiN_div0 with hc; exact hc
      rw [mod_two_routingBlockerCA_apply, mod_two_routingBlockerCA_apply,
        ← hdiv_xy (iN, (N : ℤ)), ← hdiv_xy (iN + 1, (N : ℤ)), ← hdiv_xy (iN, (N : ℤ) + 1),
        ite_eq_right hx_not_blk, ite_eq_right hx_not_blk]
      by_cases hc2 : (x (iN, (N : ℤ) + 1)).1 / 2 = 0
      · rw [ite_eq_left hc2, ite_eq_left hc2,
          ← show qStar = (iN, (N : ℤ) + 1) by simp [qStar, iStar, hc2]]
        simpa [y] using (mod_two_flipLowBit_ne (x qStar)).symm
      · rw [ite_eq_right hc2, ite_eq_right hc2,
          ← show qStar = (iN + 1, (N : ℤ) + 1) by simp [qStar, iStar, hc2]]
        simpa [y] using (mod_two_flipLowBit_ne (x qStar)).symm
    have hmod_end := routingBlockerCA_mod_two_propagate hdiv_xy hi₀_div hmod1 N le_rfl
    simp only [Nat.sub_self, Nat.cast_zero] at hmod_end
    have hi₀_box : ((i₀, (0 : ℤ))) ∈ z2Box 1 := by
      rw [mem_z2Box_iff]; rcases hi₀_mem with rfl | rfl <;> simp
    by_contra! hle
    have hlt1 : dist (routingBlockerCA^[N + 1] x) (routingBlockerCA^[N + 1] y) <
        (1 / 2 : ℝ) ^ 1 := by linarith [show (1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]
    exact hmod_end (congrArg (fun a : Fin 4 ↦ a.1 % 2)
      (z2ShiftMetricSpace_dist_lt_inv_two_pow_iff.mp hlt1 (i₀, 0) hi₀_box))

/-- Under `z2ShiftMetricSpace (Fin 4)`, `routingBlockerCA` is sensitive to initial conditions. -/
theorem isSensitive_routingBlockerCA : IsSensitive routingBlockerCA :=
  ⟨1 / 4, isSensitiveWith_quarter_routingBlockerCA⟩

/-- Under `z2ShiftMetricSpace (Fin 4)`, `routingBlockerCA` is not almost equicontinuous. -/
theorem not_isAlmostEquicontinuous_routingBlockerCA : ¬ IsAlmostEquicontinuous routingBlockerCA :=
  fun h ↦ h.not_isSensitive isSensitive_routingBlockerCA

end RoutingBlockerSensitivity

/-- Local rule on `zdBox 2 1 → Fin 4` obtained by pulling back `routingBlockerLocalRule` along
`z2BoxEquivZdBox 1`. -/
def routingBlockerZdLocalRule (blk : zdBox 2 1 → Fin 4) : Fin 4 :=
  routingBlockerLocalRule (blk ∘ z2BoxEquivZdBox 1)

theorem routingBlockerZdLocalRule_def (blk : zdBox 2 1 → Fin 4) :
    routingBlockerZdLocalRule blk = routingBlockerLocalRule (blk ∘ z2BoxEquivZdBox 1) := rfl

/-- Radius-`1` sliding-block code on `(Fin 2 → ℤ) → Fin 4` conjugate to `routingBlockerCA`. -/
def routingBlockerZdCA : ((Fin 2 → ℤ) → Fin 4) → ((Fin 2 → ℤ) → Fin 4) :=
  slidingBlockCode (zdBox 2 1) routingBlockerZdLocalRule

theorem routingBlockerZdCA_def :
    routingBlockerZdCA = slidingBlockCode (zdBox 2 1) routingBlockerZdLocalRule := rfl

private lemma routingBlockerZdCA_eq_conjZ2ToZd :
    routingBlockerZdCA = conjZ2ToZd routingBlockerCA := by
  funext y u; dsimp only [conjZ2ToZd]
  rw [routingBlockerCA_eq_slidingBlockCode, z2ConfigEquiv_slidingBlockCode,
    Equiv.apply_symm_apply, routingBlockerZdCA_def]
  rfl

/-- `2 × 2` pattern on `(Fin 2 → Fin 2) → Fin 4` equal to `2` at `0` and `0` elsewhere. -/
def routingBlockerZdPat (idx : Fin 2 → Fin 2) : Fin 4 := routingBlockerPat (idx 0, idx 1)

theorem routingBlockerZdPat_def (idx : Fin 2 → Fin 2) :
    routingBlockerZdPat idx = routingBlockerPat (idx 0, idx 1) := rfl

@[simp, grind =] theorem routingBlockerZdPat_apply (idx : Fin 2 → Fin 2) :
    routingBlockerZdPat idx = if (idx 0, idx 1) = (0, 0) then 2 else 0 := rfl

/-- `routingBlockerZdPat` (`2 × 2`, `k = 2 ≥ r = 1`) is a `(1, 1)`-blocking pattern at offset `0`
for `routingBlockerZdCA`. -/
theorem isBlockingZdPattern_routingBlockerZdPat :
    IsBlockingZdPattern routingBlockerZdCA (fun _ ↦ 1) 0 routingBlockerZdPat := by
  have hblk : IsBlockingZdPattern (conjZ2ToZd routingBlockerCA)
      (fun d : Fin 2 ↦ if d = 0 then 1 else 1) (fun d : Fin 2 ↦ if d = 0 then 0 else 0)
      (z2PatToZd routingBlockerPat) :=
    isBlockingZdPattern_conjZ2ToZd_iff.mpr isBlockingZ2Pattern_routingBlockerPat
  rw [← routingBlockerZdCA_eq_conjZ2ToZd] at hblk
  rw [isBlockingZdPattern_iff] at hblk ⊢
  refine ⟨fun d ↦ by simp, fun x hx y hy n u hu ↦ ?_⟩
  have hx' : x ∈ zdRectCylinder 0 (z2PatToZd routingBlockerPat) := fun idx ↦ by
    simpa [routingBlockerZdPat_def, z2PatToZd] using
      hx (fun d ↦ ⟨(idx d).1, by have := (idx d).2; split_ifs at this <;> exact this⟩)
  have hy' : y ∈ zdRectCylinder 0 (z2PatToZd routingBlockerPat) := fun idx ↦ by
    simpa [routingBlockerZdPat_def, z2PatToZd] using
      hy (fun d ↦ ⟨(idx d).1, by have := (idx d).2; split_ifs at this <;> exact this⟩)
  exact hblk.2 x hx' y hy' n u (fun d ↦ by simpa using hu d)

section RoutingBlockerZdSensitivity

attribute [local instance] zdShiftMetricSpace

/-- Under `zdShiftMetricSpace 2 (Fin 4)`, `routingBlockerZdCA` is sensitive. -/
theorem isSensitive_routingBlockerZdCA : IsSensitive routingBlockerZdCA := by
  rw [routingBlockerZdCA_eq_conjZ2ToZd, isSensitive_conjZ2ToZd_iff]
  exact isSensitive_routingBlockerCA

/-- Under `zdShiftMetricSpace 2 (Fin 4)`, `routingBlockerZdCA` is not almost equicontinuous,
confirming that a `k × k` (`k ≥ r`) pattern blocking `[0, r)^2` at offset `0` does not imply almost
equicontinuity without full-support blocking (`r = k`). -/
theorem not_isAlmostEquicontinuous_routingBlockerZdCA :
    ¬ IsAlmostEquicontinuous routingBlockerZdCA :=
  fun h ↦ h.not_isSensitive isSensitive_routingBlockerZdCA

end RoutingBlockerZdSensitivity

/-! ### 4. Almost equicontinuity and parameter-regime structure of `languageShiftCA` -/

/-- The `1 × 1` pattern `patThree1x1` (`[3]`) is a fully blocking pattern for
`languageShiftCA Pz Pe` for all threshold parameters `Pz, Pe : ℕ`. -/
theorem isFullyBlockingZ2Pattern_patThree1x1_languageShiftCA (Pz Pe : ℕ) :
    IsFullyBlockingZ2Pattern (languageShiftCA Pz Pe) patThree1x1 := by
  rw [isFullyBlockingZ2Pattern_iff]
  intro x hx y hy n i j; fin_cases i; fin_cases j
  have hx0 : x (0, 0) = 3 := by simpa using hx 0 0
  have hy0 : y (0, 0) = 3 := by simpa using hy 0 0
  change (languageShiftCA Pz Pe)^[n] x (0, 0) = (languageShiftCA Pz Pe)^[n] y (0, 0)
  rw [languageShiftCA_iterate_apply_of_eq_three Pz Pe n hx0,
    languageShiftCA_iterate_apply_of_eq_three Pz Pe n hy0]

section LanguageShiftEquicontinuity

attribute [local instance] z2ShiftMetricSpace

/-- For all threshold parameters `Pz, Pe : ℕ`, `languageShiftCA Pz Pe` is almost equicontinuous
under `z2ShiftMetricSpace (Fin 4)`. -/
theorem isAlmostEquicontinuous_languageShiftCA (Pz Pe : ℕ) :
    IsAlmostEquicontinuous (languageShiftCA Pz Pe) := by
  have hw := isFullyBlockingZ2Pattern_patThree1x1_languageShiftCA Pz Pe
  rw [languageShiftCA_eq_slidingBlockCode] at hw ⊢
  exact isAlmostEquicontinuous_of_isFullyBlockingZ2Pattern le_rfl
    (languageShiftLocalRule Pz Pe) patThree1x1 hw

/-- For all `Pz, Pe : ℕ`, `languageShiftCA Pz Pe` is not sensitive to initial conditions. -/
theorem not_isSensitive_languageShiftCA (Pz Pe : ℕ) : ¬ IsSensitive (languageShiftCA Pz Pe) :=
  (isAlmostEquicontinuous_languageShiftCA Pz Pe).not_isSensitive

/-- The absorbing constant configuration `allThreeConfig` is an equicontinuity point of
`languageShiftCA Pz Pe` for all `Pz, Pe : ℕ`. -/
theorem isEquicontinuousAt_languageShiftCA_allThreeConfig (Pz Pe : ℕ) :
    IsEquicontinuousAt (languageShiftCA Pz Pe) allThreeConfig := by
  rw [isEquicontinuousAt_iff_dist]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(1 / 2 : ℝ) ^ R, by positivity, fun y hy n ↦ ?_⟩
  have hagree := z2ShiftMetricSpace_dist_lt_inv_two_pow_iff.mp hy
  refine (z2ShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun p hp ↦ ?_).trans hR
  have hy3 : y p = 3 := (hagree p hp).symm.trans (allThreeConfig_apply p)
  rw [(isFixedPt_allThreeConfig Pz Pe).iterate n, allThreeConfig_apply,
    languageShiftCA_iterate_apply_of_eq_three Pz Pe n hy3]

/-- At `(Pz, Pe) = (9, 9)`, `languageShiftCA 9 9` is globally equicontinuous. -/
theorem isEquicontinuousIter_languageShiftCA_nine_nine :
    IsEquicontinuousIter (languageShiftCA 9 9) := by
  rw [isEquicontinuousIter_iff]
  intro x; rw [isEquicontinuousAt_iff_dist]
  refine fun ε hε ↦ ⟨ε, hε, fun y hy n ↦ ?_⟩
  rwa [(isFixedPt_languageShiftCA_nine_nine x).iterate n,
    (isFixedPt_languageShiftCA_nine_nine y).iterate n]

/-- At `(Pz, Pe) = (1, 1)`, `allZeroConfig` is not an equicontinuity point of
`languageShiftCA 1 1`. -/
theorem not_isEquicontinuousAt_languageShiftCA_one_one_allZeroConfig :
    ¬ IsEquicontinuousAt (languageShiftCA 1 1) allZeroConfig := by
  rw [isEquicontinuousAt_iff_dist]
  intro heq
  obtain ⟨δ, hδ, hball⟩ := heq 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let q : ℤ × ℤ := ((N : ℤ) + 1, 0)
  let y : (ℤ × ℤ) → Fin 4 := fun p ↦ if p = q then 3 else 0
  have hdist : dist allZeroConfig y < δ := by
    refine (z2ShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun p hp ↦ ?_).trans hN
    have hp1 : |p.1| ≤ (N : ℤ) := (mem_z2Box_iff.mp hp).1
    rw [abs_le] at hp1
    simp [y, show p ≠ q from fun h ↦ by have := congrArg Prod.fst h; dsimp [q] at this; omega]
  have hz_fix : Function.IsFixedPt (languageShiftCA 1 1) allZeroConfig := by
    ext p
    have hs0 : sigmaZero allZeroConfig p = 0 := by simp [sigmaZero_eq_sum_z2Box]
    have hs1 : sigmaOne allZeroConfig p = 0 := by simp [sigmaOne_eq_sum_z2Box]
    simp [languageShiftCA_apply, hs0, hs1]
  have hy_cyl : y ∈ z2RectCylinder q patThree1x1 := by
    rw [mem_z2RectCylinder_iff]; intro i j; fin_cases i; fin_cases j; simp [y, q]
  obtain ⟨m, hm⟩ := mem_attractingBasin_allThreeConfig_iff.mp
    (z2RectCylinder_patThree1x1_subset_attractingBasin_one_one q hy_cyl) (0, 0)
  have hclose := z2ShiftMetricSpace_dist_lt_inv_two_pow_iff.mp
    (by simpa only [pow_zero] using hball y hdist m :
      dist ((languageShiftCA 1 1)^[m] allZeroConfig) ((languageShiftCA 1 1)^[m] y) <
        (1 / 2 : ℝ) ^ 0) (0, 0) (zero_mem_z2Box 0)
  rw [hz_fix.iterate m, allZeroConfig_apply, hm] at hclose
  exact absurd hclose (by decide)

/-- At `(Pz, Pe) = (1, 1)`, `languageShiftCA 1 1` separates `IsAlmostEquicontinuous` from
`IsEquicontinuousIter`. -/
theorem not_isEquicontinuousIter_languageShiftCA_one_one :
    ¬ IsEquicontinuousIter (languageShiftCA 1 1) :=
  fun h ↦ not_isEquicontinuousAt_languageShiftCA_one_one_allZeroConfig (h allZeroConfig)

/-- Joint dynamical regime summary for `languageShiftCA` on `(ℤ × ℤ) → Fin 4` across `(1, 1)`,
`(2, 2)`, `(3, 3)`, `(4, 4)`, and `(9, 9)`: almost equicontinuity, non-sensitivity, and absence of
strictly periodic points hold for all `(Pz, Pe)`, while surjectivity, global equicontinuity,
fixed-point finiteness, and `[3]`-cylinder basin inclusions separate the five parameter regimes. -/
theorem languageShiftCA_regime_summary :
    (∀ Pz Pe : ℕ, IsAlmostEquicontinuous (languageShiftCA Pz Pe) ∧
      ¬ IsSensitive (languageShiftCA Pz Pe) ∧
      ∀ x : (ℤ × ℤ) → Fin 4, ¬ IsStrictlyPeriodic (languageShiftCA Pz Pe) x) ∧
    (¬ Function.Surjective (languageShiftCA 1 1) ∧
      ¬ IsEquicontinuousIter (languageShiftCA 1 1) ∧
      (Function.fixedPoints (languageShiftCA 1 1)).Finite ∧
      z2RectCylinder (0, 0) patThree1x1 ⊆ attractingBasin (languageShiftCA 1 1) allThreeConfig) ∧
    (¬ Function.Surjective (languageShiftCA 2 2) ∧
      (Function.fixedPoints (languageShiftCA 2 2)).Infinite ∧
      z2RectCylinder (0, 0) patThreeHoriz2 ⊆
        attractingBasin (languageShiftCA 2 2) allThreeConfig ∧
      ¬ Function.Surjective (languageShiftCA 3 3) ∧
      (Function.fixedPoints (languageShiftCA 3 3)).Infinite ∧
      z2RectCylinder (0, 0) patThreeHoriz3 ⊆
        attractingBasin (languageShiftCA 3 3) allThreeConfig) ∧
    (¬ Function.Surjective (languageShiftCA 4 4) ∧
      (Function.fixedPoints (languageShiftCA 4 4)).Infinite ∧
      ∀ (pos : ℤ × ℤ) (n m : ℕ) (w : Fin n × Fin m → Fin 4),
        ¬ z2RectCylinder pos w ⊆ attractingBasin (languageShiftCA 4 4) allThreeConfig) ∧
    (Function.Surjective (languageShiftCA 9 9) ∧
      IsEquicontinuousIter (languageShiftCA 9 9) ∧
      attractingBasin (languageShiftCA 9 9) allThreeConfig = {allThreeConfig}) :=
  ⟨fun Pz Pe ↦ ⟨isAlmostEquicontinuous_languageShiftCA Pz Pe,
      not_isSensitive_languageShiftCA Pz Pe,
      not_isStrictlyPeriodic_languageShiftCA Pz Pe⟩,
    ⟨not_surjective_languageShiftCA (by omega) (by omega) (by decide),
      not_isEquicontinuousIter_languageShiftCA_one_one,
      finite_fixedPoints_languageShiftCA_of_le_one le_rfl le_rfl,
      z2RectCylinder_patThree1x1_subset_attractingBasin_one_one (0, 0)⟩,
    ⟨not_surjective_languageShiftCA (by omega) (by omega) (by decide),
      infinite_fixedPoints_languageShiftCA_of_two_le (Or.inl le_rfl),
      z2RectCylinder_patThreeHoriz2_subset_attractingBasin_two_two (0, 0),
      not_surjective_languageShiftCA (by omega) (by omega) (by decide),
      infinite_fixedPoints_languageShiftCA_of_two_le (Or.inl (by omega)),
      z2RectCylinder_patThreeHoriz3_subset_attractingBasin_three_three (0, 0)⟩,
    ⟨not_surjective_languageShiftCA (by omega) (by omega) (by decide),
      infinite_fixedPoints_languageShiftCA_of_two_le (Or.inl (by omega)),
      forall_not_z2RectCylinder_subset_attractingBasin_allThreeConfig_iff.mpr (Or.inl le_rfl)⟩,
    ⟨(surjective_languageShiftCA_iff le_rfl le_rfl).mpr ⟨rfl, rfl⟩,
      isEquicontinuousIter_languageShiftCA_nine_nine,
      attractingBasin_languageShiftCA_nine_nine allThreeConfig⟩⟩

end LanguageShiftEquicontinuity

end Papers.arxiv_2304_01229
