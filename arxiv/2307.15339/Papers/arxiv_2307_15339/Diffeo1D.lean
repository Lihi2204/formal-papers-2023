module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Gong, Shiying Li, Naqib Sad Pathan,
   Mohammad Shifat-E-Rabbi, Gustavo K. Rohde, Abu Hasnat Mohammad Rubaiyat, Sumati Thareja, "The
   Radon Signed Cumulative Distribution Transform and its applications in classification of
   Signed Images", arXiv:2307.15339 (v1), https://arxiv.org/abs/2307.15339. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# One-Dimensional Increasing Bijections and Diffeomorphisms

This module formalizes the one-dimensional strictly increasing bijections and diffeomorphisms
of `ℝ` used in `arXiv:2307.15339v1` under standard Lean axioms, together with their group
structures, order-isomorphism and homeomorphism bridges, convex combinations, and 1D Lebesgue
change-of-variables formulas.

## Main declarations

- `Papers.«arxiv-2307.15339».IncreasingBijection1D`: strictly increasing bijections `ℝ → ℝ`
  with group structure, homeomorphism and order-isomorphism bridges, and convex combinations.
- `Papers.«arxiv-2307.15339».IncreasingDiffeo1D`: differentiable increasing bijections `ℝ → ℝ`
  with strictly positive derivative, group structure, convex combinations, and 1D Lebesgue
  change-of-variables lemmas.
- `Papers.«arxiv-2307.15339».affineDiffeo1D`: positive 1D affine diffeomorphisms
  `t ↦ a * t + c` (`a > 0`).

## Source correspondence

- `arXiv:2307.15339v1`, Section 2.1 (Notation, Table 1):
  increasing 1D diffeomorphism class `\mathcal{T}` (`IncreasingDiffeo1D`) and increasing
  1D bijections (`IncreasingBijection1D`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2307_15339

section IncreasingBijection1D

/-- A strictly increasing bijection `g : ℝ → ℝ` with an explicit inverse `invFun`. -/
structure IncreasingBijection1D where
  /-- Forward map `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Inverse map `ℝ → ℝ`. -/
  invFun : ℝ → ℝ
  /-- Left inverse identity `invFun (toFun x) = x`. -/
  left_inv' : Function.LeftInverse invFun toFun
  /-- Right inverse identity `toFun (invFun y) = y`. -/
  right_inv' : Function.RightInverse invFun toFun
  /-- Strict monotonicity on `ℝ`. -/
  strictMono' : StrictMono toFun

attribute [nolint defsWithUnderscore] IncreasingBijection1D.toFun IncreasingBijection1D.invFun

@[nolint defsWithUnderscore]
instance : FunLike IncreasingBijection1D ℝ ℝ where
  coe := IncreasingBijection1D.toFun
  coe_injective g h hgh := by
    cases g with
    | mk f₁ i₁ l₁ r₁ s₁ =>
      cases h with
      | mk f₂ i₂ l₂ r₂ s₂ =>
        dsimp at hgh
        cases hgh
        have hi : i₁ = i₂ := funext fun y ↦ calc
          i₁ y = i₁ (f₁ (i₂ y)) := by rw [r₂ y]
          _ = i₂ y := l₁ (i₂ y)
        cases hi
        rfl

/-- Extensionality for `IncreasingBijection1D`: equality of underlying functions. -/
@[ext]
theorem IncreasingBijection1D.ext {g h : IncreasingBijection1D} (hgh : ∀ x, g x = h x) :
    g = h :=
  DFunLike.ext g h hgh

/-- Definitional unfolding of `IncreasingBijection1D.toFun`. -/
theorem IncreasingBijection1D.toFun_def (g : IncreasingBijection1D) :
    g.toFun = (g : ℝ → ℝ) := by rfl

/-- Pointwise coercion evaluation of `IncreasingBijection1D`. -/
@[simp, grind =]
theorem IncreasingBijection1D.coe_mk (f i : ℝ → ℝ) (hl : Function.LeftInverse i f)
    (hr : Function.RightInverse i f) (hs : StrictMono f) (x : ℝ) :
    IncreasingBijection1D.mk f i hl hr hs x = f x := by rfl

namespace IncreasingBijection1D

variable (g h : IncreasingBijection1D)

/-- Strictly monotone property of `g : IncreasingBijection1D`. -/
protected theorem strictMono : StrictMono g := g.strictMono'

/-- Monotone property of `g : IncreasingBijection1D`. -/
protected theorem monotone : Monotone g := g.strictMono.monotone

/-- Injectivity of `g : IncreasingBijection1D`. -/
protected theorem injective : Function.Injective g := g.strictMono.injective

/-- Surjectivity of `g : IncreasingBijection1D`. -/
protected theorem surjective : Function.Surjective g := g.right_inv'.surjective

/-- Bijectivity of `g : IncreasingBijection1D`. -/
protected theorem bijective : Function.Bijective g := ⟨g.injective, g.surjective⟩

/-- Order isomorphism `ℝ ≃o ℝ` associated to `g : IncreasingBijection1D`. -/
@[expose, nolint defsWithUnderscore] def toOrderIso : ℝ ≃o ℝ where
  toFun := g.toFun
  invFun := g.invFun
  left_inv := g.left_inv'
  right_inv := g.right_inv'
  map_rel_iff' := g.strictMono.le_iff_le

/-- Definitional unfolding of `IncreasingBijection1D.toOrderIso`. -/
theorem toOrderIso_def :
    g.toOrderIso = ⟨⟨g.toFun, g.invFun, g.left_inv', g.right_inv'⟩, g.strictMono.le_iff_le⟩ := by
  rfl

/-- Pointwise evaluation of `IncreasingBijection1D.toOrderIso`. -/
@[simp, grind =]
theorem toOrderIso_apply (x : ℝ) : g.toOrderIso x = g x := by rfl

/-- Inverse `IncreasingBijection1D` of `g`. -/
@[nolint defsWithUnderscore]
def symm : IncreasingBijection1D where
  toFun := g.invFun
  invFun := g.toFun
  left_inv' := g.right_inv'
  right_inv' := g.left_inv'
  strictMono' := by exact g.toOrderIso.symm.strictMono

/-- Definitional unfolding of `IncreasingBijection1D.symm`. -/
theorem symm_def :
    g.symm = ⟨g.invFun, g.toFun, g.right_inv', g.left_inv', g.toOrderIso.symm.strictMono⟩ := by
  rfl

/-- Pointwise evaluation of `g.symm` equals `g.invFun`. -/
theorem symm_apply (y : ℝ) : g.symm y = g.invFun y := by rfl

/-- Left inverse identity `g.symm (g x) = x`. -/
@[simp, grind =]
theorem symm_apply_apply (x : ℝ) : g.symm (g x) = x := g.left_inv' x

/-- Right inverse identity `g (g.symm y) = y`. -/
@[simp, grind =]
theorem apply_symm_apply (y : ℝ) : g (g.symm y) = y := g.right_inv' y

/-- Inverse of `g.symm` is `g`. -/
@[simp, grind =]
theorem symm_symm : g.symm.symm = g := by rfl

/-- `g.symm` agrees with `g.toOrderIso.symm`. -/
@[simp, grind =]
theorem toOrderIso_symm_apply (y : ℝ) : g.toOrderIso.symm y = g.symm y := by rfl

/-- Equivalence `g x = y ↔ x = g.symm y`. -/
theorem eq_iff_eq_symm (x y : ℝ) : g x = y ↔ x = g.symm y :=
  g.toOrderIso.eq_symm_apply.symm

/-- Equivalence `g x ≤ y ↔ x ≤ g.symm y`. -/
theorem le_iff_le_symm (x y : ℝ) : g x ≤ y ↔ x ≤ g.symm y :=
  g.toOrderIso.le_symm_apply.symm

/-- Equivalence `y ≤ g x ↔ g.symm y ≤ x`. -/
theorem symm_le_iff_le (x y : ℝ) : g.symm y ≤ x ↔ y ≤ g x :=
  g.toOrderIso.symm_apply_le

/-- Equivalence `g x < y ↔ x < g.symm y`. -/
theorem lt_iff_lt_symm (x y : ℝ) : g x < y ↔ x < g.symm y :=
  g.toOrderIso.lt_symm_apply.symm

/-- Equivalence `y < g x ↔ g.symm y < x`. -/
theorem symm_lt_iff_lt (x y : ℝ) : g.symm y < x ↔ y < g x :=
  g.toOrderIso.symm_apply_lt

/-- Homeomorphism `ℝ ≃ₜ ℝ` induced by `g : IncreasingBijection1D`. -/
@[nolint defsWithUnderscore]
def toHomeomorph : ℝ ≃ₜ ℝ := g.toOrderIso.toHomeomorph

/-- Definitional unfolding of `IncreasingBijection1D.toHomeomorph`. -/
theorem toHomeomorph_def : g.toHomeomorph = g.toOrderIso.toHomeomorph := by rfl

/-- Pointwise evaluation of `IncreasingBijection1D.toHomeomorph`. -/
@[simp, grind =]
theorem toHomeomorph_apply (x : ℝ) : g.toHomeomorph x = g x := by rfl

/-- Continuity of `g : IncreasingBijection1D`. -/
protected theorem continuous : Continuous g := g.toHomeomorph.continuous

/-- Continuity of `g.symm : IncreasingBijection1D`. -/
protected theorem symm_continuous : Continuous g.symm := g.toHomeomorph.symm.continuous

/-- Measurability of `g : IncreasingBijection1D`. -/
protected theorem measurable : Measurable g := g.continuous.measurable

/-- Measurability of `g.symm : IncreasingBijection1D`. -/
protected theorem symm_measurable : Measurable g.symm := g.symm_continuous.measurable

/-- Measurable embedding property of `g : IncreasingBijection1D`. -/
protected theorem measurableEmbedding : MeasurableEmbedding g :=
  g.toHomeomorph.measurableEmbedding

/-- Limit `g x → -∞` as `x → -∞`. -/
theorem tendsto_atBot : Tendsto g atBot atBot :=
  tendsto_atBot_atBot.mpr fun b ↦ ⟨g.symm b, fun x hx ↦ (g.le_iff_le_symm x b).mpr hx⟩

/-- Limit `g x → +∞` as `x → +∞`. -/
theorem tendsto_atTop : Tendsto g atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨g.symm b, fun x hx ↦ (g.symm_le_iff_le x b).mp hx⟩

/-- Image of `(-∞, x]` under `g` is `(-∞, g x]`. -/
theorem image_Iic (x : ℝ) : g '' Set.Iic x = Set.Iic (g x) := by
  ext y
  simp only [Set.mem_image, Set.mem_Iic]
  exact ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ g.monotone hz,
    fun hy ↦ ⟨g.symm y, (g.symm_le_iff_le x y).mpr hy, g.apply_symm_apply y⟩⟩

/-- Preimage of `(-∞, y]` under `g` is `(-∞, g.symm y]`. -/
theorem preimage_Iic (y : ℝ) : g ⁻¹' Set.Iic y = Set.Iic (g.symm y) := by
  ext x
  exact g.le_iff_le_symm x y

/-- `g.symm` preserves infima of nonempty bounded-below subsets of `ℝ`. -/
theorem symm_csInf {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    g.symm (sInf S) = sInf (g.symm '' S) := by
  obtain ⟨lb, hlb⟩ := hbdd
  have hbdd' : BddBelow S := ⟨lb, hlb⟩
  have himg_ne : (g.symm '' S).Nonempty := hne.image g.symm
  have himg_bdd : BddBelow (g.symm '' S) :=
    ⟨g.symm lb, fun _ ⟨z, hz, hy⟩ ↦ hy ▸ g.symm.monotone (hlb hz)⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf himg_ne fun _ ⟨z, hz, hy⟩ ↦ hy ▸ g.symm.monotone (csInf_le hbdd' hz)
  · exact (g.le_iff_le_symm (sInf (g.symm '' S)) (sInf S)).mp
      (le_csInf hne fun z hz ↦ (g.le_iff_le_symm (sInf (g.symm '' S)) z).mpr
        (csInf_le himg_bdd ⟨z, hz, rfl⟩))

/-- Identity element of `IncreasingBijection1D`. -/
@[nolint defsWithUnderscore]
def one : IncreasingBijection1D where
  toFun := id
  invFun := id
  left_inv' _ := rfl
  right_inv' _ := rfl
  strictMono' := strictMono_id

/-- Composition `g ∘ h` of two elements of `IncreasingBijection1D`. -/
@[nolint defsWithUnderscore]
def comp (g h : IncreasingBijection1D) : IncreasingBijection1D where
  toFun := g ∘ h
  invFun := h.symm ∘ g.symm
  left_inv' x := by dsimp only [Function.comp_apply]; rw [g.symm_apply_apply, h.symm_apply_apply]
  right_inv' y := by dsimp only [Function.comp_apply]; rw [h.apply_symm_apply, g.apply_symm_apply]
  strictMono' := g.strictMono.comp h.strictMono

@[nolint defsWithUnderscore]
instance : Group IncreasingBijection1D where
  one := one
  mul := comp
  inv := symm
  mul_assoc _ _ _ := by rfl
  one_mul _ := by rfl
  mul_one _ := by rfl
  inv_mul_cancel a := by exact ext fun x ↦ a.symm_apply_apply x

/-- Unfolding of `(1 : IncreasingBijection1D) x`. -/
@[simp, grind =]
theorem one_apply (x : ℝ) : (1 : IncreasingBijection1D) x = x := by rfl

/-- Unfolding of `(g * h) x`. -/
@[simp, grind =]
theorem mul_apply (x : ℝ) : (g * h) x = g (h x) := by rfl

/-- Unfolding of `g⁻¹`. -/
@[simp, grind =]
theorem inv_eq_symm : g⁻¹ = g.symm := by rfl

/-- Inverse of a product `(g * h)⁻¹ = h⁻¹ * g⁻¹`. -/
theorem inv_mul_eq : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h

/-- Pointwise convex combination `lam * g + (1 - lam) * h` in `IncreasingBijection1D` for
`lam ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def convexComb (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : IncreasingBijection1D) : IncreasingBijection1D :=
  let f : ℝ → ℝ := fun x ↦ lam * g x + (1 - lam) * h x
  have hf_strict : StrictMono f := by
    intro x y hxy
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · simp only [f, zero_mul, sub_zero, one_mul, zero_add]
      exact h.strictMono hxy
    · have hterm1 : lam * g x < lam * g y := mul_lt_mul_of_pos_left (g.strictMono hxy) h0'
      have hterm2 : (1 - lam) * h x ≤ (1 - lam) * h y :=
        mul_le_mul_of_nonneg_left (h.monotone hxy.le) (sub_nonneg.mpr h1)
      exact add_lt_add_of_lt_of_le hterm1 hterm2
  have hf_cont : Continuous f := (continuous_const.mul g.continuous).add
    (continuous_const.mul h.continuous)
  have hf_bot : Tendsto f atBot atBot := tendsto_atBot_atBot.mpr fun b ↦
    ⟨min (g.symm b) (h.symm b), fun x hx ↦ by
      have hg_le : g x ≤ b := (g.le_iff_le_symm x b).mpr (hx.trans (min_le_left _ _))
      have hh_le : h x ≤ b := (h.le_iff_le_symm x b).mpr (hx.trans (min_le_right _ _))
      have hsum : lam * g x + (1 - lam) * h x ≤ lam * b + (1 - lam) * b :=
        add_le_add (mul_le_mul_of_nonneg_left hg_le h0)
          (mul_le_mul_of_nonneg_left hh_le (sub_nonneg.mpr h1))
      simpa only [f, sub_mul, one_mul, add_sub_cancel] using hsum⟩
  have hf_top : Tendsto f atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨max (g.symm b) (h.symm b), fun x hx ↦ by
      have hg_ge : b ≤ g x := (g.symm_le_iff_le x b).mp ((le_max_left _ _).trans hx)
      have hh_ge : b ≤ h x := (h.symm_le_iff_le x b).mp ((le_max_right _ _).trans hx)
      have hsum : lam * b + (1 - lam) * b ≤ lam * g x + (1 - lam) * h x :=
        add_le_add (mul_le_mul_of_nonneg_left hg_ge h0)
          (mul_le_mul_of_nonneg_left hh_ge (sub_nonneg.mpr h1))
      simpa only [f, sub_mul, one_mul, add_sub_cancel] using hsum⟩
  let eo : ℝ ≃o ℝ := hf_strict.orderIsoOfSurjective f (hf_cont.surjective hf_top hf_bot)
  { toFun := f
    invFun := eo.symm
    left_inv' := eo.left_inv
    right_inv' := eo.right_inv
    strictMono' := hf_strict }

/-- Definitional unfolding of `IncreasingBijection1D.convexComb`. -/
theorem convexComb_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : IncreasingBijection1D) :
    (convexComb lam h0 h1 g h : ℝ → ℝ) = fun x ↦ lam * g x + (1 - lam) * h x := by rfl

/-- Pointwise evaluation of `IncreasingBijection1D.convexComb`. -/
@[simp, grind =]
theorem convexComb_apply (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : IncreasingBijection1D) (x : ℝ) :
    convexComb lam h0 h1 g h x = lam * g x + (1 - lam) * h x := by rfl

end IncreasingBijection1D

end IncreasingBijection1D

section IncreasingDiffeo1D

/-- A differentiable strictly increasing bijection `g : ℝ → ℝ` with strictly positive derivative
everywhere. -/
structure IncreasingDiffeo1D where
  /-- Forward map `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Inverse map `ℝ → ℝ`. -/
  invFun : ℝ → ℝ
  /-- Left inverse identity `invFun (toFun x) = x`. -/
  left_inv' : Function.LeftInverse invFun toFun
  /-- Right inverse identity `toFun (invFun y) = y`. -/
  right_inv' : Function.RightInverse invFun toFun
  /-- Differentiability on `ℝ`. -/
  differentiable' : Differentiable ℝ toFun
  /-- Strict positivity of the derivative everywhere on `ℝ`. -/
  deriv_pos' : ∀ x, 0 < deriv toFun x

attribute [nolint defsWithUnderscore] IncreasingDiffeo1D.toFun IncreasingDiffeo1D.invFun

@[nolint defsWithUnderscore]
instance : FunLike IncreasingDiffeo1D ℝ ℝ where
  coe := IncreasingDiffeo1D.toFun
  coe_injective g h hgh := by
    cases g with
    | mk f₁ i₁ l₁ r₁ d₁ p₁ =>
      cases h with
      | mk f₂ i₂ l₂ r₂ d₂ p₂ =>
        dsimp at hgh
        cases hgh
        have hi : i₁ = i₂ := funext fun y ↦ calc
          i₁ y = i₁ (f₁ (i₂ y)) := by rw [r₂ y]
          _ = i₂ y := l₁ (i₂ y)
        cases hi
        rfl

/-- Extensionality for `IncreasingDiffeo1D`. -/
@[ext]
theorem IncreasingDiffeo1D.ext {g h : IncreasingDiffeo1D} (hgh : ∀ x, g x = h x) : g = h :=
  DFunLike.ext g h hgh

/-- Definitional unfolding of `IncreasingDiffeo1D.toFun`. -/
theorem IncreasingDiffeo1D.toFun_def (g : IncreasingDiffeo1D) : g.toFun = (g : ℝ → ℝ) := by rfl

/-- Pointwise evaluation of `IncreasingDiffeo1D.mk`. -/
@[simp, grind =]
theorem IncreasingDiffeo1D.coe_mk (f i : ℝ → ℝ) (hl : Function.LeftInverse i f)
    (hr : Function.RightInverse i f) (hd : Differentiable ℝ f)
    (hp : ∀ x, 0 < deriv f x) (x : ℝ) :
    IncreasingDiffeo1D.mk f i hl hr hd hp x = f x := by rfl

namespace IncreasingDiffeo1D

variable (g h : IncreasingDiffeo1D)

/-- Differentiability of `g : IncreasingDiffeo1D`. -/
protected theorem differentiable : Differentiable ℝ g := g.differentiable'

/-- Differentiability of `g` at a point `x : ℝ`. -/
protected theorem differentiableAt (x : ℝ) : DifferentiableAt ℝ g x := g.differentiable x

/-- Continuity of `g : IncreasingDiffeo1D`. -/
protected theorem continuous : Continuous g := g.differentiable.continuous

/-- Strict positivity of `deriv g x`. -/
theorem deriv_pos (x : ℝ) : 0 < deriv g x := g.deriv_pos' x

/-- Strict monotonicity of `g : IncreasingDiffeo1D`. -/
protected theorem strictMono : StrictMono g :=
  strictMono_of_deriv_pos g.deriv_pos

/-- Coercion to `IncreasingBijection1D`. -/
@[nolint defsWithUnderscore]
def toBijection : IncreasingBijection1D where
  toFun := g.toFun
  invFun := g.invFun
  left_inv' := g.left_inv'
  right_inv' := g.right_inv'
  strictMono' := g.strictMono

/-- Definitional unfolding of `IncreasingDiffeo1D.toBijection`. -/
theorem toBijection_def :
    g.toBijection = ⟨g.toFun, g.invFun, g.left_inv', g.right_inv', g.strictMono⟩ := by rfl

/-- Pointwise evaluation of `IncreasingDiffeo1D.toBijection`. -/
@[simp, grind =]
theorem toBijection_apply (x : ℝ) : g.toBijection x = g x := by rfl

/-- Left inverse identity `g.invFun (g x) = x`. -/
@[simp, grind =]
theorem invFun_apply_apply (x : ℝ) : g.invFun (g x) = x := g.left_inv' x

/-- Right inverse identity `g (g.invFun y) = y`. -/
@[simp, grind =]
theorem apply_invFun_apply (y : ℝ) : g (g.invFun y) = y := g.right_inv' y

/-- Inverse `IncreasingDiffeo1D` of `g`. -/
@[nolint defsWithUnderscore]
noncomputable def symm : IncreasingDiffeo1D :=
  have hcont : Continuous g.invFun := g.toBijection.symm_continuous
  have hderiv : ∀ y : ℝ, HasDerivAt g.invFun (deriv g (g.invFun y))⁻¹ y := fun y ↦
    HasDerivAt.of_local_left_inverse hcont.continuousAt (g.differentiableAt _).hasDerivAt
      (g.deriv_pos _).ne' (Eventually.of_forall g.right_inv')
  { toFun := g.invFun
    invFun := g.toFun
    left_inv' := g.right_inv'
    right_inv' := g.left_inv'
    differentiable' := fun y ↦ (hderiv y).differentiableAt
    deriv_pos' := fun y ↦ by
      rw [(hderiv y).deriv]
      exact inv_pos.mpr (g.deriv_pos _) }

/-- Definitional unfolding of `IncreasingDiffeo1D.symm`. -/
theorem symm_def : (g.symm : ℝ → ℝ) = g.invFun := by rfl

/-- Pointwise evaluation of `g.symm`. -/
theorem symm_apply (y : ℝ) : g.symm y = g.invFun y := by rfl

/-- Pointwise evaluation of `g.toBijection.symm` equals `g.symm`. -/
@[simp, grind =]
theorem toBijection_symm_apply (y : ℝ) : g.toBijection.symm y = g.symm y := by rfl

/-- Left inverse identity `g.symm (g x) = x`. -/
@[simp, grind =]
theorem symm_apply_apply (x : ℝ) : g.symm (g x) = x := g.left_inv' x

/-- Right inverse identity `g (g.symm y) = y`. -/
@[simp, grind =]
theorem apply_symm_apply (y : ℝ) : g (g.symm y) = y := g.right_inv' y

/-- Inverse of `g.symm` is `g`. -/
@[simp, grind =]
theorem symm_symm : g.symm.symm = g := by rfl

/-- Continuity of `g.symm`. -/
protected theorem symm_continuous : Continuous g.symm := g.symm.continuous

/-- Derivative formula `(g.symm)'(y) = (g'(g.symm y))⁻¹`. -/
theorem deriv_symm (y : ℝ) : deriv g.symm y = (deriv g (g.symm y))⁻¹ := by
  have hderiv : HasDerivAt g.symm (deriv g (g.symm y))⁻¹ y :=
    HasDerivAt.of_local_left_inverse g.toBijection.symm_continuous.continuousAt
      (g.differentiableAt _).hasDerivAt (g.deriv_pos _).ne' (Eventually.of_forall g.right_inv')
  exact hderiv.deriv

/-- Derivative formula along `g`: `deriv g.symm (g x) * deriv g x = 1`. -/
theorem deriv_symm_mul_deriv (x : ℝ) : deriv g.symm (g x) * deriv g x = 1 := by
  rw [deriv_symm, symm_apply_apply, inv_mul_cancel₀ (g.deriv_pos x).ne']

/-- Identity element of `IncreasingDiffeo1D`. -/
@[nolint defsWithUnderscore]
def one : IncreasingDiffeo1D where
  toFun := id
  invFun := id
  left_inv' _ := rfl
  right_inv' _ := rfl
  differentiable' := differentiable_id
  deriv_pos' _ := by simp

/-- Composition `g ∘ h` of two elements of `IncreasingDiffeo1D`. -/
@[nolint defsWithUnderscore]
noncomputable def comp (g h : IncreasingDiffeo1D) : IncreasingDiffeo1D where
  toFun := g ∘ h
  invFun := h.symm ∘ g.symm
  left_inv' x := by dsimp only [Function.comp_apply]; rw [g.symm_apply_apply, h.symm_apply_apply]
  right_inv' y := by dsimp only [Function.comp_apply]; rw [h.apply_symm_apply, g.apply_symm_apply]
  differentiable' := g.differentiable.comp h.differentiable
  deriv_pos' x := by
    have hd : HasDerivAt (g ∘ h) (deriv g (h x) * deriv h x) x :=
      (g.differentiableAt (h x)).hasDerivAt.comp x (h.differentiableAt x).hasDerivAt
    change 0 < deriv (g ∘ h) x
    rw [hd.deriv]
    exact mul_pos (g.deriv_pos (h x)) (h.deriv_pos x)

@[nolint defsWithUnderscore]
noncomputable instance : Group IncreasingDiffeo1D where
  one := one
  mul := comp
  inv := symm
  mul_assoc _ _ _ := by rfl
  one_mul _ := by rfl
  mul_one _ := by rfl
  inv_mul_cancel a := by exact ext fun x ↦ a.symm_apply_apply x

/-- Unfolding of `(1 : IncreasingDiffeo1D) x`. -/
@[simp, grind =]
theorem one_apply (x : ℝ) : (1 : IncreasingDiffeo1D) x = x := by rfl

/-- Unfolding of `(g * h) x`. -/
@[simp, grind =]
theorem mul_apply (x : ℝ) : (g * h) x = g (h x) := by rfl

/-- Unfolding of `g⁻¹`. -/
@[simp, grind =]
theorem inv_eq_symm : g⁻¹ = g.symm := by rfl

/-- Coercion to `IncreasingBijection1D` respects `1`. -/
@[simp, grind =]
theorem toBijection_one : (1 : IncreasingDiffeo1D).toBijection = 1 := by rfl

/-- Coercion to `IncreasingBijection1D` respects inverses. -/
@[simp, grind =]
theorem toBijection_symm : g.symm.toBijection = g.toBijection.symm := by rfl

/-- Coercion to `IncreasingBijection1D` respects multiplication. -/
@[simp, grind =]
theorem toBijection_mul : (g * h).toBijection = g.toBijection * h.toBijection := by rfl

/-- Pointwise convex combination of two elements of `IncreasingDiffeo1D` for `lam ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def convexComb (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : IncreasingDiffeo1D) : IncreasingDiffeo1D :=
  let cb := IncreasingBijection1D.convexComb lam h0 h1 g.toBijection h.toBijection
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ lam * g x + (1 - lam) * h x) :=
    (g.differentiable.const_mul lam).add (h.differentiable.const_mul (1 - lam))
  have hpos : ∀ x, 0 < deriv (fun y : ℝ ↦ lam * g y + (1 - lam) * h y) x := fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ lam * g y + (1 - lam) * h y)
        (lam * deriv g x + (1 - lam) * deriv h x) x :=
      ((g.differentiableAt x).hasDerivAt.const_mul lam).add
        ((h.differentiableAt x).hasDerivAt.const_mul (1 - lam))
    rw [hd.deriv]
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · simpa using h.deriv_pos x
    · exact add_pos_of_pos_of_nonneg (mul_pos h0' (g.deriv_pos x))
        (mul_nonneg (sub_nonneg.mpr h1) (h.deriv_pos x).le)
  { toFun := fun x ↦ lam * g x + (1 - lam) * h x
    invFun := cb.symm
    left_inv' := cb.left_inv'
    right_inv' := cb.right_inv'
    differentiable' := hdiff
    deriv_pos' := hpos }

/-- Pointwise evaluation of `IncreasingDiffeo1D.convexComb`. -/
@[simp, grind =]
theorem convexComb_apply (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : IncreasingDiffeo1D) (x : ℝ) :
    convexComb lam h0 h1 g h x = lam * g x + (1 - lam) * h x := by rfl

/-- Coercion of `IncreasingDiffeo1D.convexComb` to `IncreasingBijection1D`. -/
@[simp, grind =]
theorem toBijection_convexComb (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : IncreasingDiffeo1D) :
    (convexComb lam h0 h1 g h).toBijection =
      IncreasingBijection1D.convexComb lam h0 h1 g.toBijection h.toBijection := by
  exact IncreasingBijection1D.ext fun _ ↦ rfl

/-- 1D change of variables over a measurable set `S` for `g : IncreasingDiffeo1D`. -/
theorem setIntegral_deriv_mul {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℝ) :
    (∫ x in S, deriv g x * f (g x)) = ∫ y in g '' S, f y := by
  have hd : ∀ x ∈ S, HasDerivWithinAt g (deriv g x) S x := fun x _ ↦
    (g.differentiableAt x).hasDerivAt.hasDerivWithinAt
  have hi : Set.InjOn g S := g.strictMono.injective.injOn
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hS hd hi f]
  refine setIntegral_congr_fun hS fun x _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos (g.deriv_pos x)]

/-- 1D change of variables over `(-∞, a]` for `g : IncreasingDiffeo1D`. -/
theorem setIntegral_Iic_deriv_mul (a : ℝ) (f : ℝ → ℝ) :
    (∫ x in Set.Iic a, deriv g x * f (g x)) = ∫ y in Set.Iic (g a), f y := by
  rw [g.setIntegral_deriv_mul measurableSet_Iic f]
  change (∫ y in g.toBijection '' Set.Iic a, f y) = _
  rw [g.toBijection.image_Iic a]
  rfl

/-- 1D change of variables over `ℝ` for `g : IncreasingDiffeo1D`. -/
theorem integral_deriv_mul (f : ℝ → ℝ) :
    (∫ x : ℝ, deriv g x * f (g x)) = ∫ y : ℝ, f y := by
  rw [← setIntegral_univ, g.setIntegral_deriv_mul MeasurableSet.univ f, Set.image_univ]
  change (∫ y in Set.range g.toBijection, f y) = _
  rw [g.toBijection.surjective.range_eq, setIntegral_univ]

/-- 1D Lebesgue integrability equivalence under `g : IncreasingDiffeo1D`. -/
theorem integrable_deriv_mul_iff (f : ℝ → ℝ) :
    Integrable (fun x : ℝ ↦ deriv g x * f (g x)) ↔ Integrable f := by
  have hd : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt g (deriv g x) Set.univ x := fun x _ ↦
    (g.differentiableAt x).hasDerivAt.hasDerivWithinAt
  have hi : Set.InjOn g Set.univ := g.strictMono.injective.injOn
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ hd hi f
  rw [Set.image_univ] at hiff
  change IntegrableOn f (Set.range g.toBijection) volume ↔ _ at hiff
  rw [g.toBijection.surjective.range_eq, integrableOn_univ, integrableOn_univ] at hiff
  refine (integrable_congr (Eventually.of_forall fun x ↦ ?_)).symm.trans hiff.symm
  rw [smul_eq_mul, abs_of_pos (g.deriv_pos x)]

end IncreasingDiffeo1D

/-- Positive 1D affine map `t ↦ a * t + c` for `a > 0`, packaged as `IncreasingDiffeo1D`. -/
@[nolint defsWithUnderscore]
noncomputable def affineDiffeo1D (a c : ℝ) (ha : 0 < a) : IncreasingDiffeo1D where
  toFun := fun t ↦ a * t + c
  invFun := fun u ↦ a⁻¹ * (u - c)
  left_inv' t := by
    dsimp only
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha.ne']
  right_inv' u := by
    dsimp only
    rw [mul_inv_cancel_left₀ ha.ne', sub_add_cancel]
  differentiable' := (differentiable_id.const_mul a).add_const c
  deriv_pos' t := by
    have hda : DifferentiableAt ℝ (fun x : ℝ ↦ a * x) t := differentiableAt_id.const_mul a
    have hdc : DifferentiableAt ℝ (fun _ : ℝ ↦ c) t := differentiableAt_const c
    change 0 < deriv ((fun x : ℝ ↦ a * x) + fun _ : ℝ ↦ c) t
    rw [deriv_add hda hdc, deriv_const_mul_field, deriv_id'', deriv_const, mul_one, add_zero]
    exact ha

/-- Definitional unfolding of `affineDiffeo1D`. -/
theorem affineDiffeo1D_def (a c : ℝ) (ha : 0 < a) :
    (affineDiffeo1D a c ha : ℝ → ℝ) = fun t ↦ a * t + c := by rfl

/-- Pointwise evaluation of `affineDiffeo1D`. -/
@[simp, grind =]
theorem affineDiffeo1D_apply (a c : ℝ) (ha : 0 < a) (t : ℝ) :
    affineDiffeo1D a c ha t = a * t + c := by rfl

/-- Pointwise evaluation of `(affineDiffeo1D a c ha).symm`. -/
@[simp, grind =]
theorem affineDiffeo1D_symm_apply (a c : ℝ) (ha : 0 < a) (u : ℝ) :
    (affineDiffeo1D a c ha).symm u = a⁻¹ * u - a⁻¹ * c := by
  rw [IncreasingDiffeo1D.symm_apply]
  change a⁻¹ * (u - c) = a⁻¹ * u - a⁻¹ * c
  ring

/-- Derivative of `affineDiffeo1D a c ha` equals `a` everywhere. -/
@[simp, grind =]
theorem deriv_affineDiffeo1D (a c : ℝ) (ha : 0 < a) (t : ℝ) :
    deriv (affineDiffeo1D a c ha) t = a := by
  have hda : DifferentiableAt ℝ (fun x : ℝ ↦ a * x) t := differentiableAt_id.const_mul a
  have hdc : DifferentiableAt ℝ (fun _ : ℝ ↦ c) t := differentiableAt_const c
  change deriv ((fun x : ℝ ↦ a * x) + fun _ : ℝ ↦ c) t = a
  rw [deriv_add hda hdc, deriv_const_mul_field, deriv_id'', deriv_const, mul_one, add_zero]

end IncreasingDiffeo1D

end Papers.arxiv_2307_15339
