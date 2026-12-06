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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_15339.Diffeo1D

/-!
# Angle-Parameterized Increasing Bijection Groups and Convex Subgroups

This module formalizes the angle-parameterized increasing bijection group `(\mathcal{G}_R, \star)`
on `[0, π]`, its convex subsets and convex subgroups (`ConvexSubgroup`), angle-parameterized
diffeomorphism families (`AngleDiffeoFamily`), and concrete 2D translation-and-scaling convex
subgroups from `arXiv:2307.15339v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2307.15339».AngleBijectionFamily`: angle-indexed increasing bijections
  `g = (g^θ)_{θ ∈ [0, π]}` with slicewise composition `star` (`⋆`) and `Group` instance.
- `Papers.«arxiv-2307.15339».IsConvexAngleSet`, `Papers.«arxiv-2307.15339».ConvexSubgroup`,
  `Papers.«arxiv-2307.15339».ConvexSubgroup.inv_isConvex`: convex subsets and convex subgroups
  of `AngleBijectionFamily`, and convexity of `H_R⁻¹`.
- `Papers.«arxiv-2307.15339».AngleDiffeoFamily`, `Papers.«arxiv-2307.15339».affineAngleFamily`,
  `Papers.«arxiv-2307.15339».affineConvexSubgroup`,
  `Papers.«arxiv-2307.15339».translationAngleFamily`,
  `Papers.«arxiv-2307.15339».constantShiftConvexSubgroup`: angle-indexed diffeomorphism families
  and concrete non-trivial convex subgroups.

## Source correspondence

- `arXiv:2307.15339v1`, Section 2.4 (eq. (2.10),
  Definitions 2.1–2.2 at `main.tex:420–434`) and Appendix A.1 (`main.tex:1091–1108`).
-/

public section

namespace Papers.arxiv_2307_15339

section AngleBijectionAndConvexSubgroups

/-- A family `g = (g^θ)_{θ ∈ [0, π]}` of strictly increasing bijections `ℝ → ℝ` indexed by
`θ ∈ [0, π]` (eq. `ConvexGroup`, `main.tex:420`). -/
structure AngleBijectionFamily where
  /-- Slice bijection `g^θ : IncreasingBijection1D` for each angle `θ ∈ [0, π]`. -/
  slice : Set.Icc (0 : ℝ) Real.pi → IncreasingBijection1D

attribute [nolint defsWithUnderscore] AngleBijectionFamily.slice

/-- Extensionality for `AngleBijectionFamily`. -/
@[ext]
theorem AngleBijectionFamily.ext {g h : AngleBijectionFamily}
    (hgh : ∀ θ, g.slice θ = h.slice θ) : g = h := by
  cases g
  cases h
  congr 1
  exact funext hgh

/-- Definitional unfolding of `AngleBijectionFamily.slice`. -/
theorem AngleBijectionFamily.slice_def (g : AngleBijectionFamily) :
    g.slice = fun θ ↦ g.slice θ := by rfl

namespace AngleBijectionFamily

variable (g h : AngleBijectionFamily)

/-- Pointwise evaluation `g^θ(t)` for `θ ∈ [0, π]` and `t ∈ ℝ`. -/
@[nolint defsWithUnderscore]
def eval (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) : ℝ := g.slice θ t

/-- Definitional unfolding of `AngleBijectionFamily.eval`. -/
theorem eval_def : g.eval = fun θ t ↦ g.slice θ t := by rfl

/-- Pointwise simp lemma for `AngleBijectionFamily.eval`. -/
@[simp, grind =]
theorem eval_apply (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) : g.eval θ t = g.slice θ t := by rfl

/-- Identity element of `AngleBijectionFamily`. -/
@[nolint defsWithUnderscore]
def one : AngleBijectionFamily where
  slice := fun _ ↦ 1

/-- Slicewise composition `(g ⋆ h)^θ = g^θ ∘ h^θ` on `AngleBijectionFamily`
(Definition 2.1, `main.tex:426–428`). -/
@[nolint defsWithUnderscore]
def star (g h : AngleBijectionFamily) : AngleBijectionFamily where
  slice := fun θ ↦ g.slice θ * h.slice θ

/-- Definitional unfolding of `AngleBijectionFamily.star`. -/
theorem star_def : star g h = ⟨fun θ ↦ g.slice θ * h.slice θ⟩ := by rfl

/-- Slicewise evaluation of `AngleBijectionFamily.star`. -/
@[simp, grind =]
theorem star_slice (θ : Set.Icc (0 : ℝ) Real.pi) :
    (star g h).slice θ = g.slice θ * h.slice θ := by rfl

/-- Slicewise inverse `(g⁻¹)^θ = (g^θ)⁻¹` on `AngleBijectionFamily`. -/
@[nolint defsWithUnderscore]
def inv (g : AngleBijectionFamily) : AngleBijectionFamily where
  slice := fun θ ↦ (g.slice θ)⁻¹

/-- Appendix A.1 (`main.tex:1091–1108`): `(AngleBijectionFamily, ⋆)` is a group. -/
@[nolint defsWithUnderscore]
instance : Group AngleBijectionFamily where
  one := one
  mul := star
  inv := inv
  mul_assoc a b c := by
    exact AngleBijectionFamily.ext fun θ ↦ mul_assoc (a.slice θ) (b.slice θ) (c.slice θ)
  one_mul a := by exact AngleBijectionFamily.ext fun θ ↦ one_mul (a.slice θ)
  mul_one a := by exact AngleBijectionFamily.ext fun θ ↦ mul_one (a.slice θ)
  inv_mul_cancel a := by exact AngleBijectionFamily.ext fun θ ↦ inv_mul_cancel (a.slice θ)

/-- Slice evaluation of `(1 : AngleBijectionFamily)`. -/
@[simp, grind =]
theorem one_slice (θ : Set.Icc (0 : ℝ) Real.pi) : (1 : AngleBijectionFamily).slice θ = 1 := by
  rfl

/-- Slice evaluation of `g * h` in `AngleBijectionFamily`. -/
@[simp, grind =]
theorem mul_slice (θ : Set.Icc (0 : ℝ) Real.pi) :
    (g * h).slice θ = g.slice θ * h.slice θ := by rfl

/-- Slice evaluation of `g⁻¹` in `AngleBijectionFamily`. -/
@[simp, grind =]
theorem inv_slice (θ : Set.Icc (0 : ℝ) Real.pi) : (g⁻¹).slice θ = (g.slice θ)⁻¹ := by rfl

/-- Pointwise evaluation of `(g * h)⁻¹` in `AngleBijectionFamily`. -/
theorem inv_mul_slice (θ : Set.Icc (0 : ℝ) Real.pi) :
    (g * h)⁻¹.slice θ = (h.slice θ)⁻¹ * (g.slice θ)⁻¹ := by
  rw [inv_slice, mul_slice, mul_inv_rev]

/-- Slicewise convex combination of two angle-parameterized bijection families for
`lam ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def convexComb (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : AngleBijectionFamily) : AngleBijectionFamily where
  slice := fun θ ↦ IncreasingBijection1D.convexComb lam h0 h1 (g.slice θ) (h.slice θ)

/-- Definitional unfolding of `AngleBijectionFamily.convexComb`. -/
theorem convexComb_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : AngleBijectionFamily) :
    convexComb lam h0 h1 g h =
      ⟨fun θ ↦ IncreasingBijection1D.convexComb lam h0 h1 (g.slice θ) (h.slice θ)⟩ := by rfl

/-- Slice evaluation of `AngleBijectionFamily.convexComb`. -/
@[simp, grind =]
theorem convexComb_slice (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : AngleBijectionFamily) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (convexComb lam h0 h1 g h).slice θ =
      IncreasingBijection1D.convexComb lam h0 h1 (g.slice θ) (h.slice θ) := by rfl

end AngleBijectionFamily

/-- A subset `S ⊆ AngleBijectionFamily` is convex if it is closed under pointwise convex
combinations `lam * g + (1 - lam) * h` for `lam ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
def IsConvexAngleSet (S : Set AngleBijectionFamily) : Prop :=
  ∀ (g h : AngleBijectionFamily), g ∈ S → h ∈ S →
    ∀ ⦃lam : ℝ⦄ (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
      AngleBijectionFamily.convexComb lam h0 h1 g h ∈ S

/-- Definitional unfolding of `IsConvexAngleSet`. -/
theorem isConvexAngleSet_def (S : Set AngleBijectionFamily) :
    IsConvexAngleSet S ↔ ∀ (g h : AngleBijectionFamily), g ∈ S → h ∈ S →
      ∀ ⦃lam : ℝ⦄ (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
        AngleBijectionFamily.convexComb lam h0 h1 g h ∈ S := by rfl

/-- The full group `AngleBijectionFamily` (`\mathcal{G}_R`) is itself convex. -/
theorem isConvexAngleSet_univ : IsConvexAngleSet Set.univ :=
  fun _ _ _ _ _ _ _ ↦ Set.mem_univ _

/-- A convex subgroup `H_R` of `(AngleBijectionFamily, ⋆)` (Definition 2.2, `main.tex:432–434`):
a subgroup whose underlying set is convex. -/
structure ConvexSubgroup where
  /-- Underlying subgroup of `AngleBijectionFamily`. -/
  toSubgroup : Subgroup AngleBijectionFamily
  /-- Convexity of the underlying set of `toSubgroup`. -/
  convex' : IsConvexAngleSet (toSubgroup : Set AngleBijectionFamily)

attribute [nolint defsWithUnderscore] ConvexSubgroup.toSubgroup

@[nolint defsWithUnderscore]
instance : SetLike ConvexSubgroup AngleBijectionFamily where
  coe H := (H.toSubgroup : Set AngleBijectionFamily)
  coe_injective H₁ H₂ h := by
    cases H₁ with
    | mk s₁ c₁ =>
      cases H₂ with
      | mk s₂ c₂ =>
        congr 1
        exact SetLike.coe_injective h

namespace ConvexSubgroup

variable (H : ConvexSubgroup)

/-- Membership in `H : ConvexSubgroup` is closed under convex combinations. -/
theorem convexComb_mem {g h : AngleBijectionFamily} (hg : g ∈ H) (hh : h ∈ H)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    AngleBijectionFamily.convexComb lam h0 h1 g h ∈ H :=
  H.convex' g h hg hh h0 h1

/-- For any subgroup `G` of `AngleBijectionFamily`, `G⁻¹ = G` (`main.tex:701`). -/
theorem inv_image_eq :
    Inv.inv '' (H : Set AngleBijectionFamily) = (H : Set AngleBijectionFamily) := by
  ext g
  simp only [Set.mem_image]
  exact ⟨fun ⟨h, hh, hgh⟩ ↦ hgh ▸ H.toSubgroup.inv_mem hh,
    fun hg ↦ ⟨g⁻¹, H.toSubgroup.inv_mem hg, inv_inv g⟩⟩

/-- The inverse set `H⁻¹` of a `ConvexSubgroup` is convex. -/
theorem inv_isConvex : IsConvexAngleSet (Inv.inv '' (H : Set AngleBijectionFamily)) := by
  rw [H.inv_image_eq]
  exact H.convex'

end ConvexSubgroup

/-- A family `g = (g^θ)_{θ ∈ [0, π]}` of differentiable strictly increasing bijections
`ℝ → ℝ` indexed by `θ ∈ [0, π]`. -/
structure AngleDiffeoFamily where
  /-- Slice diffeomorphism `g^θ : IncreasingDiffeo1D` for each angle `θ ∈ [0, π]`. -/
  slice : Set.Icc (0 : ℝ) Real.pi → IncreasingDiffeo1D

attribute [nolint defsWithUnderscore] AngleDiffeoFamily.slice

/-- Extensionality for `AngleDiffeoFamily`. -/
@[ext]
theorem AngleDiffeoFamily.ext {g h : AngleDiffeoFamily}
    (hgh : ∀ θ, g.slice θ = h.slice θ) : g = h := by
  cases g
  cases h
  congr 1
  exact funext hgh

namespace AngleDiffeoFamily

variable (g h : AngleDiffeoFamily)

/-- Coercion from `AngleDiffeoFamily` to `AngleBijectionFamily`. -/
@[nolint defsWithUnderscore]
def toBijectionFamily : AngleBijectionFamily where
  slice := fun θ ↦ (g.slice θ).toBijection

/-- Definitional unfolding of `AngleDiffeoFamily.toBijectionFamily`. -/
theorem toBijectionFamily_def :
    g.toBijectionFamily = ⟨fun θ ↦ (g.slice θ).toBijection⟩ := by rfl

/-- Slice evaluation of `AngleDiffeoFamily.toBijectionFamily`. -/
@[simp, grind =]
theorem toBijectionFamily_slice (θ : Set.Icc (0 : ℝ) Real.pi) :
    g.toBijectionFamily.slice θ = (g.slice θ).toBijection := by rfl

/-- Identity element of `AngleDiffeoFamily`. -/
@[nolint defsWithUnderscore]
noncomputable def one : AngleDiffeoFamily where
  slice := fun _ ↦ 1

/-- Slicewise composition on `AngleDiffeoFamily`. -/
@[nolint defsWithUnderscore]
noncomputable def star (g h : AngleDiffeoFamily) : AngleDiffeoFamily where
  slice := fun θ ↦ g.slice θ * h.slice θ

/-- Slicewise inverse on `AngleDiffeoFamily`. -/
@[nolint defsWithUnderscore]
noncomputable def inv (g : AngleDiffeoFamily) : AngleDiffeoFamily where
  slice := fun θ ↦ (g.slice θ)⁻¹

@[nolint defsWithUnderscore]
noncomputable instance : Group AngleDiffeoFamily where
  one := one
  mul := star
  inv := inv
  mul_assoc a b c := by
    exact AngleDiffeoFamily.ext fun θ ↦ mul_assoc (a.slice θ) (b.slice θ) (c.slice θ)
  one_mul a := by exact AngleDiffeoFamily.ext fun θ ↦ one_mul (a.slice θ)
  mul_one a := by exact AngleDiffeoFamily.ext fun θ ↦ mul_one (a.slice θ)
  inv_mul_cancel a := by exact AngleDiffeoFamily.ext fun θ ↦ inv_mul_cancel (a.slice θ)

/-- Slice evaluation of `(1 : AngleDiffeoFamily)`. -/
@[simp, grind =]
theorem one_slice (θ : Set.Icc (0 : ℝ) Real.pi) : (1 : AngleDiffeoFamily).slice θ = 1 := by rfl

/-- Slice evaluation of `g * h` in `AngleDiffeoFamily`. -/
@[simp, grind =]
theorem mul_slice (θ : Set.Icc (0 : ℝ) Real.pi) :
    (g * h).slice θ = g.slice θ * h.slice θ := by rfl

/-- Slice evaluation of `g⁻¹` in `AngleDiffeoFamily`. -/
@[simp, grind =]
theorem inv_slice (θ : Set.Icc (0 : ℝ) Real.pi) : (g⁻¹).slice θ = (g.slice θ)⁻¹ := by rfl

/-- Coercion to `AngleBijectionFamily` respects `1`. -/
@[simp, grind =]
theorem toBijectionFamily_one :
    (1 : AngleDiffeoFamily).toBijectionFamily = 1 := by
  ext θ
  simp

/-- Coercion to `AngleBijectionFamily` respects multiplication. -/
@[simp, grind =]
theorem toBijectionFamily_mul :
    (g * h).toBijectionFamily = g.toBijectionFamily * h.toBijectionFamily := by
  ext θ
  simp

/-- Coercion to `AngleBijectionFamily` respects inverses. -/
@[simp, grind =]
theorem toBijectionFamily_inv :
    (g⁻¹).toBijectionFamily = g.toBijectionFamily⁻¹ := by
  ext θ
  simp

/-- Slicewise convex combination in `AngleDiffeoFamily` for `lam ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def convexComb (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : AngleDiffeoFamily) : AngleDiffeoFamily where
  slice := fun θ ↦ IncreasingDiffeo1D.convexComb lam h0 h1 (g.slice θ) (h.slice θ)

/-- Slice evaluation of `AngleDiffeoFamily.convexComb`. -/
@[simp, grind =]
theorem convexComb_slice (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : AngleDiffeoFamily) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (convexComb lam h0 h1 g h).slice θ =
      IncreasingDiffeo1D.convexComb lam h0 h1 (g.slice θ) (h.slice θ) := by rfl

/-- Coercion of `AngleDiffeoFamily.convexComb` to `AngleBijectionFamily`. -/
@[simp, grind =]
theorem toBijectionFamily_convexComb (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g h : AngleDiffeoFamily) :
    (convexComb lam h0 h1 g h).toBijectionFamily =
      AngleBijectionFamily.convexComb lam h0 h1 g.toBijectionFamily h.toBijectionFamily := by
  exact AngleBijectionFamily.ext fun _ ↦ IncreasingDiffeo1D.toBijection_convexComb lam h0 h1 _ _

end AngleDiffeoFamily

section ConcreteConvexSubgroups

/-- The 2D translation-and-scaling angle family
`g^θ(t) = a * t + b₁ * cos θ + b₂ * sin θ` for `a > 0` and `(b₁, b₂) ∈ ℝ × ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def affineAngleFamily (a b₁ b₂ : ℝ) (ha : 0 < a) : AngleDiffeoFamily where
  slice := fun θ ↦ affineDiffeo1D a (b₁ * Real.cos θ.1 + b₂ * Real.sin θ.1) ha

/-- Slice evaluation of `affineAngleFamily`. -/
@[simp, grind =]
theorem affineAngleFamily_slice (a b₁ b₂ : ℝ) (ha : 0 < a) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (affineAngleFamily a b₁ b₂ ha).slice θ =
      affineDiffeo1D a (b₁ * Real.cos θ.1 + b₂ * Real.sin θ.1) ha := by rfl

/-- Pointwise evaluation of `(affineAngleFamily a b₁ b₂ ha).slice θ t`. -/
theorem affineAngleFamily_apply (a b₁ b₂ : ℝ) (ha : 0 < a)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    (affineAngleFamily a b₁ b₂ ha).slice θ t =
      a * t + (b₁ * Real.cos θ.1 + b₂ * Real.sin θ.1) := by
  rw [affineAngleFamily_slice, affineDiffeo1D_apply]

/-- Pointwise evaluation of `((affineAngleFamily a b₁ b₂ ha).slice θ).symm u`. -/
theorem affineAngleFamily_symm_apply (a b₁ b₂ : ℝ) (ha : 0 < a)
    (θ : Set.Icc (0 : ℝ) Real.pi) (u : ℝ) :
    ((affineAngleFamily a b₁ b₂ ha).slice θ).symm u =
      a⁻¹ * u - a⁻¹ * (b₁ * Real.cos θ.1 + b₂ * Real.sin θ.1) := by
  rw [affineAngleFamily_slice, affineDiffeo1D_symm_apply]

/-- Identity `1` is in the 2D translation-and-scaling family (`a = 1, b₁ = 0, b₂ = 0`). -/
theorem affineAngleFamily_one :
    affineAngleFamily 1 0 0 zero_lt_one = 1 := by
  refine AngleDiffeoFamily.ext fun θ ↦ IncreasingDiffeo1D.ext fun t ↦ ?_
  rw [affineAngleFamily_apply, AngleDiffeoFamily.one_slice, IncreasingDiffeo1D.one_apply]
  ring

/-- Closure of the 2D translation-and-scaling family under composition. -/
theorem affineAngleFamily_mul (a₁ b₁₁ b₁₂ a₂ b₂₁ b₂₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    affineAngleFamily a₁ b₁₁ b₁₂ ha₁ * affineAngleFamily a₂ b₂₁ b₂₂ ha₂ =
      affineAngleFamily (a₁ * a₂) (a₁ * b₂₁ + b₁₁) (a₁ * b₂₂ + b₁₂) (mul_pos ha₁ ha₂) := by
  refine AngleDiffeoFamily.ext fun θ ↦ IncreasingDiffeo1D.ext fun t ↦ ?_
  rw [AngleDiffeoFamily.mul_slice, IncreasingDiffeo1D.mul_apply, affineAngleFamily_apply,
    affineAngleFamily_apply, affineAngleFamily_apply]
  ring

/-- Closure of the 2D translation-and-scaling family under inversion. -/
theorem affineAngleFamily_inv (a b₁ b₂ : ℝ) (ha : 0 < a) :
    (affineAngleFamily a b₁ b₂ ha)⁻¹ =
      affineAngleFamily a⁻¹ (-a⁻¹ * b₁) (-a⁻¹ * b₂) (inv_pos.mpr ha) := by
  refine AngleDiffeoFamily.ext fun θ ↦ IncreasingDiffeo1D.ext fun u ↦ ?_
  rw [AngleDiffeoFamily.inv_slice, IncreasingDiffeo1D.inv_eq_symm, affineAngleFamily_symm_apply,
    affineAngleFamily_apply]
  ring

/-- The 2D translation-and-scaling subgroup as a `Subgroup AngleBijectionFamily`. -/
@[nolint defsWithUnderscore]
noncomputable def affineSubgroup : Subgroup AngleBijectionFamily where
  carrier := {g | ∃ a b₁ b₂, ∃ ha : 0 < a, g = (affineAngleFamily a b₁ b₂ ha).toBijectionFamily}
  one_mem' := ⟨1, 0, 0, zero_lt_one, by
    rw [affineAngleFamily_one, AngleDiffeoFamily.toBijectionFamily_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁₁, b₁₂, ha₁, rfl⟩ ⟨a₂, b₂₁, b₂₂, ha₂, rfl⟩
    exact ⟨a₁ * a₂, a₁ * b₂₁ + b₁₁, a₁ * b₂₂ + b₁₂, mul_pos ha₁ ha₂, by
      rw [← AngleDiffeoFamily.toBijectionFamily_mul, affineAngleFamily_mul]⟩
  inv_mem' := by
    rintro _ ⟨a, b₁, b₂, ha, rfl⟩
    exact ⟨a⁻¹, -a⁻¹ * b₁, -a⁻¹ * b₂, inv_pos.mpr ha, by
      rw [← AngleDiffeoFamily.toBijectionFamily_inv, affineAngleFamily_inv]⟩

/-- The 2D translation-and-scaling group packaged as a `ConvexSubgroup` of
`AngleBijectionFamily`. -/
@[nolint defsWithUnderscore]
noncomputable def affineConvexSubgroup : ConvexSubgroup where
  toSubgroup := affineSubgroup
  convex' := by
    intro g h hg hh lam h0 h1
    change g ∈ affineSubgroup at hg
    change h ∈ affineSubgroup at hh
    rcases hg with ⟨a₁, b₁₁, b₁₂, ha₁, rfl⟩
    rcases hh with ⟨a₂, b₂₁, b₂₂, ha₂, rfl⟩
    let a := lam * a₁ + (1 - lam) * a₂
    have ha : 0 < a := by
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · simpa [a] using ha₂
      · exact add_pos_of_pos_of_nonneg (mul_pos h0' ha₁)
          (mul_nonneg (sub_nonneg.mpr h1) ha₂.le)
    refine ⟨a, lam * b₁₁ + (1 - lam) * b₂₁, lam * b₁₂ + (1 - lam) * b₂₂, ha, ?_⟩
    refine AngleBijectionFamily.ext fun θ ↦ IncreasingBijection1D.ext fun t ↦ ?_
    rw [AngleBijectionFamily.convexComb_slice, IncreasingBijection1D.convexComb_apply,
      AngleDiffeoFamily.toBijectionFamily_slice, IncreasingDiffeo1D.toBijection_apply,
      AngleDiffeoFamily.toBijectionFamily_slice, IncreasingDiffeo1D.toBijection_apply,
      AngleDiffeoFamily.toBijectionFamily_slice, IncreasingDiffeo1D.toBijection_apply,
      affineAngleFamily_apply, affineAngleFamily_apply, affineAngleFamily_apply]
    dsimp only [a]
    ring

/-- Membership characterization for `affineConvexSubgroup`. -/
theorem mem_affineConvexSubgroup_iff (g : AngleBijectionFamily) :
    g ∈ affineConvexSubgroup ↔
      ∃ a b₁ b₂, ∃ ha : 0 < a, g = (affineAngleFamily a b₁ b₂ ha).toBijectionFamily := by rfl

/-- Pure 2D translation angle family `g^θ(t) = t - x₀ * cos θ - y₀ * sin θ`
(Corollary 3.3, `main.tex:667`). -/
@[nolint defsWithUnderscore]
noncomputable def translationAngleFamily (x₀ y₀ : ℝ) : AngleDiffeoFamily :=
  affineAngleFamily 1 (-x₀) (-y₀) zero_lt_one

/-- Pointwise evaluation of `translationAngleFamily x₀ y₀`. -/
@[simp, grind =]
theorem translationAngleFamily_apply (x₀ y₀ : ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    (translationAngleFamily x₀ y₀).slice θ t =
      t - x₀ * Real.cos θ.1 - y₀ * Real.sin θ.1 := by
  rw [translationAngleFamily, affineAngleFamily_apply]
  ring

/-- Inverse slice evaluation of `translationAngleFamily x₀ y₀`. -/
@[simp, grind =]
theorem translationAngleFamily_symm_apply (x₀ y₀ : ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) (u : ℝ) :
    ((translationAngleFamily x₀ y₀).slice θ).symm u =
      u + x₀ * Real.cos θ.1 + y₀ * Real.sin θ.1 := by
  rw [translationAngleFamily, affineAngleFamily_symm_apply]
  ring

/-- Angle-independent 1D shift family `g_c^θ(t) = t + c` for `c ∈ ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def constantShiftAngleFamily (c : ℝ) : AngleDiffeoFamily where
  slice := fun _ ↦ affineDiffeo1D 1 c zero_lt_one

/-- Slice evaluation of `constantShiftAngleFamily c`. -/
@[simp, grind =]
theorem constantShiftAngleFamily_slice (c : ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (constantShiftAngleFamily c).slice θ = affineDiffeo1D 1 c zero_lt_one := by rfl

/-- Angle-independent 1D shifts `{g_c : g_c^θ(t) = t + c}` form a `ConvexSubgroup` of
`AngleBijectionFamily`. -/
@[nolint defsWithUnderscore]
noncomputable def constantShiftConvexSubgroup : ConvexSubgroup where
  toSubgroup :=
    { carrier := {g | ∃ c : ℝ, g = (constantShiftAngleFamily c).toBijectionFamily}
      one_mem' := ⟨0, AngleBijectionFamily.ext fun θ ↦ IncreasingBijection1D.ext fun t ↦ by
        simp [constantShiftAngleFamily]⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨c₁ + c₂, AngleBijectionFamily.ext fun θ ↦ IncreasingBijection1D.ext fun t ↦ ?_⟩
        simp only [AngleBijectionFamily.mul_slice, IncreasingBijection1D.mul_apply,
          AngleDiffeoFamily.toBijectionFamily_slice, constantShiftAngleFamily_slice,
          IncreasingDiffeo1D.toBijection_apply, affineDiffeo1D_apply]
        ring
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨-c, AngleBijectionFamily.ext fun θ ↦ IncreasingBijection1D.ext fun t ↦ ?_⟩
        simp only [AngleBijectionFamily.inv_slice, IncreasingBijection1D.inv_eq_symm,
          AngleDiffeoFamily.toBijectionFamily_slice, constantShiftAngleFamily_slice,
          IncreasingDiffeo1D.toBijection_apply, affineDiffeo1D_apply,
          IncreasingDiffeo1D.toBijection_symm_apply, affineDiffeo1D_symm_apply]
        ring }
  convex' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩ lam h0 h1
    refine ⟨lam * c₁ + (1 - lam) * c₂,
      AngleBijectionFamily.ext fun θ ↦ IncreasingBijection1D.ext fun t ↦ ?_⟩
    simp only [AngleBijectionFamily.convexComb_slice, IncreasingBijection1D.convexComb_apply,
      AngleDiffeoFamily.toBijectionFamily_slice, constantShiftAngleFamily_slice,
      IncreasingDiffeo1D.toBijection_apply, affineDiffeo1D_apply]
    ring

/-- Membership characterization for `constantShiftConvexSubgroup`. -/
theorem mem_constantShiftConvexSubgroup_iff (g : AngleBijectionFamily) :
    g ∈ constantShiftConvexSubgroup ↔
      ∃ c : ℝ, g = (constantShiftAngleFamily c).toBijectionFamily := by rfl

end ConcreteConvexSubgroups

end AngleBijectionAndConvexSubgroups

end Papers.arxiv_2307_15339
