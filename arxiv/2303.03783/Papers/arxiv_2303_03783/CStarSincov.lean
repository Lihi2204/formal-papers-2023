module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Fechner, Aleksandra Świątczak,
   "Delta-Sincov mappings in Banach algebras", arXiv:2303.03783 (v1),
   https://arxiv.org/abs/2303.03783v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2303_03783.ScalarSincov

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Commutative $C^*$-Algebra Decompositions of Delta-Sincov Mappings

This module formalizes the second half of Section 3 of Włodzimierz Fechner and Aleksandra
Świątczak, *Delta-Sincov mappings in Banach algebras*, under standard Lean axioms. It develops
both the concrete continuous-function counterexample showing that the bounded-ratio character locus
need not be closed in the Gelfand spectrum of a commutative $C^*$-algebra and the Gelfand-theoretic
decomposition into a Sincov factor and a complement factor.

## Main declarations

* `Papers.arxiv_2303_03783.Example2Set` and `Papers.arxiv_2303_03783.Example2X`: the subset
  `{f ∈ C([0, 1], ℝ) | ∀ x ∈ [0, 1], x < f x ≤ x ^ 2 + 1}` together with concrete elements
  `example2Quad`, `example2Shift`, and positivity `example2_apply_pos`.
* `Papers.arxiv_2303_03783.paperExample2F` and `Papers.arxiv_2303_03783.paperExample2T`: the
  golden-ratio constant control `(1 + √5) / 2` and literal mapping `(f - 1) / g` into
  `C([0, 1], ℂ)`, together with `not_isDeltaSincov_paperExample2T` and
  `not_exists_forall_ne_one_example2X`.
* `Papers.arxiv_2303_03783.repairedExample2T`: the repaired continuous mapping
  `((1 - x) * f x) / g x` into `C([0, 1], ℂ)`, satisfying `isDeltaSincov_repairedExample2T`,
  `isBounded_repairedExample2T_ratio_iff`, `iSup_repairedExample2T_ratio_lt_top_iff`, and
  `not_isClosed_boundedCharacterSet_repairedExample2T`.
* `Papers.arxiv_2303_03783.sincovCharacterSet`, `Papers.arxiv_2303_03783.SincovCStarPart`,
  `Papers.arxiv_2303_03783.BoundedCStarPart`, `Papers.arxiv_2303_03783.sincovStarHom`, and
  `Papers.arxiv_2303_03783.boundedStarHom`: the closed Sincov character locus
  `{m ∈ characterSpace ℂ A | IsSincov (fun f g ↦ m (T f g))}` and the canonical restriction
  ${}^*$-homomorphisms onto `C(sincovCharacterSet T, ℂ)` and `(sincovCharacterSet T)ᶜ →ᵇ ℂ`.
* `Papers.arxiv_2303_03783.not_cstar_normBounded_decomposition_repairedExample2`,
  `Papers.arxiv_2303_03783.not_exists_unital_cstar_normBounded_repairedExample2`, and
  `Papers.arxiv_2303_03783.refutation_prop_cstar_normBounded`: disproof of uniform norm
  boundedness in any isometric ${}^*$-homomorphic decomposition on `C([0, 1], ℂ)`.
* `Papers.arxiv_2303_03783.cstar_decomposition_pointwise`,
  `Papers.arxiv_2303_03783.exists_cstar_pointwiseBounded_decomposition`,
  `Papers.arxiv_2303_03783.isBounded_boundedStarHom_ratio_iff`,
  `Papers.arxiv_2303_03783.cstar_decomposition_normBounded_of_finite`,
  `Papers.arxiv_2303_03783.repairedExample2_sincovCharacterSet_nontrivial`, and
  `Papers.arxiv_2303_03783.cstar_decomposition_normBounded_of_finite_witness`: the unconditional
  pointwise-bounded Gelfand decomposition, exact uniform-norm-boundedness criterion, finite
  complement corollary, and non-degenerate witnesses for both summands.

## Source correspondence

All results correspond to Section 3 (lines 363–405) of Włodzimierz Fechner and Aleksandra
Świątczak, *Delta-Sincov mappings in Banach algebras*, `arXiv:2303.03783v1`:

* Section 3, Example 2 (lines 365–372) — `Example2Set`, `Example2X`, `paperExample2F`,
  `paperExample2T`, `not_isDeltaSincov_paperExample2T`, `not_exists_forall_ne_one_example2X`,
  `repairedExample2T`, `isDeltaSincov_repairedExample2T`,
  `isBounded_repairedExample2T_ratio_iff`, `iSup_repairedExample2T_ratio_lt_top_iff`,
  `not_isClosed_boundedCharacterSet_repairedExample2T`.
* Section 3, Proposition  (lines 379–404) — `sincovCharacterSet`,
  `isClosed_sincovCharacterSet`, `SincovCStarPart`, `BoundedCStarPart`, `sincovStarHom`,
  `boundedStarHom`, `not_cstar_normBounded_decomposition_repairedExample2`,
  `not_exists_unital_cstar_normBounded_repairedExample2`, `refutation_prop_cstar_normBounded`,
  `cstar_decomposition_pointwise`, `exists_cstar_pointwiseBounded_decomposition`,
  `isBounded_boundedStarHom_ratio_iff`, `cstar_decomposition_normBounded_of_finite`,
  `repairedExample2_sincovCharacterSet_nontrivial`,
  `cstar_decomposition_normBounded_of_finite_witness`.

## Formalization Notes

Two discrepancies in Section 3 of `arXiv:2303.03783v1` are recorded and resolved here:

1. In Section 3, Example 2 (lines 366–371 of `arXiv:2303.03783v1`), for
   `X = {f ∈ C([0, 1], ℝ) | ∀ x ∈ [0, 1], x < f x ≤ x ^ 2 + 1}` and constant control
   `F = (1 + √5) / 2`, the literal formula `T(f, g) = (f - 1) / g` does not satisfy the
   delta-Sincov inequality (`not_isDeltaSincov_paperExample2T`): evaluating at `f₀(x) = x + 1 / 2`
   and `x = 0` yields `T(f₀, f₀)(0) = -1` and `|(-1) - (-1)^2| = 2 > 1 = F^2 - F`. In addition, no
   `g ∈ X` satisfies `g(x) ≠ 1` for all `x ∈ [0, 1]` (`not_exists_forall_ne_one_example2X`),
   because `g(0) ≤ 1 < g(1)` forces `1 ∈ range g` by the intermediate value theorem. Replacing the
   numerator factor `f - 1` by `(1 - id) * f`, i.e. `T(f, g)(x) = (1 - x) f(x) / g(x)`
   (`repairedExample2T`), restores the delta-Sincov inequality on the unchanged set `X` and yields
   finite supremum if and only if `x ∈ (0, 1]`, confirming that the bounded-ratio character set is
   not closed in `characterSpace ℂ C([0, 1], ℂ)`.
2. In Section 3, Proposition  (lines 379–404 of `arXiv:2303.03783v1`), for a
   commutative $C^*$-algebra `A`, the proof restricts the Gelfand transform to the closed Sincov
   locus `M_s` and its complement `M(A) \ M_s` and invokes Section 2, Lemma  to claim
   that `{Λ₂(T(g, k) / F(f, k)) : k ∈ X}` is norm bounded in the supremum norm on `M(A) \ M_s`.
   However, Lemma  bounds the scalar family `{m(T(g, k)) / F(f, k) : k ∈ X}`
   pointwise for each individual `m ∉ M_s`, with a constant that may blow up as `m` approaches
   `M_s`. Indeed, `(repairedExample2T, paperExample2F)` on `C([0, 1], ℂ)` refutes uniform norm
   boundedness in `C` for every isometric ${}^*$-homomorphic decomposition `(Λ₁, Λ₂)`
   (`not_cstar_normBounded_decomposition_repairedExample2`). The Gelfand construction
   unconditionally establishes pointwise boundedness at every character in `(sincovCharacterSet T)ᶜ`
   (`cstar_decomposition_pointwise`), and achieves norm boundedness in `BoundedCStarPart T` if and
   only if the pointwise bounds are uniform across `(sincovCharacterSet T)ᶜ`
   (`isBounded_boundedStarHom_ratio_iff`), which holds automatically whenever
   `(sincovCharacterSet T)ᶜ` is finite (`cstar_decomposition_normBounded_of_finite`).
-/

public section

namespace Papers.arxiv_2303_03783

open scoped BoundedContinuousFunction

/-! ### Section 3, Example 2: non-closedness of the bounded-ratio character set -/

/-- The domain `X = {f ∈ C([0, 1], ℝ) | ∀ x ∈ [0, 1], x < f x ≤ x ^ 2 + 1}` of continuous
real-valued functions on the compact unit interval `[0, 1]` lying strictly above the identity and
at most `x ^ 2 + 1`. -/
def Example2Set : Set C(unitInterval, ℝ) :=
  {f | ∀ x : unitInterval, (x : ℝ) < f x ∧ f x ≤ (x : ℝ) ^ 2 + 1}

/-- Definitional unfolding of `Example2Set`. -/
lemma example2Set_def :
    Example2Set =
      {f : C(unitInterval, ℝ) | ∀ x : unitInterval, (x : ℝ) < f x ∧ f x ≤ (x : ℝ) ^ 2 + 1} := by
  rfl

/-- Membership characterization for `Example2Set`. -/
@[simp, grind =]
lemma mem_example2Set_iff {f : C(unitInterval, ℝ)} :
    f ∈ Example2Set ↔ ∀ x : unitInterval, (x : ℝ) < f x ∧ f x ≤ (x : ℝ) ^ 2 + 1 := by
  rfl

/-- The subtype carrier `↥Example2Set` of continuous functions `f : C([0, 1], ℝ)` satisfying
`x < f x ≤ x ^ 2 + 1` on `[0, 1]`. -/
abbrev Example2X : Type := ↥Example2Set

/-- The quadratic function `x ↦ x ^ 2 + 1` as an element of `Example2X`. -/
def example2Quad : Example2X :=
  ⟨⟨fun x : unitInterval ↦ (x : ℝ) ^ 2 + 1, by fun_prop⟩, fun x ↦ by
    refine ⟨?_, le_rfl⟩
    change (x : ℝ) < (x : ℝ) ^ 2 + 1
    nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]⟩

/-- Pointwise evaluation of `example2Quad`. -/
@[simp, grind =]
lemma example2Quad_apply (x : unitInterval) :
    example2Quad.1 x = (x : ℝ) ^ 2 + 1 := by
  rfl

/-- For `0 < ε ≤ 3 / 4`, the shifted identity `x ↦ x + ε` belongs to `Example2X` since
`(x - 1 / 2) ^ 2 + 3 / 4 = x ^ 2 - x + 1 ≥ ε`. -/
def example2Shift (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 3 / 4) : Example2X :=
  ⟨⟨fun x : unitInterval ↦ (x : ℝ) + ε, by fun_prop⟩, fun x ↦ by
    change (x : ℝ) < (x : ℝ) + ε ∧ (x : ℝ) + ε ≤ (x : ℝ) ^ 2 + 1
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg ((x : ℝ) - 1 / 2), h1]⟩

/-- Pointwise evaluation of `example2Shift`. -/
@[simp, grind =]
lemma example2Shift_apply (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 3 / 4) (x : unitInterval) :
    (example2Shift ε h0 h1).1 x = (x : ℝ) + ε := by
  rfl

/-- `Example2X` is inhabited, witnessed by `example2Quad`. -/
instance instNonemptyExample2X : Nonempty Example2X := ⟨example2Quad⟩

/-- Every function `f : Example2X` is strictly positive at every point of `unitInterval`. -/
lemma example2_apply_pos (f : Example2X) (x : unitInterval) : 0 < f.1 x :=
  lt_of_le_of_lt (unitInterval.nonneg x) (f.2 x).1

private lemma example2_coe_ne_zero (f : Example2X) (x : unitInterval) :
    (f.1 x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (example2_apply_pos f x).ne'

/-- The constant golden-ratio control function `F(f, g) = (1 + √5) / 2` on `Example2X`. -/
noncomputable def paperExample2F : Example2X → Example2X → ℝ :=
  fun _ _ ↦ (1 + Real.sqrt 5) / 2

/-- Definitional unfolding of `paperExample2F`. -/
lemma paperExample2F_def :
    paperExample2F = fun (_ _ : Example2X) ↦ (1 + Real.sqrt 5) / 2 := by
  rfl

/-- Pointwise evaluation of `paperExample2F`. -/
@[simp, grind =]
lemma paperExample2F_apply (f g : Example2X) :
    paperExample2F f g = (1 + Real.sqrt 5) / 2 := by
  rfl

/-- The golden-ratio control `paperExample2F` is strictly positive everywhere. -/
lemma paperExample2F_pos (f g : Example2X) : 0 < paperExample2F f g := by
  have h5 : (5 : ℝ) = 1 + 4 * 1 := by norm_num
  rw [paperExample2F_apply, h5]
  exact half_one_add_sqrt_pos zero_le_one

/-- The golden-ratio control `paperExample2F` satisfies `F(f, g) * F(g, h) - F(f, h) = 1`. -/
lemma paperExample2F_mul_sub (f g h : Example2X) :
    paperExample2F f g * paperExample2F g h - paperExample2F f h = 1 := by
  have h5 : (5 : ℝ) = 1 + 4 * 1 := by norm_num
  rw [paperExample2F_apply, paperExample2F_apply, paperExample2F_apply, h5]
  exact half_one_add_sqrt_mul_sub zero_le_one

/-- The literal mapping `T(f, g)(x) = (f(x) - 1) / g(x)` from `Example2X × Example2X` into the
commutative $C^*$-algebra `C(unitInterval, ℂ)`. -/
noncomputable def paperExample2T (f g : Example2X) : C(unitInterval, ℂ) where
  toFun x := ((f.1 x : ℂ) - 1) / (g.1 x : ℂ)
  continuous_toFun := by
    refine Continuous.div ?_ ?_ (example2_coe_ne_zero g)
    · exact (Complex.continuous_ofReal.comp f.1.continuous).sub continuous_const
    · exact Complex.continuous_ofReal.comp g.1.continuous

/-- Pointwise evaluation of `paperExample2T`. -/
@[simp, grind =]
lemma paperExample2T_apply (f g : Example2X) (x : unitInterval) :
    paperExample2T f g x = ((f.1 x : ℂ) - 1) / (g.1 x : ℂ) := by
  rfl

/-- The literal mapping `paperExample2T(f, g) = (f - 1) / g` does not satisfy the delta-Sincov
inequality with `paperExample2F`: at `f₀(x) = x + 1 / 2` and `x = 0`, one has
`paperExample2T f₀ f₀ 0 = -1` and `‖(-1) - (-1) * (-1)‖ = 2 > 1`. -/
theorem not_isDeltaSincov_paperExample2T : ¬ IsDeltaSincov paperExample2T paperExample2F := by
  intro hTF
  let f₀ : Example2X := example2Shift (1 / 2) (by norm_num) (by norm_num)
  have hbound : ‖paperExample2T f₀ f₀ - paperExample2T f₀ f₀ * paperExample2T f₀ f₀‖ ≤ 1 := by
    have h := hTF.norm_sub_le f₀ f₀ f₀
    rwa [paperExample2F_mul_sub] at h
  have heval :
      ‖(paperExample2T f₀ f₀ - paperExample2T f₀ f₀ * paperExample2T f₀ f₀) (0 : unitInterval)‖ ≤
        ‖paperExample2T f₀ f₀ - paperExample2T f₀ f₀ * paperExample2T f₀ f₀‖ :=
    ContinuousMap.norm_coe_le_norm _ 0
  have hval : paperExample2T f₀ f₀ (0 : unitInterval) = -1 := by
    simp [f₀]
    norm_num
  have htwo :
      ‖(paperExample2T f₀ f₀ - paperExample2T f₀ f₀ * paperExample2T f₀ f₀) (0 : unitInterval)‖ =
        2 := by
    change ‖paperExample2T f₀ f₀ 0 - paperExample2T f₀ f₀ 0 * paperExample2T f₀ f₀ 0‖ = 2
    rw [hval]
    norm_num
  linarith

/-- No element `g : Example2X` avoids the value `1` on `[0, 1]`: since `g(0) ≤ 1 < g(1)`, the
intermediate value theorem produces `x ∈ [0, 1]` with `g(x) = 1`. -/
theorem not_exists_forall_ne_one_example2X : ¬ ∃ g : Example2X, ∀ x : unitInterval, g.1 x ≠ 1 := by
  rintro ⟨g, hg⟩
  have h0 : g.1 (0 : unitInterval) ≤ 1 := by
    have := (g.2 0).2
    simpa using this
  have h1 : (1 : ℝ) ≤ g.1 (1 : unitInterval) := by
    have := (g.2 1).1
    exact le_of_lt (by simpa using this)
  have hivt : (1 : ℝ) ∈ Set.Icc (g.1 0) (g.1 1) := ⟨h0, h1⟩
  have hmem := isPreconnected_univ.intermediate_value (Set.mem_univ (0 : unitInterval))
    (Set.mem_univ (1 : unitInterval)) g.1.continuous.continuousOn hivt
  rcases hmem with ⟨x, -, hx⟩
  exact hg x hx

/-- The repaired continuous mapping `T(f, g)(x) = (1 - x) * f(x) / g(x)` on `Example2X`, which
satisfies the delta-Sincov inequality with `paperExample2F` on the unchanged domain `Example2X`
and has finite character-ratio supremum at `x ∈ [0, 1]` if and only if `x ∈ (0, 1]`. -/
noncomputable def repairedExample2T (f g : Example2X) : C(unitInterval, ℂ) where
  toFun x := (1 - (x : ℂ)) * (f.1 x : ℂ) / (g.1 x : ℂ)
  continuous_toFun := by
    refine Continuous.div ?_ ?_ (example2_coe_ne_zero g)
    · exact (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
        (Complex.continuous_ofReal.comp f.1.continuous)
    · exact Complex.continuous_ofReal.comp g.1.continuous

/-- Pointwise evaluation of `repairedExample2T`. -/
@[simp, grind =]
lemma repairedExample2T_apply (f g : Example2X) (x : unitInterval) :
    repairedExample2T f g x = (1 - (x : ℂ)) * (f.1 x : ℂ) / (g.1 x : ℂ) := by
  rfl

/-- The repaired mapping `repairedExample2T` satisfies the delta-Sincov functional inequality on
`Example2X` with constant golden-ratio control `paperExample2F`. -/
theorem isDeltaSincov_repairedExample2T : IsDeltaSincov repairedExample2T paperExample2F := by
  rw [isDeltaSincov_iff]
  intro f g h
  rw [paperExample2F_mul_sub]
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  have hg_ne : (g.1 x : ℂ) ≠ 0 := example2_coe_ne_zero g x
  have hh_pos : 0 < h.1 x := example2_apply_pos h x
  have hf_pos : 0 < f.1 x := example2_apply_pos f x
  have hx0 : 0 ≤ (x : ℝ) := unitInterval.nonneg x
  have hx1 : 0 ≤ 1 - (x : ℝ) := unitInterval.one_sub_nonneg x
  have hpoint :
      (repairedExample2T f h - repairedExample2T f g * repairedExample2T g h) x =
        (((x : ℝ) * (1 - (x : ℝ)) * f.1 x / h.1 x : ℝ) : ℂ) := by
    change repairedExample2T f h x - repairedExample2T f g x * repairedExample2T g h x = _
    rw [repairedExample2T_apply, repairedExample2T_apply, repairedExample2T_apply]
    push_cast
    field_simp [hg_ne]
    ring
  rw [hpoint, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ (x : ℝ) * (1 - (x : ℝ)) * f.1 x / h.1 x :=
    div_nonneg (mul_nonneg (mul_nonneg hx0 hx1) hf_pos.le) hh_pos.le
  rw [abs_of_nonneg hnonneg, div_le_one hh_pos]
  have hf_upper : f.1 x ≤ (x : ℝ) ^ 2 + 1 := (f.2 x).2
  have hh_lower : (x : ℝ) < h.1 x := (h.2 x).1
  have hpoly : (1 - (x : ℝ)) * ((x : ℝ) ^ 2 + 1) ≤ 1 := by
    nlinarith [hx0, sq_nonneg ((x : ℝ) - 1 / 2)]
  calc
    (x : ℝ) * (1 - (x : ℝ)) * f.1 x
        = (x : ℝ) * ((1 - (x : ℝ)) * f.1 x) := by ring
    _ ≤ (x : ℝ) * ((1 - (x : ℝ)) * ((x : ℝ) ^ 2 + 1)) := by
        gcongr
    _ ≤ (x : ℝ) * 1 := by
        gcongr
    _ ≤ h.1 x := by linarith

/-- For fixed `f, g : Example2X` and `x : unitInterval`, the scalar ratio family
`k ↦ (repairedExample2T g k x) / paperExample2F f k` is bounded if and only if `(x : ℝ) ≠ 0`. -/
theorem isBounded_repairedExample2T_ratio_iff (f g : Example2X) (x : unitInterval) :
    Bornology.IsBounded
        (Set.range fun k : Example2X ↦
          WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ x (repairedExample2T g k) /
            (paperExample2F f k : ℂ)) ↔
      (x : ℝ) ≠ 0 := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ : 0 < φ := paperExample2F_pos f f
  have hx0 : 0 ≤ (x : ℝ) := unitInterval.nonneg x
  have hx1 : 0 ≤ 1 - (x : ℝ) := unitInterval.one_sub_nonneg x
  have hg_pos : 0 < g.1 x := example2_apply_pos g x
  have hnorm_eq : ∀ k : Example2X,
      ‖WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ x (repairedExample2T g k) /
          (paperExample2F f k : ℂ)‖ =
        (1 - (x : ℝ)) * g.1 x / (φ * k.1 x) := by
    intro k
    have hk_pos : 0 < k.1 x := example2_apply_pos k x
    rw [WeakDual.CharacterSpace.continuousMapEval_apply_apply, repairedExample2T_apply,
      paperExample2F_apply]
    change ‖((1 - (x : ℂ)) * (g.1 x : ℂ) / (k.1 x : ℂ)) / (φ : ℂ)‖ = _
    rw [div_div, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real]
    have h1x : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - (x : ℝ) := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - (x : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx1]
    rw [h1x, Real.norm_eq_abs, abs_of_pos hg_pos, Real.norm_eq_abs, abs_of_pos hk_pos,
      Real.norm_eq_abs, abs_of_pos hφ, mul_comm (k.1 x) φ]
  constructor
  · intro hb hx_eq
    have hx_zero : x = 0 := Subtype.ext hx_eq
    subst hx_zero
    rw [isBounded_iff_forall_norm_le] at hb
    rcases hb with ⟨C, hC⟩
    let M : ℝ := max C 0 + 1
    have hM_pos : 0 < M := by positivity
    have hg0_pos : 0 < g.1 0 := example2_apply_pos g 0
    let ε : ℝ := min (3 / 4) (g.1 0 / (2 * φ * M))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le : ε ≤ 3 / 4 := min_le_left _ _
    let kε : Example2X := example2Shift ε hε_pos hε_le
    have hkC :
        ‖WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ 0 (repairedExample2T g kε) /
          (paperExample2F f kε : ℂ)‖ ≤ C :=
      hC _ ⟨kε, rfl⟩
    rw [hnorm_eq kε] at hkC
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, kε, example2Shift_apply, zero_add] at hkC
    have hε_upper : ε ≤ g.1 0 / (2 * φ * M) := min_le_right _ _
    have hmul_le : φ * ε * (2 * M) ≤ g.1 0 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * φ * M)).mp hε_upper
      linarith
    have h2M_le : 2 * M ≤ g.1 0 / (φ * ε) :=
      (le_div_iff₀ (mul_pos hφ hε_pos)).mpr (by linarith)
    have hC_le : C < M := by
      dsimp [M]
      linarith [le_max_left C 0]
    linarith
  · intro hx_ne
    have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne hx0 hx_ne.symm
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(1 - (x : ℝ)) * g.1 x / (φ * (x : ℝ)), ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [hnorm_eq k]
    have hk_gt : (x : ℝ) < k.1 x := (k.2 x).1
    exact div_le_div_of_nonneg_left (mul_nonneg hx1 hg_pos.le) (mul_pos hφ hx_pos)
      (mul_le_mul_of_nonneg_left hk_gt.le hφ.le)

/-- Extended-nonnegative-real supremum form of `isBounded_repairedExample2T_ratio_iff`: the
supremum over `k : Example2X` is finite if and only if `0 < (x : ℝ)`, i.e. `x ∈ (0, 1]`. -/
theorem iSup_repairedExample2T_ratio_lt_top_iff (f g : Example2X) (x : unitInterval) :
    (⨆ k : Example2X,
        (‖WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ x (repairedExample2T g k) /
            (paperExample2F f k : ℂ)‖₊ : ENNReal)) < ⊤ ↔
      0 < (x : ℝ) := by
  rw [lt_top_iff_ne_top, Ne, iSup_nnnorm_eq_top_iff_not_isBounded_range, Classical.not_not,
    isBounded_repairedExample2T_ratio_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (unitInterval.nonneg x) hne.symm, ne_of_gt⟩

/-- For any `f, g : Example2X`, the set of characters `m` in `characterSpace ℂ C(unitInterval, ℂ)`
for which `k ↦ m (repairedExample2T g k) / paperExample2F f k` is bounded is not closed. -/
theorem not_isClosed_boundedCharacterSet_repairedExample2T (f g : Example2X) :
    ¬ IsClosed
      {m : WeakDual.characterSpace ℂ C(unitInterval, ℂ) |
        Bornology.IsBounded
          (Set.range fun k : Example2X ↦
            m (repairedExample2T g k) / (paperExample2F f k : ℂ))} := by
  intro hclosed
  let ev := WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ
  let bddSet : Set (WeakDual.characterSpace ℂ C(unitInterval, ℂ)) :=
    {m | Bornology.IsBounded
      (Set.range fun k : Example2X ↦ m (repairedExample2T g k) / (paperExample2F f k : ℂ))}
  have hpre : IsClosed (ev ⁻¹' bddSet) := hclosed.preimage ev.continuous
  have hset : ev ⁻¹' bddSet = {x : unitInterval | (x : ℝ) ≠ 0} := by
    ext x
    exact isBounded_repairedExample2T_ratio_iff f g x
  rw [hset] at hpre
  let u : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have hu_mem : ∀ n : ℕ, u n ∈ {x : unitInterval | (x : ℝ) ≠ 0} := by
    intro n
    change (1 : ℝ) / ((n : ℝ) + 1) ≠ 0
    positivity
  have hu_tendsto_real : Filter.Tendsto (fun n : ℕ ↦ (u n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds (0 : unitInterval)) :=
    tendsto_subtype_rng.mpr hu_tendsto_real
  have h0_mem : (0 : unitInterval) ∈ {x : unitInterval | (x : ℝ) ≠ 0} :=
    hpre.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  exact h0_mem rfl

/-! ### Sincov character locus and $C^*$-algebra restriction homomorphisms -/

/-- For a mapping `T : X → X → A` into a commutative normed `ℂ`-algebra `A`, the Sincov character
locus `sincovCharacterSet T` consists of those characters `m` for which `(f, g) ↦ m(T f g)`
satisfies the multiplicative Sincov equation. -/
def sincovCharacterSet {X A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    (T : X → X → A) : Set (WeakDual.characterSpace ℂ A) :=
  {m | IsSincov (fun f g ↦ m (T f g))}

/-- Definitional unfolding of `sincovCharacterSet`. -/
lemma sincovCharacterSet_def {X A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    (T : X → X → A) :
    sincovCharacterSet T =
      {m : WeakDual.characterSpace ℂ A | IsSincov (fun f g ↦ m (T f g))} := by
  rfl

/-- Membership characterization for `sincovCharacterSet`. -/
@[simp, grind =]
lemma mem_sincovCharacterSet_iff {X A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    {T : X → X → A} {m : WeakDual.characterSpace ℂ A} :
    m ∈ sincovCharacterSet T ↔ IsSincov (fun f g ↦ m (T f g)) := by
  rfl

/-- The Sincov character locus `sincovCharacterSet T` is a closed subset of
`WeakDual.characterSpace ℂ A`. -/
theorem isClosed_sincovCharacterSet {X A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    (T : X → X → A) :
    IsClosed (sincovCharacterSet T) := by
  have heq : sincovCharacterSet T =
      ⋂ (f : X) (g : X) (h : X),
        {m : WeakDual.characterSpace ℂ A | m (T f h) = m (T f g) * m (T g h)} := by
    ext m
    simp [mem_sincovCharacterSet_iff, isSincov_iff]
  rw [heq]
  refine isClosed_iInter fun f ↦ isClosed_iInter fun g ↦ isClosed_iInter fun h ↦ ?_
  exact isClosed_eq (WeakDual.gelfandTransform ℂ A (T f h)).continuous
    ((WeakDual.gelfandTransform ℂ A (T f g)).continuous.mul
      (WeakDual.gelfandTransform ℂ A (T g h)).continuous)

/-- For a commutative complex Banach algebra `A`, the closed Sincov character locus
`sincovCharacterSet T` is compact in the weak-star topology. -/
instance instCompactSpaceSincovCharacterSet {X A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (T : X → X → A) :
    CompactSpace ↥(sincovCharacterSet T) :=
  isCompact_iff_compactSpace.mp (isClosed_sincovCharacterSet T).isCompact

/-- The Sincov $C^*$-algebra factor `C(↥(sincovCharacterSet T), ℂ)` of continuous complex-valued
functions on the compact Sincov character locus. -/
abbrev SincovCStarPart {X A : Type*} [CommCStarAlgebra A] (T : X → X → A) : Type _ :=
  C(↥(sincovCharacterSet T), ℂ)

/-- The complement $C^*$-algebra factor `↥(sincovCharacterSet T)ᶜ →ᵇ ℂ` of bounded continuous
complex-valued functions on the complement of the Sincov character locus. -/
abbrev BoundedCStarPart {X A : Type*} [CommCStarAlgebra A] (T : X → X → A) : Type _ :=
  ↥(sincovCharacterSet T)ᶜ →ᵇ ℂ

/-- Restriction of the Gelfand ${}^*$-isomorphism of a commutative $C^*$-algebra `A` to the closed
Sincov character locus `sincovCharacterSet T`. -/
noncomputable def sincovStarHom {X A : Type*} [CommCStarAlgebra A]
    (T : X → X → A) : A →⋆ₐ[ℂ] SincovCStarPart T :=
  (ContinuousMap.compStarAlgHom' ℂ ℂ
    ⟨Subtype.val, continuous_subtype_val⟩).comp (gelfandStarTransform A).toStarAlgHom

/-- Pointwise evaluation of `sincovStarHom` at a character in `sincovCharacterSet T`. -/
@[simp, grind =]
lemma sincovStarHom_apply {X A : Type*} [CommCStarAlgebra A] (T : X → X → A) (a : A)
    (m : ↥(sincovCharacterSet T)) :
    sincovStarHom T a m = m.1 a := by
  rfl

/-- Restriction of the Gelfand ${}^*$-isomorphism of a commutative $C^*$-algebra `A` to bounded
continuous functions on the complement `(sincovCharacterSet T)ᶜ`. -/
noncomputable def boundedStarHom {X A : Type*} [CommCStarAlgebra A]
    (T : X → X → A) : A →⋆ₐ[ℂ] BoundedCStarPart T where
  toFun a := (BoundedContinuousFunction.mkOfCompact (gelfandStarTransform A a)).domRestrict
    (sincovCharacterSet T)ᶜ
  map_one' := by ext m; exact map_one m.1
  map_mul' a b := by ext m; exact map_mul m.1 a b
  map_zero' := by ext m; exact map_zero m.1
  map_add' a b := by ext m; exact map_add m.1 a b
  commutes' c := by ext m; exact AlgHomClass.commutes m.1 c
  map_star' a := by ext m; exact map_star m.1 a

/-- Pointwise evaluation of `boundedStarHom` at a character in `(sincovCharacterSet T)ᶜ`. -/
@[simp, grind =]
lemma boundedStarHom_apply {X A : Type*} [CommCStarAlgebra A] (T : X → X → A) (a : A)
    (m : ↥(sincovCharacterSet T)ᶜ) :
    boundedStarHom T a m = m.1 a := by
  rfl

/-! ### Disproof of uniform norm boundedness in Proposition  -/

/-- On the commutative $C^*$-algebra `C(unitInterval, ℂ)`, the delta-Sincov pair
`(repairedExample2T, paperExample2F)` admits no isometric pair of ${}^*$-homomorphisms `(Λ₁, Λ₂)`
into a non-unital $C^*$-algebra `B` and a normed ${}^*$-algebra `C` for which `Λ₁ ∘ T` satisfies
the Sincov equation and `{Λ₂(T(g, k) / F(f, k)) : k ∈ Example2X}` is norm bounded in `C`. -/
theorem not_cstar_normBounded_decomposition_repairedExample2
    {B : Type*} [NonUnitalCStarAlgebra B]
    {C : Type*} [NonUnitalNormedRing C] [StarRing C] [NormedSpace ℂ C]
    (Λ₁ : C(unitInterval, ℂ) →⋆ₙₐ[ℂ] B)
    (Λ₂ : C(unitInterval, ℂ) →⋆ₙₐ[ℂ] C)
    (hsincov : IsSincov (fun f g ↦ Λ₁ (repairedExample2T f g)))
    (hisom : Isometry (fun a : C(unitInterval, ℂ) ↦ (Λ₁ a, Λ₂ a))) :
    ¬ ∀ f g : Example2X, Bornology.IsBounded
      (Set.range fun k : Example2X ↦
        Λ₂ (((paperExample2F f k : ℂ))⁻¹ • repairedExample2T g k)) := by
  intro hbounded
  have hisom_norm : ∀ u : C(unitInterval, ℂ), ‖u‖ = max ‖Λ₁ u‖ ‖Λ₂ u‖ := by
    intro u
    have h0 := hisom.norm_map_of_map_zero (f := fun a : C(unitInterval, ℂ) ↦ (Λ₁ a, Λ₂ a))
      (by simp) u
    rw [Prod.norm_def] at h0
    exact h0.symm
  have hΛ₂_le : ∀ u : C(unitInterval, ℂ), ‖Λ₂ u‖ ≤ ‖u‖ := by
    intro u
    rw [hisom_norm u]
    exact le_max_right _ _
  let g : Example2X := example2Quad
  let a₀ : C(unitInterval, ℂ) :=
    repairedExample2T g g - repairedExample2T g g * repairedExample2T g g
  have ha₀_apply : ∀ x : unitInterval, a₀ x = (x : ℂ) * (1 - (x : ℂ)) := by
    intro x
    have hg_ne : (g.1 x : ℂ) ≠ 0 := example2_coe_ne_zero g x
    change repairedExample2T g g x - repairedExample2T g g x * repairedExample2T g g x = _
    rw [repairedExample2T_apply]
    field_simp [hg_ne]
    ring
  have hΛ₁_a₀ : Λ₁ a₀ = 0 := by
    dsimp [a₀]
    rw [map_sub, map_mul, ← hsincov.eq_mul g g g, sub_self]
  let b : Example2X → C(unitInterval, ℂ) :=
    fun k ↦ ((paperExample2F g k : ℂ))⁻¹ • repairedExample2T g k
  have hb_bdd := hbounded g g
  rw [isBounded_iff_forall_norm_le] at hb_bdd
  rcases hb_bdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hΛ₂_b_le : ∀ k : Example2X, ‖Λ₂ (b k)‖ ≤ M := fun k ↦
    (hM₀ _ ⟨k, rfl⟩).trans (le_max_left _ _)
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ : 0 < φ := paperExample2F_pos g g
  let ε : ℝ := min (1 / 2) (1 / (16 * φ * (M + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_34 : ε ≤ 3 / 4 := hε_le_half.trans (by norm_num)
  let kε : Example2X := example2Shift ε hε_pos hε_le_34
  have hden_ne : ∀ x : unitInterval, ((x : ℂ) + (ε : ℂ)) ≠ 0 := by
    intro x
    have hpos : 0 < (x : ℝ) + ε := add_pos_of_nonneg_of_pos (unitInterval.nonneg x) hε_pos
    exact_mod_cast hpos.ne'
  let qε : C(unitInterval, ℂ) :=
    ⟨fun x : unitInterval ↦ 1 / ((x : ℂ) + (ε : ℂ)), by
      refine Continuous.div continuous_const ?_ hden_ne
      exact (Complex.continuous_ofReal.comp continuous_subtype_val).add continuous_const⟩
  let ψε : C(unitInterval, ℂ) := qε * a₀
  have hψε_apply : ∀ x : unitInterval,
      ψε x = (((x : ℝ) * (1 - (x : ℝ)) / ((x : ℝ) + ε) : ℝ) : ℂ) := by
    intro x
    change qε x * a₀ x = _
    rw [ha₀_apply x]
    dsimp [qε]
    push_cast
    ring
  have hψε_norm : ‖ψε‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
    rw [hψε_apply x, Complex.norm_real, Real.norm_eq_abs]
    have hx0 : 0 ≤ (x : ℝ) := unitInterval.nonneg x
    have hx1 : 0 ≤ 1 - (x : ℝ) := unitInterval.one_sub_nonneg x
    have hden_pos : 0 < (x : ℝ) + ε := add_pos_of_nonneg_of_pos hx0 hε_pos
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hx0 hx1) hden_pos.le), div_le_one hden_pos]
    nlinarith [unitInterval.le_one x, hε_pos]
  have hΛ₁_prod : Λ₁ (ψε * b kε) = 0 := by
    dsimp [ψε]
    rw [mul_assoc, map_mul, map_mul, hΛ₁_a₀, zero_mul, mul_zero]
  have hprod_norm_le : ‖ψε * b kε‖ ≤ M := by
    rw [hisom_norm (ψε * b kε), hΛ₁_prod, norm_zero, max_eq_right (norm_nonneg _), map_mul]
    calc
      ‖Λ₂ ψε * Λ₂ (b kε)‖ ≤ ‖Λ₂ ψε‖ * ‖Λ₂ (b kε)‖ := norm_mul_le _ _
      _ ≤ 1 * M :=
        mul_le_mul (hΛ₂_le ψε |>.trans hψε_norm) (hΛ₂_b_le kε) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hxε_mem : ε ∈ unitInterval := ⟨hε_pos.le, hε_le_half.trans (by norm_num)⟩
  let xε : unitInterval := ⟨ε, hxε_mem⟩
  have heval_le : ‖(ψε * b kε) xε‖ ≤ M :=
    (ContinuousMap.norm_coe_le_norm (ψε * b kε) xε).trans hprod_norm_le
  have hbkε_xε : b kε xε =
      (((1 - ε) * (ε ^ 2 + 1) / (φ * (2 * ε)) : ℝ) : ℂ) := by
    change ((paperExample2F g kε : ℂ))⁻¹ * repairedExample2T g kε xε = _
    rw [repairedExample2T_apply, paperExample2F_apply]
    have hgx : g.1 xε = ε ^ 2 + 1 := rfl
    have hkx : kε.1 xε = ε + ε := rfl
    have hxε_coe : (xε : ℝ) = ε := rfl
    rw [hgx, hkx, hxε_coe]
    have hφ_def : (1 + Real.sqrt 5) / 2 = φ := rfl
    rw [hφ_def]
    have h2ε_ne : ((ε + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hφ_ne : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ.ne'
    push_cast
    field_simp [h2ε_ne, hφ_ne]
    ring
  have hψε_xε : ψε xε = (((1 - ε) / 2 : ℝ) : ℂ) := by
    rw [hψε_apply xε]
    have hxε_coe : (xε : ℝ) = ε := rfl
    rw [hxε_coe]
    congr 1
    have h2ε_ne : ε + ε ≠ 0 := by linarith
    field_simp [h2ε_ne]
    ring
  have hval_xε : (ψε * b kε) xε =
      ((((1 - ε) / 2) * ((1 - ε) * (ε ^ 2 + 1) / (φ * (2 * ε))) : ℝ) : ℂ) := by
    change ψε xε * b kε xε = _
    rw [hψε_xε, hbkε_xε]
    push_cast
    rfl
  rw [hval_xε, Complex.norm_real, Real.norm_eq_abs] at heval_le
  have hpos_val : 0 ≤ ((1 - ε) / 2) * ((1 - ε) * (ε ^ 2 + 1) / (φ * (2 * ε))) := by
    have h1ε : 0 ≤ 1 - ε := by linarith
    have hsq1 : 0 ≤ ε ^ 2 + 1 := by positivity
    positivity
  rw [abs_of_nonneg hpos_val] at heval_le
  have hnum_ge : (1 / 4 : ℝ) ≤ (1 - ε) * (1 - ε) * (ε ^ 2 + 1) := by
    have h1ε : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
    have hsq : (1 / 4 : ℝ) ≤ (1 - ε) * (1 - ε) := by nlinarith
    have hone : (1 : ℝ) ≤ ε ^ 2 + 1 := by nlinarith [sq_nonneg ε]
    nlinarith
  have hlower : 1 / (16 * φ * ε) ≤ ((1 - ε) / 2) * ((1 - ε) * (ε ^ 2 + 1) / (φ * (2 * ε))) := by
    have h4φε_ne : (4 * φ * ε : ℝ) ≠ 0 := by positivity
    have hrew : ((1 - ε) / 2) * ((1 - ε) * (ε ^ 2 + 1) / (φ * (2 * ε))) =
        ((1 - ε) * (1 - ε) * (ε ^ 2 + 1)) / (4 * φ * ε) := by
      field_simp [hφ.ne', hε_pos.ne']
      ring
    have hrew2 : (1 : ℝ) / (16 * φ * ε) = (1 / 4) / (4 * φ * ε) := by
      field_simp [hφ.ne', hε_pos.ne']
      ring
    rw [hrew, hrew2]
    exact div_le_div_of_nonneg_right hnum_ge (by positivity)
  have hε_upper : ε ≤ 1 / (16 * φ * (M + 1)) := min_le_right _ _
  have hM1_le : M + 1 ≤ 1 / (16 * φ * ε) := by
    have hmul : 16 * φ * ε * (M + 1) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < 16 * φ * (M + 1))).mp hε_upper
      linarith
    exact (le_div_iff₀ (by positivity : 0 < 16 * φ * ε)).mpr (by linarith)
  linarith

/-- Existential unital corollary of `not_cstar_normBounded_decomposition_repairedExample2`,
showing that no unital $C^*$-algebra `B`, normed $C^*$-algebra `C`, and unital ${}^*$-homomorphisms
`Λ₁, Λ₂` on `C(unitInterval, ℂ)` simultaneously make `Λ₁ ∘ repairedExample2T` Sincov, `(Λ₁, Λ₂)`
isometric, and `{Λ₂(repairedExample2T g k / paperExample2F f k) : k}` norm bounded in `C`. -/
theorem not_exists_unital_cstar_normBounded_repairedExample2.{u, v} :
    ¬ ∃ (B : Type u) (C : Type v) (_ : CStarAlgebra B) (_ : NormedRing C) (_ : StarRing C)
        (_ : CStarRing C) (_ : NormedAlgebra ℂ C) (_ : StarModule ℂ C)
        (Λ₁ : C(unitInterval, ℂ) →⋆ₐ[ℂ] B) (Λ₂ : C(unitInterval, ℂ) →⋆ₐ[ℂ] C),
        IsSincov (fun f g ↦ Λ₁ (repairedExample2T f g)) ∧
        Isometry (StarAlgHom.prod Λ₁ Λ₂) ∧
        ∀ f g : Example2X, Bornology.IsBounded
          (Set.range fun k : Example2X ↦
            Λ₂ (((paperExample2F f k : ℂ))⁻¹ • repairedExample2T g k)) := by
  rintro ⟨B, C, hB, hCRing, hCStarRing, hCCStar, hCAlg, hCStarMod, Λ₁, Λ₂, hsincov, hisom, hbdd⟩
  exact not_cstar_normBounded_decomposition_repairedExample2
    Λ₁.toNonUnitalStarAlgHom Λ₂.toNonUnitalStarAlgHom hsincov hisom hbdd

/-- Refutation of Section 3, Proposition  (`main.tex:379–404`,
`arXiv:2303.03783v1`) under all standing and local hypotheses: on the nonempty domain `Example2X`
and unital commutative $C^*$-algebra `C(unitInterval, ℂ)`, the pair
`(repairedExample2T, paperExample2F)` has strictly positive control and satisfies `IsDeltaSincov`,
yet admits no Banach (or non-unital) $C^*$-algebra `B`, normed ${}^*$-algebra `C`, and
${}^*$-homomorphisms `Λ₁, Λ₂` for which `Λ₁ ∘ T` solves the Sincov equation, `(Λ₁, Λ₂)` is an
isometry for the product max-norm, and `{Λ₂ ((F f k)⁻¹ • T g k) : k}` is norm bounded in `C`. -/
theorem refutation_prop_cstar_normBounded.{u, v} :
    Nonempty Example2X ∧
      (∀ f g : Example2X, 0 < paperExample2F f g) ∧
      IsDeltaSincov repairedExample2T paperExample2F ∧
      ¬ ∃ (B : Type u) (C : Type v) (_ : NonUnitalCStarAlgebra B)
          (_ : NonUnitalNormedRing C) (_ : StarRing C) (_ : NormedSpace ℂ C)
          (Λ₁ : C(unitInterval, ℂ) →⋆ₙₐ[ℂ] B) (Λ₂ : C(unitInterval, ℂ) →⋆ₙₐ[ℂ] C),
          IsSincov (fun f g ↦ Λ₁ (repairedExample2T f g)) ∧
          Isometry (fun a : C(unitInterval, ℂ) ↦ (Λ₁ a, Λ₂ a)) ∧
          ∀ f g : Example2X, Bornology.IsBounded
            (Set.range fun k : Example2X ↦
              Λ₂ (((paperExample2F f k : ℂ))⁻¹ • repairedExample2T g k)) := by
  refine ⟨inferInstance, paperExample2F_pos, isDeltaSincov_repairedExample2T, ?_⟩
  rintro ⟨B, C, _, _, _, _, Λ₁, Λ₂, hsincov, hisom, hbdd⟩
  exact not_cstar_normBounded_decomposition_repairedExample2 Λ₁ Λ₂ hsincov hisom hbdd

/-! ### Unconditional pointwise decomposition and uniform norm-bounded criterion -/

private lemma norm_character_apply_le_of_commCStar {A : Type*} [CommCStarAlgebra A]
    (m : WeakDual.characterSpace ℂ A) (a : A) :
    ‖m a‖ ≤ ‖a‖ := by
  have hisom : ‖WeakDual.gelfandTransform ℂ A a‖ = ‖a‖ :=
    (gelfandTransform_isometry A).norm_map_of_map_zero (map_zero _) a
  simpa [hisom] using ContinuousMap.norm_coe_le_norm (WeakDual.gelfandTransform ℂ A a) m

private lemma norm_eq_max_sincov_bounded {X A : Type*} [CommCStarAlgebra A]
    (T : X → X → A) (a : A) :
    ‖a‖ = max ‖sincovStarHom T a‖ ‖boundedStarHom T a‖ := by
  have hisom : ‖a‖ = ‖gelfandStarTransform A a‖ :=
    ((gelfandTransform_isometry A).norm_map_of_map_zero (map_zero _) a).symm
  rw [hisom]
  let τ : C(WeakDual.characterSpace ℂ A, ℂ) := gelfandStarTransform A a
  change ‖τ‖ = max ‖sincovStarHom T a‖ ‖boundedStarHom T a‖
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (le_max_of_le_left (norm_nonneg _))).mpr fun m ↦ ?_
    by_cases hm : m ∈ sincovCharacterSet T
    · exact (ContinuousMap.norm_coe_le_norm (sincovStarHom T a) ⟨m, hm⟩).trans (le_max_left _ _)
    · exact (BoundedContinuousFunction.norm_coe_le_norm (boundedStarHom T a) ⟨m, hm⟩).trans
        (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine (ContinuousMap.norm_le _ (norm_nonneg τ)).mpr fun m ↦ ?_
      exact ContinuousMap.norm_coe_le_norm τ m.1
    · refine (BoundedContinuousFunction.norm_le (norm_nonneg τ)).mpr fun m ↦ ?_
      exact ContinuousMap.norm_coe_le_norm τ m.1

/-- Unconditional Gelfand decomposition for delta-Sincov mappings in a commutative $C^*$-algebra:
for any `(T, F)` satisfying `IsDeltaSincov T F` with `F > 0`,
1. `sincovStarHom T ∘ T` satisfies the exact multiplicative Sincov equation in `SincovCStarPart T`,
2. `(sincovStarHom T, boundedStarHom T)` is an isometric ${}^*$-algebra homomorphism into
   `SincovCStarPart T × BoundedCStarPart T`, and
3. for every `f, g : X` and every character `m ∈ (sincovCharacterSet T)ᶜ`, the scalar family
   `{boundedStarHom T ((F f k)⁻¹ • T g k) m : k ∈ X}` is bounded in `ℂ`. -/
theorem cstar_decomposition_pointwise {X A : Type*} [CommCStarAlgebra A]
    {T : X → X → A} {F : X → X → ℝ}
    (hF : ∀ f g : X, 0 < F f g) (hTF : IsDeltaSincov T F) :
    IsSincov (fun f g ↦ sincovStarHom T (T f g)) ∧
      Isometry (StarAlgHom.prod (sincovStarHom T) (boundedStarHom T)) ∧
      ∀ (f g : X) (m : ↥(sincovCharacterSet T)ᶜ),
        Bornology.IsBounded
          (Set.range fun k : X ↦ boundedStarHom T (((F f k : ℂ))⁻¹ • T g k) m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isSincov_iff]
    intro f g h
    ext m
    exact m.2.eq_mul f g h
  · refine AddMonoidHomClass.isometry_of_norm
      (StarAlgHom.prod (sincovStarHom T) (boundedStarHom T)) fun a ↦ ?_
    rw [Prod.norm_def]
    exact (norm_eq_max_sincov_bounded T a).symm
  · intro f g m
    by_contra hunb
    apply m.2
    rw [mem_sincovCharacterSet_iff]
    have hSm : IsDeltaSincov (fun x y ↦ m.1 (T x y)) F :=
      hTF.comp_nonUnitalRingHom (WeakDual.CharacterSpace.toNonUnitalAlgHom m.1)
        (norm_character_apply_le_of_commCStar m.1)
    refine isSincov_of_isDeltaSincov_of_unbounded hF hSm ⟨f, g, ?_⟩
    intro hbdd
    apply hunb
    convert hbdd using 1
    ext z
    simp [div_eq_inv_mul, map_smul, smul_eq_mul]

/-- Existential packaging of `cstar_decomposition_pointwise`: every delta-Sincov mapping into a
commutative $C^*$-algebra `A` admits a commutative $C^*$-algebra `B`, a topological space `Ω`, and
an isometric pair of unital ${}^*$-homomorphisms `Λ₁ : A →⋆ₐ[ℂ] B` and `Λ₂ : A →⋆ₐ[ℂ] (Ω →ᵇ ℂ)`
such that `Λ₁ ∘ T` solves the Sincov equation and `k ↦ Λ₂ ((F f k)⁻¹ • T g k) ω` is bounded at
every point `ω : Ω`. -/
theorem exists_cstar_pointwiseBounded_decomposition.{u, v} {X : Type v} {A : Type u}
    [CommCStarAlgebra A] {T : X → X → A} {F : X → X → ℝ}
    (hF : ∀ f g : X, 0 < F f g) (hTF : IsDeltaSincov T F) :
    ∃ (B Ω : Type u) (_ : CommCStarAlgebra B) (_ : TopologicalSpace Ω)
      (Λ₁ : A →⋆ₐ[ℂ] B) (Λ₂ : A →⋆ₐ[ℂ] (Ω →ᵇ ℂ)),
      IsSincov (fun f g ↦ Λ₁ (T f g)) ∧
        Isometry (StarAlgHom.prod Λ₁ Λ₂) ∧
        ∀ (f g : X) (ω : Ω),
          Bornology.IsBounded
            (Set.range fun k : X ↦ Λ₂ (((F f k : ℂ))⁻¹ • T g k) ω) := by
  rcases cstar_decomposition_pointwise hF hTF with ⟨hsincov, hisom, hpt⟩
  exact ⟨SincovCStarPart T, ↥(sincovCharacterSet T)ᶜ, inferInstance, inferInstance,
    sincovStarHom T, boundedStarHom T, hsincov, hisom, hpt⟩

/-- Exact criterion for norm boundedness in `BoundedCStarPart T`: for positive control `F` and
fixed `f, g : X`, the family `{boundedStarHom T ((F f k)⁻¹ • T g k) : k ∈ X}` is norm bounded in
`BoundedCStarPart T` if and only if the pointwise character ratios `‖m(T g k)‖ / F f k` admit a
uniform bound independent of both `m ∈ (sincovCharacterSet T)ᶜ` and `k ∈ X`. -/
theorem isBounded_boundedStarHom_ratio_iff {X A : Type*} [CommCStarAlgebra A]
    (T : X → X → A) {F : X → X → ℝ} (hF : ∀ f g : X, 0 < F f g) (f g : X) :
    Bornology.IsBounded
        (Set.range fun k : X ↦ boundedStarHom T (((F f k : ℂ))⁻¹ • T g k)) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : ↥(sincovCharacterSet T)ᶜ) (k : X),
        ‖m.1 (T g k)‖ / F f k ≤ M := by
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, le_max_right C 0, fun m k ↦ ?_⟩
    have hk : ‖boundedStarHom T (((F f k : ℂ))⁻¹ • T g k)‖ ≤ max C 0 :=
      (hC _ ⟨k, rfl⟩).trans (le_max_left C 0)
    have hm := (BoundedContinuousFunction.norm_coe_le_norm
      (boundedStarHom T (((F f k : ℂ))⁻¹ • T g k)) m).trans hk
    rwa [boundedStarHom_apply, map_smul, smul_eq_mul, ← div_eq_inv_mul, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hF f k)] at hm
  · rintro ⟨M, hM, hbound⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    refine (BoundedContinuousFunction.norm_le hM).mpr fun m ↦ ?_
    rw [boundedStarHom_apply, map_smul, smul_eq_mul, ← div_eq_inv_mul, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hF f k)]
    exact hbound m k

/-- Whenever the complement `(sincovCharacterSet T)ᶜ` of the Sincov character locus is finite (in
particular whenever `WeakDual.characterSpace ℂ A` is finite), the Gelfand decomposition satisfies
the full uniform norm-boundedness conclusion in `BoundedCStarPart T` for all `f, g : X`. -/
theorem cstar_decomposition_normBounded_of_finite {X A : Type*} [CommCStarAlgebra A]
    {T : X → X → A} {F : X → X → ℝ}
    (hF : ∀ f g : X, 0 < F f g) (hTF : IsDeltaSincov T F)
    [Finite ↥(sincovCharacterSet T)ᶜ] :
    IsSincov (fun f g ↦ sincovStarHom T (T f g)) ∧
      Isometry (StarAlgHom.prod (sincovStarHom T) (boundedStarHom T)) ∧
      ∀ f g : X, Bornology.IsBounded
        (Set.range fun k : X ↦ boundedStarHom T (((F f k : ℂ))⁻¹ • T g k)) := by
  rcases cstar_decomposition_pointwise hF hTF with ⟨hsincov, hisom, hpt⟩
  refine ⟨hsincov, hisom, fun f g ↦ ?_⟩
  rw [isBounded_boundedStarHom_ratio_iff T hF f g]
  let _ : Fintype ↥(sincovCharacterSet T)ᶜ := Fintype.ofFinite ↥(sincovCharacterSet T)ᶜ
  have hex : ∀ m : ↥(sincovCharacterSet T)ᶜ,
      ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ k : X, ‖m.1 (T g k)‖ / F f k ≤ Cm := by
    intro m
    have hm := hpt f g m
    rw [isBounded_iff_forall_norm_le] at hm
    rcases hm with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right C 0, fun k ↦ ?_⟩
    have hk := (hC _ ⟨k, rfl⟩).trans (le_max_left C 0)
    dsimp only at hk
    rwa [boundedStarHom_apply, map_smul, smul_eq_mul, ← div_eq_inv_mul, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hF f k)] at hk
  choose C hC_nonneg hC_le using hex
  refine ⟨∑ m : ↥(sincovCharacterSet T)ᶜ, C m, Finset.sum_nonneg fun m _ ↦ hC_nonneg m,
    fun m k ↦ (hC_le m k).trans ?_⟩
  exact Finset.single_le_sum (fun m' _ ↦ hC_nonneg m') (Finset.mem_univ m)

/-- Non-degeneracy of the Gelfand decomposition on `C(unitInterval, ℂ)` for `repairedExample2T`:
evaluations at `0` and `1` belong to `sincovCharacterSet repairedExample2T`, evaluation at `1 / 2`
belongs to `(sincovCharacterSet repairedExample2T)ᶜ`, and consequently both
`sincovCharacterSet repairedExample2T` and `(sincovCharacterSet repairedExample2T)ᶜ` are
nonempty. -/
theorem repairedExample2_sincovCharacterSet_nontrivial :
    WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ 0 ∈
        sincovCharacterSet repairedExample2T ∧
      WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ 1 ∈
        sincovCharacterSet repairedExample2T ∧
      (sincovCharacterSet repairedExample2T).Nonempty ∧
      (sincovCharacterSet repairedExample2T)ᶜ.Nonempty := by
  have h0 :
      WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ 0 ∈
        sincovCharacterSet repairedExample2T := by
    rw [mem_sincovCharacterSet_iff, isSincov_iff]
    intro f g h
    simp only [WeakDual.CharacterSpace.continuousMapEval_apply_apply, repairedExample2T_apply,
      Set.Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul]
    have hg_ne : (g.1 0 : ℂ) ≠ 0 := example2_coe_ne_zero g 0
    field_simp [hg_ne]
  have h1 :
      WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ 1 ∈
        sincovCharacterSet repairedExample2T := by
    rw [mem_sincovCharacterSet_iff, isSincov_iff]
    intro f g h
    simp [Set.Icc.coe_one]
  refine ⟨h0, h1, ⟨_, h0⟩,
    ⟨WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ ⟨1 / 2, by norm_num⟩, ?_⟩⟩
  rw [Set.mem_compl_iff, mem_sincovCharacterSet_iff, isSincov_iff]
  push Not
  let xhalf : unitInterval := ⟨1 / 2, by norm_num⟩
  refine ⟨example2Quad, example2Quad, example2Quad, ?_⟩
  simp only [WeakDual.CharacterSpace.continuousMapEval_apply_apply, repairedExample2T_apply]
  have hg_ne : (example2Quad.1 xhalf : ℂ) ≠ 0 := example2_coe_ne_zero example2Quad xhalf
  intro heq
  have hval : (1 - (xhalf : ℂ)) * (example2Quad.1 xhalf : ℂ) / (example2Quad.1 xhalf : ℂ) =
      1 / 2 := by
    rw [mul_div_cancel_right₀ _ hg_ne]
    dsimp [xhalf]
    norm_num
  rw [hval] at heq
  norm_num at heq

/-- Non-degenerate witness for `cstar_decomposition_normBounded_of_finite` on the two-point-spectrum
commutative $C^*$-algebra `ℂ × ℂ` over `X = ℝ`: `T(r, s) = (exp(r - s), 1 / 2)` and constant control
`F(r, s) = 2` jointly satisfy `0 < F`, `IsDeltaSincov T F`, finiteness of `(sincovCharacterSet T)ᶜ`,
nonemptiness of both `sincovCharacterSet T` and `(sincovCharacterSet T)ᶜ`, and the full uniform
norm-bounded Gelfand decomposition. -/
theorem cstar_decomposition_normBounded_of_finite_witness :
    let T : ℝ → ℝ → ℂ × ℂ := fun r s ↦ (Complex.exp ((r - s : ℝ) : ℂ), (1 / 2 : ℂ))
    let F : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    (∀ f g : ℝ, 0 < F f g) ∧
      IsDeltaSincov T F ∧
      (sincovCharacterSet T).Nonempty ∧
      (sincovCharacterSet T)ᶜ.Nonempty ∧
      Finite ↥(sincovCharacterSet T)ᶜ ∧
      IsSincov (fun f g ↦ sincovStarHom T (T f g)) ∧
      Isometry (StarAlgHom.prod (sincovStarHom T) (boundedStarHom T)) ∧
      ∀ f g : ℝ, Bornology.IsBounded
        (Set.range fun k : ℝ ↦ boundedStarHom T (((F f k : ℂ))⁻¹ • T g k)) := by
  intro T F
  have hF : ∀ f g : ℝ, 0 < F f g := fun _ _ ↦ by norm_num [F]
  have hTF : IsDeltaSincov T F := by
    rw [isDeltaSincov_iff]
    intro f g h
    have hfst : (T f h - T f g * T g h).1 = 0 := by
      dsimp [T]
      rw [← Complex.exp_add]
      have hexp : ((f - h : ℝ) : ℂ) = ((f - g : ℝ) : ℂ) + ((g - h : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hexp, sub_self]
    have hsnd : (T f h - T f g * T g h).2 = (1 / 4 : ℂ) := by
      dsimp [T]
      norm_num
    rw [Prod.norm_def, hfst, hsnd, norm_zero]
    have hquarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hquarter]
    norm_num [F]
  let χ₁ : WeakDual.characterSpace ℂ (ℂ × ℂ) :=
    ⟨WeakDual.toStrongDual.symm (ContinuousLinearMap.fst ℂ ℂ ℂ), by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
      exact ⟨rfl, fun _ _ ↦ rfl⟩⟩
  let χ₂ : WeakDual.characterSpace ℂ (ℂ × ℂ) :=
    ⟨WeakDual.toStrongDual.symm (ContinuousLinearMap.snd ℂ ℂ ℂ), by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
      exact ⟨rfl, fun _ _ ↦ rfl⟩⟩
  have hchar_eq : (Set.univ : Set (WeakDual.characterSpace ℂ (ℂ × ℂ))) = {χ₁, χ₂} := by
    ext m
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    have hprod : m (1, 0) * m (0, 1) = 0 := by
      rw [← map_mul]
      have h0 : ((1, 0) : ℂ × ℂ) * (0, 1) = 0 := by ext <;> simp
      rw [h0, map_zero]
    have hadd : m (1, 0) + m (0, 1) = 1 := by
      rw [← map_add]
      have h1 : ((1, 0) : ℂ × ℂ) + (0, 1) = 1 := by ext <;> simp
      rw [h1, map_one]
    have hdecomp : ∀ p : ℂ × ℂ, p = p.1 • ((1, 0) : ℂ × ℂ) + p.2 • ((0, 1) : ℂ × ℂ) := by
      intro p
      ext <;> simp
    rcases mul_eq_zero.mp hprod with h0 | h1
    · right
      ext p
      conv_lhs => rw [hdecomp p]
      rw [map_add, map_smul, map_smul, h0]
      have h2 : m (0, 1) = 1 := by linear_combination hadd - h0
      rw [h2]
      simp [χ₂]
      rfl
    · left
      ext p
      conv_lhs => rw [hdecomp p]
      rw [map_add, map_smul, map_smul, h1]
      have h2 : m (1, 0) = 1 := by linear_combination hadd - h1
      rw [h2]
      simp [χ₁]
      rfl
  have hχ₁_mem : χ₁ ∈ sincovCharacterSet T := by
    rw [mem_sincovCharacterSet_iff, isSincov_iff]
    intro f g h
    change Complex.exp ((f - h : ℝ) : ℂ) =
      Complex.exp ((f - g : ℝ) : ℂ) * Complex.exp ((g - h : ℝ) : ℂ)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hχ₂_nmem : χ₂ ∈ (sincovCharacterSet T)ᶜ := by
    rw [Set.mem_compl_iff, mem_sincovCharacterSet_iff, isSincov_iff]
    push Not
    refine ⟨0, 0, 0, ?_⟩
    change (1 / 2 : ℂ) ≠ (1 / 2 : ℂ) * (1 / 2 : ℂ)
    norm_num
  have : Finite (WeakDual.characterSpace ℂ (ℂ × ℂ)) := by
    have hfin : (Set.univ : Set (WeakDual.characterSpace ℂ (ℂ × ℂ))).Finite := by
      rw [hchar_eq]
      exact (Set.finite_singleton χ₂).insert χ₁
    exact Set.finite_univ_iff.mp hfin
  have : Finite ↥(sincovCharacterSet T)ᶜ := Subtype.finite
  rcases cstar_decomposition_normBounded_of_finite hF hTF with ⟨hsincov, hisom, hbdd⟩
  exact ⟨hF, hTF, ⟨χ₁, hχ₁_mem⟩, ⟨χ₂, hχ₂_nmem⟩, inferInstance, hsincov, hisom, hbdd⟩

end Papers.arxiv_2303_03783
