module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. del Carmen Listán-García, María Pilar
   Romero de la Rosa, "Korovkin-type approximation results through summability methods in the
   Applied Science", arXiv:2307.02515, https://arxiv.org/abs/2307.02515v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02515.SummabilityPreservers
public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Algebraic Bohman–Korovkin Theorems via Summability Methods

This module formalizes Section 2 of `arXiv:2307.02515v1`:
* Quantitative pointwise and uniform Korovkin bounds on `C([a, b], ℝ)` and `C([0, 1], ℝ)` for the
  three test monomials `1`, `t`, and `t^2` (repaired with an explicit `ε > 0` slack term).
* The general algebraic Korovkin approximation theorem (Theorem 2.3) for any linear summability
  method `R` on `C([a, b], ℝ)` or `C([0, 1], ℝ)` preserving relaxed norm inequalities or relaxed
  order-inequalities.
* Extension to positive linear operators `C([a, b], ℝ) →ₚ[ℝ] (Set.Icc a b →ᵇ ℝ)` taking values in
  bounded functions (Remark 2.4).
* Sharpness counterexample via the quadratic-truncation polynomial projection summability method on
  `C([0, 1], ℝ)` applied to Bernstein polynomials (Remark 2.5).

## Main declarations

* `Papers.arxiv_2307_02515.algTestZero`, `Papers.arxiv_2307_02515.algTestOne`,
  `Papers.arxiv_2307_02515.algTestTwo`, `Papers.arxiv_2307_02515.iccTestZero`,
  `Papers.arxiv_2307_02515.iccTestOne`, `Papers.arxiv_2307_02515.iccTestTwo`: canonical
  test monomials `1`, `t`, and `t^2` on `[0, 1]` and `[a, b]`.
* `Papers.arxiv_2307_02515.abs_apply_sub_le_korovkin_Icc`,
  `Papers.arxiv_2307_02515.norm_apply_sub_le_korovkin_Icc`,
  `Papers.arxiv_2307_02515.abs_apply_sub_le_korovkin_unitInterval`,
  `Papers.arxiv_2307_02515.norm_apply_sub_le_korovkin_unitInterval`: `ε`-relaxed pointwise and
  uniform Korovkin inequalities.
* `Papers.arxiv_2307_02515.korovkin_algebraic_of_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.korovkin_algebraic_of_preservesRelaxedOrderInequalities`,
  `Papers.arxiv_2307_02515.korovkin_algebraic_iff`,
  `Papers.arxiv_2307_02515.korovkin_Icc_iff`: Theorem 2.3 on `C([0, 1], ℝ)` and `C([a, b], ℝ)`.
* `Papers.arxiv_2307_02515.korovkin_Icc_to_boundedContinuous_iff`: Remark 2.4 for operators into
  bounded functions `Set.Icc a b →ᵇ ℝ`.
* `Papers.arxiv_2307_02515.bernsteinProjSummabilityMethod`,
  `Papers.arxiv_2307_02515.bernsteinProjSummabilityMethod_convergesTo_test`,
  `Papers.arxiv_2307_02515.not_bernsteinProjSummabilityMethod_convergesTo_cube`,
  `Papers.arxiv_2307_02515.not_bernsteinProjSummabilityMethod_preservesInequalities`: Remark 2.5
  counterexample showing inequality preservation cannot be omitted.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`, Section 2):
* Theorem 2.3 (lines 185–279): quantitative bounds (`(1)`–`(7)`) and three-monomial equivalence.
* Remark 2.4 (lines 283–285): extension to `L_n : C([a, b], ℝ) →ₚ[ℝ] B([a, b])`.
* Remark 2.5 (lines 287–300): quadratic-truncation summability method and Bernstein polynomial
  counterexample on `t^3`.

## Formalization Notes

In the proof of Theorem 2.3 (`main.tex`, lines 244–277), the
standalone `ε` term from the uniform-continuity bound is dropped when asserting a single
`ε`-independent constant `C > 0` in
`‖L_k f - f‖_∞ ≤ C (‖L_k 1 - 1‖_∞ + ‖L_k t - t‖_∞ + ‖L_k t^2 - t^2‖_∞)` (and absolute values
are omitted in the pointwise bounds). For non-Lipschitz continuous functions such as `f(t) = √t`
under Bernstein operators (`‖B_k f - f‖_∞ ≍ k^(-1/2)` while test-monomial errors are `O(k^(-1))`),
no `ε`-independent `C` exists; retaining `ε + C · (...)` repairs the inequalities and matches
`SummabilityMethod.PreservesRelaxedInequalities`.
-/

@[expose] public section

namespace Papers.arxiv_2307_02515

open Filter Set
open scoped Topology unitInterval Polynomial BoundedContinuousFunction

/-! ### Canonical Test Monomials -/

section TestMonomials

/-- The constant test monomial `e₀(t) = 1` on `C([0, 1], ℝ)`. -/
def algTestZero : C(unitInterval, ℝ) := 1

/-- Definitional unfolding of `algTestZero`. -/
lemma algTestZero_def : algTestZero = 1 := rfl

/-- Pointwise evaluation of `algTestZero`. -/
@[simp, grind =]
lemma algTestZero_apply (x : unitInterval) : algTestZero x = 1 := rfl

/-- The linear test monomial `e₁(t) = t` on `C([0, 1], ℝ)`. -/
def algTestOne : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)

/-- Definitional unfolding of `algTestOne`. -/
lemma algTestOne_def : algTestOne = ContinuousMap.restrict unitInterval (.id ℝ) := rfl

/-- Pointwise evaluation of `algTestOne`. -/
@[simp, grind =]
lemma algTestOne_apply (x : unitInterval) : algTestOne x = (x : ℝ) := rfl

/-- The quadratic test monomial `e₂(t) = t^2` on `C([0, 1], ℝ)`. -/
def algTestTwo : C(unitInterval, ℝ) := algTestOne ^ 2

/-- Definitional unfolding of `algTestTwo`. -/
lemma algTestTwo_def : algTestTwo = algTestOne ^ 2 := rfl

/-- Pointwise evaluation of `algTestTwo`. -/
@[simp, grind =]
lemma algTestTwo_apply (x : unitInterval) : algTestTwo x = (x : ℝ) ^ 2 := rfl

/-- The constant test monomial `e₀(t) = 1` on `C([a, b], ℝ)`. -/
def iccTestZero (a b : ℝ) : C(Set.Icc a b, ℝ) := 1

/-- Definitional unfolding of `iccTestZero`. -/
lemma iccTestZero_def (a b : ℝ) : iccTestZero a b = 1 := rfl

/-- Pointwise evaluation of `iccTestZero`. -/
@[simp, grind =]
lemma iccTestZero_apply (a b : ℝ) (x : Set.Icc a b) : iccTestZero a b x = 1 := rfl

/-- The linear test monomial `e₁(t) = t` on `C([a, b], ℝ)`. -/
def iccTestOne (a b : ℝ) : C(Set.Icc a b, ℝ) := ContinuousMap.restrict (Set.Icc a b) (.id ℝ)

/-- Definitional unfolding of `iccTestOne`. -/
lemma iccTestOne_def (a b : ℝ) :
    iccTestOne a b = ContinuousMap.restrict (Set.Icc a b) (.id ℝ) := rfl

/-- Pointwise evaluation of `iccTestOne`. -/
@[simp, grind =]
lemma iccTestOne_apply (a b : ℝ) (x : Set.Icc a b) : iccTestOne a b x = (x : ℝ) := rfl

/-- The quadratic test monomial `e₂(t) = t^2` on `C([a, b], ℝ)`. -/
def iccTestTwo (a b : ℝ) : C(Set.Icc a b, ℝ) := iccTestOne a b ^ 2

/-- Definitional unfolding of `iccTestTwo`. -/
lemma iccTestTwo_def (a b : ℝ) : iccTestTwo a b = iccTestOne a b ^ 2 := rfl

/-- Pointwise evaluation of `iccTestTwo`. -/
@[simp, grind =]
lemma iccTestTwo_apply (a b : ℝ) (x : Set.Icc a b) : iccTestTwo a b x = (x : ℝ) ^ 2 := rfl

private lemma algTestZero_eq_iccTestZero : algTestZero = iccTestZero 0 1 := rfl

private lemma algTestOne_eq_iccTestOne : algTestOne = iccTestOne 0 1 := rfl

private lemma algTestTwo_eq_iccTestTwo : algTestTwo = iccTestTwo 0 1 := rfl

end TestMonomials

/-! ### Quantitative Korovkin Inequalities -/

section QuantitativeBounds

private lemma oscillation_quadratic_bound {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K ≥ 0, ∀ (x t : Set.Icc a b), |f t - f x| ≤ ε / 2 + K * ((t : ℝ) - x) ^ 2 := by
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  refine ⟨2 * M / δ ^ 2, by positivity, fun x t ↦ ?_⟩
  by_cases htx : dist t x < δ
  · have hlt := hδ htx
    rw [Real.dist_eq] at hlt
    have hnn : 0 ≤ (2 * M / δ ^ 2) * ((t : ℝ) - x) ^ 2 := by positivity
    linarith
  · have hsq : 1 ≤ ((t : ℝ) - x) ^ 2 / δ ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hδ_pos)]
      have hdist : δ ≤ |(t : ℝ) - x| := by
        simpa [Subtype.dist_eq, Real.dist_eq] using not_lt.mp htx
      simpa [sq_abs] using pow_le_pow_left₀ hδ_pos.le hdist 2
    have hfx : |f t - f x| ≤ 2 * M := by
      have ht : |f t| ≤ ‖f‖ := f.norm_coe_le_norm t
      have hx : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
      linarith [abs_sub (f t) (f x)]
    have hscale : 2 * M ≤ (2 * M / δ ^ 2) * ((t : ℝ) - x) ^ 2 :=
      calc
        2 * M = 2 * M * 1 := (mul_one _).symm
        _ ≤ 2 * M * (((t : ℝ) - x) ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * M / δ ^ 2) * ((t : ℝ) - x) ^ 2 := by ring
    linarith

private lemma centralMoment_two_bound {a b : ℝ} (x : Set.Icc a b) (v0 v1 v2 : ℝ) :
    v2 - 2 * (x : ℝ) * v1 + (x : ℝ) ^ 2 * v0 ≤
      |v2 - (x : ℝ) ^ 2| + 2 * max |a| |b| * |v1 - (x : ℝ)| +
        (max |a| |b|) ^ 2 * |v0 - 1| := by
  let R : ℝ := max |a| |b|
  have hxR : |(x : ℝ)| ≤ R :=
    abs_le.mpr ⟨(by linarith [le_max_left |a| |b|, neg_abs_le a] : -R ≤ a).trans x.2.1,
      x.2.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have ht2 : |-2 * (x : ℝ) * (v1 - (x : ℝ))| ≤ 2 * R * |v1 - (x : ℝ)| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxR zero_le_two) (abs_nonneg _)
  have ht3 : |(x : ℝ) ^ 2 * (v0 - 1)| ≤ R ^ 2 * |v0 - 1| := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxR 2) (abs_nonneg _)
  calc
    v2 - 2 * (x : ℝ) * v1 + (x : ℝ) ^ 2 * v0
      = (v2 - (x : ℝ) ^ 2) + (-2 * (x : ℝ) * (v1 - (x : ℝ))) + (x : ℝ) ^ 2 * (v0 - 1) := by ring
    _ ≤ |v2 - (x : ℝ) ^ 2| + |-2 * (x : ℝ) * (v1 - (x : ℝ))| + |(x : ℝ) ^ 2 * (v0 - 1)| :=
      add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)
    _ ≤ |v2 - (x : ℝ) ^ 2| + 2 * R * |v1 - (x : ℝ)| + R ^ 2 * |v0 - 1| := by linarith

private lemma combine_korovkin_constants {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {ε K : ℝ}
    (hε : 0 < ε) (hK0 : 0 ≤ K) (x : Set.Icc a b) {v0 v1 v2 lf : ℝ}
    (hstep : |lf - f x| ≤ (ε / 2) * v0 +
      K * (v2 - 2 * (x : ℝ) * v1 + (x : ℝ) ^ 2 * v0) + |f x| * |v0 - 1|) :
    let R : ℝ := max |a| |b|
    let C : ℝ := max 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))
    |lf - f x| ≤ ε + C * (|v0 - 1| + |v1 - (x : ℝ)| + |v2 - (x : ℝ) ^ 2|) := by
  intro R C
  have hv0 : v0 ≤ 1 + |v0 - 1| := by linarith [le_abs_self (v0 - 1)]
  have hm := centralMoment_two_bound x v0 v1 v2
  have hC1 : ε / 2 + |f x| + K * R ^ 2 ≤ C := by
    have hfx : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
    have hKR2 : K * R ^ 2 ≤ K * max 1 (max (2 * R) (R ^ 2)) :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hK0
    linarith [le_max_right 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))]
  have hC2 : K * (2 * R) ≤ C := by
    have hK2R : K * (2 * R) ≤ K * max 1 (max (2 * R) (R ^ 2)) :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hK0
    have hnn : 0 ≤ ε / 2 + ‖f‖ := by positivity
    linarith [le_max_right 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))]
  have hC3 : K ≤ C := by
    have hK1 : K ≤ K * max 1 (max (2 * R) (R ^ 2)) := by
      simpa using mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (max (2 * R) (R ^ 2))) hK0
    have hnn : 0 ≤ ε / 2 + ‖f‖ := by positivity
    linarith [le_max_right 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))]
  calc
    |lf - f x| ≤ (ε / 2) * v0 +
          K * (v2 - 2 * (x : ℝ) * v1 + (x : ℝ) ^ 2 * v0) + |f x| * |v0 - 1| := hstep
    _ ≤ (ε / 2) * (1 + |v0 - 1|) +
          K * (|v2 - (x : ℝ) ^ 2| + 2 * R * |v1 - (x : ℝ)| + R ^ 2 * |v0 - 1|) +
          |f x| * |v0 - 1| := by gcongr
    _ = ε / 2 + (ε / 2 + |f x| + K * R ^ 2) * |v0 - 1| +
          (K * (2 * R)) * |v1 - (x : ℝ)| + K * |v2 - (x : ℝ) ^ 2| := by ring
    _ ≤ ε + C * |v0 - 1| + C * |v1 - (x : ℝ)| + C * |v2 - (x : ℝ) ^ 2| := by
      have ha1 : 0 ≤ |v0 - 1| := abs_nonneg _
      have ha2 : 0 ≤ |v1 - (x : ℝ)| := abs_nonneg _
      have ha3 : 0 ≤ |v2 - (x : ℝ) ^ 2| := abs_nonneg _
      nlinarith
    _ = ε + C * (|v0 - 1| + |v1 - (x : ℝ)| + |v2 - (x : ℝ) ^ 2|) := by ring

/-- Pointwise `ε`-relaxed Korovkin bound on `C([a, b], ℝ)` with constant `C > 0` independent of `L`
and `x`. -/
theorem abs_apply_sub_le_korovkin_Icc {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)) (x : Set.Icc a b),
      |L f x - f x| ≤
        ε + C * (|L 1 x - 1| + |L (iccTestOne a b) x - (x : ℝ)| +
          |L (iccTestTwo a b) x - (x : ℝ) ^ 2|) := by
  obtain ⟨K, hK0, hosc⟩ := oscillation_quadratic_bound f hε
  let R : ℝ := max |a| |b|
  let C : ℝ := max 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun L x ↦ ?_⟩
  let ψ : C(Set.Icc a b, ℝ) := (iccTestOne a b - .const _ (x : ℝ)) ^ 2
  have hpt : |f - f x • (1 : C(Set.Icc a b, ℝ))| ≤ (ε / 2) • (1 : C(Set.Icc a b, ℝ)) + K • ψ :=
    ContinuousMap.le_def.mpr fun t ↦ by
      change |f t - f x * 1| ≤ ε / 2 * 1 + K * ((t : ℝ) - x) ^ 2
      simpa using hosc x t
  have hL : |L (f - f x • 1) x| ≤ (ε / 2) * L 1 x + K * L ψ x := by
    calc
      |L (f - f x • 1) x| ≤ L |f - f x • 1| x := L.abs_apply_le_apply_abs _ x
      _ ≤ L ((ε / 2) • (1 : C(Set.Icc a b, ℝ)) + K • ψ) x := L.monotone hpt x
      _ = (ε / 2) * L 1 x + K * L ψ x := by
        rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
  have hψ_id : L ψ x = L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x +
      (x : ℝ) ^ 2 * L 1 x := by
    change L.centralMoment 2 x = _
    rw [L.centralMoment_two x]
    simp [iccTestOne_def, iccTestTwo_def]
  have hstep : |L f x - f x| ≤ (ε / 2) * L 1 x +
      K * (L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x + (x : ℝ) ^ 2 * L 1 x) +
      |f x| * |L 1 x - 1| := by
    rw [← hψ_id, show L f x - f x = L (f - f x • 1) x + f x * (L 1 x - 1) by
      rw [map_sub, map_smul]; simp [smul_eq_mul]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add hL le_rfl)
  exact combine_korovkin_constants f hε hK0 x hstep

/-- Uniform norm `ε`-relaxed Korovkin bound on `C([a, b], ℝ)`. -/
theorem norm_apply_sub_le_korovkin_Icc {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)),
      ‖L f - f‖ ≤
        ε + C * (‖L 1 - 1‖ + ‖L (iccTestOne a b) - iccTestOne a b‖ +
          ‖L (iccTestTwo a b) - iccTestTwo a b‖) := by
  obtain ⟨C, hC, hpt⟩ := abs_apply_sub_le_korovkin_Icc f hε
  refine ⟨C, hC, fun L ↦ ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 : |L 1 x - 1| ≤ ‖L 1 - 1‖ := (L 1 - 1).norm_coe_le_norm x
  have h2 : |L (iccTestOne a b) x - (x : ℝ)| ≤ ‖L (iccTestOne a b) - iccTestOne a b‖ :=
    (L (iccTestOne a b) - iccTestOne a b).norm_coe_le_norm x
  have h3 : |L (iccTestTwo a b) x - (x : ℝ) ^ 2| ≤ ‖L (iccTestTwo a b) - iccTestTwo a b‖ :=
    (L (iccTestTwo a b) - iccTestTwo a b).norm_coe_le_norm x
  calc
    |L f x - f x| ≤ ε + C * (|L 1 x - 1| + |L (iccTestOne a b) x - (x : ℝ)| +
          |L (iccTestTwo a b) x - (x : ℝ) ^ 2|) := hpt L x
    _ ≤ ε + C * (‖L 1 - 1‖ + ‖L (iccTestOne a b) - iccTestOne a b‖ +
          ‖L (iccTestTwo a b) - iccTestTwo a b‖) := by gcongr

/-- Pointwise `ε`-relaxed Korovkin bound on `C([0, 1], ℝ)`. -/
theorem abs_apply_sub_le_korovkin_unitInterval (f : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (L : C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) (x : unitInterval),
      |L f x - f x| ≤
        ε + C * (|L algTestZero x - 1| + |L algTestOne x - (x : ℝ)| +
          |L algTestTwo x - (x : ℝ) ^ 2|) := by
  simpa [algTestZero_eq_iccTestZero, algTestOne_eq_iccTestOne, algTestTwo_eq_iccTestTwo,
    iccTestZero_def] using abs_apply_sub_le_korovkin_Icc f hε

/-- Uniform norm `ε`-relaxed Korovkin bound on `C([0, 1], ℝ)`. -/
theorem norm_apply_sub_le_korovkin_unitInterval (f : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (L : C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)),
      ‖L f - f‖ ≤
        ε + C * (‖L algTestZero - algTestZero‖ + ‖L algTestOne - algTestOne‖ +
          ‖L algTestTwo - algTestTwo‖) := by
  simpa [algTestZero_eq_iccTestZero, algTestOne_eq_iccTestOne, algTestTwo_eq_iccTestTwo,
    iccTestZero_def] using norm_apply_sub_le_korovkin_Icc f hε

end QuantitativeBounds

/-! ### Algebraic Korovkin Theorems on `C([a, b], ℝ)` and `C([0, 1], ℝ)` -/

section KorovkinMain

/-- Theorem 2.3 on `C([a, b], ℝ)` when `R` preserves relaxed norm inequalities. -/
theorem korovkin_Icc_of_preservesRelaxedInequalities {a b : ℝ}
    (R : SummabilityMethod C(Set.Icc a b, ℝ)) (hR : R.PreservesRelaxedInequalities)
    (L : ℕ → C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)) :
    (∀ f : C(Set.Icc a b, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n (iccTestZero a b)) (iccTestZero a b) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestOne a b)) (iccTestOne a b) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestTwo a b)) (iccTestTwo a b) := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ f
  refine hR (fun ε hε ↦ ?_) h0 h1 h2
  obtain ⟨C, hC, hbound⟩ := norm_apply_sub_le_korovkin_Icc f hε
  exact ⟨C, hC, fun n ↦ hbound (L n)⟩

/-- Theorem 2.3 on `C([a, b], ℝ)` when `R` preserves relaxed order-inequalities. -/
theorem korovkin_Icc_of_preservesRelaxedOrderInequalities {a b : ℝ}
    (R : SummabilityMethod C(Set.Icc a b, ℝ)) (hR : R.PreservesRelaxedOrderInequalities)
    (L : ℕ → C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)) :
    (∀ f : C(Set.Icc a b, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n (iccTestZero a b)) (iccTestZero a b) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestOne a b)) (iccTestOne a b) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestTwo a b)) (iccTestTwo a b) := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ f
  refine hR (fun ε hε ↦ ?_) h0 h1 h2
  obtain ⟨C, hC, hbound⟩ := abs_apply_sub_le_korovkin_Icc f hε
  refine ⟨.const _ ε, C, ?_, hC, fun n ↦ ?_⟩
  · rw [ContinuousMap.norm_le _ hε.le]
    intro x
    simp [abs_of_pos hε]
  · refine ⟨ContinuousMap.le_def.mpr fun x ↦ ?_, ContinuousMap.le_def.mpr fun x ↦ ?_⟩
    · obtain ⟨hlo, _⟩ := abs_le.mp (hbound (L n) x)
      rw [iccTestZero_def, iccTestOne_def, iccTestTwo_def]
      rw [ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
        ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.add_apply,
        ContinuousMap.abs_apply, ContinuousMap.abs_apply, ContinuousMap.abs_apply,
        ContinuousMap.sub_apply, ContinuousMap.sub_apply, ContinuousMap.sub_apply,
        ContinuousMap.one_apply, ContinuousMap.pow_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply, smul_eq_mul, ContinuousMap.sub_apply]
      exact hlo
    · obtain ⟨_, hhi⟩ := abs_le.mp (hbound (L n) x)
      rw [iccTestZero_def, iccTestOne_def, iccTestTwo_def]
      rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
        ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.add_apply,
        ContinuousMap.abs_apply, ContinuousMap.abs_apply, ContinuousMap.abs_apply,
        ContinuousMap.sub_apply, ContinuousMap.sub_apply, ContinuousMap.sub_apply,
        ContinuousMap.one_apply, ContinuousMap.pow_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply, smul_eq_mul]
      exact hhi

/-- Theorem 2.3 on `C([a, b], ℝ)`: three-monomial equivalence when `R` preserves relaxed norm
inequalities or relaxed order-inequalities. -/
theorem korovkin_Icc_iff {a b : ℝ}
    (R : SummabilityMethod C(Set.Icc a b, ℝ))
    (hR : R.PreservesRelaxedInequalities ∨ R.PreservesRelaxedOrderInequalities)
    (L : ℕ → C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)) :
    (∀ f : C(Set.Icc a b, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n (iccTestZero a b)) (iccTestZero a b) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestOne a b)) (iccTestOne a b) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestTwo a b)) (iccTestTwo a b) := by
  rcases hR with h | h
  · exact korovkin_Icc_of_preservesRelaxedInequalities R h L
  · exact korovkin_Icc_of_preservesRelaxedOrderInequalities R h L

/-- Theorem 2.3 on `C([0, 1], ℝ)` when `R` preserves relaxed norm inequalities. -/
theorem korovkin_algebraic_of_preservesRelaxedInequalities
    (R : SummabilityMethod C(unitInterval, ℝ)) (hR : R.PreservesRelaxedInequalities)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        R.ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        R.ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_Icc_of_preservesRelaxedInequalities R hR L

/-- Theorem 2.3 on `C([0, 1], ℝ)` when `R` preserves relaxed order-inequalities. -/
theorem korovkin_algebraic_of_preservesRelaxedOrderInequalities
    (R : SummabilityMethod C(unitInterval, ℝ)) (hR : R.PreservesRelaxedOrderInequalities)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        R.ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        R.ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_Icc_of_preservesRelaxedOrderInequalities R hR L

/-- Theorem 2.3 on `C([0, 1], ℝ)`: three-monomial equivalence when `R` preserves relaxed norm
inequalities or relaxed order-inequalities. -/
theorem korovkin_algebraic_iff
    (R : SummabilityMethod C(unitInterval, ℝ))
    (hR : R.PreservesRelaxedInequalities ∨ R.PreservesRelaxedOrderInequalities)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        R.ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        R.ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_Icc_iff R hR L

end KorovkinMain

/-! ### Extension to Bounded Functions (Remark 2.4) -/

section BoundedContinuousCodomain

private lemma abs_apply_le_apply_abs_bcf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (L : C(X, ℝ) →ₚ[ℝ] (Y →ᵇ ℝ)) (g : C(X, ℝ)) (y : Y) : |L g y| ≤ L |g| y := by
  have hle : L g ≤ L |g| := L.monotone (ContinuousMap.le_def.mpr fun t ↦ le_abs_self (g t))
  have hneg : L (-|g|) ≤ L g := L.monotone (ContinuousMap.le_def.mpr fun t ↦ neg_abs_le (g t))
  rw [map_neg] at hneg
  exact abs_le.mpr ⟨hneg y, hle y⟩

/-- Pointwise `ε`-relaxed Korovkin bound for positive linear operators
`C([a, b], ℝ) →ₚ[ℝ] (Set.Icc a b →ᵇ ℝ)`. -/
theorem abs_apply_sub_le_korovkin_Icc_to_boundedContinuous {a b : ℝ}
    (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] (Set.Icc a b →ᵇ ℝ)) (x : Set.Icc a b),
      |L f x - f x| ≤
        ε + C * (|L 1 x - 1| + |L (iccTestOne a b) x - (x : ℝ)| +
          |L (iccTestTwo a b) x - (x : ℝ) ^ 2|) := by
  obtain ⟨K, hK0, hosc⟩ := oscillation_quadratic_bound f hε
  let R : ℝ := max |a| |b|
  let C : ℝ := max 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun L x ↦ ?_⟩
  let ψ : C(Set.Icc a b, ℝ) := (iccTestOne a b - .const _ (x : ℝ)) ^ 2
  have hpt : |f - f x • (1 : C(Set.Icc a b, ℝ))| ≤ (ε / 2) • (1 : C(Set.Icc a b, ℝ)) + K • ψ :=
    ContinuousMap.le_def.mpr fun t ↦ by
      change |f t - f x * 1| ≤ ε / 2 * 1 + K * ((t : ℝ) - x) ^ 2
      simpa using hosc x t
  have hL : |L (f - f x • 1) x| ≤ (ε / 2) * L 1 x + K * L ψ x := by
    calc
      |L (f - f x • 1) x| ≤ L |f - f x • 1| x := abs_apply_le_apply_abs_bcf L _ x
      _ ≤ L ((ε / 2) • (1 : C(Set.Icc a b, ℝ)) + K • ψ) x := L.monotone hpt x
      _ = (ε / 2) * L 1 x + K * L ψ x := by
        rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
  have hψ_expand : ψ = iccTestTwo a b - (2 * (x : ℝ)) • iccTestOne a b +
      ((x : ℝ) ^ 2) • (1 : C(Set.Icc a b, ℝ)) := by
    ext t; simp [ψ, iccTestOne_def, iccTestTwo_def, smul_eq_mul]; ring
  have hψ_id : L ψ x = L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x +
      (x : ℝ) ^ 2 * L 1 x := by
    rw [hψ_expand, map_add, map_sub, map_smul, map_smul]; simp [smul_eq_mul]
  have hstep : |L f x - f x| ≤ (ε / 2) * L 1 x +
      K * (L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x + (x : ℝ) ^ 2 * L 1 x) +
      |f x| * |L 1 x - 1| := by
    rw [← hψ_id, show L f x - f x = L (f - f x • 1) x + f x * (L 1 x - 1) by
      rw [map_sub, map_smul]; simp [smul_eq_mul]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add hL le_rfl)
  exact combine_korovkin_constants f hε hK0 x hstep

/-- Uniform norm `ε`-relaxed Korovkin bound for positive linear operators
`C([a, b], ℝ) →ₚ[ℝ] (Set.Icc a b →ᵇ ℝ)`. -/
theorem norm_apply_sub_le_korovkin_Icc_to_boundedContinuous {a b : ℝ}
    (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] (Set.Icc a b →ᵇ ℝ)),
      ‖L f - BoundedContinuousFunction.mkOfCompact f‖ ≤
        ε + C * (‖L 1 - (1 : Set.Icc a b →ᵇ ℝ)‖ +
          ‖L (iccTestOne a b) - BoundedContinuousFunction.mkOfCompact (iccTestOne a b)‖ +
          ‖L (iccTestTwo a b) - BoundedContinuousFunction.mkOfCompact (iccTestTwo a b)‖) := by
  obtain ⟨C, hC, hpt⟩ := abs_apply_sub_le_korovkin_Icc_to_boundedContinuous f hε
  refine ⟨C, hC, fun L ↦ ?_⟩
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro x
  rw [sub_apply, BoundedContinuousFunction.mkOfCompact_apply, Real.norm_eq_abs]
  have h1 : |L 1 x - 1| ≤ ‖L 1 - (1 : Set.Icc a b →ᵇ ℝ)‖ :=
    (L 1 - (1 : Set.Icc a b →ᵇ ℝ)).norm_coe_le_norm x
  have h2 : |L (iccTestOne a b) x - (x : ℝ)| ≤
      ‖L (iccTestOne a b) - BoundedContinuousFunction.mkOfCompact (iccTestOne a b)‖ :=
    (L (iccTestOne a b) - BoundedContinuousFunction.mkOfCompact (iccTestOne a b)).norm_coe_le_norm x
  have h3 : |L (iccTestTwo a b) x - (x : ℝ) ^ 2| ≤
      ‖L (iccTestTwo a b) - BoundedContinuousFunction.mkOfCompact (iccTestTwo a b)‖ :=
    (L (iccTestTwo a b) - BoundedContinuousFunction.mkOfCompact (iccTestTwo a b)).norm_coe_le_norm x
  calc
    |L f x - f x| ≤ ε + C * (|L 1 x - 1| + |L (iccTestOne a b) x - (x : ℝ)| +
          |L (iccTestTwo a b) x - (x : ℝ) ^ 2|) := hpt L x
    _ ≤ ε + C * (‖L 1 - (1 : Set.Icc a b →ᵇ ℝ)‖ +
          ‖L (iccTestOne a b) - BoundedContinuousFunction.mkOfCompact (iccTestOne a b)‖ +
          ‖L (iccTestTwo a b) - BoundedContinuousFunction.mkOfCompact (iccTestTwo a b)‖) := by
      gcongr

/-- Remark 2.4 for positive linear operators `C([a, b], ℝ) →ₚ[ℝ] (Set.Icc a b →ᵇ ℝ)`:
three-monomial equivalence when `R` on `Set.Icc a b →ᵇ ℝ` preserves relaxed norm inequalities or
relaxed order-inequalities. -/
theorem korovkin_Icc_to_boundedContinuous_iff {a b : ℝ}
    (R : SummabilityMethod (Set.Icc a b →ᵇ ℝ))
    (hR : R.PreservesRelaxedInequalities ∨ R.PreservesRelaxedOrderInequalities)
    (L : ℕ → C(Set.Icc a b, ℝ) →ₚ[ℝ] (Set.Icc a b →ᵇ ℝ)) :
    (∀ f : C(Set.Icc a b, ℝ),
        R.ConvergesTo (fun n ↦ L n f) (BoundedContinuousFunction.mkOfCompact f)) ↔
      R.ConvergesTo (fun n ↦ L n (iccTestZero a b))
          (BoundedContinuousFunction.mkOfCompact (iccTestZero a b)) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestOne a b))
          (BoundedContinuousFunction.mkOfCompact (iccTestOne a b)) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestTwo a b))
          (BoundedContinuousFunction.mkOfCompact (iccTestTwo a b)) := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ f
  rcases hR with hnorm | hord
  · refine hnorm (fun ε hε ↦ ?_) h0 h1 h2
    obtain ⟨C, hC, hbound⟩ := norm_apply_sub_le_korovkin_Icc_to_boundedContinuous f hε
    refine ⟨C, hC, fun n ↦ ?_⟩
    simpa [iccTestZero_def, BoundedContinuousFunction.mkOfCompact_one] using hbound (L n)
  · refine hord (fun ε hε ↦ ?_) h0 h1 h2
    obtain ⟨C, hC, hbound⟩ := abs_apply_sub_le_korovkin_Icc_to_boundedContinuous f hε
    refine ⟨BoundedContinuousFunction.const (Set.Icc a b) ε, C, ?_, hC, fun n ↦ ?_⟩
    · rw [BoundedContinuousFunction.norm_le hε.le]
      intro x
      simp [abs_of_pos hε]
    · refine ⟨fun x ↦ (abs_le.mp (hbound (L n) x)).1,
        fun x ↦ (abs_le.mp (hbound (L n) x)).2⟩

end BoundedContinuousCodomain

/-! ### Quadratic-Truncation Polynomial Summability Method (Remark 2.5) -/

section BernsteinProjectionCounterexample

/-- Evaluation map sending a real polynomial `P : ℝ[X]` to its restriction in `C([0, 1], ℝ)`. -/
def polyToContinuousMap : ℝ[X] →ₗ[ℝ] C(unitInterval, ℝ) where
  toFun P := P.toContinuousMapOn unitInterval
  map_add' P Q := by ext x; simp
  map_smul' c P := by ext x; simp [smul_eq_mul]

/-- Definitional unfolding of `polyToContinuousMap`. -/
lemma polyToContinuousMap_def (P : ℝ[X]) :
    polyToContinuousMap P = P.toContinuousMapOn unitInterval := rfl

/-- Pointwise evaluation of `polyToContinuousMap`. -/
@[simp, grind =]
lemma polyToContinuousMap_apply (P : ℝ[X]) (x : unitInterval) :
    polyToContinuousMap P x = P.eval (x : ℝ) := rfl

/-- A real polynomial vanishing identically on `[0, 1]` is the zero polynomial. -/
theorem polyToContinuousMap_injective : Function.Injective polyToContinuousMap := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hne
  have hinf : (unitInterval : Set ℝ).Infinite := Set.Icc_infinite zero_lt_one
  obtain ⟨t, htI, htnot⟩ := hinf.exists_notMem_finset P.roots.toFinset
  have heval : P.eval t = 0 := by
    have h0 := congr_arg (fun g : C(unitInterval, ℝ) ↦ g ⟨t, htI⟩) hP
    simpa using h0
  exact htnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr heval))

/-- Quadratic truncation operator `𝒯(P) = P(0) + P'(0) t + (P''(0)/2) t^2` in `C([0, 1], ℝ)`. -/
def quadTrunc : ℝ[X] →ₗ[ℝ] C(unitInterval, ℝ) where
  toFun P :=
    (P.coeff 0) • algTestZero + (P.coeff 1) • algTestOne + (P.coeff 2) • algTestTwo
  map_add' P Q := by
    simp only [Polynomial.coeff_add, add_smul]
    abel
  map_smul' c P := by
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, mul_smul, RingHom.id_apply,
      smul_add]

/-- Definitional unfolding of `quadTrunc`. -/
lemma quadTrunc_def (P : ℝ[X]) :
    quadTrunc P =
      (P.coeff 0) • algTestZero + (P.coeff 1) • algTestOne + (P.coeff 2) • algTestTwo := rfl

/-- Pointwise evaluation of `quadTrunc`. -/
@[simp, grind =]
lemma quadTrunc_apply (P : ℝ[X]) (x : unitInterval) :
    quadTrunc P x =
      P.coeff 0 + P.coeff 1 * (x : ℝ) + P.coeff 2 * (x : ℝ) ^ 2 := by
  simp [quadTrunc_def, smul_eq_mul]

@[simp]
private lemma quadTrunc_one : quadTrunc 1 = algTestZero := by
  ext x; simp [Polynomial.coeff_one]

@[simp]
private lemma quadTrunc_X : quadTrunc Polynomial.X = algTestOne := by
  ext x; simp [Polynomial.coeff_X]

@[simp]
private lemma quadTrunc_X_sq : quadTrunc (Polynomial.X ^ 2) = algTestTwo := by
  ext x; simp [Polynomial.coeff_X_pow]

@[simp]
private lemma quadTrunc_X_pow_three : quadTrunc (Polynomial.X ^ 3) = 0 := by
  ext x; simp [Polynomial.coeff_X_pow]

/-- The quadratic-truncation summability method `R` on `C([0, 1], ℝ)` from Remark 2.5:
`p_n →^R f` iff each `p_n` is a polynomial on `[0, 1]` and `𝒯(p_n) → f` uniformly. -/
def bernsteinProjSummabilityMethod : SummabilityMethod C(unitInterval, ℝ) where
  ConvergesTo g f :=
    ∃ P : ℕ → ℝ[X],
      (∀ n, polyToContinuousMap (P n) = g n) ∧
      Filter.Tendsto (fun n ↦ quadTrunc (P n)) Filter.atTop (nhds f)
  unique_limit := by
    rintro g L₁ L₂ ⟨P₁, hP₁, hlim₁⟩ ⟨P₂, hP₂, hlim₂⟩
    have hPeq : P₁ = P₂ := by
      funext n
      exact polyToContinuousMap_injective ((hP₁ n).trans (hP₂ n).symm)
    subst hPeq
    exact tendsto_nhds_unique hlim₁ hlim₂
  convergesTo_zero := ⟨fun _ ↦ 0, fun _ ↦ map_zero polyToContinuousMap, by simp⟩
  convergesTo_add := by
    rintro g₁ g₂ L₁ L₂ ⟨P₁, hP₁, hlim₁⟩ ⟨P₂, hP₂, hlim₂⟩
    refine ⟨fun n ↦ P₁ n + P₂ n, fun n ↦ by simp [hP₁ n, hP₂ n], ?_⟩
    simpa [map_add] using hlim₁.add hlim₂
  convergesTo_smul := by
    rintro c g L ⟨P, hP, hlim⟩
    refine ⟨fun n ↦ c • P n, fun n ↦ by simp [hP n], ?_⟩
    simpa [map_smul] using hlim.const_smul c

/-- Convergence characterization for `bernsteinProjSummabilityMethod`. -/
@[simp, grind =]
lemma bernsteinProjSummabilityMethod_convergesTo_iff {g : ℕ → C(unitInterval, ℝ)}
    {f : C(unitInterval, ℝ)} :
    bernsteinProjSummabilityMethod.ConvergesTo g f ↔
      ∃ P : ℕ → ℝ[X],
        (∀ n, polyToContinuousMap (P n) = g n) ∧
        Filter.Tendsto (fun n ↦ quadTrunc (P n)) Filter.atTop (nhds f) := Iff.rfl

private lemma bernsteinPosLinearMap_algTestOne {n : ℕ} (hn : n ≠ 0) :
    bernsteinPosLinearMap n algTestOne = algTestOne := by
  ext x
  have h1 := bernsteinPosLinearMap_centralMoment_one hn x
  rw [(bernsteinPosLinearMap n).centralMoment_one x, bernsteinPosLinearMap_one] at h1
  change bernsteinPosLinearMap n algTestOne x - (x : ℝ) * 1 = 0 at h1
  rw [algTestOne_apply]
  linarith

private lemma bernsteinPosLinearMap_algTestTwo {n : ℕ} (hn : n ≠ 0) :
    bernsteinPosLinearMap n algTestTwo =
      polyToContinuousMap
        ((1 - (1 / (n : ℝ))) • Polynomial.X ^ 2 + (1 / (n : ℝ)) • Polynomial.X) := by
  ext x
  have h2 := bernsteinPosLinearMap_centralMoment_two hn x
  rw [(bernsteinPosLinearMap n).centralMoment_two x, bernsteinPosLinearMap_one,
    ← algTestOne_def, ← algTestTwo_def, bernsteinPosLinearMap_algTestOne hn] at h2
  change bernsteinPosLinearMap n algTestTwo x - 2 * (x : ℝ) * (x : ℝ) + (x : ℝ) ^ 2 * 1 =
    (x : ℝ) * (1 - x) / n at h2
  simp only [polyToContinuousMap_apply, Polynomial.eval_add, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  linarith [show (x : ℝ) * (1 - x) / n =
    (1 / (n : ℝ)) * (x : ℝ) - (1 / (n : ℝ)) * (x : ℝ) ^ 2 by ring]

private lemma bernsteinPolynomial_sum_cube_falling (n : ℕ) :
    (∑ ν ∈ Finset.range (n + 1),
        (ν * (ν - 1) * (ν - 2) : ℕ) • bernsteinPolynomial ℝ n ν) =
      (n * (n - 1) * (n - 2) : ℕ) • Polynomial.X ^ 3 := by
  rcases n with _ | _ | _ | r
  · simp
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ]
  · have hstep : ∀ m : ℕ,
        ((m + 3) * (m + 2) * (m + 1) : ℕ) • bernsteinPolynomial ℝ (r + 3) (m + 3) =
          (((r + 3) * (r + 2) * (r + 1) : ℕ) • Polynomial.X ^ 3) *
            bernsteinPolynomial ℝ r m := by
      intro m
      rw [bernsteinPolynomial, bernsteinPolynomial]
      have hchoose :
          ((m + 3) * (m + 2) * (m + 1)) * (r + 3).choose (m + 3) =
            ((r + 3) * (r + 2) * (r + 1)) * r.choose m := by
        have c1 := Nat.add_one_mul_choose_eq (r + 2) (m + 2)
        have c2 := Nat.add_one_mul_choose_eq (r + 1) (m + 1)
        have c3 := Nat.add_one_mul_choose_eq r m
        have h1 : ((m + 3) * (m + 2) * (m + 1)) * (r + 3).choose (m + 3) =
            (r + 3) * ((m + 2) * (m + 1) * (r + 2).choose (m + 2)) := by
          calc
            ((m + 3) * (m + 2) * (m + 1)) * (r + 3).choose (m + 3)
              = ((r + 3).choose (m + 3) * (m + 3)) * ((m + 2) * (m + 1)) := by ring
            _ = ((r + 3) * (r + 2).choose (m + 2)) * ((m + 2) * (m + 1)) := by rw [← c1]
            _ = (r + 3) * ((m + 2) * (m + 1) * (r + 2).choose (m + 2)) := by ring
        have h2 : (m + 2) * (m + 1) * (r + 2).choose (m + 2) =
            (r + 2) * ((m + 1) * (r + 1).choose (m + 1)) := by
          calc
            (m + 2) * (m + 1) * (r + 2).choose (m + 2)
              = ((r + 2).choose (m + 2) * (m + 2)) * (m + 1) := by ring
            _ = ((r + 2) * (r + 1).choose (m + 1)) * (m + 1) := by rw [← c2]
            _ = (r + 2) * ((m + 1) * (r + 1).choose (m + 1)) := by ring
        have h3 : (m + 1) * (r + 1).choose (m + 1) = (r + 1) * r.choose m := by
          linarith [show (r + 1).choose (m + 1) * (m + 1) =
            (m + 1) * (r + 1).choose (m + 1) by ring]
        rw [h1, h2, h3]; ring
      have hchooseR :
          (((m + 3) * (m + 2) * (m + 1) : ℕ) : ℝ[X]) * ((r + 3).choose (m + 3) : ℝ[X]) =
            (((r + 3) * (r + 2) * (r + 1) : ℕ) : ℝ[X]) * (r.choose m : ℝ[X]) := by
        exact_mod_cast hchoose
      have hsub : r + 3 - (m + 3) = r - m := by omega
      simp only [nsmul_eq_mul, hsub]
      calc
        (((m + 3) * (m + 2) * (m + 1) : ℕ) : ℝ[X]) *
            (((r + 3).choose (m + 3) : ℝ[X]) * Polynomial.X ^ (m + 3) *
              (1 - Polynomial.X) ^ (r - m))
          = ((((m + 3) * (m + 2) * (m + 1) : ℕ) : ℝ[X]) *
              ((r + 3).choose (m + 3) : ℝ[X])) *
            (Polynomial.X ^ 3 * (Polynomial.X ^ m * (1 - Polynomial.X) ^ (r - m))) := by
          rw [add_comm m 3, pow_add Polynomial.X 3 m]; ring
        _ = ((((r + 3) * (r + 2) * (r + 1) : ℕ) : ℝ[X]) * (r.choose m : ℝ[X])) *
            (Polynomial.X ^ 3 * (Polynomial.X ^ m * (1 - Polynomial.X) ^ (r - m))) := by
          rw [hchooseR]
        _ = (((r + 3) * (r + 2) * (r + 1) : ℕ) : ℝ[X]) * Polynomial.X ^ 3 *
            ((r.choose m : ℝ[X]) * Polynomial.X ^ m * (1 - Polynomial.X) ^ (r - m)) := by ring
    have hr3 : r + 1 + 1 + 1 = r + 3 := by omega
    rw [hr3]
    have hsplit :
        (∑ ν ∈ Finset.range (r + 3 + 1),
            (ν * (ν - 1) * (ν - 2) : ℕ) • bernsteinPolynomial ℝ (r + 3) ν) =
          ∑ m ∈ Finset.range (r + 1),
            ((m + 3) * (m + 2) * (m + 1) : ℕ) • bernsteinPolynomial ℝ (r + 3) (m + 3) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      simp [add_assoc]
    rw [hsplit]
    simp_rw [hstep, ← Finset.mul_sum, bernsteinPolynomial.sum ℝ r, mul_one]
    simp

private noncomputable def bernsteinCubePoly (n : ℕ) : ℝ[X] :=
  if n = 0 then 0
  else
    (((n * (n - 1) * (n - 2) : ℕ) : ℝ) / (n : ℝ) ^ 3) • Polynomial.X ^ 3 +
      ((3 * ((n * (n - 1) : ℕ) : ℝ)) / (n : ℝ) ^ 3) • Polynomial.X ^ 2 +
      ((n : ℝ) / (n : ℝ) ^ 3) • Polynomial.X

private lemma bernsteinPosLinearMap_cube_eq (n : ℕ) :
    bernsteinPosLinearMap n (algTestOne ^ 3) = polyToContinuousMap (bernsteinCubePoly n) := by
  by_cases hn : n = 0
  · subst hn
    ext x
    simp [bernsteinPosLinearMap_apply, bernsteinCubePoly, bernstein.z]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpoly :
        (∑ ν ∈ Finset.range (n + 1), ((ν : ℝ) ^ 3) • bernsteinPolynomial ℝ n ν) =
          (((n * (n - 1) * (n - 2) : ℕ) : ℝ)) • Polynomial.X ^ 3 +
            (3 * ((n * (n - 1) : ℕ) : ℝ)) • Polynomial.X ^ 2 +
            (n : ℝ) • Polynomial.X := by
      have hterm : ∀ ν : ℕ,
          ((ν : ℝ) ^ 3) • bernsteinPolynomial ℝ n ν =
            ((ν * (ν - 1) * (ν - 2) : ℕ) • bernsteinPolynomial ℝ n ν) +
              (3 : ℝ) • ((ν * (ν - 1) : ℕ) • bernsteinPolynomial ℝ n ν) +
              ((ν : ℝ) • bernsteinPolynomial ℝ n ν) := by
        intro ν
        have hnum : (ν : ℝ) ^ 3 =
            ((ν * (ν - 1) * (ν - 2) : ℕ) : ℝ) +
              3 * ((ν * (ν - 1) : ℕ) : ℝ) + (ν : ℝ) := by
          rcases ν with _ | _ | _ | ν <;> simp <;> ring
        rw [hnum, add_smul, add_smul, mul_smul, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum,
        bernsteinPolynomial_sum_cube_falling, bernsteinPolynomial.sum_mul_smul,
        bernsteinPolynomial.sum_smul, Nat.cast_smul_eq_nsmul]
      norm_cast
      rw [← mul_smul]
    ext x
    rw [bernsteinPosLinearMap_apply, polyToContinuousMap_apply, bernsteinCubePoly,
      ite_eq_right hn]
    have heval := congr_arg (Polynomial.eval (x : ℝ)) hpoly
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_smul,
      Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul] at heval ⊢
    rw [← Fin.sum_univ_eq_sum_range] at heval
    have hsum :
        (∑ k : Fin (n + 1), bernstein n k x * (algTestOne ^ 3) (bernstein.z k)) =
          (∑ k : Fin (n + 1), (k : ℝ) ^ 3 * (bernsteinPolynomial ℝ n k).eval (x : ℝ)) /
            (n : ℝ) ^ 3 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hbk : bernstein n k x = (bernsteinPolynomial ℝ n k).eval (x : ℝ) := by
        simp [bernstein_apply, bernsteinPolynomial]
      simp only [ContinuousMap.pow_apply, algTestOne_apply, bernstein.z, hbk]
      field_simp
    rw [hsum, heval]
    ring

/-- The Bernstein operators converge in `bernsteinProjSummabilityMethod` on the three test
monomials `1`, `t`, `t^2` (Remark 2.5). -/
theorem bernsteinProjSummabilityMethod_convergesTo_test :
    bernsteinProjSummabilityMethod.ConvergesTo
        (fun n ↦ bernsteinPosLinearMap n algTestZero) algTestZero ∧
      bernsteinProjSummabilityMethod.ConvergesTo
        (fun n ↦ bernsteinPosLinearMap n algTestOne) algTestOne ∧
      bernsteinProjSummabilityMethod.ConvergesTo
        (fun n ↦ bernsteinPosLinearMap n algTestTwo) algTestTwo := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, fun n ↦ ?_, by simp⟩
    ext x
    simp [algTestZero_def]
  · refine ⟨fun n ↦ if n = 0 then 0 else Polynomial.X, fun n ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hn
      · subst hn
        ext x
        simp [bernsteinPosLinearMap_apply, bernstein.z]
      · ext x
        simp [bernsteinPosLinearMap_algTestOne hn]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [ite_eq_right hn, quadTrunc_X]
  · refine ⟨fun n ↦ if n = 0 then 0 else
        (1 - (1 / (n : ℝ))) • Polynomial.X ^ 2 + (1 / (n : ℝ)) • Polynomial.X,
      fun n ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hn
      · subst hn
        ext x
        simp [bernsteinPosLinearMap_apply, bernstein.z]
      · exact (bernsteinPosLinearMap_algTestTwo hn).symm
    · have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [one_div] using h
      have hlim : Filter.Tendsto
          (fun n : ℕ ↦
            (1 - (1 : ℝ) / (n : ℝ)) • algTestTwo + ((1 : ℝ) / (n : ℝ)) • algTestOne)
          Filter.atTop (nhds ((1 - (0 : ℝ)) • algTestTwo + (0 : ℝ) • algTestOne)) :=
        ((tendsto_const_nhds.sub hinv).smul tendsto_const_nhds).add
          (hinv.smul tendsto_const_nhds)
      rw [sub_zero, one_smul, zero_smul, add_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [ite_eq_right hn, map_add, map_smul, map_smul, quadTrunc_X_sq, quadTrunc_X]

/-- The Bernstein operators do NOT converge to `t^3` in `bernsteinProjSummabilityMethod`:
the quadratic truncation of `B_n(t^3)` converges uniformly to `0 ≠ t^3` (Remark 2.5). -/
theorem not_bernsteinProjSummabilityMethod_convergesTo_cube :
    ¬ bernsteinProjSummabilityMethod.ConvergesTo
      (fun n ↦ bernsteinPosLinearMap n (algTestOne ^ 3)) (algTestOne ^ 3) := by
  have hzero :
      bernsteinProjSummabilityMethod.ConvergesTo
        (fun n ↦ bernsteinPosLinearMap n (algTestOne ^ 3)) 0 := by
    refine ⟨bernsteinCubePoly, fun n ↦ (bernsteinPosLinearMap_cube_eq n).symm, ?_⟩
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [one_div] using h
    have hc1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ) ^ 3) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
        simpa using hinv.pow 2
      refine h2.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
    have hc2 : Filter.Tendsto
        (fun n : ℕ ↦ (3 * ((n * (n - 1) : ℕ) : ℝ)) / (n : ℝ) ^ 3) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto
          (fun n : ℕ ↦ 3 * ((1 : ℝ) / (n : ℝ) - ((1 : ℝ) / (n : ℝ)) ^ 2))
          Filter.atTop (nhds 0) := by
        simpa using ((hinv.sub (hinv.pow 2)).const_mul 3)
      refine hsub.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rcases n with _ | m
        · exact absurd rfl hn
        · simp
      rw [hcast]
      field_simp
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦
          ((3 * ((n * (n - 1) : ℕ) : ℝ)) / (n : ℝ) ^ 3) • algTestTwo +
            ((n : ℝ) / (n : ℝ) ^ 3) • algTestOne)
        Filter.atTop (nhds ((0 : ℝ) • algTestTwo + (0 : ℝ) • algTestOne)) :=
      (hc2.smul tendsto_const_nhds).add (hc1.smul tendsto_const_nhds)
    rw [zero_smul, zero_smul, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [bernsteinCubePoly, ite_eq_right hn, map_add, map_add, map_smul, map_smul, map_smul,
      quadTrunc_X_pow_three, quadTrunc_X_sq, quadTrunc_X, smul_zero, zero_add]
  intro hcube
  have heq : algTestOne ^ 3 = (0 : C(unitInterval, ℝ)) :=
    bernsteinProjSummabilityMethod.unique_limit hcube hzero
  have h1 := congr_arg (fun g : C(unitInterval, ℝ) ↦ g 1) heq
  simp at h1

/-- `bernsteinProjSummabilityMethod` does not preserve inequalities (and hence does not preserve
relaxed inequalities), demonstrating the necessity of the preservation hypothesis in Theorem 2.3
(Remark 2.5). -/
theorem not_bernsteinProjSummabilityMethod_preservesInequalities :
    ¬ bernsteinProjSummabilityMethod.PreservesInequalities := by
  intro hpres
  obtain ⟨h0, h1, h2⟩ := bernsteinProjSummabilityMethod_convergesTo_test
  have hbound : ∀ n : ℕ,
      ‖bernsteinPosLinearMap n (algTestOne ^ 3) - algTestOne ^ 3‖ ≤
        48 * (‖bernsteinPosLinearMap n algTestZero - algTestZero‖ +
          ‖bernsteinPosLinearMap n algTestOne - algTestOne‖ +
          ‖bernsteinPosLinearMap n algTestTwo - algTestTwo‖) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0val : (0 : unitInterval) = (⟨0, le_rfl, zero_le_one⟩ : unitInterval) := rfl
      have hnorm3 : ‖bernsteinPosLinearMap 0 (algTestOne ^ 3) - algTestOne ^ 3‖ ≤ 1 := by
        rw [ContinuousMap.norm_le _ zero_le_one]
        intro x
        have hx0 : (0 : ℝ) ≤ x := x.2.1
        have hx1 : (x : ℝ) ≤ 1 := x.2.2
        rw [ContinuousMap.sub_apply, Real.norm_eq_abs, bernsteinPosLinearMap_apply,
          Fin.sum_univ_one, bernstein.z_zero, h0val, bernstein_apply]
        suffices |(x : ℝ)| ^ 3 ≤ 1 by simpa using this
        rw [abs_of_nonneg hx0]
        exact pow_le_one₀ hx0 hx1
      have hnorm2 : 1 ≤ ‖bernsteinPosLinearMap 0 algTestTwo - algTestTwo‖ := by
        have hpt := (bernsteinPosLinearMap 0 algTestTwo - algTestTwo).norm_coe_le_norm 1
        rw [ContinuousMap.sub_apply, Real.norm_eq_abs, bernsteinPosLinearMap_apply,
          Fin.sum_univ_one, bernstein.z_zero, h0val, bernstein_apply] at hpt
        simpa [algTestTwo_apply] using hpt
      have hn0 : 0 ≤ ‖bernsteinPosLinearMap 0 algTestZero - algTestZero‖ := norm_nonneg _
      have hn1 : 0 ≤ ‖bernsteinPosLinearMap 0 algTestOne - algTestOne‖ := norm_nonneg _
      linarith
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have hnorm2 : 1 / (4 * (n : ℝ)) ≤ ‖bernsteinPosLinearMap n algTestTwo - algTestTwo‖ := by
        have hval : |(bernsteinPosLinearMap n algTestTwo - algTestTwo) half| =
            1 / (4 * (n : ℝ)) := by
          rw [ContinuousMap.sub_apply, bernsteinPosLinearMap_algTestTwo hn]
          simp only [polyToContinuousMap_apply, Polynomial.eval_add, Polynomial.eval_smul,
            Polynomial.eval_pow, Polynomial.eval_X, algTestTwo_apply, smul_eq_mul]
          have hhalf : (half : ℝ) = 1 / 2 := rfl
          rw [hhalf]
          have heq : (1 - 1 / (n : ℝ)) * (1 / 2 : ℝ) ^ 2 + (1 / (n : ℝ)) * (1 / 2 : ℝ) -
              (1 / 2 : ℝ) ^ 2 = 1 / (4 * (n : ℝ)) := by field_simp; ring
          rw [heq, abs_of_pos (by positivity)]
        calc
          1 / (4 * (n : ℝ)) = ‖(bernsteinPosLinearMap n algTestTwo - algTestTwo) half‖ := by
            rw [Real.norm_eq_abs, hval]
          _ ≤ ‖bernsteinPosLinearMap n algTestTwo - algTestTwo‖ :=
            (bernsteinPosLinearMap n algTestTwo - algTestTwo).norm_coe_le_norm half
      have hnorm3 : ‖bernsteinPosLinearMap n (algTestOne ^ 3) - algTestOne ^ 3‖ ≤
          12 / (n : ℝ) := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro x
        have hx0 : (0 : ℝ) ≤ x := x.2.1
        have hx1 : (x : ℝ) ≤ 1 := x.2.2
        rw [ContinuousMap.sub_apply, Real.norm_eq_abs, bernsteinPosLinearMap_cube_eq n,
          polyToContinuousMap_apply, bernsteinCubePoly, ite_eq_right hn]
        simp only [Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
          Polynomial.eval_X, ContinuousMap.pow_apply, algTestOne_apply, smul_eq_mul]
        have hcast1 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          rcases n with _ | m
          · exact absurd rfl hn
          · simp
        have hcast2 : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
          rcases n with _ | _ | m
          · exact absurd rfl hn
          · simp
          · have hm2 : m + 1 + 1 - 2 = m := by omega
            have hm1 : m + 1 + 1 - 1 = m + 1 := by omega
            rw [hm2, hm1]
            push_cast
            ring
        rw [hcast1, hcast2]
        have hdiff :
            ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 3) * (x : ℝ) ^ 3 +
              (3 * ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) ^ 3) * (x : ℝ) ^ 2 +
              ((n : ℝ) / (n : ℝ) ^ 3) * (x : ℝ) - (x : ℝ) ^ 3 =
            ((3 * (x : ℝ) ^ 2 - 3 * (x : ℝ) ^ 3) * (n : ℝ) +
              ((x : ℝ) - 3 * (x : ℝ) ^ 2 + 2 * (x : ℝ) ^ 3)) / (n : ℝ) ^ 2 := by
          field_simp; ring
        rw [hdiff, abs_div, abs_of_pos (sq_pos_of_pos hnpos)]
        have hx2 : (x : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
        have hx3 : (x : ℝ) ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
        have hnum : |(3 * (x : ℝ) ^ 2 - 3 * (x : ℝ) ^ 3) * (n : ℝ) +
            ((x : ℝ) - 3 * (x : ℝ) ^ 2 + 2 * (x : ℝ) ^ 3)| ≤ 12 * (n : ℝ) := by
          have habs1 : |3 * (x : ℝ) ^ 2 - 3 * (x : ℝ) ^ 3| ≤ 6 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x : ℝ), pow_nonneg hx0 3]
          have habs2 : |(x : ℝ) - 3 * (x : ℝ) ^ 2 + 2 * (x : ℝ) ^ 3| ≤ 6 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x : ℝ), pow_nonneg hx0 3]
          calc
            |(3 * (x : ℝ) ^ 2 - 3 * (x : ℝ) ^ 3) * (n : ℝ) +
                ((x : ℝ) - 3 * (x : ℝ) ^ 2 + 2 * (x : ℝ) ^ 3)|
              ≤ |(3 * (x : ℝ) ^ 2 - 3 * (x : ℝ) ^ 3) * (n : ℝ)| +
                  |(x : ℝ) - 3 * (x : ℝ) ^ 2 + 2 * (x : ℝ) ^ 3| := abs_add_le _ _
            _ = |3 * (x : ℝ) ^ 2 - 3 * (x : ℝ) ^ 3| * (n : ℝ) +
                  |(x : ℝ) - 3 * (x : ℝ) ^ 2 + 2 * (x : ℝ) ^ 3| := by
                rw [abs_mul, abs_of_pos hnpos]
            _ ≤ 6 * (n : ℝ) + 6 := by gcongr
            _ ≤ 12 * (n : ℝ) := by
              linarith [show (1 : ℝ) ≤ n by exact_mod_cast Nat.pos_of_ne_zero hn]
        calc
          |(3 * (x : ℝ) ^ 2 - 3 * (x : ℝ) ^ 3) * (n : ℝ) +
              ((x : ℝ) - 3 * (x : ℝ) ^ 2 + 2 * (x : ℝ) ^ 3)| / (n : ℝ) ^ 2
            ≤ (12 * (n : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
          _ = 12 / (n : ℝ) := by field_simp
      have hn0 : 0 ≤ ‖bernsteinPosLinearMap n algTestZero - algTestZero‖ := norm_nonneg _
      have hn1 : 0 ≤ ‖bernsteinPosLinearMap n algTestOne - algTestOne‖ := norm_nonneg _
      have hscale : 12 / (n : ℝ) = 48 * (1 / (4 * (n : ℝ))) := by field_simp; norm_num
      linarith
  exact not_bernsteinProjSummabilityMethod_convergesTo_cube
    (hpres (by norm_num : (0 : ℝ) < 48) hbound h0 h1 h2)

/-- Consequently, `bernsteinProjSummabilityMethod` does not preserve relaxed inequalities. -/
theorem not_bernsteinProjSummabilityMethod_preservesRelaxedInequalities :
    ¬ bernsteinProjSummabilityMethod.PreservesRelaxedInequalities :=
  fun h ↦ not_bernsteinProjSummabilityMethod_preservesInequalities h.preservesInequalities

end BernsteinProjectionCounterexample

end Papers.arxiv_2307_02515
