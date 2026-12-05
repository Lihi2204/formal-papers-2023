module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02899.BesselPartition

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Overloaded Tilting Function, Maxima Classification, and Taylor Asymptotics

Overloaded tilting function `ψ^g(m, θ₁, θ₂)`, second partial derivatives at `(m*, 0, 0)`,
classification of global maxima of finite type (`globalMaxima`, `IsMaxOfType`, `maxType`,
`maximalType`, `maximaOfMaximalType`), and Lemma `thm:tilting function taylor polynomial`
(exact integral-remainder expansion, uniform remainder bound on `[-δ, δ]³`, rescaled limit,
and literal `main.tex:566, 630` counterexamples) for `arXiv:2310.02899v1`.

## Main declarations

- Tilting function & second partials: `tiltingFn`, `overloadedTilting`, `tiltingPartial22`,
  `tiltingPartial33`, `tiltingPartial22_neg`, `tiltingPartial33_neg`,
  `iteratedDeriv_two_overloadedTilting_theta1`, `iteratedDeriv_two_overloadedTilting_theta2`.
- Maxima classification: `globalMaxima`, `IsMaxOfType`, `IsMaxOfType.unique`, `maxType`,
  `maxType_eq_of_isMaxOfType`, `maximalType`, `maximaOfMaximalType`.
- Taylor polynomial, rescaled limit & literal counterexamples:
  `overloadedTilting_taylor_expansion`, `overloadedTilting_taylor_bound`,
  `tendsto_rescaled_overloadedTilting`, `tiltingPartial33_literal_630_false`,
  `literalTiltingTaylorRHS566`, `tilting_taylor_literal_566_false`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- Overloaded tilting function (`main.tex:552-555`): `tiltingFn`, `overloadedTilting`.
- Second partial derivatives (`main.tex:630`): `tiltingPartial22`, `tiltingPartial33`,
  `iteratedDeriv_two_overloadedTilting_theta1`, `iteratedDeriv_two_overloadedTilting_theta2`,
  `tiltingPartial33_literal_630_false`.
- Classification of global maxima (`main.tex:582-586`): `globalMaxima`, `IsMaxOfType`,
  `maxType`, `maximalType`, `maximaOfMaximalType`.
- `thm:tilting function taylor polynomial` (`main.tex:560-576`, `1422-1435`, `1504-1521`):
  `overloadedTilting_taylor_expansion`, `overloadedTilting_taylor_bound`,
  `tendsto_rescaled_overloadedTilting`, `literalTiltingTaylorRHS566`,
  `tilting_taylor_literal_566_false`.

## Formalization Notes

- At `main.tex:630`, the LHS of the second formula prints `- ∂_3^2 [ψ^g](m*, 0, 0)` with an
  extraneous minus sign; both `∂_2^2 [ψ^g](m*, 0, 0)` and `∂_3^2 [ψ^g](m*, 0, 0)` are strictly
  negative on `(-1, 1)` (`tiltingPartial22_neg`, `tiltingPartial33_neg`), as required by the
  Gaussian exponent in `main.tex:638` (`tiltingPartial33_literal_630_false` refutes the literal
  sign at `g = 0`, `m* = 0`).
- At `main.tex:566`, the multi-index remainder sum omits `α₁ ∈ {2, 3}`, which drops `(2, 1, 0)`
  and `(2, 0, 1)` from a radial expansion (`tilting_taylor_literal_566_false` refutes the literal
  `main.tex:565-566` RHS `literalTiltingTaylorRHS566` at `g = 0`, `m* = 0`, `k = 1`, `m = 1/2`,
  `θ₁ = 1/2`, `θ₂ = 0`); expanding `tiltingFn g (m* + u)` in `u` and
  `overloadedEntropyReal (m* + u) 1 θ₁ θ₂ - overloadedEntropyReal (m* + u) 1 0 0` in `(θ₁, θ₂)`
  separately avoids any `(2, 1, 0)` or `(2, 0, 1)` cross terms and yields both the exact
  integral-remainder formula (`overloadedTilting_taylor_expansion`) and the sharp quadratic/
  `u^(2k)` remainder bound on `[-δ, δ]³` (`overloadedTilting_taylor_bound`, `main.tex:1506-1513`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat

namespace Papers.arxiv_2310_02899

/-! ### Overloaded Tilting Function and Second Partial Derivatives -/

section TiltingFunction

/-- Tilting function `ψ^g(m) = g(m) + 1 + ln ((√((1+m)/2) + √((1-m)/2))²)`
(`main.tex:554`). -/
noncomputable def tiltingFn (g : ℝ → ℝ) (m : ℝ) : ℝ :=
  g m + 1 + Real.log ((Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)) ^ 2)

/-- Definitional expansion of `tiltingFn`. -/
theorem tiltingFn_def (g : ℝ → ℝ) (m : ℝ) :
    tiltingFn g m =
      g m + 1 + Real.log ((Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)) ^ 2) := by rfl

/-- Overloaded tilting function `ψ^g(m, θ₁, θ₂) = g(m) + s(m, 1, θ₁, θ₂)`
(`main.tex:554`). -/
noncomputable def overloadedTilting (g : ℝ → ℝ) (m θ₁ θ₂ : ℝ) : ℝ :=
  g m + overloadedEntropyReal m 1 θ₁ θ₂

/-- Definitional expansion of `overloadedTilting`. -/
theorem overloadedTilting_def (g : ℝ → ℝ) (m θ₁ θ₂ : ℝ) :
    overloadedTilting g m θ₁ θ₂ = g m + overloadedEntropyReal m 1 θ₁ θ₂ := by rfl

/-- Evaluation of `overloadedTilting` at `θ₁ = 0`, `θ₂ = 0`. -/
@[simp]
theorem overloadedTilting_zero_zero (g : ℝ → ℝ) (m : ℝ) :
    overloadedTilting g m 0 0 = tiltingFn g m := by
  rw [overloadedTilting_def, overloadedEntropyReal_def, angularAmplitude_zero_zero, tiltingFn_def]
  ring

/-- Explicit second partial derivative `∂_2^2 [ψ^g](m, 0, 0)` (`main.tex:630`). -/
noncomputable def tiltingPartial22 (m : ℝ) : ℝ :=
  -(2 * Real.sqrt ((1 + m) / 2) / (Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)))

/-- Definitional expansion of `tiltingPartial22`. -/
theorem tiltingPartial22_def (m : ℝ) :
    tiltingPartial22 m =
      -(2 * Real.sqrt ((1 + m) / 2) / (Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2))) := by
  rfl

/-- Explicit `∂_3^2 [ψ^g](m, 0, 0)` (repaired sign vs. `main.tex:630`). -/
noncomputable def tiltingPartial33 (m : ℝ) : ℝ :=
  -(2 * Real.sqrt ((1 - m) / 2) / (Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)))

/-- Definitional expansion of `tiltingPartial33`. -/
theorem tiltingPartial33_def (m : ℝ) :
    tiltingPartial33 m =
      -(2 * Real.sqrt ((1 - m) / 2) / (Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2))) := by
  rfl

private lemma one_add_div_two_pos {m : ℝ} (hm : m ∈ Ioo (-1) 1) : 0 < (1 + m) / 2 := by
  have := hm.1; linarith

private lemma one_sub_div_two_pos {m : ℝ} (hm : m ∈ Ioo (-1) 1) : 0 < (1 - m) / 2 := by
  have := hm.2; linarith

private lemma sqrt_add_plus_sqrt_sub_pos {m : ℝ} (hm : m ∈ Ioo (-1) 1) :
    0 < Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2) :=
  add_pos (Real.sqrt_pos.mpr (one_add_div_two_pos hm))
    (Real.sqrt_pos.mpr (one_sub_div_two_pos hm))

/-- Strict negativity of `tiltingPartial22 m` for `m ∈ (-1, 1)`. -/
theorem tiltingPartial22_neg {m : ℝ} (hm : m ∈ Ioo (-1) 1) : tiltingPartial22 m < 0 := by
  rw [tiltingPartial22_def, neg_lt_zero]
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (one_add_div_two_pos hm)))
    (sqrt_add_plus_sqrt_sub_pos hm)

/-- Strict negativity of `tiltingPartial33 m` for `m ∈ (-1, 1)`. -/
theorem tiltingPartial33_neg {m : ℝ} (hm : m ∈ Ioo (-1) 1) : tiltingPartial33 m < 0 := by
  rw [tiltingPartial33_def, neg_lt_zero]
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (one_sub_div_two_pos hm)))
    (sqrt_add_plus_sqrt_sub_pos hm)

private lemma angularAmplitude_one_pos {m θ₁ θ₂ : ℝ} (hm : m ∈ Ioo (-1) 1)
    (hθ₁ : |θ₁| < Real.pi / 2) (hθ₂ : |θ₂| < Real.pi / 2) :
    0 < angularAmplitude m 1 θ₁ θ₂ := by
  rw [angularAmplitude_def]
  exact add_pos
    (mul_pos (Real.sqrt_pos.mpr (one_add_div_two_pos hm)) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ₁)))
    (mul_pos (Real.sqrt_pos.mpr (one_sub_div_two_pos hm)) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ₂)))

private lemma iteratedDeriv_two_log_cos_add (c p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    iteratedDeriv 2 (fun θ ↦ c + Real.log ((p * Real.cos θ + q) ^ 2)) 0 = -(2 * p / (p + q)) := by
  let U : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hU_mem : U ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_div_two_pos) Real.pi_div_two_pos
  have hpos : ∀ θ ∈ U, 0 < p * Real.cos θ + q := fun θ hθ ↦
    add_pos (mul_pos hp (Real.cos_pos_of_mem_Ioo hθ)) hq
  let fn : ℝ → ℝ := fun θ ↦ c + 2 * Real.log (p * Real.cos θ + q)
  let fn' : ℝ → ℝ := fun θ ↦ -(2 * p * Real.sin θ) / (p * Real.cos θ + q)
  have hev_eq : (fun θ ↦ c + Real.log ((p * Real.cos θ + q) ^ 2)) =ᶠ[𝓝 (0 : ℝ)] fn := by
    filter_upwards [hU_mem] with θ _; simp only [fn, Real.log_pow, Nat.cast_ofNat]
  have hderiv : ∀ θ ∈ U, HasDerivAt fn (fn' θ) θ := fun θ hθ ↦ by
    have h1 : HasDerivAt (fun x ↦ p * Real.cos x + q) (-p * Real.sin θ) θ := by
      simpa [neg_mul] using ((Real.hasDerivAt_cos θ).const_mul p).add_const q
    convert ((h1.log (hpos θ hθ).ne').const_mul 2).const_add c using 1
    simp only [fn']; ring
  have hev_deriv : deriv fn =ᶠ[𝓝 (0 : ℝ)] fn' := by
    filter_upwards [hU_mem] with θ hθ using (hderiv θ hθ).deriv
  have hnum : HasDerivAt (fun x ↦ -(2 * p * Real.sin x)) (-(2 * p) * Real.cos 0) 0 := by
    convert ((Real.hasDerivAt_sin 0).const_mul (-(2 * p))) using 1; simp [mul_assoc]
  have hden : HasDerivAt (fun x ↦ p * Real.cos x + q) (-p * Real.sin 0) 0 := by
    simpa [neg_mul] using ((Real.hasDerivAt_cos 0).const_mul p).add_const q
  have h0ne : p * Real.cos 0 + q ≠ 0 := by simpa [Real.cos_zero] using (add_pos hp hq).ne'
  have hd := hnum.div hden h0ne
  rw [hev_eq.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq,
    show fn' = (fun x ↦ -(2 * p * Real.sin x)) / (fun x ↦ p * Real.cos x + q) from rfl, hd.deriv]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, neg_mul]
  field_simp [(add_pos hp hq).ne']

/-- `iteratedDeriv 2` of `θ₁ ↦ overloadedTilting g m θ₁ 0` at `0` equals `tiltingPartial22 m`. -/
theorem iteratedDeriv_two_overloadedTilting_theta1 (g : ℝ → ℝ) {m : ℝ} (hm : m ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (fun θ₁ ↦ overloadedTilting g m θ₁ 0) 0 = tiltingPartial22 m := by
  have heq : (fun θ₁ ↦ overloadedTilting g m θ₁ 0) = fun θ₁ ↦ (g m + 1) +
      Real.log ((Real.sqrt ((1 + m) / 2) * Real.cos θ₁ + Real.sqrt ((1 - m) / 2)) ^ 2) := by
    funext θ₁; rw [overloadedTilting_def, overloadedEntropyReal_def, angularAmplitude_def,
      Real.cos_zero, mul_one]; ring
  rw [heq, iteratedDeriv_two_log_cos_add _ _ _ (Real.sqrt_pos.mpr (one_add_div_two_pos hm))
    (Real.sqrt_pos.mpr (one_sub_div_two_pos hm)), tiltingPartial22_def]

/-- `iteratedDeriv 2` of `θ₂ ↦ overloadedTilting g m 0 θ₂` at `0` equals `tiltingPartial33 m`
(note `main.tex:630` misprints `- ∂_3^2` on the LHS). -/
theorem iteratedDeriv_two_overloadedTilting_theta2 (g : ℝ → ℝ) {m : ℝ} (hm : m ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (fun θ₂ ↦ overloadedTilting g m 0 θ₂) 0 = tiltingPartial33 m := by
  have heq : (fun θ₂ ↦ overloadedTilting g m 0 θ₂) = fun θ₂ ↦ (g m + 1) +
      Real.log ((Real.sqrt ((1 - m) / 2) * Real.cos θ₂ + Real.sqrt ((1 + m) / 2)) ^ 2) := by
    funext θ₂; rw [overloadedTilting_def, overloadedEntropyReal_def, angularAmplitude_def,
      Real.cos_zero, mul_one]; ring_nf
  rw [heq, iteratedDeriv_two_log_cos_add _ _ _ (Real.sqrt_pos.mpr (one_sub_div_two_pos hm))
    (Real.sqrt_pos.mpr (one_add_div_two_pos hm)), tiltingPartial33_def,
    add_comm (Real.sqrt ((1 - m) / 2))]

end TiltingFunction

/-! ### Classification of Global Maxima -/

section MaximaClassification

/-- Global maximizers `M*(ψ^g)` of `tiltingFn g` on `[-1, 1]` (`main.tex:545, 582`). -/
def globalMaxima (g : ℝ → ℝ) : Set ℝ :=
  {m ∈ Icc (-1 : ℝ) 1 | ∀ x ∈ Icc (-1 : ℝ) 1, tiltingFn g x ≤ tiltingFn g m}

/-- Definitional expansion of `globalMaxima`. -/
theorem globalMaxima_def (g : ℝ → ℝ) :
    globalMaxima g = {m ∈ Icc (-1 : ℝ) 1 | ∀ x ∈ Icc (-1 : ℝ) 1, tiltingFn g x ≤ tiltingFn g m} :=
  by rfl

@[simp]
theorem mem_globalMaxima_iff {g : ℝ → ℝ} {m : ℝ} :
    m ∈ globalMaxima g ↔ m ∈ Icc (-1 : ℝ) 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, tiltingFn g x ≤ tiltingFn g m :=
  by rfl

/-- `m ∈ (-1, 1)` is a maximizing point of type `k ≥ 1` for `ψ^g` (`main.tex:560, 582`). -/
def IsMaxOfType (g : ℝ → ℝ) (m : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ m ∈ Ioo (-1 : ℝ) 1 ∧ iteratedDeriv (2 * k) (tiltingFn g) m < 0 ∧
    ∀ j, 1 ≤ j → j ≤ 2 * k - 1 → iteratedDeriv j (tiltingFn g) m = 0

/-- Definitional characterization of `IsMaxOfType`. -/
theorem isMaxOfType_iff {g : ℝ → ℝ} {m : ℝ} {k : ℕ} :
    IsMaxOfType g m k ↔
      1 ≤ k ∧ m ∈ Ioo (-1 : ℝ) 1 ∧ iteratedDeriv (2 * k) (tiltingFn g) m < 0 ∧
        ∀ j, 1 ≤ j → j ≤ 2 * k - 1 → iteratedDeriv j (tiltingFn g) m = 0 := by rfl

/-- Uniqueness of the type `k` in `IsMaxOfType`. -/
theorem IsMaxOfType.unique {g : ℝ → ℝ} {m : ℝ} {k₁ k₂ : ℕ}
    (h₁ : IsMaxOfType g m k₁) (h₂ : IsMaxOfType g m k₂) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzero := h₂.2.2.2 (2 * k₁) (by have := h₁.1; omega) (by omega)
    exact (h₁.2.2.1.ne hzero).elim
  · have hzero := h₁.2.2.2 (2 * k₂) (by have := h₂.1; omega) (by omega)
    exact (h₂.2.2.1.ne hzero).elim

/-- Type `k(m*)` of a point `m*`, equal to the unique `k` satisfying `IsMaxOfType g m* k` if one
exists, and `0` otherwise (`main.tex:582`). -/
noncomputable def maxType (g : ℝ → ℝ) (m : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, IsMaxOfType g m k then Classical.choose h else 0

/-- Compatibility of `maxType` with `IsMaxOfType`. -/
theorem maxType_eq_of_isMaxOfType {g : ℝ → ℝ} {m : ℝ} {k : ℕ} (hk : IsMaxOfType g m k) :
    maxType g m = k := by
  rw [maxType]
  split_ifs with h
  · exact (Classical.choose_spec h).unique hk
  · exact (h ⟨k, hk⟩).elim

/-- Maximal type `k_∞(ψ^g) = max_{m* ∈ S} k(m*)` over a finite set `S` (`main.tex:585`). -/
noncomputable def maximalType (g : ℝ → ℝ) (S : Finset ℝ) : ℕ :=
  S.sup (maxType g)

/-- Definitional expansion of `maximalType`. -/
theorem maximalType_def (g : ℝ → ℝ) (S : Finset ℝ) :
    maximalType g S = S.sup (maxType g) := by rfl

/-- Every element of `S` has type bounded above by `maximalType g S`. -/
theorem le_maximalType {g : ℝ → ℝ} {S : Finset ℝ} {m : ℝ} (hm : m ∈ S) :
    maxType g m ≤ maximalType g S :=
  Finset.le_sup hm

/-- Global maxima of maximal type `M*_∞(ψ^g) = {m* ∈ S : k(m*) = k_∞}` (`main.tex:585`). -/
noncomputable def maximaOfMaximalType (g : ℝ → ℝ) (S : Finset ℝ) : Finset ℝ :=
  S.filter (fun m ↦ maxType g m = maximalType g S)

/-- Definitional expansion of `maximaOfMaximalType`. -/
theorem maximaOfMaximalType_def (g : ℝ → ℝ) (S : Finset ℝ) :
    maximaOfMaximalType g S = S.filter (fun m ↦ maxType g m = maximalType g S) := by rfl

@[simp]
theorem mem_maximaOfMaximalType_iff {g : ℝ → ℝ} {S : Finset ℝ} {m : ℝ} :
    m ∈ maximaOfMaximalType g S ↔ m ∈ S ∧ maxType g m = maximalType g S :=
  Finset.mem_filter

end MaximaClassification

/-! ### Taylor Expansion, Uniform Bound, and Rescaled Limit -/

section TiltingTaylor

private lemma contDiffOn_sqrt_one_add :
    ContDiffOn ℝ ∞ (fun m : ℝ ↦ Real.sqrt ((1 + m) / 2)) (Ioo (-1) 1) :=
  ((contDiffOn_const.add contDiffOn_id).div_const 2).sqrt fun _ hm ↦
    (one_add_div_two_pos hm).ne'

private lemma contDiffOn_sqrt_one_sub :
    ContDiffOn ℝ ∞ (fun m : ℝ ↦ Real.sqrt ((1 - m) / 2)) (Ioo (-1) 1) :=
  ((contDiffOn_const.sub contDiffOn_id).div_const 2).sqrt fun _ hm ↦
    (one_sub_div_two_pos hm).ne'

private lemma contDiffOn_tiltingFn {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo (-1) 1)) :
    ContDiffOn ℝ ∞ (tiltingFn g) (Ioo (-1) 1) := by
  rw [show tiltingFn g = fun m ↦ g m + 1 +
      Real.log ((Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)) ^ 2) from
    funext (tiltingFn_def g)]
  exact (hg.add contDiffOn_const).add
    (((contDiffOn_sqrt_one_add.add contDiffOn_sqrt_one_sub).pow 2).log fun _ hm ↦
      pow_ne_zero 2 (sqrt_add_plus_sqrt_sub_pos hm).ne')

private lemma contDiffOn_tiltingPartial22 : ContDiffOn ℝ ∞ tiltingPartial22 (Ioo (-1) 1) := by
  rw [show tiltingPartial22 = fun m ↦ -(2 * Real.sqrt ((1 + m) / 2) /
      (Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2))) from funext tiltingPartial22_def]
  exact ((contDiffOn_const.mul contDiffOn_sqrt_one_add).div
    (contDiffOn_sqrt_one_add.add contDiffOn_sqrt_one_sub)
    fun _ hm ↦ (sqrt_add_plus_sqrt_sub_pos hm).ne').neg

private lemma contDiffOn_tiltingPartial33 : ContDiffOn ℝ ∞ tiltingPartial33 (Ioo (-1) 1) := by
  rw [show tiltingPartial33 = fun m ↦ -(2 * Real.sqrt ((1 - m) / 2) /
      (Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2))) from funext tiltingPartial33_def]
  exact ((contDiffOn_const.mul contDiffOn_sqrt_one_sub).div
    (contDiffOn_sqrt_one_add.add contDiffOn_sqrt_one_sub)
    fun _ hm ↦ (sqrt_add_plus_sqrt_sub_pos hm).ne').neg

private lemma iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    {x : ℝ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffAt ℝ n f x) :
    iteratedDerivWithin n f s x = iteratedDeriv n f x := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv hs hf hx]

private lemma continuousOn_iteratedDeriv_of_contDiffOn {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContinuousOn (iteratedDeriv n f) s := by
  have hcont_within := (hf.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_iteratedDerivWithin
    (n := n) le_rfl hs.uniqueDiffOn
  refine hcont_within.congr fun x hx ↦ (iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt
    hs.uniqueDiffOn hx ((hf.contDiffAt (hs.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.mpr le_top))).symm

private lemma continuousOn_deriv_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) : ContinuousOn (deriv f) s := by
  simpa [iteratedDeriv_one] using continuousOn_iteratedDeriv_of_contDiffOn (n := 1) hs hf

private lemma tiltingFn_taylor_expansion {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-1) 1)) {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) {u : ℝ} (hu : mStar + u ∈ Ioo (-1) 1) :
    tiltingFn g (mStar + u) =
      tiltingFn g mStar +
        (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k) +
        ((1 / ((2 * k).factorial : ℝ)) * ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (2 * k) * iteratedDeriv (2 * k + 1) (tiltingFn g) (mStar + t * u)) *
          u ^ (2 * k + 1) := by
  by_cases hu0 : u = 0
  · subst hu0; have hk2 : 2 * k ≠ 0 := by have := hmax.1; omega
    simp [hk2]
  · have hsub : uIcc mStar (mStar + u) ⊆ Ioo (-1) 1 := fun x hx ↦ by
      rw [mem_uIcc] at hx
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact ⟨lt_of_lt_of_le hmax.2.1.1 hx1, lt_of_le_of_lt hx2 hu.2⟩
      · exact ⟨lt_of_lt_of_le hu.1 hx1, lt_of_le_of_lt hx2 hmax.2.1.2⟩
    have hunique : UniqueDiffOn ℝ (uIcc mStar (mStar + u)) :=
      uniqueDiffOn_uIcc (by intro heq; apply hu0; linarith)
    have hcd_all : ContDiffOn ℝ ∞ (tiltingFn g) (Ioo (-1) 1) := contDiffOn_tiltingFn hg
    have htay := taylor_integral_remainder
      ((hcd_all.mono hsub).of_le (WithTop.coe_le_coe.mpr le_top) :
        ContDiffOn ℝ ((2 * k + 1 : ℕ) : ℕ∞ω) _ _)
      (x₀ := mStar) (x := mStar + u)
    have hcontAt : ∀ y ∈ uIcc mStar (mStar + u), ContDiffAt ℝ ∞ (tiltingFn g) y :=
      fun y hy ↦ hcd_all.contDiffAt (isOpen_Ioo.mem_nhds (hsub hy))
    have hpoly : taylorWithinEval (tiltingFn g) (2 * k) (uIcc mStar (mStar + u)) mStar (mStar + u) =
        tiltingFn g mStar +
          (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
            u ^ (2 * k) := by
      rw [taylor_within_apply]
      have hterm : ∀ j ∈ Finset.range (2 * k + 1),
          ((j.factorial : ℝ)⁻¹ * (mStar + u - mStar) ^ j) •
            iteratedDerivWithin j (tiltingFn g) (uIcc mStar (mStar + u)) mStar =
          if j = 0 then tiltingFn g mStar
          else if j = 2 * k then
            (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
              u ^ (2 * k)
          else 0 := fun j hj_mem ↦ by
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt
          hunique left_mem_uIcc ((hcontAt mStar left_mem_uIcc).of_le
            (WithTop.coe_le_coe.mpr le_top)), add_sub_cancel_left]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · by_cases hj2k : j = 2 * k
          · subst hj2k; simp [hj0, one_div]; ring
          · have hj_lt := Finset.mem_range.mp hj_mem
            simp [hj0, hj2k, hmax.2.2.2 j (by omega) (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
      have h0_sum : ∑ j ∈ Finset.range (2 * k),
          (if j = 0 then tiltingFn g mStar
            else if j = 2 * k then
              (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
                u ^ (2 * k)
            else 0) = tiltingFn g mStar := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          have := Finset.mem_range.mp hj
          simp [hj0, show j ≠ 2 * k by omega]
        · intro hmem
          exfalso; exact hmem (Finset.mem_range.mpr (by have := hmax.1; omega))
      have hk2_ne : 2 * k ≠ 0 := by have := hmax.1; omega
      rw [h0_sum]; simp [hk2_ne]
    have hint_eq :
        (∫ s in mStar..(mStar + u),
          ((mStar + u - s) ^ (2 * k) / ((2 * k).factorial : ℝ)) •
            iteratedDerivWithin (2 * k + 1) (tiltingFn g) (uIcc mStar (mStar + u)) s) =
        ((1 / ((2 * k).factorial : ℝ)) * ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (2 * k) * iteratedDeriv (2 * k + 1) (tiltingFn g) (mStar + t * u)) *
          u ^ (2 * k + 1) := by
      have hcongr : EqOn
          (fun s ↦ ((mStar + u - s) ^ (2 * k) / ((2 * k).factorial : ℝ)) •
            iteratedDerivWithin (2 * k + 1) (tiltingFn g) (uIcc mStar (mStar + u)) s)
          (fun s ↦ ((mStar + u - s) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            iteratedDeriv (2 * k + 1) (tiltingFn g) s)
          (uIcc mStar (mStar + u)) := fun s hs ↦ by
        dsimp only
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt
          hunique hs ((hcontAt s hs).of_le (WithTop.coe_le_coe.mpr le_top))]
      rw [intervalIntegral.integral_congr hcongr]
      have hcomp := intervalIntegral.integral_comp_add_mul
        (fun s ↦ ((mStar + u - s) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          iteratedDeriv (2 * k + 1) (tiltingFn g) s) (a := (0 : ℝ)) (b := 1) hu0 mStar
      simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hcomp
      have hmul := congrArg (u * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at hmul
      rw [← hmul, ← intervalIntegral.integral_const_mul,
        show (∫ t in (0 : ℝ)..1, u * (((mStar + u - (mStar + u * t)) ^ (2 * k) /
            ((2 * k).factorial : ℝ)) *
          iteratedDeriv (2 * k + 1) (tiltingFn g) (mStar + u * t))) =
          (u ^ (2 * k + 1) * (1 / ((2 * k).factorial : ℝ))) *
            ∫ t in (0 : ℝ)..1,
              (1 - t) ^ (2 * k) * iteratedDeriv (2 * k + 1) (tiltingFn g) (mStar + t * u) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [show mStar + u - (mStar + u * t) = u * (1 - t) by ring, mul_pow, mul_comm u t,
          pow_succ']; ring]
      ring
    linarith [htay, hpoly, hint_eq]

private lemma til_deriv_integral_formula {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-1) 1))
    {mStar u : ℝ} (hm : mStar ∈ Ioo (-1) 1) (hu : mStar + u ∈ Ioo (-1) 1) :
    f (mStar + u) = f mStar + (∫ t in (0 : ℝ)..1, deriv f (mStar + t * u)) * u := by
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, mStar + t * u ∈ Ioo (-1) 1 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one, mem_Icc] at ht
    simpa [smul_eq_mul, show (1 - t) * mStar + t * (mStar + u) = mStar + t * u by ring] using
      convex_Ioo (-1 : ℝ) 1 hm hu (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hhas : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (mStar + s * u)) (deriv f (mStar + t * u) * u) t := fun t ht ↦
    (((hf.contDiffAt (isOpen_Ioo.mem_nhds (hmem t ht))).differentiableAt
      (by simp)).hasDerivAt).comp t (by simpa using ((hasDerivAt_id t).mul_const u).const_add mStar)
  have hcont_deriv : ContinuousOn (fun t ↦ deriv f (mStar + t * u) * u) (uIcc (0 : ℝ) 1) :=
    ((continuousOn_deriv_of_contDiffOn isOpen_Ioo hf).comp
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      hmem).mul continuousOn_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hcont_deriv.intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at hint
  simp only [one_mul, zero_mul, add_zero] at hint
  linarith

private lemma angular_entropy_taylor_two {m θ₁ θ₂ : ℝ} (hm : m ∈ Ioo (-1) 1)
    (hθ₁ : |θ₁| < Real.pi / 2) (hθ₂ : |θ₂| < Real.pi / 2) :
    overloadedEntropyReal m 1 θ₁ θ₂ =
      overloadedEntropyReal m 1 0 0 +
        (1 / 2 : ℝ) * tiltingPartial22 m * θ₁ ^ 2 +
        (1 / 2 : ℝ) * tiltingPartial33 m * θ₂ ^ 2 +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
          iteratedDeriv 3 (fun s ↦ overloadedEntropyReal m 1 (s * θ₁) (s * θ₂)) t := by
  let a := Real.sqrt ((1 + m) / 2)
  let b := Real.sqrt ((1 - m) / 2)
  let A : ℝ → ℝ := fun s ↦ a * Real.cos (s * θ₁) + b * Real.cos (s * θ₂)
  let psi : ℝ → ℝ := fun s ↦ overloadedEntropyReal m 1 (s * θ₁) (s * θ₂)
  let r : ℝ := min (1 / 2)
    (min ((Real.pi / 2 - |θ₁|) / (2 * (|θ₁| + 1))) ((Real.pi / 2 - |θ₂|) / (2 * (|θ₂| + 1))))
  have hr_pos : 0 < r := lt_min (by norm_num)
    (lt_min (div_pos (sub_pos.mpr hθ₁) (by positivity)) (div_pos (sub_pos.mpr hθ₂) (by positivity)))
  have hr_angle : ∀ s ∈ Ioo (-r) (1 + r),
      |s * θ₁| < Real.pi / 2 ∧ |s * θ₂| < Real.pi / 2 := fun s hs ↦ by
    have hs_abs : |s| < 1 + r := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
    have hbd : ∀ θ : ℝ, |θ| < Real.pi / 2 → r ≤ (Real.pi / 2 - |θ|) / (2 * (|θ| + 1)) →
        |s * θ| < Real.pi / 2 := fun θ hθ hle ↦ by
      have hne : |θ| + 1 ≠ 0 := by positivity
      have hrθ : r * |θ| ≤ (Real.pi / 2 - |θ|) / 2 := calc
        r * |θ| ≤ ((Real.pi / 2 - |θ|) / (2 * (|θ| + 1))) * (|θ| + 1) := by gcongr; linarith
        _ = (Real.pi / 2 - |θ|) / 2 := by field_simp [hne]
      rw [abs_mul]
      calc |s| * |θ| ≤ (1 + r) * |θ| := mul_le_mul_of_nonneg_right hs_abs.le (abs_nonneg _)
        _ = |θ| + r * |θ| := by ring
        _ ≤ |θ| + (Real.pi / 2 - |θ|) / 2 := by linarith
        _ < Real.pi / 2 := by linarith
    exact ⟨hbd θ₁ hθ₁ ((min_le_right _ _).trans (min_le_left _ _)),
      hbd θ₂ hθ₂ ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hr_pos_on : ∀ s ∈ Ioo (-r) (1 + r), 0 < A s := fun s hs ↦ by
    simpa [A, angularAmplitude_def, a, b] using
      angularAmplitude_one_pos hm (hr_angle s hs).1 (hr_angle s hs).2
  have hA_cont : ContDiff ℝ ∞ A :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)))
  have hpsi_cd_open : ContDiffOn ℝ ∞ psi (Ioo (-r) (1 + r)) := by
    have hamp_eq : psi = fun s ↦ 1 + Real.log ((A s) ^ 2) := by
      funext s; simp only [psi, overloadedEntropyReal_def, angularAmplitude_def, A, a, b]
    rw [hamp_eq]
    exact contDiffOn_const.add ((hA_cont.contDiffOn.pow 2).log fun s hs ↦
      pow_ne_zero 2 (hr_pos_on s hs).ne')
  have hsub_Icc : uIcc (0 : ℝ) 1 ⊆ Ioo (-r) (1 + r) := by
    rw [uIcc_of_le zero_le_one]
    exact fun s hs ↦ ⟨by linarith [hs.1, hr_pos], by linarith [hs.2, hr_pos]⟩
  have hpsi_contAt : ∀ s ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ psi s :=
    fun s hs ↦ hpsi_cd_open.contDiffAt (isOpen_Ioo.mem_nhds (hsub_Icc hs))
  have htay := taylor_integral_remainder
    ((hpsi_cd_open.mono hsub_Icc).of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiffOn ℝ ((2 + 1 : ℕ) : ℕ∞ω) _ _) (x₀ := (0 : ℝ)) (x := (1 : ℝ))
  let A' : ℝ → ℝ := fun s ↦ -a * θ₁ * Real.sin (s * θ₁) - b * θ₂ * Real.sin (s * θ₂)
  have hpsi_nhds : psi =ᶠ[𝓝 (0 : ℝ)] fun s ↦ 1 + 2 * Real.log (A s) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) (by linarith : (0 : ℝ) < 1 + r)]
      with s _
    simp only [psi, overloadedEntropyReal_def, angularAmplitude_def, A, a, b,
      Real.log_pow, Nat.cast_ofNat]
  have hA_deriv : ∀ s : ℝ, HasDerivAt A (A' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ a * Real.cos (x * θ₁)) (-a * θ₁ * Real.sin (s * θ₁)) s := by
      simpa [neg_mul, mul_assoc, mul_comm, mul_left_comm] using
        ((Real.hasDerivAt_cos (s * θ₁)).comp s ((hasDerivAt_id s).mul_const θ₁)).const_mul a
    have h2 : HasDerivAt (fun x ↦ b * Real.cos (x * θ₂)) (-b * θ₂ * Real.sin (s * θ₂)) s := by
      simpa [neg_mul, mul_assoc, mul_comm, mul_left_comm] using
        ((Real.hasDerivAt_cos (s * θ₂)).comp s ((hasDerivAt_id s).mul_const θ₂)).const_mul b
    convert h1.add h2 using 1
    simp only [A']; ring
  have hpsi_deriv_nhds : deriv psi =ᶠ[𝓝 (0 : ℝ)] fun s ↦ 2 * A' s / A s := by
    have h1 : deriv (fun s ↦ 1 + 2 * Real.log (A s)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ 2 * A' s / A s := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) (by linarith : (0 : ℝ) < 1 + r)]
        with s hs
      rw [((((hA_deriv s).log (hr_pos_on s hs).ne').const_mul 2).const_add 1).deriv]; ring
    exact hpsi_nhds.deriv.trans h1
  have hderiv1_0 : deriv psi 0 = 0 := by
    rw [hpsi_deriv_nhds.eq_of_nhds]; simp [A', zero_mul, Real.sin_zero]
  have hderiv2_0 :
      iteratedDeriv 2 psi 0 = tiltingPartial22 m * θ₁ ^ 2 + tiltingPartial33 m * θ₂ ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hpsi_deriv_nhds.deriv_eq]
    have hA'_deriv : HasDerivAt A' (-a * θ₁ ^ 2 - b * θ₂ ^ 2) 0 := by
      have h1 : HasDerivAt (fun x ↦ -a * θ₁ * Real.sin (x * θ₁)) (-a * θ₁ ^ 2) 0 := by
        convert (((Real.hasDerivAt_sin (0 * θ₁)).comp 0
          ((hasDerivAt_id 0).mul_const θ₁)).const_mul (-a * θ₁)) using 1 <;>
          [simp [mul_assoc]; (simp; ring)]
      have h2 : HasDerivAt (fun x ↦ b * θ₂ * Real.sin (x * θ₂)) (b * θ₂ ^ 2) 0 := by
        convert (((Real.hasDerivAt_sin (0 * θ₂)).comp 0
          ((hasDerivAt_id 0).mul_const θ₂)).const_mul (b * θ₂)) using 1 <;>
          [simp [mul_assoc]; (simp; ring)]
      exact h1.sub h2
    have hA0_ne : A 0 ≠ 0 := (hr_pos_on 0 ⟨neg_lt_zero.mpr hr_pos, by linarith⟩).ne'
    have hd := (hA'_deriv.const_mul 2).div (hA_deriv 0) hA0_ne
    rw [show (fun s ↦ 2 * A' s / A s) = (fun y ↦ 2 * A' y) / A from rfl, hd.deriv]
    have hA0_val : A 0 = a + b := by simp [A, zero_mul, Real.cos_zero]
    have hA'0_val : A' 0 = 0 := by simp [A', zero_mul, Real.sin_zero]
    rw [hA0_val, hA'0_val, tiltingPartial22_def, tiltingPartial33_def]
    have hab_ne : a + b ≠ 0 := (sqrt_add_plus_sqrt_sub_pos hm).ne'
    change _ = -(2 * a / (a + b)) * θ₁ ^ 2 + -(2 * b / (a + b)) * θ₂ ^ 2
    field_simp [hab_ne]; ring
  have hunique : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have hpoly : taylorWithinEval psi 2 (uIcc (0 : ℝ) 1) 0 1 =
      overloadedEntropyReal m 1 0 0 +
        (1 / 2 : ℝ) * tiltingPartial22 m * θ₁ ^ 2 +
        (1 / 2 : ℝ) * tiltingPartial33 m * θ₂ ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1_eq : iteratedDerivWithin 1 psi (uIcc (0 : ℝ) 1) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt hunique left_mem_uIcc
        ((hpsi_contAt 0 left_mem_uIcc).of_le (WithTop.coe_le_coe.mpr le_top)),
        iteratedDeriv_one, hderiv1_0]
    have h2_eq : iteratedDerivWithin 2 psi (uIcc (0 : ℝ) 1) 0 =
        tiltingPartial22 m * θ₁ ^ 2 + tiltingPartial33 m * θ₂ ^ 2 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt hunique left_mem_uIcc
        ((hpsi_contAt 0 left_mem_uIcc).of_le (WithTop.coe_le_coe.mpr le_top)), hderiv2_0]
    rw [show iteratedDerivWithin 0 psi (uIcc (0 : ℝ) 1) 0 = overloadedEntropyReal m 1 0 0 by
      simp [iteratedDerivWithin_zero, psi], h1_eq, h2_eq]
    simp only [sub_zero, one_pow, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, mul_one, mul_zero, smul_eq_mul, add_zero]
    ring
  have hint :
      (∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / ((2 : ℕ).factorial : ℝ)) •
          iteratedDerivWithin 3 psi (uIcc (0 : ℝ) 1) t) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * iteratedDeriv 3 psi t := by
    have hcongr : EqOn
        (fun t ↦ ((1 - t) ^ 2 / ((2 : ℕ).factorial : ℝ)) •
          iteratedDerivWithin 3 psi (uIcc (0 : ℝ) 1) t)
        (fun t ↦ (1 / 2 : ℝ) * ((1 - t) ^ 2 * iteratedDeriv 3 psi t))
        (uIcc (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt
        hunique ht ((hpsi_contAt t ht).of_le (WithTop.coe_le_coe.mpr le_top))]
      norm_num; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hpsi1 : psi 1 = overloadedEntropyReal m 1 θ₁ θ₂ := by simp [psi]
  rw [hpoly, hint, hpsi1] at htay
  linarith

/-- **Lemma `thm:tilting function taylor polynomial`** (Taylor expansion with integral remainder,
`main.tex:560-571`, `1422-1435`, decomposed cleanly into `tiltingFn` in `u` and the angular excess
in `(θ₁, θ₂)`). -/
theorem overloadedTilting_taylor_expansion {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-1) 1)) {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) {u θ₁ θ₂ : ℝ}
    (hu : mStar + u ∈ Ioo (-1) 1) (hθ₁ : |θ₁| < Real.pi / 2) (hθ₂ : |θ₂| < Real.pi / 2) :
    overloadedTilting g (mStar + u) θ₁ θ₂ =
      tiltingFn g mStar +
        (1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
        (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
        (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k) +
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, deriv tiltingPartial22 (mStar + t * u)) * u * θ₁ ^ 2 +
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, deriv tiltingPartial33 (mStar + t * u)) * u * θ₂ ^ 2 +
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
          iteratedDeriv 3 (fun s ↦ overloadedEntropyReal (mStar + u) 1 (s * θ₁) (s * θ₂)) t) +
        ((1 / ((2 * k).factorial : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (2 * k) *
          iteratedDeriv (2 * k + 1) (tiltingFn g) (mStar + t * u)) * u ^ (2 * k + 1) := by
  have hsplit : overloadedTilting g (mStar + u) θ₁ θ₂ =
      tiltingFn g (mStar + u) +
        (overloadedEntropyReal (mStar + u) 1 θ₁ θ₂ - overloadedEntropyReal (mStar + u) 1 0 0) := by
    rw [overloadedTilting_def, ← overloadedTilting_zero_zero g (mStar + u), overloadedTilting_def]
    ring
  rw [hsplit, tiltingFn_taylor_expansion hg hmax hu, angular_entropy_taylor_two hu hθ₁ hθ₂,
    til_deriv_integral_formula contDiffOn_tiltingPartial22 hmax.2.1 hu,
    til_deriv_integral_formula contDiffOn_tiltingPartial33 hmax.2.1 hu]
  ring

private lemma exists_abs_bound_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ∃ M ≥ 0, ∀ x ∈ Icc a b, |f x| ≤ M := by
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.abs with ⟨x₀, _, hx₀⟩
  exact ⟨|f x₀|, abs_nonneg _, fun _ hx ↦ hx₀ hx⟩

private lemma abs_one_sub_cos_sub_sq_div_two_le (θ : ℝ) :
    |(1 - Real.cos θ) - θ ^ 2 / 2| ≤ θ ^ 4 / 24 := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  rw [show (1 - Real.cos θ) - θ ^ 2 / 2 =
      2 * ((Real.sin (θ / 2) - θ / 2) * (Real.sin (θ / 2) + θ / 2)) by rw [hcos]; ring,
    abs_mul, abs_of_pos two_pos, abs_mul]
  have h1 : |Real.sin (θ / 2) - θ / 2| ≤ |θ / 2| ^ 3 / 6 := by
    rw [abs_sub_comm]; exact Real.abs_sub_sin_le (θ / 2)
  have h2 : |Real.sin (θ / 2) + θ / 2| ≤ 2 * |θ / 2| := calc
    |Real.sin (θ / 2) + θ / 2| ≤ |Real.sin (θ / 2)| + |θ / 2| := abs_add_le _ _
    _ ≤ |θ / 2| + |θ / 2| := add_le_add Real.abs_sin_le_abs le_rfl
    _ = 2 * |θ / 2| := by ring
  have hprod : |Real.sin (θ / 2) - θ / 2| * |Real.sin (θ / 2) + θ / 2| ≤
      (|θ / 2| ^ 3 / 6) * (2 * |θ / 2|) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  calc 2 * (|Real.sin (θ / 2) - θ / 2| * |Real.sin (θ / 2) + θ / 2|)
      ≤ 2 * ((|θ / 2| ^ 3 / 6) * (2 * |θ / 2|)) := by linarith
    _ = |θ / 2| ^ 4 * (2 / 3) := by ring
    _ = (θ / 2) ^ 4 * (2 / 3) := by rw [show |θ / 2| ^ 4 = (|θ / 2| ^ 2) ^ 2 by ring, sq_abs]; ring
    _ = θ ^ 4 / 24 := by ring

private lemma abs_tiltingPartial22_le {m : ℝ} (hm : m ∈ Ioo (-1) 1) :
    |tiltingPartial22 m| ≤ 2 := by
  rw [tiltingPartial22_def, abs_neg, abs_of_nonneg (by positivity),
    div_le_iff₀ (sqrt_add_plus_sqrt_sub_pos hm)]
  linarith [Real.sqrt_nonneg ((1 - m) / 2)]

private lemma abs_tiltingPartial33_le {m : ℝ} (hm : m ∈ Ioo (-1) 1) :
    |tiltingPartial33 m| ≤ 2 := by
  rw [tiltingPartial33_def, abs_neg, abs_of_nonneg (by positivity),
    div_le_iff₀ (sqrt_add_plus_sqrt_sub_pos hm)]
  linarith [Real.sqrt_nonneg ((1 + m) / 2)]

private lemma cos_err_bound {δ θ p : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hθ : |θ| ≤ δ)
    (hp : |p| ≤ 2) : |p * ((1 - Real.cos θ) - θ ^ 2 / 2)| ≤ δ * θ ^ 2 := by
  have hθsq : θ ^ 2 ≤ δ ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have hδ_le : δ ^ 2 / 24 ≤ δ / 2 := by nlinarith
  have hth : θ ^ 4 / 24 ≤ (δ / 2) * θ ^ 2 := calc
    θ ^ 4 / 24 = (θ ^ 2 / 24) * θ ^ 2 := by ring
    _ ≤ (δ ^ 2 / 24) * θ ^ 2 := by gcongr
    _ ≤ (δ / 2) * θ ^ 2 := by gcongr
  rw [abs_mul]
  calc |p| * |(1 - Real.cos θ) - θ ^ 2 / 2|
      ≤ 2 * (θ ^ 4 / 24) := mul_le_mul hp (abs_one_sub_cos_sub_sq_div_two_le θ)
          (abs_nonneg _) (by norm_num)
    _ ≤ 2 * ((δ / 2) * θ ^ 2) := by linarith
    _ = δ * θ ^ 2 := by ring

private lemma partial_lip_bound {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-1) 1))
    {mStar δ₀ L δ u : ℝ} (hsub : Icc (mStar - δ₀) (mStar + δ₀) ⊆ Ioo (-1) 1)
    (hm : mStar ∈ Ioo (-1) 1) (hL_nn : 0 ≤ L)
    (hL : ∀ x ∈ Icc (mStar - δ₀) (mStar + δ₀), |deriv f x| ≤ L)
    (hδ_le : δ ≤ δ₀) (hu : |u| ≤ δ) :
    |f (mStar + u) - f mStar| ≤ L * δ := by
  have hu_mem : mStar + u ∈ Ioo (-1) 1 :=
    hsub ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  rw [til_deriv_integral_formula hf hm hu_mem, add_sub_cancel_left, abs_mul]
  have hint_bd : |∫ t in (0 : ℝ)..1, deriv f (mStar + t * u)| ≤ L := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1, deriv f (mStar + t * u)‖
        ≤ L * |(1 : ℝ) - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [uIoc_of_le zero_le_one, mem_Ioc] at ht
          have htu : |t * u| ≤ δ₀ := by
            rw [abs_mul, abs_of_nonneg ht.1.le]
            exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hu.trans hδ_le)
          rw [Real.norm_eq_abs]
          exact hL _ ⟨by linarith [(abs_le.mp htu).1], by linarith [(abs_le.mp htu).2]⟩
      _ = L := by norm_num
  exact mul_le_mul hint_bd hu (abs_nonneg _) hL_nn

private lemma angular_log_excess_bound {m δ θ₁ θ₂ : ℝ} (hm : m ∈ Ioo (-1) 1)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hθ₁ : |θ₁| ≤ δ) (hθ₂ : |θ₂| ≤ δ) :
    |overloadedEntropyReal m 1 θ₁ θ₂ - overloadedEntropyReal m 1 0 0 -
        ((1 / 2 : ℝ) * tiltingPartial22 m * θ₁ ^ 2 +
          (1 / 2 : ℝ) * tiltingPartial33 m * θ₂ ^ 2)| ≤ 4 * δ * (θ₁ ^ 2 + θ₂ ^ 2) := by
  let a := Real.sqrt ((1 + m) / 2)
  let b := Real.sqrt ((1 - m) / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (one_add_div_two_pos hm)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (one_sub_div_two_pos hm)
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  let q : ℝ := (a * (1 - Real.cos θ₁) + b * (1 - Real.cos θ₂)) / (a + b)
  have hc1_le : 1 - Real.cos θ₁ ≤ θ₁ ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ₁)]
  have hc2_le : 1 - Real.cos θ₂ ≤ θ₂ ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ₂)]
  have hq_nn : 0 ≤ q := div_nonneg (add_nonneg (mul_nonneg ha_pos.le (sub_nonneg.mpr
    (Real.cos_le_one θ₁))) (mul_nonneg hb_pos.le (sub_nonneg.mpr (Real.cos_le_one θ₂)))) hab_pos.le
  have hq_le_sum : q ≤ (θ₁ ^ 2 + θ₂ ^ 2) / 2 := by
    rw [div_le_iff₀ hab_pos]
    have hnum : a * (1 - Real.cos θ₁) + b * (1 - Real.cos θ₂) ≤
        a * (θ₁ ^ 2 / 2) + b * (θ₂ ^ 2 / 2) := by gcongr
    have h1 : a * (θ₁ ^ 2 / 2) ≤ a * ((θ₁ ^ 2 + θ₂ ^ 2) / 2) := by
      gcongr; linarith [sq_nonneg θ₂]
    have h2 : b * (θ₂ ^ 2 / 2) ≤ b * ((θ₁ ^ 2 + θ₂ ^ 2) / 2) := by
      gcongr; linarith [sq_nonneg θ₁]
    linarith
  have hθ₁_sq : θ₁ ^ 2 ≤ δ ^ 2 := by rw [← sq_abs θ₁]; exact pow_le_pow_left₀ (abs_nonneg _) hθ₁ 2
  have hθ₂_sq : θ₂ ^ 2 ≤ δ ^ 2 := by rw [← sq_abs θ₂]; exact pow_le_pow_left₀ (abs_nonneg _) hθ₂ 2
  have hq_le_delta : q ≤ δ ^ 2 := hq_le_sum.trans (by linarith)
  have hq_le_quarter : q ≤ 1 / 4 := hq_le_delta.trans (by nlinarith)
  have hq_abs_lt : |q| < 1 := by rw [abs_of_nonneg hq_nn]; linarith
  have hlog_eq : overloadedEntropyReal m 1 θ₁ θ₂ - overloadedEntropyReal m 1 0 0 =
      2 * Real.log (1 - q) := by
    have hamp_eq : angularAmplitude m 1 θ₁ θ₂ = (a + b) * (1 - q) := by
      rw [angularAmplitude_def, show Real.sqrt ((1 + m) / 2) = a from rfl,
        show Real.sqrt ((1 - m) / 2) = b from rfl]
      simp only [q]; field_simp [hab_pos.ne']; ring
    rw [overloadedEntropyReal_def, overloadedEntropyReal_def, angularAmplitude_zero_zero,
      hamp_eq, Real.log_pow, Real.log_pow, Nat.cast_ofNat,
      show Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2) = a + b from rfl,
      Real.log_mul hab_pos.ne' (by linarith : 1 - q ≠ 0)]
    ring
  have h2q : -(2 * q) = tiltingPartial22 m * (1 - Real.cos θ₁) +
      tiltingPartial33 m * (1 - Real.cos θ₂) := by
    simp only [q, tiltingPartial22_def, tiltingPartial33_def,
      show Real.sqrt ((1 + m) / 2) = a from rfl, show Real.sqrt ((1 - m) / 2) = b from rfl]
    field_simp [hab_pos.ne']; ring
  have hlog_bd : |2 * (Real.log (1 - q) + q)| ≤ 2 * δ * (θ₁ ^ 2 + θ₂ ^ 2) := by
    have hraw := Real.abs_log_sub_add_sum_range_le hq_abs_lt 1
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
      abs_of_nonneg hq_nn] at hraw
    rw [sq] at hraw
    have hq2 : q * q ≤ ((θ₁ ^ 2 + θ₂ ^ 2) / 2) ^ 2 := by
      rw [← sq]; exact pow_le_pow_left₀ hq_nn hq_le_sum 2
    have hstep : q * q / (1 - q) ≤ (4 / 3 : ℝ) * ((θ₁ ^ 2 + θ₂ ^ 2) / 2) ^ 2 := calc
      q * q / (1 - q) ≤ q * q / (3 / 4) := div_le_div_of_nonneg_left (mul_nonneg hq_nn hq_nn)
          (by norm_num) (by linarith)
      _ = (4 / 3 : ℝ) * (q * q) := by ring
      _ ≤ (4 / 3 : ℝ) * ((θ₁ ^ 2 + θ₂ ^ 2) / 2) ^ 2 := by gcongr
    have hsq2 : ((θ₁ ^ 2 + θ₂ ^ 2) / 2) ^ 2 ≤ (δ ^ 2 / 2) * (θ₁ ^ 2 + θ₂ ^ 2) := calc
      ((θ₁ ^ 2 + θ₂ ^ 2) / 2) ^ 2 = ((θ₁ ^ 2 + θ₂ ^ 2) / 4) * (θ₁ ^ 2 + θ₂ ^ 2) := by ring
      _ ≤ ((δ ^ 2 + δ ^ 2) / 4) * (θ₁ ^ 2 + θ₂ ^ 2) := by gcongr
      _ = (δ ^ 2 / 2) * (θ₁ ^ 2 + θ₂ ^ 2) := by ring
    have hδ_sq_le : (4 / 3 : ℝ) * δ ^ 2 ≤ 2 * δ := by nlinarith
    rw [abs_mul, abs_of_pos two_pos, add_comm (Real.log (1 - q)) q]
    calc 2 * |q + Real.log (1 - q)| ≤ 2 * (q * q / (1 - q)) := by linarith
      _ ≤ 2 * ((4 / 3 : ℝ) * ((θ₁ ^ 2 + θ₂ ^ 2) / 2) ^ 2) := by linarith
      _ ≤ 2 * ((4 / 3 : ℝ) * ((δ ^ 2 / 2) * (θ₁ ^ 2 + θ₂ ^ 2))) := by gcongr
      _ = (4 / 3 : ℝ) * δ ^ 2 * (θ₁ ^ 2 + θ₂ ^ 2) := by ring
      _ ≤ 2 * δ * (θ₁ ^ 2 + θ₂ ^ 2) := by gcongr
  have hcos1 := cos_err_bound hδ0 hδ hθ₁ (abs_tiltingPartial22_le hm)
  have hcos2 := cos_err_bound hδ0 hδ hθ₂ (abs_tiltingPartial33_le hm)
  rw [show overloadedEntropyReal m 1 θ₁ θ₂ - overloadedEntropyReal m 1 0 0 -
        ((1 / 2 : ℝ) * tiltingPartial22 m * θ₁ ^ 2 +
          (1 / 2 : ℝ) * tiltingPartial33 m * θ₂ ^ 2) =
        2 * (Real.log (1 - q) + q) +
          (tiltingPartial22 m * ((1 - Real.cos θ₁) - θ₁ ^ 2 / 2) +
            tiltingPartial33 m * ((1 - Real.cos θ₂) - θ₂ ^ 2 / 2)) by rw [hlog_eq]; linarith [h2q]]
  calc |2 * (Real.log (1 - q) + q) +
          (tiltingPartial22 m * ((1 - Real.cos θ₁) - θ₁ ^ 2 / 2) +
            tiltingPartial33 m * ((1 - Real.cos θ₂) - θ₂ ^ 2 / 2))|
      ≤ |2 * (Real.log (1 - q) + q)| +
          (|tiltingPartial22 m * ((1 - Real.cos θ₁) - θ₁ ^ 2 / 2)| +
            |tiltingPartial33 m * ((1 - Real.cos θ₂) - θ₂ ^ 2 / 2)|) :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ 2 * δ * (θ₁ ^ 2 + θ₂ ^ 2) + (δ * θ₁ ^ 2 + δ * θ₂ ^ 2) :=
        add_le_add hlog_bd (add_le_add hcos1 hcos2)
    _ = 3 * δ * (θ₁ ^ 2 + θ₂ ^ 2) := by ring
    _ ≤ 4 * δ * (θ₁ ^ 2 + θ₂ ^ 2) := by gcongr; norm_num

/-- Uniform remainder bound for `overloadedTilting g (m* + u) θ₁ θ₂` on `[-δ, δ]³` for small
`δ > 0` (`main.tex:1506-1513`). -/
theorem overloadedTilting_taylor_bound {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-1) 1)) {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) :
    ∃ δ₀ > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      Icc (mStar - δ₀) (mStar + δ₀) ⊆ Ioo (-1) 1 ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ u θ₁ θ₂, |u| ≤ δ → |θ₁| ≤ δ → |θ₂| ≤ δ →
        |overloadedTilting g (mStar + u) θ₁ θ₂ -
          (tiltingFn g mStar +
            (1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
            (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
            (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
              u ^ (2 * k))| ≤
          C₁ * δ * (θ₁ ^ 2 + θ₂ ^ 2) + C₂ * δ * u ^ (2 * k) := by
  let δ₀ : ℝ := min (1 / 2) (min ((mStar + 1) / 2) ((1 - mStar) / 2))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (by norm_num) (lt_min (by linarith [hmax.2.1.1]) (by linarith [hmax.2.1.2]))
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hsub_Icc : Icc (mStar - δ₀) (mStar + δ₀) ⊆ Ioo (-1) 1 := fun x hx ↦ by
    have h1 : δ₀ ≤ (mStar + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ₀ ≤ (1 - mStar) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hx.1, hmax.2.1.1], by linarith [hx.2, hmax.2.1.2]⟩
  have hab : mStar - δ₀ ≤ mStar + δ₀ := by linarith
  rcases exists_abs_bound_on_Icc hab ((continuousOn_iteratedDeriv_of_contDiffOn (n := 2 * k + 1)
    isOpen_Ioo (contDiffOn_tiltingFn hg)).mono hsub_Icc) with ⟨M₁, _, hM₁⟩
  rcases exists_abs_bound_on_Icc hab
    ((continuousOn_deriv_of_contDiffOn isOpen_Ioo contDiffOn_tiltingPartial22).mono hsub_Icc)
    with ⟨L₂, hL₂_nn, hL₂⟩
  rcases exists_abs_bound_on_Icc hab
    ((continuousOn_deriv_of_contDiffOn isOpen_Ioo contDiffOn_tiltingPartial33).mono hsub_Icc)
    with ⟨L₃, hL₃_nn, hL₃⟩
  let C₁ : ℝ := 4 + (L₂ + L₃) / 2
  let C₂ : ℝ := M₁ / ((2 * k).factorial : ℝ)
  refine ⟨δ₀, hδ₀_pos, C₁, by positivity, C₂, by positivity, hsub_Icc, ?_⟩
  intro δ hδ_pos hδ_le u θ₁ θ₂ hu hθ₁ hθ₂
  have hu_mem : mStar + u ∈ Ioo (-1) 1 :=
    hsub_Icc ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  have hrem_u : |tiltingFn g (mStar + u) - (tiltingFn g mStar +
      (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
        u ^ (2 * k))| ≤ C₂ * δ * u ^ (2 * k) := by
    rw [tiltingFn_taylor_expansion hg hmax hu_mem, add_sub_cancel_left, abs_mul, abs_mul]
    have hint_bd : |∫ t in (0 : ℝ)..1, (1 - t) ^ (2 * k) *
        iteratedDeriv (2 * k + 1) (tiltingFn g) (mStar + t * u)| ≤ M₁ := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₁) fun t ht ↦ ?_).trans_eq
        (by norm_num)
      rw [uIoc_of_le zero_le_one, mem_Ioc] at ht
      have htu : |t * u| ≤ δ₀ := by
        rw [abs_mul, abs_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hu.trans hδ_le)
      have h1t : |(1 - t) ^ (2 * k)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul h1t (hM₁ _ ⟨by linarith [(abs_le.mp htu).1],
        by linarith [(abs_le.mp htu).2]⟩) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hu_pow_even : |u| ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
    have hu_pow_nn : 0 ≤ u ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    calc |1 / ((2 * k).factorial : ℝ)| *
          |∫ t in (0 : ℝ)..1, (1 - t) ^ (2 * k) *
            iteratedDeriv (2 * k + 1) (tiltingFn g) (mStar + t * u)| * |u ^ (2 * k + 1)|
        ≤ (1 / ((2 * k).factorial : ℝ)) * M₁ * (|u| * u ^ (2 * k)) := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((2 * k).factorial : ℝ)),
            abs_pow, pow_succ', hu_pow_even]; gcongr
      _ ≤ (1 / ((2 * k).factorial : ℝ)) * M₁ * (δ * u ^ (2 * k)) := by gcongr
      _ = C₂ * δ * u ^ (2 * k) := by simp only [C₂]; ring
  have hlog_ex := angular_log_excess_bound hu_mem hδ_pos.le (hδ_le.trans hδ₀_half) hθ₁ hθ₂
  have hlip22 := partial_lip_bound contDiffOn_tiltingPartial22 hsub_Icc hmax.2.1 hL₂_nn hL₂ hδ_le hu
  have hlip33 := partial_lip_bound contDiffOn_tiltingPartial33 hsub_Icc hmax.2.1 hL₃_nn hL₃ hδ_le hu
  have hrem_θ :
      |overloadedEntropyReal (mStar + u) 1 θ₁ θ₂ - overloadedEntropyReal (mStar + u) 1 0 0 -
        ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
          (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2)| ≤ C₁ * δ * (θ₁ ^ 2 + θ₂ ^ 2) := by
    have hsq_bd : ∀ {d L θ : ℝ}, |d| ≤ L * δ → 0 ≤ L →
        |(1 / 2 : ℝ) * d * θ ^ 2| ≤ (L / 2) * δ * θ ^ 2 := fun {d L θ} hd _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg θ)]
      calc (1 / 2 : ℝ) * |d| * θ ^ 2 ≤ (1 / 2 : ℝ) * (L * δ) * θ ^ 2 := by gcongr
        _ = (L / 2) * δ * θ ^ 2 := by ring
    have ht4 := hsq_bd hlip22 hL₂_nn (θ := θ₁)
    have ht5 := hsq_bd hlip33 hL₃_nn (θ := θ₂)
    have ha1 : (L₂ / 2) * δ * θ₁ ^ 2 ≤ ((L₂ + L₃) / 2) * δ * θ₁ ^ 2 := by gcongr; linarith
    have hb1 : (L₃ / 2) * δ * θ₂ ^ 2 ≤ ((L₂ + L₃) / 2) * δ * θ₂ ^ 2 := by gcongr; linarith
    rw [show overloadedEntropyReal (mStar + u) 1 θ₁ θ₂ -
        overloadedEntropyReal (mStar + u) 1 0 0 -
        ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
          (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2) =
        (overloadedEntropyReal (mStar + u) 1 θ₁ θ₂ - overloadedEntropyReal (mStar + u) 1 0 0 -
          ((1 / 2 : ℝ) * tiltingPartial22 (mStar + u) * θ₁ ^ 2 +
            (1 / 2 : ℝ) * tiltingPartial33 (mStar + u) * θ₂ ^ 2)) +
        ((1 / 2 : ℝ) * (tiltingPartial22 (mStar + u) - tiltingPartial22 mStar) * θ₁ ^ 2 +
          (1 / 2 : ℝ) * (tiltingPartial33 (mStar + u) - tiltingPartial33 mStar) * θ₂ ^ 2) by ring]
    calc |_| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ 4 * δ * (θ₁ ^ 2 + θ₂ ^ 2) +
            (|(1 / 2 : ℝ) * (tiltingPartial22 (mStar + u) - tiltingPartial22 mStar) * θ₁ ^ 2| +
              |(1 / 2 : ℝ) * (tiltingPartial33 (mStar + u) - tiltingPartial33 mStar) * θ₂ ^ 2|) :=
          add_le_add hlog_ex (abs_add_le _ _)
      _ ≤ 4 * δ * (θ₁ ^ 2 + θ₂ ^ 2) + ((L₂ + L₃) / 2) * δ * (θ₁ ^ 2 + θ₂ ^ 2) := by linarith
      _ = C₁ * δ * (θ₁ ^ 2 + θ₂ ^ 2) := by simp only [C₁]; ring
  rw [show overloadedTilting g (mStar + u) θ₁ θ₂ -
        (tiltingFn g mStar + (1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
          (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
          (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k)) =
      (tiltingFn g (mStar + u) - (tiltingFn g mStar +
        (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k))) +
      (overloadedEntropyReal (mStar + u) 1 θ₁ θ₂ - overloadedEntropyReal (mStar + u) 1 0 0 -
        ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
          (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2)) by
      rw [overloadedTilting_def, ← overloadedTilting_zero_zero g (mStar + u), overloadedTilting_def]
      ring]
  exact (abs_add_le _ _).trans ((add_le_add hrem_u hrem_θ).trans_eq (add_comm _ _))

/-- **Lemma `thm:tilting function taylor polynomial`** (rescaled limit, `main.tex:574-575`). -/
theorem tendsto_rescaled_overloadedTilting {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-1) 1)) {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) (u θ₁ θ₂ : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        (overloadedTilting g (mStar + u / (n : ℝ) ^ ((1 : ℝ) / (2 * k)))
          (θ₁ / Real.sqrt n) (θ₂ / Real.sqrt n) - tiltingFn g mStar))
      atTop
      (𝓝 ((1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
        (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
        (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
          u ^ (2 * k))) := by
  rcases overloadedTilting_taylor_bound hg hmax with ⟨δ₀, hδ₀_pos, C₁, _, C₂, _, _, hbound⟩
  let uN : ℕ → ℝ := fun n ↦ u / (n : ℝ) ^ ((1 : ℝ) / (2 * k))
  let θ₁N : ℕ → ℝ := fun n ↦ θ₁ / Real.sqrt n
  let θ₂N : ℕ → ℝ := fun n ↦ θ₂ / Real.sqrt n
  let δN : ℕ → ℝ := fun n ↦ max |uN n| (max |θ₁N n| (max |θ₂N n| (1 / (n : ℝ))))
  have hk_pos : (0 : ℝ) < (1 : ℝ) / (2 * k) := by have := hmax.1; positivity
  have huN_tendsto : Tendsto uN atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop hk_pos).comp tendsto_natCast_atTop_atTop
    have heq : ∀ᶠ n : ℕ in atTop, uN n = u * (n : ℝ) ^ (-((1 : ℝ) / (2 * k))) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      simp only [uN, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]
    exact Tendsto.congr' (EventuallyEq.symm heq) (by simpa using hpow.const_mul u)
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hδN_tendsto : Tendsto δN atTop (𝓝 0) := by
    have h1 : Tendsto θ₁N atTop (𝓝 0) := by
      simpa [θ₁N, div_eq_mul_inv] using hsqrt_tendsto.const_mul θ₁
    have h2 : Tendsto θ₂N atTop (𝓝 0) := by
      simpa [θ₂N, div_eq_mul_inv] using hsqrt_tendsto.const_mul θ₂
    have h3 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).congr fun n ↦ (one_div _).symm
    simpa [δN] using (huN_tendsto.abs).max ((h1.abs).max ((h2.abs).max h3))
  let L : ℝ := (1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
    (1 / 2 : ℝ) * tiltingPartial33 mStar * θ₂ ^ 2 +
    (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar * u ^ (2 * k)
  let B : ℝ := C₁ * (θ₁ ^ 2 + θ₂ ^ 2) + C₂ * u ^ (2 * k)
  have hev_le : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) * (overloadedTilting g (mStar + uN n) (θ₁N n) (θ₂N n) - tiltingFn g mStar) - L‖ ≤
        δN n * B := by
    filter_upwards [eventually_ge_atTop 1,
      hδN_tendsto.eventually (Iic_mem_nhds hδ₀_pos)] with n hn hnδ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hδ_pos : 0 < δN n := lt_of_lt_of_le (div_pos zero_lt_one hn_pos)
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hb := hbound (δN n) hδ_pos hnδ (uN n) (θ₁N n) (θ₂N n) (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hpow_n : (n : ℝ) * (uN n) ^ (2 * k) = u ^ (2 * k) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hmax.1; omega)
      have hrpow : ((n : ℝ) ^ ((1 : ℝ) / (2 * k))) ^ (2 * k) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          show (1 / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = 1 by push_cast; field_simp [hk_ne],
          Real.rpow_one]
      rw [show uN n = u / (n : ℝ) ^ ((1 : ℝ) / (2 * k)) from rfl, div_pow, hrpow]
      field_simp [hn_pos.ne']
    have hsq1 : (n : ℝ) * (θ₁N n) ^ 2 = θ₁ ^ 2 := by
      rw [show θ₁N n = θ₁ / Real.sqrt n from rfl, div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    have hsq2 : (n : ℝ) * (θ₂N n) ^ 2 = θ₂ ^ 2 := by
      rw [show θ₂N n = θ₂ / Real.sqrt n from rfl, div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    have hL_eq : L = (n : ℝ) * ((1 / 2 : ℝ) * tiltingPartial22 mStar * (θ₁N n) ^ 2 +
        (1 / 2 : ℝ) * tiltingPartial33 mStar * (θ₂N n) ^ 2 +
        (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
          (uN n) ^ (2 * k)) := by simp only [L]; rw [← hsq1, ← hsq2, ← hpow_n]; ring
    rw [Real.norm_eq_abs, hL_eq, ← mul_sub, abs_mul, abs_of_pos hn_pos]
    calc (n : ℝ) * |overloadedTilting g (mStar + uN n) (θ₁N n) (θ₂N n) - tiltingFn g mStar -
            ((1 / 2 : ℝ) * tiltingPartial22 mStar * (θ₁N n) ^ 2 +
              (1 / 2 : ℝ) * tiltingPartial33 mStar * (θ₂N n) ^ 2 +
              (1 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) (tiltingFn g) mStar *
                (uN n) ^ (2 * k))|
        ≤ (n : ℝ) * (C₁ * δN n * ((θ₁N n) ^ 2 + (θ₂N n) ^ 2) + C₂ * δN n * (uN n) ^ (2 * k)) := by
          gcongr; simpa [sub_sub, add_assoc] using hb
      _ = δN n * (C₁ * ((n : ℝ) * (θ₁N n) ^ 2 + (n : ℝ) * (θ₂N n) ^ 2) +
            C₂ * ((n : ℝ) * (uN n) ^ (2 * k))) := by ring
      _ = δN n * B := by rw [hsq1, hsq2, hpow_n]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) hev_le (by simpa using hδN_tendsto.mul_const B))

private lemma tiltingFn_zero_eq_log {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    tiltingFn (fun _ : ℝ ↦ (0 : ℝ)) m = 1 + Real.log (1 + Real.sqrt (1 - m ^ 2)) := by
  have hm1 : 0 ≤ (1 + m) / 2 := by linarith [hm.1]
  have hm2 : 0 ≤ (1 - m) / 2 := by linarith [hm.2]
  have hmul : Real.sqrt ((1 + m) / 2) * Real.sqrt ((1 - m) / 2) = Real.sqrt (1 - m ^ 2) / 2 := by
    rw [← Real.sqrt_mul hm1, show ((1 + m) / 2) * ((1 - m) / 2) = (1 - m ^ 2) / 4 by ring,
      Real.sqrt_div (by nlinarith [hm.1, hm.2]),
      show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) =
        2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [tiltingFn_def, add_sq, mul_assoc 2, Real.sq_sqrt hm1, Real.sq_sqrt hm2, hmul]; ring

private lemma zero_mem_globalMaxima_zero : (0 : ℝ) ∈ globalMaxima (fun _ : ℝ ↦ (0 : ℝ)) := by
  rw [mem_globalMaxima_iff]; refine ⟨by norm_num, fun x hx ↦ ?_⟩
  rw [tiltingFn_zero_eq_log hx, tiltingFn_zero_eq_log (by norm_num)]
  have hle : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - x ^ 2 ≤ 1 by nlinarith [sq_nonneg x])
  linarith [Real.log_le_log (by positivity) (show 1 + Real.sqrt (1 - x ^ 2) ≤
    1 + Real.sqrt (1 - (0 : ℝ) ^ 2) by norm_num; linarith)]

private lemma deriv_tiltingFn_zero_eq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (tiltingFn (fun _ : ℝ ↦ (0 : ℝ)))
      (-x / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hr : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + Real.sqrt (1 - y ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    convert (hsub.sqrt hpos.ne').const_add 1 using 1; field_simp [hr.ne']; ring
  have hlog : HasDerivAt (fun y : ℝ ↦ 1 + Real.log (1 + Real.sqrt (1 - y ^ 2)))
      (-x / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))) x := by
    convert (h1.log (by positivity)).const_add 1 using 1
    field_simp [hr.ne', (by positivity : 1 + Real.sqrt (1 - x ^ 2) ≠ 0)]
  exact hlog.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx)
    fun _ hy ↦ tiltingFn_zero_eq_log (Ioo_subset_Icc_self hy))

private lemma isMaxOfType_zero_zero_one : IsMaxOfType (fun _ : ℝ ↦ (0 : ℝ)) 0 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hd1 : deriv (tiltingFn (fun _ : ℝ ↦ (0 : ℝ))) 0 = 0 := by
    rw [(deriv_tiltingFn_zero_eq h0).deriv]; simp
  have hd2 : iteratedDeriv 2 (tiltingFn (fun _ : ℝ ↦ (0 : ℝ))) 0 = -(1 / 2 : ℝ) := by
    have hev : deriv (tiltingFn (fun _ : ℝ ↦ (0 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
        fun x ↦ -x / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2))) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds h0) fun _ hx ↦ (deriv_tiltingFn_zero_eq hx).deriv
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - 2 * (0 : ℝ) ^ (2 - 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow 2 0)
    have hsq := hsub.sqrt (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      show (fun x : ℝ ↦ -x / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))) =
        (-id) / ((fun x ↦ Real.sqrt (1 - x ^ 2)) * (fun x ↦ 1 + Real.sqrt (1 - x ^ 2))) from rfl,
      (((hasDerivAt_id (0 : ℝ)).neg).div
        (hsq.mul (hsq.const_add 1)).differentiableAt.hasDerivAt (by norm_num)).deriv]; norm_num
  refine ⟨le_rfl, h0, by simp only [Nat.mul_one, hd2]; norm_num, fun j hj1 hj2 ↦ ?_⟩
  have hj_eq : j = 1 := by omega
  subst hj_eq; simpa [iteratedDeriv_one] using hd1

/-- Literal counterexample to the extraneous minus sign on `- ∂_3^2 [ψ^g](m*, 0, 0)` at
`main.tex:630`: for `g = 0`, `m* = 0` is a global maximizer of type `k = 1`, yet
`- ∂_3^2 [ψ^g](0, 0, 0) = 1 ≠ -1 = tiltingPartial33 0`. -/
theorem tiltingPartial33_literal_630_false :
    (0 : ℝ) ∈ globalMaxima (fun _ : ℝ ↦ (0 : ℝ)) ∧
      IsMaxOfType (fun _ : ℝ ↦ (0 : ℝ)) 0 1 ∧
      -(iteratedDeriv 2 (fun θ₂ ↦ overloadedTilting (fun _ : ℝ ↦ (0 : ℝ)) 0 0 θ₂) 0) = 1 ∧
      tiltingPartial33 0 = -1 ∧
      -(iteratedDeriv 2 (fun θ₂ ↦ overloadedTilting (fun _ : ℝ ↦ (0 : ℝ)) 0 0 θ₂) 0) ≠
        tiltingPartial33 0 := by
  have h33 : tiltingPartial33 0 = -1 := by
    rw [tiltingPartial33_def, show Real.sqrt ((1 + (0 : ℝ)) / 2) =
      Real.sqrt ((1 - (0 : ℝ)) / 2) by norm_num]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (1 - 0) / 2)).ne']; ring
  have hid := iteratedDeriv_two_overloadedTilting_theta2 (fun _ : ℝ ↦ (0 : ℝ))
    (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
  exact ⟨zero_mem_globalMaxima_zero, isMaxOfType_zero_zero_one,
    by rw [hid, h33]; norm_num, h33, by rw [hid, h33]; norm_num⟩

/-- Literal `main.tex:565-566` Taylor expansion RHS at `k = 1` and `θ₂ = 0`, where the filter
`α₁ ∉ {2, 3}` drops the `(2, 1, 0)` remainder term while `R_{(2k+1, 0, 0)}` supplies
`(3, 0, 0)`. -/
noncomputable def literalTiltingTaylorRHS566 (g : ℝ → ℝ) (mStar m θ₁ : ℝ) : ℝ :=
  tiltingFn g mStar + (1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
    (1 / 2 : ℝ) * iteratedDeriv 2 (tiltingFn g) mStar * m ^ 2 +
    ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
      iteratedDeriv 3 (fun θ ↦ overloadedTilting g (mStar + t * m) θ 0) (t * θ₁)) * θ₁ ^ 3 +
    ((3 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * deriv (fun x ↦
      iteratedDeriv 2 (fun θ ↦ overloadedTilting g x θ 0) (t * θ₁)) (mStar + t * m)) *
      (m * θ₁ ^ 2) +
    ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
      iteratedDeriv 3 (fun x ↦ overloadedTilting g x (t * θ₁) 0) (mStar + t * m)) * m ^ 3

/-- Definitional expansion of `literalTiltingTaylorRHS566`. -/
theorem literalTiltingTaylorRHS566_def (g : ℝ → ℝ) (mStar m θ₁ : ℝ) :
    literalTiltingTaylorRHS566 g mStar m θ₁ = tiltingFn g mStar +
      (1 / 2 : ℝ) * tiltingPartial22 mStar * θ₁ ^ 2 +
      (1 / 2 : ℝ) * iteratedDeriv 2 (tiltingFn g) mStar * m ^ 2 +
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * iteratedDeriv 3
        (fun θ ↦ overloadedTilting g (mStar + t * m) θ 0) (t * θ₁)) * θ₁ ^ 3 +
      ((3 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * deriv (fun x ↦ iteratedDeriv 2
        (fun θ ↦ overloadedTilting g x θ 0) (t * θ₁)) (mStar + t * m)) * (m * θ₁ ^ 2) +
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * iteratedDeriv 3
        (fun x ↦ overloadedTilting g x (t * θ₁) 0) (mStar + t * m)) * m ^ 3 := by rfl

private noncomputable def partialFst2 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun u ↦ F (u, p.2)) p.1

private noncomputable def partialSnd2 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun v ↦ F (p.1, v)) p.2

private lemma partialFst2_eq_fderiv {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) : EqOn (partialFst2 F) (fun p ↦ fderiv ℝ F p (1, 0)) U :=
  fun p hp ↦ ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    |>.hasFDerivAt.comp_hasDerivAt p.1 (hasFDerivAt_prodMk_left p.1 p.2).hasDerivAt).deriv

private lemma partialSnd2_eq_fderiv {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) : EqOn (partialSnd2 F) (fun p ↦ fderiv ℝ F p (0, 1)) U :=
  fun p hp ↦ ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    |>.hasFDerivAt.comp_hasDerivAt p.2 (hasFDerivAt_prodMk_right p.1 p.2).hasDerivAt).deriv

private lemma contDiffOn_partialFst2 {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (partialFst2 F) U :=
  ((hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).congr
    (partialFst2_eq_fderiv hU hF)

private lemma contDiffOn_partialSnd2 {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (partialSnd2 F) U :=
  ((hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).congr
    (partialSnd2_eq_fderiv hU hF)

private lemma partialSnd2_partialFst2_eq {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialSnd2 (partialFst2 F) p = partialFst2 (partialSnd2 F) p := by
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_of_isOpen hU (m := (1 : ℕ∞)) (by simp)).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp)
  have hev1 : (fun v ↦ partialFst2 F (p.1, v)) =ᶠ[𝓝 p.2] fun v ↦ fderiv ℝ F (p.1, v) (1, 0) :=
    Filter.Eventually.mono ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hp)) fun _ hv ↦ partialFst2_eq_fderiv hU hF hv
  have hev2 : (fun u ↦ partialSnd2 F (u, p.2)) =ᶠ[𝓝 p.1] fun u ↦ fderiv ℝ F (u, p.2) (0, 1) :=
    Filter.Eventually.mono ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hp)) fun _ hu ↦ partialSnd2_eq_fderiv hU hF hu
  rw [show partialSnd2 (partialFst2 F) p = fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) by
      rw [partialSnd2, hev1.deriv_eq]
      exact (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p hF'_diff.hasFDerivAt
        ).comp_hasDerivAt p.2 (hasFDerivAt_prodMk_right p.1 p.2).hasDerivAt).deriv,
    show partialFst2 (partialSnd2 F) p = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) by
      rw [partialFst2, hev2.deriv_eq]
      exact (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp p hF'_diff.hasFDerivAt
        ).comp_hasDerivAt p.1 (hasFDerivAt_prodMk_left p.1 p.2).hasDerivAt).deriv,
    ((hF.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)).eq]

private lemma hasDerivAt_comp_ray {K : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : ContDiffOn ℝ ∞ K U) {m θ₁ t : ℝ} (ht : (t * m, t * θ₁) ∈ U) :
    HasDerivAt (fun s ↦ K (s * m, s * θ₁))
      (m * partialFst2 K (t * m, t * θ₁) + θ₁ * partialSnd2 K (t * m, t * θ₁)) t := by
  have hdiff := ((hK.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
  have hray : HasDerivAt (fun s : ℝ ↦ (s * m, s * θ₁)) (m, θ₁) t := by
    simpa using (((hasDerivAt_id t).mul_const m).hasFDerivAt.prodMk
      ((hasDerivAt_id t).mul_const θ₁).hasFDerivAt).hasDerivAt
  refine (hdiff.comp_hasDerivAt t hray).congr_deriv ?_
  rw [partialFst2_eq_fderiv hU hK ht, partialSnd2_eq_fderiv hU hK ht,
    show (m, θ₁) = m • ((1 : ℝ), (0 : ℝ)) + θ₁ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma deriv_theta_overloadedTilting_zero {g : ℝ → ℝ} {x θ : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    deriv (fun θ' ↦ overloadedTilting g x θ' 0) θ =
      -(2 * Real.sin θ) / (Real.sqrt (1 - x) / Real.sqrt (1 + x) + Real.cos θ) := by
  let a := Real.sqrt ((1 + x) / 2); let b := Real.sqrt ((1 - x) / 2)
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
  have hpos : 0 < a * Real.cos θ + b := add_pos_of_nonneg_of_pos
    (mul_nonneg (Real.sqrt_pos.mpr (one_add_div_two_pos hx)).le hcos)
    (Real.sqrt_pos.mpr (one_sub_div_two_pos hx))
  have hev : (fun θ' ↦ overloadedTilting g x θ' 0) =ᶠ[𝓝 θ]
      fun θ' ↦ g x + 1 + 2 * Real.log (a * Real.cos θ' + b) :=
    Filter.Eventually.mono (((continuous_const.mul Real.continuous_cos).add
      continuous_const).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)) fun θ' _ ↦ by
      simp only [overloadedTilting_def, overloadedEntropyReal_def, angularAmplitude_def,
        Real.cos_zero, mul_one, a, b, Real.log_pow, Nat.cast_ofNat]; ring
  have h1 : HasDerivAt (fun θ' ↦ a * Real.cos θ' + b) (-a * Real.sin θ) θ := by
    convert ((Real.hasDerivAt_cos θ).const_mul a).add_const b using 1; ring
  have hd : HasDerivAt (fun θ' ↦ g x + 1 + 2 * Real.log (a * Real.cos θ' + b))
      (-(2 * a * Real.sin θ) / (a * Real.cos θ + b)) θ := by
    convert ((h1.log hpos.ne').const_mul 2).const_add (g x + 1) using 1; ring
  rw [hev.deriv_eq, hd.deriv,
    show a = Real.sqrt (1 + x) / Real.sqrt 2 from Real.sqrt_div (by linarith [hx.1]) 2,
    show b = Real.sqrt (1 - x) / Real.sqrt 2 from Real.sqrt_div (by linarith [hx.2]) 2]
  have hs1p : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith [hx.1])
  field_simp [hs1p.ne', (Real.sqrt_pos.mpr two_pos).ne', (add_pos_of_pos_of_nonneg
    (div_pos (Real.sqrt_pos.mpr (by linarith [hx.2])) hs1p) hcos).ne']; ring

private lemma overloadedTilting_zero_eq_literal566_add_rem210 {m θ₁ : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) (hθ₁ : |θ₁| < Real.pi / 2) :
    let g : ℝ → ℝ := fun _ ↦ 0
    overloadedTilting g m θ₁ 0 = literalTiltingTaylorRHS566 g 0 m θ₁ +
        (3 / 2 : ℝ) * m ^ 2 * θ₁ * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
          iteratedDeriv 2 (fun x ↦ deriv (fun θ ↦ overloadedTilting g x θ 0) (t * θ₁)) (t * m) ∧
      ContinuousOn (fun t ↦ (1 - t) ^ 2 * iteratedDeriv 2
        (fun x ↦ deriv (fun θ ↦ overloadedTilting g x θ 0) (t * θ₁)) (t * m)) (Icc (0 : ℝ) 1) := by
  intro g
  let U : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ 0 < angularAmplitude p.1 1 p.2 0}
  have hU : IsOpen U := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ angularAmplitude p.1 1 p.2 0) := by
      simp only [angularAmplitude_def, Real.cos_zero, mul_one]
      exact ((((continuous_const.add continuous_fst).div_const 2).sqrt).mul
        (Real.continuous_cos.comp continuous_snd)).add
        (((continuous_const.sub continuous_fst).div_const 2).sqrt)
    exact (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioi.preimage hcont)
  let F : ℝ × ℝ → ℝ := fun p ↦ overloadedTilting g p.1 p.2 0
  have hF : ContDiffOn ℝ ∞ F U := by
    rw [show F = fun p ↦ 1 + Real.log ((Real.sqrt ((1 + p.1) / 2) * Real.cos p.2 +
        Real.sqrt ((1 - p.1) / 2) * Real.cos 0) ^ 2) by
      ext p; simp [F, g, overloadedTilting_def, overloadedEntropyReal_def, angularAmplitude_def]]
    have hamp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sqrt ((1 + p.1) / 2) * Real.cos p.2 +
        Real.sqrt ((1 - p.1) / 2) * Real.cos 0) U :=
      ((((contDiffOn_const.add contDiffOn_fst).div_const 2).sqrt fun (p : ℝ × ℝ) (hp : p ∈ U) ↦
          (one_add_div_two_pos hp.1).ne').mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn).add
        ((((contDiffOn_const.sub contDiffOn_fst).div_const 2).sqrt fun (p : ℝ × ℝ) (hp : p ∈ U) ↦
          (one_sub_div_two_pos hp.1).ne').mul contDiffOn_const)
    exact contDiffOn_const.add ((hamp.pow 2).log fun (p : ℝ × ℝ) (hp : p ∈ U) ↦
      pow_ne_zero 2 (by simpa [angularAmplitude_def] using hp.2.ne'))
  let γ : ℝ → ℝ × ℝ := fun t ↦ (t * m, t * θ₁)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hγ_mem : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one, mem_Icc] at ht
    have hx : t * m ∈ Ioo (-1 : ℝ) 1 := by
      simpa [smul_eq_mul] using convex_Ioo (-1 : ℝ) 1 h0 hm (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hth : |t * θ₁| < Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hθ₁
    exact ⟨hx, angularAmplitude_one_pos hx hth (by simp [Real.pi_pos])⟩
  have hγ_cont : Continuous γ :=
    (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)
  have hV_open : IsOpen (γ ⁻¹' U) := hU.preimage hγ_cont
  have hF1 := contDiffOn_partialFst2 hU hF; have hF2 := contDiffOn_partialSnd2 hU hF
  have hF11 := contDiffOn_partialFst2 hU hF1; have hF21 := contDiffOn_partialFst2 hU hF2
  have hF22 := contDiffOn_partialSnd2 hU hF2
  let G : ℝ → ℝ := fun t ↦ F (γ t)
  let G₁ : ℝ → ℝ := fun t ↦ m * partialFst2 F (γ t) + θ₁ * partialSnd2 F (γ t)
  let G₂ : ℝ → ℝ := fun t ↦ m ^ 2 * partialFst2 (partialFst2 F) (γ t) +
    2 * m * θ₁ * partialFst2 (partialSnd2 F) (γ t) + θ₁ ^ 2 * partialSnd2 (partialSnd2 F) (γ t)
  let T300 : ℝ → ℝ := fun t ↦ partialFst2 (partialFst2 (partialFst2 F)) (γ t)
  let T210 : ℝ → ℝ := fun t ↦ partialFst2 (partialFst2 (partialSnd2 F)) (γ t)
  let T120 : ℝ → ℝ := fun t ↦ partialFst2 (partialSnd2 (partialSnd2 F)) (γ t)
  let T030 : ℝ → ℝ := fun t ↦ partialSnd2 (partialSnd2 (partialSnd2 F)) (γ t)
  let G₃ : ℝ → ℝ := fun t ↦
    m ^ 3 * T300 t + 3 * m ^ 2 * θ₁ * T210 t + 3 * m * θ₁ ^ 2 * T120 t + θ₁ ^ 3 * T030 t
  have hG_deriv : ∀ t ∈ γ ⁻¹' U, HasDerivAt G (G₁ t) t := fun t ht ↦ hasDerivAt_comp_ray hU hF ht
  have hG1_deriv : ∀ t ∈ γ ⁻¹' U, HasDerivAt G₁ (G₂ t) t := fun t ht ↦ by
    refine (((hasDerivAt_comp_ray hU hF1 ht).const_mul m).add
      ((hasDerivAt_comp_ray hU hF2 ht).const_mul θ₁)).congr_deriv ?_
    dsimp only [G₂, γ]; rw [partialSnd2_partialFst2_eq hU hF ht]; ring
  have hG2_deriv : ∀ t ∈ γ ⁻¹' U, HasDerivAt G₂ (G₃ t) t := fun t ht ↦ by
    have hev : (fun u ↦ partialSnd2 (partialFst2 F) (u, (γ t).2)) =ᶠ[𝓝 (γ t).1]
        fun u ↦ partialFst2 (partialSnd2 F) (u, (γ t).2) :=
      Filter.Eventually.mono ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hU.mem_nhds ht)) fun _ hu ↦ partialSnd2_partialFst2_eq hU hF hu
    have hs1 : partialSnd2 (partialFst2 (partialFst2 F)) (γ t) = T210 t :=
      (partialSnd2_partialFst2_eq hU hF1 ht).trans hev.deriv_eq
    refine ((((hasDerivAt_comp_ray hU hF11 ht).const_mul (m ^ 2)).add
      ((hasDerivAt_comp_ray hU hF21 ht).const_mul (2 * m * θ₁))).add
      ((hasDerivAt_comp_ray hU hF22 ht).const_mul (θ₁ ^ 2))).congr_deriv ?_
    dsimp only [G₃, T300, T210, T120, T030, γ] at hs1 ⊢
    rw [hs1, partialSnd2_partialFst2_eq hU hF2 ht]; ring
  have hG_cd : ContDiffOn ℝ ∞ G (γ ⁻¹' U) :=
    hF.comp ((contDiff_id.mul contDiff_const).prodMk (contDiff_id.mul contDiff_const)).contDiffOn
      fun _ ht ↦ ht
  have htay := taylor_integral_remainder ((hG_cd.mono hγ_mem).of_le
    (WithTop.coe_le_coe.mpr le_top) : ContDiffOn ℝ ((2 + 1 : ℕ) : ℕ∞ω) _ _) (x₀ := 0) (x := 1)
  have hunique : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have hG_at : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ G t :=
    fun t ht ↦ hG_cd.contDiffAt (hV_open.mem_nhds (hγ_mem t ht))
  have h0V : (0 : ℝ) ∈ γ ⁻¹' U := hγ_mem 0 left_mem_uIcc
  have h0Icc : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hG1_eq : deriv G 0 = 0 := by
    rw [(hG_deriv 0 h0V).deriv]; dsimp only [G₁, γ]; simp only [zero_mul]
    rw [show partialFst2 F (0, 0) = 0 by
      rw [partialFst2, show (fun u ↦ F (u, 0)) = tiltingFn g by ext u; simp [F]]
      exact (deriv_tiltingFn_zero_eq h0).deriv.trans (by simp), show partialSnd2 F (0, 0) = 0 by
      dsimp only [partialSnd2, F]; rw [deriv_theta_overloadedTilting_zero h0 h0Icc]; simp]; ring
  have hG2_eq : iteratedDeriv 2 G 0 =
      m ^ 2 * iteratedDeriv 2 (tiltingFn g) 0 + θ₁ ^ 2 * tiltingPartial22 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq
      (Filter.Eventually.mono (hV_open.mem_nhds h0V) fun s hs ↦ (hG_deriv s hs).deriv),
      (hG1_deriv 0 h0V).deriv]
    dsimp only [G₂, γ]; simp only [zero_mul]
    rw [show partialFst2 (partialFst2 F) (0, 0) = iteratedDeriv 2 (tiltingFn g) 0 by
      have hfn : (fun u ↦ partialFst2 F (u, 0)) = deriv (tiltingFn g) := by
        ext u; change deriv (fun w ↦ overloadedTilting g w 0 0) u = _; simp
      change deriv (fun u ↦ partialFst2 F (u, 0)) 0 = _
      rw [hfn, iteratedDeriv_succ, iteratedDeriv_one],
      show partialFst2 (partialSnd2 F) (0, 0) = 0 by
      dsimp only [partialFst2]
      rw [Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds h0) fun u hu ↦
        by dsimp only [partialSnd2, F]; rw [deriv_theta_overloadedTilting_zero hu h0Icc]; simp :
        (fun u ↦ partialSnd2 F (u, 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0)]; simp,
      show partialSnd2 (partialSnd2 F) (0, 0) = tiltingPartial22 0 by
      simpa [partialSnd2, F, iteratedDeriv_succ, iteratedDeriv_one] using
        iteratedDeriv_two_overloadedTilting_theta1 g h0]; ring
  have hpoly : taylorWithinEval G 2 (uIcc (0 : ℝ) 1) 0 1 = tiltingFn g 0 +
      (1 / 2 : ℝ) * tiltingPartial22 0 * θ₁ ^ 2 +
      (1 / 2 : ℝ) * iteratedDeriv 2 (tiltingFn g) 0 * m ^ 2 := by
    have hw : ∀ k : ℕ, iteratedDerivWithin k G (uIcc (0 : ℝ) 1) 0 = iteratedDeriv k G 0 := fun k ↦
      iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt hunique left_mem_uIcc
        ((hG_at 0 left_mem_uIcc).of_le (WithTop.coe_le_coe.mpr le_top))
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hw 0, hw 1, hw 2, iteratedDeriv_zero, iteratedDeriv_one,
      hG1_eq, hG2_eq, show G 0 = tiltingFn g 0 by simp [G, F, γ]]; norm_num; ring
  have hG3_eq : ∀ t ∈ γ ⁻¹' U, iteratedDeriv 3 G t = G₃ t := fun t ht ↦ by
    have hev2 : iteratedDeriv 2 G =ᶠ[𝓝 t] G₂ := by
      filter_upwards [hV_open.mem_nhds ht] with s hs
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq
        (Filter.Eventually.mono (hV_open.mem_nhds hs) fun r hr ↦ (hG_deriv r hr).deriv),
        (hG1_deriv s hs).deriv]
    rw [iteratedDeriv_succ, hev2.deriv_eq, (hG2_deriv t ht).deriv]
  have h_ii : ∀ {K : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ K U →
      IntervalIntegrable (fun t ↦ (1 - t) ^ 2 * K (γ t)) volume 0 1 := fun {K} hK ↦
    (((continuousOn_const.sub continuousOn_id).pow 2).mul
      (hK.continuousOn.comp hγ_cont.continuousOn hγ_mem)).intervalIntegrable
  have hint_eq : (∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / ((2 : ℕ).factorial : ℝ)) •
        iteratedDerivWithin 3 G (uIcc (0 : ℝ) 1) t) =
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * T030 t) * θ₁ ^ 3 +
        ((3 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * T120 t) * (m * θ₁ ^ 2) +
        ((3 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * T210 t) * (m ^ 2 * θ₁) +
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * T300 t) * m ^ 3 := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ by
      dsimp only; rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv_of_contDiffAt hunique ht
        ((hG_at t ht).of_le (WithTop.coe_le_coe.mpr le_top)), hG3_eq t (hγ_mem t ht)]
      simp only [G₃, Nat.factorial_two, Nat.cast_ofNat]; ring :
      EqOn _ (fun t ↦ ((1 / 2 : ℝ) * m ^ 3) * ((1 - t) ^ 2 * T300 t) +
        ((3 / 2 : ℝ) * (m ^ 2 * θ₁)) * ((1 - t) ^ 2 * T210 t) +
        ((3 / 2 : ℝ) * (m * θ₁ ^ 2)) * ((1 - t) ^ 2 * T120 t) +
        ((1 / 2 : ℝ) * θ₁ ^ 3) * ((1 - t) ^ 2 * T030 t)) (uIcc (0 : ℝ) 1))]
    have hi300 := (h_ii (contDiffOn_partialFst2 hU hF11)).const_mul ((1 / 2 : ℝ) * m ^ 3)
    have hi210 := (h_ii (contDiffOn_partialFst2 hU hF21)).const_mul ((3 / 2 : ℝ) * (m ^ 2 * θ₁))
    have hi120 := (h_ii (contDiffOn_partialFst2 hU hF22)).const_mul ((3 / 2 : ℝ) * (m * θ₁ ^ 2))
    have hi030 := (h_ii (contDiffOn_partialSnd2 hU hF22)).const_mul ((1 / 2 : ℝ) * θ₁ ^ 3)
    rw [intervalIntegral.integral_add ((hi300.add hi210).add hi120) hi030,
      intervalIntegral.integral_add (hi300.add hi210) hi120,
      intervalIntegral.integral_add hi300 hi210]
    simp only [intervalIntegral.integral_const_mul]; ring
  have hT210 : ∀ t, T210 t =
      iteratedDeriv 2 (fun x ↦ deriv (fun θ ↦ overloadedTilting g x θ 0) (t * θ₁)) (t * m) :=
    fun t ↦ by simp [T210, partialFst2, partialSnd2, F, γ, iteratedDeriv_succ]
  refine ⟨?_, ?_⟩
  · simp only [show ∀ t, T030 t = iteratedDeriv 3 (fun θ ↦ overloadedTilting g (t * m) θ 0) (t * θ₁)
        by intro t; simp [T030, partialSnd2, F, γ, iteratedDeriv_succ],
      show ∀ t, T120 t = deriv (fun x ↦ iteratedDeriv 2 (fun θ ↦ overloadedTilting g x θ 0)
        (t * θ₁)) (t * m) by intro t; simp [T120, partialFst2, partialSnd2, F, γ,
          iteratedDeriv_succ],
      hT210, show ∀ t, T300 t = iteratedDeriv 3 (fun x ↦ overloadedTilting g x (t * θ₁) 0) (t * m)
        by intro t; simp [T300, partialFst2, F, γ, iteratedDeriv_succ]] at hint_eq
    rw [hpoly, hint_eq, show G 1 = overloadedTilting g m θ₁ 0 by simp [G, F, γ]] at htay
    rw [literalTiltingTaylorRHS566_def]; simp only [zero_add] at *; linarith
  · exact (((continuousOn_const.sub continuousOn_id).pow 2).mul
      ((contDiffOn_partialFst2 hU hF21).continuousOn.comp hγ_cont.continuousOn
        fun t ht ↦ hγ_mem t (by simpa [uIcc_of_le zero_le_one] using ht))).congr
      fun t _ ↦ congr_arg _ (hT210 t).symm

private lemma mixed_partial_overloadedTilting_zero_eq {x θ : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    iteratedDeriv 2 (fun u ↦ deriv (fun θ' ↦ overloadedTilting (fun _ : ℝ ↦ (0 : ℝ)) u θ' 0) θ)
      x = 2 * (-(1 - x) * (1 + 2 * x) + (1 - 2 * x) * Real.sqrt (1 - x ^ 2) * Real.cos θ) *
        Real.sin θ / ((1 - x) ^ 2 * (1 + x) ^ ((3 : ℝ) / 2) *
          (Real.sqrt (1 - x) + Real.sqrt (1 + x) * Real.cos θ) ^ 3) := by
  have hθ' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  let r : ℝ → ℝ := fun u ↦ Real.sqrt (1 - u) / Real.sqrt (1 + u)
  let r' : ℝ → ℝ := fun u ↦ -1 / (Real.sqrt (1 - u) * Real.sqrt (1 + u) ^ 3)
  let r'' : ℝ → ℝ := fun u ↦ (1 - 2 * u) / (Real.sqrt (1 - u) ^ 3 * Real.sqrt (1 + u) ^ 5)
  have hdr : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun w ↦ Real.sqrt (1 - w)) (-1 / (2 * Real.sqrt (1 - u))) u ∧
        HasDerivAt (fun w ↦ Real.sqrt (1 + w)) (1 / (2 * Real.sqrt (1 + u))) u := fun u hu ↦ by
    have d1 : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) u := by
      rw [show (fun w : ℝ ↦ 1 - w) = (fun _ ↦ 1) - id from rfl]
      simpa using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    have d2 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 u := by
      rw [show (fun w : ℝ ↦ 1 + w) = (fun _ ↦ 1) + id from rfl]
      simpa using (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
    exact ⟨d1.sqrt (by linarith [hu.2]), d2.sqrt (by linarith [hu.1])⟩
  have hr_deriv : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt r (r' u) u := fun u hu ↦ by
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have hs1 := (Real.sqrt_pos.mpr h1u).ne'
    have hs2 := (Real.sqrt_pos.mpr h1pu).ne'
    convert (hdr u hu).1.div (hdr u hu).2 hs2 using 1
    dsimp only [r']; field_simp [hs1, hs2]; rw [Real.sq_sqrt h1u.le, Real.sq_sqrt h1pu.le]; ring
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have hs1 : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
  have hs2 : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr h1px
  have hr''_deriv : HasDerivAt r' (r'' x) x := by
    convert ((hasDerivAt_const x (-1 : ℝ)).div ((hdr x hx).1.mul ((hdr x hx).2.pow 3))
      (mul_pos hs1 (pow_pos hs2 3)).ne') using 1
    dsimp only [Pi.mul_apply, Pi.pow_apply, r'']; field_simp [hs1.ne', hs2.ne']
    rw [show Real.sqrt (1 + x) ^ 4 = (1 + x) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt h1px.le],
      Real.sq_sqrt h1x.le, Real.sq_sqrt h1px.le]; ring
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ'
  have hr_pos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < r u + Real.cos θ := fun u hu ↦
    add_pos_of_pos_of_nonneg (div_pos (Real.sqrt_pos.mpr (by linarith [hu.2]))
      (Real.sqrt_pos.mpr (by linarith [hu.1]))) hcos
  have hev1 : deriv (fun u ↦ deriv (fun θ' ↦ overloadedTilting (fun _ : ℝ ↦ (0 : ℝ)) u θ' 0) θ)
      =ᶠ[𝓝 x] fun u ↦ 2 * Real.sin θ * r' u / (r u + Real.cos θ) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    rw [Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hu) fun w hw ↦
      deriv_theta_overloadedTilting_zero hw hθ' :
      (fun w ↦ deriv (fun θ' ↦ overloadedTilting (fun _ : ℝ ↦ (0 : ℝ)) w θ' 0) θ)
        =ᶠ[𝓝 u] fun w ↦ -(2 * Real.sin θ) / (r w + Real.cos θ))]
    have hd1 : HasDerivAt (fun w ↦ -(2 * Real.sin θ) / (r w + Real.cos θ))
        (2 * Real.sin θ * r' u / (r u + Real.cos θ) ^ 2) u := by
      convert (hasDerivAt_const u (-(2 * Real.sin θ))).div
        ((hr_deriv u hu).add_const (Real.cos θ)) (hr_pos u hu).ne' using 1; ring
    exact hd1.deriv
  have hden_x : HasDerivAt (fun w ↦ (r w + Real.cos θ) ^ 2) (2 * (r x + Real.cos θ) * r' x) x := by
    convert ((hr_deriv x hx).add_const (Real.cos θ)).pow 2 using 1; ring
  have hd2 := (hr''_deriv.const_mul (2 * Real.sin θ)).div hden_x (pow_ne_zero 2 (hr_pos x hx).ne')
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq,
    show (fun u ↦ 2 * Real.sin θ * r' u / (r u + Real.cos θ) ^ 2) =
      (fun w ↦ 2 * Real.sin θ * r' w) / (fun w ↦ (r w + Real.cos θ) ^ 2) from rfl, hd2.deriv,
    show Real.sqrt (1 - x ^ 2) = Real.sqrt (1 - x) * Real.sqrt (1 + x) by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.sqrt_mul h1x.le],
    show (1 + x) ^ ((3 : ℝ) / 2) = Real.sqrt (1 + x) ^ 3 by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1px.le]; norm_num]
  simp only [r, r', r'']
  field_simp [hs1.ne', hs2.ne', h1x.ne', (hr_pos x hx).ne',
    (add_pos_of_pos_of_nonneg hs1 (mul_nonneg hs2.le hcos)).ne']
  ring_nf; simp only [show Real.sqrt (1 - x) ^ 3 = (1 - x) * Real.sqrt (1 - x) by
      rw [pow_succ, Real.sq_sqrt h1x.le],
    show Real.sqrt (1 - x) ^ 4 = (1 - x) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt h1x.le]]; ring

private lemma mixed_partial_overloadedTilting_zero_neg {x θ : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 2 : ℝ)) (hθ : θ ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    iteratedDeriv 2 (fun u ↦ deriv (fun θ' ↦ overloadedTilting (fun _ : ℝ ↦ (0 : ℝ)) u θ' 0) θ)
      x < 0 := by
  rw [mixed_partial_overloadedTilting_zero_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨hθ.1.le, hθ.2⟩]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsq_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - x ^ 2 ≤ 1 by nlinarith [sq_nonneg x])
  have h1 : (1 - 2 * x) * Real.sqrt (1 - x ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsq_le (by linarith [hx.2])).trans (by linarith [hx.1])
  have hcos_lt : Real.cos θ < 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, hsin]
  have hprod_lt : (1 - 2 * x) * Real.sqrt (1 - x ^ 2) * Real.cos θ < 1 :=
    (mul_le_mul_of_nonneg_right h1 hcos_nn).trans_lt (by simp [hcos_lt])
  have hpoly_ge : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith [hx.1, hx.2]
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h3 : 0 < Real.sqrt (1 - x) + Real.sqrt (1 + x) * Real.cos θ :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr h1x) (mul_nonneg (Real.sqrt_nonneg _) hcos_nn)
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (by linarith)) hsin) (by positivity)

/-- Literal counterexample to `main.tex:565-566`: omitting `α₁ ∈ {2, 3}` from `∑_{|α|=3}` drops
the `(2, 1, 0)` remainder term, causing the literal RHS `literalTiltingTaylorRHS566` at
`g = 0`, `m* = 0`, `k = 1`, `m = 1/2`, `θ₁ = 1/2`, `θ₂ = 0` to be strictly greater than
`overloadedTilting (fun _ ↦ 0) (0 + 1 / 2) (1 / 2) 0`. -/
theorem tilting_taylor_literal_566_false :
    (0 : ℝ) ∈ globalMaxima (fun _ : ℝ ↦ (0 : ℝ)) ∧ IsMaxOfType (fun _ : ℝ ↦ (0 : ℝ)) 0 1 ∧
      ((0 : ℝ) + (1 / 2 : ℝ)) ∈ Ioo (-1 : ℝ) 1 ∧ |(1 / 2 : ℝ)| < Real.pi / 2 ∧
      overloadedTilting (fun _ : ℝ ↦ (0 : ℝ)) (0 + 1 / 2) (1 / 2) 0 <
        literalTiltingTaylorRHS566 (fun _ : ℝ ↦ (0 : ℝ)) 0 (1 / 2) (1 / 2) ∧
      literalTiltingTaylorRHS566 (fun _ : ℝ ↦ (0 : ℝ)) 0 (1 / 2) (1 / 2) ≠
        overloadedTilting (fun _ : ℝ ↦ (0 : ℝ)) (0 + 1 / 2) (1 / 2) 0 := by
  let g : ℝ → ℝ := fun _ ↦ 0
  have htheta : |(1 / 2 : ℝ)| < Real.pi / 2 := by
    rw [abs_of_pos (by norm_num)]; linarith [Real.two_le_pi]
  obtain ⟨hexp, hcont⟩ := overloadedTilting_zero_eq_literal566_add_rem210
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1) htheta
  let rem : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 *
    iteratedDeriv 2 (fun x ↦ deriv (fun θ ↦ overloadedTilting g x θ 0) (t * (1 / 2))) (t * (1 / 2))
  have hint_neg : ∫ t in (0 : ℝ)..1, rem t < 0 := by
    have hpos : 0 < ∫ t in (0 : ℝ)..1, -rem t := intervalIntegral.integral_pos zero_lt_one
      hcont.neg (fun t ht ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by
        rw [show t * (1 / 2) = t / 2 by ring]
        exact (mixed_partial_overloadedTilting_zero_neg (x := t / 2) (θ := t / 2)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2, Real.two_le_pi]⟩).le)))
      ⟨1 / 2, by norm_num, neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (by
        rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
        exact mixed_partial_overloadedTilting_zero_neg (x := (1 / 4 : ℝ)) (θ := 1 / 4)
          (by norm_num) ⟨by norm_num, by linarith [Real.two_le_pi]⟩))⟩
    rw [intervalIntegral.integral_neg] at hpos; linarith
  have hdiff_pos : overloadedTilting g (0 + 1 / 2) (1 / 2) 0 <
      literalTiltingTaylorRHS566 g 0 (1 / 2) (1 / 2) := by
    have : (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, rem t < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) hint_neg
    simp only [zero_add] at hexp ⊢; linarith
  exact ⟨zero_mem_globalMaxima_zero, isMaxOfType_zero_zero_one, by norm_num, htheta,
    hdiff_pos, hdiff_pos.ne'⟩

end TiltingTaylor

end Papers.arxiv_2310_02899
