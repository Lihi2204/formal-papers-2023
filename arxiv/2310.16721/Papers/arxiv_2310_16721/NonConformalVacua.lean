module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasia Budzik, "Giant Gravitons and
   non-conformal vacua in twisted holography", arXiv:2310.16721 (v1),
   https://arxiv.org/abs/2310.16721v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Backreacted Patches and Non-Conformal Coulomb-Branch Geometries

Formalization of Section 1.3 and Section 3.1 of Kasia Budzik,
"Giant Gravitons and non-conformal vacua in twisted holography" (`arXiv:2310.16721v1`).

## Main declarations

* `tildeAb`, `tildeAc`, `tildeDb`, `tildeDc`: deformed holomorphic patch coordinates on
  backreacted `SL(2, ℂ)` geometries, together with the coordinate transitions
  `tildeAc / tildeAb = exp(1 / (b c))`, `tildeDc / tildeDb = exp(-1 / (b c))`, and the gluing
  relation `tildeAb * tildeDb = 1 + b c` (Equations `(1.4)`–`(1.8)`).
* `patchTransition`, `patchTransition_cocycle`, `patchTransition_insert`,
  `patchTransition_extremal`: the `2^n` patch Čech 1-cocycle `z_I - z_{I'}` for non-coincident
  D1-branes in `ℂ³` and its extremal patch difference `z_0 - z_∞` (Equations `(3.1)`–`(3.2)`).
* `centerTerm_eq_tsum`, `extremalTransition_eq_tsum`: convergent double geometric/Laurent
  expansion of `z_0 - z_∞` in powers `x^{-(k+1)} y^{-(l+1)}` for `‖xᵢ‖ < ‖x‖` and `‖yᵢ‖ < ‖y‖`
  (Equation `(3.2)`).
* `coincidentTransition_eq`, `deformedConifold_of_patchGluing`: recovery of the standard
  deformed conifold `SL(2, ℂ)` equation `w_0 y - w_∞ x = 1` from the leading `k = l = 0` term
  (Equations `(3.3)`–`(3.4)`).
* `multiCenterBlockMatrix`, `trace_multiCenterBlockMatrix_pow_mul_pow`: block-diagonal vacuum
  matrices `X, Y` with eigenvalue multiplicities `Nᵢ` and single-trace expectation value
  `Tr(X^k Y^l) = ∑ i, Nᵢ xᵢ^k yᵢ^l` (Equation `(3.5)`).

## Source correspondence

* Section 1.3, Equations `(1.4)`, `(1.5)`, `(1.6)`, `(1.7)`, `(1.8)`: `tildeAb`, `tildeAc`,
  `tildeDb`, `tildeDc`, `tildeAc_div_tildeAb`, `tildeDc_div_tildeDb`, `tildeAb_mul_tildeDb`.
* Section 3.1, Equations `(3.1)`, `(3.2)`, `(3.3)`, `(3.4)`, `(3.5)`: `patchTransition`,
  `patchTransition_cocycle`, `patchTransition_insert`, `patchTransition_extremal`,
  `centerTerm_eq_tsum`, `extremalTransition_eq_tsum`, `coincidentTransition_eq`,
  `deformedConifold_of_patchGluing`, `multiCenterBlockMatrix`,
  `trace_multiCenterBlockMatrix_pow_mul_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_16721

open Matrix Complex

section BackreactedPatches

/-- Deformed coordinate `ã_b = a exp(-(c̄ / b) / (|b|² + |c|²))` in the `a ≠ 0, b ≠ 0` patch
(Equation `(1.4)`). -/
noncomputable def tildeAb (a b c : ℂ) : ℂ :=
  a * Complex.exp (-(starRingEnd ℂ c) / b * (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))))

/-- Deformed coordinate `ã_c = a exp((b̄ / c) / (|b|² + |c|²))` in the `a ≠ 0, c ≠ 0` patch
(Equation `(1.4)`). -/
noncomputable def tildeAc (a b c : ℂ) : ℂ :=
  a * Complex.exp ((starRingEnd ℂ b) / c * (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))))

/-- Deformed coordinate `d̃_b = d exp((c̄ / b) / (|b|² + |c|²))` in the `d ≠ 0, b ≠ 0` patch
(Equation `(1.6)`). -/
noncomputable def tildeDb (d b c : ℂ) : ℂ :=
  d * Complex.exp ((starRingEnd ℂ c) / b * (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))))

/-- Deformed coordinate `d̃_c = d exp(-(b̄ / c) / (|b|² + |c|²))` in the `d ≠ 0, c ≠ 0` patch
(Equation `(1.6)`). -/
noncomputable def tildeDc (d b c : ℂ) : ℂ :=
  d * Complex.exp (-(starRingEnd ℂ b) / c * (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))))

private lemma normSq_add_normSq_ne_zero {b c : ℂ} (hb : b ≠ 0) :
    ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ)) ≠ 0 := by
  have hpos : 0 < Complex.normSq b + Complex.normSq c :=
    add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hb) (Complex.normSq_nonneg c)
  exact_mod_cast ne_of_gt hpos

private lemma conj_div_add_conj_div {b c : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) :
    (starRingEnd ℂ b) / c * (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))) +
      (starRingEnd ℂ c) / b * (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))) =
    1 / (b * c) := by
  have hnorm : ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ)) ≠ 0 :=
    normSq_add_normSq_ne_zero hb
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  have hconj_b : b * starRingEnd ℂ b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have hconj_c : c * starRingEnd ℂ c = (Complex.normSq c : ℂ) := Complex.mul_conj c
  field_simp [hb, hc, hnorm, hbc]
  linear_combination hconj_b + hconj_c

/-- Coordinate transition `ã_c / ã_b = exp(1 / (b c))` on `b ≠ 0, c ≠ 0`
(Equation `(1.5)`). -/
theorem tildeAc_div_tildeAb {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    tildeAc a b c / tildeAb a b c = Complex.exp (1 / (b * c)) := by
  dsimp [tildeAc, tildeAb]
  rw [mul_div_mul_left _ _ ha, ← Complex.exp_sub]
  congr 1
  have h := conj_div_add_conj_div hb hc
  linear_combination h

/-- Coordinate transition `d̃_c / d̃_b = exp(-1 / (b c))` on `b ≠ 0, c ≠ 0`
(Equation `(1.7)`). -/
theorem tildeDc_div_tildeDb {d b c : ℂ} (hd : d ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    tildeDc d b c / tildeDb d b c = Complex.exp (-1 / (b * c)) := by
  dsimp [tildeDb, tildeDc]
  rw [mul_div_mul_left _ _ hd, ← Complex.exp_sub]
  congr 1
  have h := conj_div_add_conj_div hb hc
  linear_combination -h

/-- Patch gluing identity `ã_b d̃_b = 1 + b c` on `a d - b c = 1` (Equation `(1.8)`). -/
theorem tildeAb_mul_tildeDb {a b c d : ℂ} (hsl : a * d - b * c = 1) :
    tildeAb a b c * tildeDb d b c = 1 + b * c := by
  dsimp [tildeAb, tildeDb]
  have hexp :
      Complex.exp (-(starRingEnd ℂ c) / b *
          (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ)))) *
        Complex.exp ((starRingEnd ℂ c) / b *
          (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ)))) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        -(starRingEnd ℂ c) / b *
            (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))) +
          (starRingEnd ℂ c) / b *
            (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))) = 0 := by
      ring
    rw [hzero, Complex.exp_zero]
  calc
    a * Complex.exp (-(starRingEnd ℂ c) / b *
        (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ)))) *
      (d * Complex.exp ((starRingEnd ℂ c) / b *
        (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ)))))
        = (a * d) *
            (Complex.exp (-(starRingEnd ℂ c) / b *
              (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ)))) *
            Complex.exp ((starRingEnd ℂ c) / b *
              (1 / ((Complex.normSq b : ℂ) + (Complex.normSq c : ℂ))))) := by ring
    _ = a * d := by rw [hexp, mul_one]
    _ = 1 + b * c := sub_eq_iff_eq_add.mp hsl

end BackreactedPatches

section CoulombBranchPatches

/-- Single-center deformation rational term `αᵢ / ((x - xᵢ)(y - yᵢ))`. -/
noncomputable def centerTerm (αᵢ xᵢ yᵢ x y : ℂ) : ℂ :=
  αᵢ / ((x - xᵢ) * (y - yᵢ))

theorem centerTerm_def (αᵢ xᵢ yᵢ x y : ℂ) :
    centerTerm αᵢ xᵢ yᵢ x y = αᵢ / ((x - xᵢ) * (y - yᵢ)) :=
  rfl

/-- Holomorphic transition `z_I - z_{I'}` between two patches `I, I' ⊆ Fin n` of the
multi-center geometry (generalizing Equation `(3.1)`). -/
noncomputable def patchTransition {n : ℕ} (α x₀ y₀ : Fin n → ℂ)
    (I I' : Finset (Fin n)) (x y : ℂ) : ℂ :=
  (∑ i ∈ I \ I', centerTerm (α i) (x₀ i) (y₀ i) x y) -
    (∑ i ∈ I' \ I, centerTerm (α i) (x₀ i) (y₀ i) x y)

theorem patchTransition_def {n : ℕ} (α x₀ y₀ : Fin n → ℂ) (I I' : Finset (Fin n)) (x y : ℂ) :
    patchTransition α x₀ y₀ I I' x y =
      (∑ i ∈ I \ I', centerTerm (α i) (x₀ i) (y₀ i) x y) -
        (∑ i ∈ I' \ I, centerTerm (α i) (x₀ i) (y₀ i) x y) :=
  rfl

/-- Difference form `z_I - z_{I'} = (∑ i ∈ I, ...) - (∑ i ∈ I', ...)`. -/
theorem patchTransition_eq_sub_sum {n : ℕ} (α x₀ y₀ : Fin n → ℂ)
    (I I' : Finset (Fin n)) (x y : ℂ) :
    patchTransition α x₀ y₀ I I' x y =
      (∑ i ∈ I, centerTerm (α i) (x₀ i) (y₀ i) x y) -
        (∑ i ∈ I', centerTerm (α i) (x₀ i) (y₀ i) x y) := by
  classical
  rw [patchTransition_def, Finset.sum_sdiff_sub_sum_sdiff]

@[simp]
theorem patchTransition_self {n : ℕ} (α x₀ y₀ : Fin n → ℂ) (I : Finset (Fin n)) (x y : ℂ) :
    patchTransition α x₀ y₀ I I x y = 0 := by
  simp [patchTransition]

theorem patchTransition_symm {n : ℕ} (α x₀ y₀ : Fin n → ℂ)
    (I I' : Finset (Fin n)) (x y : ℂ) :
    patchTransition α x₀ y₀ I' I x y = -patchTransition α x₀ y₀ I I' x y := by
  simp [patchTransition]

/-- Čech 1-cocycle identity `(z_I - z_{I'}) + (z_{I'} - z_{I''}) = z_I - z_{I''}` across
any triple of patches `I, I', I'' ⊆ Fin n`. -/
theorem patchTransition_cocycle {n : ℕ} (α x₀ y₀ : Fin n → ℂ)
    (I I' I'' : Finset (Fin n)) (x y : ℂ) :
    patchTransition α x₀ y₀ I I' x y + patchTransition α x₀ y₀ I' I'' x y =
      patchTransition α x₀ y₀ I I'' x y := by
  simp only [patchTransition_eq_sub_sum]
  ring

/-- Single-site patch transition `z_I - z_{I'} = αᵢ / ((x - xᵢ)(y - yᵢ))` when `I` and `I'`
differ only at index `i` (Equation `(3.1)`). -/
theorem patchTransition_insert {n : ℕ} (α x₀ y₀ : Fin n → ℂ)
    {I' : Finset (Fin n)} {i : Fin n} (hi : i ∉ I') (x y : ℂ) :
    patchTransition α x₀ y₀ (insert i I') I' x y =
      α i / ((x - x₀ i) * (y - y₀ i)) := by
  classical
  rw [patchTransition_eq_sub_sum, Finset.sum_insert hi, add_sub_cancel_right, centerTerm_def]

/-- Extremal patch transition `z_0 - z_∞ = ∑ i, αᵢ / ((x - xᵢ)(y - yᵢ))` between
`I_0 = univ` and `I_∞ = ∅` (Equation `(3.2)`). -/
theorem patchTransition_extremal {n : ℕ} (α x₀ y₀ : Fin n → ℂ) (x y : ℂ) :
    patchTransition α x₀ y₀ Finset.univ ∅ x y =
      ∑ i : Fin n, α i / ((x - x₀ i) * (y - y₀ i)) := by
  simp [patchTransition, centerTerm]

/-- Geometric series expansion `(x - xᵢ)⁻¹ = ∑' k : ℕ, xᵢ ^ k / x ^ (k + 1)` for
`‖xᵢ‖ < ‖x‖`. -/
lemma inv_sub_eq_tsum_geometric {x xᵢ : ℂ} (hx : ‖xᵢ‖ < ‖x‖) :
    Summable (fun k : ℕ ↦ xᵢ ^ k / x ^ (k + 1)) ∧
      (x - xᵢ)⁻¹ = ∑' k : ℕ, xᵢ ^ k / x ^ (k + 1) := by
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg xᵢ) hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hratio : ‖xᵢ / x‖ < 1 := by
    rw [norm_div, div_lt_one hx_pos]
    exact hx
  have hsum : Summable (fun k : ℕ ↦ (xᵢ / x) ^ k) :=
    summable_geometric_of_norm_lt_one hratio
  have hterm : (fun k : ℕ ↦ xᵢ ^ k / x ^ (k + 1)) = fun k : ℕ ↦ x⁻¹ * (xᵢ / x) ^ k := by
    ext k
    rw [div_pow, pow_succ']
    field_simp [hx0]
  refine ⟨?_, ?_⟩
  · rw [hterm]
    exact hsum.mul_left x⁻¹
  · rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hratio]
    have h1 : 1 - xᵢ / x = (x - xᵢ) / x := by field_simp [hx0]
    rw [h1, inv_div]
    field_simp [hx0]

/-- Double geometric series expansion of a single center term `αᵢ / ((x - xᵢ)(y - yᵢ))`
for `‖xᵢ‖ < ‖x‖` and `‖yᵢ‖ < ‖y‖`. -/
theorem centerTerm_eq_tsum {αᵢ xᵢ yᵢ x y : ℂ} (hx : ‖xᵢ‖ < ‖x‖) (hy : ‖yᵢ‖ < ‖y‖) :
    centerTerm αᵢ xᵢ yᵢ x y =
      ∑' k : ℕ, ∑' l : ℕ, αᵢ * xᵢ ^ k * yᵢ ^ l / (x ^ (k + 1) * y ^ (l + 1)) := by
  obtain ⟨hsx, htx⟩ := inv_sub_eq_tsum_geometric (x := x) (xᵢ := xᵢ) hx
  obtain ⟨hsy, hty⟩ := inv_sub_eq_tsum_geometric (x := y) (xᵢ := yᵢ) hy
  calc
    centerTerm αᵢ xᵢ yᵢ x y
        = αᵢ * ((x - xᵢ)⁻¹ * (y - yᵢ)⁻¹) := by
          rw [centerTerm_def, div_eq_mul_inv, mul_inv]
    _ = αᵢ * ((∑' k : ℕ, xᵢ ^ k / x ^ (k + 1)) * (∑' l : ℕ, yᵢ ^ l / y ^ (l + 1))) := by
          rw [htx, hty]
    _ = ∑' k : ℕ, αᵢ * ((xᵢ ^ k / x ^ (k + 1)) * (∑' l : ℕ, yᵢ ^ l / y ^ (l + 1))) := by
          rw [← hsx.tsum_mul_right, ← (hsx.mul_right _).tsum_mul_left]
    _ = ∑' k : ℕ, ∑' l : ℕ, αᵢ * xᵢ ^ k * yᵢ ^ l / (x ^ (k + 1) * y ^ (l + 1)) := by
          refine tsum_congr fun k ↦ ?_
          rw [← hsy.tsum_mul_left, ← (hsy.mul_left _).tsum_mul_left]
          refine tsum_congr fun l ↦ ?_
          ring

/-- Double Laurent expansion of the extremal patch transition `z_0 - z_∞` in powers
`x^{-(k+1)} y^{-(l+1)}` with coefficients `∑ i, αᵢ xᵢ^k yᵢ^l` (Equation `(3.2)`). -/
theorem extremalTransition_eq_tsum {n : ℕ} (α x₀ y₀ : Fin n → ℂ) {x y : ℂ}
    (hx : ∀ i : Fin n, ‖x₀ i‖ < ‖x‖) (hy : ∀ i : Fin n, ‖y₀ i‖ < ‖y‖) :
    patchTransition α x₀ y₀ Finset.univ ∅ x y =
      ∑' k : ℕ, ∑' l : ℕ,
        (1 / (x ^ (k + 1) * y ^ (l + 1))) * ∑ i : Fin n, α i * x₀ i ^ k * y₀ i ^ l := by
  have hs_inner : ∀ (i : Fin n) (k : ℕ),
      Summable (fun l : ℕ ↦ α i * x₀ i ^ k * y₀ i ^ l / (x ^ (k + 1) * y ^ (l + 1))) := by
    intro i k
    obtain ⟨hsy, _⟩ := inv_sub_eq_tsum_geometric (x := y) (xᵢ := y₀ i) (hy i)
    have hrew : (fun l : ℕ ↦ α i * x₀ i ^ k * y₀ i ^ l / (x ^ (k + 1) * y ^ (l + 1))) =
        fun l : ℕ ↦ (α i * x₀ i ^ k / x ^ (k + 1)) * (y₀ i ^ l / y ^ (l + 1)) := by
      ext l
      ring
    rw [hrew]
    exact hsy.mul_left _
  have hs_outer : ∀ i : Fin n,
      Summable (fun k : ℕ ↦
        ∑' l : ℕ, α i * x₀ i ^ k * y₀ i ^ l / (x ^ (k + 1) * y ^ (l + 1))) := by
    intro i
    obtain ⟨hsx, _⟩ := inv_sub_eq_tsum_geometric (x := x) (xᵢ := x₀ i) (hx i)
    obtain ⟨_, hty⟩ := inv_sub_eq_tsum_geometric (x := y) (xᵢ := y₀ i) (hy i)
    have hrew : (fun k : ℕ ↦
        ∑' l : ℕ, α i * x₀ i ^ k * y₀ i ^ l / (x ^ (k + 1) * y ^ (l + 1))) =
        fun k : ℕ ↦ (α i * (y - y₀ i)⁻¹) * (x₀ i ^ k / x ^ (k + 1)) := by
      ext k
      have h1 : (fun l : ℕ ↦ α i * x₀ i ^ k * y₀ i ^ l / (x ^ (k + 1) * y ^ (l + 1))) =
          fun l : ℕ ↦ (α i * (x₀ i ^ k / x ^ (k + 1))) * (y₀ i ^ l / y ^ (l + 1)) := by
        ext l
        ring
      rw [h1, tsum_mul_left, ← hty]
      ring
    rw [hrew]
    exact hsx.mul_left _
  rw [patchTransition_extremal]
  simp_rw [← centerTerm_def, centerTerm_eq_tsum (hx _) (hy _)]
  rw [← Summable.tsum_finsetSum fun i _ ↦ hs_outer i]
  refine tsum_congr fun k ↦ ?_
  rw [← Summable.tsum_finsetSum fun i _ ↦ hs_inner i k]
  refine tsum_congr fun l ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Coincident-brane limit (`xᵢ = yᵢ = 0` and `∑ i, αᵢ = 1`) recovers `z_0 - z_∞ = 1 / (x y)`
(Equation `(3.3)`). -/
theorem coincidentTransition_eq {n : ℕ} (α : Fin n → ℂ) (hα : ∑ i : Fin n, α i = 1)
    (x y : ℂ) :
    patchTransition α 0 0 Finset.univ ∅ x y = 1 / (x * y) := by
  rw [patchTransition_extremal]
  simp only [Pi.zero_apply, sub_zero, div_eq_mul_inv, ← Finset.sum_mul, hα]

/-- In rescaled coordinates `w_0 = z_0 x` and `w_∞ = z_∞ y`, the transition
`z_0 - z_∞ = 1 / (x y)` yields the standard `SL(2, ℂ)` deformed conifold `w_0 y - w_∞ x = 1`
(Equation `(3.4)`). -/
theorem deformedConifold_of_patchGluing {z₀ z_inf x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hglue : z₀ - z_inf = 1 / (x * y)) :
    (z₀ * x) * y - (z_inf * y) * x = 1 := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have h1 : (z₀ - z_inf) * (x * y) = 1 := by
    rw [hglue, one_div, inv_mul_cancel₀ hxy]
  linear_combination h1

end CoulombBranchPatches

section MultiCenterTrace

/-- Block-diagonal Coulomb-branch vacuum matrix `⨁ᵢ vᵢ I_{Nᵢ}` on `(i : Fin n) × Fin (N i)`. -/
def multiCenterBlockMatrix {n : ℕ} (N : Fin n → ℕ) (v : Fin n → ℂ) :
    Matrix ((i : Fin n) × Fin (N i)) ((i : Fin n) × Fin (N i)) ℂ :=
  Matrix.blockDiagonal' fun i ↦ v i • (1 : Matrix (Fin (N i)) (Fin (N i)) ℂ)

theorem multiCenterBlockMatrix_def {n : ℕ} (N : Fin n → ℕ) (v : Fin n → ℂ) :
    multiCenterBlockMatrix N v =
      Matrix.blockDiagonal' fun i ↦ v i • (1 : Matrix (Fin (N i)) (Fin (N i)) ℂ) :=
  rfl

theorem multiCenterBlockMatrix_mul {n : ℕ} (N : Fin n → ℕ) (v w : Fin n → ℂ) :
    multiCenterBlockMatrix N v * multiCenterBlockMatrix N w =
      multiCenterBlockMatrix N (fun i ↦ v i * w i) := by
  dsimp [multiCenterBlockMatrix]
  rw [← Matrix.blockDiagonal'_mul]
  congr 1
  ext i a b
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab]
  · intro c _ hca
    simp [Ne.symm hca]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem multiCenterBlockMatrix_pow {n : ℕ} (N : Fin n → ℕ) (v : Fin n → ℂ) (k : ℕ) :
    (multiCenterBlockMatrix N v) ^ k = multiCenterBlockMatrix N (fun i ↦ v i ^ k) := by
  induction k with
  | zero =>
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b <;> simp [multiCenterBlockMatrix, hab]
    · simp [multiCenterBlockMatrix, Matrix.blockDiagonal'_apply, hij]
  | succ k ih =>
    rw [pow_succ, ih, multiCenterBlockMatrix_mul]
    simp only [pow_succ]

/-- Single-trace vacuum expectation value `Tr(X^k Y^l) = ∑ i, Nᵢ xᵢ^k yᵢ^l` for block-diagonal
matrices `X = ⨁ᵢ xᵢ I_{Nᵢ}` and `Y = ⨁ᵢ yᵢ I_{Nᵢ}` (Equation `(3.5)`). -/
theorem trace_multiCenterBlockMatrix_pow_mul_pow {n : ℕ} (N : Fin n → ℕ)
    (x y : Fin n → ℂ) (k l : ℕ) :
    ((multiCenterBlockMatrix N x) ^ k * (multiCenterBlockMatrix N y) ^ l).trace =
      ∑ i : Fin n, (N i : ℂ) * x i ^ k * y i ^ l := by
  rw [multiCenterBlockMatrix_pow, multiCenterBlockMatrix_pow, multiCenterBlockMatrix_mul]
  simp only [Matrix.trace, Matrix.diag, multiCenterBlockMatrix, Matrix.blockDiagonal'_apply,
    ↓reduceDIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_assoc]

end MultiCenterTrace

end Papers.arxiv_2310_16721

end
