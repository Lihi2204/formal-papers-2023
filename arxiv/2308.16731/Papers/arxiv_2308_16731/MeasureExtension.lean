module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierre-David Letourneau, Dalton Jones, Matthew Morse, M. Harper Langston, "An Efficient Framework
for Global Non-Convex Polynomial Optimization over the Hypercube", arXiv:2308.16731
(arXiv:2308.16731v1), https://arxiv.org/abs/2308.16731. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.TruncatedIntervalMoment
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Papers.arxiv_2308_16731.Defs

import Mathlib.Analysis.Convex.Cone.Extension
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Product-Measure Moment Extension and Equivalence of Optimization Formulations

Measure-extension theory, surjectivity of the truncated moment map under total variation, and
global-value / minimizer equivalence between polynomial optimization over `[-1, 1]^D` and the
semidefinite product-moment reformulation (`arXiv:2308.16731v1`,
`main.tex`):

1. **Powers–Reznick / Fekete univariate representation on `[-1, 1]`**: every polynomial `p : ℝ[X]`
   of degree at most `d` that is nonnegative on `[-1, 1]` decomposes as
   `p = f ^ 2 + (1 - X ^ 2) * g ^ 2` with `f.natDegree ≤ d` and `g.natDegree ≤ d - 1` (with `g = 0`
   when `d = 0`).
2. **Functional-analytic pillars**: Marcel Riesz positive linear extension on cone-decomposed
   vector spaces, compact Hausdorff Riesz–Markov–Kakutani representation with uniqueness of the
   regular Borel measure, norm-preserving bounded linear extension to uniform completions, and
   injective Weierstrass polynomial density in `C([a, b], ℝ)` for `a < b`.
3. **Univariate and product-measure moment extension**: positivity of the truncated moment
   functional on degree-`d` polynomials nonnegative on `[-1, 1]` via the Fekete representation
   (`momentLinear_nonneg_of_fekete`), exact identification of `momentMatrixOneD` and
   `localizingMatrixBoxOneD` with `MeasureTheory.truncMomentMatrix` and
   `MeasureTheory.IsTruncIntervalMomentPSD`, finite regular unit-interval representing measures
   (`exists_unitIntervalMeasure_of_posSemidef`), normalized `D`-dimensional product measures on
   `hypercube D` (`exists_product_measure_of_momentMatrixOneD_posSemidef`), and `L`-component
   product-measure mixtures (`exists_measureMixture_of_isMomentReformFeasible`).
4. **Surjectivity of the truncated moment map `ζ`**: surjectivity and image equality of
   `momentMapζ` on `measureMixtureSet D L` and of `momentMapζTV` on `measureMixtureTVSet D L` onto
   `momentImageSet D d L`.
5. **Equivalence of moment-image, measure-mixture, and hypercube polynomial optimization**:
   equality of objective images and infima, global-minimizer correspondence along `momentMapζ`,
   local-minimum pullback to `measureMixtureTVSet D L` (and explicit `tvDist` balls on
   `measureMixtureSet D L`), and equality of the global minimum of the product-moment
   reformulation with `polyMinValue D p`.

## Main declarations

- `Papers.«arxiv-2308.16731».exists_fekete_sq_add_one_sub_X_sq_mul_sq`.
- `Papers.«arxiv-2308.16731».riesz_extension_cone_subspace`,
  `Papers.«arxiv-2308.16731».existsUnique_regular_measure_of_positive_continuousLinearMap`,
  `Papers.«arxiv-2308.16731».bounded_linear_extension_completion`,
  `Papers.«arxiv-2308.16731».dense_polynomials_continuousMap_Icc`.
- `Papers.«arxiv-2308.16731».momentMatrixOneD_eq_truncMomentMatrix`,
  `Papers.«arxiv-2308.16731».localizingMatrixBoxOneD_succ_eq_truncMomentMatrix`,
  `Papers.«arxiv-2308.16731».momentLinear_nonneg_of_fekete`,
  `Papers.«arxiv-2308.16731».isTruncIntervalMomentPSD_momentVecExtend_iff`,
  `Papers.«arxiv-2308.16731».exists_unitIntervalMeasure_of_posSemidef`,
  `Papers.«arxiv-2308.16731».exists_product_measure_of_momentMatrixOneD_posSemidef`,
  `Papers.«arxiv-2308.16731».exists_measureMixture_of_isMomentReformFeasible`.
- `Papers.«arxiv-2308.16731».mapsTo_momentMapζ_measureMixtureSet`,
  `Papers.«arxiv-2308.16731».surjOn_momentMapζ_measureMixtureSet`,
  `Papers.«arxiv-2308.16731».image_momentMapζ_measureMixtureSet`,
  `Papers.«arxiv-2308.16731».mapsTo_momentMapζTV_measureMixtureTVSet`,
  `Papers.«arxiv-2308.16731».surjOn_momentMapζTV_measureMixtureTVSet`,
  `Papers.«arxiv-2308.16731».image_momentMapζTV_measureMixtureTVSet`.
- `Papers.«arxiv-2308.16731».image_measurePolyObj_eq_image_momentImageObj`,
  `Papers.«arxiv-2308.16731».sInf_measurePolyObj_eq_sInf_momentImageObj`,
  `Papers.«arxiv-2308.16731».isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet`,
  `Papers.«arxiv-2308.16731».isMinOn_measureMixtureTVSet_iff_isMinOn_momentImageSet`,
  `Papers.«arxiv-2308.16731».isLocalMinOn_measureMixtureTVSet_of_isLocalMinOn_momentImageSet`,
  `Papers.«arxiv-2308.16731».exists_tvDist_ball_le_of_isLocalMinOn_momentImageSet`.
- `Papers.«arxiv-2308.16731».polyMinValue_le_momentReformObj`,
  `Papers.«arxiv-2308.16731».exists_isMinOn_momentReformFeasible`,
  `Papers.«arxiv-2308.16731».sInf_momentReformObj_eq_polyMinValue`,
  `Papers.«arxiv-2308.16731».sInf_measurePolyObj_eq_polyMinValue`,
  `Papers.«arxiv-2308.16731».sInf_momentImageObj_eq_polyMinValue`,
  `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_iff_eq_polyMinValue`,
  `Papers.«arxiv-2308.16731».isMinOn_momentImageSet_iff_eq_polyMinValue`,
  `Papers.«arxiv-2308.16731».isMinOn_measureMixtureSet_iff_eq_polyMinValue`.

## Source correspondence

- `\label{thm:fekete}` (`arXiv:2308.16731v1`):
  `Papers.«arxiv-2308.16731».exists_fekete_sq_add_one_sub_X_sq_mul_sq`.
- `\label{thm:rieszextension}`:
  `Papers.«arxiv-2308.16731».riesz_extension_cone_subspace`.
- `\label{thm:rieszmarkov}`:
  `Papers.«arxiv-2308.16731».existsUnique_regular_measure_of_positive_continuousLinearMap`.
- `\label{thm:BLT}`:
  `Papers.«arxiv-2308.16731».bounded_linear_extension_completion`.
- `\label{thm:stoneweierstrass}`:
  `Papers.«arxiv-2308.16731».dense_polynomials_continuousMap_Icc`.
- `\label{prop:measureextension}`:
  `Papers.«arxiv-2308.16731».momentLinear_nonneg_of_fekete`,
  `Papers.«arxiv-2308.16731».isTruncIntervalMomentPSD_momentVecExtend_iff`,
  `Papers.«arxiv-2308.16731».exists_unitIntervalMeasure_of_posSemidef`,
  `Papers.«arxiv-2308.16731».exists_product_measure_of_momentMatrixOneD_posSemidef`,
  `Papers.«arxiv-2308.16731».exists_measureMixture_of_isMomentReformFeasible`.
- `\label{prop:eqsets}`:
  `Papers.«arxiv-2308.16731».mapsTo_momentMapζ_measureMixtureSet`,
  `Papers.«arxiv-2308.16731».surjOn_momentMapζ_measureMixtureSet`,
  `Papers.«arxiv-2308.16731».image_momentMapζ_measureMixtureSet`,
  `Papers.«arxiv-2308.16731».mapsTo_momentMapζTV_measureMixtureTVSet`,
  `Papers.«arxiv-2308.16731».surjOn_momentMapζTV_measureMixtureTVSet`,
  `Papers.«arxiv-2308.16731».image_momentMapζTV_measureMixtureTVSet`.
- `\label{cor:equivproblem}`, `\label{eq:problemmoments}`, `\label{eq:problemmeasure}`,
  `\label{eq:invfunc}`:
  `Papers.«arxiv-2308.16731».image_measurePolyObj_eq_image_momentImageObj`,
  `Papers.«arxiv-2308.16731».sInf_measurePolyObj_eq_sInf_momentImageObj`,
  `Papers.«arxiv-2308.16731».isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet`,
  `Papers.«arxiv-2308.16731».isMinOn_measureMixtureTVSet_iff_isMinOn_momentImageSet`,
  `Papers.«arxiv-2308.16731».isLocalMinOn_measureMixtureTVSet_of_isLocalMinOn_momentImageSet`,
  `Papers.«arxiv-2308.16731».exists_tvDist_ball_le_of_isLocalMinOn_momentImageSet`.
- `\label{thm:equivalence}`:
  `Papers.«arxiv-2308.16731».polyMinValue_le_momentReformObj`,
  `Papers.«arxiv-2308.16731».exists_isMinOn_momentReformFeasible`,
  `Papers.«arxiv-2308.16731».sInf_momentReformObj_eq_polyMinValue`,
  `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_iff_eq_polyMinValue`.
-/

public section

open MeasureTheory Set Optimization Optimization.SumOfSquares
open scoped BigOperators Matrix ENNReal NNReal Polynomial CompactlySupported

namespace Papers.arxiv_2308_16731

/-! ### 1. Powers–Reznick / Fekete theorem on `[-1, 1]` (`\label{thm:fekete}`) -/

section Fekete

open Polynomial

private def HasFeketeDecomp (d : ℕ) (p : ℝ[X]) : Prop :=
  ∃ f g : ℝ[X], f.natDegree ≤ d ∧ (g = 0 ∨ g.natDegree + 1 ≤ d) ∧
    p = f ^ 2 + (1 - X ^ 2) * g ^ 2

private lemma HasFeketeDecomp.mono {d₁ d₂ : ℕ} {p : ℝ[X]} (hd : d₁ ≤ d₂)
    (hp : HasFeketeDecomp d₁ p) : HasFeketeDecomp d₂ p := by
  obtain ⟨f, g, hf, hg, rfl⟩ := hp
  exact ⟨f, g, hf.trans hd, hg.imp id fun h ↦ h.trans hd, rfl⟩

private lemma natDegree_one_sub_X_sq_le : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
  refine (natDegree_sub_le 1 (X ^ 2)).trans ?_
  simp

private lemma HasFeketeDecomp.mul {d₁ d₂ : ℕ} {p₁ p₂ : ℝ[X]}
    (hp₁ : HasFeketeDecomp d₁ p₁) (hp₂ : HasFeketeDecomp d₂ p₂) :
    HasFeketeDecomp (d₁ + d₂) (p₁ * p₂) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, rfl⟩ := hp₁
  obtain ⟨f₂, g₂, hf₂, hg₂, rfl⟩ := hp₂
  let F : ℝ[X] := f₁ * f₂ - (1 - X ^ 2) * g₁ * g₂
  let G : ℝ[X] := f₁ * g₂ + f₂ * g₁
  have hF_deg : F.natDegree ≤ d₁ + d₂ := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add hf₁ hf₂)
    · rcases hg₁ with rfl | hg₁_deg
      · simp
      · rcases hg₂ with rfl | hg₂_deg
        · simp
        · have h1 := natDegree_mul_le (p := (1 - X ^ 2) * g₁) (q := g₂)
          have h2 := natDegree_mul_le (p := 1 - X ^ 2) (q := g₁)
          have h3 := natDegree_one_sub_X_sq_le
          omega
  have hG_deg : G = 0 ∨ G.natDegree + 1 ≤ d₁ + d₂ := by
    by_cases hG0 : G = 0
    · exact Or.inl hG0
    · right
      have ht₁ : f₁ * g₂ = 0 ∨ (f₁ * g₂).natDegree + 1 ≤ d₁ + d₂ := by
        rcases hg₂ with rfl | hg₂_deg
        · exact Or.inl (mul_zero _)
        · right
          have := natDegree_mul_le (p := f₁) (q := g₂)
          omega
      have ht₂ : f₂ * g₁ = 0 ∨ (f₂ * g₁).natDegree + 1 ≤ d₁ + d₂ := by
        rcases hg₁ with rfl | hg₁_deg
        · exact Or.inl (mul_zero _)
        · right
          have := natDegree_mul_le (p := f₂) (q := g₁)
          omega
      rcases ht₁ with h0₁ | hdeg₁
      · rcases ht₂ with h0₂ | hdeg₂
        · exact False.elim (hG0 (by dsimp [G]; rw [h0₁, h0₂, add_zero]))
        · simpa [G, h0₁] using hdeg₂
      · rcases ht₂ with h0₂ | hdeg₂
        · simpa [G, h0₂] using hdeg₁
        · have hadd := natDegree_add_le (f₁ * g₂) (f₂ * g₁)
          change (f₁ * g₂ + f₂ * g₁).natDegree + 1 ≤ d₁ + d₂
          omega
  refine ⟨F, G, hF_deg, hG_deg, ?_⟩
  dsimp [F, G]
  ring

private lemma natDegree_C_mul_X_add_C_le (a b : ℝ) : (C a * X + C b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (natDegree_C_mul_le a X).trans (by simp)

private lemma hasFeketeDecomp_X_sub_C_of_le_neg_one {r : ℝ} (hr : r ≤ -1) :
    HasFeketeDecomp 1 (X - C r) := by
  let s : ℝ := -r
  have hs1 : 0 ≤ s + 1 := by dsimp [s]; linarith
  have hsm1 : 0 ≤ s - 1 := by dsimp [s]; linarith
  let u : ℝ := (Real.sqrt (s + 1) + Real.sqrt (s - 1)) / 2
  let v : ℝ := (Real.sqrt (s + 1) - Real.sqrt (s - 1)) / 2
  have huv : 2 * u * v = 1 := by
    have hmul : 2 * u * v = ((Real.sqrt (s + 1)) ^ 2 - (Real.sqrt (s - 1)) ^ 2) / 2 := by
      dsimp [u, v]; ring
    rw [hmul, Real.sq_sqrt hs1, Real.sq_sqrt hsm1]
    ring
  have hsq : v ^ 2 + u ^ 2 = -r := by
    have hsum : v ^ 2 + u ^ 2 = ((Real.sqrt (s + 1)) ^ 2 + (Real.sqrt (s - 1)) ^ 2) / 2 := by
      dsimp [u, v]; ring
    rw [hsum, Real.sq_sqrt hs1, Real.sq_sqrt hsm1]
    dsimp [s]; ring
  refine ⟨C u * X + C v, C u, natDegree_C_mul_X_add_C_le u v, Or.inr (by simp), ?_⟩
  calc
    X - C r = C (u ^ 2 - u ^ 2) * X ^ 2 + C (2 * u * v) * X + C (v ^ 2 + u ^ 2) := by
      rw [sub_self, huv, hsq, map_zero, zero_mul, zero_add, map_one, one_mul, map_neg,
        sub_eq_add_neg]
    _ = (C u * X + C v) ^ 2 + (1 - X ^ 2) * (C u) ^ 2 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      ring

private lemma hasFeketeDecomp_C_sub_X_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    HasFeketeDecomp 1 (C r - X) := by
  have hr1 : 0 ≤ r + 1 := by linarith
  have hrm1 : 0 ≤ r - 1 := by linarith
  let u : ℝ := (Real.sqrt (r + 1) + Real.sqrt (r - 1)) / 2
  let v : ℝ := (Real.sqrt (r + 1) - Real.sqrt (r - 1)) / 2
  have huv : 2 * (-u) * v = -1 := by
    have hmul : 2 * (-u) * v = -(((Real.sqrt (r + 1)) ^ 2 - (Real.sqrt (r - 1)) ^ 2) / 2) := by
      dsimp [u, v]; ring
    rw [hmul, Real.sq_sqrt hr1, Real.sq_sqrt hrm1]
    ring
  have hsq : v ^ 2 + u ^ 2 = r := by
    have hsum : v ^ 2 + u ^ 2 = ((Real.sqrt (r + 1)) ^ 2 + (Real.sqrt (r - 1)) ^ 2) / 2 := by
      dsimp [u, v]; ring
    rw [hsum, Real.sq_sqrt hr1, Real.sq_sqrt hrm1]
    ring
  refine ⟨C (-u) * X + C v, C u, natDegree_C_mul_X_add_C_le (-u) v, Or.inr (by simp), ?_⟩
  calc
    C r - X = C ((-u) ^ 2 - u ^ 2) * X ^ 2 + C (2 * (-u) * v) * X + C (v ^ 2 + u ^ 2) := by
      rw [neg_sq, sub_self, huv, hsq, map_zero, zero_mul, zero_add, map_neg, map_one]
      ring
    _ = (C (-u) * X + C v) ^ 2 + (1 - X ^ 2) * (C u) ^ 2 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg]
      ring

private lemma hasFeketeDecomp_quad_factor (a b : ℝ) :
    HasFeketeDecomp 2 ((X - C a) ^ 2 + C (b ^ 2)) := by
  let S : ℝ := 1 + a ^ 2 + b ^ 2
  let Δ : ℝ := S ^ 2 - 4 * a ^ 2
  have hΔ_eq : Δ = (1 - a ^ 2) ^ 2 + 2 * b ^ 2 * (1 + a ^ 2) + b ^ 4 := by
    dsimp [Δ, S]; ring
  have hΔ_nonneg : 0 ≤ Δ := by
    rw [hΔ_eq]; positivity
  have hsq_le : (1 - a ^ 2) ^ 2 ≤ Δ := by
    have hextra : 0 ≤ 2 * b ^ 2 * (1 + a ^ 2) + b ^ 4 := by positivity
    linarith [hΔ_eq]
  have hsqrt_ge : 1 - a ^ 2 ≤ Real.sqrt Δ := by
    calc
      1 - a ^ 2 ≤ |1 - a ^ 2| := le_abs_self _
      _ = Real.sqrt ((1 - a ^ 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hsq_le
  let t : ℝ := (S + Real.sqrt Δ) / 2
  have ht_ge_one : 1 ≤ t := by
    dsimp [t, S]
    linarith [sq_nonneg b]
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
  have ht_quad : t * (S - t) = a ^ 2 := by
    have hdiff : 2 * t - S = Real.sqrt Δ := by dsimp [t]; ring
    have hsq : (2 * t - S) ^ 2 = S ^ 2 - 4 * a ^ 2 := by
      rw [hdiff, Real.sq_sqrt hΔ_nonneg]
    linarith
  let α : ℝ := Real.sqrt t
  have hα_pos : 0 < α := Real.sqrt_pos.mpr ht_pos
  have hα_sq : α ^ 2 = t := Real.sq_sqrt ht_pos.le
  let β : ℝ := -a / α
  let γ : ℝ := Real.sqrt (t - 1)
  have hγ_sq : γ ^ 2 = t - 1 := Real.sq_sqrt (sub_nonneg.mpr ht_ge_one)
  have h1 : α ^ 2 - γ ^ 2 = 1 := by rw [hα_sq, hγ_sq]; ring
  have h2 : 2 * α * β = -2 * a := by
    dsimp [β]; field_simp [hα_pos.ne']
  have h3 : β ^ 2 + γ ^ 2 = a ^ 2 + b ^ 2 := by
    have hβ_sq : β ^ 2 = a ^ 2 / t := by
      dsimp [β]; rw [div_pow, neg_sq, hα_sq]
    have hdiv : a ^ 2 / t = S - t := (div_eq_iff ht_pos.ne').mpr (by linarith [ht_quad])
    rw [hβ_sq, hγ_sq, hdiv]
    dsimp [S]; ring
  refine ⟨C α * X + C β, C γ, (natDegree_C_mul_X_add_C_le α β).trans (by decide),
    Or.inr (by simp), ?_⟩
  calc
    (X - C a) ^ 2 + C (b ^ 2)
      = C 1 * X ^ 2 + C (-2 * a) * X + C (a ^ 2 + b ^ 2) := by
          simp only [map_one, map_neg, map_mul, map_ofNat, map_add, map_pow]
          ring
    _ = C (α ^ 2 - γ ^ 2) * X ^ 2 + C (2 * α * β) * X + C (β ^ 2 + γ ^ 2) := by
          rw [h1, h2, h3]
    _ = (C α * X + C β) ^ 2 + (1 - X ^ 2) * (C γ) ^ 2 := by
          simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
          ring

private lemma eval_nonneg_of_eval_nonneg_Ioo_left {q : ℝ[X]} {x y : ℝ} (hxy : x < y)
    (hq : ∀ t ∈ Set.Ioo x y, 0 ≤ q.eval t) : 0 ≤ q.eval x := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ x + (y - x) * (1 / ((n : ℝ) + 2)))
      Filter.atTop (nhds (x + (y - x) * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    convert h1.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  rw [mul_zero, add_zero] at htend
  refine ge_of_tendsto (q.continuous.continuousAt.tendsto.comp htend)
    (Filter.Eventually.of_forall fun n ↦ hq _ ⟨?_, ?_⟩)
  · have hpos : (0 : ℝ) < (y - x) * (1 / ((n : ℝ) + 2)) := by
      have : 0 < y - x := sub_pos.mpr hxy
      positivity
    linarith
  · have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmul : (y - x) * (1 / ((n : ℝ) + 2)) < y - x := by
      simpa using mul_lt_mul_of_pos_left hlt1 (sub_pos.mpr hxy)
    linarith

private lemma eval_nonneg_Icc_of_Ioo_negOne_one {q : ℝ[X]}
    (hq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ q.eval x) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q.eval x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hleft
  · exact eval_nonneg_of_eval_nonneg_Ioo_left (by norm_num : (-1 : ℝ) < 1) hq
  · rcases eq_or_lt_of_le hx.2 with rfl | hright
    · have hneg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ (q.comp (-X)).eval t := fun t ht ↦ by
        rw [eval_comp, eval_neg, eval_X]
        exact hq (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa [eval_comp] using eval_nonneg_of_eval_nonneg_Ioo_left (by norm_num : (-1 : ℝ) < 1) hneg
    · exact hq x ⟨hleft, hright⟩

private lemma exists_sq_factor_of_interior_root_negOne_one {r : ℝ} {p q : ℝ[X]}
    (hr_left : -1 < r) (hr_right : r < 1) (hq0 : q ≠ 0) (hfac : p = (X - C r) * q)
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ q₂ : ℝ[X], p = (X - C r) ^ 2 * q₂ ∧ q₂.natDegree + 1 = q.natDegree ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q₂.eval x := by
  have hroot_q : q.IsRoot r := by
    rw [IsRoot.def]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt q.continuous continuous_const) r hlt
      let ε : ℝ := min (δ / 2) ((1 - r) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hr_right))
      have hmem_ball : r + ε ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have hP := hp (r + ε) ⟨by linarith, by linarith [min_le_right (δ / 2) ((1 - r) / 2)]⟩
      rw [hfac, eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left] at hP
      linarith [mul_neg_of_pos_of_neg hε_pos (hball hmem_ball)]
    · obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const q.continuous) r hgt
      let ε : ℝ := min (δ / 2) ((r - (-1)) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hr_left))
      have hmem_ball : r - ε ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, show r - ε - r = -ε by ring, abs_neg,
          abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have hP := hp (r - ε) ⟨by linarith [min_le_right (δ / 2) ((r - (-1)) / 2)], by linarith⟩
      rw [hfac, eval_mul, eval_sub, eval_X, eval_C, show r - ε - r = -ε by ring] at hP
      linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos) (hball hmem_ball)]
  obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr hroot_q
  have hq₂0 : q₂ ≠ 0 := fun h0 ↦ hq0 (by simp [hq₂, h0])
  have hdeg : q₂.natDegree + 1 = q.natDegree := by
    have hmul := natDegree_mul (X_sub_C_ne_zero r) hq₂0
    rw [← hq₂, natDegree_X_sub_C, add_comm] at hmul; exact hmul.symm
  have hp_fac : p = (X - C r) ^ 2 * q₂ := by rw [hfac, hq₂]; ring
  have hq₂_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, x ≠ r → 0 ≤ q₂.eval x := fun x hx hxr ↦ by
    have hpx := hp x hx
    rw [hp_fac, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hpx
    exact nonneg_of_mul_nonneg_right hpx (sq_pos_of_ne_zero (sub_ne_zero.mpr hxr))
  refine ⟨q₂, hp_fac, hdeg, fun x hx ↦ ?_⟩
  rcases eq_or_ne x r with rfl | hxr
  · exact eval_nonneg_of_eval_nonneg_Ioo_left hr_right fun t ht ↦
      hq₂_ne t ⟨by linarith [ht.1], ht.2.le⟩ (ne_of_gt ht.1)
  · exact hq₂_ne x hx hxr

private lemma exists_quad_factor_of_no_real_root {p : ℝ[X]} (hp0 : p ≠ 0)
    (hdeg_pos : 0 < p.natDegree) (hp_zero : 0 ≤ p.eval 0) (hno : ∀ r : ℝ, ¬ p.IsRoot r) :
    ∃ a b : ℝ, ∃ Q : ℝ[X], p = ((X - C a) ^ 2 + C (b ^ 2)) * Q ∧
      Q.natDegree + 2 = p.natDegree ∧ ∀ x : ℝ, 0 ≤ Q.eval x := by
  have hp_all : ∀ x : ℝ, 0 ≤ p.eval x := fun x ↦ by
    have h0_pos : 0 < p.eval 0 := lt_of_le_of_ne hp_zero (Ne.symm (hno 0))
    by_contra hneg
    push Not at hneg
    rcases le_total 0 x with h0x | hx0
    · obtain ⟨r, _, hr⟩ :=
        intermediate_value_Icc' h0x p.continuous.continuousOn ⟨hneg.le, h0_pos.le⟩
      exact hno r hr
    · obtain ⟨r, _, hr⟩ :=
        intermediate_value_Icc hx0 p.continuous.continuousOn ⟨hneg.le, h0_pos.le⟩
      exact hno r hr
  let p_c : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpc_deg : 0 < p_c.degree := by
    rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective, degree_eq_natDegree hp0]
    exact_mod_cast hdeg_pos
  obtain ⟨z, hz⟩ := Complex.exists_root hpc_deg
  have hpz : aeval z p = 0 := by rwa [aeval_def, ← eval_map]
  have hzim : z.im ≠ 0 := fun him0 ↦ by
    have hz_eq : z = algebraMap ℝ ℂ z.re := Complex.ext rfl him0
    have heval := hpz
    rw [hz_eq, aeval_algebraMap_apply] at heval
    exact hno z.re ((algebraMap ℝ ℂ).injective (heval.trans (map_zero _).symm))
  let q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2)
  have hq_monic : q.Monic := ((monic_X_sub_C z.re).pow 2).add_of_left
    (degree_C_le.trans_lt (by rw [degree_pow, degree_X_sub_C]; decide))
  have hq_deg : q.natDegree = 2 := by
    dsimp [q]; rw [natDegree_add_C, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hq_ne_one : q ≠ 1 := fun h1 ↦ by simpa [hq_deg] using congrArg natDegree h1
  have hdiv_eq := modByMonic_add_div p q
  have hrem_deg : (p %ₘ q).natDegree < 2 := hq_deg ▸ natDegree_modByMonic_lt p hq_monic hq_ne_one
  let R_rem : ℝ[X] := p %ₘ q
  have hR_eq : R_rem = C (R_rem.coeff 0) + C (R_rem.coeff 1) * X := by
    ext m; rcases m with _ | _ | m
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (show R_rem.natDegree < m + 2 by dsimp [R_rem]; omega)]
      simp [coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
  have hqz : aeval z q = 0 := by
    dsimp [q]
    simp only [map_add, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    have hsub : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [show z.re • (1 : ℂ) = (z.re : ℂ) by simp, hsub]; ring_nf; simp [Complex.I_sq]
  have hRz : (R_rem.coeff 0 : ℂ) + (R_rem.coeff 1 : ℂ) * z = 0 := by
    have h := congrArg (aeval z) hdiv_eq
    rw [map_add, map_mul, hqz, zero_mul, add_zero, hpz] at h
    change aeval z R_rem = 0 at h
    rw [hR_eq, map_add, map_mul, aeval_C, aeval_C, aeval_X] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hr₁_zero : R_rem.coeff 1 = 0 := by
    have him := congrArg Complex.im hRz
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, Complex.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_right hzim
  have hr₀_zero : R_rem.coeff 0 = 0 := Complex.ofReal_eq_zero.mp <| by
    rw [hr₁_zero, Complex.ofReal_zero, zero_mul, add_zero] at hRz; exact hRz
  have hp_fac : p = q * (p /ₘ q) := by
    have hR0 : p %ₘ q = 0 := by
      dsimp [R_rem] at hR_eq hr₀_zero hr₁_zero
      rw [hR_eq, hr₀_zero, hr₁_zero, map_zero, zero_mul, add_zero]
    rwa [hR0, zero_add, eq_comm] at hdiv_eq
  let Q : ℝ[X] := p /ₘ q
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hp0 (by rw [hp_fac]; exact mul_eq_zero_of_right q h0)
  have hdeg_Q : Q.natDegree + 2 = p.natDegree := by
    have hp_Q : p = q * Q := hp_fac
    rw [hp_Q, natDegree_mul hq_monic.ne_zero hQ_ne, hq_deg, add_comm]
  refine ⟨z.re, z.im, Q, hp_fac, hdeg_Q, fun x ↦ ?_⟩
  have hprod := hp_all x
  rw [hp_fac, eval_mul] at hprod
  refine nonneg_of_mul_nonneg_right hprod ?_
  dsimp [q]; rw [eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_C]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim)

private lemma hasFeketeDecomp_natDegree_of_eval_nonneg :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n → (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p.eval x) →
      HasFeketeDecomp n p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hn hp
    by_cases hp0 : p = 0
    · exact ⟨0, 0, by simp, Or.inl rfl, by simp [hp0]⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hn
      have hc : 0 ≤ p.coeff 0 := by
        have h0 := hp 0 ⟨by norm_num, zero_le_one⟩
        rwa [hC, eval_C] at h0
      refine ⟨C (Real.sqrt (p.coeff 0)), 0, by simp, Or.inl rfl, ?_⟩
      rw [← C.map_pow, Real.sq_sqrt hc, ← hC]
      ring
    by_cases hroot : ∃ r : ℝ, p.IsRoot r
    · obtain ⟨r, hr⟩ := hroot
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
      have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by simp [hq, h0])
      have hq_deg : q.natDegree + 1 = n := by
        have hmul := natDegree_mul (X_sub_C_ne_zero r) hq0
        rw [← hq, hn, natDegree_X_sub_C, add_comm] at hmul; exact hmul.symm
      rcases le_or_gt r (-1) with hr_le | hr_gt
      · have hq_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q.eval x :=
          eval_nonneg_Icc_of_Ioo_negOne_one fun x hx ↦ by
            have hpx := hp x ⟨hx.1.le, hx.2.le⟩
            rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hpx
            exact nonneg_of_mul_nonneg_right hpx (by linarith [hx.1])
        have hq_fek := ih q.natDegree (by omega) q rfl hq_nn
        rw [show n = 1 + q.natDegree by omega, hq]
        exact (hasFeketeDecomp_X_sub_C_of_le_neg_one hr_le).mul hq_fek
      · rcases lt_or_ge r 1 with hr_lt | hr_ge
        · obtain ⟨q₂, hp_fac, hq₂_deg, hq₂_nn⟩ :=
            exists_sq_factor_of_interior_root_negOne_one hr_gt hr_lt hq0 hq hp
          have hq₂_fek := ih q₂.natDegree (by omega) q₂ rfl hq₂_nn
          have hsq_fek : HasFeketeDecomp 2 ((X - C r) ^ 2) :=
            ⟨X - C r, 0, by rw [natDegree_X_sub_C]; decide, Or.inl rfl, by ring⟩
          rw [show n = 2 + q₂.natDegree by omega, hp_fac]
          exact hsq_fek.mul hq₂_fek
        · have hp_fac : p = (C r - X) * (-q) := by rw [hq]; ring
          have hnq_deg : (-q).natDegree + 1 = n := by rwa [natDegree_neg]
          have hnq_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (-q).eval x :=
            eval_nonneg_Icc_of_Ioo_negOne_one fun x hx ↦ by
              have hpx := hp x ⟨hx.1.le, hx.2.le⟩
              rw [hp_fac, eval_mul, eval_sub, eval_C, eval_X] at hpx
              exact nonneg_of_mul_nonneg_right hpx (by linarith [hx.2])
          have hnq_fek := ih (-q).natDegree (by omega) (-q) rfl hnq_nn
          rw [show n = 1 + (-q).natDegree by omega, hp_fac]
          exact (hasFeketeDecomp_C_sub_X_of_one_le hr_ge).mul hnq_fek
    · push Not at hroot
      obtain ⟨a, b, Q, hp_fac, hQ_deg, hQ_nn⟩ :=
        exists_quad_factor_of_no_real_root hp0 (hn ▸ hn_pos)
          (hp 0 ⟨by norm_num, zero_le_one⟩) hroot
      have hQ_fek := ih Q.natDegree (by omega) Q rfl fun x _ ↦ hQ_nn x
      rw [show n = 2 + Q.natDegree by omega, hp_fac]
      exact (hasFeketeDecomp_quad_factor a b).mul hQ_fek

/-- **Powers–Reznick / Fekete representation on `[-1, 1]`**: every univariate polynomial `p : ℝ[X]`
of degree at most `d` satisfying `0 ≤ p.eval x` for all `x ∈ [-1, 1]` admits a representation
`p = f ^ 2 + (1 - X ^ 2) * g ^ 2` with `f.natDegree ≤ d`, `g.natDegree ≤ d - 1`, `g = 0` when
`d = 0`, and `g = 0 ∨ g.natDegree + 1 ≤ d`. -/
theorem exists_fekete_sq_add_one_sub_X_sq_mul_sq {d : ℕ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ d) (hnonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ f g : ℝ[X], f.natDegree ≤ d ∧ g.natDegree ≤ d - 1 ∧
      (d = 0 → g = 0) ∧ (g = 0 ∨ g.natDegree + 1 ≤ d) ∧
      p = f ^ 2 + (1 - X ^ 2) * g ^ 2 := by
  obtain ⟨f, g, hf, hg, hp⟩ :=
    (hasFeketeDecomp_natDegree_of_eval_nonneg p.natDegree p rfl hnonneg).mono hdeg
  refine ⟨f, g, hf, ?_, ?_, hg, hp⟩
  · rcases hg with rfl | hg_deg
    · simp
    · omega
  · rintro rfl
    rcases hg with rfl | hg_deg
    · rfl
    · omega

end Fekete

/-! ### 2. Functional-analytic pillars (`\label{thm:rieszextension}`, `\label{thm:rieszmarkov}`,
`\label{thm:BLT}`, `\label{thm:stoneweierstrass}`) -/

section FunctionalAnalyticPillars

/-- **Marcel Riesz positive linear extension theorem**: if `F` is a subspace and `K` is a pointed
convex cone in a real vector space `E` satisfying `E = K + F`, then any linear functional
`φ : F →ₗ[ℝ] ℝ` that is nonnegative on `K ∩ F` extends to a linear functional `ψ : E →ₗ[ℝ] ℝ`
agreeing with `φ` on `F` and nonnegative on `K`. -/
theorem riesz_extension_cone_subspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Submodule ℝ E) (K : PointedCone ℝ E)
    (hsum : ∀ x : E, ∃ k ∈ K, ∃ y ∈ F, x = k + y)
    (φ : F →ₗ[ℝ] ℝ) (hφ : ∀ y : F, (y : E) ∈ K → 0 ≤ φ y) :
    ∃ ψ : E →ₗ[ℝ] ℝ, (∀ x : F, ψ x = φ x) ∧ ∀ y ∈ K, 0 ≤ ψ y := by
  let f_pmap : E →ₗ.[ℝ] ℝ := ⟨F, φ⟩
  have hdense : ∀ x : E, ∃ y : f_pmap.domain, (y : E) + x ∈ K := fun x ↦ by
    obtain ⟨k, hk, y, hy, rfl⟩ := hsum x
    refine ⟨⟨-y, F.neg_mem hy⟩, ?_⟩
    have heq : (-y : E) + (k + y) = k := by abel
    rwa [heq]
  exact riesz_extension K f_pmap hφ hdense

/-- **Riesz–Markov–Kakutani representation on compact Hausdorff spaces**: every positive continuous
linear functional `ψ : C(X, ℝ) →L[ℝ] ℝ` on a compact Hausdorff Borel space `X` is represented by a
unique regular Borel measure `μ` via `ψ f = ∫ x, f x ∂μ`. -/
theorem existsUnique_regular_measure_of_positive_continuousLinearMap
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (ψ : C(X, ℝ) →L[ℝ] ℝ) (hψ : ∀ f : C(X, ℝ), (∀ x : X, 0 ≤ f x) → 0 ≤ ψ f) :
    ∃! μ : Measure X, μ.Regular ∧ ∀ f : C(X, ℝ), ψ f = ∫ x, f x ∂μ := by
  obtain ⟨μ, hreg, hint⟩ := LinearMap.exists_regular_integral_eq ψ.toLinearMap fun f hf ↦ hψ f hf
  refine ⟨μ, ⟨hreg, fun f ↦ (hint f).symm⟩, fun ν ⟨hν_reg, hν_int⟩ ↦ ?_⟩
  have : μ.Regular := hreg
  have : ν.Regular := hν_reg
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  calc
    ∫ x, f x ∂ν = ψ f.toContinuousMap := (hν_int f.toContinuousMap).symm
    _ = ∫ x, f x ∂μ := (hint f.toContinuousMap).symm

/-- **Bounded Linear Transformation (B.L.T.) theorem**: every continuous linear map
`T : V₁ →L[ℝ] V₂` from a real normed space `V₁` to a complete real normed space `V₂` extends
uniquely to a continuous linear map `T_ext : UniformSpace.Completion V₁ →L[ℝ] V₂` agreeing with
`T` on `V₁` and satisfying `‖T_ext‖ = ‖T‖`. -/
theorem bounded_linear_extension_completion
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [CompleteSpace V₂]
    (T : V₁ →L[ℝ] V₂) :
    ∃! T_ext : UniformSpace.Completion V₁ →L[ℝ] V₂,
      (∀ v : V₁, T_ext v = T v) ∧ ‖T_ext‖ = ‖T‖ := by
  let T_ext : UniformSpace.Completion V₁ →L[ℝ] V₂ := T.fromCompletion
  have hnorm_le : ‖T_ext‖ ≤ ‖T‖ := by
    refine T_ext.opNorm_le_bound (norm_nonneg T) fun x ↦ ?_
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih v =>
      simpa only [T_ext, ContinuousLinearMap.fromCompletion_apply_coe,
        UniformSpace.Completion.norm_coe] using T.le_opNorm v
  have hnorm_ge : ‖T‖ ≤ ‖T_ext‖ := by
    refine T.opNorm_le_bound (norm_nonneg T_ext) fun v ↦ ?_
    calc
      ‖T v‖ = ‖T_ext (v : UniformSpace.Completion V₁)‖ := by
        rw [ContinuousLinearMap.fromCompletion_apply_coe]
      _ ≤ ‖T_ext‖ * ‖(v : UniformSpace.Completion V₁)‖ := T_ext.le_opNorm v
      _ = ‖T_ext‖ * ‖v‖ := by rw [UniformSpace.Completion.norm_coe]
  refine ⟨T_ext, ⟨T.fromCompletion_apply_coe, le_antisymm hnorm_le hnorm_ge⟩,
    fun S ⟨hS_eq, _⟩ ↦ ?_⟩
  exact (T.fromCompletion_unique S fun v ↦ (hS_eq v).symm).symm

/-- **Stone–Weierstrass polynomial density on `[a, b]`**: for `a < b`, polynomial evaluation embeds
`ℝ[X]` injectively onto a dense subspace of `C(Set.Icc a b, ℝ)`. -/
theorem dense_polynomials_continuousMap_Icc {a b : ℝ} (hab : a < b) :
    Function.Injective (MeasureTheory.polyToContinuousMapIcc a b) ∧
      DenseRange (MeasureTheory.polyToContinuousMapIcc a b) :=
  ⟨MeasureTheory.polyToContinuousMapIcc_injective hab,
    MeasureTheory.denseRange_polyToContinuousMapIcc a b⟩

end FunctionalAnalyticPillars

/-! ### 3. Univariate and product-measure moment extension (`\label{prop:measureextension}`) -/

section MeasureExtension

open Polynomial

/-- `momentMatrixOneD d v` coincides with
`MeasureTheory.truncMomentMatrix d (momentVecExtend d v) 1`. -/
theorem momentMatrixOneD_eq_truncMomentMatrix (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    momentMatrixOneD d v = MeasureTheory.truncMomentMatrix d (momentVecExtend d v) 1 := by
  ext m n
  rw [momentMatrixOneD_apply, MeasureTheory.truncMomentMatrix_apply]
  simp only [natDegree_one, zero_add, Finset.range_one, Finset.sum_singleton,
    AddMonoidAlgebra.coeff_one_zero, one_mul]
  exact (momentVecExtend_of_lt v (by omega)).symm

/-- For `d = k + 1`, `localizingMatrixBoxOneD (k + 1) v` coincides with
`MeasureTheory.truncMomentMatrix k (momentVecExtend (k + 1) v) (1 - X ^ 2)`. -/
theorem localizingMatrixBoxOneD_succ_eq_truncMomentMatrix (k : ℕ)
    (v : Fin (2 * (k + 1) + 1) → ℝ) :
    localizingMatrixBoxOneD (k + 1) v =
      MeasureTheory.truncMomentMatrix k (momentVecExtend (k + 1) v) (1 - X ^ 2) := by
  ext m n
  rw [localizingMatrixBoxOneD_apply, MeasureTheory.truncMomentMatrix_one_sub_X_sq_apply,
    momentVecExtend_of_lt v (by omega), momentVecExtend_of_lt v (by omega)]

/-- **Positivity of the truncated univariate moment functional via the Fekete representation**: if
`momentMatrixOneD d v` and `localizingMatrixBoxOneD d v` are positive semidefinite, then for every
polynomial `q : ℝ[X]` of degree at most `d` satisfying `0 ≤ q.eval x` on `[-1, 1]`, the truncated
moment functional `∑ k : Fin (d + 1), q.coeff k * v ⟨k, by omega⟩` is nonnegative. -/
theorem momentLinear_nonneg_of_fekete {d : ℕ} {v : Fin (2 * d + 1) → ℝ}
    (hM0 : (momentMatrixOneD d v).PosSemidef)
    (hM1 : (localizingMatrixBoxOneD d v).PosSemidef)
    {q : ℝ[X]} (hdeg : q.natDegree ≤ d)
    (hnonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q.eval x) :
    0 ≤ ∑ k : Fin (d + 1), q.coeff k * v ⟨k, by omega⟩ := by
  obtain ⟨f, g, hf, hg_sub, hg0, _, hq⟩ := exists_fekete_sq_add_one_sub_X_sq_mul_sq hdeg hnonneg
  have hsum_eq : (∑ k : Fin (d + 1), q.coeff k * v ⟨k, by omega⟩) =
      momentLinearMap (momentVecExtend d v) q := by
    have hsub : q.support ⊆ Finset.range (d + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hdeg))
    rw [momentLinearMap_def,
      Finset.sum_subset hsub fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul],
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [momentVecExtend_of_lt v (by omega)]
  rw [hsum_eq, hq, map_add]
  have hf_nn : 0 ≤ momentLinearMap (momentVecExtend d v) (f ^ 2) := by
    have hquad : dotProduct (fun i : Fin (d + 1) ↦ f.coeff i)
        ((momentMatrixOneD d v).mulVec (fun i : Fin (d + 1) ↦ f.coeff i)) =
        momentLinearMap (momentVecExtend d v) (f ^ 2) := by
      rw [momentMatrixOneD_eq_truncMomentMatrix d v,
        MeasureTheory.dotProduct_coeff_mulVec_truncMomentMatrix (momentVecExtend d v) 1 hf,
        one_mul]
    rw [← hquad]
    simpa only [star_trivial] using
      hM0.dotProduct_mulVec_nonneg (fun i : Fin (d + 1) ↦ f.coeff i)
  have hg_nn : 0 ≤ momentLinearMap (momentVecExtend d v) ((1 - X ^ 2) * g ^ 2) := by
    rcases d with _ | m
    · simp [hg0 rfl]
    · have hgm : g.natDegree ≤ m := by simpa using hg_sub
      have hquad : dotProduct (fun i : Fin (m + 1) ↦ g.coeff i)
          ((localizingMatrixBoxOneD (m + 1) v).mulVec (fun i : Fin (m + 1) ↦ g.coeff i)) =
          momentLinearMap (momentVecExtend (m + 1) v) ((1 - X ^ 2) * g ^ 2) := by
        rw [localizingMatrixBoxOneD_succ_eq_truncMomentMatrix m v,
          MeasureTheory.dotProduct_coeff_mulVec_truncMomentMatrix
            (momentVecExtend (m + 1) v) (1 - X ^ 2) hgm]
      rw [← hquad]
      simpa only [star_trivial] using
        hM1.dotProduct_mulVec_nonneg (fun i : Fin (m + 1) ↦ g.coeff i)
  exact add_nonneg hf_nn hg_nn

/-- Positive semidefiniteness of `momentMatrixOneD d v` and `localizingMatrixBoxOneD d v` is
equivalent to `MeasureTheory.IsTruncIntervalMomentPSD (-1) 1 d (momentVecExtend d v)`. -/
theorem isTruncIntervalMomentPSD_momentVecExtend_iff (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    MeasureTheory.IsTruncIntervalMomentPSD (-1) 1 d (momentVecExtend d v) ↔
      (momentMatrixOneD d v).PosSemidef ∧ (localizingMatrixBoxOneD d v).PosSemidef := by
  rw [MeasureTheory.isTruncIntervalMomentPSD_negOne_one_iff,
    ← momentMatrixOneD_eq_truncMomentMatrix d v]
  rcases d with _ | k
  · refine ⟨fun ⟨h0, _⟩ ↦ ⟨h0, posSemidef_localizingMatrixBoxOneD_zero v⟩,
      fun ⟨h0, _⟩ ↦ ⟨h0, fun h1 ↦ by omega⟩⟩
  · change (_ ∧ (1 ≤ k + 1 →
        (MeasureTheory.truncMomentMatrix k (momentVecExtend (k + 1) v) (1 - X ^ 2)).PosSemidef)) ↔ _
    rw [← localizingMatrixBoxOneD_succ_eq_truncMomentMatrix k v]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1 (Nat.succ_pos k)⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, fun _ ↦ h1⟩⟩

/-- **Univariate truncated moment extension on `[-1, 1]`**: if `momentMatrixOneD d v` and
`localizingMatrixBoxOneD d v` are positive semidefinite, there exists a finite regular Borel
measure `m` supported on `[-1, 1]` (`IsUnitIntervalMeasure m`) with total mass `v 0` matching all
moments `v k` for `k : Fin (2 * d + 1)`. -/
theorem exists_unitIntervalMeasure_of_posSemidef {d : ℕ} {v : Fin (2 * d + 1) → ℝ}
    (hM0 : (momentMatrixOneD d v).PosSemidef)
    (hM1 : (localizingMatrixBoxOneD d v).PosSemidef) :
    ∃ m : Measure ℝ, IsUnitIntervalMeasure m ∧
      m Set.univ = ENNReal.ofReal (v 0) ∧
      m (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal (v 0) ∧
      (∀ k : Fin (2 * d + 1), ∫ x : ℝ, x ^ k.1 ∂m = v k) ∧
      (∀ k : Fin (2 * d + 1), ∫ x in Set.Icc (-1 : ℝ) 1, x ^ k.1 ∂m = v k) := by
  have hpsd : MeasureTheory.IsTruncIntervalMomentPSD (-1) 1 d (momentVecExtend d v) :=
    (isTruncIntervalMomentPSD_momentVecExtend_iff d v).mpr ⟨hM0, hM1⟩
  obtain ⟨m, hfin, hreg, hsupp, huniv, hmom, hset⟩ :=
    MeasureTheory.exists_measure_Icc_of_isTruncIntervalMomentPSD (by norm_num : (-1 : ℝ) < 1) hpsd
  have hm_unit : IsUnitIntervalMeasure m := isUnitIntervalMeasure_iff.mpr ⟨hfin, hreg, hsupp⟩
  have hv0 : momentVecExtend d v 0 = v 0 := momentVecExtend_coe v 0
  rw [hv0] at huniv
  refine ⟨m, hm_unit, huniv, hm_unit.measure_univ_eq.symm.trans huniv,
    fun k ↦ (hmom k.1 (by omega)).trans (momentVecExtend_coe v k),
    fun k ↦ (hset k.1 (by omega)).trans (momentVecExtend_coe v k)⟩

/-- **`D`-dimensional product-measure extension on `[-1, 1]^D`**: given truncated moment vectors
`μ : Fin D → Fin (2 * d + 1) → ℝ` with `μ i 0 = 1`, `(momentMatrixOneD d (μ i)).PosSemidef`, and
`(localizingMatrixBoxOneD d (μ i)).PosSemidef` for every `i : Fin D`, there exist regular Borel
probability measures `m : Fin D → Measure ℝ` supported on `[-1, 1]` whose product measure
`Measure.pi m` is a regular Borel probability measure supported on `hypercube D` satisfying
`Measure.pi m (hypercube D) = 1` and matching all product moments `∏ i, μ i` up to degree `2 * d`
(and in particular up to degree `d`) in each coordinate. -/
theorem exists_product_measure_of_momentMatrixOneD_posSemidef (D d : ℕ)
    (μ : Fin D → Fin (2 * d + 1) → ℝ) (h0 : ∀ i : Fin D, μ i 0 = 1)
    (hM0 : ∀ i : Fin D, (momentMatrixOneD d (μ i)).PosSemidef)
    (hM1 : ∀ i : Fin D, (localizingMatrixBoxOneD d (μ i)).PosSemidef) :
    ∃ m : Fin D → Measure ℝ,
      (∀ i : Fin D, IsUnitIntervalMeasure (m i)) ∧
      (∀ i : Fin D, IsProbabilityMeasure (m i)) ∧
      IsProbabilityMeasure (Measure.pi m) ∧
      (Measure.pi m).Regular ∧
      Measure.pi m (hypercube D)ᶜ = 0 ∧
      Measure.pi m (hypercube D) = 1 ∧
      (∀ n : Fin D → ℕ, (∀ i, n i ≤ 2 * d) →
        ∫ x in hypercube D, (∏ i, x i ^ n i) ∂(Measure.pi m) =
          ∏ i, momentVecExtend d (μ i) (n i)) ∧
      (∀ (n : Fin D → ℕ) (hn : ∀ i, n i ≤ d),
        ∫ x in hypercube D, (∏ i, x i ^ n i) ∂(Measure.pi m) =
          ∏ i, μ i ⟨n i, by have := hn i; omega⟩) := by
  have hex : ∀ i : Fin D, ∃ mi : Measure ℝ, IsUnitIntervalMeasure mi ∧
      mi Set.univ = 1 ∧ ∀ k : Fin (2 * d + 1), ∫ x : ℝ, x ^ k.1 ∂mi = μ i k := fun i ↦ by
    obtain ⟨mi, hmi_unit, huniv, _, hmom, _⟩ :=
      exists_unitIntervalMeasure_of_posSemidef (hM0 i) (hM1 i)
    rw [h0 i, ENNReal.ofReal_one] at huniv
    exact ⟨mi, hmi_unit, huniv, hmom⟩
  choose m hm_unit hm_univ hm_mom using hex
  have hm_prob : ∀ i : Fin D, IsProbabilityMeasure (m i) := fun i ↦ ⟨hm_univ i⟩
  have hm_reg : ∀ i : Fin D, (m i).Regular := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm_unit i)).2.1
  have hpi_prob : IsProbabilityMeasure (Measure.pi m) := inferInstance
  have hpi_reg : (Measure.pi m).Regular := inferInstance
  have hpi_compl : Measure.pi m (hypercube D)ᶜ = 0 := measure_pi_compl_hypercube_eq_zero hm_unit
  have hpi_box : Measure.pi m (hypercube D) = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_hypercube D)).mp hpi_compl
  have hpi_mom2d : ∀ n : Fin D → ℕ, (∀ i, n i ≤ 2 * d) →
      ∫ x in hypercube D, (∏ i, x i ^ n i) ∂(Measure.pi m) =
        ∏ i, momentVecExtend d (μ i) (n i) := fun n hn ↦ by
    rw [restrict_hypercube_measure_pi_eq hm_unit,
      MeasureTheory.integral_fintype_prod_eq_prod (fun (i : Fin D) (t : ℝ) ↦ t ^ n i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hk : n i < 2 * d + 1 := by have := hn i; omega
    rw [momentVecExtend_of_lt (μ i) hk]
    exact hm_mom i ⟨n i, hk⟩
  refine ⟨m, hm_unit, hm_prob, hpi_prob, hpi_reg, hpi_compl, hpi_box, hpi_mom2d, fun n hn ↦ ?_⟩
  rw [hpi_mom2d n fun i ↦ (hn i).trans (by omega)]
  exact Finset.prod_congr rfl fun i _ ↦ momentVecExtend_of_lt (μ i) (by have := hn i; omega)

/-- **Mixture extension for feasible product-moment parameters**: every `μ` satisfying
`IsMomentReformFeasible D d L μ` is realized by unit-interval factor measures
`m : Fin L → Fin D → Measure ℝ` whose product mixture `∑ l, Measure.pi (m l)` belongs to
`measureMixtureSet D L` and maps under `momentMapζ d` to `prodMomentMap d μ`. -/
theorem exists_measureMixture_of_isMomentReformFeasible {D d L : ℕ}
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d L μ) :
    ∃ m : Fin L → Fin D → Measure ℝ,
      (∀ l i, IsUnitIntervalMeasure (m l i)) ∧
      (∀ l i, m l i (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal (μ l i 0)) ∧
      (∀ l i (k : Fin (2 * d + 1)), ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k.1 ∂(m l i) = μ l i k) ∧
      (∑ l : Fin L, Measure.pi (m l)) ∈ measureMixtureSet D L ∧
      momentMapζ d (∑ l : Fin L, Measure.pi (m l)) = prodMomentMap d μ := by
  obtain ⟨hpsd, hsum⟩ := isMomentReformFeasible_iff.mp hμ
  have hex : ∀ (l : Fin L) (i : Fin D), ∃ mli : Measure ℝ,
      IsUnitIntervalMeasure mli ∧
      mli (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal (μ l i 0) ∧
      ∀ k : Fin (2 * d + 1), ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k.1 ∂mli = μ l i k := fun l i ↦ by
    obtain ⟨mli, hunit, _, hIcc, _, hset⟩ :=
      exists_unitIntervalMeasure_of_posSemidef (hpsd l i).1 (hpsd l i).2
    exact ⟨mli, hunit, hIcc, hset⟩
  choose m hm_unit hm_Icc hm_mom using hex
  have hfin : ∀ l i, IsFiniteMeasure (m l i) := fun l i ↦
    (isUnitIntervalMeasure_iff.mp (hm_unit l i)).1
  have hsum_apply : ∀ (s : Finset (Fin L)) (t : Set (Fin D → ℝ)),
      (∑ l ∈ s, Measure.pi (m l)) t = ∑ l ∈ s, Measure.pi (m l) t := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  have hmass : (∑ l : Fin L, Measure.pi (m l)) (hypercube D) = 1 := by
    rw [hsum_apply]
    have hpi : ∀ l : Fin L, Measure.pi (m l) (hypercube D) =
        ENNReal.ofReal (∏ i : Fin D, μ l i 0) := fun l ↦ by
      rw [hypercube_def, Measure.pi_pi]
      calc
        ∏ i : Fin D, m l i (Set.Icc (-1 : ℝ) 1)
          = ∏ i : Fin D, ENNReal.ofReal (μ l i 0) :=
              Finset.prod_congr rfl fun i _ ↦ hm_Icc l i
        _ = ENNReal.ofReal (∏ i : Fin D, μ l i 0) :=
              (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
                moment_zero_nonneg_of_posSemidef_momentMatrixOneD (hpsd l i).1).symm
    simp_rw [hpi]
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦
      Finset.prod_nonneg fun i _ ↦
        moment_zero_nonneg_of_posSemidef_momentMatrixOneD (hpsd l i).1,
      hsum, ENNReal.ofReal_one]
  have hmem : (∑ l : Fin L, Measure.pi (m l)) ∈ measureMixtureSet D L :=
    mem_measureMixtureSet_iff.mpr ⟨m, hm_unit, rfl, hmass⟩
  have hζ : momentMapζ d (∑ l : Fin L, Measure.pi (m l)) = prodMomentMap d μ := by
    ext α
    rw [momentMapζ_sum_pi_eq hm_unit α, prodMomentMap_apply]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    exact hm_mom l i ⟨α.1 i, by have := (Finsupp.le_degree i α.1).trans α.2; omega⟩
  exact ⟨m, hm_unit, hm_Icc, hm_mom, hmem, hζ⟩

end MeasureExtension

/-! ### 4. Surjectivity of the truncated moment map (`\label{prop:eqsets}`) -/

section TVMetricAndMomentMap

/-- `momentMapζ d` maps `measureMixtureSet D L` into `momentImageSet D d L`. -/
theorem mapsTo_momentMapζ_measureMixtureSet (D d L : ℕ) :
    Set.MapsTo (momentMapζ d) (measureMixtureSet D L) (momentImageSet D d L) :=
  fun _ hν ↦ momentMapζ_mem_momentImageSet hν

/-- **Surjectivity of `momentMapζ d` from `measureMixtureSet D L` onto `momentImageSet D d L`**. -/
theorem surjOn_momentMapζ_measureMixtureSet (D d L : ℕ) :
    Set.SurjOn (momentMapζ d) (measureMixtureSet D L) (momentImageSet D d L) := by
  rintro y hy
  obtain ⟨μ, hμ, rfl⟩ := mem_momentImageSet_iff.mp hy
  obtain ⟨m, _, _, _, hmem, hζ⟩ := exists_measureMixture_of_isMomentReformFeasible hμ
  exact ⟨∑ l : Fin L, Measure.pi (m l), hmem, hζ⟩

/-- The image of `measureMixtureSet D L` under `momentMapζ d` equals `momentImageSet D d L`. -/
theorem image_momentMapζ_measureMixtureSet (D d L : ℕ) :
    momentMapζ d '' measureMixtureSet D L = momentImageSet D d L :=
  Set.Subset.antisymm
    (Set.mapsTo_iff_image_subset.mp (mapsTo_momentMapζ_measureMixtureSet D d L))
    (surjOn_momentMapζ_measureMixtureSet D d L)

/-- `momentMapζTV d` maps `measureMixtureTVSet D L` into `momentImageSet D d L`. -/
theorem mapsTo_momentMapζTV_measureMixtureTVSet (D d L : ℕ) :
    Set.MapsTo (momentMapζTV d) (measureMixtureTVSet D L) (momentImageSet D d L) := by
  intro μ hμ
  rw [momentMapζTV_def]
  exact momentMapζ_mem_momentImageSet (mem_measureMixtureTVSet_iff.mp hμ)

/-- **Surjectivity of `momentMapζTV d` from `measureMixtureTVSet D L` onto
`momentImageSet D d L`**. -/
theorem surjOn_momentMapζTV_measureMixtureTVSet (D d L : ℕ) :
    Set.SurjOn (momentMapζTV d) (measureMixtureTVSet D L) (momentImageSet D d L) := by
  intro y hy
  obtain ⟨ν, hν, hζ⟩ := surjOn_momentMapζ_measureMixtureSet D d L hy
  have hmix : IsProductMeasureMixture D L ν := mem_measureMixtureSet_iff.mp hν
  refine ⟨hmix.toTVFiniteMeasure, ?_, ?_⟩
  · rw [mem_measureMixtureTVSet_iff, hmix.toTVFiniteMeasure_measure]
    exact hν
  · rw [momentMapζTV_def, hmix.toTVFiniteMeasure_measure]
    exact hζ

/-- The image of `measureMixtureTVSet D L` under `momentMapζTV d` equals `momentImageSet D d L`. -/
theorem image_momentMapζTV_measureMixtureTVSet (D d L : ℕ) :
    momentMapζTV d '' measureMixtureTVSet D L = momentImageSet D d L :=
  Set.Subset.antisymm
    (Set.mapsTo_iff_image_subset.mp (mapsTo_momentMapζTV_measureMixtureTVSet D d L))
    (surjOn_momentMapζTV_measureMixtureTVSet D d L)

end TVMetricAndMomentMap

/-! ### 5. Equivalence between moment-image and measure-mixture problems
(`\label{cor:equivproblem}`) -/

section EquivProblemCorollary

/-- When `p.totalDegree ≤ d`, the set of objective values of `measurePolyObj p` over
`measureMixtureSet D L` equals the set of objective values of `momentImageObj p` over
`momentImageSet D d L`. -/
theorem image_measurePolyObj_eq_image_momentImageObj {D d L : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) :
    measurePolyObj p '' measureMixtureSet D L = momentImageObj p '' momentImageSet D d L := by
  rw [← image_momentMapζ_measureMixtureSet D d L, ← Set.image_comp]
  refine Set.image_congr fun ν hν ↦ ?_
  have : IsFiniteMeasure ν := (mem_measureMixtureSet_iff.mp hν).isFiniteMeasure
  exact (momentImageObj_momentMapζ_eq hp ν).symm

/-- For every `D, L : ℕ` and `p : MvPolynomial (Fin D) ℝ`,
`measurePolyObj p '' measureMixtureSet D L` is bounded below by `polyMinValue D p`. -/
theorem bddBelow_image_measurePolyObj (D L : ℕ) (p : MvPolynomial (Fin D) ℝ) :
    BddBelow (measurePolyObj p '' measureMixtureSet D L) :=
  ⟨polyMinValue D p, by rintro _ ⟨ν, hν, rfl⟩; exact polyMinValue_le_measurePolyObj hν⟩

/-- When `p.totalDegree ≤ d`, `momentImageObj p '' momentImageSet D d L` is bounded below by
`polyMinValue D p`. -/
theorem bddBelow_image_momentImageObj {D d L : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) :
    BddBelow (momentImageObj p '' momentImageSet D d L) := by
  rw [← image_measurePolyObj_eq_image_momentImageObj hp]
  exact bddBelow_image_measurePolyObj D L p

/-- **Equal global minimum values of the measure-mixture and moment-image optimization problems**:
for `p.totalDegree ≤ d`, `measurePolyObj p` on `measureMixtureSet D L` and `momentImageObj p` on
`momentImageSet D d L` have identical infima. -/
theorem sInf_measurePolyObj_eq_sInf_momentImageObj {D d L : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) :
    sInf (measurePolyObj p '' measureMixtureSet D L) =
      sInf (momentImageObj p '' momentImageSet D d L) :=
  congrArg sInf (image_measurePolyObj_eq_image_momentImageObj hp)

/-- Total-variation metric counterpart of `sInf_measurePolyObj_eq_sInf_momentImageObj` on
`measureMixtureTVSet D L`. -/
theorem sInf_measurePolyObj_TV_eq_sInf_momentImageObj {D d L : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) :
    sInf ((fun η : TVFiniteMeasure (Fin D → ℝ) ↦ measurePolyObj p η.measure) ''
      measureMixtureTVSet D L) =
      sInf (momentImageObj p '' momentImageSet D d L) := by
  have himg : ((fun η : TVFiniteMeasure (Fin D → ℝ) ↦ measurePolyObj p η.measure) ''
      measureMixtureTVSet D L) = measurePolyObj p '' measureMixtureSet D L := by
    ext r
    constructor
    · rintro ⟨η, hη, rfl⟩
      exact ⟨η.measure, mem_measureMixtureTVSet_iff.mp hη, rfl⟩
    · rintro ⟨ν, hν, rfl⟩
      have hmix : IsProductMeasureMixture D L ν := mem_measureMixtureSet_iff.mp hν
      refine ⟨hmix.toTVFiniteMeasure, ?_, ?_⟩
      · rw [mem_measureMixtureTVSet_iff, hmix.toTVFiniteMeasure_measure]
        exact hν
      · dsimp only
        rw [hmix.toTVFiniteMeasure_measure]
  rw [himg, sInf_measurePolyObj_eq_sInf_momentImageObj hp]

/-- **Global minimizer correspondence along `momentMapζ`**: for `p.totalDegree ≤ d` and
`ν ∈ measureMixtureSet D L`, `ν` is a global minimizer of `measurePolyObj p` on
`measureMixtureSet D L` if and only if `momentMapζ d ν` is a global minimizer of
`momentImageObj p` on `momentImageSet D d L`. -/
theorem isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet {D d L : ℕ}
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d) {ν : Measure (Fin D → ℝ)}
    (hν : ν ∈ measureMixtureSet D L) :
    IsMinOn (measurePolyObj p) (measureMixtureSet D L) ν ↔
      IsMinOn (momentImageObj p) (momentImageSet D d L) (momentMapζ d ν) := by
  have : IsFiniteMeasure ν := (mem_measureMixtureSet_iff.mp hν).isFiniteMeasure
  simp only [isMinOn_iff]
  refine ⟨fun hmin y hy ↦ ?_, fun hmin ν' hν' ↦ ?_⟩
  · obtain ⟨ν', hν', rfl⟩ := surjOn_momentMapζ_measureMixtureSet D d L hy
    have : IsFiniteMeasure ν' := (mem_measureMixtureSet_iff.mp hν').isFiniteMeasure
    rw [momentImageObj_momentMapζ_eq hp ν, momentImageObj_momentMapζ_eq hp ν']
    exact hmin ν' hν'
  · have : IsFiniteMeasure ν' := (mem_measureMixtureSet_iff.mp hν').isFiniteMeasure
    rw [← momentImageObj_momentMapζ_eq hp ν, ← momentImageObj_momentMapζ_eq hp ν']
    exact hmin (momentMapζ d ν') (momentMapζ_mem_momentImageSet hν')

/-- Total-variation metric counterpart of `isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet`
on `measureMixtureTVSet D L`. -/
theorem isMinOn_measureMixtureTVSet_iff_isMinOn_momentImageSet {D d L : ℕ}
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d) {η : TVFiniteMeasure (Fin D → ℝ)}
    (hη : η ∈ measureMixtureTVSet D L) :
    IsMinOn (fun ξ : TVFiniteMeasure (Fin D → ℝ) ↦ measurePolyObj p ξ.measure)
        (measureMixtureTVSet D L) η ↔
      IsMinOn (momentImageObj p) (momentImageSet D d L) (momentMapζTV d η) := by
  rw [momentMapζTV_def,
    ← isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet hp (mem_measureMixtureTVSet_iff.mp hη)]
  simp only [isMinOn_iff]
  refine ⟨fun h ν' hν' ↦ ?_, fun h ξ hξ ↦ h ξ.measure (mem_measureMixtureTVSet_iff.mp hξ)⟩
  have hmix : IsProductMeasureMixture D L ν' := mem_measureMixtureSet_iff.mp hν'
  have hmem : hmix.toTVFiniteMeasure ∈ measureMixtureTVSet D L := by
    rw [mem_measureMixtureTVSet_iff, hmix.toTVFiniteMeasure_measure]
    exact hν'
  simpa only [hmix.toTVFiniteMeasure_measure] using h hmix.toTVFiniteMeasure hmem

/-- For every `y ∈ momentImageSet D d L`, the fiber
`{η ∈ measureMixtureTVSet D L | momentMapζTV d η = y}` is nonempty. -/
theorem preimage_momentMapζTV_nonempty_of_mem_momentImageSet {D d L : ℕ}
    {y : SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ} (hy : y ∈ momentImageSet D d L) :
    {η ∈ measureMixtureTVSet D L | momentMapζTV d η = y}.Nonempty := by
  obtain ⟨η, hη, hζ⟩ := surjOn_momentMapζTV_measureMixtureTVSet D d L hy
  exact ⟨η, hη, hζ⟩

/-- **Local minimum pullback along `momentMapζTV`**: if `p.totalDegree ≤ d` and
`y ∈ momentImageSet D d L` is a local minimum of `momentImageObj p` on `momentImageSet D d L`,
then the fiber `{η ∈ measureMixtureTVSet D L | momentMapζTV d η = y}` is nonempty and every
`η` in that fiber is a local minimum of `ξ ↦ measurePolyObj p ξ.measure` on
`measureMixtureTVSet D L` in the total-variation metric topology. -/
theorem isLocalMinOn_measureMixtureTVSet_of_isLocalMinOn_momentImageSet {D d L : ℕ}
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {y : SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ} (hy : y ∈ momentImageSet D d L)
    (hloc : IsLocalMinOn (momentImageObj p) (momentImageSet D d L) y) :
    {η ∈ measureMixtureTVSet D L | momentMapζTV d η = y}.Nonempty ∧
      ∀ η ∈ measureMixtureTVSet D L, momentMapζTV d η = y →
        IsLocalMinOn (fun ξ : TVFiniteMeasure (Fin D → ℝ) ↦ measurePolyObj p ξ.measure)
          (measureMixtureTVSet D L) η := by
  refine ⟨preimage_momentMapζTV_nonempty_of_mem_momentImageSet hy, fun η hη hηy ↦ ?_⟩
  have htend : Filter.Tendsto (momentMapζTV d) (nhdsWithin η (measureMixtureTVSet D L))
      (nhdsWithin y (momentImageSet D d L)) := by
    rw [← hηy]
    exact continuous_momentMapζTV.continuousWithinAt.tendsto_nhdsWithin
      (mapsTo_momentMapζTV_measureMixtureTVSet D d L)
  filter_upwards [htend.eventually hloc] with ξ hξ
  rw [← momentImageObj_momentMapζ_eq hp η.measure, ← momentImageObj_momentMapζ_eq hp ξ.measure,
    ← momentMapζTV_def, ← momentMapζTV_def, hηy]
  exact hξ

/-- Explicit total-variation `ε`-ball formulation of local-minimum pullback on
`measureMixtureSet D L`: if `p.totalDegree ≤ d` and `y ∈ momentImageSet D d L` is a local minimum
of `momentImageObj p` on `momentImageSet D d L`, then
`{ν ∈ measureMixtureSet D L | momentMapζ d ν = y}` is nonempty and every `ν` in that fiber
minimizes `measurePolyObj p` on a positive-radius `tvDist` ball inside `measureMixtureSet D L`. -/
theorem exists_tvDist_ball_le_of_isLocalMinOn_momentImageSet {D d L : ℕ}
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {y : SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ} (hy : y ∈ momentImageSet D d L)
    (hloc : IsLocalMinOn (momentImageObj p) (momentImageSet D d L) y) :
    {ν ∈ measureMixtureSet D L | momentMapζ d ν = y}.Nonempty ∧
      ∀ ν ∈ measureMixtureSet D L, momentMapζ d ν = y →
        ∃ ε > 0, ∀ ν' ∈ measureMixtureSet D L,
          MeasureTheory.tvDist ν' ν < ε → measurePolyObj p ν ≤ measurePolyObj p ν' := by
  obtain ⟨⟨η₀, hη₀, hη₀y⟩, hpull⟩ :=
    isLocalMinOn_measureMixtureTVSet_of_isLocalMinOn_momentImageSet hp hy hloc
  rw [momentMapζTV_def] at hη₀y
  refine ⟨⟨η₀.measure, mem_measureMixtureTVSet_iff.mp hη₀, hη₀y⟩, fun ν hν hνy ↦ ?_⟩
  have hmix : IsProductMeasureMixture D L ν := mem_measureMixtureSet_iff.mp hν
  let η : TVFiniteMeasure (Fin D → ℝ) := hmix.toTVFiniteMeasure
  have hη_mem : η ∈ measureMixtureTVSet D L := by
    rw [mem_measureMixtureTVSet_iff]
    simpa only [η, hmix.toTVFiniteMeasure_measure] using hν
  have hη_eq : momentMapζTV d η = y := by
    rw [momentMapζTV_def]
    simpa only [η, hmix.toTVFiniteMeasure_measure] using hνy
  have hloc_η := hpull η hη_mem hη_eq
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hloc_η
  refine ⟨ε, hε, fun ν' hν' htv ↦ ?_⟩
  have hmix' : IsProductMeasureMixture D L ν' := mem_measureMixtureSet_iff.mp hν'
  let ξ : TVFiniteMeasure (Fin D → ℝ) := hmix'.toTVFiniteMeasure
  have hdist : dist ξ η < ε := by
    simpa only [ξ, η, TVFiniteMeasure.dist_eq,
      IsProductMeasureMixture.toTVFiniteMeasure_measure] using htv
  have hξ_mem : ξ ∈ measureMixtureTVSet D L := by
    rw [mem_measureMixtureTVSet_iff]
    simpa only [ξ, hmix'.toTVFiniteMeasure_measure] using hν'
  have hle : measurePolyObj p η.measure ≤ measurePolyObj p ξ.measure := hball ⟨hdist, hξ_mem⟩
  simpa only [ξ, η, IsProductMeasureMixture.toTVFiniteMeasure_measure] using hle

end EquivProblemCorollary

/-! ### 6. Global value equivalence of hypercube and product-moment optimization
(`\label{thm:equivalence}`) -/

section GlobalValueEquivalence

/-- **Lower bound for the product-moment reformulation**: for any `p : MvPolynomial (Fin D) ℝ` with
`p.totalDegree ≤ d` and any `μ` satisfying `IsMomentReformFeasible D d L μ`,
`polyMinValue D p ≤ momentReformObj d L p μ`. -/
theorem polyMinValue_le_momentReformObj {D d L : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : IsMomentReformFeasible D d L μ) :
    polyMinValue D p ≤ momentReformObj d L p μ := by
  obtain ⟨m, _, _, _, hmem, hζ⟩ := exists_measureMixture_of_isMomentReformFeasible hμ
  let ν : Measure (Fin D → ℝ) := ∑ l : Fin L, Measure.pi (m l)
  have : IsFiniteMeasure ν := (mem_measureMixtureSet_iff.mp hmem).isFiniteMeasure
  calc
    polyMinValue D p ≤ measurePolyObj p ν := polyMinValue_le_measurePolyObj hmem
    _ = momentImageObj p (momentMapζ d ν) := (momentImageObj_momentMapζ_eq hp ν).symm
    _ = momentImageObj p (prodMomentMap d μ) := by rw [hζ]
    _ = momentReformObj d L p μ := momentImageObj_prodMomentMap_eq hp μ

/-- When `p.totalDegree ≤ d`, `momentReformObj d L p '' {μ | IsMomentReformFeasible D d L μ}` is
bounded below by `polyMinValue D p`. -/
theorem bddBelow_image_momentReformObj {D d L : ℕ} {p : MvPolynomial (Fin D) ℝ}
    (hp : p.totalDegree ≤ d) :
    BddBelow (momentReformObj d L p '' {μ | IsMomentReformFeasible D d L μ}) :=
  ⟨polyMinValue D p, by rintro _ ⟨μ, hμ, rfl⟩; exact polyMinValue_le_momentReformObj hp hμ⟩

/-- **Attainment of the global minimum in the product-moment reformulation**: for `0 < D`, `0 < L`,
and `p.totalDegree ≤ d`, there exists a feasible moment parameter `μ` attaining `polyMinValue D p`
and minimizing `momentReformObj d L p` over `{ν | IsMomentReformFeasible D d L ν}`. -/
theorem exists_isMinOn_momentReformFeasible {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d) :
    ∃ μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ,
      IsMomentReformFeasible D d L μ ∧
      IsMinOn (momentReformObj d L p) {ν | IsMomentReformFeasible D d L ν} μ ∧
      momentReformObj d L p μ = polyMinValue D p := by
  obtain ⟨x, hx, heval⟩ := exists_eval_eq_polyMinValue D p
  let l₀ : Fin L := ⟨0, hL⟩
  let μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ := diracProductMoment d l₀ x
  have hfeas : IsMomentReformFeasible D d L μ := isMomentReformFeasible_diracProductMoment hD l₀ hx
  have hobj : momentReformObj d L p μ = polyMinValue D p :=
    (momentReformObj_diracProductMoment hD l₀ hp x).trans heval
  refine ⟨μ, hfeas, isMinOn_iff.mpr fun ν hν ↦ ?_, hobj⟩
  rw [hobj]
  exact polyMinValue_le_momentReformObj hp hν

/-- **Global minimum equivalence of the hypercube polynomial problem and the semidefinite
product-moment reformulation**: for `0 < D`, `0 < L`, and `p.totalDegree ≤ d`, the infimum of
`momentReformObj d L p` over `{μ | IsMomentReformFeasible D d L μ}` equals `polyMinValue D p`. -/
theorem sInf_momentReformObj_eq_polyMinValue {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d) :
    sInf (momentReformObj d L p '' {μ | IsMomentReformFeasible D d L μ}) = polyMinValue D p := by
  obtain ⟨μ, hfeas, _, hobj⟩ := exists_isMinOn_momentReformFeasible hD hL hp
  refine le_antisymm ?_ ?_
  · rw [← hobj]
    exact csInf_le (bddBelow_image_momentReformObj hp) ⟨μ, hfeas, rfl⟩
  · refine le_csInf ⟨momentReformObj d L p μ, μ, hfeas, rfl⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact polyMinValue_le_momentReformObj hp hν

/-- For `0 < D` and `0 < L`, the infimum of `measurePolyObj p` over `measureMixtureSet D L` equals
`polyMinValue D p`. -/
theorem sInf_measurePolyObj_eq_polyMinValue {D L : ℕ} (hD : 0 < D) (hL : 0 < L)
    (p : MvPolynomial (Fin D) ℝ) :
    sInf (measurePolyObj p '' measureMixtureSet D L) = polyMinValue D p := by
  obtain ⟨x, hx, heval⟩ := exists_eval_eq_polyMinValue D p
  have hdirac : Measure.dirac x ∈ measureMixtureSet D L := dirac_mem_measureMixtureSet hD hL hx
  have hobj : measurePolyObj p (Measure.dirac x) = polyMinValue D p := by
    rw [(mem_measureMixtureSet_iff.mp hdirac).measurePolyObj_eq_integral p, integral_dirac, heval]
  refine le_antisymm ?_ ?_
  · rw [← hobj]
    exact csInf_le (bddBelow_image_measurePolyObj D L p) ⟨Measure.dirac x, hdirac, rfl⟩
  · refine le_csInf ((measureMixtureSet_nonempty hD hL).image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact polyMinValue_le_measurePolyObj hν

/-- For `0 < D`, `0 < L`, and `p.totalDegree ≤ d`, the infimum of `momentImageObj p` over
`momentImageSet D d L` equals `polyMinValue D p`. -/
theorem sInf_momentImageObj_eq_polyMinValue {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d) :
    sInf (momentImageObj p '' momentImageSet D d L) = polyMinValue D p := by
  rw [← sInf_measurePolyObj_eq_sInf_momentImageObj hp, sInf_measurePolyObj_eq_polyMinValue hD hL p]

/-- For `0 < D`, `0 < L`, `p.totalDegree ≤ d`, and feasible `μ`, `μ` is a global minimizer of
`momentReformObj d L p` on `{ν | IsMomentReformFeasible D d L ν}` if and only if
`momentReformObj d L p μ = polyMinValue D p`. -/
theorem isMinOn_momentReformFeasible_iff_eq_polyMinValue {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d L μ) :
    IsMinOn (momentReformObj d L p) {ν | IsMomentReformFeasible D d L ν} μ ↔
      momentReformObj d L p μ = polyMinValue D p := by
  refine ⟨fun hmin ↦ ?_, fun heq ↦ isMinOn_iff.mpr fun ν hν ↦ ?_⟩
  · obtain ⟨μ₀, hfeas₀, _, hobj₀⟩ := exists_isMinOn_momentReformFeasible hD hL hp
    exact le_antisymm ((isMinOn_iff.mp hmin μ₀ hfeas₀).trans_eq hobj₀)
      (polyMinValue_le_momentReformObj hp hμ)
  · rw [heq]
    exact polyMinValue_le_momentReformObj hp hν

/-- For `0 < D`, `0 < L`, `p.totalDegree ≤ d`, and `y ∈ momentImageSet D d L`, `y` is a global
minimizer of `momentImageObj p` on `momentImageSet D d L` if and only if
`momentImageObj p y = polyMinValue D p`. -/
theorem isMinOn_momentImageSet_iff_eq_polyMinValue {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {y : SumOfSquares.BoundedDegreeIndex (Fin D) d → ℝ} (hy : y ∈ momentImageSet D d L) :
    IsMinOn (momentImageObj p) (momentImageSet D d L) y ↔
      momentImageObj p y = polyMinValue D p := by
  obtain ⟨μ, hμ, rfl⟩ := mem_momentImageSet_iff.mp hy
  refine ⟨fun hmin ↦ ?_, fun heq ↦ isMinOn_iff.mpr fun z hz ↦ ?_⟩
  · obtain ⟨μ₀, hfeas₀, _, hobj₀⟩ := exists_isMinOn_momentReformFeasible hD hL hp
    have hz₀ : prodMomentMap d μ₀ ∈ momentImageSet D d L :=
      mem_momentImageSet_iff.mpr ⟨μ₀, hfeas₀, rfl⟩
    have hle := isMinOn_iff.mp hmin (prodMomentMap d μ₀) hz₀
    rw [momentImageObj_prodMomentMap_eq hp μ₀, hobj₀] at hle
    exact le_antisymm hle
      ((polyMinValue_le_momentReformObj hp hμ).trans_eq
        (momentImageObj_prodMomentMap_eq hp μ).symm)
  · obtain ⟨ν, hν, rfl⟩ := mem_momentImageSet_iff.mp hz
    rw [heq, momentImageObj_prodMomentMap_eq hp ν]
    exact polyMinValue_le_momentReformObj hp hν

/-- For `0 < D`, `0 < L`, and `ν ∈ measureMixtureSet D L`, `ν` is a global minimizer of
`measurePolyObj p` on `measureMixtureSet D L` if and only if
`measurePolyObj p ν = polyMinValue D p`. -/
theorem isMinOn_measureMixtureSet_iff_eq_polyMinValue {D L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {p : MvPolynomial (Fin D) ℝ} {ν : Measure (Fin D → ℝ)} (hν : ν ∈ measureMixtureSet D L) :
    IsMinOn (measurePolyObj p) (measureMixtureSet D L) ν ↔
      measurePolyObj p ν = polyMinValue D p := by
  refine ⟨fun hmin ↦ ?_, fun heq ↦ isMinOn_iff.mpr fun ν' hν' ↦ ?_⟩
  · obtain ⟨x, hx, heval⟩ := exists_eval_eq_polyMinValue D p
    have hdirac : Measure.dirac x ∈ measureMixtureSet D L := dirac_mem_measureMixtureSet hD hL hx
    have hle := isMinOn_iff.mp hmin (Measure.dirac x) hdirac
    rw [(mem_measureMixtureSet_iff.mp hdirac).measurePolyObj_eq_integral p, integral_dirac,
      heval] at hle
    exact le_antisymm hle (polyMinValue_le_measurePolyObj hν)
  · rw [heq]
    exact polyMinValue_le_measurePolyObj hν'

end GlobalValueEquivalence

end Papers.arxiv_2308_16731
