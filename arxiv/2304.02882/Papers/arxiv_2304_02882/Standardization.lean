module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02882.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Standardization of Finite-Type Smooth Curves

Smooth Hadamard factoring on `[0, 1]`, coordinate vanishing patterns, linear standardization to
strictly increasing monomial-times-unit-factor form, small-scale rescaling toward pure monomial
curves, linear invariance of dimensional unavoidability thresholds, and full reduction from
arbitrary smooth arcs of exact type `N` at the origin to standardized curves on `[0, 1]`.

## Main declarations

- **Smooth Hadamard factoring on `[0, 1]`**:
  - `exists_eq_pow_mul_of_iteratedDerivWithin_eq_zero`,
  - `iteratedDerivWithin_pow_mul_zero_of_lt`,
  - `iteratedDerivWithin_pow_mul_zero_self`,
  - `hasExactFuncTypeAt_pow_mul_zero_iff`.
- **Coordinate vanishing patterns and standardized curves**:
  - `HasVanishingPattern`, `exists_hasVanishingPattern`,
    `HasVanishingPattern.eq_of_isSmoothCurveOn`.
  - `IsStandardizedCurve`,
    `IsStandardizedCurve.last_exp_eq`,
    `IsStandardizedCurve.dim_le`,
    `IsStandardizedCurve.isSmoothCurveOn`,
    `IsStandardizedCurve.apply_zero`,
    `IsStandardizedCurve.hasExactCurveTypeAt`.
- **Linear standardization theorem and small-scale rescaling**:
  - `exists_continuousLinearEquiv_isStandardizedCurve_of_Icc`,
  - `exists_continuousLinearEquiv_isStandardizedCurve`,
  - `rescaleStandardCurve`,
  - `IsStandardizedCurve.rescale`,
  - `IsStandardizedCurve.exists_rescale_close`.
- **Linear invariance of unavoidability and reduction bridge**:
  - `hasUnavoidabilityThreshold_image_continuousLinearEquiv`,
  - `isUnavoidableSet_image_continuousLinearEquiv`,
  - `isAvoidableSet_image_continuousLinearEquiv`,
  - `exists_isStandardizedCurve_subset_image_of_hasExactCurveTypeAt`,
  - `hasUnavoidabilityThreshold_of_standardized`.
- **Concrete standardization witness**:
  - `isStandardizedCurve_quadCubicWitness`,
  - `hasExactCurveTypeAt_shearedQuadCubicWitness`.

## Source correspondence

All anchors refer to `main.tex` (Section 2.1 and Appendix 10.1):

- Domain reduction to `[0, 1]` (`\label{domain}`, Section 2.1, lines 344–356):
  `exists_isStandardizedCurve_subset_image_of_hasExactCurveTypeAt`.
- Standard form, exponent ordering, and unit leading coefficients (`\label{standard form}`,
  Section 2.1, lines 357–367):
  `IsStandardizedCurve`, `IsStandardizedCurve.last_exp_eq`,
  `IsStandardizedCurve.dim_le`,
  `IsStandardizedCurve.hasExactCurveTypeAt`.
- Linear standardization theorem (`\label{linear transformation}`, Section 2.1, lines 370–375, and
  Appendix 10.1, lines 1324–1373): `HasVanishingPattern`,
  `exists_hasVanishingPattern`,
  `exists_continuousLinearEquiv_isStandardizedCurve_of_Icc`,
  `exists_continuousLinearEquiv_isStandardizedCurve`.
- Small-scale rescaling (`\label{rescaled Phi}`, Section 2.2.2, lines 437–441):
  `rescaleStandardCurve`, `IsStandardizedCurve.rescale`,
  `IsStandardizedCurve.exists_rescale_close`.
- Linear invariance of unavoidability thresholds and reduction to standard form (Section 2.1,
  lines 367–375, and Section 2.3, lines 521–525):
  `hasUnavoidabilityThreshold_image_continuousLinearEquiv`,
  `isUnavoidableSet_image_continuousLinearEquiv`,
  `hasUnavoidabilityThreshold_of_standardized`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise ContDiff Topology ENNReal

open MeasureTheory

namespace Papers.arxiv_2304_02882

/-! ### Smooth Hadamard factoring on `[0, 1]` -/

section HadamardFactoring

private lemma continuousMultilinearMap_const_real {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ ℝ) ℝ) (t : ℝ) :
    M (fun _ ↦ t) = t ^ r * M (fun _ ↦ 1) := by
  have hfun : (fun _ : Fin r ↦ t) = fun _ : Fin r ↦ t • (1 : ℝ) :=
    funext fun _ ↦ (mul_one t).symm
  rw [hfun, M.map_smul_univ (fun _ : Fin r ↦ t) (fun _ : Fin r ↦ (1 : ℝ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Smooth Hadamard factoring on `[0, 1]`: if `g : ℝ → ℝ` is `C^∞` on `[0, 1]` and its iterated
derivatives within `[0, 1]` at `0` vanish for all orders `k < m`, then `g(t) = t^m * θ(t)` on
`[0, 1]` for a `C^∞` function `θ` on `[0, 1]` satisfying
`θ(0) = iteratedDerivWithin m g (Set.Icc 0 1) 0 / m!`. -/
theorem exists_eq_pow_mul_of_iteratedDerivWithin_eq_zero {g : ℝ → ℝ} {m : ℕ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Icc 0 1))
    (hvan : ∀ k < m, iteratedDerivWithin k g (Set.Icc 0 1) 0 = 0) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, g t = t ^ m * θ t) ∧
      θ 0 = iteratedDerivWithin m g (Set.Icc 0 1) 0 / m.factorial := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rcases m with _ | n
  · refine ⟨g, hg, fun t _ ↦ by simp, ?_⟩
    simp
  · obtain ⟨G, hG, hGg⟩ := TauCeti.exists_smooth_extension_Icc g hg
    have hG_deriv : ∀ k : ℕ, iteratedDeriv k G 0 = iteratedDerivWithin k g (Set.Icc 0 1) 0 := by
      intro k
      rw [← iteratedDerivWithin_congr hGg h0]
      exact (iteratedDerivWithin_eq_iteratedDeriv hu
        (hG.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) h0).symm
    let evalOne : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) ℝ (fun _ ↦ 1)
    let θ : ℝ → ℝ := fun t ↦ evalOne (TauCeti.taylorRemainderFactor n G 0 t)
    have htr : ContDiff ℝ (⊤ : ℕ∞) (TauCeti.taylorRemainderFactor n G 0) :=
      ContDiff.contDiff_taylorRemainderFactor (k := (⊤ : ℕ∞))
        (by simpa only [top_add] using hG) 0
    have hθ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Icc 0 1) :=
      (evalOne.contDiff.comp htr).contDiffOn
    refine ⟨θ, hθ_smooth, ?_, ?_⟩
    · intro t ht
      rw [← hGg ht]
      have hexp := (hG.of_le (m := ((n + 1 : ℕ) : WithTop ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).eq_sum_add_taylorRemainderFactor_apply (n := n) 0 t
      have hsum_zero : (∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k G 0 (fun _ ↦ t - 0))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k < n + 1 := Finset.mem_range.mp hk
        simp only [sub_zero]
        rw [continuousMultilinearMap_const_real]
        have hk0 : iteratedFDeriv ℝ k G 0 (fun _ ↦ 1) = 0 := by
          rw [← iteratedDeriv_eq_iteratedFDeriv, hG_deriv k, hvan k hkn]
        rw [hk0, mul_zero, smul_zero]
      rw [hsum_zero, zero_add] at hexp
      simp only [sub_zero] at hexp
      rw [continuousMultilinearMap_const_real] at hexp
      exact hexp
    · change TauCeti.taylorRemainderFactor n G 0 0 (fun _ ↦ 1) = _
      rw [TauCeti.taylorRemainderFactor_self, smul_apply,
        ← iteratedDeriv_eq_iteratedFDeriv, hG_deriv (n + 1), smul_eq_mul, div_eq_inv_mul]

/-- If `g(t) = t^m * θ(t)` on `[0, 1]` with `θ` smooth on `[0, 1]`, then all iterated derivatives
of `g` within `[0, 1]` at `0` of order `k < m` vanish. -/
theorem iteratedDerivWithin_pow_mul_zero_of_lt {g θ : ℝ → ℝ} {m k : ℕ}
    (hθ : ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Icc 0 1))
    (hg : ∀ t ∈ Set.Icc 0 1, g t = t ^ m * θ t) (hk : k < m) :
    iteratedDerivWithin k g (Set.Icc 0 1) 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨Θ, hΘ, hΘθ⟩ := TauCeti.exists_smooth_extension_Icc θ hθ
  let Ψ : ℝ → ℝ := fun t ↦ t ^ (m - k) * Θ t
  have hΨ : ContDiff ℝ ∞ Ψ := (contDiff_id.pow (m - k)).mul hΘ
  have heq : Set.EqOn (fun t ↦ (t - 0) ^ k • Ψ t) g (Set.Icc 0 1) := by
    intro t ht
    simp only [Ψ, sub_zero, smul_eq_mul, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hk.le, hΘθ ht, hg t ht]
  have hprod : ContDiff ℝ ∞ (fun t ↦ (t - 0) ^ k • Ψ t) :=
    ((contDiff_id.sub contDiff_const).pow k).smul hΨ
  rw [← iteratedDerivWithin_congr heq h0,
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hprod.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) h0,
    TauCeti.iteratedDeriv_pow_sub_smul_self (n := k) (a := (0 : ℝ))
      (hΨ.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  simp [Ψ, zero_pow (Nat.sub_ne_zero_of_lt hk)]

/-- If `g(t) = t^m * θ(t)` on `[0, 1]` with `θ` smooth on `[0, 1]`, then the `m`-th iterated
derivative of `g` within `[0, 1]` at `0` equals `m! * θ(0)`. -/
theorem iteratedDerivWithin_pow_mul_zero_self {g θ : ℝ → ℝ} {m : ℕ}
    (hθ : ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Icc 0 1))
    (hg : ∀ t ∈ Set.Icc 0 1, g t = t ^ m * θ t) :
    iteratedDerivWithin m g (Set.Icc 0 1) 0 = (m.factorial : ℝ) * θ 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨Θ, hΘ, hΘθ⟩ := TauCeti.exists_smooth_extension_Icc θ hθ
  have heq : Set.EqOn (fun t ↦ (t - 0) ^ m • Θ t) g (Set.Icc 0 1) := by
    intro t ht
    simp only [sub_zero, smul_eq_mul, hΘθ ht, hg t ht]
  have hprod : ContDiff ℝ ∞ (fun t ↦ (t - 0) ^ m • Θ t) :=
    ((contDiff_id.sub contDiff_const).pow m).smul hΘ
  rw [← iteratedDerivWithin_congr heq h0,
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hprod.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) h0,
    TauCeti.iteratedDeriv_pow_sub_smul_self (n := m) (a := (0 : ℝ))
      (hΘ.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    hΘθ h0, nsmul_eq_mul]

/-- For `1 ≤ m` and `g(t) = t^m * θ(t)` on `[0, 1]` with `θ` smooth on `[0, 1]`, `g` has exact
function type `m` at `0` iff `θ(0) ≠ 0`. -/
theorem hasExactFuncTypeAt_pow_mul_zero_iff {g θ : ℝ → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hθ : ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Icc 0 1))
    (hg : ∀ t ∈ Set.Icc 0 1, g t = t ^ m * θ t) :
    HasExactFuncTypeAt g 0 1 0 m ↔ θ 0 ≠ 0 := by
  rw [hasExactFuncTypeAt_iff, iteratedDerivWithin_pow_mul_zero_self hθ hg]
  constructor
  · rintro ⟨_, hne, _⟩ h0
    exact hne (by rw [h0, mul_zero])
  · intro hne
    refine ⟨hm, mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) hne, fun k hk ↦ ?_⟩
    exact iteratedDerivWithin_pow_mul_zero_of_lt hθ hg (Finset.mem_Ico.mp hk).2

end HadamardFactoring

/-! ### Vanishing patterns and standardized curves -/

section StandardizedCurve

variable {d : ℕ}

/-- `HasVanishingPattern Θ m` states that `m : Fin d → ℕ` consists of positive integers such that
each coordinate `Θ_i(t)` factors on `[0, 1]` as `t^(m_i) * θ_i(t)` for a `C^∞` function `θ_i` on
`[0, 1]` with `θ_i(0) ≠ 0`. -/
def HasVanishingPattern (Θ : ℝ → EuclideanSpace ℝ (Fin d)) (m : Fin d → ℕ) : Prop :=
  (∀ i : Fin d, 1 ≤ m i) ∧
    ∃ θ : Fin d → ℝ → ℝ,
      (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (θ i) (Set.Icc 0 1)) ∧
      (∀ i : Fin d, θ i 0 ≠ 0) ∧
      ∀ t ∈ Set.Icc 0 1, ∀ i : Fin d, Θ t i = t ^ m i * θ i t

theorem hasVanishingPattern_def (Θ : ℝ → EuclideanSpace ℝ (Fin d)) (m : Fin d → ℕ) :
    HasVanishingPattern Θ m =
      ((∀ i : Fin d, 1 ≤ m i) ∧
        ∃ θ : Fin d → ℝ → ℝ,
          (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (θ i) (Set.Icc 0 1)) ∧
          (∀ i : Fin d, θ i 0 ≠ 0) ∧
          ∀ t ∈ Set.Icc 0 1, ∀ i : Fin d, Θ t i = t ^ m i * θ i t) := rfl

@[simp, grind =]
theorem hasVanishingPattern_iff {Θ : ℝ → EuclideanSpace ℝ (Fin d)} {m : Fin d → ℕ} :
    HasVanishingPattern Θ m ↔
      (∀ i : Fin d, 1 ≤ m i) ∧
        ∃ θ : Fin d → ℝ → ℝ,
          (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (θ i) (Set.Icc 0 1)) ∧
          (∀ i : Fin d, θ i 0 ≠ 0) ∧
          ∀ t ∈ Set.Icc 0 1, ∀ i : Fin d, Θ t i = t ^ m i * θ i t := Iff.rfl

/-- Every coordinate `i` of a curve with vanishing pattern `m` has exact scalar function type
`m i` at `0`. -/
theorem HasVanishingPattern.hasExactFuncTypeAt_coord {Θ : ℝ → EuclideanSpace ℝ (Fin d)}
    {m : Fin d → ℕ} (h : HasVanishingPattern Θ m) (i : Fin d) :
    HasExactFuncTypeAt (fun t ↦ Θ t i) 0 1 0 (m i) := by
  rcases h with ⟨hm1, θ, hθs, hθ0, hΘeq⟩
  exact (hasExactFuncTypeAt_pow_mul_zero_iff (hm1 i) (hθs i)
    (fun t ht ↦ hΘeq t ht i)).mpr (hθ0 i)

/-- Uniqueness of the coordinate vanishing pattern `m` on `[0, 1]`. -/
theorem HasVanishingPattern.eq_of_isSmoothCurveOn {Θ : ℝ → EuclideanSpace ℝ (Fin d)}
    {m₁ m₂ : Fin d → ℕ} (h₁ : HasVanishingPattern Θ m₁) (h₂ : HasVanishingPattern Θ m₂) :
    m₁ = m₂ :=
  funext fun i ↦ (h₁.hasExactFuncTypeAt_coord i).unique (h₂.hasExactFuncTypeAt_coord i)

/-- Every smooth curve `Θ` on `[0, 1]` with `Θ 0 = 0` and curve type `N` at `0` admits a unique
vanishing pattern `m : Fin d → ℕ` satisfying `∀ i, m i ≤ N`. -/
theorem exists_hasVanishingPattern {Θ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hΘ : IsSmoothCurveOn Θ 0 1) (h0 : Θ 0 = 0) (hN : HasCurveTypeAt Θ 0 1 0 N) :
    ∃ m : Fin d → ℕ, HasVanishingPattern Θ m ∧ ∀ i : Fin d, m i ≤ N := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcoord : ∀ i : Fin d, ∃ mi ≤ N, HasExactFuncTypeAt (fun t ↦ Θ t i) 0 1 0 mi := by
    intro i
    have hu : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
      intro hu0
      have h1 : (EuclideanSpace.single i (1 : ℝ)) i = 0 := by simp [hu0]
      simp at h1
    have hft : HasFuncTypeAt (fun t ↦ Θ t i) 0 1 0 N := by
      obtain ⟨_, hNu⟩ := (hasCurveTypeAt_iff_inner_iteratedDerivWithin hΘ hmem0).mp hN
      obtain ⟨k, hk, hkne⟩ := hNu (EuclideanSpace.single i 1) hu
      refine ⟨k, hk, ?_⟩
      rw [hΘ.iteratedDerivWithin_proj hmem0 k i]
      intro hzero
      apply hkne
      rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, hzero]
    exact hft.exists_hasExactFuncTypeAt
  choose m hmN hm_exact using hcoord
  have hfactor : ∀ i : Fin d, ∃ θi : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) θi (Set.Icc 0 1) ∧
      θi 0 ≠ 0 ∧ ∀ t ∈ Set.Icc 0 1, Θ t i = t ^ m i * θi t := by
    intro i
    have hci : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ Θ t i) (Set.Icc 0 1) :=
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hΘ.contDiffOn).congr fun _ _ ↦ rfl
    obtain ⟨hm1, hne, hvan_pos⟩ := hm_exact i
    have hvan_all : ∀ k < m i,
        iteratedDerivWithin k (fun t ↦ Θ t i) (Set.Icc 0 1) 0 = 0 := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [h0]
      · exact hvan_pos k (Finset.mem_Ico.mpr ⟨hkpos, hk⟩)
    obtain ⟨θi, hθi_smooth, hθi_eq, hθi_zero⟩ :=
      exists_eq_pow_mul_of_iteratedDerivWithin_eq_zero hci hvan_all
    refine ⟨θi, hθi_smooth, ?_, hθi_eq⟩
    rw [hθi_zero]
    exact div_ne_zero hne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i)))
  choose θ hθ_smooth hθ_zero hθ_eq using hfactor
  exact ⟨m, ⟨fun i ↦ (hm_exact i).1, θ, hθ_smooth, hθ_zero, fun t ht i ↦ hθ_eq i t ht⟩, hmN⟩

/-- `IsStandardizedCurve Φ N n φ` states that `1 ≤ d` and `Φ : ℝ → EuclideanSpace ℝ (Fin d)` has
standard form on `[0, 1]` of exact curve type `N` at `0`: coordinates `Φ_i(t) = t^(n_i) * φ_i(t)`
with `1 ≤ n_1 < n_2 < ⋯ < n_d = N` and smooth factors `φ_i` on `[0, 1]` satisfying `φ_i(0) = 1`. -/
def IsStandardizedCurve (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (n : Fin d → ℕ) (φ : Fin d → ℝ → ℝ) : Prop :=
  1 ≤ d ∧
  (∀ i : Fin d, 1 ≤ n i) ∧
  StrictMono n ∧
  (∀ i : Fin d, (i : ℕ) + 1 = d → n i = N) ∧
  (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (φ i) (Set.Icc 0 1)) ∧
  (∀ i : Fin d, φ i 0 = 1) ∧
  ∀ t ∈ Set.Icc 0 1, ∀ i : Fin d, Φ t i = t ^ n i * φ i t

theorem isStandardizedCurve_def (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (n : Fin d → ℕ) (φ : Fin d → ℝ → ℝ) :
    IsStandardizedCurve Φ N n φ =
      (1 ≤ d ∧
        (∀ i : Fin d, 1 ≤ n i) ∧
        StrictMono n ∧
        (∀ i : Fin d, (i : ℕ) + 1 = d → n i = N) ∧
        (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (φ i) (Set.Icc 0 1)) ∧
        (∀ i : Fin d, φ i 0 = 1) ∧
        ∀ t ∈ Set.Icc 0 1, ∀ i : Fin d, Φ t i = t ^ n i * φ i t) := rfl

@[simp, grind =]
theorem isStandardizedCurve_iff {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} :
    IsStandardizedCurve Φ N n φ ↔
      1 ≤ d ∧
        (∀ i : Fin d, 1 ≤ n i) ∧
        StrictMono n ∧
        (∀ i : Fin d, (i : ℕ) + 1 = d → n i = N) ∧
        (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (φ i) (Set.Icc 0 1)) ∧
        (∀ i : Fin d, φ i 0 = 1) ∧
        ∀ t ∈ Set.Icc 0 1, ∀ i : Fin d, Φ t i = t ^ n i * φ i t := Iff.rfl

/-- Ambient dimension positivity `1 ≤ d` for a standardized curve. -/
theorem IsStandardizedCurve.one_le_dim {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) : 1 ≤ d := h.1

/-- Positivity `1 ≤ n i` of every coordinate exponent of a standardized curve. -/
theorem IsStandardizedCurve.one_le_exp {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) (i : Fin d) :
    1 ≤ n i := h.2.1 i

/-- Strict monotonicity `n_1 < n_2 < ⋯ < n_d` of the coordinate exponents. -/
theorem IsStandardizedCurve.strictMono {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) :
    StrictMono n := h.2.2.1

/-- The top exponent `n ⟨d - 1, _⟩` of a standardized curve equals `N`. -/
theorem IsStandardizedCurve.last_exp_eq {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) (hd : 1 ≤ d) :
    n ⟨d - 1, by omega⟩ = N :=
  h.2.2.2.1 ⟨d - 1, by omega⟩ (by simp; omega)

/-- Every coordinate exponent `n i` of a standardized curve satisfies `(i : ℕ) + 1 ≤ n i`. -/
theorem IsStandardizedCurve.index_add_one_le_exp {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) (i : Fin d) :
    (i : ℕ) + 1 ≤ n i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact h.one_le_exp ⟨0, hk⟩
  | succ k ih =>
    dsimp only at *
    have hk' : k < d := Nat.lt_of_succ_lt hk
    have hlt : n ⟨k, hk'⟩ < n ⟨k + 1, hk⟩ := h.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hle := ih hk'
    omega

/-- Every coordinate exponent `n i` of a standardized curve satisfies `n i ≤ N`. -/
theorem IsStandardizedCurve.exp_le {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) (i : Fin d) :
    n i ≤ N := by
  have hd : 1 ≤ d := h.one_le_dim
  have hle : i ≤ (⟨d - 1, by omega⟩ : Fin d) := Fin.le_def.mpr (by dsimp only; omega)
  exact (h.strictMono.monotone hle).trans (h.last_exp_eq hd).le

/-- Dimension lower bound `d ≤ N` for any standardized curve of type `N`. -/
theorem IsStandardizedCurve.dim_le {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) :
    d ≤ N := by
  have hd : 1 ≤ d := h.one_le_dim
  have hle := h.index_add_one_le_exp ⟨d - 1, by omega⟩
  rw [h.last_exp_eq hd] at hle
  simpa [Nat.sub_add_cancel hd] using hle

/-- Smoothness (`C^∞`) of the `i`-th factor `φ i` on `[0, 1]`. -/
theorem IsStandardizedCurve.contDiffOn_factor {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) (i : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (φ i) (Set.Icc 0 1) := h.2.2.2.2.1 i

/-- Unit value `φ i 0 = 1` of the `i`-th factor at the origin. -/
theorem IsStandardizedCurve.factor_zero {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) (i : Fin d) :
    φ i 0 = 1 := h.2.2.2.2.2.1 i

/-- Coordinate formula `Φ t i = t ^ (n i) * φ i t` for `t ∈ Set.Icc 0 1`. -/
theorem IsStandardizedCurve.apply_eq {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (i : Fin d) :
    Φ t i = t ^ n i * φ i t := h.2.2.2.2.2.2 t ht i

/-- Every standardized curve vanishes at `0`: `Φ 0 = 0`. -/
theorem IsStandardizedCurve.apply_zero {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) :
    Φ 0 = 0 := by
  ext i
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hne : n i ≠ 0 := Nat.pos_iff_ne_zero.mp (h.one_le_exp i)
  simp [h.apply_eq h0 i, zero_pow hne]

/-- Every standardized curve has vanishing pattern `n` on `[0, 1]`. -/
theorem IsStandardizedCurve.hasVanishingPattern {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) :
    HasVanishingPattern Φ n :=
  ⟨h.one_le_exp, φ, h.contDiffOn_factor, fun i ↦ by rw [h.factor_zero i]; exact one_ne_zero,
    fun t ht i ↦ h.apply_eq ht i⟩

/-- Every standardized curve is smooth (`IsSmoothCurveOn Φ 0 1`). -/
theorem IsStandardizedCurve.isSmoothCurveOn {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) :
    IsSmoothCurveOn Φ 0 1 := by
  refine ⟨zero_lt_one, ?_⟩
  have hpi : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ fun i : Fin d ↦ t ^ n i * φ i t) (Set.Icc 0 1) :=
    contDiffOn_pi.mpr fun i ↦ ((contDiff_id.pow (n i)).contDiffOn).mul (h.contDiffOn_factor i)
  have hlp :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi
  refine hlp.congr fun t ht ↦ ?_
  ext i
  exact h.apply_eq ht i

/-- Every standardized curve of parameter `N` has exact curve type `N` at `0` on `[0, 1]`. -/
theorem IsStandardizedCurve.hasExactCurveTypeAt {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ) :
    HasExactCurveTypeAt Φ 0 1 0 N := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd : 1 ≤ d := h.one_le_dim
  have hN1 : 1 ≤ N := hd.trans h.dim_le
  refine ⟨?_, ?_⟩
  · rw [hasCurveTypeAt_iff_inner_iteratedDerivWithin h.isSmoothCurveOn h0]
    refine ⟨hN1, fun u hu ↦ ?_⟩
    classical
    have hsupp_ne : (Finset.univ.filter fun i : Fin d ↦ u i ≠ 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      apply hu
      ext i
      simpa using hemp (Finset.mem_univ i)
    let imin : Fin d := (Finset.univ.filter fun i : Fin d ↦ u i ≠ 0).min' hsupp_ne
    have himin_ne : u imin ≠ 0 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hsupp_ne)).2
    refine ⟨n imin, Finset.mem_Icc.mpr ⟨h.one_le_exp imin, h.exp_le imin⟩, ?_⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsum : (∑ i : Fin d, u i *
        iteratedDerivWithin (n imin) Φ (Set.Icc 0 1) 0 i) =
        u imin * ((n imin).factorial : ℝ) := by
      rw [Finset.sum_eq_single imin]
      · rw [← h.isSmoothCurveOn.iteratedDerivWithin_proj h0 (n imin) imin,
          iteratedDerivWithin_pow_mul_zero_self (h.contDiffOn_factor imin)
            (fun t ht ↦ h.apply_eq ht imin),
          h.factor_zero imin, mul_one]
      · intro i _ hi_ne
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · have hui : u i = 0 := by
            by_contra hui_ne
            exact not_lt_of_ge (Finset.min'_le (Finset.univ.filter fun j : Fin d ↦ u j ≠ 0) i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui_ne⟩)) hlt
          rw [hui, zero_mul]
        · rw [← h.isSmoothCurveOn.iteratedDerivWithin_proj h0 (n imin) i,
            iteratedDerivWithin_pow_mul_zero_of_lt (h.contDiffOn_factor i)
              (fun t ht ↦ h.apply_eq ht i) (h.strictMono hgt),
            mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ imin) hmem
    rw [hsum]
    exact mul_ne_zero himin_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro M hMN hM
    rcases Nat.eq_zero_or_pos M with rfl | hM1
    · exact Nat.not_succ_le_zero 0 hM.1
    obtain ⟨_, hMu⟩ := (hasCurveTypeAt_iff_inner_iteratedDerivWithin h.isSmoothCurveOn h0).mp hM
    let ilast : Fin d := ⟨d - 1, by omega⟩
    have hu : EuclideanSpace.single ilast (1 : ℝ) ≠ 0 := by
      intro hu0
      have h1 : (EuclideanSpace.single ilast (1 : ℝ)) ilast = 0 := by simp [hu0]
      simp at h1
    obtain ⟨k, hk, hkne⟩ := hMu (EuclideanSpace.single ilast 1) hu
    apply hkne
    rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
      ← h.isSmoothCurveOn.iteratedDerivWithin_proj h0 k ilast]
    have hklt : k < n ilast := by
      rw [h.last_exp_eq hd]
      exact (Finset.mem_Icc.mp hk).2.trans_lt hMN
    exact iteratedDerivWithin_pow_mul_zero_of_lt (h.contDiffOn_factor ilast)
      (fun t ht ↦ h.apply_eq ht ilast) hklt

end StandardizedCurve

/-! ### Linear standardization theorem (Lemma 2.1 / Appendix 10.1) -/

section LinearStandardization

variable {d : ℕ}

private noncomputable def cleOfPiLinearEquiv (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).trans
    (e.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm)

private lemma cleOfPiLinearEquiv_apply (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cleOfPiLinearEquiv e x i = e (fun j ↦ x j) i := by
  simp only [cleOfPiLinearEquiv, ContinuousLinearEquiv.trans_apply]
  rfl

private noncomputable def dotReplaceCLE (i₀ : Fin d) (u : Fin d → ℝ) (hu : u i₀ ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  cleOfPiLinearEquiv
    { toFun := fun x i ↦ if i = i₀ then ∑ j : Fin d, x j * u j else x i
      invFun := fun y i ↦
        if i = i₀ then (u i₀)⁻¹ * (y i₀ - ∑ j ∈ Finset.univ.erase i₀, y j * u j) else y i
      map_add' := fun x y ↦ funext fun i ↦ by
        simp only [Pi.add_apply]
        split_ifs
        · simp only [add_mul, Finset.sum_add_distrib]
        · rfl
      map_smul' := fun c x ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · simp only [mul_assoc, ← Finset.mul_sum]
        · rfl
      left_inv := fun x ↦ funext fun i ↦ by
        classical
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte]
          have hsum_er : (∑ j ∈ Finset.univ.erase i,
              (if j = i then ∑ k : Fin d, x k * u k else x j) * u j) =
              ∑ j ∈ Finset.univ.erase i, x j * u j :=
            Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right_iff.mpr fun hji ↦
              absurd hji (Finset.ne_of_mem_erase hj)]
          rw [hsum_er, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right,
            mul_comm (x i), inv_mul_cancel_left₀ hu]
        · simp [hi]
      right_inv := fun y ↦ funext fun i ↦ by
        classical
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hsum_er : (∑ j ∈ Finset.univ.erase i,
              (if j = i then (u i)⁻¹ * (y i - ∑ k ∈ Finset.univ.erase i, y k * u k) else y j) *
                u j) = ∑ j ∈ Finset.univ.erase i, y j * u j :=
            Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right_iff.mpr fun hji ↦
              absurd hji (Finset.ne_of_mem_erase hj)]
          rw [hsum_er, mul_comm ((u i)⁻¹ * _), ← mul_assoc, mul_inv_cancel₀ hu, one_mul,
            sub_add_cancel]
        · simp [hi] }

private lemma dotReplaceCLE_apply_self (i₀ : Fin d) (u : Fin d → ℝ) (hu : u i₀ ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    dotReplaceCLE i₀ u hu x i₀ = ∑ j : Fin d, x j * u j := by
  simp [dotReplaceCLE, cleOfPiLinearEquiv_apply]

private noncomputable def shearCLE {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁) (c : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  cleOfPiLinearEquiv
    { toFun := fun x i ↦ if i = i₁ then x i₁ - c * x i₀ else x i
      invFun := fun y i ↦ if i = i₁ then y i₁ + c * y i₀ else y i
      map_add' := fun x y ↦ funext fun i ↦ by
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r x ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      left_inv := fun x ↦ funext fun i ↦ by
        by_cases hi : i = i₁
        · subst hi; simp [hne]
        · simp [hi]
      right_inv := fun y ↦ funext fun i ↦ by
        by_cases hi : i = i₁
        · subst hi; simp [hne]
        · simp [hi] }

private lemma shearCLE_apply_target {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    shearCLE hne c x i₁ = x i₁ - c * x i₀ := by
  simp [shearCLE, cleOfPiLinearEquiv_apply]

private lemma shearCLE_apply_other {i₀ i₁ i : Fin d} (hne : i₀ ≠ i₁) (hi : i ≠ i₁) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    shearCLE hne c x i = x i := by
  simp [shearCLE, cleOfPiLinearEquiv_apply, hi]

private noncomputable def permCLE (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  cleOfPiLinearEquiv
    { toFun := fun x i ↦ x (σ i)
      invFun := fun y i ↦ y (σ.symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun i ↦ by simp }

private lemma permCLE_apply (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    permCLE σ x i = x (σ i) := by
  simp [permCLE, cleOfPiLinearEquiv_apply]

private noncomputable def diagCLE (c : Fin d → ℝ) (hc : ∀ i : Fin d, c i ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  cleOfPiLinearEquiv
    { toFun := fun x i ↦ c i * x i
      invFun := fun y i ↦ (c i)⁻¹ * y i
      map_add' := fun x y ↦ funext fun i ↦ mul_add (c i) (x i) (y i)
      map_smul' := fun r x ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x ↦ funext fun i ↦ inv_mul_cancel_left₀ (hc i) (x i)
      right_inv := fun y ↦ funext fun i ↦ mul_inv_cancel_left₀ (hc i) (y i) }

private lemma diagCLE_apply (c : Fin d → ℝ) (hc : ∀ i : Fin d, c i ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagCLE c hc x i = c i * x i := by
  simp [diagCLE, cleOfPiLinearEquiv_apply]

private lemma step1_achieve_max_exp (hd : 1 ≤ d) {Θ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hΘ : IsSmoothCurveOn Θ 0 1) (h0 : Θ 0 = 0) (hN : HasExactCurveTypeAt Θ 0 1 0 N) :
    ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (m : Fin d → ℕ),
      HasVanishingPattern (L ∘ Θ) m ∧ (∀ i : Fin d, m i ≤ N) ∧ ∃ imax : Fin d, m imax = N := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hex_u : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧
      HasExactFuncTypeAt (fun t ↦ inner ℝ (Θ t) u) 0 1 0 N := by
    have hN1 : 1 ≤ N := hN.1.1
    rcases eq_or_lt_of_le hN1 with rfl | hgt
    · let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
      have hu : u ≠ 0 := by
        intro hu0
        have h1 : u ⟨0, hd⟩ = 0 := by simp [hu0]
        simp [u] at h1
      obtain ⟨_, hNu⟩ := (hasCurveTypeAt_iff_inner_iteratedDerivWithin hΘ hmem0).mp hN.1
      obtain ⟨k, hk, hkne⟩ := hNu u hu
      have hk1 : k = 1 := by
        rcases Finset.mem_Icc.mp hk with ⟨_, hk1⟩
        omega
      subst hk1
      refine ⟨u, hu, le_rfl, ?_, fun j hj ↦ by simp at hj⟩
      have hsub : (fun t ↦ inner ℝ (Θ t) u) = fun t ↦ inner ℝ (Θ t - Θ 0) u := by
        simp [h0]
      rw [hsub, hΘ.iteratedDerivWithin_inner_sub hmem0 u le_rfl]
      exact hkne
    · have hlt : N - 1 < N := by omega
      have hnot := hN.2 (N - 1) hlt
      rw [hasCurveTypeAt_iff_inner_iteratedDerivWithin hΘ hmem0] at hnot
      push Not at hnot
      obtain ⟨u, hu, hall⟩ := hnot (by omega)
      obtain ⟨_, hNu⟩ := (hasCurveTypeAt_iff_inner_iteratedDerivWithin hΘ hmem0).mp hN.1
      obtain ⟨k, hk, hkne⟩ := hNu u hu
      have hkN : k = N := by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
        by_contra hne_k
        exact hkne (hall k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩))
      subst hkN
      have hsub : (fun t ↦ inner ℝ (Θ t) u) = fun t ↦ inner ℝ (Θ t - Θ 0) u := by
        simp [h0]
      refine ⟨u, hu, hN1, ?_, fun j hj ↦ ?_⟩
      · rw [hsub, hΘ.iteratedDerivWithin_inner_sub hmem0 u hN1]
        exact hkne
      · rcases Finset.mem_Ico.mp hj with ⟨hj1, hjN⟩
        rw [hsub, hΘ.iteratedDerivWithin_inner_sub hmem0 u hj1]
        exact hall j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
  obtain ⟨u, hu, hu_exact⟩ := hex_u
  have hex_i₀ : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    ext i
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let L₁ := dotReplaceCLE i₀ (fun j ↦ u j) hi₀
  have hΘ₁_smooth : IsSmoothCurveOn (L₁ ∘ Θ) 0 1 :=
    (isSmoothCurveOn_comp_continuousLinearEquiv L₁).mpr hΘ
  have hΘ₁_zero : (L₁ ∘ Θ) 0 = 0 := by simp [h0]
  have hΘ₁_type : HasExactCurveTypeAt (L₁ ∘ Θ) 0 1 0 N :=
    (hasExactCurveTypeAt_comp_continuousLinearEquiv L₁).mpr hN
  obtain ⟨m, hm_pat, hm_le⟩ := exists_hasVanishingPattern hΘ₁_smooth hΘ₁_zero hΘ₁_type.1
  have hcoord_eq : (fun t ↦ (L₁ ∘ Θ) t i₀) = fun t ↦ inner ℝ (Θ t) u := by
    funext t
    simp only [Function.comp_apply, L₁, dotReplaceCLE_apply_self,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (Θ t j) (u j)
  have hm_i₀ : m i₀ = N := by
    have hex1 := hm_pat.hasExactFuncTypeAt_coord i₀
    rw [hcoord_eq] at hex1
    exact hex1.unique hu_exact
  exact ⟨L₁, m, hm_pat, hm_le, i₀, hm_i₀⟩

private lemma step2_eliminate_coincidences :
    ∀ B : ℕ, ∀ {Θ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ} {m : Fin d → ℕ},
      IsSmoothCurveOn Θ 0 1 → Θ 0 = 0 → HasExactCurveTypeAt Θ 0 1 0 N →
      HasVanishingPattern Θ m → (∀ i : Fin d, m i ≤ N) → (∃ imax : Fin d, m imax = N) →
      d * N - ∑ i : Fin d, m i = B →
      ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (n : Fin d → ℕ),
        HasVanishingPattern (L ∘ Θ) n ∧ (∀ i : Fin d, n i ≤ N) ∧
          (∃ imax : Fin d, n imax = N) ∧ Function.Injective n := by
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro Θ N m hΘ h0 hN hm_pat hm_le ⟨imax, himax⟩ hB
    by_cases hinj : Function.Injective m
    · exact ⟨ContinuousLinearEquiv.refl ℝ _, m, hm_pat, hm_le, ⟨imax, himax⟩, hinj⟩
    · have hex_pair : ∃ i₀ i₁ : Fin d, i₀ ≠ i₁ ∧ m i₀ = m i₁ := by
        unfold Function.Injective at hinj
        push Not at hinj
        rcases hinj with ⟨i₀, i₁, heq, hne⟩
        exact ⟨i₀, i₁, hne, heq⟩
      obtain ⟨i₀, i₁, hne, hmeq⟩ := hex_pair
      rcases hm_pat with ⟨hm1, θ, hθs, hθ0, hΘeq⟩
      let S := shearCLE hne (θ i₁ 0 / θ i₀ 0)
      let Θ' := S ∘ Θ
      have hΘ'_smooth : IsSmoothCurveOn Θ' 0 1 :=
        (isSmoothCurveOn_comp_continuousLinearEquiv S).mpr hΘ
      have hΘ'_zero : Θ' 0 = 0 := by simp [Θ', h0]
      have hΘ'_type : HasExactCurveTypeAt Θ' 0 1 0 N :=
        (hasExactCurveTypeAt_comp_continuousLinearEquiv S).mpr hN
      obtain ⟨m', hm'_pat, hm'_le⟩ := exists_hasVanishingPattern hΘ'_smooth hΘ'_zero hΘ'_type.1
      have hm'_other : ∀ i : Fin d, i ≠ i₁ → m' i = m i := by
        intro i hi
        have hcoord : (fun t ↦ Θ' t i) = fun t ↦ Θ t i :=
          funext fun t ↦ shearCLE_apply_other hne hi _ (Θ t)
        have hex' := hm'_pat.hasExactFuncTypeAt_coord i
        rw [hcoord] at hex'
        have hex : HasExactFuncTypeAt (fun t ↦ Θ t i) 0 1 0 (m i) :=
          (hasExactFuncTypeAt_pow_mul_zero_iff (hm1 i) (hθs i)
            (fun t ht ↦ hΘeq t ht i)).mpr (hθ0 i)
        exact hex'.unique hex
      have hm'_gt : m i₁ < m' i₁ := by
        let ψ : ℝ → ℝ := fun t ↦ θ i₁ t - (θ i₁ 0 / θ i₀ 0) * θ i₀ t
        have hψs : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Set.Icc 0 1) :=
          (hθs i₁).sub (contDiffOn_const.mul (hθs i₀))
        have hψ0 : ψ 0 = 0 := by
          simp only [ψ]
          rw [div_mul_cancel₀ _ (hθ0 i₀), sub_self]
        have hΘ'i₁ : ∀ t ∈ Set.Icc 0 1, Θ' t i₁ = t ^ m i₁ * ψ t := by
          intro t ht
          change shearCLE hne (θ i₁ 0 / θ i₀ 0) (Θ t) i₁ = t ^ m i₁ * ψ t
          rw [shearCLE_apply_target, hΘeq t ht i₁, hΘeq t ht i₀, ← hmeq]
          dsimp only [ψ]
          ring
        have hex' := hm'_pat.hasExactFuncTypeAt_coord i₁
        by_contra hnot_lt
        have hle' : m' i₁ ≤ m i₁ := Nat.le_of_not_lt hnot_lt
        rcases lt_or_eq_of_le hle' with hlt' | heq'
        · exact hex'.2.1 (iteratedDerivWithin_pow_mul_zero_of_lt hψs hΘ'i₁ hlt')
        · apply hex'.2.1
          rw [heq', iteratedDerivWithin_pow_mul_zero_self hψs hΘ'i₁, hψ0, mul_zero]
      have himax_ne : imax ≠ i₁ := by
        intro heq
        subst heq
        exact not_lt_of_ge (hm'_le imax) (himax ▸ hm'_gt)
      have hm'_imax : m' imax = N := (hm'_other imax himax_ne).trans himax
      have hsum_le : (∑ i : Fin d, m' i) ≤ d * N := by
        calc
          (∑ i : Fin d, m' i) ≤ ∑ _i : Fin d, N := Finset.sum_le_sum fun i _ ↦ hm'_le i
          _ = d * N := by simp
      have hsum_lt : (∑ i : Fin d, m i) < ∑ i : Fin d, m' i := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₁, Finset.mem_univ i₁, hm'_gt⟩
        by_cases hi : i = i₁
        · subst hi; exact hm'_gt.le
        · exact (hm'_other i hi).symm.le
      have hB' : d * N - ∑ i : Fin d, m' i < B := by
        rw [← hB]
        omega
      obtain ⟨L₂, n, hn_pat, hn_le, hn_max, hn_inj⟩ :=
        ih (d * N - ∑ i : Fin d, m' i) hB' hΘ'_smooth hΘ'_zero hΘ'_type hm'_pat hm'_le
          ⟨imax, hm'_imax⟩ rfl
      refine ⟨S.trans L₂, n, ?_, hn_le, hn_max, hn_inj⟩
      have hcomp : ((S.trans L₂) ∘ Θ) = (L₂ ∘ Θ') := rfl
      rw [hcomp]
      exact hn_pat

/-- Linear standardization on `[0, 1]`: if `1 ≤ d` and `Θ` is a smooth curve on `[0, 1]` vanishing
at `0` of exact curve type `N`, then there exists an invertible continuous linear transformation
`L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)`, an exponent tuple `n : Fin d → ℕ`,
and smooth factors `φ : Fin d → ℝ → ℝ` such that `IsStandardizedCurve (L ∘ Θ) N n φ`. -/
theorem exists_continuousLinearEquiv_isStandardizedCurve
    (hd : 1 ≤ d) {Θ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hΘ : IsSmoothCurveOn Θ 0 1) (h0 : Θ 0 = 0) (hN : HasExactCurveTypeAt Θ 0 1 0 N) :
    ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (n : Fin d → ℕ) (φ : Fin d → ℝ → ℝ),
      IsStandardizedCurve (L ∘ Θ) N n φ := by
  obtain ⟨L₁, m₁, hm₁_pat, hm₁_le, hm₁_max⟩ := step1_achieve_max_exp hd hΘ h0 hN
  have hΘ₁_smooth : IsSmoothCurveOn (L₁ ∘ Θ) 0 1 :=
    (isSmoothCurveOn_comp_continuousLinearEquiv L₁).mpr hΘ
  have hΘ₁_zero : (L₁ ∘ Θ) 0 = 0 := by simp [h0]
  have hΘ₁_type : HasExactCurveTypeAt (L₁ ∘ Θ) 0 1 0 N :=
    (hasExactCurveTypeAt_comp_continuousLinearEquiv L₁).mpr hN
  obtain ⟨L₂, m₂, hm₂_pat, hm₂_le, ⟨imax, himax⟩, hm₂_inj⟩ :=
    step2_eliminate_coincidences (d * N - ∑ i : Fin d, m₁ i) hΘ₁_smooth hΘ₁_zero hΘ₁_type
      hm₁_pat hm₁_le hm₁_max rfl
  rcases hm₂_pat with ⟨hm₂_one, θ₂, hθ₂_s, hθ₂_0, hθ₂_eq⟩
  let σ : Equiv.Perm (Fin d) := Tuple.sort m₂
  let P := permCLE σ
  let n : Fin d → ℕ := m₂ ∘ σ
  have hn_strict : StrictMono n :=
    (Tuple.monotone_sort m₂).strictMono_of_injective (hm₂_inj.comp σ.injective)
  have hn_last : ∀ i : Fin d, (i : ℕ) + 1 = d → n i = N := by
    intro i hi
    have hle1 : n i ≤ N := hm₂_le (σ i)
    have hle2 : N ≤ n i := by
      have hj : σ.symm imax ≤ i := Fin.le_def.mpr (by omega)
      calc
        N = m₂ imax := himax.symm
        _ = n (σ.symm imax) := by simp [n]
        _ ≤ n i := hn_strict.monotone hj
    exact le_antisymm hle1 hle2
  let D := diagCLE (fun j ↦ (θ₂ (σ j) 0)⁻¹) (fun j ↦ inv_ne_zero (hθ₂_0 (σ j)))
  let L := ((L₁.trans L₂).trans P).trans D
  let φ : Fin d → ℝ → ℝ := fun j t ↦ (θ₂ (σ j) 0)⁻¹ * θ₂ (σ j) t
  refine ⟨L, n, φ, hd, fun j ↦ hm₂_one (σ j), hn_strict, hn_last,
    fun j ↦ contDiffOn_const.mul (hθ₂_s (σ j)),
    fun j ↦ inv_mul_cancel₀ (hθ₂_0 (σ j)), ?_⟩
  intro t ht j
  change D (P ((L₂ ∘ L₁ ∘ Θ) t)) j = t ^ m₂ (σ j) * ((θ₂ (σ j) 0)⁻¹ * θ₂ (σ j) t)
  rw [diagCLE_apply, permCLE_apply, hθ₂_eq t ht (σ j)]
  ring

/-- Linear standardization on any compact interval `[a, b]` containing `[0, 1]`: if `1 ≤ d`,
`a ≤ 0`, `1 ≤ b`, and `Θ` is smooth on `[a, b]` with `Θ 0 = 0` and exact curve type `N` at `0`,
then there exist `L`, `n`, and `φ` such that `IsStandardizedCurve (L ∘ Θ) N n φ`. -/
theorem exists_continuousLinearEquiv_isStandardizedCurve_of_Icc
    (hd : 1 ≤ d) {Θ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {N : ℕ}
    (ha : a ≤ 0) (hb : 1 ≤ b) (hΘ : IsSmoothCurveOn Θ a b)
    (h0 : Θ 0 = 0) (hN : HasExactCurveTypeAt Θ a b 0 N) :
    ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (n : Fin d → ℕ) (φ : Fin d → ℝ → ℝ),
      IsStandardizedCurve (L ∘ Θ) N n φ := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  have hΘ01 : IsSmoothCurveOn Θ 0 1 := ⟨zero_lt_one, hΘ.contDiffOn.mono hsub⟩
  have hN01 : HasExactCurveTypeAt Θ 0 1 0 N :=
    (hasExactCurveTypeAt_subset_Icc hΘ zero_lt_one hsub ⟨le_rfl, zero_le_one⟩).mpr hN
  exact exists_continuousLinearEquiv_isStandardizedCurve hd hΘ01 h0 hN01

end LinearStandardization

/-! ### Small-scale reparametrization and rescaling -/

section SmallScaleRescaling

variable {d : ℕ}

/-- Small-scale rescaling of a standardized curve by scale `r : ℝ`, mapping coordinate `i` to
`t ↦ (r ^ (n i))⁻¹ * Φ (r * t) i`. -/
noncomputable def rescaleStandardCurve (Φ : ℝ → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℕ) (r : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (r ^ n i)⁻¹ * Φ (r * t) i

theorem rescaleStandardCurve_def (Φ : ℝ → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℕ) (r : ℝ) (t : ℝ) :
    rescaleStandardCurve Φ n r t =
      WithLp.toLp 2 fun i : Fin d ↦ (r ^ n i)⁻¹ * Φ (r * t) i := rfl

@[simp, grind =]
theorem rescaleStandardCurve_apply (Φ : ℝ → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℕ) (r : ℝ) (t : ℝ) (i : Fin d) :
    rescaleStandardCurve Φ n r t i = (r ^ n i)⁻¹ * Φ (r * t) i := rfl

/-- For `0 < r ≤ 1`, rescaling `t ↦ r * t` and diagonally rescaling by `(r ^ (n i))⁻¹` preserves
`IsStandardizedCurve` with rescaled smooth factors `t ↦ φ i (r * t)`. -/
theorem IsStandardizedCurve.rescale {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsStandardizedCurve (rescaleStandardCurve Φ n r) N n (fun i t ↦ φ i (r * t)) := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ r * t) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun t ht ↦ ⟨mul_nonneg hr0.le ht.1, by nlinarith [hr0.le, hr1, ht.1, ht.2]⟩
  refine ⟨h.one_le_dim, h.one_le_exp, h.strictMono, h.2.2.2.1,
    fun i ↦ (h.contDiffOn_factor i).comp ((contDiff_const.mul contDiff_id).contDiffOn) hmaps,
    fun i ↦ by simp [h.factor_zero i], ?_⟩
  intro t ht i
  rw [rescaleStandardCurve_apply, h.apply_eq (hmaps ht) i, mul_pow]
  have hr_ne : r ^ n i ≠ 0 := pow_ne_zero (n i) hr0.ne'
  field_simp

/-- For any tolerance `δ > 0`, choosing sufficiently small `0 < r ≤ 1` makes both
`|φ i (r * t) - 1| < δ` and `|derivWithin (fun s ↦ φ i (r * s)) (Set.Icc 0 1) t| < δ` uniformly
for all `i : Fin d` and `t ∈ Set.Icc 0 1`. -/
theorem IsStandardizedCurve.exists_rescale_close {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (h : IsStandardizedCurve Φ N n φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
      IsStandardizedCurve (rescaleStandardCurve Φ n r) N n (fun i t ↦ φ i (r * t)) ∧
        ∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |φ i (r * t) - 1| < δ ∧
            |derivWithin (fun s ↦ φ i (r * s)) (Set.Icc 0 1) t| < δ := by
  have hd : 1 ≤ d := h.one_le_dim
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcoord : ∀ i : Fin d, ∃ ri > 0, ri ≤ 1 ∧ ∀ r ∈ Set.Ioc (0 : ℝ) ri,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |φ i (r * t) - 1| < δ ∧
          |derivWithin (fun s ↦ φ i (r * s)) (Set.Icc 0 1) t| < δ := by
    intro i
    have hc : ContinuousOn (φ i) (Set.Icc 0 1) := (h.contDiffOn_factor i).continuousOn
    obtain ⟨η, hη0, hη⟩ := Metric.continuousWithinAt_iff.mp (hc 0 h0) δ hδ
    have hd_cont : ContinuousOn (derivWithin (φ i) (Set.Icc 0 1)) (Set.Icc 0 1) := by
      have h1 : ContinuousOn (iteratedDerivWithin 1 (φ i) (Set.Icc 0 1)) (Set.Icc 0 1) :=
        (h.contDiffOn_factor i).continuousOn_iteratedDerivWithin
          (WithTop.coe_le_coe.mpr le_top) hu
      rwa [iteratedDerivWithin_one] at h1
    obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩
      (continuous_abs.comp_continuousOn hd_cont)
    let M : ℝ := |derivWithin (φ i) (Set.Icc 0 1) t_max| + 1
    have hM_pos : 0 < M := by positivity
    let ri : ℝ := min 1 (min (η / 2) (δ / M))
    have hri_pos : 0 < ri := by positivity
    refine ⟨ri, hri_pos, min_le_left _ _, fun r hr t ht ↦ ?_⟩
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := hr.2.trans (min_le_left _ _)
    have hrη : r ≤ η / 2 := hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrM : r ≤ δ / M := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrt_mem : r * t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr0.le ht.1, by nlinarith [hr0.le, hr1, ht.1, ht.2]⟩
    have hval : |φ i (r * t) - 1| < δ := by
      have hdist : r * t ∈ Metric.ball (0 : ℝ) η := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hrt_mem.1]
        have hrt_le : r * t ≤ r := mul_le_of_le_one_right hr0.le ht.2
        linarith
      simpa [Real.dist_eq, h.factor_zero i] using hη hrt_mem hdist
    have hder : |derivWithin (fun s ↦ φ i (r * s)) (Set.Icc 0 1) t| < δ := by
      have hmaps : Set.MapsTo (r * ·) (Set.Icc 0 1) (Set.Icc 0 1) :=
        fun s hs ↦ ⟨mul_nonneg hr0.le hs.1, by nlinarith [hr0.le, hr1, hs.1, hs.2]⟩
      have hchain := iteratedDerivWithin_comp_const_smul (n := 1) (s := Set.Icc 0 1) (x := t)
        ht hu ((h.contDiffOn_factor i).of_le (WithTop.coe_le_coe.mpr le_top)) r hmaps
      simp only [iteratedDerivWithin_one, pow_one, smul_eq_mul] at hchain
      rw [hchain, abs_mul, abs_of_pos hr0]
      have hbound : |derivWithin (φ i) (Set.Icc 0 1) (r * t)| ≤
          |derivWithin (φ i) (Set.Icc 0 1) t_max| := hmax hrt_mem
      have hlt_M : |derivWithin (φ i) (Set.Icc 0 1) (r * t)| < M := by
        dsimp [M]; linarith
      calc
        r * |derivWithin (φ i) (Set.Icc 0 1) (r * t)| < r * M :=
          mul_lt_mul_of_pos_left hlt_M hr0
        _ ≤ (δ / M) * M := mul_le_mul_of_nonneg_right hrM hM_pos.le
        _ = δ := div_mul_cancel₀ δ hM_pos.ne'
    exact ⟨hval, hder⟩
  choose ri hri0 hri1 hri using hcoord
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let r₀ : ℝ := Finset.univ.inf' huniv_ne ri
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hri0 i
  have hr₀_le : r₀ ≤ 1 := (Finset.inf'_le ri (Finset.mem_univ ⟨0, hd⟩)).trans (hri1 ⟨0, hd⟩)
  refine ⟨r₀, ⟨hr₀_pos, hr₀_le⟩, fun r hr ↦ ?_⟩
  refine ⟨h.rescale hr.1 (hr.2.trans hr₀_le), fun i t ht ↦ ?_⟩
  exact hri i r ⟨hr.1, hr.2.trans (Finset.inf'_le ri (Finset.mem_univ i))⟩ t ht

end SmallScaleRescaling

/-! ### Linear invariance of unavoidability and reduction bridge -/

section UnavoidabilityReduction

variable {d : ℕ}

private lemma hasUnavoidabilityThreshold_image_cle_aux
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (h : HasUnavoidabilityThreshold Γ ε) :
    HasUnavoidabilityThreshold (L '' Γ) ε := by
  refine ⟨h.1, fun K hKm hKdim ↦ ?_⟩
  have hpre_m : MeasurableSet (L ⁻¹' K) := L.continuous.measurable hKm
  have hpre_dim : (d : ℝ) - ε < (dimH (L ⁻¹' K)).toReal := by
    rwa [L.dimH_preimage]
  obtain ⟨γ, ⟨hγΓ, hγ0⟩, hγK⟩ := h.2 (L ⁻¹' K) hpre_m hpre_dim
  rcases Set.mem_sub.mp hγK with ⟨x, hx, y, hy, rfl⟩
  have hLxy0 : L (x - y) ≠ 0 := by
    intro h0
    apply hγ0
    rw [Set.mem_singleton_iff]
    exact L.injective (h0.trans (map_zero L).symm)
  exact ⟨L (x - y), ⟨⟨x - y, hγΓ, rfl⟩, Set.mem_singleton_iff.not.mpr hLxy0⟩,
    by rw [map_sub]; exact Set.sub_mem_sub hx hy⟩

/-- Invariance of `HasUnavoidabilityThreshold` under invertible continuous linear maps. -/
@[grind =]
theorem hasUnavoidabilityThreshold_image_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} :
    HasUnavoidabilityThreshold (L '' Γ) ε ↔ HasUnavoidabilityThreshold Γ ε := by
  constructor
  · intro h
    have h' := hasUnavoidabilityThreshold_image_cle_aux L.symm h
    have himg : L.symm '' (L '' Γ) = Γ := by
      ext x
      simp
    rwa [himg] at h'
  · exact hasUnavoidabilityThreshold_image_cle_aux L

/-- Invariance of `IsUnavoidableSet` under invertible continuous linear maps. -/
@[grind =]
theorem isUnavoidableSet_image_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsUnavoidableSet (L '' Γ) ↔ IsUnavoidableSet Γ := by
  simp only [isUnavoidableSet_iff, hasUnavoidabilityThreshold_image_continuousLinearEquiv]

/-- Invariance of `IsAvoidableSet` under invertible continuous linear maps. -/
@[grind =]
theorem isAvoidableSet_image_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsAvoidableSet (L '' Γ) ↔ IsAvoidableSet Γ := by
  simp only [isAvoidableSet_iff_not_isUnavoidableSet,
    isUnavoidableSet_image_continuousLinearEquiv]

/-- Full geometric reduction to standard form on `[0, 1]`: if `1 ≤ d` and `Γ` contains the image of
a smooth curve `Φ` on `[a, b]` vanishing at `t₀ ∈ Set.Icc a b` of exact curve type `N`, then there
exist an invertible continuous linear map `L`, a curve `Ψ`, exponents `n`, and smooth factors `φ`
such that `IsStandardizedCurve Ψ N n φ` and `Ψ '' Set.Icc 0 1 ⊆ L '' Γ`. -/
theorem exists_isStandardizedCurve_subset_image_of_hasExactCurveTypeAt
    (hd : 1 ≤ d) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {N : ℕ}
    (hΦ : IsSmoothCurveOn Φ a b) (ht₀ : t₀ ∈ Set.Icc a b) (h0 : Φ t₀ = 0)
    (hN : HasExactCurveTypeAt Φ a b t₀ N) (hsub : Φ '' Set.Icc a b ⊆ Γ) :
    ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (Ψ : ℝ → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℕ) (φ : Fin d → ℝ → ℝ),
      IsStandardizedCurve Ψ N n φ ∧ Ψ '' Set.Icc 0 1 ⊆ L '' Γ := by
  have hex_Θ : ∃ Θ : ℝ → EuclideanSpace ℝ (Fin d),
      IsSmoothCurveOn Θ 0 1 ∧ Θ 0 = 0 ∧ HasExactCurveTypeAt Θ 0 1 0 N ∧
        Θ '' Set.Icc 0 1 ⊆ Γ := by
    by_cases hlt : a < t₀
    · let α : ℝ := a - t₀
      have hα : α ≠ 0 := sub_ne_zero.mpr hlt.ne
      have hmap : ∀ s ∈ Set.Icc (0 : ℝ) 1, α * s + t₀ ∈ Set.Icc a b := by
        intro s hs
        exact ⟨by nlinarith [hs.1, hs.2, ht₀.1, ht₀.2],
          by nlinarith [hs.1, hs.2, ht₀.1, ht₀.2]⟩
      let Θ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Φ (α * s + t₀)
      have hΘ_smooth : IsSmoothCurveOn Θ 0 1 := hΦ.comp_affine zero_lt_one hmap
      have hΘ_zero : Θ 0 = 0 := by simp [Θ, h0]
      have hΘ_type : HasExactCurveTypeAt Θ 0 1 0 N := by
        have h := hasExactCurveTypeAt_comp_affine (N := N) hΦ zero_lt_one hα hmap
          ⟨le_rfl, zero_le_one⟩
        rw [mul_zero, zero_add] at h
        exact h.mpr hN
      refine ⟨Θ, hΘ_smooth, hΘ_zero, hΘ_type, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hsub ⟨α * s + t₀, hmap s hs, rfl⟩
    · have ht₀_eq : t₀ = a := le_antisymm (not_lt.mp hlt) ht₀.1
      have htb : t₀ < b := ht₀_eq ▸ hΦ.lt
      let α : ℝ := b - t₀
      have hα : α ≠ 0 := sub_ne_zero.mpr htb.ne'
      have hmap : ∀ s ∈ Set.Icc (0 : ℝ) 1, α * s + t₀ ∈ Set.Icc a b := by
        intro s hs
        exact ⟨by nlinarith [hs.1, hs.2, ht₀.1, ht₀.2],
          by nlinarith [hs.1, hs.2, ht₀.1, ht₀.2]⟩
      let Θ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Φ (α * s + t₀)
      have hΘ_smooth : IsSmoothCurveOn Θ 0 1 := hΦ.comp_affine zero_lt_one hmap
      have hΘ_zero : Θ 0 = 0 := by simp [Θ, h0]
      have hΘ_type : HasExactCurveTypeAt Θ 0 1 0 N := by
        have h := hasExactCurveTypeAt_comp_affine (N := N) hΦ zero_lt_one hα hmap
          ⟨le_rfl, zero_le_one⟩
        rw [mul_zero, zero_add] at h
        exact h.mpr hN
      refine ⟨Θ, hΘ_smooth, hΘ_zero, hΘ_type, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hsub ⟨α * s + t₀, hmap s hs, rfl⟩
  obtain ⟨Θ, hΘ_smooth, hΘ_zero, hΘ_type, hΘ_sub⟩ := hex_Θ
  obtain ⟨L, n, φ, hstd⟩ :=
    exists_continuousLinearEquiv_isStandardizedCurve hd hΘ_smooth hΘ_zero hΘ_type
  refine ⟨L, L ∘ Θ, n, φ, hstd, ?_⟩
  rw [Set.image_comp]
  exact Set.image_mono hΘ_sub

/-- Threshold transfer principle: if every standardized curve on `[0, 1]` of exact curve type `N`
has unavoidability threshold `ε`, then every set `Γ` containing a smooth arc vanishing at the
origin of exact curve type `N` also has unavoidability threshold `ε`. -/
theorem hasUnavoidabilityThreshold_of_standardized
    (hd : 1 ≤ d) {N : ℕ} {ε : ℝ}
    (hstd_thresh : ∀ (Ψ : ℝ → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℕ) (φ : Fin d → ℝ → ℝ),
      IsStandardizedCurve Ψ N n φ → HasUnavoidabilityThreshold (Ψ '' Set.Icc 0 1) ε)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ}
    (hΦ : IsSmoothCurveOn Φ a b) (ht₀ : t₀ ∈ Set.Icc a b) (h0 : Φ t₀ = 0)
    (hN : HasExactCurveTypeAt Φ a b t₀ N) (hsub : Φ '' Set.Icc a b ⊆ Γ) :
    HasUnavoidabilityThreshold Γ ε := by
  obtain ⟨L, Ψ, n, φ, hΨ, hΨ_sub⟩ :=
    exists_isStandardizedCurve_subset_image_of_hasExactCurveTypeAt hd hΦ ht₀ h0 hN hsub
  exact (hasUnavoidabilityThreshold_image_continuousLinearEquiv L).mp
    ((hstd_thresh Ψ n φ hΨ).mono_set hΨ_sub)

end UnavoidabilityReduction

/-! ### Concrete standardization witnesses -/

section Witnesses

/-- Concrete standardized curve `t ↦ (t, t^2 + t^3) = (t, t^2 * (1 + t))` in
`EuclideanSpace ℝ (Fin 2)` of exact curve type `2` with exponents `![1, 2]` and factors
`![fun _ ↦ 1, fun t ↦ 1 + t]`. -/
theorem isStandardizedCurve_quadCubicWitness :
    IsStandardizedCurve
      (fun t : ℝ ↦ (WithLp.toLp 2 ![t, t ^ 2 + t ^ 3] : EuclideanSpace ℝ (Fin 2)))
      2 ![1, 2] ![fun _ ↦ 1, fun t ↦ 1 + t] := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simp
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_const.add contDiffOn_id
  · intro i; fin_cases i <;> simp
  · intro t _ i
    fin_cases i
    · simp
    · simp; ring

/-- Concrete non-standardized curve `t ↦ (t, t + t^2 + t^3)` in `EuclideanSpace ℝ (Fin 2)` (with
initial vanishing pattern `(1, 1)`) has exact curve type `2` at `0`, witnessed via standardization
by the shear `(x_0, x_1) ↦ (x_0, x_1 - x_0)` to `(t, t^2 + t^3)`. -/
theorem hasExactCurveTypeAt_shearedQuadCubicWitness :
    HasExactCurveTypeAt
      (fun t : ℝ ↦ (WithLp.toLp 2 ![t, t + t ^ 2 + t ^ 3] : EuclideanSpace ℝ (Fin 2)))
      0 1 0 2 := by
  let S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    shearCLE (i₀ := 0) (i₁ := 1) (by decide) 1
  have hcomp : (S ∘ fun t : ℝ ↦
        (WithLp.toLp 2 ![t, t + t ^ 2 + t ^ 3] : EuclideanSpace ℝ (Fin 2))) =
      fun t : ℝ ↦ (WithLp.toLp 2 ![t, t ^ 2 + t ^ 3] : EuclideanSpace ℝ (Fin 2)) := by
    funext t
    ext i
    fin_cases i
    · exact shearCLE_apply_other (by decide) (by decide) 1 _
    · change shearCLE (i₀ := 0) (i₁ := 1) (by decide) 1 _ 1 = t ^ 2 + t ^ 3
      rw [shearCLE_apply_target]
      simp; ring
  rw [← hasExactCurveTypeAt_comp_continuousLinearEquiv S, hcomp]
  exact isStandardizedCurve_quadCubicWitness.hasExactCurveTypeAt

end Witnesses

end Papers.arxiv_2304_02882
