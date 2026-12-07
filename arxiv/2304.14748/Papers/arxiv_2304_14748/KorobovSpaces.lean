module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Papers.arxiv_2304_14748.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Weighted Korobov Spaces $H(K_{d, \mathbf{r}, \mathbf{g}})$ and KWW Kernels

Formalizes Subsection 5.1 (Eqs. (5.2)–(5.3)) and Remark 5.3 (`main.tex:1354-1404`,
`1503-1524`) of Geng and Wang (`arXiv:2304.14748v1`):
* Standing parameter predicate `IsKorobovParams` for product weights `g` and smoothness `r`.
* Univariate and multivariate weighted Korobov spaces `KorobovUnivariateSpace`, `KorobovSpace`,
  trace identity $\prod_{j < d}(1 + 2 g_j \zeta(2 r_j))$, and product reproducing kernel
  $K_{d, \mathbf{r}, \mathbf{g}}(\mathbf{x}, \mathbf{y}) = \prod_{j < d} R_{r_j, g_j}(x_j, y_j)$.
* Kuo–Wasilkowski–Woźniakowski (`[KWW, KWW1]`, Remark 5.3) weighted Korobov weight
  `kwwKorobovWeight`, space `KwwKorobovSpace`, and cosine series kernel `kwwKorobovKernel_eq`.

## Main declarations

* `Papers.arxiv_2304_14748.IsKorobovParams`, `korobovUnivariateWeight`,
  `KorobovUnivariateSpace`, `korobovUnivariateKernel_eq`, `korobovWeight`, `KorobovSpace`,
  `summable_korobovWeight_inv_sq`, `tsum_korobovWeight_inv_sq`, `korobovKernel_eq_prod`.
* `Papers.arxiv_2304_14748.kwwKorobovWeight`, `KwwKorobovSpace`, `kwwKorobovKernel_eq`.

## Source correspondence

From `main.tex` (`arXiv:2304.14748v1`, Section 5, Subsection 5.1):
* Eqs. (5.2)–(5.3) (`main.tex:1354-1404`): `IsKorobovParams`,
  `korobovUnivariateWeight`, `KorobovUnivariateSpace`, `korobovUnivariateKernel_eq`,
  `korobovWeight`, `KorobovSpace`, `summable_korobovWeight_inv_sq`, `tsum_korobovWeight_inv_sq`,
  `korobovKernel_eq_prod`.
* Remark 5.3 (`main.tex:1503-1524`): `kwwKorobovWeight`, `KwwKorobovSpace`,
  `kwwKorobovKernel_eq`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Standing Korobov Parameters and Univariate Space (Eqs. (5.2)–(5.3)) -/

section KorobovUnivariate

/-- Standing assumptions for weighted Korobov parameters:
`1 ≥ g 0 ≥ g 1 ≥ ... > 0` and `1 / 2 < r 0 ≤ r 1 ≤ ...`. -/
def IsKorobovParams (r g : ℕ → ℝ) : Prop :=
  g 0 ≤ 1 ∧ Antitone g ∧ (∀ j : ℕ, 0 < g j) ∧ 1 / 2 < r 0 ∧ Monotone r

/-- Definitional characterization of `IsKorobovParams`. -/
theorem isKorobovParams_iff (r g : ℕ → ℝ) :
    IsKorobovParams r g ↔
      g 0 ≤ 1 ∧ Antitone g ∧ (∀ j : ℕ, 0 < g j) ∧ 1 / 2 < r 0 ∧ Monotone r := by
  rfl

theorem IsKorobovParams.g_zero_le_one {r g : ℕ → ℝ} (h : IsKorobovParams r g) : g 0 ≤ 1 := h.1

theorem IsKorobovParams.g_anti {r g : ℕ → ℝ} (h : IsKorobovParams r g) : Antitone g := h.2.1

theorem IsKorobovParams.g_pos {r g : ℕ → ℝ} (h : IsKorobovParams r g) (j : ℕ) : 0 < g j :=
  h.2.2.1 j

theorem IsKorobovParams.g_le_one {r g : ℕ → ℝ} (h : IsKorobovParams r g) (j : ℕ) : g j ≤ 1 :=
  (h.g_anti (Nat.zero_le j)).trans h.g_zero_le_one

theorem IsKorobovParams.r_zero_gt_half {r g : ℕ → ℝ} (h : IsKorobovParams r g) : 1 / 2 < r 0 :=
  h.2.2.2.1

theorem IsKorobovParams.r_mono {r g : ℕ → ℝ} (h : IsKorobovParams r g) : Monotone r := h.2.2.2.2

theorem IsKorobovParams.r_gt_half {r g : ℕ → ℝ} (h : IsKorobovParams r g) (j : ℕ) :
    1 / 2 < r j :=
  lt_of_lt_of_le h.r_zero_gt_half (h.r_mono (Nat.zero_le j))

theorem IsKorobovParams.shift {r g : ℕ → ℝ} (h : IsKorobovParams r g) :
    IsKorobovParams (fun k ↦ r (k + 1)) (fun k ↦ g (k + 1)) :=
  ⟨h.g_le_one 1, fun _ _ hmn ↦ h.g_anti (Nat.add_le_add_right hmn 1),
    fun j ↦ h.g_pos (j + 1), h.r_gt_half 1, fun _ _ hmn ↦ h.r_mono (Nat.add_le_add_right hmn 1)⟩

/-- Univariate weighted Korobov Fourier weight `ω_{1, α, β}(h)` satisfying
`ω_{1, α, β}(0)^2 = 1` and `ω_{1, α, β}(h)^2 = β⁻¹ |h|^{2α}` for `h ≠ 0`. -/
noncomputable def korobovUnivariateWeight (α β : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 1 else Real.sqrt β⁻¹ * |(h : ℝ)| ^ α

/-- Definitional unfolding of `korobovUnivariateWeight`. -/
theorem korobovUnivariateWeight_def (α β : ℝ) (h : ℤ) :
    korobovUnivariateWeight α β h = if h = 0 then 1 else Real.sqrt β⁻¹ * |(h : ℝ)| ^ α := by rfl

/-- Value of `korobovUnivariateWeight` at `h = 0`. -/
@[simp] theorem korobovUnivariateWeight_zero (α β : ℝ) :
    korobovUnivariateWeight α β 0 = 1 := by simp [korobovUnivariateWeight]

/-- Positivity of `korobovUnivariateWeight` for `0 < β`. -/
theorem korobovUnivariateWeight_pos {β : ℝ} (hβ : 0 < β) (α : ℝ) (h : ℤ) :
    0 < korobovUnivariateWeight α β h := by
  dsimp only [korobovUnivariateWeight]
  split_ifs with hh
  · exact zero_lt_one
  · have hne : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    exact mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr hβ)) (Real.rpow_pos_of_pos (abs_pos.mpr hne) α)

/-- Positivity of `korobovUnivariateWeight ^ 2` for `0 < β`. -/
theorem korobovUnivariateWeight_sq_pos {β : ℝ} (hβ : 0 < β) (α : ℝ) (h : ℤ) :
    0 < korobovUnivariateWeight α β h ^ 2 :=
  sq_pos_of_pos (korobovUnivariateWeight_pos hβ α h)

/-- Reciprocal-square identity `(korobovUnivariateWeight α β h ^ 2)⁻¹ = β |h|^{-2α}` for `h ≠ 0`. -/
theorem korobovUnivariateWeight_inv_sq {β : ℝ} (hβ : 0 < β) (α : ℝ) (h : ℤ) :
    (korobovUnivariateWeight α β h ^ 2)⁻¹ =
      if h = 0 then 1 else β * |(h : ℝ)| ^ (-(2 * α)) := by
  dsimp only [korobovUnivariateWeight]
  split_ifs with hh
  · norm_num
  · have hne : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    have habs : 0 < |(h : ℝ)| := abs_pos.mpr hne
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hβ.le), ← Real.rpow_natCast,
      ← Real.rpow_mul habs.le, mul_inv, inv_inv, ← Real.rpow_neg habs.le]
    ring_nf

/-- Univariate weighted Korobov space $H_{1, \alpha, \beta}$ on `UnitAddTorus (Fin 1)`. -/
abbrev KorobovUnivariateSpace (α β : ℝ) : Type :=
  PeriodicSobolevSpace 1 (fun h : Fin 1 → ℤ ↦ korobovUnivariateWeight α β (h 0))

private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable fun j : ℕ ↦ (j + 1 : ℝ) ^ (-s) := by
  have hbase : Summable fun j : ℕ ↦ 1 / |(j : ℝ) + 1| ^ s :=
    (Real.summable_one_div_nat_add_rpow 1 s).mpr hs
  refine hbase.congr fun j ↦ ?_
  have hpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  rw [abs_of_nonneg hpos, one_div, Real.rpow_neg hpos]

private lemma riemannZeta_ofReal_re_eq_tsum {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' j : ℕ, (j + 1 : ℝ) ^ (-s) := by
  have hs_re : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
  have hterm : ∀ j : ℕ,
      1 / ((j : ℂ) + 1) ^ (s : ℂ) = (((j + 1 : ℝ) ^ (-s) : ℝ) : ℂ) := fun j ↦ by
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have hcast : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow hpos, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hpos]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Summability of `(korobovUnivariateWeight α β h ^ 2)⁻¹` over `h : ℤ` for `1 / 2 < α`, `0 < β`. -/
theorem summable_korobovUnivariateWeight_inv_sq {α β : ℝ} (hα : 1 / 2 < α) (hβ : 0 < β) :
    Summable fun h : ℤ ↦ (korobovUnivariateWeight α β h ^ 2)⁻¹ := by
  simp_rw [korobovUnivariateWeight_inv_sq hβ]
  rw [summable_int_iff_summable_nat_and_neg]
  have h2α : 1 < 2 * α := by linarith
  have hbase := (summable_nat_add_one_rpow_neg h2α).mul_left β
  refine ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff 1]
    refine hbase.congr fun j ↦ ?_
    have hne : ((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    rw [ite_eq_right hne]
    push_cast
    rw [abs_of_nonneg hpos]
  · rw [← summable_nat_add_iff 1]
    refine hbase.congr fun j ↦ ?_
    have hne : -((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    rw [ite_eq_right hne]
    push_cast
    rw [abs_neg, abs_of_nonneg hpos]

private lemma tsum_int_eq_zero_add {M : Type*} [NormedAddCommGroup M] [CompleteSpace M]
    {f : ℤ → M} (hf : Summable f) :
    ∑' h : ℤ, f h = f 0 + ∑' j : ℕ, (f ((j + 1 : ℕ) : ℤ) + f (-((j + 1 : ℕ) : ℤ))) := by
  have hf1 : Summable fun n : ℕ ↦ f n := hf.comp_injective Nat.cast_injective
  have hf2 : Summable fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)) :=
    hf.comp_injective fun a b h ↦ by omega
  have hf1' : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
    (summable_nat_add_iff 1).mpr hf1
  have hneg_cast : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f (-((n + 1 : ℕ) : ℤ)) := fun n ↦ by
    push_cast; rfl
  rw [tsum_of_nat_of_neg_add_one hf1 (by simpa [hneg_cast] using hf2), hf1.tsum_eq_zero_add,
    add_assoc]
  simp_rw [hneg_cast]
  rw [← hf1'.tsum_add hf2]
  rfl

/-- Univariate Korobov trace identity
`∑' h : ℤ, (korobovUnivariateWeight α β h ^ 2)⁻¹ = 1 + 2 * β * (riemannZeta (2 * α)).re`. -/
theorem tsum_korobovUnivariateWeight_inv_sq {α β : ℝ} (hα : 1 / 2 < α) (hβ : 0 < β) :
    ∑' h : ℤ, (korobovUnivariateWeight α β h ^ 2)⁻¹ =
      1 + 2 * β * (riemannZeta ((2 * α : ℝ) : ℂ)).re := by
  have hsum := summable_korobovUnivariateWeight_inv_sq hα hβ
  have h2α : 1 < 2 * α := by linarith
  rw [tsum_int_eq_zero_add hsum]
  have h0 : (korobovUnivariateWeight α β 0 ^ 2)⁻¹ = 1 := by simp
  have hsym : ∀ j : ℕ,
      (korobovUnivariateWeight α β ((j + 1 : ℕ) : ℤ) ^ 2)⁻¹ +
        (korobovUnivariateWeight α β (-((j + 1 : ℕ) : ℤ)) ^ 2)⁻¹ =
        2 * β * (j + 1 : ℝ) ^ (-(2 * α)) := fun j ↦ by
    rw [korobovUnivariateWeight_inv_sq hβ, korobovUnivariateWeight_inv_sq hβ]
    have hne1 : ((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hne2 : -((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    rw [ite_eq_right hne1, ite_eq_right hne2]
    push_cast
    rw [abs_neg, abs_of_nonneg hpos]
    ring
  rw [h0, tsum_congr hsym, tsum_mul_left, riemannZeta_ofReal_re_eq_tsum h2α]

private lemma fourier_nat_add_neg_coe (j : ℕ) (t : ℝ) :
    fourier ((j + 1 : ℕ) : ℤ) (t : AddCircle (1 : ℝ)) +
        fourier (-((j + 1 : ℕ) : ℤ)) (t : AddCircle (1 : ℝ)) =
      ((2 * Real.cos (2 * Real.pi * (j + 1 : ℝ) * t) : ℝ) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  have hz1 : 2 * ↑Real.pi * Complex.I * ↑((j + 1 : ℕ) : ℤ) * ↑t / ↑(1 : ℝ) =
      ↑(2 * Real.pi * (j + 1 : ℝ) * t) * Complex.I := by
    push_cast; ring
  have hz2 : 2 * ↑Real.pi * Complex.I * ↑(-((j + 1 : ℕ) : ℤ)) * ↑t / ↑(1 : ℝ) =
      (-↑(2 * Real.pi * (j + 1 : ℝ) * t)) * Complex.I := by
    push_cast; ring
  rw [hz1, hz2]
  ring

/-- Reproducing kernel formula (`main.tex:1373`):
`R_{α, β}(x, y) = 1 + 2 β ∑_{j=1}^∞ j^{-2α} cos(2π j (x - y))`. -/
theorem korobovUnivariateKernel_eq {α β : ℝ} (hα : 1 / 2 < α) (hβ : 0 < β)
    [Fact (∀ h : Fin 1 → ℤ, 0 < korobovUnivariateWeight α β (h 0) ^ 2)]
    [Fact (Summable fun h : Fin 1 → ℤ ↦ (korobovUnivariateWeight α β (h 0) ^ 2)⁻¹)]
    (x y : ℝ) :
    RKHS.kernel (KorobovUnivariateSpace α β)
        (fun _ : Fin 1 ↦ (x : AddCircle (1 : ℝ)))
        (fun _ : Fin 1 ↦ (y : AddCircle (1 : ℝ))) 1 =
      ((1 + 2 * β * ∑' j : ℕ, ((j + 1 : ℝ) ^ (-(2 * α))) *
        Real.cos (2 * Real.pi * (j + 1 : ℝ) * (x - y)) : ℝ) : ℂ) := by
  rw [UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum,
    ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  have h2α : 1 < 2 * α := by linarith
  have hterm : ∀ m : ℤ,
      (((korobovUnivariateWeight α β (((Equiv.funUnique (Fin 1) ℤ).symm m) 0) ^ 2 : ℝ) : ℂ)⁻¹) *
        UnitAddTorus.mFourier ((Equiv.funUnique (Fin 1) ℤ).symm m)
          ((fun _ : Fin 1 ↦ (x : AddCircle (1 : ℝ))) -
            fun _ : Fin 1 ↦ (y : AddCircle (1 : ℝ))) =
      (((korobovUnivariateWeight α β m ^ 2)⁻¹ : ℝ) : ℂ) *
        fourier m ((x - y : ℝ) : AddCircle (1 : ℝ)) := fun m ↦ by
    have hmf : UnitAddTorus.mFourier ((Equiv.funUnique (Fin 1) ℤ).symm m)
        ((fun _ : Fin 1 ↦ (x : AddCircle (1 : ℝ))) -
          fun _ : Fin 1 ↦ (y : AddCircle (1 : ℝ))) =
        fourier m ((x - y : ℝ) : AddCircle (1 : ℝ)) := by
      change ∏ _ : Fin 1, fourier m ((x : AddCircle (1 : ℝ)) - (y : AddCircle (1 : ℝ))) = _
      rw [Fintype.prod_unique, ← QuotientAddGroup.mk_sub]
    rw [hmf, ← Complex.ofReal_inv]
    rfl
  refine (tsum_congr (L := SummationFilter.unconditional ℤ) hterm).trans ?_
  have hsum_c : Summable fun m : ℤ ↦
      (((korobovUnivariateWeight α β m ^ 2)⁻¹ : ℝ) : ℂ) *
        fourier m ((x - y : ℝ) : AddCircle (1 : ℝ)) := by
    refine Summable.of_norm ?_
    have hnorm : ∀ m : ℤ,
        ‖(((korobovUnivariateWeight α β m ^ 2)⁻¹ : ℝ) : ℂ) *
          fourier m ((x - y : ℝ) : AddCircle (1 : ℝ))‖ =
        (korobovUnivariateWeight α β m ^ 2)⁻¹ := fun m ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), fourier_apply, Circle.norm_coe, mul_one]
    simp_rw [hnorm]
    exact summable_korobovUnivariateWeight_inv_sq hα hβ
  rw [tsum_int_eq_zero_add hsum_c]
  have h0 : (((korobovUnivariateWeight α β 0 ^ 2)⁻¹ : ℝ) : ℂ) *
      fourier 0 ((x - y : ℝ) : AddCircle (1 : ℝ)) = 1 := by
    rw [korobovUnivariateWeight_zero]
    norm_num
  have hsym : ∀ j : ℕ,
      (((korobovUnivariateWeight α β ((j + 1 : ℕ) : ℤ) ^ 2)⁻¹ : ℝ) : ℂ) *
          fourier ((j + 1 : ℕ) : ℤ) ((x - y : ℝ) : AddCircle (1 : ℝ)) +
        (((korobovUnivariateWeight α β (-((j + 1 : ℕ) : ℤ)) ^ 2)⁻¹ : ℝ) : ℂ) *
          fourier (-((j + 1 : ℕ) : ℤ)) ((x - y : ℝ) : AddCircle (1 : ℝ)) =
        ((2 * β * (((j + 1 : ℝ) ^ (-(2 * α))) *
          Real.cos (2 * Real.pi * (j + 1 : ℝ) * (x - y))) : ℝ) : ℂ) := fun j ↦ by
    rw [korobovUnivariateWeight_inv_sq hβ, korobovUnivariateWeight_inv_sq hβ]
    have hne1 : ((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hne2 : -((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have habs1 : |(((j + 1 : ℕ) : ℤ) : ℝ)| = (j : ℝ) + 1 := by
      push_cast; exact abs_of_nonneg hpos
    rw [ite_eq_right hne1, ite_eq_right hne2, Int.cast_neg, abs_neg, habs1,
      ← mul_add, fourier_nat_add_neg_coe]
    simp only [← Complex.ofReal_mul]
    congr 1
    ring
  rw [h0, tsum_congr hsym]
  simp_rw [Complex.ofReal_mul]
  rw [tsum_mul_left]
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_tsum]
  push_cast
  ring

end KorobovUnivariate

/-! ### 2. Multivariate Weighted Korobov Spaces $H(K_{d, \mathbf{r}, \mathbf{g}})$ -/

section KorobovMultivariate

/-- Multivariate weighted Korobov Fourier weight
`ω_{d, r, g}(h) = ∏_{j < d} korobovUnivariateWeight (r j) (g j) (h j)`. -/
noncomputable def korobovWeight (d : ℕ) (r g : ℕ → ℝ) (h : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, korobovUnivariateWeight (r j.1) (g j.1) (h j)

/-- Definitional unfolding of `korobovWeight`. -/
theorem korobovWeight_def (d : ℕ) (r g : ℕ → ℝ) (h : Fin d → ℤ) :
    korobovWeight d r g h = ∏ j : Fin d, korobovUnivariateWeight (r j.1) (g j.1) (h j) := by rfl

/-- Positivity of `korobovWeight` when `0 < g j`. -/
theorem korobovWeight_pos {r g : ℕ → ℝ} (hg : ∀ j, 0 < g j) (d : ℕ) (h : Fin d → ℤ) :
    0 < korobovWeight d r g h :=
  Finset.prod_pos fun j _ ↦ korobovUnivariateWeight_pos (hg j.1) (r j.1) (h j)

/-- Positivity of `korobovWeight ^ 2` when `0 < g j`. -/
theorem korobovWeight_sq_pos {r g : ℕ → ℝ} (hg : ∀ j, 0 < g j) (d : ℕ) (h : Fin d → ℤ) :
    0 < korobovWeight d r g h ^ 2 :=
  sq_pos_of_pos (korobovWeight_pos hg d h)

/-- Lower bound `1 ≤ korobovWeight d r g h` when `0 < g j ≤ 1` and `0 ≤ r j`. -/
theorem one_le_korobovWeight {r g : ℕ → ℝ} (hg_pos : ∀ j, 0 < g j) (hg_le : ∀ j, g j ≤ 1)
    (hr : ∀ j, 0 ≤ r j) (d : ℕ) (h : Fin d → ℤ) :
    1 ≤ korobovWeight d r g h := by
  have hfac : ∀ j : Fin d, 1 ≤ korobovUnivariateWeight (r j.1) (g j.1) (h j) := fun j ↦ by
    dsimp only [korobovUnivariateWeight]
    split_ifs with hh
    · exact le_rfl
    · have h1 : 1 ≤ Real.sqrt (g j.1)⁻¹ :=
        Real.one_le_sqrt.mpr ((one_le_inv₀ (hg_pos j.1)).mpr (hg_le j.1))
      have habs : (1 : ℝ) ≤ |(h j : ℝ)| := by
        have habs_int : (1 : ℤ) ≤ |h j| := Int.one_le_abs hh
        exact_mod_cast habs_int
      have h2 : 1 ≤ |(h j : ℝ)| ^ (r j.1) := Real.one_le_rpow habs (hr j.1)
      exact one_le_mul_of_one_le_of_one_le h1 h2
  dsimp only [korobovWeight]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hfac a) ih

/-- Reciprocal-square product identity for `korobovWeight`. -/
theorem korobovWeight_inv_sq_eq_prod (d : ℕ) (r g : ℕ → ℝ) (h : Fin d → ℤ) :
    (korobovWeight d r g h ^ 2)⁻¹ =
      ∏ j : Fin d, (korobovUnivariateWeight (r j.1) (g j.1) (h j) ^ 2)⁻¹ := by
  have hsq : (∏ j : Fin d, korobovUnivariateWeight (r j.1) (g j.1) (h j)) ^ 2 =
      ∏ j : Fin d, korobovUnivariateWeight (r j.1) (g j.1) (h j) ^ 2 := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, mul_pow, ih]
  rw [korobovWeight, hsq, Finset.prod_inv_distrib]

/-- Multivariate weighted Korobov space $H(K_{d, \mathbf{r}, \mathbf{g}})$ on
`UnitAddTorus (Fin d)`. -/
abbrev KorobovSpace (d : ℕ) (r g : ℕ → ℝ) : Type :=
  PeriodicSobolevSpace d (korobovWeight d r g)

/-- Joint summability and product trace identity
`∑' h, (korobovWeight d r g h ^ 2)⁻¹ = ∏ j : Fin d, (1 + 2 * g j.1 * (riemannZeta (2 * r j.1)).re)`.
-/
theorem summable_and_tsum_korobovWeight_inv_sq {r g : ℕ → ℝ} (hp : IsKorobovParams r g) (d : ℕ) :
    (Summable fun h : Fin d → ℤ ↦ (korobovWeight d r g h ^ 2)⁻¹) ∧
      ∑' h : Fin d → ℤ, (korobovWeight d r g h ^ 2)⁻¹ =
        ∏ j : Fin d, (1 + 2 * g j.1 * (riemannZeta ((2 * r j.1 : ℝ) : ℂ)).re) := by
  induction d generalizing r g with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    simp [korobovWeight]
  | succ d ih =>
    obtain ⟨ih_sum, ih_tsum⟩ := ih hp.shift
    have h0_sum : Summable fun m : ℤ ↦ (korobovUnivariateWeight (r 0) (g 0) m ^ 2)⁻¹ :=
      summable_korobovUnivariateWeight_inv_sq (hp.r_gt_half 0) (hp.g_pos 0)
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hfactor : ∀ p : ℤ × (Fin d → ℤ),
        (korobovWeight (d + 1) r g (e p) ^ 2)⁻¹ =
          (korobovUnivariateWeight (r 0) (g 0) p.1 ^ 2)⁻¹ *
            (korobovWeight d (fun k ↦ r (k + 1)) (fun k ↦ g (k + 1)) p.2 ^ 2)⁻¹ := by
      intro ⟨m, h'⟩
      rw [korobovWeight_inv_sq_eq_prod, korobovWeight_inv_sq_eq_prod, Fin.prod_univ_succ]
      simp [e]
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦
        (korobovUnivariateWeight (r 0) (g 0) p.1 ^ 2)⁻¹ *
          (korobovWeight d (fun k ↦ r (k + 1)) (fun k ↦ g (k + 1)) p.2 ^ 2)⁻¹ :=
      Summable.mul_of_nonneg h0_sum ih_sum
        (fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
        (fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
    have hsum_succ : Summable fun h : Fin (d + 1) → ℤ ↦ (korobovWeight (d + 1) r g h ^ 2)⁻¹ :=
      e.summable_iff.mp (hprod_sum.congr fun p ↦ (hfactor p).symm)
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq, tsum_congr hfactor, ← h0_sum.tsum_mul_tsum ih_sum hprod_sum,
      tsum_korobovUnivariateWeight_inv_sq (hp.r_gt_half 0) (hp.g_pos 0), ih_tsum,
      Fin.prod_univ_succ]
    rfl

/-- Summability of `(korobovWeight d r g h ^ 2)⁻¹` over `Fin d → ℤ`. -/
theorem summable_korobovWeight_inv_sq {r g : ℕ → ℝ} (hp : IsKorobovParams r g) (d : ℕ) :
    Summable fun h : Fin d → ℤ ↦ (korobovWeight d r g h ^ 2)⁻¹ :=
  (summable_and_tsum_korobovWeight_inv_sq hp d).1

/-- Product trace formula (`main.tex:1396`):
`∑' h, (korobovWeight d r g h ^ 2)⁻¹ = ∏ j : Fin d, (1 + 2 * g j.1 * (riemannZeta (2 * r j.1)).re)`.
-/
theorem tsum_korobovWeight_inv_sq {r g : ℕ → ℝ} (hp : IsKorobovParams r g) (d : ℕ) :
    ∑' h : Fin d → ℤ, (korobovWeight d r g h ^ 2)⁻¹ =
      ∏ j : Fin d, (1 + 2 * g j.1 * (riemannZeta ((2 * r j.1 : ℝ) : ℂ)).re) :=
  (summable_and_tsum_korobovWeight_inv_sq hp d).2

private lemma tsum_korobov_mFourier_eq_prod {r g : ℕ → ℝ} (hp : IsKorobovParams r g) (d : ℕ)
    (x y : UnitAddTorus (Fin d)) :
    ∑' h : Fin d → ℤ,
        (((korobovWeight d r g h ^ 2)⁻¹ : ℝ) : ℂ) * UnitAddTorus.mFourier h (x - y) =
      ∏ j : Fin d,
        ∑' m : ℤ, (((korobovUnivariateWeight (r j.1) (g j.1) m ^ 2)⁻¹ : ℝ) : ℂ) *
          fourier m (x j - y j) := by
  induction d generalizing r g with
  | zero =>
    rw [tsum_fintype]
    simp [korobovWeight, UnitAddTorus.mFourier]
  | succ d ih =>
    have h0_sum : Summable fun m : ℤ ↦
        (((korobovUnivariateWeight (r 0) (g 0) m ^ 2)⁻¹ : ℝ) : ℂ) * fourier m (x 0 - y 0) := by
      refine Summable.of_norm ?_
      have hnorm : ∀ m : ℤ,
          ‖(((korobovUnivariateWeight (r 0) (g 0) m ^ 2)⁻¹ : ℝ) : ℂ) * fourier m (x 0 - y 0)‖ =
          (korobovUnivariateWeight (r 0) (g 0) m ^ 2)⁻¹ := fun m ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), fourier_apply, Circle.norm_coe, mul_one]
      simp_rw [hnorm]
      exact summable_korobovUnivariateWeight_inv_sq (hp.r_gt_half 0) (hp.g_pos 0)
    have htail_sum : Summable fun h' : Fin d → ℤ ↦
        (((korobovWeight d (fun k ↦ r (k + 1)) (fun k ↦ g (k + 1)) h' ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier h' (Fin.tail x - Fin.tail y) := by
      refine Summable.of_norm ?_
      have hnorm : ∀ h' : Fin d → ℤ,
          ‖(((korobovWeight d (fun k ↦ r (k + 1)) (fun k ↦ g (k + 1)) h' ^ 2)⁻¹ : ℝ) : ℂ) *
            UnitAddTorus.mFourier h' (Fin.tail x - Fin.tail y)‖ =
          (korobovWeight d (fun k ↦ r (k + 1)) (fun k ↦ g (k + 1)) h' ^ 2)⁻¹ := fun h' ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), norm_mFourier_apply, mul_one]
      simp_rw [hnorm]
      exact summable_korobovWeight_inv_sq hp.shift d
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hfactor : ∀ p : ℤ × (Fin d → ℤ),
        (((korobovWeight (d + 1) r g (e p) ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier (e p) (x - y) =
          ((((korobovUnivariateWeight (r 0) (g 0) p.1 ^ 2)⁻¹ : ℝ) : ℂ) *
            fourier p.1 (x 0 - y 0)) *
            ((((korobovWeight d (fun k ↦ r (k + 1)) (fun k ↦ g (k + 1)) p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
              UnitAddTorus.mFourier p.2 (Fin.tail x - Fin.tail y)) := by
      intro ⟨m, h'⟩
      rw [korobovWeight_inv_sq_eq_prod, korobovWeight_inv_sq_eq_prod, Fin.prod_univ_succ]
      have hmf : UnitAddTorus.mFourier (e (m, h')) (x - y) =
          fourier m (x 0 - y 0) * UnitAddTorus.mFourier h' (Fin.tail x - Fin.tail y) := by
        change ∏ j : Fin (d + 1), fourier (e (m, h') j) ((x - y) j) =
          fourier m (x 0 - y 0) * ∏ j : Fin d, fourier (h' j) ((Fin.tail x - Fin.tail y) j)
        rw [Fin.prod_univ_succ]
        rfl
      rw [hmf]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
        Complex.ofReal_mul]
      ring
    rw [← e.tsum_eq, tsum_congr hfactor,
      ← tsum_mul_tsum_of_summable_norm h0_sum.norm htail_sum.norm,
      ih hp.shift (Fin.tail x) (Fin.tail y), Fin.prod_univ_succ]
    rfl

/-- Product reproducing kernel identity (`main.tex:1396-1400`):
`K_{d, r, g}(x, y) = ∏_{j < d} R_{r_j, g_j}(x_j, y_j)`. -/
theorem korobovKernel_eq_prod {r g : ℕ → ℝ} (hp : IsKorobovParams r g) (d : ℕ)
    [Fact (∀ h : Fin d → ℤ, 0 < korobovWeight d r g h ^ 2)]
    [Fact (Summable fun h : Fin d → ℤ ↦ (korobovWeight d r g h ^ 2)⁻¹)]
    [∀ j : Fin d, Fact (∀ m : Fin 1 → ℤ,
      0 < korobovUnivariateWeight (r j.1) (g j.1) (m 0) ^ 2)]
    [∀ j : Fin d, Fact (Summable fun m : Fin 1 → ℤ ↦
      (korobovUnivariateWeight (r j.1) (g j.1) (m 0) ^ 2)⁻¹)]
    (x y : UnitAddTorus (Fin d)) :
    RKHS.kernel (KorobovSpace d r g) x y 1 =
      ∏ j : Fin d,
        RKHS.kernel (KorobovUnivariateSpace (r j.1) (g j.1))
          (fun _ : Fin 1 ↦ x j) (fun _ : Fin 1 ↦ y j) 1 := by
  rw [UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum]
  have h1d : ∀ j : Fin d,
      RKHS.kernel (KorobovUnivariateSpace (r j.1) (g j.1))
        (fun _ : Fin 1 ↦ x j) (fun _ : Fin 1 ↦ y j) 1 =
      ∑' m : ℤ, (((korobovUnivariateWeight (r j.1) (g j.1) m ^ 2)⁻¹ : ℝ) : ℂ) *
        fourier m (x j - y j) := by
    intro j
    rw [UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum,
      ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hmf : UnitAddTorus.mFourier ((Equiv.funUnique (Fin 1) ℤ).symm m)
        ((fun _ : Fin 1 ↦ x j) - fun _ : Fin 1 ↦ y j) = fourier m (x j - y j) :=
      Fintype.prod_unique
        (fun i : Fin 1 ↦ fourier (((Equiv.funUnique (Fin 1) ℤ).symm m) i) (x j - y j))
    rw [hmf, ← Complex.ofReal_inv]
    rfl
  simp_rw [h1d]
  rw [← tsum_korobov_mFourier_eq_prod hp d x y]
  exact tsum_congr fun h ↦ by simp [Complex.ofReal_inv]

/-- Symmetry of `korobovWeight`: `korobovWeight d r g (-h) = korobovWeight d r g h`. -/
theorem korobovWeight_symm (d : ℕ) (r g : ℕ → ℝ) (h : Fin d → ℤ) :
    korobovWeight d r g (-h) = korobovWeight d r g h := by
  simp [korobovWeight_def, korobovUnivariateWeight_def]

private lemma summable_prod_korobovUnivariate_of :
    ∀ (d : ℕ) (r' g' : Fin d → ℝ),
      (∀ k, 1 / 2 < r' k) → (∀ k, 0 < g' k) →
      Summable fun h : Fin d → ℤ ↦
        ∏ k : Fin d, (korobovUnivariateWeight (r' k) (g' k) (h k) ^ 2)⁻¹
  | 0, _, _, _, _ => Summable.of_finite
  | d + 1, r', g', hr', hg' => by
    have h0 : Summable fun m : ℤ ↦ (korobovUnivariateWeight (r' 0) (g' 0) m ^ 2)⁻¹ :=
      summable_korobovUnivariateWeight_inv_sq (hr' 0) (hg' 0)
    have htail : Summable fun h' : Fin d → ℤ ↦
        ∏ k : Fin d, (korobovUnivariateWeight (r' k.succ) (g' k.succ) (h' k) ^ 2)⁻¹ :=
      summable_prod_korobovUnivariate_of d (fun k ↦ r' k.succ) (fun k ↦ g' k.succ)
        (fun k ↦ hr' k.succ) (fun k ↦ hg' k.succ)
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦
        (korobovUnivariateWeight (r' 0) (g' 0) p.1 ^ 2)⁻¹ *
          ∏ k : Fin d, (korobovUnivariateWeight (r' k.succ) (g' k.succ) (p.2 k) ^ 2)⁻¹ :=
      Summable.mul_of_nonneg h0 htail
        (fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
    refine e.summable_iff.mp (hprod_sum.congr fun ⟨m, h'⟩ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Fin.prod_univ_succ]
    simp [e]

/-- Hölder increment summability for `korobovWeight` under `IsKorobovParams r g`, ensuring
continuous sample paths for the centered periodic Gaussian process on $C([0,1]^d, \mathbb{R})$. -/
theorem korobovWeight_holder_summable {r g : ℕ → ℝ} (hp : IsKorobovParams r g) (d : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦
        (korobovWeight d r g h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ) := by
  let γ : ℝ := min (1 / 2) ((r 0 - 1 / 2) / 2)
  have hr0 : 1 / 2 < r 0 := hp.r_zero_gt_half
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by linarith)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_le : γ ≤ 1 := hγ_le_half.trans (by norm_num)
  refine ⟨γ, hγ_pos, hγ_le, ?_⟩
  simp_rw [Finset.mul_sum]
  refine summable_sum fun j _ ↦ ?_
  let r' : Fin d → ℝ := fun k ↦ if k = j then r k.1 - γ else r k.1
  have hr' : ∀ k : Fin d, 1 / 2 < r' k := fun k ↦ by
    dsimp only [r']
    split_ifs with hkj
    · have h1 : γ ≤ (r 0 - 1 / 2) / 2 := min_le_right _ _
      linarith [hp.r_mono (Nat.zero_le k.1)]
    · exact hp.r_gt_half k.1
  have hdom : Summable fun h : Fin d → ℤ ↦
      ∏ k : Fin d, (korobovUnivariateWeight (r' k) (g k.1) (h k) ^ 2)⁻¹ :=
    summable_prod_korobovUnivariate_of d r' (fun k ↦ g k.1) hr' (fun k ↦ hp.g_pos k.1)
  refine hdom.of_nonneg_of_le
    (fun h ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _))
    fun h ↦ ?_
  rw [korobovWeight_inv_sq_eq_prod]
  have hsplit := (Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
    (fun k : Fin d ↦ (korobovUnivariateWeight (r k.1) (g k.1) (h k) ^ 2)⁻¹)
    (Finset.mem_univ j)).symm
  have hsplitR := (Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
    (fun k : Fin d ↦ (korobovUnivariateWeight (r' k) (g k.1) (h k) ^ 2)⁻¹)
    (Finset.mem_univ j)).symm
  rw [hsplit, hsplitR, mul_assoc, mul_comm _ (|(h j : ℝ)| ^ (2 * γ)), ← mul_assoc]
  have hrest :
      ∏ k ∈ Finset.univ.erase j, (korobovUnivariateWeight (r k.1) (g k.1) (h k) ^ 2)⁻¹ =
      ∏ k ∈ Finset.univ.erase j, (korobovUnivariateWeight (r' k) (g k.1) (h k) ^ 2)⁻¹ := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : k ≠ j := Finset.ne_of_mem_erase hk
    simp [r', hne]
  have hrest_nn :
      0 ≤ ∏ k ∈ Finset.univ.erase j, (korobovUnivariateWeight (r' k) (g k.1) (h k) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hj_le :
      (korobovUnivariateWeight (r j.1) (g j.1) (h j) ^ 2)⁻¹ * |(h j : ℝ)| ^ (2 * γ) ≤
      (korobovUnivariateWeight (r' j) (g j.1) (h j) ^ 2)⁻¹ := by
    dsimp only [r']; simp only [↓reduceIte]
    by_cases hhj : h j = 0
    · rw [hhj, Int.cast_zero, abs_zero, Real.zero_rpow (by linarith), mul_zero,
        korobovUnivariateWeight_zero]
      norm_num
    · rw [korobovUnivariateWeight_inv_sq (hp.g_pos j.1),
        korobovUnivariateWeight_inv_sq (hp.g_pos j.1), ite_eq_right hhj, ite_eq_right hhj]
      have habs : 0 < |(h j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hhj)
      rw [mul_assoc, ← Real.rpow_add habs]
      refine le_of_eq (congrArg (g j.1 * ·) (congrArg (|(h j : ℝ)| ^ ·) (by ring)))
  rw [hrest]
  exact mul_le_mul_of_nonneg_right hj_le hrest_nn

end KorobovMultivariate

/-! ### 3. Kuo–Wasilkowski–Woźniakowski Korobov Kernel (Remark 5.3, `main.tex:1503-1524`) -/

section KwwKorobov

/-- Fourier weight `ω_{d, α, γ}(h)` for the KWW Korobov space (`main.tex:1509-1519`), whose
square is `r_α(γ_d, h) = ∏_{j < d} (if h_j = 0 then 1 else γ_j⁻¹ |h_j|^α)`. -/
noncomputable def kwwKorobovWeight (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (h : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, if h j = 0 then 1 else Real.sqrt (γ j)⁻¹ * |(h j : ℝ)| ^ (α / 2)

/-- Definitional unfolding of `kwwKorobovWeight`. -/
theorem kwwKorobovWeight_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (h : Fin d → ℤ) :
    kwwKorobovWeight d α γ h =
      ∏ j : Fin d, if h j = 0 then 1 else Real.sqrt (γ j)⁻¹ * |(h j : ℝ)| ^ (α / 2) := by rfl

/-- Positivity of `kwwKorobovWeight` when `0 < γ j` for all `j`. -/
theorem kwwKorobovWeight_pos {d : ℕ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) (α : ℝ)
    (h : Fin d → ℤ) :
    0 < kwwKorobovWeight d α γ h := by
  refine Finset.prod_pos fun j _ ↦ ?_
  split_ifs with hh
  · exact zero_lt_one
  · have hne : (h j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    exact mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr (hγ j)))
      (Real.rpow_pos_of_pos (abs_pos.mpr hne) (α / 2))

/-- Reciprocal-square identity `(kwwKorobovWeight d α γ h ^ 2)⁻¹ = ∏ j, r_α(γ_j, h_j)⁻¹`. -/
theorem kwwKorobovWeight_inv_sq {d : ℕ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) (α : ℝ)
    (h : Fin d → ℤ) :
    (kwwKorobovWeight d α γ h ^ 2)⁻¹ =
      ∏ j : Fin d, if h j = 0 then 1 else γ j * |(h j : ℝ)| ^ (-α) := by
  have hsq : (∏ j : Fin d,
      if h j = 0 then 1 else Real.sqrt (γ j)⁻¹ * |(h j : ℝ)| ^ (α / 2)) ^ 2 =
      ∏ j : Fin d,
        (if h j = 0 then 1 else Real.sqrt (γ j)⁻¹ * |(h j : ℝ)| ^ (α / 2)) ^ 2 := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.prod_insert ha, mul_pow, ih]
  rw [kwwKorobovWeight, hsq, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hh
  · norm_num
  · have hne : (h j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    have habs : 0 < |(h j : ℝ)| := abs_pos.mpr hne
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hγ j).le), ← Real.rpow_natCast,
      ← Real.rpow_mul habs.le, mul_inv, inv_inv, ← Real.rpow_neg habs.le]
    ring_nf

/-- Kuo–Wasilkowski–Woźniakowski weighted Korobov space $H(K_d)$ (`main.tex:1506`). -/
abbrev KwwKorobovSpace (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) : Type :=
  PeriodicSobolevSpace d (kwwKorobovWeight d α γ)

/-- Cosine-series reproducing kernel formula (`main.tex:1509`):
`K_d(x, y) = ∑_{h ∈ ℤ^d} cos(2π h · (x - y)) / r_α(γ_d, h)`. -/
theorem kwwKorobovKernel_eq {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j)
    [Fact (∀ h : Fin d → ℤ, 0 < kwwKorobovWeight d α γ h ^ 2)]
    [hsum : Fact (Summable fun h : Fin d → ℤ ↦ (kwwKorobovWeight d α γ h ^ 2)⁻¹)]
    (x y : Fin d → ℝ) :
    RKHS.kernel (KwwKorobovSpace d α γ)
        (fun j : Fin d ↦ (x j : AddCircle (1 : ℝ)))
        (fun j : Fin d ↦ (y j : AddCircle (1 : ℝ))) 1 =
      ((∑' h : Fin d → ℤ,
          (∏ j : Fin d, if h j = 0 then (1 : ℝ) else γ j * |(h j : ℝ)| ^ (-α)) *
            Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j)) : ℝ) : ℂ) := by
  let x' : UnitAddTorus (Fin d) := fun j ↦ (x j : AddCircle (1 : ℝ))
  let y' : UnitAddTorus (Fin d) := fun j ↦ (y j : AddCircle (1 : ℝ))
  let w : (Fin d → ℤ) → ℝ := fun h ↦
    ∏ j : Fin d, if h j = 0 then (1 : ℝ) else γ j * |(h j : ℝ)| ^ (-α)
  have hw_eq : ∀ h : Fin d → ℤ, (kwwKorobovWeight d α γ h ^ 2)⁻¹ = w h :=
    fun h ↦ kwwKorobovWeight_inv_sq hγ α h
  have hw_even : ∀ h : Fin d → ℤ, w (-h) = w h := fun h ↦ by
    dsimp only [w]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [neg_eq_zero]
  have hw_sum : Summable w := hsum.out.congr hw_eq
  have hmFourier_exp : ∀ h : Fin d → ℤ,
      UnitAddTorus.mFourier h (x' - y') =
        Complex.exp (↑(2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j)) * Complex.I) := by
    intro h
    change ∏ j : Fin d, fourier (h j) ((x j : AddCircle (1 : ℝ)) - (y j : AddCircle (1 : ℝ))) = _
    have hfac : ∀ j : Fin d,
        fourier (h j) ((x j : AddCircle (1 : ℝ)) - (y j : AddCircle (1 : ℝ))) =
          Complex.exp (↑(2 * Real.pi * ((h j : ℝ) * (x j - y j))) * Complex.I) := fun j ↦ by
      rw [← QuotientAddGroup.mk_sub, fourier_coe_apply]
      congr 1
      push_cast
      ring
    simp_rw [hfac, ← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  have hcos_avg : ∀ h : Fin d → ℤ,
      UnitAddTorus.mFourier h (x' - y') + UnitAddTorus.mFourier (-h) (x' - y') =
        ((2 * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j)) : ℝ) : ℂ) := fun h ↦ by
    rw [hmFourier_exp h, hmFourier_exp (-h)]
    have hneg : ↑(2 * Real.pi * ∑ j : Fin d, ((-h) j : ℝ) * (x j - y j)) * Complex.I =
        (-↑(2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j))) * Complex.I := by
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg,
        Complex.ofReal_neg]
    rw [hneg]
    conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    ring
  have hsum_c :
      Summable fun h : Fin d → ℤ ↦ ((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y') := by
    refine Summable.of_norm ?_
    have hnorm : ∀ h : Fin d → ℤ,
        ‖((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y')‖ = w h := fun h ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw_eq h ▸ inv_nonneg.mpr (sq_nonneg _)), norm_mFourier_apply, mul_one]
    simp_rw [hnorm]
    exact hw_sum
  have hsum_real : Summable fun h : Fin d → ℤ ↦
      w h * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j)) := by
    refine (hw_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun h ↦ ?_).of_abs
    rw [abs_mul, abs_of_nonneg (hw_eq h ▸ inv_nonneg.mpr (sq_nonneg _))]
    exact mul_le_of_le_one_right (hw_eq h ▸ inv_nonneg.mpr (sq_nonneg _)) (Real.abs_cos_le_one _)
  rw [UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum]
  change ∑' h : Fin d → ℤ,
      (((kwwKorobovWeight d α γ h ^ 2 : ℝ) : ℂ)⁻¹) * UnitAddTorus.mFourier h (x' - y') = _
  simp_rw [← Complex.ofReal_inv, hw_eq]
  have hneg_tsum :
      (∑' h : Fin d → ℤ, ((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y')) =
        ∑' h : Fin d → ℤ, ((w (-h) : ℝ) : ℂ) * UnitAddTorus.mFourier (-h) (x' - y') :=
    ((Equiv.neg (Fin d → ℤ)).tsum_eq
      (fun h ↦ ((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y'))).symm
  have hdouble :
      (2 : ℂ) * (∑' h : Fin d → ℤ, ((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y')) =
        ∑' h : Fin d → ℤ,
          ((2 * (w h *
            Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j))) : ℝ) : ℂ) := by
    calc (2 : ℂ) * (∑' h : Fin d → ℤ, ((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y'))
        = (∑' h : Fin d → ℤ, ((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y')) +
            (∑' h : Fin d → ℤ, ((w (-h) : ℝ) : ℂ) * UnitAddTorus.mFourier (-h) (x' - y')) := by
          conv_lhs => rw [two_mul]
          congr 1
      _ = ∑' h : Fin d → ℤ,
            (((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y') +
              ((w (-h) : ℝ) : ℂ) * UnitAddTorus.mFourier (-h) (x' - y')) :=
          (hsum_c.tsum_add (hsum_c.comp_injective neg_injective)).symm
      _ = ∑' h : Fin d → ℤ,
            ((2 * (w h *
              Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j))) : ℝ) : ℂ) := by
          refine tsum_congr fun h ↦ ?_
          rw [hw_even h, ← mul_add, hcos_avg h, ← Complex.ofReal_mul]
          congr 1
          ring
  have hhalf :
      (∑' h : Fin d → ℤ, ((w h : ℝ) : ℂ) * UnitAddTorus.mFourier h (x' - y')) =
        ∑' h : Fin d → ℤ,
          ((w h * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j)) : ℝ) : ℂ) := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    rw [hdouble]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [tsum_mul_left]
  rw [hhalf, ← Complex.ofReal_tsum]

end KwwKorobov

end Papers.arxiv_2304_14748
