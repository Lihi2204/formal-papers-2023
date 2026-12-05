module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Complex
   symmetric weighted composition operators on the space $\mathcal{H}^2_2(\mathbb{D})$",
   arXiv:2311.15192, https://arxiv.org/abs/2311.15192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.DiskBridges
public import PaperLib.Analysis.Complex.WeightedHardy.ReproducingKernel
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Hilbert Space $\mathcal{H}^2_2(\mathbb{D})$ of Analytic Functions on the Unit Disc

Formalizes the foundational space definitions, reproducing kernel, Riemann zeta norm constants,
supremum norm, polynomial inclusion, strict inclusion in $H^2(\mathbb{D})$, and orthonormal basis
of Molla Basir Ahamed and Taimur Rahman, *Complex symmetric weighted composition operators on the
space $\mathcal{H}^2_2(\mathbb{D})$* (`arXiv:2311.15192`, `main.tex`,
Sections 1–2, lines 74–182):

1. **Weight, space, kernel, and basis**: `h22Weight n = (n + 2)^5 / (n + 1)`, `H22Space`,
   `h22KernelSeries`, `h22Kernel`, `h22SchwarzConj`, `h22Monomial`, and `h22Basis`.
2. **Zeta series identity and bounds**: $\sum_{n=0}^\infty \frac{n+1}{(n+2)^5} = \zeta(4)-\zeta(5)$
   with strict bounds $307 / 7776 < \zeta(4) - \zeta(5) < 1 / 16$ and tail bound $\le 5 / 243$.
3. **Supremum norm**: `h22SupNorm` on `Metric.ball (0 : ℂ) 1` and its basic API.
4. **Polynomials, strict inclusion in $H^2(\mathbb{D})$, and orthonormal basis**: `polyToH22`,
   strict inclusion via `exampleNotInH22Hardy`, and `thm_2_1_orthonormalBasis`.

## Main declarations

* `Papers.arxiv_2311_15192.h22Weight`, `Papers.arxiv_2311_15192.isDiscWeight_h22Weight`,
  `Papers.arxiv_2311_15192.instIsDiscWeightH22`, `Papers.arxiv_2311_15192.H22Space`,
  `Papers.arxiv_2311_15192.h22KernelSeries`, `Papers.arxiv_2311_15192.h22Kernel`,
  `Papers.arxiv_2311_15192.h22SchwarzConj`, `Papers.arxiv_2311_15192.h22Monomial`,
  `Papers.arxiv_2311_15192.h22Basis`, `Papers.arxiv_2311_15192.inner_h22Monomial`.
* `Papers.arxiv_2311_15192.h22ZetaDiff`, `Papers.arxiv_2311_15192.summable_inv_h22Weight`,
  `Papers.arxiv_2311_15192.tsum_inv_h22Weight_eq`, `Papers.arxiv_2311_15192.h22ZetaDiff_gt`,
  `Papers.arxiv_2311_15192.h22ZetaDiff_lt`, `Papers.arxiv_2311_15192.h22ZetaDiff_pos`,
  `Papers.arxiv_2311_15192.tsum_tail_inv_h22Weight_le`.
* `Papers.arxiv_2311_15192.h22SupNorm`, `Papers.arxiv_2311_15192.bddAbove_norm_apply_ball`,
  `Papers.arxiv_2311_15192.h22SupNorm_nonneg`,
  `Papers.arxiv_2311_15192.norm_apply_le_h22SupNorm`,
  `Papers.arxiv_2311_15192.h22SupNorm_le_iff`, `Papers.arxiv_2311_15192.h22SupNorm_monomial`.
* `Papers.arxiv_2311_15192.polyToH22`, `Papers.arxiv_2311_15192.exampleNotInH22Series`,
  `Papers.arxiv_2311_15192.exampleNotInH22Hardy`,
  `Papers.arxiv_2311_15192.thm_2_1_orthonormalBasis`.

## Source correspondence

* `main.tex` (Sections 1–2, lines 74–182):
  - Weight, norm, inner product, and reproducing kernel (lines 107–122):
    `h22Weight`, `H22Space`, `h22KernelSeries`, `h22Kernel`, `inner_h22Kernel_left`.
  - Proposition `\label{pro-2.1}` (lines 137–144): Hilbert space instances on `H22Space`,
    `polyToH22`, `polyToH22_apply_of_mem`.
  - Example (lines 146–157): `exampleNotInH22Series`, `exampleNotInH22Hardy`,
    `norm_exampleNotInH22Hardy_sq`.
  - Theorem `\label{thm-2.1}` and Eq. `\eqref{Eq-2.1}` (lines 159–182): `inner_h22Monomial`,
    `h22Basis`, `h22Basis_apply_of_mem`, `thm_2_1_orthonormalBasis`.

## Formalization Notes

See `Papers/arxiv_2311_15192/DerivativeCharacterization.lean` and
`README.md#formalization-notes` for the $\mathcal{S}^2(\mathbb{D})$ norm-equivalence
discrepancy in lines 75 and 106.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric PaperLib Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2311_15192

/-! ### 1. Weight, Space, Kernel, and Basis -/

section WeightAndSpace

/-- Defining weight sequence $w_n = (n + 2)^5 / (n + 1)$ of $\mathcal{H}^2_2(\mathbb{D})$. -/
def h22Weight (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ 5 / ((n : ℝ) + 1)

/-- Definitional expansion of `h22Weight`. -/
theorem h22Weight_def (n : ℕ) : h22Weight n = ((n : ℝ) + 2) ^ 5 / ((n : ℝ) + 1) := rfl

/-- At `n = 0`, `h22Weight 0 = 32`. -/
@[simp, grind =] theorem h22Weight_zero : h22Weight 0 = 32 := by rw [h22Weight_def]; norm_num

/-- Every weight `h22Weight n` is strictly positive. -/
theorem h22Weight_pos (n : ℕ) : 0 < h22Weight n := by rw [h22Weight_def]; positivity

/-- Every weight `h22Weight n` is nonnegative. -/
theorem h22Weight_nonneg (n : ℕ) : 0 ≤ h22Weight n := (h22Weight_pos n).le

/-- `h22Weight` is an admissible disc weight. -/
theorem isDiscWeight_h22Weight : Complex.IsDiscWeight h22Weight := by
  simpa [h22Weight, Real.rpow_natCast] using Complex.isDiscWeight_nat_add_rpow_div 5 1

/-- Canonical `IsDiscWeight` instance for `h22Weight`. -/
instance instIsDiscWeightH22 : Complex.IsDiscWeight h22Weight := isDiscWeight_h22Weight

/-- The weighted Hardy Hilbert space $\mathcal{H}^2_2(\mathbb{D})$. -/
abbrev H22Space := Complex.WeightedHardySpace h22Weight

/-- Reproducing kernel power series $S(ζ) = \sum_{n=0}^\infty \frac{n+1}{(n+2)^5} ζ^n$. -/
def h22KernelSeries (ζ : ℂ) : ℂ := Complex.weightedKernelSeries h22Weight ζ

/-- Definitional expansion of `h22KernelSeries`. -/
theorem h22KernelSeries_def (ζ : ℂ) :
    h22KernelSeries ζ = Complex.weightedKernelSeries h22Weight ζ := rfl

/-- Explicit power series representation of `h22KernelSeries`. -/
theorem h22KernelSeries_eq_tsum (ζ : ℂ) :
    h22KernelSeries ζ = ∑' n : ℕ, (((n : ℂ) + 1) / ((n : ℂ) + 2) ^ 5) * ζ ^ n := by
  rw [h22KernelSeries_def, Complex.weightedKernelSeries_def]
  exact tsum_congr fun n ↦ by rw [h22Weight_def]; push_cast; rw [inv_div]

/-- Reproducing kernel element $K_w \in \mathcal{H}^2_2(\mathbb{D})$ for $w \in \mathbb{D}$. -/
def h22Kernel (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : H22Space :=
  Complex.WeightedHardySpace.reproducingKernel h22Weight hw

/-- Definitional expansion of `h22Kernel`. -/
theorem h22Kernel_def (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    h22Kernel w hw = Complex.WeightedHardySpace.reproducingKernel h22Weight hw := rfl

/-- Pointwise evaluation of `h22Kernel w hw` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem h22Kernel_apply_of_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : h22Kernel w hw z = h22KernelSeries (star w * z) := by
  rw [h22Kernel_def, h22KernelSeries_def,
    Complex.WeightedHardySpace.reproducingKernel_apply_of_mem h22Weight hw hz,
    Complex.weightedKernelSeries_def]
  exact tsum_congr fun n ↦ by rw [div_eq_inv_mul]; rfl

/-- Left reproducing property `⟪h22Kernel w hw, f⟫_ℂ = f w`. -/
@[simp, grind =] theorem inner_h22Kernel_left {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (f : H22Space) :
    ⟪h22Kernel w hw, f⟫_ℂ = f w := by
  rw [h22Kernel_def, Complex.WeightedHardySpace.inner_reproducingKernel_left h22Weight hw f]

/-- Right reproducing property `⟪f, h22Kernel w hw⟫_ℂ = star (f w)`. -/
@[simp, grind =] theorem inner_h22Kernel_right (f : H22Space) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ⟪f, h22Kernel w hw⟫_ℂ = star (f w) := by
  rw [h22Kernel_def, Complex.WeightedHardySpace.inner_reproducingKernel_right h22Weight hw f]
  rfl

/-- Canonical Schwarz conjugation $(\mathcal{J} f)(z) = \overline{f(\overline{z})}$ on `H22Space`.
-/
def h22SchwarzConj : H22Space ≃ₗᵢ⋆[ℂ] H22Space :=
  Complex.WeightedHardySpace.schwarzConj h22Weight

/-- Definitional expansion of `h22SchwarzConj`. -/
theorem h22SchwarzConj_def :
    h22SchwarzConj = Complex.WeightedHardySpace.schwarzConj h22Weight := rfl

/-- Pointwise evaluation of `h22SchwarzConj`. -/
@[simp, grind =] theorem h22SchwarzConj_apply (f : H22Space) (z : ℂ) :
    h22SchwarzConj f z = star (f (star z)) := by
  rw [h22SchwarzConj_def, Complex.WeightedHardySpace.schwarzConj_apply]

/-- `h22SchwarzConj` is a conjugation in the sense of `InnerProductSpace.IsConjugation`. -/
theorem isConjugation_h22SchwarzConj : InnerProductSpace.IsConjugation h22SchwarzConj := by
  rw [h22SchwarzConj_def]; exact Complex.WeightedHardySpace.isConjugation_schwarzConj

/-- Action of `h22SchwarzConj` on reproducing kernels. -/
@[simp] theorem h22SchwarzConj_h22Kernel {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    h22SchwarzConj (h22Kernel w hw) = h22Kernel (star w) (by simpa using hw) := by
  rw [h22SchwarzConj_def, h22Kernel_def, h22Kernel_def,
    Complex.WeightedHardySpace.schwarzConj_reproducingKernel hw]

/-- Analytic monomial $z \mapsto z^n$ in `H22Space`. -/
def h22Monomial (n : ℕ) : H22Space := Complex.WeightedHardySpace.monomial h22Weight n

/-- Definitional expansion of `h22Monomial`. -/
theorem h22Monomial_def (n : ℕ) :
    h22Monomial n = Complex.WeightedHardySpace.monomial h22Weight n := rfl

/-- Pointwise evaluation of `h22Monomial n` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem h22Monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    h22Monomial n z = z ^ n := by
  rw [h22Monomial_def, Complex.WeightedHardySpace.monomial_apply_of_mem h22Weight n hz]

/-- Squared norm of `h22Monomial n` in `H22Space`. -/
theorem norm_h22Monomial_sq (n : ℕ) : ‖h22Monomial n‖ ^ 2 = h22Weight n := by
  rw [h22Monomial_def, Complex.WeightedHardySpace.norm_monomial,
    Real.sq_sqrt (h22Weight_nonneg n)]

/-- Norm of `h22Monomial n` in `H22Space`. -/
theorem norm_h22Monomial (n : ℕ) : ‖h22Monomial n‖ = Real.sqrt (h22Weight n) := by
  rw [h22Monomial_def, Complex.WeightedHardySpace.norm_monomial]

/-- Orthogonality of monomials in `H22Space`. -/
theorem inner_h22Monomial (m n : ℕ) :
    ⟪h22Monomial m, h22Monomial n⟫_ℂ = if m = n then (h22Weight n : ℂ) else 0 := by
  rw [h22Monomial_def, h22Monomial_def, Complex.WeightedHardySpace.inner_monomial]

/-- Canonical orthonormal monomial Hilbert basis $e_n(z) = \sqrt{\frac{n+1}{(n+2)^5}} z^n$
of `H22Space`. -/
def h22Basis : HilbertBasis ℕ ℂ H22Space :=
  Complex.WeightedHardySpace.hilbertBasis h22Weight

/-- Definitional expansion of `h22Basis`. -/
theorem h22Basis_def : h22Basis = Complex.WeightedHardySpace.hilbertBasis h22Weight := rfl

/-- Explicit pointwise value of `h22Basis n` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem h22Basis_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    h22Basis n z = (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 5) : ℂ) * z ^ n := by
  rw [h22Basis_def, Complex.WeightedHardySpace.hilbertBasis_apply,
    Complex.WeightedHardySpace.smul_apply,
    Complex.WeightedHardySpace.monomial_apply_of_mem h22Weight n hz,
    h22Weight_def, ← Complex.ofReal_inv, ← Real.sqrt_inv, inv_div]

end WeightAndSpace

/-! ### 2. Zeta Series Identity and Numerical Bounds -/

section ZetaSeries

/-- The real value $\zeta(4) - \zeta(5)$, equal to $\sum_{n=0}^\infty \frac{n+1}{(n+2)^5}$. -/
def h22ZetaDiff : ℝ := (riemannZeta 4 - riemannZeta 5).re

/-- Definitional expansion of `h22ZetaDiff`. -/
theorem h22ZetaDiff_def : h22ZetaDiff = (riemannZeta 4 - riemannZeta 5).re := rfl

private lemma inv_h22Weight_eq_sub (n : ℕ) :
    (h22Weight n)⁻¹ = ((n : ℝ) + 2)⁻¹ ^ 4 - ((n : ℝ) + 2)⁻¹ ^ 5 := by
  rw [h22Weight_def, inv_div]; have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn]; ring

private lemma summable_inv_add_two_pow {p : ℕ} (hp : 1 < p) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ ^ p := by
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ))⁻¹ ^ p :=
    ((Real.summable_one_div_nat_pow (p := p)).mpr hp).congr fun n ↦ by rw [one_div, inv_pow]
  refine ((summable_nat_add_iff 2).mpr hbase).congr fun n ↦ ?_
  simp only [Nat.cast_add, Nat.cast_ofNat]

/-- The reciprocals of `h22Weight` are summable. -/
theorem summable_inv_h22Weight : Summable fun n : ℕ ↦ (h22Weight n)⁻¹ :=
  ((summable_inv_add_two_pow (p := 4) (by norm_num)).sub
    (summable_inv_add_two_pow (p := 5) (by norm_num))).congr fun n ↦
    (inv_h22Weight_eq_sub n).symm

private lemma riemannZeta_nat_re_eq_tsum_add_two {p : ℕ} (hp : 1 < p) :
    (riemannZeta p).re = 1 + ∑' n : ℕ, ((n : ℝ) + 2)⁻¹ ^ p := by
  have hsum_real : Summable fun n : ℕ ↦ ((n : ℝ))⁻¹ ^ p :=
    ((Real.summable_one_div_nat_pow (p := p)).mpr hp).congr fun n ↦ by rw [one_div, inv_pow]
  have hcz : riemannZeta p = ((∑' n : ℕ, ((n : ℝ))⁻¹ ^ p : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hp, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; rw [one_div, inv_pow]
  rw [hcz, Complex.ofReal_re, hsum_real.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hsum_real).tsum_eq_zero_add]
  have hp0 : p ≠ 0 := by omega
  have h0 : ((0 : ℕ) : ℝ)⁻¹ ^ p = 0 := by simp [hp0]
  have h1 : (((0 : ℕ) + 1 : ℕ) : ℝ)⁻¹ ^ p = 1 := by norm_num
  rw [h0, h1, zero_add]
  congr 1; exact tsum_congr fun n ↦ by simp only [Nat.cast_add, Nat.cast_one]; ring_nf

/-- Exact evaluation $\sum_{n=0}^\infty \frac{n+1}{(n+2)^5} = \zeta(4) - \zeta(5)$. -/
theorem tsum_inv_h22Weight_eq : (∑' n : ℕ, (h22Weight n)⁻¹) = h22ZetaDiff := by
  rw [h22ZetaDiff_def, Complex.sub_re,
    show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num,
    riemannZeta_nat_re_eq_tsum_add_two (p := 4) (by norm_num),
    riemannZeta_nat_re_eq_tsum_add_two (p := 5) (by norm_num)]
  have h4 := summable_inv_add_two_pow (p := 4) (by norm_num)
  have h5 := summable_inv_add_two_pow (p := 5) (by norm_num)
  rw [show (1 + ∑' n : ℕ, ((n : ℝ) + 2)⁻¹ ^ 4) - (1 + ∑' n : ℕ, ((n : ℝ) + 2)⁻¹ ^ 5) =
      (∑' n : ℕ, ((n : ℝ) + 2)⁻¹ ^ 4) - ∑' n : ℕ, ((n : ℝ) + 2)⁻¹ ^ 5 by ring, ← h4.tsum_sub h5]
  exact tsum_congr inv_h22Weight_eq_sub

private lemma tsum_inv_h22Weight_eq_add_tail :
    (∑' n : ℕ, (h22Weight n)⁻¹) = (307 : ℝ) / 7776 + ∑' k : ℕ, (h22Weight (k + 2))⁻¹ := by
  rw [summable_inv_h22Weight.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr summable_inv_h22Weight).tsum_eq_zero_add]
  have hv0 : (h22Weight 0)⁻¹ = 1 / 32 := by rw [h22Weight_zero]; norm_num
  have hv1 : (h22Weight 1)⁻¹ = 2 / 243 := by rw [h22Weight_def]; norm_num
  have htail : (∑' k : ℕ, (h22Weight (k + 1 + 1))⁻¹) = ∑' k : ℕ, (h22Weight (k + 2))⁻¹ :=
    tsum_congr fun k ↦ by ring_nf
  rw [hv0, zero_add, hv1, htail]; ring

/-- Lower bound $307 / 7776 < \zeta(4) - \zeta(5)$. -/
theorem h22ZetaDiff_gt : (307 : ℝ) / 7776 < h22ZetaDiff := by
  rw [← tsum_inv_h22Weight_eq, tsum_inv_h22Weight_eq_add_tail]
  have hle : (h22Weight 2)⁻¹ ≤ ∑' k : ℕ, (h22Weight (k + 2))⁻¹ :=
    ((summable_nat_add_iff 2).mpr summable_inv_h22Weight).le_tsum 0 fun k _ ↦
      inv_nonneg.mpr (h22Weight_nonneg _)
  linarith [inv_pos.mpr (h22Weight_pos 2)]

private lemma tsum_tail_two_inv_h22Weight_le :
    (∑' k : ℕ, (h22Weight (k + 2))⁻¹) ≤ (1 : ℝ) / 81 := by
  let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3)⁻¹ ^ 3
  let tele : ℕ → ℝ := fun k ↦ (1 : ℝ) / 3 * (g k - g (k + 1))
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, one_div]; ring_nf
    simpa [g] using hinv.pow 3
  have hpart_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, tele k) atTop (𝓝 (1 / 81 : ℝ)) := by
    have hsum_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, tele k) =
        fun N : ℕ ↦ (1 : ℝ) / 3 * (g 0 - g N) := funext fun N ↦ by
      dsimp only [tele]; rw [← Finset.mul_sum, Finset.sum_range_sub' g N]
    rw [hsum_eq]
    have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / 3 * (g 0 - g N)) atTop
        (𝓝 ((1 : ℝ) / 3 * (g 0 - 0))) :=
      (tendsto_const_nhds (x := (1 : ℝ) / 3)).mul ((tendsto_const_nhds (x := g 0)).sub hg_tend)
    rwa [show (1 : ℝ) / 3 * (g 0 - 0) = 1 / 81 by dsimp only [g]; norm_num] at hlim
  have htele_nn : ∀ k : ℕ, 0 ≤ tele k := fun k ↦ by
    dsimp only [tele, g]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3)
      (by push_cast; linarith : (k : ℝ) + 3 ≤ ((k + 1 : ℕ) : ℝ) + 3)
    linarith [pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hinv 3]
  have htele_has := (hasSum_iff_tendsto_nat_of_nonneg htele_nn (1 / 81)).mpr hpart_tend
  have hle_term : ∀ k : ℕ, (h22Weight (k + 2))⁻¹ ≤ tele k := fun k ↦ by
    dsimp only [tele, g]; rw [h22Weight_def, inv_div]; push_cast
    set u : ℝ := (k : ℝ) + 3
    have hu : (0 : ℝ) < u := by dsimp [u]; positivity
    have hu1 : (0 : ℝ) < u + 1 := by linarith
    rw [show (k : ℝ) + 2 + 1 = u by dsimp [u]; ring,
      show (k : ℝ) + 2 + 2 = u + 1 by dsimp [u]; ring,
      show (k : ℝ) + 1 + 3 = u + 1 by dsimp [u]; ring, ← sub_nonneg,
      show (1 : ℝ) / 3 * (u⁻¹ ^ 3 - (u + 1)⁻¹ ^ 3) - u / (u + 1) ^ 5 =
        (9 * u ^ 3 + 10 * u ^ 2 + 5 * u + 1) / (3 * u ^ 3 * (u + 1) ^ 5) by
        field_simp [hu.ne', hu1.ne']; ring]
    positivity
  rw [← htele_has.tsum_eq]
  exact ((summable_nat_add_iff 2).mpr summable_inv_h22Weight).tsum_le_tsum hle_term
    htele_has.summable

/-- Upper bound $\zeta(4) - \zeta(5) < 1 / 16$. -/
theorem h22ZetaDiff_lt : h22ZetaDiff < (1 : ℝ) / 16 := by
  rw [← tsum_inv_h22Weight_eq, tsum_inv_h22Weight_eq_add_tail]
  linarith [tsum_tail_two_inv_h22Weight_le]

/-- Positivity of `h22ZetaDiff`. -/
theorem h22ZetaDiff_pos : 0 < h22ZetaDiff := lt_trans (by norm_num) h22ZetaDiff_gt

/-- Upper bound $\sum_{m=0}^\infty (w_{m+1})^{-1} \le 5 / 243$ on the tail starting at $n = 1$. -/
theorem tsum_tail_inv_h22Weight_le : (∑' m : ℕ, (h22Weight (m + 1))⁻¹) ≤ (5 : ℝ) / 243 := by
  rw [((summable_nat_add_iff 1).mpr summable_inv_h22Weight).tsum_eq_zero_add]
  have hv1 : (h22Weight (0 + 1))⁻¹ = 2 / 243 := by rw [h22Weight_def]; norm_num
  have hshift : (∑' k : ℕ, (h22Weight (k + 1 + 1))⁻¹) = ∑' k : ℕ, (h22Weight (k + 2))⁻¹ :=
    tsum_congr fun k ↦ by ring_nf
  rw [hv1, hshift]; linarith [tsum_tail_two_inv_h22Weight_le]

end ZetaSeries

/-! ### 3. Uniform Supremum Norm -/

section SupNorm

/-- Uniform supremum norm $\|f\|_\infty = \sup_{z \in \mathbb{D}} |f(z)|$ on `H22Space`. -/
def h22SupNorm (f : H22Space) : ℝ := ⨆ z : ball (0 : ℂ) 1, ‖f z‖

/-- Definitional expansion of `h22SupNorm`. -/
theorem h22SupNorm_def (f : H22Space) : h22SupNorm f = ⨆ z : ball (0 : ℂ) 1, ‖f z‖ := rfl

/-- Pointwise norms on `Metric.ball (0 : ℂ) 1` of any `f : H22Space` are bounded above. -/
theorem bddAbove_norm_apply_ball (f : H22Space) :
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖) :=
  ⟨Real.sqrt (∑' n : ℕ, (h22Weight n)⁻¹) * ‖f‖, by
    rintro _ ⟨z, rfl⟩
    exact WeightedHardySpace.norm_apply_le_sqrt_tsum_inv summable_inv_h22Weight f z.1⟩

/-- Nonnegativity of `h22SupNorm`. -/
theorem h22SupNorm_nonneg (f : H22Space) : 0 ≤ h22SupNorm f := by
  rw [h22SupNorm_def]
  exact (norm_nonneg (f 0)).trans
    (le_ciSup (bddAbove_norm_apply_ball f) ⟨0, mem_ball_self zero_lt_one⟩)

/-- Every pointwise norm `‖f z‖` is bounded by `h22SupNorm f`. -/
theorem norm_apply_le_h22SupNorm (f : H22Space) (z : ℂ) : ‖f z‖ ≤ h22SupNorm f := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [h22SupNorm_def]; exact le_ciSup (bddAbove_norm_apply_ball f) ⟨z, hz⟩
  · rw [f.eq_zero_of_notMem hz, norm_zero]; exact h22SupNorm_nonneg f

/-- Characterization of `h22SupNorm f ≤ C` as a uniform pointwise bound on `Metric.ball (0 : ℂ) 1`.
-/
theorem h22SupNorm_le_iff (f : H22Space) (C : ℝ) :
    h22SupNorm f ≤ C ↔ ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C :=
  ⟨fun h z hz ↦ (norm_apply_le_h22SupNorm f z).trans h,
    fun h ↦ by rw [h22SupNorm_def]; exact ciSup_le fun z ↦ h z.1 z.2⟩

/-- Every monomial `h22Monomial n` has unit supremum norm `h22SupNorm (h22Monomial n) = 1`. -/
theorem h22SupNorm_monomial (n : ℕ) : h22SupNorm (h22Monomial n) = 1 := by
  refine le_antisymm ((h22SupNorm_le_iff _ _).mpr fun z hz ↦ ?_) ?_
  · rw [h22Monomial_apply_of_mem n hz, norm_pow]
    exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  · have htend : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using ((continuous_pow n : Continuous fun r : ℝ ↦ r ^ n).tendsto 1).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
    have hle := norm_apply_le_h22SupNorm (h22Monomial n) (r : ℂ)
    rwa [h22Monomial_apply_of_mem n hr_ball, norm_pow, Complex.norm_of_nonneg hr.1.le] at hle

end SupNorm

/-! ### 4. Polynomials, Strict Inclusion in $H^2(\mathbb{D})$, and Orthonormal Basis -/

section StructureAndBasis

private lemma sum_h22_apply (s : Finset ℕ) (g : ℕ → H22Space) (z : ℂ) :
    (∑ n ∈ s, g n) z = ∑ n ∈ s, g n z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WeightedHardySpace.add_apply, ih]

private lemma eval_sum_h22Monomial (r : Polynomial ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (r.sum fun n c ↦ c • h22Monomial n) z = r.eval z := by
  rw [Polynomial.sum_def, sum_h22_apply, Polynomial.eval_eq_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [hz]

/-- Canonical `ℂ`-linear embedding of `Polynomial ℂ` into `H22Space`. -/
def polyToH22 : Polynomial ℂ →ₗ[ℂ] H22Space where
  toFun p := p.sum fun n c ↦ c • h22Monomial n
  map_add' p q := WeightedHardySpace.ext fun z hz ↦ by
    simp [eval_sum_h22Monomial _ hz, Polynomial.eval_add]
  map_smul' c p := WeightedHardySpace.ext fun z hz ↦ by
    simp [eval_sum_h22Monomial _ hz, Polynomial.eval_smul]

/-- Pointwise evaluation of `polyToH22 p` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem polyToH22_apply_of_mem (p : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : polyToH22 p z = p.eval z :=
  eval_sum_h22Monomial p hz

/-- Explicit power series $f(z) = \sum_{n=0}^\infty \sqrt{\frac{n+1}{(n+2)^5}} z^n$ witnessing
that $\mathcal{H}^2_2(\mathbb{D})$ is a proper subset of $H^2(\mathbb{D})$. -/
def exampleNotInH22Series (z : ℂ) : ℂ :=
  ∑' n : ℕ, (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 5) : ℂ) * z ^ n

private lemma exampleNotInH22_summable :
    Summable fun n : ℕ ↦
      ‖(Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 5) : ℂ)‖ ^ 2 * (1 : ℝ) := by
  refine summable_inv_h22Weight.congr fun n ↦ ?_
  rw [mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    h22Weight_def, inv_div]

/-- The Hardy-space element $f(z) = \sum_{n=0}^\infty \sqrt{\frac{n+1}{(n+2)^5}} z^n$ in
`Complex.DiskHardySpace 2`. -/
def exampleNotInH22Hardy : Complex.DiskHardySpace 2 :=
  WeightedHardySpace.diskHardyTwoEquiv.symm
    (WeightedHardySpace.ofCoeff (β := fun _ : ℕ ↦ (1 : ℝ))
      (fun n : ℕ ↦ (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 5) : ℂ))
      (by exact exampleNotInH22_summable))

/-- Pointwise evaluation of `exampleNotInH22Hardy` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem exampleNotInH22Hardy_apply_of_mem {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : exampleNotInH22Hardy z = exampleNotInH22Series z := by
  rw [exampleNotInH22Hardy, WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun,
    WeightedHardySpace.ofCoeff_apply_of_mem _ _ hz, exampleNotInH22Series]

/-- Taylor coefficients of `exampleNotInH22Hardy` at `0`. -/
theorem coeff_exampleNotInH22Hardy (n : ℕ) :
    (WeightedHardySpace.diskHardyTwoEquiv exampleNotInH22Hardy).coeff n =
      (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 5) : ℂ) := by
  rw [exampleNotInH22Hardy, LinearIsometryEquiv.apply_symm_apply,
    WeightedHardySpace.coeff_ofCoeff]

/-- Squared $H^2$ norm of `exampleNotInH22Hardy`, equal to $\zeta(4) - \zeta(5)$. -/
theorem norm_exampleNotInH22Hardy_sq : ‖exampleNotInH22Hardy‖ ^ 2 = h22ZetaDiff := by
  rw [← WeightedHardySpace.diskHardyTwoEquiv.norm_map exampleNotInH22Hardy,
    WeightedHardySpace.norm_sq_eq_tsum, ← tsum_inv_h22Weight_eq]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_exampleNotInH22Hardy, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), h22Weight_def, inv_div]

/-- `h22Basis` is an orthonormal family in `H22Space`. -/
theorem orthonormal_h22Basis : Orthonormal ℂ h22Basis := h22Basis.orthonormal

/-- The `ℂ`-linear span of `h22Basis` is dense in `H22Space`. -/
theorem dense_span_h22Basis :
    Dense (Submodule.span ℂ (Set.range h22Basis) : Set H22Space) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, h22Basis.dense_span,
    Submodule.top_coe]

/-- The sequence $e_n(z) = \sqrt{\frac{n+1}{(n+2)^5}} z^n$ forms an orthonormal Hilbert basis for
`H22Space`. -/
theorem thm_2_1_orthonormalBasis :
    Orthonormal ℂ h22Basis ∧
      Dense (Submodule.span ℂ (Set.range h22Basis) : Set H22Space) ∧
      ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        h22Basis n z = (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 5) : ℂ) * z ^ n :=
  ⟨orthonormal_h22Basis, dense_span_h22Basis, fun n {_} hz ↦ h22Basis_apply_of_mem n hz⟩

end StructureAndBasis

end Papers.arxiv_2311_15192
