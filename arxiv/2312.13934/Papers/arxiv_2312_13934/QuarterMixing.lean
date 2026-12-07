module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v2,
   https://arxiv.org/abs/2312.13934v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.LatticeIterates

import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quarter-Plane Exponential Weight Bounds and Godefroy–Shapiro Mixing Engine

This module develops the analytic eigenvector engine underlying Statement 1 of `\label{nxn}` in
`arXiv:2312.13934v2` (Section 4, first proof via the Godefroy–Shapiro criterion) on the rooted
quarter-plane lattice $\mathbb{N} \times \mathbb{N}$. All results in this module are proved under
standard Lean axioms:

- **Exponential weight extraction**: passing from
  $\limsup_{i+j \to \infty} |\mu_{i,j}|^{1/(i+j)} < 2$ (or an eventual root bound
  $|\mu_{i,j}|^{1/(i+j)} \le q' < 2$) to a uniform exponential bound
  $|\mu_{i,j}| \le C r^{i+j}$ with $1 < r < 2$ and $C > 0$.
- **Two-parameter eigenvector profiles**: summability in $\ell^p(\mathbb{N} \times \mathbb{N})$
  ($1 \le p < \infty$), cofinite vanishing, and the eigenvalue identity
  $f_{r,s}(i, j+1) + f_{r,s}(i+1, j) = s(r^2 + r) f_{r,s}(i, j)$ for
  $f_{r,s}(i, j) = r^{i + 2j} s^{i + j}$.
- **Completeness of eigenvector subfamilies and topological mixing**: Hahn–Banach separation,
  analyticity in $s$ (isolated zeros of power series), and polynomial root finiteness in $r$ show
  that both $\{|\lambda| < 1\}$ and $\{|\lambda| > 1\}$ eigenspaces have dense linear span,
  yielding topological mixing by the Godefroy–Shapiro criterion.

## Main declarations

- **Exponential weight bounds**:
  `Papers.arxiv_2312_13934.exists_quarter_weight_pow_bound_of_eventually`,
  `Papers.arxiv_2312_13934.exists_quarter_eventually_lt_two_of_limsup_lt_two`.
- **Two-parameter eigenvector profiles**:
  `Papers.arxiv_2312_13934.quarter_eigen_memℓp`,
  `Papers.arxiv_2312_13934.quarter_eigen_tendsto_cofinite`,
  `Papers.arxiv_2312_13934.quarter_eigen_formula`.
- **Abstract quarter-plane Godefroy–Shapiro mixing engine**:
  `Papers.arxiv_2312_13934.quarter_isTopologicallyMixing_of_pow_bound`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Section 4, first
proof of Statement 1 of `\label{nxn}`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Exponential weight control from $\limsup$ and eventual bounds -/

section QuarterWeightBounds

/-- From an eventual root bound `‖μ (i, j)‖ ^ (1 / (i + j)) ≤ q'` for `i + j ≥ M₀` with `q' < 2`,
extract global constants `r ∈ (1, 2)` and `C > 0` such that `‖μ (i, j)‖ ≤ C * r ^ (i + j)` for all
`i, j : ℕ`. -/
theorem exists_quarter_weight_pow_bound_of_eventually {μ : ℕ × ℕ → ℂ} {q' : ℝ}
    (hq' : q' < 2) {M₀ : ℕ}
    (hbound : ∀ i j : ℕ, M₀ ≤ i + j → ‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ)) ≤ q') :
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * r ^ (i + j) := by
  let q₀ : ℝ := max (3 / 2) q'
  have hq₀_lt2 : q₀ < 2 := by dsimp only [q₀]; rw [max_lt_iff]; exact ⟨by norm_num, hq'⟩
  let r : ℝ := (q₀ + 2) / 2
  have hr_gt1 : 1 < r := by
    have : (3 / 2 : ℝ) ≤ q₀ := le_max_left _ _; dsimp only [r]; linarith
  have hr_lt2 : r < 2 := by dsimp only [r]; linarith
  let M : ℕ := max M₀ 1
  have hfar : ∀ i j : ℕ, M ≤ i + j → ‖μ (i, j)‖ ≤ r ^ (i + j) := fun i j hij ↦ by
    have hij_pos : 0 < i + j := lt_of_lt_of_le (by dsimp only [M]; omega) hij
    have hle := (hbound i j ((le_max_left M₀ 1).trans hij)).trans (le_max_right (3 / 2) q')
    have hrpow : (‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ))) ^ ((i + j : ℕ) : ℝ) = ‖μ (i, j)‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (by positivity), Real.rpow_one]
    calc ‖μ (i, j)‖
        = (‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ))) ^ ((i + j : ℕ) : ℝ) := hrpow.symm
      _ ≤ q₀ ^ ((i + j : ℕ) : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle (by positivity)
      _ = q₀ ^ (i + j) := Real.rpow_natCast q₀ (i + j)
      _ ≤ r ^ (i + j) := pow_le_pow_left₀ (by linarith [le_max_left (3 / 2 : ℝ) q'])
          (by dsimp only [r]; linarith) _
  let F : Finset (ℕ × ℕ) := (Finset.range M).product (Finset.range M)
  let C : ℝ := max 1 (F.sup' ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by dsimp only [M]; omega),
     Finset.mem_range.mpr (by dsimp only [M]; omega)⟩⟩ fun p ↦ ‖μ p‖ / r ^ (p.1 + p.2))
  refine ⟨r, hr_gt1, hr_lt2, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun i j ↦ ?_⟩
  by_cases hij : M ≤ i + j
  · exact (hfar i j hij).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have hmem : (i, j) ∈ F := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hle : ‖μ (i, j)‖ / r ^ (i + j) ≤ C :=
      (Finset.le_sup' (fun p : ℕ × ℕ ↦ ‖μ p‖ / r ^ (p.1 + p.2)) hmem).trans (le_max_right _ _)
    exact (div_le_iff₀ (by positivity)).mp hle

/-- If `(i, j) ↦ ‖μ (i, j)‖ ^ (1 / (i + j))` is bounded above along `i + j → ∞` and its
`Filter.limsup` is strictly less than `2`, then there exist `q₀ < 2` and `M₀ : ℕ` such that
`‖μ (i, j)‖ ^ (1 / (i + j)) ≤ q₀` whenever `M₀ ≤ i + j`. -/
theorem exists_quarter_eventually_lt_two_of_limsup_lt_two {μ : ℕ × ℕ → ℂ}
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop)
      (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
    (hlim : Filter.limsup (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < 2) :
    ∃ q₀ : ℝ, q₀ < 2 ∧ ∃ M₀ : ℕ,
      ∀ i j : ℕ, M₀ ≤ i + j → ‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ)) ≤ q₀ := by
  let L : ℝ := Filter.limsup (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
    (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop)
  let q₀ : ℝ := (L + 2) / 2
  have hq₀_lt2 : q₀ < 2 := by dsimp only [q₀]; linarith
  have hev : ∀ᶠ p : ℕ × ℕ in Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop,
      ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)) < q₀ :=
    Filter.eventually_lt_of_limsup_lt (by dsimp only [q₀]; linarith) hbdd_limsup
  rw [Filter.eventually_comap] at hev
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨q₀, hq₀_lt2, M₀, fun i j hij ↦ (hM₀ (i + j) hij (i, j) rfl).le⟩

end QuarterWeightBounds

/-! ### 2. Quarter-plane eigenvector mixing engine (Godefroy–Shapiro criterion) -/

section QuarterMixingEngine

private lemma quarter_eigen_coord_bound {μ : ℕ × ℕ → ℂ} {q' C : ℝ}
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * q' ^ (i + j))
    {r : ℝ} (hr : 1 ≤ r) (s : ℂ) (i j : ℕ) :
    ‖μ (i, j) * ((r : ℂ) ^ (i + 2 * j) * s ^ (i + j))‖ ≤
      C * (q' * r ^ 2 * ‖s‖) ^ (i + j) := by
  have hpow_r : r ^ (i + 2 * j) ≤ (r ^ 2) ^ (i + j) := by
    calc r ^ (i + 2 * j) ≤ r ^ (2 * (i + j)) := pow_le_pow_right₀ hr (by omega)
      _ = (r ^ 2) ^ (i + j) := pow_mul r 2 (i + j)
  have hnorm_r : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr)]
  calc ‖μ (i, j) * ((r : ℂ) ^ (i + 2 * j) * s ^ (i + j))‖
      = ‖μ (i, j)‖ * (r ^ (i + 2 * j) * ‖s‖ ^ (i + j)) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, hnorm_r]
    _ ≤ (C * q' ^ (i + j)) * ((r ^ 2) ^ (i + j) * ‖s‖ ^ (i + j)) := by
        refine mul_le_mul (hmu i j)
          (mul_le_mul_of_nonneg_right hpow_r (by positivity)) (by positivity) ?_
        calc (0 : ℝ) ≤ ‖μ (i, j)‖ := norm_nonneg _
          _ ≤ C * q' ^ (i + j) := hmu i j
    _ = C * (q' * r ^ 2 * ‖s‖) ^ (i + j) := by rw [mul_pow, mul_pow]; ring

private lemma quarter_geom_summable_of_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Summable fun v : ℕ × ℕ ↦ a ^ (v.1 + v.2) := by
  have hg : Summable fun n : ℕ ↦ a ^ n := summable_geometric_of_lt_one ha0 ha1
  refine (hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun v ↦ ?_
  rw [pow_add]

/-- Under the exponential weight bound `‖μ (i, j)‖ ≤ C * q' ^ (i + j)` (`q' > 1`, `C > 0`), the
weighted quarter-plane eigenvector profile `v ↦ μ v * (r ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2))`
belongs to `ℓ^p(ℕ × ℕ)` (`1 ≤ p < ∞`) whenever `1 ≤ r` and `q' * r ^ 2 * ‖s‖ < 1`. -/
theorem quarter_eigen_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ × ℕ → ℂ} {q' C : ℝ} (hq'_gt1 : 1 < q') (hC : 0 < C)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * q' ^ (i + j))
    {r : ℝ} (hr : 1 ≤ r) {s : ℂ} (hs : q' * r ^ 2 * ‖s‖ < 1) :
    Memℓp (fun v : ℕ × ℕ ↦ μ v * ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2))) p := by
  let θ : ℝ := q' * r ^ 2 * ‖s‖
  have hθ_nn : 0 ≤ θ := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (norm_nonneg _)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hθp_lt1 : θ ^ p.toReal < 1 := Real.rpow_lt_one hθ_nn hs hp_pos
  have hsum : Summable fun v : ℕ × ℕ ↦
      ‖μ v * ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2))‖ ^ p.toReal := by
    refine ((quarter_geom_summable_of_lt_one (Real.rpow_nonneg hθ_nn p.toReal) hθp_lt1).mul_left
      (C ^ p.toReal)).of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨i, j⟩ ↦ ?_
    calc ‖μ (i, j) * ((r : ℂ) ^ (i + 2 * j) * s ^ (i + j))‖ ^ p.toReal
        ≤ (C * θ ^ (i + j)) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) (quarter_eigen_coord_bound hmu hr s i j) hp_pos.le
      _ = C ^ p.toReal * (θ ^ (i + j)) ^ p.toReal := Real.mul_rpow hC.le (by positivity)
      _ = C ^ p.toReal * (θ ^ p.toReal) ^ (i + j) := by
          rw [← Real.rpow_natCast θ (i + j), ← Real.rpow_mul hθ_nn, mul_comm ((i + j : ℕ) : ℝ),
            Real.rpow_mul hθ_nn, Real.rpow_natCast]
  exact (memℓp_gen_iff hp_pos).mpr hsum

/-- Under the exponential weight bound `‖μ (i, j)‖ ≤ C * q' ^ (i + j)` (`q' > 1`), the weighted
quarter-plane eigenvector profile `v ↦ μ v * (r ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2))` tends to `0`
along `Filter.cofinite` whenever `1 ≤ r` and `q' * r ^ 2 * ‖s‖ < 1`. -/
theorem quarter_eigen_tendsto_cofinite {μ : ℕ × ℕ → ℂ} {q' C : ℝ}
    (hq'_gt1 : 1 < q') (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * q' ^ (i + j))
    {r : ℝ} (hr : 1 ≤ r) {s : ℂ} (hs : q' * r ^ 2 * ‖s‖ < 1) :
    Filter.Tendsto (fun v : ℕ × ℕ ↦ μ v * ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)))
      Filter.cofinite (nhds 0) := by
  let θ : ℝ := q' * r ^ 2 * ‖s‖
  have hθ_nn : 0 ≤ θ := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (norm_nonneg _)
  have hsum : Summable fun v : ℕ × ℕ ↦
      ‖μ v * ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2))‖ :=
    ((quarter_geom_summable_of_lt_one hθ_nn hs).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun ⟨i, j⟩ ↦ quarter_eigen_coord_bound hmu hr s i j)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_cofinite_zero

/-- Pointwise eigenvalue identity on `ℕ × ℕ` for the two-parameter profile
`f_{r, s}(i, j) = r ^ (i + 2 * j) * s ^ (i + j)` with eigenvalue `s * (r ^ 2 + r)`. -/
theorem quarter_eigen_formula (r : ℝ) (s : ℂ) (i j : ℕ) :
    ((r : ℂ) ^ (i + 2 * (j + 1)) * s ^ (i + (j + 1))) +
        ((r : ℂ) ^ ((i + 1) + 2 * j) * s ^ ((i + 1) + j)) =
      (s * ((r : ℂ) ^ 2 + (r : ℂ))) * ((r : ℂ) ^ (i + 2 * j) * s ^ (i + j)) := by
  rw [show i + 2 * (j + 1) = (i + 2 * j) + 2 by omega,
    show i + (j + 1) = (i + j) + 1 by omega,
    show (i + 1) + 2 * j = (i + 2 * j) + 1 by omega,
    show (i + 1) + j = (i + j) + 1 by omega]
  simp only [pow_add, pow_one]; ring

private lemma quarter_antidiag_sum_zero_of_open_vanish {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {μ : ℕ × ℕ → ℂ} {q' C : ℝ} (hq'_gt1 : 1 < q') (hC : 0 < C)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * q' ^ (i + j))
    (basis : ℕ × ℕ → X) (hnorm : ∀ v, ‖basis v‖ = ‖μ v‖)
    (eigvec : ℝ → ℂ → X)
    (hasSum_eig : ∀ (r : ℝ) (s : ℂ),
      1 ≤ r → q' * r ^ 2 * ‖s‖ < 1 →
        HasSum (fun v : ℕ × ℕ ↦ ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)) • basis v)
          (eigvec r s))
    {rmin rmax a b : ℝ} (hr1 : 1 ≤ rmin)
    (ha_nn : 0 ≤ a) (hab : a < b) (hb_le : ∀ r ∈ Set.Ioo rmin rmax, b ≤ (q' * r ^ 2)⁻¹)
    (φ : StrongDual ℂ X) (hφ_eig : ∀ (r : ℝ) (s : ℂ),
      r ∈ Set.Ioo rmin rmax → a < ‖s‖ → ‖s‖ < b → φ (eigvec r s) = 0)
    {r : ℝ} (hr_mem : r ∈ Set.Ioo rmin rmax) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (r : ℂ) ^ (k + 2 * (m - k)) * φ (basis (k, m - k))) = 0 := by
  have hr1' : 1 ≤ r := hr1.trans hr_mem.1.le
  have hb_inv : b ≤ (q' * r ^ 2)⁻¹ := hb_le r hr_mem
  have hnorm_term : ∀ (s : ℂ) (v : ℕ × ℕ),
      ‖φ (((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)) • basis v)‖ ≤
        ‖φ‖ * C * (q' * r ^ 2 * ‖s‖) ^ (v.1 + v.2) := fun s ⟨i, j⟩ ↦ by
    have hcoeff : ‖(r : ℂ) ^ (i + 2 * j) * s ^ (i + j)‖ * ‖basis (i, j)‖ =
        ‖μ (i, j) * ((r : ℂ) ^ (i + 2 * j) * s ^ (i + j))‖ := by
      rw [hnorm (i, j), norm_mul, norm_mul, norm_mul]; ring
    calc ‖φ (((r : ℂ) ^ (i + 2 * j) * s ^ (i + j)) • basis (i, j))‖
        ≤ ‖φ‖ * ‖((r : ℂ) ^ (i + 2 * j) * s ^ (i + j)) • basis (i, j)‖ := φ.le_opNorm _
      _ = ‖φ‖ * (‖(r : ℂ) ^ (i + 2 * j) * s ^ (i + j)‖ * ‖basis (i, j)‖) := by rw [norm_smul]
      _ = ‖φ‖ * ‖μ (i, j) * ((r : ℂ) ^ (i + 2 * j) * s ^ (i + j))‖ := by rw [hcoeff]
      _ ≤ ‖φ‖ * (C * (q' * r ^ 2 * ‖s‖) ^ (i + j)) :=
          mul_le_mul_of_nonneg_left (quarter_eigen_coord_bound hmu hr1' s i j) (norm_nonneg _)
      _ = ‖φ‖ * C * (q' * r ^ 2 * ‖s‖) ^ (i + j) := by ring
  let coeff : ℕ → ℂ := fun n ↦
    ∑ k ∈ Finset.range (n + 1), (r : ℂ) ^ (k + 2 * (n - k)) * φ (basis (k, n - k))
  have hsum_anti : ∀ s : ℂ, ‖s‖ < b →
      HasSum (fun n : ℕ ↦ coeff n * s ^ n) (φ (eigvec r s)) := fun s hs ↦ by
    have hqr : q' * r ^ 2 * ‖s‖ < 1 := by
      have hs' : ‖s‖ < (q' * r ^ 2)⁻¹ := hs.trans_le hb_inv
      have hpos : 0 < q' * r ^ 2 := mul_pos (by linarith) (by positivity)
      have hlt1 : ‖s‖ < 1 / (q' * r ^ 2) := by simpa [one_div] using hs'
      simpa [mul_comm (q' * r ^ 2)] using (lt_div_iff₀ hpos).mp hlt1
    have hhas : HasSum (fun v : ℕ × ℕ ↦
        ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)) * φ (basis v)) (φ (eigvec r s)) := by
      refine (hasSum_eig r s hr1' hqr).map φ φ.continuous |>.congr_fun fun v ↦ ?_
      simp [map_smul, smul_eq_mul]
    have hsig : HasSum (fun p : Σ n : ℕ, Finset.antidiagonal n ↦
        ((r : ℂ) ^ (p.2.1.1 + 2 * p.2.1.2) * s ^ (p.2.1.1 + p.2.1.2)) * φ (basis p.2.1))
        (φ (eigvec r s)) :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff).mpr hhas
    have hfib : HasSum (fun n : ℕ ↦ ∑ p : Finset.antidiagonal n,
        ((r : ℂ) ^ (p.1.1 + 2 * p.1.2) * s ^ (p.1.1 + p.1.2)) * φ (basis p.1))
        (φ (eigvec r s)) :=
      hsig.sigma fun _ ↦ hasSum_fintype _
    refine hfib.congr_fun fun n ↦ ?_
    rw [Finset.sum_coe_sort (Finset.antidiagonal n)
        (fun x ↦ ((r : ℂ) ^ (x.1 + 2 * x.2) * s ^ (x.1 + x.2)) * φ (basis x)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ ((r : ℂ) ^ (x + 2 * y) * s ^ (x + y)) * φ (basis (x, y)))]
    dsimp only [coeff]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel' hkn]; ring
  let pser : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ coeff
  let r₁ : ℝ≥0 := ⟨(a + b) / 2, by linarith⟩
  have hr₁_val : (r₁ : ℝ) = (a + b) / 2 := rfl
  have hr₁_lt_b : (r₁ : ℝ) < b := by rw [hr₁_val]; linarith
  have hr₁_gt_a : a < (r₁ : ℝ) := by rw [hr₁_val]; linarith
  have hcoeff_bd : ∀ n : ℕ,
      ‖coeff n‖ ≤ ‖φ‖ * C * ((n + 1 : ℕ) : ℝ) * (q' * r ^ 2) ^ n := fun n ↦ by
    dsimp only [coeff]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ‖(r : ℂ) ^ (k + 2 * (n - k)) * φ (basis (k, n - k))‖ ≤
          ‖φ‖ * C * (q' * r ^ 2) ^ n := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h := hnorm_term 1 (k, n - k)
      simpa only [map_smul, smul_eq_mul, one_pow, mul_one, Nat.add_sub_cancel' hkn,
        norm_one] using h
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; rfl
  let θ₁ : ℝ := q' * r ^ 2 * (r₁ : ℝ)
  have hθ₁_lt1 : θ₁ < 1 := by
    have hpos : 0 < q' * r ^ 2 := mul_pos (by linarith) (by positivity)
    have hlt : (r₁ : ℝ) < 1 / (q' * r ^ 2) := by simpa [one_div] using hr₁_lt_b.trans_le hb_inv
    simpa [θ₁, mul_comm (q' * r ^ 2)] using (lt_div_iff₀ hpos).mp hlt
  have hθ₁_nn : 0 ≤ θ₁ := mul_nonneg (mul_nonneg (by linarith) (by positivity)) r₁.2
  have hbd_seq : Filter.Tendsto (fun n : ℕ ↦ ‖φ‖ * C * ((n + 1 : ℕ) : ℝ) * θ₁ ^ n)
      Filter.atTop (nhds 0) := by
    have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (by rw [abs_of_nonneg hθ₁_nn]; exact hθ₁_lt1)
    have hlim1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * θ₁ ^ n) Filter.atTop (nhds 0) :=
      hlim.congr fun n ↦ by rw [pow_one]
    have hlim2 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * θ₁ ^ (n + 1))
        Filter.atTop (nhds 0) := (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim1
    have hlim' : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * θ₁ ^ n)
        Filter.atTop (nhds 0) := by
      rcases eq_or_lt_of_le hθ₁_nn with hθ0 | hθ_pos
      · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
        have hne : n ≠ 0 := by omega
        simp [← hθ0, hne]
      · have hlim2' : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * θ₁ ^ (n + 1)) / θ₁)
            Filter.atTop (nhds 0) := by simpa only [zero_div] using hlim2.div_const θ₁
        refine hlim2'.congr fun n ↦ ?_
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hθ_pos.ne']
    simpa only [mul_zero] using (hlim'.const_mul (‖φ‖ * C)).congr fun n ↦ by ring
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (hbd_seq.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let M : ℝ := max 1 ((Finset.range (M₀ + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M₀)⟩ fun n ↦ ‖pser n‖ * (r₁ : ℝ) ^ n)
  have hr₁_le : (r₁ : ℝ≥0∞) ≤ pser.radius := by
    refine pser.le_radius_of_bound (max 1 M) fun n ↦ ?_
    by_cases hn : M₀ ≤ n
    · rw [FormalMultilinearSeries.ofScalars_norm]
      have hm := hM₀ n hn
      change dist (‖φ‖ * C * ((n + 1 : ℕ) : ℝ) * θ₁ ^ n) 0 < 1 at hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
      calc ‖coeff n‖ * (r₁ : ℝ) ^ n
          ≤ (‖φ‖ * C * ((n + 1 : ℕ) : ℝ) * (q' * r ^ 2) ^ n) * (r₁ : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (hcoeff_bd n) (pow_nonneg r₁.2 n)
        _ = ‖φ‖ * C * ((n + 1 : ℕ) : ℝ) * θ₁ ^ n := by dsimp only [θ₁]; rw [mul_pow]; ring
        _ ≤ 1 := hm.le
        _ ≤ max 1 M := le_max_left _ _
    · have hmem : n ∈ Finset.range (M₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle : ‖pser n‖ * (r₁ : ℝ) ^ n ≤ M :=
        (Finset.le_sup' (fun k ↦ ‖pser k‖ * (r₁ : ℝ) ^ k) hmem).trans (le_max_right _ _)
      exact hle.trans (le_max_right _ _)
  have hr₁_pos : 0 < (r₁ : ℝ≥0∞) := ENNReal.coe_pos.mpr
    (by exact_mod_cast (by rw [hr₁_val]; linarith : 0 < (r₁ : ℝ)))
  have hp_pos : 0 < pser.radius := lt_of_lt_of_le hr₁_pos hr₁_le
  have hsum_eq : ∀ s : ℂ, ‖s‖ < (r₁ : ℝ) → pser.sum s = φ (eigvec r s) := fun s hs ↦ by
    have hs' : pser.sum s = ∑' n : ℕ, coeff n * s ^ n :=
      tsum_congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact hs'.trans (hsum_anti s (hs.trans hr₁_lt_b)).tsum_eq
  let s₀ : ℂ := ((a + (r₁ : ℝ)) / 2 : ℝ)
  have hs₀_norm : ‖s₀‖ = (a + (r₁ : ℝ)) / 2 := by
    dsimp only [s₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [r₁.2])]
  have hs₀_gt_a : a < ‖s₀‖ := by rw [hs₀_norm]; linarith
  have hs₀_lt_r₁ : ‖s₀‖ < (r₁ : ℝ) := by rw [hs₀_norm]; linarith
  have hs₀_eb : s₀ ∈ Metric.eball (0 : ℂ) pser.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    have hlt : (‖s₀‖₊ : ℝ≥0∞) < (r₁ : ℝ≥0∞) := by exact_mod_cast hs₀_lt_r₁
    exact hlt.trans_le hr₁_le
  have hopen : IsOpen {s : ℂ | a < ‖s‖ ∧ ‖s‖ < (r₁ : ℝ)} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs₀_mem : s₀ ∈ {s : ℂ | a < ‖s‖ ∧ ‖s‖ < (r₁ : ℝ)} := ⟨hs₀_gt_a, hs₀_lt_r₁⟩
  have hfreq : ∃ᶠ s in nhdsWithin s₀ {s₀}ᶜ, pser.sum s = 0 :=
    (Filter.Eventually.mono (nhdsWithin_le_nhds (hopen.mem_nhds hs₀_mem)) fun s ⟨hsa, hsr⟩ ↦ by
      rw [hsum_eq s hsr]; exact hφ_eig r s hr_mem hsa (hsr.trans hr₁_lt_b)).frequently
  have heqOn :=
    (pser.hasFPowerSeriesOnBall
      hp_pos).analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_eball (0 : ℂ) pser.radius).isPreconnected hs₀_eb hfreq
  have hp0 : HasFPowerSeriesAt 0 pser 0 :=
    ((pser.hasFPowerSeriesOnBall hp_pos).hasFPowerSeriesAt).congr
      (Filter.eventually_of_mem (Metric.eball_mem_nhds (0 : ℂ) hp_pos) heqOn)
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0.eq_zero) m

private lemma quarter_diag_coeff_zero_of_open_vanish {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {μ : ℕ × ℕ → ℂ} {q' C : ℝ} (hq'_gt1 : 1 < q') (hC : 0 < C)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * q' ^ (i + j))
    (basis : ℕ × ℕ → X) (hnorm : ∀ v, ‖basis v‖ = ‖μ v‖)
    (eigvec : ℝ → ℂ → X)
    (hasSum_eig : ∀ (r : ℝ) (s : ℂ),
      1 ≤ r → q' * r ^ 2 * ‖s‖ < 1 →
        HasSum (fun v : ℕ × ℕ ↦ ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)) • basis v)
          (eigvec r s))
    {rmin rmax a b : ℝ} (hr1 : 1 ≤ rmin) (hr_lt : rmin < rmax)
    (ha_nn : 0 ≤ a) (hab : a < b) (hb_le : ∀ r ∈ Set.Ioo rmin rmax, b ≤ (q' * r ^ 2)⁻¹)
    (φ : StrongDual ℂ X) (hφ_eig : ∀ (r : ℝ) (s : ℂ),
      r ∈ Set.Ioo rmin rmax → a < ‖s‖ → ‖s‖ < b → φ (eigvec r s) = 0) :
    ∀ v : ℕ × ℕ, φ (basis v) = 0 := by
  rintro ⟨i, j⟩
  let m : ℕ := i + j
  let P : Polynomial ℂ :=
    ∑ k ∈ Finset.range (m + 1), Polynomial.C (φ (basis (k, m - k))) * Polynomial.X ^ (m - k)
  have hroot : ∀ r ∈ Set.Ioo rmin rmax, Polynomial.IsRoot P (r : ℂ) := fun r hr_mem ↦ by
    rw [Polynomial.IsRoot]
    change (∑ k ∈ Finset.range (m + 1),
      Polynomial.C (φ (basis (k, m - k))) * Polynomial.X ^ (m - k)).eval (r : ℂ) = 0
    rw [Polynomial.eval_finsetSum]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hr_mem.1])
    have hmul : (r : ℂ) ^ m * (∑ k ∈ Finset.range (m + 1),
        (Polynomial.C (φ (basis (k, m - k))) * Polynomial.X ^ (m - k)).eval (r : ℂ)) =
        ∑ k ∈ Finset.range (m + 1), (r : ℂ) ^ (k + 2 * (m - k)) * φ (basis (k, m - k)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
        show k + 2 * (m - k) = m + (m - k) by omega, pow_add]; ring
    rw [quarter_antidiag_sum_zero_of_open_vanish hq'_gt1 hC hmu basis hnorm eigvec hasSum_eig
      hr1 ha_nn hab hb_le φ hφ_eig hr_mem m] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hr0)
  have hP_inf : Set.Infinite {z : ℂ | Polynomial.IsRoot P z} := by
    refine ((Set.Ioo_infinite hr_lt).image Complex.ofReal_injective.injOn).mono ?_
    rintro z ⟨r, hr_mem, rfl⟩; exact hroot r hr_mem
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hP_inf
  have hcoeff := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff j) hP0
  change (∑ k ∈ Finset.range (m + 1),
    Polynomial.C (φ (basis (k, m - k))) * Polynomial.X ^ (m - k)).coeff j = 0 at hcoeff
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i] at hcoeff
  · simpa [m, show i + j - i = j by omega] using hcoeff
  · intro k hk hki
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h ↦ by omega)]
  · intro hi; exact absurd (Finset.mem_range.mpr (by dsimp only [m]; omega)) hi

private lemma quarter_dense_span_eigenvectors_of_open {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {μ : ℕ × ℕ → ℂ} {q' C : ℝ} (hq'_gt1 : 1 < q') (hC : 0 < C)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * q' ^ (i + j))
    (basis : ℕ × ℕ → X) (hnorm : ∀ v, ‖basis v‖ = ‖μ v‖)
    {B : X →L[ℂ] X} (eigvec : ℝ → ℂ → X)
    (hasSum_eig : ∀ (r : ℝ) (s : ℂ),
      1 ≤ r → q' * r ^ 2 * ‖s‖ < 1 →
        HasSum (fun v : ℕ × ℕ ↦ ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)) • basis v)
          (eigvec r s))
    (hB_eig : ∀ (r : ℝ) (s : ℂ),
      1 ≤ r → q' * r ^ 2 * ‖s‖ < 1 →
        B (eigvec r s) = (s * ((r : ℂ) ^ 2 + (r : ℂ))) • eigvec r s)
    (hDense_basis : Dense (Submodule.span ℂ (Set.range basis) : Set X))
    {rmin rmax a b : ℝ} (hr1 : 1 ≤ rmin) (hr_lt : rmin < rmax)
    (ha_nn : 0 ≤ a) (hab : a < b) (hb_le : ∀ r ∈ Set.Ioo rmin rmax, b ≤ (q' * r ^ 2)⁻¹)
    (P : ℂ → Prop)
    (hP_spec : ∀ (r : ℝ) (s : ℂ),
      r ∈ Set.Ioo rmin rmax → a < ‖s‖ → ‖s‖ < b → P (s * ((r : ℂ) ^ 2 + (r : ℂ)))) :
    Dense (Submodule.span ℂ {v : X | ∃ lam : ℂ, P lam ∧ B v = lam • v} : Set X) := by
  let S : Submodule ℂ X := Submodule.span ℂ {v : X | ∃ lam : ℂ, P lam ∧ B v = lam • v}
  rw [Dense]; intro z; by_contra hz
  let Sc : Submodule ℂ X := S.topologicalClosure
  have hmk_ne : Sc.mkQL z ≠ 0 := fun h0 ↦ hz ((Submodule.Quotient.mk_eq_zero Sc).mp h0)
  have : IsClosed (Sc : Set X) := S.isClosed_topologicalClosure
  let instNormedQuot : NormedAddCommGroup (X ⧸ Sc) := Submodule.Quotient.normedAddCommGroup Sc
  have hmk_norm_ne : ‖Sc.mkQL z‖ ≠ 0 := norm_ne_zero_iff.mpr hmk_ne
  obtain ⟨ψ, _, hψ_eq⟩ := exists_dual_vector ℂ (Sc.mkQL z) hmk_norm_ne
  let φ : StrongDual ℂ X := ψ.comp Sc.mkQL
  have hφ_z : φ z ≠ 0 := by
    change ψ (Sc.mkQL z) ≠ 0; rw [hψ_eq]
    exact Complex.ofReal_ne_zero.mpr hmk_norm_ne
  have hφ_S : ∀ w ∈ S, φ w = 0 := fun w hw ↦ by
    simp [φ, (Submodule.Quotient.mk_eq_zero Sc).mpr (S.le_topologicalClosure hw)]
  have hφ_eig : ∀ (r : ℝ) (s : ℂ),
      r ∈ Set.Ioo rmin rmax → a < ‖s‖ → ‖s‖ < b → φ (eigvec r s) = 0 := by
    intro r s hr ha_lt hb_lt
    have hr_pos : 0 < r := zero_lt_one.trans (hr1.trans_lt hr.1)
    have hqr : q' * r ^ 2 * ‖s‖ < 1 := by
      have hpos : 0 < q' * r ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hr_pos)
      have hs' : ‖s‖ < 1 / (q' * r ^ 2) := by
        simpa [one_div] using hb_lt.trans_le (hb_le r hr)
      simpa [mul_comm (q' * r ^ 2)] using (lt_div_iff₀ hpos).mp hs'
    exact hφ_S _ (Submodule.subset_span
      ⟨s * ((r : ℂ) ^ 2 + (r : ℂ)), hP_spec r s hr ha_lt hb_lt,
        hB_eig r s (hr1.trans hr.1.le) hqr⟩)
  have hφ_basis := quarter_diag_coeff_zero_of_open_vanish hq'_gt1 hC hmu basis hnorm eigvec
    hasSum_eig hr1 hr_lt ha_nn hab hb_le φ hφ_eig
  have hφ_zero : φ = 0 := by
    ext w
    have hker : ∀ y ∈ (Submodule.span ℂ (Set.range basis) : Set X), φ y = 0 := by
      intro y hy; obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
      simp only [Finsupp.sum, map_sum, map_smul]
      exact Finset.sum_eq_zero fun v _ ↦ by rw [hφ_basis v, smul_zero]
    have hcl := (isClosed_singleton.preimage φ.continuous).closure_subset_iff.mpr hker
    rw [hDense_basis.closure_eq] at hcl; exact hcl (Set.mem_univ w)
  exact hφ_z (by simp [hφ_zero])

/-- **Abstract quarter-plane Godefroy–Shapiro mixing engine (`\label{nxn}`, First proof of
Statement 1)**: on a complex normed space `X` spanned densely by vertex vectors `basis v` of norm
`‖μ v‖` with `‖μ (i, j)‖ ≤ C * q' ^ (i + j)` (`1 < q' < 2`, `C > 0`), any continuous linear
operator `B : X →L[ℂ] X` admitting the convergent two-parameter eigenvector family `eigvec r s`
with eigenvalue `s * (r ^ 2 + r)` whenever `1 ≤ r` and `q' * r ^ 2 * ‖s‖ < 1` is topologically
mixing. -/
theorem quarter_isTopologicallyMixing_of_pow_bound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {μ : ℕ × ℕ → ℂ} {q' C : ℝ} (hq'_gt1 : 1 < q') (hq'_lt2 : q' < 2) (hC : 0 < C)
    (hmu : ∀ i j : ℕ, ‖μ (i, j)‖ ≤ C * q' ^ (i + j))
    (basis : ℕ × ℕ → X) (hnorm : ∀ v, ‖basis v‖ = ‖μ v‖)
    {B : X →L[ℂ] X}
    (eigvec : ℝ → ℂ → X)
    (hasSum_eig : ∀ (r : ℝ) (s : ℂ),
      1 ≤ r → q' * r ^ 2 * ‖s‖ < 1 →
        HasSum (fun v : ℕ × ℕ ↦ ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)) • basis v)
          (eigvec r s))
    (hB_eig : ∀ (r : ℝ) (s : ℂ),
      1 ≤ r → q' * r ^ 2 * ‖s‖ < 1 →
        B (eigvec r s) = (s * ((r : ℂ) ^ 2 + (r : ℂ))) • eigvec r s)
    (hDense_basis : Dense (Submodule.span ℂ (Set.range basis) : Set X)) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  let rmax : ℝ := min (3 / 2) (1 + (2 - q') / (8 * q'))
  have hq'_pos : 0 < q' := zero_lt_one.trans hq'_gt1
  have hrmax_gt1 : 1 < rmax := by
    refine lt_min (by norm_num) ?_
    have hpos : 0 < (2 - q') / (8 * q') := div_pos (by linarith) (mul_pos (by norm_num) hq'_pos)
    linarith
  have hrmax_bd : q' * rmax ^ 2 < (q' + 2) / 2 := by
    have hle1 : rmax ≤ 1 + (2 - q') / (8 * q') := min_le_right _ _
    have hsq : rmax ^ 2 ≤ 1 + 5 / 2 * ((2 - q') / (8 * q')) := by
      have h0 : 0 ≤ (2 - q') / (8 * q') := div_nonneg (by linarith) (by positivity)
      have hsub : (2 - q') / (8 * q') ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    have hmul_eq : q' * (1 + 5 / 2 * ((2 - q') / (8 * q'))) = q' + 5 / 16 * (2 - q') := by
      field_simp [hq'_pos.ne']; ring
    have hlt_right : q' + 5 / 16 * (2 - q') < (q' + 2) / 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hsq hq'_pos.le).trans_lt (hmul_eq ▸ hlt_right)
  let b : ℝ := (q' * rmax ^ 2)⁻¹
  have hrmax_pos : 0 < rmax := zero_lt_one.trans hrmax_gt1
  have hb_pos : 0 < b := inv_pos.mpr (mul_pos hq'_pos (sq_pos_of_pos hrmax_pos))
  have hb_le : ∀ r ∈ Set.Ioo 1 rmax, b ≤ (q' * r ^ 2)⁻¹ := fun r hr ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    have hmul : q' * r ^ 2 ≤ q' * rmax ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hr.1]) hr.2.le) hq'_pos.le
    exact inv_anti₀ (mul_pos hq'_pos (sq_pos_of_pos hr_pos)) hmul
  have heig_norm : ∀ (r : ℝ) (s : ℂ), 0 ≤ r →
      ‖s * ((r : ℂ) ^ 2 + (r : ℂ))‖ = ‖s‖ * (r ^ 2 + r) := fun r s hr0 ↦ by
    rw [norm_mul]
    congr 1
    have hr_cast : ((r : ℂ) ^ 2 + (r : ℂ)) = ((r ^ 2 + r : ℝ) : ℂ) := by push_cast; ring
    rw [hr_cast, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (sq_nonneg r) hr0)]
  let b₁ : ℝ := min b (1 / (rmax ^ 2 + rmax))
  have hrmax_sum_pos : 0 < rmax ^ 2 + rmax := add_pos (sq_pos_of_pos hrmax_pos) hrmax_pos
  have hb₁_pos : 0 < b₁ := lt_min hb_pos (div_pos one_pos hrmax_sum_pos)
  have hlt1 : Dense (Submodule.span ℂ {v : X | ∃ μ : ℂ, ‖μ‖ < 1 ∧ B v = μ • v} : Set X) :=
    quarter_dense_span_eigenvectors_of_open hq'_gt1 hC hmu basis hnorm eigvec hasSum_eig hB_eig
      hDense_basis le_rfl hrmax_gt1 le_rfl hb₁_pos
      (fun r hr ↦ (min_le_left _ _).trans (hb_le r hr))
      (fun μ ↦ ‖μ‖ < 1) fun r s hr _ hsb₁ ↦ by
        rw [heig_norm r s (zero_le_one.trans hr.1.le)]
        have hs_lt : ‖s‖ < 1 / (rmax ^ 2 + rmax) := hsb₁.trans_le (min_le_right _ _)
        have hmul : ‖s‖ * (r ^ 2 + r) ≤ ‖s‖ * (rmax ^ 2 + rmax) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          nlinarith [hr.1, hr.2]
        have hlt' : ‖s‖ * (rmax ^ 2 + rmax) < 1 :=
          (lt_div_iff₀ hrmax_sum_pos).mp (by simpa [one_div] using hs_lt)
        exact hmul.trans_lt hlt'
  have hgt_inv : (2 : ℝ)⁻¹ < b := by
    have hlt2 : q' * rmax ^ 2 < 2 := hrmax_bd.trans (by linarith)
    exact inv_strictAnti₀ (mul_pos hq'_pos (sq_pos_of_pos hrmax_pos)) hlt2
  let a₂ : ℝ := (1 / 2 + b) / 2
  have ha₂_pos : 0 ≤ a₂ := by dsimp only [a₂]; linarith [hb_pos]
  have ha₂_lt_b : a₂ < b := by dsimp only [a₂]; linarith
  have hgt1 : Dense (Submodule.span ℂ {v : X | ∃ μ : ℂ, 1 < ‖μ‖ ∧ B v = μ • v} : Set X) :=
    quarter_dense_span_eigenvectors_of_open hq'_gt1 hC hmu basis hnorm eigvec hasSum_eig hB_eig
      hDense_basis le_rfl hrmax_gt1 ha₂_pos ha₂_lt_b hb_le (fun μ ↦ 1 < ‖μ‖)
      fun r s hr hsa₂ _ ↦ by
        rw [heig_norm r s (zero_le_one.trans hr.1.le)]
        have ha₂_gt_half : (1 / 2 : ℝ) < a₂ := by
          dsimp only [a₂]; linarith [show (1 / 2 : ℝ) < b from by simpa using hgt_inv]
        have hs_gt : (1 / 2 : ℝ) < ‖s‖ := ha₂_gt_half.trans hsa₂
        have hr_gt2 : (2 : ℝ) < r ^ 2 + r := by nlinarith [hr.1]
        nlinarith [norm_nonneg s]
  exact Dynamics.isTopologicallyMixing_of_dense_span_eigenvectors hlt1 hgt1

end QuarterMixingEngine

end Papers.arxiv_2312_13934
