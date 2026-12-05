module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Arithmetic progressions and
   holomorphic phase retrieval", arXiv:2308.05722 (v2), https://arxiv.org/abs/2308.05722 (DOI:
   https://doi.org/10.1112/blms.13134). Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Mathlib.Analysis.Complex.Arg
public import Papers.arxiv_2308_05722.CausalLaplace

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Right-Half-Plane Blaschke Zeros and Laplace Uniqueness Criteria

Formalizes the right-half-plane Cayley transport, Pólya--Szegő Blaschke theorem (`thm:ps`),
and Pólya--Szegő Laplace uniqueness criterion (`cor:laplace_polya`) from Section 3
(`\label{sec:proof_consequences}`) of Lukas Liehr, *Arithmetic progressions and holomorphic phase
retrieval* (`main.tex`), publicly re-exporting the causal
$L^1(\mathbb{R}_+)$ Laplace transform and Lerch uniqueness foundations from
`Papers.arxiv_2308_05722.CausalLaplace`:

1. **Cayley Transport and Pólya--Szegő Blaschke Theorem (`thm:ps`, Note 1)**: `rhpToDisk`,
   `diskToRhp`, `isBlaschkeSeq_rhpToDisk_iff`,
   `exists_counterexample_polya_szego_unbounded_near_zero`,
   `summable_re_div_one_add_norm_sq_of_isBoundedHolomorphicOn`,
   `summable_cos_arg_div_norm_of_isBoundedHolomorphicOn`,
   `summable_cos_div_of_polar_of_isBoundedHolomorphicOn`.
2. **Pólya--Szegő Laplace Uniqueness Criterion (`cor:laplace_polya`, Note 2)**:
   `exists_counterexample_laplace_polya_repeated`,
   `exists_counterexample_laplace_polya_injective_near_zero`,
   `isLaplaceUniquenessSet_of_not_summable_div_one_add_sq`,
   `isLaplaceUniquenessSet_of_not_summable_inv_of_le`,
   `isLaplaceUniquenessSet_of_not_summable_on_set`.

## Main declarations

- `Papers.arxiv_2308_05722.rhpToDisk`, `Papers.arxiv_2308_05722.diskToRhp`,
  `Papers.arxiv_2308_05722.bijOn_rhpToDisk_openRightHalfPlane`,
  `Papers.arxiv_2308_05722.bijOn_diskToRhp_ball`,
  `Papers.arxiv_2308_05722.isBlaschkeSeq_rhpToDisk_iff`,
  `Papers.arxiv_2308_05722.exists_counterexample_polya_szego_unbounded_near_zero`,
  `Papers.arxiv_2308_05722.summable_re_div_one_add_norm_sq_of_isBoundedHolomorphicOn`,
  `Papers.arxiv_2308_05722.summable_cos_arg_div_norm_of_isBoundedHolomorphicOn`,
  `Papers.arxiv_2308_05722.summable_cos_div_of_polar_of_isBoundedHolomorphicOn`,
  `Papers.arxiv_2308_05722.summable_re_div_one_add_norm_sq_witness`,
  `Papers.arxiv_2308_05722.exists_counterexample_laplace_polya_repeated`,
  `Papers.arxiv_2308_05722.exists_counterexample_laplace_polya_injective_near_zero`,
  `Papers.arxiv_2308_05722.isLaplaceUniquenessSet_of_not_summable_div_one_add_sq`,
  `Papers.arxiv_2308_05722.isLaplaceUniquenessSet_of_not_summable_inv_of_le`,
  `Papers.arxiv_2308_05722.isLaplaceUniquenessSet_of_not_summable_on_set`,
  `Papers.arxiv_2308_05722.isLaplaceUniquenessSet_range_nat_add_one`

## Source correspondence

- `main.tex` (`\label{sec:proof_consequences}`):
  - `main.tex:400-412`: causal $L^1(\mathbb{R}_+)$ Laplace transform, convolution, uniqueness
    sets, and Lerch's theorem (in `Papers.arxiv_2308_05722.CausalLaplace`).
  - `\label{thm:ps}` (`main.tex:414-419`): Note 1 counterexample and sharp repairs.
  - `\label{cor:laplace_polya}` (`main.tex:423-429`): Note 2 counterexamples and sharp repairs.

## Formalization Notes

- **Note 1 (`thm:ps`, `main.tex:414-419`)**: The source theorem omits the Blaschke denominator
  $1 + |z_j|^2$ (or $r_j \ge r_0 > 0$) and injectivity.
  `exists_counterexample_polya_szego_unbounded_near_zero` refutes the literal statement via
  $z_n = (n + 2)^{-2} \to 0$; the sharp repairs prove
  $\sum_j \mathrm{Re}(z_j)/(1 + \|z_j\|^2) < \infty$ unconditionally and
  $\sum_j \cos(\arg z_j)/\|z_j\| < \infty$ when $r_0 \le \|z_j\|$.
- **Note 2 (`cor:laplace_polya`, `main.tex:423-429`)**: The source corollary omits distinctness
  of nonzero $u_j$ and inherits Note 1, refuted by
  `exists_counterexample_laplace_polya_repeated` ($u_j = 1$) and
  `exists_counterexample_laplace_polya_injective_near_zero` ($u_j \to 0$ strictly decreasing). The
  sharp repairs require `Set.InjOn u {j | u j ≠ 0}` and either divergence of
  $\sum u_j / (1 + u_j^2)$ or $r_0 \le u_j$ on nonzero terms with $\sum_{u_j \ne 0} 1/u_j = \infty$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05722

open Filter MeasureTheory Metric Set Topology

/-! ### Right-Half-Plane Cayley Transport and Erratum 1 (`thm:ps`) -/

section CayleyAndPolyaSzego

/-- The right-half-plane Cayley transform $s \mapsto \frac{s - 1}{s + 1}$ mapping
$\mathbb{H} = \{s \in \mathbb{C} \mid 0 < \mathrm{Re}\,s\}$ bijectively onto $B(0, 1)$. -/
def rhpToDisk (s : ℂ) : ℂ := (s - 1) / (s + 1)

/-- Explicit formula for `rhpToDisk`. -/
lemma rhpToDisk_def : rhpToDisk = fun s : ℂ ↦ (s - 1) / (s + 1) := rfl

/-- Pointwise evaluation of `rhpToDisk`. -/
@[simp, grind =]
lemma rhpToDisk_apply (s : ℂ) : rhpToDisk s = (s - 1) / (s + 1) := rfl

/-- The inverse right-half-plane Cayley transform $w \mapsto \frac{1 + w}{1 - w}$ mapping
$B(0, 1)$ bijectively onto $\mathbb{H}$. -/
def diskToRhp (w : ℂ) : ℂ := (1 + w) / (1 - w)

/-- Explicit formula for `diskToRhp`. -/
lemma diskToRhp_def : diskToRhp = fun w : ℂ ↦ (1 + w) / (1 - w) := rfl

/-- Pointwise evaluation of `diskToRhp`. -/
@[simp, grind =]
lemma diskToRhp_apply (w : ℂ) : diskToRhp w = (1 + w) / (1 - w) := rfl

/-- Relates `rhpToDisk s` to `Complex.cayleyTransform (I * s)`. -/
lemma rhpToDisk_eq_cayleyTransform (s : ℂ) :
    rhpToDisk s = Complex.cayleyTransform (Complex.I * s) := by
  rw [rhpToDisk_apply, Complex.cayleyTransform_apply,
    show Complex.I * s - Complex.I = Complex.I * (s - 1) by ring,
    show Complex.I * s + Complex.I = Complex.I * (s + 1) by ring,
    mul_div_mul_left _ _ Complex.I_ne_zero]

/-- Relates `diskToRhp w` to `-I * Complex.cayleyTransformInv w`. -/
lemma diskToRhp_eq_neg_I_mul_cayleyTransformInv (w : ℂ) :
    diskToRhp w = -Complex.I * Complex.cayleyTransformInv w := by
  rw [diskToRhp_apply, Complex.cayleyTransformInv_apply]
  have hI2 : (-Complex.I) * Complex.I = 1 := by simp
  calc (1 + w) / (1 - w) = ((-Complex.I) * Complex.I) * (1 + w) / (1 - w) := by rw [hI2, one_mul]
    _ = -Complex.I * (Complex.I * (1 + w) / (1 - w)) := by ring

private lemma add_one_ne_zero_of_mem_openRightHalfPlane {s : ℂ}
    (hs : s ∈ Complex.openRightHalfPlane) : s + 1 ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [Complex.mem_openRightHalfPlane_iff.mp hs]

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 :=
  fun h ↦ lt_irrefl (1 : ℝ) (by rwa [(sub_eq_zero.mp h).symm, mem_ball_zero_iff, norm_one] at hw)

/-- `rhpToDisk` maps `Complex.openRightHalfPlane` into `ball 0 1`, with explicit identity
$1 - \| \mathrm{rhpToDisk}(s) \|^2 = 4 \mathrm{Re}(s) / \| s + 1 \|^2$. -/
lemma one_sub_norm_sq_rhpToDisk {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    1 - ‖rhpToDisk s‖ ^ 2 = 4 * s.re / ‖s + 1‖ ^ 2 := by
  have hnorm_pos : 0 < ‖s + 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (add_one_ne_zero_of_mem_openRightHalfPlane hs))
  have hdiff : ‖s + 1‖ ^ 2 - ‖s - 1‖ ^ 2 = 4 * s.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; ring
  rw [rhpToDisk_apply, norm_div, div_pow, one_sub_div hnorm_pos.ne', hdiff]

/-- `rhpToDisk` is a bijection from `Complex.openRightHalfPlane` onto `ball 0 1`. -/
theorem bijOn_rhpToDisk_openRightHalfPlane :
    BijOn rhpToDisk Complex.openRightHalfPlane (ball (0 : ℂ) 1) := by
  refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ h ↦ ?_, fun w hw ↦ ?_⟩
  · have hpos : 0 < 1 - ‖rhpToDisk s‖ ^ 2 := by
      rw [one_sub_norm_sq_rhpToDisk hs]
      exact div_pos (mul_pos (by norm_num) (Complex.mem_openRightHalfPlane_iff.mp hs))
        (sq_pos_of_pos (norm_pos_iff.mpr (add_one_ne_zero_of_mem_openRightHalfPlane hs)))
    exact mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg (rhpToDisk s)])
  · simp only [rhpToDisk_apply] at h
    rw [div_eq_div_iff (add_one_ne_zero_of_mem_openRightHalfPlane hs₁)
      (add_one_ne_zero_of_mem_openRightHalfPlane hs₂)] at h
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination h : 2 * (s₁ - s₂) = 0)).resolve_left two_ne_zero)
  · have h1w := one_sub_ne_zero_of_mem_ball hw
    have hs_re : 0 < (diskToRhp w).re := by
      have hmul := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
      rw [UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq] at hmul
      rwa [show (diskToRhp w).re = (Complex.I * (1 + w) / (1 - w)).im by
        rw [diskToRhp_apply,
          show Complex.I * (1 + w) / (1 - w) = Complex.I * ((1 + w) / (1 - w)) by ring,
          Complex.mul_im]; simp]
    refine ⟨diskToRhp w, Complex.mem_openRightHalfPlane_iff.mpr hs_re, ?_⟩
    rw [rhpToDisk_apply, diskToRhp_apply]; field_simp [h1w]; ring

/-- Left inverse identity `diskToRhp (rhpToDisk s) = s` on `Complex.openRightHalfPlane`. -/
lemma diskToRhp_rhpToDisk {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    diskToRhp (rhpToDisk s) = s := by
  have hden := add_one_ne_zero_of_mem_openRightHalfPlane hs
  rw [diskToRhp_apply, rhpToDisk_apply]; field_simp [hden]; ring

/-- Right inverse identity `rhpToDisk (diskToRhp w) = w` on `ball 0 1`. -/
lemma rhpToDisk_diskToRhp {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    rhpToDisk (diskToRhp w) = w := by
  have h1w := one_sub_ne_zero_of_mem_ball hw
  rw [rhpToDisk_apply, diskToRhp_apply]; field_simp [h1w]; ring

/-- `diskToRhp` is a bijection from `ball 0 1` onto `Complex.openRightHalfPlane`. -/
theorem bijOn_diskToRhp_ball :
    BijOn diskToRhp (ball (0 : ℂ) 1) Complex.openRightHalfPlane :=
  bijOn_rhpToDisk_openRightHalfPlane.symm
    ⟨fun _ hw ↦ rhpToDisk_diskToRhp hw, fun _ hs ↦ diskToRhp_rhpToDisk hs⟩

/-- `rhpToDisk` is complex differentiable on `Complex.openRightHalfPlane`. -/
lemma differentiableOn_rhpToDisk_openRightHalfPlane :
    DifferentiableOn ℂ rhpToDisk Complex.openRightHalfPlane := by
  rw [rhpToDisk_def]
  exact (differentiableOn_id.sub (differentiableOn_const 1)).div
    (differentiableOn_id.add (differentiableOn_const 1))
    fun _ hs ↦ add_one_ne_zero_of_mem_openRightHalfPlane hs

/-- `diskToRhp` is complex differentiable on `ball 0 1`. -/
lemma differentiableOn_diskToRhp_ball :
    DifferentiableOn ℂ diskToRhp (ball (0 : ℂ) 1) := by
  rw [diskToRhp_def]
  exact ((differentiableOn_const 1).add differentiableOn_id).div
    ((differentiableOn_const 1).sub differentiableOn_id) fun _ hw ↦ one_sub_ne_zero_of_mem_ball hw

/-- Pulling back a bounded holomorphic function on $\mathbb{H}$ via `diskToRhp` gives a
bounded holomorphic function on $B(0, 1)$. -/
theorem isBoundedHolomorphicOn_comp_diskToRhp {F : ℂ → ℂ}
    (hF : Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane F) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun w ↦ F (diskToRhp w)) := by
  rcases hF with ⟨hd, M, hM0, hMb⟩
  exact ⟨hd.comp differentiableOn_diskToRhp_ball (fun _ hw ↦ bijOn_diskToRhp_ball.mapsTo hw),
    M, hM0, fun _ hw ↦ hMb _ (bijOn_diskToRhp_ball.mapsTo hw)⟩

/-- Pushing forward a bounded holomorphic function on $B(0, 1)$ via `rhpToDisk` gives a
bounded holomorphic function on $\mathbb{H}$. -/
theorem isBoundedHolomorphicOn_comp_rhpToDisk {f : ℂ → ℂ}
    (hf : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f) :
    Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane (fun s ↦ f (rhpToDisk s)) := by
  rcases hf with ⟨hd, M, hM0, hMb⟩
  exact ⟨hd.comp differentiableOn_rhpToDisk_openRightHalfPlane
    (fun _ hs ↦ bijOn_rhpToDisk_openRightHalfPlane.mapsTo hs),
    M, hM0, fun _ hs ↦ hMb _ (bijOn_rhpToDisk_openRightHalfPlane.mapsTo hs)⟩

/-- Quantitative Blaschke comparison on $\mathbb{H}$:
$1 - \|\mathrm{rhpToDisk}(s)\| \le 4 \frac{\mathrm{Re}\,s}{1 + \|s\|^2}$. -/
lemma one_sub_norm_rhpToDisk_le {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    1 - ‖rhpToDisk s‖ ≤ 4 * (s.re / (1 + ‖s‖ ^ 2)) := by
  have h1_le : 1 - ‖rhpToDisk s‖ ≤ 1 - ‖rhpToDisk s‖ ^ 2 := by
    have := mem_ball_zero_iff.mp (bijOn_rhpToDisk_openRightHalfPlane.mapsTo hs)
    nlinarith [norm_nonneg (rhpToDisk s)]
  rw [one_sub_norm_sq_rhpToDisk hs] at h1_le
  have hre : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
  have hden : 1 + ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]; linarith
  exact h1_le.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
    (by ring))

/-- Quantitative Blaschke lower comparison on $\mathbb{H}$:
$\frac{\mathrm{Re}\,s}{1 + \|s\|^2} \le 1 - \|\mathrm{rhpToDisk}(s)\|$. -/
lemma re_div_one_add_norm_sq_le_one_sub_norm_rhpToDisk {s : ℂ}
    (hs : s ∈ Complex.openRightHalfPlane) :
    s.re / (1 + ‖s‖ ^ 2) ≤ 1 - ‖rhpToDisk s‖ := by
  have hnorm_lt : ‖rhpToDisk s‖ < 1 :=
    mem_ball_zero_iff.mp (bijOn_rhpToDisk_openRightHalfPlane.mapsTo hs)
  have hs_re : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
  have hden_pos : 0 < ‖s + 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (add_one_ne_zero_of_mem_openRightHalfPlane hs))
  have htwo : ‖s + 1‖ ^ 2 / 2 ≤ 1 + ‖s‖ ^ 2 := by
    have h1 : ‖s + 1‖ ^ 2 ≤ (‖s‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le s 1).trans_eq (by rw [norm_one])) 2
    nlinarith [sq_nonneg (‖s‖ - 1)]
  have hdiv : s.re / (1 + ‖s‖ ^ 2) ≤ (1 - ‖rhpToDisk s‖ ^ 2) / 2 := by
    have hle := div_le_div_of_nonneg_left hs_re.le (half_pos hden_pos) htwo
    rw [div_div_eq_mul_div] at hle
    calc s.re / (1 + ‖s‖ ^ 2) ≤ s.re * 2 / ‖s + 1‖ ^ 2 := hle
      _ = (4 * s.re / ‖s + 1‖ ^ 2) / 2 := by ring
      _ = (1 - ‖rhpToDisk s‖ ^ 2) / 2 := by rw [one_sub_norm_sq_rhpToDisk hs]
  exact hdiv.trans (by nlinarith [norm_nonneg (rhpToDisk s)])

/-- Exact equivalence between the disc Blaschke condition for `rhpToDisk ∘ z` and the
right-half-plane Blaschke condition $\sum_j \frac{\mathrm{Re}\,z_j}{1 + \|z_j\|^2} < \infty$. -/
theorem isBlaschkeSeq_rhpToDisk_iff {ι : Type*} {z : ι → ℂ}
    (hz : ∀ j : ι, z j ∈ Complex.openRightHalfPlane) :
    Complex.IsBlaschkeSeq (fun j : ι ↦ rhpToDisk (z j)) ↔
      Summable (fun j : ι ↦ (z j).re / (1 + ‖z j‖ ^ 2)) := by
  rw [Complex.isBlaschkeSeq_iff]
  have hball : ∀ j : ι, rhpToDisk (z j) ∈ ball (0 : ℂ) 1 :=
    fun j ↦ bijOn_rhpToDisk_openRightHalfPlane.mapsTo (hz j)
  refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun hsum ↦ ⟨hball, ?_⟩⟩
  · exact Summable.of_nonneg_of_le (fun j ↦ div_nonneg
      (Complex.mem_openRightHalfPlane_iff.mp (hz j)).le (by positivity))
      (fun j ↦ re_div_one_add_norm_sq_le_one_sub_norm_rhpToDisk (hz j)) hsum
  · exact Summable.of_nonneg_of_le (fun j ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hball j)).le)
      (fun j ↦ one_sub_norm_rhpToDisk_le (hz j)) (hsum.mul_left 4)

/-- **Counterexample to the unbounded Pólya--Szegő Blaschke statement near $0$**:
Constructs a nonzero bounded holomorphic function $F : \mathbb{H} \to \mathbb{C}$ with strictly
injective positive real zeros $z_n = (n + 2)^{-2} \in \mathbb{H}$ for which
$\sum_{n=0}^\infty \frac{\cos(\arg z_n)}{\|z_n\|} = \infty$. -/
theorem exists_counterexample_polya_szego_unbounded_near_zero :
    ∃ (F : ℂ → ℂ) (z : ℕ → ℂ),
      Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane F ∧
      (∃ s ∈ Complex.openRightHalfPlane, F s ≠ 0) ∧ Function.Injective z ∧
      (∀ n : ℕ, z n ∈ Complex.openRightHalfPlane) ∧ (∀ n : ℕ, F (z n) = 0) ∧
      ¬ Summable (fun n : ℕ ↦ Real.cos (Complex.arg (z n)) / ‖z n‖) ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Real.cos (Complex.arg (z n)) / ‖z n‖)
        atTop atTop := by
  let z : ℕ → ℂ := fun n ↦ (((1 : ℝ) / ((n + 2 : ℝ) ^ 2) : ℝ) : ℂ)
  let w : ℕ → ℂ := fun n ↦ rhpToDisk (z n)
  let F : ℂ → ℂ := fun s ↦ Complex.blaschkeSeqMap 1 w (rhpToDisk s)
  have hz_mem : ∀ n : ℕ, z n ∈ Complex.openRightHalfPlane := fun n ↦ by
    rw [Complex.mem_openRightHalfPlane_iff]; change 0 < (1 : ℝ) / ((n + 2 : ℝ) ^ 2); positivity
  have hz_inj : Function.Injective z := fun m n hmn ↦ by
    have hre := congrArg Complex.re hmn; simp only [z, Complex.ofReal_re, one_div, inv_inj] at hre
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact Nat.cast_injective (by nlinarith : (m : ℝ) = n)
  have hw_blaschke : Complex.IsBlaschkeSeq w := by
    rw [isBlaschkeSeq_rhpToDisk_iff hz_mem]
    have hinv : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ 2) :=
      ((summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 2).mpr
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))).congr fun n ↦ by push_cast; ring
    refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg
      (Complex.mem_openRightHalfPlane_iff.mp (hz_mem n)).le (by positivity)) (fun n ↦ ?_) hinv
    have hre : (z n).re = (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := by simp only [z, Complex.ofReal_re]
    rw [hre]; exact div_le_self (by positivity) (by linarith [sq_nonneg ‖z n‖])
  have hw_ne_zero : ∀ n : ℕ, (0 : ℂ) ≠ w n := fun n h0 ↦ by
    have hzn := diskToRhp_rhpToDisk (hz_mem n); change diskToRhp (w n) = z n at hzn
    rw [← h0, diskToRhp_apply, add_zero, sub_zero, div_one] at hzn
    have hre := congrArg Complex.re hzn; simp only [Complex.one_re, z, Complex.ofReal_re] at hre
    have hlt : (1 : ℝ) / ((n : ℝ) + 2) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hF_ne : ∃ s ∈ Complex.openRightHalfPlane, F s ≠ 0 := by
    refine ⟨1, by simp [Complex.mem_openRightHalfPlane_iff], ?_⟩
    change Complex.blaschkeSeqMap 1 w (rhpToDisk 1) ≠ 0; rw [show rhpToDisk 1 = 0 by simp]
    have hcoe : (Complex.blaschkeSeqHInfty 1 hw_blaschke).1 ⟨0, mem_ball_self zero_lt_one⟩ =
        Complex.blaschkeSeqMap 1 w 0 := rfl
    rw [← hcoe, ne_eq, Complex.coe_blaschkeSeqHInfty_eq_zero_iff]
    rintro ⟨n, hn⟩; exact hw_ne_zero n hn
  have hF_zero : ∀ n : ℕ, F (z n) = 0 := fun n ↦ by
    have hcoe : (Complex.blaschkeSeqHInfty 1 hw_blaschke).1
        ⟨w n, bijOn_rhpToDisk_openRightHalfPlane.mapsTo (hz_mem n)⟩ =
        Complex.blaschkeSeqMap 1 w (w n) := rfl
    change Complex.blaschkeSeqMap 1 w (w n) = 0
    rw [← hcoe, Complex.coe_blaschkeSeqHInfty_eq_zero_iff]; exact ⟨n, rfl⟩
  have hterm : ∀ n : ℕ, Real.cos (Complex.arg (z n)) / ‖z n‖ = ((n : ℝ) + 2) ^ 2 := fun n ↦ by
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := by positivity
    have hnorm : ‖z n‖ = (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := by
      dsimp only [z]; rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [Complex.arg_ofReal_of_nonneg hpos.le, Real.cos_zero, hnorm, one_div_one_div]
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Real.cos (Complex.arg (z n)) / ‖z n‖)
      atTop atTop := by
    simp_rw [hterm]; refine tendsto_atTop_mono (fun N : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    calc ((N : ℕ) : ℝ) = ∑ _n ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 2) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨F, z, isBoundedHolomorphicOn_comp_rhpToDisk
      (Complex.isBoundedHolomorphicOn_blaschkeSeqMap 1 hw_blaschke),
    hF_ne, hz_inj, hz_mem, hF_zero,
    fun hsum ↦ not_tendsto_atTop_of_tendsto_nhds hsum.hasSum.tendsto_sum_nat htend, htend⟩

/-- **Sharp Pólya--Szegő / Blaschke Condition on $\mathbb{H}$**:
For any bounded holomorphic function $F$ on `Complex.openRightHalfPlane` not identically zero,
and any injective family of zeros $z : \iota \to \mathbb{H}$ of $F$,
$\sum_{j \in \iota} \frac{\mathrm{Re}\,z_j}{1 + \|z_j\|^2} < \infty$. -/
theorem summable_re_div_one_add_norm_sq_of_isBoundedHolomorphicOn
    {ι : Type*} {F : ℂ → ℂ} {z : ι → ℂ}
    (hF : Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane F)
    (hF_ne : ∃ s₀ ∈ Complex.openRightHalfPlane, F s₀ ≠ 0)
    (hz_inj : Function.Injective z) (hz_mem : ∀ j : ι, z j ∈ Complex.openRightHalfPlane)
    (hz_zero : ∀ j : ι, F (z j) = 0) :
    Summable (fun j : ι ↦ (z j).re / (1 + ‖z j‖ ^ 2)) := by
  classical
  let g : ℂ → ℂ := fun w ↦ F (diskToRhp w)
  let gH := Complex.toHInftyBanachAlg (isBoundedHolomorphicOn_comp_diskToRhp hF)
  have hgH_ne : gH ≠ 0 := by
    rcases hF_ne with ⟨s₀, hs₀, hFs₀⟩; intro hzero
    have hw₀ := bijOn_rhpToDisk_openRightHalfPlane.mapsTo hs₀
    have hev : gH.1 ⟨rhpToDisk s₀, hw₀⟩ = 0 := by
      simpa using congrArg (fun f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦
        f.1 ⟨rhpToDisk s₀, hw₀⟩) hzero
    have hval : gH.1 ⟨rhpToDisk s₀, hw₀⟩ = F s₀ := by
      dsimp only [gH]; rw [Complex.coe_toHInftyBanachAlg_apply]; dsimp only [g]
      rw [diskToRhp_rhpToDisk hs₀]
    exact hFs₀ (hval ▸ hev)
  obtain ⟨B, h, hB, hgBh, hh_ne, _⟩ := Complex.exists_blaschke_mul_nonvanishing hgH_ne
  let w : ι → ℂ := fun j ↦ rhpToDisk (z j)
  have hw_mem : ∀ j : ι, w j ∈ ball (0 : ℂ) 1 :=
    fun j ↦ bijOn_rhpToDisk_openRightHalfPlane.mapsTo (hz_mem j)
  have hw_inj : Function.Injective w := fun j₁ j₂ h12 ↦
    hz_inj (bijOn_rhpToDisk_openRightHalfPlane.injOn (hz_mem j₁) (hz_mem j₂) h12)
  have hB_zero : ∀ j : ι, B.1 ⟨w j, hw_mem j⟩ = 0 := fun j ↦ by
    have hmul := congrArg (fun f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      f.1 ⟨w j, hw_mem j⟩) hgBh
    change gH.1 ⟨w j, hw_mem j⟩ = B.1 ⟨w j, hw_mem j⟩ * h.1 ⟨w j, hw_mem j⟩ at hmul
    have hg_val : gH.1 ⟨w j, hw_mem j⟩ = 0 := by
      dsimp only [gH]; rw [Complex.coe_toHInftyBanachAlg_apply]; dsimp only [g, w]
      rw [diskToRhp_rhpToDisk (hz_mem j), hz_zero j]
    rw [hg_val] at hmul; exact (mul_eq_zero.mp hmul.symm).resolve_right (hh_ne ⟨w j, hw_mem j⟩)
  rw [← isBlaschkeSeq_rhpToDisk_iff hz_mem, Complex.isBlaschkeSeq_iff]
  refine ⟨hw_mem, ?_⟩
  rcases Complex.isBlaschkeElement_iff.mp hB with ⟨u, A, hA, rfl⟩ | ⟨u, ζ, hζ, rfl⟩
  · have hmem_A : ∀ j : ι, w j ∈ A := fun j ↦ by
      have hz0 := hB_zero j; rw [Complex.coe_finiteBlaschkeHInfty_apply] at hz0
      exact (Complex.blaschkeProduct_eq_zero_iff u hA (hw_mem j)).mp hz0
    have hfin_dom : Finite {a : ℂ // a ∈ A} :=
      Finite.of_injective (fun x : {a : ℂ // a ∈ A} ↦ (⟨x.1, by simp [x.2]⟩ : A.toFinset))
        (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))
    have hfin_ι : Finite ι :=
      Finite.of_injective (fun j : ι ↦ (⟨w j, hmem_A j⟩ : {a : ℂ // a ∈ A}))
        fun _ _ h12 ↦ hw_inj (congrArg Subtype.val h12)
    exact Summable.of_finite
  · have hex : ∀ j : ι, ∃ k : ℕ, w j = ζ k := fun j ↦
      (Complex.coe_blaschkeSeqHInfty_eq_zero_iff u hζ ⟨w j, hw_mem j⟩).mp (hB_zero j)
    choose k hk using hex
    have hk_inj : Function.Injective k := fun j₁ j₂ h12 ↦ hw_inj (by rw [hk j₁, hk j₂, h12])
    exact ((Complex.isBlaschkeSeq_iff.mp hζ).2.comp_injective hk_inj).congr fun j ↦ by
      simp only [Function.comp_apply, ← hk j, w, rhpToDisk_apply]

/-- **Sharp Pólya--Szegő Theorem away from $0$**:
If additionally `∃ r₀ > 0, ∀ j, r₀ ≤ ‖z j‖`, then
$\sum_j \frac{\cos(\arg z_j)}{\|z_j\|} < \infty$. -/
theorem summable_cos_arg_div_norm_of_isBoundedHolomorphicOn
    {ι : Type*} {F : ℂ → ℂ} {z : ι → ℂ}
    (hF : Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane F)
    (hF_ne : ∃ s₀ ∈ Complex.openRightHalfPlane, F s₀ ≠ 0)
    (hz_inj : Function.Injective z) (hz_mem : ∀ j : ι, z j ∈ Complex.openRightHalfPlane)
    (hz_zero : ∀ j : ι, F (z j) = 0) {r₀ : ℝ} (hr₀ : 0 < r₀) (hnorm : ∀ j : ι, r₀ ≤ ‖z j‖) :
    Summable (fun j : ι ↦ Real.cos (Complex.arg (z j)) / ‖z j‖) := by
  have hsum := summable_re_div_one_add_norm_sq_of_isBoundedHolomorphicOn
    hF hF_ne hz_inj hz_mem hz_zero
  simp_rw [show ∀ j : ι, Real.cos (Complex.arg (z j)) / ‖z j‖ = (z j).re / ‖z j‖ ^ 2 from
    fun j ↦ by rw [Complex.cos_arg (norm_pos_iff.mp (hr₀.trans_le (hnorm j))), div_div, sq]]
  refine Summable.of_nonneg_of_le
    (fun j ↦ div_nonneg (Complex.mem_openRightHalfPlane_iff.mp (hz_mem j)).le (sq_nonneg _))
    (fun j ↦ ?_) (hsum.mul_left (1 + 1 / r₀ ^ 2))
  have hre_nn : 0 ≤ (z j).re := (Complex.mem_openRightHalfPlane_iff.mp (hz_mem j)).le
  have h1_le : 1 ≤ ‖z j‖ ^ 2 / r₀ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr₀), one_mul]; exact pow_le_pow_left₀ hr₀.le (hnorm j) 2
  have hden_le : 1 + ‖z j‖ ^ 2 ≤ (1 + 1 / r₀ ^ 2) * ‖z j‖ ^ 2 := by
    calc 1 + ‖z j‖ ^ 2 ≤ ‖z j‖ ^ 2 / r₀ ^ 2 + ‖z j‖ ^ 2 := add_le_add h1_le le_rfl
      _ = (1 + 1 / r₀ ^ 2) * ‖z j‖ ^ 2 := by ring
  calc (z j).re / ‖z j‖ ^ 2
      = (1 + 1 / r₀ ^ 2) * ((z j).re / ((1 + 1 / r₀ ^ 2) * ‖z j‖ ^ 2)) := by
        field_simp [show (1 + 1 / r₀ ^ 2) ≠ 0 by positivity]
    _ ≤ (1 + 1 / r₀ ^ 2) * ((z j).re / (1 + ‖z j‖ ^ 2)) := by gcongr

/-- **Polar-form Pólya--Szegő Theorem away from $0$**:
When zeros are given in polar form $z_j = r_j e^{i \theta_j}$ with $0 < r_0 \le r_j$,
$\sum_j \frac{\cos \theta_j}{r_j} < \infty$. -/
theorem summable_cos_div_of_polar_of_isBoundedHolomorphicOn
    {ι : Type*} {F : ℂ → ℂ} {r θ : ι → ℝ}
    (hF : Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane F)
    (hF_ne : ∃ s₀ ∈ Complex.openRightHalfPlane, F s₀ ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr_ge : ∀ j : ι, r₀ ≤ r j)
    (hz_inj : Function.Injective (fun j : ι ↦ (r j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)))
    (hz_mem : ∀ j : ι, (r j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) ∈
      Complex.openRightHalfPlane)
    (hz_zero : ∀ j : ι, F ((r j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) = 0) :
    Summable (fun j : ι ↦ Real.cos (θ j) / r j) := by
  let z : ι → ℂ := fun j ↦ (r j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)
  have hnorm : ∀ j : ι, ‖z j‖ = r j := fun j ↦ by
    dsimp only [z]; rw [norm_mul, Complex.norm_of_nonneg (hr₀.trans_le (hr_ge j)).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (summable_cos_arg_div_norm_of_isBoundedHolomorphicOn hF hF_ne hz_inj hz_mem hz_zero hr₀
    fun j ↦ by rw [hnorm j]; exact hr_ge j).congr fun j ↦ ?_
  have hr_pos : 0 < r j := hr₀.trans_le (hr_ge j)
  have hzj_ne : z j ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
  have hre : (z j).re = r j * Real.cos (θ j) := by
    dsimp only [z]; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [Complex.cos_arg hzj_ne, div_div, ← sq, hnorm j, hre, sq, mul_div_mul_left _ _ hr_pos.ne']

/-- Active positive witness for `summable_re_div_one_add_norm_sq_of_isBoundedHolomorphicOn` and
`summable_cos_arg_div_norm_of_isBoundedHolomorphicOn`: a nonzero bounded holomorphic function on
$\mathbb{H}$ with strictly injective zeros $z_n = (n + 2)^2$ bounded away from $0$, for which
both Blaschke-type series converge. -/
theorem summable_re_div_one_add_norm_sq_witness :
    ∃ (F : ℂ → ℂ) (z : ℕ → ℂ),
      Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane F ∧
      (∃ s₀ ∈ Complex.openRightHalfPlane, F s₀ ≠ 0) ∧
      Function.Injective z ∧
      (∀ n : ℕ, z n ∈ Complex.openRightHalfPlane) ∧
      (∀ n : ℕ, F (z n) = 0) ∧
      (∀ n : ℕ, (4 : ℝ) ≤ ‖z n‖) ∧
      Summable (fun n : ℕ ↦ (z n).re / (1 + ‖z n‖ ^ 2)) ∧
      Summable (fun n : ℕ ↦ Real.cos (Complex.arg (z n)) / ‖z n‖) := by
  let z : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ)
  let w : ℕ → ℂ := fun n ↦ rhpToDisk (z n)
  let F : ℂ → ℂ := fun s ↦ Complex.blaschkeSeqMap 1 w (rhpToDisk s)
  have hz_mem : ∀ n : ℕ, z n ∈ Complex.openRightHalfPlane := fun n ↦ by
    rw [Complex.mem_openRightHalfPlane_iff]; change 0 < ((n : ℝ) + 2) ^ 2; positivity
  have hz_inj : Function.Injective z := fun m n hmn ↦ by
    have hre := congrArg Complex.re hmn; simp only [z, Complex.ofReal_re] at hre
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact Nat.cast_injective (by nlinarith : (m : ℝ) = n)
  have hz_norm : ∀ n : ℕ, (4 : ℝ) ≤ ‖z n‖ := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
    rw [show ‖z n‖ = ((n : ℝ) + 2) ^ 2 by
      dsimp only [z]; rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_blaschke : Complex.IsBlaschkeSeq w := by
    rw [isBlaschkeSeq_rhpToDisk_iff hz_mem]
    have hinv : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ 2) :=
      ((summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 2).mpr
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))).congr fun n ↦ by push_cast; ring
    refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg
      (Complex.mem_openRightHalfPlane_iff.mp (hz_mem n)).le (by positivity)) (fun n ↦ ?_) hinv
    have hpos : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
    have hre : (z n).re = ((n : ℝ) + 2) ^ 2 := by simp only [z, Complex.ofReal_re]
    have hnorm : ‖z n‖ = ((n : ℝ) + 2) ^ 2 := by
      dsimp only [z]; rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hre, hnorm, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [sq_nonneg (((n : ℝ) + 2) ^ 2)]
  have hw_ne_zero : ∀ n : ℕ, (0 : ℂ) ≠ w n := fun n h0 ↦ by
    have hzn := diskToRhp_rhpToDisk (hz_mem n); change diskToRhp (w n) = z n at hzn
    rw [← h0, diskToRhp_apply, add_zero, sub_zero, div_one] at hzn
    have hre := congrArg Complex.re hzn; simp only [Complex.one_re, z, Complex.ofReal_re] at hre
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hF_hol : Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane F :=
    isBoundedHolomorphicOn_comp_rhpToDisk
      (Complex.isBoundedHolomorphicOn_blaschkeSeqMap 1 hw_blaschke)
  have hF_ne : ∃ s₀ ∈ Complex.openRightHalfPlane, F s₀ ≠ 0 := by
    refine ⟨1, by simp [Complex.mem_openRightHalfPlane_iff], ?_⟩
    change Complex.blaschkeSeqMap 1 w (rhpToDisk 1) ≠ 0; rw [show rhpToDisk 1 = 0 by simp]
    have hcoe : (Complex.blaschkeSeqHInfty 1 hw_blaschke).1 ⟨0, mem_ball_self zero_lt_one⟩ =
        Complex.blaschkeSeqMap 1 w 0 := rfl
    rw [← hcoe, ne_eq, Complex.coe_blaschkeSeqHInfty_eq_zero_iff]
    rintro ⟨n, hn⟩; exact hw_ne_zero n hn
  have hF_zero : ∀ n : ℕ, F (z n) = 0 := fun n ↦ by
    have hcoe : (Complex.blaschkeSeqHInfty 1 hw_blaschke).1
        ⟨w n, bijOn_rhpToDisk_openRightHalfPlane.mapsTo (hz_mem n)⟩ =
        Complex.blaschkeSeqMap 1 w (w n) := rfl
    change Complex.blaschkeSeqMap 1 w (w n) = 0
    rw [← hcoe, Complex.coe_blaschkeSeqHInfty_eq_zero_iff]; exact ⟨n, rfl⟩
  exact ⟨F, z, hF_hol, hF_ne, hz_inj, hz_mem, hF_zero, hz_norm,
    summable_re_div_one_add_norm_sq_of_isBoundedHolomorphicOn hF_hol hF_ne hz_inj hz_mem hF_zero,
    summable_cos_arg_div_norm_of_isBoundedHolomorphicOn hF_hol hF_ne hz_inj hz_mem hF_zero
      (by norm_num) hz_norm⟩

end CayleyAndPolyaSzego

/-! ### Pólya--Szegő Laplace Uniqueness Criterion -/

section LaplacePolyaErratumAndRepair

/-- **Counterexample for repeated positive sequences**:
The constant sequence $u_j = 1$ satisfies $\sum_{u_j \ne 0} 1/u_j = \infty$, yet
$\mathrm{range}(u) = \{1\}$ is not a Laplace uniqueness set
(witness: $f(t) = 2 e^{-t} - 3 e^{-2t}$). -/
theorem exists_counterexample_laplace_polya_repeated :
    ∃ (u : ℕ → ℝ) (f : ℝ → ℂ),
      (∀ j : ℕ, 0 ≤ u j) ∧ ¬ Summable (fun j : ℕ ↦ if u j = 0 then 0 else 1 / u j) ∧
      IntegrableOn f (Ioi (0 : ℝ)) volume ∧ ¬ (f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) ∧
      (∀ j : ℕ, PaleyWiener.oneSidedLaplace f (u j : ℂ) = 0) ∧
      ¬ IsLaplaceUniquenessSet (Set.range u) := by
  let u : ℕ → ℝ := fun _ ↦ 1
  let f : ℝ → ℂ := fun t ↦ ((2 * Real.exp (-t) - 3 * Real.exp (-2 * t) : ℝ) : ℂ)
  have i1 := (integrableOn_exp_neg_Ioi 0).const_mul 2
  have i2 := (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul 3
  have i2' := (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul 2
  have i3 := (integrableOn_exp_mul_Ioi (a := -3) (by norm_num) 0).const_mul 3
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume := (i1.sub i2).ofReal
  have hlap1 : PaleyWiener.oneSidedLaplace f (1 : ℂ) = 0 := by
    rw [PaleyWiener.oneSidedLaplace_def]
    have hfun : (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * f t) =
        fun t : ℝ ↦ ((2 * Real.exp (-2 * t) - 3 * Real.exp (-3 * t) : ℝ) : ℂ) := by
      ext t; rw [show Complex.exp (-(1 : ℂ) * (t : ℂ)) = (Real.exp (-t) : ℂ) by
        rw [neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]]
      dsimp only [f]; rw [← Complex.ofReal_mul, Complex.ofReal_inj]
      calc Real.exp (-t) * (2 * Real.exp (-t) - 3 * Real.exp (-2 * t))
          = 2 * (Real.exp (-t) * Real.exp (-t)) - 3 * (Real.exp (-t) * Real.exp (-2 * t)) := by ring
        _ = 2 * Real.exp (-2 * t) - 3 * Real.exp (-3 * t) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring_nf
    rw [hfun, integral_complex_ofReal, integral_sub i2' i3, integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi (a := -2) (by norm_num) 0,
      integral_exp_mul_Ioi (a := -3) (by norm_num) 0]; norm_num
  have hlap0 : PaleyWiener.oneSidedLaplace f (0 : ℂ) = (1 / 2 : ℂ) := by
    rw [PaleyWiener.oneSidedLaplace_def,
      show (fun t : ℝ ↦ Complex.exp (-(0 : ℂ) * (t : ℂ)) * f t) = f from funext fun _ ↦ by simp,
      show f = fun t : ℝ ↦ ((2 * Real.exp (-t) - 3 * Real.exp (-2 * t) : ℝ) : ℂ) from rfl,
      integral_complex_ofReal, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_exp_neg_Ioi_zero, integral_exp_mul_Ioi (a := -2) (by norm_num) 0]; norm_num
  have hf_nz : ¬ (f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) := fun hae ↦ by
    have h0 := oneSidedLaplace_congr_ae_Ioi hae 0
    rw [PaleyWiener.oneSidedLaplace_zero_left, hlap0] at h0; norm_num at h0
  have hnsum : ¬ Summable (fun j : ℕ ↦ if u j = 0 then (0 : ℝ) else 1 / u j) := fun hsum ↦ by
    have ht := hsum.tendsto_atTop_zero
    rw [show (fun j : ℕ ↦ if u j = 0 then (0 : ℝ) else 1 / u j) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [u]] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  exact ⟨u, f, fun _ ↦ zero_le_one, hnsum, hf_int, hf_nz, fun j ↦ by simpa [u] using hlap1,
    fun huniq ↦ hf_nz ((isLaplaceUniquenessSet_iff.mp huniq).2 f hf_int
      (by rintro _ ⟨j, rfl⟩; simpa [u] using hlap1))⟩

private lemma abs_exp_neg_sub_one_le_self {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ u := by
  have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith

private lemma abs_exp_neg_sub_one_le_one {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ 1 := by
  have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hge : (0 : ℝ) ≤ Real.exp (-u) := (Real.exp_pos _).le
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith

private lemma ofReal_cpow_neg_three_halves_add_I {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I) = ((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
      ((Real.cos (Real.log u) : ℂ) + Complex.I * (Real.sin (Real.log u) : ℂ)) := by
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  have h1 : (u : ℂ) ^ (-3 / 2 : ℂ) = ((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow hu.le (-3 / 2 : ℝ)).symm
  have h2 : (u : ℂ) ^ Complex.I =
      (Real.cos (Real.log u) : ℂ) + Complex.I * (Real.sin (Real.log u) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
      ← Complex.ofReal_log hu.le, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [h1, h2]

private lemma integrableOn_exp_sub_one_mul_rpow_Ioi :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ)) (Ioi (0 : ℝ)) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_id.pow_const _).aestronglyMeasurable
  constructor
  · refine ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).1).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    calc |Real.exp (-u) - 1| * u ^ (-3 / 2 : ℝ) ≤ u * u ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_le_self hu_pos.le)
            (Real.rpow_nonneg hu_pos.le _)
      _ = u ^ (-1 / 2 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one u]
          rw [← Real.rpow_add hu_pos]; norm_num
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).mono'
      (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    exact (mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_le_one hu_pos.le)
      (Real.rpow_nonneg hu_pos.le _)).trans_eq (one_mul _)

private lemma integrableOn_exp_sub_one_mul_cpow_Ioi :
    IntegrableOn (fun u : ℝ ↦ ((Real.exp (-u) - 1 : ℝ) : ℂ) *
      (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I)) (Ioi (0 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ ((Real.exp (-u) - 1 : ℝ) : ℂ) *
      (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I)) (volume.restrict (Ioi (0 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable (fun u hu ↦
      ((by fun_prop : Continuous fun x : ℝ ↦ ((Real.exp (-x) - 1 : ℝ) : ℂ)).continuousAt.mul
        (Complex.continuousAt_ofReal_cpow_const _ _
          (Or.inr (mem_Ioi.mp hu).ne'))).continuousWithinAt) measurableSet_Ioi
  refine integrableOn_exp_sub_one_mul_rpow_Ioi.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := mem_Ioi.mp hu
  have hre : ((-3 / 2 : ℂ) + Complex.I).re = (-3 / 2 : ℝ) := by norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
    hre, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]

private lemma integrableOn_exp_sub_one_mul_rpow_trig (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_bdd : ∀ x : ℝ, |φ x| ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * φ (Real.log u))
      (Ioi (0 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * φ (Real.log u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((Continuous.measurable (by fun_prop)).mul (measurable_id.pow_const _)).mul
      (hφ_meas.comp Real.measurable_log)).aestronglyMeasurable
  refine integrableOn_exp_sub_one_mul_rpow_Ioi.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hφ_bdd _)

private lemma integral_exp_sub_one_mul_cpow_ne_zero :
    ∫ u in Ioi (0 : ℝ),
      ((Real.exp (-u) - 1 : ℝ) : ℂ) * (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I) ≠ 0 := by
  let h : ℝ → ℂ := fun u ↦ ((Real.exp (-u) - 1 : ℝ) : ℂ) * (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I)
  let K : ℝ → ℂ := fun u ↦ ((Real.exp (-u) - 1 : ℝ) : ℂ) * (u : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I)
  have hh_int : IntegrableOn h (Ioi (0 : ℝ)) volume := integrableOn_exp_sub_one_mul_cpow_Ioi
  have hgam_re : (0 : ℝ) < ((1 / 2 : ℂ) + Complex.I).re := by norm_num
  have hgam_int : IntegrableOn (fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ) *
      (u : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I)) (Ioi (0 : ℝ)) volume :=
    (Complex.GammaIntegral_convergent hgam_re).congr_fun (fun u _ ↦ by
      rw [show ((1 / 2 : ℂ) + Complex.I) - 1 = (-1 / 2 : ℂ) + Complex.I by ring]) measurableSet_Ioi
  have hgam_neg : IntegrableOn (fun u : ℝ ↦
      -(((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I)))
      (Ioi (0 : ℝ)) volume := hgam_int.neg
  have hK_cont : ContinuousOn K (Ici (0 : ℝ)) := fun u hu ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      refine ⟨min 1 (ε ^ 2), lt_min one_pos (sq_pos_of_pos hε), fun x hx_mem hx_dist ↦ ?_⟩
      rw [show K 0 = 0 by simp [K], dist_zero_right]
      rcases eq_or_lt_of_le (mem_Ici.mp hx_mem) with rfl | hx_pos
      · simpa [K] using hε
      · have hx_lt : x < ε ^ 2 := by
          simpa [Real.dist_eq, abs_of_pos hx_pos] using hx_dist.trans_le (min_le_right 1 (ε ^ 2))
        have hre : ((-1 / 2 : ℂ) + Complex.I).re = (-1 / 2 : ℝ) := by norm_num
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hre]
        calc |Real.exp (-x) - 1| * x ^ (-1 / 2 : ℝ) ≤ x * x ^ (-1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_le_self hx_pos.le)
                (Real.rpow_nonneg hx_pos.le _)
          _ = Real.sqrt x := by
              conv_lhs => lhs; rw [← Real.rpow_one x]
              rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]; norm_num
          _ < ε := Real.sqrt_lt' hε |>.mpr hx_lt
    · exact ((by fun_prop : Continuous fun x : ℝ ↦ ((Real.exp (-x) - 1 : ℝ) : ℂ)).continuousAt.mul
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu_pos.ne'))).continuousWithinAt
  have hK_deriv : ∀ X : ℝ, 0 ≤ X → ∀ u ∈ Ioo (0 : ℝ) X,
      HasDerivAt K (-(((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I)) +
        ((-1 / 2 : ℂ) + Complex.I) * h u) u := fun _ _ u hu ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ ((Real.exp (-x) - 1 : ℝ) : ℂ))
        (-((Real.exp (-u) : ℝ) : ℂ)) u := by
      simpa using (((hasDerivAt_id u).neg.exp.sub_const 1).ofReal_comp)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I))
        (((-1 / 2 : ℂ) + Complex.I) * (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I)) u := by
      have hcp := (hasDerivAt_id (u : ℂ)).cpow_const (c := (-1 / 2 : ℂ) + Complex.I)
        (Complex.ofReal_mem_slitPlane.2 hu.1)
      simpa [show ((-1 / 2 : ℂ) + Complex.I) - 1 = (-3 / 2 : ℂ) + Complex.I by ring] using
        hcp.comp_ofReal
    refine (hd1.mul hd2).congr_deriv ?_; dsimp only [h]; ring
  have hint_all := hgam_neg.add (hh_int.const_mul ((-1 / 2 : ℂ) + Complex.I))
  have hK_int_eq : ∀ X : ℝ, 0 ≤ X →
      ∫ u in (0 : ℝ)..X, (-(((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I)) +
        ((-1 / 2 : ℂ) + Complex.I) * h u) = K X := fun X hX ↦ by
    simpa [K] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX
      (hK_cont.mono Icc_subset_Ici_self) (hK_deriv X hX)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr
        (hint_all.mono_set Ioc_subset_Ioi_self))
  have hK_tend : Tendsto K atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with X hX
    have hre : ((-1 / 2 : ℂ) + Complex.I).re = (-1 / 2 : ℝ) := by norm_num
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hX), hre]
    simpa [neg_div] using mul_le_mul_of_nonneg_right
      (abs_exp_neg_sub_one_le_one (mem_Ioi.mp hX).le) (Real.rpow_nonneg (mem_Ioi.mp hX).le _)
  have h_zero_int :
      ∫ u in Ioi (0 : ℝ), (-(((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I)) +
        ((-1 / 2 : ℂ) + Complex.I) * h u) = 0 :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint_all tendsto_id)
      (hK_tend.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun X hX ↦ (hK_int_eq X hX).symm))
  rw [integral_add hgam_neg (hh_int.const_mul _), integral_neg, integral_const_mul] at h_zero_int
  have hgam_eq :
      ∫ u in Ioi (0 : ℝ), ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I) =
        Complex.Gamma ((1 / 2 : ℂ) + Complex.I) := by
    rw [Complex.Gamma_eq_integral hgam_re, Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show ((1 / 2 : ℂ) + Complex.I) - 1 = (-1 / 2 : ℂ) + Complex.I by ring]
  rw [hgam_eq] at h_zero_int
  have hmul_eq : ((-1 / 2 : ℂ) + Complex.I) * ∫ u in Ioi (0 : ℝ), h u =
      Complex.Gamma ((1 / 2 : ℂ) + Complex.I) := by linear_combination h_zero_int
  intro hzero; rw [hzero, mul_zero] at hmul_eq
  exact Complex.Gamma_ne_zero_of_re_pos (by norm_num) hmul_eq.symm

private lemma integral_exp_sub_mul_osc_eq (s : ℝ) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) - 1) *
        (if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0) =
      Real.sqrt s * ∫ u in Ioi s,
        (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s) := by
  have hIoi1 : ∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) - 1) *
        (if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0) =
      ∫ t in Ioi (1 : ℝ), (Real.exp (-s * t) - 1) * (t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ 1)] with t ht
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · simp [indicator_apply, hlt.not_ge, not_lt.mpr hlt.le]
    · exact absurd rfl ht
    · simp [indicator_of_mem (mem_Ioi.mpr (zero_lt_one.trans hgt)),
        indicator_of_mem (mem_Ioi.mpr hgt), hgt.le]
  have hcomp := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (Real.exp (-u) - 1) * (u / s) ^ (-3 / 2 : ℝ) * Real.cos (Real.log (u / s)))
    (1 : ℝ) hs
  rw [mul_one, smul_eq_mul] at hcomp
  have hcomp_clean : ∫ t in Ioi (1 : ℝ),
        (Real.exp (-s * t) - 1) * (t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t)) =
      s⁻¹ * ∫ u in Ioi s,
        (Real.exp (-u) - 1) * (u / s) ^ (-3 / 2 : ℝ) * Real.cos (Real.log (u / s)) := by
    rw [← hcomp]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [mul_div_cancel_left₀ _ hs.ne', neg_mul, mul_assoc]
  rw [hIoi1, hcomp_clean, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := hs.trans (mem_Ioi.mp hu)
  have hrpow : s⁻¹ * (u / s) ^ (-3 / 2 : ℝ) = Real.sqrt s * u ^ (-3 / 2 : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow hu_pos.le (inv_nonneg.mpr hs.le), Real.inv_rpow hs.le,
      ← Real.rpow_neg hs.le, ← Real.rpow_neg_one s, Real.sqrt_eq_rpow]
    calc s ^ (-1 : ℝ) * (u ^ (-3 / 2 : ℝ) * s ^ (-(-3 / 2 : ℝ)))
        = (s ^ (-1 : ℝ) * s ^ (3 / 2 : ℝ)) * u ^ (-3 / 2 : ℝ) := by ring_nf
      _ = s ^ (1 / 2 : ℝ) * u ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add hs]; norm_num
  rw [Real.log_div hu_pos.ne' hs.ne']
  calc s⁻¹ * ((Real.exp (-u) - 1) * (u / s) ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s))
      = (Real.exp (-u) - 1) * (s⁻¹ * (u / s) ^ (-3 / 2 : ℝ)) *
          Real.cos (Real.log u - Real.log s) := by ring
    _ = Real.sqrt s * ((Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) *
          Real.cos (Real.log u - Real.log s)) := by rw [hrpow]; ring

private lemma abs_integral_tail_osc_le (s : ℝ) (hs : 0 < s)
    (hi_full : IntegrableOn
      (fun u : ℝ ↦ (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s))
      (Ioi (0 : ℝ)) volume) :
    |∫ u in Ioc (0 : ℝ) s,
        (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s)| ≤
      2 * Real.sqrt s := by
  refine abs_integral_le_integral_abs.trans ?_
  have hle : ∫ u in Ioc (0 : ℝ) s,
      |(Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s)| ≤
      ∫ u in Ioc (0 : ℝ) s, u ^ (-1 / 2 : ℝ) := by
    refine integral_mono_ae (hi_full.mono_set Ioc_subset_Ioi_self).abs
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := hu.1
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    calc |Real.exp (-u) - 1| * u ^ (-3 / 2 : ℝ) * |Real.cos (Real.log u - Real.log s)|
        ≤ (u * u ^ (-3 / 2 : ℝ)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_le_self hu_pos.le)
            (Real.rpow_nonneg hu_pos.le _)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = u ^ (-1 / 2 : ℝ) := by
          conv_lhs => lhs; lhs; rw [← Real.rpow_one u]
          rw [mul_one, ← Real.rpow_add hu_pos]; norm_num
  refine hle.trans_eq ?_
  rw [← intervalIntegral.integral_of_le hs.le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
    Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
  norm_num; ring

private lemma laplace_oscillatory_asymp (c₀ A B : ℝ)
    (hc₀ : c₀ = ∫ t in Ioi (0 : ℝ),
      if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0)
    (hA : A = ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u))
    (hB : B = ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.sin (Real.log u))
    (hf₀_int : IntegrableOn (fun t : ℝ ↦
      if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0) (Ioi (0 : ℝ)) volume)
    (s : ℝ) (hs : 0 < s) :
    |(∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        ((if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0) - c₀ * Real.exp (-t))) -
      Real.sqrt s * (A * Real.cos (Real.log s) + B * Real.sin (Real.log s))| ≤ (2 + |c₀|) * s := by
  let f₀ : ℝ → ℝ := fun t ↦ if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0
  let fR : ℝ → ℝ := fun t ↦ f₀ t - c₀ * Real.exp (-t)
  have hfR_int : IntegrableOn fR (Ioi (0 : ℝ)) volume :=
    hf₀_int.sub ((integrableOn_exp_neg_Ioi 0).const_mul c₀)
  have hfR_zero : ∫ t in Ioi (0 : ℝ), fR t = 0 := by
    rw [integral_sub hf₀_int ((integrableOn_exp_neg_Ioi 0).const_mul c₀), integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one, ← hc₀, sub_self]
  have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * fR t) (Ioi 0) :=
    hfR_int.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hfR_int.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_right
            (Real.exp_le_one_iff.mpr (by nlinarith [hs, mem_Ioi.mp ht]))
            (norm_nonneg (fR t))).trans_eq (one_mul _))
  have hi_exp₀ : IntegrableOn (fun t : ℝ ↦ (Real.exp (-s * t) - 1) * f₀ t) (Ioi 0) :=
    hf₀_int.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf₀_int.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, neg_mul]; dsimp only [f₀]
          exact (mul_le_mul_of_nonneg_right
            (abs_exp_neg_sub_one_le_one (mul_nonneg hs.le (mem_Ioi.mp ht).le))
            (abs_nonneg (if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0))).trans_eq
            (one_mul _))
  have hi_exp₁ :
      IntegrableOn (fun t : ℝ ↦ c₀ * ((Real.exp (-s * t) - 1) * Real.exp (-t))) (Ioi 0) :=
    (((integrableOn_exp_mul_Ioi (a := -(s + 1)) (by linarith) 0).sub
      (integrableOn_exp_neg_Ioi 0)).const_mul c₀).congr (Eventually.of_forall fun t ↦ by
        dsimp only; rw [Pi.sub_apply, show -(s + 1) * t = -s * t + -t by ring, Real.exp_add]; ring)
  have hsplit : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * fR t) =
      (∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) - 1) * f₀ t) -
        c₀ * ∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) - 1) * Real.exp (-t) := by
    have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * fR t =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) - 1) * fR t := by
      rw [show (fun t ↦ (Real.exp (-s * t) - 1) * fR t) =
        fun t ↦ Real.exp (-s * t) * fR t - fR t from funext fun _ ↦ by ring,
        integral_sub hi1 hfR_int, hfR_zero, sub_zero]
    rw [h1, show (fun t ↦ (Real.exp (-s * t) - 1) * fR t) =
      fun t ↦ (Real.exp (-s * t) - 1) * f₀ t - c₀ * ((Real.exp (-s * t) - 1) * Real.exp (-t))
      from funext fun _ ↦ by dsimp only [fR]; ring,
      integral_sub hi_exp₀ hi_exp₁, integral_const_mul]
  have hterm2 : |c₀ * ∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) - 1) * Real.exp (-t)| ≤ |c₀| * s := by
    rw [show (fun t : ℝ ↦ (Real.exp (-s * t) - 1) * Real.exp (-t)) =
      fun t : ℝ ↦ Real.exp (-(s + 1) * t) - Real.exp (-t) from funext fun t ↦ by
        rw [show -(s + 1) * t = -s * t + -t by ring, Real.exp_add]; ring,
      integral_sub (integrableOn_exp_mul_Ioi (a := -(s + 1)) (by linarith) 0)
        (integrableOn_exp_neg_Ioi 0), integral_exp_mul_Ioi (a := -(s + 1)) (by linarith) 0,
      integral_exp_neg_Ioi_zero, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div,
      show (s + 1)⁻¹ - 1 = -s / (s + 1) by field_simp [(by linarith : s + 1 ≠ 0)]; ring,
      abs_mul, abs_div, abs_neg, abs_of_pos hs, abs_of_pos (by linarith : 0 < s + 1)]
    exact mul_le_mul_of_nonneg_left (div_le_self hs.le (by linarith)) (abs_nonneg c₀)
  have hcos_int := integrableOn_exp_sub_one_mul_rpow_trig Real.cos Real.measurable_cos
    Real.abs_cos_le_one
  have hsin_int := integrableOn_exp_sub_one_mul_rpow_trig Real.sin Real.measurable_sin
    Real.abs_sin_le_one
  have hAB_eq : A * Real.cos (Real.log s) + B * Real.sin (Real.log s) =
      ∫ u in Ioi (0 : ℝ),
        (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s) := by
    rw [hA, hB, ← integral_mul_const, ← integral_mul_const,
      ← integral_add (hcos_int.mul_const _) (hsin_int.mul_const _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [Real.cos_sub]; ring
  have hi_full : IntegrableOn
      (fun u : ℝ ↦ (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s))
      (Ioi (0 : ℝ)) volume :=
    ((hcos_int.mul_const (Real.cos (Real.log s))).add
      (hsin_int.mul_const (Real.sin (Real.log s)))).congr
      (Eventually.of_forall fun u ↦ by dsimp; rw [Real.cos_sub]; ring)
  have hsplit_tail :
      (∫ u in Ioi s, (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s)) -
        (∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) *
          Real.cos (Real.log u - Real.log s)) =
        -(∫ u in Ioc (0 : ℝ) s, (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) *
          Real.cos (Real.log u - Real.log s)) := by
    have hunion := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := s))
      measurableSet_Ioi (hi_full.mono_set Ioc_subset_Ioi_self)
      (hi_full.mono_set (Ioi_subset_Ioi hs.le))
    rw [Ioc_union_Ioi_eq_Ioi hs.le] at hunion; linarith
  set T : ℝ := ∫ u in Ioc (0 : ℝ) s,
    (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u - Real.log s)
  set E : ℝ := ∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) - 1) * Real.exp (-t)
  dsimp only [fR, f₀] at hsplit ⊢
  calc |(∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
          ((if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0) - c₀ * Real.exp (-t))) -
        Real.sqrt s * (A * Real.cos (Real.log s) + B * Real.sin (Real.log s))|
      = |Real.sqrt s * (-T) - c₀ * E| := by
        rw [hsplit, integral_exp_sub_mul_osc_eq s hs, hAB_eq]; congr 1
        linear_combination Real.sqrt s * hsplit_tail
    _ ≤ Real.sqrt s * (2 * Real.sqrt s) + |c₀| * s :=
        (abs_sub _ _).trans (add_le_add (by
          rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg s)]
          exact mul_le_mul_of_nonneg_left (abs_integral_tail_osc_le s hs hi_full)
            (Real.sqrt_nonneg s)) hterm2)
    _ = (2 + |c₀|) * s := by
        rw [show Real.sqrt s * (2 * Real.sqrt s) = 2 * (Real.sqrt s * Real.sqrt s) by ring,
          Real.mul_self_sqrt hs.le]; ring

private lemma integrableOn_osc_decay :
    IntegrableOn (fun t : ℝ ↦ if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0)
      (Ioi (0 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Measurable.ite measurableSet_Ici ((measurable_id.pow_const _).mul
      (Real.measurable_cos.comp Real.measurable_log)) measurable_const).aestronglyMeasurable
  have hIci : IntegrableOn (fun t : ℝ ↦ if 1 ≤ t then t ^ (-3 / 2 : ℝ) else 0)
      (Ioi (0 : ℝ)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have heq : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ if 1 ≤ t then t ^ (-3 / 2 : ℝ) else 0)
        =ᵐ[volume] (Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ)) := by
      filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ 1)] with t ht
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · simp [indicator_apply, hlt.not_ge, not_lt.mpr hlt.le]
      · exact absurd rfl ht
      · simp [indicator_of_mem (mem_Ioi.mpr (zero_lt_one.trans hgt)),
          indicator_of_mem (mem_Ioi.mpr hgt), hgt.le]
    rw [integrable_congr heq, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  refine hIci.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht; split_ifs with h1
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) (Real.abs_cos_le_one _)
  · simp

private lemma not_ae_zero_osc_sub_exp (c₀ : ℝ) :
    ¬ (fun t : ℝ ↦
        (if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0) - c₀ * Real.exp (-t))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  intro haeR
  by_cases hc₀ : c₀ = 0
  · have hne : NeZero (volume.restrict (Ioo (1 : ℝ) (Real.exp (Real.pi / 4)))) :=
      ⟨by rw [ne_eq, Measure.restrict_eq_zero]
          exact (isOpen_Ioo.measure_pos volume ⟨(1 + Real.exp (Real.pi / 4)) / 2,
            ⟨by linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < Real.pi / 4)],
             by linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < Real.pi / 4)]⟩⟩).ne'⟩
    obtain ⟨t, ht_eq, ht_mem⟩ := ((ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)) haeR).and
      (ae_restrict_mem (measurableSet_Ioo (a := (1 : ℝ)) (b := Real.exp (Real.pi / 4))))).exists
    have hlog_pos : 0 < Real.log t := Real.log_pos ht_mem.1
    have hlog_lt : Real.log t < Real.pi / 4 := by
      rw [← Real.log_exp (Real.pi / 4)]
      exact Real.log_lt_log (zero_lt_one.trans ht_mem.1) ht_mem.2
    have hcos : 0 < Real.cos (Real.log t) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hfR_pos : 0 <
        (if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0) - c₀ * Real.exp (-t) := by
      simp only [hc₀, zero_mul, sub_zero, ht_mem.1.le, ↓reduceIte]
      exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht_mem.1) _) hcos
    exact hfR_pos.ne' ht_eq
  · have hne : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [ne_eq, Measure.restrict_eq_zero]; simp [Real.volume_Ioo]⟩
    obtain ⟨t, ht_eq, ht_mem⟩ := ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
      haeR).and (ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))).exists
    change (if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0) - c₀ * Real.exp (-t) = 0
      at ht_eq
    simp only [not_le.mpr ht_mem.2, ↓reduceIte, zero_sub] at ht_eq
    exact mul_ne_zero (neg_ne_zero.mpr hc₀) (Real.exp_pos (-t)).ne'
      (by linarith : -c₀ * Real.exp (-t) = 0)

private lemma integral_osc_cos_add_I_sin_ne_zero :
    ((∫ u in Ioi (0 : ℝ),
        (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u) : ℝ) : ℂ) +
      ((∫ u in Ioi (0 : ℝ),
        (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.sin (Real.log u) : ℝ) : ℂ) *
        Complex.I ≠ 0 := by
  have hc := integrableOn_exp_sub_one_mul_cpow_Ioi
  have hre_part : (∫ u in Ioi (0 : ℝ),
      ((Real.exp (-u) - 1 : ℝ) : ℂ) * (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I)).re =
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [RCLike.re_eq_complex_re, ofReal_cpow_neg_three_halves_add_I (mem_Ioi.mp hu),
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have him_part : (∫ u in Ioi (0 : ℝ),
      ((Real.exp (-u) - 1 : ℝ) : ℂ) * (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I)).im =
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.sin (Real.log u) := by
    rw [← RCLike.im_eq_complex_im, ← integral_im hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [RCLike.im_eq_complex_im, ofReal_cpow_neg_three_halves_add_I (mem_Ioi.mp hu),
      Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  rw [show ((∫ u in Ioi (0 : ℝ),
          (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u) : ℝ) : ℂ) +
        ((∫ u in Ioi (0 : ℝ),
          (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.sin (Real.log u) : ℝ) : ℂ) * Complex.I =
      ∫ u in Ioi (0 : ℝ),
        ((Real.exp (-u) - 1 : ℝ) : ℂ) * (u : ℂ) ^ ((-3 / 2 : ℂ) + Complex.I) from
    Complex.ext (by rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, hre_part]; ring)
      (by rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, him_part]; ring)]
  exact integral_exp_sub_one_mul_cpow_ne_zero

/-- **Counterexample for injective decreasing positive sequences accumulating at $0$**:
There exists a strictly decreasing sequence $u : \mathbb{N} \to (0, \infty)$ (hence injective and
satisfying $\sum_{j=0}^\infty \frac{1}{u_j} = \infty$) together with a nonzero causal function
$f \in L^1(\mathbb{R}_+)$ whose Laplace transform vanishes at every $u_j$. -/
theorem exists_counterexample_laplace_polya_injective_near_zero :
    ∃ (u : ℕ → ℝ) (f : ℝ → ℂ),
      StrictAnti u ∧ (∀ j : ℕ, 0 < u j) ∧ ¬ Summable (fun j : ℕ ↦ 1 / u j) ∧
      IntegrableOn f (Ioi (0 : ℝ)) volume ∧ ¬ (f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) ∧
      (∀ j : ℕ, PaleyWiener.oneSidedLaplace f (u j : ℂ) = 0) ∧
      ¬ IsLaplaceUniquenessSet (Set.range u) := by
  let f₀ : ℝ → ℝ := fun t ↦ if 1 ≤ t then t ^ (-3 / 2 : ℝ) * Real.cos (Real.log t) else 0
  have hf₀_int : IntegrableOn f₀ (Ioi (0 : ℝ)) volume := integrableOn_osc_decay
  let c₀ : ℝ := ∫ t in Ioi (0 : ℝ), f₀ t
  let fR : ℝ → ℝ := fun t ↦ f₀ t - c₀ * Real.exp (-t)
  let f : ℝ → ℂ := fun t ↦ (fR t : ℂ)
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume :=
    (hf₀_int.sub ((integrableOn_exp_neg_Ioi 0).const_mul c₀)).ofReal
  have hf_nz : ¬ (f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) := fun hae ↦
    not_ae_zero_osc_sub_exp c₀ (hae.mono fun _ ht ↦ by simpa [f] using congrArg Complex.re ht)
  let L : ℝ → ℝ := fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * fR t
  have hL_lap : ∀ s : ℝ, 0 ≤ s → PaleyWiener.oneSidedLaplace f (s : ℂ) = (L s : ℂ) := fun s _ ↦ by
    rw [PaleyWiener.oneSidedLaplace_def, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show Complex.exp (-(s : ℂ) * (t : ℂ)) = (Real.exp (-s * t) : ℂ) by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]]; simp [f]
  have hL_cont : ContinuousOn L (Ici (0 : ℝ)) := by
    have hcomp := Complex.continuous_re.comp_continuousOn
      ((continuousOn_oneSidedLaplace_closedRightHalfPlane hf_int).comp
        Complex.continuous_ofReal.continuousOn
        (fun s hs ↦ by simpa [Complex.mem_closedRightHalfPlane_iff] using mem_Ici.mp hs))
    exact hcomp.congr fun s hs ↦ by
      dsimp only [Function.comp_apply]; rw [hL_lap s (mem_Ici.mp hs), Complex.ofReal_re]
  let A : ℝ := ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.cos (Real.log u)
  let B : ℝ := ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (-3 / 2 : ℝ) * Real.sin (Real.log u)
  have hAB_ne : (A : ℂ) + (B : ℂ) * Complex.I ≠ 0 := integral_osc_cos_add_I_sin_ne_zero
  let R : ℝ := ‖(A : ℂ) + (B : ℂ) * Complex.I‖; have hR_pos : 0 < R := norm_pos_iff.mpr hAB_ne
  let φ : ℝ := Complex.arg ((A : ℂ) + (B : ℂ) * Complex.I)
  have hAB_cos_sin : A * Real.cos φ + B * Real.sin φ = R := by
    rw [show Real.cos φ = A / R by simpa [φ, R] using Complex.cos_arg hAB_ne,
      show Real.sin φ = B / R by simpa [φ, R] using Complex.sin_arg ((A : ℂ) + (B : ℂ) * Complex.I)]
    have hR_sq : A ^ 2 + B ^ 2 = R ^ 2 := by
      dsimp only [R]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    field_simp [hR_pos.ne']; linarith [hR_sq]
  let aSeq : ℕ → ℝ := fun k ↦ Real.exp (φ - 2 * Real.pi * (k : ℝ))
  let bSeq : ℕ → ℝ := fun k ↦ Real.exp (φ - (2 * (k : ℝ) + 1) * Real.pi)
  have ha_tend : Tendsto (fun k : ℕ ↦ (2 + |c₀|) * Real.sqrt (aSeq k)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ φ - 2 * Real.pi * (k : ℝ)) atTop atBot := by
      simpa only [sub_eq_add_neg, Function.comp_apply] using tendsto_atBot_add_const_left atTop φ
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
          (by positivity : (0 : ℝ) < 2 * Real.pi)))
    have hexp : Tendsto aSeq atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hexp).const_mul (2 + |c₀|)
  obtain ⟨K, hK⟩ := (ha_tend.eventually (gt_mem_nhds (half_pos hR_pos))).exists_forall_of_atTop
  have hK_le : (2 + |c₀|) * Real.sqrt (aSeq K) < R / 2 := hK K le_rfl
  have hsign : ∀ x : ℝ, 0 < x → x ≤ aSeq K →
      (A * Real.cos (Real.log x) + B * Real.sin (Real.log x) = R → 0 < L x) ∧
      (A * Real.cos (Real.log x) + B * Real.sin (Real.log x) = -R → L x < 0) :=
    fun x hx_pos hx_le ↦ by
      have hsq_le : Real.sqrt x ≤ Real.sqrt (aSeq K) := Real.sqrt_le_sqrt hx_le
      have h_err := abs_sub_le_iff.mp
        (laplace_oscillatory_asymp c₀ A B rfl rfl rfl hf₀_int x hx_pos)
      have hmul_pos : 0 < Real.sqrt x * (R - (2 + |c₀|) * Real.sqrt x) :=
        mul_pos (Real.sqrt_pos.mpr hx_pos) (by nlinarith)
      have hsq_id : (2 + |c₀|) * x = Real.sqrt x * ((2 + |c₀|) * Real.sqrt x) := by
        calc (2 + |c₀|) * x = (2 + |c₀|) * (Real.sqrt x * Real.sqrt x) := by
              rw [Real.mul_self_sqrt hx_pos.le]
          _ = _ := by ring
      dsimp only [L, fR, f₀]
      constructor <;> intro htrig <;> rw [htrig] at h_err <;> linarith
  have hL_a_pos : ∀ n : ℕ, 0 < L (aSeq (K + n)) := fun n ↦
    (hsign (aSeq (K + n)) (Real.exp_pos _) (Real.exp_le_exp.mpr (by
      push_cast; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]))).1 (by
        rw [Real.log_exp, show φ - 2 * Real.pi * ((K + n : ℕ) : ℝ) =
          φ - ((K + n : ℕ) : ℝ) * (2 * Real.pi) by ring,
          Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi, hAB_cos_sin])
  have hL_b_neg : ∀ n : ℕ, L (bSeq (K + n)) < 0 := fun n ↦
    (hsign (bSeq (K + n)) (Real.exp_pos _) (Real.exp_le_exp.mpr (by
      push_cast; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]))).2 (by
        rw [Real.log_exp, show φ - (2 * ((K + n : ℕ) : ℝ) + 1) * Real.pi =
          (φ - Real.pi) - ((K + n : ℕ) : ℝ) * (2 * Real.pi) by ring,
          Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi,
          Real.cos_sub_pi, Real.sin_sub_pi]; linarith [hAB_cos_sin])
  have hex_root : ∀ n : ℕ, ∃ u ∈ Ioo (bSeq (K + n)) (aSeq (K + n)), L u = 0 := fun n ↦ by
    have hba : bSeq (K + n) < aSeq (K + n) :=
      Real.exp_lt_exp.mpr (by push_cast; linarith [Real.pi_pos])
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hba.le
      (hL_cont.mono (fun _ hx ↦ (Real.exp_pos _).le.trans hx.1))
      ⟨(hL_b_neg n).le, (hL_a_pos n).le⟩
    exact ⟨u, ⟨lt_of_le_of_ne hu_mem.1 (fun h1 ↦ (hL_b_neg n).ne (h1 ▸ hu_eq)),
      lt_of_le_of_ne hu_mem.2 (fun h2 ↦ (hL_a_pos n).ne' (h2 ▸ hu_eq))⟩, hu_eq⟩
  choose u hu_mem hu_zero using hex_root
  have hu_anti : StrictAnti u := strictAnti_nat_of_succ_lt fun n ↦
    (hu_mem (n + 1)).2.trans ((Real.exp_lt_exp.mpr (by
      push_cast; linarith [Real.pi_pos])).trans (hu_mem n).1)
  have hu_pos : ∀ j : ℕ, 0 < u j := fun j ↦ (Real.exp_pos _).trans (hu_mem j).1
  have hu_nsum : ¬ Summable (fun j : ℕ ↦ 1 / u j) := fun hsum ↦ by
    have hge : ∀ j : ℕ, 1 / aSeq K ≤ 1 / u j := fun j ↦
      one_div_le_one_div_of_le (hu_pos j) ((hu_mem j).2.le.trans (Real.exp_le_exp.mpr (by
        push_cast; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) j])))
    have hlim_le := ge_of_tendsto hsum.tendsto_atTop_zero (Eventually.of_forall hge)
    linarith [one_div_pos.mpr (Real.exp_pos (φ - 2 * Real.pi * (K : ℝ)))]
  exact ⟨u, f, hu_anti, hu_pos, hu_nsum, hf_int, hf_nz,
    fun j ↦ by rw [hL_lap (u j) (hu_pos j).le, hu_zero j, Complex.ofReal_zero],
    fun huniq ↦ hf_nz ((isLaplaceUniquenessSet_iff.mp huniq).2 f hf_int fun _ ⟨j, hj⟩ ↦ by
      rw [← hj, hL_lap (u j) (hu_pos j).le, hu_zero j, Complex.ofReal_zero])⟩

/-- **Sharp Pólya--Szegő Laplace Uniqueness Criterion (Blaschke-divergent form)**:
If $u : \iota \to [0, \infty)$ is injective on $\{j \mid u_j \ne 0\}$ and
$\sum_{j \in \iota} \frac{u_j}{1 + u_j^2} = \infty$, then $\mathrm{range}(u)$ is a Laplace
uniqueness set. -/
theorem isLaplaceUniquenessSet_of_not_summable_div_one_add_sq {ι : Type*} {u : ι → ℝ}
    (hu_nn : ∀ j : ι, 0 ≤ u j) (hu_inj : Set.InjOn u {j : ι | u j ≠ 0})
    (hdiv : ¬ Summable (fun j : ι ↦ u j / (1 + u j ^ 2))) :
    IsLaplaceUniquenessSet (Set.range u) := by
  refine isLaplaceUniquenessSet_iff.mpr
    ⟨by rintro _ ⟨j, rfl⟩; exact mem_Ici.mpr (hu_nn j), fun f hf hf0 ↦ ?_⟩
  by_contra hnz
  have hs₀ : ∃ s₀ ∈ Ioi (0 : ℝ), PaleyWiener.oneSidedLaplace f (s₀ : ℂ) ≠ 0 := by
    by_contra! hall
    exact hnz ((isLaplaceUniquenessSet_iff.mp isLaplaceUniquenessSet_Ioi_zero).2 f hf hall)
  rcases hs₀ with ⟨s₀, hs₀_pos, hs₀_ne⟩
  let ι₀ := {j : ι // u j ≠ 0}; let z : ι₀ → ℂ := fun j ↦ (u j.1 : ℂ)
  have hsum_sub := summable_re_div_one_add_norm_sq_of_isBoundedHolomorphicOn
    (isBoundedHolomorphicOn_oneSidedLaplace_openRightHalfPlane hf)
    ⟨(s₀ : ℂ), by simpa [Complex.mem_openRightHalfPlane_iff] using hs₀_pos, hs₀_ne⟩
    (fun j₁ j₂ h12 ↦ Subtype.ext (hu_inj j₁.2 j₂.2 (by simpa [z] using congrArg Complex.re h12)))
    (fun j ↦ by
      rw [Complex.mem_openRightHalfPlane_iff]; exact lt_of_le_of_ne (hu_nn j.1) (Ne.symm j.2))
    (fun j ↦ hf0 (u j.1) ⟨j.1, rfl⟩)
  change Summable (fun j : ι₀ ↦ (z j).re / (1 + ‖z j‖ ^ 2)) at hsum_sub
  have hsub_eq : (fun j : ι₀ ↦ u j.1 / (1 + u j.1 ^ 2)) =
      fun j : ι₀ ↦ (z j).re / (1 + ‖z j‖ ^ 2) := funext fun j ↦ by simp [z]
  rw [← hsub_eq] at hsum_sub
  have hind_eq : (fun j : ι ↦ u j / (1 + u j ^ 2)) =
      {j : ι | u j ≠ 0}.indicator (fun j : ι ↦ u j / (1 + u j ^ 2)) := by
    ext j; by_cases hj : u j = 0 <;> simp [hj]
  exact hdiv (by rw [hind_eq]
                 exact (summable_subtype_iff_indicator (s := {j : ι | u j ≠ 0})).mp hsum_sub)

/-- **Sharp Pólya--Szegő Laplace Uniqueness Criterion away from $0$**:
If $u : \iota \to [0, \infty)$ is injective on $\{j \mid u_j \ne 0\}$, its nonzero values stay
bounded away from $0$ (`∃ r₀ > 0, ∀ j, u j = 0 ∨ r₀ ≤ u j`), and
$\sum_{u_j \ne 0} \frac{1}{u_j} = \infty$, then $\mathrm{range}(u)$ is a Laplace uniqueness
set. -/
theorem isLaplaceUniquenessSet_of_not_summable_inv_of_le {ι : Type*} {u : ι → ℝ}
    (hu_nn : ∀ j : ι, 0 ≤ u j) (hu_inj : Set.InjOn u {j : ι | u j ≠ 0})
    {r₀ : ℝ} (hr₀ : 0 < r₀) (haway : ∀ j : ι, u j = 0 ∨ r₀ ≤ u j)
    (hdiv : ¬ Summable (fun j : ι ↦ if u j = 0 then 0 else 1 / u j)) :
    IsLaplaceUniquenessSet (Set.range u) := by
  refine isLaplaceUniquenessSet_of_not_summable_div_one_add_sq hu_nn hu_inj fun hsum ↦ hdiv ?_
  refine Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> simp [hu_nn j])
    (fun j ↦ ?_) (hsum.mul_left (1 + 1 / r₀ ^ 2))
  rcases haway j with hj | hj
  · simp [hj]
  · have hu_pos : 0 < u j := hr₀.trans_le hj
    simp only [hu_pos.ne', ↓reduceIte]
    have h1_le : 1 ≤ u j ^ 2 / r₀ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr₀), one_mul]; exact pow_le_pow_left₀ hr₀.le hj 2
    have hden_le : 1 + u j ^ 2 ≤ (1 + 1 / r₀ ^ 2) * u j ^ 2 := by
      calc 1 + u j ^ 2 ≤ u j ^ 2 / r₀ ^ 2 + u j ^ 2 := add_le_add h1_le le_rfl
        _ = (1 + 1 / r₀ ^ 2) * u j ^ 2 := by ring
    calc 1 / u j = u j / u j ^ 2 := by field_simp [hu_pos.ne']
      _ = (1 + 1 / r₀ ^ 2) * (u j / ((1 + 1 / r₀ ^ 2) * u j ^ 2)) := by
          field_simp [show (1 + 1 / r₀ ^ 2) ≠ 0 by positivity]
      _ ≤ (1 + 1 / r₀ ^ 2) * (u j / (1 + u j ^ 2)) := by gcongr

/-- Set-level corollary of `isLaplaceUniquenessSet_of_not_summable_div_one_add_sq`:
any subset $U \subseteq [0, \infty)$ with $\sum_{u \in U} \frac{u}{1 + u^2} = \infty$ is a
Laplace uniqueness set. -/
theorem isLaplaceUniquenessSet_of_not_summable_on_set {U : Set ℝ} (hU : U ⊆ Ici (0 : ℝ))
    (hdiv : ¬ Summable (fun u : U ↦ (u : ℝ) / (1 + (u : ℝ) ^ 2))) :
    IsLaplaceUniquenessSet U := by
  have h := isLaplaceUniquenessSet_of_not_summable_div_one_add_sq
    (u := (Subtype.val : U → ℝ)) (fun u ↦ hU u.2) Subtype.val_injective.injOn hdiv
  simpa [Subtype.range_coe] using h

/-- Active positive witness for `isLaplaceUniquenessSet_of_not_summable_inv_of_le` and
`isLaplaceUniquenessSet_of_not_summable_div_one_add_sq`: the positive integers
$\{(n : \mathbb{R}) + 1 \mid n \in \mathbb{N}\}$ form a Laplace uniqueness set. -/
theorem isLaplaceUniquenessSet_range_nat_add_one :
    IsLaplaceUniquenessSet (Set.range fun n : ℕ ↦ (n : ℝ) + 1) := by
  refine isLaplaceUniquenessSet_of_not_summable_inv_of_le
    (u := fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ by positivity)
    (fun m _ n _ h ↦ Nat.cast_injective (by linarith : (m : ℝ) = n)) one_pos
    (fun n ↦ Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n])) ?_
  have hndiv : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    intro hsum
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℕ))⁻¹) := by
      rw [← summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℕ))⁻¹) 1]
      exact hsum.congr fun n ↦ by push_cast; simp [one_div]
    rw [Real.summable_nat_pow_inv] at h1; norm_num at h1
  refine fun hsum ↦ hndiv (hsum.congr fun n ↦ ?_)
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [hne]

end LaplacePolyaErratumAndRepair

end Papers.arxiv_2308_05722
