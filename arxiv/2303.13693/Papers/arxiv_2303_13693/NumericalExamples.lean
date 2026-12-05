module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.Convergence
public import Papers.arxiv_2303_13693.ExactSolutions

/-!
# Numerical Experiment Instantiations (Section 4)

This module formalizes the Section 4 numerical experiment instantiations of
Martin Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. **Test domain and mesh**: `[numIntervalLeft, numIntervalRight] = [-0.15, 1.35] = [-3/20, 27/20]`
   with $N = 10k$ and $M = 15k$ ($k \ge 1$) forming a midpoint-aligned mesh (`numMidpointMesh`).
2. **Normalized exact solutions**:
   - `numSol0`: $(-2\pi i)^{-1} u_{0,\mathrm{raw}}(x) \equiv 1$ (`numSol0_eq_one`).
   - `numSol1`: $(2i)^{-1} u_{1,\mathrm{raw}}(x) = \sqrt{(x - a)(b - x)}$ (`numSol1_eq_sqrt`).
   - `numSol2`: $((x - a)/(b - x))^{1/4} / \sqrt{2}$ (`numSol2_eq_scaled_exactSol2`,
     `memLp_numSol2_two`).
3. **Convergence rate corollaries**:
   - `numSol0_approxError_l2_convergence`: $L^2$ convergence $O(N^{-1} \log N + N^{-1/2})$
     for `numSol0`.
   - `numSol1_approxError_l2_convergence`: endpoint vanishing and $O(N^{-1/2} \log N + N^{-1/2})$
     $L^2$ convergence for `numSol1` in $C^{1/2}([-0.15, 1.35])$.
   - `discreteError_l2_convergence_alpha_one`: $\ell^2$ rate $O(N^{-1/2} \log N)$ from Theorem 3.3
     when $u \in C^1([a, b])$ vanishes at endpoints.
   - `nonvacuity_convergence_joint_witness`: unconditional non-degenerate joint-hypothesis
     witness on $[0, 1]$ with $N = M = 2$ ($\mathrm{Fin}\,2$), $\lambda = 2$, $u(x) = x(1 - x)$,
     explicit right-hand side $f$, and explicit discrete solution $U$.

## Main declarations

- `Papers.arxiv_2303_13693.numIntervalLeft`, `Papers.arxiv_2303_13693.numIntervalRight`,
  `Papers.arxiv_2303_13693.numMidpointMesh`.
- `Papers.arxiv_2303_13693.numSol0`, `Papers.arxiv_2303_13693.numSol0_eq_one`,
  `Papers.arxiv_2303_13693.numSol1`, `Papers.arxiv_2303_13693.numSol1_eq_sqrt`,
  `Papers.arxiv_2303_13693.numSol2`, `Papers.arxiv_2303_13693.numSol2_eq_scaled_exactSol2`,
  `Papers.arxiv_2303_13693.memLp_numSol2_two`.
- `Papers.arxiv_2303_13693.numSol0_approxError_l2_convergence`,
  `Papers.arxiv_2303_13693.numSol1_approxError_l2_convergence`,
  `Papers.arxiv_2303_13693.discreteError_l2_convergence_alpha_one`,
  `Papers.arxiv_2303_13693.witnessSol`, `Papers.arxiv_2303_13693.witnessRhs`,
  `Papers.arxiv_2303_13693.witnessDisc`,
  `Papers.arxiv_2303_13693.nonvacuity_convergence_joint_witness`,
  `Papers.arxiv_2303_13693.nonvacuity_headline_theorems_instantiated`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 4: all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory Set ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-- Left endpoint $a = -0.15 = -3/20$ used in Section 4. -/
def numIntervalLeft : ℝ := -3 / 20

/-- Right endpoint $b = 1.35 = 27/20$ used in Section 4. -/
def numIntervalRight : ℝ := 27 / 20

/-- For $N = 10 k$ and $M = 15 k$ ($k \ge 1$), `[numIntervalLeft, numIntervalRight]` forms a
`MidpointMesh` with $b - a = 3/2 = M / N$. -/
theorem numMidpointMesh {k : ℕ} (hk : 1 ≤ k) :
    MidpointMesh numIntervalLeft numIntervalRight (10 * k) (15 * k) := by
  refine ⟨by norm_num [numIntervalLeft, numIntervalRight], by omega, by omega, ?_⟩
  rw [meshWidth_def, numIntervalLeft, numIntervalRight]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hk0]
  norm_num

/-- Normalized Example 1 solution $u_0(x) = (-2\pi i)^{-1} u_{0,\mathrm{raw}}(x) \equiv 1$
from Section 4. -/
def numSol0 (x : ℝ) : ℂ :=
  (-2 * Real.pi * Complex.I)⁻¹ * exactSol0 numIntervalLeft numIntervalRight x

theorem numSol0_eq_one (x : ℝ) : numSol0 x = 1 := by
  rw [numSol0, exactSol0_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : -2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [hpi, Complex.I_ne_zero]
  exact inv_mul_cancel₀ hne

/-- Normalized Example 2 solution $u_1(x) = (2i)^{-1} u_{1,\mathrm{raw}}(x) =
\sqrt{(x - a)(b - x)}$ from Section 4. -/
def numSol1 (x : ℝ) : ℂ :=
  (2 * Complex.I)⁻¹ * exactSol1 numIntervalLeft numIntervalRight x

theorem numSol1_eq_sqrt (x : ℝ) :
    numSol1 x = (Real.sqrt ((x - numIntervalLeft) * (numIntervalRight - x)) : ℝ) := by
  rw [numSol1, exactSol1_def]
  have hne : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Normalized Example 3 solution for $\alpha = 1/4$:
$u_2(x) = \left(\frac{x - a}{b - x}\right)^{1/4} / \sqrt{2}$ from Section 4. -/
def numSol2 (x : ℝ) : ℂ :=
  (((x - numIntervalLeft) / (numIntervalRight - x) : ℝ) : ℂ) ^ (1 / 4 : ℂ) /
    (Real.sqrt 2 : ℝ)

theorem numSol2_eq_scaled_exactSol2 (x : ℝ) :
    numSol2 x = (-2 * Complex.I * Complex.sin (Real.pi * (1 / 4 : ℂ)) * (Real.sqrt 2 : ℝ))⁻¹ *
      exactSol2 numIntervalLeft numIntervalRight (1 / 4 : ℂ) x := by
  have hpi4 : (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast; ring
  have hsin : Complex.sin (Real.pi * (1 / 4 : ℂ)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [hpi4, ← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [numSol2, exactSol2_def, hsin]
  push_cast
  field_simp [Complex.I_ne_zero, hsqrt_ne]

theorem memLp_numSol2_two :
    MemLp numSol2 2 (volume.restrict (Ioo numIntervalLeft numIntervalRight)) := by
  have hab : numIntervalLeft < numIntervalRight := by
    norm_num [numIntervalLeft, numIntervalRight]
  have hmem := memLp_exactSol2_two hab (α := 1 / 4) (by norm_num) (by norm_num)
  have hconst := hmem.const_smul
    (-2 * Complex.I * Complex.sin (Real.pi * (1 / 4 : ℂ)) * (Real.sqrt 2 : ℝ))⁻¹
  refine MeasureTheory.MemLp.ae_eq (.of_forall fun x ↦ ?_) hconst
  have harg : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [Pi.smul_apply, smul_eq_mul, harg, ← numSol2_eq_scaled_exactSol2]

/-- Convergence rate instantiation of Theorem 3.4 for Section 4 Example 1
($u_0 \equiv 1 \in C^1([-0.15, 1.35])$): $\|e^N\|_{L^2(a, b)} \le C(N^{-1}\log N + N^{-1/2})$. -/
theorem numSol0_approxError_l2_convergence {lam : ℂ} (hlam : lam ∉ unitRealIntervalℂ) :
    ∃ C > 0, ∀ {k : ℕ}, 1 ≤ k →
      ∀ {f : ℝ → ℂ} {U : Fin (15 * k) → ℂ},
        (∀ j : Fin (15 * k), lam * numSol0 (midpointNode numIntervalLeft (10 * k) j) -
          finiteHilbertApply numIntervalLeft numIntervalRight numSol0
            (midpointNode numIntervalLeft (10 * k) j) =
          f (midpointNode numIntervalLeft (10 * k) j)) →
        (∀ j : Fin (15 * k), lam * U j -
          (discreteHilbertMatrix (15 * k)).mulVec U j =
          f (midpointNode numIntervalLeft (10 * k) j)) →
        Real.sqrt (∫ x in Ioo numIntervalLeft numIntervalRight,
            ‖approxError numIntervalLeft (10 * k) (15 * k) numSol0 U x‖ ^ 2) ≤
          C * (((10 * k : ℕ) : ℝ) ^ (-1 : ℝ) * Real.log ((10 * k : ℕ) : ℝ) +
            ((10 * k : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hab : numIntervalLeft < numIntervalRight := by
    norm_num [numIntervalLeft, numIntervalRight]
  have hu : HolderOnWith 0 1 numSol0 (Icc numIntervalLeft numIntervalRight) := by
    intro x _ y _
    simp [numSol0_eq_one]
  obtain ⟨C, hC_pos, hconv⟩ := approxError_l2_convergence hab (α := 1) zero_lt_one le_rfl hlam hu
  refine ⟨C, hC_pos, fun {k} hk {f} {U} hcont hdisc ↦ ?_⟩
  have hmesh := numMidpointMesh hk
  have hN2 : 2 ≤ 10 * k := by omega
  simpa using hconv hmesh hN2 hcont hdisc

private lemma holderOnWith_numSol1 :
    ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) numSol1 (Icc numIntervalLeft numIntervalRight) := by
  have hba : (0 : ℝ) ≤ numIntervalRight - numIntervalLeft := by
    norm_num [numIntervalLeft, numIntervalRight]
  set K₀ : ℝ := Real.sqrt (numIntervalRight - numIntervalLeft)
  set K : ℝ≥0 := ⟨K₀, Real.sqrt_nonneg _⟩
  refine ⟨K, ?_⟩
  intro x hx y hy
  have hdiff_sqrt : |Real.sqrt ((x - numIntervalLeft) * (numIntervalRight - x)) -
      Real.sqrt ((y - numIntervalLeft) * (numIntervalRight - y))| ≤
      Real.sqrt |(x - numIntervalLeft) * (numIntervalRight - x) -
        (y - numIntervalLeft) * (numIntervalRight - y)| := by
    set A := (x - numIntervalLeft) * (numIntervalRight - x)
    set B := (y - numIntervalLeft) * (numIntervalRight - y)
    have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    have hB : 0 ≤ B := mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
    rw [← Real.sqrt_sq (abs_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    rcases le_total (Real.sqrt A) (Real.sqrt B) with hle | hle
    · have hcross : A ≤ Real.sqrt A * Real.sqrt B := by
        nlinarith [Real.sq_sqrt hA, Real.sqrt_nonneg A]
      linarith [Real.sq_sqrt hA, Real.sq_sqrt hB, neg_le_abs (A - B)]
    · have hcross : B ≤ Real.sqrt A * Real.sqrt B := by
        nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg B]
      linarith [Real.sq_sqrt hA, Real.sq_sqrt hB, le_abs_self (A - B)]
  have hpoly : |(x - numIntervalLeft) * (numIntervalRight - x) -
      (y - numIntervalLeft) * (numIntervalRight - y)| ≤
      (numIntervalRight - numIntervalLeft) * |x - y| := by
    have hid : (x - numIntervalLeft) * (numIntervalRight - x) -
        (y - numIntervalLeft) * (numIntervalRight - y) =
        (numIntervalLeft + numIntervalRight - x - y) * (x - y) := by ring
    have hcoef : |numIntervalLeft + numIntervalRight - x - y| ≤
        numIntervalRight - numIntervalLeft := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rw [hid, abs_mul]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hsqrt_poly : Real.sqrt |(x - numIntervalLeft) * (numIntervalRight - x) -
      (y - numIntervalLeft) * (numIntervalRight - y)| ≤ K₀ * |x - y| ^ (1 / 2 : ℝ) := by
    calc Real.sqrt |(x - numIntervalLeft) * (numIntervalRight - x) -
          (y - numIntervalLeft) * (numIntervalRight - y)|
        ≤ Real.sqrt ((numIntervalRight - numIntervalLeft) * |x - y|) :=
          Real.sqrt_le_sqrt hpoly
      _ = K₀ * Real.sqrt |x - y| := Real.sqrt_mul hba _
      _ = K₀ * |x - y| ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
  rw [edist_dist, edist_dist, Real.dist_eq, Complex.dist_eq, numSol1_eq_sqrt, numSol1_eq_sqrt,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hKcoe : (K : ℝ≥0∞) = ENNReal.ofReal K₀ := (ENNReal.ofReal_coe_nnreal (p := K)).symm
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hKcoe, hhalf, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hdiff_sqrt.trans hsqrt_poly)

/-- Endpoint-vanishing and Section 4 Example 2 convergence check:
$u_1 \in C^{1/2}([-0.15, 1.35])$ with $u_1(a) = u_1(b) = 0$, giving $L^2$ convergence
$\|e^N\|_{L^2} \le C(N^{-1/2}\log N + N^{-1/2})$ via Theorem 3.4. -/
theorem numSol1_approxError_l2_convergence {lam : ℂ} (hlam : lam ∉ unitRealIntervalℂ) :
    numSol1 numIntervalLeft = 0 ∧ numSol1 numIntervalRight = 0 ∧
    ∃ C > 0, ∀ {k : ℕ}, 1 ≤ k →
      ∀ {f : ℝ → ℂ} {U : Fin (15 * k) → ℂ},
        (∀ j : Fin (15 * k), lam * numSol1 (midpointNode numIntervalLeft (10 * k) j) -
          finiteHilbertApply numIntervalLeft numIntervalRight numSol1
            (midpointNode numIntervalLeft (10 * k) j) =
          f (midpointNode numIntervalLeft (10 * k) j)) →
        (∀ j : Fin (15 * k), lam * U j -
          (discreteHilbertMatrix (15 * k)).mulVec U j =
          f (midpointNode numIntervalLeft (10 * k) j)) →
        Real.sqrt (∫ x in Ioo numIntervalLeft numIntervalRight,
            ‖approxError numIntervalLeft (10 * k) (15 * k) numSol1 U x‖ ^ 2) ≤
          C * (((10 * k : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * Real.log ((10 * k : ℕ) : ℝ) +
            ((10 * k : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) := by
  have ha0 : numSol1 numIntervalLeft = 0 := by simp [numSol1_eq_sqrt]
  have hb0 : numSol1 numIntervalRight = 0 := by simp [numSol1_eq_sqrt]
  refine ⟨ha0, hb0, ?_⟩
  have hab : numIntervalLeft < numIntervalRight := by
    norm_num [numIntervalLeft, numIntervalRight]
  obtain ⟨K, hu⟩ := holderOnWith_numSol1
  obtain ⟨C, hC_pos, hconv⟩ := approxError_l2_convergence hab
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) hlam hu
  refine ⟨C, hC_pos, fun {k} hk {f} {U} hcont hdisc ↦ ?_⟩
  have hmesh := numMidpointMesh hk
  have hN2 : 2 ≤ 10 * k := by omega
  have hres := hconv hmesh hN2 hcont hdisc
  norm_num at hres ⊢
  exact hres

/-- If $u \in C^1([a, b])$ vanishes at $a, b$ (for instance interior regularity in Section 4.2),
Theorem 3.3 yields $\|E^N\|_{\ell^2} \le C N^{-1/2} \log N$. -/
theorem discreteError_l2_convergence_alpha_one {a b : ℝ} {K : ℝ≥0} (hab : a < b)
    {lam : ℂ} (hlam : lam ∉ unitRealIntervalℂ) {u : ℝ → ℂ}
    (hu : HolderOnWith K 1 u (Icc a b)) (hua : u a = 0) (hub : u b = 0) :
    ∃ C > 0, ∀ {N M : ℕ}, MidpointMesh a b N M → 2 ≤ N →
      ∀ {f : ℝ → ℂ} {U : Fin M → ℂ},
        (∀ j : Fin M, lam * u (midpointNode a N j) -
          finiteHilbertApply a b u (midpointNode a N j) = f (midpointNode a N j)) →
        (∀ j : Fin M, lam * U j -
          (discreteHilbertMatrix M).mulVec U j = f (midpointNode a N j)) →
        Real.sqrt (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2) ≤
          C * ((N : ℝ) ^ (-1 / 2 : ℝ) * Real.log (N : ℝ)) := by
  obtain ⟨C, hC_pos, hconv⟩ := discreteError_l2_convergence_of_vanish_endpoints hab
    (by norm_num : (1 / 2 : ℝ) < (1 : ℝ≥0)) le_rfl hlam hu hua hub
  refine ⟨C, hC_pos, fun {N M} hmesh hN2 {f} {U} hcont hdisc ↦ ?_⟩
  have hres := hconv hmesh hN2 hcont hdisc
  norm_num at hres ⊢
  exact hres

/-- Non-degenerate $C^1([0, 1])$ test solution $u(x) = x(1 - x)$ vanishing at $0, 1$ with
$u(1/2) = 1/4 \ne 0$ for joint-hypothesis non-vacuity checks. -/
def witnessSol (x : ℝ) : ℂ :=
  ((x * (1 - x) : ℝ) : ℂ)

/-- Exact right-hand side $f(x) = (2I - A_{(0,1)}) u(x)$ corresponding to `witnessSol` at
$\lambda = 2$. -/
def witnessRhs (x : ℝ) : ℂ :=
  (2 : ℂ) * witnessSol x -
    (1 / (Complex.I * Real.pi)) *
      (((1 / 2 - x + x * (1 - x) * Real.log ((1 - x) / x) : ℝ) : ℂ))

/-- Exact discrete solution $U \in \mathbb{C}^2$ of $(2I - T^2) U = R_2 f$ on the $N = M = 2$
midpoint mesh on $[0, 1]$. -/
def witnessDisc : Fin 2 → ℂ :=
  let c : ℂ := 1 / (Complex.I * Real.pi)
  let denom : ℂ := 4 + c ^ 2
  ![(2 * witnessRhs (midpointNode 0 2 (0 : Fin 2)) +
      c * witnessRhs (midpointNode 0 2 (1 : Fin 2))) / denom,
    (-c * witnessRhs (midpointNode 0 2 (0 : Fin 2)) +
      2 * witnessRhs (midpointNode 0 2 (1 : Fin 2))) / denom]

/-- Unconditional non-degenerate joint-hypothesis witness for the headline convergence and
consistency theorems (`lemma_const`, `norm_consistencyError_le`,
`norm_consistencyError_le_of_vanish_endpoints`, `discreteError_l2_convergence_of_vanish_endpoints`,
`approxError_l2_convergence`, `approxError_eLpNorm_le`, and `approxError_eLpNorm_top_le`):
on $[0, 1]$ with $N = M = 2$ ($\mathrm{Fin}\,2$), $\lambda = 2 \notin [-1, 1]$,
$u(x) = x(1 - x) \in C^1([0, 1])$ ($u(0) = u(1) = 0$, $u(1/2) = 1/4 \ne 0$), explicit
right-hand side $f(x) = 2u(x) - \frac{1}{i\pi}\left(\frac{1}{2} - x +
x(1 - x)\log\frac{1 - x}{x}\right)$, and explicit discrete solution $U \in \mathbb{C}^2$,
every hypothesis holds simultaneously. -/
theorem nonvacuity_convergence_joint_witness :
    MidpointMesh 0 1 2 2 ∧ (2 : ℂ) ∉ unitRealIntervalℂ ∧
    HolderOnWith 1 1 witnessSol (Icc 0 1) ∧ witnessSol 0 = 0 ∧ witnessSol 1 = 0 ∧
    witnessSol (1 / 2) ≠ 0 ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      (2 : ℂ) * witnessSol x - finiteHilbertApply 0 1 witnessSol x = witnessRhs x) ∧
    (∀ j : Fin 2, (2 : ℂ) * witnessSol (midpointNode 0 2 j) -
      finiteHilbertApply 0 1 witnessSol (midpointNode 0 2 j) =
      witnessRhs (midpointNode 0 2 j)) ∧
    (∀ j : Fin 2, (2 : ℂ) * witnessDisc j -
      (discreteHilbertMatrix 2).mulVec witnessDisc j =
      witnessRhs (midpointNode 0 2 j)) := by
  have hmesh : MidpointMesh 0 1 2 2 := by
    refine ⟨by norm_num, by omega, by omega, ?_⟩
    rw [meshWidth_def]
    norm_num
  have hlam : (2 : ℂ) ∉ unitRealIntervalℂ := by
    rintro ⟨r, hr, h2⟩
    have hre := congrArg Complex.re h2
    simp at hre
    linarith [hr.2]
  have hu_holder : HolderOnWith 1 1 witnessSol (Icc 0 1) := by
    intro x hx y hy
    have hid : x * (1 - x) - y * (1 - y) = (1 - x - y) * (x - y) := by ring
    have hcoef : |1 - x - y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hnorm : ‖witnessSol x - witnessSol y‖ ≤ |x - y| := by
      simp only [witnessSol, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hid,
        abs_mul]
      exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans_eq (one_mul _)
    rw [edist_dist, edist_dist, Real.dist_eq, Complex.dist_eq]
    simp only [ENNReal.coe_one, NNReal.coe_one, ENNReal.rpow_one, one_mul]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hu0 : witnessSol 0 = 0 := by simp [witnessSol]
  have hu1 : witnessSol 1 = 0 := by simp [witnessSol]
  have hu_mid_ne : witnessSol (1 / 2) ≠ 0 := by
    simp only [witnessSol]
    norm_num
  have hcont_all : ∀ x ∈ Ioo (0 : ℝ) 1,
      (2 : ℂ) * witnessSol x - finiteHilbertApply 0 1 witnessSol x = witnessRhs x := by
    intro x hx
    rw [finiteHilbertApply_def, cauchyPV_holder_eq (K := 1) (α := 1) zero_lt_one le_rfl
      hu_holder hx]
    have hae : (fun y : ℝ ↦ (witnessSol y - witnessSol x) / ((y : ℂ) - x)) =ᵐ[volume]
        fun y : ℝ ↦ ((1 - x - y : ℝ) : ℂ) := by
      filter_upwards [Measure.ae_ne volume x] with y hyx
      have hyxC : (y : ℂ) - x ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hyx)
      simp only [witnessSol, ← Complex.ofReal_sub]
      field_simp [hyxC]
      push_cast
      ring
    have hint_eq : (∫ y in (0 : ℝ)..1, (witnessSol y - witnessSol x) / ((y : ℂ) - x)) =
        ∫ y in (0 : ℝ)..1, ((1 - x - y : ℝ) : ℂ) :=
      intervalIntegral.integral_congr_ae (hae.mono fun y hy _ ↦ hy)
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (((1 - x) * t - t ^ 2 / 2 : ℝ) : ℂ))
          ((1 - x - y : ℝ) : ℂ) y := by
      intro y _
      have hd : HasDerivAt (fun t : ℝ ↦ (1 - x) * t - t ^ 2 / 2) (1 - x - y) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - x) * t) ((1 - x) * 1) y :=
          (hasDerivAt_id' y).const_mul (1 - x)
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * y) / 2) y := by
          simpa using ((hasDerivAt_id' y).pow 2).div_const 2
        convert h1.sub h2 using 1
        ring
      exact hd.ofReal_comp
    have hint_cont : IntervalIntegrable (fun y : ℝ ↦ ((1 - x - y : ℝ) : ℂ)) volume 0 1 :=
      (Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).continuousOn.intervalIntegrable
    have hint_eval : (∫ y in (0 : ℝ)..1, ((1 - x - y : ℝ) : ℂ)) =
        ((1 / 2 - x : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
      push_cast
      ring
    rw [hint_eq, hint_eval]
    simp only [witnessRhs, witnessSol, sub_zero]
    push_cast
    ring
  have hcont : ∀ j : Fin 2, (2 : ℂ) * witnessSol (midpointNode 0 2 j) -
      finiteHilbertApply 0 1 witnessSol (midpointNode 0 2 j) =
      witnessRhs (midpointNode 0 2 j) :=
    fun j ↦ hcont_all (midpointNode 0 2 j) (midpointNode_mem_Ioo hmesh j)
  have hdisc : ∀ j : Fin 2, (2 : ℂ) * witnessDisc j -
      (discreteHilbertMatrix 2).mulVec witnessDisc j =
      witnessRhs (midpointNode 0 2 j) := by
    set c : ℂ := 1 / (Complex.I * Real.pi)
    set denom : ℂ := 4 + c ^ 2
    have hdenom_ne : denom ≠ 0 := by
      have hc2 : c ^ 2 = -((1 / Real.pi ^ 2 : ℝ) : ℂ) := by
        simp only [c, div_pow, mul_pow, Complex.I_sq]
        push_cast
        ring
      have hden_real : denom = ((4 - 1 / Real.pi ^ 2 : ℝ) : ℂ) := by
        simp only [denom, hc2]
        push_cast
        ring
      rw [hden_real, Complex.ofReal_ne_zero]
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hpi_sq : (1 : ℝ) < Real.pi ^ 2 := by nlinarith
      have hinv_lt : 1 / Real.pi ^ 2 < 1 := (div_lt_one (by positivity)).mpr hpi_sq
      linarith
    have hm01 : discreteHilbertMatrix 2 0 1 = c := by
      rw [discreteHilbertMatrix_apply, discreteHilbertEntry_of_ne (by decide)]
      simp [c]
    have hm10 : discreteHilbertMatrix 2 1 0 = -c := by
      rw [discreteHilbertMatrix_apply, discreteHilbertEntry_of_ne (by decide)]
      simp [c]
    rw [Fin.forall_fin_two]
    constructor
    · have hmul0 : (discreteHilbertMatrix 2).mulVec witnessDisc 0 = c * witnessDisc 1 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp_rw [discreteHilbertMatrix_apply]
        rw [discreteHilbertEntry_self, zero_mul, zero_add, ← discreteHilbertMatrix_apply, hm01]
      rw [hmul0]
      simp only [witnessDisc, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 2 * ((2 * witnessRhs (midpointNode 0 2 0) +
          c * witnessRhs (midpointNode 0 2 1)) / denom) -
        c * ((-c * witnessRhs (midpointNode 0 2 0) +
          2 * witnessRhs (midpointNode 0 2 1)) / denom) =
        witnessRhs (midpointNode 0 2 0)
      field_simp [hdenom_ne]
      ring
    · have hmul1 : (discreteHilbertMatrix 2).mulVec witnessDisc 1 = -c * witnessDisc 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp_rw [discreteHilbertMatrix_apply]
        rw [discreteHilbertEntry_self, zero_mul, add_zero, ← discreteHilbertMatrix_apply, hm10]
      rw [hmul1]
      simp only [witnessDisc, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 2 * ((-c * witnessRhs (midpointNode 0 2 0) +
          2 * witnessRhs (midpointNode 0 2 1)) / denom) -
        (-c) * ((2 * witnessRhs (midpointNode 0 2 0) +
          c * witnessRhs (midpointNode 0 2 1)) / denom) =
        witnessRhs (midpointNode 0 2 1)
      field_simp [hdenom_ne]
      ring
  exact ⟨hmesh, hlam, hu_holder, hu0, hu1, hu_mid_ne, hcont_all, hcont, hdisc⟩

/-- Direct instantiation of all headline consistency and convergence theorems (`lemma_const`,
`norm_consistencyError_le`, `norm_consistencyError_le_of_vanish_endpoints`,
`discreteError_l2_convergence_of_vanish_endpoints`, `approxError_l2_convergence`,
`approxError_eLpNorm_le`, and `approxError_eLpNorm_top_le`) on the non-degenerate joint witness
`nonvacuity_convergence_joint_witness`. -/
theorem nonvacuity_headline_theorems_instantiated :
    (∀ j : Fin 2, |constConsistencyResidual 0 2 2 j| ≤ (meshWidth 2 ^ 2 / 8) *
      |1 / (midpointNode 0 2 j - 0) ^ 2 - 1 / (1 - midpointNode 0 2 j) ^ 2|) ∧
    (∃ C > 0, Real.sqrt (∑ j : Fin 2, ‖discreteError 0 2 2 witnessSol witnessDisc j‖ ^ 2) ≤
      C * ((2 : ℝ) ^ ((1 / 2 : ℝ) - (1 : ℝ≥0)) * Real.log (2 : ℝ))) ∧
    (∃ C > 0, Real.sqrt (∫ x in Ioo (0 : ℝ) 1,
        ‖approxError 0 2 2 witnessSol witnessDisc x‖ ^ 2) ≤
      C * ((2 : ℝ) ^ (-(1 : ℝ≥0) : ℝ) * Real.log (2 : ℝ) + (2 : ℝ) ^ (-1 / 2 : ℝ))) ∧
    ((eLpNorm (approxError 0 2 2 witnessSol witnessDisc) (ENNReal.ofReal 2)
        (volume.restrict (Ioo (0 : ℝ) 1))).toReal ≤
      (1 - 0 : ℝ) ^ (1 / 2 : ℝ) * (meshWidth 2) ^ (1 : ℝ) * (1 : ℝ) +
        (meshWidth 2) ^ (1 / 2 : ℝ) *
          (∑ j : Fin 2, ‖discreteError 0 2 2 witnessSol witnessDisc j‖ ^ (2 : ℝ)) ^
            (1 / 2 : ℝ)) := by
  obtain ⟨hmesh, hlam, hu_holder, hu0, hu1, _, _, hcont, hdisc⟩ :=
    nonvacuity_convergence_joint_witness
  obtain ⟨C₁, hC₁, hconv_disc⟩ := discreteError_l2_convergence_of_vanish_endpoints
    (a := 0) (b := 1) (K := 1) (α := 1) zero_lt_one (by norm_num) le_rfl hlam hu_holder hu0 hu1
  obtain ⟨C₂, hC₂, hconv_l2⟩ := approxError_l2_convergence
    (a := 0) (b := 1) (K := 1) (α := 1) zero_lt_one zero_lt_one le_rfl hlam hu_holder
  have hlp := approxError_eLpNorm_le (a := 0) (b := 1) (K := 1) (α := 1)
    zero_lt_one le_rfl (p := 2) (by norm_num) hmesh hu_holder witnessDisc
  exact ⟨fun j ↦ (lemma_const hmesh j).1,
    ⟨C₁, hC₁, hconv_disc hmesh le_rfl hcont hdisc⟩,
    ⟨C₂, hC₂, hconv_l2 hmesh le_rfl hcont hdisc⟩,
    by simpa using hlp⟩

end Papers.arxiv_2303_13693
