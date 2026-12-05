/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2312_03482.AutomorphismNecessity

import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Zorboska's Fixed-Point Theorem for Compact Composition Operators

This module formalizes Zorboska's fixed-point theorem from Section 6 (answering Problem 5 in
Zorboska's thesis) of Pascal Lefèvre, Daniel Li, Hervé Queffélec, and Luis Rodríguez-Piazza,
*Characterization of weighted Hardy spaces on which all composition operators are bounded*
(`arXiv:2312.03482`): if $H^2(\beta)$ (`Complex.WeightedHardySpace β`) is disc-automorphism
invariant and $\varphi$ is a holomorphic disc self-map inducing a compact composition operator
$C_\varphi$ on $H^2(\beta)$, then $\varphi$ is not an elliptic automorphism and its Denjoy–Wolff
point lies in $\mathbb{D}$ (`Metric.ball (0 : ℂ) 1`); in particular $\varphi$ has a unique fixed
point $w \in \mathbb{D}$ with $|\varphi'(w)| < 1$ and $\varphi^{[n]} \to w$ locally uniformly on
$\mathbb{D}$.

Rather than splitting on $\sum \beta_n^{-1} < \infty$ via Shapiro's external uniform-algebra
theorem, the proof is unified under standard Lean axioms via the minimal divergent derivative-kernel
order $k_0 = \min \{ k \in \mathbb{N} \mid
  \sum_{n=0}^\infty \big(\frac{(n+k)!}{n!}\big)^2 \beta_{n+k}^{-1} = \infty \}$
(existing by polynomial growth of slowly oscillating weights):

1. All lower-order derivative kernels $K_z^{(j)}$ and symbol derivatives $\varphi^{(j)}$ ($j < k_0$)
   are uniformly bounded on $\mathbb{D}$, while $\|K_z^{(k_0)}\| \to \infty$ and normalized kernels
   $K_z^{(k_0)} / \|K_z^{(k_0)}\|$ converge weakly to $0$ as $|z| \to 1^-$.
2. A subalgebra higher chain rule gives
   $(f \circ \varphi)^{(k_0)}(z) = (\varphi'(z))^{k_0} f^{(k_0)}(\varphi(z)) + \cdots$,
   yielding $C_\varphi^* (K_z^{(k_0)} / \|K_z^{(k_0)}\|)$ and forcing
   $|\varphi'(z)|^{k_0} \|K_{\varphi(z)}^{(k_0)}\| / \|K_z^{(k_0)}\| \to 0$ as $|z| \to 1^-$
   via a Hilbert weak-to-norm compactness lemma.
3. Elliptic automorphisms are excluded by factoring $\varphi = T_{\varphi(0)} \circ R_u$ and
   inverting $C_\varphi$ via `WeightedHardySpace.discAutCompositionEquiv` and `rotationIso`,
   contradicting compactness on the infinite-dimensional Hilbert space $H^2(\beta)$.
4. Boundary Denjoy–Wolff points $\omega \in \partial \mathbb{D}$ are excluded via radial limits of
   $\varphi'$ and $(\omega - \varphi(r \omega))/(\omega - r \omega)$ from `Complex.denjoy_wolff`
   and `Complex.HasAngularDerivAt.eq_mul_lowerDilationLim`, combined with the slow-oscillation
   ratio bound on the shifted weight $\beta'_{k_0}(n) = \beta_{n+k_0} / ((n+k_0)! / n!)^2$.

## Main declarations

- `not_isEllipticAut_of_isCompactOperator_compositionCLM`: a compact composition
  operator on a slowly oscillating weighted Hardy space cannot have an elliptic automorphism symbol.
- `zorboska_denjoyWolff_mem_ball_of_isSlowlyOscillating`: slowly oscillating
  form of Zorboska's fixed-point theorem.
- `zorboska_denjoyWolff_mem_ball`: single-automorphism form of Zorboska's
  fixed-point theorem.
- `zorboska_denjoyWolff_mem_ball_of_forall`: all-automorphisms form of Zorboska's
  fixed-point theorem.
- `exists_fixedPt_mem_ball_of_isCompactOperator`,
  `exists_fixedPt_mem_ball_of_isCompactOperator_of_forall`: existence of an interior
  fixed point in `Metric.ball (0 : ℂ) 1`.
- `half_map_isCompactOperator_hardyWeight`,
  `zorboska_hardyWeight_half_witness`: positive witness on `hardyWeight` with
  $\varphi(z) = z / 2$.
- `not_isCompactOperator_compositionCLM_hardyWeight_id`,
  `hardyWeight_id_sharpness_witness`: negative/sharpness witness on `hardyWeight`
  with $\varphi = \mathrm{id}$.

## Source correspondence

All anchors refer to `main.tex`:

- Section 6 (Zorboska's fixed-point theorem, lines 2344–2387):
  `not_isEllipticAut_of_isCompactOperator_compositionCLM`,
  `zorboska_denjoyWolff_mem_ball_of_isSlowlyOscillating`,
  `zorboska_denjoyWolff_mem_ball`,
  `zorboska_denjoyWolff_mem_ball_of_forall`,
  `exists_fixedPt_mem_ball_of_isCompactOperator`,
  `exists_fixedPt_mem_ball_of_isCompactOperator_of_forall`.

## Formalization Notes

- Zorboska's fixed-point theorem in `main.tex` holds for all
  holomorphic disc self-maps `Complex.IsDiscSelfMap φ` (without the paper's global §1 nonconstancy
  restriction on symbols) and is proved here under standard Lean axioms via the minimal divergent
  derivative-kernel order $k_0$ and `Complex.denjoy_wolff`, without citing Shapiro's theorem in the
  $\sum \beta_n^{-1} < \infty$ case.
- Note that the paper's proof omits explicitly excluding elliptic automorphisms before invoking the
  Denjoy–Wolff theorem; here `not_isEllipticAut_of_isCompactOperator_compositionCLM` supplies that
  step explicitly from compactness on the infinite-dimensional space `WeightedHardySpace β`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace InnerProduct lp

namespace Papers.arxiv_2312_03482

/-! ### Section 1: Minimal Divergent Derivative-Kernel Order -/

private lemma descFactorial_ge_pow_add_one (n m : ℕ) :
    (n + 1) ^ m ≤ (n + m).descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (n + 1) ^ (m + 1) = (n + 1) * (n + 1) ^ m := pow_succ' (n + 1) m
      _ ≤ (n + m + 1) * (n + m).descFactorial m := Nat.mul_le_mul (by omega) ih
      _ = (n + (m + 1)).descFactorial (m + 1) := by
        rw [show n + (m + 1) = (n + m) + 1 by omega, Nat.succ_descFactorial_succ]

private lemma not_summable_descFactorial_sq_div_of_hasPolynomialGrowth
    {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) (hpg : HasPolynomialGrowth β) :
    ∃ m : ℕ, ¬ Summable (fun n : ℕ ↦ ((n + m).descFactorial m : ℝ) ^ 2 / β (n + m)) := by
  obtain ⟨m, hm1, C, hC, hle⟩ := hasPolynomialGrowth_iff_exists_even_nat_pow.mp hpg
  refine ⟨m, fun hsum ↦ ?_⟩
  have hc0 : 0 < (C * (2 : ℝ) ^ (2 * m))⁻¹ := by positivity
  obtain ⟨n, hnm, hlt⟩ :=
    ((eventually_ge_atTop m).and (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hc0))).exists
  have hβ_le : β (n + m) ≤ C * ((n + m : ℕ) : ℝ) ^ (2 * m) := hle (n + m) (by omega)
  have hpow_le :
      ((n + m : ℕ) : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * ((n + 1 : ℕ) : ℝ) ^ (2 * m) := by
    have hnat : ((n + m : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      have : n + m ≤ 2 * (n + 1) := by omega
      exact_mod_cast this
    calc
      ((n + m : ℕ) : ℝ) ^ (2 * m) ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ (2 * m) :=
        pow_le_pow_left₀ (by positivity) hnat (2 * m)
      _ = (2 : ℝ) ^ (2 * m) * ((n + 1 : ℕ) : ℝ) ^ (2 * m) := by rw [mul_pow]
  have hβ_le2 : β (n + m) ≤ C * (2 : ℝ) ^ (2 * m) * ((n + 1 : ℕ) : ℝ) ^ (2 * m) := by
    calc
      β (n + m) ≤ C * ((n + m : ℕ) : ℝ) ^ (2 * m) := hβ_le
      _ ≤ C * ((2 : ℝ) ^ (2 * m) * ((n + 1 : ℕ) : ℝ) ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = C * (2 : ℝ) ^ (2 * m) * ((n + 1 : ℕ) : ℝ) ^ (2 * m) := by ring
  have hdesc : ((n + 1 : ℕ) : ℝ) ^ (2 * m) ≤ ((n + m).descFactorial m : ℝ) ^ 2 := by
    have h1 : (((n + 1 : ℕ) : ℝ) ^ m) ≤ ((n + m).descFactorial m : ℝ) := by
      exact_mod_cast descFactorial_ge_pow_add_one n m
    calc
      ((n + 1 : ℕ) : ℝ) ^ (2 * m) = (((n + 1 : ℕ) : ℝ) ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm 2 m]
      _ ≤ ((n + m).descFactorial m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have hterm_ge : (C * (2 : ℝ) ^ (2 * m))⁻¹ ≤
      ((n + m).descFactorial m : ℝ) ^ 2 / β (n + m) := by
    rw [le_div_iff₀ (hpos (n + m))]
    calc
      (C * (2 : ℝ) ^ (2 * m))⁻¹ * β (n + m)
          ≤ (C * (2 : ℝ) ^ (2 * m))⁻¹ *
              (C * (2 : ℝ) ^ (2 * m) * ((n + 1 : ℕ) : ℝ) ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left hβ_le2 hc0.le
      _ = ((n + 1 : ℕ) : ℝ) ^ (2 * m) := by field_simp [hC.ne']
      _ ≤ ((n + m).descFactorial m : ℝ) ^ 2 := hdesc
  linarith

private lemma exists_min_not_summable_descFactorial_sq_div
    {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) (hSO : IsSlowlyOscillating β) :
    ∃ k₀ : ℕ,
      ¬ Summable (fun n : ℕ ↦ ((n + k₀).descFactorial k₀ : ℝ) ^ 2 / β (n + k₀)) ∧
        ∀ j < k₀, Summable (fun n : ℕ ↦ ((n + j).descFactorial j : ℝ) ^ 2 / β (n + j)) := by
  classical
  have hex :=
    not_summable_descFactorial_sq_div_of_hasPolynomialGrowth hpos (hSO.hasPolynomialGrowth hpos)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ not_not.mp (Nat.find_min hex hj)⟩

private lemma norm_derivReproducingKernel_pos (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ‖WeightedHardySpace.derivReproducingKernel β k hz‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hc := congrArg (fun f : WeightedHardySpace β ↦ f.coeff k) h0
  rw [WeightedHardySpace.coeff_derivReproducingKernel β k hz k] at hc
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
    WeightedHardySpace.coeff_zero] at hc
  have hnum : ((k.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hden : (β k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero k)
  exact div_ne_zero hnum hden hc

private lemma exists_norm_derivReproducingKernel_le_of_summable
    (β : ℕ → ℝ) [IsDiscWeight β] {j : ℕ}
    (hsum : Summable (fun n : ℕ ↦ ((n + j).descFactorial j : ℝ) ^ 2 / β (n + j))) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1),
      ‖WeightedHardySpace.derivReproducingKernel β j hz‖ ≤ S := by
  refine ⟨Real.sqrt (∑' n : ℕ, ((n + j).descFactorial j : ℝ) ^ 2 / β (n + j)),
    Real.sqrt_nonneg _, fun {z} hz ↦ ?_⟩
  rw [WeightedHardySpace.norm_derivReproducingKernel β j hz]
  refine Real.sqrt_le_sqrt ?_
  have hz_mem : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  refine (WeightedHardySpace.summable_descFactorial_sq_mul_pow_div β j hz_mem).tsum_le_tsum
    (fun n ↦ ?_) hsum
  have hpow : ‖z‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_mem.2.le
  have hnum : ((n + j).descFactorial j : ℝ) ^ 2 * ‖z‖ ^ (2 * n) ≤
      ((n + j).descFactorial j : ℝ) ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  exact div_le_div_of_nonneg_right hnum (IsDiscWeight.nonneg (n + j))

private lemma exists_norm_iteratedDeriv_le_of_summable
    (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hmap : MapsToWeightedHardy β φ) {j : ℕ}
    (hsum : Summable (fun n : ℕ ↦ ((n + j).descFactorial j : ℝ) ^ 2 / β (n + j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖iteratedDeriv j φ z‖ ≤ B := by
  obtain ⟨S, hS, hK_le⟩ := exists_norm_derivReproducingKernel_le_of_summable β hsum
  let g : WeightedHardySpace β :=
    WeightedHardySpace.compositionCLM β hφ hmap (WeightedHardySpace.monomial β 1)
  refine ⟨S * ‖g‖, mul_nonneg hS (norm_nonneg g), fun z hz ↦ ?_⟩
  have heq : Set.EqOn φ (g : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    dsimp [g]
    rw [WeightedHardySpace.compositionCLM_apply_of_mem β hφ hmap _ hw,
      WeightedHardySpace.monomial_apply_of_mem β 1 ((isDiscSelfMap_iff.mp hφ).2 hw), pow_one]
  rw [heq.iteratedDeriv_of_isOpen isOpen_ball j hz,
    ← WeightedHardySpace.inner_derivReproducingKernel_left β j hz g]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hK_le hz) (norm_nonneg g))

/-! ### Section 2: Derivative Subalgebra and Higher Chain Rule -/

private noncomputable def derivSubalg (φ : ℂ → ℂ) (M : ℕ) : Subalgebra ℂ (ℂ → ℂ) :=
  Algebra.adjoin ℂ {g : ℂ → ℂ | ∃ m ∈ Finset.Icc 1 M, g = fun z ↦ iteratedDeriv m φ z}

private lemma derivSubalg_mono {φ : ℂ → ℂ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    derivSubalg φ M₁ ≤ derivSubalg φ M₂ := by
  refine Algebra.adjoin_mono ?_
  rintro g ⟨m, hm, rfl⟩
  rw [Finset.mem_Icc] at hm
  exact ⟨m, Finset.mem_Icc.mpr ⟨hm.1, hm.2.trans hM⟩, rfl⟩

private lemma iteratedDeriv_mem_derivSubalg {φ : ℂ → ℂ} {m M : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    (fun z ↦ iteratedDeriv m φ z) ∈ derivSubalg φ M :=
  Algebra.subset_adjoin ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmM⟩, rfl⟩

private lemma differentiableOn_iteratedDeriv_of_differentiableOn_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (m : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball (0 : ℂ) 1) := by
  have hcd : ContDiffOn ℂ (m + 1 : ℕ) f (Metric.ball (0 : ℂ) 1) :=
    ((hf.analyticOnNhd isOpen_ball).analyticOn.contDiffOn
      isOpen_ball.uniqueDiffOn).of_le le_top
  have hdw := hcd.differentiableOn_iteratedDerivWithin (m := m) (by norm_cast; omega)
    isOpen_ball.uniqueDiffOn
  intro z hz
  have hwithin : DifferentiableWithinAt ℂ (iteratedDerivWithin m f (Metric.ball (0 : ℂ) 1))
      (Metric.ball (0 : ℂ) 1) z := hdw z hz
  have heq : Set.EqOn (iteratedDerivWithin m f (Metric.ball (0 : ℂ) 1))
      (iteratedDeriv m f) (Metric.ball (0 : ℂ) 1) :=
    iteratedDerivWithin_of_isOpen isOpen_ball
  exact hwithin.congr (fun _ hw ↦ (heq hw).symm) (heq hz).symm

private lemma hasDerivAt_iteratedDeriv_of_differentiableOn_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f z) z := by
  have hd : DifferentiableAt ℂ (iteratedDeriv m f) z :=
    (differentiableOn_iteratedDeriv_of_differentiableOn_ball hf m).differentiableAt
      (isOpen_ball.mem_nhds hz)
  rw [iteratedDeriv_succ]
  exact hd.hasDerivAt

private lemma derivSubalg_differentiableOn_and_deriv {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1)) (M : ℕ) :
    ∀ g ∈ derivSubalg φ M,
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
        ∃ g' ∈ derivSubalg φ (M + 1), Set.EqOn (deriv g) g' (Metric.ball (0 : ℂ) 1) := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    rw [Finset.mem_Icc] at hm
    refine ⟨differentiableOn_iteratedDeriv_of_differentiableOn_ball hφ m,
      fun z ↦ iteratedDeriv (m + 1) φ z,
      iteratedDeriv_mem_derivSubalg (by omega) (by omega), fun z hz ↦ ?_⟩
    exact (hasDerivAt_iteratedDeriv_of_differentiableOn_ball hφ m hz).deriv
  | algebraMap r =>
    refine ⟨differentiableOn_const r, 0, zero_mem _, fun z _ ↦ ?_⟩
    change deriv (fun _ : ℂ ↦ r) z = 0
    simp
  | add x y _ _ hx hy =>
    obtain ⟨hx_diff, x', hx'_mem, hx'_eq⟩ := hx
    obtain ⟨hy_diff, y', hy'_mem, hy'_eq⟩ := hy
    refine ⟨hx_diff.add hy_diff, x' + y', add_mem hx'_mem hy'_mem, fun z hz ↦ ?_⟩
    have hx_at : DifferentiableAt ℂ x z := hx_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hy_at : DifferentiableAt ℂ y z := hy_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    change deriv (fun w ↦ x w + y w) z = x' z + y' z
    rw [deriv_fun_add hx_at hy_at, hx'_eq hz, hy'_eq hz]
  | mul x y hx_mem hy_mem hx hy =>
    obtain ⟨hx_diff, x', hx'_mem, hx'_eq⟩ := hx
    obtain ⟨hy_diff, y', hy'_mem, hy'_eq⟩ := hy
    have hx_m1 : x ∈ derivSubalg φ (M + 1) := derivSubalg_mono (Nat.le_succ M) hx_mem
    have hy_m1 : y ∈ derivSubalg φ (M + 1) := derivSubalg_mono (Nat.le_succ M) hy_mem
    refine ⟨hx_diff.mul hy_diff, x' * y + x * y',
      add_mem (mul_mem hx'_mem hy_m1) (mul_mem hx_m1 hy'_mem), fun z hz ↦ ?_⟩
    have hx_at : DifferentiableAt ℂ x z := hx_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hy_at : DifferentiableAt ℂ y z := hy_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    change deriv (fun w ↦ x w * y w) z = x' z * y z + x z * y' z
    rw [deriv_fun_mul hx_at hy_at, hx'_eq hz, hy'_eq hz]

private lemma exists_bound_of_mem_derivSubalg {φ : ℂ → ℂ} {M : ℕ}
    (hbd : ∀ m ∈ Finset.Icc 1 M, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖iteratedDeriv m φ z‖ ≤ B)
    {g : ℂ → ℂ} (hg : g ∈ derivSubalg φ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ B := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact hbd m hm
  | algebraMap r =>
    exact ⟨‖r‖, norm_nonneg r, fun z _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Bx, hBx, hx_le⟩ := hx
    obtain ⟨By, hBy, hy_le⟩ := hy
    exact ⟨Bx + By, add_nonneg hBx hBy, fun z hz ↦
      (norm_add_le (x z) (y z)).trans (add_le_add (hx_le z hz) (hy_le z hz))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Bx, hBx, hx_le⟩ := hx
    obtain ⟨By, hBy, hy_le⟩ := hy
    exact ⟨Bx * By, mul_nonneg hBx hBy, fun z hz ↦
      (norm_mul_le (x z) (y z)).trans (mul_le_mul (hx_le z hz) (hy_le z hz) (norm_nonneg _) hBx)⟩

private lemma derivSubalg_chain_rule_step_sum {φ : ℂ → ℂ} (k : ℕ) (hk2 : 2 ≤ k)
    (c c' d : ℕ → ℂ → ℂ) (F : ℕ → ℂ) (z : ℂ)
    (hd : ∀ j, d j =
      (if j < k then c' j else 0) +
      (if j = 2 then (fun w ↦ iteratedDeriv k φ w * iteratedDeriv 1 φ w) else 0) +
      (if j = k then
        ((k : ℂ) • (fun w ↦ (iteratedDeriv 1 φ w) ^ (k - 1)) * (fun w ↦ iteratedDeriv 2 φ w))
        else 0) +
      (if 3 ≤ j then (fun w ↦ c (j - 1) w * iteratedDeriv 1 φ w) else 0)) :
    ∑ j ∈ Finset.Ico 2 (k + 1), d j z * F j =
      (∑ j ∈ Finset.Ico 2 k, c' j z * F j) +
      (iteratedDeriv k φ z * deriv φ z) * F 2 +
      ((k : ℂ) * (deriv φ z) ^ (k - 1) * iteratedDeriv 2 φ z) * F k +
      ∑ j ∈ Finset.Ico 2 k, (c j z * deriv φ z) * F (j + 1) := by
  have hd_eval : ∀ j, d j z * F j =
      (if j < k then c' j z * F j else 0) +
      (if j = 2 then (iteratedDeriv k φ z * deriv φ z) * F 2 else 0) +
      (if j = k then
        ((k : ℂ) * (deriv φ z) ^ (k - 1) * iteratedDeriv 2 φ z) * F k else 0) +
      (if 3 ≤ j then (c (j - 1) z * deriv φ z) * F j else 0) := fun j ↦ by
    rw [hd j]
    simp only [Pi.add_apply, add_mul]
    congr 1
    · congr 1
      · congr 1
        · split_ifs <;> simp
        · split_ifs with h <;> simp [h, iteratedDeriv_one]
      · split_ifs with h <;> simp [h, iteratedDeriv_one]
    · split_ifs <;> simp [iteratedDeriv_one]
  simp_rw [hd_eval, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.Ico 2 (k + 1), (if j < k then c' j z * F j else 0) =
      ∑ j ∈ Finset.Ico 2 k, c' j z * F j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have h2 : ∑ j ∈ Finset.Ico 2 (k + 1),
      (if j = 2 then (iteratedDeriv k φ z * deriv φ z) * F 2 else 0) =
      (iteratedDeriv k φ z * deriv φ z) * F 2 := by
    simp [Finset.sum_ite_eq',
      show 2 ∈ Finset.Ico 2 (k + 1) from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩]
  have h3 : ∑ j ∈ Finset.Ico 2 (k + 1),
      (if j = k then ((k : ℂ) * (deriv φ z) ^ (k - 1) * iteratedDeriv 2 φ z) * F k else 0) =
      ((k : ℂ) * (deriv φ z) ^ (k - 1) * iteratedDeriv 2 φ z) * F k := by
    simp [Finset.sum_ite_eq',
      show k ∈ Finset.Ico 2 (k + 1) from Finset.mem_Ico.mpr ⟨hk2, lt_add_one k⟩]
  have h4 : ∑ j ∈ Finset.Ico 2 (k + 1),
      (if 3 ≤ j then (c (j - 1) z * deriv φ z) * F j else 0) =
      ∑ j ∈ Finset.Ico 2 k, (c j z * deriv φ z) * F (j + 1) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ico 2 (k + 1)).filter (fun j ↦ 3 ≤ j) = Finset.Ico 3 (k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hfilt]
    refine Finset.sum_nbij (fun j ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      rw [show j - 1 + 1 = j by omega]
  rw [h1, h2, h3, h4]

private lemma derivSubalg_chain_rule {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ c : ℕ → ℂ → ℂ,
        (∀ j : ℕ, c j ∈ derivSubalg φ (k - 1)) ∧
        ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            iteratedDeriv k (f ∘ φ) z =
              (deriv φ z) ^ k * iteratedDeriv k f (φ z) +
                (if k = 1 then 0 else iteratedDeriv k φ z * deriv f (φ z)) +
                ∑ j ∈ Finset.Ico 2 k, c j z * iteratedDeriv j f (φ z) := by
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) := (isDiscSelfMap_iff.mp hφ).1
  have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (isDiscSelfMap_iff.mp hφ).2
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    refine ⟨fun _ _ ↦ 0, fun _ ↦ zero_mem _, fun f hf z hz ↦ ?_⟩
    have hfz : DifferentiableAt ℂ f (φ z) :=
      hf.differentiableAt (isOpen_ball.mem_nhds (hφ_maps hz))
    have hφz : DifferentiableAt ℂ φ z := hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    simp only [iteratedDeriv_one, ↓reduceIte, add_zero,
      Finset.Ico_eq_empty_of_le (by decide : 1 ≤ 2), Finset.sum_empty, pow_one]
    rw [deriv_comp z hfz hφz, mul_comm]
  | succ k hk1 ih =>
    obtain ⟨c, hc_mem, hc_eq⟩ := ih
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · refine ⟨fun _ _ ↦ 0, fun _ ↦ zero_mem _, fun f hf z hz ↦ ?_⟩
      have hev : iteratedDeriv 1 (f ∘ φ) =ᶠ[𝓝 z] fun w ↦ deriv φ w * deriv f (φ w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        simpa using hc_eq f hf w hw
      have hφ1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ z) z := by
        simpa only [iteratedDeriv_one] using
          hasDerivAt_iteratedDeriv_of_differentiableOn_ball hφ_diff 1 hz
      have hf1 : HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f (φ z)) (φ z) :=
        hasDerivAt_iteratedDeriv_of_differentiableOn_ball hf 1 (hφ_maps hz)
      have hφ0 : HasDerivAt φ (deriv φ z) z :=
        (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hfcomp : HasDerivAt (fun w ↦ deriv f (φ w))
          (iteratedDeriv 2 f (φ z) * deriv φ z) z := by
        simpa only [Function.comp_def, iteratedDeriv_one] using hf1.comp z hφ0
      have hprod := hφ1.fun_mul hfcomp
      rw [iteratedDeriv_succ, hev.deriv_eq, hprod.deriv]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Finset.Ico_self, Finset.sum_empty, add_zero]
      ring
    · have hk2' : 2 ≤ k := hk2
      choose c' hc'_mem hc'_eq using fun j : ℕ ↦
        (derivSubalg_differentiableOn_and_deriv hφ_diff (k - 1) (c j) (hc_mem j)).2
      let d : ℕ → ℂ → ℂ := fun j ↦
        (if j < k then c' j else 0) +
        (if j = 2 then (fun w ↦ iteratedDeriv k φ w * iteratedDeriv 1 φ w) else 0) +
        (if j = k then
          ((k : ℂ) • (fun w ↦ (iteratedDeriv 1 φ w) ^ (k - 1)) * (fun w ↦ iteratedDeriv 2 φ w))
          else 0) +
        (if 3 ≤ j then (fun w ↦ c (j - 1) w * iteratedDeriv 1 φ w) else 0)
      refine ⟨d, fun j ↦ ?_, fun f hf z hz ↦ ?_⟩
      · rw [show k + 1 - 1 = k by omega]
        refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
        · split_ifs
          · exact Nat.sub_add_cancel (by omega : 1 ≤ k) ▸ hc'_mem j
          · exact zero_mem _
        · split_ifs
          · exact mul_mem (iteratedDeriv_mem_derivSubalg (by omega) le_rfl)
              (iteratedDeriv_mem_derivSubalg le_rfl (by omega))
          · exact zero_mem _
        · split_ifs
          · exact mul_mem (Subalgebra.smul_mem _
              (pow_mem (iteratedDeriv_mem_derivSubalg le_rfl (by omega)) _) _)
              (iteratedDeriv_mem_derivSubalg (by omega) hk2')
          · exact zero_mem _
        · split_ifs
          · exact mul_mem (derivSubalg_mono (by omega : k - 1 ≤ k) (hc_mem (j - 1)))
              (iteratedDeriv_mem_derivSubalg le_rfl (by omega))
          · exact zero_mem _
      · have hk_ne1 : k ≠ 1 := by omega
        have hk1_ne1 : k + 1 ≠ 1 := by omega
        have hev : iteratedDeriv k (f ∘ φ) =ᶠ[𝓝 z] fun w ↦
            (deriv φ w) ^ k * iteratedDeriv k f (φ w) +
              iteratedDeriv k φ w * deriv f (φ w) +
              ∑ j ∈ Finset.Ico 2 k, c j w * iteratedDeriv j f (φ w) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          simpa [hk_ne1] using hc_eq f hf w hw
        have hφ0 : HasDerivAt φ (deriv φ z) z :=
          (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        have hφ1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ z) z := by
          simpa only [iteratedDeriv_one] using
            hasDerivAt_iteratedDeriv_of_differentiableOn_ball hφ_diff 1 hz
        have hφk : HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ z) z :=
          hasDerivAt_iteratedDeriv_of_differentiableOn_ball hφ_diff k hz
        have hf1 : HasDerivAt (fun w ↦ deriv f (φ w))
            (iteratedDeriv 2 f (φ z) * deriv φ z) z := by
          simpa only [Function.comp_def, iteratedDeriv_one] using
            (hasDerivAt_iteratedDeriv_of_differentiableOn_ball hf 1 (hφ_maps hz)).comp z hφ0
        have hfk : HasDerivAt (fun w ↦ iteratedDeriv k f (φ w))
            (iteratedDeriv (k + 1) f (φ z) * deriv φ z) z := by
          simpa only [Function.comp_def] using
            (hasDerivAt_iteratedDeriv_of_differentiableOn_ball hf k (hφ_maps hz)).comp z hφ0
        have hterm1 := (hφ1.fun_pow k).fun_mul hfk
        have hterm2 := hφk.fun_mul hf1
        have hterm3 : HasDerivAt (fun w ↦ ∑ j ∈ Finset.Ico 2 k, c j w * iteratedDeriv j f (φ w))
            (∑ j ∈ Finset.Ico 2 k,
              (c' j z * iteratedDeriv j f (φ z) +
                c j z * (iteratedDeriv (j + 1) f (φ z) * deriv φ z))) z := by
          refine HasDerivAt.fun_sum fun j _ ↦ ?_
          have hcj_diff : DifferentiableOn ℂ (c j) (Metric.ball (0 : ℂ) 1) :=
            (derivSubalg_differentiableOn_and_deriv hφ_diff (k - 1) (c j) (hc_mem j)).1
          have hcj_at : HasDerivAt (c j) (c' j z) z := by
            rw [← hc'_eq j hz]
            exact (hcj_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
          have hfj_at : HasDerivAt (fun w ↦ iteratedDeriv j f (φ w))
              (iteratedDeriv (j + 1) f (φ z) * deriv φ z) z := by
            simpa only [Function.comp_def] using
              (hasDerivAt_iteratedDeriv_of_differentiableOn_ball hf j (hφ_maps hz)).comp z hφ0
          exact hcj_at.fun_mul hfj_at
        have htotal := (hterm1.fun_add hterm2).fun_add hterm3
        rw [iteratedDeriv_succ, hev.deriv_eq, htotal.deriv]
        simp only [hk1_ne1, ↓reduceIte]
        let F : ℕ → ℂ := fun j ↦ iteratedDeriv j f (φ z)
        have hsum_d := derivSubalg_chain_rule_step_sum k hk2' c c' d F z (fun _ ↦ rfl)
        rw [hsum_d]
        have hsplit3 : ∑ j ∈ Finset.Ico 2 k,
            (c' j z * F j + c j z * (F (j + 1) * deriv φ z)) =
            (∑ j ∈ Finset.Ico 2 k, c' j z * F j) +
              ∑ j ∈ Finset.Ico 2 k, (c j z * deriv φ z) * F (j + 1) := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [pow_succ, hsplit3]
        change (((k : ℂ) * (deriv φ z) ^ (k - 1) * iteratedDeriv 2 φ z * F k +
            (deriv φ z) ^ k * (F (k + 1) * deriv φ z)) +
            (iteratedDeriv (k + 1) φ z * deriv f (φ z) +
              iteratedDeriv k φ z * (F 2 * deriv φ z)) +
            ((∑ j ∈ Finset.Ico 2 k, c' j z * F j) +
              ∑ j ∈ Finset.Ico 2 k, (c j z * deriv φ z) * F (j + 1))) =
          ((deriv φ z) ^ k * deriv φ z) * F (k + 1) + iteratedDeriv (k + 1) φ z * deriv f (φ z) +
            ((∑ j ∈ Finset.Ico 2 k, c' j z * F j) +
              (iteratedDeriv k φ z * deriv φ z) * F 2 +
              ((k : ℂ) * (deriv φ z) ^ (k - 1) * iteratedDeriv 2 φ z) * F k +
              ∑ j ∈ Finset.Ico 2 k, (c j z * deriv φ z) * F (j + 1))
        ring

/-! ### Section 3: Hilbert Weak-to-Norm Compactness Lemma and Kernel-Ratio Decay -/

private lemma tendsto_finset_sum' {ι κ M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter ι} (s : Finset κ) {f : κ → ι → M} {a : κ → M}
    (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun i ↦ ∑ j ∈ s, f j i) l (𝓝 (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma norm_sub_starProjection_le_norm_mkQL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (W : Submodule ℂ F) [W.HasOrthogonalProjection] (y : F) :
    ‖y - W.starProjection y‖ ≤ ‖W.mkQL y‖ := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  obtain ⟨m, hm_eq, hm_norm⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk y : F ⧸ W) hδ
  have hym : y - m ∈ W := by
    rw [← Submodule.Quotient.eq]
    exact hm_eq.symm
  have hbdd : BddBelow (Set.range fun w : W ↦ ‖y - (w : F)‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hmin : ‖y - W.starProjection y‖ ≤ ‖y - ((⟨y - m, hym⟩ : W) : F)‖ := by
    rw [W.starProjection_minimal y]
    exact ciInf_le hbdd ⟨y - m, hym⟩
  have hsub : y - (y - m) = m := by abel
  calc
    ‖y - W.starProjection y‖ ≤ ‖m‖ := by simpa only [hsub] using hmin
    _ < ‖W.mkQL y‖ + δ := by
      simpa only [Submodule.mkQL_apply, Submodule.mkQ_apply] using hm_norm

private lemma tendsto_zero_of_isCompactOperator_of_tendsto_inner_zero
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {l : Filter ι} {K : E →L[ℂ] F} (hK : IsCompactOperator K)
    {u : ι → E} {R : ℝ} (hu_le : ∀ i, ‖u i‖ ≤ R)
    (hweak : ∀ x : E, Tendsto (fun i ↦ ⟪u i, x⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i ↦ K (u i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hu_le' : ∀ i, ‖u i‖ ≤ R' := fun i ↦ (hu_le i).trans (le_max_left R 1)
  obtain ⟨W, hW, hWnorm⟩ := K.exists_finiteDimensional_quotient_norm_le hK
    (div_pos hε (by positivity : 0 < 2 * R'))
  have : FiniteDimensional ℂ W := hW
  have : IsClosed (W : Set F) := Submodule.isClosed_of_finiteDimensional W
  let b := stdOrthonormalBasis ℂ W
  have hsum_zero : Tendsto (fun i ↦ ∑ j, ‖⟪(b j : F), K (u i)⟫_ℂ‖) l (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j : Fin (Module.finrank ℂ W), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum' Finset.univ fun j _ ↦ ?_
    have hterm : Tendsto (fun i ↦ ‖⟪u i, (K†) (b j : F)⟫_ℂ‖) l (𝓝 0) :=
      tendsto_norm_zero.comp (hweak ((K†) (b j : F)))
    refine hterm.congr fun i ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.norm_conj]
  filter_upwards [hsum_zero.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [dist_zero_right, norm_norm]
  have hproj_sum : ‖W.starProjection (K (u i))‖ ≤ ∑ j, ‖⟪(b j : F), K (u i)⟫_ℂ‖ := by
    have hcoe : W.starProjection (K (u i)) =
        ∑ j, ⟪(b j : F), K (u i)⟫_ℂ • (b j : F) := by
      rw [W.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum (K (u i))]
      simp
    rw [hcoe]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, show ‖(b j : F)‖ = 1 from b.orthonormal.1 j, mul_one]
  have hrem_le : ‖K (u i) - W.starProjection (K (u i))‖ ≤ ε / 2 := by
    calc
      ‖K (u i) - W.starProjection (K (u i))‖ ≤ ‖W.mkQL (K (u i))‖ :=
        norm_sub_starProjection_le_norm_mkQL W (K (u i))
      _ = ‖(W.mkQL.comp K) (u i)‖ := rfl
      _ ≤ ‖W.mkQL.comp K‖ * ‖u i‖ := (W.mkQL.comp K).le_opNorm (u i)
      _ ≤ (ε / (2 * R')) * R' :=
        mul_le_mul hWnorm (hu_le' i) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hR'_pos.ne']
  have hsplit : K (u i) = W.starProjection (K (u i)) + (K (u i) - W.starProjection (K (u i))) := by
    abel
  calc
    ‖K (u i)‖ ≤ ‖W.starProjection (K (u i))‖ + ‖K (u i) - W.starProjection (K (u i))‖ := by
      conv_lhs => rw [hsplit]
      exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hproj_sum.trans_lt hi) hrem_le
    _ = ε := add_halves ε

private lemma tendsto_adjoint_zero_of_isCompactOperator_of_tendsto_inner_zero
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {l : Filter ι} {T : E →L[ℂ] F} (hT : IsCompactOperator T)
    {u : ι → F} {R : ℝ} (hu_le : ∀ i, ‖u i‖ ≤ R)
    (hweak : ∀ x : F, Tendsto (fun i ↦ ⟪u i, x⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i ↦ (T†) (u i)) l (𝓝 0) :=
  tendsto_zero_of_isCompactOperator_of_tendsto_inner_zero hT.adjoint hu_le hweak

private lemma adjoint_compositionCLM_derivReproducingKernel
    {β : ℕ → ℝ} [IsDiscWeight β] {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hmap : MapsToWeightedHardy β φ) {k₀ : ℕ} (c : ℕ → ℂ → ℂ)
    (hc_eq : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv k₀ (f ∘ φ) z =
          (deriv φ z) ^ k₀ * iteratedDeriv k₀ f (φ z) +
            (if k₀ = 1 then 0 else iteratedDeriv k₀ φ z * deriv f (φ z)) +
            ∑ j ∈ Finset.Ico 2 k₀, c j z * iteratedDeriv j f (φ z))
    (z : Metric.ball (0 : ℂ) 1) :
    ((WeightedHardySpace.compositionCLM β hφ hmap)†)
        (WeightedHardySpace.derivReproducingKernel β k₀ z.2) =
      (starRingEnd ℂ ((deriv φ z) ^ k₀)) •
          WeightedHardySpace.derivReproducingKernel β k₀ ((isDiscSelfMap_iff.mp hφ).2 z.2) +
        (if k₀ = 1 then 0 else (starRingEnd ℂ (iteratedDeriv k₀ φ z)) •
          WeightedHardySpace.derivReproducingKernel β 1 ((isDiscSelfMap_iff.mp hφ).2 z.2)) +
        ∑ j ∈ Finset.Ico 2 k₀, (starRingEnd ℂ (c j z)) •
          WeightedHardySpace.derivReproducingKernel β j ((isDiscSelfMap_iff.mp hφ).2 z.2) := by
  apply ext_inner_right ℂ
  intro f
  have heq_f : Set.EqOn ((WeightedHardySpace.compositionCLM β hφ hmap f : WeightedHardySpace β) :
      ℂ → ℂ) (f ∘ φ) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [WeightedHardySpace.compositionCLM_apply_of_mem β hφ hmap f hw]; rfl
  rw [ContinuousLinearMap.adjoint_inner_left,
    show ⟪WeightedHardySpace.derivReproducingKernel β k₀ z.2,
      WeightedHardySpace.compositionCLM β hφ hmap f⟫_ℂ =
      iteratedDeriv k₀ (WeightedHardySpace.compositionCLM β hφ hmap f : ℂ → ℂ) z from
      WeightedHardySpace.inner_derivReproducingKernel_left β k₀ z.2 _,
    heq_f.iteratedDeriv_of_isOpen isOpen_ball k₀ z.2,
    hc_eq f f.differentiableOn z z.2,
    inner_add_left, inner_add_left, sum_inner, inner_smul_left, Complex.conj_conj,
    WeightedHardySpace.inner_derivReproducingKernel_left]
  congr 1
  · congr 1
    split_ifs
    · simp
    · rw [inner_smul_left, Complex.conj_conj,
        WeightedHardySpace.inner_derivReproducingKernel_left, iteratedDeriv_one]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, Complex.conj_conj,
      WeightedHardySpace.inner_derivReproducingKernel_left]

private lemma tendsto_kernel_ratio_tail_zero
    {β : ℕ → ℝ} [IsDiscWeight β] {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hmap : MapsToWeightedHardy β φ) {k₀ : ℕ}
    (hk₀_nsum : ¬ Summable (fun n : ℕ ↦ ((n + k₀).descFactorial k₀ : ℝ) ^ 2 / β (n + k₀)))
    (hk₀_min : ∀ j < k₀, Summable (fun n : ℕ ↦ ((n + j).descFactorial j : ℝ) ^ 2 / β (n + j)))
    {c : ℕ → ℂ → ℂ} (hc_mem : ∀ j : ℕ, c j ∈ derivSubalg φ (k₀ - 1)) :
    Tendsto
      (fun z : Metric.ball (0 : ℂ) 1 ↦
        ∑ j ∈ Finset.Ico 2 k₀,
          ‖c j z‖ *
            ‖WeightedHardySpace.derivReproducingKernel β j ((isDiscSelfMap_iff.mp hφ).2 z.2)‖ /
            ‖WeightedHardySpace.derivReproducingKernel β k₀ z.2‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) (𝓝[<] (1 : ℝ))) (𝓝 0) := by
  have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (isDiscSelfMap_iff.mp hφ).2
  let L := Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) (𝓝[<] (1 : ℝ))
  have h0 : (0 : ℝ) = ∑ _j ∈ Finset.Ico 2 k₀, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finset_sum' (Finset.Ico 2 k₀) fun j hj ↦ ?_
  have hj_lt : j < k₀ := (Finset.mem_Ico.mp hj).2
  obtain ⟨Sj, _, hKj_le⟩ := exists_norm_derivReproducingKernel_le_of_summable β
    (hk₀_min j hj_lt)
  have hbd : ∀ m ∈ Finset.Icc 1 (k₀ - 1), ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖iteratedDeriv m φ z‖ ≤ B := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    exact exists_norm_iteratedDeriv_le_of_summable β hφ hmap (hk₀_min m (by omega))
  obtain ⟨Bj, hBj, hcj_le⟩ := exists_bound_of_mem_derivSubalg hbd (hc_mem j)
  have hinv_zero :
      Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦
        ‖WeightedHardySpace.derivReproducingKernel β k₀ z.2‖⁻¹) L (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (WeightedHardySpace.tendsto_norm_derivReproducingKernel_atTop β k₀ hk₀_nsum)
  have hmaj :
      Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦
        (Bj * Sj) * ‖WeightedHardySpace.derivReproducingKernel β k₀ z.2‖⁻¹) L (𝓝 0) := by
    simpa using hinv_zero.const_mul (Bj * Sj)
  refine squeeze_zero (fun z ↦ by positivity) (fun z ↦ ?_) hmaj
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul (hcj_le z z.2) (hKj_le (hφ_maps z.2)) (norm_nonneg _) hBj)
    (inv_nonneg.mpr (norm_nonneg _))

private lemma tendsto_norm_deriv_pow_mul_kernel_ratio_zero
    {β : ℕ → ℝ} [IsDiscWeight β] {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap))
    {k₀ : ℕ}
    (hk₀_nsum : ¬ Summable (fun n : ℕ ↦ ((n + k₀).descFactorial k₀ : ℝ) ^ 2 / β (n + k₀)))
    (hk₀_min : ∀ j < k₀, Summable (fun n : ℕ ↦ ((n + j).descFactorial j : ℝ) ^ 2 / β (n + j))) :
    Tendsto
      (fun z : Metric.ball (0 : ℂ) 1 ↦
        ‖deriv φ z‖ ^ k₀ *
          (‖WeightedHardySpace.derivReproducingKernel β k₀ ((isDiscSelfMap_iff.mp hφ).2 z.2)‖ /
            ‖WeightedHardySpace.derivReproducingKernel β k₀ z.2‖))
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) (𝓝[<] (1 : ℝ))) (𝓝 0) := by
  have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (isDiscSelfMap_iff.mp hφ).2
  let L := Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) (𝓝[<] (1 : ℝ))
  let T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
    WeightedHardySpace.compositionCLM β hφ hmap
  let K (z : Metric.ball (0 : ℂ) 1) (j : ℕ) : WeightedHardySpace β :=
    WeightedHardySpace.derivReproducingKernel β j z.2
  let Kφ (z : Metric.ball (0 : ℂ) 1) (j : ℕ) : WeightedHardySpace β :=
    WeightedHardySpace.derivReproducingKernel β j (hφ_maps z.2)
  let u : Metric.ball (0 : ℂ) 1 → WeightedHardySpace β := fun z ↦
    (‖K z k₀‖⁻¹ : ℂ) • K z k₀
  have hK_pos : ∀ z : Metric.ball (0 : ℂ) 1, 0 < ‖K z k₀‖ :=
    fun z ↦ norm_derivReproducingKernel_pos β k₀ z.2
  have hu_le : ∀ z : Metric.ball (0 : ℂ) 1, ‖u z‖ ≤ 1 := fun z ↦ by
    dsimp [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (hK_pos z).ne']
  have hweak : ∀ x : WeightedHardySpace β, Tendsto (fun z ↦ ⟪u z, x⟫_ℂ) L (𝓝 0) :=
    WeightedHardySpace.tendsto_inner_normalized_derivReproducingKernel_zero β k₀ hk₀_nsum
  have hTu : Tendsto (fun z ↦ ‖(T†) (u z)‖) L (𝓝 0) :=
    tendsto_norm_zero.comp
      (tendsto_adjoint_zero_of_isCompactOperator_of_tendsto_inner_zero hcpt hu_le hweak)
  rcases Nat.eq_zero_or_pos k₀ with rfl | hk0
  · refine hTu.congr fun z ↦ ?_
    have hTK : (T†) (K z 0) = Kφ z 0 := by
      dsimp [T, K, Kφ]
      rw [WeightedHardySpace.derivReproducingKernel_zero,
        WeightedHardySpace.derivReproducingKernel_zero]
      exact WeightedHardySpace.adjoint_compositionCLM_reproducingKernel β hφ hmap z.2
    have hnorm : ‖(T†) (u z)‖ = ‖Kφ z 0‖ / ‖K z 0‖ := by
      dsimp [u]
      rw [map_smul, hTK, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_eq_div]
    rw [pow_zero, one_mul]
    exact hnorm
  · obtain ⟨c, hc_mem, hc_eq⟩ := derivSubalg_chain_rule hφ k₀ hk0
    have hTK := fun z ↦ adjoint_compositionCLM_derivReproducingKernel hφ hmap c hc_eq z
    let midTerm : Metric.ball (0 : ℂ) 1 → ℝ := fun z ↦
      if k₀ = 1 then 0 else ‖iteratedDeriv k₀ φ z‖ / ‖K z k₀‖ * ‖Kφ z 1‖
    let tailTerm : Metric.ball (0 : ℂ) 1 → ℝ := fun z ↦
      ∑ j ∈ Finset.Ico 2 k₀, ‖c j z‖ * ‖Kφ z j‖ / ‖K z k₀‖
    have hmid_zero : Tendsto midTerm L (𝓝 0) := by
      by_cases hk1 : k₀ = 1
      · simp only [midTerm, hk1, ↓reduceIte]; exact tendsto_const_nhds
      · have h1_lt : 1 < k₀ := by omega
        obtain ⟨S₁, _, hK1_le⟩ := exists_norm_derivReproducingKernel_le_of_summable β
          (hk₀_min 1 h1_lt)
        let g₁ : WeightedHardySpace β := T (WeightedHardySpace.monomial β 1)
        have hg₁_eq : Set.EqOn φ (g₁ : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
          dsimp [g₁, T]
          rw [WeightedHardySpace.compositionCLM_apply_of_mem β hφ hmap _ hw,
            WeightedHardySpace.monomial_apply_of_mem β 1 (hφ_maps hw), pow_one]
        have h_inner_zero : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦
            ‖⟪u z, g₁⟫_ℂ‖ * S₁) L (𝓝 0) := by
          simpa using (tendsto_norm_zero.comp (hweak g₁)).mul_const S₁
        refine squeeze_zero (fun z ↦ by
          dsimp [midTerm]
          by_cases hk : k₀ = 1
          · simp [hk]
          · simp only [hk, ↓reduceIte]; positivity) ?_ h_inner_zero
        intro z
        dsimp [midTerm]
        simp only [hk1, ↓reduceIte]
        have hder_eq : iteratedDeriv k₀ φ z = ⟪K z k₀, g₁⟫_ℂ := by
          rw [hg₁_eq.iteratedDeriv_of_isOpen isOpen_ball k₀ z.2,
            WeightedHardySpace.inner_derivReproducingKernel_left]
        have hquo : ‖iteratedDeriv k₀ φ z‖ / ‖K z k₀‖ = ‖⟪u z, g₁⟫_ℂ‖ := by
          dsimp [u]
          rw [hder_eq, inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_eq_div]
        rw [hquo]
        exact mul_le_mul_of_nonneg_left (hK1_le (hφ_maps z.2)) (norm_nonneg _)
    have htail_zero : Tendsto tailTerm L (𝓝 0) :=
      tendsto_kernel_ratio_tail_zero hφ hmap hk₀_nsum hk₀_min hc_mem
    have hrhs_zero : Tendsto (fun z ↦ ‖(T†) (u z)‖ + midTerm z + tailTerm z) L (𝓝 0) := by
      simpa using (hTu.add hmid_zero).add htail_zero
    refine squeeze_zero (fun z ↦ by positivity) (fun z ↦ ?_) hrhs_zero
    have hlead :
        (starRingEnd ℂ ((deriv φ z) ^ k₀)) • Kφ z k₀ =
          (T†) (K z k₀) -
            (if k₀ = 1 then 0 else (starRingEnd ℂ (iteratedDeriv k₀ φ z)) • Kφ z 1) -
            ∑ j ∈ Finset.Ico 2 k₀, (starRingEnd ℂ (c j z)) • Kφ z j := by
      rw [hTK z]
      abel
    have hsmul := congrArg (fun v : WeightedHardySpace β ↦ (‖K z k₀‖⁻¹ : ℂ) • v) hlead
    simp only [smul_sub, Finset.smul_sum] at hsmul
    have hnorm_lhs :
        ‖(‖K z k₀‖⁻¹ : ℂ) • ((starRingEnd ℂ ((deriv φ z) ^ k₀)) • Kφ z k₀)‖ =
          ‖deriv φ z‖ ^ k₀ * (‖Kφ z k₀‖ / ‖K z k₀‖) := by
      rw [norm_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Complex.norm_conj, norm_pow]
      ring
    have hnorm_mid :
        ‖(‖K z k₀‖⁻¹ : ℂ) •
          (if k₀ = 1 then 0 else (starRingEnd ℂ (iteratedDeriv k₀ φ z)) • Kφ z 1)‖ =
          midTerm z := by
      dsimp [midTerm]
      split_ifs
      · simp
      · rw [norm_smul, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), Complex.norm_conj]
        ring
    have hnorm_tail :
        ‖∑ j ∈ Finset.Ico 2 k₀, (‖K z k₀‖⁻¹ : ℂ) • ((starRingEnd ℂ (c j z)) • Kφ z j)‖ ≤
          tailTerm z := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Complex.norm_conj]
      ring
    calc
      ‖deriv φ z‖ ^ k₀ * (‖Kφ z k₀‖ / ‖K z k₀‖)
          = ‖(‖K z k₀‖⁻¹ : ℂ) • ((starRingEnd ℂ ((deriv φ z) ^ k₀)) • Kφ z k₀)‖ :=
            hnorm_lhs.symm
      _ = ‖(T†) (u z) -
            (‖K z k₀‖⁻¹ : ℂ) •
              (if k₀ = 1 then 0 else (starRingEnd ℂ (iteratedDeriv k₀ φ z)) • Kφ z 1) -
            ∑ j ∈ Finset.Ico 2 k₀, (‖K z k₀‖⁻¹ : ℂ) • ((starRingEnd ℂ (c j z)) • Kφ z j)‖ := by
          rw [hsmul, map_smul]
      _ ≤ ‖(T†) (u z) -
            (‖K z k₀‖⁻¹ : ℂ) •
              (if k₀ = 1 then 0 else (starRingEnd ℂ (iteratedDeriv k₀ φ z)) • Kφ z 1)‖ +
            ‖∑ j ∈ Finset.Ico 2 k₀, (‖K z k₀‖⁻¹ : ℂ) • ((starRingEnd ℂ (c j z)) • Kφ z j)‖ :=
          norm_sub_le _ _
      _ ≤ (‖(T†) (u z)‖ + midTerm z) + tailTerm z := by
          rw [← hnorm_mid]
          exact add_le_add (norm_sub_le _ _) hnorm_tail

/-! ### Section 4: Shifted Weight Slow Oscillation and Derivative-Kernel Ratio Bound -/

private noncomputable def shiftedKernelWeight (β : ℕ → ℝ) (k n : ℕ) : ℝ :=
  β (n + k) / ((n + k).descFactorial k : ℝ) ^ 2

private lemma shiftedKernelWeight_pos {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) (k n : ℕ) :
    0 < shiftedKernelWeight β k n := by
  dsimp [shiftedKernelWeight]
  have hdesc : 0 < ((n + k).descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_left k n))
  exact div_pos (hpos (n + k)) (sq_pos_of_pos hdesc)

private lemma descFactorial_add_le_two_pow_mul (k m n : ℕ) (hnm : n ≤ 2 * m) :
    (n + k).descFactorial k ≤ 2 ^ k * (m + k).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (n + (k + 1)).descFactorial (k + 1)
          = (n + k + 1) * (n + k).descFactorial k := by
            rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.succ_descFactorial_succ]
      _ ≤ (2 * (m + k + 1)) * (2 ^ k * (m + k).descFactorial k) :=
            Nat.mul_le_mul (by omega) ih
      _ = 2 ^ (k + 1) * ((m + k + 1) * (m + k).descFactorial k) := by
            rw [pow_succ']; ring
      _ = 2 ^ (k + 1) * (m + (k + 1)).descFactorial (k + 1) := by
            rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.succ_descFactorial_succ]

private lemma isSlowlyOscillating_shiftedKernelWeight {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < β n) (hSO : IsSlowlyOscillating β) (k : ℕ) :
    IsSlowlyOscillating (shiftedKernelWeight β k) := by
  obtain ⟨C, h1C, hmul⟩ := (isSlowlyOscillating_iff_exists_le_mul hpos).mp hSO
  rw [isSlowlyOscillating_iff_exists_le_mul (shiftedKernelWeight_pos hpos k)]
  refine ⟨C * (4 : ℝ) ^ k, ?_, fun m n hlo hhi ↦ ?_⟩
  · have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  · have hm_le_2n : m ≤ 2 * n :=
      Nat.cast_le.mp (by simpa using hhi : (m : ℝ) ≤ ((2 * n : ℕ) : ℝ))
    have hn_le_2m : n ≤ 2 * m :=
      Nat.cast_le.mp (by push_cast; linarith : (n : ℝ) ≤ ((2 * m : ℕ) : ℝ))
    have hβ_step : β (m + k) ≤ C * β (n + k) :=
      hmul (m + k) (n + k) (by push_cast; linarith) (by push_cast; linarith)
    have hdesc_n : (n + k).descFactorial k ≤ 2 ^ k * (m + k).descFactorial k :=
      descFactorial_add_le_two_pow_mul k m n hn_le_2m
    have hdm_pos : 0 < ((m + k).descFactorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_left k m))
    have hdn_pos : 0 < ((n + k).descFactorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_left k n))
    have hdesc_r : ((n + k).descFactorial k : ℝ) ≤ (2 : ℝ) ^ k * ((m + k).descFactorial k : ℝ) := by
      exact_mod_cast hdesc_n
    have hsq_inv : (((m + k).descFactorial k : ℝ) ^ 2)⁻¹ ≤
        (4 : ℝ) ^ k * (((n + k).descFactorial k : ℝ) ^ 2)⁻¹ := by
      have hratio : ((n + k).descFactorial k : ℝ) / ((m + k).descFactorial k : ℝ) ≤ (2 : ℝ) ^ k :=
        (div_le_iff₀ hdm_pos).mpr (by simpa [mul_comm] using hdesc_r)
      have hsq_ratio : ((n + k).descFactorial k : ℝ) ^ 2 / ((m + k).descFactorial k : ℝ) ^ 2 ≤
          (4 : ℝ) ^ k := by
        calc
          ((n + k).descFactorial k : ℝ) ^ 2 / ((m + k).descFactorial k : ℝ) ^ 2
              = (((n + k).descFactorial k : ℝ) / ((m + k).descFactorial k : ℝ)) ^ 2 := by
                rw [div_pow]
          _ ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
          _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [div_eq_mul_inv] at hsq_ratio
      calc
        (((m + k).descFactorial k : ℝ) ^ 2)⁻¹
            = (((n + k).descFactorial k : ℝ) ^ 2 *
                (((m + k).descFactorial k : ℝ) ^ 2)⁻¹) *
                (((n + k).descFactorial k : ℝ) ^ 2)⁻¹ := by
              field_simp [hdn_pos.ne']
        _ ≤ (4 : ℝ) ^ k * (((n + k).descFactorial k : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hsq_ratio (by positivity)
    dsimp [shiftedKernelWeight]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hC0 : 0 ≤ C := by linarith
    have hβn0 : 0 ≤ β (n + k) := (hpos (n + k)).le
    calc
      β (m + k) * (((m + k).descFactorial k : ℝ) ^ 2)⁻¹
          ≤ (C * β (n + k)) * ((4 : ℝ) ^ k * (((n + k).descFactorial k : ℝ) ^ 2)⁻¹) :=
            mul_le_mul hβ_step hsq_inv (by positivity) (mul_nonneg hC0 hβn0)
      _ = C * (4 : ℝ) ^ k * (β (n + k) * (((n + k).descFactorial k : ℝ) ^ 2)⁻¹) := by ring

private lemma exists_monotone_norm_derivReproducingKernel_div_le
    {β : ℕ → ℝ} [IsDiscWeight β] (hSO : IsSlowlyOscillating β) (k : ℕ) :
    ∃ h : ℝ → ℝ, Monotone h ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∧
      ∀ (z w : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1),
        ‖WeightedHardySpace.derivReproducingKernel β k hz‖ /
          ‖WeightedHardySpace.derivReproducingKernel β k hw‖ ≤ h ((1 - ‖w‖) / (1 - ‖z‖)) := by
  have hpos : ∀ n : ℕ, 0 < β n := IsDiscWeight.pos (β := β)
  have hSO' := isSlowlyOscillating_shiftedKernelWeight hpos hSO k
  have hpos' := shiftedKernelWeight_pos hpos k
  let hdisc' : IsDiscWeight (shiftedKernelWeight β k) := hSO'.isDiscWeight hpos'
  obtain ⟨h, hmono, hnn, hbound⟩ :=
    @IsSlowlyOscillating.exists_monotone_kernel_ratio_bound (shiftedKernelWeight β k) hdisc' hSO'
  refine ⟨h, hmono, hnn, fun z w hz hw ↦ ?_⟩
  rw [WeightedHardySpace.norm_derivReproducingKernel β k hz,
    WeightedHardySpace.norm_derivReproducingKernel β k hw]
  have heq : ∀ x : ℂ,
      (∑' n : ℕ, ((n + k).descFactorial k : ℝ) ^ 2 * ‖x‖ ^ (2 * n) / β (n + k)) =
        ∑' n : ℕ, ‖x‖ ^ (2 * n) / shiftedKernelWeight β k n := fun x ↦ by
    refine tsum_congr fun n ↦ ?_
    dsimp [shiftedKernelWeight]
    rw [div_div_eq_mul_div, mul_comm]
  rw [heq z, heq w]
  exact hbound ‖z‖ ‖w‖ ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
    ⟨norm_nonneg w, mem_ball_zero_iff.mp hw⟩

/-! ### Section 5: Excluding Elliptic Automorphisms -/

/-- A compact composition operator on `WeightedHardySpace β` (for slowly oscillating `β`) cannot
be induced by an elliptic automorphism of the unit disc. -/
theorem not_isEllipticAut_of_isCompactOperator_compositionCLM
    {β : ℕ → ℝ} [IsDiscWeight β] (hSO : IsSlowlyOscillating β)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap)) :
    ¬ IsEllipticAut φ := by
  intro hEll
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) := (isDiscSelfMap_iff.mp hφ).1
  have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (isDiscSelfMap_iff.mp hφ).2
  have hbij : BijOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (isEllipticAut_iff.mp hEll).2.1
  let ψ : ℂ → ℂ := Function.invFunOn φ (Metric.ball (0 : ℂ) 1)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) := by
    simpa [hbij.image_eq] using hφ_diff.invFunOn isOpen_ball hbij.injOn
  have hψ_maps : MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun _ hu ↦ by
    rw [← hbij.image_eq] at hu
    exact Function.invFunOn_mem hu
  let a : ℂ := φ 0
  have ha_mem : a ∈ Metric.ball (0 : ℂ) 1 := hφ_maps (mem_ball_self one_pos)
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_mem
  let g : ℂ → ℂ := ψ ∘ discAutMap a
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    hψ_diff.comp (isDiscSelfMap_discAutMap ha_norm).1 (isDiscSelfMap_discAutMap ha_norm).2
  have hg_maps : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hψ_maps.comp (isDiscSelfMap_discAutMap ha_norm).2
  have hgf : ∀ z ∈ Metric.ball (0 : ℂ) 1, g (originFactor φ z) = z := fun z hz ↦ by
    change ψ (discAutMap a (originFactor φ z)) = z
    rw [originFactor_apply, discAutMap_discAutMap_neg ha_norm (hφ_maps hz)]
    exact hbij.injOn.leftInvOn_invFunOn hz
  obtain ⟨c, hc, heq_orig⟩ := TauCeti.exists_eqOn_const_mul_of_leftInvOn_ball_of_map_zero
    hφ.originFactor.1 hg_diff hφ.originFactor.2 hg_maps hgf (originFactor_zero φ)
  let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  have hφ_eq : Set.EqOn φ (discAutMap a ∘ fun z : ℂ ↦ (u : ℂ) * z) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      rw [hφ.eq_discAutMap_originFactor hz, Function.comp_apply, heq_orig hz]
  have hmap_a : MapsToWeightedHardy β (discAutMap a) :=
    mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating hSO ha_mem
  have hmap_neg : MapsToWeightedHardy β (discAutMap (-a)) :=
    mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating hSO (by simpa using ha_mem)
  let E : WeightedHardySpace β ≃L[ℂ] WeightedHardySpace β :=
    (WeightedHardySpace.discAutCompositionEquiv β ha_norm hmap_a hmap_neg).trans
      (WeightedHardySpace.rotationIso β u).toContinuousLinearEquiv
  have hE_eq : (E : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) =
      WeightedHardySpace.compositionCLM β hφ hmap := by
    ext f z hz
    change (WeightedHardySpace.rotationIso β u
      (WeightedHardySpace.discAutCompositionEquiv β ha_norm hmap_a hmap_neg f)) z =
      WeightedHardySpace.compositionCLM β hφ hmap f z
    rw [WeightedHardySpace.rotationIso_apply,
      WeightedHardySpace.discAutCompositionEquiv_apply_of_mem β ha_norm hmap_a hmap_neg f
        ((isDiscSelfMap_rotation u).2 hz),
      WeightedHardySpace.compositionCLM_apply_of_mem β hφ hmap f hz, hφ_eq hz,
      Function.comp_apply]
  let e := WeightedHardySpace.hilbertBasis β
  let v : ℕ → WeightedHardySpace β := fun n ↦ E.symm (e n)
  have hv_le : ∀ n, ‖v n‖ ≤ ‖(E.symm : WeightedHardySpace β →L[ℂ] WeightedHardySpace β)‖ :=
    fun n ↦ by
      dsimp [v]
      calc
        ‖E.symm (e n)‖ ≤ ‖(E.symm : WeightedHardySpace β →L[ℂ] WeightedHardySpace β)‖ * ‖e n‖ :=
          (E.symm : WeightedHardySpace β →L[ℂ] WeightedHardySpace β).le_opNorm (e n)
        _ = ‖(E.symm : WeightedHardySpace β →L[ℂ] WeightedHardySpace β)‖ := by
          rw [e.orthonormal.1 n, mul_one]
  obtain ⟨m, n, hmn, hlt⟩ := hcpt.exists_dist_lt_of_norm_le hv_le one_pos
  have hTm : (WeightedHardySpace.compositionCLM β hφ hmap) (v m) = e m := by
    rw [← hE_eq]; exact E.apply_symm_apply (e m)
  have hTn : (WeightedHardySpace.compositionCLM β hφ hmap) (v n) = e n := by
    rw [← hE_eq]; exact E.apply_symm_apply (e n)
  change dist ((WeightedHardySpace.compositionCLM β hφ hmap) (v m))
    ((WeightedHardySpace.compositionCLM β hφ hmap) (v n)) < 1 at hlt
  rw [hTm, hTn, dist_eq_norm] at hlt
  have hsq : ‖e m - e n‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, e.orthonormal.1 m, e.orthonormal.1 n, e.orthonormal.2 hmn.ne]
    norm_num
  nlinarith [norm_nonneg (e m - e n)]

/-! ### Section 6: Zorboska's Fixed-Point Theorem -/

/-- **Zorboska's fixed-point theorem** (slowly oscillating form): if `β` is a slowly oscillating
disc weight and `φ : ℂ → ℂ` is a holomorphic disc self-map inducing a compact composition operator
on `WeightedHardySpace β`, then `φ` is not an elliptic automorphism and has a unique Denjoy–Wolff
point `w ∈ Metric.ball (0 : ℂ) 1` (with `φ w = w`, `‖deriv φ w‖ < 1`, and locally uniform
convergence `φ^[n] → w` on `Metric.ball (0 : ℂ) 1`). -/
theorem zorboska_denjoyWolff_mem_ball_of_isSlowlyOscillating
    {β : ℕ → ℝ} [IsDiscWeight β] (hSO : IsSlowlyOscillating β)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap)) :
    ¬ IsEllipticAut φ ∧
      ∃! w ∈ Metric.ball (0 : ℂ) 1,
        φ w = w ∧ ‖deriv φ w‖ < 1 ∧
          TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w)
            atTop (Metric.ball (0 : ℂ) 1) := by
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) := (isDiscSelfMap_iff.mp hφ).1
  have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (isDiscSelfMap_iff.mp hφ).2
  have hnot : ¬ IsEllipticAut φ :=
    not_isEllipticAut_of_isCompactOperator_compositionCLM hSO hφ hmap hcpt
  refine ⟨hnot, ?_⟩
  obtain ⟨w, ⟨hw_cl, hw_unif, hw_ball_imp, hw_sph_imp⟩, _⟩ :=
    Complex.denjoy_wolff hφ_diff hφ_maps hnot
  have hw_not_sph : w ∉ Metric.sphere (0 : ℂ) 1 := by
    intro hw_sph
    obtain ⟨k₀, hk₀_nsum, hk₀_min⟩ :=
      exists_min_not_summable_descFactorial_sq_div (IsDiscWeight.pos (β := β)) hSO
    obtain ⟨_, δ, hδ0, _, hang⟩ := hw_sph_imp hw_sph
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    have hd_nlim : HasNontangentialLimit (deriv φ) w (δ : ℂ) :=
      (hang.eq_mul_lowerDilationLim hφ_diff hφ_maps).2.2.2
    have hrad_deriv : Tendsto (fun r : ℝ ↦ deriv φ ((r : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (δ : ℂ)) :=
      hd_nlim.tendsto_radial hw_norm
    have hrad_pow :
        Tendsto (fun r : ℝ ↦ ‖deriv φ ((r : ℂ) * w)‖ ^ k₀) (𝓝[<] (1 : ℝ)) (𝓝 (δ ^ k₀)) := by
      have hnorm : Tendsto (fun r : ℝ ↦ ‖deriv φ ((r : ℂ) * w)‖) (𝓝[<] (1 : ℝ)) (𝓝 δ) := by
        simpa [Complex.norm_real, Real.norm_of_nonneg hδ0.le] using hrad_deriv.norm
      exact hnorm.pow _
    have hK_ratio_lim :=
      tendsto_norm_deriv_pow_mul_kernel_ratio_zero hφ hmap hcpt hk₀_nsum hk₀_min
    have hz_mem : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 :=
      fun r hr ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, hw_norm,
          mul_one]
        exact hr.2
    let f_rad : ℝ → ℝ := fun r ↦
      if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        ‖WeightedHardySpace.derivReproducingKernel β k₀ (hφ_maps (hz_mem r hr))‖ /
          ‖WeightedHardySpace.derivReproducingKernel β k₀ (hz_mem r hr)‖
      else 1
    have hrad_prod : Tendsto
        (fun r : ℝ ↦ ‖deriv φ ((r : ℂ) * w)‖ ^ k₀ * f_rad r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h_ev := Filter.eventually_comap.mp (Metric.tendsto_nhds.mp hK_ratio_lim ε hε)
      filter_upwards [h_ev, Ico_mem_nhdsLT zero_lt_one] with r hr_s hr_ico
      have hnorm_rw : ‖((r : ℂ) * w : ℂ)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_ico.1, hw_norm, mul_one]
      have hspec := hr_s ⟨(r : ℂ) * w, hz_mem r hr_ico⟩ hnorm_rw
      have hf_eq : f_rad r =
          ‖WeightedHardySpace.derivReproducingKernel β k₀ (hφ_maps (hz_mem r hr_ico))‖ /
            ‖WeightedHardySpace.derivReproducingKernel β k₀ (hz_mem r hr_ico)‖ := by
        dsimp only [f_rad]
        exact dite_eq_left_of_eq_true (eq_true hr_ico)
      rw [hf_eq]
      exact hspec
    have hδ_pow_ne : δ ^ k₀ ≠ 0 := pow_ne_zero k₀ hδ0.ne'
    have hf_rad_zero : Tendsto f_rad (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hdiv := hrad_prod.div hrad_pow hδ_pow_ne
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hrad_pow.eventually (lt_mem_nhds (half_lt_self (pow_pos hδ0 k₀)))] with
          r hr_pos
      have hr0 : ‖deriv φ ((r : ℂ) * w)‖ ^ k₀ ≠ 0 := by linarith [pow_pos hδ0 k₀]
      dsimp only [Pi.div_apply]
      rw [mul_div_cancel_left₀ _ hr0]
    have hf_rad_pos : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), 0 < f_rad r := by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr_ico
      simp only [f_rad, hr_ico, ↓reduceDIte]
      exact div_pos (norm_derivReproducingKernel_pos β k₀ _)
        (norm_derivReproducingKernel_pos β k₀ _)
    have hf_rad_inv : Tendsto (fun r : ℝ ↦ (f_rad r)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hf_rad_zero, hf_rad_pos⟩)
    obtain ⟨h, hmono, _, hratio⟩ := exists_monotone_norm_derivReproducingKernel_div_le hSO k₀
    have hh_atTop :
        Tendsto (fun r : ℝ ↦ h ((1 - ‖φ ((r : ℂ) * w)‖) / (1 - r))) (𝓝[<] (1 : ℝ)) atTop := by
      refine tendsto_atTop_mono' _ ?_ hf_rad_inv
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr_ico
      have hnorm_rw : ‖((r : ℂ) * w : ℂ)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_ico.1, hw_norm, mul_one]
      simp only [f_rad, hr_ico, ↓reduceDIte, inv_div]
      have hpt := hratio ((r : ℂ) * w) (φ ((r : ℂ) * w)) (hz_mem r hr_ico)
        (hφ_maps (hz_mem r hr_ico))
      rwa [hnorm_rw] at hpt
    have hrad_dq : Tendsto (fun r : ℝ ↦ ‖(w - φ ((r : ℂ) * w)) / (w - (r : ℂ) * w)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 δ) := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hδ0.le] using hang.tendsto_radial_div.norm
    have hbdd_h : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
        h ((1 - ‖φ ((r : ℂ) * w)‖) / (1 - r)) ≤ h (δ + 1) := by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one,
        hrad_dq.eventually (gt_mem_nhds (lt_add_one δ))] with r hr_ico hr_dq
      refine hmono ?_
      have h1 : 1 - ‖φ ((r : ℂ) * w)‖ ≤ ‖w - φ ((r : ℂ) * w)‖ := by
        linarith [norm_sub_norm_le w (φ ((r : ℂ) * w)), hw_norm]
      have h2 : ‖w - (r : ℂ) * w‖ = 1 - r := by
        rw [show w - (r : ℂ) * w = ((1 - r : ℝ) : ℂ) * w by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr_ico.2.le),
          hw_norm, mul_one]
      have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_ico.2
      calc
        (1 - ‖φ ((r : ℂ) * w)‖) / (1 - r) ≤ ‖w - φ ((r : ℂ) * w)‖ / ‖w - (r : ℂ) * w‖ := by
          rw [h2]; exact div_le_div_of_nonneg_right h1 h1r_pos.le
        _ = ‖(w - φ ((r : ℂ) * w)) / (w - (r : ℂ) * w)‖ := (norm_div _ _).symm
        _ ≤ δ + 1 := hr_dq.le
    obtain ⟨r, hr_gt, hr_le⟩ :=
      ((hh_atTop.eventually_gt_atTop (h (δ + 1))).and hbdd_h).exists
    linarith
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hw_cl
    rw [mem_sphere_zero_iff_norm] at hw_not_sph
    exact lt_of_le_of_ne hw_cl hw_not_sph
  obtain ⟨hw_fix, hw_deriv⟩ := hw_ball_imp hw_ball
  refine ⟨w, ⟨hw_ball, hw_fix, hw_deriv, hw_unif⟩, fun w' ⟨_, _, _, hw'_unif⟩ ↦ ?_⟩
  have ht1 : Tendsto (fun n : ℕ ↦ φ^[n] (0 : ℂ)) atTop (𝓝 w) :=
    hw_unif.tendsto_at (mem_ball_self zero_lt_one)
  have ht2 : Tendsto (fun n : ℕ ↦ φ^[n] (0 : ℂ)) atTop (𝓝 w') :=
    hw'_unif.tendsto_at (mem_ball_self zero_lt_one)
  exact tendsto_nhds_unique ht2 ht1

/-- **Zorboska's fixed-point theorem** (single-automorphism form): if `WeightedHardySpace β` is
invariant under at least one nonzero disc automorphism `discAutMap a` and `φ` induces a compact
composition operator on `WeightedHardySpace β`, then `φ` is not an elliptic automorphism and its
Denjoy–Wolff point lies in `Metric.ball (0 : ℂ) 1`. -/
theorem zorboska_denjoyWolff_mem_ball
    {β : ℕ → ℝ} [IsDiscWeight β]
    (hauto : ∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ MapsToWeightedHardy β (discAutMap a))
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap)) :
    ¬ IsEllipticAut φ ∧
      ∃! w ∈ Metric.ball (0 : ℂ) 1,
        φ w = w ∧ ‖deriv φ w‖ < 1 ∧
          TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w)
            atTop (Metric.ball (0 : ℂ) 1) :=
  zorboska_denjoyWolff_mem_ball_of_isSlowlyOscillating
    (isSlowlyOscillating_of_exists_mapsToWeightedHardy_discAutMap hauto) hφ hmap hcpt

/-- **Zorboska's fixed-point theorem** (all-automorphisms form): if `WeightedHardySpace β` is
invariant under all disc automorphisms `discAutMap a` (`a ∈ ball 0 1`) and `φ` induces a compact
composition operator on `WeightedHardySpace β`, then `φ` is not an elliptic automorphism and its
Denjoy–Wolff point lies in `Metric.ball (0 : ℂ) 1`. -/
theorem zorboska_denjoyWolff_mem_ball_of_forall
    {β : ℕ → ℝ} [IsDiscWeight β]
    (hauto : ∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap a))
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap)) :
    ¬ IsEllipticAut φ ∧
      ∃! w ∈ Metric.ball (0 : ℂ) 1,
        φ w = w ∧ ‖deriv φ w‖ < 1 ∧
          TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w)
            atTop (Metric.ball (0 : ℂ) 1) :=
  zorboska_denjoyWolff_mem_ball_of_isSlowlyOscillating
    ((forall_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating β).mp hauto) hφ hmap hcpt

/-- Fixed-point corollary of Zorboska's theorem (single-automorphism form): under disc-automorphism
invariance and compactness of `C_φ`, `φ` has a fixed point inside `Metric.ball (0 : ℂ) 1`. -/
theorem exists_fixedPt_mem_ball_of_isCompactOperator
    {β : ℕ → ℝ} [IsDiscWeight β]
    (hauto : ∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ MapsToWeightedHardy β (discAutMap a))
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap)) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, φ w = w := by
  obtain ⟨_, w, ⟨hw_ball, hw_fix, _⟩, _⟩ := zorboska_denjoyWolff_mem_ball hauto hφ hmap hcpt
  exact ⟨w, hw_ball, hw_fix⟩

/-- Fixed-point corollary of Zorboska's theorem (all-automorphisms form): under disc-automorphism
invariance and compactness of `C_φ`, `φ` has a fixed point inside `Metric.ball (0 : ℂ) 1`. -/
theorem exists_fixedPt_mem_ball_of_isCompactOperator_of_forall
    {β : ℕ → ℝ} [IsDiscWeight β]
    (hauto : ∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap a))
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap)) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, φ w = w := by
  obtain ⟨_, w, ⟨hw_ball, hw_fix, _⟩, _⟩ :=
    zorboska_denjoyWolff_mem_ball_of_forall hauto hφ hmap hcpt
  exact ⟨w, hw_ball, hw_fix⟩

/-! ### Section 7: Positive and Negative Witnesses -/

private lemma isDiscSelfMap_half : IsDiscSelfMap (fun z : ℂ ↦ z / 2) :=
  ⟨differentiableOn_id.div_const 2, fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.mp hz]⟩

private lemma mapsToWeightedHardy_half (β : ℕ → ℝ) [IsDiscWeight β]
    (hanti : Antitone β) : MapsToWeightedHardy β (fun z : ℂ ↦ z / 2) :=
  WeightedHardySpace.mapsToWeightedHardy_of_antitone_of_map_zero hanti isDiscSelfMap_half
    (by simp)

/-- On the classical Hardy space `WeightedHardySpace hardyWeight`, the symbol `z ↦ z / 2` induces
a compact composition operator (unitarily equivalent to the compact diagonal operator with
diagonal `(2⁻¹) ^ n`). -/
theorem half_map_isCompactOperator_hardyWeight :
    ∃ (hφ : IsDiscSelfMap (fun z : ℂ ↦ z / 2))
      (hmap : MapsToWeightedHardy hardyWeight (fun z : ℂ ↦ z / 2)),
      IsCompactOperator (WeightedHardySpace.compositionCLM hardyWeight hφ hmap) := by
  have hanti : Antitone hardyWeight := fun _ _ _ ↦ by simp [hardyWeight_apply]
  have hφ : IsDiscSelfMap (fun z : ℂ ↦ z / 2) := isDiscSelfMap_half
  have hmap : MapsToWeightedHardy hardyWeight (fun z : ℂ ↦ z / 2) :=
    mapsToWeightedHardy_half hardyWeight hanti
  refine ⟨hφ, hmap, ?_⟩
  let d : ℓ^∞(ℕ, ℂ) := ⟨fun n : ℕ ↦ ((2 : ℂ)⁻¹) ^ n, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [norm_pow, norm_inv, Complex.norm_ofNat]
    exact pow_le_one₀ (by positivity) (by norm_num)⟩⟩
  have hd_zero : Tendsto (fun n : ℕ ↦ ‖d n‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa [d] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hcpt_diag : IsCompactOperator (lp.diagonalCLM (p := 2) d) :=
    lp.isCompactOperator_diagonalCLM d hd_zero
  let U : WeightedHardySpace hardyWeight ≃ₗᵢ[ℂ] ℓ^2(ℕ, ℂ) :=
    WeightedHardySpace.weightedEll2Iso hardyWeight
  have hcomp_eq :
      WeightedHardySpace.compositionCLM hardyWeight hφ hmap =
        U.symm.toLinearIsometry.toContinuousLinearMap.comp
          ((lp.diagonalCLM (p := 2) d).comp U.toLinearIsometry.toContinuousLinearMap) := by
    ext f z hz
    have hcoeff : ∀ n : ℕ,
        (U.symm (lp.diagonalCLM (p := 2) d (U f))).coeff n =
          ((2 : ℂ)⁻¹) ^ n * f.coeff n := fun n ↦ by
      have h1 : (U (U.symm (lp.diagonalCLM (p := 2) d (U f)))) n =
          (lp.diagonalCLM (p := 2) d (U f)) n := by
        rw [U.apply_symm_apply]
      rw [lp.diagonalCLM_apply, WeightedHardySpace.weightedEll2Iso_apply_apply,
        WeightedHardySpace.weightedEll2Iso_apply_apply] at h1
      simp only [hardyWeight_apply, Real.sqrt_one, Complex.ofReal_one, mul_one] at h1
      dsimp only [d] at h1
      exact h1
    rw [WeightedHardySpace.compositionCLM_apply_of_mem hardyWeight hφ hmap f hz,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change f (z / 2) = (U.symm (lp.diagonalCLM (p := 2) d (U f))) z
    rw [(U.symm (lp.diagonalCLM (p := 2) d (U f))).apply_of_mem hz,
      f.apply_of_mem ((isDiscSelfMap_iff.mp hφ).2 hz)]
    refine tsum_congr fun n ↦ ?_
    rw [hcoeff n, div_pow, inv_pow]
    ring
  rw [hcomp_eq, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hcpt_diag.comp_clm _).clm_comp _

/-- Positive witness for `zorboska_denjoyWolff_mem_ball_of_forall`: on
`WeightedHardySpace hardyWeight` with symbol `z ↦ z / 2`, the composition operator is compact and
the unique Denjoy–Wolff point is `0 ∈ Metric.ball (0 : ℂ) 1`. -/
theorem zorboska_hardyWeight_half_witness :
    ∃ (hφ : IsDiscSelfMap (fun z : ℂ ↦ z / 2))
      (hmap : MapsToWeightedHardy hardyWeight (fun z : ℂ ↦ z / 2)),
      IsCompactOperator (WeightedHardySpace.compositionCLM hardyWeight hφ hmap) ∧
        (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧ (fun z : ℂ ↦ z / 2) 0 = 0 ∧
          TendstoLocallyUniformlyOn (fun n z ↦ (fun w : ℂ ↦ w / 2)^[n] z) (fun _ ↦ (0 : ℂ))
            atTop (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨hφ, hmap, hcpt⟩ := half_map_isCompactOperator_hardyWeight
  obtain ⟨_, w, ⟨hw_ball, hw_fix, _, hw_unif⟩, _⟩ :=
    zorboska_denjoyWolff_mem_ball_of_forall forall_mapsToWeightedHardy_hardyWeight_discAutMap
      hφ hmap hcpt
  have hw0 : w = 0 := by
    have h1 : w / 2 = w := hw_fix
    have h2 : w - w / 2 = 0 := by rw [h1, sub_self]
    simpa [show w - w / 2 = w / 2 by ring] using h2
  subst hw0
  exact ⟨hφ, hmap, hcpt, mem_ball_self zero_lt_one, by simp, hw_unif⟩

/-- Negative witness: on the disc-automorphism-invariant Hardy space
`WeightedHardySpace hardyWeight`, the identity map `id` does not induce a compact composition
operator. -/
theorem not_isCompactOperator_compositionCLM_hardyWeight_id :
    ¬ IsCompactOperator
      (WeightedHardySpace.compositionCLM hardyWeight isDiscSelfMap_id
        (WeightedHardySpace.mapsToWeightedHardy_id hardyWeight)) := by
  intro hcpt
  rw [WeightedHardySpace.compositionCLM_id] at hcpt
  let e := WeightedHardySpace.hilbertBasis hardyWeight
  obtain ⟨m, n, hmn, hlt⟩ :=
    hcpt.exists_dist_lt_of_norm_le (u := e) (fun k ↦ (e.orthonormal.1 k).le) one_pos
  change dist (e m) (e n) < 1 at hlt
  rw [dist_eq_norm] at hlt
  have hsq : ‖e m - e n‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, e.orthonormal.1 m, e.orthonormal.1 n, e.orthonormal.2 hmn.ne]
    norm_num
  nlinarith [norm_nonneg (e m - e n)]

/-- Sharpness witness for Zorboska's fixed-point theorem: dropping compactness allows an elliptic
automorphism (`id` on `WeightedHardySpace hardyWeight`) whose fixed-point set is the entire disc
and which fails `¬ IsEllipticAut` and unique Denjoy–Wolff convergence. -/
theorem hardyWeight_id_sharpness_witness :
    (∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy hardyWeight (discAutMap a)) ∧
      IsEllipticAut (id : ℂ → ℂ) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, id z = z) ∧
        ¬ IsCompactOperator
          (WeightedHardySpace.compositionCLM hardyWeight isDiscSelfMap_id
            (WeightedHardySpace.mapsToWeightedHardy_id hardyWeight)) :=
  ⟨forall_mapsToWeightedHardy_hardyWeight_discAutMap,
    isEllipticAut_id,
    fun _ _ ↦ rfl, not_isCompactOperator_compositionCLM_hardyWeight_id⟩

end Papers.arxiv_2312_03482

end
