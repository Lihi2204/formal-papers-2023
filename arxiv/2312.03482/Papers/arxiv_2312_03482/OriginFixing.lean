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

public import PaperLib.Analysis.Complex.WeightedHardy.Composition
public import PaperLib.Analysis.Complex.WeightedHardy.Kacnelson

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Composition Operators with Origin-Fixing Symbols on Weighted Hardy Spaces

This module formalizes Section 3 of Pascal Lefèvre, Daniel Li,
Hervé Queffélec, and Luis Rodríguez-Piazza, *Characterization of weighted Hardy spaces on which all
composition operators are bounded* (`arXiv:2312.03482`): necessary conditions for boundedness of
all origin-fixing composition operators $C_\varphi$ on $H^2(\beta)$ (`Complex.WeightedHardySpace
β`), uniform operator-norm boundedness characterizing essentially decreasing weights, quantitative
exponential decay of Taylor/Fourier coefficients of $\varphi^n$ when $|\varphi'(0)| < 1$,
Kacnel'son's theorem and ordered diagonal similarity, sufficiency of weak decreasingness together
with polynomial decay, and the separating bounded weakly decreasing weight that is not essentially
decreasing.

## Main declarations

- `hardyInfty_embedding_of_forall_mapsToWeightedHardy_of_map_zero`,
  `bddAbove_of_forall_mapsToWeightedHardy_of_map_zero`: continuous embedding
  $H^\infty(\mathbb{D}) \hookrightarrow H^2(\beta)$ and boundedness above of $\beta$ when all
  origin-fixing symbols induce bounded composition operators on $H^2(\beta)$.
- `evenOneOddInvSuccWeight`,
  `not_mapsToWeightedHardy_evenOneOddInvSuccWeight_sq`: concrete bounded disc weight
  $\beta_{2k} = 1$, $\beta_{2k+1} = 1/(k + 1)$ for which $z \mapsto z^2$ fails to preserve
  $H^2(\beta)$.
- `originFixingUniformlyBounded_tfae`,
  `isEssentiallyDecreasing_iff_originFixing_uniformly_bounded`,
  `isEssentiallyDecreasing_iff_nonconstant_originFixing_uniformly_bounded`,
  `exists_norm_compositionCLM_gt_of_not_isEssentiallyDecreasing`: equivalence of
  `Complex.IsEssentiallyDecreasing β` with uniform operator-norm (or pointwise, via
  Banach–Steinhaus) boundedness of origin-fixing composition operators on $H^2(\beta)$.
- `exists_pos_norm_taylorCoeff_pow_le_exp`,
  `exists_pos_norm_fourierCoeff_pow_le_exp`: quantitative exponential decay
  $|\widehat{\varphi^n}(m)| \le \exp(-\frac{1}{2}((1 + \rho) n - m))$ for $|\varphi'(0)| < 1$.
- `existsUnique_kacnelson_diag_similarity`,
  `existsUnique_ordered_diag_similarity`: Kacnel'son's lower-triangular theorem and
  ordered diagonal similarity $D^{-1} A D$ on $\ell^2(\mathbb{N}, \mathbb{C})$.
- `IsWeaklyDecreasing`,
  `mapsToWeightedHardy_of_hasPolynomialDecay_of_isWeaklyDecreasing_of_map_zero`:
  weak decreasingness predicate and sufficiency of polynomial decay plus weak decreasingness for
  boundedness of all origin-fixing composition operators on $H^2(\beta)$.
- `weaklyDecreasingNonEDWeight`,
  `exists_weaklyDecreasingNonEDWeight_witness`: explicit bounded weight with
  polynomial decay that is not essentially decreasing, yet every origin-fixing symbol induces a
  bounded composition operator on $H^2(\beta)$ (hence with unbounded operator norms
  $\sup_{\varphi(0) = 0} \|C_\varphi\| = \infty$).

## Source correspondence

All anchors refer to `main.tex`:

- `\label{sec: phi (0) = 0}`, `\label{simpleBoundVan}`:
  `hardyInfty_embedding_of_forall_mapsToWeightedHardy_of_map_zero`,
  `bddAbove_of_forall_mapsToWeightedHardy_of_map_zero`,
  `evenOneOddInvSuccWeight`,
  `not_mapsToWeightedHardy_evenOneOddInvSuccWeight_sq`.
- `\label{phi(0)=0}`, `\label{borne uniforme}`:
  `originFixingUniformlyBounded_tfae`,
  `isEssentiallyDecreasing_iff_originFixing_uniformly_bounded`,
  `isEssentiallyDecreasing_iff_nonconstant_originFixing_uniformly_bounded`.
- `\label{subsec: CS phi (0) = 0}`, `\label{cond Luis}`:
  `IsWeaklyDecreasing`,
  `mapsToWeightedHardy_of_hasPolynomialDecay_of_isWeaklyDecreasing_of_map_zero`.
- `\label{lemma 1}`: `exists_pos_norm_taylorCoeff_pow_le_exp`,
  `exists_pos_norm_fourierCoeff_pow_le_exp`.
- `\label{theo Kacnelson}`: `existsUnique_kacnelson_diag_similarity`.
- `\label{lemma 2}`, `\label{cond trou}`: `existsUnique_ordered_diag_similarity`.
- `\label{theo example}`: `weaklyDecreasingNonEDWeight`,
  `exists_weaklyDecreasingNonEDWeight_witness`.

## Formalization Notes

- In Proposition `\ref{phi(0)=0}` (`1) \Rightarrow 2)`), the paper's test map
  $\phi_{m, n}(z) = z \bigl(\frac{1 + z^{m - n}}{2}\bigr)^{1/n}$ is only defined for $n \ge 1$.
  The missing $n = 0$ case ($\beta_m \le C \beta_0$ for $m \ge 0$) is resolved automatically from
  $n = 1$ via $\beta_m \le 4 M^2 \beta_1 = (4 M^2 \beta_1 / \beta_0) \beta_0$.
- In Theorem `\ref{theo cond suff}`, the paper assumes polynomial growth in addition to polynomial
  decay and `\eqref{cond Luis}`. As noted immediately afterward in the paper, `\eqref{cond Luis}`
  already implies boundedness above of $\beta$ (and hence polynomial growth), so
  `mapsToWeightedHardy_of_hasPolynomialDecay_of_isWeaklyDecreasing_of_map_zero`
  omits the redundant polynomial growth hypothesis.
- In Lemma `\ref{lemma 1}`, the claim "$M(r) = r^\rho$" fails when $\varphi \equiv 0$ (since
  $M(r) = 0$); using $M(r) \le r^\rho$ resolves this edge case cleanly.
- In the proof of Theorem `\ref{theo example}`, the paper writes
  $\beta_n \ge (k + 1) / n \ge 1 / n$ for $k! < n \le (k + 1)! - 2$ or $n = (k + 1)!$; in fact
  $(k + 1) / n \ge 1 / k! = \beta_n$ goes the opposite way (e.g. $k = 3$, $n = 7$:
  $1/6 < 4/7$). The desired bound $\beta_n \ge 1 / n \ge 1 / (2 n)$ holds directly because
  $k! < n$ implies $1 / k! > 1 / n$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

/-! ### Section 1: Necessary Conditions for Origin-Fixing Boundedness -/

/-- Continuous $H^\infty(\mathbb{D}) \hookrightarrow H^2(\beta)$ embedding: if every nonconstant
holomorphic self-map $\varphi$ of `Metric.ball (0 : ℂ) 1` with $\varphi(0) = 0$ induces a bounded
composition operator on `WeightedHardySpace β`, then every element of `HInftyBanachAlg (Metric.ball
(0 : ℂ) 1)` belongs to `WeightedHardySpace β` and the canonical inclusion $H^\infty_b(B(0, 1))
\hookrightarrow H^2(\beta)$ is continuous. -/
theorem hardyInfty_embedding_of_forall_mapsToWeightedHardy_of_map_zero
    {β : ℕ → ℝ} [IsDiscWeight β]
    (h_all : ∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → φ 0 = 0 → MapsToWeightedHardy β φ) :
    (∀ F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ∃ g : WeightedHardySpace β, Set.EqOn g (bcfZeroExtend F.1) (Metric.ball (0 : ℂ) 1)) ∧
    ∃ T : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] WeightedHardySpace β,
      ∀ F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
        ∀ z ∈ Metric.ball (0 : ℂ) 1, T F z = bcfZeroExtend F.1 z := by
  have hincl : ∀ F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ∃ g : WeightedHardySpace β, Set.EqOn g (bcfZeroExtend F.1) (Metric.ball (0 : ℂ) 1) := by
    intro F
    let c : ℂ := bcfZeroExtend F.1 0
    by_cases hconst : ∀ z ∈ Metric.ball (0 : ℂ) 1, bcfZeroExtend F.1 z = c
    · refine ⟨c • WeightedHardySpace.monomial β 0, fun z hz ↦ ?_⟩
      rw [WeightedHardySpace.smul_apply, WeightedHardySpace.monomial_apply_of_mem β 0 hz,
        pow_zero, mul_one, hconst z hz]
    · push Not at hconst
      obtain ⟨z₀, hz₀, hne⟩ := hconst
      let A : ℝ := ‖F‖ + ‖c‖ + 1
      have hA_pos : 0 < A := by positivity
      have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
      let φ : ℂ → ℂ := fun z ↦ (bcfZeroExtend F.1 z - c) / (A : ℂ)
      have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
        (F.2.sub_const c).div_const (A : ℂ)
      have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
        intro z hz
        rw [mem_ball_zero_iff]
        dsimp [φ]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hA_pos.le, div_lt_one hA_pos]
        have htri : ‖bcfZeroExtend F.1 z - c‖ ≤ ‖F‖ + ‖c‖ := by
          linarith [norm_sub_le (bcfZeroExtend F.1 z) c, norm_bcfZeroExtend_le_norm F z]
        exact htri.trans_lt (by change ‖F‖ + ‖c‖ < ‖F‖ + ‖c‖ + 1; exact lt_add_one _)
      have hφ0 : φ 0 = 0 := by simp [φ, c]
      have hφ_nc : IsNonconstantDiscSymbol φ := by
        refine ⟨⟨hφ_diff, hφ_maps⟩, z₀, hz₀, ?_⟩
        rw [hφ0]; exact div_ne_zero (sub_ne_zero.mpr hne) hA_ne
      obtain ⟨h, hh⟩ := h_all φ hφ_nc hφ0 (WeightedHardySpace.monomial β 1)
      refine ⟨(A : ℂ) • h + c • WeightedHardySpace.monomial β 0, fun z hz ↦ ?_⟩
      rw [WeightedHardySpace.add_apply, WeightedHardySpace.smul_apply,
        WeightedHardySpace.smul_apply, hh hz, Function.comp_apply,
        WeightedHardySpace.monomial_apply_of_mem β 1 (hφ_maps hz), pow_one,
        WeightedHardySpace.monomial_apply_of_mem β 0 hz, pow_zero, mul_one]
      dsimp [φ]; rw [mul_div_cancel₀ _ hA_ne, sub_add_cancel]
  let L : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →ₗ[ℂ] WeightedHardySpace β :=
    { toFun := fun F ↦ (hincl F).choose
      map_add' := fun F₁ F₂ ↦ WeightedHardySpace.ext fun z hz ↦ by
        rw [WeightedHardySpace.add_apply, (hincl (F₁ + F₂)).choose_spec hz,
          (hincl F₁).choose_spec hz, (hincl F₂).choose_spec hz, bcfZeroExtend_add_of_mem _ _ hz]
      map_smul' := fun c F ↦ WeightedHardySpace.ext fun z hz ↦ by
        rw [RingHom.id_apply, WeightedHardySpace.smul_apply, (hincl (c • F)).choose_spec hz,
          (hincl F).choose_spec hz, bcfZeroExtend_smul_of_mem _ _ hz] }
  have hcont : Continuous L := L.continuous_of_seq_closed_graph fun u F g hu hLu ↦ by
    refine WeightedHardySpace.ext fun z hz ↦ ?_
    have h1 : Tendsto (fun k ↦ L (u k) z) atTop (𝓝 (g z)) := by
      simpa only [Function.comp_def, WeightedHardySpace.evalCLM_apply] using
        ((WeightedHardySpace.evalCLM β hz).continuous.tendsto g).comp hLu
    have h2 : Tendsto (fun k ↦ bcfZeroExtend (u k).1 z) atTop (𝓝 (bcfZeroExtend F.1 z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with k hk
      rw [dist_eq_norm, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]
      exact (BoundedContinuousFunction.norm_coe_le_norm (u k - F).1 ⟨z, hz⟩).trans_lt
        (by simpa [dist_eq_norm] using hk)
    have heq : (fun k ↦ L (u k) z) = fun k ↦ bcfZeroExtend (u k).1 z :=
      funext fun k ↦ (hincl (u k)).choose_spec hz
    rw [heq] at h1
    exact (tendsto_nhds_unique h1 h2).trans ((hincl F).choose_spec hz).symm
  exact ⟨hincl, ⟨L, hcont⟩, fun F _ hz ↦ (hincl F).choose_spec hz⟩

/-- Necessary boundedness of weights: if every nonconstant origin-fixing holomorphic
disc self-map induces a bounded composition operator on `WeightedHardySpace β`, then `β` is
bounded above. -/
theorem bddAbove_of_forall_mapsToWeightedHardy_of_map_zero
    {β : ℕ → ℝ} [IsDiscWeight β]
    (h_all : ∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → φ 0 = 0 → MapsToWeightedHardy β φ) :
    BddAbove (Set.range β) := by
  obtain ⟨_, T, hT⟩ := hardyInfty_embedding_of_forall_mapsToWeightedHardy_of_map_zero h_all
  refine ⟨‖T‖ ^ 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hpow : T (hInftyCoord ^ n) = WeightedHardySpace.monomial β n := by
    refine WeightedHardySpace.ext fun z hz ↦ ?_
    rw [hT (hInftyCoord ^ n) z hz, bcfZeroExtend_of_mem _ hz,
      WeightedHardySpace.monomial_apply_of_mem β n hz]
    have hcoe : (hInftyCoord ^ n).1 ⟨z, hz⟩ = (hInftyCoord.1 ⟨z, hz⟩) ^ n := by
      induction n with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
    change (hInftyCoord ^ n).1 ⟨z, hz⟩ = z ^ n
    rw [hcoe, coe_hInftyCoord_apply]
  have hnorm_le_one : ‖hInftyCoord ^ n‖ ≤ 1 := by
    rcases n with _ | k
    · rw [pow_zero]; exact norm_one_hInftyBanachAlg_ball.le
    · calc
        ‖hInftyCoord ^ (k + 1)‖ ≤ ‖hInftyCoord‖ ^ (k + 1) := norm_pow_le _ _
        _ = 1 := by rw [norm_hInftyCoord, one_pow]
  have hnorm : Real.sqrt (β n) ≤ ‖T‖ := by
    have h1 := T.le_opNorm (hInftyCoord ^ n)
    rw [hpow, WeightedHardySpace.norm_monomial] at h1
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg T) hnorm_le_one)
  exact (Real.sq_sqrt (IsDiscWeight.nonneg (β := β) n)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2)

/-- Bounded disc weight with $\beta_{2k} = 1$ and $\beta_{2k+1} = 1/(k + 1)$. -/
def evenOneOddInvSuccWeight (n : ℕ) : ℝ :=
  if Even n then 1 else 1 / (((n / 2 : ℕ) : ℝ) + 1)

theorem evenOneOddInvSuccWeight_def (n : ℕ) :
    evenOneOddInvSuccWeight n = if Even n then 1 else 1 / (((n / 2 : ℕ) : ℝ) + 1) := rfl

@[simp, grind =] theorem evenOneOddInvSuccWeight_two_mul (k : ℕ) :
    evenOneOddInvSuccWeight (2 * k) = 1 := by
  simp [evenOneOddInvSuccWeight]

@[simp, grind =] theorem evenOneOddInvSuccWeight_two_mul_add_one (k : ℕ) :
    evenOneOddInvSuccWeight (2 * k + 1) = 1 / ((k : ℝ) + 1) := by
  have hnot : ¬ Even (2 * k + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
  simp [evenOneOddInvSuccWeight, hnot, show (2 * k + 1) / 2 = k by omega]

theorem evenOneOddInvSuccWeight_pos (n : ℕ) : 0 < evenOneOddInvSuccWeight n := by
  dsimp [evenOneOddInvSuccWeight]; split_ifs <;> positivity

theorem evenOneOddInvSuccWeight_le_one (n : ℕ) : evenOneOddInvSuccWeight n ≤ 1 := by
  dsimp [evenOneOddInvSuccWeight]; split_ifs with h
  · exact le_rfl
  · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]) (by positivity)

/-- `evenOneOddInvSuccWeight` is a positive disc weight. -/
theorem isDiscWeight_evenOneOddInvSuccWeight : IsDiscWeight evenOneOddInvSuccWeight := by
  rw [Complex.isDiscWeight_iff_eventually_pow_le]
  refine ⟨evenOneOddInvSuccWeight_pos, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega)]; exact (evenOneOddInvSuccWeight_pos n).le
  · have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 ((one_lt_inv₀ hr0).mpr hr.2)
    filter_upwards [eventually_ge_atTop 1,
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hn
    have hnr : (n : ℝ) * r ^ n < 1 / 2 := by simpa [pow_one, div_inv_eq_mul, inv_pow] using hn
    have hpow_le : r ^ n ≤ 1 / ((n : ℝ) + 1) := by
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [pow_nonneg hr0.le n])
    dsimp [evenOneOddInvSuccWeight]; split_ifs with h
    · exact (pow_le_one₀ hr0.le hr.2.le).trans le_rfl
    · refine hpow_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
      have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
      linarith [(Nat.cast_le (α := ℝ)).mpr hdiv]

/-- `evenOneOddInvSuccWeight` is bounded above (by `1`). -/
theorem bddAbove_range_evenOneOddInvSuccWeight : BddAbove (Set.range evenOneOddInvSuccWeight) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact evenOneOddInvSuccWeight_le_one n⟩

/-- Negative witness: boundedness of
`evenOneOddInvSuccWeight` does not ensure boundedness of $C_{z^2}$. -/
theorem not_mapsToWeightedHardy_evenOneOddInvSuccWeight_sq :
    ¬ @MapsToWeightedHardy evenOneOddInvSuccWeight isDiscWeight_evenOneOddInvSuccWeight
      (fun z : ℂ ↦ z ^ 2) := by
  let hdisc := isDiscWeight_evenOneOddInvSuccWeight
  intro hmap
  have hsq : IsDiscSelfMap (fun z : ℂ ↦ z ^ 2) :=
    ⟨differentiableOn_id.pow 2, fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by norm_num)⟩
  let C := @WeightedHardySpace.compositionCLM evenOneOddInvSuccWeight hdisc _ hsq hmap
  obtain ⟨k, hk⟩ := exists_nat_gt (‖C‖ ^ 2)
  have hcomp : C (WeightedHardySpace.monomial evenOneOddInvSuccWeight (2 * k + 1)) =
      WeightedHardySpace.monomial evenOneOddInvSuccWeight (2 * (2 * k + 1)) := by
    refine @WeightedHardySpace.ext _ hdisc _ _ fun z hz ↦ ?_
    rw [@WeightedHardySpace.compositionCLM_apply_of_mem _ hdisc _ hsq hmap _ _ hz,
      @WeightedHardySpace.monomial_apply_of_mem _ hdisc (2 * k + 1) _ (hsq.2 hz),
      @WeightedHardySpace.monomial_apply_of_mem _ hdisc (2 * (2 * k + 1)) _ hz, ← pow_mul]
  have hnorm : Real.sqrt (evenOneOddInvSuccWeight (2 * (2 * k + 1))) ≤
      ‖C‖ * Real.sqrt (evenOneOddInvSuccWeight (2 * k + 1)) := by
    have hle := C.le_opNorm (WeightedHardySpace.monomial evenOneOddInvSuccWeight (2 * k + 1))
    rwa [hcomp, @WeightedHardySpace.norm_monomial _ hdisc,
      @WeightedHardySpace.norm_monomial _ hdisc] at hle
  have hsq_le : evenOneOddInvSuccWeight (2 * (2 * k + 1)) ≤
      ‖C‖ ^ 2 * evenOneOddInvSuccWeight (2 * k + 1) := by
    calc
      evenOneOddInvSuccWeight (2 * (2 * k + 1)) =
          (Real.sqrt (evenOneOddInvSuccWeight (2 * (2 * k + 1)))) ^ 2 :=
        (Real.sq_sqrt (evenOneOddInvSuccWeight_pos _).le).symm
      _ ≤ (‖C‖ * Real.sqrt (evenOneOddInvSuccWeight (2 * k + 1))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
      _ = ‖C‖ ^ 2 * evenOneOddInvSuccWeight (2 * k + 1) := by
        rw [mul_pow, Real.sq_sqrt (evenOneOddInvSuccWeight_pos _).le]
  rw [evenOneOddInvSuccWeight_two_mul, evenOneOddInvSuccWeight_two_mul_add_one, mul_one_div,
    le_div_iff₀ (by positivity), one_mul] at hsq_le
  linarith

private lemma real_re_one_add_pow_div_two_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (k : ℕ) :
    0 < ((1 + z ^ k) / 2).re := by
  have hre : -((z ^ k).re) ≤ ‖z ^ k‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  · have hlt : ‖z ^ k‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) hk
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith

private lemma phiMN_isNonconstantDiscSymbol {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    let φ : ℂ → ℂ := fun z ↦ z * Complex.exp (Complex.log ((1 + z ^ (m - n)) / 2) / (n : ℂ))
    IsNonconstantDiscSymbol φ ∧ φ 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (φ z) ^ n = (z ^ n + z ^ m) / 2 := by
  intro φ
  have hk : 1 ≤ m - n := Nat.sub_pos_of_lt hnm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z ^ (m - n)) / 2 ∈ Complex.slitPlane :=
    fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (real_re_one_add_pow_div_two_pos hz (m - n)))
  have hne0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z ^ (m - n)) / 2 ≠ 0 :=
    fun z hz ↦ Complex.slitPlane_ne_zero (hslit z hz)
  have hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hg : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w ^ (m - n)) / 2) z := by fun_prop
    have hexp : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp (Complex.log ((1 + w ^ (m - n)) / 2) / (n : ℂ))) z :=
      ((hg.clog (hslit z hz)).div_const (n : ℂ)).cexp
    exact (differentiableAt_id.mul hexp).differentiableWithinAt
  have hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hlt1 : ‖(1 + z ^ (m - n)) / 2‖ < 1 := by
      have hzk : ‖z ^ (m - n)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hzn (by omega)
      calc
        ‖(1 + z ^ (m - n)) / 2‖ ≤ (‖(1 : ℂ)‖ + ‖z ^ (m - n)‖) / 2 := by
          rw [norm_div, Complex.norm_ofNat]
          exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
        _ < (1 + 1) / 2 := by rw [norm_one]; linarith
        _ = 1 := by norm_num
    have hpos_norm : 0 < ‖(1 + z ^ (m - n)) / 2‖ := norm_pos_iff.mpr (hne0 z hz)
    have hre_neg : (Complex.log ((1 + z ^ (m - n)) / 2) / (n : ℂ)).re < 0 := by
      have heq : (Complex.log ((1 + z ^ (m - n)) / 2) / (n : ℂ)).re =
          Real.log ‖(1 + z ^ (m - n)) / 2‖ / (n : ℝ) := by
        rw [div_eq_mul_inv (Complex.log _),
          show ((n : ℂ))⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_mul_ofReal, Complex.log_re, ← div_eq_mul_inv]
      rw [heq]
      exact div_neg_of_neg_of_pos (Real.log_neg hpos_norm hlt1) hn_pos
    have hexp_lt : ‖Complex.exp (Complex.log ((1 + z ^ (m - n)) / 2) / (n : ℂ))‖ < 1 := by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hre_neg
    rw [mem_ball_zero_iff]; dsimp [φ]; rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hzn.le).trans_lt hexp_lt
  have h0 : φ 0 = 0 := by simp [φ]
  have hhalf_mem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp; norm_num
  have hnc : IsNonconstantDiscSymbol φ := by
    refine ⟨⟨hdiff, hmaps⟩, (1 / 2 : ℂ), hhalf_mem, ?_⟩
    rw [h0]; exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  refine ⟨hnc, h0, fun z hz ↦ ?_⟩
  dsimp [φ]
  rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn_ne, Complex.exp_log (hne0 z hz),
    mul_div_assoc', mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hnm.le]

/-- Four-way equivalence for a disc weight `β` between
uniform operator-norm boundedness of all origin-fixing composition operators (both over all
holomorphic self-maps and over nonconstant symbols), pointwise boundedness (via Banach–Steinhaus),
and `Complex.IsEssentiallyDecreasing β`. -/
theorem originFixingUniformlyBounded_tfae (β : ℕ → ℝ) [IsDiscWeight β] :
    List.TFAE
      [(∀ φ : ℂ → ℂ, IsDiscSelfMap φ → φ 0 = 0 → MapsToWeightedHardy β φ) ∧
         ∃ M : ℝ, ∀ (φ : ℂ → ℂ) (hφ : IsDiscSelfMap φ), φ 0 = 0 →
           ∀ hmap : MapsToWeightedHardy β φ, ‖WeightedHardySpace.compositionCLM β hφ hmap‖ ≤ M,
       (∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → φ 0 = 0 → MapsToWeightedHardy β φ) ∧
         ∃ M : ℝ, ∀ (φ : ℂ → ℂ) (hφ : IsNonconstantDiscSymbol φ), φ 0 = 0 →
           ∀ hmap : MapsToWeightedHardy β φ, ‖WeightedHardySpace.compositionCLM β hφ.1 hmap‖ ≤ M,
       (∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → φ 0 = 0 → MapsToWeightedHardy β φ) ∧
         ∀ f : WeightedHardySpace β, ∃ Mf : ℝ, ∀ (φ : ℂ → ℂ) (hφ : IsNonconstantDiscSymbol φ),
           φ 0 = 0 → ∀ hmap : MapsToWeightedHardy β φ,
             ‖WeightedHardySpace.compositionCLM β hφ.1 hmap f‖ ≤ Mf,
       IsEssentiallyDecreasing β] := by
  tfae_have 4 → 1 := fun hβ ↦ by
    obtain ⟨C, hC, hle⟩ := hβ
    refine ⟨fun _ hφ hφ0 ↦ Complex.IsEssentiallyDecreasing.mapsToWeightedHardy_of_map_zero
        ⟨C, hC, hle⟩ hφ hφ0,
      Real.sqrt C, fun φ hφ hφ0 hmap ↦
        WeightedHardySpace.norm_compositionCLM_le_of_le_mul_of_map_zero hC hle hφ hmap hφ0⟩
  tfae_have 1 → 2 := fun ⟨h_all, M, hM⟩ ↦
    ⟨fun φ hφ hφ0 ↦ h_all φ hφ.1 hφ0, M, fun φ hφ hφ0 hmap ↦ hM φ hφ.1 hφ0 hmap⟩
  tfae_have 2 → 3 := fun ⟨h_all, M, hM⟩ ↦
    ⟨h_all, fun f ↦ ⟨M * ‖f‖, fun φ hφ hφ0 hmap ↦
      ((WeightedHardySpace.compositionCLM β hφ.1 hmap).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (hM φ hφ hφ0 hmap) (norm_nonneg f))⟩⟩
  tfae_have 3 → 2 := fun ⟨h_all, hpt⟩ ↦ by
    refine ⟨h_all, ?_⟩
    let ι := Σ φ : ℂ → ℂ, {hφ : IsNonconstantDiscSymbol φ // φ 0 = 0}
    let g : ι → WeightedHardySpace β →L[ℂ] WeightedHardySpace β := fun p ↦
      WeightedHardySpace.compositionCLM β p.2.1.1 (h_all p.1 p.2.1 p.2.2)
    obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun f ↦ by
      obtain ⟨Mf, hMf⟩ := hpt f
      exact ⟨Mf, fun p ↦ hMf p.1 p.2.1 p.2.2 _⟩
    refine ⟨C, fun φ hφ hφ0 hmap ↦ ?_⟩
    have heq : WeightedHardySpace.compositionCLM β hφ.1 hmap = g ⟨φ, ⟨hφ, hφ0⟩⟩ :=
      WeightedHardySpace.eq_compositionCLM_of_apply_eq β hφ.1 _ _
        fun f _ hz ↦ WeightedHardySpace.compositionCLM_apply_of_mem β hφ.1 hmap f hz
    rw [heq]
    exact hC ⟨φ, ⟨hφ, hφ0⟩⟩
  tfae_have 2 → 4 := fun ⟨h_all, M₀, hM₀⟩ ↦ by
    let M : ℝ := max M₀ 0
    have hM : ∀ (φ : ℂ → ℂ) (hφ : IsNonconstantDiscSymbol φ), φ 0 = 0 →
        ∀ hmap : MapsToWeightedHardy β φ, ‖WeightedHardySpace.compositionCLM β hφ.1 hmap‖ ≤ M :=
      fun φ hφ hφ0 hmap ↦ (hM₀ φ hφ hφ0 hmap).trans (le_max_left _ _)
    have hpos_step : ∀ ⦃n m : ℕ⦄, 1 ≤ n → n ≤ m → β m ≤ (4 * M ^ 2 + 1) * β n := by
      intro n m hn1 hnm
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · refine le_mul_of_one_le_left (IsDiscWeight.nonneg n) ?_; linarith [sq_nonneg M]
      · let φ : ℂ → ℂ := fun z ↦ z * Complex.exp (Complex.log ((1 + z ^ (m - n)) / 2) / (n : ℂ))
        obtain ⟨hnc, h0, hpow⟩ := phiMN_isNonconstantDiscSymbol hn1 hlt
        have hmap := h_all φ hnc h0
        let T := WeightedHardySpace.compositionCLM β hnc.1 hmap
        have hTe : T (WeightedHardySpace.monomial β n) =
            ((1 / 2 : ℝ) : ℂ) • (WeightedHardySpace.monomial β n +
              WeightedHardySpace.monomial β m) := by
          refine WeightedHardySpace.ext fun z hz ↦ ?_
          rw [WeightedHardySpace.compositionCLM_apply_of_mem β hnc.1 hmap _ hz,
            WeightedHardySpace.monomial_apply_of_mem β n (hnc.1.2 hz), hpow z hz,
            WeightedHardySpace.smul_apply, WeightedHardySpace.add_apply,
            WeightedHardySpace.monomial_apply_of_mem β n hz,
            WeightedHardySpace.monomial_apply_of_mem β m hz]
          push_cast; ring
        have hnorm_sq : ‖T (WeightedHardySpace.monomial β n)‖ ^ 2 = (1 / 4 : ℝ) * (β n + β m) := by
          rw [hTe, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_pow,
            @norm_sq_eq_re_inner ℂ (WeightedHardySpace β) _ _, inner_add_left, inner_add_right,
            inner_add_right, WeightedHardySpace.inner_monomial, WeightedHardySpace.inner_monomial,
            WeightedHardySpace.inner_monomial, WeightedHardySpace.inner_monomial]
          simp only [↓reduceIte, hlt.ne, hlt.ne']
          norm_num
        have hle_op : ‖T (WeightedHardySpace.monomial β n)‖ ^ 2 ≤ M ^ 2 * β n := by
          have h1 : ‖T (WeightedHardySpace.monomial β n)‖ ≤ M * Real.sqrt (β n) := by
            simpa [WeightedHardySpace.norm_monomial] using
              (T.le_opNorm (WeightedHardySpace.monomial β n)).trans
                (mul_le_mul_of_nonneg_right (hM φ hnc h0 hmap) (norm_nonneg _))
          calc
            ‖T (WeightedHardySpace.monomial β n)‖ ^ 2 ≤ (M * Real.sqrt (β n)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = M ^ 2 * β n := by rw [mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
        have h4 : β m ≤ 4 * M ^ 2 * β n := by linarith [IsDiscWeight.nonneg (β := β) n]
        linarith [IsDiscWeight.nonneg (β := β) n]
    let C : ℝ := max (4 * M ^ 2 + 1) (max 1 ((4 * M ^ 2 + 1) * β 1 / β 0))
    refine ⟨C, le_trans (le_max_left _ _) (le_max_right _ _), fun n m hnm ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rcases Nat.eq_zero_or_pos m with rfl | hm1
      · exact le_mul_of_one_le_left (IsDiscWeight.nonneg 0)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · have h1 := hpos_step (n := 1) le_rfl hm1
        have h2 : (4 * M ^ 2 + 1) * β 1 ≤ C * β 0 := by
          have hdiv : (4 * M ^ 2 + 1) * β 1 / β 0 ≤ C :=
            (le_max_right _ _).trans (le_max_right _ _)
          exact (div_le_iff₀ (IsDiscWeight.pos 0)).mp hdiv
        exact h1.trans h2
    · exact (hpos_step hn1 hnm).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (IsDiscWeight.nonneg n))
  tfae_finish

/-- Equivalence between `Complex.IsEssentiallyDecreasing β` and uniform operator-norm boundedness
of all origin-fixing composition operators on `WeightedHardySpace β`. -/
theorem isEssentiallyDecreasing_iff_originFixing_uniformly_bounded
    (β : ℕ → ℝ) [IsDiscWeight β] :
    IsEssentiallyDecreasing β ↔
      (∀ φ : ℂ → ℂ, IsDiscSelfMap φ → φ 0 = 0 → MapsToWeightedHardy β φ) ∧
        ∃ M : ℝ, ∀ (φ : ℂ → ℂ) (hφ : IsDiscSelfMap φ), φ 0 = 0 →
          ∀ hmap : MapsToWeightedHardy β φ, ‖WeightedHardySpace.compositionCLM β hφ hmap‖ ≤ M :=
  (originFixingUniformlyBounded_tfae β).out 4 1

/-- Nonconstant-symbol characterization of uniform origin-fixing boundedness. -/
theorem isEssentiallyDecreasing_iff_nonconstant_originFixing_uniformly_bounded
    (β : ℕ → ℝ) [IsDiscWeight β] :
    IsEssentiallyDecreasing β ↔
      (∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → φ 0 = 0 → MapsToWeightedHardy β φ) ∧
        ∃ M : ℝ, ∀ (φ : ℂ → ℂ) (hφ : IsNonconstantDiscSymbol φ), φ 0 = 0 →
          ∀ hmap : MapsToWeightedHardy β φ, ‖WeightedHardySpace.compositionCLM β hφ.1 hmap‖ ≤ M :=
  (originFixingUniformlyBounded_tfae β).out 4 2

/-- Whenever `β` is not essentially decreasing yet all origin-fixing nonconstant symbols induce
bounded composition operators on `WeightedHardySpace β`, their operator norms are unbounded. -/
theorem exists_norm_compositionCLM_gt_of_not_isEssentiallyDecreasing
    {β : ℕ → ℝ} [IsDiscWeight β] (hnot : ¬ IsEssentiallyDecreasing β)
    (h_all : ∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → φ 0 = 0 → MapsToWeightedHardy β φ) :
    ∀ M : ℝ, ∃ (φ : ℂ → ℂ) (hφ : IsNonconstantDiscSymbol φ), φ 0 = 0 ∧
      ∀ hmap : MapsToWeightedHardy β φ, M < ‖WeightedHardySpace.compositionCLM β hφ.1 hmap‖ := by
  intro M
  by_contra hle
  push Not at hle
  apply hnot
  refine (isEssentiallyDecreasing_iff_nonconstant_originFixing_uniformly_bounded β).mpr
    ⟨h_all, M, fun φ hφ hφ0 hmap ↦ ?_⟩
  obtain ⟨hmap₀, hnorm₀⟩ := hle φ hφ hφ0
  have heq : WeightedHardySpace.compositionCLM β hφ.1 hmap =
      WeightedHardySpace.compositionCLM β hφ.1 hmap₀ :=
    WeightedHardySpace.eq_compositionCLM_of_apply_eq β hφ.1 hmap _
      fun f _ hz ↦ WeightedHardySpace.compositionCLM_apply_of_mem β hφ.1 hmap₀ f hz
  rw [heq]; exact hnorm₀

/-! ### Section 2: Quantitative Decay of Origin-Fixing Powers, Kacnel'son, and Sufficiency -/

/-- Exponential Taylor coefficient decay for origin-fixing symbols: if `φ : ℂ → ℂ` is a holomorphic
disc self-map with `φ 0 = 0` and `‖deriv φ 0‖ < 1`, then there exists `ρ > 0` such that for all `m n
: ℕ`, the `m`-th Taylor coefficient of `φ ^ n` at `0` satisfies `‖iteratedDeriv m (fun z ↦ (φ z) ^
n) 0 / m!‖ ≤ exp (-1 / 2 * ((1 + ρ) * n - m))`. -/
theorem exists_pos_norm_taylorCoeff_pow_le_exp {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hφ0 : φ 0 = 0) (hderiv : ‖deriv φ 0‖ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ m n : ℕ,
      ‖iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ)‖ ≤
        Real.exp (-(1 / 2 : ℝ) * ((1 + ρ) * (n : ℝ) - (m : ℝ))) := by
  let φ₁ : ℂ → ℂ := dslope φ 0
  have hφ₁_diff : DifferentiableOn ℂ φ₁ (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hφ.1
  have hmaps_cl : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (φ 0) 1) := by
    intro z hz; rw [hφ0]; exact ball_subset_closedBall (hφ.2 hz)
  have hφ₁_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ₁ z‖ < 1 := by
    intro z hz
    have hle : ‖φ₁ z‖ ≤ 1 := by
      simpa only [div_one] using norm_dslope_le_div_of_mapsTo_ball hφ.1 hmaps_cl hz
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have haff := affine_of_mapsTo_ball_of_norm_dslope_eq_div hφ.1 hmaps_cl hz
      (by simpa only [div_one] using heq)
    have hderiv_eq : deriv φ 0 = φ₁ z := by
      have hev : φ =ᶠ[𝓝 0] fun w : ℂ ↦ φ 0 + (w - 0) • φ₁ z :=
        eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1,
          isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), haff⟩
      rw [hev.deriv_eq]
      simp [sub_zero, smul_eq_mul]
    rw [hderiv_eq, heq] at hderiv
    exact lt_irrefl (1 : ℝ) hderiv
  let r : ℝ := Real.exp (-1 / 2 : ℝ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsphere_sub : Metric.sphere (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := sphere_subset_ball hr_lt
  have hne_sp : (Metric.sphere (0 : ℂ) r).Nonempty := ⟨(r : ℂ), by simp [hr_pos.le]⟩
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hne_sp
    (hφ₁_diff.continuousOn.norm.mono hsphere_sub)
  let M : ℝ := max ‖φ₁ zmax‖ (1 / 2 : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hM_lt : M < 1 := max_lt (hφ₁_lt zmax (hsphere_sub ‹_›)) (by norm_num)
  have hr_log_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt
  let ρ : ℝ := Real.log M / Real.log r
  have hρ_pos : 0 < ρ := div_pos_of_neg_of_neg (Real.log_neg hM_pos hM_lt) hr_log_neg
  have hrρ : r ^ ρ = M := by
    rw [Real.rpow_def_of_pos hr_pos, mul_div_cancel₀ _ hr_log_neg.ne, Real.exp_log hM_pos]
  have hbound_sp : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖φ₁ ζ‖ ≤ r ^ ρ := fun ζ hζ ↦ by
    rw [hrρ]; exact (hzmax hζ).trans (le_max_left _ _)
  refine ⟨ρ, hρ_pos, fun m n ↦ ?_⟩
  have hfac : (fun z : ℂ ↦ (φ z) ^ n) = fun z : ℂ ↦ z ^ n * (φ₁ z) ^ n := funext fun z ↦ by
    have hz : z * φ₁ z = φ z := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hφ0 z
    rw [← hz, mul_pow]
  rw [hfac]
  rcases lt_or_ge m n with hmn | hnm
  · have hg : DifferentiableOn ℂ (fun z : ℂ ↦ (φ₁ z) ^ n) (Metric.ball (0 : ℂ) 1) :=
      hφ₁_diff.pow n
    have hcg : ContDiffAt ℂ m (fun z : ℂ ↦ (φ₁ z) ^ n) 0 :=
      (hg.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
    have hzero : iteratedDeriv m (fun z : ℂ ↦ z ^ n * (φ₁ z) ^ n) 0 = 0 := by
      rw [iteratedDeriv_fun_mul (contDiffAt_fun_id.pow n) hcg]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hin : i ≠ n := by have := Finset.mem_range.mp hi; omega
      rw [iteratedDeriv_fun_pow_zero]
      simp only [hin, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul]
    rw [hzero, zero_div, norm_zero]
    exact (Real.exp_pos _).le
  · have hg : DifferentiableOn ℂ (fun z : ℂ ↦ (φ₁ z) ^ n) (Metric.ball (0 : ℂ) 1) :=
      hφ₁_diff.pow n
    have hcg : ContDiffAt ℂ m (fun z : ℂ ↦ (φ₁ z) ^ n) 0 :=
      (hg.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
    have hleib : iteratedDeriv m (fun z : ℂ ↦ z ^ n * (φ₁ z) ^ n) 0 =
        ((m.choose n * n.factorial : ℕ) : ℂ) *
          iteratedDeriv (m - n) (fun z : ℂ ↦ (φ₁ z) ^ n) 0 := by
      rw [iteratedDeriv_fun_mul (contDiffAt_fun_id.pow n) hcg,
        Finset.sum_eq_single n (fun i _ hin ↦ by
          rw [iteratedDeriv_fun_pow_zero]
          simp only [hin, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul])
          (fun hnmem ↦ absurd (Finset.mem_range.mpr (by omega)) hnmem),
        iteratedDeriv_fun_pow_zero]
      simp only [↓reduceIte]; push_cast; ring
    have hcoeff_eq : iteratedDeriv m (fun z : ℂ ↦ z ^ n * (φ₁ z) ^ n) 0 / (m.factorial : ℂ) =
        iteratedDeriv (m - n) (fun z : ℂ ↦ (φ₁ z) ^ n) 0 / ((m - n).factorial : ℂ) := by
      rw [hleib]
      have hdesc : m.choose n * n.factorial * (m - n).factorial = m.factorial := by
        simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hnm
      have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hmn_ne : ((m - n).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - n))
      rw [div_eq_div_iff hm_ne hmn_ne]
      have hdescC : ((m.choose n * n.factorial : ℕ) : ℂ) * ((m - n).factorial : ℂ) =
          (m.factorial : ℂ) := by exact_mod_cast hdesc
      calc
        ((m.choose n * n.factorial : ℕ) : ℂ) *
            iteratedDeriv (m - n) (fun z : ℂ ↦ (φ₁ z) ^ n) 0 * ((m - n).factorial : ℂ)
            = (((m.choose n * n.factorial : ℕ) : ℂ) * ((m - n).factorial : ℂ)) *
                iteratedDeriv (m - n) (fun z : ℂ ↦ (φ₁ z) ^ n) 0 := by ring
        _ = iteratedDeriv (m - n) (fun z : ℂ ↦ (φ₁ z) ^ n) 0 * (m.factorial : ℂ) := by
          rw [hdescC]; ring
    have hdiff_cl : DiffContOnCl ℂ (fun z : ℂ ↦ (φ₁ z) ^ n) (Metric.ball (0 : ℂ) r) :=
      (hg.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr_lt))).diffContOnCl
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (m - n) hr_pos
      hdiff_cl (C := (r ^ ρ) ^ n) fun ζ hζ ↦ by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbound_sp ζ hζ) n
    have hmn_pos : (0 : ℝ) < ((m - n).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m - n))
    rw [hcoeff_eq, norm_div, Complex.norm_natCast, div_le_iff₀ hmn_pos]
    calc
      ‖iteratedDeriv (m - n) (fun z : ℂ ↦ (φ₁ z) ^ n) 0‖
          ≤ ((m - n).factorial : ℝ) * (r ^ ρ) ^ n / r ^ (m - n) := hcauchy
      _ = ((r ^ ρ) ^ n / r ^ (m - n)) * ((m - n).factorial : ℝ) := by ring
      _ = Real.exp (-(1 / 2 : ℝ) * ((1 + ρ) * (n : ℝ) - (m : ℝ))) *
            ((m - n).factorial : ℝ) := by
          congr 1
          have hpow1 : (r ^ ρ) ^ n = Real.exp (-(1 / 2 : ℝ) * (ρ * (n : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
              Real.rpow_def_of_pos hr_pos, Real.log_exp]
            congr 1; ring
          have hpow2 : r ^ (m - n) = Real.exp (-(1 / 2 : ℝ) * ((m : ℝ) - (n : ℝ))) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, Real.log_exp,
              Nat.cast_sub hnm]
            congr 1; ring
          rw [hpow1, hpow2, ← Real.exp_sub]
          congr 1; ring

/-- Boundary Fourier coefficient exponential decay on $H^2(\mathbb{T})$. -/
theorem exists_pos_norm_fourierCoeff_pow_le_exp {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hφ0 : φ 0 = 0) (hderiv : ‖deriv φ 0‖ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ m n : ℕ,
      ‖fourierCoeff
        (WeightedHardySpace.hardySpaceIso
          (WeightedHardySpace.compositionCLM (fun _ : ℕ ↦ (1 : ℝ)) hφ
            (WeightedHardySpace.mapsToWeightedHardy_const_one hφ)
            (WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) n)) :
          MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) m‖ ≤
        Real.exp (-(1 / 2 : ℝ) * ((1 + ρ) * (n : ℝ) - (m : ℝ))) := by
  obtain ⟨ρ, hρ, hle⟩ := exists_pos_norm_taylorCoeff_pow_le_exp hφ hφ0 hderiv
  refine ⟨ρ, hρ, fun m n ↦ ?_⟩
  rw [WeightedHardySpace.fourierCoeff_hardySpaceIso,
    WeightedHardySpace.coeff_compositionCLM_monomial]
  exact hle m n

/-- Kacnel'son's lower-triangular diagonal similarity
theorem on any complex inner product space with a `ℕ`-indexed Hilbert basis `b`. -/
theorem existsUnique_kacnelson_diag_similarity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) (M : H →L[ℂ] H)
    (γ : ℕ → ℝ) (hγ_pos : ∀ j : ℕ, 0 < γ j) (hγ_mono : Monotone γ)
    (hM : ∀ m n : ℕ, m < n → ⟪b m, M (b n)⟫_ℂ = 0) :
    ∃! B : H →L[ℂ] H,
      (∀ m n : ℕ, ⟪b m, B (b n)⟫_ℂ = ((γ n / γ m : ℝ) : ℂ) * ⟪b m, M (b n)⟫_ℂ) ∧
        ‖B‖ ≤ ‖M‖ :=
  ⟨b.kacnelsonConjCLM M γ hγ_pos hγ_mono hM,
    ⟨b.inner_kacnelsonConjCLM_basis M γ hγ_pos hγ_mono hM,
      b.norm_kacnelsonConjCLM_le M γ hγ_pos hγ_mono hM⟩,
    fun B ⟨hB, _⟩ ↦ b.eq_kacnelsonConjCLM_of_inner_eq M γ hγ_pos hγ_mono hM B hB⟩

/-- Ordered diagonal similarity `D⁻¹ A D` on `ℓ²(ℕ, ℂ)` under the vanishing condition
`d m < d n → (A (lp.single 2 n 1)) m = 0`. -/
theorem existsUnique_ordered_diag_similarity
    (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (d : ℕ → ℝ)
    (hd : ∀ n : ℕ, 0 < d n) (hA : ∀ m n : ℕ, d m < d n → (A (lp.single 2 n 1)) m = 0) :
    ∃! B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ m n : ℕ, (B (lp.single 2 n 1)) m = ((d n / d m : ℝ) : ℂ) * (A (lp.single 2 n 1)) m) ∧
        ‖B‖ ≤ ‖A‖ :=
  ⟨lp.diagConjCLM A d hd hA,
    ⟨fun m n ↦ lp.diagConjCLM_single_apply A d hd hA n m, lp.norm_diagConjCLM_le A d hd hA⟩,
    fun B ⟨hB, _⟩ ↦ lp.eq_diagConjCLM_of_single_eq A d hd hA B hB⟩

/-- A sequence `β : ℕ → ℝ` is *weakly decreasing* if for every `δ > 0`
there exists `C > 0` such that `β m ≤ C * β n` whenever `m > (1 + δ) * n`. -/
def IsWeaklyDecreasing (β : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, (1 + δ) * (n : ℝ) < (m : ℝ) → β m ≤ C * β n

theorem isWeaklyDecreasing_def (β : ℕ → ℝ) :
    IsWeaklyDecreasing β = (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ m n : ℕ, (1 + δ) * (n : ℝ) < (m : ℝ) → β m ≤ C * β n) := rfl

@[simp, grind =] theorem isWeaklyDecreasing_iff {β : ℕ → ℝ} :
    IsWeaklyDecreasing β ↔ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ m n : ℕ, (1 + δ) * (n : ℝ) < (m : ℝ) → β m ≤ C * β n := Iff.rfl

/-- Every weakly decreasing sequence is bounded above. -/
theorem IsWeaklyDecreasing.bddAbove {β : ℕ → ℝ} (hβ : IsWeaklyDecreasing β) :
    BddAbove (Set.range β) := by
  obtain ⟨C, _, hle⟩ := hβ 1 zero_lt_one
  refine ⟨max (max (β 0) (β 1)) (max (β 2) (C * β 1)), ?_⟩
  rintro _ ⟨m, rfl⟩
  rcases le_or_gt m 2 with hm2 | hm3
  · interval_cases m
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · have hlt : (1 + (1 : ℝ)) * ((1 : ℕ) : ℝ) < (m : ℝ) := by
      have h2m : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hm3
      have h2 : (1 + (1 : ℝ)) * ((1 : ℕ) : ℝ) = 2 := by norm_num
      linarith
    exact (hle m 1 hlt).trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Every weakly decreasing sequence has polynomial growth. -/
theorem IsWeaklyDecreasing.hasPolynomialGrowth {β : ℕ → ℝ} (hβ : IsWeaklyDecreasing β) :
    HasPolynomialGrowth β := by
  obtain ⟨B, hB⟩ := hβ.bddAbove
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), 1, zero_lt_one, fun n hn1 ↦ ?_⟩
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  calc
    β n ≤ B := hB (Set.mem_range_self n)
    _ ≤ max B 1 := le_max_left _ _
    _ = max B 1 * (1 : ℝ) := (mul_one _).symm
    _ ≤ max B 1 * (n : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hn_one (le_trans zero_le_one (le_max_right _ _))

/-- Every essentially decreasing sequence is weakly decreasing. -/
theorem isWeaklyDecreasing_of_isEssentiallyDecreasing {β : ℕ → ℝ} (hβ : IsEssentiallyDecreasing β) :
    IsWeaklyDecreasing β := by
  obtain ⟨C, hC, hle⟩ := hβ
  refine fun δ hδ ↦ ⟨C, zero_lt_one.trans_le hC, fun m n hlt ↦ hle ?_⟩
  have hleR : (n : ℝ) ≤ (m : ℝ) := by
    have : (n : ℝ) ≤ (1 + δ) * (n : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith)
    linarith
  exact Nat.cast_le.mp hleR

/-- Positive witness: the constant-`1` Hardy weight is weakly decreasing. -/
theorem isWeaklyDecreasing_const_one : IsWeaklyDecreasing (fun _ : ℕ ↦ (1 : ℝ)) :=
  isWeaklyDecreasing_of_isEssentiallyDecreasing
    (Antitone.isEssentiallyDecreasing fun _ _ _ ↦ le_rfl)

/-- Negative witness: the Dirichlet weight $n \mapsto n + 1$ is not weakly decreasing. -/
theorem not_isWeaklyDecreasing_nat_succ :
    ¬ IsWeaklyDecreasing (fun n : ℕ ↦ (n : ℝ) + 1) := fun h ↦ by
  obtain ⟨B, hB⟩ := h.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hle : (n : ℝ) + 1 ≤ B := hB (Set.mem_range_self n)
  linarith

/-- Negative witness: boundedness of `evenOneOddInvSuccWeight` does not imply
`IsWeaklyDecreasing`. -/
theorem not_isWeaklyDecreasing_evenOneOddInvSuccWeight :
    ¬ IsWeaklyDecreasing evenOneOddInvSuccWeight := fun h ↦ by
  obtain ⟨C, _, hle⟩ := h (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have h4 : (1 + (1 / 2 : ℝ)) * (((2 * (k + 1) + 1 : ℕ) : ℝ)) <
      (((4 * (k + 1) + 2 : ℕ) : ℝ)) := by
    push_cast; linarith
  have hstep := hle (4 * (k + 1) + 2) (2 * (k + 1) + 1) h4
  have hev : evenOneOddInvSuccWeight (4 * (k + 1) + 2) = 1 := by
    rw [show 4 * (k + 1) + 2 = 2 * (2 * (k + 1) + 1) by ring, evenOneOddInvSuccWeight_two_mul]
  rw [hev, evenOneOddInvSuccWeight_two_mul_add_one, mul_one_div, le_div_iff₀ (by positivity),
    one_mul] at hstep
  push_cast at hstep
  linarith

private lemma isWeaklyDecreasing_ge_bound {β : ℕ → ℝ} (hβ : IsWeaklyDecreasing β)
    (hnonneg : ∀ n : ℕ, 0 ≤ β n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ m n : ℕ, (1 + δ) * (n : ℝ) ≤ (m : ℝ) → β m ≤ M * β n := by
  obtain ⟨C, _, hle⟩ := hβ (δ / 2) (half_pos hδ)
  refine ⟨max C 1, le_max_right _ _, fun m n hmn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rcases Nat.eq_zero_or_pos m with rfl | hm1
    · exact le_mul_of_one_le_left (hnonneg 0) (le_max_right _ _)
    · have hlt : (1 + δ / 2) * ((0 : ℕ) : ℝ) < (m : ℝ) := by
        simpa using (Nat.cast_pos.mpr hm1 : (0 : ℝ) < (m : ℝ))
      exact (hle m 0 hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnonneg 0))
  · have hlt : (1 + δ / 2) * (n : ℝ) < (m : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hhalf : (1 + δ / 2) * (n : ℝ) < (1 + δ) * (n : ℝ) := by nlinarith
      exact hhalf.trans_le hmn
    exact (hle m n hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnonneg n))

private noncomputable def hilbertSchmidtCols (M : ℕ → ℕ → ℂ)
    (hcol : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ M m n) 2)
    (hsum : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖M m n‖ ^ 2)) :
    lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2 :=
  let f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ ⟨fun m ↦ M m n, hcol n⟩
  have hf : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hsum.congr fun n ↦ ?_
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (f n)
    simp only [h2, Real.rpow_natCast] at hnorm ⊢
    exact hnorm.symm
  ⟨f, hf⟩

private noncomputable def hilbertSchmidtMatrixOp (M : ℕ → ℕ → ℂ)
    (hcol : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ M m n) 2)
    (hsum : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖M m n‖ ^ 2)) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))).columnOperator
    (hilbertSchmidtCols M hcol hsum)

private lemma hilbertSchmidtMatrixOp_single_apply (M : ℕ → ℕ → ℂ)
    (hcol : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ M m n) 2)
    (hsum : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖M m n‖ ^ 2)) (m n : ℕ) :
    (hilbertSchmidtMatrixOp M hcol hsum (lp.single 2 n 1)) m = M m n := by
  let b0 : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
  have hb0 : b0 n = lp.single 2 n (1 : ℂ) := by
    apply (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).injective
    simpa [b0] using b0.repr_self n
  rw [← hb0, hilbertSchmidtMatrixOp, b0.columnOperator_apply_self]
  rfl

private lemma summable_nat_pow_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-δ * (n : ℝ))) := by
  have hlt : ‖Real.exp (-δ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
  refine (summable_pow_mul_geometric_of_norm_lt_one k hlt).congr fun n ↦ ?_
  rw [← Real.exp_nat_mul]; ring_nf

private lemma card_Icc_floor_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ((Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ)))).card : ℝ) ≤ δ * (n : ℝ) + 1 := by
  rw [Nat.card_Icc]
  have hle_n : n ≤ Nat.floor ((1 + δ) * (n : ℝ)) :=
    Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hle_sub : n ≤ Nat.floor ((1 + δ) * (n : ℝ)) + 1 := hle_n.trans (Nat.le_succ _)
  have hfloor : (Nat.floor ((1 + δ) * (n : ℝ)) : ℝ) ≤ (1 + δ) * (n : ℝ) :=
    Nat.floor_le (by positivity)
  rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_one]
  linarith

private lemma summable_band_exp_sq {δ : ℝ} (hδ : 0 < δ) (mat : ℕ → ℕ → ℂ)
    (hvan : ∀ n m : ℕ, m ∉ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))) → mat m n = 0)
    (hbd : ∀ n m : ℕ, m ∈ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))) →
      ‖mat m n‖ ^ 2 ≤ Real.exp (-δ * (n : ℝ))) :
    Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖mat m n‖ ^ 2) := by
  have hdom : Summable (fun n : ℕ ↦ (δ * (n : ℝ) + 1) * Real.exp (-δ * (n : ℝ))) := by
    have h1 := (summable_nat_pow_mul_exp_neg hδ 1).mul_left δ
    have h2 := summable_nat_pow_mul_exp_neg hδ 0
    exact (h1.add h2).congr fun n ↦ by simp [pow_one, pow_zero]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ ?_) hdom
  rw [tsum_eq_sum (s := Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))))
    fun m hm ↦ by simp [hvan n m hm]]
  calc
    ∑ m ∈ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))), ‖mat m n‖ ^ 2
        ≤ ∑ _m ∈ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))), Real.exp (-δ * (n : ℝ)) :=
      Finset.sum_le_sum fun m hm ↦ hbd n m hm
    _ = ((Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ)))).card : ℝ) * Real.exp (-δ * (n : ℝ)) := by
      simp
    _ ≤ (δ * (n : ℝ) + 1) * Real.exp (-δ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (card_Icc_floor_le hδ n) (Real.exp_pos _).le

private lemma summable_weighted_band_exp_sq {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) (k : ℕ)
    (γ : ℕ → ℝ) (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hratio : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, γ m / γ n ≤ K * (n : ℝ) ^ k)
    (mat : ℕ → ℕ → ℂ)
    (hvan : ∀ n m : ℕ, m ∉ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))) → mat m n = 0)
    (hbd : ∀ n m : ℕ, m ∈ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))) →
      ‖mat m n‖ ^ 2 ≤ Real.exp (-δ * (n : ℝ))) :
    Summable (fun n : ℕ ↦
      ∑' m : ℕ, ‖((Real.sqrt (γ m) / Real.sqrt (γ n) : ℝ) : ℂ) * mat m n‖ ^ 2) := by
  have hdom1 : Summable (fun n : ℕ ↦ δ * ((n : ℝ) ^ (k + 1) * Real.exp (-δ * (n : ℝ)))) :=
    (summable_nat_pow_mul_exp_neg hδ (k + 1)).mul_left δ
  have hdom2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-δ * (n : ℝ))) :=
    summable_nat_pow_mul_exp_neg hδ k
  have hdom : Summable (fun n : ℕ ↦
      K * (δ * (n : ℝ) ^ (k + 1) * Real.exp (-δ * (n : ℝ)) +
        (n : ℝ) ^ k * Real.exp (-δ * (n : ℝ)))) :=
    ((hdom1.add hdom2).mul_left K).congr fun n ↦ by ring
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    (fun n0 ↦ ?_) ((summable_nat_add_iff 1).mpr hdom)
  let n := n0 + 1
  have hn1 : 1 ≤ n := by omega
  rw [tsum_eq_sum (s := Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))))
    fun m hm ↦ by rw [hvan n m hm, mul_zero, norm_zero, zero_pow two_ne_zero]]
  have hterm : ∀ m ∈ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))),
      ‖((Real.sqrt (γ m) / Real.sqrt (γ n) : ℝ) : ℂ) * mat m n‖ ^ 2 ≤
        K * (n : ℝ) ^ k * Real.exp (-δ * (n : ℝ)) := fun m hm ↦ by
    have hnorm : ‖((Real.sqrt (γ m) / Real.sqrt (γ n) : ℝ) : ℂ) * mat m n‖ ^ 2 =
        (γ m / γ n) * ‖mat m n‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
        Real.sq_sqrt (hγ_pos m).le, Real.sq_sqrt (hγ_pos n).le]
    rw [hnorm]
    exact mul_le_mul (hratio n hn1 m) (hbd n m hm) (sq_nonneg _)
      (mul_nonneg hK.le (pow_nonneg (Nat.cast_nonneg n) k))
  calc
    ∑ m ∈ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))),
        ‖((Real.sqrt (γ m) / Real.sqrt (γ n) : ℝ) : ℂ) * mat m n‖ ^ 2
        ≤ ∑ _m ∈ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))),
          K * (n : ℝ) ^ k * Real.exp (-δ * (n : ℝ)) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ)))).card : ℝ) *
          (K * (n : ℝ) ^ k * Real.exp (-δ * (n : ℝ))) := by simp
    _ ≤ (δ * (n : ℝ) + 1) * (K * (n : ℝ) ^ k * Real.exp (-δ * (n : ℝ))) :=
      mul_le_mul_of_nonneg_right (card_Icc_floor_le hδ n)
        (mul_nonneg (mul_nonneg hK.le (pow_nonneg (Nat.cast_nonneg n) k)) (Real.exp_pos _).le)
    _ = K * (δ * (n : ℝ) ^ (k + 1) * Real.exp (-δ * (n : ℝ)) +
          (n : ℝ) ^ k * Real.exp (-δ * (n : ℝ))) := by rw [pow_succ]; ring

/-- If `β` is a positive disc weight with polynomial decay (`Complex.HasPolynomialDecay β`) and
is weakly decreasing (`IsWeaklyDecreasing β`), then every holomorphic disc self-map `φ` fixing the
origin (`φ 0 = 0`) induces a bounded composition operator on `WeightedHardySpace β`. -/
theorem mapsToWeightedHardy_of_hasPolynomialDecay_of_isWeaklyDecreasing_of_map_zero
    {β : ℕ → ℝ} [IsDiscWeight β] (hdec : HasPolynomialDecay β) (hweak : IsWeaklyDecreasing β)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 = 0) :
    MapsToWeightedHardy β φ := by
  have hderiv_le : ‖deriv φ 0‖ ≤ 1 :=
    norm_deriv_le_one_of_mapsTo_ball hφ.1
      (fun z hz ↦ by rw [hφ0]; exact ball_subset_closedBall (hφ.2 hz)) zero_lt_one
  by_cases hderiv_eq : ‖deriv φ 0‖ = 1
  · have haff := affine_of_mapsTo_ball_of_norm_dslope_eq_div hφ.1
      (fun z hz ↦ by rw [hφ0]; exact ball_subset_closedBall (hφ.2 hz))
      (mem_ball_self zero_lt_one) (by simpa only [dslope_same, div_one] using hderiv_eq)
    let u : Circle := ⟨deriv φ 0, mem_sphere_zero_iff_norm.mpr hderiv_eq⟩
    have heq : Set.EqOn (fun z : ℂ ↦ (u : ℂ) * z) φ (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      have h1 := (haff hz).symm
      simpa [hφ0, sub_zero, smul_eq_mul, u, mul_comm z (deriv φ 0)] using h1
    exact (WeightedHardySpace.mapsToWeightedHardy_congr heq).mp
      (WeightedHardySpace.mapsToWeightedHardy_rotation β u)
  · have hderiv_lt : ‖deriv φ 0‖ < 1 := lt_of_le_of_ne hderiv_le hderiv_eq
    obtain ⟨ρ, hρ, hcoeff⟩ := exists_pos_norm_taylorCoeff_pow_le_exp hφ hφ0 hderiv_lt
    let δ : ℝ := ρ / 2
    have hδ : 0 < δ := half_pos hρ
    obtain ⟨M, h1M, hM⟩ := isWeaklyDecreasing_ge_bound hweak IsDiscWeight.nonneg hδ
    obtain ⟨B₀, hB₀⟩ := hweak.bddAbove
    have hbdd : BddAbove (Set.range β) := ⟨B₀, hB₀⟩
    let Bmax : ℝ := max B₀ 1
    have hBmax_pos : 0 < Bmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hβ_le_Bmax : ∀ n : ℕ, β n ≤ Bmax := fun n ↦
      (hB₀ (Set.mem_range_self n)).trans (le_max_left _ _)
    obtain ⟨c₀, hc₀, α, hα, hdec_bd⟩ := hdec
    let S_ge : ℕ → Set ℕ := fun n ↦ {k : ℕ | (1 + δ) * (n : ℝ) ≤ (k : ℝ)}
    have hS_ne : ∀ n : ℕ, (β '' S_ge n).Nonempty := fun n ↦
      ⟨β (Nat.ceil ((1 + δ) * (n : ℝ))), Nat.ceil ((1 + δ) * (n : ℝ)),
        show (1 + δ) * (n : ℝ) ≤ (Nat.ceil ((1 + δ) * (n : ℝ)) : ℝ) from Nat.le_ceil _, rfl⟩
    have hS_bdd : ∀ n : ℕ, BddAbove (β '' S_ge n) :=
      fun n ↦ BddAbove.mono (Set.image_subset_range _ _) hbdd
    let γ : ℕ → ℝ := fun n ↦ max (β n) (sSup (β '' S_ge n))
    have hβ_le_γ : ∀ n : ℕ, β n ≤ γ n := fun n ↦ le_max_left _ _
    have hγ_le_Mβ : ∀ n : ℕ, γ n ≤ M * β n := fun n ↦
      max_le (le_mul_of_one_le_left (IsDiscWeight.nonneg n) h1M)
        (csSup_le (hS_ne n) (by rintro _ ⟨k, hk, rfl⟩; exact hM k n hk))
    have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ (IsDiscWeight.pos n).trans_le (hβ_le_γ n)
    have hγ_disc : IsDiscWeight γ := by
      rw [Complex.isDiscWeight_iff_eventually_pow_le]
      refine ⟨hγ_pos, fun r hr ↦ ?_⟩
      filter_upwards [(Complex.isDiscWeight_iff_eventually_pow_le.mp
        ‹IsDiscWeight β›).2 r hr] with n hn
      exact hn.trans (hβ_le_γ n)
    have hγ_dec : ∀ m n : ℕ, (1 + δ) * (n : ℝ) ≤ (m : ℝ) → γ m ≤ γ n := fun m n hmn ↦ by
      have hm_mem : β m ≤ sSup (β '' S_ge n) := le_csSup (hS_bdd n) ⟨m, hmn, rfl⟩
      have hsup_le : sSup (β '' S_ge m) ≤ sSup (β '' S_ge n) := by
        refine csSup_le (hS_ne m) ?_
        rintro _ ⟨k, hk, rfl⟩
        exact le_csSup (hS_bdd n) ⟨k, hmn.trans ((le_mul_of_one_le_left (Nat.cast_nonneg m)
          (by linarith)).trans hk), rfl⟩
      exact max_le (hm_mem.trans (le_max_right _ _)) (hsup_le.trans (le_max_right _ _))
    let hmap₁ := WeightedHardySpace.mapsToWeightedHardy_const_one hφ
    let C₁ := WeightedHardySpace.compositionCLM (fun _ : ℕ ↦ (1 : ℝ)) hφ hmap₁
    let b₁ := WeightedHardySpace.hilbertBasis (fun _ : ℕ ↦ (1 : ℝ))
    let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := b₁.reprConjCLM C₁
    let a : ℕ → ℕ → ℂ := fun m n ↦ iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ)
    have hA_entry : ∀ m n : ℕ, (A (lp.single 2 n 1)) m = a m n := fun m n ↦ by
      rw [b₁.reprConjCLM_single_apply C₁ n m]
      simpa [b₁, C₁, a] using WeightedHardySpace.inner_hilbertBasis_compositionCLM
        (fun _ : ℕ ↦ (1 : ℝ)) hφ hmap₁ m n
    have ha_lt_zero : ∀ m n : ℕ, m < n → a m n = 0 := fun m n hmn ↦ by
      have hc := WeightedHardySpace.coeff_compositionCLM_monomial_eq_zero_of_lt
        (fun _ : ℕ ↦ (1 : ℝ)) hφ hmap₁ hφ0 hmn
      rwa [WeightedHardySpace.coeff_compositionCLM_monomial] at hc
    let m₁ : ℕ → ℕ → ℂ := fun m n ↦ if (m : ℝ) ≤ (1 + δ) * (n : ℝ) then a m n else 0
    let b₁Mat : ℕ → ℕ → ℂ := fun m n ↦ ((Real.sqrt (γ m) / Real.sqrt (γ n) : ℝ) : ℂ) * m₁ m n
    have hm₁_fin : ∀ n m : ℕ, m ∉ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))) →
        m₁ m n = 0 := fun n m hm ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with hlt | hgt
      · dsimp [m₁]; split_ifs
        · exact ha_lt_zero m n hlt
        · rfl
      · have hgtR : (1 + δ) * (n : ℝ) < (m : ℝ) :=
          lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
        simp only [m₁, not_le.mpr hgtR, ↓reduceIte]
    have hm₁_bd : ∀ n m : ℕ, m ∈ Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))) →
        ‖m₁ m n‖ ^ 2 ≤ Real.exp (-δ * (n : ℝ)) := fun n m hm ↦ by
      rw [Finset.mem_Icc] at hm
      have hm_le : (m : ℝ) ≤ (1 + δ) * (n : ℝ) :=
        (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by positivity))
      simp only [m₁, hm_le, ↓reduceIte]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcoeff m n) 2
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hρ_eq : ρ = 2 * δ := by dsimp [δ]; ring
      rw [hρ_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hm₁_col : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ m₁ m n) 2 := fun n ↦ by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      exact summable_of_ne_finset_zero (s := Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))))
        fun m hm ↦ by simp [hm₁_fin n m hm]
    have hb₁_col : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ b₁Mat m n) 2 := fun n ↦ by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      exact summable_of_ne_finset_zero (s := Finset.Icc n (Nat.floor ((1 + δ) * (n : ℝ))))
        fun m hm ↦ by simp [b₁Mat, hm₁_fin n m hm]
    have hm₁_sum : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖m₁ m n‖ ^ 2) :=
      summable_band_exp_sq hδ m₁ hm₁_fin hm₁_bd
    obtain ⟨k, hk⟩ := exists_nat_ge α
    let K : ℝ := M * Bmax / c₀
    have hK_pos : 0 < K := by positivity
    have hratio : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, γ m / γ n ≤ K * (n : ℝ) ^ k := fun n hn1 m ↦ by
      have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
      have hγn_lo : c₀ * (n : ℝ) ^ (-α) ≤ γ n := (hdec_bd n hn1).trans (hβ_le_γ n)
      have hγm_hi : γ m ≤ M * Bmax := (hγ_le_Mβ m).trans
        (mul_le_mul_of_nonneg_left (hβ_le_Bmax m) (zero_le_one.trans h1M))
      have hpow_le : (n : ℝ) ^ α ≤ (n : ℝ) ^ k := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn_one hk
      have hinv_le : (γ n)⁻¹ ≤ c₀⁻¹ * (n : ℝ) ^ k := by
        have hc_pow : c₀ * ((n : ℝ) ^ k)⁻¹ ≤ c₀ * (n : ℝ) ^ (-α) := by
          refine mul_le_mul_of_nonneg_left ?_ hc₀.le
          rw [Real.rpow_neg hn_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos α) hpow_le
        have hinv := inv_anti₀ (mul_pos hc₀ (inv_pos.mpr (pow_pos hn_pos k))) (hc_pow.trans hγn_lo)
        simpa [mul_inv, inv_inv, mul_comm] using hinv
      calc
        γ m / γ n = γ m * (γ n)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (M * Bmax) * (c₀⁻¹ * (n : ℝ) ^ k) :=
          mul_le_mul hγm_hi hinv_le (inv_nonneg.mpr (hγ_pos n).le)
            (mul_nonneg (zero_le_one.trans h1M) hBmax_pos.le)
        _ = K * (n : ℝ) ^ k := by dsimp [K]; ring
    have hb₁_sum : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖b₁Mat m n‖ ^ 2) :=
      summable_weighted_band_exp_sq hδ hK_pos k γ hγ_pos hratio m₁ hm₁_fin hm₁_bd
    let A₁ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      hilbertSchmidtMatrixOp m₁ hm₁_col hm₁_sum
    let B₁ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      hilbertSchmidtMatrixOp b₁Mat hb₁_col hb₁_sum
    let A₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := A - A₁
    let d : ℕ → ℝ := fun n ↦ (Real.sqrt (γ n))⁻¹
    have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hγ_pos n))
    have hA₂_van : ∀ m n : ℕ, d m < d n → (A₂ (lp.single 2 n 1)) m = 0 := by
      intro m n hlt
      have hγ_lt : γ n < γ m := by
        have hsqrt_lt : Real.sqrt (γ n) < Real.sqrt (γ m) :=
          (inv_lt_inv₀ (Real.sqrt_pos.mpr (hγ_pos m)) (Real.sqrt_pos.mpr (hγ_pos n))).mp hlt
        calc
          γ n = (Real.sqrt (γ n)) ^ 2 := (Real.sq_sqrt (hγ_pos n).le).symm
          _ < (Real.sqrt (γ m)) ^ 2 := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
          _ = γ m := Real.sq_sqrt (hγ_pos m).le
      have hmn_le : (m : ℝ) ≤ (1 + δ) * (n : ℝ) :=
        le_of_lt (lt_of_not_ge fun hge ↦ (hγ_dec m n hge).not_gt hγ_lt)
      change (A (lp.single 2 n 1)) m - (A₁ (lp.single 2 n 1)) m = 0
      rw [hA_entry m n, hilbertSchmidtMatrixOp_single_apply m₁ hm₁_col hm₁_sum m n]
      simp only [m₁, hmn_le, ↓reduceIte, sub_self]
    let B₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.diagConjCLM A₂ d hd_pos hA₂_van
    let B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := B₁ + B₂
    have hB_entry : ∀ m n : ℕ, (B (lp.single 2 n 1)) m =
        ((Real.sqrt (γ m) / Real.sqrt (γ n) : ℝ) : ℂ) * a m n := fun m n ↦ by
      change (B₁ (lp.single 2 n 1)) m + (B₂ (lp.single 2 n 1)) m = _
      rw [hilbertSchmidtMatrixOp_single_apply b₁Mat hb₁_col hb₁_sum m n,
        lp.diagConjCLM_single_apply A₂ d hd_pos hA₂_van n m]
      have hdn_div_dm : d n / d m = Real.sqrt (γ m) / Real.sqrt (γ n) := by
        dsimp [d]; rw [div_eq_mul_inv, inv_inv, inv_mul_eq_div]
      change ((Real.sqrt (γ m) / Real.sqrt (γ n) : ℝ) : ℂ) * m₁ m n +
          ((d n / d m : ℝ) : ℂ) * ((A (lp.single 2 n 1)) m - (A₁ (lp.single 2 n 1)) m) =
        ((Real.sqrt (γ m) / Real.sqrt (γ n) : ℝ) : ℂ) * a m n
      rw [hdn_div_dm, hA_entry m n, hilbertSchmidtMatrixOp_single_apply m₁ hm₁_col hm₁_sum m n]
      ring
    let bγ := WeightedHardySpace.hilbertBasis γ
    let T : WeightedHardySpace γ →L[ℂ] WeightedHardySpace γ :=
      bγ.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L B ∘L
        bγ.repr.toLinearIsometry.toContinuousLinearMap
    have hT_coeff : ∀ n m : ℕ, (T (WeightedHardySpace.monomial γ n)).coeff m = a m n := by
      intro n m
      have hsqn : (Real.sqrt (γ n) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ_pos n)).ne'
      have hsqm : (Real.sqrt (γ m) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ_pos m)).ne'
      have hmon : WeightedHardySpace.monomial γ n = (Real.sqrt (γ n) : ℂ) • bγ n := by
        rw [WeightedHardySpace.hilbertBasis_apply, smul_smul, mul_inv_cancel₀ hsqn, one_smul]
      change (bγ.repr.symm (B (bγ.repr (WeightedHardySpace.monomial γ n)))).coeff m = a m n
      rw [hmon, map_smul, bγ.repr_self, map_smul, map_smul,
        WeightedHardySpace.coeff_smul, WeightedHardySpace.hilbertBasis_repr,
        WeightedHardySpace.coeff_weightedEll2Iso_symm, hB_entry m n, Complex.ofReal_div]
      field_simp [hsqn, hsqm]
    have hT_mono : ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
        T (WeightedHardySpace.monomial γ n) z = (φ z) ^ n := fun n z hz ↦ by
      have hφn : DifferentiableOn ℂ (fun w : ℂ ↦ (φ w) ^ n) (Metric.ball (0 : ℂ) 1) :=
        hφ.1.pow n
      rw [(T (WeightedHardySpace.monomial γ n)).apply_of_mem hz,
        ← Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) hz hφn]
      exact tsum_congr fun m ↦ by
        rw [hT_coeff n m]; dsimp [a]; rw [div_eq_inv_mul, sub_zero, mul_comm]
    have hT_apply : ∀ (f : WeightedHardySpace γ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
        T f z = f (φ z) := fun f z hz ↦ by
      have hs1 := ((WeightedHardySpace.evalCLM γ hz).comp T).hasSum
        (WeightedHardySpace.hasSum_coeff_smul_monomial f)
      have hs2 := f.hasSum_coeff_mul_pow (hφ.2 hz)
      simpa only [ContinuousLinearMap.comp_apply, WeightedHardySpace.evalCLM_apply] using
        hs1.unique (hs2.congr_fun fun n ↦ by
          change (WeightedHardySpace.evalCLM γ hz)
            (T (f.coeff n • WeightedHardySpace.monomial γ n)) = f.coeff n * (φ z) ^ n
          rw [map_smul, map_smul, WeightedHardySpace.evalCLM_apply, hT_mono n hz, smul_eq_mul])
    have hmapγ : @MapsToWeightedHardy γ hγ_disc φ := fun f ↦
      ⟨T f, fun z hz ↦ hT_apply f hz⟩
    let J₁ := @WeightedHardySpace.inclusionCLM β γ ‹IsDiscWeight β› hγ_disc 1
      (fun n ↦ by simpa using hβ_le_γ n)
    let J₂ := @WeightedHardySpace.inclusionCLM γ β hγ_disc ‹IsDiscWeight β› M hγ_le_Mβ
    intro f
    obtain ⟨g, hg⟩ := hmapγ (J₂ f)
    refine ⟨J₁ g, fun z hz ↦ ?_⟩
    rw [@WeightedHardySpace.inclusionCLM_apply _ _ _ _ _ (fun n ↦ by simpa using hβ_le_γ n) g z,
      hg hz, Function.comp_apply,
      @WeightedHardySpace.inclusionCLM_apply _ _ _ _ _ hγ_le_Mβ f (φ z)]
    rfl

/-! ### Section 3: Bounded Weakly Decreasing Non-Essentially-Decreasing Weight -/

private lemma six_le_factorial_of_three_le {k : ℕ} (hk : 3 ≤ k) : 6 ≤ k.factorial :=
  (by decide : 6 ≤ Nat.factorial 3).trans (Nat.factorial_le hk)

private lemma exists_factorial_interval {n : ℕ} (hn : 6 < n) :
    ∃ k : ℕ, 3 ≤ k ∧ k.factorial < n ∧ n ≤ (k + 1).factorial := by
  have hex : ∃ k : ℕ, n ≤ (k + 1).factorial :=
    ⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩
  let k := Nat.find hex
  have hk_le : n ≤ (k + 1).factorial := Nat.find_spec hex
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k + 1 ≤ 3 := by omega
    have hle6 : (k + 1).factorial ≤ 6 := (Nat.factorial_le hk2).trans (by decide)
    omega
  have hk_lt : k.factorial < n := by
    have hmin := Nat.find_min hex (m := k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hmin
    exact not_le.mp hmin
  exact ⟨k, hk3, hk_lt, hk_le⟩

/-- Explicit weakly decreasing weight sequence: $\beta_n = 1$ for $n \le 3!$,
$\beta_n = 1 / (k + 1)!$ at $n = (k + 1)! - 1$ ($k \ge 3$), and $\beta_n = 1 / k!$ for
$k! < n \le (k + 1)! - 2$ and $n = (k + 1)!$. -/
def weaklyDecreasingNonEDWeight (n : ℕ) : ℝ :=
  if n ≤ 6 then 1
  else
    let k := Nat.find (⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩ :
      ∃ k : ℕ, n ≤ (k + 1).factorial)
    if n = (k + 1).factorial - 1 then (((k + 1).factorial : ℝ))⁻¹
    else ((k.factorial : ℝ))⁻¹

theorem weaklyDecreasingNonEDWeight_def (n : ℕ) :
    weaklyDecreasingNonEDWeight n =
      if n ≤ 6 then 1
      else
        let k := Nat.find (⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩ :
          ∃ k : ℕ, n ≤ (k + 1).factorial)
        if n = (k + 1).factorial - 1 then (((k + 1).factorial : ℝ))⁻¹
        else ((k.factorial : ℝ))⁻¹ := rfl

@[simp, grind =] theorem weaklyDecreasingNonEDWeight_of_le_six {n : ℕ} (hn : n ≤ 6) :
    weaklyDecreasingNonEDWeight n = 1 := by simp [weaklyDecreasingNonEDWeight, hn]

private lemma find_eq_of_factorial_lt_of_le {n k : ℕ} (hk₁ : k.factorial < n)
    (hk₂ : n ≤ (k + 1).factorial) :
    Nat.find (⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩ :
      ∃ j : ℕ, n ≤ (j + 1).factorial) = k := by
  let hex : ∃ j : ℕ, n ≤ (j + 1).factorial :=
    ⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩
  set m := Nat.find hex
  have hm_le : n ≤ (m + 1).factorial := Nat.find_spec hex
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0] at hm_le
    simp only [Nat.zero_add, Nat.factorial_one] at hm_le
    have h1 : 1 ≤ k.factorial := Nat.factorial_pos k
    omega
  have hm_lt : m.factorial < n := by
    have hmin := Nat.find_min hex (m := m - 1) (by omega)
    rw [Nat.sub_add_cancel hm_pos] at hmin
    exact not_le.mp hmin
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.factorial_le (by omega : m + 1 ≤ k); omega
  · have := Nat.factorial_le (by omega : k + 1 ≤ m); omega

@[simp] theorem weaklyDecreasingNonEDWeight_factorial_sub_one {k : ℕ} (hk : 3 ≤ k) :
    weaklyDecreasingNonEDWeight ((k + 1).factorial - 1) = (((k + 1).factorial : ℝ))⁻¹ := by
  have hk_ge6 : 6 ≤ k.factorial := six_le_factorial_of_three_le hk
  have hfac_ge4 : 4 * k.factorial ≤ (k + 1).factorial := by
    rw [Nat.factorial_succ]; exact Nat.mul_le_mul_right _ (by omega)
  have hk_lt : k.factorial < (k + 1).factorial - 1 := by omega
  have h6 : 6 < (k + 1).factorial - 1 := by omega
  have hfind := find_eq_of_factorial_lt_of_le hk_lt (Nat.sub_le _ 1)
  simp only [weaklyDecreasingNonEDWeight, not_le.mpr h6, ↓reduceIte, hfind]

theorem weaklyDecreasingNonEDWeight_of_factorial_lt_of_le_of_ne {k n : ℕ} (hk : 3 ≤ k)
    (hk₁ : k.factorial < n) (hk₂ : n ≤ (k + 1).factorial) (hne : n ≠ (k + 1).factorial - 1) :
    weaklyDecreasingNonEDWeight n = ((k.factorial : ℝ))⁻¹ := by
  have hk_ge6 : 6 ≤ k.factorial := six_le_factorial_of_three_le hk
  have h6 : 6 < n := by omega
  have hfind := find_eq_of_factorial_lt_of_le hk₁ hk₂
  simp only [weaklyDecreasingNonEDWeight, not_le.mpr h6, ↓reduceIte, hfind, hne]

theorem weaklyDecreasingNonEDWeight_pos (n : ℕ) : 0 < weaklyDecreasingNonEDWeight n := by
  dsimp [weaklyDecreasingNonEDWeight]; split_ifs <;> positivity

theorem weaklyDecreasingNonEDWeight_le_one (n : ℕ) : weaklyDecreasingNonEDWeight n ≤ 1 := by
  dsimp [weaklyDecreasingNonEDWeight]
  split_ifs
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)

/-- `weaklyDecreasingNonEDWeight` is bounded above by `1`. -/
theorem bddAbove_range_weaklyDecreasingNonEDWeight :
    BddAbove (Set.range weaklyDecreasingNonEDWeight) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact weaklyDecreasingNonEDWeight_le_one n⟩

/-- `weaklyDecreasingNonEDWeight` has polynomial decay (`1 / (2 * n) ≤ β n` for `n ≥ 1`). -/
theorem hasPolynomialDecay_weaklyDecreasingNonEDWeight :
    HasPolynomialDecay weaklyDecreasingNonEDWeight := by
  refine ⟨1 / 2, by norm_num, 1, zero_lt_one, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.rpow_neg hn_pos.le, Real.rpow_one]
  by_cases hn6 : n ≤ 6
  · rw [weaklyDecreasingNonEDWeight_of_le_six hn6]
    have h1n : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
    linarith
  · obtain ⟨k, hk3, hk₁, hk₂⟩ := exists_factorial_interval (not_le.mp hn6)
    by_cases hsub : n = (k + 1).factorial - 1
    · subst hsub
      rw [weaklyDecreasingNonEDWeight_factorial_sub_one hk3]
      have hk4 : 24 ≤ (k + 1).factorial :=
        (by decide : 24 ≤ Nat.factorial 4).trans (Nat.factorial_le (by omega))
      have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hn_eq : (((k + 1).factorial - 1 : ℕ) : ℝ) = ((k + 1).factorial : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h24 : (24 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast hk4
      have h2 : ((k + 1).factorial : ℝ) ≤ 2 * (((k + 1).factorial - 1 : ℕ) : ℝ) := by linarith
      have hinv := inv_anti₀ hfac_pos h2
      rw [mul_inv] at hinv
      simpa [one_div, mul_comm] using hinv
    · rw [weaklyDecreasingNonEDWeight_of_factorial_lt_of_le_of_ne hk3 hk₁ hk₂ hsub]
      have hinv : (n : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by exact_mod_cast hk₁.le)
      linarith [(by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]

/-- `weaklyDecreasingNonEDWeight` is a positive disc weight. -/
theorem isDiscWeight_weaklyDecreasingNonEDWeight : IsDiscWeight weaklyDecreasingNonEDWeight :=
  hasPolynomialDecay_weaklyDecreasingNonEDWeight.isDiscWeight weaklyDecreasingNonEDWeight_pos

/-- `weaklyDecreasingNonEDWeight` is not essentially decreasing. -/
theorem not_isEssentiallyDecreasing_weaklyDecreasingNonEDWeight :
    ¬ IsEssentiallyDecreasing weaklyDecreasingNonEDWeight := fun h ↦ by
  obtain ⟨C, _, hle⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let k' := max k 3
  have hk3 : 3 ≤ k' := le_max_right _ _
  have hk_ge6 : 6 ≤ k'.factorial := six_le_factorial_of_three_le hk3
  have hfac_succ : (k' + 1).factorial = (k' + 1) * k'.factorial := Nat.factorial_succ k'
  have hk_lt : k'.factorial < (k' + 1).factorial := by
    rw [hfac_succ]; exact lt_mul_of_one_lt_left (Nat.factorial_pos k') (by omega)
  have hnm : (k' + 1).factorial - 1 ≤ (k' + 1).factorial := Nat.sub_le _ 1
  have hstep := hle hnm
  have hne : (k' + 1).factorial ≠ (k' + 1).factorial - 1 := by omega
  rw [weaklyDecreasingNonEDWeight_factorial_sub_one hk3,
    weaklyDecreasingNonEDWeight_of_factorial_lt_of_le_of_ne hk3 hk_lt le_rfl hne,
    hfac_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, ← mul_assoc] at hstep
  have hstep' : 1 * (k'.factorial : ℝ)⁻¹ ≤ C * ((k' : ℝ) + 1)⁻¹ * (k'.factorial : ℝ)⁻¹ := by
    simpa only [one_mul] using hstep
  have hfac_pos : (0 : ℝ) < (k'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k')
  have hk1_pos : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
  have h1 : 1 ≤ C * ((k' : ℝ) + 1)⁻¹ := le_of_mul_le_mul_right hstep' (inv_pos.mpr hfac_pos)
  have h2 : (k' : ℝ) + 1 ≤ C := by rwa [← div_eq_mul_inv, le_div_iff₀ hk1_pos, one_mul] at h1
  have hk'_gt : C < (k' : ℝ) + 1 :=
    lt_of_lt_of_le hk (by exact_mod_cast (le_max_left k 3).trans (Nat.le_succ k'))
  linarith

/-- `weaklyDecreasingNonEDWeight` is not slowly oscillating. -/
theorem not_isSlowlyOscillating_weaklyDecreasingNonEDWeight :
    ¬ IsSlowlyOscillating weaklyDecreasingNonEDWeight := fun h ↦ by
  obtain ⟨c, _, hc0, _, _, hbd⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹
  let k' := max k 3
  have hk3 : 3 ≤ k' := le_max_right _ _
  have hk_ge6 : 6 ≤ k'.factorial := six_le_factorial_of_three_le hk3
  have hfac_succ : (k' + 1).factorial = (k' + 1) * k'.factorial := Nat.factorial_succ k'
  have hk_lt : k'.factorial < (k' + 1).factorial := by
    rw [hfac_succ]; exact lt_mul_of_one_lt_left (Nat.factorial_pos k') (by omega)
  have hne : (k' + 1).factorial ≠ (k' + 1).factorial - 1 := by omega
  have hlo : ((k' + 1).factorial : ℝ) / 2 ≤ (((k' + 1).factorial - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ (k' + 1).factorial), Nat.cast_one]
    have : (24 : ℝ) ≤ ((k' + 1).factorial : ℝ) := by
      exact_mod_cast (by decide : 24 ≤ Nat.factorial 4).trans (Nat.factorial_le (by omega))
    linarith
  have hhi : (((k' + 1).factorial - 1 : ℕ) : ℝ) ≤ 2 * ((k' + 1).factorial : ℝ) := by
    have : (k' + 1).factorial - 1 ≤ 2 * (k' + 1).factorial := by omega
    exact_mod_cast this
  have hstep := (hbd ((k' + 1).factorial - 1) (k' + 1).factorial hlo hhi).1
  rw [weaklyDecreasingNonEDWeight_factorial_sub_one hk3,
    weaklyDecreasingNonEDWeight_of_factorial_lt_of_le_of_ne hk3 hk_lt le_rfl hne,
    hfac_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, inv_div_inv, mul_comm ((k' : ℝ) + 1),
    ← div_div, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')), one_div] at hstep
  have hc_lt : c⁻¹ < (k' : ℝ) + 1 :=
    lt_of_lt_of_le hk (by exact_mod_cast (le_max_left k 3).trans (Nat.le_succ k'))
  have hlt : ((k' : ℝ) + 1)⁻¹ < c := by
    simpa only [inv_inv] using
      (inv_lt_inv₀ (by positivity : (0 : ℝ) < (k' : ℝ) + 1) (inv_pos.mpr hc0)).mpr hc_lt
  linarith

private lemma weaklyDecreasingNonEDWeight_antitone_two_step {m n : ℕ} (hnm : n + 2 ≤ m) :
    weaklyDecreasingNonEDWeight m ≤ weaklyDecreasingNonEDWeight n := by
  by_cases hn6 : n ≤ 6
  · rw [weaklyDecreasingNonEDWeight_of_le_six hn6]
    exact weaklyDecreasingNonEDWeight_le_one m
  · obtain ⟨k, hk3, hk₁, hk₂⟩ := exists_factorial_interval (not_le.mp hn6)
    have hm6 : 6 < m := by have := not_le.mp hn6; omega
    obtain ⟨j, hj3, hj₁, hj₂⟩ := exists_factorial_interval hm6
    have hwm_le : weaklyDecreasingNonEDWeight m ≤ ((j.factorial : ℝ))⁻¹ := by
      by_cases hm_sub : m = (j + 1).factorial - 1
      · rw [hm_sub, weaklyDecreasingNonEDWeight_factorial_sub_one hj3]
        exact inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))
          (by exact_mod_cast Nat.factorial_le (Nat.le_succ j))
      · rw [weaklyDecreasingNonEDWeight_of_factorial_lt_of_le_of_ne hj3 hj₁ hj₂ hm_sub]
    by_cases hn_sub : n = (k + 1).factorial - 1
    · rw [hn_sub, weaklyDecreasingNonEDWeight_factorial_sub_one hk3]
      have hk1_lt_m : (k + 1).factorial < m := by omega
      have hkj : k + 1 ≤ j := by
        by_contra hlt
        have := Nat.factorial_le (by omega : j + 1 ≤ k + 1)
        omega
      exact hwm_le.trans (inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))
        (by exact_mod_cast Nat.factorial_le hkj))
    · rw [weaklyDecreasingNonEDWeight_of_factorial_lt_of_le_of_ne hk3 hk₁ hk₂ hn_sub]
      have hkj : k ≤ j := by
        by_contra hlt
        have := Nat.factorial_le (by omega : j + 1 ≤ k)
        omega
      exact hwm_le.trans (inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))
        (by exact_mod_cast Nat.factorial_le hkj))

/-- `weaklyDecreasingNonEDWeight` is weakly decreasing. -/
theorem isWeaklyDecreasing_weaklyDecreasingNonEDWeight :
    IsWeaklyDecreasing weaklyDecreasingNonEDWeight := by
  intro δ hδ
  let N : ℕ := Nat.ceil (2 / δ) + 1
  have hN : 2 ≤ δ * (N : ℝ) := by
    have h1 : 2 / δ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (2 / δ)))
    exact (div_le_iff₀ hδ).mp h1 |>.trans_eq (mul_comm _ _)
  let S : Finset ℕ := Finset.range (N + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let C : ℝ := S.sup' hS_ne fun n ↦ (weaklyDecreasingNonEDWeight n)⁻¹
  have hC_pos : 0 < C := by
    have h0 : 1 ≤ C := by
      simpa using Finset.le_sup' (fun n ↦ (weaklyDecreasingNonEDWeight n)⁻¹)
        (Finset.mem_range.mpr (Nat.succ_pos N) : 0 ∈ S)
    linarith
  refine ⟨C, hC_pos, fun m n hlt ↦ ?_⟩
  by_cases hnN : N ≤ n
  · have hm_ge : n + 2 ≤ m := by
      have hn_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      have h2_le : (n : ℝ) + 2 < (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_le hδ.le
        linarith
      have hlt_nat : n + 2 < m := by exact_mod_cast h2_le
      omega
    have h1C : 1 ≤ C := by
      simpa using Finset.le_sup' (fun k ↦ (weaklyDecreasingNonEDWeight k)⁻¹)
        (Finset.mem_range.mpr (Nat.succ_pos N) : 0 ∈ S)
    exact (weaklyDecreasingNonEDWeight_antitone_two_step hm_ge).trans
      (le_mul_of_one_le_left (weaklyDecreasingNonEDWeight_pos n).le h1C)
  · have hn_mem : n ∈ S := Finset.mem_range.mpr (by omega)
    have hinv_le : (weaklyDecreasingNonEDWeight n)⁻¹ ≤ C :=
      Finset.le_sup' (fun k ↦ (weaklyDecreasingNonEDWeight k)⁻¹) hn_mem
    have hmul : 1 ≤ C * weaklyDecreasingNonEDWeight n := by
      calc
        1 = (weaklyDecreasingNonEDWeight n)⁻¹ * weaklyDecreasingNonEDWeight n :=
          (inv_mul_cancel₀ (weaklyDecreasingNonEDWeight_pos n).ne').symm
        _ ≤ C * weaklyDecreasingNonEDWeight n :=
          mul_le_mul_of_nonneg_right hinv_le (weaklyDecreasingNonEDWeight_pos n).le
    exact (weaklyDecreasingNonEDWeight_le_one m).trans hmul

/-- Separation witness: `weaklyDecreasingNonEDWeight` is a bounded disc
weight with polynomial decay and growth that is not essentially decreasing, yet every
origin-fixing holomorphic disc self-map induces a bounded composition operator on
`WeightedHardySpace weaklyDecreasingNonEDWeight` — hence with unbounded operator norms
$\sup_{\varphi(0) = 0} \|C_\varphi\| = +\infty$. -/
theorem exists_weaklyDecreasingNonEDWeight_witness :
    ∃ (β : ℕ → ℝ) (hdisc : IsDiscWeight β),
      BddAbove (Set.range β) ∧ HasPolynomialDecay β ∧ HasPolynomialGrowth β ∧
        ¬ IsEssentiallyDecreasing β ∧
        (∀ φ : ℂ → ℂ, IsDiscSelfMap φ → φ 0 = 0 → @MapsToWeightedHardy β hdisc φ) ∧
        ∀ M : ℝ, ∃ (φ : ℂ → ℂ) (hφ : IsNonconstantDiscSymbol φ), φ 0 = 0 ∧
          ∀ hmap : @MapsToWeightedHardy β hdisc φ,
            M < ‖@WeightedHardySpace.compositionCLM β hdisc φ hφ.1 hmap‖ := by
  let hdisc := isDiscWeight_weaklyDecreasingNonEDWeight
  have h_all : ∀ φ : ℂ → ℂ, IsDiscSelfMap φ → φ 0 = 0 → @MapsToWeightedHardy _ hdisc φ :=
    fun φ hφ hφ0 ↦ @mapsToWeightedHardy_of_hasPolynomialDecay_of_isWeaklyDecreasing_of_map_zero
      _ hdisc hasPolynomialDecay_weaklyDecreasingNonEDWeight
      isWeaklyDecreasing_weaklyDecreasingNonEDWeight φ hφ hφ0
  exact ⟨weaklyDecreasingNonEDWeight, hdisc,
    bddAbove_range_weaklyDecreasingNonEDWeight,
    hasPolynomialDecay_weaklyDecreasingNonEDWeight,
    isWeaklyDecreasing_weaklyDecreasingNonEDWeight.hasPolynomialGrowth,
    not_isEssentiallyDecreasing_weaklyDecreasingNonEDWeight,
    h_all,
    @exists_norm_compositionCLM_gt_of_not_isEssentiallyDecreasing _ hdisc
      not_isEssentiallyDecreasing_weaklyDecreasingNonEDWeight
      fun φ hφ hφ0 ↦ h_all φ hφ.1 hφ0⟩

end Papers.arxiv_2312_03482
