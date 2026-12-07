module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulo Queiroz, João P. Vilela, Edmundo
   Monteiro, "Computation-Limited Signals: A Channel Capacity Regime Constrained by
   Computational Complexity", arXiv:2310.05794 (v3), https://arxiv.org/abs/2310.05794v3, DOI:
   https://doi.org/10.1109/LCOMM.2024.3417711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05794.Asymptotics
public import Papers.arxiv_2310_05794.Throughput

/-!
# Computation-Limited Signals and the Condition of Scalability

This module formalizes Section IV ("Computation-Limited Signals") of Queiroz, Vilela, and
Monteiro, *Computation-Limited Signals: A Channel Capacity Regime Constrained by Computational
Complexity* (`arXiv:2310.05794v3`), covering:

1. **Section IV-A (`\label{subsec:algcapacity}`, `\eqref{eq:scc1}`)**: The spectro-computational
   (SC) algorithmic capacity $SC_C(W) = B_{\max}(W)/\mathcal{L}(W)$, pointwise and asymptotic
   upper-bound relations $SC_R(W) = O(SC_C(W))$ (for both normalized and unnormalized SC
   throughput, and in both Mathlib's `=O` and the paper's limit-based sense), and fixed-SNR
   linear maximum bit growth $B_{\max}(W) = \Theta(C) = c W$.
2. **Section IV-B**:
   - **Condition of Scalability (`\label{def:conditionscalability}`,
     `\eqref{eq:conditionscalability}`)**: Proof that normalized and unnormalized SC throughput
     nullify as $W \to \infty$ unless $B(W) = \Omega(T(W))$, including both the general
     bounded/sublinear-$T_{\mathrm{sym}}$ form and the fixed-SNR Shannon specialization.
   - **Comp-Limited Signal Regime**: Definition of `IsCompLimited` via
     $\lim_{W \to l} SC_C(W) = 0$, equivalent asymptotic characterizations, vanishing throughput for
     any compliant fixed-hardware implementation, and the unbounded processor-rate requirement
     $\mathcal{I}(W) \to \infty$ needed to sustain a positive throughput floor.

## Main declarations

* `Papers.arxiv_2310_05794.scCapacity`: SC algorithmic capacity
  $SC_C(W) = B_{\max}(W)/\mathcal{L}(W)$.
* `Papers.arxiv_2310_05794.normScThroughput_le_scCapacity`,
  `Papers.arxiv_2310_05794.scThroughputFun_le_mul_scCapacity`,
  `Papers.arxiv_2310_05794.isBigO_normScThroughput_scCapacity`,
  `Papers.arxiv_2310_05794.isBigO_scThroughputFun_scCapacity`,
  `Papers.arxiv_2310_05794.isLimitBigO_normScThroughput_scCapacity`,
  `Papers.arxiv_2310_05794.isLimitBigO_scThroughputFun_scCapacity`:
  Pointwise and asymptotic upper bounds $SC_R(W) = O(SC_C(W))$.
* `Papers.arxiv_2310_05794.fixedSnrMaxBits`,
  `Papers.arxiv_2310_05794.isLimitTheta_fixedSnrMaxBits_awgnCapacity`,
  `Papers.arxiv_2310_05794.isTheta_fixedSnrMaxBits_awgnCapacity`:
  Fixed-SNR maximum message bits $B_{\max}(W) = c W = \Theta(C(W, \mathsf{SNR}))$.
* `Papers.arxiv_2310_05794.tendsto_normScThroughput_zero_iff_not_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.tendsto_scThroughputFun_zero_iff_not_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.tendsto_scThroughput_zero_iff_not_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.tendsto_scThroughputFun_zero_of_fixed_snr`:
  Condition of Scalability and its fixed-SNR specialization.
* `Papers.arxiv_2310_05794.IsCompLimited`,
  `Papers.arxiv_2310_05794.isCompLimited_iff_not_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.tendsto_normScThroughput_zero_of_isCompLimited`,
  `Papers.arxiv_2310_05794.tendsto_scThroughputFun_zero_of_isCompLimited`,
  `Papers.arxiv_2310_05794.tendsto_processor_rate_atTop_of_isCompLimited_fun`:
  Comp-Limited Signal Regime, vanishing throughput, and $\mathcal{I}(W) \to \infty$ divergence.

## Source correspondence

* `\label{sec:complimited}`, `\eqref{eq:scc1}`:
  `Papers.arxiv_2310_05794.scCapacity`,
  `Papers.arxiv_2310_05794.normScThroughput_le_scCapacity`,
  `Papers.arxiv_2310_05794.isBigO_normScThroughput_scCapacity`,
  `Papers.arxiv_2310_05794.isBigO_scThroughputFun_scCapacity`,
  `Papers.arxiv_2310_05794.isBigO_normScThroughput_scCapacity_of_le`,
  `Papers.arxiv_2310_05794.isLimitBigO_normScThroughput_scCapacity`,
  `Papers.arxiv_2310_05794.isLimitBigO_scThroughputFun_scCapacity`,
  `Papers.arxiv_2310_05794.isLimitBigO_scThroughput_scCapacity`,
  `Papers.arxiv_2310_05794.fixedSnrMaxBits`,
  `Papers.arxiv_2310_05794.isLimitTheta_fixedSnrMaxBits_awgnCapacity`,
  `Papers.arxiv_2310_05794.isTheta_fixedSnrMaxBits_awgnCapacity`,
  `Papers.arxiv_2310_05794.scCapacity_fixedSnrMaxBits`.
* `\label{subsec:complim}`, `\eqref{eq:conditionscalability}`:
  `Papers.arxiv_2310_05794.tendsto_normScThroughput_zero_of_isLimitLittleO`,
  `Papers.arxiv_2310_05794.exists_pos_tendsto_or_atTop_normScThroughput_of_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.not_tendsto_normScThroughput_zero_of_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.tendsto_normScThroughput_zero_iff_not_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.tendsto_scThroughputFun_zero_iff_not_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.tendsto_scThroughput_zero_iff_not_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.tendsto_normScThroughput_zero_of_fixed_snr`,
  `Papers.arxiv_2310_05794.tendsto_scThroughputFun_zero_of_fixed_snr`.
* `\label{def:complimited}`:
  `Papers.arxiv_2310_05794.IsCompLimited`,
  `Papers.arxiv_2310_05794.isCompLimited_iff_isLimitLittleO`,
  `Papers.arxiv_2310_05794.isCompLimited_iff_not_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.isCompLimited_iff_isLimitLittleOmega_symm`,
  `Papers.arxiv_2310_05794.tendsto_normScThroughput_zero_of_isCompLimited`,
  `Papers.arxiv_2310_05794.tendsto_scThroughputFun_zero_of_isCompLimited`,
  `Papers.arxiv_2310_05794.tendsto_scThroughput_zero_of_isCompLimited`,
  `Papers.arxiv_2310_05794.tendsto_processor_rate_atTop_of_isCompLimited_fun`,
  `Papers.arxiv_2310_05794.tendsto_processor_rate_atTop_of_isCompLimited`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05794

open Filter Asymptotics
open scoped Topology

private lemma isLittleO_const_atTop (c : ℝ) {T : ℝ → ℝ}
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop) :
    (fun _ : ℝ ↦ c) =o[Filter.atTop] T := by
  have hnorm : Filter.Tendsto (fun W ↦ ‖T W‖) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun W ↦ Real.norm_eq_abs (T W) ▸ le_abs_self (T W)) hT
  exact Asymptotics.isLittleO_const_left.mpr (Or.inr hnorm)

/-! ### Section IV-A: SC Algorithmic Capacity -/

section AlgorithmicCapacity

variable {α : Type*} {l : Filter α}

/-- The spectro-computational (SC) algorithmic capacity
$SC_C(W) = B_{\max}(W) / \mathcal{L}(W)$, where $B_{\max}(W)$ is the maximum message bit growth
and $\mathcal{L}(W)$ is the asymptotic lower bound on the computational complexity of the signal
processing problem. -/
noncomputable def scCapacity (B_max L : α → ℝ) (W : α) : ℝ :=
  B_max W / L W

/-- Definitional unfolding of `scCapacity`. -/
@[grind =]
theorem scCapacity_def (B_max L : α → ℝ) (W : α) :
    scCapacity B_max L W = B_max W / L W := by
  rfl

/-- The SC algorithmic capacity $SC_C(W)$ coincides with the hardware-normalized SC throughput
evaluated at the upper bit bound $B_{\max}$ and lower complexity bound $\mathcal{L}$. -/
theorem scCapacity_eq_normScThroughput (B_max L : α → ℝ) (W : α) :
    scCapacity B_max L W = normScThroughput B_max L W := by
  rw [scCapacity_def, normScThroughput_def]

/-- The SC algorithmic capacity is strictly positive when $B_{\max}(W) > 0$ and
$\mathcal{L}(W) > 0$. -/
theorem scCapacity_pos {B_max L : α → ℝ} {W : α} (hB : 0 < B_max W) (hL : 0 < L W) :
    0 < scCapacity B_max L W := by
  rw [scCapacity_def]
  exact div_pos hB hL

/-- The SC algorithmic capacity is nonnegative when $B_{\max}(W) \ge 0$ and
$\mathcal{L}(W) \ge 0$. -/
theorem scCapacity_nonneg {B_max L : α → ℝ} {W : α} (hB : 0 ≤ B_max W) (hL : 0 ≤ L W) :
    0 ≤ scCapacity B_max L W := by
  rw [scCapacity_def]
  exact div_nonneg hB hL

/-- Pointwise upper bound on the hardware-normalized SC throughput by the SC algorithmic capacity:
when $0 \le B(W) \le B_{\max}(W)$ and $0 < \mathcal{L}(W) \le T(W)$, we have
$B(W)/T(W) \le SC_C(W)$. -/
theorem normScThroughput_le_scCapacity {B B_max T L : α → ℝ} {W : α}
    (hB₀ : 0 ≤ B W) (hB : B W ≤ B_max W) (hL₀ : 0 < L W) (hL : L W ≤ T W) :
    normScThroughput B T W ≤ scCapacity B_max L W := by
  rw [normScThroughput_def, scCapacity_def]
  exact div_le_div₀ (hB₀.trans hB) hB hL₀ hL

/-- Pointwise upper bound on unnormalized SC throughput by $\mathcal{I} \cdot SC_C(W)$ when
$0 \le B(W) \le B_{\max}(W)$, $0 < \mathcal{L}(W) \le T(W)$, $\mathcal{I} > 0$, and
$T_{\mathrm{sym}}(W) \ge 0$. -/
theorem scThroughputFun_le_mul_scCapacity {B B_max T L : α → ℝ} {I : ℝ} {T_sym : α → ℝ} {W : α}
    (hI : 0 < I) (hTsym : 0 ≤ T_sym W) (hB₀ : 0 ≤ B W) (hB : B W ≤ B_max W)
    (hL₀ : 0 < L W) (hL : L W ≤ T W) :
    scThroughputFun B T I T_sym W ≤ I * scCapacity B_max L W := by
  have hTW : 0 < T W := hL₀.trans_le hL
  have hsc := scThroughputFun_le_algThroughput hB₀ hTW hI hTsym
  rw [algThroughput_eq, mul_div_assoc, ← normScThroughput_def] at hsc
  exact hsc.trans (mul_le_mul_of_nonneg_left (normScThroughput_le_scCapacity hB₀ hB hL₀ hL) hI.le)

/-- Constant-$T_{\mathrm{sym}}$ pointwise upper bound on unnormalized SC throughput by
$\mathcal{I} \cdot SC_C(W)$. -/
theorem scThroughput_le_mul_scCapacity {B B_max T L : α → ℝ} {I T_sym : ℝ} {W : α}
    (hI : 0 < I) (hTsym : 0 ≤ T_sym) (hB₀ : 0 ≤ B W) (hB : B W ≤ B_max W)
    (hL₀ : 0 < L W) (hL : L W ≤ T W) :
    scThroughput B T I T_sym W ≤ I * scCapacity B_max L W := by
  rw [scThroughput_eq_scThroughputFun]
  exact scThroughputFun_le_mul_scCapacity hI hTsym hB₀ hB hL₀ hL

/-- If $B = O(B_{\max})$ and $\mathcal{L} = O(T)$ in Mathlib's `Asymptotics.IsBigO` sense along
$l$, with $\mathcal{L}$ eventually nonzero, then the normalized SC throughput satisfies
$SC_R = O(SC_C)$ in Mathlib's `Asymptotics.IsBigO` sense. -/
theorem isBigO_normScThroughput_scCapacity {B B_max T L : α → ℝ}
    (hB : B =O[l] B_max) (hL : L =O[l] T) (hLne : ∀ᶠ W in l, L W ≠ 0) :
    normScThroughput B T =O[l] scCapacity B_max L := by
  rcases hL.exists_pos with ⟨C, _, hLC⟩
  rw [Asymptotics.isBigOWith_iff] at hLC
  have hinv : (fun W ↦ (T W)⁻¹) =O[l] fun W ↦ (L W)⁻¹ := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, (hLC.and hLne).mono fun W ⟨hW, hLW⟩ ↦ ?_⟩
    have hLpos : 0 < ‖L W‖ := norm_pos_iff.mpr hLW
    have hTpos : 0 < ‖T W‖ := by
      by_contra hTle
      push Not at hTle
      have hT0 : ‖T W‖ = 0 := le_antisymm hTle (norm_nonneg _)
      rw [hT0, mul_zero] at hW
      exact not_le_of_gt hLpos hW
    rw [norm_inv, norm_inv]
    have h1 : ‖L W‖ / (‖L W‖ * ‖T W‖) ≤ (C * ‖T W‖) / (‖L W‖ * ‖T W‖) :=
      div_le_div_of_nonneg_right hW (mul_pos hLpos hTpos).le
    rw [div_mul_cancel_left₀ hLpos.ne', mul_div_mul_right C ‖L W‖ hTpos.ne',
      div_eq_mul_inv] at h1
    exact h1
  have hmul := hB.mul hinv
  have h1 : (fun W ↦ B W * (T W)⁻¹) = normScThroughput B T :=
    funext fun W ↦ by rw [normScThroughput_def, div_eq_mul_inv]
  have h2 : (fun W ↦ B_max W * (L W)⁻¹) = scCapacity B_max L :=
    funext fun W ↦ by rw [scCapacity_def, div_eq_mul_inv]
  rwa [h1, h2] at hmul

/-- For fixed processor rate $\mathcal{I} > 0$, $T(W) \to \infty$, and $T_{\mathrm{sym}} = o(T)$,
if $B = O(B_{\max})$ and $\mathcal{L} = O(T)$ in Mathlib's `Asymptotics.IsBigO` sense with
$\mathcal{L}$ eventually nonzero, then the unnormalized SC throughput satisfies
$SC_R = O(SC_C)$ in Mathlib's `Asymptotics.IsBigO` sense as $W \to \infty$. -/
theorem isBigO_scThroughputFun_scCapacity {B B_max T L T_sym : ℝ → ℝ} {I : ℝ}
    (hI : 0 < I) (hT_top : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hB : B =O[Filter.atTop] B_max) (hL : L =O[Filter.atTop] T)
    (hLne : ∀ᶠ W in Filter.atTop, L W ≠ 0) :
    (fun W ↦ scThroughputFun B T I T_sym W) =O[Filter.atTop] scCapacity B_max L := by
  have hnorm : (fun W ↦ scThroughputFun B T I T_sym W) =O[Filter.atTop] normScThroughput B T := by
    have hdiv : Filter.Tendsto (fun W ↦ T_sym W / T W) Filter.atTop (nhds 0) :=
      hTsym.tendsto_div_nhds_zero
    have hadd : Filter.Tendsto (fun W ↦ (I⁻¹ + T_sym W / T W)⁻¹) Filter.atTop (nhds I) := by
      have hs : Filter.Tendsto (fun W ↦ I⁻¹ + T_sym W / T W) Filter.atTop (nhds I⁻¹) := by
        simpa only [add_zero] using tendsto_const_nhds.add hdiv
      simpa only [inv_inv] using hs.inv₀ (inv_ne_zero hI.ne')
    have hbound : ∀ᶠ W in Filter.atTop, ‖(I⁻¹ + T_sym W / T W)⁻¹‖ ≤ I + 1 := by
      have hnhds : {y : ℝ | ‖y‖ ≤ I + 1} ∈ nhds I := by
        refine Filter.mem_of_superset (Metric.ball_mem_nhds I zero_lt_one) fun y hy ↦ ?_
        rw [Metric.mem_ball, dist_eq_norm] at hy
        rw [Set.mem_ofPred_eq]
        have htri := norm_sub_norm_le y I
        rw [Real.norm_of_nonneg hI.le] at htri
        linarith
      exact hadd.eventually hnhds
    have hTne : ∀ᶠ W in Filter.atTop, T W ≠ 0 := hT_top.eventually (eventually_ne_atTop 0)
    rw [Asymptotics.isBigO_iff]
    refine ⟨I + 1, (hbound.and hTne).mono fun W ⟨hb, hTW⟩ ↦ ?_⟩
    have hsc : scThroughputFun B T I T_sym W =
        normScThroughput B T W * (I⁻¹ + T_sym W / T W)⁻¹ := by
      rw [scThroughputFun_def, compTime_def, normScThroughput_def]
      have hden : T W / I + T_sym W = T W * (I⁻¹ + T_sym W / T W) := by
        rw [mul_add, ← div_eq_mul_inv, mul_div_cancel₀ _ hTW]
      rw [hden, div_mul_eq_div_div, div_eq_mul_inv]
    rw [hsc, norm_mul, mul_comm (I + 1) _]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  exact hnorm.trans (isBigO_normScThroughput_scCapacity hB hL hLne)

/-- Constant-$T_{\mathrm{sym}}$ specialization of `isBigO_scThroughputFun_scCapacity`. -/
theorem isBigO_scThroughput_scCapacity {B B_max T L : ℝ → ℝ} {I : ℝ}
    (hI : 0 < I) (hT_top : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hB : B =O[Filter.atTop] B_max) (hL : L =O[Filter.atTop] T)
    (hLne : ∀ᶠ W in Filter.atTop, L W ≠ 0) (T_sym : ℝ) :
    (fun W ↦ scThroughput B T I T_sym W) =O[Filter.atTop] scCapacity B_max L := by
  have hfun := isBigO_scThroughputFun_scCapacity hI hT_top
    (isLittleO_const_atTop T_sym hT_top) hB hL hLne
  simpa only [← scThroughput_eq_scThroughputFun] using hfun

/-- If $0 \le B(W) \le B_{\max}(W)$ and $0 < \mathcal{L}(W) \le T(W)$ eventually along $l$, then
the normalized SC throughput satisfies $SC_R = O(SC_C)$ in Mathlib's `Asymptotics.IsBigO` sense. -/
theorem isBigO_normScThroughput_scCapacity_of_le {B B_max T L : α → ℝ}
    (hB₀ : ∀ᶠ W in l, 0 ≤ B W) (hB : ∀ᶠ W in l, B W ≤ B_max W)
    (hL₀ : ∀ᶠ W in l, 0 < L W) (hL : ∀ᶠ W in l, L W ≤ T W) :
    normScThroughput B T =O[l] scCapacity B_max L := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, (((hB₀.and hB).and hL₀).and hL).mono fun W ⟨⟨⟨hB₀W, hBW⟩, hL₀W⟩, hLW⟩ ↦ ?_⟩
  have hle := normScThroughput_le_scCapacity hB₀W hBW hL₀W hLW
  have hnonneg : 0 ≤ normScThroughput B T W := by
    rw [normScThroughput_def]
    exact div_nonneg hB₀W (hL₀W.le.trans hLW)
  have hcap_nonneg : 0 ≤ scCapacity B_max L W := hnonneg.trans hle
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hcap_nonneg, one_mul]
  exact hle

/-- If $B(W) = O(B_{\max}(W))$ and $T(W) = \Omega(\mathcal{L}(W))$ in the limit-based sense
along $l$, with $B_{\max}$, $\mathcal{L}$, and $T$ eventually nonzero to avoid degenerate division
by zero, then the normalized SC throughput satisfies $SC_R(W) = O(SC_C(W))$ in the limit-based
sense. -/
theorem isLimitBigO_normScThroughput_scCapacity {B B_max T L : α → ℝ}
    (hB_max : ∀ᶠ W in l, B_max W ≠ 0) (hL : ∀ᶠ W in l, L W ≠ 0) (hT_ne : ∀ᶠ W in l, T W ≠ 0)
    (hB : IsLimitBigO l B B_max) (hT : IsLimitBigOmega l T L) :
    IsLimitBigO l (normScThroughput B T) (scCapacity B_max L) := by
  rcases isLimitBigO_iff_exists_nonneg.mp hB with ⟨c₁, hc₁, hlim₁⟩
  rcases isLimitBigO_iff_exists_nonneg.mp hT.isLimitBigO_symm with ⟨c₂, hc₂, hlim₂⟩
  refine isLimitBigO_of_tendsto_div (mul_nonneg hc₁ hc₂) ?_
  have heq : (fun W ↦ (B W / B_max W) * (L W / T W)) =ᶠ[l]
      fun W ↦ normScThroughput B T W / scCapacity B_max L W :=
    ((hB_max.and hL).and hT_ne).mono fun W ⟨⟨_, _⟩, _⟩ ↦ by
      dsimp only
      simp only [normScThroughput_def, scCapacity_def, div_eq_mul_inv, mul_inv, inv_inv]
      ring
  exact (hlim₁.mul hlim₂).congr' heq

/-- For fixed processor instruction rate $\mathcal{I} > 0$ and symbol duration $T_{\mathrm{sym}} =
o(T)$, if $T(W) \to \infty$, $B(W)$, $B_{\max}(W)$, and $\mathcal{L}(W)$ are eventually nonzero,
$B(W) = O(B_{\max}(W))$, and $T(W) = \Omega(\mathcal{L}(W))$, then the unnormalized SC throughput
satisfies $SC_R(W) = O(SC_C(W))$ in the limit-based sense as $W \to \infty$. -/
theorem isLimitBigO_scThroughputFun_scCapacity {B B_max T L T_sym : ℝ → ℝ} {I : ℝ}
    (hI : 0 < I) (hT_top : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hB_ne : ∀ᶠ W in Filter.atTop, B W ≠ 0) (hB_max : ∀ᶠ W in Filter.atTop, B_max W ≠ 0)
    (hL : ∀ᶠ W in Filter.atTop, L W ≠ 0)
    (hB : IsLimitBigO Filter.atTop B B_max) (hT : IsLimitBigOmega Filter.atTop T L) :
    IsLimitBigO Filter.atTop (fun W ↦ scThroughputFun B T I T_sym W) (scCapacity B_max L) := by
  have htheta := isLimitTheta_scThroughputFun_normScThroughput hI hT_top hTsym hB_ne
  have hbigO₁ : IsLimitBigO Filter.atTop (fun W ↦ scThroughputFun B T I T_sym W)
      (normScThroughput B T) :=
    (isLimitBigO_iff Filter.atTop _ _).mpr (Or.inr htheta)
  have hT_ne : ∀ᶠ W in Filter.atTop, T W ≠ 0 :=
    hT_top.eventually (eventually_ne_atTop 0)
  have hbigO₂ := isLimitBigO_normScThroughput_scCapacity hB_max hL hT_ne hB hT
  have hnorm_ne : ∀ᶠ W in Filter.atTop, normScThroughput B T W ≠ 0 :=
    (hB_ne.and hT_ne).mono fun W ⟨hBW, hTW⟩ ↦ by
      rw [normScThroughput_def]
      exact div_ne_zero hBW hTW
  exact hbigO₁.trans hbigO₂ hnorm_ne

/-- Constant-$T_{\mathrm{sym}}$ specialization of `isLimitBigO_scThroughputFun_scCapacity`. -/
theorem isLimitBigO_scThroughput_scCapacity {B B_max T L : ℝ → ℝ} {I : ℝ}
    (hI : 0 < I) (hT_top : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hB_ne : ∀ᶠ W in Filter.atTop, B W ≠ 0) (hB_max : ∀ᶠ W in Filter.atTop, B_max W ≠ 0)
    (hL : ∀ᶠ W in Filter.atTop, L W ≠ 0)
    (hB : IsLimitBigO Filter.atTop B B_max) (hT : IsLimitBigOmega Filter.atTop T L)
    (T_sym : ℝ) :
    IsLimitBigO Filter.atTop (fun W ↦ scThroughput B T I T_sym W) (scCapacity B_max L) := by
  have hfun := isLimitBigO_scThroughputFun_scCapacity hI hT_top
    (isLittleO_const_atTop T_sym hT_top) hB_ne hB_max hL hB hT
  simpa only [← scThroughput_eq_scThroughputFun] using hfun

/-- Linear maximum message bit growth $B_{\max}(W) = c W$ in the fixed-SNR Shannon regime. -/
def fixedSnrMaxBits (c W : ℝ) : ℝ :=
  c * W

/-- Definitional unfolding of `fixedSnrMaxBits`. -/
@[grind =]
theorem fixedSnrMaxBits_def (c W : ℝ) :
    fixedSnrMaxBits c W = c * W := by
  rfl

/-- For positive scaling constant $c > 0$ and bandwidth $W > 0$, the fixed-SNR maximum bit count
$B_{\max}(W) = c W$ is strictly positive. -/
theorem fixedSnrMaxBits_pos {c W : ℝ} (hc : 0 < c) (hW : 0 < W) :
    0 < fixedSnrMaxBits c W := by
  rw [fixedSnrMaxBits_def]
  exact mul_pos hc hW

/-- For $c > 0$, the fixed-SNR maximum bit count $B_{\max}(W) = c W$ satisfies
$B_{\max}(W) = \Theta(W)$ in the limit-based sense as $W \to \infty$. -/
theorem isLimitTheta_fixedSnrMaxBits_id {c : ℝ} (hc : 0 < c) :
    IsLimitTheta Filter.atTop (fixedSnrMaxBits c) id := by
  rw [isLimitTheta_iff]
  refine ⟨c, hc, ?_⟩
  have heq : (fun _ : ℝ ↦ c) =ᶠ[Filter.atTop] fun W ↦ fixedSnrMaxBits c W / id W := by
    refine (eventually_ne_atTop (0 : ℝ)).mono fun W hW ↦ ?_
    dsimp only
    rw [fixedSnrMaxBits_def, id, mul_div_cancel_right₀ c hW]
  exact tendsto_const_nhds.congr' heq

/-- In the fixed-SNR regime with $\mathsf{SNR} > 0$ and scaling constant $c > 0$, the linear maximum
bit count $B_{\max}(W) = c W$ has the same asymptotic order of growth as the Shannon AWGN capacity
$C(W, \mathsf{SNR})$, i.e., $B_{\max}(W) = \Theta(C)$ in the limit-based sense. -/
theorem isLimitTheta_fixedSnrMaxBits_awgnCapacity {c snr : ℝ} (hc : 0 < c) (hsnr : 0 < snr) :
    IsLimitTheta Filter.atTop (fixedSnrMaxBits c) (fun W ↦ awgnCapacity W snr) :=
  (isLimitTheta_fixedSnrMaxBits_id hc).trans
    (isLimitTheta_awgnCapacity_fixed_snr hsnr).symm (eventually_ne_atTop 0)

/-- In the fixed-SNR regime with $\mathcal{P}(W) = c_0 W N_0$ ($c_0 > 0, N_0 > 0$) and $c > 0$,
$B_{\max}(W) = c W$ has the same order of growth as $C(\mathcal{P}(W), W, N_0)$. -/
theorem isLimitTheta_fixedSnrMaxBits_awgnChannelCapacity {c c₀ N₀ : ℝ}
    (hc : 0 < c) (hc₀ : 0 < c₀) (hN₀ : 0 < N₀) :
    IsLimitTheta Filter.atTop (fixedSnrMaxBits c)
      (fun W ↦ awgnChannelCapacity (c₀ * W * N₀) W N₀) := by
  have heq : (fun W ↦ fixedSnrMaxBits c W / awgnCapacity W c₀) =ᶠ[Filter.atTop]
      fun W ↦ fixedSnrMaxBits c W / awgnChannelCapacity (c₀ * W * N₀) W N₀ :=
    (eventually_ne_atTop (0 : ℝ)).mono fun W hW ↦ by
      dsimp only
      rw [awgnChannelCapacity_eq, awgnSnr_fixed c₀ W N₀ hW hN₀.ne']
  have h1 := isLimitTheta_fixedSnrMaxBits_awgnCapacity hc hc₀
  rw [isLimitTheta_iff] at h1 ⊢
  rcases h1 with ⟨k, hk, hlim⟩
  exact ⟨k, hk, hlim.congr' heq⟩

/-- In the fixed-SNR regime with $\mathsf{SNR} > 0$ and scaling constant $c > 0$, the linear maximum
bit count $B_{\max}(W) = c W$ satisfies $B_{\max}(W) = \Theta(C(W, \mathsf{SNR}))$ in Mathlib's
`Asymptotics.IsTheta` sense as $W \to \infty$. -/
theorem isTheta_fixedSnrMaxBits_awgnCapacity {c snr : ℝ} (hc : 0 < c) (hsnr : 0 < snr) :
    fixedSnrMaxBits c =Θ[Filter.atTop] fun W ↦ awgnCapacity W snr := by
  have hcap_ne : ∀ᶠ W in Filter.atTop, awgnCapacity W snr ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun W hW ↦ (awgnCapacity_pos hW hsnr).ne'
  exact (isLimitTheta_fixedSnrMaxBits_awgnCapacity hc hsnr).isTheta hcap_ne

/-- Under fixed-SNR linear bit growth $B_{\max}(W) = c W$, the SC algorithmic capacity evaluates to
$SC_C(W) = c W / \mathcal{L}(W)$. -/
theorem scCapacity_fixedSnrMaxBits (c : ℝ) (L : ℝ → ℝ) (W : ℝ) :
    scCapacity (fixedSnrMaxBits c) L W = c * W / L W := by
  rw [scCapacity_def, fixedSnrMaxBits_def]

end AlgorithmicCapacity

/-! ### Section IV-B: Condition of Scalability and Comp-Limited Signal Regime -/

section CompLimitedRegime

variable {α : Type*} {l : Filter α}

/-- If $B = o(T)$ in the limit-based sense along $l$, then the hardware-normalized SC throughput
$B(W)/T(W)$ converges to $0$ along $l$. -/
theorem tendsto_normScThroughput_zero_of_isLimitLittleO {B T : α → ℝ}
    (h : IsLimitLittleO l B T) :
    Filter.Tendsto (normScThroughput B T) l (nhds 0) := by
  have heq : (fun W ↦ B W / T W) = normScThroughput B T :=
    funext fun W ↦ (normScThroughput_def B T W).symm
  rw [isLimitLittleO_iff] at h
  rwa [heq] at h

/-- If $B = \Omega(T)$ in the limit-based sense along $l$, then the hardware-normalized SC
throughput $B(W)/T(W)$ either converges to a strictly positive finite constant $c > 0$ or diverges
to $\infty$. -/
theorem exists_pos_tendsto_or_atTop_normScThroughput_of_isLimitBigOmega {B T : α → ℝ}
    (h : IsLimitBigOmega l B T) :
    (∃ c > 0, Filter.Tendsto (normScThroughput B T) l (nhds c)) ∨
      Filter.Tendsto (normScThroughput B T) l Filter.atTop := by
  have heq : (fun W ↦ B W / T W) = normScThroughput B T :=
    funext fun W ↦ (normScThroughput_def B T W).symm
  rw [isLimitBigOmega_iff, isLimitLittleOmega_iff, isLimitTheta_iff, heq] at h
  rcases h with homega | htheta
  · exact Or.inr homega
  · exact Or.inl htheta

/-- Along a non-trivial filter $l$, if $B = \Omega(T)$, then the hardware-normalized SC throughput
$B(W)/T(W)$ does not nullify to $0$. -/
theorem not_tendsto_normScThroughput_zero_of_isLimitBigOmega [l.NeBot] {B T : α → ℝ}
    (h : IsLimitBigOmega l B T) :
    ¬ Filter.Tendsto (normScThroughput B T) l (nhds 0) := by
  intro hzero
  have heq : normScThroughput B T = fun W ↦ B W / T W :=
    funext (normScThroughput_def B T)
  rw [heq] at hzero
  exact not_isLimitBigOmega_of_isLimitLittleO ((isLimitLittleO_iff l B T).mpr hzero) h

/-- Condition of Scalability: under the standing assumption that the ratio $B(W)/T(W)$ has a
non-negative limit in $[0, \infty]$ along a non-trivial filter $l$, the hardware-normalized SC
throughput $B(W)/T(W)$ nullifies along $l$ if and only if $B(W) \neq \Omega(T(W))$. -/
theorem tendsto_normScThroughput_zero_iff_not_isLimitBigOmega [l.NeBot] {B T : α → ℝ}
    (hlim : HasAsymptoticRatioLimit l B T) :
    Filter.Tendsto (normScThroughput B T) l (nhds 0) ↔ ¬ IsLimitBigOmega l B T := by
  have heq : normScThroughput B T = fun W ↦ B W / T W :=
    funext (normScThroughput_def B T)
  rw [heq, ← isLimitLittleO_iff l B T]
  exact isLimitLittleO_iff_not_isLimitBigOmega hlim

/-- Condition of Scalability for unnormalized SC throughput with varying symbol period: for
processor rate $\mathcal{I} > 0$, complexity $T(W) \to \infty$, and $T_{\mathrm{sym}} = o(T)$
(in particular for bounded symbol period $T_{\mathrm{sym}}(W)$), if $B(W)/T(W)$ has a
non-negative asymptotic limit in $[0, \infty]$, then $SC_R(W)$ nullifies as $W \to \infty$ if
and only if $B(W) \neq \Omega(T(W))$. -/
theorem tendsto_scThroughputFun_zero_iff_not_isLimitBigOmega {B T T_sym : ℝ → ℝ} {I : ℝ}
    (hI : 0 < I) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hlim : HasAsymptoticRatioLimit Filter.atTop B T) :
    Filter.Tendsto (fun W ↦ scThroughputFun B T I T_sym W) Filter.atTop (nhds 0) ↔
      ¬ IsLimitBigOmega Filter.atTop B T := by
  rw [← tendsto_normScThroughput_zero_iff_not_isLimitBigOmega hlim]
  constructor
  · intro hsc
    have hdiv : Filter.Tendsto (fun W ↦ T_sym W / T W) Filter.atTop (nhds 0) :=
      hTsym.tendsto_div_nhds_zero
    have hfactor : Filter.Tendsto (fun W ↦ I⁻¹ + T_sym W / T W) Filter.atTop (nhds I⁻¹) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    have hprod : Filter.Tendsto
        (fun W ↦ scThroughputFun B T I T_sym W * (I⁻¹ + T_sym W / T W))
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hsc.mul hfactor
    have hTne : ∀ᶠ W in Filter.atTop, T W ≠ 0 :=
      hT.eventually (eventually_ne_atTop 0)
    have hfac_ne : ∀ᶠ W in Filter.atTop, I⁻¹ + T_sym W / T W ≠ 0 :=
      hfactor.eventually (eventually_ne_nhds (inv_ne_zero hI.ne'))
    have heq : (fun W ↦ scThroughputFun B T I T_sym W * (I⁻¹ + T_sym W / T W)) =ᶠ[Filter.atTop]
        normScThroughput B T := by
      refine (hTne.and hfac_ne).mono fun W ⟨hTW, hfac⟩ ↦ ?_
      dsimp only
      rw [scThroughputFun_def, compTime_def, normScThroughput_def]
      have hdenom : T W / I + T_sym W = T W * (I⁻¹ + T_sym W / T W) := by
        rw [mul_add, ← div_eq_mul_inv, mul_div_cancel₀ _ hTW]
      rw [hdenom, div_mul_eq_div_div]
      exact div_mul_cancel₀ (B W / T W) hfac
    exact hprod.congr' heq
  · intro hnorm
    have heq : normScThroughput B T = fun W ↦ B W / T W :=
      funext (normScThroughput_def B T)
    rw [heq] at hnorm
    exact tendsto_scThroughputFun_zero_of_isLimitLittleO hI hT hTsym
      ((isLimitLittleO_iff Filter.atTop B T).mpr hnorm)

/-- Constant-$T_{\mathrm{sym}}$ Condition of Scalability for unnormalized SC throughput: for
$\mathcal{I} > 0$, $T(W) \to \infty$, constant $T_{\mathrm{sym}}$, and ratio-limit existence,
$SC_R(W)$ nullifies as $W \to \infty$ if and only if $B(W) \neq \Omega(T(W))$. -/
theorem tendsto_scThroughput_zero_iff_not_isLimitBigOmega {B T : ℝ → ℝ} {I : ℝ}
    (hI : 0 < I) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hlim : HasAsymptoticRatioLimit Filter.atTop B T) (T_sym : ℝ) :
    Filter.Tendsto (fun W ↦ scThroughput B T I T_sym W) Filter.atTop (nhds 0) ↔
      ¬ IsLimitBigOmega Filter.atTop B T := by
  have hfun := tendsto_scThroughputFun_zero_iff_not_isLimitBigOmega hI hT
    (isLittleO_const_atTop T_sym hT) hlim
  simpa only [← scThroughput_eq_scThroughputFun] using hfun

/-- Fixed-SNR Condition of Scalability (superlinear complexity consequence): if the message bit
count obeys the fixed-SNR linear cap $0 \le B(W) \le c W$ eventually while the algorithmic
complexity grows superlinearly as $T(W) = \omega(W)$, then $B(W) = o(T(W))$, so
$B(W) \neq \Omega(T(W))$ and the hardware-normalized SC throughput $B(W)/T(W)$ nullifies as
$W \to \infty$. -/
theorem tendsto_normScThroughput_zero_of_fixed_snr {B T : ℝ → ℝ} {c : ℝ}
    (hB₀ : ∀ᶠ W in Filter.atTop, 0 ≤ B W)
    (hBmax : ∀ᶠ W in Filter.atTop, B W ≤ fixedSnrMaxBits c W)
    (hT : IsLimitLittleOmega Filter.atTop T id) :
    IsLimitLittleO Filter.atTop B T ∧ ¬ IsLimitBigOmega Filter.atTop B T ∧
      Filter.Tendsto (normScThroughput B T) Filter.atTop (nhds 0) := by
  have hWT : Filter.Tendsto (fun W : ℝ ↦ W / T W) Filter.atTop (nhds 0) :=
    (isLimitLittleO_iff Filter.atTop id T).mp hT.isLimitLittleO_symm
  have hTpos : ∀ᶠ W in Filter.atTop, 0 < T W := by
    have hTlim : Filter.Tendsto (fun W ↦ T W / id W) Filter.atTop Filter.atTop :=
      (isLimitLittleOmega_iff Filter.atTop T id).mp hT
    have hgt : ∀ᶠ W in Filter.atTop, 1 < T W / id W := hTlim.eventually (eventually_gt_atTop 1)
    refine (hgt.and (eventually_gt_atTop (0 : ℝ))).mono fun W ⟨h1, hW⟩ ↦ ?_
    rw [id, lt_div_iff₀ hW, one_mul] at h1
    exact hW.trans h1
  have hlow : ∀ᶠ W in Filter.atTop, 0 ≤ B W / T W :=
    (hB₀.and hTpos).mono fun W ⟨hBW, hTW⟩ ↦ div_nonneg hBW hTW.le
  have hhigh : ∀ᶠ W in Filter.atTop, B W / T W ≤ c * (W / T W) :=
    (hBmax.and hTpos).mono fun W ⟨hBW, hTW⟩ ↦ by
      rw [fixedSnrMaxBits_def] at hBW
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hBW hTW.le
  have hlim_hi : Filter.Tendsto (fun W : ℝ ↦ c * (W / T W)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hWT
  have ho : IsLimitLittleO Filter.atTop B T := by
    rw [isLimitLittleO_iff]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlow hhigh
  refine ⟨ho, not_isLimitBigOmega_of_isLimitLittleO ho,
    tendsto_normScThroughput_zero_of_isLimitLittleO ho⟩

/-- Fixed-SNR Condition of Scalability for unnormalized SC throughput with bounded symbol period:
if the message bit count is Shannon-feasible relative to fixed-SNR AWGN capacity with $\mathsf{SNR}
\ge 0$ ($0 \le B(W)/T_{\mathrm{sym}}(W) \le C(W, \mathsf{SNR})$) and positive bounded symbol
period ($0 < T_{\mathrm{sym}}(W) = O(1)$), fixed processor rate $\mathcal{I} > 0$, $T(W) \to
\infty$, and superlinear algorithmic complexity $T(W) = \omega(W)$, then $SC_R(W) \to 0$ as
$W \to \infty$. -/
theorem tendsto_scThroughputFun_zero_of_fixed_snr {B T T_sym : ℝ → ℝ} {I snr : ℝ}
    (hI : 0 < I) (hsnr : 0 ≤ snr)
    (hT_top : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hT : IsLimitLittleOmega Filter.atTop T id)
    (hTsym_pos : ∀ᶠ W in Filter.atTop, 0 < T_sym W)
    (hTsym_bdd : T_sym =O[Filter.atTop] (fun _ ↦ (1 : ℝ)))
    (hB₀ : ∀ᶠ W in Filter.atTop, 0 ≤ B W)
    (hR : ∀ᶠ W in Filter.atTop, classicDataRate B (T_sym W) W ≤ awgnCapacity W snr) :
    Filter.Tendsto (fun W ↦ scThroughputFun B T I T_sym W) Filter.atTop (nhds 0) := by
  rcases hTsym_bdd.exists_pos with ⟨M, _, hM⟩
  rw [Asymptotics.isBigOWith_iff] at hM
  have hlog_nn : 0 ≤ Real.logb 2 (1 + snr) := Real.logb_nonneg one_lt_two (by linarith)
  have hBmax : ∀ᶠ W in Filter.atTop,
      B W ≤ fixedSnrMaxBits (M * Real.logb 2 (1 + snr)) W := by
    refine (((hTsym_pos.and hM).and hR).and (eventually_gt_atTop (0 : ℝ))).mono ?_
    rintro W ⟨⟨⟨hTs_pos, hTs_le⟩, hRW⟩, hW⟩
    have hBW : B W ≤ T_sym W * awgnCapacity W snr := by
      rw [classicDataRate_def] at hRW
      exact (div_le_iff₀ hTs_pos).mp hRW |>.trans_eq (mul_comm _ _)
    have hTs_bound : T_sym W ≤ M := by
      have h1 := hTs_le
      simp only [Real.norm_of_nonneg hTs_pos.le, norm_one, mul_one] at h1
      exact h1
    have hcap_nn : 0 ≤ awgnCapacity W snr := by
      rw [awgnCapacity_def]
      exact mul_nonneg hW.le hlog_nn
    have hmul_le : T_sym W * awgnCapacity W snr ≤ M * awgnCapacity W snr :=
      mul_le_mul_of_nonneg_right hTs_bound hcap_nn
    have hcap_eq : M * awgnCapacity W snr = fixedSnrMaxBits (M * Real.logb 2 (1 + snr)) W := by
      rw [awgnCapacity_def, fixedSnrMaxBits_def]
      ring
    exact hBW.trans (hmul_le.trans_eq hcap_eq)
  have ho := (tendsto_normScThroughput_zero_of_fixed_snr hB₀ hBmax hT).1
  have hTsym_o : T_sym =o[Filter.atTop] T :=
    hTsym_bdd.trans_isLittleO (isLittleO_const_atTop 1 hT_top)
  exact tendsto_scThroughputFun_zero_of_isLimitLittleO hI hT_top hTsym_o ho

/-- Comp-Limited Signal Regime: a signal waveform with maximum message bit growth $B_{\max}$ and
computational complexity lower bound $\mathcal{L}$ is computation-limited (comp-limited) along a
filter $l$ if its SC algorithmic capacity $SC_C(W) = B_{\max}(W)/\mathcal{L}(W)$ nullifies to
$0$ along $l$. -/
def IsCompLimited (l : Filter α) (B_max L : α → ℝ) : Prop :=
  Filter.Tendsto (scCapacity B_max L) l (nhds 0)

/-- Definitional unfolding of `IsCompLimited`. -/
theorem isCompLimited_def (l : Filter α) (B_max L : α → ℝ) :
    IsCompLimited l B_max L = Filter.Tendsto (scCapacity B_max L) l (nhds 0) := by
  rfl

@[simp, grind =]
theorem isCompLimited_iff (l : Filter α) (B_max L : α → ℝ) :
    IsCompLimited l B_max L ↔ Filter.Tendsto (scCapacity B_max L) l (nhds 0) := by
  rfl

/-- A waveform is comp-limited if and only if $B_{\max} = o(\mathcal{L})$ in the limit-based
sense. -/
theorem isCompLimited_iff_isLimitLittleO (l : Filter α) (B_max L : α → ℝ) :
    IsCompLimited l B_max L ↔ IsLimitLittleO l B_max L := by
  have heq : scCapacity B_max L = fun W ↦ B_max W / L W :=
    funext (scCapacity_def B_max L)
  rw [isCompLimited_iff, isLimitLittleO_iff, heq]

/-- Under the standing assumption that $B_{\max}(W)/\mathcal{L}(W)$ has a non-negative limit in
$[0, \infty]$ along a non-trivial filter $l$, a waveform is comp-limited if and only if
$B_{\max}(W) \neq \Omega(\mathcal{L}(W))$. -/
theorem isCompLimited_iff_not_isLimitBigOmega [l.NeBot] {B_max L : α → ℝ}
    (hlim : HasAsymptoticRatioLimit l B_max L) :
    IsCompLimited l B_max L ↔ ¬ IsLimitBigOmega l B_max L := by
  rw [isCompLimited_iff_isLimitLittleO]
  exact isLimitLittleO_iff_not_isLimitBigOmega hlim

/-- When the ratio $\mathcal{L}(W)/B_{\max}(W)$ is eventually strictly positive, a waveform is
comp-limited if and only if the computational lower bound grows strictly faster than the maximum
bit count, i.e., $\mathcal{L} = \omega(B_{\max})$. -/
theorem isCompLimited_iff_isLimitLittleOmega_symm {B_max L : α → ℝ}
    (hpos : ∀ᶠ W in l, 0 < L W / B_max W) :
    IsCompLimited l B_max L ↔ IsLimitLittleOmega l L B_max := by
  rw [isCompLimited_iff_isLimitLittleO]
  exact (isLimitLittleOmega_iff_isLimitLittleO_symm hpos).symm

/-- In a comp-limited signal regime, every signal implementation whose bit count satisfies
$0 \le B(W) \le B_{\max}(W)$ and whose instruction count obeys the problem lower bound
$0 < \mathcal{L}(W) \le T(W)$ has vanishing hardware-normalized SC throughput
$\lim_{W \to l} B(W)/T(W) = 0$. -/
theorem tendsto_normScThroughput_zero_of_isCompLimited {B B_max T L : α → ℝ}
    (hcomp : IsCompLimited l B_max L)
    (hB₀ : ∀ᶠ W in l, 0 ≤ B W) (hB : ∀ᶠ W in l, B W ≤ B_max W)
    (hL₀ : ∀ᶠ W in l, 0 < L W) (hL : ∀ᶠ W in l, L W ≤ T W) :
    Filter.Tendsto (normScThroughput B T) l (nhds 0) := by
  have hlow : ∀ᶠ W in l, 0 ≤ normScThroughput B T W :=
    ((hB₀.and hL₀).and hL).mono fun W ⟨⟨hB₀W, hL₀W⟩, hLW⟩ ↦ by
      rw [normScThroughput_def]
      exact div_nonneg hB₀W (hL₀W.le.trans hLW)
  have hhigh : ∀ᶠ W in l, normScThroughput B T W ≤ scCapacity B_max L W :=
    (((hB₀.and hB).and hL₀).and hL).mono fun W ⟨⟨⟨hB₀W, hBW⟩, hL₀W⟩, hLW⟩ ↦
      normScThroughput_le_scCapacity hB₀W hBW hL₀W hLW
  rw [isCompLimited_iff] at hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp hlow hhigh

/-- In a comp-limited signal regime with fixed finite processor instruction rate $\mathcal{I} > 0$
and eventually nonnegative symbol duration $T_{\mathrm{sym}}(W) \ge 0$, every signal implementation
satisfying $0 \le B(W) \le B_{\max}(W)$ and $0 < \mathcal{L}(W) \le T(W)$ experiences vanishing
spectro-computational throughput $\lim_{W \to l} SC_R(W) = 0$. -/
theorem tendsto_scThroughputFun_zero_of_isCompLimited {B B_max T L T_sym : α → ℝ} {I : ℝ}
    (hI : 0 < I) (hTsym : ∀ᶠ W in l, 0 ≤ T_sym W) (hcomp : IsCompLimited l B_max L)
    (hB₀ : ∀ᶠ W in l, 0 ≤ B W) (hB : ∀ᶠ W in l, B W ≤ B_max W)
    (hL₀ : ∀ᶠ W in l, 0 < L W) (hL : ∀ᶠ W in l, L W ≤ T W) :
    Filter.Tendsto (fun W ↦ scThroughputFun B T I T_sym W) l (nhds 0) := by
  have hnorm := tendsto_normScThroughput_zero_of_isCompLimited hcomp hB₀ hB hL₀ hL
  have halg : Filter.Tendsto (fun W ↦ I * normScThroughput B T W) l (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hnorm
  have hlow : ∀ᶠ W in l, 0 ≤ scThroughputFun B T I T_sym W :=
    (((hB₀.and hL₀).and hL).and hTsym).mono fun W ⟨⟨⟨hB₀W, hL₀W⟩, hLW⟩, hTsW⟩ ↦ by
      rw [scThroughputFun_def]
      exact div_nonneg hB₀W (add_nonneg (compTime_nonneg (hL₀W.le.trans hLW) hI.le) hTsW)
  have hhigh : ∀ᶠ W in l, scThroughputFun B T I T_sym W ≤ I * normScThroughput B T W :=
    (((hB₀.and hL₀).and hL).and hTsym).mono fun W ⟨⟨⟨hB₀W, hL₀W⟩, hLW⟩, hTsW⟩ ↦ by
      have hTW : 0 < T W := hL₀W.trans_le hLW
      have hle := scThroughputFun_le_algThroughput hB₀W hTW hI hTsW
      rwa [algThroughput_eq, mul_div_assoc, ← normScThroughput_def] at hle
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds halg hlow hhigh

/-- Constant-$T_{\mathrm{sym}}$ specialization of `tendsto_scThroughputFun_zero_of_isCompLimited`.
-/
theorem tendsto_scThroughput_zero_of_isCompLimited {B B_max T L : α → ℝ} {I T_sym : ℝ}
    (hI : 0 < I) (hTsym : 0 ≤ T_sym) (hcomp : IsCompLimited l B_max L)
    (hB₀ : ∀ᶠ W in l, 0 ≤ B W) (hB : ∀ᶠ W in l, B W ≤ B_max W)
    (hL₀ : ∀ᶠ W in l, 0 < L W) (hL : ∀ᶠ W in l, L W ≤ T W) :
    Filter.Tendsto (fun W ↦ scThroughput B T I T_sym W) l (nhds 0) := by
  have hfun := tendsto_scThroughputFun_zero_of_isCompLimited hI (Eventually.of_forall fun _ ↦ hTsym)
    hcomp hB₀ hB hL₀ hL
  simpa only [← scThroughput_eq_scThroughputFun] using hfun

/-- In a comp-limited signal regime, to sustain a strictly positive spectro-computational
throughput floor $SC_R(W) \ge r > 0$ for an implementation obeying $0 \le B(W) \le B_{\max}(W)$,
$0 < \mathcal{L}(W) \le T(W)$, $T_{\mathrm{sym}}(W) \ge 0$, and $\mathcal{I}(W) > 0$, the
computational resources of the baseband processor must grow without bound:
$\lim_{W \to l} \mathcal{I}(W) = \infty$. -/
theorem tendsto_processor_rate_atTop_of_isCompLimited_fun {B B_max T L T_sym I_fn : α → ℝ}
    {r : ℝ} (hr : 0 < r) (hTsym : ∀ᶠ W in l, 0 ≤ T_sym W) (hcomp : IsCompLimited l B_max L)
    (hB₀ : ∀ᶠ W in l, 0 ≤ B W) (hB : ∀ᶠ W in l, B W ≤ B_max W)
    (hL₀ : ∀ᶠ W in l, 0 < L W) (hL : ∀ᶠ W in l, L W ≤ T W)
    (hI : ∀ᶠ W in l, 0 < I_fn W)
    (hrate : ∀ᶠ W in l, r ≤ scThroughputFun B T (I_fn W) T_sym W) :
    Filter.Tendsto I_fn l Filter.atTop := by
  have hbound : ∀ᶠ W in l, 0 < scCapacity B_max L W ∧
      r * (scCapacity B_max L W)⁻¹ ≤ I_fn W := by
    refine ((((((hB₀.and hB).and hL₀).and hL).and hTsym).and hI).and hrate).mono ?_
    rintro W ⟨⟨⟨⟨⟨⟨hB₀W, hBW⟩, hL₀W⟩, hLW⟩, hTsW⟩, hIW⟩, hrW⟩
    have hsc_le_cap := scThroughputFun_le_mul_scCapacity hIW hTsW hB₀W hBW hL₀W hLW
    have hr_le : r ≤ I_fn W * scCapacity B_max L W := hrW.trans hsc_le_cap
    have hcap_pos : 0 < scCapacity B_max L W := by
      by_contra hle
      push Not at hle
      have hmul_nonpos : I_fn W * scCapacity B_max L W ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hIW.le hle
      linarith
    refine ⟨hcap_pos, ?_⟩
    rwa [← div_eq_mul_inv, div_le_iff₀ hcap_pos]
  have hcap_pos : ∀ᶠ W in l, scCapacity B_max L W ∈ Set.Ioi (0 : ℝ) :=
    hbound.mono fun W hW ↦ hW.1
  rw [isCompLimited_iff] at hcomp
  have hnhds : Filter.Tendsto (scCapacity B_max L) l (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcomp hcap_pos
  have hinv_top : Filter.Tendsto (fun W ↦ (scCapacity B_max L W)⁻¹) l Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hnhds
  have hmul_top : Filter.Tendsto (fun W ↦ r * (scCapacity B_max L W)⁻¹) l Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hr hinv_top
  exact Filter.tendsto_atTop_mono' l (hbound.mono fun W hW ↦ hW.2) hmul_top

/-- Constant-$T_{\mathrm{sym}}$ specialization of
`tendsto_processor_rate_atTop_of_isCompLimited_fun`. -/
theorem tendsto_processor_rate_atTop_of_isCompLimited {B B_max T L I_fn : α → ℝ} {T_sym r : ℝ}
    (hr : 0 < r) (hTsym : 0 ≤ T_sym) (hcomp : IsCompLimited l B_max L)
    (hB₀ : ∀ᶠ W in l, 0 ≤ B W) (hB : ∀ᶠ W in l, B W ≤ B_max W)
    (hL₀ : ∀ᶠ W in l, 0 < L W) (hL : ∀ᶠ W in l, L W ≤ T W)
    (hI : ∀ᶠ W in l, 0 < I_fn W)
    (hrate : ∀ᶠ W in l, r ≤ scThroughput B T (I_fn W) T_sym W) :
    Filter.Tendsto I_fn l Filter.atTop := by
  refine tendsto_processor_rate_atTop_of_isCompLimited_fun hr
    (Eventually.of_forall fun _ ↦ hTsym) hcomp hB₀ hB hL₀ hL hI ?_
  simpa only [scThroughput_eq_scThroughputFun] using hrate

end CompLimitedRegime

end Papers.arxiv_2310_05794
