module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhu, Yifeng Xiong, Junsheng Mu, Ronghui
   Zhang, Xiaojun Jing, "Efficient Spectrum Sharing Between Coexisting OFDM Radar and Downlink
   Multiuser Communication Systems", arXiv:2308.02298 (v1), https://arxiv.org/abs/2308.02298.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Papers.arxiv_2308_02298.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Decomposition and Two-User Subcarrier Concentration Analysis

This module formalizes the subcarrier power decomposition (Equation (9)) and the two-user
concentration analysis (Equations (10)–(14)) from Section III-A of the paper, showing that when
the multiplexing penalty parameter satisfies $\eta \ge 1/2$, allocating a subcarrier's power
exclusively to the user with smaller effective noise-plus-interference ratio $\zeta_{n,1} \le
\zeta_{n,2}$ always outperforms or matches splitting power between two users.

## Main declarations

- `Papers.arxiv_2308_02298.subcarrierTotalPower`: total communication transmit power
  $W_n = \sum_{k=1}^K w_{n,k}$ on subcarrier $n$.
- `Papers.arxiv_2308_02298.otherUsersPower`: power $\delta_{n,k} = \sum_{i \ne k} w_{n,i}$
  allocated to users other than $k$ on subcarrier $n$.
- `Papers.arxiv_2308_02298.effectiveNoiseRatio`: normalized inverse
  signal-to-interference-and-noise ratio
  $\zeta_{n,k} = \frac{s_{n,k}^2 P_n^r + \sigma_{c,k}^2}{h_{n,k}^2}$.
- `Papers.arxiv_2308_02298.relaxedSubcarrierRate_eq_logb_otherUsersPower`: rewritten subcarrier
  rate in terms of $W_n$, $\delta_{n,k}$, and $\zeta_{n,k}$.
- `Papers.arxiv_2308_02298.twoUserShareFn`: two-user rational sharing function $f(\delta_{n,1})$.
- `Papers.arxiv_2308_02298.twoUserShareFn_le`: inequality $f(\delta_{n,1}) \le W_n / \zeta_{n,1}$
  for $\eta \ge 1/2$ and $0 < \zeta_{n,1} \le \zeta_{n,2}$.
- `Papers.arxiv_2308_02298.twoUser_logb_rate_le`: two-user logarithmic rate concentration
  inequality.
- `Papers.arxiv_2308_02298.hasDerivAt_twoUserShareFn`: derivative formula for $f'(\delta_{n,1})$.
- `Papers.arxiv_2308_02298.twoUserShareDerivDiff_le_zero`: non-positivity of the
  second-minus-third derivative difference term on $0 \le \delta_{n,1} \le W_n / 2$.
- `Papers.arxiv_2308_02298.twoUserShareDerivTerm1_le_zero_iff_eta`: equivalence between
  non-positivity of the leading derivative term on $0 \le \delta_{n,1} < W_n / 2$ and
  $\eta \ge \frac{1}{2} + \frac{\zeta_{n,1} - \zeta_{n,2}}{2(W_n - 2\delta_{n,1})}$.

## Source correspondence

- `relaxedSubcarrierRate_eq_logb_otherUsersPower`: Equation (9) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `twoUser_logb_rate_le`: `\label{11}` (Equation (10)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `twoUserShareFn` and `twoUserShareFn_le`: `\label{10}` (Equation (11)) in
  `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `hasDerivAt_twoUserShareFn`: `\label{18}` (Equation (12)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `twoUserShareDerivDiff_le_zero`: `\label{leq}` (Equation (13)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `twoUserShareDerivTerm1_le_zero_iff_eta` and `twoUserShareDeriv_le_zero_of_lt_half`:
  `\label{eta}` (Equation (14)) in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02298

open Finset

section PowerDecomposition

variable {N K : ℕ}

/-- Total communication transmit power allocated to subcarrier $n$:
$W_n = \sum_{k=1}^K w_{n,k}$. -/
def subcarrierTotalPower (w : Fin N → Fin K → ℝ) (n : Fin N) : ℝ :=
  ∑ k : Fin K, w n k

theorem subcarrierTotalPower_def (w : Fin N → Fin K → ℝ) (n : Fin N) :
    subcarrierTotalPower w n = ∑ k : Fin K, w n k :=
  rfl

/-- Communication power allocated to all users other than $k$ on subcarrier $n$:
$\delta_{n,k} = \sum_{i \ne k} w_{n,i}$. -/
def otherUsersPower (w : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  ∑ i ∈ univ.erase k, w n i

theorem otherUsersPower_def (w : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) :
    otherUsersPower w n k = ∑ i ∈ univ.erase k, w n i :=
  rfl

/-- For every subcarrier $n$ and user $k$, $W_n = w_{n,k} + \delta_{n,k}$. -/
theorem subcarrierTotalPower_eq_add_otherUsersPower
    (w : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) :
    subcarrierTotalPower w n = w n k + otherUsersPower w n k := by
  unfold subcarrierTotalPower otherUsersPower
  exact (add_sum_erase univ (fun i ↦ w n i) (mem_univ k)).symm

/-- For every subcarrier $n$ and user $k$, $w_{n,k} = W_n - \delta_{n,k}$. -/
theorem alloc_eq_subcarrierTotalPower_sub_otherUsersPower
    (w : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) :
    w n k = subcarrierTotalPower w n - otherUsersPower w n k := by
  linarith [subcarrierTotalPower_eq_add_otherUsersPower w n k]

/-- Normalized effective noise-plus-radar-interference ratio for user $k$ on subcarrier $n$:
$\zeta_{n,k} = \frac{s_{n,k}^2 P_n^r + \sigma_{c,k}^2}{h_{n,k}^2}$. -/
noncomputable def effectiveNoiseRatio (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (pR : Fin N → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  ((s n k) ^ 2 * pR n + (σc k) ^ 2) / (h n k) ^ 2

theorem effectiveNoiseRatio_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (pR : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    effectiveNoiseRatio h s σc pR n k =
      ((s n k) ^ 2 * pR n + (σc k) ^ 2) / (h n k) ^ 2 :=
  rfl

theorem effectiveNoiseRatio_eq_add (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (pR : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    effectiveNoiseRatio h s σc pR n k =
      (s n k) ^ 2 / (h n k) ^ 2 * pR n + (σc k) ^ 2 / (h n k) ^ 2 := by
  unfold effectiveNoiseRatio
  ring

theorem effectiveNoiseRatio_pos {h s : Fin N → Fin K → ℝ} {σc : Fin K → ℝ}
    {pR : Fin N → ℝ} (n : Fin N) (k : Fin K)
    (hh : h n k ≠ 0) (hσ : σc k ≠ 0) (hpR : 0 ≤ pR n) :
    0 < effectiveNoiseRatio h s σc pR n k := by
  unfold effectiveNoiseRatio
  have hsq : 0 < (h n k) ^ 2 := sq_pos_of_ne_zero hh
  have hσsq : 0 < (σc k) ^ 2 := sq_pos_of_ne_zero hσ
  have hnum : 0 < (s n k) ^ 2 * pR n + (σc k) ^ 2 := by positivity
  exact div_pos hnum hsq

/-- Rewriting the relaxed communication rate on subcarrier $n$ in terms of total subcarrier power
$W_n$, other-user power $\delta_{n,k}$, and effective noise ratio $\zeta_{n,k}$:
$R_{n,k}^{\mathrm{rel}} =
  \log_2(1 + \frac{W_n - \delta_{n,k}}{\zeta_{n,k} + \eta \delta_{n,k}})$. -/
theorem relaxedSubcarrierRate_eq_logb_otherUsersPower
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (k : Fin K)
    (hh : h n k ≠ 0) :
    relaxedSubcarrierRate h s σc η w pR n k =
      Real.logb 2 (1 + (subcarrierTotalPower w n - otherUsersPower w n k) /
        (effectiveNoiseRatio h s σc pR n k + η * otherUsersPower w n k)) := by
  rw [relaxedSubcarrierRate_def, ← alloc_eq_subcarrierTotalPower_sub_otherUsersPower]
  congr 2
  have hsq_ne : (h n k) ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hpen : (∑ i ∈ univ.erase k, (h n k) ^ 2 * w n i) =
      (h n k) ^ 2 * otherUsersPower w n k := by
    rw [otherUsersPower_def, mul_sum]
  rw [hpen, effectiveNoiseRatio_def]
  have hdenom :
      (s n k) ^ 2 * pR n + η * ((h n k) ^ 2 * otherUsersPower w n k) + (σc k) ^ 2 =
      (h n k) ^ 2 * (((s n k) ^ 2 * pR n + (σc k) ^ 2) / (h n k) ^ 2 +
        η * otherUsersPower w n k) := by
    field_simp [hsq_ne]
    ring
  rw [hdenom, mul_div_mul_left _ _ hsq_ne]

end PowerDecomposition

section TwoUserConcentration

/-- The two-user rational sharing function $f(\delta_{n,1})$:
$f(\delta) = \frac{\delta(W - \delta) + (W - \delta)(\zeta_2 + \eta(W - \delta)) +
  \delta(\zeta_1 + \eta \delta)}{(\zeta_1 + \eta \delta)(\zeta_2 + \eta(W - \delta))}$. -/
noncomputable def twoUserShareFn (W ζ₁ ζ₂ η δ : ℝ) : ℝ :=
  (δ * (W - δ) + (W - δ) * (ζ₂ + η * (W - δ)) + δ * (ζ₁ + η * δ)) /
    ((ζ₁ + η * δ) * (ζ₂ + η * (W - δ)))

theorem twoUserShareFn_def (W ζ₁ ζ₂ η δ : ℝ) :
    twoUserShareFn W ζ₁ ζ₂ η δ =
      (δ * (W - δ) + (W - δ) * (ζ₂ + η * (W - δ)) + δ * (ζ₁ + η * δ)) /
        ((ζ₁ + η * δ) * (ζ₂ + η * (W - δ))) :=
  rfl

/-- Product expansion identity:
$1 + f(\delta) = (1 + \frac{W - \delta}{\zeta_1 + \eta \delta})
  (1 + \frac{\delta}{\zeta_2 + \eta(W - \delta)})$. -/
theorem one_add_twoUserShareFn {W ζ₁ ζ₂ η δ : ℝ}
    (h₁ : ζ₁ + η * δ ≠ 0) (h₂ : ζ₂ + η * (W - δ) ≠ 0) :
    1 + twoUserShareFn W ζ₁ ζ₂ η δ =
      (1 + (W - δ) / (ζ₁ + η * δ)) * (1 + δ / (ζ₂ + η * (W - δ))) := by
  rw [twoUserShareFn_def, one_add_div (mul_ne_zero h₁ h₂), one_add_div h₁, one_add_div h₂,
    div_mul_div_comm]
  congr 1
  ring

/-- At $\delta = 0$, $f(0) = W / \zeta_1$. -/
@[simp]
theorem twoUserShareFn_zero {W ζ₁ ζ₂ η : ℝ}
    (h₂ : ζ₂ + η * W ≠ 0) :
    twoUserShareFn W ζ₁ ζ₂ η 0 = W / ζ₁ := by
  rw [twoUserShareFn_def]
  have hnum :
      (0 * (W - 0) + (W - 0) * (ζ₂ + η * (W - 0)) + 0 * (ζ₁ + η * 0)) =
        W * (ζ₂ + η * W) := by
    ring
  have hden : (ζ₁ + η * 0) * (ζ₂ + η * (W - 0)) = ζ₁ * (ζ₂ + η * W) := by
    ring
  rw [hnum, hden, mul_div_mul_right W ζ₁ h₂]

/-- Exact factored identity for the difference $\frac{W}{\zeta_1} - f(\delta)$. -/
theorem sub_twoUserShareFn_eq {W ζ₁ ζ₂ η δ : ℝ}
    (hζ₁ : ζ₁ ≠ 0) (h₁ : ζ₁ + η * δ ≠ 0) (h₂ : ζ₂ + η * (W - δ) ≠ 0) :
    W / ζ₁ - twoUserShareFn W ζ₁ ζ₂ η δ =
      δ * ((ζ₁ + η * W) * (ζ₂ - ζ₁) + (W - δ) * (2 * η - 1) * ζ₁ + W * η ^ 2 * (W - δ)) /
        (ζ₁ * (ζ₁ + η * δ) * (ζ₂ + η * (W - δ))) := by
  rw [twoUserShareFn_def, div_sub_div _ _ hζ₁ (mul_ne_zero h₁ h₂), ← mul_assoc]
  congr 1 <;> ring

/-- Two-user rational concentration inequality: when $0 < \zeta_1 \le \zeta_2$,
$0 \le \delta \le W$, and $\eta \ge 1/2$, we have $f(\delta) \le W / \zeta_1$. -/
theorem twoUserShareFn_le {W ζ₁ ζ₂ η δ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hδ0 : 0 ≤ δ) (hδW : δ ≤ W) (hη : 1 / 2 ≤ η) :
    twoUserShareFn W ζ₁ ζ₂ η δ ≤ W / ζ₁ := by
  have hW : 0 ≤ W := hδ0.trans hδW
  have hWδ : 0 ≤ W - δ := sub_nonneg.mpr hδW
  have hη0 : 0 ≤ η := by linarith
  have h₁ : 0 < ζ₁ + η * δ := by positivity
  have h₂ : 0 < ζ₂ + η * (W - δ) := by
    have : 0 < ζ₂ := hζ₁.trans_le hζ
    positivity
  have hdiff : 0 ≤ W / ζ₁ - twoUserShareFn W ζ₁ ζ₂ η δ := by
    rw [sub_twoUserShareFn_eq hζ₁.ne' h₁.ne' h₂.ne']
    have hζdiff : 0 ≤ ζ₂ - ζ₁ := sub_nonneg.mpr hζ
    have h2η : 0 ≤ 2 * η - 1 := by linarith
    positivity
  linarith

/-- Strict two-user rational concentration inequality: when $0 < \zeta_1 \le \zeta_2$,
$0 < \delta < W$, and $\eta \ge 1/2$, splitting power strictly reduces $f(\delta)$ below
$W / \zeta_1$. -/
theorem twoUserShareFn_lt {W ζ₁ ζ₂ η δ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hδ0 : 0 < δ) (hδW : δ < W) (hη : 1 / 2 ≤ η) :
    twoUserShareFn W ζ₁ ζ₂ η δ < W / ζ₁ := by
  have hW : 0 < W := hδ0.trans hδW
  have hWδ : 0 < W - δ := sub_pos.mpr hδW
  have hη0 : 0 < η := by linarith
  have h₁ : 0 < ζ₁ + η * δ := by positivity
  have h₂ : 0 < ζ₂ + η * (W - δ) := by
    have : 0 < ζ₂ := hζ₁.trans_le hζ
    positivity
  have hdiff : 0 < W / ζ₁ - twoUserShareFn W ζ₁ ζ₂ η δ := by
    rw [sub_twoUserShareFn_eq hζ₁.ne' h₁.ne' h₂.ne']
    have hζdiff : 0 ≤ ζ₂ - ζ₁ := sub_nonneg.mpr hζ
    have h2η : 0 ≤ 2 * η - 1 := by linarith
    have hpos_core : 0 < W * η ^ 2 * (W - δ) := by positivity
    have hnonneg1 : 0 ≤ (ζ₁ + η * W) * (ζ₂ - ζ₁) := by positivity
    have hnonneg2 : 0 ≤ (W - δ) * (2 * η - 1) * ζ₁ := by positivity
    have hnum_inner :
        0 < (ζ₁ + η * W) * (ζ₂ - ζ₁) + (W - δ) * (2 * η - 1) * ζ₁ + W * η ^ 2 * (W - δ) := by
      linarith
    positivity
  linarith

/-- Two-user logarithmic sum-rate concentration inequality: when $0 < \zeta_1 \le \zeta_2$,
$0 \le \delta \le W$, and $\eta \ge 1/2$, allocating all power $W$ to user $1$ achieves at least
the sum of the two users' shared rates. -/
theorem twoUser_logb_rate_le {W ζ₁ ζ₂ η δ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hδ0 : 0 ≤ δ) (hδW : δ ≤ W) (hη : 1 / 2 ≤ η) :
    Real.logb 2 (1 + (W - δ) / (ζ₁ + η * δ)) +
        Real.logb 2 (1 + δ / (ζ₂ + η * (W - δ))) ≤
      Real.logb 2 (1 + W / ζ₁) := by
  have hW : 0 ≤ W := hδ0.trans hδW
  have hWδ : 0 ≤ W - δ := sub_nonneg.mpr hδW
  have hη0 : 0 ≤ η := by linarith
  have h₁ : 0 < ζ₁ + η * δ := by positivity
  have h₂ : 0 < ζ₂ + η * (W - δ) := by
    have : 0 < ζ₂ := hζ₁.trans_le hζ
    positivity
  have hfactor1 : 0 < 1 + (W - δ) / (ζ₁ + η * δ) := by positivity
  have hfactor2 : 0 < 1 + δ / (ζ₂ + η * (W - δ)) := by positivity
  rw [← Real.logb_mul hfactor1.ne' hfactor2.ne', ← one_add_twoUserShareFn h₁.ne' h₂.ne']
  have hprod_pos : 0 < 1 + twoUserShareFn W ζ₁ ζ₂ η δ := by
    rw [one_add_twoUserShareFn h₁.ne' h₂.ne']
    positivity
  have hW_pos : 0 < 1 + W / ζ₁ := by positivity
  exact (Real.strictMonoOn_logb (by norm_num)).monotoneOn
    (Set.mem_Ioi.mpr hprod_pos) (Set.mem_Ioi.mpr hW_pos)
    (by linarith [twoUserShareFn_le hζ₁ hζ hδ0 hδW hη])

/-- Strict two-user logarithmic sum-rate inequality when both users receive positive power
($0 < \delta < W$) and $\eta \ge 1/2$. -/
theorem twoUser_logb_rate_lt {W ζ₁ ζ₂ η δ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hδ0 : 0 < δ) (hδW : δ < W) (hη : 1 / 2 ≤ η) :
    Real.logb 2 (1 + (W - δ) / (ζ₁ + η * δ)) +
        Real.logb 2 (1 + δ / (ζ₂ + η * (W - δ))) <
      Real.logb 2 (1 + W / ζ₁) := by
  have hW : 0 < W := hδ0.trans hδW
  have hWδ : 0 < W - δ := sub_pos.mpr hδW
  have hη0 : 0 < η := by linarith
  have h₁ : 0 < ζ₁ + η * δ := by positivity
  have h₂ : 0 < ζ₂ + η * (W - δ) := by
    have : 0 < ζ₂ := hζ₁.trans_le hζ
    positivity
  have hfactor1 : 0 < 1 + (W - δ) / (ζ₁ + η * δ) := by positivity
  have hfactor2 : 0 < 1 + δ / (ζ₂ + η * (W - δ)) := by positivity
  rw [← Real.logb_mul hfactor1.ne' hfactor2.ne', ← one_add_twoUserShareFn h₁.ne' h₂.ne']
  have hprod_pos : 0 < 1 + twoUserShareFn W ζ₁ ζ₂ η δ := by
    rw [one_add_twoUserShareFn h₁.ne' h₂.ne']
    positivity
  have hW_pos : 0 < 1 + W / ζ₁ := by positivity
  exact Real.strictMonoOn_logb (by norm_num)
    (Set.mem_Ioi.mpr hprod_pos) (Set.mem_Ioi.mpr hW_pos)
    (by linarith [twoUserShareFn_lt hζ₁ hζ hδ0 hδW hη])

/-- First term of the derivative $f'(\delta_{n,1})$ (with repaired denominator factor
$\eta(W_n - \delta_{n,1}) + \zeta_{n,2}$):
$\frac{-2\eta(W - \delta) + 2\eta \delta + W - 2\delta - \zeta_2 + \zeta_1}{(\eta \delta +
  \zeta_1)(\eta(W - \delta) + \zeta_2)}$. -/
noncomputable def twoUserShareDerivTerm1 (W ζ₁ ζ₂ η δ : ℝ) : ℝ :=
  (-2 * η * (W - δ) + 2 * η * δ + W - 2 * δ - ζ₂ + ζ₁) /
    ((η * δ + ζ₁) * (η * (W - δ) + ζ₂))

theorem twoUserShareDerivTerm1_def (W ζ₁ ζ₂ η δ : ℝ) :
    twoUserShareDerivTerm1 W ζ₁ ζ₂ η δ =
      (-2 * η * (W - δ) + 2 * η * δ + W - 2 * δ - ζ₂ + ζ₁) /
        ((η * δ + ζ₁) * (η * (W - δ) + ζ₂)) :=
  rfl

/-- Verbatim printed first term of $f'(\delta_{n,1})$ in Equation (12) of the paper, containing
the typographic denominator factor $\zeta_1(W - \delta) + \zeta_2$. -/
noncomputable def twoUserShareDerivTerm1Verbatim (W ζ₁ ζ₂ η δ : ℝ) : ℝ :=
  (-2 * η * (W - δ) + 2 * η * δ + W - 2 * δ - ζ₂ + ζ₁) /
    ((η * δ + ζ₁) * (ζ₁ * (W - δ) + ζ₂))

theorem twoUserShareDerivTerm1Verbatim_def (W ζ₁ ζ₂ η δ : ℝ) :
    twoUserShareDerivTerm1Verbatim W ζ₁ ζ₂ η δ =
      (-2 * η * (W - δ) + 2 * η * δ + W - 2 * δ - ζ₂ + ζ₁) /
        ((η * δ + ζ₁) * (ζ₁ * (W - δ) + ζ₂)) :=
  rfl

/-- Difference between the second and third terms of $f'(\delta_{n,1})$ in Equations (12) and (13):
$\frac{\eta N(\delta)}{(\eta \delta + \zeta_1)(\eta(W - \delta) + \zeta_2)^2} -
  \frac{\eta N(\delta)}{(\eta \delta + \zeta_1)^2(\eta(W - \delta) + \zeta_2)}$. -/
noncomputable def twoUserShareDerivDiff (W ζ₁ ζ₂ η δ : ℝ) : ℝ :=
  let num := η * (W - δ) ^ 2 + δ * (η * δ + ζ₁) + ζ₂ * (W - δ) + δ * (W - δ)
  η * num / ((η * δ + ζ₁) * (η * (W - δ) + ζ₂) ^ 2) -
    η * num / ((η * δ + ζ₁) ^ 2 * (η * (W - δ) + ζ₂))

theorem twoUserShareDerivDiff_def (W ζ₁ ζ₂ η δ : ℝ) :
    twoUserShareDerivDiff W ζ₁ ζ₂ η δ =
      (let num := η * (W - δ) ^ 2 + δ * (η * δ + ζ₁) + ζ₂ * (W - δ) + δ * (W - δ)
       η * num / ((η * δ + ζ₁) * (η * (W - δ) + ζ₂) ^ 2) -
         η * num / ((η * δ + ζ₁) ^ 2 * (η * (W - δ) + ζ₂))) :=
  rfl

/-- Factored single-fraction form of `twoUserShareDerivDiff`. -/
theorem twoUserShareDerivDiff_eq {W ζ₁ ζ₂ η δ : ℝ}
    (h₁ : η * δ + ζ₁ ≠ 0) (h₂ : η * (W - δ) + ζ₂ ≠ 0) :
    twoUserShareDerivDiff W ζ₁ ζ₂ η δ =
      η * (η * (W - δ) ^ 2 + δ * (η * δ + ζ₁) + ζ₂ * (W - δ) + δ * (W - δ)) *
        ((η * δ + ζ₁) - (η * (W - δ) + ζ₂)) /
        ((η * δ + ζ₁) ^ 2 * (η * (W - δ) + ζ₂) ^ 2) := by
  unfold twoUserShareDerivDiff
  dsimp only
  have hd1 : (η * δ + ζ₁) * (η * (W - δ) + ζ₂) ^ 2 ≠ 0 :=
    mul_ne_zero h₁ (pow_ne_zero 2 h₂)
  have hd2 : (η * δ + ζ₁) ^ 2 * (η * (W - δ) + ζ₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h₁) h₂
  have hd3 : (η * δ + ζ₁) ^ 2 * (η * (W - δ) + ζ₂) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂)
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

/-- Exact derivative formula for $f(\delta_{n,1})$ with respect to $\delta_{n,1}$ (Equation (12)
with repaired first-term denominator). -/
theorem hasDerivAt_twoUserShareFn {W ζ₁ ζ₂ η δ : ℝ}
    (h₁ : η * δ + ζ₁ ≠ 0) (h₂ : η * (W - δ) + ζ₂ ≠ 0) :
    HasDerivAt (twoUserShareFn W ζ₁ ζ₂ η)
      (twoUserShareDerivTerm1 W ζ₁ ζ₂ η δ + twoUserShareDerivDiff W ζ₁ ζ₂ η δ) δ := by
  unfold twoUserShareFn
  have hxx : HasDerivAt (fun x : ℝ ↦ x * x) (1 * δ + δ * 1) δ :=
    (hasDerivAt_id δ).mul (hasDerivAt_id δ)
  have hnum : HasDerivAt
      (fun x ↦ x * (W - x) + (W - x) * (ζ₂ + η * (W - x)) + x * (ζ₁ + η * x))
      (-2 * η * (W - δ) + 2 * η * δ + W - 2 * δ - ζ₂ + ζ₁) δ := by
    have hpoly :
        (fun x ↦ x * (W - x) + (W - x) * (ζ₂ + η * (W - x)) + x * (ζ₁ + η * x)) =
        (fun x ↦ ((2 * η - 1) * (x * x) + (W - 2 * η * W - ζ₂ + ζ₁) * x) +
          (W * ζ₂ + η * W ^ 2)) := by
      ext x
      ring
    rw [hpoly]
    have h1 := (hxx.const_mul (2 * η - 1)).add
      ((hasDerivAt_id δ).const_mul (W - 2 * η * W - ζ₂ + ζ₁))
    have h2 := h1.add (hasDerivAt_const δ (W * ζ₂ + η * W ^ 2))
    convert h2 using 1
    · ext x
      dsimp
    · ring
  have hden : HasDerivAt
      (fun x ↦ (ζ₁ + η * x) * (ζ₂ + η * (W - x)))
      (η * (ζ₂ + η * (W - δ)) - η * (ζ₁ + η * δ)) δ := by
    have hpoly :
        (fun x ↦ (ζ₁ + η * x) * (ζ₂ + η * (W - x))) =
        (fun x ↦ ((-η ^ 2) * (x * x) + (η * ζ₂ + η ^ 2 * W - η * ζ₁) * x) +
          (ζ₁ * ζ₂ + ζ₁ * η * W)) := by
      ext x
      ring
    rw [hpoly]
    have h1 := (hxx.const_mul (-η ^ 2)).add
      ((hasDerivAt_id δ).const_mul (η * ζ₂ + η ^ 2 * W - η * ζ₁))
    have h2 := h1.add (hasDerivAt_const δ (ζ₁ * ζ₂ + ζ₁ * η * W))
    convert h2 using 1
    · ext x
      dsimp
    · ring
  have h₁' : ζ₁ + η * δ ≠ 0 := by
    intro hzero
    apply h₁
    linarith
  have h₂' : ζ₂ + η * (W - δ) ≠ 0 := by
    intro hzero
    apply h₂
    linarith
  have hden_ne : (ζ₁ + η * δ) * (ζ₂ + η * (W - δ)) ≠ 0 := mul_ne_zero h₁' h₂'
  convert hnum.div hden hden_ne using 1
  rw [twoUserShareDerivDiff_eq h₁ h₂]
  unfold twoUserShareDerivTerm1
  have hd12 : (η * δ + ζ₁) * (η * (W - δ) + ζ₂) ≠ 0 := mul_ne_zero h₁ h₂
  have hd12_sq : (η * δ + ζ₁) ^ 2 * (η * (W - δ) + ζ₂) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂)
  rw [div_add_div _ _ hd12 hd12_sq,
    div_eq_div_iff (mul_ne_zero hd12 hd12_sq) (pow_ne_zero 2 hden_ne)]
  ring

/-- Counterexample showing that the verbatim denominator factor $\zeta_1(W - \delta) + \zeta_2$ in
Equation (12) differs from the actual derivative $f'(\delta)$ when $\zeta_1 \ne \eta$
(specifically at $W = 2, \zeta_1 = 2, \zeta_2 = 2, \eta = 1, \delta = 0$). -/
theorem twoUserShareDerivTerm1Verbatim_ne_true_deriv :
    twoUserShareDerivTerm1Verbatim 2 2 2 1 0 + twoUserShareDerivDiff 2 2 2 1 0 ≠
      twoUserShareDerivTerm1 2 2 2 1 0 + twoUserShareDerivDiff 2 2 2 1 0 := by
  norm_num [twoUserShareDerivTerm1Verbatim, twoUserShareDerivTerm1, twoUserShareDerivDiff]

/-- Equation (13) (`\label{leq}`): on the half-interval $0 \le \delta \le W / 2$ (where
$\eta \delta + \zeta_1 \le \eta(W - \delta) + \zeta_2$), the difference between the second and
third terms of $f'(\delta)$ is non-positive. -/
theorem twoUserShareDerivDiff_le_zero {W ζ₁ ζ₂ η δ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hη : 0 ≤ η) (hδ0 : 0 ≤ δ) (hδhalf : 2 * δ ≤ W) :
    twoUserShareDerivDiff W ζ₁ ζ₂ η δ ≤ 0 := by
  have hWδ : 0 ≤ W - δ := by linarith
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  have h₁ : 0 < η * δ + ζ₁ := by positivity
  have h₂ : 0 < η * (W - δ) + ζ₂ := by positivity
  rw [twoUserShareDerivDiff_eq h₁.ne' h₂.ne']
  have hnum_nonneg :
      0 ≤ η * (η * (W - δ) ^ 2 + δ * (η * δ + ζ₁) + ζ₂ * (W - δ) + δ * (W - δ)) := by
    positivity
  have hsub_nonpos : (η * δ + ζ₁) - (η * (W - δ) + ζ₂) ≤ 0 := by
    have hηdiff : 0 ≤ η * (W - 2 * δ) := mul_nonneg hη (by linarith)
    linarith
  have hden_pos : 0 < (η * δ + ζ₁) ^ 2 * (η * (W - δ) + ζ₂) ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hnum_nonneg hsub_nonpos) hden_pos.le

/-- Equation (14) (`\label{eta}`): when $0 < \zeta_1 \le \zeta_2$, $\eta \ge 0$, and
$0 \le \delta < W / 2$ (so $W - 2\delta > 0$), the first derivative term is non-positive if and
only if $\eta \ge \frac{1}{2} + \frac{\zeta_1 - \zeta_2}{2(W - 2\delta)}$. -/
theorem twoUserShareDerivTerm1_le_zero_iff_eta {W ζ₁ ζ₂ η δ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hη : 0 ≤ η) (hδ0 : 0 ≤ δ) (hδhalf : 2 * δ < W) :
    twoUserShareDerivTerm1 W ζ₁ ζ₂ η δ ≤ 0 ↔
      1 / 2 + (ζ₁ - ζ₂) / (2 * (W - 2 * δ)) ≤ η := by
  have hW2δ : 0 < W - 2 * δ := by linarith
  have h2W2δ : 0 < 2 * (W - 2 * δ) := by linarith
  have hWδ : 0 < W - δ := by linarith
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  have h₁ : 0 < η * δ + ζ₁ := by positivity
  have h₂ : 0 < η * (W - δ) + ζ₂ := by positivity
  have hden : 0 < (η * δ + ζ₁) * (η * (W - δ) + ζ₂) := mul_pos h₁ h₂
  unfold twoUserShareDerivTerm1
  constructor
  · intro hle
    have hnum_le : -2 * η * (W - δ) + 2 * η * δ + W - 2 * δ - ζ₂ + ζ₁ ≤ 0 := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hle hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    rw [add_div' _ _ _ h2W2δ.ne', div_le_iff₀ h2W2δ]
    linarith
  · intro hηbound
    rw [add_div' _ _ _ h2W2δ.ne', div_le_iff₀ h2W2δ] at hηbound
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

/-- The paper's printed Equation (14) threshold
$\frac{1}{2} + \frac{\zeta_1 - \zeta_2}{W - 2\delta}$ and the exact threshold
$\frac{1}{2} + \frac{\zeta_1 - \zeta_2}{2(W - 2\delta)}$ are both bounded above by $1 / 2$
whenever $\zeta_1 \le \zeta_2$ and $2\delta < W$. -/
theorem twoUser_eta_thresholds_le_half {W ζ₁ ζ₂ δ : ℝ}
    (hζ : ζ₁ ≤ ζ₂) (hδhalf : 2 * δ < W) :
    1 / 2 + (ζ₁ - ζ₂) / (W - 2 * δ) ≤ 1 / 2 + (ζ₁ - ζ₂) / (2 * (W - 2 * δ)) ∧
    1 / 2 + (ζ₁ - ζ₂) / (2 * (W - 2 * δ)) ≤ 1 / 2 := by
  have hW2δ : 0 < W - 2 * δ := by linarith
  have h2W2δ : 0 < 2 * (W - 2 * δ) := by linarith
  refine ⟨?_, ?_⟩
  · have hsub :
        (ζ₁ - ζ₂) / (2 * (W - 2 * δ)) - (ζ₁ - ζ₂) / (W - 2 * δ) =
        (ζ₂ - ζ₁) / (2 * (W - 2 * δ)) := by
      rw [div_sub_div _ _ h2W2δ.ne' hW2δ.ne',
        div_eq_div_iff (mul_ne_zero h2W2δ.ne' hW2δ.ne') h2W2δ.ne']
      ring
    have hnonneg : 0 ≤ (ζ₂ - ζ₁) / (2 * (W - 2 * δ)) :=
      div_nonneg (by linarith) h2W2δ.le
    linarith
  · have hnonpos : (ζ₁ - ζ₂) / (2 * (W - 2 * δ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) h2W2δ.le
    linarith

/-- Since $\frac{\zeta_1 - \zeta_2}{2(W - 2\delta)} \le 0$ for $\zeta_1 \le \zeta_2$ and
$2\delta < W$, the condition $\eta \ge 1/2$ implies $f'(\delta) \le 0$ on $[0, W / 2)$. -/
theorem twoUserShareDeriv_le_zero_of_lt_half {W ζ₁ ζ₂ η δ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hδ0 : 0 ≤ δ) (hδhalf : 2 * δ < W) (hη : 1 / 2 ≤ η) :
    twoUserShareDerivTerm1 W ζ₁ ζ₂ η δ + twoUserShareDerivDiff W ζ₁ ζ₂ η δ ≤ 0 := by
  have hη0 : 0 ≤ η := by linarith
  have hthresh := (twoUser_eta_thresholds_le_half hζ hδhalf).2
  have hterm1 : twoUserShareDerivTerm1 W ζ₁ ζ₂ η δ ≤ 0 :=
    (twoUserShareDerivTerm1_le_zero_iff_eta hζ₁ hζ hη0 hδ0 hδhalf).mpr (by linarith)
  have hdiff : twoUserShareDerivDiff W ζ₁ ζ₂ η δ ≤ 0 :=
    twoUserShareDerivDiff_le_zero hζ₁ hζ hη0 hδ0 hδhalf.le
  linarith

/-- Counterexample showing that for $\delta > W / 2$ (specifically $W = 2, \zeta_1 = 1, \zeta_2 = 1,
\eta = 1, \delta = 2$), both the difference term in Equation (13) and the full derivative
$f'(\delta)$ are strictly positive, even though $f(\delta) \le W / \zeta_1$ holds on all of
$[0, W]$. -/
theorem twoUserShareDeriv_pos_near_W :
    0 < twoUserShareDerivDiff 2 1 1 1 2 ∧
    0 < twoUserShareDerivTerm1 2 1 1 1 2 + twoUserShareDerivDiff 2 1 1 1 2 := by
  norm_num [twoUserShareDerivDiff, twoUserShareDerivTerm1]

end TwoUserConcentration

end Papers.arxiv_2308_02298
