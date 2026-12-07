module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barak Budnick, Ofer Biham, Eytan Katzav,
   "The distribution of shortest path lengths on trees of a given size in subcritical
   Erdos-Renyi networks", arXiv:2310.01591 (v2), https://arxiv.org/abs/2310.01591v2, DOI:
   https://doi.org/10.1103/PhysRevE.108.044310. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01591.MomentsAsymptotics

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Errata Counterexamples and Sharp Repairs for Subcritical ER Tree DSPL

This module formalizes counterexamples and sharp repairs for the two mathematical errata in
Barak Budnick, Ofer Biham, and Eytan Katzav, *The distribution of shortest path lengths on trees of
a given size in subcritical Erdős–Rényi networks* (`arXiv:2310.01591v2`, Phys. Rev. E 108,
044310, 2023):

1. **Mode formula (Section II, Eq. 27)**: The source defines
   $\ell_{\mathrm{mode}}$ as the lowest integer $\ell \ge 1$ satisfying
   $P(L = \ell + 1 \mid S = s) < P(L = \ell \mid S = s)$, which is equivalent to
   $\ell > (\sqrt{4s + 1} - 3)/2$, and writes
   $\ell_{\mathrm{mode}} = \lceil (\sqrt{4s + 1} - 3)/2 \rceil$.
   Whenever $s = (k + 1)(k + 2)$ ($k \ge 1$), $(\sqrt{4s + 1} - 3)/2 = k$ is an exact integer,
   so the ceiling equals $k$ where $P(L = k + 1 \mid S = s) = P(L = k \mid S = s)$ (ties rather
   than strict inequality); the sharp lowest integer is $\lfloor (\sqrt{4s + 1} - 3)/2 \rfloor + 1$.
2. **Second-moment asymptotic constant (Section III, Eq. 46)**: The source writes
   $\mathbb{E}[L^2 \mid S = s] = 2s - 3\sqrt{\pi/2}\sqrt{s} + 2 + \mathcal{O}(1/\sqrt{s})$ with
   constant term $+2$ instead of $+4$, leaving a residual that converges to $2 \ne 0$ as
   $s \to \infty$.

## Main declarations

* `erratum_mode_counterexample_six`: explicit counterexample at $s = 6$ ($k = 1$).
* `erratum_mode_counterexample_family`: infinite counterexample family $s = (k + 1)(k + 2)$ for
  all $k \ge 1$.
* `erratum_mode_sharp_repair`: sharp equivalence characterizing $P(L = \ell + 1 \mid S = s) <
  P(L = \ell \mid S = s)$ for $s \ge 3$ and $1 \le \ell \le s - 2$.
* `erratum_secondMoment_constant_counterexample`: proof that the residual with constant $+2$
  converges to $2$ and is not $\mathcal{O}(1/\sqrt{s})$.

## Source correspondence

* `SPT.tex`:
  - Section II, Eqs. (25)–(27):
    `erratum_mode_counterexample_six`, `erratum_mode_counterexample_family`,
    `erratum_mode_sharp_repair`.
  - Section III, Eq. (46): `erratum_secondMoment_constant_counterexample`.
-/

public section

open Filter
open scoped Nat Topology

namespace Papers.arxiv_2310_01591

/-! ### Erratum 1: Mode Threshold Inequality (Section II, Eq. 27) -/

private lemma treeDSPL_pos_of_mem {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ s - 1) :
    0 < treeDSPL s ℓ := by
  rw [treeDSPL_def, ite_eq_left ⟨hs, hℓ1, hℓ2⟩]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have hfac1 : (0 : ℝ) < ((s - 2).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfac2 : (0 : ℝ) < ((s - ℓ - 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  positivity

private lemma treeDSPL_succ_ratio {s ℓ : ℕ} (hs : 3 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ s - 2) :
    treeDSPL s (ℓ + 1) =
      treeDSPL s ℓ * ((((ℓ + 2 : ℕ) : ℝ) * ((s - ℓ - 1 : ℕ) : ℝ)) /
        ((s : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) := by
  rw [treeDSPL_def, ite_eq_left ⟨by omega, by omega, by omega⟩,
    treeDSPL_def, ite_eq_left ⟨by omega, hℓ1, by omega⟩]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hℓ0 : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hfac0 : ((s - (ℓ + 1) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hpow : (s : ℝ) ^ (ℓ + 1) = (s : ℝ) ^ ℓ * (s : ℝ) := pow_succ (s : ℝ) ℓ
  have hfac : ((s - ℓ - 1).factorial : ℝ) =
      ((s - ℓ - 1 : ℕ) : ℝ) * ((s - (ℓ + 1) - 1).factorial : ℝ) := by
    rw [show s - ℓ - 1 = (s - (ℓ + 1) - 1) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, show s - (ℓ + 1) - 1 + 1 = s - ℓ - 1 by omega]
  have hsl0 : ((s - ℓ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ℓ + 1 + 1 = ℓ + 2 := by omega
  rw [h1, hpow, hfac]
  field_simp [hs0, hℓ0, hfac0, hsl0, pow_ne_zero ℓ hs0]

private lemma mode_threshold_eval (k : ℕ) :
    (Real.sqrt (4 * (((k + 1) * (k + 2) : ℕ) : ℝ) + 1) - 3) / 2 = (k : ℝ) := by
  have hsq : 4 * (((k + 1) * (k + 2) : ℕ) : ℝ) + 1 = (((2 * k + 3 : ℕ) : ℝ)) ^ 2 := by
    push_cast; ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  push_cast; ring

/-- Infinite counterexample family to Eq. (27): for every $k \ge 1$ and $s = (k + 1)(k + 2)$, the
paper's formula $\lceil (\sqrt{4s + 1} - 3)/2 \rceil$ evaluates to $k$, where
$P(L = k + 1 \mid S = s) = P(L = k \mid S = s)$, so the strict inequality
$P(L = \ell + 1 \mid S = s) < P(L = \ell \mid S = s)$ fails at $\ell = k$. -/
theorem erratum_mode_counterexample_family {k : ℕ} (hk : 1 ≤ k) :
    let s := (k + 1) * (k + 2)
    Nat.ceil ((Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2) = k ∧
      treeDSPL s (k + 1) = treeDSPL s k ∧
      ¬ (treeDSPL s (k + 1) < treeDSPL s k) := by
  intro s
  have hval : (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 = (k : ℝ) := mode_threshold_eval k
  have hceil : Nat.ceil ((Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2) = k := by
    rw [hval, Nat.ceil_natCast]
  have hs3 : 3 ≤ s := by
    dsimp [s]; nlinarith
  have hprod : k + 2 ≤ (k + 1) * (k + 2) := by nlinarith
  have hk_ub : k ≤ s - 2 := by
    dsimp [s]; omega
  have heq : treeDSPL s (k + 1) = treeDSPL s k := by
    rw [treeDSPL_succ_ratio hs3 hk hk_ub]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hnum : (((k + 2 : ℕ) : ℝ) * ((s - k - 1 : ℕ) : ℝ)) =
        (s : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hnat : (k + 2) * (s - k - 1) = s * (k + 1) := by
        have hsub : s - k - 1 = (k + 1) * (k + 1) := by
          have hring : (k + 1) * (k + 2) = (k + 1) * (k + 1) + k + 1 := by ring
          dsimp [s]; omega
        rw [hsub]; dsimp [s]; ring
      exact_mod_cast hnat
    rw [hnum, div_self (mul_ne_zero hs0 hk0), mul_one]
  exact ⟨hceil, heq, by rw [heq]; exact lt_irrefl _⟩

/-- Concrete counterexample at $s = 6$ ($k = 1$) to Eq. (27):
$\lceil (\sqrt{4 \cdot 6 + 1} - 3)/2 \rceil = 1$, yet
$P(L = 2 \mid S = 6) = 1/3 = P(L = 1 \mid S = 6)$. -/
theorem erratum_mode_counterexample_six :
    Nat.ceil ((Real.sqrt (4 * (6 : ℝ) + 1) - 3) / 2) = 1 ∧
      treeDSPL 6 1 = 1 / 3 ∧
      treeDSPL 6 2 = 1 / 3 ∧
      ¬ (treeDSPL 6 (1 + 1) < treeDSPL 6 1) := by
  obtain ⟨hceil, heq, hnot⟩ := erratum_mode_counterexample_family (k := 1) le_rfl
  have h1 : treeDSPL 6 1 = 1 / 3 := by
    rw [treeDSPL_def, ite_eq_left (by omega)]
    norm_num [Nat.factorial]
  exact ⟨by simpa using hceil, h1, by simpa [heq] using h1, by simpa using hnot⟩

/-- Sharp repair of Eq. (27): for all $s \ge 3$ and $1 \le \ell \le s - 2$, the strict inequality
$P(L = \ell + 1 \mid S = s) < P(L = \ell \mid S = s)$ holds if and only if
$\lfloor (\sqrt{4s + 1} - 3)/2 \rfloor + 1 \le \ell$. -/
theorem erratum_mode_sharp_repair {s ℓ : ℕ} (hs : 3 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ s - 2) :
    treeDSPL s (ℓ + 1) < treeDSPL s ℓ ↔
      Int.toNat (⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ + 1) ≤ ℓ := by
  have hpos : 0 < treeDSPL s ℓ := treeDSPL_pos_of_mem (by omega) hℓ1 (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have hℓ_pos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hstep1 : treeDSPL s (ℓ + 1) < treeDSPL s ℓ ↔
      (((ℓ + 2 : ℕ) : ℝ) * ((s - ℓ - 1 : ℕ) : ℝ)) < (s : ℝ) * ((ℓ + 1 : ℕ) : ℝ) := by
    rw [treeDSPL_succ_ratio hs hℓ1 hℓ2]
    calc
      treeDSPL s ℓ *
          ((((ℓ + 2 : ℕ) : ℝ) * ((s - ℓ - 1 : ℕ) : ℝ)) / ((s : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) <
        treeDSPL s ℓ ↔
          treeDSPL s ℓ *
              ((((ℓ + 2 : ℕ) : ℝ) * ((s - ℓ - 1 : ℕ) : ℝ)) / ((s : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) <
            treeDSPL s ℓ * 1 := by rw [mul_one]
      _ ↔ (((ℓ + 2 : ℕ) : ℝ) * ((s - ℓ - 1 : ℕ) : ℝ)) / ((s : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) < 1 :=
        mul_lt_mul_iff_right₀ hpos
      _ ↔ _ := div_lt_one (mul_pos hs_pos hℓ_pos)
  have hstep2 :
      (((ℓ + 2 : ℕ) : ℝ) * ((s - ℓ - 1 : ℕ) : ℝ)) < (s : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ↔
        4 * (s : ℝ) + 1 < (2 * (ℓ : ℝ) + 3) ^ 2 := by
    rw [show s - ℓ - 1 = s - (ℓ + 1) by omega, Nat.cast_sub (by omega : ℓ + 1 ≤ s)]
    push_cast
    constructor <;> intro h <;> nlinarith
  have hstep3 :
      4 * (s : ℝ) + 1 < (2 * (ℓ : ℝ) + 3) ^ 2 ↔
        (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 < (ℓ : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 4 * (s : ℝ) + 1 := by positivity
    have hrhs_pos : (0 : ℝ) < 2 * (ℓ : ℝ) + 3 := by positivity
    calc
      4 * (s : ℝ) + 1 < (2 * (ℓ : ℝ) + 3) ^ 2 ↔
          Real.sqrt (4 * (s : ℝ) + 1) < Real.sqrt ((2 * (ℓ : ℝ) + 3) ^ 2) :=
        ⟨fun h ↦ Real.sqrt_lt_sqrt hnonneg h, fun h ↦ by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (Real.sqrt_le_sqrt hle) h⟩
      _ ↔ Real.sqrt (4 * (s : ℝ) + 1) < 2 * (ℓ : ℝ) + 3 := by
        rw [Real.sqrt_sq hrhs_pos.le]
      _ ↔ (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 < (ℓ : ℝ) := by
        constructor <;> intro h <;> linarith
  have hfloor :
      (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2 < (ℓ : ℝ) ↔
        Int.toNat (⌊(Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2⌋ + 1) ≤ ℓ := by
    set x : ℝ := (Real.sqrt (4 * (s : ℝ) + 1) - 3) / 2
    have hx_nonneg : 0 ≤ x := by
      dsimp [x]
      have h9 : (3 : ℝ) ≤ Real.sqrt (4 * (s : ℝ) + 1) := by
        rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [show (3 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs])
      linarith
    have hfl_nonneg : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.2 hx_nonneg
    calc
      x < (ℓ : ℝ) ↔ ⌊x⌋ < (ℓ : ℤ) := Int.floor_lt.symm
      _ ↔ ⌊x⌋ + 1 ≤ (ℓ : ℤ) := Int.add_one_le_iff.symm
      _ ↔ Int.toNat (⌊x⌋ + 1) ≤ ℓ := by
        rw [← Int.ofNat_le, Int.toNat_of_nonneg (by omega)]
  exact hstep1.trans (hstep2.trans (hstep3.trans hfloor))

/-! ### Erratum 2: Constant Term in the Second-Moment Asymptotic (Section III, Eq. 46) -/

/-- Counterexample to the constant term $+2$ in Eq. (46): the residual
$\mathbb{E}[L^2 \mid S = s] - (2s - 3\sqrt{\pi/2}\sqrt{s} + 2)$ converges to $2$ as $s \to \infty$
(rather than $0$), so it is not $\mathcal{O}(1/\sqrt{s})$, whereas replacing $+2$ by $+4$ yields
an $\mathcal{O}(1/\sqrt{s})$ remainder (`treeDSPLSecondMoment_asymptotic`). -/
theorem erratum_secondMoment_constant_counterexample :
    Filter.Tendsto
        (fun s : ℕ ↦
          treeDSPLSecondMoment s -
            (2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 2))
        Filter.atTop (nhds 2) ∧
      ¬ (∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
        |treeDSPLSecondMoment s -
          (2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 2)| ≤
          C / Real.sqrt (s : ℝ)) := by
  obtain ⟨C, hC⟩ := treeDSPLSecondMoment_asymptotic
  let K : ℝ := max C 0
  have hK_nonneg : 0 ≤ K := le_max_right C 0
  have hsqrt_tendsto : Tendsto (fun s : ℕ ↦ Real.sqrt (s : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_tendsto : Tendsto (fun s : ℕ ↦ K / Real.sqrt (s : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_tendsto
  have hrem_zero :
      Tendsto
        (fun s : ℕ ↦
          treeDSPLSecondMoment s -
            (2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 4))
        atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiv_tendsto
    filter_upwards [hC] with s hs
    rw [Real.norm_eq_abs]
    exact hs.trans (div_le_div_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _))
  have hlim2 :
      Tendsto
        (fun s : ℕ ↦
          treeDSPLSecondMoment s -
            (2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 2))
        atTop (nhds 2) := by
    have hadd := hrem_zero.add (tendsto_const_nhds (x := (2 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr fun s ↦ by ring
  refine ⟨hlim2, ?_⟩
  rintro ⟨C', hC'⟩
  let K' : ℝ := max C' 0
  have hdiv'_tendsto : Tendsto (fun s : ℕ ↦ K' / Real.sqrt (s : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_tendsto
  have hlim0 :
      Tendsto
        (fun s : ℕ ↦
          treeDSPLSecondMoment s -
            (2 * (s : ℝ) - 3 * Real.sqrt (Real.pi / 2) * Real.sqrt (s : ℝ) + 2))
        atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiv'_tendsto
    filter_upwards [hC'] with s hs
    rw [Real.norm_eq_abs]
    exact hs.trans (div_le_div_of_nonneg_right (le_max_left C' 0) (Real.sqrt_nonneg _))
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique hlim2 hlim0
  norm_num at h20

end Papers.arxiv_2310_01591
