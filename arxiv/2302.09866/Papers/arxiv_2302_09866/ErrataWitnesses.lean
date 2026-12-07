module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.CurrentBounds
public import Papers.arxiv_2302_09866.DiscretePDE
public import Papers.arxiv_2302_09866.LimitPDEExistence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies in `arXiv:2302.09866v4`

This module provides machine-checked counterexamples on the canonical discrete-torus, product
Bernoulli, relative-entropy, lattice-flow, discrete-PDE, and torus-Duhamel carriers for each of the
twelve mathematical errata recorded in `README.md#formalization-notes` for Barret and Torri
(`arXiv:2302.09866v4`) under standard Lean axioms.

## Main declarations

- `errata_cutoff_floor_vs_ceil`: Section 4 (lines 631 vs 634) floor cutoff vs `r_0 < T` when
  $K_N T \notin \mathbb{Z}$.
- `errata_remark_cPlus_cMinus_extraneous_factor`: Remark 4.1 (`\label{rem:1.5}`, lines 737 and 743)
  extraneous $(1 - \eta_0)$ and $\eta_0$ factors in $c_0^+(\eta)$ and $c_0^-(\eta)$.
- `errata_schellingG_strict_upper_tail`: Appendix B (`\label{eq:gK_ext}`, lines 2405 and 2412)
  strict upper tail $X > K - \kappa(K, T)$ vs $G(i, \mathrm{const}\ p)$.
- `errata_schellingPotential_left_branch_and_subdiff`: Section 6.2.1 (lines 1832 and 1836)
  discontinuous printed left branch of $H_\infty$ and $[-1, 1]$-restricted subdifferential.
- `errata_cor_conv_rho_jump_and_const_K`: Appendix B Corollary `\label{cor:conv_rho}` (line 2535)
  non-convergence at jump points $v_0 = p_0(T)$ and for constant $K_N = 1$.
- `errata_modofcont_missing_linear_term`: Section 6.1 Proposition `\label{prop:mildprop}`
  (`\label{eq:modofcont}`, line 1593) modulus of continuity without the linear $(t - s)$ term.
- `errata_diameter_vs_origin_radius`: Section 3 Assumption `\label{ass1}` (line 378) and Lemma
  `\label{lem:avg}` (`\label{eq:VBell}`, line 986) pairwise diameter vs origin-centered radius.
- `errata_triple_norm_min_vs_max`: Section 4.1.1 Theorem `\label{prop:UB_V^+}` (line 920)
  $\min\{\|u\|_\infty, \|1 - u\|_\infty\}$ vs $\max\{\|u\|_\infty, \|1 - u\|_\infty\}$.
- `errata_kawasaki_V_double_negation_and_VMinus_sign`: Section 4.1 Proposition 4.4
  (`\label{eq:defV}`, lines 870 and 880) double negation of $V(u, \eta)$ and Remark 4.2
  (`\label{rem:transfV+toV-}`, line 936) sign in the $V^-$ transfer identity.
- `errata_smoothedLatticeFlow_origin_outflow`: Section 4.1.2 Remark 4.3
  (`\label{rem:remove-hyp-chiante}`, lines 1250–1268) non-vanishing origin outflow of $\Phi_\ell$.
- `errata_discretePDE_invariant_interval_two_delta`: Section 5 Proposition `\label{prop:u^Nin01}`
  (lines 1396–1398) exit from $[\varepsilon, 1 - \varepsilon]$ for
  $p^\ell(\beta) < \varepsilon < 2\delta$.
- `errata_discrconv_const_K_not_subdiffMild`: Section 7 Theorem `\label{thm:discrconv}`
  (lines 2212–2221) constant-$K_N$ discrete PDE limit failing to solve `\label{eq:limitePDE-3}`.

## Source correspondence

Corresponds to `schelling_fin1_arxiv_fev2023_v2.tex` (Sections 3–7
and Appendix B) and `README.md#formalization-notes`.

## Formalization notes

See `README.md#formalization-notes` for the full mathematical descriptions and repaired
theorems corresponding to all twelve counterexamples mechanized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09866

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Shared private helpers for finite-torus witness evaluations -/

private def constOneShiftSeq (N : ℕ+) : Finset (Fin 1 → ZMod N) :=
  if (N : ℕ) = 1 then ∅ else {fun _ ↦ 1}

private lemma zmod_one_ne_zero_of_two_le {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
  omega

private lemma constOneShiftSeq_zero_notMem (N : ℕ+) :
    (0 : Fin 1 → ZMod N) ∉ constOneShiftSeq N := by
  dsimp only [constOneShiftSeq]
  split_ifs with h1
  · exact Finset.notMem_empty _
  · simp only [Finset.mem_singleton]
    intro heq
    exact zmod_one_ne_zero_of_two_le (by have := N.pos; omega) (congrFun heq 0).symm

private lemma constOneShiftSeq_nonempty_of_two_le {N : ℕ+} (hN : 2 ≤ (N : ℕ)) :
    (constOneShiftSeq N).Nonempty := by
  have hne : (N : ℕ) ≠ 1 := by omega
  simp [constOneShiftSeq, hne]

private lemma constOneShiftSeq_card_of_two_le {N : ℕ+} (hN : 2 ≤ (N : ℕ)) :
    (constOneShiftSeq N).card = 1 := by
  have hne : (N : ℕ) ≠ 1 := by omega
  simp [constOneShiftSeq, hne]

private lemma isLogBoundedRadius_constOneShiftSeq :
    IsLogBoundedRadius 2 constOneShiftSeq := by
  refine ⟨by norm_num, fun N ↦ ?_⟩
  rw [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  dsimp only [constOneShiftSeq]
  split_ifs with h1
  · simp only [torusBoxRadius_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr N.pos))
  · have hN2 : 2 ≤ (N : ℕ) := by have := N.pos; omega
    have hrad : torusBoxRadius ({fun _ : Fin 1 ↦ (1 : ZMod N)} : Finset (Fin 1 → ZMod N)) ≤ 1 := by
      rw [torusBoxRadius_singleton]
      refine Finset.sup_le fun _ _ ↦ ?_
      rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one'' (by omega)]
      exact min_le_left _ _
    have hlog2 : (1 : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 :=
        Real.exp_one_lt_d9.le.trans (by norm_num)
      have h1 : 1 ≤ Real.log ((2 : ℝ) ^ 2) := (Real.le_log_iff_exp_le (by positivity)).mpr h4
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      have hle : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
      linarith
    exact (Nat.cast_le.mpr hrad).trans (by simpa using hlog2)

private lemma schellingKappa_one_half : schellingKappa 1 (1 / 2) = 0 := by
  rw [schellingKappa_def]
  norm_num

private lemma binomCdf_one_zero (q : ℝ) : binomCdf 1 q 0 = 1 - q := by
  have hfilt : (Finset.range 2).filter (fun k : ℕ ↦ (k : ℤ) ≤ 0) = {0} := by decide
  rw [binomCdf_def, hfilt, Finset.sum_singleton]
  norm_num

private lemma schellingG_one_half_threshold (p : ℝ) : schellingG 1 (1 / 2) p = 0 := by
  rw [schellingG_def, schellingKappa_one_half, binomCdf_one_zero, binomCdf_one_zero]
  ring

private lemma cPlusProfile_singleton_const {N : ℕ} {s : Fin 1 → ZMod N}
    {p : ℝ} (hp : p ∈ Icc 0 1) (i : Fin 1 → ZMod N) :
    cPlusProfile ({s} : Finset (Fin 1 → ZMod N)) (1 / 2) i (fun _ ↦ p) = p := by
  have hV : ({s} : Finset (Fin 1 → ZMod N)).Nonempty := Finset.singleton_nonempty s
  have hcard : ({s} : Finset (Fin 1 → ZMod N)).card = 1 := Finset.card_singleton s
  have hpow : ({s} : Finset (Fin 1 → ZMod N)).powerset.filter
      (fun A ↦ (A.card : ℤ) ≤ 0) = {∅} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨_, hc⟩ ↦ Finset.card_eq_zero.mp (by omega), fun h ↦ ?_⟩
    subst h
    exact ⟨Finset.empty_subset _, by simp⟩
  rw [cPlusProfile_shift, cPlusProfile_zero_eq_sum hV (1 / 2), hcard, schellingKappa_one_half,
    hpow, Finset.sum_singleton]
  simp [Set.projIcc_of_mem zero_le_one hp]

private lemma integral_indicator_singleton_bernoulli {d N : ℕ} [NeZero N]
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Icc 0 1)
    (η₀ : (Fin d → ZMod N) → Bool) (c : ℝ) (g : ((Fin d → ZMod N) → Bool) → ℝ) :
    ∫ η, g η * (if η = η₀ then c else 0) ∂bernoulliProdProfile u =
      (∏ i : Fin d → ZMod N, if η₀ i then u i else 1 - u i) * (g η₀ * c) := by
  rw [integral_fintype Integrable.of_finite, Finset.sum_eq_single η₀]
  · simp [bernoulliProdProfile_real_singleton_eq hu η₀]
  · intro η _ hne
    simp [hne]
  · intro hm
    exact absurd (Finset.mem_univ η₀) hm

/-! ### 1. Integer cutoff floor vs ceiling (`errata_cutoff_floor_vs_ceil`, Section 4 line 631) -/

/-- **Counterexample to the floor cutoff formula for $\kappa_N(T)$**: on
$(\mathbb{Z}/4\mathbb{Z})^1$ with $V = \{1, 2, 3\}$ ($K_N = 3$, $0 \notin V$), $T = 1/2$
($K_N T = 3/2 \notin \mathbb{Z}$), and $\eta = \mathbf{1}_{\{0, 1\}}$, site $0$ has
$r_0(\eta) = 1/3 < 1/2$, so site $0$ is unstable and $c_0(\eta) = 1$; however, the floor cutoff
$\kappa_{\mathrm{floor}} = \min\{\lfloor 3 \cdot \frac{1}{2} \rfloor - 1,
\lfloor 3(1 - \frac{1}{2}) \rfloor\}$ equals $0$, making the threshold indicator sum vanish at
$\eta$. -/
theorem errata_cutoff_floor_vs_ceil :
    let V : Finset (Fin 1 → ZMod 4) := {fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3}
    let η : (Fin 1 → ZMod 4) → Bool := fun i ↦ decide (i 0 = 0 ∨ i 0 = 1)
    let κ_floor : ℤ :=
      min (⌊(3 : ℝ) * (1 / 2 : ℝ)⌋ - 1) ⌊(3 : ℝ) * (1 - (1 / 2 : ℝ))⌋
    (V.card = 3 ∧ (0 : Fin 1 → ZMod 4) ∉ V) ∧
      (IsUnstableSite V (1 / 2) 0 η ∧ sameFrac V 0 η = 1 / 3) ∧
      cFlipConfig V (1 / 2) 0 η = 1 ∧
      κ_floor = 0 ∧
      (if 1 - (κ_floor : ℝ) / (V.card : ℝ) ≤ meanField V 0 η then (1 : ℝ) else 0) *
          (1 - occInd (η 0)) +
        (if meanField V 0 η ≤ (κ_floor : ℝ) / (V.card : ℝ) then (1 : ℝ) else 0) *
          occInd (η 0) = 0 := by
  intro V η κ_floor
  let e₁ : Fin 1 → ZMod 4 := fun _ ↦ 1
  let e₂ : Fin 1 → ZMod 4 := fun _ ↦ 2
  let e₃ : Fin 1 → ZMod 4 := fun _ ↦ 3
  have h12 : e₁ ≠ e₂ := fun h ↦ absurd (congrFun h 0) (by decide)
  have h13 : e₁ ≠ e₃ := fun h ↦ absurd (congrFun h 0) (by decide)
  have h23 : e₂ ≠ e₃ := fun h ↦ absurd (congrFun h 0) (by decide)
  have h01 : (0 : Fin 1 → ZMod 4) ≠ e₁ := fun h ↦ absurd (congrFun h 0) (by decide)
  have h02 : (0 : Fin 1 → ZMod 4) ≠ e₂ := fun h ↦ absurd (congrFun h 0) (by decide)
  have h03 : (0 : Fin 1 → ZMod 4) ≠ e₃ := fun h ↦ absurd (congrFun h 0) (by decide)
  have hVcard : V.card = 3 := by
    change ({e₁, e₂, e₃} : Finset (Fin 1 → ZMod 4)).card = 3
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have h0V : (0 : Fin 1 → ZMod 4) ∉ V := by
    change (0 : Fin 1 → ZMod 4) ∉ ({e₁, e₂, e₃} : Finset (Fin 1 → ZMod 4))
    simp [h01, h02, h03]
  have hη0 : η 0 = true := by decide
  have hη1 : η (0 + e₁) = true := by decide
  have hη2 : η (0 + e₂) = false := by decide
  have hη3 : η (0 + e₃) = false := by decide
  have hsf : sameFrac V 0 η = 1 / 3 := by
    rw [sameFrac_def, hVcard]
    change (∑ j ∈ ({e₁, e₂, e₃} : Finset (Fin 1 → ZMod 4)),
      if η 0 = η (0 + j) then (1 : ℝ) else 0) / (3 : ℕ) = 1 / 3
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, hη0, hη1, hη2, hη3]
    norm_num
  have hmf : meanField V 0 η = 1 / 3 := by
    rw [meanField_def, hVcard]
    change (∑ j ∈ ({e₁, e₂, e₃} : Finset (Fin 1 → ZMod 4)),
      occInd (η (0 + j))) / (3 : ℕ) = 1 / 3
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, hη1, hη2, hη3]
    norm_num
  have hκ : κ_floor = 0 := by
    have hf : (⌊(3 : ℝ) * (1 / 2 : ℝ)⌋ : ℤ) = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    have hf' : (⌊(3 : ℝ) * (1 - (1 / 2 : ℝ))⌋ : ℤ) = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    dsimp only [κ_floor]
    rw [hf, hf']
    decide
  refine ⟨⟨hVcard, h0V⟩, ⟨by rw [isUnstableSite_iff, hsf]; norm_num, hsf⟩, ?_, hκ, ?_⟩
  · rw [cFlipConfig_def, hsf]
    norm_num
  · rw [hκ, hVcard, hmf, hη0]
    norm_num

/-! ### 2. Extraneous factors (`errata_remark_cPlus_cMinus_extraneous_factor`) -/

/-- **Counterexample to the extraneous $(1 - \eta_0)$ and $\eta_0$ factors in $c_0^\pm(\eta)$**:
on $(\mathbb{Z}/3\mathbb{Z})^1$ with $V = \{1\}$ ($0 \notin V$, $V \neq \emptyset$) and
$T = 1/2$, at $\eta_1 \equiv \mathrm{true}$ one has $c_0^+(\eta_1) = 1$ whereas multiplying the
subset expansion by $(1 - \eta_0)$ yields $0$, and at $\eta_2 \equiv \mathrm{false}$ one has
$c_0^-(\eta_2) = 1$ whereas multiplying the subset expansion by $\eta_0$ yields $0$. -/
theorem errata_remark_cPlus_cMinus_extraneous_factor :
    let V : Finset (Fin 1 → ZMod 3) := {fun _ ↦ 1}
    let η₁ : (Fin 1 → ZMod 3) → Bool := fun _ ↦ true
    let η₂ : (Fin 1 → ZMod 3) → Bool := fun _ ↦ false
    (V.Nonempty ∧ (0 : Fin 1 → ZMod 3) ∉ V) ∧
      cPlusConfig V (1 / 2) 0 η₁ = 1 ∧
      (1 - occInd (η₁ 0)) *
          (∑ A ∈ V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card (1 / 2)),
            cSubsetPlus V A η₁) = 0 ∧
      cMinusConfig V (1 / 2) 0 η₂ = 1 ∧
      occInd (η₂ 0) *
          (∑ A ∈ V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card (1 / 2)),
            cSubsetMinus V A η₂) = 0 := by
  intro V η₁ η₂
  have h01 : (0 : Fin 1 → ZMod 3) ≠ (fun _ ↦ 1) := fun h ↦ absurd (congrFun h 0) (by decide)
  have hcard : V.card = 1 := Finset.card_singleton _
  refine ⟨⟨Finset.singleton_nonempty _, by simp [V, h01]⟩, ?_, ?_, ?_, ?_⟩
  · rw [cPlusConfig_def, hcard, schellingKappa_one_half, meanField_def, hcard]
    simp [V, η₁]
  · simp [η₁]
  · rw [cMinusConfig_def, hcard, schellingKappa_one_half, meanField_def, hcard]
    simp [V, η₂]
  · simp [η₂]

/-! ### 3. Strict upper tail in $g_K(p)$ (`errata_schellingG_strict_upper_tail`) -/

/-- **Counterexample to the strict upper tail in $g_K(p)$**: on $(\mathbb{Z}/3\mathbb{Z})^1$ with
$V = \{1, 2\}$ ($K = 2$, $0 \notin V$), $T = 1/2$ ($\kappa(2, 1/2) = 0$), and $p = 1/2$, the
constant-profile discrete drift $G(0, \mathrm{const}\ p)$ and $g_2(1/2)$ both equal $0$, whereas
replacing $\mathbb{P}_{1 - p}[X \le \kappa(K, T)]$ by the strict tail
$\mathbb{P}_{1 - p}[X < \kappa(K, T)] = F_{K, 1 - p}(\kappa(K, T) - 1)$ yields $-1/8 \neq 0$. -/
theorem errata_schellingG_strict_upper_tail :
    let V : Finset (Fin 1 → ZMod 3) := {fun _ ↦ 1, fun _ ↦ 2}
    let p : ℝ := 1 / 2
    (V.card = 2 ∧ (0 : Fin 1 → ZMod 3) ∉ V) ∧
      schellingKappa 2 (1 / 2) = 0 ∧
      schellingDrift V (1 / 2) 0 (fun _ ↦ p) = 0 ∧
      schellingG 2 (1 / 2) p = 0 ∧
      (1 - p) * binomCdf 2 (1 - p) (schellingKappa 2 (1 / 2) - 1) -
          p * binomCdf 2 p (schellingKappa 2 (1 / 2)) = -1 / 8 := by
  intro V p
  let e₁ : Fin 1 → ZMod 3 := fun _ ↦ 1
  let e₂ : Fin 1 → ZMod 3 := fun _ ↦ 2
  have h12 : e₁ ≠ e₂ := fun h ↦ absurd (congrFun h 0) (by decide)
  have h01 : (0 : Fin 1 → ZMod 3) ≠ e₁ := fun h ↦ absurd (congrFun h 0) (by decide)
  have h02 : (0 : Fin 1 → ZMod 3) ≠ e₂ := fun h ↦ absurd (congrFun h 0) (by decide)
  have hcard : V.card = 2 := by
    change ({e₁, e₂} : Finset (Fin 1 → ZMod 3)).card = 2
    rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have h0V : (0 : Fin 1 → ZMod 3) ∉ V := by
    change (0 : Fin 1 → ZMod 3) ∉ ({e₁, e₂} : Finset (Fin 1 → ZMod 3))
    simp [h01, h02]
  have hκ : schellingKappa 2 (1 / 2) = 0 := by
    rw [schellingKappa_def]
    norm_num
  have hg : schellingG 2 (1 / 2) p = 0 := by
    have hsym := schellingG_one_sub 2 (1 / 2) (1 / 2)
    dsimp only [p]
    linarith
  have hdrift : schellingDrift V (1 / 2) 0 (fun _ ↦ p) = 0 := by
    have hVne : V.Nonempty := ⟨e₁, by simp [V, e₁]⟩
    rw [schellingDrift_const hVne (1 / 2) 0 ⟨by norm_num [p], by norm_num [p]⟩, hcard, hg]
  refine ⟨⟨hcard, h0V⟩, hκ, hdrift, hg, ?_⟩
  rw [hκ]
  have hneg1 : (Finset.range 3).filter (fun k : ℕ ↦ (k : ℤ) ≤ 0 - 1) = ∅ := by decide
  have hzero : (Finset.range 3).filter (fun k : ℕ ↦ (k : ℤ) ≤ 0) = {0} := by decide
  rw [binomCdf_def, binomCdf_def, hneg1, hzero]
  norm_num [p]

/-! ### 4. Potential & subdifferential (`errata_schellingPotential_left_branch_and_subdiff`) -/

/-- **Counterexample to the mis-signed left branch of $H_\infty$ and $[-1, 1]$-restricted
subdifferential**: at $T = 1/4$ ($\rho(1/4) = 1/4$, $-2\rho(1/4) = -1/2$), the mis-signed left
branch $-q + 2\rho + 2\rho^2$ evaluates at $q = -1/2$ to $9/8 \neq 1/8 = (-1/2)^2 / 2$,
producing a jump discontinuity at $-1/2$; moreover, $w = -2$ satisfies the $[-1, 1]$-restricted
subgradient inequality at $q = -1$, whereas $-2 \notin \partial H_\infty(-1) = \{-1\}$. -/
theorem errata_schellingPotential_left_branch_and_subdiff :
    let T : ℝ := 1 / 4
    let H_printed : ℝ → ℝ := fun q ↦
      if q ≤ -2 * thresholdShift T then -q + 2 * thresholdShift T + 2 * thresholdShift T ^ 2
      else if q ≤ 2 * thresholdShift T then q ^ 2 / 2
      else q - 2 * thresholdShift T + 2 * thresholdShift T ^ 2
    thresholdShift T = 1 / 4 ∧
      (H_printed (-1 / 2) = 9 / 8 ∧ ((-1 / 2 : ℝ) ^ 2) / 2 = 1 / 8) ∧
      ¬ ContinuousAt H_printed (-1 / 2) ∧
      (∀ q' ∈ Icc (-1 : ℝ) 1,
        schellingPotential T q' - schellingPotential T (-1) ≥ (-2) * (q' - (-1))) ∧
      ((-2 : ℝ) ∉ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
          (fun x ↦ (schellingPotential T x : EReal)) (-1) ∧
        TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
          (fun x ↦ (schellingPotential T x : EReal)) (-1) = {-1}) := by
  intro T H_printed
  have hρ : thresholdShift T = 1 / 4 := by
    rw [thresholdShift_def]
    norm_num [T]
  have hH_val : H_printed (-1 / 2) = 9 / 8 := by
    dsimp only [H_printed]
    rw [hρ]
    norm_num
  have hnot_cont : ¬ ContinuousAt H_printed (-1 / 2) := by
    intro hc
    let seq : ℕ → ℝ := fun n ↦ -1 / 2 + 1 / ((n : ℝ) + 2)
    have hseq_lim : Tendsto seq atTop (𝓝 (-1 / 2)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    have hcomp1 : Tendsto (H_printed ∘ seq) atTop (𝓝 (9 / 8)) := by
      rw [← hH_val]
      exact hc.tendsto.comp hseq_lim
    have hseq_eval : ∀ n : ℕ, (H_printed ∘ seq) n = (seq n) ^ 2 / 2 := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [Function.comp_apply, H_printed, seq]
      rw [hρ]
      split_ifs <;> linarith
    have hcomp2 : Tendsto (H_printed ∘ seq) atTop (𝓝 (1 / 8)) := by
      rw [funext hseq_eval]
      have hsq : Tendsto (fun n : ℕ ↦ (seq n) ^ 2 / 2) atTop (𝓝 (((-1 / 2 : ℝ) ^ 2) / 2)) :=
        (hseq_lim.pow 2).div_const 2
      simpa [show ((-1 / 2 : ℝ) ^ 2) / 2 = 1 / 8 by norm_num] using hsq
    have heq := tendsto_nhds_unique hcomp1 hcomp2
    norm_num at heq
  have hIcc_sub : ∀ q' ∈ Icc (-1 : ℝ) 1,
      schellingPotential T q' - schellingPotential T (-1) ≥ (-2) * (q' - (-1)) := by
    intro q' hq'
    rw [schellingPotential_def, schellingPotential_def, hρ]
    split_ifs <;> nlinarith [hq'.1, hq'.2]
  have hsub_eq : TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (fun x ↦ (schellingPotential T x : EReal)) (-1) = {-1} := by
    ext w
    rw [mem_subdifferential_schellingPotential_iff ⟨by norm_num [T], by norm_num [T]⟩,
      schellingHInf_def, schellingHInfRight_def, hρ, mem_singleton_iff]
    norm_num
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨hρ, ⟨hH_val, by norm_num⟩, hnot_cont, hIcc_sub, ?_, hsub_eq⟩
  rw [hsub_eq, mem_singleton_iff]
  norm_num

/-! ### 5. Corollary B.4 jump & constant-$K_N$ (`errata_cor_conv_rho_jump_and_const_K`) -/

/-- **Counterexample to $g_K \to g_\infty$ at jump points and under constant $K_N$**:
1. *Jump-point non-convergence as $K \to \infty$*: at $T = 1/2$ and $v_0 = p_0(1/2) = 1/2$, one has
   $g_K(1/2) = 0$ for every $K \ge 1$ (hence $\lim_{K \to \infty} g_{K + 1}(1/2) = 0$), whereas
   $g_\infty(1/2) = -1/2 \neq 0$.
2. *Constant-$K_N$ non-convergence away from jump points*: for $V_1 = \emptyset$ and
   $V_N = \{1\}$ ($N \ge 2$), $0 \notin V_N$ and `IsLogBoundedRadius 2 V` hold, and at $T = 1/2$ and
   $v_0 = 1/4 \notin \{p_0(1/2), 1 - p_0(1/2)\}$ one has $G(0, \mathrm{const}\ \frac{1}{4}) = 0$ and
   $g_{|V_N|}(1/4) = 0$ for all $N \ge 2$, whereas $g_\infty(1/4) = -1/4 \neq 0$. -/
theorem errata_cor_conv_rho_jump_and_const_K :
    let V : ∀ N : ℕ+, Finset (Fin 1 → ZMod N) :=
      fun N ↦ if (N : ℕ) = 1 then ∅ else {fun _ ↦ 1}
    (thresholdMin (1 / 2) = 1 / 2 ∧ ∀ K : ℕ, 1 ≤ K → schellingG K (1 / 2) (1 / 2) = 0) ∧
      Tendsto (fun K : ℕ ↦ schellingG (K + 1) (1 / 2) (1 / 2)) atTop (𝓝 0) ∧
      schellingGInf (1 / 2) (1 / 2) = -1 / 2 ∧
      ((∀ N : ℕ+, (0 : Fin 1 → ZMod N) ∉ V N) ∧ IsLogBoundedRadius 2 V) ∧
      ((1 / 4 : ℝ) ≠ thresholdMin (1 / 2) ∧ (1 / 4 : ℝ) ≠ 1 - thresholdMin (1 / 2)) ∧
      ((∀ N : ℕ+, 2 ≤ (N : ℕ) →
          schellingDrift (V N) (1 / 2) 0 (fun _ ↦ (1 / 4 : ℝ)) = 0 ∧
            schellingG (V N).card (1 / 2) (1 / 4) = 0) ∧
        schellingGInf (1 / 2) (1 / 4) = -1 / 4) := by
  intro V
  have hV_eq : V = constOneShiftSeq := rfl
  have hp0 : thresholdMin (1 / 2) = 1 / 2 := by
    rw [thresholdMin_def]
    norm_num
  have hgK : ∀ K : ℕ, 1 ≤ K → schellingG K (1 / 2) (1 / 2) = 0 := fun K _ ↦ by
    have hsym := schellingG_one_sub K (1 / 2) (1 / 2)
    linarith
  have hlim : Tendsto (fun K : ℕ ↦ schellingG (K + 1) (1 / 2) (1 / 2)) atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦ schellingG (K + 1) (1 / 2) (1 / 2)) = fun _ ↦ 0 :=
      funext fun K ↦ hgK (K + 1) (by omega)
    rw [heq]
    exact tendsto_const_nhds
  have hginf_half : schellingGInf (1 / 2) (1 / 2) = -1 / 2 := by
    rw [schellingGInf_def, hp0]
    norm_num
  have hginf_quarter : schellingGInf (1 / 2) (1 / 4) = -1 / 4 := by
    rw [schellingGInf_def, hp0]
    norm_num
  refine ⟨⟨hp0, hgK⟩, hlim, hginf_half,
    ⟨by rw [hV_eq]; exact constOneShiftSeq_zero_notMem,
     by rw [hV_eq]; exact isLogBoundedRadius_constOneShiftSeq⟩,
    ⟨by rw [hp0]; norm_num, by rw [hp0]; norm_num⟩, ⟨fun N hN ↦ ?_, hginf_quarter⟩⟩
  rw [hV_eq]
  have hne := constOneShiftSeq_nonempty_of_two_le hN
  have hcard := constOneShiftSeq_card_of_two_le hN
  rw [schellingDrift_const hne (1 / 2) 0 ⟨by norm_num, by norm_num⟩, hcard,
    schellingG_one_half_threshold]
  exact ⟨rfl, rfl⟩

/-! ### 6. Missing linear $(t - s)$ term (`errata_modofcont_missing_linear_term`) -/

/-- **Counterexample to omitting the linear $(t - s)$ term in the damped Duhamel modulus**:
for $v = S^{1, 1}_\cdot 1 = \mathrm{torusDuhamel}\,1\,1\,(\mathrm{const}\ 1)\,0$ on $\mathbb{T}^1$,
no constant $C \in \mathbb{R}$ can bound $|v(t, x) - v(s, y)|$ by
$C ((t - s) |\log(t - s)| + d(x, y))$ either on $[1/\tau, \tau] = [1/2, 2]$ ($\tau = 2$, tested at
$s = 1/2$, $t = 3/2$, $x = y = 0$) or on $[0, 1]$ (tested at $s = 0$, $t = 1$, $x = y = 0$), since
$t - s = 1$ makes $(t - s)|\log(t - s)| = 0$ while $v(t, 0) = e^{-t}$ is strictly decreasing. -/
theorem errata_modofcont_missing_linear_term :
    let v : ℝ → UnitAddTorus (Fin 1) → ℝ :=
      torusDuhamel 1 1 (fun _ ↦ 1) (fun _ _ ↦ 0)
    (¬ ∃ C : ℝ, ∀ s t : ℝ, 1 / 2 ≤ s → s < t → t ≤ 2 → ∀ x y : UnitAddTorus (Fin 1),
        |v t x - v s y| ≤ C * ((t - s) * |Real.log (t - s)| + dist x y)) ∧
      (¬ ∃ C : ℝ, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∀ x y : UnitAddTorus (Fin 1),
        |v t x - v s y| ≤ C * ((t - s) * |Real.log (t - s)| + dist x y)) := by
  intro v
  have hv_val : ∀ t : ℝ, 0 ≤ t → v t 0 = Real.exp (-t) := fun t ht ↦ by
    dsimp only [v]
    rw [torusDuhamel_const_space zero_lt_one 1 (fun _ ↦ 0) ht 0]
    simp
  constructor
  · rintro ⟨C, hC⟩
    have hb := hC (1 / 2) (3 / 2) le_rfl (by norm_num) (by norm_num) 0 0
    rw [hv_val (3 / 2) (by norm_num), hv_val (1 / 2) (by norm_num),
      show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.log_one, abs_zero, mul_zero, dist_self,
      add_zero, mul_zero] at hb
    have hlt : Real.exp (-(3 / 2 : ℝ)) < Real.exp (-(1 / 2 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hpos : 0 < |Real.exp (-(3 / 2 : ℝ)) - Real.exp (-(1 / 2 : ℝ))| :=
      abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
    linarith
  · rintro ⟨C, hC⟩
    have hb := hC 0 1 le_rfl zero_lt_one le_rfl 0 0
    rw [hv_val 1 zero_le_one, hv_val 0 le_rfl, sub_zero, Real.log_one, abs_zero, mul_zero,
      dist_self, add_zero, mul_zero, neg_zero, Real.exp_zero] at hb
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos : 0 < |Real.exp (-1 : ℝ) - 1| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
    linarith

/-! ### 7. Pairwise diameter vs origin-centered radius (`errata_diameter_vs_origin_radius`) -/

/-- **Counterexample to replacing origin-centered radius by pairwise diameter**: on
$(\mathbb{Z}/6\mathbb{Z})^1$, the singleton shift $V = \{-1\}$ satisfies `V.Nonempty`,
`IsNegHalfLine V`, $0 \notin V$, and `torusBoxRadius V = 1`, whereas its pairwise diameter
$\max_{a, b \in V} |a - b|_{\mathbb{Z}/6\mathbb{Z}}$ is $0$; at $\ell = 1 > 0$, $T = 1/2$,
$u \equiv 1/2$, and $f = 64 \mathbf{1}_{\{\eta \equiv \mathrm{true}\}}$, one has $f \ge 0$,
$\int f\,\mathrm{d}\nu_u = 1$, and $\int V^{+, 1}(u, \eta) f(\eta)\,\mathrm{d}\nu_u = 3 > 0$,
which cannot be bounded by any multiple of $(\mathrm{diam}\,V)^r = 0$ for any $r > 0$ (in
particular $r = d/2 = 1/2$ or $r = d = 1$). -/
theorem errata_diameter_vs_origin_radius :
    let V : Finset (Fin 1 → ZMod 6) := {fun _ ↦ (-1 : ZMod 6)}
    let diamV : ℕ := V.sup (fun a ↦ V.sup (fun b ↦ ((a 0 - b 0).valMinAbs).natAbs))
    let u : (Fin 1 → ZMod 6) → ℝ := fun _ ↦ 1 / 2
    let f : ((Fin 1 → ZMod 6) → Bool) → ℝ :=
      fun η ↦ if η = (fun _ ↦ true) then 64 else 0
    (V.Nonempty ∧ IsNegHalfLine V ∧ (0 : Fin 1 → ZMod 6) ∉ V) ∧
      (torusBoxRadius V = 1 ∧ diamV = 0) ∧
      (∀ i, u i ∈ Icc (1 / 4 : ℝ) (3 / 4)) ∧
      ((∀ η, 0 ≤ f η) ∧ ∫ η, f η ∂bernoulliProdProfile u = 1) ∧
      ∫ η, schellingVPlusAvg V (1 / 2) 1 u η * f η ∂bernoulliProdProfile u = 3 ∧
      ∀ r : ℝ, 0 < r → ¬ ∃ C : ℝ,
        ∫ η, schellingVPlusAvg V (1 / 2) 1 u η * f η ∂bernoulliProdProfile u ≤
          C * ((diamV : ℝ) ^ r) *
            ((InformationTheory.klDiv
                ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
                (bernoulliProdProfile u)).toReal + (6 : ℝ) / 1) := by
  intro V diamV u f
  have hneg : IsNegHalfLine V := by
    rw [isNegHalfLine_iff]; intro s hs; rw [Finset.mem_singleton.mp hs]; decide
  have h0V : (0 : Fin 1 → ZMod 6) ∉ V := zero_notMem_of_isNegHalfLine hneg
  have hrad : torusBoxRadius V = 1 := by rw [torusBoxRadius_singleton]; decide
  have hdiam : diamV = 0 := by dsimp only [diamV, V]; simp [ZMod.valMinAbs_zero]
  have hu01 : ∀ i, u i ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num [u], by norm_num [u]⟩
  have hcard6 : Fintype.card (Fin 1 → ZMod 6) = 6 := by simp [ZMod.card]
  have hf0 : ∀ η, 0 ≤ f η := fun η ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hf1 : ∫ η, f η ∂bernoulliProdProfile u = 1 := by
    have h := integral_indicator_singleton_bernoulli hu01 (fun _ ↦ true) 64 (fun _ ↦ 1)
    simp only [one_mul] at h; dsimp only [f]; rw [h]
    simp only [↓reduceIte, u, Finset.prod_const, Finset.card_univ, hcard6]; norm_num
  have hblock1 : latticeBlock 1 1 = {0} := by
    ext z; rw [mem_latticeBlock, Finset.mem_singleton]
    refine ⟨fun hz ↦ funext fun m ↦ ?_, fun hz m ↦ by rw [hz]; simp⟩
    have hm := hz m; simp only [Pi.zero_apply, Nat.cast_one] at hm ⊢; omega
  have havg_true : schellingVPlusAvg V (1 / 2) 1 u (fun _ ↦ true) = 3 := by
    rw [schellingVPlusAvg_def]
    have hterm : ∀ i : Fin 1 → ZMod 6,
        leftBoxMean 1 (fun k ↦ thetaPlusSite V (1 / 2) u k (fun _ ↦ true)) i *
          rightBoxMean 1 (fun k ↦ omegaPlusSite u k (fun _ ↦ true)) i = 1 / 2 := fun i ↦ by
      rw [leftBoxMean_def, rightBoxMean_def, hblock1, Finset.sum_singleton, Finset.sum_singleton]
      simp only [Nat.cast_one, one_pow, inv_one, one_mul, intToTorus_zero, sub_zero, add_zero]
      rw [thetaPlusSite_def, omegaPlusSite_def,
        cPlusProfile_singleton_const (s := fun _ ↦ (-1 : ZMod 6)) ⟨by norm_num, by norm_num⟩ i,
        cPlusConfig_def, Finset.card_singleton, schellingKappa_one_half, meanField_def,
        Finset.card_singleton]
      simp only [V, Finset.sum_singleton, occInd_true, Nat.cast_one, Int.cast_zero, div_one,
        sub_zero, le_rfl, ↓reduceIte, u]; norm_num
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, hcard6, nsmul_eq_mul]; norm_num
  have hint_avg : ∫ η, schellingVPlusAvg V (1 / 2) 1 u η * f η ∂bernoulliProdProfile u = 3 := by
    dsimp only [f]
    rw [integral_indicator_singleton_bernoulli hu01 (fun _ ↦ true) 64
      (schellingVPlusAvg V (1 / 2) 1 u), havg_true]
    simp only [↓reduceIte, u, Finset.prod_const, Finset.card_univ, hcard6]; norm_num
  refine ⟨⟨Finset.singleton_nonempty _, hneg, h0V⟩, ⟨hrad, hdiam⟩,
    fun _ ↦ ⟨by norm_num [u], by norm_num [u]⟩, ⟨hf0, hf1⟩, hint_avg, fun r hr ⟨C, hC⟩ ↦ ?_⟩
  rw [hint_avg, hdiam, Nat.cast_zero, Real.zero_rpow hr.ne', mul_zero, zero_mul] at hC
  linarith

/-! ### 8. Triple-norm `min` vs `max` (`errata_triple_norm_min_vs_max`) -/

/-- **Counterexample to using $\min\{\|u\|_\infty, \|1 - u\|_\infty\}$ in the $V^+$ bound**: on
$(\mathbb{Z}/4\mathbb{Z})^1$ with $V = \{-1\}$ (`IsNegHalfLine V`, $0 \notin V$,
`torusBoxRadius V = 1`) and $T = 1/2$, the family of constant profiles $u_p \equiv p$ for
$p \in (0, 1/4)$ satisfies $1 - \min\{\|u_p\|_\infty, \|1 - u_p\|_\infty\} = 1 - p \ge 3/4$ and
$\|\nabla u_p\|_\infty = 0$, while $f_p = p^{-4} \mathbf{1}_{\{\eta \equiv \mathrm{true}\}}$ is a
probability density with $\int \Gamma^{\mathcal{K}}_4(\sqrt{f_p})\,\mathrm{d}\nu_{u_p} = 0$; yet no
constants $C_1, C_2 \in \mathbb{R}$ can satisfy
$\int V^+(u_p, \eta) f_p(\eta)\,\mathrm{d}\nu_{u_p} \le
C_1 D_{\mathrm{KL}}(f_p \nu_{u_p} \| \nu_{u_p}) + C_2$ for all $p \in (0, 1/4)$, because the left
hand side equals $4(1 - p)^2 / p \sim 4/p$ while the relative entropy equals $4 \log(1/p)$. -/
theorem errata_triple_norm_min_vs_max :
    let V : Finset (Fin 1 → ZMod 4) := {fun _ ↦ (-1 : ZMod 4)}
    let u_p : ℝ → (Fin 1 → ZMod 4) → ℝ := fun p _ ↦ p
    let f_p : ℝ → ((Fin 1 → ZMod 4) → Bool) → ℝ :=
      fun p η ↦ if η = (fun _ ↦ true) then (1 / p) ^ 4 else 0
    (IsNegHalfLine V ∧ (0 : Fin 1 → ZMod 4) ∉ V ∧ torusBoxRadius V = 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) (1 / 4),
        3 / 4 ≤ 1 - min p (1 - p) ∧ discreteGradSup (u_p p) = 0) ∧
      (∀ p ∈ Ioo (0 : ℝ) (1 / 4),
        (∀ η, 0 ≤ f_p p η) ∧ ∫ η, f_p p η ∂bernoulliProdProfile (u_p p) = 1 ∧
          ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f_p p ω)) η
            ∂bernoulliProdProfile (u_p p) = 0) ∧
      (∀ p ∈ Ioo (0 : ℝ) (1 / 4),
        ∫ η, schellingVPlus V (1 / 2) (u_p p) η * f_p p η ∂bernoulliProdProfile (u_p p) =
          4 * (1 - p) ^ 2 / p ∧
        (InformationTheory.klDiv
          ((bernoulliProdProfile (u_p p)).withDensity (fun η ↦ ENNReal.ofReal (f_p p η)))
          (bernoulliProdProfile (u_p p))).toReal = 4 * Real.log (1 / p)) ∧
      ¬ ∃ C₁ C₂ : ℝ, ∀ p ∈ Ioo (0 : ℝ) (1 / 4),
        ∫ η, schellingVPlus V (1 / 2) (u_p p) η * f_p p η ∂bernoulliProdProfile (u_p p) ≤
          C₁ * (InformationTheory.klDiv
            ((bernoulliProdProfile (u_p p)).withDensity (fun η ↦ ENNReal.ofReal (f_p p η)))
            (bernoulliProdProfile (u_p p))).toReal + C₂ := by
  intro V u_p f_p
  have hneg : IsNegHalfLine V := by
    rw [isNegHalfLine_iff]
    intro s hs
    rw [Finset.mem_singleton.mp hs]
    decide
  have h0V : (0 : Fin 1 → ZMod 4) ∉ V := zero_notMem_of_isNegHalfLine hneg
  have hrad : torusBoxRadius V = 1 := by
    rw [torusBoxRadius_singleton]
    decide
  have hcard4 : Fintype.card (Fin 1 → ZMod 4) = 4 := by simp [ZMod.card]
  let η_top : (Fin 1 → ZMod 4) → Bool := fun _ ↦ true
  have hswap_top : ∀ (a b : Fin 1 → ZMod 4) (η : (Fin 1 → ZMod 4) → Bool),
      (swapCoord a b η = η_top) ↔ (η = η_top) := fun a b η ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← swapCoord_swapCoord a b η, h]
      ext z
      by_cases hza : z = a
      · subst hza; simp [η_top]
      · by_cases hzb : z = b
        · subst hzb; simp [η_top]
        · rw [swapCoord_of_ne η_top hza hzb]
    · subst h
      ext z
      by_cases hza : z = a
      · subst hza; simp [η_top]
      · by_cases hzb : z = b
        · subst hzb; simp [η_top]
        · rw [swapCoord_of_ne η_top hza hzb]
  have hf_props : ∀ p ∈ Ioo (0 : ℝ) (1 / 4),
      (∀ η, 0 ≤ f_p p η) ∧ ∫ η, f_p p η ∂bernoulliProdProfile (u_p p) = 1 ∧
        ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f_p p ω)) η
          ∂bernoulliProdProfile (u_p p) = 0 := by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hu01 : ∀ i, u_p p i ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨hp.1.le, by linarith [hp.2]⟩
    have hf0 : ∀ η, 0 ≤ f_p p η := fun η ↦ by
      dsimp only [f_p]; split_ifs <;> positivity
    have hf1 : ∫ η, f_p p η ∂bernoulliProdProfile (u_p p) = 1 := by
      have h := integral_indicator_singleton_bernoulli hu01 η_top ((1 / p) ^ 4) (fun _ ↦ 1)
      simp only [one_mul] at h
      dsimp only [f_p, η_top] at h ⊢
      rw [h]
      simp only [↓reduceIte, u_p, Finset.prod_const, Finset.card_univ, hcard4]
      field_simp [hp0.ne']
    have hcdc : ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f_p p ω)) η
        ∂bernoulliProdProfile (u_p p) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      rw [rateCarreDuChamp_kawasakiRate]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hfeq : f_p p (swapCoord i (i + Pi.single k 1) η) = f_p p η := by
        have hiff := hswap_top i (i + Pi.single k 1) η
        dsimp only [f_p, η_top] at hiff ⊢
        simp only [hiff]
      rw [hfeq, sub_self, zero_pow two_ne_zero]
    exact ⟨hf0, hf1, hcdc⟩
  have hvals : ∀ p ∈ Ioo (0 : ℝ) (1 / 4),
      ∫ η, schellingVPlus V (1 / 2) (u_p p) η * f_p p η ∂bernoulliProdProfile (u_p p) =
        4 * (1 - p) ^ 2 / p ∧
      (InformationTheory.klDiv
        ((bernoulliProdProfile (u_p p)).withDensity (fun η ↦ ENNReal.ofReal (f_p p η)))
        (bernoulliProdProfile (u_p p))).toReal = 4 * Real.log (1 / p) := by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hu01 : ∀ i, u_p p i ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨hp.1.le, by linarith [hp.2]⟩
    have hu_ioo : ∀ i, u_p p i ∈ Ioo (0 : ℝ) 1 := fun _ ↦ ⟨hp.1, by linarith [hp.2]⟩
    obtain ⟨hf0, hf1, -⟩ := hf_props p hp
    have hvp_top : schellingVPlus V (1 / 2) (u_p p) η_top = 4 * (1 - p) ^ 2 / p := by
      rw [schellingVPlus_eq_sum_thetaPlusSite_mul_omegaPlusSite V (1 / 2)
        (fun _ ↦ by dsimp [u_p]; linarith [hp.2]) η_top]
      have hterm : ∀ i : Fin 1 → ZMod 4,
          thetaPlusSite V (1 / 2) (u_p p) i η_top * omegaPlusSite (u_p p) i η_top =
            (1 - p) ^ 2 / p := fun i ↦ by
        rw [thetaPlusSite_def, omegaPlusSite_def,
          cPlusProfile_singleton_const (s := fun _ ↦ (-1 : ZMod 4)) ⟨hp.1.le, by linarith [hp.2]⟩ i,
          cPlusConfig_def, Finset.card_singleton, schellingKappa_one_half, meanField_def,
          Finset.card_singleton]
        simp only [V, η_top, u_p, Finset.sum_singleton, occInd_true, Nat.cast_one, Int.cast_zero,
          div_one, sub_zero, le_rfl, ↓reduceIte]
        ring
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, hcard4, nsmul_eq_mul]
      ring
    have hint_vp : ∫ η, schellingVPlus V (1 / 2) (u_p p) η * f_p p η
        ∂bernoulliProdProfile (u_p p) = 4 * (1 - p) ^ 2 / p := by
      have h := integral_indicator_singleton_bernoulli hu01 η_top ((1 / p) ^ 4)
        (schellingVPlus V (1 / 2) (u_p p))
      dsimp only [f_p, η_top] at h hvp_top ⊢
      rw [h, hvp_top]
      simp only [↓reduceIte, u_p, Finset.prod_const, Finset.card_univ, hcard4]
      field_simp [hp0.ne']
    set ν := bernoulliProdProfile (u_p p)
    set μ := ν.withDensity (fun η ↦ ENNReal.ofReal (f_p p η))
    have : IsProbabilityMeasure μ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
          (Filter.Eventually.of_forall hf0), hf1, ENNReal.ofReal_one]⟩
    have hμ_sing : ∀ η, μ.real {η} = f_p p η * ν.real {η} := fun η ↦ by
      rw [measureReal_def, withDensity_apply _ (measurableSet_singleton η), lintegral_singleton,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 η), ← measureReal_def]
    have hkl : (InformationTheory.klDiv μ ν).toReal = 4 * Real.log (1 / p) := by
      rw [toReal_klDiv_prob_eq_sum_log_singleton (bernoulliProdProfile_real_singleton_pos hu_ioo),
        Finset.sum_eq_single η_top]
      · have hν_top : ν.real {η_top} = p ^ 4 := by
          rw [bernoulliProdProfile_real_singleton_eq hu01 η_top]
          simp [η_top, u_p, Finset.prod_const, Finset.card_univ, hcard4]
        have hμ_top : μ.real {η_top} = 1 := by
          rw [hμ_sing η_top, hν_top]
          dsimp only [f_p, η_top]
          simp only [↓reduceIte]
          field_simp [hp0.ne']
        rw [hμ_top, hν_top, one_mul, show (1 : ℝ) / p ^ 4 = (1 / p) ^ 4 by field_simp [hp0.ne'],
          Real.log_pow, Nat.cast_ofNat]
      · intro η _ hne
        have h0 : μ.real {η} = 0 := by
          rw [hμ_sing η]
          change η ≠ (fun _ ↦ true) at hne
          simp [f_p, hne]
        rw [h0, zero_mul]
      · intro hm
        exact absurd (Finset.mem_univ η_top) hm
    exact ⟨hint_vp, hkl⟩
  refine ⟨⟨hneg, h0V, hrad⟩, ?_, hf_props, hvals, ?_⟩
  · intro p hp
    refine ⟨?_, discreteGradSup_const p⟩
    rw [min_eq_left (by linarith [hp.2])]
    linarith [hp.2]
  · rintro ⟨C₁, C₂, hC⟩
    let M : ℝ := max 4 (max C₁ C₂)
    have hM4 : 4 ≤ M := le_max_left _ _
    have hC₁M : C₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hC₂M : C₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hM_pos : 0 < M := by linarith
    let s : ℝ := 1 / (32 * M)
    have hs_pos : 0 < s := by positivity
    let p : ℝ := s ^ 2
    have hp_pos : 0 < p := by positivity
    have hs_le : s ≤ 1 / 128 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hp_lt : p < 1 / 4 := by nlinarith [hs_pos, hs_le]
    have hp_mem : p ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hp_pos, hp_lt⟩
    obtain ⟨hlhs, hrhs⟩ := hvals p hp_mem
    have hineq := hC p hp_mem
    rw [hlhs, hrhs] at hineq
    have h1p : 1 / p = 1024 * M ^ 2 := by
      dsimp only [p, s]
      field_simp [hM_pos.ne']
      ring
    have hlog_nn : 0 ≤ Real.log (1 / p) :=
      Real.log_nonneg (by rw [h1p]; nlinarith [hM4])
    have hlog_le : Real.log (1 / p) ≤ 64 * M := by
      have hsq : 1 / p = (1 / s) ^ 2 := by dsimp only [p]; field_simp [hs_pos.ne']
      have h1s : 1 / s = 32 * M := by dsimp only [s]; field_simp [hM_pos.ne']
      have hsub := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hs_pos)
      rw [hsq, Real.log_pow, Nat.cast_ofNat]
      linarith [h1s]
    have hlhs_ge : 1024 * M ^ 2 ≤ 4 * (1 - p) ^ 2 / p := by
      have h1mp : (1 / 4 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith [hp_lt]
      have hdiv : 1 / p ≤ 4 * (1 - p) ^ 2 / p := by
        rw [div_le_div_iff_of_pos_right hp_pos]
        linarith
      linarith [h1p]
    have hrhs_le : C₁ * (4 * Real.log (1 / p)) + C₂ ≤ 256 * M ^ 2 + M := by
      have h1 : C₁ * (4 * Real.log (1 / p)) ≤ M * (4 * (64 * M)) := by
        calc C₁ * (4 * Real.log (1 / p))
            ≤ M * (4 * Real.log (1 / p)) :=
              mul_le_mul_of_nonneg_right hC₁M (by positivity)
          _ ≤ M * (4 * (64 * M)) :=
              mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
      nlinarith [hC₂M]
    nlinarith [hM4, hlhs_ge, hineq, hrhs_le]

/-! ### 9. Kawasaki & Remark 4.2 (`errata_kawasaki_V_double_negation_and_VMinus_sign`) -/

/-- **Counterexample to double-negating $V(u, \eta)$ and mis-signing the $V^-$ transfer
identity**:
1. On $(\mathbb{Z}/3\mathbb{Z})^1$ with $V = \{-1\}$, $T = 1/2$, $\alpha = \beta = 1$,
   $u(0) = 1/4$, $u(1) = u(2) = 1/2$, $u' = F(u)$, and $\eta \equiv \mathrm{true}$, one has
   `schellingVKawasaki 1 u η > 0`, so double-negating `schellingVKawasaki` violates the current
   decomposition `schellingCurrent V (1/2) 1 1 u u' η`.
2. On $(\mathbb{Z}/3\mathbb{Z})^1$ with $V = \{-1\}$, $T = 1/2$, $u \equiv 1/2$, and
   $f = 8 \mathbf{1}_{\{\eta \equiv \mathrm{false}\}}$, one has
   $\int (-V^-(u, \eta)) f(\eta)\,\mathrm{d}\nu_u = 3/2 > 0$, so neither
   $\int (-V^-(u, \eta)) f(\eta)\,\mathrm{d}\nu_u =
   -\int V^+(1 - u, \xi) f(1 - \xi)\,\mathrm{d}\nu_{1 - u}$ nor the unsigned identity
   $\int V^-(u, \eta) f(\eta)\,\mathrm{d}\nu_u =
   \int V^+(1 - u, \xi) f(1 - \xi)\,\mathrm{d}\nu_{1 - u}$ holds. -/
theorem errata_kawasaki_V_double_negation_and_VMinus_sign :
    let V : Finset (Fin 1 → ZMod 3) := {fun _ ↦ (-1 : ZMod 3)}
    let u₁ : (Fin 1 → ZMod 3) → ℝ := fun i ↦ if i 0 = 0 then 1 / 4 else 1 / 2
    let u₁' : (Fin 1 → ZMod 3) → ℝ := discretePDERhs V (1 / 2) 1 1 u₁
    let η₁ : (Fin 1 → ZMod 3) → Bool := fun _ ↦ true
    let u₂ : (Fin 1 → ZMod 3) → ℝ := fun _ ↦ 1 / 2
    let f₂ : ((Fin 1 → ZMod 3) → Bool) → ℝ :=
      fun η ↦ if η = (fun _ ↦ false) then 8 else 0
    (∀ i, u₁ i ∈ Ioo (0 : ℝ) 1) ∧
      0 < schellingVKawasaki 1 u₁ η₁ ∧
      schellingCurrent V (1 / 2) 1 1 u₁ u₁' η₁ ≠
        -(-schellingVKawasaki 1 u₁ η₁) + schellingVPlus V (1 / 2) u₁ η₁ -
          schellingVMinus V (1 / 2) u₁ η₁ ∧
      0 < ∫ η, (-schellingVMinus V (1 / 2) u₂ η) * f₂ η ∂bernoulliProdProfile u₂ ∧
      (∫ η, (-schellingVMinus V (1 / 2) u₂ η) * f₂ η ∂bernoulliProdProfile u₂ ≠
          -∫ ξ, schellingVPlus V (1 / 2) (fun i ↦ 1 - u₂ i) ξ * f₂ (flipConfig ξ)
            ∂bernoulliProdProfile (fun i ↦ 1 - u₂ i) ∧
        ∫ η, schellingVMinus V (1 / 2) u₂ η * f₂ η ∂bernoulliProdProfile u₂ ≠
          ∫ ξ, schellingVPlus V (1 / 2) (fun i ↦ 1 - u₂ i) ξ * f₂ (flipConfig ξ)
            ∂bernoulliProdProfile (fun i ↦ 1 - u₂ i)) := by
  intro V u₁ u₁' η₁ u₂ f₂
  have hneg : IsNegHalfLine V := by
    rw [isNegHalfLine_iff]
    intro s hs
    rw [Finset.mem_singleton.mp hs]
    decide
  have h0V : (0 : Fin 1 → ZMod 3) ∉ V := zero_notMem_of_isNegHalfLine hneg
  have hVne : V.Nonempty := Finset.singleton_nonempty _
  have hu₁ : ∀ i, u₁ i ∈ Ioo (0 : ℝ) 1 := fun i ↦ by
    dsimp only [u₁]; split_ifs <;> constructor <;> norm_num
  have hom_pos : ∀ j : Fin 1 → ZMod 3, 0 < omegaSite u₁ j η₁ := fun j ↦ by
    rw [omegaSite_of_true rfl (hu₁ j).2.ne]
    exact one_div_pos.mpr (hu₁ j).1
  have hVK_pos : 0 < schellingVKawasaki 1 u₁ η₁ := by
    rw [schellingVKawasaki_eq_two_mul]
    have hterm_nn : ∀ i : Fin 1 → ZMod 3,
        0 ≤ ∑ k : Fin 1,
          (u₁ i - u₁ (i + Pi.single k 1)) ^ 2 * omegaSite u₁ (i + Pi.single k 1) η₁ *
            omegaSite u₁ i η₁ := fun i ↦
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hom_pos _).le) (hom_pos _).le
    have hterm0_pos :
        0 < ∑ k : Fin 1,
          (u₁ 0 - u₁ (0 + Pi.single k 1)) ^ 2 * omegaSite u₁ (0 + Pi.single k 1) η₁ *
            omegaSite u₁ 0 η₁ := by
      rw [Fin.sum_univ_one]
      have hu0 : u₁ 0 = 1 / 4 := by dsimp only [u₁]; simp
      have hu1 : u₁ (0 + Pi.single 0 1) = 1 / 2 := by simp [u₁]
      rw [hu0, hu1]
      exact mul_pos (mul_pos (by norm_num) (hom_pos _)) (hom_pos _)
    have hsum_pos : 0 < ∑ i : Fin 1 → ZMod 3, ∑ k : Fin 1,
        (u₁ i - u₁ (i + Pi.single k 1)) ^ 2 * omegaSite u₁ (i + Pi.single k 1) η₁ *
          omegaSite u₁ i η₁ :=
      lt_of_lt_of_le hterm0_pos (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ 0))
    positivity
  have hcur : schellingCurrent V (1 / 2) 1 1 u₁ u₁' η₁ ≠
      -(-schellingVKawasaki 1 u₁ η₁) + schellingVPlus V (1 / 2) u₁ η₁ -
        schellingVMinus V (1 / 2) u₁ η₁ := by
    rw [schellingCurrent_eq_of_discretePDE h0V hVne (1 / 2) 1 1 hu₁
      (fun i ↦ discretePDERhs_eq_sum V (1 / 2) 1 1 u₁ i) η₁]
    linarith
  have hcard3 : Fintype.card (Fin 1 → ZMod 3) = 3 := by simp [ZMod.card]
  have hu₂01 : ∀ i, u₂ i ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num [u₂], by norm_num [u₂]⟩
  let η₀ : (Fin 1 → ZMod 3) → Bool := fun _ ↦ false
  have hprod_false :
      (∏ i : Fin 1 → ZMod 3, if η₀ i then u₂ i else 1 - u₂ i) = 1 / 8 := by
    simp only [η₀, Bool.false_eq_true, ↓reduceIte, u₂, Finset.prod_const, Finset.card_univ, hcard3]
    norm_num
  have hvm_val : schellingVMinus V (1 / 2) u₂ η₀ = -3 / 2 := by
    rw [schellingVMinus_def]
    have hterm : ∀ i : Fin 1 → ZMod 3,
        (cMinusConfig V (1 / 2) i η₀ - cMinusProfile V (1 / 2) i u₂) * u₂ i *
          omegaSite u₂ i η₀ = -1 / 2 := fun i ↦ by
      have hcm_prof : cMinusProfile V (1 / 2) i u₂ = 1 / 2 := by
        rw [← cPlusProfile_one_sub hVne (1 / 2) i u₂]
        have h1u₂ : (fun j : Fin 1 → ZMod 3 ↦ 1 - u₂ j) = fun _ ↦ (1 / 2 : ℝ) := by
          ext j; norm_num [u₂]
        rw [h1u₂]
        exact cPlusProfile_singleton_const (s := fun _ ↦ (-1 : ZMod 3))
          ⟨by norm_num, by norm_num⟩ i
      rw [hcm_prof, omegaSite_of_false rfl (by norm_num [u₂]), cMinusConfig_def,
        Finset.card_singleton, schellingKappa_one_half, meanField_def, Finset.card_singleton]
      simp only [V, η₀, u₂, Finset.sum_singleton, occInd_false, Nat.cast_one, Int.cast_zero,
        div_one, le_rfl, ↓reduceIte]
      norm_num
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, hcard3, nsmul_eq_mul]
    norm_num
  have hint_neg_vm :
      ∫ η, (-schellingVMinus V (1 / 2) u₂ η) * f₂ η ∂bernoulliProdProfile u₂ = 3 / 2 := by
    dsimp only [f₂]
    rw [integral_indicator_singleton_bernoulli hu₂01 η₀ 8 (fun η ↦ -schellingVMinus V (1 / 2) u₂ η),
      hprod_false, hvm_val]
    norm_num
  have htransf := integral_neg_schellingVMinus_mul_eq hVne (1 / 2) u₂ f₂
  have hint_vm :
      ∫ η, schellingVMinus V (1 / 2) u₂ η * f₂ η ∂bernoulliProdProfile u₂ = -3 / 2 := by
    have hrew : (fun η ↦ schellingVMinus V (1 / 2) u₂ η * f₂ η) =
        fun η ↦ -((-schellingVMinus V (1 / 2) u₂ η) * f₂ η) := by ext η; ring
    rw [hrew, integral_neg, hint_neg_vm]
    norm_num
  refine ⟨hu₁, hVK_pos, hcur, by linarith [hint_neg_vm], ?_, ?_⟩
  · rw [← htransf, hint_neg_vm]
    norm_num
  · rw [← htransf, hint_neg_vm, hint_vm]
    norm_num

/-! ### 10. Remark 4.3 origin outflow (`errata_smoothedLatticeFlow_origin_outflow`) -/

/-- **Counterexample to vanishing origin outflow of $\Phi_\ell = \Psi_\ell + \Psi_\ell * p_\ell$**:
for every dimension $d \ge 2$, while $\ell^{-(d - 1)} \to 0$ as $\ell \to \infty$, the origin
outflow $\sum_{k = 1}^d |\Phi_\ell(0, e_k)|$ does not converge to $0$ as $\ell \to \infty$ (being
bounded below by $1 - \ell^{-2d} \ge 1/2$ for all $\ell \ge 2$). -/
theorem errata_smoothedLatticeFlow_origin_outflow {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / (ℓ : ℝ) ^ (d - 1)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun ℓ : ℕ ↦ ∑ k : Fin d, |smoothedLatticeFlow d ℓ 0 (0 + latticeBasis k)|)
        atTop (𝓝 0) := by
  refine ⟨tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by omega : d - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop), ?_⟩
  intro hlim
  have hev : ∀ᶠ ℓ : ℕ in atTop,
      (1 / 2 : ℝ) ≤ ∑ k : Fin d, |smoothedLatticeFlow d ℓ 0 (0 + latticeBasis k)| := by
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    have hge := sum_abs_smoothedLatticeFlow_origin_ge (d := d) (ℓ := ℓ) (by omega)
    have hpow : (2 : ℝ) ≤ (ℓ : ℝ) ^ (2 * d) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (ℓ : ℝ) ^ (2 * d) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hℓ) _
    have hinv : ((ℓ : ℝ) ^ (2 * d))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) hpow
    linarith
  have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hlim hev
  linarith

/-! ### 11. Invariant interval (`errata_discretePDE_invariant_interval_two_delta`) -/

/-- **Counterexample to the $[\varepsilon, 1 - \varepsilon]$ invariance bound for
$\varepsilon < 2\delta$**: at $\beta = 1/20$, $\delta = \beta / (1 + 4\beta) = 1/24$, $T = 1/2$, and
$\varepsilon = 1/16$, all standing bounds of the $2\delta$ regime hold ($0 < \delta < 1/(4e)$,
$4\delta \le T \le 1 - 4\delta$, and $0 \le \varepsilon < 2\delta$), yet on
$(\mathbb{Z}/2001\mathbb{Z})^1$ with $V = (\mathbb{Z}/2001\mathbb{Z})^1 \setminus \{0\}$
($0 \notin V$, $K_N = 2000 > |\log(\varepsilon/2)| / \varepsilon^2$), the discrete PDE solution
starting from $u_0 \equiv \varepsilon \in [\varepsilon, 1 - \varepsilon]$ strictly exits
$[\varepsilon, 1 - \varepsilon]$ below $\varepsilon$ at positive times $t > 0$ (because
$p^\ell(1/20) = 1/22 < \varepsilon < 2\delta$). -/
theorem errata_discretePDE_invariant_interval_two_delta :
    let β : ℝ := 1 / 20
    let δ : ℝ := β / (1 + 4 * β)
    let T : ℝ := 1 / 2
    let ε : ℝ := 1 / 16
    (0 < β ∧ 0 < δ ∧ δ < 1 / (4 * Real.exp 1)) ∧
      (4 * δ ≤ T ∧ T ≤ 1 - 4 * δ) ∧
      (0 ≤ ε ∧ ε < 2 * δ ∧ schellingPhaseLeft β < ε) ∧
      ∃ (N : ℕ+) (V : Finset (Fin 1 → ZMod N)),
        (0 : Fin 1 → ZMod N) ∉ V ∧ V.Nonempty ∧
          |Real.log (ε / 2)| / ε ^ 2 < (V.card : ℝ) ∧
          ∃ t > 0, schellingDiscreteSol V T 1 β (fun _ ↦ ε) t 0 < ε := by
  intro β δ T ε
  have hδ : δ = 1 / 24 := by norm_num [δ, β]
  have hδ_lt_exp : δ < 1 / (4 * Real.exp 1) := by
    rw [hδ, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hpl : schellingPhaseLeft β < ε := by
    rw [schellingPhaseLeft_def]
    norm_num [β, ε]
  refine ⟨⟨by norm_num [β], by rw [hδ]; norm_num, hδ_lt_exp⟩,
    ⟨by rw [hδ]; norm_num [T], by rw [hδ]; norm_num [T]⟩,
    ⟨by norm_num [ε], by rw [hδ]; norm_num [ε], hpl⟩, ?_⟩
  let N : ℕ+ := ⟨2001, by decide⟩
  let V : Finset (Fin 1 → ZMod N) := Finset.univ.erase 0
  have h0V : (0 : Fin 1 → ZMod N) ∉ V := Finset.notMem_erase 0 _
  have hcard : V.card = 2000 := by
    have h1 : (Finset.univ : Finset (Fin 1 → ZMod N)).card = 2001 := by
      rw [Finset.card_univ, Fintype.card_pi, Fin.prod_univ_one]
      exact ZMod.card 2001
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), h1]
  have hVne : V.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hK_gt : |Real.log (ε / 2)| / ε ^ 2 < (V.card : ℝ) := by
    rw [hcard]
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h32 : (32 : ℝ) < Real.exp 5 := by
      have hp : (2 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he2 (by norm_num) (by omega)
      have hexp5 : (Real.exp 1) ^ 5 = Real.exp 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog32 : Real.log 32 < 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h32
    have hlog_neg : Real.log (ε / 2) = -Real.log 32 := by
      have heq : ε / 2 = (32 : ℝ)⁻¹ := by norm_num [ε]
      rw [heq, Real.log_inv]
    have hlog_pos : 0 < Real.log 32 := Real.log_pos (by norm_num)
    rw [hlog_neg, abs_neg, abs_of_pos hlog_pos]
    have hε2 : ε ^ 2 = 1 / 256 := by norm_num [ε]
    rw [hε2]
    linarith
  have hg_lt : β * (1 - 2 * ε) + schellingG V.card T ε < 0 := by
    have hb := abs_schellingG_sub_schellingGInf_le (K := V.card) (by rw [hcard]; omega) T
      (p := ε) ⟨by norm_num [ε], by norm_num [ε]⟩
    have hp0 : thresholdMin T = 1 / 2 := by rw [thresholdMin_def]; norm_num [T]
    have hginf : schellingGInf T ε = -1 / 16 := by
      rw [schellingGInf_def, hp0]
      norm_num [ε]
    rw [hginf, hp0, hcard] at hb
    have hexp_small : ∀ x : ℝ, 700 ≤ x → Real.exp (-x) ≤ 1 / 700 := fun x hx ↦ by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h1 := Real.add_one_le_exp x
      linarith
    have he1 : Real.exp (-2 * ((2000 : ℕ) : ℝ) * (1 / 2 - ε) ^ 2) ≤ 1 / 700 := by
      have h := hexp_small (2 * ((2000 : ℕ) : ℝ) * (1 / 2 - ε) ^ 2) (by norm_num [ε])
      simpa only [neg_mul] using h
    have he2 : Real.exp (-2 * ((2000 : ℕ) : ℝ) * (1 / 2 - (1 - ε)) ^ 2) ≤ 1 / 700 := by
      have h := hexp_small (2 * ((2000 : ℕ) : ℝ) * (1 / 2 - (1 - ε)) ^ 2) (by norm_num [ε])
      simpa only [neg_mul] using h
    have hg_ub : schellingG 2000 T ε ≤ -1 / 16 + 2 / 700 := by
      have h2 := (abs_le.mp hb).2
      linarith
    have hβ_val : β * (1 - 2 * ε) = 7 / 160 := by norm_num [β, ε]
    rw [hcard, hβ_val]
    linarith [hg_ub]
  have hd0 : HasDerivAt (fun s ↦ schellingDiscreteSol V T 1 β (fun _ ↦ ε) s 0)
      (β * (1 - 2 * ε) + schellingG V.card T ε) 0 := by
    have hd := hasDerivAt_schellingDiscreteSol hVne T 1 β (fun _ ↦ ε) 0 0
    have hrhs : discretePDERhs V T 1 β (schellingDiscreteSol V T 1 β (fun _ ↦ ε) 0) 0 =
        β * (1 - 2 * ε) + schellingG V.card T ε := by
      have hinit : schellingDiscreteSol V T 1 β (fun _ ↦ ε) 0 = fun _ ↦ ε := by
        ext i; exact schellingDiscreteSol_zero V T 1 β (fun _ ↦ ε) i
      rw [hinit, discretePDERhs_eq_sum,
        schellingDrift_const hVne T 0 ⟨by norm_num [ε], by norm_num [ε]⟩]
      norm_num
    rwa [hrhs] at hd
  have hslope : Tendsto
      (fun t : ℝ ↦ t⁻¹ * (schellingDiscreteSol V T 1 β (fun _ ↦ ε) t 0 - ε))
      (𝓝[>] 0) (𝓝 (β * (1 - 2 * ε) + schellingG V.card T ε)) := by
    have hs := hd0.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht)
    simpa only [zero_add, schellingDiscreteSol_zero, smul_eq_mul] using hs
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t⁻¹ * (schellingDiscreteSol V T 1 β (fun _ ↦ ε) t 0 - ε) < 0 :=
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ht).and
      (hslope.eventually (gt_mem_nhds hg_lt))
  obtain ⟨t, ht_pos, ht_neg⟩ := hev.exists
  have hdiff_neg : schellingDiscreteSol V T 1 β (fun _ ↦ ε) t 0 - ε < 0 := by
    have hm := mul_lt_mul_of_pos_left ht_neg ht_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hm
  exact ⟨N, V, h0V, hVne, hK_gt, t, ht_pos, by linarith⟩

/-! ### 12. Constant-$K_N$ discrete PDE limit (`errata_discrconv_const_K_not_subdiffMild`) -/

/-- **Counterexample to discrete PDE convergence to a subdifferential mild solution without
$K_N \to \infty$**: in dimension $d = 1$ with $T = 1/2$, $\alpha = 1$, $\beta = 1/2$,
$u_0^N \equiv 1/4$, and $V_1 = \emptyset$, $V_N = \{1\}$ for $N \ge 2$ ($K_N = 1$ constant), all
standing discrete assumptions (`0 ∉ V N`, eventual nonemptiness, `IsLogBoundedRadius 2 V`,
`HasUniformDensityMargin (1/4) u₀`, and `HasUniformDiscreteGradBound 1 u₀`) hold, and for every
$N \ge 2$ the unique discrete PDE solution is identically
$u^N(t, i) = \frac{1}{2} - \frac{1}{4} e^{-t}$; however, its uniform limit
$u_{\mathrm{lim}}(t, x) = \frac{1}{2} - \frac{1}{4} e^{-t}$ is not an
`IsLimitDensityMildSolution (1/2) 1 (1/2) τ (fun _ ↦ 1/4)` on $[0, \tau]$ for any $\tau > 0$
(where the true limiting mild solution with $g_\infty(u) = -u$ on $[0, 1/2)$ is stationary at
$1/4$). -/
theorem errata_discrconv_const_K_not_subdiffMild :
    let V : ∀ N : ℕ+, Finset (Fin 1 → ZMod N) :=
      fun N ↦ if (N : ℕ) = 1 then ∅ else {fun _ ↦ 1}
    let u₀ : ∀ N : ℕ+, (Fin 1 → ZMod N) → ℝ := fun _ _ ↦ 1 / 4
    let u_lim : ℝ → UnitAddTorus (Fin 1) → ℝ := fun t _ ↦ 1 / 2 - (1 / 4) * Real.exp (-t)
    (∀ N : ℕ+, (0 : Fin 1 → ZMod N) ∉ V N) ∧
      (∀ᶠ N : ℕ+ in atTop, (V N).Nonempty) ∧
      IsLogBoundedRadius 2 V ∧
      HasUniformDensityMargin (1 / 4) u₀ ∧
      HasUniformDiscreteGradBound 1 u₀ ∧
      (∀ N : ℕ+, 2 ≤ (N : ℕ) → ∀ t ≥ 0, ∀ i : Fin 1 → ZMod N,
        schellingDiscreteSol (V N) (1 / 2) 1 (1 / 2) (u₀ N) t i =
          1 / 2 - (1 / 4) * Real.exp (-t)) ∧
      ∀ τ > 0, ¬ IsLimitDensityMildSolution (1 / 2) 1 (1 / 2) τ (fun _ ↦ 1 / 4) u_lim := by
  intro V u₀ u_lim
  have hV_eq : V = constOneShiftSeq := rfl
  have hev_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty := by
    filter_upwards [eventually_ge_atTop (⟨2, by decide⟩ : ℕ+)] with N hN
    rw [hV_eq]
    exact constOneShiftSeq_nonempty_of_two_le hN
  have hmargin : HasUniformDensityMargin (1 / 4) u₀ :=
    ⟨by norm_num, fun _ _ ↦ ⟨by norm_num [u₀], by norm_num [u₀]⟩⟩
  have hgrad : HasUniformDiscreteGradBound 1 u₀ := by
    refine ⟨zero_lt_one, fun N ↦ ?_⟩
    dsimp only [u₀]
    rw [discreteGradSup_const]
    positivity
  have hsol : ∀ N : ℕ+, 2 ≤ (N : ℕ) → ∀ t ≥ 0, ∀ i : Fin 1 → ZMod N,
      schellingDiscreteSol (V N) (1 / 2) 1 (1 / 2) (u₀ N) t i =
        1 / 2 - (1 / 4) * Real.exp (-t) := by
    intro N hN t ht i
    rw [hV_eq]
    have hne := constOneShiftSeq_nonempty_of_two_le hN
    have hcard := constOneShiftSeq_card_of_two_le hN
    let w : ℝ → (Fin 1 → ZMod N) → ℝ := fun s _ ↦ 1 / 2 - (1 / 4) * Real.exp (-s)
    have hw_sol : IsDiscretePDESolution (constOneShiftSeq N) (1 / 2) 1 (1 / 2) (u₀ N) w := by
      refine ⟨fun j ↦ by simp [w, u₀]; norm_num, fun j ↦ by dsimp only [w]; fun_prop,
        fun s hs j ↦ ?_⟩
      have hd : HasDerivAt (fun r : ℝ ↦ 1 / 2 - (1 / 4) * Real.exp (-r))
          ((1 / 4) * Real.exp (-s)) s := by
        have h1 := (((hasDerivAt_neg s).exp).const_mul (1 / 4 : ℝ)).const_sub (1 / 2 : ℝ)
        exact h1.congr_deriv (by ring)
      have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
      have hw_mem : 1 / 2 - (1 / 4) * Real.exp (-s) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith⟩
      have hrhs : discretePDERhs (constOneShiftSeq N) (1 / 2) 1 (1 / 2) (w s) j =
          (1 / 4) * Real.exp (-s) := by
        rw [discretePDERhs_eq_sum]
        dsimp only [w]
        rw [schellingDrift_const hne (1 / 2) j hw_mem, hcard, schellingG_one_half_threshold,
          Fin.sum_univ_one]
        ring
      rwa [hrhs]
    exact (congrFun (eq_schellingDiscreteSol_of_isDiscretePDESolution hne hw_sol ht) i).symm
  refine ⟨by rw [hV_eq]; exact constOneShiftSeq_zero_notMem, hev_ne,
    by rw [hV_eq]; exact isLogBoundedRadius_constOneShiftSeq, hmargin, hgrad, hsol, ?_⟩
  intro τ hτ hu
  obtain ⟨w, hw_m, hw_b, hw_env, hu_eq⟩ :=
    hu.exists_torusDuhamel ⟨by norm_num, by norm_num⟩ zero_lt_one aestronglyMeasurable_const
      (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  have hρ : thresholdShift (1 / 2) = 0 := by
    rw [thresholdShift_def]
    norm_num
  have hw_ae : ∀ᵐ p : ℝ × UnitAddTorus (Fin 1) ∂((volume.restrict (Icc 0 τ)).prod volume),
      w p.1 p.2 = -1 := by
    filter_upwards [hw_env] with p hp
    have hlt : 2 * u_lim p.1 p.2 - 1 < 0 := by
      dsimp only [u_lim]
      linarith [Real.exp_pos (-p.1)]
    rw [schellingHInf_def, schellingHInfRight_def, hρ] at hp
    simp only [mul_zero, hlt.le, hlt, ↓reduceIte] at hp
    linarith
  let g₁ : ℝ → UnitAddTorus (Fin 1) → ℝ := fun s y ↦ 1 / 2 + (w s y + 1) / 2
  let g₂ : ℝ → UnitAddTorus (Fin 1) → ℝ := fun _ _ ↦ 1 / 2
  have hg₁_m : Measurable (Function.uncurry g₁) := by
    have hrew : Function.uncurry g₁ = fun p ↦ 1 / 2 + (Function.uncurry w p + 1) / 2 := rfl
    rw [hrew]
    exact measurable_const.add ((hw_m.add measurable_const).div_const 2)
  have hg₁_b : ∀ s ∈ Icc 0 τ, ∀ y, |g₁ s y| ≤ 2 := fun s _ y ↦ by
    dsimp only [g₁]
    have hb := abs_le.mp (hw_b s y)
    rw [abs_le]
    constructor <;> linarith
  have hg₂_b : ∀ s ∈ Icc 0 τ, ∀ y, |g₂ s y| ≤ 2 := fun _ _ _ ↦ by norm_num [g₂]
  have hle1 : ∀ᵐ p : ℝ × UnitAddTorus (Fin 1) ∂((volume.restrict (Icc 0 τ)).prod volume),
      g₁ p.1 p.2 ≤ g₂ p.1 p.2 := by
    filter_upwards [hw_ae] with p hp
    dsimp only [g₁, g₂]
    rw [hp]
    norm_num
  have hle2 : ∀ᵐ p : ℝ × UnitAddTorus (Fin 1) ∂((volume.restrict (Icc 0 τ)).prod volume),
      g₂ p.1 p.2 ≤ g₁ p.1 p.2 := by
    filter_upwards [hw_ae] with p hp
    dsimp only [g₁, g₂]
    rw [hp]
    norm_num
  have hduhamel_eq :
      torusDuhamel (2 * (1 / 2) + 1) (4 * 1) (fun _ ↦ (1 / 4 : ℝ)) g₁ τ 0 =
        torusDuhamel (2 * (1 / 2) + 1) (4 * 1) (fun _ ↦ (1 / 4 : ℝ)) g₂ τ 0 :=
    le_antisymm
      (torusDuhamel_mono_forcing (by norm_num) hτ.le hg₁_m hg₁_b measurable_const hg₂_b hle1 0)
      (torusDuhamel_mono_forcing (by norm_num) hτ.le measurable_const hg₂_b hg₁_m hg₁_b hle2 0)
  have hg₂_eval :
      torusDuhamel (2 * (1 / 2) + 1) (4 * 1) (fun _ ↦ (1 / 4 : ℝ)) g₂ τ 0 = 1 / 4 := by
    rw [show (2 : ℝ) * (1 / 2) + 1 = 2 by norm_num, show (4 : ℝ) * 1 = 4 by norm_num,
      torusDuhamel_const_space (by norm_num) (1 / 4) (fun _ ↦ 1 / 2) hτ.le 0]
    have hint : ∫ s in (0 : ℝ)..τ, Real.exp (-2 * (τ - s)) * (1 / 2) =
        (1 - Real.exp (-2 * τ)) / 4 := by
      rw [intervalIntegral.integral_mul_const, integral_exp_damped_const 2 τ (by norm_num)]
      ring
    rw [hint]
    ring
  have hval := hu_eq τ ⟨hτ.le, le_rfl⟩ 0
  change u_lim τ 0 = torusDuhamel (2 * (1 / 2) + 1) (4 * 1) (fun _ ↦ (1 / 4 : ℝ)) g₁ τ 0 at hval
  rw [hduhamel_eq, hg₂_eval] at hval
  dsimp only [u_lim] at hval
  have hexp_lt : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

end Papers.arxiv_2302_09866
