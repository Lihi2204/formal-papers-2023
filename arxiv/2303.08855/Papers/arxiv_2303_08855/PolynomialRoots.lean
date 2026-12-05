module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "Refined
   Bohr inequality for functions in $\mathbb{C}^n$ and in complex Banach spaces",
   arXiv:2303.08855, https://arxiv.org/abs/2303.08855. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Polynomial Root Equations and Majorant Bounds

This module formalizes, under standard Lean axioms, the auxiliary real polynomial families,
maximal root radii in `(0, 1)`, and sharp majorant inequalities underlying the refined
multidimensional and Banach-space Bohr inequalities of Sabir Ahammed and Molla Basir Ahamed
(`arXiv:2303.08855v1`).

## Main declarations

* `Papers.arxiv_2303_08855.phi1`, `Papers.arxiv_2303_08855.phi2`,
  `Papers.arxiv_2303_08855.phi3`: the three Liu–Liu auxiliary polynomials governing lacunary
  power series with initial term of degree `m` and tail starting at degree `N ≥ m + 1`.
* `Papers.arxiv_2303_08855.exists_isGreatest_pos_root_phi1`,
  `Papers.arxiv_2303_08855.exists_isGreatest_pos_root_phi2`,
  `Papers.arxiv_2303_08855.exists_isGreatest_pos_root_phi3`: existence and `(0, 1)` localization
  of the greatest positive root of each Liu–Liu polynomial.
* `Papers.arxiv_2303_08855.bohrPolyRadius`,
  `Papers.arxiv_2303_08855.bohrPolyMajorant_le_one`: the piecewise maximal positive root `r_{N,m}`
  (with `bohrPolyRadius 1 0 = 1 / 3` and `bohrPolyRadius 2 1 = 3 / 5`) and the master majorant
  bound `a * r ^ m + (1 - a ^ 2) * r ^ N / (1 - r) ≤ 1` for `r ≤ bohrPolyRadius N m`.
* `Papers.arxiv_2303_08855.refinedLacunaryPoly`,
  `Papers.arxiv_2303_08855.refinedLacunaryRadius`,
  `Papers.arxiv_2303_08855.refinedLacunaryMajorant_le_one`,
  `Papers.arxiv_2303_08855.rpow_inv_two_add_le_refinedLacunaryRadius`: the refined `k`-lacunary
  polynomial `(1 - c - c ^ 2) * r ^ (m + k) + r ^ k + c * r ^ m - 1`, its unique root `R_{k,m}(c)`
  in `(0, 1)` for `c ∈ [0, 1)`, the majorant characterization, and the lower bound
  `(1 / (2 + c)) ^ (1 / (p : ℝ)) ≤ refinedLacunaryRadius p m c`.
* `Papers.arxiv_2303_08855.kpLacunaryPoly`,
  `Papers.arxiv_2303_08855.kpLacunaryRadius`,
  `Papers.arxiv_2303_08855.kpTwoRegime_le_one`,
  `Papers.arxiv_2303_08855.exists_mem_Ico_kpMoebius_gt_one`: the Kayumov–Ponnusamy polynomial
  `-6 * r ^ (k - m) + r ^ (2 * (k - m)) + 8 * r ^ (2 * k) + 1`, its greatest positive root
  `r_{k,m} ∈ (0, 1)`, the two-regime majorant inequality, and the Möbius sharpness witness.
* `Papers.arxiv_2303_08855.zero_sub_majorant_le_one_of_le_three_fifths`,
  `Papers.arxiv_2303_08855.exists_mem_Ioo_zero_sub_majorant_gt_one`: the sharp `3 / 5` majorant
  inequality and extremal parameter witness for functions vanishing at the origin.

## Source correspondence

* `main.tex` (`arXiv:2303.08855v1`), `\label{Lem-1.1}` and proof of
  `\label{Thm-2.5}` (lines 294–304, 414–450): `phi1`, `phi2`, `phi3`, `bohrPolyRadius`,
  `bohrPolyRadius_one_zero`, `bohrPolyRadius_two_one`, `bohrPolyMajorant_le_one`.
* `main.tex`, `\label{Thmm-2.1}` and `\label{ee-1.2}` (lines
  264–274, 374–378, 487–512): `refinedLacunaryPoly`, `refinedLacunaryRadius`,
  `refinedLacunaryMajorant_le_one`, `rpow_inv_two_add_le_refinedLacunaryRadius`.
* `main.tex`, `\label{BS-eqqq-2.1}` (lines 338–347, 527–543):
  `kpLacunaryPoly`, `kpLacunaryRadius`, `kpTwoRegime_le_one`, `exists_mem_Ico_kpMoebius_gt_one`.
* `main.tex`, `\label{BS-thm-6.4}` (lines 575–581, 640–660):
  `zero_sub_majorant_le_one_of_le_three_fifths`, `exists_mem_Ioo_zero_sub_majorant_gt_one`.

## Formalization notes

* For the refined lacunary equation `\label{ee-1.2}`, several statements describe `R_{k,m}(c)`
  as the unique or maximal
  positive root without restricting to `(0, 1)`, whereas `\label{BS-thm-6.1}`,
  and the proof of `\label{BS-thm-2.7}` localize the root to `(0, 1)`. When `1 - c - c ^ 2 < 0`
  (i.e. `c > (\sqrt{5} - 1) / 2`), the leading coefficient is negative and `refinedLacunaryPoly`
  also vanishes at a point in `(1, ∞)`, as witnessed by `exists_root_gt_one_refinedLacunaryPoly`
  at `k = 1`, `m = 1`, `c = 4 / 5`. Restricting to `(0, 1)` yields a unique root for all
  `c ∈ [0, 1)`.
-/

public section

namespace Papers.arxiv_2303_08855

/-! ### Internal topological helpers for greatest roots in `(0, 1)` -/

/-- If a continuous real function `f` satisfies `f a ≤ 0` at some `a ∈ (0, 1)` and `0 < f 1`, then
the set of roots of `f` in `(0, 1)` is nonempty, bounded above, and attains its supremum at a root
in `[a, 1) ⊆ (0, 1)`, while `0 < f r` on `(sSup S, 1)`. -/
private theorem isGreatest_mem_Ioo_root_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (hfa : f a ≤ 0) (hf1 : 0 < f 1) :
    IsGreatest {r ∈ Set.Ioo 0 1 | f r = 0} (sSup {r ∈ Set.Ioo 0 1 | f r = 0}) ∧
      a ≤ sSup {r ∈ Set.Ioo 0 1 | f r = 0} ∧
      sSup {r ∈ Set.Ioo 0 1 | f r = 0} ∈ Set.Ioo 0 1 ∧
      ∀ r ∈ Set.Ioo (sSup {r ∈ Set.Ioo 0 1 | f r = 0}) 1, 0 < f r := by
  let S : Set ℝ := {r ∈ Set.Ioo 0 1 | f r = 0}
  have hmem0 : (0 : ℝ) ∈ Set.Icc (f a) (f 1) := ⟨hfa, hf1.le⟩
  obtain ⟨x₀, hx₀Icc, hfx₀⟩ :=
    intermediate_value_Icc ha.2.le hf.continuousOn hmem0
  have hx₀_lt_one : x₀ < 1 := lt_of_le_of_ne hx₀Icc.2 (by intro h; subst h; linarith)
  have hx₀S : x₀ ∈ S := ⟨⟨lt_of_lt_of_le ha.1 hx₀Icc.1, hx₀_lt_one⟩, hfx₀⟩
  have hS_ne : S.Nonempty := ⟨x₀, hx₀S⟩
  have hS_bdd : BddAbove S := ⟨1, fun r hr => hr.1.2.le⟩
  have ha_le : a ≤ sSup S := le_trans hx₀Icc.1 (le_csSup hS_bdd hx₀S)
  have hsSup_le_one : sSup S ≤ 1 := csSup_le hS_ne fun r hr => hr.1.2.le
  have hClosed : IsClosed {r : ℝ | f r = 0} := isClosed_singleton.preimage hf
  have hsSup_closure : sSup S ∈ closure S := csSup_mem_closure hS_ne hS_bdd
  have hsub : S ⊆ {r : ℝ | f r = 0} := fun _ hr => hr.2
  have hfsSup : f (sSup S) = 0 := hClosed.closure_subset_iff.2 hsub hsSup_closure
  have hsSup_lt_one : sSup S < 1 :=
    lt_of_le_of_ne hsSup_le_one (by intro h; rw [h] at hfsSup; linarith)
  have hsSup_Ioo : sSup S ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le ha.1 ha_le, hsSup_lt_one⟩
  have hsSup_mem : sSup S ∈ S := ⟨hsSup_Ioo, hfsSup⟩
  have hGreatest : IsGreatest S (sSup S) := ⟨hsSup_mem, fun r hr => le_csSup hS_bdd hr⟩
  refine ⟨hGreatest, ha_le, hsSup_Ioo, fun r hr => ?_⟩
  by_contra hnotpos
  push Not at hnotpos
  obtain ⟨y, hyIcc, hfy⟩ :=
    intermediate_value_Icc hr.2.le hf.continuousOn ⟨hnotpos, hf1.le⟩
  have hy_lt_one : y < 1 := lt_of_le_of_ne hyIcc.2 (by intro h; subst h; linarith)
  have hyS : y ∈ S := ⟨⟨lt_trans hsSup_Ioo.1 (lt_of_lt_of_le hr.1 hyIcc.1), hy_lt_one⟩, hfy⟩
  have hy_le : y ≤ sSup S := le_csSup hS_bdd hyS
  linarith [hr.1, hyIcc.1]

/-- When `0 < f r` for all `r ≥ 1`, positive roots of `f` automatically lie in `(0, 1)`, so `sSup`
of the positive root set is its greatest element and lies in `(0, 1)`. -/
private theorem isGreatest_pos_root_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (hfa : f a ≤ 0) (hf_ge_one : ∀ r : ℝ, 1 ≤ r → 0 < f r) :
    IsGreatest {r : ℝ | 0 < r ∧ f r = 0} (sSup {r : ℝ | 0 < r ∧ f r = 0}) ∧
      sSup {r : ℝ | 0 < r ∧ f r = 0} ∈ Set.Ioo 0 1 := by
  have hEq : {r : ℝ | 0 < r ∧ f r = 0} = {r ∈ Set.Ioo 0 1 | f r = 0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    refine ⟨fun ⟨hr0, hfr⟩ => ⟨⟨hr0, ?_⟩, hfr⟩, fun ⟨⟨hr0, _⟩, hfr⟩ => ⟨hr0, hfr⟩⟩
    by_contra hr1
    push Not at hr1
    linarith [hf_ge_one r hr1]
  rw [hEq]
  obtain ⟨hG, _, hIoo, _⟩ :=
    isGreatest_mem_Ioo_root_of_continuous hf ha hfa (hf_ge_one 1 le_rfl)
  exact ⟨hG, hIoo⟩

/-! ### Section 1: Liu–Liu polynomial family and `bohrPolyRadius` -/

/-- First Liu–Liu auxiliary polynomial `2 r^N + r - 1`, governing the `m = 0` Bohr radius regime. -/
def phi1 (N : ℕ) (r : ℝ) : ℝ :=
  2 * r ^ N + r - 1

/-- Unfolding identity for `phi1` as a function. -/
theorem phi1_def (N : ℕ) : phi1 N = fun r => 2 * r ^ N + r - 1 := by
  rfl

/-- Evaluation formula for `phi1`. -/
@[simp, grind =]
theorem phi1_apply (N : ℕ) (r : ℝ) : phi1 N r = 2 * r ^ N + r - 1 := by
  rfl

/-- Second Liu–Liu auxiliary polynomial
`4 r^{2(N-m)} + 4 r^{N+1-2m} - 4 r^{N-2m} + r^2 - 2 r + 1`, governing the `2 m < N` lacunary Bohr
radius regime. -/
def phi2 (N m : ℕ) (r : ℝ) : ℝ :=
  4 * r ^ (2 * (N - m)) + 4 * r ^ (N + 1 - 2 * m) - 4 * r ^ (N - 2 * m) + r ^ 2 - 2 * r + 1

/-- Unfolding identity for `phi2` as a function. -/
theorem phi2_def (N m : ℕ) :
    phi2 N m = fun r =>
      4 * r ^ (2 * (N - m)) + 4 * r ^ (N + 1 - 2 * m) - 4 * r ^ (N - 2 * m) + r ^ 2 - 2 * r + 1 :=
  by rfl

/-- Evaluation formula for `phi2`. -/
@[simp, grind =]
theorem phi2_apply (N m : ℕ) (r : ℝ) :
    phi2 N m r =
      4 * r ^ (2 * (N - m)) + 4 * r ^ (N + 1 - 2 * m) - 4 * r ^ (N - 2 * m) + r ^ 2 - 2 * r + 1 :=
  by rfl

/-- Third Liu–Liu auxiliary polynomial
`4 r^N + r^{2+2m-N} - 2 r^{1+2m-N} + r^{2m-N} + 4 r - 4`, governing the `m + 1 ≤ N ≤ 2 m` lacunary
Bohr radius regime. -/
def phi3 (N m : ℕ) (r : ℝ) : ℝ :=
  4 * r ^ N + r ^ (2 + 2 * m - N) - 2 * r ^ (1 + 2 * m - N) + r ^ (2 * m - N) + 4 * r - 4

/-- Unfolding identity for `phi3` as a function. -/
theorem phi3_def (N m : ℕ) :
    phi3 N m = fun r =>
      4 * r ^ N + r ^ (2 + 2 * m - N) - 2 * r ^ (1 + 2 * m - N) + r ^ (2 * m - N) + 4 * r - 4 :=
  by rfl

/-- Evaluation formula for `phi3`. -/
@[simp, grind =]
theorem phi3_apply (N m : ℕ) (r : ℝ) :
    phi3 N m r =
      4 * r ^ N + r ^ (2 + 2 * m - N) - 2 * r ^ (1 + 2 * m - N) + r ^ (2 * m - N) + 4 * r - 4 :=
  by rfl

/-- `phi1 N` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_phi1 (N : ℕ) : StrictMonoOn (phi1 N) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [phi1_apply]
  have hpow : x ^ N ≤ y ^ N := pow_le_pow_left₀ hx hxy.le N
  linarith

private theorem phi2_eq_sq_sub {N m : ℕ} (hNm : 2 * m < N) (r : ℝ) :
    phi2 N m r =
      (1 - r - 2 * r ^ (N - 2 * m)) ^ 2 - 4 * r ^ (2 * (N - 2 * m)) * (1 - r ^ (2 * m)) := by
  have h1 : N + 1 - 2 * m = (N - 2 * m) + 1 := by omega
  have h2 : 2 * (N - m) = 2 * (N - 2 * m) + 2 * m := by omega
  simp only [phi2_apply, h1, h2, pow_add, pow_one, pow_mul]
  ring

private theorem phi3_eq_sq_add {N m : ℕ} (hN2m : N ≤ 2 * m) (r : ℝ) :
    phi3 N m r = r ^ (2 * m - N) * (1 - r) ^ 2 + 4 * (r ^ N + r - 1) := by
  have h1 : 1 + 2 * m - N = (2 * m - N) + 1 := by omega
  have h2 : 2 + 2 * m - N = (2 * m - N) + 2 := by omega
  simp only [phi3_apply, h1, h2, pow_add, pow_one]
  ring

private theorem isGreatest_sSup_pos_root_phi1 {N : ℕ} (hN : 1 ≤ N) :
    IsGreatest {r : ℝ | 0 < r ∧ phi1 N r = 0} (sSup {r : ℝ | 0 < r ∧ phi1 N r = 0}) ∧
      sSup {r : ℝ | 0 < r ∧ phi1 N r = 0} ∈ Set.Ioo 0 1 := by
  have hf : Continuous (phi1 N) := by unfold phi1; fun_prop
  have ha : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hfa : phi1 N (1 / 3) ≤ 0 := by
    simp only [phi1_apply]
    have hpow : (1 / 3 : ℝ) ^ N ≤ (1 / 3 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    linarith
  have hge1 : ∀ r : ℝ, 1 ≤ r → 0 < phi1 N r := by
    intro r hr
    simp only [phi1_apply]
    have hpow : 1 ≤ r ^ N := one_le_pow₀ hr
    linarith
  exact isGreatest_pos_root_of_continuous hf ha hfa hge1

private theorem isGreatest_sSup_pos_root_phi2 {N m : ℕ} (hNm : 2 * m < N) :
    IsGreatest {r : ℝ | 0 < r ∧ phi2 N m r = 0} (sSup {r : ℝ | 0 < r ∧ phi2 N m r = 0}) ∧
      sSup {r : ℝ | 0 < r ∧ phi2 N m r = 0} ∈ Set.Ioo 0 1 := by
  have hf : Continuous (phi2 N m) := by unfold phi2; fun_prop
  have hd : 1 ≤ N - 2 * m := by omega
  obtain ⟨hG1, hr1_Ioo⟩ := isGreatest_sSup_pos_root_phi1 (N := N - 2 * m) hd
  let r₁ := sSup {r : ℝ | 0 < r ∧ phi1 (N - 2 * m) r = 0}
  have hr1_eq : 1 - r₁ - 2 * r₁ ^ (N - 2 * m) = 0 := by
    have h0 : phi1 (N - 2 * m) r₁ = 0 := hG1.1.2
    simp only [phi1_apply] at h0
    linarith
  have hfa : phi2 N m r₁ ≤ 0 := by
    rw [phi2_eq_sq_sub hNm, hr1_eq]
    have hpow_le : r₁ ^ (2 * m) ≤ 1 := pow_le_one₀ hr1_Ioo.1.le hr1_Ioo.2.le
    have hpow_pos : 0 ≤ r₁ ^ (2 * (N - 2 * m)) := pow_nonneg hr1_Ioo.1.le _
    nlinarith
  have hge1 : ∀ r : ℝ, 1 ≤ r → 0 < phi2 N m r := by
    intro r hr
    rw [phi2_eq_sq_sub hNm]
    have hu : 1 ≤ r ^ (N - 2 * m) := one_le_pow₀ hr
    have hv : 1 ≤ r ^ (2 * m) := one_le_pow₀ hr
    have hu2 : 0 ≤ r ^ (2 * (N - 2 * m)) := by positivity
    nlinarith
  exact isGreatest_pos_root_of_continuous hf hr1_Ioo hfa hge1

private theorem isGreatest_sSup_pos_root_phi3 {N m : ℕ} (hmN : m + 1 ≤ N) (hN2m : N ≤ 2 * m) :
    IsGreatest {r : ℝ | 0 < r ∧ phi3 N m r = 0} (sSup {r : ℝ | 0 < r ∧ phi3 N m r = 0}) ∧
      sSup {r : ℝ | 0 < r ∧ phi3 N m r = 0} ∈ Set.Ioo 0 1 := by
  have hf : Continuous (phi3 N m) := by unfold phi3; fun_prop
  have hN2 : 2 ≤ N := by omega
  have ha : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hfa : phi3 N m (1 / 2) ≤ 0 := by
    rw [phi3_eq_sq_add hN2m]
    have hpowN : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN2
    have hpowq : (1 / 2 : ℝ) ^ (2 * m - N) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hge1 : ∀ r : ℝ, 1 ≤ r → 0 < phi3 N m r := by
    intro r hr
    rw [phi3_eq_sq_add hN2m]
    have hpowN : 1 ≤ r ^ N := one_le_pow₀ hr
    have hsq : 0 ≤ r ^ (2 * m - N) * (1 - r) ^ 2 := by positivity
    linarith
  exact isGreatest_pos_root_of_continuous hf ha hfa hge1

/-- For every `N ≥ 1`, the positive root set of `phi1 N` has a greatest element, which lies in
`(0, 1)`. -/
theorem exists_isGreatest_pos_root_phi1 {N : ℕ} (hN : 1 ≤ N) :
    ∃ r₀ : ℝ, IsGreatest {r : ℝ | 0 < r ∧ phi1 N r = 0} r₀ ∧ r₀ ∈ Set.Ioo 0 1 :=
  ⟨_, isGreatest_sSup_pos_root_phi1 hN⟩

/-- For every `N > 2 m`, the positive root set of `phi2 N m` has a greatest element, which lies in
`(0, 1)`. -/
theorem exists_isGreatest_pos_root_phi2 {N m : ℕ} (hNm : 2 * m < N) :
    ∃ r₀ : ℝ, IsGreatest {r : ℝ | 0 < r ∧ phi2 N m r = 0} r₀ ∧ r₀ ∈ Set.Ioo 0 1 :=
  ⟨_, isGreatest_sSup_pos_root_phi2 hNm⟩

/-- For every `N` and `m` with `m + 1 ≤ N ≤ 2 m`, the positive root set of `phi3 N m` has a
greatest element, which lies in `(0, 1)`. -/
theorem exists_isGreatest_pos_root_phi3 {N m : ℕ} (hmN : m + 1 ≤ N) (hN2m : N ≤ 2 * m) :
    ∃ r₀ : ℝ, IsGreatest {r : ℝ | 0 < r ∧ phi3 N m r = 0} r₀ ∧ r₀ ∈ Set.Ioo 0 1 :=
  ⟨_, isGreatest_sSup_pos_root_phi3 hmN hN2m⟩

/-- Piecewise Liu–Liu maximal positive root `r_{N,m}` governing the multidimensional Bohr
inequality for power series with leading degree `m` and tail starting at degree `N ≥ m + 1`. -/
noncomputable def bohrPolyRadius (N m : ℕ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧
    (if m = 0 then phi1 N r else if 2 * m < N then phi2 N m r else phi3 N m r) = 0}

/-- Unfolding formula for `bohrPolyRadius`. -/
theorem bohrPolyRadius_def (N m : ℕ) :
    bohrPolyRadius N m = sSup {r : ℝ | 0 < r ∧
      (if m = 0 then phi1 N r else if 2 * m < N then phi2 N m r else phi3 N m r) = 0} := by
  rfl

/-- For `m + 1 ≤ N`, `bohrPolyRadius N m` is the greatest positive root of the active Liu–Liu
polynomial (`phi1 N` when `m = 0`, `phi2 N m` when `m ≠ 0` and `2 m < N`, and `phi3 N m` when
`m ≠ 0` and `N ≤ 2 m`). -/
theorem isGreatest_pos_root_bohrPolyRadius {N m : ℕ} (hNm : m + 1 ≤ N) :
    IsGreatest
      {r : ℝ | 0 < r ∧
        (if m = 0 then phi1 N r else if 2 * m < N then phi2 N m r else phi3 N m r) = 0}
      (bohrPolyRadius N m) := by
  rw [bohrPolyRadius_def]
  split_ifs with hm h2m
  · subst hm
    exact (isGreatest_sSup_pos_root_phi1 hNm).1
  · exact (isGreatest_sSup_pos_root_phi2 h2m).1
  · exact (isGreatest_sSup_pos_root_phi3 hNm (by omega)).1

/-- In the `m = 0` regime (`1 ≤ N`), `bohrPolyRadius N 0` is the greatest positive root of
`phi1 N`. -/
theorem isGreatest_pos_root_phi1_bohrPolyRadius {N : ℕ} (hN : 1 ≤ N) :
    IsGreatest {r : ℝ | 0 < r ∧ phi1 N r = 0} (bohrPolyRadius N 0) := by
  simpa using isGreatest_pos_root_bohrPolyRadius (N := N) (m := 0) hN

/-- In the `m ≠ 0`, `2 m < N` regime, `bohrPolyRadius N m` is the greatest positive root of
`phi2 N m`. -/
theorem isGreatest_pos_root_phi2_bohrPolyRadius {N m : ℕ} (hm : m ≠ 0) (hNm : 2 * m < N) :
    IsGreatest {r : ℝ | 0 < r ∧ phi2 N m r = 0} (bohrPolyRadius N m) := by
  have hle : m + 1 ≤ N := by omega
  simpa [hm, hNm] using isGreatest_pos_root_bohrPolyRadius hle

/-- In the `m ≠ 0`, `m + 1 ≤ N ≤ 2 m` regime, `bohrPolyRadius N m` is the greatest positive root of
`phi3 N m`. -/
theorem isGreatest_pos_root_phi3_bohrPolyRadius {N m : ℕ} (hm : m ≠ 0) (hmN : m + 1 ≤ N)
    (hN2m : N ≤ 2 * m) :
    IsGreatest {r : ℝ | 0 < r ∧ phi3 N m r = 0} (bohrPolyRadius N m) := by
  have hnot : ¬ 2 * m < N := by omega
  simpa [hm, hnot] using isGreatest_pos_root_bohrPolyRadius hmN

/-- For every `N` and `m` with `m + 1 ≤ N`, `bohrPolyRadius N m` lies strictly between `0` and
`1`. -/
theorem bohrPolyRadius_mem_Ioo {N m : ℕ} (hNm : m + 1 ≤ N) :
    bohrPolyRadius N m ∈ Set.Ioo 0 1 := by
  rw [bohrPolyRadius_def]
  split_ifs with hm h2m
  · subst hm
    exact (isGreatest_sSup_pos_root_phi1 hNm).2
  · exact (isGreatest_sSup_pos_root_phi2 h2m).2
  · exact (isGreatest_sSup_pos_root_phi3 hNm (by omega)).2

/-- At `(N, m) = (1, 0)`, the Liu–Liu Bohr radius equals the classical Bohr radius `1 / 3`. -/
@[simp]
theorem bohrPolyRadius_one_zero : bohrPolyRadius 1 0 = 1 / 3 := by
  have h := (isGreatest_pos_root_phi1_bohrPolyRadius le_rfl).1.2
  simp only [phi1_apply, pow_one] at h
  linarith

/-- At `(N, m) = (2, 1)`, the Liu–Liu Bohr radius equals `3 / 5`. -/
@[simp]
theorem bohrPolyRadius_two_one : bohrPolyRadius 2 1 = 3 / 5 := by
  have hG := (isGreatest_pos_root_phi3_bohrPolyRadius (N := 2) (m := 1)
    (by decide) le_rfl le_rfl).1
  have hpos : 0 < bohrPolyRadius 2 1 := hG.1
  have h0 : phi3 2 1 (bohrPolyRadius 2 1) = 0 := hG.2
  simp only [phi3_apply] at h0
  norm_num at h0
  nlinarith

/-- Master majorant bound for the Liu–Liu polynomial radius: for `m + 1 ≤ N`, `a ∈ [0, 1]`, and
`0 ≤ r ≤ bohrPolyRadius N m`, `a * r ^ m + (1 - a ^ 2) * r ^ N / (1 - r) ≤ 1`. -/
theorem bohrPolyMajorant_le_one {N m : ℕ} (hNm : m + 1 ≤ N) {a r : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ bohrPolyRadius N m) :
    a * r ^ m + (1 - a ^ 2) * r ^ N / (1 - r) ≤ 1 := by
  let R := bohrPolyRadius N m
  have hR : R ∈ Set.Ioo 0 1 := bohrPolyRadius_mem_Ioo hNm
  have hR_pos : 0 < R := hR.1
  have h1R : 0 < 1 - R := sub_pos.2 hR.2
  have h1r : 0 < 1 - r := by linarith
  have hmono :
      a * r ^ m + (1 - a ^ 2) * r ^ N / (1 - r) ≤
        a * R ^ m + (1 - a ^ 2) * R ^ N / (1 - R) := by
    have hrm : a * r ^ m ≤ a * R ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr m) ha0
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hrN : (1 - a ^ 2) * r ^ N ≤ (1 - a ^ 2) * R ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr N) ha2
    have hdiv : (1 - a ^ 2) * r ^ N / (1 - r) ≤ (1 - a ^ 2) * R ^ N / (1 - R) :=
      div_le_div₀ (by positivity) hrN h1R (by linarith)
    linarith
  refine hmono.trans ?_
  rw [← sub_nonneg]
  have hroot := (isGreatest_pos_root_bohrPolyRadius hNm).1.2
  change (if m = 0 then phi1 N R else if 2 * m < N then phi2 N m R else phi3 N m R) = 0 at hroot
  suffices hnum : 0 ≤ (1 - R) - (a * R ^ m * (1 - R) + (1 - a ^ 2) * R ^ N) by
    have hEq :
        1 - (a * R ^ m + (1 - a ^ 2) * R ^ N / (1 - R)) =
          ((1 - R) - (a * R ^ m * (1 - R) + (1 - a ^ 2) * R ^ N)) / (1 - R) := by
      field_simp [h1R.ne']
    rw [hEq]
    exact div_nonneg hnum h1R.le
  split_ifs at hroot with hm h2m
  · subst hm
    simp only [phi1_apply] at hroot
    have h1R_eq : 1 - R = 2 * R ^ N := by linarith
    have hRN : 0 ≤ R ^ N := pow_nonneg hR_pos.le N
    simp only [pow_zero, h1R_eq]
    nlinarith [sq_nonneg (1 - a)]
  · simp only [phi2_apply] at hroot
    have h1 : N + 1 - 2 * m = (N - 2 * m) + 1 := by omega
    have h2 : 2 * (N - m) = 2 * (N - 2 * m) + 2 * m := by omega
    have h3 : N = (N - 2 * m) + 2 * m := by omega
    let u := R ^ (N - 2 * m)
    let w := R ^ m
    have hu_pos : 0 < u := pow_pos hR_pos _
    have hroot' : 4 * u ^ 2 * w ^ 2 + 4 * u * R - 4 * u + R ^ 2 - 2 * R + 1 = 0 := by
      have hpow1 : R ^ (N + 1 - 2 * m) = u * R := by rw [h1, pow_add, pow_one]
      have hpow2 : R ^ (2 * (N - m)) = u ^ 2 * w ^ 2 := by
        rw [h2, pow_add, pow_mul', pow_mul']
      rw [← hroot, hpow1, hpow2]
      dsimp only [u]
      ring
    have hRN_eq : R ^ N = u * w ^ 2 := by
      rw [h3, pow_add, pow_mul']
    rw [hRN_eq]
    change 0 ≤ (1 - R) - (a * w * (1 - R) + (1 - a ^ 2) * (u * w ^ 2))
    have hid :
        4 * u * ((1 - R) - (a * w * (1 - R) + (1 - a ^ 2) * (u * w ^ 2))) +
          (4 * u ^ 2 * w ^ 2 + 4 * u * R - 4 * u + R ^ 2 - 2 * R + 1) =
          (2 * a * u * w - (1 - R)) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * a * u * w - (1 - R))]
  · simp only [phi3_apply] at hroot
    have hN2m : N ≤ 2 * m := by omega
    have h1 : 1 + 2 * m - N = (2 * m - N) + 1 := by omega
    have h2 : 2 + 2 * m - N = (2 * m - N) + 2 := by omega
    have h3 : N + (2 * m - N) = 2 * m := by omega
    let p := R ^ N
    let s := R ^ (2 * m - N)
    let w := R ^ m
    have hp_pos : 0 < p := pow_pos hR_pos N
    have hps : p * s = w ^ 2 := by
      dsimp only [p, s, w]
      rw [← pow_add, h3, pow_mul']
    have hroot' : 4 * p + s * R ^ 2 - 2 * s * R + s + 4 * R - 4 = 0 := by
      have hpow1 : R ^ (1 + 2 * m - N) = s * R := by rw [h1, pow_add, pow_one]
      have hpow2 : R ^ (2 + 2 * m - N) = s * R ^ 2 := by rw [h2, pow_add]
      rw [← hroot, hpow1, hpow2]
      dsimp only [p, s]
      ring
    change 0 ≤ (1 - R) - (a * w * (1 - R) + (1 - a ^ 2) * p)
    have hid :
        p * (4 * ((1 - R) - (a * w * (1 - R) + (1 - a ^ 2) * p)) +
          (4 * p + s * R ^ 2 - 2 * s * R + s + 4 * R - 4)) =
          (2 * a * p - w * (1 - R)) ^ 2 + (p * s - w ^ 2) * (1 - R) ^ 2 := by ring
    rw [hps, sub_self, zero_mul, add_zero] at hid
    nlinarith [sq_nonneg (2 * a * p - w * (1 - R))]

/-! ### Section 2: Refined lacunary polynomial and radius `R_{k,m}(c)` -/

/-- Refined `k`-lacunary auxiliary polynomial
`(1 - c - c ^ 2) * r ^ (m + k) + r ^ k + c * r ^ m - 1` associated with initial coefficient modulus
`c`. -/
def refinedLacunaryPoly (k m : ℕ) (c r : ℝ) : ℝ :=
  (1 - c - c ^ 2) * r ^ (m + k) + r ^ k + c * r ^ m - 1

/-- Unfolding identity for `refinedLacunaryPoly` as a function of `r`. -/
theorem refinedLacunaryPoly_def (k m : ℕ) (c : ℝ) :
    refinedLacunaryPoly k m c =
      fun r => (1 - c - c ^ 2) * r ^ (m + k) + r ^ k + c * r ^ m - 1 := by
  rfl

/-- Evaluation formula for `refinedLacunaryPoly`. -/
@[simp, grind =]
theorem refinedLacunaryPoly_apply (k m : ℕ) (c r : ℝ) :
    refinedLacunaryPoly k m c r =
      (1 - c - c ^ 2) * r ^ (m + k) + r ^ k + c * r ^ m - 1 := by
  rfl

/-- Algebraic bridge identifying `1 + refinedLacunaryPoly k m c r / (1 - r ^ k)` with the refined
lacunary majorant `r ^ m * (c + (1 - c ^ 2) * r ^ k / (1 - r ^ k))` on `[0, 1)` for `1 ≤ k`. -/
theorem one_add_refinedLacunaryPoly_div {k m : ℕ} (hk : 1 ≤ k) (c : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ico 0 1) :
    1 + refinedLacunaryPoly k m c r / (1 - r ^ k) =
      r ^ m * (c + (1 - c ^ 2) * r ^ k / (1 - r ^ k)) := by
  have hrk_lt : r ^ k < 1 := pow_lt_one₀ hr.1 hr.2 (by omega)
  have h1rk : 1 - r ^ k ≠ 0 := sub_ne_zero.2 hrk_lt.ne'
  simp only [refinedLacunaryPoly_apply, pow_add]
  field_simp [h1rk]
  ring

private theorem strictMonoOn_refinedLacunaryMajorant {k m : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ico 0 1) :
    StrictMonoOn (fun r : ℝ => r ^ m * (c + (1 - c ^ 2) * r ^ k / (1 - r ^ k)))
      (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hxk_lt : x ^ k < 1 := pow_lt_one₀ hx.1 hx.2 (by omega)
  have hyk_lt : y ^ k < 1 := pow_lt_one₀ hy.1 hy.2 (by omega)
  have hxyk : x ^ k < y ^ k := pow_lt_pow_left₀ hxy hx.1 (by omega)
  have h1xk : 0 < 1 - x ^ k := sub_pos.2 hxk_lt
  have h1yk : 0 < 1 - y ^ k := sub_pos.2 hyk_lt
  have hdiv_lt : (1 - c ^ 2) * x ^ k / (1 - x ^ k) < (1 - c ^ 2) * y ^ k / (1 - y ^ k) := by
    rw [div_lt_div_iff₀ h1xk h1yk]
    nlinarith
  have hinner_lt :
      c + (1 - c ^ 2) * x ^ k / (1 - x ^ k) < c + (1 - c ^ 2) * y ^ k / (1 - y ^ k) := by
    linarith
  have hinner_nonneg : 0 ≤ c + (1 - c ^ 2) * x ^ k / (1 - x ^ k) := by
    have h0 : 0 ≤ (1 - c ^ 2) * x ^ k / (1 - x ^ k) :=
      div_nonneg (mul_nonneg hc2.le (pow_nonneg hx.1 k)) h1xk.le
    linarith [hc.1]
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  have hym_pos : 0 < y ^ m := pow_pos hy_pos m
  have hxym : x ^ m ≤ y ^ m := pow_le_pow_left₀ hx.1 hxy.le m
  calc
    x ^ m * (c + (1 - c ^ 2) * x ^ k / (1 - x ^ k))
      ≤ y ^ m * (c + (1 - c ^ 2) * x ^ k / (1 - x ^ k)) :=
        mul_le_mul_of_nonneg_right hxym hinner_nonneg
    _ < y ^ m * (c + (1 - c ^ 2) * y ^ k / (1 - y ^ k)) :=
        mul_lt_mul_of_pos_left hinner_lt hym_pos

/-- Refined `k`-lacunary Bohr radius `R_{k,m}(c)`: the unique root in `(0, 1)` of
`refinedLacunaryPoly k m c` for `c < 1`, and `1` for `c ≥ 1`. -/
noncomputable def refinedLacunaryRadius (k m : ℕ) (c : ℝ) : ℝ :=
  if c < 1 then sSup {r ∈ Set.Ioo 0 1 | refinedLacunaryPoly k m c r = 0} else 1

/-- Unfolding formula for `refinedLacunaryRadius`. -/
theorem refinedLacunaryRadius_def (k m : ℕ) (c : ℝ) :
    refinedLacunaryRadius k m c =
      if c < 1 then sSup {r ∈ Set.Ioo 0 1 | refinedLacunaryPoly k m c r = 0} else 1 := by
  rfl

/-- When `1 ≤ c`, `refinedLacunaryRadius k m c = 1`. -/
@[simp]
theorem refinedLacunaryRadius_of_one_le (k m : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    refinedLacunaryRadius k m c = 1 := by
  rw [refinedLacunaryRadius_def]
  split_ifs with h
  · linarith
  · rfl

private theorem isGreatest_sSup_refinedLacunaryPoly {k m : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ico 0 1) :
    IsGreatest {r ∈ Set.Ioo 0 1 | refinedLacunaryPoly k m c r = 0}
        (refinedLacunaryRadius k m c) ∧
      refinedLacunaryRadius k m c ∈ Set.Ioo 0 1 := by
  have hf : Continuous (refinedLacunaryPoly k m c) := by
    unfold refinedLacunaryPoly; fun_prop
  have hf0 : refinedLacunaryPoly k m c 0 < 0 := by
    simp only [refinedLacunaryPoly_apply, zero_pow (show m + k ≠ 0 by omega),
      zero_pow (show k ≠ 0 by omega), mul_zero, zero_add]
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp only [pow_zero, mul_one]
      linarith [hc.2]
    · simp only [zero_pow hm.ne', mul_zero]
      norm_num
  have hf1 : 0 < refinedLacunaryPoly k m c 1 := by
    simp only [refinedLacunaryPoly_apply, one_pow, mul_one]
    nlinarith [hc.1, hc.2]
  obtain ⟨r₀, hr₀Icc, hfr₀⟩ :=
    intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn ⟨hf0.le, hf1.le⟩
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀Icc.1 (by intro h; subst h; linarith)
  have hr₀_lt : r₀ < 1 := lt_of_le_of_ne hr₀Icc.2 (by intro h; subst h; linarith)
  obtain ⟨hG, _, hIoo, _⟩ :=
    isGreatest_mem_Ioo_root_of_continuous hf ⟨hr₀_pos, hr₀_lt⟩ hfr₀.le hf1
  rw [refinedLacunaryRadius_def]
  split_ifs with hclt
  · exact ⟨hG, hIoo⟩
  · exact absurd hc.2 hclt

/-- For `1 ≤ k` and `c ∈ [0, 1)`, `refinedLacunaryRadius k m c` lies in `(0, 1)`. -/
theorem refinedLacunaryRadius_mem_Ioo {k m : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c ∈ Set.Ico 0 1) :
    refinedLacunaryRadius k m c ∈ Set.Ioo 0 1 :=
  (isGreatest_sSup_refinedLacunaryPoly hk hc).2

/-- For `1 ≤ k` and `c ∈ [0, 1)`, `refinedLacunaryRadius k m c` is the greatest root in `(0, 1)` of
`refinedLacunaryPoly k m c`. -/
theorem isGreatest_mem_Ioo_refinedLacunaryPoly_eq_zero {k m : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ico 0 1) :
    IsGreatest {r ∈ Set.Ioo 0 1 | refinedLacunaryPoly k m c r = 0}
      (refinedLacunaryRadius k m c) :=
  (isGreatest_sSup_refinedLacunaryPoly hk hc).1

/-- For `1 ≤ k` and `c ∈ [0, 1)`, `refinedLacunaryPoly k m c` vanishes at
`refinedLacunaryRadius k m c`. -/
theorem refinedLacunaryPoly_refinedLacunaryRadius {k m : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ico 0 1) :
    refinedLacunaryPoly k m c (refinedLacunaryRadius k m c) = 0 :=
  (isGreatest_mem_Ioo_refinedLacunaryPoly_eq_zero hk hc).1.2

private theorem refinedLacunaryMajorant_eq_one_at_radius {k m : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ico 0 1) :
    let R := refinedLacunaryRadius k m c
    R ^ m * (c + (1 - c ^ 2) * R ^ k / (1 - R ^ k)) = 1 := by
  intro R
  have hR : R ∈ Set.Ioo 0 1 := refinedLacunaryRadius_mem_Ioo hk hc
  have hbr := one_add_refinedLacunaryPoly_div (m := m) hk c ⟨hR.1.le, hR.2⟩
  rw [refinedLacunaryPoly_refinedLacunaryRadius hk hc, zero_div, add_zero] at hbr
  exact hbr.symm

/-- For `1 ≤ k` and `c ∈ [0, 1)`, `refinedLacunaryPoly k m c` has a unique root in `(0, 1)`, namely
`refinedLacunaryRadius k m c`. -/
theorem existsUnique_mem_Ioo_refinedLacunaryPoly_eq_zero {k m : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ico 0 1) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ refinedLacunaryPoly k m c r = 0 := by
  refine ⟨refinedLacunaryRadius k m c,
    ⟨refinedLacunaryRadius_mem_Ioo hk hc, refinedLacunaryPoly_refinedLacunaryRadius hk hc⟩, ?_⟩
  intro r ⟨hrIoo, hfr⟩
  have hR_Ioo := refinedLacunaryRadius_mem_Ioo (m := m) hk hc
  have hbr := one_add_refinedLacunaryPoly_div (m := m) hk c ⟨hrIoo.1.le, hrIoo.2⟩
  rw [hfr, zero_div, add_zero] at hbr
  have hM := refinedLacunaryMajorant_eq_one_at_radius (m := m) hk hc
  exact (strictMonoOn_refinedLacunaryMajorant hk hc).injOn
    ⟨hrIoo.1.le, hrIoo.2⟩ ⟨hR_Ioo.1.le, hR_Ioo.2⟩ (hbr.symm.trans hM.symm)

/-- On `[0, 1)`, `refinedLacunaryPoly k m c r ≤ 0` holds if and only if
`r ≤ refinedLacunaryRadius k m c` (for `1 ≤ k` and `c ∈ [0, 1)`). -/
theorem refinedLacunaryPoly_nonpos_iff {k m : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c ∈ Set.Ico 0 1)
    {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    refinedLacunaryPoly k m c r ≤ 0 ↔ r ≤ refinedLacunaryRadius k m c := by
  let R := refinedLacunaryRadius k m c
  have hR_Ioo : R ∈ Set.Ioo 0 1 := refinedLacunaryRadius_mem_Ioo hk hc
  have h1rk : 0 < 1 - r ^ k := sub_pos.2 (pow_lt_one₀ hr.1 hr.2 (by omega))
  have hbr := one_add_refinedLacunaryPoly_div (m := m) hk c hr
  have hM : R ^ m * (c + (1 - c ^ 2) * R ^ k / (1 - R ^ k)) = 1 :=
    refinedLacunaryMajorant_eq_one_at_radius hk hc
  have hle_iff :=
    (strictMonoOn_refinedLacunaryMajorant (m := m) hk hc).le_iff_le hr ⟨hR_Ioo.1.le, hR_Ioo.2⟩
  rw [← hbr, hM] at hle_iff
  rw [← hle_iff]
  constructor
  · intro h
    have hdiv : refinedLacunaryPoly k m c r / (1 - r ^ k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h h1rk.le
    linarith
  · intro h
    have hdiv : refinedLacunaryPoly k m c r / (1 - r ^ k) ≤ 0 := by linarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv h1rk.le
    rwa [div_mul_cancel₀ _ h1rk.ne'] at hmul

/-- On `(0, 1)`, `0 < refinedLacunaryPoly k m c r` holds if and only if
`refinedLacunaryRadius k m c < r` (for `1 ≤ k` and `c ∈ [0, 1)`). -/
theorem refinedLacunaryPoly_pos_iff {k m : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c ∈ Set.Ico 0 1)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    0 < refinedLacunaryPoly k m c r ↔ refinedLacunaryRadius k m c < r := by
  rw [← not_le, refinedLacunaryPoly_nonpos_iff hk hc ⟨hr.1.le, hr.2⟩, not_le]

/-- For `1 ≤ k`, `c ∈ [0, 1]`, and `0 ≤ r ≤ refinedLacunaryRadius k m c`, the refined lacunary
majorant satisfies `r ^ m * (c + (1 - c ^ 2) * r ^ k / (1 - r ^ k)) ≤ 1`. -/
theorem refinedLacunaryMajorant_le_one {k m : ℕ} (hk : 1 ≤ k) {c r : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ refinedLacunaryRadius k m c) :
    r ^ m * (c + (1 - c ^ 2) * r ^ k / (1 - r ^ k)) ≤ 1 := by
  rcases eq_or_lt_of_le hc1 with rfl | hclt
  · rw [refinedLacunaryRadius_of_one_le k m le_rfl] at hr
    simp only [one_pow, sub_self, zero_mul, zero_div, add_zero, mul_one]
    exact pow_le_one₀ hr0 hr
  · have hc : c ∈ Set.Ico 0 1 := ⟨hc0, hclt⟩
    have hR : refinedLacunaryRadius k m c ∈ Set.Ioo 0 1 := refinedLacunaryRadius_mem_Ioo hk hc
    have hrIco : r ∈ Set.Ico 0 1 := ⟨hr0, lt_of_le_of_lt hr hR.2⟩
    have hle :=
      (strictMonoOn_refinedLacunaryMajorant (m := m) hk hc).monotoneOn
        hrIco ⟨hR.1.le, hR.2⟩ hr
    exact hle.trans_eq (refinedLacunaryMajorant_eq_one_at_radius hk hc)

/-- For `1 ≤ k`, `c ∈ [0, 1)`, and `r ∈ (refinedLacunaryRadius k m c, 1)`, the refined lacunary
majorant strictly exceeds `1`. -/
theorem one_lt_refinedLacunaryMajorant {k m : ℕ} (hk : 1 ≤ k) {c r : ℝ}
    (hc : c ∈ Set.Ico 0 1) (hr : r ∈ Set.Ioo (refinedLacunaryRadius k m c) 1) :
    1 < r ^ m * (c + (1 - c ^ 2) * r ^ k / (1 - r ^ k)) := by
  have hR : refinedLacunaryRadius k m c ∈ Set.Ioo 0 1 := refinedLacunaryRadius_mem_Ioo hk hc
  have hrIco : r ∈ Set.Ico 0 1 := ⟨le_trans hR.1.le hr.1.le, hr.2⟩
  have hlt :=
    strictMonoOn_refinedLacunaryMajorant (m := m) hk hc ⟨hR.1.le, hR.2⟩ hrIco hr.1
  dsimp only at hlt
  have hM :
      refinedLacunaryRadius k m c ^ m *
          (c + (1 - c ^ 2) * refinedLacunaryRadius k m c ^ k /
            (1 - refinedLacunaryRadius k m c ^ k)) = 1 :=
    refinedLacunaryMajorant_eq_one_at_radius hk hc
  rwa [hM] at hlt

/-- At `(k, m) = (1, 0)` and `c ∈ [0, 1)`, the refined lacunary Bohr radius evaluates explicitly to
`1 / (2 + c)`. -/
theorem refinedLacunaryRadius_one_zero {c : ℝ} (hc : c ∈ Set.Ico 0 1) :
    refinedLacunaryRadius 1 0 c = 1 / (2 + c) := by
  have h0 := refinedLacunaryPoly_refinedLacunaryRadius (k := 1) (m := 0) le_rfl hc
  simp only [refinedLacunaryPoly_apply, zero_add, pow_one, pow_zero, mul_one] at h0
  have hfac :
      (1 - c - c ^ 2) * refinedLacunaryRadius 1 0 c + refinedLacunaryRadius 1 0 c + c - 1 =
        (1 - c) * ((2 + c) * refinedLacunaryRadius 1 0 c - 1) := by ring
  rw [hfac, mul_eq_zero] at h0
  have h1c : 1 - c ≠ 0 := sub_ne_zero.2 hc.2.ne'
  have hlin : (2 + c) * refinedLacunaryRadius 1 0 c - 1 = 0 := h0.resolve_left h1c
  have h2c : (2 + c : ℝ) ≠ 0 := by linarith [hc.1]
  rw [eq_div_iff h2c, mul_comm]
  linarith

/-- For every `c ∈ [0, 1)`, `refinedLacunaryRadius 1 0 c` strictly exceeds `1 / 3`. -/
theorem one_third_lt_refinedLacunaryRadius_one_zero {c : ℝ} (hc : c ∈ Set.Ico 0 1) :
    1 / 3 < refinedLacunaryRadius 1 0 c := by
  rw [refinedLacunaryRadius_one_zero hc]
  have h2c : 0 < 2 + c := by linarith [hc.1]
  rw [div_lt_div_iff₀ (by norm_num) h2c]
  linarith [hc.2]

/-- Explicit lower bound `(1 / (2 + c)) ^ (1 / (p : ℝ)) ≤ refinedLacunaryRadius p m c` for `1 ≤ p`
and `c ∈ [0, 1]`. -/
theorem rpow_inv_two_add_le_refinedLacunaryRadius {p m : ℕ} (hp : 1 ≤ p) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 / (2 + c)) ^ (1 / (p : ℝ)) ≤ refinedLacunaryRadius p m c := by
  have h2c_pos : 0 < 2 + c := by linarith
  have hbase_pos : 0 < 1 / (2 + c) := div_pos zero_lt_one h2c_pos
  have hbase_lt : 1 / (2 + c) < 1 := (div_lt_one h2c_pos).2 (by linarith)
  have hexp_pos : 0 < 1 / (p : ℝ) := by positivity
  rcases eq_or_lt_of_le hc1 with rfl | hclt
  · rw [refinedLacunaryRadius_of_one_le p m le_rfl]
    exact Real.rpow_le_one hbase_pos.le hbase_lt.le hexp_pos.le
  · have hc : c ∈ Set.Ico 0 1 := ⟨hc0, hclt⟩
    let r₀ : ℝ := (1 / (2 + c)) ^ (1 / (p : ℝ))
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hbase_pos _
    have hr₀_lt : r₀ < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt hexp_pos
    have hr₀_pow : r₀ ^ p = 1 / (2 + c) := by
      dsimp only [r₀]
      rw [one_div (p : ℝ)]
      exact Real.rpow_inv_natCast_pow hbase_pos.le (by omega)
    rw [← refinedLacunaryPoly_nonpos_iff hp hc ⟨hr₀_pos.le, hr₀_lt⟩]
    simp only [refinedLacunaryPoly_apply, pow_add, hr₀_pow]
    have hr₀m_le : r₀ ^ m ≤ 1 := pow_le_one₀ hr₀_pos.le hr₀_lt.le
    have hid :
        (1 - c - c ^ 2) * (r₀ ^ m * (1 / (2 + c))) + 1 / (2 + c) + c * r₀ ^ m - 1 =
          -(1 - r₀ ^ m) * (1 + c) / (2 + c) := by
      field_simp [h2c_pos.ne']
      ring
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) h2c_pos.le

/-- When `1 - c - c ^ 2 < 0` (e.g. `k = 1`, `m = 1`, `c = 4 / 5`), `refinedLacunaryPoly k m c`
admits an additional positive root strictly greater than `1`, showing that `(0, 1)` localization is
essential. -/
theorem exists_root_gt_one_refinedLacunaryPoly :
    ∃ r > 1, refinedLacunaryPoly 1 1 (4 / 5) r = 0 := by
  have hf : Continuous (refinedLacunaryPoly 1 1 (4 / 5)) := by
    unfold refinedLacunaryPoly; fun_prop
  have hf1 : 0 < refinedLacunaryPoly 1 1 (4 / 5) 1 := by
    simp only [refinedLacunaryPoly_apply]
    norm_num
  have hf4 : refinedLacunaryPoly 1 1 (4 / 5) 4 < 0 := by
    simp only [refinedLacunaryPoly_apply]
    norm_num
  obtain ⟨r, hrIcc, hfr⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 4) hf.continuousOn ⟨hf4.le, hf1.le⟩
  have hr_gt : 1 < r := lt_of_le_of_ne hrIcc.1 (by intro h; subst h; linarith)
  exact ⟨r, hr_gt, hfr⟩

/-! ### Section 3: Kayumov–Ponnusamy lacunary polynomial and radius `r_{k,m}` -/

/-- Kayumov–Ponnusamy `k`-lacunary polynomial
`-6 * r ^ (k - m) + r ^ (2 * (k - m)) + 8 * r ^ (2 * k) + 1`. -/
def kpLacunaryPoly (k m : ℕ) (r : ℝ) : ℝ :=
  -6 * r ^ (k - m) + r ^ (2 * (k - m)) + 8 * r ^ (2 * k) + 1

/-- Unfolding identity for `kpLacunaryPoly` as a function. -/
theorem kpLacunaryPoly_def (k m : ℕ) :
    kpLacunaryPoly k m =
      fun r => -6 * r ^ (k - m) + r ^ (2 * (k - m)) + 8 * r ^ (2 * k) + 1 := by
  rfl

/-- Evaluation formula for `kpLacunaryPoly`. -/
@[simp, grind =]
theorem kpLacunaryPoly_apply (k m : ℕ) (r : ℝ) :
    kpLacunaryPoly k m r = -6 * r ^ (k - m) + r ^ (2 * (k - m)) + 8 * r ^ (2 * k) + 1 := by
  rfl

/-- Kayumov–Ponnusamy `k`-lacunary Bohr radius `r_{k,m}`: the greatest root in `(0, 1)` of
`kpLacunaryPoly k m`. -/
noncomputable def kpLacunaryRadius (k m : ℕ) : ℝ :=
  sSup {r ∈ Set.Ioo 0 1 | kpLacunaryPoly k m r = 0}

/-- Unfolding formula for `kpLacunaryRadius`. -/
theorem kpLacunaryRadius_def (k m : ℕ) :
    kpLacunaryRadius k m = sSup {r ∈ Set.Ioo 0 1 | kpLacunaryPoly k m r = 0} := by
  rfl

private theorem kpLacunaryPoly_pos_of_one_le {k m : ℕ} (hmk : m ≤ k) {r : ℝ} (hr : 1 ≤ r) :
    0 < kpLacunaryPoly k m r := by
  simp only [kpLacunaryPoly_apply, pow_mul']
  have hx : 1 ≤ r ^ (k - m) := one_le_pow₀ hr
  have hxy : r ^ (k - m) ≤ r ^ k := pow_le_pow_right₀ hr (by omega)
  have hxy2 : (r ^ (k - m)) ^ 2 ≤ (r ^ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hxy 2
  nlinarith [sq_nonneg (3 * r ^ (k - m) - 1)]

private theorem kpLacunaryRadius_props_eq {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {r ∈ Set.Ioo 0 1 | kpLacunaryPoly k k r = 0} (kpLacunaryRadius k k) ∧
      kpLacunaryRadius k k ∈ Set.Ioo 0 1 ∧
      ∀ r ∈ Set.Ioo (kpLacunaryRadius k k) 1, 0 < kpLacunaryPoly k k r := by
  have hf : Continuous (kpLacunaryPoly k k) := by unfold kpLacunaryPoly; fun_prop
  have ha : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hfa : kpLacunaryPoly k k (1 / 2) ≤ 0 := by
    simp only [kpLacunaryPoly_apply, Nat.sub_self, mul_zero, pow_zero]
    have hpow : (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  have hf1 : 0 < kpLacunaryPoly k k 1 := kpLacunaryPoly_pos_of_one_le le_rfl le_rfl
  obtain ⟨hG, _, hIoo, hpos⟩ := isGreatest_mem_Ioo_root_of_continuous hf ha hfa hf1
  rw [← kpLacunaryRadius_def] at hG hIoo hpos
  exact ⟨hG, hIoo, hpos⟩

private theorem kpLacunaryRadius_props_lt {k m : ℕ} (hmk : m < k) :
    IsGreatest {r ∈ Set.Ioo 0 1 | kpLacunaryPoly k m r = 0} (kpLacunaryRadius k m) ∧
      (1 / 3 : ℝ) ^ (1 / ((k - m : ℕ) : ℝ)) ≤ kpLacunaryRadius k m ∧
      kpLacunaryRadius k m ∈ Set.Ioo 0 1 ∧
      ∀ r ∈ Set.Ioo (kpLacunaryRadius k m) 1, 0 < kpLacunaryPoly k m r := by
  have hf : Continuous (kpLacunaryPoly k m) := by unfold kpLacunaryPoly; fun_prop
  have hkm : 1 ≤ k - m := by omega
  have hexp_pos : 0 < 1 / ((k - m : ℕ) : ℝ) := by positivity
  let r₀ : ℝ := (1 / 3 : ℝ) ^ (1 / ((k - m : ℕ) : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hr₀_lt : r₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
  have hr₀_pow : r₀ ^ (k - m) = 1 / 3 := by
    dsimp only [r₀]
    rw [one_div (((k - m : ℕ) : ℝ))]
    exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hfa : kpLacunaryPoly k m r₀ ≤ 0 := by
    simp only [kpLacunaryPoly_apply]
    have hpow2 : r₀ ^ (2 * (k - m)) = 1 / 9 := by
      rw [pow_mul', hr₀_pow]
      norm_num
    have hpow2k : r₀ ^ (2 * k) ≤ r₀ ^ (2 * (k - m)) :=
      pow_le_pow_of_le_one hr₀_pos.le hr₀_lt.le (by omega)
    rw [hr₀_pow, hpow2] at *
    linarith
  have hf1 : 0 < kpLacunaryPoly k m 1 := kpLacunaryPoly_pos_of_one_le hmk.le le_rfl
  obtain ⟨hG, ha_le, hIoo, hpos⟩ :=
    isGreatest_mem_Ioo_root_of_continuous hf ⟨hr₀_pos, hr₀_lt⟩ hfa hf1
  rw [← kpLacunaryRadius_def] at hG ha_le hIoo hpos
  exact ⟨hG, ha_le, hIoo, hpos⟩

/-- For `1 ≤ k` and `m ≤ k`, `kpLacunaryRadius k m` lies in `(0, 1)`. -/
theorem kpLacunaryRadius_mem_Ioo {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    kpLacunaryRadius k m ∈ Set.Ioo 0 1 := by
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · exact (kpLacunaryRadius_props_eq hk).2.1
  · exact (kpLacunaryRadius_props_lt hlt).2.2.1

/-- For `1 ≤ k` and `m ≤ k`, `kpLacunaryRadius k m` is the greatest root of `kpLacunaryPoly k m`
in `(0, 1)`. -/
theorem isGreatest_mem_Ioo_kpLacunaryPoly_eq_zero {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    IsGreatest {r ∈ Set.Ioo 0 1 | kpLacunaryPoly k m r = 0} (kpLacunaryRadius k m) := by
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · exact (kpLacunaryRadius_props_eq hk).1
  · exact (kpLacunaryRadius_props_lt hlt).1

/-- Since `kpLacunaryPoly k m` has no roots in `[1, ∞)` for `m ≤ k`, `kpLacunaryRadius k m` is
also the greatest positive root of `kpLacunaryPoly k m` on `(0, ∞)`. -/
theorem isGreatest_pos_root_kpLacunaryPoly {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    IsGreatest {r : ℝ | 0 < r ∧ kpLacunaryPoly k m r = 0} (kpLacunaryRadius k m) := by
  have hEq :
      {r : ℝ | 0 < r ∧ kpLacunaryPoly k m r = 0} =
        {r ∈ Set.Ioo 0 1 | kpLacunaryPoly k m r = 0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    refine ⟨fun ⟨hr0, hfr⟩ => ⟨⟨hr0, ?_⟩, hfr⟩, fun ⟨⟨hr0, _⟩, hfr⟩ => ⟨hr0, hfr⟩⟩
    by_contra hr1
    push Not at hr1
    linarith [kpLacunaryPoly_pos_of_one_le hmk hr1]
  rw [hEq]
  exact isGreatest_mem_Ioo_kpLacunaryPoly_eq_zero hk hmk

/-- For `1 ≤ k` and `m ≤ k`, `kpLacunaryPoly k m` vanishes at `kpLacunaryRadius k m`. -/
theorem kpLacunaryPoly_kpLacunaryRadius {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    kpLacunaryPoly k m (kpLacunaryRadius k m) = 0 :=
  (isGreatest_mem_Ioo_kpLacunaryPoly_eq_zero hk hmk).1.2

/-- On `(kpLacunaryRadius k m, 1)`, `kpLacunaryPoly k m` is strictly positive (for `1 ≤ k` and
`m ≤ k`). -/
theorem kpLacunaryPoly_pos_of_gt {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (kpLacunaryRadius k m) 1) :
    0 < kpLacunaryPoly k m r := by
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · exact (kpLacunaryRadius_props_eq hk).2.2 r hr
  · exact (kpLacunaryRadius_props_lt hlt).2.2.2 r hr

private noncomputable def kpRegimeExpr (a u : ℝ) : ℝ :=
  a + if u ≤ a then u * (1 - a ^ 2) / (1 - u * a)
    else u * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - u ^ 2)

private theorem kpRegimeExpr_nonneg {a u : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u < 1) : 0 ≤ kpRegimeExpr a u := by
  dsimp only [kpRegimeExpr]
  split_ifs with hua
  · have h1ua : 0 < 1 - u * a := by nlinarith
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    positivity
  · positivity

private theorem kpRegimeExpr_mono {a u₁ u₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ < 1) :
    kpRegimeExpr a u₁ ≤ kpRegimeExpr a u₂ := by
  dsimp only [kpRegimeExpr]
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hmoeb_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 →
      x * (1 - a ^ 2) / (1 - x * a) ≤ y * (1 - a ^ 2) / (1 - y * a) := by
    intro x y hx hxy hy
    have h1x : 0 < 1 - x * a := by nlinarith
    have h1y : 0 < 1 - y * a := by nlinarith
    rw [div_le_div_iff₀ h1x h1y]
    nlinarith
  have hsqrt_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 →
      x * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - x ^ 2) ≤
        y * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - y ^ 2) := by
    intro x y hx hxy hy
    have h1y2 : 0 < 1 - y ^ 2 := by nlinarith
    have h1x2 : 1 - y ^ 2 ≤ 1 - x ^ 2 := by nlinarith
    have hsy : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.2 h1y2
    have hsxy : Real.sqrt (1 - y ^ 2) ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_le_sqrt h1x2
    exact div_le_div₀ (mul_nonneg (hx.trans hxy) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hxy (Real.sqrt_nonneg _)) hsy hsxy
  split_ifs with h1 h2 h2
  · linarith [hmoeb_mono u₁ u₂ hu₁ hu₁₂ hu₂]
  · have ha_lt1 : a < 1 := lt_of_lt_of_le (not_le.1 h2) hu₂.le
    have hstep1 : u₁ * (1 - a ^ 2) / (1 - u₁ * a) ≤ a * (1 - a ^ 2) / (1 - a * a) :=
      hmoeb_mono u₁ a hu₁ h1 ha_lt1
    have hmid1 : a * (1 - a ^ 2) / (1 - a * a) = a :=
      (div_eq_iff (by nlinarith : 1 - a * a ≠ 0)).2 (by ring)
    have hstep2 :
        a * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - a ^ 2) ≤
          u₂ * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - u₂ ^ 2) :=
      hsqrt_mono a u₂ ha0 (not_le.1 h2).le hu₂
    have hmid2 : a * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - a ^ 2) = a := by
      have hne : Real.sqrt (1 - a ^ 2) ≠ 0 :=
        (Real.sqrt_pos.2 (by nlinarith)).ne'
      exact mul_div_cancel_right₀ a hne
    linarith
  · linarith
  · linarith [hsqrt_mono u₁ u₂ hu₁ hu₁₂ hu₂]

private theorem kpMoebius_poly_identity {k m : ℕ} (hmk : m ≤ k) (a r : ℝ) :
    let u := r ^ k
    let v := r ^ m
    8 * u * v * (1 - u * a - v * (a + u - 2 * a ^ 2 * u)) =
      (4 * u * v * a - (u + v)) ^ 2 - v ^ 2 * kpLacunaryPoly k m r := by
  intro u v
  let x := r ^ (k - m)
  have hxv : x * v = u := by
    dsimp only [x, v, u]
    rw [← pow_add, Nat.sub_add_cancel hmk]
  have hkp : kpLacunaryPoly k m r = -6 * x + x ^ 2 + 8 * u ^ 2 + 1 := by
    simp only [kpLacunaryPoly_apply, pow_mul', x, u]
  rw [hkp, ← hxv]
  ring

/-- Two-regime Kayumov–Ponnusamy algebraic majorant bound: for `1 ≤ k`, `m ≤ k`, `a ∈ [0, 1]`, and
`0 ≤ r ≤ kpLacunaryRadius k m`, the two-regime majorant expression is bounded above by `1`. -/
theorem kpTwoRegime_le_one {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) {a r : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ kpLacunaryRadius k m) :
    r ^ m * (a + if r ^ k ≤ a then r ^ k * (1 - a ^ 2) / (1 - r ^ k * a)
      else r ^ k * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - (r ^ k) ^ 2)) ≤ 1 := by
  change r ^ m * kpRegimeExpr a (r ^ k) ≤ 1
  let R := kpLacunaryRadius k m
  have hR : R ∈ Set.Ioo 0 1 := kpLacunaryRadius_mem_Ioo hk hmk
  have hRk_lt : R ^ k < 1 := pow_lt_one₀ hR.1.le hR.2 (by omega)
  have hrk_le : r ^ k ≤ R ^ k := pow_le_pow_left₀ hr0 hr k
  have hrk_lt : r ^ k < 1 := lt_of_le_of_lt hrk_le hRk_lt
  have hrm_le : r ^ m ≤ R ^ m := pow_le_pow_left₀ hr0 hr m
  have hstep1 : r ^ m * kpRegimeExpr a (r ^ k) ≤ R ^ m * kpRegimeExpr a (R ^ k) := by
    calc
      r ^ m * kpRegimeExpr a (r ^ k)
        ≤ R ^ m * kpRegimeExpr a (r ^ k) :=
          mul_le_mul_of_nonneg_right hrm_le
            (kpRegimeExpr_nonneg ha0 ha1 (pow_nonneg hr0 k) hrk_lt)
      _ ≤ R ^ m * kpRegimeExpr a (R ^ k) :=
          mul_le_mul_of_nonneg_left
            (kpRegimeExpr_mono ha0 ha1 (pow_nonneg hr0 k) hrk_le hRk_lt)
            (pow_nonneg hR.1.le m)
  refine hstep1.trans ?_
  let u := R ^ k
  let v := R ^ m
  have hu_pos : 0 < u := pow_pos hR.1 k
  have hv_pos : 0 < v := pow_pos hR.1 m
  have hroot : kpLacunaryPoly k m R = 0 := kpLacunaryPoly_kpLacunaryRadius hk hmk
  have hu2_le : u ^ 2 ≤ 1 / 2 := by
    let x := R ^ (k - m)
    have hx_le : x ≤ 1 := pow_le_one₀ hR.1.le hR.2.le
    have hpoly : -6 * x + x ^ 2 + 8 * u ^ 2 + 1 = 0 := by
      simpa only [kpLacunaryPoly_apply, pow_mul', x, u] using hroot
    have hid : 8 * u ^ 2 - 4 = (-6 * x + x ^ 2 + 8 * u ^ 2 + 1) - (1 - x) * (5 - x) := by ring
    nlinarith
  have hbranch1 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → u ≤ b →
      v * (b + u * (1 - b ^ 2) / (1 - u * b)) ≤ 1 := by
    intro b hb0 hb1 hub
    have h1ub : 0 < 1 - u * b := by nlinarith [hRk_lt]
    have hEq :
        1 - v * (b + u * (1 - b ^ 2) / (1 - u * b)) =
          (1 - u * b - v * (b + u - 2 * b ^ 2 * u)) / (1 - u * b) := by
      rw [eq_div_iff h1ub.ne']
      have hdiv_eq : u * (1 - b ^ 2) / (1 - u * b) * (1 - u * b) = u * (1 - b ^ 2) :=
        div_mul_cancel₀ _ h1ub.ne'
      have hexpand :
          (1 - v * (b + u * (1 - b ^ 2) / (1 - u * b))) * (1 - u * b) =
            (1 - v * b) * (1 - u * b) - v * (u * (1 - b ^ 2) / (1 - u * b) * (1 - u * b)) := by
        ring
      rw [hexpand, hdiv_eq]
      ring
    rw [← sub_nonneg, hEq]
    refine div_nonneg ?_ h1ub.le
    have hid := kpMoebius_poly_identity (r := R) hmk b
    dsimp only at hid
    rw [hroot, mul_zero, sub_zero] at hid
    change 8 * u * v * (1 - u * b - v * (b + u - 2 * b ^ 2 * u)) =
      (4 * u * v * b - (u + v)) ^ 2 at hid
    have huv_pos : 0 < 8 * u * v := by positivity
    nlinarith [sq_nonneg (4 * u * v * b - (u + v))]
  change v * kpRegimeExpr a u ≤ 1
  dsimp only [kpRegimeExpr]
  split_ifs with hua
  · exact hbranch1 a ha0 ha1 hua
  · push Not at hua
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have hsu : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 h1u2
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h2ua_pos : 0 < 2 * u - a := by linarith
    have hsq_le :
        (u * Real.sqrt (1 - a ^ 2)) ^ 2 ≤ ((2 * u - a) * Real.sqrt (1 - u ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha2, Real.sq_sqrt h1u2.le]
      have hfac :
          (2 * u - a) ^ 2 * (1 - u ^ 2) - u ^ 2 * (1 - a ^ 2) =
            (u - a) * (u * (3 - 4 * u ^ 2) - a) := by ring
      have h34 : 1 ≤ 3 - 4 * u ^ 2 := by linarith
      have hterm2 : 0 ≤ u * (3 - 4 * u ^ 2) - a := by nlinarith
      nlinarith
    have hmul_le :
        u * Real.sqrt (1 - a ^ 2) ≤ (2 * u - a) * Real.sqrt (1 - u ^ 2) := by
      have hpos_sum : 0 < (2 * u - a) * Real.sqrt (1 - u ^ 2) + u * Real.sqrt (1 - a ^ 2) :=
        add_pos_of_pos_of_nonneg (mul_pos h2ua_pos hsu)
          (mul_nonneg hu_pos.le (Real.sqrt_nonneg _))
      nlinarith
    have hdiv_le :
        a + u * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - u ^ 2) ≤ 2 * u := by
      have hd : u * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - u ^ 2) ≤ 2 * u - a :=
        (div_le_iff₀ hsu).2 hmul_le
      linarith
    have hv2u : v * (2 * u) ≤ 1 := by
      have hbu := hbranch1 u hu_pos.le hRk_lt.le le_rfl
      have h2u_eq : u + u * (1 - u ^ 2) / (1 - u * u) = 2 * u := by
        have h1 : u * (1 - u ^ 2) / (1 - u * u) = u :=
          (div_eq_iff (by nlinarith : 1 - u * u ≠ 0)).2 (by ring)
        linarith
      rwa [h2u_eq] at hbu
    exact (mul_le_mul_of_nonneg_left hdiv_le hv_pos.le).trans hv2u

/-- For every `r ∈ (kpLacunaryRadius k m, 1)` (with `1 ≤ k` and `m ≤ k`), there exists a Möbius
parameter `a ∈ [0, 1)` such that `r ^ m * (a + r ^ k * (1 - a ^ 2) / (1 - a * r ^ k)) > 1`. -/
theorem exists_mem_Ico_kpMoebius_gt_one {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (kpLacunaryRadius k m) 1) :
    ∃ a ∈ Set.Ico 0 1, 1 < r ^ m * (a + r ^ k * (1 - a ^ 2) / (1 - a * r ^ k)) := by
  have hR : kpLacunaryRadius k m ∈ Set.Ioo 0 1 := kpLacunaryRadius_mem_Ioo hk hmk
  have hr_pos : 0 < r := lt_trans hR.1 hr.1
  have hpoly_pos : 0 < kpLacunaryPoly k m r := kpLacunaryPoly_pos_of_gt hk hmk hr
  let u := r ^ k
  let v := r ^ m
  let x := r ^ (k - m)
  have hu_pos : 0 < u := pow_pos hr_pos k
  have hu_lt : u < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
  have hv_pos : 0 < v := pow_pos hr_pos m
  have hx_pos : 0 < x := pow_pos hr_pos (k - m)
  have hx_le : x ≤ 1 := pow_le_one₀ hr_pos.le hr.2.le
  have hxv : x * v = u := by
    dsimp only [x, v, u]
    rw [← pow_add, Nat.sub_add_cancel hmk]
  have hx1_lt_4u : x + 1 < 4 * u := by
    have hkp : -6 * x + x ^ 2 + 8 * u ^ 2 + 1 > 0 := by
      simpa only [kpLacunaryPoly_apply, pow_mul', x, u] using hpoly_pos
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · have hx1 : x = 1 := by simp [x]
      rw [hx1] at hkp ⊢
      nlinarith
    · have hr₀_le : (1 / 3 : ℝ) ^ (1 / ((k - m : ℕ) : ℝ)) ≤ kpLacunaryRadius k m :=
        (kpLacunaryRadius_props_lt hlt).2.1
      have hr₀_lt_r : (1 / 3 : ℝ) ^ (1 / ((k - m : ℕ) : ℝ)) < r :=
        lt_of_le_of_lt hr₀_le hr.1
      have hr₀_nonneg : 0 ≤ (1 / 3 : ℝ) ^ (1 / ((k - m : ℕ) : ℝ)) := by positivity
      have hpow_lt :
          ((1 / 3 : ℝ) ^ (1 / ((k - m : ℕ) : ℝ))) ^ (k - m) < r ^ (k - m) :=
        pow_lt_pow_left₀ hr₀_lt_r hr₀_nonneg (by omega)
      have hr₀_pow : ((1 / 3 : ℝ) ^ (1 / ((k - m : ℕ) : ℝ))) ^ (k - m) = 1 / 3 := by
        rw [one_div (((k - m : ℕ) : ℝ))]
        exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
      have hx_gt : 1 / 3 < x := by rwa [hr₀_pow] at hpow_lt
      have hfac :
          (x + 1) ^ 2 - 2 * (6 * x - x ^ 2 - 1) = (3 * x - 1) * (x - 3) := by ring
      have hneg : (3 * x - 1) * (x - 3) < 0 := by nlinarith
      have hsq : (x + 1) ^ 2 < (4 * u) ^ 2 := by nlinarith
      nlinarith
  let a := (u + v) / (4 * u * v)
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < 1 := by
    dsimp only [a]
    rw [div_lt_one (by positivity), ← hxv]
    nlinarith
  refine ⟨a, ⟨ha_pos.le, ha_lt⟩, ?_⟩
  have h1au : 0 < 1 - a * u := by nlinarith
  have hid := kpMoebius_poly_identity hmk a r
  dsimp only at hid
  have h4uva : 4 * u * v * a - (u + v) = 0 := by
    dsimp only [a]
    have hne : 4 * u * v ≠ 0 := by positivity
    exact (sub_eq_zero).2 ((mul_div_cancel₀ _ hne))
  change 8 * u * v * (1 - u * a - v * (a + u - 2 * a ^ 2 * u)) =
    (4 * u * v * a - (u + v)) ^ 2 - v ^ 2 * kpLacunaryPoly k m r at hid
  rw [h4uva] at hid
  have hneg : 1 - u * a - v * (a + u - 2 * a ^ 2 * u) < 0 := by
    have huv_pos : 0 < 8 * u * v := by positivity
    have hv2_pos : 0 < v ^ 2 * kpLacunaryPoly k m r := mul_pos (sq_pos_of_pos hv_pos) hpoly_pos
    nlinarith
  have hEq :
      v * (a + u * (1 - a ^ 2) / (1 - a * u)) - 1 =
        -(1 - u * a - v * (a + u - 2 * a ^ 2 * u)) / (1 - a * u) := by
    rw [eq_div_iff h1au.ne']
    have hdiv_eq : u * (1 - a ^ 2) / (1 - a * u) * (1 - a * u) = u * (1 - a ^ 2) :=
      div_mul_cancel₀ _ h1au.ne'
    have hexpand :
        (v * (a + u * (1 - a ^ 2) / (1 - a * u)) - 1) * (1 - a * u) =
          v * a * (1 - a * u) + v * (u * (1 - a ^ 2) / (1 - a * u) * (1 - a * u)) -
            (1 - a * u) := by ring
    rw [hexpand, hdiv_eq]
    ring
  change 1 < v * (a + u * (1 - a ^ 2) / (1 - a * u))
  rw [← sub_pos, hEq]
  exact div_pos (by linarith) h1au

/-! ### Section 4: Quadratic majorant bound at `3 / 5` -/

/-- For every `b ∈ ℝ` and `0 ≤ r ≤ 3 / 5`, the origin-vanishing Bohr majorant satisfies
`b * r + (1 - b ^ 2) * r ^ 2 / (1 - r) ≤ 1`. -/
theorem zero_sub_majorant_le_one_of_le_three_fifths {b r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 3 / 5) :
    b * r + (1 - b ^ 2) * r ^ 2 / (1 - r) ≤ 1 := by
  have h1r : 0 < 1 - r := by linarith
  have hEq :
      1 - (b * r + (1 - b ^ 2) * r ^ 2 / (1 - r)) =
        ((2 * b * r - (1 - r)) ^ 2 - (5 * r - 3) * (r + 1)) / (4 * (1 - r)) := by
    field_simp [h1r.ne']
    ring
  rw [← sub_nonneg, hEq]
  refine div_nonneg ?_ (by positivity)
  nlinarith [sq_nonneg (2 * b * r - (1 - r))]

/-- Sharpness of the `3 / 5` threshold: for every `r ∈ (3 / 5, 1)`, choosing
`b = (1 - r) / (2 * r) ∈ (0, 1)` yields `1 < b * r + (1 - b ^ 2) * r ^ 2 / (1 - r)`. -/
theorem exists_mem_Ioo_zero_sub_majorant_gt_one {r : ℝ} (hr : r ∈ Set.Ioo (3 / 5) 1) :
    ∃ b ∈ Set.Ioo 0 1, 1 < b * r + (1 - b ^ 2) * r ^ 2 / (1 - r) := by
  have hr_pos : 0 < r := by linarith [hr.1]
  have h1r : 0 < 1 - r := sub_pos.2 hr.2
  let b := (1 - r) / (2 * r)
  have hb_pos : 0 < b := div_pos h1r (by positivity)
  have hb_lt : b < 1 := (div_lt_one (by positivity)).2 (by linarith [hr.1])
  refine ⟨b, ⟨hb_pos, hb_lt⟩, ?_⟩
  have h2br : 2 * b * r - (1 - r) = 0 := by
    dsimp only [b]
    field_simp [hr_pos.ne']
    ring
  have hEq :
      b * r + (1 - b ^ 2) * r ^ 2 / (1 - r) - 1 =
        ((5 * r - 3) * (r + 1) - (2 * b * r - (1 - r)) ^ 2) / (4 * (1 - r)) := by
    field_simp [h1r.ne']
    ring
  rw [← sub_pos, hEq, h2br]
  refine div_pos ?_ (by positivity)
  nlinarith [hr.1]

end Papers.arxiv_2303_08855
