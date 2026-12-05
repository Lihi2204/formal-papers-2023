module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javad A. Asadzade, Jasarat J. Gasimov, and
Nazim I. Mahmudov, "Delayed Gronwall inequality with weakly singular kernel",
arXiv:2306.11131 (v1), https://arxiv.org/abs/2306.11131. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Measure
import Papers.arxiv_2306_11131.SingularGronwall

/-!
# Delayed Weakly Singular $L^q$-Weighted Grönwall Inequality

This module formalizes the delayed weakly singular Grönwall inequality from Javad A. Asadzade,
Jasarat J. Gasimov, and Nazim I. Mahmudov, *Delayed Gronwall inequality with weakly singular
kernel* (`arXiv:2306.11131v1`), formalized under standard Lean axioms.

## Main declarations

* `delayedGronwallTerm`: the multi-step delayed singular forcing functional
  $$\vartheta_n(t) = \vartheta(t)
    + K \sum_{k=1}^n \int_0^{t - kh} \frac{L(s)\vartheta(s)}{(t - kh - s)^{1 - \nu}}\,ds
    + K \sum_{k=0}^{n-1} \int_h^{t - kh} \frac{L(s)\vartheta(s - h)}{(t - kh - s)^{1 - \nu}}\,ds$$
  together with its unfolding and structural API (`delayedGronwallTerm_def`,
  `delayedGronwallTerm_zero`, `delayedGronwallTerm_of_nonpos`, `delayedGronwallTerm_nonneg`).
* `exists_uniform_delayed_singular_gronwall`: uniform-constant delayed weakly singular Grönwall
  inequality producing $K > 0$ depending **only** on $(T, \nu, h, q, n, L)$ whenever
  $T \le (n + 1) h$, uniformly across all nonnegative $\vartheta, \xi \in L^{q/(q - 1)}(0, T)$ with
  $\xi = 0$ on $(-\infty, 0)$.
* `delayed_singular_gronwall_of_le` and `delayed_singular_gronwall`: delayed weakly singular
  Grönwall inequalities for $\vartheta, \xi \in L^{q/(q - 1)}[-h, T)$, stated both for an arbitrary
  step bound $n$ satisfying $T \le (n + 1) h$ and parameter-free with the canonical step index
  $n = \lfloor T / h \rfloor_+$ (which satisfies $T < (n + 1) h$ whenever $0 \le T$ and $0 < h$,
  and $T \le (n + 1) h$ unconditionally for $0 < h$).
* `delayed_singular_gronwall_witness`: concrete multi-step non-vacuity witness on $T = 2$,
  $h = 1$, $\nu = 1 / 2$, $q = 3$ (spanning two full delay steps $T = 2 h$) verifying joint
  satisfiability of all hypotheses and exhibiting the resulting explicit bound.

## Source correspondence

* Section 3, Eq. `(3.3)` (`main.tex:176-178`):
  `delayedGronwallTerm`.
* Section 3, Theorem 3.1 (`\label{t12}`, `main.tex:163-179`):
  `exists_uniform_delayed_singular_gronwall`, `delayed_singular_gronwall_of_le`,
  `delayed_singular_gronwall`, and `delayed_singular_gronwall_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_11131

open MeasureTheory

open Filter Set Topology
open scoped BigOperators ENNReal

/-! ### Section 1: Multi-step delayed forcing functional `delayedGronwallTerm` -/

section DelayedGronwallTerm

/-- The $n$-step delayed weakly singular Grönwall forcing functional:
$$\vartheta_n(t) = \vartheta(t)
  + K \sum_{k=1}^n \int_0^{t - kh} \frac{L(s)\vartheta(s)}{(t - kh - s)^{1 - \nu}}\,ds
  + K \sum_{k=0}^{n-1} \int_h^{t - kh} \frac{L(s)\vartheta(s - h)}{(t - kh - s)^{1 - \nu}}\,ds.$$
-/
noncomputable def delayedGronwallTerm (ν h K : ℝ) (L ϑ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ϑ t +
    K * (∑ k ∈ Finset.Icc 1 n,
      ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν)) +
    K * (∑ k ∈ Finset.range n,
      ∫ s in Set.Ioo h (t - (k : ℝ) * h), L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν))

theorem delayedGronwallTerm_def (ν h K : ℝ) (L ϑ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    delayedGronwallTerm ν h K L ϑ n t =
      ϑ t +
        K * (∑ k ∈ Finset.Icc 1 n,
          ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν)) +
        K * (∑ k ∈ Finset.range n,
          ∫ s in Set.Ioo h (t - (k : ℝ) * h),
            L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν)) := by
  rfl

@[simp, grind =]
theorem delayedGronwallTerm_zero (ν h K : ℝ) (L ϑ : ℝ → ℝ) (t : ℝ) :
    delayedGronwallTerm ν h K L ϑ 0 t = ϑ t := by
  simp [delayedGronwallTerm_def]

/-- When $0 \le h$ and $t \le 0$, every delayed integration domain in `delayedGronwallTerm` is
empty, so `delayedGronwallTerm ν h K L ϑ n t = ϑ t`. -/
theorem delayedGronwallTerm_of_nonpos {ν h K : ℝ} {L ϑ : ℝ → ℝ} {n : ℕ} {t : ℝ}
    (hh : 0 ≤ h) (ht : t ≤ 0) :
    delayedGronwallTerm ν h K L ϑ n t = ϑ t := by
  rw [delayedGronwallTerm_def]
  have hsum1 : (∑ k ∈ Finset.Icc 1 n,
      ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
    rw [Set.Ioo_eq_empty_of_le (by linarith), setIntegral_empty]
  have hsum2 : (∑ k ∈ Finset.range n,
      ∫ s in Set.Ioo h (t - (k : ℝ) * h),
        L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
    rw [Set.Ioo_eq_empty_of_le (by linarith), setIntegral_empty]
  rw [hsum1, hsum2, mul_zero, add_zero, add_zero]

/-- Nonnegativity of `delayedGronwallTerm ν h K L ϑ n t` for nonnegative scalar `K`, weight `L`,
and forcing `ϑ`. -/
theorem delayedGronwallTerm_nonneg {ν h K : ℝ} {L ϑ : ℝ → ℝ} {n : ℕ} {t : ℝ}
    (hK : 0 ≤ K) (hL : ∀ s, 0 ≤ L s) (hϑ : ∀ s, 0 ≤ ϑ s) :
    0 ≤ delayedGronwallTerm ν h K L ϑ n t := by
  rw [delayedGronwallTerm_def]
  refine add_nonneg (add_nonneg (hϑ t) (mul_nonneg hK ?_)) (mul_nonneg hK ?_)
  · refine Finset.sum_nonneg fun k _ ↦ setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    exact div_nonneg (mul_nonneg (hL s) (hϑ s))
      (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  · refine Finset.sum_nonneg fun k _ ↦ setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    exact div_nonneg (mul_nonneg (hL s) (hϑ (s - h)))
      (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)

end DelayedGronwallTerm

/-! ### Section 2: Shifted indicator regularity and step-by-step delayed singular Grönwall -/

section DelayedSingularGronwall

/-- Translation-truncated copy `(Ioi h).indicator (fun s ↦ g (s - h))` preserves `MemLp` on
`(0, T)` for any delay `h > 0`. -/
private lemma memLp_indicator_Ioi_shift {T h : ℝ} {p : ℝ≥0∞} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict (Set.Ioo 0 T))) :
    MemLp ((Set.Ioi h).indicator (fun s ↦ g (s - h))) p (volume.restrict (Set.Ioo 0 T)) := by
  rcases le_or_gt T h with hTh | hTh
  · refine (memLp_congr_ae ?_).mpr MemLp.zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnot : s ∉ Set.Ioi h := fun hsh ↦ not_lt_of_ge hTh (lt_trans hsh hs.2)
    simp [Set.indicator_of_notMem hnot]
  · have hsub_Ioo : Set.Ioo 0 (T - h) ⊆ Set.Ioo 0 T :=
      Set.Ioo_subset_Ioo_right (by linarith)
    have hg_sub : MemLp g p (volume.restrict (Set.Ioo 0 (T - h))) :=
      hg.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl)
    have hg_ind : MemLp ((Set.Ioo 0 (T - h)).indicator g) p volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hg_sub
    have hshift : MemLp (fun s ↦ (Set.Ioo 0 (T - h)).indicator g (s - h)) p volume :=
      hg_ind.comp_measurePreserving (measurePreserving_sub_right volume h)
    refine (memLp_congr_ae ?_).mpr (hshift.mono_measure Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hsh : h < s
    · have hs_mem : s - h ∈ Set.Ioo 0 (T - h) := ⟨sub_pos.mpr hsh, sub_lt_sub_right hs.2 h⟩
      simp [Set.mem_Ioi.mpr hsh, hs_mem]
    · have hs_nmem : s - h ∉ Set.Ioo 0 (T - h) := fun hm ↦ hsh (sub_pos.mp hm.1)
      have hs_nIoi : s ∉ Set.Ioi h := hsh
      simp [hs_nIoi, hs_nmem]

/-- Rewriting the delayed integral over `(h, u)` as a standard singular Volterra integral over
`(0, u)` applied to `(Ioi h).indicator (fun s ↦ g (s - h))` when `0 ≤ h`. -/
private lemma setIntegral_Ioo_delay_eq_indicator {ν h u : ℝ} (hh : 0 ≤ h) (L g : ℝ → ℝ) :
    (∫ s in Set.Ioo h u, L s * g (s - h) / (u - s) ^ (1 - ν)) =
      ∫ s in Set.Ioo 0 u,
        L s * (Set.Ioi h).indicator (fun x ↦ g (x - h)) s / (u - s) ^ (1 - ν) := by
  rcases le_or_gt u h with huh | huh
  · rw [Set.Ioo_eq_empty_of_le huh, setIntegral_empty, eq_comm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hnot : s ∉ Set.Ioi h := fun hsh ↦ not_lt_of_ge huh (lt_trans hsh hs.2)
    simp [Set.indicator_of_notMem hnot]
  · have hsub : Set.Ioo h u ⊆ Set.Ioo 0 u := Set.Ioo_subset_Ioo_left hh
    have hzero_sdiff : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 u \ Set.Ioo h u →
        L s * (Set.Ioi h).indicator (fun x ↦ g (x - h)) s / (u - s) ^ (1 - ν) = 0 := by
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hsh : ¬ h < s := fun hlt ↦ hs.2 ⟨hlt, hs.1.2⟩
      have hnot : s ∉ Set.Ioi h := hsh
      simp [Set.indicator_of_notMem hnot]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      hzero_sdiff]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hmem : s ∈ Set.Ioi h := hs.1
    simp [Set.indicator_of_mem hmem]

/-- Similarly in `ℝ≥0∞`: for `t ∈ [0, T]` and `Y` vanishing outside `(0, T)` (and equal to
`ofReal ∘ ξ` on `(0, T)` where `ξ = 0` on `(-∞, 0)`), the delayed Bochner integral of `ξ (s - h)`
over `(0, t)` agrees with `ennrealSingularWeightOp` applied to `s ↦ Y (s - h)` whenever the
integrand is integrable. -/
private lemma ofReal_setIntegral_delay_eq_ennrealSingularWeightOp {T ν h t : ℝ}
    (hh : 0 < h) (ht : t ∈ Set.Icc 0 T) {L ξ : ℝ → ℝ}
    (hL_nn : ∀ s, 0 ≤ L s) (hξ_nn : ∀ s, 0 ≤ ξ s) (hξ_neg : ∀ s < 0, ξ s = 0)
    (hint : IntegrableOn (fun s ↦ L s * (Set.Ioi h).indicator (fun x ↦ ξ (x - h)) s /
      (t - s) ^ (1 - ν)) (Set.Ioo 0 t) volume) :
    ENNReal.ofReal (∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) =
      ennrealSingularWeightOp ν ((Set.Ioo 0 T).indicator L)
        (fun s ↦ (Set.Ioo 0 T).indicator (fun u ↦ ENNReal.ofReal (ξ u)) (s - h)) t := by
  have hξ_h_nn : ∀ s, 0 ≤ (Set.Ioi h).indicator (fun x ↦ ξ (x - h)) s :=
    fun s ↦ Set.indicator_nonneg (fun x _ ↦ hξ_nn (x - h)) s
  have hae_eq : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t),
      L s * ξ (s - h) / (t - s) ^ (1 - ν) =
        L s * (Set.Ioi h).indicator (fun x ↦ ξ (x - h)) s / (t - s) ^ (1 - ν) := by
    have hnot_h : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t), s ≠ h :=
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton h))
    filter_upwards [hnot_h] with s hsh
    rcases lt_trichotomy s h with hlt | rfl | hgt
    · have hnot : s ∉ Set.Ioi h := not_lt.mpr hlt.le
      rw [hξ_neg (s - h) (sub_neg.mpr hlt)]
      simp [Set.indicator_of_notMem hnot]
    · exact False.elim (hsh rfl)
    · have hmem : s ∈ Set.Ioi h := hgt
      simp [Set.indicator_of_mem hmem]
  rw [integral_congr_ae hae_eq,
    ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn hξ_h_nn hint,
    ← ennrealSingularWeightOp_indicator_Ioo_left ht.2]
  rw [ennrealSingularWeightOp_def, ennrealSingularWeightOp_def]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  congr 1
  by_cases hsh : h < s
  · have hmem1 : s ∈ Set.Ioi h := hsh
    have hmem2 : s - h ∈ Set.Ioo 0 T := ⟨sub_pos.mpr hsh, by linarith [hs.2, ht.2, hh]⟩
    simp [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
  · have hnot1 : s ∉ Set.Ioi h := hsh
    have hnot2 : s - h ∉ Set.Ioo 0 T := fun hm ↦ hsh (sub_pos.mp hm.1)
    simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]

/-- Shifted-argument regularity for the weakly singular Volterra integral: for any shift `a ≥ 0`,
if `g ≥ 0` belongs to `L^{q/(q-1)}(0, T)`, then `t ↦ ∫ s in Ioo 0 (t - a), L s * g s /
(t - a - s) ^ (1 - ν)` is integrable on `(0, t - a)` for almost every `t ∈ [0, T]` and belongs to
`L^{q/(q-1)}(0, T)`. -/
private lemma integrableOn_and_memLp_singularWeight_shift {T ν q a : ℝ}
    (hT : 0 < T) (hν : ν ∈ Set.Ioo 0 1) (hq : 1 / ν < q) (ha : 0 ≤ a) {L g : ℝ → ℝ}
    (hL_nn : ∀ s, 0 ≤ L s) (hg_nn : ∀ s, 0 ≤ g s)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T))) :
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      IntegrableOn (fun s ↦ L s * g s / (t - a - s) ^ (1 - ν)) (Set.Ioo 0 (t - a)) volume) ∧
    MemLp (fun t ↦ ∫ s in Set.Ioo 0 (t - a), L s * g s / (t - a - s) ^ (1 - ν))
      (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨_, hae_int, hJ_mem⟩ := integrableOn_and_memLp_singularWeight hT hν hq hL_nn hg_nn hL hg
  have hae_shift : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      IntegrableOn (fun s ↦ L s * g s / (t - a - s) ^ (1 - ν)) (Set.Ioo 0 (t - a)) volume := by
    have hfull : ∀ᵐ u ∂volume, u ∈ Set.Icc 0 T →
        IntegrableOn (fun s ↦ L s * g s / (u - s) ^ (1 - ν)) (Set.Ioo 0 u) volume :=
      (ae_restrict_iff' measurableSet_Icc).mp hae_int
    have htrans : ∀ᵐ t ∂volume, t - a ∈ Set.Icc 0 T →
        IntegrableOn (fun s ↦ L s * g s / (t - a - s) ^ (1 - ν)) (Set.Ioo 0 (t - a)) volume :=
      (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hfull
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_mono Measure.restrict_le_self htrans] with t ht hta
    rcases le_or_gt (t - a) 0 with hle | hgt
    · rw [Set.Ioo_eq_empty_of_le hle]
      exact integrableOn_empty
    · exact hta ⟨hgt.le, by linarith [ht.2]⟩
  refine ⟨hae_shift, ?_⟩
  let J : ℝ → ℝ := fun u ↦ ∫ s in Set.Ioo 0 u, L s * g s / (u - s) ^ (1 - ν)
  have hJ_ind : MemLp ((Set.Ioo 0 T).indicator J) (ENNReal.ofReal (q / (q - 1))) volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hJ_mem
  have hJ_shift : MemLp (fun t ↦ (Set.Ioo 0 T).indicator J (t - a))
      (ENNReal.ofReal (q / (q - 1))) volume :=
    hJ_ind.comp_measurePreserving (measurePreserving_sub_right volume a)
  refine (memLp_congr_ae ?_).mpr (hJ_shift.mono_measure Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rcases le_or_gt (t - a) 0 with hle | hgt
  · have hnot : t - a ∉ Set.Ioo 0 T := fun hm ↦ not_lt_of_ge hle hm.1
    rw [Set.indicator_of_notMem hnot, Set.Ioo_eq_empty_of_le hle, setIntegral_empty]
  · have hmem : t - a ∈ Set.Ioo 0 T := ⟨hgt, by linarith [ht.2]⟩
    exact (Set.indicator_of_mem hmem J).symm

/-- Expressing `ENNReal.ofReal (delayedGronwallTerm ν h M L ϑ m t + M * ∫_0^t ...)` as
`Θ t + ofReal M * ∑_{k=0}^m J_ν Θ (t - k * h) + ofReal M * ∑_{k=0}^{m-1} J_ν Θ_h (t - k * h)`
at any `t ∈ [0, T]` where all shifted integrals are integrable. -/
private lemma ofReal_delayedGronwallTerm_add_eq {T ν h M t : ℝ} {m : ℕ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (ht : t ∈ Set.Ioo 0 T) {L ϑ : ℝ → ℝ}
    (hL_nn : ∀ s, 0 ≤ L s) (hϑ_nn : ∀ s, 0 ≤ ϑ s)
    (hint_ϑ : ∀ k ∈ Finset.range (m + 1),
      IntegrableOn (fun s ↦ L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν))
        (Set.Ioo 0 (t - (k : ℝ) * h)) volume)
    (hint_ϑh : ∀ k ∈ Finset.range m,
      IntegrableOn (fun s ↦ L s * (Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) s /
        (t - (k : ℝ) * h - s) ^ (1 - ν)) (Set.Ioo 0 (t - (k : ℝ) * h)) volume) :
    ENNReal.ofReal (delayedGronwallTerm ν h M L ϑ m t +
        M * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν)) =
      (Set.Ioo 0 T).indicator (fun u ↦ ENNReal.ofReal (ϑ u)) t +
        ENNReal.ofReal M *
          (∑ k ∈ Finset.range (m + 1), ennrealSingularWeightOp ν ((Set.Ioo 0 T).indicator L)
            ((Set.Ioo 0 T).indicator fun u ↦ ENNReal.ofReal (ϑ u)) (t - (k : ℝ) * h)) +
        ENNReal.ofReal M *
          (∑ k ∈ Finset.range m, ennrealSingularWeightOp ν ((Set.Ioo 0 T).indicator L)
            ((Set.Ioo 0 T).indicator fun u ↦
              ENNReal.ofReal ((Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) u))
            (t - (k : ℝ) * h)) := by
  let L₀ := (Set.Ioo 0 T).indicator L
  let Θ := (Set.Ioo 0 T).indicator fun u ↦ ENNReal.ofReal (ϑ u)
  let Θ_h := (Set.Ioo 0 T).indicator fun u ↦
    ENNReal.ofReal ((Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) u)
  let Jϑ : ℕ → ℝ := fun k ↦
    ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν)
  let Jϑ_h : ℕ → ℝ := fun k ↦
    ∫ s in Set.Ioo h (t - (k : ℝ) * h), L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν)
  have hJϑ_nn : ∀ k, 0 ≤ Jϑ k := fun k ↦
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (mul_nonneg (hL_nn s) (hϑ_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hJϑ_h_nn : ∀ k, 0 ≤ Jϑ_h k := fun k ↦
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (mul_nonneg (hL_nn s) (hϑ_nn (s - h))) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hIcc_eq : Finset.Icc 1 m = (Finset.range (m + 1)).erase 0 := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have hsum_combine : Jϑ 0 + ∑ k ∈ Finset.Icc 1 m, Jϑ k = ∑ k ∈ Finset.range (m + 1), Jϑ k := by
    rw [hIcc_eq, Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ m))]
  have hJ0 : (∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν)) = Jϑ 0 := by
    simp [Jϑ]
  have hreal_rearrange : delayedGronwallTerm ν h M L ϑ m t +
      M * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) =
      ϑ t + M * (∑ k ∈ Finset.range (m + 1), Jϑ k) + M * (∑ k ∈ Finset.range m, Jϑ_h k) := by
    rw [delayedGronwallTerm_def, hJ0]
    change ϑ t + M * (∑ k ∈ Finset.Icc 1 m, Jϑ k) + M * (∑ k ∈ Finset.range m, Jϑ_h k) +
        M * Jϑ 0 = _
    rw [← hsum_combine]
    ring
  have hS1_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1), Jϑ k := Finset.sum_nonneg fun k _ ↦ hJϑ_nn k
  have hS2_nn : 0 ≤ ∑ k ∈ Finset.range m, Jϑ_h k := Finset.sum_nonneg fun k _ ↦ hJϑ_h_nn k
  rw [hreal_rearrange,
    ENNReal.ofReal_add (add_nonneg (hϑ_nn t) (mul_nonneg hM hS1_nn)) (mul_nonneg hM hS2_nn),
    ENNReal.ofReal_add (hϑ_nn t) (mul_nonneg hM hS1_nn),
    ENNReal.ofReal_mul hM, ENNReal.ofReal_mul hM,
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hJϑ_nn k),
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hJϑ_h_nn k)]
  have hΘt : ENNReal.ofReal (ϑ t) = Θ t :=
    (Set.indicator_of_mem ht (fun u ↦ ENNReal.ofReal (ϑ u))).symm
  rw [hΘt]
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
    have htk_le : t - (k : ℝ) * h ≤ T := by linarith [ht.2]
    rw [ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn hϑ_nn (hint_ϑ k hk),
      ← ennrealSingularWeightOp_indicator_Ioo_left htk_le,
      ← ennrealSingularWeightOp_indicator_Ioo_right htk_le]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
    have htk_le : t - (k : ℝ) * h ≤ T := by linarith [ht.2]
    have hϑh_nn : ∀ s, 0 ≤ (Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) s :=
      fun s ↦ Set.indicator_nonneg (fun x _ ↦ hϑ_nn (x - h)) s
    rw [show Jϑ_h k = ∫ s in Set.Ioo 0 (t - (k : ℝ) * h),
        L s * (Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) s / (t - (k : ℝ) * h - s) ^ (1 - ν) from
        setIntegral_Ioo_delay_eq_indicator hh L ϑ,
      ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn hϑh_nn (hint_ϑh k hk),
      ← ennrealSingularWeightOp_indicator_Ioo_left htk_le,
      ← ennrealSingularWeightOp_indicator_Ioo_right htk_le]

/-- Expressing `ENNReal.ofReal (delayedGronwallTerm ν h M L ϑ n t)` at any `t ∈ (0, T)` where
all shifted integrals are integrable. -/
private lemma ofReal_delayedGronwallTerm_eq {T ν h M t : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (ht : t ∈ Set.Ioo 0 T) {L ϑ : ℝ → ℝ}
    (hL_nn : ∀ s, 0 ≤ L s) (hϑ_nn : ∀ s, 0 ≤ ϑ s)
    (hint_ϑ : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn (fun s ↦ L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν))
        (Set.Ioo 0 (t - (k : ℝ) * h)) volume)
    (hint_ϑh : ∀ k ∈ Finset.range n,
      IntegrableOn (fun s ↦ L s * (Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) s /
        (t - (k : ℝ) * h - s) ^ (1 - ν)) (Set.Ioo 0 (t - (k : ℝ) * h)) volume) :
    ENNReal.ofReal (delayedGronwallTerm ν h M L ϑ n t) =
      (Set.Ioo 0 T).indicator (fun u ↦ ENNReal.ofReal (ϑ u)) t +
        ENNReal.ofReal M *
          (∑ k ∈ Finset.Icc 1 n, ennrealSingularWeightOp ν ((Set.Ioo 0 T).indicator L)
            ((Set.Ioo 0 T).indicator fun u ↦ ENNReal.ofReal (ϑ u)) (t - (k : ℝ) * h)) +
        ENNReal.ofReal M *
          (∑ k ∈ Finset.range n, ennrealSingularWeightOp ν ((Set.Ioo 0 T).indicator L)
            ((Set.Ioo 0 T).indicator fun u ↦
              ENNReal.ofReal ((Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) u))
            (t - (k : ℝ) * h)) := by
  let L₀ := (Set.Ioo 0 T).indicator L
  let Θ := (Set.Ioo 0 T).indicator fun u ↦ ENNReal.ofReal (ϑ u)
  let Θ_h := (Set.Ioo 0 T).indicator fun u ↦
    ENNReal.ofReal ((Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) u)
  let Jϑ : ℕ → ℝ := fun k ↦
    ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν)
  let Jϑ_h : ℕ → ℝ := fun k ↦
    ∫ s in Set.Ioo h (t - (k : ℝ) * h), L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν)
  have hJϑ_nn : ∀ k, 0 ≤ Jϑ k := fun k ↦
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (mul_nonneg (hL_nn s) (hϑ_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hJϑ_h_nn : ∀ k, 0 ≤ Jϑ_h k := fun k ↦
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (mul_nonneg (hL_nn s) (hϑ_nn (s - h))) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hS1_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, Jϑ k := Finset.sum_nonneg fun k _ ↦ hJϑ_nn k
  have hS2_nn : 0 ≤ ∑ k ∈ Finset.range n, Jϑ_h k := Finset.sum_nonneg fun k _ ↦ hJϑ_h_nn k
  rw [delayedGronwallTerm_def]
  change ENNReal.ofReal (ϑ t + M * (∑ k ∈ Finset.Icc 1 n, Jϑ k) +
      M * (∑ k ∈ Finset.range n, Jϑ_h k)) = _
  rw [ENNReal.ofReal_add (add_nonneg (hϑ_nn t) (mul_nonneg hM hS1_nn)) (mul_nonneg hM hS2_nn),
    ENNReal.ofReal_add (hϑ_nn t) (mul_nonneg hM hS1_nn),
    ENNReal.ofReal_mul hM, ENNReal.ofReal_mul hM,
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hJϑ_nn k),
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hJϑ_h_nn k),
    show ENNReal.ofReal (ϑ t) = Θ t from
      (Set.indicator_of_mem ht (fun u ↦ ENNReal.ofReal (ϑ u))).symm]
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_range : k ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have htk_le : t - (k : ℝ) * h ≤ T := by
      linarith [ht.2, mul_nonneg (Nat.cast_nonneg k) hh]
    rw [ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn hϑ_nn (hint_ϑ k hk_range),
      ← ennrealSingularWeightOp_indicator_Ioo_left htk_le,
      ← ennrealSingularWeightOp_indicator_Ioo_right htk_le]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have htk_le : t - (k : ℝ) * h ≤ T := by
      linarith [ht.2, mul_nonneg (Nat.cast_nonneg k) hh]
    have hϑh_nn : ∀ s, 0 ≤ (Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) s :=
      fun s ↦ Set.indicator_nonneg (fun x _ ↦ hϑ_nn (x - h)) s
    rw [show Jϑ_h k = ∫ s in Set.Ioo 0 (t - (k : ℝ) * h),
        L s * (Set.Ioi h).indicator (fun x ↦ ϑ (x - h)) s / (t - (k : ℝ) * h - s) ^ (1 - ν) from
        setIntegral_Ioo_delay_eq_indicator hh L ϑ,
      ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn hϑh_nn (hint_ϑh k hk),
      ← ennrealSingularWeightOp_indicator_Ioo_left htk_le,
      ← ennrealSingularWeightOp_indicator_Ioo_right htk_le]

/-- Single inductive step advancing the uniform delayed singular Grönwall bound from
`[0, min T ((m + 1) * h)]` to `[0, min T ((m + 2) * h)]`. -/
private lemma delayed_singular_gronwall_step {T ν h q C M : ℝ} {m : ℕ}
    (hT : 0 < T) (hν : ν ∈ Set.Ioo 0 1) (hh : 0 < h) (hq : 1 / ν < q)
    (hC_pos : 0 < C) (hM_pos : 0 < M) {L : ℝ → ℝ}
    (hL_nn : ∀ t, 0 ≤ L t)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hcomp : ∀ (a : ℝ), 0 ≤ a → ∀ (f : ℝ → ℝ≥0∞), AEMeasurable f volume → ∀ t ∈ Set.Icc 0 T,
      ennrealSingularWeightOp ν ((Set.Ioo 0 T).indicator L)
        (fun s ↦ ennrealSingularWeightOp ν ((Set.Ioo 0 T).indicator L) f (s - a)) t ≤
        ENNReal.ofReal C * ennrealSingularWeightOp ν ((Set.Ioo 0 T).indicator L) f (t - a))
    (hIH : ∀ {ϑ ξ : ℝ → ℝ},
      (∀ t, 0 ≤ ϑ t) → (∀ t, 0 ≤ ξ t) → (∀ t < 0, ξ t = 0) →
      MemLp ϑ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) →
      MemLp ξ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ξ t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν)) +
          ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 (min T (((m + 1 : ℕ) : ℝ) * h))),
        ξ t ≤ delayedGronwallTerm ν h M L ϑ m t +
          M * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν)) :
    ∃ K' > 0, ∀ {ϑ ξ : ℝ → ℝ},
      (∀ t, 0 ≤ ϑ t) → (∀ t, 0 ≤ ξ t) → (∀ t < 0, ξ t = 0) →
      MemLp ϑ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) →
      MemLp ξ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ξ t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν)) +
          ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 (min T (((m + 1 + 1 : ℕ) : ℝ) * h))),
        ξ t ≤ delayedGronwallTerm ν h K' L ϑ (m + 1) t +
          K' * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) := by
  let L₀ : ℝ → ℝ := (Set.Ioo 0 T).indicator L
  have hL₀_meas : AEMeasurable L₀ volume :=
    (aemeasurable_indicator_iff measurableSet_Ioo).mpr hL.aestronglyMeasurable.aemeasurable
  let T₁ : ℝ := min T (((m + 1 + 1 : ℕ) : ℝ) * h)
  have hT₁_le : T₁ ≤ T := min_le_left _ _
  have hL_T₁ : MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T₁)) :=
    hL.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT₁_le) le_rfl)
  obtain ⟨G, hG_pos, hgron₁⟩ :=
    exists_uniform_weakly_singular_lq_gronwall hν hq hL_nn hL_T₁
  let B : ℝ := max 1 (M * C)
  have hB_ge_one : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge_one
  have hMC_le_B : M * C ≤ B := le_max_right _ _
  let K' : ℝ := B * (1 + G * C) + G
  have hK'_pos : 0 < K' := by positivity
  refine ⟨K', hK'_pos, fun {ϑ ξ} hϑ_nn hξ_nn hξ_neg hϑ hξ hineq ↦ ?_⟩
  let ϑ_h : ℝ → ℝ := (Set.Ioi h).indicator (fun x ↦ ϑ (x - h))
  have hϑ_h_nn : ∀ s, 0 ≤ ϑ_h s := fun s ↦ Set.indicator_nonneg (fun x _ ↦ hϑ_nn (x - h)) s
  have hϑ_h_mem : MemLp ϑ_h (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) :=
    memLp_indicator_Ioi_shift hh hϑ
  let ξ_h : ℝ → ℝ := (Set.Ioi h).indicator (fun x ↦ ξ (x - h))
  have hξ_h_nn : ∀ s, 0 ≤ ξ_h s := fun s ↦ Set.indicator_nonneg (fun x _ ↦ hξ_nn (x - h)) s
  have hξ_h_mem : MemLp ξ_h (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) :=
    memLp_indicator_Ioi_shift hh hξ
  have hreg_ϑ : ∀ k : ℕ,
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        IntegrableOn (fun s ↦ L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν))
          (Set.Ioo 0 (t - (k : ℝ) * h)) volume) ∧
      MemLp (fun t ↦ ∫ s in Set.Ioo 0 (t - (k : ℝ) * h),
          L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν))
        (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) :=
    fun k ↦ integrableOn_and_memLp_singularWeight_shift hT hν hq
      (mul_nonneg (Nat.cast_nonneg k) hh.le) hL_nn hϑ_nn hL hϑ
  have hreg_ϑh : ∀ k : ℕ,
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        IntegrableOn (fun s ↦ L s * ϑ_h s / (t - (k : ℝ) * h - s) ^ (1 - ν))
          (Set.Ioo 0 (t - (k : ℝ) * h)) volume) ∧
      MemLp (fun t ↦ ∫ s in Set.Ioo 0 (t - (k : ℝ) * h),
          L s * ϑ_h s / (t - (k : ℝ) * h - s) ^ (1 - ν))
        (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) :=
    fun k ↦ integrableOn_and_memLp_singularWeight_shift hT hν hq
      (mul_nonneg (Nat.cast_nonneg k) hh.le) hL_nn hϑ_h_nn hL hϑ_h_mem
  obtain ⟨_, hae_ξh_sing, _⟩ :=
    integrableOn_and_memLp_singularWeight hT hν hq hL_nn hξ_h_nn hL hξ_h_mem
  let a : ℝ → ℝ := fun t ↦ delayedGronwallTerm ν h B L ϑ (m + 1) t
  have ha_nn : ∀ t, 0 ≤ a t := fun _ ↦ delayedGronwallTerm_nonneg hB_pos.le hL_nn hϑ_nn
  have ha_mem_T : MemLp a (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) := by
    have hsum1_mem : MemLp (fun t ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
        ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν))
        (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) :=
      memLp_finsetSum _ fun k _ ↦ (hreg_ϑ k).2
    have hsum2_mem : MemLp (fun t ↦ ∑ k ∈ Finset.range (m + 1),
        ∫ s in Set.Ioo h (t - (k : ℝ) * h), L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν))
        (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) := by
      refine memLp_finsetSum _ fun k _ ↦ ?_
      have hcongr : (fun t ↦ ∫ s in Set.Ioo h (t - (k : ℝ) * h),
          L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν)) =
          fun t ↦ ∫ s in Set.Ioo 0 (t - (k : ℝ) * h),
            L s * ϑ_h s / (t - (k : ℝ) * h - s) ^ (1 - ν) := by
        ext t; exact setIntegral_Ioo_delay_eq_indicator hh.le L ϑ
      rw [hcongr]; exact (hreg_ϑh k).2
    have ha_eq : a = fun t ↦ ϑ t +
        B * (∑ k ∈ Finset.Icc 1 (m + 1),
          ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν)) +
        B * (∑ k ∈ Finset.range (m + 1),
          ∫ s in Set.Ioo h (t - (k : ℝ) * h),
            L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν)) := by
      ext t; exact delayedGronwallTerm_def ν h B L ϑ (m + 1) t
    rw [ha_eq]
    exact (hϑ.add (hsum1_mem.const_mul B)).add (hsum2_mem.const_mul B)
  obtain ⟨_, hae_a_sing, _⟩ :=
    integrableOn_and_memLp_singularWeight hT hν hq hL_nn ha_nn hL ha_mem_T
  let Θ : ℝ → ℝ≥0∞ := (Set.Ioo 0 T).indicator fun u ↦ ENNReal.ofReal (ϑ u)
  let Θ_h : ℝ → ℝ≥0∞ := (Set.Ioo 0 T).indicator fun u ↦ ENNReal.ofReal (ϑ_h u)
  let Y : ℝ → ℝ≥0∞ := (Set.Ioo 0 T).indicator fun u ↦ ENNReal.ofReal (ξ u)
  have hΘ_meas : AEMeasurable Θ volume :=
    (aemeasurable_indicator_iff measurableSet_Ioo).mpr
      hϑ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hΘ_h_meas : AEMeasurable Θ_h volume :=
    (aemeasurable_indicator_iff measurableSet_Ioo).mpr
      hϑ_h_mem.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmeas_JΘ : ∀ k : ℕ, AEMeasurable
      (fun s ↦ ennrealSingularWeightOp ν L₀ Θ (s - (k : ℝ) * h)) volume :=
    fun k ↦ (aemeasurable_ennrealSingularWeightOp hL₀_meas hΘ_meas).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume ((k : ℝ) * h)).quasiMeasurePreserving
  have hmeas_JΘh : ∀ k : ℕ, AEMeasurable
      (fun s ↦ ennrealSingularWeightOp ν L₀ Θ_h (s - (k : ℝ) * h)) volume :=
    fun k ↦ (aemeasurable_ennrealSingularWeightOp hL₀_meas hΘ_h_meas).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume ((k : ℝ) * h)).quasiMeasurePreserving
  let T_m : ℝ := min T (((m + 1 : ℕ) : ℝ) * h)
  have hIH_shifted : ∀ᵐ s ∂volume, s - h ∈ Set.Ioo 0 T_m →
      Y (s - h) ≤ Θ (s - h) +
        ENNReal.ofReal M *
          (∑ k ∈ Finset.range (m + 1), ennrealSingularWeightOp ν L₀ Θ (s - h - (k : ℝ) * h)) +
        ENNReal.ofReal M *
          (∑ k ∈ Finset.range m, ennrealSingularWeightOp ν L₀ Θ_h (s - h - (k : ℝ) * h)) := by
    have hIH_Icc := hIH hϑ_nn hξ_nn hξ_neg hϑ hξ hineq
    have hae_all_ϑ := (eventually_all_finset (Finset.range (m + 1))).mpr fun k _ ↦ (hreg_ϑ k).1
    have hae_all_ϑh := (eventually_all_finset (Finset.range m)).mpr fun k _ ↦ (hreg_ϑh k).1
    have hTm_le : T_m ≤ T := min_le_left _ _
    have hcomb : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 T_m),
        Y u ≤ Θ u +
          ENNReal.ofReal M *
            (∑ k ∈ Finset.range (m + 1), ennrealSingularWeightOp ν L₀ Θ (u - (k : ℝ) * h)) +
          ENNReal.ofReal M *
            (∑ k ∈ Finset.range m, ennrealSingularWeightOp ν L₀ Θ_h (u - (k : ℝ) * h)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hIH_Icc,
        ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hTm_le |>.trans
          Set.Ioo_subset_Icc_self) le_rfl) hae_all_ϑ,
        ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hTm_le |>.trans
          Set.Ioo_subset_Icc_self) le_rfl) hae_all_ϑh]
        with u hu hu_le hint1 hint2
      have huT : u ∈ Set.Ioo 0 T := ⟨hu.1, hu.2.trans_le hTm_le⟩
      have hYu : Y u = ENNReal.ofReal (ξ u) := Set.indicator_of_mem huT _
      rw [hYu, ← ofReal_delayedGronwallTerm_add_eq hh.le hM_pos.le huT hL_nn hϑ_nn hint1 hint2]
      exact ENNReal.ofReal_le_ofReal hu_le
    exact (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioo).mp hcomb)
  have hdelay_op_bound : ∀ t ∈ Set.Ioo 0 T₁,
      ennrealSingularWeightOp ν L₀ (fun s ↦ Y (s - h)) t ≤
        ENNReal.ofReal B *
          (∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) +
        ENNReal.ofReal B *
          (∑ k ∈ Finset.range (m + 1), ennrealSingularWeightOp ν L₀ Θ_h (t - (k : ℝ) * h)) := by
    intro t ht
    have htT : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le.trans hT₁_le⟩
    let RHS_s : ℝ → ℝ≥0∞ := fun s ↦ Θ_h s +
      ENNReal.ofReal M *
        (∑ k ∈ Finset.range (m + 1),
          ennrealSingularWeightOp ν L₀ Θ (s - ((k + 1 : ℕ) : ℝ) * h)) +
      ENNReal.ofReal M *
        (∑ k ∈ Finset.range m,
          ennrealSingularWeightOp ν L₀ Θ_h (s - ((k + 1 : ℕ) : ℝ) * h))
    have hae_s : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t), Y (s - h) ≤ RHS_s s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self hIH_shifted] with s hs hsh_imp
      by_cases hgt : h < s
      · have hsmem : s - h ∈ Set.Ioo 0 T_m := by
          refine ⟨sub_pos.mpr hgt, ?_⟩
          have ht1 : t < T := ht.2.trans_le (min_le_left _ _)
          have ht2 : t < ((m + 1 + 1 : ℕ) : ℝ) * h := ht.2.trans_le (min_le_right _ _)
          have hs_lt_t : s < t := hs.2
          refine lt_min (by linarith) ?_
          push_cast at ht2 ⊢
          linarith
        have hstep_s := hsh_imp hsmem
        have hΘ_eq : Θ (s - h) = Θ_h s := by
          have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le htT.2⟩
          have hsmT : s - h ∈ Set.Ioo 0 T := ⟨hsmem.1, hsmem.2.trans_le (min_le_left _ _)⟩
          have hsIoi : s ∈ Set.Ioi h := hgt
          simp [Θ, Θ_h, ϑ_h, Set.indicator_of_mem hsT, Set.indicator_of_mem hsmT,
            Set.indicator_of_mem hsIoi]
        have hsub_shift : ∀ k : ℕ, s - h - (k : ℝ) * h = s - ((k + 1 : ℕ) : ℝ) * h := by
          intro k; push_cast; ring
        simpa only [RHS_s, hΘ_eq, hsub_shift] using hstep_s
      · have hnot : s - h ∉ Set.Ioo 0 T := fun hm ↦ hgt (sub_pos.mp hm.1)
        simp [Y, Set.indicator_of_notMem hnot]
    have hmeas_sum1 : AEMeasurable (fun s ↦ ∑ k ∈ Finset.range (m + 1),
        ennrealSingularWeightOp ν L₀ Θ (s - ((k + 1 : ℕ) : ℝ) * h)) volume :=
      Finset.aemeasurable_fun_sum (Finset.range (m + 1)) fun k _ ↦ hmeas_JΘ (k + 1)
    have hmeas_left : AEMeasurable (fun s ↦ Θ_h s + ENNReal.ofReal M *
        ∑ k ∈ Finset.range (m + 1),
          ennrealSingularWeightOp ν L₀ Θ (s - ((k + 1 : ℕ) : ℝ) * h)) volume :=
      hΘ_h_meas.add (hmeas_sum1.const_mul _)
    have hop_expand : ennrealSingularWeightOp ν L₀ RHS_s t =
        ennrealSingularWeightOp ν L₀ Θ_h t +
          ENNReal.ofReal M * (∑ k ∈ Finset.range (m + 1),
            ennrealSingularWeightOp ν L₀
              (fun s ↦ ennrealSingularWeightOp ν L₀ Θ (s - ((k + 1 : ℕ) : ℝ) * h)) t) +
          ENNReal.ofReal M * (∑ k ∈ Finset.range m,
            ennrealSingularWeightOp ν L₀
              (fun s ↦ ennrealSingularWeightOp ν L₀ Θ_h (s - ((k + 1 : ℕ) : ℝ) * h)) t) := by
      dsimp only [RHS_s]
      rw [ennrealSingularWeightOp_add hL₀_meas.restrict hmeas_left.restrict,
        ennrealSingularWeightOp_add hL₀_meas.restrict hΘ_h_meas.restrict,
        ennrealSingularWeightOp_const_mul ENNReal.ofReal_ne_top,
        ennrealSingularWeightOp_const_mul ENNReal.ofReal_ne_top,
        ennrealSingularWeightOp_finset_sum _ _ hL₀_meas.restrict
          (fun k _ ↦ (hmeas_JΘ (k + 1)).restrict),
        ennrealSingularWeightOp_finset_sum _ _ hL₀_meas.restrict
          (fun k _ ↦ (hmeas_JΘh (k + 1)).restrict)]
    have hterm1_le : ENNReal.ofReal M * (∑ k ∈ Finset.range (m + 1),
        ennrealSingularWeightOp ν L₀
          (fun s ↦ ennrealSingularWeightOp ν L₀ Θ (s - ((k + 1 : ℕ) : ℝ) * h)) t) ≤
        ENNReal.ofReal B *
          (∑ k ∈ Finset.Icc 1 (m + 1),
            ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) := by
      have hcomp_sum : (∑ k ∈ Finset.range (m + 1),
          ennrealSingularWeightOp ν L₀
            (fun s ↦ ennrealSingularWeightOp ν L₀ Θ (s - ((k + 1 : ℕ) : ℝ) * h)) t) ≤
          ENNReal.ofReal C * (∑ k ∈ Finset.range (m + 1),
            ennrealSingularWeightOp ν L₀ Θ (t - ((k + 1 : ℕ) : ℝ) * h)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦
          hcomp (((k + 1 : ℕ) : ℝ) * h) (mul_nonneg (Nat.cast_nonneg _) hh.le) Θ hΘ_meas t htT
      have hreindex : (∑ k ∈ Finset.range (m + 1),
          ennrealSingularWeightOp ν L₀ Θ (t - ((k + 1 : ℕ) : ℝ) * h)) =
          ∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h) := by
        have hIcc : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 1 + 1) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        have h1 := (Finset.sum_Ico_eq_sum_range
          (fun k ↦ ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) 1 (m + 1 + 1)).symm
        rw [Nat.add_sub_cancel, ← hIcc] at h1
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h1
        rw [Nat.add_comm]
      calc
        ENNReal.ofReal M * _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C *
            ∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) := by
          rw [← hreindex]; exact mul_le_mul_right hcomp_sum _
        _ = ENNReal.ofReal (M * C) * _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM_pos.le]
        _ ≤ ENNReal.ofReal B * _ :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hMC_le_B) _
    have hterm2_le : ennrealSingularWeightOp ν L₀ Θ_h t +
        ENNReal.ofReal M * (∑ k ∈ Finset.range m,
          ennrealSingularWeightOp ν L₀
            (fun s ↦ ennrealSingularWeightOp ν L₀ Θ_h (s - ((k + 1 : ℕ) : ℝ) * h)) t) ≤
        ENNReal.ofReal B *
          (∑ k ∈ Finset.range (m + 1),
            ennrealSingularWeightOp ν L₀ Θ_h (t - (k : ℝ) * h)) := by
      have hcomp_sum : (∑ k ∈ Finset.range m,
          ennrealSingularWeightOp ν L₀
            (fun s ↦ ennrealSingularWeightOp ν L₀ Θ_h (s - ((k + 1 : ℕ) : ℝ) * h)) t) ≤
          ENNReal.ofReal C * (∑ k ∈ Finset.range m,
            ennrealSingularWeightOp ν L₀ Θ_h (t - ((k + 1 : ℕ) : ℝ) * h)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦
          hcomp (((k + 1 : ℕ) : ℝ) * h) (mul_nonneg (Nat.cast_nonneg _) hh.le)
            Θ_h hΘ_h_meas t htT
      have hsplit_range : (∑ k ∈ Finset.range (m + 1),
          ennrealSingularWeightOp ν L₀ Θ_h (t - (k : ℝ) * h)) =
          ennrealSingularWeightOp ν L₀ Θ_h t +
            ∑ k ∈ Finset.range m,
              ennrealSingularWeightOp ν L₀ Θ_h (t - ((k + 1 : ℕ) : ℝ) * h) := by
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, sub_zero, add_comm]
      rw [hsplit_range, mul_add]
      refine add_le_add ?_ ?_
      · calc
          ennrealSingularWeightOp ν L₀ Θ_h t = 1 * ennrealSingularWeightOp ν L₀ Θ_h t :=
            (one_mul _).symm
          _ ≤ ENNReal.ofReal B * ennrealSingularWeightOp ν L₀ Θ_h t :=
            mul_le_mul_left
              (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hB_ge_one) _
      · calc
          ENNReal.ofReal M * _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C * _) :=
            mul_le_mul_right hcomp_sum _
          _ = ENNReal.ofReal (M * C) * _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hM_pos.le]
          _ ≤ ENNReal.ofReal B * _ :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hMC_le_B) _
    refine (ennrealSingularWeightOp_mono_ae hae_s).trans ?_
    rw [hop_expand, add_comm (ennrealSingularWeightOp ν L₀ Θ_h t), add_assoc]
    exact add_le_add hterm1_le hterm2_le
  have hae_all_ϑ1 := (eventually_all_finset (Finset.range (m + 2))).mpr fun k _ ↦ (hreg_ϑ k).1
  have hae_all_ϑh1 := (eventually_all_finset (Finset.range (m + 1))).mpr fun k _ ↦ (hreg_ϑh k).1
  have hineq_a : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T₁),
      ξ t ≤ a t + ∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hsub_T₁ : Set.Ioo 0 T₁ ⊆ Set.Icc 0 T :=
      (Set.Ioo_subset_Ioo_right hT₁_le).trans Set.Ioo_subset_Icc_self
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub_T₁ le_rfl) hineq,
      ae_mono (Measure.restrict_mono hsub_T₁ le_rfl) hae_ξh_sing,
      ae_mono (Measure.restrict_mono hsub_T₁ le_rfl) hae_all_ϑ1,
      ae_mono (Measure.restrict_mono hsub_T₁ le_rfl) hae_all_ϑh1]
      with t ht htle hξh_t hint1 hint2
    have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, ht.2.trans_le hT₁_le⟩
    have hdelay_le : (∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) ≤
        B * (∑ k ∈ Finset.Icc 1 (m + 1),
          ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν)) +
        B * (∑ k ∈ Finset.range (m + 1),
          ∫ s in Set.Ioo h (t - (k : ℝ) * h),
            L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν)) := by
      have hofR_lhs := ofReal_setIntegral_delay_eq_ennrealSingularWeightOp hh
        ⟨htT.1.le, htT.2.le⟩ hL_nn hξ_nn hξ_neg hξh_t
      have hofR_le := hofR_lhs.trans_le (hdelay_op_bound t ht)
      have hofR_a := ofReal_delayedGronwallTerm_eq hh.le hB_pos.le htT hL_nn hϑ_nn hint1 hint2
      let S_rhs : ℝ :=
        B * (∑ k ∈ Finset.Icc 1 (m + 1),
          ∫ s in Set.Ioo 0 (t - (k : ℝ) * h), L s * ϑ s / (t - (k : ℝ) * h - s) ^ (1 - ν)) +
        B * (∑ k ∈ Finset.range (m + 1),
          ∫ s in Set.Ioo h (t - (k : ℝ) * h),
            L s * ϑ (s - h) / (t - (k : ℝ) * h - s) ^ (1 - ν))
      have hS_rhs_nn : 0 ≤ S_rhs := by
        refine add_nonneg (mul_nonneg hB_pos.le ?_) (mul_nonneg hB_pos.le ?_)
        · refine Finset.sum_nonneg fun k _ ↦ setIntegral_nonneg measurableSet_Ioo fun s hs ↦
            div_nonneg (mul_nonneg (hL_nn s) (hϑ_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        · refine Finset.sum_nonneg fun k _ ↦ setIntegral_nonneg measurableSet_Ioo fun s hs ↦
            div_nonneg (mul_nonneg (hL_nn s) (hϑ_nn (s - h)))
              (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      have hat_split : delayedGronwallTerm ν h B L ϑ (m + 1) t = ϑ t + S_rhs := by
        dsimp [S_rhs]; rw [delayedGronwallTerm_def]; ring
      have hΘt_eq : ENNReal.ofReal (ϑ t) = Θ t :=
        (Set.indicator_of_mem htT (fun u ↦ ENNReal.ofReal (ϑ u))).symm
      have hΘt_fin : Θ t ≠ ⊤ := by
        rw [← hΘt_eq]; exact ENNReal.ofReal_ne_top
      rw [hat_split, ENNReal.ofReal_add (hϑ_nn t) hS_rhs_nn, hΘt_eq, add_assoc] at hofR_a
      have hSrhs_ofR := WithTop.add_left_cancel hΘt_fin hofR_a
      rw [← hSrhs_ofR] at hofR_le
      exact (ENNReal.ofReal_le_ofReal_iff hS_rhs_nn).mp hofR_le
    have hat_def := delayedGronwallTerm_def ν h B L ϑ (m + 1) t
    dsimp only [a]
    linarith
  have ha_mem_T₁ := ha_mem_T.mono_measure
    (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT₁_le) le_rfl)
  have hξ_mem_T₁ := hξ.mono_measure
    (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT₁_le) le_rfl)
  have hgron_res := hgron₁ ha_nn hξ_nn ha_mem_T₁ hξ_mem_T₁ hineq_a
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hgron_res ⊢
  have hsub_T₁ : Set.Ioo 0 T₁ ⊆ Set.Icc 0 T :=
    (Set.Ioo_subset_Ioo_right hT₁_le).trans Set.Ioo_subset_Icc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hgron_res,
    ae_mono (Measure.restrict_mono hsub_T₁ le_rfl) hae_a_sing,
    ae_mono (Measure.restrict_mono hsub_T₁ le_rfl) hae_all_ϑ1,
    ae_mono (Measure.restrict_mono hsub_T₁ le_rfl) hae_all_ϑh1]
    with t ht ht_gron ha_sing_t hint1 hint2
  have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, ht.2.trans_le hT₁_le⟩
  have htIcc : t ∈ Set.Icc 0 T := ⟨htT.1.le, htT.2.le⟩
  let A : ℝ → ℝ≥0∞ := (Set.Ioo 0 T).indicator fun u ↦ ENNReal.ofReal (a u)
  have hA_ae_eq : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t),
      A s = Θ s +
        ENNReal.ofReal B *
          (∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (s - (k : ℝ) * h)) +
        ENNReal.ofReal B *
          (∑ k ∈ Finset.range (m + 1), ennrealSingularWeightOp ν L₀ Θ_h (s - (k : ℝ) * h)) := by
    have hsub_st : Set.Ioo 0 t ⊆ Set.Icc 0 T :=
      (Set.Ioo_subset_Ioo_right htT.2.le).trans Set.Ioo_subset_Icc_self
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub_st le_rfl) hae_all_ϑ1,
      ae_mono (Measure.restrict_mono hsub_st le_rfl) hae_all_ϑh1]
      with s hs hs1 hs2
    have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans htT.2⟩
    dsimp only [A, a]
    rw [Set.indicator_of_mem hsT]
    exact ofReal_delayedGronwallTerm_eq hh.le hB_pos.le hsT hL_nn hϑ_nn hs1 hs2
  have hJa_ofR : ENNReal.ofReal (∫ s in Set.Ioo 0 t, L s * a s / (t - s) ^ (1 - ν)) ≤
      ennrealSingularWeightOp ν L₀ Θ t +
        ENNReal.ofReal (B * C) *
          (∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) +
        ENNReal.ofReal (B * C) *
          (∑ k ∈ Finset.range (m + 1), ennrealSingularWeightOp ν L₀ Θ_h (t - (k : ℝ) * h)) := by
    rw [ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn ha_nn ha_sing_t,
      ← ennrealSingularWeightOp_indicator_Ioo_left htT.2.le,
      ← ennrealSingularWeightOp_indicator_Ioo_right htT.2.le]
    have hA_eq_op : ennrealSingularWeightOp ν L₀ A t =
        ennrealSingularWeightOp ν L₀ (fun s ↦ Θ s +
          ENNReal.ofReal B *
            (∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (s - (k : ℝ) * h)) +
          ENNReal.ofReal B *
            (∑ k ∈ Finset.range (m + 1),
              ennrealSingularWeightOp ν L₀ Θ_h (s - (k : ℝ) * h))) t :=
      le_antisymm (ennrealSingularWeightOp_mono_ae (hA_ae_eq.mono fun _ h ↦ h.le))
        (ennrealSingularWeightOp_mono_ae (hA_ae_eq.mono fun _ h ↦ h.ge))
    rw [hA_eq_op]
    have hmeas_sum1 : AEMeasurable (fun s ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
        ennrealSingularWeightOp ν L₀ Θ (s - (k : ℝ) * h)) volume :=
      Finset.aemeasurable_fun_sum (Finset.Icc 1 (m + 1)) fun k _ ↦ hmeas_JΘ k
    have hmeas_left : AEMeasurable (fun s ↦ Θ s + ENNReal.ofReal B *
        ∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (s - (k : ℝ) * h)) volume :=
      hΘ_meas.add (hmeas_sum1.const_mul _)
    rw [ennrealSingularWeightOp_add hL₀_meas.restrict hmeas_left.restrict,
      ennrealSingularWeightOp_add hL₀_meas.restrict hΘ_meas.restrict,
      ennrealSingularWeightOp_const_mul ENNReal.ofReal_ne_top,
      ennrealSingularWeightOp_const_mul ENNReal.ofReal_ne_top,
      ennrealSingularWeightOp_finset_sum _ _ hL₀_meas.restrict
        (fun k _ ↦ (hmeas_JΘ k).restrict),
      ennrealSingularWeightOp_finset_sum _ _ hL₀_meas.restrict
        (fun k _ ↦ (hmeas_JΘh k).restrict)]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · calc
        ENNReal.ofReal B * _ ≤ ENNReal.ofReal B * (ENNReal.ofReal C *
            ∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) := by
          refine mul_le_mul_right ?_ _
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦
            hcomp ((k : ℝ) * h) (mul_nonneg (Nat.cast_nonneg _) hh.le) Θ hΘ_meas t htIcc
        _ = ENNReal.ofReal (B * C) * _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hB_pos.le]
    · calc
        ENNReal.ofReal B * _ ≤ ENNReal.ofReal B * (ENNReal.ofReal C *
            ∑ k ∈ Finset.range (m + 1),
              ennrealSingularWeightOp ν L₀ Θ_h (t - (k : ℝ) * h)) := by
          refine mul_le_mul_right ?_ _
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦
            hcomp ((k : ℝ) * h) (mul_nonneg (Nat.cast_nonneg _) hh.le) Θ_h hΘ_h_meas t htIcc
        _ = ENNReal.ofReal (B * C) * _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hB_pos.le]
  have hJa_nn : 0 ≤ ∫ s in Set.Ioo 0 t, L s * a s / (t - s) ^ (1 - ν) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (mul_nonneg (hL_nn s) (ha_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hJϑ0_nn : 0 ≤ ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (mul_nonneg (hL_nn s) (hϑ_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hrhs_nn : 0 ≤ delayedGronwallTerm ν h K' L ϑ (m + 1) t +
      K' * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) :=
    add_nonneg (delayedGronwallTerm_nonneg hK'_pos.le hL_nn hϑ_nn)
      (mul_nonneg hK'_pos.le hJϑ0_nn)
  refine ht_gron.trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ENNReal.ofReal_add (ha_nn t) (mul_nonneg hG_pos.le hJa_nn),
    ENNReal.ofReal_mul hG_pos.le]
  have ha_eq_t : ENNReal.ofReal (a t) = Θ t +
      ENNReal.ofReal B *
        (∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) +
      ENNReal.ofReal B *
        (∑ k ∈ Finset.range (m + 1), ennrealSingularWeightOp ν L₀ Θ_h (t - (k : ℝ) * h)) :=
    ofReal_delayedGronwallTerm_eq hh.le hB_pos.le htT hL_nn hϑ_nn hint1 hint2
  have hrhs_eq_t : ENNReal.ofReal (delayedGronwallTerm ν h K' L ϑ (m + 1) t +
      K' * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν)) = Θ t +
      ENNReal.ofReal K' *
        (∑ k ∈ Finset.range (m + 2), ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) +
      ENNReal.ofReal K' *
        (∑ k ∈ Finset.range (m + 1), ennrealSingularWeightOp ν L₀ Θ_h (t - (k : ℝ) * h)) :=
    ofReal_delayedGronwallTerm_add_eq hh.le hK'_pos.le htT hL_nn hϑ_nn hint1 hint2
  rw [ha_eq_t, hrhs_eq_t]
  refine (add_le_add_right (mul_le_mul_right hJa_ofR _) _).trans ?_
  have hsplit_K' : (∑ k ∈ Finset.range (m + 2),
      ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h)) =
      ennrealSingularWeightOp ν L₀ Θ t +
        ∑ k ∈ Finset.Icc 1 (m + 1), ennrealSingularWeightOp ν L₀ Θ (t - (k : ℝ) * h) := by
    have hIcc_eq : Finset.Icc 1 (m + 1) = (Finset.range (m + 2)).erase 0 := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    rw [hIcc_eq, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
    simp
  rw [hsplit_K', mul_add (ENNReal.ofReal K'), mul_add (ENNReal.ofReal G),
    mul_add (ENNReal.ofReal G), ← mul_assoc (ENNReal.ofReal G),
    ← mul_assoc (ENNReal.ofReal G), ← ENNReal.ofReal_mul hG_pos.le]
  have hB1GC_nn : 0 ≤ B * (1 + G * C) := by positivity
  have hG_le : G ≤ K' := by dsimp [K']; linarith
  have hBG_le : B + G * (B * C) ≤ K' := by dsimp [K']; linarith
  have hrearr : ∀ (u x1 x2 y0 : ℝ≥0∞),
      (u + ENNReal.ofReal B * x1 + ENNReal.ofReal B * x2) +
        (ENNReal.ofReal G * y0 + ENNReal.ofReal (G * (B * C)) * x1 +
          ENNReal.ofReal (G * (B * C)) * x2) =
      u + (ENNReal.ofReal G * y0 + ENNReal.ofReal (B + G * (B * C)) * x1) +
        ENNReal.ofReal (B + G * (B * C)) * x2 := by
    intro u x1 x2 y0
    rw [ENNReal.ofReal_add hB_pos.le (by positivity), add_mul, add_mul]
    simp only [add_assoc, add_left_comm]
  rw [hrearr]
  refine add_le_add (add_le_add le_rfl (add_le_add ?_ ?_)) ?_
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hG_le) _
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hBG_le) _
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hBG_le) _

/-- **Uniform-constant delayed weakly singular $L^q$-weighted Grönwall inequality.**
For $\nu \in (0, 1)$, $h > 0$, $q > 1 / \nu$, $n \in \mathbb{N}$ with $T \le (n + 1) h$, and
nonnegative $L \in L^q(0, T)$, there exists a constant $K > 0$ depending **only** on
$(T, \nu, h, q, n, L)$ such that for all nonnegative $\vartheta, \xi \in L^{q/(q-1)}(0, T)$
with $\xi = 0$ on $(-\infty, 0)$ satisfying
$$\xi(t) \le \vartheta(t) + \int_0^t \frac{L(s)\xi(s)}{(t - s)^{1 - \nu}}\,ds
  + \int_0^t \frac{L(s)\xi(s - h)}{(t - s)^{1 - \nu}}\,ds \quad \text{a.e. } t \in [0, T],$$
one has
$$\xi(t) \le \mathrm{delayedGronwallTerm}(\nu, h, K, L, \vartheta, n, t)
  + K \int_0^t \frac{L(s)\vartheta(s)}{(t - s)^{1 - \nu}}\,ds \quad \text{a.e. } t \in [0, T].$$
-/
theorem exists_uniform_delayed_singular_gronwall {T ν h q : ℝ} {n : ℕ}
    (hν : ν ∈ Set.Ioo 0 1) (hh : 0 < h) (hq : 1 / ν < q)
    (hn : T ≤ ((n + 1 : ℕ) : ℝ) * h) {L : ℝ → ℝ}
    (hL_nn : ∀ t, 0 ≤ L t)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T))) :
    ∃ K > 0, ∀ {ϑ ξ : ℝ → ℝ},
      (∀ t, 0 ≤ ϑ t) → (∀ t, 0 ≤ ξ t) → (∀ t < 0, ξ t = 0) →
      MemLp ϑ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) →
      MemLp ξ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ξ t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν)) +
          ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ξ t ≤ delayedGronwallTerm ν h K L ϑ n t +
          K * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ ?_⟩
    have hzero : volume.restrict (Set.Icc 0 T) = 0 :=
      Measure.restrict_eq_zero.mpr <| measure_mono_null
        (fun x hx ↦ Set.mem_singleton_iff.mpr (le_antisymm (hx.2.trans hT) hx.1))
        (measure_singleton 0)
    simp [hzero]
  let L₀ : ℝ → ℝ := (Set.Ioo 0 T).indicator L
  have hL₀_nn : ∀ t, 0 ≤ L₀ t := fun t ↦ Set.indicator_nonneg (fun s _ ↦ hL_nn s) t
  have hL₀_memLp : MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) :=
    (memLp_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      (Set.indicator_of_mem hs L).symm)).mp hL
  obtain ⟨C, hC_pos, hcomp⟩ :=
    ennrealSingularWeightOp_comp_shift_same_le hT hν hq hL₀_nn hL₀_memLp
  have hstep_ind : ∀ m : ℕ, ∃ K_m > 0, ∀ {ϑ ξ : ℝ → ℝ},
      (∀ t, 0 ≤ ϑ t) → (∀ t, 0 ≤ ξ t) → (∀ t < 0, ξ t = 0) →
      MemLp ϑ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) →
      MemLp ξ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ξ t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν)) +
          ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 (min T (((m + 1 : ℕ) : ℝ) * h))),
        ξ t ≤ delayedGronwallTerm ν h K_m L ϑ m t +
          K_m * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) := by
    intro m
    induction m with
    | zero =>
      let T₀ : ℝ := min T (((0 + 1 : ℕ) : ℝ) * h)
      have hT₀_le : T₀ ≤ T := min_le_left _ _
      have hL_T₀ : MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T₀)) :=
        hL.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT₀_le) le_rfl)
      obtain ⟨K₀, hK₀_pos, hgron₀⟩ :=
        exists_uniform_weakly_singular_lq_gronwall hν hq hL_nn hL_T₀
      refine ⟨K₀, hK₀_pos, fun {ϑ ξ} hϑ_nn hξ_nn hξ_neg hϑ hξ hineq ↦ ?_⟩
      have hϑ_T₀ := hϑ.mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT₀_le) le_rfl)
      have hξ_T₀ := hξ.mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT₀_le) le_rfl)
      have hineq_T₀ : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T₀),
          ξ t ≤ ϑ t + ∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hT₀_le) le_rfl) hineq]
          with t ht htle
        have ht_le_h : t ≤ h := by
          have : T₀ ≤ h := (min_le_right _ _).trans_eq (by norm_num)
          exact ht.2.trans this
        have hdelay_zero : (∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          rw [hξ_neg (s - h) (by linarith [hs.2])]
          simp
        linarith
      filter_upwards [hgron₀ hϑ_nn hξ_nn hϑ_T₀ hξ_T₀ hineq_T₀] with t ht
      simpa only [delayedGronwallTerm_zero] using ht
    | succ m ih =>
      obtain ⟨M, hM_pos, hIH⟩ := ih
      exact delayed_singular_gronwall_step hT hν hh hq hC_pos hM_pos hL_nn hL hcomp hIH
  obtain ⟨K, hK_pos, hK⟩ := hstep_ind n
  rw [min_eq_left hn] at hK
  exact ⟨K, hK_pos, hK⟩

/-- **Delayed weakly singular $L^q$-weighted Grönwall inequality for a given step bound $n$.**
If $\nu \in (0, 1)$, $h > 0$, $q > 1 / \nu$, $T \le (n + 1) h$, and $L, \vartheta, \xi$ are
nonnegative functions with $L \in L^q(0, T)$, $\vartheta, \xi \in L^{q/(q-1)}[-h, T)$, and
$\xi(t) = 0$ for $t < 0$, satisfying
$$\xi(t) \le \vartheta(t) + \int_0^t \frac{L(s)\xi(s)}{(t - s)^{1 - \nu}}\,ds
  + \int_0^t \frac{L(s)\xi(s - h)}{(t - s)^{1 - \nu}}\,ds \quad \text{a.e. } t \in [0, T],$$
then there exists $K > 0$ such that
$$\xi(t) \le \mathrm{delayedGronwallTerm}(\nu, h, K, L, \vartheta, n, t)
  + K \int_0^t \frac{L(s)\vartheta(s)}{(t - s)^{1 - \nu}}\,ds \quad \text{a.e. } t \in [0, T].$$
-/
theorem delayed_singular_gronwall_of_le {T ν h q : ℝ} {n : ℕ}
    (hν : ν ∈ Set.Ioo 0 1) (hh : 0 < h) (hq : 1 / ν < q)
    (hn : T ≤ ((n + 1 : ℕ) : ℝ) * h) {L ϑ ξ : ℝ → ℝ}
    (hL_nn : ∀ t, 0 ≤ L t) (hϑ_nn : ∀ t, 0 ≤ ϑ t) (hξ_nn : ∀ t, 0 ≤ ξ t)
    (hξ_neg : ∀ t < 0, ξ t = 0)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hϑ : MemLp ϑ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ico (-h) T)))
    (hξ : MemLp ξ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ico (-h) T)))
    (hineq : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ξ t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν)) +
        ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) :
    ∃ K > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ξ t ≤ delayedGronwallTerm ν h K L ϑ n t +
        K * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) := by
  have hsub : Set.Ioo 0 T ⊆ Set.Ico (-h) T := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨K, hK_pos, hK⟩ := exists_uniform_delayed_singular_gronwall hν hh hq hn hL_nn hL
  exact ⟨K, hK_pos, hK hϑ_nn hξ_nn hξ_neg
    (hϑ.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hξ.mono_measure (Measure.restrict_mono hsub le_rfl)) hineq⟩

/-- **Delayed weakly singular $L^q$-weighted Grönwall inequality.**
For $\nu \in (0, 1)$, $h > 0$, $q > 1 / \nu$, and nonnegative functions $L \in L^q(0, T)$ and
$\vartheta, \xi \in L^{q/(q-1)}[-h, T)$ with $\xi(t) = 0$ for $t < 0$ satisfying
$$\xi(t) \le \vartheta(t) + \int_0^t \frac{L(s)\xi(s)}{(t - s)^{1 - \nu}}\,ds
  + \int_0^t \frac{L(s)\xi(s - h)}{(t - s)^{1 - \nu}}\,ds \quad \text{a.e. } t \in [0, T],$$
there exists $K > 0$ such that with canonical step count $n = \lfloor T / h \rfloor_+$ (which
satisfies $T < (n + 1) h$ whenever $0 \le T$ and $T \le (n + 1) h$ for all $T \in \mathbb{R}$),
$$\xi(t) \le \mathrm{delayedGronwallTerm}(\nu, h, K, L, \vartheta, \lfloor T / h \rfloor_+, t)
  + K \int_0^t \frac{L(s)\vartheta(s)}{(t - s)^{1 - \nu}}\,ds \quad \text{a.e. } t \in [0, T].$$
-/
theorem delayed_singular_gronwall {T ν h q : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hh : 0 < h) (hq : 1 / ν < q) {L ϑ ξ : ℝ → ℝ}
    (hL_nn : ∀ t, 0 ≤ L t) (hϑ_nn : ∀ t, 0 ≤ ϑ t) (hξ_nn : ∀ t, 0 ≤ ξ t)
    (hξ_neg : ∀ t < 0, ξ t = 0)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hϑ : MemLp ϑ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ico (-h) T)))
    (hξ : MemLp ξ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ico (-h) T)))
    (hineq : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ξ t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν)) +
        ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) :
    ∃ K > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ξ t ≤ delayedGronwallTerm ν h K L ϑ ⌊T / h⌋₊ t +
        K * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) := by
  have hn : T ≤ ((⌊T / h⌋₊ + 1 : ℕ) : ℝ) * h := by
    rcases le_or_gt T 0 with hT | hT
    · exact hT.trans (mul_nonneg (Nat.cast_nonneg _) hh.le)
    · have hlt : T / h < ((⌊T / h⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (T / h)
      exact ((div_lt_iff₀ hh).mp hlt).le
  exact delayed_singular_gronwall_of_le hν hh hq hn hL_nn hϑ_nn hξ_nn hξ_neg hL hϑ hξ hineq

/-- Concrete multi-step intended-domain non-vacuity witness for `delayed_singular_gronwall`:
on $T = 2$, $h = 1$, $\nu = 1 / 2$, $q = 3$ (spanning two full delay steps $T = 2 h$ with
$\lfloor T / h \rfloor_+ = 2$), the constant unit weight $L = 1$, piecewise-constant forcing
$\vartheta = 4 \mathbf{1}_{[0, \infty)}$, and state $\xi = \mathbf{1}_{[0, 2]}$ satisfy all
joint hypotheses of `delayed_singular_gronwall` (parameter bounds, nonnegativity, vanishing on
$(-\infty, 0)$, $L^q$ and $L^{q/(q-1)}$ membership, and the delayed singular integral inequality)
and yield a positive constant $K > 0$ satisfying the resulting Grönwall bound. -/
theorem delayed_singular_gronwall_witness :
    let T : ℝ := 2
    let ν : ℝ := 1 / 2
    let h : ℝ := 1
    let q : ℝ := 3
    let L : ℝ → ℝ := fun _ ↦ 1
    let ϑ : ℝ → ℝ := (Set.Ici 0).indicator (fun _ ↦ 4)
    let ξ : ℝ → ℝ := (Set.Icc 0 2).indicator (fun _ ↦ 1)
    ν ∈ Set.Ioo 0 1 ∧ 0 < h ∧ 1 / ν < q ∧ ⌊T / h⌋₊ = 2 ∧
      (∀ t, 0 ≤ L t) ∧ (∀ t, 0 ≤ ϑ t) ∧ (∀ t, 0 ≤ ξ t) ∧ (∀ t < 0, ξ t = 0) ∧
      MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) ∧
      MemLp ϑ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ico (-h) T)) ∧
      MemLp ξ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ico (-h) T)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ξ t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν)) +
          ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν)) ∧
      (∃ K > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ξ t ≤ delayedGronwallTerm ν h K L ϑ ⌊T / h⌋₊ t +
          K * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν)) := by
  intro T ν h q L ϑ ξ
  have hν : ν ∈ Set.Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hh : 0 < h := by norm_num [h]
  have hq : 1 / ν < q := by norm_num [ν, q]
  have hfloor : ⌊T / h⌋₊ = 2 := by norm_num [T, h]
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hfin_Ico : IsFiniteMeasure (volume.restrict (Set.Ico (-h) T)) :=
    ⟨by simp [Real.volume_Ico]⟩
  have hL_nn : ∀ t, 0 ≤ L t := fun _ ↦ zero_le_one
  have hϑ_nn : ∀ t, 0 ≤ ϑ t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) t
  have hξ_nn : ∀ t, 0 ≤ ξ t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hξ_neg : ∀ t < 0, ξ t = 0 := fun t ht ↦
    Set.indicator_of_notMem (fun hm : t ∈ Set.Icc 0 2 ↦ not_lt_of_ge hm.1 ht) _
  have hL_mem : MemLp L (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) :=
    memLp_const 1
  have hϑ_mem : MemLp ϑ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ico (-h) T)) :=
    (memLp_const 4).indicator measurableSet_Ici.nullMeasurableSet
  have hξ_mem : MemLp ξ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Set.Ico (-h) T)) :=
    (memLp_const 1).indicator measurableSet_Icc.nullMeasurableSet
  have hineq : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ξ t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν)) +
        ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hξt : ξ t = 1 := Set.indicator_of_mem ht _
    have hϑt : ϑ t = 4 := Set.indicator_of_mem ht.1 _
    have hint1 : 0 ≤ ∫ s in Set.Ioo 0 t, L s * ξ s / (t - s) ^ (1 - ν) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        div_nonneg (mul_nonneg (hL_nn s) (hξ_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have hint2 : 0 ≤ ∫ s in Set.Ioo 0 t, L s * ξ (s - h) / (t - s) ^ (1 - ν) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        div_nonneg (mul_nonneg (hL_nn s) (hξ_nn (s - h)))
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    rw [hξt, hϑt]
    linarith
  exact ⟨hν, hh, hq, hfloor, hL_nn, hϑ_nn, hξ_nn, hξ_neg, hL_mem, hϑ_mem, hξ_mem, hineq,
    delayed_singular_gronwall hν hh hq hL_nn hϑ_nn hξ_nn hξ_neg hL_mem hϑ_mem hξ_mem hineq⟩

end DelayedSingularGronwall

end Papers.arxiv_2306_11131
