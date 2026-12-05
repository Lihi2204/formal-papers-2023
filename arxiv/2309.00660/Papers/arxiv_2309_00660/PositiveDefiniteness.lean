module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.BurningProcess
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemorylessOperators
public import Papers.arxiv_2309_00660.ExistenceMemoryless

/-!
# Positive Definiteness of Memoryless Forest Fire Solutions

Formalization in Lean 4 (under standard Lean axioms) of the positive definiteness of the
firing-tree density $\psi^F(t, \mathbf{x}) \ge 0$ for continuous solutions of the memoryless
integral system, the resulting removal of $|\cdot|$ on local window fixed points together with
the pointwise total-density bound $\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x}) \le
f_a(\mathbf{x}) + g_a(\mathbf{x}) \le M$, and spatial sub-probability mass bounds from the
Appendix of Roberto Beneduci and Giovanni Mascali, *Forest fire spreading: a nonlinear stochastic
model continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.memoryless_firing_nonneg_on_Icc`:
  non-negativity $\psi^F(t, \mathbf{x}) \ge 0$ on $[a, b] \times X$ via the supremum exit-time
  contradiction argument.
* `Papers.arxiv_2309_00660.memorylessWindowFixedPt_firing_nonneg`:
  non-negativity of the firing component of `memorylessWindowFixedPt hp` on $[a, b] \times X$.
* `Papers.arxiv_2309_00660.memorylessWindowFixedPt_signed_and_sum_le`:
  signed windowed integral equations without $|\cdot|$ and pointwise bound
  $\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x}) \le f_a(\mathbf{x}) + g_a(\mathbf{x}) \le M$.
* `Papers.arxiv_2309_00660.memoryless_integral_le_one_of_nonneg`:
  conservation-based sub-probability bounds $\int_X \psi^F(t, \mathbf{x})\,d\mu \le 1$ and
  $\int_X \psi^G(t, \mathbf{x})\,d\mu \le 1$.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsections "Existence and uniqueness of
  solutions I" (line 1043) and "Positive definitness of the solution" (`\label{positive}`, lines
  1229–1260).

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### Positive Definiteness and Signed Window Equations -/

section PositiveDefiniteness

variable {X : Type*} [MeasurableSpace X]

/-- Positive definiteness of the memoryless firing density on a compact time window $[a, b]$:
any time-continuous solution $\psi^F$ of the windowed memoryless integral equation on $[a, b]$
with $\psi^F(a, \mathbf{x}) = f_a(\mathbf{x}) \ge 0$, $\psi^G \ge 0$, $W \ge 0$, and
$\alpha \ge 0$ satisfies $\psi^F(t, \mathbf{x}) \ge 0$ for all $t \in [a, b]$ and
$\mathbf{x} \in X$, proved via the last non-negativity time
$t_0 = \sup \{s \in [a, t] : 0 \le \psi^F(s, \mathbf{x})\}$. -/
theorem memoryless_firing_nonneg_on_Icc {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b : ℝ} {fa : X → ℝ}
    {psiF psiG : ℝ → X → ℝ}
    (hF_cont : ∀ x, ContinuousOn (fun s ↦ psiF s x) (Icc a b))
    (hF_init : ∀ x, 0 ≤ fa x)
    (hG_nn : ∀ tau ∈ Icc a b, ∀ x, 0 ≤ psiG tau x)
    (hW_nn : ∀ tau ∈ Icc a b, ∀ x y, 0 ≤ W tau x y)
    (halpha_nn : ∀ tau ∈ Icc a b, ∀ x, 0 ≤ alpha tau x)
    (hB_int : ∀ x, IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume a b)
    (hI_int : ∀ x, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x) volume a b)
    (hF_sol : ∀ t ∈ Icc a b, ∀ x,
      psiF t x = memorylessWindowOpF μ alpha W a fa psiF psiG t x) :
    ∀ t ∈ Icc a b, ∀ x, 0 ≤ psiF t x := by
  intro t ht x
  by_contra hneg
  push Not at hneg
  let S : Set ℝ := Icc a t ∩ ((fun s ↦ psiF s x) ⁻¹' Ici 0)
  have ha_mem : a ∈ S := by
    refine ⟨⟨le_rfl, ht.1⟩, ?_⟩
    have hfa := hF_sol a ⟨le_rfl, ht.1.trans ht.2⟩ x
    rw [memorylessWindowOpF_self] at hfa
    change 0 ≤ psiF a x; rw [hfa]; exact hF_init x
  have hS_closed : IsClosed S :=
    ((hF_cont x).mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t0 := sSup S
  have ht0_mem : t0 ∈ S := hS_closed.csSup_mem ⟨a, ha_mem⟩ hS_bdd
  have ht0_le : t0 ≤ t := ht0_mem.1.2
  have ht0_lt : t0 < t := by
    refine lt_of_le_of_ne ht0_le fun heq ↦ ?_
    have h0 : 0 ≤ psiF t0 x := ht0_mem.2
    rw [heq] at h0; linarith [hneg]
  have ht0_ab : t0 ∈ Icc a b := ⟨ht0_mem.1.1, ht0_le.trans ht.2⟩
  have hneg_Ioc : ∀ s ∈ Ioc t0 t, psiF s x < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    exact (not_le_of_gt hs.1) (le_csSup hS_bdd ⟨⟨ht0_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
  have hB_at0 : IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume a t0 :=
    (hB_int x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact ht0_ab))
  have hB_t0t : IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume t0 t :=
    (hB_int x).mono_set (by
      rw [uIcc_of_le (ht.1.trans ht.2), uIcc_of_le ht0_lt.le]
      exact Icc_subset_Icc ht0_mem.1.1 ht.2)
  have hI_at0 : IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x) volume a t0 :=
    (hI_int x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact ht0_ab))
  have hI_t0t : IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x) volume t0 t :=
    (hI_int x).mono_set (by
      rw [uIcc_of_le (ht.1.trans ht.2), uIcc_of_le ht0_lt.le]
      exact Icc_subset_Icc ht0_mem.1.1 ht.2)
  have ht0_eq_zero : psiF t0 x = 0 := by
    refine le_antisymm ?_ ht0_mem.2
    have hcont_t0 : ContinuousWithinAt (fun s ↦ psiF s x) (Icc t0 t) t0 :=
      (hF_cont x t0 ht0_ab).mono (Icc_subset_Icc ht0_mem.1.1 ht.2)
    have htend := hcont_t0.mono_left (nhdsWithin_mono t0 Ioc_subset_Icc_self)
    have hnonpos : ∀ᶠ s in 𝓝[Ioc t0 t] t0, psiF s x ≤ 0 :=
      eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_Ioc s hs).le
    have : (𝓝[Ioc t0 t] t0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc ht0_lt.ne]
      exact left_mem_Icc.mpr ht0_lt.le
    exact le_of_tendsto htend hnonpos
  have hB_split : memorylessWindowBurnt alpha a psiF t x =
      memorylessWindowBurnt alpha a psiF t0 x + ∫ tau in t0..t, alpha tau x * psiF tau x := by
    rw [memorylessWindowBurnt_def, memorylessWindowBurnt_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hB_at0 hB_t0t).symm
  have hI_split : memorylessWindowIgnited μ W a psiF psiG t x =
      memorylessWindowIgnited μ W a psiF psiG t0 x +
        ∫ tau in t0..t, fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x := by
    rw [memorylessWindowIgnited_def, memorylessWindowIgnited_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hI_at0 hI_t0t).symm
  have hFt := hF_sol t ht x
  have hFt0 := hF_sol t0 ht0_ab x
  rw [memorylessWindowOpF_def] at hFt hFt0
  have hdiff : psiF t x - psiF t0 x =
      -(∫ tau in t0..t, alpha tau x * psiF tau x) +
        ∫ tau in t0..t, fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x := by
    rw [hFt, hFt0, hB_split, hI_split]; ring
  rw [ht0_eq_zero, sub_zero] at hdiff
  have hB_nonpos : 0 ≤ -(∫ tau in t0..t, alpha tau x * psiF tau x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht0_lt.le fun tau htau ↦ ?_
    have htau_ab : tau ∈ Icc a b := ⟨ht0_mem.1.1.trans htau.1, htau.2.trans ht.2⟩
    have hpsi_le : psiF tau x ≤ 0 := by
      rcases eq_or_lt_of_le htau.1 with rfl | hlt
      · exact ht0_eq_zero.le
      · exact (hneg_Ioc tau ⟨hlt, htau.2⟩).le
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (halpha_nn tau htau_ab x) hpsi_le)
  have hI_nonneg :
      0 ≤ ∫ tau in t0..t, fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x := by
    refine intervalIntegral.integral_nonneg ht0_lt.le fun tau htau ↦ ?_
    have htau_ab : tau ∈ Icc a b := ⟨ht0_mem.1.1.trans htau.1, htau.2.trans ht.2⟩
    rw [fireSpreadingFlux_def]
    exact integral_nonneg fun y ↦
      mul_nonneg (mul_nonneg (hG_nn tau htau_ab x) (hW_nn tau htau_ab x y)) (abs_nonneg _)
  linarith

/-- Non-negativity of the firing component of `memorylessWindowFixedPt hp` on $[a, b] \times X$:
$\psi^F(t, \mathbf{x}) \ge 0$. -/
theorem memorylessWindowFixedPt_firing_nonneg {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    0 ≤ boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.1 t x :=
  memoryless_firing_nonneg_on_Icc
    (fun x ↦ (continuous_boundedTimeFieldExtend hp.a_lt_b.le
      (memorylessWindowFixedPt hp).1.1 x).continuousOn)
    hp.fa_nonneg
    (fun tau htau x ↦ by
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le _ htau]
      exact ((memorylessWindowFixedPt hp).2.1 ⟨tau, htau⟩ x).1)
    hp.W_nonneg hp.alpha_nonneg
    (fun x ↦ intervalIntegrable_windowBurnt_of_mem hp (memorylessWindowFixedPt hp).1.1 x)
    (fun x ↦ intervalIntegrable_fireSpreadingFlux_of_mem hp (memorylessWindowFixedPt hp).2 x)
    (fun s hs x ↦ (memorylessWindowFixedPt_eq hp hs x).1)
    t ht x

/-- Signed windowed integral equations without $|\cdot|$ and pointwise total-density bound
$\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x}) \le f_a(\mathbf{x}) + g_a(\mathbf{x}) \le M$
satisfied by `memorylessWindowFixedPt hp` on $[a, b] \times X$. -/
theorem memorylessWindowFixedPt_signed_and_sum_le {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    let psiF := boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.1
    let psiG := boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.2
    psiF t x = fa x - memorylessWindowBurnt alpha a psiF t x +
        ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x ∧
      psiG t x = ga x - ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x ∧
      0 ≤ psiF t x ∧ 0 ≤ psiG t x ∧ psiG t x ≤ ga x ∧
      psiF t x + psiG t x ≤ fa x + ga x ∧ fa x + ga x ≤ M := by
  intro psiF psiG
  have heq := memorylessWindowFixedPt_eq hp ht x
  have hI_abs : memorylessWindowIgnited μ W a psiF psiG t x =
      ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x := by
    rw [memorylessWindowIgnited_def]
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht.1] at htau
    simp_rw [fireSpreadingFlux_def]
    congr 1; ext y
    rw [abs_of_nonneg (memorylessWindowFixedPt_firing_nonneg hp ⟨htau.1, htau.2.trans ht.2⟩ y)]
  have hF_eq : psiF t x = fa x - memorylessWindowBurnt alpha a psiF t x +
      ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x := by
    have h1 := heq.1; rwa [memorylessWindowOpF_def, hI_abs] at h1
  have hG_eq : psiG t x = ga x - ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x := by
    have h2 := heq.2; rwa [memorylessWindowOpG_def, hI_abs] at h2
  have hB_nn : 0 ≤ memorylessWindowBurnt alpha a psiF t x := by
    rw [memorylessWindowBurnt_def]
    refine intervalIntegral.integral_nonneg ht.1 fun tau htau ↦ ?_
    exact mul_nonneg (hp.alpha_nonneg tau ⟨htau.1, htau.2.trans ht.2⟩ x)
      (memorylessWindowFixedPt_firing_nonneg hp ⟨htau.1, htau.2.trans ht.2⟩ x)
  have hF_nn := memorylessWindowFixedPt_firing_nonneg hp ht x
  have hG_b : 0 ≤ psiG t x ∧ psiG t x ≤ ga x := by
    change 0 ≤ boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.2 t x ∧
      boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.2 t x ≤ ga x
    rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le _ ht]
    exact (memorylessWindowFixedPt hp).2.1 ⟨t, ht⟩ x
  refine ⟨hF_eq, hG_eq, hF_nn, hG_b.1, hG_b.2, by linarith, hp.fa_add_ga_le x⟩

/-- Conservation-based spatial mass bounds: when the initial state has unit total spatial mass
$\int_X (\psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x}))\,d\mu(\mathbf{x}) = 1$, any non-negative
solution on $[0, t]$ with $\alpha \ge 0$ satisfies $\int_X \psi^F(t, \mathbf{x})\,d\mu(\mathbf{x})
\le 1$ and $\int_X \psi^G(t, \mathbf{x})\,d\mu(\mathbf{x}) \le 1$. -/
theorem memoryless_integral_le_one_of_nonneg {μ : Measure X}
    {alpha psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {t : ℝ}
    (hF_nn : ∀ tau ∈ Icc 0 t, ∀ x, 0 ≤ psiF tau x)
    (hG_nn : ∀ x, 0 ≤ psiG t x)
    (halpha_nn : ∀ tau ∈ Icc 0 t, ∀ x, 0 ≤ alpha tau x)
    (ht : 0 ≤ t)
    (hsol : ∀ x,
      psiF t x = psiF 0 x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W (fun s y ↦ |psiF s y|) t x ∧
      psiG t x = psiG 0 x -
        cumulativeIgnitedDensity μ psiG W (fun s y ↦ |psiF s y|) t x)
    (hIntF : Integrable (psiF t) μ) (hIntG : Integrable (psiG t) μ)
    (hInt0 : Integrable (fun x ↦ psiG 0 x + psiF 0 x) μ)
    (hNorm : ∫ x, (psiG 0 x + psiF 0 x) ∂μ = 1) :
    ∫ x, psiF t x ∂μ ≤ 1 ∧ ∫ x, psiG t x ∂μ ≤ 1 := by
  have hB_nn : ∀ x, 0 ≤ burntDensity alpha psiF t x := fun x ↦ by
    rw [burntDensity_def]
    exact intervalIntegral.integral_nonneg ht fun tau htau ↦
      mul_nonneg (halpha_nn tau htau x) (hF_nn tau htau x)
  have hsum : ∀ x, psiF t x + psiG t x ≤ psiG 0 x + psiF 0 x := fun x ↦ by
    linarith [(hsol x).1, (hsol x).2, hB_nn x]
  exact ⟨(integral_mono hIntF hInt0 fun x ↦ by linarith [hsum x, hG_nn x]).trans_eq hNorm,
    (integral_mono hIntG hInt0 fun x ↦ by linarith [hsum x, hF_nn t ⟨ht, le_rfl⟩ x]).trans_eq
      hNorm⟩

end PositiveDefiniteness

end Papers.arxiv_2309_00660

end
