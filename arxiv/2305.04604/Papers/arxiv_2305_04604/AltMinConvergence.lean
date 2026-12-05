module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04604.Defs
public import Papers.arxiv_2305_04604.FDivergenceAndRDPF
public import Papers.arxiv_2305_04604.Minimization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Alternating Minimization Convergence for `arXiv:2305.04604v1`

Formalization of Section III, Theorem 2 (Exact Alternating Minimization, `man_v7_ISIT.tex:278-295`)
and Theorem 3 (Approximate Alternating Minimization, `man_v7_ISIT.tex:301-316`) of Giuseppe Serra,
Photios A. Stavrou, and Marios Kountouris, *Computation of Rate-Distortion-Perception Function
under $f$-Divergence Perception Constraints* (`arXiv:2305.04604v1`), proved under standard Lean
axioms on canonical `PMF X` and discrete transition kernels `X → PMF X`:

- **Theorem 2**: monotonic descent (`altMin_doubleMinObj_descent`),
  five-point telescoping KL bound (`altMin_five_point_bound`), KL antitonicity
  (`altMin_klDivergence_antitone`), Lagrangian and stepwise-KL convergence
  (`altMin_tendsto_lagrangianObj`, `altMin_tendsto_step_klDivergence`), and full unconditional
  convergence of $(q^{(n)}, D(Q^{(n+1)}), P(Q^{(n+1)}), I(p_x, Q^{(n+1)}))$ to a globally
  optimal fixed-point pair $(\bar{q}, \bar{Q})$ via the Csiszár–Tusnády compactness argument
  (`altMin_tendsto_rdpf`).
- **Theorem 3**: approximate five-point inequality
  (`approxAltMin_five_point_bound`), full convergence under summable Bregman residuals and
  $\tilde{q}^{(n+1)} / v^{(n)} \to 1$ (`approxAltMin_tendsto_rdpf_of_summable_bregman`),
  unconditional full convergence under linear/geometric ratio convergence
  (`approxAltMin_tendsto_rdpf_of_linear_ratio`), necessity when $v^{(n)} = \tilde{q}^{(n)}$
  (`approxAltMin_ratio_tendsto_one_of_v_eq_q`), and two strict-interior ($D_s, P_s, R > 0$)
  counterexamples with explicit functional $v[\tilde{q}^{(n)}]$ refuting the literal necessity
  direction at $s_2 = 0$ (`thm3_counterexample_const_ratio_ne_one` and
  `thm3_counterexample_sublinear_ratio`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Filter InformationTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Private Helpers: Positivity, KL Lower Bounds, Compactness, Pinsker, and Continuity -/

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma pmf_toReal_le_one {α : Type*} (q : PMF α) (x : α) : (q x).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one q x)

private lemma exists_subseq_tendsto_pmf {X : Type*} [Finite X] {qSeq : ℕ → PMF X} {ε : X → ℝ}
    (hε_pos : ∀ x, 0 < ε x) (hε_le : ∀ n x, ε x ≤ (qSeq n x).toReal) :
    ∃ (φ : ℕ → ℕ) (qBar : PMF X), StrictMono φ ∧ IsStrictlyPositive qBar ∧
      ∀ x : X, Tendsto (fun k ↦ (qSeq (φ k) x).toReal) atTop (𝓝 (qBar x).toReal) := by
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_univ_pi fun (_ : X) ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      (x := fun n x ↦ (qSeq n x).toReal) fun n x _ ↦ ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩
  have hv_pt : ∀ x : X, Tendsto (fun k ↦ (qSeq (φ k) x).toReal) atTop (𝓝 (v x)) :=
    tendsto_pi_nhds.mp hv
  have hv_pos : ∀ x : X, 0 < v x := fun x ↦ lt_of_lt_of_le (hε_pos x)
    (ge_of_tendsto (hv_pt x) (Filter.Eventually.of_forall fun k ↦ hε_le (φ k) x))
  have hv_sum : ∑ x : X, v x = 1 := by
    have hsum := tendsto_finset_sum_nhds (Finset.univ : Finset X) fun x _ ↦ hv_pt x
    simp_rw [PMF.sum_toReal_eq_one] at hsum; exact tendsto_nhds_unique hsum tendsto_const_nhds
  let qBar : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (v x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hv_pos x).le, hv_sum, ENNReal.ofReal_one])
  refine ⟨φ, qBar, hφ, (isStrictlyPositive_iff qBar).mpr fun x ↦ by
    simp only [qBar, PMF.ofFintype_apply, ENNReal.ofReal_pos]; exact hv_pos x, fun x ↦ ?_⟩
  simpa only [qBar, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hv_pos x).le] using hv_pt x

private lemma tendsto_toReal_pmfCsiszarFDiv {X : Type*} [Finite X] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf : ContinuousOn f (Set.Ioi 0)) {p : PMF X} (hp : IsStrictlyPositive p)
    {qSeq : ℕ → PMF X} {qBar : PMF X} (hqPos : ∀ n, IsStrictlyPositive (qSeq n))
    (hqBar : IsStrictlyPositive qBar)
    (hq : ∀ xh : X, Tendsto (fun n ↦ (qSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) :
    Tendsto (fun n ↦ (pmfCsiszarFDiv f p (qSeq n)).toReal) atTop
      (𝓝 (pmfCsiszarFDiv f p qBar).toReal) := by
  have : Fintype X := Fintype.ofFinite X
  simp_rw [toReal_pmfCsiszarFDiv_of_pos hf_cvx hf1 hcont0 (hqPos _),
    toReal_pmfCsiszarFDiv_of_pos hf_cvx hf1 hcont0 hqBar]
  refine tendsto_finset_sum_nhds Finset.univ fun xh _ ↦ ?_
  have hmem : (p xh).toReal / (qBar xh).toReal ∈ Set.Ioi (0 : ℝ) :=
    div_pos (hp.toReal_pos xh) (hqBar.toReal_pos xh)
  exact (hq xh).mul (((hf _ hmem).continuousAt (isOpen_Ioi.mem_nhds hmem)).tendsto.comp
    (tendsto_const_nhds.div (hq xh) (hqBar.toReal_pos xh).ne'))

variable {X : Type*} [Fintype X]

private lemma discreteKLDiv_pmf_nonneg_of_pos (r q : PMF X) (hq : IsStrictlyPositive q) :
    0 ≤ discreteKLDiv (fun x ↦ (r x).toReal) (fun x ↦ (q x).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one r) (PMF.sum_toReal_eq_one q) fun x hq0 ↦ absurd hq0 (hq.toReal_ne_zero x)

private lemma discreteKLDiv_pmf_self (q : PMF X) :
    discreteKLDiv (fun x ↦ (q x).toReal) (fun x ↦ (q x).toReal) = 0 := by
  rw [discreteKLDiv_eq_sum]
  exact Finset.sum_eq_zero fun x _ ↦ by by_cases hq0 : (q x).toReal = 0 <;> simp [hq0, div_self]

private lemma isStrictlyPositive_seq_of_rec {f df : ℝ → ℝ} {p : PMF X} {d : X → X → ℝ}
    {s₁ s₂ : ℝ} {qSeq vSeq : ℕ → PMF X} {QSeq : ℕ → X → PMF X}
    (hq0 : IsStrictlyPositive (qSeq 0))
    (hQ : ∀ n, QSeq (n + 1) = tiltedChannel f df p (qSeq n) (vSeq n) d s₁ s₂)
    (hq : ∀ n, qSeq (n + 1) = inducedMarginal p (QSeq (n + 1))) :
    ∀ n, IsStrictlyPositive (qSeq n) :=
  Nat.rec hq0 fun n ih ↦ by
    rw [hq n, hQ n]
    exact inducedMarginal_tiltedChannel_isStrictlyPositive f df p (qSeq n) (vSeq n) ih d s₁ s₂

private lemma toReal_ge_of_discreteKLDiv_le {qStar q : PMF X}
    (hqStar : IsStrictlyPositive qStar) (hq : IsStrictlyPositive q) {C : ℝ}
    (hkl : discreteKLDiv (fun y ↦ (qStar y).toReal) (fun y ↦ (q y).toReal) ≤ C) (x : X) :
    (qStar x).toReal * Real.exp (-(C + 1) / (qStar x).toReal) ≤ (q x).toReal := by
  classical
  have hterm : ∀ y : X, (qStar y).toReal - (q y).toReal ≤
      (qStar y).toReal * Real.log ((qStar y).toReal / (q y).toReal) := fun y ↦ by
    have hu := hqStar.toReal_pos y; have hv := hq.toReal_pos y
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hu.ne', mul_one] at hmul
    rw [Real.log_div hu.ne' hv.ne']; linarith
  have herase_le := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ.erase x) ↦ hterm y
  have herase_eq : (∑ y ∈ Finset.univ.erase x, ((qStar y).toReal - (q y).toReal)) =
      (q x).toReal - (qStar x).toReal := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset X)
      (fun y ↦ (qStar y).toReal - (q y).toReal) (Finset.mem_univ x)
    have htot : (∑ y : X, ((qStar y).toReal - (q y).toReal)) = 0 := by
      rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one qStar, PMF.sum_toReal_eq_one q, sub_self]
    linarith
  have hsplit : (qStar x).toReal * Real.log ((qStar x).toReal / (q x).toReal) +
      (∑ y ∈ Finset.univ.erase x, (qStar y).toReal * Real.log ((qStar y).toReal / (q y).toReal)) =
      discreteKLDiv (fun y ↦ (qStar y).toReal) (fun y ↦ (q y).toReal) := by
    rw [discreteKLDiv_eq_sum]
    exact Finset.add_sum_erase (Finset.univ : Finset X)
      (fun y ↦ (qStar y).toReal * Real.log ((qStar y).toReal / (q y).toReal)) (Finset.mem_univ x)
  have hqStar_le1 : (qStar x).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one qStar x)
  have hux := hqStar.toReal_pos x; have hvx := hq.toReal_pos x
  have hlog_le : Real.log ((qStar x).toReal / (q x).toReal) ≤ (C + 1) / (qStar x).toReal := by
    rw [le_div_iff₀ hux]; linarith [ENNReal.toReal_nonneg (a := q x)]
  have hlog_ge : -(C + 1) / (qStar x).toReal ≤ Real.log ((q x).toReal / (qStar x).toReal) := by
    rw [Real.log_div hvx.ne' hux.ne']; rw [Real.log_div hux.ne' hvx.ne'] at hlog_le
    linarith [neg_div (qStar x).toReal (C + 1)]
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log (div_pos hvx hux), le_div_iff₀ hux] at hexp; linarith

private lemma tendsto_sub_zero_of_discreteKLDiv_tendsto_zero {rSeq qSeq : ℕ → PMF X}
    (hqPos : ∀ n, IsStrictlyPositive (qSeq n))
    (hkl : Tendsto (fun n ↦
        discreteKLDiv (fun x ↦ (rSeq n x).toReal) (fun x ↦ (qSeq n x).toReal)) atTop (𝓝 0))
    (x : X) :
    Tendsto (fun n ↦ (rSeq n x).toReal - (qSeq n x).toReal) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (2 *
      discreteKLDiv (fun y ↦ (rSeq n y).toReal) (fun y ↦ (qSeq n y).toReal))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ 2 *
        discreteKLDiv (fun y ↦ (rSeq n y).toReal) (fun y ↦ (qSeq n y).toReal)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hkl
    have h3 : Tendsto (fun n ↦ Real.sqrt (2 *
        discreteKLDiv (fun y ↦ (rSeq n y).toReal) (fun y ↦ (qSeq n y).toReal)))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero] at h3
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    hsqrt)
  rw [Real.norm_eq_abs]
  have hpin := l1_sq_le_two_mul_discreteKLDiv (p := rSeq n) (q := qSeq n)
    fun y _ ↦ ((qSeq n).mem_support_iff y).2 ((hqPos n).ne_zero y)
  calc |(rSeq n x).toReal - (qSeq n x).toReal|
      ≤ ∑ y : X, |(rSeq n y).toReal - (qSeq n y).toReal| :=
        Finset.single_le_sum (f := fun y ↦ |(rSeq n y).toReal - (qSeq n y).toReal|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    _ = Real.sqrt ((∑ y : X, |(rSeq n y).toReal - (qSeq n y).toReal|) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
    _ ≤ Real.sqrt (2 * discreteKLDiv (fun y ↦ (rSeq n y).toReal) (fun y ↦ (qSeq n y).toReal)) :=
        Real.sqrt_le_sqrt hpin

private lemma tendsto_zero_of_antitone_subseq {b : ℕ → ℝ} (hb_anti : Antitone b)
    (hb_nn : ∀ n, 0 ≤ b n) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hsub : Tendsto (fun k ↦ b (φ k)) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) := by
  have hlim := tendsto_atTop_ciInf hb_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact hb_nn n⟩
  rwa [tendsto_nhds_unique (hlim.comp hφ.tendsto_atTop) hsub] at hlim

omit [Fintype X] in
private lemma tendsto_boltzmannKernel {f df : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hdf : ContinuousOn df (Set.Ioi 0))
    {p : PMF X} (hp : IsStrictlyPositive p) {vSeq : ℕ → PMF X} {qBar : PMF X}
    (hqBar : IsStrictlyPositive qBar)
    (hv : ∀ xh : X, Tendsto (fun n ↦ (vSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal))
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (x xh : X) :
    Tendsto (fun n ↦ boltzmannKernel f df p (vSeq n) d s₁ s₂ x xh) atTop
      (𝓝 (boltzmannKernel f df p qBar d s₁ s₂ x xh)) := by
  have hratio : Tendsto (fun n ↦ (p xh).toReal / (vSeq n xh).toReal) atTop
      (𝓝 ((p xh).toReal / (qBar xh).toReal)) :=
    tendsto_const_nhds.div (hv xh) (hqBar.toReal_pos xh).ne'
  have hmem : (p xh).toReal / (qBar xh).toReal ∈ Set.Ioi (0 : ℝ) :=
    div_pos (hp.toReal_pos xh) (hqBar.toReal_pos xh)
  have hg : Tendsto (fun n ↦ perceptionGradTerm f df p (vSeq n) xh) atTop
      (𝓝 (perceptionGradTerm f df p qBar xh)) := by
    simp_rw [perceptionGradTerm_def]
    exact (((hf _ hmem).continuousAt (isOpen_Ioi.mem_nhds hmem)).tendsto.comp hratio).sub
      (hratio.mul (((hdf _ hmem).continuousAt (isOpen_Ioi.mem_nhds hmem)).tendsto.comp hratio))
  simp_rw [boltzmannKernel_def]
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hg))

private lemma tendsto_tiltedChannel_toReal {f df : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hdf : ContinuousOn df (Set.Ioi 0))
    {p : PMF X} (hp : IsStrictlyPositive p) {qSeq vSeq : ℕ → PMF X} {qBar : PMF X}
    (hqBar : IsStrictlyPositive qBar)
    (hq : ∀ xh : X, Tendsto (fun n ↦ (qSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal))
    (hv : ∀ xh : X, Tendsto (fun n ↦ (vSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal))
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (x xh : X) :
    Tendsto (fun n ↦ (tiltedChannel f df p (qSeq n) (vSeq n) d s₁ s₂ x xh).toReal) atTop
      (𝓝 (tiltedChannel f df p qBar qBar d s₁ s₂ x xh).toReal) := by
  have hZ : Tendsto (fun n ↦ partitionSum f df p (qSeq n) (vSeq n) d s₁ s₂ x) atTop
      (𝓝 (partitionSum f df p qBar qBar d s₁ s₂ x)) := by
    simp_rw [partitionSum_def]
    exact tendsto_finset_sum_nhds Finset.univ fun i _ ↦
      (hq i).mul (tendsto_boltzmannKernel hf hdf hp hqBar hv d s₁ s₂ x i)
  simp_rw [toReal_tiltedChannel_apply]
  exact ((hq xh).mul (tendsto_boltzmannKernel hf hdf hp hqBar hv d s₁ s₂ x xh)).div hZ
    (partitionSum_ne_zero f df p qBar qBar d s₁ s₂ x)

private lemma tendsto_expectedDistortion {p : PMF X} (d : X → X → ℝ)
    {QSeq : ℕ → X → PMF X} {QBar : X → PMF X}
    (hQ : ∀ x xh : X, Tendsto (fun n ↦ (QSeq n x xh).toReal) atTop (𝓝 (QBar x xh).toReal)) :
    Tendsto (fun n ↦ expectedDistortion p (QSeq n) d) atTop (𝓝 (expectedDistortion p QBar d)) := by
  simp_rw [expectedDistortion_def]
  exact tendsto_finset_sum_nhds Finset.univ fun x _ ↦ tendsto_finset_sum_nhds Finset.univ fun xh _ ↦
    (tendsto_const_nhds.mul (hQ x xh)).mul tendsto_const_nhds

private lemma tendsto_mutualInfo_of_pos {p : PMF X} {QSeq : ℕ → X → PMF X} {QBar : X → PMF X}
    (hQBar_pos : ∀ x xh : X, 0 < (QBar x xh).toReal)
    (hmBar_pos : IsStrictlyPositive (inducedMarginal p QBar))
    (hQ : ∀ x xh : X, Tendsto (fun n ↦ (QSeq n x xh).toReal) atTop (𝓝 (QBar x xh).toReal)) :
    Tendsto (fun n ↦ mutualInfo p (QSeq n)) atTop (𝓝 (mutualInfo p QBar)) := by
  have hm_tend : ∀ xh : X, Tendsto (fun n ↦ (inducedMarginal p (QSeq n) xh).toReal) atTop
      (𝓝 (inducedMarginal p QBar xh).toReal) := fun xh ↦ by
    simp_rw [toReal_inducedMarginal_apply]
    exact tendsto_finset_sum_nhds Finset.univ fun x _ ↦ tendsto_const_nhds.mul (hQ x xh)
  simp_rw [mutualInfo_def]
  refine tendsto_finset_sum_nhds Finset.univ fun x _ ↦
    tendsto_finset_sum_nhds Finset.univ fun xh _ ↦ (tendsto_const_nhds.mul (hQ x xh)).mul
      ((Real.continuousAt_log (div_ne_zero (hQBar_pos x xh).ne'
        (hmBar_pos.toReal_ne_zero xh))).tendsto.comp
        ((hQ x xh).div (hm_tend xh) (hmBar_pos.toReal_ne_zero xh)))

private lemma tendsto_discreteKLDiv_right_self {qSeq : ℕ → PMF X} {qBar : PMF X}
    (hqBar : IsStrictlyPositive qBar)
    (hq : ∀ xh : X, Tendsto (fun n ↦ (qSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) :
    Tendsto (fun n ↦ discreteKLDiv (fun xh ↦ (qBar xh).toReal) (fun xh ↦ (qSeq n xh).toReal))
      atTop (𝓝 0) := by
  rw [← discreteKLDiv_pmf_self qBar]; simp_rw [discreteKLDiv_eq_sum]
  refine tendsto_finset_sum_nhds Finset.univ fun xh _ ↦ tendsto_const_nhds.mul
    ((Real.continuousAt_log (div_ne_zero (hqBar.toReal_pos xh).ne'
      (hqBar.toReal_pos xh).ne')).tendsto.comp
      (tendsto_const_nhds.div (hq xh) (hqBar.toReal_pos xh).ne'))

omit [Fintype X] in
private lemma tendsto_v_of_ratio_tendsto_one {tqSeq vSeq : ℕ → PMF X} {qBar : PMF X}
    (hq1 : ∀ xh : X, Tendsto (fun n ↦ (tqSeq (n + 1) xh).toReal) atTop (𝓝 (qBar xh).toReal))
    (hratio : ∀ xh : X, Tendsto (fun n ↦ (tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal)
      atTop (𝓝 1)) (xh : X) :
    Tendsto (fun n ↦ (vSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal) := by
  have hdiv : Tendsto
      (fun n ↦ (tqSeq (n + 1) xh).toReal / ((tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal))
      atTop (𝓝 ((qBar xh).toReal / 1)) := (hq1 xh).div (hratio xh) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' (((hratio xh).eventually (lt_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_)
  have hqne : (tqSeq (n + 1) xh).toReal ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have hvne : (vSeq n xh).toReal ≠ 0 := fun h0 ↦ by simp [h0] at hn
  field_simp [hqne, hvne]

private lemma tendsto_sum_tail_zero {e : ℕ → ℝ} (hsumm : Summable e) :
    Tendsto (fun n ↦ ∑' k : ℕ, e (n + k)) atTop (𝓝 0) := by
  have hrew : (fun n : ℕ ↦ ∑' k : ℕ, e (n + k)) =
      fun n : ℕ ↦ (∑' k : ℕ, e k) - ∑ i ∈ Finset.range n, e i := funext fun n ↦ by
    have h := hsumm.sum_add_tsum_nat_add n
    have hcomm : (∑' k : ℕ, e (k + n)) = ∑' k : ℕ, e (n + k) := tsum_congr fun k ↦ by rw [add_comm]
    linarith
  rw [hrew]; simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' k : ℕ, e k)).sub hsumm.hasSum.tendsto_sum_nat

/-! ### Part A: Five-Point Inequality and Lyapunov Descent -/

section ApproxAltMin

/-- Five-point inequality for approximate alternating minimization with auxiliary sequence
$v^{(n)}$: the mismatch between $\tilde{q}^{(n+1)}$ and $v^{(n)}$ enters solely through the
non-negative Bregman residual $s_2 B_f(p_x; \tilde{q}^{(n+1)}, v^{(n)})$. -/
theorem approxAltMin_five_point_bound {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    {tqSeq vSeq : ℕ → PMF X} {tQSeq : ℕ → X → PMF X}
    (htq0 : IsStrictlyPositive (tqSeq 0)) (hvPos : ∀ n, IsStrictlyPositive (vSeq n))
    (htQ : ∀ n, tQSeq (n + 1) = tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ s₂)
    (htq : ∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1)))
    (QStar : X → PMF X) (n : ℕ) :
    let qStar := inducedMarginal p QStar
    lagrangianObj f p d s₁ s₂ (tQSeq (n + 1)) - lagrangianObj f p d s₁ s₂ QStar +
        discreteKLDiv (fun xh ↦ (tqSeq (n + 1) xh).toReal) (fun xh ↦ (tqSeq n xh).toReal) +
        s₂ * fBregmanDiv f df p qStar (vSeq n) ≤
      discreteKLDiv (fun xh ↦ (qStar xh).toReal) (fun xh ↦ (tqSeq n xh).toReal) -
        discreteKLDiv (fun xh ↦ (qStar xh).toReal) (fun xh ↦ (tqSeq (n + 1) xh).toReal) +
        s₂ * fBregmanDiv f df p (tqSeq (n + 1)) (vSeq n) := by
  dsimp only
  have htqPos := isStrictlyPositive_seq_of_rec htq0 htQ htq
  have hExpStar := doubleMinObj_eq_dualReducedObj_add df hf hf1 hcont0 p (tqSeq n) (vSeq n)
    (htqPos n) (hvPos n) d s₁ s₂ QStar
  have hExpNext := doubleMinObj_eq_dualReducedObj_add df hf hf1 hcont0 p (tqSeq n) (vSeq n)
    (htqPos n) (hvPos n) d s₁ s₂ (tQSeq (n + 1))
  rw [← htQ n] at hExpStar hExpNext; rw [← htq n] at hExpNext
  simp only [discreteKLDiv_pmf_self, mul_zero, Finset.sum_const_zero, add_zero] at hExpNext
  have h1 := doubleMinObj_eq_lagrangianObj_add_discreteKLDiv f p d s₁ s₂ QStar (tqSeq n) (htqPos n)
  have h2 := doubleMinObj_eq_lagrangianObj_add_discreteKLDiv f p d s₁ s₂ (tQSeq (n + 1))
    (tqSeq n) (htqPos n)
  have hsupp : ∀ x : X, (QStar x).support ⊆ (tQSeq (n + 1) x).support := fun x xh _ ↦ by
    rw [htQ n]
    exact ((tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ s₂ x).mem_support_iff xh).2
      ((tiltedChannel_row_isStrictlyPositive f df p (tqSeq n) (vSeq n) (htqPos n)
        d s₁ s₂ x).ne_zero xh)
  have hdpi := discreteKLDiv_inducedMarginal_le_sum_row p QStar (tQSeq (n + 1)) hsupp
  rw [← htq n] at h2 hdpi; linarith

private lemma approxAltMin_lyapunov_props {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    {tqSeq vSeq : ℕ → PMF X} {tQSeq : ℕ → X → PMF X}
    (htq0 : IsStrictlyPositive (tqSeq 0)) (hvPos : ∀ n, IsStrictlyPositive (vSeq n))
    (htQ : ∀ n, tQSeq (n + 1) = tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ s₂)
    (htq : ∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1)))
    (hsumm : Summable (fun n ↦ s₂ * fBregmanDiv f df p (tqSeq (n + 1)) (vSeq n)))
    {QRef : X → PMF X} (hfinRef : pmfCsiszarFDiv f p (inducedMarginal p QRef) ≠ ⊤)
    (hOptRef : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QRef ≤ lagrangianObj f p d s₁ s₂ Q) :
    let L : ℕ → ℝ := fun n ↦
      discreteKLDiv (fun xh ↦ (inducedMarginal p QRef xh).toReal) (fun xh ↦ (tqSeq n xh).toReal) +
        ∑' k : ℕ, s₂ * fBregmanDiv f df p (tqSeq (n + k + 1)) (vSeq (n + k))
    Antitone L ∧ (∀ n, 0 ≤ L n) ∧
      Tendsto (fun n ↦ lagrangianObj f p d s₁ s₂ (tQSeq (n + 1))) atTop
        (𝓝 (lagrangianObj f p d s₁ s₂ QRef)) ∧
      Tendsto (fun n ↦
          discreteKLDiv (fun xh ↦ (tqSeq (n + 1) xh).toReal) (fun xh ↦ (tqSeq n xh).toReal))
        atTop (𝓝 0) := by
  intro L
  have hf_cvx := convexOn_Ioi_of_isGeneratorSubgrad hsub
  have htqPos := isStrictlyPositive_seq_of_rec htq0 htQ htq
  let e : ℕ → ℝ := fun n ↦ s₂ * fBregmanDiv f df p (tqSeq (n + 1)) (vSeq n)
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦
    mul_nonneg hs₂ (fBregmanDiv_nonneg hsub hf1 hcont0 p (tqSeq (n + 1)) (vSeq n) hp (hvPos n)
      (pmfCsiszarFDiv_ne_top_of_pos hf_cvx hf1 hcont0 (htqPos (n + 1))))
  have hstep : ∀ n : ℕ,
      (lagrangianObj f p d s₁ s₂ (tQSeq (n + 1)) - lagrangianObj f p d s₁ s₂ QRef) +
        discreteKLDiv (fun xh ↦ (tqSeq (n + 1) xh).toReal) (fun xh ↦ (tqSeq n xh).toReal) ≤
        L n - L (n + 1) := fun n ↦ by
    have hsn : Summable (fun k : ℕ ↦ e (n + k)) := by
      simpa only [add_comm] using (summable_nat_add_iff n).mpr hsumm
    have htail : (∑' k : ℕ, e (n + k)) = e n + ∑' k : ℕ, e (n + 1 + k) := by
      rw [hsn.tsum_eq_zero_add, add_zero]; congr 1; exact tsum_congr fun k ↦ by congr 1; omega
    have h5 := approxAltMin_five_point_bound df hf_cvx hf1 hcont0 p d s₁ s₂ htq0 hvPos htQ htq
      QRef n
    have hbreg_ref := mul_nonneg hs₂ (fBregmanDiv_nonneg hsub hf1 hcont0 p
      (inducedMarginal p QRef) (vSeq n) hp (hvPos n) hfinRef)
    dsimp only [L, e] at h5 htail ⊢; linarith
  have hlag_nn : ∀ n : ℕ, 0 ≤ lagrangianObj f p d s₁ s₂ (tQSeq (n + 1)) -
      lagrangianObj f p d s₁ s₂ QRef := fun n ↦
    sub_nonneg.mpr (hOptRef (tQSeq (n + 1)) (by
      rw [← htq n]; exact pmfCsiszarFDiv_ne_top_of_pos hf_cvx hf1 hcont0 (htqPos (n + 1))))
  have hkl_nn : ∀ n : ℕ,
      0 ≤ discreteKLDiv (fun xh ↦ (tqSeq (n + 1) xh).toReal) (fun xh ↦ (tqSeq n xh).toReal) :=
    fun n ↦ discreteKLDiv_pmf_nonneg_of_pos (tqSeq (n + 1)) (tqSeq n) (htqPos n)
  have hanti : Antitone L :=
    antitone_nat_of_succ_le fun n ↦ by linarith [hstep n, hlag_nn n, hkl_nn n]
  have hL_nn : ∀ n : ℕ, 0 ≤ L n := fun n ↦
    add_nonneg (discreteKLDiv_pmf_nonneg_of_pos (inducedMarginal p QRef) (tqSeq n) (htqPos n))
      (tsum_nonneg fun k ↦ he_nn (n + k))
  have hL_diff : Tendsto (fun n ↦ L n - L (n + 1)) atTop (𝓝 0) := by
    have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hL_nn n⟩
    have hlim1 : Tendsto (fun n ↦ L (n + 1)) atTop (𝓝 (⨅ n, L n)) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_self] using hlim.sub hlim1
  refine ⟨hanti, hL_nn, ?_, squeeze_zero hkl_nn (fun n ↦ by linarith [hstep n, hlag_nn n]) hL_diff⟩
  simpa only [sub_add_cancel, zero_add] using
    (squeeze_zero hlag_nn (fun n ↦ by linarith [hstep n, hkl_nn n]) hL_diff).add
      (tendsto_const_nhds (x := lagrangianObj f p d s₁ s₂ QRef))

/-! ### Part B: Exact Alternating Minimization (Theorem 2, `man_v7_ISIT.tex:278-295`) -/

/-- Monotonic descent of `doubleMinObj` along an exact alternating minimization sequence
$(Q^{(n)}, q^{(n)})$ satisfying $Q^{(n+1)} = \mathrm{tiltedChannel}(q^{(n)}, q^{(n+1)})$ and
$q^{(n+1)} = Q^{(n+1)}_{\hat{x}}$. -/
theorem altMin_doubleMinObj_descent {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    {qSeq : ℕ → PMF X} {QSeq : ℕ → X → PMF X}
    (hq0 : IsStrictlyPositive (qSeq 0))
    (hQ : ∀ n, QSeq (n + 1) = tiltedChannel f df p (qSeq n) (qSeq (n + 1)) d s₁ s₂)
    (hq : ∀ n, qSeq (n + 1) = inducedMarginal p (QSeq (n + 1))) (n : ℕ)
    (hfin : pmfCsiszarFDiv f p (inducedMarginal p (QSeq n)) ≠ ⊤) :
    doubleMinObj f p d s₁ s₂ (QSeq (n + 1)) (qSeq (n + 1)) ≤
        doubleMinObj f p d s₁ s₂ (QSeq (n + 1)) (qSeq n) ∧
      doubleMinObj f p d s₁ s₂ (QSeq (n + 1)) (qSeq n) ≤
        doubleMinObj f p d s₁ s₂ (QSeq n) (qSeq n) := by
  have hqPos := isStrictlyPositive_seq_of_rec hq0 hQ hq
  refine ⟨?_, doubleMinObj_tiltedChannel_le hsub hf1 hcont0 hp (hqPos n) d s₁ hs₂
    (by rw [← hq n, hQ n]) (QSeq n) hfin⟩
  rw [hq n]; exact doubleMinObj_inducedMarginal_le f p d s₁ s₂ (QSeq (n + 1)) (qSeq n) (hqPos n)

/-- Five-point telescoping KL inequality for exact alternating minimization: for any reference
channel $Q^*$ with induced marginal $q^* = Q^*_{\hat{x}}$,
$\mathrm{lagrangianObj}(Q^{(n+1)}) - \mathrm{lagrangianObj}(Q^*) +
D_{\mathrm{KL}}(q^{(n+1)} \Vert q^{(n)}) + s_2 B_f(p_x; q^*, q^{(n+1)}) \le
D_{\mathrm{KL}}(q^* \Vert q^{(n)}) - D_{\mathrm{KL}}(q^* \Vert q^{(n+1)})$. -/
theorem altMin_five_point_bound {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    {qSeq : ℕ → PMF X} {QSeq : ℕ → X → PMF X}
    (hq0 : IsStrictlyPositive (qSeq 0))
    (hQ : ∀ n, QSeq (n + 1) = tiltedChannel f df p (qSeq n) (qSeq (n + 1)) d s₁ s₂)
    (hq : ∀ n, qSeq (n + 1) = inducedMarginal p (QSeq (n + 1)))
    (QStar : X → PMF X) (n : ℕ) :
    let qStar := inducedMarginal p QStar
    lagrangianObj f p d s₁ s₂ (QSeq (n + 1)) - lagrangianObj f p d s₁ s₂ QStar +
        discreteKLDiv (fun xh ↦ (qSeq (n + 1) xh).toReal) (fun xh ↦ (qSeq n xh).toReal) +
        s₂ * fBregmanDiv f df p qStar (qSeq (n + 1)) ≤
      discreteKLDiv (fun xh ↦ (qStar xh).toReal) (fun xh ↦ (qSeq n xh).toReal) -
        discreteKLDiv (fun xh ↦ (qStar xh).toReal) (fun xh ↦ (qSeq (n + 1) xh).toReal) := by
  have hqPos := isStrictlyPositive_seq_of_rec hq0 hQ hq
  simpa only [fBregmanDiv_self, mul_zero, add_zero] using
    approxAltMin_five_point_bound df hf hf1 hcont0 p d s₁ s₂ hq0 (fun k ↦ hqPos (k + 1)) hQ hq
      QStar n

/-- Non-increasing KL divergence $D_{\mathrm{KL}}(Q^*_{\hat{x}} \Vert q^{(n)})$ to an optimal
marginal along exact alternating minimization. -/
theorem altMin_klDivergence_antitone {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    {qSeq : ℕ → PMF X} {QSeq : ℕ → X → PMF X}
    (hq0 : IsStrictlyPositive (qSeq 0))
    (hQ : ∀ n, QSeq (n + 1) = tiltedChannel f df p (qSeq n) (qSeq (n + 1)) d s₁ s₂)
    (hq : ∀ n, qSeq (n + 1) = inducedMarginal p (QSeq (n + 1))) {QStar : X → PMF X}
    (hfinStar : pmfCsiszarFDiv f p (inducedMarginal p QStar) ≠ ⊤)
    (hOpt : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    Antitone (fun n ↦
      discreteKLDiv (fun xh ↦ (inducedMarginal p QStar xh).toReal)
        (fun xh ↦ (qSeq n xh).toReal)) := by
  have hqPos := isStrictlyPositive_seq_of_rec hq0 hQ hq
  simpa only [fBregmanDiv_self, mul_zero, tsum_zero, add_zero] using
    (approxAltMin_lyapunov_props hsub hf1 hcont0 hp d s₁ hs₂ hq0 (fun k ↦ hqPos (k + 1)) hQ hq
      (by simp only [fBregmanDiv_self, mul_zero]; exact summable_zero) hfinStar hOpt).1

/-- Objective convergence for exact alternating minimization:
$\mathrm{lagrangianObj}(Q^{(n+1)}) \to \mathrm{lagrangianObj}(Q^*)$ as $n \to \infty$. -/
theorem altMin_tendsto_lagrangianObj {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    {qSeq : ℕ → PMF X} {QSeq : ℕ → X → PMF X}
    (hq0 : IsStrictlyPositive (qSeq 0))
    (hQ : ∀ n, QSeq (n + 1) = tiltedChannel f df p (qSeq n) (qSeq (n + 1)) d s₁ s₂)
    (hq : ∀ n, qSeq (n + 1) = inducedMarginal p (QSeq (n + 1))) {QStar : X → PMF X}
    (hfinStar : pmfCsiszarFDiv f p (inducedMarginal p QStar) ≠ ⊤)
    (hOpt : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    Tendsto (fun n ↦ lagrangianObj f p d s₁ s₂ (QSeq (n + 1))) atTop
      (𝓝 (lagrangianObj f p d s₁ s₂ QStar)) := by
  have hqPos := isStrictlyPositive_seq_of_rec hq0 hQ hq
  exact (approxAltMin_lyapunov_props hsub hf1 hcont0 hp d s₁ hs₂ hq0 (fun k ↦ hqPos (k + 1)) hQ hq
    (by simp only [fBregmanDiv_self, mul_zero]; exact summable_zero) hfinStar hOpt).2.2.1

/-- Stepwise KL convergence for exact alternating minimization:
$D_{\mathrm{KL}}(q^{(n+1)} \Vert q^{(n)}) \to 0$ as $n \to \infty$. -/
theorem altMin_tendsto_step_klDivergence {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    {qSeq : ℕ → PMF X} {QSeq : ℕ → X → PMF X}
    (hq0 : IsStrictlyPositive (qSeq 0))
    (hQ : ∀ n, QSeq (n + 1) = tiltedChannel f df p (qSeq n) (qSeq (n + 1)) d s₁ s₂)
    (hq : ∀ n, qSeq (n + 1) = inducedMarginal p (QSeq (n + 1))) {QStar : X → PMF X}
    (hfinStar : pmfCsiszarFDiv f p (inducedMarginal p QStar) ≠ ⊤)
    (hOpt : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    Tendsto (fun n ↦
        discreteKLDiv (fun xh ↦ (qSeq (n + 1) xh).toReal) (fun xh ↦ (qSeq n xh).toReal))
      atTop (𝓝 0) := by
  have hqPos := isStrictlyPositive_seq_of_rec hq0 hQ hq
  exact (approxAltMin_lyapunov_props hsub hf1 hcont0 hp d s₁ hs₂ hq0 (fun k ↦ hqPos (k + 1)) hQ hq
    (by simp only [fBregmanDiv_self, mul_zero]; exact summable_zero) hfinStar hOpt).2.2.2

/-! ### Part C: Full Convergence of Exact & Approximate Alternating Minimization -/

private lemma approxAltMin_tendsto_rdpf_of_summable_scaled {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf : ContinuousOn f (Set.Ioi 0)) (hdf : ContinuousOn df (Set.Ioi 0))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {tqSeq vSeq : ℕ → PMF X} {tQSeq : ℕ → X → PMF X}
    (htq0 : IsStrictlyPositive (tqSeq 0)) (hvPos : ∀ n, IsStrictlyPositive (vSeq n))
    (htQ : ∀ n, tQSeq (n + 1) = tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ s₂)
    (htq : ∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1)))
    (hsumm : Summable (fun n ↦ s₂ * fBregmanDiv f df p (tqSeq (n + 1)) (vSeq n)))
    (hratio : ∀ xh : X,
      Tendsto (fun n ↦ (tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal) atTop (𝓝 1))
    {QStar : X → PMF X} (hqStar : IsStrictlyPositive (inducedMarginal p QStar))
    (hOpt : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    ∃ qBar : PMF X, IsStrictlyPositive qBar ∧
      let QBar := tiltedChannel f df p qBar qBar d s₁ s₂
      let D_s := expectedDistortion p QBar d
      let P_s := (pmfCsiszarFDiv f p qBar).toReal
      inducedMarginal p QBar = qBar ∧ fRdpf p d f D_s P_s = mutualInfo p QBar ∧
        (∀ xh : X, Tendsto (fun n ↦ (tqSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) ∧
        (∀ xh : X, Tendsto (fun n ↦ (vSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) ∧
        Tendsto (fun n ↦ expectedDistortion p (tQSeq (n + 1)) d) atTop (𝓝 D_s) ∧
        Tendsto (fun n ↦ (pmfCsiszarFDiv f p (inducedMarginal p (tQSeq (n + 1)))).toReal)
          atTop (𝓝 P_s) ∧
        Tendsto (fun n ↦ mutualInfo p (tQSeq (n + 1))) atTop (𝓝 (fRdpf p d f D_s P_s)) := by
  have hf_cvx := convexOn_Ioi_of_isGeneratorSubgrad hsub
  have hfinStar := pmfCsiszarFDiv_ne_top_of_pos hf_cvx hf1 hcont0 (p := p) hqStar
  have htqPos := isStrictlyPositive_seq_of_rec htq0 htQ htq
  have he_nn : ∀ n, 0 ≤ s₂ * fBregmanDiv f df p (tqSeq (n + 1)) (vSeq n) := fun n ↦
    mul_nonneg hs₂ (fBregmanDiv_nonneg hsub hf1 hcont0 p (tqSeq (n + 1)) (vSeq n) hp (hvPos n)
      (pmfCsiszarFDiv_ne_top_of_pos hf_cvx hf1 hcont0 (htqPos (n + 1))))
  have htail_nn : ∀ n, 0 ≤ ∑' k : ℕ, s₂ * fBregmanDiv f df p (tqSeq (n + k + 1)) (vSeq (n + k)) :=
    fun n ↦ tsum_nonneg fun k ↦ he_nn (n + k)
  have ⟨hantiStar, _, hlag_tend, hstep_tend⟩ := approxAltMin_lyapunov_props hsub hf1 hcont0 hp d s₁
    hs₂ htq0 hvPos htQ htq hsumm hfinStar hOpt
  set C := discreteKLDiv (fun xh ↦ (inducedMarginal p QStar xh).toReal)
      (fun xh ↦ (tqSeq 0 xh).toReal) +
    ∑' k : ℕ, s₂ * fBregmanDiv f df p (tqSeq (0 + k + 1)) (vSeq (0 + k))
  have hlb : ∀ n x, (inducedMarginal p QStar x).toReal *
      Real.exp (-(C + 1) / (inducedMarginal p QStar x).toReal) ≤ (tqSeq n x).toReal := fun n x ↦
    toReal_ge_of_discreteKLDiv_le hqStar (htqPos n) (by
      have hle := hantiStar (Nat.zero_le n); dsimp only at hle; linarith [htail_nn n]) x
  obtain ⟨φ, qBar, hφ, hqBar, hq_sub⟩ := exists_subseq_tendsto_pmf
    (fun x ↦ mul_pos (hqStar.toReal_pos x) (Real.exp_pos _)) hlb
  have hq1_sub : ∀ xh : X,
      Tendsto (fun k ↦ (tqSeq (φ k + 1) xh).toReal) atTop (𝓝 (qBar xh).toReal) := fun xh ↦ by
    have hdiff : Tendsto (fun k ↦ (tqSeq (φ k + 1) xh).toReal - (tqSeq (φ k) xh).toReal)
        atTop (𝓝 0) :=
      (tendsto_sub_zero_of_discreteKLDiv_tendsto_zero htqPos hstep_tend xh).comp hφ.tendsto_atTop
    simpa only [sub_add_cancel, zero_add] using hdiff.add (hq_sub xh)
  have hv_sub : ∀ xh : X,
      Tendsto (fun k ↦ (vSeq (φ k) xh).toReal) atTop (𝓝 (qBar xh).toReal) := fun xh ↦ by
    have hr : Tendsto (fun k ↦ (tqSeq (φ k + 1) xh).toReal / (vSeq (φ k) xh).toReal)
        atTop (𝓝 1) := (hratio xh).comp hφ.tendsto_atTop
    have hdiv : Tendsto (fun k ↦ (tqSeq (φ k + 1) xh).toReal /
        ((tqSeq (φ k + 1) xh).toReal / (vSeq (φ k) xh).toReal)) atTop (𝓝 ((qBar xh).toReal / 1)) :=
      (hq1_sub xh).div hr one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr' (Filter.Eventually.of_forall fun k ↦ by
      field_simp [(htqPos (φ k + 1)).toReal_ne_zero xh, (hvPos (φ k)).toReal_ne_zero xh])
  let QBar := tiltedChannel f df p qBar qBar d s₁ s₂
  have hQ_sub : ∀ x xh : X,
      Tendsto (fun k ↦ (tQSeq (φ k + 1) x xh).toReal) atTop (𝓝 (QBar x xh).toReal) := fun x xh ↦ by
    simpa only [← htQ] using tendsto_tiltedChannel_toReal hf hdf hp hqBar hq_sub hv_sub d s₁ s₂ x xh
  have hfp : inducedMarginal p QBar = qBar := by
    ext xh
    rw [← ENNReal.toReal_eq_toReal_iff' ((inducedMarginal p QBar).apply_ne_top xh)
      (qBar.apply_ne_top xh)]
    have hm_sub : Tendsto (fun k ↦ (inducedMarginal p (tQSeq (φ k + 1)) xh).toReal) atTop
        (𝓝 (inducedMarginal p QBar xh).toReal) := by
      simp_rw [toReal_inducedMarginal_apply]
      exact tendsto_finset_sum_nhds Finset.univ fun x _ ↦ tendsto_const_nhds.mul (hQ_sub x xh)
    simp_rw [← htq] at hm_sub; exact tendsto_nhds_unique hm_sub (hq1_sub xh)
  have hQBar_pos : ∀ x xh : X, 0 < (QBar x xh).toReal :=
    fun x xh ↦ tiltedChannel_pos f df p qBar qBar hqBar d s₁ s₂ x xh
  have hlag_sub : Tendsto (fun k ↦ lagrangianObj f p d s₁ s₂ (tQSeq (φ k + 1))) atTop
      (𝓝 (lagrangianObj f p d s₁ s₂ QBar)) := by
    simp_rw [lagrangianObj_def]
    have hP_sub : Tendsto
        (fun k ↦ (pmfCsiszarFDiv f p (inducedMarginal p (tQSeq (φ k + 1)))).toReal)
        atTop (𝓝 (pmfCsiszarFDiv f p (inducedMarginal p QBar)).toReal) := by
      rw [hfp]; simp_rw [← htq]
      exact tendsto_toReal_pmfCsiszarFDiv hf_cvx hf1 hcont0 hf hp (fun k ↦ htqPos (φ k + 1)) hqBar
        hq1_sub
    exact ((tendsto_const_nhds.mul (tendsto_expectedDistortion (p := p) d hQ_sub)).add
      (tendsto_const_nhds.mul hP_sub)).add
      (tendsto_mutualInfo_of_pos hQBar_pos (hfp ▸ hqBar) hQ_sub)
  have hOptBar : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QBar ≤ lagrangianObj f p d s₁ s₂ Q := fun Q hfin ↦
    (tendsto_nhds_unique hlag_sub (hlag_tend.comp hφ.tendsto_atTop)).le.trans (hOpt Q hfin)
  have ⟨hantiBar, hLBar_nn, _, _⟩ := approxAltMin_lyapunov_props hsub hf1 hcont0 hp d s₁ hs₂ htq0
    hvPos htQ htq hsumm (by rw [hfp]; exact pmfCsiszarFDiv_ne_top_of_pos hf_cvx hf1 hcont0 hqBar)
    hOptBar
  let LBar : ℕ → ℝ := fun n ↦
    discreteKLDiv (fun xh ↦ (qBar xh).toReal) (fun xh ↦ (tqSeq n xh).toReal) +
      ∑' k : ℕ, s₂ * fBregmanDiv f df p (tqSeq (n + k + 1)) (vSeq (n + k))
  have hLBar_zero : Tendsto LBar atTop (𝓝 0) :=
    tendsto_zero_of_antitone_subseq (by simpa only [hfp] using hantiBar)
      (by simpa only [hfp] using hLBar_nn) hφ (by
        have ht : Tendsto (fun k ↦ ∑' j : ℕ, s₂ *
            fBregmanDiv f df p (tqSeq (φ k + j + 1)) (vSeq (φ k + j))) atTop (𝓝 0) :=
          (tendsto_sum_tail_zero hsumm).comp hφ.tendsto_atTop
        simpa only [add_zero] using (tendsto_discreteKLDiv_right_self hqBar hq_sub).add ht)
  have hkl_zero : Tendsto (fun n ↦
      discreteKLDiv (fun xh ↦ (qBar xh).toReal) (fun xh ↦ (tqSeq n xh).toReal)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ discreteKLDiv_pmf_nonneg_of_pos qBar (tqSeq n) (htqPos n))
      (fun n ↦ by dsimp only [LBar]; linarith [htail_nn n]) hLBar_zero
  have htend_q : ∀ xh : X, Tendsto (fun n ↦ (tqSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal) :=
    fun xh ↦ by
      simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (qBar xh).toReal)).sub
        (tendsto_sub_zero_of_discreteKLDiv_tendsto_zero (rSeq := fun _ ↦ qBar) htqPos hkl_zero xh)
  have htend_q1 : ∀ xh : X,
      Tendsto (fun n ↦ (tqSeq (n + 1) xh).toReal) atTop (𝓝 (qBar xh).toReal) :=
    fun xh ↦ (htend_q xh).comp (tendsto_add_atTop_nat 1)
  have htend_v := tendsto_v_of_ratio_tendsto_one htend_q1 hratio
  have htend_Q : ∀ x xh : X,
      Tendsto (fun n ↦ (tQSeq (n + 1) x xh).toReal) atTop (𝓝 (QBar x xh).toReal) := fun x xh ↦ by
    simpa only [← htQ] using
      tendsto_tiltedChannel_toReal hf hdf hp hqBar htend_q htend_v d s₁ s₂ x xh
  have hRdpf : fRdpf p d f (expectedDistortion p QBar d) (pmfCsiszarFDiv f p qBar).toReal =
      mutualInfo p QBar :=
    (fRdpf_eq_doubleMinObj hs₁ hs₂ ENNReal.toReal_nonneg rfl
      (by rw [hfp, ENNReal.ofReal_toReal (pmfCsiszarFDiv_ne_top_of_pos hf_cvx hf1 hcont0 hqBar)])
      fun Q hQ' ↦ hOptBar Q (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((mem_fFeasibleSet_iff ..).mp hQ').2)).2.1
  refine ⟨qBar, hqBar, hfp, hRdpf, htend_q, htend_v, tendsto_expectedDistortion d htend_Q, ?_, ?_⟩
  · simp_rw [← htq]
    exact tendsto_toReal_pmfCsiszarFDiv hf_cvx hf1 hcont0 hf hp (fun n ↦ htqPos (n + 1)) hqBar
      htend_q1
  · rw [hRdpf]; exact tendsto_mutualInfo_of_pos hQBar_pos (hfp ▸ hqBar) htend_Q

/-- **Theorem 3 (Sufficiency under summable Bregman residuals)**: If the Bregman mismatch
residuals $B_f(p_x; \tilde{q}^{(n+1)}, v^{(n)})$ are summable and
$\tilde{q}^{(n+1)}(\hat{x}) / v^{(n)}(\hat{x}) \to 1$ for every $\hat{x}$, then the approximate
alternating minimization iterates converge unconditionally to a strictly positive optimal fixed
point $(\bar{q}, \bar{Q})$ with $(D(\tilde{Q}^{(n+1)}), P(\tilde{Q}^{(n+1)}),
I(p_x, \tilde{Q}^{(n+1)})) \to (D_s, P_s, R(D_s, P_s))$. -/
theorem approxAltMin_tendsto_rdpf_of_summable_bregman {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf : ContinuousOn f (Set.Ioi 0)) (hdf : ContinuousOn df (Set.Ioi 0))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {tqSeq vSeq : ℕ → PMF X} {tQSeq : ℕ → X → PMF X}
    (htq0 : IsStrictlyPositive (tqSeq 0)) (hvPos : ∀ n, IsStrictlyPositive (vSeq n))
    (htQ : ∀ n, tQSeq (n + 1) = tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ s₂)
    (htq : ∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1)))
    (hsumm : Summable (fun n ↦ fBregmanDiv f df p (tqSeq (n + 1)) (vSeq n)))
    (hratio : ∀ xh : X,
      Tendsto (fun n ↦ (tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal) atTop (𝓝 1))
    {QStar : X → PMF X} (hqStar : IsStrictlyPositive (inducedMarginal p QStar))
    (hOpt : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    ∃ qBar : PMF X, IsStrictlyPositive qBar ∧
      let QBar := tiltedChannel f df p qBar qBar d s₁ s₂
      let D_s := expectedDistortion p QBar d
      let P_s := (pmfCsiszarFDiv f p qBar).toReal
      inducedMarginal p QBar = qBar ∧
        fRdpf p d f D_s P_s = mutualInfo p QBar ∧
        (∀ xh : X, Tendsto (fun n ↦ (tqSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) ∧
        (∀ xh : X, Tendsto (fun n ↦ (vSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) ∧
        Tendsto (fun n ↦ expectedDistortion p (tQSeq (n + 1)) d) atTop (𝓝 D_s) ∧
        Tendsto (fun n ↦ (pmfCsiszarFDiv f p (inducedMarginal p (tQSeq (n + 1)))).toReal)
          atTop (𝓝 P_s) ∧
        Tendsto (fun n ↦ mutualInfo p (tQSeq (n + 1))) atTop (𝓝 (fRdpf p d f D_s P_s)) :=
  approxAltMin_tendsto_rdpf_of_summable_scaled hsub hf1 hcont0 hf hdf hp d hs₁ hs₂ htq0 hvPos htQ
    htq (hsumm.mul_left s₂) hratio hqStar hOpt

/-- **Theorem 2 (Exact Alternating Minimization)**: Starting from any strictly positive $q^{(0)}$,
the exact alternating minimization iterates $(q^{(n)}, Q^{(n+1)})$ converge unconditionally to a
strictly positive fixed point $\bar{q}$ and optimal tilted channel
$\bar{Q} = \mathrm{tiltedChannel}(\bar{q}, \bar{q})$ satisfying
$D(Q^{(n+1)}) \to D_s$, $P(Q^{(n+1)}) \to P_s$, and
$I(p_x, Q^{(n+1)}) \to R(D_s, P_s) = I(p_x, \bar{Q})$. -/
theorem altMin_tendsto_rdpf {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf : ContinuousOn f (Set.Ioi 0)) (hdf : ContinuousOn df (Set.Ioi 0))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {qSeq : ℕ → PMF X} {QSeq : ℕ → X → PMF X}
    (hq0 : IsStrictlyPositive (qSeq 0))
    (hQ : ∀ n, QSeq (n + 1) = tiltedChannel f df p (qSeq n) (qSeq (n + 1)) d s₁ s₂)
    (hq : ∀ n, qSeq (n + 1) = inducedMarginal p (QSeq (n + 1))) {QStar : X → PMF X}
    (hqStar : IsStrictlyPositive (inducedMarginal p QStar))
    (hOpt : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    ∃ qBar : PMF X, IsStrictlyPositive qBar ∧
      let QBar := tiltedChannel f df p qBar qBar d s₁ s₂
      let D_s := expectedDistortion p QBar d
      let P_s := (pmfCsiszarFDiv f p qBar).toReal
      inducedMarginal p QBar = qBar ∧
        fRdpf p d f D_s P_s = mutualInfo p QBar ∧
        (∀ xh : X, Tendsto (fun n ↦ (qSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) ∧
        Tendsto (fun n ↦ expectedDistortion p (QSeq (n + 1)) d) atTop (𝓝 D_s) ∧
        Tendsto (fun n ↦ (pmfCsiszarFDiv f p (inducedMarginal p (QSeq (n + 1)))).toReal)
          atTop (𝓝 P_s) ∧
        Tendsto (fun n ↦ mutualInfo p (QSeq (n + 1))) atTop (𝓝 (fRdpf p d f D_s P_s)) := by
  have hqPos := isStrictlyPositive_seq_of_rec hq0 hQ hq
  have hsumm : Summable (fun n ↦ fBregmanDiv f df p (qSeq (n + 1)) (qSeq (n + 1))) := by
    simp only [fBregmanDiv_self]; exact summable_zero
  have hratio : ∀ xh : X,
      Tendsto (fun n ↦ (qSeq (n + 1) xh).toReal / (qSeq (n + 1) xh).toReal) atTop (𝓝 1) := by
    intro xh
    have heq : (fun n ↦ (qSeq (n + 1) xh).toReal / (qSeq (n + 1) xh).toReal) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ div_self ((hqPos (n + 1)).toReal_ne_zero xh)
    rw [heq]; exact tendsto_const_nhds
  obtain ⟨qBar, hqBar, hfp, hRdpf, htq, _, hD, hP, hI⟩ :=
    approxAltMin_tendsto_rdpf_of_summable_bregman hsub hf1 hcont0 hf hdf hp d hs₁ hs₂ hq0
      (fun n ↦ hqPos (n + 1)) hQ hq hsumm hratio hqStar hOpt
  exact ⟨qBar, hqBar, hfp, hRdpf, htq, hD, hP, hI⟩

private lemma fBregmanDiv_le_sum_subgrad_bound {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q v : PMF X} (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive q)
    (hv : IsStrictlyPositive v) :
    fBregmanDiv f df p q v ≤
      ∑ xh : X, (|df ((p xh).toReal / (q xh).toReal)| + |df ((p xh).toReal / (v xh).toReal)|) *
        (p xh).toReal * |(q xh).toReal / (v xh).toReal - 1| := by
  have hf_cvx := convexOn_Ioi_of_isGeneratorSubgrad hsub
  rw [fBregmanDiv_def, toReal_pmfCsiszarFDiv_of_pos hf_cvx hf1 hcont0 hq,
    toReal_pmfCsiszarFDiv_of_pos hf_cvx hf1 hcont0 hv, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun xh _ ↦ ?_
  have hpx := hp.toReal_pos xh; have hqx := hq.toReal_pos xh; have hvx := hv.toReal_pos xh
  set u := (p xh).toReal / (q xh).toReal; set w := (p xh).toReal / (v xh).toReal
  have hlhs_eq : (q xh).toReal * f u - (v xh).toReal * f w -
      ((q xh).toReal - (v xh).toReal) * perceptionGradTerm f df p v xh =
      (q xh).toReal * (f u - f w - df w * (u - w)) := by
    rw [perceptionGradTerm_def]
    have h1 : (q xh).toReal * u = (p xh).toReal := mul_div_cancel₀ _ hqx.ne'
    have h2 : (v xh).toReal * w = (p xh).toReal := mul_div_cancel₀ _ hvx.ne'
    change (q xh).toReal * f u - (v xh).toReal * f w -
      ((q xh).toReal - (v xh).toReal) * (f w - w * df w) = _
    linear_combination df w * (h1 - h2)
  have hsub_uw : f u - f w ≤ df u * (u - w) := by
    linarith [(isGeneratorSubgrad_iff f df).mp hsub w (div_pos hpx hvx) u (div_pos hpx hqx)]
  have hq_uw : (q xh).toReal * (u - w) = -(p xh).toReal * ((q xh).toReal / (v xh).toReal - 1) := by
    dsimp [u, w]; field_simp [hqx.ne', hvx.ne']; ring
  rw [hlhs_eq]
  calc (q xh).toReal * (f u - f w - df w * (u - w))
      ≤ (df u - df w) * ((q xh).toReal * (u - w)) := by
        linarith [mul_le_mul_of_nonneg_left (show f u - f w - df w * (u - w) ≤
          (df u - df w) * (u - w) by linarith) hqx.le]
    _ ≤ |df u - df w| * |(q xh).toReal * (u - w)| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (|df u| + |df w|) * (p xh).toReal * |(q xh).toReal / (v xh).toReal - 1| := by
        rw [hq_uw, abs_mul, abs_neg, abs_of_pos hpx, mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_sub (df u) (df w)) (mul_nonneg hpx.le (abs_nonneg _))

omit [Fintype X] in
private lemma df_mono_of_isGeneratorSubgrad {f df : ℝ → ℝ} (hsub : IsGeneratorSubgrad f df)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : df u ≤ df v := by
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h1 := (isGeneratorSubgrad_iff f df).mp hsub v (hu.trans hlt) u hu
    have h2 := (isGeneratorSubgrad_iff f df).mp hsub u hu v (hu.trans hlt)
    nlinarith

omit [Fintype X] in
private lemma g_antitone_of_isGeneratorSubgrad {f df : ℝ → ℝ} (hsub : IsGeneratorSubgrad f df)
    {w u : ℝ} (hw : 0 < w) (hwu : w ≤ u) : f u - u * df u ≤ f w - w * df w := by
  have h1 := (isGeneratorSubgrad_iff f df).mp hsub w hw u (hw.trans_le hwu)
  have hdf := df_mono_of_isGeneratorSubgrad hsub hw hwu
  nlinarith

private lemma approxAltMin_eventually_ge_of_unbounded_df {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0)
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 < s₂) {tqSeq vSeq : ℕ → PMF X} {tQSeq : ℕ → X → PMF X}
    (htq0 : IsStrictlyPositive (tqSeq 0)) (hvPos : ∀ n, IsStrictlyPositive (vSeq n))
    (htQ : ∀ n, tQSeq (n + 1) = tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ s₂)
    (htq : ∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1)))
    {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, ∀ xh, |(tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal - 1| ≤ 1 / 5)
    (hunb : ∀ M : ℝ, ∃ t > 0, M < df t) :
    ∃ qMin > 0, ∀ n ≥ N₀, ∀ xh, qMin ≤ (tqSeq (n + 1) xh).toReal := by
  classical
  have htqPos := isStrictlyPositive_seq_of_rec htq0 htQ htq
  have hneX : (Finset.univ : Finset X).Nonempty := by
    obtain ⟨x, _⟩ := p.support_nonempty; exact ⟨x, Finset.mem_univ x⟩
  have hneX2 : (Finset.univ : Finset (X × X)).Nonempty := by
    obtain ⟨x, _⟩ := hneX; exact ⟨(x, x), Finset.mem_univ _⟩
  let pMin := Finset.univ.inf' hneX fun x ↦ (p x).toReal
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff hneX).mpr fun x _ ↦ hp.toReal_pos x
  have hpMin_le : ∀ x : X, pMin ≤ (p x).toReal := fun x ↦ Finset.inf'_le _ (Finset.mem_univ x)
  let dMin := Finset.univ.inf' hneX2 fun xy : X × X ↦ d xy.1 xy.2
  let dMax := Finset.univ.sup' hneX2 fun xy : X × X ↦ d xy.1 xy.2
  have hd_le : ∀ x y : X, d x y ≤ dMax := fun x y ↦
    Finset.le_sup' (f := fun xy : X × X ↦ d xy.1 xy.2) (Finset.mem_univ (x, y))
  have hd_ge : ∀ x y : X, dMin ≤ d x y := fun x y ↦
    Finset.inf'_le (f := fun xy : X × X ↦ d xy.1 xy.2) (Finset.mem_univ (x, y))
  let g : ℝ → ℝ := fun t ↦ f t - t * df t
  let C_d : ℝ := Real.exp (s₁ * (dMax - dMin))
  have hCd_ge1 : 1 ≤ C_d := Real.one_le_exp (mul_nonneg hs₁
    (by obtain ⟨x, _⟩ := hneX; linarith [hd_ge x x, hd_le x x]))
  have hCd_pos : 0 < C_d := lt_of_lt_of_le zero_lt_one hCd_ge1
  let ε : ℝ := 1 / (4 * C_d)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    rw [show ε = 1 / (4 * C_d) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hstep_ex : ∀ a > 0, ∃ a' > 0, a' < a ∧ a' ≤ 1 / 8 ∧
      s₁ * (dMax - dMin) + Real.log (1 / ε) ≤ s₂ * (g (1 / a) - g (1 / a')) := fun a ha ↦ by
    set B := g (1 / a) - (s₁ * (dMax - dMin) + Real.log (1 / ε)) / s₂
    obtain ⟨t, ht, hBt⟩ := hunb (-B)
    set T := max t (max (2 / a) 8)
    have hT8 : (8 : ℝ) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    have hT_ge_2a : 2 / a ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hT_pos : 0 < T := by linarith
    refine ⟨1 / T, by positivity, ?_, by rw [div_le_div_iff₀ hT_pos (by norm_num)]; linarith, ?_⟩
    · rw [div_lt_iff₀ hT_pos]; linarith [(div_le_iff₀ ha).mp hT_ge_2a]
    · have hgT : g (1 / (1 / T)) ≤ B := by
        rw [one_div_one_div]
        have hg_le : g t ≤ -df t := by
          linarith [(isGeneratorSubgrad_iff f df).mp hsub 1 zero_lt_one t ht]
        exact (g_antitone_of_isGeneratorSubgrad hsub ht (le_max_left _ _)).trans (by linarith)
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hgT (g (1 / a))) hs₂.le
      rwa [show g (1 / a) - B = (s₁ * (dMax - dMin) + Real.log (1 / ε)) / s₂ by dsimp [B]; ring,
        mul_div_cancel₀ _ hs₂.ne'] at hmul
  let nextTau : ℝ → ℝ := fun a ↦ if ha : 0 < a then Classical.choose (hstep_ex a ha) else 1
  let τ : ℕ → ℝ := fun k ↦ nextTau^[k] 1
  have hτ_pos : ∀ k, 0 < τ k := Nat.rec zero_lt_one fun k ih ↦ by
    dsimp only [τ]; rw [Function.iterate_succ_apply']; dsimp only [nextTau]
    rw [dite_eq_left_of_eq_true (eq_true ih)]; exact (Classical.choose_spec (hstep_ex (τ k) ih)).1
  have hτ_step : ∀ k, τ (k + 1) < τ k ∧ τ (k + 1) ≤ 1 / 8 ∧
      s₁ * (dMax - dMin) + Real.log (1 / ε) ≤ s₂ * (g (1 / τ k) - g (1 / τ (k + 1))) := fun k ↦ by
    dsimp only [τ]; rw [Function.iterate_succ_apply']; dsimp only [nextTau]
    rw [dite_eq_left_of_eq_true (eq_true (hτ_pos k))]
    exact (Classical.choose_spec (hstep_ex (τ k) (hτ_pos k))).2
  have hτ_anti : StrictAnti τ := strictAnti_nat_of_succ_lt fun k ↦ (hτ_step k).1
  let K : ℕ := Fintype.card X
  let m : ℕ → ℝ := fun n ↦ Finset.univ.inf' hneX fun j ↦ (tqSeq n j).toReal / (p j).toReal
  have hm_pos : ∀ n, 0 < m n := fun n ↦
    (Finset.lt_inf'_iff hneX).mpr fun j _ ↦ div_pos ((htqPos n).toReal_pos j) (hp.toReal_pos j)
  have hstep_m : ∀ n ≥ N₀, m (n + 1) < (4 / 5 : ℝ) * τ K → m n < m (n + 1) := by
    intro n hn hm_lt
    let r : X → ℝ := fun j ↦ (vSeq n j).toReal / (p j).toReal
    have hr_pos : ∀ j, 0 < r j := fun j ↦ div_pos ((hvPos n).toReal_pos j) (hp.toReal_pos j)
    have hq_le_v : ∀ j, (tqSeq (n + 1) j).toReal ≤ (5 / 4 : ℝ) * (vSeq n j).toReal := fun j ↦
      (div_le_iff₀ ((hvPos n).toReal_pos j)).mp (by linarith [(abs_le.mp (hN₀ n hn j)).2])
    have hv_le_q : ∀ j, (vSeq n j).toReal ≤ (5 / 4 : ℝ) * (tqSeq (n + 1) j).toReal := fun j ↦ by
      have h1 : 4 / 5 ≤ (tqSeq (n + 1) j).toReal / (vSeq n j).toReal := by
        linarith [(abs_le.mp (hN₀ n hn j)).1]
      linarith [(le_div_iff₀ ((hvPos n).toReal_pos j)).mp h1]
    obtain ⟨i_min, _, hi_min⟩ :=
      Finset.exists_mem_eq_inf' hneX fun j ↦ (tqSeq (n + 1) j).toReal / (p j).toReal
    have hri_min_le : r i_min ≤ (5 / 4 : ℝ) * m (n + 1) := by
      dsimp only [r, m]; rw [hi_min, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hv_le_q i_min) (hp.toReal_pos i_min).le
    have hri_min_lt : r i_min < τ K := by linarith
    have hgap : ∃ k : Fin K, ∀ j : X, r j < τ (k + 1) ∨ τ k ≤ r j := by
      by_contra hall; push Not at hall
      choose φ hφ using hall
      have hφ_inj : Function.Injective φ := fun k₁ k₂ heq ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [(hφ k₁).1, (hφ k₂).2, heq ▸ (hφ k₁).1, hτ_anti.antitone (Nat.succ_le_of_lt hlt)]
        · linarith [(hφ k₂).1, (hφ k₁).2, heq ▸ (hφ k₁).2, hτ_anti.antitone (Nat.succ_le_of_lt hgt)]
      have hsub_er : Finset.image φ Finset.univ ⊆ Finset.univ.erase i_min := by
        intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
        linarith [(hφ k).1, h0 ▸ hri_min_lt, hτ_anti.antitone (Nat.succ_le_of_lt k.isLt)]
      have hcard := Finset.card_le_card hsub_er
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ i_min), Finset.card_univ] at hcard
      have hK_pos : 0 < K := Fintype.card_pos_iff.mpr ⟨i_min⟩
      omega
    obtain ⟨k, hk_gap⟩ := hgap
    let S : Finset X := Finset.univ.filter fun j ↦ r j < τ (k + 1)
    let L : Finset X := Finset.univ.filter fun j ↦ τ k ≤ r j
    have hdisj : Disjoint S L := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
      not_lt.mpr (le_trans (hτ_step k).1.le h2) h1
    have hunion : S ∪ L = Finset.univ := by
      ext j; simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact hk_gap j
    have hS_ne : S.Nonempty := ⟨i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le hri_min_lt (hτ_anti.antitone (Nat.succ_le_of_lt k.isLt))⟩⟩
    let A : X → X → ℝ := fun x j ↦ boltzmannKernel f df p (vSeq n) d s₁ s₂ x j
    let Z : X → ℝ := fun x ↦ partitionSum f df p (tqSeq n) (vSeq n) d s₁ s₂ x
    have hA_ratio : ∀ x i j, A x j / A x i =
        Real.exp (s₁ * (d x i - d x j) + s₂ * (g (1 / r i) - g (1 / r j))) := fun x i j ↦ by
      have hri : 1 / r i = (p i).toReal / (vSeq n i).toReal := by
        dsimp [r]; field_simp [(hp.toReal_pos i).ne', ((hvPos n).toReal_pos i).ne']
      have hrj : 1 / r j = (p j).toReal / (vSeq n j).toReal := by
        dsimp [r]; field_simp [(hp.toReal_pos j).ne', ((hvPos n).toReal_pos j).ne']
      simp only [A, boltzmannKernel_def, ← Real.exp_sub, perceptionGradTerm_def, hri, hrj, g]
      congr 1; ring
    have hA_gap : ∀ x, ∀ i ∈ S, ∀ j ∈ L, A x j ≤ ε * A x i := fun x i hi j hj ↦ by
      have hgi := g_antitone_of_isGeneratorSubgrad hsub (one_div_pos.mpr (hτ_pos (k + 1)))
        (one_div_le_one_div_of_le (hr_pos i) (Finset.mem_filter.mp hi).2.le)
      have hgj := g_antitone_of_isGeneratorSubgrad hsub (one_div_pos.mpr (hr_pos j))
        (one_div_le_one_div_of_le (hτ_pos k) (Finset.mem_filter.mp hj).2)
      have hd1 : s₁ * (d x i - d x j) ≤ s₁ * (dMax - dMin) :=
        mul_le_mul_of_nonneg_left (by linarith [hd_le x i, hd_ge x j]) hs₁
      have hlog : -Real.log (1 / ε) = Real.log ε := by rw [one_div, Real.log_inv, neg_neg]
      have hexp : s₁ * (d x i - d x j) + s₂ * (g (1 / r i) - g (1 / r j)) ≤ Real.log ε := by
        dsimp only [g] at hgi hgj ⊢; nlinarith [(hτ_step k).2.2]
      exact (div_le_iff₀ (boltzmannKernel_pos ..)).mp
        (by rw [hA_ratio]; exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_log hε_pos))
    let S_n := ∑ j ∈ S, (tqSeq n j).toReal
    have hS_n_nn : 0 ≤ S_n := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hL_le1 : ∑ ℓ ∈ L, (tqSeq n ℓ).toReal ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (PMF.sum_toReal_eq_one _)
    have hS_next_lt : ∑ j ∈ S, (tqSeq (n + 1) j).toReal < 1 / 4 := by
      have h1 : ∑ j ∈ S, (tqSeq (n + 1) j).toReal ≤ ∑ j ∈ S, (5 / 32 : ℝ) * (p j).toReal :=
        Finset.sum_le_sum fun j hj ↦ by
          have hvj : (vSeq n j).toReal = (p j).toReal * r j := by
            dsimp [r]; field_simp [(hp.toReal_pos j).ne']
          nlinarith [hq_le_v j, hp.toReal_pos j, (Finset.mem_filter.mp hj).2, (hτ_step k).2.1]
      have h2 : ∑ j ∈ S, (5 / 32 : ℝ) * (p j).toReal ≤ 5 / 32 :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
          mul_nonneg (by norm_num) ENNReal.toReal_nonneg).trans_eq
          (by rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one])
      linarith
    have hZ_eq : ∀ x, Z x = (∑ j ∈ S, (tqSeq n j).toReal * A x j) +
        ∑ ℓ ∈ L, (tqSeq n ℓ).toReal * A x ℓ := fun x ↦ by
      rw [show Z x = ∑ j ∈ S ∪ L, (tqSeq n j).toReal * A x j by
        rw [hunion]; exact partitionSum_def .., Finset.sum_union hdisj]
    have hV_le : ∀ x j, j ∈ S → ∑ ℓ ∈ L, (tqSeq n ℓ).toReal * A x ℓ ≤ ε * A x j := fun x j hj ↦
      (Finset.sum_le_sum fun ℓ hℓ ↦
        mul_le_mul_of_nonneg_left (hA_gap x j hj ℓ hℓ) ENNReal.toReal_nonneg).trans (by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left (mul_nonneg hε_pos.le (boltzmannKernel_pos ..).le) hL_le1)
    have hS_next_ge : S_n / (S_n + ε) ≤ ∑ j ∈ S, (tqSeq (n + 1) j).toReal := by
      have hrew : ∑ j ∈ S, (tqSeq (n + 1) j).toReal =
          ∑ x : X, (p x).toReal * ((∑ j ∈ S, (tqSeq n j).toReal * A x j) / Z x) := by
        calc _ = ∑ j ∈ S, ∑ x : X, (p x).toReal * ((tqSeq n j).toReal * A x j / Z x) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [htq n, htQ n, toReal_inducedMarginal_apply]
                exact Finset.sum_congr rfl fun x _ ↦ by simp only [toReal_tiltedChannel_apply, A, Z]
          _ = ∑ x : X, ∑ j ∈ S, (p x).toReal * ((tqSeq n j).toReal * A x j / Z x) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_div]
      rw [hrew, show S_n / (S_n + ε) = ∑ x : X, (p x).toReal * (S_n / (S_n + ε)) by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]]
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
        obtain ⟨j_min, hj_min, hminA⟩ := Finset.exists_min_image S (A x) hS_ne
        have hU_ge : S_n * A x j_min ≤ ∑ j ∈ S, (tqSeq n j).toReal * A x j := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hminA j hj) ENNReal.toReal_nonneg
        rw [div_le_div_iff₀ (by positivity) (partitionSum_pos ..)]
        change S_n * Z x ≤ _; rw [hZ_eq x]; nlinarith [hV_le x j_min hj_min]) ENNReal.toReal_nonneg
    have hS_n_lt : S_n < ε / 3 := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < S_n + ε)).mp
        (lt_of_le_of_lt hS_next_ge hS_next_lt)
      linarith
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ r hneX
    have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (hi₀_min i_min (Finset.mem_univ _))
        (lt_of_lt_of_le hri_min_lt (hτ_anti.antitone (Nat.succ_le_of_lt k.isLt)))⟩
    have hZ_le : ∀ x, Z x ≤ (1 / 2 : ℝ) * A x i₀ := fun x ↦ by
      have hU_le : ∑ j ∈ S, (tqSeq n j).toReal * A x j ≤ S_n * (C_d * A x i₀) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
          ENNReal.toReal_nonneg
        have hgj := g_antitone_of_isGeneratorSubgrad hsub (one_div_pos.mpr (hr_pos j))
          (one_div_le_one_div_of_le (hr_pos i₀) (hi₀_min j (Finset.mem_univ _)))
        have hd1 : s₁ * (d x i₀ - d x j) ≤ s₁ * (dMax - dMin) :=
          mul_le_mul_of_nonneg_left (by linarith [hd_le x i₀, hd_ge x j]) hs₁
        exact (div_le_iff₀ (boltzmannKernel_pos ..)).mp (by
          rw [hA_ratio]; exact Real.exp_le_exp.mpr (by dsimp only [g]; nlinarith))
      have hCd_Sn : S_n * C_d < 1 / 12 := by
        have h1 : (ε / 3) * C_d = 1 / 12 := by dsimp [ε]; field_simp [hCd_pos.ne']; ring
        nlinarith
      rw [hZ_eq x]
      nlinarith [hV_le x i₀ hi₀_S, boltzmannKernel_pos f df p (vSeq n) d s₁ s₂ x i₀]
    have hc_ge2 : (2 : ℝ) ≤ scalingFactor f df p (tqSeq n) (vSeq n) d s₁ s₂ i₀ := by
      rw [scalingFactor_def, show (2 : ℝ) = ∑ x : X, (p x).toReal * 2 by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]]
      exact Finset.sum_le_sum fun x _ ↦ by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (partitionSum_pos ..)).mpr (by linarith [hZ_le x])) ENNReal.toReal_nonneg
    have hq_dbl : 2 * (tqSeq n i₀).toReal ≤ (tqSeq (n + 1) i₀).toReal := by
      rw [htq n, htQ n, toReal_inducedMarginal_tiltedChannel]; nlinarith [(htqPos n).toReal_pos i₀]
    have hm_n_le : m n ≤ (tqSeq n i₀).toReal / (p i₀).toReal :=
      Finset.inf'_le _ (Finset.mem_univ i₀)
    have h1 : (tqSeq n i₀).toReal / (p i₀).toReal ≤ (5 / 8 : ℝ) * r i₀ := by
      dsimp only [r]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hq_le_v i₀]) (hp.toReal_pos i₀).le
    have h2 : r i₀ ≤ (5 / 4 : ℝ) * m (n + 1) :=
      (hi₀_min i_min (Finset.mem_univ _)).trans hri_min_le
    linarith [hm_pos (n + 1)]
  set δ := min (m N₀) ((4 / 5 : ℝ) * τ K)
  have hδ_pos : 0 < δ := lt_min (hm_pos N₀) (mul_pos (by norm_num) (hτ_pos K))
  have hm_ge : ∀ k : ℕ, δ ≤ m (N₀ + k) := Nat.rec (min_le_left _ _) fun k ih ↦ by
    by_cases hlt : m (N₀ + k + 1) < (4 / 5 : ℝ) * τ K
    · exact ih.trans (hstep_m (N₀ + k) (Nat.le_add_right N₀ k) hlt).le
    · exact (min_le_right _ _).trans (not_lt.mp hlt)
  refine ⟨pMin * δ, mul_pos hpMin_pos hδ_pos, fun n hn xh ↦ ?_⟩
  have hmn : δ ≤ m (n + 1) := by
    have heq : N₀ + (n + 1 - N₀) = n + 1 := by omega
    simpa only [heq] using hm_ge (n + 1 - N₀)
  exact (mul_le_mul (hpMin_le xh) hmn hδ_pos.le (hp.toReal_pos xh).le).trans
    ((le_div_iff₀' (hp.toReal_pos xh)).mp (Finset.inf'_le _ (Finset.mem_univ xh)))

/-- **Theorem 3 (Sufficiency under linear/geometric ratio convergence)**: If the ratio
$\tilde{q}^{(n+1)}(\hat{x}) / v^{(n)}(\hat{x})$ converges to $1$ at a geometric (linear) rate, then
the scaled Bregman residuals $s_2 B_f(p_x; \tilde{q}^{(n+1)}, v^{(n)})$ are summable and the
approximate alternating minimization iterates converge unconditionally to a globally optimal fixed
point $(\bar{q}, \bar{Q})$. -/
theorem approxAltMin_tendsto_rdpf_of_linear_ratio {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf : ContinuousOn f (Set.Ioi 0)) (hdf : ContinuousOn df (Set.Ioi 0))
    {p : PMF X} (hp : IsStrictlyPositive p) (d : X → X → ℝ) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {tqSeq vSeq : ℕ → PMF X} {tQSeq : ℕ → X → PMF X}
    (htq0 : IsStrictlyPositive (tqSeq 0)) (hvPos : ∀ n, IsStrictlyPositive (vSeq n))
    (htQ : ∀ n, tQSeq (n + 1) = tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ s₂)
    (htq : ∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1)))
    (hlin : ∃ C ≥ 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ n xh, |(tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal - 1| ≤ C * r ^ n)
    {QStar : X → PMF X} (hqStar : IsStrictlyPositive (inducedMarginal p QStar))
    (hOpt : ∀ Q, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    ∃ qBar : PMF X, IsStrictlyPositive qBar ∧
      let QBar := tiltedChannel f df p qBar qBar d s₁ s₂
      inducedMarginal p QBar = qBar ∧
        fRdpf p d f (expectedDistortion p QBar d) (pmfCsiszarFDiv f p qBar).toReal =
          mutualInfo p QBar ∧
        (∀ xh : X, Tendsto (fun n ↦ (tqSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) ∧
        (∀ xh : X, Tendsto (fun n ↦ (vSeq n xh).toReal) atTop (𝓝 (qBar xh).toReal)) ∧
        Tendsto (fun n ↦ expectedDistortion p (tQSeq (n + 1)) d) atTop
          (𝓝 (expectedDistortion p QBar d)) ∧
        Tendsto (fun n ↦ (pmfCsiszarFDiv f p (inducedMarginal p (tQSeq (n + 1)))).toReal)
          atTop (𝓝 (pmfCsiszarFDiv f p qBar).toReal) ∧
        Tendsto (fun n ↦ mutualInfo p (tQSeq (n + 1))) atTop
          (𝓝 (fRdpf p d f (expectedDistortion p QBar d) (pmfCsiszarFDiv f p qBar).toReal)) := by
  have hf_cvx := convexOn_Ioi_of_isGeneratorSubgrad hsub
  have htqPos := isStrictlyPositive_seq_of_rec htq0 htQ htq
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩ := hlin
  have hCr_tend : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  have hratio : ∀ xh : X,
      Tendsto (fun n ↦ (tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal) atTop (𝓝 1) := fun xh ↦ by
    have h0 := squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ hbound n xh) hCr_tend
    have h1 : Tendsto (fun n ↦ (tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal - 1) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h0)
    simpa only [sub_add_cancel, zero_add] using h1.add (tendsto_const_nhds (x := (1 : ℝ)))
  rcases hs₂.eq_or_lt with rfl | hs₂_pos
  · exact approxAltMin_tendsto_rdpf_of_summable_scaled hsub hf1 hcont0 hf hdf hp d hs₁ le_rfl htq0
      hvPos htQ htq (by simp only [zero_mul]; exact summable_zero) hratio hqStar hOpt
  have hneX : (Finset.univ : Finset X).Nonempty := by
    obtain ⟨x, _⟩ := p.support_nonempty; exact ⟨x, Finset.mem_univ x⟩
  set pMin := Finset.univ.inf' hneX fun x ↦ (p x).toReal
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff hneX).mpr fun x _ ↦ hp.toReal_pos x
  have hpMin_le : ∀ x : X, pMin ≤ (p x).toReal := fun x ↦ Finset.inf'_le _ (Finset.mem_univ x)
  have hsumm_of_bd : ∀ (N : ℕ) (M' : ℝ), 0 ≤ M' →
      (∀ n ≥ N, ∀ xh, |df ((p xh).toReal / (tqSeq (n + 1) xh).toReal)| ≤ M' ∧
        |df ((p xh).toReal / (vSeq n xh).toReal)| ≤ M') →
      Summable (fun n ↦ fBregmanDiv f df p (tqSeq (n + 1)) (vSeq n)) := fun N M' hM' hbd ↦ by
    refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
      (fun k ↦ fBregmanDiv_nonneg hsub hf1 hcont0 p (tqSeq (k + N + 1)) (vSeq (k + N)) hp
        (hvPos (k + N)) (pmfCsiszarFDiv_ne_top_of_pos hf_cvx hf1 hcont0 (htqPos (k + N + 1))))
      (fun k ↦ ?_)
      (((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * M' * C)).comp_injective
        (add_left_injective N)))
    have hn : N ≤ k + N := Nat.le_add_left N k
    calc fBregmanDiv f df p (tqSeq (k + N + 1)) (vSeq (k + N))
        ≤ ∑ xh : X, (2 * M') * (p xh).toReal * (C * r ^ (k + N)) :=
          (fBregmanDiv_le_sum_subgrad_bound hsub hf1 hcont0 hp (htqPos (k + N + 1))
            (hvPos (k + N))).trans (Finset.sum_le_sum fun xh _ ↦ mul_le_mul
              (mul_le_mul_of_nonneg_right (by linarith [(hbd _ hn xh).1, (hbd _ hn xh).2])
                ENNReal.toReal_nonneg)
              (hbound _ xh) (abs_nonneg _) (mul_nonneg (by positivity) ENNReal.toReal_nonneg))
      _ = (2 * M' * C) * r ^ (k + N) := by
          rw [show (∑ xh : X, (2 * M') * (p xh).toReal * (C * r ^ (k + N))) =
              (2 * M' * C * r ^ (k + N)) * ∑ xh : X, (p xh).toReal by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            PMF.sum_toReal_eq_one p, mul_one]
  have hsumm : Summable (fun n ↦ fBregmanDiv f df p (tqSeq (n + 1)) (vSeq n)) := by
    by_cases hbdd : ∃ M : ℝ, ∀ t ≥ pMin, df t ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      refine hsumm_of_bd 0 (max |df pMin| |M|) (le_trans (abs_nonneg _) (le_max_left _ _))
        fun n _ xh ↦ ?_
      have habs : ∀ t ≥ pMin, |df t| ≤ max |df pMin| |M| := fun t ht ↦ abs_le.mpr
        ⟨by linarith [df_mono_of_isGeneratorSubgrad hsub hpMin_pos ht, neg_abs_le (df pMin),
            le_max_left |df pMin| |M|],
         by linarith [hM t ht, le_abs_self M, le_max_right |df pMin| |M|]⟩
      exact ⟨habs _ ((hpMin_le xh).trans (le_div_self (hp.toReal_pos xh).le
          ((htqPos (n + 1)).toReal_pos xh) (pmf_toReal_le_one _ _))),
        habs _ ((hpMin_le xh).trans (le_div_self (hp.toReal_pos xh).le
          ((hvPos n).toReal_pos xh) (pmf_toReal_le_one _ _)))⟩
    · push Not at hbdd
      obtain ⟨N₀, hN₀_raw⟩ := eventually_atTop.mp (hCr_tend.eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)))
      have hN₀ : ∀ n ≥ N₀, ∀ xh, |(tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal - 1| ≤ 1 / 5 :=
        fun n hn xh ↦ (hbound n xh).trans (hN₀_raw n hn)
      obtain ⟨qMin, hqMin_pos, hqMin_le⟩ := approxAltMin_eventually_ge_of_unbounded_df hsub hf1 hp d
        hs₁ hs₂_pos htq0 hvPos htQ htq hN₀ fun M ↦ by
          obtain ⟨t, ht, hMt⟩ := hbdd M; exact ⟨t, lt_of_lt_of_le hpMin_pos ht, hMt⟩
      let I : Set ℝ := Set.Icc pMin (5 / (4 * qMin))
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
        (continuous_abs.comp_continuousOn
          (hdf.mono fun t ht ↦ lt_of_lt_of_le hpMin_pos ht.1))).bddAbove
      refine hsumm_of_bd N₀ (max M 0) (le_max_right M 0) fun n hn xh ↦ ?_
      have hM_bd : ∀ t ∈ I, |df t| ≤ max M 0 := fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left M 0)
      have hv_ge : (4 / 5 : ℝ) * qMin ≤ (vSeq n xh).toReal := by
        have h1 : (tqSeq (n + 1) xh).toReal / (vSeq n xh).toReal ≤ 5 / 4 := by
          linarith [(abs_le.mp (hN₀ n hn xh)).2]
        linarith [(div_le_iff₀ ((hvPos n).toReal_pos xh)).mp h1, hqMin_le n hn xh]
      refine ⟨hM_bd _ ⟨(hpMin_le xh).trans (le_div_self (hp.toReal_pos xh).le
          ((htqPos (n + 1)).toReal_pos xh) (pmf_toReal_le_one _ _)),
        (div_le_div₀ zero_le_one (pmf_toReal_le_one p xh) hqMin_pos (hqMin_le n hn xh)).trans
          (by rw [div_le_div_iff₀ hqMin_pos (by positivity)]; linarith)⟩,
        hM_bd _ ⟨(hpMin_le xh).trans (le_div_self (hp.toReal_pos xh).le
          ((hvPos n).toReal_pos xh) (pmf_toReal_le_one _ _)),
        (div_le_div₀ zero_le_one (pmf_toReal_le_one p xh) (by positivity) hv_ge).trans_eq
          (by field_simp [hqMin_pos.ne'])⟩⟩
  exact approxAltMin_tendsto_rdpf_of_summable_bregman hsub hf1 hcont0 hf hdf hp d hs₁ hs₂ htq0
    hvPos htQ htq hsumm hratio hqStar hOpt

omit [Fintype X] in
/-- Converse ratio property under Algorithm 1's approximation
$v[\tilde{q}^{(n)}] = \tilde{q}^{(n)}$: whenever $\tilde{q}^{(n)}$ converges to a strictly positive
limit $q^*$, the consecutive ratio $\tilde{q}^{(n+1)}(\hat{x}) / \tilde{q}^{(n)}(\hat{x})$
converges to $1$ for every $\hat{x}$. -/
theorem approxAltMin_ratio_tendsto_one_of_v_eq_q {tqSeq : ℕ → PMF X} {qStar : PMF X}
    (hqStar : IsStrictlyPositive qStar)
    (htend_q : ∀ xh : X, Tendsto (fun n ↦ (tqSeq n xh).toReal) atTop (𝓝 (qStar xh).toReal))
    (xh : X) :
    Tendsto (fun n ↦ (tqSeq (n + 1) xh).toReal / (tqSeq n xh).toReal) atTop (𝓝 1) := by
  have hdiv := ((htend_q xh).comp (tendsto_add_atTop_nat 1)).div (htend_q xh)
    (hqStar.toReal_ne_zero xh)
  rwa [div_self (hqStar.toReal_ne_zero xh)] at hdiv

/-! ### Strict-Interior Counterexamples to Literal Necessity in Theorem 3 at $s_2 = 0$ -/

private lemma boltzmannKernel_hamming_log9_zero (f df : ℝ → ℝ) (p v : PMF Bool) (x xh : Bool) :
    boltzmannKernel f df p v (@hammingDistortion Bool _) (Real.log 9) 0 x xh =
      if x = xh then 1 else 1 / 9 := by
  rw [boltzmannKernel_def, hammingDistortion_apply]
  split_ifs <;> simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 9)]

private lemma tiltedChannel_s2_zero_indep (f df : ℝ → ℝ) (p q v w : PMF X) (d : X → X → ℝ)
    (s₁ : ℝ) :
    tiltedChannel f df p q v d s₁ 0 = tiltedChannel f df p q w d s₁ 0 := by
  funext x; ext xh
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ xh) (PMF.apply_ne_top _ xh),
    toReal_tiltedChannel_apply, toReal_tiltedChannel_apply, partitionSum_def, partitionSum_def]
  simp only [boltzmannKernel_def, zero_mul]

private lemma thm3_bench_step_true (f df : ℝ → ℝ) (q v : PMF Bool) :
    let p := bernoulliPMF (3 / 20) (by norm_num) (by norm_num)
    let a := (q true).toReal
    (inducedMarginal p (tiltedChannel f df p q v (@hammingDistortion Bool _) (Real.log 9) 0)
        true).toReal - 1 / 16 = 9 * (a - 1 / 16) / ((8 * a + 1) * (9 - 8 * a)) := by
  intro p a
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := pmf_toReal_le_one q true
  have hqf : (q false).toReal = 1 - a := by
    have hsum := PMF.sum_toReal_eq_one q; rw [Fintype.sum_bool] at hsum; linarith
  have hZt : partitionSum f df p q v (@hammingDistortion Bool _) (Real.log 9) 0 true =
      (8 * a + 1) / 9 := by
    rw [partitionSum_def, Fintype.sum_bool]
    simp only [boltzmannKernel_hamming_log9_zero, ↓reduceIte, Bool.true_eq_false, hqf]; ring
  have hZf : partitionSum f df p q v (@hammingDistortion Bool _) (Real.log 9) 0 false =
      (9 - 8 * a) / 9 := by
    rw [partitionSum_def, Fintype.sum_bool]
    simp only [boltzmannKernel_hamming_log9_zero, ↓reduceIte, Bool.false_eq_true, hqf]; ring
  rw [toReal_inducedMarginal_apply, Fintype.sum_bool]
  simp only [toReal_tiltedChannel_apply, boltzmannKernel_hamming_log9_zero, ↓reduceIte,
    Bool.false_eq_true, hZt, hZf, p, toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]
  have hd1 : (8 * a + 1 : ℝ) ≠ 0 := by linarith
  have hd2 : (9 - 8 * a : ℝ) ≠ 0 := by linarith
  have h1 : (a * 1 / ((8 * a + 1) / 9)) * (8 * a + 1) = 9 * a := by
    rw [mul_one, div_div_eq_mul_div, div_mul_cancel₀ _ hd1]; ring
  have h2 : (a * (1 / 9) / ((9 - 8 * a) / 9)) * (9 - 8 * a) = a := by
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ hd2]; ring
  change (3 / 20 : ℝ) * (a * 1 / ((8 * a + 1) / 9)) +
      (1 - 3 / 20) * (a * (1 / 9) / ((9 - 8 * a) / 9)) - 1 / 16 = _
  rw [eq_div_iff (mul_ne_zero hd1 hd2)]
  linear_combination (3 / 20 : ℝ) * (9 - 8 * a) * h1 + (17 / 20 : ℝ) * (8 * a + 1) * h2

private lemma thm3_bench_fixedPoint_props :
    let p := bernoulliPMF (3 / 20) (by norm_num) (by norm_num)
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let df : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    let d := @hammingDistortion Bool _
    let s₁ := Real.log 9
    let qStar := bernoulliPMF (1 / 16) (by norm_num) (by norm_num)
    let QStar := tiltedChannel f df p qStar qStar d s₁ 0
    let D_s := expectedDistortion p QStar d
    let P_s := (pmfCsiszarFDiv f p (inducedMarginal p QStar)).toReal
    0 < s₁ ∧ inducedMarginal p QStar = qStar ∧ fRdpf p d f D_s P_s = mutualInfo p QStar ∧
      0 < D_s ∧ 0 < P_s ∧ 0 < fRdpf p d f D_s P_s := by
  intro p f df d s₁ qStar QStar D_s P_s
  have hs₁_pos : 0 < s₁ := Real.log_pos (by norm_num)
  have hsub : IsGeneratorSubgrad f df := (isGeneratorSubgrad_iff f df).mpr fun u _ v _ ↦ by
    dsimp [f, df]; nlinarith [sq_nonneg (u - v)]
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    ((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp : IsStrictlyPositive p := bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have hqS : IsStrictlyPositive qStar := bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have hZt : partitionSum f df p qStar qStar d s₁ 0 true = 1 / 6 := by
    rw [partitionSum_def, Fintype.sum_bool]
    simp only [d, s₁, boltzmannKernel_hamming_log9_zero, ↓reduceIte, Bool.true_eq_false, qStar,
      toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]; norm_num
  have hZf : partitionSum f df p qStar qStar d s₁ 0 false = 17 / 18 := by
    rw [partitionSum_def, Fintype.sum_bool]
    simp only [d, s₁, boltzmannKernel_hamming_log9_zero, ↓reduceIte, Bool.false_eq_true, qStar,
      toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]; norm_num
  have hc : ∀ xh : Bool, scalingFactor f df p qStar qStar d s₁ 0 xh ≤ 1 := fun xh ↦ by
    rw [scalingFactor_def, Fintype.sum_bool]
    cases xh <;> simp only [d, s₁, boltzmannKernel_hamming_log9_zero, ↓reduceIte,
      Bool.true_eq_false, Bool.false_eq_true, hZt, hZf, p, toReal_bernoulliPMF_true,
      toReal_bernoulliPMF_false] <;> norm_num
  obtain ⟨hfp, _, hRdpf⟩ := fRdpf_eq_mutualInfo_of_scalingFactor_le_one hsub (by norm_num) hcont0
    hp hqS d hs₁_pos.le le_rfl hc
  have hfp' : inducedMarginal p QStar = qStar := hfp
  have hDs : D_s = 1 / 10 := by
    dsimp only [D_s, QStar]
    simp only [expectedDistortion_def, Fintype.sum_bool, toReal_tiltedChannel_apply, d, s₁,
      boltzmannKernel_hamming_log9_zero, hammingDistortion_apply, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, hZt, hZf, p, qStar, toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]
    norm_num
  have hPs : P_s = 49 / 375 := by
    dsimp only [P_s]; rw [hfp', toReal_pmfCsiszarFDiv_of_pos
      (convexOn_Ioi_of_isGeneratorSubgrad hsub) (by norm_num) hcont0 hqS, Fintype.sum_bool]
    simp only [f, p, qStar, toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]; norm_num
  have hMI_pos : 0 < mutualInfo p QStar := by
    have hsplit : mutualInfo p QStar = (3 / 20 : ℝ) *
        discreteKLDiv (fun y ↦ (QStar true y).toReal) (fun y ↦ (qStar y).toReal) +
        (17 / 20 : ℝ) *
        discreteKLDiv (fun y ↦ (QStar false y).toReal) (fun y ↦ (qStar y).toReal) := by
      simp only [mutualInfo_def, discreteKLDiv_eq_sum, hfp', Fintype.sum_bool, p,
        toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]; ring
    have hkl_f := discreteKLDiv_pmf_nonneg_of_pos (QStar false) qStar hqS
    have hkl_t : 0 < discreteKLDiv (fun y ↦ (QStar true y).toReal) (fun y ↦ (qStar y).toReal) := by
      rw [discreteKLDiv_eq_sum, Fintype.sum_bool]
      simp only [QStar, toReal_tiltedChannel_apply, d, s₁, boltzmannKernel_hamming_log9_zero,
        ↓reduceIte, Bool.true_eq_false, hZt, qStar, toReal_bernoulliPMF_true,
        toReal_bernoulliPMF_false]
      have hlog : (3 : ℝ) * Real.log 6 + 5 * Real.log (2 / 3) = Real.log (256 / 9) := by
        rw [show (3 : ℝ) * Real.log 6 = Real.log (6 ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num,
          show (5 : ℝ) * Real.log (2 / 3) = Real.log ((2 / 3) ^ (5 : ℕ)) by
            rw [Real.log_pow]; norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
        congr 1; norm_num
      have h1 : (1 / 16 : ℝ) * 1 / (1 / 6) / (1 / 16) = 6 := by norm_num
      have h2 : (1 - 1 / 16 : ℝ) * (1 / 9) / (1 / 6) / (1 - 1 / 16) = 2 / 3 := by norm_num
      rw [h1, h2]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 256 / 9)]
    rw [hsplit]; nlinarith
  have hRdpf' : fRdpf p d f D_s P_s = mutualInfo p QStar := by
    dsimp only [D_s, P_s]; rw [hfp']; exact hRdpf
  exact ⟨hs₁_pos, hfp', hRdpf', by linarith, by linarith, by rw [hRdpf']; exact hMI_pos⟩

/-- Strict-interior counterexample to the literal necessity claim in Theorem 3 when
$s_1 = \log 9 > 0$ and $s_2 = 0 \in [0, s_{2,\max}]$: for the paper's benchmark $\mathrm{Ber}(3/20)$
source on `Bool` with Hamming distortion and $\chi^2$-divergence ($f(t) = (t - 1)^2$), at the exact
interior fixed point $q^* = \mathrm{Ber}(1/16)$ ($D_s = 1/10 > 0$, $P_s = 49/375 > 0$,
$R(D_s, P_s) > 0$), the approximate alternating minimization sequence with the explicit constant
functional $v(q) = \mathrm{Ber}(1/2)$ converges to $(D_s, P_s, R(D_s, P_s))$, while the ratio
$\tilde{q}^{(n+1)}(\mathrm{true}) / v^{(n)}(\mathrm{true}) = 1 / 8 \ne 1$ does not tend to $1$. -/
theorem thm3_counterexample_const_ratio_ne_one :
    let p : PMF Bool := bernoulliPMF (3 / 20) (by norm_num) (by norm_num)
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let df : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    let d := @hammingDistortion Bool _
    let s₁ : ℝ := Real.log 9
    let qStar : PMF Bool := bernoulliPMF (1 / 16) (by norm_num) (by norm_num)
    let v : PMF Bool → PMF Bool := fun _ ↦ bernoulliPMF (1 / 2) (by norm_num) (by norm_num)
    let tqSeq : ℕ → PMF Bool := fun _ ↦ qStar
    let vSeq : ℕ → PMF Bool := fun n ↦ v (tqSeq n)
    let tQSeq : ℕ → Bool → PMF Bool := fun _ ↦ tiltedChannel f df p qStar (v qStar) d s₁ 0
    let QStar : Bool → PMF Bool := tiltedChannel f df p qStar qStar d s₁ 0
    let D_s : ℝ := expectedDistortion p QStar d
    let P_s : ℝ := (pmfCsiszarFDiv f p (inducedMarginal p QStar)).toReal
    0 < s₁ ∧ 0 < D_s ∧ 0 < P_s ∧ 0 < fRdpf p d f D_s P_s ∧
      IsStrictlyPositive (tqSeq 0) ∧ (∀ n, IsStrictlyPositive (vSeq n)) ∧
      (∀ n, vSeq n = v (tqSeq n)) ∧
      (∀ n, tQSeq (n + 1) = tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ 0) ∧
      (∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1))) ∧
      fRdpf p d f D_s P_s = mutualInfo p QStar ∧
      Tendsto (fun n ↦ expectedDistortion p (tQSeq (n + 1)) d) atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ (pmfCsiszarFDiv f p (inducedMarginal p (tQSeq (n + 1)))).toReal)
        atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ mutualInfo p (tQSeq (n + 1))) atTop (𝓝 (fRdpf p d f D_s P_s)) ∧
      (∀ n, (tqSeq (n + 1) true).toReal / (vSeq n true).toReal = 1 / 8) ∧
      ¬ Tendsto (fun n ↦ (tqSeq (n + 1) true).toReal / (vSeq n true).toReal) atTop (𝓝 1) := by
  intro p f df d s₁ qStar v tqSeq vSeq tQSeq QStar D_s P_s
  obtain ⟨hs₁, hfp, hRdpf, hDs, hPs, hRpos⟩ := thm3_bench_fixedPoint_props
  have htQ_eq : ∀ n, tQSeq (n + 1) = QStar := fun _ ↦
    tiltedChannel_s2_zero_indep f df p qStar (v qStar) qStar d s₁
  have hratio : (qStar true).toReal / (v qStar true).toReal = 1 / 8 := by
    simp only [qStar, v, toReal_bernoulliPMF_true]; norm_num
  have hnot : ¬ Tendsto (fun _ : ℕ ↦ (qStar true).toReal / (v qStar true).toReal) atTop (𝓝 1) := by
    rw [hratio]; intro h
    have heq : (1 / 8 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at heq
  refine ⟨hs₁, hDs, hPs, hRpos, bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num),
    fun _ ↦ bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num), fun _ ↦ rfl, fun _ ↦ rfl,
    fun n ↦ by rw [htQ_eq n, hfp], hRdpf, ?_, ?_, ?_, fun _ ↦ hratio, hnot⟩
  · simp_rw [htQ_eq]; exact tendsto_const_nhds
  · simp_rw [htQ_eq]; exact tendsto_const_nhds
  · rw [hRdpf]; simp_rw [htQ_eq]; exact tendsto_const_nhds

/-- Strict-interior counterexample to the literal linear-rate necessity claim in Theorem 3 with an
explicit functional $v : \mathrm{PMF}\ \mathrm{Bool} \to \mathrm{PMF}\ \mathrm{Bool}$: at
$s_1 = \log 9 > 0$ and $s_2 = 0$, starting from $\tilde{q}^{(0)} = \mathrm{Ber}(1/2)$, the
iterates $\tilde{q}^{(n)}$ are strictly decreasing and injective, converging to the interior fixed
point $q^* = \mathrm{Ber}(1/16)$ ($D_s = 1/10 > 0$, $P_s = 49/375 > 0$, $R(D_s, P_s) > 0$), while
the functional choice $v^{(n)} = v(\tilde{q}^{(n)})$ yields
$\tilde{q}^{(n+1)}(\mathrm{true}) / v^{(n)}(\mathrm{true}) - 1 = 1 / (n + 2)^2 \to 0$ with no
geometric (linear) rate bound $C r^n$ ($C > 0, r \in (0, 1)$). -/
theorem thm3_counterexample_sublinear_ratio :
    let p : PMF Bool := bernoulliPMF (3 / 20) (by norm_num) (by norm_num)
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let df : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    let d := @hammingDistortion Bool _
    let s₁ : ℝ := Real.log 9
    let qStar : PMF Bool := bernoulliPMF (1 / 16) (by norm_num) (by norm_num)
    let tqSeq : ℕ → PMF Bool :=
      Nat.rec (bernoulliPMF (1 / 2) (by norm_num) (by norm_num))
        (fun _ q ↦ inducedMarginal p (tiltedChannel f df p q qStar d s₁ 0))
    let vSeq : ℕ → PMF Bool := fun n ↦
      bernoulliPMF ((tqSeq (n + 1) true).toReal / (1 + 1 / ((n : ℝ) + 2) ^ 2))
        (div_nonneg ENNReal.toReal_nonneg (by positivity))
        (div_le_one_of_le₀ (((ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq
          ENNReal.toReal_one).trans (le_add_of_nonneg_right (by positivity))) (by positivity))
    let tQSeq : ℕ → Bool → PMF Bool := fun n ↦ tiltedChannel f df p (tqSeq (n - 1)) (vSeq (n - 1))
      d s₁ 0
    let QStar : Bool → PMF Bool := tiltedChannel f df p qStar qStar d s₁ 0
    let D_s : ℝ := expectedDistortion p QStar d
    let P_s : ℝ := (pmfCsiszarFDiv f p (inducedMarginal p QStar)).toReal
    0 < s₁ ∧ 0 < D_s ∧ 0 < P_s ∧ 0 < fRdpf p d f D_s P_s ∧
      IsStrictlyPositive (tqSeq 0) ∧ (∀ n, IsStrictlyPositive (vSeq n)) ∧
      (∃ v : PMF Bool → PMF Bool, ∀ n, vSeq n = v (tqSeq n)) ∧
      (∀ n, tQSeq (n + 1) = tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ 0) ∧
      (∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1))) ∧
      fRdpf p d f D_s P_s = mutualInfo p QStar ∧
      Tendsto (fun n ↦ expectedDistortion p (tQSeq (n + 1)) d) atTop (𝓝 D_s) ∧
      Tendsto (fun n ↦ (pmfCsiszarFDiv f p (inducedMarginal p (tQSeq (n + 1)))).toReal)
        atTop (𝓝 P_s) ∧
      Tendsto (fun n ↦ mutualInfo p (tQSeq (n + 1))) atTop (𝓝 (fRdpf p d f D_s P_s)) ∧
      (∀ n, (tqSeq (n + 1) true).toReal / (vSeq n true).toReal - 1 = 1 / ((n : ℝ) + 2) ^ 2) ∧
      Tendsto (fun n ↦ (tqSeq (n + 1) true).toReal / (vSeq n true).toReal) atTop (𝓝 1) ∧
      ¬ ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ n : ℕ, |(tqSeq (n + 1) true).toReal / (vSeq n true).toReal - 1| ≤ C * r ^ n := by
  classical
  intro p f df d s₁ qStar tqSeq vSeq tQSeq QStar D_s P_s
  obtain ⟨hs₁, hfp, hRdpf, hDs, hPs, hRpos⟩ := thm3_bench_fixedPoint_props
  let a : ℕ → ℝ := fun n ↦ (tqSeq n true).toReal
  have ha_rec : ∀ n, a (n + 1) - 1 / 16 = 9 * (a n - 1 / 16) / ((8 * a n + 1) * (9 - 8 * a n)) :=
    fun n ↦ thm3_bench_step_true f df (tqSeq n) qStar
  have ha_bd : ∀ n, 1 / 16 < a n ∧ a n ≤ 1 / 2 := Nat.rec
    (by simp only [a, tqSeq, toReal_bernoulliPMF_true]; constructor <;> norm_num)
    fun n ⟨hlo, hhi⟩ ↦ by
      have hden : (11 : ℝ) ≤ (8 * a n + 1) * (9 - 8 * a n) := by nlinarith
      have hpos : 0 < a (n + 1) - 1 / 16 := by
        rw [ha_rec n]; exact div_pos (by linarith) (by linarith)
      have hle : a (n + 1) - 1 / 16 ≤ (9 / 11 : ℝ) * (a n - 1 / 16) := by
        rw [ha_rec n, div_le_iff₀ (by linarith)]; nlinarith
      exact ⟨by linarith, by linarith⟩
  have ha_step : ∀ n, a (n + 1) - 1 / 16 ≤ (9 / 11 : ℝ) * (a n - 1 / 16) := fun n ↦ by
    obtain ⟨hlo, hhi⟩ := ha_bd n
    have hden : (11 : ℝ) ≤ (8 * a n + 1) * (9 - 8 * a n) := by nlinarith
    rw [ha_rec n, div_le_iff₀ (by linarith)]; nlinarith
  have htq_inj : Function.Injective tqSeq := fun m n hmn ↦
    (strictAnti_nat_of_succ_lt (f := a) fun k ↦ by linarith [ha_step k, (ha_bd k).1]).injective
      (congrArg (fun q : PMF Bool ↦ (q true).toReal) hmn)
  have hv_func : ∃ v : PMF Bool → PMF Bool, ∀ n, vSeq n = v (tqSeq n) :=
    ⟨fun q ↦ if h : ∃ n, tqSeq n = q then vSeq (Classical.choose h) else qStar, fun n ↦ by
      have hex : ∃ m, tqSeq m = tqSeq n := ⟨n, rfl⟩
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg vSeq (htq_inj (Classical.choose_spec hex)).symm⟩
  have hvPos : ∀ n, IsStrictlyPositive (vSeq n) := fun n ↦
    bernoulliPMF_isStrictlyPositive (div_pos (by linarith [(ha_bd (n + 1)).1]) (by positivity))
      (lt_of_le_of_lt (div_le_self (by linarith [(ha_bd (n + 1)).1])
        (by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) ^ 2 by positivity]))
        (by linarith [(ha_bd (n + 1)).2]))
  have htq_rec : ∀ n, tqSeq (n + 1) = inducedMarginal p (tQSeq (n + 1)) := fun n ↦ by
    change inducedMarginal p (tiltedChannel f df p (tqSeq n) qStar d s₁ 0) =
      inducedMarginal p (tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ 0)
    rw [tiltedChannel_s2_zero_indep f df p (tqSeq n) qStar (vSeq n) d s₁]
  have ha_geom : ∀ n, a n - 1 / 16 ≤ (7 / 16 : ℝ) * (9 / 11 : ℝ) ^ n := Nat.rec
    (by simp only [a, tqSeq, toReal_bernoulliPMF_true, pow_zero, mul_one]; norm_num)
    fun n ih ↦ by rw [pow_succ]; linarith [ha_step n]
  have htq_tend : ∀ xh : Bool,
      Tendsto (fun n ↦ (tqSeq n xh).toReal) atTop (𝓝 (qStar xh).toReal) := by
    have hgeom : Tendsto (fun n : ℕ ↦ (7 / 16 : ℝ) * (9 / 11 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (7 / 16 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have ht : Tendsto a atTop (𝓝 (1 / 16 : ℝ)) := by
      simpa only [sub_add_cancel, zero_add] using
        (squeeze_zero (fun n ↦ by linarith [(ha_bd n).1]) ha_geom hgeom).add
          (tendsto_const_nhds (x := (1 / 16 : ℝ)))
    intro xh; cases xh
    · rw [show (fun n ↦ (tqSeq n false).toReal) = fun n ↦ 1 - a n from funext fun n ↦ by
        have hsum := PMF.sum_toReal_eq_one (tqSeq n); rw [Fintype.sum_bool] at hsum; linarith,
        show (qStar false).toReal = 1 - 1 / 16 by simp [qStar]]
      exact tendsto_const_nhds.sub ht
    · simpa only [qStar, toReal_bernoulliPMF_true] using ht
  have hpPos : IsStrictlyPositive p := bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have hqSPos : IsStrictlyPositive qStar :=
    bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have htQ_tend : ∀ x xh : Bool,
      Tendsto (fun n ↦ (tQSeq (n + 1) x xh).toReal) atTop (𝓝 (QStar x xh).toReal) := fun x xh ↦ by
    rw [show (fun n ↦ (tQSeq (n + 1) x xh).toReal) =
      fun n ↦ (tiltedChannel f df p (tqSeq n) qStar d s₁ 0 x xh).toReal from funext fun n ↦ by
        change (tiltedChannel f df p (tqSeq n) (vSeq n) d s₁ 0 x xh).toReal = _
        rw [tiltedChannel_s2_zero_indep f df p (tqSeq n) (vSeq n) qStar d s₁]]
    exact tendsto_tiltedChannel_toReal ((continuous_id.sub continuous_const).pow 2).continuousOn
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn hpPos hqSPos
      htq_tend (fun _ ↦ tendsto_const_nhds) d s₁ 0 x xh
  have hratio : ∀ n : ℕ,
      (tqSeq (n + 1) true).toReal / (vSeq n true).toReal - 1 = 1 / ((n : ℝ) + 2) ^ 2 := fun n ↦ by
    simp only [vSeq, toReal_bernoulliPMF_true]
    have ha_pos : 0 < a (n + 1) := by linarith [(ha_bd (n + 1)).1]
    have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 2) ^ 2 := by positivity
    change a (n + 1) / (a (n + 1) / (1 + 1 / ((n : ℝ) + 2) ^ 2)) - 1 = _
    field_simp [ha_pos.ne', hpos.ne']; ring
  have hrat_tend : Tendsto (fun n ↦ (tqSeq (n + 1) true).toReal / (vSeq n true).toReal)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp; push_cast; ring
    have hsq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using (h1.mul h1).congr fun n ↦ by rw [div_mul_div_comm, one_mul, sq]
    rw [show (fun n : ℕ ↦ (tqSeq (n + 1) true).toReal / (vSeq n true).toReal) =
      fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 2) ^ 2 from funext fun n ↦ by linarith [hratio n]]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hsq
  have hnot_lin : ¬ ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n : ℕ, |(tqSeq (n + 1) true).toReal / (vSeq n true).toReal - 1| ≤ C * r ^ n := by
    rintro ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩
    set b : ℝ := 1 / r - 1
    have hb_pos : 0 < b := sub_pos.mpr (one_lt_one_div hr0 hr1)
    obtain ⟨k, hk⟩ := exists_nat_gt (25 * C / b ^ 3)
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos (by positivity) (by positivity)) hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by intro h0; simp [h0] at hk_pos)
    have hstep := hbound (3 * k); rw [hratio (3 * k), abs_of_pos (by positivity)] at hstep
    have hbern : 1 + (k : ℝ) * b ≤ (1 / r) ^ k := by
      simpa only [b, add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b) k
    have hpow3 : ((k : ℝ) * b) ^ 3 ≤ (1 / r) ^ (3 * k) := by
      rw [mul_comm 3 k, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hmul := mul_le_mul_of_nonneg_right hstep
      (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / r) (3 * k))
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel hr0.ne', one_pow, mul_one,
      one_div_mul_eq_div] at hmul
    have h1 : (1 / r) ^ (3 * k) / ((3 * (k : ℝ) + 2) ^ 2) ≤ C := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmul
    have hprod_le : (k : ℝ) ^ 3 * b ^ 3 ≤ C * ((3 * (k : ℝ) + 2) ^ 2) := by
      rw [← mul_pow]; exact hpow3.trans ((div_le_iff₀ (by positivity)).mp h1)
    have hcube : (k : ℝ) ^ 3 * b ^ 3 ≤ 25 * C * (k : ℝ) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left
        (show (3 * (k : ℝ) + 2) ^ 2 ≤ 25 * (k : ℝ) ^ 2 by nlinarith) hC.le]
    have hlin_k : (k : ℝ) ≤ 25 * C / b ^ 3 := by
      rw [le_div_iff₀ (pow_pos hb_pos 3)]; nlinarith [sq_pos_of_pos hk_pos]
    linarith
  have hsub : IsGeneratorSubgrad f df := (isGeneratorSubgrad_iff f df).mpr fun u _ v _ ↦ by
    dsimp [f, df]; nlinarith [sq_nonneg (u - v)]
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    ((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htqPos := isStrictlyPositive_seq_of_rec
    (bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)) (fun _ ↦ rfl) htq_rec
  have hfp' : inducedMarginal p QStar = qStar := hfp
  refine ⟨hs₁, hDs, hPs, hRpos, bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num), hvPos,
    hv_func, fun _ ↦ rfl, htq_rec, hRdpf, tendsto_expectedDistortion d htQ_tend, ?_, ?_, hratio,
    hrat_tend, hnot_lin⟩
  · simp_rw [← htq_rec]; dsimp only [P_s]; rw [hfp']
    exact tendsto_toReal_pmfCsiszarFDiv (convexOn_Ioi_of_isGeneratorSubgrad hsub) (by norm_num)
      hcont0 ((continuous_id.sub continuous_const).pow 2).continuousOn hpPos
      (fun n ↦ htqPos (n + 1)) hqSPos fun xh ↦ (htq_tend xh).comp (tendsto_add_atTop_nat 1)
  · rw [hRdpf]
    exact tendsto_mutualInfo_of_pos (fun x xh ↦ tiltedChannel_pos f df p qStar qStar hqSPos d s₁ 0
      x xh) (hfp' ▸ hqSPos) htQ_tend

end ApproxAltMin

end Papers.arxiv_2305_04604

end
