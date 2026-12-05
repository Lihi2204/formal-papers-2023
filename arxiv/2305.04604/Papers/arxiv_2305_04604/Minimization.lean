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

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Papers.arxiv_2305_04604.FDivergenceAndRDPF

/-!
# Double Minimization, Reduced Dual, and KKT Optimality for `arXiv:2305.04604v1`

Formalization of the variational characterization in Section III of Giuseppe Serra, Photios A.
Stavrou, and Marios Kountouris, *Computation of Rate-Distortion-Perception Function under
$f$-Divergence Perception Constraints* (`arXiv:2305.04604v1`), proved under standard Lean axioms
on canonical `PMF X` and discrete channels `X → PMF X`:

- **Lemma 1** (`\label{lemma: Minimization_Conditions}`, `man_v7_ISIT.tex:230-251`):
  double-minimization representation (`fRdpf_eq_doubleMinObj`, `fRdpf_eq_sInf_doubleMinObj`),
  optimal marginal $q_{\hat{x}} = Q_{\hat{x}}$ (`doubleMinObj_inducedMarginal_le`,
  `doubleMinObj_eq_inducedMarginal_iff`), and optimal tilted channel $Q_{\hat{x}|x}$ over all
  finite-divergence channels (`doubleMinObj_eq_dualReducedObj_add`, `doubleMinObj_tiltedChannel_le`,
  `doubleMinObj_eq_tiltedChannel_iff`).
- **Corollary 1** (`\label{cor: Minimization Conditions}`, `man_v7_ISIT.tex:257-272`):
  reduced dual reformulation (`fRdpf_eq_dualReducedObj`, `fRdpf_eq_sInf_dualReducedObj`).
- **Lemma 2** (`\label{lemma: opt_condition_q}`, `man_v7_ISIT.tex:322-332`):
  Karush–Kuhn–Tucker optimality condition $c(\hat{x}) \le 1$ with equality on
  $\mathrm{supp}(q_{\hat{x}})$ (`scalingFactor_eq_one_of_le_one`,
  `lagrangianObj_tiltedChannel_le_of_scalingFactor_le_one`,
  `fRdpf_eq_mutualInfo_of_scalingFactor_le_one`, `scalingFactor_le_one_of_isMin`,
  `scalingFactor_le_one_iff_isMin`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Filter InformationTheory
open scoped BigOperators ENNReal NNReal Topology

variable {X : Type*} [Fintype X]

/-! ### Private Helpers -/

private lemma toReal_mix_apply {Y : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p₀ p₁ : PMF Y) (y : Y) :
    (p₀.mix hab p₁ y).toReal = (a : ℝ) * (p₀ y).toReal + (b : ℝ) * (p₁ y).toReal := by
  rw [PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₀.apply_ne_top y))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top y)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private lemma toReal_inducedMarginal_pos_of_joint_pos {Y : Type*} [Finite Y] {p : PMF Y}
    {Q : Y → PMF Y} {x xh : Y} (h : 0 < (p x).toReal * (Q x xh).toReal) :
    0 < (inducedMarginal p Q xh).toReal := by
  have : Fintype Y := Fintype.ofFinite Y
  rw [toReal_inducedMarginal_apply]
  exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (Q x' xh).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma discreteKLDiv_pmf_nonneg_of_pos {Y : Type*} [Fintype Y] (r q : PMF Y)
    (hq : IsStrictlyPositive q) :
    0 ≤ discreteKLDiv (fun y ↦ (r y).toReal) (fun y ↦ (q y).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one r) (PMF.sum_toReal_eq_one q) fun y hq0 ↦ absurd hq0 (hq.toReal_ne_zero y)

private lemma discreteKLDiv_pmf_self {Y : Type*} [Fintype Y] (q : PMF Y) :
    discreteKLDiv (fun y ↦ (q y).toReal) (fun y ↦ (q y).toReal) = 0 := by
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hq0 : (q y).toReal = 0 <;> simp [hq0, div_self]

private lemma discreteKLDiv_pmf_eq_zero_iff {Y : Type*} [Fintype Y] (r q : PMF Y)
    (hq : IsStrictlyPositive q) :
    discreteKLDiv (fun y ↦ (r y).toReal) (fun y ↦ (q y).toReal) = 0 ↔ r = q := by
  let Q : Y → PMF Y := fun _ ↦ r
  have hdom : (inducedMarginal r Q).support ⊆ q.support :=
    fun y _ ↦ (q.mem_support_iff y).2 (hq.ne_zero y)
  have hdec := jointKLDivergence_eq_mutualInfo_add_discreteKLDiv_of_pos r Q q hq
  have hiff := jointKLDivergence_eq_mutualInfo_iff r Q q hdom
  rw [inducedMarginal_constChannel, mutualInfo_constChannel, zero_add] at hdec
  rw [inducedMarginal_constChannel, mutualInfo_constChannel, hdec] at hiff
  exact hiff.trans eq_comm

private lemma sum_joint_linear_comb (p : PMF X) (Q' : X → PMF X)
    (d : X → X → ℝ) (g Z : X → ℝ) (s₁ s₂ : ℝ) :
    (∑ x : X, ∑ xh : X,
        (p x).toReal * (Q' x xh).toReal * (s₁ * d x xh + s₂ * g xh + Z x)) =
      s₁ * expectedDistortion p Q' d +
        s₂ * (∑ xh : X, (inducedMarginal p Q' xh).toReal * g xh) +
        ∑ x : X, (p x).toReal * Z x := by
  have hA :
      (∑ x : X, ∑ xh : X, (p x).toReal * (Q' x xh).toReal * (s₁ * d x xh + s₂ * g xh + Z x)) =
        s₁ * (∑ x : X, ∑ xh : X, (p x).toReal * (Q' x xh).toReal * d x xh) +
          s₂ * (∑ x : X, ∑ xh : X, (p x).toReal * (Q' x xh).toReal * g xh) +
          ∑ x : X, (∑ xh : X, (Q' x xh).toReal) * ((p x).toReal * Z x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmarg : (∑ x : X, ∑ xh : X, (p x).toReal * (Q' x xh).toReal * g xh) =
      ∑ xh : X, (inducedMarginal p Q' xh).toReal * g xh := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun xh _ ↦ by rw [toReal_inducedMarginal_apply, Finset.sum_mul]
  have hZ : (∑ x : X, (∑ xh : X, (Q' x xh).toReal) * ((p x).toReal * Z x)) =
      ∑ x : X, (p x).toReal * Z x :=
    Finset.sum_congr rfl fun x _ ↦ by rw [PMF.sum_toReal_eq_one (Q' x), one_mul]
  rw [hA, ← expectedDistortion_def, hmarg, hZ]

private lemma sum_joint_log_tiltedChannel_div (f df : ℝ → ℝ) (p q v : PMF X)
    (hq : IsStrictlyPositive q) (d : X → X → ℝ) (s₁ s₂ : ℝ) (Q' : X → PMF X) :
    (∑ x : X, ∑ xh : X, (p x).toReal * (Q' x xh).toReal *
        Real.log ((tiltedChannel f df p q v d s₁ s₂ x xh).toReal / (q xh).toReal)) =
      -s₁ * expectedDistortion p Q' d -
        s₂ * (∑ xh : X, (inducedMarginal p Q' xh).toReal * perceptionGradTerm f df p v xh) -
        ∑ x : X, (p x).toReal * Real.log (partitionSum f df p q v d s₁ s₂ x) := by
  have hlog : ∀ x xh : X,
      Real.log ((tiltedChannel f df p q v d s₁ s₂ x xh).toReal / (q xh).toReal) =
        (-s₁) * d x xh + (-s₂) * perceptionGradTerm f df p v xh +
          (-Real.log (partitionSum f df p q v d s₁ s₂ x)) := fun x xh ↦ by
    rw [toReal_tiltedChannel_apply, div_right_comm, mul_div_cancel_left₀ _ (hq.toReal_ne_zero xh),
      Real.log_div (boltzmannKernel_ne_zero f df p v d s₁ s₂ x xh)
        (partitionSum_ne_zero f df p q v d s₁ s₂ x), log_boltzmannKernel]; ring
  simp_rw [hlog, sum_joint_linear_comb, mul_neg, Finset.sum_neg_distrib]; ring

private lemma jointKLDivergence_eq_sum_row_add (f df : ℝ → ℝ) (p q v : PMF X)
    (hq : IsStrictlyPositive q) (d : X → X → ℝ) (s₁ s₂ : ℝ) (Q' : X → PMF X) :
    jointKLDivergence p Q' q =
      (∑ x : X, (p x).toReal *
          discreteKLDiv (fun xh ↦ (Q' x xh).toReal)
            (fun xh ↦ (tiltedChannel f df p q v d s₁ s₂ x xh).toReal)) +
        (∑ x : X, ∑ xh : X, (p x).toReal * (Q' x xh).toReal *
          Real.log ((tiltedChannel f df p q v d s₁ s₂ x xh).toReal / (q xh).toReal)) := by
  rw [jointKLDivergence_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun xh _ ↦ ?_
  by_cases hQ' : (Q' x xh).toReal = 0
  · simp [hQ']
  · have hQ'pos : 0 < (Q' x xh).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ')
    have hQpos := tiltedChannel_pos f df p q v hq d s₁ s₂ x xh
    have hqpos := hq.toReal_pos xh
    rw [← div_mul_div_cancel₀ (a := (Q' x xh).toReal) (c := (q xh).toReal) hQpos.ne',
      Real.log_mul (div_ne_zero hQ'pos.ne' hQpos.ne') (div_ne_zero hQpos.ne' hqpos.ne')]; ring

/-! ### Section 1: Tilted Channel and Scaling Factor Helpers -/

section TiltedChannelHelpers

/-- The $q$-weighted sum of the scaling factors equals $1$:
$\sum_{\hat{x}} q(\hat{x}) c(\hat{x}) = 1$. -/
theorem sum_mul_scalingFactor (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    ∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh = 1 := by
  have h := PMF.sum_toReal_eq_one (inducedMarginal p (tiltedChannel f df p q v d s₁ s₂))
  simpa only [toReal_inducedMarginal_tiltedChannel] using h

/-- If $q$ is strictly positive, every row of the tilted channel is strictly positive. -/
theorem tiltedChannel_row_isStrictlyPositive (f df : ℝ → ℝ) (p q v : PMF X)
    (hq : IsStrictlyPositive q) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x : X) :
    IsStrictlyPositive (tiltedChannel f df p q v d s₁ s₂ x) :=
  (isStrictlyPositive_iff _).mpr fun xh ↦
    (ENNReal.toReal_pos_iff.mp (tiltedChannel_pos f df p q v hq d s₁ s₂ x xh)).1

/-- If $q$ is strictly positive, the output marginal induced by the tilted channel is strictly
positive. -/
theorem inducedMarginal_tiltedChannel_isStrictlyPositive (f df : ℝ → ℝ) (p q v : PMF X)
    (hq : IsStrictlyPositive q) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    IsStrictlyPositive (inducedMarginal p (tiltedChannel f df p q v d s₁ s₂)) :=
  (isStrictlyPositive_iff _).mpr fun xh ↦
    (ENNReal.toReal_pos_iff.mp (by
      rw [toReal_inducedMarginal_tiltedChannel]
      exact mul_pos (hq.toReal_pos xh) (scalingFactor_pos f df p q v d s₁ s₂ xh))).1

end TiltedChannelHelpers

/-! ### Section 2: Double Minimization (Lemma 1) -/

section DoubleMinimization

/-- Decomposition of the double-minimization objective into the Lagrangian objective plus the
marginal KL divergence $D_{\mathrm{KL}}(Q_{\hat{x}} \Vert q)$ for strictly positive $q$. -/
theorem doubleMinObj_eq_lagrangianObj_add_discreteKLDiv (f : ℝ → ℝ) (p : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (Q : X → PMF X) (q : PMF X) (hq : IsStrictlyPositive q) :
    doubleMinObj f p d s₁ s₂ Q q =
      lagrangianObj f p d s₁ s₂ Q +
        discreteKLDiv (fun xh ↦ (inducedMarginal p Q xh).toReal) (fun xh ↦ (q xh).toReal) := by
  rw [doubleMinObj_def, lagrangianObj_def,
    jointKLDivergence_eq_mutualInfo_add_discreteKLDiv_of_pos p Q q hq]; ring

/-- For a fixed channel $Q$, the double-minimization objective is minimized over strictly positive
$q$ by the induced output marginal $Q_{\hat{x}}$. -/
theorem doubleMinObj_inducedMarginal_le (f : ℝ → ℝ) (p : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (Q : X → PMF X) (q : PMF X) (hq : IsStrictlyPositive q) :
    doubleMinObj f p d s₁ s₂ Q (inducedMarginal p Q) ≤ doubleMinObj f p d s₁ s₂ Q q := by
  rw [doubleMinObj_self, doubleMinObj_eq_lagrangianObj_add_discreteKLDiv f p d s₁ s₂ Q q hq]
  linarith [discreteKLDiv_pmf_nonneg_of_pos (inducedMarginal p Q) q hq]

/-- Uniqueness of the marginal minimizer $q = Q_{\hat{x}}$ for a fixed channel $Q$. -/
theorem doubleMinObj_eq_inducedMarginal_iff (f : ℝ → ℝ) (p : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (Q : X → PMF X) (q : PMF X) (hq : IsStrictlyPositive q) :
    doubleMinObj f p d s₁ s₂ Q q = doubleMinObj f p d s₁ s₂ Q (inducedMarginal p Q) ↔
      q = inducedMarginal p Q := by
  rw [doubleMinObj_self, doubleMinObj_eq_lagrangianObj_add_discreteKLDiv f p d s₁ s₂ Q q hq,
    add_eq_left, discreteKLDiv_pmf_eq_zero_iff _ _ hq, eq_comm]

/-- Lagrangian lower bound on mutual information for any feasible channel
$Q \in \mathcal{L}_{(D, P)}$ when $s_1 \ge 0$, $s_2 \ge 0$, and $P \ge 0$. -/
theorem lagrangianObj_sub_le_mutualInfo {f : ℝ → ℝ} {p : PMF X} {d : X → X → ℝ}
    {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P) {Q : X → PMF X}
    (hQ : Q ∈ fFeasibleSet p d f D P) :
    -s₁ * D - s₂ * P + lagrangianObj f p d s₁ s₂ Q ≤ mutualInfo p Q := by
  rw [mem_fFeasibleSet_iff] at hQ
  have hdiv : (pmfCsiszarFDiv f p (inducedMarginal p Q)).toReal ≤ P := by
    simpa only [ENNReal.toReal_ofReal hP] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ.2
  rw [lagrangianObj_def]
  linarith [mul_le_mul_of_nonneg_left hQ.1 hs₁, mul_le_mul_of_nonneg_left hdiv hs₂]

/-- Double-minimization representation of `fRdpf` at an optimal channel $Q^*$ minimizing
`lagrangianObj` over `fFeasibleSet`. -/
theorem fRdpf_eq_doubleMinObj {f : ℝ → ℝ} {p : PMF X} {d : X → X → ℝ}
    {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P) {QStar : X → PMF X}
    (hD : expectedDistortion p QStar d = D)
    (hP_eq : pmfCsiszarFDiv f p (inducedMarginal p QStar) = ENNReal.ofReal P)
    (hmin : ∀ Q ∈ fFeasibleSet p d f D P,
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    QStar ∈ fFeasibleSet p d f D P ∧ fRdpf p d f D P = mutualInfo p QStar ∧
      fRdpf p d f D P =
        -s₁ * D - s₂ * P + doubleMinObj f p d s₁ s₂ QStar (inducedMarginal p QStar) := by
  have hmem : QStar ∈ fFeasibleSet p d f D P := (mem_fFeasibleSet_iff ..).mpr ⟨hD.le, hP_eq.le⟩
  have hP_toReal : (pmfCsiszarFDiv f p (inducedMarginal p QStar)).toReal = P := by
    rw [hP_eq, ENNReal.toReal_ofReal hP]
  have hle : fRdpf p d f D P ≤ mutualInfo p QStar := by
    rw [fRdpf_def]; exact rdpf_le_of_mem_feasibleSet (by rwa [← fFeasibleSet_def])
  have hge : mutualInfo p QStar ≤ fRdpf p d f D P := by
    rw [fRdpf_def, rdpf_def, ← fFeasibleSet_def]
    refine le_csInf (Set.Nonempty.image (mutualInfo p) ⟨QStar, hmem⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have h1 := hmin Q hQ
    have h2 := lagrangianObj_sub_le_mutualInfo hs₁ hs₂ hP hQ
    have h3 : -s₁ * D - s₂ * P + lagrangianObj f p d s₁ s₂ QStar = mutualInfo p QStar := by
      rw [lagrangianObj_def, hD, hP_toReal]; ring
    linarith
  have heq : fRdpf p d f D P = mutualInfo p QStar := le_antisymm hle hge
  exact ⟨hmem, heq, by rw [heq, doubleMinObj_self, lagrangianObj_def, hD, hP_toReal]; ring⟩

/-- Explicit double-infimum representation of `fRdpf` over all finite-divergence channels $Q$
and strictly positive auxiliary distributions $q$. -/
theorem fRdpf_eq_sInf_doubleMinObj {f : ℝ → ℝ} {p : PMF X} {d : X → X → ℝ}
    {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P) {QStar : X → PMF X}
    (hD : expectedDistortion p QStar d = D)
    (hP_eq : pmfCsiszarFDiv f p (inducedMarginal p QStar) = ENNReal.ofReal P)
    (hmin : ∀ Q : X → PMF X, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    fRdpf p d f D P =
      -s₁ * D - s₂ * P +
        sInf {val | ∃ (Q : X → PMF X) (q : PMF X),
          pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ ∧ IsStrictlyPositive q ∧
            val = doubleMinObj f p d s₁ s₂ Q q} := by
  have hrep := (fRdpf_eq_doubleMinObj hs₁ hs₂ hP hD hP_eq fun Q hQ ↦
    hmin Q (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((mem_fFeasibleSet_iff ..).mp hQ).2)).2.2
  rw [doubleMinObj_self] at hrep
  set S : Set ℝ := {val | ∃ (Q : X → PMF X) (q : PMF X),
    pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ ∧ IsStrictlyPositive q ∧
      val = doubleMinObj f p d s₁ s₂ Q q}
  have hfinStar : pmfCsiszarFDiv f p (inducedMarginal p QStar) ≠ ⊤ := hP_eq ▸ ENNReal.ofReal_ne_top
  have : Nonempty X := by obtain ⟨x, _⟩ := p.support_nonempty; exact ⟨x⟩
  let u : PMF X := PMF.ofFintype (fun _ : X ↦ (Fintype.card X : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])
  have hu : IsStrictlyPositive u := (isStrictlyPositive_iff u).mpr fun _ ↦ by
    simp [u, ENNReal.inv_pos, ENNReal.natCast_ne_top]
  have happrox : ∀ δ > 0, ∃ q : PMF X, IsStrictlyPositive q ∧
      doubleMinObj f p d s₁ s₂ QStar q ≤ lagrangianObj f p d s₁ s₂ QStar + δ := by
    intro δ hδ
    have hexp_pos : 0 < Real.exp (-δ) := Real.exp_pos _
    have hexp_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
    set a : ℝ≥0 := ⟨Real.exp (-δ), hexp_pos.le⟩
    set b : ℝ≥0 := ⟨1 - Real.exp (-δ), sub_nonneg.mpr hexp_lt.le⟩
    have hab : a + b = 1 := NNReal.eq (by change Real.exp (-δ) + (1 - Real.exp (-δ)) = 1; ring)
    let r := inducedMarginal p QStar
    let q : PMF X := r.mix hab u
    have hq : IsStrictlyPositive q := (isStrictlyPositive_iff q).mpr fun xh ↦ by
      have hb_pos : (0 : ℝ≥0∞) < (b : ℝ≥0∞) := by
        exact_mod_cast (sub_pos.mpr hexp_lt : (0 : ℝ) < 1 - Real.exp (-δ))
      calc (0 : ℝ≥0∞) < (b : ℝ≥0∞) * u xh := ENNReal.mul_pos hb_pos.ne' (hu.ne_zero xh)
        _ ≤ (a : ℝ≥0∞) * r xh + (b : ℝ≥0∞) * u xh := le_add_self
        _ = q xh := (PMF.mix_apply hab r u xh).symm
    refine ⟨q, hq, ?_⟩
    rw [doubleMinObj_eq_lagrangianObj_add_discreteKLDiv f p d s₁ s₂ QStar q hq]
    suffices hkl : discreteKLDiv (fun xh ↦ (r xh).toReal) (fun xh ↦ (q xh).toReal) ≤ δ by linarith
    rw [discreteKLDiv_eq_sum]
    calc ∑ xh : X, (r xh).toReal * Real.log ((r xh).toReal / (q xh).toReal)
        ≤ ∑ xh : X, (r xh).toReal * δ := Finset.sum_le_sum fun xh _ ↦ by
          by_cases hr0 : (r xh).toReal = 0
          · simp [hr0]
          · have hr_pos : 0 < (r xh).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
            have hq_ge : Real.exp (-δ) * (r xh).toReal ≤ (q xh).toReal := by
              rw [show q = r.mix hab u from rfl, toReal_mix_apply]
              have hbu : 0 ≤ (b : ℝ) * (u xh).toReal :=
                mul_nonneg b.coe_nonneg ENNReal.toReal_nonneg
              change Real.exp (-δ) * (r xh).toReal ≤
                Real.exp (-δ) * (r xh).toReal + (b : ℝ) * (u xh).toReal
              linarith
            have hdiv_le : (r xh).toReal / (q xh).toReal ≤ Real.exp δ := by
              rw [div_le_iff₀ (hq.toReal_pos xh), ← mul_le_mul_iff_right₀ hexp_pos, ← mul_assoc,
                ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; exact hq_ge
            exact mul_le_mul_of_nonneg_left (by
              rw [← Real.log_exp δ]
              exact Real.log_le_log (div_pos hr_pos (hq.toReal_pos xh)) hdiv_le) hr_pos.le
      _ = δ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one r, one_mul]
  have hlb : ∀ val ∈ S, lagrangianObj f p d s₁ s₂ QStar ≤ val := by
    rintro _ ⟨Q, q, hfinQ, hq, rfl⟩
    have h2 := doubleMinObj_inducedMarginal_le f p d s₁ s₂ Q q hq
    rw [doubleMinObj_self] at h2; linarith [hmin Q hfinQ]
  obtain ⟨q₁, hq₁, _⟩ := happrox 1 one_pos
  have hsInf_ge : lagrangianObj f p d s₁ s₂ QStar ≤ sInf S :=
    le_csInf ⟨_, QStar, q₁, hfinStar, hq₁, rfl⟩ hlb
  have hsInf_le : sInf S ≤ lagrangianObj f p d s₁ s₂ QStar :=
    le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨q, hq, hle⟩ := happrox δ hδ
      exact (csInf_le ⟨_, hlb⟩ ⟨QStar, q, hfinStar, hq, rfl⟩).trans hle
  rw [hrep, le_antisymm hsInf_le hsInf_ge]

/-- Global double-minimization lower bound: if $Q^*$ minimizes `lagrangianObj` over all
finite-divergence channels with $D = \mathbb{E}_{Q^*}[d]$ and $P = D_f(p_x \Vert Q^*_{\hat{x}})$,
then $R(D, P) \le -s_1 D - s_2 P + \mathrm{doubleMinObj}(Q, q)$ for every finite-divergence
channel $Q$ and strictly positive $q$. -/
theorem fRdpf_le_doubleMinObj {f : ℝ → ℝ} {p : PMF X} {d : X → X → ℝ}
    {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P) {QStar : X → PMF X}
    (hD : expectedDistortion p QStar d = D)
    (hP_eq : pmfCsiszarFDiv f p (inducedMarginal p QStar) = ENNReal.ofReal P)
    (hmin : ∀ Q : X → PMF X, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q)
    (Q : X → PMF X) (hfin : pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤)
    (q : PMF X) (hq : IsStrictlyPositive q) :
    fRdpf p d f D P ≤ -s₁ * D - s₂ * P + doubleMinObj f p d s₁ s₂ Q q := by
  have hrep := (fRdpf_eq_doubleMinObj hs₁ hs₂ hP hD hP_eq fun Q' hQ' ↦
    hmin Q' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((mem_fFeasibleSet_iff ..).mp hQ').2)).2.2
  have h2 := doubleMinObj_inducedMarginal_le f p d s₁ s₂ Q q hq
  rw [doubleMinObj_self] at hrep h2; linarith [hmin Q hfin]

/-- Master exact expansion of `doubleMinObj` around the tilted channel: `doubleMinObj` equals
`dualReducedObj` plus the conditional KL divergence and $s_2$ times the $f$-Bregman residual. -/
theorem doubleMinObj_eq_dualReducedObj_add {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p q v : PMF X) (hq : IsStrictlyPositive q) (hv : IsStrictlyPositive v)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (Q' : X → PMF X) :
    doubleMinObj f p d s₁ s₂ Q' q =
      dualReducedObj f df p q v d s₁ s₂ +
        (∑ x : X, (p x).toReal *
          discreteKLDiv (fun xh ↦ (Q' x xh).toReal)
            (fun xh ↦ (tiltedChannel f df p q v d s₁ s₂ x xh).toReal)) +
        s₂ * fBregmanDiv f df p (inducedMarginal p Q') v := by
  rw [doubleMinObj_def, jointKLDivergence_eq_sum_row_add f df p q v hq d s₁ s₂ Q',
    sum_joint_log_tiltedChannel_div f df p q v hq d s₁ s₂ Q', dualReducedObj_def,
    fBregmanDiv_eq_fDivergence_sub hf hf1 hcont0 p (inducedMarginal p Q') v hv]; ring

/-- Evaluation of `doubleMinObj` at a self-consistent tilted channel recovers `dualReducedObj`. -/
theorem doubleMinObj_tiltedChannel_eq_dualReducedObj {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p q qMarg : PMF X) (hq : IsStrictlyPositive q) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    {Q : X → PMF X} (hQ : Q = tiltedChannel f df p q qMarg d s₁ s₂)
    (hqMarg : qMarg = inducedMarginal p Q) :
    doubleMinObj f p d s₁ s₂ Q q = dualReducedObj f df p q qMarg d s₁ s₂ := by
  have hqMargPos : IsStrictlyPositive qMarg := by
    rw [hqMarg, hQ]
    exact inducedMarginal_tiltedChannel_isStrictlyPositive f df p q qMarg hq d s₁ s₂
  have hexp := doubleMinObj_eq_dualReducedObj_add df hf hf1 hcont0 p q qMarg hq hqMargPos
    d s₁ s₂ Q
  rw [← hQ, ← hqMarg] at hexp
  simpa only [discreteKLDiv_pmf_self, mul_zero, Finset.sum_const_zero, add_zero,
    fBregmanDiv_self] using hexp

/-- Exact difference formula for conditional minimization over $Q'$ at a fixed strictly positive
$q$ around a self-consistent tilted channel $Q$. -/
theorem doubleMinObj_sub_tiltedChannel {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p q : PMF X) (hq : IsStrictlyPositive q) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    {Q : X → PMF X} (hQ : Q = tiltedChannel f df p q (inducedMarginal p Q) d s₁ s₂)
    (Q' : X → PMF X) :
    doubleMinObj f p d s₁ s₂ Q' q - doubleMinObj f p d s₁ s₂ Q q =
      (∑ x : X, (p x).toReal *
          discreteKLDiv (fun xh ↦ (Q' x xh).toReal) (fun xh ↦ (Q x xh).toReal)) +
        s₂ * fBregmanDiv f df p (inducedMarginal p Q') (inducedMarginal p Q) := by
  have hqMargPos : IsStrictlyPositive (inducedMarginal p Q) := by
    rw [hQ]
    exact inducedMarginal_tiltedChannel_isStrictlyPositive f df p q (inducedMarginal p Q) hq d s₁ s₂
  have h1 := doubleMinObj_eq_dualReducedObj_add df hf hf1 hcont0 p q (inducedMarginal p Q)
    hq hqMargPos d s₁ s₂ Q'
  have h2 := doubleMinObj_tiltedChannel_eq_dualReducedObj hf hf1 hcont0 p q (inducedMarginal p Q)
    hq d s₁ s₂ hQ rfl
  rw [← hQ] at h1; linarith

/-- Conditional minimization over channels for fixed strictly positive $q$: a self-consistent
tilted channel $Q$ minimizes `doubleMinObj` over every channel $Q'$ with finite
$f$-divergence $D_f(p_x \Vert Q'_{\hat{x}}) < \infty$. -/
theorem doubleMinObj_tiltedChannel_le {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF X} (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive q)
    (d : X → X → ℝ) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 ≤ s₂) {Q : X → PMF X}
    (hQ : Q = tiltedChannel f df p q (inducedMarginal p Q) d s₁ s₂)
    (Q' : X → PMF X) (hfin : pmfCsiszarFDiv f p (inducedMarginal p Q') ≠ ⊤) :
    doubleMinObj f p d s₁ s₂ Q q ≤ doubleMinObj f p d s₁ s₂ Q' q := by
  have hdiff := doubleMinObj_sub_tiltedChannel (convexOn_Ioi_of_isGeneratorSubgrad hsub) hf1 hcont0
    p q hq d s₁ s₂ hQ Q'
  have hqMargPos : IsStrictlyPositive (inducedMarginal p Q) := by
    rw [hQ]
    exact inducedMarginal_tiltedChannel_isStrictlyPositive f df p q (inducedMarginal p Q) hq d s₁ s₂
  have hkl : 0 ≤ ∑ x : X, (p x).toReal *
      discreteKLDiv (fun xh ↦ (Q' x xh).toReal) (fun xh ↦ (Q x xh).toReal) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (by
      rw [hQ]
      exact discreteKLDiv_pmf_nonneg_of_pos (Q' x) _
        (tiltedChannel_row_isStrictlyPositive f df p q (inducedMarginal p Q) hq d s₁ s₂ x))
  have hbreg : 0 ≤ s₂ * fBregmanDiv f df p (inducedMarginal p Q') (inducedMarginal p Q) :=
    mul_nonneg hs₂ (fBregmanDiv_nonneg hsub hf1 hcont0 p (inducedMarginal p Q')
      (inducedMarginal p Q) hp hqMargPos hfin)
  linarith

/-- Uniqueness of the conditional channel minimizer $Q$ for fixed strictly positive $q$ over all
channels $Q'$ with finite $f$-divergence $D_f(p_x \Vert Q'_{\hat{x}}) < \infty$. -/
theorem doubleMinObj_eq_tiltedChannel_iff {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF X} (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive q)
    (d : X → X → ℝ) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 ≤ s₂) {Q : X → PMF X}
    (hQ : Q = tiltedChannel f df p q (inducedMarginal p Q) d s₁ s₂)
    (Q' : X → PMF X) (hfin : pmfCsiszarFDiv f p (inducedMarginal p Q') ≠ ⊤) :
    doubleMinObj f p d s₁ s₂ Q' q = doubleMinObj f p d s₁ s₂ Q q ↔ Q' = Q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdiff := doubleMinObj_sub_tiltedChannel (convexOn_Ioi_of_isGeneratorSubgrad hsub) hf1 hcont0
    p q hq d s₁ s₂ hQ Q'
  have hqMargPos : IsStrictlyPositive (inducedMarginal p Q) := by
    rw [hQ]
    exact inducedMarginal_tiltedChannel_isStrictlyPositive f df p q (inducedMarginal p Q) hq d s₁ s₂
  have hrowPos : ∀ x : X, IsStrictlyPositive (Q x) := fun x ↦ by
    rw [hQ]
    exact tiltedChannel_row_isStrictlyPositive f df p q (inducedMarginal p Q) hq d s₁ s₂ x
  have hkl_nn : ∀ x ∈ (Finset.univ : Finset X),
      0 ≤ (p x).toReal * discreteKLDiv (fun xh ↦ (Q' x xh).toReal) (fun xh ↦ (Q x xh).toReal) :=
    fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (discreteKLDiv_pmf_nonneg_of_pos (Q' x) (Q x) (hrowPos x))
  have hbreg : 0 ≤ s₂ * fBregmanDiv f df p (inducedMarginal p Q') (inducedMarginal p Q) :=
    mul_nonneg hs₂ (fBregmanDiv_nonneg hsub hf1 hcont0 p (inducedMarginal p Q')
      (inducedMarginal p Q) hp hqMargPos hfin)
  have hpt := (Finset.sum_eq_zero_iff_of_nonneg hkl_nn).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hkl_nn))
  funext x
  exact (discreteKLDiv_pmf_eq_zero_iff (Q' x) (Q x) (hrowPos x)).mp
    ((mul_eq_zero.mp (hpt x (Finset.mem_univ x))).resolve_left (hp.toReal_ne_zero x))

end DoubleMinimization

/-! ### Section 3: Reduced Dual Formulation (Corollary 1) -/

section ReducedDual

/-- Reduced dual reformulation of `fRdpf`: at an optimal fixed-point tilted channel $Q^*$,
`fRdpf` equals $-s_1 D_s - s_2 P_s + \mathrm{dualReducedObj}(q^*, Q^*_{\hat{x}})$, and $q^*$
minimizes `dualReducedObj` over all strictly positive $q$ with self-consistent tilted channel $Q$.
-/
theorem fRdpf_eq_dualReducedObj {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p qStar qMargStar : PMF X} (hqStar : IsStrictlyPositive qStar)
    {d : X → X → ℝ} {s₁ s₂ D_s P_s : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hPs : 0 ≤ P_s)
    {QStar : X → PMF X} (hQStar : QStar = tiltedChannel f df p qStar qMargStar d s₁ s₂)
    (hqMargStar : qMargStar = inducedMarginal p QStar) (hFixed : qStar = qMargStar)
    (hD : expectedDistortion p QStar d = D_s)
    (hP : pmfCsiszarFDiv f p qMargStar = ENNReal.ofReal P_s)
    (hmin : ∀ Q : X → PMF X, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    fRdpf p d f D_s P_s =
        -s₁ * D_s - s₂ * P_s + dualReducedObj f df p qStar qMargStar d s₁ s₂ ∧
      (∀ (q : PMF X) (Q : X → PMF X), IsStrictlyPositive q →
        Q = tiltedChannel f df p q (inducedMarginal p Q) d s₁ s₂ →
        dualReducedObj f df p qStar qMargStar d s₁ s₂ ≤
          dualReducedObj f df p q (inducedMarginal p Q) d s₁ s₂) := by
  have hP' : pmfCsiszarFDiv f p (inducedMarginal p QStar) = ENNReal.ofReal P_s := by
    rw [← hqMargStar, hP]
  have hrep := (fRdpf_eq_doubleMinObj hs₁ hs₂ hPs hD hP' fun Q hQ ↦
    hmin Q (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((mem_fFeasibleSet_iff ..).mp hQ).2)).2.2
  have hdualStar := doubleMinObj_tiltedChannel_eq_dualReducedObj hf hf1 hcont0 p qStar qMargStar
    hqStar d s₁ s₂ hQStar hqMargStar
  have harg : inducedMarginal p QStar = qStar := by rw [← hqMargStar, hFixed]
  refine ⟨by rw [hrep, harg, hdualStar], fun q Q hq hQ ↦ ?_⟩
  have hQMargPos : IsStrictlyPositive (inducedMarginal p Q) := by
    rw [hQ]
    exact inducedMarginal_tiltedChannel_isStrictlyPositive f df p q (inducedMarginal p Q) hq d s₁ s₂
  have hdualQ := doubleMinObj_tiltedChannel_eq_dualReducedObj hf hf1 hcont0 p q
    (inducedMarginal p Q) hq d s₁ s₂ hQ rfl
  have hleQ := doubleMinObj_inducedMarginal_le f p d s₁ s₂ Q q hq
  rw [doubleMinObj_self] at hleQ
  have hstar_eq : dualReducedObj f df p qStar qMargStar d s₁ s₂ =
      lagrangianObj f p d s₁ s₂ QStar := by rw [← hdualStar, ← harg, doubleMinObj_self]
  linarith [hmin Q (pmfCsiszarFDiv_ne_top_of_pos hf hf1 hcont0 hQMargPos)]

/-- Explicit infimum form of the reduced dual reformulation of `fRdpf` over strictly positive
distributions $q$ with self-consistent tilted channels. -/
theorem fRdpf_eq_sInf_dualReducedObj {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p qStar qMargStar : PMF X} (hqStar : IsStrictlyPositive qStar)
    {d : X → X → ℝ} {s₁ s₂ D_s P_s : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hPs : 0 ≤ P_s)
    {QStar : X → PMF X} (hQStar : QStar = tiltedChannel f df p qStar qMargStar d s₁ s₂)
    (hqMargStar : qMargStar = inducedMarginal p QStar) (hFixed : qStar = qMargStar)
    (hD : expectedDistortion p QStar d = D_s)
    (hP : pmfCsiszarFDiv f p qMargStar = ENNReal.ofReal P_s)
    (hmin : ∀ Q : X → PMF X, pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ →
      lagrangianObj f p d s₁ s₂ QStar ≤ lagrangianObj f p d s₁ s₂ Q) :
    fRdpf p d f D_s P_s =
      -s₁ * D_s - s₂ * P_s +
        sInf {val | ∃ (q : PMF X) (Q : X → PMF X), IsStrictlyPositive q ∧
          Q = tiltedChannel f df p q (inducedMarginal p Q) d s₁ s₂ ∧
            val = dualReducedObj f df p q (inducedMarginal p Q) d s₁ s₂} := by
  have ⟨heq, hle⟩ := fRdpf_eq_dualReducedObj hf hf1 hcont0 hqStar hs₁ hs₂ hPs hQStar hqMargStar
    hFixed hD hP hmin
  set S : Set ℝ := {val | ∃ (q : PMF X) (Q : X → PMF X), IsStrictlyPositive q ∧
    Q = tiltedChannel f df p q (inducedMarginal p Q) d s₁ s₂ ∧
      val = dualReducedObj f df p q (inducedMarginal p Q) d s₁ s₂}
  have hmemStar : dualReducedObj f df p qStar qMargStar d s₁ s₂ ∈ S :=
    ⟨qStar, QStar, hqStar, by rwa [← hqMargStar], by rw [hqMargStar]⟩
  have hlb : ∀ val ∈ S, dualReducedObj f df p qStar qMargStar d s₁ s₂ ≤ val := by
    rintro _ ⟨q, Q, hq, hQ, rfl⟩; exact hle q Q hq hQ
  rw [heq, le_antisymm (csInf_le ⟨_, hlb⟩ hmemStar) (le_csInf ⟨_, hmemStar⟩ hlb)]

end ReducedDual

/-! ### Section 4: Karush–Kuhn–Tucker Optimality Condition (Lemma 2) -/

section KKTOptimality

/-- Complementary slackness: if $c(\hat{x}) \le 1$ everywhere, then
$q(\hat{x}) (1 - c(\hat{x})) = 0$ for every $\hat{x}$. -/
theorem mul_one_sub_scalingFactor_eq_zero_of_le_one {f df : ℝ → ℝ}
    {p q v : PMF X} {d : X → X → ℝ} {s₁ s₂ : ℝ}
    (hc : ∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ 1) (xh : X) :
    (q xh).toReal * (1 - scalingFactor f df p q v d s₁ s₂ xh) = 0 := by
  have hnn : ∀ y ∈ (Finset.univ : Finset X),
      0 ≤ (q y).toReal * (1 - scalingFactor f df p q v d s₁ s₂ y) :=
    fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hc y))
  have hsum : (∑ y : X, (q y).toReal * (1 - scalingFactor f df p q v d s₁ s₂ y)) = 0 := by
    rw [show (∑ y : X, (q y).toReal * (1 - scalingFactor f df p q v d s₁ s₂ y)) =
        (∑ y : X, (q y).toReal) - ∑ y : X, (q y).toReal * scalingFactor f df p q v d s₁ s₂ y by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      PMF.sum_toReal_eq_one q, sum_mul_scalingFactor, sub_self]
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum xh (Finset.mem_univ xh)

/-- If $c(\hat{x}) \le 1$ everywhere, then $c(\hat{x}) = 1$ on the support of $q$. -/
theorem scalingFactor_eq_one_of_le_one {f df : ℝ → ℝ} {p q v : PMF X}
    {d : X → X → ℝ} {s₁ s₂ : ℝ} (hc : ∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ 1)
    {xh : X} (hqx : q xh ≠ 0) : scalingFactor f df p q v d s₁ s₂ xh = 1 := by
  have hqr : (q xh).toReal ≠ 0 := (ENNReal.toReal_pos hqx (q.apply_ne_top xh)).ne'
  linarith [(mul_eq_zero.mp (mul_one_sub_scalingFactor_eq_zero_of_le_one hc xh)).resolve_left hqr]

/-- If $c(\hat{x}) \le 1$ everywhere, then $q$ is a fixed point of the induced marginal map of
the tilted channel. -/
theorem inducedMarginal_tiltedChannel_eq_self_of_le_one {f df : ℝ → ℝ}
    {p q v : PMF X} {d : X → X → ℝ} {s₁ s₂ : ℝ}
    (hc : ∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ 1) :
    inducedMarginal p (tiltedChannel f df p q v d s₁ s₂) = q := by
  ext xh
  rw [← ENNReal.toReal_eq_toReal_iff'
    ((inducedMarginal p (tiltedChannel f df p q v d s₁ s₂)).apply_ne_top xh) (q.apply_ne_top xh),
    toReal_inducedMarginal_tiltedChannel]
  linarith [mul_one_sub_scalingFactor_eq_zero_of_le_one hc xh]

/-- Conversely, at any fixed point of the induced marginal map of the tilted channel,
$c(\hat{x}) = 1$ on the support of $q$. -/
theorem scalingFactor_eq_one_of_fixedPoint {f df : ℝ → ℝ} {p q v : PMF X}
    {d : X → X → ℝ} {s₁ s₂ : ℝ}
    (hfp : inducedMarginal p (tiltedChannel f df p q v d s₁ s₂) = q)
    {xh : X} (hqx : q xh ≠ 0) : scalingFactor f df p q v d s₁ s₂ xh = 1 := by
  have h := congrArg (fun r : PMF X ↦ (r xh).toReal) hfp
  rw [toReal_inducedMarginal_tiltedChannel] at h
  exact mul_left_cancel₀ (ENNReal.toReal_pos hqx (q.apply_ne_top xh)).ne' (h.trans (mul_one _).symm)

/-- Variational lower bound on `mutualInfo p Q'` for any channel $Q'$ in terms of the scaling
factor $c(\hat{x})$. -/
theorem dual_scalingFactor_lower_bound (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (Q' : X → PMF X) :
    1 - ∑ xh : X, (inducedMarginal p Q' xh).toReal * scalingFactor f df p q v d s₁ s₂ xh ≤
      s₁ * expectedDistortion p Q' d +
        s₂ * (∑ xh : X, (inducedMarginal p Q' xh).toReal * perceptionGradTerm f df p v xh) +
        mutualInfo p Q' +
        ∑ x : X, (p x).toReal * Real.log (partitionSum f df p q v d s₁ s₂ x) := by
  have hpt : ∀ x xh : X,
      (p x).toReal * (Q' x xh).toReal - (p x).toReal * (inducedMarginal p Q' xh).toReal *
          (boltzmannKernel f df p v d s₁ s₂ x xh / partitionSum f df p q v d s₁ s₂ x) ≤
        (p x).toReal * (Q' x xh).toReal *
            Real.log ((Q' x xh).toReal / (inducedMarginal p Q' xh).toReal) +
          (p x).toReal * (Q' x xh).toReal * (s₁ * d x xh + s₂ * perceptionGradTerm f df p v xh +
            Real.log (partitionSum f df p q v d s₁ s₂ x)) := fun x xh ↦ by
    by_cases hj : (p x).toReal * (Q' x xh).toReal = 0
    · have hnn : 0 ≤ (p x).toReal * (inducedMarginal p Q' xh).toReal *
          (boltzmannKernel f df p v d s₁ s₂ x xh / partitionSum f df p q v d s₁ s₂ x) :=
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (div_nonneg (boltzmannKernel_pos ..).le (partitionSum_pos ..).le)
      rw [hj]; linarith
    · have hjpos : 0 < (p x).toReal * (Q' x xh).toReal :=
        lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hj)
      have hQ'pos : 0 < (Q' x xh).toReal := by
        by_contra h0; exact hj (by simp [le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg])
      have hindPos := toReal_inducedMarginal_pos_of_joint_pos hjpos
      have hApos := boltzmannKernel_pos f df p v d s₁ s₂ x xh
      have hZpos := partitionSum_pos f df p q v d s₁ s₂ x
      set r := ((inducedMarginal p Q' xh).toReal * boltzmannKernel f df p v d s₁ s₂ x xh) /
        ((Q' x xh).toReal * partitionSum f df p q v d s₁ s₂ x)
      have hlog := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos hindPos hApos) (mul_pos hQ'pos hZpos))
      have hlog_eq : Real.log r = -Real.log ((Q' x xh).toReal / (inducedMarginal p Q' xh).toReal) -
          (s₁ * d x xh + s₂ * perceptionGradTerm f df p v xh +
            Real.log (partitionSum f df p q v d s₁ s₂ x)) := by
        dsimp [r]
        rw [show ((inducedMarginal p Q' xh).toReal * boltzmannKernel f df p v d s₁ s₂ x xh) /
              ((Q' x xh).toReal * partitionSum f df p q v d s₁ s₂ x) =
            (boltzmannKernel f df p v d s₁ s₂ x xh / partitionSum f df p q v d s₁ s₂ x) /
              ((Q' x xh).toReal / (inducedMarginal p Q' xh).toReal) by
            field_simp [hindPos.ne', hQ'pos.ne', hZpos.ne'],
          Real.log_div (div_ne_zero hApos.ne' hZpos.ne') (div_ne_zero hQ'pos.ne' hindPos.ne'),
          Real.log_div hApos.ne' hZpos.ne', log_boltzmannKernel]; ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hjpos.le
      have hrhs : (p x).toReal * (Q' x xh).toReal * (r - 1) =
          (p x).toReal * (inducedMarginal p Q' xh).toReal *
            (boltzmannKernel f df p v d s₁ s₂ x xh / partitionSum f df p q v d s₁ s₂ x) -
          (p x).toReal * (Q' x xh).toReal := by dsimp [r]; field_simp [hQ'pos.ne', hZpos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
    Finset.sum_le_sum fun xh (_ : xh ∈ Finset.univ) ↦ hpt x xh
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mutualInfo_def,
    sum_joint_linear_comb] at hsum
  have h1 : (∑ x : X, ∑ xh : X, (p x).toReal * (Q' x xh).toReal) = 1 := by
    simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
  have h2 : (∑ x : X, ∑ xh : X, (p x).toReal * (inducedMarginal p Q' xh).toReal *
        (boltzmannKernel f df p v d s₁ s₂ x xh / partitionSum f df p q v d s₁ s₂ x)) =
      ∑ xh : X, (inducedMarginal p Q' xh).toReal * scalingFactor f df p q v d s₁ s₂ xh := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun xh _ ↦ by
      rw [scalingFactor_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2] at hsum; linarith

/-- Exact vanishing of the variational sum at the tilted channel when $c(\hat{x}) \le 1$
everywhere. -/
theorem dual_scalingFactor_eq_zero_of_le_one {f df : ℝ → ℝ} {p q v : PMF X}
    {d : X → X → ℝ} {s₁ s₂ : ℝ} (hc : ∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ 1) :
    s₁ * expectedDistortion p (tiltedChannel f df p q v d s₁ s₂) d +
      s₂ * (∑ xh : X, (q xh).toReal * perceptionGradTerm f df p v xh) +
      mutualInfo p (tiltedChannel f df p q v d s₁ s₂) +
      ∑ x : X, (p x).toReal * Real.log (partitionSum f df p q v d s₁ s₂ x) = 0 := by
  set QStar := tiltedChannel f df p q v d s₁ s₂
  have hfp : inducedMarginal p QStar = q := inducedMarginal_tiltedChannel_eq_self_of_le_one hc
  have hMI : mutualInfo p QStar =
      -s₁ * expectedDistortion p QStar d -
        s₂ * (∑ xh : X, (q xh).toReal * perceptionGradTerm f df p v xh) -
        ∑ x : X, (p x).toReal * Real.log (partitionSum f df p q v d s₁ s₂ x) := by
    rw [mutualInfo_def, hfp]
    have hpt : ∀ x xh : X,
        (p x).toReal * (QStar x xh).toReal * Real.log ((QStar x xh).toReal / (q xh).toReal) =
          (p x).toReal * (QStar x xh).toReal *
            ((-s₁) * d x xh + (-s₂) * perceptionGradTerm f df p v xh +
              (-Real.log (partitionSum f df p q v d s₁ s₂ x))) := fun x xh ↦ by
      by_cases hqx : (q xh).toReal = 0
      · have hQ0 : (QStar x xh).toReal = 0 := by simp [QStar, hqx]
        simp [hQ0]
      · congr 1; dsimp [QStar]
        rw [toReal_tiltedChannel_apply, div_right_comm, mul_div_cancel_left₀ _ hqx,
          Real.log_div (boltzmannKernel_ne_zero f df p v d s₁ s₂ x xh)
            (partitionSum_ne_zero f df p q v d s₁ s₂ x), log_boltzmannKernel]; ring
    simp_rw [hpt, sum_joint_linear_comb, hfp, mul_neg, Finset.sum_neg_distrib]; ring
  linarith

/-- Sufficiency of the KKT condition $c(\hat{x}) \le 1$ for Lagrangian optimality over every
channel $Q'$ with finite $f$-divergence $D_f(p_x \Vert Q'_{\hat{x}}) < \infty$. -/
theorem lagrangianObj_tiltedChannel_le_of_scalingFactor_le_one {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF X} (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive q)
    (d : X → X → ℝ) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (hc : ∀ xh : X, scalingFactor f df p q q d s₁ s₂ xh ≤ 1)
    (Q' : X → PMF X) (hfin : pmfCsiszarFDiv f p (inducedMarginal p Q') ≠ ⊤) :
    lagrangianObj f p d s₁ s₂ (tiltedChannel f df p q q d s₁ s₂) ≤
      lagrangianObj f p d s₁ s₂ Q' := by
  have hfp := inducedMarginal_tiltedChannel_eq_self_of_le_one hc
  have hlow := dual_scalingFactor_lower_bound f df p q q d s₁ s₂ Q'
  have hzero := dual_scalingFactor_eq_zero_of_le_one hc
  have hsum_le :
      ∑ xh : X, (inducedMarginal p Q' xh).toReal * scalingFactor f df p q q d s₁ s₂ xh ≤ 1 := by
    calc ∑ xh : X, (inducedMarginal p Q' xh).toReal * scalingFactor f df p q q d s₁ s₂ xh
        ≤ ∑ xh : X, (inducedMarginal p Q' xh).toReal * 1 :=
          Finset.sum_le_sum fun xh _ ↦ mul_le_mul_of_nonneg_left (hc xh) ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one]; exact PMF.sum_toReal_eq_one (inducedMarginal p Q')
  have hf_ineq := fDivergence_subgrad_le hsub hf1 hcont0 p (inducedMarginal p Q') q hp hq hfin
  rw [show ∑ xh : X, ((inducedMarginal p Q' xh).toReal - (q xh).toReal) *
        perceptionGradTerm f df p q xh =
      (∑ xh : X, (inducedMarginal p Q' xh).toReal * perceptionGradTerm f df p q xh) -
        ∑ xh : X, (q xh).toReal * perceptionGradTerm f df p q xh by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hf_ineq
  have hmul_f := mul_le_mul_of_nonneg_left hf_ineq hs₂
  rw [lagrangianObj_def, lagrangianObj_def, hfp]; linarith

/-- When $s_2 = 0$, the KKT condition $c(\hat{x}) \le 1$ implies Lagrangian optimality of the
tilted channel over all channels $Q'$. -/
theorem lagrangianObj_tiltedChannel_le_of_scalingFactor_le_one_s2_zero (f df : ℝ → ℝ)
    (p q v : PMF X) (d : X → X → ℝ) (s₁ : ℝ)
    (hc : ∀ xh : X, scalingFactor f df p q v d s₁ 0 xh ≤ 1) (Q' : X → PMF X) :
    lagrangianObj f p d s₁ 0 (tiltedChannel f df p q v d s₁ 0) ≤
      lagrangianObj f p d s₁ 0 Q' := by
  have hlow := dual_scalingFactor_lower_bound f df p q v d s₁ 0 Q'
  have hzero := dual_scalingFactor_eq_zero_of_le_one hc
  have hsum_le :
      ∑ xh : X, (inducedMarginal p Q' xh).toReal * scalingFactor f df p q v d s₁ 0 xh ≤ 1 := by
    calc ∑ xh : X, (inducedMarginal p Q' xh).toReal * scalingFactor f df p q v d s₁ 0 xh
        ≤ ∑ xh : X, (inducedMarginal p Q' xh).toReal * 1 :=
          Finset.sum_le_sum fun xh _ ↦ mul_le_mul_of_nonneg_left (hc xh) ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one]; exact PMF.sum_toReal_eq_one (inducedMarginal p Q')
  rw [lagrangianObj_def, lagrangianObj_def]; linarith

/-- Sufficiency of the KKT condition $c(\hat{x}) \le 1$: the tilted channel
$Q^* = \mathrm{tiltedChannel}(q, q)$ has induced marginal $q$, lies in `fFeasibleSet` at
$(D_s, P_s)$, and attains the exact rate-distortion-perception value
`fRdpf p d f D_s P_s = mutualInfo p QStar`. -/
theorem fRdpf_eq_mutualInfo_of_scalingFactor_le_one {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF X} (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive q)
    (d : X → X → ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hc : ∀ xh : X, scalingFactor f df p q q d s₁ s₂ xh ≤ 1) :
    let QStar := tiltedChannel f df p q q d s₁ s₂
    let D_s := expectedDistortion p QStar d
    let P_s := (pmfCsiszarFDiv f p q).toReal
    inducedMarginal p QStar = q ∧ QStar ∈ fFeasibleSet p d f D_s P_s ∧
      fRdpf p d f D_s P_s = mutualInfo p QStar := by
  intro QStar D_s P_s
  have hfp : inducedMarginal p QStar = q := inducedMarginal_tiltedChannel_eq_self_of_le_one hc
  have hq_fin : pmfCsiszarFDiv f p q ≠ ⊤ :=
    pmfCsiszarFDiv_ne_top_of_pos (convexOn_Ioi_of_isGeneratorSubgrad hsub) hf1 hcont0 hq
  have hres := fRdpf_eq_doubleMinObj hs₁ hs₂ ENNReal.toReal_nonneg rfl
    (by rw [hfp, ENNReal.ofReal_toReal hq_fin]) fun Q' hQ' ↦
      lagrangianObj_tiltedChannel_le_of_scalingFactor_le_one hsub hf1 hcont0 hp hq d s₁ hs₂ hc Q'
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((mem_fFeasibleSet_iff ..).mp hQ').2)
  exact ⟨hfp, hres.1, hres.2.1⟩

/-- Necessity of the KKT condition $c(\hat{x}) \le 1$: if $q$ minimizes the dual partition
objective $q' \mapsto -\sum_x p_x(x) \log(\sum_i q'(i) A(x, i, s))$ over `PMF X`, then
$c(\hat{x}) \le 1$ for every $\hat{x}$. -/
theorem scalingFactor_le_one_of_isMin {f df : ℝ → ℝ}
    {p q v : PMF X} {d : X → X → ℝ} {s₁ s₂ : ℝ}
    (hmin : ∀ q' : PMF X,
      -∑ x : X, (p x).toReal * Real.log (partitionSum f df p q v d s₁ s₂ x) ≤
        -∑ x : X, (p x).toReal * Real.log (partitionSum f df p q' v d s₁ s₂ x))
    (xh : X) : scalingFactor f df p q v d s₁ s₂ xh ≤ 1 := by
  classical
  set Z := fun x : X ↦ partitionSum f df p q v d s₁ s₂ x
  set A := fun x : X ↦ boltzmannKernel f df p v d s₁ s₂ x xh
  have hZpos : ∀ x : X, 0 < Z x := fun x ↦ partitionSum_pos f df p q v d s₁ s₂ x
  have hα_ineq : ∀ α : ℝ, 0 < α → α ≤ 1 →
      0 ≤ ∑ x : X, (p x).toReal * (Z x - A x) / ((1 - α) * Z x + α * A x) := fun α hαpos hα1 ↦ by
    set a : ℝ≥0 := ⟨1 - α, sub_nonneg.mpr hα1⟩
    set b : ℝ≥0 := ⟨α, hαpos.le⟩
    have hab : a + b = 1 := NNReal.eq (by change (1 - α) + α = 1; ring)
    set qα : PMF X := q.mix hab (PMF.pure xh)
    have hZα : ∀ x : X, partitionSum f df p qα v d s₁ s₂ x = (1 - α) * Z x + α * A x := fun x ↦ by
      rw [partitionSum_def]
      have hterm : ∀ i : X,
          (qα i).toReal * boltzmannKernel f df p v d s₁ s₂ x i =
            (1 - α) * ((q i).toReal * boltzmannKernel f df p v d s₁ s₂ x i) +
              α * (if i = xh then boltzmannKernel f df p v d s₁ s₂ x i else 0) := fun i ↦ by
        rw [show qα = q.mix hab (PMF.pure xh) from rfl, toReal_mix_apply,
          show (PMF.pure xh i).toReal = if i = xh then 1 else 0 by
            rw [PMF.pure_apply]; split_ifs <;> simp]
        change ((1 - α) * (q i).toReal + α * if i = xh then 1 else 0) * _ = _
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← partitionSum_def]
      simp [Z, A]
    have hZα_pos : ∀ x : X, 0 < (1 - α) * Z x + α * A x := fun x ↦ by
      rw [← hZα x]; exact partitionSum_pos f df p qα v d s₁ s₂ x
    have hopt := hmin qα
    have hlog_sum :
        0 ≤ ∑ x : X, (p x).toReal * (Real.log (Z x) - Real.log ((1 - α) * Z x + α * A x)) := by
      have h1 : (∑ x : X, (p x).toReal * (Real.log (Z x) - Real.log ((1 - α) * Z x + α * A x))) =
          (∑ x : X, (p x).toReal * Real.log (Z x)) -
            ∑ x : X, (p x).toReal * Real.log (partitionSum f df p qα v d s₁ s₂ x) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hZα x]; ring
      linarith
    have hbound :
        ∑ x : X, (p x).toReal * (Real.log (Z x) - Real.log ((1 - α) * Z x + α * A x)) ≤
          α * ∑ x : X, (p x).toReal * (Z x - A x) / ((1 - α) * Z x + α * A x) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hZpos x) (hZα_pos x))
      rw [Real.log_div (hZpos x).ne' (hZα_pos x).ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (ENNReal.toReal_nonneg (a := p x))
      have hrhs : (p x).toReal * (Z x / ((1 - α) * Z x + α * A x) - 1) =
          α * ((p x).toReal * (Z x - A x) / ((1 - α) * Z x + α * A x)) := by
        rw [div_sub_one (hZα_pos x).ne']; ring
      linarith
    exact nonneg_of_mul_nonneg_right (hlog_sum.trans hbound) hαpos
  have hα_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfun_tendsto :
      Tendsto (fun n : ℕ ↦ ∑ x : X, (p x).toReal * (Z x - A x) /
          ((1 - (1 : ℝ) / ((n : ℝ) + 1)) * Z x + ((1 : ℝ) / ((n : ℝ) + 1)) * A x))
        atTop (𝓝 (∑ x : X, (p x).toReal * (Z x - A x) / Z x)) :=
    tendsto_finset_sum_nhds Finset.univ fun x _ ↦ by
      have hdenom : Tendsto (fun n : ℕ ↦
          (1 - (1 : ℝ) / ((n : ℝ) + 1)) * Z x + ((1 : ℝ) / ((n : ℝ) + 1)) * A x)
          atTop (𝓝 (Z x)) := by
        have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hα_tendsto).mul
          (tendsto_const_nhds (x := Z x))).add (hα_tendsto.mul (tendsto_const_nhds (x := A x)))
        rwa [show (1 - (0 : ℝ)) * Z x + 0 * A x = Z x by ring] at h1
      exact tendsto_const_nhds.div hdenom (hZpos x).ne'
  have hlim_nonneg : 0 ≤ ∑ x : X, (p x).toReal * (Z x - A x) / Z x :=
    ge_of_tendsto hfun_tendsto (Filter.Eventually.of_forall fun n ↦
      hα_ineq _ (by positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)))
  have hlim_eq :
      (∑ x : X, (p x).toReal * (Z x - A x) / Z x) = 1 - scalingFactor f df p q v d s₁ s₂ xh := by
    rw [scalingFactor_def, ← PMF.sum_toReal_eq_one p, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_sub, sub_div,
      mul_div_cancel_right₀ _ (hZpos x).ne']
  linarith

/-- Necessary and sufficient KKT characterization for the dual partition objective:
$c(\hat{x}) \le 1$ for all $\hat{x}$ if and only if $q$ minimizes
$q' \mapsto -\sum_x p_x(x) \log(\sum_i q'(i) A(x, i, s))$ over `PMF X`. -/
theorem scalingFactor_le_one_iff_isMin {f df : ℝ → ℝ}
    {p q v : PMF X} {d : X → X → ℝ} {s₁ s₂ : ℝ} :
    (∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ 1) ↔
      ∀ q' : PMF X,
        -∑ x : X, (p x).toReal * Real.log (partitionSum f df p q v d s₁ s₂ x) ≤
          -∑ x : X, (p x).toReal * Real.log (partitionSum f df p q' v d s₁ s₂ x) := by
  refine ⟨fun hc q' ↦ ?_, fun hmin xh ↦ scalingFactor_le_one_of_isMin hmin xh⟩
  set Z := fun x : X ↦ partitionSum f df p q v d s₁ s₂ x
  set Z' := fun x : X ↦ partitionSum f df p q' v d s₁ s₂ x
  have hlog : ∑ x : X, (p x).toReal * (Real.log (Z' x) - Real.log (Z x)) ≤
      (∑ x : X, (p x).toReal * (Z' x / Z x)) - 1 := by
    rw [← PMF.sum_toReal_eq_one p, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hZpos := partitionSum_pos f df p q v d s₁ s₂ x
    have hZ'pos := partitionSum_pos f df p q' v d s₁ s₂ x
    have h1 := Real.log_le_sub_one_of_pos (div_pos hZ'pos hZpos)
    rw [Real.log_div hZ'pos.ne' hZpos.ne'] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := p x))]
  have hswap : (∑ x : X, (p x).toReal * (Z' x / Z x)) =
      ∑ xh : X, (q' xh).toReal * scalingFactor f df p q v d s₁ s₂ xh := by
    have hinner : ∀ x : X, (p x).toReal * (Z' x / Z x) =
        ∑ xh : X, (q' xh).toReal *
          ((p x).toReal * boltzmannKernel f df p v d s₁ s₂ x xh / Z x) := fun x ↦ by
      rw [show Z' x = ∑ xh : X, (q' xh).toReal * boltzmannKernel f df p v d s₁ s₂ x xh from
          partitionSum_def f df p q' v d s₁ s₂ x, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun xh _ ↦ by rw [scalingFactor_def, Finset.mul_sum]
  have hsum_le : ∑ xh : X, (q' xh).toReal * scalingFactor f df p q v d s₁ s₂ xh ≤ 1 := by
    calc ∑ xh : X, (q' xh).toReal * scalingFactor f df p q v d s₁ s₂ xh
        ≤ ∑ xh : X, (q' xh).toReal * 1 :=
          Finset.sum_le_sum fun xh _ ↦ mul_le_mul_of_nonneg_left (hc xh) ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one]; exact PMF.sum_toReal_eq_one q'
  have hdiff : ∑ x : X, (p x).toReal * (Real.log (Z' x) - Real.log (Z x)) =
      (∑ x : X, (p x).toReal * Real.log (Z' x)) - ∑ x : X, (p x).toReal * Real.log (Z x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

end KKTOptimality

end Papers.arxiv_2305_04604

end
