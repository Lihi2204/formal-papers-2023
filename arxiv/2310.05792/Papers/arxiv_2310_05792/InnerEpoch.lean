module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Process.MarkovChain
public import Papers.arxiv_2310_05792.Setup

/-!
# Within-Epoch Recursion, Trajectory Kernel, and Total-Variation Drift Bound

This module formalizes the deterministic within-epoch parameter recursion and gradient-estimator
accumulation of the two-timescale `DFO(λ)` algorithm (`alg:dfo_lambda`), constructs the
single-epoch controlled Markov trajectory kernel via Ionescu–Tulcea (`Kernel.traj`), and proves
the total-variation drift summation bound (`lem:tv_summation_bound`, Appendix F Lemma F.5) from
`arXiv:2310.05792v1` under standard Lean axioms.

## Main declarations

* **Within-epoch deterministic recursion & geometric drift bounds**:
  `Papers.arxiv_2310_05792.epochIterate`,
  `Papers.arxiv_2310_05792.epochIterate_eq_of_prefix`,
  `Papers.arxiv_2310_05792.epochGradSum`,
  `Papers.arxiv_2310_05792.epochIterate_tau_eq_sub_smul_epochGradSum`,
  `Papers.arxiv_2310_05792.measurable_onePointGradEst`,
  `Papers.arxiv_2310_05792.measurable_epochIterate`,
  `Papers.arxiv_2310_05792.measurable_epochGradSum`,
  `Papers.arxiv_2310_05792.norm_epochIterate_sub_le_sum`,
  `Papers.arxiv_2310_05792.norm_epochIterate_sub_le`,
  `Papers.arxiv_2310_05792.norm_epochGradSum_le`.
* **Single-epoch controlled Markov trajectory kernel & total-variation summation bound**:
  `Papers.arxiv_2310_05792.innerTrajKernel`,
  `Papers.arxiv_2310_05792.instIsMarkovKernelInnerTrajKernel`,
  `Papers.arxiv_2310_05792.innerTrajKernel_map_eval_zero`,
  `Papers.arxiv_2310_05792.innerTrajKernel_map_eval_succ`,
  `Papers.arxiv_2310_05792.integral_innerTrajKernel_eval`,
  `Papers.arxiv_2310_05792.integral_innerTrajKernel_step`,
  `Papers.arxiv_2310_05792.probTvDist_innerMarginal_succ_le`,
  `Papers.arxiv_2310_05792.probTvDist_innerMarginal_le_sum`,
  `Papers.arxiv_2310_05792.probTvDist_innerMarginal_le`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `problem_setup.tex`, Algorithm 1, lines 6–10: `epochIterate`,
  `epochGradSum`, `epochIterate_tau_eq_sub_smul_epochGradSum`, `innerTrajKernel`,
  `innerTrajKernel_map_eval_zero`, `innerTrajKernel_map_eval_succ`,
  `integral_innerTrajKernel_eval`.
* `appendix.tex`, `\label{lem:tv_summation_bound}` (Lemma F.5):
  `probTvDist_innerMarginal_succ_le`, `probTvDist_innerMarginal_le_sum`,
  `probTvDist_innerMarginal_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module Preorder ProbabilityTheory
  Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Deterministic Within-Epoch Recursion -/

section InnerRecursion

private lemma sum_lam_pow_sub_le {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {a m : ℕ} (ham : m ≤ a) :
    ∑ j ∈ Finset.range m, lam ^ (a - (j + 1)) ≤ lam ^ (a - m) / (1 - lam) := by
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have hrefl :
      ∑ j ∈ Finset.range m, lam ^ (a - (j + 1)) =
        ∑ k ∈ Finset.range m, lam ^ ((a - m) + k) := by
    rw [← Finset.sum_range_reflect (fun k ↦ lam ^ ((a - m) + k)) m]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.1 hj
    congr 1
    omega
  rw [hrefl]
  simp_rw [pow_add, ← Finset.mul_sum]
  calc
    lam ^ (a - m) * ∑ k ∈ Finset.range m, lam ^ k
        = lam ^ (a - m) * ((1 - lam ^ m) / (1 - lam)) := by
          rw [geom_sum_eq hlam1.ne]
          have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1.ne
          field_simp [h1m.ne', hne]
          ring
    _ ≤ lam ^ (a - m) * (1 / (1 - lam)) := by
          gcongr
          exact sub_le_self _ (pow_nonneg hlam0 m)
    _ = lam ^ (a - m) / (1 - lam) := mul_one_div _ _

variable {d : ℕ} {Z : Type*}

/-- Within-epoch parameter sequence `m ↦ θ_k^{(m + 1)}` starting at `θ` for direction `u`,
sample trajectory `z`, step size `η`, query radius `δ`, forgetting factor `lam`, and epoch
length `τ`. -/
def epochIterate (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ
  | m + 1 =>
    epochIterate ℓ δ η lam τ θ u z m -
      (η * lam ^ (τ - (m + 1))) •
        onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z m) u (z (m + 1))

/-- Definitional recursion unfolding of `epochIterate`. -/
theorem epochIterate_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) (m : ℕ) :
    epochIterate ℓ δ η lam τ θ u z m =
      Nat.rec θ
        (fun k prev ↦
          prev - (η * lam ^ (τ - (k + 1))) • onePointGradEst ℓ δ prev u (z (k + 1)))
        m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [epochIterate, ih]

/-- Base value `epochIterate ... 0 = θ`. -/
@[simp, grind =]
theorem epochIterate_zero (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) :
    epochIterate ℓ δ η lam τ θ u z 0 = θ := by rfl

/-- One-step recursion for `epochIterate` at `m + 1`. -/
@[simp, grind =]
theorem epochIterate_succ (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) (m : ℕ) :
    epochIterate ℓ δ η lam τ θ u z (m + 1) =
      epochIterate ℓ δ η lam τ θ u z m -
        (η * lam ^ (τ - (m + 1))) •
          onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z m) u (z (m + 1)) := by rfl

/-- `epochIterate ... m` depends only on the sample prefix `z 1, ..., z m`. -/
theorem epochIterate_eq_of_prefix (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) {z₁ z₂ : ℕ → Z} {m : ℕ}
    (hz : ∀ j, 1 ≤ j → j ≤ m → z₁ j = z₂ j) :
    epochIterate ℓ δ η lam τ θ u z₁ m = epochIterate ℓ δ η lam τ θ u z₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev :
        epochIterate ℓ δ η lam τ θ u z₁ m = epochIterate ℓ δ η lam τ θ u z₂ m :=
      ih fun j hj1 hjm ↦ hz j hj1 (hjm.trans (Nat.le_succ m))
    have hcur : z₁ (m + 1) = z₂ (m + 1) := hz (m + 1) (Nat.succ_pos m) le_rfl
    rw [epochIterate_succ, epochIterate_succ, hprev, hcur]

/-- Accumulated gradient-estimator sum `∑ m ∈ Icc 1 τ, lam ^ (τ - m) • g_k^{(m)}` over one
epoch. -/
def epochGradSum (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) : EuclideanSpace ℝ (Fin d) :=
  ∑ m ∈ Finset.Icc 1 τ,
    lam ^ (τ - m) • onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z (m - 1)) u (z m)

/-- Definitional unfolding of `epochGradSum`. -/
theorem epochGradSum_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) :
    epochGradSum ℓ δ η lam τ θ u z =
      ∑ m ∈ Finset.Icc 1 τ,
        lam ^ (τ - m) •
          onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z (m - 1)) u (z m) := by
  rfl

/-- `epochGradSum` depends only on the sample prefix `z 1, ..., z τ`. -/
theorem epochGradSum_eq_of_prefix (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) {z₁ z₂ : ℕ → Z}
    (hz : ∀ j, 1 ≤ j → j ≤ τ → z₁ j = z₂ j) :
    epochGradSum ℓ δ η lam τ θ u z₁ = epochGradSum ℓ δ η lam τ θ u z₂ := by
  rw [epochGradSum_def, epochGradSum_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
  have hmτ : m ≤ τ := (Finset.mem_Icc.1 hm).2
  have hprev :
      epochIterate ℓ δ η lam τ θ u z₁ (m - 1) = epochIterate ℓ δ η lam τ θ u z₂ (m - 1) :=
    epochIterate_eq_of_prefix ℓ δ η lam τ θ u fun j hj1 hjm ↦
      hz j hj1 (hjm.trans ((Nat.sub_le m 1).trans hmτ))
  rw [hprev, hz m hm1 hmτ]

/-- Expressing `epochIterate ... m` as `θ - η • ∑ j ∈ Icc 1 m, lam ^ (τ - j) • g^{(j)}`. -/
theorem epochIterate_eq_sub_smul_sum (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) (m : ℕ) :
    epochIterate ℓ δ η lam τ θ u z m =
      θ - η • ∑ j ∈ Finset.Icc 1 m,
        lam ^ (τ - j) • onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z (j - 1)) u (z j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [epochIterate_succ]
    nth_rw 1 [ih]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), smul_add, smul_smul, Nat.add_sub_cancel]
    abel

/-- At the end of an epoch `m = τ`, `epochIterate ... τ = θ - η • epochGradSum ...`. -/
theorem epochIterate_tau_eq_sub_smul_epochGradSum (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (δ η lam : ℝ) (τ : ℕ) (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) :
    epochIterate ℓ δ η lam τ θ u z τ = θ - η • epochGradSum ℓ δ η lam τ θ u z := by
  rw [epochGradSum_def]
  exact epochIterate_eq_sub_smul_sum ℓ δ η lam τ θ u z τ

section MeasurabilityAndBounds

variable [MeasurableSpace Z]

/-- Joint measurability of `(θ, u, z₀) ↦ onePointGradEst ℓ δ θ u z₀`. -/
theorem measurable_onePointGradEst {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Z ↦
      onePointGradEst ℓ δ p.1 p.2.1 p.2.2 := by
  have hu : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Z ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  have hz : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Z ↦ p.2.2 :=
    measurable_snd.comp measurable_snd
  have hshift :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Z ↦
        p.1 + δ • p.2.1 := by fun_prop
  have hval :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Z ↦
        ℓ (p.1 + δ • p.2.1) p.2.2 :=
    hℓ.comp (hshift.prodMk hz)
  have heq :
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Z ↦
        onePointGradEst ℓ δ p.1 p.2.1 p.2.2) =
      fun p ↦ ((d : ℝ) / δ) • (ℓ (p.1 + δ • p.2.1) p.2.2 • p.2.1) := by
    ext p
    rw [onePointGradEst_def]
  rw [heq]
  fun_prop

/-- Joint measurability of `(θ, u, z) ↦ epochIterate ℓ δ η lam τ θ u z m`. -/
theorem measurable_epochIterate {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η lam : ℝ) (τ m : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 m := by
  induction m with
  | zero =>
    simpa [epochIterate_zero] using measurable_fst
  | succ m ih =>
    have hgrad :
        Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
          onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 m)
            p.2.1 (p.2.2 (m + 1)) := by
      have harg :
          Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
            (epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 m, p.2.1, p.2.2 (m + 1)) :=
        ih.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_pi_apply (m + 1)).comp (measurable_snd.comp measurable_snd)))
      exact (measurable_onePointGradEst hℓ δ).comp harg
    have hstep :
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
          epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 (m + 1)) =
        fun p ↦ epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 m -
          (η * lam ^ (τ - (m + 1))) •
            onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 m)
              p.2.1 (p.2.2 (m + 1)) :=
      funext fun p ↦ epochIterate_succ ℓ δ η lam τ p.1 p.2.1 p.2.2 m
    rw [hstep]
    fun_prop

/-- Joint measurability of `(θ, u, z) ↦ epochGradSum ℓ δ η lam τ θ u z`. -/
theorem measurable_epochGradSum {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η lam : ℝ) (τ : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      epochGradSum ℓ δ η lam τ p.1 p.2.1 p.2.2 := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
        epochGradSum ℓ δ η lam τ p.1 p.2.1 p.2.2) =
      fun p ↦ ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) •
        onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 (m - 1))
          p.2.1 (p.2.2 m) :=
    funext fun p ↦ epochGradSum_def ℓ δ η lam τ p.1 p.2.1 p.2.2
  rw [heq]
  refine Finset.measurable_fun_sum _ fun m _ ↦ ?_
  have harg :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
        (epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 (m - 1), p.2.1, p.2.2 m) :=
    (measurable_epochIterate hℓ δ η lam τ (m - 1)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_apply m).comp (measurable_snd.comp measurable_snd)))
  have hgrad :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
        onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ p.1 p.2.1 p.2.2 (m - 1))
          p.2.1 (p.2.2 m) :=
    (measurable_onePointGradEst hℓ δ).comp harg
  fun_prop

/-- Step-sum norm bound for `‖epochIterate ℓ δ η lam τ θ u z m - θ‖`. -/
theorem norm_epochIterate_sub_le_sum {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G δ η lam : ℝ}
    {τ : ℕ} {θ u : EuclideanSpace ℝ (Fin d)} {z : ℕ → Z}
    (hG : HasBoundedLoss ℓ G) (hδ : 0 < δ) (hη : 0 ≤ η) (hlam : 0 ≤ lam) (hu : ‖u‖ = 1)
    (m : ℕ) :
    ‖epochIterate ℓ δ η lam τ θ u z m - θ‖ ≤
      (∑ j ∈ Finset.range m, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep :
        epochIterate ℓ δ η lam τ θ u z (m + 1) - θ =
          (epochIterate ℓ δ η lam τ θ u z m - θ) -
            (η * lam ^ (τ - (m + 1))) •
              onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z m) u (z (m + 1)) := by
      rw [epochIterate_succ]
      abel
    have hcoeff : 0 ≤ η * lam ^ (τ - (m + 1)) := mul_nonneg hη (pow_nonneg hlam _)
    have hgrad :
        ‖onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z m) u (z (m + 1))‖ ≤
          (d : ℝ) * G / δ :=
      norm_onePointGradEst_le hδ hu (hG.abs_le _ _)
    calc
      ‖epochIterate ℓ δ η lam τ θ u z (m + 1) - θ‖
          ≤ ‖epochIterate ℓ δ η lam τ θ u z m - θ‖ +
              ‖(η * lam ^ (τ - (m + 1))) •
                onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z m) u (z (m + 1))‖ := by
            rw [hstep]
            exact norm_sub_le _ _
      _ = ‖epochIterate ℓ δ η lam τ θ u z m - θ‖ +
            (η * lam ^ (τ - (m + 1))) *
              ‖onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z m) u (z (m + 1))‖ := by
            rw [norm_smul, Real.norm_of_nonneg hcoeff]
      _ ≤ (∑ j ∈ Finset.range m, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) +
            (η * lam ^ (τ - (m + 1))) * ((d : ℝ) * G / δ) :=
          add_le_add ih (mul_le_mul_of_nonneg_left hgrad hcoeff)
      _ = (∑ j ∈ Finset.range (m + 1), η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) := by
          rw [Finset.sum_range_succ, add_mul]

/-- Geometric norm bound `‖epochIterate ℓ δ η lam τ θ u z m - θ‖ ≤ η * (d * G / δ) *
(lam ^ (τ - m) / (1 - lam))` for `m ≤ τ` and `0 ≤ lam < 1`. -/
theorem norm_epochIterate_sub_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G δ η lam : ℝ}
    {τ m : ℕ} {θ u : EuclideanSpace ℝ (Fin d)} {z : ℕ → Z}
    (hG : HasBoundedLoss ℓ G) (hδ : 0 < δ) (hη : 0 ≤ η) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hu : ‖u‖ = 1) (hm : m ≤ τ) :
    ‖epochIterate ℓ δ η lam τ θ u z m - θ‖ ≤
      η * ((d : ℝ) * G / δ) * (lam ^ (τ - m) / (1 - lam)) := by
  have hsum := norm_epochIterate_sub_le_sum (τ := τ) (θ := θ) (z := z) hG hδ hη hlam0 hu m
  have hB : 0 ≤ (d : ℝ) * G / δ := div_nonneg (mul_nonneg (Nat.cast_nonneg d) hG.nonneg) hδ.le
  calc
    ‖epochIterate ℓ δ η lam τ θ u z m - θ‖
        ≤ (η * ∑ j ∈ Finset.range m, lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) := by
          simpa [Finset.mul_sum] using hsum
    _ ≤ (η * (lam ^ (τ - m) / (1 - lam))) * ((d : ℝ) * G / δ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_lam_pow_sub_le hlam0 hlam1 hm) hη) hB
    _ = η * ((d : ℝ) * G / δ) * (lam ^ (τ - m) / (1 - lam)) := by ring

/-- Norm bound `‖epochGradSum ℓ δ η lam τ θ u z‖ ≤ (d * G / δ) / (1 - lam)` for `0 ≤ lam < 1`.
-/
theorem norm_epochGradSum_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G δ η lam : ℝ}
    {τ : ℕ} {θ u : EuclideanSpace ℝ (Fin d)} {z : ℕ → Z}
    (hG : HasBoundedLoss ℓ G) (hδ : 0 < δ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hu : ‖u‖ = 1) :
    ‖epochGradSum ℓ δ η lam τ θ u z‖ ≤ ((d : ℝ) * G / δ) / (1 - lam) := by
  rw [epochGradSum_def]
  have hB : 0 ≤ (d : ℝ) * G / δ := div_nonneg (mul_nonneg (Nat.cast_nonneg d) hG.nonneg) hδ.le
  have htri :
      ‖∑ m ∈ Finset.Icc 1 τ,
          lam ^ (τ - m) • onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z (m - 1)) u (z m)‖ ≤
        ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) * ((d : ℝ) * G / δ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0 _)]
    exact mul_le_mul_of_nonneg_left (norm_onePointGradEst_le hδ hu (hG.abs_le _ _))
      (pow_nonneg hlam0 _)
  have hshift :
      ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) = ∑ j ∈ Finset.range τ, lam ^ (τ - (j + 1)) := by
    refine (Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc]
      omega
    · intro a _ b _ h
      exact Nat.succ.inj h
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by dsimp; omega⟩
    · intro _ _
      rfl
  calc
    ‖∑ m ∈ Finset.Icc 1 τ,
        lam ^ (τ - m) • onePointGradEst ℓ δ (epochIterate ℓ δ η lam τ θ u z (m - 1)) u (z m)‖
        ≤ (∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m)) * ((d : ℝ) * G / δ) := by
          simpa [Finset.sum_mul] using htri
    _ = (∑ j ∈ Finset.range τ, lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) := by
          rw [hshift]
    _ ≤ (lam ^ (τ - τ) / (1 - lam)) * ((d : ℝ) * G / δ) :=
          mul_le_mul_of_nonneg_right (sum_lam_pow_sub_le hlam0 hlam1 le_rfl) hB
    _ = ((d : ℝ) * G / δ) / (1 - lam) := by
          simp [div_eq_mul_inv, mul_comm]

end MeasurabilityAndBounds

end InnerRecursion

/-! ### 2. Single-Epoch Trajectory Kernel and Total-Variation Drift Bound -/

section InnerTrajectory

private abbrev InnerX (d : ℕ) (Z : Type*) : ℕ → Type _
  | 0 => EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Z
  | _ + 1 => Z

private abbrev instMeasurableSpaceInnerX (d : ℕ) (Z : Type*) [MeasurableSpace Z] :
    (n : ℕ) → MeasurableSpace (InnerX d Z n)
  | 0 => inferInstance
  | _ + 1 => inferInstance

attribute [local instance] instMeasurableSpaceInnerX

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private def innerInitTo
    (p : EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Z)
    (i : Finset.Iic (0 : ℕ)) : InnerX d Z i :=
  match i with
  | ⟨0, _⟩ => p
  | ⟨_ + 1, hi⟩ => absurd (Finset.mem_Iic.1 hi) (Nat.not_succ_le_zero _)

private lemma measurable_innerInitTo :
    Measurable (innerInitTo (d := d) (Z := Z)) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  rcases i with ⟨_ | k, hi⟩
  · exact measurable_id
  · exact absurd (Finset.mem_Iic.1 hi) (Nat.not_succ_le_zero _)

private def innerPathToZ (x : Π n, InnerX d Z n) : ℕ → Z
  | 0 => (x 0).2.2
  | m + 1 => x (m + 1)

private lemma measurable_innerPathToZ : Measurable (innerPathToZ (d := d) (Z := Z)) := by
  refine measurable_pi_iff.2 fun m ↦ ?_
  cases m with
  | zero => exact (measurable_snd.comp measurable_snd).comp (measurable_pi_apply 0)
  | succ m => exact measurable_pi_apply (m + 1)

private def innerExtractZ {m : ℕ} (x : Π i : Finset.Iic m, InnerX d Z i) (j : ℕ) : Z :=
  if hj : j ≤ m then
    match j with
    | 0 => (x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.2
    | k + 1 => x ⟨k + 1, Finset.mem_Iic.2 hj⟩
  else (x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.2

private lemma measurable_innerExtractZ (m : ℕ) :
    Measurable (innerExtractZ (d := d) (Z := Z) (m := m)) := by
  have hx0 : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
      (x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.2 :=
    measurable_snd.comp (measurable_snd.comp
      (measurable_pi_apply (⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ : Finset.Iic m)))
  refine measurable_pi_iff.2 fun j ↦ ?_
  by_cases hj : j ≤ m
  · cases j with
    | zero => simpa [innerExtractZ, hj] using hx0
    | succ k =>
      have hxk : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
          x (⟨k + 1, Finset.mem_Iic.2 hj⟩ : Finset.Iic m) :=
        measurable_pi_apply (⟨k + 1, Finset.mem_Iic.2 hj⟩ : Finset.Iic m)
      simpa [innerExtractZ, hj] using hxk
  · simpa [innerExtractZ, hj] using hx0

private def innerStepParam (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η lam : ℝ) (τ m : ℕ)
    (x : Π i : Finset.Iic m, InnerX d Z i) : EuclideanSpace ℝ (Fin d) × Z :=
  let x₀ := x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩
  (epochIterate ℓ δ η lam τ x₀.1 (x₀.2.1 : EuclideanSpace ℝ (Fin d)) (innerExtractZ x) m +
      δ • (x₀.2.1 : EuclideanSpace ℝ (Fin d)),
    innerExtractZ x m)

private lemma measurable_innerStepParam {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η lam : ℝ) (τ m : ℕ) :
    Measurable (innerStepParam ℓ δ η lam τ m :
      (Π i : Finset.Iic m, InnerX d Z i) → EuclideanSpace ℝ (Fin d) × Z) := by
  have hx₀ : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
      x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ := measurable_pi_apply _
  have hθ : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
      (x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).1 := measurable_fst.comp hx₀
  have hu : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
      ((x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.1 : EuclideanSpace ℝ (Fin d)) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp hx₀))
  have hz : Measurable (innerExtractZ (d := d) (Z := Z) (m := m)) := measurable_innerExtractZ m
  have hit : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
      epochIterate ℓ δ η lam τ (x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).1
        ((x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.1 : EuclideanSpace ℝ (Fin d))
        (innerExtractZ x) m :=
    (measurable_epochIterate hℓ δ η lam τ m).comp (hθ.prodMk (hu.prodMk hz))
  have hzm : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦ innerExtractZ x m :=
    (measurable_pi_apply m).comp hz
  change Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
    (epochIterate ℓ δ η lam τ (x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).1
        ((x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.1 : EuclideanSpace ℝ (Fin d))
        (innerExtractZ x) m +
      δ • ((x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.1 : EuclideanSpace ℝ (Fin d)),
      innerExtractZ x m)
  fun_prop

private def innerStepKernel {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (δ η lam : ℝ) (τ m : ℕ) : Kernel (Π i : Finset.Iic m, InnerX d Z i) (InnerX d Z (m + 1)) :=
  hT.controlledKernel.comap (innerStepParam ℓ δ η lam τ m)
    (measurable_innerStepParam hℓ δ η lam τ m)

private instance instIsMarkovKernelInnerStepKernel
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η lam : ℝ) (τ m : ℕ) :
    IsMarkovKernel (innerStepKernel hT ℓ hℓ δ η lam τ m) :=
  inferInstanceAs (IsMarkovKernel (hT.controlledKernel.comap _ _))

/-- Single-epoch Ionescu–Tulcea trajectory kernel: given initial `(θ, u, z₀)`, generates the
controlled Markov trajectory `ℕ → Z` using `T (epochIterate ... m + δ • u)` at step `m → m + 1`.
-/
def innerTrajKernel {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (δ η lam : ℝ) (τ : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Z) (ℕ → Z) :=
  ((Kernel.traj (innerStepKernel hT ℓ hℓ δ η lam τ) 0).comap
    innerInitTo measurable_innerInitTo).map innerPathToZ

/-- `innerTrajKernel` is a Markov kernel when each `T θ` is a Markov kernel. -/
instance instIsMarkovKernelInnerTrajKernel
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η lam : ℝ) (τ : ℕ) :
    IsMarkovKernel (innerTrajKernel hT ℓ hℓ δ η lam τ) := by
  rw [innerTrajKernel]
  exact Kernel.IsMarkovKernel.map _ measurable_innerPathToZ

/-- Time-`0` marginal of `innerTrajKernel` at `(θ, u, z₀)` is `Measure.dirac z₀`. -/
@[simp]
theorem innerTrajKernel_map_eval_zero {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (δ η lam : ℝ) (τ : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₀ : Z) :
    (innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀)).map (fun z ↦ z 0) = Measure.dirac z₀ := by
  rw [innerTrajKernel, Kernel.map_apply _ measurable_innerPathToZ,
    Kernel.comap_apply, Measure.map_map (measurable_pi_apply 0) measurable_innerPathToZ]
  let proj0 : (Π i : Finset.Iic (0 : ℕ), InnerX d Z i) → Z :=
    fun y ↦ (y (⟨0, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic (0 : ℕ))).2.2
  have hproj0 : Measurable proj0 :=
    measurable_snd.comp (measurable_snd.comp
      (measurable_pi_apply (⟨0, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic (0 : ℕ))))
  have hcomp :
      ((fun z : ℕ → Z ↦ z 0) ∘ innerPathToZ (d := d) (Z := Z)) =
        proj0 ∘ frestrictLe (π := InnerX d Z) 0 := by
    ext x
    rfl
  rw [hcomp, ← Measure.map_map hproj0 (measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    Measure.map_dirac' hproj0]
  rfl

omit [MeasurableSpace Z] in
private lemma innerExtractZ_frestrictLe_update {m : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₀ : Z)
    (y : Π n, InnerX d Z n) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    innerExtractZ (frestrictLe m (updateFinset y (Finset.Iic 0) (innerInitTo (θ, u, z₀)))) j =
      innerPathToZ (updateFinset y (Finset.Iic 0) (innerInitTo (θ, u, z₀))) j := by
  cases j with
  | zero => exact absurd hj1 (Nat.not_succ_le_zero 0)
  | succ k =>
    simp [innerExtractZ, hjm, frestrictLe_apply, innerPathToZ]

/-- Measurability of the time-`m` parameter-and-state map along an epoch sample path `ℕ → Z`. -/
theorem measurable_innerPathStepParam {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η lam : ℝ) (τ m : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Measurable fun z : ℕ → Z ↦
      (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m +
        δ • (u : EuclideanSpace ℝ (Fin d)), z m) := by
  have hit : Measurable fun z : ℕ → Z ↦
      epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m :=
    (measurable_epochIterate hℓ δ η lam τ m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact (hit.add measurable_const).prodMk (measurable_pi_apply m)

/-- Forward marginal transition identity for `innerTrajKernel` at step `m + 1`. -/
theorem innerTrajKernel_map_eval_succ {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (δ η lam : ℝ) (τ m : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₀ : Z) :
    (innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀)).map (fun z ↦ z (m + 1)) =
      (hT.controlledKernel.comap
        (fun z : ℕ → Z ↦
          (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m +
            δ • (u : EuclideanSpace ℝ (Fin d)), z m))
        (measurable_innerPathStepParam hℓ δ η lam τ m θ u)) ∘ₘ
        innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀) := by
  let κ := innerStepKernel hT ℓ hℓ δ η lam τ
  let x₀ := innerInitTo (d := d) (Z := Z) (θ, u, z₀)
  let Ptraj := Kernel.traj κ 0 x₀
  let κz : Kernel (ℕ → Z) Z := hT.controlledKernel.comap
    (fun z : ℕ → Z ↦
      (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m +
        δ • (u : EuclideanSpace ℝ (Fin d)), z m))
    (measurable_innerPathStepParam hℓ δ η lam τ m θ u)
  have hL :
      (innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀)).map (fun z ↦ z (m + 1)) =
        (κ m) ∘ₘ (Ptraj.map (frestrictLe m)) := by
    dsimp only [Ptraj, κ, x₀]
    rw [innerTrajKernel, Kernel.map_apply _ measurable_innerPathToZ, Kernel.comap_apply,
      Measure.map_map (measurable_pi_apply (m + 1)) measurable_innerPathToZ]
    have hcomp :
        (fun z : ℕ → Z ↦ z (m + 1)) ∘ innerPathToZ (d := d) (Z := Z) =
          fun y : Π n, InnerX d Z n ↦ y (m + 1) := rfl
    rw [hcomp, Kernel.traj_map_frestrictLe_apply (κ := κ) 0 m x₀,
      ← Measure.snd_compProd,
      Kernel.partialTraj_compProd_eq_map_traj (κ := κ) (x₀ := x₀) (Nat.zero_le m),
      Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    rfl
  have hR :
      κz ∘ₘ innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀) =
        (κ m) ∘ₘ (Ptraj.map (frestrictLe m)) := by
    dsimp only [Ptraj, κ, x₀]
    rw [innerTrajKernel, Kernel.map_apply _ measurable_innerPathToZ, Kernel.comap_apply,
      Measure.bind_map measurable_innerPathToZ.aemeasurable κz.aemeasurable]
    nth_rw 1 [← Kernel.traj_map_updateFinset (κ := κ) x₀]
    nth_rw 2 [← Kernel.traj_map_updateFinset (κ := κ) x₀]
    have hf_upd : Measurable fun x : Π n, InnerX d Z n ↦ updateFinset x (Finset.Iic 0) x₀ :=
      measurable_updateFinset_left
    have hg_kz : Measurable fun a : Π n, InnerX d Z n ↦ κz (innerPathToZ a) :=
      κz.measurable.comp measurable_innerPathToZ
    rw [Measure.bind_map hf_upd.aemeasurable hg_kz.aemeasurable,
      Measure.map_map (measurable_frestrictLe m) hf_upd,
      Measure.bind_map ((measurable_frestrictLe m).comp hf_upd).aemeasurable (κ m).aemeasurable]
    congr 1
    ext y : 1
    simp only [Function.comp_apply, Kernel.coe_comap, κz, κ, innerStepKernel, innerStepParam]
    have hy0 : updateFinset y (Finset.Iic 0) x₀ 0 = (θ, u, z₀) := by
      simp [updateFinset, x₀, innerInitTo]
    have h_it :
        epochIterate ℓ δ η lam τ
            (frestrictLe m (updateFinset y (Finset.Iic 0) x₀)
              ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).1
            ((frestrictLe m (updateFinset y (Finset.Iic 0) x₀)
              ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.1 : EuclideanSpace ℝ (Fin d))
            (innerExtractZ (frestrictLe m (updateFinset y (Finset.Iic 0) x₀))) m =
          epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d))
            (innerPathToZ (updateFinset y (Finset.Iic 0) x₀)) m := by
      rw [frestrictLe_apply, hy0]
      exact epochIterate_eq_of_prefix ℓ δ η lam τ θ _
        fun j hj1 hjm ↦ innerExtractZ_frestrictLe_update θ u z₀ y j hj1 hjm
    have h_zm :
        innerExtractZ (frestrictLe m (updateFinset y (Finset.Iic 0) x₀)) m =
          innerPathToZ (updateFinset y (Finset.Iic 0) x₀) m := by
      cases m with
      | zero => simp [innerExtractZ, frestrictLe_apply, hy0, innerPathToZ]
      | succ k => simp [innerExtractZ, frestrictLe_apply, innerPathToZ]
    have h_u0 :
        (frestrictLe m (updateFinset y (Finset.Iic 0) x₀)
          ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.1 = u := by
      rw [frestrictLe_apply, hy0]
    rw [h_it, h_zm, h_u0]
  exact hL.trans hR.symm

/-- Expectation of a time-`m` observable `zSeq ↦ g (zSeq m)` under `innerTrajKernel` equals its
integral against the time-`m` marginal pushforward measure. -/
theorem integral_innerTrajKernel_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (δ η lam : ℝ) (τ m : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₀ : Z)
    {g : Z → F}
    (hg : AEStronglyMeasurable g
      ((innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀)).map (fun zSeq ↦ zSeq m))) :
    ∫ zSeq, g (zSeq m) ∂innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀) =
      ∫ z, g z ∂((innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀)).map (fun zSeq ↦ zSeq m)) :=
  (integral_map (measurable_pi_apply m).aemeasurable hg).symm

/-- **One-step within-epoch conditional expectation (`innerTrajKernel` disintegration)**: for any
bounded strongly measurable `g : (EuclideanSpace ℝ (Fin d) × Z) → Z → F`, conditioning on the
inner trajectory through step `m` replaces `z (m + 1)` by an inner integral against
`T (epochIterate ... m + δ • u) (z m)`. -/
theorem integral_innerTrajKernel_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (δ η lam : ℝ) (τ m : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₀ : Z)
    {g : (EuclideanSpace ℝ (Fin d) × Z) → Z → F}
    (hg_meas : StronglyMeasurable (Function.uncurry g))
    (hg_bdd : ∃ C : ℝ, ∀ st z', ‖g st z'‖ ≤ C) :
    ∫ z, g (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m, z m) (z (m + 1))
        ∂innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀) =
      ∫ z,
        (∫ z', g (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m, z m) z'
          ∂T (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m +
            δ • (u : EuclideanSpace ℝ (Fin d))) (z m))
        ∂innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀) := by
  obtain ⟨C, hC⟩ := hg_bdd
  let κ := innerStepKernel hT ℓ hℓ δ η lam τ
  let x₀ := innerInitTo (d := d) (Z := Z) (θ, u, z₀)
  let Ptraj := Kernel.traj κ 0 x₀
  let prePair : (Π i : Finset.Iic m, InnerX d Z i) → EuclideanSpace ℝ (Fin d) × Z := fun x ↦
    let p₀ := x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩
    (epochIterate ℓ δ η lam τ p₀.1 (p₀.2.1 : EuclideanSpace ℝ (Fin d)) (innerExtractZ x) m,
      innerExtractZ x m)
  have hprePair_meas : Measurable prePair := by
    have hp₀ : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
        x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ := measurable_pi_apply _
    have hθx : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
        (x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).1 := measurable_fst.comp hp₀
    have hux : Measurable fun x : Π i : Finset.Iic m, InnerX d Z i ↦
        ((x ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.1 : EuclideanSpace ℝ (Fin d)) :=
      measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp hp₀))
    have hzx : Measurable (innerExtractZ (d := d) (Z := Z) (m := m)) := measurable_innerExtractZ m
    exact ((measurable_epochIterate hℓ δ η lam τ m).comp
      (hθx.prodMk (hux.prodMk hzx))).prodMk ((measurable_pi_apply m).comp hzx)
  let h : (Π i : Finset.Iic m, InnerX d Z i) → InnerX d Z (m + 1) → F :=
    fun x z' ↦ g (prePair x) z'
  have hh_meas : StronglyMeasurable (Function.uncurry h) :=
    hg_meas.comp_measurable (hprePair_meas.prodMap measurable_id)
  let φ : (Π n, InnerX d Z n) → (Π i : Finset.Iic m, InnerX d Z i) × InnerX d Z (m + 1) :=
    fun y ↦ (frestrictLe m y, y (m + 1))
  have hφ : Measurable φ := (measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
  have hmap_law : (Ptraj.map (frestrictLe m)) ⊗ₘ κ m = Ptraj.map φ := by
    dsimp only [Ptraj, κ, φ]
    rw [Kernel.traj_map_frestrictLe_apply (κ := κ) 0 m x₀]
    exact Kernel.partialTraj_compProd_eq_map_traj (κ := κ) (x₀ := x₀) (Nat.zero_le m)
  have hh_int : Integrable (Function.uncurry h) ((Ptraj.map (frestrictLe m)) ⊗ₘ κ m) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q ↦ hC (prePair q.1) q.2)
  let stMap : (ℕ → Z) → EuclideanSpace ℝ (Fin d) × Z := fun z ↦
    (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m, z m)
  have hstMap : Measurable stMap :=
    ((measurable_epochIterate hℓ δ η lam τ m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk
      (measurable_pi_apply m)
  have hupd_id : Ptraj.map (fun y ↦ updateFinset y (Finset.Iic 0) x₀) = Ptraj :=
    Kernel.traj_map_updateFinset (κ := κ) x₀
  have hpre_eq (y : Π n, InnerX d Z n) :
      prePair (frestrictLe m (updateFinset y (Finset.Iic 0) x₀)) =
        stMap (innerPathToZ (updateFinset y (Finset.Iic 0) x₀)) := by
    have hy0 : updateFinset y (Finset.Iic 0) x₀ 0 = (θ, u, z₀) := by
      simp [updateFinset, x₀, innerInitTo]
    ext1
    · dsimp only [prePair, stMap]
      rw [frestrictLe_apply, hy0]
      exact epochIterate_eq_of_prefix ℓ δ η lam τ θ _
        fun j hj1 hjm ↦ innerExtractZ_frestrictLe_update θ u z₀ y j hj1 hjm
    · dsimp only [prePair, stMap]
      cases m with
      | zero => simp [innerExtractZ, frestrictLe_apply, hy0, innerPathToZ]
      | succ k => simp [innerExtractZ, frestrictLe_apply, innerPathToZ]
  have hker_eq (y : Π n, InnerX d Z n) :
      κ m (frestrictLe m (updateFinset y (Finset.Iic 0) x₀)) =
        T (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d))
          (innerPathToZ (updateFinset y (Finset.Iic 0) x₀)) m +
            δ • (u : EuclideanSpace ℝ (Fin d)))
          (innerPathToZ (updateFinset y (Finset.Iic 0) x₀) m) := by
    have hy0 : updateFinset y (Finset.Iic 0) x₀ 0 = (θ, u, z₀) := by
      simp [updateFinset, x₀, innerInitTo]
    simp only [κ, innerStepKernel, Kernel.comap_apply, innerStepParam,
      HasSmoothKernel.controlledKernel_apply]
    have h1 := congrArg Prod.fst (hpre_eq y)
    have h2 := congrArg Prod.snd (hpre_eq y)
    dsimp only [prePair, stMap] at h1 h2
    have hu0 : (frestrictLe m (updateFinset y (Finset.Iic 0) x₀)
        ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).2.1 = u := by
      rw [frestrictLe_apply, hy0]
    rw [h1, h2, hu0]
  have hLHS_meas : StronglyMeasurable fun z : ℕ → Z ↦ g (stMap z) (z (m + 1)) :=
    hg_meas.comp_measurable (hstMap.prodMk (measurable_pi_apply (m + 1)))
  have hRHS_meas : StronglyMeasurable fun z : ℕ → Z ↦
      ∫ z', g (stMap z) z'
        ∂T ((stMap z).1 + δ • (u : EuclideanSpace ℝ (Fin d))) (stMap z).2 := by
    let κst : Kernel (EuclideanSpace ℝ (Fin d) × Z) Z :=
      hT.controlledKernel.comap (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
        (p.1 + δ • (u : EuclideanSpace ℝ (Fin d)), p.2)) (by fun_prop)
    have hsm : StronglyMeasurable fun p : EuclideanSpace ℝ (Fin d) × Z ↦ ∫ z', g p z' ∂κst p :=
      hg_meas.integral_kernel_prod_right
    simpa [Function.comp_def, κst, Kernel.comap_apply] using hsm.comp_measurable hstMap
  have hL : ∫ z, g (stMap z) (z (m + 1)) ∂innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀) =
      ∫ y, Function.uncurry h (φ y) ∂Ptraj := by
    rw [innerTrajKernel, Kernel.map_apply _ measurable_innerPathToZ, Kernel.comap_apply,
      integral_map measurable_innerPathToZ.aemeasurable hLHS_meas.aestronglyMeasurable]
    change ∫ y, ((fun z ↦ g (stMap z) (z (m + 1))) ∘ innerPathToZ) y ∂Ptraj =
      ∫ y, (Function.uncurry h ∘ φ) y ∂Ptraj
    nth_rw 1 [← hupd_id]
    rw [integral_map (measurable_updateFinset_left).aemeasurable
      (hLHS_meas.comp_measurable measurable_innerPathToZ).aestronglyMeasurable]
    nth_rw 2 [← hupd_id]
    rw [integral_map (measurable_updateFinset_left).aemeasurable
      (hh_meas.comp_measurable hφ).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, Function.uncurry, h, φ]
    rw [hpre_eq y]
    rfl
  have hR : ∫ z, (∫ z', g (stMap z) z'
        ∂T ((stMap z).1 + δ • (u : EuclideanSpace ℝ (Fin d))) (stMap z).2)
        ∂innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀) =
      ∫ x, (∫ z', h x z' ∂κ m x) ∂(Ptraj.map (frestrictLe m)) := by
    rw [innerTrajKernel, Kernel.map_apply _ measurable_innerPathToZ, Kernel.comap_apply,
      integral_map measurable_innerPathToZ.aemeasurable hRHS_meas.aestronglyMeasurable]
    change ∫ y, ((fun z ↦ ∫ z', g (stMap z) z'
        ∂T ((stMap z).1 + δ • (u : EuclideanSpace ℝ (Fin d))) (stMap z).2) ∘ innerPathToZ) y
        ∂Ptraj =
      ∫ x, (∫ z', h x z' ∂κ m x) ∂(Ptraj.map (frestrictLe m))
    nth_rw 1 [← hupd_id]
    rw [integral_map (measurable_updateFinset_left).aemeasurable
      (hRHS_meas.comp_measurable measurable_innerPathToZ).aestronglyMeasurable]
    rw [integral_map (measurable_frestrictLe m).aemeasurable
      hh_meas.integral_kernel_prod_right.aestronglyMeasurable]
    change _ = ∫ y, ((fun x ↦ ∫ z', h x z' ∂κ m x) ∘ frestrictLe m) y ∂Ptraj
    nth_rw 2 [← hupd_id]
    rw [integral_map (measurable_updateFinset_left).aemeasurable
      (hh_meas.integral_kernel_prod_right.comp_measurable
        (measurable_frestrictLe m)).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, h]
    rw [hpre_eq y, hker_eq y]
  rw [hL, hR, ← integral_map hφ.aemeasurable (hmap_law ▸ hh_int.aestronglyMeasurable),
    ← hmap_law, Measure.integral_compProd hh_int]
  rfl

/-- One-step total-variation recursion along an epoch: if `‖epochIterate ... m - θ‖ ≤ B`
uniformly in `z`, then the total-variation distance between the time-`(m + 1)` marginal of
`innerTrajKernel` and the homogeneous reference chain `markovChainLaw (dirac z₀) (T (θ + δ • u))`
increases by at most `L₂ * B`. -/
theorem probTvDist_innerMarginal_succ_le {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {δ η lam : ℝ} {τ m : ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {z₀ : Z}
    {B : ℝ} (hB : ∀ z : ℕ → Z,
      ‖epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m - θ‖ ≤ B) :
    probTvDist
        ((innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀)).map (fun z ↦ z (m + 1)))
        ((markovChainLaw (Measure.dirac z₀) (T (θ + δ • (u : EuclideanSpace ℝ (Fin d))))).map
          (fun z ↦ z (m + 1))) ≤
      L₂ * B +
        probTvDist
          ((innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀)).map (fun z ↦ z m))
          ((markovChainLaw (Measure.dirac z₀) (T (θ + δ • (u : EuclideanSpace ℝ (Fin d))))).map
            (fun z ↦ z m)) := by
  set P := innerTrajKernel hT ℓ hℓ δ η lam τ (θ, u, z₀)
  set κref := T (θ + δ • (u : EuclideanSpace ℝ (Fin d)))
  set μm := P.map (fun z ↦ z m)
  set νm := (markovChainLaw (Measure.dirac z₀) κref).map (fun z ↦ z m)
  let κz : Kernel (ℕ → Z) Z := hT.controlledKernel.comap
    (fun z : ℕ → Z ↦
      (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m +
        δ • (u : EuclideanSpace ℝ (Fin d)), z m))
    (measurable_innerPathStepParam hℓ δ η lam τ m θ u)
  let κconst : Kernel (ℕ → Z) Z := κref.comap (fun z : ℕ → Z ↦ z m) (measurable_pi_apply m)
  have hP_succ : P.map (fun z ↦ z (m + 1)) = κz ∘ₘ P :=
    innerTrajKernel_map_eval_succ hT ℓ hℓ δ η lam τ m θ u z₀
  have hconst_comp : κconst ∘ₘ P = κref ∘ₘ μm := by
    dsimp only [μm]
    rw [Measure.bind_map (measurable_pi_apply m).aemeasurable κref.aemeasurable]
    rfl
  have hν_succ :
      (markovChainLaw (Measure.dirac z₀) κref).map (fun z ↦ z (m + 1)) = κref ∘ₘ νm :=
    markovChainLaw_map_eval_succ (Measure.dirac z₀) κref m
  have h1 : probTvDist (κz ∘ₘ P) (κconst ∘ₘ P) ≤ L₂ * B := by
    have hle : ∀ z : ℕ → Z, probTvDist (κz z) (κconst z) ≤ L₂ * B := fun z ↦ by
      simp only [κz, κconst, Kernel.comap_apply, HasSmoothKernel.controlledKernel_apply, κref]
      refine (hT.probTvDist_le _ _ (z m)).trans ?_
      rw [show (epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m +
          δ • (u : EuclideanSpace ℝ (Fin d))) -
          (θ + δ • (u : EuclideanSpace ℝ (Fin d))) =
          epochIterate ℓ δ η lam τ θ (u : EuclideanSpace ℝ (Fin d)) z m - θ by abel]
      exact mul_le_mul_of_nonneg_left (hB z) hT.nonneg
    exact (probTvDist_comp_same_le_integral_of_le κz κconst P (integrable_const (L₂ * B)) hle
      ).trans_eq (by simp)
  have h2 : probTvDist (κref ∘ₘ μm) (κref ∘ₘ νm) ≤ probTvDist μm νm :=
    probTvDist_comp_le κref μm νm
  rw [hP_succ, hν_succ]
  exact (probTvDist_triangle (κz ∘ₘ P) (κref ∘ₘ μm) (κref ∘ₘ νm)).trans
    (add_le_add (hconst_comp ▸ h1) h2)

private lemma markovChainLaw_dirac_map_eval {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (z₀ : α) (m : ℕ) :
    (markovChainLaw (Measure.dirac z₀) κ).map (fun z ↦ z m) = (κ ^ m) z₀ := by
  rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]

private lemma kernel_pow_zero_apply {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (x : α) : (κ ^ 0) x = Measure.dirac x := by
  rw [pow_zero]
  exact Kernel.id_apply x

/-- Step-sum total-variation drift bound: for all `m : ℕ`,
`probTvDist (μ m) ((T (θ + δ • u) ^ m) z₀) ≤ L₂ * ∑ l < m, (∑ j < l, η * lam ^ (τ - (j + 1)))
* (d * G / δ)`. -/
theorem probTvDist_innerMarginal_le_sum {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G δ η lam : ℝ} {τ : ℕ}
    (hG : HasBoundedLoss ℓ G) (hδ : 0 < δ) (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₀ : Z)
    (m : ℕ) :
    probTvDist
        ((innerTrajKernel hT ℓ hG.measurable_uncurry δ η lam τ (θ, u, z₀)).map (fun z ↦ z m))
        ((T (θ + δ • (u : EuclideanSpace ℝ (Fin d))) ^ m) z₀) ≤
      L₂ * ∑ l ∈ Finset.range m,
        (∑ j ∈ Finset.range l, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) := by
  set κref := T (θ + δ • (u : EuclideanSpace ℝ (Fin d)))
  have hnu (k : ℕ) :
      (markovChainLaw (Measure.dirac z₀) κref).map (fun z ↦ z k) = (κref ^ k) z₀ :=
    markovChainLaw_dirac_map_eval κref z₀ k
  induction m with
  | zero =>
    rw [innerTrajKernel_map_eval_zero, kernel_pow_zero_apply, probTvDist_self]
    simp
  | succ m ih =>
    rw [← hnu (m + 1)]
    have hsucc := probTvDist_innerMarginal_succ_le hT hG.measurable_uncurry (δ := δ) (η := η)
      (lam := lam) (τ := τ) (m := m) (θ := θ) (u := u) (z₀ := z₀)
      (B := (∑ j ∈ Finset.range m, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ))
      fun z ↦ norm_epochIterate_sub_le_sum hG hδ hη hlam (norm_eq_of_mem_sphere u) m
    rw [hnu m] at hsucc
    calc
      probTvDist
          ((innerTrajKernel hT ℓ hG.measurable_uncurry δ η lam τ (θ, u, z₀)).map
            (fun z ↦ z (m + 1)))
          ((markovChainLaw (Measure.dirac z₀) κref).map (fun z ↦ z (m + 1)))
          ≤ L₂ * ((∑ j ∈ Finset.range m, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ)) +
              probTvDist
                ((innerTrajKernel hT ℓ hG.measurable_uncurry δ η lam τ (θ, u, z₀)).map
                  (fun z ↦ z m))
                ((κref ^ m) z₀) := hsucc
      _ ≤ L₂ * ((∑ j ∈ Finset.range m, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ)) +
            L₂ * ∑ l ∈ Finset.range m,
              (∑ j ∈ Finset.range l, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) := by
          gcongr
      _ = L₂ * ∑ l ∈ Finset.range (m + 1),
            (∑ j ∈ Finset.range l, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) := by
          rw [Finset.sum_range_succ, mul_add, add_comm]

/-- Geometric total-variation summation bound: for `0 < δ`, `0 ≤ η`, `0 ≤ lam < 1`, and `m ≤ τ`,
`probTvDist (μ m) ((T (θ + δ • u) ^ m) z₀) ≤ L₂ * η * (d * G / δ) *
(lam ^ (τ - m + 1) / (1 - lam) ^ 2)`. -/
theorem probTvDist_innerMarginal_le {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G δ η lam : ℝ} {τ m : ℕ}
    (hG : HasBoundedLoss ℓ G) (hδ : 0 < δ) (hη : 0 ≤ η) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hm : m ≤ τ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₀ : Z) :
    probTvDist
        ((innerTrajKernel hT ℓ hG.measurable_uncurry δ η lam τ (θ, u, z₀)).map (fun z ↦ z m))
        ((T (θ + δ • (u : EuclideanSpace ℝ (Fin d))) ^ m) z₀) ≤
      L₂ * η * ((d : ℝ) * G / δ) * (lam ^ (τ - m + 1) / (1 - lam) ^ 2) := by
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have hB : 0 ≤ (d : ℝ) * G / δ := div_nonneg (mul_nonneg (Nat.cast_nonneg d) hG.nonneg) hδ.le
  cases m with
  | zero =>
    rw [innerTrajKernel_map_eval_zero, kernel_pow_zero_apply, probTvDist_self]
    exact mul_nonneg (mul_nonneg (mul_nonneg hT.nonneg hη) hB)
      (div_nonneg (pow_nonneg hlam0 _) (sq_nonneg _))
  | succ k =>
    have hsum := probTvDist_innerMarginal_le_sum (τ := τ) hT hG hδ hη hlam0 θ u z₀ (k + 1)
    have hterm :
        ∑ l ∈ Finset.range (k + 1),
            (∑ j ∈ Finset.range l, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) ≤
          ∑ l ∈ Finset.range (k + 1), η * ((d : ℝ) * G / δ) * (lam ^ (τ - l) / (1 - lam)) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlt : l ≤ τ := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans (Nat.le_of_succ_le hm)
      calc
        (∑ j ∈ Finset.range l, η * lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ)
            = (η * ∑ j ∈ Finset.range l, lam ^ (τ - (j + 1))) * ((d : ℝ) * G / δ) := by
              rw [Finset.mul_sum]
        _ ≤ (η * (lam ^ (τ - l) / (1 - lam))) * ((d : ℝ) * G / δ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sum_lam_pow_sub_le hlam0 hlam1 hlt) hη) hB
        _ = η * ((d : ℝ) * G / δ) * (lam ^ (τ - l) / (1 - lam)) := by ring
    have hlam_sum :
        ∑ l ∈ Finset.range (k + 1), lam ^ (τ - l) ≤ lam ^ (τ - (k + 1) + 1) / (1 - lam) := by
      let e : ℕ := τ - (k + 1) + 1
      have hrefl :
          ∑ l ∈ Finset.range (k + 1), lam ^ (τ - l) =
            ∑ s ∈ Finset.range (k + 1), lam ^ (e + s) := by
        rw [← Finset.sum_range_reflect (fun s ↦ lam ^ (e + s)) (k + 1)]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l < k + 1 := Finset.mem_range.1 hl
        congr 1
        dsimp only [e]
        omega
      rw [hrefl]
      have hpow (s : ℕ) : lam ^ (e + s) = lam ^ e * lam ^ s := pow_add lam e s
      simp_rw [hpow, ← Finset.mul_sum]
      calc
        lam ^ e * ∑ s ∈ Finset.range (k + 1), lam ^ s
            = lam ^ e * ((1 - lam ^ (k + 1)) / (1 - lam)) := by
              rw [geom_sum_eq hlam1.ne]
              have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1.ne
              field_simp [h1m.ne', hne]
              ring
        _ ≤ lam ^ e * (1 / (1 - lam)) := by
              gcongr
              exact sub_le_self _ (pow_nonneg hlam0 _)
        _ = lam ^ (τ - (k + 1) + 1) / (1 - lam) := mul_one_div _ _
    calc
      probTvDist
          ((innerTrajKernel hT ℓ hG.measurable_uncurry δ η lam τ (θ, u, z₀)).map
            (fun z ↦ z (k + 1)))
          ((T (θ + δ • (u : EuclideanSpace ℝ (Fin d))) ^ (k + 1)) z₀)
          ≤ L₂ * ∑ l ∈ Finset.range (k + 1),
              η * ((d : ℝ) * G / δ) * (lam ^ (τ - l) / (1 - lam)) :=
            hsum.trans (mul_le_mul_of_nonneg_left hterm hT.nonneg)
      _ = L₂ * (η * ((d : ℝ) * G / δ) / (1 - lam) *
            ∑ l ∈ Finset.range (k + 1), lam ^ (τ - l)) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
      _ ≤ L₂ * (η * ((d : ℝ) * G / δ) / (1 - lam) * (lam ^ (τ - (k + 1) + 1) / (1 - lam))) := by
            gcongr
            exact hT.nonneg
      _ = L₂ * η * ((d : ℝ) * G / δ) * (lam ^ (τ - (k + 1) + 1) / (1 - lam) ^ 2) := by
            field_simp [h1m.ne', hδ.ne']

end InnerTrajectory

end Papers.arxiv_2310_05792
