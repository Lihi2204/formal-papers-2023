module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papachristou, M. Amin Rahimian,
   "Differentially Private Distributed Estimation and Learning", arXiv:2306.15865 (v1),
   https://arxiv.org/abs/2306.15865v1, DOI: https://doi.org/10.1080/24725854.2024.2337068.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2306_15865.DynamicNetworks
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Dynamic Online Learning: Divergence Counterexample and Almost-Sure Convergence

Formalization of Appendix C.1 Proposition C.2 of Papachristou
and Rahimian (*Differentially Private Distributed Estimation and Learning*, `arXiv:2306.15865v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_15865.paperDynamicOnline`,
  `Papers.arxiv_2306_15865.erratum_propC2_verbatim_diverges`: verbatim
  `\label{supp:eq:time_varying}` update and proof that on $K_2$ with unit signals and zero
  noise it diverges as $\sum 1/k$.
- `Papers.arxiv_2306_15865.repairedDynamicOnlineSignal`,
  `Papers.arxiv_2306_15865.repairedDynamicOnlineNetwork`: repaired time-varying Signal DP and
  Network DP online learning updates.
- `Papers.arxiv_2306_15865.ae_tendsto_avg_repairedDynamicOnline`,
  `Papers.arxiv_2306_15865.repairedDynamicOnline_ae_tendsto`,
  `Papers.arxiv_2306_15865.repairedDynamicOnlineNetwork_ae_tendsto`: a.s. convergence to
  $m \mathbf{1}$ via `MeasureTheory.IsAlmostSupermartingale` under $B$-connected graphs.
- `Papers.arxiv_2306_15865.repairedDynamicOnline_ae_tendsto_witness`: concrete joint witness on
  an infinite i.i.d. Rademacher process over $K_2$.

## Source correspondence

From `linear_updates.tex` (`arXiv:2306.15865v1`), Appendix
`\label{app:extensions-dynamic}` (`\label{supp:eq:time_varying}`, Prop. C.2, lines 917--933):
`paperDynamicOnline`, `repairedDynamicOnlineSignal`, `repairedDynamicOnlineNetwork`,
`repairedDynamicOnline_ae_tendsto`, `repairedDynamicOnlineNetwork_ae_tendsto`.

## Formalization Notes

- Appendix `\label{app:extensions-dynamic}` (`\label{supp:eq:time_varying}`, lines 919--921)
  writes $\nu_t = \frac{t-1}{t}\nu_{t-1} + \frac{1}{t}A(t)\nu_{t-1} + \frac{1}{t}(\xi_t + d_t)$,
  whose weights on $\nu_{t-1}$ and $A(t)\nu_{t-1}$ already sum to $1$; with constant unit signals
  and zero noise on $K_2$, it equals $\sum_{k=1}^t \frac{1}{k}\mathbf{1}$ and diverges
  (`erratum_propC2_verbatim_diverges`). Repaired in `repairedDynamicOnlineSignal` and
  `repairedDynamicOnlineNetwork` with explicit $B$-connectivity and martingale-difference
  hypotheses.
-/

public section
namespace Papers.arxiv_2306_15865
open Filter MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped Topology ENNReal

/-! ### Verbatim Equation and Harmonic Divergence Counterexample -/

/-- Verbatim time-varying online learning recurrence from Appendix C.1:
$\nu_{t+1} = \frac{t}{t+1}\nu_t + \frac{1}{t+1}A(t+1)\nu_t +
\frac{1}{t+1}(\xi(s_{t+1}) + d_{t+1})$. -/
noncomputable def paperDynamicOnline {S : Type*} {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => ν₀
  | t + 1 => ((t : ℝ) / ((t : ℝ) + 1)) • paperDynamicOnline A ξ s d ν₀ t +
      (1 / ((t : ℝ) + 1)) • (A (t + 1) *ᵥ paperDynamicOnline A ξ s d ν₀ t) +
      (1 / ((t : ℝ) + 1)) • (statVec ξ (s (t + 1)) + d (t + 1))

lemma paperDynamicOnline_def {S : Type*} {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    paperDynamicOnline A ξ s d ν₀ = fun t ↦ match t with
      | 0 => ν₀
      | k + 1 => ((k : ℝ) / ((k : ℝ) + 1)) • paperDynamicOnline A ξ s d ν₀ k +
          (1 / ((k : ℝ) + 1)) • (A (k + 1) *ᵥ paperDynamicOnline A ξ s d ν₀ k) +
          (1 / ((k : ℝ) + 1)) • (statVec ξ (s (k + 1)) + d (k + 1)) := by
  funext t; cases t <;> rfl

@[simp] lemma paperDynamicOnline_zero {S : Type*} {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    paperDynamicOnline A ξ s d ν₀ 0 = ν₀ := by rfl

@[simp] lemma paperDynamicOnline_succ {S : Type*} {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    paperDynamicOnline A ξ s d ν₀ (t + 1) =
      ((t : ℝ) / ((t : ℝ) + 1)) • paperDynamicOnline A ξ s d ν₀ t +
        (1 / ((t : ℝ) + 1)) • (A (t + 1) *ᵥ paperDynamicOnline A ξ s d ν₀ t) +
        (1 / ((t : ℝ) + 1)) • (statVec ξ (s (t + 1)) + d (t + 1)) := by rfl

private lemma topFinTwo_connected : (⊤ : SimpleGraph (Fin 2)).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable (G := (⊤ : SimpleGraph (Fin 2)))).mpr
    ⟨0, fun w ↦ by fin_cases w <;> [exact .refl 0; exact SimpleGraph.Adj.reachable (by simp)]⟩

private lemma topFinTwo_degree (i : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree i = 1 := by
  have h0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp
  have h1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by ext j; fin_cases j <;> simp
  rw [← (⊤ : SimpleGraph (Fin 2)).card_neighborFinset_eq_degree]; fin_cases i <;> simp [h0, h1]

/-- **Erratum counterexample for Proposition C.2 (harmonic divergence of `paperDynamicOnline`)**:
on $K_2$ with unit constant signals and zero noise from $\nu_0 = 0$, the verbatim recurrence
equals $\sum_{k=0}^{t-1} \frac{1}{k+1}\mathbf{1}$ and diverges from $1\mathbf{1}$ to $+\infty$. -/
theorem erratum_propC2_verbatim_diverges :
    let G : ℕ → SimpleGraph (Fin 2) := fun _ ↦ ⊤
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ modifiedMHMatrix (G t)
    let s : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
    (∀ t : ℕ, ∀ i : Fin 2, (G t).degree i = 1) ∧ GraphSequenceBConnected G 1 ∧
    (∀ t : ℕ, paperDynamicOnline A id s 0 0 t =
      fun _ ↦ ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) ∧
    Tendsto (fun t ↦ ‖toEuclid (paperDynamicOnline A id s 0 0 t) - consensusVec 2 1‖)
      atTop atTop := by
  dsimp only; let G : ℕ → SimpleGraph (Fin 2) := fun _ ↦ ⊤
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ modifiedMHMatrix (G t)
  let s : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  have hval : ∀ t : ℕ, paperDynamicOnline A id s 0 0 t =
      fun _ ↦ ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1) := fun t ↦ by
    induction t with
    | zero => ext; simp
    | succ t ih =>
      rw [paperDynamicOnline_succ, ih]
      have hmul : A (t + 1) *ᵥ (fun _ : Fin 2 ↦ ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) =
          fun _ ↦ ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1) := by
        ext i; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, A,
          sum_row_of_mem_doublyStochastic (modifiedMHMatrix_mem_doublyStochastic _), one_mul]
      rw [hmul]; ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, statVec_apply,
        id_eq, s, Finset.sum_range_succ]
      field_simp [(by positivity : ((t : ℝ) + 1) ≠ 0)]
  refine ⟨fun _ i ↦ topFinTwo_degree i,
    graphSequenceBConnected_one_iff.mpr fun _ ↦ topFinTwo_connected, hval, ?_⟩
  have hdiv : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ by positivity)).mp fun hs ↦
      Real.not_summable_natCast_inv ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).mp
        (by simpa [one_div, Nat.cast_add, Nat.cast_one] using hs))
  have hnorm_eq : ∀ t : ℕ, ‖toEuclid (paperDynamicOnline A id s 0 0 t) - consensusVec 2 1‖ =
      Real.sqrt 2 * |(∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) - 1| := fun t ↦ by
    rw [hval t, consensusVec_eq_toEuclid, ← toEuclid_sub, norm_toEuclid]
    simp only [Pi.sub_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]; rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  exact ((tendsto_abs_atTop_atTop.comp (hdiv.atTop_add tendsto_const_nhds)).const_mul_atTop
    (Real.sqrt_pos.mpr (by norm_num))).congr fun t ↦ (hnorm_eq t).symm

/-! ### Repaired Dynamic Online Learning Rules -/

/-- Repaired time-varying online learning dynamics for Signal DP:
$\nu_{t+1} = \frac{t}{t+1} A(t+1)\nu_t + \frac{1}{t+1}(\xi(s_{t+1}) + d_{t+1})$. -/
noncomputable def repairedDynamicOnlineSignal {S : Type*} {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => ν₀
  | t + 1 => ((t : ℝ) / ((t : ℝ) + 1)) • (A (t + 1) *ᵥ repairedDynamicOnlineSignal A ξ s d ν₀ t) +
      (1 / ((t : ℝ) + 1)) • (statVec ξ (s (t + 1)) + d (t + 1))

lemma repairedDynamicOnlineSignal_def {S : Type*} {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    repairedDynamicOnlineSignal A ξ s d ν₀ = fun t ↦ match t with
      | 0 => ν₀
      | k + 1 => ((k : ℝ) / ((k : ℝ) + 1)) •
          (A (k + 1) *ᵥ repairedDynamicOnlineSignal A ξ s d ν₀ k) +
          (1 / ((k : ℝ) + 1)) • (statVec ξ (s (k + 1)) + d (k + 1)) := by
  funext t; cases t <;> rfl

@[simp] lemma repairedDynamicOnlineSignal_zero {S : Type*} {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    repairedDynamicOnlineSignal A ξ s d ν₀ 0 = ν₀ := by rfl

@[simp] lemma repairedDynamicOnlineSignal_succ {S : Type*} {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    repairedDynamicOnlineSignal A ξ s d ν₀ (t + 1) =
      ((t : ℝ) / ((t : ℝ) + 1)) • (A (t + 1) *ᵥ repairedDynamicOnlineSignal A ξ s d ν₀ t) +
        (1 / ((t : ℝ) + 1)) • (statVec ξ (s (t + 1)) + d (t + 1)) := by rfl

/-- When the mixing matrix sequence is constant, `repairedDynamicOnlineSignal` coincides with
`onlineSignalDP`. -/
theorem repairedDynamicOnlineSignal_const_eq_onlineSignalDP {S : Type*} {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    repairedDynamicOnlineSignal (fun _ ↦ A₀) ξ s d ν₀ t = onlineSignalDP A₀ ξ s d ν₀ t := by
  induction t with | zero => simp | succ t ih => simp [ih]

/-- Repaired time-varying online learning dynamics for Network DP:
$\nu_{t+1} = \frac{t-1}{t+1}\nu_t + \frac{1}{t+1}A(t+1)\nu_t +
\frac{1}{t+1}(\xi(s_{t+1}) + d_{t+1})$. -/
noncomputable def repairedDynamicOnlineNetwork {S : Type*} {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => ν₀
  | t + 1 => (((t : ℝ) - 1) / ((t : ℝ) + 1)) • repairedDynamicOnlineNetwork A ξ s d ν₀ t +
      (1 / ((t : ℝ) + 1)) • (A (t + 1) *ᵥ repairedDynamicOnlineNetwork A ξ s d ν₀ t) +
      (1 / ((t : ℝ) + 1)) • (statVec ξ (s (t + 1)) + d (t + 1))

lemma repairedDynamicOnlineNetwork_def {S : Type*} {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    repairedDynamicOnlineNetwork A ξ s d ν₀ = fun t ↦ match t with
      | 0 => ν₀
      | k + 1 => (((k : ℝ) - 1) / ((k : ℝ) + 1)) • repairedDynamicOnlineNetwork A ξ s d ν₀ k +
          (1 / ((k : ℝ) + 1)) • (A (k + 1) *ᵥ repairedDynamicOnlineNetwork A ξ s d ν₀ k) +
          (1 / ((k : ℝ) + 1)) • (statVec ξ (s (k + 1)) + d (k + 1)) := by
  funext t; cases t <;> rfl

@[simp] lemma repairedDynamicOnlineNetwork_zero {S : Type*} {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    repairedDynamicOnlineNetwork A ξ s d ν₀ 0 = ν₀ := by rfl

@[simp] lemma repairedDynamicOnlineNetwork_succ {S : Type*} {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    repairedDynamicOnlineNetwork A ξ s d ν₀ (t + 1) =
      (((t : ℝ) - 1) / ((t : ℝ) + 1)) • repairedDynamicOnlineNetwork A ξ s d ν₀ t +
        (1 / ((t : ℝ) + 1)) • (A (t + 1) *ᵥ repairedDynamicOnlineNetwork A ξ s d ν₀ t) +
        (1 / ((t : ℝ) + 1)) • (statVec ξ (s (t + 1)) + d (t + 1)) := by rfl

/-- When the mixing matrix sequence is constant, `repairedDynamicOnlineNetwork` coincides with
`onlineNetworkDP`. -/
theorem repairedDynamicOnlineNetwork_const_eq_onlineNetworkDP {S : Type*} {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    repairedDynamicOnlineNetwork (fun _ ↦ A₀) ξ s d ν₀ t = onlineNetworkDP A₀ ξ s d ν₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [repairedDynamicOnlineNetwork_succ, onlineNetworkDP_succ, ih,
      onlineNetworkStepMatrix_eq A₀ (by omega : 1 ≤ t + 1)]
    ext i; simp only [Nat.cast_add, Nat.cast_one, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(by positivity : ((t : ℝ) + 1) ≠ 0)]; ring

private lemma sum_mulVec_of_one_vecMul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hcol : 1 ᵥ* A = 1) (v : Fin n → ℝ) : ∑ i : Fin n, (A *ᵥ v) i = ∑ i : Fin n, v i := by
  rw [show ∑ i : Fin n, (A *ᵥ v) i = 1 ⬝ᵥ (A *ᵥ v) from by simp [dotProduct], dotProduct_mulVec]
  simp [hcol, dotProduct]

/-- One-step coordinate sum recurrence for `repairedDynamicOnlineSignal` when every mixing matrix
is column-stochastic (`1 ᵥ* A (t + 1) = 1`). -/
theorem sum_repairedDynamicOnlineSignal {S : Type*} {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ t : ℕ, 1 ᵥ* A (t + 1) = 1) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    ∑ i : Fin n, repairedDynamicOnlineSignal A ξ s d ν₀ (t + 1) i =
      ((t : ℝ) / ((t : ℝ) + 1)) * ∑ i : Fin n, repairedDynamicOnlineSignal A ξ s d ν₀ t i +
        (1 / ((t : ℝ) + 1)) * ∑ i : Fin n, (ξ (s (t + 1) i) + d (t + 1) i) := by
  rw [repairedDynamicOnlineSignal_succ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    statVec_apply, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mulVec_of_one_vecMul (hcol t)]

/-- One-step coordinate sum recurrence for `repairedDynamicOnlineNetwork` when every mixing
matrix is column-stochastic (`1 ᵥ* A (t + 1) = 1`). -/
theorem sum_repairedDynamicOnlineNetwork {S : Type*} {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ t : ℕ, 1 ᵥ* A (t + 1) = 1) (ξ : S → ℝ) (s : ℕ → Fin n → S)
    (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    ∑ i : Fin n, repairedDynamicOnlineNetwork A ξ s d ν₀ (t + 1) i =
      ((t : ℝ) / ((t : ℝ) + 1)) * ∑ i : Fin n, repairedDynamicOnlineNetwork A ξ s d ν₀ t i +
        (1 / ((t : ℝ) + 1)) * ∑ i : Fin n, (ξ (s (t + 1) i) + d (t + 1) i) := by
  rw [repairedDynamicOnlineNetwork_succ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    statVec_apply, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mulVec_of_one_vecMul (hcol t)]
  field_simp [(by positivity : ((t : ℝ) + 1) ≠ 0)]; ring

/-- Both repaired dynamic online learning rules share identical network coordinate sums at every
step whenever every mixing matrix is column-stochastic. -/
theorem sum_repairedDynamicOnlineNetwork_eq_sum_repairedDynamicOnlineSignal {S : Type*} {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} (hcol : ∀ t : ℕ, 1 ᵥ* A (t + 1) = 1)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    ∑ i : Fin n, repairedDynamicOnlineNetwork A ξ s d ν₀ t i =
      ∑ i : Fin n, repairedDynamicOnlineSignal A ξ s d ν₀ t i := by
  induction t with | zero => simp | succ t ih =>
    rw [sum_repairedDynamicOnlineNetwork hcol, sum_repairedDynamicOnlineSignal hcol, ih]

/-! ### Shared Probability, Norm, and Tail Helpers -/

private lemma nonneg_of_condExp_sum_sq_le {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) {n : ℕ}
    {f : Fin n → Ω → ℝ} {C : ℝ}
    (h : P[fun ω ↦ ∑ i : Fin n, (f i ω) ^ 2 | m] ≤ᵐ[P] fun _ ↦ C) : 0 ≤ C := by
  have hnn : 0 ≤ᵐ[P] P[fun ω ↦ ∑ i : Fin n, (f i ω) ^ 2 | m] :=
    condExp_nonneg (ae_of_all P fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨_, hω⟩ := (hnn.and h).exists; exact hω.1.trans hω.2

private lemma summable_one_div_add_one_sq :
    Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1) ^ 2) := by
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff
    (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))

private lemma not_summable_one_div_add_nat (k : ℕ) :
    ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + (k : ℝ) + 1)) := fun hs ↦
  Real.not_summable_natCast_inv ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (k + 1)).mp
    (by simpa [one_div, Nat.cast_add, Nat.cast_one, add_assoc] using hs))

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (h : Tendsto (fun t ↦ (f t) ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  simpa using ((Real.continuous_sqrt.tendsto 0).comp h).congr fun t ↦ Real.sqrt_sq (hf_nn t)

private lemma eq_zero_of_tendsto_of_summable_mul {V rate : ℕ → ℝ} {v : ℝ} (hv_nn : 0 ≤ v)
    (hv_lim : Tendsto V atTop (𝓝 v)) (hr_pos : ∀ k, 0 < rate k)
    (hr_div : ¬ Summable rate) (hsum : Summable (fun k ↦ rate k * V k)) : v = 0 := by
  by_contra hv_ne; have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hv_lim.eventually (Ici_mem_nhds (half_lt_self hv_pos)))
  have hle : ∀ k, (v / 2) * rate (k + T) ≤ rate (k + T) * V (k + T) := fun k ↦ by
    simpa [mul_comm (v / 2)] using
      mul_le_mul_of_nonneg_left (hT (k + T) (Nat.le_add_left T k)) (hr_pos (k + T)).le
  have htail := (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (half_pos hv_pos).le
    (hr_pos (k + T)).le) hle ((summable_nat_add_iff T).mpr hsum)).mul_left (2 / v)
  exact hr_div ((summable_nat_add_iff T).mp (by
    simpa only [show ∀ k, (2 / v) * ((v / 2) * rate (k + T)) = rate (k + T) from
      fun k ↦ by field_simp [hv_pos.ne']] using htail))

private lemma sum_sub_avg_eq_zero {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ∑ i : Fin n, (v i - (n : ℝ)⁻¹ * ∑ l : Fin n, v l) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]

private lemma sum_sq_sub_avg_le {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ∑ i : Fin n, (v i - (n : ℝ)⁻¹ * ∑ l : Fin n, v l) ^ 2 ≤ ∑ i : Fin n, (v i) ^ 2 := by
  let vbar := (n : ℝ)⁻¹ * ∑ l : Fin n, v l
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum : ∑ i : Fin n, v i = (n : ℝ) * vbar := by
    simp only [vbar, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ (by ring : (v i - vbar) ^ 2 =
    (v i) ^ 2 - 2 * vbar * v i + vbar ^ 2), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum]; linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg vbar)]

private lemma norm_toEuclid_sub_avg_le {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ‖toEuclid (fun i ↦ v i - (n : ℝ)⁻¹ * ∑ l : Fin n, v l)‖ ≤ ‖toEuclid v‖ := by
  have h := sum_sq_sub_avg_le v
  rw [← norm_toEuclid_sq (fun i ↦ v i - (n : ℝ)⁻¹ * ∑ l : Fin n, v l), ← norm_toEuclid_sq v] at h
  nlinarith [norm_nonneg (toEuclid (fun i ↦ v i - (n : ℝ)⁻¹ * ∑ l : Fin n, v l)),
    norm_nonneg (toEuclid v)]

private lemma norm_toEuclid_sq_add {n : ℕ} (u v : Fin n → ℝ) :
    ‖toEuclid (u + v)‖ ^ 2 =
      ‖toEuclid u‖ ^ 2 + 2 * ∑ i : Fin n, u i * v i + ‖toEuclid v‖ ^ 2 := by
  rw [norm_toEuclid_sq, norm_toEuclid_sq, norm_toEuclid_sq, Finset.sum_congr rfl fun i _ ↦
    (by simp only [Pi.add_apply]; ring : (u + v) i ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2),
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma sm_norm_toEuclid_sq {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ} {f : Ω → Fin n → ℝ}
    (hf : ∀ i : Fin n, StronglyMeasurable[m] (fun ω ↦ f ω i)) :
    StronglyMeasurable[m] (fun ω ↦ ‖toEuclid (f ω)‖ ^ 2) := by
  simp_rw [norm_toEuclid_sq]; exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hf i).pow 2

private lemma integrable_norm_toEuclid_sq {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {f : Ω → Fin n → ℝ} (hf : ∀ i : Fin n, MemLp (fun ω ↦ f ω i) 2 P) :
    Integrable (fun ω ↦ ‖toEuclid (f ω)‖ ^ 2) P := by
  simp_rw [norm_toEuclid_sq]; exact integrable_finsetSum _ fun i _ ↦
    (memLp_two_iff_integrable_sq (hf i).aestronglyMeasurable).mp (hf i)

private lemma condExp_const_mul_eq_zero {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m : MeasurableSpace Ω) (c : ℝ) {f : Ω → ℝ} (hf : P[f | m] =ᵐ[P] 0) :
    P[fun ω ↦ c * f ω | m] =ᵐ[P] 0 := by
  filter_upwards [condExp_smul c f m, hf] with ω hs hz
  have hs' : P[fun ω ↦ c * f ω | m] ω = c * P[f | m] ω := hs
  simp only [Pi.zero_apply] at hz ⊢; rw [hs', hz, mul_zero]

private lemma condExp_sum_eq_zero {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m : MeasurableSpace Ω) {n : ℕ} {f : Fin n → Ω → ℝ}
    (hf_int : ∀ i : Fin n, Integrable (f i) P) (hf_zero : ∀ i : Fin n, P[f i | m] =ᵐ[P] 0) :
    P[fun ω ↦ ∑ i : Fin n, f i ω | m] =ᵐ[P] 0 := by
  rw [show (fun ω ↦ ∑ i : Fin n, f i ω) = ∑ i : Fin n, f i from by ext; simp [Finset.sum_apply]]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hf_int i) m,
    ae_all_iff.mpr hf_zero] with ω h1 h2
  simp only [Pi.zero_apply] at *; rw [h1]; simp [Finset.sum_apply, h2]

private lemma condExp_mul_sum_sq_le {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m : MeasurableSpace Ω) {n : ℕ}
    (f : Fin n → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 P) {C : ℝ}
    (hvar : P[fun ω ↦ ∑ i : Fin n, (f i ω) ^ 2 | m] ≤ᵐ[P] fun _ ↦ C)
    {g : Ω → ℝ} (hg_int : Integrable g P) {c : ℝ} (hc : 0 ≤ c)
    (hpt : g ≤ᵐ[P] c • fun ω ↦ ∑ i : Fin n, (f i ω) ^ 2) : P[g | m] ≤ᵐ[P] fun _ ↦ c * C := by
  have hS_int : Integrable (fun ω ↦ ∑ i : Fin n, (f i ω) ^ 2) P := integrable_finsetSum
    Finset.univ fun i _ ↦ (memLp_two_iff_integrable_sq (hf i).aestronglyMeasurable).mp (hf i)
  filter_upwards [condExp_mono hg_int (hS_int.smul c) hpt,
    condExp_smul c (fun ω ↦ ∑ i : Fin n, (f i ω) ^ 2) m, hvar] with ω hm hs hv
  exact (hm.trans_eq hs).trans (mul_le_mul_of_nonneg_left hv hc)

private lemma condExp_norm_toEuclid_sq_add {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ _mΩ)
    {n : ℕ} {u v : Ω → Fin n → ℝ}
    (hu_sm : ∀ i : Fin n, StronglyMeasurable[m] (fun ω ↦ u ω i))
    (hu_L2 : ∀ i : Fin n, MemLp (fun ω ↦ u ω i) 2 P)
    (hv_L2 : ∀ i : Fin n, MemLp (fun ω ↦ v ω i) 2 P)
    (hv_zero : ∀ i : Fin n, P[fun ω ↦ v ω i | m] =ᵐ[P] 0) :
    P[fun ω ↦ ‖toEuclid (u ω + v ω)‖ ^ 2 | m] =ᵐ[P]
      fun ω ↦ ‖toEuclid (u ω)‖ ^ 2 + P[fun ω ↦ ‖toEuclid (v ω)‖ ^ 2 | m] ω := by
  let T₁ : Ω → ℝ := fun ω ↦ ‖toEuclid (u ω)‖ ^ 2; let T₃ : Ω → ℝ := fun ω ↦ ‖toEuclid (v ω)‖ ^ 2
  let T₂ : Ω → ℝ := fun ω ↦ 2 * ∑ i : Fin n, u ω i * v ω i
  have h1i := integrable_norm_toEuclid_sq hu_L2; have h3i := integrable_norm_toEuclid_sq hv_L2
  have h2i : Integrable T₂ P := (integrable_finsetSum Finset.univ
    fun i _ ↦ (hu_L2 i).integrable_mul (hv_L2 i)).const_mul _
  have hT₁_eq : P[T₁ | m] = T₁ := condExp_of_stronglyMeasurable hm (sm_norm_toEuclid_sq hu_sm) h1i
  have hT₂_eq : P[T₂ | m] =ᵐ[P] 0 := condExp_const_mul_eq_zero m 2 (condExp_sum_eq_zero m
    (f := fun i ω ↦ u ω i * v ω i) (fun i ↦ (hu_L2 i).integrable_mul (hv_L2 i)) fun i ↦ by
      have hp : P[fun ω ↦ u ω i * v ω i | m] =ᵐ[P] fun ω ↦ u ω i * P[fun ω ↦ v ω i | m] ω :=
        condExp_mul_of_stronglyMeasurable_left (hu_sm i)
          ((hu_L2 i).integrable_mul (hv_L2 i)) ((hv_L2 i).integrable one_le_two)
      filter_upwards [hp, hv_zero i] with ω h1 hz
      simp only [Pi.zero_apply] at hz ⊢; rw [h1, hz, mul_zero])
  rw [show (fun ω ↦ ‖toEuclid (u ω + v ω)‖ ^ 2) = T₁ + T₂ + T₃ from
    funext fun ω ↦ norm_toEuclid_sq_add (u ω) (v ω)]
  filter_upwards [condExp_add (h1i.add h2i) h3i m, condExp_add h1i h2i m, hT₂_eq] with ω a1 a2 h2
  simp only [Pi.add_apply, Pi.zero_apply] at a1 a2 h2; rw [a1, a2, hT₁_eq, h2, add_zero]

private lemma adapted_and_memLp_affine {Ω S : Type*} {_mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ _mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (a b c : ℕ → ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ)
    (s : ℕ → Fin n → Ω → S) (d : ℕ → Fin n → Ω → ℝ) (ν₀ : Fin n → ℝ) (m : ℝ)
    (ν : ℕ → Ω → Fin n → ℝ) (hν0 : ∀ ω, ν 0 ω = ν₀)
    (hν_step : ∀ t ω i, ν (t + 1) ω i = a t * ν t ω i +
      b t * ∑ j : Fin n, A (t + 1) i j * ν t ω j + c t * (ξ (s (t + 1) i ω) + d (t + 1) i ω))
    (hη_adapt : ∀ t i,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω))
    (hη_L2 : ∀ t i, MemLp (fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω) 2 P) :
    (∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ ν t ω i)) ∧
      (∀ t i, MemLp (fun ω ↦ ν t ω i) 2 P) := by
  have hid : ∀ t i, (fun ω ↦ ξ (s (t + 1) i ω) + d (t + 1) i ω) =
      fun ω ↦ ((ξ (s (t + 1) i ω) - m) + d (t + 1) i ω) + m := fun _ _ ↦ by ext; ring
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩ <;> induction t with
  | zero => intro i; simp only [hν0]; first | exact stronglyMeasurable_const | exact memLp_const _
  | succ t ih =>
    intro i; simp_rw [hν_step t _ i]
    first
    | exact ((((ih i).mono (ℱ.mono (Nat.le_succ t))).const_mul _).add
        ((Finset.stronglyMeasurable_fun_sum _
          fun j _ ↦ ((ih j).mono (ℱ.mono (Nat.le_succ t))).const_mul _).const_mul _)).add
        ((by rw [hid t i]; exact (hη_adapt t i).add stronglyMeasurable_const :
          StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ξ (s (t + 1) i ω) + d (t + 1) i ω)).const_mul _)
    | exact (((ih i).const_mul _).add ((memLp_finsetSum _
        fun j _ ↦ (ih j).const_mul _).const_mul _)).add
        ((by rw [hid t i]; exact (hη_L2 t i).add (memLp_const m) :
          MemLp (fun ω ↦ ξ (s (t + 1) i ω) + d (t + 1) i ω) 2 P).const_mul _)

private noncomputable def dampedStep {n : ℕ} (t₀ : ℕ) (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (y₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => y₀
  | j + 1 => (((t₀ + j : ℕ) : ℝ) / (((t₀ + j : ℕ) : ℝ) + 1)) • (M j *ᵥ dampedStep t₀ M y₀ j)

private noncomputable def plainStep {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (y₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => y₀ | j + 1 => M j *ᵥ plainStep M y₀ j

private lemma block_damped_norm_sq_le {n : ℕ} (t₀ : ℕ) (ht₀ : 1 ≤ t₀)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (y₀ : Fin n → ℝ) (B : ℕ) :
    ‖toEuclid (dampedStep t₀ M y₀ B)‖ ^ 2 ≤ ‖toEuclid (plainStep M y₀ B)‖ ^ 2 := by
  have hw_eq : ∀ j, dampedStep t₀ M y₀ j =
      (((t₀ : ℕ) : ℝ) / ((t₀ + j : ℕ) : ℝ)) • plainStep M y₀ j := fun j ↦ by induction j with
    | zero => simp [dampedStep, plainStep, div_self (show ((t₀ : ℕ) : ℝ) ≠ 0 by positivity)]
    | succ j ih =>
      rw [dampedStep, ih, Matrix.mulVec_smul, smul_smul, plainStep]
      congr 1; simp only [Nat.cast_add, Nat.cast_one]
      field_simp [(by positivity : ((t₀ : ℝ) + (j : ℝ)) ≠ 0)]; ring
  have hfrac_sq : (((t₀ : ℕ) : ℝ) / ((t₀ + B : ℕ) : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right t₀ B) (by positivity))
  rw [hw_eq B, toEuclid_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  simpa using mul_le_mul_of_nonneg_right hfrac_sq (sq_nonneg ‖toEuclid (plainStep M y₀ B)‖)

private lemma sub_avg_step_of_affine {S : Type*} {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) (hM_DS : M ∈ doublyStochastic ℝ (Fin n))
    (ξ : S → ℝ) (m : ℝ) (r : ℕ) (ν_curr ν_next : Fin n → ℝ) (s_next : Fin n → S)
    (d_next : Fin n → ℝ)
    (hstep : ∀ i, ν_next i = ((r : ℝ) / ((r : ℝ) + 1)) * (M *ᵥ ν_curr) i +
      (1 / ((r : ℝ) + 1)) * (ξ (s_next i) + d_next i)) :
    (fun i ↦ ν_next i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν_next l) =
      ((r : ℝ) / ((r : ℝ) + 1)) • (M *ᵥ fun i ↦ ν_curr i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν_curr l) +
        (1 / ((r : ℝ) + 1)) • fun i ↦ ((ξ (s_next i) - m) + d_next i) -
          (n : ℝ)⁻¹ * ∑ l : Fin n, ((ξ (s_next l) - m) + d_next l) := by
  have hsum : ∑ l : Fin n, ν_next l = ((r : ℝ) / ((r : ℝ) + 1)) * ∑ l : Fin n, ν_curr l +
      (1 / ((r : ℝ) + 1)) * ∑ l : Fin n, (ξ (s_next l) + d_next l) := by
    simp_rw [hstep]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_mulVec_of_one_vecMul (one_vecMul_of_mem_doublyStochastic hM_DS)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); ext i
  have hmc : M *ᵥ (fun _ : Fin n ↦ (n : ℝ)⁻¹ * ∑ j, ν_curr j) =
      fun _ ↦ (n : ℝ)⁻¹ * ∑ j, ν_curr j := by ext l; simp only [Matrix.mulVec, dotProduct,
    ← Finset.sum_mul, sum_row_of_mem_doublyStochastic hM_DS l, one_mul]
  have hmat : (M *ᵥ fun l ↦ ν_curr l - (n : ℝ)⁻¹ * ∑ j, ν_curr j) i =
      (M *ᵥ ν_curr) i - (n : ℝ)⁻¹ * ∑ j, ν_curr j := by
    rw [show (fun l ↦ ν_curr l - (n : ℝ)⁻¹ * ∑ j, ν_curr j) =
      ν_curr - fun _ ↦ (n : ℝ)⁻¹ * ∑ j, ν_curr j from rfl, Matrix.mulVec_sub, Pi.sub_apply, hmc]
  have hη : ((ξ (s_next i) - m) + d_next i) - (n : ℝ)⁻¹ * ∑ l, ((ξ (s_next l) - m) + d_next l) =
      (ξ (s_next i) + d_next i) - (n : ℝ)⁻¹ * ∑ l, (ξ (s_next l) + d_next l) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_ne]; ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hstep i, hsum, hmat, hη]; ring

/-! ### Stage A: Almost-Sure Convergence of the Network Sample Average -/

private lemma ae_tendsto_zero_of_avg_recurrence {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ _mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] (η : ℕ → Fin n → Ω → ℝ) {u : ℕ → Ω → ℝ}
    (hu0 : ∃ c₀ : ℝ, ∀ ω, u 0 ω = c₀)
    (hu_step : ∀ t ω, u (t + 1) ω = ((t : ℝ) / ((t : ℝ) + 1)) * u t ω +
      (1 / ((t : ℝ) + 1)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, η (t + 1) i ω))
    (hη_adapt : ∀ t : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ (t + 1)] (η (t + 1) i))
    (hη_L2 : ∀ t : ℕ, ∀ i : Fin n, MemLp (η (t + 1) i) 2 P)
    (hη_zero : ∀ t : ℕ, ∀ i : Fin n, P[η (t + 1) i | ℱ t] =ᵐ[P] 0) {C : ℝ} (_hC_nn : 0 ≤ C)
    (hη_var : ∀ t : ℕ, P[fun ω ↦ ∑ i : Fin n, (η (t + 1) i ω) ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ u t ω) atTop (𝓝 0) := by
  let ηbar : ℕ → Ω → ℝ := fun r ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, η r i ω
  have hηbar_L2 : ∀ t, MemLp (ηbar (t + 1)) 2 P :=
    fun t ↦ (memLp_finsetSum _ fun i _ ↦ hη_L2 t i).const_mul _
  have hu_adapt : StronglyAdapted ℱ u := fun t ↦ by induction t with
    | zero => obtain ⟨c₀, hc₀⟩ := hu0; exact (funext hc₀) ▸ stronglyMeasurable_const
    | succ t ih =>
      rw [funext (hu_step t)]
      exact ((ih.mono (ℱ.mono (Nat.le_succ t))).const_mul _).add
        (((Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ hη_adapt t i).const_mul _).const_mul _)
  have hu_L2 : ∀ t, MemLp (u t) 2 P := fun t ↦ by induction t with
    | zero => obtain ⟨c₀, hc₀⟩ := hu0; exact (funext hc₀) ▸ memLp_const c₀
    | succ t ih =>
      rw [funext (hu_step t)]; exact (ih.const_mul _).add ((hηbar_L2 t).const_mul _)
  let V : ℕ → Ω → ℝ := fun t ω ↦ (u t ω) ^ 2
  let D : ℕ → Ω → ℝ := fun t ω ↦ ((2 * (t : ℝ) + 1) / ((t : ℝ) + 1) ^ 2) * V t ω
  let ξ_rs : ℕ → Ω → ℝ := fun t _ ↦ (C / (n : ℝ)) / ((t : ℝ) + 1) ^ 2
  have hV_int : ∀ t, Integrable (V t) P :=
    fun t ↦ (memLp_two_iff_integrable_sq (hu_L2 t).aestronglyMeasurable).mp (hu_L2 t)
  have hRS : IsAlmostSupermartingale V 0 D ξ_rs ℱ P := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨fun t ↦ (hu_adapt t).pow 2, stronglyAdapted_zero ℝ ℱ,
      fun t ↦ ((hu_adapt t).pow 2).const_mul _, fun _ ↦ stronglyMeasurable_const, hV_int,
      fun _ ↦ ae_of_all P fun _ ↦ sq_nonneg _, fun _ ↦ EventuallyLE.rfl,
      fun _ ↦ ae_of_all P fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _),
      fun _ ↦ ae_of_all P fun _ ↦ by positivity, fun t ↦ ?_⟩
    let c₁ : ℝ := (t : ℝ) / ((t : ℝ) + 1); let c₂ : ℝ := 1 / ((t : ℝ) + 1)
    let F₁ : Ω → ℝ := fun ω ↦ c₁ ^ 2 * V t ω
    let F₂ : Ω → ℝ := fun ω ↦ (2 * c₁ * c₂) * (u t ω * ηbar (t + 1) ω)
    let F₃ : Ω → ℝ := fun ω ↦ c₂ ^ 2 * (ηbar (t + 1) ω) ^ 2
    have h1i := (hV_int t).const_mul (c₁ ^ 2)
    have h2i : Integrable F₂ P := ((hu_L2 t).integrable_mul (hηbar_L2 t)).const_mul _
    have h3i : Integrable F₃ P := ((memLp_two_iff_integrable_sq
      (hηbar_L2 t).aestronglyMeasurable).mp (hηbar_L2 t)).const_mul _
    have hF₂_eq : P[F₂ | ℱ t] =ᵐ[P] 0 := condExp_const_mul_eq_zero (ℱ t) (2 * c₁ * c₂) (by
      have hpu : P[fun ω ↦ u t ω * ηbar (t + 1) ω | ℱ t] =ᵐ[P]
          fun ω ↦ u t ω * P[ηbar (t + 1) | ℱ t] ω := condExp_mul_of_stronglyMeasurable_left
        (hu_adapt t) ((hu_L2 t).integrable_mul (hηbar_L2 t)) ((hηbar_L2 t).integrable one_le_two)
      have hηbar0 := condExp_const_mul_eq_zero (ℱ t) (n : ℝ)⁻¹
        (condExp_sum_eq_zero (ℱ t) (fun i ↦ (hη_L2 t i).integrable one_le_two) (hη_zero t))
      filter_upwards [hpu, hηbar0] with ω h2 h3
      simp only [Pi.zero_apply] at h3 ⊢; rw [h2, h3, mul_zero])
    have hF₃_le : P[F₃ | ℱ t] ≤ᵐ[P] ξ_rs t := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hpt : F₃ ≤ᵐ[P] (c₂ ^ 2 * (n : ℝ)⁻¹) • fun ω ↦ ∑ i : Fin n, (η (t + 1) i ω) ^ 2 :=
        ae_of_all P fun ω ↦ by
          have hcs : (∑ i : Fin n, η (t + 1) i ω) ^ 2 ≤ (n : ℝ) * ∑ i, (η (t + 1) i ω) ^ 2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ η (t + 1) i ω)
          have h1 : (ηbar (t + 1) ω) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (η (t + 1) i ω) ^ 2 := by
            rw [show (ηbar (t + 1) ω) ^ 2 = ((n : ℝ)⁻¹) ^ 2 * (∑ i, η (t + 1) i ω) ^ 2 from by
              simp only [ηbar]; ring]
            exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hn_ne])
          exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg c₂)).trans_eq (by dsimp [F₃]; ring)
      filter_upwards [condExp_mul_sum_sq_le (ℱ t) (η (t + 1)) (hη_L2 t) (hη_var t) h3i
        (by positivity) hpt] with ω hω
      exact hω.trans_eq (by
        simp only [c₂, ξ_rs]; field_simp [(by positivity : ((t : ℝ) + 1) ≠ 0), hn_ne])
    have hF₁_eq : P[F₁ | ℱ t] = F₁ :=
      condExp_of_stronglyMeasurable (ℱ.le t)
        (show StronglyMeasurable[ℱ t] F₁ from ((hu_adapt t).pow 2).const_mul _) h1i
    rw [show V (t + 1) = F₁ + F₂ + F₃ from by
      ext ω; simp only [V, F₁, F₂, F₃, Pi.add_apply, hu_step t ω, ηbar]; ring]
    filter_upwards [condExp_add (h1i.add h2i) h3i (ℱ t), condExp_add h1i h2i (ℱ t),
      hF₂_eq, hF₃_le] with ω ha1 ha2 h2 h3
    have hV_id : F₁ ω = V t ω - D t ω := by
      simp only [F₁, D, c₁]; field_simp [(by positivity : ((t : ℝ) + 1) ≠ 0)]; ring
    simp only [Pi.add_apply, Pi.zero_apply, add_zero] at ha1 ha2 h2 ⊢
    rw [ha1, ha2, hF₁_eq, h2]; linarith
  have hξ_sum : Summable (fun t : ℕ ↦ ∫ ω, ξ_rs t ω ∂P) := by
    simp_rw [show ∀ t : ℕ, ∫ ω, ξ_rs t ω ∂P = (C / (n : ℝ)) * (1 / ((t : ℝ) + 1) ^ 2) from
      fun t ↦ by simp only [ξ_rs, integral_const, probReal_univ, smul_eq_mul]; ring]
    exact summable_one_div_add_one_sq.mul_left _
  obtain ⟨_, _, hD_sum, hV_lim⟩ := hRS.ae_summable_and_exists_tendsto_of_summable_integral
    (fun _ ↦ integrable_zero _ _ _) (fun _ ↦ integrable_const _) (by simp [summable_zero]) hξ_sum
  filter_upwards [hD_sum, hV_lim] with ω hDω ⟨v, hv_nn, hv_lim⟩
  have hmul_sum : Summable (fun t : ℕ ↦ (1 / ((t : ℝ) + 1)) * V t ω) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) (fun t ↦ by
      have hden : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hden (sq_pos_of_pos hden)).mpr
        (by nlinarith)) (sq_nonneg _)) hDω
  rw [eq_zero_of_tendsto_of_summable_mul hv_nn hv_lim (fun _ ↦ by positivity)
    (by simpa [add_zero] using not_summable_one_div_add_nat 0) hmul_sum] at hv_lim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_zero_of_sq_tendsto_zero
    (fun _ ↦ norm_nonneg _) (by simpa only [Real.norm_eq_abs, sq_abs] using hv_lim))

/-- **Stage A (Sample-average convergence — shared by Signal DP and Network DP)**:
under any column-stochastic matrix sequence `A` and adapted martingale-difference innovations
`η (t + 1) i ω = (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω` with uniformly bounded conditional
second moment, the network sample average `(n : ℝ)⁻¹ * ∑ i, ν_t(i)` converges `P`-almost
surely to `m` for both `repairedDynamicOnlineSignal` and `repairedDynamicOnlineNetwork`. -/
theorem ae_tendsto_avg_repairedDynamicOnline {Ω S : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℕ ‹_›) (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hcol : ∀ t : ℕ, 1 ᵥ* A (t + 1) = 1) (ξ : S → ℝ) (s : ℕ → Fin n → Ω → S)
    (d : ℕ → Fin n → Ω → ℝ) (ν₀ : Fin n → ℝ) (m : ℝ)
    (hη_adapt : ∀ t : ℕ, ∀ i : Fin n,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω))
    (hη_L2 : ∀ t : ℕ, ∀ i : Fin n,
      MemLp (fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω) 2 P)
    (hη_zero : ∀ t : ℕ, ∀ i : Fin n,
      P[fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω | ℱ t] =ᵐ[P] 0)
    (hη_var : ∃ C : ℝ, ∀ t : ℕ,
      P[fun ω ↦ ∑ i : Fin n, ((ξ (s (t + 1) i ω) - m) + d (t + 1) i ω) ^ 2 | ℱ t] ≤ᵐ[P]
        fun _ ↦ C) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      repairedDynamicOnlineSignal A ξ (fun k i ↦ s k i ω) (fun k i ↦ d k i ω) ν₀ t i)
      atTop (𝓝 m)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      repairedDynamicOnlineNetwork A ξ (fun k i ↦ s k i ω) (fun k i ↦ d k i ω) ν₀ t i)
      atTop (𝓝 m)) := by
  obtain ⟨C, hC⟩ := hη_var; let η : ℕ → Fin n → Ω → ℝ := fun r i ω ↦ (ξ (s r i ω) - m) + d r i ω
  let ν_sig : ℕ → Ω → Fin n → ℝ := fun t ω ↦
    repairedDynamicOnlineSignal A ξ (fun k i ↦ s k i ω) (fun k i ↦ d k i ω) ν₀ t
  let u : ℕ → Ω → ℝ := fun t ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ν_sig t ω i - m
  have hu_step : ∀ t ω, u (t + 1) ω = ((t : ℝ) / ((t : ℝ) + 1)) * u t ω +
      (1 / ((t : ℝ) + 1)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, η (t + 1) i ω) := fun t ω ↦ by
    have hη_sum : ∑ i : Fin n, (ξ (s (t + 1) i ω) + d (t + 1) i ω) =
        (n : ℝ) * m + ∑ i : Fin n, η (t + 1) i ω := by
      simp only [η, show ∀ i, ξ (s (t + 1) i ω) + d (t + 1) i ω = m + ((ξ (s (t + 1) i ω) - m) +
        d (t + 1) i ω) from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [u, ν_sig] at *; rw [sum_repairedDynamicOnlineSignal hcol, hη_sum]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n), (by positivity : ((t : ℝ) + 1) ≠ 0)]; ring
  have hsig : ∀ᵐ ω ∂P, Tendsto (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ν_sig t ω i) atTop (𝓝 m) := by
    filter_upwards [ae_tendsto_zero_of_avg_recurrence η ⟨(n : ℝ)⁻¹ * ∑ i, ν₀ i - m,
      fun _ ↦ by simp [u, ν_sig]⟩ hu_step hη_adapt hη_L2 hη_zero
      (nonneg_of_condExp_sum_sq_le P (ℱ 0) (hC 0)) hC] with ω hω
    simpa [u] using hω.add (tendsto_const_nhds (x := m))
  refine ⟨hsig, hsig.mono fun ω hω ↦ hω.congr fun t ↦ by
    rw [sum_repairedDynamicOnlineNetwork_eq_sum_repairedDynamicOnlineSignal hcol]⟩

/-! ### Shared Martingale-Difference Block Disagreement and Convergence Engine -/

private lemma condExp_block_disagreement {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ _mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] (η : ℕ → Fin n → Ω → ℝ)
    (hη_L2 : ∀ t : ℕ, ∀ i : Fin n, MemLp (η (t + 1) i) 2 P)
    (hη_zero : ∀ t : ℕ, ∀ i : Fin n, P[η (t + 1) i | ℱ t] =ᵐ[P] 0) {C : ℝ}
    (hη_var : ∀ t : ℕ, P[fun ω ↦ ∑ i : Fin n, (η (t + 1) i ω) ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C)
    (t₀ B : ℕ) (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hM_DS : ∀ j : ℕ, M j ∈ doublyStochastic ℝ (Fin n)) (y : ℕ → Ω → Fin n → ℝ)
    (hy_adapt : ∀ r : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ r] (fun ω ↦ y r ω i))
    (hy_L2 : ∀ r : ℕ, ∀ i : Fin n, MemLp (fun ω ↦ y r ω i) 2 P)
    (hy_step : ∀ j < B, ∀ ω, y (t₀ + j + 1) ω =
      (((t₀ + j : ℕ) : ℝ) / (((t₀ + j : ℕ) : ℝ) + 1)) • (M j *ᵥ y (t₀ + j) ω) +
        (1 / (((t₀ + j : ℕ) : ℝ) + 1)) •
          fun i ↦ η (t₀ + j + 1) i ω - (n : ℝ)⁻¹ * ∑ l : Fin n, η (t₀ + j + 1) l ω) :
    P[fun ω ↦ ‖toEuclid (y (t₀ + B) ω)‖ ^ 2 | ℱ t₀] ≤ᵐ[P]
      fun ω ↦ ‖toEuclid (dampedStep t₀ M (y t₀ ω) B)‖ ^ 2 + (B : ℝ) * C / ((t₀ : ℝ) + 1) ^ 2 := by
  let ηperp : ℕ → Fin n → Ω → ℝ := fun r i ω ↦ η r i ω - (n : ℝ)⁻¹ * ∑ l : Fin n, η r l ω
  have hηperp_L2 : ∀ t i, MemLp (ηperp (t + 1) i) 2 P :=
    fun t i ↦ (hη_L2 t i).sub ((memLp_finsetSum _ fun l _ ↦ hη_L2 t l).const_mul _)
  have hηperp_zero : ∀ t i, P[ηperp (t + 1) i | ℱ t] =ᵐ[P] 0 := fun t i ↦ by
    let avg : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ l : Fin n, η (t + 1) l ω
    have havg0 := condExp_const_mul_eq_zero (ℱ t) (n : ℝ)⁻¹
      (condExp_sum_eq_zero (ℱ t) (fun l ↦ (hη_L2 t l).integrable one_le_two) (hη_zero t))
    filter_upwards [condExp_sub ((hη_L2 t i).integrable one_le_two)
      (((memLp_finsetSum _ fun l _ ↦ hη_L2 t l).const_mul _).integrable one_le_two) (ℱ t),
      hη_zero t i, havg0] with ω hs hi ha
    have hs' : P[ηperp (t + 1) i | ℱ t] ω = P[η (t + 1) i | ℱ t] ω - P[avg | ℱ t] ω := hs
    simp only [Pi.zero_apply] at hi ha ⊢; rw [hs', hi, ha, sub_zero]
  let z : ℕ → Ω → Fin n → ℝ := fun j ω ↦ dampedStep t₀ M (y t₀ ω) j
  have hz_prop : ∀ j i, StronglyMeasurable[ℱ t₀] (fun ω ↦ z j ω i) ∧
      MemLp (fun ω ↦ z j ω i) 2 P := fun j ↦ by induction j with
    | zero => exact fun i ↦ ⟨hy_adapt t₀ i, hy_L2 t₀ i⟩
    | succ j ih =>
      intro i; rw [show (fun ω ↦ z (j + 1) ω i) = fun ω ↦ (((t₀ + j : ℕ) : ℝ) /
          (((t₀ + j : ℕ) : ℝ) + 1)) * ∑ l : Fin n, M j i l * z j ω l from
        funext fun ω ↦ by simp [z, dampedStep, Matrix.mulVec, dotProduct]]
      exact ⟨(Finset.stronglyMeasurable_fun_sum _ fun l _ ↦ (ih l).1.const_mul _).const_mul _,
        (memLp_finsetSum _ fun l _ ↦ (ih l).2.const_mul _).const_mul _⟩
  let e : ℕ → Ω → Fin n → ℝ := fun j ω ↦ y (t₀ + j) ω - z j ω
  have he_adapt : ∀ j i, StronglyMeasurable[ℱ (t₀ + j)] (fun ω ↦ e j ω i) := fun j i ↦
    (hy_adapt (t₀ + j) i).sub ((hz_prop j i).1.mono (ℱ.mono (Nat.le_add_right t₀ j)))
  have he_L2 : ∀ j i, MemLp (fun ω ↦ e j ω i) 2 P :=
    fun j i ↦ (hy_L2 (t₀ + j) i).sub (hz_prop j i).2
  have he_step : ∀ j < B, ∀ ω, e (j + 1) ω =
      (((t₀ + j : ℕ) : ℝ) / (((t₀ + j : ℕ) : ℝ) + 1)) • (M j *ᵥ e j ω) +
        (1 / (((t₀ + j : ℕ) : ℝ) + 1)) • fun i ↦ ηperp (t₀ + j + 1) i ω := fun j hj ω ↦ by
    ext i; have hys := congrFun (hy_step j hj ω) i; change y (t₀ + j + 1) ω i - z (j + 1) ω i = _
    have hz1 : z (j + 1) ω i = (((t₀ + j : ℕ) : ℝ) / (((t₀ + j : ℕ) : ℝ) + 1)) *
        (M j *ᵥ z j ω) i := rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hys ⊢
    rw [hys, hz1, Matrix.mulVec_sub, Pi.sub_apply]; simp only [ηperp]; ring
  have he_zero : ∀ j ≤ B, ∀ i : Fin n, P[fun ω ↦ e j ω i | ℱ t₀] =ᵐ[P] 0 := fun j ↦ by
    induction j with
    | zero => intro _ i; rw [show (fun ω ↦ e 0 ω i) = 0 from by
        ext ω; simp [e, z, dampedStep], condExp_zero]
    | succ j ih =>
      intro hj i; have hjB : j < B := Nat.lt_of_succ_le hj
      let c₁ : ℝ := ((t₀ + j : ℕ) : ℝ) / (((t₀ + j : ℕ) : ℝ) + 1)
      let c₂ : ℝ := 1 / (((t₀ + j : ℕ) : ℝ) + 1)
      rw [show (fun ω ↦ e (j + 1) ω i) =
          (c₁ • fun ω ↦ ∑ l : Fin n, M j i l * e j ω l) + c₂ • ηperp (t₀ + j + 1) i from by
        ext ω; simpa [c₁, c₂, Matrix.mulVec, dotProduct] using congrFun (he_step j hjB ω) i]
      have hint1 : Integrable (c₁ • fun ω ↦ ∑ l : Fin n, M j i l * e j ω l) P :=
        ((memLp_finsetSum _ fun l _ ↦ (he_L2 j l).const_mul _).const_smul _).integrable one_le_two
      have hint2 : Integrable (c₂ • ηperp (t₀ + j + 1) i) P :=
        ((hηperp_L2 (t₀ + j) i).const_smul _).integrable one_le_two
      have hη_t0 : P[ηperp (t₀ + j + 1) i | ℱ t₀] =ᵐ[P] 0 :=
        (condExp_condExp_of_le (f := ηperp (t₀ + j + 1) i)
          (ℱ.mono (Nat.le_add_right t₀ j)) (ℱ.le (t₀ + j))).symm.trans
          ((condExp_congr_ae (hηperp_zero (t₀ + j) i)).trans (EventuallyEq.of_eq condExp_zero))
      have hsum_e := condExp_sum_eq_zero (ℱ t₀) (f := fun l ω ↦ M j i l * e j ω l)
        (fun l ↦ ((he_L2 j l).const_mul _).integrable one_le_two)
        fun l ↦ condExp_const_mul_eq_zero (ℱ t₀) (M j i l) (ih (Nat.le_of_lt hjB) l)
      filter_upwards [condExp_add hint1 hint2 (ℱ t₀),
        condExp_smul c₁ (fun ω ↦ ∑ l : Fin n, M j i l * e j ω l) (ℱ t₀),
        condExp_smul c₂ (ηperp (t₀ + j + 1) i) (ℱ t₀), hsum_e, hη_t0] with ω ha h1 h2 hsu hηt
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
      rw [ha, h1, h2, hsu, hηt, mul_zero, mul_zero, add_zero]
  have he_sq : ∀ j ≤ B, P[fun ω ↦ ‖toEuclid (e j ω)‖ ^ 2 | ℱ t₀] ≤ᵐ[P]
      fun _ ↦ (j : ℝ) * C / ((t₀ : ℝ) + 1) ^ 2 := fun j ↦ by induction j with
    | zero => intro _; rw [show (fun ω ↦ ‖toEuclid (e 0 ω)‖ ^ 2) = 0 from by
        ext ω; simp [e, z, dampedStep], condExp_zero]; exact ae_of_all P fun _ ↦ by simp
    | succ j ih =>
      intro hj; have hjB : j < B := Nat.lt_of_succ_le hj
      let c₁ : ℝ := ((t₀ + j : ℕ) : ℝ) / (((t₀ + j : ℕ) : ℝ) + 1)
      let c₂ : ℝ := 1 / (((t₀ + j : ℕ) : ℝ) + 1)
      let u : Ω → Fin n → ℝ := fun ω ↦ c₁ • (M j *ᵥ e j ω)
      let v : Ω → Fin n → ℝ := fun ω ↦ c₂ • fun i ↦ ηperp (t₀ + j + 1) i ω
      have hu_eq : ∀ i ω, u ω i = c₁ * ∑ l : Fin n, M j i l * e j ω l :=
        fun i ω ↦ by simp [u, Matrix.mulVec, dotProduct]
      have hu_adapt : ∀ i, StronglyMeasurable[ℱ (t₀ + j)] (fun ω ↦ u ω i) := fun i ↦ by
        simp_rw [hu_eq i]; exact (Finset.stronglyMeasurable_fun_sum _
          fun l _ ↦ (he_adapt j l).const_mul _).const_mul _
      have hu_L2 : ∀ i, MemLp (fun ω ↦ u ω i) 2 P := fun i ↦ by
        simp_rw [hu_eq i]; exact (memLp_finsetSum _ fun l _ ↦ (he_L2 j l).const_mul _).const_mul _
      have hv_L2 : ∀ i, MemLp (fun ω ↦ v ω i) 2 P := fun i ↦ (hηperp_L2 (t₀ + j) i).const_mul _
      have hv_le : P[fun ω ↦ ‖toEuclid (v ω)‖ ^ 2 | ℱ (t₀ + j)] ≤ᵐ[P]
          fun _ ↦ C / ((t₀ : ℝ) + 1) ^ 2 := by
        let c₀ : ℝ := 1 / ((t₀ : ℝ) + 1)
        have hpt : (fun ω ↦ ‖toEuclid (v ω)‖ ^ 2) ≤ᵐ[P]
            (c₀ ^ 2) • fun ω ↦ ∑ i : Fin n, (η (t₀ + j + 1) i ω) ^ 2 := ae_of_all P fun ω ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [show ‖toEuclid (v ω)‖ ^ 2 = c₂ ^ 2 * ∑ i, (ηperp (t₀ + j + 1) i ω) ^ 2 from by
            simp only [norm_toEuclid_sq, v, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
            (by positivity) (by simp only [Nat.cast_add]; linarith)) 2) (sum_sq_sub_avg_le _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        filter_upwards [condExp_mul_sum_sq_le (ℱ (t₀ + j)) (η (t₀ + j + 1)) (hη_L2 (t₀ + j))
          (hη_var (t₀ + j)) (integrable_norm_toEuclid_sq hv_L2) (sq_nonneg c₀) hpt] with ω hω
        exact hω.trans_eq (by simp only [c₀]; field_simp [(by positivity : ((t₀ : ℝ) + 1) ≠ 0)])
      have hstep_cond : P[fun ω ↦ ‖toEuclid (e (j + 1) ω)‖ ^ 2 | ℱ (t₀ + j)] ≤ᵐ[P]
          fun ω ↦ ‖toEuclid (e j ω)‖ ^ 2 + C / ((t₀ : ℝ) + 1) ^ 2 := by
        rw [show (fun ω ↦ ‖toEuclid (e (j + 1) ω)‖ ^ 2) = fun ω ↦ ‖toEuclid (u ω + v ω)‖ ^ 2
          from funext fun ω ↦ congrArg (fun x ↦ ‖toEuclid x‖ ^ 2) (he_step j hjB ω)]
        filter_upwards [condExp_norm_toEuclid_sq_add (ℱ (t₀ + j)) (ℱ.le (t₀ + j)) hu_adapt hu_L2
          hv_L2 (fun i ↦ condExp_const_mul_eq_zero _ c₂ (hηperp_zero (t₀ + j) i)), hv_le]
          with ω ha hv
        have hu_le : ‖toEuclid (u ω)‖ ≤ ‖toEuclid (e j ω)‖ := by
          rw [show u ω = c₁ • (M j *ᵥ e j ω) from rfl, toEuclid_smul, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul (div_le_one_of_le₀ (by linarith) (by positivity))
            (norm_toEuclid_mulVec_le (hM_DS j) (e j ω)) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        nlinarith [norm_nonneg (toEuclid (u ω)), norm_nonneg (toEuclid (e j ω))]
      have he_j_int := integrable_norm_toEuclid_sq (he_L2 j)
      filter_upwards [condExp_condExp_of_le (f := fun ω ↦ ‖toEuclid (e (j + 1) ω)‖ ^ 2)
        (ℱ.mono (Nat.le_add_right t₀ j)) (ℱ.le (t₀ + j)),
        condExp_mono (integrable_condExp : Integrable P[fun ω ↦ ‖toEuclid (e (j + 1) ω)‖ ^ 2 |
          ℱ (t₀ + j)] P) (he_j_int.add (integrable_const _)) hstep_cond,
        condExp_add he_j_int (integrable_const (C / ((t₀ : ℝ) + 1) ^ 2)) (ℱ t₀),
        ih (Nat.le_of_lt hjB)] with ω ht hm ha hi
      have ha' : P[fun ω ↦ ‖toEuclid (e j ω)‖ ^ 2 + C / ((t₀ : ℝ) + 1) ^ 2 | ℱ t₀] ω =
          P[fun ω ↦ ‖toEuclid (e j ω)‖ ^ 2 | ℱ t₀] ω +
            P[fun _ ↦ C / ((t₀ : ℝ) + 1) ^ 2 | ℱ t₀] ω := ha
      rw [show ((j + 1 : ℕ) : ℝ) * C / ((t₀ : ℝ) + 1) ^ 2 = (j : ℝ) * C / ((t₀ : ℝ) + 1) ^ 2 +
        C / ((t₀ : ℝ) + 1) ^ 2 from by simp only [Nat.cast_add, Nat.cast_one]; ring]
      calc P[fun ω ↦ ‖toEuclid (e (j + 1) ω)‖ ^ 2 | ℱ t₀] ω
            = P[P[fun ω ↦ ‖toEuclid (e (j + 1) ω)‖ ^ 2 | ℱ (t₀ + j)] | ℱ t₀] ω := ht.symm
        _ ≤ P[fun ω ↦ ‖toEuclid (e j ω)‖ ^ 2 + C / ((t₀ : ℝ) + 1) ^ 2 | ℱ t₀] ω := hm
        _ = P[fun ω ↦ ‖toEuclid (e j ω)‖ ^ 2 | ℱ t₀] ω + C / ((t₀ : ℝ) + 1) ^ 2 := by
            rw [ha', condExp_const (ℱ.le t₀) _ (μ := P)]
        _ ≤ (j : ℝ) * C / ((t₀ : ℝ) + 1) ^ 2 + C / ((t₀ : ℝ) + 1) ^ 2 := by linarith
  rw [show (fun ω ↦ ‖toEuclid (y (t₀ + B) ω)‖ ^ 2) = fun ω ↦ ‖toEuclid (z B ω + e B ω)‖ ^ 2 from
    funext fun ω ↦ congrArg (fun x ↦ ‖toEuclid x‖ ^ 2) (by ext i; simp [e])]
  filter_upwards [condExp_norm_toEuclid_sq_add (ℱ t₀) (ℱ.le t₀) (fun i ↦ (hz_prop B i).1)
    (fun i ↦ (hz_prop B i).2) (he_L2 B) (he_zero B le_rfl), he_sq B le_rfl] with ω hadd he
  dsimp only [z] at hadd; linarith

private lemma ae_tendsto_div_succ_noise {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ _mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (η : ℕ → Fin n → Ω → ℝ) (hη_L2 : ∀ t i, MemLp (η (t + 1) i) 2 P) {C : ℝ}
    (hη_var : ∀ t, P[fun ω ↦ ∑ i : Fin n, (η (t + 1) i ω) ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℕ ↦ ‖toEuclid (fun i ↦ η (r + 1) i ω)‖ / ((r : ℝ) + 1))
      atTop (𝓝 0) := by
  let g : ℕ → Ω → ℝ := fun r ω ↦ (‖toEuclid (fun i ↦ η (r + 1) i ω)‖ / ((r : ℝ) + 1)) ^ 2
  have hg_eq : ∀ r, g r = fun ω ↦ (1 / ((r : ℝ) + 1) ^ 2) * ∑ i : Fin n, (η (r + 1) i ω) ^ 2 :=
    fun r ↦ by ext ω; simp only [g, div_pow, norm_toEuclid_sq]; ring
  have hg_int : ∀ r, Integrable (g r) P := fun r ↦ by
    rw [hg_eq r]; exact (integrable_finsetSum _ fun i _ ↦
      (memLp_two_iff_integrable_sq (hη_L2 r i).aestronglyMeasurable).mp (hη_L2 r i)).const_mul _
  have hg_sum : Summable (fun r : ℕ ↦ ∫ ω, g r ω ∂P) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun r ↦ by
      rw [hg_eq r, integral_const_mul, ← integral_condExp (ℱ.le r)]
      have hle := (integral_mono_ae integrable_condExp (integrable_const C) (hη_var r)).trans_eq
        (by simp : ∫ _, C ∂P = C)
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring))
      (summable_one_div_add_one_sq.mul_left C)
  exact (ae_summable_of_nonneg_of_summable_integral hg_int (fun _ ↦ ae_of_all P fun _ ↦ sq_nonneg _)
    hg_sum).mono fun _ hω ↦ tendsto_zero_of_sq_tendsto_zero (fun _ ↦ by positivity)
    hω.tendsto_atTop_zero

private lemma tendsto_zero_of_block_step {B : ℕ} (hB : 1 ≤ B) {d e : ℕ → ℝ}
    (hd_nn : ∀ t, 0 ≤ d t) (K₀ : ℕ) (hstep : ∀ r ≥ K₀ * B, d (r + 1) ≤ d r + e r)
    (hblock : Tendsto (fun k : ℕ ↦ d ((k + K₀) * B)) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) : Tendsto d atTop (𝓝 0) := by
  have hind : ∀ k ≥ K₀, ∀ j, d (k * B + j) ≤ d (k * B) + ∑ l ∈ Finset.range j, e (k * B + l) :=
    fun k hk j ↦ by induction j with
    | zero => simp
    | succ j ih =>
      have := hstep (k * B + j) (le_trans (Nat.mul_le_mul_right B hk) (Nat.le_add_right _ _))
      rw [← add_assoc, Finset.sum_range_succ]; linarith
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hblock (ε / 2) (by linarith)
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp he (ε / (2 * (B : ℝ))) (by positivity)
  refine ⟨(K₀ + max K₁ R₁) * B, fun t ht ↦ ?_⟩; let k := t / B; let j := t % B
  have hk_ge : K₀ + max K₁ R₁ ≤ k := (Nat.le_div_iff_mul_le hB).mpr ht
  have h1 := (by simpa [Nat.mul_comm] using Nat.div_add_mod t B : k * B + j = t) ▸
    hind k (by omega) j
  have hblk : d (k * B) < ε / 2 := by
    have := hK₁ (k - K₀) (by omega)
    rwa [show k - K₀ + K₀ = k from by omega, Real.dist_eq, sub_zero,
      abs_of_nonneg (hd_nn _)] at this
  have hsum_le : ∑ l ∈ Finset.range j, e (k * B + l) ≤ ε / 2 := by
    have hB1 : k ≤ k * B := Nat.le_mul_of_pos_right k hB
    have hs := Finset.sum_le_sum (s := Finset.range j) fun l _ ↦ (le_abs_self _).trans
      (by simpa [Real.dist_eq] using (hR₁ (k * B + l) (by omega)).le)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mod_lt t (by omega : 0 < B)).le) (by positivity)).trans_eq
      (by field_simp [(by positivity : (B : ℝ) ≠ 0)]))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn t)]; linarith

private lemma ae_tendsto_of_block_contraction {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ _mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} [NeZero n]
    (hB : 1 ≤ B) (η : ℕ → Fin n → Ω → ℝ)
    (hη_L2 : ∀ t i, MemLp (η (t + 1) i) 2 P)
    (hη_zero : ∀ t i, P[η (t + 1) i | ℱ t] =ᵐ[P] 0) {C : ℝ}
    (hη_var : ∀ t, P[fun ω ↦ ∑ i : Fin n, (η (t + 1) i ω) ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C)
    (K₀ : ℕ) (M_seq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hM_DS : ∀ r ≥ K₀ * B, M_seq r ∈ doublyStochastic ℝ (Fin n)) (ν : ℕ → Ω → Fin n → ℝ)
    (hν_adapt : ∀ r i, StronglyMeasurable[ℱ r] (fun ω ↦ ν r ω i))
    (hν_L2 : ∀ r i, MemLp (fun ω ↦ ν r ω i) 2 P) {m : ℝ}
    (havg : ∀ᵐ ω ∂P, Tendsto (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ν t ω i) atTop (𝓝 m))
    (hy_step : ∀ r ≥ K₀ * B, ∀ ω,
      (fun i ↦ ν (r + 1) ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν (r + 1) ω l) =
        ((r : ℝ) / ((r : ℝ) + 1)) •
            (M_seq r *ᵥ fun i ↦ ν r ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν r ω l) +
          (1 / ((r : ℝ) + 1)) •
            fun i ↦ η (r + 1) i ω - (n : ℝ)⁻¹ * ∑ l : Fin n, η (r + 1) l ω)
    (rate : ℕ → ℝ) (hrate_pos : ∀ k, 0 < rate k) (hrate_div : ¬ Summable rate)
    (hcontr : ∀ k ω,
      let t₀ := (k + K₀) * B
      let y₀ : Fin n → ℝ := fun i ↦ ν t₀ ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν t₀ ω l
      ‖toEuclid (dampedStep t₀ (fun j ↦ M_seq (t₀ + j)) y₀ B)‖ ^ 2 ≤
        (1 - rate k) * ‖toEuclid y₀‖ ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ν t ω) atTop (𝓝 (fun _ ↦ m)) := by
  let y : ℕ → Ω → Fin n → ℝ := fun t ω i ↦ ν t ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν t ω l
  have hy_adapt : ∀ r i, StronglyMeasurable[ℱ r] (fun ω ↦ y r ω i) := fun r i ↦
    (hν_adapt r i).sub ((Finset.stronglyMeasurable_fun_sum _ fun l _ ↦ hν_adapt r l).const_mul _)
  have hy_L2 : ∀ r i, MemLp (fun ω ↦ y r ω i) 2 P := fun r i ↦
    (hν_L2 r i).sub ((memLp_finsetSum _ fun l _ ↦ hν_L2 r l).const_mul _)
  let ℱ_B : Filtration ℕ _mΩ :=
    { seq := fun k ↦ ℱ ((k + K₀) * B)
      mono' := fun _ _ hk ↦ ℱ.mono (Nat.mul_le_mul_right B (Nat.add_le_add_right hk K₀))
      le' := fun k ↦ ℱ.le ((k + K₀) * B) }
  let V : ℕ → Ω → ℝ := fun k ω ↦ ‖toEuclid (y ((k + K₀) * B) ω)‖ ^ 2
  let D : ℕ → Ω → ℝ := fun k ω ↦ rate k * V k ω
  let ξ_rs : ℕ → Ω → ℝ := fun k _ ↦ (B : ℝ) * C / ((((k + K₀) * B : ℕ) : ℝ) + 1) ^ 2
  have hC_nn : 0 ≤ C := nonneg_of_condExp_sum_sq_le P (ℱ 0) (hη_var 0)
  have hV_adapt : StronglyAdapted ℱ_B V := fun k ↦ sm_norm_toEuclid_sq (hy_adapt ((k + K₀) * B))
  have hRS : IsAlmostSupermartingale V 0 D ξ_rs ℱ_B P := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hV_adapt, stronglyAdapted_zero ℝ ℱ_B, fun k ↦ (hV_adapt k).const_mul _,
      fun _ ↦ stronglyMeasurable_const,
      fun k ↦ integrable_norm_toEuclid_sq (hy_L2 ((k + K₀) * B)),
      fun _ ↦ ae_of_all P fun _ ↦ sq_nonneg _, fun _ ↦ EventuallyLE.rfl,
      fun k ↦ ae_of_all P fun _ ↦ mul_nonneg (hrate_pos k).le (sq_nonneg _),
      fun _ ↦ ae_of_all P fun _ ↦ by positivity, fun k ↦ ?_⟩
    let t₀ := (k + K₀) * B
    have hK₀_le : K₀ * B ≤ t₀ := Nat.mul_le_mul_right B (Nat.le_add_left K₀ k)
    filter_upwards [condExp_block_disagreement η hη_L2 hη_zero hη_var t₀ B
      (fun j ↦ M_seq (t₀ + j)) (fun j ↦ hM_DS (t₀ + j) (by omega)) y hy_adapt hy_L2
      (fun j _ ω ↦ by simpa only [Nat.add_assoc] using hy_step (t₀ + j) (by omega) ω)] with ω hω
    have hc := hcontr k ω; dsimp only at hc
    have hω' : P[V (k + 1) | ℱ_B k] ω ≤
        ‖toEuclid (dampedStep t₀ (fun j ↦ M_seq (t₀ + j)) (y t₀ ω) B)‖ ^ 2 + ξ_rs k ω := by
      simpa only [V, ℱ_B, ξ_rs, (by ring : (k + 1 + K₀) * B = t₀ + B)] using hω
    simp only [Pi.zero_apply, add_zero, one_mul]
    calc P[V (k + 1) | ℱ_B k] ω ≤ (1 - rate k) * V k ω + ξ_rs k ω := by linarith
      _ = V k ω - D k ω + ξ_rs k ω := by simp only [D]; ring
  have hξ_sum : Summable (fun k : ℕ ↦ ∫ ω, ξ_rs k ω ∂P) := by
    simp_rw [show ∀ k, ∫ ω, ξ_rs k ω ∂P =
        ((B : ℝ) * C) * (1 / ((((k + K₀) * B : ℕ) : ℝ) + 1) ^ 2) from
      fun k ↦ by simp only [ξ_rs, integral_const, probReal_univ, smul_eq_mul]; ring]
    exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans (Nat.le_add_right k K₀)
          (Nat.le_mul_of_pos_right (k + K₀) hB)) 1) 2)) summable_one_div_add_one_sq).mul_left _
  obtain ⟨_, _, hD_sum, hV_lim⟩ := hRS.ae_summable_and_exists_tendsto_of_summable_integral
    (fun _ ↦ integrable_zero _ _ _) (fun _ ↦ integrable_const _) (by simp [summable_zero]) hξ_sum
  filter_upwards [havg, hD_sum, hV_lim, ae_tendsto_div_succ_noise η hη_L2 hη_var] with
      ω hω_avg hω_D ⟨v, hv_nn, hv_lim⟩ hω_noise
  rw [eq_zero_of_tendsto_of_summable_mul hv_nn hv_lim hrate_pos hrate_div hω_D] at hv_lim
  have hstep_norm : ∀ r ≥ K₀ * B, ‖toEuclid (y (r + 1) ω)‖ ≤
      ‖toEuclid (y r ω)‖ + ‖toEuclid (fun i ↦ η (r + 1) i ω)‖ / ((r : ℝ) + 1) := fun r hr ↦ by
    have hys : y (r + 1) ω = ((r : ℝ) / ((r : ℝ) + 1)) • (M_seq r *ᵥ y r ω) +
        (1 / ((r : ℝ) + 1)) •
          fun i ↦ η (r + 1) i ω - (n : ℝ)⁻¹ * ∑ l : Fin n, η (r + 1) l ω := hy_step r hr ω
    rw [hys, toEuclid_add, toEuclid_smul, toEuclid_smul]
    have h1 : ‖((r : ℝ) / ((r : ℝ) + 1)) • toEuclid (M_seq r *ᵥ y r ω)‖ ≤ ‖toEuclid (y r ω)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (div_le_one_of_le₀ (by linarith) (by positivity))
        (norm_toEuclid_mulVec_le (hM_DS r hr) (y r ω)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have h2 : ‖(1 / ((r : ℝ) + 1)) •
          toEuclid fun i ↦ η (r + 1) i ω - (n : ℝ)⁻¹ * ∑ l : Fin n, η (r + 1) l ω‖ ≤
        ‖toEuclid (fun i ↦ η (r + 1) i ω)‖ / ((r : ℝ) + 1) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_toEuclid_sub_avg_le _) (by positivity)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hdis := tendsto_zero_of_block_step hB (d := fun t ↦ ‖toEuclid (y t ω)‖)
    (fun _ ↦ norm_nonneg _) K₀ hstep_norm
    (tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) hv_lim) hω_noise
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hcoord : Tendsto (fun t ↦ y t ω i) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by
      have hsq : (y t ω i) ^ 2 ≤ ‖toEuclid (y t ω)‖ ^ 2 := by
        rw [norm_toEuclid_sq]; exact Finset.single_le_sum (f := fun j : Fin n ↦ (y t ω j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (y t ω i), sq_abs (y t ω i),
        norm_nonneg (toEuclid (y t ω))]) hdis)
  rw [show (fun t ↦ ν t ω i) = fun t ↦ y t ω i + (n : ℝ)⁻¹ * ∑ l : Fin n, ν t ω l from
    funext fun t ↦ by simp [y]]; simpa using hcoord.add hω_avg

/-! ### Stage B: Almost-Sure Convergence for Signal DP -/

/-- **Stage B (Almost-sure convergence of Signal DP under $B$-connected dynamic graphs)**:
under `GraphSequenceBConnected G B` and adapted martingale-difference innovations
`(ξ (s (t + 1) i ω) - m) + d (t + 1) i ω` with bounded conditional second moments, the
repaired Signal DP iterates `repairedDynamicOnlineSignal` converge `P`-almost surely to
`fun _ ↦ m`. -/
theorem repairedDynamicOnline_ae_tendsto {Ω S : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℕ ‹_›) (P : Measure Ω) [IsProbabilityMeasure P]
    {n B : ℕ} [NeZero n] (G : ℕ → SimpleGraph (Fin n)) [∀ t, DecidableRel (G t).Adj]
    (hB : GraphSequenceBConnected G B) (ξ : S → ℝ) (s : ℕ → Fin n → Ω → S)
    (d : ℕ → Fin n → Ω → ℝ) (ν₀ : Fin n → ℝ) (m : ℝ)
    (hη_adapt : ∀ t : ℕ, ∀ i : Fin n,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω))
    (hη_L2 : ∀ t : ℕ, ∀ i : Fin n,
      MemLp (fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω) 2 P)
    (hη_zero : ∀ t : ℕ, ∀ i : Fin n,
      P[fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω | ℱ t] =ᵐ[P] 0)
    (hη_var : ∃ C : ℝ, ∀ t : ℕ,
      P[fun ω ↦ ∑ i : Fin n, ((ξ (s (t + 1) i ω) - m) + d (t + 1) i ω) ^ 2 | ℱ t] ≤ᵐ[P]
        fun _ ↦ C) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t ↦ repairedDynamicOnlineSignal (fun r ↦ modifiedMHMatrix (G r)) ξ
        (fun k i ↦ s k i ω) (fun k i ↦ d k i ω) ν₀ t) atTop (𝓝 (fun _ ↦ m)) := by
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ modifiedMHMatrix (G r)
  have hcol : ∀ t : ℕ, 1 ᵥ* A (t + 1) = 1 := fun t ↦
    one_vecMul_of_mem_doublyStochastic (modifiedMHMatrix_mem_doublyStochastic (G (t + 1)))
  have havg := (ae_tendsto_avg_repairedDynamicOnline ℱ P A hcol ξ s d ν₀ m
    hη_adapt hη_L2 hη_zero hη_var).1
  by_cases hn2 : 2 ≤ n
  · obtain ⟨C, hC⟩ := hη_var; obtain ⟨hB1, hB2⟩ := graphSequenceBConnected_iff.mp hB
    let η : ℕ → Fin n → Ω → ℝ := fun r i ω ↦ (ξ (s r i ω) - m) + d r i ω
    let ν : ℕ → Ω → Fin n → ℝ := fun t ω ↦
      repairedDynamicOnlineSignal A ξ (fun k i ↦ s k i ω) (fun k i ↦ d k i ω) ν₀ t
    have ⟨hν_adapt, hν_L2⟩ := adapted_and_memLp_affine
      (fun _ ↦ 0) (fun t ↦ (t : ℝ) / ((t : ℝ) + 1)) (fun t ↦ 1 / ((t : ℝ) + 1))
      A ξ s d ν₀ m ν (fun _ ↦ rfl) (fun t ω i ↦ by
        simp only [ν, repairedDynamicOnlineSignal_succ, statVec_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, zero_mul, zero_add])
      hη_adapt hη_L2
    have hy_step : ∀ r ≥ 0 * B, ∀ ω : Ω,
        (fun i ↦ ν (r + 1) ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν (r + 1) ω l) =
          ((r : ℝ) / ((r : ℝ) + 1)) •
              (A (r + 1) *ᵥ fun i ↦ ν r ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν r ω l) +
            (1 / ((r : ℝ) + 1)) •
              fun i ↦ η (r + 1) i ω - (n : ℝ)⁻¹ * ∑ l : Fin n, η (r + 1) l ω := fun r _ ω ↦
      sub_avg_step_of_affine (A (r + 1)) (modifiedMHMatrix_mem_doublyStochastic _) ξ m r
        (ν r ω) (ν (r + 1) ω) (fun i ↦ s (r + 1) i ω) (fun i ↦ d (r + 1) i ω) fun i ↦ by
          simp only [ν, repairedDynamicOnlineSignal_succ, statVec_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
    let c_B : ℝ := 1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + (B : ℝ)))
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB1
    have hc_B_pos : 0 < c_B := by positivity
    have hc_B_le : c_B ≤ 1 := by
      have hB_r : (1 : ℝ) ≤ B := by exact_mod_cast hB1
      have h3 : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn2) 3
      norm_num at h3; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    refine ae_tendsto_of_block_contraction hB1 η hη_L2 hη_zero hC 0
      (fun r ↦ A (r + 1)) (fun r _ ↦ modifiedMHMatrix_mem_doublyStochastic _) ν hν_adapt hν_L2
      havg hy_step (fun _ ↦ c_B) (fun _ ↦ hc_B_pos) (fun hs ↦
        hc_B_pos.ne' (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)) fun k ω ↦ ?_
    dsimp only; rw [Nat.add_zero]
    by_cases hk0 : k = 0
    · subst hk0
      let y₀ : Fin n → ℝ := fun i ↦ ν (0 * B) ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν (0 * B) ω l
      have hfrom : ∀ j ≥ 1, dampedStep (0 * B) (fun j ↦ A (0 * B + j + 1)) y₀ j = 0 :=
        fun j hj ↦ by induction j with
          | zero => omega
          | succ j ih =>
            by_cases hj0 : j = 0
            · subst hj0; simp [dampedStep]
            · rw [dampedStep, ih (by omega), Matrix.mulVec_zero, smul_zero]
      rw [hfrom B hB1, toEuclid_zero, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sub_nonneg.mpr hc_B_le) (sq_nonneg _)
    · let G_shift : ℕ → SimpleGraph (Fin n) := fun r ↦ G (k * B + r)
      have hB_shift : GraphSequenceBConnected G_shift B :=
        graphSequenceBConnected_iff.mpr ⟨hB1, fun m' ↦ by
          have hEq : (⨆ r ∈ Finset.Ico (m' * B + 1) ((m' + 1) * B + 1), G_shift r) =
              ⨆ r ∈ Finset.Ico ((k + m') * B + 1) (((k + m') + 1) * B + 1), G r := by
            ext u v; simp only [SimpleGraph.iSup_adj, Finset.mem_Ico, G_shift]
            have hkm : (k + m') * B = k * B + m' * B := Nat.add_mul k m' B
            have hkm1 : (k + m' + 1) * B = k * B + (m' + 1) * B := by ring
            exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨k * B + r, ⟨by omega, by omega⟩, h⟩, fun ⟨r, hr, h⟩ ↦
              ⟨r - k * B, ⟨by omega, by omega⟩,
                by rwa [show k * B + (r - k * B) = r from by omega]⟩⟩
          exact hEq ▸ hB2 (k + m')⟩
      let y₀ : Fin n → ℝ := fun i ↦ ν (k * B) ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν (k * B) ω l
      have hdamp := block_damped_norm_sq_le (k * B) (Nat.mul_pos (Nat.pos_of_ne_zero hk0) hB1)
        (fun j ↦ A (k * B + j + 1)) y₀ B
      have hcontr := dynamic_mvue_B_connected_contraction hn2 hB_shift y₀ 0; dsimp only at hcontr
      have hy_sum0 : (n : ℝ)⁻¹ * ∑ i : Fin n, y₀ i = 0 := by rw [sum_sub_avg_eq_zero, mul_zero]
      have hto0 : toEuclid (fun _ : Fin n ↦ (0 : ℝ)) = 0 := toEuclid_zero
      simp only [hy_sum0, consensusVec_eq_toEuclid, hto0, sub_zero, zero_mul, zero_add, one_mul,
        timeVaryingMVUE_zero] at hcontr
      have hw_eq : ∀ j, plainStep (fun j ↦ A (k * B + j + 1)) y₀ j =
          timeVaryingMVUE (fun r ↦ modifiedMHMatrix (G_shift r)) y₀ j := fun j ↦ by
        induction j with
        | zero => simp [plainStep]
        | succ j ih => rw [plainStep, ih, timeVaryingMVUE_succ]; simp [A, G_shift, Nat.add_assoc]
      rw [hw_eq B] at hdamp; exact hdamp.trans hcontr
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1; filter_upwards [havg] with ω hω
    refine tendsto_pi_nhds.mpr fun i ↦ ?_; rw [Fin.eq_zero i]; simpa using hω

/-! ### Stage C: Almost-Sure Convergence for Network DP -/

private lemma abs_sub_le_length_mul_walk {n : ℕ} {H : SimpleGraph (Fin n)} {y : Fin n → ℝ}
    {M : ℝ} (hM : ∀ u v : Fin n, H.Adj u v → |y u - y v| ≤ M) :
    ∀ {a b : Fin n} (q : H.Walk a b), |y a - y b| ≤ (q.length : ℝ) * M
  | _, _, .nil => by simp
  | a, b, .cons (v := c) hadj q' => by
    have ih := abs_sub_le_length_mul_walk hM q'
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [abs_sub_le (y a) (y c) (y b), hM a c hadj]

private lemma exists_adj_sq_diff_ge_of_conn_sum_zero {n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph (Fin n)} (hconn : H.Connected) (y : Fin n → ℝ) (hy : ∑ i, y i = 0) :
    ∃ u v : Fin n, H.Adj u v ∧ ‖toEuclid y‖ ^ 2 ≤ (n : ℝ) ^ 3 * (y u - y v) ^ 2 := by
  by_cases hy0 : ‖toEuclid y‖ = 0
  · obtain ⟨w⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
    cases w with | cons hadj _ =>
      exact ⟨_, _, hadj, by rw [hy0, zero_pow two_ne_zero]; positivity⟩
  have hynorm_pos : 0 < ‖toEuclid y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ y hne
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ y hne
  have himin_le0 : y imin ≤ 0 := by
    by_contra hlt; push Not at hlt
    linarith [Finset.sum_pos (fun i _ ↦ lt_of_lt_of_le hlt (himin i (Finset.mem_univ i))) hne]
  have himax_ge0 : 0 ≤ y imax := by
    by_contra hlt; push Not at hlt
    have hneg : 0 < ∑ i : Fin n, (-y i) := Finset.sum_pos
      (fun i _ ↦ neg_pos.mpr (lt_of_le_of_lt (himax i (Finset.mem_univ i)) hlt)) hne
    simp only [Finset.sum_neg_distrib] at hneg; linarith
  have hnorm_le : ‖toEuclid y‖ ^ 2 ≤ (n : ℝ) * (y imax - y imin) ^ 2 := by
    rw [norm_toEuclid_sq]
    calc ∑ i : Fin n, (y i) ^ 2 ≤ ∑ _i : Fin n, (y imax - y imin) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ (sq_abs (y i)).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [himin i (Finset.mem_univ i)],
              by linarith [himax i (Finset.mem_univ i)]⟩) 2
      _ = (n : ℝ) * (y imax - y imin) ^ 2 := by simp
  by_contra hcon; push Not at hcon; have hn_pos : (0 : ℝ) < n := by positivity
  have hM : ∀ u v : Fin n, H.Adj u v → |y u - y v| ≤ ‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n) :=
    fun u v hadj ↦ by
      have hsq_lt : |y u - y v| ^ 2 < (‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n)) ^ 2 := by
        rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, lt_div_iff₀ (by positivity)]
        linarith [hcon u v hadj]
      nlinarith [abs_nonneg (y u - y v),
        show 0 ≤ ‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n) by positivity]
  obtain ⟨w⟩ := hconn imin imax; let p := w.toPath
  have hlen : (p.1.length : ℝ) ≤ (n : ℝ) - 1 := by
    have hlt : p.1.length < Fintype.card (Fin n) := p.2.length_lt; rw [Fintype.card_fin] at hlt
    have hc : (p.1.length : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hlt : p.1.length + 1 ≤ n)
    linarith
  have hM_pos : 0 < ‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n) := by positivity
  have hdiff_lt : y imax - y imin < ‖toEuclid y‖ / Real.sqrt n := by
    have h1 : y imax - y imin ≤ |y imin - y imax| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : (p.1.length : ℝ) * (‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n)) <
        (n : ℝ) * (‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n)) :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt hlen (by linarith)) hM_pos
    have h3 : (n : ℝ) * (‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n)) =
        ‖toEuclid y‖ / Real.sqrt n := by field_simp [hn_pos.ne']
    linarith [abs_sub_le_length_mul_walk hM p.1]
  have hsq_lt : (y imax - y imin) ^ 2 < ‖toEuclid y‖ ^ 2 / (n : ℝ) := by
    have hsq : (y imax - y imin) ^ 2 < (‖toEuclid y‖ / Real.sqrt n) ^ 2 := by
      nlinarith [show 0 ≤ y imax - y imin by linarith, show 0 ≤ ‖toEuclid y‖ / Real.sqrt n by
        positivity]
    rwa [div_pow, Real.sq_sqrt hn_pos.le] at hsq
  rw [lt_div_iff₀ hn_pos, mul_comm] at hsq_lt; linarith

private lemma norm_toEuclid_sq_convex_comb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (z : Fin n → ℝ) :
    ‖toEuclid (((1 - α) • (1 : Matrix (Fin n) (Fin n) ℝ) + α • A) *ᵥ z)‖ ^ 2 =
      (1 - α) * ‖toEuclid z‖ ^ 2 + α * ‖toEuclid (A *ᵥ z)‖ ^ 2 -
        α * (1 - α) * ‖toEuclid (A *ᵥ z - z)‖ ^ 2 := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, norm_toEuclid_sq,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma onlineNetworkMatrix_dissipation_and_step {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (z : Fin n → ℝ) :
    ((1 / (t : ℝ)) * (1 / (4 * (n : ℝ))) *
        ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (z i - z j) ^ 2 ≤
      ‖toEuclid z‖ ^ 2 - ‖toEuclid (onlineNetworkMatrix (modifiedMHMatrix G) t *ᵥ z)‖ ^ 2) ∧
    (‖toEuclid (onlineNetworkMatrix (modifiedMHMatrix G) t *ᵥ z - z)‖ ^ 2 ≤
      ‖toEuclid z‖ ^ 2 - ‖toEuclid (onlineNetworkMatrix (modifiedMHMatrix G) t *ᵥ z)‖ ^ 2) := by
  let α : ℝ := 1 / (t : ℝ); have hα_nn : 0 ≤ α := by positivity
  have hα_le : α ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ht) (by positivity)
  have heq : onlineNetworkMatrix (modifiedMHMatrix G) t =
      (1 - α) • (1 : Matrix (Fin n) (Fin n) ℝ) + α • modifiedMHMatrix G :=
    onlineNetworkMatrix_def _ _
  have hcomb := norm_toEuclid_sq_convex_comb (modifiedMHMatrix G) α z
  have hrem_nn : 0 ≤ α * (1 - α) * ‖toEuclid (modifiedMHMatrix G *ᵥ z - z)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα_nn (sub_nonneg.mpr hα_le)) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [heq, hcomb]
    linarith [mul_le_mul_of_nonneg_left (modifiedMHMatrix_energy_dissipation G z) hα_nn]
  · have hstep_vec : onlineNetworkMatrix (modifiedMHMatrix G) t *ᵥ z - z =
        α • (modifiedMHMatrix G *ᵥ z - z) := by
      ext i; rw [heq]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hnorm_step : ‖toEuclid (onlineNetworkMatrix (modifiedMHMatrix G) t *ᵥ z - z)‖ ^ 2 =
        α ^ 2 * ‖toEuclid (modifiedMHMatrix G *ᵥ z - z)‖ ^ 2 := by
      rw [hstep_vec, toEuclid_smul, norm_smul, Real.norm_of_nonneg hα_nn, mul_pow]
    have h1 := (mul_le_mul_of_nonneg_right (by nlinarith : α ^ 2 ≤ α) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (modifiedMHMatrix_step_sq_le_energy_dissipation G z) hα_nn)
    rw [hnorm_step, heq, hcomb]; linarith

private lemma sum_range_telescope (f : ℕ → ℝ) (B : ℕ) :
    ∑ k ∈ Finset.range B, (f k - f (k + 1)) = f 0 - f B := by
  induction B with | zero => simp | succ B ih => rw [Finset.sum_range_succ, ih]; ring

private lemma onlineNetworkMatrix_B_connected_contraction {n B : ℕ} (hn : 2 ≤ n)
    {G : ℕ → SimpleGraph (Fin n)} [∀ t, DecidableRel (G t).Adj]
    (hB : GraphSequenceBConnected G B) {m : ℕ} (hm : 1 ≤ m)
    (y₀ : Fin n → ℝ) (hy₀ : ∑ i : Fin n, y₀ i = 0) :
    let t₀ := m * B
    let w := plainStep
      (fun j ↦ onlineNetworkMatrix (modifiedMHMatrix (G (t₀ + j + 1))) (t₀ + j)) y₀
    ‖toEuclid (w B)‖ ^ 2 ≤
      (1 - (1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) * (B : ℝ))) / ((m : ℝ) + 1)) *
        ‖toEuclid y₀‖ ^ 2 := by
  intro t₀ w; obtain ⟨hB1, hB2⟩ := graphSequenceBConnected_iff.mp hB
  have ht₀_pos : 1 ≤ t₀ := Nat.mul_pos hm hB1
  have hw_DS : ∀ j, onlineNetworkMatrix (modifiedMHMatrix (G (t₀ + j + 1))) (t₀ + j) ∈
      doublyStochastic ℝ (Fin n) := fun j ↦
    onlineNetworkMatrix_mem_doublyStochastic (modifiedMHMatrix_mem_doublyStochastic _) (by omega)
  have hw_step : ∀ j, w (j + 1) =
      onlineNetworkMatrix (modifiedMHMatrix (G (t₀ + j + 1))) (t₀ + j) *ᵥ w j := fun _ ↦ rfl
  have hw_sum : ∀ j, ∑ i : Fin n, w j i = 0 := fun j ↦ by induction j with
    | zero => exact hy₀ | succ j ih =>
      rw [hw_step j, sum_mulVec_of_one_vecMul (one_vecMul_of_mem_doublyStochastic (hw_DS j)), ih]
  let Δ := ‖toEuclid (w 0)‖ ^ 2 - ‖toEuclid (w B)‖ ^ 2
  have hΔ_eq : ∑ j ∈ Finset.range B, (‖toEuclid (w j)‖ ^ 2 - ‖toEuclid (w (j + 1))‖ ^ 2) = Δ :=
    sum_range_telescope (fun j ↦ ‖toEuclid (w j)‖ ^ 2) B
  have hΔ_nn : ∀ j, 0 ≤ ‖toEuclid (w j)‖ ^ 2 - ‖toEuclid (w (j + 1))‖ ^ 2 := fun j ↦ by
    have hle := norm_toEuclid_mulVec_le (hw_DS j) (w j); rw [hw_step j]
    nlinarith [norm_nonneg (toEuclid (onlineNetworkMatrix
      (modifiedMHMatrix (G (t₀ + j + 1))) (t₀ + j) *ᵥ w j)), norm_nonneg (toEuclid (w j))]
  obtain ⟨u, v, hadjH, hgap⟩ := exists_adj_sq_diff_ge_of_conn_sum_zero hn (hB2 m) (w 0) (hw_sum 0)
  obtain ⟨r, hr_mem, hr_adj⟩ : ∃ r ∈ Finset.Ico (m * B + 1) ((m + 1) * B + 1), (G r).Adj u v := by
    simpa [SimpleGraph.iSup_adj] using hadjH
  have hr_bounds := Finset.mem_Ico.mp hr_mem; let j₀ := r - (t₀ + 1)
  have hj₀_lt : j₀ < B := by have : (m + 1) * B = m * B + B := Nat.succ_mul m B; omega
  have hr_eq : t₀ + j₀ + 1 = r := by omega
  have hne_uv : u ≠ v := (G r).ne_of_adj hr_adj; have hn_pos : (0 : ℝ) < n := by positivity
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB1
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hj₀_diss : (1 / (((m + 1 : ℕ) : ℝ) * (B : ℝ))) * (1 / (2 * (n : ℝ))) *
      (w j₀ u - w j₀ v) ^ 2 ≤ ‖toEuclid (w j₀)‖ ^ 2 - ‖toEuclid (w (j₀ + 1))‖ ^ 2 := by
    have hd := (onlineNetworkMatrix_dissipation_and_step (G (t₀ + j₀ + 1))
      (by omega : 1 ≤ t₀ + j₀) (w j₀)).1; rw [← hw_step j₀] at hd
    have hadj' : (G (t₀ + j₀ + 1)).Adj u v := hr_eq.symm ▸ hr_adj
    have hpair : 2 * (w j₀ u - w j₀ v) ^ 2 ≤
        ∑ i : Fin n, ∑ j ∈ (G (t₀ + j₀ + 1)).neighborFinset i, (w j₀ i - w j₀ j) ^ 2 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : Fin n ↦ ∑ j ∈ (G (t₀ + j₀ + 1)).neighborFinset i, (w j₀ i - w j₀ j) ^ 2)
        (Finset.subset_univ ({u, v} : Finset (Fin n)))
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Finset.sum_pair hne_uv] at hsub
      linarith [hsub, Finset.single_le_sum (f := fun j ↦ (w j₀ u - w j₀ j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (((G (t₀ + j₀ + 1)).mem_neighborFinset u v).mpr hadj'),
        Finset.single_le_sum (f := fun j ↦ (w j₀ v - w j₀ j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (((G (t₀ + j₀ + 1)).mem_neighborFinset v u).mpr hadj'.symm),
        show (w j₀ v - w j₀ u) ^ 2 = (w j₀ u - w j₀ v) ^ 2 by ring]
    have hα_lb : 1 / (((m + 1 : ℕ) : ℝ) * (B : ℝ)) ≤ 1 / ((t₀ + j₀ : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < t₀ + j₀))
        (by exact_mod_cast (by have := Nat.succ_mul m B; omega : t₀ + j₀ ≤ (m + 1) * B))
    have hmul1 := le_trans (mul_le_mul_of_nonneg_left hpair (by positivity)) hd
    have hring : (1 / ((t₀ + j₀ : ℕ) : ℝ)) * (1 / (4 * (n : ℝ))) * (2 * (w j₀ u - w j₀ v) ^ 2) =
        (1 / ((t₀ + j₀ : ℕ) : ℝ)) * (1 / (2 * (n : ℝ))) * (w j₀ u - w j₀ v) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_lb
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))) (sq_nonneg (w j₀ u - w j₀ v))]
  have hj₀_le_Δ : ‖toEuclid (w j₀)‖ ^ 2 - ‖toEuclid (w (j₀ + 1))‖ ^ 2 ≤ Δ := by
    rw [← hΔ_eq]; exact Finset.single_le_sum (fun j _ ↦ hΔ_nn j) (Finset.mem_range.mpr hj₀_lt)
  have hedge_j₀ : 2 * (w j₀ u - w j₀ v) ^ 2 ≤ 4 * (n : ℝ) * (B : ℝ) * ((m : ℝ) + 1) * Δ := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans hj₀_diss hj₀_le_Δ)
      (show 0 ≤ 4 * (n : ℝ) * (B : ℝ) * ((m : ℝ) + 1) by positivity)
    have hring : 4 * (n : ℝ) * (B : ℝ) * ((m : ℝ) + 1) *
        ((1 / (((m + 1 : ℕ) : ℝ) * (B : ℝ))) * (1 / (2 * (n : ℝ))) * (w j₀ u - w j₀ v) ^ 2) =
        2 * (w j₀ u - w j₀ v) ^ 2 := by
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hn_pos.ne', hB_pos.ne', hm1_pos.ne']; ring
    linarith
  have hdrift : ‖toEuclid (w j₀ - w 0)‖ ^ 2 ≤ (B : ℝ) * Δ := by
    have hsum_vec : toEuclid (w j₀ - w 0) =
        ∑ j ∈ Finset.range j₀, toEuclid (w (j + 1) - w j) := by
      rw [show w j₀ - w 0 = ∑ j ∈ Finset.range j₀, (w (j + 1) - w j) from by
        ext i; simp only [Finset.sum_apply, Pi.sub_apply]
        simpa [sub_eq_add_neg, add_comm] using (sum_range_telescope (fun j ↦ -w j i) j₀).symm]
      induction (Finset.range j₀) using Finset.induction with
      | empty => simp | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, toEuclid_add, ih]
    have hcs : (∑ j ∈ Finset.range j₀, ‖toEuclid (w (j + 1) - w j)‖) ^ 2 ≤
        ((Finset.range j₀).card : ℝ) *
          ∑ j ∈ Finset.range j₀, ‖toEuclid (w (j + 1) - w j)‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range j₀)
        (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖toEuclid (w (j + 1) - w j)‖)
    have hstep_sum : ∑ j ∈ Finset.range j₀, ‖toEuclid (w (j + 1) - w j)‖ ^ 2 ≤ Δ :=
      (Finset.sum_le_sum fun j _ ↦ (onlineNetworkMatrix_dissipation_and_step
        (G (t₀ + j + 1)) (by omega) (w j)).2).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj₀_lt.le)
          fun j _ _ ↦ hΔ_nn j).trans_eq hΔ_eq)
    exact (pow_le_pow_left₀ (norm_nonneg _) (hsum_vec ▸ norm_sum_le _ _) 2).trans (hcs.trans
      (le_trans (mul_le_mul_of_nonneg_right (by rw [Finset.card_range]; exact_mod_cast hj₀_lt.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_le_mul_of_nonneg_left hstep_sum (by positivity))))
  have hdiff_bound : (w 0 u - w 0 v) ^ 2 ≤ 4 * ((n : ℝ) + 1) * (B : ℝ) * ((m : ℝ) + 1) * Δ := by
    let z := w j₀ - w 0
    have hsq1 : (w 0 u - w 0 v) ^ 2 ≤ 2 * (w j₀ u - w j₀ v) ^ 2 + 2 * (z u - z v) ^ 2 := by
      rw [show w 0 u - w 0 v = (w j₀ u - w j₀ v) - (z u - z v) from by
        simp only [z, Pi.sub_apply]; ring]
      nlinarith [sq_nonneg ((w j₀ u - w j₀ v) + (z u - z v))]
    have hz_uv : (z u - z v) ^ 2 ≤ 2 * ((z u) ^ 2 + (z v) ^ 2) := by
      nlinarith [sq_nonneg (z u + z v)]
    have hz_sum : (z u) ^ 2 + (z v) ^ 2 ≤ ‖toEuclid z‖ ^ 2 := by
      rw [norm_toEuclid_sq]; simpa only [Finset.sum_pair hne_uv] using
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({u, v} : Finset (Fin n)))
          (fun w _ _ ↦ sq_nonneg (z w))
    have hΔ_tot_nn : 0 ≤ Δ := by rw [← hΔ_eq]; exact Finset.sum_nonneg fun j _ ↦ hΔ_nn j
    have hBΔ : (B : ℝ) * Δ ≤ (B : ℝ) * ((m : ℝ) + 1) * Δ := by
      nlinarith [show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) m]]
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (hgap.trans (mul_le_mul_of_nonneg_left hdiff_bound (by positivity)))
    (show 0 ≤ (1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) * (B : ℝ))) / ((m : ℝ) + 1) by positivity)
  have hring : ((1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) * (B : ℝ))) / ((m : ℝ) + 1)) *
      ((n : ℝ) ^ 3 * (4 * ((n : ℝ) + 1) * (B : ℝ) * ((m : ℝ) + 1) * Δ)) = Δ := by
    field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity), hB_pos.ne', hm1_pos.ne']
  have hw0 : w 0 = y₀ := rfl; dsimp only [Δ] at hring hmul; rw [hw0] at hring hmul; linarith

/-- **Stage C (Almost-sure convergence of Network DP under $B$-connected dynamic graphs)**:
under `GraphSequenceBConnected G B` and adapted martingale-difference innovations
`(ξ (s (t + 1) i ω) - m) + d (t + 1) i ω` with bounded conditional second moments, the
repaired Network DP iterates `repairedDynamicOnlineNetwork` converge `P`-almost surely to
`fun _ ↦ m`. -/
theorem repairedDynamicOnlineNetwork_ae_tendsto {Ω S : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℕ ‹_›) (P : Measure Ω) [IsProbabilityMeasure P]
    {n B : ℕ} [NeZero n] (G : ℕ → SimpleGraph (Fin n)) [∀ t, DecidableRel (G t).Adj]
    (hB : GraphSequenceBConnected G B) (ξ : S → ℝ) (s : ℕ → Fin n → Ω → S)
    (d : ℕ → Fin n → Ω → ℝ) (ν₀ : Fin n → ℝ) (m : ℝ)
    (hη_adapt : ∀ t : ℕ, ∀ i : Fin n,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω))
    (hη_L2 : ∀ t : ℕ, ∀ i : Fin n,
      MemLp (fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω) 2 P)
    (hη_zero : ∀ t : ℕ, ∀ i : Fin n,
      P[fun ω ↦ (ξ (s (t + 1) i ω) - m) + d (t + 1) i ω | ℱ t] =ᵐ[P] 0)
    (hη_var : ∃ C : ℝ, ∀ t : ℕ,
      P[fun ω ↦ ∑ i : Fin n, ((ξ (s (t + 1) i ω) - m) + d (t + 1) i ω) ^ 2 | ℱ t] ≤ᵐ[P]
        fun _ ↦ C) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t ↦ repairedDynamicOnlineNetwork (fun r ↦ modifiedMHMatrix (G r)) ξ
        (fun k i ↦ s k i ω) (fun k i ↦ d k i ω) ν₀ t) atTop (𝓝 (fun _ ↦ m)) := by
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ modifiedMHMatrix (G r)
  have hcol : ∀ t : ℕ, 1 ᵥ* A (t + 1) = 1 := fun t ↦
    one_vecMul_of_mem_doublyStochastic (modifiedMHMatrix_mem_doublyStochastic (G (t + 1)))
  have havg := (ae_tendsto_avg_repairedDynamicOnline ℱ P A hcol ξ s d ν₀ m
    hη_adapt hη_L2 hη_zero hη_var).2
  by_cases hn2 : 2 ≤ n
  · obtain ⟨C, hC⟩ := hη_var; obtain ⟨hB1, _⟩ := graphSequenceBConnected_iff.mp hB
    let η : ℕ → Fin n → Ω → ℝ := fun r i ω ↦ (ξ (s r i ω) - m) + d r i ω
    let ν : ℕ → Ω → Fin n → ℝ := fun t ω ↦
      repairedDynamicOnlineNetwork A ξ (fun k i ↦ s k i ω) (fun k i ↦ d k i ω) ν₀ t
    have ⟨hν_adapt, hν_L2⟩ := adapted_and_memLp_affine
      (fun t ↦ ((t : ℝ) - 1) / ((t : ℝ) + 1)) (fun t ↦ 1 / ((t : ℝ) + 1))
      (fun t ↦ 1 / ((t : ℝ) + 1)) A ξ s d ν₀ m ν (fun _ ↦ rfl) (fun t ω i ↦ by
        simp only [ν, repairedDynamicOnlineNetwork_succ, statVec_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct])
      hη_adapt hη_L2
    let A_tilde : ℕ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ onlineNetworkMatrix (A (r + 1)) r
    have hA_tilde_DS : ∀ r ≥ 1 * B, A_tilde r ∈ doublyStochastic ℝ (Fin n) := fun r hr ↦
      onlineNetworkMatrix_mem_doublyStochastic (modifiedMHMatrix_mem_doublyStochastic _)
        (le_trans (by simpa using hB1) hr)
    have hy_step : ∀ r ≥ 1 * B, ∀ ω : Ω,
        (fun i ↦ ν (r + 1) ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν (r + 1) ω l) =
          ((r : ℝ) / ((r : ℝ) + 1)) •
              (A_tilde r *ᵥ fun i ↦ ν r ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν r ω l) +
            (1 / ((r : ℝ) + 1)) •
              fun i ↦ η (r + 1) i ω - (n : ℝ)⁻¹ * ∑ l : Fin n, η (r + 1) l ω := by
      intro r hr ω; have hr1_nat : 1 ≤ r := le_trans (by simpa using hB1) hr
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
      refine sub_avg_step_of_affine (A_tilde r) (hA_tilde_DS r hr) ξ m r (ν r ω) (ν (r + 1) ω)
        (fun i ↦ s (r + 1) i ω) (fun i ↦ d (r + 1) i ω) fun i ↦ ?_
      simp only [ν, repairedDynamicOnlineNetwork_succ, statVec_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, A_tilde, onlineNetworkMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]; field_simp [hr_ne, hr1]
    let c' : ℝ := 1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) * (B : ℝ))
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB1
    have hc'_pos : 0 < c' := by positivity
    let rate : ℕ → ℝ := fun k ↦ c' / ((k : ℝ) + 2)
    have hrate_div : ¬ Summable rate := fun hs ↦ by
      have hcancel : ∀ k : ℕ, c'⁻¹ * (c' / ((k : ℝ) + 2)) = 1 / ((k : ℝ) + 1 + 1) := fun k ↦ by
        field_simp [hc'_pos.ne']; ring
      exact not_summable_one_div_add_nat 1
        (by simpa only [rate, hcancel, Nat.cast_one] using hs.mul_left c'⁻¹)
    refine ae_tendsto_of_block_contraction hB1 η hη_L2 hη_zero hC 1 A_tilde hA_tilde_DS ν
      hν_adapt hν_L2 havg hy_step rate (fun _ ↦ by positivity) hrate_div fun k ω ↦ ?_
    dsimp only; let t₀ := (k + 1) * B
    let y₀ : Fin n → ℝ := fun i ↦ ν t₀ ω i - (n : ℝ)⁻¹ * ∑ l : Fin n, ν t₀ ω l
    have hdamp := block_damped_norm_sq_le t₀ (Nat.mul_pos (Nat.succ_pos k) hB1)
      (fun j ↦ A_tilde (t₀ + j)) y₀ B
    have hcontr := onlineNetworkMatrix_B_connected_contraction hn2 hB (by omega : 1 ≤ k + 1) y₀
      (sum_sub_avg_eq_zero _); dsimp only at hcontr
    have hk_cast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    exact hdamp.trans (by simpa only [c', rate, t₀, A_tilde, A, hk_cast] using hcontr)
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1; filter_upwards [havg] with ω hω
    refine tendsto_pi_nhds.mpr fun i ↦ ?_; rw [Fin.eq_zero i]; simpa using hω

/-! ### Stage D: Concrete Infinite Rademacher Joint Witness -/

/-- Fair-coin Bernoulli measure on `Bool` with equal mass $1/2$ on `false` and `true`. -/
noncomputable def rademacherStepMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

lemma rademacherStepMeasure_def :
    rademacherStepMeasure = (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := by rfl

/-- Infinite i.i.d. fair-coin product measure on `ℕ → Bool`. -/
noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherStepMeasure)

lemma rademacherMeasure_def :
    rademacherMeasure = Measure.infinitePi (fun _ : ℕ ↦ rademacherStepMeasure) := by rfl

/-- Natural filtration on `ℕ → Bool` generated by the first `t` coordinates. -/
def rademacherFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := MeasurableSpace.comap (fun (ω : ℕ → Bool) (k : Fin t) ↦ ω k) inferInstance
  mono' t₁ t₂ ht := by
    dsimp only; rw [show (fun (ω : ℕ → Bool) (k : Fin t₁) ↦ ω k) =
        (fun (u : Fin t₂ → Bool) (k : Fin t₁) ↦ u ⟨k.1, lt_of_lt_of_le k.2 ht⟩) ∘
          (fun ω (k : Fin t₂) ↦ ω k) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_pi_apply _).comap_le
  le' _ := (Measurable.of_eval fun k ↦ measurable_pi_apply k.1).comap_le

lemma rademacherFiltration_apply (t : ℕ) :
    rademacherFiltration t =
      MeasurableSpace.comap (fun (ω : ℕ → Bool) (k : Fin t) ↦ ω k) inferInstance := by rfl

/-- **Stage D (Concrete intended-domain joint witness)**: on `ℕ → Bool` with
`rademacherMeasure`, `rademacherFiltration`, `G = fun _ ↦ (⊤ : SimpleGraph (Fin 2))` (`B = 1`),
`m = 1`, `ν₀ = ![2, -2]`, and i.i.d. Rademacher innovations, all hypotheses of both
`repairedDynamicOnline_ae_tendsto` and `repairedDynamicOnlineNetwork_ae_tendsto` hold jointly
and both dynamics converge almost surely to `fun _ ↦ 1`. -/
theorem repairedDynamicOnline_ae_tendsto_witness :
    let G : ℕ → SimpleGraph (Fin 2) := fun _ ↦ ⊤
    let s : ℕ → Fin 2 → (ℕ → Bool) → ℝ := fun t _ ω ↦
      match t with | 0 => 0 | k + 1 => if ω k then 2 else 0
    let ν₀ : Fin 2 → ℝ := ![2, -2]
    GraphSequenceBConnected G 1 ∧
      (∀ t : ℕ, ∀ i : Fin 2, StronglyMeasurable[rademacherFiltration (t + 1)]
        (fun ω ↦ (id (s (t + 1) i ω) - (1 : ℝ)) +
          (0 : ℕ → Fin 2 → (ℕ → Bool) → ℝ) (t + 1) i ω)) ∧
      (∀ t : ℕ, ∀ i : Fin 2, MemLp (fun ω ↦ (id (s (t + 1) i ω) - (1 : ℝ)) +
        (0 : ℕ → Fin 2 → (ℕ → Bool) → ℝ) (t + 1) i ω) 2 rademacherMeasure) ∧
      (∀ t : ℕ, ∀ i : Fin 2, rademacherMeasure[fun ω ↦ (id (s (t + 1) i ω) - (1 : ℝ)) +
        (0 : ℕ → Fin 2 → (ℕ → Bool) → ℝ) (t + 1) i ω | rademacherFiltration t]
        =ᵐ[rademacherMeasure] 0) ∧
      (∃ C : ℝ, ∀ t : ℕ, rademacherMeasure[fun ω ↦ ∑ i : Fin 2, ((id (s (t + 1) i ω) - (1 : ℝ)) +
        (0 : ℕ → Fin 2 → (ℕ → Bool) → ℝ) (t + 1) i ω) ^ 2 | rademacherFiltration t]
        ≤ᵐ[rademacherMeasure] fun _ ↦ C) ∧
      (∀ᵐ ω ∂rademacherMeasure, Tendsto
        (fun t ↦ repairedDynamicOnlineSignal (fun r ↦ modifiedMHMatrix (G r)) id
          (fun k i ↦ s k i ω) 0 ν₀ t) atTop (𝓝 (fun _ ↦ (1 : ℝ)))) ∧
      (∀ᵐ ω ∂rademacherMeasure, Tendsto
        (fun t ↦ repairedDynamicOnlineNetwork (fun r ↦ modifiedMHMatrix (G r)) id
          (fun k i ↦ s k i ω) 0 ν₀ t) atTop (𝓝 (fun _ ↦ (1 : ℝ)))) := by
  have _ : IsProbabilityMeasure rademacherStepMeasure := ⟨by
    simp only [rademacherStepMeasure_def, one_div, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  have _ : IsProbabilityMeasure rademacherMeasure := rademacherMeasure_def ▸ inferInstance
  let G : ℕ → SimpleGraph (Fin 2) := fun _ ↦ ⊤
  let s : ℕ → Fin 2 → (ℕ → Bool) → ℝ := fun t _ ω ↦
    match t with | 0 => 0 | k + 1 => if ω k then 2 else 0
  let d : ℕ → Fin 2 → (ℕ → Bool) → ℝ := 0; let ν₀ : Fin 2 → ℝ := ![2, -2]
  let ψ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hB : GraphSequenceBConnected G 1 :=
    graphSequenceBConnected_one_iff.mpr fun _ ↦ topFinTwo_connected
  have hη_eq : ∀ t : ℕ, ∀ i : Fin 2,
      (fun ω : ℕ → Bool ↦ (id (s (t + 1) i ω) - (1 : ℝ)) + d (t + 1) i ω) =
        fun ω ↦ ψ (ω t) := fun t _ ↦ by
    ext ω; cases h : ω t <;> simp [s, d, ψ, h]; norm_num
  have hη_adapt : ∀ t : ℕ, ∀ i : Fin 2, StronglyMeasurable[rademacherFiltration (t + 1)]
      (fun ω ↦ (id (s (t + 1) i ω) - (1 : ℝ)) + d (t + 1) i ω) := fun t i ↦ by
    rw [hη_eq t i, rademacherFiltration_apply]
    exact (((Measurable.of_discrete (f := ψ)).comp
      (measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)))).comp
      (comap_measurable (fun (ω : ℕ → Bool) (k : Fin (t + 1)) ↦ ω k))).stronglyMeasurable
  have hη_L2 : ∀ t : ℕ, ∀ i : Fin 2,
      MemLp (fun ω ↦ (id (s (t + 1) i ω) - (1 : ℝ)) + d (t + 1) i ω) 2 rademacherMeasure :=
    fun t i ↦ MemLp.of_bound
      (((hη_adapt t i).mono (rademacherFiltration.le (t + 1))).aestronglyMeasurable) 1
      (ae_of_all rademacherMeasure fun ω ↦ by rw [congrFun (hη_eq t i) ω]; cases ω t <;> simp [ψ])
  have hη_zero : ∀ t : ℕ, ∀ i : Fin 2,
      rademacherMeasure[fun ω ↦ (id (s (t + 1) i ω) - (1 : ℝ)) + d (t + 1) i ω |
        rademacherFiltration t] =ᵐ[rademacherMeasure] 0 := fun t i ↦ by
    rw [hη_eq t i]
    have hind : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) rademacherMeasure :=
      rademacherMeasure_def ▸ iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
    have hφ₁ : Measurable (fun u : ({t} : Finset ℕ) → Bool ↦
        ψ (u ⟨t, Finset.mem_singleton_self t⟩)) := (Measurable.of_discrete (f := ψ)).comp
      (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
    have hφ₂ : Measurable (fun (u : Finset.range t → Bool) (k : Fin t) ↦
        u ⟨k.1, Finset.mem_range.mpr k.2⟩) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hind_fn : IndepFun (fun ω : ℕ → Bool ↦ ψ (ω t))
        (fun ω (k : Fin t) ↦ ω k) rademacherMeasure := by
      simpa [Function.comp_def] using (hind.indepFun_finset {t} (Finset.range t)
        (by simp) (fun _ ↦ measurable_pi_apply _)).comp hφ₁ hφ₂
    have hle1 : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ψ (ω t)) inferInstance ≤
        (inferInstance : MeasurableSpace (ℕ → Bool)) :=
      ((Measurable.of_discrete (f := ψ)).comp (measurable_pi_apply t)).comap_le
    have hce := condExp_indep_eq hle1 (rademacherFiltration.le t)
      (comap_measurable _).stronglyMeasurable ((IndepFun_iff_Indep _ _ _).mp hind_fn)
      (μ := rademacherMeasure)
    have hint0 : ∫ ω : ℕ → Bool, ψ (ω t) ∂rademacherMeasure = 0 := by
      have hmap : rademacherMeasure.map (fun ω ↦ ω t) = rademacherStepMeasure :=
        rademacherMeasure_def ▸ Measure.infinitePi_map_eval _ t
      rw [show (∫ ω, ψ (ω t) ∂rademacherMeasure) = ∫ b : Bool, ψ b ∂rademacherStepMeasure from by
        rw [← hmap, integral_map (measurable_pi_apply t).aemeasurable
          (Measurable.of_discrete (f := ψ)).aestronglyMeasurable],
        rademacherStepMeasure_def, integral_smul_measure,
        integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
        integral_dirac]; simp [ψ]
    filter_upwards [hce] with ω hω; simpa [hint0] using hω
  have hη_var : ∃ C : ℝ, ∀ t : ℕ,
      rademacherMeasure[fun ω ↦ ∑ i : Fin 2, ((id (s (t + 1) i ω) - (1 : ℝ)) +
        d (t + 1) i ω) ^ 2 | rademacherFiltration t] ≤ᵐ[rademacherMeasure] fun _ ↦ C :=
    ⟨2, fun t ↦ by
      rw [show (fun ω : ℕ → Bool ↦ ∑ i : Fin 2,
          ((id (s (t + 1) i ω) - (1 : ℝ)) + d (t + 1) i ω) ^ 2) = fun _ ↦ (2 : ℝ) from by
        ext ω; simp only [Fin.sum_univ_two, congrFun (hη_eq t 0) ω, congrFun (hη_eq t 1) ω]
        cases ω t <;> norm_num [ψ], condExp_const (rademacherFiltration.le t) (2 : ℝ)]⟩
  exact ⟨hB, hη_adapt, hη_L2, hη_zero, hη_var,
    repairedDynamicOnline_ae_tendsto rademacherFiltration rademacherMeasure G hB id s d ν₀ 1
      hη_adapt hη_L2 hη_zero hη_var,
    repairedDynamicOnlineNetwork_ae_tendsto rademacherFiltration rademacherMeasure G hB id s d
      ν₀ 1 hη_adapt hη_L2 hη_zero hη_var⟩

end Papers.arxiv_2306_15865
