module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00599.WFDuality
public import Papers.arxiv_2310_00599.GeneralFiltering

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# Kingman Coalescent Entrance Law and Wright–Fisher Transition Density

Kingman's coalescent block-counting entrance law from $\infty$, the Wright–Fisher transition
density expansion, and reversibility with respect to the Dirichlet prior (Assumption 1) from
Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate
filtering via discrete dual processes* (`arXiv:2310.00599`, Section 5). Semigroup duality
(Proposition 5.1) and finite-slice Dirichlet propagation / $L^1$ ergodicity are split into
`WFSliceMoments` and `WFSemigroupDuality`. All results in this module are proved under standard
Lean axioms.

## Main declarations

* `kingmanTypedDeathRate`, `kingmanBlockDeathRate`, `sum_kingmanTypedDeathRate_eq`: typed and
  block-counting death rates of Kingman's coalescent with mutation.
* `kingmanTruncRate`, `kingmanTruncProb`, `kingmanTruncCDF`: finite pure-death truncations on
  `Fin (N + 1)` via `ProbabilityTheory.jumpSemigroup`, satisfying consistency across $N$,
  stochastic monotonicity, and uniform all-order entrance tail bounds.
* `kingmanEntranceCDF`, `kingmanEntranceProb`: entrance law $d_m(t)$ from $\infty$, proved to be a
  probability distribution on $\mathbb{N}$ solving the forward Kolmogorov pure-death ODE with
  entrance boundary $\lim_{t \to 0^+} d_m(t) = 0$ and absorption $\lim_{t \to \infty} d_0(t) = 1$.
* `wfSliceKernel`, `wfTransitionDensity`, `wf_isReversibleSignalDensity`: multinomial-Dirichlet
  slice kernels, Wright–Fisher transition density $p_t(x, x')$, and verification of Assumption 1
  (`IsReversibleSignalDensity`).

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 5, L819–832):
  - `\eqref{WF transition}` (L821–824) and `\eqref{kingman's rate}` (L828–831):
    `kingmanTypedDeathRate`, `kingmanBlockDeathRate`, `sum_kingmanTypedDeathRate_eq`,
    `kingmanTruncRate`, `kingmanTruncProb`, `kingmanTruncCDF`, `kingmanEntranceCDF`,
    `kingmanEntranceProb`, `wfSliceKernel`, `wfTransitionDensity`, `wf_isReversibleSignalDensity`.
  - Proposition `\ref{prop: WF duality}` (L843–888), `\eqref{WF propagation}` (L893), and
    $t \to \infty$ ergodic convergence (L902–905) continue in `WFSliceMoments` and
    `WFSemigroupDuality`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_00599

/-! ### Kingman coalescent death rates and entrance law from infinity -/

section KingmanEntranceLaw

/-- Typed death rate $q_{\mathbf{m}, \mathbf{m} - e_i} = m_i (\theta + |\mathbf{m}| - 1) / 2$ of
Kingman's coalescent with mutation. -/
def kingmanTypedDeathRate {K : ℕ} (θ : ℝ) (m : MultiIndex K) (i : Fin K) : ℝ :=
  (m i : ℝ) * (θ + multiIndexTotal m - 1) / 2
/-- Definitional equality for `kingmanTypedDeathRate`. -/
lemma kingmanTypedDeathRate_def {K : ℕ} (θ : ℝ) (m : MultiIndex K) :
    kingmanTypedDeathRate θ m = fun i ↦ (m i : ℝ) * (θ + multiIndexTotal m - 1) / 2 := by rfl
/-- Pointwise evaluation of `kingmanTypedDeathRate`. -/
@[simp, grind =] lemma kingmanTypedDeathRate_apply {K : ℕ} (θ : ℝ) (m : MultiIndex K)
    (i : Fin K) :
    kingmanTypedDeathRate θ m i = (m i : ℝ) * (θ + multiIndexTotal m - 1) / 2 := by rfl

/-- Total block-counting death rate $\mu_m = m (\theta + m - 1) / 2$ of Kingman's coalescent with
mutation parameter $\theta$. -/
def kingmanBlockDeathRate (θ : ℝ) (m : ℕ) : ℝ := (m : ℝ) * (θ + m - 1) / 2
/-- Definitional equality for `kingmanBlockDeathRate`. -/
lemma kingmanBlockDeathRate_def (θ : ℝ) :
    kingmanBlockDeathRate θ = fun m : ℕ ↦ (m : ℝ) * (θ + m - 1) / 2 := by rfl
/-- Pointwise evaluation of `kingmanBlockDeathRate`. -/
@[simp, grind =] lemma kingmanBlockDeathRate_apply (θ : ℝ) (m : ℕ) :
    kingmanBlockDeathRate θ m = (m : ℝ) * (θ + m - 1) / 2 := by rfl

/-- Summing `kingmanTypedDeathRate` over all $K$ types recovers `kingmanBlockDeathRate` at total
multiplicity $|\mathbf{m}|$. -/
theorem sum_kingmanTypedDeathRate_eq {K : ℕ} (θ : ℝ) (m : MultiIndex K) :
    ∑ i : Fin K, kingmanTypedDeathRate θ m i = kingmanBlockDeathRate θ (multiIndexTotal m) := by
  simp_rw [kingmanTypedDeathRate_apply, kingmanBlockDeathRate_apply, div_eq_mul_inv,
    ← Finset.sum_mul, multiIndexTotal_apply, Nat.cast_sum]

/-- At zero blocks, `kingmanBlockDeathRate` vanishes. -/
lemma kingmanBlockDeathRate_zero (θ : ℝ) : kingmanBlockDeathRate θ 0 = 0 := by simp

/-- Nonnegativity of `kingmanBlockDeathRate` for $\theta \ge 0$. -/
lemma kingmanBlockDeathRate_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (m : ℕ) :
    0 ≤ kingmanBlockDeathRate θ m := by
  rcases m with _ | m; · simp
  rw [kingmanBlockDeathRate_apply]; push_cast
  exact div_nonneg (mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    (by norm_num)

/-- Strict positivity of `kingmanBlockDeathRate` for $\theta > 0$ and $m \ge 1$. -/
lemma kingmanBlockDeathRate_pos {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m) :
    0 < kingmanBlockDeathRate θ m := by
  rw [kingmanBlockDeathRate_apply]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

private lemma sum_Icc_inv_kingmanBlockDeathRate_le {θ : ℝ} (hθ : 0 < θ) {M : ℕ} (hM : 1 ≤ M)
    (u : ℕ) : (∑ j ∈ Finset.Icc (M + 1) u, (1 / kingmanBlockDeathRate θ j)) ≤ 2 / (M : ℝ) := by
  have hmain : (∑ j ∈ Finset.Icc (M + 1) u, (1 / kingmanBlockDeathRate θ j)) ≤
      2 / (M : ℝ) - 2 / ((max M u : ℕ) : ℝ) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rcases le_or_gt (u + 1) M with huM | huM
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, max_eq_left huM, sub_self]
      · have hMu : M ≤ u := by omega
        have hins : Finset.Icc (M + 1) (u + 1) = insert (u + 1) (Finset.Icc (M + 1) u) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hstep : 1 / kingmanBlockDeathRate θ (u + 1) ≤
            2 / (u : ℝ) - 2 / ((u + 1 : ℕ) : ℝ) := by
          have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hM.trans hMu
          have hq : 0 < ((u + 1 : ℕ) : ℝ) * (u : ℝ) / 2 := by positivity
          refine (one_div_le_one_div_of_le hq ?_).trans ?_
          · rw [kingmanBlockDeathRate_apply]; push_cast; nlinarith
          · rw [div_sub_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ hq (by positivity)]
            push_cast; nlinarith
        rw [hins, Finset.sum_insert (by simp), max_eq_right (Nat.le_succ_of_le hMu)]
        rw [max_eq_right hMu] at ih; linarith
  exact hmain.trans (sub_le_self _ (by positivity))

private lemma sum_Icc_one_inv_kingmanBlockDeathRate_le {θ : ℝ} (hθ : 0 < θ) (u : ℕ) :
    (∑ j ∈ Finset.Icc 1 u, (1 / kingmanBlockDeathRate θ j)) ≤ 2 / θ + 2 := by
  rcases u with _ | u
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hins : Finset.Icc 1 (u + 1) = insert 1 (Finset.Icc 2 (u + 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have h1 : 1 / kingmanBlockDeathRate θ 1 = 2 / θ := by
      rw [kingmanBlockDeathRate_apply, Nat.cast_one, add_sub_cancel_right, one_mul, one_div_div]
    have h2 := sum_Icc_inv_kingmanBlockDeathRate_le hθ (M := 1) le_rfl (u + 1)
    rw [Nat.cast_one, div_one] at h2; linarith

/-- Finite pure-death truncation of Kingman's block-counting rate kernel on `Fin (N + 1)`. -/
def kingmanTruncRate (θ : ℝ) (N : ℕ) (a b : Fin (N + 1)) : ℝ :=
  if 1 ≤ a.1 ∧ b.1 = a.1 - 1 then kingmanBlockDeathRate θ a.1 else 0
/-- Definitional equality for `kingmanTruncRate`. -/
lemma kingmanTruncRate_def (θ : ℝ) (N : ℕ) : kingmanTruncRate θ N = fun a b : Fin (N + 1) ↦
    if 1 ≤ a.1 ∧ b.1 = a.1 - 1 then kingmanBlockDeathRate θ a.1 else 0 := by rfl
/-- Pointwise evaluation of `kingmanTruncRate`. -/
@[simp, grind =] lemma kingmanTruncRate_apply (θ : ℝ) (N : ℕ) (a b : Fin (N + 1)) :
    kingmanTruncRate θ N a b =
      if 1 ≤ a.1 ∧ b.1 = a.1 - 1 then kingmanBlockDeathRate θ a.1 else 0 := by rfl

/-- Nonnegativity of off-diagonal jump rates of `kingmanTruncRate` for $\theta \ge 0$. -/
lemma hasNonnegOffDiag_kingmanTruncRate {θ : ℝ} (hθ : 0 ≤ θ) (N : ℕ) :
    ProbabilityTheory.HasNonnegOffDiag (kingmanTruncRate θ N) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg fun a _ ↦ by
    rw [kingmanTruncRate_apply]; split_ifs
    · exact kingmanBlockDeathRate_nonneg hθ a.1
    · exact le_rfl

/-- Exact pure-death generator action of `kingmanTruncRate` on any observable lifted from
$\mathbb{N}$. -/
lemma jumpGenerator_kingmanTruncRate_nat (θ : ℝ) (N : ℕ) (G : ℕ → ℝ) (a : Fin (N + 1)) :
    ProbabilityTheory.jumpGenerator (kingmanTruncRate θ N) (fun u ↦ G u.1) a =
      kingmanBlockDeathRate θ a.1 * (G (a.1 - 1) - G a.1) := by
  rw [ProbabilityTheory.jumpGenerator_apply]
  rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
  · simp [ha0]
  · rw [Finset.sum_eq_single (⟨a.1 - 1, by omega⟩ : Fin (N + 1))]
    · simp [Nat.succ_le_of_lt hapos]
    · intro b _ hb; simp [show b.1 ≠ a.1 - 1 from fun h ↦ hb (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Transition probability from $N$ to $m$ at time $t$ for the finite pure-death truncation on
`Fin (N + 1)`. -/
def kingmanTruncProb (θ t : ℝ) (N m : ℕ) : ℝ :=
  ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
    (fun u : Fin (N + 1) ↦ if u.1 = m then 1 else 0) ⟨N, Nat.lt_succ_self N⟩
/-- Definitional equality for `kingmanTruncProb`. -/
lemma kingmanTruncProb_def (θ t : ℝ) (N m : ℕ) :
    kingmanTruncProb θ t N m = ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
      (fun u : Fin (N + 1) ↦ if u.1 = m then 1 else 0) ⟨N, Nat.lt_succ_self N⟩ := by rfl
/-- Pointwise evaluation of `kingmanTruncProb`. -/
@[simp, grind =] lemma kingmanTruncProb_apply (θ t : ℝ) (N m : ℕ) :
    kingmanTruncProb θ t N m = ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
      (fun u : Fin (N + 1) ↦ if u.1 = m then 1 else 0) ⟨N, Nat.lt_succ_self N⟩ := by rfl

/-- Cumulative distribution $\mathbb{P}_N(D^{(N)}_t \le m)$ of the finite pure-death truncation on
`Fin (N + 1)`. -/
def kingmanTruncCDF (θ t : ℝ) (N m : ℕ) : ℝ :=
  ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
    (fun u : Fin (N + 1) ↦ if u.1 ≤ m then 1 else 0) ⟨N, Nat.lt_succ_self N⟩
/-- Definitional equality for `kingmanTruncCDF`. -/
lemma kingmanTruncCDF_def (θ t : ℝ) (N m : ℕ) :
    kingmanTruncCDF θ t N m = ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
      (fun u : Fin (N + 1) ↦ if u.1 ≤ m then 1 else 0) ⟨N, Nat.lt_succ_self N⟩ := by rfl
/-- Pointwise evaluation of `kingmanTruncCDF`. -/
@[simp, grind =] lemma kingmanTruncCDF_apply (θ t : ℝ) (N m : ℕ) :
    kingmanTruncCDF θ t N m = ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
      (fun u : Fin (N + 1) ↦ if u.1 ≤ m then 1 else 0) ⟨N, Nat.lt_succ_self N⟩ := by rfl

private lemma jumpSemigroup_kingmanTruncRate_congr_le {θ : ℝ} {N : ℕ} (t : ℝ)
    {h₁ h₂ : Fin (N + 2) → ℝ} (h_eq : ∀ v : Fin (N + 2), v.1 ≤ N → h₁ v = h₂ v)
    (v : Fin (N + 2)) (hv : v.1 ≤ N) :
    ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ (N + 1)) t h₁ v =
      ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ (N + 1)) t h₂ v := by
  have hgen : ∀ {f₁ f₂ : Fin (N + 2) → ℝ},
      (∀ w : Fin (N + 2), w.1 ≤ N → f₁ w = f₂ w) → ∀ w : Fin (N + 2), w.1 ≤ N →
      ProbabilityTheory.jumpGenerator (kingmanTruncRate θ (N + 1)) f₁ w =
        ProbabilityTheory.jumpGenerator (kingmanTruncRate θ (N + 1)) f₂ w := fun hf w hw ↦
    Finset.sum_congr rfl fun u _ ↦ by
      rw [kingmanTruncRate_apply]; split_ifs with hu <;> [rw [hf u (by omega), hf w hw]; simp]
  have hpow : ∀ (r : ℕ) (w : Fin (N + 2)), w.1 ≤ N →
      (ProbabilityTheory.unifStepCLM (kingmanTruncRate θ (N + 1)) ^ r) h₁ w =
        (ProbabilityTheory.unifStepCLM (kingmanTruncRate θ (N + 1)) ^ r) h₂ w := fun r ↦ by
    induction r with
    | zero => exact h_eq
    | succ r ih => intro w hw; rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        ProbabilityTheory.unifStepCLM_apply, ProbabilityTheory.unifStepCLM_apply, ih w hw,
        hgen ih w hw]
  rw [ProbabilityTheory.jumpSemigroup_eq_tsum_unif, ProbabilityTheory.jumpSemigroup_eq_tsum_unif]
  exact tsum_congr fun r ↦ by rw [hpow r v hv]

/-- Consistency of pure-death truncations: starting from any state $k \le N$, the `Fin (N + 2)`
and `Fin (N + 1)` pure-death semigroups agree identically at all times $t$. -/
theorem jumpSemigroup_kingmanTruncRate_succ_eq (θ t : ℝ) (N : ℕ) (G : ℕ → ℝ) {k : ℕ}
    (hk : k ≤ N) :
    ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ (N + 1)) t
        (fun u : Fin (N + 2) ↦ G u.1) ⟨k, by omega⟩ =
      ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
        (fun u : Fin (N + 1) ↦ G u.1) ⟨k, Nat.lt_succ_of_le hk⟩ := by
  let extCLM : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 2) → ℝ) := ContinuousLinearMap.pi fun u ↦
    if hu : u.1 ≤ N then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨u.1, by omega⟩
    else 0
  have hext : ∀ (f : Fin (N + 1) → ℝ) {u : Fin (N + 2)} (hu : u.1 ≤ N),
      extCLM f u = f ⟨u.1, by omega⟩ := fun f u hu ↦ by simp [extCLM, hu]
  let k₂ : Fin (N + 2) := ⟨k, by omega⟩; let g₁ : Fin (N + 1) → ℝ := fun u ↦ G u.1
  let φ : ℝ → ℝ := fun s ↦ ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ (N + 1)) s
    (extCLM (ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) (t - s) g₁)) k₂
  have hgen_eq : ∀ (h : Fin (N + 1) → ℝ) (v : Fin (N + 2)) (hv : v.1 ≤ N),
      ProbabilityTheory.jumpGenerator (kingmanTruncRate θ (N + 1)) (extCLM h) v =
        extCLM (ProbabilityTheory.jumpGenerator (kingmanTruncRate θ N) h) v := fun h v hv ↦ by
    rw [hext _ hv, ProbabilityTheory.jumpGenerator_apply, ProbabilityTheory.jumpGenerator_apply]
    rcases Nat.eq_zero_or_pos v.1 with hv0 | hvpos
    · simp [hv0]
    · rw [Finset.sum_eq_single (⟨v.1 - 1, by omega⟩ : Fin (N + 2)),
        Finset.sum_eq_single (⟨v.1 - 1, by omega⟩ : Fin (N + 1))]
      · rw [hext h (by change v.1 - 1 ≤ N; omega), hext h hv]; simp [Nat.succ_le_of_lt hvpos]
      · intro b _ hb; simp [show b.1 ≠ v.1 - 1 from fun h' ↦ hb (Fin.ext h')]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb; simp [show b.1 ≠ v.1 - 1 from fun h' ↦ hb (Fin.ext h')]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hderiv : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hc := ProbabilityTheory.hasDerivAt_jumpSemigroup_clm (kingmanTruncRate θ (N + 1)) s
    rw [ProbabilityTheory.jumpGeneratorCLM_comp_jumpSemigroup] at hc
    have hu0 := HasDerivAt.scomp s
      (ProbabilityTheory.hasDerivAt_jumpSemigroup_apply (kingmanTruncRate θ N) g₁ (t - s))
      (by simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s))
    refine (HasFDerivAt.comp_hasDerivAt s (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (N + 2) ↦ ℝ) k₂).hasFDerivAt
      (hc.clm_apply (HasFDerivAt.comp_hasDerivAt s extCLM.hasFDerivAt hu0))).congr_deriv ?_
    simp only [ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      ProbabilityTheory.jumpGeneratorCLM_apply, Function.comp_apply, neg_one_smul, map_neg,
      Pi.add_apply, Pi.neg_apply, add_neg_eq_zero]
    exact jumpSemigroup_kingmanTruncRate_congr_le s
      (hgen_eq (ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) (t - s) g₁)) k₂ hk
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hφt : φ t = ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ (N + 1)) t
      (fun u : Fin (N + 2) ↦ G u.1) k₂ := by
    simp only [φ, sub_self, ProbabilityTheory.jumpSemigroup_zero_apply]
    exact jumpSemigroup_kingmanTruncRate_congr_le t (fun v hv ↦ hext g₁ hv) k₂ hk
  have hφ0 : φ 0 = ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t g₁
      ⟨k, Nat.lt_succ_of_le hk⟩ := by
    simp only [φ, sub_zero, ProbabilityTheory.jumpSemigroup_zero_apply]; exact hext _ hk
  exact hφt.symm.trans (hconst.trans hφ0)

/-- Stochastic monotonicity: for $\theta \ge 0$ and $t \ge 0$, `kingmanTruncRate` preserves
antitone observables on `Fin (N + 1)`. -/
theorem antitone_jumpSemigroup_kingmanTruncRate {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t)
    (N : ℕ) {f : Fin (N + 1) → ℝ} (hf : Antitone f) :
    Antitone (ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t f) := by
  let q := kingmanTruncRate θ N
  have hstep : ∀ g : Fin (N + 1) → ℝ, Antitone g →
      Antitone (ProbabilityTheory.unifStepCLM q g) := fun g hg ↦
    Fin.antitone_iff_succ_le.mpr fun i ↦ by
      let a₁ : Fin (N + 1) := i.succ; let a₀ : Fin (N + 1) := i.castSucc
      have hlam_pos := ProbabilityTheory.unifClockRate_pos q
      have hμ_nn := kingmanBlockDeathRate_nonneg hθ (i.1 + 1)
      have hμ_le : kingmanBlockDeathRate θ (i.1 + 1) ≤ ProbabilityTheory.unifClockRate q := by
        rw [ProbabilityTheory.unifClockRate_def]
        have hterm : |q a₁ a₀| ≤ ∑ x, ∑ y, |q x y| :=
          (Finset.single_le_sum (fun y _ ↦ abs_nonneg (q a₁ y)) (Finset.mem_univ a₀)).trans
            (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ abs_nonneg (q x y))
              (Finset.mem_univ a₁))
        have hq_eq : |q a₁ a₀| = kingmanBlockDeathRate θ (i.1 + 1) := by
          dsimp only [q, a₁, a₀]
          rw [kingmanTruncRate_apply, ite_eq_left_iff.mpr fun h ↦ by simp at h]
          exact abs_of_nonneg hμ_nn
        linarith
      have hgen₁ : ProbabilityTheory.jumpGenerator q g a₁ =
          kingmanBlockDeathRate θ (i.1 + 1) * (g a₀ - g a₁) := by
        rw [ProbabilityTheory.jumpGenerator_apply, Finset.sum_eq_single a₀]
        · simp [q, a₁, a₀]
        · intro b _ hb; simp [q, a₁, show b.1 ≠ i.1 from fun h ↦ hb (Fin.ext h)]
        · intro hm; exact absurd (Finset.mem_univ a₀) hm
      have hle1 : ProbabilityTheory.unifStepCLM q g a₁ ≤ g a₀ := by
        rw [ProbabilityTheory.unifStepCLM_apply, hgen₁, ← mul_assoc]
        have hp_le : (ProbabilityTheory.unifClockRate q)⁻¹ *
            kingmanBlockDeathRate θ (i.1 + 1) ≤ 1 := (inv_mul_le_iff₀ hlam_pos).mpr (by linarith)
        have hp_nn := mul_nonneg (inv_nonneg.mpr hlam_pos.le) hμ_nn
        have hdiff : 0 ≤ g a₀ - g a₁ := sub_nonneg.mpr (hg i.castSucc_le_succ)
        nlinarith
      have hgen₀_nn : 0 ≤ ProbabilityTheory.jumpGenerator q g a₀ :=
        Finset.sum_nonneg fun b _ ↦ by
          dsimp only [q]; rw [kingmanTruncRate_apply]; split_ifs with hb
          · exact mul_nonneg (kingmanBlockDeathRate_nonneg hθ a₀.1)
              (sub_nonneg.mpr (hg (Fin.le_iff_val_le_val.mpr (hb.2 ▸ Nat.sub_le a₀.1 1))))
          · simp
      exact hle1.trans (by
        rw [ProbabilityTheory.unifStepCLM_apply]
        exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hlam_pos.le) hgen₀_nn))
  have hpow : ∀ r : ℕ, Antitone ((ProbabilityTheory.unifStepCLM q ^ r) f) := fun r ↦ by
    induction r with
    | zero => exact hf
    | succ r ih => rw [pow_succ', mul_apply_eq_comp]; exact hstep _ ih
  intro a b hab
  rw [ProbabilityTheory.jumpSemigroup_eq_tsum_unif, ProbabilityTheory.jumpSemigroup_eq_tsum_unif]
  exact (ProbabilityTheory.summable_jumpSemigroup_unif q t f b).tsum_le_tsum
    (fun r ↦ mul_le_mul_of_nonneg_left (hpow r hab) (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (mul_nonneg (ProbabilityTheory.unifClockRate_pos q).le ht) r)
        (Nat.cast_nonneg _))))
    (ProbabilityTheory.summable_jumpSemigroup_unif q t f a)

/-- `kingmanTruncCDF θ t N m` is antitone in the truncation level $N$ for $\theta \ge 0$ and
$t \ge 0$. -/
theorem antitone_kingmanTruncCDF {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Antitone (fun N ↦ kingmanTruncCDF θ t N m) :=
  antitone_nat_of_succ_le fun N ↦ by
    have hanti : Antitone (fun u : Fin (N + 2) ↦ if u.1 ≤ m then (1 : ℝ) else 0) :=
      fun a b hab ↦ by
        dsimp only; split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (le_trans (Fin.le_iff_val_le_val.mp hab) h1) h2
        · norm_num
        · exact le_rfl
    have hle := antitone_jumpSemigroup_kingmanTruncRate hθ ht (N + 1) hanti
      (a := ⟨N, by omega⟩) (b := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩) (Nat.le_succ N)
    rwa [kingmanTruncCDF_apply, kingmanTruncCDF_apply,
      ← jumpSemigroup_kingmanTruncRate_succ_eq θ t N (fun k ↦ if k ≤ m then 1 else 0) le_rfl]

private lemma kingmanTrunc_bounds_aux {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    (P : Fin (N + 1) → Prop) [DecidablePred P] :
    0 ≤ ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
      (fun u ↦ if P u then (1 : ℝ) else 0) ⟨N, Nat.lt_succ_self N⟩ ∧
    ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t
      (fun u ↦ if P u then (1 : ℝ) else 0) ⟨N, Nat.lt_succ_self N⟩ ≤ 1 := by
  refine ⟨ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_kingmanTruncRate hθ N) ht
    (fun _ ↦ by split_ifs <;> norm_num) _, ?_⟩
  simpa [ProbabilityTheory.jumpSemigroup_const] using ProbabilityTheory.jumpSemigroup_mono
    (hasNonnegOffDiag_kingmanTruncRate hθ N) ht (g := fun _ : Fin (N + 1) ↦ (1 : ℝ))
    (fun _ ↦ by split_ifs <;> norm_num) ⟨N, Nat.lt_succ_self N⟩

private lemma kingmanTruncProb_bounds {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) (N m : ℕ) :
    0 ≤ kingmanTruncProb θ t N m ∧ kingmanTruncProb θ t N m ≤ 1 :=
  kingmanTrunc_bounds_aux hθ ht N (fun u ↦ u.1 = m)

private lemma kingmanTruncCDF_bounds {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) (N m : ℕ) :
    0 ≤ kingmanTruncCDF θ t N m ∧ kingmanTruncCDF θ t N m ≤ 1 :=
  kingmanTrunc_bounds_aux hθ ht N (fun u ↦ u.1 ≤ m)

private lemma kingmanTruncCDF_succ_sub (θ t : ℝ) (N m : ℕ) :
    kingmanTruncCDF θ t N (m + 1) - kingmanTruncCDF θ t N m =
      kingmanTruncProb θ t N (m + 1) := by
  rw [kingmanTruncCDF_apply, kingmanTruncCDF_apply, kingmanTruncProb_apply, ← Pi.sub_apply,
    ← map_sub]
  refine congrArg (fun f ↦ ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) t f
    ⟨N, Nat.lt_succ_self N⟩) ?_
  ext u; simp only [Pi.sub_apply]; split_ifs <;> try omega
  · ring
  · ring
  · ring

/-- Time derivative of `kingmanTruncCDF`: $\frac{\mathrm{d}}{\mathrm{d}t} F_N(t, m) =
\mu_{m+1} p_N(t, m + 1)$. -/
theorem hasDerivAt_kingmanTruncCDF (θ : ℝ) (N m : ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ kingmanTruncCDF θ t N m)
      (kingmanBlockDeathRate θ (m + 1) * kingmanTruncProb θ t₀ N (m + 1)) t₀ := by
  have hd := ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (kingmanTruncRate θ N)
    (fun u : Fin (N + 1) ↦ if u.1 ≤ m then (1 : ℝ) else 0) ⟨N, Nat.lt_succ_self N⟩ t₀
  have hgen : ProbabilityTheory.jumpGenerator (kingmanTruncRate θ N)
      (fun u : Fin (N + 1) ↦ if u.1 ≤ m then (1 : ℝ) else 0) =
      kingmanBlockDeathRate θ (m + 1) •
        (fun u : Fin (N + 1) ↦ if u.1 = m + 1 then (1 : ℝ) else 0) := by
    ext a; rw [jumpGenerator_kingmanTruncRate_nat θ N (fun k ↦ if k ≤ m then (1 : ℝ) else 0),
      Pi.smul_apply, smul_eq_mul]
    split_ifs <;> try omega
    · simp
    · rw [show a.1 = m + 1 by omega]; ring
    · simp
  rwa [hgen, ContinuousLinearMap.map_smul, Pi.smul_apply, smul_eq_mul] at hd

/-- Forward Kolmogorov ODE for `kingmanTruncProb` at every level $m \in \mathbb{N}$. -/
theorem hasDerivAt_kingmanTruncProb (θ : ℝ) (N m : ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ kingmanTruncProb θ t N m)
      (-kingmanBlockDeathRate θ m * kingmanTruncProb θ t₀ N m +
        kingmanBlockDeathRate θ (m + 1) * kingmanTruncProb θ t₀ N (m + 1)) t₀ := by
  rcases m with _ | m
  · rw [show (fun t ↦ kingmanTruncProb θ t N 0) = fun t ↦ kingmanTruncCDF θ t N 0 from
      funext fun t ↦ by simp [kingmanTruncCDF_apply, kingmanTruncProb_apply],
      kingmanBlockDeathRate_zero, neg_zero, zero_mul, zero_add]
    exact hasDerivAt_kingmanTruncCDF θ N 0 t₀
  · rw [show (fun t ↦ kingmanTruncProb θ t N (m + 1)) =
      fun t ↦ kingmanTruncCDF θ t N (m + 1) - kingmanTruncCDF θ t N m from
      funext fun t ↦ (kingmanTruncCDF_succ_sub θ t N m).symm]
    exact ((hasDerivAt_kingmanTruncCDF θ N (m + 1) t₀).fun_sub
      (hasDerivAt_kingmanTruncCDF θ N m t₀)).congr_deriv (by ring)

private def kingmanIterWeight (θ : ℝ) (M : ℕ) : ℕ → ℕ → ℝ
  | 0, u => if M < u then 1 else 0
  | r + 1, u => ∑ j ∈ Finset.Icc (M + 1) u, kingmanIterWeight θ M r j / kingmanBlockDeathRate θ j

private lemma kingmanIterWeight_nonneg {θ : ℝ} (hθ : 0 < θ) (M r u : ℕ) :
    0 ≤ kingmanIterWeight θ M r u := by
  induction r generalizing u with
  | zero => simp only [kingmanIterWeight]; split_ifs <;> norm_num
  | succ r ih =>
    exact Finset.sum_nonneg fun j hj ↦ div_nonneg (ih j)
      (kingmanBlockDeathRate_pos hθ (by have := (Finset.mem_Icc.mp hj).1; omega)).le

private lemma kingmanIterWeight_le_pow {θ : ℝ} (hθ : 0 < θ) {M : ℕ} (hM : 1 ≤ M) (r u : ℕ) :
    kingmanIterWeight θ M r u ≤ (2 / (M : ℝ)) ^ r := by
  induction r generalizing u with
  | zero => simp only [kingmanIterWeight, pow_zero]; split_ifs <;> norm_num
  | succ r ih =>
    simp only [kingmanIterWeight, pow_succ]
    refine (Finset.sum_le_sum (g := fun j ↦ (2 / (M : ℝ)) ^ r * (1 / kingmanBlockDeathRate θ j))
      fun j hj ↦ by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (ih j) (div_nonneg zero_le_one
          (kingmanBlockDeathRate_pos hθ (by have := (Finset.mem_Icc.mp hj).1; omega)).le)).trans
      ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_Icc_inv_kingmanBlockDeathRate_le hθ hM u) (by positivity)

private lemma pow_div_fac_mul_one_sub_kingmanTruncCDF_le {θ : ℝ} (hθ : 0 < θ) {t : ℝ}
    (ht : 0 ≤ t) (N M K : ℕ) :
    (t ^ K / (K.factorial : ℝ)) * (1 - kingmanTruncCDF θ t N M) ≤ kingmanIterWeight θ M K N := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rcases K with _ | K
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, kingmanIterWeight,
        kingmanTruncCDF_apply, ProbabilityTheory.jumpSemigroup_zero_apply]
      split_ifs <;> [omega; norm_num; norm_num; omega]
    · simp [zero_pow (Nat.succ_ne_zero K), kingmanIterWeight_nonneg hθ]
  · have hgenW : ∀ r : ℕ, ProbabilityTheory.jumpGenerator (kingmanTruncRate θ N)
        (fun u ↦ kingmanIterWeight θ M (r + 1) u.1) = -fun u ↦ kingmanIterWeight θ M r u.1 := by
      intro r; ext b; rw [jumpGenerator_kingmanTruncRate_nat, Pi.neg_apply]; set m := b.1
      by_cases ha : m ≤ M
      · have h0 : kingmanIterWeight θ M r m = 0 := by
          rcases r with _ | r <;> [simp [kingmanIterWeight, show ¬(M < m) by omega];
            simp [kingmanIterWeight, Finset.Icc_eq_empty (by omega : ¬(M + 1 ≤ m))]]
        simp [kingmanIterWeight, Finset.Icc_eq_empty (by omega : ¬(M + 1 ≤ m - 1)),
          Finset.Icc_eq_empty (by omega : ¬(M + 1 ≤ m)), h0]
      · have hins : Finset.Icc (M + 1) m = insert m (Finset.Icc (M + 1) (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hdiff : kingmanIterWeight θ M (r + 1) (m - 1) - kingmanIterWeight θ M (r + 1) m =
            -(kingmanIterWeight θ M r m / kingmanBlockDeathRate θ m) := by
          simp only [kingmanIterWeight]; rw [hins, Finset.sum_insert (by simp; omega)]; ring
        have hne := (kingmanBlockDeathRate_pos hθ (by omega : 1 ≤ m)).ne'
        rw [hdiff]; field_simp
    let a : ℕ → ℝ → ℝ := fun j s ↦ ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ N) s
      (fun u ↦ kingmanIterWeight θ M j u.1) ⟨N, Nat.lt_succ_self N⟩
    have ha0 : ∀ s : ℝ, a 0 s = 1 - kingmanTruncCDF θ s N M := fun s ↦ by
      have hfn : (fun u : Fin (N + 1) ↦ kingmanIterWeight θ M 0 u.1) =
          (fun _ ↦ (1 : ℝ)) - fun u ↦ if u.1 ≤ M then 1 else 0 := by
        ext u; simp only [kingmanIterWeight, Pi.sub_apply]
        split_ifs <;> [omega; norm_num; norm_num; omega]
      simp only [a, hfn, map_sub, ProbabilityTheory.jumpSemigroup_const, Pi.sub_apply,
        kingmanTruncCDF_apply]
    have ha_succ_d : ∀ (j : ℕ) (s : ℝ), HasDerivAt (a (j + 1)) (-a j s) s := fun j s ↦ by
      have hd := ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (kingmanTruncRate θ N)
        (fun u ↦ kingmanIterWeight θ M (j + 1) u.1) ⟨N, Nat.lt_succ_self N⟩ s
      rwa [hgenW j, map_neg, Pi.neg_apply] at hd
    have ha0_d : ∀ s : ℝ, HasDerivAt (a 0)
        (-(kingmanBlockDeathRate θ (M + 1) * kingmanTruncProb θ s N (M + 1))) s := fun s ↦ by
      rw [show a 0 = fun r ↦ 1 - kingmanTruncCDF θ r N M from funext ha0]
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_kingmanTruncCDF θ N M s)
    let Φ : ℕ → ℝ → ℝ := fun k s ↦
      ∑ r ∈ Finset.range (k + 1), (s ^ r / (r.factorial : ℝ)) * a (k - r) s
    have hpow_d : ∀ (r : ℕ) (s : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ (r + 1) / ((r + 1).factorial : ℝ))
          (s ^ r / (r.factorial : ℝ)) s := fun r s ↦ by
      refine (((hasDerivAt_id' s).pow (r + 1)).div_const (((r + 1).factorial : ℝ))).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      field_simp
    have hΦ_d : ∀ (s : ℝ), HasDerivAt (Φ K) ((s ^ K / (K.factorial : ℝ)) *
        (-(kingmanBlockDeathRate θ (M + 1) * kingmanTruncProb θ s N (M + 1)))) s := fun s ↦ by
      rcases K with _ | K'
      · simpa [Φ] using ha0_d s
      · let b : ℕ → ℝ := fun r ↦
          if r = 0 then 0 else (s ^ (r - 1) / ((r - 1).factorial : ℝ)) * a (K' + 1 - r) s
        have hterm_d : ∀ r ∈ Finset.range (K' + 1),
            HasDerivAt (fun x ↦ (x ^ r / (r.factorial : ℝ)) * a (K' + 1 - r) x)
              (b r - b (r + 1)) s := fun r hr ↦ by
          have hr_lt : r < K' + 1 := Finset.mem_range.mp hr
          rw [show K' + 1 - r = (K' - r) + 1 by omega]
          rcases r with _ | r
          · simpa [b] using ha_succ_d K' s
          · refine ((hpow_d r s).fun_mul (ha_succ_d (K' - (r + 1)) s)).congr_deriv ?_
            simp only [b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [show K' + 1 - (r + 1) = K' - r by omega,
              show K' + 1 - (r + 2) = K' - (r + 1) by omega,
              show K' - (r + 1) + 1 = K' - r by omega]; ring
        have hsum_d : HasDerivAt (fun x ↦ ∑ r ∈ Finset.range (K' + 1),
            (x ^ r / (r.factorial : ℝ)) * a (K' + 1 - r) x)
            (-(s ^ K' / (K'.factorial : ℝ)) * a 0 s) s := by
          refine (HasDerivAt.fun_sum hterm_d).congr_deriv ?_
          rw [show (∑ r ∈ Finset.range (K' + 1), (b r - b (r + 1))) =
              ∑ r ∈ Finset.range (K' + 1), (-b (r + 1) - -b r) from
            Finset.sum_congr rfl fun _ _ ↦ by ring,
            Finset.sum_range_sub (fun r ↦ -b r) (K' + 1)]; simp [b]
        rw [show Φ (K' + 1) = fun x ↦ (∑ r ∈ Finset.range (K' + 1),
            (x ^ r / (r.factorial : ℝ)) * a (K' + 1 - r) x) +
            (x ^ (K' + 1) / ((K' + 1).factorial : ℝ)) * a 0 x from
          funext fun x ↦ by simp only [Φ, Finset.sum_range_succ, Nat.sub_self]]
        refine (hsum_d.fun_add ((hpow_d K' s).fun_mul (ha0_d s))).congr_deriv (by ring)
    have hanti : AntitoneOn (Φ K) (Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun r _ ↦ (hΦ_d r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hΦ_d r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
          rw [interior_Icc] at hr; rw [(hΦ_d r).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (pow_nonneg hr.1.le K) (Nat.cast_nonneg _))
            (neg_nonpos.mpr (mul_nonneg (kingmanBlockDeathRate_nonneg hθ.le _)
              (kingmanTruncProb_bounds hθ.le hr.1.le N (M + 1)).1))
    have hΦ0 : Φ K 0 = kingmanIterWeight θ M K N := by
      simp only [Φ, Finset.sum_range_succ' _ K, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, Nat.sub_zero]
      rw [show (∑ k ∈ Finset.range K, (0 ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        a (K - (k + 1)) 0) = 0 by simp [zero_pow (Nat.succ_ne_zero _)], zero_add]; simp [a]
    have hterm_le : (t ^ K / (K.factorial : ℝ)) * a 0 t ≤ Φ K t := by
      simpa only [Nat.sub_self] using Finset.single_le_sum (fun r _ ↦ mul_nonneg
        (div_nonneg (pow_nonneg ht r) (Nat.cast_nonneg _))
        (ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_kingmanTruncRate hθ.le N) ht
          (fun u ↦ kingmanIterWeight_nonneg hθ M (K - r) u.1) _))
        (Finset.mem_range.mpr (Nat.lt_succ_self K))
    rw [← ha0 t]; exact hterm_le.trans ((hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht).trans hΦ0.le)

/-- Uniform all-order tail bound across truncation levels $N$:
$1 - F_N(t, M) \le K! (2 / (t M))^K$ for $M \ge 1$ and $t > 0$. -/
theorem one_sub_kingmanTruncCDF_le_pow {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t)
    (N : ℕ) {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    1 - kingmanTruncCDF θ t N M ≤ (K.factorial : ℝ) * (2 / (t * M)) ^ K := by
  have h1 := (pow_div_fac_mul_one_sub_kingmanTruncCDF_le hθ ht.le N M K).trans
    (kingmanIterWeight_le_pow hθ hM K N)
  refine ((le_div_iff₀' (div_pos (pow_pos ht K)
    (Nat.cast_pos.mpr (Nat.factorial_pos K)))).mpr h1).trans (le_of_eq ?_)
  rw [div_div_eq_mul_div, mul_comm _ (K.factorial : ℝ), mul_div_assoc, ← div_pow, div_div,
    mul_comm (M : ℝ) t]

/-- Uniform $2 / (t M)$ entrance tail bound across all truncation levels $N$. -/
theorem one_sub_kingmanTruncCDF_le {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t)
    (N : ℕ) {M : ℕ} (hM : 1 ≤ M) : 1 - kingmanTruncCDF θ t N M ≤ 2 / (t * M) := by
  simpa using one_sub_kingmanTruncCDF_le_pow hθ ht N hM 1

/-- Uniform $(2 / \theta + 2) / t$ absorption tail bound at $M = 0$ across truncation levels
$N$. -/
theorem one_sub_kingmanTruncCDF_zero_le {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    1 - kingmanTruncCDF θ t N 0 ≤ (2 / θ + 2) / t := by
  have hbound : kingmanIterWeight θ 0 1 N ≤ 2 / θ + 2 := by
    simp only [kingmanIterWeight]
    rw [show (∑ j ∈ Finset.Icc 1 N, (if 0 < j then (1 : ℝ) else 0) / kingmanBlockDeathRate θ j) =
        ∑ j ∈ Finset.Icc 1 N, (1 / kingmanBlockDeathRate θ j) from
      Finset.sum_congr rfl fun j hj ↦
        by rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hj).1 (by omega)]]
    exact sum_Icc_one_inv_kingmanBlockDeathRate_le hθ N
  have h1 := (pow_div_fac_mul_one_sub_kingmanTruncCDF_le hθ ht.le N 0 1).trans hbound
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  exact (le_div_iff₀' ht).mpr h1

/-- Cumulative distribution function $\sum_{j=0}^m d_j(t)$ of Kingman's coalescent entrance law
from $\infty$ for $\theta > 0$ and $t > 0$ (`0` outside that domain). -/
def kingmanEntranceCDF (θ t : ℝ) (m : ℕ) : ℝ :=
  if 0 < θ ∧ 0 < t then ⨅ N : ℕ, kingmanTruncCDF θ t N m else 0
/-- Definitional equality for `kingmanEntranceCDF`. -/
lemma kingmanEntranceCDF_def (θ t : ℝ) (m : ℕ) : kingmanEntranceCDF θ t m =
    if 0 < θ ∧ 0 < t then ⨅ N : ℕ, kingmanTruncCDF θ t N m else 0 := by rfl
/-- Pointwise evaluation of `kingmanEntranceCDF`. -/
@[simp, grind =] lemma kingmanEntranceCDF_apply (θ t : ℝ) (m : ℕ) : kingmanEntranceCDF θ t m =
    if 0 < θ ∧ 0 < t then ⨅ N : ℕ, kingmanTruncCDF θ t N m else 0 := by rfl

/-- Entrance transition probabilities $d_m(t)$ of the block-counting process of Kingman's
coalescent with mutation parameter $\theta$, started from $\infty$ at time $0$. -/
def kingmanEntranceProb (θ t : ℝ) (m : ℕ) : ℝ :=
  if 0 < θ ∧ 0 < t then
    if m = 0 then kingmanEntranceCDF θ t 0
    else kingmanEntranceCDF θ t m - kingmanEntranceCDF θ t (m - 1)
  else 0
/-- Definitional equality for `kingmanEntranceProb`. -/
lemma kingmanEntranceProb_def (θ t : ℝ) (m : ℕ) : kingmanEntranceProb θ t m =
    if 0 < θ ∧ 0 < t then
      if m = 0 then kingmanEntranceCDF θ t 0
      else kingmanEntranceCDF θ t m - kingmanEntranceCDF θ t (m - 1)
    else 0 := by rfl
/-- Pointwise evaluation of `kingmanEntranceProb`. -/
@[simp, grind =] lemma kingmanEntranceProb_apply (θ t : ℝ) (m : ℕ) : kingmanEntranceProb θ t m =
    if 0 < θ ∧ 0 < t then
      if m = 0 then kingmanEntranceCDF θ t 0
      else kingmanEntranceCDF θ t m - kingmanEntranceCDF θ t (m - 1)
    else 0 := by rfl

/-- Convergence of `kingmanTruncCDF` as $N \to \infty$ to `kingmanEntranceCDF`. -/
theorem tendsto_kingmanTruncCDF {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Tendsto (fun N ↦ kingmanTruncCDF θ t N m) atTop (nhds (kingmanEntranceCDF θ t m)) := by
  rw [kingmanEntranceCDF_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, ht⟩ h]
  exact tendsto_atTop_ciInf (antitone_kingmanTruncCDF hθ.le ht.le m)
    ⟨0, Set.forall_mem_range.mpr fun N ↦ (kingmanTruncCDF_bounds hθ.le ht.le N m).1⟩

/-- Convergence of `kingmanTruncProb` as $N \to \infty$ to `kingmanEntranceProb`. -/
theorem tendsto_kingmanTruncProb {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Tendsto (fun N ↦ kingmanTruncProb θ t N m) atTop (nhds (kingmanEntranceProb θ t m)) := by
  rw [kingmanEntranceProb_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, ht⟩ h]
  rcases m with _ | m
  · simp_rw [show ∀ N, kingmanTruncProb θ t N 0 = kingmanTruncCDF θ t N 0 from fun N ↦ by
      simp [kingmanTruncCDF_apply, kingmanTruncProb_apply]]
    simpa using tendsto_kingmanTruncCDF hθ ht 0
  · simp_rw [← kingmanTruncCDF_succ_sub]
    simpa using (tendsto_kingmanTruncCDF hθ ht (m + 1)).sub (tendsto_kingmanTruncCDF hθ ht m)

private lemma kingmanEntranceCDF_le_trunc {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) (N m : ℕ) :
    kingmanEntranceCDF θ t m ≤ kingmanTruncCDF θ t N m := by
  rw [kingmanEntranceCDF_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, ht⟩ h]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr
    fun k ↦ (kingmanTruncCDF_bounds hθ.le ht.le k m).1⟩ N

private lemma kingmanEntranceCDF_bounds {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    0 ≤ kingmanEntranceCDF θ t m ∧ kingmanEntranceCDF θ t m ≤ 1 :=
  ⟨ge_of_tendsto (tendsto_kingmanTruncCDF hθ ht m)
    (Eventually.of_forall fun N ↦ (kingmanTruncCDF_bounds hθ.le ht.le N m).1),
    (kingmanEntranceCDF_le_trunc hθ ht 0 m).trans (kingmanTruncCDF_bounds hθ.le ht.le 0 m).2⟩

/-- Nonnegativity of `kingmanEntranceProb` everywhere. -/
lemma kingmanEntranceProb_nonneg (θ t : ℝ) (m : ℕ) : 0 ≤ kingmanEntranceProb θ t m := by
  by_cases h : 0 < θ ∧ 0 < t
  · exact ge_of_tendsto (tendsto_kingmanTruncProb h.1 h.2 m)
      (Eventually.of_forall fun N ↦ (kingmanTruncProb_bounds h.1.le h.2.le N m).1)
  · simp [kingmanEntranceProb_apply, h]

private lemma sum_range_kingmanEntranceProb {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), kingmanEntranceProb θ t j = kingmanEntranceCDF θ t m := by
  induction m with
  | zero => simp [kingmanEntranceProb_apply, hθ, ht]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, kingmanEntranceProb_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, ht⟩ h]; simp

/-- All-order entrance tail bound `1 - kingmanEntranceCDF θ t M ≤ K! * (2 / (t * M)) ^ K`. -/
theorem one_sub_kingmanEntranceCDF_le_pow {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t)
    {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    1 - kingmanEntranceCDF θ t M ≤ (K.factorial : ℝ) * (2 / (t * M)) ^ K :=
  le_of_tendsto (tendsto_const_nhds.sub (tendsto_kingmanTruncCDF hθ ht M))
    (Eventually.of_forall fun N ↦ one_sub_kingmanTruncCDF_le_pow hθ ht N hM K)

/-- Uniform $2 / (t M)$ entrance tail bound on `1 - kingmanEntranceCDF θ t M` for $M \ge 1$. -/
theorem one_sub_kingmanEntranceCDF_le {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t)
    {M : ℕ} (hM : 1 ≤ M) : 1 - kingmanEntranceCDF θ t M ≤ 2 / (t * M) := by
  simpa using one_sub_kingmanEntranceCDF_le_pow hθ ht hM 1

/-- `kingmanEntranceProb θ t` sums to `1` for $\theta > 0$ and $t > 0$. -/
theorem hasSum_kingmanEntranceProb {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) :
    HasSum (kingmanEntranceProb θ t) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (kingmanEntranceProb_nonneg θ t)]
  have h1 : Tendsto (fun M : ℕ ↦ 1 - 2 / (t * ((M : ℝ) + 1))) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop ht))
  rw [sub_zero] at h1
  have hshift : Tendsto (fun M : ℕ ↦ kingmanEntranceCDF θ t (M + 1)) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun M ↦ by
        have hb := one_sub_kingmanEntranceCDF_le hθ ht (Nat.le_add_left 1 M)
        push_cast at hb; linarith)
      fun M ↦ (kingmanEntranceCDF_bounds hθ ht (M + 1)).2
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  simpa only [sum_range_kingmanEntranceProb hθ ht] using (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Summability of `kingmanEntranceProb θ t`. -/
theorem summable_kingmanEntranceProb {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) :
    Summable (kingmanEntranceProb θ t) := (hasSum_kingmanEntranceProb hθ ht).summable

/-- Unit total probability mass `∑' m, kingmanEntranceProb θ t m = 1` for $\theta > 0$ and
$t > 0$. -/
theorem tsum_kingmanEntranceProb {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) :
    ∑' m, kingmanEntranceProb θ t m = 1 := (hasSum_kingmanEntranceProb hθ ht).tsum_eq

/-- Uniform $2 / (t M)$ entrance tail bound on `∑' m, if M < m then d_m(t) else 0`. -/
theorem tsum_kingmanEntranceProb_gt_le {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t)
    {M : ℕ} (hM : 1 ≤ M) :
    (∑' m, if M < m then kingmanEntranceProb θ t m else 0) ≤ 2 / (t * M) := by
  have hs := summable_kingmanEntranceProb hθ ht
  have hhead : (∑' m, if m ≤ M then kingmanEntranceProb θ t m else 0) =
      kingmanEntranceCDF θ t M := by
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun m hm ↦
        ite_eq_right_iff.mpr fun hle ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hm,
      ← sum_range_kingmanEntranceProb hθ ht M]
    exact Finset.sum_congr rfl fun m hm ↦
      ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hnot
  have hs1 : Summable fun m ↦ if m ≤ M then kingmanEntranceProb θ t m else 0 :=
    hs.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact kingmanEntranceProb_nonneg θ t m; rfl])
      fun m ↦ by split_ifs <;> [exact le_rfl; exact kingmanEntranceProb_nonneg θ t m]
  have hs2 : Summable fun m ↦ if M < m then kingmanEntranceProb θ t m else 0 :=
    hs.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact kingmanEntranceProb_nonneg θ t m; rfl])
      fun m ↦ by split_ifs <;> [exact le_rfl; exact kingmanEntranceProb_nonneg θ t m]
  have htot : (∑' m, if m ≤ M then kingmanEntranceProb θ t m else 0) +
      (∑' m, if M < m then kingmanEntranceProb θ t m else 0) = 1 := by
    rw [← hs1.tsum_add hs2, ← tsum_kingmanEntranceProb hθ ht]
    exact tsum_congr fun m ↦ by split_ifs <;> [omega; ring; ring; omega]
  rw [hhead] at htot
  exact (show (∑' m, if M < m then kingmanEntranceProb θ t m else 0) =
    1 - kingmanEntranceCDF θ t M by linarith) ▸ one_sub_kingmanEntranceCDF_le hθ ht hM

/-- Polynomial moments `∑' m, kingmanEntranceProb θ t m * ((m + R : ℕ) : ℝ) ^ D` are summable
for all $\theta > 0$, $t > 0$, and $R, D \in \mathbb{N}$. -/
theorem summable_kingmanEntranceProb_mul_pow {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 < t)
    (R D : ℕ) : Summable (fun m : ℕ ↦ kingmanEntranceProb θ t m * ((m + R : ℕ) : ℝ) ^ D) := by
  rw [← summable_nat_add_iff 3]
  have hp2 : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  let C : ℝ := (((D + 2).factorial : ℝ) * (2 / t) ^ (D + 2)) * ((2 + R : ℕ) : ℝ) ^ D
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (kingmanEntranceProb_nonneg θ t _) (by positivity))
    (fun k ↦ ?_) (hp2.mul_left C)
  have hd_le : kingmanEntranceProb θ t (k + 3) ≤ 1 - kingmanEntranceCDF θ t (k + 2) := by
    have hp : kingmanEntranceProb θ t (k + 3) =
        kingmanEntranceCDF θ t (k + 3) - kingmanEntranceCDF θ t (k + 2) := by
      simp [kingmanEntranceProb_apply, hθ, ht]
    linarith [(kingmanEntranceCDF_bounds hθ ht (k + 3)).2]
  have htail := hd_le.trans (one_sub_kingmanEntranceCDF_le_pow hθ ht (M := k + 2) (by omega)
    (D + 2))
  have hratio_R : ((k + 3 + R : ℕ) : ℝ) ≤ ((2 + R : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) R]
  have hpow_R : (((k + 3 + R : ℕ) : ℝ) ^ D) ≤
      (((2 + R : ℕ) : ℝ) ^ D) * (((k + 2 : ℕ) : ℝ) ^ D) :=
    (pow_le_pow_left₀ (by positivity) hratio_R D).trans (le_of_eq (mul_pow _ _ _))
  refine (mul_le_mul htail hpow_R (by positivity) (by positivity)).trans (le_of_eq ?_)
  have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_ne : t ≠ 0 := ht.ne'
  simp only [C]; rw [div_mul_eq_div_div, div_pow, pow_add (((k + 2 : ℕ) : ℝ)) D 2]; field_simp

/-- Time derivative of `kingmanEntranceCDF` for $\theta > 0$ and $t_0 > 0$. -/
theorem hasDerivAt_kingmanEntranceCDF {θ : ℝ} (hθ : 0 < θ) (m : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ kingmanEntranceCDF θ t m)
      (kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ t₀ (m + 1)) t₀ := by
  let fN : ℕ → ℝ → ℝ := fun N t ↦ kingmanTruncCDF θ t N m
  let gN : ℕ → ℝ → ℝ := fun N t ↦ kingmanBlockDeathRate θ (m + 1) * kingmanTruncProb θ t N (m + 1)
  let L : ℝ := kingmanBlockDeathRate θ (m + 1) *
    (kingmanBlockDeathRate θ (m + 1) + kingmanBlockDeathRate θ (m + 2))
  have hL_nn : 0 ≤ L := by
    have := kingmanBlockDeathRate_nonneg hθ.le (m + 1)
    have := kingmanBlockDeathRate_nonneg hθ.le (m + 2); positivity
  have hgN_lip : ∀ (N : ℕ) {a b : ℝ}, 0 ≤ a → 0 ≤ b → ‖gN N b - gN N a‖ ≤ L * ‖b - a‖ :=
    fun N {a b} ha hb ↦ by
      have hmvt := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L)
        (fun r _ ↦ ((hasDerivAt_kingmanTruncProb θ N (m + 1) r).const_mul _).hasDerivWithinAt)
        (fun r hr ↦ by
          have hr0 : 0 ≤ r := le_trans (le_min ha hb) ((Set.mem_uIcc.mp hr).elim
            (fun h ↦ (min_le_left a b).trans h.1) fun h ↦ (min_le_right a b).trans h.1)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kingmanBlockDeathRate_nonneg hθ.le _)]
          refine mul_le_mul_of_nonneg_left ?_ (kingmanBlockDeathRate_nonneg hθ.le _)
          have h1 := kingmanTruncProb_bounds hθ.le hr0 N (m + 1)
          have h2 := kingmanTruncProb_bounds hθ.le hr0 N (m + 2)
          rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2,
            kingmanBlockDeathRate_nonneg hθ.le (m + 1),
            kingmanBlockDeathRate_nonneg hθ.le (m + 2)])
        Set.right_mem_uIcc Set.left_mem_uIcc
      simpa [gN, kingmanTruncProb_apply, norm_sub_rev] using hmvt
  have hquad_N : ∀ (N : ℕ) {t : ℝ}, 0 < t →
      ‖fN N t - fN N t₀ - (t - t₀) * gN N t₀‖ ≤ L * ‖t - t₀‖ ^ 2 := fun N {t} ht ↦ by
    let ψ : ℝ → ℝ := fun r ↦ fN N r - r * gN N t₀
    have hψ_d : ∀ r : ℝ, HasDerivAt ψ (gN N r - gN N t₀) r := fun r ↦
      (hasDerivAt_kingmanTruncCDF θ N m r).fun_sub
        (by simpa using (hasDerivAt_id' r).mul_const (gN N t₀))
    rw [show fN N t - fN N t₀ - (t - t₀) * gN N t₀ = ψ t - ψ t₀ by simp only [ψ]; ring]
    simpa [norm_sub_rev, sq, mul_assoc] using
      (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L * ‖t - t₀‖)
        (fun r _ ↦ (hψ_d r).hasDerivWithinAt)
        (fun r hr ↦ by
          have hr0 : 0 ≤ r := le_trans (le_min ht₀.le ht.le) ((Set.mem_uIcc.mp hr).elim
            (fun h ↦ (min_le_left _ _).trans h.1) fun h ↦ (min_le_right _ _).trans h.1)
          refine (hgN_lip N ht₀.le hr0).trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
          rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp only [Real.norm_eq_abs, abs_le] <;> constructor <;>
              nlinarith [abs_nonneg (t - t₀), le_abs_self (t - t₀), neg_le_abs (t - t₀)])
        Set.right_mem_uIcc Set.left_mem_uIcc
  have hquad : ∀ {t : ℝ}, 0 < t → ‖kingmanEntranceCDF θ t m - kingmanEntranceCDF θ t₀ m -
      (t - t₀) * (kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ t₀ (m + 1))‖ ≤
      L * ‖t - t₀‖ ^ 2 := fun {t} ht ↦
    le_of_tendsto ((((tendsto_kingmanTruncCDF hθ ht m).sub
      (tendsto_kingmanTruncCDF hθ ht₀ m)).sub
      (((tendsto_kingmanTruncProb hθ ht₀ (m + 1)).const_mul _).const_mul (t - t₀))).norm)
      (Eventually.of_forall fun N ↦ hquad_N N ht)
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa using (((continuous_id.sub (continuous_const (y := t₀))).norm).const_mul L).tendsto t₀)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Ioi_mem_nhds ht₀] with t ht
  by_cases heq : t = t₀; · subst heq; simp
  have hpos : 0 < ‖t - t₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  calc ‖t - t₀‖⁻¹ * ‖kingmanEntranceCDF θ t m - kingmanEntranceCDF θ t₀ m -
        (t - t₀) • (kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ t₀ (m + 1))‖
      ≤ ‖t - t₀‖⁻¹ * (L * ‖t - t₀‖ ^ 2) := by
        rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hquad ht) (inv_nonneg.mpr hpos.le)
    _ = L * ‖t - t₀‖ := by rw [sq]; field_simp

/-- Forward Kolmogorov pure-death ODE for `kingmanEntranceProb` for $\theta > 0$ and $t_0 > 0$:
$\frac{\mathrm{d}}{\mathrm{d}t} d_m(t) = -\mu_m d_m(t) + \mu_{m+1} d_{m+1}(t)$. -/
theorem hasDerivAt_kingmanEntranceProb {θ : ℝ} (hθ : 0 < θ) (m : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ kingmanEntranceProb θ t m)
      (-kingmanBlockDeathRate θ m * kingmanEntranceProb θ t₀ m +
        kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ t₀ (m + 1)) t₀ := by
  rcases m with _ | m
  · rw [kingmanBlockDeathRate_zero, neg_zero, zero_mul, zero_add]
    refine (hasDerivAt_kingmanEntranceCDF hθ 0 ht₀).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht₀] with t (ht : 0 < t)
    simp [kingmanEntranceProb_apply, hθ, ht]
  · refine (((hasDerivAt_kingmanEntranceCDF hθ (m + 1) ht₀).fun_sub
      (hasDerivAt_kingmanEntranceCDF hθ m ht₀)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht₀] with t (ht : 0 < t)
    simp [kingmanEntranceProb_apply, hθ, ht]

/-- Entrance boundary condition at $\infty$: $\lim_{t \to 0^+} d_m(t) = 0$ for every finite
$m$. -/
theorem tendsto_kingmanEntranceProb_zero_right {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    Tendsto (fun t ↦ kingmanEntranceProb θ t m) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hcont : Continuous (fun t ↦ kingmanTruncCDF θ t (m + 1) m) :=
    ProbabilityTheory.continuous_jumpSemigroup_eval _ _ _
  have hzero : kingmanTruncCDF θ 0 (m + 1) m = 0 := by simp [kingmanTruncCDF_apply]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hzero ▸ hcont.continuousWithinAt.tendsto)
    (Eventually.of_forall fun t ↦ kingmanEntranceProb_nonneg θ t m) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (show kingmanEntranceProb θ t m ≤ kingmanEntranceCDF θ t m by
    rw [← sum_range_kingmanEntranceProb hθ ht m]
    exact Finset.single_le_sum (fun j _ ↦ kingmanEntranceProb_nonneg θ t j)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
    (kingmanEntranceCDF_le_trunc hθ ht (m + 1) m)

/-- Long-time absorption at $m = 0$: $\lim_{t \to \infty} d_0(t) = 1$ for $\theta > 0$. -/
theorem tendsto_kingmanEntranceProb_zero_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t ↦ kingmanEntranceProb θ t 0) atTop (nhds 1) := by
  have hlow : Tendsto (fun t : ℝ ↦ 1 - (2 / θ + 2) / t) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioi_mem_atTop 0] with t (ht : 0 < t)
    have h0 := le_of_tendsto (tendsto_const_nhds.sub (tendsto_kingmanTruncCDF hθ ht 0))
      (Eventually.of_forall fun N ↦ one_sub_kingmanTruncCDF_zero_le hθ ht N)
    rw [show kingmanEntranceCDF θ t 0 = kingmanEntranceProb θ t 0 by
      simp [kingmanEntranceProb_apply, hθ, ht]] at h0; linarith
  · filter_upwards [Ioi_mem_atTop 0] with t (ht : 0 < t)
    exact (show kingmanEntranceProb θ t 0 = kingmanEntranceCDF θ t 0 by
      simp [kingmanEntranceProb_apply, hθ, ht]) ▸ (kingmanEntranceCDF_bounds hθ ht 0).2

end KingmanEntranceLaw

/-! ### Wright-Fisher transition density and reversibility (Assumption 1) -/

section WFTransitionAndReversibility

private lemma gamma_add_nat_le_fac_mul {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    Real.Gamma (θ + n) ≤
      (n.factorial : ℝ) * ((n + Nat.ceil θ : ℕ) : ℝ) ^ Nat.ceil θ * Real.Gamma θ := by
  set R : ℕ := Nat.ceil θ
  have hR : θ ≤ R := Nat.le_ceil θ
  have hfac_rec : ∀ m : ℕ,
      ∏ j ∈ Finset.range m, (θ + j) ≤ ((m + R).factorial : ℝ) / R.factorial := fun m ↦ by
    induction m with
    | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R) :
        ((R.factorial : ℕ) : ℝ) ≠ 0)]
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hm_le : θ + (m : ℝ) ≤ ((m + R + 1 : ℕ) : ℝ) := by push_cast; linarith
      refine (mul_le_mul ih hm_le (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [show m + 1 + R = m + R + 1 by omega, Nat.factorial_succ, Nat.cast_mul]; ring
  have hfac_le : ∀ r : ℕ, r ≤ R → ((n + r).factorial : ℝ) ≤
      ((n.factorial : ℝ) * ((n + R : ℕ) : ℝ) ^ r) * (r.factorial : ℝ) := fun r ↦ by
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hnR : ((n + r + 1 : ℕ) : ℝ) ≤ ((n + R : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n + r + 1 ≤ n + R by omega).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
      rw [show n + (r + 1) = n + r + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.factorial_succ r, Nat.cast_mul]
      exact (mul_le_mul hnR (ih (by omega)) (by positivity) (by positivity)).trans
        (le_of_eq (by rw [pow_succ']; ring))
  rw [← Real.prod_range_add_mul_Gamma hθ n]
  exact mul_le_mul_of_nonneg_right ((hfac_rec n).trans ((div_le_iff₀ (Nat.cast_pos.mpr
    (Nat.factorial_pos R))).mpr (hfac_le R le_rfl))) (Real.Gamma_pos_of_pos hθ).le

private lemma min_mul_fac_mul_gamma_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    min 1 a * (k.factorial : ℝ) * Real.Gamma a ≤ ((k + 1 : ℕ) : ℝ) * Real.Gamma (a + k) := by
  rcases k with _ | k
  · simpa using mul_le_of_le_one_left (Real.Gamma_pos_of_pos ha).le (min_le_left 1 a)
  · have hprod : (k.factorial : ℝ) ≤ ∏ j ∈ Finset.range k, (a + 1 + j) := by
      have hfac : ∀ m : ℕ, (m.factorial : ℝ) =
          ∏ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih]; ring
      rw [hfac]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by push_cast; linarith
    have hG : Real.Gamma (a + ((k + 1 : ℕ) : ℝ)) =
        (∏ j ∈ Finset.range k, (a + 1 + j)) * (a * Real.Gamma a) := by
      have h1 := Real.prod_range_add_mul_Gamma (by linarith : 0 < a + 1) k
      rw [Real.Gamma_add_one ha.ne', show a + 1 + (k : ℝ) = a + ((k + 1 : ℕ) : ℝ) by
        push_cast; ring] at h1
      exact h1.symm
    have hk_le : (k.factorial : ℝ) * (a * Real.Gamma a) ≤ Real.Gamma (a + ((k + 1 : ℕ) : ℝ)) :=
      hG ▸ mul_le_mul_of_nonneg_right hprod (mul_nonneg ha.le (Real.Gamma_pos_of_pos ha).le)
    have h1 : min 1 a * Real.Gamma a * ((k + 1 : ℕ) : ℝ) ≤
        a * Real.Gamma a * ((k + 1 + 1 : ℕ) : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right 1 a) (Real.Gamma_pos_of_pos ha).le)
        (by exact_mod_cast Nat.le_succ (k + 1)) (Nat.cast_nonneg _)
        (mul_nonneg ha.le (Real.Gamma_pos_of_pos ha).le)
    rw [Nat.factorial_succ, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) k.factorial),
      mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg (α := ℝ) (k + 1 + 1))]

private lemma wfSliceKernel_le_mul_wfDirichletDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : ℕ) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K)
    (x' : EuclideanSpace ℝ (Fin K)) :
    wfSliceKernel α m x x' ≤
      ((∏ i, min 1 (α i))⁻¹ *
        ((m + Nat.ceil (∑ i, α i) : ℕ) : ℝ) ^ (Nat.ceil (∑ i, α i) + K)) *
        wfDirichletDensity α x' := by
  obtain ⟨hx_nn, hx_sum⟩ := mem_wfSimplex_iff.mp hx
  set θ : ℝ := ∑ i, α i; set R : ℕ := Nat.ceil θ
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  have hR1 : 1 ≤ R := Nat.ceil_pos.mpr hθ
  have hmin_pos : 0 < ∏ i : Fin K, min 1 (α i) :=
    Finset.prod_pos fun i _ ↦ lt_min zero_lt_one (hα i)
  have hGα_pos : 0 < ∏ i, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
  by_cases hx' : x' ∈ wfOpenSimplex K
  · obtain ⟨hx'_pos, hx'_sum⟩ := mem_wfOpenSimplex_iff.mp hx'
    rw [wfSliceKernel_apply]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (le_of_eq <| by
      rw [← Finset.sum_mul, ← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ x i) m,
        hx_sum, one_pow, one_mul])
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx_nn i) _))
    have hk_sum : ∑ i, k i = m := (Finset.mem_piAntidiag.mp hk).1
    have hG_num : Real.Gamma (∑ i, (α i + (k i : ℝ))) ≤
        (m.factorial : ℝ) * ((m + R : ℕ) : ℝ) ^ R * Real.Gamma θ := by
      rw [Finset.sum_add_distrib, ← Nat.cast_sum, hk_sum]; exact gamma_add_nat_le_fac_mul hθ m
    have hG_den : (∏ i : Fin K, min 1 (α i)) * (∏ i, ((k i).factorial : ℝ)) *
        (∏ i, Real.Gamma (α i)) ≤ ((m + 1 : ℕ) : ℝ) ^ K * ∏ i, Real.Gamma (α i + (k i : ℝ)) := by
      have hfp := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin K)))
        (f := fun i ↦ min 1 (α i) * ((k i).factorial : ℝ) * Real.Gamma (α i))
        (fun i _ ↦ mul_nonneg (mul_nonneg (lt_min zero_lt_one (hα i)).le (Nat.cast_nonneg _))
          (Real.Gamma_pos_of_pos (hα i)).le) fun i _ ↦ min_mul_fac_mul_gamma_le (hα i) (k i)
      simp_rw [Finset.prod_mul_distrib] at hfp
      refine hfp.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).le))
      refine (Finset.prod_le_prod₀ (g := fun _ : Fin K ↦ ((m + 1 : ℕ) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_).trans (by simp)
      exact_mod_cast Nat.succ_le_succ (hk_sum ▸
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hmn_fac : (Nat.multinomial Finset.univ k : ℝ) * (∏ i, ((k i).factorial : ℝ)) =
        (m.factorial : ℝ) := by
      exact_mod_cast (by rw [mul_comm, ← hk_sum]; simpa using Nat.multinomial_spec Finset.univ k)
    have hG_den_pos : 0 < ∏ i, Real.Gamma (α i + (k i : ℝ)) :=
      Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos
        (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))
    have hmn_x'_le : (Nat.multinomial Finset.univ k : ℝ) * (∏ i, x' i ^ k i) ≤ 1 :=
      (Finset.single_le_sum (f := fun l ↦ (Nat.multinomial Finset.univ l : ℝ) * ∏ i, x' i ^ l i)
        (fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦
          pow_nonneg (hx'_pos i).le _)) hk).trans
        (by rw [← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ x' i) m,
          hx'_sum, one_pow])
    have hpow_split : (∏ i, x' i ^ (α i + (k i : ℝ) - 1)) =
        (∏ i, x' i ^ k i) * ∏ i, x' i ^ (α i - 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show α i + (k i : ℝ) - 1 = (k i : ℝ) + (α i - 1) by ring, Real.rpow_add (hx'_pos i),
        Real.rpow_natCast]
    have hm1_pow : ((m + 1 : ℕ) : ℝ) ^ K ≤ ((m + R : ℕ) : ℝ) ^ K :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m + 1 ≤ m + R)) K
    have hGθ_pos : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ
    rw [wfDirichletDensity_of_mem_openSimplex _ hx', wfDirichletDensity_of_mem_openSimplex _ hx',
      hpow_split, ← mul_assoc]
    have h1 : Real.Gamma (∑ i, (α i + (k i : ℝ))) * (∏ i, x' i ^ k i) ≤
        (∏ i, ((k i).factorial : ℝ)) * ((m + R : ℕ) : ℝ) ^ R * Real.Gamma θ := by
      have hle := mul_le_mul_of_nonneg_right hG_num
        (Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ pow_nonneg (hx'_pos i).le (k i))
      rw [← hmn_fac] at hle
      have hle2 : ((∏ i, ((k i).factorial : ℝ)) * ((m + R : ℕ) : ℝ) ^ R * Real.Gamma θ) *
          ((Nat.multinomial Finset.univ k : ℝ) * (∏ i, x' i ^ k i)) ≤
          (∏ i, ((k i).factorial : ℝ)) * ((m + R : ℕ) : ℝ) ^ R * Real.Gamma θ :=
        mul_le_of_le_one_right (by positivity) hmn_x'_le
      nlinarith
    have hmRR_nn : 0 ≤ ((m + R : ℕ) : ℝ) ^ R * Real.Gamma θ := by positivity
    have hstep : (Real.Gamma (∑ i, (α i + (k i : ℝ))) * (∏ i, x' i ^ k i)) *
        ((∏ i : Fin K, min 1 (α i)) * ∏ i, Real.Gamma (α i)) ≤
        (((m + R : ℕ) : ℝ) ^ (R + K) * Real.Gamma θ) * ∏ i, Real.Gamma (α i + (k i : ℝ)) := by
      have h1' := mul_le_mul_of_nonneg_right h1 (mul_nonneg hmin_pos.le hGα_pos.le)
      have h2' := mul_le_mul_of_nonneg_right hG_den hmRR_nn
      have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1_pow hG_den_pos.le)
        hmRR_nn
      rw [pow_add]; nlinarith
    have hcoeff : (Real.Gamma (∑ i, (α i + (k i : ℝ))) / ∏ i, Real.Gamma (α i + (k i : ℝ))) *
        (∏ i, x' i ^ k i) ≤ ((∏ i, min 1 (α i))⁻¹ * ((m + R : ℕ) : ℝ) ^ (R + K)) *
          (Real.Gamma θ / ∏ i, Real.Gamma (α i)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hG_den_pos]
      refine ((le_div_iff₀ (mul_pos hmin_pos hGα_pos)).mpr hstep).trans (le_of_eq ?_)
      have hm_ne := hmin_pos.ne'; have hg_ne := hGα_pos.ne'; field_simp
    exact (mul_le_mul_of_nonneg_right hcoeff
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx'_pos i).le _)).trans
      (le_of_eq (mul_assoc _ _ _))
  · rw [wfSliceKernel_apply, wfDirichletDensity_of_notMem_openSimplex α hx', mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun k _ ↦ by
      rw [wfDirichletDensity_of_notMem_openSimplex _ hx', mul_zero])

private lemma wfSliceKernel_nonneg {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) (m : ℕ)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) (x' : EuclideanSpace ℝ (Fin K)) :
    0 ≤ wfSliceKernel α m x x' := by
  obtain ⟨hx_nn, _⟩ := mem_wfSimplex_iff.mp hx; rw [wfSliceKernel_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx_nn i) _))
    (wfDirichletDensity_nonneg (fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)) x')

private lemma wfSliceKernel_eq_zero_of_notMem {K : ℕ} (α : Fin K → ℝ) (m : ℕ)
    {x x' : EuclideanSpace ℝ (Fin K)} (hx' : x' ∉ wfSimplex K) :
    wfSliceKernel α m x x' = 0 := by
  rw [wfSliceKernel_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [wfDirichletDensity_eq_zero_of_notMem _ hx', mul_zero]

@[fun_prop]
private lemma measurable_wfSliceKernel {K : ℕ} (α : Fin K → ℝ) (m : ℕ) :
    Measurable (Function.uncurry (wfSliceKernel α m)) := by
  rw [show Function.uncurry (wfSliceKernel α m) =
      fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ∑ k ∈ Finset.piAntidiag Finset.univ m,
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, p.1 i ^ k i) *
            wfDirichletDensity (fun i ↦ α i + k i) p.2 from funext fun ⟨x, x'⟩ ↦ by
      simp [wfSliceKernel_apply]]
  refine Finset.measurable_sum _ fun k _ ↦ (measurable_const.mul
    (Finset.measurable_prod _ fun i _ ↦
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2
        (fun _ : Fin K ↦ ℝ))).comp continuous_fst).measurable.pow_const _)).mul
    ((measurable_wfDirichletDensity (fun i ↦ α i + k i)).comp measurable_snd)

/-- Wright–Fisher transition density:
$p_t(x, x') = \sum_{m=0}^\infty d_m(t) K_m(x, x')$ for $t > 0$ and $x \in \Delta_{K-1}$ (`0`
elsewhere). -/
def wfTransitionDensity {K : ℕ} (α : Fin K → ℝ) (t : ℝ)
    (x x' : EuclideanSpace ℝ (Fin K)) : ℝ :=
  if 0 < t then (wfSimplex K).indicator
    (fun z ↦ ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) t m * wfSliceKernel α m z x') x
  else 0
/-- Definitional equality for `wfTransitionDensity`. -/
lemma wfTransitionDensity_def {K : ℕ} (α : Fin K → ℝ) (t : ℝ) :
    wfTransitionDensity α t = fun x x' ↦ if 0 < t then (wfSimplex K).indicator
      (fun z ↦ ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) t m * wfSliceKernel α m z x') x
      else 0 := by rfl
/-- Pointwise evaluation of `wfTransitionDensity`. -/
@[simp, grind =] lemma wfTransitionDensity_apply {K : ℕ} (α : Fin K → ℝ) (t : ℝ)
    (x x' : EuclideanSpace ℝ (Fin K)) :
    wfTransitionDensity α t x x' = if 0 < t then (wfSimplex K).indicator
      (fun z ↦ ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) t m * wfSliceKernel α m z x') x
      else 0 := by rfl

/-- Evaluation of `wfTransitionDensity` for `0 < t` and `x ∈ wfSimplex K`. -/
lemma wfTransitionDensity_of_mem {K : ℕ} (α : Fin K → ℝ) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) (x' : EuclideanSpace ℝ (Fin K)) :
    wfTransitionDensity α t x x' =
      ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) t m * wfSliceKernel α m x x' := by
  rw [wfTransitionDensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
    Set.indicator_of_mem hx]

/-- Summability of the transition density expansion `∑' m, d_m(t) * K_m(x, x')`. -/
lemma summable_kingmanEntranceProb_mul_wfSliceKernel {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K)
    (x' : EuclideanSpace ℝ (Fin K)) :
    Summable fun m : ℕ ↦ kingmanEntranceProb (∑ i, α i) t m * wfSliceKernel α m x x' := by
  set θ : ℝ := ∑ i, α i; set R : ℕ := Nat.ceil θ
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  let C₀ : ℝ := (∏ i, min 1 (α i))⁻¹ * wfDirichletDensity α x'
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (kingmanEntranceProb_nonneg θ t m) (wfSliceKernel_nonneg hα m hx x'))
    (fun m ↦ (mul_le_mul_of_nonneg_left (wfSliceKernel_le_mul_wfDirichletDensity hα m hx x')
      (kingmanEntranceProb_nonneg θ t m)).trans (le_of_eq (by simp only [C₀]; ring)))
    ((summable_kingmanEntranceProb_mul_pow hθ ht R (R + K)).mul_right C₀)

/-- Integrability of `x' ↦ wfTransitionDensity α t x x'` with respect to `wfBaseMeasure K`. -/
lemma integrable_wfTransitionDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) :
    Integrable (fun x' ↦ wfTransitionDensity α t x x') (wfBaseMeasure K) := by
  set θ : ℝ := ∑ i, α i; set R : ℕ := Nat.ceil θ
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  let A : ℝ := (∏ i, min 1 (α i))⁻¹
  let B : ℝ := ∑' m : ℕ, kingmanEntranceProb θ t m * ((m + R : ℕ) : ℝ) ^ (R + K)
  have hmeas : Measurable fun x' ↦ wfTransitionDensity α t x x' :=
    (show (fun x' ↦ wfTransitionDensity α t x x') =
        fun x' ↦ ∑' m : ℕ, kingmanEntranceProb θ t m * wfSliceKernel α m x x' from
      funext fun x' ↦ wfTransitionDensity_of_mem α ht hx x') ▸
      Measurable.tsum fun m ↦ measurable_const.mul
        ((measurable_wfSliceKernel α m).comp (measurable_const.prodMk measurable_id))
  refine ((integrable_wfDirichletDensity hα).const_mul (A * B)).mono
    hmeas.aestronglyMeasurable (ae_of_all _ fun x' ↦ ?_)
  have hnonneg : 0 ≤ wfTransitionDensity α t x x' := by
    rw [wfTransitionDensity_of_mem α ht hx x']
    exact tsum_nonneg fun m ↦ mul_nonneg (kingmanEntranceProb_nonneg θ t m)
      (wfSliceKernel_nonneg hα m hx x')
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, wfTransitionDensity_of_mem α ht hx x']
  have hsum := (summable_kingmanEntranceProb_mul_wfSliceKernel hα ht hx x').tsum_le_tsum
    (fun m ↦ (mul_le_mul_of_nonneg_left (wfSliceKernel_le_mul_wfDirichletDensity hα m hx x')
      (kingmanEntranceProb_nonneg θ t m)).trans (le_of_eq (by simp only [A]; ring)))
    ((summable_kingmanEntranceProb_mul_pow hθ ht R (R + K)).mul_right
      (A * wfDirichletDensity α x'))
  rw [tsum_mul_right] at hsum
  exact (hsum.trans (le_of_eq (by simp only [B]; ring))).trans (le_abs_self _)

/-- Unit total integral of `wfTransitionDensity α t x` for $t > 0$ and $x \in \Delta_{K-1}$. -/
theorem integral_wfTransitionDensity_eq_one {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) :
    ∫ x', wfTransitionDensity α t x x' ∂wfBaseMeasure K = 1 := by
  set θ : ℝ := ∑ i, α i
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  simp_rw [wfTransitionDensity_of_mem α ht hx]
  have hint_m : ∀ m : ℕ, Integrable (fun x' ↦
      kingmanEntranceProb θ t m * wfSliceKernel α m x x') (wfBaseMeasure K) := fun m ↦ by
    simp_rw [wfSliceKernel_apply, Finset.mul_sum]
    refine MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_
    simpa [mul_assoc] using (integrable_wfDirichletDensity (K := K) (α := fun i ↦ α i + (k i : ℝ))
      (fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).const_mul
      (kingmanEntranceProb θ t m * ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i))
  have hint_eq : ∀ m : ℕ, (∫ x', ‖kingmanEntranceProb θ t m * wfSliceKernel α m x x'‖
      ∂wfBaseMeasure K) = kingmanEntranceProb θ t m := fun m ↦ by
    have hnn : ∀ x', ‖kingmanEntranceProb θ t m * wfSliceKernel α m x x'‖ =
        kingmanEntranceProb θ t m * wfSliceKernel α m x x' := fun x' ↦
      Real.norm_of_nonneg (mul_nonneg (kingmanEntranceProb_nonneg θ t m)
        (wfSliceKernel_nonneg hα m hx x'))
    simp_rw [hnn, integral_const_mul, integral_wfSliceKernel_eq_one hα m hx, mul_one]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_m
    (by simp_rw [hint_eq]; exact summable_kingmanEntranceProb hθ ht)]
  refine (tsum_congr fun m ↦ ?_).trans (tsum_kingmanEntranceProb hθ ht)
  rw [integral_const_mul, integral_wfSliceKernel_eq_one hα m hx, mul_one]

/-- **Reversible Markov signal density for Wright–Fisher**: `wfDirichletDensity α` and
`wfTransitionDensity α` form a reversible Markov signal density with respect to `wfBaseMeasure K`
on `wfSimplex K`. -/
theorem wf_isReversibleSignalDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) :
    IsReversibleSignalDensity (wfBaseMeasure K) (wfSimplex K)
      (wfDirichletDensity α) (wfTransitionDensity α) where
  measurable_dom := measurableSet_wfSimplex K
  measurable_pi := measurable_wfDirichletDensity α
  nonneg_pi := wfDirichletDensity_nonneg hα
  pi_eq_zero_of_notMem := fun _ hx ↦ wfDirichletDensity_eq_zero_of_notMem α hx
  integrable_pi := integrable_wfDirichletDensity hα
  integral_pi := integral_wfDirichletDensity hα
  measurable_trans t ht := by
    have hfun : Function.uncurry (wfTransitionDensity α t) =
        (wfSimplex K ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin K)))).indicator
          (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
            ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) t m * wfSliceKernel α m p.1 p.2) := by
      ext ⟨x, x'⟩; by_cases hx : x ∈ wfSimplex K
      · rw [Function.uncurry_apply_pair, wfTransitionDensity_of_mem α ht hx x',
          Set.indicator_of_mem (Set.mk_mem_prod hx (Set.mem_univ x'))]
      · simp [wfTransitionDensity_apply, ht, hx]
    rw [hfun]
    exact (Measurable.tsum fun m ↦ measurable_const.mul (measurable_wfSliceKernel α m)).indicator
      ((measurableSet_wfSimplex K).prod MeasurableSet.univ)
  nonneg_trans t ht x x' := by
    by_cases hx : x ∈ wfSimplex K
    · rw [wfTransitionDensity_of_mem α ht hx x']
      exact tsum_nonneg fun m ↦ mul_nonneg (kingmanEntranceProb_nonneg (∑ i, α i) t m)
        (wfSliceKernel_nonneg hα m hx x')
    · simp [wfTransitionDensity_apply, ht, hx]
  trans_eq_zero_of_notMem t ht x x' hx' := by
    by_cases hx : x ∈ wfSimplex K
    · rw [wfTransitionDensity_of_mem α ht hx x']
      simp_rw [wfSliceKernel_eq_zero_of_notMem α _ hx', mul_zero, tsum_zero]
    · simp [wfTransitionDensity_apply, ht, hx]
  integrable_trans t ht x hx := integrable_wfTransitionDensity hα ht hx
  integral_trans t ht x hx := integral_wfTransitionDensity_eq_one hα ht hx
  reversible t ht x hx x' hx' := by
    rw [wfTransitionDensity_of_mem α ht hx x', wfTransitionDensity_of_mem α ht hx' x,
      ← (summable_kingmanEntranceProb_mul_wfSliceKernel hα ht hx x').tsum_mul_left
        (wfDirichletDensity α x),
      ← (summable_kingmanEntranceProb_mul_wfSliceKernel hα ht hx' x).tsum_mul_left
        (wfDirichletDensity α x')]
    refine tsum_congr fun m ↦ ?_
    rw [← mul_assoc, mul_comm (wfDirichletDensity α x) _, mul_assoc,
      wfSliceKernel_symm_mul_dirichlet hα m x x']; ring

end WFTransitionAndReversibility

end Papers.arxiv_2310_00599

end
