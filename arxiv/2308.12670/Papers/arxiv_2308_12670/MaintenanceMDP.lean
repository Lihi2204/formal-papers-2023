module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Geert-Jan van
   Houtum, "Optimal data pooling for shared learning in maintenance operations",
   arXiv:2308.12670 (v2), https://arxiv.org/abs/2308.12670v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2308_12670.BayesianModel

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bayesian Markov Decision Process Formulation and Decomposition (`arXiv:2308.12670v2`)

Formalizes Section 3 (`\label{poolingMDP}`, Theorem 1 `\label{decomposition}`, Remark 1) and
Equation `\label{eq:decomposedAlt}` of Collin Drent, Melvin Drent, and Geert-Jan van Houtum,
*Optimal data pooling for shared learning in maintenance operations* (`arXiv:2308.12670v2`,
`paper.tex`):

* `cbmActionSet`, `cbmJointActionSet`, `cbmFailureInd`, `cbmUnitDirectCost`, `cbmDirectCost`,
  `cbmUnitTerminalCost`, `cbmTerminalCost`, `cbmPostState`: action spaces, indicators, costs,
  and post-maintenance states.
* `cbmValue`, `cbmAltValue`: $N$-system value $V^N_t(\mathbf{x}, k)$ and
  alternative value $\tilde{V}^{N, i}_t(x, k)$, with terminal, Bellman,
  piecewise, threshold-constancy, and integrability properties.
* `bayesianMdpValue`, `bayesianMdpAltValue`, `bayesianMdp_decomposition_of_coord_complement`:
  **Remark 1** abstract conjugate-pair decomposition for $\mathbb{N}$-valued predictive laws.
* `cbmValue_eq_sum_cbmAltValue`, `exists_optimal_cbmJointAction`: **Theorem 1** and optimal
  joint action attainment.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2308_12670

/-! ### Action Sets, Failure Indicators, Costs, and Post-Maintenance States -/

/-- Admissible single-system action set $\mathcal{A}_i(x)$: $\{0, 1\}$ if $x < \xi$ and $\{1\}$
if $x \ge \xi$. -/
def cbmActionSet (ξ x : ℕ) : Finset ℕ := if x < ξ then {0, 1} else {1}

/-- Definitional equation for `cbmActionSet`. -/
theorem cbmActionSet_def (ξ x : ℕ) : cbmActionSet ξ x = if x < ξ then {0, 1} else {1} := rfl

/-- Replacement action `1` is always admissible in `cbmActionSet ξ x`. -/
theorem one_mem_cbmActionSet (ξ x : ℕ) : 1 ∈ cbmActionSet ξ x := by
  rw [cbmActionSet_def]; split_ifs <;> simp

/-- `cbmActionSet ξ x` is always nonempty. -/
theorem cbmActionSet_nonempty (ξ x : ℕ) : (cbmActionSet ξ x).Nonempty :=
  ⟨1, one_mem_cbmActionSet ξ x⟩

/-- Membership characterization for `cbmActionSet ξ x`. -/
@[simp] theorem mem_cbmActionSet (ξ x a : ℕ) :
    a ∈ cbmActionSet ξ x ↔ (x < ξ ∧ a = 0) ∨ a = 1 := by
  rw [cbmActionSet_def]; split_ifs with h <;> simp [h]

/-- Admissible joint maintenance action set $\mathcal{A}(\mathbf{x}) = \prod_{i=1}^N
\mathcal{A}_i(x_i)$. -/
def cbmJointActionSet {N : ℕ} (ξ x : Fin N → ℕ) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun i ↦ cbmActionSet (ξ i) (x i)

/-- Definitional equation for `cbmJointActionSet`. -/
theorem cbmJointActionSet_def {N : ℕ} (ξ x : Fin N → ℕ) :
    cbmJointActionSet ξ x = Fintype.piFinset fun i ↦ cbmActionSet (ξ i) (x i) := rfl

/-- `cbmJointActionSet ξ x` is always nonempty. -/
theorem cbmJointActionSet_nonempty {N : ℕ} (ξ x : Fin N → ℕ) : (cbmJointActionSet ξ x).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun i ↦ cbmActionSet_nonempty (ξ i) (x i)

/-- Componentwise membership characterization for `cbmJointActionSet ξ x`. -/
theorem mem_cbmJointActionSet_pi {N : ℕ} (ξ x a : Fin N → ℕ) :
    a ∈ cbmJointActionSet ξ x ↔ ∀ i : Fin N, a i ∈ cbmActionSet (ξ i) (x i) :=
  Fintype.mem_piFinset

/-- Expanded membership characterization for `cbmJointActionSet ξ x`. -/
@[simp] theorem mem_cbmJointActionSet {N : ℕ} (ξ x a : Fin N → ℕ) :
    a ∈ cbmJointActionSet ξ x ↔ ∀ i : Fin N, (x i < ξ i ∧ a i = 0) ∨ a i = 1 := by
  simp [cbmJointActionSet_def]

/-- Failure indicator $\mathbb{I}_i(x)$: $0$ if $x < \xi$ (operating) and $1$ if $x \ge \xi$
(failed). -/
def cbmFailureInd (ξ x : ℕ) : ℝ := if x < ξ then 0 else 1

/-- Definitional equation for `cbmFailureInd`. -/
theorem cbmFailureInd_def (ξ x : ℕ) : cbmFailureInd ξ x = if x < ξ then 0 else 1 := rfl

/-- When $x < \xi$, `cbmFailureInd ξ x` equals $0$. -/
@[simp] theorem cbmFailureInd_of_lt {ξ x : ℕ} (hx : x < ξ) : cbmFailureInd ξ x = 0 := by
  simp [cbmFailureInd_def, hx]

/-- When $\xi \le x$, `cbmFailureInd ξ x` equals $1$. -/
@[simp] theorem cbmFailureInd_of_le {ξ x : ℕ} (hx : ξ ≤ x) : cbmFailureInd ξ x = 1 := by
  simp [cbmFailureInd_def, hx]

/-- Single-system direct cost $C_i(x, a) = a (1 - \mathbb{I}_i(x)) c_p + \mathbb{I}_i(x) c_u$. -/
def cbmUnitDirectCost (ξ : ℕ) (c_p c_u : ℝ) (x a : ℕ) : ℝ :=
  (a : ℝ) * (1 - cbmFailureInd ξ x) * c_p + cbmFailureInd ξ x * c_u

/-- Definitional equation for `cbmUnitDirectCost`. -/
theorem cbmUnitDirectCost_def (ξ : ℕ) (c_p c_u : ℝ) (x a : ℕ) :
    cbmUnitDirectCost ξ c_p c_u x a =
      (a : ℝ) * (1 - cbmFailureInd ξ x) * c_p + cbmFailureInd ξ x * c_u := rfl

/-- Direct cost when operating ($x < \xi$) and no action is taken ($a = 0$). -/
@[simp] theorem cbmUnitDirectCost_zero_of_lt {ξ : ℕ} (c_p c_u : ℝ) {x : ℕ} (hx : x < ξ) :
    cbmUnitDirectCost ξ c_p c_u x 0 = 0 := by simp [cbmUnitDirectCost_def, hx]

/-- Direct cost when operating ($x < \xi$) and preventive replacement is chosen ($a = 1$). -/
@[simp] theorem cbmUnitDirectCost_one_of_lt {ξ : ℕ} (c_p c_u : ℝ) {x : ℕ} (hx : x < ξ) :
    cbmUnitDirectCost ξ c_p c_u x 1 = c_p := by simp [cbmUnitDirectCost_def, hx]

/-- Direct cost when failed ($\xi \le x$): corrective replacement incurs $c_u$. -/
@[simp] theorem cbmUnitDirectCost_of_le {ξ : ℕ} (c_p c_u : ℝ) {x : ℕ} (hx : ξ ≤ x) (a : ℕ) :
    cbmUnitDirectCost ξ c_p c_u x a = c_u := by simp [cbmUnitDirectCost_def, hx]

/-- Total direct maintenance cost $C(\mathbf{x}, \mathbf{a}) = \sum_{i=1}^N C_i(x_i, a_i)$. -/
def cbmDirectCost {N : ℕ} (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ) (x a : Fin N → ℕ) : ℝ :=
  ∑ i : Fin N, cbmUnitDirectCost (ξ i) (c_p i) (c_u i) (x i) (a i)

/-- Definitional equation for `cbmDirectCost`. -/
theorem cbmDirectCost_def {N : ℕ} (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ) (x a : Fin N → ℕ) :
    cbmDirectCost ξ c_p c_u x a =
      ∑ i : Fin N, cbmUnitDirectCost (ξ i) (c_p i) (c_u i) (x i) (a i) := rfl

/-- Expanded sum formula for `cbmDirectCost` matching Equation `\label{directcost}`. -/
theorem cbmDirectCost_eq_sum {N : ℕ} (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ) (x a : Fin N → ℕ) :
    cbmDirectCost ξ c_p c_u x a = ∑ i : Fin N,
      ((a i : ℝ) * (1 - cbmFailureInd (ξ i) (x i)) * c_p i +
        cbmFailureInd (ξ i) (x i) * c_u i) := rfl

/-- Single-system terminal cost $C_i(x) = \mathbb{I}_i(x) c_u$ at decision epoch $T$. -/
def cbmUnitTerminalCost (ξ : ℕ) (c_u : ℝ) (x : ℕ) : ℝ := cbmFailureInd ξ x * c_u

/-- Definitional equation for `cbmUnitTerminalCost`. -/
theorem cbmUnitTerminalCost_def (ξ : ℕ) (c_u : ℝ) (x : ℕ) :
    cbmUnitTerminalCost ξ c_u x = cbmFailureInd ξ x * c_u := rfl

/-- Terminal cost for a non-failed component ($x < \xi$) is $0$. -/
@[simp] theorem cbmUnitTerminalCost_of_lt {ξ : ℕ} (c_u : ℝ) {x : ℕ} (hx : x < ξ) :
    cbmUnitTerminalCost ξ c_u x = 0 := by simp [cbmUnitTerminalCost_def, hx]

/-- Terminal cost for a failed component ($\xi \le x$) is $c_u$. -/
@[simp] theorem cbmUnitTerminalCost_of_le {ξ : ℕ} (c_u : ℝ) {x : ℕ} (hx : ξ ≤ x) :
    cbmUnitTerminalCost ξ c_u x = c_u := by simp [cbmUnitTerminalCost_def, hx]

/-- Total terminal cost $C(\mathbf{x}) = \sum_{i=1}^N \mathbb{I}_i(x_i) c_u^i$ at epoch $T$. -/
def cbmTerminalCost {N : ℕ} (ξ : Fin N → ℕ) (c_u : Fin N → ℝ) (x : Fin N → ℕ) : ℝ :=
  ∑ i : Fin N, cbmUnitTerminalCost (ξ i) (c_u i) (x i)

/-- Definitional equation for `cbmTerminalCost`. -/
theorem cbmTerminalCost_def {N : ℕ} (ξ : Fin N → ℕ) (c_u : Fin N → ℝ) (x : Fin N → ℕ) :
    cbmTerminalCost ξ c_u x = ∑ i : Fin N, cbmUnitTerminalCost (ξ i) (c_u i) (x i) := rfl

/-- Post-maintenance deterioration level $x'_i$: $x$ if $a = 0$,
and $0$ otherwise. -/
def cbmPostState (x a : ℕ) : ℕ := if a = 0 then x else 0

/-- Definitional equation for `cbmPostState`. -/
theorem cbmPostState_def (x a : ℕ) : cbmPostState x a = if a = 0 then x else 0 := rfl

/-- Post-maintenance state when no action is taken ($a = 0$). -/
@[simp] theorem cbmPostState_zero (x : ℕ) : cbmPostState x 0 = x := rfl

/-- Post-maintenance state when maintenance is performed ($a = 1$). -/
@[simp] theorem cbmPostState_one (x : ℕ) : cbmPostState x 1 = 0 := rfl

/-- Multiplicative form $x'_i = x_i \cdot (1 - a_i)$ in $\mathbb{N}$ matching Equation
`\label{decomposedMPD}`. -/
theorem cbmPostState_eq_mul (x a : ℕ) : cbmPostState x a = x * (1 - a) := by
  cases a <;> simp [cbmPostState_def]

/-! ### Original and Alternative MDP Value Functions and Bellman Equations -/

private lemma nat_rec_sub_succ {α : Type*} (f0 : α) (fstep : ℕ → α → α) {T t : ℕ} (ht : t < T) :
    Nat.rec f0 fstep (T - t) = fstep (T - (t + 1)) (Nat.rec f0 fstep (T - (t + 1))) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [hsub]

/-- Value function $V^N_t(\mathbf{x}, k)$ of the $N$-system Bayesian
condition-based maintenance MDP, defined via backward recursion on `T - t` using `Finset.inf'`. -/
def cbmValue (prior : GammaPrior) (N T : ℕ) (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ)
    (t : ℕ) (x : Fin N → ℕ) (k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ ↦ (Fin N → ℕ) → ℕ → ℝ) (fun x _ ↦ cbmTerminalCost ξ c_u x)
    (fun r ih x k ↦ (cbmJointActionSet ξ x).inf' (cbmJointActionSet_nonempty ξ x) fun a ↦
      cbmDirectCost ξ c_p c_u x a + ∫ z : Fin N → ℕ,
        ih (fun i ↦ cbmPostState (x i) (a i) + z i) (k + ∑ i : Fin N, z i)
        ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N (T - (r + 1)) k))
    (T - t) x k

/-- Definitional equation for `cbmValue`. -/
theorem cbmValue_def (prior : GammaPrior) (N T : ℕ) (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ)
    (t : ℕ) (x : Fin N → ℕ) (k : ℕ) :
    cbmValue prior N T ξ c_p c_u t x k =
      Nat.rec (motive := fun _ ↦ (Fin N → ℕ) → ℕ → ℝ) (fun x _ ↦ cbmTerminalCost ξ c_u x)
        (fun r ih x k ↦ (cbmJointActionSet ξ x).inf' (cbmJointActionSet_nonempty ξ x) fun a ↦
          cbmDirectCost ξ c_p c_u x a + ∫ z : Fin N → ℕ,
            ih (fun i ↦ cbmPostState (x i) (a i) + z i) (k + ∑ i : Fin N, z i)
            ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N (T - (r + 1)) k))
        (T - t) x k := rfl

/-- Terminal value equation $V^N_T(\mathbf{x}, k) = C(\mathbf{x})$ at decision epoch $T$. -/
@[simp] theorem cbmValue_self (prior : GammaPrior) (N T : ℕ) (ξ : Fin N → ℕ)
    (c_p c_u : Fin N → ℝ) (x : Fin N → ℕ) (k : ℕ) :
    cbmValue prior N T ξ c_p c_u T x k = cbmTerminalCost ξ c_u x := by
  rw [cbmValue_def, Nat.sub_self]; rfl

/-- Terminal value equation $V^N_t(\mathbf{x}, k) = C(\mathbf{x})$ for any $t \ge T$. -/
theorem cbmValue_of_le (prior : GammaPrior) (N T : ℕ) (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ)
    {t : ℕ} (ht : T ≤ t) (x : Fin N → ℕ) (k : ℕ) :
    cbmValue prior N T ξ c_p c_u t x k = cbmTerminalCost ξ c_u x := by
  rw [cbmValue_def, Nat.sub_eq_zero_of_le ht]; rfl

/-- Recursive Bellman optimality equation for $V^N_t(\mathbf{x}, k)$ at
any decision epoch $t < T$. -/
theorem cbmValue_succ_of_lt (prior : GammaPrior) (N T : ℕ) (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ)
    {t : ℕ} (ht : t < T) (x : Fin N → ℕ) (k : ℕ) :
    cbmValue prior N T ξ c_p c_u t x k =
      (cbmJointActionSet ξ x).inf' (cbmJointActionSet_nonempty ξ x) fun a ↦
        cbmDirectCost ξ c_p c_u x a + ∫ z : Fin N → ℕ, cbmValue prior N T ξ c_p c_u (t + 1)
          (fun i ↦ cbmPostState (x i) (a i) + z i) (k + ∑ i : Fin N, z i)
          ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k) := by
  have htime : T - ((T - (t + 1)) + 1) = t := by omega
  rw [cbmValue_def, nat_rec_sub_succ _ _ ht]; simp only [htime]; rfl

/-- Single-system alternative MDP value function $\tilde{V}^{N, i}_t(x, k)$, defined via
backward recursion on `T - t` using `Finset.inf'`. -/
def cbmAltValue (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t x k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℝ) (fun x _ ↦ cbmUnitTerminalCost ξ c_u x)
    (fun r ih x k ↦ (cbmActionSet ξ x).inf' (cbmActionSet_nonempty ξ x) fun a ↦
      cbmUnitDirectCost ξ c_p c_u x a +
        ∫ zk : ℕ × ℕ, ih (cbmPostState x a + zk.1) (k + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N (T - (r + 1)) k).prod
            (complementPosteriorPredictiveMeasure prior N (T - (r + 1)) k))) (T - t) x k

/-- Definitional equation for `cbmAltValue`. -/
theorem cbmAltValue_def (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t x k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u t x k =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℝ) (fun x _ ↦ cbmUnitTerminalCost ξ c_u x)
        (fun r ih x k ↦ (cbmActionSet ξ x).inf' (cbmActionSet_nonempty ξ x) fun a ↦
          cbmUnitDirectCost ξ c_p c_u x a + ∫ zk : ℕ × ℕ,
            ih (cbmPostState x a + zk.1) (k + zk.1 + zk.2)
            ∂((posteriorPredictiveMeasure prior N (T - (r + 1)) k).prod
              (complementPosteriorPredictiveMeasure prior N (T - (r + 1)) k)))
        (T - t) x k := rfl

/-- Terminal value equation $\tilde{V}^{N, i}_T(x, k) = C_i(x)$ at decision epoch $T$. -/
@[simp] theorem cbmAltValue_self (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (x k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u T x k = cbmUnitTerminalCost ξ c_u x := by
  rw [cbmAltValue_def, Nat.sub_self]; rfl

/-- Terminal value equation $\tilde{V}^{N, i}_t(x, k) = C_i(x)$ for any $t \ge T$. -/
theorem cbmAltValue_of_le (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    {t : ℕ} (ht : T ≤ t) (x k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u t x k = cbmUnitTerminalCost ξ c_u x := by
  rw [cbmAltValue_def, Nat.sub_eq_zero_of_le ht]; rfl

/-- Recursive Bellman optimality equation for
$\tilde{V}^{N, i}_t(x, k)$ at any decision epoch $t < T$. -/
theorem cbmAltValue_succ_of_lt (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    {t : ℕ} (ht : t < T) (x k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u t x k =
      (cbmActionSet ξ x).inf' (cbmActionSet_nonempty ξ x) fun a ↦
        cbmUnitDirectCost ξ c_p c_u x a + ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1)
          (cbmPostState x a + zk.1) (k + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N t k).prod
            (complementPosteriorPredictiveMeasure prior N t k)) := by
  have htime : T - ((T - (t + 1)) + 1) = t := by omega
  rw [cbmAltValue_def, nat_rec_sub_succ _ _ ht]; simp only [htime]; rfl

/-! ### Piecewise Bellman Formula, Threshold Constancy, and Integrability -/

/-- Piecewise Bellman optimality equation for
$\tilde{V}^{N, i}_t(x, k)$ at any decision epoch $t < T$. -/
theorem cbmAltValue_eq_piecewise (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    {t : ℕ} (ht : t < T) (x k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u t x k =
      if x < ξ then
        min
          (c_p + ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)
            ∂((posteriorPredictiveMeasure prior N t k).prod
              (complementPosteriorPredictiveMeasure prior N t k)))
          (∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) (x + zk.1) (k + zk.1 + zk.2)
            ∂((posteriorPredictiveMeasure prior N t k).prod
              (complementPosteriorPredictiveMeasure prior N t k)))
      else
        c_u + ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N t k).prod
            (complementPosteriorPredictiveMeasure prior N t k)) := by
  rw [cbmAltValue_succ_of_lt prior N T ξ c_p c_u ht x k]
  by_cases hx : x < ξ
  · have hset : cbmActionSet ξ x = {0, 1} := by simp [cbmActionSet_def, hx]
    rw [Finset.inf'_congr (cbmActionSet_nonempty ξ x) hset fun _ _ ↦ rfl,
      Finset.inf'_insert (by exact Finset.singleton_nonempty 1), Finset.inf'_singleton]
    simp [hx, min_comm]
  · have hset : cbmActionSet ξ x = {1} := by simp [cbmActionSet_def, hx]
    rw [Finset.inf'_congr (cbmActionSet_nonempty ξ x) hset fun _ _ ↦ rfl, Finset.inf'_singleton]
    simp [hx, Nat.le_of_not_lt hx]

/-- Above the failure threshold ($\xi \le x_1, x_2$), $\tilde{V}^{N, i}_t(x, k)$ is independent
of $x$ for all $t \le T$. -/
theorem cbmAltValue_eq_of_le (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    {t : ℕ} (ht : t ≤ T) {x₁ x₂ : ℕ} (hx₁ : ξ ≤ x₁) (hx₂ : ξ ≤ x₂) (k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u t x₁ k = cbmAltValue prior N T ξ c_p c_u t x₂ k := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · simp [hx₁, hx₂]
  · rw [cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht_lt x₁ k,
      cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht_lt x₂ k,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp (Nat.not_lt.mpr hx₁),
      ite_eq_right_iff.mpr fun hp ↦ absurd hp (Nat.not_lt.mpr hx₂)]

private lemma abs_cbmUnitDirectCost_le {ξ : ℕ} (c_p c_u : ℝ) {x a : ℕ}
    (ha : a ∈ cbmActionSet ξ x) : |cbmUnitDirectCost ξ c_p c_u x a| ≤ max |c_p| |c_u| := by
  rcases (mem_cbmActionSet ξ x a).mp ha with ⟨hx, rfl⟩ | rfl
  · simp [hx]
  · by_cases hx : x < ξ <;> simp [hx, Nat.le_of_not_lt]

private lemma abs_cbmAltValue_le (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t x k : ℕ) :
    |cbmAltValue prior N T ξ c_p c_u t x k| ≤ ((T - t + 1 : ℕ) : ℝ) * max |c_p| |c_u| := by
  obtain ⟨rem, hrem⟩ : ∃ rem : ℕ, T - t = rem := ⟨T - t, rfl⟩
  induction rem generalizing t x k with
  | zero =>
    rw [cbmAltValue_of_le prior N T ξ c_p c_u (by omega), hrem, zero_add, Nat.cast_one, one_mul]
    by_cases hx : x < ξ <;> simp [hx, Nat.le_of_not_lt]
  | succ r ih =>
    have ht_lt : t < T := by omega
    have hr : T - (t + 1) = r := by omega
    rw [cbmAltValue_succ_of_lt prior N T ξ c_p c_u ht_lt x k]
    set M := max |c_p| |c_u|
    set B := ((r + 1 : ℕ) : ℝ) * M
    have hterm : ∀ a ∈ cbmActionSet ξ x,
        |cbmUnitDirectCost ξ c_p c_u x a + ∫ zk : ℕ × ℕ,
          cbmAltValue prior N T ξ c_p c_u (t + 1) (cbmPostState x a + zk.1) (k + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N t k).prod
            (complementPosteriorPredictiveMeasure prior N t k))| ≤ M + B := by
      intro a ha
      refine (abs_add_le _ _).trans (add_le_add (abs_cbmUnitDirectCost_le c_p c_u ha) ?_)
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_of_norm_le_const (C := B)
        (Filter.Eventually.of_forall fun zk ↦ (Real.norm_eq_abs _).trans_le
          ((ih (t + 1) _ _ hr).trans_eq (by rw [hr])))).trans_eq (by simp [probReal_univ])
    have hle_eq : ((T - t + 1 : ℕ) : ℝ) * M = M + B := by
      rw [hrem]; simp only [B, Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨a₀, ha₀⟩ := cbmActionSet_nonempty ξ x
    exact hle_eq ▸ abs_le.mpr ⟨Finset.le_inf' _ _ fun a ha ↦ (abs_le.mp (hterm a ha)).1,
      (Finset.inf'_le _ ha₀).trans (abs_le.mp (hterm a₀ ha₀)).2⟩

/-- Nonnegativity of $\tilde{V}^{N, i}_t(x, k)$ when maintenance costs $c_p, c_u \ge 0$. -/
theorem cbmAltValue_nonneg (prior : GammaPrior) (N T ξ : ℕ) {c_p c_u : ℝ}
    (hc_p : 0 ≤ c_p) (hc_u : 0 ≤ c_u) (t x k : ℕ) :
    0 ≤ cbmAltValue prior N T ξ c_p c_u t x k := by
  obtain ⟨rem, hrem⟩ : ∃ rem : ℕ, T - t = rem := ⟨T - t, rfl⟩
  induction rem generalizing t x k with
  | zero =>
    rw [cbmAltValue_of_le prior N T ξ c_p c_u (by omega)]
    by_cases hx : x < ξ <;> simp [hx, Nat.le_of_not_lt, hc_u]
  | succ r ih =>
    rw [cbmAltValue_succ_of_lt prior N T ξ c_p c_u (by omega) x k]
    refine Finset.le_inf' _ _ fun a ha ↦ add_nonneg ?_
      (MeasureTheory.integral_nonneg fun zk ↦ ih (t + 1) _ _ (by omega))
    rcases (mem_cbmActionSet ξ x a).mp ha with ⟨hx, rfl⟩ | rfl
    · simp [hx]
    · by_cases hx : x < ξ <;> simp [hx, Nat.le_of_not_lt, hc_p, hc_u]

/-- Linear-in-horizon upper bound $\tilde{V}^{N, i}_t(x, k) \le (T - t + 1) \max(c_p, c_u)$
when $c_p, c_u \ge 0$. -/
theorem cbmAltValue_le (prior : GammaPrior) (N T ξ : ℕ) {c_p c_u : ℝ}
    (hc_p : 0 ≤ c_p) (hc_u : 0 ≤ c_u) (t x k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u t x k ≤ ((T - t + 1 : ℕ) : ℝ) * max c_p c_u := by
  have habs := abs_cbmAltValue_le prior N T ξ c_p c_u t x k
  rw [abs_of_nonneg hc_p, abs_of_nonneg hc_u] at habs
  exact (le_abs_self _).trans habs

/-- Integrability of the shifted alternative value function against the bivariate posterior
predictive product law on $\mathbb{N} \times \mathbb{N}$. -/
theorem integrable_cbmAltValue (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    (t' t x₀ k₀ k : ℕ) :
    MeasureTheory.Integrable
      (fun zk : ℕ × ℕ ↦ cbmAltValue prior N T ξ c_p c_u t' (x₀ + zk.1) (k₀ + zk.1 + zk.2))
      ((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k)) :=
  MeasureTheory.Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (((T - t' + 1 : ℕ) : ℝ) * max |c_p| |c_u|)
    (Filter.Eventually.of_forall fun zk ↦ (Real.norm_eq_abs _).trans_le
      (abs_cbmAltValue_le prior N T ξ c_p c_u t' (x₀ + zk.1) (k₀ + zk.1 + zk.2)))

/-! ### Remark 1: Abstract Conjugate-Pair Bayesian MDP Decomposition -/

private lemma inf'_piFinset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset α) (hS : ∀ i : ι, (S i).Nonempty)
    {H : (Fintype.piFinset S).Nonempty} (g : ι → α → ℝ) :
    (Fintype.piFinset S).inf' H (fun a : ι → α ↦ ∑ i : ι, g i (a i)) =
      ∑ i : ι, (S i).inf' (hS i) (g i) := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦
    Finset.sum_le_sum fun i _ ↦ Finset.inf'_le _ (Fintype.mem_piFinset.mp ha i))
  choose aStar haStar_mem haStar_eq using fun i ↦ Finset.exists_mem_eq_inf' (hS i) (g i)
  exact (Finset.inf'_le _ (Fintype.mem_piFinset.mpr haStar_mem)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ (haStar_eq i).symm)

private lemma integrable_pi_of_coord_sum {N : ℕ} (μ ν : Measure ℕ)
    (hmap : ∀ i : Fin N, (Measure.pi fun _ : Fin N ↦ μ).map
        (fun z : Fin N → ℕ ↦ (z i, ∑ j ∈ Finset.univ.erase i, z j)) = μ.prod ν)
    {g : ℕ → ℕ → ℝ} (i : Fin N)
    (hg : MeasureTheory.Integrable (fun zk : ℕ × ℕ ↦ g zk.1 (zk.1 + zk.2)) (μ.prod ν)) :
    MeasureTheory.Integrable
      (fun z : Fin N → ℕ ↦ g (z i) (∑ j : Fin N, z j)) (Measure.pi fun _ : Fin N ↦ μ) := by
  have hcomp := (MeasureTheory.integrable_map_measure
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable
    (μ := Measure.pi fun _ : Fin N ↦ μ)).mp ((hmap i).symm ▸ hg)
  refine hcomp.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Function.comp_def, ← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)]

private lemma integral_pi_eq_prod_of_coord_sum {N : ℕ} (μ ν : Measure ℕ)
    (hmap : ∀ i : Fin N, (Measure.pi fun _ : Fin N ↦ μ).map
        (fun z : Fin N → ℕ ↦ (z i, ∑ j ∈ Finset.univ.erase i, z j)) = μ.prod ν)
    (g : ℕ → ℕ → ℝ) (i : Fin N) :
    ∫ z : Fin N → ℕ, g (z i) (∑ j : Fin N, z j) ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∫ zk : ℕ × ℕ, g zk.1 (zk.1 + zk.2) ∂(μ.prod ν) := by
  rw [← hmap i, MeasureTheory.integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)]

/-- Joint finite-horizon Bayesian MDP value function with pooled count state $k \in \mathbb{N}$
and general $\mathbb{N}$-valued single-system predictive measures $\mu(t, k)$. -/
def bayesianMdpValue {N : ℕ} {S Act : Type*}
    (actSet : Fin N → S → Finset Act) (hAct : ∀ i s, (actSet i s).Nonempty)
    (directCost : Fin N → ℕ → S → Act → ℕ → ℝ) (termCost : Fin N → S → ℝ)
    (nextState : Fin N → S → Act → ℕ → S) (μ : ℕ → ℕ → Measure ℕ)
    (T t : ℕ) (x : Fin N → S) (k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ ↦ (Fin N → S) → ℕ → ℝ) (fun x _ ↦ ∑ i : Fin N, termCost i (x i))
    (fun r ih x k ↦ (Fintype.piFinset fun i ↦ actSet i (x i)).inf'
      (Fintype.piFinset_nonempty.mpr fun i ↦ hAct i (x i)) fun a ↦
      (∑ i : Fin N, directCost i (T - (r + 1)) (x i) (a i) k) + ∫ z : Fin N → ℕ,
        ih (fun i ↦ nextState i (x i) (a i) (z i)) (k + ∑ i : Fin N, z i)
        ∂(Measure.pi fun _ : Fin N ↦ μ (T - (r + 1)) k)) (T - t) x k

/-- Definitional equation for `bayesianMdpValue`. -/
theorem bayesianMdpValue_def {N : ℕ} {S Act : Type*}
    (actSet : Fin N → S → Finset Act) (hAct : ∀ i s, (actSet i s).Nonempty)
    (directCost : Fin N → ℕ → S → Act → ℕ → ℝ) (termCost : Fin N → S → ℝ)
    (nextState : Fin N → S → Act → ℕ → S) (μ : ℕ → ℕ → Measure ℕ)
    (T t : ℕ) (x : Fin N → S) (k : ℕ) :
    bayesianMdpValue actSet hAct directCost termCost nextState μ T t x k =
      Nat.rec (motive := fun _ ↦ (Fin N → S) → ℕ → ℝ) (fun x _ ↦ ∑ i : Fin N, termCost i (x i))
        (fun r ih x k ↦ (Fintype.piFinset fun i ↦ actSet i (x i)).inf'
          (Fintype.piFinset_nonempty.mpr fun i ↦ hAct i (x i)) fun a ↦
          (∑ i : Fin N, directCost i (T - (r + 1)) (x i) (a i) k) + ∫ z : Fin N → ℕ,
            ih (fun i ↦ nextState i (x i) (a i) (z i)) (k + ∑ i : Fin N, z i)
            ∂(Measure.pi fun _ : Fin N ↦ μ (T - (r + 1)) k)) (T - t) x k := rfl

/-- Single-system decomposed Bayesian MDP value function with pooled count state
$k \in \mathbb{N}$, single-system predictive measures $\mu(t, k)$, and complement predictive
measures $\nu(t, k)$. -/
def bayesianMdpAltValue {S Act : Type*}
    (actSet : S → Finset Act) (hAct : ∀ s, (actSet s).Nonempty)
    (directCost : ℕ → S → Act → ℕ → ℝ) (termCost : S → ℝ)
    (nextState : S → Act → ℕ → S) (μ ν : ℕ → ℕ → Measure ℕ) (T t : ℕ) (s : S) (k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ ↦ S → ℕ → ℝ) (fun s _ ↦ termCost s)
    (fun r ih s k ↦ (actSet s).inf' (hAct s) fun a ↦ directCost (T - (r + 1)) s a k +
      ∫ zk : ℕ × ℕ, ih (nextState s a zk.1) (k + zk.1 + zk.2)
        ∂((μ (T - (r + 1)) k).prod (ν (T - (r + 1)) k)))
    (T - t) s k

/-- Definitional equation for `bayesianMdpAltValue`. -/
theorem bayesianMdpAltValue_def {S Act : Type*}
    (actSet : S → Finset Act) (hAct : ∀ s, (actSet s).Nonempty)
    (directCost : ℕ → S → Act → ℕ → ℝ) (termCost : S → ℝ)
    (nextState : S → Act → ℕ → S) (μ ν : ℕ → ℕ → Measure ℕ) (T t : ℕ) (s : S) (k : ℕ) :
    bayesianMdpAltValue actSet hAct directCost termCost nextState μ ν T t s k =
      Nat.rec (motive := fun _ ↦ S → ℕ → ℝ) (fun s _ ↦ termCost s)
        (fun r ih s k ↦ (actSet s).inf' (hAct s) fun a ↦ directCost (T - (r + 1)) s a k +
          ∫ zk : ℕ × ℕ, ih (nextState s a zk.1) (k + zk.1 + zk.2)
            ∂((μ (T - (r + 1)) k).prod (ν (T - (r + 1)) k)))
        (T - t) s k := rfl

private lemma bayesianMdpValue_succ_of_lt {N : ℕ} {S Act : Type*}
    (actSet : Fin N → S → Finset Act) (hAct : ∀ i s, (actSet i s).Nonempty)
    (directCost : Fin N → ℕ → S → Act → ℕ → ℝ) (termCost : Fin N → S → ℝ)
    (nextState : Fin N → S → Act → ℕ → S) (μ : ℕ → ℕ → Measure ℕ)
    (T : ℕ) {t : ℕ} (ht : t < T) (x : Fin N → S) (k : ℕ) :
    bayesianMdpValue actSet hAct directCost termCost nextState μ T t x k =
      (Fintype.piFinset fun i ↦ actSet i (x i)).inf'
        (Fintype.piFinset_nonempty.mpr fun i ↦ hAct i (x i)) fun a ↦
        (∑ i : Fin N, directCost i t (x i) (a i) k) + ∫ z : Fin N → ℕ,
          bayesianMdpValue actSet hAct directCost termCost nextState μ T (t + 1)
            (fun i ↦ nextState i (x i) (a i) (z i)) (k + ∑ i : Fin N, z i)
          ∂(Measure.pi fun _ : Fin N ↦ μ t k) := by
  have htime : T - ((T - (t + 1)) + 1) = t := by omega
  rw [bayesianMdpValue_def, nat_rec_sub_succ _ _ ht]; simp only [htime]; rfl

private lemma bayesianMdpAltValue_succ_of_lt {S Act : Type*}
    (actSet : S → Finset Act) (hAct : ∀ s, (actSet s).Nonempty)
    (directCost : ℕ → S → Act → ℕ → ℝ) (termCost : S → ℝ)
    (nextState : S → Act → ℕ → S) (μ ν : ℕ → ℕ → Measure ℕ)
    (T : ℕ) {t : ℕ} (ht : t < T) (s : S) (k : ℕ) :
    bayesianMdpAltValue actSet hAct directCost termCost nextState μ ν T t s k =
      (actSet s).inf' (hAct s) fun a ↦ directCost t s a k + ∫ zk : ℕ × ℕ,
        bayesianMdpAltValue actSet hAct directCost termCost nextState μ ν T (t + 1)
          (nextState s a zk.1) (k + zk.1 + zk.2) ∂((μ t k).prod (ν t k)) := by
  have htime : T - ((T - (t + 1)) + 1) = t := by omega
  rw [bayesianMdpAltValue_def, nat_rec_sub_succ _ _ ht]; simp only [htime]; rfl

/-- **Remark 1 (Abstract conjugate-pair MDP decomposition)**: for general $\mathbb{N}$-valued
predictive measures $(\mu, \nu)$ satisfying
`(Measure.pi fun _ : Fin N ↦ μ t k).map (fun z ↦ (z i, ∑ j ∈ Finset.univ.erase i, z j))`
`= (μ t k).prod (ν t k)` and integrability of single-system continuation values, the
$N$-system Bayesian MDP value function decomposes as the sum of the $N$ two-state alternative
MDP value functions for all $t \le T$. -/
theorem bayesianMdp_decomposition_of_coord_complement {N : ℕ} {S Act : Type*}
    (actSet : Fin N → S → Finset Act) (hAct : ∀ i s, (actSet i s).Nonempty)
    (directCost : Fin N → ℕ → S → Act → ℕ → ℝ) (termCost : Fin N → S → ℝ)
    (nextState : Fin N → S → Act → ℕ → S) (μ ν : ℕ → ℕ → Measure ℕ)
    (hmap : ∀ (t k : ℕ) (i : Fin N), (Measure.pi fun _ : Fin N ↦ μ t k).map
        (fun z : Fin N → ℕ ↦ (z i, ∑ j ∈ Finset.univ.erase i, z j)) = (μ t k).prod (ν t k))
    (T : ℕ)
    (hint : ∀ (i : Fin N) (t : ℕ), t < T → ∀ (s : S) (a : Act) (k : ℕ), a ∈ actSet i s →
      MeasureTheory.Integrable (fun zk : ℕ × ℕ ↦ bayesianMdpAltValue (actSet i) (hAct i)
        (directCost i) (termCost i) (nextState i) μ ν T (t + 1)
        (nextState i s a zk.1) (k + zk.1 + zk.2)) ((μ t k).prod (ν t k)))
    {t : ℕ} (ht : t ≤ T) (x : Fin N → S) (k : ℕ) :
    bayesianMdpValue actSet hAct directCost termCost nextState μ T t x k =
      ∑ i : Fin N, bayesianMdpAltValue (actSet i) (hAct i) (directCost i) (termCost i)
        (nextState i) μ ν T t (x i) k := by
  let V : Fin N → ℕ → S → ℕ → ℝ := fun i ↦
    bayesianMdpAltValue (actSet i) (hAct i) (directCost i) (termCost i) (nextState i) μ ν T
  change bayesianMdpValue actSet hAct directCost termCost nextState μ T t x k =
    ∑ i : Fin N, V i t (x i) k
  obtain ⟨rem, hrem⟩ : ∃ rem : ℕ, T - t = rem := ⟨T - t, rfl⟩
  induction rem generalizing t x k with
  | zero =>
    obtain rfl : t = T := le_antisymm ht (Nat.le_of_sub_eq_zero hrem)
    have h0 : bayesianMdpValue actSet hAct directCost termCost nextState μ t t x k =
        ∑ i : Fin N, termCost i (x i) := by rw [bayesianMdpValue_def, Nat.sub_self]; rfl
    refine h0.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp only [V]; rw [bayesianMdpAltValue_def, Nat.sub_self]; rfl
  | succ r ih =>
    have ht_lt : t < T := by omega
    have hr : T - (t + 1) = r := by omega
    rw [bayesianMdpValue_succ_of_lt actSet hAct directCost termCost nextState μ T ht_lt x k]
    let P := Measure.pi fun _ : Fin N ↦ μ t k
    have hobj : ∀ a ∈ Fintype.piFinset (fun i ↦ actSet i (x i)),
        (∑ i : Fin N, directCost i t (x i) (a i) k) + ∫ z : Fin N → ℕ,
          bayesianMdpValue actSet hAct directCost termCost nextState μ T (t + 1)
            (fun i ↦ nextState i (x i) (a i) (z i)) (k + ∑ i : Fin N, z i) ∂P =
        ∑ i : Fin N, (directCost i t (x i) (a i) k + ∫ zk : ℕ × ℕ,
          V i (t + 1) (nextState i (x i) (a i) zk.1) (k + zk.1 + zk.2)
          ∂((μ t k).prod (ν t k))) := by
      intro a ha
      have hcongr : ∫ z : Fin N → ℕ,
            bayesianMdpValue actSet hAct directCost termCost nextState μ T (t + 1)
              (fun i ↦ nextState i (x i) (a i) (z i)) (k + ∑ i : Fin N, z i) ∂P =
          ∑ i : Fin N, ∫ z : Fin N → ℕ,
            V i (t + 1) (nextState i (x i) (a i) (z i)) (k + ∑ j : Fin N, z j) ∂P := by
        refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦
          ih (by omega) _ _ hr)).trans (MeasureTheory.integral_finsetSum _ fun i _ ↦ ?_)
        exact integrable_pi_of_coord_sum (μ t k) (ν t k) (hmap t k)
          (g := fun zi mi ↦ V i (t + 1) (nextState i (x i) (a i) zi) (k + mi)) i
          (by simpa only [V, add_assoc] using
            hint i t ht_lt (x i) (a i) k (Fintype.mem_piFinset.mp ha i))
      rw [hcongr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      simpa only [V, add_assoc] using integral_pi_eq_prod_of_coord_sum (μ t k) (ν t k) (hmap t k)
        (fun zi mi ↦ V i (t + 1) (nextState i (x i) (a i) zi) (k + mi)) i
    refine (Finset.inf'_congr _ rfl hobj).trans ((inf'_piFinset_sum _ (fun i ↦ hAct i (x i))
      fun i a_i ↦ directCost i t (x i) a_i k + ∫ zk : ℕ × ℕ,
        V i (t + 1) (nextState i (x i) a_i zk.1) (k + zk.1 + zk.2)
        ∂((μ t k).prod (ν t k))).trans ?_)
    exact Finset.sum_congr rfl fun i _ ↦ (bayesianMdpAltValue_succ_of_lt (actSet i) (hAct i)
      (directCost i) (termCost i) (nextState i) μ ν T ht_lt (x i) k).symm

/-! ### Theorem 1: CBM MDP Decomposition and Joint Value Integrability -/

/-- **Theorem 1**: For every decision epoch $t \in \{0, 1, \ldots, T\}$,
state $\mathbf{x} \in \mathbb{N}^N$, and cumulative increment count $k \in \mathbb{N}$,
$$V^N_t(\mathbf{x}, k) = \sum_{i \in \mathcal{N}} \tilde{V}^{N, i}_t(x_i, k).$$ -/
theorem cbmValue_eq_sum_cbmAltValue (prior : GammaPrior) (N T : ℕ)
    (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ) {t : ℕ} (ht : t ≤ T) (x : Fin N → ℕ) (k : ℕ) :
    cbmValue prior N T ξ c_p c_u t x k =
      ∑ i : Fin N, cbmAltValue prior N T (ξ i) (c_p i) (c_u i) t (x i) k :=
  bayesianMdp_decomposition_of_coord_complement
    (fun i x ↦ cbmActionSet (ξ i) x) (fun i x ↦ cbmActionSet_nonempty (ξ i) x)
    (fun i _ x a _ ↦ cbmUnitDirectCost (ξ i) (c_p i) (c_u i) x a)
    (fun i x ↦ cbmUnitTerminalCost (ξ i) (c_u i) x) (fun _ x a z ↦ cbmPostState x a + z)
    (fun t k ↦ posteriorPredictiveMeasure prior N t k)
    (fun t k ↦ complementPosteriorPredictiveMeasure prior N t k)
    (fun t k i ↦ map_coord_and_sum_erase_pi_posteriorPredictiveMeasure prior N t k i) T
    (fun i t _ x a k _ ↦
      integrable_cbmAltValue prior N T (ξ i) (c_p i) (c_u i) (t + 1) t (cbmPostState x a) k k)
    ht x k

/-- Integrability of the shifted joint value function against the $N$-fold i.i.d. posterior
predictive product measure on `Fin N → ℕ`. -/
theorem integrable_cbmValue (prior : GammaPrior) (N T : ℕ) (ξ : Fin N → ℕ)
    (c_p c_u : Fin N → ℝ) (t' t : ℕ) (x₀ : Fin N → ℕ) (k₀ k : ℕ) :
    MeasureTheory.Integrable (fun z : Fin N → ℕ ↦
        cbmValue prior N T ξ c_p c_u t' (fun i ↦ x₀ i + z i) (k₀ + ∑ i : Fin N, z i))
      (Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k) := by
  have hdecom : ∀ z : Fin N → ℕ,
      cbmValue prior N T ξ c_p c_u t' (fun i ↦ x₀ i + z i) (k₀ + ∑ i : Fin N, z i) =
        ∑ i : Fin N, cbmAltValue prior N T (ξ i) (c_p i) (c_u i) t'
          (x₀ i + z i) (k₀ + ∑ j : Fin N, z j) := fun z ↦ by
    by_cases ht' : t' ≤ T
    · exact cbmValue_eq_sum_cbmAltValue prior N T ξ c_p c_u ht' _ _
    · have hle : T ≤ t' := Nat.le_of_not_ge ht'
      simp [cbmValue_of_le prior N T ξ c_p c_u hle,
        cbmAltValue_of_le prior N T _ _ _ hle, cbmTerminalCost_def]
  simp_rw [hdecom]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (((T - t' + 1 : ℕ) : ℝ) * max |c_p i| |c_u i|) (Filter.Eventually.of_forall fun z ↦
        (Real.norm_eq_abs _).trans_le (abs_cbmAltValue_le prior N T (ξ i) (c_p i) (c_u i) t'
          (x₀ i + z i) (k₀ + ∑ j : Fin N, z j)))

/-- Existence and attainment of an optimal joint maintenance action
$\mathbf{a}^* \in \mathcal{A}(\mathbf{x})$ achieving $V^N_t(\mathbf{x}, k)$ at any decision
epoch $t < T$. -/
theorem exists_optimal_cbmJointAction (prior : GammaPrior) (N T : ℕ)
    (ξ : Fin N → ℕ) (c_p c_u : Fin N → ℝ) {t : ℕ} (ht : t < T) (x : Fin N → ℕ) (k : ℕ) :
    ∃ a ∈ cbmJointActionSet ξ x, cbmDirectCost ξ c_p c_u x a +
        ∫ z : Fin N → ℕ, cbmValue prior N T ξ c_p c_u (t + 1)
          (fun i ↦ cbmPostState (x i) (a i) + z i) (k + ∑ i : Fin N, z i)
          ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k) =
        cbmValue prior N T ξ c_p c_u t x k := by
  rw [cbmValue_succ_of_lt prior N T ξ c_p c_u ht x k]
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' (cbmJointActionSet_nonempty ξ x) fun a ↦
    cbmDirectCost ξ c_p c_u x a + ∫ z : Fin N → ℕ, cbmValue prior N T ξ c_p c_u (t + 1)
      (fun i ↦ cbmPostState (x i) (a i) + z i) (k + ∑ i : Fin N, z i)
      ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k)
  exact ⟨a, ha, heq.symm⟩

end Papers.arxiv_2308_12670

end
