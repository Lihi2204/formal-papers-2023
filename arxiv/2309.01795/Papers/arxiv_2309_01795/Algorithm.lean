module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Zhang, Jiang Hu, Mikael Johansson,
   "Composite federated learning with heterogeneous data", arXiv:2309.01795 (v1),
   https://arxiv.org/abs/2309.01795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Composite Federated Learning Algorithm and Algebraic Reformulations

Problem setup, Algorithm 1, the decoupled client-drift reformulation
(`\label{eqn:illustration}`, Appendix `\label{app:prf-illustration}`), the Lyapunov potential,
and the single-worker fixed-point property at an optimal solution
(`\label{app:line 11}`, Algorithm `\label{alg-fl-appendix}`) from
Jiaojiao Zhang, Jiang Hu, and Mikael Johansson,
*Composite federated learning with heterogeneous data*, `arXiv:2309.01795v1`.

## Main declarations

* `Papers.arxiv_2309_01795.avgObj`, `Papers.arxiv_2309_01795.avgGrad`,
  `Papers.arxiv_2309_01795.avgVec`: finite-worker averages over `Fin n`.
* `Papers.arxiv_2309_01795.tEta`, `Papers.arxiv_2309_01795.tEtaNNReal`,
  `Papers.arxiv_2309_01795.localStepNNReal`: effective server step size
  $\tilde{\eta} = \eta \eta_g \tau$ and local proximal scaling $(t+1)\eta$.
* `Papers.arxiv_2309_01795.xBarSeq`, `Papers.arxiv_2309_01795.corrSeq`,
  `Papers.arxiv_2309_01795.preProxGlobal`, `Papers.arxiv_2309_01795.zHatSeq`,
  `Papers.arxiv_2309_01795.zSeq`, `Papers.arxiv_2309_01795.algOutput`:
  iterates and final output of Algorithm 1.
* `Papers.arxiv_2309_01795.sum_correction_eq_zero`,
  `Papers.arxiv_2309_01795.xBar_succ_eq_sub_avg_grad`,
  `Papers.arxiv_2309_01795.corrSeq_succ_eq`,
  `Papers.arxiv_2309_01795.zHat_succ_illustration`: Appendix `\label{app:prf-illustration}`
  derivation of `\label{eqn:illustration}` from `\label{eqn:compact}`.
* `Papers.arxiv_2309_01795.lambdaVec`, `Papers.arxiv_2309_01795.lyapunovOmega`,
  `Papers.arxiv_2309_01795.lambdaVec_succ_eq_sum`: composite direction discrepancy and
  Lyapunov function `\label{eq:def-Lyapunov}`.
* `Papers.arxiv_2309_01795.single_worker_tau_two_fixedPoint`: Appendix `\label{app:line 11}`
  optimal fixed-point invariance for $n = 1$, $\tau = 2$.

## Source correspondence

* Section 1: `avgObj`, `avgGrad`.
* Section 2: `tEta`, `tEtaNNReal`,
  `localStepNNReal`, `xBarSeq`, `corrSeq`, `preProxGlobal`, `zHatSeq`, `zSeq`, `algOutput`.
* Section 3: `lambdaVec`, `lyapunovOmega`.
* Appendix `\label{app:prf-illustration}` (`\label{eqn:compact}`–`\label{eq-tau-10}`):
  `sum_correction_eq_zero`, `xBar_succ_eq_sub_avg_grad`, `corrSeq_succ_eq`,
  `zHat_succ_illustration`, `lambdaVec_succ_eq_sum`.
* Appendix `\label{app:line 11}`:
  `single_worker_tau_two_fixedPoint`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2309_01795

section Averages

/-- Average objective $f(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$. -/
def avgObj {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (x : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Defining formula for `avgObj`. -/
theorem avgObj_def {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (x : H) :
    avgObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- Average across `n` workers of a family of vectors `v : Fin n → H`. -/
def avgVec {n : ℕ} (v : Fin n → H) : H :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, v i

/-- Defining formula for `avgVec`. -/
theorem avgVec_def {n : ℕ} (v : Fin n → H) :
    avgVec v = ((n : ℝ)⁻¹) • ∑ i : Fin n, v i := rfl

/-- Average gradient field $\nabla f(x) = \frac{1}{n} \sum_{i=1}^n \nabla f_i(x)$. -/
def avgGrad {n : ℕ} (grad : Fin n → H → H) (x : H) : H :=
  avgVec (fun i ↦ grad i x)

/-- Defining formula for `avgGrad`. -/
theorem avgGrad_def {n : ℕ} (grad : Fin n → H → H) (x : H) :
    avgGrad grad x = avgVec (fun i ↦ grad i x) := rfl

@[simp]
theorem avgVec_const {n : ℕ} [NeZero n] (c : H) :
    avgVec (fun _ : Fin n ↦ c) = c := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [avgVec_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem avgVec_add {n : ℕ} (u v : Fin n → H) :
    avgVec (fun i ↦ u i + v i) = avgVec u + avgVec v := by
  simp [avgVec_def, Finset.sum_add_distrib, smul_add]

theorem avgVec_smul {n : ℕ} (a : ℝ) (v : Fin n → H) :
    avgVec (fun i ↦ a • v i) = a • avgVec v := by
  simp [avgVec_def, ← Finset.smul_sum, smul_smul, mul_comm]

theorem sum_avgVec_eq_sum {n : ℕ} [NeZero n] (v : Fin n → H) :
    ∑ _ : Fin n, avgVec v = ∑ i : Fin n, v i := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, avgVec_def, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hn, one_smul]

end Averages

section VectorVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem avgVec_sub {n : ℕ} (u v : Fin n → H) :
    avgVec (fun i ↦ u i - v i) = avgVec u - avgVec v := by
  simp [avgVec_def, Finset.sum_sub_distrib, smul_sub]

theorem sum_sub_avgVec_eq_zero {n : ℕ} [NeZero n] (v : Fin n → H) :
    ∑ i : Fin n, (v i - avgVec v) = 0 := by
  rw [Finset.sum_sub_distrib, sum_avgVec_eq_sum, sub_self]

/-- Centering a finite family of Hilbert-space vectors around its mean reduces the sum of squared
norms: $\sum_{i=1}^n \|v_i - \bar{v}\|^2 \le \sum_{i=1}^n \|v_i\|^2$. -/
theorem sum_norm_sub_avgVec_sq_le {n : ℕ} [NeZero n] (v : Fin n → H) :
    ∑ i : Fin n, ‖v i - avgVec v‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hsum0 : ∑ i : Fin n, ⟪v i - avgVec v, avgVec v⟫_ℝ = 0 := by
    rw [← sum_inner, sum_sub_avgVec_eq_zero, inner_zero_left]
  have hid : ∑ i : Fin n, ‖v i‖ ^ 2 =
      ∑ i : Fin n, ‖v i - avgVec v‖ ^ 2 + ∑ _ : Fin n, ‖avgVec v‖ ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        = ∑ i : Fin n, ‖(v i - avgVec v) + avgVec v‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_add_cancel]
      _ = ∑ i : Fin n, (‖v i - avgVec v‖ ^ 2 +
            2 * ⟪v i - avgVec v, avgVec v⟫_ℝ + ‖avgVec v‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ norm_add_sq_real _ _
      _ = (∑ i : Fin n, ‖v i - avgVec v‖ ^ 2) +
            2 * (∑ i : Fin n, ⟪v i - avgVec v, avgVec v⟫_ℝ) +
            ∑ _ : Fin n, ‖avgVec v‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i : Fin n, ‖v i - avgVec v‖ ^ 2 + ∑ _ : Fin n, ‖avgVec v‖ ^ 2 := by
          rw [hsum0]; ring
  have hnonneg : 0 ≤ ∑ _ : Fin n, ‖avgVec v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end VectorVariance

section StepSizes

/-- Effective server step size $\tilde{\eta} = \eta \eta_g \tau$ (Line 2 of `\label{alg-fl}`). -/
def tEta (η η_g : ℝ) (τ : ℕ) : ℝ :=
  η * η_g * (τ : ℝ)

/-- Defining formula for `tEta`. -/
theorem tEta_def (η η_g : ℝ) (τ : ℕ) :
    tEta η η_g τ = η * η_g * (τ : ℝ) := rfl

/-- Nonnegative-real effective server step size $\tilde{\eta} = \eta \eta_g \tau$. -/
def tEtaNNReal (η η_g : ℝ≥0) (τ : ℕ) : ℝ≥0 :=
  η * η_g * (τ : ℝ≥0)

@[simp]
theorem coe_tEtaNNReal (η η_g : ℝ≥0) (τ : ℕ) :
    (tEtaNNReal η η_g τ : ℝ) = tEta (η : ℝ) (η_g : ℝ) τ := by
  simp [tEtaNNReal, tEta]

theorem tEtaNNReal_pos {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ] :
    0 < tEtaNNReal η η_g τ := by
  have hτ : (0 : ℝ≥0) < (τ : ℝ≥0) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  exact mul_pos (mul_pos hη hηg) hτ

/-- Local proximal scaling $(t + 1) \eta$ at local step $t$ (Line 11 of `\label{alg-fl}`). -/
def localStepNNReal (η : ℝ≥0) (t : ℕ) : ℝ≥0 :=
  ((t + 1 : ℕ) : ℝ≥0) * η

@[simp]
theorem coe_localStepNNReal (η : ℝ≥0) (t : ℕ) :
    (localStepNNReal η t : ℝ) = ((t + 1 : ℝ)) * (η : ℝ) := by
  simp [localStepNNReal, Nat.cast_add]

theorem localStepNNReal_pos {η : ℝ≥0} (hη : 0 < η) (t : ℕ) :
    0 < localStepNNReal η t := by
  exact mul_pos (Nat.cast_pos.2 (Nat.succ_pos t)) hη

end StepSizes

section AlgorithmIterates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- Inner local-update loop of Algorithm 1 (`\label{alg-fl}`, Lines 6–12) for round `r`,
returning `(zHat_{·, t}^r, z_{·, t}^r)` after `t` local updates starting from
`u = P_{\tilde{\eta} g}(\bar{x}^r)`. -/
def localLoop (g : H → EReal) (η : ℝ≥0) (G_r : ℕ → Fin n → H → H)
    (c_r : Fin n → H) (u : H) : ℕ → (Fin n → H) × (Fin n → H)
  | 0 => (fun _ ↦ u, fun _ ↦ u)
  | t + 1 =>
      let prev := localLoop g η G_r c_r u t
      let zHatNext := fun i ↦ prev.1 i - (η : ℝ) • (G_r t i (prev.2 i) + c_r i)
      let zNext := fun i ↦ VariationalAnalysis.proximalOp g (localStepNNReal η t) (zHatNext i)
      (zHatNext, zNext)

/-- Outer communication-round loop of Algorithm 1 (`\label{alg-fl}`, Lines 1–20), indexed by
`r : ℕ` (corresponding to round `r + 1` in 1-indexed notation), returning
`(\bar{x}^{r+1}, c^{r+1})`. -/
def roundLoop (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) : ℕ → H × (Fin n → H)
  | 0 => (x₀, fun _ ↦ 0)
  | r + 1 =>
      let prev := roundLoop g η η_g τ x₀ G r
      let u := VariationalAnalysis.proximalOp g (tEtaNNReal η η_g τ) prev.1
      let loc := fun t ↦ localLoop g η (G r) prev.2 u t
      let xNext := u + (η_g : ℝ) • (avgVec (loc τ).1 - u)
      let cNext := fun i ↦
        (tEta (η : ℝ) (η_g : ℝ) τ)⁻¹ • (u - xNext) -
          (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G r t i ((loc t).2 i)
      (xNext, cNext)

/-- Pre-proximal global model $\bar{x}^{r+1}$ at communication round `r : ℕ`. -/
def xBarSeq (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) : H :=
  (roundLoop g η η_g τ x₀ G r).1

/-- Client-drift correction vector $c_i^{r+1}$ for worker `i` at communication round `r : ℕ`. -/
def corrSeq (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) : Fin n → H :=
  (roundLoop g η η_g τ x₀ G r).2

/-- Post-proximal global model $P_{\tilde{\eta} g}(\bar{x}^{r+1})$ at round `r : ℕ`. -/
def preProxGlobal (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) : H :=
  VariationalAnalysis.proximalOp g (tEtaNNReal η η_g τ) (xBarSeq g η η_g τ x₀ G r)

/-- Defining formula for `preProxGlobal`. -/
theorem preProxGlobal_def (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) :
    preProxGlobal g η η_g τ x₀ G r =
      VariationalAnalysis.proximalOp g (tEtaNNReal η η_g τ) (xBarSeq g η η_g τ x₀ G r) := rfl

/-- Pre-proximal local model $\hat{z}_{i,t}^{r+1}$ of worker `i` at local step `t` of round `r`. -/
def zHatSeq (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r t : ℕ) : Fin n → H :=
  (localLoop g η (G r) (corrSeq g η η_g τ x₀ G r)
    (preProxGlobal g η η_g τ x₀ G r) t).1

/-- Post-proximal local model $z_{i,t}^{r+1}$ of worker `i` at local step `t` of round `r`. -/
def zSeq (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r t : ℕ) : Fin n → H :=
  (localLoop g η (G r) (corrSeq g η η_g τ x₀ G r)
    (preProxGlobal g η η_g τ x₀ G r) t).2

/-- Output $P_{\tilde{\eta} g}(\bar{x}^{R+1})$ of Algorithm 1 after `R` communication rounds
(Line 21 of `\label{alg-fl}`). -/
def algOutput (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (R : ℕ) : H :=
  preProxGlobal g η η_g τ x₀ G R

@[simp]
theorem xBarSeq_zero (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) :
    xBarSeq g η η_g τ x₀ G 0 = x₀ := rfl

@[simp]
theorem corrSeq_zero (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) :
    corrSeq g η η_g τ x₀ G 0 = fun _ ↦ 0 := rfl

@[simp]
theorem zHatSeq_zero (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) :
    zHatSeq g η η_g τ x₀ G r 0 = fun _ ↦ preProxGlobal g η η_g τ x₀ G r := rfl

@[simp]
theorem zSeq_zero (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) :
    zSeq g η η_g τ x₀ G r 0 = fun _ ↦ preProxGlobal g η η_g τ x₀ G r := rfl

theorem zHatSeq_succ (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r t : ℕ) (i : Fin n) :
    zHatSeq g η η_g τ x₀ G r (t + 1) i =
      zHatSeq g η η_g τ x₀ G r t i -
        (η : ℝ) • (G r t i (zSeq g η η_g τ x₀ G r t i) + corrSeq g η η_g τ x₀ G r i) := rfl

theorem zSeq_succ (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r t : ℕ) (i : Fin n) :
    zSeq g η η_g τ x₀ G r (t + 1) i =
      VariationalAnalysis.proximalOp g (localStepNNReal η t)
        (zHatSeq g η η_g τ x₀ G r (t + 1) i) := rfl

theorem xBarSeq_succ (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) :
    xBarSeq g η η_g τ x₀ G (r + 1) =
      preProxGlobal g η η_g τ x₀ G r +
        (η_g : ℝ) • (avgVec (zHatSeq g η η_g τ x₀ G r τ) - preProxGlobal g η η_g τ x₀ G r) := rfl

theorem corrSeq_succ (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) (i : Fin n) :
    corrSeq g η η_g τ x₀ G (r + 1) i =
      (tEta (η : ℝ) (η_g : ℝ) τ)⁻¹ •
          (preProxGlobal g η η_g τ x₀ G r - xBarSeq g η η_g τ x₀ G (r + 1)) -
        (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G r t i (zSeq g η η_g τ x₀ G r t i) := rfl

/-- Telescoping expression for $\hat{z}_{i,t}^{r+1}$ across $t$ local updates
(`\label{eq-tau-10}` when $t = \tau$). -/
theorem zHatSeq_eq_sub_sum (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r t : ℕ) (i : Fin n) :
    zHatSeq g η η_g τ x₀ G r t i =
      preProxGlobal g η η_g τ x₀ G r -
        (η : ℝ) • (∑ s ∈ Finset.range t, G r s i (zSeq g η η_g τ x₀ G r s i) +
          (t : ℝ) • corrSeq g η η_g τ x₀ G r i) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [zHatSeq_succ, ih, Finset.sum_range_succ, Nat.cast_succ, add_smul, one_smul]
      module

/-- **Appendix `\label{app:prf-illustration}`**: exact cancellation of client-drift corrections
across workers ($\sum_{i=1}^n c_i^r = 0$) and explicit server/correction recurrences. -/
theorem decoupled_update_laws (g : H → EReal) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g)
    (τ : ℕ) [NeZero τ] [NeZero n] (x₀ : H) (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) :
    (∑ i : Fin n, corrSeq g η η_g τ x₀ G r i = 0) ∧
    (xBarSeq g η η_g τ x₀ G (r + 1) =
      preProxGlobal g η η_g τ x₀ G r -
        ((η_g : ℝ) * (η : ℝ)) •
          ∑ t ∈ Finset.range τ, avgVec (fun i ↦ G r t i (zSeq g η η_g τ x₀ G r t i))) ∧
    (∀ i : Fin n, corrSeq g η η_g τ x₀ G (r + 1) i =
      (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, avgVec (fun j ↦ G r t j (zSeq g η η_g τ x₀ G r t j)) -
        (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G r t i (zSeq g η η_g τ x₀ G r t i)) := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hηg_pos : (0 : ℝ) < (η_g : ℝ) := NNReal.coe_pos.2 hηg
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have hteta_ne : tEta (η : ℝ) (η_g : ℝ) τ ≠ 0 := by
    rw [tEta_def]; positivity
  induction r with
  | zero =>
      have hsum0 : ∑ i : Fin n, corrSeq g η η_g τ x₀ G 0 i = 0 := by simp
      have hx1 : xBarSeq g η η_g τ x₀ G 1 =
          preProxGlobal g η η_g τ x₀ G 0 -
            ((η_g : ℝ) * (η : ℝ)) •
              ∑ t ∈ Finset.range τ, avgVec (fun i ↦ G 0 t i (zSeq g η η_g τ x₀ G 0 t i)) := by
        rw [xBarSeq_succ]
        have havg : avgVec (zHatSeq g η η_g τ x₀ G 0 τ) =
            preProxGlobal g η η_g τ x₀ G 0 -
              (η : ℝ) • ∑ t ∈ Finset.range τ,
                avgVec (fun i ↦ G 0 t i (zSeq g η η_g τ x₀ G 0 t i)) := by
          rw [avgVec_def]
          simp only [zHatSeq_eq_sub_sum, corrSeq_zero, smul_zero, add_zero, Finset.sum_sub_distrib,
            smul_sub]
          have hconst : ((n : ℝ)⁻¹) • ∑ _ : Fin n, preProxGlobal g η η_g τ x₀ G 0 =
              preProxGlobal g η η_g τ x₀ G 0 := avgVec_const _
          rw [hconst]
          congr 1
          rw [← Finset.smul_sum, Finset.sum_comm, smul_smul, mul_comm, ← smul_smul, Finset.smul_sum]
          rfl
        rw [havg]
        module
      refine ⟨hsum0, hx1, fun i ↦ ?_⟩
      rw [corrSeq_succ, hx1]
      have hsub : preProxGlobal g η η_g τ x₀ G 0 -
          (preProxGlobal g η η_g τ x₀ G 0 -
            ((η_g : ℝ) * (η : ℝ)) •
              ∑ t ∈ Finset.range τ, avgVec (fun j ↦ G 0 t j (zSeq g η η_g τ x₀ G 0 t j))) =
          ((η_g : ℝ) * (η : ℝ)) •
            ∑ t ∈ Finset.range τ, avgVec (fun j ↦ G 0 t j (zSeq g η η_g τ x₀ G 0 t j)) := by
        abel
      rw [hsub, smul_smul]
      congr 2
      rw [tEta_def]
      field_simp [hη_pos.ne', hηg_pos.ne', hτ_pos.ne']
  | succ r ih =>
      obtain ⟨hsum_r, hx_r, hc_r⟩ := ih
      have hsum_succ : ∑ i : Fin n, corrSeq g η η_g τ x₀ G (r + 1) i = 0 := by
        simp_rw [hc_r]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
          Finset.sum_comm]
        simp_rw [sum_avgVec_eq_sum]
        rw [Finset.sum_comm, sub_self]
      have hx_succ : xBarSeq g η η_g τ x₀ G (r + 2) =
          preProxGlobal g η η_g τ x₀ G (r + 1) -
            ((η_g : ℝ) * (η : ℝ)) •
              ∑ t ∈ Finset.range τ,
                avgVec (fun i ↦ G (r + 1) t i (zSeq g η η_g τ x₀ G (r + 1) t i)) := by
        rw [xBarSeq_succ]
        have havg : avgVec (zHatSeq g η η_g τ x₀ G (r + 1) τ) =
            preProxGlobal g η η_g τ x₀ G (r + 1) -
              (η : ℝ) • ∑ t ∈ Finset.range τ,
                avgVec (fun i ↦ G (r + 1) t i (zSeq g η η_g τ x₀ G (r + 1) t i)) := by
          rw [avgVec_def]
          simp only [zHatSeq_eq_sub_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub,
            smul_add]
          have hconst : ((n : ℝ)⁻¹) • ∑ _ : Fin n, preProxGlobal g η η_g τ x₀ G (r + 1) =
              preProxGlobal g η η_g τ x₀ G (r + 1) := avgVec_const _
          have hcorr_avg : ((n : ℝ)⁻¹) •
              ∑ i : Fin n, (η : ℝ) • (τ : ℝ) • corrSeq g η η_g τ x₀ G (r + 1) i = 0 := by
            rw [← Finset.smul_sum, ← Finset.smul_sum, hsum_succ, smul_zero, smul_zero, smul_zero]
          rw [hconst, hcorr_avg, add_zero]
          congr 1
          rw [← Finset.smul_sum, Finset.sum_comm, smul_smul, mul_comm, ← smul_smul, Finset.smul_sum]
          rfl
        rw [havg]
        module
      refine ⟨hsum_succ, hx_succ, fun i ↦ ?_⟩
      rw [corrSeq_succ, hx_succ]
      have hsub : preProxGlobal g η η_g τ x₀ G (r + 1) -
          (preProxGlobal g η η_g τ x₀ G (r + 1) -
            ((η_g : ℝ) * (η : ℝ)) •
              ∑ t ∈ Finset.range τ,
                avgVec (fun j ↦ G (r + 1) t j (zSeq g η η_g τ x₀ G (r + 1) t j))) =
          ((η_g : ℝ) * (η : ℝ)) •
            ∑ t ∈ Finset.range τ,
              avgVec (fun j ↦ G (r + 1) t j (zSeq g η η_g τ x₀ G (r + 1) t j)) := by
        abel
      rw [hsub, smul_smul]
      congr 2
      rw [tEta_def]
      field_simp [hη_pos.ne', hηg_pos.ne', hτ_pos.ne']

/-- Zero-sum property $\sum_{i=1}^n c_i^{r+1} = 0$ of the client-drift corrections for every
round `r : ℕ`. -/
theorem sum_correction_eq_zero (g : H → EReal) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g)
    (τ : ℕ) [NeZero τ] [NeZero n] (x₀ : H) (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) :
    ∑ i : Fin n, corrSeq g η η_g τ x₀ G r i = 0 :=
  (decoupled_update_laws g hη hηg τ x₀ G r).1

/-- Server update equivalence `\label{eqn:illustration}` (line 220):
$\bar{x}^{r+2} = P_{\tilde{\eta} g}(\bar{x}^{r+1}) -
\eta_g \eta \sum_{t=0}^{\tau-1} \overline{\nabla f}(\mathbf{z}_t^{r+1}; \mathcal{B}_t^{r+1})$. -/
theorem xBar_succ_eq_sub_avg_grad (g : H → EReal) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g)
    (τ : ℕ) [NeZero τ] [NeZero n] (x₀ : H) (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) :
    xBarSeq g η η_g τ x₀ G (r + 1) =
      preProxGlobal g η η_g τ x₀ G r -
        ((η_g : ℝ) * (η : ℝ)) •
          ∑ t ∈ Finset.range τ, avgVec (fun i ↦ G r t i (zSeq g η η_g τ x₀ G r t i)) :=
  (decoupled_update_laws g hη hηg τ x₀ G r).2.1

/-- Closed-form client-drift correction $c_i^{r+2}$ in terms of round-`r` mini-batch gradients. -/
theorem corrSeq_succ_eq (g : H → EReal) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g)
    (τ : ℕ) [NeZero τ] [NeZero n] (x₀ : H) (G : ℕ → ℕ → Fin n → H → H) (r : ℕ)
    (i : Fin n) :
    corrSeq g η η_g τ x₀ G (r + 1) i =
      (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, avgVec (fun j ↦ G r t j (zSeq g η η_g τ x₀ G r t j)) -
        (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G r t i (zSeq g η η_g τ x₀ G r t i) :=
  (decoupled_update_laws g hη hηg τ x₀ G r).2.2 i

/-- Local update equation `\label{eqn:illustration}` (line 216) for rounds $r + 1$ ($r \ge 0$). -/
theorem zHat_succ_illustration (g : H → EReal) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g)
    (τ : ℕ) [NeZero τ] [NeZero n] (x₀ : H) (G : ℕ → ℕ → Fin n → H → H) (r t : ℕ)
    (i : Fin n) :
    zHatSeq g η η_g τ x₀ G (r + 1) (t + 1) i =
      zHatSeq g η η_g τ x₀ G (r + 1) t i -
        (η : ℝ) • (G (r + 1) t i (zSeq g η η_g τ x₀ G (r + 1) t i) +
          (τ : ℝ)⁻¹ •
            ∑ s ∈ Finset.range τ, avgVec (fun j ↦ G r s j (zSeq g η η_g τ x₀ G r s j)) -
          (τ : ℝ)⁻¹ • ∑ s ∈ Finset.range τ, G r s i (zSeq g η η_g τ x₀ G r s i)) := by
  rw [zHatSeq_succ, corrSeq_succ_eq g hη hηg τ x₀ G r i, add_sub]

/-- Local direction inconsistency vector $\Lambda_i^{r+1}$ defined in `\label{eq:def-Lyapunov}`
(line 359): $\Lambda_i^r = \eta (\tau \nabla f_i(P_{\tilde{\eta} g}(\bar{x}^r)) + \tau c_i^r)$. -/
def lambdaVec (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) (i : Fin n) : H :=
  (η : ℝ) • ((τ : ℝ) • grad i (preProxGlobal g η η_g τ x₀ G r) +
    (τ : ℝ) • corrSeq g η η_g τ x₀ G r i)

/-- Defining formula for `lambdaVec`. -/
theorem lambdaVec_def (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) (i : Fin n) :
    lambdaVec grad g η η_g τ x₀ G r i =
      (η : ℝ) • ((τ : ℝ) • grad i (preProxGlobal g η η_g τ x₀ G r) +
        (τ : ℝ) • corrSeq g η η_g τ x₀ G r i) := rfl

/-- Unfolding of `lambdaVec` at round `r + 1` into the explicit gradient-difference form of
`\label{eq:def-Lyapunov}` (line 359). -/
theorem lambdaVec_succ_eq_sum (grad : Fin n → H → H) (g : H → EReal) {η η_g : ℝ≥0}
    (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ] [NeZero n] (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) (i : Fin n) :
    lambdaVec grad g η η_g τ x₀ G (r + 1) i =
      (η : ℝ) • ((τ : ℝ) • grad i (preProxGlobal g η η_g τ x₀ G (r + 1)) +
        ∑ t ∈ Finset.range τ, avgVec (fun j ↦ G r t j (zSeq g η η_g τ x₀ G r t j)) -
        ∑ t ∈ Finset.range τ, G r t i (zSeq g η η_g τ x₀ G r t i)) := by
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne τ)
  rw [lambdaVec_def, corrSeq_succ_eq g hη hηg τ x₀ G r i, smul_sub, smul_smul,
    mul_inv_cancel₀ hτ_ne, one_smul, smul_smul, mul_inv_cancel₀ hτ_ne, one_smul, add_sub]

/-- Average local direction $\bar{\Lambda}^{r+1} =
\eta \tau \nabla f(P_{\tilde{\eta} g}(\bar{x}^{r+1}))$ (line 801). -/
theorem avgVec_lambdaVec (grad : Fin n → H → H) (g : H → EReal) {η η_g : ℝ≥0}
    (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ] [NeZero n] (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (r : ℕ) :
    avgVec (lambdaVec grad g η η_g τ x₀ G r) =
      ((η : ℝ) * (τ : ℝ)) • avgGrad grad (preProxGlobal g η η_g τ x₀ G r) := by
  have hlam : lambdaVec grad g η η_g τ x₀ G r =
      fun i ↦ (η : ℝ) • ((τ : ℝ) • grad i (preProxGlobal g η η_g τ x₀ G r) +
        (τ : ℝ) • corrSeq g η η_g τ x₀ G r i) := rfl
  rw [hlam]
  simp only [avgVec_smul, avgVec_add, avgGrad_def]
  have hcorr : avgVec (corrSeq g η η_g τ x₀ G r) = 0 := by
    rw [avgVec_def, sum_correction_eq_zero g hη hηg τ x₀ G r, smul_zero]
  rw [hcorr, smul_zero, add_zero, smul_smul]

/-- Lyapunov function `\label{eq:def-Lyapunov}` (line 356):
$\Omega^r := \|P_{\tilde{\eta} g}(\bar{x}^r) - x^\star\|^2 +
\frac{1}{n} \sum_{i=1}^n \|\Lambda_i^r - \bar{\Lambda}^r\|^2$. -/
def lyapunovOmega (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (xStar : H) (r : ℕ) : ℝ :=
  ‖preProxGlobal g η η_g τ x₀ G r - xStar‖ ^ 2 +
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖lambdaVec grad g η η_g τ x₀ G r i - avgVec (lambdaVec grad g η η_g τ x₀ G r)‖ ^ 2

/-- Defining formula for `lyapunovOmega`. -/
theorem lyapunovOmega_def (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : H)
    (G : ℕ → ℕ → Fin n → H → H) (xStar : H) (r : ℕ) :
    lyapunovOmega grad g η η_g τ x₀ G xStar r =
      ‖preProxGlobal g η η_g τ x₀ G r - xStar‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖lambdaVec grad g η η_g τ x₀ G r i -
            avgVec (lambdaVec grad g η η_g τ x₀ G r)‖ ^ 2 := rfl

theorem lyapunovOmega_nonneg (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ)
    (x₀ : H) (G : ℕ → ℕ → Fin n → H → H) (xStar : H) (r : ℕ) :
    0 ≤ lyapunovOmega grad g η η_g τ x₀ G xStar r := by
  rw [lyapunovOmega_def]
  have hsum : 0 ≤ ∑ i : Fin n,
      ‖lambdaVec grad g η η_g τ x₀ G r i - avgVec (lambdaVec grad g η η_g τ x₀ G r)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- **Appendix `\label{app:line 11}`**: when $n = 1$, $\tau = 2$,
full deterministic gradients are used, and $\bar{x}^1 = x^\star - \tilde{\eta} \nabla f_1(x^\star)$
at an optimal solution $x^\star$ (so $P_{\beta g}(x^\star - \beta \nabla f_1(x^\star)) = x^\star$
for all $\beta > 0$), Algorithm 1 stops at $x^\star$ in every round $r$. -/
theorem single_worker_tau_two_fixedPoint [CompleteSpace H] {f1 : H → ℝ} {grad1 : H → H}
    {g : H → EReal} (hψ : VariationalAnalysis.IsProperPotential g)
    (hconv_g : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hlsc : LowerSemicontinuous g)
    (hf1_conv : ConvexOn ℝ univ f1)
    (hf1_deriv : ∀ x : H, HasFDerivAt f1 (innerSL ℝ (grad1 x)) x)
    {xStar : H}
    (hmin : ∀ z : H, TauCeti.erealCompositeObj f1 g xStar ≤ TauCeti.erealCompositeObj f1 g z)
    {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (r : ℕ) :
    let x₀ := xStar - tEta (η : ℝ) (η_g : ℝ) 2 • grad1 xStar
    let G : ℕ → ℕ → Fin 1 → H → H := fun _ _ _ z ↦ grad1 z
    xBarSeq g η η_g 2 x₀ G r = x₀ ∧
    corrSeq g η η_g 2 x₀ G r 0 = 0 ∧
    preProxGlobal g η η_g 2 x₀ G r = xStar ∧
    zSeq g η η_g 2 x₀ G r 1 0 = xStar ∧
    zSeq g η η_g 2 x₀ G r 2 0 = xStar := by
  intro x₀ G
  have hsub : -grad1 xStar ∈ TauCeti.subdifferential (innerₗ H) g xStar :=
    (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
      (TauCeti.isProper_iff.2 ⟨hψ.ne_bot, hψ.exists_ne_top⟩)
      hconv_g hf1_conv hf1_deriv xStar).2 hmin
  have hfixed : ∀ {β : ℝ≥0}, 0 < β →
      VariationalAnalysis.proximalOp g β (xStar - (β : ℝ) • grad1 xStar) = xStar := by
    intro β hβ
    have heq : (β : ℝ)⁻¹ • ((xStar - (β : ℝ) • grad1 xStar) - xStar) = -grad1 xStar := by
      rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ (NNReal.coe_pos.2 hβ).ne']
    exact ((VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hψ hconv_g hlsc hβ).2
      (heq ▸ hsub)).symm
  have hteta_pos : 0 < tEtaNNReal η η_g 2 := tEtaNNReal_pos hη hηg 2
  have hp_x₀ : VariationalAnalysis.proximalOp g (tEtaNNReal η η_g 2) x₀ = xStar := by
    simpa only [x₀, coe_tEtaNNReal] using hfixed hteta_pos
  have hstep1 : ∀ (k : ℕ) (u : H), u = xStar →
      (localLoop g η (G k) (fun _ ↦ 0) u 1).2 0 = xStar ∧
      (localLoop g η (G k) (fun _ ↦ 0) u 2).1 0 = xStar - ((2 : ℝ) * (η : ℝ)) • grad1 xStar ∧
      (localLoop g η (G k) (fun _ ↦ 0) u 2).2 0 = xStar := by
    intro k u hu
    subst u
    have hzHat1 : (localLoop g η (G k) (fun _ ↦ 0) xStar 1).1 0 =
        xStar - (η : ℝ) • grad1 xStar := by
      simp only [localLoop, G, add_zero]
    have hz1 : (localLoop g η (G k) (fun _ ↦ 0) xStar 1).2 0 = xStar := by
      simp only [localLoop, G, add_zero]
      have h0 : (localStepNNReal η 0 : ℝ) = (η : ℝ) := by simp
      have hf0 := hfixed (localStepNNReal_pos hη 0)
      rwa [h0] at hf0
    have hzHat2 : (localLoop g η (G k) (fun _ ↦ 0) xStar 2).1 0 =
        xStar - ((2 : ℝ) * (η : ℝ)) • grad1 xStar := by
      have hloc2 : (localLoop g η (G k) (fun _ ↦ 0) xStar 2).1 0 =
          (localLoop g η (G k) (fun _ ↦ 0) xStar 1).1 0 -
            (η : ℝ) • ((G k) 1 0 ((localLoop g η (G k) (fun _ ↦ 0) xStar 1).2 0) + 0) := rfl
      rw [hloc2, hzHat1, hz1]
      dsimp only [G]
      rw [add_zero]
      module
    have hz2 : (localLoop g η (G k) (fun _ ↦ 0) xStar 2).2 0 = xStar := by
      have hloc2 : (localLoop g η (G k) (fun _ ↦ 0) xStar 2).2 0 =
          VariationalAnalysis.proximalOp g (localStepNNReal η 1)
            ((localLoop g η (G k) (fun _ ↦ 0) xStar 2).1 0) := rfl
      rw [hloc2, hzHat2]
      have h1 : (localStepNNReal η 1 : ℝ) = (2 : ℝ) * (η : ℝ) := by
        simp only [coe_localStepNNReal, Nat.cast_one]
        ring
      have hf1 := hfixed (localStepNNReal_pos hη 1)
      rwa [h1] at hf1
    exact ⟨hz1, hzHat2, hz2⟩
  induction r with
  | zero =>
      obtain ⟨hz1, _, hz2⟩ := hstep1 0 (preProxGlobal g η η_g 2 x₀ G 0) hp_x₀
      exact ⟨rfl, rfl, hp_x₀, hz1, hz2⟩
  | succ r ih =>
      obtain ⟨hx_r, hc_r, hu_r, _, _⟩ := ih
      have hc_fun : corrSeq g η η_g 2 x₀ G r = fun _ ↦ 0 := by
        ext i; fin_cases i; exact hc_r
      obtain ⟨_, hzHat2_r, _⟩ := hstep1 r (preProxGlobal g η η_g 2 x₀ G r) hu_r
      have hx_succ : xBarSeq g η η_g 2 x₀ G (r + 1) = x₀ := by
        rw [xBarSeq_succ, hu_r]
        have havg : avgVec (zHatSeq g η η_g 2 x₀ G r 2) =
            xStar - ((2 : ℝ) * (η : ℝ)) • grad1 xStar := by
          change avgVec (fun i : Fin 1 ↦
            (localLoop g η (G r) (corrSeq g η η_g 2 x₀ G r)
              (preProxGlobal g η η_g 2 x₀ G r) 2).1 i) = _
          rw [hc_fun]
          have hfin : (fun i : Fin 1 ↦
              (localLoop g η (G r) (fun _ ↦ 0) (preProxGlobal g η η_g 2 x₀ G r) 2).1 i) =
              fun _ ↦ xStar - ((2 : ℝ) * (η : ℝ)) • grad1 xStar := by
            ext i; fin_cases i; exact hzHat2_r
          rw [hfin, avgVec_const]
        rw [havg]
        simp only [x₀, tEta_def, Nat.cast_ofNat]
        module
      have hu_succ : preProxGlobal g η η_g 2 x₀ G (r + 1) = xStar := by
        unfold preProxGlobal
        rw [hx_succ]
        exact hp_x₀
      have hc_succ : corrSeq g η η_g 2 x₀ G (r + 1) 0 = 0 := by
        rw [corrSeq_succ_eq g hη hηg 2 x₀ G r 0]
        have havg0 : ∀ t : ℕ,
            avgVec (fun j : Fin 1 ↦ G r t j (zSeq g η η_g 2 x₀ G r t j)) =
              G r t 0 (zSeq g η η_g 2 x₀ G r t 0) := by
          intro t
          have hfun : (fun j : Fin 1 ↦ G r t j (zSeq g η η_g 2 x₀ G r t j)) =
              fun _ ↦ G r t 0 (zSeq g η η_g 2 x₀ G r t 0) := by
            ext j; fin_cases j; rfl
          rw [hfun, avgVec_const]
        simp_rw [havg0, sub_self]
      have hc_succ_fun : corrSeq g η η_g 2 x₀ G (r + 1) = fun _ ↦ 0 := by
        ext i; fin_cases i; exact hc_succ
      obtain ⟨hz1_succ, _, hz2_succ⟩ :=
        hstep1 (r + 1) (preProxGlobal g η η_g 2 x₀ G (r + 1)) hu_succ
      have hz1_eq : zSeq g η η_g 2 x₀ G (r + 1) 1 0 = xStar := by
        unfold zSeq; rw [hc_succ_fun]; exact hz1_succ
      have hz2_eq : zSeq g η η_g 2 x₀ G (r + 1) 2 0 = xStar := by
        unfold zSeq; rw [hc_succ_fun]; exact hz2_succ
      exact ⟨hx_succ, hc_succ, hu_succ, hz1_eq, hz2_eq⟩

end AlgorithmIterates

end Papers.arxiv_2309_01795

end
