module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Zagorowska, Paola Falugi, Edward
   O'Dwyer, Eric C. Kerrigan, "Automatic scenario generation for efficient solution of robust
   optimal control problems", arXiv:2303.08540 (v1), https://arxiv.org/abs/2303.08540, DOI:
   https://doi.org/10.1002/rnc.7038. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Core Carriers, Problem Structure, Smoothness, and Uncertainty

This module defines the Euclidean $\ell^2$ trajectory, uncertainty, and policy-parameter carriers,
their projection and Pythagorean norm API, $C^1$ smoothness helpers, and the discrete-time robust
nonlinear optimal control problem structure (`RobustControlProblem`, `IsC1Problem`,
`IsCompactUncertainty`) for Section 2 of Zagorowska et al. (`arXiv:2303.08540v1`).

## Main declarations

- Euclidean $\ell^2$ carriers: `Vec`, `StateTraj`, `ControlTraj`, `SystemTraj`, `DistTraj`,
  `Scenario`, `PolicySeqParam`, `PolicyParam`, `AugmentedParam`, `StateHistory`, `PolicyHistory`,
  `StageInput`, `PolicyInput`, `TerminalInput`.
- Projection, prefix, Pythagorean norm, and $C^1$ API: `SystemTraj.{x,u,mk',norm_sq_eq}`,
  `Scenario.{w,d,mk',norm_sq_eq}`, `PolicyParam.{q,r,mk',norm_sq_eq}`,
  `AugmentedParam.{qr,q,r,γ,mk',norm_sq_eq}`, `StageInput.{x,u,w,d,norm_sq_eq}`,
  `statePrefix`, `policyPrefix`, `contDiff_withLp_fst`, `contDiff_withLp_snd`,
  `contDiff_withLp_prodMk`.
- Problem and uncertainty structures: `RobustControlProblem`,
  `RobustControlProblem.ofMemorylessPolicy`, `RobustControlProblem.distTrajSet`,
  `RobustControlProblem.uncertaintySet`, `RobustControlProblem.IsC1Problem`,
  `RobustControlProblem.IsCompactUncertainty`.
-/

public section

namespace Papers.arxiv_2303_08540

open Set
open scoped BigOperators

/-! ### 1. Euclidean $\ell^2$ Carriers, Projections, Constructors, and Pythagorean Identities -/

/-- Finite-dimensional Euclidean vector space $\mathbb{R}^n$ equipped with the $\ell^2$ norm. -/
abbrev Vec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
/-- State trajectory $\mathbf{x} = (x_0, \dots, x_N)$ with Euclidean $\ell^2$ norm. -/
abbrev StateTraj (N n_x : ℕ) : Type := PiLp 2 (fun _ : Fin (N + 1) ↦ Vec n_x)
/-- Control trajectory $\mathbf{u} = (u_0, \dots, u_{N-1})$ with Euclidean $\ell^2$ norm. -/
abbrev ControlTraj (N n_u : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ Vec n_u)
/-- Joint trajectory $\mathbf{z} = (\mathbf{x}, \mathbf{u})$ with Euclidean $\ell^2$ norm. -/
abbrev SystemTraj (N n_x n_u : ℕ) : Type :=
  WithLp 2 (StateTraj N n_x × ControlTraj N n_u)
/-- Disturbance trajectory $\mathbf{w} = (w_0, \dots, w_{N-1})$ with Euclidean $\ell^2$ norm. -/
abbrev DistTraj (N n_w : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ Vec n_w)
/-- Uncertainty scenario $(\mathbf{w}, d)$ equipped with the Euclidean $\ell^2$ product norm. -/
abbrev Scenario (N n_w n_d : ℕ) : Type := WithLp 2 (DistTraj N n_w × Vec n_d)
/-- Stagewise feedback policy parameter sequence $\mathbf{q} = (q_0, \dots, q_{N-1})$. -/
abbrev PolicySeqParam (N n_q : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ Vec n_q)
/-- Full feedback policy parameter $(\mathbf{q}, r)$ with Euclidean $\ell^2$ product norm. -/
abbrev PolicyParam (N n_q n_r : ℕ) : Type :=
  WithLp 2 (PolicySeqParam N n_q × Vec n_r)
/-- Epigraph-augmented parameter $\theta = ((\mathbf{q}, r), \gamma)$ with $\ell^2$ norm. -/
abbrev AugmentedParam (N n_q n_r : ℕ) : Type :=
  WithLp 2 (PolicyParam N n_q n_r × ℝ)
/-- Causal state history $(x_0, \dots, x_k)$ up to stage $k$ with Euclidean $\ell^2$ norm. -/
abbrev StateHistory (k n_x : ℕ) : Type := PiLp 2 (fun _ : Fin (k + 1) ↦ Vec n_x)
/-- Causal policy-parameter history $(q_0, \dots, q_k)$ up to stage $k$ with $\ell^2$ norm. -/
abbrev PolicyHistory (k n_q : ℕ) : Type := PiLp 2 (fun _ : Fin (k + 1) ↦ Vec n_q)
/-- Euclidean $\ell^2$ stage tuple $((x_k, u_k), (w_k, d))$ for $f_k$, $\ell_k$, and $g_k$. -/
abbrev StageInput (n_x n_u n_w n_d : ℕ) : Type :=
  WithLp 2 (WithLp 2 (Vec n_x × Vec n_u) × WithLp 2 (Vec n_w × Vec n_d))
/-- Euclidean $\ell^2$ stage policy input $((x_0, \dots, x_k), ((q_0, \dots, q_k), r))$. -/
abbrev PolicyInput (k n_x n_q n_r : ℕ) : Type :=
  WithLp 2 (StateHistory k n_x × WithLp 2 (PolicyHistory k n_q × Vec n_r))
/-- Euclidean $\ell^2$ terminal cost input $(x_N, (\mathbf{w}, d))$. -/
abbrev TerminalInput (N n_x n_w n_d : ℕ) : Type := WithLp 2 (Vec n_x × Scenario N n_w n_d)

section CarrierAPI

variable {N n_x n_u n_w n_d n_q n_r : ℕ}

/-- State trajectory component $\mathbf{x}$ of $\mathbf{z} = (\mathbf{x}, \mathbf{u})$. -/
@[expose] def SystemTraj.x (z : SystemTraj N n_x n_u) : StateTraj N n_x := z.ofLp.1
/-- Control trajectory component $\mathbf{u}$ of $\mathbf{z} = (\mathbf{x}, \mathbf{u})$. -/
@[expose] def SystemTraj.u (z : SystemTraj N n_x n_u) : ControlTraj N n_u := z.ofLp.2
/-- Construct a joint system trajectory $\mathbf{z} = (\mathbf{x}, \mathbf{u})$ in `WithLp 2`. -/
@[expose] def SystemTraj.mk' (x : StateTraj N n_x) (u : ControlTraj N n_u) :
    SystemTraj N n_x n_u :=
  WithLp.toLp 2 (x, u)

@[simp, grind =] theorem SystemTraj.x_mk' (x : StateTraj N n_x) (u : ControlTraj N n_u) :
    (SystemTraj.mk' x u).x = x := rfl
@[simp, grind =] theorem SystemTraj.u_mk' (x : StateTraj N n_x) (u : ControlTraj N n_u) :
    (SystemTraj.mk' x u).u = u := rfl
@[simp, grind =] theorem SystemTraj.mk'_x_u (z : SystemTraj N n_x n_u) :
    SystemTraj.mk' z.x z.u = z := rfl
@[simp] theorem SystemTraj.zero_x : (0 : SystemTraj N n_x n_u).x = 0 := rfl
@[simp] theorem SystemTraj.zero_u : (0 : SystemTraj N n_x n_u).u = 0 := rfl
@[simp] theorem SystemTraj.add_x (z₁ z₂ : SystemTraj N n_x n_u) :
    (z₁ + z₂).x = z₁.x + z₂.x := rfl
@[simp] theorem SystemTraj.add_u (z₁ z₂ : SystemTraj N n_x n_u) :
    (z₁ + z₂).u = z₁.u + z₂.u := rfl
@[simp] theorem SystemTraj.sub_x (z₁ z₂ : SystemTraj N n_x n_u) :
    (z₁ - z₂).x = z₁.x - z₂.x := rfl
@[simp] theorem SystemTraj.sub_u (z₁ z₂ : SystemTraj N n_x n_u) :
    (z₁ - z₂).u = z₁.u - z₂.u := rfl
@[simp] theorem SystemTraj.smul_x (a : ℝ) (z : SystemTraj N n_x n_u) :
    (a • z).x = a • z.x := rfl
@[simp] theorem SystemTraj.smul_u (a : ℝ) (z : SystemTraj N n_x n_u) :
    (a • z).u = a • z.u := rfl
/-- Extensionality for `SystemTraj` via its state and control trajectories. -/
theorem SystemTraj.ext {z₁ z₂ : SystemTraj N n_x n_u} (hx : z₁.x = z₂.x) (hu : z₁.u = z₂.u) :
    z₁ = z₂ := by rw [← SystemTraj.mk'_x_u z₁, ← SystemTraj.mk'_x_u z₂, hx, hu]

/-- Time-varying disturbance component $\mathbf{w}$ of a scenario $(\mathbf{w}, d)$. -/
@[expose] def Scenario.w (sc : Scenario N n_w n_d) : DistTraj N n_w := sc.ofLp.1
/-- Constant parametric uncertainty component $d$ of a scenario $(\mathbf{w}, d)$. -/
@[expose] def Scenario.d (sc : Scenario N n_w n_d) : Vec n_d := sc.ofLp.2
/-- Construct a scenario $(\mathbf{w}, d)$ in `WithLp 2`. -/
@[expose] def Scenario.mk' (w : DistTraj N n_w) (d : Vec n_d) : Scenario N n_w n_d :=
  WithLp.toLp 2 (w, d)

@[simp, grind =] theorem Scenario.w_mk' (w : DistTraj N n_w) (d : Vec n_d) :
    (Scenario.mk' w d).w = w := rfl
@[simp, grind =] theorem Scenario.d_mk' (w : DistTraj N n_w) (d : Vec n_d) :
    (Scenario.mk' w d).d = d := rfl
@[simp, grind =] theorem Scenario.mk'_w_d (sc : Scenario N n_w n_d) :
    Scenario.mk' sc.w sc.d = sc := rfl
@[simp] theorem Scenario.zero_w : (0 : Scenario N n_w n_d).w = 0 := rfl
@[simp] theorem Scenario.zero_d : (0 : Scenario N n_w n_d).d = 0 := rfl
@[simp] theorem Scenario.add_w (sc₁ sc₂ : Scenario N n_w n_d) :
    (sc₁ + sc₂).w = sc₁.w + sc₂.w := rfl
@[simp] theorem Scenario.add_d (sc₁ sc₂ : Scenario N n_w n_d) :
    (sc₁ + sc₂).d = sc₁.d + sc₂.d := rfl
@[simp] theorem Scenario.sub_w (sc₁ sc₂ : Scenario N n_w n_d) :
    (sc₁ - sc₂).w = sc₁.w - sc₂.w := rfl
@[simp] theorem Scenario.sub_d (sc₁ sc₂ : Scenario N n_w n_d) :
    (sc₁ - sc₂).d = sc₁.d - sc₂.d := rfl
@[simp] theorem Scenario.smul_w (a : ℝ) (sc : Scenario N n_w n_d) :
    (a • sc).w = a • sc.w := rfl
@[simp] theorem Scenario.smul_d (a : ℝ) (sc : Scenario N n_w n_d) :
    (a • sc).d = a • sc.d := rfl
/-- Extensionality for `Scenario` via its disturbance sequence and constant uncertainty. -/
theorem Scenario.ext {sc₁ sc₂ : Scenario N n_w n_d} (hw : sc₁.w = sc₂.w) (hd : sc₁.d = sc₂.d) :
    sc₁ = sc₂ := by rw [← Scenario.mk'_w_d sc₁, ← Scenario.mk'_w_d sc₂, hw, hd]

/-- Stagewise parameter sequence $\mathbf{q}$ of a policy parameter $(\mathbf{q}, r)$. -/
@[expose] def PolicyParam.q (qr : PolicyParam N n_q n_r) : PolicySeqParam N n_q := qr.ofLp.1
/-- Time-invariant parameter vector $r$ of a policy parameter $(\mathbf{q}, r)$. -/
@[expose] def PolicyParam.r (qr : PolicyParam N n_q n_r) : Vec n_r := qr.ofLp.2
/-- Construct a policy parameter $(\mathbf{q}, r)$ in `WithLp 2`. -/
@[expose] def PolicyParam.mk' (q : PolicySeqParam N n_q) (r : Vec n_r) :
    PolicyParam N n_q n_r :=
  WithLp.toLp 2 (q, r)

@[simp, grind =] theorem PolicyParam.q_mk' (q : PolicySeqParam N n_q) (r : Vec n_r) :
    (PolicyParam.mk' q r).q = q := rfl
@[simp, grind =] theorem PolicyParam.r_mk' (q : PolicySeqParam N n_q) (r : Vec n_r) :
    (PolicyParam.mk' q r).r = r := rfl
@[simp, grind =] theorem PolicyParam.mk'_q_r (qr : PolicyParam N n_q n_r) :
    PolicyParam.mk' qr.q qr.r = qr := rfl
@[simp] theorem PolicyParam.zero_q : (0 : PolicyParam N n_q n_r).q = 0 := rfl
@[simp] theorem PolicyParam.zero_r : (0 : PolicyParam N n_q n_r).r = 0 := rfl
@[simp] theorem PolicyParam.add_q (qr₁ qr₂ : PolicyParam N n_q n_r) :
    (qr₁ + qr₂).q = qr₁.q + qr₂.q := rfl
@[simp] theorem PolicyParam.add_r (qr₁ qr₂ : PolicyParam N n_q n_r) :
    (qr₁ + qr₂).r = qr₁.r + qr₂.r := rfl
@[simp] theorem PolicyParam.sub_q (qr₁ qr₂ : PolicyParam N n_q n_r) :
    (qr₁ - qr₂).q = qr₁.q - qr₂.q := rfl
@[simp] theorem PolicyParam.sub_r (qr₁ qr₂ : PolicyParam N n_q n_r) :
    (qr₁ - qr₂).r = qr₁.r - qr₂.r := rfl
@[simp] theorem PolicyParam.smul_q (a : ℝ) (qr : PolicyParam N n_q n_r) :
    (a • qr).q = a • qr.q := rfl
@[simp] theorem PolicyParam.smul_r (a : ℝ) (qr : PolicyParam N n_q n_r) :
    (a • qr).r = a • qr.r := rfl
/-- Extensionality for `PolicyParam` via `q` and `r`. -/
theorem PolicyParam.ext {qr₁ qr₂ : PolicyParam N n_q n_r} (hq : qr₁.q = qr₂.q)
    (hr : qr₁.r = qr₂.r) : qr₁ = qr₂ := by
  rw [← PolicyParam.mk'_q_r qr₁, ← PolicyParam.mk'_q_r qr₂, hq, hr]

/-- Policy parameter component $(\mathbf{q}, r)$ of $\theta = ((\mathbf{q}, r), \gamma)$. -/
@[expose] def AugmentedParam.qr (θ : AugmentedParam N n_q n_r) : PolicyParam N n_q n_r :=
  θ.ofLp.1
/-- Stagewise parameter sequence $\mathbf{q}$ of $\theta = ((\mathbf{q}, r), \gamma)$. -/
@[expose] def AugmentedParam.q (θ : AugmentedParam N n_q n_r) : PolicySeqParam N n_q := θ.qr.q
/-- Time-invariant parameter vector $r$ of $\theta = ((\mathbf{q}, r), \gamma)$. -/
@[expose] def AugmentedParam.r (θ : AugmentedParam N n_q n_r) : Vec n_r := θ.qr.r
/-- Epigraph cost upper bound $\gamma$ of $\theta = ((\mathbf{q}, r), \gamma)$. -/
@[expose] def AugmentedParam.γ (θ : AugmentedParam N n_q n_r) : ℝ := θ.ofLp.2
/-- Construct an augmented decision vector $\theta = ((\mathbf{q}, r), \gamma)$ in `WithLp 2`. -/
@[expose] def AugmentedParam.mk' (qr : PolicyParam N n_q n_r) (γ : ℝ) :
    AugmentedParam N n_q n_r :=
  WithLp.toLp 2 (qr, γ)

@[simp, grind =] theorem AugmentedParam.qr_mk' (qr : PolicyParam N n_q n_r) (γ : ℝ) :
    (AugmentedParam.mk' qr γ).qr = qr := rfl
@[simp, grind =] theorem AugmentedParam.q_mk' (qr : PolicyParam N n_q n_r) (γ : ℝ) :
    (AugmentedParam.mk' qr γ).q = qr.q := rfl
@[simp, grind =] theorem AugmentedParam.r_mk' (qr : PolicyParam N n_q n_r) (γ : ℝ) :
    (AugmentedParam.mk' qr γ).r = qr.r := rfl
@[simp, grind =] theorem AugmentedParam.γ_mk' (qr : PolicyParam N n_q n_r) (γ : ℝ) :
    (AugmentedParam.mk' qr γ).γ = γ := rfl
@[simp, grind =] theorem AugmentedParam.mk'_qr_γ (θ : AugmentedParam N n_q n_r) :
    AugmentedParam.mk' θ.qr θ.γ = θ := rfl
/-- Extensionality for `AugmentedParam` via `qr` and `γ`. -/
theorem AugmentedParam.ext {θ₁ θ₂ : AugmentedParam N n_q n_r} (hqr : θ₁.qr = θ₂.qr)
    (hγ : θ₁.γ = θ₂.γ) : θ₁ = θ₂ := by
  rw [← AugmentedParam.mk'_qr_γ θ₁, ← AugmentedParam.mk'_qr_γ θ₂, hqr, hγ]

/-- State component $x_k$ of a `StageInput`. -/
@[expose] def StageInput.x (v : StageInput n_x n_u n_w n_d) : Vec n_x := v.ofLp.1.ofLp.1
/-- Control component $u_k$ of a `StageInput`. -/
@[expose] def StageInput.u (v : StageInput n_x n_u n_w n_d) : Vec n_u := v.ofLp.1.ofLp.2
/-- Stage disturbance component $w_k$ of a `StageInput`. -/
@[expose] def StageInput.w (v : StageInput n_x n_u n_w n_d) : Vec n_w := v.ofLp.2.ofLp.1
/-- Constant parametric uncertainty component $d$ of a `StageInput`. -/
@[expose] def StageInput.d (v : StageInput n_x n_u n_w n_d) : Vec n_d := v.ofLp.2.ofLp.2

/-- Causal state prefix $(x_0, \dots, x_k)$ extracted from $\mathbf{x}$ at stage $k$. -/
@[expose] def statePrefix (x : StateTraj N n_x) (k : Fin N) : StateHistory k.1 n_x :=
  WithLp.toLp 2 fun i : Fin (k.1 + 1) ↦ x ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩
@[simp, grind =] theorem statePrefix_apply (x : StateTraj N n_x) (k : Fin N)
    (i : Fin (k.1 + 1)) :
    statePrefix x k i = x ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ := rfl

/-- Causal policy-parameter prefix $(q_0, \dots, q_k)$ extracted from $\mathbf{q}$ at stage $k$. -/
@[expose] def policyPrefix (q : PolicySeqParam N n_q) (k : Fin N) : PolicyHistory k.1 n_q :=
  WithLp.toLp 2 fun i : Fin (k.1 + 1) ↦ q ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩
@[simp, grind =] theorem policyPrefix_apply (q : PolicySeqParam N n_q) (k : Fin N)
    (i : Fin (k.1 + 1)) : policyPrefix q k i = q ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ := rfl

/-- Euclidean Pythagorean identity $\|\mathbf{w}\|_2^2 = \sum_{k=0}^{N-1} \|w_k\|_2^2$. -/
theorem DistTraj.norm_sq_eq (w : DistTraj N n_w) : ‖w‖ ^ 2 = ∑ k : Fin N, ‖w k‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ Vec n_w) w

/-- Each stage disturbance norm squared is bounded by $\|\mathbf{w}\|_2^2$. -/
theorem DistTraj.norm_apply_sq_le (w : DistTraj N n_w) (k : Fin N) : ‖w k‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [DistTraj.norm_sq_eq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) (Finset.mem_univ k)

/-- Each stage disturbance norm is bounded by $\|\mathbf{w}\|_2$. -/
theorem DistTraj.norm_apply_le (w : DistTraj N n_w) (k : Fin N) : ‖w k‖ ≤ ‖w‖ := by
  have hsq := DistTraj.norm_apply_sq_le w k
  rwa [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq

/-- Euclidean Pythagorean identity $\|(\mathbf{w}, d)\|_2^2 = \|\mathbf{w}\|_2^2 + \|d\|_2^2$. -/
theorem Scenario.norm_sq_eq (sc : Scenario N n_w n_d) : ‖sc‖ ^ 2 = ‖sc.w‖ ^ 2 + ‖sc.d‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 sc

/-- Euclidean Pythagorean identity $\|\mathbf{x}\|_2^2 = \sum_{k=0}^N \|x_k\|_2^2$. -/
theorem StateTraj.norm_sq_eq (x : StateTraj N n_x) : ‖x‖ ^ 2 = ∑ k : Fin (N + 1), ‖x k‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin (N + 1) ↦ Vec n_x) x

/-- Each stage state norm squared is bounded by $\|\mathbf{x}\|_2^2$. -/
theorem StateTraj.norm_apply_sq_le (x : StateTraj N n_x) (k : Fin (N + 1)) :
    ‖x k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [StateTraj.norm_sq_eq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ k)

/-- Euclidean Pythagorean identity $\|\mathbf{u}\|_2^2 = \sum_{k=0}^{N-1} \|u_k\|_2^2$. -/
theorem ControlTraj.norm_sq_eq (u : ControlTraj N n_u) : ‖u‖ ^ 2 = ∑ k : Fin N, ‖u k‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ Vec n_u) u

/-- Each stage control norm squared is bounded by $\|\mathbf{u}\|_2^2$. -/
theorem ControlTraj.norm_apply_sq_le (u : ControlTraj N n_u) (k : Fin N) : ‖u k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [ControlTraj.norm_sq_eq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (Finset.mem_univ k)

/-- Euclidean Pythagorean identity $\|\mathbf{z}\|_2^2 = \|\mathbf{x}\|_2^2 + \|\mathbf{u}\|_2^2$.
-/
theorem SystemTraj.norm_sq_eq (z : SystemTraj N n_x n_u) : ‖z‖ ^ 2 = ‖z.x‖ ^ 2 + ‖z.u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z

/-- Stagewise norm-squared bound $\|x_k\|_2^2 + \|u_k\|_2^2 \le \|\mathbf{z}\|_2^2$. -/
theorem SystemTraj.norm_stage_sq_le (z : SystemTraj N n_x n_u) (k : Fin N) :
    ‖z.x k.castSucc‖ ^ 2 + ‖z.u k‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [SystemTraj.norm_sq_eq]
  exact add_le_add (StateTraj.norm_apply_sq_le z.x k.castSucc) (ControlTraj.norm_apply_sq_le z.u k)

/-- Euclidean Pythagorean identity on `StageInput`. -/
theorem StageInput.norm_sq_eq (v : StageInput n_x n_u n_w n_d) :
    ‖v‖ ^ 2 = ‖v.x‖ ^ 2 + ‖v.u‖ ^ 2 + (‖v.w‖ ^ 2 + ‖v.d‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Euclidean Pythagorean identity on `PolicyParam`. -/
theorem PolicyParam.norm_sq_eq (qr : PolicyParam N n_q n_r) :
    ‖qr‖ ^ 2 = ‖qr.q‖ ^ 2 + ‖qr.r‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 qr

/-- Euclidean Pythagorean identity on `AugmentedParam`. -/
theorem AugmentedParam.norm_sq_eq (θ : AugmentedParam N n_q n_r) :
    ‖θ‖ ^ 2 = ‖θ.qr‖ ^ 2 + ‖θ.γ‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 θ

/-- First coordinate projection on a `WithLp 2` product is $C^n$-smooth. -/
theorem contDiff_withLp_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : WithLp 2 (E × F) ↦ p.ofLp.1) :=
  contDiff_fst.comp WithLp.contDiff_ofLp

/-- Second coordinate projection on a `WithLp 2` product is $C^n$-smooth. -/
theorem contDiff_withLp_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : WithLp 2 (E × F) ↦ p.ofLp.2) :=
  contDiff_snd.comp WithLp.contDiff_ofLp

/-- Pairing two $C^n$-smooth maps into a `WithLp 2` product is $C^n$-smooth. -/
theorem contDiff_withLp_prodMk {H E F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : H → E} {g : H → F} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y : H ↦ WithLp.toLp 2 (f y, g y)) :=
  WithLp.contDiff_toLp.comp (hf.prodMk hg)

/-- State-trajectory projection `SystemTraj.x` is $C^n$-smooth. -/
theorem SystemTraj.contDiff_x {n : WithTop ℕ∞} :
    ContDiff ℝ n (@SystemTraj.x N n_x n_u) := contDiff_withLp_fst
/-- Control-trajectory projection `SystemTraj.u` is $C^n$-smooth. -/
theorem SystemTraj.contDiff_u {n : WithTop ℕ∞} :
    ContDiff ℝ n (@SystemTraj.u N n_x n_u) := contDiff_withLp_snd
/-- Disturbance-trajectory projection `Scenario.w` is $C^n$-smooth. -/
theorem Scenario.contDiff_w {n : WithTop ℕ∞} :
    ContDiff ℝ n (@Scenario.w N n_w n_d) := contDiff_withLp_fst
/-- Constant-uncertainty projection `Scenario.d` is $C^n$-smooth. -/
theorem Scenario.contDiff_d {n : WithTop ℕ∞} :
    ContDiff ℝ n (@Scenario.d N n_w n_d) := contDiff_withLp_snd
/-- Policy-sequence projection `PolicyParam.q` is $C^n$-smooth. -/
theorem PolicyParam.contDiff_q {n : WithTop ℕ∞} :
    ContDiff ℝ n (@PolicyParam.q N n_q n_r) := contDiff_withLp_fst
/-- Time-invariant policy-parameter projection `PolicyParam.r` is $C^n$-smooth. -/
theorem PolicyParam.contDiff_r {n : WithTop ℕ∞} :
    ContDiff ℝ n (@PolicyParam.r N n_q n_r) := contDiff_withLp_snd
/-- Policy-parameter projection `AugmentedParam.qr` is $C^n$-smooth. -/
theorem AugmentedParam.contDiff_qr {n : WithTop ℕ∞} :
    ContDiff ℝ n (@AugmentedParam.qr N n_q n_r) := contDiff_withLp_fst
/-- Epigraph scalar projection `AugmentedParam.γ` is $C^n$-smooth. -/
theorem AugmentedParam.contDiff_γ {n : WithTop ℕ∞} :
    ContDiff ℝ n (@AugmentedParam.γ N n_q n_r) := contDiff_withLp_snd
/-- Causal state-prefix extraction `statePrefix · k` is $C^n$-smooth. -/
theorem contDiff_statePrefix (k : Fin N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : StateTraj N n_x ↦ statePrefix x k) :=
  contDiff_piLp' 2 fun i ↦
    contDiff_piLp_apply 2 (i := (⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ : Fin (N + 1)))
/-- Causal policy-prefix extraction `policyPrefix · k` is $C^n$-smooth. -/
theorem contDiff_policyPrefix (k : Fin N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : PolicySeqParam N n_q ↦ policyPrefix q k) :=
  contDiff_piLp' 2 fun i ↦
    contDiff_piLp_apply 2 (i := (⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ : Fin N))

end CarrierAPI

/-! ### 2. `RobustControlProblem`, Product Uncertainty Sets, `IsC1Problem`, and Compactness -/

/-- Finite-horizon nonlinear discrete-time robust optimal control problem over horizon $N$. -/
@[ext]
structure RobustControlProblem (N n_x n_u n_w n_d n_q n_r n_g : ℕ) where
  /-- Initial state $\hat{x} \in \mathbb{R}^{n_x}$ at time $k = 0$. -/
  initState : Vec n_x
  /-- Stage transition dynamics $f_k(x_k, u_k, w_k, d)$ for $k \in \{0, \dots, N - 1\}$. -/
  dynamics : Fin N → Vec n_x → Vec n_u → Vec n_w → Vec n_d → Vec n_x
  /-- Causal dynamic feedback policy $\pi_k(x_0, \dots, x_k; q_0, \dots, q_k, r)$. -/
  policy : ∀ k : Fin N, StateHistory k.1 n_x → PolicyHistory k.1 n_q → Vec n_r → Vec n_u
  /-- Terminal cost $J_f(x_N, \mathbf{w}, d)$ typed on `DistTraj N n_w` so dependence on the
  disturbance trajectory (including its final stage when $N \ge 1$) remains total for $N = 0$. -/
  terminalCost : Vec n_x → DistTraj N n_w → Vec n_d → ℝ
  /-- Stage cost $\ell_k(x_k, u_k, w_k, d)$ for $k \in \{0, \dots, N - 1\}$. -/
  stageCost : Fin N → Vec n_x → Vec n_u → Vec n_w → Vec n_d → ℝ
  /-- Vector-valued stage constraint $g_k(x_k, u_k, w_k, d) \in \mathbb{R}^{n_g}$. -/
  stageConstraint : Fin N → Vec n_x → Vec n_u → Vec n_w → Vec n_d → Vec n_g
  /-- Stagewise time-varying disturbance set $\mathbb{W} \subseteq \mathbb{R}^{n_w}$. -/
  distSet : Set (Vec n_w)
  /-- Constant parametric uncertainty set $\mathbb{D} \subseteq \mathbb{R}^{n_d}$. -/
  constDistSet : Set (Vec n_d)

namespace RobustControlProblem

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

/-- Construct a `RobustControlProblem` with memoryless policy $u_k = \pi_{0,k}(x_k, q_k, r)$. -/
@[expose] def ofMemorylessPolicy (initState : Vec n_x)
    (dynamics : Fin N → Vec n_x → Vec n_u → Vec n_w → Vec n_d → Vec n_x)
    (π₀ : Fin N → Vec n_x → Vec n_q → Vec n_r → Vec n_u)
    (terminalCost : Vec n_x → DistTraj N n_w → Vec n_d → ℝ)
    (stageCost : Fin N → Vec n_x → Vec n_u → Vec n_w → Vec n_d → ℝ)
    (stageConstraint : Fin N → Vec n_x → Vec n_u → Vec n_w → Vec n_d → Vec n_g)
    (distSet : Set (Vec n_w)) (constDistSet : Set (Vec n_d)) :
    RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g :=
  { initState := initState, dynamics := dynamics,
    policy := fun k xh qh r ↦ π₀ k (xh (Fin.last k.1)) (qh (Fin.last k.1)) r,
    terminalCost := terminalCost, stageCost := stageCost, stageConstraint := stageConstraint,
    distSet := distSet, constDistSet := constDistSet }

/-- Horizon disturbance product set $\mathbb{W}^N = \{\mathbf{w} \mid \forall k,\, w_k \in
\mathbb{W}\}$. -/
def distTrajSet (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g) : Set (DistTraj N n_w) :=
  {w | ∀ k : Fin N, w k ∈ P.distSet}
/-- Definitional unfolding of `RobustControlProblem.distTrajSet`. -/
theorem distTrajSet_def (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g) :
    P.distTrajSet = {w | ∀ k : Fin N, w k ∈ P.distSet} := by unfold distTrajSet; rfl
@[simp, grind =] theorem mem_distTrajSet_iff
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} {w : DistTraj N n_w} :
    w ∈ P.distTrajSet ↔ ∀ k : Fin N, w k ∈ P.distSet := by rw [distTrajSet_def]; exact Iff.rfl

/-- Full scenario uncertainty set $\mathbb{W}^N \times \mathbb{D}$. -/
def uncertaintySet (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g) :
    Set (Scenario N n_w n_d) := {sc | sc.w ∈ P.distTrajSet ∧ sc.d ∈ P.constDistSet}
/-- Definitional unfolding of `RobustControlProblem.uncertaintySet`. -/
theorem uncertaintySet_def (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g) :
    P.uncertaintySet = {sc | sc.w ∈ P.distTrajSet ∧ sc.d ∈ P.constDistSet} := by
  unfold uncertaintySet; rfl
@[simp, grind =] theorem mem_uncertaintySet_iff
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} {sc : Scenario N n_w n_d} :
    sc ∈ P.uncertaintySet ↔ sc.w ∈ P.distTrajSet ∧ sc.d ∈ P.constDistSet := by
  rw [uncertaintySet_def]; exact Iff.rfl

/-- Joint $C^1$ regularity of dynamics, causal policies, terminal cost, stage costs, and stage
constraints on their Euclidean `WithLp 2` input spaces. -/
structure IsC1Problem (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g) : Prop where
  /-- Each stage transition map $f_k$ is jointly $C^1$ on `StageInput`. -/
  contDiff_dynamics : ∀ k : Fin N,
    ContDiff ℝ 1 (fun v : StageInput n_x n_u n_w n_d ↦ P.dynamics k v.x v.u v.w v.d)
  /-- Each stage feedback policy $\pi_k$ is jointly $C^1$ on `PolicyInput`. -/
  contDiff_policy : ∀ k : Fin N,
    ContDiff ℝ 1 (fun v : PolicyInput k.1 n_x n_q n_r ↦
      P.policy k v.ofLp.1 v.ofLp.2.ofLp.1 v.ofLp.2.ofLp.2)
  /-- The terminal cost $J_f$ is jointly $C^1$ on `TerminalInput`. -/
  contDiff_terminalCost :
    ContDiff ℝ 1 (fun v : TerminalInput N n_x n_w n_d ↦
      P.terminalCost v.ofLp.1 v.ofLp.2.w v.ofLp.2.d)
  /-- Each stage cost $\ell_k$ is jointly $C^1$ on `StageInput`. -/
  contDiff_stageCost : ∀ k : Fin N,
    ContDiff ℝ 1 (fun v : StageInput n_x n_u n_w n_d ↦ P.stageCost k v.x v.u v.w v.d)
  /-- Each stage constraint $g_k$ is jointly $C^1$ on `StageInput`. -/
  contDiff_stageConstraint : ∀ k : Fin N,
    ContDiff ℝ 1 (fun v : StageInput n_x n_u n_w n_d ↦ P.stageConstraint k v.x v.u v.w v.d)

namespace IsC1Problem
section Comp
variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Composition of a $C^1$ stage transition map $f_k$ with $C^1$ argument maps. -/
theorem contDiff_dynamics_comp (hC1 : P.IsC1Problem) (k : Fin N)
    {fx : H → Vec n_x} {fu : H → Vec n_u} {fw : H → Vec n_w} {fd : H → Vec n_d}
    (hx : ContDiff ℝ 1 fx) (hu : ContDiff ℝ 1 fu) (hw : ContDiff ℝ 1 fw) (hd : ContDiff ℝ 1 fd) :
    ContDiff ℝ 1 (fun y ↦ P.dynamics k (fx y) (fu y) (fw y) (fd y)) :=
  (hC1.contDiff_dynamics k).comp
    (contDiff_withLp_prodMk (contDiff_withLp_prodMk hx hu) (contDiff_withLp_prodMk hw hd))

/-- Composition of a $C^1$ stage feedback policy $\pi_k$ with $C^1$ argument maps. -/
theorem contDiff_policy_comp (hC1 : P.IsC1Problem) (k : Fin N)
    {fx : H → StateHistory k.1 n_x} {fq : H → PolicyHistory k.1 n_q} {fr : H → Vec n_r}
    (hx : ContDiff ℝ 1 fx) (hq : ContDiff ℝ 1 fq) (hr : ContDiff ℝ 1 fr) :
    ContDiff ℝ 1 (fun y ↦ P.policy k (fx y) (fq y) (fr y)) :=
  (hC1.contDiff_policy k).comp (contDiff_withLp_prodMk hx (contDiff_withLp_prodMk hq hr))

/-- Composition of a $C^1$ terminal cost $J_f$ with $C^1$ argument maps. -/
theorem contDiff_terminalCost_comp (hC1 : P.IsC1Problem)
    {fx : H → Vec n_x} {fw : H → DistTraj N n_w} {fd : H → Vec n_d}
    (hx : ContDiff ℝ 1 fx) (hw : ContDiff ℝ 1 fw) (hd : ContDiff ℝ 1 fd) :
    ContDiff ℝ 1 (fun y ↦ P.terminalCost (fx y) (fw y) (fd y)) :=
  hC1.contDiff_terminalCost.comp (contDiff_withLp_prodMk hx (contDiff_withLp_prodMk hw hd))

/-- Composition of a $C^1$ stage cost $\ell_k$ with $C^1$ argument maps. -/
theorem contDiff_stageCost_comp (hC1 : P.IsC1Problem) (k : Fin N)
    {fx : H → Vec n_x} {fu : H → Vec n_u} {fw : H → Vec n_w} {fd : H → Vec n_d}
    (hx : ContDiff ℝ 1 fx) (hu : ContDiff ℝ 1 fu) (hw : ContDiff ℝ 1 fw) (hd : ContDiff ℝ 1 fd) :
    ContDiff ℝ 1 (fun y ↦ P.stageCost k (fx y) (fu y) (fw y) (fd y)) :=
  (hC1.contDiff_stageCost k).comp
    (contDiff_withLp_prodMk (contDiff_withLp_prodMk hx hu) (contDiff_withLp_prodMk hw hd))

/-- Composition of a $C^1$ stage constraint $g_k$ with $C^1$ argument maps. -/
theorem contDiff_stageConstraint_comp (hC1 : P.IsC1Problem) (k : Fin N)
    {fx : H → Vec n_x} {fu : H → Vec n_u} {fw : H → Vec n_w} {fd : H → Vec n_d}
    (hx : ContDiff ℝ 1 fx) (hu : ContDiff ℝ 1 fu) (hw : ContDiff ℝ 1 fw) (hd : ContDiff ℝ 1 fd) :
    ContDiff ℝ 1 (fun y ↦ P.stageConstraint k (fx y) (fu y) (fw y) (fd y)) :=
  (hC1.contDiff_stageConstraint k).comp
    (contDiff_withLp_prodMk (contDiff_withLp_prodMk hx hu) (contDiff_withLp_prodMk hw hd))
end Comp
end IsC1Problem

/-- Nonemptiness and compactness of $\mathbb{W}$ and $\mathbb{D}$. -/
structure IsCompactUncertainty (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g) : Prop where
  /-- The stagewise disturbance set $\mathbb{W}$ is nonempty. -/
  distSet_nonempty : P.distSet.Nonempty
  /-- The stagewise disturbance set $\mathbb{W}$ is compact. -/
  isCompact_distSet : IsCompact P.distSet
  /-- The constant parametric uncertainty set $\mathbb{D}$ is nonempty. -/
  constDistSet_nonempty : P.constDistSet.Nonempty
  /-- The constant parametric uncertainty set $\mathbb{D}$ is compact. -/
  isCompact_constDistSet : IsCompact P.constDistSet

namespace IsCompactUncertainty
variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

/-- Nonemptiness of $\mathbb{W}^N$ when $\mathbb{W}$ is nonempty. -/
theorem nonempty_distTrajSet (hU : P.IsCompactUncertainty) : P.distTrajSet.Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hU.distSet_nonempty
  exact ⟨WithLp.toLp 2 (fun _ : Fin N ↦ w₀), fun _ ↦ hw₀⟩

/-- Compactness of $\mathbb{W}^N$ in `DistTraj N n_w` when $\mathbb{W}$ is compact. -/
theorem isCompact_distTrajSet (hU : P.IsCompactUncertainty) : IsCompact P.distTrajSet := by
  have himg : (@WithLp.toLp 2 (Fin N → Vec n_w)) '' (Set.univ.pi fun _ : Fin N ↦ P.distSet) =
      P.distTrajSet := by
    ext w; exact ⟨by rintro ⟨f, hf, rfl⟩ k; exact hf k (mem_univ k),
      fun hw ↦ ⟨w.ofLp, fun k _ ↦ hw k, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ hU.isCompact_distSet).image
    (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

/-- Nonemptiness of $\mathbb{W}^N \times \mathbb{D}$ under `IsCompactUncertainty`. -/
theorem nonempty_uncertaintySet (hU : P.IsCompactUncertainty) : P.uncertaintySet.Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hU.nonempty_distTrajSet; obtain ⟨d₀, hd₀⟩ := hU.constDistSet_nonempty
  exact ⟨Scenario.mk' w₀ d₀, hw₀, hd₀⟩

/-- Compactness of $\mathbb{W}^N \times \mathbb{D}$ in `Scenario N n_w n_d`. -/
theorem isCompact_uncertaintySet (hU : P.IsCompactUncertainty) : IsCompact P.uncertaintySet := by
  have himg : (@WithLp.toLp 2 (DistTraj N n_w × Vec n_d)) '' (P.distTrajSet ×ˢ P.constDistSet) =
      P.uncertaintySet := by
    ext sc; exact ⟨by rintro ⟨⟨w, d⟩, ⟨hw, hd⟩, rfl⟩; exact ⟨hw, hd⟩,
      fun ⟨hw, hd⟩ ↦ ⟨sc.ofLp, ⟨hw, hd⟩, rfl⟩⟩
  rw [← himg]
  exact (hU.isCompact_distTrajSet.prod hU.isCompact_constDistSet).image
    (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous
end IsCompactUncertainty
end RobustControlProblem
end Papers.arxiv_2303_08540
