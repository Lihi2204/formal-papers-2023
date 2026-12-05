module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01971.Problem
public import Papers.arxiv_2310_01971.SQPSubproblemAndMerit
public import Papers.arxiv_2310_01971.SequentialOptimality

import PaperLib.Optimization.Conic.LorentzJordan

/-!
# VOMF Procedure and Stabilized SQP Algorithm

Formalization of Algorithm 2 (`main.tex:1393-1426`) and Algorithm 3 (`main.tex:1431-1455`)
of Fukuda and Okabe (`arXiv:2310.01971`), together with cone/monotonicity
invariants of generated trajectories and basic optimality-measure residual bounds:

1. **VOMF box/cone projections and transition (Algorithm 2)**:
   `VomfIterateKind`, `projBoxEq`, `socBoxSet`, `projBoxSoc`, `vomfKind`, `vomfUpdate`.
2. **Stabilized SQP trajectory specification (Algorithm 3)**:
   `IsSqpAKKT2Seq` (including `HSeq` and `MSeq = H_k + ρ_k⁻¹ Dh(x^k)ᵀ Dh(x^k)`), `.kind`,
   `isSymm_MSeq`, `omegaBar_succ_mem_cone`, `omega_mem_cone`, `rho_pos`, `rho_antitone`,
   `phi_psi_gamma_pos`, `phi_antitone`, `psi_antitone`, `gamma_antitone`.
3. **Measure bounds and feasibility stationarity**:
   `akkt2OptimalityMeasure_bounds`, `IsStationaryFeasibilityMeasure`.

## Main declarations

In `Papers.arxiv_2310_01971.SocpProblem`:
- `VomfIterateKind`, `projBoxEq`, `socBoxSet`, `projBoxSoc`, `vomfKind`, `vomfUpdate`.
- `IsSqpAKKT2Seq`, `IsSqpAKKT2Seq.kind`, `IsSqpAKKT2Seq.isSymm_MSeq`,
  `IsSqpAKKT2Seq.omegaBar_succ_mem_cone`, `IsSqpAKKT2Seq.omega_mem_cone`,
  `IsSqpAKKT2Seq.rho_pos`, `IsSqpAKKT2Seq.rho_antitone`,
  `IsSqpAKKT2Seq.phi_psi_gamma_pos`, `IsSqpAKKT2Seq.phi_antitone`,
  `IsSqpAKKT2Seq.psi_antitone`, `IsSqpAKKT2Seq.gamma_antitone`.
- `akkt2OptimalityMeasure_bounds`, `IsStationaryFeasibilityMeasure`.

## Source correspondence

Anchored to `main.tex`: Algorithm 2 (lines 1393–1426),
Algorithm 3 (lines 1431–1455), and the feasibility stationarity conclusion in
Theorem 5.2 (lines 1470–1474).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone
open scoped Topology BigOperators InnerProductSpace Gradient

namespace SocpProblem

/-! ### 1. VOMF Procedure (Algorithm 2) and Stabilized SQP Algorithm (Algorithm 3) -/

section VomfAndAlgorithm

/-- Iteration classification produced by the VOMF procedure (Algorithm 2, `main.tex:1393-1426`). -/
inductive VomfIterateKind : Type
  | V | O | M | F
  deriving DecidableEq, Repr

/-- Componentwise projection onto the box `[-μMax, μMax]^p` (`main.tex:1416`). -/
def projBoxEq {p : ℕ} (μMax : ℝ) (μ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j ↦ max (-μMax) (min μMax (μ.ofLp j)))

/-- Definitional unfolding of `SocpProblem.projBoxEq`. -/
theorem projBoxEq_def {p : ℕ} (μMax : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    projBoxEq μMax μ = WithLp.toLp 2 (fun j ↦ max (-μMax) (min μMax (μ.ofLp j))) := by rfl

/-- Each coordinate of `projBoxEq μMax μ` lies in `[-μMax, μMax]` when `0 ≤ μMax`. -/
lemma mem_projBoxEq {p : ℕ} {μMax : ℝ} (hμ : 0 ≤ μMax) (μ : EuclideanSpace ℝ (Fin p))
    (j : Fin p) : -μMax ≤ (projBoxEq μMax μ).ofLp j ∧ (projBoxEq μMax μ).ofLp j ≤ μMax := by
  simp only [projBoxEq_def, WithLp.ofLp_toLp]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Box-constrained Lorentz cone `D_i = {w ∈ K_i | -ωMax e ≤ w ≤ ωMax e}` (`main.tex:1417`). -/
def socBoxSet (m : ℕ) (ωMax : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {w | w ∈ euclideanLorentz m ∧ ∀ l, -ωMax ≤ w.ofLp l ∧ w.ofLp l ≤ ωMax}

/-- Membership characterization for `SocpProblem.socBoxSet`. -/
@[simp, grind =] theorem mem_socBoxSet_iff {m : ℕ} {ωMax : ℝ}
    {w : EuclideanSpace ℝ (Fin (m + 1))} :
    w ∈ socBoxSet m ωMax ↔
      w ∈ euclideanLorentz m ∧ ∀ l, -ωMax ≤ w.ofLp l ∧ w.ofLp l ≤ ωMax := Iff.rfl

/-- Nonemptiness of `SocpProblem.socBoxSet` for `0 ≤ ωMax`. -/
lemma socBoxSet_nonempty {m : ℕ} {ωMax : ℝ} (hω : 0 ≤ ωMax) : (socBoxSet m ωMax).Nonempty :=
  ⟨0, (euclideanLorentz m).zero_mem, fun _ ↦ ⟨by simp [hω], by simp [hω]⟩⟩

/-- Convexity of `SocpProblem.socBoxSet`. -/
lemma socBoxSet_convex (m : ℕ) (ωMax : ℝ) : Convex ℝ (socBoxSet m ωMax) := by
  intro u hu v hv a b ha hb hab
  refine ⟨(euclideanLorentz m).convex hu.1 hv.1 ha hb hab, fun l ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc -ωMax = a * (-ωMax) + b * (-ωMax) := by rw [← add_mul, hab, one_mul]
      _ ≤ a * u.ofLp l + b * v.ofLp l := add_le_add
        (mul_le_mul_of_nonneg_left (hu.2 l).1 ha) (mul_le_mul_of_nonneg_left (hv.2 l).1 hb)
  · calc a * u.ofLp l + b * v.ofLp l ≤ a * ωMax + b * ωMax :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.2 l).2 ha)
            (mul_le_mul_of_nonneg_left (hv.2 l).2 hb)
      _ = ωMax := by rw [← add_mul, hab, one_mul]

/-- Closedness of `SocpProblem.socBoxSet`. -/
lemma socBoxSet_isClosed (m : ℕ) (ωMax : ℝ) : IsClosed (socBoxSet m ωMax) := by
  have hbox : IsClosed {w : EuclideanSpace ℝ (Fin (m + 1)) |
      ∀ l, -ωMax ≤ w.ofLp l ∧ w.ofLp l ≤ ωMax} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun l ↦ (isClosed_le continuous_const (PiLp.continuous_apply 2 _ l)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ l) continuous_const)
  exact (euclideanLorentz m).isClosed.inter hbox

/-- Euclidean metric projection onto `socBoxSet m ωMax` (`main.tex:1411, 1417`). -/
noncomputable def projBoxSoc {m : ℕ} (ωMax : ℝ) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  if hω : 0 ≤ ωMax then
    Classical.choose (exists_norm_eq_iInf_of_complete_convex (socBoxSet_nonempty hω)
      (socBoxSet_isClosed m ωMax).isComplete (socBoxSet_convex m ωMax) w)
  else 0

/-- `projBoxSoc ωMax w` lies in `euclideanLorentz m` when `0 ≤ ωMax`. -/
lemma projBoxSoc_mem_cone {m : ℕ} {ωMax : ℝ} (hω : 0 ≤ ωMax)
    (w : EuclideanSpace ℝ (Fin (m + 1))) : projBoxSoc ωMax w ∈ euclideanLorentz m := by
  simp only [projBoxSoc, hω, ↓reduceDIte]
  exact (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex (socBoxSet_nonempty hω)
    (socBoxSet_isClosed m ωMax).isComplete (socBoxSet_convex m ωMax) w)).1.1

/-- Coordinates of `projBoxSoc ωMax w` lie in `[-ωMax, ωMax]` when `0 ≤ ωMax`. -/
lemma projBoxSoc_mem_box {m : ℕ} {ωMax : ℝ} (hω : 0 ≤ ωMax)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (l : Fin (m + 1)) :
    -ωMax ≤ (projBoxSoc ωMax w).ofLp l ∧ (projBoxSoc ωMax w).ofLp l ≤ ωMax := by
  simp only [projBoxSoc, hω, ↓reduceDIte]
  exact (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex (socBoxSet_nonempty hω)
    (socBoxSet_isClosed m ωMax).isComplete (socBoxSet_convex m ωMax) w)).1.2 l

/-- Whenever the unconstrained cone projection lies in `socBoxSet m ωMax`, `projBoxSoc` equals
the unconstrained cone projection. -/
lemma projBoxSoc_eq_proj_of_proj_mem {m : ℕ} {ωMax : ℝ} (hω : 0 ≤ ωMax)
    {w : EuclideanSpace ℝ (Fin (m + 1))}
    (hmem : (euclideanLorentz m).proj w ∈ socBoxSet m ωMax) :
    projBoxSoc ωMax w = (euclideanLorentz m).proj w := by
  set p := projBoxSoc ωMax w
  set q := (euclideanLorentz m).proj w
  have hp_mem : p ∈ socBoxSet m ωMax := by
    simp only [p, projBoxSoc, hω, ↓reduceDIte]
    exact (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex (socBoxSet_nonempty hω)
      (socBoxSet_isClosed m ωMax).isComplete (socBoxSet_convex m ωMax) w)).1
  have hp_min : ‖w - p‖ = ⨅ y : socBoxSet m ωMax, ‖w - ↑y‖ := by
    simp only [p, projBoxSoc, hω, ↓reduceDIte]
    exact (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex (socBoxSet_nonempty hω)
      (socBoxSet_isClosed m ωMax).isComplete (socBoxSet_convex m ωMax) w)).2
  have hp_le : ⟪w - p, q - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (socBoxSet_convex m ωMax) hp_mem).mp hp_min q hmem
  have hq_le : ⟪q - w, q - p⟫_ℝ ≤ 0 := by
    have h1 : ⟪w - q, q⟫_ℝ = 0 := (euclideanLorentz m).inner_sub_proj_self w
    have h2 : ⟪p, w - q⟫_ℝ ≤ 0 :=
      ProperCone.mem_polar_iff.mp ((euclideanLorentz m).sub_proj_mem_polar w) p hp_mem.1
    rw [show q - w = -(w - q) by abel, inner_neg_left, inner_sub_right, h1, zero_sub, neg_neg,
      real_inner_comm]
    exact h2
  have hnorm_sq : ‖q - p‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq,
      show ⟪q - p, q - p⟫_ℝ = ⟪w - p, q - p⟫_ℝ + ⟪q - w, q - p⟫_ℝ by
        rw [← inner_add_left]; congr 1; abel]
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq
    (sq_nonneg _))))).symm

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Iterate classification rule of the VOMF procedure (Algorithm 2, `main.tex:1397-1424`). -/
noncomputable def vomfKind (κ : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (μBar : EuclideanSpace ℝ (Fin p)) (ωBar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (μCur : EuclideanSpace ℝ (Fin p)) (ωCur : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε φ ψ γ : ℝ) : VomfIterateKind :=
  if P.vomfPhi κ xNext μBar ωBar ρ ε ≤ (1 / 2 : ℝ) * φ then .V
  else if P.vomfPsi κ xNext μBar ωBar ρ ε ≤ (1 / 2 : ℝ) * ψ then .O
  else if ‖P.sqpMeritGrad ρ μCur ωCur xNext‖ ≤ γ then .M else .F

/-- Definitional unfolding of `SocpProblem.vomfKind`. -/
theorem vomfKind_def (κ : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (μBar : EuclideanSpace ℝ (Fin p)) (ωBar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (μCur : EuclideanSpace ℝ (Fin p)) (ωCur : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε φ ψ γ : ℝ) :
    P.vomfKind κ xNext μBar ωBar μCur ωCur ρ ε φ ψ γ =
      (if P.vomfPhi κ xNext μBar ωBar ρ ε ≤ (1 / 2 : ℝ) * φ then .V
      else if P.vomfPsi κ xNext μBar ωBar ρ ε ≤ (1 / 2 : ℝ) * ψ then .O
      else if ‖P.sqpMeritGrad ρ μCur ωCur xNext‖ ≤ γ then .M else .F) := by rfl

/-- State transition `(μ^{k+1}, ω^{k+1}, φ_{k+1}, ψ_{k+1}, γ_{k+1})` of Algorithm 2. -/
noncomputable def vomfUpdate (κ μMax ωMax : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (μBar : EuclideanSpace ℝ (Fin p)) (ωBar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (μCur : EuclideanSpace ℝ (Fin p)) (ωCur : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε φ ψ γ : ℝ) :
    EuclideanSpace ℝ (Fin p) × ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) × ℝ × ℝ × ℝ :=
  match P.vomfKind κ xNext μBar ωBar μCur ωCur ρ ε φ ψ γ with
  | .V => (μBar, ωBar, (1 / 2 : ℝ) * φ, ψ, γ)
  | .O => (μBar, ωBar, φ, (1 / 2 : ℝ) * ψ, γ)
  | .M => (projBoxEq μMax (μCur - ρ⁻¹ • P.eqCon xNext),
      fun i ↦ projBoxSoc ωMax (ωCur i - ρ⁻¹ • P.socCon i xNext), φ, ψ, (1 / 2 : ℝ) * γ)
  | .F => (μCur, ωCur, φ, ψ, γ)

/-- Definitional unfolding of `SocpProblem.vomfUpdate`. -/
theorem vomfUpdate_def (κ μMax ωMax : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (μBar : EuclideanSpace ℝ (Fin p)) (ωBar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (μCur : EuclideanSpace ℝ (Fin p)) (ωCur : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε φ ψ γ : ℝ) :
    P.vomfUpdate κ μMax ωMax xNext μBar ωBar μCur ωCur ρ ε φ ψ γ =
      match P.vomfKind κ xNext μBar ωBar μCur ωCur ρ ε φ ψ γ with
      | .V => (μBar, ωBar, (1 / 2 : ℝ) * φ, ψ, γ)
      | .O => (μBar, ωBar, φ, (1 / 2 : ℝ) * ψ, γ)
      | .M => (projBoxEq μMax (μCur - ρ⁻¹ • P.eqCon xNext),
          fun i ↦ projBoxSoc ωMax (ωCur i - ρ⁻¹ • P.socCon i xNext), φ, ψ, (1 / 2 : ℝ) * γ)
      | .F => (μCur, ωCur, φ, ψ, γ) := by rfl

/-- `vomfUpdate` preserves conic membership of the updated second-order cone multipliers. -/
lemma vomfUpdate_snd_mem_cone {κ μMax ωMax : ℝ} (hωMax : 0 ≤ ωMax)
    (xNext : EuclideanSpace ℝ (Fin n)) (μBar : EuclideanSpace ℝ (Fin p))
    (ωBar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (μCur : EuclideanSpace ℝ (Fin p)) (ωCur : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (hωBar : ∀ i, ωBar i ∈ euclideanLorentz (d i))
    (hωCur : ∀ i, ωCur i ∈ euclideanLorentz (d i)) (ρ ε φ ψ γ : ℝ) (i : Fin r) :
    (P.vomfUpdate κ μMax ωMax xNext μBar ωBar μCur ωCur ρ ε φ ψ γ).2.1 i ∈
      euclideanLorentz (d i) := by
  rw [vomfUpdate_def]
  cases P.vomfKind κ xNext μBar ωBar μCur ωCur ρ ε φ ψ γ with
  | V | O => exact hωBar i
  | M => exact projBoxSoc_mem_cone hωMax _
  | F => exact hωCur i

/-- Trajectory of Algorithm 3 (`main.tex:1431-1455`) for `P`. -/
structure IsSqpAKKT2Seq where
  /-- Line-search sufficient decrease parameter `τ ∈ (0, 1)`. -/
  τ : ℝ
  /-- Auxiliary algorithm constant `α ∈ (0, 1)`. -/
  α : ℝ
  /-- Backtracking shrinkage ratio `β ∈ (0, 1)`. -/
  β : ℝ
  /-- VOMF combination weight `κ ∈ (0, 1)`. -/
  κ : ℝ
  /-- Equality-multiplier safeguard bound `μ_max > 0`. -/
  μMax : ℝ
  /-- Conic-multiplier safeguard bound `ω_max > 0`. -/
  ωMax : ℝ
  hτ : 0 < τ ∧ τ < 1
  hα : 0 < α ∧ α < 1
  hβ : 0 < β ∧ β < 1
  hκ : 0 < κ ∧ κ < 1
  hμMax : 0 < μMax
  hωMax : 0 < ωMax
  /-- Primal iterate sequence `x^k`. -/
  xSeq : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Equality multiplier sequence `μ^k`. -/
  μSeq : ℕ → EuclideanSpace ℝ (Fin p)
  /-- Candidate equality multiplier sequence `μ̄^k`. -/
  μBarSeq : ℕ → EuclideanSpace ℝ (Fin p)
  /-- Second-order cone multiplier sequence `ω^k`. -/
  ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))
  /-- Candidate second-order cone multiplier sequence `ω̄^k`. -/
  ωBarSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))
  /-- Penalty parameter sequence `ρ_k`. -/
  ρSeq : ℕ → ℝ
  /-- Primal-priority VOMF threshold sequence `φ_k`. -/
  φSeq : ℕ → ℝ
  /-- Dual-priority VOMF threshold sequence `ψ_k`. -/
  ψSeq : ℕ → ℝ
  /-- Merit-gradient VOMF threshold sequence `γ_k`. -/
  γSeq : ℕ → ℝ
  /-- Active-set tolerance sequence `ε_k > 0` with `ε_k → 0`. -/
  εSeq : ℕ → ℝ
  /-- Accepted Armijo step-size sequence `β^{ℓ_k}`. -/
  stepSeq : ℕ → ℝ
  /-- Lagrangian Hessian (or symmetric approximation) `H_k` (`main.tex:1321, 1334`). -/
  HSeq : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Stabilized subproblem matrix `M_k = H_k + ρ_k⁻¹ Dh(x^k)ᵀ Dh(x^k)` (`main.tex:1334`). -/
  MSeq : ℕ → Matrix (Fin n) (Fin n) ℝ
  (hφ0 : 0 < φSeq 0) (hψ0 : 0 < ψSeq 0) (hγ0 : 0 < γSeq 0) (hρ0 : 0 < ρSeq 0)
  (hμBar0 : μBarSeq 0 = μSeq 0) (hωBar0 : ωBarSeq 0 = ωSeq 0)
  hω0 : ∀ i, ωSeq 0 i ∈ euclideanLorentz (d i)
  hε_pos : ∀ k, 0 < εSeq k
  hε_tendsto : Tendsto εSeq atTop (𝓝 0)
  hHsym : ∀ k, (HSeq k).IsSymm
  hM_eq : ∀ k, MSeq k = HSeq k + (ρSeq k)⁻¹ •
    ((jacobianMatrix P.eqCon (xSeq k))ᵀ * jacobianMatrix P.eqCon (xSeq k))
  hstep : ∀ k,
    (‖P.sqpMeritGrad (ρSeq k) (μSeq k) (ωSeq k) (xSeq k)‖ = 0 ∧
      xSeq (k + 1) = xSeq k ∧
      μBarSeq (k + 1) = μSeq k - (ρSeq k)⁻¹ • P.eqCon (xSeq (k + 1)) ∧
      ωBarSeq (k + 1) = fun i ↦
        (euclideanLorentz (d i)).proj (ωSeq k i - (ρSeq k)⁻¹ • P.socCon i (xSeq (k + 1)))) ∨
    (‖P.sqpMeritGrad (ρSeq k) (μSeq k) (ωSeq k) (xSeq k)‖ ≠ 0 ∧ (MSeq k).IsSymm ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → 0 < ξ.ofLp ⬝ᵥ (MSeq k *ᵥ ξ.ofLp)) ∧
      ∃ (pVec : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ),
        (pVec, ωBarSeq (k + 1)) ∈ P.sqpSubproblemFeasible (xSeq k) (ωSeq k) (ρSeq k) ∧
        (∀ ξ χ, (ξ, χ) ∈ P.sqpSubproblemFeasible (xSeq k) (ωSeq k) (ρSeq k) →
          P.sqpSubproblemObj (xSeq k) (μSeq k) (MSeq k) (ρSeq k) pVec (ωBarSeq (k + 1)) ≤
            P.sqpSubproblemObj (xSeq k) (μSeq k) (MSeq k) (ρSeq k) ξ χ) ∧
        μBarSeq (k + 1) =
          μSeq k - (ρSeq k)⁻¹ • (P.eqCon (xSeq k) + fderiv ℝ P.eqCon (xSeq k) pVec) ∧
        stepSeq k = β ^ ℓ ∧
        P.sqpMerit (ρSeq k) (μSeq k) (ωSeq k) (xSeq k + stepSeq k • pVec) ≤
          P.sqpMerit (ρSeq k) (μSeq k) (ωSeq k) (xSeq k) +
            τ * stepSeq k * ⟪P.sqpMeritGrad (ρSeq k) (μSeq k) (ωSeq k) (xSeq k), pVec⟫_ℝ ∧
        (∀ j < ℓ,
          P.sqpMerit (ρSeq k) (μSeq k) (ωSeq k) (xSeq k) +
            τ * (β ^ j) * ⟪P.sqpMeritGrad (ρSeq k) (μSeq k) (ωSeq k) (xSeq k), pVec⟫_ℝ <
          P.sqpMerit (ρSeq k) (μSeq k) (ωSeq k) (xSeq k + (β ^ j) • pVec)) ∧
        xSeq (k + 1) = xSeq k + stepSeq k • pVec)
  hvomf : ∀ k,
    (μSeq (k + 1), ωSeq (k + 1), φSeq (k + 1), ψSeq (k + 1), γSeq (k + 1)) =
      P.vomfUpdate κ μMax ωMax (xSeq (k + 1)) (μBarSeq (k + 1)) (ωBarSeq (k + 1))
        (μSeq k) (ωSeq k) (ρSeq k) (εSeq k) (φSeq k) (ψSeq k) (γSeq k)
  hrho : ∀ k, ρSeq (k + 1) =
    if ‖P.sqpMeritGrad (ρSeq k) (μSeq k) (ωSeq k) (xSeq (k + 1))‖ ≤ γSeq k
    then ρSeq k / 2 else ρSeq k

/-- VOMF classification at iteration `k` of `seq`. -/
noncomputable def IsSqpAKKT2Seq.kind {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) (k : ℕ) :
    VomfIterateKind :=
  P.vomfKind seq.κ (seq.xSeq (k + 1)) (seq.μBarSeq (k + 1)) (seq.ωBarSeq (k + 1))
    (seq.μSeq k) (seq.ωSeq k) (seq.ρSeq k) (seq.εSeq k) (seq.φSeq k) (seq.ψSeq k) (seq.γSeq k)

/-- Definitional unfolding of `SocpProblem.IsSqpAKKT2Seq.kind`. -/
theorem IsSqpAKKT2Seq.kind_def {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) (k : ℕ) :
    seq.kind k = P.vomfKind seq.κ (seq.xSeq (k + 1)) (seq.μBarSeq (k + 1)) (seq.ωBarSeq (k + 1))
      (seq.μSeq k) (seq.ωSeq k) (seq.ρSeq k) (seq.εSeq k) (seq.φSeq k) (seq.ψSeq k)
      (seq.γSeq k) := by rfl

/-- Symmetry of the stabilized SQP subproblem matrix `M_k`. -/
lemma IsSqpAKKT2Seq.isSymm_MSeq {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) (k : ℕ) :
    (seq.MSeq k).IsSymm := by
  rw [seq.hM_eq k, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, (seq.hHsym k).eq]

/-- Every candidate conic multiplier `ω̄^{k+1}` generated by Algorithm 3 lies in
`euclideanLorentz`. -/
lemma IsSqpAKKT2Seq.omegaBar_succ_mem_cone {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq)
    (k : ℕ) (i : Fin r) : seq.ωBarSeq (k + 1) i ∈ euclideanLorentz (d i) := by
  rcases seq.hstep k with h0 | h1
  · rw [h0.2.2.2]; exact (euclideanLorentz (d i)).proj_mem _
  · obtain ⟨_, _, _, _, _, hfeas, _⟩ := h1
    rw [mem_sqpSubproblemFeasible_iff] at hfeas
    exact hfeas.1 i

/-- Every conic multiplier iterate `ω^k` generated by Algorithm 3 lies in `euclideanLorentz`. -/
lemma IsSqpAKKT2Seq.omega_mem_cone {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) :
    ∀ k i, seq.ωSeq k i ∈ euclideanLorentz (d i)
  | 0, i => seq.hω0 i
  | k + 1, i => by
    have hup := congrArg (fun t ↦ t.2.1 i) (seq.hvomf k); dsimp only at hup; rw [hup]
    exact P.vomfUpdate_snd_mem_cone seq.hωMax.le _ _ _ _ _
      (seq.omegaBar_succ_mem_cone k) (seq.omega_mem_cone k) _ _ _ _ _ i

/-- Positivity of the penalty parameter sequence `ρ_k`. -/
lemma IsSqpAKKT2Seq.rho_pos {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) :
    ∀ k, 0 < seq.ρSeq k
  | 0 => seq.hρ0
  | k + 1 => by rw [seq.hrho k]; split_ifs <;> linarith [seq.rho_pos k]

/-- Monotone non-increase of the penalty parameter sequence `ρ_k`. -/
lemma IsSqpAKKT2Seq.rho_antitone {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) :
    Antitone seq.ρSeq :=
  antitone_nat_of_succ_le fun k ↦ by rw [seq.hrho k]; split_ifs <;> linarith [seq.rho_pos k]

/-- Positivity of the VOMF threshold sequences `φ_k`, `ψ_k`, `γ_k`. -/
lemma IsSqpAKKT2Seq.phi_psi_gamma_pos {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) :
    ∀ k, 0 < seq.φSeq k ∧ 0 < seq.ψSeq k ∧ 0 < seq.γSeq k
  | 0 => ⟨seq.hφ0, seq.hψ0, seq.hγ0⟩
  | k + 1 => by
    obtain ⟨hφ, hψ, hγ⟩ := seq.phi_psi_gamma_pos k
    have h1 := congrArg (fun t ↦ t.2.2.1) (seq.hvomf k)
    have h2 := congrArg (fun t ↦ t.2.2.2.1) (seq.hvomf k)
    have h3 := congrArg (fun t ↦ t.2.2.2.2) (seq.hvomf k)
    rw [vomfUpdate_def, ← seq.kind_def k] at h1 h2 h3
    dsimp only at h1 h2 h3
    cases hkind : seq.kind k <;> rw [hkind] at h1 h2 h3 <;> rw [h1, h2, h3] <;>
      refine ⟨by linarith, by linarith, by linarith⟩

private lemma IsSqpAKKT2Seq.vomf_succ_le {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq)
    (k : ℕ) : seq.φSeq (k + 1) ≤ seq.φSeq k ∧ seq.ψSeq (k + 1) ≤ seq.ψSeq k ∧
      seq.γSeq (k + 1) ≤ seq.γSeq k := by
  obtain ⟨hφ, hψ, hγ⟩ := seq.phi_psi_gamma_pos k
  have h1 := congrArg (fun t ↦ t.2.2.1) (seq.hvomf k)
  have h2 := congrArg (fun t ↦ t.2.2.2.1) (seq.hvomf k)
  have h3 := congrArg (fun t ↦ t.2.2.2.2) (seq.hvomf k)
  rw [vomfUpdate_def, ← seq.kind_def k] at h1 h2 h3
  dsimp only at h1 h2 h3
  cases hkind : seq.kind k <;> rw [hkind] at h1 h2 h3 <;> rw [h1, h2, h3] <;>
    refine ⟨by linarith, by linarith, by linarith⟩

/-- Monotone non-increase of `φ_k`. -/
lemma IsSqpAKKT2Seq.phi_antitone {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) :
    Antitone seq.φSeq := antitone_nat_of_succ_le fun k ↦ (seq.vomf_succ_le k).1

/-- Monotone non-increase of `ψ_k`. -/
lemma IsSqpAKKT2Seq.psi_antitone {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) :
    Antitone seq.ψSeq := antitone_nat_of_succ_le fun k ↦ (seq.vomf_succ_le k).2.1

/-- Monotone non-increase of `γ_k`. -/
lemma IsSqpAKKT2Seq.gamma_antitone {P : SocpProblem n p r d} (seq : P.IsSqpAKKT2Seq) :
    Antitone seq.γSeq := antitone_nat_of_succ_le fun k ↦ (seq.vomf_succ_le k).2.2

end VomfAndAlgorithm

section CommonMeasures

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Component bounds extracted from `akkt2OptimalityMeasure`: the gradient residual, each
Jordan-product complementarity residual, and the negative-part eigenvalue excess of
`sqpHessianApprox` are each bounded by `akkt2OptimalityMeasure`. -/
theorem akkt2OptimalityMeasure_bounds (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρ ε : ℝ) :
    ‖P.lagrangianGrad x μ ω‖ ≤ P.akkt2OptimalityMeasure x μ ω ρ ε ∧
    (∀ i, ‖WithLp.toLp 2 (socJordanMul (P.socCon i x).ofLp (ω i).ofLp)‖ ≤
      P.akkt2OptimalityMeasure x μ ω ρ ε) ∧
    negPartQuadForm (P.sqpHessianApprox x μ ω ρ ε) ≤ P.akkt2OptimalityMeasure x μ ω ρ ε := by
  rw [akkt2OptimalityMeasure_apply]
  have h1 : 0 ≤ ‖P.lagrangianGrad x μ ω‖ := norm_nonneg _
  have h2 : 0 ≤ ∑ i : Fin r, ‖WithLp.toLp 2 (socJordanMul (P.socCon i x).ofLp (ω i).ofLp)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h3 : 0 ≤ negPartQuadForm (P.sqpHessianApprox x μ ω ρ ε) := negPartQuadForm_nonneg _
  refine ⟨by linarith, fun i ↦ ?_, by linarith⟩
  have hle := Finset.single_le_sum (fun i' _ ↦
    norm_nonneg (WithLp.toLp 2 (socJordanMul (P.socCon i' x).ofLp (ω i').ofLp))) (Finset.mem_univ i)
  linarith

/-- Stationarity of the feasibility measure `Q(x)` at `x^*`: `∇Q(x^*) = 0` (`main.tex:1470`). -/
noncomputable def IsStationaryFeasibilityMeasure (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  gradient P.feasibilityMeasure xStar = 0

/-- Definitional unfolding of `SocpProblem.IsStationaryFeasibilityMeasure`. -/
theorem isStationaryFeasibilityMeasure_def (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsStationaryFeasibilityMeasure xStar = (gradient P.feasibilityMeasure xStar = 0) := by rfl

/-- Characterization of `SocpProblem.IsStationaryFeasibilityMeasure`. -/
@[simp, grind =] theorem isStationaryFeasibilityMeasure_iff (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsStationaryFeasibilityMeasure xStar ↔ gradient P.feasibilityMeasure xStar = 0 := Iff.rfl

end CommonMeasures

end SocpProblem

end Papers.arxiv_2310_01971
