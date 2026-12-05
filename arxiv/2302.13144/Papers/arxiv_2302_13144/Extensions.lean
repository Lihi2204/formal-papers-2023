module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_13144.DynamicProgrammingBias
public import Papers.arxiv_2302_13144.Formulation
public import Papers.arxiv_2302_13144.RhpgConvergence
public import Papers.arxiv_2302_13144.StageConvergence

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Instances.Matrix

/-!
# Section 5.2 Modular Receding-Horizon DP Carryover for Arbitrary Inner-Loop Solvers

Formalization of the modular inner-loop carryover argument of Section 5.2 (`discussion.tex`
`\label{sec:extension}`, line 19) of Xiangyuan Zhang and Tamer Başar, *"Revisiting LQR Control
from the Perspective of Receding-Horizon Policy Gradient"* (`arXiv:2302.13144`, Jan. 2024):

Replacing Proposition 3.4's two-point zeroth-order inner-loop solver by any measurable stagewise
inner-loop solver `innerSolve` (such as a one-point stochastic LQR solver or deterministic solver)
whose stage-$h$ output lies within `rhpgErrorTol ... ε` of `rhpgOptGain` with probability at least
`1 - δ`, the backward dynamic-programming recursion `rhpgCarryoverAlg` combines Theorems 3.1–3.2
with a union bound over stages `h < N` to yield `‖K̃₀ - K*‖₂ ≤ ε` and closed-loop Schur stability
`∈ stabilizingPolicies A B` with probability at least `1 - N δ`.

## Main declarations

- `Papers.arxiv_2302_13144.rhpgCarryoverBack`: generic backward DP recursion driven by an
  arbitrary inner-loop solver `innerSolve`.
- `Papers.arxiv_2302_13144.rhpgCarryoverAlg`: complete policy sequence produced at depth `N`.
- `Papers.arxiv_2302_13144.rhpgAlgorithm_eq_rhpgCarryoverAlg`: exact identification of
  Algorithm 1 (`rhpgAlgorithm`) as `rhpgCarryoverAlg` instantiated with `rhpgIterates`.
- `Papers.arxiv_2302_13144.theorem_rhpg_carryover_of_inner_solver`: modular end-to-end sample
  complexity carryover (`‖K̃₀ - K*‖₂ ≤ ε` with probability `≥ 1 - N δ`).
- `Papers.arxiv_2302_13144.theorem_rhpg_carryover_stabilizing_of_inner_solver`: modular
  closed-loop stabilization carryover (`∈ stabilizingPolicies A B` with probability `≥ 1 - N δ`).

## Source correspondence

In `discussion.tex` (`arXiv:2302.13144`, Section 5.2, line 19): modular combination of Theorems
3.1 and 3.2 with an arbitrary
inner-loop stage solver replacing Proposition 3.4.

## Formalization Notes

None under the repaired Theorem 3.1/3.2 conditions of Sections 3.1–3.2 (see
`README.md#formalization-notes`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Topology

namespace Papers.arxiv_2302_13144

universe u

/-! ### Section 1: Generic Backward DP Recursion & Measurability Helpers -/

section CarryoverDefs

/-- Generic backward DP recursion driven by an arbitrary inner-loop solver `innerSolve` over
stage-wise random samples `ω : ℕ → Ω_s` (`discussion.tex` §5.2). -/
noncomputable def rhpgCarryoverBack {n m Ω_s : Type*} (N : ℕ)
    (innerSolve : ℕ → (ℕ → Matrix m n ℝ) → Ω_s → Matrix m n ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (ω : ℕ → Ω_s) : ℕ → ℕ → Matrix m n ℝ
  | 0, s => Kinit s
  | d + 1, s =>
      let Ktail := rhpgCarryoverBack N innerSolve Kinit ω d
      if s = N - (d + 1) then innerSolve s Ktail (ω s) else Ktail s

/-- Complete policy sequence produced by `rhpgCarryoverBack` at depth `N`. -/
noncomputable def rhpgCarryoverAlg {n m Ω_s : Type*} (N : ℕ)
    (innerSolve : ℕ → (ℕ → Matrix m n ℝ) → Ω_s → Matrix m n ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (ω : ℕ → Ω_s) : ℕ → Matrix m n ℝ :=
  rhpgCarryoverBack N innerSolve Kinit ω N

section CarryoverAlgEq

open scoped Matrix.Norms.Frobenius

/-- Algorithm 1 (`rhpgAlgorithm`) is the exact instantiation of `rhpgCarryoverAlg` with
two-point spherical zeroth-order iterates `rhpgIterates`. -/
theorem rhpgAlgorithm_eq_rhpgCarryoverAlg {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (ω : ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω =
      rhpgCarryoverAlg N
        (fun s Ktail ωs ↦ rhpgIterates A B Q R QN N Ktail s (r s) (η s) x₀ (Kinit s) (T s) ωs)
        Kinit ω := by
  have hback : ∀ d : ℕ, rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d =
      rhpgCarryoverBack N
        (fun s Ktail ωs ↦ rhpgIterates A B Q R QN N Ktail s (r s) (η s) x₀ (Kinit s) (T s) ωs)
        Kinit ω d := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => ext s i j; rw [rhpgAlgorithmBack_succ, rhpgCarryoverBack, ih]
  exact hback N

end CarryoverAlgEq

private lemma rhpgCarryoverBack_congr_Ici {n m Ω_s : Type*} (N : ℕ)
    (innerSolve : ℕ → (ℕ → Matrix m n ℝ) → Ω_s → Matrix m n ℝ) (Kinit : ℕ → Matrix m n ℝ)
    {ω₁ ω₂ : ℕ → Ω_s} (d : ℕ) (hcongr : ∀ t ∈ Set.Ici (N - d), ω₁ t = ω₂ t) :
    rhpgCarryoverBack N innerSolve Kinit ω₁ d = rhpgCarryoverBack N innerSolve Kinit ω₂ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have htail := ih fun t ht ↦ hcongr t (Set.mem_Ici.mpr (by have := Set.mem_Ici.mp ht; omega))
    ext s i j
    rw [rhpgCarryoverBack, rhpgCarryoverBack, htail]
    by_cases hs : s = N - (d + 1)
    · subst hs; simp only [↓reduceIte, hcongr (N - (d + 1)) (Set.mem_Ici.mpr le_rfl)]
    · simp only [hs, ↓reduceIte]

private lemma measurable_rhpgCarryoverBack {n m : Type*} {Ω_s : Type u} [MeasurableSpace Ω_s]
    (N : ℕ) (innerSolve : ℕ → (ℕ → Matrix m n ℝ) → Ω_s → Matrix m n ℝ) (Kinit : ℕ → Matrix m n ℝ)
    (hsolve_meas : ∀ (s : ℕ) (α : Type u) [MeasurableSpace α] {Ktail : α → ℕ → Matrix m n ℝ},
      (∀ v, Measurable (fun a ↦ Ktail a v)) →
      Measurable (fun q : α × Ω_s ↦ innerSolve s (Ktail q.1) q.2))
    (d s : ℕ) :
    Measurable (fun ω : ℕ → Ω_s ↦ rhpgCarryoverBack N innerSolve Kinit ω d s) := by
  induction d generalizing s with
  | zero => exact measurable_const
  | succ d ih =>
    simp_rw [rhpgCarryoverBack]
    by_cases hs : s = N - (d + 1)
    · subst hs; simp only [↓reduceIte]
      exact (hsolve_meas _ (ℕ → Ω_s) ih).comp (measurable_id.prodMk (measurable_pi_apply _))
    · simp only [hs, ↓reduceIte]; exact ih s

private lemma rhpgPolicyError_congr_ge_carry {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {K₁ K₂ : ℕ → Matrix m n ℝ} (t : ℕ)
    (hcongr : ∀ s, t ≤ s → K₁ s = K₂ s) :
    rhpgPolicyError A B Q R QN N K₁ t = rhpgPolicyError A B Q R QN N K₂ t := by
  rw [rhpgPolicyError_apply, rhpgPolicyError_apply, hcongr t le_rfl, rhpgOptGain_apply,
    rhpgOptGain_apply, rhpgLyap_apply, rhpgLyap_apply]
  congr 2
  by_cases ht : t + 1 ≤ N
  · set k := N - (t + 1)
    have hback : ∀ d ≤ k, rhpgLyapBack A B Q R QN N K₁ d = rhpgLyapBack A B Q R QN N K₂ d := by
      intro d hd; induction d with
      | zero => rfl
      | succ d ih =>
        rw [rhpgLyapBack_succ, rhpgLyapBack_succ, hcongr (N - (d + 1)) (by omega),
          ih (Nat.le_of_succ_le hd)]
    exact hback k le_rfl
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge ht)]; rfl

private lemma measurable_matrix_inv_carry {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) := by
  have heq : (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) =
      fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]
  rw [heq]
  have hdet : Continuous (Matrix.det : Matrix m m ℝ → ℝ) := by
    have hfun : (Matrix.det : Matrix m m ℝ → ℝ) =
        fun M ↦ ∑ σ : Equiv.Perm m, Equiv.Perm.sign σ • ∏ i : m, M (σ i) i :=
      funext Matrix.det_apply
    rw [hfun]
    exact continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul
      (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).comp (continuous_apply (σ i))) _
  have hadj : Continuous (Matrix.adjugate : Matrix m m ℝ → Matrix m m ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul
      (continuous_finsetProd _ fun k _ ↦ ?_) _
    simp only [Matrix.updateRow_apply]
    by_cases hk : σ k = j
    · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]; exact (continuous_apply k).comp (continuous_apply (σ k))
  exact hdet.measurable.inv.smul hadj.measurable

private lemma measurable_matrix_mul_carry {p q r α : Type*} [Fintype q] [MeasurableSpace α]
    {f : α → Matrix p q ℝ} {g : α → Matrix q r ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a * g a) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

private lemma measurable_matrix_transpose_carry {p q α : Type*} [MeasurableSpace α]
    {f : α → Matrix p q ℝ} (hf : Measurable f) :
    Measurable (fun a ↦ (f a)ᵀ) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf)

private lemma measurable_rhpgLyapBack_carry {n m α : Type*} [Fintype n] [Fintype m]
    [MeasurableSpace α] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) {Ktail : α → ℕ → Matrix m n ℝ}
    (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (k : ℕ) :
    Measurable (fun a ↦ rhpgLyapBack A B Q R QN N (Ktail a) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp_rw [rhpgLyapBack_succ, Matrix.lyapunovStep_def]
    have hK := hKtail (N - (k + 1))
    have hABK : Measurable (fun a ↦ A - B * Ktail a (N - (k + 1))) :=
      measurable_const.sub (measurable_matrix_mul_carry measurable_const hK)
    exact ((measurable_matrix_mul_carry
      (measurable_matrix_mul_carry (measurable_matrix_transpose_carry hABK) ih) hABK).add
      (measurable_matrix_mul_carry (measurable_matrix_mul_carry
        (measurable_matrix_transpose_carry hK) measurable_const) hK)).add measurable_const

private lemma measurable_rhpgOptGain_carry {n m α : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [MeasurableSpace α] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) {Ktail : α → ℕ → Matrix m n ℝ}
    (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (t : ℕ) :
    Measurable (fun a ↦ rhpgOptGain A B Q R QN N (Ktail a) t) := by
  simp_rw [rhpgOptGain_apply, rhpgLyap_apply, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  have hP := measurable_rhpgLyapBack_carry A B Q R QN N hKtail (N - (t + 1))
  have hS : Measurable (fun a ↦ R + Bᵀ * rhpgLyapBack A B Q R QN N (Ktail a) (N - (t + 1)) * B) :=
    measurable_const.add (measurable_matrix_mul_carry
      (measurable_matrix_mul_carry measurable_const hP) measurable_const)
  exact measurable_matrix_mul_carry (measurable_matrix_inv_carry.comp hS)
    (measurable_matrix_mul_carry (measurable_matrix_mul_carry measurable_const hP) measurable_const)

private lemma measurable_rhpgPolicyError_carry {n m α : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [MeasurableSpace α] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) {Ktail : α → ℕ → Matrix m n ℝ}
    (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (t : ℕ) :
    Measurable (fun a ↦ rhpgPolicyError A B Q R QN N (Ktail a) t) := by
  simp_rw [rhpgPolicyError_apply]
  exact (hKtail t).sub (measurable_rhpgOptGain_carry A B Q R QN N hKtail t)

end CarryoverDefs

/-! ### Section 2: Modular Inner-Loop Carryover Theorems (§5.2) -/

section CarryoverTheorems

open scoped Matrix.Norms.L2Operator

private lemma measurable_domRestrict_carry {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (s : Set ι) :
    Measurable (s.domRestrict : (∀ i, β i) → (∀ i : s, β i)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

private lemma infinitePi_inter_domRestrict_prodMk_eq_carry {Ω_s : Type u} [MeasurableSpace Ω_s]
    (ν_s : Measure Ω_s) [IsProbabilityMeasure ν_s] (h : ℕ)
    {G_tail : Set (Set.Ioi h → Ω_s)} (hG_tail_meas : MeasurableSet G_tail)
    {E_set : Set ((Set.Ioi h → Ω_s) × Ω_s)} (hE_meas : MeasurableSet E_set) :
    let μ_all : Measure (ℕ → Ω_s) := Measure.infinitePi fun _ : ℕ ↦ ν_s
    let Good_d : Set (ℕ → Ω_s) := (Set.Ioi h).domRestrict ⁻¹' G_tail
    μ_all (Good_d ∩ ((fun ω ↦ ((Set.Ioi h).domRestrict ω, ω h)) ⁻¹' E_set)) =
      ∫⁻ f, ν_s (Prod.mk f ⁻¹' E_set)
        ∂((μ_all.restrict Good_d).map (Set.Ioi h).domRestrict) := by
  intro μ_all Good_d
  have hfin_all : @IsFiniteMeasure _ MeasurableSpace.pi μ_all := inferInstance
  have hmap_Y : μ_all.map (fun ω ↦ ω h) = ν_s :=
    MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν_s) h
  let m_tail := @MeasurableSpace.comap (ℕ → Ω_s) (Set.Ioi h → Ω_s)
    (Set.Ioi h).domRestrict MeasurableSpace.pi
  have hm_tail_le : m_tail ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → Ω_s)) :=
    (measurable_domRestrict_carry (Set.Ioi h)).comap_le
  have hX_meas : @Measurable (ℕ → Ω_s) (Set.Ioi h → Ω_s)
      m_tail MeasurableSpace.pi (Set.Ioi h).domRestrict :=
    @measurable_iff_comap_le _ _ m_tail MeasurableSpace.pi (Set.Ioi h).domRestrict |>.mpr le_rfl
  have hY_meas : @Measurable (ℕ → Ω_s) Ω_s MeasurableSpace.pi _ (fun ω ↦ ω h) :=
    measurable_pi_apply h
  have hind_XY : @Indep (ℕ → Ω_s)
      (MeasurableSpace.comap (fun ω : ℕ → Ω_s ↦ ω h) inferInstance)
      m_tail MeasurableSpace.pi μ_all := by
    have hdisj : Disjoint ({h} : Set ℕ) (Set.Ioi h) := by
      rw [Set.disjoint_singleton_left]; simp
    have hind0 := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν_s) hdisj
    have h1 := hind0.comp (measurable_pi_apply (⟨h, rfl⟩ : ({h} : Set ℕ))) measurable_id
    exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp h1
  have hGood_m : MeasurableSet[m_tail] Good_d := ⟨G_tail, hG_tail_meas, rfl⟩
  have hmap_prod := @TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
    (ℕ → Ω_s) (Set.Ioi h → Ω_s) Ω_s
    m_tail MeasurableSpace.pi MeasurableSpace.pi inferInstance
    μ_all hfin_all (Set.Ioi h).domRestrict (fun ω ↦ ω h)
    hm_tail_le hX_meas hY_meas hind_XY Good_d hGood_m
  have hXY_meas : @Measurable (ℕ → Ω_s) ((Set.Ioi h → Ω_s) × Ω_s)
      MeasurableSpace.pi Prod.instMeasurableSpace
      (fun ω ↦ ((Set.Ioi h).domRestrict ω, ω h)) :=
    (@Measurable.mono _ _ m_tail MeasurableSpace.pi MeasurableSpace.pi MeasurableSpace.pi
      (Set.Ioi h).domRestrict hX_meas hm_tail_le le_rfl).prodMk hY_meas
  rw [Set.inter_comm, ← Measure.restrict_apply' (hm_tail_le Good_d hGood_m),
    ← @Measure.map_apply _ _ MeasurableSpace.pi _ (μ_all.restrict Good_d)
      _ hXY_meas E_set hE_meas,
    hmap_prod, hmap_Y, Measure.prod_apply hE_meas]

/-- **Modular DP carryover theorem (`discussion.tex` §5.2)**: combining Theorems 3.1–3.2 with any
measurable inner-loop solver achieving stagewise error `≤ rhpgErrorTol ... ε` with probability at
least `1 - δ` yields end-to-end policy recovery `‖K̃₀ - K*‖₂ ≤ ε` with probability at least
`1 - N δ` over the stagewise product law `Measure.infinitePi (fun _ ↦ ν_s)`. -/
theorem theorem_rhpg_carryover_of_inner_solver {n m : Type*} {Ω_s : Type u}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    [MeasurableSpace Ω_s] (ν_s : Measure Ω_s) [IsProbabilityMeasure ν_s]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (innerSolve : ℕ → (ℕ → Matrix m n ℝ) → Ω_s → Matrix m n ℝ)
    (Kinit : ℕ → Matrix m n ℝ)
    (hsolve_meas : ∀ (s : ℕ) (α : Type u) [MeasurableSpace α] {Ktail : α → ℕ → Matrix m n ℝ},
      (∀ v, Measurable (fun a ↦ Ktail a v)) →
      Measurable (fun q : α × Ω_s ↦ innerSolve s (Ktail q.1) q.2))
    (hstage : ∀ h < N, ∀ Ktail : ℕ → Matrix m n ℝ,
      (∀ s, h < s → s < N →
        ‖rhpgPolicyError A B Q R QN N Ktail s‖ ≤ rhpgErrorTol A B R QN Pstar hR ε) →
      1 - δ ≤ ν_s.real {ωs |
        ‖innerSolve h Ktail ωs - rhpgOptGain A B Q R QN N Ktail h‖ ≤
          rhpgErrorTol A B R QN Pstar hR ε}) :
    1 - (N : ℝ) * δ ≤ (Measure.infinitePi (fun _ : ℕ ↦ ν_s)).real {ω |
      ‖rhpgCarryoverAlg N innerSolve Kinit ω 0 - Matrix.lqrGain A B R Pstar‖ ≤ ε} := by
  let μ_all : Measure (ℕ → Ω_s) := Measure.infinitePi fun _ : ℕ ↦ ν_s
  let tol := rhpgErrorTol A B R QN Pstar hR ε
  have hne : Nonempty Ω_s := Measure.nonempty_of_neZero ν_s
  obtain ⟨ω₀_s⟩ := hne
  let Good : ℕ → Set (ℕ → Ω_s) := fun d ↦
    {ω | ∀ s, N - d ≤ s → s < N →
      ‖rhpgPolicyError A B Q R QN N (rhpgCarryoverBack N innerSolve Kinit ω d) s‖ ≤ tol}
  have hind_d : ∀ d ≤ N, 1 - (d : ℝ) * δ ≤ μ_all.real (Good d) := by
    intro d hdN
    induction d with
    | zero =>
      have huniv : Good 0 = Set.univ := by
        ext ω; simp only [Good, Nat.sub_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro s hs1 hs2; omega
      rw [huniv, probReal_univ]; simp
    | succ d ih =>
      have hd_lt : d < N := Nat.lt_of_succ_le hdN
      have ih_d := ih hd_lt.le
      rcases le_or_gt (1 - ((d + 1 : ℕ) : ℝ) * δ) 0 with hnonpos | hpos
      · exact hnonpos.trans measureReal_nonneg
      · have h1mδ_pos : 0 < 1 - δ := by
          have : (0 : ℝ) ≤ (d : ℝ) * δ := mul_nonneg (Nat.cast_nonneg d) hδ.le
          push_cast at hpos; linarith
        let h : ℕ := N - (d + 1)
        have hhN : h < N := by dsimp [h]; omega
        have hNd : N - d = h + 1 := by dsimp [h]; omega
        let extendTail : (Set.Ioi h → Ω_s) → (ℕ → Ω_s) :=
          fun f t ↦ if ht : t ∈ Set.Ioi h then f ⟨t, ht⟩ else ω₀_s
        have hext_meas : Measurable extendTail := Measurable.of_eval fun t ↦ by
          by_cases ht : t ∈ Set.Ioi h
          · simp only [extendTail, ht, ↓reduceDIte]
            exact measurable_pi_apply (⟨t, ht⟩ : Set.Ioi h)
          · simp only [extendTail, ht, ↓reduceDIte]; exact measurable_const
        let KtailOf : (Set.Ioi h → Ω_s) → ℕ → Matrix m n ℝ :=
          fun f ↦ rhpgCarryoverBack N innerSolve Kinit (extendTail f) d
        have hKtailOf_meas : ∀ s, Measurable (fun f ↦ KtailOf f s) := fun s ↦
          (measurable_rhpgCarryoverBack N innerSolve Kinit hsolve_meas d s).comp hext_meas
        have hKtail_eq : ∀ ω, rhpgCarryoverBack N innerSolve Kinit ω d =
            KtailOf ((Set.Ioi h).domRestrict ω) := fun ω ↦ by
          refine rhpgCarryoverBack_congr_Ici N innerSolve Kinit d fun t ht ↦ ?_
          have ht_gt : t ∈ Set.Ioi h := by
            rw [Set.mem_Ici, hNd] at ht; exact Set.mem_Ioi.mpr (by omega)
          dsimp only [extendTail, Set.domRestrict_apply]; simp only [ht_gt, ↓reduceDIte]
        let G_tail : Set (Set.Ioi h → Ω_s) :=
          {f | ∀ s, h + 1 ≤ s → s < N →
            ‖rhpgPolicyError A B Q R QN N (KtailOf f) s‖ ≤ tol}
        have hG_tail_meas : MeasurableSet G_tail := by
          have heq : G_tail = ⋂ s ∈ Finset.Ico (h + 1) N,
              {f | ‖rhpgPolicyError A B Q R QN N (KtailOf f) s‖ ≤ tol} := by
            ext f; simp [G_tail, Finset.mem_Ico]
          rw [heq]
          exact Finset.measurableSet_biInter _ fun s _ ↦
            measurableSet_le (measurable_rhpgPolicyError_carry A B Q R QN N hKtailOf_meas s).norm
              measurable_const
        have hGood_eq : Good d = (Set.Ioi h).domRestrict ⁻¹' G_tail := by
          ext ω; simp only [Good, G_tail, hNd, Set.mem_ofPred_eq, Set.mem_preimage, hKtail_eq ω]
        let Ψ : (Set.Ioi h → Ω_s) × Ω_s → ℝ :=
          fun q ↦ ‖innerSolve h (KtailOf q.1) q.2 - rhpgOptGain A B Q R QN N (KtailOf q.1) h‖
        have hΨ_meas : Measurable Ψ := by
          have hs := hsolve_meas h (Set.Ioi h → Ω_s) hKtailOf_meas
          have hopt : Measurable (fun q : (Set.Ioi h → Ω_s) × Ω_s ↦
              rhpgOptGain A B Q R QN N (KtailOf q.1) h) :=
            (measurable_rhpgOptGain_carry A B Q R QN N hKtailOf_meas h).comp measurable_fst
          exact (hs.sub hopt).norm
        have hGood_succ_eq : Good (d + 1) =
            Good d ∩ ((fun ω ↦ ((Set.Ioi h).domRestrict ω, ω h)) ⁻¹' {q | Ψ q ≤ tol}) := by
          ext ω; simp only [Good, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
          constructor
          · intro hall
            refine ⟨fun s hs1 hs2 ↦ ?_, ?_⟩
            · have hcongr : ∀ t, s ≤ t → rhpgCarryoverBack N innerSolve Kinit ω (d + 1) t =
                  rhpgCarryoverBack N innerSolve Kinit ω d t := fun t ht ↦ by
                rw [rhpgCarryoverBack]; simp only [show t ≠ N - (d + 1) by omega, ↓reduceIte]
              rw [← rhpgPolicyError_congr_ge_carry A B Q R QN N s hcongr]
              exact hall s (by omega) hs2
            · have h_step := hall h le_rfl hhN
              have heq_alg : rhpgCarryoverBack N innerSolve Kinit ω (d + 1) h =
                  innerSolve h (rhpgCarryoverBack N innerSolve Kinit ω d) (ω h) := by
                rw [rhpgCarryoverBack]; simp only [show h = N - (d + 1) by omega, ↓reduceIte]
              have hcongr : ∀ t, h + 1 ≤ t → rhpgCarryoverBack N innerSolve Kinit ω (d + 1) t =
                  rhpgCarryoverBack N innerSolve Kinit ω d t := fun t ht ↦ by
                rw [rhpgCarryoverBack]; simp only [show t ≠ N - (d + 1) by omega, ↓reduceIte]
              have heq_opt : rhpgOptGain A B Q R QN N
                  (rhpgCarryoverBack N innerSolve Kinit ω (d + 1)) h =
                  rhpgOptGain A B Q R QN N (rhpgCarryoverBack N innerSolve Kinit ω d) h := by
                rw [rhpgOptGain_apply, rhpgOptGain_apply, rhpgLyap_apply, rhpgLyap_apply]
                congr 1
                by_cases hlt : h + 1 ≤ N
                · set k := N - (h + 1)
                  have hb : ∀ u ≤ k,
                      rhpgLyapBack A B Q R QN N
                          (rhpgCarryoverBack N innerSolve Kinit ω (d + 1)) u =
                        rhpgLyapBack A B Q R QN N
                          (rhpgCarryoverBack N innerSolve Kinit ω d) u := fun u hu ↦ by
                    induction u with
                    | zero => rfl
                    | succ u ihu =>
                      rw [rhpgLyapBack_succ, rhpgLyapBack_succ, hcongr (N - (u + 1)) (by omega),
                        ihu (Nat.le_of_succ_le hu)]
                  exact hb k le_rfl
                · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hlt)]; rfl
              dsimp only [Ψ]; rw [← hKtail_eq ω, ← heq_alg, ← heq_opt]; exact h_step
          · rintro ⟨hd_ok, hstep_ok⟩ s hs1 hs2
            by_cases hsh : s = h
            · subst hsh
              have heq_alg : rhpgCarryoverBack N innerSolve Kinit ω (d + 1) h =
                  innerSolve h (rhpgCarryoverBack N innerSolve Kinit ω d) (ω h) := by
                rw [rhpgCarryoverBack]; simp only [show h = N - (d + 1) by omega, ↓reduceIte]
              have hcongr : ∀ t, h + 1 ≤ t → rhpgCarryoverBack N innerSolve Kinit ω (d + 1) t =
                  rhpgCarryoverBack N innerSolve Kinit ω d t := fun t ht ↦ by
                rw [rhpgCarryoverBack]; simp only [show t ≠ N - (d + 1) by omega, ↓reduceIte]
              have heq_opt : rhpgOptGain A B Q R QN N
                  (rhpgCarryoverBack N innerSolve Kinit ω (d + 1)) h =
                  rhpgOptGain A B Q R QN N (rhpgCarryoverBack N innerSolve Kinit ω d) h := by
                rw [rhpgOptGain_apply, rhpgOptGain_apply, rhpgLyap_apply, rhpgLyap_apply]
                congr 1
                set k := N - (h + 1)
                have hb : ∀ u ≤ k,
                    rhpgLyapBack A B Q R QN N
                        (rhpgCarryoverBack N innerSolve Kinit ω (d + 1)) u =
                      rhpgLyapBack A B Q R QN N
                        (rhpgCarryoverBack N innerSolve Kinit ω d) u := fun u hu ↦ by
                  induction u with
                  | zero => rfl
                  | succ u ihu =>
                    rw [rhpgLyapBack_succ, rhpgLyapBack_succ, hcongr (N - (u + 1)) (by omega),
                      ihu (Nat.le_of_succ_le hu)]
                exact hb k le_rfl
              rw [rhpgPolicyError_apply, heq_alg, heq_opt, hKtail_eq ω]; exact hstep_ok
            · have hcongr : ∀ t, s ≤ t → rhpgCarryoverBack N innerSolve Kinit ω (d + 1) t =
                  rhpgCarryoverBack N innerSolve Kinit ω d t := fun t ht ↦ by
                rw [rhpgCarryoverBack]; simp only [show t ≠ N - (d + 1) by omega, ↓reduceIte]
              rw [rhpgPolicyError_congr_ge_carry A B Q R QN N s hcongr]
              exact hd_ok s (by omega) hs2
        let E_set : Set ((Set.Ioi h → Ω_s) × Ω_s) := {q | Ψ q ≤ tol}
        have hE_meas : MeasurableSet E_set := measurableSet_le hΨ_meas measurable_const
        have hX_meas : Measurable ((Set.Ioi h).domRestrict : (ℕ → Ω_s) → (Set.Ioi h → Ω_s)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply i.1
        have hdisj_eq :=
          infinitePi_inter_domRestrict_prodMk_eq_carry ν_s h hG_tail_meas hE_meas
        rw [← hGood_eq] at hdisj_eq
        have hsupp : ∀ᵐ f ∂((μ_all.restrict (Good d)).map (Set.Ioi h).domRestrict),
            f ∈ G_tail := by
          rw [ae_iff, ← Set.compl_def, Measure.map_apply hX_meas hG_tail_meas.compl,
            Measure.restrict_apply (hG_tail_meas.compl.preimage hX_meas), hGood_eq]
          have hemp : ((Set.Ioi h).domRestrict : (ℕ → Ω_s) → _) ⁻¹' G_tailᶜ ∩
              ((Set.Ioi h).domRestrict : (ℕ → Ω_s) → _) ⁻¹' G_tail = ∅ := by
            ext ω; simp
          rw [hemp, measure_empty]
        have h_ae : ∀ᵐ f ∂((μ_all.restrict (Good d)).map (Set.Ioi h).domRestrict),
            ENNReal.ofReal (1 - δ) ≤ ν_s (Prod.mk f ⁻¹' E_set) := by
          filter_upwards [hsupp] with f hf
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν_s _)]
          exact ENNReal.ofReal_le_ofReal (hstage h hhN (KtailOf f) hf)
        have h_enn : ENNReal.ofReal (1 - δ) * μ_all (Good d) ≤ μ_all (Good (d + 1)) := by
          rw [hGood_succ_eq, hdisj_eq]
          have hmul : ENNReal.ofReal (1 - δ) *
              ((μ_all.restrict (Good d)).map (Set.Ioi h).domRestrict) Set.univ ≤
              ∫⁻ f, ν_s (Prod.mk f ⁻¹' E_set) ∂((μ_all.restrict (Good d)).map
                (Set.Ioi h).domRestrict) := by
            calc ENNReal.ofReal (1 - δ) *
                  ((μ_all.restrict (Good d)).map (Set.Ioi h).domRestrict) Set.univ
                = ∫⁻ _, ENNReal.ofReal (1 - δ) ∂((μ_all.restrict (Good d)).map
                    (Set.Ioi h).domRestrict) := (lintegral_const _).symm
              _ ≤ ∫⁻ f, ν_s (Prod.mk f ⁻¹' E_set) ∂((μ_all.restrict (Good d)).map
                    (Set.Ioi h).domRestrict) := lintegral_mono_ae h_ae
          have huniv : ((μ_all.restrict (Good d)).map (Set.Ioi h).domRestrict) Set.univ =
              μ_all (Good d) := by
            rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ,
              Measure.restrict_apply_univ]
          rwa [huniv] at hmul
        have h_real : (1 - δ) * μ_all.real (Good d) ≤ μ_all.real (Good (d + 1)) := by
          have h1 := ENNReal.toReal_mono (measure_ne_top μ_all _) h_enn
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1mδ_pos.le] at h1
        have h_alg : 1 - ((d + 1 : ℕ) : ℝ) * δ ≤ (1 - δ) * (1 - (d : ℝ) * δ) := by
          push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg δ)]
        exact h_alg.trans ((mul_le_mul_of_nonneg_left ih_d h1mδ_pos.le).trans h_real)
  refine (hind_d N le_rfl).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ_all _))
  exact theorem_LQR_DP A B hQ hR hP hdare hQN hε hN1 hN0
    (rhpgCarryoverAlg N innerSolve Kinit ω) fun h hhN ↦ by
      have h0 := hω h (by omega) hhN
      simpa only [rhpgCarryoverAlg] using h0

/-- **Modular closed-loop stability carryover (`discussion.tex` §5.2)**: under the stability ball
condition of Theorem 3.2, `theorem_rhpg_carryover_of_inner_solver` certifies closed-loop Schur
stability `∈ stabilizingPolicies A B` with probability at least `1 - N δ`. -/
theorem theorem_rhpg_carryover_stabilizing_of_inner_solver {n m : Type*} {Ω_s : Type u}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    [MeasurableSpace Ω_s] (ν_s : Measure Ω_s) [IsProbabilityMeasure ν_s]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (innerSolve : ℕ → (ℕ → Matrix m n ℝ) → Ω_s → Matrix m n ℝ)
    (Kinit : ℕ → Matrix m n ℝ)
    (hsolve_meas : ∀ (s : ℕ) (α : Type u) [MeasurableSpace α] {Ktail : α → ℕ → Matrix m n ℝ},
      (∀ v, Measurable (fun a ↦ Ktail a v)) →
      Measurable (fun q : α × Ω_s ↦ innerSolve s (Ktail q.1) q.2))
    (hstage : ∀ h < N, ∀ Ktail : ℕ → Matrix m n ℝ,
      (∀ s, h < s → s < N →
        ‖rhpgPolicyError A B Q R QN N Ktail s‖ ≤ rhpgErrorTol A B R QN Pstar hR ε) →
      1 - δ ≤ ν_s.real {ωs |
        ‖innerSolve h Ktail ωs - rhpgOptGain A B Q R QN N Ktail h‖ ≤
          rhpgErrorTol A B R QN Pstar hR ε})
    (hball : √(Pstar.l2CondNumber) * ‖B‖ * ε <
      1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar)) :
    1 - (N : ℝ) * δ ≤ (Measure.infinitePi (fun _ : ℕ ↦ ν_s)).real {ω |
      rhpgCarryoverAlg N innerSolve Kinit ω 0 ∈ stabilizingPolicies A B} := by
  have hcov := theorem_rhpg_carryover_of_inner_solver ν_s A B hQ hR hP hdare hQN hε hδ hN1 hN0
    innerSolve Kinit hsolve_meas hstage
  refine hcov.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  exact (Matrix.isSchurStable_closedLoop_of_l2_opNorm_sub A B (Matrix.lqrGain A B R Pstar)
    (rhpgCarryoverAlg N innerSolve Kinit ω 0) (Matrix.posDef_of_dare_of_posDef hQ hR hP hdare)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hω (by positivity)) hball)).2

end CarryoverTheorems

end Papers.arxiv_2302_13144
