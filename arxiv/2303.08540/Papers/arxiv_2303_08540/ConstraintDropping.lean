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

public import Papers.arxiv_2303_08540.LocalReduction

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Uncertainty-Independent Cost Constraint Dropping and Witnesses

This module formalizes Section 3.4.2 (`\label{thm:CstrDropping}`, equations
`\eqref{eq:Pnew}`–`\eqref{eq:ModifiedDropping}`) of Marta Zagorowska, Paola Falugi, Edward
O'Dwyer, and Eric C. Kerrigan, *Automatic scenario generation for efficient solution of robust
optimal control problems* (`arXiv:2303.08540v1`, DOI `10.1002/rnc.7038`), together with joint
non-vacuity and sharpness witnesses under standard Lean axioms:

- Uncertainty-independent cost formulation (`aggStageConstraint`, `gMaxNew`, `toCostIndepSIP`)
  and Blankenship–Falk constraint-dropping convergence (`thm_cstrDropping`,
  `convexOn_evalAggStageConstraint_of_affine`, `thm_cstrDropping_setDef_discrepancy`).
- Period-3 cycling counterexample for nonlinear policies (`cstrDroppingCounterexample`,
  `cstrDropping_nonlinear_policy_counterexample`) and concrete two-stage non-vacuity witnesses
  (`twoStageBenchmark_convergence_and_boundedG_witness`, `twoStageBenchmark_cstrDropping_witness`).
-/

public section

namespace Papers.arxiv_2303_08540

open Filter PaperLib Set
open scoped BigOperators Topology

namespace RobustControlProblem

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

/-! ### 1. Uncertainty-Independent Cost and Inactive Constraint Dropping -/

section ConstraintDroppingDefs

variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Aggregated stage-constraint value $\max_{k, h} g_k(x_k, u_k, w_k, d)_h$ when
`Fin N × Fin n_g` is nonempty. -/
def aggStageConstraint (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) : ℝ :=
  Finset.univ.sup' hne fun kh : Fin N × Fin n_g ↦
    P.stageConstraint kh.1 (z.x kh.1.castSucc) (z.u kh.1) (sc.w kh.1) sc.d kh.2

/-- Definitional unfolding of `RobustControlProblem.aggStageConstraint`. -/
theorem aggStageConstraint_def (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) :
    P.aggStageConstraint hne z sc = Finset.univ.sup' hne fun kh : Fin N × Fin n_g ↦
      P.stageConstraint kh.1 (z.x kh.1.castSucc) (z.u kh.1) (sc.w kh.1) sc.d kh.2 := by
  unfold aggStageConstraint; rfl

theorem aggStageConstraint_le_iff (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) (c : ℝ) :
    P.aggStageConstraint hne z sc ≤ c ↔ ∀ (k : Fin N) (h : Fin n_g),
      P.stageConstraint k (z.x k.castSucc) (z.u k) (sc.w k) sc.d h ≤ c := by
  rw [aggStageConstraint_def, Finset.sup'_le_iff]
  exact ⟨fun hall k h ↦ hall (k, h) (Finset.mem_univ _), fun hall ⟨k, h⟩ _ ↦ hall k h⟩

@[simp, grind =]
theorem aggStageConstraint_nonpos_iff (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) :
    P.aggStageConstraint hne z sc ≤ 0 ↔ P.AllStageConstraintsNonpos z sc := by
  rw [P.aggStageConstraint_le_iff, allStageConstraintsNonpos_iff]

/-- Supremum stage-constraint violation $G_{\max,\mathrm{new}}(\mathbf{q}, r, \mathbb{H})$ over
scenario set `H`. -/
noncomputable def gMaxNew (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    (qr : PolicyParam N n_q n_r) (H : Set (Scenario N n_w n_d)) : ℝ :=
  sSup ((fun sc ↦ P.aggStageConstraint hne (P.rollout qr sc) sc) '' H)

/-- Definitional unfolding of `RobustControlProblem.gMaxNew`. -/
theorem gMaxNew_def (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    (qr : PolicyParam N n_q n_r) (H : Set (Scenario N n_w n_d)) :
    P.gMaxNew hne qr H =
      sSup ((fun sc ↦ P.aggStageConstraint hne (P.rollout qr sc) sc) '' H) := by
  unfold gMaxNew; rfl

variable (J_new : PolicyParam N n_q n_r → ℝ) (F_new : Set (PolicyParam N n_q n_r))
  (H : Set (Scenario N n_w n_d)) (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)

/-- Semi-infinite program for the uncertainty-independent cost special case. -/
def toCostIndepSIP :
    Optimization.SemiInfiniteProgram (PolicyParam N n_q n_r) (Scenario N n_w n_d) :=
  { baseSet := F_new, indexSet := H, obj := J_new,
    constraint := fun qr sc ↦ P.aggStageConstraint hne (P.rollout qr sc) sc }

/-- Definitional unfolding of `RobustControlProblem.toCostIndepSIP`. -/
theorem toCostIndepSIP_def : P.toCostIndepSIP J_new F_new H hne =
    { baseSet := F_new, indexSet := H, obj := J_new,
      constraint := fun qr sc ↦ P.aggStageConstraint hne (P.rollout qr sc) sc } := by
  unfold toCostIndepSIP; rfl

@[simp, grind =] theorem toCostIndepSIP_baseSet :
    (P.toCostIndepSIP J_new F_new H hne).baseSet = F_new := by unfold toCostIndepSIP; rfl
@[simp, grind =] theorem toCostIndepSIP_indexSet :
    (P.toCostIndepSIP J_new F_new H hne).indexSet = H := by unfold toCostIndepSIP; rfl
@[simp, grind =] theorem toCostIndepSIP_obj :
    (P.toCostIndepSIP J_new F_new H hne).obj = J_new := by unfold toCostIndepSIP; rfl
@[simp, grind =] theorem toCostIndepSIP_constraint (qr : PolicyParam N n_q n_r)
    (sc : Scenario N n_w n_d) :
    (P.toCostIndepSIP J_new F_new H hne).constraint qr sc =
      P.aggStageConstraint hne (P.rollout qr sc) sc := by unfold toCostIndepSIP; rfl
@[simp] theorem maxViolation_toCostIndepSIP (qr : PolicyParam N n_q n_r) :
    (P.toCostIndepSIP J_new F_new H hne).maxViolation qr = P.gMaxNew hne qr H := by
  rw [gMaxNew_def, Optimization.SemiInfiniteProgram.maxViolation_eq_sSup]
  simp only [toCostIndepSIP_indexSet, toCostIndepSIP_constraint]

end ConstraintDroppingDefs

section ConstraintDroppingLemmas

variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [show (fun x ↦ (t.cons a ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
      fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) from
      funext fun _ ↦ Finset.sup'_cons ht (f := fun i ↦ f i _)]
    exact (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons.2 (Or.inr hi)))

private lemma continuous_evalStageConstraint (hC1 : P.IsC1Problem) (k : Fin N) (h : Fin n_g) :
    Continuous (fun p : PolicyParam N n_q n_r × Scenario N n_w n_d ↦
      P.stageConstraint k ((P.rollout p.1 p.2).x k.castSucc) ((P.rollout p.1 p.2).u k)
        (p.2.w k) p.2.d h) :=
  ((contDiff_piLp_apply 2 (i := h)).comp (hC1.contDiff_stageConstraint_comp k
    ((contDiff_piLp_apply 2 (i := k.castSucc)).comp
      (SystemTraj.contDiff_x.comp hC1.contDiff_rollout))
    ((contDiff_piLp_apply 2 (i := k)).comp (SystemTraj.contDiff_u.comp hC1.contDiff_rollout))
    ((contDiff_piLp_apply 2 (i := k)).comp (Scenario.contDiff_w.comp contDiff_withLp_snd))
    (Scenario.contDiff_d.comp contDiff_withLp_snd))).continuous.comp
    (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

/-- Under `P.IsC1Problem`, `(qr, sc) ↦ P.aggStageConstraint hne (P.rollout qr sc) sc` is jointly
continuous. -/
theorem IsC1Problem.continuous_evalAggStageConstraint (hC1 : P.IsC1Problem)
    (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty) :
    Continuous (fun p : PolicyParam N n_q n_r × Scenario N n_w n_d ↦
      P.aggStageConstraint hne (P.rollout p.1 p.2) p.2) :=
  continuous_finset_sup' hne fun kh _ ↦ continuous_evalStageConstraint hC1 kh.1 kh.2

/-- Global iterate and value convergence of Blankenship–Falk constraint dropping for the
uncertainty-independent cost formulation under `P.IsC1Problem`, `P.IsCompactUncertainty`, compact
convex `F_new`, continuous strictly convex `J_new`, convex rolled-out aggregated stage constraints,
and nonempty feasible set. -/
theorem thm_cstrDropping (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty)
    {J_new : PolicyParam N n_q n_r → ℝ} {F_new : Set (PolicyParam N n_q n_r)}
    (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    (hF_comp : IsCompact F_new) (hF_conv : Convex ℝ F_new)
    (hJ_cont : ContinuousOn J_new F_new) (hJ_strict : StrictConvexOn ℝ F_new J_new)
    (hg_conv : ∀ sc ∈ P.uncertaintySet,
      ConvexOn ℝ F_new (fun qr ↦ P.aggStageConstraint hne (P.rollout qr sc) sc))
    (hfeas_ne : (P.toCostIndepSIP J_new F_new P.uncertaintySet hne).feasibleSet.Nonempty)
    {H D : ℕ → Set (Scenario N n_w n_d)} {qr : ℕ → PolicyParam N n_q n_r}
    {sc : ℕ → Scenario N n_w n_d}
    (hseq : (P.toCostIndepSIP J_new F_new P.uncertaintySet hne).IsConstraintDroppingSeq H D qr sc) :
    ∃! qr_star, (P.toCostIndepSIP J_new F_new P.uncertaintySet hne).IsOptimal qr_star ∧
      Tendsto qr atTop (𝓝 qr_star) ∧
      Tendsto (fun j ↦ J_new (qr j)) atTop (𝓝 (J_new qr_star)) :=
  hseq.exists_unique_isOptimal_and_tendsto hF_comp hF_conv hU.isCompact_uncertaintySet
    hJ_cont hJ_strict (hC1.continuous_evalAggStageConstraint hne).continuousOn hg_conv hfeas_ne

/-- Sufficient affinity-plus-convexity condition for `ConvexOn ℝ F_new` of the rolled-out
aggregated stage constraint. -/
theorem convexOn_evalAggStageConstraint_of_affine
    {F_new : Set (PolicyParam N n_q n_r)} (hF_conv : Convex ℝ F_new)
    (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty) (sc : Scenario N n_w n_d)
    (haff : ∀ qr₁ ∈ F_new, ∀ qr₂ ∈ F_new, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      P.rollout (a • qr₁ + b • qr₂) sc = a • P.rollout qr₁ sc + b • P.rollout qr₂ sc)
    (hg_conv : ∀ (k : Fin N) (h : Fin n_g), ConvexOn ℝ Set.univ
      (fun xu : Vec n_x × Vec n_u ↦ P.stageConstraint k xu.1 xu.2 (sc.w k) sc.d h)) :
    ConvexOn ℝ F_new (fun qr ↦ P.aggStageConstraint hne (P.rollout qr sc) sc) := by
  refine ⟨hF_conv, fun qr₁ h₁ qr₂ h₂ a b ha hb hab ↦ (P.aggStageConstraint_le_iff _ _ _ _).2
    fun k h ↦ ?_⟩
  let p₁ : Vec n_x × Vec n_u := ((P.rollout qr₁ sc).x k.castSucc, (P.rollout qr₁ sc).u k)
  let p₂ : Vec n_x × Vec n_u := ((P.rollout qr₂ sc).x k.castSucc, (P.rollout qr₂ sc).u k)
  have hroll := haff qr₁ h₁ qr₂ h₂ a b ha hb hab
  have hx : (P.rollout (a • qr₁ + b • qr₂) sc).x k.castSucc = (a • p₁ + b • p₂).1 := by
    rw [hroll]; rfl
  have hu : (P.rollout (a • qr₁ + b • qr₂) sc).u k = (a • p₁ + b • p₂).2 := by rw [hroll]; rfl
  have hconv := (hg_conv k h).2 (mem_univ p₁) (mem_univ p₂) ha hb hab
  have hle : ∀ qr : PolicyParam N n_q n_r,
      P.stageConstraint k ((P.rollout qr sc).x k.castSucc) ((P.rollout qr sc).u k)
        (sc.w k) sc.d h ≤ P.aggStageConstraint hne (P.rollout qr sc) sc := fun qr ↦
    Finset.le_sup' (f := fun kh : Fin N × Fin n_g ↦ P.stageConstraint kh.1
      ((P.rollout qr sc).x kh.1.castSucc) ((P.rollout qr sc).u kh.1) (sc.w kh.1) sc.d kh.2)
      (Finset.mem_univ (k, h))
  rw [hx, hu]; simp only [smul_eq_mul] at hconv ⊢
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left (hle qr₁) ha)
    (mul_le_mul_of_nonneg_left (hle qr₂) hb))

/-- Set-definition discrepancy for the dropped-scenario set: when finite `H` contains an active
scenario (`= 0`) and a strictly inactive one (`< 0`), `{sc ∈ H | P.gMaxNew hne qr H < 0}` is empty
whereas pointwise `inactiveSet H qr` contains the strictly inactive scenario. -/
theorem thm_cstrDropping_setDef_discrepancy
    {J_new : PolicyParam N n_q n_r → ℝ} {F_new : Set (PolicyParam N n_q n_r)}
    (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    {H : Set (Scenario N n_w n_d)} (hH_fin : H.Finite)
    {qr : PolicyParam N n_q n_r} {sc_act sc_inact : Scenario N n_w n_d}
    (hact_mem : sc_act ∈ H)
    (hact_eq : P.aggStageConstraint hne (P.rollout qr sc_act) sc_act = 0)
    (hinact_mem : sc_inact ∈ H)
    (hinact_lt : P.aggStageConstraint hne (P.rollout qr sc_inact) sc_inact < 0) :
    {sc ∈ H | P.gMaxNew hne qr H < 0} = ∅ ∧
    sc_inact ∈ (P.toCostIndepSIP J_new F_new P.uncertaintySet hne).inactiveSet H qr ∧
    {sc ∈ H | P.gMaxNew hne qr H < 0} ≠
      (P.toCostIndepSIP J_new F_new P.uncertaintySet hne).inactiveSet H qr := by
  have hge : 0 ≤ P.gMaxNew hne qr H := by
    rw [P.gMaxNew_def, ← hact_eq]
    exact le_csSup (hH_fin.image _).bddAbove (mem_image_of_mem _ hact_mem)
  have hempty : {sc ∈ H | P.gMaxNew hne qr H < 0} = ∅ := by
    ext sc; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun _ hlt ↦ not_le_of_gt hlt hge
  have hin : sc_inact ∈ (P.toCostIndepSIP J_new F_new P.uncertaintySet hne).inactiveSet H qr :=
    Optimization.SemiInfiniteProgram.mem_inactiveSet_iff.2 ⟨hinact_mem, hinact_lt⟩
  exact ⟨hempty, hin, fun heq ↦ Set.notMem_empty sc_inact (hempty ▸ heq ▸ hin)⟩

end ConstraintDroppingLemmas

end RobustControlProblem

/-! ### 2. Counterexample and Intended-Domain Witnesses -/

section Counterexamples

private lemma isCompact_vec1_Icc (a b : ℝ) : IsCompact {v : Vec 1 | v 0 ∈ Set.Icc a b} := by
  have himg : (@WithLp.toLp 2 (Fin 1 → ℝ)) '' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b) =
      {v : Vec 1 | v 0 ∈ Set.Icc a b} := by
    ext v; exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf 0 (mem_univ 0),
      fun hv ↦ ⟨v.ofLp, fun i _ ↦ by fin_cases i; exact hv, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

private lemma vec1_zero_mem_Icc : (0 : Vec 1) ∈ {v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num

/-- Concrete one-stage ($N = 1$, $n_u = 3$, $n_g = 1$) $C^1$ robust control problem with linear
stage constraint $g_0(x, u, w, d) = L_A(d) u_0 + L_B(d) u_1 + L_C(d) u_2$ and smooth polynomial
feedback policy $\pi_0(q_0) = (P_A(q_0), P_B(q_0), P_C(q_0))$. -/
noncomputable def cstrDroppingCounterexample : RobustControlProblem 1 1 3 1 1 1 1 1 :=
  RobustControlProblem.ofMemorylessPolicy 0 (fun _ _ _ _ _ ↦ 0)
    (fun _ _ q _ ↦ WithLp.toLp 2 fun i : Fin 3 ↦ match i with
      | ⟨0, _⟩ => Optimization.cyclingPolyA (q 0)
      | ⟨1, _⟩ => Optimization.cyclingPolyB (q 0)
      | ⟨2, _⟩ => Optimization.cyclingPolyC (q 0))
    (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    (fun _ _ u _ d ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
      Optimization.cyclingLagrangeA (d 0) * u 0 +
      Optimization.cyclingLagrangeB (d 0) * u 1 + Optimization.cyclingLagrangeC (d 0) * u 2)
    {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `cstrDroppingCounterexample`. -/
theorem cstrDroppingCounterexample_def :
    cstrDroppingCounterexample =
      RobustControlProblem.ofMemorylessPolicy 0 (fun _ _ _ _ _ ↦ 0)
        (fun _ _ q _ ↦ WithLp.toLp 2 fun i : Fin 3 ↦ match i with
          | ⟨0, _⟩ => Optimization.cyclingPolyA (q 0)
          | ⟨1, _⟩ => Optimization.cyclingPolyB (q 0)
          | ⟨2, _⟩ => Optimization.cyclingPolyC (q 0))
        (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
        (fun _ _ u _ d ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
          Optimization.cyclingLagrangeA (d 0) * u 0 +
          Optimization.cyclingLagrangeB (d 0) * u 1 + Optimization.cyclingLagrangeC (d 0) * u 2)
        {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  unfold cstrDroppingCounterexample; rfl

/-- Canonical embedding of `x : ℝ` into `PolicyParam 1 1 1` with `r = 0`. -/
def cycEmbedQR (x : ℝ) : PolicyParam 1 1 1 :=
  PolicyParam.mk' (WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x) 0

/-- Definitional unfolding of `cycEmbedQR`. -/
theorem cycEmbedQR_def (x : ℝ) :
    cycEmbedQR x =
      PolicyParam.mk' (WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x) 0 := by
  unfold cycEmbedQR; rfl

/-- Compact convex policy domain `{qr | qr.q 0 0 ∈ [0, 10] ∧ qr.r = 0}` for the cycling example. -/
def cycFNew : Set (PolicyParam 1 1 1) := {qr | qr.q 0 0 ∈ Set.Icc (0 : ℝ) 10 ∧ qr.r = 0}

/-- Definitional unfolding of `cycFNew`. -/
theorem cycFNew_def :
    cycFNew = {qr : PolicyParam 1 1 1 | qr.q 0 0 ∈ Set.Icc (0 : ℝ) 10 ∧ qr.r = 0} := by
  unfold cycFNew; rfl

private def cycEmbedSc (u : ℝ) : Scenario 1 1 1 :=
  Scenario.mk' 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ u)

private lemma cstrDroppingCounterexample_eval
    (hne : (Finset.univ : Finset (Fin 1 × Fin 1)).Nonempty)
    (qr : PolicyParam 1 1 1) (sc : Scenario 1 1 1) :
    cstrDroppingCounterexample.aggStageConstraint hne
      (cstrDroppingCounterexample.rollout qr sc) sc =
      Optimization.cyclingConstraint (qr.q 0 0) (sc.d 0) := by
  let f : Fin 1 × Fin 1 → ℝ := fun kh ↦ cstrDroppingCounterexample.stageConstraint kh.1
    ((cstrDroppingCounterexample.rollout qr sc).x kh.1.castSucc)
    ((cstrDroppingCounterexample.rollout qr sc).u kh.1) (sc.w kh.1) sc.d kh.2
  have hsup : Finset.univ.sup' hne f = f (0, 0) := le_antisymm
    (Finset.sup'_le hne _ fun ⟨k, h⟩ _ ↦ by fin_cases k; fin_cases h; exact le_rfl)
    (Finset.le_sup' f (Finset.mem_univ (0, 0)))
  rw [RobustControlProblem.aggStageConstraint_def, Optimization.cyclingConstraint_def]
  change Finset.univ.sup' hne f = _; rw [hsup]
  have hu := cstrDroppingCounterexample.rollout_u_apply qr sc 0
  have hst : ∀ u : Vec 3, cstrDroppingCounterexample.stageConstraint 0
      ((cstrDroppingCounterexample.rollout qr sc).x (0 : Fin 1).castSucc) u (sc.w 0) sc.d 0 =
      Optimization.cyclingLagrangeA (sc.d 0) * u 0 + Optimization.cyclingLagrangeB (sc.d 0) * u 1 +
        Optimization.cyclingLagrangeC (sc.d 0) * u 2 := fun _ ↦ rfl
  change cstrDroppingCounterexample.stageConstraint 0 _ _ _ _ 0 = _
  rw [hst, congrArg (fun v : Vec 3 ↦ v 0) hu, congrArg (fun v : Vec 3 ↦ v 1) hu,
    congrArg (fun v : Vec 3 ↦ v 2) hu]
  rw [cstrDroppingCounterexample_def]; rfl

private lemma cstrDroppingCounterexample_isC1 : cstrDroppingCounterexample.IsC1Problem :=
  { contDiff_dynamics := fun _ ↦ contDiff_const, contDiff_terminalCost := contDiff_const
    contDiff_stageCost := fun _ ↦ contDiff_const
    contDiff_policy := fun k ↦ contDiff_piLp' 2 fun i ↦ by
      have hq : ContDiff ℝ 1 (fun v : PolicyInput k.1 1 1 1 ↦ (v.ofLp.2.ofLp.1 (Fin.last k.1)) 0) :=
        (contDiff_piLp_apply 2 (i := 0)).comp ((contDiff_piLp_apply 2 (i := Fin.last k.1)).comp
          (contDiff_withLp_fst.comp contDiff_withLp_snd))
      fin_cases i
      · change ContDiff ℝ 1 (fun v : PolicyInput k.1 1 1 1 ↦
          Optimization.cyclingPolyA ((v.ofLp.2.ofLp.1 (Fin.last k.1)) 0))
        simp_rw [Optimization.cyclingPolyA_def]
        exact ((hq.sub contDiff_const).mul (hq.sub contDiff_const)).mul (contDiff_const.sub hq)
      · change ContDiff ℝ 1 (fun v : PolicyInput k.1 1 1 1 ↦
          Optimization.cyclingPolyB ((v.ofLp.2.ofLp.1 (Fin.last k.1)) 0))
        simp_rw [Optimization.cyclingPolyB_def]
        exact ((hq.sub contDiff_const).mul (hq.sub contDiff_const)).mul (contDiff_const.sub hq)
      · change ContDiff ℝ 1 (fun v : PolicyInput k.1 1 1 1 ↦
          Optimization.cyclingPolyC ((v.ofLp.2.ofLp.1 (Fin.last k.1)) 0))
        simp_rw [Optimization.cyclingPolyC_def]
        exact (((hq.sub contDiff_const).mul (hq.sub contDiff_const)).mul
          (hq.sub contDiff_const)).mul (contDiff_const.sub hq)
    contDiff_stageConstraint := fun _ ↦ contDiff_piLp' 2 fun _ ↦ by
      have hd : ContDiff ℝ 1 (fun v : StageInput 1 3 1 1 ↦ v.d 0) :=
        (contDiff_piLp_apply 2 (i := 0)).comp (contDiff_withLp_snd.comp contDiff_withLp_snd)
      have hu : ∀ j : Fin 3, ContDiff ℝ 1 (fun v : StageInput 1 3 1 1 ↦ v.u j) := fun j ↦
        (contDiff_piLp_apply 2 (i := j)).comp (contDiff_withLp_snd.comp contDiff_withLp_fst)
      change ContDiff ℝ 1 (fun v : StageInput 1 3 1 1 ↦
        Optimization.cyclingLagrangeA (v.d 0) * v.u 0 +
        Optimization.cyclingLagrangeB (v.d 0) * v.u 1 +
        Optimization.cyclingLagrangeC (v.d 0) * v.u 2)
      simp_rw [Optimization.cyclingLagrangeA_def, Optimization.cyclingLagrangeB_def,
        Optimization.cyclingLagrangeC_def]
      exact ((((contDiff_const.mul (hd.pow 2)).mul ((hd.sub contDiff_const).pow 2)).mul (hu 0)).add
        (((contDiff_const.sub (hd.pow 2)).pow 2).mul (hu 1))).add
        (((contDiff_const.mul (hd.pow 2)).mul ((hd.add contDiff_const).pow 2)).mul (hu 2)) }

/-- Period-3 cycling counterexample for constraint dropping with nonlinear policy:
`cstrDroppingCounterexample` is $C^1$ with compact uncertainty, `cycFNew` is compact convex,
`qr ↦ (qr.q 0 0)^2` is strictly convex quadratic, and `g_k` is linear (hence convex) in `(x, u)`,
yet Blankenship–Falk constraint dropping cycles with period 3 and fails to converge to
`cycEmbedQR 9`. -/
theorem cstrDropping_nonlinear_policy_counterexample :
    let hne : (Finset.univ : Finset (Fin 1 × Fin 1)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    let sip := cstrDroppingCounterexample.toCostIndepSIP (fun qr ↦ (qr.q 0 0) ^ 2) cycFNew
      cstrDroppingCounterexample.uncertaintySet hne
    cstrDroppingCounterexample.IsC1Problem ∧ cstrDroppingCounterexample.IsCompactUncertainty ∧
    IsCompact cycFNew ∧ Convex ℝ cycFNew ∧ ContinuousOn (fun qr ↦ (qr.q 0 0) ^ 2) cycFNew ∧
    StrictConvexOn ℝ cycFNew (fun qr ↦ (qr.q 0 0) ^ 2) ∧
    (∀ (k : Fin 1) (h : Fin 1) (w d : Vec 1), ConvexOn ℝ Set.univ
      (fun xu : Vec 1 × Vec 3 ↦ cstrDroppingCounterexample.stageConstraint k xu.1 xu.2 w d h)) ∧
    (∀ qr, sip.IsOptimal qr ↔ qr = cycEmbedQR 9) ∧
    ∃ (H D : ℕ → Set (Scenario 1 1 1)) (qr : ℕ → PolicyParam 1 1 1) (sc : ℕ → Scenario 1 1 1),
      sip.IsConstraintDroppingSeq H D qr sc ∧
      ¬ Tendsto qr atTop (𝓝 (cycEmbedQR 9)) ∧
      ¬ ∃ L : PolicyParam 1 1 1, Tendsto qr atTop (𝓝 L) := by
  dsimp only
  let hne : (Finset.univ : Finset (Fin 1 × Fin 1)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let sip := cstrDroppingCounterexample.toCostIndepSIP (fun qr ↦ (qr.q 0 0) ^ 2) cycFNew
    cstrDroppingCounterexample.uncertaintySet hne
  have hU : cstrDroppingCounterexample.IsCompactUncertainty :=
    ⟨⟨0, vec1_zero_mem_Icc⟩, isCompact_vec1_Icc (-1) 1,
      ⟨0, vec1_zero_mem_Icc⟩, isCompact_vec1_Icc (-1) 1⟩
  have hF_eq : cycEmbedQR '' Set.Icc (0 : ℝ) 10 = cycFNew := by
    ext qr; rw [cycFNew_def]
    refine ⟨by rintro ⟨x, hx, rfl⟩; rw [cycEmbedQR_def]; exact ⟨hx, rfl⟩, fun ⟨hqx, hr⟩ ↦
      ⟨qr.q 0 0, hqx, PolicyParam.ext
        (PiLp.ext fun k ↦ PiLp.ext fun i ↦ by fin_cases k; fin_cases i; rfl) hr.symm⟩⟩
  have hF_comp : IsCompact cycFNew := hF_eq ▸ isCompact_Icc.image
    ((WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.comp
      (((PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.comp (continuous_pi fun _ ↦
        (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.comp (continuous_pi fun _ ↦
          continuous_id))).prodMk continuous_const))
  have hF_conv : Convex ℝ cycFNew := by
    rw [cycFNew_def]
    exact fun qr₁ h₁ qr₂ h₂ a b ha hb hab ↦
      ⟨convex_Icc (0 : ℝ) 10 h₁.1 h₂.1 ha hb hab, by
        change a • qr₁.r + b • qr₂.r = 0; rw [h₁.2, h₂.2, smul_zero, smul_zero, add_zero]⟩
  have hq0_cont : Continuous (fun qr : PolicyParam 1 1 1 ↦ qr.q 0 0) :=
    ((contDiff_piLp_apply 2 (i := 0)).comp
      ((contDiff_piLp_apply 2 (i := 0)).comp (PolicyParam.contDiff_q (n := 1)))).continuous
  have hJ_strict : StrictConvexOn ℝ cycFNew (fun qr ↦ (qr.q 0 0) ^ 2) :=
    ⟨hF_conv, fun qr₁ h₁ qr₂ h₂ hne' a b ha hb hab ↦ by
      rw [cycFNew_def] at h₁ h₂
      have hq_ne : qr₁.q 0 0 ≠ qr₂.q 0 0 := fun hqeq ↦ hne' <| PolicyParam.ext
        (PiLp.ext fun k ↦ PiLp.ext fun i ↦ by fin_cases k; fin_cases i; exact hqeq)
        (h₁.2.trans h₂.2.symm)
      have hb' : b = 1 - a := by linarith
      subst hb'; change (a * qr₁.q 0 0 + (1 - a) * qr₂.q 0 0) ^ 2 <
        a * (qr₁.q 0 0) ^ 2 + (1 - a) * (qr₂.q 0 0) ^ 2
      nlinarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hq_ne))]⟩
  have hg_lin_conv : ∀ (k : Fin 1) (h : Fin 1) (w d : Vec 1), ConvexOn ℝ Set.univ
      (fun xu : Vec 1 × Vec 3 ↦ cstrDroppingCounterexample.stageConstraint k xu.1 xu.2 w d h) :=
    fun k h w d ↦ ⟨convex_univ, fun xu₁ _ xu₂ _ a b _ _ _ ↦ by
      fin_cases h
      have hst : ∀ xu : Vec 1 × Vec 3, cstrDroppingCounterexample.stageConstraint k xu.1 xu.2 w d 0
          = Optimization.cyclingLagrangeA (d 0) * xu.2 0 +
            Optimization.cyclingLagrangeB (d 0) * xu.2 1 +
            Optimization.cyclingLagrangeC (d 0) * xu.2 2 := fun _ ↦ rfl
      change cstrDroppingCounterexample.stageConstraint k (a • xu₁ + b • xu₂).1
          (a • xu₁ + b • xu₂).2 w d 0 ≤
        a * cstrDroppingCounterexample.stageConstraint k xu₁.1 xu₁.2 w d 0 +
        b * cstrDroppingCounterexample.stageConstraint k xu₂.1 xu₂.2 w d 0
      rw [hst (a • xu₁ + b • xu₂), hst xu₁, hst xu₂]
      change _ * (a * xu₁.2 0 + b * xu₂.2 0) + _ * (a * xu₁.2 1 + b * xu₂.2 1) +
        _ * (a * xu₁.2 2 + b * xu₂.2 2) ≤ _; linarith⟩
  have hev := cstrDroppingCounterexample_eval hne
  have hqr_q : ∀ x : ℝ, (cycEmbedQR x).q 0 0 = x := fun _ ↦ rfl
  have hsc_d : ∀ u : ℝ, (cycEmbedSc u).d 0 = u := fun _ ↦ rfl
  have hsip_obj : ∀ qr : PolicyParam 1 1 1, sip.obj qr = (qr.q 0 0) ^ 2 := fun qr ↦ by
    dsimp only [sip]; rw [RobustControlProblem.toCostIndepSIP_obj]
  have hfeas_iff : ∀ (S : Set ℝ) (qr : PolicyParam 1 1 1),
      qr ∈ sip.feasibleOn (cycEmbedSc '' S) ↔
        qr.r = 0 ∧ qr.q 0 0 ∈ Optimization.cyclingSIP.feasibleOn S := fun S qr ↦ by
    rw [Optimization.SemiInfiniteProgram.mem_feasibleOn_iff,
      Optimization.SemiInfiniteProgram.mem_feasibleOn_iff,
      RobustControlProblem.toCostIndepSIP_baseSet, cycFNew_def, Optimization.cyclingSIP_baseSet]
    refine ⟨fun ⟨⟨hqx, hr⟩, hall⟩ ↦ ⟨hr, hqx, fun u hu ↦ by
        have h := hall (cycEmbedSc u) (mem_image_of_mem _ hu)
        rw [RobustControlProblem.toCostIndepSIP_constraint, hev, hsc_d] at h
        rw [Optimization.cyclingSIP_constraint]; exact h⟩,
      fun ⟨hr, hqx, hall⟩ ↦ ⟨⟨hqx, hr⟩, by
        rintro _ ⟨u, hu, rfl⟩; rw [RobustControlProblem.toCostIndepSIP_constraint, hev, hsc_d]
        simpa only [Optimization.cyclingSIP_constraint] using hall u hu⟩⟩
  have hfeas_full_iff : ∀ qr : PolicyParam 1 1 1, qr ∈ sip.feasibleSet ↔
      qr.r = 0 ∧ qr.q 0 0 ∈ Optimization.cyclingSIP.feasibleSet := fun qr ↦ by
    rw [Optimization.SemiInfiniteProgram.mem_feasibleSet_iff,
      Optimization.SemiInfiniteProgram.mem_feasibleSet_iff,
      RobustControlProblem.toCostIndepSIP_baseSet, cycFNew_def,
      RobustControlProblem.toCostIndepSIP_indexSet,
      Optimization.cyclingSIP_baseSet, Optimization.cyclingSIP_indexSet]
    simp only [RobustControlProblem.mem_uncertaintySet_iff,
      RobustControlProblem.mem_distTrajSet_iff]
    refine ⟨fun ⟨⟨hqx, hr⟩, hall⟩ ↦ ⟨hr, hqx, fun u hu ↦ by
        have h := hall (cycEmbedSc u) ⟨fun _ ↦ vec1_zero_mem_Icc, hu⟩
        rw [RobustControlProblem.toCostIndepSIP_constraint, hev, hsc_d] at h
        rw [Optimization.cyclingSIP_constraint]; exact h⟩,
      fun ⟨hr, hqx, hall⟩ ↦ ⟨⟨hqx, hr⟩, fun sc hsc ↦ by
        rw [RobustControlProblem.toCostIndepSIP_constraint, hev]
        simpa only [Optimization.cyclingSIP_constraint] using hall (sc.d 0) hsc.2⟩⟩
  have hopt_iff : ∀ qr : PolicyParam 1 1 1, sip.IsOptimal qr ↔ qr = cycEmbedQR 9 := fun qr ↦ by
    rw [Optimization.SemiInfiniteProgram.isOptimal_iff]
    refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, ?_⟩
    · obtain ⟨hr, hq_feas⟩ := (hfeas_full_iff qr).1 hfeas
      have hq9 := (Optimization.cyclingSIP_isOptimal_iff (qr.q 0 0)).1
        (Optimization.SemiInfiniteProgram.isOptimal_iff.2 ⟨hq_feas, isMinOn_iff.2 fun y hy ↦ by
          have hm := isMinOn_iff.1 hmin (cycEmbedQR y) ((hfeas_full_iff (cycEmbedQR y)).2 ⟨rfl, hy⟩)
          rw [hsip_obj, hsip_obj, hqr_q] at hm
          rw [Optimization.cyclingSIP_obj, Optimization.cyclingSIP_obj]; exact hm⟩)
      exact PolicyParam.ext
        (PiLp.ext fun k ↦ PiLp.ext fun i ↦ by fin_cases k; fin_cases i; exact hq9) hr
    · rintro rfl; have h9 := Optimization.SemiInfiniteProgram.isOptimal_iff.1
        ((Optimization.cyclingSIP_isOptimal_iff 9).2 rfl)
      exact ⟨(hfeas_full_iff (cycEmbedQR 9)).2 ⟨rfl, h9.1⟩,
        isMinOn_iff.2 fun y hy ↦ by
          have hm := isMinOn_iff.1 h9.2 (y.q 0 0) ((hfeas_full_iff y).1 hy).2
          rw [Optimization.cyclingSIP_obj, Optimization.cyclingSIP_obj] at hm
          rw [hsip_obj, hsip_obj, hqr_q]; exact hm⟩
  obtain ⟨hcyc_seq, _, hcyc_nolim⟩ := Optimization.cyclingSIP_isConstraintDroppingSeq
  have hinj : Function.Injective cycEmbedSc := fun _ _ h ↦ congrArg (fun sc : Scenario 1 1 1 ↦
    sc.d 0) h
  let H : ℕ → Set (Scenario 1 1 1) := fun k ↦ cycEmbedSc '' Optimization.cyclingSeqS k
  let D : ℕ → Set (Scenario 1 1 1) := fun k ↦ cycEmbedSc '' Optimization.cyclingSeqD k
  let qrSeq : ℕ → PolicyParam 1 1 1 := fun k ↦ cycEmbedQR (Optimization.cyclingSeqX k)
  let scSeq : ℕ → Scenario 1 1 1 := fun m ↦ cycEmbedSc (Optimization.cyclingSeqU m)
  have hseq : sip.IsConstraintDroppingSeq H D qrSeq scSeq :=
    { S_zero_finite := hcyc_seq.S_zero_finite.image cycEmbedSc
      S_subset := fun k ↦ by
        rintro _ ⟨u, hu, rfl⟩
        rw [RobustControlProblem.toCostIndepSIP_indexSet,
          RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff]
        have hsub := hcyc_seq.S_subset k hu
        rw [Optimization.cyclingSIP_indexSet] at hsub
        exact ⟨fun _ ↦ vec1_zero_mem_Icc, hsub⟩
      D_subset_inactive := fun k ↦ by
        rintro _ ⟨u, hu, rfl⟩
        have hi := Optimization.SemiInfiniteProgram.mem_inactiveSet_iff.1
          (hcyc_seq.D_subset_inactive k hu)
        refine Optimization.SemiInfiniteProgram.mem_inactiveSet_iff.2 ⟨mem_image_of_mem _ hi.1, ?_⟩
        rw [RobustControlProblem.toCostIndepSIP_constraint, hev, hqr_q, hsc_d]
        simpa only [Optimization.cyclingSIP_constraint] using hi.2
      S_step_lower := fun k ↦ by
        change cycEmbedSc '' Optimization.cyclingSeqS k \ cycEmbedSc '' Optimization.cyclingSeqD k
          ⊆ cycEmbedSc '' Optimization.cyclingSeqS (k + 1)
        rw [← Set.image_sdiff hinj]; exact Set.image_mono (hcyc_seq.S_step_lower k)
      S_step_upper := fun k ↦ by
        change cycEmbedSc '' Optimization.cyclingSeqS (k + 1) ⊆
          insert (cycEmbedSc (Optimization.cyclingSeqU (k + 1)))
            (cycEmbedSc '' Optimization.cyclingSeqS k \ cycEmbedSc '' Optimization.cyclingSeqD k)
        rw [← Set.image_sdiff hinj, ← Set.image_insert_eq]
        exact Set.image_mono (hcyc_seq.S_step_upper k)
      x_opt := fun k ↦ by
        have hk := Optimization.SemiInfiniteProgram.isOptimalOn_iff.1 (hcyc_seq.x_opt k)
        exact Optimization.SemiInfiniteProgram.isOptimalOn_iff.2 ⟨(hfeas_iff _ _).2 ⟨rfl, hk.1⟩,
          isMinOn_iff.2 fun y hy ↦ by
            have hm := isMinOn_iff.1 hk.2 (y.q 0 0) ((hfeas_iff _ y).1 hy).2
            rw [Optimization.cyclingSIP_obj, Optimization.cyclingSIP_obj] at hm
            rw [hsip_obj, hsip_obj, hqr_q]; exact hm⟩
      u_worst := fun k ↦ by
        have hw := Optimization.SemiInfiniteProgram.isWorstCaseIndex_iff.1 (hcyc_seq.u_worst k)
        refine Optimization.SemiInfiniteProgram.isWorstCaseIndex_iff.2 ⟨?_,
          isMaxOn_iff.2 fun sc hsc ↦ ?_⟩
        · rw [RobustControlProblem.toCostIndepSIP_indexSet,
            RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff]
          have hw1 := hw.1
          rw [Optimization.cyclingSIP_indexSet] at hw1
          exact ⟨fun _ ↦ vec1_zero_mem_Icc, hw1⟩
        · rw [RobustControlProblem.toCostIndepSIP_indexSet,
            RobustControlProblem.mem_uncertaintySet_iff] at hsc
          rw [RobustControlProblem.toCostIndepSIP_constraint,
            RobustControlProblem.toCostIndepSIP_constraint, hev, hev, hqr_q, hsc_d]
          have hsc2 : sc.d 0 ∈ Optimization.cyclingSIP.indexSet := by
            rw [Optimization.cyclingSIP_indexSet]; exact hsc.2
          simpa only [Optimization.cyclingSIP_constraint] using
            isMaxOn_iff.1 hw.2 (sc.d 0) hsc2
      u_mem_of_pos := fun k hpos ↦ by
        rw [RobustControlProblem.toCostIndepSIP_constraint, hev, hqr_q, hsc_d] at hpos
        have hpos' : 0 < Optimization.cyclingSIP.constraint
            (Optimization.cyclingSeqX k) (Optimization.cyclingSeqU (k + 1)) := by
          rw [Optimization.cyclingSIP_constraint]; exact hpos
        exact mem_image_of_mem _ (hcyc_seq.u_mem_of_pos k hpos') }
  have hnolim : ¬ ∃ L : PolicyParam 1 1 1, Tendsto qrSeq atTop (𝓝 L) := fun ⟨L, hL⟩ ↦
    hcyc_nolim ⟨L.q 0 0, hq0_cont.continuousAt.tendsto.comp hL⟩
  exact ⟨cstrDroppingCounterexample_isC1, hU, hF_comp, hF_conv, (hq0_cont.pow 2).continuousOn,
    hJ_strict, hg_lin_conv, hopt_iff, H, D, qrSeq, scSeq, hseq,
    fun h9 ↦ hnolim ⟨cycEmbedQR 9, h9⟩, hnolim⟩

end Counterexamples

/-! ### 3. Two-Stage Benchmark Non-Vacuity Witnesses -/

section BenchmarkWitnesses

private def benchProb : RobustControlProblem 2 1 1 1 1 1 1 1 :=
  RobustControlProblem.ofMemorylessPolicy 0 (fun _ x u w d ↦ x + u + w + d)
    (fun _ _ q r ↦ q + r) (fun x _ _ ↦ (x 0) ^ 2) (fun _ _ u _ _ ↦ (u 0) ^ 2)
    (fun _ x _ _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 - 3)
    {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1}

private lemma twoStageBenchmark_eq : twoStageBenchmark = benchProb := twoStageBenchmark_def

private lemma twoStage_mem_uncertaintySet {sc : Scenario 2 1 1} :
    sc ∈ twoStageBenchmark.uncertaintySet ↔
      (∀ k : Fin 2, sc.w k 0 ∈ Set.Icc (-1 : ℝ) 1) ∧ sc.d 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [twoStageBenchmark_eq, RobustControlProblem.mem_uncertaintySet_iff,
    RobustControlProblem.mem_distTrajSet_iff]
  rfl

private lemma benchScPos_mem_uncertaintySet : benchScPos ∈ twoStageBenchmark.uncertaintySet := by
  rw [twoStage_mem_uncertaintySet]
  refine ⟨fun k ↦ ?_, by rw [benchScPos_def]; change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num⟩
  fin_cases k <;> (rw [benchScPos_def]; change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num)

private lemma benchScNeg_mem_uncertaintySet : benchScNeg ∈ twoStageBenchmark.uncertaintySet := by
  rw [twoStage_mem_uncertaintySet]
  refine ⟨fun k ↦ ?_, by rw [benchScNeg_def]; change (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num⟩
  fin_cases k <;> (rw [benchScNeg_def]; change (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num)

private lemma twoStage_rollout_x0 (qr : PolicyParam 2 1 1) (sc : Scenario 2 1 1) :
    (twoStageBenchmark.rollout qr sc).x 0 0 = 0 := by
  rw [twoStageBenchmark_eq]
  exact congrArg (fun v : Vec 1 ↦ v 0) (benchProb.rollout_x_zero qr sc)

private lemma twoStage_rollout_u (qr : PolicyParam 2 1 1) (sc : Scenario 2 1 1) (k : Fin 2) :
    (twoStageBenchmark.rollout qr sc).u k 0 = qr.q k 0 + qr.r 0 := by
  rw [twoStageBenchmark_eq]
  exact congrArg (fun v : Vec 1 ↦ v 0) (benchProb.rollout_u_apply qr sc k)

private lemma twoStage_rollout_x1 (qr : PolicyParam 2 1 1) (sc : Scenario 2 1 1) :
    (twoStageBenchmark.rollout qr sc).x 1 0 = qr.q 0 0 + qr.r 0 + sc.w 0 0 + sc.d 0 := by
  have h : (twoStageBenchmark.rollout qr sc).x 1 0 =
      (twoStageBenchmark.rollout qr sc).x 0 0 + (twoStageBenchmark.rollout qr sc).u 0 0 +
        sc.w 0 0 + sc.d 0 := by
    rw [twoStageBenchmark_eq]
    exact congrArg (fun v : Vec 1 ↦ v 0) (benchProb.rollout_x_succ qr sc 0)
  rw [twoStage_rollout_x0, twoStage_rollout_u] at h
  linarith

private lemma twoStage_rollout_x2 (qr : PolicyParam 2 1 1) (sc : Scenario 2 1 1) :
    (twoStageBenchmark.rollout qr sc).x 2 0 =
      qr.q 0 0 + qr.q 1 0 + 2 * qr.r 0 + sc.w 0 0 + sc.w 1 0 + 2 * sc.d 0 := by
  have h : (twoStageBenchmark.rollout qr sc).x 2 0 =
      (twoStageBenchmark.rollout qr sc).x 1 0 + (twoStageBenchmark.rollout qr sc).u 1 0 +
        sc.w 1 0 + sc.d 0 := by
    rw [twoStageBenchmark_eq]
    exact congrArg (fun v : Vec 1 ↦ v 0) (benchProb.rollout_x_succ qr sc 1)
  rw [twoStage_rollout_x1, twoStage_rollout_u] at h
  linarith

private lemma twoStage_rollout_affine (qr₁ qr₂ : PolicyParam 2 1 1) (sc : Scenario 2 1 1)
    {a b : ℝ} (hab : a + b = 1) :
    twoStageBenchmark.rollout (a • qr₁ + b • qr₂) sc =
      a • twoStageBenchmark.rollout qr₁ sc + b • twoStageBenchmark.rollout qr₂ sc := by
  have hb : b = 1 - a := by linarith
  subst hb
  refine SystemTraj.ext (PiLp.ext fun k ↦ PiLp.ext fun j ↦ ?_)
    (PiLp.ext fun k ↦ PiLp.ext fun j ↦ ?_)
  · fin_cases j; fin_cases k
    · change (twoStageBenchmark.rollout (a • qr₁ + (1 - a) • qr₂) sc).x 0 0 =
        a * (twoStageBenchmark.rollout qr₁ sc).x 0 0 +
        (1 - a) * (twoStageBenchmark.rollout qr₂ sc).x 0 0
      rw [twoStage_rollout_x0, twoStage_rollout_x0, twoStage_rollout_x0]; ring
    · change (twoStageBenchmark.rollout (a • qr₁ + (1 - a) • qr₂) sc).x 1 0 =
        a * (twoStageBenchmark.rollout qr₁ sc).x 1 0 +
        (1 - a) * (twoStageBenchmark.rollout qr₂ sc).x 1 0
      rw [twoStage_rollout_x1, twoStage_rollout_x1, twoStage_rollout_x1]
      change (a * qr₁.q 0 0 + (1 - a) * qr₂.q 0 0) + (a * qr₁.r 0 + (1 - a) * qr₂.r 0) +
          sc.w 0 0 + sc.d 0 =
        a * (qr₁.q 0 0 + qr₁.r 0 + sc.w 0 0 + sc.d 0) +
        (1 - a) * (qr₂.q 0 0 + qr₂.r 0 + sc.w 0 0 + sc.d 0)
      ring
    · change (twoStageBenchmark.rollout (a • qr₁ + (1 - a) • qr₂) sc).x 2 0 =
        a * (twoStageBenchmark.rollout qr₁ sc).x 2 0 +
        (1 - a) * (twoStageBenchmark.rollout qr₂ sc).x 2 0
      rw [twoStage_rollout_x2, twoStage_rollout_x2, twoStage_rollout_x2]
      change (a * qr₁.q 0 0 + (1 - a) * qr₂.q 0 0) + (a * qr₁.q 1 0 + (1 - a) * qr₂.q 1 0) +
          2 * (a * qr₁.r 0 + (1 - a) * qr₂.r 0) + sc.w 0 0 + sc.w 1 0 + 2 * sc.d 0 =
        a * (qr₁.q 0 0 + qr₁.q 1 0 + 2 * qr₁.r 0 + sc.w 0 0 + sc.w 1 0 + 2 * sc.d 0) +
        (1 - a) * (qr₂.q 0 0 + qr₂.q 1 0 + 2 * qr₂.r 0 + sc.w 0 0 + sc.w 1 0 + 2 * sc.d 0)
      ring
  · fin_cases j
    change (twoStageBenchmark.rollout (a • qr₁ + (1 - a) • qr₂) sc).u k 0 =
      a * (twoStageBenchmark.rollout qr₁ sc).u k 0 +
      (1 - a) * (twoStageBenchmark.rollout qr₂ sc).u k 0
    rw [twoStage_rollout_u, twoStage_rollout_u, twoStage_rollout_u]
    change (a * qr₁.q k 0 + (1 - a) * qr₂.q k 0) + (a * qr₁.r 0 + (1 - a) * qr₂.r 0) =
      a * (qr₁.q k 0 + qr₁.r 0) + (1 - a) * (qr₂.q k 0 + qr₂.r 0)
    ring

private lemma twoStage_horizonCost (qr : PolicyParam 2 1 1) (sc : Scenario 2 1 1) :
    twoStageBenchmark.horizonCost (twoStageBenchmark.rollout qr sc) sc =
      (qr.q 0 0 + qr.q 1 0 + 2 * qr.r 0 + sc.w 0 0 + sc.w 1 0 + 2 * sc.d 0) ^ 2 +
        ((qr.q 0 0 + qr.r 0) ^ 2 + (qr.q 1 0 + qr.r 0) ^ 2) := by
  have h1 : twoStageBenchmark.horizonCost (twoStageBenchmark.rollout qr sc) sc =
      ((twoStageBenchmark.rollout qr sc).x 2 0) ^ 2 +
        (((twoStageBenchmark.rollout qr sc).u 0 0) ^ 2 +
          ((twoStageBenchmark.rollout qr sc).u 1 0) ^ 2) := by
    rw [twoStageBenchmark_eq, RobustControlProblem.horizonCost_def, Fin.sum_univ_two]
    rfl
  rw [h1, twoStage_rollout_x2, twoStage_rollout_u, twoStage_rollout_u]

private lemma twoStage_stageConstraint (k : Fin 2) (x u w d : Vec 1) :
    twoStageBenchmark.stageConstraint k x u w d 0 = x 0 - 3 := by
  rw [twoStageBenchmark_eq]; rfl

private lemma twoStage_aggStageConstraint
    (hne : (Finset.univ : Finset (Fin 2 × Fin 1)).Nonempty)
    (qr : PolicyParam 2 1 1) (sc : Scenario 2 1 1) :
    twoStageBenchmark.aggStageConstraint hne (twoStageBenchmark.rollout qr sc) sc =
      max (-3 : ℝ) (qr.q 0 0 + qr.r 0 + sc.w 0 0 + sc.d 0 - 3) := by
  rw [RobustControlProblem.aggStageConstraint_def]
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun ⟨k, h⟩ _ ↦ ?_
    obtain rfl : h = 0 := Subsingleton.elim h 0
    rw [twoStage_stageConstraint]
    fin_cases k
    · change (twoStageBenchmark.rollout qr sc).x 0 0 - 3 ≤ _
      rw [twoStage_rollout_x0, zero_sub]
      exact le_max_left (-3 : ℝ) (qr.q 0 0 + qr.r 0 + sc.w 0 0 + sc.d 0 - 3)
    · change (twoStageBenchmark.rollout qr sc).x 1 0 - 3 ≤ _
      rw [twoStage_rollout_x1]
      exact le_max_right (-3 : ℝ) (qr.q 0 0 + qr.r 0 + sc.w 0 0 + sc.d 0 - 3)
  · refine max_le ?_ ?_
    · have h0 := Finset.le_sup' (f := fun kh : Fin 2 × Fin 1 ↦
        twoStageBenchmark.stageConstraint kh.1 ((twoStageBenchmark.rollout qr sc).x kh.1.castSucc)
          ((twoStageBenchmark.rollout qr sc).u kh.1) (sc.w kh.1) sc.d kh.2)
        (Finset.mem_univ ((0 : Fin 2), (0 : Fin 1)))
      dsimp only at h0
      rw [twoStage_stageConstraint] at h0
      change (twoStageBenchmark.rollout qr sc).x 0 0 - 3 ≤ _ at h0
      rw [twoStage_rollout_x0] at h0
      linarith
    · have h1 := Finset.le_sup' (f := fun kh : Fin 2 × Fin 1 ↦
        twoStageBenchmark.stageConstraint kh.1 ((twoStageBenchmark.rollout qr sc).x kh.1.castSucc)
          ((twoStageBenchmark.rollout qr sc).u kh.1) (sc.w kh.1) sc.d kh.2)
        (Finset.mem_univ ((1 : Fin 2), (0 : Fin 1)))
      dsimp only at h1
      rw [twoStage_stageConstraint] at h1
      change (twoStageBenchmark.rollout qr sc).x 1 0 - 3 ≤ _ at h1
      rw [twoStage_rollout_x1] at h1
      exact h1

private lemma augZero16_mem_benchF : AugmentedParam.mk' 0 16 ∈ benchF := by
  rw [benchF_def, benchFqr_def]
  refine ⟨?_, by norm_num⟩
  simp only [AugmentedParam.qr_mk', Metric.mem_closedBall, dist_zero_right, norm_zero, zero_le_one]

private lemma isCompact_benchF : IsCompact benchF := by
  have himg : (@WithLp.toLp 2 (PolicyParam 2 1 1 × ℝ)) ''
      (Metric.closedBall (0 : PolicyParam 2 1 1) 1 ×ˢ Set.Icc (0 : ℝ) 20) = benchF := by
    ext (θ : AugmentedParam 2 1 1)
    rw [benchF_def, benchFqr_def]
    exact ⟨by rintro ⟨⟨qr, γ⟩, hmem, rfl⟩; exact hmem,
      fun hθ ↦ ⟨(θ.qr, θ.γ), hθ, AugmentedParam.mk'_qr_γ θ⟩⟩
  rw [← himg]
  exact ((isCompact_closedBall (0 : PolicyParam 2 1 1) 1).prod isCompact_Icc).image
    (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

private lemma twoStage_theta16_optimalOn_pair :
    (twoStageBenchmark.toCompactSIP benchF twoStageBenchmark.uncertaintySet).IsOptimalOn
      ({benchScPos, benchScNeg} : Set (Scenario 2 1 1)) (AugmentedParam.mk' 0 16) := by
  rw [Optimization.SemiInfiniteProgram.isOptimalOn_iff,
    Optimization.SemiInfiniteProgram.mem_feasibleOn_iff,
    RobustControlProblem.toCompactSIP_baseSet]
  refine ⟨⟨augZero16_mem_benchF, fun sc hsc ↦ ?_⟩, isMinOn_iff.2 fun θ' hθ' ↦ ?_⟩
  · rw [RobustControlProblem.toCompactSIP_constraint]
    have hrob := RobustControlProblem.isRobustSolution_iff.1
      twoStageBenchmark_isRobustSolution_and_exists_worstCase.1
    exact hrob sc (hsc.elim (fun h ↦ h ▸ benchScPos_mem_uncertaintySet)
      (fun h ↦ h ▸ benchScNeg_mem_uncertaintySet))
  · rw [Optimization.SemiInfiniteProgram.mem_feasibleOn_iff] at hθ'
    simp only [RobustControlProblem.toCompactSIP_obj, RobustControlProblem.toCompactSIP_constraint,
      AugmentedParam.γ_mk'] at hθ' ⊢
    have hp := (twoStageBenchmark.aggConstraint_nonpos_iff _ _ _).1
      (hθ'.2 benchScPos (Or.inl rfl))
    have hm := (twoStageBenchmark.aggConstraint_nonpos_iff _ _ _).1
      (hθ'.2 benchScNeg (Or.inr rfl))
    have hp1 := hp.1
    have hm1 := hm.1
    rw [twoStage_horizonCost] at hp1 hm1
    have hpos_vals : benchScPos.w 0 0 = 1 ∧ benchScPos.w 1 0 = 1 ∧ benchScPos.d 0 = 1 := by
      rw [benchScPos_def]; exact ⟨rfl, rfl, rfl⟩
    have hneg_vals : benchScNeg.w 0 0 = -1 ∧ benchScNeg.w 1 0 = -1 ∧ benchScNeg.d 0 = -1 := by
      rw [benchScNeg_def]; exact ⟨rfl, rfl, rfl⟩
    rw [hpos_vals.1, hpos_vals.2.1, hpos_vals.2.2] at hp1
    rw [hneg_vals.1, hneg_vals.2.1, hneg_vals.2.2] at hm1
    set s := θ'.qr.q 0 0 + θ'.qr.q 1 0 + 2 * θ'.qr.r 0
    have h1 : (s + 4) ^ 2 ≤ θ'.γ := by
      nlinarith [sq_nonneg (θ'.qr.q 0 0 + θ'.qr.r 0), sq_nonneg (θ'.qr.q 1 0 + θ'.qr.r 0)]
    have h2 : (s - 4) ^ 2 ≤ θ'.γ := by
      nlinarith [sq_nonneg (θ'.qr.q 0 0 + θ'.qr.r 0), sq_nonneg (θ'.qr.q 1 0 + θ'.qr.r 0)]
    nlinarith [sq_nonneg s]

private lemma twoStage_benchScPos_worstCase :
    twoStageBenchmark.IsWorstCaseScenario (AugmentedParam.mk' 0 16) benchScPos ∧
      twoStageBenchmark.gMax (AugmentedParam.mk' 0 16) twoStageBenchmark.uncertaintySet = 0 := by
  have hle_pos : twoStageBenchmark.aggConstraint (twoStageBenchmark.rollout 0 benchScPos)
      benchScPos 16 ≤ 0 :=
    (RobustControlProblem.isRobustSolution_iff.1
      twoStageBenchmark_isRobustSolution_and_exists_worstCase.1)
      benchScPos benchScPos_mem_uncertaintySet
  have hge_pos : 0 ≤ twoStageBenchmark.aggConstraint (twoStageBenchmark.rollout 0 benchScPos)
      benchScPos 16 := by
    have hc := twoStageBenchmark.horizonCost_sub_le_aggConstraint
      (twoStageBenchmark.rollout 0 benchScPos) benchScPos 16
    rw [twoStage_horizonCost] at hc
    have h0 : (0 : PolicyParam 2 1 1).q 0 0 = 0 ∧ (0 : PolicyParam 2 1 1).q 1 0 = 0 ∧
        (0 : PolicyParam 2 1 1).r 0 = 0 := ⟨rfl, rfl, rfl⟩
    have hp : benchScPos.w 0 0 = 1 ∧ benchScPos.w 1 0 = 1 ∧ benchScPos.d 0 = 1 := by
      rw [benchScPos_def]; exact ⟨rfl, rfl, rfl⟩
    rw [h0.1, h0.2.1, h0.2.2, hp.1, hp.2.1, hp.2.2] at hc
    linarith
  have heq0 : twoStageBenchmark.aggConstraint (twoStageBenchmark.rollout 0 benchScPos)
      benchScPos 16 = 0 := le_antisymm hle_pos hge_pos
  have hw : twoStageBenchmark.IsWorstCaseScenario (AugmentedParam.mk' 0 16) benchScPos := by
    rw [RobustControlProblem.isWorstCaseScenario_iff]
    refine ⟨benchScPos_mem_uncertaintySet, isMaxOn_iff.2 fun sc hsc ↦ ?_⟩
    simp only [AugmentedParam.qr_mk', AugmentedParam.γ_mk']
    exact ((RobustControlProblem.isRobustSolution_iff.1
      twoStageBenchmark_isRobustSolution_and_exists_worstCase.1) sc hsc).trans_eq heq0.symm
  exact ⟨hw, (twoStageBenchmark.gMax_eq_of_isWorstCaseScenario hw).trans (by
    simpa only [AugmentedParam.qr_mk', AugmentedParam.γ_mk'] using heq0)⟩

/-- Concrete non-vacuity witness on `twoStageBenchmark` instantiating exact Blankenship–Falk local
reduction convergence (`IsExactLocalReductionSeq.thm_convergence`) and envelope boundedness
(`rem_boundedG`) on `benchF`. -/
theorem twoStageBenchmark_convergence_and_boundedG_witness :
    let H_seq : ℕ → Set (Scenario 2 1 1) := fun _ ↦ {benchScPos, benchScNeg}
    let θ_seq : ℕ → AugmentedParam 2 1 1 := fun _ ↦ AugmentedParam.mk' 0 16
    let sc_seq : ℕ → Scenario 2 1 1 := fun _ ↦ benchScPos
    twoStageBenchmark.IsExactLocalReductionSeq benchF H_seq θ_seq sc_seq ∧
    ((∀ θ_star, ∀ φ : ℕ → ℕ, StrictMono φ →
        Tendsto (fun j ↦ θ_seq (φ j)) atTop (𝓝 θ_star) →
        (twoStageBenchmark.toCompactSIP benchF twoStageBenchmark.uncertaintySet).IsOptimal
          θ_star) ∧
      (∃ θ_star,
        (twoStageBenchmark.toCompactSIP benchF twoStageBenchmark.uncertaintySet).IsOptimal θ_star ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ θ_seq (φ j)) atTop (𝓝 θ_star)) ∧
      (Monotone (fun j ↦ (θ_seq j).γ) ∧
        ∀ θ_star,
          (twoStageBenchmark.toCompactSIP benchF twoStageBenchmark.uncertaintySet).IsOptimal
            θ_star →
          (∀ j, (θ_seq j).γ ≤ θ_star.γ) ∧
          Tendsto (fun j ↦ (θ_seq j).γ) atTop (𝓝 θ_star.γ)) ∧
      Tendsto (fun j ↦ max 0 (twoStageBenchmark.gMax (θ_seq j) twoStageBenchmark.uncertaintySet))
        atTop (𝓝 0) ∧
      (∀ θ_star,
        (∀ y, (twoStageBenchmark.toCompactSIP benchF twoStageBenchmark.uncertaintySet).IsOptimal y →
          y = θ_star) →
        Tendsto θ_seq atTop (𝓝 θ_star))) ∧
    (ContinuousOn (fun θ ↦ twoStageBenchmark.gMax θ twoStageBenchmark.uncertaintySet) benchF ∧
      (∃ m M : ℝ, ∀ θ ∈ benchF,
        m ≤ twoStageBenchmark.gMax θ twoStageBenchmark.uncertaintySet ∧
        twoStageBenchmark.gMax θ twoStageBenchmark.uncertaintySet ≤ M) ∧
      (∃ m M : ℝ, ∀ θ ∈ benchF, ∀ sc ∈ twoStageBenchmark.uncertaintySet,
        m ≤ twoStageBenchmark.aggConstraint (twoStageBenchmark.rollout θ.qr sc) sc θ.γ ∧
        twoStageBenchmark.aggConstraint (twoStageBenchmark.rollout θ.qr sc) sc θ.γ ≤ M)) := by
  dsimp only
  have hF_ne : benchF.Nonempty := ⟨AugmentedParam.mk' 0 16, augZero16_mem_benchF⟩
  have hF_comp : IsCompact benchF := isCompact_benchF
  let H_seq : ℕ → Set (Scenario 2 1 1) := fun _ ↦ {benchScPos, benchScNeg}
  let θ_seq : ℕ → AugmentedParam 2 1 1 := fun _ ↦ AugmentedParam.mk' 0 16
  let sc_seq : ℕ → Scenario 2 1 1 := fun _ ↦ benchScPos
  have hseq : twoStageBenchmark.IsExactLocalReductionSeq benchF H_seq θ_seq sc_seq :=
    { H_zero_finite := (Set.finite_singleton benchScNeg).insert benchScPos
      H_zero_subset := fun _ hs ↦ hs.elim
        (fun h ↦ h ▸ benchScPos_mem_uncertaintySet)
        (fun h ↦ h ▸ benchScNeg_mem_uncertaintySet)
      θ_opt := fun _ ↦ twoStage_theta16_optimalOn_pair
      sc_worst := fun _ ↦ twoStage_benchScPos_worstCase.1
      H_step_of_nonpos := fun _ _ ↦ rfl
      H_step_of_pos := fun j hpos ↦ by
        rw [twoStage_benchScPos_worstCase.2] at hpos
        exact absurd hpos (lt_irrefl 0) }
  exact ⟨hseq,
    hseq.thm_convergence twoStageBenchmark_isC1Problem
      twoStageBenchmark_isCompactUncertainty hF_comp,
    twoStageBenchmark.rem_boundedG twoStageBenchmark_isC1Problem
      twoStageBenchmark_isCompactUncertainty hF_ne hF_comp⟩

private lemma policyParam_norm_sq_eq (qr : PolicyParam 2 1 1) :
    ‖qr‖ ^ 2 = (qr.q 0 0) ^ 2 + (qr.q 1 0) ^ 2 + (qr.r 0) ^ 2 := by
  rw [PolicyParam.norm_sq_eq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Fin.sum_univ_one]
  have h1 : ‖qr.q 0‖ ^ 2 = (qr.q 0 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
  have h2 : ‖qr.q 1‖ ^ 2 = (qr.q 1 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
  have h3 : ‖qr.r 0‖ ^ 2 = (qr.r 0) ^ 2 := by simp [Real.norm_eq_abs]
  rw [h1, h2, h3]

private lemma strictConvexOn_policyParam_norm_sq :
    StrictConvexOn ℝ benchFqr (fun qr : PolicyParam 2 1 1 ↦ ‖qr‖ ^ 2) := by
  rw [benchFqr_def]
  refine ⟨convex_closedBall 0 1, fun qr₁ _ qr₂ _ hne a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [policyParam_norm_sq_eq, policyParam_norm_sq_eq, policyParam_norm_sq_eq]
  have hcoord : qr₁.q 0 0 ≠ qr₂.q 0 0 ∨ qr₁.q 1 0 ≠ qr₂.q 1 0 ∨ qr₁.r 0 ≠ qr₂.r 0 := by
    by_contra hall
    push Not at hall
    exact hne (PolicyParam.ext (PiLp.ext fun k ↦ PiLp.ext fun j ↦ by
      fin_cases j; fin_cases k <;> [exact hall.1; exact hall.2.1])
      (PiLp.ext fun j ↦ by fin_cases j; exact hall.2.2))
  have hpos_sum : 0 < (qr₁.q 0 0 - qr₂.q 0 0) ^ 2 + (qr₁.q 1 0 - qr₂.q 1 0) ^ 2 +
      (qr₁.r 0 - qr₂.r 0) ^ 2 := by
    rcases hcoord with h | h | h
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 h)) (sq_nonneg _))
        (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.2 h)))
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_pos_of_ne_zero (sub_ne_zero.2 h))
  have hmul : 0 < a * b * ((qr₁.q 0 0 - qr₂.q 0 0) ^ 2 + (qr₁.q 1 0 - qr₂.q 1 0) ^ 2 +
      (qr₁.r 0 - qr₂.r 0) ^ 2) := mul_pos (mul_pos ha hb) hpos_sum
  have hb' : b = 1 - a := by linarith
  subst hb'
  change (a * qr₁.q 0 0 + (1 - a) * qr₂.q 0 0) ^ 2 +
      (a * qr₁.q 1 0 + (1 - a) * qr₂.q 1 0) ^ 2 +
      (a * qr₁.r 0 + (1 - a) * qr₂.r 0) ^ 2 <
    a * ((qr₁.q 0 0) ^ 2 + (qr₁.q 1 0) ^ 2 + (qr₁.r 0) ^ 2) +
      (1 - a) * ((qr₂.q 0 0) ^ 2 + (qr₂.q 1 0) ^ 2 + (qr₂.r 0) ^ 2)
  nlinarith

private lemma twoStage_aggStageConstraint_zero_le_neg_one
    (hne : (Finset.univ : Finset (Fin 2 × Fin 1)).Nonempty)
    {sc : Scenario 2 1 1} (hsc : sc ∈ twoStageBenchmark.uncertaintySet) :
    twoStageBenchmark.aggStageConstraint hne (twoStageBenchmark.rollout 0 sc) sc ≤ -1 := by
  rw [twoStage_mem_uncertaintySet] at hsc
  rw [twoStage_aggStageConstraint]
  have h0 : (0 : PolicyParam 2 1 1).q 0 0 = 0 ∧ (0 : PolicyParam 2 1 1).r 0 = 0 := ⟨rfl, rfl⟩
  rw [h0.1, h0.2]
  exact max_le (by norm_num) (by linarith [(hsc.1 0).2, hsc.2.2])

/-- Concrete non-vacuity witness on `twoStageBenchmark` instantiating uncertainty-independent
constraint-dropping convergence (`thm_cstrDropping` via `convexOn_evalAggStageConstraint_of_affine`)
and the dropped-set discrepancy (`thm_cstrDropping_setDef_discrepancy`). -/
theorem twoStageBenchmark_cstrDropping_witness :
    let hne : (Finset.univ : Finset (Fin 2 × Fin 1)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    let J_new : PolicyParam 2 1 1 → ℝ := fun qr ↦ ‖qr‖ ^ 2
    let H_seq : ℕ → Set (Scenario 2 1 1) := fun _ ↦ {benchScPos, benchScNeg}
    let D_seq : ℕ → Set (Scenario 2 1 1) := fun _ ↦ ∅
    let qr_seq : ℕ → PolicyParam 2 1 1 := fun _ ↦ 0
    let sc_seq : ℕ → Scenario 2 1 1 := fun _ ↦ benchScPos
    let sip := twoStageBenchmark.toCostIndepSIP J_new benchFqr
      twoStageBenchmark.uncertaintySet hne
    let qr_act : PolicyParam 2 1 1 :=
      PolicyParam.mk' (WithLp.toLp 2 ![WithLp.toLp 2 fun _ ↦ (1 : ℝ), 0]) 0
    let H_disc : Set (Scenario 2 1 1) := {benchScPos, 0}
    sip.IsConstraintDroppingSeq H_seq D_seq qr_seq sc_seq ∧
    (∃! qr_star, sip.IsOptimal qr_star ∧ Tendsto qr_seq atTop (𝓝 qr_star) ∧
      Tendsto (fun j ↦ J_new (qr_seq j)) atTop (𝓝 (J_new qr_star))) ∧
    ({sc ∈ H_disc | twoStageBenchmark.gMaxNew hne qr_act H_disc < 0} = ∅ ∧
      (0 : Scenario 2 1 1) ∈ sip.inactiveSet H_disc qr_act ∧
      {sc ∈ H_disc | twoStageBenchmark.gMaxNew hne qr_act H_disc < 0} ≠
        sip.inactiveSet H_disc qr_act) := by
  dsimp only
  let hne : (Finset.univ : Finset (Fin 2 × Fin 1)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let J_new : PolicyParam 2 1 1 → ℝ := fun qr ↦ ‖qr‖ ^ 2
  let H_seq : ℕ → Set (Scenario 2 1 1) := fun _ ↦ {benchScPos, benchScNeg}
  let D_seq : ℕ → Set (Scenario 2 1 1) := fun _ ↦ ∅
  let qr_seq : ℕ → PolicyParam 2 1 1 := fun _ ↦ 0
  let sc_seq : ℕ → Scenario 2 1 1 := fun _ ↦ benchScPos
  let sip := twoStageBenchmark.toCostIndepSIP J_new benchFqr
    twoStageBenchmark.uncertaintySet hne
  have hF_comp : IsCompact benchFqr := by
    rw [benchFqr_def]; exact isCompact_closedBall (0 : PolicyParam 2 1 1) 1
  have hF_conv : Convex ℝ benchFqr := by
    rw [benchFqr_def]; exact convex_closedBall (0 : PolicyParam 2 1 1) 1
  have hJ_cont : ContinuousOn J_new benchFqr := (continuous_norm.pow 2).continuousOn
  have hg_conv : ∀ sc ∈ twoStageBenchmark.uncertaintySet,
      ConvexOn ℝ benchFqr (fun qr ↦ twoStageBenchmark.aggStageConstraint hne
        (twoStageBenchmark.rollout qr sc) sc) := fun sc _ ↦
    twoStageBenchmark.convexOn_evalAggStageConstraint_of_affine hF_conv hne sc
      (fun qr₁ _ qr₂ _ a b _ _ hab ↦ twoStage_rollout_affine qr₁ qr₂ sc hab)
      (fun k h ↦ ⟨convex_univ, fun xu₁ _ xu₂ _ a b _ _ hab ↦ by
        obtain rfl : h = 0 := Subsingleton.elim h 0
        dsimp only
        rw [twoStage_stageConstraint, twoStage_stageConstraint, twoStage_stageConstraint]
        have hb' : b = 1 - a := by linarith
        subst hb'
        change a * xu₁.1 0 + (1 - a) * xu₂.1 0 - 3 ≤ a * (xu₁.1 0 - 3) + (1 - a) * (xu₂.1 0 - 3)
        ring_nf; exact le_rfl⟩)
  have h0_mem : (0 : PolicyParam 2 1 1) ∈ benchFqr := by
    rw [benchFqr_def, Metric.mem_closedBall, dist_zero_right, norm_zero]
    exact zero_le_one
  have hfeas_ne : sip.feasibleSet.Nonempty := by
    refine ⟨0, Optimization.SemiInfiniteProgram.mem_feasibleSet_iff.2 ⟨h0_mem, fun sc hsc ↦ ?_⟩⟩
    rw [RobustControlProblem.toCostIndepSIP_constraint]
    exact (twoStage_aggStageConstraint_zero_le_neg_one hne hsc).trans (by norm_num)
  have hseq : sip.IsConstraintDroppingSeq H_seq D_seq qr_seq sc_seq :=
    { S_zero_finite := (Set.finite_singleton benchScNeg).insert benchScPos
      S_subset := fun _ sc hs ↦ hs.elim
        (fun h ↦ h ▸ benchScPos_mem_uncertaintySet)
        (fun h ↦ h ▸ benchScNeg_mem_uncertaintySet)
      D_subset_inactive := fun _ ↦ Set.empty_subset _
      S_step_lower := fun _ ↦ by simp [H_seq, D_seq]
      S_step_upper := fun _ ↦ by simp [H_seq, D_seq]
      x_opt := fun _ ↦ by
        rw [Optimization.SemiInfiniteProgram.isOptimalOn_iff,
          Optimization.SemiInfiniteProgram.mem_feasibleOn_iff]
        refine ⟨⟨h0_mem, fun sc hsc ↦ ?_⟩, isMinOn_iff.2 fun qr' _ ↦ ?_⟩
        · rw [RobustControlProblem.toCostIndepSIP_constraint]
          exact (twoStage_aggStageConstraint_zero_le_neg_one hne
            (hsc.elim (fun h ↦ h ▸ benchScPos_mem_uncertaintySet)
              (fun h ↦ h ▸ benchScNeg_mem_uncertaintySet))).trans (by norm_num)
        · rw [RobustControlProblem.toCostIndepSIP_obj]
          dsimp only [J_new, qr_seq]
          rw [norm_zero, zero_pow (by norm_num)]
          exact sq_nonneg ‖qr'‖
      u_worst := fun _ ↦ by
        rw [Optimization.SemiInfiniteProgram.isWorstCaseIndex_iff,
          RobustControlProblem.toCostIndepSIP_indexSet]
        refine ⟨benchScPos_mem_uncertaintySet, isMaxOn_iff.2 fun sc hsc ↦ ?_⟩
        dsimp only [qr_seq, sc_seq]
        rw [RobustControlProblem.toCostIndepSIP_constraint,
          RobustControlProblem.toCostIndepSIP_constraint]
        have h1 := twoStage_aggStageConstraint_zero_le_neg_one hne hsc
        have h2 : twoStageBenchmark.aggStageConstraint hne
            (twoStageBenchmark.rollout 0 benchScPos) benchScPos = -1 := by
          rw [twoStage_aggStageConstraint]
          have h0 : (0 : PolicyParam 2 1 1).q 0 0 = 0 ∧ (0 : PolicyParam 2 1 1).r 0 = 0 :=
            ⟨rfl, rfl⟩
          have hp : benchScPos.w 0 0 = 1 ∧ benchScPos.d 0 = 1 := by
            rw [benchScPos_def]; exact ⟨rfl, rfl⟩
          rw [h0.1, h0.2, hp.1, hp.2]
          norm_num
        linarith
      u_mem_of_pos := fun _ hpos ↦ by
        rw [RobustControlProblem.toCostIndepSIP_constraint] at hpos
        linarith [twoStage_aggStageConstraint_zero_le_neg_one hne benchScPos_mem_uncertaintySet] }
  let qr_act : PolicyParam 2 1 1 :=
    PolicyParam.mk' (WithLp.toLp 2 ![WithLp.toLp 2 fun _ ↦ (1 : ℝ), 0]) 0
  let H_disc : Set (Scenario 2 1 1) := {benchScPos, 0}
  have hact_eq : twoStageBenchmark.aggStageConstraint hne
      (twoStageBenchmark.rollout qr_act benchScPos) benchScPos = 0 := by
    rw [twoStage_aggStageConstraint]
    have hq : qr_act.q 0 0 = 1 ∧ qr_act.r 0 = 0 := ⟨rfl, rfl⟩
    have hp : benchScPos.w 0 0 = 1 ∧ benchScPos.d 0 = 1 := by
      rw [benchScPos_def]; exact ⟨rfl, rfl⟩
    rw [hq.1, hq.2, hp.1, hp.2]
    norm_num
  have hinact_lt : twoStageBenchmark.aggStageConstraint hne
      (twoStageBenchmark.rollout qr_act 0) 0 < 0 := by
    rw [twoStage_aggStageConstraint]
    have hq : qr_act.q 0 0 = 1 ∧ qr_act.r 0 = 0 := ⟨rfl, rfl⟩
    have h0 : (0 : Scenario 2 1 1).w 0 0 = 0 ∧ (0 : Scenario 2 1 1).d 0 = 0 := ⟨rfl, rfl⟩
    rw [hq.1, hq.2, h0.1, h0.2]
    norm_num
  exact ⟨hseq,
    twoStageBenchmark.thm_cstrDropping twoStageBenchmark_isC1Problem
      twoStageBenchmark_isCompactUncertainty hne hF_comp hF_conv hJ_cont
      strictConvexOn_policyParam_norm_sq hg_conv hfeas_ne hseq,
    twoStageBenchmark.thm_cstrDropping_setDef_discrepancy hne
      ((Set.finite_singleton (0 : Scenario 2 1 1)).insert benchScPos)
      (Or.inl rfl) hact_eq (Or.inr rfl) hinact_lt⟩

end BenchmarkWitnesses

end Papers.arxiv_2303_08540
