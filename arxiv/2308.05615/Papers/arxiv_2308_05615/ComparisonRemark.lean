module

public import Papers.arxiv_2308_05615.ComparisonTheorem
public import TauCeti.Analysis.Semigroups.Group.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Group.Generator

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Comparison Remark `\label{CSbis}`: `ADT⁺` and `C₀`-Group Comparison

Formalizes the Remark at the end of Section 4 (`revision.tex:460-478`) of
Bivziuk–Dashkovskiy–Slynko (`arXiv:2308.05615`) under standard Lean axioms:
- `comparisonTheorem_adtPlus`: one-sided `ADT⁺` comparison theorem reducing `\eqref{DEq-1}`
  to `\eqref{CSbis}` for analytic semigroups.
- `hadamardSeriesWellPosed_of_group` and `comparisonTheorem_group`: `C₀`-group comparison theorem
  under `ADT`, showing `D(A) = ⊤` and reducing `\eqref{DEq-1}` to `\eqref{CSbis}`.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter Topology TauCeti.Semigroups

/-! ### Section 4: Remark `\label{CSbis}` (`ADT⁺` and `C₀`-Group Comparison) -/

section RemarkCSbis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma real_smul_comm_of_complex {c : ℝ} {x : X} :
    c • x = (c : ℂ) • x := (RCLike.real_smul_eq_coe_smul c x).symm

private def closedCompCLM (Q : X →ₗ.[ℂ] X) (hQ : Q.IsClosed) (T : X →L[ℂ] X)
    (hT : ∀ y : X, T y ∈ Q.domain) : X →L[ℂ] X :=
  let g : X →ₗ[ℂ] X :=
    { toFun := fun y ↦ Q ⟨T y, hT y⟩
      map_add' := fun y z ↦ by
        rw [show (⟨T (y + z), hT (y + z)⟩ : Q.domain) = ⟨T y, hT y⟩ + ⟨T z, hT z⟩ from
            Subtype.ext (T.map_add y z), Q.map_add]
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, show (⟨T (c • y), hT (c • y)⟩ : Q.domain) = c • ⟨T y, hT y⟩ from
            Subtype.ext (T.map_smul c y), Q.map_smul] }
  ContinuousLinearMap.ofIsClosedGraph <| by
    let phi : X × X → X × X := fun p ↦ (T p.1, p.2)
    rw [show (g.graph : Set (X × X)) = phi ⁻¹' (Q.graph : Set (X × X)) from by
      ext ⟨y, z⟩
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_graph_iff,
        LinearPMap.mem_graph_iff, phi, g, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun hyz ↦ ⟨⟨T y, hT y⟩, rfl, hyz.symm⟩, fun ⟨w, hw1, hw2⟩ ↦ by
        rw [show w = ⟨T y, hT y⟩ from Subtype.ext hw1] at hw2; exact hw2.symm⟩]
    exact hQ.preimage ((T.continuous.comp continuous_fst).prodMk continuous_snd)

private lemma closedCompCLM_apply (Q : X →ₗ.[ℂ] X) (hQ : Q.IsClosed) (T : X →L[ℂ] X)
    (hT : ∀ y : X, T y ∈ Q.domain) (y : X) :
    closedCompCLM Q hQ T hT y = Q ⟨T y, hT y⟩ := rfl

/-- **Remark (`\label{CSbis}`, `ADT⁺` case, `revision.tex:462-478`)**:
If `τ` satisfies the one-sided `ADT⁺` condition (`IsADTPlusSchedule τ θ χmax`, allowing arbitrary
`χmax ≥ 0`), then asymptotic stability of `\eqref{CSbis}` implies asymptotic stability of
`\eqref{DEq-1}`. -/
theorem comparisonTheorem_adtPlus (A B : X →ₗ.[ℂ] X) {a φ K K₁ η θ χmax : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) {τ : ℕ → ℝ}
    (hτ : IsADTPlusSchedule τ θ χmax)
    (hcs : IsImpulsiveAsympStable (semigroupOfPazy A hA)
      (comparisonPlusJumpSeq A B hA hAB (hadamardSeriesWellPosed_of_bound hA hB) τ θ)
      (jumpPreservesDomain_comparisonPlusJumpSeq A B hA hAB
        (hadamardSeriesWellPosed_of_bound hA hB) τ θ)
      (periodicSchedule θ) (tendsto_periodicSchedule hτ.theta_pos)) :
    IsImpulsiveAsympStable (semigroupOfPazy A hA) (fun _ ↦ B.restrictScalars ℝ)
      (jumpPreservesDomain_const (jumpPreservesDomain_of_hasNestedCommutators hA hAB))
      τ hτ.tendsto_atTop := by
  have hwp := hadamardSeriesWellPosed_of_bound hA hB
  obtain ⟨M, hM1, hM⟩ := exists_norm_realOperator_le_on_Icc (semigroupOfPazy A hA)
    (add_nonneg hτ.theta_pos.le hτ.chiMax_nonneg)
  have hsum_op := summable_comparisonMajorant_of_bound A B hA hAB hB hτ.theta_pos χmax
  let μ : ℝ := ∑' m : ℕ, (|χmax| ^ m / (m.factorial : ℝ)) *
    ‖nestedCommutatorSemigroupOp A B hA hAB θ hτ.theta_pos m‖
  have hχ_Icc (k : ℕ) : chiSeq τ θ k ∈ Set.Icc 0 (θ + χmax) :=
    ⟨hτ.chiSeq_nonneg k, (hτ.chiSeq_le k).trans (by linarith [hτ.theta_pos])⟩
  refine comparison_stability_core A B hA hAB hwp hτ.strictMono hτ.tendsto_atTop hτ.theta_pos
    0 (comparisonPlusJumpSeq A B hA hAB hwp τ θ)
    (fun j ↦ by rw [zero_add]; exact comparisonPlusJumpSeq_def A B hA hAB hwp τ θ j)
    (jumpPreservesDomain_comparisonPlusJumpSeq A B hA hAB hwp τ θ)
    (semigroupOfPazy A hA).realOperator
    (fun v ↦ by rw [sub_zero]; exact semigroupOfPazy_apply_mem_domain A hA hτ.theta_pos (v : X))
    (fun v ↦ by
      simp only [sub_zero, zero_add]
      rw [← semigroupOfPazy_realOperator_add hA (hτ.chiSeq_nonneg 1) hτ.theta_pos.le]
      congr 2
      simp only [chiSeq_def, Nat.cast_one, one_mul]
      ring)
    (fun k v ↦ by
      simp only [zero_add]
      rw [← semigroupOfPazy_realOperator_add hA (hτ.step_pos (k + 1)).le (hτ.chiSeq_nonneg (k + 1)),
        ← semigroupOfPazy_realOperator_add hA (hτ.chiSeq_nonneg (k + 2)) hτ.theta_pos.le]
      congr 2
      simp only [chiSeq_def, Nat.cast_add, Nat.cast_ofNat]
      ring)
    (fun k v ↦ by
      rw [zero_add]
      exact semigroupOfPazy_mem_domain_of_nonneg A hA (hτ.chiSeq_nonneg (k + 1)) v)
    (fun k v ↦ by
      rw [hadamardSeriesOp_apply]
      simp only [zero_add]
      exact hadamard_sectorial_formula A B hA hAB hB (hτ.chiSeq_nonneg (k + 1)) v)
    M hM1
    (fun t ht ↦ hM t ⟨ht.1, ht.2.trans <| by
      have h1 := hτ.step_le 0
      linarith⟩)
    (fun k t ht ↦ hM (t - τ (k + 1)) ⟨sub_nonneg.mpr ht.1.le,
      (sub_le_sub_right ht.2 (τ (k + 1))).trans (hτ.step_le (k + 1))⟩)
    (fun k ↦ by rw [zero_add]; exact hM _ (hχ_Icc (k + 1)))
    μ (tsum_nonneg fun _ ↦ mul_nonneg
      (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)) (norm_nonneg _))
    (fun x₀ ↦ by
      have hx₀_mem : (semigroupOfPazy A hA).realOperator (θ - 0) (x₀ : X) ∈ A.domain := by
        simpa [sub_zero] using semigroupOfPazy_apply_mem_domain A hA hτ.theta_pos (x₀ : X)
      simp only [sub_zero]
      rw [hadamardSeriesOp_apply]
      have hterm (m : ℕ) :
          ‖((0 + chiSeq τ θ 1) ^ m / (m.factorial : ℝ)) •
              nestedCommutator A B m
                ⟨(semigroupOfPazy A hA).realOperator θ (x₀ : X),
                  hAB.domain_le m (by simpa [sub_zero] using hx₀_mem)⟩‖ ≤
            ((|χmax| ^ m / (m.factorial : ℝ)) *
              ‖nestedCommutatorSemigroupOp A B hA hAB θ hτ.theta_pos m‖) * ‖(x₀ : X)‖ := by
        rw [zero_add, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
          abs_of_nonneg (hτ.chiSeq_nonneg 1),
          ← nestedCommutatorSemigroupOp_apply A B hA hAB hτ.theta_pos m (x₀ : X)]
        have hp : (chiSeq τ θ 1) ^ m ≤ |χmax| ^ m :=
          pow_le_pow_left₀ (hτ.chiSeq_nonneg 1)
            ((hτ.chiSeq_le 1).trans (le_abs_self χmax)) m
        calc ((chiSeq τ θ 1) ^ m / (m.factorial : ℝ)) *
                ‖nestedCommutatorSemigroupOp A B hA hAB θ hτ.theta_pos m (x₀ : X)‖
            ≤ (|χmax| ^ m / (m.factorial : ℝ)) *
                (‖nestedCommutatorSemigroupOp A B hA hAB θ hτ.theta_pos m‖ * ‖(x₀ : X)‖) :=
                mul_le_mul (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _))
                  (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
          _ = ((|χmax| ^ m / (m.factorial : ℝ)) *
                ‖nestedCommutatorSemigroupOp A B hA hAB θ hτ.theta_pos m‖) * ‖(x₀ : X)‖ := by
                ring
      have hsum_norm : Summable fun m : ℕ ↦ ‖((0 + chiSeq τ θ 1) ^ m / (m.factorial : ℝ)) •
          nestedCommutator A B m
            ⟨(semigroupOfPazy A hA).realOperator θ (x₀ : X),
              hAB.domain_le m (by simpa [sub_zero] using hx₀_mem)⟩‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsum_op.mul_right ‖(x₀ : X)‖)
      refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
      refine (hsum_norm.tsum_le_tsum hterm (hsum_op.mul_right ‖(x₀ : X)‖)).trans_eq ?_
      rw [tsum_mul_right])
    hcs

omit [CompleteSpace X] in
private lemma isClosed_toPMap_top' (T : X →L[ℂ] X) : (T.toLinearMap.toPMap ⊤).IsClosed := by
  rw [LinearPMap.IsClosed, show ((T.toLinearMap.toPMap ⊤).graph : Set (X × X)) =
      (fun p : X × X ↦ p.2 - T p.1) ⁻¹' {0} from by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨w, hw1, hw2⟩ ↦ by
        rw [← hw2, show (T.toLinearMap.toPMap ⊤) w = T x from by rw [← hw1]; rfl, sub_self],
      fun h ↦ ⟨⟨x, Submodule.mem_top⟩, rfl, (sub_eq_zero.mp h).symm⟩⟩]
  exact isClosed_singleton.preimage (continuous_snd.sub (T.continuous.comp continuous_fst))

omit [CompleteSpace X] in
private lemma closure_toPMap_top_eq (T : X →L[ℂ] X) :
    (T.toLinearMap.toPMap ⊤).closure = T.toLinearMap.toPMap ⊤ := by
  have hcl := isClosed_toPMap_top' T
  exact (LinearPMap.le_of_le_graph (by
    rw [← hcl.isClosable.graph_closure_eq_closure_graph,
      hcl.submodule_topologicalClosure_eq])).antisymm (LinearPMap.le_closure _)

private lemma group_domain_eq_top {A : X →ₗ.[ℂ] X} {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    {U : StronglyContinuousGroup X} (hU : U.toSemigroup = semigroupOfPazy A hA) :
    A.domain = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← U.map_apply_map_neg_apply 1 x, ← U.toSemigroup_realOperator_of_nonneg zero_le_one, hU]
  exact semigroupOfPazy_apply_mem_domain A hA zero_lt_one (U (-1) x)

private lemma restrictScalars_exp_eq (T : X →L[ℂ] X) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • T)).restrictScalars ℝ =
      NormedSpace.exp (t • T.restrictScalars ℝ) := by
  let res : (X →L[ℂ] X) →L[ℝ] (X →L[ℝ] X) :=
    LinearMap.mkContinuous
      { toFun := fun S ↦ S.restrictScalars ℝ
        map_add' := fun S₁ S₂ ↦ by ext x; rfl
        map_smul' := fun c S ↦ by ext x; exact real_smul_comm_of_complex }
      1 (fun S ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x ↦ S.le_opNorm x)
  have hpow (S : X →L[ℂ] X) (m : ℕ) : (S ^ m).restrictScalars ℝ = (S.restrictScalars ℝ) ^ m := by
    induction m with
    | zero => ext x; rfl
    | succ m ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      ext x
      exact congrFun (congrArg DFunLike.coe ih) (S x)
  have hsmul : ((t : ℂ) • T).restrictScalars ℝ = t • T.restrictScalars ℝ := by
    ext x; exact real_smul_comm_of_complex.symm
  have hs := (NormedSpace.expSeries_summable' (𝕂 := ℂ) ((t : ℂ) • T)).hasSum.map res res.continuous
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) ((t : ℂ) • T),
    congrFun (NormedSpace.exp_eq_tsum ℝ) (t • T.restrictScalars ℝ)]
  change res (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ • ((t : ℂ) • T) ^ m)) = _
  rw [← hs.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  change (((m.factorial : ℂ)⁻¹ • ((t : ℂ) • T) ^ m).restrictScalars ℝ) =
    (m.factorial : ℝ)⁻¹ • (t • T.restrictScalars ℝ) ^ m
  ext x
  have hinv : ((m.factorial : ℂ)⁻¹ : ℂ) = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [ContinuousLinearMap.coe_restrictScalars', smul_apply, hinv, ← real_smul_comm_of_complex]
  have hterm : (((t : ℂ) • T) ^ m) x = ((t • T.restrictScalars ℝ) ^ m) x := by
    change (((((t : ℂ) • T) ^ m).restrictScalars ℝ) x) = _
    rw [hpow, hsmul]
  rw [hterm, smul_apply]

omit [CompleteSpace X] in
private lemma rawCommutatorStep_toPMap_top (A_b Q_b : X →L[ℂ] X) :
    rawCommutatorStep (A_b.toLinearMap.toPMap ⊤) (Q_b.toLinearMap.toPMap ⊤) =
      (boundedCommutator Q_b A_b).toLinearMap.toPMap ⊤ := by
  refine LinearPMap.ext ?_ fun x hx _ ↦ ?_
  · rw [rawCommutatorStep_domain, LinearMap.toPMap_domain, eq_top_iff]
    intro y _
    rw [mem_commutatorPreDomain_iff]
    exact ⟨Submodule.mem_top, Submodule.mem_top, Submodule.mem_top, Submodule.mem_top⟩
  · have hx' := hx
    rw [rawCommutatorStep_domain] at hx'
    obtain ⟨hxA, hxQ, hAx, hQx⟩ := mem_commutatorPreDomain_iff.mp hx'
    rw [rawCommutatorStep_apply _ _ hxA hxQ hAx hQx (hx := hx)]
    exact (boundedCommutator_apply Q_b A_b x).symm

/-- Well-posedness of `hadamardSeriesOp` when `semigroupOfPazy A hA` extends to a `C₀`-group `U`
(forcing `A` and `B` to be bounded on `X`). -/
theorem hadamardSeriesWellPosed_of_group {A B : X →ₗ.[ℂ] X} {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    {U : StronglyContinuousGroup X} (hU : U.toSemigroup = semigroupOfPazy A hA) (s : ℝ) :
    HadamardSeriesWellPosed A B hAB s := by
  have hAdom : A.domain = ⊤ := group_domain_eq_top hA hU
  have hmemA (w : X) : w ∈ A.domain := by rw [hAdom]; exact Submodule.mem_top
  have hBdom : B.domain = ⊤ :=
    eq_top_iff.mpr fun x _ ↦
      nestedCommutator_zero A B ▸ hAB.domain_le 0 (hmemA x)
  have hmemB (w : X) : w ∈ B.domain := by rw [hBdom]; exact Submodule.mem_top
  let A_b : X →L[ℂ] X := closedCompCLM A hA.isClosed (ContinuousLinearMap.id ℂ X)
    (fun y ↦ hmemA ((ContinuousLinearMap.id ℂ X) y))
  let B_b : X →L[ℂ] X := closedCompCLM B ((hasNestedCommutators_iff A B).mp hAB).1
    (ContinuousLinearMap.id ℂ X) (fun y ↦ hmemB ((ContinuousLinearMap.id ℂ X) y))
  have hA_eq : A = A_b.toLinearMap.toPMap ⊤ :=
    LinearPMap.ext hAdom fun x hx _ ↦ by
      change A ⟨x, hx⟩ = A_b x
      dsimp only [A_b]; rw [closedCompCLM_apply]; exact congrArg A (Subtype.ext rfl)
  have hB_eq : B = B_b.toLinearMap.toPMap ⊤ :=
    LinearPMap.ext hBdom fun x hx _ ↦ by
      change B ⟨x, hx⟩ = B_b x
      dsimp only [B_b]; rw [closedCompCLM_apply]; exact congrArg B (Subtype.ext rfl)
  have hnest (m : ℕ) : nestedCommutator A B m =
      (boundedNestedCommutator B_b A_b m).toLinearMap.toPMap ⊤ := by
    induction m with
    | zero => simpa using hB_eq
    | succ m ih =>
      rw [nestedCommutator_succ, ih, hA_eq, rawCommutatorStep_toPMap_top,
        ← boundedNestedCommutator_succ, closure_toPMap_top_eq]
  rw [hadamardSeriesWellPosed_iff]
  refine ⟨fun x ↦ ?_, fun _ ↦ hmemA _⟩
  refine ((ContinuousLinearMap.apply ℂ X (x : X)).summable
    (summable_boundedNestedCommutator_series B_b A_b (s : ℂ))).congr fun m ↦ ?_
  rw [ContinuousLinearMap.apply_apply,
    (LinearPMap.dExt_iff.mp (hnest m)).2 (y := ⟨(x : X), Submodule.mem_top⟩) rfl,
    smul_apply]
  change ((s : ℂ) ^ m / (m.factorial : ℂ)) • boundedNestedCommutator B_b A_b m (x : X) = _
  rw [show ((s : ℂ) ^ m / (m.factorial : ℂ)) • boundedNestedCommutator B_b A_b m (x : X) =
      ((s ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • boundedNestedCommutator B_b A_b m (x : X) by
    push_cast; rfl, real_smul_comm_of_complex]
  rfl

/-- **Remark (`\label{CSbis}`, `C₀`-group case, `revision.tex:462-478`)**:
If `(semigroupOfPazy A hA)` extends to a `C₀`-group `U` (`U.toSemigroup = semigroupOfPazy A hA`)
and `τ` satisfies `IsADTSchedule τ θ χmax`, then asymptotic stability of `\eqref{CSbis}` implies
asymptotic stability of `\eqref{DEq-1}`. -/
theorem comparisonTheorem_group (A B : X →ₗ.[ℂ] X) {a φ K θ χmax : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    {U : StronglyContinuousGroup X} (hU : U.toSemigroup = semigroupOfPazy A hA)
    {τ : ℕ → ℝ} (hτ : IsADTSchedule τ θ χmax)
    (hcs : IsImpulsiveAsympStable (semigroupOfPazy A hA)
      (comparisonPlusJumpSeq A B hA hAB (hadamardSeriesWellPosed_of_group hA hAB hU) τ θ)
      (jumpPreservesDomain_comparisonPlusJumpSeq A B hA hAB
        (hadamardSeriesWellPosed_of_group hA hAB hU) τ θ)
      (periodicSchedule θ) (tendsto_periodicSchedule hτ.theta_pos)) :
    IsImpulsiveAsympStable (semigroupOfPazy A hA) (fun _ ↦ B.restrictScalars ℝ)
      (jumpPreservesDomain_const (jumpPreservesDomain_of_hasNestedCommutators hA hAB))
      τ hτ.tendsto_atTop := by
  have hwp := hadamardSeriesWellPosed_of_group hA hAB hU
  have hAdom : A.domain = ⊤ := group_domain_eq_top hA hU
  have hmemA (w : X) : w ∈ A.domain := by rw [hAdom]; exact Submodule.mem_top
  have hBdom : B.domain = ⊤ :=
    eq_top_iff.mpr fun x _ ↦
      nestedCommutator_zero A B ▸ hAB.domain_le 0 (hmemA x)
  have hmemB (w : X) : w ∈ B.domain := by rw [hBdom]; exact Submodule.mem_top
  let A_b : X →L[ℂ] X := closedCompCLM A hA.isClosed (ContinuousLinearMap.id ℂ X)
    (fun y ↦ hmemA ((ContinuousLinearMap.id ℂ X) y))
  let B_b : X →L[ℂ] X := closedCompCLM B ((hasNestedCommutators_iff A B).mp hAB).1
    (ContinuousLinearMap.id ℂ X) (fun y ↦ hmemB ((ContinuousLinearMap.id ℂ X) y))
  have hA_eq : A = A_b.toLinearMap.toPMap ⊤ :=
    LinearPMap.ext hAdom fun x hx _ ↦ by
      change A ⟨x, hx⟩ = A_b x
      dsimp only [A_b]; rw [closedCompCLM_apply]; exact congrArg A (Subtype.ext rfl)
  have hB_eq : B = B_b.toLinearMap.toPMap ⊤ :=
    LinearPMap.ext hBdom fun x hx _ ↦ by
      change B ⟨x, hx⟩ = B_b x
      dsimp only [B_b]; rw [closedCompCLM_apply]; exact congrArg B (Subtype.ext rfl)
  have hnest (m : ℕ) : nestedCommutator A B m =
      (boundedNestedCommutator B_b A_b m).toLinearMap.toPMap ⊤ := by
    induction m with
    | zero => simpa using hB_eq
    | succ m ih =>
      rw [nestedCommutator_succ, ih, hA_eq, rawCommutatorStep_toPMap_top,
        ← boundedNestedCommutator_succ, closure_toPMap_top_eq]
  have hU_gen : U.generator = ((A_b.restrictScalars ℝ : X →L[ℝ] X) : X →ₗ[ℝ] X).toPMap ⊤ := by
    rw [StronglyContinuousGroup.generator_def, hU, generator_semigroupOfPazy, hA_eq]
    exact LinearPMap.ext (by simp) fun x _ _ ↦ by
      rw [LinearPMap.restrictScalars_apply]; rfl
  have hU_eq : U = StronglyContinuousGroup.ofBounded (A_b.restrictScalars ℝ) :=
    StronglyContinuousGroup.eq_ofBounded_of_generator_eq (A_b.restrictScalars ℝ) hU_gen
  have hU_exp (t : ℝ) : U t = (NormedSpace.exp ((t : ℂ) • A_b)).restrictScalars ℝ := by
    rw [hU_eq, StronglyContinuousGroup.ofBounded_apply, restrictScalars_exp_eq]
  have hU_pos {t : ℝ} (ht : 0 ≤ t) : U t = (semigroupOfPazy A hA).realOperator t := by
    rw [← hU, U.toSemigroup_realOperator_of_nonneg ht]
  have hhad (s : ℝ) (v : A.domain) :
      B ⟨U s (v : X),
          nestedCommutator_zero A B ▸ hAB.domain_le 0 (hmemA _)⟩ =
        U s (hadamardSeriesOp A B hA hAB s (hwp s)
          ⟨(v : X), (hadamardSeriesOp_domain A B hA hAB s (hwp s)).symm ▸
            (mem_semigroupOfPazy_domain_iff A hA (v : X)).mpr v.2⟩) := by
    have h1 := congrArg (· (v : X)) (hadamard_exp_formula B_b A_b (s : ℂ))
    simp only [ContinuousLinearMap.comp_apply] at h1
    have hsum : (∑' m : ℕ, ((s : ℂ) ^ m / (m.factorial : ℂ)) •
        boundedNestedCommutator B_b A_b m) (v : X) =
        hadamardSeriesOp A B hA hAB s (hwp s)
          ⟨(v : X), (hadamardSeriesOp_domain A B hA hAB s (hwp s)).symm ▸
            (mem_semigroupOfPazy_domain_iff A hA (v : X)).mpr v.2⟩ := by
      have hsm := summable_boundedNestedCommutator_series B_b A_b (s : ℂ)
      change (ContinuousLinearMap.apply ℂ X (v : X))
        (∑' m : ℕ, ((s : ℂ) ^ m / (m.factorial : ℂ)) •
          boundedNestedCommutator B_b A_b m) = _
      rw [(ContinuousLinearMap.apply ℂ X (v : X)).map_tsum hsm, hadamardSeriesOp_apply]
      refine tsum_congr fun m ↦ ?_
      rw [ContinuousLinearMap.apply_apply,
        (LinearPMap.dExt_iff.mp (hnest m)).2 (y := ⟨(v : X), Submodule.mem_top⟩) rfl,
        smul_apply]
      change ((s : ℂ) ^ m / (m.factorial : ℂ)) • boundedNestedCommutator B_b A_b m (v : X) = _
      rw [show ((s : ℂ) ^ m / (m.factorial : ℂ)) • boundedNestedCommutator B_b A_b m (v : X) =
          ((s ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • boundedNestedCommutator B_b A_b m (v : X) by
        push_cast; rfl, real_smul_comm_of_complex]
      rfl
    have hL : B ⟨U s (v : X), nestedCommutator_zero A B ▸ hAB.domain_le 0 (hmemA _)⟩ =
        B_b (NormedSpace.exp ((s : ℂ) • A_b) (v : X)) := by
      have hU_s : U s (v : X) = NormedSpace.exp ((s : ℂ) • A_b) (v : X) := by
        rw [hU_exp s]; rfl
      exact (LinearPMap.dExt_iff.mp hB_eq).2 (x := ⟨_, _⟩) (y := ⟨_, Submodule.mem_top⟩) hU_s
    have hU_exp_eq : ∀ w : X, NormedSpace.exp ((s : ℂ) • A_b) w = U s w := fun w ↦ by
      rw [hU_exp s]; rfl
    rw [hL, h1, hU_exp_eq]
    exact congrArg (U s) hsum
  obtain ⟨ω, M₀, hgb⟩ := U.existsGrowthBound
  let Tmax : ℝ := max (θ + 2 * χmax) χmax
  have hTmax_nn : 0 ≤ Tmax := le_max_of_le_right hτ.chiMax_nonneg
  let M : ℝ := M₀ * Real.exp (max ω 0 * Tmax)
  have hM1 : 1 ≤ M := by
    have h1 := hgb.one_le
    have h2 : 1 ≤ Real.exp (max ω 0 * Tmax) :=
      Real.one_le_exp (mul_nonneg (le_max_right ω 0) hTmax_nn)
    nlinarith
  have hU_bd {t : ℝ} (ht : |t| ≤ Tmax) : ‖U t‖ ≤ M := by
    calc ‖U t‖ ≤ M₀ * Real.exp (ω * |t|) := hgb.bound t
      _ ≤ M₀ * Real.exp (max ω 0 * |t|) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ω 0) (abs_nonneg t)))
            (by linarith [hgb.one_le])
      _ ≤ M₀ * Real.exp (max ω 0 * Tmax) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ht (le_max_right ω 0))) (by linarith [hgb.one_le])
  let μ : ℝ := ‖U θ‖ * (‖B_b‖ * Real.exp (2 * ‖A_b‖ * χmax))
  refine comparison_stability_core A B hA hAB hwp hτ.strictMono hτ.tendsto_atTop hτ.theta_pos
    0 (comparisonPlusJumpSeq A B hA hAB hwp τ θ)
    (fun j ↦ by rw [zero_add]; exact comparisonPlusJumpSeq_def A B hA hAB hwp τ θ j)
    (jumpPreservesDomain_comparisonPlusJumpSeq A B hA hAB hwp τ θ)
    (fun t ↦ U t)
    (fun _ ↦ hmemA _)
    (fun v ↦ by
      rw [← hU_pos (hτ.step_pos 0).le, ← U.map_add_apply]
      congr 2; simp only [sub_zero, zero_add, chiSeq_def, Nat.cast_one, one_mul]; ring)
    (fun k v ↦ by
      rw [← hU_pos (hτ.step_pos (k + 1)).le, ← U.map_add_apply,
        ← hU_pos hτ.theta_pos.le, ← U.map_add_apply]
      congr 2; simp only [zero_add, chiSeq_def, Nat.cast_add, Nat.cast_ofNat]; ring)
    (fun _ _ ↦ hmemA _)
    (fun k v ↦ by
      have h := hhad (chiSeq τ θ (k + 1)) v
      rw [hadamardSeriesOp_apply] at h ⊢
      simpa only [zero_add] using h)
    M hM1
    (fun t ht ↦ by
      rw [← hU_pos ht.1]
      exact hU_bd (by rw [abs_of_nonneg ht.1]; exact ht.2.trans <|
        (hτ.step_le 0).trans (le_max_left _ _)))
    (fun k t ht ↦ by
      rw [← hU_pos (sub_nonneg.mpr ht.1.le)]
      exact hU_bd (by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        exact (sub_le_sub_right ht.2 _).trans ((hτ.step_le (k + 1)).trans (le_max_left _ _))))
    (fun k ↦ by
      rw [zero_add]
      exact hU_bd ((hτ.abs_chiSeq_le (k + 1)).trans (le_max_right _ _)))
    μ (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
    (fun x₀ ↦ by
      simp only [sub_zero]
      rw [hadamardSeriesOp_apply]
      have hsm := summable_boundedNestedCommutator_series B_b A_b (chiSeq τ θ 1 : ℂ)
      have hts : (∑' m : ℕ, ((0 + chiSeq τ θ 1) ^ m / (m.factorial : ℝ)) •
            nestedCommutator A B m ⟨U θ (x₀ : X), hAB.domain_le m (hmemA _)⟩) =
          (∑' m : ℕ, ((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) •
            boundedNestedCommutator B_b A_b m) (U θ (x₀ : X)) := by
        change _ = (ContinuousLinearMap.apply ℂ X (U θ (x₀ : X)))
          (∑' m : ℕ, ((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) •
            boundedNestedCommutator B_b A_b m)
        rw [(ContinuousLinearMap.apply ℂ X (U θ (x₀ : X))).map_tsum hsm]
        refine tsum_congr fun m ↦ ?_
        rw [ContinuousLinearMap.apply_apply,
          (LinearPMap.dExt_iff.mp (hnest m)).2 (y := ⟨U θ (x₀ : X), Submodule.mem_top⟩) rfl,
          smul_apply]
        change ((0 + chiSeq τ θ 1) ^ m / (m.factorial : ℝ)) •
            ((boundedNestedCommutator B_b A_b m).toLinearMap.toPMap ⊤
              ⟨U θ (x₀ : X), Submodule.mem_top⟩) =
          ((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) •
            boundedNestedCommutator B_b A_b m (U θ (x₀ : X))
        rw [zero_add, show ((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) =
            ((chiSeq τ θ 1 ^ m / (m.factorial : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          real_smul_comm_of_complex]
        rfl
      rw [hts]
      have hle_op : ‖∑' m : ℕ, ((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) •
            boundedNestedCommutator B_b A_b m‖ ≤ ‖B_b‖ * Real.exp (2 * ‖A_b‖ * χmax) := by
        have hχmax := hτ.chiMax_nonneg
        have hbound_m (m : ℕ) : ‖((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) •
              boundedNestedCommutator B_b A_b m‖ ≤
            ‖B_b‖ * ((2 * ‖A_b‖ * χmax) ^ m / (m.factorial : ℝ)) := by
          rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
            Real.norm_eq_abs]
          have h1 := norm_boundedNestedCommutator_le B_b A_b m
          have h2 : |chiSeq τ θ 1| ^ m ≤ χmax ^ m :=
            pow_le_pow_left₀ (abs_nonneg _) (hτ.abs_chiSeq_le 1) m
          calc (|chiSeq τ θ 1| ^ m / (m.factorial : ℝ)) * ‖boundedNestedCommutator B_b A_b m‖
              ≤ (χmax ^ m / (m.factorial : ℝ)) * ((2 * ‖A_b‖) ^ m * ‖B_b‖) :=
                  mul_le_mul (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)) h1
                    (norm_nonneg _) (by positivity)
            _ = ‖B_b‖ * ((2 * ‖A_b‖ * χmax) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring
        have hsn : Summable fun m : ℕ ↦ ‖((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) •
            boundedNestedCommutator B_b A_b m‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_m
            ((Real.summable_pow_div_factorial (2 * ‖A_b‖ * χmax)).mul_left ‖B_b‖)
        refine (norm_tsum_le_tsum_norm hsn).trans ?_
        refine (hsn.tsum_le_tsum hbound_m
          ((Real.summable_pow_div_factorial (2 * ‖A_b‖ * χmax)).mul_left ‖B_b‖)).trans_eq ?_
        rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq, Real.exp_eq_exp_ℝ]
      calc ‖(∑' m : ℕ, ((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) •
              boundedNestedCommutator B_b A_b m) (U θ (x₀ : X))‖
          ≤ ‖∑' m : ℕ, ((chiSeq τ θ 1 : ℂ) ^ m / (m.factorial : ℂ)) •
              boundedNestedCommutator B_b A_b m‖ * ‖U θ (x₀ : X)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B_b‖ * Real.exp (2 * ‖A_b‖ * χmax)) * (‖U θ‖ * ‖(x₀ : X)‖) :=
              mul_le_mul hle_op ((U θ).le_opNorm (x₀ : X)) (norm_nonneg _) (by positivity)
        _ = μ * ‖(x₀ : X)‖ := by dsimp only [μ]; ring)
    hcs

end RemarkCSbis

end Papers.arxiv_2308_05615
end
