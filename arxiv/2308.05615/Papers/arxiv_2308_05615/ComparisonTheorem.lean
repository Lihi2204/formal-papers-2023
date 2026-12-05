module

public import Papers.arxiv_2308_05615.ComparisonJump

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
# Comparison Theorem for Infinite-Dimensional Linear Impulsive Systems

Formalizes the main comparison theorem of Section 4 (`revision.tex:367-458`) of
Bivziuk–Dashkovskiy–Slynko (`arXiv:2308.05615`) under standard Lean axioms:
- Unified inductive comparison reduction (`comparison_stability_core`, deriving `\eqref{MR}`
  and reducing Lyapunov stability and attractivity of `\eqref{DEq-1}` to a constant dwell-time
  comparison system).
- **Theorem 1** (`comparisonTheorem`): reduces asymptotic stability of
  `\eqref{DEq-1}` under `IsADTSchedule` and `\eqref{convergence}` to the constant dwell-time
  comparison system `\eqref{CS}`.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter Topology TauCeti.Semigroups

/-! ### Section 3: Unified Comparison Core & Theorem 1 -/

section MainTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Unified comparison reduction (`\eqref{MR}`, `revision.tex:390-458`): under a family `op`
parameterized by shifts `δ₁ + χ_k` intertwining `B` and the Hadamard series operator,
asymptotic stability of the constant-period comparison system `(semigroupOfPazy A hA, J_CS)`
implies asymptotic stability of `\eqref{DEq-1}` along `τ`. -/
lemma comparison_stability_core
    (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B) (hwp : ∀ s : ℝ, HadamardSeriesWellPosed A B hAB s)
    {τ : ℕ → ℝ} (hτ : StrictMono τ) (hτ_top : Tendsto τ atTop atTop)
    {θ : ℝ} (hθ : 0 < θ) (δ₁ : ℝ)
    (J_CS : ℕ → X →ₗ.[ℝ] X)
    (hJ_CS_eq : ∀ j : ℕ, J_CS j = hadamardSeriesOp A B hA hAB (δ₁ + chiSeq τ θ (j + 2)) (hwp _))
    (hJ_CS : JumpPreservesDomain (semigroupOfPazy A hA) J_CS)
    (op : ℝ → X →L[ℝ] X)
    (hop_init_mem : ∀ v : A.domain, op (θ - δ₁) (v : X) ∈ A.domain)
    (hop_init_eq : ∀ v : A.domain,
      (semigroupOfPazy A hA).realOperator (τ 1 - τ 0) (v : X) =
        op (δ₁ + chiSeq τ θ 1) (op (θ - δ₁) (v : X)))
    (hop_step_eq : ∀ (k : ℕ) (v : X),
      (semigroupOfPazy A hA).realOperator (τ (k + 2) - τ (k + 1))
          (op (δ₁ + chiSeq τ θ (k + 1)) v) =
        op (δ₁ + chiSeq τ θ (k + 2)) ((semigroupOfPazy A hA).realOperator θ v))
    (hop_mem : ∀ (k : ℕ) (v : A.domain), op (δ₁ + chiSeq τ θ (k + 1)) (v : X) ∈ A.domain)
    (hop_had : ∀ (k : ℕ) (v : A.domain),
      B ⟨op (δ₁ + chiSeq τ θ (k + 1)) (v : X),
          nestedCommutator_zero A B ▸ hAB.domain_le 0 (hop_mem k v)⟩ =
        op (δ₁ + chiSeq τ θ (k + 1)) (hadamardSeriesOp A B hA hAB (δ₁ + chiSeq τ θ (k + 1))
          (hwp _) ⟨(v : X), (hadamardSeriesOp_domain A B hA hAB _ (hwp _)).symm ▸
            (mem_semigroupOfPazy_domain_iff A hA (v : X)).mpr v.2⟩))
    (M : ℝ) (hM1 : 1 ≤ M)
    (hM_sem : ∀ t : ℝ, t ∈ Set.Icc 0 (τ 1 - τ 0) → ‖(semigroupOfPazy A hA).realOperator t‖ ≤ M)
    (hM_step : ∀ k : ℕ, ∀ t ∈ Set.Ioc (τ (k + 1)) (τ (k + 2)),
      ‖(semigroupOfPazy A hA).realOperator (t - τ (k + 1))‖ ≤ M)
    (hM_op : ∀ k : ℕ, ‖op (δ₁ + chiSeq τ θ (k + 1))‖ ≤ M)
    (μ : ℝ) (hμ0 : 0 ≤ μ)
    (hz₀_bd : ∀ x₀ : A.domain,
      ‖hadamardSeriesOp A B hA hAB (δ₁ + chiSeq τ θ 1) (hwp _)
        ⟨op (θ - δ₁) (x₀ : X), (hadamardSeriesOp_domain A B hA hAB _ (hwp _)).symm ▸
          (mem_semigroupOfPazy_domain_iff A hA _).mpr (hop_init_mem x₀)⟩‖ ≤
        μ * ‖(x₀ : X)‖)
    (hcs : IsImpulsiveAsympStable (semigroupOfPazy A hA) J_CS hJ_CS (periodicSchedule θ)
      (tendsto_periodicSchedule hθ)) :
    IsImpulsiveAsympStable (semigroupOfPazy A hA) (fun _ ↦ B.restrictScalars ℝ)
      (jumpPreservesDomain_const (jumpPreservesDomain_of_hasNestedCommutators hA hAB))
      τ hτ_top := by
  have hcs' := (isImpulsiveAsympStable_iff (semigroupOfPazy A hA) J_CS hJ_CS
    (periodicSchedule θ) (tendsto_periodicSchedule hθ)).mp hcs
  have hcs_lyap := (isImpulsiveLyapStable_iff (semigroupOfPazy A hA) J_CS hJ_CS
    (periodicSchedule θ) (tendsto_periodicSchedule hθ)).mp hcs'.1
  have hcs_att := (isImpulsiveAttractive_iff (semigroupOfPazy A hA) J_CS hJ_CS
    (periodicSchedule θ) (tendsto_periodicSchedule hθ)).mp hcs'.2
  let S := semigroupOfPazy A hA
  let hB_dom := jumpPreservesDomain_of_hasNestedCommutators hA hAB
  let τp := periodicSchedule θ
  have hτp_mono : StrictMono τp := strictMono_periodicSchedule hθ
  have hτp_top : Tendsto τp atTop atTop := tendsto_periodicSchedule hθ
  let mkZ₀ : S.domain → S.domain := fun x₀ ↦
    let x₀A : A.domain := ⟨(x₀ : X), (mem_semigroupOfPazy_domain_iff A hA (x₀ : X)).mp x₀.2⟩
    let hw_dom : op (θ - δ₁) (x₀ : X) ∈
        (hadamardSeriesOp A B hA hAB (δ₁ + chiSeq τ θ 1) (hwp _)).domain := by
      rw [hadamardSeriesOp_domain]
      exact (mem_semigroupOfPazy_domain_iff A hA _).mpr (hop_init_mem x₀A)
    let w : (hadamardSeriesOp A B hA hAB (δ₁ + chiSeq τ θ 1) (hwp _)).domain :=
      ⟨op (θ - δ₁) (x₀ : X), hw_dom⟩
    have hw_S : (w : X) ∈ S.domain := by
      rw [← hadamardSeriesOp_domain A B hA hAB (δ₁ + chiSeq τ θ 1) (hwp _)]; exact w.2
    ⟨hadamardSeriesOp A B hA hAB (δ₁ + chiSeq τ θ 1) (hwp _) w,
      (hadamardSeriesOp_maps_domain A B hA hAB _ (hwp _) hw_S).2⟩
  have hB_eq_op (k : ℕ) (u : X) (hu_dom : u ∈ S.domain) (w : A.domain)
      (hu : u = op (δ₁ + chiSeq τ θ (k + 1)) (w : X)) :
      (B.restrictScalars ℝ) ⟨u, (hB_dom u hu_dom).1⟩ =
        op (δ₁ + chiSeq τ θ (k + 1))
          (hadamardSeriesOp A B hA hAB (δ₁ + chiSeq τ θ (k + 1)) (hwp _)
            ⟨(w : X), by
              rw [hadamardSeriesOp_domain]
              exact (mem_semigroupOfPazy_domain_iff A hA (w : X)).mpr w.2⟩) := by
    rw [LinearPMap.restrictScalars_apply]
    have hsub : (⟨u, (LinearPMap.mem_restrictScalars_domain ℝ B).mp
        (hB_dom u hu_dom).1⟩ : B.domain) =
        ⟨op (δ₁ + chiSeq τ θ (k + 1)) (w : X),
          nestedCommutator_zero A B ▸ hAB.domain_le 0 (hop_mem k w)⟩ := Subtype.ext hu
    rw [hsub]
    exact hop_had k w
  have hMR (x₀ : S.domain) (k : ℕ) :
      (tvImpulsivePostJump S (fun _ ↦ B.restrictScalars ℝ)
        (jumpPreservesDomain_const hB_dom) τ x₀ (k + 1) : X) =
        op (δ₁ + chiSeq τ θ (k + 1))
          (tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X) := by
    induction k with
    | zero =>
      rw [tvImpulsivePostJump_succ, tvImpulsivePostJump_zero, tvImpulsivePostJump_zero]
      let x₀A : A.domain := ⟨(x₀ : X), (mem_semigroupOfPazy_domain_iff A hA (x₀ : X)).mp x₀.2⟩
      let wA : A.domain := ⟨op (θ - δ₁) (x₀ : X), hop_init_mem x₀A⟩
      dsimp only [mkZ₀]
      simpa only [zero_add] using hB_eq_op 0 _ (S.realOperator_mem_domain x₀.2) wA
        (by simpa only [zero_add] using hop_init_eq x₀A)
    | succ k ih =>
      conv_lhs => rw [tvImpulsivePostJump_succ]
      conv_rhs => rw [tvImpulsivePostJump_succ]
      rw [periodicSchedule_step]
      let xk1 := tvImpulsivePostJump S (fun _ ↦ B.restrictScalars ℝ)
        (jumpPreservesDomain_const hB_dom) τ x₀ (k + 1)
      let zk := tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k
      have hθ_mem : S.realOperator θ (zk : X) ∈ A.domain :=
        (mem_semigroupOfPazy_domain_iff A hA _).mp (S.realOperator_mem_domain zk.2)
      let wA : A.domain := ⟨S.realOperator θ (zk : X), hθ_mem⟩
      have hu : S.realOperator (τ (k + 2) - τ (k + 1)) (xk1 : X) =
          op (δ₁ + chiSeq τ θ (k + 2)) (wA : X) := by
        calc S.realOperator (τ (k + 2) - τ (k + 1)) (xk1 : X)
            = S.realOperator (τ (k + 2) - τ (k + 1))
                (op (δ₁ + chiSeq τ θ (k + 1)) (zk : X)) := congrArg _ ih
          _ = op (δ₁ + chiSeq τ θ (k + 2)) (S.realOperator θ (zk : X)) := hop_step_eq k (zk : X)
      refine (hB_eq_op (k + 1) _ (S.realOperator_mem_domain xk1.2) wA hu).trans ?_
      exact congrArg (op (δ₁ + chiSeq τ θ (k + 2)))
        ((LinearPMap.dExt_iff.mp (hJ_CS_eq k).symm).2 rfl)
  have hbound_tail (x₀ : S.domain) {k : ℕ} {t : ℝ}
      (hlt : τ (k + 1) < t) (hle : t ≤ τ (k + 2)) :
      ‖tvImpulsiveSol S (fun _ ↦ B.restrictScalars ℝ) (jumpPreservesDomain_const hB_dom)
        τ hτ_top x₀ t‖ ≤
        M ^ 2 * ‖(tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X)‖ := by
    rw [tvImpulsiveSol_apply_Ioc S (fun _ ↦ B.restrictScalars ℝ)
        (jumpPreservesDomain_const hB_dom) hτ hτ_top x₀ hlt hle, hMR x₀ k]
    calc ‖S.realOperator (t - τ (k + 1))
            (op (δ₁ + chiSeq τ θ (k + 1)) (tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X))‖
        ≤ ‖S.realOperator (t - τ (k + 1))‖ *
            ‖op (δ₁ + chiSeq τ θ (k + 1)) (tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (‖op (δ₁ + chiSeq τ θ (k + 1))‖ *
            ‖(tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X)‖) :=
            mul_le_mul (hM_step k t ⟨hlt, hle⟩) (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _) (by linarith)
      _ ≤ M * (M * ‖(tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM_op k) (norm_nonneg _))
              (by linarith)
      _ = M ^ 2 * ‖(tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X)‖ := by ring
  rw [isImpulsiveAsympStable_iff, isImpulsiveLyapStable_iff, isImpulsiveAttractive_iff]
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨δ_z, hδ_z_pos, hδ_z⟩ := hcs_lyap (ε / (2 * M ^ 2)) (div_pos hε (by positivity))
    let δ : ℝ := min (ε / (2 * M)) (δ_z / (μ + 1))
    refine ⟨δ, lt_min (div_pos hε (by positivity)) (div_pos hδ_z_pos (by linarith)),
      fun x₀ hx₀ t ht ↦ ?_⟩
    rcases le_or_gt t (τ 1) with ht1 | ht1
    · rcases ht.eq_or_lt with rfl | ht0
      · rw [tvImpulsiveSol_apply_tau_zero]
        exact hx₀.trans_le <| (min_le_left _ _).trans <| by
          rw [div_le_iff₀ (by positivity : 0 < 2 * M)]; nlinarith
      · rw [tvImpulsiveSol_apply_Ioc S (fun _ ↦ B.restrictScalars ℝ)
            (jumpPreservesDomain_const hB_dom) hτ hτ_top x₀ ht0 ht1, tvImpulsivePostJump_zero]
        have hM_s := hM_sem (t - τ 0) ⟨sub_nonneg.mpr ht0.le, sub_le_sub_right ht1 (τ 0)⟩
        calc ‖S.realOperator (t - τ 0) (x₀ : X)‖
            ≤ ‖S.realOperator (t - τ 0)‖ * ‖(x₀ : X)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * ‖(x₀ : X)‖ := mul_le_mul_of_nonneg_right hM_s (norm_nonneg _)
          _ < M * (ε / (2 * M)) :=
              mul_lt_mul_of_pos_left (hx₀.trans_le (min_le_left _ _)) (by linarith)
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
    · let idx := impulseIdx hτ_top t
      have hidx_lt : τ idx < t := tau_impulseIdx_lt hτ_top ((hτ (Nat.zero_lt_one)).trans ht1)
      have hidx_le : t ≤ τ (idx + 1) := le_tau_impulseIdx_succ hτ_top t
      have hidx_pos : 1 ≤ idx := by
        by_contra! h0
        have h0' : idx = 0 := by omega
        rw [h0', zero_add] at hidx_le
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : idx ≠ 0)
      rw [hk] at hidx_lt hidx_le
      have hz₀_lt : ‖(mkZ₀ x₀ : X)‖ < δ_z := by
        let x₀A : A.domain := ⟨(x₀ : X), (mem_semigroupOfPazy_domain_iff A hA (x₀ : X)).mp x₀.2⟩
        have h1 := hz₀_bd x₀A
        have h2 : μ * ‖(x₀ : X)‖ ≤ μ * (δ_z / (μ + 1)) :=
          mul_le_mul_of_nonneg_left (hx₀.le.trans (min_le_right _ _)) hμ0
        have h3 : μ * (δ_z / (μ + 1)) < δ_z := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
        exact (h1.trans h2).trans_lt h3
      have hpost_le : ‖(tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X)‖ ≤
          ε / (2 * M ^ 2) :=
        norm_postJump_le_of_forall_lt S J_CS hJ_CS hτp_mono hτp_top (mkZ₀ x₀)
          (fun s hs ↦ (hδ_z (mkZ₀ x₀) hz₀_lt s (by simpa [τp] using hs)).le) k
      calc ‖tvImpulsiveSol S (fun _ ↦ B.restrictScalars ℝ) (jumpPreservesDomain_const hB_dom)
            τ hτ_top x₀ t‖
          ≤ M ^ 2 * ‖(tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X)‖ :=
            hbound_tail x₀ hidx_lt hidx_le
        _ ≤ M ^ 2 * (ε / (2 * M ^ 2)) := mul_le_mul_of_nonneg_left hpost_le (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  · intro x₀
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := norm_postJump_eventually_lt_of_attractive S J_CS hJ_CS hτp_mono hτp_top
      (mkZ₀ x₀) (hcs_att (mkZ₀ x₀)) (η := ε / M ^ 2) (div_pos hε (by positivity))
    refine ⟨τ (k₀ + 1) + 1, fun t ht ↦ ?_⟩
    have ht1 : τ 0 < t := lt_of_le_of_lt (hτ.monotone (Nat.zero_le (k₀ + 1))) (by linarith)
    let idx := impulseIdx hτ_top t
    have hidx_lt : τ idx < t := tau_impulseIdx_lt hτ_top ht1
    have hidx_le : t ≤ τ (idx + 1) := le_tau_impulseIdx_succ hτ_top t
    have hidx_ge : k₀ + 1 ≤ idx := by
      by_contra! hlt
      have hle' : idx + 1 ≤ k₀ + 1 := by omega
      have hτ_le := hτ.monotone hle'
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : idx ≠ 0)
    have hk_ge : k₀ ≤ k := by omega
    rw [hk] at hidx_lt hidx_le
    rw [dist_zero_right]
    calc ‖tvImpulsiveSol S (fun _ ↦ B.restrictScalars ℝ) (jumpPreservesDomain_const hB_dom)
          τ hτ_top x₀ t‖
        ≤ M ^ 2 * ‖(tvImpulsivePostJump S J_CS hJ_CS τp (mkZ₀ x₀) k : X)‖ :=
          hbound_tail x₀ hidx_lt hidx_le
      _ < M ^ 2 * (ε / M ^ 2) := mul_lt_mul_of_pos_left (hk₀ k hk_ge) (by positivity)
      _ = ε := by field_simp

lemma semigroupOfPazy_realOperator_add {A : X →ₗ.[ℂ] X} {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : X) :
    (semigroupOfPazy A hA).realOperator (s + t) v =
      (semigroupOfPazy A hA).realOperator s ((semigroupOfPazy A hA).realOperator t v) := by
  have h1 : (semigroupOfPazy A hA).realOperator (s + t) =
      ((semigroupOfPazy A hA).realOperator s).comp ((semigroupOfPazy A hA).realOperator t) := by
    rw [StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.realOperator_def,
      Real.toNNReal_add hs ht,
      (semigroupOfPazy A hA).map_add]
  exact congrFun (congrArg DFunLike.coe h1) v

/-- **Theorem 1 (Comparison Theorem, `revision.tex:379-388`)**:
Under `IsPazySectorial A a φ K`, `HasNestedCommutators A B`, `\eqref{ComIneq}`
(`HasNestedCommutatorBound A B hAB a φ K₁ η`), `IsADTSchedule τ θ χmax`, and
`\eqref{convergence}` (`comparisonConvergenceCond`), asymptotic stability of the constant
dwell-time comparison system `\eqref{CS}` implies asymptotic stability of `\eqref{DEq-1}`. -/
theorem comparisonTheorem (A B : X →ₗ.[ℂ] X) {a φ K K₁ η θ χmax : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) {τ : ℕ → ℝ}
    (hτ : IsADTSchedule τ θ χmax)
    (hconv : comparisonConvergenceCond A B hA hAB θ χmax (sub_pos.mpr hτ.chiMax_lt))
    (hcs : IsImpulsiveAsympStable (semigroupOfPazy A hA)
      (comparisonJumpSeq A B hA hAB (hadamardSeriesWellPosed_of_bound hA hB) τ θ χmax)
      (jumpPreservesDomain_comparisonJumpSeq A B hA hAB
        (hadamardSeriesWellPosed_of_bound hA hB) τ θ χmax)
      (periodicSchedule θ) (tendsto_periodicSchedule hτ.theta_pos)) :
    IsImpulsiveAsympStable (semigroupOfPazy A hA) (fun _ ↦ B.restrictScalars ℝ)
      (jumpPreservesDomain_const (jumpPreservesDomain_of_hasNestedCommutators hA hAB))
      τ hτ.tendsto_atTop := by
  have hwp := hadamardSeriesWellPosed_of_bound hA hB
  have hθχ : 0 < θ - χmax := sub_pos.mpr hτ.chiMax_lt
  have hT_bd : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Set.Icc 0 (θ + 2 * χmax),
      ‖(semigroupOfPazy A hA).realOperator t‖ ≤ M :=
    exists_norm_realOperator_le_on_Icc (semigroupOfPazy A hA)
      (add_nonneg hτ.theta_pos.le (mul_nonneg zero_le_two hτ.chiMax_nonneg))
  obtain ⟨M, hM1, hM⟩ := hT_bd
  have hsum_op := summable_comparisonMajorant_of_convergence A B hA hAB hτ.chiMax_nonneg hθχ hconv
  let μ : ℝ := ∑' m : ℕ, ((2 * χmax) ^ m / (m.factorial : ℝ)) *
    ‖nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ m‖
  have hχ_nn (k : ℕ) : 0 ≤ χmax + chiSeq τ θ k := by
    linarith [(abs_le.mp (hτ.abs_chiSeq_le k)).1]
  have hχ_le (k : ℕ) : χmax + chiSeq τ θ k ≤ 2 * χmax := by
    linarith [(abs_le.mp (hτ.abs_chiSeq_le k)).2]
  have hχ_Icc (k : ℕ) : χmax + chiSeq τ θ k ∈ Set.Icc 0 (θ + 2 * χmax) :=
    ⟨hχ_nn k, (hχ_le k).trans (by linarith [hτ.theta_pos])⟩
  refine comparison_stability_core A B hA hAB hwp hτ.strictMono hτ.tendsto_atTop hτ.theta_pos
    χmax (comparisonJumpSeq A B hA hAB hwp τ θ χmax)
    (comparisonJumpSeq_def A B hA hAB hwp τ θ χmax)
    (jumpPreservesDomain_comparisonJumpSeq A B hA hAB hwp τ θ χmax)
    (semigroupOfPazy A hA).realOperator
    (fun v ↦ semigroupOfPazy_apply_mem_domain A hA hθχ (v : X))
    (fun v ↦ by
      rw [← semigroupOfPazy_realOperator_add hA (hχ_nn 1) hθχ.le]
      congr 2
      simp only [chiSeq_def, Nat.cast_one, one_mul]
      ring)
    (fun k v ↦ by
      rw [← semigroupOfPazy_realOperator_add hA (hτ.step_pos (k + 1)).le (hχ_nn (k + 1)),
        ← semigroupOfPazy_realOperator_add hA (hχ_nn (k + 2)) hτ.theta_pos.le]
      congr 2
      simp only [chiSeq_def, Nat.cast_add, Nat.cast_ofNat]
      ring)
    (fun k v ↦ semigroupOfPazy_mem_domain_of_nonneg A hA (hχ_nn (k + 1)) v)
    (fun k v ↦ by
      rw [hadamard_sectorial_formula A B hA hAB hB (hχ_nn (k + 1)) v, hadamardSeriesOp_apply])
    M hM1
    (fun t ht ↦ hM t ⟨ht.1, ht.2.trans <| by
      have h1 := hτ.step_le 0
      linarith⟩)
    (fun k t ht ↦ hM (t - τ (k + 1)) ⟨sub_nonneg.mpr ht.1.le,
      (sub_le_sub_right ht.2 (τ (k + 1))).trans (hτ.step_le (k + 1))⟩)
    (fun k ↦ hM _ (hχ_Icc (k + 1)))
    μ (tsum_nonneg fun _ ↦ mul_nonneg
      (div_nonneg (pow_nonneg (mul_nonneg zero_le_two hτ.chiMax_nonneg) _) (Nat.cast_nonneg _))
      (norm_nonneg _))
    (fun x₀ ↦ by
      have hx₀_mem : (semigroupOfPazy A hA).realOperator (θ - χmax) (x₀ : X) ∈ A.domain :=
        semigroupOfPazy_apply_mem_domain A hA hθχ (x₀ : X)
      rw [hadamardSeriesOp_apply]
      have hχ0 := hτ.chiMax_nonneg
      have hterm (m : ℕ) :
          ‖((χmax + chiSeq τ θ 1) ^ m / (m.factorial : ℝ)) •
              nestedCommutator A B m
                ⟨(semigroupOfPazy A hA).realOperator (θ - χmax) (x₀ : X),
                  hAB.domain_le m hx₀_mem⟩‖ ≤
            (((2 * χmax) ^ m / (m.factorial : ℝ)) *
              ‖nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ m‖) * ‖(x₀ : X)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
          abs_of_nonneg (hχ_nn 1), ← nestedCommutatorSemigroupOp_apply A B hA hAB hθχ m (x₀ : X)]
        have hp : (χmax + chiSeq τ θ 1) ^ m ≤ (2 * χmax) ^ m :=
          pow_le_pow_left₀ (hχ_nn 1) (hχ_le 1) m
        calc ((χmax + chiSeq τ θ 1) ^ m / (m.factorial : ℝ)) *
                ‖nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ m (x₀ : X)‖
            ≤ ((2 * χmax) ^ m / (m.factorial : ℝ)) *
                (‖nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ m‖ * ‖(x₀ : X)‖) :=
                mul_le_mul (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _))
                  (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
          _ = (((2 * χmax) ^ m / (m.factorial : ℝ)) *
                ‖nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ m‖) * ‖(x₀ : X)‖ := by
                ring
      have hsum_norm : Summable fun m : ℕ ↦
          ‖((χmax + chiSeq τ θ 1) ^ m / (m.factorial : ℝ)) •
            nestedCommutator A B m
              ⟨(semigroupOfPazy A hA).realOperator (θ - χmax) (x₀ : X),
                hAB.domain_le m hx₀_mem⟩‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsum_op.mul_right ‖(x₀ : X)‖)
      refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
      refine (hsum_norm.tsum_le_tsum hterm (hsum_op.mul_right ‖(x₀ : X)‖)).trans_eq ?_
      rw [tsum_mul_right])
    hcs

end MainTheorem

end Papers.arxiv_2308_05615
end
