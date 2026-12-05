module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Cosmin G. Petra, "Local
   convergence of a sequential quadratic programming method for a class of nonsmooth nonconvex
   objectives", arXiv:2310.19286, https://arxiv.org/abs/2310.19286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19286.LineSearch

/-!
# Global Convergence Analysis for Nonsmooth Upper-`C²` SQP (`arXiv:2310.19286`)

Formalizes the global convergence theorems of Section 3 (`Algorithm2.tex`):
- Multiplier and penalty boundedness (`exists_multSupNorm_bound_of_hasMFCQ`,
  `exists_theta_bound_of_paperPenaltyUpdate`, `theta_stabilizes_of_hysteresisPenaltyUpdate`);
- Positive step-size lower bound and uniform merit decrease (`merit_decrease_of_theta_bddAbove`,
  `merit_decrease`, `merit_decrease_of_hysteresisPenaltyUpdate`);
- Step convergence `d_k → 0` (`tendsto_d_zero_of_theta_bddAbove_nondecreasing`) and global
  subsequential convergence to nonsmooth KKT points (`simp_KKT`,
  `simp_KKT_of_hysteresisPenaltyUpdate`, `exists_clusterPt_SQPIteration`).
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

section Helpers

private lemma exists_strictMono_tendsto_atTop_of_not_bddAbove (f : ℕ → ℝ)
    (hf : ¬ BddAbove (Set.range f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop atTop := by
  have hstep : ∀ (N : ℕ) (B : ℝ), ∃ k ≥ N, B ≤ f k := by
    intro N B
    let S : Finset ℝ := (Finset.range N).image f
    let M : ℝ := if h : S.Nonempty then max B (S.max' h + 1) else B
    have hnot : ¬ (∀ k, f k ≤ M) := fun hall ↦ hf ⟨M, by rintro _ ⟨k, rfl⟩; exact hall k⟩
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    have hBM : B ≤ M := by
      dsimp [M]; split_ifs
      · exact le_max_left B _
      · exact le_rfl
    refine ⟨k, ?_, (hBM.trans_lt hk).le⟩
    by_contra hlt
    have hmem : f k ∈ S := Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_of_not_ge hlt), rfl⟩
    have hS_ne : S.Nonempty := ⟨f k, hmem⟩
    have hle_max : f k ≤ S.max' hS_ne := Finset.le_max' S _ hmem
    have hle_M : f k ≤ M := by
      dsimp [M]; simp only [hS_ne, ↓reduceDIte]
      exact le_trans (by linarith) (le_max_right B _)
    linarith
  choose step hstep_ge hstep_val using hstep
  let φ : ℕ → ℕ := Nat.rec (step 0 1) (fun n prev ↦ step (prev + 1) ((n : ℝ) + 2))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.succ_le_iff.1 (hstep_ge (φ n + 1) ((n : ℝ) + 2))
  have hφ_val : ∀ n : ℕ, (n : ℝ) + 1 ≤ f (φ n) := by
    intro n
    cases n with
    | zero => simpa [φ] using hstep_val 0 1
    | succ m =>
      have h := hstep_val (φ m + 1) ((m : ℝ) + 2)
      dsimp [φ]; push_cast; linarith
  refine ⟨φ, hφ_strict, tendsto_atTop_atTop.2 fun b ↦ ⟨Nat.ceil b, fun n hn ↦ ?_⟩⟩
  have h1 : b ≤ (n : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.2 hn)
  have h2 : (n : ℝ) + 1 ≤ (f ∘ φ) n := hφ_val n
  linarith

lemma mapClusterPt_of_tendsto_strictMono {X : Type*} [TopologicalSpace X]
    {x : ℕ → X} {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (x ∘ φ) atTop (𝓝 xBar)) : MapClusterPt xBar atTop x := by
  rw [MapClusterPt, clusterPt_iff_nonempty]
  intro U hU V hV
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx hU)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hV
  let n : ℕ := max N₁ N₂
  exact ⟨x (φ n), hN₁ n (le_max_left N₁ N₂), hN₂ (φ n) ((le_max_right N₁ N₂).trans (hφ.id_le n))⟩

private lemma tendsto_finset_sum' {α β ι : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) (f : ι → α → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sup_nnreal' {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ≥0) (g : ι → ℝ≥0) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ s.sup (fun i ↦ f i a)) l (𝓝 (s.sup g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### 1. Multiplier & Penalty Boundedness (`lem:bounded-lp`) -/

section GlobalLemmas

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma multSupNorm_le_iff {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} {c : ℝ}
    (hc : 0 ≤ c) :
    multSupNorm lamEq lamIneq ≤ c ↔ (∀ i, |lamEq i| ≤ c) ∧ (∀ j, |lamIneq j| ≤ c) := by
  rw [multSupNorm_def, max_le_iff]
  let cnn : ℝ≥0 := ⟨c, hc⟩
  have hcnn : (cnn : ℝ) = c := NNReal.coe_mk c hc
  have h1 : ((Finset.univ.sup (fun i ↦ ‖lamEq i‖₊) : ℝ≥0) : ℝ) ≤ c ↔ ∀ i, |lamEq i| ≤ c := by
    constructor
    · intro h i
      calc |lamEq i| = ((‖lamEq i‖₊ : ℝ≥0) : ℝ) := by simp [Real.norm_eq_abs]
        _ ≤ ((Finset.univ.sup (fun k ↦ ‖lamEq k‖₊) : ℝ≥0) : ℝ) := by
            exact_mod_cast Finset.le_sup (f := fun k ↦ ‖lamEq k‖₊) (Finset.mem_univ i)
        _ ≤ c := h
    · intro h
      have hsup : Finset.univ.sup (fun i ↦ ‖lamEq i‖₊) ≤ cnn :=
        Finset.sup_le fun i _ ↦ (NNReal.coe_le_coe (r₁ := ‖lamEq i‖₊) (r₂ := cnn)).1 (by
          rw [hcnn]; simpa [Real.norm_eq_abs] using h i)
      exact (NNReal.coe_le_coe.2 hsup).trans_eq hcnn
  have h2 : ((Finset.univ.sup (fun j ↦ ‖lamIneq j‖₊) : ℝ≥0) : ℝ) ≤ c ↔
      ∀ j, |lamIneq j| ≤ c := by
    constructor
    · intro h j
      calc |lamIneq j| = ((‖lamIneq j‖₊ : ℝ≥0) : ℝ) := by simp [Real.norm_eq_abs]
        _ ≤ ((Finset.univ.sup (fun k ↦ ‖lamIneq k‖₊) : ℝ≥0) : ℝ) := by
            exact_mod_cast Finset.le_sup (f := fun k ↦ ‖lamIneq k‖₊) (Finset.mem_univ j)
        _ ≤ c := h
    · intro h
      have hsup : Finset.univ.sup (fun j ↦ ‖lamIneq j‖₊) ≤ cnn :=
        Finset.sup_le fun j _ ↦ (NNReal.coe_le_coe (r₁ := ‖lamIneq j‖₊) (r₂ := cnn)).1 (by
          rw [hcnn]; simpa [Real.norm_eq_abs] using h j)
      exact (NNReal.coe_le_coe.2 hsup).trans_eq hcnn
  exact and_congr h1 h2

private lemma tendsto_multSupNorm {α : Type*} {l : Filter α} {u : α → ιEq → ℝ}
    {v : α → ιIneq → ℝ} {uBar : ιEq → ℝ} {vBar : ιIneq → ℝ} (hu : Tendsto u l (𝓝 uBar))
    (hv : Tendsto v l (𝓝 vBar)) :
    Tendsto (fun a ↦ multSupNorm (u a) (v a)) l (𝓝 (multSupNorm uBar vBar)) := by
  have h1 : Tendsto (fun a ↦ ((Finset.univ.sup (fun i ↦ ‖u a i‖₊) : ℝ≥0) : ℝ)) l
      (𝓝 ((Finset.univ.sup (fun i ↦ ‖uBar i‖₊) : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp <|
      tendsto_finset_sup_nnreal' Finset.univ (fun i a ↦ ‖u a i‖₊) (fun i ↦ ‖uBar i‖₊)
        fun i _ ↦ ((continuous_apply i).tendsto uBar |>.comp hu).nnNorm
  have h2 : Tendsto (fun a ↦ ((Finset.univ.sup (fun j ↦ ‖v a j‖₊) : ℝ≥0) : ℝ)) l
      (𝓝 ((Finset.univ.sup (fun j ↦ ‖vBar j‖₊) : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp <|
      tendsto_finset_sup_nnreal' Finset.univ (fun j a ↦ ‖v a j‖₊) (fun j ↦ ‖vBar j‖₊)
        fun j _ ↦ ((continuous_apply j).tendsto vBar |>.comp hv).nnNorm
  exact h1.max h2

/-- Under MFCQ and accumulation-point feasibility (`∀ xBar, MapClusterPt xBar atTop S.x →
P.IsFeasible xBar`), the QP multiplier sequence `{‖λ^{k+1}‖_∞}` is uniformly bounded. -/
theorem exists_multSupNorm_bound_of_hasMFCQ {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar) :
    ∃ M_lam ≥ (0 : ℝ), ∀ k : ℕ, multSupNorm (S.lamEq k) (S.lamIneq k) ≤ M_lam := by
  by_contra! h_unbdd
  have hnot_bdd : ¬ BddAbove (Set.range (fun k ↦ multSupNorm (S.lamEq k) (S.lamIneq k))) := by
    rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := h_unbdd (max M 0) (le_max_right M 0)
    have hkM : multSupNorm (S.lamEq k) (S.lamIneq k) ≤ M := hM ⟨k, rfl⟩
    linarith [le_max_left M 0]
  obtain ⟨φ₀, hφ₀_strict, hφ₀_top⟩ :=
    exists_strictMono_tendsto_atTop_of_not_bddAbove _ hnot_bdd
  obtain ⟨xBar, hxBar_D, φ₁, hφ₁_strict, hx_lim⟩ :=
    hobj.isCompact_D.isSeqCompact (fun n ↦ hb.x_mem (φ₀ n))
  let ψ₁ : ℕ → ℕ := φ₀ ∘ φ₁
  have hψ₁_strict : StrictMono ψ₁ := hφ₀_strict.comp hφ₁_strict
  obtain ⟨yBar, _, φ₂, hφ₂_strict, hy_lim⟩ :=
    hobj.isCompact_D.isSeqCompact (fun n ↦ hb.x_add_d_mem (ψ₁ n))
  let ψ₂ : ℕ → ℕ := ψ₁ ∘ φ₂
  have hψ₂_strict : StrictMono ψ₂ := hψ₁_strict.comp hφ₂_strict
  let boxEq : Set (ιEq → ℝ) := Set.pi Set.univ fun _ ↦ Icc (-1 : ℝ) 1
  let boxIneq : Set (ιIneq → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
  have hboxEq_comp : IsCompact boxEq := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hboxIneq_comp : IsCompact boxIneq := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let M_seq : ℕ → ℝ := fun k ↦ multSupNorm (S.lamEq k) (S.lamIneq k)
  let μ_seq : ℕ → ιEq → ℝ := fun k i ↦ S.lamEq k i / M_seq k
  let ν_seq : ℕ → ιIneq → ℝ := fun k j ↦ S.lamIneq k j / M_seq k
  have hμ_mem : ∀ n, μ_seq (ψ₂ n) ∈ boxEq := fun n i _ ↦ by
    have hM_nn : 0 ≤ M_seq (ψ₂ n) := multSupNorm_nonneg _ _
    have habs := abs_lamEq_le_multSupNorm (S.lamEq (ψ₂ n)) (S.lamIneq (ψ₂ n)) i
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have : μ_seq (ψ₂ n) i = 0 := by dsimp [μ_seq]; rw [← hM0, div_zero]
      rw [this]; exact ⟨by norm_num, by norm_num⟩
    · exact abs_le.1 (by
        dsimp [μ_seq]; rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]; exact habs)
  have hν_mem : ∀ n, ν_seq (ψ₂ n) ∈ boxIneq := fun n j _ ↦ by
    have hM_nn : 0 ≤ M_seq (ψ₂ n) := multSupNorm_nonneg _ _
    have hlam_nn := ((lambda_sqp_prop (S.theta_pos (ψ₂ n)) (S.kkt (ψ₂ n))).2.1 j).1
    have habs := abs_lamIneq_le_multSupNorm (S.lamEq (ψ₂ n)) (S.lamIneq (ψ₂ n)) j
    rw [abs_of_nonneg hlam_nn] at habs
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have : ν_seq (ψ₂ n) j = 0 := by dsimp [ν_seq]; rw [← hM0, div_zero]
      rw [this]; exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg hlam_nn hMpos.le, (div_le_one hMpos).2 habs⟩
  obtain ⟨μBar, _, φ₃, hφ₃_strict, hμ_lim⟩ :=
    hboxEq_comp.isSeqCompact (fun n ↦ hμ_mem n)
  let ψ₃ : ℕ → ℕ := ψ₂ ∘ φ₃
  have hψ₃_strict : StrictMono ψ₃ := hψ₂_strict.comp hφ₃_strict
  obtain ⟨νBar, hνBar_mem, φ₄, hφ₄_strict, hν_lim⟩ :=
    hboxIneq_comp.isSeqCompact (fun n ↦ hν_mem (φ₃ n))
  let ψ : ℕ → ℕ := ψ₃ ∘ φ₄
  have hψ_strict : StrictMono ψ := hψ₃_strict.comp hφ₄_strict
  have hx_ψ : Tendsto (fun n ↦ S.x (ψ n)) atTop (𝓝 xBar) :=
    hx_lim.comp ((hφ₂_strict.comp (hφ₃_strict.comp hφ₄_strict)).tendsto_atTop)
  have hy_ψ : Tendsto (fun n ↦ S.x (ψ n) + S.d (ψ n)) atTop (𝓝 yBar) :=
    hy_lim.comp ((hφ₃_strict.comp hφ₄_strict).tendsto_atTop)
  have hd_ψ : Tendsto (fun n ↦ S.d (ψ n)) atTop (𝓝 (yBar - xBar)) := by
    have hsub := hy_ψ.sub hx_ψ
    simpa [add_sub_cancel_left] using hsub
  have hμ_ψ : Tendsto (fun n ↦ μ_seq (ψ n)) atTop (𝓝 μBar) :=
    hμ_lim.comp hφ₄_strict.tendsto_atTop
  have hν_ψ : Tendsto (fun n ↦ ν_seq (ψ n)) atTop (𝓝 νBar) := hν_lim
  have hM_ψ : Tendsto (fun n ↦ M_seq (ψ n)) atTop atTop :=
    hφ₀_top.comp ((hφ₁_strict.comp (hφ₂_strict.comp (hφ₃_strict.comp hφ₄_strict))).tendsto_atTop)
  have hclus : MapClusterPt xBar atTop S.x := mapClusterPt_of_tendsto_strictMono hψ_strict hx_ψ
  have hxBar_feas : P.IsFeasible xBar := hAccumFeas xBar hclus
  have hxBar_mfcq : P.HasMFCQ xBar := hMFCQ xBar hclus
  obtain ⟨K_g, _, hK_g⟩ := hobj.exists_subgradient_bound
  obtain ⟨R_D, hR_D⟩ := hobj.isCompact_D.isBounded.subset_closedBall (0 : E)
  have h_norm_D : ∀ x ∈ D, ‖x‖ ≤ R_D := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR_D hx
  have h_gBd_lim : Tendsto (fun n ↦ (M_seq (ψ n))⁻¹ • (S.g (ψ n) + S.B (ψ n) (S.d (ψ n))))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h_op : ∀ n, ‖(M_seq (ψ n))⁻¹ • (S.g (ψ n) + S.B (ψ n) (S.d (ψ n)))‖ ≤
        |M_seq (ψ n)|⁻¹ * (K_g + hb.M_B * (2 * R_D)) := fun n ↦ by
      have hg_bd := hK_g (S.x (ψ n)) (hb.x_mem (ψ n)) (S.g (ψ n)) (S.g_mem (ψ n))
      have hd_bd : ‖S.d (ψ n)‖ ≤ 2 * R_D := by
        calc ‖S.d (ψ n)‖ = ‖(S.x (ψ n) + S.d (ψ n)) - S.x (ψ n)‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖S.x (ψ n) + S.d (ψ n)‖ + ‖S.x (ψ n)‖ := norm_sub_le _ _
          _ ≤ R_D + R_D := add_le_add (h_norm_D _ (hb.x_add_d_mem (ψ n)))
              (h_norm_D _ (hb.x_mem (ψ n)))
          _ = 2 * R_D := by ring
      have hB_bd : ‖S.B (ψ n) (S.d (ψ n))‖ ≤ hb.M_B * (2 * R_D) := by
        calc ‖S.B (ψ n) (S.d (ψ n))‖ ≤ ‖S.B (ψ n)‖ * ‖S.d (ψ n)‖ := (S.B (ψ n)).le_opNorm _
          _ ≤ hb.M_B * (2 * R_D) := mul_le_mul (hb.B_bounded (ψ n)) hd_bd (norm_nonneg _)
              hb.M_B_nonneg
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hg_bd hB_bd))
        (inv_nonneg.2 (abs_nonneg _))
    have hlim_rhs : Tendsto (fun n ↦ |M_seq (ψ n)|⁻¹ * (K_g + hb.M_B * (2 * R_D)))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n ↦ |M_seq (ψ n)|⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop.comp hM_ψ)
      simpa using hinv.mul_const (K_g + hb.M_B * (2 * R_D))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) h_op hlim_rhs
  have h_stat_rhs : ∀ᶠ n in atTop,
      (M_seq (ψ n))⁻¹ • (S.g (ψ n) + S.B (ψ n) (S.d (ψ n))) =
        (∑ i : ιEq, μ_seq (ψ n) i • ∇ (P.eqCon i) (S.x (ψ n))) +
          (∑ j : ιIneq, ν_seq (ψ n) j • ∇ (P.ineqCon j) (S.x (ψ n))) := by
    filter_upwards [hM_ψ.eventually_gt_atTop 0] with n hMn
    have h0 : S.g (ψ n) + S.B (ψ n) (S.d (ψ n)) =
        (∑ i, S.lamEq (ψ n) i • ∇ (P.eqCon i) (S.x (ψ n))) +
          (∑ j, S.lamIneq (ψ n) j • ∇ (P.ineqCon j) (S.x (ψ n))) := by
      have hs := (S.kkt (ψ n)).1
      rw [sub_sub] at hs
      exact sub_eq_zero.1 hs
    rw [h0, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · dsimp [μ_seq]; rw [smul_smul, div_eq_inv_mul]
    · dsimp [ν_seq]; rw [smul_smul, div_eq_inv_mul]
  have hgrad_eq_cont : ∀ i : ιEq,
      Tendsto (fun n ↦ ∇ (P.eqCon i) (S.x (ψ n))) atTop (𝓝 (∇ (P.eqCon i) xBar)) := fun i ↦
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hc.eqCon_c1 i).continuous_fderiv (by norm_num))).continuousAt.tendsto.comp hx_ψ
  have hgrad_ineq_cont : ∀ j : ιIneq,
      Tendsto (fun n ↦ ∇ (P.ineqCon j) (S.x (ψ n))) atTop (𝓝 (∇ (P.ineqCon j) xBar)) := fun j ↦
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hc.ineqCon_c1 j).continuous_fderiv (by norm_num))).continuousAt.tendsto.comp hx_ψ
  have h_stat_lim :
      (∑ i : ιEq, μBar i • ∇ (P.eqCon i) xBar) +
        (∑ j : ιIneq, νBar j • ∇ (P.ineqCon j) xBar) = 0 := by
    have hlim_rhs : Tendsto (fun n ↦
        (∑ i : ιEq, μ_seq (ψ n) i • ∇ (P.eqCon i) (S.x (ψ n))) +
          (∑ j : ιIneq, ν_seq (ψ n) j • ∇ (P.ineqCon j) (S.x (ψ n))))
        atTop (𝓝 ((∑ i : ιEq, μBar i • ∇ (P.eqCon i) xBar) +
          (∑ j : ιIneq, νBar j • ∇ (P.ineqCon j) xBar))) := by
      refine Tendsto.add ?_ ?_
      · exact tendsto_finset_sum' Finset.univ
          (fun i n ↦ μ_seq (ψ n) i • ∇ (P.eqCon i) (S.x (ψ n)))
          (fun i ↦ μBar i • ∇ (P.eqCon i) xBar) fun i _ ↦
          ((continuous_apply i).tendsto μBar |>.comp hμ_ψ).smul (hgrad_eq_cont i)
      · exact tendsto_finset_sum' Finset.univ
          (fun j n ↦ ν_seq (ψ n) j • ∇ (P.ineqCon j) (S.x (ψ n)))
          (fun j ↦ νBar j • ∇ (P.ineqCon j) xBar) fun j _ ↦
          ((continuous_apply j).tendsto νBar |>.comp hν_ψ).smul (hgrad_ineq_cont j)
    exact tendsto_nhds_unique (hlim_rhs.congr' (h_stat_rhs.mono fun _ h ↦ h.symm)) h_gBd_lim
  have hslack_lim : (∀ i : ιEq, Tendsto (fun n ↦ S.v (ψ n) i) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ S.w (ψ n) i) atTop (𝓝 0)) ∧
      (∀ j : ιIneq, Tendsto (fun n ↦ S.t (ψ n) j) atTop (𝓝 0)) := by
    have hv_sum : Tendsto (fun n ↦ (∑ i, (S.v (ψ n) i + S.w (ψ n) i)) + ∑ j, S.t (ψ n) j)
        atTop (𝓝 0) := by
      have hmin_le : ∀ n, (∑ i, (S.v (ψ n) i + S.w (ψ n) i)) + ∑ j, S.t (ψ n) j ≤
          constraintViolation P (S.x (ψ n)) -
            ⟪S.g (ψ n), S.d (ψ n)⟫_ℝ / S.theta (ψ n) := fun n ↦ by
        let v' : ιEq → ℝ := fun i ↦ max 0 (P.eqCon i (S.x (ψ n)))
        let w' : ιEq → ℝ := fun i ↦ max 0 (-P.eqCon i (S.x (ψ n)))
        let t' : ιIneq → ℝ := fun j ↦ max 0 (-P.ineqCon j (S.x (ψ n)))
        have hmin := isMin_relaxedQP_of_isRelaxedQPKKT (hb.B_symm (ψ n))
          (fun u ↦ (mul_nonneg hb.b_pos.le (sq_nonneg ‖u‖)).trans (hb.B_coercive (ψ n) u))
          (S.kkt (ψ n)) (d' := 0) (v' := v') (w' := w') (t' := t')
          (fun i ↦ by
            dsimp [v', w']
            rw [inner_zero_right, add_zero]
            rcases le_total 0 (P.eqCon i (S.x (ψ n))) with h | h
            · rw [max_eq_right h, max_eq_left (neg_nonpos.2 h), sub_zero]
            · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h), zero_sub, neg_neg])
          (fun j ↦ by
            dsimp [t']; rw [inner_zero_right, add_zero]; exact neg_le.1 (le_max_right 0 _))
          (fun _ ↦ le_max_left 0 _) (fun _ ↦ le_max_left 0 _) (fun _ ↦ le_max_left 0 _)
        have hvw' : ∀ i, v' i + w' i = |P.eqCon i (S.x (ψ n))| := fun i ↦ by
          dsimp [v', w']
          rcases le_total 0 (P.eqCon i (S.x (ψ n))) with h | h
          · rw [max_eq_right h, max_eq_left (neg_nonpos.2 h), abs_of_nonneg h, add_zero]
          · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h), abs_of_nonpos h, zero_add]
        have hv_eq : (∑ i, (v' i + w' i)) + ∑ j, t' j = constraintViolation P (S.x (ψ n)) := by
          simp only [hvw', t', constraintViolation_def]
        have h0_obj : relQuadApprox P.obj (S.x (ψ n)) (S.g (ψ n)) (S.B (ψ n)) 0 =
            P.obj (S.x (ψ n)) := by rw [relQuadApprox_def]; simp
        have hd_obj : relQuadApprox P.obj (S.x (ψ n)) (S.g (ψ n)) (S.B (ψ n)) (S.d (ψ n)) ≥
            P.obj (S.x (ψ n)) + ⟪S.g (ψ n), S.d (ψ n)⟫_ℝ := by
          rw [relQuadApprox_def]
          have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪S.d (ψ n), S.B (ψ n) (S.d (ψ n))⟫_ℝ :=
            mul_nonneg (by norm_num)
              ((mul_nonneg hb.b_pos.le (sq_nonneg _)).trans (hb.B_coercive (ψ n) (S.d (ψ n))))
          linarith
        have hθ_pos := S.theta_pos (ψ n)
        have hθ_eq1 : S.theta (ψ n) * ∑ i, (v' i + w' i) + S.theta (ψ n) * ∑ j, t' j =
            S.theta (ψ n) * constraintViolation P (S.x (ψ n)) := by
          rw [← mul_add, hv_eq]
        have hθ_eq2 : S.theta (ψ n) * ∑ i, (S.v (ψ n) i + S.w (ψ n) i) +
            S.theta (ψ n) * ∑ j, S.t (ψ n) j =
            S.theta (ψ n) * ((∑ i, (S.v (ψ n) i + S.w (ψ n) i)) + ∑ j, S.t (ψ n) j) := by
          rw [← mul_add]
        have hθ_ineq : S.theta (ψ n) * ((∑ i, (S.v (ψ n) i + S.w (ψ n) i)) + ∑ j, S.t (ψ n) j) ≤
            S.theta (ψ n) * constraintViolation P (S.x (ψ n)) - ⟪S.g (ψ n), S.d (ψ n)⟫_ℝ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hθ_ineq hθ_pos.le
        rwa [mul_div_cancel_left₀ _ hθ_pos.ne', sub_div,
          mul_div_cancel_left₀ _ hθ_pos.ne'] at hdiv
      have hv_cont : Tendsto (fun n ↦ constraintViolation P (S.x (ψ n))) atTop
          (𝓝 (constraintViolation P xBar)) := by
        rw [constraintViolation_def]
        refine Tendsto.add (tendsto_finset_sum' Finset.univ
          (fun i n ↦ |P.eqCon i (S.x (ψ n))|) (fun i ↦ |P.eqCon i xBar|) fun i _ ↦
          ((hc.eqCon_c1 i).continuous.continuousAt.tendsto.comp hx_ψ).abs)
          (tendsto_finset_sum' Finset.univ
            (fun j n ↦ max 0 (-P.ineqCon j (S.x (ψ n))))
            (fun j ↦ max 0 (-P.ineqCon j xBar)) fun j _ ↦ tendsto_const_nhds.max
              ((hc.ineqCon_c1 j).continuous.continuousAt.tendsto.comp hx_ψ).neg)
      have hv_zero : constraintViolation P xBar = 0 :=
        (constraintViolation_eq_zero_iff P xBar).2 hxBar_feas
      have hgd_div : Tendsto (fun n ↦ ⟪S.g (ψ n), S.d (ψ n)⟫_ℝ / S.theta (ψ n)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        have h_op : ∀ᶠ n in atTop, ‖⟪S.g (ψ n), S.d (ψ n)⟫_ℝ / S.theta (ψ n)‖ ≤
            (K_g * (2 * R_D)) * (M_seq (ψ n))⁻¹ := by
          filter_upwards [hM_ψ.eventually_gt_atTop 0] with n hMpos
          have hM_le_θ : M_seq (ψ n) ≤ S.theta (ψ n) :=
            (lambda_sqp_prop (S.theta_pos (ψ n)) (S.kkt (ψ n))).2.2.1
          have hK_nn : 0 ≤ K_g :=
            le_trans (norm_nonneg _) (hK_g (S.x 0) (hb.x_mem 0) (S.g 0) (S.g_mem 0))
          have hR_nn : 0 ≤ 2 * R_D := by
            linarith [h_norm_D (S.x 0) (hb.x_mem 0), norm_nonneg (S.x 0)]
          have hgd_bd : |⟪S.g (ψ n), S.d (ψ n)⟫_ℝ| ≤ K_g * (2 * R_D) := by
            have hg_bd := hK_g (S.x (ψ n)) (hb.x_mem (ψ n)) (S.g (ψ n)) (S.g_mem (ψ n))
            have hd_bd : ‖S.d (ψ n)‖ ≤ 2 * R_D := by
              calc ‖S.d (ψ n)‖ = ‖(S.x (ψ n) + S.d (ψ n)) - S.x (ψ n)‖ := by
                    rw [add_sub_cancel_left]
                _ ≤ ‖S.x (ψ n) + S.d (ψ n)‖ + ‖S.x (ψ n)‖ := norm_sub_le _ _
                _ ≤ R_D + R_D := add_le_add (h_norm_D _ (hb.x_add_d_mem (ψ n)))
                    (h_norm_D _ (hb.x_mem (ψ n)))
                _ = 2 * R_D := by ring
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul hg_bd hd_bd (norm_nonneg _) hK_nn)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (S.theta_pos (ψ n)), div_eq_mul_inv]
          exact mul_le_mul hgd_bd ((inv_le_inv₀ (S.theta_pos (ψ n)) hMpos).2 hM_le_θ)
            (inv_pos.2 (S.theta_pos (ψ n))).le (mul_nonneg hK_nn hR_nn)
        have hlim_rhs : Tendsto (fun n ↦ (K_g * (2 * R_D)) * (M_seq (ψ n))⁻¹)
            atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp hM_ψ).const_mul (K_g * (2 * R_D))
        exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_op hlim_rhs
      have hrhs_lim : Tendsto (fun n ↦
          constraintViolation P (S.x (ψ n)) - ⟪S.g (ψ n), S.d (ψ n)⟫_ℝ / S.theta (ψ n))
          atTop (𝓝 0) := by
        simpa [hv_zero] using hv_cont.sub hgd_div
      refine squeeze_zero (fun n ↦ ?_) hmin_le hrhs_lim
      have hkkt_n := S.kkt (ψ n)
      exact add_nonneg (Finset.sum_nonneg fun i _ ↦
        add_nonneg (hkkt_n.2.2.2.2.2.2.2.2.1 i).1 (hkkt_n.2.2.2.2.2.2.2.2.1 i).2.1)
        (Finset.sum_nonneg fun j _ ↦ (hkkt_n.2.2.2.2.2.2.2.2.2 j).1)
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
    · refine squeeze_zero (fun n ↦ (S.kkt (ψ n)).2.2.2.2.2.2.2.2.1 i |>.1) (fun n ↦ ?_) hv_sum
      have hkkt_n := S.kkt (ψ n)
      have hvw_nn : ∀ a : ιEq, 0 ≤ S.v (ψ n) a + S.w (ψ n) a := fun a ↦
        add_nonneg (hkkt_n.2.2.2.2.2.2.2.2.1 a).1 (hkkt_n.2.2.2.2.2.2.2.2.1 a).2.1
      have ht_nn : 0 ≤ ∑ b : ιIneq, S.t (ψ n) b :=
        Finset.sum_nonneg fun b _ ↦ (hkkt_n.2.2.2.2.2.2.2.2.2 b).1
      have hle_sum : S.v (ψ n) i ≤ ∑ a : ιEq, (S.v (ψ n) a + S.w (ψ n) a) :=
        (le_add_of_nonneg_right (hkkt_n.2.2.2.2.2.2.2.2.1 i).2.1).trans
          (Finset.single_le_sum (fun a _ ↦ hvw_nn a) (Finset.mem_univ i))
      exact le_add_of_le_of_nonneg hle_sum ht_nn
    · refine squeeze_zero
        (fun n ↦ (S.kkt (ψ n)).2.2.2.2.2.2.2.2.1 i |>.2.1) (fun n ↦ ?_) hv_sum
      have hkkt_n := S.kkt (ψ n)
      have hvw_nn : ∀ a : ιEq, 0 ≤ S.v (ψ n) a + S.w (ψ n) a := fun a ↦
        add_nonneg (hkkt_n.2.2.2.2.2.2.2.2.1 a).1 (hkkt_n.2.2.2.2.2.2.2.2.1 a).2.1
      have ht_nn : 0 ≤ ∑ b : ιIneq, S.t (ψ n) b :=
        Finset.sum_nonneg fun b _ ↦ (hkkt_n.2.2.2.2.2.2.2.2.2 b).1
      have hle_sum : S.w (ψ n) i ≤ ∑ a : ιEq, (S.v (ψ n) a + S.w (ψ n) a) :=
        (le_add_of_nonneg_left (hkkt_n.2.2.2.2.2.2.2.2.1 i).1).trans
          (Finset.single_le_sum (fun a _ ↦ hvw_nn a) (Finset.mem_univ i))
      exact le_add_of_le_of_nonneg hle_sum ht_nn
    · refine squeeze_zero (fun n ↦ (S.kkt (ψ n)).2.2.2.2.2.2.2.2.2 j |>.1) (fun n ↦ ?_) hv_sum
      have hkkt_n := S.kkt (ψ n)
      have hvw_nn : 0 ≤ ∑ a : ιEq, (S.v (ψ n) a + S.w (ψ n) a) :=
        Finset.sum_nonneg fun a _ ↦
          add_nonneg (hkkt_n.2.2.2.2.2.2.2.2.1 a).1 (hkkt_n.2.2.2.2.2.2.2.2.1 a).2.1
      have hle_sum : S.t (ψ n) j ≤ ∑ b : ιIneq, S.t (ψ n) b :=
        Finset.single_le_sum (fun b _ ↦ (hkkt_n.2.2.2.2.2.2.2.2.2 b).1) (Finset.mem_univ j)
      exact le_add_of_nonneg_of_le hvw_nn hle_sum
  have hnorm_unit : multSupNorm μBar νBar = 1 := by
    have hev_one : ∀ᶠ n in atTop, multSupNorm (μ_seq (ψ n)) (ν_seq (ψ n)) = 1 := by
      filter_upwards [hM_ψ.eventually_gt_atTop 0] with n hMpos
      have hle1 : multSupNorm (μ_seq (ψ n)) (ν_seq (ψ n)) ≤ 1 := by
        refine (multSupNorm_le_iff zero_le_one).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · dsimp [μ_seq]
          rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
          exact abs_lamEq_le_multSupNorm (S.lamEq (ψ n)) (S.lamIneq (ψ n)) i
        · dsimp [ν_seq]
          rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
          exact abs_lamIneq_le_multSupNorm (S.lamEq (ψ n)) (S.lamIneq (ψ n)) j
      have hge1 : 1 ≤ multSupNorm (μ_seq (ψ n)) (ν_seq (ψ n)) := by
        have hmnn : 0 ≤ M_seq (ψ n) * multSupNorm (μ_seq (ψ n)) (ν_seq (ψ n)) :=
          mul_nonneg hMpos.le (multSupNorm_nonneg _ _)
        have hM_le : M_seq (ψ n) ≤ M_seq (ψ n) * multSupNorm (μ_seq (ψ n)) (ν_seq (ψ n)) := by
          change multSupNorm (S.lamEq (ψ n)) (S.lamIneq (ψ n)) ≤ _
          refine (multSupNorm_le_iff hmnn).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · have hid : |S.lamEq (ψ n) i| = M_seq (ψ n) * |μ_seq (ψ n) i| := by
              dsimp [μ_seq]; rw [abs_div, abs_of_pos hMpos, mul_div_cancel₀ _ hMpos.ne']
            rw [hid]
            exact mul_le_mul_of_nonneg_left (abs_lamEq_le_multSupNorm _ _ i) hMpos.le
          · have hid : |S.lamIneq (ψ n) j| = M_seq (ψ n) * |ν_seq (ψ n) j| := by
              dsimp [ν_seq]; rw [abs_div, abs_of_pos hMpos, mul_div_cancel₀ _ hMpos.ne']
            rw [hid]
            exact mul_le_mul_of_nonneg_left (abs_lamIneq_le_multSupNorm _ _ j) hMpos.le
        exact le_of_mul_le_mul_left (by simpa only [mul_one] using hM_le) hMpos
      exact le_antisymm hle1 hge1
    have hlim_norm : Tendsto (fun n ↦ multSupNorm (μ_seq (ψ n)) (ν_seq (ψ n)))
        atTop (𝓝 (multSupNorm μBar νBar)) :=
      tendsto_multSupNorm hμ_ψ hν_ψ
    exact tendsto_nhds_unique hlim_norm (tendsto_const_nhds.congr' (hev_one.mono fun _ h ↦ h.symm))
  have heq_lim : ∀ i : ιEq, ⟪∇ (P.eqCon i) xBar, yBar - xBar⟫_ℝ = 0 := fun i ↦ by
    have hcont : Tendsto (fun n ↦ P.eqCon i (S.x (ψ n)) +
        ⟪∇ (P.eqCon i) (S.x (ψ n)), S.d (ψ n)⟫_ℝ - S.v (ψ n) i + S.w (ψ n) i)
        atTop (𝓝 (P.eqCon i xBar + ⟪∇ (P.eqCon i) xBar, yBar - xBar⟫_ℝ - 0 + 0)) :=
      ((((hc.eqCon_c1 i).continuous.continuousAt.tendsto.comp hx_ψ).add
        ((hgrad_eq_cont i).inner hd_ψ)).sub (hslack_lim.1 i).1).add (hslack_lim.1 i).2
    have hzero : Tendsto (fun n ↦ P.eqCon i (S.x (ψ n)) +
        ⟪∇ (P.eqCon i) (S.x (ψ n)), S.d (ψ n)⟫_ℝ - S.v (ψ n) i + S.w (ψ n) i)
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ ((S.kkt (ψ n)).2.1 i).symm
    have heq0 := tendsto_nhds_unique hcont hzero
    rw [hxBar_feas.1 i, zero_add, sub_zero, add_zero] at heq0
    exact heq0
  have hineq_lim : ∀ j : ιIneq,
      νBar j * (P.ineqCon j xBar + ⟪∇ (P.ineqCon j) xBar, yBar - xBar⟫_ℝ) = 0 := fun j ↦ by
    have hcont : Tendsto (fun n ↦ ν_seq (ψ n) j * (P.ineqCon j (S.x (ψ n)) +
        ⟪∇ (P.ineqCon j) (S.x (ψ n)), S.d (ψ n)⟫_ℝ + S.t (ψ n) j))
        atTop (𝓝 (νBar j * (P.ineqCon j xBar + ⟪∇ (P.ineqCon j) xBar, yBar - xBar⟫_ℝ + 0))) :=
      ((continuous_apply j).tendsto νBar |>.comp hν_ψ).mul
        ((((hc.ineqCon_c1 j).continuous.continuousAt.tendsto.comp hx_ψ).add
          ((hgrad_ineq_cont j).inner hd_ψ)).add (hslack_lim.2 j))
    have hzero : Tendsto (fun n ↦ ν_seq (ψ n) j * (P.ineqCon j (S.x (ψ n)) +
        ⟪∇ (P.ineqCon j) (S.x (ψ n)), S.d (ψ n)⟫_ℝ + S.t (ψ n) j)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ by
        dsimp [ν_seq]
        rw [div_mul_eq_mul_div, (S.kkt (ψ n)).2.2.1 j, zero_div]
    simpa only [add_zero] using tendsto_nhds_unique hcont hzero
  have hinner_yd : ∑ j : ιIneq, νBar j * P.ineqCon j xBar = 0 := by
    have hdot := congrArg (fun z : E ↦ ⟪z, yBar - xBar⟫_ℝ) h_stat_lim
    rw [inner_add_left, sum_inner, sum_inner, inner_zero_left] at hdot
    simp only [real_inner_smul_left, heq_lim, mul_zero, Finset.sum_const_zero, zero_add] at hdot
    have hneg_sum : ∑ j : ιIneq, νBar j * ⟪∇ (P.ineqCon j) xBar, yBar - xBar⟫_ℝ =
        -∑ j : ιIneq, νBar j * P.ineqCon j xBar := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      linarith [hineq_lim j]
    linarith
  have hcomp_ν : ∀ j : ιIneq, νBar j * P.ineqCon j xBar = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
      mul_nonneg (hνBar_mem a trivial).1 (hxBar_feas.2 a)) |>.1 hinner_yd) j (Finset.mem_univ j)
  have hν_inact : ∀ j : ιIneq, j ∉ P.activeSet xBar → νBar j = 0 := fun j hj ↦ by
    have hne : P.ineqCon j xBar ≠ 0 := fun heq ↦ hj ((P.mem_activeSet_iff).2 heq)
    exact (mul_eq_zero.1 (hcomp_ν j)).resolve_right hne
  obtain ⟨hEqIndep, w_mfcq, hw_eq, hw_ineq⟩ := (P.hasMFCQ_iff_gradient xBar).1 hxBar_mfcq
  have hdot_w : ∑ j : ιIneq, νBar j * ⟪∇ (P.ineqCon j) xBar, w_mfcq⟫_ℝ = 0 := by
    have hdot := congrArg (fun z : E ↦ ⟪z, w_mfcq⟫_ℝ) h_stat_lim
    rw [inner_add_left, sum_inner, sum_inner, inner_zero_left] at hdot
    simp only [real_inner_smul_left, hw_eq, mul_zero, Finset.sum_const_zero, zero_add] at hdot
    exact hdot
  have hν_zero : ∀ j : ιIneq, νBar j = 0 := fun j ↦ by
    by_cases hj : j ∈ P.activeSet xBar
    · have hsum0 : ∀ a ∈ (Finset.univ : Finset ιIneq),
          0 ≤ νBar a * ⟪∇ (P.ineqCon a) xBar, w_mfcq⟫_ℝ := fun a _ ↦ by
        by_cases ha : a ∈ P.activeSet xBar
        · exact mul_nonneg (hνBar_mem a trivial).1 (hw_ineq a ha).le
        · rw [hν_inact a ha, zero_mul]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hsum0).1 hdot_w j (Finset.mem_univ j)
      exact (mul_eq_zero.1 hterm).resolve_right (hw_ineq j hj).ne'
    · exact hν_inact j hj
  have hμ_zero : ∀ i : ιEq, μBar i = 0 := by
    have hsum_eq : ∑ i : ιEq, μBar i • ∇ (P.eqCon i) xBar = 0 := by
      simpa [hν_zero] using h_stat_lim
    exact Fintype.linearIndependent_iff.1 hEqIndep μBar hsum_eq
  have hzero_norm : multSupNorm μBar νBar = 0 := by
    refine le_antisymm ((multSupNorm_le_iff le_rfl).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩)
      (multSupNorm_nonneg _ _)
    · rw [hμ_zero i, abs_zero]
    · rw [hν_zero j, abs_zero]
  linarith

/-- Under `HasPaperPenaltyUpdate`, multiplier boundedness implies uniform upper boundedness and
monotonicity of `{θ_k}`. -/
theorem exists_theta_bound_of_paperPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq}
    {S : SQPIteration P} (hupd : HasPaperPenaltyUpdate S) {M_lam : ℝ}
    (hbd : ∀ k, multSupNorm (S.lamEq k) (S.lamIneq k) ≤ M_lam) :
    ∃ M_θ : ℝ, 0 < M_θ ∧ (∀ k, S.theta k ≤ M_θ) ∧ Monotone S.theta := by
  refine ⟨max (S.theta 0) (M_lam + S.gamma), lt_of_lt_of_le (S.theta_pos 0) (le_max_left _ _),
    fun k ↦ ?_, monotone_nat_of_le_succ fun k ↦ ?_⟩
  · induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [hupd k]
      refine max_le ih (le_trans ?_ (le_max_right _ _))
      linarith [hbd k]
  · rw [hupd k]; exact le_max_left _ _

/-- Under the hysteresis penalty update `HasHysteresisPenaltyUpdate`, multiplier boundedness implies
finite stabilization of `{θ_k}` (`lem:bounded-lp` repaired penalty update). -/
theorem theta_stabilizes_of_hysteresisPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq}
    {S : SQPIteration P} (hupd : HasHysteresisPenaltyUpdate S) {M_lam : ℝ}
    (hbd : ∀ k, multSupNorm (S.lamEq k) (S.lamIneq k) ≤ M_lam) :
    ∃ (M_θ : ℝ) (k₀ : ℕ) (thetaBar : ℝ),
      0 < thetaBar ∧ 0 < M_θ ∧ Monotone S.theta ∧
      (∀ k, S.theta k ≤ M_θ) ∧ (∀ k ≥ k₀, S.theta k = thetaBar) := by
  let M_θ : ℝ := max (S.theta 0) (M_lam + 2 * S.gamma)
  have hM_pos : 0 < M_θ := lt_of_lt_of_le (S.theta_pos 0) (le_max_left _ _)
  have hbd_θ : ∀ k, S.theta k ≤ M_θ := fun k ↦ by
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [hupd k]; split_ifs
      · refine le_trans ?_ (le_max_right _ _)
        linarith [hbd k]
      · exact ih
  have hmono : Monotone S.theta := monotone_nat_of_le_succ fun k ↦ by
    rw [hupd k]; split_ifs with h
    · linarith [S.gamma_pos]
    · exact le_rfl
  have hjump : ∀ k, S.theta (k + 1) = S.theta k ∨ S.theta k + S.gamma ≤ S.theta (k + 1) := by
    intro k; rw [hupd k]; split_ifs with h
    · right; linarith [S.gamma_pos]
    · left; rfl
  have hstab : ∃ k₀ : ℕ, ∀ k ≥ k₀, S.theta k = S.theta k₀ := by
    by_contra hno
    push Not at hno
    have hex_next : ∀ N : ℕ, ∃ k ≥ N, S.theta N + S.gamma ≤ S.theta (k + 1) := fun N ↦ by
      obtain ⟨m, hmN, hm_ne⟩ := hno N
      have hex_jump : ∃ j ≥ N, S.theta j ≠ S.theta (j + 1) := by
        by_contra hcon; push Not at hcon
        have hconst : ∀ j ≥ N, S.theta j = S.theta N := fun j hj ↦ by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
          clear hj
          induction t with
          | zero => rfl
          | succ t ih => rw [← Nat.add_assoc, ← hcon (N + t) (Nat.le_add_right N t), ih]
        exact hm_ne (hconst m hmN)
      obtain ⟨j, hjN, hj_ne⟩ := hex_jump
      refine ⟨j, hjN, ?_⟩
      have h1 := (hjump j).resolve_left hj_ne.symm
      linarith [hmono hjN]
    choose step _ hstep_inc using hex_next
    let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ step prev + 1)
    have hidx_val : ∀ m : ℕ, S.theta 0 + (m : ℝ) * S.gamma ≤ S.theta (idx m) := fun m ↦ by
      induction m with
      | zero => simp [idx]
      | succ m ih =>
        have h1 := hstep_inc (idx m)
        dsimp [idx]; push_cast; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((M_θ - S.theta 0) / S.gamma)
    have h1 := (div_lt_iff₀ S.gamma_pos).1 hm
    linarith [hidx_val m, hbd_θ (idx m)]
  obtain ⟨k₀, hk₀⟩ := hstab
  exact ⟨M_θ, k₀, S.theta k₀, S.theta_pos k₀, hM_pos, hmono, hbd_θ, hk₀⟩

/-! ### 2. Uniform Merit Descent & Subsequential Convergence (`lem:merit-decrease`, `thm:simp-KKT`)
-/

/-- Uniform merit decrease whenever `{θ_k}` is uniformly bounded above (`lem:merit-decrease`). -/
theorem merit_decrease_of_theta_bddAbove {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {M_θ : ℝ} (hM_pos : 0 < M_θ)
    (hθ_bd : ∀ k, S.theta k ≤ M_θ) :
    ∃ c_phi > (0 : ℝ), ∀ k : ℕ,
      (1 / 2 : ℝ) * c_phi * ‖S.d k‖ ^ 2 ≤
        meritFun P (S.x k) (S.theta k) - meritFun P (S.x (k + 1)) (S.theta k) := by
  let c_h : ℝ := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
  have hc_h_nn : 0 ≤ c_h := mul_nonneg (Nat.cast_nonneg _) hc.H_nonneg
  have h2eta_pos : 0 < 2 - S.eta := by linarith [S.eta_mem.2]
  have hden_pos : 0 < hobj.rho + M_θ * c_h :=
    add_pos_of_pos_of_nonneg hobj.rho_pos (mul_nonneg hM_pos.le hc_h_nn)
  let thresh : ℝ := (2 - S.eta) * hb.b / (hobj.rho + M_θ * c_h)
  have hthresh_pos : 0 < thresh := div_pos (mul_pos h2eta_pos hb.b_pos) hden_pos
  let alpha_lb : ℝ := min 1 (S.tauAlpha * thresh)
  have halpha_lb_pos : 0 < alpha_lb :=
    lt_min zero_lt_one (mul_pos S.tauAlpha_mem.1 hthresh_pos)
  have halpha_ge : ∀ k : ℕ, alpha_lb ≤ S.alpha k := fun k ↦ by
    cases h : S.step_exp k with
    | zero =>
      rw [S.alpha_eq k, h, pow_zero]
      exact min_le_left _ _
    | succ m =>
      have hfail := S.lineSearch_min k m (by omega)
      have hden_k_pos : 0 < hobj.rho + S.theta k * c_h :=
        add_pos_of_pos_of_nonneg hobj.rho_pos (mul_nonneg (S.theta_pos k).le hc_h_nn)
      have hgt : (2 - S.eta) * hb.b / (hobj.rho + S.theta k * c_h) < S.tauAlpha ^ m := by
        by_contra! hle
        exact hfail (lineSearchCondAt_of_le hobj hc hb k
          (pow_nonneg S.tauAlpha_mem.1.le m)
          (pow_le_one₀ S.tauAlpha_mem.1.le S.tauAlpha_mem.2.le) hle)
      have hthresh_le : thresh ≤ (2 - S.eta) * hb.b / (hobj.rho + S.theta k * c_h) := by
        refine div_le_div_of_nonneg_left (mul_pos h2eta_pos hb.b_pos).le hden_k_pos ?_
        gcongr
        exact hθ_bd k
      have hm_gt : thresh < S.tauAlpha ^ m := hthresh_le.trans_lt hgt
      have hstep_gt : S.tauAlpha * thresh < S.alpha k := by
        rw [S.alpha_eq k, h, pow_succ']
        exact mul_lt_mul_of_pos_left hm_gt S.tauAlpha_mem.1
      exact (min_le_right 1 _).trans hstep_gt.le
  refine ⟨S.eta * alpha_lb * hb.b,
    mul_pos (mul_pos S.eta_mem.1 halpha_lb_pos) hb.b_pos, fun k ↦ ?_⟩
  have hls := S.lineSearch_ok k
  rw [lineSearchCondAt_def, ← S.x_succ k] at hls
  have hcoerc := hb.B_coercive k (S.d k)
  have h1 : S.eta * alpha_lb * (1 / 2) * (hb.b * ‖S.d k‖ ^ 2) ≤
      S.eta * S.alpha k * (1 / 2) * (hb.b * ‖S.d k‖ ^ 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (halpha_ge k) S.eta_mem.1.le) (by norm_num))
      (mul_nonneg hb.b_pos.le (sq_nonneg _))
  have h2 : S.eta * S.alpha k * (1 / 2) * (hb.b * ‖S.d k‖ ^ 2) ≤
      S.eta * S.alpha k * (1 / 2) * ⟪S.d k, S.B k (S.d k)⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoerc
      (mul_nonneg (mul_nonneg S.eta_mem.1.le (S.alpha_pos k).le) (by norm_num))
  have hlin : (1 / 2 : ℝ) * (S.eta * alpha_lb * hb.b) * ‖S.d k‖ ^ 2 =
      S.eta * alpha_lb * (1 / 2) * (hb.b * ‖S.d k‖ ^ 2) := by ring
  linarith [h1, h2, hls]

/-- Uniform merit decrease under `HasPaperPenaltyUpdate` (`lem:merit-decrease`). -/
theorem merit_decrease {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hupd : HasPaperPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar) :
    ∃ c_phi > (0 : ℝ), ∀ k : ℕ,
      (1 / 2 : ℝ) * c_phi * ‖S.d k‖ ^ 2 ≤
        meritFun P (S.x k) (S.theta k) - meritFun P (S.x (k + 1)) (S.theta k) := by
  obtain ⟨_, _, hM_lam⟩ := exists_multSupNorm_bound_of_hasMFCQ hobj hc hb hAccumFeas hMFCQ
  obtain ⟨M_θ, hMθ_pos, hθ_bd, _⟩ := exists_theta_bound_of_paperPenaltyUpdate hupd hM_lam
  exact merit_decrease_of_theta_bddAbove hobj hc hb hMθ_pos hθ_bd

/-- Uniform merit decrease under `HasHysteresisPenaltyUpdate`. -/
theorem merit_decrease_of_hysteresisPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hupd : HasHysteresisPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar) :
    ∃ c_phi > (0 : ℝ), ∀ k : ℕ,
      (1 / 2 : ℝ) * c_phi * ‖S.d k‖ ^ 2 ≤
        meritFun P (S.x k) (S.theta k) - meritFun P (S.x (k + 1)) (S.theta k) := by
  obtain ⟨_, _, hM_lam⟩ := exists_multSupNorm_bound_of_hasMFCQ hobj hc hb hAccumFeas hMFCQ
  obtain ⟨M_θ, _, _, _, hMθ_pos, _, hθ_bd, _⟩ :=
    theta_stabilizes_of_hysteresisPenaltyUpdate hupd hM_lam
  exact merit_decrease_of_theta_bddAbove hobj hc hb hMθ_pos hθ_bd

/-- Telescoping `meritFun - V_D * θ_k` yields `Summable (fun k ↦ ‖S.d k‖ ^ 2)` and `S.d k → 0`
whenever `{θ_k}` is monotone and bounded above. -/
theorem tendsto_d_zero_of_theta_bddAbove_nondecreasing {P : NonlinearProgram E ιEq ιIneq}
    {O D : Set E} (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {M_θ : ℝ} (hM_pos : 0 < M_θ)
    (hθ_bd : ∀ k, S.theta k ≤ M_θ) (hθ_mono : Monotone S.theta) :
    Summable (fun k ↦ ‖S.d k‖ ^ 2) ∧ Tendsto S.d atTop (𝓝 0) := by
  obtain ⟨c_phi, hc_phi_pos, hdec⟩ :=
    merit_decrease_of_theta_bddAbove hobj hc hb hM_pos hθ_bd
  have hobj_cont : ContinuousOn P.obj D := fun x hx ↦
    (hobj.locallyLipschitz_obj x (hobj.D_subset_O hx)).continuousAt.continuousWithinAt
  obtain ⟨x_min, _, hx_min⟩ :=
    hobj.isCompact_D.exists_isMinOn hobj.nonempty_D hobj_cont
  have hv_cont : Continuous (constraintViolation P) := by
    rw [show constraintViolation P = fun x ↦
        (∑ i : ιEq, |P.eqCon i x|) + ∑ j : ιIneq, max 0 (-P.ineqCon j x) from
      funext (constraintViolation_def P)]
    rw [continuous_iff_continuousAt]
    intro x
    exact (tendsto_finset_sum' Finset.univ (fun i y ↦ |P.eqCon i y|) (fun i ↦ |P.eqCon i x|)
      fun i _ ↦ (hc.eqCon_c1 i).continuous.continuousAt.abs).add
      (tendsto_finset_sum' Finset.univ (fun j y ↦ max 0 (-P.ineqCon j y))
        (fun j ↦ max 0 (-P.ineqCon j x)) fun j _ ↦
        tendsto_const_nhds.max (hc.ineqCon_c1 j).continuous.continuousAt.neg)
  obtain ⟨x_max, _, hx_max⟩ :=
    hobj.isCompact_D.exists_isMaxOn hobj.nonempty_D hv_cont.continuousOn
  let V_D : ℝ := constraintViolation P x_max
  let f_min : ℝ := P.obj x_min
  let ψ : ℕ → ℝ := fun k ↦ meritFun P (S.x k) (S.theta k) - V_D * S.theta k
  have hstep : ∀ k : ℕ, (1 / 2 : ℝ) * c_phi * ‖S.d k‖ ^ 2 ≤ ψ k - ψ (k + 1) := fun k ↦ by
    have hV_le : constraintViolation P (S.x (k + 1)) ≤ V_D := hx_max (hb.x_mem (k + 1))
    have hθ_diff : 0 ≤ S.theta (k + 1) - S.theta k :=
      sub_nonneg.2 (hθ_mono (Nat.le_succ k))
    have hterm : 0 ≤ (S.theta (k + 1) - S.theta k) * (V_D - constraintViolation P (S.x (k + 1))) :=
      mul_nonneg hθ_diff (sub_nonneg.2 hV_le)
    have hid : ψ k - ψ (k + 1) =
        (meritFun P (S.x k) (S.theta k) - meritFun P (S.x (k + 1)) (S.theta k)) +
          (S.theta (k + 1) - S.theta k) * (V_D - constraintViolation P (S.x (k + 1))) := by
      dsimp only [ψ]
      simp only [meritFun_def]
      ring
    linarith [hdec k]
  have hψ_lb : ∀ k : ℕ, f_min - V_D * M_θ ≤ ψ k := fun k ↦ by
    have hf_le : f_min ≤ P.obj (S.x k) := hx_min (hb.x_mem k)
    have hv_nn : 0 ≤ S.theta k * constraintViolation P (S.x k) :=
      mul_nonneg (S.theta_pos k).le (constraintViolation_nonneg P (S.x k))
    have hV_nn : 0 ≤ V_D := constraintViolation_nonneg P x_max
    have hVM : V_D * S.theta k ≤ V_D * M_θ := mul_le_mul_of_nonneg_left (hθ_bd k) hV_nn
    dsimp only [ψ]
    rw [meritFun_def]
    linarith
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖S.d k‖ ^ 2 ≤
      (ψ 0 - (f_min - V_D * M_θ)) / ((1 / 2 : ℝ) * c_phi) := fun N ↦ by
    have hc2_pos : 0 < (1 / 2 : ℝ) * c_phi := by positivity
    have h1 : (1 / 2 : ℝ) * c_phi * ∑ k ∈ Finset.range N, ‖S.d k‖ ^ 2 =
        ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * c_phi * ‖S.d k‖ ^ 2 := by
      rw [Finset.mul_sum]
    have h2 : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * c_phi * ‖S.d k‖ ^ 2 ≤
        ∑ k ∈ Finset.range N, (ψ k - ψ (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
    have h3 : ∑ k ∈ Finset.range N, (ψ k - ψ (k + 1)) = ψ 0 - ψ N :=
      Finset.sum_range_sub' ψ N
    have h4 := hψ_lb N
    exact (le_div_iff₀ hc2_pos).2 (by rw [mul_comm]; linarith)
  have hsumm : Summable (fun k ↦ ‖S.d k‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le
  have hsq_lim : Tendsto (fun k ↦ ‖S.d k‖ ^ 2) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
  have hnorm_lim : Tendsto (fun k ↦ ‖S.d k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (S.d k))
  exact ⟨hsumm, tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim⟩

private lemma eventually_slacks_zero_of_paperPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq}
    {S : SQPIteration P} (hupd : HasPaperPenaltyUpdate S) {M_θ : ℝ}
    (hθ_bd : ∀ k, S.theta k ≤ M_θ) (hθ_mono : Monotone S.theta) :
    ∀ᶠ k in atTop, S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 := by
  have hθ_lim : Tendsto S.theta atTop (𝓝 (⨆ k, S.theta k)) :=
    tendsto_atTop_ciSup hθ_mono ⟨M_θ, Set.forall_mem_range.2 hθ_bd⟩
  have hdiff_lim : Tendsto (fun k ↦ S.theta (k + 1) - S.theta k) atTop (𝓝 0) := by
    simpa [sub_self] using (hθ_lim.comp (tendsto_add_atTop_nat 1)).sub hθ_lim
  filter_upwards [hdiff_lim.eventually (Iic_mem_nhds (half_pos S.gamma_pos))] with k hk
  have hM_le : multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma ≤ S.theta (k + 1) := by
    rw [hupd k]; exact le_max_right _ _
  have hgap : multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma / 2 ≤ S.theta k := by
    linarith [show S.theta (k + 1) - S.theta k ≤ S.gamma / 2 from hk]
  rcases S.kkt k with ⟨_, _, _, _, hpq, hr_eq, hcomp_eq, hcomp_t, _, _⟩
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · have habs := abs_lamEq_le_multSupNorm (S.lamEq k) (S.lamIneq k) i
    have hp_pos : 0 < S.p k i := by linarith [(hpq i).1, (abs_le.1 habs).1, S.gamma_pos]
    exact (mul_eq_zero.1 (hcomp_eq i).1).resolve_left hp_pos.ne'
  · have habs := abs_lamEq_le_multSupNorm (S.lamEq k) (S.lamIneq k) i
    have hq_pos : 0 < S.q k i := by linarith [(hpq i).2, (abs_le.1 habs).2, S.gamma_pos]
    exact (mul_eq_zero.1 (hcomp_eq i).2).resolve_left hq_pos.ne'
  · have habs := abs_lamIneq_le_multSupNorm (S.lamEq k) (S.lamIneq k) j
    have hr_pos : 0 < S.r k j := by linarith [hr_eq j, (abs_le.1 habs).2, S.gamma_pos]
    exact (mul_eq_zero.1 (hcomp_t j)).resolve_left hr_pos.ne'

private lemma eventually_slacks_zero_of_hysteresisPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq}
    {S : SQPIteration P} (hupd : HasHysteresisPenaltyUpdate S) {k₀ : ℕ} {thetaBar : ℝ}
    (hθ_eq : ∀ k ≥ k₀, S.theta k = thetaBar) :
    ∀ k ≥ k₀, S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 := fun k hk ↦ by
  have hk_eq : S.theta (k + 1) = S.theta k := by
    rw [hθ_eq (k + 1) (hk.trans (Nat.le_succ k)), hθ_eq k hk]
  have hM_le : multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma ≤ S.theta k := by
    by_contra! hlt
    have hstep := hupd k
    simp only [hlt, ↓reduceIte] at hstep
    linarith [S.gamma_pos]
  rcases S.kkt k with ⟨_, _, _, _, hpq, hr_eq, hcomp_eq, hcomp_t, _, _⟩
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · have habs := abs_lamEq_le_multSupNorm (S.lamEq k) (S.lamIneq k) i
    have hp_pos : 0 < S.p k i := by linarith [(hpq i).1, (abs_le.1 habs).1, S.gamma_pos]
    exact (mul_eq_zero.1 (hcomp_eq i).1).resolve_left hp_pos.ne'
  · have habs := abs_lamEq_le_multSupNorm (S.lamEq k) (S.lamIneq k) i
    have hq_pos : 0 < S.q k i := by linarith [(hpq i).2, (abs_le.1 habs).2, S.gamma_pos]
    exact (mul_eq_zero.1 (hcomp_eq i).2).resolve_left hq_pos.ne'
  · have habs := abs_lamIneq_le_multSupNorm (S.lamEq k) (S.lamIneq k) j
    have hr_pos : 0 < S.r k j := by linarith [hr_eq j, (abs_le.1 habs).2, S.gamma_pos]
    exact (mul_eq_zero.1 (hcomp_t j)).resolve_left hr_pos.ne'

private lemma isNonsmoothKKTPoint_of_clusterPt_of_d_lim {P : NonlinearProgram E ιEq ιIneq}
    {O D : Set E} (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {M_lam : ℝ} (hlam_bd : ∀ k, multSupNorm (S.lamEq k) (S.lamIneq k) ≤ M_lam)
    (hd_lim : Tendsto S.d atTop (𝓝 0))
    (hslacks_zero : ∀ᶠ k in atTop, S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0)
    {xBar : E} (hclus : MapClusterPt xBar atTop S.x) :
    ∃ (φ : ℕ → ℕ) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      StrictMono φ ∧ Tendsto (S.x ∘ φ) atTop (𝓝 xBar) ∧
      Tendsto (S.lamEq ∘ φ) atTop (𝓝 lamEqBar) ∧
      Tendsto (S.lamIneq ∘ φ) atTop (𝓝 lamIneqBar) ∧
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  obtain ⟨φ₀, hφ₀_strict, hx_φ₀⟩ := hclus.tendsto_subseq
  have hxBar_D : xBar ∈ D :=
    hobj.isCompact_D.isClosed.mem_of_tendsto hx_φ₀ (Eventually.of_forall fun n ↦ hb.x_mem (φ₀ n))
  let boxEq : Set (ιEq → ℝ) := Set.pi Set.univ fun _ ↦ Icc (-M_lam) M_lam
  let boxIneq : Set (ιIneq → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) M_lam
  have hboxEq_comp : IsCompact boxEq := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hboxIneq_comp : IsCompact boxIneq := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hlamEq_mem : ∀ n, S.lamEq (φ₀ n) ∈ boxEq := fun n i _ ↦
    abs_le.1 ((abs_lamEq_le_multSupNorm (S.lamEq (φ₀ n)) (S.lamIneq (φ₀ n)) i).trans
      (hlam_bd (φ₀ n)))
  have hlamIneq_mem : ∀ n, S.lamIneq (φ₀ n) ∈ boxIneq := fun n j _ ↦
    ⟨((S.kkt (φ₀ n)).2.2.2.1 j).1,
      ((le_abs_self _).trans (abs_lamIneq_le_multSupNorm _ _ j)).trans (hlam_bd (φ₀ n))⟩
  obtain ⟨lamEqBar, _, φ₁, hφ₁_strict, hlamEq_lim⟩ := hboxEq_comp.isSeqCompact hlamEq_mem
  obtain ⟨lamIneqBar, hlamIneqBar_mem, φ₂, hφ₂_strict, hlamIneq_lim⟩ :=
    hboxIneq_comp.isSeqCompact (fun n ↦ hlamIneq_mem (φ₁ n))
  let φ : ℕ → ℕ := φ₀ ∘ φ₁ ∘ φ₂
  have hφ_strict : StrictMono φ := hφ₀_strict.comp (hφ₁_strict.comp hφ₂_strict)
  have hx_φ : Tendsto (S.x ∘ φ) atTop (𝓝 xBar) :=
    hx_φ₀.comp (hφ₁_strict.comp hφ₂_strict).tendsto_atTop
  have hd_φ : Tendsto (S.d ∘ φ) atTop (𝓝 0) := hd_lim.comp hφ_strict.tendsto_atTop
  have hlamEq_φ : Tendsto (S.lamEq ∘ φ) atTop (𝓝 lamEqBar) :=
    hlamEq_lim.comp hφ₂_strict.tendsto_atTop
  have hlamIneq_φ : Tendsto (S.lamIneq ∘ φ) atTop (𝓝 lamIneqBar) := hlamIneq_lim
  have hgrad_eq : ∀ i : ιEq,
      Tendsto (fun n ↦ ∇ (P.eqCon i) (S.x (φ n))) atTop (𝓝 (∇ (P.eqCon i) xBar)) := fun i ↦
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hc.eqCon_c1 i).continuous_fderiv (by norm_num))).continuousAt.tendsto.comp hx_φ
  have hgrad_ineq : ∀ j : ιIneq,
      Tendsto (fun n ↦ ∇ (P.ineqCon j) (S.x (φ n))) atTop (𝓝 (∇ (P.ineqCon j) xBar)) := fun j ↦
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hc.ineqCon_c1 j).continuous_fderiv (by norm_num))).continuousAt.tendsto.comp hx_φ
  let gBar : E := (∑ i : ιEq, lamEqBar i • ∇ (P.eqCon i) xBar) +
    (∑ j : ιIneq, lamIneqBar j • ∇ (P.ineqCon j) xBar)
  have hBd_lim : Tendsto (fun n ↦ S.B (φ n) (S.d (φ n))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ((S.B (φ n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb.B_bounded (φ n)) (norm_nonneg _)))
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hd_φ).const_mul hb.M_B)
  have hg_lim : Tendsto (fun n ↦ S.g (φ n)) atTop (𝓝 gBar) := by
    have hrhs : Tendsto (fun n ↦ -S.B (φ n) (S.d (φ n)) +
        ((∑ i : ιEq, S.lamEq (φ n) i • ∇ (P.eqCon i) (S.x (φ n))) +
          (∑ j : ιIneq, S.lamIneq (φ n) j • ∇ (P.ineqCon j) (S.x (φ n))))) atTop (𝓝 gBar) := by
      have h1 : Tendsto (fun n ↦ (∑ i : ιEq, S.lamEq (φ n) i • ∇ (P.eqCon i) (S.x (φ n))) +
          (∑ j : ιIneq, S.lamIneq (φ n) j • ∇ (P.ineqCon j) (S.x (φ n)))) atTop (𝓝 gBar) :=
        (tendsto_finset_sum' Finset.univ (fun i n ↦ S.lamEq (φ n) i • ∇ (P.eqCon i) (S.x (φ n)))
          (fun i ↦ lamEqBar i • ∇ (P.eqCon i) xBar) fun i _ ↦
          ((continuous_apply i).tendsto lamEqBar |>.comp hlamEq_φ).smul (hgrad_eq i)).add
          (tendsto_finset_sum' Finset.univ
            (fun j n ↦ S.lamIneq (φ n) j • ∇ (P.ineqCon j) (S.x (φ n)))
            (fun j ↦ lamIneqBar j • ∇ (P.ineqCon j) xBar) fun j _ ↦
            ((continuous_apply j).tendsto lamIneqBar |>.comp hlamIneq_φ).smul (hgrad_ineq j))
      simpa using hBd_lim.neg.add h1
    refine hrhs.congr fun n ↦ ?_
    have hs := (S.kkt (φ n)).1
    rw [sub_sub] at hs
    have heq := sub_eq_zero.1 hs
    calc -S.B (φ n) (S.d (φ n)) +
          ((∑ i, S.lamEq (φ n) i • ∇ (P.eqCon i) (S.x (φ n))) +
            (∑ j, S.lamIneq (φ n) j • ∇ (P.ineqCon j) (S.x (φ n))))
        = -S.B (φ n) (S.d (φ n)) + (S.g (φ n) + S.B (φ n) (S.d (φ n))) := by rw [heq]
      _ = S.g (φ n) := by abel
  have hgBar_mem : gBar ∈ clarkeGradSubdiff P.obj xBar :=
    mem_clarkeGradSubdiff_of_tendsto (hobj.locallyLipschitz_obj xBar (hobj.D_subset_O hxBar_D))
      hx_φ hg_lim (Eventually.of_forall fun n ↦ S.g_mem (φ n))
  have hslacks_φ : ∀ᶠ n in atTop, S.v (φ n) = 0 ∧ S.w (φ n) = 0 ∧ S.t (φ n) = 0 :=
    hφ_strict.tendsto_atTop hslacks_zero
  have hxBar_feas : P.IsFeasible xBar := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hcont : Tendsto (fun n ↦ P.eqCon i (S.x (φ n)) +
          ⟪∇ (P.eqCon i) (S.x (φ n)), S.d (φ n)⟫_ℝ) atTop (𝓝 (P.eqCon i xBar)) := by
        simpa using ((hc.eqCon_c1 i).continuous.continuousAt.tendsto.comp hx_φ).add
          ((hgrad_eq i).inner hd_φ)
      have hev : ∀ᶠ n in atTop, P.eqCon i (S.x (φ n)) +
          ⟪∇ (P.eqCon i) (S.x (φ n)), S.d (φ n)⟫_ℝ = 0 := by
        filter_upwards [hslacks_φ] with n ⟨hv0, hw0, _⟩
        have heqi := (S.kkt (φ n)).2.1 i
        rw [hv0, hw0] at heqi
        simpa using heqi
      exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · have hcont : Tendsto (fun n ↦ P.ineqCon j (S.x (φ n)) +
          ⟪∇ (P.ineqCon j) (S.x (φ n)), S.d (φ n)⟫_ℝ) atTop (𝓝 (P.ineqCon j xBar)) := by
        simpa using ((hc.ineqCon_c1 j).continuous.continuousAt.tendsto.comp hx_φ).add
          ((hgrad_ineq j).inner hd_φ)
      have hev : ∀ᶠ n in atTop, 0 ≤ P.ineqCon j (S.x (φ n)) +
          ⟪∇ (P.ineqCon j) (S.x (φ n)), S.d (φ n)⟫_ℝ := by
        filter_upwards [hslacks_φ] with n ⟨_, _, ht0⟩
        have hj := ((S.kkt (φ n)).2.2.2.1 j).2
        rw [ht0] at hj
        simpa using hj
      exact ge_of_tendsto hcont hev
  have hcomp_ineq : ∀ j : ιIneq, lamIneqBar j * P.ineqCon j xBar = 0 := fun j ↦ by
    have hcont : Tendsto (fun n ↦ S.lamIneq (φ n) j * (P.ineqCon j (S.x (φ n)) +
        ⟪∇ (P.ineqCon j) (S.x (φ n)), S.d (φ n)⟫_ℝ)) atTop
        (𝓝 (lamIneqBar j * P.ineqCon j xBar)) := by
      simpa using ((continuous_apply j).tendsto lamIneqBar |>.comp hlamIneq_φ).mul
        (((hc.ineqCon_c1 j).continuous.continuousAt.tendsto.comp hx_φ).add
          ((hgrad_ineq j).inner hd_φ))
    have hev : ∀ᶠ n in atTop, S.lamIneq (φ n) j * (P.ineqCon j (S.x (φ n)) +
        ⟪∇ (P.ineqCon j) (S.x (φ n)), S.d (φ n)⟫_ℝ) = 0 := by
      filter_upwards [hslacks_φ] with n ⟨_, _, ht0⟩
      have hj := (S.kkt (φ n)).2.2.1 j
      rw [ht0] at hj
      simpa using hj
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  refine ⟨φ, lamEqBar, lamIneqBar, hφ_strict, hx_φ, hlamEq_φ, hlamIneq_φ, ?_⟩
  refine ⟨⟨gBar, hgBar_mem, ?_⟩, hxBar_feas, hcomp_ineq, fun j ↦ (hlamIneqBar_mem j trivial).1⟩
  dsimp [gBar]; abel

/-- Global subsequential KKT convergence under `HasPaperPenaltyUpdate` (`thm:simp-KKT`). -/
theorem simp_KKT {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hupd : HasPaperPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar)
    {xBar : E} (hclus : MapClusterPt xBar atTop S.x) :
    ∃ (φ : ℕ → ℕ) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      StrictMono φ ∧ Tendsto (S.x ∘ φ) atTop (𝓝 xBar) ∧
      Tendsto (S.lamEq ∘ φ) atTop (𝓝 lamEqBar) ∧
      Tendsto (S.lamIneq ∘ φ) atTop (𝓝 lamIneqBar) ∧
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  obtain ⟨M_lam, _, hlam_bd⟩ :=
    exists_multSupNorm_bound_of_hasMFCQ hobj hc hb hAccumFeas hMFCQ
  obtain ⟨M_θ, hM_pos, hθ_bd, hθ_mono⟩ :=
    exists_theta_bound_of_paperPenaltyUpdate hupd hlam_bd
  obtain ⟨_, hd_lim⟩ :=
    tendsto_d_zero_of_theta_bddAbove_nondecreasing hobj hc hb hM_pos hθ_bd hθ_mono
  have hslacks := eventually_slacks_zero_of_paperPenaltyUpdate hupd hθ_bd hθ_mono
  exact isNonsmoothKKTPoint_of_clusterPt_of_d_lim hobj hc hb hlam_bd hd_lim hslacks hclus

/-- Global subsequential KKT convergence under `HasHysteresisPenaltyUpdate` (with finite
stabilization of `θ_k`). -/
theorem simp_KKT_of_hysteresisPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hupd : HasHysteresisPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar)
    {xBar : E} (hclus : MapClusterPt xBar atTop S.x) :
    ∃ (φ : ℕ → ℕ) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      StrictMono φ ∧ Tendsto (S.x ∘ φ) atTop (𝓝 xBar) ∧
      Tendsto (S.lamEq ∘ φ) atTop (𝓝 lamEqBar) ∧
      Tendsto (S.lamIneq ∘ φ) atTop (𝓝 lamIneqBar) ∧
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  obtain ⟨M_lam, _, hlam_bd⟩ :=
    exists_multSupNorm_bound_of_hasMFCQ hobj hc hb hAccumFeas hMFCQ
  obtain ⟨M_θ, k₀, _, _, hM_pos, hθ_mono, hθ_bd, hθ_eq⟩ :=
    theta_stabilizes_of_hysteresisPenaltyUpdate hupd hlam_bd
  obtain ⟨_, hd_lim⟩ :=
    tendsto_d_zero_of_theta_bddAbove_nondecreasing hobj hc hb hM_pos hθ_bd hθ_mono
  have hslacks : ∀ᶠ k in atTop, S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 :=
    eventually_atTop.2 ⟨k₀, eventually_slacks_zero_of_hysteresisPenaltyUpdate hupd hθ_eq⟩
  exact isNonsmoothKKTPoint_of_clusterPt_of_d_lim hobj hc hb hlam_bd hd_lim hslacks hclus

/-- Every bounded SQP trace (`HasBoundedSQPIterates`) on compact `D` possesses at least one
accumulation point `xBar ∈ D`. -/
theorem exists_clusterPt_SQPIteration {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) :
    ∃ xBar ∈ D, MapClusterPt xBar atTop S.x := by
  obtain ⟨xBar, hxBar_D, φ, hφ_strict, hx_lim⟩ := hobj.isCompact_D.isSeqCompact hb.x_mem
  exact ⟨xBar, hxBar_D, mapClusterPt_of_tendsto_strictMono hφ_strict hx_lim⟩

end GlobalLemmas

end

end Papers.arxiv_2310_19286
