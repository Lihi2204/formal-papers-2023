module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.Defs
public import Papers.arxiv_2312_06508.TimeVaryingAsync

/-!
# Adaptive-Step Asynchronous Prox-DGD Definitions and Step Conditions

Defines the adaptive-step Prox-DGD updates, step-size conditions, and rate from
`arxiv.tex`:
- Literal `\eqref{eq:adapt_DGDxiupdate}` (`adaptProxDgdLiteralBlockStep`,
  `asyncAdaptProxDgdLiteralIter`) and repaired `\prox_{\gamma_i \alpha h_i}`
  (`adaptProxDgdBlockStep`, `asyncAdaptProxDgdIter`), with coincidence at $h_i \equiv 0$
  (`adaptProxDgdBlockStep_zeroReg`, `asyncAdaptProxDgdLiteralIter_eq_of_zero_reg`).
- Local secant Lipschitz ratio `localSecantLip`, adaptive step conditions
  (`adaptStepCond`, `adaptStepCondCleared`), step upper bound (`adaptStepCond_step_bound`),
  and adaptive contraction factor `adaptStepRate`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace NNReal

section AdaptiveDefs
variable {n d : ℕ}

private lemma proximalMap_zero_const {E : Type*} [NormedAddCommGroup E]
    (τ : ℝ≥0) (u : E) : TauCeti.proximalMap (fun _ : E ↦ (0 : EReal)) τ u = u := by
  rw [TauCeti.proximalMap_def]; split_ifs with hne
  · have hm := (TauCeti.mem_moreauYosidaResolvent_iff.mp hne.some_mem).2 u (by simp)
    simp only [edist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero] at hm
    by_contra hne_u
    have hne0 : edist u hne.some ^ 2 ≠ 0 := pow_ne_zero 2 (edist_pos.mpr (Ne.symm hne_u)).ne'
    rcases eq_or_ne τ 0 with rfl | hτ
    · rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero hne0, EReal.coe_ennreal_top, zero_add] at hm
      exact not_le_of_gt (EReal.coe_lt_top (0 : ℝ)) hm
    · exact not_le_of_gt (EReal.coe_ennreal_pos.mpr
          (ENNReal.div_pos hne0 (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)))
        (by rwa [zero_add] at hm)
  · rfl

/-- Literal block step `\eqref{eq:adapt_DGDxiupdate}` (`arxiv.tex:763`) with
`\prox_{\alpha h_i}`. -/
noncomputable def adaptProxDgdLiteralBlockStep (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (γ : Fin n → ℝ) (z : NetState n d) : NetState n d :=
  WithLp.toLp 2 fun i ↦ TauCeti.proximalMap (h i) (Real.toNNReal α)
    (z i + γ i • ((mixOp W z) i - α • gradient (f i) (z i) - z i))

@[simp] theorem adaptProxDgdLiteralBlockStep_apply (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (γ : Fin n → ℝ) (z : NetState n d) (i : Fin n) :
    adaptProxDgdLiteralBlockStep W α f h γ z i = TauCeti.proximalMap (h i) (Real.toNNReal α)
      (z i + γ i • ((mixOp W z) i - α • gradient (f i) (z i) - z i)) := by
  unfold adaptProxDgdLiteralBlockStep; rfl

/-- Repaired block step `\prox_{\gamma_i \alpha h_i}` (`arxiv.tex:1742-1743`). -/
noncomputable def adaptProxDgdBlockStep (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (γ : Fin n → ℝ) (z : NetState n d) : NetState n d :=
  WithLp.toLp 2 fun i ↦ TauCeti.proximalMap (h i) (Real.toNNReal (γ i * α))
    (z i + γ i • ((mixOp W z) i - α • gradient (f i) (z i) - z i))

@[simp] theorem adaptProxDgdBlockStep_apply (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (γ : Fin n → ℝ) (z : NetState n d) (i : Fin n) :
    adaptProxDgdBlockStep W α f h γ z i = TauCeti.proximalMap (h i) (Real.toNNReal (γ i * α))
      (z i + γ i • ((mixOp W z) i - α • gradient (f i) (z i) - z i)) := by
  unfold adaptProxDgdBlockStep; rfl

/-- When $h_i \equiv 0$, the repaired and literal adaptive block steps coincide. -/
theorem adaptProxDgdBlockStep_zeroReg (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) :
    adaptProxDgdBlockStep W α f (fun _ _ ↦ 0) =
      adaptProxDgdLiteralBlockStep W α f (fun _ _ ↦ 0) := by
  funext γ z; exact PiLp.ext fun i ↦ by
    simp only [adaptProxDgdBlockStep_apply, adaptProxDgdLiteralBlockStep_apply,
      proximalMap_zero_const]

/-- Single-step block map `adaptStepMap W α f h γ m` used in `asyncAdaptProxDgdIter`. -/
noncomputable def adaptStepMap (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) (γ : Fin n → ℕ → ℝ)
    (m : ℕ) (u : Fin n → LocalSpace d) : Fin n → LocalSpace d :=
  WithLp.ofLp (adaptProxDgdBlockStep W α f h (fun i ↦ γ i m) (WithLp.toLp 2 u))

theorem adaptStepMap_def (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) (γ : Fin n → ℕ → ℝ)
    (m : ℕ) (u : Fin n → LocalSpace d) :
    adaptStepMap W α f h γ m u =
      WithLp.ofLp (adaptProxDgdBlockStep W α f h (fun i ↦ γ i m) (WithLp.toLp 2 u)) := by
  unfold adaptStepMap; rfl

/-- Literal single-step block map used in `asyncAdaptProxDgdLiteralIter`. -/
noncomputable def adaptLiteralStepMap (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) (γ : Fin n → ℕ → ℝ)
    (m : ℕ) (u : Fin n → LocalSpace d) : Fin n → LocalSpace d :=
  WithLp.ofLp (adaptProxDgdLiteralBlockStep W α f h (fun i ↦ γ i m) (WithLp.toLp 2 u))

section IterDefs
variable (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
  (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) (K : Fin n → Set ℕ)
  (s : Fin n → Fin n → ℕ → ℕ) (γ : Fin n → ℕ → ℝ) (x₀ : NetState n d)

/-- Trajectory generated by the literal adaptive-step update `\eqref{eq:adapt_DGDxiupdate}`. -/
noncomputable def asyncAdaptProxDgdLiteralIter (k : ℕ) : NetState n d :=
  WithLp.toLp 2 (asyncIterTV (adaptLiteralStepMap W α f h γ) K (effTimestamp G s)
    (WithLp.ofLp x₀) k)

@[simp] theorem asyncAdaptProxDgdLiteralIter_zero :
    asyncAdaptProxDgdLiteralIter G W α f h K s γ x₀ 0 = x₀ := by
  unfold asyncAdaptProxDgdLiteralIter; rw [asyncIterTV_zero]

theorem asyncAdaptProxDgdLiteralIter_succ_of_notMem {k : ℕ} {i : Fin n} (hk : k ∉ K i) :
    asyncAdaptProxDgdLiteralIter G W α f h K s γ x₀ (k + 1) i =
      asyncAdaptProxDgdLiteralIter G W α f h K s γ x₀ k i := by
  unfold asyncAdaptProxDgdLiteralIter
  exact asyncIterTV_succ_of_notMem (adaptLiteralStepMap W α f h γ) K (effTimestamp G s)
    (WithLp.ofLp x₀) hk

/-- Asynchronous trajectory for the repaired adaptive-step Prox-DGD update. -/
noncomputable def asyncAdaptProxDgdIter (k : ℕ) : NetState n d :=
  WithLp.toLp 2 (asyncIterTV (adaptStepMap W α f h γ) K (effTimestamp G s) (WithLp.ofLp x₀) k)

theorem asyncAdaptProxDgdIter_ofLp (k : ℕ) :
    WithLp.ofLp (asyncAdaptProxDgdIter G W α f h K s γ x₀ k) =
      asyncIterTV (adaptStepMap W α f h γ) K (effTimestamp G s) (WithLp.ofLp x₀) k := by
  unfold asyncAdaptProxDgdIter; rfl

theorem asyncAdaptProxDgdIter_ofLp_apply (k : ℕ) (j : Fin n) :
    asyncIterTV (adaptStepMap W α f h γ) K (effTimestamp G s) (WithLp.ofLp x₀) k j =
      asyncAdaptProxDgdIter G W α f h K s γ x₀ k j :=
  congrFun (asyncAdaptProxDgdIter_ofLp G W α f h K s γ x₀ k).symm j

@[simp] theorem asyncAdaptProxDgdIter_zero : asyncAdaptProxDgdIter G W α f h K s γ x₀ 0 = x₀ := by
  unfold asyncAdaptProxDgdIter; rw [asyncIterTV_zero]

theorem asyncAdaptProxDgdIter_succ_of_notMem {k : ℕ} {i : Fin n} (hk : k ∉ K i) :
    asyncAdaptProxDgdIter G W α f h K s γ x₀ (k + 1) i =
      asyncAdaptProxDgdIter G W α f h K s γ x₀ k i := by
  unfold asyncAdaptProxDgdIter
  exact asyncIterTV_succ_of_notMem (adaptStepMap W α f h γ) K (effTimestamp G s) (WithLp.ofLp x₀) hk

end IterDefs

theorem asyncAdaptProxDgdLiteralIter_succ_of_mem {G : SimpleGraph (Fin n)}
    (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (h : Fin n → LocalSpace d → EReal) {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s)) (γ : Fin n → ℕ → ℝ)
    (x₀ : NetState n d) {k : ℕ} {i : Fin n} (hk : k ∈ K i) :
    asyncAdaptProxDgdLiteralIter G W α f h K s γ x₀ (k + 1) i =
      adaptProxDgdLiteralBlockStep W α f h (fun r ↦ γ r k) (WithLp.toLp 2 fun j ↦
        asyncAdaptProxDgdLiteralIter G W α f h K s γ x₀ (effTimestamp G s i j k) j) i := by
  unfold asyncAdaptProxDgdLiteralIter
  exact asyncIterTV_succ_of_mem (adaptLiteralStepMap W α f h γ) K (effTimestamp G s)
    (WithLp.ofLp x₀) hk (fun j ↦ (Optimization.isCausalSchedule_iff.mp hCausal) i j k hk)

theorem asyncAdaptProxDgdIter_succ_of_mem {G : SimpleGraph (Fin n)} (W : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s)) (γ : Fin n → ℕ → ℝ)
    (x₀ : NetState n d) {k : ℕ} {i : Fin n} (hk : k ∈ K i) :
    asyncAdaptProxDgdIter G W α f h K s γ x₀ (k + 1) i = adaptProxDgdBlockStep W α f h
      (fun r ↦ γ r k) (WithLp.toLp 2 fun j ↦
        asyncAdaptProxDgdIter G W α f h K s γ x₀ (effTimestamp G s i j k) j) i := by
  unfold asyncAdaptProxDgdIter
  exact asyncIterTV_succ_of_mem (adaptStepMap W α f h γ) K (effTimestamp G s) (WithLp.ofLp x₀) hk
    (fun j ↦ (Optimization.isCausalSchedule_iff.mp hCausal) i j k hk)

/-- When $h_i \equiv 0$, `\eqref{eq:adapt_DGDxiupdate}` and the repaired update coincide. -/
theorem asyncAdaptProxDgdLiteralIter_eq_of_zero_reg (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (K : Fin n → Set ℕ) (s : Fin n → Fin n → ℕ → ℕ) (γ : Fin n → ℕ → ℝ)
    (x₀ : NetState n d) : asyncAdaptProxDgdLiteralIter G W α f (fun _ _ ↦ 0) K s γ x₀ =
      asyncAdaptProxDgdIter G W α f (fun _ _ ↦ 0) K s γ x₀ := by
  have hstep : ∀ m u, adaptLiteralStepMap W α f (fun _ _ ↦ 0) γ m u =
      adaptStepMap W α f (fun _ _ ↦ 0) γ m u := fun m u ↦ funext fun i ↦ by
    simp only [adaptLiteralStepMap, adaptStepMap, adaptProxDgdLiteralBlockStep_apply,
      adaptProxDgdBlockStep_apply, proximalMap_zero_const]
  have hiter : ∀ k, asyncIterTV (adaptLiteralStepMap W α f (fun _ _ ↦ 0) γ) K
        (effTimestamp G s) (WithLp.ofLp x₀) k =
      asyncIterTV (adaptStepMap W α f (fun _ _ ↦ 0) γ) K (effTimestamp G s) (WithLp.ofLp x₀) k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · rw [asyncIterTV_zero, asyncIterTV_zero]
      · refine funext fun i ↦ ?_; rw [asyncIterTV_def, asyncIterTV_def]; dsimp only; split_ifs
        · have heq : (fun j ↦ asyncIterTV (adaptLiteralStepMap W α f (fun _ _ ↦ 0) γ) K
              (effTimestamp G s) (WithLp.ofLp x₀) (min (effTimestamp G s i j m) m) j) =
              (fun j ↦ asyncIterTV (adaptStepMap W α f (fun _ _ ↦ 0) γ) K (effTimestamp G s)
              (WithLp.ofLp x₀) (min (effTimestamp G s i j m) m) j) :=
            funext fun j ↦ congrFun (ih _ (Nat.lt_succ_of_le (min_le_right _ _))) j
          rw [heq, hstep]
        · exact congrFun (ih m (Nat.lt_succ_self m)) i
  ext k i; unfold asyncAdaptProxDgdLiteralIter asyncAdaptProxDgdIter; rw [hiter k]

/-- Local secant Lipschitz ratio
$L_i^k = \langle \nabla f_i(v) - \nabla f_i(u), v - u \rangle / \|v - u\|^2$ (`0` if `u = v`). -/
noncomputable def localSecantLip (f : Fin n → LocalSpace d → ℝ) (i : Fin n)
    (u v : LocalSpace d) : ℝ := ⟪gradient (f i) v - gradient (f i) u, v - u⟫_ℝ / ‖v - u‖ ^ 2

theorem localSecantLip_def (f : Fin n → LocalSpace d → ℝ) (i : Fin n)
    (u v : LocalSpace d) :
    localSecantLip f i u v = ⟪gradient (f i) v - gradient (f i) u, v - u⟫_ℝ / ‖v - u‖ ^ 2 := by
  unfold localSecantLip; rfl

/-- Adaptive step-size condition `\eqref{eq:adapt_step}` (`arxiv.tex:769`). -/
def adaptStepCond (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (K : Fin n → Set ℕ) (γ : Fin n → ℕ → ℝ) (x : ℕ → NetState n d) : Prop :=
  ∀ i k, k ∈ K i →
    0 < γ i k ∧ γ i k ≤ 1 / (2 * α * localSecantLip f i (x k i) (x (k + 1) i) + 1 - W i i)

@[simp] theorem adaptStepCond_iff {W : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    {f : Fin n → LocalSpace d → ℝ} {K : Fin n → Set ℕ} {γ : Fin n → ℕ → ℝ}
    {x : ℕ → NetState n d} : adaptStepCond W α f K γ x ↔ ∀ i k, k ∈ K i →
      0 < γ i k ∧ γ i k ≤ 1 / (2 * α * localSecantLip f i (x k i) (x (k + 1) i) + 1 - W i i) :=
  Iff.rfl

/-- Denominator-cleared adaptive step-size condition (`arxiv.tex:1753-1757`). -/
def adaptStepCondCleared (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (K : Fin n → Set ℕ) (γ : Fin n → ℕ → ℝ) (x : ℕ → NetState n d) : Prop :=
  ∀ i k, k ∈ K i → 0 < γ i k ∧
    γ i k * (2 * α * ⟪gradient (f i) (x (k + 1) i) - gradient (f i) (x k i),
        x (k + 1) i - x k i⟫_ℝ + (1 - W i i) * ‖x (k + 1) i - x k i‖ ^ 2) ≤
      ‖x (k + 1) i - x k i‖ ^ 2

@[simp] theorem adaptStepCondCleared_iff {W : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    {f : Fin n → LocalSpace d → ℝ} {K : Fin n → Set ℕ} {γ : Fin n → ℕ → ℝ}
    {x : ℕ → NetState n d} : adaptStepCondCleared W α f K γ x ↔ ∀ i k, k ∈ K i → 0 < γ i k ∧
      γ i k * (2 * α * ⟪gradient (f i) (x (k + 1) i) - gradient (f i) (x k i),
          x (k + 1) i - x k i⟫_ℝ + (1 - W i i) * ‖x (k + 1) i - x k i‖ ^ 2) ≤
        ‖x (k + 1) i - x k i‖ ^ 2 := Iff.rfl

private lemma localSecantLip_nonneg {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hp : AsmProb f h L)
    (i : Fin n) (u v : LocalSpace d) : 0 ≤ localSecantLip f i u v :=
  div_nonneg ((convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    fun z _ ↦ hp.f_hasGradientAt i z).mp (hp.f_convex i) u (Set.mem_univ _) v (Set.mem_univ _))
    (sq_nonneg _)

/-- Every step size satisfying `adaptStepCond` fulfills `γ i k * (1 - W i i) ≤ 1`. -/
theorem adaptStepCond_step_bound (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) {K : Fin n → Set ℕ} {γ : Fin n → ℕ → ℝ} {x : ℕ → NetState n d}
    (hCond : adaptStepCond W α f K γ x) : ∀ i k, k ∈ K i → γ i k * (1 - W i i) ≤ 1 := fun i k hk ↦
  (le_div_iff₀ (sub_pos.mpr (hW.diag_lt_one hn hG i))).mp ((hCond i k hk).2.trans
    (one_div_le_one_div_of_le (sub_pos.mpr (hW.diag_lt_one hn hG i))
      (by linarith [mul_nonneg hα.le (localSecantLip_nonneg hp i (x k i) (x (k + 1) i))])))

/-- `adaptStepCond` implies `adaptStepCondCleared`. -/
theorem adaptStepCondCleared_of_adaptStepCond (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {α : ℝ}
    (hα : 0 < α) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {K : Fin n → Set ℕ} {γ : Fin n → ℕ → ℝ}
    {x : ℕ → NetState n d} (hCond : adaptStepCond W α f K γ x) :
    adaptStepCondCleared W α f K γ x := fun i k hk ↦ by
  refine ⟨(hCond i k hk).1, ?_⟩
  by_cases hdiff : x (k + 1) i - x k i = 0
  · simp [hdiff]
  have hnsq_pos : 0 < ‖x (k + 1) i - x k i‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdiff)
  have hw_pos : 0 < 1 - W i i := sub_pos.mpr (hW.diag_lt_one hn hG i)
  have hden_pos : 0 < 2 * α * localSecantLip f i (x k i) (x (k + 1) i) + 1 - W i i := by
    linarith [mul_nonneg hα.le (localSecantLip_nonneg hp i (x k i) (x (k + 1) i))]
  have hprod := mul_le_mul_of_nonneg_right ((le_div_iff₀ hden_pos).mp (hCond i k hk).2) hnsq_pos.le
  rw [one_mul, mul_assoc] at hprod
  refine le_trans (le_of_eq ?_) hprod; congr 1
  unfold localSecantLip; field_simp [hnsq_pos.ne']; ring

/-- Adaptive-step rate $\sqrt{1 / (1 + \alpha \min_i (\gamma_i^{\min} \mu_i))}$. -/
noncomputable def adaptStepRate [NeZero n] (α : ℝ) (γmin μ : Fin n → ℝ) : ℝ :=
  Real.sqrt (1 / (1 + α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ γmin i * μ i))

theorem adaptStepRate_def [NeZero n] (α : ℝ) (γmin μ : Fin n → ℝ) : adaptStepRate α γmin μ =
    Real.sqrt (1 / (1 + α * Finset.univ.inf' Finset.univ_nonempty fun i ↦ γmin i * μ i)) := by
  unfold adaptStepRate; rfl

theorem adaptStepRate_nonneg [NeZero n] (α : ℝ) (γmin μ : Fin n → ℝ) :
    0 ≤ adaptStepRate α γmin μ := by unfold adaptStepRate; exact Real.sqrt_nonneg _

theorem adaptStepRate_lt_one [NeZero n] {α : ℝ} (hα : 0 < α) {γmin μ : Fin n → ℝ}
    (hγ : ∀ i, 0 < γmin i) (hμ : ∀ i, 0 < μ i) : adaptStepRate α γmin μ < 1 := by
  rw [adaptStepRate_def, Real.sqrt_lt' one_pos, one_pow]
  have hinf := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ mul_pos (hγ i) (hμ i)
  exact (div_lt_one (by positivity)).mpr (by linarith [mul_pos hα hinf])

end AdaptiveDefs

end Papers.arxiv_2312_06508
