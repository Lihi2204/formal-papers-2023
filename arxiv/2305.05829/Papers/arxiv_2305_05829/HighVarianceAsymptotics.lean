module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, "Constant Approximation for
   Network Revenue Management with Markovian-Correlated Customer Arrivals", arXiv:2305.05829
   (v1), https://arxiv.org/abs/2305.05829v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_05829.HighVarianceLP

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asymptotic Optimality of the ADP Upper Bound under High-Variance Arrivals

This module formalizes Section 3.1 (`sec:OtherUB`, `prop:tightUB`) and the open-loop lower bound
and Cauchy–Schwarz estimate from Appendix B (`sec:pf3`) of Jiashuo Jiang's *"Constant
Approximation for Network Revenue Management with Markovian-Correlated Customer Arrivals"*
(`arXiv:2305.05829v1`) under standard Lean axioms (continuing
`Papers/arxiv_2305_05829/HighVarianceLP.lean`):

1. **Capacity-gated open-loop policy (`hvOpenLoopPolicy`)**: coupling to independent Bernoulli
   steps `coupledPrefixPMF` and trajectory gating `gatePrefix`.
2. **Cauchy–Schwarz lower bound (`ufLPVal_sub_le_optReward`)**:
   `V^{UF} - R_max ∑_i P(D > ⌊C_i⌋)(√C_i + 1) ≤ OPT`.
3. **Proposition 1 (`prop_tightUB`) and witness (`hvScaleWitness_satisfies_prop_tightUB`)**:
   `Asymptotics.IsBigO` asymptotic optimality `1 - OPT / LP(ADP) = O(1 / √(min_i C_i))`.
-/

public section

open Filter Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_05829

/-! ### 4. Open-Loop Lower Bound, Cauchy–Schwarz Estimate, and `prop:tightUB` -/

section AsymptoticTightness

private lemma sum_pi_prod_mul_one {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    {w : ι → β → ℝ} (hw : ∀ t, ∑ b : β, w t b = 1) (t₀ : ι) (f : β → ℝ) :
    ∑ u : ι → β, (∏ t : ι, w t (u t)) * f (u t₀) = ∑ b : β, w t₀ b * f b := by
  let g : ι → β → ℝ := fun t b ↦ if t = t₀ then w t b * f b else w t b
  have hrew : ∀ u : ι → β, (∏ t : ι, w t (u t)) * f (u t₀) = ∏ t : ι, g t (u t) := fun u ↦ by
    have hrest : (∏ t ∈ univ.erase t₀, w t (u t)) = ∏ t ∈ univ.erase t₀, g t (u t) :=
      prod_congr rfl fun t ht ↦ by simp [g, (mem_erase.mp ht).1]
    rw [← mul_prod_erase univ (fun t ↦ w t (u t)) (mem_univ t₀),
      ← mul_prod_erase univ (fun t ↦ g t (u t)) (mem_univ t₀), hrest]; simp [g]; ring
  have hr : (∏ t ∈ univ.erase t₀, ∑ b, g t b) = 1 := prod_eq_one fun t ht ↦ by
    simp only [g, (mem_erase.mp ht).1, ↓reduceIte]; exact hw t
  simp_rw [hrew, ← Fintype.prod_sum g,
    ← mul_prod_erase univ (fun t ↦ ∑ b, g t b) (mem_univ t₀), hr, mul_one]; simp [g]
private lemma sum_pi_prod_mul_two {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    {w : ι → β → ℝ} (hw : ∀ t, ∑ b : β, w t b = 1) {t₁ t₂ : ι} (hne : t₁ ≠ t₂) (f₁ f₂ : β → ℝ) :
    ∑ u : ι → β, (∏ t : ι, w t (u t)) * (f₁ (u t₁) * f₂ (u t₂)) =
      (∑ b : β, w t₁ b * f₁ b) * (∑ b : β, w t₂ b * f₂ b) := by
  let g : ι → β → ℝ := fun t b ↦
    if t = t₁ then w t b * f₁ b else if t = t₂ then w t b * f₂ b else w t b
  have hm₂ : t₂ ∈ univ.erase t₁ := mem_erase.mpr ⟨hne.symm, mem_univ t₂⟩
  have hrew : ∀ u : ι → β, (∏ t : ι, w t (u t)) * (f₁ (u t₁) * f₂ (u t₂)) =
      ∏ t : ι, g t (u t) := fun u ↦ by
    have hrest : (∏ t ∈ (univ.erase t₁).erase t₂, w t (u t)) =
        ∏ t ∈ (univ.erase t₁).erase t₂, g t (u t) := prod_congr rfl fun t ht ↦ by
      have ht2 := mem_erase.mp ht; simp [g, (mem_erase.mp ht2.2).1, ht2.1]
    rw [← mul_prod_erase univ (fun t ↦ w t (u t)) (mem_univ t₁),
      ← mul_prod_erase (univ.erase t₁) (fun t ↦ w t (u t)) hm₂,
      ← mul_prod_erase univ (fun t ↦ g t (u t)) (mem_univ t₁),
      ← mul_prod_erase (univ.erase t₁) (fun t ↦ g t (u t)) hm₂, hrest]
    simp [g, hne.symm]; ring
  have hr : (∏ t ∈ (univ.erase t₁).erase t₂, ∑ b, g t b) = 1 := prod_eq_one fun t ht ↦ by
    have ht2 := mem_erase.mp ht
    simp only [g, (mem_erase.mp ht2.2).1, ht2.1, ↓reduceIte]; exact hw t
  simp_rw [hrew, ← Fintype.prod_sum g, ← mul_prod_erase univ (fun t ↦ ∑ b, g t b) (mem_univ t₁),
    ← mul_prod_erase (univ.erase t₁) (fun t ↦ ∑ b, g t b) hm₂, hr, mul_one]; simp [g, hne.symm]

private def reqBool (hv : HVModel) (s : Fin (hv.n + 1)) (i : Fin hv.m) : Bool :=
  Fin.cases false (fun j ↦ hv.a j i) s
private lemma reqBool_zero (hv : HVModel) (i : Fin hv.m) : reqBool hv 0 i = false := by
  rw [reqBool, Fin.cases_zero]
private lemma reqBool_succ (hv : HVModel) (j : Fin hv.n) (i : Fin hv.m) :
    reqBool hv j.succ i = hv.a j i := by rw [reqBool, Fin.cases_succ]
private lemma reqVal_hvNRMInstance_eq (hv : HVModel) (s : Fin (hv.n + 1))
    (i : Fin (hvNRMInstance hv).m) : reqVal (hvNRMInstance hv) ((hvNRMInstance hv).typeOf s) i =
      if reqBool hv s (Fin.cast (hvNRMInstance_m hv) i) then 1 else 0 :=
  Fin.cases (by simp [reqVal_apply, hvNRMInstance_a_zero, reqBool_zero])
    (fun j ↦ by simp [reqVal_apply, hvNRMInstance_a_succ, reqBool_succ]) s

/-- Open-loop randomized acceptance probability `x_{t, j} / λ_{t, j}`. -/
noncomputable def openProb (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ) (t : Fin hv.T) :
    Fin (hv.n + 1) → ℝ := Fin.cases 0 fun j ↦
  @ite ℝ (hv.lam t.1 j = 0) (Classical.propDecidable _) 0 (x t j / hv.lam t.1 j)
lemma openProb_zero (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ) (t : Fin hv.T) :
    openProb hv x t 0 = 0 := by rw [openProb, Fin.cases_zero]
lemma openProb_succ (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ) (t : Fin hv.T) (j : Fin hv.n) :
    openProb hv x t j.succ =
      @ite ℝ (hv.lam t.1 j = 0) (Classical.propDecidable _) 0 (x t j / hv.lam t.1 j) := by
  rw [openProb, Fin.cases_succ]
lemma openProb_nonneg (hv : HVModel) {x : Fin hv.T → Fin hv.n → ℝ} (hx : IsUFFeasible hv x)
    (t : Fin hv.T) (s : Fin (hv.n + 1)) : 0 ≤ openProb hv x t s := by
  classical
  refine Fin.cases (by rw [openProb_zero]) (fun j ↦ ?_) s
  rw [openProb_succ]; split_ifs
  exacts [le_rfl, div_nonneg ((isUFFeasible_iff.mp hx).1 t j).1 (hv.hlam_nn t.1 j)]
lemma openProb_le_one (hv : HVModel) {x : Fin hv.T → Fin hv.n → ℝ} (hx : IsUFFeasible hv x)
    (t : Fin hv.T) (s : Fin (hv.n + 1)) : openProb hv x t s ≤ 1 := by
  classical
  refine Fin.cases (by rw [openProb_zero]; exact zero_le_one) (fun j ↦ ?_) s
  rw [openProb_succ]; split_ifs with h0
  exacts [zero_le_one, (div_le_one (lt_of_le_of_ne (hv.hlam_nn t.1 j)
    (Ne.symm h0))).mpr ((isUFFeasible_iff.mp hx).1 t j).2]
lemma lam_mul_openProb (hv : HVModel) {x : Fin hv.T → Fin hv.n → ℝ} (hx : IsUFFeasible hv x)
    (t : Fin hv.T) (j : Fin hv.n) : hv.lam t.1 j * openProb hv x t j.succ = x t j := by
  classical
  rw [openProb_succ]; split_ifs with h0
  exacts [by linarith [((isUFFeasible_iff.mp hx).1 t j).1, ((isUFFeasible_iff.mp hx).1 t j).2],
    mul_div_cancel₀ _ h0]

/-- Capacity-gated randomized open-loop online policy induced by a feasible `lp:UF` solution
`x`. -/
noncomputable def hvOpenLoopPolicy (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) : RandOnlinePolicy (hvNRMInstance hv) where
  prob t h d := if ht : t < hv.T then @ite ℝ (canServe (hvNRMInstance hv)
      (remCap (hvNRMInstance hv) (fun u ↦ h u.castSucc) d)
      ((hvNRMInstance hv).typeOf (h (Fin.last t)))) (Classical.propDecidable _)
    (openProb hv x ⟨t, ht⟩ (h (Fin.last t))) 0 else 0
  prob_nonneg t h d := by
    classical
    split_ifs <;> simp [openProb_nonneg hv hx]
  prob_le_one t h d := by
    classical
    split_ifs <;> simp [openProb_le_one hv hx]
  prob_eq_zero_of_not_canServe t ht h d hcs := by
    classical
    have ht' : t < hv.T := ht
    simp only [ht', ↓reduceDIte]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hcs
lemma hvOpenLoopPolicy_prob_of_lt (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) {t : ℕ} (ht : t < hv.T)
    (h : Fin (t + 1) → Fin (hv.n + 1)) (d : Fin t → Bool) :
    (hvOpenLoopPolicy hv x hx).prob t h d = @ite ℝ (canServe (hvNRMInstance hv)
      (remCap (hvNRMInstance hv) (fun u ↦ h u.castSucc) d) ((hvNRMInstance hv).typeOf
        (h (Fin.last t)))) (Classical.propDecidable _)
      (openProb hv x ⟨t, ht⟩ (h (Fin.last t))) 0 := by
  classical
  change (if ht' : t < hv.T then _ else 0) = _; split_ifs <;> rfl

private noncomputable def stepCoin (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) (t : ℕ) (s : Fin (hv.n + 1)) : PMF Bool :=
  boolPMF (if ht : t < hv.T then openProb hv x ⟨t, ht⟩ s else 0)
    (by by_cases ht : t < hv.T <;> simp [ht, openProb_nonneg hv hx])
    (by by_cases ht : t < hv.T <;> simp [ht, openProb_le_one hv hx])
private lemma stepCoin_eq_lt (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ) (hx : IsUFFeasible hv x)
    (t : Fin hv.T) (s : Fin (hv.n + 1)) : stepCoin hv x hx t.1 s =
      boolPMF (openProb hv x t s) (openProb_nonneg hv hx t s) (openProb_le_one hv hx t s) := by
  ext b; simp [stepCoin, t.2]
private lemma stepCoin_sum_toReal (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) (t : Fin hv.T) (s : Fin (hv.n + 1)) :
    ∑ b : Bool, (stepCoin hv x hx t.1 s b).toReal = 1 := PMF.sum_toReal_eq_one _
private lemma stepCoin_true (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) (t : Fin hv.T) (s : Fin (hv.n + 1)) :
    (stepCoin hv x hx t.1 s true).toReal = openProb hv x t s := by
  rw [stepCoin_eq_lt, boolPMF_true]

private noncomputable def coupledPrefixPMF (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) : (k : ℕ) → PMF ((Fin k → Fin (hv.n + 1)) × (Fin k → Bool))
  | 0 => PMF.pure (Fin.elim0, Fin.elim0)
  | 1 => (hvNRMInstance hv).initDist.bind fun s₀ ↦
      (stepCoin hv x hx 0 s₀).map fun b₀ ↦ ((fun _ ↦ s₀), (fun _ ↦ b₀))
  | k + 2 => (coupledPrefixPMF hv x hx (k + 1)).bind fun ⟨h, u⟩ ↦
      ((hvNRMInstance hv).trans k (h (Fin.last k))).bind fun s' ↦
        (stepCoin hv x hx (k + 1) s').map fun b' ↦ (Fin.snoc h s', Fin.snoc u b')
private noncomputable def gateStep (hv : HVModel) {k : ℕ} (h : Fin k → Fin (hv.n + 1))
    (d : Fin k → Bool) (s' : Fin (hv.n + 1)) (b' : Bool) : Bool :=
  @ite Bool (canServe (hvNRMInstance hv) (remCap (hvNRMInstance hv) h d)
    ((hvNRMInstance hv).typeOf s')) (Classical.propDecidable _) b' false
private noncomputable def gatePrefix (hv : HVModel) :
    (k : ℕ) → (Fin k → Fin (hv.n + 1)) → (Fin k → Bool) → (Fin k → Bool)
  | 0, _, _ => Fin.elim0
  | k + 1, h, u =>
    let d₀ := gatePrefix hv k (fun i ↦ h i.castSucc) (fun i ↦ u i.castSucc)
    Fin.snoc d₀ (gateStep hv (fun i ↦ h i.castSucc) d₀ (h (Fin.last k)) (u (Fin.last k)))
private lemma gatePrefix_succ (hv : HVModel) (k : ℕ) (h : Fin (k + 1) → Fin (hv.n + 1))
    (u : Fin (k + 1) → Bool) : gatePrefix hv (k + 1) h u =
      Fin.snoc (gatePrefix hv k (fun i ↦ h i.castSucc) (fun i ↦ u i.castSucc))
        (gateStep hv (fun i ↦ h i.castSucc) (gatePrefix hv k (fun i ↦ h i.castSucc)
          (fun i ↦ u i.castSucc)) (h (Fin.last k)) (u (Fin.last k))) := rfl
private lemma gatePrefix_snoc (hv : HVModel) {k : ℕ} (h : Fin k → Fin (hv.n + 1))
    (s' : Fin (hv.n + 1)) (u : Fin k → Bool) (b' : Bool) :
    gatePrefix hv (k + 1) (Fin.snoc h s') (Fin.snoc u b') =
      Fin.snoc (gatePrefix hv k h u) (gateStep hv h (gatePrefix hv k h u) s' b') := by
  rw [gatePrefix_succ]; simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma boolPMF_map_gateStep (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) {t : ℕ} (ht : t < hv.T)
    (h : Fin (t + 1) → Fin (hv.n + 1)) (d : Fin t → Bool) :
    (stepCoin hv x hx t (h (Fin.last t))).map
        (gateStep hv (fun u ↦ h u.castSucc) d (h (Fin.last t))) =
      boolPMF ((hvOpenLoopPolicy hv x hx).prob t h d)
        ((hvOpenLoopPolicy hv x hx).prob_nonneg t h d)
        ((hvOpenLoopPolicy hv x hx).prob_le_one t h d) := by
  classical
  rw [stepCoin_eq_lt hv x hx ⟨t, ht⟩]
  have hprob := hvOpenLoopPolicy_prob_of_lt hv x hx ht h d; ext b
  by_cases hcs : canServe (hvNRMInstance hv) (remCap (hvNRMInstance hv) (fun u ↦ h u.castSucc) d)
      ((hvNRMInstance hv).typeOf (h (Fin.last t)))
  · rw [show gateStep hv (fun u ↦ h u.castSucc) d (h (Fin.last t)) = id from
        funext fun _ ↦ by dsimp [gateStep]; split_ifs; rfl,
      PMF.map_id, boolPMF_apply, boolPMF_apply, hprob, ite_eq_left_iff.mpr fun hn ↦ absurd hcs hn]
  · rw [show gateStep hv (fun u ↦ h u.castSucc) d (h (Fin.last t)) =
        Function.const Bool false from funext fun _ ↦ by dsimp [gateStep]; split_ifs; rfl,
      PMF.map_const, PMF.pure_apply, boolPMF_apply, hprob,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy hcs]; cases b <;> simp

private lemma coupledPrefixPMF_map_gate (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) : ∀ k ≤ hv.T,
    (coupledPrefixPMF hv x hx k).map (fun p ↦ (p.1, gatePrefix hv k p.1 p.2)) =
      prefixPolicyJointPMF (hvNRMInstance hv) (hvOpenLoopPolicy hv x hx) k := by
  intro k; induction k with
  | zero => intro _; rw [coupledPrefixPMF.eq_def, prefixPolicyJointPMF_zero, PMF.pure_map]; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro hk; rw [coupledPrefixPMF.eq_def, prefixPolicyJointPMF_one, PMF.map_bind]
      refine congrArg _ (funext fun s₀ ↦ ?_)
      rw [PMF.map_comp, ← boolPMF_map_gateStep hv x hx hk (fun _ ↦ s₀) Fin.elim0, PMF.map_comp]
      congr 1
    | succ k =>
      intro hk; rw [coupledPrefixPMF.eq_def, prefixPolicyJointPMF_succ_succ, PMF.map_bind,
        ← ih (Nat.le_of_succ_le hk), PMF.bind_map]
      refine congrArg _ (funext fun ⟨h, u⟩ ↦ ?_)
      rw [PMF.map_bind]; refine congrArg _ (funext fun s' ↦ ?_)
      have hst := boolPMF_map_gateStep hv x hx hk (Fin.snoc h s') (gatePrefix hv (k + 1) h u)
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hst
      dsimp only; rw [PMF.map_comp, ← hst, PMF.map_comp]
      congr 1; funext b'; exact Prod.ext rfl (gatePrefix_snoc hv h s' u b')

private lemma pmf_map_inj_apply {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a fun x hx ↦ ite_eq_right_iff.mpr fun heq ↦
    absurd (hf heq.symm) hx, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
private lemma pmf_map_apply_eq_zero {α β : Type*} (p : PMF α) (f : α → β) (b : β)
    (hb : ∀ a, b ≠ f a) : (p.map f) b = 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_zero_iff]
  exact fun a ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (hb a)

private lemma coupledPrefixPMF_apply (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) : ∀ k (s : Fin k → Fin (hv.n + 1)) (u : Fin k → Bool),
    coupledPrefixPMF hv x hx k (s, u) =
      prefixPathPMF (hvNRMInstance hv) k s * ∏ t : Fin k, stepCoin hv x hx t.1 (s t) (u t) := by
  classical
  intro k; induction k with
  | zero =>
    intro s u; rw [Subsingleton.elim s Fin.elim0, Subsingleton.elim u Fin.elim0,
      coupledPrefixPMF.eq_def, prefixPathPMF_zero, Fin.prod_univ_zero, mul_one,
      PMF.pure_apply, PMF.pure_apply]; simp
  | succ k ih =>
    cases k with
    | zero =>
      intro s u; rw [coupledPrefixPMF.eq_def, prefixPathPMF_one_apply, Fin.prod_univ_one,
        Fin.val_zero, PMF.bind_apply]
      refine (tsum_eq_single (s 0) fun s₀ hs₀ ↦ by rw [pmf_map_apply_eq_zero _ _ _ fun _ heq ↦
        hs₀ (congrFun (Prod.ext_iff.mp heq).1 0).symm, mul_zero]).trans ?_
      conv_lhs => arg 2; rw [show (s, u) = (fun _ ↦ s 0, fun _ ↦ u 0) from Prod.ext
        (funext fun i ↦ by rw [Fin.fin_one_eq_zero i])
        (funext fun i ↦ by rw [Fin.fin_one_eq_zero i])]
      rw [pmf_map_inj_apply _ (fun _ _ h ↦ congrFun (Prod.ext_iff.mp h).2 0)]
    | succ k =>
      intro s u; rw [coupledPrefixPMF.eq_def, PMF.bind_apply]
      have hsingle : ∀ p : (Fin (k + 1) → Fin (hv.n + 1)) × (Fin (k + 1) → Bool),
          p ≠ (Fin.init s, Fin.init u) → (((hvNRMInstance hv).trans k (p.1 (Fin.last k))).bind
            fun s' ↦ (stepCoin hv x hx (k + 1) s').map
              fun b' ↦ (Fin.snoc p.1 s', Fin.snoc p.2 b')) (s, u) = 0 := by
        rintro ⟨h, d⟩ hne; rw [PMF.bind_apply, tsum_eq_zero_iff]
        refine fun s' ↦ mul_eq_zero.mpr (Or.inr (pmf_map_apply_eq_zero _ _ _ fun b' heq ↦ hne ?_))
        exact Prod.ext (funext fun i ↦ by simpa [Fin.snoc_castSucc, Fin.init] using
            (congrFun (Prod.ext_iff.mp heq).1 i.castSucc).symm)
          (funext fun i ↦ by simpa [Fin.snoc_castSucc, Fin.init] using
            (congrFun (Prod.ext_iff.mp heq).2 i.castSucc).symm)
      rw [tsum_eq_single (Fin.init s, Fin.init u) fun p hp ↦ by rw [hsingle p hp, mul_zero],
        ih (Fin.init s) (Fin.init u), prefixPathPMF_succ_succ_apply, Fin.prod_univ_castSucc
          (n := k + 1) (f := fun t : Fin (k + 2) ↦ stepCoin hv x hx t.1 (s t) (u t))]
      have hinner : (((hvNRMInstance hv).trans k (Fin.init s (Fin.last k))).bind fun s' ↦
            (stepCoin hv x hx (k + 1) s').map fun b' ↦
              (Fin.snoc (Fin.init s) s', Fin.snoc (Fin.init u) b')) (s, u) =
          (hvNRMInstance hv).trans k (s (Fin.last k).castSucc) (s (Fin.last (k + 1))) *
            stepCoin hv x hx (k + 1) (s (Fin.last (k + 1))) (u (Fin.last (k + 1))) := by
        rw [PMF.bind_apply, tsum_eq_single (s (Fin.last (k + 1))) fun s' hs' ↦ by
          rw [pmf_map_apply_eq_zero _ _ _ fun _ heq ↦ hs' (by simpa [Fin.snoc_last] using
            (congrFun (Prod.ext_iff.mp heq).1 (Fin.last (k + 1))).symm), mul_zero]]
        conv_lhs => arg 2; rw [show (s, u) = (Fin.snoc (Fin.init s) (s (Fin.last (k + 1))),
          Fin.snoc (Fin.init u) (u (Fin.last (k + 1)))) from
            Prod.ext (Fin.snoc_init_self s).symm (Fin.snoc_init_self u).symm]
        rw [pmf_map_inj_apply _ fun _ _ h ↦ by
          simpa [Fin.snoc_last] using congrFun (Prod.ext_iff.mp h).2 (Fin.last (k + 1))]; rfl
      rw [hinner]; simp only [Fin.init, Fin.val_castSucc, Fin.val_last]; ring

private lemma hv_pathPMF_eq (hv : HVModel) :
    pathPMF (hvNRMInstance hv) = prefixPathPMF (hvNRMInstance hv) hv.T := by rw [pathPMF_def]; rfl
private lemma hv_pathReward_eq (hv : HVModel) (s : Fin hv.T → Fin (hv.n + 1))
    (u : Fin hv.T → Bool) : pathReward (hvNRMInstance hv) s u =
      ∑ t : Fin hv.T, if u t then (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf (s t)) else 0 :=
  pathReward_def (hvNRMInstance hv) s u
private lemma coupledPrefixPMF_toReal (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) (s : Fin hv.T → Fin (hv.n + 1)) (u : Fin hv.T → Bool) :
    (coupledPrefixPMF hv x hx hv.T (s, u)).toReal = (pathPMF (hvNRMInstance hv) s).toReal *
      ∏ t : Fin hv.T, (stepCoin hv x hx t.1 (s t) (u t)).toReal := by
  rw [coupledPrefixPMF_apply, ENNReal.toReal_mul, hv_pathPMF_eq, ENNReal.toReal_prod]
  exact congrArg _ (prod_congr rfl fun _ _ ↦ rfl)
private lemma sum_toReal_map_fin {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    ∑ b : β, ((p.map g) b).toReal * f b = ∑ a : α, (p a).toReal * f (g a) := by
  classical
  simp only [PMF.map_apply, tsum_fintype]
  have hne : ∀ b : β, ∀ a ∈ (univ : Finset α), (if b = g a then p a else 0) ≠ ⊤ :=
    fun _ _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]
  simp_rw [ENNReal.toReal_sum (hne _), apply_ite ENNReal.toReal, ENNReal.toReal_zero,
    sum_mul, ite_mul, zero_mul]
  rw [sum_comm]; exact sum_congr rfl fun a _ ↦ by simp [sum_ite_eq']
private lemma expectedReward_hvOpenLoopPolicy (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) : expectedReward (hvNRMInstance hv) (hvOpenLoopPolicy hv x hx) =
      ∑ p : (Fin hv.T → Fin (hv.n + 1)) × (Fin hv.T → Bool),
        (coupledPrefixPMF hv x hx hv.T p).toReal *
          pathReward (hvNRMInstance hv) p.1 (gatePrefix hv hv.T p.1 p.2) := by
  have hexp : expectedReward (hvNRMInstance hv) (hvOpenLoopPolicy hv x hx) =
      ∑ p : (Fin hv.T → Fin (hv.n + 1)) × (Fin hv.T → Bool),
        (prefixPolicyJointPMF (hvNRMInstance hv) (hvOpenLoopPolicy hv x hx) hv.T p).toReal *
          pathReward (hvNRMInstance hv) p.1 p.2 := by
    rw [expectedReward_def, policyJointPMF_def]; rfl
  rw [hexp, ← coupledPrefixPMF_map_gate hv x hx hv.T le_rfl, sum_toReal_map_fin]

private lemma ufObj_eq_coupled_pathReward (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ)
    (hx : IsUFFeasible hv x) : ufObj hv x = ∑ p : (Fin hv.T → Fin (hv.n + 1)) × (Fin hv.T → Bool),
      (coupledPrefixPMF hv x hx hv.T p).toReal * pathReward (hvNRMInstance hv) p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  calc
    ufObj hv x = ∑ t : Fin hv.T, ∑ j : Fin hv.n,
        (arrivalProb hv t.1 * hv.lam t.1 j) * (openProb hv x t j.succ * hv.r j) := by
      rw [ufObj_def]; refine sum_congr rfl fun t _ ↦ sum_congr rfl fun j _ ↦ ?_
      rw [← lam_mul_openProb hv hx]; ring
    _ = ∑ t : Fin hv.T, ∑ s₀ : Fin (hv.n + 1), marginalProb (hvNRMInstance hv) t.1 s₀ *
        (openProb hv x t s₀ * (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf s₀)) :=
      sum_congr rfl fun t _ ↦ by
        rw [Fin.sum_univ_succ, openProb_zero, zero_mul, mul_zero, zero_add]
        exact sum_congr rfl fun j _ ↦ by rw [hv_marginalProb_succ, hvNRMInstance_r_succ]
    _ = ∑ t : Fin hv.T, ∑ s : Fin hv.T → Fin (hv.n + 1), (pathPMF (hvNRMInstance hv) s).toReal *
        (openProb hv x t (s t) * (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf (s t))) :=
      sum_congr rfl fun t _ ↦ by
        simp_rw [marginalProb_def, ← pathPMF_eval (hvNRMInstance hv) t]
        exact sum_toReal_map_fin (pathPMF (hvNRMInstance hv)) (fun s ↦ s t) _
    _ = ∑ s : Fin hv.T → Fin (hv.n + 1), ∑ u : Fin hv.T → Bool,
        (coupledPrefixPMF hv x hx hv.T (s, u)).toReal * pathReward (hvNRMInstance hv) s u := by
      rw [sum_comm]; refine sum_congr rfl fun s _ ↦ ?_
      have hstep : ∀ t : Fin hv.T, (pathPMF (hvNRMInstance hv) s).toReal *
          (openProb hv x t (s t) * (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf (s t))) =
          ∑ u : Fin hv.T → Bool, (pathPMF (hvNRMInstance hv) s).toReal *
            (∏ t', (stepCoin hv x hx t'.1 (s t') (u t')).toReal) *
            if u t then (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf (s t)) else 0 :=
          fun t ↦ by
        have hm := sum_pi_prod_mul_one (fun t' : Fin hv.T ↦ stepCoin_sum_toReal hv x hx t' (s t'))
          t (fun b ↦ if b then (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf (s t)) else 0)
        rw [Fintype.sum_bool, stepCoin_true] at hm
        simp only [↓reduceIte, Bool.false_eq_true, mul_zero, add_zero] at hm
        simp_rw [mul_assoc, ← mul_sum, hm]
      simp_rw [hstep]; rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_
      simp_rw [coupledPrefixPMF_toReal, hv_pathReward_eq, mul_sum]

private lemma gatePrefix_le (hv : HVModel) : ∀ k (h : Fin k → Fin (hv.n + 1)) (u : Fin k → Bool)
    (t : Fin k), gatePrefix hv k h u t = true → u t = true
  | 0, _, _, t, _ => Fin.elim0 t
  | k + 1, h, u, t, hgt => by
    classical
    rw [gatePrefix_succ] at hgt; revert hgt
    refine Fin.lastCases (fun hgt ↦ ?_) (fun v hgt ↦ ?_) t
    · rw [Fin.snoc_last] at hgt; dsimp [gateStep] at hgt; split_ifs at hgt; exact hgt
    · rw [Fin.snoc_castSucc] at hgt; exact gatePrefix_le hv k _ _ v hgt
private lemma gatePrefix_restrict (hv : HVModel) : ∀ k (h : Fin k → Fin (hv.n + 1))
    (u : Fin k → Bool) {m : ℕ} (hm : m ≤ k) (v : Fin m),
    gatePrefix hv m (fun w ↦ h ⟨w.1, lt_of_lt_of_le w.2 hm⟩)
      (fun w ↦ u ⟨w.1, lt_of_lt_of_le w.2 hm⟩) v =
      gatePrefix hv k h u ⟨v.1, lt_of_lt_of_le v.2 hm⟩
  | 0, _, _, _, hm, v => by obtain rfl := Nat.eq_zero_of_le_zero hm; exact Fin.elim0 v
  | k + 1, h, u, m, hm, v => by
    by_cases hlt : m ≤ k
    · have ihv := gatePrefix_restrict hv k (fun i : Fin k ↦ h i.castSucc)
        (fun i : Fin k ↦ u i.castSucc) hlt v
      rw [gatePrefix_succ, show (⟨v.1, lt_of_lt_of_le v.2 hm⟩ : Fin (k + 1)) =
        (⟨v.1, lt_of_lt_of_le v.2 hlt⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc]
      simpa [Fin.castSucc] using ihv
    · obtain rfl : m = k + 1 := by omega
      rfl
private def reqCount (hv : HVModel) (s : Fin hv.T → Fin (hv.n + 1)) (u : Fin hv.T → Bool)
    (i : Fin hv.m) : ℕ :=
  (univ.filter fun t : Fin hv.T ↦ u t = true ∧ reqBool hv (s t) i = true).card
private lemma gatePrefix_consumedCap_eq_card (hv : HVModel) (k : ℕ) (h : Fin k → Fin (hv.n + 1))
    (d : Fin k → Bool) (i : Fin (hvNRMInstance hv).m) : consumedCap (hvNRMInstance hv) h d i =
      ((univ.filter fun t : Fin k ↦
        d t = true ∧ reqBool hv (h t) (Fin.cast (hvNRMInstance_m hv) i) = true).card : ℝ) := by
  rw [consumedCap_def, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun t _ ↦ ?_; rw [reqVal_hvNRMInstance_eq]
  by_cases hdt : d t = true <;>
    by_cases hreq : reqBool hv (h t) (Fin.cast (hvNRMInstance_m hv) i) = true <;> simp [hdt, hreq]
private lemma gatePrefix_consumedCap_le (hv : HVModel) : ∀ k (h : Fin k → Fin (hv.n + 1))
    (u : Fin k → Bool) (i : Fin (hvNRMInstance hv).m),
    consumedCap (hvNRMInstance hv) h (gatePrefix hv k h u) i ≤ (hvNRMInstance hv).C i
  | 0, _, _, i => by rw [consumedCap_zero]; exact (hvNRMInstance hv).hC i
  | k + 1, h, u, i => by
    classical
    let h₀ : Fin k → Fin (hv.n + 1) := fun v ↦ h v.castSucc
    let u₀ : Fin k → Bool := fun v ↦ u v.castSucc
    have hsn : Fin.snoc h₀ (h (Fin.last k)) = h := Fin.snoc_init_self h
    have hlhs : consumedCap (hvNRMInstance hv) h (gatePrefix hv (k + 1) h u) i =
        consumedCap (hvNRMInstance hv) (Fin.snoc h₀ (h (Fin.last k)))
          (Fin.snoc (gatePrefix hv k h₀ u₀) (gateStep hv h₀ (gatePrefix hv k h₀ u₀)
            (h (Fin.last k)) (u (Fin.last k)))) i := by rw [gatePrefix_succ, hsn]
    rw [hlhs, consumedCap_snoc]
    by_cases hc : canServe (hvNRMInstance hv) (remCap (hvNRMInstance hv) h₀
        (gatePrefix hv k h₀ u₀)) ((hvNRMInstance hv).typeOf (h (Fin.last k))) ∧
        u (Fin.last k) = true
    · have hif : gateStep hv h₀ (gatePrefix hv k h₀ u₀) (h (Fin.last k)) (u (Fin.last k)) =
          true := by dsimp [gateStep]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc.1 hn, hc.2]
      have hci := (canServe_iff (hvNRMInstance hv)).mp hc.1 i
      rw [remCap_def] at hci; rw [hif]; simp only [↓reduceIte]
      linarith [gatePrefix_consumedCap_le hv k h₀ u₀ i]
    · have hif : gateStep hv h₀ (gatePrefix hv k h₀ u₀) (h (Fin.last k)) (u (Fin.last k)) =
          false := by
        dsimp [gateStep]; split_ifs with hcs
        exacts [Bool.eq_false_iff.mpr fun hu' ↦ hc ⟨hcs, hu'⟩, rfl]
      rw [hif]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact gatePrefix_consumedCap_le hv k h₀ u₀ i

private lemma pathReward_sub_gate_le (hv : HVModel) {R_max : ℝ} (hR0 : 0 ≤ R_max)
    (hR : ∀ j, hv.r j ≤ R_max) (s : Fin hv.T → Fin (hv.n + 1)) (u : Fin hv.T → Bool) :
    pathReward (hvNRMInstance hv) s u - pathReward (hvNRMInstance hv) s (gatePrefix hv hv.T s u) ≤
      R_max * ∑ i : Fin hv.m, ((reqCount hv s u i - ⌊hv.C i⌋₊ : ℕ) : ℝ) := by
  classical
  let g := gatePrefix hv hv.T s u; let dropped := univ.filter fun t ↦ u t = true ∧ g t = false
  have hrew : pathReward (hvNRMInstance hv) s u - pathReward (hvNRMInstance hv) s g =
      ∑ t ∈ dropped, (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf (s t)) := by
    simp only [hv_pathReward_eq, dropped, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun t _ ↦ ?_; by_cases hut : u t = true
    · by_cases hgt : g t = true <;> simp [hut, hgt]
    · have hgf : g t = false := Bool.eq_false_iff.mpr fun h ↦ hut (gatePrefix_le hv hv.T s u t h)
      simp [hut, hgf]
  have hrew_le : pathReward (hvNRMInstance hv) s u - pathReward (hvNRMInstance hv) s g ≤
      R_max * (dropped.card : ℝ) := by
    have hpt : ∀ s₀, (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf s₀) ≤ R_max := Fin.cases
      (by rw [hvNRMInstance_r_zero]; exact hR0) (fun j ↦ by rw [hvNRMInstance_r_succ]; exact hR j)
    rw [hrew]; exact (sum_le_sum fun t _ ↦ hpt (s t)).trans_eq (by simp [mul_comm])
  let G : Fin hv.m → Finset (Fin hv.T) :=
    fun i ↦ univ.filter fun t ↦ g t = true ∧ reqBool hv (s t) i = true
  let blocked : Fin hv.m → Finset (Fin hv.T) := fun i ↦ univ.filter fun t ↦
    u t = true ∧ g t = false ∧ reqBool hv (s t) i = true ∧ ⌊hv.C i⌋₊ ≤ (G i).card
  have hsub : dropped ⊆ univ.biUnion blocked := by
    intro t ht; obtain ⟨_, hut, hgf⟩ := mem_filter.mp ht
    let sPre : Fin t.1 → Fin (hv.n + 1) := fun v ↦ s ⟨v.1, v.2.trans t.2⟩
    let uPre : Fin t.1 → Bool := fun v ↦ u ⟨v.1, v.2.trans t.2⟩
    have hgt : g t = gateStep hv sPre (gatePrefix hv t.1 sPre uPre) (s t) (u t) := by
      rw [show g t = _ from (gatePrefix_restrict hv hv.T s u (Nat.succ_le_of_lt t.2)
        (Fin.last t.1)).symm, gatePrefix_succ, Fin.snoc_last]; rfl
    have hnot : ¬ canServe (hvNRMInstance hv) (remCap (hvNRMInstance hv) sPre
        (gatePrefix hv t.1 sPre uPre)) ((hvNRMInstance hv).typeOf (s t)) := fun hcs ↦ by
      have hgt' : g t = true := by rw [hgt]; dsimp [gateStep]; split_ifs; exact hut
      rw [hgf] at hgt'; cases hgt'
    rw [canServe_iff] at hnot; push Not at hnot; obtain ⟨i', hi'⟩ := hnot
    let i := Fin.cast (hvNRMInstance_m hv) i'
    have hreq : reqBool hv (s t) i = true := by
      by_contra hnf
      have hrem_nn : 0 ≤ remCap (hvNRMInstance hv) sPre (gatePrefix hv t.1 sPre uPre) i' := by
        rw [remCap_def, sub_nonneg]; exact gatePrefix_consumedCap_le hv t.1 _ _ i'
      rw [reqVal_hvNRMInstance_eq, Bool.eq_false_iff.mpr hnf] at hi'
      simp only [Bool.false_eq_true, ↓reduceIte] at hi'; linarith
    have hlt1 : hv.C i <
        consumedCap (hvNRMInstance hv) sPre (gatePrefix hv t.1 sPre uPre) i' + 1 := by
      rw [reqVal_hvNRMInstance_eq, hreq, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
        remCap_def] at hi'
      have hci : (hvNRMInstance hv).C i' = hv.C i := rfl; linarith
    rw [gatePrefix_consumedCap_eq_card,
      show Fin.cast (hvNRMInstance_m hv) i' = i from rfl] at hlt1
    have hcard_le : (univ.filter fun v : Fin t.1 ↦ gatePrefix hv t.1 sPre uPre v = true ∧
        reqBool hv (sPre v) i = true).card ≤ (G i).card :=
      card_le_card_of_injOn (fun v : Fin t.1 ↦ (⟨v.1, v.2.trans t.2⟩ : Fin hv.T))
        (fun v hv' ↦ mem_filter.mpr ⟨mem_univ _, by
          have hv2 := (mem_filter.mp hv').2
          rwa [← (gatePrefix_restrict hv hv.T s u t.2.le v).symm] at hv2⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    have hfl : ⌊hv.C i⌋₊ ≤ (G i).card := by
      have := (Nat.floor_lt (hv.hC i).le).mpr (by exact_mod_cast hlt1); omega
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hut, hgf, hreq, hfl⟩⟩
  have hnat : dropped.card ≤ ∑ i : Fin hv.m, (reqCount hv s u i - ⌊hv.C i⌋₊) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun i _ ↦ ?_))
    by_cases hne : (blocked i).Nonempty
    · obtain ⟨_, ht₀⟩ := hne
      have hfl : ⌊hv.C i⌋₊ ≤ (G i).card := (mem_filter.mp ht₀).2.2.2.2
      have hdisj : Disjoint (blocked i) (G i) := disjoint_left.mpr fun t htb htg ↦ by
        have hgf := (mem_filter.mp htb).2.2.1; have hgt := (mem_filter.mp htg).2.1
        rw [hgf] at hgt; cases hgt
      have hunion : blocked i ∪ G i ⊆
          univ.filter fun t : Fin hv.T ↦ u t = true ∧ reqBool hv (s t) i = true :=
        fun t ht ↦ mem_filter.mpr <| (mem_union.mp ht).elim
          (fun htb ↦ ⟨mem_univ _, (mem_filter.mp htb).2.1, (mem_filter.mp htb).2.2.2.1⟩)
          (fun htg ↦ ⟨mem_univ _, gatePrefix_le hv hv.T s u t (mem_filter.mp htg).2.1,
            (mem_filter.mp htg).2.2⟩)
      have hsum_le := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hunion)
      exact_mod_cast (by dsimp [reqCount]; omega :
        (blocked i).card ≤ reqCount hv s u i - ⌊hv.C i⌋₊)
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  exact hrew_le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hnat) hR0)

/-! #### 4c. Arrival-Length Decomposition and Cauchy–Schwarz Bound -/

private noncomputable def prefixWeight (hv : HVModel) (k d : ℕ) : ℝ :=
  if d = k then arrivalProb hv (k - 1) else if 1 ≤ d ∧ d < k then (hv.D d).toReal else 0
private lemma prefixWeight_nonneg (hv : HVModel) (k d : ℕ) : 0 ≤ prefixWeight hv k d := by
  dsimp [prefixWeight]; split_ifs; exacts [arrivalProb_nonneg hv _, ENNReal.toReal_nonneg, le_rfl]
private lemma sum_D_range_eq_fin (hv : HVModel) (k : ℕ) :
    ∑ d ∈ range (k + 1), (hv.D d).toReal = ∑ m : Fin k, (hv.D (m.1 + 1)).toReal := by
  rw [sum_range_succ', hv.hD0, ENNReal.toReal_zero, add_zero,
    ← Fin.sum_univ_eq_sum_range (fun m ↦ (hv.D (m + 1)).toReal) k]
private lemma prefixWeight_sum_eq_one (hv : HVModel) {T : ℕ} (hT : 0 < T) :
    ∑ m : Fin T, prefixWeight hv T (m.1 + 1) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'; rw [Fin.sum_univ_castSucc]
  have hcast : (∑ m : Fin k, prefixWeight hv (k + 1) (m.castSucc.1 + 1)) =
      ∑ m : Fin k, (hv.D (m.1 + 1)).toReal := sum_congr rfl fun m _ ↦ by
    rw [Fin.val_castSucc, prefixWeight, ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨Nat.succ_pos _, Nat.succ_lt_succ m.2⟩ hn]
  rw [hcast, show prefixWeight hv (k + 1) ((Fin.last k).1 + 1) = arrivalProb hv k by
    simp [prefixWeight], arrivalProb_def, sum_D_range_eq_fin]; ring
private lemma prefixWeight_tail_le (hv : HVModel) {T : ℕ} (hT : 0 < T) (k₀ : ℕ) :
    (∑ m : Fin T, if k₀ < m.1 + 1 then prefixWeight hv T (m.1 + 1) else 0) ≤
      1 - ∑ d ∈ range (k₀ + 1), (hv.D d).toReal := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'; rw [← arrivalProb_def]
  by_cases hlt : k₀ < k + 1
  · have hcompl : (∑ m : Fin (k + 1), if k₀ < m.1 + 1 then prefixWeight hv (k + 1) (m.1 + 1)
        else 0) + (∑ m : Fin (k + 1), if m.1 < k₀ then prefixWeight hv (k + 1) (m.1 + 1)
        else 0) = 1 := by
      rw [← sum_add_distrib, ← prefixWeight_sum_eq_one hv (Nat.succ_pos k)]
      exact sum_congr rfl fun m _ ↦ by
        by_cases hm : k₀ < m.1 + 1 <;> simp [hm, show ¬ m.1 < k₀ ↔ k₀ < m.1 + 1 by omega]
    let f : Fin k₀ → Fin (k + 1) := fun i ↦ ⟨i.1, lt_trans i.2 hlt⟩
    have himg : univ.image f = univ.filter (fun m : Fin (k + 1) ↦ m.1 < k₀) := by
      ext m; simp only [mem_image, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hm ↦ ⟨⟨m.1, hm⟩, Fin.ext rfl⟩⟩
    have hlow : (∑ m : Fin (k + 1), if m.1 < k₀ then prefixWeight hv (k + 1) (m.1 + 1) else 0) =
        ∑ d ∈ range (k₀ + 1), (hv.D d).toReal := by
      rw [← sum_filter, ← himg, sum_image (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)),
        sum_D_range_eq_fin]
      refine sum_congr rfl fun i _ ↦ ?_; dsimp only [f]
      rw [prefixWeight, ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr fun hn ↦ absurd ⟨by omega, by omega⟩ hn]
    linarith [(arrivalProb_def hv k₀).symm]
  · rw [sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun hk ↦
      absurd (lt_of_lt_of_le hk m.2) hlt]; exact arrivalProb_nonneg hv k₀

private def embedPrefix (hv : HVModel) (k d : ℕ) (j : Fin d → Fin hv.n) :
    Fin k → Fin (hv.n + 1) := fun t ↦ if ht : t.1 < d then (j ⟨t.1, ht⟩).succ else 0
private lemma embedPrefix_inj (hv : HVModel) (k : ℕ) : Function.Injective
    (fun p : Σ m : Fin k, (Fin (m.1 + 1) → Fin hv.n) ↦ embedPrefix hv k (p.1.1 + 1) p.2) := by
  rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq
  have hm : m₁ = m₂ := by
    ext; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · have ht := congrFun heq ⟨m₁.1 + 1, lt_of_le_of_lt hlt m₂.2⟩
      simp [embedPrefix, show m₁.1 + 1 < m₂.1 + 1 by omega] at ht
      exact Fin.succ_ne_zero _ ht.symm
    · have ht := congrFun heq ⟨m₂.1 + 1, lt_of_le_of_lt hlt m₁.2⟩
      simp [embedPrefix, show m₂.1 + 1 < m₁.1 + 1 by omega] at ht
  subst hm; congr 1; funext t; have ht := congrFun heq ⟨t.1, lt_of_lt_of_le t.2 m₁.2⟩
  simp only [embedPrefix, t.2, ↓reduceDIte] at ht; exact Fin.succ_injective _ ht
private lemma prefixPathPMF_embedPrefix (hv : HVModel) :
    ∀ k, 1 ≤ k → ∀ d, 1 ≤ d → d ≤ k → ∀ (j : Fin d → Fin hv.n),
      (prefixPathPMF (hvNRMInstance hv) k (embedPrefix hv k d j)).toReal =
        prefixWeight hv k d * ∏ t : Fin d, hv.lam t.1 (j t) := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro d _ _ j; obtain rfl : d = 1 := by omega
      rw [show embedPrefix hv 1 1 j = fun _ ↦ (j 0).succ by
          ext t; simp [embedPrefix, Fin.fin_one_eq_zero t],
        prefixPathPMF_one_apply, hvNRMInstance_initDist_succ, Fin.prod_univ_one]
      simp [prefixWeight, arrivalProb_zero]
    | succ k =>
      intro d hd1 hdk j; rw [prefixPathPMF_succ_succ_apply, ENNReal.toReal_mul]
      by_cases htop : d = k + 2
      · subst htop; let j' : Fin (k + 1) → Fin hv.n := fun t ↦ j ⟨t.1, Nat.lt_succ_of_lt t.2⟩
        rw [show Fin.init (embedPrefix hv (k + 2) (k + 2) j) = embedPrefix hv (k + 1) (k + 1) j'
            by ext t; simp [Fin.init, embedPrefix, j', show t.1 < k + 2 by omega, t.2],
          ih (by omega) (k + 1) (by omega) le_rfl j',
          show embedPrefix hv (k + 2) (k + 2) j (Fin.last k).castSucc = (j ⟨k, by omega⟩).succ
            by simp [embedPrefix],
          show embedPrefix hv (k + 2) (k + 2) j (Fin.last (k + 1)) =
            (j (Fin.last (k + 1))).succ by simp [embedPrefix, Fin.last],
          hvNRMInstance_trans_succ_succ, show (∏ t : Fin (k + 2), hv.lam t.1 (j t)) =
            (∏ t : Fin (k + 1), hv.lam t.1 (j' t)) * hv.lam (k + 1) (j (Fin.last (k + 1))) by
            rw [Fin.prod_univ_castSucc]; rfl]
        simp only [prefixWeight, ↓reduceIte, Nat.add_sub_cancel]
        rw [← arrivalProb_mul_survivalRate hv k]; ring
      · by_cases hmid : d = k + 1
        · subst hmid
          rw [show Fin.init (embedPrefix hv (k + 2) (k + 1) j) = embedPrefix hv (k + 1) (k + 1) j
              by ext t; simp [Fin.init, embedPrefix], ih (by omega) (k + 1) (by omega) le_rfl j,
            show embedPrefix hv (k + 2) (k + 1) j (Fin.last k).castSucc = (j (Fin.last k)).succ
              by simp [embedPrefix, Fin.last],
            show embedPrefix hv (k + 2) (k + 1) j (Fin.last (k + 1)) = 0 by simp [embedPrefix],
            hvNRMInstance_trans_succ_zero]
          simp only [prefixWeight, show k + 1 ≠ k + 2 by omega, ↓reduceIte,
            show 1 ≤ k + 1 ∧ k + 1 < k + 2 from ⟨by omega, by omega⟩, and_self,
            Nat.add_sub_cancel]
          rw [show (arrivalProb hv k * ∏ t : Fin (k + 1), hv.lam t.1 (j t)) *
              (1 - survivalRate hv k) = (arrivalProb hv k - arrivalProb hv k * survivalRate hv k)
                * ∏ t : Fin (k + 1), hv.lam t.1 (j t) by ring,
            arrivalProb_mul_survivalRate hv k, arrivalProb_sub_succ hv k]
        · rw [show Fin.init (embedPrefix hv (k + 2) d j) = embedPrefix hv (k + 1) d j by
              ext t; simp [Fin.init, embedPrefix], ih (by omega) d hd1 (by omega) j,
            show embedPrefix hv (k + 2) d j (Fin.last k).castSucc = 0 by
              simp [embedPrefix, show ¬ k < d by omega],
            show embedPrefix hv (k + 2) d j (Fin.last (k + 1)) = 0 by
              simp [embedPrefix, show ¬ k + 1 < d by omega],
            hvNRMInstance_trans_zero_zero, mul_one]
          simp [prefixWeight, show d ≠ k + 1 by omega, show d ≠ k + 2 by omega, hd1,
            show d < k + 1 by omega, show d < k + 2 by omega]

private lemma sum_pathPMF_toReal_eq (hv : HVModel) (hT : 1 ≤ hv.T)
    (g : (Fin hv.T → Fin (hv.n + 1)) → ℝ) :
    ∑ s : Fin hv.T → Fin (hv.n + 1), (pathPMF (hvNRMInstance hv) s).toReal * g s =
      ∑ m : Fin hv.T, prefixWeight hv hv.T (m.1 + 1) * ∑ j : Fin (m.1 + 1) → Fin hv.n,
        (∏ t : Fin (m.1 + 1), hv.lam t.1 (j t)) * g (embedPrefix hv hv.T (m.1 + 1) j) := by
  classical
  let emb : (Σ m : Fin hv.T, (Fin (m.1 + 1) → Fin hv.n)) → Fin hv.T → Fin (hv.n + 1) :=
    fun p ↦ embedPrefix hv hv.T (p.1.1 + 1) p.2
  have hinj : Function.Injective emb := embedPrefix_inj hv hv.T
  have hemb : ∀ (m : Fin hv.T) (j : Fin (m.1 + 1) → Fin hv.n),
      (pathPMF (hvNRMInstance hv) (emb ⟨m, j⟩)).toReal =
        prefixWeight hv hv.T (m.1 + 1) * ∏ t : Fin (m.1 + 1), hv.lam t.1 (j t) := fun m j ↦ by
    rw [hv_pathPMF_eq]; exact prefixPathPMF_embedPrefix hv hv.T hT (m.1 + 1) (by omega) m.2 j
  let img := univ.image emb
  have himg_m : ∀ m : Fin hv.T,
      ∑ j : Fin (m.1 + 1) → Fin hv.n, (pathPMF (hvNRMInstance hv) (emb ⟨m, j⟩)).toReal =
        prefixWeight hv hv.T (m.1 + 1) := fun m ↦ by
    simp_rw [hemb, ← mul_sum, (Fintype.prod_sum (fun t : Fin (m.1 + 1) ↦ hv.lam t.1)).symm.trans
      (prod_eq_one fun t _ ↦ hv.hlam_sum t.1), mul_one]
  have hcompl_zero : ∀ s ∉ img, (pathPMF (hvNRMInstance hv) s).toReal = 0 := by
    have himg_sum : ∑ s ∈ img, (pathPMF (hvNRMInstance hv) s).toReal = 1 := by
      rw [sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_sigma]
      exact (sum_congr rfl fun m _ ↦ himg_m m).trans (prefixWeight_sum_eq_one hv hT)
    have hsum1 : ∑ s : Fin hv.T → Fin (hv.n + 1), (pathPMF (hvNRMInstance hv) s).toReal = 1 :=
      PMF.sum_toReal_eq_one _
    rw [← sum_add_sum_compl img (fun s ↦ (pathPMF (hvNRMInstance hv) s).toReal),
      himg_sum] at hsum1
    exact fun s hs ↦ (sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
      (by linarith) s (mem_compl.mpr hs)
  rw [← sum_subset (subset_univ img) fun s _ hs ↦ by rw [hcompl_zero s hs, zero_mul],
    sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_sigma]
  exact sum_congr rfl fun m _ ↦ by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [hemb m j, mul_assoc]

private lemma weighted_excess_le_sqrt_add_one {α : Type*} [Fintype α] {W : α → ℝ}
    (hW_nn : ∀ p, 0 ≤ W p) (hW_sum : ∑ p, W p = 1) (cnt : α → ℕ) {μ C : ℝ} (hμ : μ ≤ C)
    (hvar : ∑ p, W p * ((cnt p : ℝ) - μ) ^ 2 ≤ C) :
    ∑ p, W p * ((cnt p - ⌊C⌋₊ : ℕ) : ℝ) ≤ Real.sqrt C + 1 := by
  let diff : α → ℝ := fun p ↦ |(cnt p : ℝ) - μ|
  have hcs : (∑ p, W p * diff p) ^ 2 ≤ C := by
    have h2eq : (∑ p, (Real.sqrt (W p) * diff p) ^ 2) = ∑ p, W p * ((cnt p : ℝ) - μ) ^ 2 :=
      sum_congr rfl fun p _ ↦ by rw [mul_pow, Real.sq_sqrt (hW_nn p)]; simp [diff, sq_abs]
    have h1 : (∑ p, Real.sqrt (W p) ^ 2) = 1 := by simpa [Real.sq_sqrt (hW_nn _)] using hW_sum
    rw [show (∑ p, W p * diff p) ^ 2 = (∑ p, Real.sqrt (W p) * (Real.sqrt (W p) * diff p)) ^ 2
      from congrArg (· ^ 2) (sum_congr rfl fun p _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hW_nn p)])]
    exact (sum_mul_sq_le_sq_mul_sq univ _ _).trans (by rw [h1, one_mul, h2eq]; exact hvar)
  have hpt : ∀ p, ((cnt p - ⌊C⌋₊ : ℕ) : ℝ) ≤ diff p + 1 := fun p ↦ by
    by_cases hle : cnt p ≤ ⌊C⌋₊
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub (Nat.le_of_not_ge hle)]
      linarith [le_abs_self ((cnt p : ℝ) - μ), Nat.lt_floor_add_one C]
  have hle : (∑ p, W p * ((cnt p - ⌊C⌋₊ : ℕ) : ℝ)) ≤ (∑ p, W p * diff p) + ∑ p, W p :=
    (sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt p) (hW_nn p)).trans_eq
      (by simp_rw [mul_add, mul_one, sum_add_distrib])
  linarith [Real.le_sqrt_of_sq_le hcs, hW_sum]

private lemma sum_coupled_reqCount_sub_floor_le (hv : HVModel) {x : Fin hv.T → Fin hv.n → ℝ}
    (hx : IsUFFeasible hv x) (m : Fin hv.T) (i : Fin hv.m) :
    ∑ j : Fin (m.1 + 1) → Fin hv.n, (∏ t : Fin (m.1 + 1), hv.lam t.1 (j t)) *
      ∑ u : Fin hv.T → Bool, (∏ t' : Fin hv.T,
        (stepCoin hv x hx t'.1 (embedPrefix hv hv.T (m.1 + 1) j t') (u t')).toReal) *
          ((reqCount hv (embedPrefix hv hv.T (m.1 + 1) j) u i - ⌊hv.C i⌋₊ : ℕ) : ℝ) ≤
      if ⌊hv.C i⌋₊ < m.1 + 1 then Real.sqrt (hv.C i) + 1 else 0 := by
  classical
  let d := m.1 + 1; let sEmb := embedPrefix hv hv.T d
  let tT : Fin d → Fin hv.T := fun t ↦ ⟨t.1, lt_of_lt_of_le t.2 m.2⟩
  let lamP : (Fin d → Fin hv.n) → ℝ := fun j ↦ ∏ t : Fin d, hv.lam t.1 (j t)
  let pBool := fun (t' : Fin hv.T) s₀ b ↦ (stepCoin hv x hx t'.1 s₀ b).toReal
  let boolP (j : Fin d → Fin hv.n) (u : Fin hv.T → Bool) := ∏ t', pBool t' (sEmb j t') (u t')
  have hpBool_sum : ∀ t' s₀, ∑ b : Bool, pBool t' s₀ b = 1 := fun _ _ ↦ PMF.sum_toReal_eq_one _
  have hinj : Function.Injective tT := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hsEmb : ∀ j t, sEmb j (tT t) = (j t).succ := fun j t ↦ by simp [sEmb, embedPrefix, tT, t.2]
  by_cases hfl_lt : ⌊hv.C i⌋₊ < d
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hfl_lt hn]
    have hreq_eq : ∀ j (u : Fin hv.T → Bool), (reqCount hv (sEmb j) u i : ℝ) =
        ∑ t : Fin d, if u (tT t) = true ∧ hv.a (j t) i = true then (1 : ℝ) else 0 := fun j u ↦ by
      rw [reqCount, card_filter, Nat.cast_sum,
        ← sum_subset (subset_univ (univ.image tT)) fun t _ ht ↦ by
          have hge : ¬ t.1 < d := fun h ↦ ht (mem_image.mpr ⟨⟨t.1, h⟩, mem_univ _, rfl⟩)
          simp [show sEmb j t = 0 by simp [sEmb, embedPrefix, hge], reqBool_zero],
        sum_image fun _ _ _ _ h ↦ hinj h]
      exact sum_congr rfl fun t _ ↦ by rw [hsEmb, reqBool_succ]; split_ifs <;> simp
    let μt : Fin d → ℝ := fun t ↦ ∑ j₀ : Fin hv.n, if hv.a j₀ i then x (tT t) j₀ else 0
    let μ := ∑ t : Fin d, μt t
    have hμt_nn : ∀ t, 0 ≤ μt t := fun _ ↦
      sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ((isUFFeasible_iff.mp hx).1 _ _).1; exact le_rfl]
    have hμ_le_C : μ ≤ hv.C i := (sum_image fun _ _ _ _ h ↦ hinj h).symm.trans_le
      ((sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ((isUFFeasible_iff.mp hx).1 _ _).1; exact le_rfl]).trans
          ((isUFFeasible_iff.mp hx).2 i))
    let ind : Fin d → Fin hv.n → Bool → ℝ :=
      fun _ j₀ b ↦ if b = true ∧ hv.a j₀ i = true then 1 else 0
    let Z : Fin d → Fin hv.n → Bool → ℝ := fun t j₀ b ↦ ind t j₀ b - μt t
    have hind_mean : ∀ t, ∑ j₀ : Fin hv.n, hv.lam t.1 j₀ *
        ∑ b : Bool, pBool (tT t) j₀.succ b * ind t j₀ b = μt t := fun t ↦
      sum_congr rfl fun j₀ _ ↦ by
        rw [Fintype.sum_bool]; by_cases ha : hv.a j₀ i = true
        · simp only [ind, pBool, ha, and_true, ↓reduceIte, Bool.false_eq_true, mul_zero,
            add_zero, mul_one, stepCoin_true]; exact lam_mul_openProb hv hx (tT t) j₀
        · simp [ind, ha]
    have hZ0 : ∀ t, ∑ j₀ : Fin hv.n, hv.lam t.1 j₀ *
        ∑ b : Bool, pBool (tT t) j₀.succ b * Z t j₀ b = 0 := fun t ↦ by
      simp_rw [Z, mul_sub, sum_sub_distrib, ← sum_mul, hpBool_sum, one_mul, mul_sub,
        sum_sub_distrib, hind_mean, ← sum_mul, hv.hlam_sum t.1, one_mul, sub_self]
    have hvar : ∑ j : Fin d → Fin hv.n, lamP j *
        ∑ u : Fin hv.T → Bool, boolP j u * ((reqCount hv (sEmb j) u i : ℝ) - μ) ^ 2 ≤ hv.C i := by
      have hexp_sq : ∀ j u, ((reqCount hv (sEmb j) u i : ℝ) - μ) ^ 2 = ∑ t₁ : Fin d, ∑ t₂ : Fin d,
          Z t₁ (j t₁) (u (tT t₁)) * Z t₂ (j t₂) (u (tT t₂)) := fun j u ↦ by
        rw [hreq_eq j u, ← sum_sub_distrib, sq, sum_mul_sum]
      have hterm : ∀ t₁ t₂ : Fin d, (∑ j : Fin d → Fin hv.n, ∑ u : Fin hv.T → Bool,
            lamP j * (boolP j u * (Z t₁ (j t₁) (u (tT t₁)) * Z t₂ (j t₂) (u (tT t₂))))) =
          if t₁ = t₂ then μt t₁ * (1 - μt t₁) else 0 := fun t₁ t₂ ↦ by
        by_cases h12 : t₁ = t₂
        · subst h12; rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
          have hu1 : ∀ j, (∑ u : Fin hv.T → Bool, boolP j u * (Z t₁ (j t₁) (u (tT t₁))) ^ 2) =
              ∑ b : Bool, pBool (tT t₁) (j t₁).succ b * (ind t₁ (j t₁) b - μt t₁) ^ 2 :=
              fun j ↦ by
            simpa [hsEmb] using sum_pi_prod_mul_one (fun t' ↦ hpBool_sum t' (sEmb j t')) (tT t₁)
              (fun b ↦ (Z t₁ (j t₁) b) ^ 2)
          simp_rw [← sq, ← mul_sum, hu1]; dsimp only [lamP]
          refine (sum_pi_prod_mul_one (fun t ↦ hv.hlam_sum t.1) t₁
            (fun j₀ ↦ ∑ b : Bool, pBool (tT t₁) j₀.succ b * (ind t₁ j₀ b - μt t₁) ^ 2)).trans ?_
          have hsq : ∀ j₀ b, (ind t₁ j₀ b - μt t₁) ^ 2 =
              (1 - 2 * μt t₁) * ind t₁ j₀ b + μt t₁ ^ 2 := fun _ _ ↦ by
            dsimp [ind]; split_ifs <;> ring
          have hlin : ∀ j₀, hv.lam t₁.1 j₀ * ∑ b : Bool, pBool (tT t₁) j₀.succ b *
              ((1 - 2 * μt t₁) * ind t₁ j₀ b) = (1 - 2 * μt t₁) *
                (hv.lam t₁.1 j₀ * ∑ b : Bool, pBool (tT t₁) j₀.succ b * ind t₁ j₀ b) :=
              fun _ ↦ by simp_rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hsq, mul_add, sum_add_distrib, ← sum_mul, hpBool_sum, one_mul, mul_add,
            sum_add_distrib, hlin, ← mul_sum, hind_mean, ← sum_mul, hv.hlam_sum t₁.1,
            one_mul]; ring
        · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h12]
          have hu2 : ∀ j, (∑ u : Fin hv.T → Bool, boolP j u *
              (Z t₁ (j t₁) (u (tT t₁)) * Z t₂ (j t₂) (u (tT t₂)))) =
              (∑ b₁ : Bool, pBool (tT t₁) (j t₁).succ b₁ * Z t₁ (j t₁) b₁) *
                (∑ b₂ : Bool, pBool (tT t₂) (j t₂).succ b₂ * Z t₂ (j t₂) b₂) := fun j ↦ by
            simpa [hsEmb] using sum_pi_prod_mul_two (fun t' ↦ hpBool_sum t' (sEmb j t'))
              (fun h ↦ h12 (hinj h)) (Z t₁ (j t₁)) (Z t₂ (j t₂))
          simp_rw [← mul_sum, hu2]; dsimp only [lamP]
          exact (sum_pi_prod_mul_two (fun t ↦ hv.hlam_sum t.1) h12
            (fun j₀ ↦ ∑ b : Bool, pBool (tT t₁) j₀.succ b * Z t₁ j₀ b)
            (fun j₀ ↦ ∑ b : Bool, pBool (tT t₂) j₀.succ b * Z t₂ j₀ b)).trans
            (mul_eq_zero.mpr <| Or.inl <| hZ0 t₁)
      have hreord : (∑ j, lamP j * ∑ u, boolP j u * ((reqCount hv (sEmb j) u i : ℝ) - μ) ^ 2) =
          ∑ t₁, ∑ t₂, ∑ j, ∑ u,
            lamP j * (boolP j u * (Z t₁ (j t₁) (u (tT t₁)) * Z t₂ (j t₂) (u (tT t₂)))) := by
        simp_rw [hexp_sq, mul_sum]
        conv_lhs => arg 2; ext j; rw [sum_comm]; arg 2; ext t₁; rw [sum_comm]
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
      rw [hreord]; simp only [hterm, sum_ite_eq, mem_univ, ↓reduceIte]
      exact (sum_le_sum fun t₁ _ ↦
        mul_le_of_le_one_right (hμt_nn t₁) (sub_le_self _ (hμt_nn t₁))).trans hμ_le_C
    let W : (Fin d → Fin hv.n) × (Fin hv.T → Bool) → ℝ := fun p ↦ lamP p.1 * boolP p.1 p.2
    have hW_nn : ∀ p, 0 ≤ W p := fun _ ↦ mul_nonneg
      (prod_nonneg fun t _ ↦ hv.hlam_nn t.1 _) (prod_nonneg fun _ _ ↦ by positivity)
    have hW_sum : ∑ p, W p = 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ j, ∑ u : Fin hv.T → Bool, boolP j u = 1 := fun j ↦
        (Fintype.prod_sum (fun t' b ↦ pBool t' (sEmb j t') b)).symm.trans
          (prod_eq_one fun t' _ ↦ hpBool_sum t' (sEmb j t'))
      simp_rw [W, ← mul_sum, h1, mul_one]
      exact (Fintype.prod_sum (fun t : Fin d ↦ hv.lam t.1)).symm.trans
        (prod_eq_one fun t _ ↦ hv.hlam_sum t.1)
    have hW_eq : ∀ f : (Fin d → Fin hv.n) → (Fin hv.T → Bool) → ℝ,
        ∑ j, lamP j * ∑ u, boolP j u * f j u = ∑ p, W p * f p.1 p.2 := fun f ↦ by
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun u _ ↦ by simp [W, mul_assoc]
    rw [hW_eq]; exact weighted_excess_le_sqrt_add_one hW_nn hW_sum
      (fun p ↦ reqCount hv (sEmb p.1) p.2 i) hμ_le_C
      ((hW_eq fun j u ↦ ((reqCount hv (sEmb j) u i : ℝ) - μ) ^ 2).symm.trans_le hvar)
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hfl_lt]
    refine sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (prod_nonneg fun t _ ↦ hv.hlam_nn t.1 (j t)) (sum_nonpos fun u _ ↦
        mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ?_)
    have hle : reqCount hv (embedPrefix hv hv.T (m.1 + 1) j) u i ≤ ⌊hv.C i⌋₊ := by
      refine (card_le_card (t := univ.image tT) fun t ht ↦ ?_).trans
        ((card_image_le.trans_eq (card_fin d)).trans (not_lt.mp hfl_lt))
      have hlt : t.1 < d := by_contra fun hge ↦ by
        have h0 : embedPrefix hv hv.T (m.1 + 1) j t = 0 := by
          rw [embedPrefix]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hge
        have := (mem_filter.mp ht).2.2; rw [h0, reqBool_zero] at this; cases this
      exact mem_image.mpr ⟨⟨t.1, hlt⟩, mem_univ _, Fin.ext rfl⟩
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]

/-- **Open-Loop + Cauchy–Schwarz Lower Bound (`prop:tightUB`, Appendix B)**:
`V^{UF} - R_max ∑_i (1 - ∑_{d ≤ ⌊C_i⌋} P(D = d)) (√C_i + 1) ≤ OPT`. -/
theorem ufLPVal_sub_le_optReward (hv : HVModel) {R_max : ℝ} (hR0 : 0 ≤ R_max)
    (hR : ∀ j : Fin hv.n, hv.r j ≤ R_max) :
    ufLPVal hv - R_max * ∑ i : Fin hv.m, (1 - ∑ d ∈ range (Nat.floor (hv.C i) + 1),
      (hv.D d).toReal) * (Real.sqrt (hv.C i) + 1) ≤ optReward (hvNRMInstance hv) := by
  by_cases hT : hv.T = 0
  · obtain ⟨x, _, _, _, _, hobj, _⟩ := exists_uf_primal_and_dual_optimal hv
    have huf0 : ufLPVal hv = 0 := hobj.symm.trans
      (ufObj_def hv x ▸ sum_eq_zero fun t _ ↦ absurd t.2 (by omega))
    have hopt0 : optReward (hvNRMInstance hv) = 0 := by
      rw [optReward_def]; exact sum_eq_zero fun _ _ ↦ by
        rw [dpVal_of_le (hvNRMInstance hv) (by rw [hvNRMInstance_T, hT]), mul_zero]
    have herr : 0 ≤ R_max * ∑ i : Fin hv.m, (1 - ∑ d ∈ range (⌊hv.C i⌋₊ + 1),
        (hv.D d).toReal) * (Real.sqrt (hv.C i) + 1) := mul_nonneg hR0 (sum_nonneg
      fun _ _ ↦ mul_nonneg (arrivalProb_def hv _ ▸ arrivalProb_nonneg hv _) (by positivity))
    linarith
  · have hTpos : 0 < hv.T := Nat.pos_of_ne_zero hT
    obtain ⟨x, _, _, hx, _, hObj, _⟩ := exists_uf_primal_and_dual_optimal hv
    let boolP := fun (s : Fin hv.T → Fin (hv.n + 1)) (u : Fin hv.T → Bool) ↦
      ∏ t' : Fin hv.T, (stepCoin hv x hx t'.1 (s t') (u t')).toReal
    have hpt : ufObj hv x - expectedReward (hvNRMInstance hv) (hvOpenLoopPolicy hv x hx) ≤
        R_max * ∑ i : Fin hv.m, ∑ s : Fin hv.T → Fin (hv.n + 1),
          (pathPMF (hvNRMInstance hv) s).toReal *
            ∑ u : Fin hv.T → Bool, boolP s u * ((reqCount hv s u i - ⌊hv.C i⌋₊ : ℕ) : ℝ) := by
      rw [ufObj_eq_coupled_pathReward hv x hx, expectedReward_hvOpenLoopPolicy hv x hx,
        ← sum_sub_distrib]
      have h1 : (∑ p : (Fin hv.T → Fin (hv.n + 1)) × (Fin hv.T → Bool),
            ((coupledPrefixPMF hv x hx hv.T p).toReal * pathReward (hvNRMInstance hv) p.1 p.2 -
            (coupledPrefixPMF hv x hx hv.T p).toReal *
              pathReward (hvNRMInstance hv) p.1 (gatePrefix hv hv.T p.1 p.2))) ≤
          ∑ p : (Fin hv.T → Fin (hv.n + 1)) × (Fin hv.T → Bool),
            (coupledPrefixPMF hv x hx hv.T p).toReal *
              ∑ i : Fin hv.m, R_max * ((reqCount hv p.1 p.2 i - ⌊hv.C i⌋₊ : ℕ) : ℝ) :=
        sum_le_sum fun p _ ↦ by
          rw [← mul_sub, ← mul_sum]; exact mul_le_mul_of_nonneg_left
            (pathReward_sub_gate_le hv hR0 hR p.1 p.2) ENNReal.toReal_nonneg
      refine h1.trans_eq ?_; rw [Fintype.sum_prod_type]; simp_rw [mul_sum]
      conv_lhs => arg 2; ext s; rw [sum_comm]
      rw [sum_comm]; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun s _ ↦
        sum_congr rfl fun u _ ↦ by rw [coupledPrefixPMF_toReal]; dsimp [boolP]; ring
    have hdiff_le : ufObj hv x - expectedReward (hvNRMInstance hv) (hvOpenLoopPolicy hv x hx) ≤
        R_max * ∑ i : Fin hv.m, (1 - ∑ d ∈ range (⌊hv.C i⌋₊ + 1),
          (hv.D d).toReal) * (Real.sqrt (hv.C i) + 1) := by
      refine hpt.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) hR0)
      rw [sum_pathPMF_toReal_eq hv hTpos]
      refine (sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
        (sum_coupled_reqCount_sub_floor_le hv hx m i)
        (prefixWeight_nonneg hv hv.T (m.1 + 1))).trans ?_
      rw [show (∑ m : Fin hv.T, prefixWeight hv hv.T (m.1 + 1) *
            if ⌊hv.C i⌋₊ < m.1 + 1 then Real.sqrt (hv.C i) + 1 else 0) =
          (∑ m : Fin hv.T, if ⌊hv.C i⌋₊ < m.1 + 1 then prefixWeight hv hv.T (m.1 + 1) else 0) *
            (Real.sqrt (hv.C i) + 1) by
          rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
      exact mul_le_mul_of_nonneg_right (prefixWeight_tail_le hv hTpos _) (by positivity)
    linarith [hObj, expectedReward_le_optReward (hvNRMInstance hv) (hvOpenLoopPolicy hv x hx)]

/-! #### 4d. Asymptotic Optimality (`prop:tightUB`) and Proportional-Scaling Witness -/

/-- **Proposition 1 (`prop:tightUB`)**: under proportional/balanced capacity scaling with bounded
resources `m ≤ M₀`, bounded rewards `r_j ≤ R_max`, balanced capacities `C_i ≤ κ min_i C_i`,
and linear fluid value `α min_i C_i ≤ V^{UF}` (`α > 0`), the relative optimality gap satisfies
`1 - OPT / LP(ADP) = O(1 / √(min_i C_i))`. -/
theorem prop_tightUB (hv : ℕ → HVModel) {M₀ : ℕ} {R_max κ α : ℝ}
    (hR0 : 0 ≤ R_max) (hα : 0 < α) (hm_pos : ∀ k, 0 < (hv k).m)
    (hm_le : ∀ k, (hv k).m ≤ M₀) (hr_le : ∀ k j, (hv k).r j ≤ R_max)
    (hC_bal : ∀ k i, (hv k).C i ≤ κ * minCap (hv k))
    (huf_lb : ∀ k, α * minCap (hv k) ≤ ufLPVal (hv k))
    (htend : Tendsto (fun k ↦ minCap (hv k)) atTop atTop) :
    Asymptotics.IsBigO atTop
      (fun k ↦ 1 - optReward (hvNRMInstance (hv k)) / adpLPVal (hvNRMInstance (hv k)))
      (fun k ↦ 1 / Real.sqrt (minCap (hv k))) := by
  have hκ_pos : 0 < κ := by
    have hm0 := minCap_pos (hv 0) (hm_pos 0)
    nlinarith [(minCap_le (hv 0) ⟨0, hm_pos 0⟩).trans (hC_bal 0 ⟨0, hm_pos 0⟩)]
  let B : ℝ := R_max * (M₀ : ℝ) * (Real.sqrt κ + 1)
  refine Asymptotics.IsBigO.of_bound (2 + 2 * B / α)
    ((htend.eventually_ge_atTop (max 1 ((2 * B / α) ^ 2))).mono fun k hk ↦ ?_)
  set M := minCap (hv k); set U := ufLPVal (hv k)
  set A := adpLPVal (hvNRMInstance (hv k)); set O := optReward (hvNRMInstance (hv k))
  have hM1 : 1 ≤ M := (le_max_left 1 _).trans hk; have hM0 : 0 < M := one_pos.trans_le hM1
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have hB_le : B * Real.sqrt M ≤ (α / 2) * M := by
    have h2B := (div_le_iff₀ hα).mp (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hk))
    nlinarith [mul_le_mul_of_nonneg_right h2B (by positivity : 0 ≤ Real.sqrt M / 2),
      Real.mul_self_sqrt hM0.le]
  let E : ℝ := R_max * ∑ i : Fin (hv k).m, (1 - ∑ d ∈ range (⌊(hv k).C i⌋₊ + 1),
    ((hv k).D d).toReal) * (Real.sqrt ((hv k).C i) + 1)
  have hE_le : E ≤ B * Real.sqrt M := by
    have hterm : ∀ i : Fin (hv k).m,
        (1 - ∑ d ∈ range (⌊(hv k).C i⌋₊ + 1), ((hv k).D d).toReal) *
          (Real.sqrt ((hv k).C i) + 1) ≤ (Real.sqrt κ + 1) * Real.sqrt M := fun i ↦
      (mul_le_mul ((arrivalProb_def (hv k) ⌊(hv k).C i⌋₊) ▸ arrivalProb_le_one (hv k) _)
        (by nlinarith [Real.one_le_sqrt.mpr hM1,
          (Real.sqrt_le_sqrt (hC_bal k i)).trans_eq (Real.sqrt_mul hκ_pos.le M)])
        (by positivity) zero_le_one).trans_eq (one_mul _)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hterm i) hR0).trans ?_
    rw [sum_const, card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm_le k))
      (by positivity)) hR0).trans_eq (by dsimp [B]; ring)
  have huf_pos : 0 < U := lt_of_lt_of_le (mul_pos hα hM0) (huf_lb k)
  have hopt_ge : U - E ≤ O := ufLPVal_sub_le_optReward (hv k) hR0 (hr_le k)
  have hopt_le_adp : O ≤ A := optReward_le_adpLPVal (hvNRMInstance (hv k))
  have hadp_le : A ≤ (1 + 1 / M) * U := adpLPVal_le_one_add_inv_mul_ufLPVal (hv k) (hm_pos k)
  have hadp_ge_half : (1 / 2) * U ≤ A := by linarith [huf_lb k]
  have hadp_pos : 0 < A := by linarith
  have hnum : A - O ≤ U / M + E := by linarith [show (1 + 1 / M) * U = U + U / M by ring]
  have hinv_M : 1 / M ≤ 1 / Real.sqrt M := one_div_le_one_div_of_le hsqrt_pos
    (by nlinarith [Real.mul_self_sqrt hM0.le, Real.one_le_sqrt.mpr hM1])
  have hE_frac : E / U ≤ (B / α) * (1 / Real.sqrt M) :=
    (div_le_div₀ (by positivity) hE_le (mul_pos hα hM0) (huf_lb k)).trans_eq (by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hM0.le]
      field_simp [hα.ne', hsqrt_pos.ne'])
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hadp_pos).mpr hopt_le_adp)),
    Real.norm_of_nonneg (by positivity),
    show 1 - O / A = (A - O) / A from by field_simp [hadp_pos.ne']]
  have hdiv := div_le_div₀ (by linarith) hnum (by positivity) hadp_ge_half
  have heq : (U / M + E) / ((1 / 2) * U) = 2 * (1 / M) + 2 * (E / U) := by
    field_simp [huf_pos.ne', hM0.ne']
  linarith [show (2 + 2 * B / α) * (1 / Real.sqrt M) =
    2 * (1 / Real.sqrt M) + 2 * ((B / α) * (1 / Real.sqrt M)) by ring]

/-- Non-vacuous proportional-scaling concrete sequence witness (`hvScaleWitness k`) with
`T = k + 1`, `m = n = 1`, `C_0 = k + 1`, `r_0 = 1`, `a_{0,0} = true`, and high-variance bimodal
arrivals `D ∈ {1, k + 1}` with probability `1/2` each (`Var(D) = Θ(k^2)`). -/
noncomputable def hvScaleWitness (k : ℕ) : HVModel where
  T := k + 1; m := 1; n := 1; C := fun _ ↦ (k + 1 : ℝ); hC := fun _ ↦ by positivity
  r := fun _ ↦ 1; a := fun _ _ ↦ true
  D := (boolPMF (1 / 2) (by norm_num) (by norm_num)).map (fun b ↦ if b then 1 else k + 1)
  hD0 := by rw [PMF.map_apply, tsum_eq_zero_iff]; intro b; cases b <;> simp
  lam := fun _ _ ↦ 1; hlam_nn := fun _ _ ↦ zero_le_one; hlam_sum := fun _ ↦ by simp

/-- The concrete sequence `hvScaleWitness` jointly satisfies all hypotheses (and the resulting
`IsBigO` conclusion) of `prop_tightUB` with `M₀ = 1`, `R_max = 1`, `κ = 1`, `α = 1 / 2`. -/
theorem hvScaleWitness_satisfies_prop_tightUB :
    (∀ k, 0 < (hvScaleWitness k).m) ∧ (∀ k, (hvScaleWitness k).m ≤ 1) ∧
    (∀ k j, (hvScaleWitness k).r j ≤ 1) ∧
    (∀ k i, (hvScaleWitness k).C i ≤ 1 * minCap (hvScaleWitness k)) ∧
    (∀ k, (1 / 2 : ℝ) * minCap (hvScaleWitness k) ≤ ufLPVal (hvScaleWitness k)) ∧
    Tendsto (fun k ↦ minCap (hvScaleWitness k)) atTop atTop ∧
    Asymptotics.IsBigO atTop (fun k ↦ 1 - optReward (hvNRMInstance (hvScaleWitness k)) /
        adpLPVal (hvNRMInstance (hvScaleWitness k)))
      (fun k ↦ 1 / Real.sqrt (minCap (hvScaleWitness k))) := by
  have hmin : ∀ k, minCap (hvScaleWitness k) = (k + 1 : ℝ) := fun k ↦ by
    rw [minCap_def]; split_ifs with hm; exacts [inf'_const _ _, absurd Nat.one_pos hm]
  have hC_bal : ∀ k i, (hvScaleWitness k).C i ≤ 1 * minCap (hvScaleWitness k) :=
    fun k _ ↦ by rw [hmin k, one_mul]; rfl
  have huf_lb : ∀ k, (1 / 2 : ℝ) * minCap (hvScaleWitness k) ≤ ufLPVal (hvScaleWitness k) :=
      fun k ↦ by
    have hx : IsUFFeasible (hvScaleWitness k) (fun _ _ ↦ 1) := isUFFeasible_iff.mpr ⟨fun _ _ ↦
      ⟨zero_le_one, le_rfl⟩, fun _ ↦ by
      change ∑ _t : Fin (k + 1), ∑ _j : Fin 1, (1 : ℝ) ≤ (k + 1 : ℝ); simp⟩
    have hD_le : ∀ d < k + 1, ((hvScaleWitness k).D d).toReal ≤ if d = 1 then 1 / 2 else 0 :=
        fun d hd ↦ by
      dsimp [hvScaleWitness]; rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun b _ ↦ by
        by_cases hb : d = (if b then 1 else k + 1) <;> simp [hb, PMF.apply_ne_top],
        Fintype.sum_bool]
      by_cases h1 : d = 1
      · subst h1
        have hk0 : k ≠ 0 := by omega
        simp [hk0, boolPMF_apply]
      · simp [h1, hd.ne]
    have hap : ∀ t : Fin (hvScaleWitness k).T, (1 / 2 : ℝ) ≤ arrivalProb (hvScaleWitness k) t.1 :=
        fun t ↦ by
      rw [arrivalProb_def, le_sub_iff_add_le]
      linarith [sum_le_sum fun d hd ↦
        hD_le d (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hd)) t.2),
        show (∑ d ∈ range (t.1 + 1), if d = 1 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 from by
          by_cases hm : 1 ∈ range (t.1 + 1) <;> simp [hm]]
    exact (show (1 / 2 : ℝ) * minCap (hvScaleWitness k) ≤ ufObj (hvScaleWitness k) (fun _ _ ↦ 1)
      from by
        rw [hmin k, ufObj_def, show (1 / 2 : ℝ) * (k + 1 : ℝ) =
          ∑ _t : Fin (k + 1), ∑ _j : Fin 1, (1 / 2 : ℝ) by simp [mul_comm]]
        exact sum_le_sum fun t _ ↦ sum_le_sum fun j _ ↦ by
          rw [show (hvScaleWitness k).r j = 1 from rfl, mul_one, mul_one]; exact hap t).trans
      ((le_csSup (ufLPVal_bddAbove (hvScaleWitness k)) ⟨_, hx, rfl⟩).trans_eq
        (ufLPVal_def _).symm)
  have htend : Tendsto (fun k ↦ minCap (hvScaleWitness k)) atTop atTop := by
    simp_rw [hmin]
    simpa [Function.comp_def] using tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact ⟨fun _ ↦ Nat.one_pos, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, hC_bal, huf_lb, htend,
    prop_tightUB hvScaleWitness zero_le_one (by norm_num) (fun _ ↦ Nat.one_pos) (fun _ ↦ le_rfl)
      (fun _ _ ↦ le_rfl) hC_bal huf_lb htend⟩

end AsymptoticTightness

attribute [nolint defsWithUnderscore]
  openProb hvOpenLoopPolicy hvScaleWitness

end Papers.arxiv_2305_05829
