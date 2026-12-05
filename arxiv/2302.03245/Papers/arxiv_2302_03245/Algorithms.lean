module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Rongxia Tang, Zhengan Yao, Jun
   Liang, "Two Parallel PageRank Algorithms via Improving Forward Push", arXiv:2302.03245 (v1),
   https://arxiv.org/abs/2302.03245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03245.Defs

/-! # Forward Push, IFP1, and IFP2 Parallel PageRank Algorithms

Formalizes Algorithm 1 (Forward Push), Algorithm 2 (IFP1), and Algorithm 3 (IFP2) with exact
resolvent invariants, dangling mass-loss / conservation laws, finite active-push bounds, `O(ξ)`
`ℓ¹` PageRank bounds, source-peeling stabilization, dangling push counts, and witness traces on
`finThreeWitnessDigraph` for `arXiv:2302.03245v1` (§2.2, §3.2, §3.4), under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2302_03245
open Finset Relation
open scoped Matrix

local notation "resM[" A ", " c "]" => ((1 : Matrix _ _ ℝ) - c • A)⁻¹
local notation "resP[" D ", " c "]" => ((1 : Matrix _ _ ℝ) - c • probTransMatrix D)⁻¹
local notation "resD[" D ", " c ", " p "]" => ((1 : Matrix _ _ ℝ) - c • danglingTransMatrix D p)⁻¹
local notation "P_M[" D "]" => probTransMatrix D
local notation "D_M[" D ", " p "]" => danglingTransMatrix D p
local notation "e1[" v "]" => Pi.single v (1 : ℝ)
local notation "upd0[" r ", " v "]" => Function.update r v 0

/-! ### 1. Push state and shared matrix-push algebra -/
/-- Per-vertex push state `⟨reserved, residual⟩` tracking reserved and residual mass vectors. -/
@[ext] structure PushState (V : Type*) where
  /-- Reserved mass vector `π̄ : V → ℝ`. -/ reserved : V → ℝ
  /-- Residual pushing mass vector `h : V → ℝ`. -/ residual : V → ℝ
/-- Initial push state `⟨0, p⟩` with zero reserved mass and residual distribution `p`. -/
def initPushState {V : Type*} (p : V → ℝ) : PushState V := ⟨0, p⟩
theorem initPushState_def {V : Type*} (p : V → ℝ) : initPushState p = ⟨0, p⟩ := by rfl
@[simp] theorem initPushState_reserved {V} (p : V → ℝ) : (initPushState p).reserved = 0 := by rfl
@[simp] theorem initPushState_residual {V} (p : V → ℝ) : (initPushState p).residual = p := by rfl

section PrivateHelpers
private lemma single_add_upd {V : Type*} [DecidableEq V] (r : V → ℝ) (v : V) :
    Pi.single v (r v) + upd0[r, v] = r := by ext u; by_cases h : u = v <;> simp [h]
private lemma active_len_mul_le {V : Type*} [Fintype V] {P : List V → PushState V → Prop}
    {step : V → PushState V → PushState V} {δ : ℝ} (hstep : ∀ v vs s, P (v :: vs) s →
    (∀ i, 0 ≤ s.residual i) → (∀ i, 0 ≤ (step v s).residual i) ∧
    ∑ i, (step v s).residual i ≤ (∑ i, s.residual i) - δ ∧ P vs (step v s)) : ∀ (l : List V)
    (s : PushState V), (∀ i, 0 ≤ s.residual i) → P l s → (l.length : ℝ) * δ ≤ ∑ i, s.residual i
  | [], _, hr, _ => by simpa using Finset.sum_nonneg fun i _ ↦ hr i
  | v :: vs, s, hr, hP => by
    obtain ⟨hr', _, hvs⟩ := hstep v vs s hP hr
    have := active_len_mul_le hstep vs (step v s) hr' hvs
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
private lemma probTrans_mulVec_sum {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (c : ℝ) (x : V → ℝ) (i : V) : ((c • P_M[D]) *ᵥ x) i =
    ∑ u ∈ univ.filter (D.Adj · i), c * x u / (D.outDegree u : ℝ) := by
  rw [Finset.sum_filter, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs with h
  · rw [probTransMatrix_apply_of_adj h]; ring
  · rw [probTransMatrix_apply_of_not_adj h]; ring
variable {V : Type*} [Fintype V] [DecidableEq V]
private noncomputable def pushRaw (A : Matrix V V ℝ) (α c : ℝ) (v : V) (s : PushState V) :
    PushState V := ⟨s.reserved + Pi.single v (α * s.residual v), upd0[s.residual, v] + (c *
    s.residual v) • (A *ᵥ e1[v])⟩
private lemma mulVec_single (A : Matrix V V ℝ) (v u : V) : (A *ᵥ e1[v]) u = A u v := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
private lemma upd_smul_self (A : Matrix V V ℝ) (a : ℝ) (v : V) (r : V → ℝ) :
    (upd0[r, v] + a • (A *ᵥ e1[v])) v = a * A v v := by simp
private lemma upd_smul_ne (A : Matrix V V ℝ) (a : ℝ) {v u : V} (huv : u ≠ v) (r : V → ℝ) :
    (upd0[r, v] + a • (A *ᵥ e1[v])) u = r u + a * A u v := by simp [huv]
private lemma sum_upd_zero (r : V → ℝ) (v : V) : ∑ i, upd0[r, v] i = (∑ i, r i) - r v := by
  have h := congr_arg (∑ i, · i) (single_add_upd r v)
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', mem_univ, ite_true] at h
  linarith
private lemma res_eq_sub (A : Matrix V V ℝ) (c : ℝ) (v : V) (r : V → ℝ) : upd0[r, v] + (c * r v)
    • (A *ᵥ e1[v]) = r - r v • (((1 : Matrix V V ℝ) - c • A) *ᵥ e1[v]) := by
  ext u; rw [eq_sub_of_add_eq' (single_add_upd r v)]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, mulVec_single]
  by_cases h : u = v <;> simp [h] <;> ring
private lemma foldl_res_inv {A : Matrix V V ℝ} (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (α : ℝ) (step : V → PushState V → PushState V) (hstep : ∀ v s, step v s = s ∨
    step v s = pushRaw A α c v s) : ∀ (l : List V) (s : PushState V), (l.foldl (fun acc v ↦ step v
    acc) s).reserved + α • (resM[A, c] *ᵥ (l.foldl (fun acc v ↦ step v acc) s).residual) =
    s.reserved + α • (resM[A, c] *ᵥ s.residual)
  | [], _ => rfl | v :: vs, s => by
    rw [List.foldl_cons, foldl_res_inv hA hc0 hc1 α step hstep vs]
    rcases hstep v s with h | h; · rw [h]
    rw [h, pushRaw, res_eq_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      ((Matrix.one_sub_smul_mulVec_eq_iff_of_isColSubstochastic hA hc0 hc1 e1[v]
        (((1 : Matrix V V ℝ) - c • A) *ᵥ e1[v])).mp rfl).symm]
    ext u; by_cases huv : u = v <;> simp [huv]; ring
private lemma res_nn {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc0 : 0 ≤ c) (v : V)
    {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) (i : V) : 0 ≤ (upd0[r, v] + (c * r v) • (A *ᵥ e1[v])) i := by
  by_cases h : i = v
  · subst h; rw [upd_smul_self]; exact mul_nonneg (mul_nonneg hc0 (hr i)) (hA i i)
  · rw [upd_smul_ne A _ h]; exact add_nonneg (hr i) (mul_nonneg (mul_nonneg hc0 (hr v)) (hA i v))
private lemma foldl_nn_mono {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {α c : ℝ} (hα : 0 ≤ α)
    (hc0 : 0 ≤ c) (step : V → PushState V → PushState V) (hstep : ∀ v s, step v s = s ∨ step v s
    = pushRaw A α c v s) : ∀ (l : List V) {s : PushState V}, (∀ i, 0 ≤ s.reserved i) → (∀ i, 0 ≤
    s.residual i) → let s' := l.foldl (fun acc v ↦ step v acc) s
    (∀ i, s.reserved i ≤ s'.reserved i) ∧ (∀ i, 0 ≤ s'.reserved i) ∧ (∀ i, 0 ≤ s'.residual i) ∧
      (1 ≤ α → ∀ i, s.reserved i + s.residual i ≤ s'.reserved i + s'.residual i)
  | [], _, hres, hrem => ⟨fun _ ↦ le_rfl, hres, hrem, fun _ _ ↦ le_rfl⟩
  | v :: vs, s, hres, hrem => by
    rcases hstep v s with h | h
    · rw [List.foldl_cons, h]; exact foldl_nn_mono hA hα hc0 step hstep vs hres hrem
    have hm : ∀ i, s.reserved i ≤ (step v s).reserved i := fun i ↦ by
      rw [h]; by_cases hi : i = v <;> simp [pushRaw, hi, mul_nonneg hα (hrem _)]
    obtain ⟨hm2, hres2, hrem2, hsum2⟩ := foldl_nn_mono hA hα hc0 step hstep vs
      (fun i ↦ (hres i).trans (hm i)) (h ▸ res_nn hA hc0 v hrem)
    refine ⟨fun i ↦ (hm i).trans (hm2 i), hres2, hrem2, fun hα1 i ↦ le_trans ?_ (hsum2 hα1 i)⟩
    rw [h]; by_cases hi : i = v <;> simp only [pushRaw, Pi.add_apply, mulVec_single,
      Pi.smul_apply, smul_eq_mul]
    · subst hi; simp; linarith [le_mul_of_one_le_left (hrem i) hα1,
        mul_nonneg (mul_nonneg hc0 (hrem i)) (hA i i)]
    · simp [hi]; linarith [mul_nonneg (mul_nonneg hc0 (hrem v)) (hA i v)]
private lemma res_sub_self {A : Matrix V V ℝ} (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (x : V → ℝ) : resM[A, c] *ᵥ x - x = resM[A, c] *ᵥ ((c • A) *ᵥ x) :=
  Matrix.eq_inv_one_sub_smul_mulVec_of_isColSubstochastic hA hc0 hc1 (by
    rw [Matrix.mulVec_sub, (Matrix.one_sub_smul_mulVec_eq_iff_of_isColSubstochastic hA hc0 hc1 _
      x).mpr rfl, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel])
private lemma sum_resolvent_sub (D : Digraph V) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (w : V → ℝ) :
    ∑ i, (resP[D, c] *ᵥ w) i - c * ∑ i, (P_M[D] *ᵥ (resP[D, c] *ᵥ w)) i = ∑ i, w i := by
  have h := (Matrix.one_sub_smul_mulVec_eq_iff_of_isColSubstochastic
    (probTransMatrix_isColSubstochastic D) hc0 hc1 (resP[D, c] *ᵥ w) w).mpr rfl
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h
  simpa [Finset.sum_sub_distrib, Finset.mul_sum] using congr_arg (∑ i, · i) h
private lemma l1_pr_sub_norm_le [Nonempty V] (D : Digraph V) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {x w : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hw_nn : ∀ i, 0 ≤ w i) (hdisc : resP[D, c] *ᵥ (1 : V → ℝ)
    - x = resP[D, c] *ᵥ w) {B : ℝ} (hw_sum : ∑ i : V, w i ≤ B * Fintype.card V) :
    Matrix.l1Norm (resP[D, c] *ᵥ (1 : V → ℝ) - x) ≤ (B / (1 - c)) * Fintype.card V ∧ (0 < ∑ j : V,
    x j → Matrix.l1Norm (pageRankVec D c (uniformDist V) - (∑ j : V, x j)⁻¹ • x) ≤ (2 * B) / (1 -
    c)) := by
  have hP := probTransMatrix_isColSubstochastic D; set y : V → ℝ := resP[D, c] *ᵥ (1 : V → ℝ)
  have hz_nn := Matrix.inv_one_sub_smul_mulVec_nonneg_of_isColSubstochastic hP hc0 hc1 hw_nn
  have hl1 : Matrix.l1Norm (y - x) ≤ (B / (1 - c)) * Fintype.card V := by
    rw [hdisc, Matrix.l1Norm_eq_sum_of_nonneg hz_nn, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr
      hc1)]; linarith [sum_resolvent_sub D hc0 hc1 w,
      mul_le_mul_of_nonneg_left (hP.sum_mulVec_le hz_nn) hc0, hw_sum]
  refine ⟨hl1, fun hx_pos ↦ ?_⟩; set Sy := ∑ j : V, y j; set Sx := ∑ j : V, x j
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn_le_y : (Fintype.card V : ℝ) ≤ Sy := by
    simpa using Finset.card_nsmul_le_sum univ y (1 : ℝ) fun j _ ↦
      le_inv_one_sub_smul_probTransMatrix_mulVec D hc0 hc1 (fun _ ↦ zero_le_one) j
  have hy_pos : 0 < Sy := hn_pos.trans_le hn_le_y
  have hdiff : Sy - Sx = Matrix.l1Norm (y - x) := (Finset.sum_sub_distrib y x).symm.trans
    (Matrix.l1Norm_eq_sum_of_nonneg fun i ↦ (hz_nn i).trans_eq (congr_fun hdisc i).symm).symm
  have hsc : |Sy⁻¹ - Sx⁻¹| * Sx = (Sy - Sx) * Sy⁻¹ := by
    rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hx_pos (by
      linarith [Matrix.l1Norm_nonneg (y - x)])))]; field_simp [hx_pos.ne', hy_pos.ne']; ring
  rw [pageRankVec_uniformDist_eq_inv_sum_smul_resolvent_one D hc0 hc1,
    (by ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring :
      Sy⁻¹ • y - Sx⁻¹ • x = Sy⁻¹ • (y - x) + (Sy⁻¹ - Sx⁻¹) • x)]
  refine (Matrix.l1Norm_add_le _ _).trans ?_
  rw [Matrix.l1Norm_smul, abs_of_pos (inv_pos.mpr hy_pos), ← hdiff, Matrix.l1Norm_smul,
    Matrix.l1Norm_eq_sum_of_nonneg hx_nn, hsc]
  exact ((by ring : Sy⁻¹ * (Sy - Sx) + (Sy - Sx) * Sy⁻¹ = (2 / Sy) * (Sy - Sx)).trans_le
    (mul_le_mul (div_le_div_of_nonneg_left zero_le_two hn_pos hn_le_y) (hdiff ▸ hl1)
      (hdiff ▸ Matrix.l1Norm_nonneg _) (by positivity))).trans_eq (by field_simp [hn_pos.ne'])
end PrivateHelpers
/-! ### 2. Algorithm 1: Forward Push (§2.2) -/
section ForwardPush
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (c : ℝ)
/-- Single-vertex Forward Push step on `probTransMatrix D` terminating at dangling vertices. -/
noncomputable def forwardPushRawStep (v : V) (s : PushState V) : PushState V :=
  ⟨s.reserved + Pi.single v ((1 - c) * s.residual v),
    upd0[s.residual, v] + (c * s.residual v) • (P_M[D] *ᵥ e1[v])⟩
theorem forwardPushRawStep_def (v s) : forwardPushRawStep D c v s = ⟨s.reserved + Pi.single v
    ((1 - c) * s.residual v), upd0[s.residual, v] + (c * s.residual v) • (P_M[D] *ᵥ e1[v])⟩ :=
  by rfl
@[simp] theorem forwardPushRawStep_reserved (v s) : (forwardPushRawStep D c v s).reserved =
    s.reserved + Pi.single v ((1 - c) * s.residual v) := by rfl
@[simp] theorem forwardPushRawStep_residual (v s) : (forwardPushRawStep D c v s).residual =
    upd0[s.residual, v] + (c * s.residual v) • (P_M[D] *ᵥ e1[v]) := by rfl
theorem forwardPushRawStep_residual_self_of_not_adj {v : V} (hloop : ¬ D.Adj v v) (s) :
    (forwardPushRawStep D c v s).residual v = 0 := by rw [forwardPushRawStep_residual,
  upd_smul_self, probTransMatrix_apply_of_not_adj hloop, mul_zero]
theorem forwardPushRawStep_residual_self_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (v s) :
    (forwardPushRawStep D c v s).residual v = 0 :=
  forwardPushRawStep_residual_self_of_not_adj D c (hD.not_adj_self v) s
theorem forwardPushRawStep_residual_of_ne [DecidableRel D.Adj] {v u : V} (huv : u ≠ v) (s) :
    (forwardPushRawStep D c v s).residual u = s.residual u + if D.Adj v u then c * s.residual v /
    (D.outDegree v : ℝ) else 0 := by
  rw [forwardPushRawStep_residual, upd_smul_ne _ _ huv]; congr 1; split_ifs with h
  · rw [probTransMatrix_apply_of_adj h]; ring
  · rw [probTransMatrix_apply_of_not_adj h, mul_zero]
theorem forwardPushRawStep_residual_eq_sub (v s) : (forwardPushRawStep D c v s).residual =
    s.residual - s.residual v • (((1 : Matrix V V ℝ) - c • P_M[D]) *ᵥ e1[v]) :=
  res_eq_sub P_M[D] c v s.residual
/-- Thresholded single-vertex Forward Push step on `probTransMatrix D`. -/
noncomputable def forwardPushStep (ξ : ℝ) (v : V) (s : PushState V) : PushState V :=
  if ξ < s.residual v then forwardPushRawStep D c v s else s
theorem forwardPushStep_def (ξ v s) : forwardPushStep D c ξ v s = if ξ < s.residual v then
    forwardPushRawStep D c v s else s := by rfl
private lemma forwardPushStep_or (ξ v s) : forwardPushStep D c ξ v s = s ∨ forwardPushStep D c ξ v
    s = pushRaw P_M[D] (1 - c) c v s := by
  rw [forwardPushStep_def]; split_ifs
  exacts [Or.inr (forwardPushRawStep_def D c v s), Or.inl rfl]
/-- Schedule-driven execution of Forward Push along a vertex list `l`. -/
noncomputable def forwardPushSteps (ξ : ℝ) (l : List V) (s : PushState V) : PushState V :=
  l.foldl (fun acc v ↦ forwardPushStep D c ξ v acc) s
theorem forwardPushSteps_def (ξ l s) : forwardPushSteps D c ξ l s = l.foldl (fun acc v ↦
    forwardPushStep D c ξ v acc) s := by rfl
/-- Predicate asserting that every step in `l` triggers an active `forwardPushStep`. -/
def IsAllActiveForwardPush (ξ : ℝ) : List V → PushState V → Prop
  | [], _ => True
  | v :: vs, s => ξ < s.residual v ∧ IsAllActiveForwardPush ξ vs (forwardPushStep D c ξ v s)
@[simp] theorem isAllActiveForwardPush_nil (ξ s) :
    IsAllActiveForwardPush D c ξ [] s ↔ True := .rfl
@[simp] theorem isAllActiveForwardPush_cons (ξ v vs s) : IsAllActiveForwardPush D c ξ (v :: vs) s
    ↔ ξ < s.residual v ∧ IsAllActiveForwardPush D c ξ vs (forwardPushStep D c ξ v s) := .rfl
/-- Single-vertex Forward Push step on `danglingTransMatrix D p` redistributing dangling mass. -/
noncomputable def forwardPushCompleteRawStep (p : V → ℝ) (v : V) (s : PushState V) : PushState V
    := ⟨s.reserved + Pi.single v ((1 - c) * s.residual v), upd0[s.residual, v] + (c * s.residual
    v) • (D_M[D, p] *ᵥ e1[v])⟩
theorem forwardPushCompleteRawStep_def (p v s) : forwardPushCompleteRawStep D c p v s =
    ⟨s.reserved + Pi.single v ((1 - c) * s.residual v), upd0[s.residual, v] + (c * s.residual v) •
    (D_M[D, p] *ᵥ e1[v])⟩ := by rfl
@[simp] theorem forwardPushCompleteRawStep_reserved (p v s) : (forwardPushCompleteRawStep D c p v
    s).reserved = s.reserved + Pi.single v ((1 - c) * s.residual v) := by rfl
@[simp] theorem forwardPushCompleteRawStep_residual (p v s) : (forwardPushCompleteRawStep D c p v
    s).residual = upd0[s.residual, v] + (c * s.residual v) • (D_M[D, p] *ᵥ e1[v]) := by rfl
/-- Thresholded single-vertex Forward Push step on `danglingTransMatrix D p`. -/
noncomputable def forwardPushCompleteStep (p : V → ℝ) (ξ : ℝ) (v : V) (s : PushState V) :
    PushState V := if ξ < s.residual v then forwardPushCompleteRawStep D c p v s else s
theorem forwardPushCompleteStep_def (p ξ v s) : forwardPushCompleteStep D c p ξ v s = if ξ <
    s.residual v then forwardPushCompleteRawStep D c p v s else s := by rfl
/-- Schedule-driven execution of dangling-completed Forward Push on `danglingTransMatrix D p`. -/
noncomputable def forwardPushCompleteSteps (p : V → ℝ) (ξ : ℝ) (l : List V) (s : PushState V) :
    PushState V := l.foldl (fun acc v ↦ forwardPushCompleteStep D c p ξ v acc) s
theorem forwardPushCompleteSteps_def (p ξ l s) : forwardPushCompleteSteps D c p ξ l s = l.foldl
    (fun acc v ↦ forwardPushCompleteStep D c p ξ v acc) s := by rfl
variable {c}
theorem forwardPushSteps_resolvent_invariant (hc0 : 0 ≤ c) (hc1 : c < 1) (ξ l s p) :
    (let s' := forwardPushSteps D c ξ l s; s'.reserved + (1 - c) • (resP[D, c] *ᵥ s'.residual) =
       s.reserved + (1 - c) • (resP[D, c] *ᵥ s.residual)) ∧
    (let s₀ := forwardPushSteps D c ξ l (initPushState p)
     s₀.reserved + (1 - c) • (resP[D, c] *ᵥ s₀.residual) = (1 - c) • (resP[D, c] *ᵥ p)) :=
  let h st := foldl_res_inv (probTransMatrix_isColSubstochastic D) hc0 hc1 (1 - c) _
    (forwardPushStep_or D c ξ) l st; ⟨by simpa [forwardPushSteps_def] using h s,
    by simpa [forwardPushSteps_def] using h (initPushState p)⟩
theorem forwardPushSteps_nonneg_and_mono (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ξ l) {s : PushState V}
    (hres : ∀ i, 0 ≤ s.reserved i) (hrem : ∀ i, 0 ≤ s.residual i) :
    let s' := forwardPushSteps D c ξ l s
    (∀ i, s.reserved i ≤ s'.reserved i) ∧ (∀ i, 0 ≤ s'.reserved i) ∧ ∀ i, 0 ≤ s'.residual i :=
  have h := foldl_nn_mono (probTransMatrix_nonneg D) (sub_nonneg.mpr hc1) hc0 _
    (forwardPushStep_or D c ξ) l hres hrem; ⟨h.1, h.2.1, h.2.2.1⟩
theorem sum_forwardPushStep_residual_le (hc0 : 0 ≤ c) (hc1 : c < 1) {ξ v} {s : PushState V}
    (hv_nn : 0 ≤ s.residual v) (hact : ξ < s.residual v) : ∑ i : V, (forwardPushStep D c ξ v
    s).residual i ≤ (∑ i : V, s.residual i) - (1 - c) * s.residual v ∧ (∑ i : V, s.residual i) -
    (1 - c) * s.residual v < (∑ i : V, s.residual i) - (1 - c) * ξ := by
  rw [forwardPushStep_def, ite_eq_left_iff.mpr fun hn ↦ absurd hact hn]
  refine ⟨?_, by linarith [mul_lt_mul_of_pos_left hact (sub_pos.mpr hc1)]⟩
  simp only [forwardPushRawStep_residual, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, mulVec_single, sum_upd_zero]
  linarith [mul_le_mul_of_nonneg_left ((probTransMatrix_isColSubstochastic D).colSum_le_one v)
    (mul_nonneg hc0 hv_nn)]
theorem length_mul_le_sum_initPushState_of_isAllActiveForwardPush (hc0 : 0 ≤ c) (hc1 : c < 1)
    {ξ : ℝ} {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) {l : List V} (hact : IsAllActiveForwardPush D c ξ l
    (initPushState p)) : (l.length : ℝ) * ((1 - c) * ξ) ≤ ∑ i : V, p i := by
  refine active_len_mul_le (step := forwardPushStep D c ξ) (fun v vs s hs hrem ↦ ?_) l _ hp hact
  obtain ⟨hv, hvs⟩ := (isAllActiveForwardPush_cons D c ξ v vs s).mp hs
  have hle := sum_forwardPushStep_residual_le D hc0 hc1 (hrem v) hv
  refine ⟨fun i ↦ ?_, hle.1.trans hle.2.le, hvs⟩
  rw [forwardPushStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
  exact res_nn (probTransMatrix_nonneg D) hc0 v hrem i
theorem forwardPushCompleteSteps_pageRank_invariant (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ}
    (hp : Matrix.IsProbVec p) (ξ l) :
    let s := forwardPushCompleteSteps D c p ξ l (initPushState p)
    s.reserved + (1 - c) • (resD[D, c, p] *ᵥ s.residual) = pageRankVec D c p ∧
      ((∀ v, s.residual v = 0) → s.reserved = pageRankVec D c p) ∧
      ((∀ v, s.residual v ≤ ξ) → Matrix.l1Norm (pageRankVec D c p - s.reserved) ≤
        (Fintype.card V : ℝ) * ξ) := by
  dsimp only; set s := forwardPushCompleteSteps D c p ξ l (initPushState p)
  have hP' := danglingTransMatrix_mem_colStochastic D hp
  have hsub := Matrix.IsColSubstochastic.of_mem_colStochastic hP'
  have hstep : ∀ v st, forwardPushCompleteStep D c p ξ v st = st ∨
      forwardPushCompleteStep D c p ξ v st = pushRaw D_M[D, p] (1 - c) c v st := fun v st ↦ by
    rw [forwardPushCompleteStep_def]; split_ifs
    exacts [Or.inr (forwardPushCompleteRawStep_def D c p v st), Or.inl rfl]
  have hinv : s.reserved + (1 - c) • (resD[D, c, p] *ᵥ s.residual) = pageRankVec D c p := by
    simpa [← forwardPushCompleteSteps_def, ← pageRankVec_eq_one_sub_smul_resolvent] using
      foldl_res_inv hsub hc0 hc1 (1 - c) _ hstep l (initPushState p)
  refine ⟨hinv, fun hz ↦ by have hr : s.residual = 0 := funext hz; simpa [hr] using hinv, ?_⟩
  intro hconv; have hm := (foldl_nn_mono hsub.nonneg (sub_nonneg.mpr hc1.le) hc0 _ hstep l
    (s := initPushState p) (fun _ ↦ le_rfl) hp.nonneg).2.2.1
  rw [← forwardPushCompleteSteps_def] at hm
  rw [sub_eq_of_eq_add' hinv.symm, Matrix.l1Norm_smul, abs_of_nonneg (sub_nonneg.mpr hc1.le),
    Matrix.l1Norm_eq_sum_of_nonneg
      (Matrix.inv_one_sub_smul_mulVec_nonneg_of_isColSubstochastic hsub hc0 hc1 hm),
    Matrix.sum_inv_one_sub_smul_mulVec_of_mem_colStochastic hP' hc0 hc1 s.residual, ← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr hc1.ne'), one_mul]
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul univ s.residual ξ fun i _ ↦ hconv i
theorem dangling_mass_loss_probTransMatrix (hc0 : 0 < c) (hc1 : c < 1) {p : V → ℝ} (hp :
    Matrix.IsProbVec p) (hp_pos : ∀ v, 0 < p v) (hsink : ∃ d : V, D.IsSink d) : ∑ i : V, ((1 - c)
    • (resP[D, c] *ᵥ p)) i < 1 ∧ (1 - c) • (resP[D, c] *ᵥ p) ≠ pageRankVec D c p := by
  classical
  obtain ⟨d, hd⟩ := hsink; set y : V → ℝ := resP[D, c] *ᵥ p
  have hle := le_inv_one_sub_smul_probTransMatrix_mulVec D hc0.le hc1 hp.nonneg
  have hsink_pos : 0 < ∑ i ∈ univ.filter D.IsSink, y i := ((hp_pos d).trans_le (hle d)).trans_le
    (Finset.single_le_sum (fun i _ ↦ (hp.nonneg i).trans (hle i))
      (mem_filter.mpr ⟨mem_univ d, hd⟩))
  have hcmul : c * ∑ i : V, (P_M[D] *ᵥ y) i < c * ∑ i : V, y i := sum_probTransMatrix_mulVec D y
    ▸ mul_lt_mul_of_pos_left (by linarith [Finset.sum_filter_add_sum_filter_not univ D.IsSink y])
    hc0
  have hlt : ∑ i : V, ((1 - c) • y) i < 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    linarith [(sum_resolvent_sub D hc0.le hc1 p).trans hp.sum_eq_one]
  exact ⟨hlt, fun heq ↦ lt_irrefl (1 : ℝ)
    (by rwa [heq, (isProbVec_pageRankVec D hc0.le hc1 hp).sum_eq_one] at hlt)⟩
end ForwardPush
/-! ### 3. Algorithm 2: IFP1 (§3.2) -/
/-- Partition of the non-dangling vertices `{v : V | ¬ D.IsSink v}` into `K` disjoint threads. -/
structure ThreadPartition {V : Type*} (D : Digraph V) (K : ℕ) where
  /-- Vertex subset `S_k` owned by thread `k`. -/ threads : Fin K → Finset V
  /-- Every vertex owned by any thread is non-dangling. -/
  not_isSink : ∀ (k : Fin K) {v : V}, v ∈ threads k → ¬ D.IsSink v
  /-- Distinct threads own disjoint vertex subsets. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (threads i) (threads j)
  /-- Every non-dangling vertex belongs to at least one thread. -/
  exists_mem : ∀ v : V, ¬ D.IsSink v → ∃ k : Fin K, v ∈ threads k
/-- Canonical `K`-thread partition induced by `assign : V → Fin K`. -/
noncomputable def ThreadPartition.ofAssign {V : Type*} [Fintype V] (D : Digraph V) {K : ℕ} (assign
    : V → Fin K) : ThreadPartition D K := by classical exact {
    threads := fun k ↦ univ.filter fun v ↦ ¬ D.IsSink v ∧ assign v = k
    not_isSink := fun _ _ hv ↦ (mem_filter.mp hv).2.1
    pairwise_disjoint := fun _ _ hij ↦ disjoint_left.mpr fun _ hvi hvj ↦
      hij ((mem_filter.mp hvi).2.2.symm.trans (mem_filter.mp hvj).2.2)
    exists_mem := fun v hv ↦ ⟨assign v, mem_filter.mpr ⟨mem_univ v, hv, rfl⟩⟩ }
theorem ThreadPartition.existsUnique_mem {V : Type*} {D : Digraph V} {K : ℕ} (P : ThreadPartition
    D K) {v : V} (hv : ¬ D.IsSink v) : ∃! k : Fin K, v ∈ P.threads k := by
  obtain ⟨k, hk⟩ := P.exists_mem v hv
  exact ⟨k, hk, fun j hj ↦ by_contra fun hjk ↦ disjoint_left.mp (P.pairwise_disjoint hjk) hj hk⟩
/-- Unit-residual initial push state `⟨0, 1⟩` (`π̄_i = 0, h_i = 1`). -/
def ifp1InitState (V : Type*) : PushState V := ⟨0, 1⟩
theorem ifp1InitState_def (V : Type*) : ifp1InitState V = ⟨0, 1⟩ := by rfl
@[simp] theorem ifp1InitState_reserved (V : Type*) : (ifp1InitState V).reserved = 0 := by rfl
@[simp] theorem ifp1InitState_residual (V : Type*) : (ifp1InitState V).residual = 1 := by rfl
/-- Non-dangling residual threshold predicate (`∀ v, ¬ D.IsSink v → s.residual v ≤ ξ`). -/
def IsIFP1Converged {V : Type*} (D : Digraph V) (ξ : ℝ) (s : PushState V) : Prop :=
  ∀ v : V, ¬ D.IsSink v → s.residual v ≤ ξ
theorem isIFP1Converged_def {V} (D : Digraph V) (ξ s) : IsIFP1Converged D ξ s ↔ ∀ v : V, ¬
    D.IsSink v → s.residual v ≤ ξ := .rfl
@[simp] theorem isIFP1Converged_iff {V} {D : Digraph V} {ξ s} : IsIFP1Converged D ξ s ↔ ∀ v : V, ¬
    D.IsSink v → s.residual v ≤ ξ := .rfl
theorem not_adj_self_of_isIterativelyUnreferenced {V} {D : Digraph V} {v : V} (hv :
    IsIterativelyUnreferenced D v) : ¬ D.Adj v v := fun hvv ↦
  not_transGen_self_of_isIterativelyUnreferenced hv (TransGen.single hvv)
/-- Output normalization `(∑_j (π̄_j + h_j))⁻¹ • (π̄ + h)` of reserved plus residual mass. -/
noncomputable def ifp1Normalize {V : Type*} [Fintype V] (s : PushState V) : V → ℝ :=
  (∑ j : V, (s.reserved j + s.residual j))⁻¹ • (s.reserved + s.residual)
theorem ifp1Normalize_def {V} [Fintype V] (s : PushState V) : ifp1Normalize s = (∑ j : V,
    (s.reserved j + s.residual j))⁻¹ • (s.reserved + s.residual) := by rfl
@[simp] theorem ifp1Normalize_apply {V} [Fintype V] (s : PushState V) (i : V) : ifp1Normalize s i
    = (∑ j : V, (s.reserved j + s.residual j))⁻¹ * (s.reserved i + s.residual i) := by rfl
theorem smul_probTransMatrix_mulVec_congr_nonSink {V : Type*} [Fintype V] (D : Digraph V) (c : ℝ)
    {r₁ r₂ : V → ℝ} (h : ∀ v, ¬ D.IsSink v → r₁ v = r₂ v) : (c • P_M[D]) *ᵥ r₁ = (c • P_M[D]) *ᵥ
    r₂ := by
  ext i; rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]; congr 1; simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : D.IsSink j
  · rw [probTransMatrix_col_of_isSink hj i, zero_mul, zero_mul]
  · rw [h j hj]
section IFP1
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (c : ℝ)
/-- Raw single-vertex push step reserving `s.residual v` and pushing `c` fraction. -/
noncomputable def ifp1RawStep (v : V) (s : PushState V) : PushState V :=
  ⟨s.reserved + Pi.single v (s.residual v),
    upd0[s.residual, v] + (c * s.residual v) • (P_M[D] *ᵥ e1[v])⟩
theorem ifp1RawStep_def (v s) : ifp1RawStep D c v s = ⟨s.reserved + Pi.single v (s.residual v),
    upd0[s.residual, v] + (c * s.residual v) • (P_M[D] *ᵥ e1[v])⟩ := by rfl
@[simp] theorem ifp1RawStep_reserved (v s) : (ifp1RawStep D c v s).reserved = s.reserved +
    Pi.single v (s.residual v) := by rfl
@[simp] theorem ifp1RawStep_residual (v s) : (ifp1RawStep D c v s).residual = upd0[s.residual, v]
    + (c * s.residual v) • (P_M[D] *ᵥ e1[v]) := by rfl
/-- Guarded single-vertex push step on non-dangling vertices with `ξ < s.residual v`. -/
noncomputable def ifp1Step (ξ : ℝ) (v : V) (s : PushState V) : PushState V := by
  classical exact if ¬ D.IsSink v ∧ ξ < s.residual v then ifp1RawStep D c v s else s
theorem ifp1Step_def [DecidablePred D.IsSink] (ξ v s) : ifp1Step D c ξ v s = if ¬ D.IsSink v ∧ ξ <
    s.residual v then ifp1RawStep D c v s else s := by rw [ifp1Step]; congr
theorem ifp1Step_of_active {ξ v} {s : PushState V} (hv : ¬ D.IsSink v) (hξ : ξ < s.residual v) :
    ifp1Step D c ξ v s = ifp1RawStep D c v s := by
  classical rw [ifp1Step_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hv, hξ⟩ h]
private lemma ifp1Step_or (ξ v s) : ifp1Step D c ξ v s = s ∨ ifp1Step D c ξ v s = pushRaw P_M[D] 1
    c v s := by classical rw [ifp1Step_def]; split_ifs <;> simp [pushRaw, ifp1RawStep_def]
/-- Schedule-driven interleaved execution of guarded non-dangling full-reservation pushes. -/
noncomputable def ifp1Steps (ξ : ℝ) (l : List V) (s : PushState V) : PushState V :=
  l.foldl (fun acc v ↦ ifp1Step D c ξ v acc) s
theorem ifp1Steps_def (ξ l s) : ifp1Steps D c ξ l s = l.foldl (fun acc v ↦ ifp1Step D c ξ v acc)
    s := by rfl
@[simp] theorem ifp1Steps_nil (ξ s) : ifp1Steps D c ξ [] s = s := by rfl
@[simp] theorem ifp1Steps_cons (ξ v l s) : ifp1Steps D c ξ (v :: l) s = ifp1Steps D c ξ l
    (ifp1Step D c ξ v s) := by rfl
/-- Predicate asserting that every step in `l` triggers an active non-dangling push. -/
def IsAllActiveIFP1 (ξ : ℝ) : List V → PushState V → Prop
  | [], _ => True
  | v :: vs, s => ¬ D.IsSink v ∧ ξ < s.residual v ∧ IsAllActiveIFP1 ξ vs (ifp1Step D c ξ v s)
@[simp] theorem isAllActiveIFP1_nil (ξ s) : IsAllActiveIFP1 D c ξ [] s ↔ True := .rfl
@[simp] theorem isAllActiveIFP1_cons (ξ v vs s) : IsAllActiveIFP1 D c ξ (v :: vs) s ↔ ¬ D.IsSink v
    ∧ ξ < s.residual v ∧ IsAllActiveIFP1 D c ξ vs (ifp1Step D c ξ v s) := .rfl
local notation "sIFP1[" D ", " c ", " ξ ", " l "]" => ifp1Steps D c ξ l (ifp1InitState _)
variable {c}
theorem ifp1Steps_initState_resolvent_invariant (hc0 : 0 ≤ c) (hc1 : c < 1) (ξ l) :
    let s := sIFP1[D, c, ξ, l]
    s.reserved + resP[D, c] *ᵥ s.residual = resP[D, c] *ᵥ (1 : V → ℝ) := by
  simpa [ifp1Steps_def] using foldl_res_inv (probTransMatrix_isColSubstochastic D) hc0 hc1 1 _
    (ifp1Step_or D c ξ) l (ifp1InitState V)
private lemma ifp1_res_eq (c ξ : ℝ) {w : V} : ∀ (l : List V), (∀ u ∈ l, w = u → D.IsSink u) → ∀ s,
    (ifp1Steps D c ξ l s).reserved w = s.reserved w
  | [], _, _ => rfl | u :: us, h, s => by
    rw [ifp1Steps_cons, ifp1_res_eq c ξ us (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]
    classical rw [ifp1Step_def]; split_ifs with hact
    · simp [Pi.single_eq_of_ne (fun hwu ↦ hact.1 (h u List.mem_cons_self hwu))]
    · rfl
@[simp] theorem ifp1Steps_initState_reserved_of_isSink (c ξ l) {d : V} (hd : D.IsSink d) :
    sIFP1[D, c, ξ, l].reserved d = 0 := by
  simpa using ifp1_res_eq D c ξ l (fun _ _ h ↦ h ▸ hd) (ifp1InitState V)
theorem inv_one_sub_smul_probTransMatrix_mulVec_single_of_isSink (hc0 : 0 ≤ c) (hc1 : c < 1) {d :
    V} (hd : D.IsSink d) : resP[D, c] *ᵥ e1[d] = e1[d] := by
  symm; refine Matrix.eq_inv_one_sub_smul_mulVec_of_isColSubstochastic
    (probTransMatrix_isColSubstochastic D) hc0 hc1 ?_
  ext i; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mulVec_single, probTransMatrix_col_of_isSink hd i, mul_zero,
    sub_zero]
theorem ifp1Steps_nonneg_and_mono (hc0 : 0 ≤ c) (ξ l) {s : PushState V} (hres : ∀ i, 0 ≤
    s.reserved i) (hrem : ∀ i, 0 ≤ s.residual i) : let s' := ifp1Steps D c ξ l s
    (∀ i, s.reserved i ≤ s'.reserved i) ∧ (∀ i, s.reserved i + s.residual i ≤ s'.reserved i +
      s'.residual i) ∧ (∀ i, 0 ≤ s'.reserved i) ∧ ∀ i, 0 ≤ s'.residual i :=
  have h := foldl_nn_mono (probTransMatrix_nonneg D) zero_le_one hc0 _ (ifp1Step_or D c ξ) l hres
    hrem; ⟨h.1, h.2.2.2 le_rfl, h.2.1, h.2.2.1⟩
private lemma one_le_ifp1_sum (hc0 : 0 ≤ c) (ξ l i) : 1 ≤ sIFP1[D, c, ξ, l].reserved i +
    sIFP1[D, c, ξ, l].residual i := by
  simpa using (ifp1Steps_nonneg_and_mono D hc0 ξ l (s := ifp1InitState V) (fun _ ↦ le_rfl)
    (fun _ ↦ zero_le_one)).2.1 i
theorem sum_ifp1Step_residual_eq_and_lt (hc1 : c < 1) {ξ v} {s : PushState V} (hv : ¬ D.IsSink v)
    (hact : ξ < s.residual v) : ∑ i : V, (ifp1Step D c ξ v s).residual i = (∑ i : V, s.residual i)
    - (1 - c) * s.residual v ∧ ∑ i : V, (ifp1Step D c ξ v s).residual i < (∑ i : V, s.residual i)
    - (1 - c) * ξ := by
  rw [ifp1Step_of_active D c hv hact]; suffices ∑ i : V, (ifp1RawStep D c v s).residual i =
      (∑ i : V, s.residual i) - (1 - c) * s.residual v from ⟨this,
    by linarith [mul_lt_mul_of_pos_left hact (sub_pos.mpr hc1)]⟩
  simp only [ifp1RawStep_residual, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, mulVec_single, sum_upd_zero,
    probTransMatrix_colSum_of_not_isSink hv, mul_one]; ring
theorem length_mul_le_card_of_isAllActiveIFP1 (hc0 : 0 ≤ c) (hc1 : c < 1) {ξ l} (hact :
    IsAllActiveIFP1 D c ξ l (ifp1InitState V)) : (l.length : ℝ) * ((1 - c) * ξ) ≤
    Fintype.card V := by
  simpa [Finset.sum_const, nsmul_eq_mul] using active_len_mul_le (step := ifp1Step D c ξ)
    (fun v vs s hs hrem ↦ by
      obtain ⟨hv, hξ, hvs⟩ := (isAllActiveIFP1_cons D c ξ v vs s).mp hs
      refine ⟨fun i ↦ ?_, (sum_ifp1Step_residual_eq_and_lt D hc1 hv hξ).2.le, hvs⟩
      rw [ifp1Step_of_active D c hv hξ]; exact res_nn (probTransMatrix_nonneg D) hc0 v hrem i)
    l (ifp1InitState V) (fun _ ↦ zero_le_one) hact
theorem ifp1Steps_discrepancy_eq (hc0 : 0 ≤ c) (hc1 : c < 1) (ξ l) :
    let s := sIFP1[D, c, ξ, l]; resP[D, c] *ᵥ (1 : V → ℝ) - (s.reserved + s.residual) =
      resP[D, c] *ᵥ ((c • P_M[D]) *ᵥ s.residual) := by
  dsimp only
  rw [← ifp1Steps_initState_resolvent_invariant D hc0 hc1 ξ l, add_sub_add_left_eq_sub]
  exact res_sub_self (probTransMatrix_isColSubstochastic D) hc0 hc1 _
theorem ifp1Steps_exact_convergence_of_nonSink_zero [Nonempty V] (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ξ l) : let s := sIFP1[D, c, ξ, l]
    (∀ v, ¬ D.IsSink v → s.residual v = 0) → s.reserved + s.residual = resP[D, c] *ᵥ (1 : V → ℝ)
      ∧ ifp1Normalize s = pageRankVec D c (uniformDist V) := by
  intro s hzero; have hdisc := ifp1Steps_discrepancy_eq D hc0 hc1 ξ l; dsimp only at hdisc
  rw [(smul_probTransMatrix_mulVec_congr_nonSink D c hzero).trans (Matrix.mulVec_zero _),
    Matrix.mulVec_zero] at hdisc; have heq := (sub_eq_zero.mp hdisc).symm
  have hsum : ∑ j : V, (s.reserved j + s.residual j) = ∑ j : V, (resP[D, c] *ᵥ (1 : V → ℝ)) j :=
    Finset.sum_congr rfl fun j _ ↦ congr_fun heq j
  exact ⟨heq, by rw [ifp1Normalize_def, hsum, heq,
    ← pageRankVec_uniformDist_eq_inv_sum_smul_resolvent_one D hc0 hc1]⟩
theorem l1Norm_pageRankVec_sub_ifp1Normalize_le [Nonempty V] (hc0 : 0 ≤ c) (hc1 : c < 1) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (l : List V) : let s := sIFP1[D, c, ξ, l]
    IsIFP1Converged D ξ s → 0 < ∑ j : V, (s.reserved j + s.residual j) ∧
      Matrix.l1Norm (pageRankVec D c (uniformDist V) - ifp1Normalize s) ≤ (2 * c / (1 - c)) *
        ξ := by
  intro s hconv; classical
  have hpos : 0 < ∑ j : V, (s.reserved j + s.residual j) := (Nat.cast_pos.mpr
    Fintype.card_pos).trans_le (by
      simpa using Finset.card_nsmul_le_sum univ (fun j ↦ s.reserved j + s.residual j) (1 : ℝ)
        fun j _ ↦ one_le_ifp1_sum D hc0 ξ l j)
  obtain ⟨_, _, hres_nn, hrem_nn⟩ := ifp1Steps_nonneg_and_mono D hc0 ξ l (s := ifp1InitState V)
    (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  have hw_nn : ∀ i, 0 ≤ ((c • P_M[D]) *ᵥ s.residual) i := fun i ↦ by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc0 ((probTransMatrix_isColSubstochastic D).mulVec_nonneg hrem_nn i)
  have hw_sum : ∑ i : V, ((c • P_M[D]) *ᵥ s.residual) i ≤ (c * ξ) * Fintype.card V := by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_probTransMatrix_mulVec]
    have hle : ∑ j ∈ univ.filter (¬ D.IsSink ·), s.residual j ≤ Fintype.card V * ξ :=
      ((Finset.sum_le_card_nsmul _ s.residual ξ fun j hj ↦ isIFP1Converged_iff.mp hconv j
        (mem_filter.mp hj).2).trans_eq (nsmul_eq_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hξ)
    exact (mul_le_mul_of_nonneg_left hle hc0).trans_eq (by ring)
  rw [ifp1Normalize_def]; exact ⟨hpos, ((l1_pr_sub_norm_le D hc0 hc1
    (fun i ↦ add_nonneg (hres_nn i) (hrem_nn i)) hw_nn (ifp1Steps_discrepancy_eq D hc0 hc1 ξ l)
    hw_sum).2 hpos).trans_eq (by ring)⟩
private lemma ifp1_predClosed (c ξ : ℝ) {S : Set V} (hcl : ∀ v ∈ S, ∀ u, D.Adj u v → u ∈ S) {s :
    PushState V} (hzero : ∀ u ∈ S, ¬ D.IsSink u → s.residual u = 0) : ∀ (l : List V), ∀ u ∈ S,
    (ifp1Steps D c ξ l s).residual u = s.residual u ∧ (ifp1Steps D c ξ l s).reserved u =
    s.reserved u
  | [], _, _ => ⟨rfl, rfl⟩ | w :: ws, u, hu => by
    have hstep : ∀ x ∈ S, (ifp1Step D c ξ w s).residual x = s.residual x ∧ (ifp1Step D c ξ w
      s).reserved x = s.reserved x := by
      classical rw [ifp1Step_def]; split_ifs with hact; swap; · exact fun _ _ ↦ ⟨rfl, rfl⟩
      by_cases hw : w ∈ S
      · simp [(by ext i <;> by_cases hi : i = w <;> simp [hi, hzero w hw hact.1] :
          ifp1RawStep D c w s = s)]
      · refine fun x hx ↦ ⟨?_, by simp [Pi.single_eq_of_ne (fun h : x = w ↦ hw (h ▸ hx))]⟩
        rw [ifp1RawStep_residual, upd_smul_ne _ _ (fun h : x = w ↦ hw (h ▸ hx)),
          probTransMatrix_apply_of_not_adj (mt (hcl x hx w) hw), mul_zero, add_zero]
    have hrec := ifp1_predClosed c ξ hcl
      (fun x hx hns ↦ (hstep x hx).1.trans (hzero x hx hns)) ws u hu
    exact ⟨hrec.1.trans (hstep u hu).1, hrec.2.trans (hstep u hu).2⟩
theorem ifp1RawStep_stabilizes_of_predecessors_zero (c ξ : ℝ) {S : Set V} (hcl : ∀ w ∈ S, ∀ u,
    D.Adj u w → u ∈ S) {v : V} (hloop : ¬ D.Adj v v) (hpred : ∀ u, D.Adj u v → u ∈ S) {s :
    PushState V} (hzero : ∀ u ∈ S, ¬ D.IsSink u → s.residual u = 0) (l : List V) : (∀ u ∈ S ∪ {v},
    ¬ D.IsSink u → (ifp1RawStep D c v s).residual u = 0) ∧ (ifp1Steps D c ξ l (ifp1RawStep D c v
    s)).residual v = 0 ∧ (ifp1Steps D c ξ l (ifp1RawStep D c v s)).reserved v = (ifp1RawStep D c v
    s).reserved v := by
  have hzv : (ifp1RawStep D c v s).residual v = 0 := by
    rw [ifp1RawStep_residual, upd_smul_self, probTransMatrix_apply_of_not_adj hloop, mul_zero]
  have hzero' : ∀ u ∈ S ∪ {v}, ¬ D.IsSink u → (ifp1RawStep D c v s).residual u = 0 := by
    rintro u (hu | rfl) hns; swap; · exact hzv
    by_cases huv : u = v; · exact huv ▸ hzv
    rw [ifp1RawStep_residual, upd_smul_ne _ _ huv, hzero u hu hns, zero_add]
    by_cases hvu : D.Adj v u
    · rw [hzero v (hcl u hu v hvu) (fun hs ↦ hs.not_adj u hvu), mul_zero, zero_mul]
    · rw [probTransMatrix_apply_of_not_adj hvu, mul_zero]
  have hst := ifp1_predClosed D c ξ (by
    rintro w (hw | rfl) u huw; exacts [Or.inl (hcl w hw u huw), Or.inl (hpred u huw)])
    hzero' l v (Or.inr rfl); exact ⟨hzero', hst.1.trans hzv, hst.2⟩
private lemma ifp1_sweep_ext (hc0 : 0 ≤ c) {ξ : ℝ} (hξ : ξ < 1) : ∀ (L : List V) {S : Set V} {sw :
    List V}, (∀ w ∈ S, ∀ u, D.Adj u w → u ∈ S) → (∀ w ∈ sw, w ∈ S) → (∀ v ∈ L, ¬ D.Adj v v ∧ ∀ u,
    D.Adj u v → u ∈ S) → (∀ u ∈ S, ¬ D.IsSink u → sIFP1[D, c, ξ, sw].residual u = 0) → ∀ u ∈ S ∪
    {w | w ∈ L}, ¬ D.IsSink u → sIFP1[D, c, ξ, sw ++ L].residual u = 0
  | [], _, _, _, _, _, hz, u, hu, hns => by simpa using hu.elim (fun h ↦ hz u h hns) (by simp)
  | v :: vs, S, sw, hcl, hsw, hL, hz, u, hu, hns => by
    obtain ⟨hloop, hpred⟩ := hL v List.mem_cons_self
    have hz' : ∀ x ∈ S ∪ {v}, ¬ D.IsSink x → sIFP1[D, c, ξ, sw ++ [v]].residual x = 0 := by
      rw [ifp1Steps_def, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ifp1Steps_def]
      by_cases hvS : v ∈ S
      · intro x hx hxns; have hxS : x ∈ S := hx.elim id fun h ↦ h ▸ hvS
        simpa using ((ifp1_predClosed D c ξ hcl hz [v] x hxS).1).trans (hz x hxS hxns)
      · by_cases hvs : D.IsSink v
        · classical rw [ifp1Step_def, ite_eq_right_iff.mpr fun h ↦ absurd hvs h.1]
          exact fun x hx hxns ↦ hx.elim (fun h ↦ hz x h hxns) fun h ↦ absurd (h ▸ hvs) hxns
        · have hr0 : sIFP1[D, c, ξ, sw].reserved v = 0 := by
            simpa using ifp1_res_eq D c ξ sw (w := v) (fun y hy (hvy : v = y) ↦ (hvS (hvy ▸ hsw y
              hy)).elim) (ifp1InitState V)
          rw [ifp1Step_of_active D c hvs (by linarith [one_le_ifp1_sum D hc0 ξ sw v])]
          exact (ifp1RawStep_stabilizes_of_predecessors_zero D c ξ hcl hloop hpred hz []).1
    simpa [List.append_assoc] using ifp1_sweep_ext hc0 hξ vs
      (by rintro w (hw | rfl) x hxw; exacts [Or.inl (hcl w hw x hxw), Or.inl (hpred x hxw)])
      (fun w hw ↦ (List.mem_append.mp hw).elim (Or.inl ∘ hsw w) fun h ↦
        Or.inr (List.mem_singleton.mp h))
      (fun w hw ↦ ⟨(hL w (List.mem_cons_of_mem _ hw)).1,
        fun x hxw ↦ Or.inl ((hL w (List.mem_cons_of_mem _ hw)).2 x hxw)⟩) hz' u
      (hu.elim (Or.inl ∘ Or.inl) fun h ↦ (List.mem_cons.mp h).elim (Or.inl ∘ Or.inr) Or.inr) hns
theorem exists_sweep_peeledSources_stabilizes (hc0 : 0 ≤ c) {ξ : ℝ} (hξ : ξ < 1) (k : ℕ) :
    ∃ sweep : List V, let s := sIFP1[D, c, ξ, sweep]
      (∀ v ∈ peeledSources D k, ¬ D.IsSink v → s.residual v = 0) ∧ ∀ (tail : List V), ∀ v ∈
        peeledSources D k, (ifp1Steps D c ξ tail s).reserved v = s.reserved v ∧ (ifp1Steps D c ξ
        tail s).residual v = s.residual v := by
  classical
  have hcl : ∀ m : ℕ, ∀ v ∈ peeledSources D m, ∀ u, D.Adj u v → u ∈ peeledSources D m := by
    rintro (_ | m) v hv u huv; · simp at hv
    · exact peeledSources_subset_succ D m (mem_peeledSources_succ_iff.mp hv u huv)
  have hstrong : ∀ m : ℕ, ∃ sw : List V, (∀ v ∈ sw, v ∈ peeledSources D m) ∧ ∀ v ∈ peeledSources D
    m, ¬ D.IsSink v → sIFP1[D, c, ξ, sw].residual v = 0 := by
    intro m; induction m with | zero => exact ⟨[], by simp, by simp⟩ | succ m ih =>
      obtain ⟨sw, hsw, hz⟩ := ih; let Lm := (univ.filter (· ∈ peeledSources D (m + 1))).toList
      refine ⟨sw ++ Lm, fun v hv ↦ (List.mem_append.mp hv).elim (fun h ↦ peeledSources_subset_succ
        D m (hsw v h)) (fun h ↦ (mem_filter.mp (Finset.mem_toList.mp h)).2), fun v hv hns ↦ ?_⟩
      exact ifp1_sweep_ext D hc0 hξ Lm (hcl m) hsw (fun w hw ↦
        let hwp := (mem_filter.mp (Finset.mem_toList.mp hw)).2
        ⟨not_adj_self_of_isIterativelyUnreferenced
          (isIterativelyUnreferenced_iff.mpr ⟨m + 1, hwp⟩), mem_peeledSources_succ_iff.mp hwp⟩)
        hz v (Or.inr (Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ v, hv⟩))) hns
  obtain ⟨sweep, _, hsweep⟩ := hstrong k
  exact ⟨sweep, hsweep, fun tail v hv ↦ (ifp1_predClosed D c ξ (hcl k) hsweep tail v hv).symm⟩
end IFP1
/-! ### 4. Algorithm 3: IFP2 and dangling push counts (§3.4) -/
section IFP2
variable {V : Type*} [Fintype V]
/-- Output normalization `(∑_j π̄_j)⁻¹ • π̄` of the reserved mass vector alone. -/
noncomputable def ifp2Normalize (s : PushState V) : V → ℝ :=
  (∑ j : V, s.reserved j)⁻¹ • s.reserved
theorem ifp2Normalize_def (s : PushState V) : ifp2Normalize s = (∑ j : V, s.reserved j)⁻¹ •
    s.reserved := by rfl
@[simp] theorem ifp2Normalize_apply (s : PushState V) (i : V) : ifp2Normalize s i = (∑ j : V,
    s.reserved j)⁻¹ * s.reserved i := by rfl
variable (D : Digraph V)
/-- Transition matrix invalidating all incoming arcs into dangling target vertices. -/
noncomputable def nonDanglingTransMatrix : Matrix V V ℝ := by
  classical exact Matrix.of fun u v ↦ if D.IsSink u then 0 else P_M[D] u v
theorem nonDanglingTransMatrix_def [DecidablePred D.IsSink] : nonDanglingTransMatrix D = Matrix.of
    fun u v ↦ if D.IsSink u then 0 else P_M[D] u v := by
  ext u v; simp only [nonDanglingTransMatrix, Matrix.of_apply]; congr
@[simp] theorem nonDanglingTransMatrix_apply_of_isSink {D : Digraph V} {u : V} (hu : D.IsSink u)
    (v : V) : nonDanglingTransMatrix D u v = 0 := by
  classical simpa [ite_eq_left_iff.mpr fun h ↦ absurd hu h] using
    congr_fun (congr_fun (nonDanglingTransMatrix_def D) u) v
@[simp] theorem nonDanglingTransMatrix_apply_of_not_isSink {D : Digraph V} {u : V} (hu : ¬
    D.IsSink u) (v : V) : nonDanglingTransMatrix D u v = P_M[D] u v := by
  classical simpa [ite_eq_right_iff.mpr fun h ↦ absurd h hu] using
    congr_fun (congr_fun (nonDanglingTransMatrix_def D) u) v
theorem nonDanglingTransMatrix_isColSubstochastic : (nonDanglingTransMatrix D).IsColSubstochastic
    := by
  rw [Matrix.isColSubstochastic_iff]; refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
  · by_cases hu : D.IsSink u; · simp [hu]
    · rw [nonDanglingTransMatrix_apply_of_not_isSink hu]; exact probTransMatrix_nonneg D u v
  · refine (Finset.sum_le_sum fun u _ ↦ ?_).trans
      ((probTransMatrix_isColSubstochastic D).colSum_le_one v)
    by_cases hu : D.IsSink u
    · rw [nonDanglingTransMatrix_apply_of_isSink hu]; exact probTransMatrix_nonneg D u v
    · simp [hu]
/-- Single-pass accumulation of reserved mass from incoming arcs onto all dangling vertices. -/
noncomputable def ifp2Phase2 (c : ℝ) (s : PushState V) : PushState V where
  reserved := by
    classical exact fun i ↦ if D.IsSink i then s.residual i + ∑ u ∈ univ.filter (D.Adj · i), c *
      s.reserved u / (D.outDegree u : ℝ) else s.reserved i
  residual := by classical exact fun i ↦ if D.IsSink i then 0 else s.residual i
theorem ifp2Phase2_def [DecidablePred D.IsSink] [DecidableRel D.Adj] (c s) : ifp2Phase2 D c s =
    ⟨fun i ↦ if D.IsSink i then s.residual i + ∑ u ∈ univ.filter (D.Adj · i), c * s.reserved u /
    (D.outDegree u : ℝ) else s.reserved i, fun i ↦ if D.IsSink i then 0 else s.residual i⟩ := by
  ext i <;> (rw [ifp2Phase2]; dsimp only; split_ifs <;> congr)
theorem ifp2Phase2_reserved_of_isSink [DecidableRel D.Adj] (c s) {d : V} (hd : D.IsSink d) :
    (ifp2Phase2 D c s).reserved d = s.residual d + ∑ u ∈ univ.filter (D.Adj · d), c * s.reserved u
    / (D.outDegree u : ℝ) := by
  classical rw [ifp2Phase2]; dsimp only; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hd hn]; congr
@[simp] theorem ifp2Phase2_reserved_of_not_isSink (c s) {v : V} (hv : ¬ D.IsSink v) : (ifp2Phase2
    D c s).reserved v = s.reserved v := by
  classical rw [ifp2Phase2]; dsimp only; exact ite_eq_right_iff.mpr fun hs ↦ absurd hs hv
@[simp] theorem ifp2Phase2_residual_of_isSink (c s) {d : V} (hd : D.IsSink d) : (ifp2Phase2 D c
    s).residual d = 0 := by
  classical rw [ifp2Phase2]; dsimp only; exact ite_eq_left_iff.mpr fun hn ↦ absurd hd hn
@[simp] theorem ifp2Phase2_residual_of_not_isSink (c s) {v : V} (hv : ¬ D.IsSink v) : (ifp2Phase2
    D c s).residual v = s.residual v := by
  classical rw [ifp2Phase2]; dsimp only; exact ite_eq_right_iff.mpr fun hs ↦ absurd hs hv
/-- Number of edge-push operations into dangling vertices along a vertex schedule `l`. -/
noncomputable def ifp1DanglingPushCount (l : List V) : ℕ := by
  classical exact (l.map fun v ↦ #(univ.filter fun d ↦ D.Adj v d ∧ D.IsSink d)).sum
theorem ifp1DanglingPushCount_def [DecidableRel D.Adj] [DecidablePred D.IsSink] (l) :
    ifp1DanglingPushCount D l = (l.map fun v ↦ #(univ.filter fun d ↦ D.Adj v d ∧ D.IsSink d)).sum
    := by rw [ifp1DanglingPushCount]; congr 1; exact List.map_congr_left fun _ _ ↦ by congr
/-- Number of incoming edge-push operations into dangling vertices in a single pass. -/
noncomputable def ifp2Phase2PushCount : ℕ := by
  classical exact ∑ d ∈ univ.filter D.IsSink, D.inDegree d
theorem ifp2Phase2PushCount_def [DecidablePred D.IsSink] : ifp2Phase2PushCount D = ∑ d ∈
    univ.filter D.IsSink, D.inDegree d := by rw [ifp2Phase2PushCount]; congr
theorem ifp2Phase2PushCount_eq_sum_filter [DecidableRel D.Adj] [DecidablePred D.IsSink] :
    ifp2Phase2PushCount D = ∑ v : V, #(univ.filter fun d ↦ D.Adj v d ∧ D.IsSink d) := by
  rw [ifp2Phase2PushCount_def]; simp_rw [D.inDegree_eq_card_filter, Finset.card_eq_sum_ones,
    Finset.sum_filter]; trans ∑ d : V, ∑ v : V, if D.IsSink d ∧ D.Adj v d then 1 else 0
  · refine Finset.sum_congr rfl fun d _ ↦ ?_; by_cases hs : D.IsSink d <;> simp [hs]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hs : D.IsSink d <;> by_cases ha : D.Adj v d <;> simp [hs, ha]
private lemma map_sum_eq_count [DecidableEq V] (f : V → ℕ) : ∀ l : List V, (l.map f).sum = ∑ v :
    V, l.count v * f v
  | [] => by simp | u :: us => by
    have h (v : V) : (u :: us).count v * f v = us.count v * f v + if v = u then f u else 0 := by
      by_cases hv : v = u; · subst hv; simp [Nat.succ_mul]
      · simp [hv, List.count_cons_of_ne (Ne.symm hv)]
    simp_rw [List.map_cons, List.sum_cons, map_sum_eq_count f us, h, Finset.sum_add_distrib,
      Finset.sum_ite_eq' univ u]; simp [add_comm]
private lemma dang_term_le [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    [DecidablePred D.IsSink] {l : List V} (hcover : ∀ v d : V, D.Adj v d → D.IsSink d → v ∈ l) (v
    : V) : #(univ.filter fun d ↦ D.Adj v d ∧ D.IsSink d) ≤ l.count v * #(univ.filter fun d ↦ D.Adj
    v d ∧ D.IsSink d) := by
  set k := #(univ.filter fun d ↦ D.Adj v d ∧ D.IsSink d)
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos; · simp [hk0]
  · obtain ⟨d, hd⟩ := Finset.card_pos.mp hkpos; obtain ⟨hadj, hsink⟩ := (mem_filter.mp hd).2
    simpa using Nat.mul_le_mul_right k (List.count_pos_iff.mpr (hcover v d hadj hsink))
theorem ifp2Phase2PushCount_le_ifp1DanglingPushCount {l : List V} (hcover : ∀ v d : V, D.Adj v d →
    D.IsSink d → v ∈ l) : ifp2Phase2PushCount D ≤ ifp1DanglingPushCount D l := by
  classical
  rw [ifp2Phase2PushCount_eq_sum_filter, ifp1DanglingPushCount_def, map_sum_eq_count]
  exact Finset.sum_le_sum fun v _ ↦ dang_term_le hcover v
theorem ifp2Phase2PushCount_lt_ifp1DanglingPushCount [DecidableEq V] {l : List V} (hcover : ∀ v d
    : V, D.Adj v d → D.IsSink d → v ∈ l) (hmult : ∃ v d : V, D.Adj v d ∧ D.IsSink d ∧ 2 ≤
    l.count v) : ifp2Phase2PushCount D < ifp1DanglingPushCount D l := by
  classical
  obtain ⟨v₀, d₀, hadj₀, hsink₀, hcnt₀⟩ := hmult
  rw [ifp2Phase2PushCount_eq_sum_filter, ifp1DanglingPushCount_def, map_sum_eq_count]
  refine Finset.sum_lt_sum (fun v _ ↦ dang_term_le hcover v) ⟨v₀, mem_univ v₀, ?_⟩
  have hkpos : 0 < #(univ.filter fun d ↦ D.Adj v₀ d ∧ D.IsSink d) := Finset.card_pos.mpr ⟨d₀,
    mem_filter.mpr ⟨mem_univ d₀, hadj₀, hsink₀⟩⟩
  exact (by omega : _ < 2 * _).trans_le (Nat.mul_le_mul_right _ hcnt₀)
variable [DecidableEq V] (c : ℝ)
/-- Raw single-vertex push step propagating mass exclusively to non-dangling target vertices. -/
noncomputable def ifp2Phase1RawStep (v : V) (s : PushState V) : PushState V :=
  ⟨s.reserved + Pi.single v (s.residual v),
    upd0[s.residual, v] + (c * s.residual v) • (nonDanglingTransMatrix D *ᵥ e1[v])⟩
theorem ifp2Phase1RawStep_def (v s) : ifp2Phase1RawStep D c v s = ⟨s.reserved + Pi.single v
    (s.residual v), upd0[s.residual, v] + (c * s.residual v) • (nonDanglingTransMatrix D *ᵥ
    e1[v])⟩ := by rfl
@[simp] theorem ifp2Phase1RawStep_reserved (v s) : (ifp2Phase1RawStep D c v s).reserved =
    s.reserved + Pi.single v (s.residual v) := by rfl
@[simp] theorem ifp2Phase1RawStep_residual (v s) : (ifp2Phase1RawStep D c v s).residual =
    upd0[s.residual, v] + (c * s.residual v) • (nonDanglingTransMatrix D *ᵥ e1[v]) := by rfl
/-- Guarded single-vertex push step onto non-dangling targets when `¬ D.IsSink v ∧ ξ < h_v`. -/
noncomputable def ifp2Phase1Step (ξ : ℝ) (v : V) (s : PushState V) : PushState V := by
  classical exact if ¬ D.IsSink v ∧ ξ < s.residual v then ifp2Phase1RawStep D c v s else s
theorem ifp2Phase1Step_def [DecidablePred D.IsSink] (ξ v s) : ifp2Phase1Step D c ξ v s = if ¬
    D.IsSink v ∧ ξ < s.residual v then ifp2Phase1RawStep D c v s else s := by
  rw [ifp2Phase1Step]; congr
/-- Schedule-driven execution of guarded non-dangling-target pushes along `l`. -/
noncomputable def ifp2Phase1Steps (ξ : ℝ) (l : List V) (s : PushState V) : PushState V :=
  l.foldl (fun acc v ↦ ifp2Phase1Step D c ξ v acc) s
theorem ifp2Phase1Steps_def (ξ l s) : ifp2Phase1Steps D c ξ l s = l.foldl (fun acc v ↦
    ifp2Phase1Step D c ξ v acc) s := by rfl
@[simp] theorem ifp2Phase1Steps_nil (ξ s) : ifp2Phase1Steps D c ξ [] s = s := by rfl
@[simp] theorem ifp2Phase1Steps_cons (ξ v l s) : ifp2Phase1Steps D c ξ (v :: l) s =
    ifp2Phase1Steps D c ξ l (ifp2Phase1Step D c ξ v s) := by rfl
local notation "sIFP1[" D ", " c ", " ξ ", " l "]" => ifp1Steps D c ξ l (ifp1InitState _)
local notation "sIFP2[" D ", " c ", " ξ ", " l "]" => ifp2Phase1Steps D c ξ l (ifp1InitState _)
variable {c}
theorem ifp2Phase1Steps_trace_identity (c ξ l) :
    let s₁ := sIFP1[D, c, ξ, l]; let s₂ := sIFP2[D, c, ξ, l]
    (∀ v : V, ¬ D.IsSink v → s₂.reserved v = s₁.reserved v ∧ s₂.residual v = s₁.residual v) ∧
      (IsIFP1Converged D ξ s₂ ↔ IsIFP1Converged D ξ s₁) ∧
      ∀ d : V, D.IsSink d → s₂.reserved d = 0 ∧ s₂.residual d = 1 := by
  dsimp only
  have hs : ∀ (L : List V) {d}, D.IsSink d → ∀ s : PushState V, (ifp2Phase1Steps D c ξ L
    s).reserved d = s.reserved d ∧ (ifp2Phase1Steps D c ξ L s).residual d = s.residual d := by
    intro L d hd; induction L with | nil => exact fun _ ↦ ⟨rfl, rfl⟩ | cons w ws ih =>
      intro s; rw [ifp2Phase1Steps_cons]
      have hstep : (ifp2Phase1Step D c ξ w s).reserved d = s.reserved d ∧ (ifp2Phase1Step D c ξ w
        s).residual d = s.residual d := by
        classical rw [ifp2Phase1Step_def]; split_ifs with hact; swap; · exact ⟨rfl, rfl⟩
        have hdw : d ≠ w := fun h ↦ hact.1 (h ▸ hd); simp [hd, hdw]
      exact ⟨(ih _).1.trans hstep.1, (ih _).2.trans hstep.2⟩
  have hns : ∀ (s₁ s₂ : PushState V), (∀ v, ¬ D.IsSink v → s₂.reserved v = s₁.reserved v ∧
    s₂.residual v = s₁.residual v) → ∀ v, ¬ D.IsSink v → (ifp2Phase1Steps D c ξ l s₂).reserved v =
    (ifp1Steps D c ξ l s₁).reserved v ∧ (ifp2Phase1Steps D c ξ l s₂).residual v = (ifp1Steps D c ξ
    l s₁).residual v := by
    intro s₁ s₂ hEq; induction l generalizing s₁ s₂ with | nil => exact hEq | cons w ws ih =>
      rw [ifp2Phase1Steps_cons, ifp1Steps_cons]; refine ih _ _ fun u hu ↦ ?_
      classical rw [ifp2Phase1Step_def, ifp1Step_def]
      by_cases hw : D.IsSink w; · simp [hw, hEq u hu]
      · have hwr := (hEq w hw).2; rw [hwr]; split_ifs; swap; · exact hEq u hu
        refine ⟨by simp [(hEq u hu).1, hwr], ?_⟩
        simp only [ifp2Phase1RawStep_residual, ifp1RawStep_residual, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mulVec_single, nonDanglingTransMatrix_apply_of_not_isSink hu, hwr]
        by_cases huw : u = w <;> simp [huw, (hEq u hu).2]
  have h0 := hns (ifp1InitState V) (ifp1InitState V) fun _ _ ↦ ⟨rfl, rfl⟩
  exact ⟨h0, forall_congr' fun v ↦ imp_congr_right fun hv ↦ by rw [(h0 v hv).2],
    fun d hd ↦ by simpa using hs l hd (ifp1InitState V)⟩
theorem ifp1Steps_residual_of_isSink [DecidableRel D.Adj] (c ξ l) {d : V} (hd : D.IsSink d) :
    let s₁ := sIFP1[D, c, ξ, l]
    s₁.residual d = 1 + ∑ u ∈ univ.filter (D.Adj · d), c * s₁.reserved u / (D.outDegree u : ℝ) :=
  by
  dsimp only; rw [← probTrans_mulVec_sum]
  suffices ∀ s : PushState V, s.residual d = 1 + ((c • P_M[D]) *ᵥ s.reserved) d → (ifp1Steps D c ξ
    l s).residual d = 1 + ((c • P_M[D]) *ᵥ (ifp1Steps D c ξ l s).reserved) d from this
    (ifp1InitState V) (by simp)
  intro s hs; induction l generalizing s with | nil => exact hs | cons v vs ih =>
    rw [ifp1Steps_cons]; refine ih _ ?_; classical rw [ifp1Step_def]; split_ifs with hact; swap
    · exact hs
    rw [ifp1RawStep_residual, upd_smul_ne _ _ (fun h : d = v ↦ hact.1 (h ▸ hd)),
      ifp1RawStep_reserved, (by ext u; by_cases huv : u = v <;> simp [huv] :
        Pi.single v (s.residual v) = s.residual v • e1[v]), Matrix.mulVec_add, Pi.add_apply, hs,
      Matrix.mulVec_smul, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mulVec_single, Matrix.smul_apply, smul_eq_mul]; ring
theorem ifp2Phase2_reserved_eq_ifp1Steps_of_isSink (c ξ l) {d : V} (hd : D.IsSink d) :
    let s₁ := sIFP1[D, c, ξ, l]; let s₂ := sIFP2[D, c, ξ, l]
    (ifp2Phase2 D c s₂).reserved d = s₁.residual d ∧
      (ifp2Phase2 D c s₂).reserved d = s₁.reserved d + s₁.residual d := by
  classical
  dsimp only; obtain ⟨hns, _, hs⟩ := ifp2Phase1Steps_trace_identity D c ξ l
  suffices h : (ifp2Phase2 D c sIFP2[D, c, ξ, l]).reserved d = sIFP1[D, c, ξ, l].residual d from
    ⟨h, by rw [h, ifp1Steps_initState_reserved_of_isSink D c ξ l hd, zero_add]⟩
  rw [ifp2Phase2_reserved_of_isSink D c _ hd, (hs d hd).2,
    ifp1Steps_residual_of_isSink D c ξ l hd]
  exact congr_arg (1 + ·) (Finset.sum_congr rfl fun u hu ↦ by
    rw [(hns u fun h ↦ h.not_adj d (mem_filter.mp hu).2).1])
private lemma ifp2_sub_and_nn (hc0 : 0 ≤ c) (ξ l) :
    let s₂' := ifp2Phase2 D c sIFP2[D, c, ξ, l]
    (sIFP1[D, c, ξ, l].reserved + sIFP1[D, c, ξ, l].residual) - s₂'.reserved = s₂'.residual ∧
      (∀ i, 0 ≤ s₂'.reserved i) ∧ ∀ i, 0 ≤ s₂'.residual i := by
  dsimp only; obtain ⟨hns, _, _⟩ := ifp2Phase1Steps_trace_identity D c ξ l
  obtain ⟨_, _, hres1, hrem1⟩ := ifp1Steps_nonneg_and_mono D hc0 ξ l (s := ifp1InitState V) (fun _
    ↦ le_rfl) (fun _ ↦ zero_le_one)
  refine ⟨funext fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hi : D.IsSink i
  · simp [hi, (ifp2Phase2_reserved_eq_ifp1Steps_of_isSink D c ξ l hi).2]
  · simp [hi, (hns i hi).1, (hns i hi).2]
  · rw [(ifp2Phase2_reserved_eq_ifp1Steps_of_isSink D c ξ l hi).1]; exact hrem1 i
  · rw [ifp2Phase2_reserved_of_not_isSink D c _ hi, (hns i hi).1]; exact hres1 i
  · simp [hi]
  · rw [ifp2Phase2_residual_of_not_isSink D c _ hi, (hns i hi).2]; exact hrem1 i
theorem ifp2_exact_convergence_of_nonSink_zero [Nonempty V] (hc0 : 0 ≤ c) (hc1 : c < 1) (ξ l) :
    let s₁ := sIFP1[D, c, ξ, l]; let s₂ := sIFP2[D, c, ξ, l]
    (∀ v, ¬ D.IsSink v → s₂.residual v = 0) →
      (ifp2Phase2 D c s₂).reserved = s₁.reserved + s₁.residual ∧
      (ifp2Phase2 D c s₂).reserved = resP[D, c] *ᵥ (1 : V → ℝ) ∧
      ifp2Normalize (ifp2Phase2 D c s₂) = ifp1Normalize s₁ ∧
      ifp2Normalize (ifp2Phase2 D c s₂) = pageRankVec D c (uniformDist V) := by
  intro s₁ s₂ hzero; obtain ⟨hns, _, _⟩ := ifp2Phase1Steps_trace_identity D c ξ l
  have hdiff := (ifp2_sub_and_nn D hc0 ξ l).1
  rw [(by ext i; by_cases hi : D.IsSink i <;> simp [hi, hzero] :
    (ifp2Phase2 D c s₂).residual = 0)] at hdiff; have heq1 := (sub_eq_zero.mp hdiff).symm
  obtain ⟨hres1, hpr1⟩ := ifp1Steps_exact_convergence_of_nonSink_zero D hc0 hc1 ξ l fun v hv ↦
    ((hns v hv).2).symm.trans (hzero v hv)
  have hnorm : ifp2Normalize (ifp2Phase2 D c s₂) = ifp1Normalize s₁ := by
    rw [ifp2Normalize_def, ifp1Normalize_def, heq1]; rfl
  exact ⟨heq1, heq1.trans hres1, hnorm, hnorm.trans hpr1⟩
theorem sum_ifp2Phase2_reserved_pos [Nonempty V] (hc0 : 0 ≤ c) (ξ l) :
    let s₂ := sIFP2[D, c, ξ, l]
    (((∃ d : V, D.IsSink d) ∨ ∃ v : V, 0 < s₂.reserved v) →
        0 < ∑ j : V, (ifp2Phase2 D c s₂).reserved j) ∧
      (ξ < 1 → IsIFP1Converged D ξ s₂ → 0 < ∑ j : V, (ifp2Phase2 D c s₂).reserved j) := by
  dsimp only; set s₂ := sIFP2[D, c, ξ, l]
  obtain ⟨hns, _, hs⟩ := ifp2Phase1Steps_trace_identity D c ξ l
  have hnn := (ifp2_sub_and_nn D hc0 ξ l).2.1
  have hmain : ((∃ d : V, D.IsSink d) ∨ ∃ v : V, 0 < s₂.reserved v) → 0 < ∑ j : V, (ifp2Phase2 D c
    s₂).reserved j := by
    rintro (⟨d, hd⟩ | ⟨v, hv⟩)
    · refine (zero_lt_one.trans_le ((ifp2Phase2_reserved_eq_ifp1Steps_of_isSink D c ξ l hd).2 ▸
        one_le_ifp1_sum D hc0 ξ l d)).trans_le (Finset.single_le_sum (fun j _ ↦ hnn j)
        (mem_univ d))
    · rw [← ifp2Phase2_reserved_of_not_isSink D c _ (fun h ↦ lt_irrefl 0 ((hs v h).1 ▸ hv))] at hv
      exact hv.trans_le (Finset.single_le_sum (fun j _ ↦ hnn j) (mem_univ v))
  refine ⟨hmain, fun hξ1 hconv ↦ hmain ?_⟩; obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases hv₀ : D.IsSink v₀; · exact Or.inl ⟨v₀, hv₀⟩
  · exact Or.inr ⟨v₀, by linarith [(hns v₀ hv₀).1, (hns v₀ hv₀).2, one_le_ifp1_sum D hc0 ξ l v₀,
      isIFP1Converged_iff.mp hconv v₀ hv₀]⟩
theorem l1Norm_pageRankVec_sub_ifp2Normalize_le [Nonempty V] (hc0 : 0 ≤ c) (hc1 : c < 1) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (l : List V) : let s₂ := sIFP2[D, c, ξ, l]
    IsIFP1Converged D ξ s₂ → Matrix.l1Norm (resP[D, c] *ᵥ (1 : V → ℝ) - (ifp2Phase2 D c
    s₂).reserved) ≤ (1 / (1 - c)) * (Fintype.card V : ℝ) * ξ ∧ (0 < ∑ j : V, (ifp2Phase2 D c
    s₂).reserved j → Matrix.l1Norm (pageRankVec D c (uniformDist V) - ifp2Normalize (ifp2Phase2 D
    c s₂)) ≤ (2 / (1 - c)) * ξ) := by
  intro s₂ hconv; set s₂' := ifp2Phase2 D c s₂
  obtain ⟨hns, _, _⟩ := ifp2Phase1Steps_trace_identity D c ξ l
  obtain ⟨hs, hres_nn, hr_nn⟩ := ifp2_sub_and_nn D hc0 ξ l
  have hd := ifp1Steps_discrepancy_eq D hc0 hc1 ξ l; dsimp only at hd
  rw [smul_probTransMatrix_mulVec_congr_nonSink D c (r₂ := s₂'.residual) fun v hv ↦ by
    rw [ifp2Phase2_residual_of_not_isSink D c _ hv, (hns v hv).2]] at hd
  have hdisc : resP[D, c] *ᵥ (1 : V → ℝ) - s₂'.reserved = resP[D, c] *ᵥ s₂'.residual := by
    rw [← sub_add_cancel (resP[D, c] *ᵥ s₂'.residual) s₂'.residual,
      res_sub_self (probTransMatrix_isColSubstochastic D) hc0 hc1, ← hd, ← hs]; abel
  have hr_sum : ∑ i : V, s₂'.residual i ≤ ξ * Fintype.card V := by
    simpa [nsmul_eq_mul, mul_comm] using Finset.sum_le_card_nsmul univ s₂'.residual ξ fun i _ ↦ by
      by_cases hi : D.IsSink i <;> simp [s₂', hi, hξ, isIFP1Converged_iff.mp hconv i]
  obtain ⟨hl1, hpr⟩ := l1_pr_sub_norm_le D hc0 hc1 hres_nn hr_nn hdisc hr_sum
  exact ⟨hl1.trans_eq (by ring), fun hpos ↦ by
    rw [ifp2Normalize_def]; exact (hpr hpos).trans_eq (by ring)⟩
end IFP2
/-! ### 5. Concrete execution verification on `finThreeWitnessDigraph` -/
theorem finThreeWitnessDigraph_algorithms_verification :
    let G := finThreeWitnessDigraph; let s₀ := ifp1InitState (Fin 3)
    Nonempty (ThreadPartition G 2) ∧ IsAllActiveIFP1 G (1 / 2) 0 [0, 1] s₀ ∧
      IsIFP1Converged G 0 (ifp1Steps G (1 / 2) 0 [0, 1] s₀) ∧
      IsIFP1Converged G 0 (ifp2Phase1Steps G (1 / 2) 0 [0, 1] s₀) ∧
      ifp1Normalize (ifp1Steps G (1 / 2) 0 [0, 1] s₀) = ![(4 / 17 : ℝ), 6 / 17, 7 / 17] ∧
      ifp2Normalize (ifp2Phase2 G (1 / 2) (ifp2Phase1Steps G (1 / 2) 0 [0, 1] s₀)) =
        ![(4 / 17 : ℝ), 6 / 17, 7 / 17] ∧
      ifp2Phase2PushCount G < ifp1DanglingPushCount G [1, 0, 1] := by
  dsimp only; set G := finThreeWitnessDigraph; set s₀ : PushState (Fin 3) := ifp1InitState (Fin 3)
  obtain ⟨_, _, _, hnd0', _, hwd1, hd2', _, _, hpr, _⟩ := finThreeWitnessDigraph_properties
  have hnd0 : ¬ G.IsSink 0 := mt isDanglingVertex_iff.mpr hnd0'
  have hnd1 : ¬ G.IsSink 1 := mt isDanglingVertex_iff.mpr (isWeakDanglingVertex_iff.mp hwd1).2
  have hd2 : G.IsSink 2 := isDanglingVertex_iff.mp hd2'
  have hs0 := ifp1Step_of_active G (1 / 2) hnd0 (by simp [s₀] : (0 : ℝ) < s₀.residual 0)
  have hs1_pos : (0 : ℝ) < (ifp1RawStep G (1 / 2) 0 s₀).residual 1 := by
    dsimp only [s₀]; rw [ifp1RawStep_residual, upd_smul_ne _ _ (by decide),
      ifp1InitState_residual, Pi.one_apply, Pi.one_apply]; linarith [probTransMatrix_nonneg G 1 0]
  have hs1 := ifp1Step_of_active G (1 / 2) hnd1 hs1_pos
  have hz1 : ∀ v : Fin 3, ¬ G.IsSink v → (ifp1Steps G (1 / 2) 0 [0, 1] s₀).residual v = 0 := by
    rw [ifp1Steps_cons, ifp1Steps_cons, ifp1Steps_nil, hs0, hs1]; intro v hv; fin_cases v
    · change (ifp1RawStep G (1 / 2) 1 (ifp1RawStep G (1 / 2) 0 s₀)).residual 0 = 0
      rw [ifp1RawStep_residual, upd_smul_ne _ _ (by decide), ifp1RawStep_residual, upd_smul_self,
        probTransMatrix_apply_of_not_adj (by simp [G]),
        probTransMatrix_apply_of_not_adj (by simp [G])]; ring
    · change (ifp1RawStep G (1 / 2) 1 (ifp1RawStep G (1 / 2) 0 s₀)).residual 1 = 0
      rw [ifp1RawStep_residual, upd_smul_self, probTransMatrix_apply_of_not_adj (by simp [G]),
        mul_zero]
    · exact absurd hd2 hv
  obtain ⟨hns, hconv_iff, _⟩ := ifp2Phase1Steps_trace_identity G (1 / 2) 0 [0, 1]
  have hconv1 : IsIFP1Converged G 0 _ := isIFP1Converged_iff.mpr fun v hv ↦ (hz1 v hv).le
  refine ⟨⟨ThreadPartition.ofAssign G fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩⟩,
    by rw [isAllActiveIFP1_cons, hs0, isAllActiveIFP1_cons, isAllActiveIFP1_nil]
       exact ⟨hnd0, by simp [s₀], hnd1, hs1_pos, trivial⟩, hconv1, hconv_iff.mpr hconv1,
    (ifp1Steps_exact_convergence_of_nonSink_zero G (by norm_num) (by norm_num) 0 [0, 1]
      hz1).2.trans hpr, (ifp2_exact_convergence_of_nonSink_zero G (by norm_num) (by norm_num) 0
      [0, 1] fun v hv ↦ (hns v hv).2.trans (hz1 v hv)).2.2.2.trans hpr,
    ifp2Phase2PushCount_lt_ifp1DanglingPushCount G ?_ ⟨1, 2, by decide, hd2, by decide⟩⟩
  intro v d hadj hsink; fin_cases d
  · exact absurd hsink hnd0
  · exact absurd hsink hnd1
  · fin_cases v <;> simp [G] at hadj ⊢
end Papers.arxiv_2302_03245
