module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v2),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_16257.Defs

/-!
# Local Linear Convergence of Type-`L` `FIFOPush` (`arXiv:2305.16257v2`)

Formalizes Section 4.1–4.2 and Appendix A.2 (`algo:fifo-push`, `algo:dummy-fifo-push-1`,
`lemma:A-1`, `inequ:upper-bound-1`, `inequ:34`, `inequ:lower-bound-r`, `thm:local-convergence`)
of Zhou, Sun, and Babanezhad (`arXiv:2305.16257v2`) under standard Lean axioms.

## Source correspondence

* `main.tex:316-346`, `appendix.tex:130-169`, `fig:active-queue-nodes` — Type-`L` `FIFOPush`.
* `appendix.tex:172-267` (`lemma:A-1`) — linear invariant `X_L = X_ε + X_L R_ε`.
* `main.tex:387-397`, `appendix.tex:274-352` (`thm:local-convergence`) — local linear bound.

## Conventions and clarifications

* `appendix.tex:319, 324` (`inequ:50`, `inequ:34`) writes `<` in per-epoch L1 contraction;
  equality holds when `𝒮_t = ℐ_t` (`inequ:36`), leaving Theorem 4.2 unchanged.
-/

public section
namespace Papers.arxiv_2305_16257
open Matrix BigOperators

/-- Record of an active epoch `t` in Type-`L` `FIFOPush` (`algo:dummy-fifo-push-1`). -/
@[ext] structure FIFOPushNormEpoch (V : Type*) where
  /-- Residual vector `r_t` at the start of epoch `t`. -/ resStart : V → ℝ
  /-- Nodup FIFO queue `𝒰_t` before the epoch sentinel. -/ queue : List V
  /-- Set `𝒮_t` of active vertices pushed during epoch `t`. -/ active : Finset V
/-- Output `(x_{s,ε}, r_{s,ε}, epochs)` of Type-`L` `FIFOPush` (`appendix.tex:157`). -/
@[ext] structure FIFOPushNormOutput (V : Type*) where
  /-- Returned estimate vector `x_{s,ε}`. -/ x : V → ℝ
  /-- Returned residual vector `r_{s,ε}`. -/ r : V → ℝ
  /-- Chronological trace of active epochs `1, ..., T`. -/ epochs : List (FIFOPushNormEpoch V)

private lemma list_map_sum_le {ι : Type*} :
    ∀ {L : List ι} {f g : ι → ℝ}, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _, _, _ => by simp
  | a :: tl, f, g, h => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (list_map_sum_le fun x hx ↦ h x (.tail a hx))

variable {V : Type*}
private noncomputable def listToFinset (L : List V) : Finset V := by classical exact L.toFinset
@[simp] private lemma mem_listToFinset (L : List V) (v : V) :
    v ∈ listToFinset L ↔ v ∈ L := by classical exact List.mem_toFinset
private noncomputable def singleOne (s : V) : V → ℝ := by classical exact Pi.single s 1
private lemma singleOne_self (s : V) : singleOne s s = 1 := by classical simp [singleOne]
private lemma singleOne_of_ne {s v : V} (h : v ≠ s) : singleOne s v = 0 := by
  classical exact Pi.single_eq_of_ne h 1
private lemma singleOne_nonneg (s v : V) : 0 ≤ singleOne s v := by
  classical exact (by simp only [singleOne, Pi.single_apply]; split_ifs <;> norm_num)
private noncomputable def pushEst (α : ℝ) (x r : V → ℝ) (u w : V) : ℝ := by
  classical exact if w = u then x u + α * r u else x w
private lemma pushEst_nn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {x r : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hr : ∀ v, 0 ≤ r v) (u v : V) : 0 ≤ pushEst α x r u v := by
  classical
  dsimp only [pushEst]; split_ifs; exacts [add_nonneg (hx u) (mul_nonneg hα.1.le (hr u)), hx v]

variable [Fintype V]
private lemma sum_singleOne (s : V) : (∑ v : V, singleOne s v) = 1 := by
  classical simp [singleOne]
private noncomputable def pushRes (G : EdgeWeightedGraph V) (α : ℝ) (r : V → ℝ) (u w : V) :
    ℝ := by
  classical exact if w = u then 0 else r w + (1 - α) * r u / G.weightedDeg u * G.weight u w
private noncomputable def pushQueue (G : EdgeWeightedGraph V) (u : V) (qRem qNext : List V) :
    List V := by
  classical exact qNext ++ (G.neighborFinset u).toList.filter fun v ↦ v ∉ qRem ∧ v ∉ qNext
private structure ScanRes (V : Type*) where (x r : V → ℝ) (qNext act : List V) (mass : ℝ)
private noncomputable def epochScan (G : EdgeWeightedGraph V) (ε α : ℝ) :
    List V → (V → ℝ) → (V → ℝ) → List V → ScanRes V
  | [], x, r, qNext => ⟨x, r, qNext, [], 0⟩
  | u :: qRem, x, r, qNext => by
      classical
      exact if ε * (G.degree u : ℝ) ≤ r u then
        let s := epochScan G ε α qRem (pushEst α x r u) (pushRes G α r u)
          (pushQueue G u qRem qNext)
        ⟨s.x, s.r, s.qNext, u :: s.act, r u + s.mass⟩
      else epochScan G ε α qRem x r qNext

section Helpers
variable {G : EdgeWeightedGraph V} {ε α : ℝ}
private lemma deg_ge_one (hG : G.HasPosDegrees) (u : V) : (1 : ℝ) ≤ (G.degree u : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt
    ((G.weightedDeg_pos_iff_degree_pos u).mp (G.hasPosDegrees_iff.mp hG u))
private lemma vol_mono (G : EdgeWeightedGraph V) {A B : Finset V} (h : A ⊆ B) :
    G.subsetVolume A ≤ G.subsetVolume B := G.subsetVolume_def A ▸ G.subsetVolume_def B ▸
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Nat.cast_nonneg _
private lemma vol_pos (hG : G.HasPosDegrees) {S : Finset V} (hS : S.Nonempty) :
    0 < G.subsetVolume S := let ⟨u, hu⟩ := hS; G.subsetVolume_def S ▸
  Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨u, hu, zero_lt_one.trans_le (deg_ge_one hG u)⟩
private lemma pushRes_ge_of_ne (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) {r : V → ℝ}
    (hr : ∀ v, 0 ≤ r v) {u w : V} (hwu : w ≠ u) : r w ≤ pushRes G α r u w := by
  classical exact (by simpa [pushRes, hwu] using mul_nonneg (div_nonneg (mul_nonneg
    (sub_pos.mpr hα.2).le (hr u)) (G.hasPosDegrees_iff.mp hG u).le) (G.weight_nonneg u w))
private lemma pushRes_nn (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) {r : V → ℝ}
    (hr : ∀ v, 0 ≤ r v) (u w : V) : 0 ≤ pushRes G α r u w := by
  classical exact (eq_or_ne w u).elim (fun h ↦ by simp [pushRes, h]) fun h ↦
    (hr w).trans (pushRes_ge_of_ne hG hα hr h)
private lemma pushRes_pos_of_adj (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) {r : V → ℝ}
    (hr : ∀ v, 0 ≤ r v) {u w : V} (hru : 0 < r u) (hadj : G.graph.Adj u w) :
    0 < pushRes G α r u w := by
  classical exact (by simpa [pushRes, (G.graph.ne_of_adj hadj).symm] using
    add_pos_of_nonneg_of_pos (hr w) (mul_pos (div_pos (mul_pos (sub_pos.mpr hα.2) hru)
      (G.hasPosDegrees_iff.mp hG u)) ((G.adj_iff_weight_pos u w).mp hadj)))
private lemma pushRes_sum (hG : G.HasPosDegrees) (α : ℝ) (r : V → ℝ) (u : V) :
    (∑ w : V, pushRes G α r u w) = (∑ w : V, r w) - α * r u := by
  classical exact (by rw [show (∑ w : V, pushRes G α r u w) = ∑ w : V, (r w -
    (if w = u then r u else 0) + (1 - α) * r u / G.weightedDeg u * G.weight u w) from
    Finset.sum_congr rfl fun w _ ↦ by by_cases h : w = u <;> simp [pushRes, h],
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← G.weightedDeg_def,
    div_mul_cancel₀ _ (G.hasPosDegrees_iff.mp hG u).ne']; simp [Finset.sum_ite_eq']; ring)
private lemma scan_mass (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    ∀ (q : List V) (x r : V → ℝ) (qNext : List V), (∀ v, 0 ≤ r v) →
      let s := epochScan G ε α q x r qNext; (∀ v, 0 ≤ s.r v) ∧ (∀ v, x v ≤ s.x v) ∧
        ((∑ v : V, s.r v) = (∑ v : V, r v) - α * s.mass) ∧ 0 ≤ s.mass ∧
        (s.act ≠ [] → ε ≤ s.mass)
  | [], _, r, _, hr => ⟨hr, fun _ ↦ le_rfl, by simp [epochScan], by simp [epochScan],
      fun h ↦ absurd rfl h⟩
  | u :: qRem, x, r, qNext, hr => by
      classical
      dsimp only; rw [epochScan]; split_ifs with hu
      · obtain ⟨h1, h2, h3, _, _⟩ := scan_mass hG hα hε qRem _ _ _ (pushRes_nn hG hα hr u)
        have hru : ε ≤ r u := by linarith [mul_le_mul_of_nonneg_left (deg_ge_one hG u) hε.le]
        refine ⟨h1, fun v ↦ le_trans (by by_cases hvu : v = u <;>
          simp [pushEst, hvu, mul_nonneg hα.1.le (hr u)]) (h2 v),
          by rw [h3, pushRes_sum hG α r u]; ring, by linarith, fun _ ↦ by linarith⟩
      · exact scan_mass hG hα hε qRem x r qNext hr
private lemma scan_floor_lt (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {q : List V} {x r : V → ℝ} (hr : ∀ v, 0 ≤ r v) (hne : (epochScan G ε α q x r []).act ≠ []) :
    Nat.floor ((∑ v : V, (epochScan G ε α q x r []).r v) / (α * ε)) <
      Nat.floor ((∑ v : V, r v) / (α * ε)) := by
  have hαε := mul_pos hα.1 hε
  obtain ⟨hr'_nn, _, hsum_eq, _, hpop⟩ := scan_mass hG hα hε q x r [] hr; have hpop' := hpop hne
  have hfl := Nat.floor_mono (show (∑ v : V, (epochScan G ε α q x r []).r v) / (α * ε) + 1 ≤
      (∑ v : V, r v) / (α * ε) by
    rw [div_add_one hαε.ne']; exact div_le_div_of_nonneg_right (by nlinarith [hα.1]) hαε.le)
  rw [Nat.floor_add_one (div_nonneg (Finset.sum_nonneg fun v _ ↦ hr'_nn v) hαε.le)] at hfl; omega
end Helpers

private def LoopCond (G : EdgeWeightedGraph V) (ε α : ℝ) (q : List V) (x r : V → ℝ) : Prop :=
  (epochScan G ε α q x r []).act ≠ [] ∧ G.HasPosDegrees ∧ α ∈ Set.Ioo 0 1 ∧ 0 < ε ∧ ∀ v, 0 ≤ r v
private noncomputable def epochLoop (G : EdgeWeightedGraph V) (ε α : ℝ) (q : List V)
    (x r : V → ℝ) : FIFOPushNormOutput V :=
  let step := epochScan G ε α q x r []
  @dite _ (LoopCond G ε α q x r) (Classical.propDecidable _) (fun _h ↦
    let rest := epochLoop G ε α step.qNext step.x step.r
    ⟨rest.x, rest.r, ⟨r, q, listToFinset step.act⟩ :: rest.epochs⟩) (fun _ ↦ ⟨x, r, []⟩)
termination_by Nat.floor ((∑ v : V, r v) / (α * ε))
decreasing_by exact scan_floor_lt _h.2.1 _h.2.2.1 _h.2.2.2.1 _h.2.2.2.2 _h.1
private lemma epochLoop_pos {G : EdgeWeightedGraph V} {ε α : ℝ} {q : List V} {x r : V → ℝ}
    (hc : LoopCond G ε α q x r) : epochLoop G ε α q x r =
      let step := epochScan G ε α q x r []; let rest := epochLoop G ε α step.qNext step.x step.r
      ⟨rest.x, rest.r, ⟨r, q, listToFinset step.act⟩ :: rest.epochs⟩ := by
  rw [epochLoop]; dsimp only; split_ifs; rfl
private lemma epochLoop_neg {G : EdgeWeightedGraph V} {ε α : ℝ} {q : List V} {x r : V → ℝ}
    (hc : ¬ LoopCond G ε α q x r) : epochLoop G ε α q x r = ⟨x, r, []⟩ := by
  rw [epochLoop]; dsimp only; split_ifs; rfl

/-- Type-`L` `FIFOPush(G, ε, α, s)` (`algo:fifo-push`, `algo:dummy-fifo-push-1`). -/
noncomputable def fifoPushNorm (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) :
    FIFOPushNormOutput V := epochLoop G ε α [s] 0 (singleOne s)
/-- Assembled estimation matrix `X_ε` whose column `s` is `(fifoPushNorm G ε α s).x`. -/
noncomputable def fifoPushNormEstMat (G : EdgeWeightedGraph V) (ε α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i s ↦ (fifoPushNorm G ε α s).x i
/-- Unfolding identity for `fifoPushNormEstMat`. -/
theorem fifoPushNormEstMat_def (G : EdgeWeightedGraph V) (ε α : ℝ) :
    fifoPushNormEstMat G ε α = Matrix.of fun i s ↦ (fifoPushNorm G ε α s).x i := by rfl
@[simp] theorem fifoPushNormEstMat_apply (G : EdgeWeightedGraph V) (ε α : ℝ) (i s : V) :
    fifoPushNormEstMat G ε α i s = (fifoPushNorm G ε α s).x i := by rfl
/-- Assembled residual matrix `R_ε` whose column `s` is `(fifoPushNorm G ε α s).r`. -/
noncomputable def fifoPushNormResMat (G : EdgeWeightedGraph V) (ε α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i s ↦ (fifoPushNorm G ε α s).r i
/-- Unfolding identity for `fifoPushNormResMat`. -/
theorem fifoPushNormResMat_def (G : EdgeWeightedGraph V) (ε α : ℝ) :
    fifoPushNormResMat G ε α = Matrix.of fun i s ↦ (fifoPushNorm G ε α s).r i := by rfl
@[simp] theorem fifoPushNormResMat_apply (G : EdgeWeightedGraph V) (ε α : ℝ) (i s : V) :
    fifoPushNormResMat G ε α i s = (fifoPushNorm G ε α s).r i := by rfl

/-! ### Linear invariant (`lemma:A-1`, `appendix.tex:172-267`) -/

private def IsNormInv [DecidableEq V] (G : EdgeWeightedGraph V) (α : ℝ) (X : Matrix V V ℝ) :
    Prop := X * ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) = α • 1
private lemma basicKernelNorm_isNormInv [DecidableEq V] {G : EdgeWeightedGraph V} {α : ℝ}
    (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) : IsNormInv G α (G.basicKernelNorm α) := by
  let A : Matrix V V ℝ := (1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)
  have hker : ∀ y : V → ℝ, A *ᵥ y = 0 → y = 0 := fun y hy ↦ by
    have hy_eq : y = (1 - α) • ((G.weight * G.invDegDiag) *ᵥ y) := sub_eq_zero.mp (by
      simpa [A, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hy)
    have hl1 : (∑ u : V, |((G.weight * G.invDegDiag) *ᵥ y) u|) ≤ ∑ v : V, |y v| := by
      refine (Finset.sum_le_sum fun u _ ↦ ?_).trans_eq (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_mul, ← Finset.sum_mul,
          show (∑ u : V, G.weight u v) = G.weightedDeg v from G.weightedDeg_def v ▸
            Finset.sum_congr rfl fun u _ ↦ G.weight_comm u v,
          mul_inv_cancel₀ (G.hasPosDegrees_iff.mp hG v).ne', one_mul]))
      rw [G.invDegDiag_def, invDiag_def, Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun v _ ↦ ?_)
      rw [Matrix.mul_diagonal, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (G.weight_nonneg u v),
        abs_of_nonneg (inv_nonneg.mpr (G.weightedDeg_nonneg v)), ← mul_assoc]
    have h1 : (∑ u : V, |y u|) = (1 - α) * ∑ u : V, |((G.weight * G.invDegDiag) *ᵥ y) u| := by
      nth_rw 1 [hy_eq]; simp [abs_mul, abs_of_pos (sub_pos.mpr hα.2), ← Finset.mul_sum]
    have hz : (∑ u : V, |y u|) = 0 := by
      nlinarith [hα.1, Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) ↦ abs_nonneg (y u),
        mul_le_mul_of_nonneg_left hl1 (sub_pos.mpr hα.2).le]
    exact funext fun u ↦ abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun v _ ↦ abs_nonneg (y v)).mp hz u (Finset.mem_univ u))
  rw [IsNormInv, G.basicKernelNorm_def, Matrix.smul_mul, Matrix.nonsing_inv_mul A
    (isUnit_iff_ne_zero.mpr fun h0 ↦
      let ⟨y, hne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0; hne (hker y hy0))]
private lemma push_lin_inv [DecidableEq V] {G : EdgeWeightedGraph V} {α : ℝ} {X : Matrix V V ℝ}
    (hX : IsNormInv G α X) (x r : V → ℝ) (u : V) :
    pushEst α x r u + X *ᵥ pushRes G α r u = x + X *ᵥ r := by
  have hr_diff : r - pushRes G α r u = r u •
      (((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) *ᵥ Pi.single u 1) := by
    ext w; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
      Matrix.col_apply, G.invDegDiag_def, invDiag_def, Matrix.mul_diagonal, G.weight_comm w u,
      Pi.single_apply]; dsimp only [pushRes]
    by_cases hwu : w = u <;> simp [hwu, div_eq_mul_inv]; ring
  have hmul : X *ᵥ (r - pushRes G α r u) = pushEst α x r u - x := by
    rw [hr_diff, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hX, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, mul_comm (r u) α]
    ext w; by_cases hwu : w = u <;> simp [pushEst, hwu]
  rw [Matrix.mulVec_sub, sub_eq_sub_iff_add_eq_add, add_comm (X *ᵥ r) x] at hmul; exact hmul.symm
private lemma scan_lin_inv [DecidableEq V] {G : EdgeWeightedGraph V} {ε α : ℝ} {X : Matrix V V ℝ}
    (hX : IsNormInv G α X) : ∀ (q : List V) (x r : V → ℝ) (qNext : List V),
      (epochScan G ε α q x r qNext).x + X *ᵥ (epochScan G ε α q x r qNext).r = x + X *ᵥ r
  | [], _, _, _ => by rfl
  | u :: qRem, x, r, qNext => by classical exact (by
      rw [epochScan]; split_ifs <;> [rw [scan_lin_inv hX qRem, push_lin_inv hX x r u];
        exact scan_lin_inv hX qRem x r qNext])
private lemma loop_lin_inv [DecidableEq V] {G : EdgeWeightedGraph V} {ε α : ℝ} {X : Matrix V V ℝ}
    (hX : IsNormInv G α X) (q : List V) (x r : V → ℝ) :
    (epochLoop G ε α q x r).x + X *ᵥ (epochLoop G ε α q x r).r = x + X *ᵥ r := by
  generalize hk : Nat.floor ((∑ v : V, r v) / (α * ε)) = k
  induction k using Nat.strong_induction_on generalizing q x r with | ind k ih =>
    by_cases hc : LoopCond G ε α q x r
    · rw [epochLoop_pos hc]; dsimp only; rw [ih _ (hk ▸ scan_floor_lt hc.2.1 hc.2.2.1
        hc.2.2.2.1 hc.2.2.2.2 hc.1) _ _ _ rfl, scan_lin_inv hX q x r []]
    · rw [epochLoop_neg hc]

/-- Generalized linear invariant `X e_s = x_{s,ε} + X r_{s,ε}` for any right-inverse `X` of
`I - (1 - α) W D⁻¹`. -/
theorem mulVec_single_eq_fifoPushNorm_add [DecidableEq V] {G : EdgeWeightedGraph V} (ε α : ℝ)
    {X : Matrix V V ℝ} (hX : X * ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) =
      α • (1 : Matrix V V ℝ)) (s : V) :
    X *ᵥ Pi.single s 1 = (fifoPushNorm G ε α s).x + X *ᵥ (fifoPushNorm G ε α s).r := by
  have hs1 : singleOne s = Pi.single s 1 := funext fun v ↦
    by by_cases h : v = s <;> simp [h, singleOne_self, singleOne_of_ne]
  rw [fifoPushNorm, loop_lin_inv hX [s] 0 (singleOne s), hs1, zero_add]
/-- Column-form linear invariant `X_L e_s = x_{s,ε} + X_L r_{s,ε}` (`main.tex:391`). -/
theorem basicKernelNorm_mulVec_single_eq [DecidableEq V] {G : EdgeWeightedGraph V} (ε : ℝ) {α : ℝ}
    (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (s : V) :
    G.basicKernelNorm α *ᵥ Pi.single s 1 =
      (fifoPushNorm G ε α s).x + G.basicKernelNorm α *ᵥ (fifoPushNorm G ε α s).r :=
  mulVec_single_eq_fifoPushNorm_add ε α (basicKernelNorm_isNormInv hG hα) s
/-- Matrix-form linear invariant `X_L = X_ε + X_L R_ε` (`lemma:A-1`, `appendix.tex:175`). -/
theorem basicKernelNorm_eq_estMat_add_mul_resMat {G : EdgeWeightedGraph V} (ε : ℝ) {α : ℝ}
    (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) : G.basicKernelNorm α =
      fifoPushNormEstMat G ε α + G.basicKernelNorm α * fifoPushNormResMat G ε α := by
  classical
  ext i s; have hcol := congr_fun (basicKernelNorm_mulVec_single_eq ε hG hα s) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
  simp [hcol, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-! ### Queue invariants, residual bounds, and local convergence (`thm:local-convergence`) -/

/-- L1 norm `‖r‖_1 = ∑_v |r_v|` of `r : V → ℝ` (`appendix.tex:287`). -/
def vecL1Norm (r : V → ℝ) : ℝ := ∑ v : V, |r v|
/-- Unfolding identity for `vecL1Norm`. -/
theorem vecL1Norm_def (r : V → ℝ) : vecL1Norm r = ∑ v : V, |r v| := by rfl
private lemma vecL1Norm_of_nonneg {r : V → ℝ} (hr : ∀ v, 0 ≤ r v) : vecL1Norm r = ∑ v : V, r v :=
  Finset.sum_congr rfl fun v _ ↦ abs_of_nonneg (hr v)
/-- Total active-push operation volume `R_T = ∑_{t=1}^T vol(𝒮_t)` (`main.tex:389`). -/
noncomputable def fifoPushNormTotalOps (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) : ℝ :=
  ((fifoPushNorm G ε α s).epochs.map fun ep ↦ G.subsetVolume ep.active).sum
/-- Unfolding identity for `fifoPushNormTotalOps`. -/
theorem fifoPushNormTotalOps_def (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) :
    fifoPushNormTotalOps G ε α s =
      ((fifoPushNorm G ε α s).epochs.map fun ep ↦ G.subsetVolume ep.active).sum := by rfl
/-- Average per-epoch active volume `vol(𝒮_{1:T}) = R_T / T` (`main.tex:391`). -/
noncomputable def fifoPushNormAvgVol (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) : ℝ :=
  fifoPushNormTotalOps G ε α s / ((fifoPushNorm G ε α s).epochs.length : ℝ)
/-- Unfolding identity for `fifoPushNormAvgVol`. -/
theorem fifoPushNormAvgVol_def (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) :
    fifoPushNormAvgVol G ε α s =
      fifoPushNormTotalOps G ε α s / ((fifoPushNorm G ε α s).epochs.length : ℝ) := by rfl
/-- Per-epoch local convergence ratio `η_t = vol(𝒮_t) / vol(ℐ_t)` (`main.tex:391`). -/
noncomputable def fifoPushNormEpochFactor (G : EdgeWeightedGraph V) (ep : FIFOPushNormEpoch V) :
    ℝ := G.subsetVolume ep.active / G.subsetVolume (vecSupport ep.resStart)
/-- Unfolding identity for `fifoPushNormEpochFactor`. -/
theorem fifoPushNormEpochFactor_def (G : EdgeWeightedGraph V) (ep : FIFOPushNormEpoch V) :
    fifoPushNormEpochFactor G ep =
      G.subsetVolume ep.active / G.subsetVolume (vecSupport ep.resStart) := by rfl
/-- Average local convergence factor `η_{1:T} = (∑_{t=1}^T η_t) / T` (`main.tex:391`). -/
noncomputable def fifoPushNormAvgFactor (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) : ℝ :=
  ((fifoPushNorm G ε α s).epochs.map (fifoPushNormEpochFactor G)).sum /
    ((fifoPushNorm G ε α s).epochs.length : ℝ)
/-- Unfolding identity for `fifoPushNormAvgFactor`. -/
theorem fifoPushNormAvgFactor_def (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) :
    fifoPushNormAvgFactor G ε α s = ((fifoPushNorm G ε α s).epochs.map
      (fifoPushNormEpochFactor G)).sum / ((fifoPushNorm G ε α s).epochs.length : ℝ) := by rfl
/-- Local constant `C_{α,T}` (`main.tex:391`, `appendix.tex:351`). -/
noncomputable def fifoPushNormConst (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) (uOf : V → V) :
    ℝ := 1 / (∑ v ∈ vecSupport (fifoPushNorm G ε α s).r,
  (1 - α) * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / G.weightedDeg (uOf v))
/-- Unfolding identity for `fifoPushNormConst`. -/
theorem fifoPushNormConst_def (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) (uOf : V → V) :
    fifoPushNormConst G ε α s uOf = 1 / (∑ v ∈ vecSupport (fifoPushNorm G ε α s).r,
      (1 - α) * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / G.weightedDeg (uOf v)) := by rfl

section Convergence
variable {G : EdgeWeightedGraph V} {ε α : ℝ}
private def ActiveNbr (G : EdgeWeightedGraph V) (ε α : ℝ) (x r : V → ℝ) : Prop :=
  (∃ v : V, 0 < r v) ∧ ∀ v : V, 0 < r v → ∃ u ∈ G.neighborFinset v, 0 < x u ∧
    (1 - α) * ε * (G.degree u : ℝ) * G.weight u v / G.weightedDeg u ≤ r v
private structure LoopInv (G : EdgeWeightedGraph V) (ε α : ℝ) (x0 r0 : V → ℝ)
    (out : FIFOPushNormOutput V) : Prop where
  (x_nn : ∀ v, 0 ≤ out.x v) (r_nn : ∀ v, 0 ≤ out.r v) (r_lt : ∀ v, out.r v < ε * (G.degree v : ℝ))
  pos_x : ∀ w, 0 < out.x w ↔ 0 < x0 w ∨ ∃ ep ∈ out.epochs, w ∈ ep.active
  ep_valid : ∀ ep ∈ out.epochs,
    ep.active.Nonempty ∧ ep.active ⊆ vecSupport ep.resStart ∧ ∀ v, 0 ≤ ep.resStart v
  acl : α * ε * (out.epochs.map fun ep ↦ G.subsetVolume ep.active).sum ≤
    (∑ v : V, r0 v) - (∑ v : V, out.r v)
  exp_le : (∑ v : V, out.r v) ≤
    Real.exp (-(α * (out.epochs.map (fifoPushNormEpochFactor G)).sum)) * (∑ v : V, r0 v)
  step_le : ∀ (i : ℕ) (ep : FIFOPushNormEpoch V), out.epochs[i]? = some ep →
    (∑ v : V, ((out.epochs[i + 1]?.map FIFOPushNormEpoch.resStart).getD out.r) v) ≤
      (1 - α * fifoPushNormEpochFactor G ep) * (∑ v : V, ep.resStart v)
  act : (ActiveNbr G ε α x0 r0 ∨ ∃ s, (∀ v ≠ s, r0 v = 0) ∧ out.epochs ≠ []) →
    ActiveNbr G ε α out.x out.r
private lemma push_activeNbr (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {x r : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hr : ∀ v, 0 ≤ r v) {u : V}
    (hu : ε * (G.degree u : ℝ) ≤ r u)
    (hprev : ∀ v : V, v ≠ u → 0 < r v → ∃ w ∈ G.neighborFinset v, 0 < x w ∧
      (1 - α) * ε * (G.degree w : ℝ) * G.weight w v / G.weightedDeg w ≤ r v) :
    ActiveNbr G ε α (pushEst α x r u) (pushRes G α r u) := by
  classical
  have hru := (mul_pos hε (zero_lt_one.trans_le (deg_ge_one hG u))).trans_le hu
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp ((G.card_neighborFinset u).symm ▸
    (G.weightedDeg_pos_iff_degree_pos u).mp (G.hasPosDegrees_iff.mp hG u))
  refine ⟨⟨v0, pushRes_pos_of_adj hG hα hr hru ((G.mem_neighborFinset_iff u v0).mp hv0)⟩, fun v
    hvp ↦ ?_⟩; have hvu : v ≠ u := fun h ↦ by subst h; simp [pushRes] at hvp
  dsimp only [pushRes] at hvp ⊢; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvu] at hvp ⊢
  by_cases hadj : G.graph.Adj u v
  · refine ⟨u, (G.mem_neighborFinset_iff v u).mpr ((G.graph.adj_comm u v).mp hadj),
      by simp [pushEst, add_pos_of_nonneg_of_pos (hx u) (mul_pos hα.1 hru)], ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      hu (sub_pos.mpr hα.2).le) (G.hasPosDegrees_iff.mp hG u).le) (G.weight_nonneg u v)
    linarith [hr v, show (1 - α) * ε * (G.degree u : ℝ) * G.weight u v / G.weightedDeg u =
      (1 - α) * (ε * (G.degree u : ℝ)) / G.weightedDeg u * G.weight u v by ring]
  · rw [G.weight_eq_zero_of_not_adj hadj, mul_zero, add_zero] at hvp ⊢
    obtain ⟨w, hwn, hxw, hwl⟩ := hprev v hvu hvp
    refine ⟨w, hwn, (eq_or_ne w u).elim (fun h ↦ by subst h; simp [pushEst,
      add_pos_of_nonneg_of_pos (hx w) (mul_pos hα.1 hru)]) fun h ↦ by simp [pushEst, h, hxw], hwl⟩
private lemma pushQueue_props (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {u : V} {qRem qNext : List V} {r : V → ℝ} (hqN : qNext.Nodup) (hu_qN : u ∉ qNext)
    (hdisj : ∀ v ∈ qNext, v ∉ qRem) (hr : ∀ v, 0 ≤ r v) (hqN_pos : ∀ v ∈ qNext, 0 < r v)
    (hq_inv : ∀ v, ε * (G.degree v : ℝ) ≤ r v → v ∈ u :: qRem ∨ v ∈ qNext)
    (hu : ε * (G.degree u : ℝ) ≤ r u) :
    (pushQueue G u qRem qNext).Nodup ∧ (∀ v ∈ pushQueue G u qRem qNext, v ∉ qRem) ∧
      (∀ v ∈ pushQueue G u qRem qNext, 0 < pushRes G α r u v) ∧
      (∀ v, ε * (G.degree v : ℝ) ≤ pushRes G α r u v →
        v ∈ qRem ∨ v ∈ pushQueue G u qRem qNext) := by
  classical
  have hru := (mul_pos hε (zero_lt_one.trans_le (deg_ge_one hG u))).trans_le hu
  refine ⟨List.nodup_append.mpr ⟨hqN, ((G.neighborFinset u).nodup_toList).filter _, fun a ha _
    hb hab ↦ by simp only [List.mem_filter, decide_eq_true_eq] at hb; exact hb.2.2 (hab ▸ ha)⟩,
    fun v hv ↦ (List.mem_append.mp hv).elim (hdisj v) fun h2 ↦
      (decide_eq_true_eq.mp (List.mem_filter.mp h2).2).1, fun v hv ↦ (List.mem_append.mp hv).elim
    (fun h1 ↦ (hqN_pos v h1).trans_le (pushRes_ge_of_ne hG hα hr fun h ↦ hu_qN (h ▸ h1)))
    fun h2 ↦ pushRes_pos_of_adj hG hα hr hru ((G.mem_neighborFinset_iff u v).mp
      (Finset.mem_toList.mp (List.mem_filter.mp h2).1)), fun v hv ↦ ?_⟩
  have hvu : v ≠ u := fun h ↦ by
    subst h; simp only [pushRes, ↓reduceIte] at hv
    linarith [mul_pos hε (zero_lt_one.trans_le (deg_ge_one hG v))]
  dsimp only [pushRes] at hv; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvu] at hv
  by_cases hadj : G.graph.Adj u v
  · exact Decidable.byCases Or.inl fun hrem ↦ Or.inr (Decidable.byCases (List.mem_append_left _)
      fun hqn ↦ List.mem_append_right _ (List.mem_filter.mpr ⟨Finset.mem_toList.mpr
        ((G.mem_neighborFinset_iff u v).mpr hadj), decide_eq_true_eq.mpr ⟨hrem, hqn⟩⟩))
  · rw [G.weight_eq_zero_of_not_adj hadj, mul_zero, add_zero] at hv; exact (hq_inv v hv).imp
      (fun h1 ↦ (List.mem_cons.mp h1).resolve_left hvu) (List.mem_append_left _)
private lemma scan_props (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    ∀ (q : List V) (x r : V → ℝ) (qNext : List V), q.Nodup → qNext.Nodup →
      (∀ v ∈ qNext, v ∉ q) → (∀ v, 0 ≤ x v) → (∀ v, 0 ≤ r v) → (∀ v ∈ qNext, 0 < r v) →
      (∀ v, ε * (G.degree v : ℝ) ≤ r v → v ∈ q ∨ v ∈ qNext) →
      let step := epochScan G ε α q x r qNext
      step.qNext.Nodup ∧ (∀ v ∈ step.qNext, 0 < step.r v) ∧
        (∀ v, ε * (G.degree v : ℝ) ≤ step.r v → v ∈ step.qNext) ∧ step.act.Sublist q ∧
        (∀ v ∈ q, ε * (G.degree v : ℝ) ≤ r v → v ∈ step.act) ∧
        ε * G.subsetVolume (listToFinset step.act) ≤ step.mass ∧
        (∑ w ∈ listToFinset step.act, r w) ≤ step.mass ∧
        (∀ w : V, 0 < step.x w ↔ 0 < x w ∨ w ∈ step.act) ∧
        ((ActiveNbr G ε α x r ∨ ∃ s, (∀ v ≠ s, r v = 0) ∧ step.act ≠ []) →
          ActiveNbr G ε α step.x step.r)
  | [], _, _, qNext, _, hqN, _, _, _, hqN_pos, hq_inv => ⟨hqN, hqN_pos,
      fun v hv ↦ (hq_inv v hv).resolve_left List.not_mem_nil, List.Sublist.slnil,
      by simp [epochScan, listToFinset]⟩
  | u :: qRem, x, r, qNext, hq, hqN, hdisj, hx, hr, hqN_pos, hq_inv => by
      classical
      obtain ⟨hu_qRem, hqRem⟩ := List.nodup_cons.mp hq
      have hdisj_rem : ∀ v ∈ qNext, v ∉ qRem := fun v hv hm ↦ hdisj v hv (.tail u hm)
      dsimp only; rw [epochScan]; split_ifs with hu
      · have hru := (mul_pos hε (zero_lt_one.trans_le (deg_ge_one hG u))).trans_le hu
        obtain ⟨hqN', hdisj', hqN'_pos, hq_inv'⟩ := pushQueue_props hG hα hε hqN
          (fun h ↦ hdisj u h List.mem_cons_self) hdisj_rem hr hqN_pos hq_inv hu
        obtain ⟨hn1, hn2, hn3, hsub, hmem, hvol, hsum, hpos_x, hact_p⟩ := scan_props hG hα hε
          qRem _ _ _ hqRem hqN' hdisj' (pushEst_nn hα hx hr u) (pushRes_nn hG hα hr u)
          hqN'_pos hq_inv'
        let tail := (epochScan G ε α qRem (pushEst α x r u) (pushRes G α r u)
          (pushQueue G u qRem qNext)).act
        have hu_tail : u ∉ listToFinset tail := fun hm ↦
          hu_qRem (hsub.subset ((mem_listToFinset _ _).mp hm))
        have hcons : listToFinset (u :: tail) = insert u (listToFinset tail) := by ext w; simp
        have hle : (∑ w ∈ listToFinset tail, r w) ≤ ∑ w ∈ listToFinset tail, pushRes G α r u w :=
          Finset.sum_le_sum fun w hw ↦ pushRes_ge_of_ne hG hα hr fun h ↦ hu_tail (h ▸ hw)
        refine ⟨hn1, hn2, hn3, List.Sublist.cons_cons u hsub, fun v hv hge ↦ (eq_or_ne v u).elim
          (· ▸ List.mem_cons_self) fun hvu ↦ .tail u (hmem v ((List.mem_cons.mp hv).resolve_left
          hvu) (hge.trans (pushRes_ge_of_ne hG hα hr hvu))), ?_, ?_, fun w ↦ ?_, fun ha ↦ hact_p
          (.inl (push_activeNbr hG hα hε hx hr hu fun v hvu hvp ↦ ha.elim (fun h ↦ h.2 v hvp)
            fun ⟨s, hr0, _⟩ ↦ if hus : u = s then absurd (hr0 v (hus ▸ hvu)) (ne_of_gt hvp)
            else by linarith [hr0 u hus]))⟩
        · dsimp only; rw [hcons, G.subsetVolume_def, Finset.sum_insert hu_tail,
            ← G.subsetVolume_def, mul_add]; linarith
        · dsimp only; rw [hcons, Finset.sum_insert hu_tail]; linarith
        · dsimp only; rw [hpos_x w, List.mem_cons]; by_cases hwu : w = u <;>
            simp [pushEst, hwu, add_pos_of_nonneg_of_pos (hx u) (mul_pos hα.1 hru)]
      · have hs := scan_props hG hα hε qRem x r qNext hqRem hqN hdisj_rem hx hr hqN_pos
          fun v hv ↦ (hq_inv v hv).imp
            (fun h1 ↦ (List.mem_cons.mp h1).resolve_left (by rintro rfl; exact hu hv)) id
        exact ⟨hs.1, hs.2.1, hs.2.2.1, List.Sublist.cons u hs.2.2.2.1, fun v hv hge ↦
          hs.2.2.2.2.1 v ((List.mem_cons.mp hv).resolve_left fun h ↦ hu (h ▸ hge)) hge,
          hs.2.2.2.2.2⟩
private lemma loop_main_inv (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {q : List V} {x r : V → ℝ} (hq : q.Nodup) (hx : ∀ v, 0 ≤ x v) (hr : ∀ v, 0 ≤ r v)
    (hq_pos : ∀ v ∈ q, 0 < r v) (hq_inv : ∀ v, ε * (G.degree v : ℝ) ≤ r v → v ∈ q) :
    LoopInv G ε α x r (epochLoop G ε α q x r) := by
  classical
  generalize hk : Nat.floor ((∑ v : V, r v) / (α * ε)) = k
  induction k using Nat.strong_induction_on generalizing q x r with | ind k ih =>
    let step := epochScan G ε α q x r []
    obtain ⟨hq'_n, hq'_p, hq'_i, hsub, hmem, hvol_p, hsum_p, hpos_x, hact_p⟩ :=
      scan_props hG hα hε q x r [] hq List.nodup_nil (fun _ h ↦ by simp at h) hx hr
        (fun _ h ↦ by simp at h) fun v hv ↦ Or.inl (hq_inv v hv)
    by_cases hne : step.act ≠ []
    · rw [epochLoop_pos ⟨hne, hG, hα, hε, hr⟩]; dsimp only
      obtain ⟨hr'_nn, hx_le, hsum_eq, _⟩ := scan_mass hG hα hε q x r [] hr
      let S : Finset V := listToFinset step.act; let I : Finset V := vecSupport r
      obtain ⟨u0, _, heq0⟩ := List.exists_cons_of_ne_nil hne
      have hS_ne : S.Nonempty := ⟨u0, (mem_listToFinset _ _).mpr (heq0 ▸ List.mem_cons_self)⟩
      have hS_sub : S ⊆ I := fun v hv ↦ (mem_vecSupport_iff r v).mpr
        (ne_of_gt (hq_pos v (hsub.subset ((mem_listToFinset _ _).mp hv))))
      have hvol_sp : G.subsetVolume I = G.subsetVolume S + G.subsetVolume (I \ S) := by
        simp only [G.subsetVolume_def]
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub]
      have hsum_sp : (∑ v : V, r v) = (∑ u ∈ S, r u) + ∑ v ∈ I \ S, r v := by
        rw [← Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ not_not.mp
          ((mem_vecSupport_iff r v).not.mp hv),
          ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub]
      have hrest : (∑ v ∈ I \ S, r v) ≤ ε * G.subsetVolume (I \ S) := by
        rw [G.subsetVolume_def, Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_
        by_contra hge; push Not at hge; exact (Finset.mem_sdiff.mp hv).2
          ((mem_listToFinset _ _).mpr (hmem v (hq_inv v hge.le) hge.le))
      let ep0 : FIFOPushNormEpoch V := ⟨r, q, S⟩; have hSp := vol_pos hG hS_ne
      have heta_p : fifoPushNormEpochFactor G ep0 * (∑ v : V, r v) ≤ step.mass := by
        rw [fifoPushNormEpochFactor_def, div_mul_eq_mul_div, div_le_iff₀ (hvol_sp ▸
          add_pos_of_pos_of_nonneg hSp (G.subsetVolume_nonneg _)), hsum_sp, hvol_sp, mul_add,
          mul_add]; nlinarith [G.subsetVolume_nonneg (I \ S), hSp.le, hrest, hvol_p, hsum_p]
      have hcontr : (∑ v : V, step.r v) ≤ (1 - α * fifoPushNormEpochFactor G ep0) *
          (∑ v : V, r v) := by rw [hsum_eq]; linarith [mul_le_mul_of_nonneg_left heta_p hα.1.le]
      have ih' := ih _ (hk ▸ scan_floor_lt hG hα hε hr hne) hq'_n
        (fun v ↦ (hx v).trans (hx_le v)) hr'_nn hq'_p hq'_i rfl
      refine ⟨ih'.x_nn, ih'.r_nn, ih'.r_lt, fun w ↦ ?_, fun ep hep ↦ (List.mem_cons.mp hep).elim
        (· ▸ ⟨hS_ne, hS_sub, hr⟩) (ih'.ep_valid ep), ?_, ?_, ?_, fun ha ↦ ?_⟩
      · dsimp only; rw [ih'.pos_x w, hpos_x w]; simp only [List.mem_cons, or_and_right, exists_or,
          exists_eq_left, mem_listToFinset]; tauto
      · dsimp only; simp only [List.map_cons, List.sum_cons, mul_add]
        linarith [ih'.acl, hsum_eq, mul_le_mul_of_nonneg_left hvol_p hα.1.le]
      · dsimp only; simp only [List.map_cons, List.sum_cons]
        have h1m : 1 - α * fifoPushNormEpochFactor G ep0 ≤
            Real.exp (-(α * fifoPushNormEpochFactor G ep0)) := by
          linarith [Real.add_one_le_exp (-(α * fifoPushNormEpochFactor G ep0))]
        refine ih'.exp_le.trans ((mul_le_mul_of_nonneg_left (hcontr.trans
          (mul_le_mul_of_nonneg_right h1m (Finset.sum_nonneg fun v _ ↦ hr v)))
          (Real.exp_pos _).le).trans_eq
          (by rw [← mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring))
      · intro i ep hget; dsimp only at hget ⊢
        refine Nat.casesOn i (fun h0 ↦ ?_) (fun j hj ↦ by simpa using ih'.step_le j ep hj) hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0; dsimp only
        by_cases hc : LoopCond G ε α step.qNext step.x step.r <;>
          [rw [epochLoop_pos hc]; rw [epochLoop_neg hc]] <;> simpa using hcontr
      · rcases ha with ha | ⟨s, hs, _⟩
        exacts [ih'.act (.inl (hact_p (.inl ha))), ih'.act (.inl (hact_p (.inr ⟨s, hs, hne⟩)))]
    · rw [epochLoop_neg fun hc ↦ hne hc.1]; push Not at hne
      refine ⟨hx, hr, fun v ↦ ?_, by simp, by simp, by simp, by simp, by simp, fun ha ↦ ?_⟩
      · dsimp only; by_contra hge; push Not at hge
        have hv := hmem v (hq_inv v hge) hge; change v ∈ step.act at hv; simp [hne] at hv
      · rcases ha with h | ⟨_, _, hne'⟩; exacts [h, absurd rfl hne']
private lemma norm_inv (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε) (s : V) :
    LoopInv G ε α 0 (singleOne s) (fifoPushNorm G ε α s) := by
  rw [fifoPushNorm]
  refine loop_main_inv hG hα hε (List.nodup_singleton s) (fun _ ↦ le_rfl) (singleOne_nonneg s)
    (fun v hv ↦ by rcases List.mem_singleton.mp hv with rfl; simp [singleOne_self]) fun v hv ↦
      (eq_or_ne v s).elim (List.mem_singleton.mpr ·) fun hvs ↦ by
        rw [singleOne_of_ne hvs] at hv
        linarith [mul_pos hε (zero_lt_one.trans_le (deg_ge_one hG v))]

/-- Nonnegativity `0 ≤ x_{s,ε}(i)` of Type-`L` `FIFOPush` estimates (`lemma:A-1`). -/
theorem fifoPushNorm_x_nonneg (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (s i : V) : 0 ≤ (fifoPushNorm G ε α s).x i := (norm_inv hG hα hε s).x_nn i
/-- Nonnegativity `0 ≤ r_{s,ε}(i)` of Type-`L` `FIFOPush` residuals (`lemma:A-1`). -/
theorem fifoPushNorm_r_nonneg (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (s i : V) : 0 ≤ (fifoPushNorm G ε α s).r i := (norm_inv hG hα hε s).r_nn i
/-- Residual termination bound `r_{s,ε}(i) < ε d_i` (`lemma:A-1`, `appendix.tex:177`). -/
theorem fifoPushNorm_r_lt (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (s i : V) : (fifoPushNorm G ε α s).r i < ε * (G.degree i : ℝ) := (norm_inv hG hα hε s).r_lt i
/-- Entrywise nonnegativity `0 ≤ X_ε(i, s)` (`lemma:A-1`, `appendix.tex:177`). -/
theorem fifoPushNormEstMat_nonneg (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (i s : V) : 0 ≤ fifoPushNormEstMat G ε α i s := fifoPushNorm_x_nonneg hG hα hε s i
/-- Entrywise nonnegativity `0 ≤ R_ε(i, s)` (`lemma:A-1`, `appendix.tex:177`). -/
theorem fifoPushNormResMat_nonneg (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (i s : V) : 0 ≤ fifoPushNormResMat G ε α i s := fifoPushNorm_r_nonneg hG hα hε s i
/-- Entrywise upper bound `R_ε(i, s) < ε d_i` (`lemma:A-1`, `appendix.tex:177`). -/
theorem fifoPushNormResMat_lt (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (i s : V) : fifoPushNormResMat G ε α i s < ε * (G.degree i : ℝ) :=
  fifoPushNorm_r_lt hG hα hε s i
/-- Support characterization `w ∈ supp(x_{s,ε})` (`main.tex:394`). -/
theorem mem_vecSupport_fifoPushNorm_x_iff (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (s w : V) : w ∈ vecSupport (fifoPushNorm G ε α s).x ↔
      ∃ ep ∈ (fifoPushNorm G ε α s).epochs, w ∈ ep.active := by
  have hm := norm_inv hG hα hε s; rw [mem_vecSupport_iff, ← show 0 < (fifoPushNorm G ε α s).x w ↔
    ∃ ep ∈ (fifoPushNorm G ε α s).epochs, w ∈ ep.active by simpa using hm.pos_x w]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hm.x_nn w) hne.symm, ne_of_gt⟩
/-- Characterizes when at least one active epoch executes (`1 ≤ T ↔ ε d_s ≤ 1`). -/
theorem one_le_epochs_length_iff (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (s : V) : 1 ≤ (fifoPushNorm G ε α s).epochs.length ↔ ε * (G.degree s : ℝ) ≤ 1 := by
  classical
  rw [fifoPushNorm]; by_cases hs : ε * (G.degree s : ℝ) ≤ 1
  · rw [epochLoop_pos ⟨by simp [epochScan, singleOne_self, hs],
      hG, hα, hε, singleOne_nonneg s⟩]; simp [hs]
  · rw [epochLoop_neg fun hc ↦ hc.1 (by simp [epochScan, singleOne_self, hs])]; simp [hs]
/-- When `1 < ε d_s`, zero active epochs execute and `R_T = 0`. -/
theorem fifoPushNormTotalOps_eq_zero_of_lt (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) {s : V} (hs : 1 < ε * (G.degree s : ℝ)) : fifoPushNormTotalOps G ε α s = 0 := by
  rw [fifoPushNormTotalOps_def, List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp (Nat.not_le.mp
    ((one_le_epochs_length_iff hG hα hε s).not.mpr (not_le_of_gt hs))))]; simp
/-- Andersen-Chung-Lang sublinear bound (`inequ:upper-bound-1`, `appendix.tex:291`). -/
theorem fifoPushNormTotalOps_le_inv_mul (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (s : V) :
    fifoPushNormTotalOps G ε α s ≤ (1 - vecL1Norm (fifoPushNorm G ε α s).r) / (α * ε) ∧
      fifoPushNormTotalOps G ε α s ≤ 1 / (α * ε) := by
  have hm := norm_inv hG hα hε s; have hacl := hm.acl
  rw [← fifoPushNormTotalOps_def, ← vecL1Norm_of_nonneg hm.r_nn, sum_singleOne] at hacl
  have hb1 := (le_div_iff₀ (mul_pos hα.1 hε)).mpr (by linarith :
    fifoPushNormTotalOps G ε α s * (α * ε) ≤ 1 - vecL1Norm (fifoPushNorm G ε α s).r)
  exact ⟨hb1, hb1.trans (div_le_div_of_nonneg_right (sub_le_self _
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (mul_pos hα.1 hε).le)⟩
/-- Total active epochs `T` of Type-`L` `FIFOPush` satisfy `T ≤ ⌊1 / (α ε)⌋₊`. -/
theorem fifoPushNorm_epochs_length_le (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (s : V) : (fifoPushNorm G ε α s).epochs.length ≤ Nat.floor (1 / (α * ε)) := by
  refine Nat.le_floor (le_trans ?_ (fifoPushNormTotalOps_le_inv_mul hG hα hε s).2)
  rw [fifoPushNormTotalOps_def, show ((fifoPushNorm G ε α s).epochs.length : ℝ) =
    ((fifoPushNorm G ε α s).epochs.map fun _ ↦ (1 : ℝ)).sum by simp]
  refine list_map_sum_le fun ep hm ↦ ?_
  obtain ⟨⟨u, hu⟩, _⟩ := (norm_inv hG hα hε s).ep_valid ep hm; rw [G.subsetVolume_def]
  exact (deg_ge_one hG u).trans (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hu)
private lemma vol_le_sum_of_mem (G : EdgeWeightedGraph V) :
    ∀ {L : List (FIFOPushNormEpoch V)} {S : Finset V}, (∀ w ∈ S, ∃ ep ∈ L, w ∈ ep.active) →
      G.subsetVolume S ≤ (L.map fun ep ↦ G.subsetVolume ep.active).sum
  | [], S, hS => by
      rw [Finset.eq_empty_of_forall_notMem fun w hw ↦
        let ⟨_, hm, _⟩ := hS w hw; List.not_mem_nil hm]; simp
  | ep :: tl, S, hS => by
      classical
      simp only [List.map_cons, List.sum_cons]
      have hdisj : G.subsetVolume (ep.active ∪ (S \ ep.active)) = G.subsetVolume ep.active +
          G.subsetVolume (S \ ep.active) := by
        simp only [G.subsetVolume_def]; exact Finset.sum_union Finset.disjoint_sdiff
      have htl := vol_le_sum_of_mem G (L := tl) (S := S \ ep.active) fun w hw ↦
        let ⟨hwS, hwN⟩ := Finset.mem_sdiff.mp hw; let ⟨e, he, hwe⟩ := hS w hwS
        ⟨e, (List.mem_cons.mp he).resolve_left fun h ↦ hwN (h ▸ hwe), hwe⟩
      linarith [vol_mono G (show S ⊆ ep.active ∪ (S \ ep.active) from
        fun w hw ↦ by by_cases h : w ∈ ep.active <;> simp [hw, h])]
/-- Support-volume sandwich (`main.tex:396`). -/
theorem fifoPushNormAvgVol_bounds (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {s : V} (hT : 1 ≤ (fifoPushNorm G ε α s).epochs.length) :
    G.subsetVolume (vecSupport (fifoPushNorm G ε α s).x) /
        ((fifoPushNorm G ε α s).epochs.length : ℝ) ≤ fifoPushNormAvgVol G ε α s ∧
      fifoPushNormAvgVol G ε α s ≤ G.subsetVolume (vecSupport (fifoPushNorm G ε α s).x) := by
  let epochs := (fifoPushNorm G ε α s).epochs; let suppX := vecSupport (fifoPushNorm G ε α s).x
  have hT_pos : (0 : ℝ) < (epochs.length : ℝ) := by exact_mod_cast hT
  rw [fifoPushNormAvgVol_def]; refine ⟨div_le_div_of_nonneg_right (vol_le_sum_of_mem G
    fun w hw ↦ (mem_vecSupport_fifoPushNorm_x_iff hG hα hε s w).mp hw) hT_pos.le, ?_⟩
  rw [div_le_iff₀ hT_pos, fifoPushNormTotalOps_def, mul_comm, show (epochs.length : ℝ) *
    G.subsetVolume suppX = (epochs.map fun _ ↦ G.subsetVolume suppX).sum by simp]
  exact list_map_sum_le fun ep hm ↦ vol_mono G fun w hw ↦
    (mem_vecSupport_fifoPushNorm_x_iff hG hα hε s w).mpr ⟨ep, hm, hw⟩
/-- Every active epoch `ep` satisfies `η_t ∈ Set.Ioc 0 1` (`appendix.tex:337`). -/
theorem fifoPushNormEpochFactor_mem_Ioc (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) {s : V} {ep : FIFOPushNormEpoch V} (hep : ep ∈ (fifoPushNorm G ε α s).epochs) :
    fifoPushNormEpochFactor G ep ∈ Set.Ioc 0 1 := by
  obtain ⟨hne, hsub, _⟩ := (norm_inv hG hα hε s).ep_valid ep hep
  have hS_pos := vol_pos hG hne; have hvol_le := vol_mono G hsub; rw [fifoPushNormEpochFactor_def]
  exact ⟨div_pos hS_pos (hS_pos.trans_le hvol_le),
    div_le_one_of_le₀ hvol_le (G.subsetVolume_nonneg _)⟩
/-- When `1 ≤ T`, the average factor `η_{1:T}` lies in `Set.Ioc 0 1` (`main.tex:401`). -/
theorem fifoPushNormAvgFactor_mem_Ioc (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {s : V} (hT : 1 ≤ (fifoPushNorm G ε α s).epochs.length) :
    fifoPushNormAvgFactor G ε α s ∈ Set.Ioc 0 1 := by
  have hT_pos : (0 : ℝ) < ((fifoPushNorm G ε α s).epochs.length : ℝ) := by exact_mod_cast hT
  obtain ⟨ep0, tl, heq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hT)
  rw [fifoPushNormAvgFactor_def]; refine ⟨div_pos (by
    rw [heq, List.map_cons, List.sum_cons]
    exact add_pos_of_pos_of_nonneg (fifoPushNormEpochFactor_mem_Ioc hG hα hε
      (heq ▸ List.mem_cons_self)).1 (List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact (fifoPushNormEpochFactor_mem_Ioc hG hα hε (heq ▸ List.Mem.tail ep0 he)).1.le))
    hT_pos, (div_le_one hT_pos).mpr ?_⟩
  rw [show ((fifoPushNorm G ε α s).epochs.length : ℝ) =
    ((fifoPushNorm G ε α s).epochs.map fun _ ↦ (1 : ℝ)).sum by simp]
  exact list_map_sum_le fun ep hm ↦ (fifoPushNormEpochFactor_mem_Ioc hG hα hε hm).2
/-- Per-epoch L1 residual contraction `‖r_{t+1}‖_1 ≤ (1 - α η_t) ‖r_t‖_1` (`inequ:34`). -/
theorem fifoPushNorm_epoch_l1_contraction (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (s : V) (i : Fin (fifoPushNorm G ε α s).epochs.length) :
    let epochs := (fifoPushNorm G ε α s).epochs; let ep := epochs[i]
    let rNext := if h : i.val + 1 < epochs.length then epochs[i.val + 1].resStart
      else (fifoPushNorm G ε α s).r
    vecL1Norm rNext ≤ (1 - α * fifoPushNormEpochFactor G ep) * vecL1Norm ep.resStart := by
  have hm := norm_inv hG hα hε s; let epochs := (fifoPushNorm G ε α s).epochs
  dsimp only; rw [vecL1Norm_of_nonneg fun v ↦ by
      split_ifs; exacts [(hm.ep_valid epochs[i.val + 1] (List.getElem_mem _)).2.2 v, hm.r_nn v],
    vecL1Norm_of_nonneg (hm.ep_valid epochs[i] (List.getElem_mem _)).2.2]
  have hstep := hm.step_le i.val epochs[i] (List.getElem?_eq_getElem i.isLt)
  by_cases hlt : i.val + 1 < epochs.length <;> simpa [epochs, hlt] using hstep
/-- When `1 ≤ T`, `supp(r_{s,ε})` is nonempty and every `v ∈ supp(r_{s,ε})` admits an active
neighbor `u ∈ N(v) ∩ supp(x_{s,ε})` with `(1 - α) ε d_u w_{u v} / D_u ≤ r_{s,ε}(v)`. -/
theorem fifoPushNorm_exists_active_neighbor (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) {s : V} (hT : 1 ≤ (fifoPushNorm G ε α s).epochs.length) :
    (vecSupport (fifoPushNorm G ε α s).r).Nonempty ∧ ∀ v ∈ vecSupport (fifoPushNorm G ε α s).r,
      ∃ u ∈ G.neighborFinset v, u ∈ vecSupport (fifoPushNorm G ε α s).x ∧
        (1 - α) * ε * (G.degree u : ℝ) * G.weight u v / G.weightedDeg u ≤
          (fifoPushNorm G ε α s).r v := by
  obtain ⟨⟨v0, hv0⟩, hall⟩ := (norm_inv hG hα hε s).act
    (Or.inr ⟨s, fun _ hne ↦ singleOne_of_ne hne, List.length_pos_iff.mp hT⟩)
  refine ⟨⟨v0, (mem_vecSupport_iff _ v0).mpr (ne_of_gt hv0)⟩, fun v hv ↦ ?_⟩
  obtain ⟨u, hu_nbr, hxu_pos, hle⟩ := hall v (lt_of_le_of_ne
    (fifoPushNormResMat_nonneg hG hα hε v s) (Ne.symm ((mem_vecSupport_iff _ v).mp hv)))
  exact ⟨u, hu_nbr, (mem_vecSupport_iff _ u).mpr (ne_of_gt hxu_pos), hle⟩
end Convergence
/-- Canonical witness selector assigning to `v ∈ supp(r_{s,ε})` an active neighbor `u(v)`. -/
noncomputable def fifoPushNormActiveNeighbor (G : EdgeWeightedGraph V) (ε α : ℝ)
    (s v : V) : V := by
  classical
  exact if h : ∃ u ∈ G.neighborFinset v, u ∈ vecSupport (fifoPushNorm G ε α s).x ∧
      (1 - α) * ε * (G.degree u : ℝ) * G.weight u v / G.weightedDeg u ≤
        (fifoPushNorm G ε α s).r v then Classical.choose h else v
section MainTheorem
variable {G : EdgeWeightedGraph V} {ε α : ℝ}
/-- Specification of `fifoPushNormActiveNeighbor` on `supp(r_{s,ε})` when `1 ≤ T`. -/
theorem fifoPushNormActiveNeighbor_spec (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) {s : V} (hT : 1 ≤ (fifoPushNorm G ε α s).epochs.length)
    {v : V} (hv : v ∈ vecSupport (fifoPushNorm G ε α s).r) :
    let u := fifoPushNormActiveNeighbor G ε α s v
    u ∈ G.neighborFinset v ∧ u ∈ vecSupport (fifoPushNorm G ε α s).x ∧
      (1 - α) * ε * (G.degree u : ℝ) * G.weight u v / G.weightedDeg u ≤
        (fifoPushNorm G ε α s).r v := by
  classical
  dsimp only; rw [fifoPushNormActiveNeighbor]; split_ifs with h; exacts [Classical.choose_spec h,
    absurd ((fifoPushNorm_exists_active_neighbor hG hα hε hT).2 v hv) h]
/-- Terminal residual L1 lower bound (`inequ:lower-bound-r`, `appendix.tex:303`). -/
theorem fifoPushNorm_final_l1_lower_bound (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) {s : V} {uOf : V → V} (huOf : ∀ v ∈ vecSupport (fifoPushNorm G ε α s).r,
      (1 - α) * ε * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / G.weightedDeg (uOf v) ≤
        (fifoPushNorm G ε α s).r v) : (∑ v ∈ vecSupport (fifoPushNorm G ε α s).r,
      (1 - α) * ε * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / G.weightedDeg (uOf v)) ≤
      vecL1Norm (fifoPushNorm G ε α s).r := by
  rw [vecL1Norm_of_nonneg (norm_inv hG hα hε s).r_nn, ← Finset.sum_subset (Finset.subset_univ _)
    fun v _ hv ↦ not_not.mp ((mem_vecSupport_iff _ v).not.mp hv)]; exact Finset.sum_le_sum huOf
/-- Local linear convergence of Type-`L` `FIFOPush` for any active-neighbor witness map `uOf`
(`thm:local-convergence`, `main.tex:387-393`, `appendix.tex:274-352`). -/
theorem fifoPushNorm_local_convergence_of_neighbor_map (hG : G.HasPosDegrees)
    (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε) {s : V} (hT : 1 ≤ (fifoPushNorm G ε α s).epochs.length)
    {uOf : V → V} (huOf : ∀ v ∈ vecSupport (fifoPushNorm G ε α s).r, uOf v ∈ G.neighborFinset v ∧
      (1 - α) * ε * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / G.weightedDeg (uOf v) ≤
        (fifoPushNorm G ε α s).r v) : fifoPushNormTotalOps G ε α s ≤
      (fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) *
        Real.log (fifoPushNormConst G ε α s uOf / ε) := by
  let out := fifoPushNorm G ε α s; have hm := norm_inv hG hα hε s
  obtain ⟨⟨v0, hv0⟩, _⟩ := fifoPushNorm_exists_active_neighbor hG hα hε hT
  let denom := ∑ v ∈ vecSupport out.r,
    (1 - α) * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / G.weightedDeg (uOf v)
  have hdenom_pos : 0 < denom := Finset.sum_pos' (fun _ _ ↦ div_nonneg (mul_nonneg (mul_nonneg
    (sub_pos.mpr hα.2).le (Nat.cast_nonneg _)) (G.weight_nonneg _ _)) (G.weightedDeg_nonneg _))
    ⟨v0, hv0, div_pos (mul_pos (mul_pos (sub_pos.mpr hα.2) (zero_lt_one.trans_le
      (deg_ge_one hG (uOf v0)))) ((G.adj_iff_weight_pos _ _).mp ((G.graph.adj_comm _ _).mp
      ((G.mem_neighborFinset_iff _ _).mp (huOf v0 hv0).1)))) (G.hasPosDegrees_iff.mp hG _)⟩
  have hlow : ε * denom ≤ vecL1Norm out.r := by
    rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans_le
      (fifoPushNorm_final_l1_lower_bound hG hα hε fun v hv ↦ (huOf v hv).2)
  have hsum_eta : α * (out.epochs.map (fifoPushNormEpochFactor G)).sum ≤
      Real.log (fifoPushNormConst G ε α s uOf / ε) := by
    have he := hm.exp_le; rw [← vecL1Norm_of_nonneg hm.r_nn, sum_singleOne, mul_one] at he
    have hlog := Real.log_le_log (mul_pos hε hdenom_pos) (hlow.trans he)
    rw [Real.log_exp] at hlog; rw [fifoPushNormConst_def, show (1 / denom) / ε = (ε * denom)⁻¹
      by field_simp [hε.ne', hdenom_pos.ne'], Real.log_inv]; linarith
  have hT_pos : (0 : ℝ) < (out.epochs.length : ℝ) := by exact_mod_cast hT
  have heta_pos := (fifoPushNormAvgFactor_mem_Ioc hG hα hε hT).1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum_eta (div_nonneg (div_nonneg
    (List.sum_nonneg fun _ hx ↦ let ⟨ep, _, h⟩ := List.mem_map.mp hx
      h ▸ G.subsetVolume_nonneg ep.active) hT_pos.le) (mul_pos hα.1 heta_pos).le))
  rw [fifoPushNormAvgVol_def, fifoPushNormAvgFactor_def]
  field_simp [hT_pos.ne', hα.1.ne', ((div_pos_iff_of_pos_right hT_pos).mp
    (fifoPushNormAvgFactor_def G ε α s ▸ heta_pos)).ne']; rfl
/-- Local linear convergence of Type-`L` `FIFOPush` (`thm:local-convergence`). -/
theorem fifoPushNorm_local_convergence (hG : G.HasPosDegrees) (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) {s : V} (hT : 1 ≤ (fifoPushNorm G ε α s).epochs.length) :
    fifoPushNormTotalOps G ε α s ≤ min (1 / (α * ε))
      ((fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) *
        Real.log (fifoPushNormConst G ε α s (fifoPushNormActiveNeighbor G ε α s) / ε)) :=
  le_min (fifoPushNormTotalOps_le_inv_mul hG hα hε s).2
    (fifoPushNorm_local_convergence_of_neighbor_map hG hα hε hT fun _ hv ↦
      let hs := fifoPushNormActiveNeighbor_spec hG hα hε hT hv; ⟨hs.1, hs.2.2⟩)
/-- On an unweighted graph, `C_{α,T} = 1 / ((1 - α) |ℐ_{T+1}|)` (`main.tex:394`). -/
theorem fifoPushNormConst_of_isUnweighted (hG : G.HasPosDegrees) (hUnw : G.IsUnweighted)
    (ε α : ℝ) (s : V) {uOf : V → V}
    (huOf : ∀ v ∈ vecSupport (fifoPushNorm G ε α s).r, uOf v ∈ G.neighborFinset v) :
    fifoPushNormConst G ε α s uOf =
      1 / ((1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ)) := by
  rw [fifoPushNormConst_def]; congr 1; rw [Finset.sum_congr rfl fun v hv ↦ show (1 - α) *
      (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / G.weightedDeg (uOf v) = 1 - α from by
    have hD := G.weightedDeg_eq_degree_of_isUnweighted hUnw (uOf v)
    rw [G.isUnweighted_iff.mp hUnw (uOf v) v ((G.graph.adj_comm v (uOf v)).mp
      ((G.mem_neighborFinset_iff v (uOf v)).mp (huOf v hv))), hD, mul_one, mul_div_assoc,
      div_self (hD ▸ (G.hasPosDegrees_iff.mp hG (uOf v)).ne'), mul_one],
    Finset.sum_const, nsmul_eq_mul, mul_comm]
/-- Unweighted graph local linear convergence bound (`main.tex:394`). -/
theorem fifoPushNorm_local_convergence_of_isUnweighted (hG : G.HasPosDegrees)
    (hUnw : G.IsUnweighted) (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε) {s : V}
    (hT : 1 ≤ (fifoPushNorm G ε α s).epochs.length) : fifoPushNormTotalOps G ε α s ≤
      (fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) *
        Real.log (1 / (ε * (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ))) := by
  have hm := (fifoPushNorm_local_convergence hG hα hε hT).trans (min_le_right _ _)
  rwa [fifoPushNormConst_of_isUnweighted hG hUnw ε α s (uOf := fifoPushNormActiveNeighbor G ε α s)
    fun _ hv ↦ (fifoPushNormActiveNeighbor_spec hG hα hε hT hv).1, div_div, show
    (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ) * ε =
    ε * (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ) by ring] at hm
end MainTheorem
/-- Joint non-vacuity witness on the connected unit-weight complete graph `K_2` (`Fin 2`). -/
theorem exists_unweighted_fifoPushNorm_witness :
    let G := EdgeWeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    G.HasPosDegrees ∧ G.IsUnweighted ∧ ((1 / 2 : ℝ) ∈ Set.Ioo 0 1) ∧ (0 < (1 / 2 : ℝ)) ∧
      1 ≤ (fifoPushNorm G (1 / 2) (1 / 2) 0).epochs.length := by
  let G := EdgeWeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
  have hpos : G.HasPosDegrees := (G.hasPosDegrees_iff).mpr fun u ↦ by
    rw [G.weightedDeg_eq_degree_of_isUnweighted (EdgeWeightedGraph.isUnweighted_ofSimpleGraph _),
      EdgeWeightedGraph.degree_ofSimpleGraph]; fin_cases u <;> simp
  refine ⟨hpos, EdgeWeightedGraph.isUnweighted_ofSimpleGraph _, by constructor <;> norm_num,
    by norm_num, ?_⟩
  rw [one_le_epochs_length_iff hpos (by constructor <;> norm_num) (by norm_num) 0,
    EdgeWeightedGraph.degree_ofSimpleGraph]; simp; norm_num

end Papers.arxiv_2305_16257
