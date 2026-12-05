module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.Defs
public import Papers.arxiv_2305_15291.ArcFlowDefs
public import Papers.arxiv_2305_15291.ArcFlowDecompose
public import Papers.arxiv_2305_15291.ArcFlow
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LP Relaxation Equivalence, Normal Patterns, and AI/ANI Benchmark Reduction

Formalization of Sections 3.1 (modeling claim), 3.3 (`lemma:ml-to-ca`, `lemma:ca-to-ml`, LP
relaxation equivalence between `AF_ml`, `AF_ca`, and set-partition), 3.4 (graph reduction via
normal patterns), and 5.1 (AI/ANI BPP-to-CBPP 2-coloring benchmark adaptation) of Yulle G. F.
Borges, Rafael C. S. Schouery, and Flávio K. Miyazawa, *"Mathematical Models and Exact
Algorithms for the Colored Bin Packing Problem"* (`arXiv:2305.15291`, 2023), under standard
Lean axioms.

## Source correspondence

Compiled `tex/pseudo.tex` and `tex/experiments.tex`:
- `tex/pseudo.tex`, line 38: `af_ml_models_cbpp` (`AF_ml` models CBPP).
- `tex/pseudo.tex`, lines 219–301: `mlToCA`, `mlToCA_isCAAFLPRelaxFeasible` (`lemma:ml-to-ca`),
  `liftCAWalkToML`, `ca_to_ml_lp`, `ca_to_ml_milp` (`lemma:ca-to-ml`),
  `af_ml_lp_lowerBound_eq_af_ca`, and `setPartitionLPObjSet_eq_mlafLPObjSet`.
- `tex/pseudo.tex`, lines 303–307: `normalPatternPoints`, `normalVertices`,
  `cbppPattern_to_normal_caaf`, `normal_caaf_models_cbpp`, and `normal_mlaf_models_cbpp`.
- `tex/experiments.tex`, line 11: `BPPInstance`, `BPPPartitionSolution`, `aiAniColoring`,
  `aiAniCBPPInstance`, and `aiAni_preserves_optimality`.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

private lemma finsupp_list_sum_apply {α β : Type*} [AddCommMonoid β] (l : List (α →₀ β))
    (a : α) : l.sum a = (l.map fun f ↦ f a).sum := by induction l <;> simp [*]
private lemma list_sum_assign_apply {V : Type*} {Q : V → V → Type*} {K : Type*}
    [AddCommMonoid K] (l : List (TauCeti.Assignment Q K)) {x y : V} (e : Q x y) :
    l.sum e = (l.map fun f ↦ f e).sum := by induction l <;> simp [*]
private lemma mem_le_list_sum_of_nonneg {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) {a : ℝ}
    (ha : a ∈ l) : a ≤ l.sum := by
  induction l with | nil => simp at ha | cons x t ih =>
    have ht : ∀ y ∈ t, 0 ≤ y := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.1 ha with rfl | ha <;> simp only [List.sum_cons] <;>
      first | linarith [List.sum_nonneg ht] | linarith [hl x List.mem_cons_self, ih ht ha]
private lemma sum_map_cast {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℝ) = (l.map fun a ↦ (f a : ℝ)).sum := by induction l <;> simp [*, Nat.cast_add]
private lemma map_attach_val {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x ↦ f x.1) = l.map f := by induction l <;> simp [*, List.attach_cons]
private lemma list_count_dec_congr {α : Type*} (d₁ d₂ : DecidableEq α) (a : α) (l : List α) :
    @List.count α (@instBEqOfDecidableEq α d₁) a l =
      @List.count α (@instBEqOfDecidableEq α d₂) a l := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _; rfl
private lemma sum_map_fst_neg {α : Type*} (l : List (ℝ × α)) :
    (l.map fun wp ↦ -wp.1).sum = -(l.map Prod.fst).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, add_comm]
private lemma excessAt_ml_list_sum (I : CBPPInstance)
    (l : List (TauCeti.Assignment (MLArc I) ℝ)) (v : MLVertex I) :
    TauCeti.excessAt l.sum v = (l.map fun f ↦ TauCeti.excessAt f v).sum := by
  induction l <;> simp [*, TauCeti.excessAt_add]
private lemma caDemandSum_list_sum (I : CBPPInstance)
    (xs : List (TauCeti.Assignment (CAArc I) ℝ)) (u : Fin I.m) :
    caDemandSum I xs.sum u = (xs.map fun y ↦ caDemandSum I y u).sum := by induction xs <;> simp [*]
private lemma isCAAFCore_list_sum {I : CBPPInstance}
    (walks : List (TauCeti.ArrowWalk (CAArc I) 0 (caSink I)))
    (halt : ∀ p ∈ walks, IsColorAlternatingCAArcWalk I p) :
    IsCAAFCore I (walks.map fun p ↦ TauCeti.walkAssignment p 1).sum (walks.length : ℝ) := by
  induction walks with | nil => simpa using isCAAFCore_zero I | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm (t.length : ℝ) 1]
    exact (ca_isCAAFCore_walkAssignment_one (halt p List.mem_cons_self)).add
      (ih fun q hq ↦ halt q (List.mem_cons_of_mem p hq))
private lemma list_sum_walkAssignment_int {I : CBPPInstance}
    (walks : List (TauCeti.ArrowWalk (CAArc I) 0 (caSink I))) (i j : CAVertex I)
    (e : CAArc I i j) :
    ∃ xn : ℕ, (walks.map fun p ↦ TauCeti.walkAssignment p (1 : ℝ)).sum e = xn := by
  induction walks with | nil => exact ⟨0, by simp⟩ | cons p t ih =>
    obtain ⟨xn, hxn⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c : ℕ, TauCeti.walkAssignment p (1 : ℝ) e = c :=
      ⟨_, by rw [TauCeti.walkAssignment_apply, nsmul_eq_mul, mul_one]⟩
    exact ⟨c + xn, by simp [hc, hxn, Nat.cast_add]⟩
private lemma nat_sInf_eq_of_min {S : Set ℕ} {n : ℕ} (hn : n ∈ S) (hmin : ∀ k ∈ S, n ≤ k) :
    sInf S = n := by
  classical
  exact le_antisymm (Nat.sInf_le hn) (hmin _ (Nat.sInf_mem ⟨n, hn⟩))

/-! ## 1. Section 3.3: `lemma:ml-to-ca` and `lemma:ca-to-ml` -/

/-- Projection of a multilayered vertex `v : MLVertex I` to its packing point in `CAVertex I`. -/
def MLVertex.toCA {I : CBPPInstance} : MLVertex I → CAVertex I
  | .source => 0 | .node j _ => ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

@[simp] theorem MLVertex.toCA_source (I : CBPPInstance) :
    (MLVertex.source : MLVertex I).toCA = 0 := by rfl
@[simp] theorem MLVertex.toCA_node {I : CBPPInstance} (j : Fin I.L) (q : Fin I.Q) :
    (MLVertex.node j q : MLVertex I).toCA = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by rfl
@[simp] theorem MLVertex.toCA_val {I : CBPPInstance} (v : MLVertex I) : v.toCA.1 = v.pos := by
  cases v <;> simp [MLVertex.pos_source, MLVertex.pos_node]
@[simp] theorem MLVertex.toCA_sink (I : CBPPInstance) (q : Fin I.Q) :
    (MLVertex.sink I q).toCA = caSink I := by
  rw [MLVertex.sink_def, MLVertex.toCA_node]
  exact Fin.ext (by have := I.L_pos; simp [caSink_val]; omega)

/-- Canonical projection of an arc in `G_ml` to its corresponding labeled arc in `G_ca`. -/
def mlArcToSigma (I : CBPPInstance) :
    ∀ {v w : MLVertex I}, MLArc I v w → Σ i j : CAVertex I, CAArc I i j
  | _, _, .sourceArc j q h =>
    ⟨0, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩,
      CAArc.itemArc 0 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ q (Nat.zero_lt_succ j.1) h⟩
  | _, _, .itemArc i j _ q' _ hij h =>
    ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩,
      CAArc.itemArc ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ q'
        (Nat.succ_lt_succ hij) (by simpa [Nat.succ_sub_succ] using h)⟩
  | _, _, .lossArc i hi _ =>
    ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ⟨I.L, Nat.lt_succ_self I.L⟩,
      CAArc.lossArc ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (Nat.succ_pos i.1) (by simpa using hi)⟩

@[simp] theorem mlArcToSigma_fst (I : CBPPInstance) {v w : MLVertex I} (e : MLArc I v w) :
    (mlArcToSigma I e).1 = v.toCA := by cases e <;> rfl
@[simp] theorem mlArcToSigma_snd_fst (I : CBPPInstance) {v w : MLVertex I} (e : MLArc I v w) :
    (mlArcToSigma I e).2.1 = w.toCA := by
  cases e <;> first | rfl | (simp [mlArcToSigma, MLVertex.toCA_node]; have := I.L_pos; omega)
@[simp] theorem mlArcToSigma_color (I : CBPPInstance) {v w : MLVertex I} (e : MLArc I v w) :
    (mlArcToSigma I e).2.2.color = match e with
      | .sourceArc _ q _ => q.castSucc | .itemArc _ _ _ q' _ _ _ => q'.castSucc
      | .lossArc _ _ _ => Fin.last I.Q := by
  cases e <;> simp only [mlArcToSigma] <;>
    first | exact CAArc.color_itemArc _ _ _ _ _ | exact CAArc.color_lossArc _ _ _

private theorem mlArcToSigma_isItemFor (I : CBPPInstance) {v w : MLVertex I} (e : MLArc I v w)
    (u : Fin I.m) :
    ((mlArcToSigma I e).2.1.1 - (mlArcToSigma I e).1.1 = I.len u ∧
        (mlArcToSigma I e).2.2.color = (I.color u).castSucc) ↔ e.isItemFor I u := by
  cases e <;> simp [mlArcToSigma_color, mlArcToSigma_fst, mlArcToSigma_snd_fst,
    Nat.succ_sub_succ, (Fin.castSucc_ne_last (I.color u)).symm]

/-- Projection map `mlToCA` sending an `AF_ml` assignment `x` to an `AF_ca` assignment `x'`. -/
def mlToCA (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) :
    TauCeti.Assignment (CAArc I) ℝ :=
  fun i j e' ↦ ∑ v : MLVertex I, ∑ w : MLVertex I, ∑ e : MLArc I v w,
    if mlArcToSigma I e = ⟨i, j, e'⟩ then x e else 0

theorem mlToCA_def (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) :
    mlToCA I x = fun i j e' ↦ ∑ v : MLVertex I, ∑ w : MLVertex I, ∑ e : MLArc I v w,
      if mlArcToSigma I e = ⟨i, j, e'⟩ then x e else 0 := by rfl
@[simp] theorem mlToCA_apply (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ)
    {i j : CAVertex I} (e' : CAArc I i j) :
    mlToCA I x e' = ∑ v : MLVertex I, ∑ w : MLVertex I, ∑ e : MLArc I v w,
      if mlArcToSigma I e = ⟨i, j, e'⟩ then x e else 0 := by rfl
@[simp] theorem mlToCA_zero (I : CBPPInstance) :
    mlToCA I (0 : TauCeti.Assignment (MLArc I) ℝ) = 0 := by funext i j e'; simp
@[simp] theorem mlToCA_add (I : CBPPInstance) (x y : TauCeti.Assignment (MLArc I) ℝ) :
    mlToCA I (x + y) = mlToCA I x + mlToCA I y := by
  funext i j e'; simp only [mlToCA_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private theorem mlToCA_list_sum (I : CBPPInstance) (xs : List (TauCeti.Assignment (MLArc I) ℝ)) :
    mlToCA I xs.sum = (xs.map (mlToCA I)).sum := by induction xs <;> simp [*]

private theorem sum_mlToCA_weighted (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ)
    (F : (Σ i j : CAVertex I, CAArc I i j) → ℝ) :
    (∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e' : CAArc I i j, F ⟨i, j, e'⟩ * mlToCA I x e') =
      ∑ v : MLVertex I, ∑ w : MLVertex I, ∑ e : MLArc I v w, F (mlArcToSigma I e) * x e := by
  have hlhs : (∑ i, ∑ j, ∑ e' : CAArc I i j, F ⟨i, j, e'⟩ * mlToCA I x e') =
      ∑ a' : (Σ i j : CAVertex I, CAArc I i j), ∑ a : (Σ v w : MLVertex I, MLArc I v w),
        if mlArcToSigma I a.2.2 = a' then F a' * x a.2.2 else 0 := by
    simp_rw [mlToCA_apply, Finset.mul_sum, mul_ite, mul_zero]; symm
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Fintype.sum_sigma]
  have hrhs : (∑ v, ∑ w, ∑ e : MLArc I v w, F (mlArcToSigma I e) * x e) =
      ∑ a : (Σ v w : MLVertex I, MLArc I v w), F (mlArcToSigma I a.2.2) * x a.2.2 := by
    symm; rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun v _ ↦ by rw [Fintype.sum_sigma]
  rw [hlhs, hrhs, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.sum_ite_eq Finset.univ (mlArcToSigma I a.2.2)]; simp

private theorem sum_mlToCA_ite (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ)
    (P : ∀ i j : CAVertex I, CAArc I i j → Prop)
    {d : ∀ i j (e : CAArc I i j), Decidable (P i j e)} :
    (∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e' : CAArc I i j,
        @ite _ (P i j e') (d i j e') (mlToCA I x e') 0) =
      ∑ v : MLVertex I, ∑ w : MLVertex I, ∑ e : MLArc I v w,
        @ite _ (P (mlArcToSigma I e).1 (mlArcToSigma I e).2.1 (mlArcToSigma I e).2.2)
          (d _ _ _) (x e) 0 := by
  simpa only [ite_mul, one_mul, zero_mul] using
    sum_mlToCA_weighted I x (fun a ↦ @ite _ (P a.1 a.2.1 a.2.2) (d _ _ _) 1 0)

theorem mlToCA_demandSum (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (u : Fin I.m) :
    caDemandSum I (mlToCA I x) u = mlDemandSum I x u := by
  rw [caDemandSum_def, mlDemandSum_def,
    sum_mlToCA_ite I x (fun i j e' ↦ j.1 - i.1 = I.len u ∧ e'.color = (I.color u).castSucc)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by simp only [mlArcToSigma_isItemFor]

private lemma sum_ca_dst {I : CBPPInstance} (k : CAVertex I)
    (P : ∀ i j : CAVertex I, CAArc I i j → Prop) [∀ i j e, Decidable (P i j e)]
    (f : ∀ i j : CAVertex I, CAArc I i j → ℝ) :
    (∑ i, ∑ e : CAArc I i k, if P i k e then f i k e else 0) =
      ∑ i, ∑ j, ∑ e : CAArc I i j, if j = k ∧ P i j e then f i j e else 0 :=
  Finset.sum_congr rfl fun _ _ ↦ Eq.symm <| (Finset.sum_eq_single k
    (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ k) h)).trans (by simp)
private lemma sum_ca_src {I : CBPPInstance} (k : CAVertex I)
    (P : ∀ i j : CAVertex I, CAArc I i j → Prop) [∀ i j e, Decidable (P i j e)]
    (f : ∀ i j : CAVertex I, CAArc I i j → ℝ) :
    (∑ j, ∑ e : CAArc I k j, if P k j e then f k j e else 0) =
      ∑ i, ∑ j, ∑ e : CAArc I i j, if i = k ∧ P i j e then f i j e else 0 :=
  Eq.symm <| (Finset.sum_eq_single k (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
    (fun h ↦ absurd (Finset.mem_univ k) h)).trans (by simp)

theorem mlToCA_excessAt (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ)
    (k : CAVertex I) :
    TauCeti.excessAt (mlToCA I x) k =
      ∑ v : MLVertex I, if v.toCA = k then TauCeti.excessAt x v else 0 := by
  have hin : caInSum I (mlToCA I x) k =
      ∑ w, if w.toCA = k then ∑ v, ∑ e : MLArc I v w, x e else 0 := by
    rw [caInSum_def, show (∑ i, ∑ e : CAArc I i k, mlToCA I x e) =
        ∑ i, ∑ j, ∑ e : CAArc I i j, if j = k then mlToCA I x e else 0 by simp,
      sum_mlToCA_ite I x (fun _ j _ ↦ j = k), Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ by
      simp only [mlArcToSigma_snd_fst]; by_cases hw : w.toCA = k <;> simp [hw]
  have hout : caOutSum I (mlToCA I x) k =
      ∑ v, if v.toCA = k then ∑ w, ∑ e : MLArc I v w, x e else 0 := by
    rw [caOutSum_def, show (∑ j, ∑ e : CAArc I k j, mlToCA I x e) =
        ∑ i, ∑ j, ∑ e : CAArc I i j, if i = k then mlToCA I x e else 0 by simp,
      sum_mlToCA_ite I x (fun i _ _ ↦ i = k)]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp only [mlArcToSigma_fst]; by_cases hv : v.toCA = k <;> simp [hv]
  rw [ca_excessAt_eq, hin, hout, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [TauCeti.excessAt_def]; split_ifs <;> ring

private theorem mlArcToSigma_target_color_iff (I : CBPPInstance) {k : CAVertex I}
    (hk0 : 0 < k.1) (hkL : k.1 < I.L) (q : Fin I.Q) {v w : MLVertex I} (e : MLArc I v w) :
    ((mlArcToSigma I e).2.1 = k ∧ (mlArcToSigma I e).2.2.color = q.castSucc) ↔
      w = MLVertex.node ⟨k.1 - 1, by omega⟩ q := by
  cases e with
  | sourceArc | itemArc =>
    simp only [mlArcToSigma_snd_fst, mlArcToSigma_color, MLVertex.toCA_node, Fin.ext_iff,
      MLVertex.node.injEq]; dsimp; omega
  | lossArc =>
    simp only [mlArcToSigma_snd_fst, mlArcToSigma_color, MLVertex.toCA_node, MLVertex.node.injEq]
    exact ⟨fun ⟨_, h⟩ ↦ absurd h.symm (Fin.castSucc_ne_last q),
      fun ⟨h, _⟩ ↦ absurd (congrArg Fin.val h) (by dsimp; have := I.L_pos; omega)⟩
private theorem mlToCA_caInColorSum (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ)
    (k : CAVertex I) (hk0 : 0 < k.1) (hkL : k.1 < I.L) (q : Fin I.Q) :
    caInColorSum I (mlToCA I x) k q.castSucc =
      ∑ v : MLVertex I, ∑ e : MLArc I v (.node ⟨k.1 - 1, by omega⟩ q), x e := by
  rw [caInColorSum_def,
    sum_ca_dst k (fun _ _ e ↦ e.color = q.castSucc) (fun _ _ e ↦ mlToCA I x e),
    sum_mlToCA_ite I x (fun _ j e' ↦ j = k ∧ e'.color = q.castSucc), Finset.sum_comm,
    Finset.sum_eq_single (.node ⟨k.1 - 1, by omega⟩ q)]
  · exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd ((mlArcToSigma_target_color_iff I hk0 hkL q e).2 rfl) h
  · exact fun w _ hw ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h ((mlArcToSigma_target_color_iff I hk0 hkL q e).not.2 hw)
  · exact fun h ↦ absurd (Finset.mem_univ _) h
private theorem mlToCA_caOutOtherSum_ge (I : CBPPInstance)
    {x : TauCeti.Assignment (MLArc I) ℝ} (hx : ∀ v w (e : MLArc I v w), 0 ≤ x e)
    (k : CAVertex I) (hk0 : 0 < k.1) (hkL : k.1 < I.L) (q : Fin I.Q) :
    (∑ w : MLVertex I, ∑ e : MLArc I (.node ⟨k.1 - 1, by omega⟩ q) w, x e) ≤
      caOutOtherSum I (mlToCA I x) k q.castSucc := by
  let k' : Fin I.L := ⟨k.1 - 1, by omega⟩
  rw [caOutOtherSum_def,
    sum_ca_src k (fun _ _ e ↦ e.color ≠ q.castSucc) (fun _ _ e ↦ mlToCA I x e),
    sum_mlToCA_ite I x (fun i _ e' ↦ i = k ∧ e'.color ≠ q.castSucc)]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun v ↦ ∑ w, ∑ e : MLArc I v w,
      if (mlArcToSigma I e).1 = k ∧ (mlArcToSigma I e).2.2.color ≠ q.castSucc then x e else 0)
    (fun v _ ↦ Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun e _ ↦ by
      split_ifs <;> [exact hx v w e; exact le_rfl]) (Finset.mem_univ (MLVertex.node k' q)))
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦
    (ite_eq_left_iff.mpr fun h ↦ False.elim <| h ⟨?_, ?_⟩).symm
  · rw [mlArcToSigma_fst, MLVertex.toCA_node]; exact Fin.ext (by dsimp [k']; omega)
  · dsimp [k']; cases e with
    | itemArc _ _ _ q' hne => simp [mlArcToSigma_color, hne.symm]
    | lossArc => simp [mlArcToSigma_color, (Fin.castSucc_ne_last q).symm]

/-- Lemma `lemma:ml-to-ca` (`tex/pseudo.tex:226-282`): `mlToCA` maps LP relaxation feasible
solutions of `AF_ml` to LP relaxation feasible solutions of `AF_ca`. -/
theorem mlToCA_isCAAFLPRelaxFeasible (I : CBPPInstance) {x : TauCeti.Assignment (MLArc I) ℝ}
    {z : ℝ} (h : IsMLAFLPRelaxFeasible I x z) :
    IsCAAFLPRelaxFeasible I (mlToCA I x) z := by
  rcases (isMLAFLPRelaxFeasible_def I x z).1 h with ⟨hnonneg, hz, hsrc, hint, _, hdem⟩
  refine (isCAAFLPRelaxFeasible_def I _ z).2 ⟨IsCAAFCore.of_interior ?_ hz ?_ ?_ ?_, fun u ↦ ?_⟩
  · intro i j e'; rw [mlToCA_apply]; exact Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [apply hnonneg; rfl]
  · rw [mlToCA_excessAt, Finset.sum_eq_single_of_mem MLVertex.source (Finset.mem_univ _)]
    · simp [hsrc]
    · intro v _ hv; cases v with
      | source => exact absurd rfl hv
      | node => rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (congrArg Fin.val h0) (by simp)]
  · intro k hk0 hkL; rw [mlToCA_excessAt]; refine Finset.sum_eq_zero fun v _ ↦ ?_; cases v with
    | source => rw [ite_eq_right_iff.mpr fun h0 ↦
        absurd (by simpa using congrArg Fin.val h0.symm) hk0]
    | node j q =>
      by_cases hj : (MLVertex.node j q : MLVertex I).toCA = k
      · have hv := congrArg Fin.val hj; simp only [MLVertex.toCA_node] at hv
        simp [hj, hint j q (by omega)]
      · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hj]
  · intro k hk0 hkL q
    have hex := hint ⟨k.1 - 1, by omega⟩ q (by dsimp; omega); rw [TauCeti.excessAt_def] at hex
    have hflow : (∑ v, ∑ e : MLArc I v (.node ⟨k.1 - 1, by omega⟩ q), x e) =
        ∑ w, ∑ e : MLArc I (.node ⟨k.1 - 1, by omega⟩ q) w, x e := by linarith
    rw [mlToCA_caInColorSum I x k hk0 hkL q, hflow]
    exact mlToCA_caOutOtherSum_ge I hnonneg k hk0 hkL q
  · rw [mlToCA_demandSum, hdem u]

/-- Integrality preservation under `mlToCA`. -/
theorem mlToCA_isCAIntegral (I : CBPPInstance) {x : TauCeti.Assignment (MLArc I) ℝ} {z : ℝ}
    (h : IsMLIntegral I x z) : IsCAIntegral I (mlToCA I x) z := by
  rcases (isMLIntegral_def I x z).1 h with ⟨hzn, hx_int⟩
  refine (isCAIntegral_def I _ z).2 ⟨hzn, fun i j e' ↦ ?_⟩; choose fn hfn using hx_int
  refine ⟨∑ v, ∑ w, ∑ e : MLArc I v w, if mlArcToSigma I e = ⟨i, j, e'⟩ then fn v w e else 0, ?_⟩
  rw [mlToCA_apply]; push_cast; exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦
    Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> [exact hfn v w e; rfl]

/-- MILP feasibility preservation under `mlToCA`. -/
theorem mlToCA_isCAAFFeasible (I : CBPPInstance) {x : TauCeti.Assignment (MLArc I) ℝ} {z : ℝ}
    (h : IsMLAFFEasible I x z) : IsCAAFFeasible I (mlToCA I x) z :=
  (isCAAFFeasible_def I _ z).2
    ⟨mlToCA_isCAAFLPRelaxFeasible I ((isMLAFFEasible_def I x z).1 h).1,
     mlToCA_isCAIntegral I ((isMLAFFEasible_def I x z).1 h).2⟩

private theorem sigmaCAArc_ext (I : CBPPInstance) {a₁ a₂ : Σ i j : CAVertex I, CAArc I i j}
    (h1 : a₁.1.1 = a₂.1.1) (h2 : a₁.2.1.1 = a₂.2.1.1) (hc : a₁.2.2.color = a₂.2.2.color) :
    a₁ = a₂ := by
  rcases a₁ with ⟨i₁, j₁, e₁⟩; rcases a₂ with ⟨i₂, j₂, e₂⟩
  obtain rfl : i₁ = i₂ := Fin.ext h1; obtain rfl : j₁ = j₂ := Fin.ext h2
  obtain rfl : e₁ = e₂ := CAArc.color_injective hc; rfl

private theorem colorAlt_of_cons {I : CBPPInstance} {u v : CAVertex I}
    {p₀ : TauCeti.ArrowWalk (CAArc I) 0 u} {e : CAArc I u v}
    (halt : IsColorAlternatingCAArcWalk I (p₀.cons e)) : IsColorAlternatingCAArcWalk I p₀ := by
  rw [isColorAlternatingCAArcWalk_def, TauCeti.ArrowWalk.arrows_cons, List.map_append] at halt
  exact (isColorAlternatingCAArcWalk_def I p₀).2 (List.isChain_append.1 halt).1

private noncomputable def liftCAWalkToMLAux (I : CBPPInstance) :
    ∀ {v : CAVertex I} (p : TauCeti.ArrowWalk (CAArc I) 0 v),
      0 < v.1 → IsColorAlternatingCAArcWalk I p →
      Σ q : Fin I.Q,
        { p' : TauCeti.ArrowWalk (MLArc I) .source
            (.node ⟨v.1 - 1, by have := v.2; have := I.L_pos; omega⟩ q) //
          (v.1 < I.L → ∀ a ∈ p.arrows.getLast?, a.2.2.color = q.castSucc) ∧
          p'.arrows.map (fun a ↦ mlArcToSigma I a.2.2) = p.arrows }
  | v, p, hv0, halt => by
    have hv2 := v.2; have hL := I.L_pos
    cases p with
    | nil => exact absurd hv0 (by simp)
    | @cons u _ p₀ e =>
      change TauCeti.ArrowWalk (CAArc I) 0 u at p₀
      cases e with
      | itemArc _ c hlt hex =>
        by_cases hu0 : u.1 = 0
        · obtain rfl : u = 0 := Fin.ext hu0
          have hp0 : p₀ = TauCeti.ArrowWalk.nil 0 := by
            cases p₀ with | nil => rfl | @cons _ _ _ e₀ => have := e₀.lt; simp at this
          let arc : MLArc I .source (.node ⟨v.1 - 1, by omega⟩ c) :=
            MLArc.sourceArc ⟨v.1 - 1, by omega⟩ c
              (by obtain ⟨w, hw1, hw2⟩ := hex; exact ⟨w, by simp at hw1; dsimp; omega, hw2⟩)
          refine ⟨c, ⟨TauCeti.ArrowWalk.cons (.nil MLVertex.source) arc, fun _ a ha ↦ ?_, ?_⟩⟩
          · rw [TauCeti.ArrowWalk.arrows_cons, hp0, TauCeti.ArrowWalk.arrows_nil] at ha
            simp only [List.nil_append, List.getLast?_singleton, Option.mem_some_iff] at ha
            subst ha; exact CAArc.color_itemArc _ _ _ _ _
          · rw [TauCeti.ArrowWalk.arrows_cons, hp0, TauCeti.ArrowWalk.arrows_nil,
              List.nil_append, List.map_singleton, TauCeti.ArrowWalk.arrows_cons,
              TauCeti.ArrowWalk.arrows_nil, List.nil_append]
            exact congrArg (· :: []) <| sigmaCAArc_ext I (by rw [mlArcToSigma_fst]; rfl)
              (by rw [mlArcToSigma_snd_fst, MLVertex.toCA_node]; dsimp; omega) (by simp [arc])
        · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero hu0
          obtain ⟨q_prev, p₀', hlast₀, hmap₀⟩ :=
            liftCAWalkToMLAux I p₀ hu_pos (colorAlt_of_cons halt)
          have hp0_ne : p₀.arrows ≠ [] := fun hnil ↦ by
            have h0 := @Quiver.Path.eq_of_length_zero _ ⟨CAArc I⟩ _ _ p₀
              (TauCeti.ArrowWalk.arrows_eq_nil_iff.1 hnil); subst h0; simp at hu_pos
          cases hlast : p₀.arrows.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.1 hlast) hp0_ne
          | some a_last =>
            have hcol_prev := hlast₀ (by omega) a_last hlast
            have hne_col : a_last.2.2.color ≠ (CAArc.itemArc u v c hlt hex).color := by
              rw [isColorAlternatingCAArcWalk_def, TauCeti.ArrowWalk.arrows_cons,
                List.map_append] at halt
              exact (List.isChain_append.1 halt).2.2 _
                (by rw [List.getLast?_map]; simp [hlast]) _ (by simp)
            let arc : MLArc I (.node ⟨u.1 - 1, by omega⟩ q_prev) (.node ⟨v.1 - 1, by omega⟩ c) :=
              MLArc.itemArc ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩ q_prev c
                (fun h ↦ hne_col (by simp [hcol_prev, h])) (by dsimp; omega)
                (by obtain ⟨w, hw1, hw2⟩ := hex; exact ⟨w, by dsimp; omega, hw2⟩)
            refine ⟨c, ⟨TauCeti.ArrowWalk.cons p₀' arc, fun _ a ha ↦ ?_, ?_⟩⟩
            · rw [TauCeti.ArrowWalk.arrows_cons, List.getLast?_append_of_ne_nil _ (by simp),
                List.getLast?_singleton, Option.mem_some_iff] at ha; subst ha; simp
            · rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, hmap₀,
                TauCeti.ArrowWalk.arrows_cons]; congr 2; dsimp only
              exact sigmaCAArc_ext I (by simp [arc]; omega) (by simp [arc]; omega) (by simp [arc])
      | lossArc hpos hlt =>
        obtain ⟨q_prev, p₀', _, hmap₀⟩ := liftCAWalkToMLAux I p₀ hpos (colorAlt_of_cons halt)
        let arc : MLArc I (.node ⟨u.1 - 1, by omega⟩ q_prev)
            (.node ⟨(⟨I.L, Nat.lt_succ_self I.L⟩ : CAVertex I).1 - 1, by omega⟩ q_prev) :=
          MLArc.lossArc ⟨u.1 - 1, by omega⟩ (by dsimp only; omega) q_prev
        refine ⟨q_prev, ⟨TauCeti.ArrowWalk.cons p₀' arc, fun hlt' _ _ ↦ by simp at hlt', ?_⟩⟩
        rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, hmap₀,
          TauCeti.ArrowWalk.arrows_cons]; congr 2; dsimp only
        exact sigmaCAArc_ext I (by simp [arc]; omega) (by simp [arc]; omega) (by simp [arc])

private theorem mlVertex_node_caSink_eq_sink (I : CBPPInstance) (q : Fin I.Q) :
    (MLVertex.node ⟨(caSink I).1 - 1, by have := (caSink I).2; have := I.L_pos; omega⟩ q :
      MLVertex I) = MLVertex.sink I q := by
  rw [MLVertex.sink_def]; congr 1; exact Fin.ext (by dsimp; rw [caSink_val])

/-- Lift a non-empty color-alternating `0 → L` walk in `G_ca` to a `source → sink q` walk in
`G_ml` preserving the multiset of traversed arcs under `mlArcToSigma`. -/
noncomputable def liftCAWalkToML (I : CBPPInstance) (p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I))
    (halt : IsColorAlternatingCAArcWalk I p) :
    Σ q : Fin I.Q, TauCeti.ArrowWalk (MLArc I) .source (MLVertex.sink I q) :=
  let res := liftCAWalkToMLAux I p (by simp [I.L_pos]) halt
  ⟨res.1, (mlVertex_node_caSink_eq_sink I res.1) ▸ res.2.1⟩

theorem liftCAWalkToML_arrows_map (I : CBPPInstance)
    (p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I))
    (halt : IsColorAlternatingCAArcWalk I p) :
    (liftCAWalkToML I p halt).2.arrows.map (fun a ↦ mlArcToSigma I a.2.2) = p.arrows := by
  let res := liftCAWalkToMLAux I p (by simp [I.L_pos]) halt
  have hcast : ∀ (t : MLVertex I) (ht : t = MLVertex.sink I res.1)
      (q' : TauCeti.ArrowWalk (MLArc I) .source t),
      (ht ▸ q' : TauCeti.ArrowWalk (MLArc I) .source _).arrows.map
        (fun a ↦ mlArcToSigma I a.2.2) = q'.arrows.map (fun a ↦ mlArcToSigma I a.2.2) := by
    rintro _ rfl _; rfl
  exact (hcast _ (mlVertex_node_caSink_eq_sink I res.1) res.2.1).trans res.2.2.2

private theorem count_map_sum_eq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) (b : β) (w : ℝ) :
    (∑ a : α, if f a = b then (l.count a : ℝ) * w else 0) = ((l.map f).count b : ℝ) * w := by
  induction l with | nil => simp | cons x rest ih =>
    have hstep : (∑ a : α, if f a = b then ((x :: rest).count a : ℝ) * w else 0) =
        (if f x = b then w else 0) + ∑ a : α, if f a = b then (rest.count a : ℝ) * w else 0 := by
      rw [show (if f x = b then w else 0) = ∑ a : α, if a = x then (if f a = b then w else 0)
          else 0 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases hax : a = x
      · subst hax; simp [List.count_cons_self, Nat.cast_add]; split_ifs <;> ring
      · simp [List.count_cons_of_ne (Ne.symm hax), hax]
    rw [hstep, ih, List.map_cons]; by_cases hf : f x = b
    · simp [hf, List.count_cons_self, Nat.cast_add]; ring
    · simp [hf, List.count_cons_of_ne hf]
private theorem mlToCA_walkAssignment (I : CBPPInstance)
    {s t : MLVertex I} (p' : TauCeti.ArrowWalk (MLArc I) s t) (w : ℝ)
    {s' t' : CAVertex I} (p : TauCeti.ArrowWalk (CAArc I) s' t')
    (hmap : p'.arrows.map (fun a ↦ mlArcToSigma I a.2.2) = p.arrows) :
    mlToCA I (TauCeti.walkAssignment p' w) = TauCeti.walkAssignment p w := by
  funext i j e'; rw [mlToCA_apply, TauCeti.walkAssignment_apply, nsmul_eq_mul, ← hmap]
  have heq_sigma : (∑ v, ∑ v', ∑ e : MLArc I v v',
        if mlArcToSigma I e = ⟨i, j, e'⟩ then TauCeti.walkAssignment p' w e else 0) =
      ∑ a : (Σ v v' : MLVertex I, MLArc I v v'),
        if mlArcToSigma I a.2.2 = ⟨i, j, e'⟩ then (p'.arrows.count a : ℝ) * w else 0 := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [TauCeti.walkAssignment_apply, nsmul_eq_mul, list_count_dec_congr _ inferInstance]
  rw [heq_sigma, list_count_dec_congr _ inferInstance]
  exact count_map_sum_eq (fun a : Σ v v' : MLVertex I, MLArc I v v' ↦ mlArcToSigma I a.2.2)
    p'.arrows ⟨i, j, e'⟩ w
private theorem excessAt_ml_walkAssignment (I : CBPPInstance) (q : Fin I.Q)
    (p' : TauCeti.ArrowWalk (MLArc I) .source (MLVertex.sink I q)) (w : ℝ) :
    TauCeti.excessAt (TauCeti.walkAssignment p' w) .source = -w ∧
      ∀ (j : Fin I.L) (q' : Fin I.Q), j.1 + 1 < I.L →
        TauCeti.excessAt (TauCeti.walkAssignment p' w) (.node j q') = 0 := by
  have hns : MLVertex.sink I q ≠ MLVertex.source := by rw [MLVertex.sink_def]; simp
  refine ⟨by rw [TauCeti.excessAt_walkAssignment, ite_eq_right_iff.mpr (fun h ↦ absurd h hns.symm),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring, fun j q' hj ↦ ?_⟩
  have h1 : MLVertex.node j q' ≠ MLVertex.sink I q := by
    rw [MLVertex.sink_def]; intro h; have hv := congrArg Fin.val (MLVertex.node.inj h).1
    dsimp at hv; omega
  rw [TauCeti.excessAt_walkAssignment, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ by simp at h), sub_self]
private theorem ml_lifted_list_int {I : CBPPInstance} {v w : MLVertex I} (e : MLArc I v w) :
    ∀ (l : List (ℝ × TauCeti.ArrowWalk (CAArc I) 0 (caSink I))),
      (∀ wp ∈ l, ∃ wn : ℕ, 1 ≤ wn ∧ wp.1 = wn) →
      ∀ hvl : ∀ wp ∈ l, IsColorAlternatingCAArcWalk I wp.2,
      ∃ xn : ℕ, (l.attach.map fun wp ↦
        TauCeti.walkAssignment (liftCAWalkToML I wp.1.2 (hvl wp.1 wp.2)).2 wp.1.1).sum e = xn := by
  intro l hl hvl; induction l with | nil => exact ⟨0, by simp⟩ | cons wp rest ih =>
    obtain ⟨wn, _, hwn_eq⟩ := hl wp List.mem_cons_self
    obtain ⟨xn, hxn⟩ := ih (fun r hr ↦ hl r (List.mem_cons_of_mem wp hr))
      (fun r hr ↦ hvl r (List.mem_cons_of_mem wp hr))
    rw [List.attach_cons, List.map_cons, List.sum_cons]
    simp only [Pi.add_apply, List.map_map, TauCeti.walkAssignment_apply, nsmul_eq_mul, hwn_eq]
    exact ⟨_ * wn + xn, by simp only [Nat.cast_add, Nat.cast_mul]; congr 1⟩
private theorem ca_to_ml_core (I : CBPPInstance) {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFLPRelaxFeasible I x z) :
    ∃ x' : TauCeti.Assignment (MLArc I) ℝ,
      IsMLAFLPRelaxFeasible I x' z ∧ mlToCA I x' = x ∧
      (IsCAIntegral I x z → IsMLIntegral I x' z) ∧
      (∀ (S : Finset (CAVertex I)), (∀ i j (e : CAArc I i j), x e ≠ 0 → i ∈ S ∧ j ∈ S) →
        ∀ v w (e : MLArc I v w), x' e ≠ 0 → v.toCA ∈ S ∧ w.toCA ∈ S) := by
  rcases (isCAAFLPRelaxFeasible_def I x z).1 h with ⟨hcore, hdem⟩
  obtain ⟨decomp, hvalid, hsum_z, hsum_x, hint_decomp⟩ := ca_exists_weighted_decomposition hcore
  let xwalks : List (TauCeti.Assignment (MLArc I) ℝ) := decomp.attach.map fun wp ↦
    TauCeti.walkAssignment (liftCAWalkToML I wp.1.2 (hvalid wp.1 wp.2).2.2).2 wp.1.1
  let x' : TauCeti.Assignment (MLArc I) ℝ := xwalks.sum
  have hmlToCA : mlToCA I x' = x := by
    dsimp only [x', xwalks]; rw [mlToCA_list_sum, List.map_map]; simp only [Function.comp_def]
    rw [List.map_congr_left (g := fun wp ↦ TauCeti.walkAssignment wp.1.2 wp.1.1) fun wp _ ↦
        mlToCA_walkAssignment I _ wp.1.1 wp.1.2
          (liftCAWalkToML_arrows_map I wp.1.2 (hvalid wp.1 wp.2).2.2),
      map_attach_val decomp (fun wp ↦ TauCeti.walkAssignment wp.2 wp.1), ← hsum_x]
  refine ⟨x', IsMLAFLPRelaxFeasible.of_interior ?_ ((isCAAFCore_def I x z).1 hcore).2.1 ?_ ?_ ?_,
    hmlToCA, ?_, ?_⟩
  · intro _ _ e; dsimp only [x']; rw [list_sum_assign_apply]; exact List.sum_nonneg fun r hr ↦ by
      obtain ⟨_, hf, rfl⟩ := List.mem_map.1 hr; obtain ⟨wp, _, rfl⟩ := List.mem_map.1 hf
      exact TauCeti.walkAssignment_nonneg _ (hvalid wp.1 wp.2).1.le _ _ e
  · dsimp only [x', xwalks]; rw [excessAt_ml_list_sum, List.map_map]; simp only [Function.comp_def]
    simp_rw [(excessAt_ml_walkAssignment I _ _ _).1]
    rw [map_attach_val decomp (fun wp ↦ -wp.1), sum_map_fst_neg, hsum_z]
  · intro j q hj; dsimp only [x', xwalks]; rw [excessAt_ml_list_sum, List.map_map]
    refine List.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨wp, _, rfl⟩ := List.mem_map.1 hr
    exact (excessAt_ml_walkAssignment I _ _ _).2 j q hj
  · intro u; rw [← mlToCA_demandSum, hmlToCA, hdem u]
  · intro hint_xz; exact (isMLIntegral_def I x' z).2 ⟨((isCAIntegral_def I x z).1 hint_xz).1,
      fun _ _ e ↦ ml_lifted_list_int e decomp (hint_decomp hint_xz)
        (fun wp hwp ↦ (hvalid wp hwp).2.2)⟩
  · intro S hS v w e he_ne
    dsimp only [x', xwalks] at he_ne; rw [list_sum_assign_apply, List.map_map] at he_ne
    obtain ⟨wp, _, hwp_ne⟩ : ∃ wp ∈ decomp.attach, TauCeti.walkAssignment
        (liftCAWalkToML I wp.1.2 (hvalid wp.1 wp.2).2.2).2 wp.1.1 e ≠ 0 := by
      by_contra hno; push Not at hno; exact he_ne (List.sum_eq_zero fun r hr ↦ by
        obtain ⟨wp, hwp, rfl⟩ := List.mem_map.1 hr; exact hno wp hwp)
    have hmem_ca : mlArcToSigma I e ∈ wp.1.2.arrows := by
      rw [← liftCAWalkToML_arrows_map I wp.1.2 (hvalid wp.1 wp.2).2.2]
      exact List.mem_map.2 ⟨⟨v, w, e⟩, by
        by_contra hn; exact hwp_ne (TauCeti.walkAssignment_eq_zero_of_notMem _ _ hn), rfl⟩
    rcases hsig : mlArcToSigma I e with ⟨i₀, j₀, e₀⟩
    have hterm : wp.1.1 ≤ TauCeti.walkAssignment wp.1.2 wp.1.1 e₀ := by
      rw [TauCeti.walkAssignment_apply, nsmul_eq_mul, list_count_dec_congr _ inferInstance]
      simpa using mul_le_mul_of_nonneg_right
        (Nat.one_le_cast.2 (List.count_pos_iff.2 (hsig ▸ hmem_ca))) (hvalid wp.1 wp.2).1.le
    have hle_sum : TauCeti.walkAssignment wp.1.2 wp.1.1 e₀ ≤ x e₀ := by
      rw [hsum_x, list_sum_assign_apply, List.map_map]; exact mem_le_list_sum_of_nonneg
        (fun r hr ↦ by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr; exact
          TauCeti.walkAssignment_nonneg _ (hvalid a ha).1.le _ _ _)
        (List.mem_map.2 ⟨wp.1, wp.2, rfl⟩)
    rw [show v.toCA = i₀ by rw [← mlArcToSigma_fst I e, hsig],
      show w.toCA = j₀ by rw [← mlArcToSigma_snd_fst I e, hsig]]
    exact hS i₀ j₀ e₀ (lt_of_lt_of_le (hvalid wp.1 wp.2).1 (le_trans hterm hle_sum)).ne'

/-- Lemma `lemma:ca-to-ml` (LP relaxation, `tex/pseudo.tex:284-295`). -/
theorem ca_to_ml_lp (I : CBPPInstance) {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFLPRelaxFeasible I x z) :
    ∃ x' : TauCeti.Assignment (MLArc I) ℝ, IsMLAFLPRelaxFeasible I x' z :=
  let ⟨x', hlp', _⟩ := ca_to_ml_core I h; ⟨x', hlp'⟩

/-- Lemma `lemma:ca-to-ml` (MILP version, `tex/pseudo.tex:284-295`). -/
theorem ca_to_ml_milp (I : CBPPInstance) {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFFeasible I x z) :
    ∃ x' : TauCeti.Assignment (MLArc I) ℝ, IsMLAFFEasible I x' z :=
  let ⟨hlp, hint⟩ := (isCAAFFeasible_def I x z).1 h
  let ⟨x', hlp', _, hint', _⟩ := ca_to_ml_core I hlp
  ⟨x', (isMLAFFEasible_def I x' z).2 ⟨hlp', hint' hint⟩⟩

/-! ## 2. LP Equivalence & Section 3.1 Modeling Theorem -/

/-- Set of objective values `z` achievable by feasible solutions of the LP relaxation of `AF_ml`. -/
def mlafLPObjSet (I : CBPPInstance) : Set ℝ :=
  {z | ∃ x : TauCeti.Assignment (MLArc I) ℝ, IsMLAFLPRelaxFeasible I x z}
theorem mlafLPObjSet_def (I : CBPPInstance) (z : ℝ) :
    z ∈ mlafLPObjSet I ↔ ∃ x : TauCeti.Assignment (MLArc I) ℝ, IsMLAFLPRelaxFeasible I x z :=
  Iff.rfl

/-- Set of objective values `z` achievable by feasible solutions of the LP relaxation of `AF_ca`. -/
def caafLPObjSet (I : CBPPInstance) : Set ℝ :=
  {z | ∃ x : TauCeti.Assignment (CAArc I) ℝ, IsCAAFLPRelaxFeasible I x z}
theorem caafLPObjSet_def (I : CBPPInstance) (z : ℝ) :
    z ∈ caafLPObjSet I ↔ ∃ x : TauCeti.Assignment (CAArc I) ℝ, IsCAAFLPRelaxFeasible I x z :=
  Iff.rfl

theorem mlafLPObjSet_eq_caafLPObjSet (I : CBPPInstance) : mlafLPObjSet I = caafLPObjSet I := by
  ext z; exact ⟨fun ⟨x, hx⟩ ↦ ⟨mlToCA I x, mlToCA_isCAAFLPRelaxFeasible I hx⟩,
    fun ⟨x, hx⟩ ↦ ca_to_ml_lp I hx⟩
theorem caafLPObjSet_bddBelow (I : CBPPInstance) : BddBelow (caafLPObjSet I) :=
  ⟨0, fun _ ⟨_, hx⟩ ↦ ((isCAAFCore_def I _ _).1 ((isCAAFLPRelaxFeasible_def I _ _).1 hx).1).2.1⟩

/-- Theorem (`tex/pseudo.tex:299-301`): the LP relaxation lower bounds of `AF_ml` and `AF_ca`
coincide. -/
theorem af_ml_lp_lowerBound_eq_af_ca (I : CBPPInstance) :
    sInf (mlafLPObjSet I) = sInf (caafLPObjSet I) :=
  congrArg sInf (mlafLPObjSet_eq_caafLPObjSet I)

theorem ml_patternSolution_of_feasible {I : CBPPInstance}
    {x : TauCeti.Assignment (MLArc I) ℝ} {zn : ℕ} (h : IsMLAFFEasible I x (zn : ℝ)) :
    ∃ pat : CBPPPatternSolution I, pat.patterns.length = zn :=
  ca_patternSolution_of_feasible (mlToCA_isCAAFFeasible I h)
theorem ml_feasible_of_patternSolution {I : CBPPInstance} (pat : CBPPPatternSolution I) :
    ∃ x : TauCeti.Assignment (MLArc I) ℝ, IsMLAFFEasible I x (pat.patterns.length : ℝ) := by
  obtain ⟨x, hx, _⟩ := ca_feasible_of_patternSolution pat; exact ca_to_ml_milp I hx

/-- Section 3.1 modeling claim (`tex/pseudo.tex:38`): formulation `AF_ml` models the CBPP. -/
theorem af_ml_models_cbpp (I : CBPPInstance) (k : ℕ) :
    (∃ sol : CBPPPartitionSolution I, sol.numBins = k) ↔
      ∃ x : TauCeti.Assignment (MLArc I) ℝ, IsMLAFFEasible I x (k : ℝ) := by
  rw [af_ca_models_cbpp]
  exact ⟨fun ⟨x, hx⟩ ↦ ca_to_ml_milp I hx, fun ⟨x, hx⟩ ↦ ⟨mlToCA I x, mlToCA_isCAAFFeasible I hx⟩⟩
theorem af_ml_models_cbpp_patterns (I : CBPPInstance) (k : ℕ) :
    (∃ pat : CBPPPatternSolution I, pat.patterns.length = k) ↔
      ∃ x : TauCeti.Assignment (MLArc I) ℝ, IsMLAFFEasible I x (k : ℝ) :=
  ⟨fun ⟨pat, h⟩ ↦ h ▸ ml_feasible_of_patternSolution pat,
    fun ⟨_, hx⟩ ↦ ml_patternSolution_of_feasible hx⟩

/-! ## 3. Section 3.3 Claim: Set-Partition LP Relaxation Equivalence (`tex/pseudo.tex:224`) -/

/-- A valid item-type packing pattern for the Gilmore–Gomory set-partition formulation. -/
def IsTypePackingPattern (I : CBPPInstance) (P : List (Fin I.m)) : Prop :=
  P ≠ [] ∧ (P.map I.len).sum ≤ I.L ∧ P.IsChain fun u v ↦ I.color u ≠ I.color v
theorem isTypePackingPattern_def (I : CBPPInstance) (P : List (Fin I.m)) :
    IsTypePackingPattern I P ↔
      P ≠ [] ∧ (P.map I.len).sum ≤ I.L ∧ P.IsChain fun u v ↦ I.color u ≠ I.color v := Iff.rfl

/-- Subtype of valid item-type packing patterns for `I`. -/
abbrev TypePackingPattern (I : CBPPInstance) : Type :=
  {P : List (Fin I.m) // IsTypePackingPattern I P}

/-- Feasibility of `(lam, z)` for the linear programming relaxation of the set-partition
formulation (`tex/pseudo.tex:224`). -/
def IsSetPartitionLPFeasible (I : CBPPInstance) (lam : TypePackingPattern I →₀ ℝ) (z : ℝ) :
    Prop :=
  (∀ P, 0 ≤ lam P) ∧ (lam.sum fun _ v ↦ v) = z ∧
    ∀ u : Fin I.m, (lam.sum fun P v ↦ (P.1.count u : ℝ) * v) = (I.demand u : ℝ)
theorem isSetPartitionLPFeasible_def (I : CBPPInstance) (lam : TypePackingPattern I →₀ ℝ)
    (z : ℝ) :
    IsSetPartitionLPFeasible I lam z ↔ (∀ P, 0 ≤ lam P) ∧ (lam.sum fun _ v ↦ v) = z ∧
      ∀ u : Fin I.m, (lam.sum fun P v ↦ (P.1.count u : ℝ) * v) = (I.demand u : ℝ) := Iff.rfl

/-- Set of objective values `z` achievable by the set-partition LP relaxation. -/
def setPartitionLPObjSet (I : CBPPInstance) : Set ℝ :=
  {z | ∃ lam : TypePackingPattern I →₀ ℝ, IsSetPartitionLPFeasible I lam z}
theorem setPartitionLPObjSet_def (I : CBPPInstance) (z : ℝ) :
    z ∈ setPartitionLPObjSet I ↔
      ∃ lam : TypePackingPattern I →₀ ℝ, IsSetPartitionLPFeasible I lam z := Iff.rfl

private noncomputable def caArcItem? {I : CBPPInstance} {i j : CAVertex I} :
    CAArc I i j → Option (Fin I.m)
  | .itemArc _ _ _ _ h => some h.choose | .lossArc _ _ _ => none
private theorem caArcItem?_itemArc {I : CBPPInstance} (i j : CAVertex I) (q : Fin I.Q)
    (hlt : i.1 < j.1) (h : ∃ u, I.len u = j.1 - i.1 ∧ I.color u = q) :
    caArcItem? (CAArc.itemArc i j q hlt h) = some h.choose := rfl
private theorem caArcItem?_lossArc {I : CBPPInstance} (i : CAVertex I) (hpos : 0 < i.1)
    (hlt : i.1 < I.L) : caArcItem? (CAArc.lossArc i hpos hlt) = none := rfl
private theorem caArcItem?_eq_some_iff {I : CBPPInstance} {i j : CAVertex I}
    (e : CAArc I i j) (u : Fin I.m) :
    caArcItem? e = some u ↔ j.1 - i.1 = I.len u ∧ e.color = (I.color u).castSucc := by
  cases e with
  | itemArc _ q _ h =>
    have hc := h.choose_spec; constructor
    · intro hs; simp only [caArcItem?, Option.some.injEq] at hs; subst hs
      exact ⟨hc.1.symm, by simp [hc.2]⟩
    · rintro ⟨hl, hcol⟩; simp only [caArcItem?, Option.some.injEq, CAArc.color_itemArc] at hcol ⊢
      exact I.unique_len_color
        (Prod.ext (hc.1.trans hl) (hc.2.trans (Fin.castSucc_injective _ hcol)))
  | lossArc => simp [caArcItem?, (Fin.castSucc_ne_last (I.color u)).symm]
private noncomputable def caWalkTypes {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) : List (Fin I.m) :=
  p.arrows.filterMap fun a ↦ caArcItem? a.2.2
private theorem caWalkTypes_cons {I : CBPPInstance} {s u v : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s u) (e : CAArc I u v) :
    caWalkTypes (p.cons e) =
      caWalkTypes p ++ (match caArcItem? e with | some w => [w] | none => []) := by
  simp only [caWalkTypes, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append]
  cases hopt : caArcItem? e <;> simp [hopt]
private theorem caWalkTypes_ne_nil {I : CBPPInstance} :
    ∀ {s t : CAVertex I} (p : TauCeti.ArrowWalk (CAArc I) s t),
      s.1 = 0 → p.arrows ≠ [] → caWalkTypes p ≠ []
  | s, _, .nil _, _, hne => absurd (TauCeti.ArrowWalk.arrows_nil (s := s)) hne
  | _, _, .cons p₀ e, hs0, _ => by
    by_cases h0 : p₀.arrows = []
    · obtain rfl := @Quiver.Path.eq_of_length_zero _ ⟨CAArc I⟩ _ _ p₀
        (TauCeti.ArrowWalk.arrows_eq_nil_iff.1 h0)
      cases e with
      | itemArc _ _ _ _ => rw [caWalkTypes_cons, caArcItem?_itemArc]; simp
      | lossArc hpos => omega
    · rw [caWalkTypes_cons]; intro h
      exact caWalkTypes_ne_nil p₀ hs0 h0 (List.append_eq_nil_iff.1 h).1
private theorem caWalkTypes_isTypePackingPattern {I : CBPPInstance}
    {p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I)} (hne : p.arrows ≠ [])
    (halt : IsColorAlternatingCAArcWalk I p) : IsTypePackingPattern I (caWalkTypes p) := by
  have hlen : ∀ {s t : CAVertex I} (q : TauCeti.ArrowWalk (CAArc I) s t),
      ((caWalkTypes q).map I.len).sum + s.1 ≤ t.1 := by
    intro s t q
    induction q with
    | nil => simp [caWalkTypes]
    | @cons u v q₀ e ih =>
      have he' : ((match caArcItem? e with | some w => [w] | none => []).map I.len).sum +
          u.1 ≤ v.1 := by
        cases e with
        | itemArc _ _ _ hex => rw [caArcItem?_itemArc]; simp [hex.choose_spec.1]; omega
        | lossArc => rw [caArcItem?_lossArc]; simp; omega
      rw [caWalkTypes_cons q₀ e, List.map_append, List.sum_append]; omega
  have hmap : ∀ {s t : CAVertex I} (q : TauCeti.ArrowWalk (CAArc I) s t), t.1 < I.L →
      (caWalkTypes q).map (fun u ↦ (I.color u).castSucc) = q.arrows.map (fun a ↦ a.2.2.color) := by
    intro s t q ht
    induction q with
    | nil => simp [caWalkTypes]
    | @cons _ _ q₀ e ih =>
      cases e with
      | itemArc _ _ hlt hex =>
        rw [caWalkTypes_cons q₀ _, TauCeti.ArrowWalk.arrows_cons, List.map_append,
          List.map_append, ih (lt_trans hlt ht), caArcItem?_itemArc]; simp [hex.choose_spec.2]
      | lossArc => simp at ht
  refine ⟨caWalkTypes_ne_nil p rfl hne, by simpa using hlen p, ?_⟩
  obtain ⟨u, p₀, e, rfl, _⟩ := caWalk_eq_cons_of_length_pos p
    (Nat.pos_of_ne_zero fun h0 ↦ hne (TauCeti.ArrowWalk.arrows_eq_nil_iff.2 h0))
  have hchain : ((caWalkTypes (p₀.cons e)).map (fun w ↦ (I.color w).castSucc)).IsChain
      (· ≠ ·) := by
    rw [isColorAlternatingCAArcWalk_def, TauCeti.ArrowWalk.arrows_cons, List.map_append] at halt
    rw [caWalkTypes_cons p₀ e, List.map_append, hmap p₀ (by simpa using e.lt)]
    cases hopt : caArcItem? e with
    | none => simp only [List.map_nil, List.append_nil]; exact (List.isChain_append.1 halt).1
    | some v => simpa [((caArcItem?_eq_some_iff e v).1 hopt).2.symm] using halt
  rw [List.isChain_map] at hchain; exact hchain.imp fun {_ _} h hc ↦ h (congrArg Fin.castSucc hc)

private theorem caDemandSum_walkAssignment_mul {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) (c : ℝ) (w : Fin I.m) :
    caDemandSum I (TauCeti.walkAssignment p c) w = ((caWalkTypes p).count w : ℝ) * c := by
  have hsgl : ∀ {u v : CAVertex I} (e : CAArc I u v),
      caDemandSum I (TauCeti.Assignment.single e (1 : ℝ)) w =
        if caArcItem? e = some w then 1 else 0 := fun {u v} e ↦ by
    rw [caDemandSum_def, Finset.sum_eq_single_of_mem u (Finset.mem_univ u),
      Finset.sum_eq_single_of_mem v (Finset.mem_univ v),
      Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · simp [caArcItem?_eq_some_iff]
    · exact fun _ _ he' ↦ by
        rw [TauCeti.Assignment.single_apply_of_ne e 1 (by simpa using he')]; simp
    · exact fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ hj (congrArg (·.2.1) h))]; simp
    · exact fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ hi (congrArg Sigma.fst h))]; simp
  have h1 : caDemandSum I (TauCeti.walkAssignment p 1) w = ((caWalkTypes p).count w : ℝ) := by
    induction p with | nil => simp [TauCeti.walkAssignment_nil, caWalkTypes] | @cons u v p₀ e ih =>
      rw [TauCeti.walkAssignment_cons, caDemandSum_add, ih, hsgl, caWalkTypes_cons p₀ e,
        List.count_append, Nat.cast_add]
      cases caArcItem? e with | none => simp | some a => by_cases ha : a = w <;> simp [ha]
  rw [show caDemandSum I (TauCeti.walkAssignment p c) w =
      c * caDemandSum I (TauCeti.walkAssignment p 1) w by
    simp only [caDemandSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [TauCeti.walkAssignment_apply, nsmul_eq_mul]; split_ifs <;> ring, h1]; ring

private def caTypeItemArc {I : CBPPInstance} (s : CAVertex I) (u : Fin I.m)
    (hs : s.1 + I.len u ≤ I.L) : CAArc I s ⟨s.1 + I.len u, Nat.lt_succ_of_le hs⟩ :=
  CAArc.itemArc s ⟨s.1 + I.len u, Nat.lt_succ_of_le hs⟩ (I.color u)
    (by simpa using I.len_pos u) ⟨u, by simp, rfl⟩
private def caWalkOfTypeList (I : CBPPInstance) :
    ∀ (s : CAVertex I) (P : List (Fin I.m)) (t : CAVertex I),
      t.1 = s.1 + (P.map I.len).sum → TauCeti.ArrowWalk (CAArc I) s t
  | s, [], t, ht => (Fin.ext (by simpa using ht.symm) : s = t) ▸ TauCeti.ArrowWalk.nil s
  | s, u :: rest, t, ht =>
    have hs : s.1 + I.len u ≤ I.L := by
      have := t.2; simp only [List.map_cons, List.sum_cons] at ht; omega
    ((TauCeti.ArrowWalk.nil s).cons (caTypeItemArc s u hs)).comp
      (caWalkOfTypeList I ⟨s.1 + I.len u, Nat.lt_succ_of_le hs⟩ rest t
        (by simp only [List.map_cons, List.sum_cons] at ht ⊢; omega))
private theorem caWalkOfTypeList_cons_arrows (I : CBPPInstance) (s : CAVertex I) (u : Fin I.m)
    (rest : List (Fin I.m)) (t : CAVertex I) (ht : t.1 = s.1 + ((u :: rest).map I.len).sum) :
    ∃ (hs : s.1 + I.len u ≤ I.L) (ht' : t.1 = s.1 + I.len u + (rest.map I.len).sum),
      (caWalkOfTypeList I s (u :: rest) t ht).arrows =
        ⟨s, ⟨s.1 + I.len u, Nat.lt_succ_of_le hs⟩, caTypeItemArc s u hs⟩ ::
          (caWalkOfTypeList I ⟨s.1 + I.len u, Nat.lt_succ_of_le hs⟩ rest t ht').arrows :=
  ⟨by have := t.2; simp only [List.map_cons, List.sum_cons] at ht; omega,
   by simp only [List.map_cons, List.sum_cons] at ht ⊢; omega, by simp [caWalkOfTypeList]⟩
private theorem caWalkOfTypeList_colors (I : CBPPInstance) :
    ∀ (s : CAVertex I) (P : List (Fin I.m)) (t : CAVertex I) (ht : t.1 = s.1 + (P.map I.len).sum),
      (caWalkOfTypeList I s P t ht).arrows.map (fun a ↦ a.2.2.color) =
        P.map (fun u ↦ (I.color u).castSucc)
  | s, [], t, ht => by
    have hst : s = t := Fin.ext (by simpa using ht.symm); subst hst; simp [caWalkOfTypeList]
  | s, _ :: rest, t, ht => by
    rw [caWalkOfTypeList, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.map_cons,
      List.map_cons]; simp only [caTypeItemArc, CAArc.color_itemArc]
    exact congrArg (_ :: ·) (caWalkOfTypeList_colors I _ rest t _)
private theorem caWalkTypes_caWalkOfTypeList (I : CBPPInstance) :
    ∀ (s : CAVertex I) (P : List (Fin I.m)) (t : CAVertex I) (ht : t.1 = s.1 + (P.map I.len).sum),
      caWalkTypes (caWalkOfTypeList I s P t ht) = P
  | s, [], t, ht => by
    have hst : s = t := Fin.ext (by simpa using ht.symm); subst hst
    simp [caWalkOfTypeList, caWalkTypes]
  | s, u :: rest, t, ht => by
    have hs : s.1 + I.len u ≤ I.L := by
      have := t.2; simp only [List.map_cons, List.sum_cons] at ht; omega
    have hitem : caArcItem? (caTypeItemArc s u hs) = some u :=
      (caArcItem?_eq_some_iff _ u).2 ⟨by simp, by simp [caTypeItemArc]⟩
    rw [caWalkOfTypeList, caWalkTypes, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.filterMap_cons,
      hitem]
    simpa [caWalkTypes] using congrArg (u :: ·) (caWalkTypes_caWalkOfTypeList I _ rest t _)
private def caTypeLossArc {I : CBPPInstance} (i : CAVertex I) (hpos : 0 < i.1) (hlt : i.1 < I.L) :
    CAArc I i (caSink I) := (caSink_def I).symm ▸ CAArc.lossArc i hpos hlt
private theorem caTypeLossArc_color {I : CBPPInstance} (i : CAVertex I) (hpos : 0 < i.1)
    (hlt : i.1 < I.L) : (caTypeLossArc i hpos hlt).color = Fin.last I.Q := by
  have h : ∀ (t : CAVertex I) (ht : t = ⟨I.L, Nat.lt_succ_self I.L⟩),
      ((ht.symm ▸ CAArc.lossArc i hpos hlt : CAArc I i t)).color = Fin.last I.Q := by
    rintro _ rfl; simp
  exact h (caSink I) (caSink_def I)
private theorem caTypeLossArc_item? {I : CBPPInstance} (i : CAVertex I) (hpos : 0 < i.1)
    (hlt : i.1 < I.L) : caArcItem? (caTypeLossArc i hpos hlt) = none := by
  have h : ∀ (t : CAVertex I) (ht : t = ⟨I.L, Nat.lt_succ_self I.L⟩),
      caArcItem? ((ht.symm ▸ CAArc.lossArc i hpos hlt : CAArc I i t)) = none := by
    rintro _ rfl; rfl
  exact h (caSink I) (caSink_def I)
private def caWalkOfTypePattern (I : CBPPInstance) (P : List (Fin I.m)) (hne : P ≠ [])
    (hlen : (P.map I.len).sum ≤ I.L) : TauCeti.ArrowWalk (CAArc I) 0 (caSink I) :=
  if hL : (P.map I.len).sum = I.L then caWalkOfTypeList I 0 P (caSink I) (by simp [hL])
  else
    have hpos : 0 < (P.map I.len).sum := by
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil P hne
      exact lt_of_lt_of_le (I.len_pos u₀) (List.le_sum_of_mem (List.mem_map.2 ⟨u₀, hu₀, rfl⟩))
    TauCeti.ArrowWalk.cons
      (caWalkOfTypeList I 0 P ⟨(P.map I.len).sum, lt_of_le_of_lt hlen (Nat.lt_succ_self I.L)⟩
        (by simp))
      (caTypeLossArc ⟨(P.map I.len).sum, lt_of_le_of_lt hlen (Nat.lt_succ_self I.L)⟩ hpos
        (lt_of_le_of_ne hlen hL))
private theorem caWalkOfTypePattern_colorAlt (I : CBPPInstance) (P : List (Fin I.m))
    (hne : P ≠ []) (hlen : (P.map I.len).sum ≤ I.L)
    (halt : P.IsChain fun u v ↦ I.color u ≠ I.color v) :
    IsColorAlternatingCAArcWalk I (caWalkOfTypePattern I P hne hlen) := by
  have hchain_P : (P.map fun u ↦ (I.color u).castSucc).IsChain (· ≠ ·) := by
    rw [List.isChain_map]; exact halt.imp fun {_ _} h hc ↦ h (Fin.castSucc_injective _ hc)
  dsimp only [caWalkOfTypePattern]; split_ifs with hL
  · rw [isColorAlternatingCAArcWalk_def, caWalkOfTypeList_colors]; exact hchain_P
  · rw [isColorAlternatingCAArcWalk_def, TauCeti.ArrowWalk.arrows_cons, List.map_append,
      caWalkOfTypeList_colors]
    refine List.IsChain.append hchain_P (List.isChain_singleton _) fun a ha b hb ↦ ?_
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_getLast? ha)
    simp only [List.map_cons, List.map_nil, caTypeLossArc_color, List.head?_cons,
      Option.mem_some_iff] at hb; subst hb; exact Fin.castSucc_ne_last _
private theorem caWalkOfTypePattern_types (I : CBPPInstance) (P : List (Fin I.m))
    (hne : P ≠ []) (hlen : (P.map I.len).sum ≤ I.L) :
    caWalkTypes (caWalkOfTypePattern I P hne hlen) = P := by
  dsimp only [caWalkOfTypePattern]; split_ifs with hL
  · rw [caWalkTypes_caWalkOfTypeList]
  · rw [caWalkTypes_cons, caWalkTypes_caWalkOfTypeList, caTypeLossArc_item?]; simp
private theorem isCAAFCore_walkAssignment_mul {I : CBPPInstance}
    {p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I)} (halt : IsColorAlternatingCAArcWalk I p)
    {w : ℝ} (hw : 0 ≤ w) : IsCAAFCore I (TauCeti.walkAssignment p w) w := by
  have h1 := (isCAAFCore_def I _ _).1 (ca_isCAAFCore_walkAssignment_one halt)
  refine IsCAAFCore.of_interior (fun i j e ↦ TauCeti.walkAssignment_nonneg p hw i j e) hw ?_ ?_ ?_
  · rw [TauCeti.excessAt_walkAssignment, ite_eq_right_iff.mpr (fun h ↦ absurd h
      (ca_zero_ne_sink I)), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
  · intro j hj0 hjL
    rw [TauCeti.excessAt_walkAssignment,
      ite_eq_right_iff.mpr (fun h ↦ absurd (by subst h; simp) hjL),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by subst h; simp) hj0), sub_self]
  · intro j hj0 hjL q
    rw [show caInColorSum I (TauCeti.walkAssignment p w) j q.castSucc =
          w * caInColorSum I (TauCeti.walkAssignment p 1) j q.castSucc by
        simp_rw [caInColorSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [TauCeti.walkAssignment_apply, nsmul_eq_mul]; split_ifs <;> ring,
      show caOutOtherSum I (TauCeti.walkAssignment p w) j q.castSucc =
          w * caOutOtherSum I (TauCeti.walkAssignment p 1) j q.castSucc by
        simp_rw [caOutOtherSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [TauCeti.walkAssignment_apply, nsmul_eq_mul]; split_ifs <;> ring]
    exact mul_le_mul_of_nonneg_left (h1.2.2.2.2.2 j hj0 hjL q) hw

/-- Converting a feasible `AF_ca` LP relaxation solution to a set-partition LP relaxation
solution (`tex/pseudo.tex:224`). -/
theorem caaf_to_setPartition_lp (I : CBPPInstance) {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFLPRelaxFeasible I x z) :
    ∃ lam : TypePackingPattern I →₀ ℝ, IsSetPartitionLPFeasible I lam z := by
  classical
  rcases (isCAAFLPRelaxFeasible_def I x z).1 h with ⟨hcore, hdem⟩
  obtain ⟨decomp, hvalid, hsum_z, hsum_x, _⟩ := ca_exists_weighted_decomposition hcore
  let lam : TypePackingPattern I →₀ ℝ := (decomp.attach.map fun wp ↦ Finsupp.single
    (⟨caWalkTypes wp.1.2, caWalkTypes_isTypePackingPattern (hvalid wp.1 wp.2).2.1
      (hvalid wp.1 wp.2).2.2⟩ : TypePackingPattern I) wp.1.1).sum
  have hlam_sum : ∀ (g : TypePackingPattern I → ℝ → ℝ), (∀ P, g P 0 = 0) →
      (∀ P a b, g P (a + b) = g P a + g P b) →
      ∀ (l : List (TypePackingPattern I →₀ ℝ)), (l.sum.sum g) = (l.map fun f ↦ f.sum g).sum := by
    intro g hg0 hgadd l; induction l with | nil => simp | cons _ _ ih =>
      rw [List.sum_cons, Finsupp.sum_add_index (fun P _ ↦ hg0 P)
        (fun P _ a b ↦ hgadd P a b), ih, List.map_cons, List.sum_cons]
  refine ⟨lam, (isSetPartitionLPFeasible_def I lam z).2 ⟨fun P ↦ ?_, ?_, fun u ↦ ?_⟩⟩
  · dsimp only [lam]; rw [finsupp_list_sum_apply]; exact List.sum_nonneg fun r hr ↦ by
      obtain ⟨_, hf, rfl⟩ := List.mem_map.1 hr; obtain ⟨wp, _, rfl⟩ := List.mem_map.1 hf
      rw [Finsupp.single_apply]; split_ifs <;> [exact (hvalid wp.1 wp.2).1.le; exact le_rfl]
  · dsimp only [lam]; rw [hlam_sum _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), List.map_map]
    simp only [Function.comp_def]
    simp_rw [Finsupp.sum_single_index (h := fun (_ : TypePackingPattern I) (v : ℝ) ↦ v) rfl]
    rw [map_attach_val decomp Prod.fst, hsum_z]
  · dsimp only [lam]; rw [hlam_sum _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), List.map_map]
    simp only [Function.comp_def]; simp_rw [Finsupp.sum_single_index
      (h := fun (P : TypePackingPattern I) (v : ℝ) ↦ (P.1.count u : ℝ) * v) (mul_zero _)]
    rw [map_attach_val decomp (fun wp ↦ ((caWalkTypes wp.2).count u : ℝ) * wp.1), ← show
        caDemandSum I x u = (decomp.map fun wp ↦ ((caWalkTypes wp.2).count u : ℝ) * wp.1).sum by
      rw [hsum_x, caDemandSum_list_sum, List.map_map]; exact congrArg List.sum
        (List.map_congr_left fun wp _ ↦ caDemandSum_walkAssignment_mul wp.2 wp.1 u), hdem u]

/-- Converting a set-partition LP relaxation solution to a feasible `AF_ca` LP relaxation
solution (`tex/pseudo.tex:224`). -/
theorem setPartition_to_caaf_lp (I : CBPPInstance) {lam : TypePackingPattern I →₀ ℝ} {z : ℝ}
    (h : IsSetPartitionLPFeasible I lam z) :
    ∃ x : TauCeti.Assignment (CAArc I) ℝ, IsCAAFLPRelaxFeasible I x z := by
  classical
  rcases (isSetPartitionLPFeasible_def I lam z).1 h with ⟨hnonneg, htotal, hcov⟩
  let walkOfP : TypePackingPattern I → TauCeti.ArrowWalk (CAArc I) 0 (caSink I) :=
    fun P ↦ caWalkOfTypePattern I P.1 P.2.1 P.2.2.1
  let x : TauCeti.Assignment (CAArc I) ℝ :=
    ∑ P ∈ lam.support, TauCeti.walkAssignment (walkOfP P) (lam P)
  have hcore : IsCAAFCore I x z := by
    rw [← htotal, Finsupp.sum]; dsimp only [x]
    induction lam.support using Finset.induction_on with
    | empty => simpa using isCAAFCore_zero I
    | @insert P s hPs ih =>
      rw [Finset.sum_insert hPs, Finset.sum_insert hPs]
      exact (isCAAFCore_walkAssignment_mul
        (caWalkOfTypePattern_colorAlt I P.1 P.2.1 P.2.2.1 P.2.2.2) (hnonneg P)).add ih
  refine ⟨x, (isCAAFLPRelaxFeasible_def I x z).2 ⟨hcore, fun u ↦ ?_⟩⟩
  have hsum_dem : ∀ (s : Finset (TypePackingPattern I))
      (f : TypePackingPattern I → TauCeti.Assignment (CAArc I) ℝ),
      caDemandSum I (∑ P ∈ s, f P) u = ∑ P ∈ s, caDemandSum I (f P) u := fun s f ↦ by
    induction s using Finset.induction_on with | empty => simp | @insert P s' hPs' ih =>
      rw [Finset.sum_insert hPs', caDemandSum_add, ih, Finset.sum_insert hPs']
  dsimp only [x]; rw [hsum_dem, show (∑ P ∈ lam.support, caDemandSum I
      (TauCeti.walkAssignment (walkOfP P) (lam P)) u) = lam.sum fun P v ↦
      (P.1.count u : ℝ) * v by
    rw [Finsupp.sum]; exact Finset.sum_congr rfl fun P _ ↦ by
      rw [caDemandSum_walkAssignment_mul, caWalkOfTypePattern_types], hcov u]

theorem setPartitionLPObjSet_eq_caafLPObjSet (I : CBPPInstance) :
    setPartitionLPObjSet I = caafLPObjSet I := by
  ext z; exact ⟨fun ⟨_, h⟩ ↦ setPartition_to_caaf_lp I h, fun ⟨_, h⟩ ↦ caaf_to_setPartition_lp I h⟩
theorem setPartitionLPObjSet_eq_mlafLPObjSet (I : CBPPInstance) :
    setPartitionLPObjSet I = mlafLPObjSet I :=
  (setPartitionLPObjSet_eq_caafLPObjSet I).trans (mlafLPObjSet_eq_caafLPObjSet I).symm
theorem setPartition_lp_lowerBound_eq_af_ml (I : CBPPInstance) :
    sInf (setPartitionLPObjSet I) = sInf (mlafLPObjSet I) :=
  congrArg sInf (setPartitionLPObjSet_eq_mlafLPObjSet I)
theorem setPartition_lp_lowerBound_eq_af_ca (I : CBPPInstance) :
    sInf (setPartitionLPObjSet I) = sInf (caafLPObjSet I) :=
  congrArg sInf (setPartitionLPObjSet_eq_caafLPObjSet I)

/-! ## 4. Section 3.4: Graph Reduction via Normal Patterns (`tex/pseudo.tex:303-307`) -/

/-- Normal pattern packing points `{x = ∑_{u ∈ I'} l_u π_u : 0 ≤ x ≤ L, π_u ∈ {0, 1}}`
(`tex/pseudo.tex:304`). -/
def normalPatternPoints (I : CBPPInstance) : Finset (CAVertex I) :=
  Finset.univ.filter fun v ↦ ∃ S : Finset I.CopyItem, I.binLength S = v.1
theorem normalPatternPoints_def (I : CBPPInstance) : normalPatternPoints I =
    Finset.univ.filter fun v ↦ ∃ S : Finset I.CopyItem, I.binLength S = v.1 := by rfl
@[simp] theorem mem_normalPatternPoints_iff (I : CBPPInstance) (v : CAVertex I) :
    v ∈ normalPatternPoints I ↔ ∃ S : Finset I.CopyItem, I.binLength S = v.1 := by
  simp [normalPatternPoints_def]

theorem mem_normalPatternPoints_iff_indicator (I : CBPPInstance) (v : CAVertex I) :
    v ∈ normalPatternPoints I ↔
      ∃ π : I.CopyItem → Fin 2, (∑ x : I.CopyItem, (π x : ℕ) * I.copyLen x) = v.1 := by
  rw [mem_normalPatternPoints_iff]; refine ⟨fun ⟨S, hS⟩ ↦ ⟨fun x ↦ if x ∈ S then 1 else 0, ?_⟩,
      fun ⟨π, hπ⟩ ↦ ⟨Finset.univ.filter fun x ↦ π x = 1, ?_⟩⟩
  · rw [show (∑ x : I.CopyItem, ((if x ∈ S then (1 : Fin 2) else 0 : Fin 2) : ℕ) *
        I.copyLen x) = ∑ x : I.CopyItem, if x ∈ S then I.copyLen x else 0 from
      Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx],
      Finset.sum_ite_mem Finset.univ S I.copyLen, Finset.univ_inter, ← hS, I.binLength_def]
  · rw [I.binLength_def, ← hπ, Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by
      rcases (by omega : (π x).1 = 0 ∨ (π x).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
theorem zero_mem_normalPatternPoints (I : CBPPInstance) :
    (0 : CAVertex I) ∈ normalPatternPoints I :=
  (mem_normalPatternPoints_iff I 0).2 ⟨∅, by simp [I.binLength_def]⟩

/-- Reduced vertex set of `G_ca` keeping `normalPatternPoints I` and `caSink I`. -/
def normalVertices (I : CBPPInstance) : Finset (CAVertex I) :=
  insert (caSink I) (normalPatternPoints I)
theorem normalVertices_def (I : CBPPInstance) :
    normalVertices I = insert (caSink I) (normalPatternPoints I) := by rfl
theorem subset_normalVertices (I : CBPPInstance) : normalPatternPoints I ⊆ normalVertices I :=
  Finset.subset_insert _ _
@[simp] theorem zero_mem_normalVertices (I : CBPPInstance) : (0 : CAVertex I) ∈ normalVertices I :=
  Finset.mem_insert_of_mem (zero_mem_normalPatternPoints I)
@[simp] theorem caSink_mem_normalVertices (I : CBPPInstance) : caSink I ∈ normalVertices I :=
  Finset.mem_insert_self _ _

/-- Reduced vertex set of `G_ml` keeping vertices whose packing point lies in `normalVertices I`. -/
def normalMLVertices (I : CBPPInstance) : Finset (MLVertex I) :=
  Finset.univ.filter fun v ↦ v.toCA ∈ normalVertices I
@[simp] theorem mem_normalMLVertices_iff (I : CBPPInstance) (v : MLVertex I) :
    v ∈ normalMLVertices I ↔ v.toCA ∈ normalVertices I := by simp [normalMLVertices]

/-- Predicate asserting that an `AF_ca` flow is supported strictly on `normalVertices I`. -/
def IsNormalCASupported (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) : Prop :=
  ∀ i j (e : CAArc I i j), x e ≠ 0 → i ∈ normalVertices I ∧ j ∈ normalVertices I
theorem isNormalCASupported_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) :
    IsNormalCASupported I x ↔
      ∀ i j (e : CAArc I i j), x e ≠ 0 → i ∈ normalVertices I ∧ j ∈ normalVertices I := Iff.rfl

/-- Predicate asserting that an `AF_ml` flow is supported strictly on `normalMLVertices I`. -/
def IsNormalMLSupported (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) : Prop :=
  ∀ v w (e : MLArc I v w), x e ≠ 0 → v ∈ normalMLVertices I ∧ w ∈ normalMLVertices I
theorem isNormalMLSupported_def (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) :
    IsNormalMLSupported I x ↔
      ∀ v w (e : MLArc I v w), x e ≠ 0 → v ∈ normalMLVertices I ∧ w ∈ normalMLVertices I := Iff.rfl

theorem mlToCA_isNormalCASupported (I : CBPPInstance) {x : TauCeti.Assignment (MLArc I) ℝ}
    (h : IsNormalMLSupported I x) : IsNormalCASupported I (mlToCA I x) := fun i j e' he' ↦ by
  rw [mlToCA_apply] at he'; by_contra hnot; apply he'
  refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
  split_ifs with hsig
  · exact if hxe : x e = 0 then hxe else
      let hvw := (isNormalMLSupported_def I x).1 h v w e hxe
      absurd ⟨by simpa [show i = v.toCA by rw [← mlArcToSigma_fst I e, hsig]] using hvw.1,
        by simpa [show j = w.toCA by rw [← mlArcToSigma_snd_fst I e, hsig]] using hvw.2⟩ hnot
  · rfl
theorem normal_ca_to_normal_ml (I : CBPPInstance) {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFLPRelaxFeasible I x z) (hnorm : IsNormalCASupported I x) :
    ∃ x' : TauCeti.Assignment (MLArc I) ℝ, IsMLAFLPRelaxFeasible I x' z ∧
      IsNormalMLSupported I x' ∧ (IsCAIntegral I x z → IsMLIntegral I x' z) := by
  obtain ⟨x', hlp', _, hint', hsupp⟩ := ca_to_ml_core I h
  exact ⟨x', hlp', fun v w e he ↦ let hvw := hsupp (normalVertices I) hnorm v w e he;
    ⟨(mem_normalMLVertices_iff I v).2 hvw.1, (mem_normalMLVertices_iff I w).2 hvw.2⟩, hint'⟩

private lemma map_len_itemType_eq_copyLen (I : CBPPInstance) (P : List I.CopyItem) :
    (P.map I.itemType).map I.len = P.map I.copyLen := by
  rw [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp [I.itemType_def]
private theorem caWalkOfTypeList_arrows_normal (I : CBPPInstance) :
    ∀ (s : CAVertex I) (P : List I.CopyItem) (S_pre : Finset I.CopyItem) (t : CAVertex I)
      (ht : t.1 = s.1 + ((P.map I.itemType).map I.len).sum),
      P.Nodup → Disjoint S_pre P.toFinset → s.1 = I.binLength S_pre →
      ∀ a ∈ (caWalkOfTypeList I s (P.map I.itemType) t ht).arrows,
        a.1 ∈ normalPatternPoints I ∧ a.2.1 ∈ normalPatternPoints I
  | s, [], _, t, ht, _, _, _, a, ha => by
    have hst : s = t := Fin.ext (by simpa using ht.symm); subst hst; simp [caWalkOfTypeList] at ha
  | s, x :: rest, S_pre, t, ht, hnd, hdisj, hs_eq, a, ha => by
    rw [List.nodup_cons] at hnd
    have hdisj' : Disjoint (insert x S_pre) rest.toFinset := Finset.disjoint_insert_left.2
      ⟨by simpa using hnd.1, Finset.disjoint_of_subset_right (fun y hy ↦ by simp_all) hdisj⟩
    have hs' : I.binLength (insert x S_pre) = s.1 + I.len (I.itemType x) := by
      rw [I.binLength_def, Finset.sum_insert (Finset.disjoint_left.1 hdisj.symm (by simp)),
        ← I.binLength_def, hs_eq, I.itemType_def, I.copyLen_def]; omega
    obtain ⟨hs, ht', harrows⟩ := caWalkOfTypeList_cons_arrows I s (I.itemType x)
      (rest.map I.itemType) t ht
    let s' : CAVertex I := ⟨s.1 + I.len (I.itemType x), Nat.lt_succ_of_le hs⟩
    simp only [List.map_cons] at ha; rw [harrows] at ha
    rcases List.mem_cons.1 ha with rfl | ha''
    · exact ⟨(mem_normalPatternPoints_iff I s).2 ⟨S_pre, hs_eq.symm⟩,
        (mem_normalPatternPoints_iff I s').2 ⟨insert x S_pre, hs'⟩⟩
    · exact caWalkOfTypeList_arrows_normal I s' rest (insert x S_pre) t ht' hnd.2 hdisj'
        (by simpa [s'] using hs'.symm) a ha''
private theorem caWalkOfPattern_normal (I : CBPPInstance) (P : List I.CopyItem) (hne : P ≠ [])
    (hlen : (P.map I.copyLen).sum ≤ I.L) (hnd : P.Nodup) :
    ∀ a ∈ (caWalkOfTypePattern I (P.map I.itemType) (by simp [hne])
        (by rw [map_len_itemType_eq_copyLen]; exact hlen)).arrows,
      a.1 ∈ normalVertices I ∧ a.2.1 ∈ normalVertices I := by
  have hlen_map : ((P.map I.itemType).map I.len).sum = (P.map I.copyLen).sum :=
    congrArg List.sum (map_len_itemType_eq_copyLen I P)
  dsimp only [caWalkOfTypePattern]; split_ifs with hL
  · intro a ha; have hnp := caWalkOfTypeList_arrows_normal I 0 P ∅ (caSink I)
      (by simpa [hlen_map] using hL.symm) hnd (Finset.disjoint_empty_left _)
      (by simp [I.binLength_def]) a ha
    exact ⟨subset_normalVertices I hnp.1, subset_normalVertices I hnp.2⟩
  · intro a ha; rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have hnp := caWalkOfTypeList_arrows_normal I 0 P ∅ ⟨((P.map I.itemType).map I.len).sum,
        lt_of_le_of_lt (by rw [hlen_map]; exact hlen) (Nat.lt_succ_self I.L)⟩ (by simp) hnd
        (Finset.disjoint_empty_left _) (by simp [I.binLength_def]) a ha
      exact ⟨subset_normalVertices I hnp.1, subset_normalVertices I hnp.2⟩
    · exact ⟨subset_normalVertices I ((mem_normalPatternPoints_iff I _).2 ⟨P.toFinset, by
        dsimp; rw [hlen_map, I.binLength_def, List.sum_toFinset I.copyLen hnd]⟩),
        caSink_mem_normalVertices I⟩
private theorem patternSolution_type_count (I : CBPPInstance) (pat : CBPPPatternSolution I)
    (u : Fin I.m) : (pat.patterns.map fun P ↦ (P.map I.itemType).count u).sum = I.demand u := by
  have hcnt_flat : (pat.patterns.flatten.map I.itemType).count u = I.demand u := by
    have hperm : pat.patterns.flatten.Perm (Finset.univ : Finset I.CopyItem).toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_iff_count_le_one.2 fun c ↦ by rw [pat.covers_once c])
        Finset.univ.nodup_toList).2 fun c ↦ by
        simp [List.count_pos_iff.1 (by rw [pat.covers_once c]; omega)]
    rw [(hperm.map I.itemType).count_eq, List.count_eq_length_filter, List.filter_map,
      List.length_map, ← List.toFinset_card_of_nodup (Finset.univ.nodup_toList.filter _),
      show ((Finset.univ : Finset I.CopyItem).toList.filter ((fun y ↦ y == u) ∘
        I.itemType)).toFinset = (Finset.univ : Finset I.CopyItem).filter fun c ↦ c.1 = u by
          ext c; simp [I.itemType_def],
      ← Finset.card_bij (fun k _ ↦ (⟨u, k⟩ : I.CopyItem)) (fun _ _ ↦ by simp)
        (fun _ _ _ _ h ↦ by simpa using (Sigma.ext_iff.1 h).2) fun ⟨v, k⟩ hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; subst hx
          exact ⟨k, Finset.mem_univ k, rfl⟩, Finset.card_univ, Fintype.card_fin]
  have hc : ∀ L : List (List (Fin I.m)), L.flatten.count u = (L.map fun l ↦ l.count u).sum := by
    intro L; induction L <;> simp [*, List.flatten_cons, List.count_append]
  rw [← hcnt_flat, List.map_flatten, hc, List.map_map]; rfl

/-- Section 3.4 (`tex/pseudo.tex:303-307`): every `CBPPPatternSolution I` yields an integer
feasible `AF_ca` solution supported strictly on `normalVertices I`. -/
theorem cbppPattern_to_normal_caaf (I : CBPPInstance) (pat : CBPPPatternSolution I) :
    ∃ x : TauCeti.Assignment (CAArc I) ℝ,
      IsCAAFFeasible I x (pat.patterns.length : ℝ) ∧ IsNormalCASupported I x := by
  classical
  have hvalid : ∀ P ∈ pat.patterns,
      P.Nodup ∧ (P.map I.copyLen).sum ≤ I.L ∧ I.IsColorAlternating P :=
    fun P hP ↦ (I.isPackingPattern_def P).1 (pat.valid P hP)
  let walkP : {P // P ∈ pat.patterns} → TauCeti.ArrowWalk (CAArc I) 0 (caSink I) := fun P ↦
    caWalkOfTypePattern I (P.1.map I.itemType) (by simp [pat.nonempty_patterns P.1 P.2])
      (by rw [map_len_itemType_eq_copyLen]; exact (hvalid P.1 P.2).2.1)
  let walks : List (TauCeti.ArrowWalk (CAArc I) 0 (caSink I)) := pat.patterns.attach.map walkP
  let x : TauCeti.Assignment (CAArc I) ℝ := (walks.map fun p ↦ TauCeti.walkAssignment p 1).sum
  refine ⟨x, (isCAAFFeasible_def I x _).2 ⟨(isCAAFLPRelaxFeasible_def I x _).2 ⟨?_, fun u ↦ ?_⟩,
    (isCAIntegral_def I x _).2 ⟨⟨pat.patterns.length, rfl⟩, list_sum_walkAssignment_int walks⟩⟩,
    fun i j e he ↦ ?_⟩
  · rw [← show walks.length = pat.patterns.length by simp [walks]]
    refine isCAAFCore_list_sum walks fun p hp ↦ ?_
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 hp; refine caWalkOfTypePattern_colorAlt I _ _ _ ?_
    have halt : (P.1.map I.copyColor).IsChain (· ≠ ·) := by
      rw [List.isChain_map]; exact (I.isColorAlternating_def _).1 (hvalid P.1 P.2).2.2
    rw [show P.1.map I.copyColor = (P.1.map I.itemType).map I.color from by
        rw [List.map_map]; exact List.map_congr_left fun c _ ↦ by simp [I.itemType_def],
      List.isChain_map] at halt; exact halt
  · dsimp only [x, walks, walkP]; rw [caDemandSum_list_sum, List.map_map, List.map_map]
    simp only [Function.comp_def]; simp_rw [caDemandSum_walkAssignment_mul,
      caWalkOfTypePattern_types, mul_one]
    rw [map_attach_val pat.patterns (fun P ↦ (((P.map I.itemType).count u : ℕ) : ℝ)),
      ← sum_map_cast, patternSolution_type_count]
  · by_contra hnot; apply he; dsimp only [x]; rw [list_sum_assign_apply, List.map_map]
    refine List.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr; obtain ⟨P, _, rfl⟩ := List.mem_map.1 hp
    exact TauCeti.walkAssignment_eq_zero_of_notMem _ _ fun hmem ↦ hnot
      (caWalkOfPattern_normal I P.1 (pat.nonempty_patterns P.1 P.2)
        (hvalid P.1 P.2).2.1 (hvalid P.1 P.2).1 ⟨i, j, e⟩ hmem)

theorem normal_caaf_models_cbpp (I : CBPPInstance) (k : ℕ) :
    (∃ sol : CBPPPartitionSolution I, sol.numBins = k) ↔
      ∃ x : TauCeti.Assignment (CAArc I) ℝ,
        IsCAAFFeasible I x (k : ℝ) ∧ IsNormalCASupported I x := by
  refine ⟨fun ⟨sol, h⟩ ↦ ?_, fun ⟨x, hx, _⟩ ↦ (af_ca_models_cbpp I k).2 ⟨x, hx⟩⟩
  subst h; obtain ⟨pat, hlen⟩ := CBPPInstance.CBPPPartitionSolution.exists_patternSolution sol
  obtain ⟨x, hx, hnorm⟩ := cbppPattern_to_normal_caaf I pat; exact ⟨x, hlen ▸ hx, hnorm⟩
theorem normal_mlaf_models_cbpp (I : CBPPInstance) (k : ℕ) :
    (∃ sol : CBPPPartitionSolution I, sol.numBins = k) ↔
      ∃ x : TauCeti.Assignment (MLArc I) ℝ,
        IsMLAFFEasible I x (k : ℝ) ∧ IsNormalMLSupported I x := by
  rw [normal_caaf_models_cbpp]; exact
    ⟨fun ⟨x, hx, hnorm⟩ ↦ let hfe := (isCAAFFeasible_def I x (k : ℝ)).1 hx;
      let ⟨x', hlp', hnorm', hint'⟩ := normal_ca_to_normal_ml I hfe.1 hnorm
      ⟨x', (isMLAFFEasible_def I x' _).2 ⟨hlp', hint' hfe.2⟩, hnorm'⟩,
     fun ⟨x, hx, hnorm⟩ ↦ ⟨mlToCA I x, mlToCA_isCAAFFeasible I hx,
      mlToCA_isNormalCASupported I hnorm⟩⟩
theorem normal_reduction_preserves_cbpp_opt (I : CBPPInstance) :
    ({k : ℕ | ∃ x, IsCAAFFeasible I x (k : ℝ) ∧ IsNormalCASupported I x} =
        {k : ℕ | ∃ x, IsCAAFFeasible I x (k : ℝ)}) ∧
    ({k : ℕ | ∃ x, IsMLAFFEasible I x (k : ℝ) ∧ IsNormalMLSupported I x} =
        {k : ℕ | ∃ x, IsMLAFFEasible I x (k : ℝ)}) ∧
    sInf {k : ℕ | ∃ x, IsCAAFFeasible I x (k : ℝ) ∧ IsNormalCASupported I x} =
      sInf {k : ℕ | ∃ x, IsCAAFFeasible I x (k : ℝ)} ∧
    sInf {k : ℕ | ∃ x, IsMLAFFEasible I x (k : ℝ) ∧ IsNormalMLSupported I x} =
      sInf {k : ℕ | ∃ x, IsMLAFFEasible I x (k : ℝ)} := by
  have h1 : {k : ℕ | ∃ x, IsCAAFFeasible I x (k : ℝ) ∧ IsNormalCASupported I x} =
      {k : ℕ | ∃ x, IsCAAFFeasible I x (k : ℝ)} := by
    ext k; simp only [Set.mem_ofPred_eq, ← normal_caaf_models_cbpp, af_ca_models_cbpp]
  have h2 : {k : ℕ | ∃ x, IsMLAFFEasible I x (k : ℝ) ∧ IsNormalMLSupported I x} =
      {k : ℕ | ∃ x, IsMLAFFEasible I x (k : ℝ)} := by
    ext k; simp only [Set.mem_ofPred_eq, ← normal_mlaf_models_cbpp, af_ml_models_cbpp]
  exact ⟨h1, h2, congrArg sInf h1, congrArg sInf h2⟩

/-! ## 5. Section 5.1: AI/ANI BPP-to-CBPP 2-Coloring Adaptation (`tex/experiments.tex:11`) -/

/-- Uncolored Bin Packing Problem (BPP) instance. -/
@[ext] structure BPPInstance where
  /-- Bin capacity `L`. -/ L : ℕ
  /-- Positivity of bin capacity. -/ L_pos : 0 < L
  /-- Number of distinct item types `m`. -/ m : ℕ
  /-- Item lengths `l_u`. -/ len : Fin m → ℕ
  /-- Positivity of item lengths. -/ len_pos : ∀ u, 0 < len u
  /-- Item demands `d_u`. -/ demand : Fin m → ℕ
  /-- Positivity of item demands. -/ demand_pos : ∀ u, 0 < demand u

namespace BPPInstance
/-- Expanded copy set for an uncolored BPP instance. -/
abbrev CopyItem (B : BPPInstance) : Type := Σ u : Fin B.m, Fin (B.demand u)
/-- Length of a copy item in a BPP instance. -/
def copyLen {B : BPPInstance} (x : B.CopyItem) : ℕ := B.len x.1
@[simp] theorem copyLen_def (B : BPPInstance) (x : B.CopyItem) :
    B.copyLen x = B.len x.1 := by rfl
theorem copyLen_pos {B : BPPInstance} (x : B.CopyItem) : 0 < B.copyLen x := by
  rw [copyLen_def]; exact B.len_pos x.1
/-- Total length of items in a finite bin subset of a BPP instance. -/
def binLength (B : BPPInstance) (P : Finset B.CopyItem) : ℕ := ∑ x ∈ P, B.copyLen x
theorem binLength_def (B : BPPInstance) (P : Finset B.CopyItem) :
    B.binLength P = ∑ x ∈ P, B.copyLen x := by rfl
end BPPInstance

/-- A feasible partition solution of an uncolored BPP instance. -/
@[ext] structure BPPPartitionSolution (B : BPPInstance) where
  /-- Partition of all copy items into nonempty bins. -/
  partition : Finpartition (Finset.univ : Finset B.CopyItem)
  /-- Every bin has total length at most `L`. -/
  length_le : ∀ P ∈ partition.parts, B.binLength P ≤ B.L

/-- Number of bins used by a BPP partition solution. -/
def BPPPartitionSolution.numBins {B : BPPInstance} (sol : BPPPartitionSolution B) : ℕ :=
  sol.partition.parts.card
theorem BPPPartitionSolution.numBins_def {B : BPPInstance} (sol : BPPPartitionSolution B) :
    sol.numBins = sol.partition.parts.card := by rfl

/-- Underlying uncolored BPP instance obtained by forgetting item colors. -/
def CBPPInstance.toBPPInstance (I : CBPPInstance) : BPPInstance where
  L := I.L; L_pos := I.L_pos; m := I.m; len := I.len; len_pos := I.len_pos
  demand := I.demand; demand_pos := I.demand_pos

/-- Underlying BPP partition solution obtained by forgetting colors. -/
def CBPPPartitionSolution.toBPPSolution {I : CBPPInstance} (sol : CBPPPartitionSolution I) :
    BPPPartitionSolution I.toBPPInstance where
  partition := sol.partition
  length_le P hP := by
    let P' : Finset I.CopyItem := P
    have hsol : I.binLength P' ≤ I.L := sol.length_le P' hP
    rw [CBPPInstance.binLength_def] at hsol
    rw [BPPInstance.binLength_def]
    simp only [CBPPInstance.copyLen_def] at hsol
    simp only [BPPInstance.copyLen_def, CBPPInstance.toBPPInstance]
    exact hsol
@[simp] theorem CBPPPartitionSolution.toBPPSolution_numBins {I : CBPPInstance}
    (sol : CBPPPartitionSolution I) : sol.toBPPSolution.numBins = sol.numBins := by
  rw [BPPPartitionSolution.numBins_def, CBPPPartitionSolution.numBins_def]; rfl

/-- Optimality predicate for a BPP partition solution. -/
def IsOptimalBPPSolution (B : BPPInstance) (sol : BPPPartitionSolution B) : Prop :=
  ∀ sol' : BPPPartitionSolution B, sol.numBins ≤ sol'.numBins
theorem isOptimalBPPSolution_def (B : BPPInstance) (sol : BPPPartitionSolution B) :
    IsOptimalBPPSolution B sol ↔ ∀ sol' : BPPPartitionSolution B, sol.numBins ≤ sol'.numBins :=
  Iff.rfl

/-- Optimality predicate for a CBPP partition solution. -/
def IsOptimalCBPPSolution (I : CBPPInstance) (sol : CBPPPartitionSolution I) : Prop :=
  ∀ sol' : CBPPPartitionSolution I, sol.numBins ≤ sol'.numBins
theorem isOptimalCBPPSolution_def (I : CBPPInstance) (sol : CBPPPartitionSolution I) :
    IsOptimalCBPPSolution I sol ↔ ∀ sol' : CBPPPartitionSolution I, sol.numBins ≤ sol'.numBins :=
  Iff.rfl

/-- Items of bin `P` sorted in non-increasing order of length (`tex/experiments.tex:11`). -/
noncomputable def aiAniSortedBin (B : BPPInstance) (P : Finset B.CopyItem) : List B.CopyItem :=
  P.toList.mergeSort (fun x y ↦ decide (B.copyLen y ≤ B.copyLen x))
theorem aiAniSortedBin_perm (B : BPPInstance) (P : Finset B.CopyItem) :
    (aiAniSortedBin B P).Perm P.toList := by rw [aiAniSortedBin]; exact List.mergeSort_perm _ _
theorem aiAniSortedBin_pairwise (B : BPPInstance) (P : Finset B.CopyItem) :
    (aiAniSortedBin B P).Pairwise fun x y ↦ B.copyLen y ≤ B.copyLen x := by
  have : IsTrans B.CopyItem (fun x y ↦ B.copyLen y ≤ B.copyLen x) := ⟨fun _ _ _ a b ↦ le_trans b a⟩
  have : Std.Total (fun x y ↦ B.copyLen y ≤ B.copyLen x) := ⟨fun x y ↦ le_total _ _⟩
  simpa [aiAniSortedBin] using List.pairwise_mergeSort'
    (r := fun x y : B.CopyItem ↦ B.copyLen y ≤ B.copyLen x) P.toList

private noncomputable def aiAniPartOf (B : BPPInstance) (sol : BPPPartitionSolution B)
    (x : B.CopyItem) : Finset B.CopyItem :=
  (sol.partition.exists_mem (Finset.mem_univ x)).choose
private theorem aiAniPartOf_eq (B : BPPInstance) (sol : BPPPartitionSolution B)
    {P : Finset B.CopyItem} (hP : P ∈ sol.partition.parts) {x : B.CopyItem} (hx : x ∈ P) :
    aiAniPartOf B sol x = P :=
  sol.partition.eq_of_mem_parts (sol.partition.exists_mem (Finset.mem_univ x)).choose_spec.1 hP
    (sol.partition.exists_mem (Finset.mem_univ x)).choose_spec.2 hx

/-- The AI/ANI 2-coloring of `B.CopyItem` induced by `sol` (`tex/experiments.tex:11`). -/
noncomputable def aiAniColoring (B : BPPInstance) (sol : BPPPartitionSolution B)
    (x : B.CopyItem) : Fin 2 :=
  let P := aiAniPartOf B sol x
  if (aiAniSortedBin B P).idxOf x < (P.card + 1) / 2 then 0 else 1

private noncomputable def aiAniPairs (B : BPPInstance) (sol : BPPPartitionSolution B) :
    Finset (ℕ × Fin 2) :=
  Finset.univ.image fun x : B.CopyItem ↦ (B.copyLen x, aiAniColoring B sol x)
private noncomputable def aiAniTypeEquiv (B : BPPInstance) (sol : BPPPartitionSolution B) :
    Fin (aiAniPairs B sol).card ≃ aiAniPairs B sol := (Finset.equivFin (aiAniPairs B sol)).symm
private noncomputable def aiAniFiber (B : BPPInstance) (sol : BPPPartitionSolution B)
    (u : Fin (aiAniPairs B sol).card) : Finset B.CopyItem :=
  Finset.univ.filter fun x : B.CopyItem ↦
    (B.copyLen x, aiAniColoring B sol x) = (aiAniTypeEquiv B sol u).1

/-- Adapted 2-colored CBPP instance constructed from `B` and `sol` (`tex/experiments.tex:11`). -/
noncomputable def aiAniCBPPInstance (B : BPPInstance) (sol : BPPPartitionSolution B) :
    CBPPInstance where
  L := B.L; L_pos := B.L_pos; Q := 2; Q_ge_two := le_refl 2; m := (aiAniPairs B sol).card
  len u := (aiAniTypeEquiv B sol u).1.1
  len_pos u := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 (aiAniTypeEquiv B sol u).2
    rw [congrArg Prod.fst hx.symm]; exact B.copyLen_pos x
  demand u := (aiAniFiber B sol u).card
  demand_pos u := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 (aiAniTypeEquiv B sol u).2
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩⟩
  color u := (aiAniTypeEquiv B sol u).1.2
  unique_len_color u v huv := (aiAniTypeEquiv B sol).injective
    (Subtype.ext (Prod.ext (congrArg Prod.fst huv) (congrArg Prod.snd huv)))

@[simp] theorem aiAniCBPPInstance_L (B : BPPInstance) (sol : BPPPartitionSolution B) :
    (aiAniCBPPInstance B sol).L = B.L := by rfl
@[simp] theorem aiAniCBPPInstance_Q (B : BPPInstance) (sol : BPPPartitionSolution B) :
    (aiAniCBPPInstance B sol).Q = 2 := by rfl

private noncomputable def aiAniFiberEquiv (B : BPPInstance) (sol : BPPPartitionSolution B)
    (u : Fin (aiAniPairs B sol).card) :
    aiAniFiber B sol u ≃ Fin ((aiAniCBPPInstance B sol).demand u) :=
  (aiAniFiber B sol u).equivFin

/-- Canonical length- and color-preserving bijection from `B.CopyItem` to
`(aiAniCBPPInstance B sol).CopyItem`. -/
noncomputable def aiAniCopyEquiv (B : BPPInstance) (sol : BPPPartitionSolution B) :
    B.CopyItem ≃ (aiAniCBPPInstance B sol).CopyItem := by
  classical
  let eType := aiAniTypeEquiv B sol; let eFib := aiAniFiberEquiv B sol
  refine
    { toFun := fun x ↦ let u := eType.symm ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        ⟨u, eFib u ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, by simp [u, eType]⟩⟩⟩
      invFun := fun y ↦ ((eFib y.1).symm y.2).1
      left_inv := fun x ↦ by simp only []; exact congrArg Subtype.val ((eFib _).symm_apply_apply _)
      right_inv := fun ⟨u, k⟩ ↦ by
        let u' : Fin (aiAniPairs B sol).card := u
        let y := ((eFib u').symm k).1
        have hu' : eType.symm ⟨(B.copyLen y, aiAniColoring B sol y),
            Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩ = u' :=
          eType.symm_apply_eq.2 (Subtype.ext (Finset.mem_filter.1 ((eFib u').symm k).2).2)
        refine Sigma.ext hu' ?_
        have hgen : ∀ (v : Fin (aiAniPairs B sol).card) (hv : y ∈ aiAniFiber B sol v),
            v = u' → HEq (eFib v ⟨y, hv⟩) k := by
          rintro v hv rfl; exact heq_of_eq (by
            rw [show (⟨y, hv⟩ : aiAniFiber B sol v) = (eFib v).symm k from Subtype.ext rfl]
            exact (eFib v).apply_symm_apply k)
        exact hgen _ _ hu' }

theorem aiAniCopyEquiv_len (B : BPPInstance) (sol : BPPPartitionSolution B)
    (x : B.CopyItem) :
    (aiAniCBPPInstance B sol).copyLen (aiAniCopyEquiv B sol x) = B.copyLen x := by
  classical
  rw [CBPPInstance.copyLen_def]
  change (aiAniTypeEquiv B sol (aiAniTypeEquiv B sol |>.symm _)).1.1 = B.copyLen x; simp
theorem aiAniCopyEquiv_color_val (B : BPPInstance) (sol : BPPPartitionSolution B)
    (x : B.CopyItem) :
    ((aiAniCBPPInstance B sol).copyColor (aiAniCopyEquiv B sol x)).1 =
      (aiAniColoring B sol x).1 := by
  classical
  rw [CBPPInstance.copyColor_def]
  change ((aiAniTypeEquiv B sol (aiAniTypeEquiv B sol |>.symm _)).1.2).1 =
    (aiAniColoring B sol x).1; simp

private theorem aiAni_part_color_card_le (B : BPPInstance) (sol : BPPPartitionSolution B)
    {P : Finset B.CopyItem} (hP : P ∈ sol.partition.parts) (q : ℕ) :
    (P.filter fun x ↦ (aiAniColoring B sol x).1 = q).card ≤ (P.card + 1) / 2 := by
  let L := aiAniSortedBin B P
  have hL_len : L.length = P.card := Finset.length_toList P ▸ (aiAniSortedBin_perm B P).length_eq
  have hL_mem : ∀ x ∈ P, x ∈ L := fun x hx ↦
    (aiAniSortedBin_perm B P).mem_iff.2 (Finset.mem_toList.2 hx)
  have hcol : ∀ x ∈ P, aiAniColoring B sol x = if L.idxOf x < (P.card + 1) / 2 then 0 else 1 :=
    fun x hx ↦ by dsimp only [aiAniColoring]; rw [aiAniPartOf_eq B sol hP hx]
  have hinj : Set.InjOn L.idxOf (P : Set B.CopyItem) := fun x hx y hy hxy ↦ by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hL_mem x hx)),
      ← List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hL_mem y hy))]; simp [hxy]
  rcases eq_or_ne q 0 with rfl | hq0
  · refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range ((P.card + 1) / 2))
      L.idxOf (fun x hx ↦ ?_) (hinj.mono (Finset.filter_subset _ _))) (by simp)
    simp only [Finset.mem_coe, Finset.mem_filter] at hx; rw [hcol x hx.1] at hx
    split_ifs at hx with hlt <;> [exact Finset.mem_range.2 hlt; simp at hx]
  · rcases eq_or_ne q 1 with rfl | hq1
    · have hge : ∀ z ∈ P, (aiAniColoring B sol z).1 = 1 → (P.card + 1) / 2 ≤ L.idxOf z := by
        intro z hz h1; rw [hcol z hz] at h1; split_ifs at h1 with hlt <;> [simp at h1; omega]
      have hle : (P.filter fun x ↦ (aiAniColoring B sol x).1 = 1).card ≤
          (Finset.range (P.card - (P.card + 1) / 2)).card :=
        Finset.card_le_card_of_injOn (fun x ↦ L.idxOf x - (P.card + 1) / 2)
          (fun x hx ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at hx; exact
            Finset.mem_range.2 (Nat.sub_lt_sub_right (hge x hx.1 hx.2)
              (hL_len ▸ List.idxOf_lt_length_iff.2 (hL_mem x hx.1))))
          (fun x hx y hy hxy ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
            have := hge x hx.1 hx.2; have := hge y hy.1 hy.2
            exact hinj hx.1 hy.1 (by dsimp at *; omega))
      rw [Finset.card_range] at hle; omega
    · rw [show P.filter (fun x ↦ (aiAniColoring B sol x).1 = q) = ∅ by
        rw [Finset.filter_eq_empty_iff]; intro x _; have := (aiAniColoring B sol x).2; omega]; simp

/-- By Theorem `theo:definition` (`CBPPInstance.colorAlternating_iff_tfae`), every bin `P` in
`sol` admits a color-alternating permutation in `aiAniCBPPInstance B sol`. -/
theorem aiAni_bin_admitsColorAlternatingPerm (B : BPPInstance) (sol : BPPPartitionSolution B)
    {P : Finset B.CopyItem} (hP : P ∈ sol.partition.parts) :
    (aiAniCBPPInstance B sol).AdmitsColorAlternatingPerm
      (P.map (aiAniCopyEquiv B sol).toEmbedding) := by
  let I := aiAniCBPPInstance B sol; let P' := P.map (aiAniCopyEquiv B sol).toEmbedding
  refine ((I.colorAlternating_iff_tfae P').out 2 1).1 ?_
  change (I.colorPart P' (I.criticalColor P')).card ≤ (P'.card + 1) / 2; rw [Finset.card_map]
  refine le_trans (Finset.card_le_card_of_injOn (aiAniCopyEquiv B sol).symm (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ (aiAniCopyEquiv B sol).symm.injective h))
    (aiAni_part_color_card_le B sol hP (I.criticalColor P').1)
  rw [Finset.mem_coe, CBPPInstance.mem_colorPart_iff] at hy
  obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.1 hy.1; simp only [Equiv.coe_toEmbedding,
    Equiv.symm_apply_apply, Finset.mem_coe, Finset.mem_filter]
  exact ⟨hxP, by rw [← aiAniCopyEquiv_color_val]; exact congrArg Fin.val hy.2⟩

private noncomputable def mapFinpartition {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (part : Finpartition (Finset.univ : Finset α)) : Finpartition (Finset.univ : Finset β) :=
  let parts : Finset (Finset β) := part.parts.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
    (fun y _ ↦ by
      obtain ⟨P, hP, hxP⟩ := part.exists_mem (Finset.mem_univ (e.symm y))
      refine ⟨P.map e.toEmbedding, ⟨Finset.mem_map.2 ⟨P, hP, rfl⟩,
        Finset.mem_map.2 ⟨e.symm y, hxP, e.apply_symm_apply y⟩⟩, fun Q ⟨hQ, hyQ⟩ ↦ ?_⟩
      obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_map.1 hQ; obtain ⟨x₀, hx₀, hx₀y⟩ := Finset.mem_map.1 hyQ
      rw [part.eq_of_mem_parts hP₀ hP ((e.symm_apply_eq.2 hx₀y.symm) ▸ hx₀) hxP]
      exact Finset.mapEmbedding_apply)
    (fun h0 ↦ by
      obtain ⟨P, hP, hP0⟩ := Finset.mem_map.1 h0
      exact (part.nonempty_of_mem_parts hP).ne_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        have : e x ∈ (∅ : Finset β) := hP0 ▸ Finset.mem_map_of_mem e.toEmbedding hx; simp at this))
private theorem mem_mapFinpartition_parts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (part : Finpartition (Finset.univ : Finset α))
    (Q : Finset β) : Q ∈ (mapFinpartition e part).parts ↔
      ∃ P ∈ part.parts, P.map e.toEmbedding = Q := by simp [mapFinpartition]
private theorem card_mapFinpartition_parts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (part : Finpartition (Finset.univ : Finset α)) :
    (mapFinpartition e part).parts.card = part.parts.card := by simp [mapFinpartition]

/-- Lifting a BPP solution `sol` to a feasible CBPP solution of `aiAniCBPPInstance B sol` with
the exact same number of bins (`tex/experiments.tex:11`). -/
noncomputable def aiAni_cbppSolution (B : BPPInstance) (sol : BPPPartitionSolution B) :
    CBPPPartitionSolution (aiAniCBPPInstance B sol) where
  partition := mapFinpartition (aiAniCopyEquiv B sol) sol.partition
  length_le P' hP' := by
    obtain ⟨P, hP, rfl⟩ := (mem_mapFinpartition_parts _ _ P').1 hP'
    rw [show (aiAniCBPPInstance B sol).binLength (P.map (aiAniCopyEquiv B sol).toEmbedding) =
        B.binLength P by
      rw [CBPPInstance.binLength_def, BPPInstance.binLength_def, Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ ↦ aiAniCopyEquiv_len B sol x, aiAniCBPPInstance_L]
    exact sol.length_le P hP
  alternating P' hP' := let ⟨_, hP, heq⟩ := (mem_mapFinpartition_parts _ _ P').1 hP'
    heq ▸ aiAni_bin_admitsColorAlternatingPerm B sol hP
theorem aiAni_cbppSolution_numBins (B : BPPInstance) (sol : BPPPartitionSolution B) :
    (aiAni_cbppSolution B sol).numBins = sol.numBins :=
  (CBPPPartitionSolution.numBins_def _).trans ((card_mapFinpartition_parts _ _).trans
    (BPPPartitionSolution.numBins_def sol).symm)

/-- Every feasible CBPP solution of `aiAniCBPPInstance B sol` projects back to a feasible BPP
solution of `B` with the exact same number of bins. -/
noncomputable def aiAni_cbppSolution_to_bppSolution (B : BPPInstance)
    (sol : BPPPartitionSolution B) (csol : CBPPPartitionSolution (aiAniCBPPInstance B sol)) :
    BPPPartitionSolution B where
  partition := mapFinpartition (aiAniCopyEquiv B sol).symm csol.partition
  length_le P hP := by
    obtain ⟨P', hP', rfl⟩ := (mem_mapFinpartition_parts _ _ P).1 hP
    rw [show B.binLength (P'.map (aiAniCopyEquiv B sol).symm.toEmbedding) =
        (aiAniCBPPInstance B sol).binLength P' by
      rw [BPPInstance.binLength_def, CBPPInstance.binLength_def, Finset.sum_map]
      exact Finset.sum_congr rfl fun y _ ↦ by
        simpa using (aiAniCopyEquiv_len B sol ((aiAniCopyEquiv B sol).symm y)).symm,
      ← aiAniCBPPInstance_L B sol]; exact csol.length_le P' hP'
theorem aiAni_cbppSolution_to_bppSolution_numBins (B : BPPInstance)
    (sol : BPPPartitionSolution B) (csol : CBPPPartitionSolution (aiAniCBPPInstance B sol)) :
    (aiAni_cbppSolution_to_bppSolution B sol csol).numBins = csol.numBins :=
  (BPPPartitionSolution.numBins_def _).trans ((card_mapFinpartition_parts _ _).trans
    (CBPPPartitionSolution.numBins_def csol).symm)

/-- Section 5.1 (`tex/experiments.tex:11`): if `sol` is an optimal BPP solution of `B`, then
`aiAniCBPPInstance B sol` preserves feasibility of `sol` and has the exact same optimal value. -/
theorem aiAni_preserves_optimality (B : BPPInstance) {sol : BPPPartitionSolution B}
    (hopt : IsOptimalBPPSolution B sol) :
    IsOptimalCBPPSolution (aiAniCBPPInstance B sol) (aiAni_cbppSolution B sol) ∧
      (aiAni_cbppSolution B sol).numBins = sol.numBins ∧
      sInf {k : ℕ | ∃ c : CBPPPartitionSolution (aiAniCBPPInstance B sol), c.numBins = k} =
        sInf {k : ℕ | ∃ b : BPPPartitionSolution B, b.numBins = k} := by
  have hcbpp_opt : IsOptimalCBPPSolution (aiAniCBPPInstance B sol) (aiAni_cbppSolution B sol) :=
    fun csol ↦ by rw [aiAni_cbppSolution_numBins,
      ← aiAni_cbppSolution_to_bppSolution_numBins B sol csol]; exact hopt _
  have hnum := aiAni_cbppSolution_numBins B sol
  have h1 : sInf {k : ℕ | ∃ c : CBPPPartitionSolution (aiAniCBPPInstance B sol), c.numBins = k} =
      sol.numBins :=
    nat_sInf_eq_of_min ⟨aiAni_cbppSolution B sol, hnum⟩ fun _ ⟨c, hc⟩ ↦ hc ▸ hnum ▸ hcbpp_opt c
  have h2 : sInf {k : ℕ | ∃ b : BPPPartitionSolution B, b.numBins = k} = sol.numBins :=
    nat_sInf_eq_of_min ⟨sol, rfl⟩ fun _ ⟨b, hb⟩ ↦ hb ▸ hopt b
  exact ⟨hcbpp_opt, hnum, h1.trans h2.symm⟩

end Papers.arxiv_2305_15291
