module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
public import Papers.arxiv_2309_12031.Simulation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Flow Network `D_t` (Section 4)

Formalization of the network `D_t = (V_t, A_t)`, parametric capacities `u^t(π)`, maximum threshold
`π_t`, and complementary slackness for active jobs (`arXiv:2309.12031`, Section 4, lines 268–283
and 382–400), built directly on `CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut` and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`:

* `IsFieldFlow`, `fieldNetOut`, `exists_maxFieldFlow_eq_minCut`: field-valued max-flow min-cut
  over any linearly ordered field `K` (`ℝ` or `ℚ`), proved via
  `Matrix.exists_isGreatest_of_bddAbove` and `Cslib.WeightedCut.minRealCutBetween`.
* `FlowNode`: vertex set `U_t ∪ {A, B, Z}` (indexed over `J`).
* `flowCap`: parametric arc capacities `u^t(π)` (with precedence arcs capped at `m + 1`,
  proved equivalent to `∞` on all cuts of capacity `≤ m` and all flows of value `≤ m`).
* `piStar`: exact formula `min { w(S) / (m - |F(U) \ S|) | S ⊆ U upward-closed, |F(U) \ S| < m }`.
* `isGreatest_minCut_piStar`: `piStar` equals the maximum `π > 0` for which `({A}, V_t \ {A})`
  is a minimum-capacity `A`–`Z`-cut.
* `exists_second_minCut_at_piStar`, `maxFlow_at_piStar_properties`:
  equations `(2)`, `(3)`, and `(5)` and active-job tightness.
* `piStar_one_eq_subsetWeight`: on a single machine (`m = 1`), `piStar I U 1 = w(U)`.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.WeightedCut Matrix

/-! ### Field-valued `s`–`t` flows and max-flow min-cut via LP duality -/

section FieldFlow

variable {V : Type*} [Fintype V] {K : Type*} [Field K]

/-- Net outflow `∑ w, f (v, w) - ∑ u, f (u, v)` of a field-valued flow `f` at vertex `v`. -/
def fieldNetOut (f : V × V → K) (v : V) : K :=
  ∑ w, f (v, w) - ∑ u, f (u, v)

theorem fieldNetOut_eq_sub_sum (f : V × V → K) (v : V) :
    fieldNetOut f v = ∑ w, f (v, w) - ∑ u, f (u, v) := by
  rfl

theorem fieldNetOut_add (f g : V × V → K) (v : V) :
    fieldNetOut (f + g) v = fieldNetOut f v + fieldNetOut g v := by
  simp only [fieldNetOut, Pi.add_apply, sum_add_distrib]
  ring

theorem fieldNetOut_smul (c : K) (f : V × V → K) (v : V) :
    fieldNetOut (c • f) v = c * fieldNetOut f v := by
  simp only [fieldNetOut, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  ring

theorem fieldNetOut_single [DecidableEq V] (a b : V) (c : K) (v : V) :
    fieldNetOut (Pi.single (a, b) c) v = (if v = a then c else 0) - (if v = b then c else 0) := by
  simp only [fieldNetOut, Pi.single_apply, Prod.mk.injEq]
  congr 1
  · by_cases hv : v = a <;> simp [hv]
  · by_cases hv : v = b <;> simp [hv]

variable [LinearOrder K]

/-- A feasible `s`–`t` flow with capacities `W : V → V → K`: nonnegative on every pair, bounded by
`W`, and conserving flow at every vertex other than `s` and `t`. -/
structure IsFieldFlow (W : V → V → K) (s t : V) (f : V × V → K) : Prop where
  nonneg : ∀ u v, 0 ≤ f (u, v)
  le_cap : ∀ u v, f (u, v) ≤ W u v
  conservation : ∀ v, v ≠ s → v ≠ t → ∑ u, f (u, v) = ∑ w, f (v, w)

theorem IsFieldFlow.fieldNetOut_eq_zero {W : V → V → K} {s t : V} {f : V × V → K}
    (hf : IsFieldFlow W s t f) {v : V} (hs : v ≠ s) (ht : v ≠ t) :
    fieldNetOut f v = 0 := by
  rw [fieldNetOut, hf.conservation v hs ht, sub_self]

theorem IsFieldFlow.fieldNetOut_eq_sub [DecidableEq V] {W : V → V → K} {s t : V} {f : V × V → K}
    (hf : IsFieldFlow W s t f) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    fieldNetOut f s =
      ∑ u ∈ X, ∑ v ∈ univ \ X, f (u, v) - ∑ u ∈ X, ∑ v ∈ univ \ X, f (v, u) := by
  have hsplit (x : V) : fieldNetOut f x =
      (∑ v ∈ univ \ X, f (x, v) - ∑ v ∈ univ \ X, f (v, x)) +
        (∑ v ∈ X, f (x, v) - ∑ v ∈ X, f (v, x)) := by
    rw [fieldNetOut, ← sum_sdiff (subset_univ X) (f := fun v => f (x, v)),
      ← sum_sdiff (subset_univ X) (f := fun v => f (v, x))]
    ring
  rw [← sum_eq_single_of_mem s hs (fun x hx hxs => hf.fieldNetOut_eq_zero hxs fun h => ht (h ▸ hx)),
    sum_congr rfl fun x _ => hsplit x, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_comm (s := X) (t := X) (f := fun x v => f (v, x)), sub_self, add_zero]

variable [IsStrictOrderedRing K]

/-- **Weak duality**: the value of any feasible `s`–`t` flow is at most any `s`–`t` cut weight. -/
theorem IsFieldFlow.fieldNetOut_le_cutWeight [DecidableEq V] {W : V → V → K} {s t : V}
    {f : V × V → K} (hf : IsFieldFlow W s t f) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    fieldNetOut f s ≤ cutWeight W X := by
  rw [hf.fieldNetOut_eq_sub hs ht, cutWeight]
  linarith [sum_le_sum (s := X) fun u _ => sum_le_sum (s := univ \ X) fun v _ => hf.le_cap u v,
    sum_nonneg (s := X) fun u _ => sum_nonneg (s := univ \ X) fun v _ => hf.nonneg v u]

private def inflowVec [DecidableEq V] (v : V) (e : V × V) : K :=
  (if e.2 = v then 1 else 0) - (if e.1 = v then 1 else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem inflowVec_dotProduct [DecidableEq V] (v : V) (f : V × V → K) :
    inflowVec v ⬝ᵥ f = ∑ u, f (u, v) - ∑ w, f (v, w) := by
  simp only [dotProduct, inflowVec, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    Fintype.sum_prod_type]
  congr 1
  · simp
  · rw [sum_eq_single v (fun a _ ha => by simp [ha]) (by simp)]
    simp

private def consMat [DecidableEq V] (s t : V) : Matrix V (V × V) K :=
  Matrix.of fun v e => if v = s ∨ v = t then 0 else inflowVec v e

private def flowMat [DecidableEq V] (s t : V) :
    Matrix ((V × V) ⊕ (V × V) ⊕ V ⊕ V) (V × V) K :=
  fromRows 1 (fromRows (-1) (fromRows (consMat s t) (-consMat s t)))

private def flowRhs (W : V → V → K) : (V × V) ⊕ (V × V) ⊕ V ⊕ V → K :=
  Sum.elim (fun e => W e.1 e.2) (Sum.elim 0 (Sum.elim 0 0))

private theorem flowMat_mulVec_le_iff [DecidableEq V] {W : V → V → K} {s t : V} {f : V × V → K} :
    flowMat s t *ᵥ f ≤ flowRhs W ↔ IsFieldFlow W s t f := by
  have hC (v : V) : (consMat s t *ᵥ f) v =
      if v = s ∨ v = t then 0 else ∑ u, f (u, v) - ∑ w, f (v, w) := by
    simp only [consMat, mulVec, dotProduct, Matrix.of_apply]
    split_ifs with h
    · simp
    · exact inflowVec_dotProduct v f
  simp only [flowMat, flowRhs, fromRows_mulVec, one_mulVec, neg_mulVec, Sum.elim_le_elim_iff]
  simp only [Pi.le_def, Pi.zero_apply, neg_nonpos, Prod.forall, hC]
  refine ⟨fun ⟨hcap, hnn, hle, hge⟩ => ⟨hnn, hcap, fun v hs ht => sub_eq_zero.mp ?_⟩,
    fun hf => ?_⟩
  · simpa [hs, ht] using le_antisymm (hle v) (hge v)
  · have h0 (v : V) : (if v = s ∨ v = t then (0 : K) else ∑ u, f (u, v) - ∑ w, f (v, w)) = 0 := by
      split_ifs with h
      · rfl
      · rw [hf.conservation v (not_or.1 h).1 (not_or.1 h).2, sub_self]
    exact ⟨hf.le_cap, hf.nonneg, fun v => (h0 v).le, fun v => (h0 v).ge⟩

private def fieldResidual (W : V → V → K) (f : V × V → K) (u v : V) : K → Prop :=
  fun _ => f (u, v) < W u v ∨ 0 < f (v, u)

private theorem le_add_mul_of_le' {lo a d μ μ' : K} (h₀ : 0 ≤ μ') (h₁ : μ' ≤ μ) (ha : lo ≤ a)
    (had : lo ≤ a + μ * d) : lo ≤ a + μ' * d := by
  rcases le_total 0 d with hd | hd
  · nlinarith [mul_nonneg h₀ hd]
  · nlinarith [mul_le_mul_of_nonpos_right h₁ hd]

private theorem add_mul_le_of_le' {hi a d μ μ' : K} (h₀ : 0 ≤ μ') (h₁ : μ' ≤ μ) (ha : a ≤ hi)
    (had : a + μ * d ≤ hi) : a + μ' * d ≤ hi := by
  rcases le_total 0 d with hd | hd
  · nlinarith [mul_le_mul_of_nonneg_right h₁ hd]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos h₀ hd]

private theorem exists_field_augmentation [DecidableEq V] {W : V → V → K} {s : V} {f : V × V → K}
    (hnn : ∀ e, 0 ≤ f e) (hcap : ∀ e, f e ≤ W e.1 e.2) {v : V}
    (hv : Relation.ReflTransGen (fun u w => f (u, w) < W u w ∨ 0 < f (w, u)) s v) :
    ∃ d : V × V → K, ∃ μ : K, 0 < μ ∧
      (∀ x, fieldNetOut d x = (if x = s then 1 else 0) - (if x = v then 1 else 0)) ∧
      ∀ e, 0 ≤ f e + μ * d e ∧ f e + μ * d e ≤ W e.1 e.2 := by
  induction hv with
  | refl =>
    refine ⟨0, 1, one_pos, fun x => by simp [fieldNetOut], fun e => ?_⟩
    simpa using ⟨hnn e, hcap e⟩
  | @tail v w _ hvw ih =>
    obtain ⟨d, μ, hμ, hnet, hb⟩ := ih
    suffices step : ∀ (e₀ : V × V) (σ r : K), 0 < r →
        (∀ x, fieldNetOut (Pi.single e₀ σ) x =
          (if x = v then 1 else 0) - (if x = w then 1 else 0)) →
        (∀ μ', 0 ≤ μ' → μ' ≤ μ → μ' * (|d e₀| + 1) ≤ r →
          0 ≤ f e₀ + μ' * (d e₀ + σ) ∧ f e₀ + μ' * (d e₀ + σ) ≤ W e₀.1 e₀.2) →
        ∃ d : V × V → K, ∃ μ : K, 0 < μ ∧
          (∀ x, fieldNetOut d x = (if x = s then 1 else 0) - (if x = w then 1 else 0)) ∧
          ∀ e, 0 ≤ f e + μ * d e ∧ f e + μ * d e ≤ W e.1 e.2 by
      by_cases hfwd : f (v, w) < W v w
      · refine step (v, w) 1 (W v w - f (v, w)) (by linarith) (fieldNetOut_single v w 1) ?_
        intro μ' h₀ h₁ hr
        have hle : μ' * (d (v, w) + 1) ≤ μ' * (|d (v, w)| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (d (v, w))]) h₀
        have hlo := le_add_mul_of_le' h₀ h₁ (hnn (v, w)) (hb (v, w)).1
        constructor <;> nlinarith
      · have hbwd : 0 < f (w, v) := hvw.resolve_left hfwd
        refine step (w, v) (-1) (f (w, v)) hbwd (fun x => ?_) ?_
        · rw [fieldNetOut_single]
          split_ifs <;> ring
        · intro μ' h₀ h₁ hr
          have hle : μ' * (-(|d (w, v)|) - 1) ≤ μ' * (d (w, v) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (d (w, v))]) h₀
          have hhi := add_mul_le_of_le' h₀ h₁ (hcap (w, v)) (hb (w, v)).2
          constructor <;> nlinarith
    intro e₀ σ r hr hsingle hmove
    have hpos : 0 < |d e₀| + 1 := by positivity
    refine ⟨d + Pi.single e₀ σ, min μ (r / (|d e₀| + 1)), lt_min hμ (div_pos hr hpos),
      fun x => ?_, fun e => ?_⟩
    · rw [fieldNetOut_add, hnet, hsingle]
      ring
    · have h₀ : 0 ≤ min μ (r / (|d e₀| + 1)) := (lt_min hμ (div_pos hr hpos)).le
      have h₁ : min μ (r / (|d e₀| + 1)) ≤ μ := min_le_left _ _
      by_cases he : e = e₀
      · subst he
        simpa using hmove _ h₀ h₁ ((le_div_iff₀ hpos).mp (min_le_right _ _))
      · simp only [Pi.add_apply, Pi.single_eq_of_ne he, add_zero]
        exact ⟨le_add_mul_of_le' h₀ h₁ (hnn e) (hb e).1,
          add_mul_le_of_le' h₀ h₁ (hcap e) (hb e).2⟩

/-- **Max-flow min-cut theorem** over any linearly ordered field `K`, proved from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming.exists_isGreatest_of_bddAbove`
and `Cslib.WeightedCut.minRealCutBetween`. -/
theorem exists_maxFieldFlow_eq_minCut [DecidableEq V] {W : V → V → K} (hW : ∀ u v, 0 ≤ W u v)
    {s t : V} (hst : s ≠ t) :
    ∃ f : V × V → K, IsFieldFlow W s t f ∧ fieldNetOut f s = minRealCutBetween W s t := by
  classical
  have hval_dot (f : V × V → K) : (-inflowVec s) ⬝ᵥ f = fieldNetOut f s := by
    rw [neg_dotProduct, inflowVec_dotProduct, fieldNetOut]
    ring
  have hbdd : BddAbove (((-inflowVec s) ⬝ᵥ ·) '' {x | flowMat s t *ᵥ x ≤ flowRhs W}) := by
    refine ⟨∑ w, W s w, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hf := flowMat_mulVec_le_iff.mp hx
    dsimp only
    rw [hval_dot, fieldNetOut]
    linarith [sum_le_sum (s := univ) fun w _ => hf.le_cap s w,
      sum_nonneg (s := univ) fun u _ => hf.nonneg u s]
  have h0 : ∃ x, flowMat s t *ᵥ x ≤ flowRhs W :=
    ⟨0, flowMat_mulVec_le_iff.mpr ⟨fun _ _ => le_rfl, hW, fun _ _ _ => by simp⟩⟩
  obtain ⟨f, hfx, hmax⟩ := exists_isGreatest_of_bddAbove (flowMat s t) (flowRhs W)
    (-inflowVec s) h0 hbdd
  have hf : IsFieldFlow W s t f := flowMat_mulVec_le_iff.mp hfx
  refine ⟨f, hf, le_antisymm ?_ ?_⟩
  · obtain ⟨X, hs, ht, hX⟩ := exists_cutWeight_eq_minRealCutBetween W hst
    exact hX ▸ hf.fieldNetOut_le_cutWeight hs ht
  · let X : Finset V := univ.filter (Relation.ReflTransGen
      (fun u w => f (u, w) < W u w ∨ 0 < f (w, u)) s)
    have hsX : s ∈ X := mem_filter.mpr ⟨mem_univ s, Relation.ReflTransGen.refl⟩
    have htX : t ∉ X := by
      intro htX
      obtain ⟨d, μ, hμ, hnet, hb⟩ := exists_field_augmentation (fun e => hf.nonneg e.1 e.2)
        (fun e => hf.le_cap e.1 e.2) (mem_filter.mp htX).2
      have hfeas : IsFieldFlow W s t (f + μ • d) := by
        refine ⟨fun u v => (hb (u, v)).1, fun u v => (hb (u, v)).2, fun v hvs hvt => ?_⟩
        rw [eq_comm, ← sub_eq_zero, ← fieldNetOut]
        simp [fieldNetOut_add, fieldNetOut_smul, hnet, hf.fieldNetOut_eq_zero hvs hvt, hvs, hvt]
      have hle := hmax.2 ⟨f + μ • d, flowMat_mulVec_le_iff.mpr hfeas, rfl⟩
      dsimp only at hle
      rw [hval_dot, hval_dot, fieldNetOut_add, fieldNetOut_smul, hnet,
        ite_eq_left rfl, ite_eq_right hst] at hle
      linarith
    have hsat : ∀ u ∈ X, ∀ v ∈ univ \ X, f (u, v) = W u v ∧ f (v, u) = 0 := by
      intro u hu v hv
      have hres : ¬ (f (u, v) < W u v ∨ 0 < f (v, u)) := fun h =>
        (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hu).2.tail h⟩)
      simp only [not_or, not_lt] at hres
      exact ⟨le_antisymm (hf.le_cap u v) hres.1, le_antisymm hres.2 (hf.nonneg v u)⟩
    have hval : fieldNetOut f s = cutWeight W X := by
      rw [hf.fieldNetOut_eq_sub hsX htX, cutWeight,
        sum_congr rfl fun u hu => sum_congr rfl fun v hv => (hsat u hu v hv).1,
        sum_eq_zero fun u hu => sum_eq_zero fun v hv => (hsat u hu v hv).2, sub_zero]
    exact hval ▸ minRealCutBetween_le_cutWeight W hsX htX

/-- Complementary slackness across a saturated cut: if a feasible flow `x` has value equal to
`cutWeight W X`, then every forward arc across `X` is saturated and every backward arc carries
zero flow. -/
theorem maxFieldFlow_saturated_across_cut [DecidableEq V]
    {W : V → V → K} {s t : V} {x : V × V → K}
    (hx : IsFieldFlow W s t x) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X)
    (heq : fieldNetOut x s = cutWeight W X) :
    (∀ u ∈ X, ∀ v ∈ Finset.univ \ X, x (u, v) = W u v) ∧
    (∀ u ∈ X, ∀ v ∈ Finset.univ \ X, x (v, u) = 0) := by
  have hsub := hx.fieldNetOut_eq_sub hs ht
  rw [heq, cutWeight] at hsub
  have hfwd_le : ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, x (u, v) ≤
      ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, W u v :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hx.le_cap u v
  have hbwd_nn : 0 ≤ ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, x (v, u) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hx.nonneg v u
  have hfwd_eq : ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (W u v - x (u, v)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    linarith
  have hbwd_eq : ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, x (v, u) = 0 := by linarith
  constructor
  · intro u hu v hv
    have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sub_nonneg.mpr (hx.le_cap a b)).mp hfwd_eq u hu
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      sub_nonneg.mpr (hx.le_cap u b)).mp hu0 v hv
    linarith
  · intro u hu v hv
    have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hx.nonneg b a).mp hbwd_eq u hu
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hx.nonneg b u).mp hu0 v hv

end FieldFlow

/-! ### The flow network `D_t` -/

/-- Vertices of the parametric flow network `D_t`: terminals `A`, `B`, `Z` and job nodes `J`. -/
inductive FlowNode (J : Type*)
  | srcA
  | midB
  | sinkZ
  | job (j : J)
  deriving DecidableEq, Repr

/-- Equivalence between `FlowNode J` and `Fin 3 ⊕ J`, used to derive `Fintype`. -/
def FlowNode.equivSum (J : Type*) : FlowNode J ≃ Fin 3 ⊕ J where
  toFun
    | .srcA => Sum.inl 0
    | .midB => Sum.inl 1
    | .sinkZ => Sum.inl 2
    | .job j => Sum.inr j
  invFun
    | Sum.inl 0 => .srcA
    | Sum.inl 1 => .midB
    | Sum.inl 2 => .sinkZ
    | Sum.inr j => .job j
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with a | j
    · fin_cases a <;> rfl
    · rfl

instance {J : Type*} [Fintype J] : Fintype (FlowNode J) :=
  Fintype.ofEquiv (Fin 3 ⊕ J) (FlowNode.equivSum J).symm

theorem FlowNode.card_eq (J : Type*) [Fintype J] :
    Fintype.card (FlowNode J) = 3 + Fintype.card J := by
  rw [Fintype.card_congr (FlowNode.equivSum J), Fintype.card_sum, Fintype.card_fin]

section NetworkBasic

variable {J : Type*}

/-- Directed arc relation of the network `D_t` for unfinished job set `U`. -/
@[expose] def IsFlowArc (I : SchedulingInstance J) (U : Finset J) :
    FlowNode J → FlowNode J → Prop
  | .srcA, .midB => True
  | .midB, .job i => i ∈ I.available U
  | .job j, .job k => j ∈ U ∧ k ∈ U ∧ I.prec j k
  | .job j, .sinkZ => j ∈ U
  | _, _ => False

theorem isFlowArc_srcA_iff (I : SchedulingInstance J) (U : Finset J) (v : FlowNode J) :
    IsFlowArc I U .srcA v ↔ v = .midB := by
  cases v <;> simp [IsFlowArc]

theorem isFlowArc_midB_iff (I : SchedulingInstance J) (U : Finset J) (v : FlowNode J) :
    IsFlowArc I U .midB v ↔ ∃ i ∈ I.available U, v = .job i := by
  cases v with
  | job i => simp [IsFlowArc]
  | _ => simp [IsFlowArc]

theorem isFlowArc_midB_job_iff (I : SchedulingInstance J) (U : Finset J) (i : J) :
    IsFlowArc I U .midB (.job i) ↔ i ∈ I.available U := Iff.rfl

theorem isFlowArc_job_job_iff (I : SchedulingInstance J) (U : Finset J) (j k : J) :
    IsFlowArc I U (.job j) (.job k) ↔ j ∈ U ∧ k ∈ U ∧ I.prec j k := Iff.rfl

theorem isFlowArc_job_sinkZ_iff (I : SchedulingInstance J) (U : Finset J) (j : J) :
    IsFlowArc I U (.job j) .sinkZ ↔ j ∈ U := Iff.rfl

theorem not_isFlowArc_sinkZ (I : SchedulingInstance J) (U : Finset J) (v : FlowNode J) :
    ¬ IsFlowArc I U .sinkZ v := by
  cases v <;> simp [IsFlowArc]

theorem not_isFlowArc_to_srcA (I : SchedulingInstance J) (U : Finset J) (u : FlowNode J) :
    ¬ IsFlowArc I U u .srcA := by
  cases u <;> simp [IsFlowArc]

theorem isFlowArc_to_midB_iff (I : SchedulingInstance J) (U : Finset J) (u : FlowNode J) :
    IsFlowArc I U u .midB ↔ u = .srcA := by
  cases u <;> simp [IsFlowArc]

theorem not_isFlowArc_job_srcA (I : SchedulingInstance J) (U : Finset J) (j : J) :
    ¬ IsFlowArc I U (.job j) .srcA := fun h => h

theorem not_isFlowArc_job_midB (I : SchedulingInstance J) (U : Finset J) (j : J) :
    ¬ IsFlowArc I U (.job j) .midB := fun h => h

theorem not_isFlowArc_midB_srcA (I : SchedulingInstance J) (U : Finset J) :
    ¬ IsFlowArc I U .midB .srcA := fun h => h

theorem not_isFlowArc_midB_midB (I : SchedulingInstance J) (U : Finset J) :
    ¬ IsFlowArc I U .midB .midB := fun h => h

theorem not_isFlowArc_midB_sinkZ (I : SchedulingInstance J) (U : Finset J) :
    ¬ IsFlowArc I U .midB .sinkZ := fun h => h

theorem not_isFlowArc_srcA_sinkZ (I : SchedulingInstance J) (U : Finset J) :
    ¬ IsFlowArc I U .srcA .sinkZ := fun h => h

theorem not_isFlowArc_srcA_job (I : SchedulingInstance J) (U : Finset J) (j : J) :
    ¬ IsFlowArc I U .srcA (.job j) := fun h => h

theorem not_isFlowArc_srcA_srcA (I : SchedulingInstance J) (U : Finset J) :
    ¬ IsFlowArc I U .srcA .srcA := fun h => h

theorem isFlowArc_srcA_midB (I : SchedulingInstance J) (U : Finset J) :
    IsFlowArc I U .srcA .midB := trivial

/-- Parametric arc capacities `u^t(π)` of the network `D_t` (`arXiv:2309.12031`, Section 4,
line 270). Precedence arcs carry capacity `m + 1`, which strictly exceeds the source cut capacity
`m` and thus enforces the exact same minimum cuts and maximum flows of value `≤ m` as `∞`. -/
noncomputable def flowCap (I : SchedulingInstance J) (U : Finset J) (m : ℕ) (π : ℝ) :
    FlowNode J → FlowNode J → ℝ
  | .srcA, .midB => (m : ℝ)
  | .midB, .job i => by classical exact if i ∈ I.available U then 1 else 0
  | .job j, .job k => by classical exact if j ∈ U ∧ k ∈ U ∧ I.prec j k then (m : ℝ) + 1 else 0
  | .job j, .sinkZ => by classical exact if j ∈ U then I.w j / π else 0
  | _, _ => 0

theorem flowCap_srcA_midB (I : SchedulingInstance J) (U : Finset J) (m : ℕ) (π : ℝ) :
    flowCap I U m π .srcA .midB = (m : ℝ) := by
  rfl

theorem flowCap_midB_job (I : SchedulingInstance J) (U : Finset J) (m : ℕ) (π : ℝ) {i : J}
    (hi : i ∈ I.available U) : flowCap I U m π .midB (.job i) = 1 := by
  classical simp [flowCap, hi]

theorem flowCap_job_job (I : SchedulingInstance J) (U : Finset J) (m : ℕ) (π : ℝ) {j k : J}
    (hj : j ∈ U) (hk : k ∈ U) (hjk : I.prec j k) :
    flowCap I U m π (.job j) (.job k) = (m : ℝ) + 1 := by
  classical simp [flowCap, hj, hk, hjk]

theorem flowCap_job_sinkZ (I : SchedulingInstance J) (U : Finset J) (m : ℕ) (π : ℝ) {j : J}
    (hj : j ∈ U) : flowCap I U m π (.job j) .sinkZ = I.w j / π := by
  classical simp [flowCap, hj]

theorem flowCap_nonneg (I : SchedulingInstance J) (U : Finset J) (m : ℕ) {π : ℝ} (hπ : 0 < π)
    (u v : FlowNode J) : 0 ≤ flowCap I U m π u v := by
  classical
  cases u with
  | srcA =>
    cases v <;> simp [flowCap]
  | midB =>
    cases v with
    | job i => simp only [flowCap]; split_ifs <;> positivity
    | _ => simp [flowCap]
  | sinkZ =>
    cases v <;> simp [flowCap]
  | job j =>
    cases v with
    | sinkZ =>
      simp only [flowCap]
      have hw : 0 ≤ I.w j := I.w_nonneg j
      split_ifs <;> positivity
    | job k => simp only [flowCap]; split_ifs <;> positivity
    | _ => simp [flowCap]

theorem flowCap_eq_zero_of_not_arc (I : SchedulingInstance J) (U : Finset J) (m : ℕ) (π : ℝ)
    {u v : FlowNode J} (h : ¬ IsFlowArc I U u v) : flowCap I U m π u v = 0 := by
  classical
  cases u with
  | srcA =>
    cases v with
    | midB => exact (h trivial).elim
    | _ => rfl
  | midB =>
    cases v with
    | job i =>
      simp only [IsFlowArc] at h
      simp only [flowCap]
      exact ite_eq_right h
    | _ => rfl
  | sinkZ =>
    cases v <;> rfl
  | job j =>
    cases v with
    | job k =>
      simp only [IsFlowArc] at h
      simp only [flowCap]
      exact ite_eq_right h
    | sinkZ =>
      simp only [IsFlowArc] at h
      simp only [flowCap]
      exact ite_eq_right h
    | _ => rfl

/-- The directed network `D_t` is acyclic (`IsFlowArc` has no directed cycles). -/
theorem isFlowArc_acyclic (I : SchedulingInstance J) (U : Finset J) :
    ∀ x : FlowNode J, ¬ Relation.TransGen (IsFlowArc I U) x x := by
  let rank : FlowNode J → ℕ
    | .srcA => 0
    | .midB => 1
    | .job _ => 2
    | .sinkZ => 3
  have hstep : ∀ {u v : FlowNode J}, IsFlowArc I U u v →
      rank u < rank v ∨ ∃ a b : J, u = .job a ∧ v = .job b ∧ I.prec a b := by
    intro u v h
    cases u with
    | srcA =>
      cases v with
      | midB => exact Or.inl Nat.zero_lt_one
      | _ => exact absurd h id
    | midB =>
      cases v with
      | job _ => exact Or.inl Nat.one_lt_two
      | _ => exact absurd h id
    | sinkZ =>
      cases v <;> exact absurd h id
    | job a =>
      cases v with
      | job b => exact Or.inr ⟨a, b, rfl, rfl, h.2.2⟩
      | sinkZ => exact Or.inl (by norm_num : (2 : ℕ) < 3)
      | _ => exact absurd h id
  have htrans : ∀ {u v : FlowNode J}, Relation.TransGen (IsFlowArc I U) u v →
      rank u < rank v ∨ ∃ a b : J, u = .job a ∧ v = .job b ∧ Relation.TransGen I.prec a b := by
    intro u v huv
    induction huv with
    | single h =>
      rcases hstep h with hlt | ⟨a, b, hu, hv, hp⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨a, b, hu, hv, Relation.TransGen.single hp⟩
    | @tail y z _ hyz ih =>
      rcases ih with hlt | ⟨a, b, hu, hy, hab⟩
      · rcases hstep hyz with hlt2 | ⟨b, c, hy', hz, _⟩
        · exact Or.inl (lt_trans hlt hlt2)
        · subst hy'; subst hz; exact Or.inl hlt
      · subst hy
        rcases hstep hyz with hlt2 | ⟨b', c, hb, hz, hbc⟩
        · exact Or.inl (by subst hu; exact hlt2)
        · cases FlowNode.job.inj hb
          exact Or.inr ⟨a, c, hu, hz, hab.tail hbc⟩
  intro x hx
  rcases htrans hx with hlt | ⟨a, b, h1, h2, hab⟩
  · exact Nat.lt_irrefl _ hlt
  · rw [h1] at h2
    cases FlowNode.job.inj h2
    exact I.acyclic a hab

/-- A subset `S ⊆ U` is upward-closed inside `U` (no arc of `A ∩ (U × U)` leaves `S` into
`U \ S`). -/
@[expose] def IsUpwardClosedIn (I : SchedulingInstance J) (U S : Finset J) : Prop :=
  S ⊆ U ∧ ∀ u ∈ S, ∀ v ∈ U, I.prec u v → v ∈ S

theorem IsUpwardClosedIn.mem_of_reachable {I : SchedulingInstance J} {U S : Finset J}
    (hS : IsUpwardClosedIn I U S) (hU : I.IsUpwardClosed U)
    {u v : J} (hu : u ∈ S) (huv : I.Reachable u v) : v ∈ S := by
  have hrel := I.reachable_iff.mp huv
  clear huv
  induction hrel with
  | refl => exact hu
  | tail _ hstep ih =>
    have hvU : _ ∈ U :=
      SchedulingInstance.IsUpwardClosed.mem_of_reachable I hU (hS.1 ih) (I.reachable_of_prec hstep)
    exact hS.2 _ ih _ hvU hstep

/-- Cut `X(S) = {A, B} ∪ {job j | j ∈ S}` associated to an upward-closed subset `S ⊆ U`. -/
def cutOfSubset [DecidableEq J] (S : Finset J) : Finset (FlowNode J) :=
  insert .srcA (insert .midB (S.image .job))

theorem srcA_mem_cutOfSubset [DecidableEq J] (S : Finset J) : .srcA ∈ cutOfSubset S := by
  simp [cutOfSubset]

theorem sinkZ_notMem_cutOfSubset [DecidableEq J] (S : Finset J) : .sinkZ ∉ cutOfSubset S := by
  simp [cutOfSubset]

/-- Candidate upward-closed subsets `S ⊆ U` with `|F(U) \ S| < m`. -/
noncomputable def candidateCuts [DecidableEq J] (I : SchedulingInstance J) (U : Finset J)
    (m : ℕ) : Finset (Finset J) := by
  classical exact U.powerset.filter fun S =>
    IsUpwardClosedIn I U S ∧ (I.available U \ S).card < m

theorem mem_candidateCuts [DecidableEq J] {I : SchedulingInstance J} {U S : Finset J} {m : ℕ} :
    S ∈ candidateCuts I U m ↔ IsUpwardClosedIn I U S ∧ (I.available U \ S).card < m := by
  classical
  simp only [candidateCuts, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem candidateCuts_nonempty [DecidableEq J] (I : SchedulingInstance J) (U : Finset J)
    {m : ℕ} (hm : 0 < m) : (candidateCuts I U m).Nonempty := by
  refine ⟨U, mem_candidateCuts.mpr ⟨⟨Subset.rfl, fun _ _ v hv _ => hv⟩, ?_⟩⟩
  simpa [Finset.sdiff_eq_empty_iff_subset.mpr (I.available_subset U)] using hm

/-- Ratio `w(S) / (m - |F(U) \ S|)` associated to a candidate cut `S`. -/
noncomputable def cutRatio [DecidableEq J] (I : SchedulingInstance J) (U : Finset J) (m : ℕ)
    (S : Finset J) : ℝ :=
  I.subsetWeight S / ((m : ℝ) - ((I.available U \ S).card : ℝ))

theorem cutRatio_eq [DecidableEq J] (I : SchedulingInstance J) (U : Finset J) (m : ℕ)
    (S : Finset J) :
    cutRatio I U m S = I.subsetWeight S / ((m : ℝ) - ((I.available U \ S).card : ℝ)) := by
  rfl

/-- The exact parametric breakpoint `π_t` of Algorithm 2 (`arXiv:2309.12031`, Section 4):
`π_t = min { w(S) / (m - |F(U) \ S|) | S ⊆ U upward-closed, |F(U) \ S| < m }`. -/
noncomputable def piStar [DecidableEq J] (I : SchedulingInstance J) (U : Finset J) (m : ℕ)
    (hm : 0 < m) : ℝ := by
  classical
  exact ((candidateCuts I U m).image (cutRatio I U m)).min'
    ((candidateCuts_nonempty I U hm).image _)

theorem exists_cutRatio_eq_piStar [DecidableEq J] (I : SchedulingInstance J) (U : Finset J)
    {m : ℕ} (hm : 0 < m) :
    ∃ S ∈ candidateCuts I U m, cutRatio I U m S = piStar I U m hm := by
  classical
  unfold piStar
  exact Finset.mem_image.mp (Finset.min'_mem _ ((candidateCuts_nonempty I U hm).image _))

theorem piStar_le_cutRatio [DecidableEq J] (I : SchedulingInstance J) (U : Finset J)
    {m : ℕ} (hm : 0 < m) {S : Finset J} (hS : S ∈ candidateCuts I U m) :
    piStar I U m hm ≤ cutRatio I U m S := by
  classical
  unfold piStar
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)

/-- Whenever `m ≤ |F⁺(U)|` (in particular whenever `m < |F(U)|` and all weights are positive),
every candidate cut has strictly positive weight, hence `0 < piStar I U m hm`. -/
theorem piStar_pos [DecidableEq J] (I : SchedulingInstance J) {U : Finset J}
    (hU : I.IsUpwardClosed U) {m : ℕ} (hm : 0 < m) (hFpos : m ≤ (I.posAvailable U).card) :
    0 < piStar I U m hm := by
  obtain ⟨S, hS, hEq⟩ := exists_cutRatio_eq_piStar I U hm
  rw [← hEq, cutRatio_eq]
  obtain ⟨hSup, hlt⟩ := mem_candidateCuts.mp hS
  have hden : 0 < (m : ℝ) - ((I.available U \ S).card : ℝ) := by
    have : ((I.available U \ S).card : ℝ) < (m : ℝ) := by exact_mod_cast hlt
    linarith
  have hnot_sub : ¬ I.posAvailable U ⊆ I.available U \ S := fun hsub => by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨i, hiPos, hinot⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨hiF, j, hjU, hij, hwj⟩ := I.mem_posAvailable.mp hiPos
  have hiS : i ∈ S := by
    by_contra hinotS
    exact hinot (Finset.mem_sdiff.mpr ⟨hiF, hinotS⟩)
  have hjS : j ∈ S := hSup.mem_of_reachable hU hiS hij
  have hwS : 0 < I.subsetWeight S := by
    rw [I.subsetWeight_eq_sum]
    exact lt_of_lt_of_le hwj (Finset.single_le_sum (fun x _ => I.w_nonneg x) hjS)
  exact div_pos hwS hden

/-- On a single machine (`m = 1`), the only upward-closed subset `S ⊆ U` with `|F(U) \ S| < 1`
is `S = U`, so `piStar I U 1 = w(U)` (`arXiv:2309.12031`, Introduction & Appendix A). -/
theorem piStar_one_eq_subsetWeight [Finite J] [DecidableEq J] (I : SchedulingInstance J)
    {U : Finset J} (hU : I.IsUpwardClosed U) :
    piStar I U 1 one_pos = I.subsetWeight U := by
  have hcand : candidateCuts I U 1 = {U} := by
    ext S
    simp only [mem_candidateCuts, Finset.mem_singleton]
    constructor
    · rintro ⟨hSup, hlt⟩
      have hemp : I.available U \ S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hFsub : I.available U ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      apply Subset.antisymm hSup.1
      intro j hjU
      obtain ⟨i, hiF, hij⟩ := I.exists_available_reachable hjU
      exact hSup.mem_of_reachable hU (hFsub hiF) hij
    · intro hSU
      rw [hSU]
      refine ⟨⟨Subset.rfl, fun _ _ v hv _ => hv⟩, ?_⟩
      simp [Finset.sdiff_eq_empty_iff_subset.mpr (I.available_subset U)]
  obtain ⟨S, hS, hrat⟩ := exists_cutRatio_eq_piStar I U one_pos
  rw [hcand, Finset.mem_singleton] at hS
  rw [hS] at hrat
  rw [← hrat, cutRatio_eq]
  simp [Finset.sdiff_eq_empty_iff_subset.mpr (I.available_subset U)]

end NetworkBasic

section NetworkCuts

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The canonical cut `{A}` has capacity `m`. -/
theorem cutWeight_singleton_srcA (I : SchedulingInstance J) (U : Finset J) (m : ℕ) (π : ℝ) :
    cutWeight (flowCap I U m π) ({.srcA} : Finset (FlowNode J)) = (m : ℝ) := by
  classical
  unfold cutWeight
  rw [Finset.sum_singleton]
  rw [Finset.sum_eq_single (.midB : FlowNode J)]
  · simp [flowCap]
  · intro v _ hne
    cases v <;> simp [flowCap] at hne ⊢
  · intro h
    simp at h

/-- Exact capacity formula for `cutOfSubset S` when `S` is upward-closed in `U`:
`cutWeight (flowCap I U m π) (cutOfSubset S) = |F(U) \ S| + w(S) / π`. -/
theorem cutWeight_cutOfSubset (I : SchedulingInstance J) (U S : Finset J)
    (hS : IsUpwardClosedIn I U S) (m : ℕ) (π : ℝ) :
    cutWeight (flowCap I U m π) (cutOfSubset S) =
      ((I.available U \ S).card : ℝ) + I.subsetWeight S / π := by
  classical
  unfold cutWeight
  have hdisj1 : (.srcA : FlowNode J) ∉ insert .midB (S.image .job) := by simp
  have hdisj2 : (.midB : FlowNode J) ∉ S.image .job := by simp
  rw [cutOfSubset, Finset.sum_insert hdisj1, Finset.sum_insert hdisj2]
  have hA : ∑ v ∈ Finset.univ \ cutOfSubset S, flowCap I U m π .srcA v = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    have hnot : v ∉ cutOfSubset S := (Finset.mem_sdiff.mp hv).2
    cases v with
    | midB => exact absurd (by simp [cutOfSubset]) hnot
    | _ => simp [flowCap]
  have hB : ∑ v ∈ Finset.univ \ cutOfSubset S, flowCap I U m π .midB v =
      ((I.available U \ S).card : ℝ) := by
    have hsub : (I.available U \ S).image FlowNode.job ⊆ Finset.univ \ cutOfSubset S := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hjnotS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      simp [cutOfSubset, hjnotS]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h => FlowNode.job.inj h)]
      have hconst : ∑ j ∈ I.available U \ S, flowCap I U m π .midB (.job j) =
          ∑ _ ∈ I.available U \ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact flowCap_midB_job I U m π (Finset.mem_sdiff.mp hj).1
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro v hv hnot
      cases v with
      | job j =>
        simp only [flowCap]
        split_ifs with hjF
        · exfalso
          have hjnotS : j ∉ S := fun hjS =>
            (Finset.mem_sdiff.mp hv).2 (by simp [cutOfSubset, hjS])
          exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hjF, hjnotS⟩, rfl⟩)
        · rfl
      | _ => simp [flowCap]
  have hJ : ∑ u ∈ S.image .job, ∑ v ∈ Finset.univ \ cutOfSubset S, flowCap I U m π u v =
      I.subsetWeight S / π := by
    rw [Finset.sum_image (fun _ _ _ _ h => FlowNode.job.inj h),
      I.subsetWeight_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hjS => ?_
    rw [Finset.sum_eq_single (.sinkZ : FlowNode J)]
    · exact flowCap_job_sinkZ I U m π (hS.1 hjS)
    · intro v hv hne
      cases v with
      | sinkZ => exact absurd rfl hne
      | job k =>
        simp only [flowCap]
        split_ifs with hc
        · exfalso
          have hkS : k ∈ S := hS.2 j hjS k hc.2.1 hc.2.2
          exact (Finset.mem_sdiff.mp hv).2 (by simp [cutOfSubset, hkS])
        · rfl
      | _ => simp [flowCap]
    · intro hnot
      exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, sinkZ_notMem_cutOfSubset S⟩) hnot
  change (∑ v ∈ Finset.univ \ cutOfSubset S, flowCap I U m π .srcA v) +
      ((∑ v ∈ Finset.univ \ cutOfSubset S, flowCap I U m π .midB v) +
        ∑ u ∈ S.image .job, ∑ v ∈ Finset.univ \ cutOfSubset S, flowCap I U m π u v) = _
  rw [hA, hB, hJ, zero_add]

/-- Any `A`–`Z`-cut `X` has capacity `≥ m` if `B ∉ X` or if `X` crosses a precedence arc in `U`;
otherwise `X` induces an upward-closed subset `S ⊆ U` with `cutWeight X = |F(U) \ S| + w(S) / π`. -/
theorem cutWeight_cases (I : SchedulingInstance J) (U : Finset J) (m : ℕ) {π : ℝ} (hπ : 0 < π)
    {X : Finset (FlowNode J)} (hA : .srcA ∈ X) (hZ : .sinkZ ∉ X) :
    (m : ℝ) ≤ cutWeight (flowCap I U m π) X ∨
    ∃ S : Finset J, IsUpwardClosedIn I U S ∧
      cutWeight (flowCap I U m π) X = ((I.available U \ S).card : ℝ) + I.subsetWeight S / π ∧
      ∀ j ∈ U, j ∈ S ↔ .job j ∈ X := by
  classical
  have hnn := flowCap_nonneg I U m hπ
  by_cases hB : .midB ∉ X
  · left
    unfold cutWeight
    have hAB : flowCap I U m π .srcA .midB ≤
        ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, flowCap I U m π u v := by
      have h1 : flowCap I U m π .srcA .midB ≤ ∑ v ∈ Finset.univ \ X, flowCap I U m π .srcA v :=
        Finset.single_le_sum (fun v _ => hnn .srcA v) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hB⟩)
      have h2 : ∑ v ∈ Finset.univ \ X, flowCap I U m π .srcA v ≤
          ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, flowCap I U m π u v :=
        Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hnn u v) hA
      exact h1.trans h2
    simpa [flowCap] using hAB
  · push Not at hB
    set S : Finset J := U.filter fun j => .job j ∈ X
    by_cases hup : ∀ u ∈ S, ∀ v ∈ U, I.prec u v → v ∈ S
    · right
      have hSin : IsUpwardClosedIn I U S := ⟨Finset.filter_subset _ _, hup⟩
      have hiff : ∀ j ∈ U, j ∈ S ↔ .job j ∈ X := fun j hj => by simp [S, hj]
      refine ⟨S, hSin, ?_, hiff⟩
      have heq_cond : ∀ u v : FlowNode J, flowCap I U m π u v ≠ 0 →
          ((u ∈ X ∧ v ∉ X) ↔ (u ∈ cutOfSubset S ∧ v ∉ cutOfSubset S)) := by
        intro u v hne
        have harc : IsFlowArc I U u v := by
          by_contra hnot
          exact hne (flowCap_eq_zero_of_not_arc I U m π hnot)
        cases u with
        | srcA =>
          cases v with
          | midB => simp [hA, hB, cutOfSubset]
          | _ => exact absurd harc id
        | midB =>
          cases v with
          | job i =>
            have hiU : i ∈ U := I.available_subset U harc
            simp [hB, cutOfSubset, hiff i hiU]
          | _ => exact absurd harc id
        | sinkZ => exact absurd harc (by cases v <;> simp [IsFlowArc])
        | job j =>
          cases v with
          | job k => simp [cutOfSubset, hiff j harc.1, hiff k harc.2.1]
          | sinkZ => simp [hZ, cutOfSubset, hiff j harc]
          | _ => exact absurd harc id
      have heq_wt : cutWeight (flowCap I U m π) X =
          cutWeight (flowCap I U m π) (cutOfSubset S) := by
        unfold cutWeight
        have hrew : ∀ (Y : Finset (FlowNode J)),
            ∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, flowCap I U m π u v =
            ∑ u : FlowNode J, ∑ v : FlowNode J,
              if u ∈ Y ∧ v ∉ Y then flowCap I U m π u v else 0 := by
          intro Y
          rw [← Finset.sum_subset (Finset.subset_univ Y)]
          · refine Finset.sum_congr rfl fun u hu => ?_
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ Y))]
            · refine Finset.sum_congr rfl fun v hv => by simp [hu, (Finset.mem_sdiff.mp hv).2]
            · intro v _ hv
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hv
              simp [hv]
          · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [hu]
        rw [hrew X, hrew (cutOfSubset S)]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases h0 : flowCap I U m π u v = 0
        · simp [h0]
        · simp [heq_cond u v h0]
      rw [heq_wt, cutWeight_cutOfSubset I U S hSin m π]
    · left
      push Not at hup
      obtain ⟨u, huS, v, hvU, huv, hvnotS⟩ := hup
      have huX : .job u ∈ X := (Finset.mem_filter.mp huS).2
      have huU : u ∈ U := (Finset.mem_filter.mp huS).1
      have hvnotX : .job v ∉ X := fun h => hvnotS (Finset.mem_filter.mpr ⟨hvU, h⟩)
      have hcross : flowCap I U m π (.job u) (.job v) ≤ cutWeight (flowCap I U m π) X := by
        unfold cutWeight
        have h1 : flowCap I U m π (.job u) (.job v) ≤
            ∑ w ∈ Finset.univ \ X, flowCap I U m π (.job u) w :=
          Finset.single_le_sum (fun w _ => hnn (.job u) w)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnotX⟩)
        have h2 : ∑ w ∈ Finset.univ \ X, flowCap I U m π (.job u) w ≤
            ∑ a ∈ X, ∑ w ∈ Finset.univ \ X, flowCap I U m π a w :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun w _ => hnn a w) huX
        exact h1.trans h2
      have hval : flowCap I U m π (.job u) (.job v) = (m : ℝ) + 1 :=
        flowCap_job_job I U m π huU hvU huv
      linarith

/-- Characterization of `{A}` being a minimum `A`–`Z`-cut at parameter `π > 0`:
`minRealCutBetween (flowCap I U m π) .srcA .sinkZ = m` iff `π ≤ piStar I U m hm`. -/
theorem minRealCutBetween_eq_m_iff (I : SchedulingInstance J) {U : Finset J}
    (_hU : I.IsUpwardClosed U) {m : ℕ} (hm : 0 < m)
    (_hFpos : m ≤ (I.posAvailable U).card) {π : ℝ} (hπ : 0 < π) :
    minRealCutBetween (flowCap I U m π) .srcA .sinkZ = (m : ℝ) ↔ π ≤ piStar I U m hm := by
  have hst : (FlowNode.srcA : FlowNode J) ≠ .sinkZ := fun h => by cases h
  have hle_m : minRealCutBetween (flowCap I U m π) .srcA .sinkZ ≤ (m : ℝ) := by
    rw [← cutWeight_singleton_srcA I U m π]
    exact minRealCutBetween_le_cutWeight (flowCap I U m π) (by simp) (by simp)
  constructor
  · intro heq
    obtain ⟨S, hS, hSeq⟩ := exists_cutRatio_eq_piStar I U hm
    rw [← hSeq, cutRatio_eq]
    obtain ⟨hSup, hlt⟩ := mem_candidateCuts.mp hS
    have hcut : (m : ℝ) ≤ cutWeight (flowCap I U m π) (cutOfSubset S) := by
      rw [← heq]
      exact minRealCutBetween_le_cutWeight (flowCap I U m π)
        (srcA_mem_cutOfSubset S) (sinkZ_notMem_cutOfSubset S)
    rw [cutWeight_cutOfSubset I U S hSup m π] at hcut
    have hden : 0 < (m : ℝ) - ((I.available U \ S).card : ℝ) := by
      have : ((I.available U \ S).card : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      linarith
    have h1 : (m : ℝ) - ((I.available U \ S).card : ℝ) ≤ I.subsetWeight S / π := by linarith
    have h2 : ((m : ℝ) - ((I.available U \ S).card : ℝ)) * π ≤ I.subsetWeight S :=
      (le_div_iff₀ hπ).mp h1
    exact (le_div_iff₀ hden).mpr
      (by linarith [mul_comm π ((m : ℝ) - ((I.available U \ S).card : ℝ))])
  · intro hπle
    apply le_antisymm hle_m
    rw [le_minRealCutBetween_iff (flowCap I U m π) hst]
    intro X hA hZ
    rcases cutWeight_cases I U m hπ hA hZ with hge | ⟨S, hSup, hXeq, _⟩
    · exact hge
    · rw [hXeq]
      by_cases hlt : (I.available U \ S).card < m
      · have hS : S ∈ candidateCuts I U m := mem_candidateCuts.mpr ⟨hSup, hlt⟩
        have hle_ratio : π ≤ cutRatio I U m S := hπle.trans (piStar_le_cutRatio I U hm hS)
        rw [cutRatio_eq] at hle_ratio
        have hden : 0 < (m : ℝ) - ((I.available U \ S).card : ℝ) := by
          have : ((I.available U \ S).card : ℝ) < (m : ℝ) := by exact_mod_cast hlt
          linarith
        have hmul : π * ((m : ℝ) - ((I.available U \ S).card : ℝ)) ≤ I.subsetWeight S :=
          (le_div_iff₀ hden).mp hle_ratio
        have hdiv : (m : ℝ) - ((I.available U \ S).card : ℝ) ≤ I.subsetWeight S / π :=
          (le_div_iff₀ hπ).mpr (by linarith)
        linarith
      · have hge_m : (m : ℝ) ≤ ((I.available U \ S).card : ℝ) := by exact_mod_cast not_lt.mp hlt
        have hnn : 0 ≤ I.subsetWeight S / π := div_nonneg (I.subsetWeight_nonneg S) hπ.le
        linarith

/-- `piStar` is the greatest `π > 0` for which `({A}, V_t \ {A})` is a minimum-capacity
`A`–`Z`-cut (`arXiv:2309.12031`, Algorithm 2, line 278). -/
theorem isGreatest_minCut_piStar (I : SchedulingInstance J) {U : Finset J}
    (hU : I.IsUpwardClosed U) {m : ℕ} (hm : 0 < m)
    (hFpos : m ≤ (I.posAvailable U).card) :
    IsGreatest {π : ℝ | 0 < π ∧ minRealCutBetween (flowCap I U m π) .srcA .sinkZ = (m : ℝ)}
      (piStar I U m hm) := by
  have hpos := piStar_pos I hU hm hFpos
  refine ⟨⟨hpos, (minRealCutBetween_eq_m_iff I hU hm hFpos hpos).mpr le_rfl⟩, ?_⟩
  rintro π ⟨hπpos, hπeq⟩
  exact (minRealCutBetween_eq_m_iff I hU hm hFpos hπpos).mp hπeq

/-- Existence of a second minimum-capacity cut `cutOfSubset S*` at `π = piStar` (`arXiv:2309.12031`,
Section 4, line 386). -/
theorem exists_second_minCut_at_piStar (I : SchedulingInstance J) {U : Finset J}
    (hU : I.IsUpwardClosed U) {m : ℕ} (hm : 0 < m)
    (hFpos : m ≤ (I.posAvailable U).card) :
    ∃ S : Finset J, IsUpwardClosedIn I U S ∧ (I.available U \ S).card < m ∧
      cutWeight (flowCap I U m (piStar I U m hm)) (cutOfSubset S) = (m : ℝ) := by
  obtain ⟨S, hS, hEq⟩ := exists_cutRatio_eq_piStar I U hm
  obtain ⟨hSup, hlt⟩ := mem_candidateCuts.mp hS
  refine ⟨S, hSup, hlt, ?_⟩
  rw [cutWeight_cutOfSubset I U S hSup m (piStar I U m hm)]
  have hpos := piStar_pos I hU hm hFpos
  have hden : 0 < (m : ℝ) - ((I.available U \ S).card : ℝ) := by
    have : ((I.available U \ S).card : ℝ) < (m : ℝ) := by exact_mod_cast hlt
    linarith
  have hratio : I.subsetWeight S / ((m : ℝ) - ((I.available U \ S).card : ℝ)) =
      piStar I U m hm := by
    rw [← cutRatio_eq, hEq]
  have hw : I.subsetWeight S = piStar I U m hm * ((m : ℝ) - ((I.available U \ S).card : ℝ)) := by
    rw [← hratio, div_mul_cancel₀ _ hden.ne']
  rw [hw, mul_div_cancel_left₀ _ hpos.ne']
  ring

/-- A maximum `A`–`Z`-flow at `π = piStar` always exists and has value `m`. -/
theorem exists_maxFlow_at_piStar (I : SchedulingInstance J) {U : Finset J}
    (hU : I.IsUpwardClosed U) {m : ℕ} (hm : 0 < m)
    (hFpos : m ≤ (I.posAvailable U).card) :
    ∃ x : FlowNode J × FlowNode J → ℝ,
      IsFieldFlow (flowCap I U m (piStar I U m hm)) .srcA .sinkZ x ∧
      fieldNetOut x .srcA = (m : ℝ) := by
  have hpos := piStar_pos I hU hm hFpos
  have hst : (FlowNode.srcA : FlowNode J) ≠ .sinkZ := fun h => by cases h
  obtain ⟨x, hx, hval⟩ := exists_maxFieldFlow_eq_minCut (flowCap_nonneg I U m hpos) hst
  rw [(minRealCutBetween_eq_m_iff I hU hm hFpos hpos).mpr le_rfl] at hval
  exact ⟨x, hx, hval⟩

/-- **Equations (2), (3), (5) and active-job tightness** (`arXiv:2309.12031`, Section 4, lines
383–400): for any maximum `A`–`Z`-flow `x` at `π = piStar`, defining `R i = x (B, job i)` on
`F(U)` (and `0` outside):
1. `∑ i ∈ F(U), R i = m` (full capacity, `eq:full_capacity`),
2. `∑ j ∈ U, x (job j, Z) = m`,
3. `∀ j ∈ U, x (job j, Z) ≤ w_j / π_t` (`ineq:flow_weight`),
4. `∀ j ∈ A(U, R), x (job j, Z) = w_j / π_t` (tightness on active jobs),
5. `w(A(U, R)) ≤ π_t * m` (`ineq:weighted_delay_ALG`). -/
theorem maxFlow_at_piStar_properties (I : SchedulingInstance J) {U : Finset J}
    (hU : I.IsUpwardClosed U) {m : ℕ} (hm : 0 < m)
    (hFpos : m ≤ (I.posAvailable U).card)
    {x : FlowNode J × FlowNode J → ℝ}
    (hx : IsFieldFlow (flowCap I U m (piStar I U m hm)) .srcA .sinkZ x)
    (hval : fieldNetOut x .srcA = (m : ℝ)) :
    let π := piStar I U m hm
    let R : J → ℝ := fun i => if i ∈ I.available U then x (.midB, .job i) else 0
    (∀ i ∈ I.available U, 0 ≤ R i ∧ R i ≤ 1) ∧
    (∑ i ∈ I.available U, R i = (m : ℝ)) ∧
    (∑ j ∈ U, x (.job j, .sinkZ) = (m : ℝ)) ∧
    (∀ j ∈ U, x (.job j, .sinkZ) ≤ I.w j / π) ∧
    (∀ j ∈ activeSet I U R, x (.job j, .sinkZ) = I.w j / π) ∧
    I.subsetWeight (activeSet I U R) ≤ π * (m : ℝ) := by
  classical
  set π := piStar I U m hm
  set R : J → ℝ := fun i => if i ∈ I.available U then x (.midB, .job i) else 0
  have hπpos : 0 < π := piStar_pos I hU hm hFpos
  have hzero_nonarc : ∀ u v, ¬ IsFlowArc I U u v → x (u, v) = 0 := fun u v h =>
    le_antisymm ((hx.le_cap u v).trans_eq (flowCap_eq_zero_of_not_arc I U m π h)) (hx.nonneg u v)
  have hxAB : x (.srcA, .midB) = (m : ℝ) := by
    have hcutA := cutWeight_singleton_srcA I U m π
    have hsat := (maxFieldFlow_saturated_across_cut hx (X := {.srcA}) (by simp) (by simp)
      (hval.trans hcutA.symm)).1
    simpa [flowCap] using hsat .srcA (by simp) .midB (by simp)
  have hsumB : ∑ i ∈ I.available U, R i = (m : ℝ) := by
    have hcons := hx.conservation .midB (fun h => by cases h) (fun h => by cases h)
    have hin : ∑ u : FlowNode J, x (u, .midB) = x (.srcA, .midB) := by
      rw [Finset.sum_eq_single .srcA]
      · intro u _ hne
        exact hzero_nonarc u .midB (by cases u <;> simp [IsFlowArc] at hne ⊢)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hout : ∑ v : FlowNode J, x (.midB, v) = ∑ i ∈ I.available U, R i := by
      rw [← Finset.sum_subset (Finset.subset_univ ((I.available U).image .job))]
      · rw [Finset.sum_image (fun _ _ _ _ h => FlowNode.job.inj h)]
        exact Finset.sum_congr rfl fun i hi => by simp [R, hi]
      · intro v _ hv
        cases v with
        | job i =>
          have hi : i ∉ I.available U := fun hi => hv (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          exact hzero_nonarc .midB (.job i) (by simp [IsFlowArc, hi])
        | _ => exact hzero_nonarc .midB _ (by simp [IsFlowArc])
    rw [← hout, ← hcons, hin, hxAB]
  have hsumZ : ∑ j ∈ U, x (.job j, .sinkZ) = (m : ℝ) := by
    have hsub := hx.fieldNetOut_eq_sub (X := Finset.univ.erase .sinkZ) (by simp) (by simp)
    have hsdiff : Finset.univ \ Finset.univ.erase (.sinkZ : FlowNode J) = {.sinkZ} := by
      ext v; simp
    rw [hsdiff, hval] at hsub
    have hbwd : ∑ u ∈ Finset.univ.erase (.sinkZ : FlowNode J), ∑ v ∈ ({.sinkZ} : Finset _),
        x (v, u) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        rw [Finset.sum_singleton]
        exact hzero_nonarc .sinkZ u (by cases u <;> simp [IsFlowArc])
    rw [hbwd, sub_zero] at hsub
    have hfwd : ∑ u ∈ Finset.univ.erase (.sinkZ : FlowNode J), ∑ v ∈ ({.sinkZ} : Finset _),
        x (u, v) = ∑ j ∈ U, x (.job j, .sinkZ) := by
      simp only [Finset.sum_singleton]
      rw [← Finset.sum_subset (s₁ := U.image .job)
        (by intro v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; simp)]
      · exact Finset.sum_image (fun _ _ _ _ h => FlowNode.job.inj h)
      · intro u _ hu
        cases u with
        | job j =>
          have hj : j ∉ U := fun hj => hu (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
          exact hzero_nonarc (.job j) .sinkZ (by simp [IsFlowArc, hj])
        | _ => exact hzero_nonarc _ .sinkZ (by simp [IsFlowArc])
    linarith
  obtain ⟨S, hSup, _, hcutS⟩ := exists_second_minCut_at_piStar I hU hm hFpos
  have hsatS := (maxFieldFlow_saturated_across_cut hx (srcA_mem_cutOfSubset S)
    (sinkZ_notMem_cutOfSubset S) (hval.trans hcutS.symm)).1
  have htight : ∀ j ∈ activeSet I U R, x (.job j, .sinkZ) = I.w j / π := by
    intro j hjA
    obtain ⟨hjU, i, hiF, hij, hRlt⟩ := mem_activeSet.mp hjA
    have hiS : i ∈ S := by
      by_contra hinotS
      have hsat_Bi := hsatS .midB (by simp [cutOfSubset]) (.job i)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [cutOfSubset, hinotS]⟩)
      rw [flowCap_midB_job I U m π hiF] at hsat_Bi
      have : R i = 1 := by simp [R, hiF, hsat_Bi]
      linarith
    have hjS : j ∈ S := hSup.mem_of_reachable hU hiS hij
    have hsat_jZ := hsatS (.job j) (by simp [cutOfSubset, hjS]) .sinkZ
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, sinkZ_notMem_cutOfSubset S⟩)
    rwa [flowCap_job_sinkZ I U m π hjU] at hsat_jZ
  have hbound_active : I.subsetWeight (activeSet I U R) ≤ π * (m : ℝ) := by
    have hAsub : activeSet I U R ⊆ U := fun j hj => (mem_activeSet.mp hj).1
    calc I.subsetWeight (activeSet I U R)
        = ∑ j ∈ activeSet I U R, π * x (.job j, .sinkZ) := by
          rw [I.subsetWeight_eq_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [htight j hj, mul_div_cancel₀ _ hπpos.ne']
      _ = π * ∑ j ∈ activeSet I U R, x (.job j, .sinkZ) := (Finset.mul_sum _ _ _).symm
      _ ≤ π * ∑ j ∈ U, x (.job j, .sinkZ) := by
          refine mul_le_mul_of_nonneg_left ?_ hπpos.le
          exact Finset.sum_le_sum_of_subset_of_nonneg hAsub fun j _ _ => hx.nonneg (.job j) .sinkZ
      _ = π * (m : ℝ) := by rw [hsumZ]
  refine ⟨fun i hi => ?_, hsumB, hsumZ, fun j hj => ?_, htight, hbound_active⟩
  · simp only [R, hi, ↓reduceIte]
    exact ⟨hx.nonneg .midB (.job i), by
      have := hx.le_cap .midB (.job i)
      rwa [flowCap_midB_job I U m π hi] at this⟩
  · have := hx.le_cap (.job j) .sinkZ
    rwa [flowCap_job_sinkZ I U m π hj] at this

end NetworkCuts

end Papers.arxiv_2309_12031
