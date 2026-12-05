module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Nikki Levering, "Minimizing
   the externalities variance in a LCFS-PR $M/G/1$ queue under various constraints",
   arXiv:2308.08189v1, https://arxiv.org/abs/2308.08189. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08189.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB

/-!
# Problem Formulation, Variance Bounds, and Combinatorial Interpretations

Structural properties of `f` and its domains, supremum and infimum of the queueing externalities
variance over positive fixed-workload vectors, linear-programming epigraph reductions, discrete
characterization of `Υ`, and card-collection, triangular-lattice covering, and public-goods
interpretations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_08189.convexOn_univ_objF`, `Papers.arxiv_2308_08189.isCompact_lambdaSet`,
  `Papers.arxiv_2308_08189.exists_isMinOn_objF_lambdaSet`: convexity, compactness, existence.
* `Papers.arxiv_2308_08189.isLUB_varianceExternalities_positiveSimplexSet`,
  `Papers.arxiv_2308_08189.isGLB_varianceExternalities_positiveSimplexSet`: variance bounds.
* `Papers.arxiv_2308_08189.isMinOn_lpEpigraphSet_iff`,
  `Papers.arxiv_2308_08189.isMinOn_intervalLpEpigraphSet_iff`: LP epigraph equivalences.
* `Papers.arxiv_2308_08189.mem_upsilonSet_iff_of_pos`,
  `Papers.arxiv_2308_08189.mem_upsilonSet_iff_of_eq_zero`: structure of `Υ`.
* `Papers.arxiv_2308_08189.bijOn_cardIndicatorVec_upsilonSet`,
  `Papers.arxiv_2308_08189.stochasticCardVec_upsilonSet_and_objF`,
  `Papers.arxiv_2308_08189.card_coveredSites`,
  `Papers.arxiv_2308_08189.publicGoods_scaling_equivalences`: three problem interpretations.

## Source correspondence

* `main.tex` (`arXiv:2308.08189v1`, L323–L460):
  `\label{eq: mean}`–`\label{eq: lambda}`, `\label{opt: combinatorial}`, and
  `\label{subsec: covering}`.
-/

public section

namespace Papers.arxiv_2308_08189

/-! ### Structural Properties of Objectives and Feasible Domains (`main.tex`, L365–L376, L449) -/

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def pairShortfall {n : ℕ} (P : Finset (Fin n × Fin n)) (x : ℝ)
    (v : Fin n → ℝ) : ℝ := ∑ p ∈ P, max (x - ∑ i ∈ Finset.Icc p.1 p.2, v i) 0

private def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p ↦ p.1 ≤ p.2

private def strictUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2

private lemma objF_eq_pairShortfall {n : ℕ} (x : ℝ) (v : Fin n → ℝ) :
    objF x v = pairShortfall (upperPairs n) x v := by
  rw [objF_apply, pairShortfall, upperPairs, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only; rw [← Finset.sum_filter]; congr 1; ext; simp

private lemma strictShortfallSum_eq_pairShortfall {n : ℕ} (x : ℝ) (v : Fin n → ℝ) :
    strictShortfallSum x v = pairShortfall (strictUpperPairs n) x v := by
  rw [strictShortfallSum_apply, pairShortfall, strictUpperPairs, Finset.sum_filter,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only; rw [← Finset.sum_filter]; congr 1; ext; simp

private lemma continuous_pairShortfall {n : ℕ} (P : Finset (Fin n × Fin n)) (x : ℝ) :
    Continuous (pairShortfall P x) :=
  continuous_sum_finset fun _ _ ↦
    (continuous_const.sub (continuous_sum_finset fun i _ ↦ continuous_apply i)).max
      continuous_const

private lemma convexOn_univ_pairShortfall {n : ℕ} (P : Finset (Fin n × Fin n)) (x : ℝ) :
    ConvexOn ℝ Set.univ (pairShortfall P x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [pairShortfall, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [show x - ∑ i ∈ Finset.Icc p.1 p.2, (a * u i + b * v i) =
      a * (x - ∑ i ∈ Finset.Icc p.1 p.2, u i) + b * (x - ∑ i ∈ Finset.Icc p.1 p.2, v i) by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linear_combination -x * hab]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

private lemma convex_comb_le {a b u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u ≤ w) (hv : v ≤ w) : a * u + b * v ≤ w :=
  (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans_eq
    (by rw [← add_mul, hab, one_mul])

/-- Nonnegativity of `strictShortfallSum x v`. -/
theorem strictShortfallSum_nonneg {n : ℕ} (x : ℝ) (v : Fin n → ℝ) : 0 ≤ strictShortfallSum x v :=
  strictShortfallSum_eq_pairShortfall x v ▸ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Nonnegativity of `objF x v`. -/
theorem objF_nonneg {n : ℕ} (x : ℝ) (v : Fin n → ℝ) : 0 ≤ objF x v :=
  objF_eq_pairShortfall x v ▸ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Continuity of `objF x` on `ℝⁿ`. -/
theorem continuous_objF {n : ℕ} (x : ℝ) : Continuous (objF (n := n) x) := by
  simpa only [funext (objF_eq_pairShortfall x)] using continuous_pairShortfall (upperPairs n) x

/-- Continuity of `strictShortfallSum x` on `ℝⁿ`. -/
theorem continuous_strictShortfallSum {n : ℕ} (x : ℝ) :
    Continuous (strictShortfallSum (n := n) x) := by
  simpa only [funext (strictShortfallSum_eq_pairShortfall x)] using
    continuous_pairShortfall (strictUpperPairs n) x

/-- Global convexity of `objF x` on `ℝⁿ`. -/
theorem convexOn_univ_objF {n : ℕ} (x : ℝ) : ConvexOn ℝ Set.univ (objF (n := n) x) := by
  simpa only [funext (objF_eq_pairShortfall x)] using convexOn_univ_pairShortfall (upperPairs n) x

private lemma convexOn_univ_strictShortfallSum {n : ℕ} (x : ℝ) :
    ConvexOn ℝ Set.univ (strictShortfallSum (n := n) x) := by
  simpa only [funext (strictShortfallSum_eq_pairShortfall x)] using
    convexOn_univ_pairShortfall (strictUpperPairs n) x

/-- Convexity of the continuous budget domain `lambdaSet n w`. -/
theorem convex_lambdaSet (n : ℕ) (w : ℝ) : Convex ℝ (lambdaSet n w) :=
  fun u hu v hv a b ha hb hab ↦ by
    simp only [mem_lambdaSet_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)),
      convex_comb_le ha hb hab hu.2 hv.2⟩

/-- Convexity of `objF x` on `lambdaSet n w`. -/
theorem convexOn_lambdaSet_objF {n : ℕ} (x w : ℝ) :
    ConvexOn ℝ (lambdaSet n w) (objF (n := n) x) :=
  (convexOn_univ_objF x).subset (Set.subset_univ _) (convex_lambdaSet n w)

/-- Convexity of the fixed-sum simplex `simplexSet n w`. -/
theorem convex_simplexSet (n : ℕ) (w : ℝ) : Convex ℝ (simplexSet n w) :=
  fun u hu v hv a b ha hb hab ↦ by
    simp only [mem_simplexSet_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.2, hv.2, ← add_mul, hab,
      one_mul]
    exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), rfl⟩

/-- Convexity of the box-constrained budget domain `boxLambdaSet n x w`. -/
theorem convex_boxLambdaSet (n : ℕ) (x w : ℝ) : Convex ℝ (boxLambdaSet n x w) :=
  fun u hu v hv a b ha hb hab ↦ by
    simp only [mem_boxLambdaSet_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hu.1 i).1) (mul_nonneg hb (hv.1 i).1),
      convex_comb_le ha hb hab (hu.1 i).2 (hv.1 i).2⟩, convex_comb_le ha hb hab hu.2 hv.2⟩

/-- The zero vector belongs to `lambdaSet n w` whenever `0 ≤ w`. -/
theorem zero_mem_lambdaSet {n : ℕ} {w : ℝ} (hw : 0 ≤ w) : (0 : Fin n → ℝ) ∈ lambdaSet n w := by
  simp [hw]

/-- Uniform vector `(w / n, …, w / n)` in `positiveSimplexSet n w` (`1 ≤ n`, `0 < w`). -/
theorem uniformVec_mem_positiveSimplexSet {n : ℕ} {w : ℝ} (hn : 1 ≤ n) (hw : 0 < w) :
    (fun _ : Fin n ↦ w / (n : ℝ)) ∈ positiveSimplexSet n w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact mem_positiveSimplexSet_iff.mpr ⟨fun _ ↦ div_pos hw hn_pos,
    by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']⟩

/-- Nonemptiness of `positiveSimplexSet n w` for `1 ≤ n` and `0 < w`. -/
theorem nonempty_positiveSimplexSet {n : ℕ} {w : ℝ} (hn : 1 ≤ n) (hw : 0 < w) :
    (positiveSimplexSet n w).Nonempty := ⟨_, uniformVec_mem_positiveSimplexSet hn hw⟩

/-- Compactness of the continuous budget domain `lambdaSet n w`. -/
theorem isCompact_lambdaSet (n : ℕ) (w : ℝ) : IsCompact (lambdaSet n w) := by
  have hclosed : IsClosed (lambdaSet n w) := by
    rw [lambdaSet_def]
    change IsClosed ({v : Fin n → ℝ | ∀ i, 0 ≤ v i} ∩ {v : Fin n → ℝ | ∑ i, v i ≤ w})
    refine IsClosed.inter ?_
      (isClosed_le (continuous_sum_finset fun i _ ↦ continuous_apply i) continuous_const)
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := 0) (b := w)) hclosed fun v hv i _ ↦ ?_
  rw [mem_lambdaSet_iff] at hv
  exact ⟨hv.1 i, le_trans (Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ i)) hv.2⟩

/-- Existence of a global minimizer of `objF x` on `lambdaSet n w` when `0 ≤ w`. -/
theorem exists_isMinOn_objF_lambdaSet {n : ℕ} {w : ℝ} (x : ℝ) (hw : 0 ≤ w) :
    ∃ vStar ∈ lambdaSet n w, IsMinOn (objF x) (lambdaSet n w) vStar :=
  (isCompact_lambdaSet n w).exists_isMinOn ⟨0, zero_mem_lambdaSet hw⟩
    (continuous_objF x).continuousOn

/-- Coordinatewise antitonicity of `objF x` under `∀ i, v i ≤ u i`. -/
theorem objF_antitone {n : ℕ} (x : ℝ) {u v : Fin n → ℝ} (huv : ∀ i, v i ≤ u i) :
    objF x u ≤ objF x v := by
  rw [objF_eq_pairShortfall, objF_eq_pairShortfall]
  exact Finset.sum_le_sum fun _ _ ↦
    max_le_max_right 0 (sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ huv i) x)

/-- Coordinatewise antitonicity of `strictShortfallSum x` under `∀ i, v i ≤ u i`. -/
theorem strictShortfallSum_antitone {n : ℕ} (x : ℝ) {u v : Fin n → ℝ} (huv : ∀ i, v i ≤ u i) :
    strictShortfallSum x u ≤ strictShortfallSum x v := by
  rw [strictShortfallSum_eq_pairShortfall, strictShortfallSum_eq_pairShortfall]
  exact Finset.sum_le_sum fun _ _ ↦
    max_le_max_right 0 (sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ huv i) x)

private lemma pairShortfall_rev {n : ℕ} {P : Finset (Fin n × Fin n)}
    (hP : ∀ p : Fin n × Fin n, p ∈ P ↔ (p.2.rev, p.1.rev) ∈ P) (x : ℝ) (v : Fin n → ℝ) :
    pairShortfall P x (fun i : Fin n ↦ v i.rev) = pairShortfall P x v := by
  refine Finset.sum_bij (fun p _ ↦ (p.2.rev, p.1.rev)) (fun p hp ↦ (hP p).mp hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Fin.rev_injective (Prod.mk.inj h).2)
      (Fin.rev_injective (Prod.mk.inj h).1))
    (fun ⟨k, l⟩ hkl ↦ ⟨(l.rev, k.rev), (hP (l.rev, k.rev)).mpr (by simpa [Fin.rev_rev] using hkl),
      Prod.ext (Fin.rev_rev k) (Fin.rev_rev l)⟩) fun ⟨k, l⟩ _ ↦ ?_
  dsimp only; refine congrArg (max · 0) (congrArg (x - ·) (Finset.sum_bij (fun i _ ↦ i.rev)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)))
  · rw [Finset.mem_Icc] at hi ⊢; exact ⟨Fin.rev_le_rev.mpr hi.2, Fin.rev_le_rev.mpr hi.1⟩
  · rw [Finset.mem_Icc] at hj
    exact ⟨j.rev, Finset.mem_Icc.mpr ⟨Fin.le_rev_iff.mpr hj.2, Fin.rev_le_iff.mpr hj.1⟩,
      Fin.rev_rev j⟩

/-- Order-reversal invariance of `objF x`. -/
theorem objF_rev {n : ℕ} (x : ℝ) (v : Fin n → ℝ) :
    objF x (fun i : Fin n ↦ v i.rev) = objF x v := by
  rw [objF_eq_pairShortfall, objF_eq_pairShortfall]
  exact pairShortfall_rev (fun _ ↦ by simp [upperPairs, Fin.rev_le_rev]) x v

/-- Order-reversal invariance of `strictShortfallSum x`. -/
theorem strictShortfallSum_rev {n : ℕ} (x : ℝ) (v : Fin n → ℝ) :
    strictShortfallSum x (fun i : Fin n ↦ v i.rev) = strictShortfallSum x v := by
  rw [strictShortfallSum_eq_pairShortfall, strictShortfallSum_eq_pairShortfall]
  refine pairShortfall_rev (fun p ↦ ?_) x v
  simp only [strictUpperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    lt_iff_le_and_ne, Fin.rev_le_rev, ne_comm]
  exact and_congr_right fun _ ↦ not_congr Fin.rev_inj.symm

/-- Nonnegative homogeneity `objF (c * x) (c • v) = c * objF x v` (`0 ≤ c`). -/
theorem objF_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : ℝ) (v : Fin n → ℝ) :
    objF (c * x) (c • v) = c * objF x v := by
  simp only [objF_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum, ← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero]

/-- For `0 ≤ x` and `n x ≤ w`, `(x, …, x)` lies in `lambdaSet n w` with minimum `objF` `0`. -/
theorem isMinOn_objF_const_of_mul_le {n : ℕ} {x w : ℝ} (hx : 0 ≤ x) (hw : (n : ℝ) * x ≤ w) :
    (fun _ : Fin n ↦ x) ∈ lambdaSet n w ∧ objF x (fun _ : Fin n ↦ x) = 0 ∧
      IsMinOn (objF x) (lambdaSet n w) (fun _ : Fin n ↦ x) := by
  have hval : objF x (fun _ : Fin n ↦ x) = 0 := by
    rw [objF_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦
      max_eq_right (sub_nonpos.mpr ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact le_mul_of_one_le_left hx (Nat.one_le_cast.mpr
      (Finset.card_pos.mpr ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, Finset.mem_Ici.mp hl⟩⟩))
  exact ⟨mem_lambdaSet_iff.mpr ⟨fun _ ↦ hx, by simpa using hw⟩, hval,
    fun v _ ↦ show objF x (fun _ ↦ x) ≤ objF x v from hval ▸ objF_nonneg x v⟩

/-! ### Queueing Externalities Variance Supremum and Infimum (`main.tex`, L332–L376) -/

/-- Positivity of `expectedExternalities lam mu1 n x` (`1 ≤ n`, `0 < x`, `lam * mu1 < 1`). -/
theorem expectedExternalities_pos {lam mu1 : ℝ} {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : 0 < x)
    (hrho : lam * mu1 < 1) : 0 < expectedExternalities lam mu1 n x :=
  expectedExternalities_apply lam mu1 n x ▸
    div_pos (mul_pos (Nat.cast_pos.mpr hn) hx) (sub_pos.mpr hrho)

/-- Left boundary workload vector `(w, 0, …, 0)` concentrating mass `w` at the first customer. -/
noncomputable def leftBoundaryVec (n : ℕ) (hn : 1 ≤ n) (w : ℝ) : Fin n → ℝ := Pi.single ⟨0, hn⟩ w

@[simp]
theorem leftBoundaryVec_apply (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    leftBoundaryVec n hn w = Pi.single ⟨0, hn⟩ w := by rfl

/-- Right boundary workload vector `(0, …, 0, w)` concentrating mass `w` at the last customer. -/
noncomputable def rightBoundaryVec (n : ℕ) (hn : 1 ≤ n) (w : ℝ) : Fin n → ℝ :=
  Pi.single ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ w

@[simp]
theorem rightBoundaryVec_apply (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    rightBoundaryVec n hn w = Pi.single ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ w := by rfl

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k :=
  (Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩).trans
    (Finset.card_range k)

private lemma card_strictUpper_and_upperPairs (n : ℕ) :
    (strictUpperPairs n).card = n * (n - 1) / 2 ∧ (upperPairs n).card = n * (n + 1) / 2 := by
  set L := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p ↦ p.2 < p.1
  set D := (Finset.univ : Finset (Fin n)).image fun k ↦ (k, k)
  have hswap : L.card = (strictUpperPairs n).card := Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by simpa [L, strictUpperPairs] using hp) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨p.swap, by simpa [L, strictUpperPairs] using hp, Prod.swap_swap p⟩)
  have hD : D.card = n := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_fin]
  have hUD : upperPairs n = strictUpperPairs n ∪ D := by
    ext ⟨k, l⟩; simp [upperPairs, strictUpperPairs, D, le_iff_lt_or_eq]
  have hdisjUD : Disjoint (strictUpperPairs n) D := Finset.disjoint_left.mpr fun ⟨k, l⟩ h1 h2 ↦ by
    simp only [strictUpperPairs, D, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨j, _, rfl, rfl⟩; exact lt_irrefl j h1.2
  have hcardU : (upperPairs n).card = (strictUpperPairs n).card + n := by
    rw [hUD, Finset.card_union_of_disjoint hdisjUD, hD]
  have huniv : (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ = upperPairs n ∪ L := by
    ext ⟨k, l⟩; simp [upperPairs, L, le_or_gt]
  have hdisjUL : Disjoint (upperPairs n) L := Finset.disjoint_left.mpr fun ⟨k, l⟩ h1 h2 ↦ by
    simp only [upperPairs, L, Finset.mem_filter] at h1 h2; exact not_lt_of_ge h1.2 h2.2
  have htot : n * n = ((strictUpperPairs n).card + n) + (strictUpperPairs n).card := by
    have h := congrArg Finset.card huniv
    simpa [Finset.card_union_of_disjoint hdisjUL, hcardU, hswap] using h
  have h2S : (strictUpperPairs n).card * 2 = n * (n - 1) := by
    rcases n with _ | m; · omega
    simp only [Nat.add_sub_cancel]; have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega
  have h2U : (upperPairs n).card * 2 = n * (n + 1) := by
    have : n * n + n = n * (n + 1) := by ring
    omega
  exact ⟨by rw [← h2S, Nat.mul_div_cancel _ zero_lt_two],
    by rw [← h2U, Nat.mul_div_cancel _ zero_lt_two]⟩

private lemma card_intervals_containing {n : ℕ} (j : Fin n) :
    ((upperPairs n).filter fun p ↦ j ∈ Finset.Icc p.1 p.2).card = (j.1 + 1) * (n - j.1) := by
  have heq : ((upperPairs n).filter fun p ↦ j ∈ Finset.Icc p.1 p.2) =
      Finset.Iic j ×ˢ Finset.Ici j := by
    ext ⟨k, l⟩; simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_Icc, Finset.mem_Iic, Finset.mem_Ici]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans h.1 h.2, h⟩⟩
  have hsdiff : Finset.Ici j = Finset.univ \ Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1) := by
    ext; simp
  rw [heq, Finset.card_product, show Finset.Iic j =
      Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1 + 1) by ext; simp, card_filter_val_lt j.2,
    hsdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, card_filter_val_lt j.2.le]

private lemma pairShortfall_single {n : ℕ} (P : Finset (Fin n × Fin n)) {x : ℝ} (hx : 0 ≤ x)
    (j : Fin n) (w : ℝ) : pairShortfall P x (Pi.single j w) =
      (P.card : ℝ) * x - ((P.filter fun p ↦ j ∈ Finset.Icc p.1 p.2).card : ℝ) * min x w := by
  have hterm : ∀ p : Fin n × Fin n,
      max (x - ∑ i ∈ Finset.Icc p.1 p.2, (Pi.single j w : Fin n → ℝ) i) 0 =
        x - if j ∈ Finset.Icc p.1 p.2 then min x w else 0 := fun p ↦ by
    by_cases hj : j ∈ Finset.Icc p.1 p.2
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hij w)
        (fun h ↦ absurd hj h), Pi.single_eq_same]; simp only [hj, ↓reduceIte]
      rcases le_total w x with hwx | hxw
      · rw [max_eq_left (sub_nonneg.mpr hwx), min_eq_right hwx]
      · rw [max_eq_right (sub_nonpos.mpr hxw), min_eq_left hxw, sub_self]
    · rw [Finset.sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
        (fun (h : i = j) ↦ hj (h ▸ hi)) w]; simp [hj, max_eq_left hx]
  simp only [pairShortfall, hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_filter]

/-- Every coordinate `j : Fin n` participates in at least `n` contiguous intervals `[k, ℓ]`. -/
theorem intervals_containing_ge {n : ℕ} (j : Fin n) : n ≤ (j.1 + 1) * (n - j.1) := by
  have : (j.1 + 1) * (n - j.1) = j.1 * (n - 1 - j.1) + n := by
    rw [show n - j.1 = (n - 1 - j.1) + 1 by omega]; ring_nf; omega
  omega

/-- Closed-form evaluation of `objF x` at `Pi.single j w` (`0 ≤ x`). -/
theorem objF_single {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (j : Fin n) (w : ℝ) : objF x (Pi.single j w) =
    ((n * (n + 1) / 2 : ℕ) : ℝ) * x - (((j.1 + 1) * (n - j.1) : ℕ) : ℝ) * min x w := by
  rw [objF_eq_pairShortfall, pairShortfall_single _ hx, (card_strictUpper_and_upperPairs n).2,
    card_intervals_containing]

/-- Closed-form evaluation of `strictShortfallSum x` at `Pi.single j w` (`0 ≤ x`). -/
theorem strictShortfallSum_single {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (j : Fin n) (w : ℝ) :
    strictShortfallSum x (Pi.single j w) = ((n * (n - 1) / 2 : ℕ) : ℝ) * x -
      (((j.1 + 1) * (n - j.1) - 1 : ℕ) : ℝ) * min x w := by
  have herase : ((strictUpperPairs n).filter fun p ↦ j ∈ Finset.Icc p.1 p.2) =
      ((upperPairs n).filter fun p ↦ j ∈ Finset.Icc p.1 p.2).erase (j, j) := by
    ext ⟨k, l⟩; simp only [strictUpperPairs, upperPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_erase]
    exact ⟨fun ⟨hlt, h1, h2⟩ ↦
      ⟨fun h ↦ lt_irrefl _ (hlt.trans_eq ((Prod.mk.inj h).2.trans (Prod.mk.inj h).1.symm)),
        le_of_lt hlt, h1, h2⟩, fun ⟨hne, hle, h1, h2⟩ ↦ ⟨lt_of_le_of_ne hle fun hkl ↦ hne
          (let hkj := le_antisymm h1 (hkl ▸ h2); Prod.ext hkj (hkl.symm.trans hkj)), h1, h2⟩⟩
  rw [strictShortfallSum_eq_pairShortfall, pairShortfall_single _ hx,
    (card_strictUpper_and_upperPairs n).1, herase,
    Finset.card_erase_of_mem (by simp [upperPairs]), card_intervals_containing]

/-- Equality of `objF x` and `strictShortfallSum x` at the two boundary vectors (`0 ≤ x`). -/
theorem boundaryVec_values_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) (w : ℝ) :
    objF x (leftBoundaryVec n hn w) = objF x (rightBoundaryVec n hn w) ∧
      strictShortfallSum x (leftBoundaryVec n hn w) =
        strictShortfallSum x (rightBoundaryVec n hn w) := by
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n - (n - 1) = 1 := by omega
  exact ⟨by rw [leftBoundaryVec_apply, rightBoundaryVec_apply, objF_single hx, objF_single hx]
            simp [h1, h2],
    by rw [leftBoundaryVec_apply, rightBoundaryVec_apply, strictShortfallSum_single hx,
         strictShortfallSum_single hx]; simp [h1, h2]⟩

private lemma maxOn_simplex_of_convex_single {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {w : ℝ} (hw : 0 ≤ w) {u₀ : Fin n → ℝ}
    (hu₀0 : w = 0 → u₀ = 0) (hsing : ∀ j : Fin n, g (Pi.single j w) ≤ g u₀) :
    IsMaxOn g (simplexSet n w) u₀ := fun v hv ↦ by
  change g v ≤ g u₀; rw [mem_simplexSet_iff] at hv
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · rw [show v = 0 from funext fun i ↦ le_antisymm
      (le_trans (Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ i)) hv.2.le) (hv.1 i),
      hu₀0 rfl]
  · have hv_eq : v = ∑ j : Fin n, (v j / w) • Pi.single j w := by
      ext i; simp [Finset.sum_apply, Pi.single_apply, div_mul_cancel₀ _ hw_pos.ne']
    have hw_sum : ∑ j : Fin n, v j / w = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hv.2, mul_inv_cancel₀ hw_pos.ne']
    have hj := hg.map_sum_le (t := Finset.univ) (w := fun j ↦ v j / w)
      (p := fun j ↦ Pi.single j w) (fun j _ ↦ div_nonneg (hv.1 j) hw_pos.le) hw_sum
      (fun _ _ ↦ trivial)
    rw [← hv_eq] at hj
    exact hj.trans ((Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hsing j) (div_nonneg (hv.1 j) hw_pos.le)).trans_eq
      (by rw [← Finset.sum_mul, hw_sum, one_mul]))

/-- Both boundary vectors belong to `simplexSet n w` and maximize `objF x` and
`strictShortfallSum x` over `simplexSet n w` (`1 ≤ n`, `0 ≤ x`, `0 ≤ w`). -/
theorem isMaxOn_simplexSet_leftBoundaryVec {n : ℕ} (hn : 1 ≤ n) {x w : ℝ} (hx : 0 ≤ x)
    (hw : 0 ≤ w) :
    leftBoundaryVec n hn w ∈ simplexSet n w ∧ rightBoundaryVec n hn w ∈ simplexSet n w ∧
      IsMaxOn (objF x) (simplexSet n w) (leftBoundaryVec n hn w) ∧
      IsMaxOn (objF x) (simplexSet n w) (rightBoundaryVec n hn w) ∧
      IsMaxOn (strictShortfallSum x) (simplexSet n w) (leftBoundaryVec n hn w) ∧
      IsMaxOn (strictShortfallSum x) (simplexSet n w) (rightBoundaryVec n hn w) := by
  have hsingle_mem : ∀ j : Fin n, Pi.single j w ∈ simplexSet n w := fun j ↦
    mem_simplexSet_iff.mpr ⟨fun i ↦ by by_cases h : i = j <;> simp [h, hw], by simp⟩
  have h0L : w = 0 → leftBoundaryVec n hn w = 0 := fun hw0 ↦ by simp [hw0]
  have hmaxF : IsMaxOn (objF x) (simplexSet n w) (leftBoundaryVec n hn w) :=
    maxOn_simplex_of_convex_single (convexOn_univ_objF x) hw h0L fun j ↦ by
      rw [leftBoundaryVec_apply, objF_single hx, objF_single hx]; simp only [zero_add, tsub_zero,
        one_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (intervals_containing_ge j)) (le_min hx hw)) _
  have hmaxS : IsMaxOn (strictShortfallSum x) (simplexSet n w) (leftBoundaryVec n hn w) :=
    maxOn_simplex_of_convex_single (convexOn_univ_strictShortfallSum x) hw h0L fun j ↦ by
      rw [leftBoundaryVec_apply, strictShortfallSum_single hx, strictShortfallSum_single hx]
      simp only [zero_add, tsub_zero, one_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le_sub_right (intervals_containing_ge j) 1)) (le_min hx hw)) _
  have hbeq := boundaryVec_values_eq hn hx w
  exact ⟨hsingle_mem _, hsingle_mem _, hmaxF,
    fun v hv ↦ (show objF x v ≤ _ from hmaxF hv).trans_eq hbeq.1, hmaxS,
    fun v hv ↦ (show strictShortfallSum x v ≤ _ from hmaxS hv).trans_eq hbeq.2⟩

private lemma le_of_continuous_forall_Ioo_le {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hM : ∀ t, 0 < t → t < 1 → g t ≤ M) : g 0 ≤ M := by
  by_contra hlt
  rcases Metric.continuousAt_iff.mp hg.continuousAt (g 0 - M)
    (sub_pos.mpr (lt_of_not_ge hlt)) with ⟨δ, hδ, hdist⟩
  set t := min (δ / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have hgt := hdist (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
                        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  rw [Real.dist_eq] at hgt
  linarith [abs_lt.mp hgt, hM t ht0 (lt_of_le_of_lt (min_le_right _ _) (by norm_num))]

private lemma line_mem_positiveSimplexSet {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w)
    {u : Fin n → ℝ} (hu : u ∈ simplexSet n w) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • u + t • (fun _ : Fin n ↦ w / (n : ℝ)) ∈ positiveSimplexSet n w := by
  rw [mem_simplexSet_iff] at hu; rw [mem_positiveSimplexSet_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun i ↦ add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1.le) (hu.1 i))
    (mul_pos ht0 (div_pos hw hn_pos)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']; ring

private lemma continuous_variance_line {n : ℕ} (lam mu1 mu2 x w : ℝ) (u : Fin n → ℝ) :
    Continuous (fun t : ℝ ↦
      varianceExternalities lam mu1 mu2 x ((1 - t) • u + t • (fun _ : Fin n ↦ w / (n : ℝ)))) := by
  rw [varianceExternalities_def]
  exact continuous_const.mul (continuous_const.add (continuous_const.mul
    ((continuous_strictShortfallSum x).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))))

/-- For `1 ≤ n`, `0 < lam`, `0 < mu2`, `lam * mu1 < 1`, `0 < x`, and `0 < w`, `leftBoundaryVec`
(sharing the variance of `rightBoundaryVec`) maximizes `varianceExternalities` on `simplexSet n w`
and attains its supremum over `positiveSimplexSet n w`. -/
theorem isLUB_varianceExternalities_positiveSimplexSet {n : ℕ} (hn : 1 ≤ n)
    {lam mu1 mu2 x w : ℝ} (hlam : 0 < lam) (hmu2 : 0 < mu2) (hrho : lam * mu1 < 1)
    (hx : 0 < x) (hw : 0 < w) :
    IsMaxOn (varianceExternalities lam mu1 mu2 x) (simplexSet n w) (leftBoundaryVec n hn w) ∧
      IsLUB (varianceExternalities lam mu1 mu2 x '' positiveSimplexSet n w)
        (varianceExternalities lam mu1 mu2 x (leftBoundaryVec n hn w)) ∧
      varianceExternalities lam mu1 mu2 x (leftBoundaryVec n hn w) =
        varianceExternalities lam mu1 mu2 x (rightBoundaryVec n hn w) := by
  have hcoef : 0 < lam * mu2 / (1 - lam * mu1) ^ 3 :=
    div_pos (mul_pos hlam hmu2) (pow_pos (sub_pos.mpr hrho) 3)
  have hmax := isMaxOn_simplexSet_leftBoundaryVec hn hx.le hw.le
  have hmaxV : IsMaxOn (varianceExternalities lam mu1 mu2 x) (simplexSet n w)
      (leftBoundaryVec n hn w) := fun v hv ↦ by
    change varianceExternalities lam mu1 mu2 x v ≤ _
    have hle : strictShortfallSum x v ≤ strictShortfallSum x (leftBoundaryVec n hn w) :=
      hmax.2.2.2.2.1 hv
    simp only [varianceExternalities_apply]
    exact mul_le_mul_of_nonneg_left (by linarith) hcoef.le
  refine ⟨hmaxV, ⟨?_, fun M hM ↦ ?_⟩,
    by simp only [varianceExternalities_apply, (boundaryVec_values_eq hn hx.le w).2]⟩
  · rintro _ ⟨v, hv, rfl⟩; rw [mem_positiveSimplexSet_iff] at hv
    exact hmaxV (mem_simplexSet_iff.mpr ⟨fun i ↦ (hv.1 i).le, hv.2⟩)
  · simpa using le_of_continuous_forall_Ioo_le
      (continuous_variance_line lam mu1 mu2 x w (leftBoundaryVec n hn w)) fun t ht0 ht1 ↦
        hM ⟨_, line_mem_positiveSimplexSet hn hw hmax.1 ht0 ht1, rfl⟩

/-- Clamping every coordinate at `x` leaves each shortfall term unchanged (`0 ≤ x`, `0 ≤ v`). -/
theorem shortfallTerm_min_eq {n : ℕ} {x : ℝ} (hx : 0 ≤ x) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    (s : Finset (Fin n)) : max (x - ∑ i ∈ s, min (v i) x) 0 = max (x - ∑ i ∈ s, v i) 0 := by
  by_cases hge : ∃ j ∈ s, x ≤ v j
  · rcases hge with ⟨j, hjs, hjx⟩
    rw [max_eq_right (sub_nonpos.mpr ((min_eq_right hjx).symm.trans_le
      (Finset.single_le_sum (fun i _ ↦ le_min (hv i) hx) hjs))),
      max_eq_right (sub_nonpos.mpr (le_trans hjx (Finset.single_le_sum (fun i _ ↦ hv i) hjs)))]
  · push Not at hge; rw [Finset.sum_congr rfl fun i hi ↦ min_eq_left (hge i hi).le]

/-- Clamping `v ↦ fun i ↦ min (v i) x` preserves `objF x` and `strictShortfallSum x` (`0 ≤ x`,
`0 ≤ v`). -/
theorem objF_clamp_eq {n : ℕ} {x : ℝ} (hx : 0 ≤ x) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    objF x (fun i ↦ min (v i) x) = objF x v ∧
      strictShortfallSum x (fun i ↦ min (v i) x) = strictShortfallSum x v :=
  ⟨by simp only [objF_apply]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      shortfallTerm_min_eq hx hv (Finset.Icc k l),
   by simp only [strictShortfallSum_apply]; exact Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ shortfallTerm_min_eq hx hv (Finset.Icc k l)⟩

/-- Clamping maps `lambdaSet n w` into `boxLambdaSet n x w` (`0 ≤ x`). -/
theorem clamp_mem_boxLambdaSet {n : ℕ} {x w : ℝ} (hx : 0 ≤ x) {v : Fin n → ℝ}
    (hv : v ∈ lambdaSet n w) : (fun i ↦ min (v i) x) ∈ boxLambdaSet n x w := by
  rw [mem_lambdaSet_iff] at hv
  exact mem_boxLambdaSet_iff.mpr ⟨fun i ↦ ⟨le_min (hv.1 i) hx, min_le_right _ _⟩,
    le_trans (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _) hv.2⟩

/-- Every vector in `boxLambdaSet n x w` can be increased coordinatewise into
`simplexSet n w ∩ boxLambdaSet n x w` whenever `w ≤ n x`. -/
theorem exists_ge_mem_simplex_inter_boxLambdaSet {n : ℕ} {x w : ℝ} (hwn : w ≤ (n : ℝ) * x)
    {u : Fin n → ℝ} (hu : u ∈ boxLambdaSet n x w) :
    ∃ u' ∈ simplexSet n w ∩ boxLambdaSet n x w, ∀ i, u i ≤ u' i := by
  rw [mem_boxLambdaSet_iff] at hu
  rcases eq_or_lt_of_le (le_trans hu.2 hwn) with hsum_eq | hsum_lt
  · exact ⟨u, ⟨mem_simplexSet_iff.mpr ⟨fun i ↦ (hu.1 i).1, le_antisymm hu.2 (hsum_eq ▸ hwn)⟩,
      mem_boxLambdaSet_iff.mpr hu⟩, fun _ ↦ le_rfl⟩
  · set θ := (w - ∑ i, u i) / ((n : ℝ) * x - ∑ i, u i)
    have hden : 0 < (n : ℝ) * x - ∑ i, u i := sub_pos.mpr hsum_lt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hu.2) hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hwn _)
    have hsum_new : ∑ i : Fin n, (u i + θ * (x - u i)) = w := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, div_mul_cancel₀ _ hden.ne']; ring
    have hnonneg : ∀ i, 0 ≤ u i + θ * (x - u i) := fun i ↦
      add_nonneg (hu.1 i).1 (mul_nonneg hθ0 (sub_nonneg.mpr (hu.1 i).2))
    exact ⟨fun i ↦ u i + θ * (x - u i), ⟨mem_simplexSet_iff.mpr ⟨hnonneg, hsum_new⟩,
      mem_boxLambdaSet_iff.mpr ⟨fun i ↦ ⟨hnonneg i, by nlinarith [(hu.1 i).2, hθ1]⟩,
        hsum_new.le⟩⟩,
      fun i ↦ le_add_of_nonneg_right (mul_nonneg hθ0 (sub_nonneg.mpr (hu.1 i).2))⟩

/-- Exact affine decomposition `objF x v = (n x - w) + strictShortfallSum x v` on
`simplexSet n w ∩ boxLambdaSet n x w`. -/
theorem objF_eq_sub_add_strictShortfallSum {n : ℕ} {x w : ℝ} {v : Fin n → ℝ}
    (hv : v ∈ simplexSet n w ∩ boxLambdaSet n x w) :
    objF x v = ((n : ℝ) * x - w) + strictShortfallSum x v := by
  have hvs := mem_simplexSet_iff.mp hv.1; have hvb := mem_boxLambdaSet_iff.mp hv.2
  rw [objF_apply, strictShortfallSum_apply]
  have hrow : ∀ k : Fin n, ∑ l ∈ Finset.Ici k, max (x - ∑ i ∈ Finset.Icc k l, v i) 0 =
      (x - v k) + ∑ l ∈ Finset.Ioi k, max (x - ∑ i ∈ Finset.Icc k l, v i) 0 := fun k ↦ by
    rw [show Finset.Ici k = insert k (Finset.Ioi k) by
      ext l; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm),
      Finset.sum_insert (fun hk ↦ lt_irrefl k (Finset.mem_Ioi.mp hk)), Finset.Icc_self,
      Finset.sum_singleton, max_eq_left (sub_nonneg.mpr (hvb.1 k).2)]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, hvs.2]

/-- For `1 ≤ n`, `0 < lam`, `0 < mu2`, `lam * mu1 < 1`, `0 < x`, and `0 < w < n x`, the infimum of
`varianceExternalities` over `positiveSimplexSet n w` is given via any minimizer `vStar` of
`objF x` on `lambdaSet n w`. -/
theorem isGLB_varianceExternalities_positiveSimplexSet {n : ℕ} (hn : 1 ≤ n)
    {lam mu1 mu2 x w : ℝ} (hlam : 0 < lam) (hmu2 : 0 < mu2) (hrho : lam * mu1 < 1)
    (hx : 0 < x) (hw : 0 < w) (hwn : w < (n : ℝ) * x) {vStar : Fin n → ℝ}
    (hvStar_mem : vStar ∈ lambdaSet n w) (hvStar_min : IsMinOn (objF x) (lambdaSet n w) vStar) :
    IsGLB (varianceExternalities lam mu1 mu2 x '' positiveSimplexSet n w)
      (lam * mu2 / (1 - lam * mu1) ^ 3 *
        ((n : ℝ) * x + 2 * (objF x vStar - ((n : ℝ) * x - w)))) := by
  have hcoef : 0 < lam * mu2 / (1 - lam * mu1) ^ 3 :=
    div_pos (mul_pos hlam hmu2) (pow_pos (sub_pos.mpr hrho) 3)
  rcases exists_ge_mem_simplex_inter_boxLambdaSet hwn.le (clamp_mem_boxLambdaSet hx.le hvStar_mem)
    with ⟨uStar, huStar_mem, huStar_ge⟩
  have huStar_lam : uStar ∈ lambdaSet n w := mem_lambdaSet_iff.mpr
    ⟨(mem_simplexSet_iff.mp huStar_mem.1).1, (mem_simplexSet_iff.mp huStar_mem.1).2.le⟩
  have huStar_obj : objF x uStar = objF x vStar := le_antisymm
    ((objF_antitone x huStar_ge).trans_eq
      (objF_clamp_eq hx.le (mem_lambdaSet_iff.mp hvStar_mem).1).1)
    (show objF x vStar ≤ objF x uStar from hvStar_min huStar_lam)
  have huStar_strict : strictShortfallSum x uStar = objF x vStar - ((n : ℝ) * x - w) := by
    linarith [objF_eq_sub_add_strictShortfallSum huStar_mem, huStar_obj]
  rw [show lam * mu2 / (1 - lam * mu1) ^ 3 *
      ((n : ℝ) * x + 2 * (objF x vStar - ((n : ℝ) * x - w))) =
      varianceExternalities lam mu1 mu2 x uStar by
    simp only [varianceExternalities_apply, huStar_strict]]
  refine ⟨?_, fun L hL ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; rw [mem_positiveSimplexSet_iff] at hv
    rcases exists_ge_mem_simplex_inter_boxLambdaSet hwn.le (clamp_mem_boxLambdaSet hx.le
      (mem_lambdaSet_iff.mpr ⟨fun i ↦ (hv.1 i).le, hv.2.le⟩)) with ⟨v₂, hv₂_mem, hv₂_ge⟩
    have hmin₂ : objF x vStar ≤ objF x v₂ := hvStar_min
      (mem_lambdaSet_iff.mpr ⟨(mem_simplexSet_iff.mp hv₂_mem.1).1,
        (mem_simplexSet_iff.mp hv₂_mem.1).2.le⟩)
    have h1 : strictShortfallSum x v₂ ≤ strictShortfallSum x v :=
      (strictShortfallSum_antitone x hv₂_ge).trans_eq (objF_clamp_eq hx.le fun i ↦ (hv.1 i).le).2
    have h2 : strictShortfallSum x uStar ≤ strictShortfallSum x v₂ := by
      linarith [objF_eq_sub_add_strictShortfallSum hv₂_mem, hmin₂, huStar_strict]
    simp only [varianceExternalities_apply]
    exact mul_le_mul_of_nonneg_left (by linarith) hcoef.le
  · have hneg := le_of_continuous_forall_Ioo_le
      (continuous_variance_line lam mu1 mu2 x w uStar).neg fun t ht0 ht1 ↦
        neg_le_neg (hL ⟨_, line_mem_positiveSimplexSet hn hw huStar_mem.1 ht0 ht1, rfl⟩)
    simp only [Pi.neg_apply, sub_zero, one_smul, zero_smul, add_zero, neg_le_neg_iff] at hneg
    exact hneg

/-! ### Linear-Programming Epigraph Equivalence (`main.tex`, L452) -/

/-- Epigraph linear-programming feasible set for minimizing `objF x` over `lambdaSet n w`. -/
def lpEpigraphSet (n : ℕ) (x w : ℝ) : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
  {p | p.1 ∈ lambdaSet n w ∧
    ∀ k : Fin n, ∀ l ∈ Finset.Ici k, 0 ≤ p.2 k l ∧ x - ∑ i ∈ Finset.Icc k l, p.1 i ≤ p.2 k l}

@[simp]
theorem mem_lpEpigraphSet_iff {n : ℕ} {x w : ℝ} {p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)} :
    p ∈ lpEpigraphSet n x w ↔ p.1 ∈ lambdaSet n w ∧
      ∀ k : Fin n, ∀ l ∈ Finset.Ici k,
        0 ≤ p.2 k l ∧ x - ∑ i ∈ Finset.Icc k l, p.1 i ≤ p.2 k l := by rfl

/-- Interval linear-programming epigraph feasible set incorporating upper bounds `v_i ≤ x`. -/
def intervalLpEpigraphSet (n : ℕ) (x w : ℝ) : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
  {p | p.1 ∈ boxLambdaSet n x w ∧
    ∀ k : Fin n, ∀ l ∈ Finset.Ici k, 0 ≤ p.2 k l ∧ x - ∑ i ∈ Finset.Icc k l, p.1 i ≤ p.2 k l}

@[simp]
theorem mem_intervalLpEpigraphSet_iff {n : ℕ} {x w : ℝ}
    {p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)} :
    p ∈ intervalLpEpigraphSet n x w ↔ p.1 ∈ boxLambdaSet n x w ∧
      ∀ k : Fin n, ∀ l ∈ Finset.Ici k,
        0 ≤ p.2 k l ∧ x - ∑ i ∈ Finset.Icc k l, p.1 i ≤ p.2 k l := by rfl

/-- Linear objective `∑_{1 ≤ k ≤ ℓ ≤ n} t_{k, ℓ}` of the epigraph linear program. -/
def lpEpigraphObj {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) : ℝ :=
  ∑ k : Fin n, ∑ l ∈ Finset.Ici k, p.2 k l

@[simp]
theorem lpEpigraphObj_apply {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    lpEpigraphObj p = ∑ k : Fin n, ∑ l ∈ Finset.Ici k, p.2 k l := by rfl

private lemma epigraph_min_iff_base {n : ℕ} (D : Set (Fin n → ℝ)) (x : ℝ) {vStar : Fin n → ℝ}
    {tStar : Fin n → Fin n → ℝ} :
    (let E : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
      {p | p.1 ∈ D ∧ ∀ k : Fin n, ∀ l ∈ Finset.Ici k,
        0 ≤ p.2 k l ∧ x - ∑ i ∈ Finset.Icc k l, p.1 i ≤ p.2 k l}
    (vStar, tStar) ∈ E ∧ IsMinOn lpEpigraphObj E (vStar, tStar)) ↔
      vStar ∈ D ∧ IsMinOn (objF x) D vStar ∧
        ∀ k : Fin n, ∀ l ∈ Finset.Ici k,
          tStar k l = max (x - ∑ i ∈ Finset.Icc k l, vStar i) 0 := by
  dsimp only; constructor
  · rintro ⟨⟨hvD, ht_bd⟩, hmin⟩
    set tOpt : Fin n → Fin n → ℝ := fun k l ↦ max (x - ∑ i ∈ Finset.Icc k l, vStar i) 0
    have hle : ∀ k : Fin n, ∀ l ∈ Finset.Ici k, tOpt k l ≤ tStar k l := fun k l hl ↦
      max_le (ht_bd k l hl).2 (ht_bd k l hl).1
    have hopt_le : lpEpigraphObj (vStar, tStar) ≤ lpEpigraphObj (vStar, tOpt) :=
      hmin ⟨hvD, fun _ _ _ ↦ ⟨le_max_right _ _, le_max_left _ _⟩⟩
    have hrow_eq := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ Finset.sum_le_sum (hle k)).mp
      (le_antisymm (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum (hle k)) hopt_le)
    have ht_eq : ∀ k : Fin n, ∀ l ∈ Finset.Ici k, tStar k l = tOpt k l := fun k l hl ↦
      ((Finset.sum_eq_sum_iff_of_le (hle k)).mp (hrow_eq k (Finset.mem_univ k)) l hl).symm
    refine ⟨hvD, fun v hv ↦ ?_, ht_eq⟩; change objF x vStar ≤ objF x v
    have hv_le : lpEpigraphObj (vStar, tStar) ≤
        lpEpigraphObj (v, fun k l ↦ max (x - ∑ i ∈ Finset.Icc k l, v i) 0) :=
      hmin ⟨hv, fun _ _ _ ↦ ⟨le_max_right _ _, le_max_left _ _⟩⟩
    rwa [lpEpigraphObj_apply, Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl (ht_eq k),
      ← objF_apply, lpEpigraphObj_apply, ← objF_apply] at hv_le
  · rintro ⟨hvD, hv_min, ht_eq⟩
    refine ⟨⟨hvD, fun k l hl ↦ ?_⟩, fun p hp ↦ ?_⟩
    · dsimp only; rw [ht_eq k l hl]; exact ⟨le_max_right _ _, le_max_left _ _⟩
    · change lpEpigraphObj (vStar, tStar) ≤ lpEpigraphObj p
      rw [lpEpigraphObj_apply, Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl (ht_eq k),
        ← objF_apply, lpEpigraphObj_apply]
      exact (show objF x vStar ≤ objF x p.1 from hv_min hp.1).trans
        (by rw [objF_apply]; exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l hl ↦
          max_le (hp.2 k l hl).2 (hp.2 k l hl).1)

/-- Exact equivalence between minimizing `lpEpigraphObj` on `lpEpigraphSet n x w` and minimizing
`objF x` on `lambdaSet n w`. -/
theorem isMinOn_lpEpigraphSet_iff {n : ℕ} {x w : ℝ} {vStar : Fin n → ℝ}
    {tStar : Fin n → Fin n → ℝ} :
    ((vStar, tStar) ∈ lpEpigraphSet n x w ∧
        IsMinOn lpEpigraphObj (lpEpigraphSet n x w) (vStar, tStar)) ↔
      vStar ∈ lambdaSet n w ∧ IsMinOn (objF x) (lambdaSet n w) vStar ∧
        ∀ k : Fin n, ∀ l ∈ Finset.Ici k,
          tStar k l = max (x - ∑ i ∈ Finset.Icc k l, vStar i) 0 :=
  epigraph_min_iff_base (lambdaSet n w) x

/-- Exact equivalence between the interval linear program on `intervalLpEpigraphSet n x w` and
minimizing `objF x` on `lambdaSet n w` (`0 ≤ x`). -/
theorem isMinOn_intervalLpEpigraphSet_iff {n : ℕ} {x w : ℝ} (hx : 0 ≤ x) {vStar : Fin n → ℝ}
    {tStar : Fin n → Fin n → ℝ} :
    ((vStar, tStar) ∈ intervalLpEpigraphSet n x w ∧
        IsMinOn lpEpigraphObj (intervalLpEpigraphSet n x w) (vStar, tStar)) ↔
      vStar ∈ boxLambdaSet n x w ∧ IsMinOn (objF x) (lambdaSet n w) vStar ∧
        ∀ k : Fin n, ∀ l ∈ Finset.Ici k,
          tStar k l = max (x - ∑ i ∈ Finset.Icc k l, vStar i) 0 := by
  rw [show intervalLpEpigraphSet n x w = {p | p.1 ∈ boxLambdaSet n x w ∧
    ∀ k : Fin n, ∀ l ∈ Finset.Ici k, 0 ≤ p.2 k l ∧ x - ∑ i ∈ Finset.Icc k l, p.1 i ≤ p.2 k l}
    by rfl, epigraph_min_iff_base]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun hmin v hv ↦ ?_, fun hmin v hv ↦
    hmin (mem_lambdaSet_iff.mpr ⟨fun i ↦ ((mem_boxLambdaSet_iff.mp hv).1 i).1,
      (mem_boxLambdaSet_iff.mp hv).2⟩)⟩
  change objF x vStar ≤ objF x v
  exact (show objF x vStar ≤ objF x (fun i ↦ min (v i) x) from
    hmin (clamp_mem_boxLambdaSet hx hv)).trans_eq (objF_clamp_eq hx (mem_lambdaSet_iff.mp hv).1).1

/-! ### Combinatorial Domain `Υ` Characterization (`main.tex`, L380–L385) -/

/-- Euclidean division identity `m x + r = w` relating `quotientM` and `remainderR`. -/
theorem quotientM_mul_add_remainderR (x w : ℝ) :
    (quotientM x w : ℝ) * x + remainderR x w = w := by
  simp only [quotientM_apply, remainderR_apply]; ring

/-- Nonnegativity of `remainderR x w` for `0 < x` and `0 ≤ w`. -/
theorem remainderR_nonneg {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) : 0 ≤ remainderR x w := by
  rw [remainderR_apply]
  have hle := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hw hx.le)) hx.le
  rw [div_mul_cancel₀ _ hx.ne'] at hle; linarith

/-- Strict upper bound `remainderR x w < x` for `0 < x`. -/
theorem remainderR_lt_self {x : ℝ} (hx : 0 < x) (w : ℝ) : remainderR x w < x := by
  rw [remainderR_apply]
  have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (w / x)) hx
  rw [div_mul_cancel₀ _ hx.ne'] at hlt; linarith

/-- Bound `quotientM x w < n` whenever `0 < x`, `0 ≤ w`, and `w < n x`. -/
theorem quotientM_lt_of_lt_mul {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w)
    (hwn : w < (n : ℝ) * x) : quotientM x w < n :=
  quotientM_apply x w ▸ (Nat.floor_lt (div_nonneg hw hx.le)).mpr ((div_lt_iff₀ hx).mpr hwn)

private lemma sum_eq_card_mul {n : ℕ} {v : Fin n → ℝ} {s : Finset (Fin n)} {c : ℝ}
    (hs : ∀ i ∈ s, v i = c) : ∑ i ∈ s, v i = (s.card : ℝ) * c := by
  rw [Finset.sum_congr rfl fun i hi ↦ hs i hi, Finset.sum_const, nsmul_eq_mul]

/-- Characterization of `upsilonSet n x w` when `0 < x` and `0 < remainderR x w`: vectors have
`m` entries equal to `x`, `1` entry equal to `r`, and all remaining entries `0`. -/
theorem mem_upsilonSet_iff_of_pos {n : ℕ} {x w : ℝ} (hx : 0 < x) (hr : 0 < remainderR x w)
    {v : Fin n → ℝ} :
    v ∈ upsilonSet n x w ↔
      (by classical exact (Finset.univ.filter fun i : Fin n ↦ v i = x).card) = quotientM x w ∧
        (by classical exact (Finset.univ.filter fun i : Fin n ↦ v i = remainderR x w).card) = 1 ∧
        (∀ i, v i = x ∨ v i = remainderR x w ∨ v i = 0) := by
  classical
  have hrx : remainderR x w < x := remainderR_lt_self hx w
  have hmw := quotientM_mul_add_remainderR x w
  set A := Finset.univ.filter fun i : Fin n ↦ v i = x
  set B := Finset.univ.filter fun i : Fin n ↦ v i = remainderR x w
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hsA : ∑ i ∈ A, v i = (A.card : ℝ) * x :=
    sum_eq_card_mul fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hsB : ∑ i ∈ B, v i = (B.card : ℝ) * remainderR x w :=
    sum_eq_card_mul fun _ hi ↦ (Finset.mem_filter.mp hi).2
  constructor
  · intro hv; rcases mem_upsilonSet_iff.mp hv with ⟨h0, hle, hAc, hB1⟩
    have hsplit : ∑ i ∈ Finset.univ \ (A ∪ B), v i + (∑ i ∈ A, v i + ∑ i ∈ B, v i) =
        ∑ i : Fin n, v i := by
      rw [← Finset.sum_union hdisj, Finset.sum_sdiff (Finset.subset_univ _)]
    have hBge : remainderR x w ≤ (B.card : ℝ) * remainderR x w :=
      le_mul_of_one_le_left hr.le (Nat.one_le_cast.mpr hB1)
    have hrest0 : 0 ≤ ∑ i ∈ Finset.univ \ (A ∪ B), v i := Finset.sum_nonneg fun i _ ↦ h0 i
    have hBeq : (B.card : ℝ) = 1 := mul_right_cancel₀ hr.ne' (by rw [hAc] at hsA; linarith)
    have hzero : ∀ i ∈ Finset.univ \ (A ∪ B), v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h0 i).mp
        (by rw [hAc] at hsA; rw [hBeq, one_mul] at hsB; linarith)
    refine ⟨hAc, by exact_mod_cast hBeq, fun i ↦ ?_⟩
    by_cases hiA : i ∈ A
    · exact Or.inl (Finset.mem_filter.mp hiA).2
    · exact if hiB : i ∈ B then Or.inr (Or.inl (Finset.mem_filter.mp hiB).2)
        else Or.inr (Or.inr (hzero i (by simp [hiA, hiB])))
  · rintro ⟨hAc, hBc, hvals⟩; rw [mem_upsilonSet_iff]
    have hrest : ∑ i ∈ Finset.univ \ (A ∪ B), v i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, not_or, A, B] at hi
      exact (hvals i).resolve_left hi.1 |>.resolve_left hi.2
    have hsum : ∑ i : Fin n, v i = w := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (A ∪ B)), Finset.sum_union hdisj, hrest, hsA,
        hsB, hAc, hBc, Nat.cast_one, one_mul, zero_add, hmw]
    exact ⟨fun i ↦ by rcases hvals i with h | h | h <;> linarith, hsum.le, hAc, hBc ▸ le_rfl⟩

/-- Characterization of `upsilonSet n x w` when `0 < x`, `0 ≤ w < n x`, and `remainderR x w = 0`:
vectors have `m` entries equal to `x` and all remaining `n - m ≥ 1` entries equal to `0`. -/
theorem mem_upsilonSet_iff_of_eq_zero {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w)
    (hwn : w < (n : ℝ) * x) (hr : remainderR x w = 0) {v : Fin n → ℝ} :
    v ∈ upsilonSet n x w ↔
      (by classical exact (Finset.univ.filter fun i : Fin n ↦ v i = x).card) = quotientM x w ∧
        (∀ i, v i = x ∨ v i = 0) := by
  classical
  have hm_lt : quotientM x w < n := quotientM_lt_of_lt_mul hx hw hwn
  have hmw : (quotientM x w : ℝ) * x = w := by linarith [quotientM_mul_add_remainderR x w]
  set A := Finset.univ.filter fun i : Fin n ↦ v i = x
  have hsA : ∑ i ∈ A, v i = (A.card : ℝ) * x :=
    sum_eq_card_mul fun _ hi ↦ (Finset.mem_filter.mp hi).2
  constructor
  · intro hv; rcases mem_upsilonSet_iff.mp hv with ⟨h0, hle, hAc, _⟩
    have hsplit := Finset.sum_sdiff (Finset.subset_univ A) (f := v)
    have hrest0 : 0 ≤ ∑ i ∈ Finset.univ \ A, v i := Finset.sum_nonneg fun i _ ↦ h0 i
    have hzero : ∀ i ∈ Finset.univ \ A, v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h0 i).mp (by rw [hAc, hmw] at hsA; linarith)
    exact ⟨hAc, fun i ↦ if hiA : i ∈ A then Or.inl (Finset.mem_filter.mp hiA).2
      else Or.inr (hzero i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩))⟩
  · rintro ⟨hAc, hvals⟩; rw [mem_upsilonSet_iff]
    have hsdiff : Finset.univ \ A = Finset.univ.filter (fun i : Fin n ↦ v i = 0) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, A]
      rcases hvals i with h | h <;> simp [h, hx.ne, hx.ne']
    have hsum : ∑ i : Fin n, v i = w := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A), hsdiff,
        Finset.sum_eq_zero fun _ hi ↦ (Finset.mem_filter.mp hi).2, zero_add, hsA, hAc, hmw]
    have hcard0 : 1 ≤ (Finset.univ.filter fun i : Fin n ↦ v i = remainderR x w).card := by
      rw [hr, ← hsdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hAc]; omega
    exact ⟨fun i ↦ by rcases hvals i with h | h <;> linarith, hsum.le, hAc, hcard0⟩

/-- Inclusions of `upsilonSet n x w` into `simplexSet n w`, `boxLambdaSet n x w`, and
`lambdaSet n w` for `0 < x`, `0 ≤ w`, and `w < n x`. -/
theorem upsilonSet_subset_domains {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w)
    (hwn : w < (n : ℝ) * x) :
    upsilonSet n x w ⊆ simplexSet n w ∧ upsilonSet n x w ⊆ boxLambdaSet n x w ∧
      upsilonSet n x w ⊆ lambdaSet n w := by
  have hsub : ∀ v ∈ upsilonSet n x w, v ∈ simplexSet n w ∧ v ∈ boxLambdaSet n x w := fun v hv ↦ by
    classical
    rcases mem_upsilonSet_iff.mp hv with ⟨h0, hle, hAc, _⟩
    set A := Finset.univ.filter fun i : Fin n ↦ v i = x
    have hsA : ∑ i ∈ A, v i = (quotientM x w : ℝ) * x := by
      rw [sum_eq_card_mul fun _ hi ↦ (Finset.mem_filter.mp hi).2, hAc]
    have hrx := remainderR_lt_self hx w
    rcases eq_or_lt_of_le (remainderR_nonneg hx hw) with hr_eq | hr_pos
    · have hc := (mem_upsilonSet_iff_of_eq_zero hx hw hwn hr_eq.symm).mp hv
      have hge : w ≤ ∑ i : Fin n, v i := by
        linarith [Finset.sum_le_univ_sum_of_nonneg h0 (s := A), quotientM_mul_add_remainderR x w]
      exact ⟨mem_simplexSet_iff.mpr ⟨h0, le_antisymm hle hge⟩,
        mem_boxLambdaSet_iff.mpr ⟨fun i ↦ ⟨h0 i, by rcases hc.2 i with h | h <;> linarith⟩, hle⟩⟩
    · have hc := (mem_upsilonSet_iff_of_pos hx hr_pos).mp hv
      set B := Finset.univ.filter fun i : Fin n ↦ v i = remainderR x w
      have hsB : ∑ i ∈ B, v i = remainderR x w := by
        rw [sum_eq_card_mul fun _ hi ↦ (Finset.mem_filter.mp hi).2, hc.2.1, Nat.cast_one, one_mul]
      have hge : w ≤ ∑ i : Fin n, v i := by
        have := Finset.sum_le_univ_sum_of_nonneg h0 (s := A ∪ B)
        rw [Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith), hsA, hsB]
          at this
        linarith [quotientM_mul_add_remainderR x w]
      exact ⟨mem_simplexSet_iff.mpr ⟨h0, le_antisymm hle hge⟩,
        mem_boxLambdaSet_iff.mpr ⟨fun i ↦ ⟨h0 i, by rcases hc.2.2 i with h | h | h <;> linarith⟩,
          hle⟩⟩
  exact ⟨fun v hv ↦ (hsub v hv).1, fun v hv ↦ (hsub v hv).2, fun v hv ↦ mem_lambdaSet_iff.mpr
    ⟨(mem_simplexSet_iff.mp (hsub v hv).1).1, (mem_simplexSet_iff.mp (hsub v hv).1).2.le⟩⟩

/-- Finiteness of `upsilonSet n x w` for `0 < x`, `0 ≤ w`, and `w < n x`. -/
theorem finite_upsilonSet {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) (hwn : w < (n : ℝ) * x) :
    (upsilonSet n x w).Finite := by
  refine (Set.Finite.pi fun _ : Fin n ↦
    (Set.finite_singleton (0 : ℝ)).insert (remainderR x w) |>.insert x).subset fun v hv i _ ↦ ?_
  rcases eq_or_lt_of_le (remainderR_nonneg hx hw) with hr_eq | hr_pos
  · rcases ((mem_upsilonSet_iff_of_eq_zero hx hw hwn hr_eq.symm).mp hv).2 i with h | h <;>
      simp [h]
  · rcases ((mem_upsilonSet_iff_of_pos hx hr_pos).mp hv).2.2 i with h | h | h <;> simp [h]

/-- Nonemptiness of `upsilonSet n x w` for `0 < x`, `0 ≤ w`, and `w < n x`. -/
theorem nonempty_upsilonSet {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w)
    (hwn : w < (n : ℝ) * x) : (upsilonSet n x w).Nonempty := by
  classical
  have hm_lt : quotientM x w < n := quotientM_lt_of_lt_mul hx hw hwn
  have hrx : remainderR x w < x := remainderR_lt_self hx w
  set v₀ : Fin n → ℝ := fun i ↦
    if i.1 < quotientM x w then x else if i.1 = quotientM x w then remainderR x w else 0
  have hcard_x : (Finset.univ.filter fun i : Fin n ↦ v₀ i = x).card = quotientM x w := by
    rw [show (Finset.univ.filter fun i : Fin n ↦ v₀ i = x) =
        Finset.univ.filter fun i : Fin n ↦ i.1 < quotientM x w by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v₀]
      split_ifs with h1 h2
      · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h hrx.ne, fun h ↦ absurd h h1⟩
      · exact ⟨fun h ↦ absurd h hx.ne, fun h ↦ absurd h h1⟩, card_filter_val_lt hm_lt.le]
  refine ⟨v₀, ?_⟩; rcases eq_or_lt_of_le (remainderR_nonneg hx hw) with hr_eq | hr_pos
  · exact (mem_upsilonSet_iff_of_eq_zero hx hw hwn hr_eq.symm).mpr
      ⟨hcard_x, fun i ↦ by simp only [v₀, ← hr_eq]; split_ifs <;> simp⟩
  · refine (mem_upsilonSet_iff_of_pos hx hr_pos).mpr ⟨hcard_x, ?_,
      fun i ↦ by simp only [v₀]; split_ifs <;> simp⟩
    rw [show (Finset.univ.filter fun i : Fin n ↦ v₀ i = remainderR x w) = {⟨quotientM x w, hm_lt⟩}
      by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, v₀]; split_ifs with h1 h2
         · exact ⟨fun h ↦ absurd h hrx.ne.symm, fun h ↦ absurd h (ne_of_lt h1)⟩
         · simp [h2]
         · exact ⟨fun h ↦ absurd h hr_pos.ne, fun h ↦ absurd h h2⟩, Finset.card_singleton]

/-! ### Card Collection, Triangular Lattice, and Public Goods (`main.tex`, L392–L446) -/

/-- Zero-one indicator vector of a card subcollection `S ⊆ Fin n`. -/
def cardIndicatorVec {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 1 else 0

@[simp]
theorem cardIndicatorVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    cardIndicatorVec S i = if i ∈ S then 1 else 0 := by rfl

private lemma injOn_Icc_upperPairs (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n ↦ Finset.Icc p.1 p.2) ↑(upperPairs n) := by
  rintro ⟨k₁, l₁⟩ hp₁ ⟨k₂, l₂⟩ hp₂ heq; dsimp only at heq
  simp only [upperPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and] at hp₁ hp₂
  have hk₁ := Finset.mem_Icc.mp (heq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hp₁⟩)
  have hk₂ := Finset.mem_Icc.mp (heq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, hp₂⟩)
  have hl₁ := Finset.mem_Icc.mp (heq ▸ Finset.mem_Icc.mpr ⟨hp₁, le_rfl⟩)
  have hl₂ := Finset.mem_Icc.mp (heq.symm ▸ Finset.mem_Icc.mpr ⟨hp₂, le_rfl⟩)
  exact Prod.ext (le_antisymm hk₂.1 hk₁.1) (le_antisymm hl₁.2 hl₂.2)

/-- The family `cardSeries n` of nonempty contiguous card series has size `n * (n + 1) / 2`. -/
theorem card_cardSeries (n : ℕ) : (cardSeries n).card = n * (n + 1) / 2 := by
  rw [cardSeries_def, show ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
    = upperPairs n by rfl, Finset.card_image_of_injOn (injOn_Icc_upperPairs n),
    (card_strictUpper_and_upperPairs n).2]

private lemma cardSeriesHits_eq_filter_upperPairs {n : ℕ} (S : Finset (Fin n)) :
    cardSeriesHits S =
      ((upperPairs n).filter fun p ↦ (S ∩ Finset.Icc p.1 p.2).Nonempty).card := by
  rw [cardSeriesHits_apply, cardSeries_def,
    show ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2) = upperPairs n
      by rfl, Finset.filter_image, Finset.card_image_of_injOn
      ((injOn_Icc_upperPairs n).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]

/-- Exact complement identity `objF 1 (cardIndicatorVec S) = n(n + 1)/2 - cardSeriesHits S`. -/
theorem objF_one_cardIndicatorVec {n : ℕ} (S : Finset (Fin n)) :
    objF 1 (cardIndicatorVec S) = ((n * (n + 1) / 2 : ℕ) : ℝ) - (cardSeriesHits S : ℝ) := by
  rw [objF_eq_pairShortfall, cardSeriesHits_eq_filter_upperPairs]
  have hterm : ∀ p : Fin n × Fin n,
      max (1 - ∑ i ∈ Finset.Icc p.1 p.2, cardIndicatorVec S i) 0 =
        1 - if (S ∩ Finset.Icc p.1 p.2).Nonempty then 1 else 0 := fun p ↦ by
    rw [show ∑ i ∈ Finset.Icc p.1 p.2, cardIndicatorVec S i =
        ((S ∩ Finset.Icc p.1 p.2).card : ℝ) by
      simp only [cardIndicatorVec_apply, ← Finset.sum_filter]
      rw [show ((Finset.Icc p.1 p.2).filter fun i ↦ i ∈ S) = S ∩ Finset.Icc p.1 p.2
        by ext i; simp [and_comm]]; simp]
    by_cases hne : (S ∩ Finset.Icc p.1 p.2).Nonempty
    · simp only [hne, ↓reduceIte, max_eq_right (sub_nonpos.mpr
        (Nat.one_le_cast.mpr (Finset.card_pos.mpr hne))), sub_self]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
  simp only [pairShortfall, hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Finset.sum_filter, (card_strictUpper_and_upperPairs n).2]

/-- Deterministic card-collection bijection (`x = 1`, `w = m < n`): `cardIndicatorVec` maps
`cardSubcollections n m` bijectively onto `upsilonSet n 1 m`, translating maximum series hits to
minimum `objF 1`. -/
theorem bijOn_cardIndicatorVec_upsilonSet {n m : ℕ} (hm : m < n) :
    Set.BijOn cardIndicatorVec (cardSubcollections n m : Set (Finset (Fin n)))
      (upsilonSet n 1 (m : ℝ)) ∧
      ∀ S ∈ cardSubcollections n m,
        (IsMaxOn cardSeriesHits (cardSubcollections n m : Set (Finset (Fin n))) S ↔
          IsMinOn (objF 1) (upsilonSet n 1 (m : ℝ)) (cardIndicatorVec S)) := by
  have hqm : quotientM 1 (m : ℝ) = m := by simp [quotientM_apply]
  have hrr : remainderR 1 (m : ℝ) = 0 := by simp [remainderR_apply]
  have hwn : (m : ℝ) < (n : ℝ) * 1 := by rw [mul_one]; exact_mod_cast hm
  have hbij : Set.BijOn cardIndicatorVec (cardSubcollections n m : Set (Finset (Fin n)))
      (upsilonSet n 1 (m : ℝ)) := by
    refine ⟨fun S hS ↦ ?_, fun S₁ _ S₂ _ heq ↦ ?_, fun v hv ↦ ?_⟩
    · classical
      rw [Finset.mem_coe, mem_cardSubcollections_iff] at hS
      refine (mem_upsilonSet_iff_of_eq_zero zero_lt_one (Nat.cast_nonneg m) hwn hrr).mpr
        ⟨?_, fun i ↦ by by_cases hi : i ∈ S <;> simp [cardIndicatorVec_apply, hi]⟩
      rw [hqm, ← hS]; congr 1; ext i; simp [cardIndicatorVec_apply]
    · ext i; have hi := congr_fun heq i
      by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;>
        simp [cardIndicatorVec_apply, h1, h2] at hi ⊢
    · classical
      rcases (mem_upsilonSet_iff_of_eq_zero zero_lt_one (Nat.cast_nonneg m) hwn hrr).mp hv with
        ⟨hcard, hvals⟩
      refine ⟨Finset.univ.filter fun i : Fin n ↦ v i = 1,
        Finset.mem_coe.mpr (mem_cardSubcollections_iff.mpr (hqm ▸ hcard)), ?_⟩
      ext i; rcases hvals i with h | h <;> simp [cardIndicatorVec_apply, h]
  refine ⟨hbij, fun S _ ↦ ⟨fun hmax v hv ↦ ?_, fun hmin T hT ↦ ?_⟩⟩
  · change objF 1 (cardIndicatorVec S) ≤ objF 1 v; rcases hbij.2.2 hv with ⟨T, hT, rfl⟩
    have hle : (cardSeriesHits T : ℝ) ≤ (cardSeriesHits S : ℝ) :=
      Nat.cast_le.mpr (show cardSeriesHits T ≤ cardSeriesHits S from hmax hT)
    linarith [objF_one_cardIndicatorVec S, objF_one_cardIndicatorVec T]
  · change cardSeriesHits T ≤ cardSeriesHits S
    have hle : objF 1 (cardIndicatorVec S) ≤ objF 1 (cardIndicatorVec T) := hmin (hbij.1 hT)
    exact (Nat.cast_le (α := ℝ)).mp
      (by linarith [objF_one_cardIndicatorVec S, objF_one_cardIndicatorVec T])

/-- Fractional card vector assigning weight `1` to `S`, `r` to `j`, and `0` elsewhere. -/
def stochasticCardVec {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (r : ℝ) (i : Fin n) : ℝ :=
  if i ∈ S then 1 else if i = j then r else 0

@[simp]
theorem stochasticCardVec_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (r : ℝ) (i : Fin n) :
    stochasticCardVec S j r i = if i ∈ S then 1 else if i = j then r else 0 := by rfl

/-- Stochastic card-collection parametrization of `upsilonSet n 1 (m + r)` (`0 < r < 1`)
and exact objective identity `objF 1 = n(n + 1)/2 - stochasticCardExpectedHits`. -/
theorem stochasticCardVec_upsilonSet_and_objF {n m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ v, v ∈ upsilonSet n 1 ((m : ℝ) + r) ↔
        ∃ S ∈ cardSubcollections n m, ∃ j ∉ S, v = stochasticCardVec S j r) ∧
      ∀ S : Finset (Fin n), ∀ j ∉ S, objF 1 (stochasticCardVec S j r) =
        ((n * (n + 1) / 2 : ℕ) : ℝ) - stochasticCardExpectedHits S j r := by
  have hqm : quotientM 1 ((m : ℝ) + r) = m := by
    rw [quotientM_apply, div_one]
    exact (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg m) hr0.le)).mpr
      ⟨by linarith, by linarith⟩
  have hrr : remainderR 1 ((m : ℝ) + r) = r := by
    have := quotientM_mul_add_remainderR 1 ((m : ℝ) + r); rw [hqm] at this; linarith
  have hr_pos : 0 < remainderR 1 ((m : ℝ) + r) := by rw [hrr]; exact hr0
  refine ⟨fun v ↦ ⟨fun hv ↦ ?_, ?_⟩, fun S j hj ↦ ?_⟩
  · classical
    rcases (mem_upsilonSet_iff_of_pos zero_lt_one hr_pos).mp hv with ⟨hcardS, hcardJ, hvals⟩
    rw [hqm] at hcardS; rw [hrr] at hcardJ hvals
    set S := Finset.univ.filter fun i : Fin n ↦ v i = 1
    rcases Finset.card_eq_one.mp hcardJ with ⟨j, hj_sing⟩
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin n ↦ v i = r) :=
      hj_sing.symm ▸ Finset.mem_singleton_self j
    refine ⟨S, mem_cardSubcollections_iff.mpr hcardS, j,
      fun hjS ↦ by linarith [(Finset.mem_filter.mp hjS).2, (Finset.mem_filter.mp hj_mem).2],
      funext fun i ↦ ?_⟩
    by_cases hiS : i ∈ S
    · simp [stochasticCardVec_apply, hiS, (Finset.mem_filter.mp hiS).2]
    · rcases eq_or_ne i j with rfl | hij
      · simp [stochasticCardVec_apply, hiS, (Finset.mem_filter.mp hj_mem).2]
      · rcases hvals i with h1 | h2 | h3
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hiS
        · exact absurd (Finset.mem_singleton.mp
            (hj_sing ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)) hij
        · simp [stochasticCardVec_apply, hiS, hij, h3]
  · classical
    rintro ⟨S, hS, j, hj, rfl⟩; rw [mem_cardSubcollections_iff] at hS
    refine (mem_upsilonSet_iff_of_pos zero_lt_one hr_pos).mpr ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [hqm, ← hS]; congr 1; ext i
      by_cases hi : i ∈ S
      · simp [stochasticCardVec_apply, hi]
      · by_cases hij : i = j <;> simp [stochasticCardVec_apply, hi, hij, hr1.ne]
    · rw [show (Finset.univ.filter fun i : Fin n ↦
          stochasticCardVec S j r i = remainderR 1 ((m : ℝ) + r)) = {j} by
        ext i; rw [hrr]; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, stochasticCardVec_apply]
        by_cases hi : i ∈ S
        · exact ⟨fun h ↦ absurd (by simpa [hi] using h) hr1.ne.symm, fun h ↦ absurd (h ▸ hi) hj⟩
        · by_cases hij : i = j <;> simp [hi, hj, hij, hr0.ne], Finset.card_singleton]
    · rw [hrr]; simp only [stochasticCardVec_apply]; split_ifs <;> simp
  · have hmax0 : ∀ {u : Fin n → ℝ} {s : Finset (Fin n)} {i₀ : Fin n},
        (∀ i, 0 ≤ u i) → i₀ ∈ s → 1 ≤ u i₀ → max (1 - ∑ i ∈ s, u i) 0 = 0 := fun hu hi₀ h1 ↦
      max_eq_right (sub_nonpos.mpr (le_trans h1 (Finset.single_le_sum (fun i _ ↦ hu i) hi₀)))
    have hpt : ∀ k l : Fin n,
        max (1 - ∑ i ∈ Finset.Icc k l, stochasticCardVec S j r i) 0 =
          (1 - r) * max (1 - ∑ i ∈ Finset.Icc k l, cardIndicatorVec S i) 0 +
            r * max (1 - ∑ i ∈ Finset.Icc k l, cardIndicatorVec (insert j S) i) 0 := fun k l ↦ by
      by_cases hSI : (S ∩ Finset.Icc k l).Nonempty
      · rcases hSI with ⟨i₀, hi₀⟩; rw [Finset.mem_inter] at hi₀
        rw [hmax0 (fun i ↦ by simp only [stochasticCardVec_apply]; split_ifs <;> linarith)
            hi₀.2 (by simp [hi₀.1]),
          hmax0 (fun i ↦ by simp only [cardIndicatorVec_apply]; split_ifs <;> norm_num)
            hi₀.2 (by simp [hi₀.1]),
          hmax0 (fun i ↦ by simp only [cardIndicatorVec_apply]; split_ifs <;> norm_num)
            hi₀.2 (by simp [hi₀.1])]; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hSI
        have hnotS : ∀ i ∈ Finset.Icc k l, i ∉ S := fun i hi hiS ↦
          Finset.notMem_empty i (hSI ▸ Finset.mem_inter.mpr ⟨hiS, hi⟩)
        have hsumS : ∑ i ∈ Finset.Icc k l, cardIndicatorVec S i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hnotS i hi]
        by_cases hjI : j ∈ Finset.Icc k l
        · rw [Finset.sum_eq_single j (fun i hi hij ↦ by simp [hnotS i hi, hij])
            (fun h ↦ absurd hjI h), hsumS, Finset.sum_eq_single j
            (fun i hi hij ↦ by simp [hnotS i hi, hij]) (fun h ↦ absurd hjI h)]
          simp only [stochasticCardVec_apply, hj, ↓reduceIte, cardIndicatorVec_apply,
            Finset.mem_insert_self, max_eq_left (by linarith : 0 ≤ 1 - r)]; norm_num
        · have hneJ : ∀ i ∈ Finset.Icc k l, i ≠ j := fun i hi h ↦ hjI (h ▸ hi)
          rw [Finset.sum_eq_zero fun i hi ↦ by simp [hnotS i hi, hneJ i hi], hsumS,
            Finset.sum_eq_zero fun i hi ↦ by simp [hnotS i hi, hneJ i hi]]; norm_num
    rw [show objF 1 (stochasticCardVec S j r) = (1 - r) * objF 1 (cardIndicatorVec S) +
        r * objF 1 (cardIndicatorVec (insert j S)) by
      simp only [objF_apply, hpt, Finset.sum_add_distrib, ← Finset.mul_sum],
      objF_one_cardIndicatorVec, objF_one_cardIndicatorVec, stochasticCardExpectedHits_apply]
    ring

private def triToUpper {n : ℕ} (p : ℕ × ℕ) (hp : p ∈ triangularLattice n) : Fin n × Fin n :=
  (⟨p.1 - 1, by have := mem_triangularLattice_iff.mp hp; omega⟩,
   ⟨n - p.2, by have := mem_triangularLattice_iff.mp hp; omega⟩)

private lemma triToUpper_inj {n : ℕ} {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ triangularLattice n)
    (hp₂ : p₂ ∈ triangularLattice n) (heq : triToUpper p₁ hp₁ = triToUpper p₂ hp₂) : p₁ = p₂ := by
  rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
  have := mem_triangularLattice_iff.mp hp₁; have := mem_triangularLattice_iff.mp hp₂
  simp only [triToUpper, Prod.mk.injEq, Fin.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)

/-- Cardinality of the triangular site lattice `triangularLattice n` equals `n * (n + 1) / 2`. -/
theorem card_triangularLattice (n : ℕ) : (triangularLattice n).card = n * (n + 1) / 2 := by
  rw [← (card_strictUpper_and_upperPairs n).2]
  refine Finset.card_bij (fun p hp ↦ triToUpper p hp) ?_
    (fun _ hp₁ _ hp₂ heq ↦ triToUpper_inj hp₁ hp₂ heq) fun ⟨i, l⟩ hil ↦ ?_
  · intro p hp; have := mem_triangularLattice_iff.mp hp
    simp only [triToUpper, upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Fin.mk_le_mk]; omega
  · simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Fin.le_def] at hil
    refine ⟨(i.1 + 1, n - l.1), mem_triangularLattice_iff.mpr ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [triToUpper, Prod.mk.injEq, Fin.ext_iff]; omega

/-- Equality `(coveredSites S).card = cardSeriesHits S` via `(k', ℓ') ↦ (k' - 1, n - ℓ')`. -/
theorem card_coveredSites {n : ℕ} (S : Finset (Fin n)) :
    (coveredSites S).card = cardSeriesHits S := by
  rw [cardSeriesHits_eq_filter_upperPairs]
  refine Finset.card_bij (fun p hp ↦ triToUpper p (mem_coveredSites_iff.mp hp).1) ?_
    (fun _ hp₁ _ hp₂ heq ↦ triToUpper_inj (mem_coveredSites_iff.mp hp₁).1
      (mem_coveredSites_iff.mp hp₂).1 heq) fun ⟨i, l⟩ hil ↦ ?_
  · intro p hp; rcases mem_coveredSites_iff.mp hp with ⟨hpL, k, hkS, hk1, hk2⟩
    have := mem_triangularLattice_iff.mp hpL
    simp only [triToUpper, upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Fin.mk_le_mk]
    refine ⟨by omega, k, Finset.mem_inter.mpr ⟨hkS, Finset.mem_Icc.mpr ?_⟩⟩
    simp only [Fin.le_def]; omega
  · simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Fin.le_def] at hil
    rcases hil with ⟨hil_le, k, hk⟩; rw [Finset.mem_inter, Finset.mem_Icc] at hk
    have hk_le : i.1 ≤ k.1 ∧ k.1 ≤ l.1 := ⟨Fin.le_def.mp hk.2.1, Fin.le_def.mp hk.2.2⟩
    refine ⟨(i.1 + 1, n - l.1), mem_coveredSites_iff.mpr ⟨mem_triangularLattice_iff.mpr
      ⟨by omega, by omega, by omega⟩, k, hk.1, by omega, by omega⟩, ?_⟩
    simp only [triToUpper, Prod.mk.injEq, Fin.ext_iff]; omega

/-- Maximizing covered sites over `cardSubcollections n m` (`m < n`) is equivalent to minimizing
`objF 1` on `upsilonSet n 1 m`. -/
theorem isMaxOn_coveredSites_iff_isMinOn_objF {n m : ℕ} (hm : m < n) {S : Finset (Fin n)}
    (hS : S ∈ cardSubcollections n m) :
    IsMaxOn (fun T ↦ (coveredSites T).card) (cardSubcollections n m : Set (Finset (Fin n))) S ↔
      IsMinOn (objF 1) (upsilonSet n 1 (m : ℝ)) (cardIndicatorVec S) := by
  simpa only [funext card_coveredSites] using (bijOn_cardIndicatorVec_upsilonSet hm).2 S hS

/-- Concrete triangular lattice evaluation at `n = 5` with station `(2, 4)` (`k = 1`): `15` total
sites and `8` covered sites. -/
theorem triangularLattice_five_station_two_four :
    (triangularLattice 5).card = 15 ∧
      (coveredSites ({(⟨1, by omega⟩ : Fin 5)} : Finset (Fin 5))).card = 8 := by
  refine ⟨by rw [card_triangularLattice], ?_⟩; set j : Fin 5 := ⟨1, by omega⟩
  rw [card_coveredSites, cardSeriesHits_eq_filter_upperPairs,
    show ((upperPairs 5).filter fun p ↦ ({j} ∩ Finset.Icc p.1 p.2).Nonempty) =
        (upperPairs 5).filter fun p ↦ j ∈ Finset.Icc p.1 p.2 by
      ext p; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      exact ⟨fun ⟨a, ha⟩ ↦ (Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1) ▸
        (Finset.mem_inter.mp ha).2,
        fun hj ↦ ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self j, hj⟩⟩⟩,
    card_intervals_containing]; rfl

/-- Feasible divisible public-goods allocations `{v ∈ ℝ₊ⁿ : x ∑ v_i ≤ w}`. -/
def publicGoodsDivisibleSet (n : ℕ) (x w : ℝ) : Set (Fin n → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ x * ∑ i, v i ≤ w}

@[simp]
theorem mem_publicGoodsDivisibleSet_iff {n : ℕ} {x w : ℝ} {v : Fin n → ℝ} :
    v ∈ publicGoodsDivisibleSet n x w ↔ (∀ i, 0 ≤ v i) ∧ x * ∑ i, v i ≤ w := by rfl

/-- Feasible indivisible binary public-goods allocations `{v ∈ {0, 1}ⁿ : ∑ v_i = m}`. -/
def publicGoodsBinarySet (n m : ℕ) : Set (Fin n → ℝ) :=
  {v | (∀ i, v i = 1 ∨ v i = 0) ∧ ∑ i, v i = (m : ℝ)}

@[simp]
theorem mem_publicGoodsBinarySet_iff {n m : ℕ} {v : Fin n → ℝ} :
    v ∈ publicGoodsBinarySet n m ↔ (∀ i, v i = 1 ∨ v i = 0) ∧ ∑ i, v i = (m : ℝ) := by rfl

/-- Public-goods scaling equivalences (`0 < x`, budget `w = m x`): divisible excess-demand
minimization reduces via `u = x • v` to `lambdaSet n (m x)` and binary indivisible minimization
reduces bijectively (`m < n`) to `upsilonSet n x (m x)`. -/
theorem publicGoods_scaling_equivalences {n m : ℕ} {x : ℝ} (hx : 0 < x) :
    publicGoodsDivisibleSet n x ((m : ℝ) * x) = lambdaSet n (m : ℝ) ∧
      (∀ v : Fin n → ℝ, objF x (x • v) = x * publicGoodsExcessDemand v) ∧
      (∀ v : Fin n → ℝ,
        (v ∈ publicGoodsDivisibleSet n x ((m : ℝ) * x) ∧
            IsMinOn publicGoodsExcessDemand (publicGoodsDivisibleSet n x ((m : ℝ) * x)) v) ↔
          x • v ∈ lambdaSet n ((m : ℝ) * x) ∧
            IsMinOn (objF x) (lambdaSet n ((m : ℝ) * x)) (x • v)) ∧
      (m < n → Set.BijOn (fun v : Fin n → ℝ ↦ x • v) (publicGoodsBinarySet n m)
        (upsilonSet n x ((m : ℝ) * x))) := by
  have hdiv_eq : publicGoodsDivisibleSet n x ((m : ℝ) * x) = lambdaSet n (m : ℝ) := by
    ext v; simp only [mem_publicGoodsDivisibleSet_iff, mem_lambdaSet_iff]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hx,
      fun h ↦ by nlinarith⟩
  have hscale : ∀ v : Fin n → ℝ, objF x (x • v) = x * publicGoodsExcessDemand v := fun v ↦ by
    rw [publicGoodsExcessDemand_apply, ← objF_smul hx.le 1 v, mul_one]
  have hmem_iff : ∀ v : Fin n → ℝ, v ∈ publicGoodsDivisibleSet n x ((m : ℝ) * x) ↔
      x • v ∈ lambdaSet n ((m : ℝ) * x) := fun v ↦ by
    rw [hdiv_eq, mem_lambdaSet_iff, mem_lambdaSet_iff]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ mul_nonneg hx.le (h1 i), by nlinarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ nonneg_of_mul_nonneg_right (by linarith [h1 i]) hx,
        le_of_mul_le_mul_left (by linarith) hx⟩⟩
  refine ⟨hdiv_eq, hscale, fun v ↦ ?_, fun hm ↦ ?_⟩
  · rw [hmem_iff v]; refine and_congr_right fun _ ↦ ⟨fun hmin u hu ↦ ?_, fun hmin v' hv' ↦ ?_⟩
    · change objF x (x • v) ≤ objF x u
      have hu_eq : x • (x⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
      have hle : x * publicGoodsExcessDemand v ≤ x * publicGoodsExcessDemand (x⁻¹ • u) :=
        mul_le_mul_of_nonneg_left (show publicGoodsExcessDemand v ≤ _ from
          hmin ((hmem_iff _).mpr (hu_eq.symm ▸ hu))) hx.le
      rwa [← hscale v, ← hscale (x⁻¹ • u), hu_eq] at hle
    · change publicGoodsExcessDemand v ≤ publicGoodsExcessDemand v'
      have hle : objF x (x • v) ≤ objF x (x • v') := hmin ((hmem_iff v').mp hv')
      rw [hscale v, hscale v'] at hle; exact le_of_mul_le_mul_left hle hx
  · have hqm : quotientM x ((m : ℝ) * x) = m := by
      rw [quotientM_apply, mul_div_cancel_right₀ _ hx.ne', Nat.floor_natCast]
    have hrr : remainderR x ((m : ℝ) * x) = 0 := by
      rw [remainderR_apply, mul_div_cancel_right₀ _ hx.ne', Nat.floor_natCast, sub_self]
    have hwn : (m : ℝ) * x < (n : ℝ) * x := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hm) hx
    have hmx0 : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx.le
    have hb_iff : ∀ v, v ∈ publicGoodsBinarySet n m ↔ x • v ∈ upsilonSet n x ((m : ℝ) * x) := by
      classical
      intro v; rw [mem_publicGoodsBinarySet_iff, mem_upsilonSet_iff_of_eq_zero hx hmx0 hwn hrr,
        hqm, show (Finset.univ.filter fun i : Fin n ↦ (x • v) i = x) =
            Finset.univ.filter fun i : Fin n ↦ v i = 1 by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
            smul_eq_mul]
          exact ⟨fun h ↦ mul_left_cancel₀ hx.ne' (by linarith), fun h ↦ by rw [h, mul_one]⟩]
      refine ⟨fun ⟨hv1, hvsum⟩ ↦ ⟨?_, fun i ↦ by
          rcases hv1 i with h | h <;> simp [Pi.smul_apply, smul_eq_mul, h]⟩,
        fun ⟨hcard, hvals⟩ ↦ ?_⟩
      · have hsum1 : ∑ i : Fin n, v i =
            ((Finset.univ.filter fun i : Fin n ↦ v i = 1).card : ℝ) := by
          conv_lhs => rw [show v = fun i ↦ if v i = 1 then (1 : ℝ) else 0 from
            funext fun i ↦ by rcases hv1 i with h | h <;> simp [h]]
          simp
        exact_mod_cast hsum1.symm.trans hvsum
      · have hv1 : ∀ i, v i = 1 ∨ v i = 0 := fun i ↦ by
          rcases hvals i with h | h
          · exact Or.inl (mul_left_cancel₀ hx.ne' (by simpa [Pi.smul_apply, smul_eq_mul] using h))
          · exact Or.inr (mul_left_cancel₀ hx.ne' (by simpa [Pi.smul_apply, smul_eq_mul] using h))
        refine ⟨hv1, ?_⟩
        conv_lhs => rw [show v = fun i ↦ if v i = 1 then (1 : ℝ) else 0 from
          funext fun i ↦ by rcases hv1 i with h | h <;> simp [h]]
        simp [hcard]
    exact ⟨fun v hv ↦ (hb_iff v).mp hv,
      fun v₁ _ v₂ _ heq ↦ funext fun i ↦ mul_left_cancel₀ hx.ne' (congr_fun heq i),
      fun u hu ↦ ⟨x⁻¹ • u, (hb_iff _).mpr
        (by rwa [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]),
        by dsimp only; rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]⟩⟩

end Papers.arxiv_2308_08189
