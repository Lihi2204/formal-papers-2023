module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2312_03906.Algorithms

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deterministic Counting Algorithm (`ApproxZ`)

Formalizes Algorithm 2 (`ApproxZ`) and Theorem 17 (`sections/algorithms.tex:109–114`)
from Section 5 of Gamarnik--Smedira (`arXiv:2312.03906v1`) under standard Lean axioms, together
with the arbitrary-precision counting guarantee `approxZ_eps`, the $1 \pm 1/m$ specialization
`approxZ_one_div_m` (both valid for every $N \ge 2$ without any threshold $N_0$), the
integer-$\alpha N$ variant `approxZ_eps_of_int`, and the degenerate $N = 1$ exactness lemma
`approxZ_one_exact`.

## Main declarations

- `approxZLoopWithWork`, `approxZWithWork`, `approxZ`, `approxZWork`: Algorithm 2 (`ApproxZ`) with
  explicit arithmetic and recursive operation counter.
- `approxZWork_le`: explicit polynomial-in-$N$ work upper bound
  `|V| * ((Δ + 2) * (N + 1) ^ (Δ + 1)) ^ (k + 1) + 1`.
- `approxZ_ratio_bounds_of_err`: telescoping multiplicative approximation guarantee whenever the
  marginal error satisfies `c ^ k ≤ δ / (⌊(1 - α) N⌋ + 1)`.
- `approxZ_eps`, `approxZ_one_div_m`, `approxZ_eps_of_int`, `approxZ_one_exact`:
  quasi-polynomial-time deterministic counting theorems for arbitrary `ε > 0` and `ε = 1 / m`
  (all `N ≥ 2`), integer `α N`, and exactness at `N = 1`.

## Source correspondence

- `sections/algorithms.tex`: Algorithm 2 (`ApproxZ`, lines 82–103) and Theorem 17 (lines 109–127).

## Formalization Notes

- Theorem 17 (`sections/algorithms.tex:112, 125`) omits the leading
  `1 +` in its upper bound (`O(1 / m)` instead of `1 + O(1 / m)`); `approxZ_one_div_m` proves the
  repaired `1 + 1 / m` upper bound for every `N ≥ 2` (and `approxZ_one_exact` covers `N = 1`).
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Algorithm 2 (`ApproxZ`) with Explicit Work Counter -/

section ApproxZDef

/-- Inner loop of Algorithm 2 (`ApproxZ`), multiplying `approxProb` estimates along vertex list
`vs` while setting visited vertices to `0` and accumulating total work. -/
noncomputable def approxZLoopWithWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) :
    List V → (V → Option ℕ) → ℝ × ℕ
  | [], _ => (1, 0)
  | v :: vs, β =>
    let resV := approxProbWithWork G Finset.univ k v α 0 N β
    let resRest := approxZLoopWithWork G k α N vs (Function.update β v (some 0))
    (resV.1 * resRest.1, resV.2 + resRest.2)

@[simp]
lemma approxZLoopWithWork_nil {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) (β : V → Option ℕ) :
    approxZLoopWithWork G k α N [] β = (1, 0) := by rfl

lemma approxZLoopWithWork_cons {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ)
    (v : V) (vs : List V) (β : V → Option ℕ) :
    approxZLoopWithWork G k α N (v :: vs) β =
      let resV := approxProbWithWork G Finset.univ k v α 0 N β
      let resRest := approxZLoopWithWork G k α N vs (Function.update β v (some 0))
      (resV.1 * resRest.1, resV.2 + resRest.2) := by rfl

/-- Algorithm 2 (`ApproxZ`) returning `(estimate, work)` for `Z(G, α, N)`, iterating over
`(Finset.univ : Finset V).toList`. -/
noncomputable def approxZWithWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) : ℝ × ℕ :=
  let vs : List V := (Finset.univ : Finset V).toList
  let res := approxZLoopWithWork G k α N vs (fun _ ↦ none)
  (1 / res.1, 1 + res.2)

/-- The partition function estimate produced by Algorithm 2 (`ApproxZ`). -/
noncomputable def approxZ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  (approxZWithWork G k α N).1

/-- The explicit operation count incurred by Algorithm 2 (`ApproxZ`). -/
noncomputable def approxZWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) : ℕ :=
  (approxZWithWork G k α N).2

lemma approxZ_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) :
    approxZ G k α N = (approxZWithWork G k α N).1 := by rfl

lemma approxZWork_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) :
    approxZWork G k α N = (approxZWithWork G k α N).2 := by rfl

private lemma approxZLoopWithWork_fst_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) :
    ∀ (vs : List V) (β : V → Option ℕ),
      (approxZLoopWithWork G k α N vs β).1 =
        ∏ i : Fin vs.length,
          approxProb G Finset.univ k vs[i.1] α 0 N (prefixZeroAssign β (vs.take i.1))
  | [], _ => by simp
  | v :: vs, β => by
    rw [approxZLoopWithWork_cons]
    dsimp only
    have hprod :
        (∏ i : Fin (v :: vs).length,
            approxProb G Finset.univ k (v :: vs)[i.1] α 0 N
              (prefixZeroAssign β ((v :: vs).take i.1))) =
          (∏ i : Fin (vs.length + 1),
            approxProb G Finset.univ k (v :: vs)[i.1] α 0 N
              (prefixZeroAssign β ((v :: vs).take i.1))) := rfl
    rw [hprod, Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.take_zero, prefixZeroAssign_nil, List.getElem_cons_zero,
      Fin.val_succ, List.take_succ_cons, prefixZeroAssign_cons, List.getElem_cons_succ]
    rw [approxZLoopWithWork_fst_eq_prod G k α N vs (Function.update β v (some 0))]
    simp only [approxProb_def]

private lemma approxZLoopWithWork_snd_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) :
    ∀ (vs : List V) (β : V → Option ℕ),
      (approxZLoopWithWork G k α N vs β).2 =
        ∑ i : Fin vs.length,
          approxProbWork G Finset.univ k vs[i.1] α 0 N (prefixZeroAssign β (vs.take i.1))
  | [], _ => by simp
  | v :: vs, β => by
    rw [approxZLoopWithWork_cons]
    dsimp only
    have hsum :
        (∑ i : Fin (v :: vs).length,
            approxProbWork G Finset.univ k (v :: vs)[i.1] α 0 N
              (prefixZeroAssign β ((v :: vs).take i.1))) =
          (∑ i : Fin (vs.length + 1),
            approxProbWork G Finset.univ k (v :: vs)[i.1] α 0 N
              (prefixZeroAssign β ((v :: vs).take i.1))) := rfl
    rw [hsum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, prefixZeroAssign_nil, List.getElem_cons_zero,
      Fin.val_succ, List.take_succ_cons, prefixZeroAssign_cons, List.getElem_cons_succ]
    rw [approxZLoopWithWork_snd_eq_sum G k α N vs (Function.update β v (some 0))]
    simp only [approxProbWork_def]

/-- Product representation of `approxZ` matching the telescoping decomposition of `Z(G)`. -/
lemma approxZ_eq_prod_inv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) :
    let vs : List V := (Finset.univ : Finset V).toList
    approxZ G k α N =
      ∏ i : Fin vs.length,
        (approxProb G Finset.univ k vs[i.1] α 0 N
          (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)))⁻¹ := by
  intro vs
  rw [approxZ_def, approxZWithWork]
  dsimp only
  rw [one_div, approxZLoopWithWork_fst_eq_prod, Finset.prod_inv_distrib]

/-- Explicit work bound for Algorithm 2 (`ApproxZ`) in terms of the depth `k` and degree `Δ`. -/
theorem approxZWork_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (N Δ : ℕ)
    (hΔ : ∀ w, G.degree w ≤ Δ) :
    approxZWork G k α N ≤ Fintype.card V * ((Δ + 2) * (N + 1) ^ (Δ + 1)) ^ (k + 1) + 1 := by
  let vs : List V := (Finset.univ : Finset V).toList
  rw [approxZWork_def, approxZWithWork]
  dsimp only
  rw [approxZLoopWithWork_snd_eq_sum, add_comm 1 _]
  refine Nat.add_le_add_right ?_ 1
  have hsum :
      ∑ i : Fin vs.length,
          approxProbWork G Finset.univ k vs[i.1] α 0 N
            (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)) ≤
        ∑ _i : Fin vs.length, ((Δ + 2) * (N + 1) ^ (Δ + 1)) ^ (k + 1) :=
    Finset.sum_le_sum fun i _ ↦ approxProbWork_le G Finset.univ k vs[i.1] hα0 0 N Δ _ hΔ
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlen : vs.length = Fintype.card V := by
    simp [vs, Finset.length_toList]
  rw [hlen]

end ApproxZDef

/-! ### 2. Relative Error Propagation and Counting Theorems -/

section CountingTheorems

private lemma one_add_pow_le_one_add_two_mul {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmδ : (m : ℝ) * δ ≤ 1 / 2) :
    (1 + δ) ^ m ≤ 1 + 2 * ((m : ℝ) * δ) := by
  let t : ℝ := (m : ℝ) * δ
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg m) hδ0
  have ht_half : t ≤ 1 / 2 := hmδ
  have h1t_pos : 0 < 1 - t := by linarith
  have hpow : (1 + δ) ^ m ≤ (Real.exp δ) ^ m :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) m
  have hexp : (Real.exp δ) ^ m = Real.exp t := by
    rw [← Real.exp_nat_mul]
  have hneg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hexp_inv : Real.exp t ≤ (1 - t)⁻¹ := by
    have hinv := inv_anti₀ h1t_pos hneg
    rwa [← Real.exp_neg, neg_neg] at hinv
  have hinv_le : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_le_iff_one_le_mul₀' h1t_pos]
    have hprod : (1 - t) * (1 + 2 * t) = 1 + t * (1 - 2 * t) := by ring
    have hrem : 0 ≤ t * (1 - 2 * t) := mul_nonneg ht0 (by linarith)
    linarith
  exact le_trans hpow (le_trans (hexp ▸ hexp_inv) hinv_le)

private lemma approxZ_ratio_bounds_of_prob_err {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (N : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmδ : (Fintype.card V : ℝ) * δ ≤ 1 / 2)
    (hprob : ∀ (β : V → Option ℕ) (v : V),
      IsFeasibleAssign G Finset.univ (allowedUpper α N) N β → β v = none →
      |approxProb G Finset.univ k v α 0 N β -
          marginalProb G Finset.univ (allowedUpper α N) N β v 0| ≤
        δ / ((allowedUpper α N : ℝ) + 1)) :
    let Z : ℝ := partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none)
    0 < Z ∧
      1 - (Fintype.card V : ℝ) * δ ≤ approxZ G k α N / Z ∧
      approxZ G k α N / Z ≤ 1 + 2 * ((Fintype.card V : ℝ) * δ) := by
  intro Z
  let M := allowedUpper α N
  let vs : List V := (Finset.univ : Finset V).toList
  have hMN : M ≤ N := allowedUpper_le hα0 N
  have hβ₀ : IsFeasibleAssign G Finset.univ M N (fun _ ↦ none) := by
    rw [isFeasibleAssign_def]
    exact ⟨(fun _ _ _ h ↦ by cases h), (fun _ _ _ _ _ _ _ h₁ _ ↦ by cases h₁)⟩
  have hZpos_nat : 0 < partitionFn G Finset.univ M N (fun _ ↦ none) :=
    (isFeasibleAssign_iff_partitionFn_pos hMN).mp hβ₀
  have hZpos : 0 < Z := Nat.cast_pos.mpr hZpos_nat
  have hU : ∀ v ∈ (Finset.univ : Finset V), v ∈ vs := fun v hv ↦ Finset.mem_toList.mpr hv
  have htele :
      Z = ∏ i : Fin vs.length,
        (marginalProb G Finset.univ M N (prefixZeroAssign (fun _ ↦ none) (vs.take i.1))
          vs[i.1] 0)⁻¹ :=
    telescoping_partitionFn hMN hβ₀ hU
  let x : Fin vs.length → ℝ := fun i ↦
    marginalProb G Finset.univ M N (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)) vs[i.1] 0
  let y : Fin vs.length → ℝ := fun i ↦
    approxProb G Finset.univ k vs[i.1] α 0 N (prefixZeroAssign (fun _ ↦ none) (vs.take i.1))
  have hβi : ∀ i : Fin vs.length,
      IsFeasibleAssign G Finset.univ M N (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)) :=
    fun i ↦ isFeasibleAssign_prefixZeroAssign hMN hβ₀ (vs.take i.1)
  have hxpos : ∀ i : Fin vs.length, 0 < x i := by
    intro i
    let βi := prefixZeroAssign (fun _ ↦ none) (vs.take i.1)
    have hZ1 : 0 < partitionFn G Finset.univ M N βi :=
      (isFeasibleAssign_iff_partitionFn_pos hMN).mp (hβi i)
    have hZ2 : 0 < partitionFn G Finset.univ M N (Function.update βi vs[i.1] (some 0)) :=
      (isFeasibleAssign_iff_partitionFn_pos hMN).mp
        (isFeasibleAssign_update_zero (hβi i) vs[i.1] hMN)
    dsimp only [x]
    rw [marginalProb_def, ite_eq_right hZ1.ne']
    exact div_pos (Nat.cast_pos.mpr hZ2) (Nat.cast_pos.mpr hZ1)
  have hy_lb : ∀ i : Fin vs.length, 1 / ((M : ℝ) + 1) ≤ y i := by
    intro i
    have hdist := approxProb_isFeasibleProbDist G Finset.univ k vs[i.1] hα0 hα1 N (hβi i)
    exact feasibleProbDist_inv_allowedUpper_add_one_le_zero hdist
  have hypos : ∀ i : Fin vs.length, 0 < y i := fun i ↦
    lt_of_lt_of_le (by positivity) (hy_lb i)
  have hnd : vs.Nodup := Finset.nodup_toList _
  have hnone : ∀ i : Fin vs.length, prefixZeroAssign (fun _ ↦ none) (vs.take i.1) vs[i.1] = none :=
    fun i ↦ by
      refine prefixZeroAssign_apply_not_mem (fun _ ↦ none) ?_
      intro hmem
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hj_lt : j < i.1 := lt_of_lt_of_le hj_len (List.length_take_le _ _)
      have hi_lt : j < vs.length := lt_trans hj_lt i.2
      have hget : vs[j] = vs[i.1] := by
        simpa [List.getElem_take] using hj_eq
      have heq_idx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, hi_lt⟩) (a₂ := i) hget
      have : j = i.1 := congrArg Fin.val heq_idx
      omega
  have hbound : ∀ i : Fin vs.length, 1 - δ ≤ x i / y i ∧ x i / y i ≤ 1 + δ := by
    intro i
    have herr := hprob (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)) vs[i.1] (hβi i) (hnone i)
    have herr_y : |y i - x i| ≤ δ * y i := by
      calc
        |y i - x i| ≤ δ / ((M : ℝ) + 1) := herr
        _ = δ * (1 / ((M : ℝ) + 1)) := by ring
        _ ≤ δ * y i := mul_le_mul_of_nonneg_left (hy_lb i) hδ0
    have hdiv : |x i / y i - 1| ≤ δ := by
      have hyne : y i ≠ 0 := (hypos i).ne'
      have hrew : x i / y i - 1 = -(y i - x i) / y i := by field_simp; ring
      rw [hrew, abs_div, abs_neg, abs_of_pos (hypos i)]
      exact (div_le_iff₀ (hypos i)).mpr herr_y
    rw [abs_sub_le_iff] at hdiv
    exact ⟨by linarith, by linarith⟩
  have hratio := telescoping_approx_ratio hδ1 hxpos hypos hbound
  have hlen : vs.length = Fintype.card V := by simp [vs, Finset.length_toList]
  have happ : approxZ G k α N = ∏ i : Fin vs.length, (y i)⁻¹ := approxZ_eq_prod_inv G k α N
  rw [← htele, ← happ] at hratio
  have hlow : 1 - (Fintype.card V : ℝ) * δ ≤ (1 - δ) ^ vs.length := by
    rw [hlen]
    simpa [sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -δ) (Fintype.card V)
  have hhigh : (1 + δ) ^ vs.length ≤ 1 + 2 * ((Fintype.card V : ℝ) * δ) := by
    rw [hlen]
    exact one_add_pow_le_one_add_two_mul hδ0 hmδ
  exact ⟨hZpos, le_trans hlow hratio.1, le_trans hratio.2 hhigh⟩

/-- Telescoping error bound for `approxZ`: whenever the marginal approximation error is at most
`δ / (⌊(1 - α) N⌋ + 1)` with `0 ≤ δ ≤ 1` and `m * δ ≤ 1 / 2`, `approxZ / Z` lies in
`[1 - m * δ, 1 + 2 * m * δ]`. -/
theorem approxZ_ratio_bounds_of_err {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (N Δ : ℕ) (hΔ : ∀ w, G.degree w ≤ Δ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmδ : (Fintype.card V : ℝ) * δ ≤ 1 / 2)
    (hk : (corrDecayRatioFactor Δ (allowedUpper α N + 1) (alphaFloor α N + 1)) ^ k ≤
      δ / ((allowedUpper α N : ℝ) + 1)) :
    let Z : ℝ := partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none)
    0 < Z ∧
      1 - (Fintype.card V : ℝ) * δ ≤ approxZ G k α N / Z ∧
      approxZ G k α N / Z ≤ 1 + 2 * ((Fintype.card V : ℝ) * δ) := by
  refine approxZ_ratio_bounds_of_prob_err G k hα0 hα1 N hδ0 hδ1 hmδ fun β v hβ hv ↦ ?_
  exact le_trans
    (approxProb_error_bound G Finset.univ k v hα0 hα1 0 N Δ hβ hΔ (Finset.mem_univ v) hv) hk

private lemma approxZ_eps_of_contraction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {N Δ : ℕ} (hN2 : 2 ≤ N) (hΔ : ∀ w, G.degree w ≤ Δ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hprob_bound : ∀ (k : ℕ) (β : V → Option ℕ) (v : V),
      IsFeasibleAssign G Finset.univ (allowedUpper α N) N β → β v = none →
      |approxProb G Finset.univ k v α 0 N β -
          marginalProb G Finset.univ (allowedUpper α N) N β v 0| ≤ c ^ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      (k : ℝ) ≤ (if c = 0 then 1 / Real.log 4
        else 2 / (-Real.log c) + 2 / Real.log 4) *
          Real.log (max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1) ∧
      let Z : ℝ := partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none)
      0 < Z ∧
      1 - ε ≤ approxZ G k α N / Z ∧
      approxZ G k α N / Z ≤ 1 + ε ∧
      (approxZWork G k α N : ℝ) ≤
        (N : ℝ) ^ ((3 + 2 / Real.log 2 +
          3 * (if c = 0 then 1 / Real.log 4 else 2 / (-Real.log c) + 2 / Real.log 4)) *
            ((Δ : ℝ) + 1) *
            Real.log (max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1)) := by
  let m : ℕ := Fintype.card V
  let ε₀ : ℝ := min ε 1
  let m₁ : ℝ := max (m : ℝ) 1
  let m₂ : ℝ := max (m : ℝ) 2
  let δ : ℝ := ε₀ / (2 * m₁)
  let X : ℝ := m₂ * (N : ℝ) / ε₀
  have hε₀pos : 0 < ε₀ := lt_min hε one_pos
  have hε₀1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀ε : ε₀ ≤ ε := min_le_left ε 1
  have hm₁1 : 1 ≤ m₁ := le_max_right _ _
  have hm₁m : (m : ℝ) ≤ m₁ := le_max_left _ _
  have hm₂2 : 2 ≤ m₂ := le_max_right _ _
  have hm₂m : (m : ℝ) ≤ m₂ := le_max_left _ _
  have hm₁_le : m₁ ≤ m₂ := max_le_max_left _ (by norm_num)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hX4 : 4 ≤ X := by
    have h1 : 4 ≤ m₂ * (N : ℝ) := by nlinarith
    have h2 : 4 ≤ m₂ * (N : ℝ) / ε₀ := (le_div_iff₀ hε₀pos).mpr (by nlinarith)
    exact h2
  have hXpos : 0 < X := by linarith
  have hlogX_ge : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX4
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlog4_pos hlogX_ge
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have hdiv : ε₀ / (2 * m₁) ≤ 1 / 2 := div_le_div₀ (by norm_num) hε₀1 (by norm_num) (by linarith)
    linarith
  have hmδ_le : (m : ℝ) * δ ≤ ε₀ / 2 := by
    have hmul : (m : ℝ) * δ ≤ m₁ * δ := mul_le_mul_of_nonneg_right hm₁m hδpos.le
    have heq : m₁ * δ = ε₀ / 2 := by
      dsimp only [δ]
      have hm₁ne : m₁ ≠ 0 := by linarith
      field_simp
    linarith
  have hmδ_half : (m : ℝ) * δ ≤ 1 / 2 := le_trans hmδ_le (by linarith)
  have harg_le : ((N : ℝ) + 1) / δ ≤ X ^ 2 := by
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have hnum : ((N : ℝ) + 1) / δ = 2 * m₁ * ((N : ℝ) + 1) / ε₀ := by
      dsimp only [δ]
      field_simp
    have h4X : 4 * X ≤ X ^ 2 := by nlinarith
    have hle1 : 2 * m₁ * ((N : ℝ) + 1) / ε₀ ≤ 4 * X := by
      have hmul1 : 2 * m₁ * ((N : ℝ) + 1) ≤ 4 * (m₂ * (N : ℝ)) := by nlinarith
      dsimp only [X]
      rw [mul_div_assoc' 4 (m₂ * (N : ℝ)) ε₀]
      exact div_le_div_of_nonneg_right hmul1 hε₀pos.le
    linarith
  have hk_choice : ∃ k : ℕ,
      (k : ℝ) ≤ (if c = 0 then 1 / Real.log 4
        else 2 / (-Real.log c) + 2 / Real.log 4) * Real.log X ∧
      c ^ k ≤ δ / ((allowedUpper α N : ℝ) + 1) := by
    by_cases hc_zero : c = 0
    · subst hc_zero
      refine ⟨1, ?_, ?_⟩
      · simp only [↓reduceIte, Nat.cast_one]
        calc
          (1 : ℝ) = (1 / Real.log 4) * Real.log 4 := (one_div_mul_cancel hlog4_pos.ne').symm
          _ ≤ (1 / Real.log 4) * Real.log X :=
              mul_le_mul_of_nonneg_left hlogX_ge (by positivity)
      · rw [pow_one]
        positivity
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
      have hlogc_neg : Real.log c < 0 := Real.log_neg hcpos hc1
      have hneglog_pos : 0 < -Real.log c := neg_pos.mpr hlogc_neg
      let r : ℝ := Real.log (((N : ℝ) + 1) / δ) / (-Real.log c)
      have hNδ_ge1 : 1 ≤ ((N : ℝ) + 1) / δ := by
        rw [one_le_div hδpos]
        linarith
      have hlog_nn : 0 ≤ Real.log (((N : ℝ) + 1) / δ) := Real.log_nonneg hNδ_ge1
      have hr0 : 0 ≤ r := div_nonneg hlog_nn hneglog_pos.le
      let k : ℕ := Nat.ceil r + 1
      refine ⟨k, ?_, ?_⟩
      · have hceil_lt : (Nat.ceil r : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
        have hk_le : (k : ℝ) ≤ r + 2 := by
          dsimp only [k]
          push_cast
          linarith
        have hr_le : r ≤ (2 / (-Real.log c)) * Real.log X := by
          have hlog_le : Real.log (((N : ℝ) + 1) / δ) ≤ 2 * Real.log X := by
            have h1 := Real.log_le_log (div_pos (by linarith) hδpos) harg_le
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          dsimp only [r]
          calc
            Real.log (((N : ℝ) + 1) / δ) / (-Real.log c)
                ≤ (2 * Real.log X) / (-Real.log c) :=
                  div_le_div_of_nonneg_right hlog_le hneglog_pos.le
            _ = (2 / (-Real.log c)) * Real.log X := by ring
        have h2_le : (2 : ℝ) ≤ (2 / Real.log 4) * Real.log X := by
          calc
            (2 : ℝ) = (2 / Real.log 4) * Real.log 4 := by field_simp [hlog4_pos.ne']
            _ ≤ (2 / Real.log 4) * Real.log X :=
                mul_le_mul_of_nonneg_left hlogX_ge (by positivity)
        rw [ite_eq_right (fun h ↦ hc_zero h)]
        nlinarith
      · have hk_ge : r ≤ (k : ℝ) := by
          dsimp only [k]
          push_cast
          linarith [Nat.le_ceil r]
        have hcpow : c ^ k ≤ Real.exp (-Real.log (((N : ℝ) + 1) / δ)) := by
          have h1 : c ^ k = Real.exp ((k : ℝ) * Real.log c) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hcpos, mul_comm]
          have h2 : (k : ℝ) * Real.log c ≤ r * Real.log c :=
            mul_le_mul_of_nonpos_right hk_ge hlogc_neg.le
          have h3 : r * Real.log c = -Real.log (((N : ℝ) + 1) / δ) := by
            dsimp only [r]
            have hne : Real.log c ≠ 0 := hlogc_neg.ne
            field_simp
          rw [h1]
          exact Real.exp_le_exp.mpr (h2.trans_eq h3)
        have hexp_eq : Real.exp (-Real.log (((N : ℝ) + 1) / δ)) = δ / ((N : ℝ) + 1) := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hδpos), inv_div]
        have hM_le : (allowedUpper α N : ℝ) + 1 ≤ (N : ℝ) + 1 := by
          have := Nat.cast_le (α := ℝ).mpr (allowedUpper_le hα0 N)
          linarith
        have hdiv_le : δ / ((N : ℝ) + 1) ≤ δ / ((allowedUpper α N : ℝ) + 1) :=
          div_le_div_of_nonneg_left hδpos.le (by positivity) hM_le
        linarith
  obtain ⟨k, hk_log, hk_pow⟩ := hk_choice
  have hprob_err : ∀ (β : V → Option ℕ) (v : V),
      IsFeasibleAssign G Finset.univ (allowedUpper α N) N β → β v = none →
      |approxProb G Finset.univ k v α 0 N β -
          marginalProb G Finset.univ (allowedUpper α N) N β v 0| ≤
        δ / ((allowedUpper α N : ℝ) + 1) :=
    fun β v hβ hv ↦ le_trans (hprob_bound k β v hβ hv) hk_pow
  have hratio := approxZ_ratio_bounds_of_prob_err G k hα0 hα1 N hδpos.le hδ1 hmδ_half hprob_err
  refine ⟨k, hk_log, hratio.1, ?_, ?_, ?_⟩
  · linarith [hratio.2.1]
  · linarith [hratio.2.2]
  · have hwork := approxZWork_le G k hα0 N Δ hΔ
    set K₀ : ℝ := if c = 0 then 1 / Real.log 4 else 2 / (-Real.log c) + 2 / Real.log 4
    set P : ℝ := (((Δ : ℝ) + 2) * ((N : ℝ) + 1) ^ (Δ + 1)) ^ (k + 1)
    have hworkR : (approxZWork G k α N : ℝ) ≤ (m : ℝ) * P + 1 := by
      simpa [m, P] using (Nat.cast_le (α := ℝ)).mpr hwork
    have hbase_le : ((Δ : ℝ) + 2) * ((N : ℝ) + 1) ^ (Δ + 1) ≤ (N : ℝ) ^ (3 * (Δ + 1)) := by
      have hΔ2 : (Δ : ℝ) + 2 ≤ (N : ℝ) ^ (Δ + 1) := by
        have hnat : ∀ d : ℕ, d + 2 ≤ 2 ^ (d + 1) := fun d ↦ by
          induction d with
          | zero => norm_num
          | succ d ih =>
            have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
            rw [pow_succ']
            omega
        have h2N : (2 ^ (Δ + 1) : ℕ) ≤ N ^ (Δ + 1) := Nat.pow_le_pow_left hN2 (Δ + 1)
        exact_mod_cast (hnat Δ).trans h2N
      have hN1 : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
        have hN_nat : N + 1 ≤ N * N := by
          have h2N : 2 * N ≤ N * N := Nat.mul_le_mul_right N hN2
          omega
        exact_mod_cast (by simpa [sq] using hN_nat)
      have hN1pow : ((N : ℝ) + 1) ^ (Δ + 1) ≤ (N : ℝ) ^ (2 * (Δ + 1)) := by
        calc
          ((N : ℝ) + 1) ^ (Δ + 1) ≤ ((N : ℝ) ^ 2) ^ (Δ + 1) :=
              pow_le_pow_left₀ (by positivity) hN1 (Δ + 1)
          _ = (N : ℝ) ^ (2 * (Δ + 1)) := by rw [← pow_mul, mul_comm]
      calc
        ((Δ : ℝ) + 2) * ((N : ℝ) + 1) ^ (Δ + 1)
            ≤ (N : ℝ) ^ (Δ + 1) * (N : ℝ) ^ (2 * (Δ + 1)) :=
              mul_le_mul hΔ2 hN1pow (by positivity) (by positivity)
        _ = (N : ℝ) ^ (3 * (Δ + 1)) := by rw [← pow_add]; ring_nf
    have hpow_le : P ≤ (N : ℝ) ^ (3 * (Δ + 1) * (k + 1)) := by
      dsimp only [P]
      calc
        (((Δ : ℝ) + 2) * ((N : ℝ) + 1) ^ (Δ + 1)) ^ (k + 1)
            ≤ ((N : ℝ) ^ (3 * (Δ + 1))) ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity) hbase_le (k + 1)
        _ = (N : ℝ) ^ (3 * (Δ + 1) * (k + 1)) := by rw [← pow_mul]
    have hpre_ge : (1 : ℝ) ≤ ((Δ : ℝ) + 2) * ((N : ℝ) + 1) ^ (Δ + 1) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
      have h2 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (Δ + 1) := one_le_pow₀ h1
      have h3 : (2 : ℝ) ≤ (Δ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
      have := mul_le_mul h3 h2 zero_le_one (by positivity)
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ P := by
      dsimp only [P]
      exact one_le_pow₀ hpre_ge
    have h2m2_le_X : 2 * m₂ ≤ X := by
      have hm2N : 2 * m₂ ≤ m₂ * (N : ℝ) := by
        rw [mul_comm (2 : ℝ) m₂]
        exact mul_le_mul_of_nonneg_left hN2R (by linarith)
      have hm2ε : (2 * m₂) * ε₀ ≤ m₂ * (N : ℝ) := by
        calc
          (2 * m₂) * ε₀ ≤ (2 * m₂) * 1 := mul_le_mul_of_nonneg_left hε₀1 (by linarith)
          _ = 2 * m₂ := mul_one _
          _ ≤ m₂ * (N : ℝ) := hm2N
      dsimp only [X]
      exact (le_div_iff₀ hε₀pos).mpr hm2ε
    have hm1_le_2m2 : (m : ℝ) + 1 ≤ 2 * m₂ := by linarith
    have hwork_X : (approxZWork G k α N : ℝ) ≤ X * (N : ℝ) ^ (3 * (Δ + 1) * (k + 1)) := by
      have hP0 : 0 ≤ P := by positivity
      calc
        (approxZWork G k α N : ℝ) ≤ (m : ℝ) * P + 1 := hworkR
        _ ≤ (m : ℝ) * P + P := by linarith
        _ = ((m : ℝ) + 1) * P := by ring
        _ ≤ (2 * m₂) * P := mul_le_mul_of_nonneg_right hm1_le_2m2 hP0
        _ ≤ X * (N : ℝ) ^ (3 * (Δ + 1) * (k + 1)) :=
            mul_le_mul h2m2_le_X hpow_le hP0 hXpos.le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le_N : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2R
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlog2_le_N
    have h1_le_logX : (1 : ℝ) ≤ (1 / Real.log 4) * Real.log X := by
      calc
        (1 : ℝ) = (1 / Real.log 4) * Real.log 4 := (one_div_mul_cancel hlog4_pos.ne').symm
        _ ≤ (1 / Real.log 4) * Real.log X :=
            mul_le_mul_of_nonneg_left hlogX_ge (by positivity)
    have hk_K0 : (k : ℝ) ≤ K₀ * Real.log X := hk_log
    have hk1_le : (k : ℝ) + 1 ≤ (K₀ + 1 / Real.log 4) * Real.log X := by linarith
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
    have hX_log_le : Real.log X ≤ (1 / Real.log 2) * Real.log X * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog2_le_N hlogX_pos.le
      calc
        Real.log X = (Real.log X * Real.log 2) / Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (Real.log X * Real.log (N : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right hmul hlog2_pos.le
        _ = (1 / Real.log 2) * Real.log X * Real.log (N : ℝ) := by ring
    have hexp_eq : X * (N : ℝ) ^ (3 * (Δ + 1) * (k + 1)) =
        Real.exp (Real.log X + (3 * ((Δ : ℝ) + 1) * ((k : ℝ) + 1)) * Real.log (N : ℝ)) := by
      have hpow_rpow : (N : ℝ) ^ (3 * (Δ + 1) * (k + 1)) =
          Real.exp ((3 * ((Δ : ℝ) + 1) * ((k : ℝ) + 1)) * Real.log (N : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos, mul_comm]
        push_cast
        rfl
      rw [hpow_rpow, Real.exp_add, Real.exp_log hXpos]
    have hcoeff_log : Real.log X + (3 * ((Δ : ℝ) + 1) * ((k : ℝ) + 1)) * Real.log (N : ℝ) ≤
        ((3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) *
          Real.log (N : ℝ) := by
      have h1 : Real.log X ≤
          ((1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X) * Real.log (N : ℝ) := by
        have hnonneg : 0 ≤ (1 / Real.log 2) * Real.log X * Real.log (N : ℝ) := by positivity
        calc
          Real.log X ≤ (1 / Real.log 2) * Real.log X * Real.log (N : ℝ) := hX_log_le
          _ = 1 * ((1 / Real.log 2) * Real.log X * Real.log (N : ℝ)) := (one_mul _).symm
          _ ≤ ((Δ : ℝ) + 1) * ((1 / Real.log 2) * Real.log X * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hΔ1 hnonneg
          _ = ((1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X) * Real.log (N : ℝ) := by ring
      have h2 : (3 * ((Δ : ℝ) + 1) * ((k : ℝ) + 1)) * Real.log (N : ℝ) ≤
          ((3 / Real.log 4 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) * Real.log (N : ℝ) := by
        have hfac : 0 ≤ 3 * ((Δ : ℝ) + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1_le hfac)
          hlogN_pos.le
        calc
          (3 * ((Δ : ℝ) + 1) * ((k : ℝ) + 1)) * Real.log (N : ℝ)
              ≤ (3 * ((Δ : ℝ) + 1) * ((K₀ + 1 / Real.log 4) * Real.log X)) *
                  Real.log (N : ℝ) := hmul
          _ = ((3 / Real.log 4 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) *
                Real.log (N : ℝ) := by ring
      calc
        Real.log X + (3 * ((Δ : ℝ) + 1) * ((k : ℝ) + 1)) * Real.log (N : ℝ)
            ≤ ((1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X) * Real.log (N : ℝ) +
                ((3 / Real.log 4 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) * Real.log (N : ℝ) :=
              add_le_add h1 h2
        _ = ((3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) *
              Real.log (N : ℝ) := by ring
    have hrhs_final : (approxZWork G k α N : ℝ) ≤
        (N : ℝ) ^ ((3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) := by
      rw [Real.rpow_def_of_pos hNpos]
      have hle := Real.exp_le_exp.mpr hcoeff_log
      rw [← hexp_eq] at hle
      have hmul_comm :
          Real.log (N : ℝ) * ((3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀) *
            ((Δ : ℝ) + 1) * Real.log X) =
          ((3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) *
            Real.log (N : ℝ) := mul_comm _ _
      rw [hmul_comm]
      exact le_trans hwork_X hle
    have hexp_mon :
        (N : ℝ) ^ ((3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) ≤
          (N : ℝ) ^ ((3 + 2 / Real.log 2 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
        have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hlt := Real.log_lt_log (Real.exp_pos 1) hexp1
        rw [Real.log_exp] at hlt
        linarith
      have hdiv : 3 / Real.log 4 ≤ 3 := div_le_self (by norm_num) hlog4_ge1
      have h12 : 1 / Real.log 2 ≤ 2 / Real.log 2 :=
        div_le_div_of_nonneg_right (by norm_num) hlog2_pos.le
      have h3 : 3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀ ≤ 3 + 2 / Real.log 2 + 3 * K₀ :=
        add_le_add (add_le_add hdiv h12) le_rfl
      have hfac : 0 ≤ ((Δ : ℝ) + 1) * Real.log X := by positivity
      calc
        (3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X
            = (3 / Real.log 4 + 1 / Real.log 2 + 3 * K₀) * (((Δ : ℝ) + 1) * Real.log X) := by ring
        _ ≤ (3 + 2 / Real.log 2 + 3 * K₀) * (((Δ : ℝ) + 1) * Real.log X) :=
            mul_le_mul_of_nonneg_right h3 hfac
        _ = (3 + 2 / Real.log 2 + 3 * K₀) * ((Δ : ℝ) + 1) * Real.log X := by ring
    exact le_trans hrhs_final hexp_mon

/-- Arbitrary-precision deterministic counting theorem via Algorithm 2 (`ApproxZ`): for any
degree bound `Δ` and `α ∈ (alphaThreshold Δ, 1 / 2]`, there exists `K > 0` such
that for every finite graph `G` of maximum degree `≤ Δ`, every `N ≥ 2`, and every `ε > 0`,
some depth `k ≤ K * log(max(|V|, 2) * N / min(ε, 1))` produces a `(1 ± ε)`-approximation to
`Z(G, α, N)` in `N ^ (K * (Δ + 1) * log(max(|V|, 2) * N / min(ε, 1)))` work. -/
theorem approxZ_eps (Δ : ℕ) {α : ℝ} (hα : alphaThreshold Δ < α) (hα1 : α ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ w, G.degree w ≤ Δ) →
        ∀ (N : ℕ), 2 ≤ N → ∀ {ε : ℝ}, 0 < ε →
          ∃ k : ℕ,
            (k : ℝ) ≤ K * Real.log (max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1) ∧
            let Z : ℝ := partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none)
            0 < Z ∧
            1 - ε ≤ approxZ G k α N / Z ∧
            approxZ G k α N / Z ≤ 1 + ε ∧
            (approxZWork G k α N : ℝ) ≤
              (N : ℝ) ^ (K * ((Δ : ℝ) + 1) *
                Real.log (max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1)) := by
  have hα0 : 0 ≤ α := by
    by_cases hΔ : Δ = 0
    · subst hΔ
      rw [alphaThreshold_zero] at hα
      exact hα.le
    · exact (lt_trans (alphaThreshold_pos (Nat.pos_of_ne_zero hΔ)) hα).le
  obtain ⟨c, hc0, hc1, hc_bound⟩ := approxProb_error_bound_uniform Δ hα hα1
  let K₀ : ℝ := if c = 0 then 1 / Real.log 4 else 2 / (-Real.log c) + 2 / Real.log 4
  let K : ℝ := 3 + 2 / Real.log 2 + 3 * K₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK₀_pos : 0 < K₀ := by
    dsimp only [K₀]
    split_ifs with hc
    · positivity
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      have hneg : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hcpos hc1)
      positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have h32_nn : 0 ≤ 3 + 2 / Real.log 2 := by positivity
  have hK₀_le_K : K₀ ≤ K := by dsimp only [K]; linarith [h32_nn, hK₀_pos]
  refine ⟨K, hK_pos, ?_⟩
  intro V _ _ G _ hΔ N hN2 ε hε
  obtain ⟨k, hk_log, hZ, hlow, hhigh, hwork⟩ :=
    approxZ_eps_of_contraction G hα0 hα1 hN2 hΔ hc0 hc1
      (fun k' β v hβ hvn ↦ hc_bound G Finset.univ k' v 0 N hN2 hβ hΔ (Finset.mem_univ v) hvn) hε
  have hXpos : 0 < Real.log (max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1) := by
    have hε₀pos : 0 < min ε 1 := lt_min hε one_pos
    have hε₀1 : min ε 1 ≤ 1 := min_le_right ε 1
    have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hm2 : (2 : ℝ) ≤ max (Fintype.card V : ℝ) 2 := le_max_right _ _
    have h4 : (4 : ℝ) ≤ max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1 := by
      rw [le_div_iff₀ hε₀pos]
      nlinarith
    exact Real.log_pos (by linarith)
  have hk_log' : (k : ℝ) ≤ K * Real.log (max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1) :=
    le_trans hk_log (mul_le_mul_of_nonneg_right hK₀_le_K hXpos.le)
  exact ⟨k, hk_log', hZ, hlow, hhigh, hwork⟩

/-- **Theorem 17 (Counting Algorithm)** (`sections/algorithms.tex:109–127`,
repaired upper bound `1 + 1 / m`): for any graph `G` with
`m ≥ 1` vertices and maximum degree `≤ Δ`, any `α ∈ (alphaThreshold Δ, 1 / 2]`, and any `N ≥ 2`,
Algorithm 2 (`ApproxZ`) with depth `k ≤ K * log(m * N)` outputs an estimate satisfying
`1 - 1 / m ≤ approxZ / Z ≤ 1 + 1 / m` in `N ^ (K * (Δ + 1) * log(m * N))` work. -/
theorem approxZ_one_div_m (Δ : ℕ) {α : ℝ} (hα : alphaThreshold Δ < α) (hα1 : α ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ w, G.degree w ≤ Δ) → 1 ≤ Fintype.card V →
        ∀ (N : ℕ), 2 ≤ N →
          ∃ k : ℕ,
            (k : ℝ) ≤ K * Real.log ((Fintype.card V : ℝ) * (N : ℝ)) ∧
            let Z : ℝ := partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none)
            0 < Z ∧
            1 - 1 / (Fintype.card V : ℝ) ≤ approxZ G k α N / Z ∧
            approxZ G k α N / Z ≤ 1 + 1 / (Fintype.card V : ℝ) ∧
            (approxZWork G k α N : ℝ) ≤
              (N : ℝ) ^ (K * ((Δ : ℝ) + 1) * Real.log ((Fintype.card V : ℝ) * (N : ℝ))) := by
  obtain ⟨K, hK, heps⟩ := approxZ_eps Δ hα hα1
  refine ⟨2 * K, by linarith, ?_⟩
  intro V _ _ G _ hΔ hm1 N hN2
  let m : ℕ := Fintype.card V
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hε : 0 < (1 : ℝ) / (m : ℝ) := by positivity
  have hε1 : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1R hm_pos.le
  obtain ⟨k, hk_log, hZ, hlow, hhigh, hwork⟩ := heps G hΔ N hN2 hε
  have hmin : min ((1 : ℝ) / (m : ℝ)) 1 = 1 / (m : ℝ) := min_eq_left hε1
  have hm2 : max (m : ℝ) 2 ≤ 2 * (m : ℝ) := max_le (by linarith) (by linarith)
  have harg_le : max (m : ℝ) 2 * (N : ℝ) / min ((1 : ℝ) / (m : ℝ)) 1 ≤
      ((m : ℝ) * (N : ℝ)) ^ 2 := by
    rw [hmin, div_div_eq_mul_div, div_one]
    calc
      max (m : ℝ) 2 * (N : ℝ) * (m : ℝ) ≤ (2 * (m : ℝ)) * (N : ℝ) * (m : ℝ) := by
          gcongr
      _ = 2 * ((m : ℝ) ^ 2 * (N : ℝ)) := by ring
      _ ≤ (N : ℝ) * ((m : ℝ) ^ 2 * (N : ℝ)) := mul_le_mul_of_nonneg_right hN2R (by positivity)
      _ = ((m : ℝ) * (N : ℝ)) ^ 2 := by ring
  have harg_pos : 0 < max (m : ℝ) 2 * (N : ℝ) / min ((1 : ℝ) / (m : ℝ)) 1 := by
    rw [hmin]
    positivity
  have hlog_le :
      Real.log (max (m : ℝ) 2 * (N : ℝ) / min ((1 : ℝ) / (m : ℝ)) 1) ≤
        2 * Real.log ((m : ℝ) * (N : ℝ)) := by
    have h1 := Real.log_le_log harg_pos harg_le
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  refine ⟨k, ?_, hZ, hlow, hhigh, ?_⟩
  · calc
      (k : ℝ) ≤ K * Real.log (max (m : ℝ) 2 * (N : ℝ) / min ((1 : ℝ) / (m : ℝ)) 1) := hk_log
      _ ≤ K * (2 * Real.log ((m : ℝ) * (N : ℝ))) := mul_le_mul_of_nonneg_left hlog_le hK.le
      _ = 2 * K * Real.log ((m : ℝ) * (N : ℝ)) := by ring
  · refine le_trans hwork (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    have hfac : 0 ≤ K * ((Δ : ℝ) + 1) := by positivity
    calc
      K * ((Δ : ℝ) + 1) * Real.log (max (m : ℝ) 2 * (N : ℝ) / min ((1 : ℝ) / (m : ℝ)) 1)
          ≤ K * ((Δ : ℝ) + 1) * (2 * Real.log ((m : ℝ) * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_le hfac
      _ = 2 * K * ((Δ : ℝ) + 1) * Real.log ((m : ℝ) * (N : ℝ)) := by ring

/-- When `α N` is an exact integer (`α * N = alphaFloor α N`), Algorithm 2 (`ApproxZ`) achieves
a `(1 ± ε)`-approximation for *every* `N ≥ 2` (special case of `approxZ_eps`). -/
theorem approxZ_eps_of_int (Δ : ℕ) {α : ℝ} (hα : alphaThreshold Δ < α) (hα1 : α ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ w, G.degree w ≤ Δ) →
        ∀ (N : ℕ), 2 ≤ N → α * (N : ℝ) = (alphaFloor α N : ℝ) → ∀ {ε : ℝ}, 0 < ε →
          ∃ k : ℕ,
            (k : ℝ) ≤ K * Real.log (max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1) ∧
            let Z : ℝ := partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none)
            0 < Z ∧
            1 - ε ≤ approxZ G k α N / Z ∧
            approxZ G k α N / Z ≤ 1 + ε ∧
            (approxZWork G k α N : ℝ) ≤
              (N : ℝ) ^ (K * ((Δ : ℝ) + 1) *
                Real.log (max (Fintype.card V : ℝ) 2 * (N : ℝ) / min ε 1)) := by
  obtain ⟨K, hK, heps⟩ := approxZ_eps Δ hα hα1
  exact ⟨K, hK, fun G _ hΔ N hN2 _ ε hε ↦ heps G hΔ N hN2 hε⟩

/-- Degenerate `N = 1` case for `0 < α ≤ 1 / 2`: `⌊(1 - α) · 1⌋ = 0`, so `Z(G, α, 1) = 1`
and `approxZ G 0 α 1 = 1` exactly in `|V| + 1` operations. -/
theorem approxZ_one_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 < α) (_hα1 : α ≤ 1 / 2) :
    partitionFn G Finset.univ (allowedUpper α 1) 1 (fun _ ↦ none) = 1 ∧
      approxZ G 0 α 1 = 1 ∧
      approxZWork G 0 α 1 = Fintype.card V + 1 := by
  have hM0 : allowedUpper α 1 = 0 := by
    rw [allowedUpper_def, Nat.cast_one, mul_one]
    exact Nat.floor_eq_zero.mpr (by linarith)
  have hZ : partitionFn G Finset.univ (allowedUpper α 1) 1 (fun _ ↦ none) = 1 := by
    rw [hM0, partitionFn_def, Finset.card_eq_one]
    refine ⟨fun _ ↦ 0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · rw [mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
      refine ⟨fun _ _ ↦ le_rfl, fun _ hv ↦ absurd (Finset.mem_univ _) hv,
        fun _ _ _ _ _ ↦ by omega, fun _ _ _ hc ↦ by cases hc⟩
    · intro x hx
      rw [mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx
      ext v
      exact Nat.eq_zero_of_le_zero (hx.1 v (Finset.mem_univ v))
  let vs : List V := (Finset.univ : Finset V).toList
  have hlen : vs.length = Fintype.card V := by simp [vs, Finset.length_toList]
  have hβ₀ : IsFeasibleAssign G Finset.univ (allowedUpper α 1) 1 (fun _ ↦ none) := by
    rw [isFeasibleAssign_def]
    exact ⟨(fun _ _ _ h ↦ by cases h), (fun _ _ _ _ _ _ _ h₁ _ ↦ by cases h₁)⟩
  have happrox : approxZ G 0 α 1 = 1 := by
    rw [approxZ_eq_prod_inv]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hfeas : IsFeasibleAssign G Finset.univ (allowedUpper α 1) 1
        (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)) :=
      isFeasibleAssign_prefixZeroAssign (allowedUpper_le hα0.le 1) hβ₀ (vs.take i.1)
    rw [approxProb_zero]
    dsimp only
    have hmin0 : min (allowedUpper α 1)
        (1 - maxNeighborConstraint G Finset.univ
          (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)) vs[i.1]) = 0 := by
      rw [hM0]; exact min_eq_left (Nat.zero_le _)
    rw [hmin0, ite_eq_right (not_or.mpr ⟨not_not.mpr hfeas, not_not.mpr le_rfl⟩)]
    norm_num
  have hwork : approxZWork G 0 α 1 = Fintype.card V + 1 := by
    rw [approxZWork_def, approxZWithWork]
    dsimp only
    rw [approxZLoopWithWork_snd_eq_sum]
    have hsum : ∑ i : Fin vs.length,
        approxProbWork G Finset.univ 0 vs[i.1] α 0 1
          (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)) = vs.length := by
      have hconst : ∀ i : Fin vs.length,
          approxProbWork G Finset.univ 0 vs[i.1] α 0 1
            (prefixZeroAssign (fun _ ↦ none) (vs.take i.1)) = 1 := fun i ↦
        approxProbWork_zero _ _ _ _ _ _ _
      simp [hconst]
    rw [hsum, hlen, add_comm]
  exact ⟨hZ, happrox, hwork⟩

end CountingTheorems

end Papers.arxiv_2312_03906

