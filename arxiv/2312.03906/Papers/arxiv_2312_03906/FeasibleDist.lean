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

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2312_03906.Recursion

import Mathlib.Algebra.BigOperators.Fin

/-!
# Feasible Probability and Marginal Distributions

Formalizes feasible probability distributions, feasible marginal distributions, true marginal
feasibility, closure under the recursion operator $f_{n,b}$, linear interpolations, and the
outcome and probability bounds from Section 3.2 of Gamarnik--Smedira (`arXiv:2312.03906v1`).

## Main declarations

- `takePrefixAssign`: prefix assignment operator along the first `k` vertices of `vs`.
- `IsFeasibleProbDist`, `IsFeasibleMarginalDist`: feasibility predicates allowing `0` values on
  infeasible extensions (`n > N - b` or infeasible prefixes).
- `trueMarginals_isFeasibleMarginalDist`: the true Gibbs marginals form a feasible marginal
  distribution.
- `recursionDenom_ge_alphaFloor_add_one`, `closure_recursionMap`: denominator lower bound
  $L_b(\mathbf{y}) \ge \lfloor \alpha N \rfloor + 1$ and closure of feasible distributions under
  `recursionMap`.
- `linear_interpolation_probDist`, `linear_interpolation_marginalDist`: convex interpolation
  closure.
- `feasibleProbDist_le_inv_alphaFloor_add_one`, `feasibleProbDist_le_inv_alpha_mul`:
  Lemma `\label{outcome}` ($y_i \le 1/(\lfloor \alpha N \rfloor + 1) < 1/(\alpha N)$).
- `feasibleProbDist_sum_alphaFloor_bounds`, `feasibleProbDist_sum_alphaFloor_ge_ratio`: sharp
  unconditional and integer-$\alpha N$ versions of Lemma `\label{probability}`.

## Source correspondence

- `sections/preliminaries.tex`: Definition
  `\label{feasible marginal distribution}` (lines 62–74), Lemmas `\label{closure f}`
  (lines 82–91), `\label{linear interpolations}` (lines 93–95), `\label{outcome}`
  (lines 100–107), and `\label{probability}` (lines 110–119).

## Formalization Notes

- Definition `\label{feasible marginal distribution}` (`preliminaries.tex:63`) asks for
  $w_k > 0$, whereas infeasible values $n > N - b$ have marginal probability $0$;
  `IsFeasibleProbDist` enforces $w_k \ge 0$ and vanishing above $\lfloor (1 - \alpha) N \rfloor$.
- Lemma `\label{probability}` (`preliminaries.tex:113`) fails for non-integer $\alpha N$; we
  prove both the sharp unconditional floor bound and the original bound when
  $\alpha N \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Prefix Assignments and Tuple Utilities -/

section PrefixHelpers

variable {V : Type*}

private lemma assignPrefix_append_nat [DecidableEq V] (β : V → Option ℕ) :
    ∀ (l₁ l₂ : List V) (f : ℕ → ℕ),
      assignPrefix β (l₁ ++ l₂) (fun i ↦ f i.1) =
        assignPrefix (assignPrefix β l₁ (fun i ↦ f i.1)) l₂
          (fun i ↦ f (l₁.length + i.1))
  | [], l₂, f => by
    simp only [List.nil_append, assignPrefix_nil, List.length_nil, Nat.zero_add]
  | v :: ws, l₂, f => by
    change assignPrefix β (v :: (ws ++ l₂)) (fun i ↦ f i.1) =
      assignPrefix (assignPrefix β (v :: ws) (fun i ↦ f i.1)) l₂
        (fun i ↦ f ((v :: ws).length + i.1))
    rw [assignPrefix_cons, assignPrefix_cons]
    simp only [Fin.val_zero, Fin.val_succ, List.length_cons]
    have h := assignPrefix_append_nat (Function.update β v (some (f 0))) ws l₂
      (fun k ↦ f (k + 1))
    have h1 : (fun i : Fin (ws ++ l₂).length ↦ f (i.1 + 1)) =
        fun i : Fin (ws ++ l₂).length ↦ (fun k ↦ f (k + 1)) i.1 := rfl
    have h2 : (fun i : Fin ws.length ↦ f (i.1 + 1)) =
        fun i : Fin ws.length ↦ (fun k ↦ f (k + 1)) i.1 := rfl
    have h3 : (fun i : Fin l₂.length ↦ f (ws.length + 1 + i.1)) =
        fun i : Fin l₂.length ↦ (fun k ↦ f (k + 1)) (ws.length + i.1) := by
      funext i; congr 1; omega
    rw [h1, h2, h3]
    exact h

private lemma assignPrefix_eq_of_list_eq [DecidableEq V] (β : V → Option ℕ)
    {l₁ l₂ : List V} (hl : l₁ = l₂) (f : ℕ → ℕ) :
    assignPrefix β l₁ (fun i ↦ f i.1) = assignPrefix β l₂ (fun i ↦ f i.1) := by
  subst hl; rfl

/-- Prefix assignment along the first `k` vertices of `vs` using `p : Fin k → ℕ`. -/
def takePrefixAssign [DecidableEq V] (β : V → Option ℕ) (vs : List V) (k : ℕ)
    (p : Fin k → ℕ) : V → Option ℕ :=
  assignPrefix β (vs.take k) fun i ↦
    p ⟨i.1, Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _)⟩

lemma takePrefixAssign_def [DecidableEq V] (β : V → Option ℕ) (vs : List V) (k : ℕ)
    (p : Fin k → ℕ) :
    takePrefixAssign β vs k p =
      assignPrefix β (vs.take k) fun i ↦
        p ⟨i.1, Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _)⟩ := by rfl

@[simp]
lemma takePrefixAssign_zero [DecidableEq V] (β : V → Option ℕ) (vs : List V) (p : Fin 0 → ℕ) :
    takePrefixAssign β vs 0 p = β := by
  simp [takePrefixAssign_def, assignPrefix_nil]

lemma takePrefixAssign_succ [DecidableEq V] (β : V → Option ℕ) (vs : List V)
    {k : ℕ} (hk : k < vs.length) (p : Fin k → ℕ) (x : ℕ) :
    takePrefixAssign β vs (k + 1) (Fin.snoc p x) =
      Function.update (takePrefixAssign β vs k p) vs[k] (some x) := by
  let f : ℕ → ℕ := fun i ↦ if h : i < k + 1 then (Fin.snoc p x : Fin (k + 1) → ℕ) ⟨i, h⟩ else 0
  have htake : vs.take (k + 1) = vs.take k ++ [vs[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  have hlen : (vs.take k).length = k := List.length_take_of_le hk.le
  rw [takePrefixAssign_def, takePrefixAssign_def]
  have h0 :
      (assignPrefix β (vs.take (k + 1)) fun i ↦
        (Fin.snoc p x : Fin (k + 1) → ℕ) ⟨i.1, Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _)⟩) =
      assignPrefix β (vs.take (k + 1)) (fun i ↦ f i.1) := by
    congr 1; funext i
    have hi : i.1 < k + 1 := Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _)
    simp only [f, dite_eq_left_of_eq_true (eq_true hi)]
  rw [h0, assignPrefix_eq_of_list_eq β htake f, assignPrefix_append_nat]
  have hleft :
      assignPrefix β (vs.take k) (fun i ↦ f i.1) =
        assignPrefix β (vs.take k) fun i ↦
          p ⟨i.1, Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _)⟩ := by
    congr 1; funext i
    have hik : i.1 < k := by simpa [hlen] using i.2
    simp only [f, dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt hik))]
    change (Fin.snoc p x : Fin (k + 1) → ℕ) (Fin.castSucc ⟨i.1, hik⟩) = p ⟨i.1, hik⟩
    rw [Fin.snoc_castSucc]
  have hright :
      (fun i : Fin ([vs[k]] : List V).length ↦ f ((vs.take k).length + i.1)) = fun _ ↦ x := by
    funext i
    have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
    simp only [f, hlen, hi0, Nat.add_zero, dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self k))]
    change (Fin.snoc p x : Fin (k + 1) → ℕ) (Fin.last k) = x
    rw [Fin.snoc_last]
  rw [hleft, hright, assignPrefix_cons, assignPrefix_nil]

lemma takePrefixAssign_succ_eq_init [DecidableEq V] (β : V → Option ℕ) (vs : List V)
    {k : ℕ} (hk : k < vs.length) (tup : Fin (k + 1) → ℕ) :
    takePrefixAssign β vs (k + 1) tup =
      Function.update (takePrefixAssign β vs k (Fin.init tup)) vs[k] (some (tup (Fin.last k))) := by
  conv_lhs => rw [← Fin.snoc_init_self tup]
  exact takePrefixAssign_succ β vs hk (Fin.init tup) (tup (Fin.last k))

lemma takePrefixAssign_apply_mem_ge [DecidableEq V] (β : V → Option ℕ) (vs : List V)
    (hnd : vs.Nodup) {k : ℕ} (hk : k < vs.length) (p : Fin k → ℕ) :
    takePrefixAssign β vs k p vs[k] = β vs[k] := by
  rw [takePrefixAssign_def]
  refine assignPrefix_apply_not_mem β (vs.take k) _ ?_
  intro hmem
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hmem
  have hjk : j < k := lt_of_lt_of_le hj_len (List.length_take_le _ _)
  have hjv : j < vs.length := lt_trans hjk hk
  rw [List.getElem_take] at hj_eq
  have hne : j ≠ k := Nat.ne_of_lt hjk
  have hidx : (⟨j, hjv⟩ : Fin vs.length) = ⟨k, hk⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) hj_eq
  exact hne (Fin.mk.inj hidx)

lemma takePrefixAssign_apply_lt [DecidableEq V] (β : V → Option ℕ) (vs : List V)
    (hnd : vs.Nodup) {k : ℕ} (hk : k ≤ vs.length) (p : Fin k → ℕ) (i : Fin k) :
    takePrefixAssign β vs k p vs[i.1] = some (p i) := by
  have hlen : (vs.take k).length = k := List.length_take_of_le hk
  have hnd' : (vs.take k).Nodup := hnd.take
  rw [takePrefixAssign_def]
  have hi' : i.1 < (vs.take k).length := by simp [hlen]
  have heq := assignPrefix_apply_getElem β (vs.take k) hnd'
    (fun r ↦ p ⟨r.1, Nat.lt_of_lt_of_le r.2 (List.length_take_le _ _)⟩) ⟨i.1, hi'⟩
  simpa [List.getElem_take] using heq

lemma isFeasibleAssign_update_rev [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {M N : ℕ} {β : V → Option ℕ} {v : V} {c : ℕ}
    (hvn : β v = none) (hupd : IsFeasibleAssign G U M N (Function.update β v (some c))) :
    IsFeasibleAssign G U M N β := by
  rw [isFeasibleAssign_def] at hupd ⊢
  refine ⟨fun u hu d hd ↦ ?_, fun u hu w hw hadj d₁ d₂ hd₁ hd₂ ↦ ?_⟩
  · have hne : u ≠ v := fun h ↦ by rw [h, hvn] at hd; cases hd
    exact hupd.1 u hu d (by rw [Function.update_of_ne hne]; exact hd)
  · have hne1 : u ≠ v := fun h ↦ by rw [h, hvn] at hd₁; cases hd₁
    have hne2 : w ≠ v := fun h ↦ by rw [h, hvn] at hd₂; cases hd₂
    exact hupd.2 u hu w hw hadj d₁ d₂
      (by rw [Function.update_of_ne hne1]; exact hd₁)
      (by rw [Function.update_of_ne hne2]; exact hd₂)

lemma piFinset_snoc_sum (d : ℕ) (S : Finset ℕ) (g : (Fin (d + 1) → ℕ) → ℝ) :
    (∑ ns ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ S), g ns) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin d ↦ S), ∑ x ∈ S, g (Fin.snoc p x) := by
  have himg : Fintype.piFinset (fun _ : Fin (d + 1) ↦ S) =
      (Fintype.piFinset (fun _ : Fin d ↦ S) ×ˢ S).image
        (fun q : (Fin d → ℕ) × ℕ ↦ (Fin.snoc q.1 q.2 : Fin (d + 1) → ℕ)) := by
    ext ns
    simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hns
      refine ⟨Fin.init ns, ns (Fin.last d), ⟨fun i ↦ hns i.castSucc, hns (Fin.last d)⟩, ?_⟩
      exact Fin.snoc_init_self ns
    · rintro ⟨p, x, ⟨hp, hx⟩, rfl⟩ j
      cases j using Fin.lastCases with
      | last => simpa using hx
      | cast i => simpa using hp i
  have hinj : Set.InjOn (fun q : (Fin d → ℕ) × ℕ ↦ (Fin.snoc q.1 q.2 : Fin (d + 1) → ℕ))
      ((Fintype.piFinset (fun _ : Fin d ↦ S) ×ˢ S : Finset _) : Set _) := by
    rintro ⟨p₁, x₁⟩ _ ⟨p₂, x₂⟩ _ heq
    rw [Fin.snoc_inj] at heq
    exact Prod.ext heq.1 heq.2
  rw [himg, Finset.sum_image hinj, Finset.sum_product]

end PrefixHelpers

/-! ### 2. Feasible Probability and Marginal Distributions -/

section FeasibleDefs

/-- A sequence `w : ℕ → ℝ` is a *Feasible Probability Distribution* for parameters `(α, N)` if it
is nonnegative, vanishes above `⌊(1 - α) N⌋`, sums to `1` on `[0, ⌊(1 - α) N⌋]`, is nonincreasing
on `[0, ⌊(1 - α) N⌋]`, and is constant on `[0, ⌊α N⌋]`. -/
def IsFeasibleProbDist (α : ℝ) (N : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧
  (∀ k, allowedUpper α N < k → w k = 0) ∧
  (∑ k ∈ Finset.Icc 0 (allowedUpper α N), w k = 1) ∧
  (∀ k, k + 1 ≤ allowedUpper α N → w (k + 1) ≤ w k) ∧
  (∀ k₁ k₂, k₁ ≤ alphaFloor α N → k₂ ≤ alphaFloor α N → w k₁ = w k₂)

lemma isFeasibleProbDist_def (α : ℝ) (N : ℕ) (w : ℕ → ℝ) :
    IsFeasibleProbDist α N w =
      ((∀ k, 0 ≤ w k) ∧
       (∀ k, allowedUpper α N < k → w k = 0) ∧
       (∑ k ∈ Finset.Icc 0 (allowedUpper α N), w k = 1) ∧
       (∀ k, k + 1 ≤ allowedUpper α N → w (k + 1) ≤ w k) ∧
       (∀ k₁ k₂, k₁ ≤ alphaFloor α N → k₂ ≤ alphaFloor α N → w k₁ = w k₂)) := by rfl

lemma feasibleProbDist_nonneg {α : ℝ} {N : ℕ} {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w)
    (k : ℕ) : 0 ≤ w k :=
  hw.1 k

lemma feasibleProbDist_eq_zero_of_gt {α : ℝ} {N : ℕ} {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w)
    {k : ℕ} (hk : allowedUpper α N < k) : w k = 0 :=
  hw.2.1 k hk

lemma feasibleProbDist_sum_eq_one {α : ℝ} {N : ℕ} {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w) :
    ∑ k ∈ Finset.Icc 0 (allowedUpper α N), w k = 1 :=
  hw.2.2.1

lemma feasibleProbDist_antitone {α : ℝ} {N : ℕ} {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ allowedUpper α N) : w k₂ ≤ w k₁ := by
  induction k₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact le_trans (hw.2.2.2.1 m hk₂) (ih (Nat.le_of_succ_le hk₂))

lemma feasibleProbDist_const_on_alpha {α : ℝ} {N : ℕ} {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ alphaFloor α N) (hk₂ : k₂ ≤ alphaFloor α N) : w k₁ = w k₂ :=
  hw.2.2.2.2 k₁ k₂ hk₁ hk₂

/-- **Lemma (Outcome Bound)** (`\label{outcome}`, `sections/preliminaries.tex:100–107`):
for any feasible probability distribution `w` with `α ≤ 1/2`, every entry satisfies
$w_i \le \frac{1}{\lfloor \alpha N \rfloor + 1}$. -/
theorem feasibleProbDist_le_inv_alphaFloor_add_one {α : ℝ} (hα : α ≤ 1 / 2) {N : ℕ}
    {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w) (i : ℕ) :
    w i ≤ 1 / ((alphaFloor α N : ℝ) + 1) := by
  have hle_zero : w i ≤ w 0 := by
    by_cases hi : i ≤ allowedUpper α N
    · exact feasibleProbDist_antitone hw (Nat.zero_le i) hi
    · have h0 : w i = 0 := feasibleProbDist_eq_zero_of_gt hw (Nat.lt_of_not_ge hi)
      rw [h0]
      exact feasibleProbDist_nonneg hw 0
  have hsub : Finset.Icc 0 (alphaFloor α N) ⊆ Finset.Icc 0 (allowedUpper α N) :=
    Finset.Icc_subset_Icc_right (alphaFloor_le_allowedUpper hα N)
  have hsum_le : ∑ k ∈ Finset.Icc 0 (alphaFloor α N), w k ≤ 1 := by
    rw [← feasibleProbDist_sum_eq_one hw]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ feasibleProbDist_nonneg hw k
  have hsum_const :
      ∑ k ∈ Finset.Icc 0 (alphaFloor α N), w k = ((alphaFloor α N : ℝ) + 1) * w 0 := by
    have hcongr : ∑ k ∈ Finset.Icc 0 (alphaFloor α N), w k =
        ∑ _k ∈ Finset.Icc 0 (alphaFloor α N), w 0 :=
      Finset.sum_congr rfl fun k hk ↦
        feasibleProbDist_const_on_alpha hw (Finset.mem_Icc.mp hk).2 (Nat.zero_le _)
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsum_const] at hsum_le
  have hpos : (0 : ℝ) < (alphaFloor α N : ℝ) + 1 := by positivity
  exact le_trans hle_zero ((le_div_iff₀' hpos).mpr hsum_le)

/-- **Lemma (Outcome Bound, continuous denominator)**:
when `0 < α * N` and `α ≤ 1/2`, every entry of a feasible probability distribution satisfies
$w_i \le \frac{1}{\alpha N}$. -/
theorem feasibleProbDist_le_inv_alpha_mul {α : ℝ} (hα1 : α ≤ 1 / 2) {N : ℕ}
    (hαN : 0 < α * (N : ℝ)) {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w) (i : ℕ) :
    w i ≤ 1 / (α * (N : ℝ)) := by
  refine le_trans (feasibleProbDist_le_inv_alphaFloor_add_one hα1 hw i) ?_
  exact one_div_le_one_div_of_le hαN (lt_alphaFloor_add_one α N).le

/-- **Lemma (Probability Bound, sharp unconditional form)**:
for any feasible probability distribution `w` with `α ≤ 1/2`,
$\frac{\lfloor \alpha N \rfloor + 1}{\lfloor (1 - \alpha) N \rfloor + 1} \le
\sum_{i=0}^{\lfloor \alpha N \rfloor} w_i \le 1$. -/
theorem feasibleProbDist_sum_alphaFloor_bounds {α : ℝ} (hα : α ≤ 1 / 2) {N : ℕ}
    {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w) :
    ((alphaFloor α N : ℝ) + 1) / ((allowedUpper α N : ℝ) + 1) ≤
        ∑ i ∈ Finset.Icc 0 (alphaFloor α N), w i ∧
      ∑ i ∈ Finset.Icc 0 (alphaFloor α N), w i ≤ 1 := by
  let A := alphaFloor α N
  let M := allowedUpper α N
  have hAM : A ≤ M := alphaFloor_le_allowedUpper hα N
  have hsub : Finset.Icc 0 A ⊆ Finset.Icc 0 M := Finset.Icc_subset_Icc_right hAM
  have hupper : ∑ i ∈ Finset.Icc 0 A, w i ≤ 1 := by
    rw [← feasibleProbDist_sum_eq_one hw]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ feasibleProbDist_nonneg hw k
  refine ⟨?_, hupper⟩
  have hsumA : ∑ i ∈ Finset.Icc 0 A, w i = ((A : ℝ) + 1) * w 0 := by
    have hcongr : ∑ i ∈ Finset.Icc 0 A, w i = ∑ _i ∈ Finset.Icc 0 A, w 0 :=
      Finset.sum_congr rfl fun k hk ↦
        feasibleProbDist_const_on_alpha hw (Finset.mem_Icc.mp hk).2 (Nat.zero_le _)
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
    push_cast
    rfl
  have hle_M : 1 ≤ ((M : ℝ) + 1) * w 0 := by
    calc
      (1 : ℝ) = ∑ i ∈ Finset.Icc 0 M, w i := (feasibleProbDist_sum_eq_one hw).symm
      _ ≤ ∑ _i ∈ Finset.Icc 0 M, w 0 :=
          Finset.sum_le_sum fun k hk ↦
            feasibleProbDist_antitone hw (Nat.zero_le k) (Finset.mem_Icc.mp hk).2
      _ = ((M : ℝ) + 1) * w 0 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
          push_cast
          rfl
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hApos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  rw [hsumA, div_le_iff₀ hMpos]
  calc
    (A : ℝ) + 1 = ((A : ℝ) + 1) * 1 := (mul_one _).symm
    _ ≤ ((A : ℝ) + 1) * (((M : ℝ) + 1) * w 0) := mul_le_mul_of_nonneg_left hle_M hApos.le
    _ = ((A : ℝ) + 1) * w 0 * ((M : ℝ) + 1) := by ring

/-- For any feasible probability distribution `w`, `1 / (⌊(1 - α) N⌋ + 1) ≤ w 0`. -/
theorem feasibleProbDist_inv_allowedUpper_add_one_le_zero {α : ℝ} {N : ℕ}
    {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w) :
    1 / ((allowedUpper α N : ℝ) + 1) ≤ w 0 := by
  let M := allowedUpper α N
  have hle_M : 1 ≤ ((M : ℝ) + 1) * w 0 := by
    calc
      (1 : ℝ) = ∑ i ∈ Finset.Icc 0 M, w i := (feasibleProbDist_sum_eq_one hw).symm
      _ ≤ ∑ _i ∈ Finset.Icc 0 M, w 0 :=
          Finset.sum_le_sum fun k hk ↦
            feasibleProbDist_antitone hw (Nat.zero_le k) (Finset.mem_Icc.mp hk).2
      _ = ((M : ℝ) + 1) * w 0 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
          push_cast
          rfl
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  exact (div_le_iff₀' hMpos).mpr hle_M

/-- When `α * N` is an integer (`α * N = alphaFloor α N`) and `0 < N`, `α ≤ 1/2`, the original
lower bound of Lemma `\label{probability}` holds:
$\frac{\alpha}{1 - \alpha} \le \sum_{i=0}^{\lfloor \alpha N \rfloor} w_i$. -/
theorem feasibleProbDist_sum_alphaFloor_ge_ratio {α : ℝ} (hα1 : α ≤ 1 / 2)
    {N : ℕ} (hN : 0 < N) (hint : α * (N : ℝ) = (alphaFloor α N : ℝ))
    {w : ℕ → ℝ} (hw : IsFeasibleProbDist α N w) :
    α / (1 - α) ≤ ∑ i ∈ Finset.Icc 0 (alphaFloor α N), w i := by
  have hbound := (feasibleProbDist_sum_alphaFloor_bounds hα1 hw).1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1α_pos : 0 < 1 - α := by linarith
  have hM_eq : (allowedUpper α N : ℝ) = (N : ℝ) - (alphaFloor α N : ℝ) := by
    have hAN : alphaFloor α N ≤ N := by
      have : (alphaFloor α N : ℝ) ≤ (N : ℝ) := by nlinarith
      exact_mod_cast this
    have h1 : (1 - α) * (N : ℝ) = ((N - alphaFloor α N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hAN, ← hint]
      ring
    rw [allowedUpper_def, h1, Nat.floor_natCast, Nat.cast_sub hAN]
  have hratio : α / (1 - α) ≤ ((alphaFloor α N : ℝ) + 1) / ((allowedUpper α N : ℝ) + 1) := by
    have hdenom : 0 < (allowedUpper α N : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ h1α_pos hdenom, hM_eq]
    have hAN_real : (alphaFloor α N : ℝ) = α * (N : ℝ) := hint.symm
    have hle : 2 * α ≤ 1 := by linarith
    have hmul : (1 - 2 * α) * (N : ℝ) ≥ 0 := mul_nonneg (sub_nonneg.mpr hle) hNpos.le
    rw [hAN_real]
    nlinarith
  exact le_trans hratio hbound

/-- A collection `y = {y^j(n̄_j)}` for `j : Fin vs.length` is a *Feasible Marginal Distribution*
with respect to `(G, U, β, vs, α, N)` if all entries are nonnegative, for every feasible prefix
`takePrefixAssign β vs j.1 p` the slice `i ↦ y j (Fin.snoc p i)` is a feasible probability
distribution, infeasible full tuples vanish, and all tuples in `[0, ⌊α N⌋]^{j+1}` take the same
value. -/
def IsFeasibleMarginalDist {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (α : ℝ) (N : ℕ) (β : V → Option ℕ) (vs : List V)
    (y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ) : Prop :=
  (∀ j tup, 0 ≤ y j tup) ∧
  (∀ j : Fin vs.length, ∀ p : Fin j.1 → ℕ,
    IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs j.1 p) →
      IsFeasibleProbDist α N (fun i ↦ y j (Fin.snoc p i))) ∧
  (∀ j : Fin vs.length, ∀ tup : Fin (j.1 + 1) → ℕ,
    ¬ IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs (j.1 + 1) tup) →
      y j tup = 0) ∧
  (∀ j : Fin vs.length, ∀ tup₁ tup₂ : Fin (j.1 + 1) → ℕ,
    (∀ i, tup₁ i ≤ alphaFloor α N) → (∀ i, tup₂ i ≤ alphaFloor α N) →
      y j tup₁ = y j tup₂)

lemma isFeasibleMarginalDist_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (α : ℝ) (N : ℕ) (β : V → Option ℕ) (vs : List V)
    (y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ) :
    IsFeasibleMarginalDist G U α N β vs y =
      ((∀ j tup, 0 ≤ y j tup) ∧
       (∀ j : Fin vs.length, ∀ p : Fin j.1 → ℕ,
         IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs j.1 p) →
           IsFeasibleProbDist α N (fun i ↦ y j (Fin.snoc p i))) ∧
       (∀ j : Fin vs.length, ∀ tup : Fin (j.1 + 1) → ℕ,
         ¬ IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs (j.1 + 1) tup) →
           y j tup = 0) ∧
       (∀ j : Fin vs.length, ∀ tup₁ tup₂ : Fin (j.1 + 1) → ℕ,
         (∀ i, tup₁ i ≤ alphaFloor α N) → (∀ i, tup₂ i ≤ alphaFloor α N) →
           y j tup₁ = y j tup₂)) := by rfl

/-- Prefix $\alpha$-invariance: replacing any coordinate(s) in `[0, ⌊α N⌋]` by any other
value(s) in `[0, ⌊α N⌋]` leaves `y j tup` unchanged, even when later coordinates exceed
`⌊α N⌋`. Required for Lemma `\label{AB Same}` in the correlation-decay proof. -/
def IsPrefixAlphaInvariant (α : ℝ) (N : ℕ) {d : ℕ}
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) : Prop :=
  ∀ j tup₁ tup₂,
    (∀ i : Fin (j.1 + 1),
      tup₁ i = tup₂ i ∨ (tup₁ i ≤ alphaFloor α N ∧ tup₂ i ≤ alphaFloor α N)) →
    y j tup₁ = y j tup₂

lemma isPrefixAlphaInvariant_def (α : ℝ) (N : ℕ) {d : ℕ}
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) :
    IsPrefixAlphaInvariant α N y =
      (∀ j tup₁ tup₂,
        (∀ i : Fin (j.1 + 1),
          tup₁ i = tup₂ i ∨ (tup₁ i ≤ alphaFloor α N ∧ tup₂ i ≤ alphaFloor α N)) →
        y j tup₁ = y j tup₂) := by rfl

lemma feasibleMarginalDist_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length)
    (tup : Fin (j.1 + 1) → ℕ) : 0 ≤ y j tup :=
  hy.1 j tup

lemma feasibleMarginalDist_probDist {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length) (p : Fin j.1 → ℕ)
    (hp : IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs j.1 p)) :
    IsFeasibleProbDist α N (fun i ↦ y j (Fin.snoc p i)) :=
  hy.2.1 j p hp

lemma feasibleMarginalDist_eq_zero_of_not_feasible {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length)
    (tup : Fin (j.1 + 1) → ℕ)
    (htup : ¬ IsFeasibleAssign G U (allowedUpper α N) N (takePrefixAssign β vs (j.1 + 1) tup)) :
    y j tup = 0 :=
  hy.2.2.1 j tup htup

lemma feasibleMarginalDist_const_on_alpha {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length)
    {tup₁ tup₂ : Fin (j.1 + 1) → ℕ}
    (h1 : ∀ i, tup₁ i ≤ alphaFloor α N) (h2 : ∀ i, tup₂ i ≤ alphaFloor α N) :
    y j tup₁ = y j tup₂ :=
  hy.2.2.2 j tup₁ tup₂ h1 h2

lemma feasibleMarginalDist_le_inv_alphaFloor_add_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {α : ℝ} (hα : α ≤ 1 / 2) {N : ℕ}
    {β : V → Option ℕ} {vs : List V} (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length)
    (tup : Fin (j.1 + 1) → ℕ) :
    y j tup ≤ 1 / ((alphaFloor α N : ℝ) + 1) := by
  by_cases hp : IsFeasibleAssign G U (allowedUpper α N) N
      (takePrefixAssign β vs j.1 (Fin.init tup))
  · have hw := feasibleMarginalDist_probDist hy j (Fin.init tup) hp
    have hle := feasibleProbDist_le_inv_alphaFloor_add_one hα hw (tup (Fin.last j.1))
    rwa [Fin.snoc_init_self] at hle
  · have hcurr : ¬ IsFeasibleAssign G U (allowedUpper α N) N
        (takePrefixAssign β vs (j.1 + 1) tup) := by
      intro hc
      apply hp
      rw [takePrefixAssign_succ_eq_init β vs j.2 tup] at hc
      have hnone : takePrefixAssign β vs j.1 (Fin.init tup) vs[j.1] = none := by
        rw [takePrefixAssign_apply_mem_ge β vs hnd j.2]
        exact hvsβ vs[j.1] (List.getElem_mem j.2)
      exact isFeasibleAssign_update_rev hnone hc
    rw [feasibleMarginalDist_eq_zero_of_not_feasible hy j tup hcurr]
    positivity

end FeasibleDefs

/-! ### 3. True Marginals Are Feasible Marginal Distributions -/

section TrueMarginalsFeasible

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma partitionFn_update_antitone {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} {v : V} (hv : v ∈ U) (hvn : β v = none)
    (k : ℕ) :
    partitionFn G U M N (Function.update β v (some (k + 1))) ≤
      partitionFn G U M N (Function.update β v (some k)) := by
  rw [partitionFn_def, partitionFn_def]
  refine Finset.card_le_card_of_injOn (fun x ↦ Function.update x v k) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx ⊢
    dsimp only
    have hxv : x v = k + 1 := hx.2.2.2 v hv (k + 1) (by simp)
    have hk1M : k + 1 ≤ M := hxv ▸ hx.1 v hv
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun u hu w hw hadj ↦ ?_, fun w hw c hc ↦ ?_⟩
    · by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self]; omega
      · rw [Function.update_of_ne hwv]; exact hx.1 w hw
    · have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
      rw [Function.update_of_ne hne]; exact hx.2.1 w hw
    · by_cases huv : u = v
      · subst huv
        have hne : w ≠ u := (G.ne_of_adj hadj).symm
        rw [Function.update_self, Function.update_of_ne hne]
        have he := hx.2.2.1 u hv w hw hadj
        omega
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          have he := hx.2.2.1 u hu w hv hadj
          omega
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hx.2.2.1 u hu w hw hadj
    · by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self, Option.some.injEq] at hc; simp [hc]
      · rw [Function.update_of_ne hwv] at hc ⊢
        exact hx.2.2.2 w hw c (by rw [Function.update_of_ne hwv]; exact hc)
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx₁ hx₂
    have h1 := hx₁.2.2.2 v hv (k + 1) (by simp)
    have h2 := hx₂.2.2.2 v hv (k + 1) (by simp)
    ext w
    by_cases hwv : w = v
    · rw [hwv, h1, h2]
    · have := congrFun heq w
      simpa [Function.update_of_ne hwv] using this

private lemma partitionFn_update_eq_erase_of_le_alphaFloor {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {N : ℕ} {β : V → Option ℕ} {v : V} (hv : v ∈ U) (hvn : β v = none)
    {k : ℕ} (hk : k ≤ alphaFloor α N) :
    partitionFn G U (allowedUpper α N) N (Function.update β v (some k)) =
      partitionFn G (U.erase v) (allowedUpper α N) N β := by
  let M := allowedUpper α N
  have hkM : k ≤ M := hk.trans (alphaFloor_le_allowedUpper hα1 N)
  have hsum := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
  rw [partitionFn_def, partitionFn_def]
  refine Finset.card_nbij' (fun x ↦ Function.update x v 0) (fun x' ↦ Function.update x' v k)
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx ⊢
    dsimp only
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun u hu w hw hadj ↦ ?_, fun w hw c hc ↦ ?_⟩
    · have hne : w ≠ v := (Finset.mem_erase.mp hw).1
      rw [Function.update_of_ne hne]; exact hx.1 w (Finset.mem_of_mem_erase hw)
    · by_cases hwv : w = v
      · simp [hwv]
      · have hwU : w ∉ U := fun h ↦ hw (Finset.mem_erase.mpr ⟨hwv, h⟩)
        rw [Function.update_of_ne hwv]; exact hx.2.1 w hwU
    · have hne1 : u ≠ v := (Finset.mem_erase.mp hu).1
      have hne2 : w ≠ v := (Finset.mem_erase.mp hw).1
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
      exact hx.2.2.1 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hadj
    · have hne : w ≠ v := (Finset.mem_erase.mp hw).1
      rw [Function.update_of_ne hne]
      exact hx.2.2.2 w (Finset.mem_of_mem_erase hw) c (by rw [Function.update_of_ne hne]; exact hc)
  · intro x' hx'
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx' ⊢
    dsimp only
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun u hu w hw hadj ↦ ?_, fun w hw c hc ↦ ?_⟩
    · by_cases hwv : w = v
      · subst hwv; rw [Function.update_self]; exact hkM
      · rw [Function.update_of_ne hwv]; exact hx'.1 w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    · have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
      rw [Function.update_of_ne hne]; exact hx'.2.1 w (fun h ↦ hw (Finset.mem_of_mem_erase h))
    · by_cases huv : u = v
      · subst huv
        have hne : w ≠ u := (G.ne_of_adj hadj).symm
        rw [Function.update_self, Function.update_of_ne hne]
        have hwM := hx'.1 w (Finset.mem_erase.mpr ⟨hne, hw⟩)
        omega
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          have huM := hx'.1 u (Finset.mem_erase.mpr ⟨huv, hu⟩)
          omega
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hx'.2.2.1 u (Finset.mem_erase.mpr ⟨huv, hu⟩) w
            (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj
    · by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self, Option.some.injEq] at hc; simp [hc]
      · rw [Function.update_of_ne hwv] at hc ⊢
        exact hx'.2.2.2 w (Finset.mem_erase.mpr ⟨hwv, hw⟩) c hc
  · intro x hx
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx
    have hxv := hx.2.2.2 v hv k (by simp)
    ext w
    by_cases hwv : w = v
    · simp [hwv, hxv]
    · simp [Function.update_of_ne hwv]
  · intro x' hx'
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx'
    have hxv := hx'.2.1 v (Finset.notMem_erase v U)
    ext w
    by_cases hwv : w = v
    · simp [hwv, hxv]
    · simp [Function.update_of_ne hwv]

private lemma partitionFn_takePrefixAssign_eq_sdiff {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N : ℕ} {β : V → Option ℕ}
    {vs : List V} (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none) :
    ∀ (k : ℕ) (_hk : k ≤ vs.length) (U' : Finset V) (_hU : ∀ u ∈ vs.take k, u ∈ U')
      (tup : Fin k → ℕ) (_htup : ∀ i, tup i ≤ alphaFloor α N),
      partitionFn G U' (allowedUpper α N) N (takePrefixAssign β vs k tup) =
        partitionFn G (U' \ (vs.take k).toFinset) (allowedUpper α N) N β
  | 0, _, U', _, _, _ => by
    simp
  | k + 1, hk, U', hU, tup, htup => by
    have hk' : k < vs.length := Nat.lt_of_succ_le hk
    have htake : vs.take (k + 1) = vs.take k ++ [vs[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
    have hvk_in_take : vs[k] ∈ vs.take (k + 1) := by
      rw [htake]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hvk_U' : vs[k] ∈ U' := hU vs[k] hvk_in_take
    have hvk_none : takePrefixAssign β vs k (Fin.init tup) vs[k] = none := by
      rw [takePrefixAssign_apply_mem_ge β vs hnd hk']
      exact hvsβ vs[k] (List.getElem_mem hk')
    rw [takePrefixAssign_succ_eq_init β vs hk' tup,
      partitionFn_update_eq_erase_of_le_alphaFloor hα0 hα1 hvk_U' hvk_none (htup (Fin.last k))]
    have hU_erase : ∀ u ∈ vs.take k, u ∈ U'.erase vs[k] := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, hU u (by rw [htake]; exact List.mem_append_left _ hu)⟩
      intro heq
      subst heq
      obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hu
      have hrk : r < k := lt_of_lt_of_le hr (List.length_take_le _ _)
      rw [List.getElem_take] at hr_eq
      have hne : r ≠ k := Nat.ne_of_lt hrk
      have hidx : (⟨r, lt_trans hrk hk'⟩ : Fin vs.length) = ⟨k, hk'⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) hr_eq
      exact hne (Fin.mk.inj hidx)
    have hih := partitionFn_takePrefixAssign_eq_sdiff (G := G) hα0 hα1 hnd hvsβ k
      (Nat.le_of_succ_le hk) (U'.erase vs[k]) hU_erase (Fin.init tup)
      (fun i ↦ htup i.castSucc)
    rw [hih]
    congr 1
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, htake, List.mem_append,
      List.mem_singleton]
    tauto

/-- **True Marginals Are Feasible** (`sections/preliminaries.tex:80`):
for `0 ≤ α ≤ 1/2` and a list `vs` of distinct unconstrained vertices in `U`, `trueMarginals`
forms a feasible marginal distribution. -/
theorem trueMarginals_isFeasibleMarginalDist {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (N : ℕ)
    (β : V → Option ℕ) (vs : List V) (hnd : vs.Nodup) (hvsU : ∀ u ∈ vs, u ∈ U)
    (hvsβ : ∀ u ∈ vs, β u = none) :
    IsFeasibleMarginalDist G U α N β vs
      (trueMarginals G U (allowedUpper α N) N β vs) := by
  let M := allowedUpper α N
  have hMN : M ≤ N := allowedUpper_le hα0 N
  refine ⟨fun j tup ↦ ?_, fun j p hp ↦ ?_, fun j tup htup ↦ ?_, fun j tup₁ tup₂ h1 h2 ↦ ?_⟩
  · rw [trueMarginals_def]
    exact marginalProb_nonneg G U M N _ _ _
  · have hvjU : vs[j.1] ∈ U := hvsU vs[j.1] (List.getElem_mem j.2)
    have hvj_none : takePrefixAssign β vs j.1 p vs[j.1] = none := by
      rw [takePrefixAssign_apply_mem_ge β vs hnd j.2]
      exact hvsβ vs[j.1] (List.getElem_mem j.2)
    have hZpos : 0 < partitionFn G U M N (takePrefixAssign β vs j.1 p) :=
      (isFeasibleAssign_iff_partitionFn_pos hMN).mp hp
    have hZne : partitionFn G U M N (takePrefixAssign β vs j.1 p) ≠ 0 := hZpos.ne'
    have heq_fn : (fun i : ℕ ↦ trueMarginals G U M N β vs j (Fin.snoc p i)) =
        fun i : ℕ ↦ marginalProb G U M N (takePrefixAssign β vs j.1 p) vs[j.1] i := by
      funext i
      rw [trueMarginals_def, takePrefixAssign_def]
      congr 1
      · congr 1
        funext r
        have hlen : (vs.take j.1).length = j.1 := List.length_take_of_le j.2.le
        have hr : r.1 < j.1 := by simpa [hlen] using r.2
        have heq_idx :
            (⟨r.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le r.2 (List.length_take_le _ _))⟩ :
              Fin (j.1 + 1)) = Fin.castSucc ⟨r.1, hr⟩ := rfl
        rw [heq_idx, Fin.snoc_castSucc]
      · have heq_last : (⟨j.1, Nat.lt_succ_self j.1⟩ : Fin (j.1 + 1)) = Fin.last j.1 := rfl
        rw [heq_last, Fin.snoc_last]
    rw [heq_fn]
    refine ⟨fun k ↦ marginalProb_nonneg G U M N _ _ _,
      fun k hk ↦ marginalProb_eq_zero_of_gt vs[j.1] hvjU hk,
      sum_marginalProb_eq_one hZpos hvjU hvj_none, fun k _ ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
    · dsimp only
      rw [marginalProb_def, ite_eq_right hZne, marginalProb_def, ite_eq_right hZne]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (partitionFn_update_antitone hvjU hvj_none k)) (Nat.cast_nonneg _)
    · dsimp only
      rw [marginalProb_def, ite_eq_right hZne, marginalProb_def, ite_eq_right hZne,
        partitionFn_update_eq_erase_of_le_alphaFloor hα0 hα1 hvjU hvj_none hk₁,
        partitionFn_update_eq_erase_of_le_alphaFloor hα0 hα1 hvjU hvj_none hk₂]
  · have hcurr : takePrefixAssign β vs (j.1 + 1) tup =
        Function.update (takePrefixAssign β vs j.1 (Fin.init tup)) vs[j.1]
          (some (tup (Fin.last j.1))) := takePrefixAssign_succ_eq_init β vs j.2 tup
    have hnot' : ¬ IsFeasibleAssign G U M N
        (Function.update (takePrefixAssign β vs j.1 (Fin.init tup)) vs[j.1]
          (some (tup (Fin.last j.1)))) := hcurr ▸ htup
    have h0 : partitionFn G U M N
        (Function.update (takePrefixAssign β vs j.1 (Fin.init tup)) vs[j.1]
          (some (tup (Fin.last j.1)))) = 0 :=
      partitionFn_eq_zero_of_not_feasible hMN hnot'
    rw [trueMarginals_def, marginalProb_def]
    have heq_p :
        assignPrefix β (vs.take j.1)
          (fun i ↦ tup ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩)
        = takePrefixAssign β vs j.1 (Fin.init tup) := rfl
    have hlast : tup ⟨j.1, Nat.lt_succ_self j.1⟩ = tup (Fin.last j.1) := rfl
    rw [heq_p, hlast, h0]
    simp
  · have hU_take : ∀ {k : ℕ}, k ≤ vs.length → ∀ u ∈ vs.take k, u ∈ U := fun _ u hu ↦
      hvsU u (List.mem_of_mem_take hu)
    have hnum1 := partitionFn_takePrefixAssign_eq_sdiff (G := G) hα0 hα1 hnd hvsβ
      (j.1 + 1) j.2 U (hU_take j.2) tup₁ h1
    have hnum2 := partitionFn_takePrefixAssign_eq_sdiff (G := G) hα0 hα1 hnd hvsβ
      (j.1 + 1) j.2 U (hU_take j.2) tup₂ h2
    have hden1 := partitionFn_takePrefixAssign_eq_sdiff (G := G) hα0 hα1 hnd hvsβ
      j.1 j.2.le U (hU_take j.2.le) (Fin.init tup₁) (fun i ↦ h1 i.castSucc)
    have hden2 := partitionFn_takePrefixAssign_eq_sdiff (G := G) hα0 hα1 hnd hvsβ
      j.1 j.2.le U (hU_take j.2.le) (Fin.init tup₂) (fun i ↦ h2 i.castSucc)
    have heq_den1 :
        assignPrefix β (vs.take j.1) (fun i ↦
          tup₁ ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩) =
        takePrefixAssign β vs j.1 (Fin.init tup₁) := rfl
    have heq_den2 :
        assignPrefix β (vs.take j.1) (fun i ↦
          tup₂ ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩) =
        takePrefixAssign β vs j.1 (Fin.init tup₂) := rfl
    have heq_num1 :
        Function.update (takePrefixAssign β vs j.1 (Fin.init tup₁)) vs[j.1]
          (some (tup₁ ⟨j.1, Nat.lt_succ_self _⟩)) =
        takePrefixAssign β vs (j.1 + 1) tup₁ :=
      (takePrefixAssign_succ_eq_init β vs j.2 tup₁).symm
    have heq_num2 :
        Function.update (takePrefixAssign β vs j.1 (Fin.init tup₂)) vs[j.1]
          (some (tup₂ ⟨j.1, Nat.lt_succ_self _⟩)) =
        takePrefixAssign β vs (j.1 + 1) tup₂ :=
      (takePrefixAssign_succ_eq_init β vs j.2 tup₂).symm
    rw [trueMarginals_def, trueMarginals_def, marginalProb_def, marginalProb_def,
      heq_den1, heq_den2, heq_num1, heq_num2, hden1, hden2, hnum1, hnum2]

omit [Fintype V] in
private lemma assignPrefix_update_comm (β : V → Option ℕ) (v : V) (c : Option ℕ) :
    ∀ (l : List V) (_hv : v ∉ l) (ns : Fin l.length → ℕ),
      assignPrefix (Function.update β v c) l ns = Function.update (assignPrefix β l ns) v c
  | [], _, _ => by rw [assignPrefix_nil, assignPrefix_nil]
  | w :: ws, hv, ns => by
    have hne : w ≠ v := fun h ↦ hv (h ▸ List.mem_cons_self)
    have hnot : v ∉ ws := fun h ↦ hv (List.mem_cons_of_mem w h)
    rw [assignPrefix_cons, assignPrefix_cons, Function.update_comm hne.symm,
      assignPrefix_update_comm _ v c ws hnot]

private lemma partitionFn_assignPrefix_alpha_congr {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N : ℕ} :
    ∀ (l : List V) (_hnd : l.Nodup) (U' : Finset V) (_hlU : ∀ u ∈ l, u ∈ U')
      (β' : V → Option ℕ) (_hlβ : ∀ u ∈ l, β' u = none)
      (ns₁ ns₂ : Fin l.length → ℕ)
      (_hns : ∀ i : Fin l.length,
        ns₁ i = ns₂ i ∨ (ns₁ i ≤ alphaFloor α N ∧ ns₂ i ≤ alphaFloor α N)),
      partitionFn G U' (allowedUpper α N) N (assignPrefix β' l ns₁) =
        partitionFn G U' (allowedUpper α N) N (assignPrefix β' l ns₂)
  | [], _, U', _, β', _, _, _, _ => by rw [assignPrefix_nil, assignPrefix_nil]
  | v :: ws, hnd, U', hlU, β', hlβ, ns₁, ns₂, hns => by
    have hnd_ws : ws.Nodup := (List.nodup_cons.mp hnd).2
    have hvnot : v ∉ ws := (List.nodup_cons.mp hnd).1
    have hvU : v ∈ U' := hlU v List.mem_cons_self
    have hvβ : β' v = none := hlβ v List.mem_cons_self
    have hwsU : ∀ u ∈ ws, u ∈ U' := fun u hu ↦ hlU u (List.mem_cons_of_mem v hu)
    have hwsU_erase : ∀ u ∈ ws, u ∈ U'.erase v := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hvnot (h ▸ hu), hwsU u hu⟩
    have hwsβ : ∀ u ∈ ws, β' u = none := fun u hu ↦ hlβ u (List.mem_cons_of_mem v hu)
    rw [assignPrefix_cons, assignPrefix_cons]
    rcases hns 0 with heq0 | ⟨h10, h20⟩
    · rw [heq0]
      have hwsβ' : ∀ u ∈ ws, Function.update β' v (some (ns₂ 0)) u = none := fun u hu ↦ by
        have hne : u ≠ v := fun h ↦ hvnot (h ▸ hu)
        rw [Function.update_of_ne hne]
        exact hwsβ u hu
      exact partitionFn_assignPrefix_alpha_congr hα0 hα1 ws hnd_ws U' hwsU _ hwsβ'
        (fun i ↦ ns₁ i.succ) (fun i ↦ ns₂ i.succ) (fun i ↦ hns i.succ)
    · rw [assignPrefix_update_comm β' v (some (ns₁ 0)) ws hvnot,
          assignPrefix_update_comm β' v (some (ns₂ 0)) ws hvnot]
      have hnone1 : assignPrefix β' ws (fun i ↦ ns₁ i.succ) v = none := by
        rw [assignPrefix_apply_not_mem β' ws _ hvnot, hvβ]
      have hnone2 : assignPrefix β' ws (fun i ↦ ns₂ i.succ) v = none := by
        rw [assignPrefix_apply_not_mem β' ws _ hvnot, hvβ]
      rw [partitionFn_update_eq_erase_of_le_alphaFloor hα0 hα1 hvU hnone1 h10,
          partitionFn_update_eq_erase_of_le_alphaFloor hα0 hα1 hvU hnone2 h20]
      exact partitionFn_assignPrefix_alpha_congr hα0 hα1 ws hnd_ws (U'.erase v) hwsU_erase β' hwsβ
        (fun i ↦ ns₁ i.succ) (fun i ↦ ns₂ i.succ) (fun i ↦ hns i.succ)

/-- **True Marginals Are Prefix $\alpha$-Invariant**:
for `0 ≤ α ≤ 1/2` and a list `vs` of distinct unconstrained vertices in `U`, `trueMarginals`
satisfies `IsPrefixAlphaInvariant`. -/
theorem trueMarginals_isPrefixAlphaInvariant {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (N : ℕ)
    (β : V → Option ℕ) (vs : List V) (hnd : vs.Nodup) (hvsU : ∀ u ∈ vs, u ∈ U)
    (hvsβ : ∀ u ∈ vs, β u = none) :
    IsPrefixAlphaInvariant α N (trueMarginals G U (allowedUpper α N) N β vs) := by
  intro j tup₁ tup₂ htup
  have htake_nd_succ : (vs.take (j.1 + 1)).Nodup := hnd.take
  have htake_nd : (vs.take j.1).Nodup := hnd.take
  have htakeU_succ : ∀ u ∈ vs.take (j.1 + 1), u ∈ U :=
    fun u hu ↦ hvsU u (List.mem_of_mem_take hu)
  have htakeU : ∀ u ∈ vs.take j.1, u ∈ U := fun u hu ↦ hvsU u (List.mem_of_mem_take hu)
  have htakeβ_succ : ∀ u ∈ vs.take (j.1 + 1), β u = none :=
    fun u hu ↦ hvsβ u (List.mem_of_mem_take hu)
  have htakeβ : ∀ u ∈ vs.take j.1, β u = none := fun u hu ↦ hvsβ u (List.mem_of_mem_take hu)
  have hden :
      partitionFn G U (allowedUpper α N) N (takePrefixAssign β vs j.1 (Fin.init tup₁)) =
        partitionFn G U (allowedUpper α N) N (takePrefixAssign β vs j.1 (Fin.init tup₂)) := by
    refine partitionFn_assignPrefix_alpha_congr hα0 hα1 (vs.take j.1) htake_nd U htakeU β htakeβ
      _ _ fun i ↦ ?_
    have hi : i.1 < j.1 := lt_of_lt_of_le i.2 (List.length_take_le _ _)
    simpa [Fin.init] using htup ⟨i.1, Nat.lt_succ_of_lt hi⟩
  have hnum :
      partitionFn G U (allowedUpper α N) N (takePrefixAssign β vs (j.1 + 1) tup₁) =
        partitionFn G U (allowedUpper α N) N (takePrefixAssign β vs (j.1 + 1) tup₂) := by
    refine partitionFn_assignPrefix_alpha_congr hα0 hα1 (vs.take (j.1 + 1)) htake_nd_succ U
      htakeU_succ β htakeβ_succ _ _ fun i ↦ ?_
    have hi : i.1 < j.1 + 1 := lt_of_lt_of_le i.2 (List.length_take_le _ _)
    exact htup ⟨i.1, hi⟩
  have heq_den1 :
      assignPrefix β (vs.take j.1) (fun i ↦
        tup₁ ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩) =
      takePrefixAssign β vs j.1 (Fin.init tup₁) := rfl
  have heq_den2 :
      assignPrefix β (vs.take j.1) (fun i ↦
        tup₂ ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩) =
      takePrefixAssign β vs j.1 (Fin.init tup₂) := rfl
  have heq_num1 :
      Function.update (takePrefixAssign β vs j.1 (Fin.init tup₁)) vs[j.1]
        (some (tup₁ ⟨j.1, Nat.lt_succ_self _⟩)) =
      takePrefixAssign β vs (j.1 + 1) tup₁ :=
    (takePrefixAssign_succ_eq_init β vs j.2 tup₁).symm
  have heq_num2 :
      Function.update (takePrefixAssign β vs j.1 (Fin.init tup₂)) vs[j.1]
        (some (tup₂ ⟨j.1, Nat.lt_succ_self _⟩)) =
      takePrefixAssign β vs (j.1 + 1) tup₂ :=
    (takePrefixAssign_succ_eq_init β vs j.2 tup₂).symm
  rw [trueMarginals_def, trueMarginals_def, marginalProb_def, marginalProb_def,
    heq_den1, heq_den2, heq_num1, heq_num2, hden, hnum]

end TrueMarginalsFeasible

/-! ### 4. Closure under Recursion Operator and Linear Interpolations -/

section ClosureAndInterpolations

variable {V : Type*} [DecidableEq V]

/-- For any feasible marginal distribution `y` (relative to feasible `β`) and any prefix length
`k ≤ vs.length`, the total probability mass of `∏_{j < k} y^j(n̄_j)` over `[0, M]^k` equals `1`. -/
theorem feasibleMarginalDist_prod_sum_eq_one_prefix {G : SimpleGraph V} {U : Finset V}
    {α : ℝ} {N : ℕ} {β : V → Option ℕ} (hβ : IsFeasibleAssign G U (allowedUpper α N) N β)
    {vs : List V} {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) :
    ∀ (k : ℕ) (hk : k ≤ vs.length),
      (∑ ns ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (allowedUpper α N)),
        ∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
          fun i ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) = 1
  | 0, _ => by simp
  | k + 1, hk => by
    let M := allowedUpper α N
    have hk' : k < vs.length := Nat.lt_of_succ_le hk
    rw [piFinset_snoc_sum k (Finset.Icc 0 M)]
    have hsplit : ∀ p : Fin k → ℕ,
        (∑ x ∈ Finset.Icc 0 M,
          ∏ j : Fin (k + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
            fun i ↦ (Fin.snoc p x : Fin (k + 1) → ℕ) ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) =
        ∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
          fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
      intro p
      have hfactor : ∀ x ∈ Finset.Icc 0 M,
          (∏ j : Fin (k + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk⟩
            fun i ↦ (Fin.snoc p x : Fin (k + 1) → ℕ) ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) =
          (∏ j : Fin k, y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
            fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) *
            y ⟨k, hk'⟩ (Fin.snoc p x) := by
        intro x _
        rw [Fin.prod_univ_castSucc]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1
        funext i
        have hilt : i.1 < k := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.2) j.2
        change (Fin.snoc p x : Fin (k + 1) → ℕ) (Fin.castSucc ⟨i.1, hilt⟩) = p ⟨i.1, _⟩
        rw [Fin.snoc_castSucc]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      by_cases hp : IsFeasibleAssign G U M N (takePrefixAssign β vs k p)
      · have hw := feasibleMarginalDist_probDist hy ⟨k, hk'⟩ p hp
        rw [feasibleProbDist_sum_eq_one hw, mul_one]
      · cases k with
        | zero =>
          simp only [takePrefixAssign_zero] at hp
          exact absurd hβ hp
        | succ r =>
          have h0_factor : y ⟨r, Nat.lt_trans (Nat.lt_succ_self r) hk'⟩
              (fun i : Fin (r + 1) ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩) = 0 := by
            refine feasibleMarginalDist_eq_zero_of_not_feasible hy
              ⟨r, Nat.lt_trans (Nat.lt_succ_self r) hk'⟩ _ ?_
            simpa using hp
          have hprod0 : (∏ j : Fin (r + 1), y ⟨j.1, lt_of_lt_of_le j.2 hk'.le⟩
              fun i ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (Fin.last r)) h0_factor
          rw [hprod0, zero_mul]
    rw [Finset.sum_congr rfl (fun p _ ↦ hsplit p)]
    exact feasibleMarginalDist_prod_sum_eq_one_prefix hβ hy k hk'.le

/-- For `m ≤ ⌊α N⌋` (with `0 ≤ α ≤ 1`), `recursionNum (allowedUpper α N) N vs.length y m = 1`
for any feasible marginal distribution `y` relative to a feasible `β`. -/
theorem recursionNum_eq_one_of_le_alphaFloor {G : SimpleGraph V} {U : Finset V}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {N : ℕ} {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) {m : ℕ} (hm : m ≤ alphaFloor α N) :
    recursionNum (allowedUpper α N) N vs.length y m = 1 := by
  rw [recursionNum_def, allowedRange_eq_Icc_of_le hα0 hα1 N m hm]
  exact feasibleMarginalDist_prod_sum_eq_one_prefix hβ hy vs.length le_rfl

lemma recursionNum_nonneg {M N d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy0 : ∀ j tup, 0 ≤ y j tup) (n : ℕ) : 0 ≤ recursionNum M N d y n := by
  rw [recursionNum_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ hy0 j _

lemma recursionNum_antitone {M N d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy0 : ∀ j tup, 0 ≤ y j tup) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    recursionNum M N d y n₂ ≤ recursionNum M N d y n₁ := by
  rw [recursionNum_def, recursionNum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Finset.prod_nonneg fun j _ ↦ hy0 j _
  intro ns hns
  rw [Fintype.mem_piFinset] at hns ⊢
  intro j
  exact allowedRange_anti hn (hns j)

/-- **Denominator Lower Bound** (`\label{denominator}`, `sections/correlation_decay.tex:59–62`):
for `0 ≤ α ≤ 1/2`, `b ≤ ⌊(1 - α) N⌋`, and any feasible marginal distribution `y`,
$L_b(\mathbf{y}) \ge \lfloor \alpha N \rfloor + 1 > \alpha N$. -/
theorem recursionDenom_ge_alphaFloor_add_one {G : SimpleGraph V} {U : Finset V}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) :
    ((alphaFloor α N : ℝ) + 1) ≤
      recursionDenom (allowedUpper α N) N b vs.length y := by
  let M := allowedUpper α N
  let A := alphaFloor α N
  have hsum := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
  have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
  have hAmin : A ≤ min M (N - b) := le_min hAM (by omega)
  have hsub : Finset.Icc 0 A ⊆ Finset.Icc 0 (min M (N - b)) :=
    Finset.Icc_subset_Icc_right hAmin
  rw [recursionDenom_def]
  calc
    ((A : ℝ) + 1)
        = ∑ _m ∈ Finset.Icc 0 A, (1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one]
            push_cast
            rfl
    _ = ∑ m ∈ Finset.Icc 0 A, recursionNum M N vs.length y m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        exact (recursionNum_eq_one_of_le_alphaFloor hα0 (by linarith) hβ hy
          (Finset.mem_Icc.mp hm).2).symm
    _ ≤ ∑ m ∈ Finset.Icc 0 (min M (N - b)), recursionNum M N vs.length y m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ recursionNum_nonneg hy.1 m

/-- **Lemma (Closure under `f_{n,b}`)** (`\label{closure f}`, `sections/preliminaries.tex:82–91`):
if `y` is a feasible marginal distribution (relative to feasible `β`) and `b ≤ ⌊(1 - α) N⌋`,
then `n ↦ recursionMap (allowedUpper α N) N b vs.length y n` is a feasible probability
distribution. -/
theorem closure_recursionMap {G : SimpleGraph V} {U : Finset V}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) :
    IsFeasibleProbDist α N (recursionMap (allowedUpper α N) N b vs.length y) := by
  let M := allowedUpper α N
  let A := alphaFloor α N
  have hsum_AN := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
  have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
  have hAmin : A ≤ min M (N - b) := le_min hAM (by omega)
  have hL_ge : (A : ℝ) + 1 ≤ recursionDenom M N b vs.length y :=
    recursionDenom_ge_alphaFloor_add_one hα0 hα1 hb hβ hy
  have hL_pos : 0 < recursionDenom M N b vs.length y := lt_of_lt_of_le (by positivity) hL_ge
  have hnonneg : ∀ k, 0 ≤ recursionMap M N b vs.length y k := fun k ↦ by
    rw [recursionMap_def]
    split_ifs
    · exact div_nonneg (recursionNum_nonneg hy.1 k) hL_pos.le
    · exact le_rfl
  refine ⟨hnonneg, fun k hk ↦ ?_, ?_, fun k _ ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
  · have hnot : ¬ k ≤ min M (N - b) := by
      have := min_le_left M (N - b)
      omega
    rw [recursionMap_def, ite_eq_right hnot]
  · have hsub : Finset.Icc 0 (min M (N - b)) ⊆ Finset.Icc 0 M :=
      Finset.Icc_subset_Icc_right (min_le_left _ _)
    have hsum_cut :
        ∑ k ∈ Finset.Icc 0 M, recursionMap M N b vs.length y k =
          ∑ k ∈ Finset.Icc 0 (min M (N - b)), recursionMap M N b vs.length y k := by
      symm
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hk hnot
      rw [recursionMap_def, ite_eq_right (not_le_of_gt (hnot hk.1))]
    rw [hsum_cut]
    have hcongr :
        ∑ k ∈ Finset.Icc 0 (min M (N - b)), recursionMap M N b vs.length y k =
          ∑ k ∈ Finset.Icc 0 (min M (N - b)),
            recursionNum M N vs.length y k / recursionDenom M N b vs.length y := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [recursionMap_def, ite_eq_left (Finset.mem_Icc.mp hk).2]
    rw [hcongr, ← Finset.sum_div, ← recursionDenom_def, div_self hL_pos.ne']
  · by_cases hk1 : k + 1 ≤ min M (N - b)
    · have hk0 : k ≤ min M (N - b) := Nat.le_of_succ_le hk1
      rw [recursionMap_def, ite_eq_left hk1, recursionMap_def, ite_eq_left hk0]
      exact div_le_div_of_nonneg_right (recursionNum_antitone hy.1 (Nat.le_succ k)) hL_pos.le
    · rw [recursionMap_def, ite_eq_right hk1]
      exact hnonneg k
  · have hk1' : k₁ ≤ min M (N - b) := hk₁.trans hAmin
    have hk2' : k₂ ≤ min M (N - b) := hk₂.trans hAmin
    rw [recursionMap_def, ite_eq_left hk1', recursionMap_def, ite_eq_left hk2',
      recursionNum_eq_one_of_le_alphaFloor hα0 (by linarith) hβ hy hk₁,
      recursionNum_eq_one_of_le_alphaFloor hα0 (by linarith) hβ hy hk₂]

/-- **Lemma (Linear Interpolations, Probability Distributions)**:
convex combinations of feasible probability distributions are feasible probability distributions. -/
theorem linear_interpolation_probDist {α : ℝ} {N : ℕ} {w₁ w₂ : ℕ → ℝ}
    (hw₁ : IsFeasibleProbDist α N w₁) (hw₂ : IsFeasibleProbDist α N w₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsFeasibleProbDist α N (fun k ↦ t * w₁ k + (1 - t) * w₂ k) := by
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ht0 (feasibleProbDist_nonneg hw₁ k))
      (mul_nonneg ht1' (feasibleProbDist_nonneg hw₂ k))
  · dsimp only
    rw [feasibleProbDist_eq_zero_of_gt hw₁ hk, feasibleProbDist_eq_zero_of_gt hw₂ hk]
    ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      feasibleProbDist_sum_eq_one hw₁, feasibleProbDist_sum_eq_one hw₂]
    ring
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (hw₁.2.2.2.1 k hk) ht0)
      (mul_le_mul_of_nonneg_left (hw₂.2.2.2.1 k hk) ht1')
  · dsimp only
    rw [feasibleProbDist_const_on_alpha hw₁ hk₁ hk₂,
      feasibleProbDist_const_on_alpha hw₂ hk₁ hk₂]

/-- **Lemma (Linear Interpolations, Marginal Distributions)**:
convex combinations of feasible marginal distributions are feasible marginal distributions. -/
theorem linear_interpolation_marginalDist {G : SimpleGraph V} {U : Finset V}
    {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    {y₁ y₂ : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy₁ : IsFeasibleMarginalDist G U α N β vs y₁)
    (hy₂ : IsFeasibleMarginalDist G U α N β vs y₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsFeasibleMarginalDist G U α N β vs
      (fun j tup ↦ t * y₁ j tup + (1 - t) * y₂ j tup) := by
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨fun j tup ↦ ?_, fun j p hp ↦ ?_, fun j tup htup ↦ ?_, fun j tup₁ tup₂ h1 h2 ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ht0 (hy₁.1 j tup)) (mul_nonneg ht1' (hy₂.1 j tup))
  · exact linear_interpolation_probDist
      (feasibleMarginalDist_probDist hy₁ j p hp)
      (feasibleMarginalDist_probDist hy₂ j p hp) ht0 ht1
  · dsimp only
    rw [feasibleMarginalDist_eq_zero_of_not_feasible hy₁ j tup htup,
      feasibleMarginalDist_eq_zero_of_not_feasible hy₂ j tup htup]
    ring
  · dsimp only
    rw [feasibleMarginalDist_const_on_alpha hy₁ j h1 h2,
      feasibleMarginalDist_const_on_alpha hy₂ j h1 h2]

/-- Convex combinations preserve prefix $\alpha$-invariance. -/
theorem linear_interpolation_prefixAlphaInvariant {α : ℝ} {N d : ℕ}
    {y₁ y₂ : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy₁ : IsPrefixAlphaInvariant α N y₁) (hy₂ : IsPrefixAlphaInvariant α N y₂) (t : ℝ) :
    IsPrefixAlphaInvariant α N (fun j tup ↦ t * y₁ j tup + (1 - t) * y₂ j tup) := by
  intro j tup₁ tup₂ htup
  dsimp only
  rw [hy₁ j tup₁ tup₂ htup, hy₂ j tup₁ tup₂ htup]

end ClosureAndInterpolations

end Papers.arxiv_2312_03906
