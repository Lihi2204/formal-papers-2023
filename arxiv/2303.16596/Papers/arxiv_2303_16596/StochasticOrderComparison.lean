module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.AlphaCriticality

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact

/-!
# Stochastic Dominance Comparison for $\alpha$-Sequences and General Removal Sequences

Analytic comparison of giant vertex and edge proportions under `StochDomAlpha`: finite greedy
$\varepsilon$-transformation chains approximating dominated $\alpha$-sequences (Lemma C.5), the
sandwich inequality between top and bottom $\alpha$-removal together with strict separation
$\bar{\alpha}_c < \underline{\alpha}_c$ for non-degenerate supercritical laws (Theorem A.4),
the `PMF.pure 3` non-degeneracy witness, comparison for sequences with different
totals (Lemma C.6), and general comparison over $[0, 1]^{\mathbb{N}}$ (Corollary A.4) from
Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs after centrality-based
vertex removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Theorem A.4, Corollary A.4, Lemma C.5, and Lemma C.6
  (lines 430–448, 1386–1410, 1718–1901).

## Formalization notes

- Theorem A.4 (`new.tex` line 441) states $\underline{\alpha}_c > \bar{\alpha}_c$ without a
  non-degeneracy hypothesis; on a degenerate $3$-regular law `p = PMF.pure 3`,
  $\bar{\alpha}_c = \underline{\alpha}_c = 1/2$ (`erratum_barAlphaCrit_eq_underAlphaCrit_pure3`).
  Adding `∀ d : ℕ, (p d).toReal < 1` gives the sharp strict gap `barAlphaCrit_lt_underAlphaCrit`.
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal

/-! ### 1. Finite $\varepsilon$-Transformation Chains and Lemma 3.14 -/

/-- Application of a finite sequence of `(i, j, ε)` $\varepsilon$-transformations to a removal
sequence `r`. -/
noncomputable def alphaEpsChain (p : PMF ℕ) (r : ℕ → ℝ) : List (ℕ × ℕ × ℝ) → ℕ → ℝ
  | [] => r
  | (i, j, ε) :: rest => alphaEpsChain p (epsTransform p r i (j - i) ε) rest

@[simp] theorem alphaEpsChain_nil (p : PMF ℕ) (r : ℕ → ℝ) : alphaEpsChain p r [] = r := by
  unfold alphaEpsChain; rfl

@[simp] theorem alphaEpsChain_cons (p : PMF ℕ) (r : ℕ → ℝ) (i j : ℕ) (ε : ℝ)
    (rest : List (ℕ × ℕ × ℝ)) :
    alphaEpsChain p r ((i, j, ε) :: rest) =
      alphaEpsChain p (epsTransform p r i (j - i) ε) rest := by
  conv_lhs => unfold alphaEpsChain

/-- Stepwise validity predicate for a finite chain of `(i, j, ε)` transformations starting from
`r`. -/
def ValidAlphaEpsChain (p : PMF ℕ) (r : ℕ → ℝ) : List (ℕ × ℕ × ℝ) → Prop
  | [] => True
  | (i, j, ε) :: rest =>
    1 ≤ i ∧ i < j ∧ 0 ≤ ε ∧ ε ≤ epsMax p r i (j - i) ∧
      ValidAlphaEpsChain p (epsTransform p r i (j - i) ε) rest

@[simp] theorem validAlphaEpsChain_nil (p : PMF ℕ) (r : ℕ → ℝ) :
    ValidAlphaEpsChain p r [] ↔ True := Iff.rfl

@[simp] theorem validAlphaEpsChain_cons (p : PMF ℕ) (r : ℕ → ℝ) (i j : ℕ) (ε : ℝ)
    (rest : List (ℕ × ℕ × ℝ)) :
    ValidAlphaEpsChain p r ((i, j, ε) :: rest) ↔
      1 ≤ i ∧ i < j ∧ 0 ≤ ε ∧ ε ≤ epsMax p r i (j - i) ∧
        ValidAlphaEpsChain p (epsTransform p r i (j - i) ε) rest := Iff.rfl

private lemma isAlphaSeq_alphaEpsChain {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {steps : List (ℕ × ℕ × ℝ)} (hr : IsAlphaSeq p α r) (hv : ValidAlphaEpsChain p r steps) :
    IsAlphaSeq p α (alphaEpsChain p r steps) := by
  induction steps generalizing r with
  | nil => exact hr
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩; rcases hv with ⟨hi, hij, hε0, hεm, hrest⟩
    exact ih (isAlphaSeq_epsTransform hr hi (by omega) ⟨hε0, hεm⟩) hrest

private lemma etaParam_alphaEpsChain_le {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {steps : List (ℕ × ℕ × ℝ)} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsAlphaSeq p α r) (hv : ValidAlphaEpsChain p r steps) :
    etaParam p (alphaEpsChain p r steps) ≤ etaParam p r := by
  induction steps generalizing r with
  | nil => exact le_rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩; rcases hv with ⟨hi, hij, hε0, hεm, hrest⟩
    exact (ih (isAlphaSeq_epsTransform hr hi (by omega) ⟨hε0, hεm⟩) hrest).trans
      (etaParam_epsTransform_le hp0 hmean hr hi (by omega) ⟨hε0, hεm⟩)

private lemma giantVertexProp_le_alphaEpsChain {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {steps : List (ℕ × ℕ × ℝ)} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsAlphaSeq p α r) (hv : ValidAlphaEpsChain p r steps) :
    giantVertexProp p r ≤ giantVertexProp p (alphaEpsChain p r steps) := by
  induction steps generalizing r with
  | nil => exact le_rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩; rcases hv with ⟨hi, hij, hε0, hεm, hrest⟩
    exact (giantVertexProp_le_epsTransform hp0 hmean hr hi (by omega) ⟨hε0, hεm⟩).trans
      (ih (isAlphaSeq_epsTransform hr hi (by omega) ⟨hε0, hεm⟩) hrest)

private lemma giantEdgeProp_le_alphaEpsChain {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {steps : List (ℕ × ℕ × ℝ)} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsAlphaSeq p α r) (hv : ValidAlphaEpsChain p r steps) :
    giantEdgeProp p r ≤ giantEdgeProp p (alphaEpsChain p r steps) := by
  induction steps generalizing r with
  | nil => exact le_rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩; rcases hv with ⟨hi, hij, hε0, hεm, hrest⟩
    exact (giantEdgeProp_le_epsTransform hp0 hmean hr hi (by omega) ⟨hε0, hεm⟩).trans
      (ih (isAlphaSeq_epsTransform hr hi (by omega) ⟨hε0, hεm⟩) hrest)

private lemma pmf_mul_epsTransform_step {p : PMF ℕ} {q : ℕ → ℝ} {i j : ℕ} {ε : ℝ} (hij : i < j)
    (hε : ε ∈ Set.Icc 0 (epsMax p q i (j - i))) (m : ℕ) :
    (p m).toReal * epsTransform p q i (j - i) ε m =
      (p m).toReal * q m + (if m = i then ε else 0) - (if m = j then ε else 0) := by
  rcases eq_or_ne m i with rfl | hmi
  · rw [pmf_mul_epsTransform_first hε]; simp [hij.ne]
  · rcases eq_or_ne m j with hmj | hmj
    · subst hmj
      have hj_eq : i + (m - i) = m := Nat.add_sub_cancel' hij.le
      have h1 := pmf_mul_epsTransform_add (p := p) (r := q) (k := i) (l := m - i) (by omega) hε
      rw [hj_eq] at h1; rw [h1]; simp [hmi]
    · have hm_ne : m ≠ i + (j - i) := by omega
      rw [epsTransform_apply_of_ne p q hmi hm_ne]; simp [hmi, hmj]

private lemma alphaStep_bounds {p : PMF ℕ} {q : ℕ → ℝ} {i j : ℕ} {ε : ℝ}
    {rest : List (ℕ × ℕ × ℝ)} (hij : i < j)
    (hstep : ∀ s ∈ (i, j, ε) :: rest, 1 ≤ s.1 ∧ s.1 < s.2.1 ∧ 0 ≤ s.2.2)
    (hout : ∀ k : ℕ, (((i, j, ε) :: rest).map fun s ↦ if s.1 = k then s.2.2 else 0).sum ≤
      (p k).toReal * (1 - q k))
    (hin : ∀ k : ℕ, (((i, j, ε) :: rest).map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum ≤
      (p k).toReal * q k) :
    ε ≤ epsMax p q i (j - i) ∧
      (∀ m : ℕ, (rest.map fun s ↦ if s.1 = m then s.2.2 else 0).sum ≤
        (p m).toReal * (1 - epsTransform p q i (j - i) ε m)) ∧
      (∀ m : ℕ, (rest.map fun s ↦ if s.2.1 = m then s.2.2 else 0).sum ≤
        (p m).toReal * epsTransform p q i (j - i) ε m) := by
  have hε0 : 0 ≤ ε := (hstep (i, j, ε) (List.mem_cons_self ..)).2.2
  have hnn : ∀ (f : ℕ × ℕ × ℝ → ℕ),
      0 ≤ (rest.map fun s ↦ if f s = f (i, j, ε) then s.2.2 else 0).sum :=
    fun f ↦ List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
      split_ifs <;> [exact (hstep s (List.mem_cons_of_mem _ hs)).2.2; exact le_rfl]
  have hε_first : ε ≤ (p i).toReal * (1 - q i) := by
    have hi := hout i; simp only [List.map_cons, List.sum_cons, ↓reduceIte] at hi
    linarith [hnn Prod.fst]
  have hε_second : ε ≤ (p (i + (j - i))).toReal * q (i + (j - i)) := by
    have hj := hin j; simp only [List.map_cons, List.sum_cons, ↓reduceIte] at hj
    have hrest_nn : 0 ≤ (rest.map fun s ↦ if s.2.1 = j then s.2.2 else 0).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        split_ifs <;> [exact (hstep s (List.mem_cons_of_mem _ hs)).2.2; exact le_rfl]
    rw [Nat.add_sub_cancel' hij.le]; linarith
  have hε_max : ε ≤ epsMax p q i (j - i) := by rw [epsMax_def]; exact le_min hε_first hε_second
  refine ⟨hε_max, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hm := hout m
    simp only [List.map_cons, List.sum_cons, eq_comm (a := i)] at hm
    have heq := pmf_mul_epsTransform_step hij ⟨hε0, hε_max⟩ m
    have h1 : (p m).toReal * (1 - epsTransform p q i (j - i) ε m) =
        (p m).toReal * (1 - q m) - (if m = i then ε else 0) + (if m = j then ε else 0) := by
      linarith
    rw [h1]; split_ifs at hm ⊢ <;> linarith
  · have hm := hin m
    simp only [List.map_cons, List.sum_cons, eq_comm (a := j)] at hm
    rw [pmf_mul_epsTransform_step hij ⟨hε0, hε_max⟩ m]
    split_ifs at hm ⊢ <;> linarith

private lemma validAlphaEpsChain_of_bounds {p : PMF ℕ} {q : ℕ → ℝ} {steps : List (ℕ × ℕ × ℝ)}
    (hstep : ∀ s ∈ steps, 1 ≤ s.1 ∧ s.1 < s.2.1 ∧ 0 ≤ s.2.2)
    (hout : ∀ k : ℕ, (steps.map fun s ↦ if s.1 = k then s.2.2 else 0).sum ≤
      (p k).toReal * (1 - q k))
    (hin : ∀ k : ℕ, (steps.map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum ≤
      (p k).toReal * q k) :
    ValidAlphaEpsChain p q steps := by
  induction steps generalizing q with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩
    obtain ⟨hi, hij, hε0⟩ := hstep (i, j, ε) (List.mem_cons_self ..)
    obtain ⟨hε_max, hout', hin'⟩ := alphaStep_bounds hij hstep hout hin
    exact ⟨hi, hij, hε0, hε_max, ih (fun s hs ↦ hstep s (List.mem_cons_of_mem _ hs)) hout' hin'⟩

private lemma pmf_mul_alphaEpsChain {p : PMF ℕ} {q : ℕ → ℝ} {steps : List (ℕ × ℕ × ℝ)}
    (hstep : ∀ s ∈ steps, 1 ≤ s.1 ∧ s.1 < s.2.1 ∧ 0 ≤ s.2.2)
    (hout : ∀ k : ℕ, (steps.map fun s ↦ if s.1 = k then s.2.2 else 0).sum ≤
      (p k).toReal * (1 - q k))
    (hin : ∀ k : ℕ, (steps.map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum ≤
      (p k).toReal * q k)
    (k : ℕ) :
    (p k).toReal * alphaEpsChain p q steps k = (p k).toReal * q k +
      (steps.map fun s ↦ if s.1 = k then s.2.2 else 0).sum -
      (steps.map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum := by
  induction steps generalizing q with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩
    obtain ⟨_, hij, hε0⟩ := hstep (i, j, ε) (List.mem_cons_self ..)
    obtain ⟨hε_max, hout', hin'⟩ := alphaStep_bounds hij hstep hout hin
    rw [alphaEpsChain_cons, ih (fun s hs ↦ hstep s (List.mem_cons_of_mem _ hs)) hout' hin',
      pmf_mul_epsTransform_step hij ⟨hε0, hε_max⟩ k]
    simp only [List.map_cons, List.sum_cons, show (i = k) ↔ (k = i) from eq_comm,
      show (j = k) ↔ (k = j) from eq_comm]
    ring

private noncomputable def alphaGreedyChain (p : PMF ℕ) (r' r : ℕ → ℝ) (M : ℕ) :
    List (ℕ × ℕ × ℝ) :=
  (List.range M).flatMap fun i ↦ (List.range M).flatMap fun j ↦
    if 1 ≤ i ∧ i < j then
      [(i, j, greedyTransport (fun k ↦ (p k).toReal * r' k) (fun k ↦ (p k).toReal * r k) i j)]
    else []

private lemma sum_map_flatMap_range {β : Type*} (M : ℕ) (g : ℕ → List β) (f : β → ℝ) :
    (((List.range M).flatMap g).map f).sum = ∑ i ∈ Finset.range M, ((g i).map f).sum := by
  induction M with
  | zero => simp
  | succ M ih => simp [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ih]

private lemma alphaGreedyChain_mem_prop {p : PMF ℕ} {r' r : ℕ → ℝ} {M : ℕ}
    {s : ℕ × ℕ × ℝ} (hs : s ∈ alphaGreedyChain p r' r M) :
    1 ≤ s.1 ∧ s.1 < s.2.1 ∧ 0 ≤ s.2.2 := by
  simp only [alphaGreedyChain, List.mem_flatMap, List.mem_range] at hs
  rcases hs with ⟨i, _, j, _, h⟩; split_ifs at h with hij
  · simp only [List.mem_singleton] at h; subst h
    exact ⟨hij.1, hij.2, greedyTransport_nonneg _ _ _ _⟩
  · simp at h

private lemma alphaGreedyChain_sum_map {p : PMF ℕ} (r' r : ℕ → ℝ) (M : ℕ)
    (f : ℕ × ℕ × ℝ → ℝ) :
    ((alphaGreedyChain p r' r M).map f).sum = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      if 1 ≤ i ∧ i < j then
        f (i, j, greedyTransport (fun k ↦ (p k).toReal * r' k)
          (fun k ↦ (p k).toReal * r k) i j) else 0 := by
  rw [alphaGreedyChain, sum_map_flatMap_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_map_flatMap_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

private lemma alphaGreedyChain_out_sum {p : PMF ℕ} (r' r : ℕ → ℝ) (M k : ℕ) :
    ((alphaGreedyChain p r' r M).map fun s ↦ if s.1 = k then s.2.2 else 0).sum =
      if 1 ≤ k ∧ k < M then ∑ j ∈ Finset.range M, if k < j then
        greedyTransport (fun m ↦ (p m).toReal * r' m) (fun m ↦ (p m).toReal * r m) k j
      else 0 else 0 := by
  rw [alphaGreedyChain_sum_map r' r M]; by_cases hk : 1 ≤ k ∧ k < M
  · simp only [hk]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs <;> simp_all) (fun hkM ↦ absurd (Finset.mem_range.mpr hk.2) hkM)]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.mem_range] at hi; split_ifs <;> [omega; rfl; rfl]

private lemma alphaGreedyChain_in_sum {p : PMF ℕ} (r' r : ℕ → ℝ) (M k : ℕ) :
    ((alphaGreedyChain p r' r M).map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum =
      if k < M then ∑ i ∈ Finset.range M, if 1 ≤ i ∧ i < k then
        greedyTransport (fun m ↦ (p m).toReal * r' m) (fun m ↦ (p m).toReal * r m) i k
      else 0 else 0 := by
  rw [alphaGreedyChain_sum_map r' r M, Finset.sum_comm]; by_cases hk : k < M
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ Finset.sum_eq_zero fun i _ ↦ by
        split_ifs <;> simp_all) (fun hkM ↦ absurd (Finset.mem_range.mpr hk) hkM)]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [Finset.mem_range] at hj; split_ifs <;> [omega; rfl; rfl]

private lemma greedyTransport_zero_left {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (j : ℕ) :
    greedyTransport a b 0 j = 0 := by
  rw [greedyTransport_def]
  have hS1 : ∑ k ∈ Finset.range 1, max (a k - b k) 0 = 0 := by simp [ha0, hb0]
  have hT0 : 0 ≤ ∑ k ∈ Finset.range (j + 1), max (b k - a k) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hT'0 : 0 ≤ ∑ k ∈ Finset.range j, max (b k - a k) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  simp only [Nat.zero_add, hS1, Finset.range_zero, Finset.sum_empty]
  rw [min_eq_left hT0, max_eq_right hT'0, zero_sub, max_eq_left (neg_nonpos.mpr hT'0)]

private lemma stochDomAlpha_approx {p : PMF ℕ} {α : ℝ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsAlphaSeq p α r) (hr' : IsAlphaSeq p α r') (hdom : StochDomAlpha p r' r) :
    etaParam p r' ≤ etaParam p r ∧ giantVertexProp p r ≤ giantVertexProp p r' ∧
      giantEdgeProp p r ≤ giantEdgeProp p r' := by
  let a : ℕ → ℝ := fun k ↦ (p k).toReal * r' k
  let b : ℕ → ℝ := fun k ↦ (p k).toReal * r k
  have hdom_r : ∀ K : ℕ, ∑ k ∈ Finset.range K, b k ≤ ∑ k ∈ Finset.range K, a k :=
    (stochDomAlpha_iff_range hp0 hr' hr).mp hdom
  have hout_le (M k : ℕ) :
      ((alphaGreedyChain p r' r M).map fun s ↦ if s.1 = k then s.2.2 else 0).sum ≤
        (p k).toReal * (1 - r k) := by
    rw [alphaGreedyChain_out_sum r' r M k]; split_ifs with hk
    · have hsum : ∑ j ∈ Finset.range M, (if k < j then greedyTransport a b k j else 0) ≤
          ∑ j ∈ Finset.range M, greedyTransport a b k j :=
        Finset.sum_le_sum fun j _ ↦ by
          split_ifs <;> [exact le_rfl; exact greedyTransport_nonneg _ _ _ _]
      refine hsum.trans ((sum_range_greedyTransport_le a b k M).trans (max_le ?_ ?_))
      · dsimp [a, b]; rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hr'.isRemovalSeq.le_one hk.1) _)
          ENNReal.toReal_nonneg
      · exact mul_nonneg ENNReal.toReal_nonneg (hr.isRemovalSeq.one_sub_nonneg hk.1)
    · rcases eq_or_ne k 0 with rfl | hk0; · simp [hp0]
      · exact mul_nonneg ENNReal.toReal_nonneg
          (hr.isRemovalSeq.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hk0))
  have hin_le (M k : ℕ) :
      ((alphaGreedyChain p r' r M).map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum ≤
        (p k).toReal * r k := by
    rw [alphaGreedyChain_in_sum r' r M k]; split_ifs with hk
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp [hp0]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hsub : ∑ i ∈ Finset.range M, (if 1 ≤ i ∧ i < k then greedyTransport a b i k else 0) ≤
            ∑ i ∈ Finset.range k, greedyTransport a b i k := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
            (fun _ _ _ ↦ greedyTransport_nonneg _ _ _ _)
          exact (Finset.mem_filter.mp hi).2.2 |> Finset.mem_range.mpr
        refine hsub.trans ((sum_range_greedyTransport_col hdom_r k).symm ▸ max_le ?_ ?_)
        · dsimp [a, b]; rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (hr'.isRemovalSeq.nonneg hk1))
            ENNReal.toReal_nonneg
        · exact mul_nonneg ENNReal.toReal_nonneg (hr.isRemovalSeq.nonneg hk1)
    · rcases eq_or_ne k 0 with rfl | hk0; · simp [hp0]
      · exact mul_nonneg ENNReal.toReal_nonneg
          (hr.isRemovalSeq.nonneg (Nat.one_le_iff_ne_zero.mpr hk0))
  let rM : ℕ → ℕ → ℝ := fun M ↦ alphaEpsChain p r (alphaGreedyChain p r' r M)
  have hvalid (M : ℕ) : ValidAlphaEpsChain p r (alphaGreedyChain p r' r M) :=
    validAlphaEpsChain_of_bounds (fun _ hs ↦ alphaGreedyChain_mem_prop hs)
      (hout_le M) (hin_le M)
  have hrM_alpha (M : ℕ) : IsAlphaSeq p α (rM M) :=
    isAlphaSeq_alphaEpsChain hr (hvalid M)
  have hη_le (M : ℕ) : etaParam p (rM M) ≤ etaParam p r :=
    etaParam_alphaEpsChain_le hp0 hmean hr (hvalid M)
  have hv_le (M : ℕ) : giantVertexProp p r ≤ giantVertexProp p (rM M) :=
    giantVertexProp_le_alphaEpsChain hp0 hmean hr (hvalid M)
  have he_le (M : ℕ) : giantEdgeProp p r ≤ giantEdgeProp p (rM M) :=
    giantEdgeProp_le_alphaEpsChain hp0 hmean hr (hvalid M)
  have hrM_lim (k : ℕ) : Tendsto (fun M ↦ (p k).toReal * rM M k) atTop (𝓝 (a k)) := by
    have hev : ∀ᶠ M in atTop, (p k).toReal * rM M k = b k +
        (∑ j ∈ Finset.range M, greedyTransport a b k j) - max (b k - a k) 0 := by
      filter_upwards [eventually_gt_atTop k] with M hkM
      rw [show rM M k = alphaEpsChain p r (alphaGreedyChain p r' r M) k from rfl,
        pmf_mul_alphaEpsChain (fun _ hs ↦ alphaGreedyChain_mem_prop hs) (hout_le M) (hin_le M) k,
        alphaGreedyChain_out_sum r' r M k, alphaGreedyChain_in_sum r' r M k]
      have hout : (if 1 ≤ k ∧ k < M then ∑ j ∈ Finset.range M,
          if k < j then greedyTransport a b k j else 0 else 0) =
          ∑ j ∈ Finset.range M, greedyTransport a b k j := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp only [show ¬(1 ≤ 0 ∧ 0 < M) by omega, ↓reduceIte]
          exact (Finset.sum_eq_zero fun j _ ↦
            greedyTransport_zero_left (by simp [a, hp0]) (by simp [b, hp0]) j).symm
        · have hk1 : 1 ≤ k := hk0; simp only [hk1, hkM, and_self, ↓reduceIte]
          exact Finset.sum_congr rfl fun j _ ↦ by
            split_ifs with hkj <;>
              [rfl; exact (greedyTransport_eq_zero_of_ge hdom_r (not_lt.mp hkj)).symm]
      have hin : (if k < M then ∑ i ∈ Finset.range M, (if 1 ≤ i ∧ i < k then
          greedyTransport a b i k else 0) else 0) = max (b k - a k) 0 := by
        simp only [hkM, ↓reduceIte]; rw [← sum_range_greedyTransport_col hdom_r k]
        have hz0 : greedyTransport a b 0 k = 0 :=
          greedyTransport_zero_left (by simp [a, hp0]) (by simp [b, hp0]) k
        have hcongr : ∑ i ∈ Finset.range M, (if 1 ≤ i ∧ i < k then greedyTransport a b i k else 0) =
            ∑ i ∈ Finset.range M, (if i < k then greedyTransport a b i k else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rcases Nat.eq_zero_or_pos i with rfl | hi0; · simp [hz0]
            · simp [show 1 ≤ i from hi0]
        rw [hcongr, ← Finset.sum_filter, show (Finset.range M).filter (· < k) = Finset.range k
          from by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      rw [hout, hin]
    have htsum : (∑' i : ℕ, a i) = ∑' i : ℕ, b i := by
      dsimp [a, b]; rw [← expectedRemoval_def, ← expectedRemoval_def,
        hr'.expectedRemoval_eq, hr.expectedRemoval_eq]
    have hrow_lim := tendsto_sum_range_greedyTransport_row
      (summable_expectedRemoval hp0 hr'.isRemovalSeq)
      (summable_expectedRemoval hp0 hr.isRemovalSeq) htsum k
    have hid : b k + max (a k - b k) 0 - max (b k - a k) 0 = a k := by
      rcases le_total (a k) (b k) with hk | hk <;>
        [rw [max_eq_right (sub_nonpos.mpr hk), max_eq_left (sub_nonneg.mpr hk)];
         rw [max_eq_left (sub_nonneg.mpr hk), max_eq_right (sub_nonpos.mpr hk)]] <;> ring
    have hlim := ((tendsto_const_nhds (x := b k)).add hrow_lim).sub
      (tendsto_const_nhds (x := max (b k - a k) 0))
    rw [hid] at hlim; exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  rcases le_or_gt (nuENNReal p r) 1 with hnu | hnu
  · have hη_eq : etaParam p r = 1 := hr.etaParam_eq_one hp0 hmean hnu
    exact ⟨hη_eq ▸ (etaParam_mem_Icc hp0 hmean hr'.isRemovalSeq).2,
      (hr.giantVertexProp_eq_zero_of_le_one hp0 hmean hnu) ▸
        giantVertexProp_nonneg hp0 hmean hr'.isRemovalSeq,
      (hr.giantEdgeProp_eq_zero_of_le_one hp0 hmean hnu) ▸
        giantEdgeProp_nonneg hp0 hmean hr'.isRemovalSeq⟩
  · have hnu' : (1 : ℝ≥0∞) < nuENNReal p r' :=
      hnu.trans_le (nuENNReal_le_of_stochDomAlpha hr.isRemovalSeq hr'.isRemovalSeq hdom)
    obtain ⟨η_star, hη_mem, φ, hφ_mono, hη_lim₀⟩ := isCompact_Icc.tendsto_subseq
      (x := fun M ↦ etaParam p (rM M))
      (fun M ↦ etaParam_mem_Icc hp0 hmean (hrM_alpha M).isRemovalSeq)
    have hη_lim : Tendsto (fun n ↦ etaParam p (rM (φ n))) atTop (𝓝 η_star) := hη_lim₀
    have hη_le_r : η_star ≤ etaParam p r :=
      le_of_tendsto' hη_lim fun n ↦ hη_le (φ n)
    have hη_lt1 : η_star < 1 :=
      hη_le_r.trans_lt (hr.etaParam_mem_Ioo hp0 hmean hnu).2
    have hη_pos : 0 < η_star := by
      have hlb : 0 < α / pmfMean p := (hr.alpha_div_pmfMean_bounds hp0 hmean).1
      exact hlb.trans_le (ge_of_tendsto' hη_lim fun n ↦ by
        have hb := (hrM_alpha (φ n)).alpha_div_pmfMean_bounds hp0 hmean
        exact hb.2.1.trans hb.2.2)
    have hsurv_lim (k : ℕ) :
        Tendsto (fun n ↦ (1 - rM (φ n) k) * (p k).toReal) atTop
          (𝓝 ((1 - r' k) * (p k).toReal)) := by
      have hid (s : ℕ → ℝ) : (1 - s k) * (p k).toReal = (p k).toReal - (p k).toReal * s k := by
        ring
      simp_rw [hid]
      exact (tendsto_const_nhds (x := (p k).toReal)).sub
        ((hrM_lim k).comp hφ_mono.tendsto_atTop)
    have hed_lim : Tendsto (fun n ↦ expectedDegRemoval p (rM (φ n))) atTop
        (𝓝 (expectedDegRemoval p r')) := by
      simp_rw [expectedDegRemoval_def, mul_assoc]
      refine tendsto_tsum_of_dominated_convergence hmean
        (fun j ↦ tendsto_const_nhds.mul ((hrM_lim j).comp hφ_mono.tendsto_atTop))
        (Eventually.of_forall fun n j ↦ ?_)
      rcases eq_or_ne j 0 with rfl | hj0; · simp [hp0]
      · have hj1 := Nat.one_le_iff_ne_zero.mpr hj0
        have hrj := (hrM_alpha (φ n)).isRemovalSeq
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j)
          (mul_nonneg ENNReal.toReal_nonneg (hrj.nonneg hj1)))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right ENNReal.toReal_nonneg (hrj.le_one hj1)) (Nat.cast_nonneg j)
    have hbr_lim : Tendsto (fun n ↦ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 - rM (φ n) (j + 1)) *
        (p (j + 1)).toReal * (etaParam p (rM (φ n))) ^ j) atTop
        (𝓝 (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 - r' (j + 1)) * (p (j + 1)).toReal *
          η_star ^ j)) := by
      refine tendsto_tsum_of_dominated_convergence ((summable_nat_add_iff 1).mpr hmean)
        (fun j ↦ ?_) (Eventually.of_forall fun n j ↦ ?_)
      · simpa only [mul_assoc] using (tendsto_const_nhds.mul (hsurv_lim (j + 1))).mul
          (hη_lim.pow j)
      · have hrj := (hrM_alpha (φ n)).isRemovalSeq
        have hηn := etaParam_mem_Icc hp0 hmean hrj
        have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * (1 - rM (φ n) (j + 1)) * (p (j + 1)).toReal *
            (etaParam p (rM (φ n))) ^ j :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (hrj.one_sub_nonneg (Nat.succ_pos j))) ENNReal.toReal_nonneg)
            (pow_nonneg hηn.1 j)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc ((j + 1 : ℕ) : ℝ) * (1 - rM (φ n) (j + 1)) * (p (j + 1)).toReal *
              (etaParam p (rM (φ n))) ^ j
            ≤ ((j + 1 : ℕ) : ℝ) * 1 * (p (j + 1)).toReal * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (hrj.one_sub_le_one (Nat.succ_pos j)) (Nat.cast_nonneg _))
                ENNReal.toReal_nonneg) (pow_le_one₀ hηn.1 hηn.2) (pow_nonneg hηn.1 j)
                (by positivity)
          _ = ((j + 1 : ℕ) : ℝ) * (p (j + 1)).toReal := by ring
    have hbr_eq_n (n : ℕ) : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 - rM (φ n) (j + 1)) *
        (p (j + 1)).toReal * (etaParam p (rM (φ n))) ^ j) =
        pmfMean p * etaParam p (rM (φ n)) - expectedDegRemoval p (rM (φ n)) :=
      tsum_deg_one_sub_etaParam_pow hp0 hmean (hrM_alpha (φ n)).isRemovalSeq
    have hrhs_lim : Tendsto (fun n ↦ pmfMean p * etaParam p (rM (φ n)) -
        expectedDegRemoval p (rM (φ n))) atTop
        (𝓝 (pmfMean p * η_star - expectedDegRemoval p r')) :=
      (tendsto_const_nhds.mul hη_lim).sub hed_lim
    have hfix_star : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 - r' (j + 1)) * (p (j + 1)).toReal *
        η_star ^ j) = pmfMean p * η_star - expectedDegRemoval p r' :=
      tendsto_nhds_unique hbr_lim (hrhs_lim.congr fun n ↦ (hbr_eq_n n).symm)
    have hgd_star : genFunDeriv p r' η_star = (pmfMean p / betaParam p r') * η_star := by
      rw [genFunDeriv_def, hfix_star]; ring
    obtain ⟨_, _, huniq⟩ := hr'.etaParam_unique_Ioo hp0 hmean hnu'
    have hη_eq : η_star = etaParam p r' :=
      (huniq η_star ⟨⟨hη_pos, hη_lt1⟩, hgd_star⟩).trans
        (huniq (etaParam p r') ⟨hr'.etaParam_mem_Ioo hp0 hmean hnu',
          genFunDeriv_etaParam hp0 hmean hr'.isRemovalSeq⟩).symm
    have hv_lim : Tendsto (fun n ↦ giantVertexProp p (rM (φ n))) atTop
        (𝓝 (giantVertexProp p r')) := by
      have hsum_lim : Tendsto (fun n ↦ ∑' i : ℕ, (1 - rM (φ n) i) * (p i).toReal *
          (etaParam p (rM (φ n))) ^ i) atTop
          (𝓝 (∑' i : ℕ, (1 - r' i) * (p i).toReal * (etaParam p r') ^ i)) := by
        refine tendsto_tsum_of_dominated_convergence (summable_pmf_toReal p)
          (fun i ↦ (hsurv_lim i).mul ((hη_eq ▸ hη_lim).pow i))
          (Eventually.of_forall fun n i ↦ ?_)
        rcases eq_or_ne i 0 with rfl | hi0; · simp [hp0]
        · have hi1 := Nat.one_le_iff_ne_zero.mpr hi0
          have hrj := (hrM_alpha (φ n)).isRemovalSeq
          have hηn := etaParam_mem_Icc hp0 hmean hrj
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hrj.one_sub_nonneg hi1)
            ENNReal.toReal_nonneg) (pow_nonneg hηn.1 i))]
          exact (mul_le_of_le_one_right (mul_nonneg (hrj.one_sub_nonneg hi1)
            ENNReal.toReal_nonneg) (pow_le_one₀ hηn.1 hηn.2)).trans
            (mul_le_of_le_one_left ENNReal.toReal_nonneg (hrj.one_sub_le_one hi1))
      have h_eq (s : ℕ → ℝ) (hs : IsAlphaSeq p α s) :
          giantVertexProp p s =
            1 - α - ∑' i : ℕ, (1 - s i) * (p i).toReal * (etaParam p s) ^ i := by
        rw [giantVertexProp_def, hs.expectedRemoval_eq]
      simp_rw [fun n ↦ h_eq _ (hrM_alpha (φ n)), h_eq _ hr']
      exact tendsto_const_nhds.sub hsum_lim
    have he_lim : Tendsto (fun n ↦ giantEdgeProp p (rM (φ n))) atTop
        (𝓝 (giantEdgeProp p r')) := by
      simp_rw [giantEdgeProp_def]
      exact (tendsto_const_nhds.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((hη_eq ▸ hη_lim).pow 2))).sub
        (hed_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hη_eq ▸ hη_lim)))
    exact ⟨hη_eq ▸ hη_le_r,
      ge_of_tendsto' hv_lim fun n ↦ hv_le (φ n),
      ge_of_tendsto' he_lim fun n ↦ he_le (φ n)⟩

/-- **Lemma 3.14** (`\label{characterization of alpha sequences order}`), extinction parameter:
for $\alpha$-sequences with `StochDomAlpha p r' r`, `etaParam p r' ≤ etaParam p r`. -/
theorem etaParam_le_of_stochDomAlpha {p : PMF ℕ} {α : ℝ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsAlphaSeq p α r) (hr' : IsAlphaSeq p α r') (hdom : StochDomAlpha p r' r) :
    etaParam p r' ≤ etaParam p r :=
  (stochDomAlpha_approx hp0 hmean hr hr' hdom).1

/-- **Lemma 3.14**, vertex giant proportion: for $\alpha$-sequences with `StochDomAlpha p r' r`,
`giantVertexProp p r ≤ giantVertexProp p r'`. -/
theorem giantVertexProp_le_of_stochDomAlpha {p : PMF ℕ} {α : ℝ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsAlphaSeq p α r) (hr' : IsAlphaSeq p α r') (hdom : StochDomAlpha p r' r) :
    giantVertexProp p r ≤ giantVertexProp p r' :=
  (stochDomAlpha_approx hp0 hmean hr hr' hdom).2.1

/-- **Lemma 3.14**, edge giant proportion: for $\alpha$-sequences with `StochDomAlpha p r' r`,
`giantEdgeProp p r ≤ giantEdgeProp p r'`. -/
theorem giantEdgeProp_le_of_stochDomAlpha {p : PMF ℕ} {α : ℝ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsAlphaSeq p α r) (hr' : IsAlphaSeq p α r') (hdom : StochDomAlpha p r' r) :
    giantEdgeProp p r ≤ giantEdgeProp p r' :=
  (stochDomAlpha_approx hp0 hmean hr hr' hdom).2.2

/-! ### 2. Theorem 1.18, Strict Critical Threshold Gap, and Erratum 6(a) -/

/-- **Theorem 1.18** (`\label{theorem-comparison-rs}`): for any $\alpha$-sequences `r`, `r'`
satisfying `StochDomAlpha p r' r`, top removal minimizes and bottom removal maximizes both
`giantVertexProp` and `giantEdgeProp`, and `barAlphaCrit p ≤ underAlphaCrit p`. -/
theorem stochastic_comparison_alphaSeq {p : PMF ℕ} {α : ℝ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsAlphaSeq p α r) (hr' : IsAlphaSeq p α r') (hdom : StochDomAlpha p r' r) :
    (giantVertexProp p (topRemovalSeq p α) ≤ giantVertexProp p r ∧
      giantVertexProp p r ≤ giantVertexProp p r' ∧
      giantVertexProp p r' ≤ giantVertexProp p (bottomRemovalSeq p α)) ∧
    (giantEdgeProp p (topRemovalSeq p α) ≤ giantEdgeProp p r ∧
      giantEdgeProp p r ≤ giantEdgeProp p r' ∧
      giantEdgeProp p r' ≤ giantEdgeProp p (bottomRemovalSeq p α)) ∧
    barAlphaCrit p ≤ underAlphaCrit p := by
  have htop := isAlphaSeq_topRemovalSeq hp0 hr.alpha_mem
  have hbot := isAlphaSeq_bottomRemovalSeq hp0 hr.alpha_mem
  exact ⟨⟨giantVertexProp_le_of_stochDomAlpha hp0 hmean htop hr (le_topRemovalSeq_stochDom hp0 hr),
      giantVertexProp_le_of_stochDomAlpha hp0 hmean hr hr' hdom,
      giantVertexProp_le_of_stochDomAlpha hp0 hmean hr' hbot
        (bottomRemovalSeq_stochDom_le hp0 hr')⟩,
    ⟨giantEdgeProp_le_of_stochDomAlpha hp0 hmean htop hr (le_topRemovalSeq_stochDom hp0 hr),
      giantEdgeProp_le_of_stochDomAlpha hp0 hmean hr hr' hdom,
      giantEdgeProp_le_of_stochDomAlpha hp0 hmean hr' hbot
        (bottomRemovalSeq_stochDom_le hp0 hr')⟩,
    barAlphaCrit_le_underAlphaCrit hp0⟩

private lemma summable_pmf_mul_ite_of_removal {p : PMF ℕ} {s : ℕ → ℝ} (hp0 : p 0 = 0)
    (hs : IsRemovalSeq s) (K : ℕ) :
    Summable (fun j : ℕ ↦ if K ≤ j then (p j).toReal * s j else 0) :=
  Summable.of_nonneg_of_le
    (fun j ↦ by
      split_ifs with h
      · rcases eq_or_ne j 0 with rfl | hj0; · simp [hp0]
        · exact mul_nonneg ENNReal.toReal_nonneg (hs.nonneg (Nat.one_le_iff_ne_zero.mpr hj0))
      · exact le_rfl)
    (fun j ↦ by
      split_ifs with h
      · rcases eq_or_ne j 0 with rfl | hj0; · simp [hp0]
        · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
            (hs.le_one (Nat.one_le_iff_ne_zero.mpr hj0))
      · exact ENNReal.toReal_nonneg)
    (summable_pmf_toReal p)

private lemma summable_ite_ge_self {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) (K : ℕ) :
    Summable (fun i : ℕ ↦ if K ≤ i then f i else 0) :=
  Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hf0 i; exact le_rfl])
    (fun i ↦ by split_ifs <;> [exact le_rfl; exact hf0 i]) hf

private lemma tsum_ite_ge_eq_sub_self {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) (K : ℕ) :
    (∑' i : ℕ, if K ≤ i then f i else 0) = (∑' i : ℕ, f i) - ∑ i ∈ Finset.range K, f i := by
  have h1 := hf.sum_add_tsum_nat_add K
  have h2 := (summable_ite_ge_self hf0 hf K).sum_add_tsum_nat_add K
  have h0 : ∑ i ∈ Finset.range K, (if K ≤ i then f i else 0) = 0 := Finset.sum_eq_zero fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) (not_lt.mpr h)
  have ht : (∑' i : ℕ, if K ≤ i + K then f (i + K) else 0) = ∑' i : ℕ, f (i + K) :=
    tsum_congr fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left K i) h
  rw [h0, zero_add, ht] at h2; linarith

private lemma sum_Icc_two_even_aux (j : ℕ) :
    ∑ k ∈ Finset.Icc 2 j, 2 * (k - 1) = j * (j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases lt_trichotomy j 1 with hj0 | rfl | hj1
    · obtain rfl : j = 0 := by omega
      simp
    · simp [Finset.Icc_self]
    · rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      zify [show 1 ≤ j by omega]; ring

private lemma tsum_ennreal_Icc_mul_aux (c : ℕ → ℕ) (w : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, ((∑ k ∈ Finset.Icc 2 j, c k : ℕ) : ℝ≥0∞) * w j) =
      ∑' k : ℕ, if 2 ≤ k then (c k : ℝ≥0∞) * ∑' j : ℕ, if k ≤ j then w j else 0 else 0 := by
  have h1 (j : ℕ) : ((∑ k ∈ Finset.Icc 2 j, c k : ℕ) : ℝ≥0∞) * w j =
      ∑' k : ℕ, if 2 ≤ k ∧ k ≤ j then (c k : ℝ≥0∞) * w j else 0 := by
    rw [tsum_eq_sum (s := Finset.Icc 2 j) fun k hk ↦ by
      simp only [Finset.mem_Icc, not_and] at hk; by_cases hk2 : 2 ≤ k <;> simp [hk2, hk],
      Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; simp [hk]
  simp_rw [h1]; rw [tsum_comm]; refine tsum_congr fun k ↦ ?_; by_cases hk : 2 ≤ k
  · simp only [hk, ↓reduceIte, true_and, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun j ↦ by split_ifs <;> simp
  · simp [hk]

private lemma exists_pmf_mul_top_ne_bottom {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hnondeg : ∀ d : ℕ, (p d).toReal < 1) :
    ∃ j : ℕ, (p j).toReal * topRemovalSeq p α j ≠ (p j).toReal * bottomRemovalSeq p α j := by
  by_contra! hall
  set k := topAlphaQuantile p α; set l := bottomAlphaQuantile p α
  obtain ⟨hk1, hgt_k, _, hpk⟩ := topAlphaQuantile_spec hp0 hα
  obtain ⟨hl1, hlt_l, _, hpl⟩ := bottomAlphaQuantile_spec hp0 hα
  rcases lt_trichotomy l k with hlk | heq | hkl
  · have htop_l : topRemovalSeq p α l = 0 := topRemovalSeq_apply_lt hlk
    have hbot_l : (p l).toReal * bottomRemovalSeq p α l = α - probLt p l := by
      rw [bottomRemovalSeq_apply_eq, mul_div_cancel₀ _ hpl.ne']
    have hl_eq := hall l
    rw [htop_l, mul_zero, hbot_l] at hl_eq; linarith
  · have hsum1 : ∑' j : ℕ, (p j).toReal = 1 := tsum_pmf_toReal p
    have hex_ne : ∃ j : ℕ, j ≠ k ∧ 0 < (p j).toReal := by
      by_contra! hle
      have hts : (∑' j : ℕ, (p j).toReal) = (p k).toReal :=
        tsum_eq_single k fun j hj ↦ le_antisymm (hle j hj) ENNReal.toReal_nonneg
      linarith [hnondeg k]
    rcases hex_ne with ⟨j, hjk, hpj⟩
    have hj_eq := hall j
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hlt' : j < bottomAlphaQuantile p α := by omega
      rw [topRemovalSeq_apply_lt hlt, bottomRemovalSeq_apply_lt hlt', mul_zero, mul_one] at hj_eq
      linarith
    · have hgt' : bottomAlphaQuantile p α < j := by omega
      rw [topRemovalSeq_apply_gt hgt, bottomRemovalSeq_apply_gt hgt', mul_one, mul_zero] at hj_eq
      linarith
  · have htop_l : topRemovalSeq p α l = 1 := topRemovalSeq_apply_gt hkl
    have hbot_l : (p l).toReal * bottomRemovalSeq p α l = α - probLt p l := by
      rw [bottomRemovalSeq_apply_eq, mul_div_cancel₀ _ hpl.ne']
    have hl_eq := hall l; rw [htop_l, mul_one, hbot_l] at hl_eq
    have hle_l : probLe p l = α := by rw [probLe_eq_probLt_add]; linarith
    have hgt_l : 0 < probGt p l := by rw [probGt_def, hle_l]; linarith [hα.2]
    rw [probGt_eq_tsum] at hgt_l
    have hex_gt : ∃ j : ℕ, l < j ∧ 0 < (p j).toReal := by
      by_contra! hle
      have hz : (∑' j : ℕ, if l < j then (p j).toReal else 0) = 0 := by
        rw [tsum_congr fun j ↦ show (if l < j then (p j).toReal else 0) = 0 from by
          split_ifs with hlj; · exact le_antisymm (hle j hlj) ENNReal.toReal_nonneg
          · rfl]
        exact tsum_zero
      linarith
    rcases hex_gt with ⟨j, hlj, hpj⟩
    have hj_eq := hall j
    rw [topRemovalSeq_apply_gt (hkl.trans hlj), bottomRemovalSeq_apply_gt hlj, mul_one,
      mul_zero] at hj_eq
    linarith

/-- Repaired strict critical threshold gap (`Theorem 1.18`, `new.tex` line 441): when `1 < nu` and
no single degree carries probability `1` (`∀ d : ℕ, (p d).toReal < 1`),
$\bar{\alpha}_c < \underline{\alpha}_c$. -/
theorem barAlphaCrit_lt_underAlphaCrit {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p) (hnondeg : ∀ d : ℕ, (p d).toReal < 1) :
    barAlphaCrit p < underAlphaCrit p := by
  let α := barAlphaCrit p
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨barAlphaCrit_pos hp0 hmean hnu, barAlphaCrit_lt_one hp0 hmean⟩
  let rtop := topRemovalSeq p α; let rbot := bottomRemovalSeq p α
  have htop := isAlphaSeq_topRemovalSeq hp0 hα
  have hbot := isAlphaSeq_bottomRemovalSeq hp0 hα
  have hdom : StochDomAlpha p rbot rtop := bottomRemovalSeq_stochDom_le hp0 htop
  let F : (ℕ → ℝ) → ℕ → ℝ := fun s k ↦ ∑' j : ℕ, if k ≤ j then (p j).toReal * s j else 0
  have hF_le (k : ℕ) (hk : 1 ≤ k) : F rbot k ≤ F rtop k :=
    (stochDomAlpha_iff _ _ _).mp hdom k hk
  have hex_lt : ∃ k0 : ℕ, 2 ≤ k0 ∧ F rbot k0 < F rtop k0 := by
    by_contra! hall
    have hall_eq (k : ℕ) : F rbot k = F rtop k := by
      rcases lt_or_ge k 2 with hk2 | hk2
      · have hs_eq (s : ℕ → ℝ) (hs : IsAlphaSeq p α s) : F s k = α := by
          dsimp [F]; rw [tsum_ite_ge_eq_sub_self (fun j ↦ by
            rcases eq_or_ne j 0 with rfl | hj0; · simp [hp0]
            · exact mul_nonneg ENNReal.toReal_nonneg
                (hs.isRemovalSeq.nonneg (Nat.one_le_iff_ne_zero.mpr hj0)))
            (summable_expectedRemoval hp0 hs.isRemovalSeq), ← expectedRemoval_def,
            hs.expectedRemoval_eq]
          rcases k with _ | _ | _; · simp
          · simp [hp0]
          · omega
        rw [hs_eq rbot hbot, hs_eq rtop htop]
      · exact le_antisymm (hF_le k (by omega)) (hall k hk2)
    obtain ⟨j, hjne⟩ := exists_pmf_mul_top_ne_bottom hp0 hα hnondeg
    have hpt (s : ℕ → ℝ) (hs : IsRemovalSeq s) : (p j).toReal * s j = F s j - F s (j + 1) := by
      have hnn (i : ℕ) : 0 ≤ (p i).toReal * s i := by
        rcases eq_or_ne i 0 with rfl | hi0; · simp [hp0]
        · exact mul_nonneg ENNReal.toReal_nonneg (hs.nonneg (Nat.one_le_iff_ne_zero.mpr hi0))
      dsimp [F]; rw [tsum_ite_ge_eq_sub_self hnn (summable_expectedRemoval hp0 hs) j,
        tsum_ite_ge_eq_sub_self hnn (summable_expectedRemoval hp0 hs) (j + 1),
        Finset.sum_range_succ]
      ring
    apply hjne
    rw [hpt rtop htop.isRemovalSeq, hpt rbot hbot.isRemovalSeq, hall_eq j, hall_eq (j + 1)]
  obtain ⟨k0, hk0, hF_lt⟩ := hex_lt
  let tail : (ℕ → ℝ) → ℕ → ℝ≥0∞ := fun s k ↦
    ∑' j : ℕ, if k ≤ j then ENNReal.ofReal (1 - s j) * p j else 0
  have htail_eq (s : ℕ → ℝ) (hs : IsRemovalSeq s) (k : ℕ) (hk : 1 ≤ k) :
      tail s k = ENNReal.ofReal ((∑' j : ℕ, if k ≤ j then (p j).toReal else 0) - F s k) := by
    have hdiff : (∑' j : ℕ, if k ≤ j then (p j).toReal * (1 - s j) else 0) =
        (∑' j : ℕ, if k ≤ j then (p j).toReal else 0) - F s k := by
      have hsub := (summable_ite_ge_self (fun _ ↦ ENNReal.toReal_nonneg)
        (summable_pmf_toReal p) k).tsum_sub (summable_pmf_mul_ite_of_removal hp0 hs k)
      exact (tsum_congr fun j ↦ by split_ifs <;> ring).trans hsub
    have hs1 : Summable (fun j : ℕ ↦ if k ≤ j then (p j).toReal * (1 - s j) else 0) :=
      Summable.of_nonneg_of_le (fun j ↦ by
        split_ifs with hj
        · exact mul_nonneg ENNReal.toReal_nonneg (hs.one_sub_nonneg (hk.trans hj))
        · exact le_rfl)
        (fun j ↦ by
          split_ifs with hj
          · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hs.one_sub_le_one (hk.trans hj))
          · exact ENNReal.toReal_nonneg) (summable_pmf_toReal p)
    rw [← hdiff, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by
      split_ifs with hj
      · exact mul_nonneg ENNReal.toReal_nonneg (hs.one_sub_nonneg (hk.trans hj))
      · exact le_rfl) hs1]
    exact tsum_congr fun j ↦ by
      split_ifs with hj
      · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top j),
          mul_comm]
      · exact ENNReal.ofReal_zero.symm
  have hid (s : ℕ → ℝ) :
      (∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - s j)) * p j) =
        ∑' k : ℕ, if 2 ≤ k then ((2 * (k - 1) : ℕ) : ℝ≥0∞) * tail s k else 0 := by
    rw [← tsum_ennreal_Icc_mul_aux (fun k ↦ 2 * (k - 1)) (fun j ↦ ENNReal.ofReal (1 - s j) * p j)]
    refine tsum_congr fun j ↦ ?_; rw [sum_Icc_two_even_aux, ← mul_assoc]
    rcases j with _ | _ | j <;> [simp; simp; skip]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul,
      show j + 2 - 1 = j + 1 by omega]; push_cast; ring_nf
  let g : (ℕ → ℝ) → ℕ → ℝ≥0∞ := fun s k ↦
    if 2 ≤ k then ((2 * (k - 1) : ℕ) : ℝ≥0∞) * tail s k else 0
  have hg_le (k : ℕ) : g rtop k ≤ g rbot k := by
    dsimp [g]; split_ifs with hk
    · rw [htail_eq rtop htop.isRemovalSeq k (by omega),
        htail_eq rbot hbot.isRemovalSeq k (by omega)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith [hF_le k (by omega)]))
        zero_le
    · exact le_rfl
  have hP_ge (s : ℕ → ℝ) (hs : IsRemovalSeq s) (k : ℕ) (hk : 1 ≤ k) :
      F s k ≤ ∑' j : ℕ, if k ≤ j then (p j).toReal else 0 :=
    (summable_pmf_mul_ite_of_removal hp0 hs k).tsum_le_tsum (fun j ↦ by
      split_ifs with hkj
      · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hs.le_one (hk.trans hkj))
      · exact le_rfl)
      (summable_ite_ge_self (fun _ ↦ ENNReal.toReal_nonneg) (summable_pmf_toReal p) k)
  have hg_k0 : g rtop k0 < g rbot k0 := by
    dsimp [g]; simp only [hk0, ↓reduceIte]
    rw [htail_eq rtop htop.isRemovalSeq k0 (by omega),
      htail_eq rbot hbot.isRemovalSeq k0 (by omega)]
    have hc_pos : (0 : ℝ≥0∞) < ((2 * (k0 - 1) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 0 < 2 * (k0 - 1) by omega)
    have hc_ne_top : ((2 * (k0 - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_comm ((2 * (k0 - 1) : ℕ) : ℝ≥0∞), mul_comm ((2 * (k0 - 1) : ℕ) : ℝ≥0∞)]
    exact ENNReal.mul_lt_mul_left hc_pos.ne' hc_ne_top
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (sub_nonneg.mpr (hP_ge rtop htop.isRemovalSeq k0 (by omega)))).mpr (by linarith))
  have hnu_top1 : nuENNReal p rtop = 1 := nuENNReal_topRemovalSeq_barAlphaCrit hp0 hmean hnu
  have hm := pmfMean_pos hp0 hmean
  have hden_eq : (∑' j : ℕ, (j : ℝ≥0∞) * p j) = ENNReal.ofReal (pmfMean p) :=
    tsum_ennreal_mul_pmf_eq_ofReal_pmfMean hmean
  have hsum_top_eq : (∑' k : ℕ, g rtop k) = ENNReal.ofReal (pmfMean p) := by
    have hdiv := hnu_top1
    rw [nuENNReal_def, hid, hden_eq,
      ENNReal.div_eq_one_iff (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top] at hdiv
    exact hdiv
  let s0 : Finset ℕ := {k0}
  have hcompl_ne_top : (∑' k : ↑(s0 : Set ℕ)ᶜ, g rtop k) ≠ ⊤ := by
    have hsplit := sum_add_tsum_compl s0 (g rtop)
    have hlt : (∑' k : ↑(s0 : Set ℕ)ᶜ, g rtop k) ≤ ENNReal.ofReal (pmfMean p) := by
      rw [← hsum_top_eq, ← hsplit]; exact le_add_self
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt
  have hcompl_le : (∑' k : ↑(s0 : Set ℕ)ᶜ, g rtop k) ≤
      ∑' k : ↑(s0 : Set ℕ)ᶜ, g rbot k :=
    tsum_le_tsum fun ⟨k, _⟩ ↦ hg_le k
  have hsum_lt : (∑' k : ℕ, g rtop k) < ∑' k : ℕ, g rbot k := by
    rw [← sum_add_tsum_compl s0 (g rtop), ← sum_add_tsum_compl s0 (g rbot),
      Finset.sum_singleton, Finset.sum_singleton]
    exact ENNReal.add_lt_add_of_lt_of_le hcompl_ne_top hg_k0 hcompl_le
  have hnu_lt : (1 : ℝ≥0∞) < nuENNReal p rbot := by
    rw [← hnu_top1, nuENNReal_def, nuENNReal_def, hid, hid, hden_eq]
    exact ENNReal.div_lt_of_lt_mul (by
      rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top]
      exact hsum_lt)
  exact (alpha_lt_underAlphaCrit_iff hp0 hmean hα).mpr hnu_lt

/-- **Erratum 6(a)** (`PMF.pure 3` witness for Theorem 1.18): `barAlphaCrit < underAlphaCrit`
requires non-degeneracy (`∀ d : ℕ, (p d).toReal < 1`), since on `p = PMF.pure 3` we have
`1 < nuOrigENNReal p` and `barAlphaCrit p = 1 / 2 = underAlphaCrit p`. -/
theorem erratum_barAlphaCrit_eq_underAlphaCrit_pure3 :
    let p : PMF ℕ := PMF.pure 3
    p 0 = 0 ∧ Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) ∧
      (1 : ℝ≥0∞) < nuOrigENNReal p ∧
      barAlphaCrit p = 1 / 2 ∧ underAlphaCrit p = 1 / 2 ∧
      barAlphaCrit p = underAlphaCrit p := by
  obtain ⟨hp0, hmean, hnu, hbar, hunder, _⟩ := erratum_crit_sInf_pure3
  exact ⟨hp0, hmean, hnu, hbar, hunder, hbar.trans hunder.symm⟩

/-! ### 3. Lemma 3.15 and Corollary 1.19 (General Stochastic Dominance Comparison) -/

private noncomputable def upperTailExcess (p : PMF ℕ) (r r' : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑' i : ℕ, if K ≤ i then (p i).toReal * (r' i - r i) else 0

private noncomputable def prefixMinExcess (p : PMF ℕ) (r r' : ℕ → ℝ) (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | K + 1 => min (prefixMinExcess p r r' ε K) (upperTailExcess p r r' (K + 1))

/-- **Lemma 3.15** (`\label{Comparison in two arbitrary sequences of [0,1]}`): if `r` is an
`α`-sequence, `r'` is an `(α + ε)`-sequence with `0 < ε`, and `StochDomAlpha p r r'`, then there
exists an `ε`-sequence `δ` with `r + δ` an `(α + ε)`-sequence and `StochDomAlpha p (r + δ) r'`. -/
theorem exists_delta_stochDomAlpha {p : PMF ℕ} {α ε : ℝ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hr : IsAlphaSeq p α r) (hr' : IsAlphaSeq p (α + ε) r') (hε : 0 < ε)
    (hdom : StochDomAlpha p r r') :
    ∃ δ : ℕ → ℝ, IsAlphaSeq p ε δ ∧ IsRemovalSeq (fun i ↦ r i + δ i) ∧
      IsAlphaSeq p (α + ε) (fun i ↦ r i + δ i) ∧ StochDomAlpha p (fun i ↦ r i + δ i) r' := by
  have hs_diff : Summable (fun i : ℕ ↦ (p i).toReal * (r' i - r i)) :=
    ((summable_expectedRemoval hp0 hr'.isRemovalSeq).sub
      (summable_expectedRemoval hp0 hr.isRemovalSeq)).congr fun i ↦ by ring
  have htsum_diff : (∑' i : ℕ, (p i).toReal * (r' i - r i)) = ε := by
    have hsub := (summable_expectedRemoval hp0 hr'.isRemovalSeq).tsum_sub
      (summable_expectedRemoval hp0 hr.isRemovalSeq)
    rw [← expectedRemoval_def, ← expectedRemoval_def, hr'.expectedRemoval_eq,
      hr.expectedRemoval_eq] at hsub
    have h1 : (∑' i : ℕ, (p i).toReal * (r' i - r i)) =
        ∑' i : ℕ, ((p i).toReal * r' i - (p i).toReal * r i) :=
      tsum_congr fun i ↦ mul_sub _ _ _
    linarith
  have hU_sub (K : ℕ) : upperTailExcess p r r' K =
      ε - ∑ i ∈ Finset.range K, (p i).toReal * (r' i - r i) := by
    dsimp [upperTailExcess]
    have hsK : Summable (fun i : ℕ ↦ if K ≤ i then (p i).toReal * (r' i - r i) else 0) :=
      ((summable_pmf_mul_ite_of_removal hp0 hr'.isRemovalSeq K).sub
        (summable_pmf_mul_ite_of_removal hp0 hr.isRemovalSeq K)).congr fun i ↦ by split_ifs <;> ring
    have h1 := hs_diff.sum_add_tsum_nat_add K
    have h2 := hsK.sum_add_tsum_nat_add K
    have h0 : ∑ i ∈ Finset.range K, (if K ≤ i then (p i).toReal * (r' i - r i) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Finset.mem_range.mp hi) (not_lt.mpr h)
    have ht : (∑' i : ℕ, if K ≤ i + K then (p (i + K)).toReal * (r' (i + K) - r (i + K)) else 0) =
        ∑' i : ℕ, (p (i + K)).toReal * (r' (i + K) - r (i + K)) :=
      tsum_congr fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left K i) h
    rw [h0, zero_add, ht] at h2; linarith
  have hU_eq (K : ℕ) : upperTailExcess p r r' K =
      (∑' i : ℕ, if K ≤ i then (p i).toReal * r' i else 0) -
        ∑' i : ℕ, if K ≤ i then (p i).toReal * r i else 0 := by
    have hs1 := summable_pmf_mul_ite_of_removal hp0 hr'.isRemovalSeq K
    have hs2 := summable_pmf_mul_ite_of_removal hp0 hr.isRemovalSeq K
    rw [← hs1.tsum_sub hs2]
    exact tsum_congr fun i ↦ by split_ifs <;> ring
  have hU_step (K : ℕ) :
      upperTailExcess p r r' K - upperTailExcess p r r' (K + 1) =
        (p K).toReal * (r' K - r K) := by
    rw [hU_sub K, hU_sub (K + 1), Finset.sum_range_succ]; ring
  have hU1 : upperTailExcess p r r' 1 = ε := by
    rw [hU_sub 1, Finset.range_one, Finset.sum_singleton, hp0, ENNReal.toReal_zero, zero_mul,
      sub_zero]
  have hU_nn (K : ℕ) : 0 ≤ upperTailExcess p r r' K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [hU_sub 0, Finset.range_zero, Finset.sum_empty, sub_zero]; exact hε.le
    · rw [hU_eq K]; linarith [(stochDomAlpha_iff _ _ _).mp hdom K hK]
  let M : ℕ → ℝ := prefixMinExcess p r r' ε
  have hM_anti : ∀ K : ℕ, M (K + 1) ≤ M K := fun _ ↦ min_le_left _ _
  have hM_le_U (K : ℕ) : M K ≤ upperTailExcess p r r' K := by
    cases K with
    | zero => rw [show M 0 = ε from rfl, hU_sub 0, Finset.range_zero, Finset.sum_empty, sub_zero]
    | succ K => exact min_le_right _ _
  have hM_nn (K : ℕ) : 0 ≤ M K := by
    induction K with
    | zero => exact hε.le
    | succ K ih => exact le_min ih (hU_nn (K + 1))
  have hM1 : M 1 = ε := by
    change min ε (upperTailExcess p r r' 1) = ε; rw [hU1, min_self]
  let d : ℕ → ℝ := fun K ↦ M K - M (K + 1)
  have hd_nn (K : ℕ) : 0 ≤ d K := sub_nonneg.mpr (hM_anti K)
  have hd_le (K : ℕ) (hK : 1 ≤ K) : d K ≤ (p K).toReal * (1 - r K) := by
    dsimp [d, M, prefixMinExcess]
    rcases le_or_gt (prefixMinExcess p r r' ε K) (upperTailExcess p r r' (K + 1)) with hle | hlt
    · rw [min_eq_left hle, sub_self]
      exact mul_nonneg ENNReal.toReal_nonneg (hr.isRemovalSeq.one_sub_nonneg hK)
    · rw [min_eq_right hlt.le]
      have h1 : prefixMinExcess p r r' ε K - upperTailExcess p r r' (K + 1) ≤
          upperTailExcess p r r' K - upperTailExcess p r r' (K + 1) :=
        sub_le_sub_right (hM_le_U K) _
      rw [hU_step K] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hr'.isRemovalSeq.le_one hK) _)
        ENNReal.toReal_nonneg)
  let δ : ℕ → ℝ := fun K ↦ if K = 0 then 0 else d K / (p K).toReal
  have hpmf_mul_δ (K : ℕ) : (p K).toReal * δ K = d K := by
    rcases eq_or_ne K 0 with rfl | hK0
    · simp [δ, d, hp0, show M 0 = ε from rfl, hM1]
    · have hK1 := Nat.one_le_iff_ne_zero.mpr hK0
      simp only [δ, hK0, ↓reduceIte]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p K).toReal) with hpz | hpos
      · rw [← hpz, zero_mul]
        exact (le_antisymm (by simpa [← hpz] using hd_le K hK1) (hd_nn K)).symm
      · exact mul_div_cancel₀ _ hpos.ne'
  have hsum_rem_rδ : IsRemovalSeq (fun i ↦ r i + δ i) := by
    rw [isRemovalSeq_iff]; intro i hi
    have hi0 : i ≠ 0 := by omega
    have hδ0 : 0 ≤ δ i := by
      simp only [δ, hi0, ↓reduceIte]; exact div_nonneg (hd_nn i) ENNReal.toReal_nonneg
    have hδ_le : δ i ≤ 1 - r i := by
      simp only [δ, hi0, ↓reduceIte]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal) with hpz | hpos
      · rw [← hpz, div_zero]; exact hr.isRemovalSeq.one_sub_nonneg hi
      · exact (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hd_le i hi)
    exact ⟨add_nonneg (hr.isRemovalSeq.nonneg hi) hδ0, by linarith⟩
  have hδ_rem : IsRemovalSeq δ := by
    rw [isRemovalSeq_iff]; intro i hi
    have hi0 : i ≠ 0 := by omega
    have hδ0 : 0 ≤ δ i := by
      simp only [δ, hi0, ↓reduceIte]; exact div_nonneg (hd_nn i) ENNReal.toReal_nonneg
    have hsum := hsum_rem_rδ.le_one hi
    exact ⟨hδ0, by linarith [hr.isRemovalSeq.nonneg hi]⟩
  have hU_lim : Tendsto (upperTailExcess p r r') atTop (𝓝 0) := by
    have heq : upperTailExcess p r r' =
        fun K ↦ ε - ∑ i ∈ Finset.range K, (p i).toReal * (r' i - r i) := funext hU_sub
    rw [heq]
    simpa [htsum_diff, sub_self] using
      (tendsto_const_nhds (x := ε)).sub hs_diff.hasSum.tendsto_sum_nat
  have hM_lim : Tendsto M atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_lim hM_nn hM_le_U
  have hex_δ : expectedRemoval p δ = ε := by
    have hpart (N : ℕ) : ∑ K ∈ Finset.range N, (p K).toReal * δ K = ε - M N := by
      simp_rw [hpmf_mul_δ]; dsimp [d]; rw [Finset.sum_range_sub' M N]; rfl
    have hlim1 := (summable_expectedRemoval hp0 hδ_rem).hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N ↦ ∑ K ∈ Finset.range N, (p K).toReal * δ K) atTop (𝓝 ε) := by
      simp_rw [hpart]; simpa using (tendsto_const_nhds (x := ε)).sub hM_lim
    rw [expectedRemoval_def]; exact tendsto_nhds_unique hlim1 hlim2
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε, by linarith [hr.alpha_pos, hr'.alpha_lt_one]⟩
  have hδ_alpha : IsAlphaSeq p ε δ := isAlphaSeq_iff.mpr ⟨hε_mem, hδ_rem, hex_δ⟩
  have hrδ_alpha : IsAlphaSeq p (α + ε) (fun i ↦ r i + δ i) := by
    refine isAlphaSeq_iff.mpr ⟨hr'.alpha_mem, hsum_rem_rδ, ?_⟩
    rw [expectedRemoval_def, tsum_congr fun i ↦ mul_add (p i).toReal (r i) (δ i),
      (summable_expectedRemoval hp0 hr.isRemovalSeq).tsum_add
        (summable_expectedRemoval hp0 hδ_rem),
      ← expectedRemoval_def, ← expectedRemoval_def, hr.expectedRemoval_eq, hex_δ]
  refine ⟨δ, hδ_alpha, hsum_rem_rδ, hrδ_alpha, (stochDomAlpha_iff _ _ _).mpr fun K _ ↦ ?_⟩
  have hts_sum : (∑' i : ℕ, if K ≤ i then (p i).toReal * (r i + δ i) else 0) =
      (∑' i : ℕ, if K ≤ i then (p i).toReal * r i else 0) +
        ∑' i : ℕ, if K ≤ i then (p i).toReal * δ i else 0 := by
    rw [← (summable_pmf_mul_ite_of_removal hp0 hr.isRemovalSeq K).tsum_add
      (summable_pmf_mul_ite_of_removal hp0 hδ_rem K)]
    exact tsum_congr fun i ↦ by split_ifs <;> ring
  have hts_δ : (∑' i : ℕ, if K ≤ i then (p i).toReal * δ i else 0) = M K := by
    rw [tsum_ite_ge_eq_sub_self (fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi0; · simp [hp0]
      · exact mul_nonneg ENNReal.toReal_nonneg (hδ_rem.nonneg (Nat.one_le_iff_ne_zero.mpr hi0)))
      (summable_expectedRemoval hp0 hδ_rem) K, ← expectedRemoval_def, hex_δ]
    simp_rw [hpmf_mul_δ]; dsimp [d]; rw [Finset.sum_range_sub' M K]; change ε - (ε - M K) = _; ring
  rw [hts_sum, hts_δ]; linarith [hM_le_U K, hU_eq K]

private lemma giantProp_congr_pmf_mul {p : PMF ℕ} {r₁ r₂ : ℕ → ℝ} (hp0 : p 0 = 0)
    (_hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (_hr₁ : IsRemovalSeq r₁) (_hr₂ : IsRemovalSeq r₂)
    (heq : ∀ j : ℕ, 1 ≤ j → (p j).toReal * r₁ j = (p j).toReal * r₂ j) :
    giantVertexProp p r₁ = giantVertexProp p r₂ ∧ giantEdgeProp p r₁ = giantEdgeProp p r₂ := by
  have heq_all (j : ℕ) : (p j).toReal * r₁ j = (p j).toReal * r₂ j := by
    rcases eq_or_ne j 0 with rfl | hj0; · simp [hp0]
    · exact heq j (Nat.one_le_iff_ne_zero.mpr hj0)
  have hsurv (j : ℕ) : (1 - r₁ j) * (p j).toReal = (1 - r₂ j) * (p j).toReal := by
    linarith [heq_all j]
  have hex : expectedRemoval p r₁ = expectedRemoval p r₂ := by
    rw [expectedRemoval_def, expectedRemoval_def]; exact tsum_congr heq_all
  have hed : expectedDegRemoval p r₁ = expectedDegRemoval p r₂ := by
    rw [expectedDegRemoval_def, expectedDegRemoval_def]
    exact tsum_congr fun j ↦ by rw [mul_assoc, heq_all j, ← mul_assoc]
  have hbr : branchingPGF p r₁ = branchingPGF p r₂ := by
    ext s; rw [branchingPGF_def, branchingPGF_def, hed]
    congr 2; refine tsum_congr fun j ↦ ?_
    have hsj := hsurv (j + 1)
    calc ((j + 1 : ℕ) : ℝ) * (1 - r₁ (j + 1)) * (p (j + 1)).toReal * s ^ j
        = ((j + 1 : ℕ) : ℝ) * ((1 - r₁ (j + 1)) * (p (j + 1)).toReal) * s ^ j := by ring
      _ = ((j + 1 : ℕ) : ℝ) * ((1 - r₂ (j + 1)) * (p (j + 1)).toReal) * s ^ j := by rw [hsj]
      _ = ((j + 1 : ℕ) : ℝ) * (1 - r₂ (j + 1)) * (p (j + 1)).toReal * s ^ j := by ring
  have hη : etaParam p r₁ = etaParam p r₂ := by rw [etaParam_def, etaParam_def, hbr]
  refine ⟨?_, ?_⟩
  · rw [giantVertexProp_def, giantVertexProp_def, hex, hη]
    congr 1; exact tsum_congr fun i ↦ by rw [hsurv i]
  · rw [giantEdgeProp_def, giantEdgeProp_def, hed, hη]

private lemma giantProp_le_of_stochDomAlpha_general_aux {p : PMF ℕ} {r r' : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) (hr' : IsRemovalSeq r') (hdom : StochDomAlpha p r r') :
    giantVertexProp p r' ≤ giantVertexProp p r ∧ giantEdgeProp p r' ≤ giantEdgeProp p r := by
  let α := expectedRemoval p r; let α' := expectedRemoval p r'
  have hα0 : 0 ≤ α := expectedRemoval_nonneg hp0 hr
  have hα'1 : α' ≤ 1 := expectedRemoval_le_one hp0 hr'
  have hα_le : α ≤ α' := by
    have h1 := (stochDomAlpha_iff _ _ _).mp hdom 1 le_rfl
    have heq (s : ℕ → ℝ) (hs : IsRemovalSeq s) :
        (∑' i : ℕ, if 1 ≤ i then (p i).toReal * s i else 0) = expectedRemoval p s := by
      rw [tsum_ite_ge_eq_sub_self (fun i ↦ by
        rcases eq_or_ne i 0 with rfl | hi0; · simp [hp0]
        · exact mul_nonneg ENNReal.toReal_nonneg (hs.nonneg (Nat.one_le_iff_ne_zero.mpr hi0)))
        (summable_expectedRemoval hp0 hs) 1, Finset.range_one, Finset.sum_singleton, hp0,
        ENNReal.toReal_zero, zero_mul, sub_zero, ← expectedRemoval_def]
    rwa [heq r hr, heq r' hr'] at h1
  rcases eq_or_lt_of_le hα0 with h0 | hpos
  · have hz (j : ℕ) (_ : 1 ≤ j) : (p j).toReal * r j = (p j).toReal * 0 := by
      have hnn (i : ℕ) : 0 ≤ (p i).toReal * r i := by
        rcases eq_or_ne i 0 with rfl | hi0; · simp [hp0]
        · exact mul_nonneg ENNReal.toReal_nonneg (hr.nonneg (Nat.one_le_iff_ne_zero.mpr hi0))
      have hle := (summable_expectedRemoval hp0 hr).le_tsum j fun i _ ↦ hnn i
      rw [← expectedRemoval_def] at hle; rw [mul_zero]; linarith [hnn j, h0]
    obtain ⟨hv_eq, he_eq⟩ := giantProp_congr_pmf_mul hp0 hmean hr isRemovalSeq_zero hz
    exact ⟨hv_eq ▸ giantVertexProp_anti hp0 hmean isRemovalSeq_zero hr' fun j hj ↦ hr'.nonneg hj,
      he_eq ▸ giantEdgeProp_anti hp0 hmean isRemovalSeq_zero hr' fun j hj ↦ hr'.nonneg hj⟩
  · rcases eq_or_lt_of_le hα'1 with h1 | hlt1
    · have hone (j : ℕ) (_ : 1 ≤ j) : (p j).toReal * r' j = (p j).toReal * 1 := by
        have hnn (i : ℕ) : 0 ≤ (1 - r' i) * (p i).toReal := by
          rcases eq_or_ne i 0 with rfl | hi0; · simp [hp0]
          · exact mul_nonneg (hr'.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hi0))
              ENNReal.toReal_nonneg
        have hts : (∑' i : ℕ, (1 - r' i) * (p i).toReal) = 0 := by
          rw [tsum_one_sub_mul_pmf hp0 hr', ← h1, sub_self]
        have hle := (summable_one_sub_mul_pmf hp0 hr').le_tsum j fun i _ ↦ hnn i
        rw [hts] at hle; linarith [le_antisymm hle (hnn j)]
      obtain ⟨hv_eq, he_eq⟩ := giantProp_congr_pmf_mul hp0 hmean hr' isRemovalSeq_one hone
      exact ⟨hv_eq ▸ giantVertexProp_anti hp0 hmean hr isRemovalSeq_one fun j hj ↦ hr.le_one hj,
        he_eq ▸ giantEdgeProp_anti hp0 hmean hr isRemovalSeq_one fun j hj ↦ hr.le_one hj⟩
    · have hr_alpha : IsAlphaSeq p α r := isAlphaSeq_iff.mpr ⟨⟨hpos, hα_le.trans_lt hlt1⟩, hr, rfl⟩
      rcases eq_or_lt_of_le hα_le with heq | hlt
      · have hr'_alpha : IsAlphaSeq p α r' :=
          isAlphaSeq_iff.mpr ⟨⟨hpos, heq.trans_lt hlt1⟩, hr', heq.symm⟩
        exact ⟨giantVertexProp_le_of_stochDomAlpha hp0 hmean hr'_alpha hr_alpha hdom,
          giantEdgeProp_le_of_stochDomAlpha hp0 hmean hr'_alpha hr_alpha hdom⟩
      · let ε := α' - α
        have hε : 0 < ε := sub_pos.mpr hlt
        have hr'_alpha : IsAlphaSeq p (α + ε) r' :=
          isAlphaSeq_iff.mpr ⟨⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩,
            hr', by dsimp [α, α', ε]; ring⟩
        obtain ⟨δ, hδ_alpha, hrδ_rem, hrδ_alpha, hδ_dom⟩ :=
          exists_delta_stochDomAlpha hp0 hr_alpha hr'_alpha hε hdom
        have hr_le (j : ℕ) (hj : 1 ≤ j) : r j ≤ r j + δ j :=
          le_add_of_nonneg_right (hδ_alpha.isRemovalSeq.nonneg hj)
        exact ⟨(giantVertexProp_le_of_stochDomAlpha hp0 hmean hr'_alpha hrδ_alpha hδ_dom).trans
            (giantVertexProp_anti hp0 hmean hr hrδ_rem hr_le),
          (giantEdgeProp_le_of_stochDomAlpha hp0 hmean hr'_alpha hrδ_alpha hδ_dom).trans
            (giantEdgeProp_anti hp0 hmean hr hrδ_rem hr_le)⟩

/-- **Corollary 1.19** (`\label{general comparison}`), vertex giant proportion: for arbitrary
removal sequences `r, r' : ℕ → ℝ` with `StochDomAlpha p r r'`,
`giantVertexProp p r' ≤ giantVertexProp p r`. -/
theorem giantVertexProp_le_of_stochDomAlpha_general {p : PMF ℕ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) (hr' : IsRemovalSeq r') (hdom : StochDomAlpha p r r') :
    giantVertexProp p r' ≤ giantVertexProp p r :=
  (giantProp_le_of_stochDomAlpha_general_aux hp0 hmean hr hr' hdom).1

/-- **Corollary 1.19** (`\label{general comparison}`), edge giant proportion: for arbitrary
removal sequences `r, r' : ℕ → ℝ` with `StochDomAlpha p r r'`,
`giantEdgeProp p r' ≤ giantEdgeProp p r`. -/
theorem giantEdgeProp_le_of_stochDomAlpha_general {p : PMF ℕ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) (hr' : IsRemovalSeq r') (hdom : StochDomAlpha p r r') :
    giantEdgeProp p r' ≤ giantEdgeProp p r :=
  (giantProp_le_of_stochDomAlpha_general_aux hp0 hmean hr hr' hdom).2

end Papers.arxiv_2303_16596

end
