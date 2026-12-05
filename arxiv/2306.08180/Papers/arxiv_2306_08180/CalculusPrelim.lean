module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Preliminary Higher-Derivative Calculus Rules

This module establishes the foundational one-dimensional higher-derivative calculus rules of
`arXiv:2306.08180v1`: literal $k$-times differentiability on $\mathbb{R}$ and on `UniqueDiffOn`
subsets (`IsTimesDifferentiable`, `IsTimesDifferentiableOn`), the general Leibniz rule
(`iteratedDeriv_mul_of_isTimesDifferentiable` and its set-restricted counterpart), and Faà di
Bruno's formula over finite set partitions (`iteratedDeriv_comp_eq_sum_finpartition` and its
set-restricted counterpart).

## Main declarations

* `Papers.arxiv_2306_08180.IsTimesDifferentiable`,
  `Papers.arxiv_2306_08180.iteratedDeriv_mul_of_isTimesDifferentiable`,
  `Papers.arxiv_2306_08180.IsTimesDifferentiableOn`,
  `Papers.arxiv_2306_08180.iteratedDerivWithin_mul_of_isTimesDifferentiableOn`.
* `Papers.arxiv_2306_08180.sum_card_parts_finpartition`,
  `Papers.arxiv_2306_08180.iteratedDeriv_comp_eq_sum_finpartition`,
  `Papers.arxiv_2306_08180.iteratedDerivWithin_comp_eq_sum_finpartition`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`):
  - `\label{general_leibniz}` (Theorem 2.2): `IsTimesDifferentiable`,
    `iteratedDeriv_mul_of_isTimesDifferentiable`, `IsTimesDifferentiableOn`,
    `iteratedDerivWithin_mul_of_isTimesDifferentiableOn`.
  - `\label{di_bruno_thm}` (Theorem 2.3): `sum_card_parts_finpartition`,
    `iteratedDeriv_comp_eq_sum_finpartition`,
    `iteratedDerivWithin_comp_eq_sum_finpartition`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Set

/-! ### Literal $k$-times differentiability and the general Leibniz rule -/

/-- A function `f : ℝ → ℝ` is literally $k$-times differentiable on `ℝ` if every iterated
derivative `iteratedDeriv i f` of order `i < k` is differentiable on all of `ℝ` (so all iterated
derivatives up to order `k` exist everywhere on `ℝ`, without requiring continuity of the $k$-th
derivative). -/
def IsTimesDifferentiable (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ i < k, Differentiable ℝ (iteratedDeriv i f)

theorem isTimesDifferentiable_def (k : ℕ) (f : ℝ → ℝ) :
    IsTimesDifferentiable k f ↔ ∀ i < k, Differentiable ℝ (iteratedDeriv i f) := by rfl

theorem isTimesDifferentiable_iff {k : ℕ} {f : ℝ → ℝ} :
    IsTimesDifferentiable k f ↔ ∀ i < k, Differentiable ℝ (iteratedDeriv i f) := by rfl

@[simp, grind .]
theorem isTimesDifferentiable_zero (f : ℝ → ℝ) : IsTimesDifferentiable 0 f :=
  fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- A function is $(k + 1)$-times differentiable on `ℝ` if and only if it is $k$-times
differentiable and its $k$-th iterated derivative is differentiable on `ℝ`. -/
theorem isTimesDifferentiable_succ_iff {k : ℕ} {f : ℝ → ℝ} :
    IsTimesDifferentiable (k + 1) f ↔
      IsTimesDifferentiable k f ∧ Differentiable ℝ (iteratedDeriv k f) := by
  simp only [IsTimesDifferentiable]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩, ?_⟩
  rintro ⟨hk, hlast⟩ i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · exact hk i hlt
  · exact hlast

/-- Monotonicity of `IsTimesDifferentiable` in the differentiation order. -/
theorem IsTimesDifferentiable.mono {f : ℝ → ℝ} {j k : ℕ}
    (hf : IsTimesDifferentiable k f) (hjk : j ≤ k) : IsTimesDifferentiable j f :=
  fun i hi ↦ hf i (lt_of_lt_of_le hi hjk)

/-- If `f` is $k$-times differentiable, then `iteratedDeriv i f` is differentiable on `ℝ` for every
`i < k`. -/
theorem IsTimesDifferentiable.differentiable_iteratedDeriv {f : ℝ → ℝ} {k i : ℕ}
    (hf : IsTimesDifferentiable k f) (hi : i < k) :
    Differentiable ℝ (iteratedDeriv i f) :=
  hf i hi

/-- If `f` is $(k + 1)$-times differentiable on `ℝ`, then `deriv f` is $k$-times differentiable on
`ℝ`. -/
theorem IsTimesDifferentiable.deriv {f : ℝ → ℝ} {k : ℕ}
    (hf : IsTimesDifferentiable (k + 1) f) : IsTimesDifferentiable k (deriv f) := by
  intro i hi
  rw [← iteratedDeriv_succ']
  exact hf (i + 1) (Nat.add_lt_add_right hi 1)

/-- Every $C^k$ function `f : ℝ → ℝ` is $k$-times differentiable on `ℝ`. -/
theorem IsTimesDifferentiable.of_contDiff {f : ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ k f) :
    IsTimesDifferentiable k f :=
  fun i hi ↦ hf.differentiable_iteratedDeriv i (Nat.cast_lt.mpr hi)

/-- General Leibniz rule for $k$-times differentiable functions `f, g : ℝ → ℝ`: the $k$-th
iterated derivative of `y ↦ f y * g y` at `x` equals
`∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv (k - i) f x * iteratedDeriv i g x`. -/
theorem iteratedDeriv_mul_of_isTimesDifferentiable {f g : ℝ → ℝ} {k : ℕ}
    (hf : IsTimesDifferentiable k f) (hg : IsTimesDifferentiable k g) (x : ℝ) :
    iteratedDeriv k (fun y ↦ f y * g y) x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv (k - i) f x * iteratedDeriv i g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hf' : IsTimesDifferentiable k f := hf.mono (Nat.le_succ k)
    have hg' : IsTimesDifferentiable k g := hg.mono (Nat.le_succ k)
    have hfun : iteratedDeriv k (fun y ↦ f y * g y) =
        fun y ↦ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv (k - i) f y * iteratedDeriv i g y :=
      funext (ih hf' hg')
    rw [iteratedDeriv_succ, hfun]
    have hderiv_term : ∀ i ∈ Finset.range (k + 1),
        HasDerivAt
          (fun y ↦ (k.choose i : ℝ) * iteratedDeriv (k - i) f y * iteratedDeriv i g y)
          ((k.choose i : ℝ) * iteratedDeriv (k + 1 - i) f x * iteratedDeriv i g x +
            (k.choose i : ℝ) * iteratedDeriv (k - i) f x * iteratedDeriv (i + 1) g x) x := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdf : HasDerivAt (iteratedDeriv (k - i) f) (iteratedDeriv (k + 1 - i) f x) x := by
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub, iteratedDeriv_succ]
        exact (hf (k - i) (by omega)).differentiableAt.hasDerivAt
      have hdg : HasDerivAt (iteratedDeriv i g) (iteratedDeriv (i + 1) g x) x := by
        rw [iteratedDeriv_succ]
        exact (hg i (by omega)).differentiableAt.hasDerivAt
      exact (hdf.const_mul (k.choose i : ℝ)).mul hdg
    rw [(HasDerivAt.fun_sum hderiv_term).deriv, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i ↦
      (k.choose i : ℝ) * iteratedDeriv (k + 1 - i) f x * iteratedDeriv i g x)]
    rw [Finset.sum_range_succ (fun i ↦
      (k.choose i : ℝ) * iteratedDeriv (k - i) f x * iteratedDeriv (i + 1) g x)]
    rw [Finset.sum_range_succ' (fun i ↦
      ((k + 1).choose i : ℝ) * iteratedDeriv (k + 1 - i) f x * iteratedDeriv i g x)]
    rw [Finset.sum_range_succ (fun i ↦
      ((k + 1).choose (i + 1) : ℝ) * iteratedDeriv (k + 1 - (i + 1)) f x *
        iteratedDeriv (i + 1) g x)]
    have hmid :
        (∑ j ∈ Finset.range k,
            (k.choose (j + 1) : ℝ) * iteratedDeriv (k + 1 - (j + 1)) f x *
              iteratedDeriv (j + 1) g x) +
          (∑ j ∈ Finset.range k,
            (k.choose j : ℝ) * iteratedDeriv (k - j) f x * iteratedDeriv (j + 1) g x) =
        ∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : ℝ) * iteratedDeriv (k + 1 - (j + 1)) f x *
            iteratedDeriv (j + 1) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ_eq_sub k j
      rw [hsub, Nat.choose_succ_succ k j]
      push_cast
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      one_mul]
    linarith [hmid]

/-- Set-restricted $k$-times differentiability on `s ⊆ ℝ`: every iterated within-derivative
`iteratedDerivWithin i f s` of order `i < k` is differentiable within `s` on `s`. -/
def IsTimesDifferentiableOn (k : ℕ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ i < k, DifferentiableOn ℝ (iteratedDerivWithin i f s) s

theorem isTimesDifferentiableOn_def (k : ℕ) (f : ℝ → ℝ) (s : Set ℝ) :
    IsTimesDifferentiableOn k f s ↔
      ∀ i < k, DifferentiableOn ℝ (iteratedDerivWithin i f s) s := by rfl

theorem isTimesDifferentiableOn_iff {k : ℕ} {f : ℝ → ℝ} {s : Set ℝ} :
    IsTimesDifferentiableOn k f s ↔
      ∀ i < k, DifferentiableOn ℝ (iteratedDerivWithin i f s) s := by rfl

@[simp, grind .]
theorem isTimesDifferentiableOn_zero (f : ℝ → ℝ) (s : Set ℝ) :
    IsTimesDifferentiableOn 0 f s :=
  fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Monotonicity of `IsTimesDifferentiableOn` in the differentiation order. -/
theorem IsTimesDifferentiableOn.mono {f : ℝ → ℝ} {s : Set ℝ} {j k : ℕ}
    (hf : IsTimesDifferentiableOn k f s) (hjk : j ≤ k) :
    IsTimesDifferentiableOn j f s :=
  fun i hi ↦ hf i (lt_of_lt_of_le hi hjk)

/-- Every `ContDiffOn ℝ k f s` on a `UniqueDiffOn ℝ s` set is $k$-times differentiable on `s`. -/
theorem IsTimesDifferentiableOn.of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ k f s) :
    IsTimesDifferentiableOn k f s :=
  fun _ hi ↦ hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hi) hs

/-- General Leibniz rule on any `UniqueDiffOn ℝ s` domain for `IsTimesDifferentiableOn` functions
`f, g : ℝ → ℝ`. -/
theorem iteratedDerivWithin_mul_of_isTimesDifferentiableOn {f g : ℝ → ℝ} {s : Set ℝ} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hf : IsTimesDifferentiableOn k f s)
    (hg : IsTimesDifferentiableOn k g s) {x : ℝ} (hx : x ∈ s) :
    iteratedDerivWithin k (fun y ↦ f y * g y) s x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDerivWithin (k - i) f s x * iteratedDerivWithin i g s x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hf' : IsTimesDifferentiableOn k f s := hf.mono (Nat.le_succ k)
    have hg' : IsTimesDifferentiableOn k g s := hg.mono (Nat.le_succ k)
    have heqOn : EqOn (iteratedDerivWithin k (fun y ↦ f y * g y) s)
        (fun y ↦ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDerivWithin (k - i) f s y *
            iteratedDerivWithin i g s y) s :=
      fun y hy ↦ ih hf' hg' hy
    rw [iteratedDerivWithin_succ, derivWithin_congr heqOn (heqOn hx)]
    have hderiv_term : ∀ i ∈ Finset.range (k + 1),
        HasDerivWithinAt
          (fun y ↦ (k.choose i : ℝ) * iteratedDerivWithin (k - i) f s y *
            iteratedDerivWithin i g s y)
          ((k.choose i : ℝ) * iteratedDerivWithin (k + 1 - i) f s x *
              iteratedDerivWithin i g s x +
            (k.choose i : ℝ) * iteratedDerivWithin (k - i) f s x *
              iteratedDerivWithin (i + 1) g s x) s x := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdf : HasDerivWithinAt (iteratedDerivWithin (k - i) f s)
          (iteratedDerivWithin (k + 1 - i) f s x) s x := by
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub, iteratedDerivWithin_succ]
        exact (hf (k - i) (by omega) x hx).hasDerivWithinAt
      have hdg : HasDerivWithinAt (iteratedDerivWithin i g s)
          (iteratedDerivWithin (i + 1) g s x) s x := by
        rw [iteratedDerivWithin_succ]
        exact (hg i (by omega) x hx).hasDerivWithinAt
      exact (hdf.const_mul (k.choose i : ℝ)).mul hdg
    rw [(HasDerivWithinAt.fun_sum hderiv_term).derivWithin (hs x hx), Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i ↦
      (k.choose i : ℝ) * iteratedDerivWithin (k + 1 - i) f s x * iteratedDerivWithin i g s x)]
    rw [Finset.sum_range_succ (fun i ↦
      (k.choose i : ℝ) * iteratedDerivWithin (k - i) f s x * iteratedDerivWithin (i + 1) g s x)]
    rw [Finset.sum_range_succ' (fun i ↦
      ((k + 1).choose i : ℝ) * iteratedDerivWithin (k + 1 - i) f s x *
        iteratedDerivWithin i g s x)]
    rw [Finset.sum_range_succ (fun i ↦
      ((k + 1).choose (i + 1) : ℝ) * iteratedDerivWithin (k + 1 - (i + 1)) f s x *
        iteratedDerivWithin (i + 1) g s x)]
    have hmid :
        (∑ j ∈ Finset.range k,
            (k.choose (j + 1) : ℝ) * iteratedDerivWithin (k + 1 - (j + 1)) f s x *
              iteratedDerivWithin (j + 1) g s x) +
          (∑ j ∈ Finset.range k,
            (k.choose j : ℝ) * iteratedDerivWithin (k - j) f s x *
              iteratedDerivWithin (j + 1) g s x) =
        ∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : ℝ) * iteratedDerivWithin (k + 1 - (j + 1)) f s x *
            iteratedDerivWithin (j + 1) g s x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ_eq_sub k j
      rw [hsub, Nat.choose_succ_succ k j]
      push_cast
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      one_mul]
    linarith [hmid]

/-- Closure of `IsTimesDifferentiableOn` under pointwise multiplication on a `UniqueDiffOn` set. -/
theorem IsTimesDifferentiableOn.mul {f g : ℝ → ℝ} {s : Set ℝ} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hf : IsTimesDifferentiableOn k f s)
    (hg : IsTimesDifferentiableOn k g s) :
    IsTimesDifferentiableOn k (fun y ↦ f y * g y) s := by
  intro i hi x hx
  have heq : EqOn (iteratedDerivWithin i (fun y ↦ f y * g y) s)
      (fun y ↦ ∑ q ∈ Finset.range (i + 1),
        (i.choose q : ℝ) * iteratedDerivWithin (i - q) f s y *
          iteratedDerivWithin q g s y) s :=
    fun y hy ↦ iteratedDerivWithin_mul_of_isTimesDifferentiableOn hs
      (hf.mono hi.le) (hg.mono hi.le) hy
  refine (DifferentiableWithinAt.fun_sum fun q hq ↦ ?_).congr heq (heq hx)
  have hqi : q ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  exact ((hf (i - q) (by omega) x hx).const_mul (i.choose q : ℝ)).mul (hg q (by omega) x hx)

/-! ### Faà di Bruno's formula over finite set partitions -/

/-- The sizes of the blocks of any finite set partition `γ : Finpartition s` sum to `s.card`. -/
theorem sum_card_parts_finpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (γ : Finpartition s) : ∑ τ ∈ γ.parts, τ.card = s.card :=
  γ.sum_card_parts

private def finpartitionAddSingleton {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (γ : Finpartition s) : Finpartition (insert a s) :=
  γ.extend (Finset.singleton_ne_empty a) (Finset.disjoint_singleton_right.mpr ha)
    (by rw [Finset.union_comm, Finset.singleton_union])

private def finpartitionAdjoinPart {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (γ : Finpartition s) (τ : Finset ℕ) (hτ : τ ∈ γ.parts) : Finpartition (insert a s) where
  parts := insert (insert a τ) (γ.parts.erase τ)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨γ.disjoint.subset (Finset.coe_subset.mpr (Finset.erase_subset τ γ.parts)),
      fun D hD _ ↦ ?_⟩
    obtain ⟨hDτ, hDγ⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hD)
    exact Finset.disjoint_insert_left.mpr ⟨fun haD ↦ ha (γ.le hDγ haD), γ.disjoint hτ hDγ hDτ.symm⟩
  sup_parts := calc
    (insert (insert a τ) (γ.parts.erase τ)).sup id
        = insert a τ ⊔ (γ.parts.erase τ).sup id := Finset.sup_insert
    _ = insert a (τ ⊔ (γ.parts.erase τ).sup id) := Finset.insert_union a τ _
    _ = insert a ((insert τ (γ.parts.erase τ)).sup id) := by rw [Finset.sup_insert]; rfl
    _ = insert a s := by rw [Finset.insert_erase hτ, γ.sup_parts]
  bot_notMem := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact Finset.insert_ne_empty a τ h.symm
    · exact γ.bot_notMem (Finset.mem_of_mem_erase h)

private lemma restrict_finpartitionAddSingleton {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (γ : Finpartition s) :
    (finpartitionAddSingleton ha γ).restrict (Finset.subset_insert a s) = γ := by
  ext B
  rw [Finpartition.parts_restrict, finpartitionAddSingleton, Finpartition.extend_parts,
    Finset.image_insert]
  have hsing : ({a} : Finset ℕ) ⊓ s = ⊥ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr ha)
  have himg : γ.parts.image (· ⊓ s) = γ.parts :=
    (Finset.image_congr fun D hD ↦ Finset.inter_eq_left.mpr (γ.le hD)).trans Finset.image_id
  rw [hsing, himg, Finset.erase_insert γ.bot_notMem]

private lemma part_finpartitionAddSingleton_self {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (γ : Finpartition s) :
    (finpartitionAddSingleton ha γ).part a = {a} :=
  Finpartition.part_eq_of_mem _
    (by simp [finpartitionAddSingleton]) (Finset.mem_singleton_self a)

private lemma insert_inter_of_notMem {s τ : Finset ℕ} {a : ℕ} (ha : a ∉ s) (hτs : τ ⊆ s) :
    insert a τ ∩ s = τ := Finset.ext fun x ↦ by
  simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨hx, hxs⟩ ↦ hx.resolve_left fun hxa ↦ ha (hxa ▸ hxs), fun hxτ ↦ ⟨Or.inr hxτ, hτs hxτ⟩⟩

private lemma restrict_finpartitionAdjoinPart {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (γ : Finpartition s) (τ : Finset ℕ) (hτ : τ ∈ γ.parts) :
    (finpartitionAdjoinPart ha γ τ hτ).restrict (Finset.subset_insert a s) = γ := by
  refine Finpartition.ext ?_
  rw [Finpartition.parts_restrict, finpartitionAdjoinPart, Finset.image_insert]
  have himg : (γ.parts.erase τ).image (· ∩ s) = γ.parts.erase τ :=
    (Finset.image_congr fun D hD ↦
      Finset.inter_eq_left.mpr (γ.le (Finset.mem_of_mem_erase hD))).trans Finset.image_id
  change (insert (insert a τ ∩ s) (Finset.image (fun x ↦ x ∩ s) (γ.parts.erase τ))).erase ⊥ =
      γ.parts
  rw [insert_inter_of_notMem ha (γ.le hτ), himg, Finset.insert_erase hτ,
    Finset.erase_eq_of_notMem γ.bot_notMem]

private lemma part_finpartitionAdjoinPart_self {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (γ : Finpartition s) (τ : Finset ℕ) (hτ : τ ∈ γ.parts) :
    (finpartitionAdjoinPart ha γ τ hτ).part a = insert a τ :=
  Finpartition.part_eq_of_mem _
    (Finset.mem_insert_self (insert a τ) _) (Finset.mem_insert_self a τ)

private lemma parts_restrict_insert_of_part_eq_singleton {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (P : Finpartition (insert a s)) (hsing : P.part a = {a}) :
    (P.restrict (Finset.subset_insert a s)).parts = P.parts.erase {a} := by
  have haP : {a} ∈ P.parts := hsing ▸ P.part_mem.mpr (Finset.mem_insert_self a s)
  have hsub : ∀ {D : Finset ℕ}, D ∈ P.parts → D ≠ {a} → D ⊆ s := by
    intro D hD hDne x hx
    rcases Finset.mem_insert.mp (P.le hD hx) with hxa | hxs
    · exact absurd (P.eq_of_mem_parts hD haP (hxa ▸ hx) (Finset.mem_singleton_self a)) hDne
    · exact hxs
  ext B
  simp only [Finpartition.parts_restrict, Finset.bot_eq_empty, Finset.mem_erase, Finset.mem_image]
  refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.mpr (hsub hB hBne)⟩⟩
  rintro ⟨hBne, D, hD, rfl⟩
  rcases eq_or_ne D {a} with rfl | hDne
  · exact absurd (Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr ha))
      hBne
  · change D ∩ s ≠ {a} ∧ D ∩ s ∈ P.parts
    rw [Finset.inter_eq_left.mpr (hsub hD hDne)]
    exact ⟨hDne, hD⟩

private lemma parts_restrict_insert_of_part_ne_singleton {s : Finset ℕ} {a : ℕ}
    (P : Finpartition (insert a s)) (hnsing : P.part a ≠ {a}) :
    (P.restrict (Finset.subset_insert a s)).parts =
      insert (P.part a ∩ s) (P.parts.erase (P.part a)) := by
  have ha_mem : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s)
  have hPa_mem : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a s)
  have hC_ne : P.part a ∩ s ≠ ∅ := fun h0 ↦ hnsing <| Finset.ext fun x ↦ by
    simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ (Finset.mem_insert.mp (P.part_subset a hx)).resolve_right fun hxs ↦
      Finset.notMem_empty x (h0 ▸ Finset.mem_inter.mpr ⟨hx, hxs⟩), fun hxa ↦ hxa ▸ ha_mem⟩
  have hsub : ∀ {D : Finset ℕ}, D ∈ P.parts → D ≠ P.part a → D ⊆ s := by
    intro D hD hDne x hx
    exact (Finset.mem_insert.mp (P.le hD hx)).resolve_left fun hxa ↦
      hDne (P.eq_of_mem_parts hD hPa_mem (hxa ▸ hx) ha_mem)
  ext B
  simp only [Finpartition.parts_restrict, Finset.bot_eq_empty, Finset.mem_erase, Finset.mem_image,
    Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, D, hD, rfl⟩
    rcases eq_or_ne D (P.part a) with rfl | hDne
    · exact Or.inl rfl
    · change D ∩ s = P.part a ∩ s ∨ D ∩ s ≠ P.part a ∧ D ∩ s ∈ P.parts
      rw [Finset.inter_eq_left.mpr (hsub hD hDne)]
      exact Or.inr ⟨hDne, hD⟩
  · rintro (rfl | ⟨hBne, hB⟩)
    · exact ⟨hC_ne, P.part a, hPa_mem, rfl⟩
    · exact ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.mpr (hsub hB hBne)⟩

private lemma sigma_parts_ext {s : Finset ℕ}
    {p q : Σ γ : Finpartition s, {τ // τ ∈ γ.parts}}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨γ₁, ⟨τ₁, _⟩⟩
  rcases q with ⟨γ₂, ⟨τ₂, _⟩⟩
  dsimp at h1 h2
  subst h1 h2
  rfl

private def finpartitionInsertEquiv {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) :
    (Finpartition s ⊕ Σ γ : Finpartition s, {τ // τ ∈ γ.parts}) ≃ Finpartition (insert a s) where
  toFun
    | Sum.inl γ => finpartitionAddSingleton ha γ
    | Sum.inr ⟨γ, ⟨τ, hτ⟩⟩ => finpartitionAdjoinPart ha γ τ hτ
  invFun P :=
    if hsing : P.part a = {a} then
      Sum.inl (P.restrict (Finset.subset_insert a s))
    else
      Sum.inr ⟨P.restrict (Finset.subset_insert a s), ⟨P.part a ∩ s, by
        rw [parts_restrict_insert_of_part_ne_singleton P hsing]
        exact Finset.mem_insert_self _ _⟩⟩
  left_inv := by
    rintro (γ | ⟨γ, ⟨τ, hτ⟩⟩)
    · simp [part_finpartitionAddSingleton_self ha γ, restrict_finpartitionAddSingleton ha γ]
    · have hne : (finpartitionAdjoinPart ha γ τ hτ).part a ≠ {a} := by
        rw [part_finpartitionAdjoinPart_self ha γ τ hτ]
        obtain ⟨y, hyτ⟩ := γ.nonempty_of_mem_parts hτ
        intro heq
        have hya : y = a := Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem hyτ)
        exact ha (hya ▸ γ.le hτ hyτ)
      simp only [hne, ↓reduceDIte, Sum.inr.injEq]
      refine sigma_parts_ext (restrict_finpartitionAdjoinPart ha γ τ hτ) ?_
      dsimp only
      rw [part_finpartitionAdjoinPart_self ha γ τ hτ, insert_inter_of_notMem ha (γ.le hτ)]
  right_inv P := by
    by_cases hsing : P.part a = {a}
    · simp only [hsing, ↓reduceDIte]
      have haP : {a} ∈ P.parts := hsing ▸ P.part_mem.mpr (Finset.mem_insert_self a s)
      refine Finpartition.ext ?_
      rw [finpartitionAddSingleton, Finpartition.extend_parts,
        parts_restrict_insert_of_part_eq_singleton ha P hsing, Finset.insert_erase haP]
    · simp only [hsing, ↓reduceDIte]
      have ha_mem : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s)
      have hPa_mem : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a s)
      have hQ_parts := parts_restrict_insert_of_part_ne_singleton P hsing
      have hins : insert a (P.part a ∩ s) = P.part a := Finset.ext fun x ↦ by
        simp only [Finset.mem_insert, Finset.mem_inter]
        exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [ha_mem, hx],
          fun hx ↦ (Finset.mem_insert.mp (P.part_subset a hx)).imp id fun hxs ↦ ⟨hx, hxs⟩⟩
      have hnotMem : P.part a ∩ s ∉ P.parts.erase (P.part a) := by
        intro hmem
        obtain ⟨hne, hD⟩ := Finset.mem_erase.mp hmem
        have hC_mem : P.part a ∩ s ∈ (P.restrict (Finset.subset_insert a s)).parts := by
          rw [hQ_parts]; exact Finset.mem_insert_self _ _
        obtain ⟨y, hy⟩ := (P.restrict (Finset.subset_insert a s)).nonempty_of_mem_parts hC_mem
        exact hne (P.eq_of_mem_parts hD hPa_mem hy (Finset.inter_subset_left hy))
      refine Finpartition.ext ?_
      change insert (insert a (P.part a ∩ s))
          ((P.restrict (Finset.subset_insert a s)).parts.erase (P.part a ∩ s)) = P.parts
      rw [hQ_parts, hins, Finset.erase_insert hnotMem, Finset.insert_erase hPa_mem]

/-- Faà di Bruno's formula for $k$-times differentiable functions `f, g : ℝ → ℝ`: the $k$-th
iterated derivative of `y ↦ f (g y)` at `x` equals the sum over all set partitions `γ` of
`{1, …, k}` (`Finpartition (Finset.Icc 1 k)`) of
`iteratedDeriv γ.parts.card f (g x) * ∏ τ ∈ γ.parts, iteratedDeriv τ.card g x`. -/
theorem iteratedDeriv_comp_eq_sum_finpartition {f g : ℝ → ℝ} {k : ℕ}
    (hf : IsTimesDifferentiable k f) (hg : IsTimesDifferentiable k g) (x : ℝ) :
    iteratedDeriv k (fun y ↦ f (g y)) x =
      ∑ γ : Finpartition (Finset.Icc 1 k),
        iteratedDeriv γ.parts.card f (g x) * ∏ τ ∈ γ.parts, iteratedDeriv τ.card g x := by
  induction k generalizing x with
  | zero =>
    have hIcc : Finset.Icc 1 0 = (⊥ : Finset ℕ) := by simp
    rw [hIcc, Fintype.sum_unique]
    have hempty : (default : Finpartition (⊥ : Finset ℕ)).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr rfl
    simp [hempty]
  | succ k ih =>
    have hf' : IsTimesDifferentiable k f := hf.mono (Nat.le_succ k)
    have hg' : IsTimesDifferentiable k g := hg.mono (Nat.le_succ k)
    have hfun : iteratedDeriv k (fun y ↦ f (g y)) =
        fun y ↦ ∑ γ : Finpartition (Finset.Icc 1 k),
          iteratedDeriv γ.parts.card f (g y) * ∏ τ ∈ γ.parts, iteratedDeriv τ.card g y :=
      funext (ih hf' hg')
    rw [iteratedDeriv_succ, hfun]
    have hg0 : Differentiable ℝ g := by
      simpa using hg 0 (Nat.zero_lt_succ k)
    have hcard_Icc : (Finset.Icc 1 k).card = k := by simp
    have hderiv_γ : ∀ γ ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 k))),
        HasDerivAt
          (fun y ↦ iteratedDeriv γ.parts.card f (g y) *
            ∏ τ ∈ γ.parts, iteratedDeriv τ.card g y)
          (iteratedDeriv (γ.parts.card + 1) f (g x) *
              (deriv g x * ∏ τ ∈ γ.parts, iteratedDeriv τ.card g x) +
            ∑ τ ∈ γ.parts,
              iteratedDeriv γ.parts.card f (g x) *
                (iteratedDeriv (τ.card + 1) g x *
                  ∏ σ ∈ γ.parts.erase τ, iteratedDeriv σ.card g x)) x := by
      intro γ _
      have hγ_lt : γ.parts.card < k + 1 := by
        have hle := γ.card_parts_le_card
        omega
      have hdf : HasDerivAt (fun y ↦ iteratedDeriv γ.parts.card f (g y))
          (iteratedDeriv (γ.parts.card + 1) f (g x) * deriv g x) x := by
        rw [iteratedDeriv_succ]
        exact (hf γ.parts.card hγ_lt).differentiableAt.hasDerivAt.comp x
          hg0.differentiableAt.hasDerivAt
      have hdg : ∀ τ ∈ γ.parts,
          HasDerivAt (iteratedDeriv τ.card g) (iteratedDeriv (τ.card + 1) g x) x := by
        intro τ hτ
        have hτ_le : τ.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card (γ.le hτ)
        rw [iteratedDeriv_succ]
        exact (hg τ.card (by omega)).differentiableAt.hasDerivAt
      have hdprod := HasDerivAt.fun_finsetProd hdg
      convert hdf.mul hdprod using 1
      simp only [smul_eq_mul, Finset.mul_sum]
      ring_nf
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [(HasDerivAt.fun_sum hderiv_γ).deriv, Finset.sum_add_distrib]
    have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc_succ, ← (finpartitionInsertEquiv hnotMem).sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sigma]
    congr 1
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hsing_notMem : ({k + 1} : Finset ℕ) ∉ γ.parts := fun hmem ↦
        hnotMem (γ.le hmem (Finset.mem_singleton_self (k + 1)))
      simp only [finpartitionInsertEquiv, Equiv.coe_fn_mk, finpartitionAddSingleton,
        Finpartition.extend_parts, Finset.card_insert_of_notMem hsing_notMem,
        Finset.prod_insert hsing_notMem, Finset.card_singleton, iteratedDeriv_one]
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.sum_coe_sort γ.parts]
      refine Finset.sum_congr rfl fun ⟨τ, hτ⟩ _ ↦ ?_
      have hk_not_τ : k + 1 ∉ τ := fun hmem ↦ hnotMem (γ.le hτ hmem)
      have hins_notMem : insert (k + 1) τ ∉ γ.parts.erase τ := fun hmem ↦
        hnotMem (γ.le (Finset.mem_of_mem_erase hmem) (Finset.mem_insert_self (k + 1) τ))
      simp only [finpartitionInsertEquiv, Equiv.coe_fn_mk, finpartitionAdjoinPart,
        Finset.card_insert_of_notMem hins_notMem, Finset.card_erase_add_one hτ,
        Finset.prod_insert hins_notMem, Finset.card_insert_of_notMem hk_not_τ]

/-- Set-restricted Faà di Bruno formula on any `UniqueDiffOn ℝ s` domain when `f : ℝ → ℝ` is
$k$-times differentiable on `ℝ` and `g : ℝ → ℝ` is $k$-times differentiable within `s`. -/
theorem iteratedDerivWithin_comp_eq_sum_finpartition {f g : ℝ → ℝ} {s : Set ℝ} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hf : IsTimesDifferentiable k f)
    (hg : IsTimesDifferentiableOn k g s) {x : ℝ} (hx : x ∈ s) :
    iteratedDerivWithin k (fun y ↦ f (g y)) s x =
      ∑ γ : Finpartition (Finset.Icc 1 k),
        iteratedDeriv γ.parts.card f (g x) *
          ∏ τ ∈ γ.parts, iteratedDerivWithin τ.card g s x := by
  induction k generalizing x with
  | zero =>
    have hIcc : Finset.Icc 1 0 = (⊥ : Finset ℕ) := by simp
    rw [hIcc, Fintype.sum_unique]
    have hempty : (default : Finpartition (⊥ : Finset ℕ)).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr rfl
    simp [hempty]
  | succ k ih =>
    have hf' : IsTimesDifferentiable k f := hf.mono (Nat.le_succ k)
    have hg' : IsTimesDifferentiableOn k g s := hg.mono (Nat.le_succ k)
    have heqOn : EqOn (iteratedDerivWithin k (fun y ↦ f (g y)) s)
        (fun y ↦ ∑ γ : Finpartition (Finset.Icc 1 k),
          iteratedDeriv γ.parts.card f (g y) *
            ∏ τ ∈ γ.parts, iteratedDerivWithin τ.card g s y) s :=
      fun y hy ↦ ih hf' hg' hy
    rw [iteratedDerivWithin_succ, derivWithin_congr heqOn (heqOn hx)]
    have hg0 : DifferentiableWithinAt ℝ g s x := by
      simpa using hg 0 (Nat.zero_lt_succ k) x hx
    have hcard_Icc : (Finset.Icc 1 k).card = k := by simp
    have hderiv_γ : ∀ γ ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 k))),
        HasDerivWithinAt
          (fun y ↦ iteratedDeriv γ.parts.card f (g y) *
            ∏ τ ∈ γ.parts, iteratedDerivWithin τ.card g s y)
          (iteratedDeriv (γ.parts.card + 1) f (g x) *
              (derivWithin g s x * ∏ τ ∈ γ.parts, iteratedDerivWithin τ.card g s x) +
            ∑ τ ∈ γ.parts,
              iteratedDeriv γ.parts.card f (g x) *
                (iteratedDerivWithin (τ.card + 1) g s x *
                  ∏ σ ∈ γ.parts.erase τ, iteratedDerivWithin σ.card g s x)) s x := by
      intro γ _
      have hγ_lt : γ.parts.card < k + 1 := by
        have hle := γ.card_parts_le_card
        omega
      have hdf : HasDerivWithinAt (fun y ↦ iteratedDeriv γ.parts.card f (g y))
          (iteratedDeriv (γ.parts.card + 1) f (g x) * derivWithin g s x) s x := by
        rw [iteratedDeriv_succ]
        exact (hf γ.parts.card hγ_lt).differentiableAt.hasDerivAt.comp_hasDerivWithinAt x
          hg0.hasDerivWithinAt
      have hdg : ∀ τ ∈ γ.parts,
          HasDerivWithinAt (iteratedDerivWithin τ.card g s)
            (iteratedDerivWithin (τ.card + 1) g s x) s x := by
        intro τ hτ
        have hτ_le : τ.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card (γ.le hτ)
        rw [iteratedDerivWithin_succ]
        exact (hg τ.card (by omega) x hx).hasDerivWithinAt
      have hdprod := HasDerivWithinAt.fun_finsetProd hdg
      convert hdf.mul hdprod using 1
      simp only [smul_eq_mul, Finset.mul_sum]
      ring_nf
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [(HasDerivWithinAt.fun_sum hderiv_γ).derivWithin (hs x hx), Finset.sum_add_distrib]
    have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc_succ, ← (finpartitionInsertEquiv hnotMem).sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sigma]
    congr 1
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hsing_notMem : ({k + 1} : Finset ℕ) ∉ γ.parts := fun hmem ↦
        hnotMem (γ.le hmem (Finset.mem_singleton_self (k + 1)))
      simp only [finpartitionInsertEquiv, Equiv.coe_fn_mk, finpartitionAddSingleton,
        Finpartition.extend_parts, Finset.card_insert_of_notMem hsing_notMem,
        Finset.prod_insert hsing_notMem, Finset.card_singleton, iteratedDerivWithin_one]
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.sum_coe_sort γ.parts]
      refine Finset.sum_congr rfl fun ⟨τ, hτ⟩ _ ↦ ?_
      have hk_not_τ : k + 1 ∉ τ := fun hmem ↦ hnotMem (γ.le hτ hmem)
      have hins_notMem : insert (k + 1) τ ∉ γ.parts.erase τ := fun hmem ↦
        hnotMem (γ.le (Finset.mem_of_mem_erase hmem) (Finset.mem_insert_self (k + 1) τ))
      simp only [finpartitionInsertEquiv, Equiv.coe_fn_mk, finpartitionAdjoinPart,
        Finset.card_insert_of_notMem hins_notMem, Finset.card_erase_add_one hτ,
        Finset.prod_insert hins_notMem, Finset.card_insert_of_notMem hk_not_τ]

/-- Closure of `IsTimesDifferentiableOn` under composition with a globally $k$-times differentiable
outer function `f : ℝ → ℝ` on a `UniqueDiffOn` set `s`. -/
theorem IsTimesDifferentiableOn.comp_left {f g : ℝ → ℝ} {s : Set ℝ} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hf : IsTimesDifferentiable k f)
    (hg : IsTimesDifferentiableOn k g s) :
    IsTimesDifferentiableOn k (fun y ↦ f (g y)) s := by
  intro i hi x hx
  have heq : EqOn (iteratedDerivWithin i (fun y ↦ f (g y)) s)
      (fun y ↦ ∑ γ : Finpartition (Finset.Icc 1 i),
        iteratedDeriv γ.parts.card f (g y) *
          ∏ τ ∈ γ.parts, iteratedDerivWithin τ.card g s y) s :=
    fun y hy ↦ iteratedDerivWithin_comp_eq_sum_finpartition hs (hf.mono hi.le) (hg.mono hi.le) hy
  have hg0 : DifferentiableWithinAt ℝ g s x := by
    simpa using hg 0 (by omega) x hx
  have hcard_Icc : (Finset.Icc 1 i).card = i := by simp
  refine (DifferentiableWithinAt.fun_sum fun γ _ ↦ ?_).congr heq (heq hx)
  have hγ_lt : γ.parts.card < k := by
    have hle := γ.card_parts_le_card
    omega
  refine ((hf γ.parts.card hγ_lt).differentiableAt.comp_differentiableWithinAt x hg0).mul ?_
  have hprod : ∀ τ ∈ γ.parts,
      HasDerivWithinAt (iteratedDerivWithin τ.card g s)
        (derivWithin (iteratedDerivWithin τ.card g s) s x) s x := by
    intro τ hτ
    have hτ_le : τ.card ≤ (Finset.Icc 1 i).card := Finset.card_le_card (γ.le hτ)
    exact (hg τ.card (by omega) x hx).hasDerivWithinAt
  exact (HasDerivWithinAt.fun_finsetProd hprod).differentiableWithinAt

end Papers.arxiv_2306_08180

end
end
