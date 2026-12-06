module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Van Over, Bowen Li, Edwin K. P.
   Chong, Ali Pezeshki, "An Improved Greedy Curvature Bound in Finite-Horizon String
   Optimization with Application to a Sensor Coverage Problem", arXiv:2308.15758,
   https://arxiv.org/abs/2308.15758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Horizon String Optimization Preliminaries

Formalizes Section II.A, Section II.B (Definition 2, Remark 4), and the recurring consequences
of Assumptions 1–2 of Van Over, Li, Chong, and Pezeshki, *An Improved Greedy Curvature Bound in
Finite-Horizon String Optimization with Application to a Sensor Coverage Problem*
(`arXiv:2308.15758`).

## Main definitions

- `Papers.arxiv_2308_15758.discreteDeriv`: the discrete derivative `ρ_a(A) = f(A · a) - f(A)`
  (Remark 1, `main.tex:131-134`).
- `Papers.arxiv_2308_15758.IsFeasible`: feasibility of appending action `a` to string `A` in `X`
  (Remark 1, `main.tex:131-134`).
- `Papers.arxiv_2308_15758.IsForwardMonotoneOn`,
  `Papers.arxiv_2308_15758.HasDiminishingReturnsOn`,
  `Papers.arxiv_2308_15758.IsStringSubmodularOn`: string submodularity on `X`
  (`main.tex:123-128`, Assumptions 1–2, `main.tex:255-263`).
- `Papers.arxiv_2308_15758.IsOptimalString`, `Papers.arxiv_2308_15758.IsGreedyString`: optimal
  and greedy strategies (`main.tex:136-148`).
- `Papers.arxiv_2308_15758.ComponentFeasibleAlong`: the two sufficiency conditions on `(G, O)`
  from Remark 2 (`main.tex:152-159`).
- `Papers.arxiv_2308_15758.IsFiniteRankStringMatroid`,
  `Papers.arxiv_2308_15758.uniformStringMatroid`: finite-rank string matroids and the uniform
  string matroid of rank `K` (Definition 2 and Remark 4, `main.tex:186-198`).

## Main results

- `Papers.arxiv_2308_15758.eval_eq_sum_discreteDeriv`: telescoping decomposition of `f(A)`
  as a sum of discrete derivatives when `f([]) = 0`.
- `Papers.arxiv_2308_15758.IsFiniteRankStringMatroid.length_eq_of_maximal`: all maximal strings
  in a finite-rank-`K` string matroid have length `K` (Remark 4).
- `Papers.arxiv_2308_15758.isFiniteRankStringMatroid_uniform`: the uniform string matroid
  `𝒜*_K` is a finite-rank-`K` string matroid.
- `Papers.arxiv_2308_15758.IsStringSubmodularOn.discreteDeriv_le_first_greedy`: `ρ_{g_1}(∅)` is
  the largest possible discrete derivative of `f` (Assumption 2 discussion, `main.tex:263`).
- `Papers.arxiv_2308_15758.exists_greedyString_of_finite`,
  `Papers.arxiv_2308_15758.exists_optimalString_of_length_of_finite`: existence of rank-`K`
  greedy and optimal strings on finite string matroids.
-/

public section

namespace Papers.arxiv_2308_15758

variable {α : Type*}

/-- The discrete derivative `ρ_a(A) = f(A · a) - f(A)` of a string function `f` at string `A`
and action `a` (Remark 1, `main.tex:131-134`). -/
@[nolint defsWithUnderscore]
def discreteDeriv (f : List α → ℝ) (A : List α) (a : α) : ℝ :=
  f (A ++ [a]) - f A

/-- Action `a` is feasible at string `A` in domain `X` if `A · a ∈ X`
(Remark 1, `main.tex:131-134`). -/
@[nolint defsWithUnderscore]
def IsFeasible (X : Set (List α)) (A : List α) (a : α) : Prop :=
  A ++ [a] ∈ X

/-- Characterization of `discreteDeriv` as the difference `f (A ++ [a]) - f A`. -/
theorem discreteDeriv_eq_sub (f : List α → ℝ) (A : List α) (a : α) :
    discreteDeriv f A a = f (A ++ [a]) - f A := by
  rfl

/-- Adding the discrete derivative `ρ_a(A)` to `f(A)` recovers `f(A · a)`. -/
theorem eval_add_discreteDeriv (f : List α → ℝ) (A : List α) (a : α) :
    f A + discreteDeriv f A a = f (A ++ [a]) := by
  simp [discreteDeriv]

/-- When `f([]) = 0`, the discrete derivative at the empty string equals `f([a])`. -/
theorem discreteDeriv_nil {f : List α → ℝ} (hf0 : f [] = 0) (a : α) :
    discreteDeriv f [] a = f [a] := by
  simp [discreteDeriv, hf0]

/-- Characterization of feasibility `IsFeasible X A a`. -/
theorem isFeasible_iff (X : Set (List α)) (A : List α) (a : α) :
    IsFeasible X A a ↔ A ++ [a] ∈ X := by
  rfl

/-- Feasibility at the empty string reduces to membership of the singleton string `[a]`. -/
theorem isFeasible_nil_iff (X : Set (List α)) (a : α) :
    IsFeasible X [] a ↔ [a] ∈ X := by
  rfl

/-- Telescoping decomposition `f(A) = ∑_{i < |A|} ρ_{A[i]}(A.take i)` when `f([]) = 0`. -/
theorem eval_eq_sum_discreteDeriv {f : List α → ℝ} (hf0 : f [] = 0) (A : List α) :
    f A = ∑ i : Fin A.length, discreteDeriv f (A.take i.1) (A[i.1]'i.2) := by
  induction A using List.reverseRecOn with
  | nil =>
    simp [hf0]
  | append_singleton xs x ih =>
    have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
    have hlast :
        discreteDeriv f ((xs ++ [x]).take xs.length) ((xs ++ [x])[xs.length]'(by simp)) =
          f (xs ++ [x]) - f xs := by
      simp [discreteDeriv]
    have hinit :
        ∑ i : Fin xs.length,
            discreteDeriv f ((xs ++ [x]).take i.1) ((xs ++ [x])[i.1]'(by omega)) =
          ∑ i : Fin xs.length, discreteDeriv f (xs.take i.1) (xs[i.1]'i.2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 < xs.length := i.2
      have htake : (xs ++ [x]).take i.1 = xs.take i.1 := by
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      have hget : (xs ++ [x])[i.1]'(by omega) = xs[i.1]'hi := by
        rw [List.getElem_append_left hi]
      rw [htake, hget]
    have hreindex :
        ∑ i : Fin (xs ++ [x]).length,
            discreteDeriv f ((xs ++ [x]).take i.1) ((xs ++ [x])[i.1]'i.2) =
          (∑ i : Fin xs.length,
            discreteDeriv f ((xs ++ [x]).take i.1) ((xs ++ [x])[i.1]'(by omega))) +
          discreteDeriv f ((xs ++ [x]).take xs.length) ((xs ++ [x])[xs.length]'(by simp)) := by
      let e : Fin (xs.length + 1) ≃ Fin (xs ++ [x]).length := finCongr hlen.symm
      rw [← Equiv.sum_comp e]
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hreindex, hinit, hlast, ← ih]
    ring

/-- Telescoping decomposition indexed over `Fin K` when `A.length = K` and `f([]) = 0`. -/
theorem eval_eq_sum_discreteDeriv_of_length {f : List α → ℝ} (hf0 : f [] = 0)
    {A : List α} {K : ℕ} (hK : A.length = K) :
    f A = ∑ i : Fin K, discreteDeriv f (A.take i.1) (A[i.1]'(hK.symm ▸ i.2)) := by
  subst hK
  exact eval_eq_sum_discreteDeriv hf0 A

/-- Forward monotonicity of `f` on a string domain `X`: `A ≼ B → f(A) ≤ f(B)`
(`main.tex:126`, Assumption 1, `main.tex:255-256`). -/
@[nolint defsWithUnderscore]
def IsForwardMonotoneOn (f : List α → ℝ) (X : Set (List α)) : Prop :=
  ∀ ⦃A B : List α⦄, A ∈ X → B ∈ X → A <+: B → f A ≤ f B

/-- Characterization of `IsForwardMonotoneOn`. -/
theorem isForwardMonotoneOn_iff (f : List α → ℝ) (X : Set (List α)) :
    IsForwardMonotoneOn f X ↔ ∀ ⦃A B : List α⦄, A ∈ X → B ∈ X → A <+: B → f A ≤ f B := by
  rfl

/-- Diminishing returns of `f` on a string domain `X`: for `A ≼ B` in `X` and any action `a`
feasible at both `A` and `B`, `ρ_a(B) ≤ ρ_a(A)` (`main.tex:127`). -/
@[nolint defsWithUnderscore]
def HasDiminishingReturnsOn (f : List α → ℝ) (X : Set (List α)) : Prop :=
  ∀ ⦃A B : List α⦄, A ∈ X → B ∈ X → A <+: B →
    ∀ a : α, IsFeasible X A a → IsFeasible X B a →
      discreteDeriv f B a ≤ discreteDeriv f A a

/-- Characterization of `HasDiminishingReturnsOn`. -/
theorem hasDiminishingReturnsOn_iff (f : List α → ℝ) (X : Set (List α)) :
    HasDiminishingReturnsOn f X ↔
      ∀ ⦃A B : List α⦄, A ∈ X → B ∈ X → A <+: B →
        ∀ a : α, IsFeasible X A a → IsFeasible X B a →
          discreteDeriv f B a ≤ discreteDeriv f A a := by
  rfl

/-- String submodularity of `f` on a domain `X ⊆ 𝒜*` (`main.tex:123-128`, Assumptions 1–2,
`main.tex:255-263`): `f` is forward monotone and has diminishing returns on `X`. -/
structure IsStringSubmodularOn (f : List α → ℝ) (X : Set (List α)) : Prop where
  /-- Forward monotonicity: `A ≼ B → f(A) ≤ f(B)` on `X`. -/
  forwardMonotone : IsForwardMonotoneOn f X
  /-- Diminishing returns: `A ≼ B → ρ_a(B) ≤ ρ_a(A)` for feasible `a`. -/
  diminishingReturns : HasDiminishingReturnsOn f X

/-- A string `O ∈ X` is an optimal strategy for `f` on `X` if `f(A) ≤ f(O)` for all `A ∈ X`
(`main.tex:138-140`). -/
structure IsOptimalString (X : Set (List α)) (f : List α → ℝ) (O : List α) : Prop where
  /-- The optimal string belongs to the feasible domain `X`. -/
  mem : O ∈ X
  /-- Maximality of `f(O)` over all strings in `X`. -/
  le_eval : ∀ ⦃A : List α⦄, A ∈ X → f A ≤ f O

/-- A string `G` of length `K` in `X` is greedy for `f` if at each step `i = 0, ..., K - 1`,
`G[i]` maximizes `f(G.take i ++ [a])` over all actions `a` feasible at `G.take i`
(Greedy algorithm, `main.tex:142-148`). -/
structure IsGreedyString (X : Set (List α)) (f : List α → ℝ) (G : List α) (K : ℕ) : Prop where
  /-- The greedy string belongs to `X`. -/
  mem : G ∈ X
  /-- The greedy string has length `K`. -/
  length_eq : G.length = K
  /-- At each stage `i`, `G[i]` maximizes `f(G.take i ++ [a])` over feasible actions `a`. -/
  greedy_step :
    ∀ (i : Fin K) (a : α), IsFeasible X (G.take i.1) a →
      f (G.take i.1 ++ [a]) ≤ f (G.take i.1 ++ [G[i.1]'(length_eq.symm ▸ i.2)])

/-- The greedy step equivalently maximizes the discrete derivative `ρ_a(G.take i)`. -/
theorem IsGreedyString.discreteDeriv_le {X : Set (List α)} {f : List α → ℝ} {G : List α} {K : ℕ}
    (hG : IsGreedyString X f G K) (i : Fin K) {a : α} (ha : IsFeasible X (G.take i.1) a) :
    discreteDeriv f (G.take i.1) a ≤
      discreteDeriv f (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) := by
  have h := hG.greedy_step i a ha
  unfold discreteDeriv
  linarith

/-- The two sufficiency conditions of Remark 2 (`main.tex:152-159`) for a pair `(G, O)` of
length-`K` strings in `X`: every component `o_i` of `O` is a valid length-1 string in `X`, and
every `o_i` is feasible at the greedy prefix `G_{i-1} = G.take i`. -/
structure ComponentFeasibleAlong (X : Set (List α)) (G O : List α) (K : ℕ) : Prop where
  /-- Length of `G` is `K`. -/
  length_G : G.length = K
  /-- Length of `O` is `K`. -/
  length_O : O.length = K
  /-- Remark 2(1): every component `o_i` exists as a length-1 string in `X`. -/
  singleton_mem : ∀ i : Fin K, [O[i.1]'(length_O.symm ▸ i.2)] ∈ X
  /-- Remark 2(2): every component `o_i` is feasible at the prefix `G.take i`. -/
  feasible_at_greedy : ∀ i : Fin K, IsFeasible X (G.take i.1) (O[i.1]'(length_O.symm ▸ i.2))

/-- A subset `X ⊆ 𝒜*` is a finite rank `K` string matroid (Definition 2 and Remark 4,
`main.tex:186-198`) if every string in `X` has length `≤ K`, `X` is prefix-closed, `X` satisfies
single-step augmentation from strings of length `|A| + 1 = |B|`, and `X` has a string of length
`K` (so its rank is `K`). -/
structure IsFiniteRankStringMatroid (X : Set (List α)) (K : ℕ) : Prop where
  /-- Axiom 1: `|A| ≤ K` for all `A ∈ X`. -/
  length_le : ∀ ⦃A : List α⦄, A ∈ X → A.length ≤ K
  /-- Axiom 2: `X` is closed under prefixes. -/
  prefix_closed : ∀ ⦃A B : List α⦄, B ∈ X → A <+: B → A ∈ X
  /-- Axiom 3: if `A, B ∈ X` with `|A| + 1 = |B|`, some component `a ∈ B` extends `A` in `X`. -/
  augment :
    ∀ ⦃A B : List α⦄, A ∈ X → B ∈ X → A.length + 1 = B.length → ∃ a ∈ B, A ++ [a] ∈ X
  /-- Exact rank `K`: `X` contains a basis string of length `K`. -/
  exists_basis : ∃ B ∈ X, B.length = K

/-- The empty string belongs to every finite-rank string matroid. -/
theorem IsFiniteRankStringMatroid.nil_mem {X : Set (List α)} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) : [] ∈ X := by
  rcases hX.exists_basis with ⟨B, hB, _⟩
  exact hX.prefix_closed hB (List.nil_prefix)

/-- Any prefix `A.take n` of a string `A ∈ X` lies in `X`. -/
theorem IsFiniteRankStringMatroid.take_mem {X : Set (List α)} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) {A : List α} (hA : A ∈ X) (n : ℕ) :
    A.take n ∈ X :=
  hX.prefix_closed hA (List.take_prefix n A)

/-- Single-step augmentation whenever `|A| < |B|` in a finite-rank string matroid. -/
theorem IsFiniteRankStringMatroid.augment_lt {X : Set (List α)} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) {A B : List α} (hA : A ∈ X) (hB : B ∈ X)
    (hlt : A.length < B.length) : ∃ a ∈ B, A ++ [a] ∈ X := by
  have hB' : B.take (A.length + 1) ∈ X := hX.take_mem hB (A.length + 1)
  have hlen : A.length + 1 = (B.take (A.length + 1)).length := by
    rw [List.length_take, Nat.min_eq_left hlt]
  rcases hX.augment hA hB' hlen with ⟨a, ha, hAa⟩
  exact ⟨a, List.mem_of_mem_take ha, hAa⟩

/-- Every string in a finite-rank-`K` string matroid extends to a basis string of length `K`. -/
theorem IsFiniteRankStringMatroid.exists_extend_basis {X : Set (List α)} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) {A : List α} (hA : A ∈ X) :
    ∃ B ∈ X, A <+: B ∧ B.length = K := by
  suffices ∀ d : ℕ, ∀ C ∈ X, K - C.length = d → ∃ B ∈ X, C <+: B ∧ B.length = K by
    exact this (K - A.length) A hA rfl
  intro d
  induction d with
  | zero =>
    intro C hC hd
    have hle : C.length ≤ K := hX.length_le hC
    exact ⟨C, hC, List.prefix_refl C, by omega⟩
  | succ d ih =>
    intro C hC hd
    rcases hX.exists_basis with ⟨B₀, hB₀, hB₀len⟩
    have hlt : C.length < B₀.length := by omega
    rcases hX.augment_lt hC hB₀ hlt with ⟨a, _, hCa⟩
    have hlen : K - (C ++ [a]).length = d := by simp; omega
    rcases ih (C ++ [a]) hCa hlen with ⟨B, hB, hpref, hBlen⟩
    exact ⟨B, hB, (List.prefix_append C [a]).trans hpref, hBlen⟩

/-- Remark 4 (`main.tex:196-198`): every maximal string in a finite-rank-`K` string matroid
has length `K`. -/
theorem IsFiniteRankStringMatroid.length_eq_of_maximal {X : Set (List α)} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) {A : List α} (hA : A ∈ X)
    (hmax : ∀ a : α, ¬ IsFeasible X A a) : A.length = K := by
  by_contra hne
  have hlt : A.length < K := lt_of_le_of_ne (hX.length_le hA) hne
  rcases hX.exists_basis with ⟨B, hB, hBlen⟩
  rcases hX.augment_lt hA hB (hBlen.symm ▸ hlt) with ⟨a, _, hAa⟩
  exact hmax a hAa

/-- The uniform string matroid `𝒜*_K = {A ∈ 𝒜* : |A| ≤ K}` of rank `K`
(`main.tex:115`, Remark 4, `main.tex:197-198`). -/
@[nolint defsWithUnderscore]
def uniformStringMatroid (α : Type*) (K : ℕ) : Set (List α) :=
  {A : List α | A.length ≤ K}

/-- Membership characterization for `uniformStringMatroid`. -/
theorem mem_uniformStringMatroid_iff (K : ℕ) (A : List α) :
    A ∈ uniformStringMatroid α K ↔ A.length ≤ K := by
  rfl

/-- Feasibility in the uniform string matroid `𝒜*_K` holds iff `|A| < K`. -/
theorem isFeasible_uniformStringMatroid_iff (K : ℕ) (A : List α) (a : α) :
    IsFeasible (uniformStringMatroid α K) A a ↔ A.length < K := by
  simp [IsFeasible, uniformStringMatroid, Nat.succ_le_iff]

/-- The uniform string matroid `𝒜*_K` is a finite rank `K` string matroid whenever `α` is
nonempty (Remark 4, `main.tex:197-198`). -/
theorem isFiniteRankStringMatroid_uniform [Nonempty α] (K : ℕ) :
    IsFiniteRankStringMatroid (uniformStringMatroid α K) K where
  length_le _ hA := hA
  prefix_closed _ _ hB hpref := hpref.length_le.trans hB
  augment A B _ hB hlen := by
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      refine ⟨b, by simp, ?_⟩
      change (A ++ [b]).length ≤ K
      simp only [List.length_append, List.length_singleton]
      exact hlen.le.trans hB
  exists_basis := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    exact ⟨List.replicate K a₀, by simp [uniformStringMatroid], List.length_replicate⟩

/-- Remark 2 holds unconditionally for any pair of length-`K` strings in a uniform string matroid
`𝒜*_K` (`main.tex:160`, `main.tex:322`). -/
theorem componentFeasibleAlong_uniform {K : ℕ} {G O : List α}
    (hG : G.length = K) (hO : O.length = K) :
    ComponentFeasibleAlong (uniformStringMatroid α K) G O K where
  length_G := hG
  length_O := hO
  singleton_mem i := by
    change ([O[i.1]'(hO.symm ▸ i.2)]).length ≤ K
    simp only [List.length_singleton]
    have hi : i.1 < K := i.2
    omega
  feasible_at_greedy i := by
    change (G.take i.1 ++ [O[i.1]'(hO.symm ▸ i.2)]).length ≤ K
    simp only [List.length_append, List.length_take, List.length_singleton]
    have hi : i.1 < K := i.2
    have hmin : min i.1 G.length = i.1 := Nat.min_eq_left (by omega)
    omega

section SubmodularConsequences

variable {f : List α → ℝ} {X : Set (List α)} {K : ℕ}

/-- Consequence of Assumption 1 (`main.tex:255-257`): forward monotonicity implies every
discrete derivative `ρ_a(A)` at a feasible pair `(A, a)` is nonnegative. -/
theorem IsForwardMonotoneOn.discreteDeriv_nonneg (hmono : IsForwardMonotoneOn f X)
    {A : List α} (hA : A ∈ X) {a : α} (ha : IsFeasible X A a) :
    (0 : ℝ) ≤ discreteDeriv f A a := by
  have hle := hmono hA ha (List.prefix_append A [a])
  unfold discreteDeriv
  linarith

/-- Forward monotonicity implies `0 ≤ f(A)` for all `A ∈ X` when `[] ∈ X` and `f([]) = 0`. -/
theorem IsForwardMonotoneOn.eval_nonneg (hmono : IsForwardMonotoneOn f X)
    (h0 : [] ∈ X) (hf0 : f [] = 0) {A : List α} (hA : A ∈ X) : (0 : ℝ) ≤ f A := by
  have hle := hmono h0 hA List.nil_prefix
  linarith

/-- Consequence of Assumption 2 (`main.tex:260-263`): for any `A ∈ X` and action `a` feasible at
both `∅` and `A`, `ρ_a(A) ≤ ρ_a(∅)`. -/
theorem IsStringSubmodularOn.discreteDeriv_le_empty (hf : IsStringSubmodularOn f X)
    (h0 : [] ∈ X) {A : List α} (hA : A ∈ X) {a : α} (ha0 : [a] ∈ X) (ha : IsFeasible X A a) :
    discreteDeriv f A a ≤ discreteDeriv f [] a :=
  hf.diminishingReturns h0 hA List.nil_prefix a ha0 ha

/-- Consequence of Assumption 2 (`main.tex:263`): when `ρ_a(∅) > 0`, the ratio
`ρ_a(A) / ρ_a(∅)` is at most `1`. -/
theorem IsStringSubmodularOn.discreteDeriv_div_le_one (hf : IsStringSubmodularOn f X)
    (h0 : [] ∈ X) {A : List α} (hA : A ∈ X) {a : α} (ha0 : [a] ∈ X) (ha : IsFeasible X A a)
    (hpos : (0 : ℝ) < discreteDeriv f [] a) :
    discreteDeriv f A a / discreteDeriv f [] a ≤ 1 := by
  rw [div_le_one hpos]
  exact hf.discreteDeriv_le_empty h0 hA ha0 ha

/-- Consequence of Assumptions 1–2 (`main.tex:263`): `ρ_{g_1}(∅)` is the largest possible
discrete derivative of `f` over all feasible `(A, a)` with `[a] ∈ X`. -/
theorem IsStringSubmodularOn.discreteDeriv_le_first_greedy (hf : IsStringSubmodularOn f X)
    (h0 : [] ∈ X) {G : List α} (hK : 0 < K) (hG : IsGreedyString X f G K)
    {A : List α} (hA : A ∈ X) {a : α} (ha0 : [a] ∈ X) (ha : IsFeasible X A a) :
    discreteDeriv f A a ≤ discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by
  have h1 : discreteDeriv f A a ≤ discreteDeriv f [] a :=
    hf.discreteDeriv_le_empty h0 hA ha0 ha
  have h2 : discreteDeriv f [] a ≤ discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by
    have hstep := hG.discreteDeriv_le ⟨0, hK⟩ (a := a) (by simpa [IsFeasible] using ha0)
    simpa using hstep
  exact h1.trans h2

/-- Forward monotonicity implies `ρ_{g_1}(∅) ≤ f(G_K)` when `K > 0` and `f([]) = 0`
(used in Theorem 2(a), `main.tex:405`). -/
theorem IsForwardMonotoneOn.first_discreteDeriv_le_eval (hmono : IsForwardMonotoneOn f X)
    (hX : IsFiniteRankStringMatroid X K) (hf0 : f [] = 0)
    {G : List α} (hK : 0 < K) (hG : IsGreedyString X f G K) :
    discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) ≤ f G := by
  have hGlen : G.length = K := hG.length_eq
  have hg1_mem : [G[0]'(hGlen.symm ▸ hK)] ∈ X := by
    have htake : G.take 1 ∈ X := hX.take_mem hG.mem 1
    have h1 : G.take 1 = [G[0]'(hGlen.symm ▸ hK)] := by
      cases G with
      | nil => simp at hGlen; omega
      | cons g gs => simp
    rwa [h1] at htake
  have hpref : [G[0]'(hGlen.symm ▸ hK)] <+: G := by
    cases G with
    | nil => simp at hGlen; omega
    | cons g gs => exact ⟨gs, rfl⟩
  rw [discreteDeriv_nil hf0]
  exact hmono hg1_mem hG.mem hpref

/-- Any string `O` of length `K` in `X` with `0 < f(O)` forces `0 < ρ_{g_1}(∅)` whenever
every component of `O` is a valid length-1 string in `X`. -/
theorem IsStringSubmodularOn.first_discreteDeriv_pos_of_eval_pos (hf : IsStringSubmodularOn f X)
    (hX : IsFiniteRankStringMatroid X K) (hf0 : f [] = 0)
    {G O : List α} (hK : 0 < K) (hG : IsGreedyString X f G K)
    (hO : O ∈ X) (hOlen : O.length = K)
    (hsing : ∀ i : Fin K, [O[i.1]'(hOlen.symm ▸ i.2)] ∈ X) (hpos : (0 : ℝ) < f O) :
    (0 : ℝ) < discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by
  have hbound : f O ≤ (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by
    rw [eval_eq_sum_discreteDeriv_of_length hf0 hOlen]
    calc
      ∑ i : Fin K, discreteDeriv f (O.take i.1) (O[i.1]'(hOlen.symm ▸ i.2))
          ≤ ∑ _i : Fin K, discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have htake : O.take i.1 ∈ X := hX.take_mem hO i.1
            have hfeas : IsFeasible X (O.take i.1) (O[i.1]'(hOlen.symm ▸ i.2)) := by
              change O.take i.1 ++ [O[i.1]'(hOlen.symm ▸ i.2)] ∈ X
              rw [← List.take_succ_eq_append_getElem]
              exact hX.take_mem hO (i.1 + 1)
            exact hf.discreteDeriv_le_first_greedy hX.nil_mem hK hG htake (hsing i) hfeas
      _ = (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by
            simp
  have hmul : (0 : ℝ) < (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) :=
    lt_of_lt_of_le hpos hbound
  exact pos_of_mul_pos_right hmul (Nat.cast_nonneg K)

end SubmodularConsequences

section FiniteExistence

/-- The set of lists over a finite alphabet `α` of length at most `K` is finite. -/
theorem finite_uniformStringMatroid [Finite α] (K : ℕ) :
    (uniformStringMatroid α K).Finite := by
  induction K with
  | zero =>
    refine Set.Finite.subset (Set.finite_singleton []) ?_
    intro A hA
    have hlen : A.length = 0 := Nat.eq_zero_of_le_zero hA
    simpa [List.length_eq_zero_iff] using hlen
  | succ K ih =>
    have hstep :
        uniformStringMatroid α (K + 1) ⊆
          uniformStringMatroid α K ∪
            (fun p : α × List α ↦ p.1 :: p.2) '' (Set.univ ×ˢ uniformStringMatroid α K) := by
      intro A hA
      cases A with
      | nil =>
        left
        change ([] : List α).length ≤ K
        simp
      | cons a as =>
        right
        refine ⟨(a, as), ⟨Set.mem_univ a, ?_⟩, rfl⟩
        change as.length ≤ K
        have : as.length + 1 ≤ K + 1 := hA
        omega
    exact (ih.union ((Set.finite_univ.prod ih).image _)).subset hstep

/-- Every finite-rank-`K` string matroid over a finite alphabet is a finite set of strings. -/
theorem IsFiniteRankStringMatroid.finite [Finite α] {X : Set (List α)} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) : X.Finite :=
  (finite_uniformStringMatroid (α := α) K).subset fun _ hA ↦ hX.length_le hA

/-- Existence of a greedy string of length `K` in any finite string matroid of rank `K`
(`main.tex:142-148`, `main.tex:257`). -/
theorem exists_greedyString_of_finite {X : Set (List α)} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hfin : X.Finite) (f : List α → ℝ) :
    ∃ G : List α, IsGreedyString X f G K := by
  classical
  have hbuild : ∀ m ≤ K, ∃ G : List α, ∃ hGlen : G.length = m, G ∈ X ∧
      ∀ (i : Fin m) (a : α), IsFeasible X (G.take i.1) a →
        f (G.take i.1 ++ [a]) ≤ f (G.take i.1 ++ [G[i.1]'(hGlen.symm ▸ i.2)]) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], rfl, hX.nil_mem, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨G, hGlen, hGmem, hGstep⟩
      let S : Set α := {a : α | IsFeasible X G a}
      have hSne : S.Nonempty := by
        rcases hX.exists_basis with ⟨B, hBmem, hBlen⟩
        rcases hX.augment_lt hGmem hBmem (by omega) with ⟨a, _, hGa⟩
        exact ⟨a, hGa⟩
      have hSfin : S.Finite := by
        have himg : (fun a : α ↦ G ++ [a]) '' S ⊆ X := by
          rintro _ ⟨a, ha, rfl⟩
          exact ha
        have hinj : Set.InjOn (fun a : α ↦ G ++ [a]) S := by
          intro a _ b _ hab
          have := List.append_cancel_left hab
          simpa using this
        exact Set.Finite.of_finite_image (hfin.subset himg) hinj
      have hSfin_ne : hSfin.toFinset.Nonempty := by
        rcases hSne with ⟨a, ha⟩
        exact ⟨a, hSfin.mem_toFinset.mpr ha⟩
      obtain ⟨g, hgmem, hgmax⟩ :=
        Finset.exists_max_image hSfin.toFinset (fun a ↦ f (G ++ [a])) hSfin_ne
      have hgS : g ∈ S := hSfin.mem_toFinset.mp hgmem
      have hGglen : (G ++ [g]).length = m + 1 := by simp [hGlen]
      refine ⟨G ++ [g], hGglen, hgS, ?_⟩
      intro i a ha
      by_cases hi : i.1 < m
      · have htake : (G ++ [g]).take i.1 = G.take i.1 :=
          List.take_append_of_le_length (by omega)
        have hget : (G ++ [g])[i.1]'(hGglen.symm ▸ i.2) = G[i.1]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [htake, hget]
        exact hGstep ⟨i.1, hi⟩ a (by simpa [htake] using ha)
      · have heq : i.1 = m := by omega
        have htake : (G ++ [g]).take i.1 = G := by
          simp [heq, hGlen]
        have hget : (G ++ [g])[i.1]'(hGglen.symm ▸ i.2) = g := by
          simp [heq, hGlen]
        rw [htake, hget]
        exact hgmax a (hSfin.mem_toFinset.mpr (by simpa [S, htake] using ha))
  rcases hbuild K le_rfl with ⟨G, hGlen, hGmem, hGstep⟩
  exact ⟨G, ⟨hGmem, hGlen, fun i a ha ↦ hGstep ⟨i.1, i.2⟩ a ha⟩⟩

/-- Existence of an optimal string of length `K` in any finite string matroid of rank `K` for a
forward-monotone objective `f` (`main.tex:138-140`, `main.tex:257`). -/
theorem exists_optimalString_of_length_of_finite {X : Set (List α)} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hfin : X.Finite)
    {f : List α → ℝ} (hmono : IsForwardMonotoneOn f X) :
    ∃ O : List α, IsOptimalString X f O ∧ O.length = K := by
  classical
  have hne : hfin.toFinset.Nonempty := ⟨[], hfin.mem_toFinset.mpr hX.nil_mem⟩
  obtain ⟨A, hAmem', hAmax⟩ := Finset.exists_max_image hfin.toFinset f hne
  have hAmem : A ∈ X := hfin.mem_toFinset.mp hAmem'
  rcases hX.exists_extend_basis hAmem with ⟨O, hOmem, hpref, hOlen⟩
  refine ⟨O, ⟨hOmem, fun B hB ↦ (hAmax B (hfin.mem_toFinset.mpr hB)).trans
    (hmono hAmem hOmem hpref)⟩, hOlen⟩

end FiniteExistence

end Papers.arxiv_2308_15758
