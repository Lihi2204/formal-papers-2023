module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyriere, Fengxia Liu, Zhiyong
   Zheng, Zixian Gong, "Public key cryptosystems based on Iterated Functions Systems",
   arXiv:2309.05917, https://arxiv.org/abs/2309.05917. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iterated Function Systems, Separation Property, and Word-Recovery Algorithms

Formalization of Section 1 (`\label{ifs}`, Definition `\ref{separation}`, Problem 1 /
Algorithm `\ref{algo1}`, Problem 2 / Algorithm `\ref{algo2}`, and the interval example on
`main.tex:66`) of Peyriere, Liu, Zheng, and Gong, *Public key cryptosystems based on Iterated
Functions Systems* (`arXiv:2309.05917`).

## Main definitions

* `Papers.arxiv_2309_05917.ifsEval`: word action
  $\Phi_{f, w} = f_{w_1} \circ \cdots \circ f_{w_n}$ (Eq. `\ref{ifs}`, `main.tex:45`).
* `Papers.arxiv_2309_05917.HasSeparation`: the separation property relatively to
  $\mathcal{S} = (S; S_0, \dots, S_{\nu - 1})$ (Definition `\ref{separation}`, `main.tex:54-62`).
* `Papers.arxiv_2309_05917.algo1`: fixed-length word recovery (Algorithm `\ref{algo1}`,
  `main.tex:78-90`).
* `Papers.arxiv_2309_05917.algo2Fuel`: bounded-step variable-length word recovery
  (Algorithm `\ref{algo2}`, `main.tex:95-108`).
* `Papers.arxiv_2309_05917.IsNonPeriodicAt`: exact necessary and sufficient non-periodicity
  condition at a base point $x$ for Algorithm 2 to recover every word $w$ from
  $(x, \Phi_{f, w}(x))$.

## Main results

* `Papers.arxiv_2309_05917.not_hasSeparation_of_finite`: no IFS with $\nu \ge 2$ on a finite set
  satisfies the separation condition.
* `Papers.arxiv_2309_05917.algo1_eq_some_iff` and `Papers.arxiv_2309_05917.algo1_ifsEval`:
  soundness and completeness of Algorithm 1.
* `Papers.arxiv_2309_05917.algo2Fuel_ifsEval` and
  `Papers.arxiv_2309_05917.algo2Fuel_ifsEval_of_suffix_ne`: soundness of Algorithm 2 under
  non-periodicity (and under per-word suffix non-return).
* Formalization-note counterexamples and repairs for the `main.tex:66` example $(x/2, 1 - x/2)$
  on $[0, 1)$ and $(0, 1]$, the omitted $S_0$ guard in `main.tex:82,100`, and fixed-point early
  termination in Algorithm 2.
-/

public section

namespace Papers.arxiv_2309_05917

section WordEvaluation

variable {X : Type*} {ν : ℕ}

/-- Word action of an Iterated Function System `f = (f_0, ..., f_{ν - 1})` on a word
`w = w_1 ... w_n`, defined by $\Phi_{f, w} = f_{w_1} \circ f_{w_2} \circ \cdots \circ f_{w_n}$
(`main.tex:45`). -/
def ifsEval (f : Fin ν → X → X) : List (Fin ν) → X → X
  | [] => id
  | a :: w => f a ∘ ifsEval f w

@[simp]
theorem ifsEval_nil (f : Fin ν → X → X) : ifsEval f [] = id := by rfl

@[simp]
theorem ifsEval_cons (f : Fin ν → X → X) (a : Fin ν) (w : List (Fin ν)) (x : X) :
    ifsEval f (a :: w) x = f a (ifsEval f w x) := by rfl

theorem ifsEval_singleton (f : Fin ν → X → X) (a : Fin ν) (x : X) :
    ifsEval f [a] x = f a x := by rfl

/-- Composition law $\Phi_{f, u \cdot v} = \Phi_{f, u} \circ \Phi_{f, v}$. -/
theorem ifsEval_append (f : Fin ν → X → X) (u v : List (Fin ν)) (x : X) :
    ifsEval f (u ++ v) x = ifsEval f u (ifsEval f v x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, ifsEval_cons, ih]

end WordEvaluation

section SeparationProperty

variable {X : Type*} {ν : ℕ}

/-- Definition 1 (`\label{separation}`, `main.tex:54-62`): an IFS `f = (f_0, ..., f_{ν - 1})` has
the separation property relatively to $\mathcal{S} = (S; S_0, \dots, S_{\nu - 1})$ if
$S \ne \emptyset$, $S_j \subseteq S$ for every $j$, each $f_j$ restricts to a bijection from $S$
onto $S_j$, and the sets $S_j$ are pairwise disjoint. -/
structure HasSeparation (f : Fin ν → X → X) (S : Set X) (S_sub : Fin ν → Set X) : Prop where
  /-- The base domain $S$ is nonempty. -/
  nonempty : S.Nonempty
  /-- Each image piece $S_j$ is contained in $S$. -/
  subset : ∀ j : Fin ν, S_sub j ⊆ S
  /-- Each map $f_j$ restricts to a bijection from $S$ onto $S_j$. -/
  bijOn : ∀ j : Fin ν, Set.BijOn (f j) S (S_sub j)
  /-- The image pieces $S_i$ and $S_j$ are disjoint for $i \ne j$. -/
  disjoint : Pairwise (fun i j : Fin ν ↦ Disjoint (S_sub i) (S_sub j))

/-- Every word action $\Phi_{f, w}$ preserves the domain $S$. -/
theorem HasSeparation.ifsEval_mem {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) (w : List (Fin ν)) {x : X} (hx : x ∈ S) :
    ifsEval f w x ∈ S := by
  induction w with
  | nil => exact hx
  | cons a w ih =>
    exact hsep.subset a ((hsep.bijOn a).mapsTo ih)

/-- For a nonempty word `a :: w`, the image $\Phi_{f, a :: w}(x)$ lies in $S_a$. -/
theorem HasSeparation.ifsEval_cons_mem_sub {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) (a : Fin ν) (w : List (Fin ν)) {x : X} (hx : x ∈ S) :
    ifsEval f (a :: w) x ∈ S_sub a :=
  (hsep.bijOn a).mapsTo (hsep.ifsEval_mem w hx)

/-- Uniqueness of the piece index $j$ containing a point $y \in \bigcup_j S_j$. -/
theorem HasSeparation.eq_of_mem_sub {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) {i j : Fin ν} {y : X}
    (hi : y ∈ S_sub i) (hj : y ∈ S_sub j) : i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (hsep.disjoint hne) hi hj

/-- Fixed-length injectivity: under the separation property, if $\Phi_{f, w_1}(x_1) =
\Phi_{f, w_2}(x_2)$ with $|w_1| = |w_2|$ and $x_1, x_2 \in S$, then $w_1 = w_2$ and $x_1 = x_2$. -/
theorem HasSeparation.eq_of_ifsEval_eq_of_length_eq {f : Fin ν → X → X} {S : Set X}
    {S_sub : Fin ν → Set X} (hsep : HasSeparation f S S_sub) {w₁ w₂ : List (Fin ν)}
    {x₁ x₂ : X} (hlen : w₁.length = w₂.length) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (heq : ifsEval f w₁ x₁ = ifsEval f w₂ x₂) : w₁ = w₂ ∧ x₁ = x₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons a₁ u₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons a₂ u₂ =>
      have hm₁ : ifsEval f (a₁ :: u₁) x₁ ∈ S_sub a₁ := hsep.ifsEval_cons_mem_sub a₁ u₁ hx₁
      have hm₂ : ifsEval f (a₂ :: u₂) x₂ ∈ S_sub a₂ := hsep.ifsEval_cons_mem_sub a₂ u₂ hx₂
      have ha : a₁ = a₂ := hsep.eq_of_mem_sub hm₁ (heq ▸ hm₂)
      subst ha
      have hinner : ifsEval f u₁ x₁ = ifsEval f u₂ x₂ :=
        (hsep.bijOn a₁).injOn (hsep.ifsEval_mem u₁ hx₁) (hsep.ifsEval_mem u₂ hx₂) heq
      have ⟨hu, hx⟩ := ih (Nat.succ.inj hlen) hinner
      exact ⟨congrArg (a₁ :: ·) hu, hx⟩

/-- When $\nu \ge 2$, every piece $S_j$ is strictly contained in $S$. -/
theorem HasSeparation.sub_ne_self {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) (hν : 2 ≤ ν) (j : Fin ν) : S_sub j ≠ S := by
  intro heq
  obtain ⟨x, hx⟩ := hsep.nonempty
  have ⟨i, hij⟩ : ∃ i : Fin ν, i ≠ j := by
    by_cases hj0 : j = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      rw [hj0] at h
      have hval := congrArg Fin.val h
      simp only at hval
      omega
    · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
  have hmem : f i x ∈ S_sub i := (hsep.bijOn i).mapsTo hx
  have hmemS : f i x ∈ S := hsep.subset i hmem
  exact Set.disjoint_left.mp (hsep.disjoint hij) hmem (heq.symm ▸ hmemS)

/-- Under the separation property with every piece strictly contained in $S$ (in particular whenever
$\nu \ge 2$), no nonempty word acts as the identity on $S$. -/
theorem HasSeparation.exists_ifsEval_ne_of_ne_nil {f : Fin ν → X → X} {S : Set X}
    {S_sub : Fin ν → Set X} (hsep : HasSeparation f S S_sub) (hstrict : ∀ j, S_sub j ≠ S)
    {w : List (Fin ν)} (hw : w ≠ []) : ∃ x ∈ S, ifsEval f w x ≠ x := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a u =>
    have hss : S_sub a ⊂ S := lt_of_le_of_ne (hsep.subset a) (hstrict a)
    obtain ⟨y, hyS, hynot⟩ := Set.exists_of_ssubset hss
    refine ⟨y, hyS, fun heq ↦ hynot ?_⟩
    rw [← heq]
    exact hsep.ifsEval_cons_mem_sub a u hyS

/-- Under the separation property with $\nu \ge 2$, distinct words (even of different lengths)
induce distinct maps on $S$. -/
theorem HasSeparation.eq_of_eqOn_ifsEval {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) (hstrict : ∀ j, S_sub j ≠ S) {w₁ w₂ : List (Fin ν)}
    (heq : Set.EqOn (ifsEval f w₁) (ifsEval f w₂) S) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons a u =>
      obtain ⟨x, hxS, hne⟩ := hsep.exists_ifsEval_ne_of_ne_nil hstrict (List.cons_ne_nil a u)
      exact absurd (heq hxS).symm hne
  | cons a₁ u₁ ih =>
    cases w₂ with
    | nil =>
      obtain ⟨x, hxS, hne⟩ := hsep.exists_ifsEval_ne_of_ne_nil hstrict (List.cons_ne_nil a₁ u₁)
      exact absurd (heq hxS) hne
    | cons a₂ u₂ =>
      obtain ⟨x₀, hx₀⟩ := hsep.nonempty
      have hm₁ : ifsEval f (a₁ :: u₁) x₀ ∈ S_sub a₁ := hsep.ifsEval_cons_mem_sub a₁ u₁ hx₀
      have hm₂ : ifsEval f (a₂ :: u₂) x₀ ∈ S_sub a₂ := hsep.ifsEval_cons_mem_sub a₂ u₂ hx₀
      have ha : a₁ = a₂ := hsep.eq_of_mem_sub hm₁ (heq hx₀ ▸ hm₂)
      subst ha
      have hu : Set.EqOn (ifsEval f u₁) (ifsEval f u₂) S := fun x hx ↦
        (hsep.bijOn a₁).injOn (hsep.ifsEval_mem u₁ hx) (hsep.ifsEval_mem u₂ hx) (heq hx)
      exact congrArg (a₁ :: ·) (ih hu)

/-- Pigeonhole obstruction on finite ambient sets: no IFS with $\nu \ge 2$ on a finite type $X$
(such as $\mathbb{F}_p$) can satisfy the separation property. -/
theorem not_hasSeparation_of_finite [Finite X] {f : Fin ν → X → X} {S : Set X}
    {S_sub : Fin ν → Set X} (hν : 2 ≤ ν) : ¬ HasSeparation f S S_sub := by
  intro hsep
  have hfinS : S.Finite := Set.toFinite S
  let j₀ : Fin ν := ⟨0, by omega⟩
  let j₁ : Fin ν := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by
    intro h
    have hval := congrArg Fin.val h
    simp only [j₀, j₁] at hval
    omega
  have hcard₀ : (S_sub j₀).ncard = S.ncard :=
    ((hsep.bijOn j₀).ncard_eq).symm
  have hcard₁ : (S_sub j₁).ncard = S.ncard :=
    ((hsep.bijOn j₁).ncard_eq).symm
  have hunion_sub : S_sub j₀ ∪ S_sub j₁ ⊆ S :=
    Set.union_subset (hsep.subset j₀) (hsep.subset j₁)
  have hle : (S_sub j₀ ∪ S_sub j₁).ncard ≤ S.ncard :=
    Set.ncard_le_ncard hunion_sub hfinS
  have hadd : (S_sub j₀ ∪ S_sub j₁).ncard = (S_sub j₀).ncard + (S_sub j₁).ncard :=
    Set.ncard_union_eq (hsep.disjoint hne) (Set.toFinite _) (Set.toFinite _)
  have hpos : 0 < S.ncard := (Set.ncard_pos hfinS).mpr hsep.nonempty
  omega

end SeparationProperty

section Algorithms

variable {X : Type*} {ν : ℕ}

/-- Single inverse step for an IFS with pieces `S_sub`: if `y` belongs to some `S_sub j` with a
preimage in `S`, returns that index `j` together with a preimage of `y` in `S` under `f j`;
otherwise returns `none`. -/
noncomputable def ifsStep (f : Fin ν → X → X) (S : Set X) (S_sub : Fin ν → Set X) (y : X) :
    Option (Fin ν × X) := by
  classical
  exact if h : ∃ j : Fin ν, y ∈ S_sub j ∧ ∃ x ∈ S, f j x = y then
    let j := h.choose
    some (j, h.choose_spec.2.choose)
  else
    none

private theorem ifsStep_eq_some_of_mem {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) {j : Fin ν} {x : X} (hx : x ∈ S) :
    ifsStep f S S_sub (f j x) = some (j, x) := by
  classical
  have hex : ∃ i : Fin ν, f j x ∈ S_sub i ∧ ∃ z ∈ S, f i z = f j x :=
    ⟨j, (hsep.bijOn j).mapsTo hx, x, hx, rfl⟩
  simp only [ifsStep, hex, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
  have hchoose : hex.choose = j :=
    hsep.eq_of_mem_sub hex.choose_spec.1 ((hsep.bijOn j).mapsTo hx)
  refine ⟨hchoose, ?_⟩
  have hzS : hex.choose_spec.2.choose ∈ S := hex.choose_spec.2.choose_spec.1
  have hzeq : f j hex.choose_spec.2.choose = f j x := by
    have h1 := hex.choose_spec.2.choose_spec.2
    exact (congrFun (congrArg f hchoose) _).symm.trans h1
  exact (hsep.bijOn j).injOn hzS hx hzeq

private theorem ifsStep_eq_some_iff {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) {y : X} {j : Fin ν} {x : X} :
    ifsStep f S S_sub y = some (j, x) ↔ x ∈ S ∧ f j x = y := by
  constructor
  · intro hstep
    classical
    by_cases hex : ∃ i : Fin ν, y ∈ S_sub i ∧ ∃ z ∈ S, f i z = y
    · simp only [ifsStep, hex, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      exact hex.choose_spec.2.choose_spec
    · simp only [ifsStep, hex, ↓reduceDIte] at hstep
      exact absurd hstep (by simp)
  · rintro ⟨hx, rfl⟩
    exact ifsStep_eq_some_of_mem hsep hx

/-- Algorithm 1 (`\label{algo1}`, `main.tex:78-90`, with the full piece union
$\bigcup_{j = 0}^{\nu - 1} S_j$): given length `n` and point `y`, recovers the unique word `w` of
length `n` such that `y = ifsEval f w x` for some `x ∈ S`, or returns `none` ("failed"). -/
noncomputable def algo1 (f : Fin ν → X → X) (S : Set X) (S_sub : Fin ν → Set X) :
    ℕ → X → Option (List (Fin ν))
  | 0, y => by
      classical
      exact if y ∈ S then some [] else none
  | n + 1, y =>
      match ifsStep f S S_sub y with
      | none => none
      | some (j, y') => (algo1 f S S_sub n y').map (j :: ·)

/-- Soundness and completeness of Algorithm 1 (Problem 1, `main.tex:71-90`): `algo1` returns
`some w` if and only if `w` has length `n` and `y = Φ_{f, w}(x)` for some `x ∈ S`. -/
theorem algo1_eq_some_iff {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) (n : ℕ) (y : X) (w : List (Fin ν)) :
    algo1 f S S_sub n y = some w ↔ w.length = n ∧ ∃ x ∈ S, ifsEval f w x = y := by
  induction n generalizing y w with
  | zero =>
    classical
    simp only [algo1, List.length_eq_zero_iff]
    split_ifs with hy
    · constructor
      · rintro ⟨rfl⟩
        exact ⟨rfl, y, hy, rfl⟩
      · rintro ⟨rfl, _⟩
        rfl
    · constructor
      · intro h; simp at h
      · rintro ⟨rfl, x, hx, rfl⟩
        exact absurd hx hy
  | succ n ih =>
    simp only [algo1]
    cases hstep : ifsStep f S S_sub y with
    | none =>
      simp only [reduceCtorEq, false_iff, not_and, not_exists]
      intro hlen x hx heq
      cases w with
      | nil => simp at hlen
      | cons a u =>
        have hmem : ifsEval f u x ∈ S := hsep.ifsEval_mem u hx
        have hsome : ifsStep f S S_sub y = some (a, ifsEval f u x) := by
          rw [← heq]
          exact ifsStep_eq_some_of_mem hsep hmem
        rw [hstep] at hsome
        simp at hsome
    | some p =>
      rcases p with ⟨j, y'⟩
      have ⟨hy'S, hfy'⟩ : y' ∈ S ∧ f j y' = y := (ifsStep_eq_some_iff hsep).mp hstep
      simp only [Option.map_eq_some_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨hulen, x, hxS, hxu⟩ := (ih y' u).mp hu
        refine ⟨by simp [hulen], x, hxS, ?_⟩
        simp only [ifsEval_cons, hxu, hfy']
      · rintro ⟨hlen, x, hxS, hwx⟩
        cases w with
        | nil => simp at hlen
        | cons a u =>
          have huS : ifsEval f u x ∈ S := hsep.ifsEval_mem u hxS
          have hsome : ifsStep f S S_sub y = some (a, ifsEval f u x) := by
            rw [← hwx]
            exact ifsStep_eq_some_of_mem hsep huS
          rw [hstep] at hsome
          have ⟨hja, hy'u⟩ : j = a ∧ y' = ifsEval f u x := by
            simpa [Option.some.injEq, Prod.mk.injEq] using hsome
          subst hja
          refine ⟨u, (ih y' u).mpr ⟨Nat.succ.inj hlen, x, hxS, hy'u.symm⟩, rfl⟩

/-- Algorithm 1 recovers `w` from `(w.length, Φ_{f, w}(x))` for every `x ∈ S`. -/
theorem algo1_ifsEval {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) (w : List (Fin ν)) {x : X} (hx : x ∈ S) :
    algo1 f S S_sub w.length (ifsEval f w x) = some w :=
  (algo1_eq_some_iff hsep w.length (ifsEval f w x) w).mpr ⟨rfl, x, hx, rfl⟩

/-- Algorithm 1 returns `none` ("failed") if and only if no word of length `n` maps any point of
`S` to `y`. -/
theorem algo1_eq_none_iff {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) (n : ℕ) (y : X) :
    algo1 f S S_sub n y = none ↔
      ¬ ∃ w : List (Fin ν), w.length = n ∧ ∃ x ∈ S, ifsEval f w x = y := by
  cases h : algo1 f S S_sub n y with
  | none =>
    simp only [true_iff, not_exists, not_and]
    intro w hlen x hx heq
    have := (algo1_eq_some_iff hsep n y w).mpr ⟨hlen, x, hx, heq⟩
    rw [h] at this
    simp at this
  | some w =>
    simp only [reduceCtorEq, false_iff, not_not]
    exact ⟨w, (algo1_eq_some_iff hsep n y w).mp h⟩

/-- Algorithm 2 (`\label{algo2}`, `main.tex:95-108`, with the full piece union
$\bigcup_{j = 0}^{\nu - 1} S_j$) executed for at most `fuel` iterations of `while z ≠ x`. -/
noncomputable def algo2Fuel (f : Fin ν → X → X) (S : Set X) (S_sub : Fin ν → Set X) :
    ℕ → X → X → Option (List (Fin ν))
  | 0, x, z => by
      classical
      exact if z = x then some [] else none
  | fuel + 1, x, z => by
      classical
      exact if z = x then
        some []
      else
        match ifsStep f S S_sub z with
        | none => none
        | some (j, z') => (algo2Fuel f S S_sub fuel x z').map (j :: ·)

/-- Non-periodicity of an IFS `f` at a base point `x`: no nonempty word `u` maps `x` back to `x`.
This is the exact necessary and sufficient condition for Algorithm 2 to recover every word `w` from
`(x, Φ_{f, w}(x))`. -/
def IsNonPeriodicAt (f : Fin ν → X → X) (x : X) : Prop :=
  ∀ u : List (Fin ν), u ≠ [] → ifsEval f u x ≠ x

/-- If `x ∈ S` lies outside $\bigcup_j S_j$, then `f` is non-periodic at `x`. -/
theorem isNonPeriodicAt_of_not_mem_sub {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) {x : X} (hx : x ∈ S) (hnot : ∀ j : Fin ν, x ∉ S_sub j) :
    IsNonPeriodicAt f x := by
  intro u hu heq
  cases u with
  | nil => exact hu rfl
  | cons a u' =>
    have hmem : ifsEval f (a :: u') x ∈ S_sub a := hsep.ifsEval_cons_mem_sub a u' hx
    exact hnot a (heq ▸ hmem)

/-- Per-word soundness of Algorithm 2: if every nonempty suffix `u` of `w` satisfies
`Φ_{f, u}(x) ≠ x`, then `algo2Fuel` with `fuel ≥ w.length` recovers `w` exactly. -/
theorem algo2Fuel_ifsEval_of_suffix_ne {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) {x : X} (hx : x ∈ S) {w : List (Fin ν)}
    (hsuf : ∀ u : List (Fin ν), u <:+ w → u ≠ [] → ifsEval f u x ≠ x)
    {fuel : ℕ} (hfuel : w.length ≤ fuel) :
    algo2Fuel f S S_sub fuel x (ifsEval f w x) = some w := by
  induction w generalizing fuel with
  | nil =>
    cases fuel with
    | zero => classical simp [algo2Fuel]
    | succ fuel => classical simp [algo2Fuel]
  | cons a u ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hne : ifsEval f (a :: u) x ≠ x :=
        hsuf (a :: u) (List.suffix_refl _) (List.cons_ne_nil a u)
      have huS : ifsEval f u x ∈ S := hsep.ifsEval_mem u hx
      have hstep : ifsStep f S S_sub (ifsEval f (a :: u) x) = some (a, ifsEval f u x) :=
        ifsStep_eq_some_of_mem hsep huS
      have hsuf' : ∀ v : List (Fin ν), v <:+ u → v ≠ [] → ifsEval f v x ≠ x :=
        fun v hv ↦ hsuf v (hv.trans (List.suffix_cons a u))
      classical
      simp only [algo2Fuel, hne, ↓reduceIte, hstep, ih hsuf' (Nat.le_of_succ_le_succ hfuel),
        Option.map_some]

/-- Soundness of Algorithm 2 under non-periodicity at `x`: for every word `w` and `fuel ≥ w.length`,
`algo2Fuel` recovers `w` from `(x, Φ_{f, w}(x))`. -/
theorem algo2Fuel_ifsEval {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) {x : X} (hx : x ∈ S) (hnp : IsNonPeriodicAt f x)
    (w : List (Fin ν)) {fuel : ℕ} (hfuel : w.length ≤ fuel) :
    algo2Fuel f S S_sub fuel x (ifsEval f w x) = some w :=
  algo2Fuel_ifsEval_of_suffix_ne hsep hx (fun u _ hu ↦ hnp u hu) hfuel

/-- If `f` is non-periodic at `x ∈ S`, then `w ↦ Φ_{f, w}(x)` is injective on words of all
lengths. -/
theorem HasSeparation.ifsEval_injective_of_isNonPeriodicAt {f : Fin ν → X → X} {S : Set X}
    {S_sub : Fin ν → Set X} (hsep : HasSeparation f S S_sub) {x : X} (hx : x ∈ S)
    (hnp : IsNonPeriodicAt f x) : Function.Injective (fun w : List (Fin ν) ↦ ifsEval f w x) := by
  intro w₁ w₂ heq
  dsimp only at heq
  have h₁ := algo2Fuel_ifsEval hsep hx hnp w₁ (le_max_left w₁.length w₂.length)
  have h₂ := algo2Fuel_ifsEval hsep hx hnp w₂ (le_max_right w₁.length w₂.length)
  rw [heq] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Converse soundness of `algo2Fuel`: whenever `algo2Fuel` succeeds with `some w`, we have
`Φ_{f, w}(x) = z`. -/
theorem algo2Fuel_sound {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    (hsep : HasSeparation f S S_sub) {fuel : ℕ} {x z : X} {w : List (Fin ν)}
    (h : algo2Fuel f S S_sub fuel x z = some w) : ifsEval f w x = z := by
  induction fuel generalizing z w with
  | zero =>
    classical
    simp only [algo2Fuel] at h
    split_ifs at h with hzx
    cases Option.some.inj h
    simpa using hzx.symm
  | succ fuel ih =>
    classical
    simp only [algo2Fuel] at h
    split_ifs at h with hzx
    · cases Option.some.inj h
      simpa using hzx.symm
    · cases hstep : ifsStep f S S_sub z with
      | none =>
        rw [hstep] at h
        simp at h
      | some p =>
        rcases p with ⟨j, z'⟩
        rw [hstep] at h
        have ⟨_, hfz'⟩ := (ifsStep_eq_some_iff hsep).mp hstep
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨u, hu, rfl⟩
        simp only [ifsEval_cons, ih hu, hfz']

/-- Necessity of non-periodicity for Algorithm 2: if a nonempty word `u` satisfies
`Φ_{f, u}(x) = x`, then `algo2Fuel` terminates immediately on `Φ_{f, u}(x)` and returns
`some [] ≠ some u`. -/
theorem algo2Fuel_fails_of_periodic {f : Fin ν → X → X} {S : Set X} {S_sub : Fin ν → Set X}
    {x : X} {u : List (Fin ν)} (hu : u ≠ []) (hfix : ifsEval f u x = x) (fuel : ℕ) :
    algo2Fuel f S S_sub fuel x (ifsEval f u x) ≠ some u := by
  rw [hfix]
  cases fuel with
  | zero =>
    classical
    simp only [algo2Fuel, ↓reduceIte, ne_eq, Option.some.injEq]
    exact hu.symm
  | succ fuel =>
    classical
    simp only [algo2Fuel, ↓reduceIte, ne_eq, Option.some.injEq]
    exact hu.symm

end Algorithms

section FormalizationNoteSection1

/-- The Section 1 (`main.tex:66`) example IFS $(x/2, 1 - x/2)$ on $\mathbb{Q}$. -/
def introExampleIFS : Fin 2 → ℚ → ℚ
  | ⟨0, _⟩, x => x / 2
  | ⟨1, _⟩, x => 1 - x / 2

/-- Formalization Note (`main.tex:66`): the system $(x/2, 1 - x/2)$ does not satisfy Definition 1
on $[0, 1)$ for any choice of pieces $(S_0, S_1)$, because $0 \in [0, 1)$ yet
$f_1(0) = 1 \notin [0, 1)$. -/
theorem not_hasSeparation_introExample_Ico (S_sub : Fin 2 → Set ℚ) :
    ¬ HasSeparation introExampleIFS (Set.Ico (0 : ℚ) 1) S_sub := by
  intro hsep
  have h0 : (0 : ℚ) ∈ Set.Ico (0 : ℚ) 1 := ⟨le_refl 0, by norm_num⟩
  have hmem : introExampleIFS 1 0 ∈ Set.Ico (0 : ℚ) 1 :=
    hsep.subset 1 ((hsep.bijOn 1).mapsTo h0)
  have hval : introExampleIFS 1 0 = 1 := by norm_num [introExampleIFS]
  rw [hval] at hmem
  exact lt_irrefl (1 : ℚ) hmem.2

/-- Formalization Note (`main.tex:66`): the system $(x/2, 1 - x/2)$ does not satisfy Definition 1
on $(0, 1]$ for any choice of pieces $(S_0, S_1)$, because $1 \in (0, 1]$ and
$f_0(1) = 1/2 = f_1(1)$, violating pairwise disjointness. -/
theorem not_hasSeparation_introExample_Ioc (S_sub : Fin 2 → Set ℚ) :
    ¬ HasSeparation introExampleIFS (Set.Ioc (0 : ℚ) 1) S_sub := by
  intro hsep
  have h1 : (1 : ℚ) ∈ Set.Ioc (0 : ℚ) 1 := ⟨by norm_num, le_refl 1⟩
  have hm0 : introExampleIFS 0 1 ∈ S_sub 0 := (hsep.bijOn 0).mapsTo h1
  have hm1 : introExampleIFS 1 1 ∈ S_sub 1 := (hsep.bijOn 1).mapsTo h1
  have heq : introExampleIFS 0 1 = introExampleIFS 1 1 := by norm_num [introExampleIFS]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact Set.disjoint_left.mp (hsep.disjoint h01) hm0 (heq.symm ▸ hm1)

/-- Repair 1 (`main.tex:66`): $(x/2, 1 - x/2)$ satisfies Definition 1 on the open interval $(0, 1)$
with pieces $(0, 1/2)$ and $(1/2, 1)$. -/
theorem hasSeparation_introExample_Ioo :
    HasSeparation introExampleIFS (Set.Ioo (0 : ℚ) 1)
      (fun j ↦ if j = 0 then Set.Ioo (0 : ℚ) (1 / 2) else Set.Ioo (1 / 2 : ℚ) 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · intro j x hx
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ioo] at hx ⊢
      constructor <;> linarith
    · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioo] at hx ⊢
      constructor <;> linarith
  · intro j
    fin_cases j
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ioo, introExampleIFS] at hx ⊢
        constructor <;> linarith
      · simp only [introExampleIFS] at hxy
        linarith
      · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ioo] at hy
        exact ⟨2 * y, ⟨by linarith, by linarith⟩, by simp only [introExampleIFS]; ring⟩
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioo, introExampleIFS] at hx ⊢
        constructor <;> linarith
      · simp only [introExampleIFS] at hxy
        linarith
      · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioo] at hy
        exact ⟨2 * (1 - y), ⟨by linarith, by linarith⟩, by simp only [introExampleIFS]; ring⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      intro x hx0 hx1
      simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioo] at hx0 hx1
      linarith
    · rw [Set.disjoint_left]
      intro x hx1 hx0
      simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioo] at hx0 hx1
      linarith
    · exact absurd rfl hij

/-- The orientation-preserving binary IFS $(x/2, (x + 1)/2)$ on $\mathbb{Q}$. -/
def binaryHalfIFS : Fin 2 → ℚ → ℚ
  | ⟨0, _⟩, x => x / 2
  | ⟨1, _⟩, x => (x + 1) / 2

/-- Repair 2a (`main.tex:66`): $(x/2, (x + 1)/2)$ satisfies Definition 1 on $[0, 1)$. -/
theorem hasSeparation_binaryHalf_Ico :
    HasSeparation binaryHalfIFS (Set.Ico (0 : ℚ) 1)
      (fun j ↦ if j = 0 then Set.Ico (0 : ℚ) (1 / 2) else Set.Ico (1 / 2 : ℚ) 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨0, le_refl 0, by norm_num⟩, ?_, ?_, ?_⟩
  · intro j x hx
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ico] at hx ⊢
      constructor <;> linarith
    · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx ⊢
      constructor <;> linarith
  · intro j
    fin_cases j
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ico, binaryHalfIFS] at hx ⊢
        constructor <;> linarith
      · simp only [binaryHalfIFS] at hxy
        linarith
      · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ico] at hy
        exact ⟨2 * y, ⟨by linarith, by linarith⟩, by simp only [binaryHalfIFS]; ring⟩
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico, binaryHalfIFS] at hx ⊢
        constructor <;> linarith
      · simp only [binaryHalfIFS] at hxy
        linarith
      · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hy
        exact ⟨2 * y - 1, ⟨by linarith, by linarith⟩, by simp only [binaryHalfIFS]; ring⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      intro x hx0 hx1
      simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx0 hx1
      linarith
    · rw [Set.disjoint_left]
      intro x hx1 hx0
      simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx0 hx1
      linarith
    · exact absurd rfl hij

/-- Repair 2b (`main.tex:66`): $(x/2, (x + 1)/2)$ also satisfies Definition 1 on $(0, 1]$. -/
theorem hasSeparation_binaryHalf_Ioc :
    HasSeparation binaryHalfIFS (Set.Ioc (0 : ℚ) 1)
      (fun j ↦ if j = 0 then Set.Ioc (0 : ℚ) (1 / 2) else Set.Ioc (1 / 2 : ℚ) 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨1, by norm_num, le_refl 1⟩, ?_, ?_, ?_⟩
  · intro j x hx
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ioc] at hx ⊢
      constructor <;> linarith
    · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioc] at hx ⊢
      constructor <;> linarith
  · intro j
    fin_cases j
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ioc, binaryHalfIFS] at hx ⊢
        constructor <;> linarith
      · simp only [binaryHalfIFS] at hxy
        linarith
      · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ioc] at hy
        exact ⟨2 * y, ⟨by linarith, by linarith⟩, by simp only [binaryHalfIFS]; ring⟩
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioc, binaryHalfIFS] at hx ⊢
        constructor <;> linarith
      · simp only [binaryHalfIFS] at hxy
        linarith
      · simp only [Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioc] at hy
        exact ⟨2 * y - 1, ⟨by linarith, by linarith⟩, by simp only [binaryHalfIFS]; ring⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      intro x hx0 hx1
      simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioc] at hx0 hx1
      linarith
    · rw [Set.disjoint_left]
      intro x hx1 hx0
      simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ioc] at hx0 hx1
      linarith
    · exact absurd rfl hij

/-- Formalization Note (`main.tex:82,100`): the literal membership guard
$y \notin S_1 \cup \cdots \cup S_{\nu - 1}$ in Algorithms 1 and 2 omits the $j = 0$ piece $S_0$,
rejecting every valid image $y = f_0(x)$ of a word starting with letter $0$. -/
theorem literal_algo_guard_omits_zero {X : Type*} {ν : ℕ} {f : Fin ν → X → X}
    {S : Set X} {S_sub : Fin ν → Set X} (hsep : HasSeparation f S S_sub) (hν : 0 < ν)
    {x : X} (hx : x ∈ S) :
    ¬ ∃ j : Fin ν, 0 < j.val ∧ f ⟨0, hν⟩ x ∈ S_sub j := by
  rintro ⟨j, hjpos, hmem⟩
  have hmem0 : f ⟨0, hν⟩ x ∈ S_sub ⟨0, hν⟩ := (hsep.bijOn ⟨0, hν⟩).mapsTo hx
  have hne : (⟨0, hν⟩ : Fin ν) ≠ j := fun h ↦ by
    have := congrArg Fin.val h
    simp only at this
    omega
  exact Set.disjoint_left.mp (hsep.disjoint hne) hmem0 hmem

/-- Non-vacuity witness for Section 1: on `binaryHalfIFS` over $[0, 1)$, Algorithm 1 recovers
`[0, 1, 0]` and Algorithm 2 fails at the fixed point `x = 0` for `w = [0]`. -/
theorem section1_nonvacuity_and_fixedPoint_witness :
    algo1 binaryHalfIFS (Set.Ico (0 : ℚ) 1)
      (fun j ↦ if j = 0 then Set.Ico (0 : ℚ) (1 / 2) else Set.Ico (1 / 2 : ℚ) 1) 3
      (ifsEval binaryHalfIFS [0, 1, 0] (1 / 3)) = some [0, 1, 0] ∧
    algo2Fuel binaryHalfIFS (Set.Ico (0 : ℚ) 1)
      (fun j ↦ if j = 0 then Set.Ico (0 : ℚ) (1 / 2) else Set.Ico (1 / 2 : ℚ) 1) 10 0
      (ifsEval binaryHalfIFS [0] 0) ≠ some [0] := by
  refine ⟨?_, ?_⟩
  · exact algo1_ifsEval hasSeparation_binaryHalf_Ico [0, 1, 0] ⟨by norm_num, by norm_num⟩
  · exact algo2Fuel_fails_of_periodic (List.cons_ne_nil 0 []) (by norm_num [ifsEval, binaryHalfIFS])
      10

end FormalizationNoteSection1

end Papers.arxiv_2309_05917
