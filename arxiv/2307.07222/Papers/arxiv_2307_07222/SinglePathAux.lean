module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PaperLib.Topology.JordanCurve.PlanarGraph.Models

/-!
# Auxiliary Detour Labeling Along a Known Directed Path (Section 4.1)

This module formalizes Section 4.1 (*An auxiliary procedure*, `main.tex` lines 363--401) and its
symmetric variant from Section 4.2 (`main.tex` line 430):

## Main definitions

* `Papers.arxiv_2307_07222.IsStrictlyLaminar`: a strictly laminar family of intervals on `[0, L)`.
* `Papers.arxiv_2307_07222.nestedChain` and `Papers.arxiv_2307_07222.laminarQuery`: the
  $O(\log L)$-size nested detour label and pure-list query procedure recovering the largest interval
  containing `b` and excluding `f`.
* `Papers.arxiv_2307_07222.AvoidPrefixReach`, `Papers.arxiv_2307_07222.IsDetour`, and
  `Papers.arxiv_2307_07222.hpDigraph`: the detour graph $H_P$ of Section 4.1 (`main.tex` L367).
* `Papers.arxiv_2307_07222.AvoidGeReach`, `Papers.arxiv_2307_07222.IsDetourRev`, and
  `Papers.arxiv_2307_07222.hpDigraphRev`: the repaired variant $H_P^{\mathrm{rev}}$ for $b < f$
  avoiding vertices $\ge f$ (`main.tex` L430, repairing "before $v$" to "after $u$").

## Main results

* `Papers.arxiv_2307_07222.claim_HP`: Claim 2 (`\label{claim:HP}`, `main.tex` L369--375) —
  equality of the first vertex $p > f$ reachable from $b$ avoiding $\le f$ in $G$ and in $H_P$.
* `Papers.arxiv_2307_07222.claim_detour_noncrossing`: Claim 3 (`main.tex` L380--385) —
  detours in $H_P$ do not cross (in fact form a strictly laminar family).
* `Papers.arxiv_2307_07222.auxQuery_correct`: full correctness and $O(\log L)$ size bound for
  the Section 4.1 auxiliary labeling procedure (`main.tex` L389--400).
* `Papers.arxiv_2307_07222.auxRevQuery_correct`: full correctness and $O(\log L)$ size bound for
  the repaired Section 4.2 auxiliary variant (`main.tex` L430).
* `Papers.arxiv_2307_07222.counterexample_literal_L430`: concrete 4-vertex planar digraph
  witnessing that the literal phrasing "does not touch $P$ before $v$" at `main.tex` L430 allows
  spurious detours visiting vertices after $f$, motivating the repair to "after $u$".

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

section LaminarIntervals

/-- Length (number of path edges) of an interval `[d.1, d.2]`. -/
@[expose] def intervalSize (d : ℕ × ℕ) : ℕ :=
  d.2 - d.1

/-- Boolean test for whether index `x` lies in `[d.1, d.2]`. -/
@[expose] def intervalContains (d : ℕ × ℕ) (x : ℕ) : Bool :=
  decide (d.1 ≤ x ∧ x ≤ d.2)

lemma intervalContains_eq_true_iff {d : ℕ × ℕ} {x : ℕ} :
    intervalContains d x = true ↔ d.1 ≤ x ∧ x ≤ d.2 := by
  simp [intervalContains]

/-- A finite family `D` of intervals `[v, u]` with `v < u < L` is strictly laminar if any two
intervals are either nested or completely vertex-disjoint. -/
def IsStrictlyLaminar (D : Finset (ℕ × ℕ)) (L : ℕ) : Prop :=
  (∀ d ∈ D, d.1 < d.2 ∧ d.2 < L) ∧
  (∀ d₁ ∈ D, ∀ d₂ ∈ D,
    (d₁.1 ≤ d₂.1 ∧ d₂.2 ≤ d₁.2) ∨ (d₂.1 ≤ d₁.1 ∧ d₁.2 ≤ d₂.2) ∨
      d₁.2 < d₂.1 ∨ d₂.2 < d₁.1)

lemma IsStrictlyLaminar.bounds {D : Finset (ℕ × ℕ)} {L : ℕ} (h : IsStrictlyLaminar D L)
    {d : ℕ × ℕ} (hd : d ∈ D) : d.1 < d.2 ∧ d.2 < L :=
  h.1 d hd

/-- Containment relation on closed intervals `[a.1, a.2] ⊆ [b.1, b.2]`. -/
def IntervalSub (a b : ℕ × ℕ) : Prop :=
  b.1 ≤ a.1 ∧ a.2 ≤ b.2

lemma intervalSub_refl (a : ℕ × ℕ) : IntervalSub a a := ⟨le_rfl, le_rfl⟩

lemma intervalSub_trans {a b c : ℕ × ℕ} (h1 : IntervalSub a b) (h2 : IntervalSub b c) :
    IntervalSub a c :=
  ⟨le_trans h2.1 h1.1, le_trans h1.2 h2.2⟩

lemma intervalSub_antisymm {a b : ℕ × ℕ} (h1 : IntervalSub a b) (h2 : IntervalSub b a) :
    a = b := by
  ext
  · exact le_antisymm h2.1 h1.1
  · exact le_antisymm h1.2 h2.2

lemma intervalSize_le_of_sub {a b : ℕ × ℕ} (h : IntervalSub a b) :
    intervalSize a ≤ intervalSize b := by
  simp only [intervalSize]; have := h.1; have := h.2; omega

lemma intervalSize_lt_of_ssub {a b : ℕ × ℕ} (h : IntervalSub a b) (hne : a ≠ b)
    (ha : a.1 < a.2) : intervalSize a < intervalSize b := by
  simp only [intervalSize]
  have h1 := h.1
  have h2 := h.2
  have hne' : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra hall
    push Not at hall
    exact hne (Prod.ext hall.1 hall.2)
  omega

/-- Two intervals in a strictly laminar family that share a common point `x` are nested. -/
lemma nested_of_mem_both {D : Finset (ℕ × ℕ)} {L : ℕ} (hL : IsStrictlyLaminar D L)
    {d₁ d₂ : ℕ × ℕ} (h₁ : d₁ ∈ D) (h₂ : d₂ ∈ D) {x : ℕ}
    (hx₁ : d₁.1 ≤ x ∧ x ≤ d₁.2) (hx₂ : d₂.1 ≤ x ∧ x ≤ d₂.2) :
    IntervalSub d₂ d₁ ∨ IntervalSub d₁ d₂ := by
  rcases hL.2 d₁ h₁ d₂ h₂ with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · omega
  · omega

/-- If two intervals in a strictly laminar family share a common point `x` and `size d₁ ≤ size d₂`,
then `d₁ ⊆ d₂`. -/
lemma intervalSub_of_size_le_of_mem_both {D : Finset (ℕ × ℕ)} {L : ℕ} (hL : IsStrictlyLaminar D L)
    {d₁ d₂ : ℕ × ℕ} (h₁ : d₁ ∈ D) (h₂ : d₂ ∈ D) {x : ℕ}
    (hx₁ : d₁.1 ≤ x ∧ x ≤ d₁.2) (hx₂ : d₂.1 ≤ x ∧ x ≤ d₂.2)
    (hsz : intervalSize d₁ ≤ intervalSize d₂) : IntervalSub d₁ d₂ := by
  rcases nested_of_mem_both hL h₁ h₂ hx₁ hx₂ with h21 | h12
  · by_cases heq : d₁ = d₂
    · rw [heq]; exact intervalSub_refl _
    · have hlt := intervalSize_lt_of_ssub h21 (Ne.symm heq) (hL.1 d₂ h₂).1
      omega
  · exact h12

/-- Noncomputable selector of an interval of maximum `intervalSize` in a finite set `S`. -/
noncomputable def maxInterval (S : Finset (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  if h : S.Nonempty then
    some (Finset.exists_max_image S intervalSize h).choose
  else
    none

lemma maxInterval_eq_none_iff {S : Finset (ℕ × ℕ)} : maxInterval S = none ↔ S = ∅ := by
  classical
  simp only [maxInterval]
  split_ifs with h
  · exact ⟨fun h' ↦ by simp at h', fun he ↦ (h.ne_empty he).elim⟩
  · exact ⟨fun _ ↦ Finset.not_nonempty_iff_eq_empty.mp h, fun _ ↦ rfl⟩

lemma maxInterval_mem {S : Finset (ℕ × ℕ)} {d : ℕ × ℕ} (h : maxInterval S = some d) : d ∈ S := by
  classical
  by_cases hne : S.Nonempty
  · simp only [maxInterval, hne, ↓reduceDIte, Option.some.injEq] at h
    rw [← h]
    exact (Finset.exists_max_image S intervalSize hne).choose_spec.1
  · simp [maxInterval, hne] at h

lemma maxInterval_ge {S : Finset (ℕ × ℕ)} {d : ℕ × ℕ} (h : maxInterval S = some d)
    {d' : ℕ × ℕ} (hd' : d' ∈ S) : intervalSize d' ≤ intervalSize d := by
  classical
  have hne : S.Nonempty := ⟨d', hd'⟩
  simp only [maxInterval, hne, ↓reduceDIte, Option.some.injEq] at h
  rw [← h]
  exact (Finset.exists_max_image S intervalSize hne).choose_spec.2 d' hd'

lemma maxInterval_isSome_of_nonempty {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    ∃ d, maxInterval S = some d ∧ d ∈ S ∧ ∀ d' ∈ S, intervalSize d' ≤ intervalSize d := by
  cases hm : maxInterval S with
  | none => exact (h.ne_empty (maxInterval_eq_none_iff.mp hm)).elim
  | some d => exact ⟨d, rfl, maxInterval_mem hm, fun d' hd' ↦ maxInterval_ge hm hd'⟩

/-- Recursive helper building the nested detour chain `(d^x_1, d̂^x_1), (d^x_2, d̂^x_2), ...`
from `cur = d^x_i`. -/
noncomputable def nestedChainFrom (D : Finset (ℕ × ℕ)) (x : ℕ) :
    ℕ → ℕ × ℕ → List ((ℕ × ℕ) × Option (ℕ × ℕ))
  | 0, cur =>
    let dhat := maxInterval (D.filter fun d ↦
      cur.1 ≤ d.1 ∧ d.2 ≤ cur.2 ∧ d ≠ cur ∧ ¬ (d.1 ≤ x ∧ x ≤ d.2))
    [(cur, dhat)]
  | fuel + 1, cur =>
    let dhat := maxInterval (D.filter fun d ↦
      cur.1 ≤ d.1 ∧ d.2 ≤ cur.2 ∧ d ≠ cur ∧ ¬ (d.1 ≤ x ∧ x ≤ d.2))
    let next := maxInterval (D.filter fun d ↦
      d.1 ≤ x ∧ x ≤ d.2 ∧ 2 * intervalSize d ≤ intervalSize cur)
    match next with
    | none => [(cur, dhat)]
    | some nxt => (cur, dhat) :: nestedChainFrom D x fuel nxt

/-- The $O(\log L)$-size nested detour label of vertex `x` for a strictly laminar interval family
`D` on `[0, L)`. -/
noncomputable def nestedChain (D : Finset (ℕ × ℕ)) (L x : ℕ) :
    List ((ℕ × ℕ) × Option (ℕ × ℕ)) :=
  match maxInterval (D.filter fun d ↦ d.1 ≤ x ∧ x ≤ d.2) with
  | none => []
  | some d1 => nestedChainFrom D x (Nat.log 2 L) d1

lemma length_nestedChainFrom_le (D : Finset (ℕ × ℕ)) (x fuel : ℕ) (cur : ℕ × ℕ) :
    (nestedChainFrom D x fuel cur).length ≤ fuel + 1 := by
  induction fuel generalizing cur with
  | zero => simp [nestedChainFrom]
  | succ k ih =>
    simp only [nestedChainFrom]
    split
    · simp
    · rename_i nxt _
      simp only [List.length_cons]
      have := ih nxt
      omega

/-- Every vertex's nested detour label has at most `Nat.log 2 L + 1` entries. -/
theorem length_nestedChain_le (D : Finset (ℕ × ℕ)) (L x : ℕ) :
    (nestedChain D L x).length ≤ Nat.log 2 L + 1 := by
  classical
  simp only [nestedChain]
  split
  · simp
  · exact length_nestedChainFrom_le D x (Nat.log 2 L) _

/-- Pure-list candidate choice: among two optional intervals, pick the one with larger
`intervalSize`. -/
@[expose] def chooseLargerInterval (a b : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some d1, some d2 => if intervalSize d2 > intervalSize d1 then some d2 else some d1

/-- Pure-list query for the largest interval in `D` containing `b` and excluding `f`, using only
the nested detour chains `cb` of `b` and `cf` of `f`. -/
@[expose] def laminarQuery (cb cf : List ((ℕ × ℕ) × Option (ℕ × ℕ))) (b f : ℕ) : Option (ℕ × ℕ) :=
  let cands := cb.map Prod.fst ++ cf.filterMap Prod.snd
  let valid := cands.filter fun d ↦ intervalContains d b && !intervalContains d f
  valid.foldl (fun acc d ↦ chooseLargerInterval acc (some d)) none

private lemma foldl_chooseLarger_spec (l : List (ℕ × ℕ)) (acc : Option (ℕ × ℕ)) :
    (∀ d, l.foldl (fun a x ↦ chooseLargerInterval a (some x)) acc = some d →
      (acc = some d ∨ d ∈ l) ∧
      (∀ a, acc = some a → intervalSize a ≤ intervalSize d) ∧
      (∀ x ∈ l, intervalSize x ≤ intervalSize d)) ∧
    (l.foldl (fun a x ↦ chooseLargerInterval a (some x)) acc = none → acc = none ∧ l = []) := by
  induction l generalizing acc with
  | nil =>
    constructor
    · intro d hd
      simp only [List.foldl_nil] at hd
      refine ⟨Or.inl hd, fun a ha ↦ by rw [ha] at hd; rw [Option.some.inj hd], fun _ hx ↦ by
        simp at hx⟩
    · intro h; exact ⟨by simpa using h, rfl⟩
  | cons y tl ih =>
    constructor
    · intro d hd
      rw [List.foldl_cons] at hd
      have ⟨hmem, hacc, htl⟩ := (ih (chooseLargerInterval acc (some y))).1 d hd
      cases acc with
      | none =>
        simp only [chooseLargerInterval] at hmem hacc
        refine ⟨?_, fun _ ha ↦ by simp at ha, fun x hx ↦ ?_⟩
        · rcases hmem with h1 | h2
          · right; rw [← Option.some.inj h1]; exact List.mem_cons_self ..
          · right; exact List.mem_cons_of_mem _ h2
        · rcases List.mem_cons.mp hx with hxy | hx'
          · rw [hxy]; exact hacc y rfl
          · exact htl x hx'
      | some a =>
        simp only [chooseLargerInterval] at hmem hacc
        split_ifs at hmem hacc with hgt
        · refine ⟨?_, fun a' ha' ↦ ?_, fun x hx ↦ ?_⟩
          · rcases hmem with h1 | h2
            · right; rw [← Option.some.inj h1]; exact List.mem_cons_self ..
            · right; exact List.mem_cons_of_mem _ h2
          · have haeq := Option.some.inj ha'
            subst haeq
            exact le_trans (Nat.le_of_lt hgt) (hacc y rfl)
          · rcases List.mem_cons.mp hx with hxy | hx'
            · rw [hxy]; exact hacc y rfl
            · exact htl x hx'
        · refine ⟨?_, fun a' ha' ↦ ?_, fun x hx ↦ ?_⟩
          · rcases hmem with h1 | h2
            · left; exact h1
            · right; exact List.mem_cons_of_mem _ h2
          · have haeq := Option.some.inj ha'
            subst haeq
            exact hacc a rfl
          · rcases List.mem_cons.mp hx with hxy | hx'
            · rw [hxy]; exact le_trans (by omega : intervalSize y ≤ intervalSize a) (hacc a rfl)
            · exact htl x hx'
    · intro h
      rw [List.foldl_cons] at h
      have ⟨h1, _⟩ := (ih (chooseLargerInterval acc (some y))).2 h
      cases acc with
      | none => simp [chooseLargerInterval] at h1
      | some a =>
        simp only [chooseLargerInterval] at h1
        split_ifs at h1

private lemma nestedChainFrom_mem_D {D : Finset (ℕ × ℕ)} {x fuel : ℕ} {cur : ℕ × ℕ}
    (hcur : cur ∈ D) :
    (∀ p ∈ nestedChainFrom D x fuel cur, p.1 ∈ D ∧
      (∀ d', p.2 = some d' → d' ∈ D)) := by
  classical
  induction fuel generalizing cur with
  | zero =>
    intro p hp
    simp only [nestedChainFrom, List.mem_singleton] at hp
    subst hp
    refine ⟨hcur, fun d' hd' ↦ (Finset.mem_filter.mp (maxInterval_mem hd')).1⟩
  | succ k ih =>
    intro p hp
    simp only [nestedChainFrom] at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hcur, fun d' hd' ↦ (Finset.mem_filter.mp (maxInterval_mem hd')).1⟩
    · rename_i nxt hnxt
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨hcur, fun d' hd' ↦ (Finset.mem_filter.mp (maxInterval_mem hd')).1⟩
      · exact ih (Finset.mem_filter.mp (maxInterval_mem hnxt)).1 p htl

lemma nestedChain_mem_D {D : Finset (ℕ × ℕ)} {L x : ℕ} :
    ∀ p ∈ nestedChain D L x, p.1 ∈ D ∧ (∀ d', p.2 = some d' → d' ∈ D) := by
  classical
  simp only [nestedChain]
  split
  · intro p hp; simp at hp
  · rename_i d1 hd1
    exact nestedChainFrom_mem_D (Finset.mem_filter.mp (maxInterval_mem hd1)).1

/-- Key fuel-sufficiency invariant: if `intervalSize cur < 2 ^ (fuel + 1)`, then every step of
`nestedChainFrom` reaches all the way down until no `≤ cur/2` interval containing `x` exists,
and if `cur` is shared by `b` and `f`, we either descend to a smaller shared interval or recover
the largest interval `d*` containing `b` and excluding `f`. -/
private lemma nestedChainFrom_finds_target {D : Finset (ℕ × ℕ)} {L : ℕ} (hL : IsStrictlyLaminar D L)
    {b f fuel : ℕ} {cur dstar : ℕ × ℕ}
    (hcurD : cur ∈ D)
    (hcur_b : cur.1 ≤ b ∧ b ≤ cur.2) (hcur_f : cur.1 ≤ f ∧ f ≤ cur.2)
    (hfuel : intervalSize cur < 2 ^ (fuel + 1))
    (hdstarD : dstar ∈ D)
    (hdstar_b : dstar.1 ≤ b ∧ b ≤ dstar.2)
    (hdstar_nf : ¬ (dstar.1 ≤ f ∧ f ≤ dstar.2))
    (hdstar_max : ∀ d ∈ D, d.1 ≤ b ∧ b ≤ d.2 → ¬ (d.1 ≤ f ∧ f ≤ d.2) →
      intervalSize d ≤ intervalSize dstar) :
    dstar ∈ (nestedChainFrom D b fuel cur).map Prod.fst ∨
      dstar ∈ (nestedChainFrom D f fuel cur).filterMap Prod.snd := by
  classical
  -- First, `dstar` is strictly contained in `cur`
  have hdstar_sub : IntervalSub dstar cur := by
    rcases nested_of_mem_both hL hdstarD hcurD hdstar_b hcur_b with h1 | h2
    · exfalso; exact hdstar_nf ⟨le_trans h1.1 hcur_f.1, le_trans hcur_f.2 h1.2⟩
    · exact h2
  have hdstar_ne : dstar ≠ cur := fun h ↦ hdstar_nf (h ▸ hcur_f)
  have hdstar_sz_lt : intervalSize dstar < intervalSize cur :=
    intervalSize_lt_of_ssub hdstar_sub hdstar_ne (hL.1 dstar hdstarD).1
  induction fuel generalizing cur with
  | zero =>
    -- `intervalSize cur < 2^1 = 2`, while `1 ≤ intervalSize dstar < intervalSize cur`, impossible!
    have hpos : 1 ≤ intervalSize dstar := by
      have := (hL.1 dstar hdstarD).1; simp [intervalSize]; omega
    omega
  | succ k ih =>
    -- Check whether `2 * intervalSize dstar > intervalSize cur` or `≤ intervalSize cur`
    by_cases hbig : intervalSize cur < 2 * intervalSize dstar
    · -- Case 2B: `|d*| > |cur| / 2`, so `d* = d̂^f_j`!
      right
      let S_hat := D.filter fun d ↦
        cur.1 ≤ d.1 ∧ d.2 ≤ cur.2 ∧ d ≠ cur ∧ ¬ (d.1 ≤ f ∧ f ≤ d.2)
      have hdstar_mem : dstar ∈ S_hat :=
        Finset.mem_filter.mpr ⟨hdstarD, hdstar_sub.1, hdstar_sub.2, hdstar_ne, hdstar_nf⟩
      obtain ⟨dhat, hdhat_eq, hdhat_mem, hdhat_ge⟩ :=
        maxInterval_isSome_of_nonempty ⟨dstar, hdstar_mem⟩
      have hdhat_spec := Finset.mem_filter.mp hdhat_mem
      have hdhat_D : dhat ∈ D := hdhat_spec.1
      have hdhat_sub : IntervalSub dhat cur := ⟨hdhat_spec.2.1, hdhat_spec.2.2.1⟩
      have hdhat_nf : ¬ (dhat.1 ≤ f ∧ f ≤ dhat.2) := hdhat_spec.2.2.2.2
      have hsz_ge : intervalSize dstar ≤ intervalSize dhat := hdhat_ge dstar hdstar_mem
      have hdhat_eq_dstar : dhat = dstar := by
        rcases hL.2 dhat hdhat_D dstar hdstarD with h1 | h2 | h3 | h4
        · -- `dstar ⊆ dhat`, so `b ∈ dhat` and `f ∉ dhat`
          have hb_hat : dhat.1 ≤ b ∧ b ≤ dhat.2 :=
            ⟨le_trans h1.1 hdstar_b.1, le_trans hdstar_b.2 h1.2⟩
          have hle := hdstar_max dhat hdhat_D hb_hat hdhat_nf
          by_contra hne
          have hlt := intervalSize_lt_of_ssub h1 (Ne.symm hne) (hL.1 dstar hdstarD).1
          omega
        · -- `dhat ⊆ dstar`
          by_contra hne
          have hlt := intervalSize_lt_of_ssub h2 hne (hL.1 dhat hdhat_D).1
          omega
        · -- `dhat.2 < dstar.1`: disjoint inside `cur`, so `size dhat + size dstar ≤ size cur`!
          simp only [intervalSize] at hbig hsz_ge
          have := hdhat_sub.1; have := hdstar_sub.2
          omega
        · -- `dstar.2 < dhat.1`: disjoint inside `cur`, so `size dstar + size dhat ≤ size cur`!
          simp only [intervalSize] at hbig hsz_ge
          have := hdstar_sub.1; have := hdhat_sub.2
          omega
      rw [← hdhat_eq_dstar]
      have hhat_simp : maxInterval {d ∈ D | cur.1 ≤ d.1 ∧ d.2 ≤ cur.2 ∧ d ≠ cur ∧
          ¬(d.1 ≤ f ∧ f ≤ d.2)} = some dhat := hdhat_eq
      simp only [nestedChainFrom]
      split
      · simp only [List.filterMap_cons, List.filterMap_nil, hhat_simp, List.mem_singleton]
      · simp only [List.filterMap_cons, hhat_simp, List.mem_cons, true_or]
    · -- Case 2A: `2 * |d*| ≤ |cur|`, so `d^b_{i+1}` exists and contains `d*`!
      have hhalf : 2 * intervalSize dstar ≤ intervalSize cur := by omega
      let Sb := D.filter fun d ↦ d.1 ≤ b ∧ b ≤ d.2 ∧ 2 * intervalSize d ≤ intervalSize cur
      have hdstar_Sb : dstar ∈ Sb := Finset.mem_filter.mpr ⟨hdstarD, hdstar_b.1, hdstar_b.2, hhalf⟩
      obtain ⟨nxt_b, hnxt_b_eq, hnxt_b_mem, hnxt_b_ge⟩ :=
        maxInterval_isSome_of_nonempty ⟨dstar, hdstar_Sb⟩
      have hnxt_b_spec := Finset.mem_filter.mp hnxt_b_mem
      have hnxt_b_D : nxt_b ∈ D := hnxt_b_spec.1
      have hnxt_b_b : nxt_b.1 ≤ b ∧ b ≤ nxt_b.2 := ⟨hnxt_b_spec.2.1, hnxt_b_spec.2.2.1⟩
      have hnxt_b_half : 2 * intervalSize nxt_b ≤ intervalSize cur := hnxt_b_spec.2.2.2
      by_cases hf_in : nxt_b.1 ≤ f ∧ f ≤ nxt_b.2
      · -- `nxt_b` ALSO contains `f`, so `nxt_f = nxt_b` and we recurse with `cur := nxt_b`!
        let Sf := D.filter fun d ↦ d.1 ≤ f ∧ f ≤ d.2 ∧ 2 * intervalSize d ≤ intervalSize cur
        have hnxt_b_Sf : nxt_b ∈ Sf :=
          Finset.mem_filter.mpr ⟨hnxt_b_D, hf_in.1, hf_in.2, hnxt_b_half⟩
        obtain ⟨nxt_f, hnxt_f_eq, hnxt_f_mem, hnxt_f_ge⟩ :=
          maxInterval_isSome_of_nonempty ⟨nxt_b, hnxt_b_Sf⟩
        have hnxt_f_spec := Finset.mem_filter.mp hnxt_f_mem
        have hnxt_f_D : nxt_f ∈ D := hnxt_f_spec.1
        have hnxt_f_f : nxt_f.1 ≤ f ∧ f ≤ nxt_f.2 := ⟨hnxt_f_spec.2.1, hnxt_f_spec.2.2.1⟩
        have hnxt_f_half : 2 * intervalSize nxt_f ≤ intervalSize cur := hnxt_f_spec.2.2.2
        have hbf_sub : IntervalSub nxt_b nxt_f :=
          intervalSub_of_size_le_of_mem_both hL hnxt_b_D hnxt_f_D hf_in hnxt_f_f
            (hnxt_f_ge nxt_b hnxt_b_Sf)
        have hnxt_f_b : nxt_f.1 ≤ b ∧ b ≤ nxt_f.2 :=
          ⟨le_trans hbf_sub.1 hnxt_b_b.1, le_trans hnxt_b_b.2 hbf_sub.2⟩
        have hnxt_f_Sb : nxt_f ∈ Sb :=
          Finset.mem_filter.mpr ⟨hnxt_f_D, hnxt_f_b.1, hnxt_f_b.2, hnxt_f_half⟩
        have hfb_sub : IntervalSub nxt_f nxt_b :=
          intervalSub_of_size_le_of_mem_both hL hnxt_f_D hnxt_b_D hnxt_f_b hnxt_b_b
            (hnxt_b_ge nxt_f hnxt_f_Sb)
        have hnxt_eq : nxt_f = nxt_b := intervalSub_antisymm hfb_sub hbf_sub
        have hfuel' : intervalSize nxt_b < 2 ^ (k + 1) := by
          have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
          omega
        have hdstar_sub' : IntervalSub dstar nxt_b :=
          intervalSub_of_size_le_of_mem_both hL hdstarD hnxt_b_D hdstar_b hnxt_b_b
            (hnxt_b_ge dstar hdstar_Sb)
        have hdstar_ne' : dstar ≠ nxt_b := fun h ↦ hdstar_nf (h ▸ hf_in)
        have hdstar_sz_lt' : intervalSize dstar < intervalSize nxt_b :=
          intervalSize_lt_of_ssub hdstar_sub' hdstar_ne' (hL.1 dstar hdstarD).1
        have hrec := ih hnxt_b_D hnxt_b_b hf_in hfuel' hdstar_sub' hdstar_ne' hdstar_sz_lt'
        rcases hrec with hleft | hright
        · left
          simp only [nestedChainFrom]
          change dstar ∈ (match maxInterval Sb with
            | none => _ | some nxt => (cur, _) :: nestedChainFrom D b k nxt).map Prod.fst
          rw [hnxt_b_eq]
          exact List.mem_cons_of_mem _ hleft
        · right
          simp only [nestedChainFrom]
          change dstar ∈ (match maxInterval Sf with
            | none => _ | some nxt => (cur, _) :: nestedChainFrom D f k nxt).filterMap Prod.snd
          rw [hnxt_f_eq, hnxt_eq]
          simp only [List.filterMap_cons]
          cases maxInterval (D.filter fun d ↦
              cur.1 ≤ d.1 ∧ d.2 ≤ cur.2 ∧ d ≠ cur ∧ ¬ (d.1 ≤ f ∧ f ≤ d.2)) with
          | none => exact hright
          | some _ => exact List.mem_cons_of_mem _ hright
      · -- `nxt_b` does NOT contain `f`, so `nxt_b = d*` and `d*` is in `b`'s chain!
        left
        have hle1 : intervalSize dstar ≤ intervalSize nxt_b := hnxt_b_ge dstar hdstar_Sb
        have hle2 : intervalSize nxt_b ≤ intervalSize dstar :=
          hdstar_max nxt_b hnxt_b_D hnxt_b_b hf_in
        have hsub1 := intervalSub_of_size_le_of_mem_both hL hdstarD hnxt_b_D hdstar_b hnxt_b_b hle1
        have hsub2 := intervalSub_of_size_le_of_mem_both hL hnxt_b_D hdstarD hnxt_b_b hdstar_b hle2
        have heq : nxt_b = dstar := intervalSub_antisymm hsub2 hsub1
        simp only [nestedChainFrom]
        change dstar ∈ (match maxInterval Sb with
          | none => _ | some nxt => (cur, _) :: nestedChainFrom D b k nxt).map Prod.fst
        rw [hnxt_b_eq, heq]
        apply List.mem_cons_of_mem
        cases k with
        | zero => simp [nestedChainFrom]
        | succ k' =>
          simp only [nestedChainFrom]
          split <;> simp

/-- **Correctness of the nested laminar interval query (`main.tex` L389--400)**:
given a strictly laminar family `D` on `[0, L)`, `laminarQuery (nestedChain D L b)
(nestedChain D L f) b f` returns `some d*` iff there exists an interval in `D` containing `b` and
excluding `f`, and `d*` is the unique largest such interval. -/
theorem laminarQuery_spec {D : Finset (ℕ × ℕ)} {L : ℕ} (hL : IsStrictlyLaminar D L) (b f : ℕ) :
    (∀ d, laminarQuery (nestedChain D L b) (nestedChain D L f) b f = some d →
      d ∈ D ∧ (d.1 ≤ b ∧ b ≤ d.2) ∧ ¬ (d.1 ≤ f ∧ f ≤ d.2) ∧
      ∀ d' ∈ D, d'.1 ≤ b ∧ b ≤ d'.2 → ¬ (d'.1 ≤ f ∧ f ≤ d'.2) →
        IntervalSub d' d) ∧
    (laminarQuery (nestedChain D L b) (nestedChain D L f) b f = none →
      ∀ d ∈ D, d.1 ≤ b ∧ b ≤ d.2 → d.1 ≤ f ∧ f ≤ d.2) := by
  classical
  set cb := nestedChain D L b
  set cf := nestedChain D L f
  set cands := cb.map Prod.fst ++ cf.filterMap Prod.snd
  set valid := cands.filter fun d ↦ intervalContains d b && !intervalContains d f
  have hcand_D : ∀ d ∈ cands, d ∈ D := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
      exact (nestedChain_mem_D p hp).1
    · rcases List.mem_filterMap.mp h2 with ⟨p, hp, hp2⟩
      exact (nestedChain_mem_D p hp).2 d hp2
  have hvalid_props : ∀ d ∈ valid, d ∈ D ∧ (d.1 ≤ b ∧ b ≤ d.2) ∧ ¬ (d.1 ≤ f ∧ f ≤ d.2) := by
    intro d hd
    have hfl := List.mem_filter.mp hd
    have hbool := Bool.and_eq_true_iff.mp hfl.2
    refine ⟨hcand_D d hfl.1, intervalContains_eq_true_iff.mp hbool.1, ?_⟩
    intro hf
    have : intervalContains d f = true := intervalContains_eq_true_iff.mpr hf
    simp [this] at hbool
  -- Key claim: if any interval in `D` contains `b` and avoids `f`, then the largest such `dstar`
  -- lies in `valid`!
  have hex_in_valid : ∀ d₀ ∈ D, (d₀.1 ≤ b ∧ b ≤ d₀.2) → ¬ (d₀.1 ≤ f ∧ f ≤ d₀.2) →
      ∃ dstar ∈ valid, ∀ d' ∈ D, (d'.1 ≤ b ∧ b ≤ d'.2) → ¬ (d'.1 ≤ f ∧ f ≤ d'.2) →
        intervalSize d' ≤ intervalSize dstar := by
    intro d₀ hd₀ hb₀ hnf₀
    let T := D.filter fun d ↦ d.1 ≤ b ∧ b ≤ d.2 ∧ ¬ (d.1 ≤ f ∧ f ≤ d.2)
    have hTne : T.Nonempty := ⟨d₀, Finset.mem_filter.mpr ⟨hd₀, hb₀.1, hb₀.2, hnf₀⟩⟩
    obtain ⟨dstar, _, hdstar_mem, hdstar_max'⟩ := maxInterval_isSome_of_nonempty hTne
    have hdstar_spec := Finset.mem_filter.mp hdstar_mem
    have hdstarD : dstar ∈ D := hdstar_spec.1
    have hdstar_b : dstar.1 ≤ b ∧ b ≤ dstar.2 := ⟨hdstar_spec.2.1, hdstar_spec.2.2.1⟩
    have hdstar_nf : ¬ (dstar.1 ≤ f ∧ f ≤ dstar.2) := hdstar_spec.2.2.2
    have hdstar_max : ∀ d ∈ D, (d.1 ≤ b ∧ b ≤ d.2) → ¬ (d.1 ≤ f ∧ f ≤ d.2) →
        intervalSize d ≤ intervalSize dstar := fun d hd hb hnf ↦
      hdstar_max' d (Finset.mem_filter.mpr ⟨hd, hb.1, hb.2, hnf⟩)
    refine ⟨dstar, ?_, hdstar_max⟩
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · -- Show `dstar ∈ cands`
      let Sb1 := D.filter fun d ↦ d.1 ≤ b ∧ b ≤ d.2
      have hdstar_Sb1 : dstar ∈ Sb1 := Finset.mem_filter.mpr ⟨hdstarD, hdstar_b.1, hdstar_b.2⟩
      obtain ⟨db1, hdb1_eq, hdb1_mem, hdb1_ge⟩ :=
        maxInterval_isSome_of_nonempty ⟨dstar, hdstar_Sb1⟩
      have hdb1_spec := Finset.mem_filter.mp hdb1_mem
      have hdb1_D : db1 ∈ D := hdb1_spec.1
      have hdb1_b : db1.1 ≤ b ∧ b ≤ db1.2 := ⟨hdb1_spec.2.1, hdb1_spec.2.2⟩
      have hcb_eq : cb = nestedChainFrom D b (Nat.log 2 L) db1 := by
        simp only [cb, nestedChain]
        change (match maxInterval Sb1 with | none => [] | some d1 => _) = _
        rw [hdb1_eq]
      by_cases hf_db1 : db1.1 ≤ f ∧ f ≤ db1.2
      · -- `db1` contains both `b` and `f`, so `df1 = db1`!
        let Sf1 := D.filter fun d ↦ d.1 ≤ f ∧ f ≤ d.2
        have hdb1_Sf1 : db1 ∈ Sf1 := Finset.mem_filter.mpr ⟨hdb1_D, hf_db1.1, hf_db1.2⟩
        obtain ⟨df1, hdf1_eq, hdf1_mem, hdf1_ge⟩ :=
          maxInterval_isSome_of_nonempty ⟨db1, hdb1_Sf1⟩
        have hdf1_spec := Finset.mem_filter.mp hdf1_mem
        have hdf1_D : df1 ∈ D := hdf1_spec.1
        have hdf1_f : df1.1 ≤ f ∧ f ≤ df1.2 := ⟨hdf1_spec.2.1, hdf1_spec.2.2⟩
        have hsub_bf := intervalSub_of_size_le_of_mem_both hL hdb1_D hdf1_D hf_db1 hdf1_f
          (hdf1_ge db1 hdb1_Sf1)
        have hdf1_b : df1.1 ≤ b ∧ b ≤ df1.2 :=
          ⟨le_trans hsub_bf.1 hdb1_b.1, le_trans hdb1_b.2 hsub_bf.2⟩
        have hdf1_Sb1 : df1 ∈ Sb1 := Finset.mem_filter.mpr ⟨hdf1_D, hdf1_b.1, hdf1_b.2⟩
        have hsub_fb := intervalSub_of_size_le_of_mem_both hL hdf1_D hdb1_D hdf1_b hdb1_b
          (hdb1_ge df1 hdf1_Sb1)
        have hdf1_eq_db1 : df1 = db1 := intervalSub_antisymm hsub_fb hsub_bf
        have hcf_eq : cf = nestedChainFrom D f (Nat.log 2 L) db1 := by
          simp only [cf, nestedChain]
          change (match maxInterval Sf1 with | none => [] | some d1 => _) = _
          rw [hdf1_eq, hdf1_eq_db1]
        have hLpos : 0 < L := by have := (hL.1 db1 hdb1_D).2; omega
        have hfuel : intervalSize db1 < 2 ^ (Nat.log 2 L + 1) := by
          have h1 : intervalSize db1 < L := by
            have := (hL.1 db1 hdb1_D).2; simp [intervalSize]; omega
          exact lt_trans h1 (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L)
        have hres := nestedChainFrom_finds_target hL hdb1_D hdb1_b hf_db1 hfuel
          hdstarD hdstar_b hdstar_nf hdstar_max
        rw [List.mem_append, hcb_eq, hcf_eq]
        exact hres
      · -- `db1` does not contain `f`, so `db1 = dstar`, which is the head of `cb`!
        have hle1 : intervalSize dstar ≤ intervalSize db1 := hdb1_ge dstar hdstar_Sb1
        have hle2 : intervalSize db1 ≤ intervalSize dstar := hdstar_max db1 hdb1_D hdb1_b hf_db1
        have h1 := intervalSub_of_size_le_of_mem_both hL hdstarD hdb1_D hdstar_b hdb1_b hle1
        have h2 := intervalSub_of_size_le_of_mem_both hL hdb1_D hdstarD hdb1_b hdstar_b hle2
        have heq : db1 = dstar := intervalSub_antisymm h2 h1
        rw [List.mem_append]
        left
        rw [hcb_eq, heq]
        cases Nat.log 2 L with
        | zero => simp [nestedChainFrom]
        | succ k' =>
          simp only [nestedChainFrom]
          split <;> simp
    · simp [intervalContains_eq_true_iff.mpr hdstar_b,
        Bool.eq_false_iff.mpr (mt intervalContains_eq_true_iff.mp hdstar_nf)]
  -- Conclude both parts from `foldl_chooseLarger_spec` and `hex_in_valid`
  constructor
  · intro d hd
    have ⟨hmem, _, hge⟩ := (foldl_chooseLarger_spec valid none).1 d hd
    have hd_valid : d ∈ valid := by
      rcases hmem with h1 | h2
      · simp at h1
      · exact h2
    obtain ⟨hdD, hdb, hdnf⟩ := hvalid_props d hd_valid
    refine ⟨hdD, hdb, hdnf, fun d' hd'D hd'b hd'nf ↦ ?_⟩
    obtain ⟨dstar, hdstar_valid, hdstar_max⟩ := hex_in_valid d' hd'D hd'b hd'nf
    have hsz : intervalSize d' ≤ intervalSize d :=
      le_trans (hdstar_max d' hd'D hd'b hd'nf) (hge dstar hdstar_valid)
    exact intervalSub_of_size_le_of_mem_both hL hd'D hdD hd'b hdb hsz
  · intro hnone d hdD hdb
    by_contra hdnf
    obtain ⟨dstar, hdstar_valid, _⟩ := hex_in_valid d hdD hdb hdnf
    have ⟨_, hnil⟩ := (foldl_chooseLarger_spec valid none).2 hnone
    rw [hnil] at hdstar_valid
    simp at hdstar_valid

end LaminarIntervals

section ForwardAuxiliary

variable {V : Type*}

/-- Reachability from `u` to `v` in `G` avoiding all vertices `P[i]` with `i < k`. -/
def AvoidPrefixReach (G : Digraph V) (P : DirectedPath G) (k : ℕ) (u v : V) : Prop :=
  ReachableIn G {w | ∀ i, ∀ hi : i < P.verts.length, i < k → P.verts[i]'hi ≠ w} u v

lemma avoidPrefixReach_iff {G : Digraph V} {P : DirectedPath G} {k : ℕ} {u v : V} :
    AvoidPrefixReach G P k u v ↔
      ReachableIn G {w | ∀ i, ∀ hi : i < P.verts.length, i < k → P.verts[i]'hi ≠ w} u v :=
  Iff.rfl

lemma avoidPrefixReach_mono {G : Digraph V} {P : DirectedPath G} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {u v : V} (h : AvoidPrefixReach G P k₂ u v) : AvoidPrefixReach G P k₁ u v := by
  unfold AvoidPrefixReach at h ⊢
  refine h.mono_set ?_
  intro _ hw i hi hik
  exact hw i hi (lt_of_lt_of_le hik hk)

lemma avoidPrefixReach_subpath {G : Digraph V} {P : DirectedPath G} {k i j : ℕ}
    (hki : k ≤ i) (hij : i ≤ j) (hj : j < P.verts.length) :
    AvoidPrefixReach G P k (P.verts[i]'(Nat.lt_of_le_of_lt hij hj)) (P.verts[j]'hj) := by
  refine P.reachableIn_of_le hij hj (fun m hm him _ r hr hrk heq ↦ ?_)
  have hinj := List.nodup_iff_injective_getElem.mp P.nodup
  have hfin : (⟨r, hr⟩ : Fin P.verts.length) = ⟨m, hm⟩ := hinj heq
  have : r = m := congrArg Fin.val hfin
  omega

/-- A detour `(u, v)` in `H_P` (Section 4.1, `main.tex` L367): `v < u` on `P`, `u` reaches `v`
without touching `P` before `v`, and no `w > u` has such a path. -/
def IsDetour (G : Digraph V) (P : DirectedPath G) (u v : ℕ) : Prop :=
  ∃ (hv : v < P.verts.length) (hu : u < P.verts.length),
    v < u ∧
    AvoidPrefixReach G P v (P.verts[u]'hu) (P.verts[v]'hv) ∧
    ∀ w, ∀ hw : w < P.verts.length, u < w → ¬ AvoidPrefixReach G P v (P.verts[w]'hw) (P.verts[v]'hv)

/-- The auxiliary detour graph $H_P$ on the vertices of $P$ (`main.tex` L367). -/
def hpDigraph (G : Digraph V) (P : DirectedPath G) : Digraph (Fin P.verts.length) where
  Adj a b := a.val + 1 = b.val ∨ IsDetour G P a.val b.val

/-- Forward reachability along `P` inside `hpDigraph G P` avoiding indices `≤ fi`. -/
private lemma hpDigraph_forward {G : Digraph V} {P : DirectedPath G} {fi a b : ℕ}
    (hfa : fi < a) (hab : a ≤ b) (hb : b < P.verts.length) :
    ReachableIn (hpDigraph G P) {x | fi < x.val} ⟨a, Nat.lt_of_le_of_lt hab hb⟩ ⟨b, hb⟩ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; exact reachableIn_refl hfa
  | succ b ih =>
    by_cases hab' : a ≤ b
    · have h1 := ih hab' (Nat.lt_of_succ_lt hb)
      have hadj : (hpDigraph G P).Adj ⟨b, Nat.lt_of_succ_lt hb⟩ ⟨b + 1, hb⟩ := Or.inl rfl
      exact h1.trans (reachableIn_single (S := {x | fi < x.val}) (by dsimp; omega) (by dsimp; omega)
        hadj)
    · have heq : a = b + 1 := by omega
      subst heq; exact reachableIn_refl hfa

/-- **Claim 2 (`\label{claim:HP}`, `main.tex` L369--375)**: for any `f < b` on `P`, the first vertex
`p > f` reachable from `b` avoiding all vertices `≤ f` of `P` is the same in `G` and in `H_P`. -/
theorem claim_HP {G : Digraph V} {P : DirectedPath G} {fi bi pi : ℕ}
    (hfb : fi < bi) (hbi : bi < P.verts.length) (hfp : fi < pi) (hpi : pi < P.verts.length) :
    (AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[pi]'hpi) ∧
      ∀ q, ∀ hq : q < P.verts.length, fi < q →
        AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[q]'hq) → pi ≤ q) ↔
    (ReachableIn (hpDigraph G P) {x | fi < x.val} ⟨bi, hbi⟩ ⟨pi, hpi⟩ ∧
      ∀ q, ∀ hq : q < P.verts.length, fi < q →
        ReachableIn (hpDigraph G P) {x | fi < x.val} ⟨bi, hbi⟩ ⟨q, hq⟩ → pi ≤ q) := by
  classical
  -- Helper: any walk in `hpDigraph G P` staying `> fi` translates to a walk in `G` avoiding `≤ fi`
  have hHP_to_G : ∀ a b : Fin P.verts.length,
      ReachableIn (hpDigraph G P) {x | fi < x.val} a b →
      AvoidPrefixReach G P (fi + 1) (P.verts[a.val]'a.isLt) (P.verts[b.val]'b.isLt) := by
    intro a b hwalk
    refine hwalk.induction
      (motive := fun x _ ↦
        AvoidPrefixReach G P (fi + 1) (P.verts[a.val]'a.isLt) (P.verts[x.val]'x.isLt))
      (fun ha ↦ avoidPrefixReach_subpath (by dsimp at ha; omega) le_rfl a.isLt)
      (fun {c d} hc hd _ hadj ih ↦ ?_)
    have hstep : AvoidPrefixReach G P (fi + 1)
        (P.verts[c.val]'c.isLt) (P.verts[d.val]'d.isLt) := by
      rcases hadj with hnext | ⟨hv, hu, _, hreach, _⟩
      · exact avoidPrefixReach_subpath (by dsimp at hc; omega) (by omega) d.isLt
      · exact avoidPrefixReach_mono (by dsimp at hd; omega : fi + 1 ≤ d.val) hreach
    exact ih.trans hstep
  -- Helper: the minimum `p > fi` reachable in `G` avoiding `≤ fi` is also reachable in `H_P`
  have hG_min_to_HP : ∀ p, ∀ hp : p < P.verts.length, fi < p →
      AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[p]'hp) →
      (∀ q, ∀ hq : q < P.verts.length, fi < q →
        AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[q]'hq) → p ≤ q) →
      ReachableIn (hpDigraph G P) {x | fi < x.val} ⟨bi, hbi⟩ ⟨p, hp⟩ := by
    intro p hp hfp' hr hmin
    have hpb : p ≤ bi := hmin bi hbi hfb (avoidPrefixReach_subpath (by omega) le_rfl hbi)
    by_cases heq : p = bi
    · subst heq; exact reachableIn_refl hfb
    · have hpltb : p < bi := by omega
      -- Every vertex of the `bi`-to-`p` path in `G` avoids all `P[q]` with `q < p`!
      have hreach_p : AvoidPrefixReach G P p (P.verts[bi]'hbi) (P.verts[p]'hp) := by
        rw [AvoidPrefixReach, reachableIn_iff_exists_list] at hr ⊢
        rcases hr with ⟨l, hch, hh, hl, hS⟩
        refine ⟨l, hch, hh, hl, fun v hv q hq hqp heq_v ↦ ?_⟩
        by_cases hqf : q < fi + 1
        · exact hS v hv q hq hqf heq_v
        · have hfq : fi < q := by omega
          obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hv
          have hbq : AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[q]'hq) := by
            rw [AvoidPrefixReach, reachableIn_iff_exists_list]
            refine ⟨l.take (k + 1), ?_, ?_, ?_, fun w hw ↦ hS w (List.mem_of_mem_take hw)⟩
            · rw [List.isChain_iff_getElem] at hch ⊢
              intro m hm
              simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk)] at hm
              simp only [List.getElem_take]
              exact hch m (by omega)
            · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
            · have hlen : (l.take (k + 1)).length = k + 1 := by
                rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
              rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
                List.getElem?_eq_getElem (by omega : k < (l.take (k + 1)).length),
                List.getElem_take, hlk, heq_v]
          have := hmin q hq hfq hbq
          omega
      -- Choose the maximum `u < L` with `AvoidPrefixReach G P p P[u] P[p]`
      let U := (Finset.range P.verts.length).filter fun w ↦
        ∃ hw : w < P.verts.length, AvoidPrefixReach G P p (P.verts[w]'hw) (P.verts[p]'hp)
      have hbi_U : bi ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbi, hbi, hreach_p⟩
      let u := U.max' ⟨bi, hbi_U⟩
      have hu_mem := Finset.mem_filter.mp (Finset.max'_mem U ⟨bi, hbi_U⟩)
      obtain ⟨hu_lt, hu_reach⟩ := hu_mem.2
      have hbu : bi ≤ u := Finset.le_max' U bi hbi_U
      have hdet : IsDetour G P u p := by
        refine ⟨hp, hu_lt, by omega, hu_reach, fun w hw hwu hrw ↦ ?_⟩
        have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hw, hrw⟩
        have := Finset.le_max' U w hwU
        omega
      have hfwd := hpDigraph_forward hfb hbu hu_lt
      have hadj : (hpDigraph G P).Adj ⟨u, hu_lt⟩ ⟨p, hp⟩ := Or.inr hdet
      exact hfwd.trans (reachableIn_single (S := {x | fi < x.val}) (by dsimp; omega)
        (by dsimp; omega) hadj)
  constructor
  · rintro ⟨hr, hmin⟩
    refine ⟨hG_min_to_HP pi hpi hfp hr hmin, fun q hq hfq hqHP ↦ hmin q hq hfq (hHP_to_G _ _ hqHP)⟩
  · rintro ⟨hHP, hminHP⟩
    refine ⟨hHP_to_G _ _ hHP, fun q hq hfq hrq ↦ ?_⟩
    -- Take the minimum `p0 > fi` reachable from `bi` in `G` avoiding `≤ fi`
    have hex : ∃ m, ∃ hm : m < P.verts.length, fi < m ∧
        AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[m]'hm) :=
      ⟨q, hq, hfq, hrq⟩
    let p0 := Nat.find hex
    obtain ⟨hp0_lt, hp0_gt, hp0_r⟩ := Nat.find_spec hex
    have hp0_min : ∀ r, ∀ hr : r < P.verts.length, fi < r →
        AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[r]'hr) → p0 ≤ r :=
      fun r hr hfr hrr ↦ Nat.find_min' hex ⟨hr, hfr, hrr⟩
    have hp0_HP := hG_min_to_HP p0 hp0_lt hp0_gt hp0_r hp0_min
    have hpi_le_p0 : pi ≤ p0 := hminHP p0 hp0_lt hp0_gt hp0_HP
    have hp0_le_q : p0 ≤ q := hp0_min q hq hfq hrq
    exact le_trans hpi_le_p0 hp0_le_q

/-- Strong non-crossing property of detours in `H_P`: if `(u, v)` and `(w, x)` are detours, then
`¬ (v < x ∧ x ≤ u ∧ u < w)`. -/
lemma detour_not_touch_cross {G : Digraph V} {P : DirectedPath G} {u v w x : ℕ}
    (h1 : IsDetour G P u v) (h2 : IsDetour G P w x) : ¬ (v < x ∧ x ≤ u ∧ u < w) := by
  rintro ⟨hvx, hxu, huw⟩
  obtain ⟨hv, hu, _, h_uv, hmax_uv⟩ := h1
  obtain ⟨hx, hw, _, h_wx, _⟩ := h2
  have h1' : AvoidPrefixReach G P v (P.verts[w]'hw) (P.verts[x]'hx) :=
    avoidPrefixReach_mono (Nat.le_of_lt hvx) h_wx
  have h2' : AvoidPrefixReach G P v (P.verts[x]'hx) (P.verts[u]'hu) :=
    avoidPrefixReach_subpath (Nat.le_of_lt hvx) hxu hu
  have h_wv : AvoidPrefixReach G P v (P.verts[w]'hw) (P.verts[v]'hv) :=
    (h1'.trans h2').trans h_uv
  exact hmax_uv w hw huw h_wv

/-- **Claim 3 (`main.tex` L380--385)**: if there is a detour `(u, v)` in $H_P$, then there is no
detour `(w, x)` in $H_P$ with $v < x < u < w$. -/
theorem claim_detour_noncrossing {G : Digraph V} {P : DirectedPath G} {u v w x : ℕ}
    (h1 : IsDetour G P u v) (h2 : IsDetour G P w x) : ¬ (v < x ∧ x < u ∧ u < w) :=
  fun ⟨hvx, hxu, huw⟩ ↦ detour_not_touch_cross h1 h2 ⟨hvx, Nat.le_of_lt hxu, huw⟩

/-- Two detours with the same left endpoint `v` must be identical. -/
lemma detour_eq_of_snd_eq {G : Digraph V} {P : DirectedPath G} {u₁ u₂ v : ℕ}
    (h1 : IsDetour G P u₁ v) (h2 : IsDetour G P u₂ v) : u₁ = u₂ := by
  by_contra hne
  rcases Nat.lt_or_gt.mp hne with hlt | hgt
  · exact h1.2.2.2.2 u₂ h2.2.1 hlt h2.2.2.2.1
  · exact h2.2.2.2.2 u₁ h1.2.1 hgt h1.2.2.2.1

/-- The finite set of detour intervals `(v, u)` (ordered left-to-right, `v < u`) of `H_P`. -/
noncomputable def detourIntervals (G : Digraph V) (P : DirectedPath G) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range P.verts.length) ×ˢ (Finset.range P.verts.length)).filter
    fun d ↦ IsDetour G P d.2 d.1

lemma mem_detourIntervals_iff {G : Digraph V} {P : DirectedPath G} {d : ℕ × ℕ} :
    d ∈ detourIntervals G P ↔ IsDetour G P d.2 d.1 := by
  classical
  simp only [detourIntervals, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h
  exact ⟨h.1, h.2.1⟩

/-- The detour intervals of `H_P` form a strictly laminar family on `[0, P.verts.length)`. -/
theorem isStrictlyLaminar_detourIntervals (G : Digraph V) (P : DirectedPath G) :
    IsStrictlyLaminar (detourIntervals G P) P.verts.length := by
  refine ⟨fun d hd ↦ ?_, fun d₁ h₁ d₂ h₂ ↦ ?_⟩
  · have h := mem_detourIntervals_iff.mp hd
    exact ⟨h.2.2.1, h.2.1⟩
  · have hd1 := mem_detourIntervals_iff.mp h₁
    have hd2 := mem_detourIntervals_iff.mp h₂
    by_cases hlt1 : d₁.1 < d₂.1
    · by_cases hle : d₂.2 ≤ d₁.2
      · exact Or.inl ⟨Nat.le_of_lt hlt1, hle⟩
      · have hgt : d₁.2 < d₂.2 := by omega
        by_cases hdisj : d₁.2 < d₂.1
        · exact Or.inr (Or.inr (Or.inl hdisj))
        · exfalso; exact detour_not_touch_cross hd1 hd2 ⟨hlt1, by omega, hgt⟩
    · by_cases hlt2 : d₂.1 < d₁.1
      · by_cases hle : d₁.2 ≤ d₂.2
        · exact Or.inr (Or.inl ⟨Nat.le_of_lt hlt2, hle⟩)
        · have hgt : d₂.2 < d₁.2 := by omega
          by_cases hdisj : d₂.2 < d₁.1
          · exact Or.inr (Or.inr (Or.inr hdisj))
          · exfalso; exact detour_not_touch_cross hd2 hd1 ⟨hlt2, by omega, hgt⟩
      · have heq1 : d₁.1 = d₂.1 := by omega
        have heq2 : d₁.2 = d₂.2 := detour_eq_of_snd_eq hd1 (heq1 ▸ hd2)
        exact Or.inl ⟨by omega, by omega⟩

/-- Auxiliary Section 4.1 label for vertex at index `x` on `P`: stores `x` and its nested detour
chain of length `≤ Nat.log 2 P.verts.length + 1`. -/
noncomputable def auxLabel (G : Digraph V) (P : DirectedPath G) (x : ℕ) :
    ℕ × List ((ℕ × ℕ) × Option (ℕ × ℕ)) :=
  (x, nestedChain (detourIntervals G P) P.verts.length x)

lemma auxLabel_eq (G : Digraph V) (P : DirectedPath G) (x : ℕ) :
    auxLabel G P x = (x, nestedChain (detourIntervals G P) P.verts.length x) := by rfl

/-- Pure-data Section 4.1 query given the labels of `b` and `f` (`f < b`): returns the index of
the first vertex `p > f` reachable from `b` avoiding `≤ f`. -/
@[expose] def auxQuery (lb lf : ℕ × List ((ℕ × ℕ) × Option (ℕ × ℕ))) : ℕ :=
  match laminarQuery lb.2 lf.2 lb.1 lf.1 with
  | none => lb.1
  | some d => min d.1 lb.1

/-- **Correctness of the Section 4.1 auxiliary labeling procedure (`main.tex` L389--400)**:
given `f < b` on `P`, `auxQuery (auxLabel G P b) (auxLabel G P f)` returns the exact index
`p ∈ (f, b]` of the first vertex `> f` reachable from `b` avoiding all vertices `≤ f`. -/
theorem auxQuery_correct {G : Digraph V} {P : DirectedPath G} {fi bi : ℕ}
    (hfb : fi < bi) (hbi : bi < P.verts.length) :
    let pi := auxQuery (auxLabel G P bi) (auxLabel G P fi)
    ∃ hpi : pi < P.verts.length,
      fi < pi ∧ pi ≤ bi ∧
      AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[pi]'hpi) ∧
      ∀ q, ∀ hq : q < P.verts.length, fi < q →
        AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[q]'hq) → pi ≤ q := by
  classical
  have hlam := isStrictlyLaminar_detourIntervals G P
  have ⟨hspec_some, hspec_none⟩ := laminarQuery_spec hlam bi fi
  -- Find the true minimum `p0 > fi` reachable from `bi` avoiding `≤ fi`
  have hex : ∃ m, ∃ hm : m < P.verts.length, fi < m ∧
      AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[m]'hm) :=
    ⟨bi, hbi, hfb, avoidPrefixReach_subpath (by omega) le_rfl hbi⟩
  let p0 := Nat.find hex
  obtain ⟨hp0_lt, hp0_gt, hp0_r⟩ := Nat.find_spec hex
  have hp0_min : ∀ q, ∀ hq : q < P.verts.length, fi < q →
      AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[q]'hq) → p0 ≤ q :=
    fun q hq hfq hrq ↦ Nat.find_min' hex ⟨hq, hfq, hrq⟩
  have hp0_le_bi : p0 ≤ bi := hp0_min bi hbi hfb (avoidPrefixReach_subpath (by omega) le_rfl hbi)
  -- Helper: any detour `(u, v)` with `fi < v ≤ bi ≤ u` witnesses reachability of `v` from `bi`
  have hdet_reach : ∀ d, ∀ hd : d ∈ detourIntervals G P, (d.1 ≤ bi ∧ bi ≤ d.2) →
      ¬ (d.1 ≤ fi ∧ fi ≤ d.2) →
      fi < d.1 ∧ AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi)
        (P.verts[d.1]'(lt_trans (hlam.1 d hd).1 (hlam.1 d hd).2)) := by
    intro d hd hdb hdnf
    have hdet := mem_detourIntervals_iff.mp hd
    have hfd : fi < d.1 := by omega
    refine ⟨hfd, ?_⟩
    have hfwd := avoidPrefixReach_subpath (by omega : fi + 1 ≤ bi) hdb.2 hdet.2.1
    exact hfwd.trans (avoidPrefixReach_mono (by omega : fi + 1 ≤ d.1) hdet.2.2.2.1)
  -- Show `auxQuery = p0`!
  suffices hpi_eq : auxQuery (auxLabel G P bi) (auxLabel G P fi) = p0 by
    have hget_eq : P.verts[auxQuery (auxLabel G P bi) (auxLabel G P fi)]'(hpi_eq ▸ hp0_lt) =
        P.verts[p0]'hp0_lt := by
      congr 1
    exact ⟨hpi_eq ▸ hp0_lt, hpi_eq ▸ hp0_gt, hpi_eq ▸ hp0_le_bi,
      hget_eq.symm ▸ hp0_r, fun q hq hfq hrq ↦ hpi_eq.symm ▸ hp0_min q hq hfq hrq⟩
  simp only [auxQuery, auxLabel]
  cases hq : laminarQuery (nestedChain (detourIntervals G P) P.verts.length bi)
      (nestedChain (detourIntervals G P) P.verts.length fi) bi fi with
  | none =>
    dsimp only
    -- No detour contains `bi` and excludes `fi`, so `p0 = bi`
    by_contra hne
    have hp0_lt_bi : p0 < bi := by omega
    -- As in Claim 2, `p0 < bi` produces a detour `(u, p0)` with `u ≥ bi`!
    have hreach_p0 : AvoidPrefixReach G P p0 (P.verts[bi]'hbi) (P.verts[p0]'hp0_lt) := by
      rw [AvoidPrefixReach, reachableIn_iff_exists_list] at hp0_r ⊢
      rcases hp0_r with ⟨l, hch, hh, hl, hS⟩
      refine ⟨l, hch, hh, hl, fun v hv q hq' hqp heq_v ↦ ?_⟩
      by_cases hqf : q < fi + 1
      · exact hS v hv q hq' hqf heq_v
      · obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hv
        have hbq : AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[q]'hq') := by
          rw [AvoidPrefixReach, reachableIn_iff_exists_list]
          refine ⟨l.take (k + 1), ?_, ?_, ?_, fun w hw ↦ hS w (List.mem_of_mem_take hw)⟩
          · rw [List.isChain_iff_getElem] at hch ⊢
            intro m hm
            simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk)] at hm
            simp only [List.getElem_take]
            exact hch m (by omega)
          · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
          · have hlen : (l.take (k + 1)).length = k + 1 := by
              rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
            rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
              List.getElem?_eq_getElem (by omega : k < (l.take (k + 1)).length),
              List.getElem_take, hlk, heq_v]
        have := hp0_min q hq' (by omega) hbq
        omega
    let U := (Finset.range P.verts.length).filter fun w ↦
      ∃ hw : w < P.verts.length, AvoidPrefixReach G P p0 (P.verts[w]'hw) (P.verts[p0]'hp0_lt)
    have hbi_U : bi ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbi, hbi, hreach_p0⟩
    let u := U.max' ⟨bi, hbi_U⟩
    have hu_mem := Finset.mem_filter.mp (Finset.max'_mem U ⟨bi, hbi_U⟩)
    obtain ⟨hu_lt, hu_reach⟩ := hu_mem.2
    have hbu : bi ≤ u := Finset.le_max' U bi hbi_U
    have hdet : IsDetour G P u p0 := by
      refine ⟨hp0_lt, hu_lt, by omega, hu_reach, fun w hw hwu hrw ↦ ?_⟩
      have := Finset.le_max' U w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hw, hrw⟩)
      omega
    have hmemD : (p0, u) ∈ detourIntervals G P := mem_detourIntervals_iff.mpr hdet
    have hf_in := hspec_none hq (p0, u) hmemD ⟨Nat.le_of_lt hp0_lt_bi, hbu⟩
    omega
  | some d =>
    dsimp only
    obtain ⟨hdD, hdb, hdnf, hd_max⟩ := hspec_some d hq
    have ⟨hfd, hdr⟩ := hdet_reach d hdD hdb hdnf
    have hp0_le_d1 : p0 ≤ d.1 :=
      hp0_min d.1 ((hlam.1 d hdD).1.trans (hlam.1 d hdD).2) hfd hdr
    have hp0_le_min : p0 ≤ min d.1 bi := le_min hp0_le_d1 hp0_le_bi
    by_cases hp0_eq_bi : p0 = bi
    · omega
    · have hp0_lt_bi : p0 < bi := by omega
      have hreach_p0 : AvoidPrefixReach G P p0 (P.verts[bi]'hbi) (P.verts[p0]'hp0_lt) := by
        rw [AvoidPrefixReach, reachableIn_iff_exists_list] at hp0_r ⊢
        rcases hp0_r with ⟨l, hch, hh, hl, hS⟩
        refine ⟨l, hch, hh, hl, fun v hv q hq' hqp heq_v ↦ ?_⟩
        by_cases hqf : q < fi + 1
        · exact hS v hv q hq' hqf heq_v
        · obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hv
          have hbq : AvoidPrefixReach G P (fi + 1) (P.verts[bi]'hbi) (P.verts[q]'hq') := by
            rw [AvoidPrefixReach, reachableIn_iff_exists_list]
            refine ⟨l.take (k + 1), ?_, ?_, ?_, fun w hw ↦ hS w (List.mem_of_mem_take hw)⟩
            · rw [List.isChain_iff_getElem] at hch ⊢
              intro m hm
              simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk)] at hm
              simp only [List.getElem_take]
              exact hch m (by omega)
            · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
            · have hlen : (l.take (k + 1)).length = k + 1 := by
                rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
              rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
                List.getElem?_eq_getElem (by omega : k < (l.take (k + 1)).length),
                List.getElem_take, hlk, heq_v]
          have := hp0_min q hq' (by omega) hbq
          omega
      let U := (Finset.range P.verts.length).filter fun w ↦
        ∃ hw : w < P.verts.length, AvoidPrefixReach G P p0 (P.verts[w]'hw) (P.verts[p0]'hp0_lt)
      have hbi_U : bi ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbi, hbi, hreach_p0⟩
      let u := U.max' ⟨bi, hbi_U⟩
      have hu_mem := Finset.mem_filter.mp (Finset.max'_mem U ⟨bi, hbi_U⟩)
      obtain ⟨hu_lt, hu_reach⟩ := hu_mem.2
      have hbu : bi ≤ u := Finset.le_max' U bi hbi_U
      have hdet : IsDetour G P u p0 := by
        refine ⟨hp0_lt, hu_lt, by omega, hu_reach, fun w hw hwu hrw ↦ ?_⟩
        have := Finset.le_max' U w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hw, hrw⟩)
        omega
      have hmemD : (p0, u) ∈ detourIntervals G P := mem_detourIntervals_iff.mpr hdet
      have hsub := hd_max (p0, u) hmemD ⟨Nat.le_of_lt hp0_lt_bi, hbu⟩ (by omega)
      have hd1_le_p0 : d.1 ≤ p0 := hsub.1
      omega

end ForwardAuxiliary

section ReverseAuxiliary

variable {V : Type*}

/-- Reachability from `u` to `v` in `G` avoiding all vertices `P[i]` with `k ≤ i`. -/
def AvoidGeReach (G : Digraph V) (P : DirectedPath G) (k : ℕ) (u v : V) : Prop :=
  ReachableIn G {w | ∀ i, ∀ hi : i < P.verts.length, k ≤ i → P.verts[i]'hi ≠ w} u v

lemma avoidGeReach_iff {G : Digraph V} {P : DirectedPath G} {k : ℕ} {u v : V} :
    AvoidGeReach G P k u v ↔
      ReachableIn G {w | ∀ i, ∀ hi : i < P.verts.length, k ≤ i → P.verts[i]'hi ≠ w} u v :=
  Iff.rfl

lemma avoidGeReach_mono {G : Digraph V} {P : DirectedPath G} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {u v : V} (h : AvoidGeReach G P k₁ u v) : AvoidGeReach G P k₂ u v := by
  unfold AvoidGeReach at h ⊢
  refine h.mono_set ?_
  intro _ hw i hi hik
  exact hw i hi (le_trans hk hik)

lemma avoidGeReach_subpath {G : Digraph V} {P : DirectedPath G} {k i j : ℕ}
    (hij : i ≤ j) (hjk : j < k) (hj : j < P.verts.length) :
    AvoidGeReach G P k (P.verts[i]'(Nat.lt_of_le_of_lt hij hj)) (P.verts[j]'hj) := by
  refine P.reachableIn_of_le hij hj (fun m hm _ hmj r hr hrk heq ↦ ?_)
  have hinj := List.nodup_iff_injective_getElem.mp P.nodup
  have hfin : (⟨r, hr⟩ : Fin P.verts.length) = ⟨m, hm⟩ := hinj heq
  have : r = m := congrArg Fin.val hfin
  omega

/-- Repaired variant of detours for Section 4.2 (`main.tex` L430, Cases 3 and 4):
`(u, v)` (`v < u`) is a detour iff (1) there is a `u`-to-`v` path avoiding all vertices of `P`
**after `u`** (i.e. `> u`), and (2) there is no such `u`-to-`w` path for any `w < v`. -/
def IsDetourRev (G : Digraph V) (P : DirectedPath G) (u v : ℕ) : Prop :=
  ∃ (hv : v < P.verts.length) (hu : u < P.verts.length),
    v < u ∧
    AvoidGeReach G P (u + 1) (P.verts[u]'hu) (P.verts[v]'hv) ∧
    ∀ w, ∀ hw : w < P.verts.length, w < v →
      ¬ AvoidGeReach G P (u + 1) (P.verts[u]'hu) (P.verts[w]'hw)

/-- Repaired detour graph $H_P^{\mathrm{rev}}$ for $b < f$ avoiding $\ge f$. -/
def hpDigraphRev (G : Digraph V) (P : DirectedPath G) : Digraph (Fin P.verts.length) where
  Adj a b := a.val + 1 = b.val ∨ IsDetourRev G P a.val b.val

/-- Strong non-crossing property of detours in `H_P^rev`: if `(u, v)` and `(w, x)` are detours,
then `¬ (v < x ∧ x ≤ u ∧ u < w)`. -/
lemma detourRev_not_touch_cross {G : Digraph V} {P : DirectedPath G} {u v w x : ℕ}
    (h1 : IsDetourRev G P u v) (h2 : IsDetourRev G P w x) : ¬ (v < x ∧ x ≤ u ∧ u < w) := by
  rintro ⟨hvx, hxu, huw⟩
  obtain ⟨hv, hu, _, h_uv, _⟩ := h1
  obtain ⟨hx, hw, _, h_wx, hmin_wx⟩ := h2
  have h2' : AvoidGeReach G P (w + 1) (P.verts[x]'hx) (P.verts[u]'hu) :=
    avoidGeReach_subpath hxu (by omega) hu
  have h3' : AvoidGeReach G P (w + 1) (P.verts[u]'hu) (P.verts[v]'hv) :=
    avoidGeReach_mono (by omega : u + 1 ≤ w + 1) h_uv
  exact hmin_wx v hv hvx ((h_wx.trans h2').trans h3')

lemma detourRev_eq_of_fst_eq {G : Digraph V} {P : DirectedPath G} {u v₁ v₂ : ℕ}
    (h1 : IsDetourRev G P u v₁) (h2 : IsDetourRev G P u v₂) : v₁ = v₂ := by
  by_contra hne
  rcases Nat.lt_or_gt.mp hne with hlt | hgt
  · exact h2.2.2.2.2 v₁ h1.1 hlt h1.2.2.2.1
  · exact h1.2.2.2.2 v₂ h2.1 hgt h2.2.2.2.1

/-- The finite set of detour intervals `(v, u)` (`v < u`) of `H_P^rev`. -/
noncomputable def detourIntervalsRev (G : Digraph V) (P : DirectedPath G) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range P.verts.length) ×ˢ (Finset.range P.verts.length)).filter
    fun d ↦ IsDetourRev G P d.2 d.1

lemma mem_detourIntervalsRev_iff {G : Digraph V} {P : DirectedPath G} {d : ℕ × ℕ} :
    d ∈ detourIntervalsRev G P ↔ IsDetourRev G P d.2 d.1 := by
  classical
  simp only [detourIntervalsRev, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h
  exact ⟨h.1, h.2.1⟩

/-- The detour intervals of `H_P^rev` form a strictly laminar family on `[0, P.verts.length)`. -/
theorem isStrictlyLaminar_detourIntervalsRev (G : Digraph V) (P : DirectedPath G) :
    IsStrictlyLaminar (detourIntervalsRev G P) P.verts.length := by
  refine ⟨fun d hd ↦ ?_, fun d₁ h₁ d₂ h₂ ↦ ?_⟩
  · have h := mem_detourIntervalsRev_iff.mp hd
    exact ⟨h.2.2.1, h.2.1⟩
  · have hd1 := mem_detourIntervalsRev_iff.mp h₁
    have hd2 := mem_detourIntervalsRev_iff.mp h₂
    by_cases hlt1 : d₁.2 < d₂.2
    · by_cases hle : d₂.1 ≤ d₁.1
      · exact Or.inr (Or.inl ⟨hle, Nat.le_of_lt hlt1⟩)
      · have hgt : d₁.1 < d₂.1 := by omega
        by_cases hdisj : d₁.2 < d₂.1
        · exact Or.inr (Or.inr (Or.inl hdisj))
        · exfalso; exact detourRev_not_touch_cross hd1 hd2 ⟨hgt, by omega, hlt1⟩
    · by_cases hlt2 : d₂.2 < d₁.2
      · by_cases hle : d₁.1 ≤ d₂.1
        · exact Or.inl ⟨hle, Nat.le_of_lt hlt2⟩
        · have hgt : d₂.1 < d₁.1 := by omega
          by_cases hdisj : d₂.2 < d₁.1
          · exact Or.inr (Or.inr (Or.inr hdisj))
          · exfalso; exact detourRev_not_touch_cross hd2 hd1 ⟨hgt, by omega, hlt2⟩
      · have heq2 : d₁.2 = d₂.2 := by omega
        have heq1 : d₁.1 = d₂.1 := detourRev_eq_of_fst_eq hd1 (heq2 ▸ hd2)
        exact Or.inl ⟨by omega, by omega⟩

/-- Repaired Section 4.2 auxiliary label for vertex at index `x` on `P`. -/
noncomputable def auxRevLabel (G : Digraph V) (P : DirectedPath G) (x : ℕ) :
    ℕ × List ((ℕ × ℕ) × Option (ℕ × ℕ)) :=
  (x, nestedChain (detourIntervalsRev G P) P.verts.length x)

lemma auxRevLabel_eq (G : Digraph V) (P : DirectedPath G) (x : ℕ) :
    auxRevLabel G P x = (x, nestedChain (detourIntervalsRev G P) P.verts.length x) := by rfl

/-- **Correctness of the repaired Section 4.2 auxiliary procedure (`main.tex` L430)**:
given `b < f` on `P`, `auxQuery (auxRevLabel G P b) (auxRevLabel G P f)` returns the exact index
`p ≤ b < f` of the first vertex `< f` reachable from `b` avoiding all vertices `≥ f`. -/
theorem auxRevQuery_correct {G : Digraph V} {P : DirectedPath G} {bi fi : ℕ}
    (hbf : bi < fi) (hfi : fi < P.verts.length) :
    let pi := auxQuery (auxRevLabel G P bi) (auxRevLabel G P fi)
    ∃ hpi : pi < P.verts.length,
      pi ≤ bi ∧ pi < fi ∧
      AvoidGeReach G P fi (P.verts[bi]'(lt_trans hbf hfi)) (P.verts[pi]'hpi) ∧
      ∀ q, ∀ hq : q < P.verts.length, q < fi →
        AvoidGeReach G P fi (P.verts[bi]'(lt_trans hbf hfi)) (P.verts[q]'hq) → pi ≤ q := by
  classical
  have hbi : bi < P.verts.length := lt_trans hbf hfi
  have hlam := isStrictlyLaminar_detourIntervalsRev G P
  have ⟨hspec_some, hspec_none⟩ := laminarQuery_spec hlam bi fi
  have hex : ∃ m, ∃ hm : m < P.verts.length, m < fi ∧
      AvoidGeReach G P fi (P.verts[bi]'hbi) (P.verts[m]'hm) :=
    ⟨bi, hbi, hbf, avoidGeReach_subpath le_rfl hbf hbi⟩
  let p0 := Nat.find hex
  obtain ⟨hp0_lt, hp0_ltf, hp0_r⟩ := Nat.find_spec hex
  have hp0_min : ∀ q, ∀ hq : q < P.verts.length, q < fi →
      AvoidGeReach G P fi (P.verts[bi]'hbi) (P.verts[q]'hq) → p0 ≤ q :=
    fun q hq hqf hrq ↦ Nat.find_min' hex ⟨hq, hqf, hrq⟩
  have hp0_le_bi : p0 ≤ bi := hp0_min bi hbi hbf (avoidGeReach_subpath le_rfl hbf hbi)
  -- Helper: given `p0 < bi`, extract the detour `(u, p0) ∈ detourIntervalsRev` with `bi ≤ u < fi`!
  have hex_det : p0 < bi → ∃ u, (p0, u) ∈ detourIntervalsRev G P ∧ bi ≤ u ∧ u < fi := by
    intro hp0_lt_bi
    obtain ⟨l, hch, hh, hl, hS⟩ := reachableIn_iff_exists_list.mp hp0_r
    -- Maximum index `u` of a vertex of `P` visited by `l`
    let I := (Finset.range P.verts.length).filter fun w ↦
      ∃ hw : w < P.verts.length, P.verts[w]'hw ∈ l
    have hbi_I : bi ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbi, hbi, ?_⟩
      exact List.mem_of_head? hh
    let u := I.max' ⟨bi, hbi_I⟩
    have hu_mem := Finset.mem_filter.mp (Finset.max'_mem I ⟨bi, hbi_I⟩)
    obtain ⟨hu_lt, hu_l⟩ := hu_mem.2
    have hbu : bi ≤ u := Finset.le_max' I bi hbi_I
    have huf : u < fi := by
      by_contra hge
      exact hS _ hu_l u hu_lt (by omega) rfl
    -- Suffix of `l` from `P[u]` to `P[p0]` avoids all `P[q]` with `q > u`
    obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hu_l
    have hup0 : AvoidGeReach G P (u + 1) (P.verts[u]'hu_lt) (P.verts[p0]'hp0_lt) := by
      rw [AvoidGeReach, reachableIn_iff_exists_list]
      refine ⟨l.drop k, ?_, ?_, ?_, fun v hv q hq hqu heq_v ↦ ?_⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm
        simp only [List.length_drop] at hm
        simp only [List.getElem_drop]
        simpa [Nat.add_assoc] using hch (k + m) (by omega)
      · rw [List.head?_drop, List.getElem?_eq_getElem hk, hlk]
      · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
      · have hql : P.verts[q]'hq ∈ l := heq_v ▸ List.mem_of_mem_drop hv
        have hqI : q ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hq, hql⟩
        have := Finset.le_max' I q hqI
        omega
    -- No `w < p0` is reachable from `P[u]` avoiding `> u` (else `bi ⇝ P[u] ⇝ P[w]` contradicts)
    have hdet : IsDetourRev G P u p0 := by
      refine ⟨hp0_lt, hu_lt, by omega, hup0, fun w hw hwp hrw ↦ ?_⟩
      have hbw : AvoidGeReach G P fi (P.verts[bi]'hbi) (P.verts[w]'hw) :=
        (avoidGeReach_subpath hbu huf hu_lt).trans (avoidGeReach_mono (by omega : u + 1 ≤ fi) hrw)
      have := hp0_min w hw (lt_trans hwp hp0_ltf) hbw
      omega
    exact ⟨u, mem_detourIntervalsRev_iff.mpr hdet, hbu, huf⟩
  have hdet_reach : ∀ d, ∀ hd : d ∈ detourIntervalsRev G P, (d.1 ≤ bi ∧ bi ≤ d.2) →
      ¬ (d.1 ≤ fi ∧ fi ≤ d.2) →
      d.2 < fi ∧
      AvoidGeReach G P fi (P.verts[bi]'hbi)
        (P.verts[d.1]'(lt_trans (hlam.1 d hd).1 (hlam.1 d hd).2)) := by
    intro d hd hdb hdnf
    have hdet := mem_detourIntervalsRev_iff.mp hd
    have hdf : d.2 < fi := by omega
    refine ⟨hdf, ?_⟩
    have hfwd := avoidGeReach_subpath hdb.2 hdf hdet.2.1
    exact hfwd.trans (avoidGeReach_mono (by omega : d.2 + 1 ≤ fi) hdet.2.2.2.1)
  suffices hpi_eq : auxQuery (auxRevLabel G P bi) (auxRevLabel G P fi) = p0 by
    have hget_eq : P.verts[auxQuery (auxRevLabel G P bi) (auxRevLabel G P fi)]'(hpi_eq ▸ hp0_lt) =
        P.verts[p0]'hp0_lt := by
      congr 1
    exact ⟨hpi_eq ▸ hp0_lt, hpi_eq ▸ hp0_le_bi, hpi_eq ▸ hp0_ltf,
      hget_eq.symm ▸ hp0_r, fun q hq hqf hrq ↦ hpi_eq.symm ▸ hp0_min q hq hqf hrq⟩
  simp only [auxQuery, auxRevLabel]
  cases hq : laminarQuery (nestedChain (detourIntervalsRev G P) P.verts.length bi)
      (nestedChain (detourIntervalsRev G P) P.verts.length fi) bi fi with
  | none =>
    dsimp only
    by_contra hne
    obtain ⟨u, hmemD, hbu, huf⟩ := hex_det (by omega)
    have hf_in := hspec_none hq (p0, u) hmemD ⟨hp0_le_bi, hbu⟩
    omega
  | some d =>
    dsimp only
    obtain ⟨hdD, hdb, hdnf, hd_max⟩ := hspec_some d hq
    have ⟨hdf, hdr⟩ := hdet_reach d hdD hdb hdnf
    have hp0_le_d1 : p0 ≤ d.1 :=
      hp0_min d.1 ((hlam.1 d hdD).1.trans (hlam.1 d hdD).2) (lt_trans (hlam.1 d hdD).1 hdf) hdr
    by_cases hp0_eq_bi : p0 = bi
    · omega
    · obtain ⟨u, hmemD, hbu, huf⟩ := hex_det (by omega)
      have hsub := hd_max (p0, u) hmemD ⟨hp0_le_bi, hbu⟩ (by omega)
      have hd1_le_p0 : d.1 ≤ p0 := hsub.1
      omega

end ReverseAuxiliary

section CounterexampleL430

/-- Literal detour condition from `main.tex` line 430, where condition (1) copies
"does not touch `P` before `v`" instead of "does not touch `P` after `u`". -/
def IsDetourLiteralL430 {V : Type*} (G : Digraph V) (P : DirectedPath G) (u v : ℕ) : Prop :=
  ∃ (hv : v < P.verts.length) (hu : u < P.verts.length),
    v < u ∧
    AvoidPrefixReach G P v (P.verts[u]'hu) (P.verts[v]'hv) ∧
    ∀ w, ∀ hw : w < P.verts.length, w < v →
      ¬ AvoidPrefixReach G P w (P.verts[u]'hu) (P.verts[w]'hw)

/-- 4-vertex planar counterexample digraph (`P = [0, 1, 2, 3]` with extra arcs `1 → 3` and `3 → 0`)
showing that the literal phrasing at `main.tex` L430 admits a spurious detour `(1, 0)` traversing
vertex `3 > f = 2`. -/
def counterexampleL430Digraph : Digraph (Fin 4) where
  Adj u v := (u.val + 1 = v.val) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

/-- The directed path `P = [0, 1, 2, 3]` in `counterexampleL430Digraph`. -/
def counterexampleL430Path : DirectedPath counterexampleL430Digraph where
  verts := [0, 1, 2, 3]
  nodup := by decide
  chain := by simp [counterexampleL430Digraph]

/-- **Formalization Note witness (`main.tex` L430)**: `counterexampleL430Digraph` is planar, has
`b = 1 < f = 2`, admits `(1, 0)` under the literal L430 condition ("does not touch `P` before `v`"),
yet `0` is NOT reachable from `1` without touching `{2, 3}` (whereas the repaired `IsDetourRev`
correctly rejects `(1, 0)`). -/
theorem counterexample_literal_L430 :
    IsDirectedPlanar counterexampleL430Digraph ∧
    IsDetourLiteralL430 counterexampleL430Digraph counterexampleL430Path 1 0 ∧
    ¬ AvoidGeReach counterexampleL430Digraph counterexampleL430Path 2 1 0 ∧
    ¬ IsDetourRev counterexampleL430Digraph counterexampleL430Path 1 0 := by
  have hnot_reach : ¬ AvoidGeReach counterexampleL430Digraph counterexampleL430Path 2 1 0 := by
    intro hwalk
    have h01 : (0 : Fin 4) = 1 := by
      refine hwalk.induction (motive := fun x _ ↦ x = 1) (fun _ ↦ rfl) ?_
      intro u v _ hv _ hadj hu1
      subst hu1
      have hv2 : v ≠ 2 := (hv 2 (by decide) (by decide)).symm
      have hv3 : v ≠ 3 := (hv 3 (by decide) (by decide)).symm
      rcases hadj with hstep | ⟨_, h3⟩ | ⟨h3, _⟩
      · exfalso; exact hv2 (Fin.ext (by simpa using hstep.symm))
      · exact (hv3 h3).elim
      · exact ((by decide : (1 : Fin 4) ≠ 3) h3).elim
    exact (by decide : (0 : Fin 4) ≠ 1) h01
  refine ⟨?_, ?_, hnot_reach, ?_⟩
  · rw [isDirectedPlanar_iff]
    exact SimpleGraph.isTopologicallyPlanar_of_card_le_four _ (by simp)
  · refine ⟨by decide, by decide, by decide, ?_, fun w _ hw _ ↦ by omega⟩
    have h13 : counterexampleL430Digraph.Adj 1 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have h30 : counterexampleL430Digraph.Adj 3 0 := Or.inr (Or.inr ⟨rfl, rfl⟩)
    have hS : ∀ x : Fin 4,
        ∀ i, ∀ hi : i < counterexampleL430Path.verts.length, i < 0 →
          counterexampleL430Path.verts[i]'hi ≠ x := fun _ _ _ hi ↦ by omega
    exact (reachableIn_single (hS 1) (hS 3) h13).trans (reachableIn_single (hS 3) (hS 0) h30)
  · rintro ⟨_, _, _, hreach, _⟩
    exact hnot_reach hreach

end CounterexampleL430

end Papers.arxiv_2307_07222
