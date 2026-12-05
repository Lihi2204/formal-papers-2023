module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and De Morgan Integer Compositions", arXiv:2307.12434,
   https://arxiv.org/abs/2307.12434, DOI: https://doi.org/10.5281/zenodo.20597443. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Basic

/-!
# Run-of-Ones Decompositions for Integer Compositions

Run-of-ones decomposition APIs used in the Arndt--De Morgan bijection and the composition
permutations $U$ and $V$ of Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Integer
Compositions* (`arXiv:2307.12434`):

- **Run expansion**: `expandRun` and `expandRuns` convert run descriptors `(j, ℓ)` into `j` copies
  of `1` followed by `ℓ` (omitting `ℓ = 0`).
- **$U$-run decomposition**: `oneRunsU` and `IsValidRunListU` encode positive-integer block lists
  into runs `(1^j, ℓ)` (`2 ≤ ℓ`), encoding a terminal run `1^t` as `(t - 1, 1)`.
- **$V$-run decomposition**: `oneRunsV` and `IsValidRunListV` encode positive-integer block lists
  into runs `(1^j, ℓ)` (`2 ≤ ℓ`), encoding a terminal run `1^t` as `(t, 0)`.

## Main declarations

- `Papers.arxiv_2307_12434.expandRun`, `Papers.arxiv_2307_12434.expandRuns`.
- `Papers.arxiv_2307_12434.oneRunsU`, `Papers.arxiv_2307_12434.IsValidRunListU`,
  `Papers.arxiv_2307_12434.expandRuns_oneRunsU`, `Papers.arxiv_2307_12434.oneRunsU_expandRuns`.
- `Papers.arxiv_2307_12434.oneRunsV`, `Papers.arxiv_2307_12434.IsValidRunListV`,
  `Papers.arxiv_2307_12434.expandRuns_oneRunsV`, `Papers.arxiv_2307_12434.oneRunsV_expandRuns`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Sections 2--3, run-of-ones decompositions (`main.tex:167, 201, 236, 339`): `expandRun`,
  `expandRuns`, `oneRunsU`, `IsValidRunListU`, `oneRunsV`, `IsValidRunListV`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12434

/-! ### Run expansion -/

/-- Expands a run descriptor `(j, ℓ)` into `j` ones followed by `ℓ` when `ℓ ≠ 0` (omitting `0`). -/
def expandRun (r : ℕ × ℕ) : List ℕ :=
  List.replicate r.1 1 ++ if r.2 = 0 then [] else [r.2]

theorem expandRun_def (r : ℕ × ℕ) :
    expandRun r = List.replicate r.1 1 ++ if r.2 = 0 then [] else [r.2] := by rfl
@[simp, grind =] theorem expandRun_zero_right (j : ℕ) :
    expandRun (j, 0) = List.replicate j 1 := by simp [expandRun]
@[simp] theorem expandRun_of_ne_zero {r : ℕ × ℕ} (hr : r.2 ≠ 0) :
    expandRun r = List.replicate r.1 1 ++ [r.2] := by simp [expandRun, hr]
theorem expandRun_succ_fst (j ℓ : ℕ) : expandRun (j + 1, ℓ) = 1 :: expandRun (j, ℓ) := by
  simp [expandRun, List.replicate_succ]
@[simp, grind =] theorem sum_expandRun (r : ℕ × ℕ) : (expandRun r).sum = r.1 + r.2 := by
  by_cases hr : r.2 = 0 <;> simp [expandRun, hr]
@[simp, grind =] theorem mem_expandRun_iff {r : ℕ × ℕ} {x : ℕ} :
    x ∈ expandRun r ↔ (0 < r.1 ∧ x = 1) ∨ (r.2 ≠ 0 ∧ x = r.2) := by
  by_cases hr : r.2 = 0 <;> simp [expandRun, hr, Nat.pos_iff_ne_zero]

/-- Every element of `expandRun r` is strictly positive. -/
theorem pos_of_mem_expandRun {r : ℕ × ℕ} {x : ℕ} (hx : x ∈ expandRun r) : 0 < x := by
  rcases mem_expandRun_iff.mp hx with ⟨_, rfl⟩ | ⟨hr, rfl⟩
  · exact Nat.zero_lt_one
  · exact Nat.pos_of_ne_zero hr

/-- Concatenates the expansions `expandRun r` across a list of run descriptors `rs`. -/
def expandRuns (rs : List (ℕ × ℕ)) : List ℕ := rs.flatMap expandRun

theorem expandRuns_def (rs : List (ℕ × ℕ)) : expandRuns rs = rs.flatMap expandRun := by rfl
@[simp, grind =] theorem expandRuns_nil : expandRuns [] = [] := by rfl
@[simp, grind =] theorem expandRuns_cons (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) :
    expandRuns (r :: rs) = expandRun r ++ expandRuns rs := by rfl
@[simp, grind =] theorem expandRuns_append (rs₁ rs₂ : List (ℕ × ℕ)) :
    expandRuns (rs₁ ++ rs₂) = expandRuns rs₁ ++ expandRuns rs₂ := by simp [expandRuns_def]
@[simp, grind =] theorem mem_expandRuns_iff {rs : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ expandRuns rs ↔ ∃ r ∈ rs, x ∈ expandRun r := by simp [expandRuns_def]
@[simp, grind =] theorem sum_expandRuns (rs : List (ℕ × ℕ)) :
    (expandRuns rs).sum = (rs.map fun r ↦ r.1 + r.2).sum := by
  induction rs with | nil => simp | cons r rest ih => simp [ih]

/-- Every element of `expandRuns rs` is strictly positive. -/
theorem pos_of_mem_expandRuns {rs : List (ℕ × ℕ)} {x : ℕ} (hx : x ∈ expandRuns rs) : 0 < x := by
  rcases mem_expandRuns_iff.mp hx with ⟨r, _, hrx⟩; exact pos_of_mem_expandRun hrx

/-! ### $U$-run decomposition -/

/-- Decomposes a list of parts into runs `(j, ℓ)` with `ℓ ≥ 2` preceded by `j` ones, representing
any terminal run of `t ≥ 1` ones as `(t - 1, 1)`. -/
def oneRunsU : List ℕ → List (ℕ × ℕ)
  | [] => []
  | 1 :: xs => match oneRunsU xs with | [] => [(0, 1)] | (j, ℓ) :: rest => (j + 1, ℓ) :: rest
  | x :: xs => (0, x) :: oneRunsU xs

@[simp, grind =] theorem oneRunsU_nil : oneRunsU [] = [] := by rfl
theorem oneRunsU_one_cons (xs : List ℕ) :
    oneRunsU (1 :: xs) =
      match oneRunsU xs with | [] => [(0, 1)] | (j, ℓ) :: rest => (j + 1, ℓ) :: rest := by rfl
@[simp] theorem oneRunsU_cons_of_ne_one {x : ℕ} (hx : x ≠ 1) (xs : List ℕ) :
    oneRunsU (x :: xs) = (0, x) :: oneRunsU xs := by
  match x with | 0 => rfl | 1 => exact absurd rfl hx | k + 2 => rfl
@[simp, grind =] theorem oneRunsU_eq_nil_iff {l : List ℕ} : oneRunsU l = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons x xs =>
    by_cases hx : x = 1
    · subst hx; rw [oneRunsU_one_cons]; cases oneRunsU xs <;> simp
    · simp [hx]

/-- Predicate characterizing run lists in the image of `oneRunsU` on positive integer lists:
every non-final run `(j, ℓ)` satisfies `2 ≤ ℓ` and the final run satisfies `1 ≤ ℓ`. -/
def IsValidRunListU : List (ℕ × ℕ) → Prop
  | [] => True
  | [r] => 1 ≤ r.2
  | r :: s :: rest => 2 ≤ r.2 ∧ IsValidRunListU (s :: rest)

@[simp] theorem isValidRunListU_nil : IsValidRunListU [] := by trivial
@[simp, grind =] theorem isValidRunListU_singleton_iff (r : ℕ × ℕ) :
    IsValidRunListU [r] ↔ 1 ≤ r.2 := by rfl
@[simp, grind =] theorem isValidRunListU_cons_cons_iff (r s : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    IsValidRunListU (r :: s :: rest) ↔ 2 ≤ r.2 ∧ IsValidRunListU (s :: rest) := by rfl
theorem isValidRunListU_cons_iff (r : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    IsValidRunListU (r :: rest) ↔
      ((rest = [] ∧ 1 ≤ r.2) ∨ (rest ≠ [] ∧ 2 ≤ r.2)) ∧ IsValidRunListU rest := by
  cases rest <;> simp

/-- Decidability of `IsValidRunListU`. -/
instance instDecidablePredIsValidRunListU : DecidablePred IsValidRunListU
  | [] => isTrue isValidRunListU_nil
  | [r] => decidable_of_iff (1 ≤ r.2) (isValidRunListU_singleton_iff r).symm
  | r :: s :: rest =>
    have : Decidable (IsValidRunListU (s :: rest)) := instDecidablePredIsValidRunListU (s :: rest)
    decidable_of_iff (2 ≤ r.2 ∧ IsValidRunListU (s :: rest))
      (isValidRunListU_cons_cons_iff r s rest).symm

/-- Every run in a list satisfying `IsValidRunListU` has second coordinate at least `1`. -/
theorem one_le_snd_of_mem_of_isValidRunListU {rs : List (ℕ × ℕ)} (hrs : IsValidRunListU rs)
    {r : ℕ × ℕ} (hr : r ∈ rs) : 1 ≤ r.2 := by
  match rs with
  | [] => simp at hr
  | [s] => simp only [List.mem_singleton] at hr; exact hr ▸ hrs
  | s :: t :: rest =>
    rw [isValidRunListU_cons_cons_iff] at hrs
    exact (List.mem_cons.mp hr).elim (fun h ↦ by subst h; omega)
      (one_le_snd_of_mem_of_isValidRunListU hrs.2)

/-- Decomposing a list of positive integers via `oneRunsU` produces a valid `U`-run list. -/
theorem isValidRunListU_oneRunsU {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    IsValidRunListU (oneRunsU l) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs : IsValidRunListU (oneRunsU xs) := ih fun y hy ↦ hl y (by simp [hy])
    by_cases hx1 : x = 1
    · subst hx1; rw [oneRunsU_one_cons]
      match h : oneRunsU xs with
      | [] => simp
      | [(j, ℓ)] | (j, ℓ) :: s :: rest => rwa [h] at hxs
    · have hxpos : 0 < x := hl x (by simp)
      rw [oneRunsU_cons_of_ne_one hx1]
      cases h : oneRunsU xs with
      | nil => simp only [isValidRunListU_singleton_iff]; omega
      | cons s rest => rw [h] at hxs; exact ⟨by omega, hxs⟩

/-- Expanding `oneRunsU l` recovers `l` whenever all entries of `l` are positive. -/
theorem expandRuns_oneRunsU {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    expandRuns (oneRunsU l) = l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' : expandRuns (oneRunsU xs) = xs := ih fun y hy ↦ hl y (by simp [hy])
    by_cases hx1 : x = 1
    · subst hx1; rw [oneRunsU_one_cons]
      cases h : oneRunsU xs with
      | nil => have hxs := oneRunsU_eq_nil_iff.mp h; subst hxs; simp
      | cons r rest =>
        rcases r with ⟨j, ℓ⟩
        rw [h, expandRuns_cons] at ih'
        rw [expandRuns_cons, expandRun_succ_fst, List.cons_append, ih']
    · have hx0 : x ≠ 0 := Nat.ne_of_gt (hl x (by simp))
      rw [oneRunsU_cons_of_ne_one hx1, expandRuns_cons, expandRun_of_ne_zero hx0]; simp [ih']

/-- Every entry in `expandRuns rs` for a valid `U`-run list `rs` is positive. -/
theorem pos_of_mem_expandRuns_of_isValidRunListU {rs : List (ℕ × ℕ)} (hrs : IsValidRunListU rs)
    {x : ℕ} (hx : x ∈ expandRuns rs) : 0 < x := by
  rcases mem_expandRuns_iff.mp hx with ⟨r, hr, hrx⟩
  have hr1 : 1 ≤ r.2 := one_le_snd_of_mem_of_isValidRunListU hrs hr
  rcases mem_expandRun_iff.mp hrx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

private lemma oneRunsU_replicate_one_append (j : ℕ) {xs : List ℕ} {k ℓ : ℕ} {rest : List (ℕ × ℕ)}
    (hxs : oneRunsU xs = (k, ℓ) :: rest) :
    oneRunsU (List.replicate j 1 ++ xs) = (j + k, ℓ) :: rest := by
  induction j with
  | zero => simpa using hxs
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, oneRunsU_one_cons, ih, Nat.add_right_comm]

private lemma oneRunsU_replicate_succ_one (j : ℕ) :
    oneRunsU (List.replicate (j + 1) 1) = [(j, 1)] := by
  induction j with | zero => rfl | succ j ih => rw [List.replicate_succ, oneRunsU_one_cons, ih]

/-- Applying `oneRunsU` to `expandRuns rs` recovers `rs` for every valid `U`-run list `rs`. -/
theorem oneRunsU_expandRuns {rs : List (ℕ × ℕ)} (hrs : IsValidRunListU rs) :
    oneRunsU (expandRuns rs) = rs := by
  match rs with
  | [] => simp
  | [(j, ℓ)] =>
    rw [isValidRunListU_singleton_iff] at hrs
    rw [expandRuns_cons, expandRuns_nil, List.append_nil, expandRun_of_ne_zero (by omega)]
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1; rw [← List.replicate_succ']; exact oneRunsU_replicate_succ_one j
    · simpa using oneRunsU_replicate_one_append j (by simp [hℓ1] : oneRunsU [ℓ] = [(0, ℓ)])
  | (j, ℓ) :: s :: rest =>
    rw [isValidRunListU_cons_cons_iff] at hrs
    rw [expandRuns_cons, expandRun_of_ne_zero (by omega), List.append_assoc, List.singleton_append]
    have htail : oneRunsU (ℓ :: expandRuns (s :: rest)) = (0, ℓ) :: s :: rest := by
      rw [oneRunsU_cons_of_ne_one (by omega), oneRunsU_expandRuns hrs.2]
    simpa using oneRunsU_replicate_one_append j htail

/-- The sum of coordinates across `oneRunsU l` equals `l.sum`. -/
theorem sum_oneRunsU (l : List ℕ) : ((oneRunsU l).map fun r ↦ r.1 + r.2).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx1 : x = 1
    · subst hx1; rw [oneRunsU_one_cons]
      cases h : oneRunsU xs with
      | nil => rw [h] at ih; simp at ih ⊢; omega
      | cons r rest => rcases r with ⟨j, ℓ⟩; rw [h] at ih; simp at ih ⊢; omega
    · rw [oneRunsU_cons_of_ne_one hx1]; simp [ih]

/-! ### $V$-run decomposition -/

/-- Decomposes a list of parts into runs `(j, ℓ)` with `ℓ ≥ 2` preceded by `j` ones, representing
any terminal run of `t ≥ 1` ones as `(t, 0)`. -/
def oneRunsV : List ℕ → List (ℕ × ℕ)
  | [] => []
  | 1 :: xs => match oneRunsV xs with | [] => [(1, 0)] | (j, ℓ) :: rest => (j + 1, ℓ) :: rest
  | x :: xs => (0, x) :: oneRunsV xs

@[simp, grind =] theorem oneRunsV_nil : oneRunsV [] = [] := by rfl
theorem oneRunsV_one_cons (xs : List ℕ) :
    oneRunsV (1 :: xs) =
      match oneRunsV xs with | [] => [(1, 0)] | (j, ℓ) :: rest => (j + 1, ℓ) :: rest := by rfl
@[simp] theorem oneRunsV_cons_of_ne_one {x : ℕ} (hx : x ≠ 1) (xs : List ℕ) :
    oneRunsV (x :: xs) = (0, x) :: oneRunsV xs := by
  match x with | 0 => rfl | 1 => exact absurd rfl hx | k + 2 => rfl
@[simp, grind =] theorem oneRunsV_eq_nil_iff {l : List ℕ} : oneRunsV l = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons x xs =>
    by_cases hx : x = 1
    · subst hx; rw [oneRunsV_one_cons]; cases oneRunsV xs <;> simp
    · simp [hx]

/-- Predicate characterizing run lists in the image of `oneRunsV` on positive integer lists:
every non-final run `(j, ℓ)` satisfies `2 ≤ ℓ`, and the final run satisfies either `2 ≤ ℓ` or
`ℓ = 0 ∧ 1 ≤ j`. -/
def IsValidRunListV : List (ℕ × ℕ) → Prop
  | [] => True
  | [r] => 2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1)
  | r :: s :: rest => 2 ≤ r.2 ∧ IsValidRunListV (s :: rest)

@[simp] theorem isValidRunListV_nil : IsValidRunListV [] := by trivial
@[simp, grind =] theorem isValidRunListV_singleton_iff (r : ℕ × ℕ) :
    IsValidRunListV [r] ↔ 2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1) := by rfl
@[simp, grind =] theorem isValidRunListV_cons_cons_iff (r s : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    IsValidRunListV (r :: s :: rest) ↔ 2 ≤ r.2 ∧ IsValidRunListV (s :: rest) := by rfl
theorem isValidRunListV_cons_iff (r : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    IsValidRunListV (r :: rest) ↔
      ((rest = [] ∧ (2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1))) ∨ (rest ≠ [] ∧ 2 ≤ r.2)) ∧
        IsValidRunListV rest := by
  cases rest <;> simp

/-- Decidability of `IsValidRunListV`. -/
instance instDecidablePredIsValidRunListV : DecidablePred IsValidRunListV
  | [] => isTrue isValidRunListV_nil
  | [r] => decidable_of_iff (2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1)) (isValidRunListV_singleton_iff r).symm
  | r :: s :: rest =>
    have : Decidable (IsValidRunListV (s :: rest)) := instDecidablePredIsValidRunListV (s :: rest)
    decidable_of_iff (2 ≤ r.2 ∧ IsValidRunListV (s :: rest))
      (isValidRunListV_cons_cons_iff r s rest).symm

/-- Decomposing a list of positive integers via `oneRunsV` produces a valid `V`-run list. -/
theorem isValidRunListV_oneRunsV {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    IsValidRunListV (oneRunsV l) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs : IsValidRunListV (oneRunsV xs) := ih fun y hy ↦ hl y (by simp [hy])
    by_cases hx1 : x = 1
    · subst hx1; rw [oneRunsV_one_cons]
      match h : oneRunsV xs with
      | [] => simp
      | [(j, ℓ)] =>
        rw [h, isValidRunListV_singleton_iff] at hxs
        rw [isValidRunListV_singleton_iff]; omega
      | (j, ℓ) :: s :: rest => rwa [h] at hxs
    · have hxpos : 0 < x := hl x (by simp)
      rw [oneRunsV_cons_of_ne_one hx1]
      cases h : oneRunsV xs with
      | nil => simp only [isValidRunListV_singleton_iff]; omega
      | cons s rest => rw [h] at hxs; exact ⟨by omega, hxs⟩

/-- Expanding `oneRunsV l` recovers `l` whenever all entries of `l` are positive. -/
theorem expandRuns_oneRunsV {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    expandRuns (oneRunsV l) = l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' : expandRuns (oneRunsV xs) = xs := ih fun y hy ↦ hl y (by simp [hy])
    by_cases hx1 : x = 1
    · subst hx1; rw [oneRunsV_one_cons]
      cases h : oneRunsV xs with
      | nil => have hxs := oneRunsV_eq_nil_iff.mp h; subst hxs; simp
      | cons r rest =>
        rcases r with ⟨j, ℓ⟩
        rw [h, expandRuns_cons] at ih'
        rw [expandRuns_cons, expandRun_succ_fst, List.cons_append, ih']
    · have hx0 : x ≠ 0 := Nat.ne_of_gt (hl x (by simp))
      rw [oneRunsV_cons_of_ne_one hx1, expandRuns_cons, expandRun_of_ne_zero hx0]; simp [ih']

/-- Every entry in `expandRuns rs` for a valid `V`-run list `rs` is positive. -/
theorem pos_of_mem_expandRuns_of_isValidRunListV {rs : List (ℕ × ℕ)} (hrs : IsValidRunListV rs)
    {x : ℕ} (hx : x ∈ expandRuns rs) : 0 < x := by
  match rs with
  | [] => simp at hx
  | [r] =>
    rw [isValidRunListV_singleton_iff] at hrs
    simp only [expandRuns_cons, expandRuns_nil, List.append_nil, mem_expandRun_iff] at hx
    rcases hrs with hr2 | ⟨hr0, _⟩ <;> rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  | r :: s :: rest =>
    rw [isValidRunListV_cons_cons_iff] at hrs
    rcases List.mem_append.mp hx with hrx | hrest
    · rcases mem_expandRun_iff.mp hrx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · exact pos_of_mem_expandRuns_of_isValidRunListV hrs.2 hrest

private lemma oneRunsV_replicate_one_append (j : ℕ) {xs : List ℕ} {k ℓ : ℕ} {rest : List (ℕ × ℕ)}
    (hxs : oneRunsV xs = (k, ℓ) :: rest) :
    oneRunsV (List.replicate j 1 ++ xs) = (j + k, ℓ) :: rest := by
  induction j with
  | zero => simpa using hxs
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, oneRunsV_one_cons, ih, Nat.add_right_comm]

private lemma oneRunsV_replicate_succ_one (j : ℕ) :
    oneRunsV (List.replicate (j + 1) 1) = [(j + 1, 0)] := by
  induction j with | zero => rfl | succ j ih => rw [List.replicate_succ, oneRunsV_one_cons, ih]

/-- Applying `oneRunsV` to `expandRuns rs` recovers `rs` for every valid `V`-run list `rs`. -/
theorem oneRunsV_expandRuns {rs : List (ℕ × ℕ)} (hrs : IsValidRunListV rs) :
    oneRunsV (expandRuns rs) = rs := by
  match rs with
  | [] => simp
  | [(j, ℓ)] =>
    rcases (isValidRunListV_singleton_iff (j, ℓ)).mp hrs with hℓ2 | ⟨rfl, hj1⟩
    · rw [expandRuns_cons, expandRuns_nil, List.append_nil, expandRun_of_ne_zero (by omega)]
      simpa using oneRunsV_replicate_one_append j (oneRunsV_cons_of_ne_one (by omega) [])
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1; simpa using oneRunsV_replicate_succ_one k
  | (j, ℓ) :: s :: rest =>
    rw [isValidRunListV_cons_cons_iff] at hrs
    rw [expandRuns_cons, expandRun_of_ne_zero (by omega), List.append_assoc, List.singleton_append]
    have htail : oneRunsV (ℓ :: expandRuns (s :: rest)) = (0, ℓ) :: s :: rest := by
      rw [oneRunsV_cons_of_ne_one (by omega), oneRunsV_expandRuns hrs.2]
    simpa using oneRunsV_replicate_one_append j htail

/-- The sum of coordinates across `oneRunsV l` equals `l.sum`. -/
theorem sum_oneRunsV (l : List ℕ) : ((oneRunsV l).map fun r ↦ r.1 + r.2).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx1 : x = 1
    · subst hx1; rw [oneRunsV_one_cons]
      cases h : oneRunsV xs with
      | nil => rw [h] at ih; simp at ih ⊢; omega
      | cons r rest => rcases r with ⟨j, ℓ⟩; rw [h] at ih; simp at ih ⊢; omega
    · rw [oneRunsV_cons_of_ne_one hx1]; simp [ih]

end Papers.arxiv_2307_12434
