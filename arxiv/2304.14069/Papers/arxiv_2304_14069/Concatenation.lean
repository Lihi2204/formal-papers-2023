module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Counting
   unate and balanced monotone Boolean functions", arXiv:2304.14069 (v1),
   https://arxiv.org/abs/2304.14069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14069.Defs

/-!
# Concatenation, Duality, and Balanced Monotone Enumeration

This module formalizes the concatenation characterizations, negation and input-reversal dualities,
weight-symmetry identities, and Section 3.1 balanced-monotone enumeration results from Biswas and
Sarkar (`arXiv:2304.14069v1`).

## Main declarations

- `Papers.arxiv_2304_14069.monotone_concatFun_iff`: monotone concatenation characterization.
- `Papers.arxiv_2304_14069.negFun_revInput_monotone`, `wt_negFun_revInput`,
  `negFun_revInput_involutive`: monotonicity, weight complementation, and involutivity of
  $f \mapsto \overline{f^r}$.
- `Papers.arxiv_2304_14069.isUnate_concatFun_iff`,
  `Papers.arxiv_2304_14069.IsUnate.negFun`, `isUnate_negFun_iff`,
  `isMonoIncAt_negFun_iff_isMonoDecAt`: unate concatenation and negation closure.
- `Papers.arxiv_2304_14069.countMWeight_symm`, `countUWeight_symm`: weight-level symmetries
  $\mathsf{M}_{n, w} = \mathsf{M}_{n, 2^n - w}$ and $\mathsf{U}_{n, w} = \mathsf{U}_{n, 2^n - w}$.
- `Papers.arxiv_2304_14069.isBalanced_concatFun_iff_wt`, `countBM_succ_eq_sum_pairs`,
  `sum_countMWeight_mul_symm`, `countBM_succ_le_sum_countMWeight_sq`, `genMonotone`,
  `mem_genMonotone_iff`, `genMonotone_length_eq_countM`, `countM_succ_le_countM_sq`:
  monotone generation, balanced-monotone concatenation, and sum-of-squares pair bound.
- `Papers.arxiv_2304_14069.isNonDegenerate_concatFun_of_ne_of_isNonDegenerate`,
  `remNdNot_witness`, `propBalancedMonotone_ssubset_propMonotone`, `countBM_lt_countM`,
  `countBM_one`, `ndCountBM_one`, `countBM_two`, `ndCountBM_two`: non-degeneracy concatenation
  behavior, one-step balanced-monotone strict inclusion, and low-arity counts.

## Source correspondence

`main.tex` (`arXiv:2304.14069v1`):

- Proposition 3 (`\label{fact_mono}`, `main.tex:356-358`): `monotone_concatFun_iff`.
- Proposition 4 (`\label{fact_2}`, `main.tex:359-361`): `negFun_revInput_monotone`,
  `wt_negFun_revInput`, `negFun_revInput_involutive`.
- Proposition 5 (`\label{unate_proposition}`, `main.tex:365-385`): `isUnate_concatFun_iff`,
  `isMonoIncAt_concatFun_zero_iff`, `isMonoDecAt_concatFun_zero_iff`,
  `isMonoIncAt_concatFun_succ_iff`, `isMonoDecAt_concatFun_succ_iff`.
- Proposition 6 (`\label{prop2}`, `main.tex:387-396`): `IsUnate.negFun`, `isUnate_negFun_iff`,
  `isMonoIncAt_negFun_iff_isMonoDecAt`, `isMonoDecAt_negFun_iff_isMonoIncAt`.
- Proposition 7 (`\label{prop4}`, `main.tex:400-406`): `countMWeight_symm`.
- Proposition 8 (`\label{prop3}`, `main.tex:408-414`): `countUWeight_symm`.
- Section 3.1 (`\label{subsec-fn-cnt-monotone}`, `main.tex:481-509, 519-528`):
  `genMonotone`, `mem_genMonotone_iff`, `genMonotone_nodup`, `genMonotone_length_eq_countM`,
  `countM_succ_le_countM_sq`, `isBalanced_concatFun_iff_wt`,
  `isBalanced_and_monotone_concatFun_iff`, `countBM_succ_eq_card_pairs`,
  `countBM_succ_eq_sum_pairs`, `sum_countMWeight_mul_symm`, `countBM_succ_le_sum_countMWeight_sq`,
  `sum_countMWeight_eq_countM`, `countBM_succ_le_countM_sq`, `countBM_one`, `ndCountBM_one`,
  `countBM_two`, `ndCountBM_two`.
- Remark 3 (`\label{rem-nd-not}`, `main.tex:488-495`):
  `isNonDegenerate_concatFun_of_ne_of_isNonDegenerate`, `remNdNotG`, `remNdNotH`,
  `remNdNot_witness`, `exists_degenerate_concatFun_monotone_isNonDegenerate`.
- Remark 4 (`\label{rem-once}`, `main.tex:510-514`):
  `propBalancedMonotone_ssubset_propMonotone`, `countBM_lt_countM`.

## Formalization Notes

None in this module; Propositions 7 and 8 hold for all $n \ge 0$ (including $n = 0$), generalizing
the paper's $n \ge 1$ assumption.
-/

public section

namespace Papers.arxiv_2304_14069

open BooleanFunction

/-! ### Concatenation of Monotone Functions and Input-Output Duality -/

/-- A concatenation $g \parallel h$ of two $n$-variable Boolean functions is monotone if and only
if $g$ and $h$ are both monotone and $g \le h$ pointwise. -/
theorem monotone_concatFun_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    Monotone (concatFun g h) ↔ Monotone g ∧ Monotone h ∧ g ≤ h := by
  refine ⟨fun hf ↦ ⟨?_, ?_, ?_⟩, fun ⟨hg, hh, hle⟩ x y hxy ↦ ?_⟩
  · intro u v huv
    have hcons : (Fin.cons false u : Fin (n + 1) → Bool) ≤ Fin.cons false v := by
      intro j; refine Fin.cases (by simp) (fun i ↦ by simpa using huv i) j
    simpa using hf hcons
  · intro u v huv
    have hcons : (Fin.cons true u : Fin (n + 1) → Bool) ≤ Fin.cons true v := by
      intro j; refine Fin.cases (by simp) (fun i ↦ by simpa using huv i) j
    simpa using hf hcons
  · intro u
    have hcons : (Fin.cons false u : Fin (n + 1) → Bool) ≤ Fin.cons true u := by
      intro j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
    simpa using hf hcons
  · have h0 : x 0 ≤ y 0 := hxy 0
    have htail : Fin.tail x ≤ Fin.tail y := fun i ↦ hxy i.succ
    cases hx : x 0 <;> cases hy : y 0
    · simp only [concatFun_apply, hx, hy, Bool.false_eq_true, ↓reduceIte]
      exact hg htail
    · simp only [concatFun_apply, hx, hy, Bool.false_eq_true, ↓reduceIte]
      exact (hg htail).trans (hle (Fin.tail y))
    · rw [hx, hy] at h0
      exact absurd h0 (by decide)
    · simp only [concatFun_apply, hx, hy, ↓reduceIte]
      exact hh htail

/-- Composing output negation with input complementation is self-inverse on Boolean functions. -/
@[simp]
lemma negFun_revInput_negFun_revInput {n : ℕ} (f : (Fin n → Bool) → Bool) :
    negFun (revInput (negFun (revInput f))) = f := by
  ext x; simp

/-- The duality map $f \mapsto \overline{f^r}$ is an involution on $n$-variable Boolean
functions. -/
theorem negFun_revInput_involutive {n : ℕ} :
    Function.Involutive (fun f : (Fin n → Bool) → Bool ↦ negFun (revInput f)) :=
  negFun_revInput_negFun_revInput

/-- The Hamming weight of $\overline{f^r}$ equals $2^n - \mathsf{wt}(f)$. -/
theorem wt_negFun_revInput {n : ℕ} (f : (Fin n → Bool) → Bool) :
    wt (negFun (revInput f)) = 2 ^ n - wt f := by
  simp

/-- If $f$ is a monotone $n$-variable Boolean function, then $\overline{f^r}$ is also monotone. -/
theorem negFun_revInput_monotone {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    Monotone (negFun (revInput f)) := by
  intro x y hxy
  have hrev : (fun i ↦ !(y i)) ≤ fun i ↦ !(x i) := fun i ↦ by
    have hi := hxy i; cases hxi : x i <;> cases hyi : y i <;> simp_all
  have hle := hf hrev
  simp only [negFun_apply, revInput_apply]
  cases hfx : f (fun i ↦ !(x i)) <;> cases hfy : f (fun i ↦ !(y i)) <;> simp_all

/-- Monotonicity of $\overline{f^r}$ is equivalent to monotonicity of $f$. -/
@[simp]
lemma monotone_negFun_revInput_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    Monotone (negFun (revInput f)) ↔ Monotone f :=
  ⟨fun h ↦ by simpa using negFun_revInput_monotone h, negFun_revInput_monotone⟩

/-! ### Concatenation and Negation of Unate Functions -/

private lemma update_zero_eq_cons_tail {n : ℕ} (x : Fin (n + 1) → Bool) (b : Bool) :
    Function.update x 0 b = Fin.cons b (Fin.tail x) := by
  ext j
  refine Fin.cases (by simp) (fun i ↦ ?_) j
  simp only [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]; rfl

private lemma update_succ_eq_cons_update_tail {n : ℕ} (x : Fin (n + 1) → Bool)
    (i : Fin n) (b : Bool) :
    Function.update x i.succ b = Fin.cons (x 0) (Function.update (Fin.tail x) i b) := by
  ext j
  refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun k ↦ ?_) j
  by_cases hk : k = i
  · subst hk; simp
  · simp only [Function.update_of_ne (fun h ↦ hk (Fin.succ_inj.mp h)), Fin.cons_succ,
      Function.update_of_ne hk]; rfl

/-- A concatenation $g \parallel h$ is monotone increasing in its leading coordinate $0$ if and
only if $g \le h$. -/
lemma isMonoIncAt_concatFun_zero_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    IsMonoIncAt (concatFun g h) 0 ↔ g ≤ h := by
  simp only [isMonoIncAt_iff, update_zero_eq_cons_tail, concatFun_cons_false,
    concatFun_cons_true]
  refine ⟨fun hle y ↦ ?_, fun hle x ↦ hle (Fin.tail x)⟩
  simpa using hle (Fin.cons false y)

/-- A concatenation $g \parallel h$ is monotone decreasing in its leading coordinate $0$ if and
only if $h \le g$. -/
lemma isMonoDecAt_concatFun_zero_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    IsMonoDecAt (concatFun g h) 0 ↔ h ≤ g := by
  simp only [isMonoDecAt_iff, update_zero_eq_cons_tail, concatFun_cons_true,
    concatFun_cons_false]
  refine ⟨fun hle y ↦ ?_, fun hle x ↦ hle (Fin.tail x)⟩
  simpa using hle (Fin.cons false y)

/-- A concatenation $g \parallel h$ is monotone increasing in coordinate $i + 1$ if and only if
both $g$ and $h$ are monotone increasing in coordinate $i$. -/
lemma isMonoIncAt_concatFun_succ_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} {i : Fin n} :
    IsMonoIncAt (concatFun g h) i.succ ↔ IsMonoIncAt g i ∧ IsMonoIncAt h i := by
  simp only [isMonoIncAt_iff, update_succ_eq_cons_update_tail, concatFun_apply, Fin.cons_zero,
    Fin.tail_cons]
  refine ⟨fun hx ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨hg, hh⟩ x ↦ ?_⟩
  · simpa using hx (Fin.cons false y)
  · simpa using hx (Fin.cons true y)
  · cases hx0 : x 0
    · simpa [hx0] using hg (Fin.tail x)
    · simpa [hx0] using hh (Fin.tail x)

/-- A concatenation $g \parallel h$ is monotone decreasing in coordinate $i + 1$ if and only if
both $g$ and $h$ are monotone decreasing in coordinate $i$. -/
lemma isMonoDecAt_concatFun_succ_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} {i : Fin n} :
    IsMonoDecAt (concatFun g h) i.succ ↔ IsMonoDecAt g i ∧ IsMonoDecAt h i := by
  simp only [isMonoDecAt_iff, update_succ_eq_cons_update_tail, concatFun_apply, Fin.cons_zero,
    Fin.tail_cons]
  refine ⟨fun hx ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨hg, hh⟩ x ↦ ?_⟩
  · simpa using hx (Fin.cons false y)
  · simpa using hx (Fin.cons true y)
  · cases hx0 : x 0
    · simpa [hx0] using hg (Fin.tail x)
    · simpa [hx0] using hh (Fin.tail x)

/-- Concatenation characterization of unate Boolean functions: $g \parallel h$ is unate if and
only if $g$ and $h$ are unate, share the same monotonicity orientation in every coordinate, and
are pointwise comparable ($g \le h$ or $h \le g$). -/
theorem isUnate_concatFun_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    IsUnate (concatFun g h) ↔
      IsUnate g ∧ IsUnate h ∧
        (∀ i : Fin n, (IsMonoIncAt g i ∧ IsMonoIncAt h i) ∨
          (IsMonoDecAt g i ∧ IsMonoDecAt h i)) ∧
        (g ≤ h ∨ h ≤ g) := by
  simp only [isUnate_iff]
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, hcoord, hord⟩ j ↦ ?_⟩
  · have hord : g ≤ h ∨ h ≤ g := by
      simpa only [isMonoIncAt_concatFun_zero_iff, isMonoDecAt_concatFun_zero_iff] using hf 0
    have hcoord : ∀ i : Fin n,
        (IsMonoIncAt g i ∧ IsMonoIncAt h i) ∨ (IsMonoDecAt g i ∧ IsMonoDecAt h i) := fun i ↦ by
      simpa only [isMonoIncAt_concatFun_succ_iff, isMonoDecAt_concatFun_succ_iff] using hf i.succ
    exact ⟨fun i ↦ by rcases hcoord i with ⟨hi, _⟩ | ⟨hd, _⟩; exacts [Or.inl hi, Or.inr hd],
      fun i ↦ by rcases hcoord i with ⟨_, hi⟩ | ⟨_, hd⟩; exacts [Or.inl hi, Or.inr hd],
      hcoord, hord⟩
  · refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa only [isMonoIncAt_concatFun_zero_iff, isMonoDecAt_concatFun_zero_iff] using hord
    · simpa only [isMonoIncAt_concatFun_succ_iff, isMonoDecAt_concatFun_succ_iff] using hcoord i

/-- Output negation distributes over concatenation of Boolean functions. -/
lemma negFun_concatFun {n : ℕ} (g h : (Fin n → Bool) → Bool) :
    negFun (concatFun g h) = concatFun (negFun g) (negFun h) := by
  ext x; cases hx : x 0 <;> simp [hx]

/-- Output negation reverses the pointwise partial order on Boolean functions. -/
lemma negFun_le_negFun_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    negFun g ≤ negFun h ↔ h ≤ g := by
  refine ⟨fun hle x ↦ ?_, fun hle x ↦ ?_⟩
  · have hx := hle x; simp only [negFun_apply] at hx
    cases hgx : g x <;> cases hhx : h x <;> simp_all
  · have hx := hle x; simp only [negFun_apply]
    cases hgx : g x <;> cases hhx : h x <;> simp_all

/-- Output negation is monotone increasing in coordinate $i$ if and only if the original function
is monotone decreasing in coordinate $i$. -/
lemma isMonoIncAt_negFun_iff_isMonoDecAt {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n} :
    IsMonoIncAt (negFun f) i ↔ IsMonoDecAt f i := by
  simp only [isMonoIncAt_iff, isMonoDecAt_iff, negFun_apply]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x
    cases h0 : f (Function.update x i false) <;>
      cases h1 : f (Function.update x i true) <;> simp_all
  · have hx := h x
    cases h0 : f (Function.update x i false) <;>
      cases h1 : f (Function.update x i true) <;> simp_all

/-- Output negation is monotone decreasing in coordinate $i$ if and only if the original function
is monotone increasing in coordinate $i$. -/
lemma isMonoDecAt_negFun_iff_isMonoIncAt {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n} :
    IsMonoDecAt (negFun f) i ↔ IsMonoIncAt f i := by
  simpa [negFun_negFun] using
    (isMonoIncAt_negFun_iff_isMonoDecAt (f := negFun f) (i := i)).symm

private lemma isUnate_negFun_induction {n : ℕ} :
    ∀ {f : (Fin n → Bool) → Bool}, IsUnate f → IsUnate (negFun f) := by
  induction n with
  | zero => intro f _; exact isUnate_zero (negFun f)
  | succ n ih =>
    intro f hf
    let g : (Fin n → Bool) → Bool := fun y ↦ f (Fin.cons false y)
    let h : (Fin n → Bool) → Bool := fun y ↦ f (Fin.cons true y)
    have hf_eq : concatFun g h = f := concatFun_eta f
    have hconcat : IsUnate (concatFun g h) := by rwa [hf_eq]
    obtain ⟨hg, hh, hcoord, hord⟩ := isUnate_concatFun_iff.mp hconcat
    have hneg_eq : negFun f = concatFun (negFun g) (negFun h) := by
      rw [← hf_eq, negFun_concatFun]
    rw [hneg_eq, isUnate_concatFun_iff]
    refine ⟨ih hg, ih hh, fun i ↦ ?_, ?_⟩
    · rcases hcoord i with ⟨hgi, hhi⟩ | ⟨hgd, hhd⟩
      · exact Or.inr ⟨isMonoDecAt_negFun_iff_isMonoIncAt.mpr hgi,
          isMonoDecAt_negFun_iff_isMonoIncAt.mpr hhi⟩
      · exact Or.inl ⟨isMonoIncAt_negFun_iff_isMonoDecAt.mpr hgd,
          isMonoIncAt_negFun_iff_isMonoDecAt.mpr hhd⟩
    · rcases hord with hgh | hhg
      · exact Or.inr (negFun_le_negFun_iff.mpr hgh)
      · exact Or.inl (negFun_le_negFun_iff.mpr hhg)

/-- If $f$ is a unate $n$-variable Boolean function, then $\overline{f}$ is also unate. -/
theorem IsUnate.negFun {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f) :
    IsUnate (Papers.arxiv_2304_14069.negFun f) :=
  isUnate_negFun_induction hf

/-- Unateness is invariant under output negation. -/
theorem isUnate_negFun_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsUnate (negFun f) ↔ IsUnate f :=
  ⟨fun h ↦ by simpa using h.negFun, IsUnate.negFun⟩

/-! ### Weight Symmetry for Monotone and Unate Counts -/

/-- For all $n \ge 0$ and $w \le 2^n$, the count of $n$-variable monotone Boolean functions of
Hamming weight $w$ equals the count of weight $2^n - w$. -/
theorem countMWeight_symm {n w : ℕ} (hw : w ≤ 2 ^ n) :
    countMWeight n w = countMWeight n (2 ^ n - w) := by
  let e : {f : (Fin n → Bool) → Bool // Monotone f ∧ wt f = w} ≃
      {f : (Fin n → Bool) → Bool // Monotone f ∧ wt f = 2 ^ n - w} :=
    { toFun := fun f ↦ ⟨negFun (revInput f.1),
        negFun_revInput_monotone f.2.1, by simp [f.2.2]⟩
      invFun := fun g ↦ ⟨negFun (revInput g.1),
        negFun_revInput_monotone g.2.1, by
        rw [wt_negFun_revInput, g.2.2]
        exact Nat.sub_sub_self hw⟩
      left_inv := fun f ↦ Subtype.ext (negFun_revInput_negFun_revInput f.1)
      right_inv := fun g ↦ Subtype.ext (negFun_revInput_negFun_revInput g.1) }
  rw [countMWeight_def, countMWeight_def]
  exact Nat.card_congr e

/-- For all $n \ge 0$ and $w \le 2^n$, the count of $n$-variable unate Boolean functions of
Hamming weight $w$ equals the count of weight $2^n - w$. -/
theorem countUWeight_symm {n w : ℕ} (hw : w ≤ 2 ^ n) :
    countUWeight n w = countUWeight n (2 ^ n - w) := by
  let e : {f : (Fin n → Bool) → Bool // IsUnate f ∧ wt f = w} ≃
      {f : (Fin n → Bool) → Bool // IsUnate f ∧ wt f = 2 ^ n - w} :=
    { toFun := fun f ↦ ⟨negFun f.1, f.2.1.negFun, by simp [f.2.2]⟩
      invFun := fun g ↦ ⟨negFun g.1, g.2.1.negFun, by
        rw [wt_negFun, g.2.2]
        exact Nat.sub_sub_self hw⟩
      left_inv := fun f ↦ Subtype.ext (negFun_negFun f.1)
      right_inv := fun g ↦ Subtype.ext (negFun_negFun g.1) }
  rw [countUWeight_def, countUWeight_def]
  exact Nat.card_congr e

/-! ### Balanced Monotone Concatenation and Weight-Pair Enumeration -/

/-- A concatenation $g \parallel h$ of two $n$-variable Boolean functions is balanced if and only if
$\mathsf{wt}(g) + \mathsf{wt}(h) = 2^n$. -/
theorem isBalanced_concatFun_iff_wt {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    IsBalanced (concatFun g h) ↔ wt g + wt h = 2 ^ n := by
  rw [isBalanced_iff_two_mul_wt, wt_concatFun, Nat.pow_succ']
  omega

/-- A concatenation $g \parallel h$ is balanced and monotone if and only if $g$ and $h$ are
monotone, $g \le h$, and $\mathsf{wt}(g) + \mathsf{wt}(h) = 2^n$. -/
theorem isBalanced_and_monotone_concatFun_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    (IsBalanced (concatFun g h) ∧ Monotone (concatFun g h)) ↔
      Monotone g ∧ Monotone h ∧ g ≤ h ∧ wt g + wt h = 2 ^ n := by
  rw [isBalanced_concatFun_iff_wt, monotone_concatFun_iff]
  tauto

/-- The number $\mathsf{BM}_{n+1}$ of balanced monotone $(n+1)$-variable Boolean functions equals
the number of pairs $(g, h)$ of monotone $n$-variable functions with $g \le h$ and
$\mathsf{wt}(g) + \mathsf{wt}(h) = 2^n$. -/
theorem countBM_succ_eq_card_pairs (n : ℕ) :
    countBM (n + 1) = Nat.card
      {p : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) //
        Monotone p.1 ∧ Monotone p.2 ∧ p.1 ≤ p.2 ∧ wt p.1 + wt p.2 = 2 ^ n} := by
  let e : {f : (Fin (n + 1) → Bool) → Bool // f ∈ propBalancedMonotone (n + 1)} ≃
      {p : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) //
        Monotone p.1 ∧ Monotone p.2 ∧ p.1 ≤ p.2 ∧ wt p.1 + wt p.2 = 2 ^ n} :=
    { toFun := fun f ↦
        ⟨(fun y ↦ f.1 (Fin.cons false y), fun y ↦ f.1 (Fin.cons true y)), by
          have hf := f.2
          rw [mem_propBalancedMonotone_iff, ← concatFun_eta f.1] at hf
          exact isBalanced_and_monotone_concatFun_iff.mp hf⟩
      invFun := fun p ↦ ⟨concatFun p.1.1 p.1.2, by
        rw [mem_propBalancedMonotone_iff, isBalanced_and_monotone_concatFun_iff]
        exact p.2⟩
      left_inv := fun f ↦ Subtype.ext (concatFun_eta f.1)
      right_inv := fun ⟨⟨g, h⟩, _⟩ ↦ Subtype.ext (Prod.ext (by ext y; simp) (by ext y; simp)) }
  rw [countBM_def, propCount_def]
  exact Nat.card_congr e

/-- Weight-grouped pair formula for $\mathsf{BM}_{n+1}$: partitioning by $w = \mathsf{wt}(g) \in
\{0, \dots, 2^n\}$, $\mathsf{BM}_{n+1}$ equals the sum over $w$ of the number of monotone pairs
$(g, h)$ with $\mathsf{wt}(g) = w$, $\mathsf{wt}(h) = 2^n - w$, and $g \le h$. -/
theorem countBM_succ_eq_sum_pairs (n : ℕ) :
    countBM (n + 1) = ∑ w ∈ Finset.range (2 ^ n + 1), Nat.card
      {p : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) //
        Monotone p.1 ∧ Monotone p.2 ∧ wt p.1 = w ∧ wt p.2 = 2 ^ n - w ∧ p.1 ≤ p.2} := by
  classical
  let e : {p : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) //
        Monotone p.1 ∧ Monotone p.2 ∧ p.1 ≤ p.2 ∧ wt p.1 + wt p.2 = 2 ^ n} ≃
      Σ w : Finset.range (2 ^ n + 1),
        {p : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) //
          Monotone p.1 ∧ Monotone p.2 ∧ wt p.1 = w.1 ∧ wt p.2 = 2 ^ n - w.1 ∧ p.1 ≤ p.2} :=
    { toFun := fun x ↦
        ⟨⟨wt x.1.1, Finset.mem_range.mpr (by have := x.2.2.2.2; omega)⟩,
          ⟨x.1, x.2.1, x.2.2.1, rfl, by dsimp; have := x.2.2.2.2; omega, x.2.2.2.1⟩⟩
      invFun := fun x ↦
        ⟨x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.2, by
          have hw : x.1.1 ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp x.1.2)
          have h1 := x.2.2.2.2.1
          have h2 := x.2.2.2.2.2.1
          omega⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨w, hw⟩, ⟨p, hg, hh, hwg, hwh, hle⟩⟩ ↦ by
        refine Sigma.ext (Subtype.ext hwg) ((Subtype.heq_iff_coe_eq fun q ↦ ?_).mpr rfl)
        dsimp at hwg ⊢
        rw [hwg] }
  rw [countBM_succ_eq_card_pairs, Nat.card_congr e, Nat.card_sigma,
    Finset.univ_eq_attach, Finset.sum_attach (Finset.range (2 ^ n + 1)) (fun w ↦
      Nat.card {p : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) //
        Monotone p.1 ∧ Monotone p.2 ∧ wt p.1 = w ∧ wt p.2 = 2 ^ n - w ∧ p.1 ≤ p.2})]

/-- By weight symmetry $\mathsf{M}_{n, 2^n - w} = \mathsf{M}_{n, w}$, the candidate pair count
$\sum_{w = 0}^{2^n} \mathsf{M}_{n, w} \mathsf{M}_{n, 2^n - w}$ equals
$\sum_{w = 0}^{2^n} \mathsf{M}_{n, w}^2$. -/
theorem sum_countMWeight_mul_symm (n : ℕ) :
    ∑ w ∈ Finset.range (2 ^ n + 1), countMWeight n w * countMWeight n (2 ^ n - w) =
      ∑ w ∈ Finset.range (2 ^ n + 1), countMWeight n w ^ 2 := by
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwle : w ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  rw [← countMWeight_symm hwle, sq]

/-- The number $\mathsf{BM}_{n+1}$ of balanced monotone $(n+1)$-variable functions is bounded
above by the sum-of-squares candidate-pair count $\sum_{w = 0}^{2^n} \mathsf{M}_{n, w}^2$. -/
theorem countBM_succ_le_sum_countMWeight_sq (n : ℕ) :
    countBM (n + 1) ≤ ∑ w ∈ Finset.range (2 ^ n + 1), countMWeight n w ^ 2 := by
  rw [countBM_succ_eq_sum_pairs, ← sum_countMWeight_mul_symm]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  let ι : {p : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) //
        Monotone p.1 ∧ Monotone p.2 ∧ wt p.1 = w ∧ wt p.2 = 2 ^ n - w ∧ p.1 ≤ p.2} →
      {g : (Fin n → Bool) → Bool // Monotone g ∧ wt g = w} ×
        {h : (Fin n → Bool) → Bool // Monotone h ∧ wt h = 2 ^ n - w} :=
    fun p ↦ (⟨p.1.1, p.2.1, p.2.2.2.1⟩, ⟨p.1.2, p.2.2.1, p.2.2.2.2.1⟩)
  have hinj : Function.Injective ι := by
    rintro ⟨⟨g₁, h₁⟩, _⟩ ⟨⟨g₂, h₂⟩, _⟩ h
    have h1 : g₁ = g₂ := congr_arg (fun q ↦ q.1.1) h
    have h2 : h₁ = h₂ := congr_arg (fun q ↦ q.2.1) h
    exact Subtype.ext (Prod.ext h1 h2)
  have hle : Nat.card _ ≤ Nat.card
      ({g : (Fin n → Bool) → Bool // Monotone g ∧ wt g = w} ×
        {h : (Fin n → Bool) → Bool // Monotone h ∧ wt h = 2 ^ n - w}) :=
    Nat.card_le_card_of_injective ι hinj
  rw [Nat.card_prod, ← countMWeight_def, ← countMWeight_def] at hle
  exact hle

/-- Partitioning $n$-variable monotone Boolean functions by Hamming weight gives
$\sum_{w = 0}^{2^n} \mathsf{M}_{n, w} = \mathsf{M}_n$. -/
theorem sum_countMWeight_eq_countM (n : ℕ) :
    ∑ w ∈ Finset.range (2 ^ n + 1), countMWeight n w = countM n := by
  classical
  let e : {f : (Fin n → Bool) → Bool // Monotone f} ≃
      Σ w : Finset.range (2 ^ n + 1),
        {f : (Fin n → Bool) → Bool // Monotone f ∧ wt f = w.1} :=
    { toFun := fun x ↦
        ⟨⟨wt x.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le_two_pow x.1))⟩, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun x ↦ ⟨x.2.1, x.2.2.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨w, hw⟩, ⟨f, hf, hwf⟩⟩ ↦ by
        refine Sigma.ext (Subtype.ext hwf) ((Subtype.heq_iff_coe_eq fun q ↦ ?_).mpr rfl)
        dsimp at hwf ⊢
        rw [hwf] }
  have hcard : countM n = Nat.card {f : (Fin n → Bool) → Bool // Monotone f} := by
    rw [countM_def, propCount_def]
    simp only [mem_propMonotone_iff]
  rw [hcard, Nat.card_congr e, Nat.card_sigma, Finset.univ_eq_attach]
  simp only [countMWeight_def]
  exact (Finset.sum_attach (Finset.range (2 ^ n + 1)) (fun w ↦
    Nat.card {f : (Fin n → Bool) → Bool // Monotone f ∧ wt f = w})).symm

/-- The weight-grouped pair count $\sum_{w = 0}^{2^n} \mathsf{M}_{n, w}^2$ never exceeds the
unpartitioned pair count $\mathsf{M}_n^2$, giving $\mathsf{BM}_{n+1} \le \mathsf{M}_n^2$. -/
theorem countBM_succ_le_countM_sq (n : ℕ) :
    countBM (n + 1) ≤ countM n ^ 2 := by
  refine (countBM_succ_le_sum_countMWeight_sq n).trans ?_
  rw [← sum_countMWeight_eq_countM n, sq]
  have hsq : ∀ s : Finset ℕ, ∀ c : ℕ → ℕ, ∑ x ∈ s, c x ^ 2 ≤ (∑ x ∈ s, c x) * ∑ x ∈ s, c x := by
    intro s c
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [sq]
    exact Nat.mul_le_mul_left (c w) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw)
  exact hsq (Finset.range (2 ^ n + 1)) (countMWeight n)

/-! ### Non-Degeneracy of Concatenations (Remark 3) -/

/-- A concatenation $g \parallel h$ is non-degenerate on its leading variable $0$ if and only if
$g \ne h$. -/
lemma isNonDegenerateAt_concatFun_zero_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    IsNonDegenerateAt (concatFun g h) 0 ↔ g ≠ h := by
  rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]
  simp only [update_zero_eq_cons_tail, concatFun_cons_true, concatFun_cons_false]
  refine ⟨fun ⟨x, hx⟩ heq ↦ hx (by rw [heq]), fun hne ↦ ?_⟩
  have hex : ∃ y : Fin n → Bool, h y ≠ g y := by
    by_contra hall
    push Not at hall
    exact hne (funext fun y ↦ (hall y).symm)
  obtain ⟨y, hy⟩ := hex
  exact ⟨Fin.cons false y, by simpa using hy⟩

/-- A concatenation $g \parallel h$ is non-degenerate on coordinate $i + 1$ if and only if at
least one of $g$ or $h$ is non-degenerate on coordinate $i$. -/
lemma isNonDegenerateAt_concatFun_succ_iff {n : ℕ} {g h : (Fin n → Bool) → Bool}
    {i : Fin n} :
    IsNonDegenerateAt (concatFun g h) i.succ ↔
      IsNonDegenerateAt g i ∨ IsNonDegenerateAt h i := by
  simp only [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff,
    update_succ_eq_cons_update_tail, concatFun_apply, Fin.cons_zero, Fin.tail_cons]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hgh ↦ ?_⟩
  · cases hx0 : x 0
    · exact Or.inl ⟨Fin.tail x, by simpa [hx0] using hx⟩
    · exact Or.inr ⟨Fin.tail x, by simpa [hx0] using hx⟩
  · rcases hgh with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨Fin.cons false y, by simpa using hy⟩
    · exact ⟨Fin.cons true y, by simpa using hy⟩

/-- A concatenation $g \parallel h$ is non-degenerate on all $n + 1$ variables if and only if
$g \ne h$ and for every coordinate $i$, at least one of $g$ or $h$ is non-degenerate on $i$. -/
theorem isNonDegenerate_concatFun_iff {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    IsNonDegenerate (concatFun g h) ↔
      g ≠ h ∧ ∀ i : Fin n, IsNonDegenerateAt g i ∨ IsNonDegenerateAt h i := by
  rw [isNonDegenerate_def]
  refine ⟨fun hnd ↦ ⟨isNonDegenerateAt_concatFun_zero_iff.mp (hnd 0), fun i ↦
    isNonDegenerateAt_concatFun_succ_iff.mp (hnd i.succ)⟩, fun ⟨hne, hcoord⟩ j ↦ ?_⟩
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact isNonDegenerateAt_concatFun_zero_iff.mpr hne
  · exact isNonDegenerateAt_concatFun_succ_iff.mpr (hcoord i)

/-- If $g$ and $h$ are distinct non-degenerate $n$-variable Boolean functions, then $g \parallel h$
is non-degenerate. -/
theorem isNonDegenerate_concatFun_of_ne_of_isNonDegenerate {n : ℕ}
    {g h : (Fin n → Bool) → Bool} (hg : IsNonDegenerate g) (hh : IsNonDegenerate h)
    (hne : g ≠ h) :
    IsNonDegenerate (concatFun g h) := by
  rw [isNonDegenerate_def] at hg hh
  exact isNonDegenerate_concatFun_iff.mpr
    ⟨hne, fun i ↦ if i.1 % 2 = 0 then Or.inl (hg i) else Or.inr (hh i)⟩

/-- First witness function for the non-degeneracy concatenation remark: the $2$-variable constant
`false` function (`0000`). -/
def remNdNotG : (Fin 2 → Bool) → Bool := fun _ ↦ false

/-- Second witness function for the non-degeneracy concatenation remark: the $2$-variable AND
function (`0001`). -/
def remNdNotH : (Fin 2 → Bool) → Bool := fun x ↦ x 0 && x 1

/-- The concrete witness pair `(remNdNotG, remNdNotH)` exhibits a degenerate $2$-variable monotone
function `0000` and a non-degenerate $2$-variable monotone function `0001` with $g \le h$ whose
concatenation `00000001` is the $3$-variable AND function, which is both monotone and
non-degenerate. -/
theorem remNdNot_witness :
    ¬ IsNonDegenerate remNdNotG ∧
      IsNonDegenerate remNdNotH ∧
      Monotone remNdNotG ∧
      Monotone remNdNotH ∧
      remNdNotG ≤ remNdNotH ∧
      concatFun remNdNotG remNdNotH = (fun x : Fin 3 → Bool ↦ x 0 && x 1 && x 2) ∧
      Monotone (concatFun remNdNotG remNdNotH) ∧
      IsNonDegenerate (concatFun remNdNotG remNdNotH) ∧
      bitString remNdNotG = ![false, false, false, false] ∧
      bitString remNdNotH = ![false, false, false, true] ∧
      bitString (concatFun remNdNotG remNdNotH) =
        ![false, false, false, false, false, false, false, true] := by
  have hnotg : ¬ IsNonDegenerate remNdNotG := by
    intro hnd
    rw [isNonDegenerate_def] at hnd
    obtain ⟨x, hx⟩ := mem_pivotalCoords_iff.mp
      (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 0))
    exact hx rfl
  have hndh : IsNonDegenerate remNdNotH := by
    rw [isNonDegenerate_def]
    intro i
    rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]
    fin_cases i <;> exact ⟨fun _ ↦ true, by simp [remNdNotH]⟩
  have hmg : Monotone remNdNotG := fun _ _ _ ↦ le_rfl
  have hmh : Monotone remNdNotH := by
    intro x y hxy
    have h0 := hxy 0
    have h1 := hxy 1
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp_all [remNdNotH]
  have hle : remNdNotG ≤ remNdNotH := fun _ ↦ Bool.false_le _
  have hconcat_eq :
      concatFun remNdNotG remNdNotH = (fun x : Fin 3 → Bool ↦ x 0 && x 1 && x 2) := by
    ext x
    cases hx0 : x 0
    · simp [remNdNotG, hx0]
    · simp only [concatFun_apply, hx0, ↓reduceIte, remNdNotH, Bool.true_and]
      rfl
  have hmconcat : Monotone (concatFun remNdNotG remNdNotH) :=
    monotone_concatFun_iff.mpr ⟨hmg, hmh, hle⟩
  have hndconcat : IsNonDegenerate (concatFun remNdNotG remNdNotH) := by
    refine isNonDegenerate_concatFun_iff.mpr ⟨?_, fun i ↦ ?_⟩
    · intro heq
      have h1 := congr_fun heq (fun _ ↦ true)
      simp [remNdNotG, remNdNotH] at h1
    · rw [isNonDegenerate_def] at hndh
      exact Or.inr (hndh i)
  have hbsG : bitString remNdNotG = ![false, false, false, false] := by
    ext k; simp only [bitString_apply, remNdNotG]; fin_cases k <;> rfl
  have hbsH : bitString remNdNotH = ![false, false, false, true] := by
    ext k; fin_cases k <;> simp only [bitString_apply, remNdNotH]; all_goals decide
  have hbsC : bitString (concatFun remNdNotG remNdNotH) =
      ![false, false, false, false, false, false, false, true] := by
    rw [hconcat_eq]; ext k; fin_cases k <;> simp only [bitString_apply]; all_goals decide
  exact ⟨hnotg, hndh, hmg, hmh, hle, hconcat_eq, hmconcat, hndconcat, hbsG, hbsH, hbsC⟩

/-- Existential summary showing that a degenerate monotone function and a non-degenerate monotone
function can concatenate to a non-degenerate monotone function. -/
theorem exists_degenerate_concatFun_monotone_isNonDegenerate :
    ∃ g h : (Fin 2 → Bool) → Bool,
      ¬ IsNonDegenerate g ∧ Monotone g ∧ Monotone h ∧ g ≤ h ∧
        Monotone (concatFun g h) ∧ IsNonDegenerate (concatFun g h) := by
  have hw := remNdNot_witness
  exact ⟨remNdNotG, remNdNotH, hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1⟩

/-! ### Strict Inclusion of Balanced Monotone Functions and Small-$n$ Counts (Remark 4) -/

/-- For every $n \ge 0$, the balanced monotone $n$-variable Boolean functions form a strict subset
of all monotone $n$-variable Boolean functions (witnessed by the constant `false` function). -/
theorem propBalancedMonotone_ssubset_propMonotone (n : ℕ) :
    propBalancedMonotone n ⊂ propMonotone n := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun f hf ↦ ?_, fun heq ↦ ?_⟩
  · exact mem_propMonotone_iff.mpr (mem_propBalancedMonotone_iff.mp hf).2
  · have hfalse_mono : (fun _ : Fin n → Bool ↦ false) ∈ propMonotone n :=
      mem_propMonotone_iff.mpr fun _ _ _ ↦ le_rfl
    rw [← heq, mem_propBalancedMonotone_iff, isBalanced_iff_two_mul_wt] at hfalse_mono
    have hwt0 : wt (fun _ : Fin n → Bool ↦ false) = 0 := by
      rw [wt_def, boolSupport_const_false, Finset.card_empty]
    rw [hwt0] at hfalse_mono
    have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega

/-- For every $n \ge 0$, $\mathsf{BM}_n < \mathsf{M}_n$; in particular, generating all balanced
monotone $(n + 1)$-variable functions does not produce all monotone $(n + 1)$-variable functions
for a second iteration. -/
theorem countBM_lt_countM (n : ℕ) : countBM n < countM n := by
  classical
  rw [countBM_def, countM_def, propCount_def, propCount_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let ι : {f : (Fin n → Bool) → Bool // f ∈ propBalancedMonotone n} →
      {f : (Fin n → Bool) → Bool // f ∈ propMonotone n} :=
    fun f ↦ ⟨f.1, mem_propMonotone_iff.mpr (mem_propBalancedMonotone_iff.mp f.2).2⟩
  have hinj : Function.Injective ι := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    simp only [ι, Subtype.mk.injEq] at h
    exact Subtype.ext h
  have hex : ∃ y : {f : (Fin n → Bool) → Bool // f ∈ propMonotone n},
      y ∉ Set.range ι := by
    refine ⟨⟨fun _ ↦ false, mem_propMonotone_iff.mpr fun _ _ _ ↦ le_rfl⟩,
      fun ⟨⟨f, hf⟩, hfeq⟩ ↦ ?_⟩
    have hval : f = fun _ ↦ false := congr_arg Subtype.val hfeq
    have hbal : IsBalanced (fun _ : Fin n → Bool ↦ false) :=
      hval ▸ (mem_propBalancedMonotone_iff.mp hf).1
    rw [isBalanced_iff_two_mul_wt, wt_def, boolSupport_const_false, Finset.card_empty] at hbal
    have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega
  obtain ⟨y, hy⟩ := hex
  exact Fintype.card_lt_of_injective_of_notMem ι hinj hy

private lemma boolFun_fin_one_eq (f : (Fin 1 → Bool) → Bool) (x : Fin 1 → Bool) :
    f x = if x 0 then f (fun _ ↦ true) else f (fun _ ↦ false) := by
  cases hx : x 0
  · rw [show x = fun _ ↦ false by ext i; rw [Fin.fin_one_eq_zero i, hx]]; simp
  · rw [show x = fun _ ↦ true by ext i; rw [Fin.fin_one_eq_zero i, hx]]; simp

private lemma wt_fin_one (f : (Fin 1 → Bool) → Bool) :
    wt f = (if f (fun _ ↦ false) then 1 else 0) + (if f (fun _ ↦ true) then 1 else 0) := by
  have hf : f = concatFun (fun _ ↦ f (fun _ ↦ false)) (fun _ ↦ f (fun _ ↦ true)) := by
    ext x
    rw [boolFun_fin_one_eq f x]
    cases hx : x 0 <;> simp [hx]
  conv_lhs => rw [hf, wt_concatFun]
  have hwt_const : ∀ b : Bool, wt (fun _ : Fin 0 → Bool ↦ b) = if b then 1 else 0 := by
    intro b; cases b <;> simp [wt_def, boolSupport_def]
  rw [hwt_const, hwt_const]

private lemma eq_eval_zero_of_mem_propBalancedMonotone_one {f : (Fin 1 → Bool) → Bool}
    (hf : f ∈ propBalancedMonotone 1) : f = fun x ↦ x 0 := by
  rw [mem_propBalancedMonotone_iff, isBalanced_iff_two_mul_wt, wt_fin_one] at hf
  rcases hf with ⟨hwt, hmono⟩
  have hle : f (fun _ ↦ false) ≤ f (fun _ ↦ true) := hmono (fun _ ↦ Bool.false_le true)
  cases h0 : f (fun _ ↦ false) <;> cases h1 : f (fun _ ↦ true)
  · simp [h0, h1] at hwt
  · ext x; rw [boolFun_fin_one_eq f x, h0, h1]; cases x 0 <;> rfl
  · rw [h0, h1] at hle; exact absurd hle (by decide)
  · simp [h0, h1] at hwt

/-- At $n = 1$, the unique balanced monotone Boolean function is $x \mapsto x_0$, giving
$\mathsf{BM}_1 = 1$. -/
theorem countBM_one : countBM 1 = 1 := by
  have hmem : (fun x : Fin 1 → Bool ↦ x 0) ∈ propBalancedMonotone 1 := by
    rw [mem_propBalancedMonotone_iff]
    refine ⟨?_, fun _ _ hxy ↦ hxy 0⟩
    rw [isBalanced_iff_two_mul_wt, wt_fin_one]; simp
  let e : {f : (Fin 1 → Bool) → Bool // f ∈ propBalancedMonotone 1} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨fun x ↦ x 0, hmem⟩
      left_inv := fun ⟨f, hf⟩ ↦
        Subtype.ext (eq_eval_zero_of_mem_propBalancedMonotone_one hf).symm
      right_inv := fun () ↦ rfl }
  rw [countBM_def, propCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]

/-- At $n = 1$, the unique balanced monotone Boolean function $x \mapsto x_0$ is non-degenerate,
giving $\mathsf{nd}\text{-}\mathsf{BM}_1 = 1$. -/
theorem ndCountBM_one : ndCountBM 1 = 1 := by
  have hnd : IsNonDegenerate (fun x : Fin 1 → Bool ↦ x 0) := by
    rw [isNonDegenerate_def]
    intro i
    rw [Fin.fin_one_eq_zero i, isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]
    exact ⟨fun _ ↦ false, by decide⟩
  let e : {f : (Fin 1 → Bool) → Bool // IsNonDegenerate f ∧ f ∈ propBalancedMonotone 1} ≃
      {f : (Fin 1 → Bool) → Bool // f ∈ propBalancedMonotone 1} :=
    { toFun := fun f ↦ ⟨f.1, f.2.2⟩
      invFun := fun f ↦
        ⟨f.1, by rwa [eq_eval_zero_of_mem_propBalancedMonotone_one f.2], f.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [ndCountBM_def, ndPropCount_def, Nat.card_congr e, ← propCount_def, ← countBM_def,
    countBM_one]

private lemma monotone_fin_one_cases {g : (Fin 1 → Bool) → Bool} (hg : Monotone g) :
    g = (fun _ ↦ false) ∨ g = (fun x ↦ x 0) ∨ g = (fun _ ↦ true) := by
  have hle : g (fun _ ↦ false) ≤ g (fun _ ↦ true) := hg (fun _ ↦ Bool.false_le true)
  cases h0 : g (fun _ ↦ false) <;> cases h1 : g (fun _ ↦ true)
  · exact Or.inl (funext fun x ↦ by rw [boolFun_fin_one_eq g x, h0, h1]; cases x 0 <;> rfl)
  · exact Or.inr (Or.inl (funext fun x ↦ by rw [boolFun_fin_one_eq g x, h0, h1]; cases x 0 <;> rfl))
  · rw [h0, h1] at hle; exact absurd hle (by decide)
  · exact Or.inr (Or.inr (funext fun x ↦ by rw [boolFun_fin_one_eq g x, h0, h1]; cases x 0 <;> rfl))

private lemma eq_coord_of_mem_propBalancedMonotone_two {f : (Fin 2 → Bool) → Bool}
    (hf : f ∈ propBalancedMonotone 2) : (f = fun x ↦ x 0) ∨ (f = fun x ↦ x 1) := by
  rw [mem_propBalancedMonotone_iff, ← concatFun_eta f,
    isBalanced_and_monotone_concatFun_iff] at hf
  rcases hf with ⟨hg, hh, hle, hwt⟩
  have hwt_f : wt (fun _ : Fin 1 → Bool ↦ false) = 0 := by simp [wt_fin_one]
  have hwt_id : wt (fun x : Fin 1 → Bool ↦ x 0) = 1 := by simp [wt_fin_one]
  have hwt_t : wt (fun _ : Fin 1 → Bool ↦ true) = 2 := by simp [wt_fin_one]
  rcases monotone_fin_one_cases hg with hg0 | hg1 | hg2 <;>
    rcases monotone_fin_one_cases hh with hh0 | hh1 | hh2
  · rw [hg0, hh0, hwt_f] at hwt; omega
  · rw [hg0, hh1, hwt_f, hwt_id] at hwt; omega
  · refine Or.inl ?_
    rw [← concatFun_eta f, hg0, hh2]; ext x; cases hx0 : x 0 <;> simp [hx0]
  · rw [hg1, hh0, hwt_id, hwt_f] at hwt; omega
  · refine Or.inr ?_
    rw [← concatFun_eta f, hg1, hh1]; ext x
    cases hx0 : x 0 <;> simp only [concatFun_apply, hx0, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · rw [hg1, hh2, hwt_id, hwt_t] at hwt; omega
  · have hbad := hle (fun _ ↦ false); rw [hg2, hh0] at hbad; exact absurd hbad (by decide)
  · rw [hg2, hh1, hwt_t, hwt_id] at hwt; omega
  · rw [hg2, hh2, hwt_t] at hwt; omega

/-- At $n = 2$, the only balanced monotone Boolean functions are the two coordinate projections
$x \mapsto x_0$ and $x \mapsto x_1$, giving $\mathsf{BM}_2 = 2$. -/
theorem countBM_two : countBM 2 = 2 := by
  have hmem0 : (fun x : Fin 2 → Bool ↦ x 0) ∈ propBalancedMonotone 2 := by
    rw [mem_propBalancedMonotone_iff]
    refine ⟨?_, fun _ _ hxy ↦ hxy 0⟩
    rw [isBalanced_iff_two_mul_wt, show (fun x : Fin 2 → Bool ↦ x 0) =
      concatFun (fun _ : Fin 1 → Bool ↦ false) (fun _ : Fin 1 → Bool ↦ true) from by
        ext x; cases hx0 : x 0 <;> simp [hx0], wt_concatFun, wt_fin_one, wt_fin_one]
    simp
  have hmem1 : (fun x : Fin 2 → Bool ↦ x 1) ∈ propBalancedMonotone 2 := by
    rw [mem_propBalancedMonotone_iff]
    refine ⟨?_, fun _ _ hxy ↦ hxy 1⟩
    rw [isBalanced_iff_two_mul_wt, show (fun x : Fin 2 → Bool ↦ x 1) =
      concatFun (fun y : Fin 1 → Bool ↦ y 0) (fun y : Fin 1 → Bool ↦ y 0) from by
        ext x; cases hx0 : x 0 <;> simp only [concatFun_apply, hx0, Bool.false_eq_true, ↓reduceIte]
        <;> rfl, wt_concatFun, wt_fin_one]
    simp
  have hne : (fun x : Fin 2 → Bool ↦ x 0) ≠ (fun x : Fin 2 → Bool ↦ x 1) := by
    intro h; exact absurd (congr_fun h ![true, false]) (by decide)
  let e : {f : (Fin 2 → Bool) → Bool // f ∈ propBalancedMonotone 2} ≃ Bool :=
    { toFun := fun f ↦ decide (f.1 = fun x ↦ x 1)
      invFun := fun b ↦ if b then ⟨fun x ↦ x 1, hmem1⟩ else ⟨fun x ↦ x 0, hmem0⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        rcases eq_coord_of_mem_propBalancedMonotone_two hf with rfl | rfl <;> simp [hne]
      right_inv := fun b ↦ by cases b <;> simp [hne] }
  rw [countBM_def, propCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- At $n = 2$, both balanced monotone functions depend on only one variable, so
$\mathsf{nd}\text{-}\mathsf{BM}_2 = 0$. -/
theorem ndCountBM_two : ndCountBM 2 = 0 := by
  have hempty :
      IsEmpty {f : (Fin 2 → Bool) → Bool // IsNonDegenerate f ∧ f ∈ propBalancedMonotone 2} := by
    refine ⟨fun ⟨f, hnd, hf⟩ ↦ ?_⟩
    rw [isNonDegenerate_def] at hnd
    rcases eq_coord_of_mem_propBalancedMonotone_two hf with rfl | rfl
    · obtain ⟨_, hx⟩ :=
        mem_pivotalCoords_iff.mp (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 1))
      exact hx rfl
    · obtain ⟨_, hx⟩ :=
        mem_pivotalCoords_iff.mp (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 0))
      exact hx rfl
  rw [ndCountBM_def, ndPropCount_def]
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-! ### Recursive Monotone Function Generation (Section 3.1) -/

/-- Recursive generator producing all $n$-variable monotone Boolean functions by filtering pairs
$(g, h)$ of $(n - 1)$-variable monotone functions satisfying $g \le h$ and forming
$g \parallel h$. -/
noncomputable def genMonotone : (n : ℕ) → List ((Fin n → Bool) → Bool)
  | 0 => [fun _ ↦ false, fun _ ↦ true]
  | n + 1 =>
    let prev := genMonotone n
    prev.flatMap fun g ↦
      by classical exact
        (prev.filter (fun h ↦ decide (g ≤ h))).map fun h ↦ concatFun g h

lemma genMonotone_zero : genMonotone 0 = [fun _ ↦ false, fun _ ↦ true] := by
  rfl

lemma genMonotone_succ (n : ℕ) :
    genMonotone (n + 1) = (genMonotone n).flatMap fun g ↦
      by classical exact
        ((genMonotone n).filter (fun h ↦ decide (g ≤ h))).map fun h ↦ concatFun g h := by
  rfl

/-- Exact membership characterization of `genMonotone n`: `f ∈ genMonotone n` if and only if
`Monotone f`. -/
@[simp]
theorem mem_genMonotone_iff :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, f ∈ genMonotone n ↔ Monotone f
  | 0, f => by
    simp only [genMonotone_zero, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun _ ↦ monotone_zero f, fun _ ↦ ?_⟩
    cases h : f (fun i ↦ i.elim0)
    · exact Or.inl (funext fun x ↦ by rw [Subsingleton.elim x (fun i ↦ i.elim0), h])
    · exact Or.inr (funext fun x ↦ by rw [Subsingleton.elim x (fun i ↦ i.elim0), h])
  | n + 1, f => by
    classical
    rw [genMonotone_succ, List.mem_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, hmem⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨h, hh, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq] at hh
      exact monotone_concatFun_iff.mpr
        ⟨mem_genMonotone_iff.mp hg, mem_genMonotone_iff.mp hh.1, hh.2⟩
    · intro hf
      rw [← concatFun_eta f] at hf ⊢
      obtain ⟨hg, hh, hle⟩ := monotone_concatFun_iff.mp hf
      refine ⟨_, mem_genMonotone_iff.mpr hg, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
      exact List.mem_filter.mpr ⟨mem_genMonotone_iff.mpr hh, decide_eq_true_iff.mpr hle⟩

/-- The recursive monotone function list `genMonotone n` has no duplicate entries. -/
theorem genMonotone_nodup : ∀ (n : ℕ), (genMonotone n).Nodup
  | 0 => by
    rw [genMonotone_zero, List.nodup_cons, List.mem_singleton]
    refine ⟨fun h ↦ ?_, List.nodup_singleton _⟩
    have h0 := congr_fun h (fun i ↦ i.elim0)
    simp at h0
  | n + 1 => by
    classical
    rw [genMonotone_succ, List.nodup_flatMap]
    refine ⟨fun g _ ↦ ?_, ?_⟩
    · refine ((genMonotone_nodup n).filter _).map ?_
      intro h₁ h₂ heq
      exact (concatFun_inj.mp heq).2
    · refine (genMonotone_nodup n).imp fun {g₁ g₂} hne ↦
        List.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
      rw [List.mem_map] at hf₁ hf₂
      rcases hf₁ with ⟨h₁, _, rfl⟩
      rcases hf₂ with ⟨h₂, _, heq⟩
      exact hne (concatFun_inj.mp heq).1.symm

/-- The length of `genMonotone n` equals the $n$-th Dedekind number `countM n`. -/
theorem genMonotone_length_eq_countM (n : ℕ) : (genMonotone n).length = countM n := by
  have hnodup : (genMonotone n).Nodup := genMonotone_nodup n
  let e : {f : (Fin n → Bool) → Bool // f ∈ propMonotone n} ≃ Fin (genMonotone n).length :=
    { toFun := fun f ↦
        ⟨(genMonotone n).idxOf f.1,
          List.idxOf_lt_length_iff.mpr (mem_genMonotone_iff.mpr (mem_propMonotone_iff.mp f.2))⟩
      invFun := fun i ↦
        ⟨(genMonotone n)[i],
          mem_propMonotone_iff.mpr (mem_genMonotone_iff.mp (List.getElem_mem i.isLt))⟩
      left_inv := fun f ↦ Subtype.ext (List.getElem_idxOf _)
      right_inv := fun i ↦ Fin.ext (List.Nodup.idxOf_getElem hnodup i.1 i.isLt) }
  rw [countM_def, propCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Checking all pairs of $n$-variable monotone functions yields the quadratic upper bound
$\mathsf{M}_{n+1} \le \mathsf{M}_n^2$. -/
theorem countM_succ_le_countM_sq (n : ℕ) : countM (n + 1) ≤ countM n ^ 2 := by
  let ι : {f : (Fin (n + 1) → Bool) → Bool // f ∈ propMonotone (n + 1)} →
      {g : (Fin n → Bool) → Bool // g ∈ propMonotone n} ×
        {h : (Fin n → Bool) → Bool // h ∈ propMonotone n} := fun f ↦
    have hf : Monotone (concatFun (fun y ↦ f.1 (Fin.cons false y))
        (fun y ↦ f.1 (Fin.cons true y))) := by
      rw [concatFun_eta]; exact mem_propMonotone_iff.mp f.2
    have hgh := monotone_concatFun_iff.mp hf
    (⟨fun y ↦ f.1 (Fin.cons false y), mem_propMonotone_iff.mpr hgh.1⟩,
      ⟨fun y ↦ f.1 (Fin.cons true y), mem_propMonotone_iff.mpr hgh.2.1⟩)
  have hinj : Function.Injective ι := by
    intro f₁ f₂ heq
    have h1 : (fun y ↦ f₁.1 (Fin.cons false y)) = (fun y ↦ f₂.1 (Fin.cons false y)) :=
      congr_arg (fun p ↦ p.1.1) heq
    have h2 : (fun y ↦ f₁.1 (Fin.cons true y)) = (fun y ↦ f₂.1 (Fin.cons true y)) :=
      congr_arg (fun p ↦ p.2.1) heq
    refine Subtype.ext ?_
    rw [← concatFun_eta f₁.1, ← concatFun_eta f₂.1, h1, h2]
  have hle := Nat.card_le_card_of_injective ι hinj
  rw [Nat.card_prod, ← propCount_def, ← countM_def, ← propCount_def, ← countM_def] at hle
  rwa [sq]

end Papers.arxiv_2304_14069
