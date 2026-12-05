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

public import PaperLib.Combinatorics.BooleanFunction.MonotoneDecomposition
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Definitions, Operations, and Counts for Monotone and Unate Boolean Functions

This module formalizes the foundational definitions, Boolean function transformations, property
classes, variable-permutation equivalence relations, cardinalities, and $n = 0$ boundary properties
from Sections 1 and 2 of Biswas and Sarkar (`arXiv:2304.14069v1`), stated on the canonical Boolean
hypercube carrier `(Fin n → Bool) → Bool` and bridged to `Monotone`,
`BooleanFunction.boolSupport`, `BooleanFunction.flipCoord`, and `BooleanFunction.pivotalCoords`.

## Main declarations

- `Papers.arxiv_2304_14069.IsMonoIncAt`, `Papers.arxiv_2304_14069.IsMonoDecAt`,
  `Papers.arxiv_2304_14069.IsUnate`: coordinate monotonicity and local monotonicity (unateness),
  with `monotone_iff_forall_isMonoIncAt` bridging to Mathlib's `Monotone`.
- `Papers.arxiv_2304_14069.IsNonDegenerateAt`, `Papers.arxiv_2304_14069.IsNonDegenerate`:
  coordinatewise and global non-degeneracy, bridged to `BooleanFunction.pivotalCoords`.
- `Papers.arxiv_2304_14069.wt`, `Papers.arxiv_2304_14069.IsBalanced`: Hamming weight and
  balancedness of $n$-variable Boolean functions.
- `Papers.arxiv_2304_14069.bitString`, `Papers.arxiv_2304_14069.negFun`,
  `Papers.arxiv_2304_14069.revInput`, `Papers.arxiv_2304_14069.concatFun`,
  `Papers.arxiv_2304_14069.xorShift`: MSB-first bit-string representation, output negation
  $\overline{f}$, input complementation $f^r$, concatenation $g \parallel h$, and input XOR
  translation $f_{\bm{\alpha}}$.
- `Papers.arxiv_2304_14069.BoolProperty`, `Papers.arxiv_2304_14069.IsDummyInvariant`,
  `Papers.arxiv_2304_14069.IsPermClosed`, `Papers.arxiv_2304_14069.propCount`,
  `Papers.arxiv_2304_14069.ndPropCount`, `Papers.arxiv_2304_14069.equivPropCount`,
  `Papers.arxiv_2304_14069.ndEquivPropCount`: property families, invariance under dummy variables
  and variable permutations, and function/equivalence-class counting functionals for all named
  sub-classes (`A`, `B`, `M`, `BM`, `U`, `BU`, `M_{n,w}`, `U_{n,w}`).

## Source correspondence

`main.tex` (`arXiv:2304.14069v1`):

- Section 1 (`main.tex:136-155`): `IsMonoIncAt`, `IsMonoDecAt`, `IsUnate`,
  `monotone_iff_forall_isMonoIncAt`, `IsNonDegenerateAt`, `IsNonDegenerate`, `IsBalanced`,
  `permVars`, `VarsEquiv`.
- Section 2 (`main.tex:247-272`): `wt`, `bitString`, `negFun`, `revInput`,
  `bitString_revInput`, `concatFun`, `bitString_concatFun_castAdd`, `bitString_concatFun_natAdd`,
  `xorShift`, `BoolProperty`, `propCount`, `ndPropCount`.
- `\label{rem-n=0}` (`main.tex:286-289`): `card_boolFun_zero`, `isNonDegenerate_zero`,
  `monotone_zero`, `isUnate_zero`, `not_isBalanced_zero`, `countM_zero`, `countU_zero`,
  `ndCountM_zero`, `ndCountU_zero`, `countBM_zero`, `ndCountBM_zero`, `countBU_zero`,
  `ndCountBU_zero`.
- Section 2 (`main.tex:291-303, 398`): `countA`, `ndCountA`, `countB`, `ndCountB`, `countM`,
  `ndCountM`, `countBM`, `ndCountBM`, `countU`, `ndCountU`, `countBU`, `ndCountBU`,
  `countMWeight`, `countUWeight`.
- Subsection 2.1 (`main.tex:416-425, 440-451`): `varsSetoid`,
  `equivPropCount`, `ndEquivPropCount`, `equivCountA`, `ndEquivCountA`, `equivCountB`,
  `ndEquivCountB`, `equivCountM`, `ndEquivCountM`, `equivCountBM`, `ndEquivCountBM`,
  `equivCountU`, `ndEquivCountU`, `equivCountBU`, `ndEquivCountBU`, `equivCountM_zero`,
  `equivCountU_zero`, `ndEquivCountM_zero`, `ndEquivCountU_zero`, `equivCountB_zero`,
  `ndEquivCountB_zero`, `equivCountBM_zero`, `equivCountBU_zero`, `ndEquivCountBU_zero`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream statement notes.
-/

public section

namespace Papers.arxiv_2304_14069

open BooleanFunction

/-! ### Coordinate Monotonicity, Unateness, and Non-Degeneracy -/

/-- An $n$-variable Boolean function $f$ is monotone increasing in coordinate $i$ if setting the
$i$-th bit to `false` never exceeds setting the $i$-th bit to `true`. -/
def IsMonoIncAt {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∀ x : Fin n → Bool, f (Function.update x i false) ≤ f (Function.update x i true)

lemma isMonoIncAt_def {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    IsMonoIncAt f i =
      ∀ x : Fin n → Bool, f (Function.update x i false) ≤ f (Function.update x i true) := by
  rfl

@[simp, grind =]
lemma isMonoIncAt_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n} :
    IsMonoIncAt f i ↔
      ∀ x : Fin n → Bool, f (Function.update x i false) ≤ f (Function.update x i true) := by
  rfl

/-- An $n$-variable Boolean function $f$ is monotone decreasing in coordinate $i$ if setting the
$i$-th bit to `true` never exceeds setting the $i$-th bit to `false`. -/
def IsMonoDecAt {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∀ x : Fin n → Bool, f (Function.update x i true) ≤ f (Function.update x i false)

lemma isMonoDecAt_def {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    IsMonoDecAt f i =
      ∀ x : Fin n → Bool, f (Function.update x i true) ≤ f (Function.update x i false) := by
  rfl

@[simp, grind =]
lemma isMonoDecAt_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n} :
    IsMonoDecAt f i ↔
      ∀ x : Fin n → Bool, f (Function.update x i true) ≤ f (Function.update x i false) := by
  rfl

/-- An $n$-variable Boolean function $f$ is locally monotone (unate) if in every coordinate $i$ it
is either monotone increasing or monotone decreasing. -/
def IsUnate {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, IsMonoIncAt f i ∨ IsMonoDecAt f i

lemma isUnate_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsUnate f = ∀ i : Fin n, IsMonoIncAt f i ∨ IsMonoDecAt f i := by
  rfl

@[simp, grind =]
lemma isUnate_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsUnate f ↔ ∀ i : Fin n, IsMonoIncAt f i ∨ IsMonoDecAt f i := by
  rfl

private lemma le_of_forall_isMonoIncAt_aux {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : ∀ i : Fin n, IsMonoIncAt f i) :
    ∀ (k : ℕ) (x y : Fin n → Bool),
      (Finset.univ.filter (fun i ↦ x i ≠ y i)).card = k → x ≤ y → f x ≤ f y := by
  intro k
  induction k with
  | zero =>
    intro x y hcard _
    have hempty : Finset.univ.filter (fun i ↦ x i ≠ y i) = ∅ := Finset.card_eq_zero.mp hcard
    have hxy : x = y := by
      ext i
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j ↦ x j ≠ y j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    rw [hxy]
  | succ k ih =>
    intro x y hcard hxy
    have hpos : 0 < (Finset.univ.filter (fun i ↦ x i ≠ y i)).card := by
      rw [hcard]; exact Nat.succ_pos k
    obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp hpos
    have hne : x i ≠ y i := (Finset.mem_filter.mp hi_mem).2
    have hle_i : x i ≤ y i := hxy i
    have hxi : x i = false := by
      cases hx : x i <;> cases hy : y i
      · exact (hne (hx.trans hy.symm)).elim
      · rfl
      · rw [hx, hy] at hle_i; exact absurd hle_i (by decide)
      · exact (hne (hx.trans hy.symm)).elim
    have hyi : y i = true := by
      cases hy : y i
      · exact (hne (hxi.trans hy.symm)).elim
      · rfl
    let x' : Fin n → Bool := Function.update x i true
    have hstep1 : f x ≤ f x' := by
      have hux : Function.update x i false = x := by rw [← hxi, Function.update_eq_self]
      simpa [x', hux] using hf i x
    have hx'y : x' ≤ y := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [x', hyi]
      · simp [x', hj, hxy j]
    have hfilter : Finset.univ.filter (fun j ↦ x' j ≠ y j) =
        (Finset.univ.filter (fun j ↦ x j ≠ y j)).erase i := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [x', hyi]
      · simp [x', hj]
    have hcard' : (Finset.univ.filter (fun j ↦ x' j ≠ y j)).card = k := by
      rw [hfilter, Finset.card_erase_of_mem hi_mem, hcard]; omega
    exact hstep1.trans (ih x' y hcard' hx'y)

/-- Global order-monotonicity `Monotone f` on `Fin n → Bool` is equivalent to coordinatewise
monotone-increasing behavior in every variable $i \in \mathrm{Fin}\,n$. -/
theorem monotone_iff_forall_isMonoIncAt {n : ℕ} {f : (Fin n → Bool) → Bool} :
    Monotone f ↔ ∀ i : Fin n, IsMonoIncAt f i := by
  refine ⟨fun hf i x ↦ hf fun j ↦ ?_, fun hf x y hxy ↦
    le_of_forall_isMonoIncAt_aux hf _ x y rfl hxy⟩
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Every monotone Boolean function is unate. -/
theorem IsUnate.of_monotone {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) : IsUnate f :=
  fun i ↦ Or.inl (monotone_iff_forall_isMonoIncAt.mp hf i)

/-- An $n$-variable Boolean function $f$ is non-degenerate on variable $i$ if flipping coordinate
$i$ changes the output of $f$ at some input $\bm{\alpha} \in \{0, 1\}^n$. -/
def IsNonDegenerateAt {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ α : Fin n → Bool, f α ≠ f (flipCoord i α)

lemma isNonDegenerateAt_def {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    IsNonDegenerateAt f i = ∃ α : Fin n → Bool, f α ≠ f (flipCoord i α) := by
  rfl

/-- Non-degeneracy at coordinate $i$ coincides with membership in
`BooleanFunction.pivotalCoords`. -/
@[simp, grind =]
lemma isNonDegenerateAt_iff_mem_pivotalCoords {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n} :
    IsNonDegenerateAt f i ↔ i ∈ pivotalCoords f := by
  rw [IsNonDegenerateAt, mem_pivotalCoords_iff_exists_mem_sensitiveCoords]
  simp [mem_sensitiveCoords_iff]

/-- An $n$-variable Boolean function is non-degenerate if it is non-degenerate on all $n$
variables. -/
def IsNonDegenerate {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, IsNonDegenerateAt f i

lemma isNonDegenerate_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsNonDegenerate f = ∀ i : Fin n, IsNonDegenerateAt f i := by
  rfl

/-- Global non-degeneracy is equivalent to `BooleanFunction.pivotalCoords f = Finset.univ`. -/
@[simp, grind =]
lemma isNonDegenerate_iff_pivotalCoords_eq_univ {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsNonDegenerate f ↔ pivotalCoords f = Finset.univ := by
  simp [IsNonDegenerate, Finset.eq_univ_iff_forall]

/-- A Boolean function is simultaneously monotone increasing and monotone decreasing on coordinate
$i$ if and only if it is degenerate on coordinate $i$. -/
lemma isMonoIncAt_and_isMonoDecAt_iff_not_isNonDegenerateAt {n : ℕ}
    {f : (Fin n → Bool) → Bool} {i : Fin n} :
    (IsMonoIncAt f i ∧ IsMonoDecAt f i) ↔ ¬ IsNonDegenerateAt f i := by
  rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]
  push Not
  refine ⟨fun ⟨hinc, hdec⟩ x ↦ le_antisymm (hdec x) (hinc x), fun heq ↦ ?_⟩
  exact ⟨fun x ↦ by rw [heq x], fun x ↦ by rw [heq x]⟩

/-- A Boolean function is both monotone increasing and monotone decreasing in every variable if and
only if it is a constant function. -/
theorem forall_isMonoIncAt_and_isMonoDecAt_iff_const {n : ℕ} {f : (Fin n → Bool) → Bool} :
    (∀ i : Fin n, IsMonoIncAt f i ∧ IsMonoDecAt f i) ↔ ∃ b : Bool, f = fun _ ↦ b := by
  refine ⟨fun hall ↦ ?_, fun ⟨b, hb⟩ ↦ by subst hb; simp [IsMonoIncAt, IsMonoDecAt]⟩
  have hpiv : pivotalCoords f = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false, ← isNonDegenerateAt_iff_mem_pivotalCoords]
    exact isMonoIncAt_and_isMonoDecAt_iff_not_isNonDegenerateAt.mp (hall i)
  refine ⟨f (fun _ ↦ false), funext fun x ↦ ?_⟩
  exact eq_of_eqOn_pivotalCoords fun j hj ↦ absurd (hpiv ▸ hj) (Finset.notMem_empty j)

/-! ### Hamming Weight and Balancedness -/

/-- The Hamming weight $\mathsf{wt}(f)$ of an $n$-variable Boolean function $f$, defined as the
cardinality of its `true`-support `BooleanFunction.boolSupport f`. -/
def wt {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (boolSupport f).card

lemma wt_def {n : ℕ} (f : (Fin n → Bool) → Bool) : wt f = (boolSupport f).card := by
  rfl

lemma wt_le_two_pow {n : ℕ} (f : (Fin n → Bool) → Bool) : wt f ≤ 2 ^ n := by
  calc wt f = (boolSupport f).card := rfl
    _ ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
    _ = 2 ^ n := card_boolCube n

lemma wt_add_card_false_eq_two_pow {n : ℕ} (f : (Fin n → Bool) → Bool) :
    wt f + (Finset.univ.filter (fun x : Fin n → Bool ↦ f x = false)).card = 2 ^ n := by
  rw [wt_def, boolSupport_def]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
    (p := fun x ↦ f x = true)
  simpa [card_boolCube n] using h

/-- An $n$-variable Boolean function is balanced if it takes the values `true` and `false` an equal
number of times across $\{0, 1\}^n$. -/
def IsBalanced {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  (Finset.univ.filter (fun x : Fin n → Bool ↦ f x = true)).card =
    (Finset.univ.filter (fun x : Fin n → Bool ↦ f x = false)).card

lemma isBalanced_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsBalanced f =
      ((Finset.univ.filter (fun x : Fin n → Bool ↦ f x = true)).card =
        (Finset.univ.filter (fun x : Fin n → Bool ↦ f x = false)).card) := by
  rfl

@[simp, grind =]
lemma isBalanced_iff_two_mul_wt {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsBalanced f ↔ 2 * wt f = 2 ^ n := by
  have hsum := wt_add_card_false_eq_two_pow f
  rw [IsBalanced, ← boolSupport_def, ← wt_def]
  omega

lemma isBalanced_iff_wt_eq {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool} :
    IsBalanced f ↔ wt f = 2 ^ (n - 1) := by
  rw [isBalanced_iff_two_mul_wt]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_of_le' hn
  simp [Nat.pow_succ']

/-! ### Bit-String Representation and Boolean Operations -/

/-- The length-$2^n$ bit-string representation $f_0 \cdots f_{2^n - 1}$ of an $n$-variable Boolean
function $f$, indexed via the MSB-first binary bijection `BooleanFunction.boolCubeEquivFin n`. -/
noncomputable def bitString {n : ℕ} (f : (Fin n → Bool) → Bool) : Fin (2 ^ n) → Bool :=
  fun k ↦ f ((boolCubeEquivFin n).symm k)

lemma bitString_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    bitString f = fun k ↦ f ((boolCubeEquivFin n).symm k) := by
  rfl

@[simp, grind =]
lemma bitString_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (k : Fin (2 ^ n)) :
    bitString f k = f ((boolCubeEquivFin n).symm k) := by
  rfl

lemma bitString_boolCubeEquivFin {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    bitString f (boolCubeEquivFin n x) = f x := by
  simp

lemma bitString_inj {n : ℕ} {f g : (Fin n → Bool) → Bool} :
    bitString f = bitString g ↔ f = g := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congr_fun h (boolCubeEquivFin n x)

lemma le_iff_bitString_le {n : ℕ} {g h : (Fin n → Bool) → Bool} :
    g ≤ h ↔ bitString g ≤ bitString h := by
  refine ⟨fun hle k ↦ hle _, fun hle x ↦ ?_⟩
  simpa using hle (boolCubeEquivFin n x)

/-- Output negation $\overline{f}$ of an $n$-variable Boolean function. -/
def negFun {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  !(f x)

lemma negFun_def {n : ℕ} (f : (Fin n → Bool) → Bool) : negFun f = fun x ↦ !(f x) := by
  rfl

@[simp, grind =]
lemma negFun_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    negFun f x = !(f x) := by
  rfl

@[simp]
lemma negFun_negFun {n : ℕ} (f : (Fin n → Bool) → Bool) : negFun (negFun f) = f := by
  ext x; simp

@[simp]
lemma wt_negFun {n : ℕ} (f : (Fin n → Bool) → Bool) : wt (negFun f) = 2 ^ n - wt f := by
  have hsum := wt_add_card_false_eq_two_pow f
  have heq : boolSupport (negFun f) = Finset.univ.filter (fun x ↦ f x = false) := by
    ext x; simp [mem_boolSupport_iff]
  rw [wt_def, heq]
  omega

lemma isBalanced_negFun_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsBalanced (negFun f) ↔ IsBalanced f := by
  have hle := wt_le_two_pow f
  simp only [isBalanced_iff_two_mul_wt, wt_negFun]
  omega

@[simp]
lemma pivotalCoords_negFun {n : ℕ} (f : (Fin n → Bool) → Bool) :
    pivotalCoords (negFun f) = pivotalCoords f := by
  ext i; simp [mem_pivotalCoords_iff]

lemma isNonDegenerate_negFun_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsNonDegenerate (negFun f) ↔ IsNonDegenerate f := by
  simp

/-- Input complementation $f^r(x_1, \dots, x_n) = f(\overline{x}_1, \dots, \overline{x}_n)$. -/
def revInput {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  f (fun i ↦ !(x i))

lemma revInput_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    revInput f = fun x ↦ f (fun i ↦ !(x i)) := by
  rfl

@[simp, grind =]
lemma revInput_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    revInput f x = f (fun i ↦ !(x i)) := by
  rfl

@[simp]
lemma revInput_revInput {n : ℕ} (f : (Fin n → Bool) → Bool) : revInput (revInput f) = f := by
  ext x; simp

@[simp]
lemma wt_revInput {n : ℕ} (f : (Fin n → Bool) → Bool) : wt (revInput f) = wt f := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i ↦ !(x i)
      invFun := fun x i ↦ !(x i)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun x ↦ by ext i; simp }
  rw [wt_def, wt_def, boolSupport_def, boolSupport_def]
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ by simpa [e] using hx)
    (fun x₁ _ x₂ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, by simpa [e] using hy, e.apply_symm_apply y⟩)

private lemma boolCubeEquivFin_not : ∀ (n : ℕ) (x : Fin n → Bool),
    boolCubeEquivFin n (fun i ↦ !(x i)) = Fin.rev (boolCubeEquivFin n x)
  | 0, _ => by ext; simp
  | n + 1, x => by
    have ih := boolCubeEquivFin_not n (Fin.tail x)
    have htail : (Fin.tail fun i : Fin (n + 1) ↦ !(x i)) = fun i : Fin n ↦ !(Fin.tail x i) :=
      rfl
    ext
    simp only [boolCubeEquivFin_succ_apply, htail, ih, finProdFinEquiv,
      Equiv.coe_fn_mk, Fin.val_rev]
    have hlt : (boolCubeEquivFin n (Fin.tail x)).val < 2 ^ n :=
      (boolCubeEquivFin n (Fin.tail x)).isLt
    cases hx0 : x 0 <;> simp [finTwoEquiv] <;> omega

/-- The bit-string representation of $f^r$ is the reverse of the bit-string representation of $f$.
-/
theorem bitString_revInput {n : ℕ} (f : (Fin n → Bool) → Bool) (k : Fin (2 ^ n)) :
    bitString (revInput f) k = bitString f (Fin.rev k) := by
  have hrev : (boolCubeEquivFin n).symm (Fin.rev k) =
      fun i ↦ !((boolCubeEquivFin n).symm k i) := by
    apply (boolCubeEquivFin n).injective
    rw [(boolCubeEquivFin n).apply_symm_apply, boolCubeEquivFin_not,
      (boolCubeEquivFin n).apply_symm_apply]
  rw [bitString_apply, revInput_apply, bitString_apply, hrev]

/-- Concatenation $f = g \parallel h$ of two $n$-variable Boolean functions into an
$(n + 1)$-variable Boolean function via $\overline{x}_1 g(x_2, \dots, x_{n+1}) \oplus
x_1 h(x_2, \dots, x_{n+1})$. -/
def concatFun {n : ℕ} (g h : (Fin n → Bool) → Bool) (x : Fin (n + 1) → Bool) : Bool :=
  xor ((!x 0) && g (Fin.tail x)) (x 0 && h (Fin.tail x))

lemma concatFun_def {n : ℕ} (g h : (Fin n → Bool) → Bool) :
    concatFun g h = fun x ↦ xor ((!x 0) && g (Fin.tail x)) (x 0 && h (Fin.tail x)) := by
  rfl

@[simp, grind =]
lemma concatFun_apply {n : ℕ} (g h : (Fin n → Bool) → Bool) (x : Fin (n + 1) → Bool) :
    concatFun g h x = if x 0 then h (Fin.tail x) else g (Fin.tail x) := by
  cases hx : x 0 <;> simp [concatFun, hx]

lemma concatFun_cons_false {n : ℕ} (g h : (Fin n → Bool) → Bool) (y : Fin n → Bool) :
    concatFun g h (Fin.cons false y) = g y := by
  simp

lemma concatFun_cons_true {n : ℕ} (g h : (Fin n → Bool) → Bool) (y : Fin n → Bool) :
    concatFun g h (Fin.cons true y) = h y := by
  simp

@[simp]
lemma concatFun_eta {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) :
    concatFun (fun y ↦ f (Fin.cons false y)) (fun y ↦ f (Fin.cons true y)) = f := by
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  conv_rhs => rw [← hcons]
  cases hx : x 0 <;> simp [hx]

lemma concatFun_inj {n : ℕ} {g₁ h₁ g₂ h₂ : (Fin n → Bool) → Bool} :
    concatFun g₁ h₁ = concatFun g₂ h₂ ↔ g₁ = g₂ ∧ h₁ = h₂ := by
  refine ⟨fun h ↦ ⟨funext fun y ↦ ?_, funext fun y ↦ ?_⟩, fun ⟨hg, hh⟩ ↦ by rw [hg, hh]⟩
  · simpa using congr_fun h (Fin.cons false y)
  · simpa using congr_fun h (Fin.cons true y)

/-- The first half of `bitString (concatFun g h)` is `bitString g`. -/
theorem bitString_concatFun_castAdd {n : ℕ} (g h : (Fin n → Bool) → Bool) (k : Fin (2 ^ n)) :
    bitString (concatFun g h) (Fin.cast (by rw [Nat.pow_succ, mul_two]) (Fin.castAdd (2 ^ n) k)) =
      bitString g k := by
  have heq : (boolCubeEquivFin (n + 1)).symm
      (Fin.cast (by rw [Nat.pow_succ, mul_two]) (Fin.castAdd (2 ^ n) k)) =
      Fin.cons false ((boolCubeEquivFin n).symm k) := by
    apply (boolCubeEquivFin (n + 1)).injective
    rw [(boolCubeEquivFin (n + 1)).apply_symm_apply]
    ext
    simp [boolCubeEquivFin_succ_apply, finProdFinEquiv, finTwoEquiv]
  rw [bitString_apply, heq, concatFun_cons_false, bitString_apply]

/-- The second half of `bitString (concatFun g h)` is `bitString h`. -/
theorem bitString_concatFun_natAdd {n : ℕ} (g h : (Fin n → Bool) → Bool) (k : Fin (2 ^ n)) :
    bitString (concatFun g h) (Fin.cast (by rw [Nat.pow_succ, mul_two]) (Fin.natAdd (2 ^ n) k)) =
      bitString h k := by
  have heq : (boolCubeEquivFin (n + 1)).symm
      (Fin.cast (by rw [Nat.pow_succ, mul_two]) (Fin.natAdd (2 ^ n) k)) =
      Fin.cons true ((boolCubeEquivFin n).symm k) := by
    apply (boolCubeEquivFin (n + 1)).injective
    rw [(boolCubeEquivFin (n + 1)).apply_symm_apply]
    ext
    simp [boolCubeEquivFin_succ_apply, finProdFinEquiv, finTwoEquiv]
  rw [bitString_apply, heq, concatFun_cons_true, bitString_apply]

private lemma wt_eq_fintype_card {m : ℕ} (q : (Fin m → Bool) → Bool) :
    wt q = Fintype.card {z : Fin m → Bool // q z = true} := by
  rw [wt_def, boolSupport_def, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
      invFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
lemma wt_concatFun {n : ℕ} (g h : (Fin n → Bool) → Bool) :
    wt (concatFun g h) = wt g + wt h := by
  rw [wt_eq_fintype_card, wt_eq_fintype_card, wt_eq_fintype_card, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun x ↦ if hx : x.1 0 = false then
          Sum.inl ⟨Fin.tail x.1, by simpa [concatFun_apply, hx] using x.2⟩
        else
          Sum.inr ⟨Fin.tail x.1, by
            have hxt : x.1 0 = true := by cases h0 : x.1 0 <;> simp_all
            simpa [concatFun_apply, hxt] using x.2⟩
      invFun := Sum.elim
        (fun y ↦ ⟨Fin.cons false y.1, by simp [y.2]⟩)
        (fun y ↦ ⟨Fin.cons true y.1, by simp [y.2]⟩)
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext1
        cases h0 : x 0 <;> simp [h0] <;> simpa [h0] using Fin.cons_self_tail x
      right_inv := fun s ↦ by rcases s with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp }

/-- Input XOR translation $f_{\bm{\alpha}}(\mathbf{x}) = f(\mathbf{x} \oplus \bm{\alpha})$. -/
def xorShift {n : ℕ} (α : Fin n → Bool) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  f (fun i ↦ xor (x i) (α i))

lemma xorShift_def {n : ℕ} (α : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    xorShift α f = fun x ↦ f (fun i ↦ xor (x i) (α i)) := by
  rfl

@[simp, grind =]
lemma xorShift_apply {n : ℕ} (α : Fin n → Bool) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    xorShift α f x = f (fun i ↦ xor (x i) (α i)) := by
  rfl

@[simp]
lemma xorShift_false {n : ℕ} (f : (Fin n → Bool) → Bool) :
    xorShift (fun _ ↦ false) f = f := by
  ext x; simp

@[simp]
lemma xorShift_xorShift_self {n : ℕ} (α : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    xorShift α (xorShift α f) = f := by
  ext x
  simp only [xorShift_apply]
  congr 1
  ext i
  cases x i <;> cases α i <;> rfl

@[simp]
lemma wt_xorShift {n : ℕ} (α : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    wt (xorShift α f) = wt f := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i ↦ xor (x i) (α i)
      invFun := fun x i ↦ xor (x i) (α i)
      left_inv := fun x ↦ funext fun i ↦ by dsimp; cases x i <;> cases α i <;> rfl
      right_inv := fun x ↦ funext fun i ↦ by dsimp; cases x i <;> cases α i <;> rfl }
  rw [wt_def, wt_def, boolSupport_def, boolSupport_def]
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ by simpa [e] using hx)
    (fun x₁ _ x₂ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, by simpa [e] using hy, e.apply_symm_apply y⟩)

lemma isBalanced_xorShift_iff {n : ℕ} (α : Fin n → Bool) {f : (Fin n → Bool) → Bool} :
    IsBalanced (xorShift α f) ↔ IsBalanced f := by
  simp [isBalanced_iff_two_mul_wt]

@[simp]
lemma pivotalCoords_xorShift {n : ℕ} (α : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    pivotalCoords (xorShift α f) = pivotalCoords f := by
  ext i
  simp only [← isNonDegenerateAt_iff_mem_pivotalCoords, IsNonDegenerateAt]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨fun j ↦ xor (x j) (α j), ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨fun j ↦ xor (x j) (α j), ?_⟩⟩
  · have hflip : (fun j ↦ xor (flipCoord i x j) (α j)) = flipCoord i (fun j ↦ xor (x j) (α j)) := by
      ext j
      by_cases hj : j = i
      · subst hj; cases hxj : x j <;> cases hαj : α j <;> simp [flipCoord_same, hxj, hαj]
      · simp [flipCoord_of_ne _ hj]
    simpa [hflip] using hx
  · have h1 : (fun j ↦ xor (xor (x j) (α j)) (α j)) = x := by
      ext j; cases x j <;> cases α j <;> rfl
    have h2 : (fun j ↦ xor (flipCoord i (fun k ↦ xor (x k) (α k)) j) (α j)) = flipCoord i x := by
      ext j
      by_cases hj : j = i
      · subst hj; cases hxj : x j <;> cases hαj : α j <;> simp [flipCoord_same, hxj, hαj]
      · rw [flipCoord_of_ne _ hj, flipCoord_of_ne _ hj]
        cases x j <;> cases α j <;> rfl
    simpa only [xorShift_apply, h1, h2] using hx

lemma isNonDegenerate_xorShift_iff {n : ℕ} (α : Fin n → Bool) {f : (Fin n → Bool) → Bool} :
    IsNonDegenerate (xorShift α f) ↔ IsNonDegenerate f := by
  simp

/-! ### Variable Permutations, Properties, and Counting Functionals -/

/-- Variable permutation action $f^\pi(x_1, \dots, x_n) = f(x_{\pi(1)}, \dots, x_{\pi(n)})$. -/
def permVars {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Bool :=
  f (x ∘ π)

lemma permVars_def {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    permVars π f = fun x ↦ f (x ∘ π) := by
  rfl

@[simp, grind =]
lemma permVars_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    permVars π f x = f (x ∘ π) := by
  rfl

@[simp]
lemma permVars_refl {n : ℕ} (f : (Fin n → Bool) → Bool) :
    permVars (Equiv.refl (Fin n)) f = f := by
  rfl

lemma permVars_trans {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    permVars π₂ (permVars π₁ f) = permVars (π₁.trans π₂) f := by
  rfl

@[simp]
lemma wt_permVars {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    wt (permVars π f) = wt f := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x ↦ x ∘ π
      invFun := fun y ↦ y ∘ π.symm
      left_inv := fun x ↦ by ext k; simp
      right_inv := fun y ↦ by ext k; simp }
  rw [wt_def, wt_def, boolSupport_def, boolSupport_def]
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ by simpa [e] using hx)
    (fun x₁ _ x₂ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, by
      have hsymm : e.symm y ∘ π = y := e.apply_symm_apply y
      simpa [hsymm] using hy, e.apply_symm_apply y⟩)

lemma pivotalCoords_permVars {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    pivotalCoords (permVars π f) = (pivotalCoords f).map π.toEmbedding := by
  ext j
  simp only [← isNonDegenerateAt_iff_mem_pivotalCoords, IsNonDegenerateAt, Finset.mem_map,
    Equiv.toEmbedding_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨π.symm j, ?_, π.apply_symm_apply j⟩, fun ⟨i, ⟨y, hy⟩, hπi⟩ ↦ ?_⟩
  · refine ⟨x ∘ π, ?_⟩
    have hflip : (flipCoord j x ∘ π) = flipCoord (π.symm j) (x ∘ π) := by
      ext k
      by_cases hk : k = π.symm j
      · subst hk; simp
      · have hπk : π k ≠ j := fun h ↦ hk (by simpa using congr_arg π.symm h)
        simp [flipCoord_of_ne _ hk, flipCoord_of_ne _ hπk]
    simpa [hflip] using hx
  · subst hπi
    refine ⟨y ∘ π.symm, ?_⟩
    have h1 : ((y ∘ π.symm) ∘ π) = y := by ext k; simp
    have h2 : (flipCoord (π i) (y ∘ π.symm) ∘ π) = flipCoord i y := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · have hπk : π k ≠ π i := π.injective.ne hk
        simp [flipCoord_of_ne _ hk, flipCoord_of_ne _ hπk]
    simpa [h1, h2] using hy

lemma isNonDegenerate_permVars_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    {f : (Fin n → Bool) → Bool} :
    IsNonDegenerate (permVars π f) ↔ IsNonDegenerate f := by
  rw [isNonDegenerate_iff_pivotalCoords_eq_univ, isNonDegenerate_iff_pivotalCoords_eq_univ,
    pivotalCoords_permVars]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i
    have hmem : π i ∈ (pivotalCoords f).map π.toEmbedding := by rw [h]; exact Finset.mem_univ _
    simpa using hmem
  · rw [h]
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact ⟨π.symm j, π.apply_symm_apply j⟩

/-- Equivalence of $n$-variable Boolean functions up to permutation of variables. -/
def VarsEquiv {n : ℕ} (f g : (Fin n → Bool) → Bool) : Prop :=
  ∃ π : Equiv.Perm (Fin n), permVars π f = g

lemma varsEquiv_def {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    VarsEquiv f g = ∃ π : Equiv.Perm (Fin n), permVars π f = g := by
  rfl

lemma varsEquiv_refl {n : ℕ} (f : (Fin n → Bool) → Bool) : VarsEquiv f f :=
  ⟨Equiv.refl (Fin n), rfl⟩

lemma varsEquiv_symm {n : ℕ} {f g : (Fin n → Bool) → Bool} (h : VarsEquiv f g) :
    VarsEquiv g f := by
  rcases h with ⟨π, rfl⟩
  refine ⟨π.symm, ?_⟩
  ext x
  change f ((x ∘ π.symm) ∘ π) = f x
  congr 1
  ext k
  simp

lemma varsEquiv_trans {n : ℕ} {f g h : (Fin n → Bool) → Bool}
    (hfg : VarsEquiv f g) (hgh : VarsEquiv g h) : VarsEquiv f h := by
  rcases hfg with ⟨π₁, rfl⟩
  rcases hgh with ⟨π₂, rfl⟩
  exact ⟨π₁.trans π₂, rfl⟩

/-- The setoid of variable-permutation equivalence on $n$-variable Boolean functions. -/
def varsSetoid (n : ℕ) : Setoid ((Fin n → Bool) → Bool) where
  r := VarsEquiv
  iseqv := ⟨varsEquiv_refl, varsEquiv_symm, varsEquiv_trans⟩

@[simp, grind =]
lemma varsSetoid_r_iff {n : ℕ} {f g : (Fin n → Bool) → Bool} :
    (varsSetoid n).r f g ↔ VarsEquiv f g :=
  Iff.rfl

/-- A property $\mathcal{P}$ of Boolean functions across arities $n \ge 0$, modeled as a subset of
$n$-variable Boolean functions at each arity $n$. -/
abbrev BoolProperty : Type :=
  (n : ℕ) → Set ((Fin n → Bool) → Bool)

/-- A Boolean property $\mathcal{P}$ is invariant under dummy variables if pulling an $i$-variable
function $g$ back along any strictly increasing coordinate embedding $\iota : \mathrm{Fin}\,i
\hookrightarrow_o \mathrm{Fin}\,n$ preserves membership in $\mathcal{P}$. -/
def IsDummyInvariant (P : BoolProperty) : Prop :=
  ∀ ⦃i n : ℕ⦄ (ι : Fin i ↪o Fin n) (g : (Fin i → Bool) → Bool),
    (fun x : Fin n → Bool ↦ g (x ∘ ι)) ∈ P n ↔ g ∈ P i

lemma isDummyInvariant_def (P : BoolProperty) :
    IsDummyInvariant P = ∀ ⦃i n : ℕ⦄ (ι : Fin i ↪o Fin n) (g : (Fin i → Bool) → Bool),
      (fun x : Fin n → Bool ↦ g (x ∘ ι)) ∈ P n ↔ g ∈ P i := by
  rfl

/-- A Boolean property $\mathcal{P}$ is closed under permutation of variables if $f \in
\mathcal{P}_n$ implies $f^\pi \in \mathcal{P}_n$ for every $\pi \in S_n$. -/
def IsPermClosed (P : BoolProperty) : Prop :=
  ∀ ⦃n : ℕ⦄ (π : Equiv.Perm (Fin n)) {f : (Fin n → Bool) → Bool},
    f ∈ P n → permVars π f ∈ P n

lemma isPermClosed_def (P : BoolProperty) :
    IsPermClosed P = ∀ ⦃n : ℕ⦄ (π : Equiv.Perm (Fin n)) {f : (Fin n → Bool) → Bool},
      f ∈ P n → permVars π f ∈ P n := by
  rfl

/-- The number $\mathsf{P}_n$ of $n$-variable Boolean functions possessing property
$\mathcal{P}$. -/
noncomputable def propCount (P : BoolProperty) (n : ℕ) : ℕ :=
  Nat.card {f : (Fin n → Bool) → Bool // f ∈ P n}

lemma propCount_def (P : BoolProperty) (n : ℕ) :
    propCount P n = Nat.card {f : (Fin n → Bool) → Bool // f ∈ P n} := by
  rfl

/-- The number $\mathsf{nd}\text{-}\mathsf{P}_n$ of non-degenerate $n$-variable Boolean functions
possessing property $\mathcal{P}$. -/
noncomputable def ndPropCount (P : BoolProperty) (n : ℕ) : ℕ :=
  Nat.card {f : (Fin n → Bool) → Bool // IsNonDegenerate f ∧ f ∈ P n}

lemma ndPropCount_def (P : BoolProperty) (n : ℕ) :
    ndPropCount P n = Nat.card {f : (Fin n → Bool) → Bool // IsNonDegenerate f ∧ f ∈ P n} := by
  rfl

/-- The number $[P]_n$ of variable-permutation equivalence classes of $n$-variable Boolean
functions possessing property $\mathcal{P}$. -/
noncomputable def equivPropCount (P : BoolProperty) (n : ℕ) : ℕ :=
  Nat.card (Quotient ((varsSetoid n).comap (Subtype.val : {f // f ∈ P n} → _)))

lemma equivPropCount_def (P : BoolProperty) (n : ℕ) :
    equivPropCount P n =
      Nat.card (Quotient ((varsSetoid n).comap (Subtype.val : {f // f ∈ P n} → _))) := by
  rfl

/-- The number $\mathsf{nd}\text{-}[P]_n$ of variable-permutation equivalence classes of
non-degenerate $n$-variable Boolean functions possessing property $\mathcal{P}$. -/
noncomputable def ndEquivPropCount (P : BoolProperty) (n : ℕ) : ℕ :=
  Nat.card
    (Quotient ((varsSetoid n).comap (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ P n} → _)))

lemma ndEquivPropCount_def (P : BoolProperty) (n : ℕ) :
    ndEquivPropCount P n = Nat.card
      (Quotient ((varsSetoid n).comap (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ P n} → _))) := by
  rfl

/-! ### Named Property Classes and Specialized Counts -/

/-- Property of all Boolean functions ($\mathsf{A}$). -/
def propAll : BoolProperty := fun _ ↦ Set.univ

@[simp]
lemma mem_propAll_iff {n : ℕ} {f : (Fin n → Bool) → Bool} : f ∈ propAll n ↔ True := by
  simp [propAll]

/-- Property of balanced Boolean functions ($\mathsf{B}$). -/
def propBalanced : BoolProperty := fun _ ↦ {f | IsBalanced f}

@[simp]
lemma mem_propBalanced_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ propBalanced n ↔ IsBalanced f := by
  rfl

/-- Property of monotone Boolean functions ($\mathsf{M}$). -/
def propMonotone : BoolProperty := fun _ ↦ {f | Monotone f}

@[simp]
lemma mem_propMonotone_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ propMonotone n ↔ Monotone f := by
  rfl

/-- Property of balanced monotone Boolean functions ($\mathsf{BM}$). -/
def propBalancedMonotone : BoolProperty := fun _ ↦ {f | IsBalanced f ∧ Monotone f}

@[simp]
lemma mem_propBalancedMonotone_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ propBalancedMonotone n ↔ IsBalanced f ∧ Monotone f := by
  rfl

/-- Property of unate Boolean functions ($\mathsf{U}$). -/
def propUnate : BoolProperty := fun _ ↦ {f | IsUnate f}

@[simp]
lemma mem_propUnate_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ propUnate n ↔ IsUnate f := by
  rfl

/-- Property of balanced unate Boolean functions ($\mathsf{BU}$). -/
def propBalancedUnate : BoolProperty := fun _ ↦ {f | IsBalanced f ∧ IsUnate f}

@[simp]
lemma mem_propBalancedUnate_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ propBalancedUnate n ↔ IsBalanced f ∧ IsUnate f := by
  rfl

/-- Number $\mathsf{A}_n$ of all $n$-variable Boolean functions. -/
noncomputable def countA (n : ℕ) : ℕ := propCount propAll n

lemma countA_def (n : ℕ) : countA n = propCount propAll n := by rfl

/-- Number $\mathsf{nd}\text{-}\mathsf{A}_n$ of non-degenerate $n$-variable Boolean functions. -/
noncomputable def ndCountA (n : ℕ) : ℕ := ndPropCount propAll n

lemma ndCountA_def (n : ℕ) : ndCountA n = ndPropCount propAll n := by rfl

/-- Number $\mathsf{B}_n$ of $n$-variable balanced Boolean functions. -/
noncomputable def countB (n : ℕ) : ℕ := propCount propBalanced n

lemma countB_def (n : ℕ) : countB n = propCount propBalanced n := by rfl

/-- Number $\mathsf{nd}\text{-}\mathsf{B}_n$ of non-degenerate $n$-variable balanced Boolean
functions. -/
noncomputable def ndCountB (n : ℕ) : ℕ := ndPropCount propBalanced n

lemma ndCountB_def (n : ℕ) : ndCountB n = ndPropCount propBalanced n := by rfl

/-- Number $\mathsf{M}_n$ ($n$-th Dedekind number) of $n$-variable monotone Boolean functions. -/
noncomputable def countM (n : ℕ) : ℕ := propCount propMonotone n

lemma countM_def (n : ℕ) : countM n = propCount propMonotone n := by rfl

/-- Number $\mathsf{nd}\text{-}\mathsf{M}_n$ of non-degenerate $n$-variable monotone Boolean
functions. -/
noncomputable def ndCountM (n : ℕ) : ℕ := ndPropCount propMonotone n

lemma ndCountM_def (n : ℕ) : ndCountM n = ndPropCount propMonotone n := by rfl

/-- Number $\mathsf{BM}_n$ of $n$-variable balanced monotone Boolean functions. -/
noncomputable def countBM (n : ℕ) : ℕ := propCount propBalancedMonotone n

lemma countBM_def (n : ℕ) : countBM n = propCount propBalancedMonotone n := by rfl

/-- Number $\mathsf{nd}\text{-}\mathsf{BM}_n$ of non-degenerate $n$-variable balanced monotone
Boolean functions. -/
noncomputable def ndCountBM (n : ℕ) : ℕ := ndPropCount propBalancedMonotone n

lemma ndCountBM_def (n : ℕ) : ndCountBM n = ndPropCount propBalancedMonotone n := by rfl

/-- Number $\mathsf{U}_n$ of $n$-variable unate Boolean functions. -/
noncomputable def countU (n : ℕ) : ℕ := propCount propUnate n

lemma countU_def (n : ℕ) : countU n = propCount propUnate n := by rfl

/-- Number $\mathsf{nd}\text{-}\mathsf{U}_n$ of non-degenerate $n$-variable unate Boolean
functions. -/
noncomputable def ndCountU (n : ℕ) : ℕ := ndPropCount propUnate n

lemma ndCountU_def (n : ℕ) : ndCountU n = ndPropCount propUnate n := by rfl

/-- Number $\mathsf{BU}_n$ of $n$-variable balanced unate Boolean functions. -/
noncomputable def countBU (n : ℕ) : ℕ := propCount propBalancedUnate n

lemma countBU_def (n : ℕ) : countBU n = propCount propBalancedUnate n := by rfl

/-- Number $\mathsf{nd}\text{-}\mathsf{BU}_n$ of non-degenerate $n$-variable balanced unate Boolean
functions. -/
noncomputable def ndCountBU (n : ℕ) : ℕ := ndPropCount propBalancedUnate n

lemma ndCountBU_def (n : ℕ) : ndCountBU n = ndPropCount propBalancedUnate n := by rfl

/-- Number $\mathsf{M}_{n, w}$ of $n$-variable monotone Boolean functions of Hamming weight $w$. -/
noncomputable def countMWeight (n w : ℕ) : ℕ :=
  Nat.card {f : (Fin n → Bool) → Bool // Monotone f ∧ wt f = w}

lemma countMWeight_def (n w : ℕ) :
    countMWeight n w = Nat.card {f : (Fin n → Bool) → Bool // Monotone f ∧ wt f = w} := by
  rfl

/-- Number $\mathsf{U}_{n, w}$ of $n$-variable unate Boolean functions of Hamming weight $w$. -/
noncomputable def countUWeight (n w : ℕ) : ℕ :=
  Nat.card {f : (Fin n → Bool) → Bool // IsUnate f ∧ wt f = w}

lemma countUWeight_def (n w : ℕ) :
    countUWeight n w = Nat.card {f : (Fin n → Bool) → Bool // IsUnate f ∧ wt f = w} := by
  rfl

/-- Number $[A]_n$ of equivalence classes of $n$-variable Boolean functions. -/
noncomputable def equivCountA (n : ℕ) : ℕ := equivPropCount propAll n

lemma equivCountA_def (n : ℕ) : equivCountA n = equivPropCount propAll n := by rfl

/-- Number $\mathsf{nd}\text{-}[A]_n$ of equivalence classes of non-degenerate $n$-variable Boolean
functions. -/
noncomputable def ndEquivCountA (n : ℕ) : ℕ := ndEquivPropCount propAll n

lemma ndEquivCountA_def (n : ℕ) : ndEquivCountA n = ndEquivPropCount propAll n := by rfl

/-- Number $[B]_n$ of equivalence classes of $n$-variable balanced Boolean functions. -/
noncomputable def equivCountB (n : ℕ) : ℕ := equivPropCount propBalanced n

lemma equivCountB_def (n : ℕ) : equivCountB n = equivPropCount propBalanced n := by rfl

/-- Number $\mathsf{nd}\text{-}[B]_n$ of equivalence classes of non-degenerate $n$-variable
balanced Boolean functions. -/
noncomputable def ndEquivCountB (n : ℕ) : ℕ := ndEquivPropCount propBalanced n

lemma ndEquivCountB_def (n : ℕ) : ndEquivCountB n = ndEquivPropCount propBalanced n := by rfl

/-- Number $[M]_n$ of equivalence classes of $n$-variable monotone Boolean functions. -/
noncomputable def equivCountM (n : ℕ) : ℕ := equivPropCount propMonotone n

lemma equivCountM_def (n : ℕ) : equivCountM n = equivPropCount propMonotone n := by rfl

/-- Number $\mathsf{nd}\text{-}[M]_n$ of equivalence classes of non-degenerate $n$-variable
monotone Boolean functions. -/
noncomputable def ndEquivCountM (n : ℕ) : ℕ := ndEquivPropCount propMonotone n

lemma ndEquivCountM_def (n : ℕ) : ndEquivCountM n = ndEquivPropCount propMonotone n := by rfl

/-- Number $[BM]_n$ of equivalence classes of $n$-variable balanced monotone Boolean functions. -/
noncomputable def equivCountBM (n : ℕ) : ℕ := equivPropCount propBalancedMonotone n

lemma equivCountBM_def (n : ℕ) : equivCountBM n = equivPropCount propBalancedMonotone n := by rfl

/-- Number $\mathsf{nd}\text{-}[BM]_n$ of equivalence classes of non-degenerate $n$-variable
balanced monotone Boolean functions. -/
noncomputable def ndEquivCountBM (n : ℕ) : ℕ := ndEquivPropCount propBalancedMonotone n

lemma ndEquivCountBM_def (n : ℕ) :
    ndEquivCountBM n = ndEquivPropCount propBalancedMonotone n := by
  rfl

/-- Number $[U]_n$ of equivalence classes of $n$-variable unate Boolean functions. -/
noncomputable def equivCountU (n : ℕ) : ℕ := equivPropCount propUnate n

lemma equivCountU_def (n : ℕ) : equivCountU n = equivPropCount propUnate n := by rfl

/-- Number $\mathsf{nd}\text{-}[U]_n$ of equivalence classes of non-degenerate $n$-variable unate
Boolean functions. -/
noncomputable def ndEquivCountU (n : ℕ) : ℕ := ndEquivPropCount propUnate n

lemma ndEquivCountU_def (n : ℕ) : ndEquivCountU n = ndEquivPropCount propUnate n := by rfl

/-- Number $[BU]_n$ of equivalence classes of $n$-variable balanced unate Boolean functions. -/
noncomputable def equivCountBU (n : ℕ) : ℕ := equivPropCount propBalancedUnate n

lemma equivCountBU_def (n : ℕ) : equivCountBU n = equivPropCount propBalancedUnate n := by rfl

/-- Number $\mathsf{nd}\text{-}[BU]_n$ of equivalence classes of non-degenerate $n$-variable
balanced unate Boolean functions. -/
noncomputable def ndEquivCountBU (n : ℕ) : ℕ := ndEquivPropCount propBalancedUnate n

lemma ndEquivCountBU_def (n : ℕ) : ndEquivCountBU n = ndEquivPropCount propBalancedUnate n := by rfl

/-! ### Dummy-Variable and Permutation Invariance of the Six Concrete Classes -/

lemma isDummyInvariant_inter {P Q : BoolProperty}
    (hP : IsDummyInvariant P) (hQ : IsDummyInvariant Q) :
    IsDummyInvariant (fun n ↦ P n ∩ Q n) :=
  fun _ _ ι g ↦ and_congr (hP ι g) (hQ ι g)

lemma isPermClosed_inter {P Q : BoolProperty}
    (hP : IsPermClosed P) (hQ : IsPermClosed Q) :
    IsPermClosed (fun n ↦ P n ∩ Q n) :=
  fun _ π _ hf ↦ ⟨hP π hf.1, hQ π hf.2⟩

lemma isDummyInvariant_propAll : IsDummyInvariant propAll :=
  fun _ _ _ _ ↦ by simp [propAll]

lemma isPermClosed_propAll : IsPermClosed propAll :=
  fun _ _ _ _ ↦ Set.mem_univ _

lemma wt_comp_injective {i n : ℕ} {ι : Fin i → Fin n} (hι : Function.Injective ι)
    (g : (Fin i → Bool) → Bool) :
    wt (fun x : Fin n → Bool ↦ g (x ∘ ι)) = 2 ^ (n - i) * wt g := by
  classical
  have hle : i ≤ n := by simpa using Fintype.card_le_of_injective ι hι
  let S : Finset (Fin n) := Finset.univ.map ⟨ι, hι⟩
  let T : Finset (Fin n) := Finset.univ \ S
  have hS_sub : S ⊆ Finset.univ := Finset.subset_univ S
  have hcardT : T.card = n - i := by
    simp [T, S, Finset.card_sdiff_of_subset hS_sub]
  have hmemT : ∀ {j : Fin n}, j ∈ T ↔ ¬ ∃ k : Fin i, ι k = j := by
    intro j
    simp [T, S]
  let eSplit : (Fin n → Bool) ≃ (Fin i → Bool) × (T → Bool) :=
    { toFun := fun x ↦ (x ∘ ι, fun j ↦ x j.1)
      invFun := fun p j ↦
        if h : ∃ k : Fin i, ι k = j then p.1 h.choose else p.2 ⟨j, hmemT.mpr h⟩
      left_inv := fun x ↦ by
        ext j
        by_cases h : ∃ k : Fin i, ι k = j
        · simp only [h, ↓reduceDIte, Function.comp_apply]
          rw [h.choose_spec]
        · simp [h]
      right_inv := fun ⟨u, v⟩ ↦ by
        ext k
        · have hex : ∃ k' : Fin i, ι k' = ι k := ⟨k, rfl⟩
          simp only [Function.comp_apply, hex, ↓reduceDIte]
          rw [hι hex.choose_spec]
        · have hnot : ¬ ∃ k' : Fin i, ι k' = k.1 := hmemT.mp k.2
          simp [hnot] }
  rw [wt_eq_fintype_card, wt_eq_fintype_card]
  have hcard : Fintype.card {x : Fin n → Bool // g (x ∘ ι) = true} =
      Fintype.card ({u : Fin i → Bool // g u = true} × (T → Bool)) := by
    refine Fintype.card_congr
      { toFun := fun x ↦ (⟨(eSplit x.1).1, x.2⟩, (eSplit x.1).2)
        invFun := fun p ↦ ⟨eSplit.symm (p.1.1, p.2), by
          have hcomp : (eSplit.symm (p.1.1, p.2) ∘ ι) = p.1.1 := by
            change (eSplit (eSplit.symm (p.1.1, p.2))).1 = p.1.1
            rw [eSplit.apply_symm_apply]
          rw [hcomp]
          exact p.1.2⟩
        left_inv := fun ⟨x, _⟩ ↦ by ext1; exact eSplit.symm_apply_apply x
        right_inv := fun ⟨⟨u, _⟩, v⟩ ↦ by
          have h := eSplit.apply_symm_apply (u, v)
          refine Prod.ext (Subtype.ext ?_) ?_
          · exact congr_arg Prod.fst h
          · simp }
  rw [hcard, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcardT,
    mul_comm]

lemma isDummyInvariant_propBalanced : IsDummyInvariant propBalanced := by
  intro i n ι g
  have hle : i ≤ n := by simpa using Fintype.card_le_of_injective ι ι.injective
  simp only [propBalanced, Set.mem_ofPred_eq, isBalanced_iff_two_mul_wt,
    wt_comp_injective ι.injective]
  have hpow : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hle]
  have hpos : 0 < 2 ^ (n - i) := Nat.pos_of_ne_zero (by positivity)
  rw [hpow, show 2 * (2 ^ (n - i) * wt g) = 2 ^ (n - i) * (2 * wt g) by ring]
  exact Nat.mul_left_cancel_iff hpos

lemma isPermClosed_propBalanced : IsPermClosed propBalanced := by
  intro n π f hf
  simpa [propBalanced, isBalanced_iff_two_mul_wt] using hf

lemma isDummyInvariant_propMonotone : IsDummyInvariant propMonotone := by
  intro i n ι g
  simp only [propMonotone, Set.mem_ofPred_eq]
  refine ⟨fun hmono u v huv ↦ ?_, fun hmono x y hxy ↦ hmono fun k ↦ hxy (ι k)⟩
  classical
  let x : Fin n → Bool := fun j ↦ if h : ∃ k, ι k = j then u h.choose else false
  let y : Fin n → Bool := fun j ↦ if h : ∃ k, ι k = j then v h.choose else false
  have hxy : x ≤ y := fun j ↦ by
    by_cases h : ∃ k, ι k = j
    · simp [x, y, h, huv h.choose]
    · simp [x, y, h]
  have hxu : x ∘ ι = u := by
    ext k
    have hex : ∃ k', ι k' = ι k := ⟨k, rfl⟩
    simp only [Function.comp_apply, x, hex, ↓reduceDIte]
    rw [ι.injective hex.choose_spec]
  have hyv : y ∘ ι = v := by
    ext k
    have hex : ∃ k', ι k' = ι k := ⟨k, rfl⟩
    simp only [Function.comp_apply, y, hex, ↓reduceDIte]
    rw [ι.injective hex.choose_spec]
  simpa [hxu, hyv] using hmono hxy

lemma isPermClosed_propMonotone : IsPermClosed propMonotone :=
  fun _ π _ hf _ _ hxy ↦ hf fun k ↦ hxy (π k)

private lemma update_comp_injective_of_eq {i n : ℕ} {ι : Fin i → Fin n}
    (hι : Function.Injective ι) (x : Fin n → Bool) (k : Fin i) (b : Bool) :
    (Function.update x (ι k) b) ∘ ι = Function.update (x ∘ ι) k b := by
  ext m
  by_cases hm : m = k
  · subst hm; simp
  · simp [Function.update_of_ne (hι.ne hm), hm]

lemma isDummyInvariant_propUnate : IsDummyInvariant propUnate := by
  intro i n ι g
  classical
  simp only [propUnate, Set.mem_ofPred_eq, IsUnate]
  refine ⟨fun hunate k ↦ ?_, fun hunate j ↦ ?_⟩
  · rcases hunate (ι k) with hinc | hdec
    · refine Or.inl fun u ↦ ?_
      let x : Fin n → Bool := fun j ↦ if h : ∃ m, ι m = j then u h.choose else false
      have hxu : x ∘ ι = u := by
        ext m
        have hex : ∃ m', ι m' = ι m := ⟨m, rfl⟩
        simp only [Function.comp_apply, x, hex, ↓reduceDIte]
        rw [ι.injective hex.choose_spec]
      have hstep : g (Function.update x (ι k) false ∘ ι) ≤
          g (Function.update x (ι k) true ∘ ι) := hinc x
      simpa only [update_comp_injective_of_eq ι.injective, hxu] using hstep
    · refine Or.inr fun u ↦ ?_
      let x : Fin n → Bool := fun j ↦ if h : ∃ m, ι m = j then u h.choose else false
      have hxu : x ∘ ι = u := by
        ext m
        have hex : ∃ m', ι m' = ι m := ⟨m, rfl⟩
        simp only [Function.comp_apply, x, hex, ↓reduceDIte]
        rw [ι.injective hex.choose_spec]
      have hstep : g (Function.update x (ι k) true ∘ ι) ≤
          g (Function.update x (ι k) false ∘ ι) := hdec x
      simpa only [update_comp_injective_of_eq ι.injective, hxu] using hstep
  · by_cases hj : ∃ k : Fin i, ι k = j
    · rcases hj with ⟨k, rfl⟩
      rcases hunate k with hinc | hdec
      · refine Or.inl fun x ↦ ?_
        change g (Function.update x (ι k) false ∘ ι) ≤ g (Function.update x (ι k) true ∘ ι)
        simpa only [update_comp_injective_of_eq ι.injective] using hinc (x ∘ ι)
      · refine Or.inr fun x ↦ ?_
        change g (Function.update x (ι k) true ∘ ι) ≤ g (Function.update x (ι k) false ∘ ι)
        simpa only [update_comp_injective_of_eq ι.injective] using hdec (x ∘ ι)
    · refine Or.inl fun x ↦ ?_
      have heq : (Function.update x j false ∘ ι) = (Function.update x j true ∘ ι) := by
        ext k
        have hne : ι k ≠ j := fun h ↦ hj ⟨k, h⟩
        simp [Function.update_of_ne hne]
      change g (Function.update x j false ∘ ι) ≤ g (Function.update x j true ∘ ι)
      rw [heq]

lemma isPermClosed_propUnate : IsPermClosed propUnate := by
  intro n π f hf j
  have hupd : ∀ (x : Fin n → Bool) (b : Bool),
      Function.update x j b ∘ π = Function.update (x ∘ π) (π.symm j) b := by
    intro x b
    ext k
    by_cases hk : k = π.symm j
    · subst hk; simp
    · have hπk : π k ≠ j := fun h ↦ hk (by simpa using congr_arg π.symm h)
      simp [Function.update_of_ne hπk, Function.update_of_ne hk]
  rcases hf (π.symm j) with hinc | hdec
  · refine Or.inl fun x ↦ ?_
    change f (Function.update x j false ∘ π) ≤ f (Function.update x j true ∘ π)
    rw [hupd x false, hupd x true]
    exact hinc (x ∘ π)
  · refine Or.inr fun x ↦ ?_
    change f (Function.update x j true ∘ π) ≤ f (Function.update x j false ∘ π)
    rw [hupd x true, hupd x false]
    exact hdec (x ∘ π)

lemma isDummyInvariant_propBalancedMonotone : IsDummyInvariant propBalancedMonotone :=
  isDummyInvariant_inter isDummyInvariant_propBalanced isDummyInvariant_propMonotone

lemma isPermClosed_propBalancedMonotone : IsPermClosed propBalancedMonotone :=
  isPermClosed_inter isPermClosed_propBalanced isPermClosed_propMonotone

lemma isDummyInvariant_propBalancedUnate : IsDummyInvariant propBalancedUnate :=
  isDummyInvariant_inter isDummyInvariant_propBalanced isDummyInvariant_propUnate

lemma isPermClosed_propBalancedUnate : IsPermClosed propBalancedUnate :=
  isPermClosed_inter isPermClosed_propBalanced isPermClosed_propUnate

/-! ### Boundary Behavior at $n = 0$ (Remarks 1 and 2) -/

/-- At $n = 0$, there are exactly $2$ Boolean functions. -/
theorem card_boolFun_zero : Fintype.card ((Fin 0 → Bool) → Bool) = 2 := by
  simp

/-- Every $0$-variable Boolean function is vacuously non-degenerate. -/
theorem isNonDegenerate_zero (f : (Fin 0 → Bool) → Bool) : IsNonDegenerate f :=
  fun i ↦ i.elim0

/-- Every $0$-variable Boolean function is monotone. -/
theorem monotone_zero (f : (Fin 0 → Bool) → Bool) : Monotone f :=
  monotone_iff_forall_isMonoIncAt.mpr fun i ↦ i.elim0

/-- Every $0$-variable Boolean function is unate. -/
theorem isUnate_zero (f : (Fin 0 → Bool) → Bool) : IsUnate f :=
  IsUnate.of_monotone (monotone_zero f)

/-- Every $0$-variable Boolean function is unbalanced. -/
theorem not_isBalanced_zero (f : (Fin 0 → Bool) → Bool) : ¬ IsBalanced f := by
  rw [isBalanced_iff_two_mul_wt]
  omega

/-- At $n = 0$, `countM 0 = 2`. -/
theorem countM_zero : countM 0 = 2 := by
  have hequiv : {f : (Fin 0 → Bool) → Bool // f ∈ propMonotone 0} ≃
      ((Fin 0 → Bool) → Bool) :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, monotone_zero f⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [countM, propCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card, card_boolFun_zero]

/-- At $n = 0$, `countU 0 = 2`. -/
theorem countU_zero : countU 0 = 2 := by
  have hequiv : {f : (Fin 0 → Bool) → Bool // f ∈ propUnate 0} ≃
      ((Fin 0 → Bool) → Bool) :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, isUnate_zero f⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [countU, propCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card, card_boolFun_zero]

/-- At $n = 0$, `ndCountM 0 = 2`. -/
theorem ndCountM_zero : ndCountM 0 = 2 := by
  have hequiv : {f : (Fin 0 → Bool) → Bool // IsNonDegenerate f ∧ f ∈ propMonotone 0} ≃
      ((Fin 0 → Bool) → Bool) :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, isNonDegenerate_zero f, monotone_zero f⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [ndCountM, ndPropCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card, card_boolFun_zero]

/-- At $n = 0$, `ndCountU 0 = 2`. -/
theorem ndCountU_zero : ndCountU 0 = 2 := by
  have hequiv : {f : (Fin 0 → Bool) → Bool // IsNonDegenerate f ∧ f ∈ propUnate 0} ≃
      ((Fin 0 → Bool) → Bool) :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, isNonDegenerate_zero f, isUnate_zero f⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [ndCountU, ndPropCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card, card_boolFun_zero]

/-- At $n = 0$, `countBM 0 = 0`. -/
theorem countBM_zero : countBM 0 = 0 := by
  have hempty : IsEmpty {f : (Fin 0 → Bool) → Bool // f ∈ propBalancedMonotone 0} :=
    ⟨fun ⟨f, hf, _⟩ ↦ not_isBalanced_zero f hf⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- At $n = 0$, `ndCountBM 0 = 0`. -/
theorem ndCountBM_zero : ndCountBM 0 = 0 := by
  rw [ndCountBM_def, ndPropCount_def]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨f, _, hf⟩ ↦
    not_isBalanced_zero f (mem_propBalancedMonotone_iff.mp hf).1⟩)

/-- At $n = 0$, `countBU 0 = 0`. -/
theorem countBU_zero : countBU 0 = 0 := by
  rw [countBU_def, propCount_def]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨f, hf⟩ ↦
    not_isBalanced_zero f (mem_propBalancedUnate_iff.mp hf).1⟩)

/-- At $n = 0$, `ndCountBU 0 = 0`. -/
theorem ndCountBU_zero : ndCountBU 0 = 0 := by
  rw [ndCountBU_def, ndPropCount_def]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨f, _, hf⟩ ↦
    not_isBalanced_zero f (mem_propBalancedUnate_iff.mp hf).1⟩)

/-- At $n = 0$, there are $2$ equivalence classes of monotone functions. -/
theorem equivCountM_zero : equivCountM 0 = 2 := by
  have hequiv :
      Quotient ((varsSetoid 0).comap
        (Subtype.val : {f // f ∈ propMonotone 0} → _)) ≃
      ((Fin 0 → Bool) → Bool) :=
    { toFun := Quotient.lift Subtype.val fun a b ⟨π, hπ⟩ ↦ by
        have hπ1 : π = Equiv.refl (Fin 0) := Subsingleton.elim _ _
        simpa [hπ1] using hπ
      invFun := fun f ↦ ⟦⟨f, monotone_zero f⟩⟧
      left_inv := Quotient.ind fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [equivCountM, equivPropCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    card_boolFun_zero]

/-- At $n = 0$, there are $2$ equivalence classes of unate functions. -/
theorem equivCountU_zero : equivCountU 0 = 2 := by
  have hequiv :
      Quotient ((varsSetoid 0).comap
        (Subtype.val : {f // f ∈ propUnate 0} → _)) ≃
      ((Fin 0 → Bool) → Bool) :=
    { toFun := Quotient.lift Subtype.val fun a b ⟨π, hπ⟩ ↦ by
        have hπ1 : π = Equiv.refl (Fin 0) := Subsingleton.elim _ _
        simpa [hπ1] using hπ
      invFun := fun f ↦ ⟦⟨f, isUnate_zero f⟩⟧
      left_inv := Quotient.ind fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [equivCountU, equivPropCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    card_boolFun_zero]

/-- At $n = 0$, there are $2$ equivalence classes of non-degenerate monotone functions. -/
theorem ndEquivCountM_zero : ndEquivCountM 0 = 2 := by
  have hequiv :
      Quotient ((varsSetoid 0).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propMonotone 0} → _)) ≃
      ((Fin 0 → Bool) → Bool) :=
    { toFun := Quotient.lift Subtype.val fun a b ⟨π, hπ⟩ ↦ by
        have hπ1 : π = Equiv.refl (Fin 0) := Subsingleton.elim _ _
        simpa [hπ1] using hπ
      invFun := fun f ↦ ⟦⟨f, isNonDegenerate_zero f, monotone_zero f⟩⟧
      left_inv := Quotient.ind fun ⟨f, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [ndEquivCountM, ndEquivPropCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    card_boolFun_zero]

/-- At $n = 0$, there are $2$ equivalence classes of non-degenerate unate functions. -/
theorem ndEquivCountU_zero : ndEquivCountU 0 = 2 := by
  have hequiv :
      Quotient ((varsSetoid 0).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propUnate 0} → _)) ≃
      ((Fin 0 → Bool) → Bool) :=
    { toFun := Quotient.lift Subtype.val fun a b ⟨π, hπ⟩ ↦ by
        have hπ1 : π = Equiv.refl (Fin 0) := Subsingleton.elim _ _
        simpa [hπ1] using hπ
      invFun := fun f ↦ ⟦⟨f, isNonDegenerate_zero f, isUnate_zero f⟩⟧
      left_inv := Quotient.ind fun ⟨f, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [ndEquivCountU, ndEquivPropCount, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    card_boolFun_zero]

/-- At $n = 0$, there are $0$ equivalence classes of balanced functions. -/
theorem equivCountB_zero : equivCountB 0 = 0 := by
  have hempty : IsEmpty (Quotient ((varsSetoid 0).comap
      (Subtype.val : {f // f ∈ propBalanced 0} → _))) :=
    ⟨Quotient.ind fun ⟨f, hf⟩ ↦ (not_isBalanced_zero f hf).elim⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- At $n = 0$, there are $0$ equivalence classes of non-degenerate balanced functions. -/
theorem ndEquivCountB_zero : ndEquivCountB 0 = 0 := by
  have hempty : IsEmpty (Quotient ((varsSetoid 0).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalanced 0} → _))) :=
    ⟨Quotient.ind fun ⟨f, _, hf⟩ ↦ (not_isBalanced_zero f hf).elim⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- At $n = 0$, there are $0$ equivalence classes of balanced monotone functions. -/
theorem equivCountBM_zero : equivCountBM 0 = 0 := by
  have hempty : IsEmpty (Quotient ((varsSetoid 0).comap
      (Subtype.val : {f // f ∈ propBalancedMonotone 0} → _))) :=
    ⟨Quotient.ind fun ⟨f, hf, _⟩ ↦ (not_isBalanced_zero f hf).elim⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- At $n = 0$, there are $0$ equivalence classes of balanced unate functions. -/
theorem equivCountBU_zero : equivCountBU 0 = 0 := by
  have hempty : IsEmpty (Quotient ((varsSetoid 0).comap
      (Subtype.val : {f // f ∈ propBalancedUnate 0} → _))) :=
    ⟨Quotient.ind fun ⟨f, hf, _⟩ ↦ (not_isBalanced_zero f hf).elim⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- At $n = 0$, there are $0$ equivalence classes of non-degenerate balanced unate functions. -/
theorem ndEquivCountBU_zero : ndEquivCountBU 0 = 0 := by
  have hempty : IsEmpty (Quotient ((varsSetoid 0).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedUnate 0} → _))) :=
    ⟨Quotient.ind fun ⟨f, _, hf⟩ ↦ (not_isBalanced_zero f hf.1).elim⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

end Papers.arxiv_2304_14069
