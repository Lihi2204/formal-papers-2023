module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang-Jian Zhao, "Orlicz
   log-Aleksandrov-Fenchel inequality", arXiv:2304.01361 (v1), https://arxiv.org/abs/2304.01361.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01361.Measures
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities

/-!
# Classical and Orlicz Aleksandrov--Fenchel Inequalities

Formalizes the multi-body classical Aleksandrov--Fenchel inequality (equation `(1.8)`) and the
Orlicz--Aleksandrov--Fenchel inequality of Zhao (`arXiv:2304.01361v1`, Section 3, equation `(3.2)`,
with the swapped last-slot argument corrected), proved unconditionally under standard Lean axioms
from the quadratic Aleksandrov--Fenchel inequality and Jensen's inequality. The Orlicz--Minkowski
specializations `(3.3)` and `(3.4)` live in `Papers.«arxiv-2304.01361».OrliczMinkowski`.

## Main declarations

- `Papers.«arxiv-2304.01361».appendBody`,
  `Papers.«arxiv-2304.01361».afSymmTuple`,
  `Papers.«arxiv-2304.01361».afSymmAppendBody`: tuple constructors for $n$-tuples of convex
  bodies and their $r$-fold symmetrized tuples.
- `Papers.«arxiv-2304.01361».finset_prod_rpow_of_nonneg`: real power of a finite product of
  nonnegative reals.
- `Papers.«arxiv-2304.01361».classical_aleksandrovFenchel_full`,
  `Papers.«arxiv-2304.01361».classical_aleksandrovFenchel_eq_1_8`: multi-body classical
  Aleksandrov--Fenchel inequality in $r$-power and $1/r$-root forms (equation `(1.8)`).
- `Papers.«arxiv-2304.01361».classical_aleksandrovFenchel_rpow`: $r$-root classical
  Aleksandrov--Fenchel inequality with fixed final body.
- `Papers.«arxiv-2304.01361».orlicz_aleksandrovFenchel`: Orlicz--Aleksandrov--Fenchel inequality
  (equation `(3.2)`).

## Source correspondence

Compiled source: `main.tex` (`arXiv:2304.01361v1`).
- Section 1, Remark (`main.tex:117-121`), equation `(1.8)`.
- Section 3 (`main.tex:244-249`), equation `(3.2)` (equations `(3.3)` and `(3.4)` at
  `main.tex:251-265` live in `Papers.«arxiv-2304.01361».OrliczMinkowski`).

## Formalization notes

In `main.tex:246-249`, equation `(3.2)` prints $V(K_1, \dots, K_{n-1}, L_n)$ in place of
$V(K_1, \dots, K_{n-1}, K_n)$ and $K_n$ in place of $L_n$ inside the numerator product; see
`Papers/arxiv-2304.01361/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2304.01361/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Convex ConvexBody Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_01361

/-! ### Tuple constructors for $n$-body mixed volumes -/

section BodyTuples

/-- Append a final convex body `K` to an `(n - 1)`-tuple `C = (L₁, ..., L_{n-1})` to form the
$n$-tuple `(L₁, ..., L_{n-1}, K)`. -/
@[expose] def appendBody {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun j ↦ if h : j.1 < n - 1 then C ⟨j.1, h⟩ else K

/-- Definitional unfolding of `appendBody`. -/
theorem appendBody_def {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    appendBody C K = fun j ↦ if h : j.1 < n - 1 then C ⟨j.1, h⟩ else K := rfl

@[simp] theorem appendBody_castSucc {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (j : Fin (n - 1)) :
    appendBody C K ⟨j.1, by omega⟩ = C j := by
  simp [appendBody_def, j.2]

@[simp] theorem appendBody_last {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    appendBody C K ⟨n - 1, by omega⟩ = K := by
  simp [appendBody_def]

private def finRotateLast (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases (Fin.last m) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv := Fin.cases (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

/-- Permutation invariance equates `mixedVolume (appendBody C K)` with
`mixedVolume (consBody K C)`. -/
theorem mixedVolume_appendBody_eq_consBody {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (appendBody C K) = mixedVolume (consBody K C) := by
  cases n with
  | zero => omega
  | succ m =>
    have hcomp : appendBody C K ∘ finRotateLast m = consBody K C := by
      funext r
      refine Fin.cases ?_ ?_ r
      · simp [finRotateLast, appendBody_def, consBody_def]
      · intro i
        simp [finRotateLast, appendBody_def, consBody_def, i.2]
    rw [← hcomp, mixedVolume_comp_perm]

/-- For `r ≤ n`, `afSymmTuple r hr L i` replaces the first `r` entries of `L` with `L i`,
producing `(L_i, ..., L_i, L_{r+1}, ..., L_n)`. -/
@[expose] def afSymmTuple {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r) :
    Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun j ↦ if j.1 < r then L ⟨i.1, by omega⟩ else L j

/-- Definitional unfolding of `afSymmTuple`. -/
theorem afSymmTuple_def {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r) :
    afSymmTuple r hr L i = fun j ↦ if j.1 < r then L ⟨i.1, by omega⟩ else L j := rfl

/-- For `r ≤ n - 1`, `afSymmAppendBody r hr C K i` forms the $n$-tuple
`(L_i, ..., L_i, L_{r+1}, ..., L_{n-1}, K)` with `r` copies of `L_i` and `K` in the final slot. -/
@[expose] def afSymmAppendBody {n : ℕ} (r : ℕ) (hr : r ≤ n - 1)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r) :
    Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun j ↦ if h : j.1 < n - 1 then
    (if j.1 < r then C ⟨i.1, by omega⟩ else C ⟨j.1, h⟩) else K

/-- Definitional unfolding of `afSymmAppendBody`. -/
theorem afSymmAppendBody_def {n : ℕ} (r : ℕ) (hr : r ≤ n - 1)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r) :
    afSymmAppendBody r hr C K i = fun j ↦ if h : j.1 < n - 1 then
      (if j.1 < r then C ⟨i.1, by omega⟩ else C ⟨j.1, h⟩) else K := rfl

/-- `afSymmAppendBody r hr C K i` agrees entrywise with `afSymmTuple r _ (appendBody C K) i`. -/
theorem afSymmAppendBody_eq_afSymmTuple {n : ℕ} (r : ℕ) (hr : r ≤ n - 1)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r) :
    afSymmAppendBody r hr C K i = afSymmTuple r (by omega) (appendBody C K) i := by
  funext j
  dsimp only [afSymmAppendBody_def, afSymmTuple_def, appendBody_def]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

end BodyTuples

/-! ### Classical multi-body Aleksandrov--Fenchel inequality (eq. `(1.8)`) -/

section ClassicalAF

private def afInterpTuple {n : ℕ} (r : ℕ) (hr1 : r + 1 ≤ n)
    (L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r)
    (k : Fin (r + 2)) : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun j ↦ if j.1 < r + 1 - k.1 then L ⟨i.1, by omega⟩
    else if j.1 < r + 1 then L ⟨r, by omega⟩ else L j

private lemma afInterpTuple_zero {n : ℕ} (r : ℕ) (hr1 : r + 1 ≤ n)
    (L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r) :
    afInterpTuple r hr1 L i 0 = afSymmTuple (r + 1) hr1 L ⟨i.1, by omega⟩ := by
  funext j
  dsimp only [afInterpTuple, afSymmTuple_def]
  have h0 : (0 : Fin (r + 2)).1 = 0 := rfl
  by_cases hj : j.1 < r + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j.1 < r + 1 - (0 : Fin (r + 2)).1) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]

private lemma afInterpTuple_one {n : ℕ} (r : ℕ) (hr1 : r + 1 ≤ n)
    (L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r) :
    afInterpTuple r hr1 L i ⟨1, by omega⟩ = afSymmTuple r (by omega) L i := by
  funext j
  dsimp only [afInterpTuple, afSymmTuple_def]
  have h1 : (⟨1, by omega⟩ : Fin (r + 2)).1 = 1 := rfl
  by_cases hjr : j.1 < r
  · rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hjr h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hjr)]
    by_cases hjr2 : j.1 < r + 1
    · have hj_val : j.1 = r := by omega
      have hj_eq : j = ⟨r, by omega⟩ := Fin.ext hj_val
      have hjr2_val : j.1 < r + 1 := hjr2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjr2_val h), hj_eq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjr2)]

private lemma afInterpTuple_last {n : ℕ} (r : ℕ) (hr1 : r + 1 ≤ n)
    (L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r) :
    afInterpTuple r hr1 L i ⟨r + 1, by omega⟩ = afSymmTuple (r + 1) hr1 L ⟨r, by omega⟩ := by
  funext j
  dsimp only [afInterpTuple, afSymmTuple_def]
  rw [Nat.sub_self, ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma exists_perm_pair {n : ℕ} (hn2 : 2 ≤ n) {p1 p2 : Fin n} (hp12 : p1 ≠ p2) :
    ∃ τ : Equiv.Perm (Fin n), τ ⟨0, by omega⟩ = p1 ∧ τ ⟨1, by omega⟩ = p2 := by
  let q0 : Fin n := ⟨0, by omega⟩
  let q1 : Fin n := ⟨1, by omega⟩
  have hq01 : q0 ≠ q1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [q0, q1] at this
    omega
  let τ1 : Equiv.Perm (Fin n) := Equiv.swap q0 p1
  by_cases h : τ1 q1 = p2
  · exact ⟨τ1, Equiv.swap_apply_left q0 p1, h⟩
  · let τ : Equiv.Perm (Fin n) := τ1.trans (Equiv.swap (τ1 q1) p2)
    have h1 : τ1 q0 = p1 := Equiv.swap_apply_left q0 p1
    have hp1_ne : p1 ≠ τ1 q1 := by
      intro hp1
      have : τ1 p1 = q1 := by rw [hp1, Equiv.swap_apply_self]
      rw [Equiv.swap_apply_right] at this
      exact hq01 this
    refine ⟨τ, ?_, ?_⟩
    · dsimp [τ]
      rw [h1]
      exact Equiv.swap_apply_of_ne_of_ne hp1_ne hp12
    · dsimp [τ]
      exact Equiv.swap_apply_left (τ1 q1) p2

private lemma mixedVolume_update_two_sq_ge_mul {n : ℕ} (hn2 : 2 ≤ n)
    {p1 p2 : Fin n} (hp12 : p1 ≠ p2)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update (Function.update C p1 A) p2 A) *
      mixedVolume (Function.update (Function.update C p1 B) p2 B) ≤
    mixedVolume (Function.update (Function.update C p1 A) p2 B) ^ 2 := by
  let q0 : Fin n := ⟨0, by omega⟩
  let q1 : Fin n := ⟨1, by omega⟩
  obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_pair hn2 hp12
  let C' : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) := C ∘ τ
  have hcomp : ∀ X Y : ConvexBody (EuclideanSpace ℝ (Fin n)),
      Function.update (Function.update C' q0 X) q1 Y =
      Function.update (Function.update C p1 X) p2 Y ∘ τ := by
    intro X Y
    funext j
    dsimp only [Function.comp, C']
    by_cases hj1 : j = q1
    · subst hj1
      rw [Function.update_self, hτ1, Function.update_self]
    · rw [Function.update_of_ne hj1,
        Function.update_of_ne (fun h ↦ hj1 (τ.injective (h.trans hτ1.symm)))]
      by_cases hj0 : j = q0
      · subst hj0
        rw [Function.update_self, hτ0, Function.update_self]
      · rw [Function.update_of_ne hj0,
          Function.update_of_ne (fun h ↦ hj0 (τ.injective (h.trans hτ0.symm)))]
        rfl
  rw [← mixedVolume_comp_perm (Function.update (Function.update C p1 A) p2 A) τ,
    ← mixedVolume_comp_perm (Function.update (Function.update C p1 B) p2 B) τ,
    ← mixedVolume_comp_perm (Function.update (Function.update C p1 A) p2 B) τ,
    ← hcomp A A, ← hcomp B B, ← hcomp A B]
  exact mixedVolume_update_sq_ge_mul hn2 A B C'

private lemma mixedVolume_afInterpTuple_log_concave {n : ℕ} (r : ℕ) (hr1 : r + 1 ≤ n)
    (L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin r)
    (k : ℕ) (hk1 : 1 ≤ k) (hkr : k + 1 ≤ r + 1) :
    mixedVolume (afInterpTuple r hr1 L i ⟨k - 1, by omega⟩) *
      mixedVolume (afInterpTuple r hr1 L i ⟨k + 1, by omega⟩) ≤
    mixedVolume (afInterpTuple r hr1 L i ⟨k, by omega⟩) ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  let p1 : Fin n := ⟨r - k, by omega⟩
  let p2 : Fin n := ⟨r + 1 - k, by omega⟩
  have hp12 : p1 ≠ p2 := by
    intro h
    have := congrArg Fin.val h
    dsimp [p1, p2] at this
    omega
  let C₀ := afInterpTuple r hr1 L i ⟨k, by omega⟩
  let Ki := L ⟨i.1, by omega⟩
  let Kr := L ⟨r, by omega⟩
  have hC₀_p1 : C₀ p1 = Ki := by
    dsimp only [C₀, afInterpTuple, p1, Ki]
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
  have hC₀_p2 : C₀ p2 = Kr := by
    dsimp only [C₀, afInterpTuple, p2, Kr]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
  have h_prev : Function.update (Function.update C₀ p1 Ki) p2 Ki =
      afInterpTuple r hr1 L i ⟨k - 1, by omega⟩ := by
    funext j
    by_cases h2 : j = p2
    · subst h2
      simp only [Function.update_self, afInterpTuple, p2, Ki]
      rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
    · rw [Function.update_of_ne h2]
      by_cases h1 : j = p1
      · subst h1
        simp only [Function.update_self, afInterpTuple, p1, Ki]
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
      · rw [Function.update_of_ne h1]
        have hj_ne1 : j.1 ≠ r - k := fun h ↦ h1 (Fin.ext h)
        have hj_ne2 : j.1 ≠ r + 1 - k := fun h ↦ h2 (Fin.ext h)
        dsimp only [C₀, afInterpTuple, Ki, Kr]
        split_ifs with c1 c2 c3 c4 <;> first | rfl | omega
  have h_next : Function.update (Function.update C₀ p1 Kr) p2 Kr =
      afInterpTuple r hr1 L i ⟨k + 1, by omega⟩ := by
    funext j
    by_cases h2 : j = p2
    · subst h2
      simp only [Function.update_self, afInterpTuple, p2, Kr]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
    · rw [Function.update_of_ne h2]
      by_cases h1 : j = p1
      · subst h1
        simp only [Function.update_self, afInterpTuple, p1, Kr]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
      · rw [Function.update_of_ne h1]
        have hj_ne1 : j.1 ≠ r - k := fun h ↦ h1 (Fin.ext h)
        have hj_ne2 : j.1 ≠ r + 1 - k := fun h ↦ h2 (Fin.ext h)
        dsimp only [C₀, afInterpTuple, Ki, Kr]
        split_ifs with c1 c2 c3 c4 <;> first | rfl | omega
  have h_mid : Function.update (Function.update C₀ p1 Ki) p2 Kr = C₀ := by
    rw [← hC₀_p1, Function.update_eq_self, ← hC₀_p2, Function.update_eq_self]
  have h_goal := mixedVolume_update_two_sq_ge_mul hn2 hp12 Ki Kr C₀
  rwa [h_prev, h_next, h_mid] at h_goal

/-- Distribute a real power over a finite product of nonnegative real numbers. -/
theorem finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- **Classical multi-body Aleksandrov--Fenchel inequality** (`main.tex:117-121`, eq. `(1.8)`):
for $1 \le r \le n$ and convex bodies $L_1, \dots, L_n$ in $\mathbb{R}^n$ with nonempty interior,
$$\prod_{i=1}^r V(L_i, \dots, L_i, L_{r+1}, \dots, L_n) \le V(L_1, \dots, L_n)^r.$$ -/
theorem classical_aleksandrovFenchel_full {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hL : ∀ j, (interior (L j : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∏ i : Fin r, mixedVolume (afSymmTuple r hrn L i) ≤ mixedVolume L ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [Fin.prod_univ_one, pow_one]
      have h0 : afSymmTuple (0 + 1) hrn L 0 = L := by
        funext j
        have hi0 : (0 : Fin (0 + 1)).1 = 0 := rfl
        dsimp only [afSymmTuple_def]
        by_cases hj : j.1 < 0 + 1
        · have hj0 : (⟨(0 : Fin (0 + 1)).1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), hj0]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      rw [h0]
    · have ih_r := ih hr_pos (by omega)
      have h_step : ∀ i : Fin r,
          mixedVolume (afSymmTuple (r + 1) hrn L ⟨i.1, by omega⟩) ^ r *
            mixedVolume (afSymmTuple (r + 1) hrn L ⟨r, by omega⟩) ≤
          mixedVolume (afSymmTuple r (by omega) L i) ^ (r + 1) := by
        intro i
        let a : Fin (r + 2) → ℝ := fun k ↦ mixedVolume (afInterpTuple r hrn L i k)
        have ha_pos : ∀ k, 0 < a k := fun k ↦ by
          refine mixedVolume_pos_of_nonempty_interior fun j ↦ ?_
          dsimp only [afInterpTuple]
          split_ifs <;> exact hL _
        have hlc : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 ≤ r + 1) →
            a ⟨k - 1, by omega⟩ * a ⟨k + 1, by omega⟩ ≤ a ⟨k, by omega⟩ ^ 2 :=
          fun k hk1 hkr ↦ mixedVolume_afInterpTuple_log_concave r hrn L i k hk1 hkr
        have hpow := pow_ge_mul_pow_of_log_concave (by omega : 1 ≤ r + 1) ha_pos hlc 1 (by omega)
        simp only [a, Nat.add_sub_cancel, pow_one, afInterpTuple_zero, afInterpTuple_one,
          afInterpTuple_last] at hpow
        exact hpow
      have h_prod_nonneg : ∀ i : Fin r, 0 ≤
          mixedVolume (afSymmTuple (r + 1) hrn L ⟨i.1, by omega⟩) ^ r *
            mixedVolume (afSymmTuple (r + 1) hrn L ⟨r, by omega⟩) :=
        fun _ ↦ mul_nonneg (pow_nonneg (ConvexBody.mixedVolume_nonneg _) _)
          (ConvexBody.mixedVolume_nonneg _)
      have h_prod := finset_prod_le_prod_of_nonneg Finset.univ _ _
        (fun i _ ↦ h_prod_nonneg i) (fun i _ ↦ h_step i)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow, Finset.prod_pow] at h_prod
      have h_rhs_le : (∏ i : Fin r, mixedVolume (afSymmTuple r (by omega) L i)) ^ (r + 1) ≤
          (mixedVolume L ^ r) ^ (r + 1) :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ ConvexBody.mixedVolume_nonneg _) ih_r (r + 1)
      have h_comb : ((∏ i : Fin r, mixedVolume (afSymmTuple (r + 1) hrn L ⟨i.1, by omega⟩)) *
          mixedVolume (afSymmTuple (r + 1) hrn L ⟨r, by omega⟩)) ^ r ≤
          (mixedVolume L ^ (r + 1)) ^ r := by
        calc ((∏ i : Fin r, mixedVolume (afSymmTuple (r + 1) hrn L ⟨i.1, by omega⟩)) *
                mixedVolume (afSymmTuple (r + 1) hrn L ⟨r, by omega⟩)) ^ r
            = (∏ i : Fin r, mixedVolume (afSymmTuple (r + 1) hrn L ⟨i.1, by omega⟩)) ^ r *
                mixedVolume (afSymmTuple (r + 1) hrn L ⟨r, by omega⟩) ^ r := by rw [mul_pow]
          _ ≤ (∏ i : Fin r, mixedVolume (afSymmTuple r (by omega) L i)) ^ (r + 1) := h_prod
          _ ≤ (mixedVolume L ^ r) ^ (r + 1) := h_rhs_le
          _ = (mixedVolume L ^ (r + 1)) ^ r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have h_cancel := le_of_pow_le_pow_left₀ hr_pos.ne'
        (pow_nonneg (ConvexBody.mixedVolume_nonneg _) _) h_comb
      rwa [Fin.prod_univ_castSucc]

/-- **Classical multi-body Aleksandrov--Fenchel inequality in $1/r$-root form**
(`main.tex:120-121`, eq. `(1.8)`): for $1 \le r \le n$ and convex bodies $L_1, \dots, L_n$ in
$\mathbb{R}^n$ with nonempty interior,
$$\prod_{i=1}^r V(L_i, \dots, L_i, L_{r+1}, \dots, L_n)^{1/r} \le V(L_1, \dots, L_n).$$ -/
theorem classical_aleksandrovFenchel_eq_1_8 {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hL : ∀ j, (interior (L j : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∏ i : Fin r, mixedVolume (afSymmTuple r hrn L i) ^ ((1 : ℝ) / (r : ℝ)) ≤
      mixedVolume L := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hfull := classical_aleksandrovFenchel_full hr1 hrn hL
  rw [← finset_prod_rpow_of_nonneg _ _ (fun _ _ ↦ ConvexBody.mixedVolume_nonneg _)]
  calc (∏ i : Fin r, mixedVolume (afSymmTuple r hrn L i)) ^ ((1 : ℝ) / (r : ℝ))
      ≤ (mixedVolume L ^ r) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ ConvexBody.mixedVolume_nonneg _) hfull
          (one_div_nonneg.mpr hr_pos.le)
    _ = mixedVolume L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (ConvexBody.mixedVolume_nonneg _),
          mul_one_div_cancel hr_pos.ne', Real.rpow_one]

/-- **$r$-root classical Aleksandrov--Fenchel inequality with fixed final body**:
for $1 \le r \le n - 1$,
$$\prod_{i=1}^r V(L_i, \dots, L_i, L_{r+1}, \dots, L_{n-1}, K)^{1/r}
  \le V(L_1, \dots, L_{n-1}, K).$$ -/
theorem classical_aleksandrovFenchel_rpow {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n - 1)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (interior (C j : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∏ i : Fin r, mixedVolume (afSymmAppendBody r hr C K i) ^ ((1 : ℝ) / (r : ℝ)) ≤
      mixedVolume (appendBody C K) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hL : ∀ j : Fin n,
      (interior (appendBody C K j : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
    intro j
    dsimp only [appendBody_def]
    split_ifs with h
    · exact hC _
    · exact hK
  have hfull := classical_aleksandrovFenchel_full hr1 (by omega : r ≤ n) hL
  simp_rw [afSymmAppendBody_eq_afSymmTuple]
  rw [← finset_prod_rpow_of_nonneg _ _ (fun _ _ ↦ ConvexBody.mixedVolume_nonneg _)]
  calc (∏ i : Fin r, mixedVolume (afSymmTuple r (by omega) (appendBody C K) i)) ^
          ((1 : ℝ) / (r : ℝ))
      ≤ (mixedVolume (appendBody C K) ^ r) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ ConvexBody.mixedVolume_nonneg _) hfull
          (one_div_nonneg.mpr hr_pos.le)
    _ = mixedVolume (appendBody C K) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (ConvexBody.mixedVolume_nonneg _),
          mul_one_div_cancel hr_pos.ne', Real.rpow_one]

end ClassicalAF

/-! ### Orlicz--Aleksandrov--Fenchel inequality (Section 3, eq. `(3.2)`) -/

section OrliczAF

/-- **Orlicz--Aleksandrov--Fenchel inequality (full index range $1 \le r \le n$)**
(`main.tex:244-249`, eq. `(3.2)`, Zhao 2018): for $1 \le n$, $1 \le r \le n$, $\varphi \in \Phi$,
and convex bodies $K_1, \dots, K_{n-1}, K_n, L_n$ containing the origin in their interior, writing
$M = (K_1, \dots, K_{n-1}, L_n)$,
$$V(K_1, \dots, K_{n-1}, K_n) \cdot
  \varphi\left(\frac{\prod_{i=1}^r V(M_i, \dots, M_i, M_{r+1}, \dots, M_n)^{1/r}}
    {V(K_1, \dots, K_{n-1}, K_n)}\right)
  \le V_\varphi(K_1, \dots, K_{n-1}, K_n, L_n).$$
For $r \le n - 1$ this agrees with `orlicz_aleksandrovFenchel`; at $r = n$ the $n$-th factor of the
numerator product is $V(L_n)^{1/n}$, directly recovering `(3.3)` when $K_1 = \dots = K_n = K$. -/
theorem orlicz_aleksandrovFenchel_le_dim {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    mixedVolume (appendBody C K) *
      φ ((∏ i : Fin r, mixedVolume (afSymmTuple r hrn (appendBody C L) i) ^ ((1 : ℝ) / (r : ℝ))) /
        mixedVolume (appendBody C K)) ≤
    orliczMultipleMixedVolume φ C K L := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let μ := normalizedMixedVolumeMeasure C K
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedMixedVolumeMeasure hn hC h0K
  let g : S → ℝ := fun u ↦ L.innerSupportFun u.1 / K.innerSupportFun u.1
  have hg_cont : Continuous g := continuous_sphere_innerSupportFun_div L h0K
  obtain ⟨rL, RL, hrL_pos, hrL_le, hL_bnd⟩ := exists_bounds_innerSupportFun_sphere hn h0L
  obtain ⟨rK, RK, hrK_pos, hrK_le, hK_bnd⟩ := exists_bounds_innerSupportFun_sphere hn h0K
  have hRK_pos : 0 < RK := lt_of_lt_of_le hrK_pos hrK_le
  let a : ℝ := rL / RK
  let b : ℝ := RL / rK
  have ha_pos : 0 < a := div_pos hrL_pos hRK_pos
  have hg_mem : ∀ u : S, g u ∈ Set.Icc a b := fun u ↦
    ⟨div_le_div₀ (innerSupportFun_nonneg_of_zero_mem_interior h0L u) (hL_bnd u).1
       (innerSupportFun_pos_of_zero_mem_interior h0K u) (hK_bnd u).2,
     div_le_div₀ (le_trans hrL_pos.le hrL_le) (hL_bnd u).2 hrK_pos (hK_bnd u).1⟩
  have hconv_ab : ConvexOn ℝ (Set.Icc a b) φ :=
    ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦
      hφ.convexOn.2 (le_trans ha_pos.le hx.1) (le_trans ha_pos.le hy.1) hu hv huv⟩
  have hcont_ab : ContinuousOn φ (Set.Icc a b) :=
    hφ.continuousOn_Ioi.mono (fun x hx ↦ lt_of_lt_of_le ha_pos hx.1)
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφg_cont : Continuous (φ ∘ g) := continuous_sphere_orlicz_ratio hφ h0L h0K
  have hφg_int : Integrable (φ ∘ g) μ :=
    hφg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjensen := hconv_ab.map_integral_le hcont_ab isClosed_Icc (ae_of_all _ hg_mem)
    hg_int hφg_int
  have hvK_pos : 0 < mixedVolume (appendBody C K) := by
    refine mixedVolume_pos_of_nonempty_interior fun j ↦ ?_
    dsimp only [appendBody_def]
    split_ifs <;> [exact ⟨0, hC _⟩; exact ⟨0, h0K⟩]
  have hint_g : ∫ u : S, g u ∂μ =
      mixedVolume (appendBody C L) / mixedVolume (appendBody C K) := by
    dsimp only [μ, g]
    rw [integral_normalizedMixedVolumeMeasure hC h0K, integral_mixedVolumeMeasure C h0K]
    have hsimp : ∫ u : S,
        ((n : ℝ)⁻¹ * K.innerSupportFun u.1) * (L.innerSupportFun u.1 / K.innerSupportFun u.1)
        ∂mixedAreaMeasure C = mixedVolume (consBody L C) := by
      rw [mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L C]
      have hcongr : ∫ u : S,
          ((n : ℝ)⁻¹ * K.innerSupportFun u.1) * (L.innerSupportFun u.1 / K.innerSupportFun u.1)
          ∂mixedAreaMeasure C =
          ∫ u : S, (n : ℝ)⁻¹ * L.innerSupportFun u.1 ∂mixedAreaMeasure C := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hpos := (innerSupportFun_pos_of_zero_mem_interior h0K u).ne'
        field_simp [hpos]
      rw [hcongr, integral_const_mul]
    rw [hsimp, mixedVolume_appendBody_eq_consBody hn C K,
      mixedVolume_appendBody_eq_consBody hn C L, div_eq_inv_mul, mul_comm]
  have hint_φg : ∫ u : S, (φ ∘ g) u ∂μ =
      (mixedVolume (appendBody C K))⁻¹ * orliczMultipleMixedVolume φ C K L := by
    dsimp only [μ, Function.comp, g]
    rw [integral_normalizedMixedVolumeMeasure hC h0K, integral_mixedVolumeMeasure C h0K,
      orliczMultipleMixedVolume_def, mixedVolume_appendBody_eq_consBody hn C K]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    ring
  dsimp only [Function.comp] at hjensen hint_φg
  rw [hint_g, hint_φg] at hjensen
  have hL_int : ∀ j : Fin n,
      (interior (appendBody C L j : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
    intro j
    dsimp only [appendBody_def]
    split_ifs <;> [exact ⟨0, hC _⟩; exact ⟨0, h0L⟩]
  have h_af := classical_aleksandrovFenchel_eq_1_8 hr1 hrn hL_int
  have h_ratio_le :
      (∏ i : Fin r, mixedVolume (afSymmTuple r hrn (appendBody C L) i) ^ ((1 : ℝ) / (r : ℝ))) /
        mixedVolume (appendBody C K) ≤
      mixedVolume (appendBody C L) / mixedVolume (appendBody C K) :=
    div_le_div_of_nonneg_right h_af hvK_pos.le
  have h_ratio_nn : 0 ≤
      (∏ i : Fin r, mixedVolume (afSymmTuple r hrn (appendBody C L) i) ^ ((1 : ℝ) / (r : ℝ))) /
        mixedVolume (appendBody C K) :=
    div_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (ConvexBody.mixedVolume_nonneg _) _)
      hvK_pos.le
  have h_top_nn : 0 ≤ mixedVolume (appendBody C L) / mixedVolume (appendBody C K) :=
    le_trans h_ratio_nn h_ratio_le
  have hφ_mono := hφ.monotoneOn h_ratio_nn h_top_nn h_ratio_le
  have h_le : φ ((∏ i : Fin r,
      mixedVolume (afSymmTuple r hrn (appendBody C L) i) ^ ((1 : ℝ) / (r : ℝ))) /
      mixedVolume (appendBody C K)) ≤
      (mixedVolume (appendBody C K))⁻¹ * orliczMultipleMixedVolume φ C K L :=
    hφ_mono.trans hjensen
  calc mixedVolume (appendBody C K) *
        φ ((∏ i : Fin r,
            mixedVolume (afSymmTuple r hrn (appendBody C L) i) ^ ((1 : ℝ) / (r : ℝ))) /
          mixedVolume (appendBody C K))
      ≤ mixedVolume (appendBody C K) *
          ((mixedVolume (appendBody C K))⁻¹ * orliczMultipleMixedVolume φ C K L) :=
        mul_le_mul_of_nonneg_left h_le hvK_pos.le
    _ = orliczMultipleMixedVolume φ C K L :=
        mul_inv_cancel_left₀ hvK_pos.ne' _

/-- **Orlicz--Aleksandrov--Fenchel inequality** (`main.tex:244-249`, eq. `(3.2)`, Zhao 2018):
for $2 \le n$, $1 \le r \le n - 1$, $\varphi \in \Phi$, and convex bodies $K_1, \dots, K_{n-1},
K_n, L_n$ containing the origin in their interior,
$$V(K_1, \dots, K_{n-1}, K_n) \cdot
  \varphi\left(\frac{\prod_{i=1}^r V(K_i, \dots, K_i, K_{r+1}, \dots, K_{n-1}, L_n)^{1/r}}
    {V(K_1, \dots, K_{n-1}, K_n)}\right)
  \le V_\varphi(K_1, \dots, K_{n-1}, K_n, L_n).$$ -/
theorem orlicz_aleksandrovFenchel {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ n - 1)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    mixedVolume (appendBody C K) *
      φ ((∏ i : Fin r, mixedVolume (afSymmAppendBody r hr C L i) ^ ((1 : ℝ) / (r : ℝ))) /
        mixedVolume (appendBody C K)) ≤
    orliczMultipleMixedVolume φ C K L := by
  have h := orlicz_aleksandrovFenchel_le_dim (by omega) hr1 (by omega) hφ hC h0K h0L
  simpa only [afSymmAppendBody_eq_afSymmTuple] using h

end OrliczAF

end Papers.arxiv_2304_01361
