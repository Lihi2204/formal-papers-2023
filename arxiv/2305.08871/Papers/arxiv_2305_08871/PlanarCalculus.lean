module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurusch Ebrahimi-Fard, Frederic Patras,
   "Effective Action in Free Probability", arXiv:2305.08871, https://arxiv.org/abs/2305.08871,
   DOI: https://doi.org/10.61102/1024-2953-mprf.2024.30.1.006. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08871.PlanarAlgebra

import Mathlib.Tactic.Ring

/-!
# Planar Functional Calculus on Formal Word Series

This module formalizes Section 4 of Ebrahimi-Fard and Patras, *Effective Action in Free
Probability* (`arXiv:2305.08871v1`), developing left planar partial derivations on
`TauCeti.WordSeries ι K`.

## Main declarations

- `Papers.arxiv_2305_08871.partialDeriv`, `wordDeriv`, `diffField`, `intField`:
  planar partial derivative `∂/∂x_j`, iterated word derivative, differential field
  `∂ f`, and integral field `∫ f := (x_i f)`.
- `Papers.arxiv_2305_08871.partialDeriv_comm_ne`: non-commutativity of mixed planar partial
  derivatives (`∂²/(∂x_i ∂x_j) ≠ ∂²/(∂x_j ∂x_i)` for distinct letters).
- `Papers.arxiv_2305_08871.sum_X_mul_partialDeriv`: series reconstruction identity
  `f = f₀ + ∑ i, X i * ∂_i f`.
- `Papers.arxiv_2305_08871.partialDeriv_mul`: planar Leibniz rule
  `∂_i (f g) = (∂_i f) g + f₀ • ∂_i g`.
- `Papers.arxiv_2305_08871.partialDeriv_subst`: planar chain rule
  `∂_i (f ∘ g) = ∑ m, (∂_i g_m) * ((∂_m f) ∘ g)`.
- `Papers.arxiv_2305_08871.partialDeriv_shiftedComp`, `partialDeriv_leftPrec`,
  `partialDeriv_rightSucc`, `partialDeriv_jointMomentSeries`: algebraic calculus rules
  `\eqref{chain1}`, `\eqref{chain2}`, `\eqref{chain3}`, and Corollary `\label{cordergenf}`.

## Source correspondence

- `1PI_final-arXiv-1.tex`:
  - Section `\label{sect:planarCalc}`: partial derivations, `wordDeriv`, non-commutativity, Lemma
    `\label{chain1,chain2,chain3}`, and Corollary `\label{cordergenf}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_08871

open Finset TauCeti

section PartialDeriv

variable {ι K : Type*}

/-- Left planar partial derivative `∂/∂x_j` on `TauCeti.WordSeries ι K`:
`(∂_j f)_w = f_{j w}`. -/
def partialDeriv (j : ι) (f : WordSeries ι K) : WordSeries ι K :=
  WordSeries.mk fun w => WordSeries.coeff (FreeMonoid.of j * w) f

theorem partialDeriv_def (j : ι) (f : WordSeries ι K) :
    partialDeriv j f = WordSeries.mk fun w => WordSeries.coeff (FreeMonoid.of j * w) f := by
  rfl

@[simp]
theorem coeff_partialDeriv (j : ι) (f : WordSeries ι K) (w : FreeMonoid ι) :
    WordSeries.coeff w (partialDeriv j f) = WordSeries.coeff (FreeMonoid.of j * w) f :=
  WordSeries.coeff_mk _ w

@[simp]
theorem constantCoeff_partialDeriv [Semiring K] (j : ι) (f : WordSeries ι K) :
    WordSeries.constantCoeff (partialDeriv j f) = WordSeries.coeff (FreeMonoid.of j) f := by
  rw [WordSeries.constantCoeff_apply, coeff_partialDeriv, mul_one]

@[simp]
theorem partialDeriv_zero [Zero K] (j : ι) :
    partialDeriv j (0 : WordSeries ι K) = 0 := by
  ext w; simp

@[simp]
theorem partialDeriv_add [Semiring K] (j : ι) (f g : WordSeries ι K) :
    partialDeriv j (f + g) = partialDeriv j f + partialDeriv j g := by
  ext w; simp

@[simp]
theorem partialDeriv_sub [Ring K] (j : ι) (f g : WordSeries ι K) :
    partialDeriv j (f - g) = partialDeriv j f - partialDeriv j g := by
  ext w; simp [sub_eq_add_neg]

@[simp]
theorem partialDeriv_neg [Ring K] (j : ι) (f : WordSeries ι K) :
    partialDeriv j (-f) = -partialDeriv j f := by
  ext w; simp

@[simp]
theorem partialDeriv_smul [CommSemiring K] (j : ι) (r : K) (f : WordSeries ι K) :
    partialDeriv j (r • f) = r • partialDeriv j f := by
  ext w; simp

@[simp]
theorem partialDeriv_C [Semiring K] (j : ι) (u : K) :
    partialDeriv j (WordSeries.C u : WordSeries ι K) = 0 := by
  ext w
  classical
  simp only [coeff_partialDeriv, WordSeries.coeff_C, WordSeries.coeff_zero]
  have hne : FreeMonoid.of j * w ≠ 1 := by
    intro h
    have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) h
    simp at hl
  simp [hne]

@[simp]
theorem partialDeriv_one [Semiring K] (j : ι) :
    partialDeriv j (1 : WordSeries ι K) = 0 := by
  simpa only [map_one] using partialDeriv_C (ι := ι) (K := K) j 1

@[simp]
theorem partialDeriv_X [DecidableEq ι] [Semiring K] (j i : ι) :
    partialDeriv j (WordSeries.X i : WordSeries ι K) = if j = i then 1 else 0 := by
  classical
  ext w
  rw [coeff_partialDeriv, WordSeries.coeff_X]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, WordSeries.coeff_one]
    by_cases hw : w = 1
    · subst hw; simp
    · have hne : FreeMonoid.of j * w ≠ FreeMonoid.of j := by
        intro h
        have hw1 : w = 1 := mul_left_cancel (a := FreeMonoid.of j) (by simpa using h)
        exact hw hw1
      simp [hw, hne]
  · simp only [hji, ↓reduceIte, WordSeries.coeff_zero]
    have hne : FreeMonoid.of j * w ≠ FreeMonoid.of i := by
      intro h
      have hl := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hl
      exact hji (List.cons.inj hl).1
    simp [hne]

/-- Left planar partial derivative as a `K`-linear map. -/
def partialDerivLinearMap [CommSemiring K] (j : ι) :
    WordSeries ι K →ₗ[K] WordSeries ι K where
  toFun := partialDeriv j
  map_add' := partialDeriv_add j
  map_smul' := partialDeriv_smul j

@[simp]
theorem partialDerivLinearMap_apply [CommSemiring K] (j : ι) (f : WordSeries ι K) :
    partialDerivLinearMap j f = partialDeriv j f := by
  rfl

private lemma coeff_X_mul_series [DecidableEq ι] [Semiring K] (i j : ι) (w : FreeMonoid ι)
    (g : WordSeries ι K) :
    WordSeries.coeff (FreeMonoid.of j * w) (WordSeries.X i * g) =
      if j = i then WordSeries.coeff w g else 0 := by
  have hX : (WordSeries.X i : WordSeries ι K) = WordSeries.monomial (FreeMonoid.of i) 1 := by
    ext v; classical simp
  rw [hX]
  by_cases hji : j = i
  · subst hji; simp [WordSeries.coeff_monomial_mul]
  · simp only [hji, ↓reduceIte]
    rw [WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
    refine sum_eq_zero fun x hx => ?_
    rw [mem_range] at hx
    have hne : FreeMonoid.ofList ((FreeMonoid.of j * w).toList.take x) ≠ FreeMonoid.of i := by
      intro hp1
      have hl := congrArg FreeMonoid.toList hp1
      simp only [FreeMonoid.toList_of] at hl
      cases x with
      | zero => simp at hl
      | succ x' =>
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
          List.take_succ_cons, List.cons.injEq] at hl
        exact hji hl.1
    classical
    simp only [WordSeries.coeff_monomial, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro heq
    exact False.elim (hne (by simpa using heq))

/-- Action on a monomial word starting with letter `i`:
`∂/∂x_j (C u * X i * g) = δ_{ji} C u * g`. -/
theorem partialDeriv_C_mul_X_mul [DecidableEq ι] [CommSemiring K] (j : ι) (u : K)
    (i : ι) (g : WordSeries ι K) :
    partialDeriv j (WordSeries.C u * (WordSeries.X i * g)) =
      if j = i then WordSeries.C u * g else 0 := by
  ext w
  rw [coeff_partialDeriv, WordSeries.coeff_C_mul, coeff_X_mul_series]
  split_ifs <;> simp

/-- Iterated planar derivative along a word `u = i₁ ⋯ i_k`:
`wordDeriv [i₁, ..., i_k] f := (∂_{i_k} ⋯ ∘ ∂_{i₁}) f`. -/
def wordDeriv : List ι → WordSeries ι K → WordSeries ι K
  | [], f => f
  | i :: is, f => wordDeriv is (partialDeriv i f)

@[simp]
theorem wordDeriv_nil (f : WordSeries ι K) :
    wordDeriv [] f = f := by
  rfl

@[simp]
theorem wordDeriv_cons (i : ι) (is : List ι) (f : WordSeries ι K) :
    wordDeriv (i :: is) f = wordDeriv is (partialDeriv i f) := by
  rfl

@[simp]
theorem wordDeriv_append (u v : List ι) (f : WordSeries ι K) :
    wordDeriv (u ++ v) f = wordDeriv v (wordDeriv u f) := by
  induction u generalizing f with
  | nil => simp
  | cons i u ih => simp [ih]

@[simp]
theorem wordDeriv_zero [Zero K] (u : List ι) :
    wordDeriv u (0 : WordSeries ι K) = 0 := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [ih]

@[simp]
theorem wordDeriv_add [Semiring K] (u : List ι) (f g : WordSeries ι K) :
    wordDeriv u (f + g) = wordDeriv u f + wordDeriv u g := by
  induction u generalizing f g with
  | nil => rfl
  | cons i u ih => simp [ih]

@[simp]
theorem wordDeriv_sub [Ring K] (u : List ι) (f g : WordSeries ι K) :
    wordDeriv u (f - g) = wordDeriv u f - wordDeriv u g := by
  induction u generalizing f g with
  | nil => rfl
  | cons i u ih => simp [ih]

@[simp]
theorem wordDeriv_neg [Ring K] (u : List ι) (f : WordSeries ι K) :
    wordDeriv u (-f) = -wordDeriv u f := by
  induction u generalizing f with
  | nil => rfl
  | cons i u ih => simp [ih]

@[simp]
theorem wordDeriv_smul [CommSemiring K] (u : List ι) (r : K) (f : WordSeries ι K) :
    wordDeriv u (r • f) = r • wordDeriv u f := by
  induction u generalizing f with
  | nil => rfl
  | cons i u ih => simp [ih]

@[simp]
theorem coeff_wordDeriv (u : List ι) (f : WordSeries ι K) (w : FreeMonoid ι) :
    WordSeries.coeff w (wordDeriv u f) = WordSeries.coeff (FreeMonoid.ofList u * w) f := by
  induction u generalizing f w with
  | nil => simp
  | cons i u ih =>
    rw [wordDeriv_cons, ih, coeff_partialDeriv, FreeMonoid.ofList_cons, mul_assoc]

/-- Coefficient extraction formula `f^{(k)}_{i₁⋯i_k} = (∂_{i_k} ⋯ ∂_{i₁} f)|_{x = 0}`. -/
@[simp]
theorem constantCoeff_wordDeriv [Semiring K] (u : List ι) (f : WordSeries ι K) :
    WordSeries.constantCoeff (wordDeriv u f) = WordSeries.coeff (FreeMonoid.ofList u) f := by
  rw [WordSeries.constantCoeff_apply, coeff_wordDeriv, mul_one]

/-- Non-commutativity of mixed planar partial derivatives:
if `i ≠ j`, then `∂_i (∂_j f) ≠ ∂_j (∂_i f)` on the word `x_i x_j` (and for `f = x_j x_i`). -/
theorem partialDeriv_comm_ne [Semiring K] [Nontrivial K] {i j : ι} (hij : i ≠ j) :
    ∃ f : WordSeries ι K,
      partialDeriv i (partialDeriv j f) ≠ partialDeriv j (partialDeriv i f) := by
  refine ⟨WordSeries.X j * WordSeries.X i, ?_⟩
  intro h
  have hc := congrArg WordSeries.constantCoeff h
  have h1 : WordSeries.constantCoeff
      (partialDeriv i (partialDeriv j (WordSeries.X j * WordSeries.X i : WordSeries ι K))) = 1 := by
    rw [WordSeries.constantCoeff_apply, coeff_partialDeriv, coeff_partialDeriv, mul_one]
    classical
    have hXi : (WordSeries.X i : WordSeries ι K) = WordSeries.monomial (FreeMonoid.of i) 1 := by
      ext v; simp
    have hXj : (WordSeries.X j : WordSeries ι K) = WordSeries.monomial (FreeMonoid.of j) 1 := by
      ext v; simp
    rw [hXj, hXi, WordSeries.monomial_mul_monomial, mul_one, WordSeries.coeff_monomial]
    simp
  have h2 : WordSeries.constantCoeff
      (partialDeriv j (partialDeriv i (WordSeries.X j * WordSeries.X i : WordSeries ι K))) = 0 := by
    rw [WordSeries.constantCoeff_apply, coeff_partialDeriv, coeff_partialDeriv, mul_one]
    classical
    have hXi : (WordSeries.X i : WordSeries ι K) = WordSeries.monomial (FreeMonoid.of i) 1 := by
      ext v; simp
    have hXj : (WordSeries.X j : WordSeries ι K) = WordSeries.monomial (FreeMonoid.of j) 1 := by
      ext v; simp
    have hne : FreeMonoid.of i * FreeMonoid.of j ≠ FreeMonoid.of j * FreeMonoid.of i := by
      intro heq
      have hl : [i, j] = [j, i] := by simpa using congrArg FreeMonoid.toList heq
      exact hij (List.cons.inj hl).1
    rw [hXj, hXi, WordSeries.monomial_mul_monomial, mul_one, WordSeries.coeff_monomial]
    simp [hne]
  rw [h1, h2] at hc
  exact one_ne_zero hc

/-- Differential field `∂f := (∂_1 f, ..., ∂_n f)`. -/
def diffField (f : WordSeries ι K) : ι → WordSeries ι K :=
  fun i => partialDeriv i f

theorem diffField_def (f : WordSeries ι K) :
    diffField f = fun i => partialDeriv i f := by
  rfl

@[simp]
theorem diffField_apply (f : WordSeries ι K) (i : ι) :
    diffField f i = partialDeriv i f := by
  rfl

/-- Integral field `∫ f := (x_1 f, ..., x_n f)`. -/
def intField [Semiring K] (f : WordSeries ι K) : ι → WordSeries ι K :=
  fun i => WordSeries.X i * f

theorem intField_def [Semiring K] (f : WordSeries ι K) :
    intField f = fun i => WordSeries.X i * f := by
  rfl

@[simp]
theorem intField_apply [Semiring K] (f : WordSeries ι K) (i : ι) :
    intField f i = WordSeries.X i * f := by
  rfl

theorem constantCoeff_intField [Semiring K] (f : WordSeries ι K) (i : ι) :
    WordSeries.constantCoeff (intField f i) = 0 := by
  simp

@[simp]
theorem partialDeriv_X_mul [DecidableEq ι] [Semiring K] (f : WordSeries ι K) (i j : ι) :
    partialDeriv j (WordSeries.X i * f) = if j = i then f else 0 := by
  ext w
  rw [coeff_partialDeriv, coeff_X_mul_series]
  split_ifs <;> simp

theorem partialDeriv_intField [DecidableEq ι] [Semiring K] (f : WordSeries ι K) (i j : ι) :
    partialDeriv j (intField f i) = if j = i then f else 0 := by
  rw [intField_apply, partialDeriv_X_mul]

/-- Right-shifted composition coincides with formal substitution at the integral field:
`f ∘ (∫ g) = f ≺ g`. -/
theorem subst_intField [Fintype ι] [CommSemiring K] (f g : WordSeries ι K) :
    WordSeries.subst f (intField g) = leftPrec f g := by
  rw [leftPrec_def, WordSeries.substRight_def]
  rfl

/-- Series reconstruction from its constant term and planar partial derivatives:
`f = C (f₀) + ∑ i, X i * ∂_i f`. -/
theorem sum_X_mul_partialDeriv [Fintype ι] [CommSemiring K] (f : WordSeries ι K) :
    WordSeries.C (WordSeries.constantCoeff f) + ∑ i : ι, WordSeries.X i * partialDeriv i f = f := by
  classical
  ext w
  rw [WordSeries.coeff_add, WordSeries.coeff_C]
  have hsum : WordSeries.coeff w (∑ i : ι, WordSeries.X i * partialDeriv i f) =
      ∑ i : ι, WordSeries.coeff w (WordSeries.X i * partialDeriv i f) := by
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [sum_insert ha, ih]
  rw [hsum]
  cases hl : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.ext hl
    subst hw1
    simp only [↓reduceIte, ← WordSeries.constantCoeff_apply]
    have h0 : (∑ i : ι, WordSeries.constantCoeff (WordSeries.X i * partialDeriv i f)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      simp
    rw [h0, add_zero]
  | cons j xs =>
    have hw : w = FreeMonoid.of j * FreeMonoid.ofList xs := FreeMonoid.ext (by simp [hl])
    have hw1 : w ≠ 1 := by
      intro h
      have hlen := congrArg (fun x : FreeMonoid ι => x.toList.length) h
      simp [hl] at hlen
    simp only [hw1, ↓reduceIte, zero_add]
    rw [hw]
    simp_rw [coeff_X_mul_series]
    rw [sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · simp

/-- Uniqueness of constant-free series with the same differential field:
if `f₀ = g₀` and `∂_i f = ∂_i g` for all `i`, then `f = g`. -/
theorem eq_of_partialDeriv_eq [Semiring K] {f g : WordSeries ι K}
    (h0 : WordSeries.constantCoeff f = WordSeries.constantCoeff g)
    (hderiv : ∀ i : ι, partialDeriv i f = partialDeriv i g) :
    f = g := by
  ext w
  cases hl : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.ext hl
    subst hw1
    simpa [WordSeries.constantCoeff_apply] using h0
  | cons j xs =>
    have hw : w = FreeMonoid.of j * FreeMonoid.ofList xs := FreeMonoid.ext (by simp [hl])
    have hc := congrArg (WordSeries.coeff (FreeMonoid.ofList xs)) (hderiv j)
    simpa [hw] using hc

end PartialDeriv

/-! ### Planar Leibniz rule and planar chain rule -/

section LeibnizAndChain

variable {ι κ K : Type*}

/-- Planar Leibniz rule `\eqref{Leibniz}`:
`∂/∂x_j (f g) = (∂/∂x_j f) * g + f₀ • ∂/∂x_j g`. -/
theorem partialDeriv_mul [CommSemiring K] (j : ι) (f g : WordSeries ι K) :
    partialDeriv j (f * g) =
      partialDeriv j f * g + WordSeries.C (WordSeries.constantCoeff f) * partialDeriv j g := by
  ext w
  rw [WordSeries.coeff_add, coeff_partialDeriv, WordSeries.coeff_C_mul, coeff_partialDeriv,
    WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal,
    WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  have hlen : (FreeMonoid.of j * w).toList.length = w.toList.length + 1 := by simp
  rw [hlen, sum_range_succ']
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.take_zero, List.drop_zero, FreeMonoid.ofList_nil, ← WordSeries.constantCoeff_apply]
  have htail : (∑ x ∈ range (w.toList.length + 1),
      WordSeries.coeff (FreeMonoid.ofList ((j :: w.toList).take (x + 1))) f *
        WordSeries.coeff (FreeMonoid.ofList ((j :: w.toList).drop (x + 1))) g) =
      ∑ x ∈ range (w.toList.length + 1),
        WordSeries.coeff (FreeMonoid.ofList (w.toList.take x)) (partialDeriv j f) *
          WordSeries.coeff (FreeMonoid.ofList (w.toList.drop x)) g := by
    refine sum_congr rfl fun x _ => ?_
    simp only [List.take_succ_cons, List.drop_succ_cons, FreeMonoid.ofList_cons,
      coeff_partialDeriv]
  have hgw : FreeMonoid.ofList (j :: w.toList) = FreeMonoid.of j * w := FreeMonoid.ext (by simp)
  rw [htail, hgw, add_comm]

/-- Constant-free planar Leibniz rule: if `f₀ = 0`, then `∂_j (f * g) = (∂_j f) * g`. -/
theorem partialDeriv_mul_of_constantCoeff_eq_zero [CommSemiring K] (j : ι)
    {f : WordSeries ι K} (hf : WordSeries.constantCoeff f = 0) (g : WordSeries ι K) :
    partialDeriv j (f * g) = partialDeriv j f * g := by
  rw [partialDeriv_mul, hf, map_zero, zero_mul, add_zero]

private lemma coeff_partialDeriv_lift_single [CommSemiring K]
    (j : κ) {g : ι → WordSeries κ K} (hg : ∀ i, WordSeries.constantCoeff (g i) = 0)
    (m : ι) (v : FreeMonoid ι) (w : FreeMonoid κ) :
    WordSeries.coeff w (partialDeriv j (FreeMonoid.lift g (FreeMonoid.of m * v))) =
      WordSeries.coeff w (partialDeriv j (g m) * FreeMonoid.lift g v) := by
  rw [map_mul, FreeMonoid.lift_eval_of, partialDeriv_mul_of_constantCoeff_eq_zero j (hg m)]

/-- Planar chain rule `\eqref{chain}`: for `f ∈ R_X` and constant-free `g : ι → WordSeries κ K`,
`∂/∂x_j (f ∘ g) = ∑ m, (∂_j g_m) * ((∂_m f) ∘ g)`. -/
theorem partialDeriv_subst [Fintype ι] [CommSemiring K] (j : κ)
    (f : WordSeries ι K) {g : ι → WordSeries κ K}
    (hg : ∀ i, WordSeries.constantCoeff (g i) = 0) :
    partialDeriv j (WordSeries.subst f g) =
      ∑ m : ι, partialDeriv j (g m) * WordSeries.subst (partialDeriv m f) g := by
  classical
  ext w
  rw [coeff_partialDeriv]
  have hsum_coeff : WordSeries.coeff w
      (∑ m : ι, partialDeriv j (g m) * WordSeries.subst (partialDeriv m f) g) =
      ∑ m : ι, WordSeries.coeff w
        (partialDeriv j (g m) * WordSeries.subst (partialDeriv m f) g) := by
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [sum_insert ha, ih]
  rw [hsum_coeff]
  let N := w.toList.length + 1
  have hlen1 : (FreeMonoid.of j * w).toList.length ≤ N := by simp [N]
  rw [WordSeries.coeff_subst_eq_sum_of_le f hg hlen1]
  have hw_eq : WordSeries.wordsOfLengthLe (ι := ι) N =
      insert (1 : FreeMonoid ι)
        ((univ : Finset ι).biUnion fun m =>
          (WordSeries.wordsOfLengthLe (ι := ι) w.toList.length).image
            fun v => FreeMonoid.of m * v) := by
    ext u
    simp only [WordSeries.mem_wordsOfLengthLe, mem_insert, mem_biUnion, mem_univ, true_and,
      mem_image]
    constructor
    · intro hu
      cases hl : u.toList with
      | nil => exact Or.inl (FreeMonoid.ext hl)
      | cons m xs =>
        refine Or.inr ⟨m, FreeMonoid.ofList xs, ?_, FreeMonoid.ext (by simp [hl])⟩
        simp only [hl, List.length_cons, N] at hu
        simpa using Nat.le_of_succ_le_succ hu
    · rintro (rfl | ⟨m, v, hv, rfl⟩)
      · simp
      · simp [N]; omega
  rw [hw_eq, sum_insert]
  · simp only [map_one, WordSeries.coeff_one]
    have hne1 : FreeMonoid.of j * w ≠ 1 := by
      intro h
      have hl := congrArg (fun x : FreeMonoid κ => x.toList.length) h
      simp at hl
    simp only [hne1, ↓reduceIte, mul_zero, zero_add]
    rw [sum_biUnion]
    · refine sum_congr rfl fun m _ => ?_
      rw [sum_image]
      · simp_rw [← coeff_partialDeriv, coeff_partialDeriv_lift_single j hg m]
        have hmul_sum : WordSeries.coeff w
            (partialDeriv j (g m) * WordSeries.subst (partialDeriv m f) g) =
            ∑ v ∈ WordSeries.wordsOfLengthLe (ι := ι) w.toList.length,
              WordSeries.coeff v (partialDeriv m f) *
                WordSeries.coeff w (partialDeriv j (g m) * FreeMonoid.lift g v) := by
          have hrhs : (∑ v ∈ WordSeries.wordsOfLengthLe (ι := ι) w.toList.length,
              WordSeries.coeff v (partialDeriv m f) *
                WordSeries.coeff w (partialDeriv j (g m) * FreeMonoid.lift g v)) =
              ∑ x ∈ range (w.toList.length + 1),
                WordSeries.coeff (FreeMonoid.ofList (w.toList.take x)) (partialDeriv j (g m)) *
                  ∑ v ∈ WordSeries.wordsOfLengthLe (ι := ι) w.toList.length,
                    WordSeries.coeff v (partialDeriv m f) *
                      WordSeries.coeff (FreeMonoid.ofList (w.toList.drop x))
                        (FreeMonoid.lift g v) := by
            simp_rw [WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
            ring
          rw [hrhs, WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
          refine sum_congr rfl fun x hx => ?_
          rw [mem_range] at hx
          congr 1
          rw [WordSeries.coeff_subst_eq_sum_of_le (partialDeriv m f) hg
            (show (FreeMonoid.ofList (w.toList.drop x)).toList.length ≤ w.toList.length by
              simp [List.length_drop])]
        rw [← hmul_sum]
      · intro v₁ _ v₂ _ hv
        exact mul_left_cancel hv
    · intro m₁ _ m₂ _ hm
      refine disjoint_left.mpr fun z hz₁ hz₂ => ?_
      rw [mem_image] at hz₁ hz₂
      obtain ⟨v₁, _, rfl⟩ := hz₁
      obtain ⟨v₂, _, heq⟩ := hz₂
      have hl := congrArg FreeMonoid.toList heq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hl
      exact hm (List.cons.inj hl).1.symm
  · simp only [mem_biUnion, mem_univ, true_and, mem_image]
    rintro ⟨m, v, _, hv⟩
    have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) hv
    simp at hl

end LeibnizAndChain

/-! ### Algebraic calculus rules (`chain1`, `chain2`, `chain3`) and Speicher corollary -/

section AlgebraicCalculus

variable {ι K : Type*} [CommRing K]

/-- Rule `\eqref{chain2}`: for `f, g ∈ R_X`,
`∂/∂x_i (f ≺ g) = (∂/∂x_i f) • g`. -/
theorem partialDeriv_leftPrec [Fintype ι] (i : ι) (f g : WordSeries ι K) :
    partialDeriv i (leftPrec f g) = shiftedComp (partialDeriv i f) g := by
  classical
  rw [leftPrec_def, WordSeries.substRight_def, partialDeriv_subst i f (fun _ => by simp),
    shiftedComp_def, WordSeries.substRight_def]
  have hterm : ∀ m : ι,
      partialDeriv i (WordSeries.X m * g) *
        WordSeries.subst (partialDeriv m f) (fun r => WordSeries.X r * g) =
      if i = m then
        g * WordSeries.subst (partialDeriv i f) (fun r => WordSeries.X r * g)
      else 0 := by
    intro m
    have hX := partialDeriv_intField g m i
    rw [intField_apply] at hX
    rw [hX]
    split_ifs with him
    · subst him; simp
    · simp
  simp_rw [hterm]
  rw [sum_eq_single i]
  · simp
  · intro m _ him; simp [him.symm]
  · simp

/-- Rule `\eqref{chain1}`: for `f ∈ R_X` and `g ∈ G^1`,
`∂/∂x_i (f • g) = (∂/∂x_i g) * (f ≺ g) + (∂/∂x_i f) • g`.
(Generalizes the paper's Lemma `\label{chain1}` by not needing `f ∈ G^0`, only `g ∈ G^1`.) -/
theorem partialDeriv_shiftedComp [Fintype ι] (i : ι) {f g : WordSeries ι K}
    (hg1 : WordSeries.constantCoeff g = 1) :
    partialDeriv i (shiftedComp f g) =
      partialDeriv i g * leftPrec f g + shiftedComp (partialDeriv i f) g := by
  rw [shiftedComp_def, partialDeriv_mul, ← leftPrec_def, partialDeriv_leftPrec, hg1,
    map_one, one_mul]

/-- Rule `\eqref{chain3}`: for `f ∈ R_X` and `g ∈ G^1`,
`∂/∂x_i (f ≻ g) = (∂/∂x_i g) * (f ≺ g)`. -/
theorem partialDeriv_rightSucc [Fintype ι] (i : ι) (f g : WordSeries ι K)
    (hg1 : WordSeries.constantCoeff g = 1) :
    partialDeriv i (rightSucc f g) = partialDeriv i g * leftPrec f g := by
  rw [rightSucc_def, partialDeriv_mul, partialDeriv_sub, partialDeriv_one, sub_zero,
    ← leftPrec_def]
  have hc0 : WordSeries.constantCoeff (g - 1) = 0 := by
    rw [sub_eq_add_neg, map_add, map_neg, hg1, map_one, add_neg_cancel]
  rw [hc0, map_zero, zero_mul, add_zero]

/-- Corollary `\label{cordergenf}`: from `M = 1 + K ≺ M`,
`∂/∂x_i M = (∂/∂x_i K) • M`. -/
theorem partialDeriv_jointMomentSeries {A : Type*} [Fintype ι] [Monoid A] (i : ι)
    (φ : A → K) (hφ : φ 1 = 1) (a : ι → A) :
    partialDeriv i (jointMomentSeries φ a) =
      shiftedComp (partialDeriv i (jointRSeries φ a)) (jointMomentSeries φ a) := by
  conv_lhs => rw [jointMomentSeries_eq_one_add_leftPrec φ hφ a]
  rw [partialDeriv_add, partialDeriv_one, zero_add, partialDeriv_leftPrec]

end AlgebraicCalculus

end Papers.arxiv_2305_08871
