module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Toan Nguyen, "A short proof of
   Lagrange-Good formula using Dirac delta function", arXiv:2311.05654v1,
   https://arxiv.org/abs/2311.05654v1. Original paper copyright (c) 2023 Minh-Toan Nguyen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Fourier.Decay

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Class `C` Functions, Dirac Delta Pullback, and Fourier Representation

This module formalizes Section 2 (and the class `\mathcal{C}` setup from Section 1) of
Minh-Toan Nguyen's *A short proof of Lagrange-Good formula using Dirac delta function*
(`arXiv:2311.05654v1`):

- Class `\mathcal{C}` (`ClassCFun n`): smooth compactly supported functions on `ℝⁿ` that are
  real-analytic in a neighborhood of `0`, together with smooth cutoff realizations of real
  multivariate polynomials and iterated coordinate-derivative extraction of coefficients at `0`.
- Equation (3): evaluation of `Distribution.delta (0 : CoordinateSpace n)` on test functions.
- Equation (4) (`\label{ok}`): approximate-identity pullback
  `lim_{ε → 0⁺} ∫ φ(u) ε⁻ⁿ η(ε⁻¹ F(u)) du = ∑_{z ∈ Z} φ(z) / |det J_F(z)|` for a `C¹` map
  with finite regular zero set on `tsupport φ`, plus the exact Fourier-inversion pullback identity
  for global `C^∞` diffeomorphisms.
- Equations (5)–(6) (`\label{drep}`): Fourier inversion representation for smooth compactly
  supported complex-valued test functions on `ℝⁿ`.
- Equation (7) (`\label{pk}`): Fourier representation of polynomial differential operators
  `g(∂) h(0)` via `TauCeti.fourier_fderiv_apply` and `TauCeti.coordinateDeriv`.

## Main declarations

- `Papers.arxiv_2311_05654.ClassCFun`: functions on `CoordinateSpace n` in class `\mathcal{C}`.
- `Papers.arxiv_2311_05654.ClassCFun.cutoffOfMvPolynomial`: smooth compactly supported
  realization of any `P : MvPolynomial (Fin n) ℝ` agreeing with `P` near `0`.
- `Papers.arxiv_2311_05654.wordOfFinsupp`: canonical coordinate word for `k : Fin n →₀ ℕ`.
- `Papers.arxiv_2311_05654.coordinateDeriv_cutoffOfMvPolynomial_zero`: extracting
  `(∏ j, (k j)!) * coeff k P` via `coordinateDeriv (wordOfFinsupp k)` at `0`.
- `Papers.arxiv_2311_05654.delta_zero_apply`: Dirac delta evaluation at `0`.
- `Papers.arxiv_2311_05654.tendsto_integral_mul_deltaApprox_comp`: approximate-identity pullback.
- `Papers.arxiv_2311_05654.integral_fourier_diffeomorph_eq`: exact Fourier-inversion Dirac
  pullback for a global `C^∞` diffeomorphism.
- `Papers.arxiv_2311_05654.fourier_inversion_testFunction`: Fourier inversion for test
  functions.
- `Papers.arxiv_2311_05654.coordinateDeriv_fourier_eq` and
  `Papers.arxiv_2311_05654.polyDiffOp_zero_fourier_eq`: Fourier representation of polynomial
  differential operators at `0`.

## Source correspondence

- `lagrange-good.tex` (`arXiv:2311.05654v1`):
  - Section 1, Class `\mathcal{C}`: `ClassCFun`, `ClassCFun.cutoffOfMvPolynomial`.
  - Section 2, Equation (3): `delta_zero_apply`.
  - Section 2, Equation (4) (`\label{ok}`): `tendsto_integral_mul_deltaApprox_comp`,
    `tendsto_integral_mul_deltaApprox_comp_diffeomorph`, `integral_fourier_diffeomorph_eq`.
  - Section 2, Equations (5)–(6) (`\label{drep}`): `fourier_inversion_testFunction`.
  - Section 2, Equation (7) (`\label{pk}`): `coordinateDeriv_fourier_eq`, `polyDiffOp`,
    `polyDiffOp_zero_fourier_eq`.
-/

public section

namespace Papers.arxiv_2311_05654

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions FourierTransform Real RealInnerProductSpace SchwartzMap Topology

/-! ### Class `\mathcal{C}` and polynomial coefficient extraction -/

section ClassC

/-- Class `\mathcal{C}` on `ℝⁿ`: smooth (`C^∞`) compactly supported real-valued functions that are
real-analytic in a neighborhood of `0`. -/
structure ClassCFun (n : ℕ) where
  /-- The underlying smooth compactly supported test function on `ℝⁿ`. -/
  toTestFun : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)
  /-- Real-analyticity at the origin `0 : CoordinateSpace n`. -/
  analyticAt_zero : AnalyticAt ℝ toTestFun 0

namespace ClassCFun

/-- Function coercion viewing `f : ClassCFun n` as a function `CoordinateSpace n → ℝ`. -/
noncomputable instance instFunLike (n : ℕ) : FunLike (ClassCFun n) (CoordinateSpace n) ℝ where
  coe f := f.toTestFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {n : ℕ} {f g : ClassCFun n} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_toTestFun {n : ℕ} (f : ClassCFun n) : (f.toTestFun : CoordinateSpace n → ℝ) = f :=
  rfl

/-- Every function in `ClassCFun n` is smooth (`ContDiff ℝ ∞`). -/
protected theorem contDiff {n : ℕ} (f : ClassCFun n) : ContDiff ℝ ∞ f :=
  f.toTestFun.contDiff

/-- Every function in `ClassCFun n` has compact support. -/
protected theorem hasCompactSupport {n : ℕ} (f : ClassCFun n) : HasCompactSupport f :=
  f.toTestFun.hasCompactSupport

/-- Evaluating a real multivariate polynomial `P` on `CoordinateSpace n` is smooth. -/
theorem contDiff_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun x : CoordinateSpace n ↦ MvPolynomial.eval (fun j ↦ x j) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q hp hq =>
    simpa [map_add] using hp.add hq
  | mul_X p j hp =>
    have hj : ContDiff ℝ ∞ (fun x : CoordinateSpace n ↦ x j) :=
      (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).contDiff
    simpa [map_mul] using hp.mul hj

/-- Evaluating a real multivariate polynomial `P` on `CoordinateSpace n` is real-analytic at every
point. -/
theorem analyticAt_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (x : CoordinateSpace n) :
    AnalyticAt ℝ (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun j ↦ y j) P) x := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using analyticAt_const
  | add p q hp hq =>
    have hadd := hp.add hq
    have hfn : (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun j ↦ y j) (p + q)) =
        (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun j ↦ y j) p) +
          (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun j ↦ y j) q) := by
      ext y; exact map_add _ _ _
    rw [hfn]
    exact hadd
  | mul_X p j hp =>
    have hj : AnalyticAt ℝ (fun y : CoordinateSpace n ↦ y j) x :=
      (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).analyticAt x
    have hmul := hp.mul hj
    have hfn : (fun y : CoordinateSpace n ↦
          MvPolynomial.eval (fun l ↦ y l) (p * MvPolynomial.X j)) =
        (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun l ↦ y l) p) *
          (fun y : CoordinateSpace n ↦ y j) := by
      ext y; simp
    rw [hfn]
    exact hmul

private noncomputable def zeroCutoff (n : ℕ) : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) :=
  (TestFunction.exists_eventually_eq_one (E := CoordinateSpace n) (n := ⊤)
    (Ω := ⊤) (isCompact_singleton (x := (0 : CoordinateSpace n)))
    (Set.singleton_subset_iff.mpr trivial)).choose

private theorem zeroCutoff_eventuallyEq (n : ℕ) :
    ∀ᶠ x in 𝓝 (0 : CoordinateSpace n), (zeroCutoff n : CoordinateSpace n → ℝ) x = 1 := by
  have h := (TestFunction.exists_eventually_eq_one (E := CoordinateSpace n) (n := ⊤)
    (Ω := ⊤) (isCompact_singleton (x := (0 : CoordinateSpace n)))
    (Set.singleton_subset_iff.mpr trivial)).choose_spec.1
  simpa [zeroCutoff, nhdsSet_singleton] using h

/-- Realize any `P : MvPolynomial (Fin n) ℝ` as a function in `ClassCFun n` agreeing with `P` on
a neighborhood of `0`, by multiplying against a smooth cutoff equal to `1` near `0`. -/
noncomputable def cutoffOfMvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : ClassCFun n :=
  { toTestFun :=
      ⟨fun x ↦ MvPolynomial.eval (fun j ↦ x j) P * zeroCutoff n x,
        (contDiff_mvPolynomial_eval P).mul (zeroCutoff n).contDiff,
        (zeroCutoff n).hasCompactSupport.mul_left,
        Set.subset_univ _⟩
    analyticAt_zero := by
      refine (analyticAt_mvPolynomial_eval P 0).congr ?_
      filter_upwards [zeroCutoff_eventuallyEq n] with x hx
      change MvPolynomial.eval (fun j ↦ x j) P =
        MvPolynomial.eval (fun j ↦ x j) P * zeroCutoff n x
      rw [hx, mul_one] }

/-- `cutoffOfMvPolynomial P` agrees with `MvPolynomial.eval · P` on a neighborhood of `0`. -/
theorem cutoffOfMvPolynomial_eventuallyEq {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    (cutoffOfMvPolynomial P : CoordinateSpace n → ℝ) =ᶠ[𝓝 (0 : CoordinateSpace n)]
      fun x ↦ MvPolynomial.eval (fun j ↦ x j) P := by
  filter_upwards [zeroCutoff_eventuallyEq n] with x hx
  change MvPolynomial.eval (fun j ↦ x j) P * zeroCutoff n x =
    MvPolynomial.eval (fun j ↦ x j) P
  rw [hx, mul_one]

end ClassCFun

/-- Canonical coordinate word `[j, …, j]` listing each coordinate `j : Fin n` `k j` times. -/
@[expose]
def wordOfFinsupp {n : ℕ} (k : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun j ↦ List.replicate (k j) j

/-- Definitional formula for `wordOfFinsupp`. -/
theorem wordOfFinsupp_def {n : ℕ} (k : Fin n →₀ ℕ) :
    wordOfFinsupp k = (List.finRange n).flatMap fun j ↦ List.replicate (k j) j :=
  rfl

private theorem sum_map_nodup_eq_ite {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (j : α) (f : α → ℕ) :
    (l.map fun a ↦ if j = a then f a else 0).sum = if j ∈ l then f j else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2]
    by_cases hja : j = a
    · subst hja
      simp [hl.1]
    · simp [hja]

@[simp]
theorem count_wordOfFinsupp {n : ℕ} (k : Fin n →₀ ℕ) (j : Fin n) :
    (wordOfFinsupp k).count j = k j := by
  rw [wordOfFinsupp, List.count_flatMap]
  have hmap : ((List.finRange n).map fun a ↦ List.count j (List.replicate (k a) a)) =
      (List.finRange n).map fun a ↦ if j = a then k a else 0 := by
    refine List.map_congr_left fun a _ ↦ ?_
    rw [List.count_replicate]
    by_cases hja : j = a
    · subst hja; simp
    · have ha : a ≠ j := fun h ↦ hja h.symm
      simp [hja, ha]
  change ((List.finRange n).map fun a ↦ List.count j (List.replicate (k a) a)).sum = k j
  rw [hmap, sum_map_nodup_eq_ite (List.nodup_finRange n) j k]
  simp [List.mem_finRange j]

@[simp]
theorem length_wordOfFinsupp {n : ℕ} (k : Fin n →₀ ℕ) :
    (wordOfFinsupp k).length = k.degree := by
  rw [wordOfFinsupp, List.length_flatMap]
  simp only [List.length_replicate]
  have hsum : ∀ l : List (Fin n), l.Nodup → (l.map k).sum = ∑ j ∈ l.toFinset, k j := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hl.1),
        ih hl.2]
  rw [hsum _ (List.nodup_finRange n), Finsupp.degree_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

/-- Multi-index `Fin n →₀ ℕ` recording coordinate multiplicities in a list `α : List (Fin n)`. -/
@[expose]
noncomputable def multiIndexOfList {n : ℕ} (α : List (Fin n)) : Fin n →₀ ℕ :=
  α.foldr (fun j d ↦ d + Finsupp.single j 1) 0

/-- Definitional formula for `multiIndexOfList`. -/
theorem multiIndexOfList_def {n : ℕ} (α : List (Fin n)) :
    multiIndexOfList α = α.foldr (fun j d ↦ d + Finsupp.single j 1) 0 :=
  rfl

@[simp]
theorem multiIndexOfList_nil {n : ℕ} : multiIndexOfList ([] : List (Fin n)) = 0 := rfl

@[simp]
theorem multiIndexOfList_cons {n : ℕ} (j : Fin n) (α : List (Fin n)) :
    multiIndexOfList (j :: α) = multiIndexOfList α + Finsupp.single j 1 := rfl

@[simp]
theorem multiIndexOfList_apply {n : ℕ} (α : List (Fin n)) (j : Fin n) :
    multiIndexOfList α j = α.count j := by
  induction α with
  | nil => simp
  | cons a t ih =>
    rw [multiIndexOfList_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]
    by_cases h : a = j
    · subst h; simp
    · simp [h]

@[simp]
theorem multiIndexOfList_wordOfFinsupp {n : ℕ} (k : Fin n →₀ ℕ) :
    multiIndexOfList (wordOfFinsupp k) = k := by
  ext j
  simp

private theorem hasFDerivAt_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (x : CoordinateSpace n) :
    HasFDerivAt (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun l ↦ y l) P)
      (∑ j : Fin n,
        MvPolynomial.eval (fun l ↦ x l) (MvPolynomial.pderiv j P) •
          (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ)) x := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simpa using hasFDerivAt_const r x
  | add p q hp hq =>
    have hadd := hp.add hq
    have hfn : (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun l ↦ y l) (p + q)) =
        (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun l ↦ y l) p) +
          (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun l ↦ y l) q) := by
      ext y; exact map_add _ _ _
    have hlin : (∑ j : Fin n,
          MvPolynomial.eval (fun l ↦ x l) (MvPolynomial.pderiv j (p + q)) •
            (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ)) =
        (∑ j : Fin n,
          MvPolynomial.eval (fun l ↦ x l) (MvPolynomial.pderiv j p) •
            (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ)) +
        (∑ j : Fin n,
          MvPolynomial.eval (fun l ↦ x l) (MvPolynomial.pderiv j q) •
            (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, map_add, add_smul]
    rw [hfn, hlin]
    exact hadd
  | mul_X p l hp =>
    have hl : HasFDerivAt (fun y : CoordinateSpace n ↦ y l)
        (EuclideanSpace.proj l : CoordinateSpace n →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj l : CoordinateSpace n →L[ℝ] ℝ).hasFDerivAt
    have hmul := hp.mul hl
    have hfn : (fun y : CoordinateSpace n ↦
          MvPolynomial.eval (fun m ↦ y m) (p * MvPolynomial.X l)) =
        (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun m ↦ y m) p) *
          (fun y : CoordinateSpace n ↦ y l) := by
      ext y; simp
    have hlin : (∑ j : Fin n,
          MvPolynomial.eval (fun m ↦ x m) (MvPolynomial.pderiv j (p * MvPolynomial.X l)) •
            (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ)) =
        MvPolynomial.eval (fun m ↦ x m) p • (EuclideanSpace.proj l : CoordinateSpace n →L[ℝ] ℝ) +
          x l • ∑ j : Fin n, MvPolynomial.eval (fun m ↦ x m) (MvPolynomial.pderiv j p) •
            (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ) := by
      ext v
      simp only [add_apply, FunLike.coe_smul, FunLike.coe_sum,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.eval_X]
      change (∑ j : Fin n,
          (MvPolynomial.eval (fun m ↦ x m) (MvPolynomial.pderiv j p) * x l +
            MvPolynomial.eval (fun m ↦ x m) p *
              MvPolynomial.eval (fun m ↦ x m) (if l = j then (1 : MvPolynomial (Fin n) ℝ) else 0)) *
            v j) =
        MvPolynomial.eval (fun m ↦ x m) p * v l +
          x l * ∑ j : Fin n, MvPolynomial.eval (fun m ↦ x m) (MvPolynomial.pderiv j p) * v j
      have hite : ∀ j : Fin n,
          MvPolynomial.eval (fun m ↦ x m) (if l = j then (1 : MvPolynomial (Fin n) ℝ) else 0) =
            if l = j then (1 : ℝ) else 0 := fun j ↦ by
        split_ifs <;> simp
      simp_rw [hite]
      have h1 : ∀ j : Fin n,
          (MvPolynomial.eval (fun m ↦ x m) (MvPolynomial.pderiv j p) * x l +
            MvPolynomial.eval (fun m ↦ x m) p * (if l = j then (1 : ℝ) else 0)) * v j =
            x l * (MvPolynomial.eval (fun m ↦ x m) (MvPolynomial.pderiv j p) * v j) +
              (if l = j then MvPolynomial.eval (fun m ↦ x m) p * v j else 0) := by
        intro j
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      ring
    rw [hfn, hlin]
    exact hmul

/-- Iterated coordinate derivatives of a polynomial `P` match `List.foldr MvPolynomial.pderiv P`. -/
theorem coordinateDeriv_mvPolynomial_eval {n : ℕ} (α : List (Fin n))
    (P : MvPolynomial (Fin n) ℝ) (x : CoordinateSpace n) :
    coordinateDeriv α (fun y : CoordinateSpace n ↦ MvPolynomial.eval (fun l ↦ y l) P) x =
      MvPolynomial.eval (fun l ↦ x l) (α.foldr (fun j Q ↦ MvPolynomial.pderiv j Q) P) := by
  induction α generalizing x with
  | nil => simp
  | cons j js ih =>
    rw [coordinateDeriv_cons, funext ih, List.foldr_cons]
    rw [(hasFDerivAt_mvPolynomial_eval (js.foldr (fun j Q ↦ MvPolynomial.pderiv j Q) P) x).fderiv]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [hl]
    · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem foldr_pderiv_monomial {n : ℕ} (α : List (Fin n)) (d : Fin n →₀ ℕ) (c : ℝ) :
    α.foldr (fun j Q ↦ MvPolynomial.pderiv j Q) (MvPolynomial.monomial d c) =
      (∏ l : Fin n, ((Nat.descFactorial (d l) (α.count l) : ℕ) : ℝ)) •
        MvPolynomial.monomial (d - multiIndexOfList α) c := by
  induction α with
  | nil => simp
  | cons j js ih =>
    rw [List.foldr_cons, ih, Derivation.map_smul, MvPolynomial.pderiv_monomial]
    set m := multiIndexOfList js
    by_cases hjd : d j ≤ js.count j
    · have hm0 : (d - m) j = 0 := by simp [m]; omega
      have hdesc : Nat.descFactorial (d j) ((j :: js).count j) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [List.count_cons_self]; omega)
      have hprod0 :
          (∏ l : Fin n, ((Nat.descFactorial (d l) ((j :: js).count l) : ℕ) : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hdesc, Nat.cast_zero])
      rw [hm0, hprod0, zero_smul, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero, smul_zero]
    · have hj_lt : js.count j < d j := lt_of_not_ge hjd
      have hm_pos : (d - m) j = d j - js.count j := by simp [m]
      have hsub : d - m - Finsupp.single j 1 = d - multiIndexOfList (j :: js) := by
        rw [multiIndexOfList_cons]
        ext l
        dsimp only [m]
        simp only [Finsupp.tsub_apply, Finsupp.add_apply]
        omega
      rw [hm_pos, hsub, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial]
      congr 1
      rw [smul_eq_mul]
      have hprod_split :
          (∏ l : Fin n, ((Nat.descFactorial (d l) ((j :: js).count l) : ℕ) : ℝ)) =
            ((Nat.descFactorial (d j) (js.count j + 1) : ℕ) : ℝ) *
              ∏ l ∈ Finset.univ.erase j, ((Nat.descFactorial (d l) (js.count l) : ℕ) : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), List.count_cons_self]
        congr 1
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        simp [List.count_cons_of_ne hlj.symm]
      have hprod_js :
          (∏ l : Fin n, ((Nat.descFactorial (d l) (js.count l) : ℕ) : ℝ)) =
            ((Nat.descFactorial (d j) (js.count j) : ℕ) : ℝ) *
              ∏ l ∈ Finset.univ.erase j, ((Nat.descFactorial (d l) (js.count l) : ℕ) : ℝ) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hprod_split, hprod_js, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hj_lt.le]
      ring

/-- Evaluating `coordinateDeriv (wordOfFinsupp k)` of `cutoffOfMvPolynomial P` at `0` recovers
`(∏ j, (k j)!) * P.coeff k`. -/
theorem coordinateDeriv_cutoffOfMvPolynomial_zero {n : ℕ} (k : Fin n →₀ ℕ)
    (P : MvPolynomial (Fin n) ℝ) :
    coordinateDeriv (wordOfFinsupp k) (ClassCFun.cutoffOfMvPolynomial P) 0 =
      (∏ j : Fin n, ((k j).factorial : ℝ)) * P.coeff k := by
  have heq := (ClassCFun.cutoffOfMvPolynomial_eventuallyEq P).coordinateDeriv (wordOfFinsupp k)
  rw [heq.eq_of_nhds, coordinateDeriv_mvPolynomial_eval]
  have h0_fn : (fun l : Fin n ↦ (0 : CoordinateSpace n) l) = fun _ ↦ (0 : ℝ) := by
    ext l
    simp
  have h0 : MvPolynomial.eval (fun l ↦ (0 : CoordinateSpace n) l)
      ((wordOfFinsupp k).foldr (fun j Q ↦ MvPolynomial.pderiv j Q) P) =
      MvPolynomial.constantCoeff
        ((wordOfFinsupp k).foldr (fun j Q ↦ MvPolynomial.pderiv j Q) P) := by
    rw [h0_fn]
    exact DFunLike.congr_fun MvPolynomial.eval_zero' _
  rw [h0]
  have hfold : (wordOfFinsupp k).foldr (fun j Q ↦ MvPolynomial.pderiv j Q) P =
      ∑ d ∈ P.support, (wordOfFinsupp k).foldr (fun j Q ↦ MvPolynomial.pderiv j Q)
        (MvPolynomial.monomial d (P.coeff d)) := by
    have hsum_fold : ∀ (s : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ),
        (wordOfFinsupp k).foldr (fun j Q ↦ MvPolynomial.pderiv j Q) (∑ d ∈ s, f d) =
          ∑ d ∈ s, (wordOfFinsupp k).foldr (fun j Q ↦ MvPolynomial.pderiv j Q) (f d) := by
      intro s f
      induction wordOfFinsupp k with
      | nil => rfl
      | cons j js ih => simp [ih, map_sum]
    conv_lhs => rw [P.as_sum]
    exact hsum_fold P.support _
  rw [hfold, map_sum]
  have hterm_zero : ∀ d : Fin n →₀ ℕ, d ≠ k →
      MvPolynomial.constantCoeff
        ((wordOfFinsupp k).foldr (fun j Q ↦ MvPolynomial.pderiv j Q)
          (MvPolynomial.monomial d (P.coeff d))) = 0 := by
    intro d hdk
    rw [foldr_pderiv_monomial, MvPolynomial.constantCoeff_smul, multiIndexOfList_wordOfFinsupp]
    by_cases hle : k ≤ d
    · have hne : d - k ≠ 0 := fun h ↦ hdk (le_antisymm (tsub_eq_zero_iff_le.mp h) hle)
      rw [MvPolynomial.constantCoeff_monomial, ite_eq_right (fun h ↦ absurd h hne), smul_zero]
    · obtain ⟨j, hj⟩ : ∃ j, d j < k j := by
        by_contra h
        push Not at h
        exact hle fun j ↦ h j
      have hdesc : Nat.descFactorial (d j) ((wordOfFinsupp k).count j) = 0 := by
        rw [count_wordOfFinsupp]
        exact Nat.descFactorial_eq_zero_iff_lt.mpr hj
      have hprod0 :
          (∏ l : Fin n, ((Nat.descFactorial (d l) ((wordOfFinsupp k).count l) : ℕ) : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hdesc, Nat.cast_zero])
      rw [hprod0, zero_smul]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · rw [foldr_pderiv_monomial, MvPolynomial.constantCoeff_smul, multiIndexOfList_wordOfFinsupp,
        tsub_self, ← MvPolynomial.C_apply, MvPolynomial.constantCoeff_C, smul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [count_wordOfFinsupp, Nat.descFactorial_self]
    · exact fun d _ hdk ↦ hterm_zero d hdk
    · intro hk'; exact absurd hk hk'
  · rw [MvPolynomial.notMem_support_iff.mp hk, mul_zero]
    exact Finset.sum_eq_zero fun d hd ↦ hterm_zero d (fun h ↦ hk (h ▸ hd))

end ClassC

/-! ### Dirac delta evaluation and pullback (Section 2, Equations (2) and (3)) -/

section DiracDelta

/-- Pairing the Dirac distribution `Distribution.delta 0` with a test function `φ` yields
`φ 0`. -/
theorem delta_zero_apply {n : ℕ} (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    Distribution.delta (0 : CoordinateSpace n) φ = φ 0 :=
  Distribution.delta_apply 0 φ

/-- Scaling change of variables for Lebesgue volume on `CoordinateSpace n`. -/
theorem integral_comp_smul_volume {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ} (hc : c ≠ 0) (g : CoordinateSpace n → G) :
    ∫ ξ : CoordinateSpace n, g (c • ξ) = |(c⁻¹ : ℝ) ^ n| • ∫ w : CoordinateSpace n, g w := by
  let L : CoordinateSpace n ≃L[ℝ] CoordinateSpace n :=
    { toLinearEquiv :=
        { toFun := fun ξ ↦ c • ξ
          invFun := fun w ↦ c⁻¹ • w
          map_add' := fun x y ↦ smul_add c x y
          map_smul' := fun r x ↦ smul_comm c r x
          left_inv := fun x ↦ by simp [smul_smul, hc]
          right_inv := fun y ↦ by simp [smul_smul, hc] }
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }
  have hdet : LinearMap.det (L : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) = c ^ n := by
    have hL : (L : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) = c • LinearMap.id := by
      ext x i; simp [L]
    rw [hL, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hmap : Measure.map (L : CoordinateSpace n → CoordinateSpace n) volume =
      ENNReal.ofReal |(c⁻¹ : ℝ) ^ n| • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (CoordinateSpace n))
      (f := (L : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)) (by rw [hdet]; exact pow_ne_zero n hc)
    rw [hdet, ← inv_pow] at h
    exact h
  have hint : ∫ ξ : CoordinateSpace n, g (L ξ) =
      ∫ w : CoordinateSpace n, g w ∂(Measure.map (L : CoordinateSpace n → CoordinateSpace n)
        volume) :=
    (integral_map_equiv L.toHomeomorph.toMeasurableEquiv g).symm
  have hres : ∫ ξ : CoordinateSpace n, g (L ξ) =
      |(c⁻¹ : ℝ) ^ n| • ∫ w : CoordinateSpace n, g w := by
    rw [hint, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
  exact hres

private theorem det_ne_zero_of_isInvertible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} (hA : A.IsInvertible) :
    LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := by
  obtain ⟨L, rfl⟩ := hA
  have hmul : LinearMap.det ((L : E →L[ℝ] E) : E →ₗ[ℝ] E) *
      LinearMap.det ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : ((L : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
        ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := by
      ext v
      simp
    rw [hcomp, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one hmul

private theorem deltaApprox_piece_tendsto {n : ℕ}
    {F : CoordinateSpace n → CoordinateSpace n} (hF_cont_fderiv : Continuous (fderiv ℝ F))
    (hF_strict : ∀ u : CoordinateSpace n, HasStrictFDerivAt F (fderiv ℝ F u) u)
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) {η : CoordinateSpace n → ℝ}
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hη_int : ∫ y : CoordinateSpace n, η y = 1) {R : ℝ} (hR_pos : 0 < R)
    (hη_ball : tsupport η ⊆ ball (0 : CoordinateSpace n) R)
    {z : CoordinateSpace n} (hz0 : F z = 0) {rz : ℝ} (hrz : 0 < rz)
    (ez : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n))
    (hez_coe : ∀ u, ez u = F u) (hez_src : ball z rz ⊆ ez.source)
    (hez_inv : ∀ u ∈ ball z rz, (fderiv ℝ F u).IsInvertible) :
    Tendsto
      (fun ε : ℝ ↦ ∫ u in ball z rz, φ u * ((ε⁻¹ ^ n) * η (ε⁻¹ • F u)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (φ z / |(LinearMap.det (fderiv ℝ F z : CoordinateSpace n →ₗ[ℝ]
        CoordinateSpace n))|)) := by
  let g_fn : CoordinateSpace n → ℝ := fun u ↦
    φ u / |(LinearMap.det (fderiv ℝ F u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))|
  have hg_cont : ContinuousOn g_fn (ball z rz) := by
    refine (φ.continuous.continuousOn).div ?_ fun u hu ↦ ?_
    · exact (ContinuousLinearMap.continuous_det.comp hF_cont_fderiv).abs.continuousOn
    · exact abs_ne_zero.mpr (det_ne_zero_of_isInvertible (hez_inv u hu))
  obtain ⟨r', hr'_pos, hr'_lt⟩ : ∃ r' > 0, r' < rz :=
    ⟨rz / 2, half_pos hrz, half_lt_self hrz⟩
  have himg_open' : IsOpen (F '' ball z r') := by
    have heq : F '' ball z r' = ⇑ez '' ball z r' := by
      ext w
      simp [hez_coe]
    rw [heq]
    exact ez.isOpen_image_of_subset_source isOpen_ball ((ball_subset_ball hr'_lt.le).trans hez_src)
  obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := Metric.isOpen_iff.mp himg_open' 0
    ⟨z, Metric.mem_ball_self hr'_pos, hz0⟩
  have hM_bound : ∃ M : ℝ, ∀ u ∈ closedBall z r', |g_fn u| ≤ M := by
    have hcont_on : ContinuousOn (fun u ↦ |g_fn u|) (closedBall z r') := by
      refine ((φ.continuous.continuousOn).div ?_ fun u hu ↦ ?_).abs
      · exact (ContinuousLinearMap.continuous_det.comp hF_cont_fderiv).abs.continuousOn
      · exact abs_ne_zero.mpr (det_ne_zero_of_isInvertible
          (hez_inv u (closedBall_subset_ball hr'_lt hu)))
    obtain ⟨u₁, -, hu₁_max⟩ := (isCompact_closedBall z r').exists_isMaxOn
      ⟨z, mem_closedBall_self hr'_pos.le⟩ hcont_on
    exact ⟨|g_fn u₁|, fun u hu ↦ hu₁_max hu⟩
  obtain ⟨M, hM⟩ := hM_bound
  have h_ball_sub : ∀ {ε : ℝ}, 0 < ε → ε < ρ' / R →
      ∀ {y : CoordinateSpace n}, y ∈ ball (0 : CoordinateSpace n) R →
      ∃ u ∈ ball z r', ez u = ε • y := by
    intro ε hε1 hε2 y hy
    have hy' : ε • y ∈ ball (0 : CoordinateSpace n) ρ' := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε1.le]
      calc ε * ‖y‖
          < (ρ' / R) * R := mul_lt_mul' hε2.le (mem_ball_zero_iff.mp hy)
              (norm_nonneg _) (div_pos hρ'_pos hR_pos)
        _ = ρ' := div_mul_cancel₀ _ hR_pos.ne'
    obtain ⟨u, hu, huF⟩ := hρ'_sub hy'
    exact ⟨u, hu, by rw [hez_coe]; exact huF⟩
  have hlim_dom : Tendsto
      (fun ε : ℝ ↦ ∫ y : CoordinateSpace n, g_fn (ez.symm (ε • y)) * η y)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : CoordinateSpace n, g_fn z * η y)) := by
    have hdom_fun : Integrable (fun y : CoordinateSpace n ↦ M * ‖η y‖) :=
      (hη_cont.integrable_of_hasCompactSupport hη_supp).norm.const_mul M
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * ‖η y‖)
      ?_ ?_ hdom_fun ?_
    · filter_upwards [Ioo_mem_nhdsGT (div_pos hρ'_pos hR_pos)] with ε hε
      refine Continuous.aestronglyMeasurable ?_
      have h_cont_on : ContinuousOn (fun y ↦ g_fn (ez.symm (ε • y)) * η y) (ball 0 R) := by
        refine ContinuousOn.mul ?_ hη_cont.continuousOn
        refine hg_cont.comp ?_ fun y hy ↦ ?_
        · refine ez.continuousOn_symm.comp (continuous_const_smul ε).continuousOn ?_
          intro y hy
          obtain ⟨u, hu, hue⟩ := h_ball_sub hε.1 hε.2 hy
          rw [← hue]
          exact ez.map_source ((ball_subset_ball hr'_lt.le).trans hez_src hu)
        · obtain ⟨u, hu, hue⟩ := h_ball_sub hε.1 hε.2 hy
          rw [← hue, ez.left_inv ((ball_subset_ball hr'_lt.le).trans hez_src hu)]
          exact ball_subset_ball hr'_lt.le hu
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ ball (0 : CoordinateSpace n) R
      · exact (h_cont_on.continuousWithinAt hy).continuousAt (isOpen_ball.mem_nhds hy)
      · have hy_supp : y ∉ tsupport η := fun h ↦ hy (hη_ball h)
        have hV := notMem_tsupport_iff_eventuallyEq.mp hy_supp
        exact (continuousAt_const (y := (0 : ℝ))).congr
          (hV.mono fun w hw ↦ by simp [hw])
    · filter_upwards [Ioo_mem_nhdsGT (div_pos hρ'_pos hR_pos)] with ε hε
      filter_upwards with y
      by_cases hy : y ∈ ball (0 : CoordinateSpace n) R
      · obtain ⟨u, hu, hue⟩ := h_ball_sub hε.1 hε.2 hy
        have husym : ez.symm (ε • y) = u := by
          rw [← hue, ez.left_inv ((ball_subset_ball hr'_lt.le).trans hez_src hu)]
        rw [Real.norm_eq_abs, abs_mul, husym]
        exact mul_le_mul_of_nonneg_right (hM u (ball_subset_closedBall hu)) (abs_nonneg _)
      · have hy_supp : y ∉ tsupport η := fun h ↦ hy (hη_ball h)
        have h0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy_supp
        simp [h0]
    · filter_upwards with y
      have h0_tgt : (0 : CoordinateSpace n) ∈ ez.target := by
        rw [← hz0, ← hez_coe z]
        exact ez.map_source (hez_src (Metric.mem_ball_self hrz))
      have hsym0 : ez.symm 0 = z := by
        have h0eq : ez z = 0 := by rw [hez_coe]; exact hz0
        rw [← h0eq]
        exact ez.left_inv (hez_src (Metric.mem_ball_self hrz))
      have hcont_symm : ContinuousAt (fun w ↦ g_fn (ez.symm w) * η y) 0 := by
        refine ContinuousAt.mul ?_ continuousAt_const
        have h_g_at : ContinuousAt g_fn (ez.symm 0) := by
          rw [hsym0]
          exact hg_cont.continuousAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hrz))
        exact ContinuousAt.comp h_g_at (ez.continuousAt_symm h0_tgt)
      have hsym_lim : Tendsto (fun ε : ℝ ↦ g_fn (ez.symm (ε • y)) * η y) (𝓝[>] 0)
          (𝓝 (g_fn (ez.symm ((0 : ℝ) • y)) * η y)) := by
        have hsmul : Tendsto (fun ε : ℝ ↦ ε • y) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • y)) :=
          (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [zero_smul] at hsmul ⊢
        exact hcont_symm.tendsto.comp hsmul
      simpa [hsym0] using hsym_lim
  have heq_int : (∫ y : CoordinateSpace n, g_fn z * η y) =
      φ z / |(LinearMap.det (fderiv ℝ F z : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))| := by
    rw [integral_const_mul, hη_int, mul_one]
  rw [heq_int] at hlim_dom
  refine hlim_dom.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hρ'_pos hR_pos)] with ε hε
  have hinj : InjOn F (ball z rz) := fun u hu v hv huv ↦
    ez.injOn (hez_src hu) (hez_src hv) (by rw [hez_coe u, hez_coe v, huv])
  have hf' : ∀ u ∈ ball z rz, HasFDerivWithinAt F (fderiv ℝ F u) (ball z rz) u :=
    fun u _ ↦ (hF_strict u).hasFDerivAt.hasFDerivWithinAt
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (CoordinateSpace n))
    measurableSet_ball hf' hinj
    (fun w ↦ g_fn (ez.symm w) * ((ε⁻¹ ^ n) * η (ε⁻¹ • w)))
  have hLHS_eq : ∫ u in ball z rz, φ u * ((ε⁻¹ ^ n) * η (ε⁻¹ • F u)) =
      ∫ u in ball z rz, |(fderiv ℝ F u).det| •
        (g_fn (ez.symm (F u)) * ((ε⁻¹ ^ n) * η (ε⁻¹ • F u))) := by
    refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
    have hue : ez.symm (F u) = u := by
      rw [← hez_coe u]
      exact ez.left_inv (hez_src hu)
    have hdet_ne :
        |(LinearMap.det (fderiv ℝ F u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))| ≠ 0 :=
      abs_ne_zero.mpr (det_ne_zero_of_isInvertible (hez_inv u hu))
    rw [hue, smul_eq_mul]
    dsimp [g_fn]
    change _ = |(LinearMap.det (fderiv ℝ F u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))| *
      (φ u / |(LinearMap.det (fderiv ℝ F u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))| *
        (ε⁻¹ ^ n * η (ε⁻¹ • F u)))
    field_simp [hdet_ne]
  rw [hLHS_eq, ← hcov]
  have himg_meas : MeasurableSet (F '' ball z rz) :=
    measurable_image_of_fderivWithin measurableSet_ball hf' hinj
  have h_ind_eq : ∀ w : CoordinateSpace n,
      (F '' ball z rz).indicator (fun w ↦ g_fn (ez.symm w) * (ε⁻¹ ^ n * η (ε⁻¹ • w))) w =
        g_fn (ez.symm w) * (ε⁻¹ ^ n * η (ε⁻¹ • w)) := by
    intro w
    by_cases hw : w ∈ F '' ball z rz
    · exact Set.indicator_of_mem hw _
    · rw [Set.indicator_of_notMem hw]
      have hw_out : ε⁻¹ • w ∉ tsupport η := by
        intro hmem
        have hnorm : ‖ε⁻¹ • w‖ < R := mem_ball_zero_iff.mp (hη_ball hmem)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le)] at hnorm
        have hw_ball : w ∈ ball (0 : CoordinateSpace n) ρ' := by
          rw [mem_ball_zero_iff]
          have h1 : ‖w‖ < ε * R := (inv_mul_lt_iff₀ hε.1).mp hnorm
          calc ‖w‖ < ε * R := h1
            _ < (ρ' / R) * R := mul_lt_mul_of_pos_right hε.2 hR_pos
            _ = ρ' := div_mul_cancel₀ _ hR_pos.ne'
        obtain ⟨u, hu, huF⟩ := hρ'_sub hw_ball
        exact hw ⟨u, ball_subset_ball hr'_lt.le hu, huF⟩
      rw [image_eq_zero_of_notMem_tsupport hw_out, mul_zero, mul_zero]
  have hset_eq : ∫ w in F '' ball z rz, g_fn (ez.symm w) * (ε⁻¹ ^ n * η (ε⁻¹ • w)) =
      ∫ w : CoordinateSpace n, g_fn (ez.symm w) * (ε⁻¹ ^ n * η (ε⁻¹ • w)) := by
    rw [← integral_indicator himg_meas]
    exact integral_congr_ae (ae_of_all _ h_ind_eq)
  rw [hset_eq]
  have hscale := integral_comp_smul_volume (n := n) (c := ε) hε.1.ne'
    (fun w ↦ g_fn (ez.symm w) * (ε⁻¹ ^ n * η (ε⁻¹ • w)))
  rw [smul_eq_mul, abs_of_pos (pow_pos (inv_pos.mpr hε.1) n), inv_pow] at hscale
  have hscale' : ∫ w : CoordinateSpace n, g_fn (ez.symm w) * (ε⁻¹ ^ n * η (ε⁻¹ • w)) =
      ε ^ n * ∫ y : CoordinateSpace n,
        g_fn (ez.symm (ε • y)) * (ε⁻¹ ^ n * η (ε⁻¹ • (ε • y))) := by
    have hmul := congrArg (ε ^ n * ·) hscale
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hε.1.ne'), one_mul] at hmul
    simp_rw [← inv_pow] at hmul
    exact hmul.symm
  rw [hscale', ← integral_const_mul]
  congr 1 with y
  rw [smul_smul, inv_mul_cancel₀ hε.1.ne', one_smul]
  rw [← mul_assoc (ε ^ n), mul_comm (ε ^ n) (g_fn (ez.symm (ε • y))),
    mul_assoc (g_fn (ez.symm (ε • y))), ← mul_assoc (ε ^ n), ← mul_pow,
    mul_inv_cancel₀ hε.1.ne', one_pow, one_mul]

/-- Approximate-identity Dirac delta pullback: for a `C¹` map `F : ℝⁿ → ℝⁿ`, a smooth compactly
supported `φ`, a finite regular zero set `Z` covering all zeros of `F` in `tsupport φ`, and a
continuous compactly supported mollifier `η` with `∫ η = 1`,
`lim_{ε → 0⁺} ∫ φ(u) ε⁻ⁿ η(ε⁻¹ F(u)) du = ∑ z ∈ Z, φ(z) / |det(DF(z))|`. -/
theorem tendsto_integral_mul_deltaApprox_comp {n : ℕ}
    {F : CoordinateSpace n → CoordinateSpace n} (hF : ContDiff ℝ 1 F)
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (Z : Finset (CoordinateSpace n))
    (hZ : ∀ z ∈ Z, F z = 0 ∧ (fderiv ℝ F z).IsInvertible)
    (hZ_cover : ∀ u ∈ tsupport (φ : CoordinateSpace n → ℝ), F u = 0 → u ∈ Z)
    {η : CoordinateSpace n → ℝ} (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hη_int : ∫ y : CoordinateSpace n, η y = 1) :
    Tendsto
      (fun ε : ℝ ↦ ∫ u : CoordinateSpace n,
        φ u * ((ε⁻¹ ^ n) * η (ε⁻¹ • F u)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ z ∈ Z, φ z / |(LinearMap.det (fderiv ℝ F z : CoordinateSpace n →ₗ[ℝ]
        CoordinateSpace n))|)) := by
  classical
  have hF_strict : ∀ z : CoordinateSpace n, HasStrictFDerivAt F (fderiv ℝ F z) z :=
    fun z ↦ hF.hasStrictFDerivAt one_ne_zero
  have hF_cont_fderiv : Continuous (fderiv ℝ F) :=
    hF.continuous_fderiv one_ne_zero
  have hlocal : ∀ z ∈ Z, ∃ r > 0,
      (∀ z' ∈ Z, z' ≠ z → Disjoint (ball z r) (ball z' r)) ∧
      ∃ e : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n),
        (∀ u, e u = F u) ∧ ball z r ⊆ e.source ∧
        ∀ u ∈ ball z r, (fderiv ℝ F u).IsInvertible := by
    intro z hz
    obtain ⟨hz0, L, hL⟩ := hZ z hz
    have hs : HasStrictFDerivAt F (L : CoordinateSpace n →L[ℝ] CoordinateSpace n) z :=
      hL ▸ hF_strict z
    let e := hs.toOpenPartialHomeomorph F
    have hU : e.source ∈ 𝓝 z := e.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source
    have hinv_nhds : { u | (fderiv ℝ F u).IsInvertible } ∈ 𝓝 z := by
      have h_mem : (fderiv ℝ F z).IsInvertible := by rw [← hL]; exact ⟨L, rfl⟩
      exact (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hF_cont_fderiv).mem_nhds
        h_mem
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hinv_nhds)
    have hsep : ∃ r₂ > 0, ∀ z' ∈ Z, z' ≠ z → Disjoint (ball z r₂) (ball z' r₂) := by
      by_cases hZ' : (Z.erase z).Nonempty
      · set d := Finset.min' ((Z.erase z).image (fun z' ↦ dist z z')) (hZ'.image _)
        have hd_pos : 0 < d := by
          rw [Finset.lt_min'_iff]
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨z', hz', rfl⟩
          exact dist_pos.mpr ((Finset.mem_erase.mp hz').1.symm)
        refine ⟨d / 2, half_pos hd_pos, fun z' hz' hne ↦ Metric.ball_disjoint_ball ?_⟩
        have hmem : dist z z' ∈ (Z.erase z).image (fun w ↦ dist z w) :=
          Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hz'⟩)
        have hle : d ≤ dist z z' := Finset.min'_le _ _ hmem
        linarith
      · refine ⟨1, zero_lt_one, fun z' hz' hne ↦ ?_⟩
        exact absurd (Finset.mem_erase.mpr ⟨hne, hz'⟩) (Finset.not_nonempty_iff_eq_empty.mp hZ' ▸
          Finset.notMem_empty _)
    obtain ⟨r₂, hr₂, hdisj⟩ := hsep
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
      fun z' hz' hne ↦ (hdisj z' hz' hne).mono (ball_subset_ball (min_le_right _ _))
        (ball_subset_ball (min_le_right _ _)),
      e, fun _ ↦ rfl,
      (ball_subset_ball (min_le_left _ _)).trans (hball₁.trans inter_subset_left),
      fun u hu ↦ (hball₁ (ball_subset_ball (min_le_left _ _) hu)).2⟩
  choose! r hr_pos hdisj e he_coe he_src he_inv using hlocal
  let U : Set (CoordinateSpace n) := ⋃ z ∈ Z, ball z (r z)
  have hU_open : IsOpen U := isOpen_biUnion fun z _ ↦ isOpen_ball
  let K : Set (CoordinateSpace n) := tsupport (φ : CoordinateSpace n → ℝ) \ U
  have hK_cpt : IsCompact K := φ.hasCompactSupport.isCompact.diff hU_open
  have hδ : ∃ δ > 0, ∀ u ∈ K, δ ≤ ‖F u‖ := by
    by_cases hK : K.Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := hK_cpt.exists_isMinOn hK (hF.continuous.norm.continuousOn)
      refine ⟨‖F u₀‖, norm_pos_iff.mpr fun h0 ↦ ?_, fun u hu ↦ hmin hu⟩
      have huZ : u₀ ∈ Z := hZ_cover u₀ hu₀.1 h0
      exact hu₀.2 (Set.mem_biUnion huZ (Metric.mem_ball_self (hr_pos u₀ huZ)))
    · exact ⟨1, zero_lt_one, fun u hu ↦ absurd ⟨u, hu⟩ hK⟩
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hδ
  obtain ⟨R, hR_pos, hη_ball⟩ : ∃ R > 0, tsupport η ⊆ ball (0 : CoordinateSpace n) R := by
    obtain ⟨R, hR⟩ := hη_supp.isCompact.isBounded.subset_ball (0 : CoordinateSpace n)
    exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have hpiece : ∀ z ∈ Z,
      Tendsto
        (fun ε : ℝ ↦ ∫ u in ball z (r z), φ u * ((ε⁻¹ ^ n) * η (ε⁻¹ • F u)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (φ z / |(LinearMap.det (fderiv ℝ F z : CoordinateSpace n →ₗ[ℝ]
          CoordinateSpace n))|)) := fun z hz ↦
    deltaApprox_piece_tendsto hF_cont_fderiv hF_strict φ hη_cont hη_supp hη_int hR_pos hη_ball
      (hZ z hz).1 (hr_pos z hz) (e z hz) (he_coe z hz) (he_src z hz) (he_inv z hz)
  have hsum_lim : Tendsto
      (fun ε : ℝ ↦ ∑ z ∈ Z, ∫ u in ball z (r z), φ u * ((ε⁻¹ ^ n) * η (ε⁻¹ • F u)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ z ∈ Z, φ z / |(LinearMap.det (fderiv ℝ F z : CoordinateSpace n →ₗ[ℝ]
        CoordinateSpace n))|)) :=
    tendsto_finsetSum Z hpiece
  refine hsum_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ_pos hR_pos)] with ε hε
  have hdisj' : (Z : Set (CoordinateSpace n)).PairwiseDisjoint fun z ↦ ball z (r z) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rcases le_total (r z₁) (r z₂) with hle | hle
    · exact (hdisj z₂ hz₂ z₁ hz₁ hne).symm.mono_left (ball_subset_ball hle)
    · exact (hdisj z₁ hz₁ z₂ hz₂ hne.symm).mono_right (ball_subset_ball hle)
  have hvanish : ∀ u ∉ U, φ u * (ε⁻¹ ^ n * η (ε⁻¹ • F u)) = 0 := by
    intro u hu
    by_cases hφu : u ∈ tsupport (φ : CoordinateSpace n → ℝ)
    · have huK : u ∈ K := ⟨hφu, hu⟩
      have hFu : δ ≤ ‖F u‖ := hδ_bound u huK
      have hnorm : R ≤ ‖ε⁻¹ • F u‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le),
          mul_comm ε⁻¹, ← div_eq_mul_inv, le_div_iff₀ hε.1]
        calc R * ε ≤ R * (δ / R) := mul_le_mul_of_nonneg_left hε.2.le hR_pos.le
          _ = δ := mul_div_cancel₀ _ hR_pos.ne'
          _ ≤ ‖F u‖ := hFu
      have hnot : ε⁻¹ • F u ∉ tsupport η :=
        fun h ↦ not_lt_of_ge hnorm (mem_ball_zero_iff.mp (hη_ball h))
      simp [image_eq_zero_of_notMem_tsupport hnot]
    · simp [image_eq_zero_of_notMem_tsupport hφu]
  have hint_full : Integrable (fun u : CoordinateSpace n ↦ φ u * (ε⁻¹ ^ n * η (ε⁻¹ • F u))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact φ.continuous.mul (continuous_const.mul (hη_cont.comp ((continuous_const_smul _).comp
        hF.continuous)))
    · exact φ.hasCompactSupport.mul_right
  have hsplit : ∫ u : CoordinateSpace n, φ u * (ε⁻¹ ^ n * η (ε⁻¹ • F u)) =
      ∫ u in U, φ u * (ε⁻¹ ^ n * η (ε⁻¹ • F u)) := by
    rw [← integral_indicator hU_open.measurableSet]
    congr 1 with u
    by_cases hu : u ∈ U
    · exact (Set.indicator_of_mem hu
        (fun u ↦ φ u * (ε⁻¹ ^ n * η (ε⁻¹ • F u)))).symm
    · rw [Set.indicator_of_notMem hu, hvanish u hu]
  rw [hsplit]
  rw [integral_biUnion_finset Z (fun z _ ↦ measurableSet_ball) hdisj'
    (fun z _ ↦ hint_full.integrableOn)]

/-- Specialization of `tendsto_integral_mul_deltaApprox_comp` to a global `C¹` diffeomorphism `F`
with unique zero `z`. -/
theorem tendsto_integral_mul_deltaApprox_comp_diffeomorph {n : ℕ}
    (F : ContDiffDiffeomorph ℝ 1 (CoordinateSpace n) (CoordinateSpace n))
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) {z : CoordinateSpace n} (hz : F z = 0)
    {η : CoordinateSpace n → ℝ} (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hη_int : ∫ y : CoordinateSpace n, η y = 1) :
    Tendsto
      (fun ε : ℝ ↦ ∫ u : CoordinateSpace n,
        φ u * ((ε⁻¹ ^ n) * η (ε⁻¹ • F u)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (φ z / |(LinearMap.det (fderiv ℝ F z : CoordinateSpace n →ₗ[ℝ]
        CoordinateSpace n))|)) := by
  have h := tendsto_integral_mul_deltaApprox_comp (F.contDiff.of_le (by simp)) φ {z}
    (fun w hw ↦ by
      rw [Finset.mem_singleton] at hw; subst hw
      exact ⟨hz, F.isInvertible_fderiv le_rfl w⟩)
    (fun u _ hu ↦ by
      rw [Finset.mem_singleton]
      exact F.injective (hu.trans hz.symm))
    hη_cont hη_supp hη_int
  simpa using h

end DiracDelta

/-! ### Fourier representation of test functions and differential operators (Equations (4)–(6)) -/

section FourierRep

/-- Fourier inversion representation for complex-valued test functions:
`h x = (2π)⁻¹ⁿ ∫_ξ ∫_u exp(-i ⟪ξ, u - x⟫) h(u) du dξ` for `h ∈ 𝓓(⊤, ℂ)`. -/
theorem fourier_inversion_testFunction {n : ℕ}
    (h : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) (x : CoordinateSpace n) :
    h x = (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
      ∫ ξ : CoordinateSpace n,
        ∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u - x⟫)) * h u := by
  let S : 𝓢(CoordinateSpace n, ℂ) := h.hasCompactSupport.toSchwartzMap h.contDiff
  have hS_coe : (S : CoordinateSpace n → ℂ) = h :=
    funext (h.hasCompactSupport.toSchwartzMap_toFun h.contDiff)
  have h_inv : 𝓕⁻ (𝓕 (h : CoordinateSpace n → ℂ)) x = h x := by
    have h1 := congrFun (congrArg DFunLike.coe
      (FourierTransform.fourierInv_fourier_eq (E := 𝓢(CoordinateSpace n, ℂ))
        (F := 𝓢(CoordinateSpace n, ℂ)) S)) x
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, hS_coe] at h1
    exact h1
  have h_eq_u : ∀ ξ : CoordinateSpace n,
      (∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u - x⟫)) * h u) =
        Complex.exp (2 * π * Complex.I * ⟪(2 * π)⁻¹ • ξ, x⟫) *
          𝓕 (h : CoordinateSpace n → ℂ) ((2 * π)⁻¹ • ξ) := by
    intro ξ
    have hsplit : ∀ u : CoordinateSpace n,
        Complex.exp (-(Complex.I * ⟪ξ, u - x⟫)) * h u =
          Complex.exp (Complex.I * ⟪ξ, x⟫) * (Complex.exp (-(⟪u, ξ⟫ * Complex.I)) * h u) := by
      intro u
      rw [inner_sub_right, real_inner_comm ξ u, Complex.ofReal_sub, mul_sub, neg_sub,
        sub_eq_add_neg, Complex.exp_add, mul_assoc]
      congr 2
      ring_nf
    simp_rw [hsplit, integral_const_mul]
    have hfou := TauCeti.integral_exp_smul_eq_fourier (h : CoordinateSpace n → ℂ) ξ
    simp only [smul_eq_mul] at hfou
    rw [hfou]
    congr 2
    rw [inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    push_cast
    field_simp [Real.two_pi_pos.ne']
  simp_rw [h_eq_u]
  have hscale := integral_comp_smul_volume (n := n) (c := (2 * π)⁻¹)
    (inv_ne_zero Real.two_pi_pos.ne')
    (fun w : CoordinateSpace n ↦
      Complex.exp (2 * π * Complex.I * ⟪w, x⟫) * 𝓕 (h : CoordinateSpace n → ℂ) w)
  rw [inv_inv, abs_of_pos (pow_pos Real.two_pi_pos n)] at hscale
  rw [hscale, Complex.real_smul]
  have hinv_eq : (∫ w : CoordinateSpace n,
      Complex.exp (2 * π * Complex.I * ⟪w, x⟫) * 𝓕 (h : CoordinateSpace n → ℂ) w) =
      𝓕⁻ (𝓕 (h : CoordinateSpace n → ℂ)) x := by
    rw [Real.fourierInv_eq']
    congr 1 with w
    rw [real_inner_comm, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hinv_eq, h_inv, ← mul_assoc]
  norm_cast
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n Real.two_pi_pos.ne')]
  simp

/-- Exact Fourier-inversion pullback identity for a global `C^∞` diffeomorphism `F` with unique
zero `z`: `φ z / |det(DF(z))| = (2π)⁻¹ⁿ ∫_ξ ∫_u φ(u) exp(-i ⟪ξ, F(u)⟫) du dξ`. -/
theorem integral_fourier_diffeomorph_eq {n : ℕ}
    (F : ContDiffDiffeomorph ℝ ∞ (CoordinateSpace n) (CoordinateSpace n))
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) {z : CoordinateSpace n} (hz : F z = 0) :
    ((φ z / |(LinearMap.det (fderiv ℝ F z : CoordinateSpace n →ₗ[ℝ]
        CoordinateSpace n))| : ℝ) : ℂ) =
      (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
        ∫ ξ : CoordinateSpace n,
          ∫ u : CoordinateSpace n, (φ u : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, F u⟫)) := by
  let J : CoordinateSpace n → ℝ := fun u ↦
    |(LinearMap.det (fderiv ℝ F u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))|
  have hJ_pos : ∀ u, 0 < J u := fun u ↦
    abs_pos.mpr (det_ne_zero_of_isInvertible (F.isInvertible_fderiv (by simp) u))
  have hJ_smooth : ContDiff ℝ ∞ J := by
    have hdet_ne : ∀ u,
        LinearMap.det (fderiv ℝ F u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) ≠ 0 :=
      fun u ↦ det_ne_zero_of_isInvertible (F.isInvertible_fderiv (by simp) u)
    have hdet_smooth : ContDiff ℝ ∞ (fun u ↦
        LinearMap.det (fderiv ℝ F u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)) := by
      have hfd : ContDiff ℝ ∞ (fderiv ℝ F) := F.contDiff.fderiv_right le_rfl
      have hclm : ContDiff ℝ ∞ (fun A : CoordinateSpace n →L[ℝ] CoordinateSpace n ↦
          LinearMap.det (A : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)) :=
        ContinuousLinearMap.contDiff_det
      exact hclm.comp hfd
    refine contDiff_iff_contDiffAt.mpr fun u ↦ ?_
    rcases lt_or_gt_of_ne (hdet_ne u) with hneg | hpos
    · refine ((hdet_smooth.contDiffAt).neg).congr_of_eventuallyEq ?_
      filter_upwards [(hdet_smooth.continuous.continuousAt (x := u)).eventually
        (Iio_mem_nhds hneg)] with v hv
      exact abs_of_neg hv
    · refine (hdet_smooth.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(hdet_smooth.continuous.continuousAt (x := u)).eventually
        (Ioi_mem_nhds hpos)] with v hv
      exact abs_of_pos hv
  let H_fn : CoordinateSpace n → ℂ := fun w ↦
    ((φ (F.symm w) / J (F.symm w) : ℝ) : ℂ)
  have hH_smooth : ContDiff ℝ ∞ H_fn := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    exact (φ.contDiff.comp F.contDiff_symm).div (hJ_smooth.comp F.contDiff_symm)
      fun w ↦ (hJ_pos (F.symm w)).ne'
  have hH_supp : HasCompactSupport H_fn := by
    have hsub : Function.support H_fn ⊆ F '' tsupport (φ : CoordinateSpace n → ℝ) := by
      intro w hw
      rw [Function.mem_support] at hw
      have hφ_ne : φ (F.symm w) ≠ 0 := fun h0 ↦ hw (by simp [H_fn, h0])
      refine ⟨F.symm w, subset_tsupport _ hφ_ne, F.apply_symm_apply w⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.image F.contDiff.continuous) hsub
  let H : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
    ⟨H_fn, hH_smooth, hH_supp, Set.subset_univ _⟩
  have hinv := fourier_inversion_testFunction H 0
  have hH0 : H 0 = ((φ z / J z : ℝ) : ℂ) := by
    have hsym0 : F.symm 0 = z := by rw [← hz, F.symm_apply_apply]
    simp [H, H_fn, hsym0]
  rw [hH0] at hinv
  rw [hinv]
  congr 2 with ξ
  have hf' : ∀ u ∈ (Set.univ : Set (CoordinateSpace n)),
      HasFDerivWithinAt F (fderiv ℝ F u) Set.univ u :=
    fun u _ ↦ (F.contDiff.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (CoordinateSpace n))
    MeasurableSet.univ hf' F.injective.injOn
    (fun w ↦ Complex.exp (-(Complex.I * ⟪ξ, w - 0⟫)) * H w)
  have himg_univ : (F : CoordinateSpace n → CoordinateSpace n) '' Set.univ = Set.univ :=
    Set.image_univ.trans F.surjective.range_eq
  rw [himg_univ, Measure.restrict_univ] at hcov
  rw [hcov]
  congr 1 with u
  dsimp [H, H_fn]
  rw [sub_zero, F.symm_apply_apply]
  change J u • (Complex.exp (-(Complex.I * ⟪ξ, F u⟫)) * ((φ u / J u : ℝ) : ℂ)) =
    (φ u : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, F u⟫))
  rw [Complex.real_smul]
  push_cast
  have hJu : (J u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hJ_pos u).ne'
  field_simp [hJu]

/-- Fourier representation of iterated coordinate derivatives along a word `α`:
`∂^α h(x) = (2π)⁻¹ⁿ ∫_ξ (∏_{j ∈ α} i ξ_j) ∫_u exp(-i ⟪ξ, u - x⟫) h(u) du dξ`. -/
theorem coordinateDeriv_fourier_eq {n : ℕ} (α : List (Fin n))
    (h : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) (x : CoordinateSpace n) :
    coordinateDeriv α (h : CoordinateSpace n → ℂ) x =
      (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
        ∫ ξ : CoordinateSpace n,
          (List.prod (α.map fun j ↦ Complex.I * (ξ j : ℂ))) *
            ∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u - x⟫)) * h u := by
  induction α using List.reverseRecOn generalizing h x with
  | nil =>
    simpa using fourier_inversion_testFunction h x
  | append_singleton β j ih =>
    let dh_fn : CoordinateSpace n → ℂ := coordinateDeriv [j] (h : CoordinateSpace n → ℂ)
    have hdh_smooth : ContDiff ℝ ∞ dh_fn := h.contDiff.coordinateDeriv [j]
    have hdh_supp : HasCompactSupport dh_fn := by
      refine HasCompactSupport.of_support_subset_isCompact h.hasCompactSupport.isCompact
        fun u hu ↦ ?_
      by_contra hu_not
      have hV := notMem_tsupport_iff_eventuallyEq.mp hu_not
      have h0 : dh_fn u = 0 := by
        have heq := hV.coordinateDeriv [j]
        change coordinateDeriv [j] (h : CoordinateSpace n → ℂ) u = 0
        rw [heq.eq_of_nhds, show (0 : CoordinateSpace n → ℂ) = fun _ ↦ 0 from rfl,
          coordinateDeriv_const (0 : ℂ) (List.cons_ne_nil j [])]
        simp
      exact hu h0
    let dh : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
      ⟨dh_fn, hdh_smooth, hdh_supp, Set.subset_univ _⟩
    have h_comp : coordinateDeriv (β ++ [j]) (h : CoordinateSpace n → ℂ) x =
        coordinateDeriv β (dh : CoordinateSpace n → ℂ) x := by
      rw [coordinateDeriv_append]
      rfl
    rw [h_comp, ih dh x]
    congr 2 with ξ
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
    congr 1
    have hsplit : ∀ (f : CoordinateSpace n → ℂ) (u : CoordinateSpace n),
        Complex.exp (-(Complex.I * ⟪ξ, u - x⟫)) * f u =
          Complex.exp (Complex.I * ⟪ξ, x⟫) * (Complex.exp (-(⟪u, ξ⟫ * Complex.I)) * f u) := by
      intro f u
      rw [inner_sub_right, real_inner_comm ξ u, Complex.ofReal_sub, mul_sub, neg_sub,
        sub_eq_add_neg, Complex.exp_add, mul_assoc]
      congr 2
      ring_nf
    simp_rw [hsplit]
    rw [integral_const_mul, integral_const_mul]
    have hfou_dh := TauCeti.integral_exp_smul_eq_fourier (dh : CoordinateSpace n → ℂ) ξ
    have hfou_h := TauCeti.integral_exp_smul_eq_fourier (h : CoordinateSpace n → ℂ) ξ
    simp only [smul_eq_mul] at hfou_dh hfou_h
    rw [hfou_dh, hfou_h]
    have hfderiv_fou := TauCeti.fourier_fderiv_apply
      (h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport)
      (h.contDiff.differentiable (by simp))
      ((h.contDiff.fderiv_right (m := 1) (by simp)).continuous.integrable_of_hasCompactSupport
        (h.hasCompactSupport.fderiv (𝕜 := ℝ)))
      (EuclideanSpace.single j (1 : ℝ)) ((2 * π)⁻¹ • ξ)
    have hdh_eq : (dh : CoordinateSpace n → ℂ) =
        fun u ↦ fderiv ℝ (h : CoordinateSpace n → ℂ) u (EuclideanSpace.single j 1) := by
      ext u
      calc (dh : CoordinateSpace n → ℂ) u
          = coordinateDeriv [j] (h : CoordinateSpace n → ℂ) u := rfl
        _ = fderiv ℝ (coordinateDeriv [] (h : CoordinateSpace n → ℂ)) u
              (EuclideanSpace.single j 1) := coordinateDeriv_cons j [] _ u
        _ = fderiv ℝ (h : CoordinateSpace n → ℂ) u (EuclideanSpace.single j 1) := by
            rw [coordinateDeriv_nil]
    rw [hdh_eq, hfderiv_fou, smul_eq_mul]
    have hinn : ⟪(2 * π)⁻¹ • ξ, EuclideanSpace.single j (1 : ℝ)⟫ = (2 * π)⁻¹ * ξ j := by
      rw [inner_smul_left, EuclideanSpace.inner_single_right]
      simp
    rw [hinn]
    have hc : (2 * π * Complex.I * (((2 * π)⁻¹ * ξ j : ℝ) : ℂ)) = Complex.I * (ξ j : ℂ) := by
      push_cast
      field_simp [Real.two_pi_pos.ne']
    rw [hc]
    ring

/-- The polynomial differential operator `P(∂) h` on `CoordinateSpace n → ℂ` for
`P : MvPolynomial (Fin n) ℂ`. -/
noncomputable def polyDiffOp {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (h : CoordinateSpace n → ℂ) : CoordinateSpace n → ℂ :=
  ∑ d ∈ P.support, P.coeff d • coordinateDeriv (wordOfFinsupp d) h

/-- Definitional formula for `polyDiffOp`. -/
theorem polyDiffOp_def {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (h : CoordinateSpace n → ℂ) :
    polyDiffOp P h = ∑ d ∈ P.support, P.coeff d • coordinateDeriv (wordOfFinsupp d) h := by
  rw [polyDiffOp]

private theorem list_prod_flatMap {α M : Type*} [CommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- Product of `g j` over the canonical word `wordOfFinsupp d` equals `∏ j, g j ^ d j`. -/
theorem list_prod_wordOfFinsupp {n : ℕ} {M : Type*} [CommMonoid M]
    (d : Fin n →₀ ℕ) (g : Fin n → M) :
    List.prod ((wordOfFinsupp d).map g) = ∏ j : Fin n, g j ^ d j := by
  rw [wordOfFinsupp, List.map_flatMap, list_prod_flatMap]
  simp only [List.map_replicate, List.prod_replicate]
  have hprod : ∀ l : List (Fin n), l.Nodup →
      (l.map fun j ↦ g j ^ d j).prod = ∏ j ∈ l.toFinset, g j ^ d j := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.prod_insert (by simpa using hl.1), ih hl.2]
  rw [hprod _ (List.nodup_finRange n)]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

private theorem norm_list_prod_I_mul_le {n : ℕ} (l : List (Fin n)) (ξ : CoordinateSpace n) :
    ‖List.prod (l.map fun j ↦ Complex.I * (ξ j : ℂ))‖ ≤
      (2 * π * (1 + ‖(2 * π)⁻¹ • ξ‖)) ^ l.length := by
  induction l with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    have hj : ‖Complex.I * (ξ j : ℂ)‖ ≤ 2 * π * (1 + ‖(2 * π)⁻¹ • ξ‖) := by
      have h1 : ‖Complex.I * (ξ j : ℂ)‖ = |ξ j| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |ξ j| ≤ ‖ξ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      have h3 : ‖ξ‖ = 2 * π * ‖(2 * π)⁻¹ • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
          ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      have h4 : ‖(2 * π)⁻¹ • ξ‖ ≤ 1 + ‖(2 * π)⁻¹ • ξ‖ := le_add_of_nonneg_left zero_le_one
      rw [h1]
      exact h2.trans (h3 ▸ mul_le_mul_of_nonneg_left h4 Real.two_pi_pos.le)
    exact mul_le_mul hj ih (norm_nonneg _) (by positivity)

/-- Fourier representation of polynomial differential operators at `0`:
`P(∂) h(0) = (2π)⁻¹ⁿ ∫_ξ P(i ξ) ∫_u exp(-i ⟪ξ, u⟫) h(u) du dξ`. -/
theorem polyDiffOp_zero_fourier_eq {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (h : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    polyDiffOp P h 0 =
      (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
        ∫ ξ : CoordinateSpace n,
          MvPolynomial.eval (fun j ↦ Complex.I * (ξ j : ℂ)) P *
            ∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u⟫)) * h u := by
  have hfou_fun : (fun ξ : CoordinateSpace n ↦
      ∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u⟫)) * h u) =
      fun ξ ↦ 𝓕 (h : CoordinateSpace n → ℂ) ((2 * π)⁻¹ • ξ) := by
    ext ξ
    have h1 := TauCeti.integral_exp_smul_eq_fourier (h : CoordinateSpace n → ℂ) ξ
    simp only [smul_eq_mul] at h1
    convert h1 using 4 with u
    rw [real_inner_comm]
    ring_nf
  have hint_prod : ∀ d : Fin n →₀ ℕ,
      Integrable (fun ξ : CoordinateSpace n ↦
        (List.prod ((wordOfFinsupp d).map fun j ↦ Complex.I * (ξ j : ℂ))) *
          ∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u⟫)) * h u) := by
    intro d
    obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le h.contDiff
      h.hasCompactSupport (d.degree + n + 1)
    have hint_w : Integrable (fun ξ : CoordinateSpace n ↦
        (1 + ‖(2 * π)⁻¹ • ξ‖) ^ (-((n : ℝ) + 1))) :=
      (TauCeti.integrable_one_add_norm_rpow_neg_add_one (n := n)).comp_smul
        (inv_ne_zero Real.two_pi_pos.ne')
    refine (hint_w.const_mul ((2 * π) ^ d.degree * max C 0)).mono' ?_ ?_
    · have hmeas_eq : (fun ξ : CoordinateSpace n ↦
          (List.prod ((wordOfFinsupp d).map fun j ↦ Complex.I * (ξ j : ℂ))) *
            ∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u⟫)) * h u) =
          fun ξ ↦ (List.prod ((wordOfFinsupp d).map fun j ↦ Complex.I * (ξ j : ℂ))) *
            𝓕 (h : CoordinateSpace n → ℂ) ((2 * π)⁻¹ • ξ) := by
        ext ξ
        rw [congrFun hfou_fun ξ]
      rw [hmeas_eq]
      refine Continuous.aestronglyMeasurable ?_
      refine (continuous_list_prod (wordOfFinsupp d) fun j _ ↦ ?_).mul ?_
      · exact continuous_const.mul
          (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)
      · have hint_h : Integrable (h : CoordinateSpace n → ℂ) :=
          h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
        exact hint_h.continuous_fourier.comp (continuous_const_smul _)
    · filter_upwards with ξ
      have hfou_pt : (∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u⟫)) * h u) =
          𝓕 (h : CoordinateSpace n → ℂ) ((2 * π)⁻¹ • ξ) := congrFun hfou_fun ξ
      rw [hfou_pt, norm_mul]
      set w : CoordinateSpace n := (2 * π)⁻¹ • ξ
      have hw1 : 0 < 1 + ‖w‖ := by positivity
      have hprod_bound : ‖List.prod ((wordOfFinsupp d).map fun j ↦ Complex.I * (ξ j : ℂ))‖ ≤
          (2 * π) ^ d.degree * (1 + ‖w‖) ^ d.degree := by
        have h1 := norm_list_prod_I_mul_le (wordOfFinsupp d) ξ
        rwa [length_wordOfFinsupp, mul_pow] at h1
      have hC_w := hC w
      have hpow_split : (1 + ‖w‖) ^ (d.degree + n + 1) =
          (1 + ‖w‖) ^ d.degree * (1 + ‖w‖) ^ (n + 1) := by ring
      have hfou_bound : (1 + ‖w‖) ^ d.degree * ‖𝓕 (h : CoordinateSpace n → ℂ) w‖ ≤
          max C 0 * (1 + ‖w‖) ^ (-((n : ℝ) + 1)) := by
        have hrpow : (1 + ‖w‖) ^ (-((n : ℝ) + 1)) = ((1 + ‖w‖) ^ (n + 1))⁻¹ := by
          rw [Real.rpow_neg hw1.le]
          norm_cast
        rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hw1 (n + 1))]
        calc (1 + ‖w‖) ^ d.degree * ‖𝓕 (h : CoordinateSpace n → ℂ) w‖ * (1 + ‖w‖) ^ (n + 1)
            = (1 + ‖w‖) ^ (d.degree + n + 1) * ‖𝓕 (h : CoordinateSpace n → ℂ) w‖ := by
              rw [hpow_split]; ring
          _ ≤ C := hC_w
          _ ≤ max C 0 := le_max_left _ _
      calc ‖List.prod ((wordOfFinsupp d).map fun j ↦ Complex.I * (ξ j : ℂ))‖ *
            ‖𝓕 (h : CoordinateSpace n → ℂ) w‖
          ≤ ((2 * π) ^ d.degree * (1 + ‖w‖) ^ d.degree) *
              ‖𝓕 (h : CoordinateSpace n → ℂ) w‖ :=
            mul_le_mul_of_nonneg_right hprod_bound (norm_nonneg _)
        _ = (2 * π) ^ d.degree * ((1 + ‖w‖) ^ d.degree * ‖𝓕 (h : CoordinateSpace n → ℂ) w‖) := by
            ring
        _ ≤ (2 * π) ^ d.degree * (max C 0 * (1 + ‖w‖) ^ (-((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hfou_bound (by positivity)
        _ = (2 * π) ^ d.degree * max C 0 * (1 + ‖w‖) ^ (-((n : ℝ) + 1)) := by ring
  have hpoly_lhs : polyDiffOp P h 0 =
      ∑ d ∈ P.support,
        P.coeff d * coordinateDeriv (wordOfFinsupp d) (h : CoordinateSpace n → ℂ) 0 := by
    simp [polyDiffOp]
  rw [hpoly_lhs]
  have hterm : ∀ d ∈ P.support,
      P.coeff d * coordinateDeriv (wordOfFinsupp d) (h : CoordinateSpace n → ℂ) 0 =
        (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
          ∫ ξ : CoordinateSpace n,
            (P.coeff d * List.prod ((wordOfFinsupp d).map fun j ↦ Complex.I * (ξ j : ℂ))) *
              ∫ u : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, u⟫)) * h u := by
    intro d _
    rw [coordinateDeriv_fourier_eq (wordOfFinsupp d) h 0]
    simp_rw [sub_zero]
    rw [mul_left_comm, ← integral_const_mul]
    congr 2 with ξ
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← MeasureTheory.integral_finsetSum P.support fun d _ ↦
      ((hint_prod d).const_mul (P.coeff d)).congr (ae_of_all _ fun ξ ↦ by dsimp; ring)]
  congr 2 with ξ
  rw [← Finset.sum_mul]
  congr 1
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [list_prod_wordOfFinsupp]

end FourierRep

end Papers.arxiv_2311_05654
