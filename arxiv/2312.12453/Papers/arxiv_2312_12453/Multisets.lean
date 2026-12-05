module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Dario Stein, "Overdrawing Urns
   using Categories of Signed Probabilities", arXiv:2312.12453,
   https://arxiv.org/abs/2312.12453, DOI: https://doi.org/10.4204/EPTCS.397.11. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.DualMultinomial.HilbertSpace
public import PaperLib.Probability.Distributions.SignedDistribution.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Data.Nat.Choose.Vandermonde

/-!
# Multisets, Multiset Combinatorics, and Discrete Distribution Kleisli Operations

Formalizes Section 2 (`MultisetSec`) and the monadic Kleisli primitives of Section 3 (`DiscDstSec`)
of Bart Jacobs and Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*
(`arXiv:2312.12453`). Multisets `φ ∈ M(X)` are represented canonically as finitely supported
multiplicity functions `X →₀ ℕ`, and finite discrete distributions `ω ∈ D(X)` as
`Convexity.StdSimplex ℝ X`.

## Main declarations

* `Papers.arxiv_2312_12453.mltSize`, `Papers.arxiv_2312_12453.MltK`,
  `Papers.arxiv_2312_12453.mltKEquivPiAntidiag`, `Papers.arxiv_2312_12453.card_mltK`.
* `Papers.arxiv_2312_12453.IsFullSupport`, `Papers.arxiv_2312_12453.FullMlt`,
  `Papers.arxiv_2312_12453.onesMlt`.
* `Papers.arxiv_2312_12453.mltFact`, `Papers.arxiv_2312_12453.mltCoeff`,
  `Papers.arxiv_2312_12453.MltLeK`, `Papers.arxiv_2312_12453.mltChoose`,
  `Papers.arxiv_2312_12453.mltMultichoose`, `Papers.arxiv_2312_12453.sum_mltChoose_eq_choose`,
  `Papers.arxiv_2312_12453.sum_mltMultichoose_eq_choose`.
* `Papers.arxiv_2312_12453.dstBind`, `Papers.arxiv_2312_12453.dstKleisliComp`,
  `Papers.arxiv_2312_12453.dstProd`, `Papers.arxiv_2312_12453.uniformDst`,
  `Papers.arxiv_2312_12453.IsFullSupportDst`.

## Source correspondence

From `act_main.tex` (`arXiv:2312.12453`):
* Section 2: `mltSize`, `MltK`, `FullMlt`, `onesMlt`, `card_mltK`.
* Definition: `mltFact`, `mltCoeff`, `MltLeK`, `mltSub_apply_of_le`,
  `mltChoose`, `mltChoose_eq_div_of_le`, `mltMultichoose`, `mltMultichoose_eq_div`.
* Section 3 (`\label{DiscDstSec}`, Kleisli primitives): `dstBind`, `dstKleisliComp`, `dstProd`,
  `uniformDst`, `IsFullSupportDst`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Finset MeasureTheory MvPolynomial ProbabilityTheory
open Convexity.StdSimplex
  (toSignedDist_apply toSignedDist_injective toSignedDist_join
    toSignedDist_map toSignedDist_single)
open scoped BigOperators Nat

namespace Papers.arxiv_2312_12453

/-! ### Multiset size, fixed-size multisets, and full support -/

section MultisetBasic

variable {X : Type*}

/-- The total size `‖φ‖ = ∑ x, φ(x)` of a finitely supported multiset `φ : X →₀ ℕ`. -/
def mltSize (m : X →₀ ℕ) : ℕ :=
  m.sum fun _ n ↦ n

theorem mltSize_def (m : X →₀ ℕ) : mltSize m = m.sum fun _ n ↦ n := (rfl)

@[simp]
theorem mltSize_zero : mltSize (0 : X →₀ ℕ) = 0 := by
  simp [mltSize_def]

@[simp]
theorem mltSize_single (x : X) (n : ℕ) : mltSize (Finsupp.single x n) = n := by
  simp [mltSize_def]

@[simp]
theorem mltSize_add (m ψ : X →₀ ℕ) : mltSize (m + ψ) = mltSize m + mltSize ψ := by
  simp [mltSize_def, Finsupp.sum_add_index']

theorem mltSize_eq_sum_fintype [Fintype X] (m : X →₀ ℕ) : mltSize m = ∑ x, m x := by
  rw [mltSize_def, Finsupp.sum_fintype _ _ (by simp)]

theorem mltSize_eq_zero_iff (m : X →₀ ℕ) : mltSize m = 0 ↔ m = 0 := by
  rw [mltSize_def, Finsupp.sum]
  constructor
  · intro h
    ext x
    by_cases hx : x ∈ m.support
    · exact Finset.sum_eq_zero_iff.mp h x hx
    · exact Finsupp.notMem_support_iff.mp hx
  · rintro rfl
    simp

theorem mltSize_sub_of_le {m ψ : X →₀ ℕ} (h : m ≤ ψ) :
    mltSize (ψ - m) = mltSize ψ - mltSize m := by
  have hadd : (ψ - m) + m = ψ := tsub_add_cancel_of_le h
  have hs := congrArg mltSize hadd
  rw [mltSize_add] at hs
  omega

theorem mltSub_apply_of_le {m ψ : X →₀ ℕ} (x : X) : (ψ - m) x = ψ x - m x :=
  Finsupp.tsub_apply ψ m x

/-- The set `M[K](X)` of multisets on `X` of fixed size `K`. -/
abbrev MltK (X : Type*) (K : ℕ) : Type _ :=
  {m : X →₀ ℕ // mltSize m = K}

/-- Canonical equivalence between `MltK X K` and `MvPolynomial.PiAntidiagIdx X K`. -/
def mltKEquivPiAntidiag (X : Type*) [Fintype X] (K : ℕ) :
    MltK X K ≃ PiAntidiagIdx X K where
  toFun m := ⟨fun x ↦ m.1 x, by simpa [mltSize_eq_sum_fintype] using m.2⟩
  invFun k := ⟨Finsupp.equivFunOnFinite.symm k.toFun, by
    rw [mltSize_eq_sum_fintype]
    simpa using k.sum_eq⟩
  left_inv m := by
    apply Subtype.ext
    ext x
    simp
  right_inv k := by
    apply PiAntidiagIdx.ext
    ext x
    simp

@[simp]
theorem mltKEquivPiAntidiag_apply [Fintype X] (K : ℕ) (m : MltK X K) (x : X) :
    (mltKEquivPiAntidiag X K m).toFun x = m.1 x := (rfl)

@[simp]
theorem mltKEquivPiAntidiag_symm_apply [Fintype X] (K : ℕ) (k : PiAntidiagIdx X K) (x : X) :
    ((mltKEquivPiAntidiag X K).symm k).1 x = k.toFun x := by
  simp [mltKEquivPiAntidiag]

/-- `MltK X K` is finite whenever `X` is finite. -/
instance instFintypeMltK [Fintype X] (K : ℕ) : Fintype (MltK X K) :=
  Fintype.ofEquiv (PiAntidiagIdx X K) (mltKEquivPiAntidiag X K).symm

/-- `MltK X K` is nonempty whenever `X` is nonempty. -/
instance instNonemptyMltK [Nonempty X] (K : ℕ) : Nonempty (MltK X K) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨Finsupp.single x₀ K, mltSize_single x₀ K⟩⟩

/-- Predicate expressing that a multiset has full support (`∀ x, 0 < φ x`). -/
def IsFullSupport (m : X →₀ ℕ) : Prop :=
  ∀ x, 0 < m x

@[simp]
theorem isFullSupport_iff (m : X →₀ ℕ) :
    IsFullSupport m ↔ ∀ x, 0 < m x := Iff.rfl

theorem isFullSupport_iff_support_eq_univ [Fintype X] (m : X →₀ ℕ) :
    IsFullSupport m ↔ m.support = Finset.univ := by
  rw [isFullSupport_iff, Finset.eq_univ_iff_forall]
  simp only [Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]

/-- The type `M_fs(X)` of full-support multisets on `X`. -/
abbrev FullMlt (X : Type*) : Type _ :=
  {m : X →₀ ℕ // IsFullSupport m}

/-- The multiset of singletons `1_X = ∑_{x ∈ X} 1|x⟩` on a finite type `X`. -/
def onesMlt (X : Type*) [Fintype X] : X →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ ↦ 1

@[simp]
theorem onesMlt_apply [Fintype X] (x : X) : onesMlt X x = 1 := by
  simp [onesMlt]

@[simp]
theorem mltSize_onesMlt (X : Type*) [Fintype X] : mltSize (onesMlt X) = Fintype.card X := by
  rw [mltSize_eq_sum_fintype]
  simp

theorem isFullSupport_onesMlt (X : Type*) [Fintype X] : IsFullSupport (onesMlt X) := by
  intro x
  simp

theorem onesMlt_le_of_isFullSupport [Fintype X] {m : X →₀ ℕ} (h : IsFullSupport m) :
    onesMlt X ≤ m := by
  intro x
  rw [onesMlt_apply]
  exact h x

theorem card_le_mltSize_of_isFullSupport [Fintype X] {m : X →₀ ℕ} (h : IsFullSupport m) :
    Fintype.card X ≤ mltSize m := by
  rw [mltSize_eq_sum_fintype, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun x _ ↦ h x

end MultisetBasic

/-! ### Multiset factorial, coefficient, order, binomial, and multichoose (`MltNumberDef`) -/

section MultisetCombinatorics

variable {X : Type*}

/-- Multiset factorial `φ! = ∏ x, φ(x)!` (`MltNumberDef` item 1). -/
def mltFact (m : X →₀ ℕ) : ℕ :=
  ∏ x ∈ m.support, (m x)!

theorem mltFact_def (m : X →₀ ℕ) : mltFact m = ∏ x ∈ m.support, (m x)! := (rfl)

theorem mltFact_pos (m : X →₀ ℕ) : 0 < mltFact m :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

theorem mltFact_ne_zero (m : X →₀ ℕ) : mltFact m ≠ 0 :=
  (mltFact_pos m).ne'

@[simp]
theorem mltFact_zero : mltFact (0 : X →₀ ℕ) = 1 := by
  simp [mltFact_def]

@[simp]
theorem mltFact_single (x : X) (n : ℕ) : mltFact (Finsupp.single x n) = n ! := by
  classical
  by_cases hn : n = 0
  · subst hn; simp
  · rw [mltFact_def, Finsupp.support_single x hn, Finset.prod_singleton,
      Finsupp.single_eq_same]

theorem mltFact_eq_prod_of_subset {s : Finset X} {m : X →₀ ℕ} (hs : m.support ⊆ s) :
    mltFact m = ∏ x ∈ s, (m x)! := by
  rw [mltFact_def]
  refine Finset.prod_subset hs fun x _ hx ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hx, Nat.factorial_zero]

theorem mltFact_eq_prod_fintype [Fintype X] (m : X →₀ ℕ) : mltFact m = ∏ x, (m x)! :=
  mltFact_eq_prod_of_subset (Finset.subset_univ _)

/-- Multiset multinomial coefficient `(φ) = ‖φ‖! / φ!` (`MltNumberDef` item 2). -/
def mltCoeff (m : X →₀ ℕ) : ℕ :=
  (mltSize m)! / mltFact m

theorem mltCoeff_def (m : X →₀ ℕ) : mltCoeff m = (mltSize m)! / mltFact m := (rfl)

theorem mltCoeff_eq_natMultinomial (m : X →₀ ℕ) :
    mltCoeff m = Nat.multinomial m.support m := by
  have hspec := Nat.multinomial_spec m.support m
  have hsum : ∑ x ∈ m.support, m x = mltSize m := rfl
  rw [hsum, ← mltFact_def] at hspec
  rw [mltCoeff_def, ← hspec, Nat.mul_div_cancel_left _ (mltFact_pos m)]

theorem mltCoeff_eq_natMultinomial_of_subset {s : Finset X} {m : X →₀ ℕ} (hs : m.support ⊆ s) :
    mltCoeff m = Nat.multinomial s m := by
  have hspec := Nat.multinomial_spec s m
  have hsum : ∑ x ∈ s, m x = mltSize m := by
    rw [mltSize_def, Finsupp.sum]
    exact (Finset.sum_subset hs fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx).symm
  rw [hsum, ← mltFact_eq_prod_of_subset hs] at hspec
  rw [mltCoeff_def, ← hspec, Nat.mul_div_cancel_left _ (mltFact_pos m)]

theorem mltCoeff_mul_mltFact (m : X →₀ ℕ) : mltCoeff m * mltFact m = (mltSize m)! := by
  rw [mltCoeff_eq_natMultinomial, mltFact_def, mul_comm]
  exact Nat.multinomial_spec m.support m

theorem mltCoeff_pos (m : X →₀ ℕ) : 0 < mltCoeff m := by
  rw [mltCoeff_eq_natMultinomial]
  exact Nat.multinomial_pos _ _

theorem mltCoeff_cast_eq_div (m : X →₀ ℕ) :
    (mltCoeff m : ℝ) = ((mltSize m)! : ℝ) / (mltFact m : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (mltFact_ne_zero m))]
  exact_mod_cast mltCoeff_mul_mltFact m

theorem mltCoeff_cast_eq_multinomialCoeff [Fintype X] (m : X →₀ ℕ) :
    (mltCoeff m : ℝ) = multinomialCoeff X (fun x ↦ m x) := by
  rw [mltCoeff_cast_eq_div, multinomialCoeff_def, mltSize_eq_sum_fintype, mltFact_eq_prod_fintype]
  simp

/-- Bounded-size sub-multiset relation `φ ≤_K ψ` iff `φ ≤ ψ` and `‖φ‖ = K`
(`MltNumberDef` item 3). -/
def MltLeK (K : ℕ) (m ψ : X →₀ ℕ) : Prop :=
  m ≤ ψ ∧ mltSize m = K

@[simp]
theorem mltLeK_iff (K : ℕ) (m ψ : X →₀ ℕ) : MltLeK K m ψ ↔ m ≤ ψ ∧ mltSize m = K := Iff.rfl

/-- Multiset binomial coefficient `choose(ψ, φ) = ∏ x, choose(ψ(x), φ(x))`
(`MltNumberDef` item 5). -/
def mltChoose (ψ m : X →₀ ℕ) : ℕ :=
  ∏ x ∈ ψ.support, (ψ x).choose (m x)

theorem mltChoose_def (ψ m : X →₀ ℕ) : mltChoose ψ m = ∏ x ∈ ψ.support, (ψ x).choose (m x) := (rfl)

theorem mltChoose_eq_prod_of_subset {s : Finset X} {ψ m : X →₀ ℕ} (hψ : ψ.support ⊆ s)
    (hm : m ≤ ψ) : mltChoose ψ m = ∏ x ∈ s, (ψ x).choose (m x) := by
  rw [mltChoose_def]
  refine Finset.prod_subset hψ fun x _ hx ↦ ?_
  have hψ0 : ψ x = 0 := Finsupp.notMem_support_iff.mp hx
  have hm0 : m x = 0 := Nat.eq_zero_of_le_zero (hψ0 ▸ hm x)
  simp [hψ0, hm0]

theorem mltChoose_eq_prod_fintype [Fintype X] {ψ m : X →₀ ℕ} (hm : m ≤ ψ) :
    mltChoose ψ m = ∏ x, (ψ x).choose (m x) :=
  mltChoose_eq_prod_of_subset (Finset.subset_univ _) hm

theorem mltChoose_mul_mltFact_of_le {ψ m : X →₀ ℕ} (h : m ≤ ψ) :
    mltChoose ψ m * (mltFact m * mltFact (ψ - m)) = mltFact ψ := by
  have hm_sub : m.support ⊆ ψ.support := Finsupp.support_mono h
  have hsub_sub : (ψ - m).support ⊆ ψ.support := Finsupp.support_mono tsub_le_self
  rw [mltChoose_def, mltFact_eq_prod_of_subset hm_sub, mltFact_eq_prod_of_subset hsub_sub,
    mltFact_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Finsupp.tsub_apply, ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial (h x)

theorem mltChoose_eq_div_of_le {ψ m : X →₀ ℕ} (h : m ≤ ψ) :
    mltChoose ψ m = mltFact ψ / (mltFact m * mltFact (ψ - m)) := by
  rw [← mltChoose_mul_mltFact_of_le h,
    Nat.mul_div_cancel _ (Nat.mul_pos (mltFact_pos m) (mltFact_pos (ψ - m)))]

theorem mltChoose_cast_eq_div_of_le {ψ m : X →₀ ℕ} (h : m ≤ ψ) :
    (mltChoose ψ m : ℝ) = (mltFact ψ : ℝ) / ((mltFact m : ℝ) * (mltFact (ψ - m) : ℝ)) := by
  have hden : (mltFact m : ℝ) * (mltFact (ψ - m) : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (mltFact_ne_zero m))
      (Nat.cast_ne_zero.mpr (mltFact_ne_zero (ψ - m)))
  rw [eq_div_iff hden]
  exact_mod_cast mltChoose_mul_mltFact_of_le h

theorem mltChoose_pos_of_le {ψ m : X →₀ ℕ} (h : m ≤ ψ) : 0 < mltChoose ψ m :=
  Finset.prod_pos fun x _ ↦ Nat.choose_pos (h x)

/-- The finite set of sub-multisets `φ ≤_K ψ` of fixed size `K` inside `ψ`. -/
def subMltFinset (ψ : X →₀ ℕ) (K : ℕ) : Finset (MltK X K) := by
  classical
  let f : {k // k ∈ ψ.support.piAntidiag K} → MltK X K := fun k ↦
    ⟨Finsupp.onFinset ψ.support (fun x ↦ if x ∈ ψ.support then k.1 x else 0) (fun x hx ↦ by
        by_contra hnot
        simp [hnot] at hx), by
      rw [mltSize_def, Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset
        (fun _ n ↦ n) (fun _ _ ↦ rfl)]
      have hsum : ∑ x ∈ ψ.support, (Finsupp.onFinset ψ.support
            (fun x ↦ if x ∈ ψ.support then k.1 x else 0) (fun x hx ↦ by
              by_contra hnot; simp [hnot] at hx)) x = ∑ x ∈ ψ.support, k.1 x :=
        Finset.sum_congr rfl fun x hx ↦ by simp only [Finsupp.onFinset_apply, hx, ↓reduceIte]
      rw [hsum]
      exact (Finset.mem_piAntidiag.mp k.2).1⟩
  have hf : Function.Injective f := by
    intro k₁ k₂ heq
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ ψ.support
    · have hval := congrArg (fun p : MltK X K ↦ p.1 x) heq
      simpa only [f, Finsupp.onFinset_apply, hx, ↓reduceIte] using hval
    · have h1 : k₁.1 x = 0 := by_contra fun hne ↦ hx ((Finset.mem_piAntidiag.mp k₁.2).2 x hne)
      have h2 : k₂.1 x = 0 := by_contra fun hne ↦ hx ((Finset.mem_piAntidiag.mp k₂.2).2 x hne)
      rw [h1, h2]
  exact ((ψ.support.piAntidiag K).attach.map ⟨f, hf⟩).filter fun m ↦ m.1 ≤ ψ

theorem mem_subMltFinset_iff (ψ : X →₀ ℕ) (K : ℕ) (m : MltK X K) :
    m ∈ subMltFinset ψ K ↔ m.1 ≤ ψ := by
  classical
  simp only [subMltFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_attach,
    true_and, Subtype.exists, and_iff_right_iff_imp]
  intro hle
  refine ⟨fun x ↦ m.1 x, Finset.mem_piAntidiag.mpr ?_, ?_⟩
  · refine ⟨?_, fun x hx ↦ by_contra fun hnot ↦
      hx (Nat.eq_zero_of_le_zero ((Finsupp.notMem_support_iff.mp hnot) ▸ hle x))⟩
    calc ∑ x ∈ ψ.support, m.1 x = mltSize m.1 := by
          rw [mltSize_def, Finsupp.sum]
          exact (Finset.sum_subset (Finsupp.support_mono hle) fun x _ hx ↦
            Finsupp.notMem_support_iff.mp hx).symm
      _ = K := m.2
  · apply Subtype.ext
    ext x
    change (if x ∈ ψ.support then m.1 x else 0) = m.1 x
    by_cases hx : x ∈ ψ.support
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      exact (Nat.eq_zero_of_le_zero ((Finsupp.notMem_support_iff.mp hx) ▸ hle x)).symm

/-- Multivariate Vandermonde identity: `∑_{φ ≤_K ψ} choose(ψ, φ) = choose(‖ψ‖, K)`. -/
theorem sum_mltChoose_eq_choose (ψ : X →₀ ℕ) (K : ℕ) :
    ∑ m ∈ subMltFinset ψ K, mltChoose ψ m.1 = (mltSize ψ).choose K := by
  classical
  rw [mltSize_def, Finsupp.sum, ← Finset.sum_piAntidiag_prod_choose ψ.support ψ K]
  have hfilter : ∑ k ∈ ψ.support.piAntidiag K, ∏ x ∈ ψ.support, (ψ x).choose (k x) =
      ∑ k ∈ (ψ.support.piAntidiag K).filter (fun k ↦ ∀ x ∈ ψ.support, k x ≤ ψ x),
        ∏ x ∈ ψ.support, (ψ x).choose (k x) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot ↦ ?_
    simp only [Finset.mem_filter, not_and, not_forall, not_le] at hnot
    obtain ⟨x, hx, hgt⟩ := hnot (by assumption)
    exact Finset.prod_eq_zero hx (Nat.choose_eq_zero_of_lt hgt)
  rw [hfilter]
  refine Finset.sum_bij (fun m _ ↦ fun x ↦ m.1 x) ?_ ?_ ?_ ?_
  · intro m hm
    have hle : m.1 ≤ ψ := (mem_subMltFinset_iff ψ K m).mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun x hx ↦ ?_⟩, fun x _ ↦ hle x⟩
    · calc ∑ x ∈ ψ.support, m.1 x = mltSize m.1 := by
            rw [mltSize_def, Finsupp.sum]
            exact (Finset.sum_subset (Finsupp.support_mono hle) fun x _ hx ↦
              Finsupp.notMem_support_iff.mp hx).symm
        _ = K := m.2
    · exact by_contra fun hnot ↦
        hx (Nat.eq_zero_of_le_zero ((Finsupp.notMem_support_iff.mp hnot) ▸ hle x))
  · intro m₁ _ m₂ _ h
    apply Subtype.ext
    ext x
    exact congrFun h x
  · intro k hk
    obtain ⟨hk_pi, hk_le⟩ := Finset.mem_filter.mp hk
    obtain ⟨hsum, hzero⟩ := Finset.mem_piAntidiag.mp hk_pi
    let m : MltK X K := ⟨Finsupp.onFinset ψ.support k (fun x hx ↦ hzero x hx), by
      rw [mltSize_def, Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset
        (fun _ n ↦ n) (fun _ _ ↦ rfl)]
      exact hsum⟩
    refine ⟨m, (mem_subMltFinset_iff ψ K m).mpr fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ ψ.support
      · exact hk_le x hx
      · have hk0 : k x = 0 := by_contra fun hne ↦ hx (hzero x hne)
        simp [m, hk0]
    · ext x
      simp [m]
  · intro m _
    rfl

theorem sum_mltChoose_fintype [Fintype X] (ψ : X →₀ ℕ) (K : ℕ) :
    ∑ m : MltK X K, (if m.1 ≤ ψ then mltChoose ψ m.1 else 0) = (mltSize ψ).choose K := by
  classical
  rw [← Finset.sum_filter, ← sum_mltChoose_eq_choose ψ K]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp [mem_subMltFinset_iff]

/-- Multiset multichoose coefficient `((ψ, φ)) = ∏ x, choose(ψ(x) + φ(x) - 1, φ(x))`
(`MltNumberDef` item 6). -/
def mltMultichoose [Fintype X] (ψ m : X →₀ ℕ) : ℕ :=
  ∏ x, (ψ x + m x - 1).choose (m x)

theorem mltMultichoose_def [Fintype X] (ψ m : X →₀ ℕ) :
    mltMultichoose ψ m = ∏ x, (ψ x + m x - 1).choose (m x) := (rfl)

theorem mltMultichoose_pos [Fintype X] {ψ : X →₀ ℕ} (hψ : IsFullSupport ψ) (m : X →₀ ℕ) :
    0 < mltMultichoose ψ m :=
  Finset.prod_pos fun x _ ↦ Nat.choose_pos (by have := hψ x; omega)

theorem mltMultichoose_mul_mltFact [Fintype X] {ψ : X →₀ ℕ} (hψ : IsFullSupport ψ) (m : X →₀ ℕ) :
    mltMultichoose ψ m * (mltFact m * mltFact (ψ - onesMlt X)) =
      mltFact (ψ + m - onesMlt X) := by
  rw [mltMultichoose_def, mltFact_eq_prod_fintype, mltFact_eq_prod_fintype,
    mltFact_eq_prod_fintype, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hx : 1 ≤ ψ x := hψ x
  have hle : m x ≤ ψ x + m x - 1 := by omega
  have hsub : ψ x + m x - 1 - m x = ψ x - 1 := by omega
  simp only [Finsupp.tsub_apply, Finsupp.add_apply, onesMlt_apply]
  rw [← hsub, ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial hle

theorem mltMultichoose_eq_div [Fintype X] {ψ : X →₀ ℕ} (hψ : IsFullSupport ψ) (m : X →₀ ℕ) :
    mltMultichoose ψ m =
      mltFact (ψ + m - onesMlt X) / (mltFact m * mltFact (ψ - onesMlt X)) := by
  rw [← mltMultichoose_mul_mltFact hψ m,
    Nat.mul_div_cancel _ (Nat.mul_pos (mltFact_pos m) (mltFact_pos (ψ - onesMlt X)))]

theorem mltMultichoose_cast_eq_div [Fintype X] {ψ : X →₀ ℕ} (hψ : IsFullSupport ψ) (m : X →₀ ℕ) :
    (mltMultichoose ψ m : ℝ) =
      (mltFact (ψ + m - onesMlt X) : ℝ) / ((mltFact m : ℝ) * (mltFact (ψ - onesMlt X) : ℝ)) := by
  have hden : (mltFact m : ℝ) * (mltFact (ψ - onesMlt X) : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (mltFact_ne_zero m))
      (Nat.cast_ne_zero.mpr (mltFact_ne_zero (ψ - onesMlt X)))
  rw [eq_div_iff hden]
  exact_mod_cast mltMultichoose_mul_mltFact hψ m

@[simp]
theorem mltMultichoose_onesMlt [Fintype X] (m : X →₀ ℕ) :
    mltMultichoose (onesMlt X) m = 1 := by
  rw [mltMultichoose_def]
  refine Finset.prod_eq_one fun x _ ↦ ?_
  simp

/-- Sum of multiset multichoose coefficients over `M[K](X)` equals `choose(‖ψ‖ + K - 1, K)`. -/
theorem sum_mltMultichoose_eq_choose [Fintype X] [Nonempty X] {ψ : X →₀ ℕ}
    (hψ : IsFullSupport ψ) (K : ℕ) :
    ∑ m : MltK X K, mltMultichoose ψ m.1 = (mltSize ψ + K - 1).choose K := by
  classical
  have hL : 1 ≤ mltSize ψ :=
    (Fintype.card_pos (α := X)).trans_le (card_le_mltSize_of_isFullSupport hψ)
  have hterm : ∀ m : MltK X K,
      ((mltMultichoose ψ m.1 : ℝ) / (((mltSize ψ + K - 1).choose K : ℕ) : ℝ)) =
        ((mltSize ψ - 1)! : ℝ) / (mltFact (ψ - onesMlt X) : ℝ) *
          simplexIntegral X (fun r ↦ eval r (multinomialPoly X (fun x ↦ m.1 x)) *
            ∏ x, r x ^ (ψ x - 1)) := by
    intro m
    have hfun : (fun r : X → ℝ ↦ eval r (multinomialPoly X (fun x ↦ m.1 x)) *
        ∏ x, r x ^ (ψ x - 1)) =
        fun r ↦ (mltCoeff m.1 : ℝ) * ∏ x, r x ^ (m.1 x + (ψ x - 1)) := by
      ext r
      rw [eval_multinomialPoly, ← mltCoeff_cast_eq_multinomialCoeff, mul_assoc,
        ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun x _ ↦ (pow_add _ _ _).symm
    rw [hfun, simplexIntegral_def, integral_const_mul,
      ← simplexIntegral_def (f := fun r ↦ ∏ x, r x ^ (m.1 x + (ψ x - 1))), simplexIntegral_pow]
    have hsum_exp : ∑ x, (m.1 x + (ψ x - 1)) + Fintype.card X - 1 = mltSize ψ + K - 1 := by
      have h1 : ∑ x, (ψ x - 1) + Fintype.card X = mltSize ψ := by
        rw [mltSize_eq_sum_fintype, ← Finset.card_univ, Finset.card_eq_sum_ones,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hψ x)
      rw [Finset.sum_add_distrib, ← mltSize_eq_sum_fintype, m.2]
      omega
    have hprod_fact : (∏ x, (((m.1 x + (ψ x - 1))! : ℕ) : ℝ)) =
        (mltFact (ψ + m.1 - onesMlt X) : ℝ) := by
      rw [mltFact_eq_prod_fintype, Nat.cast_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hx := hψ x
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, onesMlt_apply]
      congr 2
      omega
    rw [hsum_exp, hprod_fact, mltCoeff_cast_eq_div, m.2, mltMultichoose_cast_eq_div hψ]
    have hch : (((mltSize ψ + K - 1).choose K : ℕ) : ℝ) *
        ((K ! : ℝ) * ((mltSize ψ - 1)! : ℝ)) = (((mltSize ψ + K - 1)! : ℕ) : ℝ) := by
      have hle : K ≤ mltSize ψ + K - 1 := by omega
      have hsub : mltSize ψ + K - 1 - K = mltSize ψ - 1 := by omega
      exact_mod_cast (by
        rw [← hsub, ← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hle :
          (mltSize ψ + K - 1).choose K * (K ! * (mltSize ψ - 1)!) = (mltSize ψ + K - 1)!)
    have hch_ne : (((mltSize ψ + K - 1).choose K : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hK_ne : (K ! : ℝ) ≠ 0 := by positivity
    have hL1_ne : ((mltSize ψ - 1)! : ℝ) ≠ 0 := by positivity
    have hLK_ne : (((mltSize ψ + K - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    have hf1 : (mltFact m.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero m.1)
    have hf2 : (mltFact (ψ - onesMlt X) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero _)
    have hch_eq : (((mltSize ψ + K - 1).choose K : ℕ) : ℝ) =
        (((mltSize ψ + K - 1)! : ℕ) : ℝ) / ((K ! : ℝ) * ((mltSize ψ - 1)! : ℝ)) :=
      eq_div_iff (mul_ne_zero hK_ne hL1_ne) |>.mpr hch
    rw [hch_eq]
    field_simp [hK_ne, hL1_ne, hLK_ne, hf1, hf2]
  have hsum_real : ∑ m : MltK X K,
      ((mltMultichoose ψ m.1 : ℝ) / (((mltSize ψ + K - 1).choose K : ℕ) : ℝ)) = 1 := by
    simp_rw [hterm, ← Finset.mul_sum]
    have hint : ∀ m : MltK X K,
        Integrable (fun p : EuclideanSpace ℝ X ↦
          eval (fun x ↦ p x) (multinomialPoly X (fun x ↦ m.1 x)) * ∏ x, p x ^ (ψ x - 1))
          (simplexRefMeasure X) := fun m ↦
      (SimplexHomogPoly.integrable_eval_simplexRefMeasure
        (multinomialPoly X (fun x ↦ m.1 x) * monomialPoly X (fun x ↦ ψ x - 1))).congr
        (Filter.Eventually.of_forall fun p ↦ by simp)
    have hsum_int : ∑ m : MltK X K,
        simplexIntegral X (fun r ↦ eval r (multinomialPoly X (fun x ↦ m.1 x)) *
          ∏ x, r x ^ (ψ x - 1)) =
        simplexIntegral X (fun r ↦ ∏ x, r x ^ (ψ x - 1)) := by
      simp_rw [simplexIntegral_def]
      rw [← integral_finsetSum _ fun m _ ↦ hint m]
      refine integral_congr_ae ?_
      filter_upwards [ae_openSimplex_simplexRefMeasure X] with p ⟨_, hp1⟩
      rw [← Finset.sum_mul]
      have h1 : ∑ m : MltK X K, eval p (multinomialPoly X (fun x ↦ m.1 x)) = 1 := by
        rw [← sum_multinomialPoly_eval_eq_one K hp1]
        refine Finset.sum_bij (fun (m : MltK X K) _ ↦ fun x ↦ m.1 x) ?_ ?_ ?_ ?_
        · intro m _
          exact Finset.mem_piAntidiag.mpr ⟨by simpa [mltSize_eq_sum_fintype] using m.2,
            fun _ _ ↦ Finset.mem_univ _⟩
        · intro m₁ _ m₂ _ h
          apply Subtype.ext
          ext x
          exact congrFun h x
        · intro k hk
          refine ⟨(mltKEquivPiAntidiag X K).symm ⟨k, (Finset.mem_piAntidiag.mp hk).1⟩,
            Finset.mem_univ _, ?_⟩
          ext x
          simp
        · intro _ _; rfl
      rw [h1, one_mul]
    rw [hsum_int, simplexIntegral_pow]
    have hsum_exp : ∑ x, (ψ x - 1) + Fintype.card X - 1 = mltSize ψ - 1 := by
      have h1 : ∑ x, (ψ x - 1) + Fintype.card X = mltSize ψ := by
        rw [mltSize_eq_sum_fintype, ← Finset.card_univ, Finset.card_eq_sum_ones,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hψ x)
      omega
    have hprod : (∏ x, (((ψ x - 1)! : ℕ) : ℝ)) = (mltFact (ψ - onesMlt X) : ℝ) := by
      rw [mltFact_eq_prod_fintype, Nat.cast_prod]
      simp [Finsupp.tsub_apply, onesMlt_apply]
    rw [hsum_exp, hprod]
    have hL1_ne : ((mltSize ψ - 1)! : ℝ) ≠ 0 := by positivity
    have hf2 : (mltFact (ψ - onesMlt X) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero _)
    field_simp [hL1_ne, hf2]
  rw [← Finset.sum_div] at hsum_real
  have hch_ne : (((mltSize ψ + K - 1).choose K : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcast : ((∑ m : MltK X K, mltMultichoose ψ m.1 : ℕ) : ℝ) =
      (((mltSize ψ + K - 1).choose K : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact (div_eq_one_iff_eq hch_ne).mp hsum_real
  exact_mod_cast hcast

/-- Cardinality of `M[K](X)` for a finite nonempty set `X`: `|M[K](X)| = choose(|X| + K - 1, K)`. -/
theorem card_mltK (X : Type*) [Fintype X] [Nonempty X] (K : ℕ) :
    Fintype.card (MltK X K) = (Fintype.card X + K - 1).choose K := by
  have h := sum_mltMultichoose_eq_choose (isFullSupport_onesMlt X) K
  simpa [mltSize_onesMlt] using h

end MultisetCombinatorics

/-! ### Kleisli operations on discrete distributions `Convexity.StdSimplex ℝ X` -/

section DiscreteDistributionOps

variable {X Y Z : Type*}

/-- Kleisli bind `c ≪ ω` on discrete probability distributions `StdSimplex ℝ X`. -/
def dstBind (ω : StdSimplex ℝ X) (c : X → StdSimplex ℝ Y) : StdSimplex ℝ Y :=
  (ω.map c).join

theorem dstBind_def (ω : StdSimplex ℝ X) (c : X → StdSimplex ℝ Y) :
    dstBind ω c = (ω.map c).join := (rfl)

@[simp]
theorem toSignedDist_dstBind (ω : StdSimplex ℝ X) (c : X → StdSimplex ℝ Y) :
    (dstBind ω c).toSignedDist = ω.toSignedDist.bind fun x ↦ (c x).toSignedDist := by
  rw [dstBind_def, toSignedDist_join, toSignedDist_map, ← SignedDist.map_comp,
    SignedDist.join_def, SignedDist.bind_map]
  rfl

theorem dstBind_weights_apply (ω : StdSimplex ℝ X) (c : X → StdSimplex ℝ Y) (y : Y) :
    (dstBind ω c).weights y = ω.weights.sum fun x r ↦ r * (c x).weights y := by
  have h := congrArg (fun σ : SignedDist ℝ Y ↦ σ y) (toSignedDist_dstBind ω c)
  have hw : ω.toSignedDist.weights = ω.weights :=
    Finsupp.ext fun x ↦ toSignedDist_apply ω x
  rw [toSignedDist_apply, SignedDist.bind_apply, hw] at h
  simpa only [toSignedDist_apply] using h

theorem dstBind_weights_apply_fintype [Fintype X] (ω : StdSimplex ℝ X) (c : X → StdSimplex ℝ Y)
    (y : Y) : (dstBind ω c).weights y = ∑ x, ω.weights x * (c x).weights y := by
  rw [dstBind_weights_apply, Finsupp.sum_fintype _ _ (by simp)]

@[simp]
theorem single_dstBind (x : X) (c : X → StdSimplex ℝ Y) :
    dstBind (StdSimplex.single x) c = c x := by
  apply toSignedDist_injective
  simp

@[simp]
theorem dstBind_single (ω : StdSimplex ℝ X) :
    dstBind ω StdSimplex.single = ω := by
  apply toSignedDist_injective
  simp [toSignedDist_single]

theorem dstBind_assoc (ω : StdSimplex ℝ X) (c : X → StdSimplex ℝ Y) (d : Y → StdSimplex ℝ Z) :
    dstBind (dstBind ω c) d = dstBind ω fun x ↦ dstBind (c x) d := by
  apply toSignedDist_injective
  simp [SignedDist.bind_assoc]

/-- Kleisli composition `d ⊙ c` of discrete probability channels `c : X → D(Y)` and
`d : Y → D(Z)`. -/
def dstKleisliComp (d : Y → StdSimplex ℝ Z) (c : X → StdSimplex ℝ Y) (x : X) :
    StdSimplex ℝ Z :=
  dstBind (c x) d

@[simp]
theorem dstKleisliComp_apply (d : Y → StdSimplex ℝ Z) (c : X → StdSimplex ℝ Y) (x : X) :
    dstKleisliComp d c x = dstBind (c x) d := (rfl)

theorem toSignedDist_dstKleisliComp (d : Y → StdSimplex ℝ Z) (c : X → StdSimplex ℝ Y) (x : X) :
    (dstKleisliComp d c x).toSignedDist =
      SignedDist.kleisliComp (fun y ↦ (d y).toSignedDist) (fun x' ↦ (c x').toSignedDist) x := by
  simp [SignedDist.kleisliComp_apply]

/-- Parallel (tensor) product `ω ⊗ ρ` of discrete probability distributions. -/
def dstProd (ω : StdSimplex ℝ X) (ρ : StdSimplex ℝ Y) : StdSimplex ℝ (X × Y) :=
  dstBind ω fun x ↦ ρ.map fun y ↦ (x, y)

@[simp]
theorem toSignedDist_dstProd (ω : StdSimplex ℝ X) (ρ : StdSimplex ℝ Y) :
    (dstProd ω ρ).toSignedDist = ω.toSignedDist.prod ρ.toSignedDist := by
  classical
  ext ⟨x, y⟩
  rw [dstProd, toSignedDist_dstBind, SignedDist.prod_apply, SignedDist.bind_apply]
  have hterm :
      ∀ x' : X, ω.toSignedDist.weights x' *
          ((ρ.map fun y' ↦ (x', y')).toSignedDist (x, y)) =
      if x' = x then ω.toSignedDist.weights x * ρ.toSignedDist.weights y else 0 := by
    intro x'
    rw [toSignedDist_map, SignedDist.map_eq_bind_single, SignedDist.bind_apply]
    by_cases hx : x' = x
    · subst hx
      rw [ite_eq_left rfl]
      congr 1
      rw [Finsupp.sum_eq_single y]
      · simp
      · intro y' _ hne
        simp [SignedDist.single_apply, hne]
      · intro _
        simp
    · rw [ite_eq_right hx]
      have h0 : (ρ.toSignedDist.weights.sum fun y' r' ↦
          r' * SignedDist.single (R := ℝ) (x', y') (x, y)) = 0 := by
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        have hne : (x', y') ≠ (x, y) := fun h ↦ hx (congrArg Prod.fst h)
        simp [SignedDist.single_apply, hne]
      rw [h0, mul_zero]
  simp only [Finsupp.sum]
  rw [Finset.sum_congr rfl fun x' _ ↦ hterm x']
  by_cases hxmem : x ∈ ω.toSignedDist.weights.support
  · rw [Finset.sum_ite_eq' _ x, ite_eq_left hxmem]
    rfl
  · rw [Finset.sum_ite_eq' _ x, ite_eq_right hxmem]
    have hx0 : ω.toSignedDist x = 0 := Finsupp.notMem_support_iff.mp hxmem
    rw [hx0, zero_mul]

@[simp]
theorem dstProd_weights_apply (ω : StdSimplex ℝ X) (ρ : StdSimplex ℝ Y) (p : X × Y) :
    (dstProd ω ρ).weights p = ω.weights p.1 * ρ.weights p.2 := by
  rcases p with ⟨x, y⟩
  have h := congrArg (fun σ : SignedDist ℝ (X × Y) ↦ σ (x, y)) (toSignedDist_dstProd ω ρ)
  rw [toSignedDist_apply, SignedDist.prod_apply, toSignedDist_apply, toSignedDist_apply] at h
  exact h

/-- Uniform discrete probability distribution on a finite nonempty set `X`. -/
def uniformDst (X : Type*) [Fintype X] [Nonempty X] : StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card X : ℝ)⁻¹
  nonneg := fun _ ↦ by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

@[simp]
theorem uniformDst_weights_apply (X : Type*) [Fintype X] [Nonempty X] (x : X) :
    (uniformDst X).weights x = (Fintype.card X : ℝ)⁻¹ := by
  simp [uniformDst]

@[simp]
theorem toSignedDist_uniformDst (X : Type*) [Fintype X] [Nonempty X] :
    (uniformDst X).toSignedDist = SignedDist.uniform ℝ X := by
  ext x
  simp [SignedDist.uniform_apply, toSignedDist_apply]

/-- Full-support predicate `ω ∈ D_fs(X)` for discrete distributions on `X`. -/
def IsFullSupportDst (ω : StdSimplex ℝ X) : Prop :=
  ∀ x, 0 < ω.weights x

@[simp]
theorem isFullSupportDst_iff (ω : StdSimplex ℝ X) :
    IsFullSupportDst ω ↔ ∀ x, 0 < ω.weights x := Iff.rfl

end DiscreteDistributionOps

end Papers.arxiv_2312_12453
