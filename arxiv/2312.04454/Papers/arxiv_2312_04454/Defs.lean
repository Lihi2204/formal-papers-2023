module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Analysis.Fourier.BoundedComplexity
public import PaperLib.Analysis.Polynomial.Flat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions for Reciprocal Littlewood Polynomials

Core definitions, zero-counting functions, oscillation predicates, and reciprocal-to-cosine
identities for Benjamin Bedert, *"On the zeros of reciprocal Littlewood polynomials"*
(`arXiv:2312.04454v1`).

## Main declarations

- `isZeroIndexedLittlewood` / `IsReciprocalLittlewood`: Littlewood polynomials of degree `N` with
  coefficients in `{±1}` and self-reciprocal symmetry `P.reverse = P`.
- `unimodularZeroCount` / `minReciprocalLittlewoodZeros`: unimodular root count `Z(P)` and minimum
  unimodular zero count `Z_{\mathcal{L}}(N)`.
- `isCosineLittlewood` / `trigZeroCount` / `cosineLittlewoodZeros`: cosine polynomials with
  coefficients in `{±1}` and minimum root count `Z_{\{\pm 1\}}(N)` on `[0, 2\pi]`.
- `OscillatesOn`: alternating attainment between `C₁` and `C₂` on `[a, b]` and its IVT root bound.
- `evenHalfPoly` / `oddHalfPoly`: associated half-degree polynomials `Q_{N/2}` and `Q_N`,
  trigonometric evaluation identities, and unimodular-to-interval root-count bounds.
- `evenReciprocalOfCosine`: embedding of a cosine Littlewood polynomial into an even-degree
  self-reciprocal polynomial with `{±1}` off-middle coefficients.

## Source correspondence

- `main.tex:65-87, 104-126`: definitions of `\mathcal{L}_N`, reciprocal polynomials, `Z(P)`,
  `Z_{\mathcal{L}}(N)`, `Z_{\{\pm 1\}}(N)`.
- `main.tex:141-165, 372`: equations `(4)`–`(9)` relating reciprocal polynomials and cosine sums.
- `main.tex:345`: definition of oscillation between `C_1` and `C_2` at least `C` times.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma encard_biUnion_finset_le {ι α : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).encard ≤ ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (encard_union_le _ _) (add_le_add_right ih _)

@[expose] public section

/-- A complex polynomial `P` is a zero-indexed Littlewood polynomial of degree `N` if
`P.natDegree = N` and every coefficient `P.coeff n` for `0 ≤ n ≤ N` lies in `{1, -1}`. -/
def isZeroIndexedLittlewood (N : ℕ) (P : ℂ[X]) : Prop :=
  P.natDegree = N ∧ ∀ n ≤ N, P.coeff n = 1 ∨ P.coeff n = -1

theorem isZeroIndexedLittlewood_def (N : ℕ) (P : ℂ[X]) :
    isZeroIndexedLittlewood N P ↔
      P.natDegree = N ∧ ∀ n ≤ N, P.coeff n = 1 ∨ P.coeff n = -1 :=
  Iff.rfl

@[simp]
theorem isZeroIndexedLittlewood_iff (N : ℕ) (P : ℂ[X]) :
    isZeroIndexedLittlewood N P ↔
      P.natDegree = N ∧ ∀ n ≤ N, P.coeff n = 1 ∨ P.coeff n = -1 :=
  Iff.rfl

/-- Bridge between zero-indexed Littlewood polynomials of degree `N` and
`Polynomial.IsLittlewoodPoly` on `Finset.Icc 1 (N + 1)` via multiplication by `X`. -/
theorem isZeroIndexedLittlewood_iff_isLittlewoodPoly_mul_X (N : ℕ) (P : ℂ[X]) :
    isZeroIndexedLittlewood N P ↔ (P * X).IsLittlewoodPoly (N + 1) := by
  rw [isZeroIndexedLittlewood_iff, Polynomial.isLittlewoodPoly_iff]
  constructor
  · rintro ⟨hdeg, hcoeff⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases k with _ | m
      · omega
      · rw [coeff_mul_X]
        exact hcoeff m (by omega)
    · intro k hk
      rcases k with _ | m
      · simp
      · rw [coeff_mul_X]
        apply coeff_eq_zero_of_natDegree_lt
        omega
  · rintro ⟨hmem, hzero⟩
    have hcoeff : ∀ n ≤ N, P.coeff n = 1 ∨ P.coeff n = -1 := by
      intro n hn
      have h1 := hmem (n + 1) ⟨by omega, by omega⟩
      rwa [coeff_mul_X] at h1
    refine ⟨le_antisymm ?_ ?_, hcoeff⟩
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have h0 := hzero (m + 1) (by omega)
      rwa [coeff_mul_X] at h0
    · apply le_natDegree_of_ne_zero
      rcases hcoeff N le_rfl with h1 | h1 <;> simp [h1]

/-- A complex polynomial `P` is a reciprocal Littlewood polynomial of degree `N` if it is a
zero-indexed Littlewood polynomial of degree `N` and is self-reciprocal (`P.reverse = P`). -/
def IsReciprocalLittlewood (N : ℕ) (P : ℂ[X]) : Prop :=
  isZeroIndexedLittlewood N P ∧ P.IsSelfReciprocal

theorem isReciprocalLittlewood_def (N : ℕ) (P : ℂ[X]) :
    IsReciprocalLittlewood N P ↔ isZeroIndexedLittlewood N P ∧ P.IsSelfReciprocal :=
  Iff.rfl

@[simp]
theorem isReciprocalLittlewood_iff (N : ℕ) (P : ℂ[X]) :
    IsReciprocalLittlewood N P ↔ isZeroIndexedLittlewood N P ∧ P.IsSelfReciprocal :=
  Iff.rfl

/-- Coefficient characterization of reciprocal Littlewood polynomials of degree `N`:
`P.natDegree = N`, `P.coeff n ∈ {1, -1}` for `n ≤ N`, and `P.coeff j = P.coeff (N - j)`. -/
theorem isReciprocalLittlewood_iff_coeff (N : ℕ) (P : ℂ[X]) :
    IsReciprocalLittlewood N P ↔
      P.natDegree = N ∧ (∀ n ≤ N, P.coeff n = 1 ∨ P.coeff n = -1) ∧
        ∀ j ≤ N, P.coeff j = P.coeff (N - j) := by
  rw [isReciprocalLittlewood_iff, isZeroIndexedLittlewood_iff,
    Polynomial.isSelfReciprocal_iff_coeff]
  constructor
  · rintro ⟨⟨hdeg, hcoeff⟩, hrec⟩
    refine ⟨hdeg, hcoeff, fun j hj ↦ ?_⟩
    simpa [hdeg] using hrec j (by omega)
  · rintro ⟨hdeg, hcoeff, hrec⟩
    refine ⟨⟨hdeg, hcoeff⟩, fun j hj ↦ ?_⟩
    simpa [hdeg] using hrec j (by omega)

/-- The all-ones polynomial `∑ n ∈ range (N + 1), X ^ n` is a reciprocal Littlewood polynomial
of degree `N`. -/
theorem isReciprocalLittlewood_allOnes (N : ℕ) :
    IsReciprocalLittlewood N (∑ n ∈ Finset.range (N + 1), (X : ℂ[X]) ^ n) := by
  rw [isReciprocalLittlewood_iff_coeff]
  have hcoeff : ∀ k, (∑ n ∈ Finset.range (N + 1), (X : ℂ[X]) ^ n).coeff k =
      if k ≤ N then 1 else 0 := by
    intro k
    rw [coeff_finset_sum]
    simp only [coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        split_ifs <;> first | rfl | omega
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_range] at hb
      split_ifs <;> first | rfl | omega
  have hdeg : (∑ n ∈ Finset.range (N + 1), (X : ℂ[X]) ^ n).natDegree = N := by
    refine le_antisymm ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff]
      simp [show ¬k ≤ N by omega]
    · apply le_natDegree_of_ne_zero
      rw [hcoeff]
      simp
  refine ⟨hdeg, fun n hn ↦ Or.inl (by rw [hcoeff]; simp [hn]), fun j hj ↦ ?_⟩
  rw [hcoeff, hcoeff]
  simp [hj, show N - j ≤ N by omega]

/-- Number of unimodular zeros `Z(P) = |{z ∈ ℂ : ‖z‖ = 1 ∧ P.eval z = 0}|` in `ℕ∞`. -/
noncomputable def unimodularZeroCount (P : ℂ[X]) : ℕ∞ :=
  {z : ℂ | ‖z‖ = 1 ∧ P.eval z = 0}.encard

theorem unimodularZeroCount_def (P : ℂ[X]) :
    unimodularZeroCount P = {z : ℂ | ‖z‖ = 1 ∧ P.eval z = 0}.encard :=
  rfl

@[simp]
theorem unimodularZeroCount_apply (P : ℂ[X]) :
    unimodularZeroCount P = {z : ℂ | ‖z‖ = 1 ∧ P.eval z = 0}.encard :=
  rfl

/-- Any nonzero complex polynomial has finitely many unimodular roots,
so `unimodularZeroCount P ≠ ⊤`. -/
theorem unimodularZeroCount_ne_top {P : ℂ[X]} (hP : P ≠ 0) :
    unimodularZeroCount P ≠ ⊤ := by
  rw [unimodularZeroCount_apply, encard_ne_top_iff]
  refine (P.roots.toFinset.finite_toSet).subset ?_
  intro z hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
  exact hz.2

/-- Minimum number `Z_{\mathcal{L}}(N)` of unimodular zeros among all reciprocal Littlewood
polynomials of degree `N`. -/
noncomputable def minReciprocalLittlewoodZeros (N : ℕ) : ℕ∞ :=
  sInf {unimodularZeroCount P | (P : ℂ[X]) (_ : IsReciprocalLittlewood N P)}

theorem minReciprocalLittlewoodZeros_def (N : ℕ) :
    minReciprocalLittlewoodZeros N =
      sInf {unimodularZeroCount P | (P : ℂ[X]) (_ : IsReciprocalLittlewood N P)} :=
  rfl

theorem minReciprocalLittlewoodZeros_le {N : ℕ} {P : ℂ[X]} (hP : IsReciprocalLittlewood N P) :
    minReciprocalLittlewoodZeros N ≤ unimodularZeroCount P :=
  sInf_le ⟨P, hP, rfl⟩

theorem le_minReciprocalLittlewoodZeros {N : ℕ} {m : ℕ∞}
    (hm : ∀ P : ℂ[X], IsReciprocalLittlewood N P → m ≤ unimodularZeroCount P) :
    m ≤ minReciprocalLittlewoodZeros N := by
  refine le_sInf ?_
  rintro _ ⟨P, hP, rfl⟩
  exact hm P hP

/-- For every `N`, `minReciprocalLittlewoodZeros N` is finite (`≠ ⊤`). -/
theorem minReciprocalLittlewoodZeros_ne_top (N : ℕ) :
    minReciprocalLittlewoodZeros N ≠ ⊤ := by
  have hP := isReciprocalLittlewood_allOnes N
  have hne : (∑ n ∈ Finset.range (N + 1), (X : ℂ[X]) ^ n) ≠ 0 := by
    intro h0
    have hc := hP.1.2 0 (Nat.zero_le N)
    rw [h0, coeff_zero] at hc
    rcases hc with h1 | h1 <;> norm_num at h1
  exact ne_top_of_le_ne_top (unimodularZeroCount_ne_top hne) (minReciprocalLittlewoodZeros_le hP)

/-- Coefficient predicate for cosine Littlewood polynomials `∑_{n=0}^N A_n cos(n θ)` with
`A_n ∈ {1, -1}` for all `n ≤ N`. -/
def isCosineLittlewood (N : ℕ) (A : ℕ → ℤ) : Prop :=
  ∀ n ≤ N, A n = 1 ∨ A n = -1

theorem isCosineLittlewood_def (N : ℕ) (A : ℕ → ℤ) :
    isCosineLittlewood N A ↔ ∀ n ≤ N, A n = 1 ∨ A n = -1 :=
  Iff.rfl

@[simp]
theorem isCosineLittlewood_iff (N : ℕ) (A : ℕ → ℤ) :
    isCosineLittlewood N A ↔ ∀ n ≤ N, A n = 1 ∨ A n = -1 :=
  Iff.rfl

/-- Number of real zeros `Z(f)` of a function `f : ℝ → ℝ` in `[0, 2\pi]`, valued in `ℕ∞`. -/
noncomputable def trigZeroCount (f : ℝ → ℝ) : ℕ∞ :=
  {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | f θ = 0}.encard

theorem trigZeroCount_def (f : ℝ → ℝ) :
    trigZeroCount f = {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | f θ = 0}.encard :=
  rfl

@[simp]
theorem trigZeroCount_apply (f : ℝ → ℝ) :
    trigZeroCount f = {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | f θ = 0}.encard :=
  rfl

/-- Minimum number `Z_{\{\pm 1\}}(N)` of zeros in `[0, 2\pi]` of a cosine polynomial
`∑_{n=0}^N A_n cos(n θ)` with coefficients `A_n ∈ {1, -1}`. -/
noncomputable def cosineLittlewoodZeros (N : ℕ) : ℕ∞ :=
  sInf {trigZeroCount (Fourier.trigCosSinEval N A 0) | (A : ℕ → ℤ) (_ : isCosineLittlewood N A)}

theorem cosineLittlewoodZeros_def (N : ℕ) :
    cosineLittlewoodZeros N =
      sInf {trigZeroCount (Fourier.trigCosSinEval N A 0) |
        (A : ℕ → ℤ) (_ : isCosineLittlewood N A)} :=
  rfl

theorem cosineLittlewoodZeros_le {N : ℕ} {A : ℕ → ℤ} (hA : isCosineLittlewood N A) :
    cosineLittlewoodZeros N ≤ trigZeroCount (Fourier.trigCosSinEval N A 0) :=
  sInf_le ⟨A, hA, rfl⟩

theorem le_cosineLittlewoodZeros {N : ℕ} {m : ℕ∞}
    (hm : ∀ A : ℕ → ℤ, isCosineLittlewood N A → m ≤ trigZeroCount (Fourier.trigCosSinEval N A 0)) :
    m ≤ cosineLittlewoodZeros N := by
  refine le_sInf ?_
  rintro _ ⟨A, hA, rfl⟩
  exact hm A hA

/-- Predicate asserting that `f : ℝ → ℝ` oscillates between `C₁` and `C₂` at least `k` times on
`[a, b]`, i.e., there exist `θ_0 < θ_1 < ... < θ_{2k-1}` in `[a, b]` with `f(θ_{2j}) = C₁` and
`f(θ_{2j+1}) = C₂` for every `j < k`. -/
def OscillatesOn (f : ℝ → ℝ) (a b C₁ C₂ : ℝ) (k : ℕ) : Prop :=
  ∃ θ : Fin (2 * k) → ℝ, StrictMono θ ∧ (∀ i, θ i ∈ Set.Icc a b) ∧
    ∀ j : Fin k, f (θ ⟨2 * j, by omega⟩) = C₁ ∧ f (θ ⟨2 * j + 1, by omega⟩) = C₂

theorem oscillatesOn_def (f : ℝ → ℝ) (a b C₁ C₂ : ℝ) (k : ℕ) :
    OscillatesOn f a b C₁ C₂ k ↔
      ∃ θ : Fin (2 * k) → ℝ, StrictMono θ ∧ (∀ i, θ i ∈ Set.Icc a b) ∧
        ∀ j : Fin k, f (θ ⟨2 * j, by omega⟩) = C₁ ∧ f (θ ⟨2 * j + 1, by omega⟩) = C₂ :=
  Iff.rfl

@[simp]
theorem oscillatesOn_iff (f : ℝ → ℝ) (a b C₁ C₂ : ℝ) (k : ℕ) :
    OscillatesOn f a b C₁ C₂ k ↔
      ∃ θ : Fin (2 * k) → ℝ, StrictMono θ ∧ (∀ i, θ i ∈ Set.Icc a b) ∧
        ∀ j : Fin k, f (θ ⟨2 * j, by omega⟩) = C₁ ∧ f (θ ⟨2 * j + 1, by omega⟩) = C₂ :=
  Iff.rfl

/-- If `f` is continuous on `[a, b]` and oscillates between `C₁ < 0` and `C₂ > 0` at least `k ≥ 1`
times on `[a, b]`, then `f` has at least `2 * k - 1` distinct zeros in `[a, b]`. -/
theorem OscillatesOn.encard_roots_ge {f : ℝ → ℝ} {a b C₁ C₂ : ℝ} {k : ℕ}
    (hf : ContinuousOn f (Set.Icc a b)) (hC₁ : C₁ < 0) (hC₂ : 0 < C₂) (hk : 1 ≤ k)
    (hosc : OscillatesOn f a b C₁ C₂ k) :
    ((2 * k - 1 : ℕ) : ℕ∞) ≤ {x ∈ Set.Icc a b | f x = 0}.encard := by
  rcases hosc with ⟨θ, hmono, hmem, hval⟩
  have hex : ∀ i : Fin (2 * k - 1),
      ∃ x ∈ Set.Ioo (θ ⟨i, by omega⟩) (θ ⟨i + 1, by omega⟩), f x = 0 := by
    intro i
    have hlt : θ ⟨i, by omega⟩ < θ ⟨i + 1, by omega⟩ := hmono (by simp [Fin.lt_def])
    have hsub : Set.Icc (θ ⟨i, by omega⟩) (θ ⟨i + 1, by omega⟩) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hmem ⟨i, by omega⟩).1 (hmem ⟨i + 1, by omega⟩).2
    rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj_lt : j < k := by omega
      have hidx0 : (⟨i, by omega⟩ : Fin (2 * k)) = ⟨2 * j, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hidx1 : (⟨i + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * j + 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have h0 : f (θ ⟨i, by omega⟩) = C₁ := hidx0 ▸ (hval ⟨j, hj_lt⟩).1
      have h1 : f (θ ⟨i + 1, by omega⟩) = C₂ := hidx1 ▸ (hval ⟨j, hj_lt⟩).2
      have h0mem : (0 : ℝ) ∈ Set.Ioo (f (θ ⟨i, by omega⟩)) (f (θ ⟨i + 1, by omega⟩)) := by
        rw [h0, h1]
        exact ⟨hC₁, hC₂⟩
      rcases intermediate_value_Ioo hlt.le (hf.mono hsub) h0mem with ⟨x, hxIoo, hfx⟩
      exact ⟨x, hxIoo, hfx⟩
    · have hj_lt : j < k := by omega
      have hidx0 : (⟨i, by omega⟩ : Fin (2 * k)) = ⟨2 * j + 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hidx1 : (⟨i + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * (j + 1), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have h0 : f (θ ⟨i, by omega⟩) = C₂ := hidx0 ▸ (hval ⟨j, hj_lt⟩).2
      have h1 : f (θ ⟨i + 1, by omega⟩) = C₁ := hidx1 ▸ (hval ⟨j + 1, by omega⟩).1
      have h0mem : (0 : ℝ) ∈ Set.Ioo (f (θ ⟨i + 1, by omega⟩)) (f (θ ⟨i, by omega⟩)) := by
        rw [h0, h1]
        exact ⟨hC₁, hC₂⟩
      rcases intermediate_value_Ioo' hlt.le (hf.mono hsub) h0mem with ⟨x, hxIoo, hfx⟩
      exact ⟨x, hxIoo, hfx⟩
  choose x hxIoo hfx using hex
  have hinj : Function.Injective x := by
    intro i₁ i₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hxIoo i₁).2
      have h2 := (hxIoo i₂).1
      have h3 : θ ⟨i₁ + 1, by omega⟩ ≤ θ ⟨i₂, by omega⟩ :=
        hmono.monotone (by simp [Fin.le_def]; omega)
      linarith
    · have h1 := (hxIoo i₂).2
      have h2 := (hxIoo i₁).1
      have h3 : θ ⟨i₂ + 1, by omega⟩ ≤ θ ⟨i₁, by omega⟩ :=
        hmono.monotone (by simp [Fin.le_def]; omega)
      linarith
  have hsub : Set.range x ⊆ {y ∈ Set.Icc a b | f y = 0} := by
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨le_trans (hmem ⟨i, by omega⟩).1 (le_of_lt (hxIoo i).1),
      le_trans (le_of_lt (hxIoo i).2) (hmem ⟨i + 1, by omega⟩).2⟩, hfx i⟩
  calc
    ((2 * k - 1 : ℕ) : ℕ∞) = (Set.range x).encard := by
        rw [← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    _ ≤ {y ∈ Set.Icc a b | f y = 0}.encard := encard_mono hsub

/-- Half-degree polynomial `Q_{N/2}(z) = ∑_{n=0}^M P_{M+n} z^n` associated to an even-degree
reciprocal polynomial `P` of degree `2 * M`. -/
noncomputable def evenHalfPoly (M : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ n ∈ Finset.range (M + 1), C (P.coeff (M + n)) * X ^ n

theorem evenHalfPoly_def (M : ℕ) (P : ℂ[X]) :
    evenHalfPoly M P = ∑ n ∈ Finset.range (M + 1), C (P.coeff (M + n)) * X ^ n :=
  rfl

@[simp]
theorem coeff_evenHalfPoly (M : ℕ) (P : ℂ[X]) (n : ℕ) :
    (evenHalfPoly M P).coeff n = if n ≤ M then P.coeff (M + n) else 0 := by
  rw [evenHalfPoly_def, coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hk
      split_ifs <;> first | rfl | omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    split_ifs <;> first | rfl | omega

/-- Odd-frequency half-degree polynomial `Q_N(z) = ∑_{n=1}^{M+1} P_{M+n} z^{2n-1}` associated to an
odd-degree reciprocal polynomial `P` of degree `2 * M + 1`. -/
noncomputable def oddHalfPoly (M : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ n ∈ Finset.Icc 1 (M + 1), C (P.coeff (M + n)) * X ^ (2 * n - 1)

theorem oddHalfPoly_def (M : ℕ) (P : ℂ[X]) :
    oddHalfPoly M P = ∑ n ∈ Finset.Icc 1 (M + 1), C (P.coeff (M + n)) * X ^ (2 * n - 1) :=
  rfl

@[simp]
theorem coeff_oddHalfPoly (M : ℕ) (P : ℂ[X]) (k : ℕ) :
    (oddHalfPoly M P).coeff k =
      if Odd k ∧ k ≤ 2 * M + 1 then P.coeff (M + (k + 1) / 2) else 0 := by
  rw [oddHalfPoly_def, coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rcases hk with ⟨⟨m, rfl⟩, hle⟩
    rw [Finset.sum_eq_single (m + 1)]
    · have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp [h1, h2]
    · intro n _ hn
      split_ifs <;> first | rfl | omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hne : 2 * n - 1 ≠ k := by
      intro heq
      apply hk
      exact ⟨⟨n - 1, by omega⟩, by omega⟩
    split_ifs <;> first | rfl | omega

private lemma exp_add_exp_neg_eq_two_cos (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      (2 * Real.cos x : ℂ) := by
  have h1 : Complex.exp ((x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I (x : ℂ)
  have h2 : Complex.exp (-(x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    have hneg : -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg]
    simpa [mul_comm, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using
      Complex.exp_mul_I ((-x : ℝ) : ℂ)
  rw [h1, h2]
  push_cast
  ring

private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (2 * M + 1), f k =
      f M + ∑ n ∈ Finset.Icc 1 M, (f (M - n) + f (M + n)) := by
  induction M generalizing f with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, h2, Finset.sum_range_succ']
    have hih := ih (fun k ↦ f (k + 1))
    rw [hih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hshift : ∑ n ∈ Finset.Icc 1 m, (f (m - n + 1) + f (m + n + 1)) =
        ∑ n ∈ Finset.Icc 1 m, (f (m + 1 - n) + f (m + 1 + n)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
      have hsub : m - n + 1 = m + 1 - n := by omega
      have hadd : m + n + 1 = m + 1 + n := by omega
      rw [hsub, hadd]
    rw [hshift]
    have h0 : f 0 = f (m + 1 - (m + 1)) := by simp
    have htop : f (2 * m + 2) = f (m + 1 + (m + 1)) := by congr 1; omega
    rw [h0, htop]
    abel

private lemma sum_range_two_mul_add_two {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (2 * M + 2), f k =
      ∑ n ∈ Finset.Icc 1 (M + 1), (f (M + 1 - n) + f (M + n)) := by
  induction M generalizing f with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton]
  | succ m ih =>
    have h1 : 2 * (m + 1) + 2 = (2 * m + 3) + 1 := by omega
    have h2 : 2 * m + 3 = (2 * m + 2) + 1 := by omega
    rw [h1, Finset.sum_range_succ, h2, Finset.sum_range_succ']
    have hih := ih (fun k ↦ f (k + 1))
    rw [hih]
    have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hshift : ∑ n ∈ Finset.Icc 1 (m + 1), (f (m + 1 - n + 1) + f (m + n + 1)) =
        ∑ n ∈ Finset.Icc 1 (m + 1), (f (m + 2 - n) + f (m + 1 + n)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
      have hsub : m + 1 - n + 1 = m + 2 - n := by omega
      have hadd : m + n + 1 = m + 1 + n := by omega
      rw [hsub, hadd]
    rw [hshift]
    have h0 : f 0 = f (m + 2 - (m + 2)) := by simp
    have htop : f (2 * m + 3) = f (m + 1 + (m + 2)) := by congr 1; omega
    rw [h0, htop]
    abel

/-- Trigonometric expansion of a reciprocal polynomial `P` of even degree `2 * M`:
`P(e^{iθ}) e^{-i M θ} = P_M + 2 ∑_{n=1}^M P_{M+n} cos(n θ)`. -/
theorem reciprocal_eval_exp_even {M : ℕ} {P : ℂ[X]} (hdeg : P.natDegree = 2 * M)
    (hrec : P.IsSelfReciprocal) (θ : ℝ) :
    P.eval (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp (-(M : ℂ) * θ * Complex.I) =
      (P.coeff M : ℂ) +
        2 * ∑ n ∈ Finset.Icc 1 M, P.coeff (M + n) * (Real.cos (n * θ) : ℂ) := by
  have hcoeff_symm : ∀ n ≤ M, P.coeff (M - n) = P.coeff (M + n) := by
    intro n hn
    have h := hrec.coeff_natDegree_sub (k := M - n) (by omega)
    have hidx : P.natDegree - (M - n) = M + n := by omega
    rwa [hidx] at h
  rw [eval_eq_sum_range, hdeg, sum_range_two_mul_add_one]
  rw [add_mul, Finset.sum_mul]
  congr 1
  · rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp0 : (M : ℂ) * ((θ : ℂ) * Complex.I) + -(M : ℂ) * (θ : ℂ) * Complex.I = 0 := by ring
    rw [hexp0, Complex.exp_zero, mul_one]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [hcoeff_symm n hn.2]
    have hm_sub : Complex.exp ((θ : ℂ) * Complex.I) ^ (M - n) *
        Complex.exp (-(M : ℂ) * θ * Complex.I) =
        Complex.exp (-((n * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hcast : ((M - n : ℕ) : ℂ) = (M : ℂ) - (n : ℂ) := Nat.cast_sub hn.2
      rw [hcast]
      push_cast
      ring
    have hm_add : Complex.exp ((θ : ℂ) * Complex.I) ^ (M + n) *
        Complex.exp (-(M : ℂ) * θ * Complex.I) =
        Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (P.coeff (M + n) * Complex.exp ((θ : ℂ) * Complex.I) ^ (M - n) +
          P.coeff (M + n) * Complex.exp ((θ : ℂ) * Complex.I) ^ (M + n)) *
            Complex.exp (-(M : ℂ) * θ * Complex.I)
          = P.coeff (M + n) *
              (Complex.exp ((θ : ℂ) * Complex.I) ^ (M - n) *
                  Complex.exp (-(M : ℂ) * θ * Complex.I) +
                Complex.exp ((θ : ℂ) * Complex.I) ^ (M + n) *
                  Complex.exp (-(M : ℂ) * θ * Complex.I)) := by ring
      _ = P.coeff (M + n) * (Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-((n * θ : ℝ) : ℂ) * Complex.I)) := by
          rw [hm_sub, hm_add]
          ring
      _ = 2 * (P.coeff (M + n) * (Real.cos (n * θ) : ℂ)) := by
          rw [exp_add_exp_neg_eq_two_cos]
          ring

/-- Trigonometric expansion of a reciprocal polynomial `P` of odd degree `2 * M + 1`:
`P(e^{2iθ}) e^{-i (2M+1) θ} = 2 ∑_{n=1}^{M+1} P_{M+n} cos((2n-1) θ)`. -/
theorem reciprocal_eval_exp_odd {M : ℕ} {P : ℂ[X]} (hdeg : P.natDegree = 2 * M + 1)
    (hrec : P.IsSelfReciprocal) (θ : ℝ) :
    P.eval (Complex.exp (2 * (θ : ℂ) * Complex.I)) *
        Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) =
      2 * ∑ n ∈ Finset.Icc 1 (M + 1), P.coeff (M + n) * (Real.cos ((2 * n - 1 : ℕ) * θ) : ℂ) := by
  have hcoeff_symm : ∀ n ∈ Finset.Icc 1 (M + 1), P.coeff (M + 1 - n) = P.coeff (M + n) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h := hrec.coeff_natDegree_sub (k := M + 1 - n) (by omega)
    have hidx : P.natDegree - (M + 1 - n) = M + n := by omega
    rwa [hidx] at h
  rw [eval_eq_sum_range, hdeg, sum_range_two_mul_add_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hcoeff_symm n hn]
  rw [Finset.mem_Icc] at hn
  have hodd_cast : ((2 * n - 1 : ℕ) : ℂ) = 2 * (n : ℂ) - 1 := by
    have hle : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hm_sub : Complex.exp (2 * (θ : ℂ) * Complex.I) ^ (M + 1 - n) *
      Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) =
      Complex.exp (-((((2 * n - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hcast : ((M + 1 - n : ℕ) : ℂ) = (M : ℂ) + 1 - (n : ℂ) := by
      rw [Nat.cast_sub hn.2]
      push_cast
      ring
    rw [hcast]
    push_cast
    rw [hodd_cast]
    ring
  have hm_add : Complex.exp (2 * (θ : ℂ) * Complex.I) ^ (M + n) *
      Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) =
      Complex.exp (((((2 * n - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    rw [hodd_cast]
    ring
  calc
    (P.coeff (M + n) * Complex.exp (2 * (θ : ℂ) * Complex.I) ^ (M + 1 - n) +
        P.coeff (M + n) * Complex.exp (2 * (θ : ℂ) * Complex.I) ^ (M + n)) *
          Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I)
        = P.coeff (M + n) *
            (Complex.exp (2 * (θ : ℂ) * Complex.I) ^ (M + 1 - n) *
                Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) +
              Complex.exp (2 * (θ : ℂ) * Complex.I) ^ (M + n) *
                Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I)) := by ring
    _ = P.coeff (M + n) *
          (Complex.exp (((((2 * n - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-((((2 * n - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
        rw [hm_sub, hm_add]
        ring
    _ = 2 * (P.coeff (M + n) * (Real.cos ((2 * n - 1 : ℕ) * θ) : ℂ)) := by
        rw [exp_add_exp_neg_eq_two_cos]
        ring

/-- Even-degree relation between `P(e^{iθ})` and `Re(2 Q_{N/2}(e^{iθ}) - P_M)` when `P` has real
coefficients. -/
theorem evenHalfPoly_eval_exp {M : ℕ} {P : ℂ[X]} (hdeg : P.natDegree = 2 * M)
    (hrec : P.IsSelfReciprocal) (hreal : ∀ k, (P.coeff k).im = 0) (θ : ℝ) :
    P.eval (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((M : ℂ) * θ * Complex.I) *
        (((2 * (evenHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I)) -
          (P.coeff M : ℂ)).re : ℝ) : ℂ) := by
  have hre_eq : (2 * (evenHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I)) -
      (P.coeff M : ℂ)).re =
      (P.coeff M).re + 2 * ∑ n ∈ Finset.Icc 1 M, (P.coeff (M + n)).re * Real.cos (n * θ) := by
    rw [evenHalfPoly_def, eval_finset_sum]
    have hsplit : ∑ n ∈ Finset.range (M + 1),
        (C (P.coeff (M + n)) * X ^ n).eval (Complex.exp ((θ : ℂ) * Complex.I)) =
        P.coeff M + ∑ n ∈ Finset.Icc 1 M,
          P.coeff (M + n) * Complex.exp ((θ : ℂ) * Complex.I) ^ n := by
      rw [Finset.sum_range_succ']
      have hIcc : Finset.Icc 1 M = (Finset.range M).image (fun b ↦ b + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hx1, hx2⟩
          exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨b, hb, rfl⟩
          omega
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      simp [add_comm]
    rw [hsplit]
    have h2 : 2 * (P.coeff M + ∑ n ∈ Finset.Icc 1 M,
        P.coeff (M + n) * Complex.exp ((θ : ℂ) * Complex.I) ^ n) - P.coeff M =
        P.coeff M + 2 * ∑ n ∈ Finset.Icc 1 M,
          P.coeff (M + n) * Complex.exp ((θ : ℂ) * Complex.I) ^ n := by ring
    rw [h2, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.re_sum]
    congr 2
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    have hexp : ((n : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = (((n * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.mul_re, hreal (M + n), zero_mul, sub_zero]
    congr 1
    simpa [mul_comm] using Complex.exp_ofReal_mul_I_re (n * θ)
  have hcos_eq : P.eval (Complex.exp ((θ : ℂ) * Complex.I)) *
      Complex.exp (-(M : ℂ) * θ * Complex.I) =
      (((2 * (evenHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I)) -
        (P.coeff M : ℂ)).re : ℝ) : ℂ) := by
    rw [reciprocal_eval_exp_even hdeg hrec θ, hre_eq]
    push_cast
    have hcoeff_cast : ∀ k, ((P.coeff k).re : ℂ) = P.coeff k := by
      intro k
      apply Complex.ext <;> simp [hreal k]
    rw [hcoeff_cast M]
    congr 2
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hcoeff_cast (M + n)]
  calc
    P.eval (Complex.exp ((θ : ℂ) * Complex.I))
        = (P.eval (Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(M : ℂ) * θ * Complex.I)) *
              Complex.exp ((M : ℂ) * θ * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]
          have h0 : -(M : ℂ) * (θ : ℂ) * Complex.I + (M : ℂ) * (θ : ℂ) * Complex.I = 0 := by ring
          rw [h0, Complex.exp_zero, mul_one]
    _ = Complex.exp ((M : ℂ) * θ * Complex.I) *
          (((2 * (evenHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I)) -
            (P.coeff M : ℂ)).re : ℝ) : ℂ) := by
          rw [hcos_eq, mul_comm]

/-- Odd-degree relation between `P(e^{2iθ})` and `Re(Q_N(e^{iθ}))` when `P` has real
coefficients. -/
theorem oddHalfPoly_eval_exp {M : ℕ} {P : ℂ[X]} (hdeg : P.natDegree = 2 * M + 1)
    (hrec : P.IsSelfReciprocal) (hreal : ∀ k, (P.coeff k).im = 0) (θ : ℝ) :
    P.eval (Complex.exp (2 * (θ : ℂ) * Complex.I)) =
      2 * Complex.exp (((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) *
        ((((oddHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) := by
  have hre_eq : ((oddHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I))).re =
      ∑ n ∈ Finset.Icc 1 (M + 1), (P.coeff (M + n)).re * Real.cos ((2 * n - 1 : ℕ) * θ) := by
    rw [oddHalfPoly_def, eval_finset_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← Complex.exp_nat_mul]
    have hexp : ((2 * n - 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        ((((2 * n - 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.mul_re, hreal (M + n), zero_mul, sub_zero]
    congr 1
    simpa [mul_comm] using Complex.exp_ofReal_mul_I_re ((2 * n - 1 : ℕ) * θ)
  have hcos_eq : P.eval (Complex.exp (2 * (θ : ℂ) * Complex.I)) *
      Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) =
      2 * ((((oddHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) := by
    rw [reciprocal_eval_exp_odd hdeg hrec θ, hre_eq]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcoeff_cast : ((P.coeff (M + n)).re : ℂ) = P.coeff (M + n) := by
      apply Complex.ext <;> simp [hreal (M + n)]
    rw [hcoeff_cast]
  have hexp_cancel : Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) *
      Complex.exp (((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have h0 : -((2 * M + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I +
        ((2 * M + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  calc
    P.eval (Complex.exp (2 * (θ : ℂ) * Complex.I))
        = (P.eval (Complex.exp (2 * (θ : ℂ) * Complex.I)) *
            Complex.exp (-((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I)) *
              Complex.exp (((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) := by
          rw [mul_assoc (P.eval _), hexp_cancel, mul_one]
    _ = 2 * Complex.exp (((2 * M + 1 : ℕ) : ℂ) * θ * Complex.I) *
          ((((oddHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) := by
          rw [hcos_eq]
          ring

private lemma encard_preimage_le_two_mul {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (hf : ∀ y ∈ t, (s ∩ f ⁻¹' {y}).encard ≤ 2) (hmap : Set.MapsTo f s t) :
    s.encard ≤ 2 * t.encard := by
  have hunion : s = ⋃ y ∈ t, (s ∩ f ⁻¹' {y}) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨f x, hmap hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  rw [hunion]
  by_cases ht : t.Finite
  · have hfin : (⋃ y ∈ t, (s ∩ f ⁻¹' {y})) = ⋃ y ∈ ht.toFinset, (s ∩ f ⁻¹' {y}) := by
      simp
    rw [hfin]
    calc
      (⋃ y ∈ ht.toFinset, (s ∩ f ⁻¹' {y})).encard
          ≤ ∑ y ∈ ht.toFinset, (s ∩ f ⁻¹' {y}).encard :=
            encard_biUnion_finset_le ht.toFinset _
      _ ≤ ∑ _y ∈ ht.toFinset, (2 : ℕ∞) :=
          Finset.sum_le_sum fun y hy ↦ hf y (ht.mem_toFinset.mp hy)
      _ = 2 * t.encard := by
            rw [Finset.sum_const, nsmul_eq_mul, ht.encard_eq_coe_toFinset_card, mul_comm]
  · rw [Set.Infinite.encard_eq ht]
    simp

private lemma exp_I_injOn_Ico :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨k, hk⟩
  have hreal : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
      Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have hpi : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_num
    rw [hpi] at him
    linarith
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hneg | hpos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [h₁.1, h₂.2, Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      nlinarith [h₁.2, h₂.1, Real.pi_pos]
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hreal
  exact hreal

/-- If `P` is a real-coefficient reciprocal polynomial of even degree `2 * M` with at most `d`
unimodular roots, then `θ ↦ Re(2 Q_{N/2}(e^{iθ}) - P_M)` has at most `d + 1` roots in `[0, 2π]`. -/
theorem encard_re_evenHalfPoly_le_of_unimodularZeroCount_le {M d : ℕ} {P : ℂ[X]}
    (hdeg : P.natDegree = 2 * M) (hrec : P.IsSelfReciprocal) (hreal : ∀ k, (P.coeff k).im = 0)
    (hd : unimodularZeroCount P ≤ d) :
    trigZeroCount (fun θ ↦
      (2 * (evenHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I)) -
        (P.coeff M : ℂ)).re) ≤ d + 1 := by
  rw [trigZeroCount_apply]
  set S := {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
    (2 * (evenHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I)) -
      (P.coeff M : ℂ)).re = 0}
  have hsplit : S ⊆ (S ∩ Set.Ico 0 (2 * Real.pi)) ∪ {2 * Real.pi} := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1.2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨hθ, hθ.1.1, hlt⟩
  have hmap : Set.MapsTo (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      (S ∩ Set.Ico 0 (2 * Real.pi)) {z : ℂ | ‖z‖ = 1 ∧ P.eval z = 0} := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · simp
    · rw [evenHalfPoly_eval_exp hdeg hrec hreal θ, hθ.1.2]
      simp
  calc
    S.encard ≤ ((S ∩ Set.Ico 0 (2 * Real.pi)) ∪ {2 * Real.pi}).encard := encard_mono hsplit
    _ ≤ (S ∩ Set.Ico 0 (2 * Real.pi)).encard + ({2 * Real.pi} : Set ℝ).encard :=
        encard_union_le _ _
    _ ≤ {z : ℂ | ‖z‖ = 1 ∧ P.eval z = 0}.encard + 1 := by
        gcongr
        · exact (exp_I_injOn_Ico.mono Set.inter_subset_right).encard_image ▸
            encard_mono (hmap.image_subset)
        · simp
    _ ≤ (d : ℕ∞) + 1 := by
        rw [← unimodularZeroCount_apply]
        gcongr

/-- If `P` is a real-coefficient reciprocal polynomial of odd degree `2 * M + 1` with at most `d`
unimodular roots, then `θ ↦ Re(Q_N(e^{iθ}))` has at most `2 * d + 1` roots in `[0, 2π]`. -/
theorem encard_re_oddHalfPoly_le_of_unimodularZeroCount_le {M d : ℕ} {P : ℂ[X]}
    (hdeg : P.natDegree = 2 * M + 1) (hrec : P.IsSelfReciprocal) (hreal : ∀ k, (P.coeff k).im = 0)
    (hd : unimodularZeroCount P ≤ d) :
    trigZeroCount (fun θ ↦
      ((oddHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ 2 * d + 1 := by
  rw [trigZeroCount_apply]
  set S := {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
    ((oddHalfPoly M P).eval (Complex.exp ((θ : ℂ) * Complex.I))).re = 0}
  have hsplit : S ⊆ (S ∩ Set.Ico 0 (2 * Real.pi)) ∪ {2 * Real.pi} := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1.2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨hθ, hθ.1.1, hlt⟩
  have hmap : Set.MapsTo (fun θ : ℝ ↦ Complex.exp (2 * (θ : ℂ) * Complex.I))
      (S ∩ Set.Ico 0 (2 * Real.pi)) {z : ℂ | ‖z‖ = 1 ∧ P.eval z = 0} := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · dsimp only
      have hexp : 2 * (θ : ℂ) * Complex.I = Complex.I * ((2 * θ : ℝ) : ℂ) := by push_cast; ring
      rw [hexp]
      exact Complex.norm_exp_I_mul_ofReal (2 * θ)
    · rw [oddHalfPoly_eval_exp hdeg hrec hreal θ, hθ.1.2]
      simp
  have hfib : ∀ z ∈ {z : ℂ | ‖z‖ = 1 ∧ P.eval z = 0},
      ((S ∩ Set.Ico 0 (2 * Real.pi)) ∩
        (fun θ : ℝ ↦ Complex.exp (2 * (θ : ℂ) * Complex.I)) ⁻¹' {z}).encard ≤ 2 := by
    intro z _
    set F := (S ∩ Set.Ico 0 (2 * Real.pi)) ∩
      (fun θ : ℝ ↦ Complex.exp (2 * (θ : ℂ) * Complex.I)) ⁻¹' {z}
    by_cases hF : F = ∅
    · simp [hF]
    · rcases Set.nonempty_iff_ne_empty.mpr hF with ⟨θ₀, hθ₀⟩
      have hsub2 : F ⊆ {θ₀, θ₀ + Real.pi, θ₀ - Real.pi} := by
        intro θ hθ
        have heq : Complex.exp (2 * (θ : ℂ) * Complex.I) =
            Complex.exp (2 * (θ₀ : ℂ) * Complex.I) := by
          have hz1 : Complex.exp (2 * (θ : ℂ) * Complex.I) = z := hθ.2
          have hz0 : Complex.exp (2 * (θ₀ : ℂ) * Complex.I) = z := hθ₀.2
          rw [hz1, hz0]
        rw [Complex.exp_eq_exp_iff_exists_int] at heq
        rcases heq with ⟨k, hk⟩
        have hreal_eq : θ = θ₀ + (k : ℝ) * Real.pi := by
          have him := congrArg Complex.im hk
          simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
            Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
          linarith
        have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by
          have h1 := hθ.1.2
          have h2 := hθ₀.1.2
          have hlt2 : (k : ℝ) < 2 := by nlinarith [h1.2, h2.1, Real.pi_pos]
          have hgt2 : (-2 : ℝ) < (k : ℝ) := by nlinarith [h1.1, h2.2, Real.pi_pos]
          have hk_lt : k < 2 := by exact_mod_cast hlt2
          have hk_gt : -2 < k := by exact_mod_cast hgt2
          omega
        rcases hk_cases with rfl | rfl | hkneg
        · left; simp only [Int.cast_zero, zero_mul, add_zero] at hreal_eq; exact hreal_eq
        · right; left; simp only [Int.cast_one, one_mul] at hreal_eq; linarith
        · right; right
          rw [hkneg] at hreal_eq
          simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hreal_eq
          rw [Set.mem_singleton_iff]
          linarith
      have hsub1 : F ⊆ {θ₀, θ₀ + Real.pi} ∨ F ⊆ {θ₀, θ₀ - Real.pi} := by
        by_cases hplus : θ₀ + Real.pi ∈ F
        · left
          intro θ hθ
          rcases hsub2 hθ with rfl | rfl | hminus
          · simp
          · simp
          · exfalso
            rw [Set.mem_singleton_iff] at hminus
            have h1 := hθ.1.2.1
            have h2 := hplus.1.2.2
            linarith [Real.pi_pos]
        · right
          intro θ hθ
          rcases hsub2 hθ with rfl | hplus' | rfl
          · simp
          · exfalso
            exact hplus (hplus' ▸ hθ)
          · simp
      rcases hsub1 with hs | hs
      · calc F.encard ≤ ({θ₀, θ₀ + Real.pi} : Set ℝ).encard := encard_mono hs
          _ ≤ 2 := by
            rw [Set.insert_eq]
            calc ({θ₀} ∪ ({θ₀ + Real.pi} : Set ℝ)).encard
                ≤ ({θ₀} : Set ℝ).encard + ({θ₀ + Real.pi} : Set ℝ).encard := encard_union_le _ _
              _ ≤ 1 + 1 := by simp
              _ = 2 := by norm_num
      · calc F.encard ≤ ({θ₀, θ₀ - Real.pi} : Set ℝ).encard := encard_mono hs
          _ ≤ 2 := by
            rw [Set.insert_eq]
            calc ({θ₀} ∪ ({θ₀ - Real.pi} : Set ℝ)).encard
                ≤ ({θ₀} : Set ℝ).encard + ({θ₀ - Real.pi} : Set ℝ).encard := encard_union_le _ _
              _ ≤ 1 + 1 := by simp
              _ = 2 := by norm_num
  calc
    S.encard ≤ ((S ∩ Set.Ico 0 (2 * Real.pi)) ∪ {2 * Real.pi}).encard := encard_mono hsplit
    _ ≤ (S ∩ Set.Ico 0 (2 * Real.pi)).encard + ({2 * Real.pi} : Set ℝ).encard :=
        encard_union_le _ _
    _ ≤ 2 * {z : ℂ | ‖z‖ = 1 ∧ P.eval z = 0}.encard + 1 := by
        gcongr
        · exact encard_preimage_le_two_mul hfib hmap
        · simp
    _ ≤ 2 * (d : ℕ∞) + 1 := by
        rw [← unimodularZeroCount_apply]
        gcongr

/-- Even-degree self-reciprocal polynomial associated to a cosine polynomial
`∑_{n=0}^M A_n cos(n θ)` via `P(z) = 2 A_0 z^M + ∑_{n=1}^M A_n (z^{M+n} + z^{M-n})`. -/
noncomputable def evenReciprocalOfCosine (M : ℕ) (A : ℕ → ℤ) : ℂ[X] :=
  C ((2 * A 0 : ℤ) : ℂ) * X ^ M +
    ∑ n ∈ Finset.Icc 1 M, C (A n : ℂ) * (X ^ (M + n) + X ^ (M - n))

theorem evenReciprocalOfCosine_def (M : ℕ) (A : ℕ → ℤ) :
    evenReciprocalOfCosine M A =
      C ((2 * A 0 : ℤ) : ℂ) * X ^ M +
        ∑ n ∈ Finset.Icc 1 M, C (A n : ℂ) * (X ^ (M + n) + X ^ (M - n)) :=
  rfl

@[simp]
theorem coeff_evenReciprocalOfCosine (M : ℕ) (A : ℕ → ℤ) (k : ℕ) :
    (evenReciprocalOfCosine M A).coeff k =
      if k = M then ((2 * A 0 : ℤ) : ℂ)
      else if k ≤ 2 * M then (A (Int.natAbs ((k : ℤ) - (M : ℤ))) : ℂ)
      else 0 := by
  rw [evenReciprocalOfCosine_def, coeff_add, coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, coeff_add, mul_add]
  by_cases hkM : k = M
  · simp only [hkM, ↓reduceIte, mul_one]
    have hsum0 : ∑ x ∈ Finset.Icc 1 M,
        ((A x : ℂ) * (if M = M + x then 1 else 0) +
          (A x : ℂ) * (if M = M - x then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
      rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]
      ring
    rw [hsum0, add_zero]
  · simp only [hkM, ↓reduceIte, mul_zero, zero_add]
    by_cases hk2M : k ≤ 2 * M
    · simp only [hk2M, ↓reduceIte]
      rcases lt_or_gt_of_ne hkM with hlt | hgt
      · set d := M - k
        have hd_mem : d ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single d]
        · have habs : Int.natAbs ((k : ℤ) - (M : ℤ)) = d := by omega
          rw [habs, ite_eq_right (fun h ↦ by omega), ite_eq_left (by omega)]
          ring
        · intro n hn hnd
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
          rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]
          ring
        · intro hnot
          exact absurd hd_mem hnot
      · set d := k - M
        have hd_mem : d ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single d]
        · have habs : Int.natAbs ((k : ℤ) - (M : ℤ)) = d := by omega
          rw [habs, ite_eq_left (by omega), ite_eq_right (fun h ↦ by omega)]
          ring
        · intro n hn hnd
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
          rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]
          ring
        · intro hnot
          exact absurd hd_mem hnot
    · simp only [hk2M, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
      rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]
      ring

/-- Properties of `evenReciprocalOfCosine M A` when `isCosineLittlewood M A`:
it is self-reciprocal of degree `2 * M`, has real integer coefficients (`±1` away from `M`, `±2` at
`M`), and satisfies `P(e^{iθ}) = 2 e^{i M θ} ∑_{n=0}^M A_n cos(n θ)`. -/
theorem evenReciprocalOfCosine_spec {M : ℕ} {A : ℕ → ℤ} (hA : isCosineLittlewood M A) :
    (evenReciprocalOfCosine M A).natDegree = 2 * M ∧
      (evenReciprocalOfCosine M A).IsSelfReciprocal ∧
      (∀ k, ((evenReciprocalOfCosine M A).coeff k).im = 0) ∧
      (∀ n ≤ M, (evenReciprocalOfCosine M A).coeff (M + n) =
        if n = 0 then ((2 * A 0 : ℤ) : ℂ) else (A n : ℂ)) ∧
      ∀ θ : ℝ, (evenReciprocalOfCosine M A).eval (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp ((M : ℂ) * θ * Complex.I) * (2 * Fourier.trigCosSinEval M A 0 θ : ℂ) := by
  have hne_top : (evenReciprocalOfCosine M A).coeff (2 * M) ≠ 0 := by
    rw [coeff_evenReciprocalOfCosine]
    by_cases hM0 : M = 0
    · subst hM0
      simp only [mul_zero, ↓reduceIte]
      rcases hA 0 le_rfl with h0 | h0 <;> simp [h0]
    · simp only [show 2 * M ≠ M by omega, show 2 * M ≤ 2 * M by omega, ↓reduceIte]
      have habs : Int.natAbs (((2 * M : ℕ) : ℤ) - (M : ℤ)) = M := by omega
      rw [habs]
      rcases hA M le_rfl with hM1 | hM1 <;> simp [hM1]
  have hdeg : (evenReciprocalOfCosine M A).natDegree = 2 * M := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hne_top)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_evenReciprocalOfCosine]
    simp [show k ≠ M by omega, show ¬k ≤ 2 * M by omega]
  have hrec : (evenReciprocalOfCosine M A).IsSelfReciprocal := by
    rw [Polynomial.isSelfReciprocal_iff_coeff]
    intro k hk
    rw [hdeg] at hk ⊢
    rw [coeff_evenReciprocalOfCosine, coeff_evenReciprocalOfCosine]
    by_cases hkM : k = M
    · subst hkM
      simp [show 2 * k - k = k by omega]
    · have hne' : 2 * M - k ≠ M := by omega
      have hle' : 2 * M - k ≤ 2 * M := by omega
      simp only [hkM, hne', hk, hle', ↓reduceIte]
      congr 2
      omega
  have hreal : ∀ k, ((evenReciprocalOfCosine M A).coeff k).im = 0 := by
    intro k
    rw [coeff_evenReciprocalOfCosine]
    split_ifs <;> simp
  have hcoeff_top : ∀ n ≤ M, (evenReciprocalOfCosine M A).coeff (M + n) =
      if n = 0 then ((2 * A 0 : ℤ) : ℂ) else (A n : ℂ) := by
    intro n hn
    rw [coeff_evenReciprocalOfCosine]
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hne' : M + n ≠ M := by omega
      have hle' : M + n ≤ 2 * M := by omega
      simp only [hne', hle', hn0, ↓reduceIte]
      congr 1
      have habs : Int.natAbs (((M + n : ℕ) : ℤ) - (M : ℤ)) = n := by
        push_cast
        omega
      rw [habs]
  refine ⟨hdeg, hrec, hreal, hcoeff_top, fun θ ↦ ?_⟩
  have heval := reciprocal_eval_exp_even hdeg hrec θ
  have hcoeff_M : (evenReciprocalOfCosine M A).coeff M = 2 * (A 0 : ℂ) := by
    have h0 := hcoeff_top 0 (Nat.zero_le M)
    simp only [add_zero, ↓reduceIte, Int.cast_mul, Int.cast_ofNat] at h0
    exact h0
  rw [hcoeff_M] at heval
  have hsum : ∑ n ∈ Finset.Icc 1 M,
      (evenReciprocalOfCosine M A).coeff (M + n) * (Real.cos (n * θ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 M, (A n : ℂ) * (Real.cos (n * θ) : ℂ) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [hcoeff_top n hn.2]
    simp [show n ≠ 0 by omega]
  rw [hsum] at heval
  have hIcc0 : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [Fourier.trigCosSinEval_cosine, hIcc0, Finset.sum_insert (by simp)]
  calc
    (evenReciprocalOfCosine M A).eval (Complex.exp ((θ : ℂ) * Complex.I))
        = ((evenReciprocalOfCosine M A).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(M : ℂ) * θ * Complex.I)) *
              Complex.exp ((M : ℂ) * θ * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]
          have h0 : -(M : ℂ) * (θ : ℂ) * Complex.I + (M : ℂ) * (θ : ℂ) * Complex.I = 0 := by ring
          rw [h0, Complex.exp_zero, mul_one]
    _ = Complex.exp ((M : ℂ) * θ * Complex.I) *
          (2 * ((A 0 : ℝ) * Real.cos ((0 : ℕ) * θ) +
            ∑ n ∈ Finset.Icc 1 M, (A n : ℝ) * Real.cos (n * θ) : ℝ) : ℂ) := by
          rw [heval, mul_comm]
          congr 1
          simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
          push_cast
          ring

end

end Papers.arxiv_2312_04454
