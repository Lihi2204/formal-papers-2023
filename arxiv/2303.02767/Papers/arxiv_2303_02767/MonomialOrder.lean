module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiongyan Wang, Xiao Yao, "Difference
   independence of the Euler gamma function", arXiv:2303.02767,
   https://arxiv.org/abs/2303.02767. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Lexicographic Monomial Order and Variable Splitting

This module formalizes the pure lexicographic order on multi-indices `Fin n →₀ ℕ`, the
coefficient-ring decomposition `ℂ[X, Y_0, ..., Y_{n-1}] ≃ₐ[ℂ] ℂ[X][Y_0, ..., Y_{n-1}]`,
monomial degree, leading `Y`-monomial, leading polynomial coefficient, and height from
Section 2 of Qiongyan Wang and Xiao Yao, "Difference independence of the Euler gamma function"
(`arXiv:2303.02767`).

## Main declarations
- `Papers.arxiv_2303_02767.lexLt`, `Papers.arxiv_2303_02767.lexLe`: strict and weak pure
  lexicographic orders on `Fin n →₀ ℕ`, with strict total order properties, well-foundedness
  (`wellFounded_lexLt`), finite-set maxima (`exists_lexMax_finset`), and nonempty-set minima
  (`exists_min_of_wellFounded_lexLt`).
- `Papers.arxiv_2303_02767.splitXEquiv`: `ℂ`-algebra isomorphism splitting off `X = X 0` into
  the base univariate polynomial ring `Polynomial ℂ`, with evaluation compatibility
  `eval_eq_eval_splitXEquiv`.
- `Papers.arxiv_2303_02767.monomialDeg`, `Papers.arxiv_2303_02767.leadingMonomial`,
  `Papers.arxiv_2303_02767.leadingPolyCoeff`, `Papers.arxiv_2303_02767.polyHeight`:
  monomial degree, highest `Y`-monomial, leading `Polynomial ℂ` coefficient, and height.
- `Papers.arxiv_2303_02767.lexLt_single_one_single_zero`,
  `Papers.arxiv_2303_02767.exists_lexLt_and_height_lt`: witnesses documenting the Section 2
  symbol-order orientation discrepancy and showing that a strictly smaller leading monomial in
  `lexLt` need not have strictly smaller `polyHeight`.

## Source correspondence
- Section 2 (`eq-order`): pure lexicographic order `lexLt` / `lexLe` on multi-indices.
- Section 2 (`eq-sum-P`): expansion of `P ∈ ℂ[X, Y_0, ..., Y_{n-1}]` via `splitXEquiv`,
  highest term `leadingMonomial`, leading coefficient `leadingPolyCoeff`, degree `monomialDeg`,
  and height `polyHeight`.

## Formalization Notes
- Section 2 (`eq-order` vs. case 2): `eq-order` writes `Y_0 ≺ Y_1 ≺ ... ≺ Y_{n-1}`, whereas the
  explicit lexicographic comparison in case 2 compares exponents starting at index `0` (`i_0 < j_0`
  first), which gives `Y_1 ≺ Y_0` for `n ≥ 2` (`lexLt_single_one_single_zero`). Case 2 itself
  defines a valid well-founded monomial order (`wellFounded_lexLt`) used throughout the proof.
- Section 2 (height minimality): the proof of the main theorem chooses a nonzero polynomial `Q`
  of minimal `polyHeight` and asserts that a nonzero remainder `H` whose highest term is strictly
  smaller than that of `Q` in `lexLt` contradicts the minimal height of `Q`. As witnessed by
  `exists_lexLt_and_height_lt` (`Q = Y_0 + Y_1 ^ 2` and `H = Y_1 ^ 2`),
  `lexLt (leadingMonomial H) (leadingMonomial Q)` does not imply `polyHeight H ≤ polyHeight Q`.
  Minimizing `leadingMonomial Q` directly with respect to `wellFounded_lexLt` avoids this gap.
-/

public section

namespace Papers.arxiv_2303_02767

/-! ### Pure lexicographic order on `Fin n →₀ ℕ` -/

/-- Strict pure lexicographic order on `Fin n →₀ ℕ` ordered by `0 < 1 < ... < n - 1`. -/
def lexLt {n : ℕ} (u v : Fin n →₀ ℕ) : Prop :=
  ∃ k : Fin n, (∀ m : Fin n, m < k → u m = v m) ∧ u k < v k

/-- Reflexive closure of the pure lexicographic order `lexLt` on `Fin n →₀ ℕ`. -/
def lexLe {n : ℕ} (u v : Fin n →₀ ℕ) : Prop :=
  lexLt u v ∨ u = v

/-- Unfolding characterization of `lexLt`. -/
theorem lexLt_def {n : ℕ} (u v : Fin n →₀ ℕ) :
    lexLt u v ↔ ∃ k : Fin n, (∀ m : Fin n, m < k → u m = v m) ∧ u k < v k :=
  Iff.rfl

/-- Unfolding characterization of `lexLe`. -/
theorem lexLe_def {n : ℕ} (u v : Fin n →₀ ℕ) :
    lexLe u v ↔ lexLt u v ∨ u = v :=
  Iff.rfl

private lemma lexLt_iff_toLex_lt {n : ℕ} {u v : Fin n →₀ ℕ} :
    lexLt u v ↔ toLex u < toLex v :=
  Iff.rfl

private lemma lexLe_iff_toLex_le {n : ℕ} {u v : Fin n →₀ ℕ} :
    lexLe u v ↔ toLex u ≤ toLex v := by
  rw [lexLe, lexLt_iff_toLex_lt, or_comm]
  exact or_congr_left DFunLike.coe_injective.eq_iff.symm

/-- Irreflexivity of `lexLt`. -/
theorem lexLt_irrefl {n : ℕ} (u : Fin n →₀ ℕ) : ¬lexLt u u :=
  lt_irrefl (toLex u)

/-- Transitivity of `lexLt`. -/
theorem lexLt_trans {n : ℕ} {u v w : Fin n →₀ ℕ} (huv : lexLt u v) (hvw : lexLt v w) :
    lexLt u w :=
  lt_trans (α := Lex (Fin n →₀ ℕ)) huv hvw

/-- Trichotomy for `lexLt`. -/
theorem lexLt_trichotomy {n : ℕ} (u v : Fin n →₀ ℕ) :
    lexLt u v ∨ u = v ∨ lexLt v u := by
  simpa only [lexLt_iff_toLex_lt, toLex.injective.eq_iff] using
    lt_trichotomy (toLex u) (toLex v)

/-- Reflexivity of `lexLe`. -/
theorem lexLe_refl {n : ℕ} (u : Fin n →₀ ℕ) : lexLe u u :=
  Or.inr rfl

/-- Transitivity of `lexLe`. -/
theorem lexLe_trans {n : ℕ} {u v w : Fin n →₀ ℕ} (huv : lexLe u v) (hvw : lexLe v w) :
    lexLe u w :=
  lexLe_iff_toLex_le.2 (le_trans (lexLe_iff_toLex_le.1 huv) (lexLe_iff_toLex_le.1 hvw))

/-- Antisymmetry of `lexLe`. -/
theorem lexLe_antisymm {n : ℕ} {u v : Fin n →₀ ℕ} (huv : lexLe u v) (hvu : lexLe v u) :
    u = v :=
  toLex.injective (le_antisymm (lexLe_iff_toLex_le.1 huv) (lexLe_iff_toLex_le.1 hvu))

/-- Totality of `lexLe`. -/
theorem lexLe_total {n : ℕ} (u v : Fin n →₀ ℕ) : lexLe u v ∨ lexLe v u := by
  simpa only [lexLe_iff_toLex_le] using le_total (toLex u) (toLex v)

/-- Negated strict inequality from weak inequality in the opposite direction. -/
theorem not_lexLt_of_lexLe {n : ℕ} {u v : Fin n →₀ ℕ} (h : lexLe u v) : ¬lexLt v u :=
  not_lt_of_ge (lexLe_iff_toLex_le.1 h)

/-- Negated weak inequality from strict inequality in the opposite direction. -/
theorem not_lexLe_of_lexLt {n : ℕ} {u v : Fin n →₀ ℕ} (h : lexLt u v) : ¬lexLe v u := by
  rw [lexLe_iff_toLex_le]
  exact not_le_of_gt h

/-- Weak inequality from strict inequality. -/
theorem lexLe_of_lexLt {n : ℕ} {u v : Fin n →₀ ℕ} (h : lexLt u v) : lexLe u v :=
  Or.inl h

/-- Strict inequality from weak inequality and disequality. -/
theorem lexLt_of_lexLe_of_ne {n : ℕ} {u v : Fin n →₀ ℕ} (hle : lexLe u v) (hne : u ≠ v) :
    lexLt u v :=
  hle.resolve_right hne

/-- The zero multi-index is the minimum element under `lexLe`. -/
theorem zero_lexLe {n : ℕ} (u : Fin n →₀ ℕ) : lexLe 0 u := by
  rw [lexLe_iff_toLex_le]
  exact bot_le (α := Lex (Fin n →₀ ℕ))

/-- Adding a positive single-coordinate multi-index strictly increases a multi-index in `lexLt`. -/
theorem lexLt_add_single {n : ℕ} (u : Fin n →₀ ℕ) (k : Fin n) {c : ℕ} (hc : 0 < c) :
    lexLt u (u + Finsupp.single k c) := by
  refine ⟨k, fun m hm ↦ ?_, ?_⟩
  · simp [Finsupp.single_eq_of_ne hm.ne]
  · simp [hc]

/-- Right addition preserves `lexLt`. -/
theorem lexLt_add_right {n : ℕ} {u v : Fin n →₀ ℕ} (h : lexLt u v) (w : Fin n →₀ ℕ) :
    lexLt (u + w) (v + w) :=
  add_lt_add_left (α := Lex (Fin n →₀ ℕ)) h (toLex w)

/-- Well-foundedness of `lexLt` on `Fin n →₀ ℕ`. -/
theorem wellFounded_lexLt {n : ℕ} : WellFounded (@lexLt n) :=
  Finsupp.Lex.wellFounded_of_finite (· < ·) Nat.lt_wfRel.wf

/-- Every nonempty finite set of multi-indices has a maximum element under `lexLe`. -/
theorem exists_lexMax_finset {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ u ∈ S, lexLe u m := by
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S toLex hS
  exact ⟨m, hmS, fun u hu ↦ lexLe_iff_toLex_le.2 (hmax u hu)⟩

/-- Every nonempty set of multi-indices has a minimal element with respect to `lexLt`. -/
theorem exists_min_of_wellFounded_lexLt {n : ℕ} (S : Set (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ u ∈ S, ¬lexLt u m :=
  wellFounded_lexLt.has_min S hS

/-! ### Variable splitting `ℂ[X, Y_0, ..., Y_{n-1}] ≃ₐ[ℂ] ℂ[X][Y_0, ..., Y_{n-1}]` -/

/-- The `ℂ`-algebra isomorphism viewing `ℂ[X, Y_0, ..., Y_{n-1}]` as polynomials in
`Y_0, ..., Y_{n-1}` over `ℂ[X]`, where `X = X 0` and `Y_k = X k.succ`. -/
noncomputable def splitXEquiv (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) (Polynomial ℂ) :=
  (MvPolynomial.renameEquiv ℂ (_root_.finSuccEquiv n)).trans
    (MvPolynomial.optionEquivRight ℂ (Fin n))

@[simp]
lemma splitXEquiv_X_zero (n : ℕ) :
    splitXEquiv n (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := by
  simp [splitXEquiv]

@[simp]
lemma splitXEquiv_X_succ (n : ℕ) (k : Fin n) :
    splitXEquiv n (MvPolynomial.X k.succ) = MvPolynomial.X k := by
  simp [splitXEquiv]

@[simp]
lemma splitXEquiv_C (n : ℕ) (c : ℂ) :
    splitXEquiv n (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) := by
  simp [splitXEquiv]

@[simp]
lemma splitXEquiv_symm_X (n : ℕ) (k : Fin n) :
    (splitXEquiv n).symm (MvPolynomial.X k) = MvPolynomial.X k.succ := by
  rw [← splitXEquiv_X_succ n k, AlgEquiv.symm_apply_apply]

@[simp]
lemma splitXEquiv_symm_C_X (n : ℕ) :
    (splitXEquiv n).symm (MvPolynomial.C Polynomial.X) = MvPolynomial.X 0 := by
  rw [← splitXEquiv_X_zero n, AlgEquiv.symm_apply_apply]

@[simp]
lemma splitXEquiv_symm_C_C (n : ℕ) (c : ℂ) :
    (splitXEquiv n).symm (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c := by
  rw [← splitXEquiv_C n c, AlgEquiv.symm_apply_apply]

/-- Evaluation at `(x, y_0, ..., y_{n-1})` factors through `splitXEquiv`. -/
theorem eval_eq_eval_splitXEquiv (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (x : ℂ) (y : Fin n → ℂ) :
    MvPolynomial.eval (Fin.cons x y) P =
      MvPolynomial.eval y (MvPolynomial.map (Polynomial.evalRingHom x) (splitXEquiv n P)) := by
  let lhs : MvPolynomial (Fin (n + 1)) ℂ →+* ℂ := MvPolynomial.eval (Fin.cons x y)
  let rhs : MvPolynomial (Fin (n + 1)) ℂ →+* ℂ :=
    { toFun := fun Q ↦
        MvPolynomial.eval y (MvPolynomial.map (Polynomial.evalRingHom x) (splitXEquiv n Q))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  change lhs P = rhs P
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [lhs, rhs]
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [lhs, rhs]

/-! ### Monomial degree, highest term, leading coefficient, and height -/

/-- Total degree `∑ k, i k` of a `Y`-monomial multi-index `i : Fin n →₀ ℕ`. -/
def monomialDeg {n : ℕ} (i : Fin n →₀ ℕ) : ℕ :=
  ∑ k : Fin n, i k

/-- Unfolding characterization of `monomialDeg`. -/
theorem monomialDeg_def {n : ℕ} (i : Fin n →₀ ℕ) :
    monomialDeg i = ∑ k : Fin n, i k := by
  rfl

@[simp]
lemma monomialDeg_zero (n : ℕ) : monomialDeg (0 : Fin n →₀ ℕ) = 0 := by
  simp [monomialDeg]

/-- Additivity of `monomialDeg`. -/
lemma monomialDeg_add {n : ℕ} (u v : Fin n →₀ ℕ) :
    monomialDeg (u + v) = monomialDeg u + monomialDeg v := by
  simp [monomialDeg, Finset.sum_add_distrib]

@[simp]
lemma monomialDeg_single {n : ℕ} (k : Fin n) (c : ℕ) :
    monomialDeg (Finsupp.single k c) = c := by
  simp [monomialDeg]

/-- The highest `Y`-monomial of `P ∈ ℂ[X, Y_0, ..., Y_{n-1}]` with respect to `lexLt`,
defaulting to `0` when `P = 0`. -/
noncomputable def leadingMonomial {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Fin n →₀ ℕ :=
  if h : (splitXEquiv n P).support.Nonempty then
    Classical.choose (exists_lexMax_finset (splitXEquiv n P).support h)
  else 0

/-- The univariate polynomial coefficient `Ψ_j(X) ∈ ℂ[X]` of the highest `Y`-monomial of `P`. -/
noncomputable def leadingPolyCoeff {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Polynomial ℂ :=
  (splitXEquiv n P).coeff (leadingMonomial P)

/-- The height of `P`, defined as the total `Y`-degree of its highest term `leadingMonomial P`. -/
noncomputable def polyHeight {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : ℕ :=
  monomialDeg (leadingMonomial P)

/-- Unfolding characterization of `leadingPolyCoeff`. -/
theorem leadingPolyCoeff_def {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) :
    leadingPolyCoeff P = (splitXEquiv n P).coeff (leadingMonomial P) := by
  rfl

/-- Unfolding characterization of `polyHeight`. -/
theorem polyHeight_def {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) :
    polyHeight P = monomialDeg (leadingMonomial P) := by
  rfl

private lemma leadingMonomial_mem_support_of_nonempty {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℂ} (hS : (splitXEquiv n P).support.Nonempty) :
    leadingMonomial P ∈ (splitXEquiv n P).support := by
  rw [leadingMonomial, dite_eq_left hS]
  exact (Classical.choose_spec (exists_lexMax_finset (splitXEquiv n P).support hS)).1

/-- For a nonzero polynomial `P`, its leading `Y`-monomial lies in the support of
`splitXEquiv n P`. -/
theorem leadingMonomial_mem_support {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ≠ 0) :
    leadingMonomial P ∈ (splitXEquiv n P).support := by
  have hne : splitXEquiv n P ≠ 0 := by
    intro hzero
    exact hP ((splitXEquiv n).injective (by simpa using hzero))
  exact leadingMonomial_mem_support_of_nonempty (MvPolynomial.support_nonempty.2 hne)

/-- For a nonzero polynomial `P`, its leading `Polynomial ℂ` coefficient is nonzero. -/
theorem leadingPolyCoeff_ne_zero {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ≠ 0) :
    leadingPolyCoeff P ≠ 0 :=
  MvPolynomial.mem_support_iff.1 (leadingMonomial_mem_support hP)

/-- Every `Y`-monomial appearing in `splitXEquiv n P` is bounded above by `leadingMonomial P`
in `lexLe`. -/
theorem lexLe_leadingMonomial {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    {u : Fin n →₀ ℕ} (hu : u ∈ (splitXEquiv n P).support) :
    lexLe u (leadingMonomial P) := by
  have hS : (splitXEquiv n P).support.Nonempty := ⟨u, hu⟩
  rw [leadingMonomial, dite_eq_left hS]
  exact (Classical.choose_spec (exists_lexMax_finset (splitXEquiv n P).support hS)).2 u hu

/-- Any `Y`-monomial strictly above `leadingMonomial P` in `lexLt` has coefficient `0` in
`splitXEquiv n P`. -/
theorem splitXEquiv_coeff_eq_zero_of_lexLt {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    {u : Fin n →₀ ℕ} (h : lexLt (leadingMonomial P) u) :
    (splitXEquiv n P).coeff u = 0 := by
  by_contra hcoeff
  have hu : u ∈ (splitXEquiv n P).support := MvPolynomial.mem_support_iff.2 hcoeff
  exact not_lexLt_of_lexLe (lexLe_leadingMonomial P hu) h

/-- If `leadingMonomial P = 0`, then `splitXEquiv n P` is a constant in `MvPolynomial` over
`Polynomial ℂ`, equal to `MvPolynomial.C (leadingPolyCoeff P)`. -/
theorem eq_C_leadingPolyCoeff_of_leadingMonomial_eq_zero {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℂ} (h : leadingMonomial P = 0) :
    splitXEquiv n P = MvPolynomial.C (leadingPolyCoeff P) := by
  have hsupp : ∀ u ∈ (splitXEquiv n P).support, u = 0 := by
    intro u hu
    have hle : lexLe u 0 := h ▸ lexLe_leadingMonomial P hu
    exact lexLe_antisymm hle (zero_lexLe u)
  rw [MvPolynomial.eq_monomial_of_support_subset_singleton hsupp]
  simp [leadingPolyCoeff_def, h]

/-- Uniqueness criterion for `leadingMonomial`: if `m` has nonzero coefficient in
`splitXEquiv n P` and every `u` strictly above `m` in `lexLt` has coefficient `0`, then
`leadingMonomial P = m`. -/
theorem leadingMonomial_eq_of_coeff_top {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {m : Fin n →₀ ℕ} (hm : (splitXEquiv n P).coeff m ≠ 0)
    (htop : ∀ u : Fin n →₀ ℕ, lexLt m u → (splitXEquiv n P).coeff u = 0) :
    leadingMonomial P = m := by
  have hm_supp : m ∈ (splitXEquiv n P).support := MvPolynomial.mem_support_iff.2 hm
  have hle₁ : lexLe m (leadingMonomial P) := lexLe_leadingMonomial P hm_supp
  have hlead_supp : leadingMonomial P ∈ (splitXEquiv n P).support :=
    leadingMonomial_mem_support_of_nonempty ⟨m, hm_supp⟩
  have hlead_ne : (splitXEquiv n P).coeff (leadingMonomial P) ≠ 0 :=
    MvPolynomial.mem_support_iff.1 hlead_supp
  have hnotlt : ¬lexLt m (leadingMonomial P) := fun hlt ↦ hlead_ne (htop _ hlt)
  rcases lexLt_trichotomy m (leadingMonomial P) with hlt | heq | hgt
  · exact absurd hlt hnotlt
  · exact heq.symm
  · exact absurd hgt (not_lexLt_of_lexLe hle₁)

/-- Multiplying a nonzero polynomial `P` by `Y_k = X k.succ` shifts its leading `Y`-monomial by
`Finsupp.single k 1`. -/
theorem leadingMonomial_X_succ_mul {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) (k : Fin n) :
    leadingMonomial (MvPolynomial.X k.succ * P) = leadingMonomial P + Finsupp.single k 1 := by
  classical
  refine leadingMonomial_eq_of_coeff_top ?_ ?_
  · rw [map_mul, splitXEquiv_X_succ, add_comm (leadingMonomial P), MvPolynomial.coeff_X_mul]
    exact leadingPolyCoeff_ne_zero hP
  · intro u hu
    by_contra hcoeff
    have hu_supp : u ∈ (MvPolynomial.X k * splitXEquiv n P).support := by
      rw [← splitXEquiv_X_succ n k, ← map_mul]
      exact MvPolynomial.mem_support_iff.2 hcoeff
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hu_supp)
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    rw [add_comm (Finsupp.single k 1) b] at hu
    rcases lexLe_leadingMonomial P hb with hlt | rfl
    · exact lexLt_irrefl _ (lexLt_trans hu (lexLt_add_right hlt (Finsupp.single k 1)))
    · exact lexLt_irrefl _ hu

private lemma leadingMonomial_congr_support {n : ℕ}
    {P Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hsupp : (splitXEquiv n P).support = (splitXEquiv n Q).support) :
    leadingMonomial P = leadingMonomial Q := by
  by_cases hP : P = 0
  · subst hP
    have hQ : Q = 0 := by
      by_contra hQ0
      have hne := leadingMonomial_mem_support hQ0
      rw [← hsupp] at hne
      simp at hne
    rw [hQ]
  · have hQ : Q ≠ 0 := by
      intro hQ0
      have hne := leadingMonomial_mem_support hP
      rw [hsupp, hQ0, map_zero, MvPolynomial.support_zero] at hne
      simp at hne
    refine leadingMonomial_eq_of_coeff_top ?_ ?_
    · rw [← MvPolynomial.mem_support_iff, hsupp]
      exact leadingMonomial_mem_support hQ
    · intro u hu
      rw [← MvPolynomial.notMem_support_iff, hsupp, MvPolynomial.notMem_support_iff]
      exact splitXEquiv_coeff_eq_zero_of_lexLt Q hu

/-- Multiplying `P` by a nonzero complex constant `C c` preserves `leadingMonomial`. -/
theorem leadingMonomial_C_mul_eq {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (P : MvPolynomial (Fin (n + 1)) ℂ) :
    leadingMonomial (MvPolynomial.C c * P) = leadingMonomial P := by
  refine leadingMonomial_congr_support ?_
  ext u
  simp only [map_mul, splitXEquiv_C, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul,
    ne_eq, mul_eq_zero, Polynomial.C_eq_zero, hc, false_or]

/-! ### Section 2 order-orientation and height-minimality witnesses -/

/-- Witness to the orientation discrepancy between `eq-order` (`Y_0 ≺ Y_1 ≺ ... ≺ Y_{n-1}`) and
the case 2 lexicographic definition (`i_0 < j_0` compared first): for `n = 2`, the monomial `Y_1`
(`Finsupp.single 1 1`) strictly precedes `Y_0` (`Finsupp.single 0 1`) in `lexLt`. -/
theorem lexLt_single_one_single_zero :
    lexLt (Finsupp.single (1 : Fin 2) 1) (Finsupp.single (0 : Fin 2) 1) := by
  refine ⟨0, fun m hm ↦ absurd hm (Fin.not_lt_zero m), ?_⟩
  rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Finsupp.single_eq_same]
  exact Nat.zero_lt_one

/-- Counterexample to height minimality in Section 2: for `Q = Y_0 + Y_1 ^ 2` and
`H = Y_1 ^ 2` in `ℂ[X, Y_0, Y_1]`, `H` has a strictly smaller leading monomial than `Q` in
`lexLt` (`Finsupp.single 1 2 ≺ Finsupp.single 0 1`), yet `polyHeight Q = 1 < 2 = polyHeight H`. -/
theorem exists_lexLt_and_height_lt :
    ∃ Q H : MvPolynomial (Fin 3) ℂ,
      Q ≠ 0 ∧ H ≠ 0 ∧ lexLt (leadingMonomial H) (leadingMonomial Q) ∧
        polyHeight Q < polyHeight H := by
  classical
  let Q : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2
  let H : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2 ^ 2
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have hQ_split : splitXEquiv 2 Q = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 := by
    simp only [Q, h1, h2, map_add, map_pow, splitXEquiv_X_succ]
  have hH_split : splitXEquiv 2 H = MvPolynomial.X 1 ^ 2 := by
    simp only [H, h2, map_pow, splitXEquiv_X_succ]
  have hsingle_ne : (Finsupp.single (1 : Fin 2) 2) ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro heq
    have h0 := DFunLike.congr_fun heq 0
    rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Finsupp.single_eq_same] at h0
    exact one_ne_zero h0.symm
  have hQ_coeff : (splitXEquiv 2 Q).coeff (Finsupp.single 0 1) ≠ 0 := by
    rw [hQ_split, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X_same,
      MvPolynomial.coeff_X_pow, ite_eq_right hsingle_ne, add_zero]
    exact one_ne_zero
  have hQ_lead : leadingMonomial Q = Finsupp.single 0 1 := by
    refine leadingMonomial_eq_of_coeff_top hQ_coeff fun u hu ↦ ?_
    obtain ⟨k, hlt_k, hk⟩ := hu
    have hu0 : 1 ≤ u 0 := by
      fin_cases k
      · exact Nat.le_of_lt (by simpa using hk)
      · have h0 := hlt_k 0 (by decide)
        simp only [Finsupp.single_eq_same] at h0
        omega
    have hu_ne0 : Finsupp.single (0 : Fin 2) 1 ≠ u := by
      rintro rfl
      exact lt_irrefl _ hk
    have hu_ne1 : Finsupp.single (1 : Fin 2) 2 ≠ u := by
      intro heq
      have h0 := DFunLike.congr_fun heq 0
      rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
      omega
    rw [hQ_split, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X_pow, ite_eq_right hu_ne0, ite_eq_right hu_ne1, add_zero]
  have hH_coeff : (splitXEquiv 2 H).coeff (Finsupp.single 1 2) ≠ 0 := by
    rw [hH_split, MvPolynomial.coeff_X_pow, ite_eq_left rfl]
    exact one_ne_zero
  have hH_lead : leadingMonomial H = Finsupp.single 1 2 := by
    refine leadingMonomial_eq_of_coeff_top hH_coeff fun u hu ↦ ?_
    have hu_ne : Finsupp.single (1 : Fin 2) 2 ≠ u := by
      rintro rfl
      exact lexLt_irrefl _ hu
    rw [hH_split, MvPolynomial.coeff_X_pow, ite_eq_right hu_ne]
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ_coeff (by simp [h])
  have hH_ne : H ≠ 0 := fun h ↦ hH_coeff (by simp [h])
  have hlex : lexLt (leadingMonomial H) (leadingMonomial Q) := by
    rw [hH_lead, hQ_lead]
    refine ⟨0, fun m hm ↦ ?_, ?_⟩
    · exact absurd hm (Fin.not_lt_zero m)
    · rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Finsupp.single_eq_same]
      exact Nat.zero_lt_one
  have hht : polyHeight Q < polyHeight H := by
    rw [polyHeight_def, polyHeight_def, hQ_lead, hH_lead, monomialDeg_single, monomialDeg_single]
    omega
  exact ⟨Q, H, hQ_ne, hH_ne, hlex, hht⟩

end Papers.arxiv_2303_02767
end
