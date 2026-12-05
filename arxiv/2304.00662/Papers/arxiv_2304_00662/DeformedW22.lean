module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00662.DeformedWitt

import Mathlib.Tactic.Ring

/-!
# The $q$-Deformed $W(2, 2)$ Hom-Lie Algebra $\mathcal{W}^q$

This module constructs the $q$-deformed $W(2, 2)$ Hom-Lie algebra $\mathcal{W}^q$ on the
canonical finitely supported module carrier `W22Space K`
($= (\mathbb{Z} \oplus \mathbb{Z}) \to_0 K$),
together with its canonical basis $\{L_n, W_n \mid n \in \mathbb{Z}\}$, rank-two
$\mathbb{Z}$-grading $\mathcal{W}^q_n = \mathrm{span}_K \{L_n, W_n\}$ with internal
direct-sum decomposition, bilinear bracket $[L_m, L_n] = [m - n]_q L_{m + n}$,
$[L_m, W_n] = [W_m, L_n] = [m - n]_q W_{m + n}$, $[W_m, W_n] = 0$, and homogeneous degree-$k$
twisting endomorphisms $\beta_k(L_n) = (q^{n - k} + q^{k - n}) L_{n + k}$,
$\beta_k(W_n) = (q^{n - k} + q^{k - n}) W_{n + k}$.

## Main declarations

- `Papers.«arxiv-2304.00662».QDeformedWitt.W22Space`, `w22L`, `w22W`, `w22Basis`,
  `w22_smul_L_add_smul_W_eq_zero_iff`, `w22_ext_L_W`, `w22_ext_L_W₂`: carrier, canonical basis,
  coordinate independence, and linear / bilinear extensionality principles for $\mathcal{W}^q$.
- `Papers.«arxiv-2304.00662».QDeformedWitt.w22Piece`, `instDecompositionW22Piece`,
  `mem_w22Piece_iff`, `mem_w22Piece_iff_forall_ne`: rank-two $\mathbb{Z}$-grading
  $\mathcal{W}^q = \bigoplus_{n \in \mathbb{Z}} \mathrm{span}_K \{L_n, W_n\}$.
- `Papers.«arxiv-2304.00662».QDeformedWitt.w22Bracket`, `w22TwistDeg`, `w22Twist`,
  `isSkewSymmetric_w22Bracket`, `w22Bracket_self`, `isHomLie_w22_deg`, `isHomLie_w22`,
  `isGradedBracket_w22Bracket`, `isHomogeneousOp_w22TwistDeg`, `isEvenOp_w22Twist`: Hom-Lie and
  $\mathbb{Z}$-graded structures on $\mathcal{W}^q$.

## Source correspondence

- Paper: Ismail Laraiedh and Sergei Silvestrov, *Averaging operators on $q$-deformed Witt and
  $q$-deformed $W(2,2)$ algebras*, `arXiv:2304.00662v1`
  (`main.tex`).
- Example `\label{ex2}` (lines 436–476): `W22Space`, `w22L`, `w22W`, `w22Basis`, `w22Piece`,
  `instDecompositionW22Piece`, `w22Bracket`, `w22Twist`, `isSkewSymmetric_w22Bracket`,
  `w22Bracket_self`, `isHomLie_w22`, `isGradedBracket_w22Bracket`, `isHomogeneousOp_w22Twist`,
  `isEvenOp_w22Twist`.
- Example `\label{ex2modified:degk}` (lines 478–482): `w22TwistDeg`, `w22TwistDeg_L`,
  `w22TwistDeg_W`, `isHomLie_w22_deg`, `isHomogeneousOp_w22TwistDeg`.
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2304_00662

namespace QDeformedWitt

/-! ### The $q$-deformed $W(2, 2)$ Hom-Lie algebra $\mathcal{W}^q$ -/

/-- Underlying `K`-module `(ℤ ⊕ ℤ) →₀ K` of the $q$-deformed $W(2, 2)$ algebra $\mathcal{W}^q$,
realized as the canonical finitely supported free `K`-module on the basis indices `Sum.inl n`
($L_n$) and `Sum.inr n` ($W_n$). -/
abbrev W22Space (K : Type*) [Semiring K] := (ℤ ⊕ ℤ) →₀ K

section W22Semiring

variable {K : Type*} [Semiring K]

/-- Basis element $L_n \in \mathcal{W}^q$ corresponding to `Sum.inl n`. -/
noncomputable def w22L (n : ℤ) : W22Space K := Finsupp.single (Sum.inl n) 1

/-- Definitional unfolding of `w22L`. -/
theorem w22L_def (n : ℤ) : (w22L n : W22Space K) = Finsupp.single (Sum.inl n) 1 := rfl

/-- Basis element $W_n \in \mathcal{W}^q$ corresponding to `Sum.inr n`. -/
noncomputable def w22W (n : ℤ) : W22Space K := Finsupp.single (Sum.inr n) 1

/-- Definitional unfolding of `w22W`. -/
theorem w22W_def (n : ℤ) : (w22W n : W22Space K) = Finsupp.single (Sum.inr n) 1 := rfl

/-- Coordinate of `w22L n` at `Sum.inl m`. -/
@[simp, grind =]
theorem w22L_apply_inl (n m : ℤ) :
    (w22L n : W22Space K) (Sum.inl m) = if n = m then 1 else 0 := by
  simp [w22L, Finsupp.single_apply]

/-- Coordinate of `w22L n` at `Sum.inr m`. -/
@[simp, grind =]
theorem w22L_apply_inr (n m : ℤ) : (w22L n : W22Space K) (Sum.inr m) = 0 := by simp [w22L]

/-- Coordinate of `w22W n` at `Sum.inl m`. -/
@[simp, grind =]
theorem w22W_apply_inl (n m : ℤ) : (w22W n : W22Space K) (Sum.inl m) = 0 := by simp [w22W]

/-- Coordinate of `w22W n` at `Sum.inr m`. -/
@[simp, grind =]
theorem w22W_apply_inr (n m : ℤ) :
    (w22W n : W22Space K) (Sum.inr m) = if n = m then 1 else 0 := by
  simp [w22W, Finsupp.single_apply]

/-- Over a nontrivial semiring, every basis element `w22L n` is nonzero. -/
@[simp]
theorem w22L_ne_zero [Nontrivial K] (n : ℤ) : (w22L n : W22Space K) ≠ 0 :=
  fun h ↦ by simpa using DFunLike.congr_fun h (Sum.inl n)

/-- Over a nontrivial semiring, every basis element `w22W n` is nonzero. -/
@[simp]
theorem w22W_ne_zero [Nontrivial K] (n : ℤ) : (w22W n : W22Space K) ≠ 0 :=
  fun h ↦ by simpa using DFunLike.congr_fun h (Sum.inr n)

variable (K) in
/-- Over a nontrivial semiring, `n ↦ w22L n` is injective. -/
theorem w22L_injective [Nontrivial K] : Function.Injective (w22L (K := K)) :=
  fun m _ h ↦ (by simpa using DFunLike.congr_fun h (Sum.inl m) : _ = m).symm

variable (K) in
/-- Over a nontrivial semiring, `n ↦ w22W n` is injective. -/
theorem w22W_injective [Nontrivial K] : Function.Injective (w22W (K := K)) :=
  fun m _ h ↦ (by simpa using DFunLike.congr_fun h (Sum.inr m) : _ = m).symm

/-- Equality of `L`-sector basis vectors `w22L m = w22L n` over a nontrivial semiring. -/
@[simp, grind =]
theorem w22L_inj [Nontrivial K] {m n : ℤ} : (w22L m : W22Space K) = w22L n ↔ m = n :=
  (w22L_injective K).eq_iff

/-- Equality of `W`-sector basis vectors `w22W m = w22W n` over a nontrivial semiring. -/
@[simp, grind =]
theorem w22W_inj [Nontrivial K] {m n : ℤ} : (w22W m : W22Space K) = w22W n ↔ m = n :=
  (w22W_injective K).eq_iff

/-- Over a nontrivial semiring, `w22L m` and `w22W n` are distinct for all $m, n \in \mathbb{Z}$. -/
@[simp]
theorem w22L_ne_w22W [Nontrivial K] (m n : ℤ) : (w22L m : W22Space K) ≠ w22W n :=
  fun h ↦ by simpa using DFunLike.congr_fun h (Sum.inl m)

/-- A scalar multiple `c • w22L n` vanishes if and only if `c = 0`. -/
theorem w22_smul_L_eq_zero_iff {c : K} {n : ℤ} :
    c • (w22L n : W22Space K) = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa using DFunLike.congr_fun h (Sum.inl n), fun h ↦ by rw [h, zero_smul]⟩

/-- A scalar multiple `c • w22W n` vanishes if and only if `c = 0`. -/
theorem w22_smul_W_eq_zero_iff {c : K} {n : ℤ} :
    c • (w22W n : W22Space K) = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa using DFunLike.congr_fun h (Sum.inr n), fun h ↦ by rw [h, zero_smul]⟩

/-- Linear independence of `w22L m` and `w22W n`: `a • w22L m + b • w22W n = 0` holds if and only
if `a = 0` and `b = 0`. -/
@[simp, grind =]
theorem w22_smul_L_add_smul_W_eq_zero_iff {a b : K} {m n : ℤ} :
    a • (w22L m : W22Space K) + b • w22W n = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h (Sum.inl m),
    by simpa using DFunLike.congr_fun h (Sum.inr n)⟩,
    by rintro ⟨rfl, rfl⟩; simp⟩

/-- Two linear combinations `a₁ • w22L m + b₁ • w22W n` and `a₂ • w22L m + b₂ • w22W n` are equal
if and only if `a₁ = a₂` and `b₁ = b₂`. -/
theorem w22_smul_L_add_smul_W_eq_iff {a₁ b₁ a₂ b₂ : K} {m n : ℤ} :
    a₁ • (w22L m : W22Space K) + b₁ • w22W n = a₂ • w22L m + b₂ • w22W n ↔
      a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h (Sum.inl m),
    by simpa using DFunLike.congr_fun h (Sum.inr n)⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

variable (K) in
/-- Canonical `(ℤ ⊕ ℤ)`-indexed `K`-basis $\{L_n, W_n \mid n \in \mathbb{Z}\}$ of `W22Space K`. -/
noncomputable def w22Basis : Module.Basis (ℤ ⊕ ℤ) K (W22Space K) := Finsupp.basisSingleOne

variable (K) in
/-- Definitional unfolding of `w22Basis`. -/
theorem w22Basis_def : w22Basis K = Finsupp.basisSingleOne := rfl

variable (K) in
/-- Evaluating `w22Basis K` at `Sum.inl n` yields `w22L n`. -/
@[simp, grind =]
theorem w22Basis_inl (n : ℤ) : w22Basis K (Sum.inl n) = w22L n := by simp [w22Basis, w22L]

variable (K) in
/-- Evaluating `w22Basis K` at `Sum.inr n` yields `w22W n`. -/
@[simp, grind =]
theorem w22Basis_inr (n : ℤ) : w22Basis K (Sum.inr n) = w22W n := by simp [w22Basis, w22W]

variable (K) in
/-- Coordinate functional of `w22Basis K` at `idx : ℤ ⊕ ℤ`. -/
@[simp, grind =]
theorem w22Basis_repr_apply (x : W22Space K) (idx : ℤ ⊕ ℤ) :
    (w22Basis K).repr x idx = x idx := rfl

/-- Two `K`-linear maps out of `W22Space K` are equal if they agree on all basis elements `w22L n`
and `w22W n`. -/
theorem w22_ext_L_W {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : W22Space K →ₗ[K] M}
    (hL : ∀ n : ℤ, f (w22L n) = g (w22L n))
    (hW : ∀ n : ℤ, f (w22W n) = g (w22W n)) : f = g :=
  (w22Basis K).ext fun idx ↦ by
    rcases idx with n | n
    · simpa only [w22Basis_inl] using hL n
    · simpa only [w22Basis_inr] using hW n

end W22Semiring

/-- Two `K`-bilinear maps on `W22Space K` are equal if they agree on all four sector pairs
`(w22L m, w22L n)`, `(w22L m, w22W n)`, `(w22W m, w22L n)`, and `(w22W m, w22W n)`. -/
theorem w22_ext_L_W₂ {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]
    {B₁ B₂ : W22Space K →ₗ[K] W22Space K →ₗ[K] M}
    (hLL : ∀ m n : ℤ, B₁ (w22L m) (w22L n) = B₂ (w22L m) (w22L n))
    (hLW : ∀ m n : ℤ, B₁ (w22L m) (w22W n) = B₂ (w22L m) (w22W n))
    (hWL : ∀ m n : ℤ, B₁ (w22W m) (w22L n) = B₂ (w22W m) (w22L n))
    (hWW : ∀ m n : ℤ, B₁ (w22W m) (w22W n) = B₂ (w22W m) (w22W n)) : B₁ = B₂ :=
  w22_ext_L_W
    (fun m ↦ w22_ext_L_W (hLL m) (hLW m))
    (fun m ↦ w22_ext_L_W (hWL m) (hWW m))

section W22Grading

variable {K : Type*} [CommRing K]

variable (K) in
/-- Homogeneous degree-$n$ submodule $\mathcal{W}^q_n = \mathrm{span}_K \{L_n, W_n\}$ of
`W22Space K`. -/
noncomputable def w22Piece (n : ℤ) : Submodule K (W22Space K) :=
  Submodule.span K {w22L n, w22W n}

variable (K) in
/-- Definitional unfolding of `w22Piece`. -/
theorem w22Piece_def (n : ℤ) : w22Piece K n = Submodule.span K {w22L n, w22W n} := rfl

variable (K) in
/-- Every `L`-sector basis vector `w22L n` belongs to `w22Piece K n`. -/
theorem w22L_mem_w22Piece (n : ℤ) : w22L n ∈ w22Piece K n :=
  Submodule.subset_span (Set.mem_insert (w22L n) {w22W n})

variable (K) in
/-- Every `W`-sector basis vector `w22W n` belongs to `w22Piece K n`. -/
theorem w22W_mem_w22Piece (n : ℤ) : w22W n ∈ w22Piece K n :=
  Submodule.subset_span (Set.mem_insert_of_mem (w22L n) rfl)

/-- An element `x : W22Space K` belongs to `w22Piece K n` if and only if
`x = a • w22L n + b • w22W n` for some scalars `a, b : K`. -/
@[simp, grind =]
theorem mem_w22Piece_iff {n : ℤ} {x : W22Space K} :
    x ∈ w22Piece K n ↔ ∃ a b : K, x = a • w22L n + b • w22W n := by
  rw [w22Piece_def, Submodule.mem_span_pair]
  exact exists₂_congr fun _ _ ↦ eq_comm

/-- Coordinate characterization of `w22Piece K n`: an element belongs to `w22Piece K n` if and
only if all `L`- and `W`-coordinates outside degree `n` vanish. -/
theorem mem_w22Piece_iff_forall_ne {n : ℤ} {x : W22Space K} :
    x ∈ w22Piece K n ↔ ∀ m ≠ n, x (Sum.inl m) = 0 ∧ x (Sum.inr m) = 0 := by
  rw [mem_w22Piece_iff]
  constructor
  · rintro ⟨a, b, rfl⟩ m hm
    simp [Ne.symm hm]
  · intro h
    refine ⟨x (Sum.inl n), x (Sum.inr n), Finsupp.ext fun idx ↦ ?_⟩
    rcases idx with m | m
    · by_cases hmn : m = n
      · subst hmn
        simp
      · simp [(h m hmn).1, Ne.symm hmn]
    · by_cases hmn : m = n
      · subst hmn
        simp
      · simp [(h m hmn).2, Ne.symm hmn]

/-- Canonical expansion `x = x (Sum.inl n) • w22L n + x (Sum.inr n) • w22W n` for
`x ∈ w22Piece K n`. -/
theorem eq_apply_smul_of_mem_w22Piece {n : ℤ} {x : W22Space K} (hx : x ∈ w22Piece K n) :
    x = x (Sum.inl n) • w22L n + x (Sum.inr n) • w22W n := by
  rcases mem_w22Piece_iff.mp hx with ⟨a, b, rfl⟩
  simp

variable (K) in
/-- Internal direct-sum decomposition
$\mathcal{W}^q = \bigoplus_{n \in \mathbb{Z}} \mathcal{W}^q_n$ of `W22Space K` into its rank-two
homogeneous pieces `w22Piece K n`. -/
noncomputable instance instDecompositionW22Piece : DirectSum.Decomposition (w22Piece K) :=
  let decompMap : W22Space K →ₗ[K] ⨁ i : ℤ, w22Piece K i :=
    (w22Basis K).constr K fun idx ↦
      match idx with
      | Sum.inl n =>
        DirectSum.lof K ℤ (fun i ↦ w22Piece K i) n ⟨w22L n, w22L_mem_w22Piece K n⟩
      | Sum.inr n =>
        DirectSum.lof K ℤ (fun i ↦ w22Piece K i) n ⟨w22W n, w22W_mem_w22Piece K n⟩
  have hdecompL : ∀ n : ℤ,
      decompMap (w22L n) =
        DirectSum.lof K ℤ (fun i ↦ w22Piece K i) n ⟨w22L n, w22L_mem_w22Piece K n⟩ := fun n ↦
    (congrArg decompMap (w22Basis_inl K n).symm).trans ((w22Basis K).constr_basis K _ (Sum.inl n))
  have hdecompW : ∀ n : ℤ,
      decompMap (w22W n) =
        DirectSum.lof K ℤ (fun i ↦ w22Piece K i) n ⟨w22W n, w22W_mem_w22Piece K n⟩ := fun n ↦
    (congrArg decompMap (w22Basis_inr K n).symm).trans ((w22Basis K).constr_basis K _ (Sum.inr n))
  DirectSum.Decomposition.ofLinearMap (w22Piece K) decompMap
    (w22_ext_L_W
      (fun n ↦ by rw [LinearMap.comp_apply, hdecompL n]; simp)
      (fun n ↦ by rw [LinearMap.comp_apply, hdecompW n]; simp))
    (DirectSum.linearMap_ext K fun n ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
      rcases mem_w22Piece_iff.mp hx with ⟨a, b, rfl⟩
      have hsub :
          (⟨a • w22L n + b • w22W n, hx⟩ : w22Piece K n) =
            a • ⟨w22L n, w22L_mem_w22Piece K n⟩ + b • ⟨w22W n, w22W_mem_w22Piece K n⟩ := rfl
      rw [hsub, map_add, map_smul, map_smul]
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.id_apply]
      rw [hdecompL n, hdecompW n, ← DirectSum.lof_eq_of K, ← map_smul, ← map_smul, ← map_add])

end W22Grading

section W22HomLie

variable {K : Type*} [Field K]

variable (K) in
/-- Bilinear bracket on `W22Space K` defined on basis elements by
`[L_m, L_n] = [m - n]_q L_{m + n}`, `[L_m, W_n] = [m - n]_q W_{m + n}`,
`[W_m, L_n] = [m - n]_q W_{m + n}`, and `[W_m, W_n] = 0`. -/
noncomputable def w22Bracket (q : K) : W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  (w22Basis K).constr K fun i ↦
    (w22Basis K).constr K fun j ↦
      match i, j with
      | Sum.inl m, Sum.inl n => qBracket q (m - n) • w22L (m + n)
      | Sum.inl m, Sum.inr n => qBracket q (m - n) • w22W (m + n)
      | Sum.inr m, Sum.inl n => qBracket q (m - n) • w22W (m + n)
      | Sum.inr _, Sum.inr _ => 0

variable (K) in
/-- Definitional unfolding of `w22Bracket`. -/
theorem w22Bracket_def (q : K) :
    w22Bracket K q =
      (w22Basis K).constr K fun i ↦
        (w22Basis K).constr K fun j ↦
          match i, j with
          | Sum.inl m, Sum.inl n => qBracket q (m - n) • w22L (m + n)
          | Sum.inl m, Sum.inr n => qBracket q (m - n) • w22W (m + n)
          | Sum.inr m, Sum.inl n => qBracket q (m - n) • w22W (m + n)
          | Sum.inr _, Sum.inr _ => 0 := rfl

/-- Evaluation `[L_m, L_n] = [m - n]_q L_{m + n}` in `W22Space K`. -/
@[simp, grind =]
theorem w22Bracket_L_L (q : K) (m n : ℤ) :
    w22Bracket K q (w22L m) (w22L n) = qBracket q (m - n) • w22L (m + n) := by
  rw [w22Bracket, ← w22Basis_inl K m, ← w22Basis_inl K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]

/-- Evaluation `[L_m, W_n] = [m - n]_q W_{m + n}` in `W22Space K`. -/
@[simp, grind =]
theorem w22Bracket_L_W (q : K) (m n : ℤ) :
    w22Bracket K q (w22L m) (w22W n) = qBracket q (m - n) • w22W (m + n) := by
  rw [w22Bracket, ← w22Basis_inl K m, ← w22Basis_inr K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]

/-- Evaluation `[W_m, L_n] = [m - n]_q W_{m + n}` in `W22Space K`. -/
@[simp, grind =]
theorem w22Bracket_W_L (q : K) (m n : ℤ) :
    w22Bracket K q (w22W m) (w22L n) = qBracket q (m - n) • w22W (m + n) := by
  rw [w22Bracket, ← w22Basis_inr K m, ← w22Basis_inl K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]

/-- Evaluation `[W_m, W_n] = 0` in `W22Space K`. -/
@[simp, grind =]
theorem w22Bracket_W_W (q : K) (m n : ℤ) :
    w22Bracket K q (w22W m) (w22W n) = 0 := by
  rw [w22Bracket, ← w22Basis_inr K m, ← w22Basis_inr K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]

variable (K) in
/-- Homogeneous degree-$k$ twisting endomorphism $\beta_k$ on `W22Space K`, mapping
$L_n \mapsto (q^{n - k} + q^{k - n}) L_{n + k}$ and
$W_n \mapsto (q^{n - k} + q^{k - n}) W_{n + k}$. -/
noncomputable def w22TwistDeg (q : K) (k : ℤ) : Module.End K (W22Space K) :=
  (w22Basis K).constr K fun i ↦
    match i with
    | Sum.inl n => (q ^ (n - k) + q ^ (k - n)) • w22L (n + k)
    | Sum.inr n => (q ^ (n - k) + q ^ (k - n)) • w22W (n + k)

variable (K) in
/-- Definitional unfolding of `w22TwistDeg`. -/
theorem w22TwistDeg_def (q : K) (k : ℤ) :
    w22TwistDeg K q k =
      (w22Basis K).constr K fun i ↦
        match i with
        | Sum.inl n => (q ^ (n - k) + q ^ (k - n)) • w22L (n + k)
        | Sum.inr n => (q ^ (n - k) + q ^ (k - n)) • w22W (n + k) := rfl

/-- Evaluation of `w22TwistDeg K q k` on `w22L n`. -/
@[simp, grind =]
theorem w22TwistDeg_L (q : K) (k n : ℤ) :
    w22TwistDeg K q k (w22L n) = (q ^ (n - k) + q ^ (k - n)) • w22L (n + k) := by
  rw [w22TwistDeg, ← w22Basis_inl K n, (w22Basis K).constr_basis]

/-- Evaluation of `w22TwistDeg K q k` on `w22W n`. -/
@[simp, grind =]
theorem w22TwistDeg_W (q : K) (k n : ℤ) :
    w22TwistDeg K q k (w22W n) = (q ^ (n - k) + q ^ (k - n)) • w22W (n + k) := by
  rw [w22TwistDeg, ← w22Basis_inr K n, (w22Basis K).constr_basis]

variable (K) in
/-- Standard even (degree-$0$) twisting endomorphism $\alpha = \beta_0$ on `W22Space K`, mapping
$L_n \mapsto (q^n + q^{-n}) L_n$ and $W_n \mapsto (q^n + q^{-n}) W_n$. -/
noncomputable def w22Twist (q : K) : Module.End K (W22Space K) :=
  w22TwistDeg K q 0

variable (K) in
/-- Definitional unfolding of `w22Twist` as `w22TwistDeg K q 0`. -/
theorem w22Twist_def (q : K) : w22Twist K q = w22TwistDeg K q 0 := rfl

/-- Specialization of `w22TwistDeg` at degree $k = 0$ to `w22Twist`. -/
@[simp, grind =]
theorem w22TwistDeg_zero (q : K) : w22TwistDeg K q 0 = w22Twist K q := rfl

/-- Evaluation of `w22Twist K q` on `w22L n`. -/
@[simp, grind =]
theorem w22Twist_L (q : K) (n : ℤ) :
    w22Twist K q (w22L n) = (q ^ n + q ^ (-n)) • w22L n := by
  rw [w22Twist_def, w22TwistDeg_L, sub_zero, zero_sub, add_zero]

/-- Evaluation of `w22Twist K q` on `w22W n`. -/
@[simp, grind =]
theorem w22Twist_W (q : K) (n : ℤ) :
    w22Twist K q (w22W n) = (q ^ n + q ^ (-n)) • w22W n := by
  rw [w22Twist_def, w22TwistDeg_W, sub_zero, zero_sub, add_zero]

variable (K) in
/-- The $q$-deformed $W(2, 2)$ bracket `w22Bracket K q` is skew-symmetric for every $q \in K$. -/
theorem isSkewSymmetric_w22Bracket (q : K) : HomBracket.IsSkewSymmetric (w22Bracket K q) := by
  have hflip : w22Bracket K q = -(w22Bracket K q).flip :=
    w22_ext_L_W₂
      (fun m n ↦ by
        simp only [LinearMap.neg_apply, LinearMap.flip_apply, w22Bracket_L_L, add_comm n m,
          qBracket_sub_comm q n m, neg_neg, neg_smul])
      (fun m n ↦ by
        simp only [LinearMap.neg_apply, LinearMap.flip_apply, w22Bracket_L_W, w22Bracket_W_L,
          add_comm n m, qBracket_sub_comm q n m, neg_neg, neg_smul])
      (fun m n ↦ by
        simp only [LinearMap.neg_apply, LinearMap.flip_apply, w22Bracket_W_L, w22Bracket_L_W,
          add_comm n m, qBracket_sub_comm q n m, neg_neg, neg_smul])
      (fun m n ↦ by simp)
  exact ⟨fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hflip x) y⟩

attribute [instance] isSkewSymmetric_w22Bracket

/-- Every diagonal bracket `w22Bracket K q x x` vanishes (in arbitrary characteristic). -/
@[simp, grind =]
theorem w22Bracket_self (q : K) (x : W22Space K) : w22Bracket K q x x = 0 :=
  alternating_of_finsupp (w22Bracket K q)
    (fun idx ↦ by
      rcases idx with n | n
      · change w22Bracket K q (w22L n) (w22L n) = 0
        simp
      · change w22Bracket K q (w22W n) (w22W n) = 0
        simp)
    x

private lemma w22_homJacobi_smul {q : K} (hq : q ≠ 0) (k l m n : ℤ) (v : ℤ → W22Space K) :
    (qBracket q (m - n) *
        ((q ^ (l - k) + q ^ (k - l)) * qBracket q (l + k - (m + n)))) • v (l + k + (m + n)) +
      (qBracket q (n - l) *
        ((q ^ (m - k) + q ^ (k - m)) * qBracket q (m + k - (n + l)))) • v (m + k + (n + l)) +
      (qBracket q (l - m) *
        ((q ^ (n - k) + q ^ (k - n)) * qBracket q (n + k - (l + m)))) • v (n + k + (l + m)) =
      0 := by
  have idx₁ : l + k + (m + n) = l + m + n + k := by omega
  have idx₂ : m + k + (n + l) = l + m + n + k := by omega
  have idx₃ : n + k + (l + m) = l + m + n + k := by omega
  rw [idx₁, idx₂, idx₃, ← add_smul, ← add_smul]
  have hsum :
      qBracket q (m - n) * ((q ^ (l - k) + q ^ (k - l)) * qBracket q (l + k - (m + n))) +
        qBracket q (n - l) * ((q ^ (m - k) + q ^ (k - m)) * qBracket q (m + k - (n + l))) +
        qBracket q (l - m) * ((q ^ (n - k) + q ^ (k - n)) * qBracket q (n + k - (l + m))) = 0 := by
    calc
      _ = (q ^ (l - k) + q ^ (k - l)) * qBracket q (m - n) * qBracket q (l + k - (m + n)) +
            (q ^ (m - k) + q ^ (k - m)) * qBracket q (n - l) * qBracket q (m + k - (n + l)) +
            (q ^ (n - k) + q ^ (k - n)) * qBracket q (l - m) * qBracket q (n + k - (l + m)) := by
        ring
      _ = 0 := qBracket_homJacobi_sum hq k l m n
  rw [hsum, zero_smul]

/-- For every nonzero $q \in K$ and every integer degree $k \in \mathbb{Z}$,
`(W22Space K, w22Bracket K q, w22TwistDeg K q k)` is a Hom-Lie algebra. -/
theorem isHomLie_w22_deg {q : K} {k : ℤ} (hq : q ≠ 0) :
    HomBracket.IsHomLie (w22Bracket K q) (w22TwistDeg K q k) := by
  refine isHomLie_of_basis (w22Basis K) fun i j p ↦ ?_
  rcases i with l | l <;> rcases j with m | m <;> rcases p with n | n
  · simp only [w22Basis_inl, w22TwistDeg_L, w22Bracket_L_L, map_smul, LinearMap.smul_apply,
      smul_smul]
    exact w22_homJacobi_smul hq k l m n w22L
  · simp only [w22Basis_inl, w22Basis_inr, w22TwistDeg_L, w22TwistDeg_W, w22Bracket_L_L,
      w22Bracket_L_W, w22Bracket_W_L, map_smul, LinearMap.smul_apply, smul_smul]
    exact w22_homJacobi_smul hq k l m n w22W
  · simp only [w22Basis_inl, w22Basis_inr, w22TwistDeg_L, w22TwistDeg_W, w22Bracket_L_L,
      w22Bracket_L_W, w22Bracket_W_L, map_smul, LinearMap.smul_apply, smul_smul]
    exact w22_homJacobi_smul hq k l m n w22W
  · simp
  · simp only [w22Basis_inl, w22Basis_inr, w22TwistDeg_L, w22TwistDeg_W, w22Bracket_L_L,
      w22Bracket_L_W, w22Bracket_W_L, map_smul, LinearMap.smul_apply, smul_smul]
    exact w22_homJacobi_smul hq k l m n w22W
  · simp
  · simp
  · simp

/-- For every nonzero $q \in K$, `(W22Space K, w22Bracket K q, w22Twist K q)` is a Hom-Lie
algebra. -/
theorem isHomLie_w22 {q : K} (hq : q ≠ 0) :
    HomBracket.IsHomLie (w22Bracket K q) (w22Twist K q) :=
  isHomLie_w22_deg (k := 0) hq

/-- Explicit expansion of `w22Bracket K q` on homogeneous linear combinations
`a₁ • w22L m + b₁ • w22W m` and `a₂ • w22L n + b₂ • w22W n`. -/
theorem w22Bracket_linearComb (q : K) (m n : ℤ) (a₁ b₁ a₂ b₂ : K) :
    w22Bracket K q (a₁ • w22L m + b₁ • w22W m) (a₂ • w22L n + b₂ • w22W n) =
      (a₁ * a₂ * qBracket q (m - n)) • w22L (m + n) +
        ((a₁ * b₂ + b₁ * a₂) * qBracket q (m - n)) • w22W (m + n) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, w22Bracket_L_L,
    w22Bracket_L_W, w22Bracket_W_L, w22Bracket_W_W, smul_zero, add_zero, smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 1 <;> (congr 1; ring)

variable (K) in
/-- The $q$-deformed $W(2, 2)$ bracket `w22Bracket K q` is $\mathbb{Z}$-graded with respect to
`w22Piece K`. -/
theorem isGradedBracket_w22Bracket (q : K) :
    HomBracket.IsGradedBracket (w22Piece K) (w22Bracket K q) where
  bracket_mem {m n _ _} hx hy := by
    rcases mem_w22Piece_iff.mp hx with ⟨a₁, b₁, rfl⟩
    rcases mem_w22Piece_iff.mp hy with ⟨a₂, b₂, rfl⟩
    rw [mem_w22Piece_iff]
    exact ⟨a₁ * a₂ * qBracket q (m - n), (a₁ * b₂ + b₁ * a₂) * qBracket q (m - n),
      w22Bracket_linearComb q m n a₁ b₁ a₂ b₂⟩

attribute [instance] isGradedBracket_w22Bracket

variable (K) in
/-- The twisting endomorphism `w22TwistDeg K q k` is homogeneous of degree $k$ with respect to
`w22Piece K`. -/
theorem isHomogeneousOp_w22TwistDeg (q : K) (k : ℤ) :
    HomBracket.IsHomogeneousOp (w22Piece K) (w22TwistDeg K q k) k where
  map_mem {m _} hx := by
    rcases mem_w22Piece_iff.mp hx with ⟨a, b, rfl⟩
    rw [mem_w22Piece_iff]
    refine ⟨a * (q ^ (m - k) + q ^ (k - m)), b * (q ^ (m - k) + q ^ (k - m)), ?_⟩
    rw [map_add, map_smul, map_smul, w22TwistDeg_L, w22TwistDeg_W, smul_smul, smul_smul]

attribute [instance] isHomogeneousOp_w22TwistDeg

variable (K) in
/-- The standard twisting map `w22Twist K q` is homogeneous of degree $0$ with respect to
`w22Piece K`. -/
theorem isHomogeneousOp_w22Twist (q : K) :
    HomBracket.IsHomogeneousOp (w22Piece K) (w22Twist K q) 0 :=
  isHomogeneousOp_w22TwistDeg K q 0

attribute [instance] isHomogeneousOp_w22Twist

variable (K) in
/-- The standard twisting map `w22Twist K q` is an even operator with respect to `w22Piece K`. -/
theorem isEvenOp_w22Twist (q : K) :
    HomBracket.IsEvenOp (w22Piece K) (w22Twist K q) :=
  isHomogeneousOp_w22Twist K q

/-- Non-abelianness witness `[L_1, L_0] = L_1 ≠ 0` showing `w22Bracket K q ≠ 0` for every
nonzero $q \in K$. -/
theorem w22Bracket_ne_zero {q : K} (hq : q ≠ 0) : w22Bracket K q ≠ 0 := by
  intro h
  have h10 : w22Bracket K q (w22L 1) (w22L 0) = 0 := by simp [h]
  rw [w22Bracket_L_L, sub_zero, qBracket_one_index hq, one_smul, add_zero] at h10
  exact w22L_ne_zero 1 h10

end W22HomLie


end QDeformedWitt

end Papers.arxiv_2304_00662
