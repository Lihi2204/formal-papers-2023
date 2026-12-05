module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine addition law on semigroups", arXiv:2304.14146 (v1),
   https://arxiv.org/abs/2304.14146v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Functional Equations, Semigroup Ideals, and Piecewise Builders

This module formalizes the setup, notations, functional equation predicates, semigroup null
ideals, Ebanks prime-like residual sets, and piecewise solution constructors from Sections 1, 2,
and 4 of Ahmed Jafar, Omar Ajebbar, and Elhoucien Elqorachi, *A Kannappan-sine addition law on
semigroups* (`arXiv:2304.14146v1`).

## Main declarations

- **Semigroup function classes**:
  - `Papers.arxiv_2304_14146.IsAdditive`: complex-valued additive maps `A (x * y) = A x + A y`.
  - `Papers.arxiv_2304_14146.IsMultiplicative`: complex-valued multiplicative maps
    `χ (x * y) = χ x * χ y`.
  - `Papers.arxiv_2304_14146.IsExponential`: non-zero multiplicative maps (`χ ≠ 0`).
  - `Papers.arxiv_2304_14146.IsCentral`: central maps `f (x * y) = f (y * x)`.
  - `Papers.arxiv_2304_14146.IsAbelian`: permutation-invariant product maps
    `f (x_1 * ... * x_n) = f (x_{σ 1} * ... * x_{σ n})`, together with the two-generator
    characterization `Papers.arxiv_2304_14146.isAbelian_iff_central_and_right_comm`.
- **Null ideals, product sets, and prime-like residuals**:
  - `Papers.arxiv_2304_14146.zeroIdeal`: the null space `I_χ = {x : S | χ x = 0}`.
  - `Papers.arxiv_2304_14146.nonZeroSubsemigroup`: the subsemigroup `S \ I_χ` for multiplicative
    `χ`.
  - `Papers.arxiv_2304_14146.sqSet`, `Papers.arxiv_2304_14146.sqSetMulRight`: product sets
    `T^2` and `T^2 * z₀`.
  - `Papers.arxiv_2304_14146.primeResidual`: the residual subset `P_χ ⊆ I_χ \ I_χ^2`.
  - `Papers.arxiv_2304_14146.mul_left_mem_primeResidual`,
    `Papers.arxiv_2304_14146.mul_right_mem_primeResidual`,
    `Papers.arxiv_2304_14146.mul_sandwich_mem_primeResidual`: invariance of `P_χ` under left,
    right, and two-sided multiplication by elements of `S \ I_χ`.
- **Piecewise constructors and functional equations**:
  - `Papers.arxiv_2304_14146.kannappanEbanksPiecewise`,
    `Papers.arxiv_2304_14146.outsideSqMulRightPiecewise`.
  - `Papers.arxiv_2304_14146.IsSineAddLaw`, `Papers.arxiv_2304_14146.IsKannappanSineLaw`,
    `Papers.arxiv_2304_14146.IsKannappanMulLaw`,
    `Papers.arxiv_2304_14146.IsKannappanSineSubLaw`,
    `Papers.arxiv_2304_14146.IsKannappanAddLaw`,
    `Papers.arxiv_2304_14146.IsKannappanSpecialSineLaw`.

## Source correspondence

- **Section 1, Eqs. (1.1)–(1.4)** (`\label{1}`,
  lines 79–120): `IsSineAddLaw`, `IsKannappanSineLaw`, `IsKannappanMulLaw`,
  `IsKannappanSineSubLaw`.
- **Section 2, Set up, notations and terminology** (lines 122–162): `IsAdditive`,
  `IsMultiplicative`, `IsExponential`, `zeroIdeal`, `nonZeroSubsemigroup`, `IsCentral`,
  `IsAbelian`, `IsAdditive.isAbelian`, `IsMultiplicative.isAbelian`, `sqSet`, `sqSetMulRight`,
  `primeResidual`.
- **Section 2, Lemma 2.1** (`\label{eb}`, lines 164–170): `mul_left_mem_primeResidual`,
  `mul_right_mem_primeResidual`, `mul_sandwich_mem_primeResidual`.
- **Section 3, Eq. (3.1)** (`\label{78}`, line 186): `IsKannappanAddLaw`.
- **Section 4, Eq. (4.7) & Formula (4.8)** (`\label{bb}`, lines 346–363):
  `IsKannappanSpecialSineLaw`, `kannappanEbanksPiecewise`.
- **Section 4, Theorem 4.4(6)** (`\label{t1}`, lines 520–525): `outsideSqMulRightPiecewise`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_14146

section FunctionClasses

variable {S : Type*} [Semigroup S]

/-- A complex-valued function `A : S → ℂ` on a semigroup `S` is additive if
`A (x * y) = A x + A y` for all `x, y : S`. -/
def IsAdditive (A : S → ℂ) : Prop := ∀ x y : S, A (x * y) = A x + A y

theorem isAdditive_def (A : S → ℂ) : IsAdditive A = (∀ x y : S, A (x * y) = A x + A y) := rfl

@[simp, grind =] theorem isAdditive_iff {A : S → ℂ} :
    IsAdditive A ↔ ∀ x y : S, A (x * y) = A x + A y := Iff.rfl

/-- The identically zero function on `S` is additive. -/
theorem isAdditive_zero : IsAdditive (0 : S → ℂ) := fun _ _ ↦ by simp

/-- Pointwise sums of additive functions on `S` are additive. -/
theorem IsAdditive.add {A B : S → ℂ} (hA : IsAdditive A) (hB : IsAdditive B) :
    IsAdditive (A + B) := fun x y ↦ by
  simp only [Pi.add_apply, hA x y, hB x y]
  ring

/-- Scalar multiples of additive functions on `S` are additive. -/
theorem IsAdditive.smul {A : S → ℂ} (hA : IsAdditive A) (c : ℂ) :
    IsAdditive (c • A) := fun x y ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hA x y]
  ring

/-- A complex-valued function `χ : S → ℂ` on a semigroup `S` is multiplicative if
`χ (x * y) = χ x * χ y` for all `x, y : S`. -/
def IsMultiplicative (χ : S → ℂ) : Prop := ∀ x y : S, χ (x * y) = χ x * χ y

theorem isMultiplicative_def (χ : S → ℂ) :
    IsMultiplicative χ = (∀ x y : S, χ (x * y) = χ x * χ y) := rfl

@[simp, grind =] theorem isMultiplicative_iff {χ : S → ℂ} :
    IsMultiplicative χ ↔ ∀ x y : S, χ (x * y) = χ x * χ y := Iff.rfl

/-- The identically zero function on `S` is multiplicative. -/
theorem isMultiplicative_zero : IsMultiplicative (0 : S → ℂ) := fun _ _ ↦ by simp

/-- The constant function `1` on `S` is multiplicative. -/
theorem isMultiplicative_const_one : IsMultiplicative (fun _ : S ↦ (1 : ℂ)) := fun _ _ ↦ by simp

/-- Bundles a multiplicative function `χ : S → ℂ` as a semigroup homomorphism `S →ₙ* ℂ`. -/
def IsMultiplicative.toMulHom {χ : S → ℂ} (hχ : IsMultiplicative χ) : S →ₙ* ℂ where
  toFun := χ
  map_mul' := hχ

@[simp, grind =] theorem toMulHom_apply {χ : S → ℂ} (hχ : IsMultiplicative χ) (x : S) :
    hχ.toMulHom x = χ x := rfl

/-- A complex-valued function `χ : S → ℂ` on a semigroup `S` is exponential if it is
multiplicative and not identically zero (`χ ≠ 0`). -/
def IsExponential (χ : S → ℂ) : Prop := IsMultiplicative χ ∧ χ ≠ 0

theorem isExponential_def (χ : S → ℂ) :
    IsExponential χ = (IsMultiplicative χ ∧ χ ≠ 0) := rfl

@[simp, grind =] theorem isExponential_iff {χ : S → ℂ} :
    IsExponential χ ↔ IsMultiplicative χ ∧ χ ≠ 0 := Iff.rfl

/-- A complex-valued function `f : S → ℂ` on a semigroup `S` is central if
`f (x * y) = f (y * x)` for all `x, y : S`. -/
def IsCentral (f : S → ℂ) : Prop := ∀ x y : S, f (x * y) = f (y * x)

theorem isCentral_def (f : S → ℂ) : IsCentral f = (∀ x y : S, f (x * y) = f (y * x)) := rfl

@[simp, grind =] theorem isCentral_iff {f : S → ℂ} :
    IsCentral f ↔ ∀ x y : S, f (x * y) = f (y * x) := Iff.rfl

/-- The identically zero function on `S` is central. -/
theorem isCentral_zero : IsCentral (0 : S → ℂ) := fun _ _ ↦ rfl

/-- Left-associated semigroup product of a head element `a : S` followed by a list `l : List S`. -/
def headTailProd : S → List S → S
  | a, [] => a
  | a, b :: l => headTailProd (a * b) l

@[simp, grind =] theorem headTailProd_nil (a : S) : headTailProd a [] = a := rfl

@[simp, grind =] theorem headTailProd_cons (a b : S) (l : List S) :
    headTailProd a (b :: l) = headTailProd (a * b) l := rfl

/-- Left-associated product of a nonempty finite tuple `x : Fin (n + 1) → S` in a semigroup. -/
def finProd {n : ℕ} (x : Fin (n + 1) → S) : S :=
  headTailProd (x 0) (List.ofFn (Fin.tail x))

/-- A complex-valued function `f : S → ℂ` on a semigroup `S` is abelian if
`f (x_1 * ... * x_n) = f (x_{σ 1} * ... * x_{σ n})` for every `n ≥ 1`, every tuple
`x : Fin (n + 1) → S`, and every permutation `σ : Equiv.Perm (Fin (n + 1))`. -/
def IsAbelian (f : S → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → S) (σ : Equiv.Perm (Fin (n + 1))),
    f (finProd x) = f (finProd (x ∘ σ))

theorem isAbelian_def (f : S → ℂ) :
    IsAbelian f =
      ∀ (n : ℕ) (x : Fin (n + 1) → S) (σ : Equiv.Perm (Fin (n + 1))),
        f (finProd x) = f (finProd (x ∘ σ)) := rfl

@[simp, grind =] theorem isAbelian_iff {f : S → ℂ} :
    IsAbelian f ↔
      ∀ (n : ℕ) (x : Fin (n + 1) → S) (σ : Equiv.Perm (Fin (n + 1))),
        f (finProd x) = f (finProd (x ∘ σ)) := Iff.rfl

/-- Every abelian function `f : S → ℂ` is central. -/
theorem IsAbelian.isCentral {f : S → ℂ} (hf : IsAbelian f) : IsCentral f := by
  intro a b
  let x : Fin 2 → S := ![a, b]
  have h := hf 1 x (Equiv.swap 0 1)
  have hlhs : finProd x = a * b := rfl
  have hrhs : finProd (x ∘ Equiv.swap (0 : Fin 2) 1) = b * a := rfl
  rwa [hlhs, hrhs] at h

/-- Every abelian function `f : S → ℂ` satisfies `f (a * b * c) = f (a * c * b)`. -/
theorem IsAbelian.right_comm {f : S → ℂ} (hf : IsAbelian f) (a b c : S) :
    f (a * b * c) = f (a * c * b) := by
  let x : Fin 3 → S := ![a, b, c]
  have h := hf 2 x (Equiv.swap 1 2)
  have hlhs : finProd x = a * b * c := rfl
  have hrhs : finProd (x ∘ Equiv.swap (1 : Fin 3) 2) = a * c * b := rfl
  rwa [hlhs, hrhs] at h

private lemma headTailProd_right_comm {f : S → ℂ}
    (hcomm : ∀ a b c : S, f (a * b * c) = f (a * c * b)) (l : List S) :
    ∀ a b c : S, f (headTailProd (a * b * c) l) = f (headTailProd (a * c * b) l) := by
  induction l with
  | nil => exact hcomm
  | cons d l ih =>
    intro a b c
    simp only [headTailProd_cons]
    have h1 : a * b * c * d = a * (b * c) * d := by simp only [mul_assoc]
    have h2 : a * d * (b * c) = a * d * b * c := by simp only [mul_assoc]
    have h3 : a * d * c * b = a * d * (c * b) := by simp only [mul_assoc]
    have h4 : a * (c * b) * d = a * c * b * d := by simp only [mul_assoc]
    calc
      f (headTailProd (a * b * c * d) l) = f (headTailProd (a * (b * c) * d) l) := by rw [h1]
      _ = f (headTailProd (a * d * (b * c)) l) := ih a (b * c) d
      _ = f (headTailProd (a * d * b * c) l) := by rw [h2]
      _ = f (headTailProd (a * d * c * b) l) := ih (a * d) b c
      _ = f (headTailProd (a * d * (c * b)) l) := by rw [h3]
      _ = f (headTailProd (a * (c * b) * d) l) := ih a d (c * b)
      _ = f (headTailProd (a * c * b * d) l) := by rw [h4]

private lemma headTailProd_perm_tail {f : S → ℂ}
    (hcomm : ∀ a b c : S, f (a * b * c) = f (a * c * b)) {l₁ l₂ : List S}
    (hp : l₁.Perm l₂) : ∀ a : S, f (headTailProd a l₁) = f (headTailProd a l₂) := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro a
    exact ih (a * x)
  | swap x y l =>
    intro a
    exact headTailProd_right_comm hcomm l a y x
  | trans _ _ ih₁ ih₂ =>
    intro a
    exact (ih₁ a).trans (ih₂ a)

private lemma headTailProd_rot3 {f : S → ℂ}
    (hcent : IsCentral f) (hcomm : ∀ a b c : S, f (a * b * c) = f (a * c * b)) (l : List S) :
    ∀ a d b : S, f (headTailProd (a * d * b) l) = f (headTailProd (d * a * b) l) := by
  induction l with
  | nil =>
    intro a d b
    simp only [headTailProd_nil]
    rw [hcomm a d b, hcent (a * b) d, mul_assoc]
  | cons e l ih =>
    intro a d b
    simp only [headTailProd_cons]
    have h1 : a * d * b * e = a * d * (b * e) := by simp only [mul_assoc]
    have h2 : d * a * (b * e) = d * a * b * e := by simp only [mul_assoc]
    calc
      f (headTailProd (a * d * b * e) l) = f (headTailProd (a * d * (b * e)) l) := by rw [h1]
      _ = f (headTailProd (d * a * (b * e)) l) := ih a d (b * e)
      _ = f (headTailProd (d * a * b * e) l) := by rw [h2]

private lemma headTailProd_perm {f : S → ℂ}
    (hcent : IsCentral f) (hcomm : ∀ a b c : S, f (a * b * c) = f (a * c * b))
    {a b : S} {l₁ l₂ : List S} (hp : (a :: l₁).Perm (b :: l₂)) :
    f (headTailProd a l₁) = f (headTailProd b l₂) := by
  have hmem : b ∈ a :: l₁ := hp.mem_iff.2 (List.mem_cons_self ..)
  rcases List.mem_cons.1 hmem with rfl | hb
  · exact headTailProd_perm_tail hcomm ((List.perm_cons b).1 hp) b
  · obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hb
    have hrot1 : (a :: (s₁ ++ b :: s₂)).Perm (a :: (b :: (s₁ ++ s₂))) :=
      List.Perm.cons a (List.perm_append_comm.trans
        (List.Perm.cons b List.perm_append_comm))
    have hrot2 : (a :: (b :: (s₁ ++ s₂))).Perm (b :: (a :: (s₁ ++ s₂))) :=
      List.Perm.swap b a _
    have hrot3 : (b :: (a :: (s₁ ++ s₂))).Perm (b :: (s₁ ++ a :: s₂)) :=
      List.Perm.cons b (List.perm_append_comm.trans
        (List.Perm.cons a List.perm_append_comm)).symm
    have hrot : (a :: (s₁ ++ b :: s₂)).Perm (b :: (s₁ ++ a :: s₂)) :=
      (hrot1.trans hrot2).trans hrot3
    have htail : (s₁ ++ a :: s₂).Perm l₂ := (List.perm_cons b).1 (hrot.symm.trans hp)
    have hstep1 : f (headTailProd a (s₁ ++ b :: s₂)) = f (headTailProd a (b :: (s₁ ++ s₂))) :=
      headTailProd_perm_tail hcomm
        (List.perm_append_comm.trans (List.Perm.cons b List.perm_append_comm)) a
    have hstep2 : f (headTailProd (a * b) (s₁ ++ s₂)) = f (headTailProd (b * a) (s₁ ++ s₂)) := by
      induction s₁ ++ s₂ with
      | nil => exact hcent a b
      | cons d l _ =>
        simp only [headTailProd_cons]
        calc
          f (headTailProd (a * b * d) l) = f (headTailProd (a * d * b) l) :=
            headTailProd_right_comm hcomm l a b d
          _ = f (headTailProd (d * a * b) l) := headTailProd_rot3 hcent hcomm l a d b
          _ = f (headTailProd (d * b * a) l) :=
            headTailProd_right_comm hcomm l d a b
          _ = f (headTailProd (b * d * a) l) := headTailProd_rot3 hcent hcomm l d b a
          _ = f (headTailProd (b * a * d) l) :=
            headTailProd_right_comm hcomm l b d a
    have hstep3 : f (headTailProd b (s₁ ++ a :: s₂)) = f (headTailProd b l₂) :=
      headTailProd_perm_tail hcomm htail b
    calc
      f (headTailProd a (s₁ ++ b :: s₂)) = f (headTailProd a (b :: (s₁ ++ s₂))) := hstep1
      _ = f (headTailProd (a * b) (s₁ ++ s₂)) := rfl
      _ = f (headTailProd (b * a) (s₁ ++ s₂)) := hstep2
      _ = f (headTailProd b (a :: (s₁ ++ s₂))) := rfl
      _ = f (headTailProd b (s₁ ++ a :: s₂)) :=
        headTailProd_perm_tail hcomm
          (List.perm_append_comm.trans (List.Perm.cons a List.perm_append_comm)).symm b
      _ = f (headTailProd b l₂) := hstep3

/-- A function `f : S → ℂ` on a semigroup `S` is abelian if and only if it is central and
satisfies `f (a * b * c) = f (a * c * b)` for all `a, b, c : S`. -/
theorem isAbelian_iff_central_and_right_comm {f : S → ℂ} :
    IsAbelian f ↔ IsCentral f ∧ ∀ a b c : S, f (a * b * c) = f (a * c * b) := by
  refine ⟨fun hf ↦ ⟨hf.isCentral, hf.right_comm⟩, ?_⟩
  rintro ⟨hcent, hcomm⟩ n x σ
  have hcons : ∀ y : Fin (n + 1) → S, y 0 :: List.ofFn (Fin.tail y) = List.ofFn y := by
    intro y
    rw [List.ofFn_succ]
    rfl
  have hperm : (x 0 :: List.ofFn (Fin.tail x)).Perm
      ((x ∘ σ) 0 :: List.ofFn (Fin.tail (x ∘ σ))) := by
    rw [hcons x, hcons (x ∘ σ)]
    exact (Equiv.Perm.ofFn_comp_perm σ x).symm
  exact headTailProd_perm hcent hcomm hperm

/-- Every additive function on a semigroup is abelian. -/
theorem IsAdditive.isAbelian {A : S → ℂ} (hA : IsAdditive A) : IsAbelian A := by
  rw [isAbelian_iff_central_and_right_comm]
  refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩
  · rw [hA x y, hA y x, add_comm]
  · rw [hA (a * b) c, hA a b, hA (a * c) b, hA a c]
    ring

/-- Every multiplicative function on a semigroup is abelian. -/
theorem IsMultiplicative.isAbelian {χ : S → ℂ} (hχ : IsMultiplicative χ) : IsAbelian χ := by
  rw [isAbelian_iff_central_and_right_comm]
  refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩
  · rw [hχ x y, hχ y x, mul_comm]
  · rw [hχ (a * b) c, hχ a b, hχ (a * c) b, hχ a c]
    ring

/-- The identically zero function on `S` is abelian. -/
theorem isAbelian_zero : IsAbelian (0 : S → ℂ) := isAdditive_zero.isAbelian

/-- Pointwise sums of abelian functions on `S` are abelian. -/
theorem IsAbelian.add {f g : S → ℂ} (hf : IsAbelian f) (hg : IsAbelian g) :
    IsAbelian (f + g) := by
  rw [isAbelian_iff_central_and_right_comm] at hf hg ⊢
  exact ⟨fun x y ↦ by simp [hf.1 x y, hg.1 x y], fun a b c ↦ by simp [hf.2 a b c, hg.2 a b c]⟩

/-- Pointwise differences of abelian functions on `S` are abelian. -/
theorem IsAbelian.sub {f g : S → ℂ} (hf : IsAbelian f) (hg : IsAbelian g) :
    IsAbelian (f - g) := by
  rw [isAbelian_iff_central_and_right_comm] at hf hg ⊢
  exact ⟨fun x y ↦ by simp [hf.1 x y, hg.1 x y], fun a b c ↦ by simp [hf.2 a b c, hg.2 a b c]⟩

/-- Scalar multiples of abelian functions on `S` are abelian. -/
theorem IsAbelian.smul {f : S → ℂ} (hf : IsAbelian f) (c : ℂ) :
    IsAbelian (c • f) := by
  rw [isAbelian_iff_central_and_right_comm] at hf ⊢
  exact ⟨fun x y ↦ by simp [hf.1 x y], fun a b c' ↦ by simp [hf.2 a b c']⟩

end FunctionClasses

section NullIdealsAndResiduals

variable {S : Type*}

/-- The null space `I_χ = {x : S | χ x = 0}` of a complex-valued function `χ : S → ℂ`. -/
def zeroIdeal (χ : S → ℂ) : Set S := {x : S | χ x = 0}

theorem zeroIdeal_def (χ : S → ℂ) : zeroIdeal χ = {x : S | χ x = 0} := rfl

@[simp, grind =] theorem mem_zeroIdeal_iff {χ : S → ℂ} {x : S} :
    x ∈ zeroIdeal χ ↔ χ x = 0 := Iff.rfl

/-- An element `x : S` lies outside `zeroIdeal χ` if and only if `χ x ≠ 0`. -/
theorem notMem_zeroIdeal_iff {χ : S → ℂ} {x : S} : x ∉ zeroIdeal χ ↔ χ x ≠ 0 :=
  not_congr mem_zeroIdeal_iff

variable [Semigroup S]

/-- The product set `T^2 = {x * y | x, y ∈ T}` of a subset `T ⊆ S`. -/
def sqSet (T : Set S) : Set S := {z : S | ∃ x ∈ T, ∃ y ∈ T, x * y = z}

theorem sqSet_def (T : Set S) : sqSet T = {z : S | ∃ x ∈ T, ∃ y ∈ T, x * y = z} := rfl

@[simp, grind =] theorem mem_sqSet_iff {T : Set S} {z : S} :
    z ∈ sqSet T ↔ ∃ x ∈ T, ∃ y ∈ T, x * y = z := Iff.rfl

/-- The product `x * y` of two elements of `T` belongs to `sqSet T`. -/
theorem mul_mem_sqSet {T : Set S} {x y : S} (hx : x ∈ T) (hy : y ∈ T) : x * y ∈ sqSet T :=
  ⟨x, hx, y, hy, rfl⟩

/-- The right-translated product set `T^2 * z₀ = {x * y * z₀ | x, y ∈ T}`. -/
def sqSetMulRight (T : Set S) (z₀ : S) : Set S := {z : S | ∃ x ∈ T, ∃ y ∈ T, x * y * z₀ = z}

theorem sqSetMulRight_def (T : Set S) (z₀ : S) :
    sqSetMulRight T z₀ = {z : S | ∃ x ∈ T, ∃ y ∈ T, x * y * z₀ = z} := rfl

@[simp, grind =] theorem mem_sqSetMulRight_iff {T : Set S} {z₀ z : S} :
    z ∈ sqSetMulRight T z₀ ↔ ∃ x ∈ T, ∃ y ∈ T, x * y * z₀ = z := Iff.rfl

/-- Every product `x * y * z₀` in `S` belongs to `sqSetMulRight Set.univ z₀`. -/
theorem mul_right_mem_sqSetMulRight_univ (x y z₀ : S) :
    x * y * z₀ ∈ sqSetMulRight Set.univ z₀ :=
  ⟨x, Set.mem_univ x, y, Set.mem_univ y, rfl⟩

/-- For a multiplicative function `χ : S → ℂ`, `zeroIdeal χ` is a prime two-sided ideal:
`x * y ∈ zeroIdeal χ ↔ x ∈ zeroIdeal χ ∨ y ∈ zeroIdeal χ`. -/
theorem IsMultiplicative.mul_mem_zeroIdeal_iff {χ : S → ℂ} (hχ : IsMultiplicative χ) {x y : S} :
    x * y ∈ zeroIdeal χ ↔ x ∈ zeroIdeal χ ∨ y ∈ zeroIdeal χ := by simp [hχ x y]

/-- The complement `S \ zeroIdeal χ` is closed under multiplication when `χ` is multiplicative. -/
theorem IsMultiplicative.mul_notMem_zeroIdeal {χ : S → ℂ} (hχ : IsMultiplicative χ) {x y : S}
    (hx : x ∉ zeroIdeal χ) (hy : y ∉ zeroIdeal χ) : x * y ∉ zeroIdeal χ := by
  rw [hχ.mul_mem_zeroIdeal_iff]
  push Not
  exact ⟨hx, hy⟩

/-- The complement `{x : S | x ∉ zeroIdeal χ}` as a `Subsemigroup S` when `χ` is
multiplicative. -/
def nonZeroSubsemigroup (χ : S → ℂ) (hχ : IsMultiplicative χ) : Subsemigroup S where
  carrier := {x : S | x ∉ zeroIdeal χ}
  mul_mem' hx hy := hχ.mul_notMem_zeroIdeal hx hy

@[simp, grind =] theorem mem_nonZeroSubsemigroup_iff {χ : S → ℂ} (hχ : IsMultiplicative χ)
    {x : S} : x ∈ nonZeroSubsemigroup χ hχ ↔ x ∉ zeroIdeal χ := Iff.rfl

/-- The prime-like residual subset `P_χ` of `I_χ \ I_χ^2` consisting of elements `p` such that
`u * p`, `p * v`, and `u * p * v` stay in `I_χ \ I_χ^2` for all `u, v ∈ S \ I_χ`. -/
def primeResidual (χ : S → ℂ) : Set S :=
  {p : S | p ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
    ∀ u ∉ zeroIdeal χ, ∀ v ∉ zeroIdeal χ,
      u * p ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
      p * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
      u * p * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ)}

theorem primeResidual_def (χ : S → ℂ) :
    primeResidual χ =
      {p : S | p ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
        ∀ u ∉ zeroIdeal χ, ∀ v ∉ zeroIdeal χ,
          u * p ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
          p * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
          u * p * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ)} := rfl

@[simp, grind =] theorem mem_primeResidual_iff {χ : S → ℂ} {p : S} :
    p ∈ primeResidual χ ↔
      p ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
        ∀ u ∉ zeroIdeal χ, ∀ v ∉ zeroIdeal χ,
          u * p ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
          p * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) ∧
          u * p * v ∈ zeroIdeal χ \ sqSet (zeroIdeal χ) := Iff.rfl

/-- Every element of `primeResidual χ` belongs to `zeroIdeal χ \ sqSet (zeroIdeal χ)`. -/
theorem primeResidual_subset_diff (χ : S → ℂ) :
    primeResidual χ ⊆ zeroIdeal χ \ sqSet (zeroIdeal χ) := fun _ hp ↦ hp.1

/-- Every element of `primeResidual χ` belongs to `zeroIdeal χ`. -/
theorem primeResidual_subset_zeroIdeal (χ : S → ℂ) :
    primeResidual χ ⊆ zeroIdeal χ := fun _ hp ↦ hp.1.1

/-- Elements of `sqSet (zeroIdeal χ)` never belong to `primeResidual χ`. -/
theorem notMem_primeResidual_of_mem_sqSet_zeroIdeal {χ : S → ℂ} {x : S}
    (hx : x ∈ sqSet (zeroIdeal χ)) : x ∉ primeResidual χ := fun hp ↦ hp.1.2 hx

/-- Left multiplication by `u ∉ zeroIdeal χ` preserves `primeResidual χ`. -/
theorem mul_left_mem_primeResidual {χ : S → ℂ} (hχ : IsMultiplicative χ) {u p : S}
    (hu : u ∉ zeroIdeal χ) (hp : p ∈ primeResidual χ) : u * p ∈ primeResidual χ := by
  refine ⟨(hp.2 u hu u hu).1, fun z hz t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← mul_assoc]
    exact (hp.2 (z * u) (hχ.mul_notMem_zeroIdeal hz hu) t ht).1
  · exact (hp.2 u hu t ht).2.2
  · rw [← mul_assoc]
    exact (hp.2 (z * u) (hχ.mul_notMem_zeroIdeal hz hu) t ht).2.2

/-- Right multiplication by `v ∉ zeroIdeal χ` preserves `primeResidual χ`. -/
theorem mul_right_mem_primeResidual {χ : S → ℂ} (hχ : IsMultiplicative χ) {v p : S}
    (hv : v ∉ zeroIdeal χ) (hp : p ∈ primeResidual χ) : p * v ∈ primeResidual χ := by
  refine ⟨(hp.2 v hv v hv).2.1, fun z hz t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← mul_assoc]
    exact (hp.2 z hz v hv).2.2
  · rw [mul_assoc]
    exact (hp.2 z hz (v * t) (hχ.mul_notMem_zeroIdeal hv ht)).2.1
  · have hassoc : z * (p * v) * t = z * p * (v * t) := by simp only [mul_assoc]
    rw [hassoc]
    exact (hp.2 z hz (v * t) (hχ.mul_notMem_zeroIdeal hv ht)).2.2

/-- Two-sided multiplication `(u, v) ↦ u * p * v` by `u, v ∉ zeroIdeal χ` preserves
`primeResidual χ`. -/
theorem mul_sandwich_mem_primeResidual {χ : S → ℂ} (hχ : IsMultiplicative χ) {u v p : S}
    (hu : u ∉ zeroIdeal χ) (hv : v ∉ zeroIdeal χ) (hp : p ∈ primeResidual χ) :
    u * p * v ∈ primeResidual χ :=
  mul_right_mem_primeResidual hχ hv (mul_left_mem_primeResidual hχ hu hp)

/-- Left multiplication `u * p` as an element of the subtype `↥(primeResidual χ)`. -/
def mulLeftPrimeResidual {χ : S → ℂ} (hχ : IsMultiplicative χ)
    (p : ↥(primeResidual χ)) (u : ↥(nonZeroSubsemigroup χ hχ)) : ↥(primeResidual χ) :=
  ⟨u.1 * p.1, mul_left_mem_primeResidual hχ u.2 p.2⟩

@[simp, grind =] theorem mulLeftPrimeResidual_val {χ : S → ℂ} (hχ : IsMultiplicative χ)
    (p : ↥(primeResidual χ)) (u : ↥(nonZeroSubsemigroup χ hχ)) :
    (mulLeftPrimeResidual hχ p u).1 = u.1 * p.1 := rfl

/-- Right multiplication `p * v` as an element of the subtype `↥(primeResidual χ)`. -/
def mulRightPrimeResidual {χ : S → ℂ} (hχ : IsMultiplicative χ)
    (p : ↥(primeResidual χ)) (v : ↥(nonZeroSubsemigroup χ hχ)) : ↥(primeResidual χ) :=
  ⟨p.1 * v.1, mul_right_mem_primeResidual hχ v.2 p.2⟩

@[simp, grind =] theorem mulRightPrimeResidual_val {χ : S → ℂ} (hχ : IsMultiplicative χ)
    (p : ↥(primeResidual χ)) (v : ↥(nonZeroSubsemigroup χ hχ)) :
    (mulRightPrimeResidual hχ p v).1 = p.1 * v.1 := rfl

/-- Two-sided multiplication `u * p * v` as an element of the subtype `↥(primeResidual χ)`. -/
def mulSandwichPrimeResidual {χ : S → ℂ} (hχ : IsMultiplicative χ)
    (p : ↥(primeResidual χ)) (u v : ↥(nonZeroSubsemigroup χ hχ)) : ↥(primeResidual χ) :=
  ⟨u.1 * p.1 * v.1, mul_sandwich_mem_primeResidual hχ u.2 v.2 p.2⟩

@[simp, grind =] theorem mulSandwichPrimeResidual_val {χ : S → ℂ} (hχ : IsMultiplicative χ)
    (p : ↥(primeResidual χ)) (u v : ↥(nonZeroSubsemigroup χ hχ)) :
    (mulSandwichPrimeResidual hχ p u v).1 = u.1 * p.1 * v.1 := rfl

end NullIdealsAndResiduals

section PiecewiseBuilders

variable {S : Type*} [Semigroup S]

/-- Ebanks piecewise function on `S` taking `x ↦ χ x * (A x + A z₀)` on `S \ I_χ`, `ρ x` on
`P_χ`, and `0` on `I_χ \ P_χ`. -/
noncomputable def kannappanEbanksPiecewise {χ : S → ℂ} (hχ : IsMultiplicative χ)
    {z₀ : S} (hz₀ : χ z₀ ≠ 0)
    (A : ↥(nonZeroSubsemigroup χ hχ) → ℂ) (ρ : ↥(primeResidual χ) → ℂ) (x : S) : ℂ := by
  classical
  exact if hx : x ∉ zeroIdeal χ then
    χ x * (A ⟨x, hx⟩ + A ⟨z₀, hz₀⟩)
  else if hp : x ∈ primeResidual χ then
    ρ ⟨x, hp⟩
  else
    0

/-- Evaluation of `kannappanEbanksPiecewise` on `x ∉ zeroIdeal χ`. -/
theorem kannappanEbanksPiecewise_of_notMem_zeroIdeal {χ : S → ℂ} (hχ : IsMultiplicative χ)
    {z₀ : S} (hz₀ : χ z₀ ≠ 0)
    (A : ↥(nonZeroSubsemigroup χ hχ) → ℂ) (ρ : ↥(primeResidual χ) → ℂ)
    {x : S} (hx : x ∉ zeroIdeal χ) :
    kannappanEbanksPiecewise hχ hz₀ A ρ x = χ x * (A ⟨x, hx⟩ + A ⟨z₀, hz₀⟩) := by
  classical
  simp [kannappanEbanksPiecewise, hx]

/-- Evaluation of `kannappanEbanksPiecewise` on `x ∈ primeResidual χ`. -/
theorem kannappanEbanksPiecewise_of_mem_primeResidual {χ : S → ℂ} (hχ : IsMultiplicative χ)
    {z₀ : S} (hz₀ : χ z₀ ≠ 0)
    (A : ↥(nonZeroSubsemigroup χ hχ) → ℂ) (ρ : ↥(primeResidual χ) → ℂ)
    {x : S} (hp : x ∈ primeResidual χ) :
    kannappanEbanksPiecewise hχ hz₀ A ρ x = ρ ⟨x, hp⟩ := by
  classical
  have hx : x ∈ zeroIdeal χ := primeResidual_subset_zeroIdeal χ hp
  simp [kannappanEbanksPiecewise, hx, hp]

/-- Evaluation of `kannappanEbanksPiecewise` on `x ∈ zeroIdeal χ \ primeResidual χ`. -/
theorem kannappanEbanksPiecewise_of_mem_zeroIdeal_diff_primeResidual {χ : S → ℂ}
    (hχ : IsMultiplicative χ) {z₀ : S} (hz₀ : χ z₀ ≠ 0)
    (A : ↥(nonZeroSubsemigroup χ hχ) → ℂ) (ρ : ↥(primeResidual χ) → ℂ)
    {x : S} (hx : x ∈ zeroIdeal χ \ primeResidual χ) :
    kannappanEbanksPiecewise hχ hz₀ A ρ x = 0 := by
  classical
  simp [kannappanEbanksPiecewise, hx.1, hx.2]

/-- Piecewise extension by zero of a function `fz₀ : S \ S^2 z₀ → ℂ` to all of `S`. -/
noncomputable def outsideSqMulRightPiecewise (z₀ : S)
    (fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ) (x : S) : ℂ := by
  classical
  exact if hx : x ∈ Set.univ \ sqSetMulRight Set.univ z₀ then fz₀ ⟨x, hx⟩ else 0

/-- Evaluation of `outsideSqMulRightPiecewise` outside `S^2 * z₀`. -/
theorem outsideSqMulRightPiecewise_of_notMem (z₀ : S)
    (fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ)
    {x : S} (hx : x ∉ sqSetMulRight Set.univ z₀) :
    outsideSqMulRightPiecewise z₀ fz₀ x = fz₀ ⟨x, ⟨Set.mem_univ x, hx⟩⟩ := by
  classical
  simp [outsideSqMulRightPiecewise, hx]

/-- Evaluation of `outsideSqMulRightPiecewise` inside `S^2 * z₀`. -/
theorem outsideSqMulRightPiecewise_of_mem (z₀ : S)
    (fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ)
    {x : S} (hx : x ∈ sqSetMulRight Set.univ z₀) :
    outsideSqMulRightPiecewise z₀ fz₀ x = 0 := by
  classical
  simp [outsideSqMulRightPiecewise, hx]

end PiecewiseBuilders

section FunctionalEquations

variable {S : Type*} [Semigroup S]

/-- The sine addition law `f (x * y) = f x * g y + f y * g x` on a semigroup `S`. -/
def IsSineAddLaw (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y) = f x * g y + f y * g x

theorem isSineAddLaw_def (f g : S → ℂ) :
    IsSineAddLaw f g = (∀ x y : S, f (x * y) = f x * g y + f y * g x) := rfl

@[simp, grind =] theorem isSineAddLaw_iff {f g : S → ℂ} :
    IsSineAddLaw f g ↔ ∀ x y : S, f (x * y) = f x * g y + f y * g x := Iff.rfl

/-- The Kannappan-sine addition law `f (x * y * z₀) = f x * g y + f y * g x` on a semigroup `S`
with fixed element `z₀ : S`. -/
def IsKannappanSineLaw (z₀ : S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) = f x * g y + f y * g x

theorem isKannappanSineLaw_def (z₀ : S) (f g : S → ℂ) :
    IsKannappanSineLaw z₀ f g = (∀ x y : S, f (x * y * z₀) = f x * g y + f y * g x) := rfl

@[simp, grind =] theorem isKannappanSineLaw_iff {z₀ : S} {f g : S → ℂ} :
    IsKannappanSineLaw z₀ f g ↔ ∀ x y : S, f (x * y * z₀) = f x * g y + f y * g x := Iff.rfl

/-- The Kannappan multiplicative functional equation `f (x * y * z₀) = f x * f y` on a semigroup
`S` with fixed element `z₀ : S`. -/
def IsKannappanMulLaw (z₀ : S) (f : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) = f x * f y

theorem isKannappanMulLaw_def (z₀ : S) (f : S → ℂ) :
    IsKannappanMulLaw z₀ f = (∀ x y : S, f (x * y * z₀) = f x * f y) := rfl

@[simp, grind =] theorem isKannappanMulLaw_iff {z₀ : S} {f : S → ℂ} :
    IsKannappanMulLaw z₀ f ↔ ∀ x y : S, f (x * y * z₀) = f x * f y := Iff.rfl

/-- The skew Kannappan-sine functional equation `f (x * y * z₀) = f x * g y - f y * g x` on a
semigroup `S` with fixed element `z₀ : S`. -/
def IsKannappanSineSubLaw (z₀ : S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) = f x * g y - f y * g x

theorem isKannappanSineSubLaw_def (z₀ : S) (f g : S → ℂ) :
    IsKannappanSineSubLaw z₀ f g = (∀ x y : S, f (x * y * z₀) = f x * g y - f y * g x) := rfl

@[simp, grind =] theorem isKannappanSineSubLaw_iff {z₀ : S} {f g : S → ℂ} :
    IsKannappanSineSubLaw z₀ f g ↔ ∀ x y : S, f (x * y * z₀) = f x * g y - f y * g x := Iff.rfl

/-- The Kannappan additive functional equation `f (x * y * z₀) = f x + f y` on a semigroup `S`
with fixed element `z₀ : S`. -/
def IsKannappanAddLaw (z₀ : S) (f : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) = f x + f y

theorem isKannappanAddLaw_def (z₀ : S) (f : S → ℂ) :
    IsKannappanAddLaw z₀ f = (∀ x y : S, f (x * y * z₀) = f x + f y) := rfl

@[simp, grind =] theorem isKannappanAddLaw_iff {z₀ : S} {f : S → ℂ} :
    IsKannappanAddLaw z₀ f ↔ ∀ x y : S, f (x * y * z₀) = f x + f y := Iff.rfl

/-- The exponential-parameterized Kannappan-sine functional equation
`f (x * y * z₀) = χ z₀ * f x * χ y + χ z₀ * f y * χ x`. -/
def IsKannappanSpecialSineLaw (z₀ : S) (χ f : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) = χ z₀ * f x * χ y + χ z₀ * f y * χ x

theorem isKannappanSpecialSineLaw_def (z₀ : S) (χ f : S → ℂ) :
    IsKannappanSpecialSineLaw z₀ χ f =
      (∀ x y : S, f (x * y * z₀) = χ z₀ * f x * χ y + χ z₀ * f y * χ x) := rfl

@[simp, grind =] theorem isKannappanSpecialSineLaw_iff {z₀ : S} {χ f : S → ℂ} :
    IsKannappanSpecialSineLaw z₀ χ f ↔
      ∀ x y : S, f (x * y * z₀) = χ z₀ * f x * χ y + χ z₀ * f y * χ x := Iff.rfl

end FunctionalEquations

end Papers.arxiv_2304_14146
