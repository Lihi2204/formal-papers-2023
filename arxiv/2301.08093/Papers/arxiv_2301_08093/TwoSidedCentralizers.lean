module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk Aziz, Arindam Ghosh, Om Prakash, "Some
   generalized Jordan maps on triangular rings force additivity", arXiv:2301.08093,
   https://arxiv.org/abs/2301.08093. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08093.Defs

/-!
# Section 3: Two-Sided Centralizers on Triangular Rings

This module formalizes Section 3 (*Two-Sided Centralizers on Triangular Rings*, Theorem 3.1,
Lemmas 3.2–3.7, and Example 3.8, `main.tex` lines 516–983) of Sk Aziz, Arindam Ghosh, and
Om Prakash, *"Some generalized Jordan maps on triangular rings force additivity"*
(`arXiv:2301.08093`):

- **Multiplicative two-sided centralizer condition (`IsMulTwoSidedCentralizer`)**: a map
  `T : R → R` (not assumed a priori additive) satisfying `T (a * b) = T a * b = a * T b` for all
  `a, b : R`, together with `IsMulTwoSidedCentralizer.map_zero` (`T 0 = 0`, used in `main.tex`
  lines 698 and 770).
- **Corner-additivity lemmas (`lem3_2`–`lem3_7`)**:
  - Lemma 3.2: `T (a + m) = T a + T m` and `T (b + m) = T b + T m` for
    $a \in \mathcal{T}_{11}$, $b \in \mathcal{T}_{22}$, $m \in \mathcal{T}_{12}$.
  - Lemma 3.3: `T (a * m + n * b) = T (a * m) + T (n * b)` via the factorization
    $a m + n b = (a + n)(b + m)$.
  - Lemma 3.4: `T (m * b + n * b) = T (m * b) + T (n * b)`.
  - Lemma 3.5: `T (m + n) = T m + T n` on $\mathcal{T}_{12}$.
  - Lemma 3.6: `T (a₁ + a₂) = T a₁ + T a₂` on $\mathcal{T}_{11}$ and
    `T (b₁ + b₂) = T b₁ + T b₂` on $\mathcal{T}_{22}$.
  - Lemma 3.7: `T (a + m + b) = T a + T m + T b`.
- **Theorem 3.1 (`\label{thm3.1}`, `thm3_1`, `thm3_1_isCentralizer`)**: every map `T` satisfying
  `T (a * b) = T a * b = a * T b` on a triangular ring $\mathcal{T} = \mathrm{Tri}(A, M, B)$ with
  left- and right-faithful $A$ and right-faithful $B$ is additive and hence a two-sided
  centralizer, instantiated on the non-unital triangular ring $\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z},
  3\mathbb{Z})$ (`thm3_1_evenThreeInt_scale`).
- **Example 3.8 (`main.tex` lines 960–982)**: the nonzero off-diagonal element
  $e_{12} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ in
  $\mathcal{T} = \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ satisfies
  $e_{12} \mathcal{T} e_{12} = 0$, witnessing that $\mathcal{T}$ is neither a semi-prime ring nor a
  prime ring (`ex3_8_not_isElementwiseSemiprimeRing`, `ex3_8_not_isSemiprimeRing`,
  `ex3_8_not_isElementwisePrimeRing`).
-/

public section

namespace Papers.arxiv_2301_08093

open MulOpposite PaperLib _root_.FormalTriangular PaperLib.FormalTriangular

/-! ### 1. Multiplicative two-sided centralizer functional equation -/

/-- The multiplicative functional equation of Theorem 3.1 (`main.tex` lines 528–532): a map
`T : R → R` (not assumed a priori additive) satisfies `T (a * b) = T a * b` and
`T (a * b) = a * T b` for all `a, b : R`. -/
def IsMulTwoSidedCentralizer {R : Type*} [Mul R] (T : R → R) : Prop :=
  ∀ a b : R, T (a * b) = T a * b ∧ T (a * b) = a * T b

/-- Definitional unfolding of `IsMulTwoSidedCentralizer`. -/
theorem isMulTwoSidedCentralizer_def {R : Type*} [Mul R] (T : R → R) :
    IsMulTwoSidedCentralizer T =
      ∀ a b : R, T (a * b) = T a * b ∧ T (a * b) = a * T b := by rfl

/-- Characterization of `IsMulTwoSidedCentralizer`. -/
@[simp, grind =]
theorem isMulTwoSidedCentralizer_iff {R : Type*} [Mul R] {T : R → R} :
    IsMulTwoSidedCentralizer T ↔
      ∀ a b : R, T (a * b) = T a * b ∧ T (a * b) = a * T b := by rfl

/-- Left centralizer identity `T (a * b) = T a * b` extracted from `IsMulTwoSidedCentralizer`. -/
theorem IsMulTwoSidedCentralizer.map_mul_left {R : Type*} [Mul R] {T : R → R}
    (hT : IsMulTwoSidedCentralizer T) (a b : R) : T (a * b) = T a * b :=
  (hT a b).1

/-- Right centralizer identity `T (a * b) = a * T b` extracted from `IsMulTwoSidedCentralizer`. -/
theorem IsMulTwoSidedCentralizer.map_mul_right {R : Type*} [Mul R] {T : R → R}
    (hT : IsMulTwoSidedCentralizer T) (a b : R) : T (a * b) = a * T b :=
  (hT a b).2

/-- Preliminary observation in Section 3 (used in `main.tex` lines 698 and 770): any map
satisfying `T (a * b) = T a * b` on a `MulZeroClass` sends `0` to `0`. -/
theorem IsMulTwoSidedCentralizer.map_zero {R : Type*} [MulZeroClass R] {T : R → R}
    (hT : IsMulTwoSidedCentralizer T) : T 0 = 0 := by
  calc
    T 0 = T (0 * 0) := by rw [mul_zero]
    _ = T 0 * 0 := hT.map_mul_left 0 0
    _ = 0 := mul_zero (T 0)

/-- An additive map satisfying `IsMulTwoSidedCentralizer` is a two-sided centralizer
(`IsTwoSidedCentralizerMap`). -/
theorem IsMulTwoSidedCentralizer.toIsTwoSidedCentralizerMap {R : Type*} [NonUnitalNonAssocRing R]
    {T : R → R} (hT : IsMulTwoSidedCentralizer T) (hadd : IsAdditiveMap T) :
    IsTwoSidedCentralizerMap T := by
  rw [isTwoSidedCentralizerMap_iff, isLeftCentralizerMap_iff, isRightCentralizerMap_iff]
  exact ⟨⟨hadd, hT.map_mul_left⟩, ⟨hadd, hT.map_mul_right⟩⟩

/-! ### 2. Lemmas 3.2–3.7 and Theorem 3.1 -/

section TriangularTwoSidedCentralizers

variable {A B M : Type*} [NonUnitalRing A] [NonUnitalRing B]
  [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]

omit [IsNonUnitalModule A M] in
private lemma diagLeft_mul_offDiagMk' (a : A) (m : M) :
    diagLeft A B M a * offDiagMk A B M m = offDiagMk A B M (a • m) :=
  diagLeft_mul_offDiagMk IsNonUnitalModule.zero_smul a m

private lemma offDiagMk_mul_diagLeft' (m : M) (a : A) :
    offDiagMk A B M m * diagLeft A B M a = 0 :=
  offDiagMk_mul_diagLeft IsNonUnitalModule.zero_smul IsNonUnitalModule.zero_smul m a

private lemma diagLeft_mul_diagRight' (a : A) (b : B) :
    diagLeft A B M a * diagRight A B M b = 0 :=
  diagLeft_mul_diagRight IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero a b

private lemma diagRight_mul_diagLeft' (b : B) (a : A) :
    diagRight A B M b * diagLeft A B M a = 0 :=
  diagRight_mul_diagLeft IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero b a

omit [IsNonUnitalModule Bᵐᵒᵖ M] in
private lemma offDiagMk_mul_diagRight' (m : M) (b : B) :
    offDiagMk A B M m * diagRight A B M b = offDiagMk A B M (op b • m) :=
  offDiagMk_mul_diagRight IsNonUnitalModule.zero_smul m b

private lemma offDiagMk_mul_offDiagMk' (m₁ m₂ : M) :
    offDiagMk A B M m₁ * offDiagMk A B M m₂ = 0 :=
  offDiagMk_mul_offDiagMk IsNonUnitalModule.zero_smul IsNonUnitalModule.zero_smul m₁ m₂

private lemma diagRight_mul_diagRight' (b₁ b₂ : B) :
    diagRight A B M b₁ * diagRight A B M b₂ = diagRight A B M (b₁ * b₂) :=
  diagRight_mul_diagRight IsNonUnitalModule.zero_smul IsNonUnitalModule.smul_zero b₁ b₂

variable [SMulCommClass A Bᵐᵒᵖ M]

/-- **Lemma 3.2(i) (`\label{lem3.2}`, `main.tex` lines 540–609)**: for $a \in \mathcal{T}_{11}$ and
$m \in \mathcal{T}_{12}$, $T(a + m) = T(a) + T(m)$. -/
theorem lem3_2_left [IsTriangularBimodule A B M] [IsRightFaithfulRing B]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (a : A) (m : M) :
    T (diagLeft A B M a + offDiagMk A B M m) =
      T (diagLeft A B M a) + T (offDiagMk A B M m) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_diagRight_and_mul_offDiagMk (fun t₂ ↦ ?_) (fun n ↦ ?_)
  · have h32 : T ((diagLeft A B M a + offDiagMk A B M m) * diagRight A B M t₂) =
        T (diagLeft A B M a + offDiagMk A B M m) * diagRight A B M t₂ :=
      hT.map_mul_left _ _
    have h33 : T ((diagLeft A B M a + offDiagMk A B M m) * diagRight A B M t₂) =
        T (diagLeft A B M a) * diagRight A B M t₂ +
          T (offDiagMk A B M m) * diagRight A B M t₂ := by
      have hat₂ : T (diagLeft A B M a) * diagRight A B M t₂ = 0 := by
        rw [← hT.map_mul_left, diagLeft_mul_diagRight', hT.map_zero]
      rw [add_mul, diagLeft_mul_diagRight', zero_add, hT.map_mul_left, hat₂, zero_add]
    rw [sub_mul, add_mul, ← h32, h33, sub_self]
  · have h35 : T ((diagLeft A B M a + offDiagMk A B M m) * offDiagMk A B M n) =
        T (diagLeft A B M a + offDiagMk A B M m) * offDiagMk A B M n :=
      hT.map_mul_left _ _
    have h36 : T ((diagLeft A B M a + offDiagMk A B M m) * offDiagMk A B M n) =
        T (diagLeft A B M a) * offDiagMk A B M n +
          T (offDiagMk A B M m) * offDiagMk A B M n := by
      have hmn : T (offDiagMk A B M m) * offDiagMk A B M n = 0 := by
        rw [← hT.map_mul_left, offDiagMk_mul_offDiagMk', hT.map_zero]
      rw [add_mul, offDiagMk_mul_offDiagMk', add_zero, hT.map_mul_left, hmn, add_zero]
    rw [sub_mul, add_mul, ← h35, h36, sub_self]

/-- **Lemma 3.2(ii) (`\label{lem3.2}`, `main.tex` lines 540–609)**: for $b \in \mathcal{T}_{22}$
and $m \in \mathcal{T}_{12}$, $T(b + m) = T(b) + T(m)$. -/
theorem lem3_2_right [IsTriangularBimodule A B M] [IsLeftFaithfulRing A]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (b : B) (m : M) :
    T (diagRight A B M b + offDiagMk A B M m) =
      T (diagRight A B M b) + T (offDiagMk A B M m) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_diagLeft_mul_and_offDiagMk_mul (fun a ↦ ?_) (fun n ↦ ?_)
  · have h1 : T (diagLeft A B M a * (diagRight A B M b + offDiagMk A B M m)) =
        diagLeft A B M a * T (diagRight A B M b + offDiagMk A B M m) :=
      hT.map_mul_right _ _
    have h2 : T (diagLeft A B M a * (diagRight A B M b + offDiagMk A B M m)) =
        diagLeft A B M a * T (diagRight A B M b) +
          diagLeft A B M a * T (offDiagMk A B M m) := by
      have hab : diagLeft A B M a * T (diagRight A B M b) = 0 := by
        rw [← hT.map_mul_right, diagLeft_mul_diagRight', hT.map_zero]
      rw [mul_add, diagLeft_mul_diagRight', zero_add, hT.map_mul_right, hab, zero_add]
    rw [mul_sub, mul_add, ← h1, h2, sub_self]
  · have h1 : T (offDiagMk A B M n * (diagRight A B M b + offDiagMk A B M m)) =
        offDiagMk A B M n * T (diagRight A B M b + offDiagMk A B M m) :=
      hT.map_mul_right _ _
    have h2 : T (offDiagMk A B M n * (diagRight A B M b + offDiagMk A B M m)) =
        offDiagMk A B M n * T (diagRight A B M b) +
          offDiagMk A B M n * T (offDiagMk A B M m) := by
      have hnm : offDiagMk A B M n * T (offDiagMk A B M m) = 0 := by
        rw [← hT.map_mul_right, offDiagMk_mul_offDiagMk', hT.map_zero]
      rw [mul_add, offDiagMk_mul_offDiagMk', add_zero, hT.map_mul_right, hnm, add_zero]
    rw [mul_sub, mul_add, ← h1, h2, sub_self]

/-- **Lemma 3.2 (`\label{lem3.2}`, `main.tex` lines 540–609)**: combined statement of
Lemma 3.2(i) and (ii). -/
theorem lem3_2 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing B]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (a : A) (b : B) (m : M) :
    T (diagLeft A B M a + offDiagMk A B M m) =
        T (diagLeft A B M a) + T (offDiagMk A B M m) ∧
      T (diagRight A B M b + offDiagMk A B M m) =
        T (diagRight A B M b) + T (offDiagMk A B M m) :=
  ⟨lem3_2_left hT a m, lem3_2_right hT b m⟩

/-- **Lemma 3.3 (`\label{lem3.3}`, `main.tex` lines 611–642)**: for $a \in \mathcal{T}_{11}$,
$b \in \mathcal{T}_{22}$, and $m, n \in \mathcal{T}_{12}$,
$T(a m + n b) = T(a m) + T(n b)$. -/
theorem lem3_3 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (a : A) (b : B) (m n : M) :
    T (diagLeft A B M a * offDiagMk A B M m + offDiagMk A B M n * diagRight A B M b) =
      T (diagLeft A B M a * offDiagMk A B M m) +
        T (offDiagMk A B M n * diagRight A B M b) := by
  have hfact : diagLeft A B M a * offDiagMk A B M m +
        offDiagMk A B M n * diagRight A B M b =
      (diagLeft A B M a + offDiagMk A B M n) * (diagRight A B M b + offDiagMk A B M m) := by
    rw [add_mul, mul_add, mul_add, diagLeft_mul_diagRight', offDiagMk_mul_offDiagMk',
      zero_add, add_zero]
  have h39 : T (diagLeft A B M a * offDiagMk A B M m +
        offDiagMk A B M n * diagRight A B M b) =
      (diagLeft A B M a + offDiagMk A B M n) *
        (T (diagRight A B M b) + T (offDiagMk A B M m)) := by
    rw [hfact, hT.map_mul_right, lem3_2_right hT b m]
  have h310 : T (diagLeft A B M a * offDiagMk A B M m) +
        T (offDiagMk A B M n * diagRight A B M b) =
      (diagLeft A B M a + offDiagMk A B M n) *
        (T (diagRight A B M b) + T (offDiagMk A B M m)) := by
    have hnm : offDiagMk A B M n * T (offDiagMk A B M m) = 0 := by
      rw [← hT.map_mul_right, offDiagMk_mul_offDiagMk', hT.map_zero]
    have hab : diagLeft A B M a * T (diagRight A B M b) = 0 := by
      rw [← hT.map_mul_right, diagLeft_mul_diagRight', hT.map_zero]
    rw [hT.map_mul_right, hT.map_mul_right, mul_add, add_mul, add_mul, hnm, hab,
      zero_add, add_zero, add_comm (offDiagMk A B M n * T (diagRight A B M b))]
  exact h39.trans h310.symm

/-- Scalar-action form of Lemma 3.3:
$T(\mathrm{offDiagMk}(a \cdot m + n \cdot b)) = T(\mathrm{offDiagMk}(a \cdot m)) +
T(\mathrm{offDiagMk}(n \cdot b))$. -/
theorem lem3_3_offDiagMk [IsTriangularBimodule A B M] [IsLeftFaithfulRing A]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (a : A) (b : B) (m n : M) :
    T (offDiagMk A B M (a • m + op b • n)) =
      T (offDiagMk A B M (a • m)) + T (offDiagMk A B M (op b • n)) := by
  rw [offDiagMk_add, ← diagLeft_mul_offDiagMk', ← offDiagMk_mul_diagRight']
  exact lem3_3 hT a b m n

/-- **Lemma 3.4 (`\label{lem3.4}`, `main.tex` lines 645–715)**: for $b \in \mathcal{T}_{22}$ and
$m, n \in \mathcal{T}_{12}$, $T(m b + n b) = T(m b) + T(n b)$. -/
theorem lem3_4 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (b : B) (m n : M) :
    T (offDiagMk A B M m * diagRight A B M b + offDiagMk A B M n * diagRight A B M b) =
      T (offDiagMk A B M m * diagRight A B M b) +
        T (offDiagMk A B M n * diagRight A B M b) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_diagLeft_mul_and_offDiagMk_mul (fun a ↦ ?_) (fun p ↦ ?_)
  · have h312 : T (diagLeft A B M a *
          (offDiagMk A B M m * diagRight A B M b + offDiagMk A B M n * diagRight A B M b)) =
        diagLeft A B M a *
          T (offDiagMk A B M m * diagRight A B M b + offDiagMk A B M n * diagRight A B M b) :=
      hT.map_mul_right _ _
    have hsplit : diagLeft A B M a *
          (offDiagMk A B M m * diagRight A B M b + offDiagMk A B M n * diagRight A B M b) =
        diagLeft A B M a * offDiagMk A B M (op b • m) +
          offDiagMk A B M (a • n) * diagRight A B M b := by
      rw [mul_add, ← mul_assoc (diagLeft A B M a) (offDiagMk A B M n),
        offDiagMk_mul_diagRight' m b, diagLeft_mul_offDiagMk' a n]
    have h313 : T (diagLeft A B M a *
          (offDiagMk A B M m * diagRight A B M b + offDiagMk A B M n * diagRight A B M b)) =
        diagLeft A B M a * T (offDiagMk A B M m * diagRight A B M b) +
          diagLeft A B M a * T (offDiagMk A B M n * diagRight A B M b) := by
      rw [hsplit, lem3_3 hT a b (op b • m) (a • n), ← offDiagMk_mul_diagRight' m b,
        ← diagLeft_mul_offDiagMk' a n, mul_assoc (diagLeft A B M a) (offDiagMk A B M n),
        hT.map_mul_right (diagLeft A B M a), hT.map_mul_right (diagLeft A B M a)]
    rw [mul_sub, mul_add, ← h312, h313, sub_self]
  · have h315 : T (offDiagMk A B M p *
          (offDiagMk A B M m * diagRight A B M b + offDiagMk A B M n * diagRight A B M b)) =
        offDiagMk A B M p *
          T (offDiagMk A B M m * diagRight A B M b + offDiagMk A B M n * diagRight A B M b) :=
      hT.map_mul_right _ _
    have hpm : offDiagMk A B M p * (offDiagMk A B M m * diagRight A B M b) = 0 := by
      rw [← mul_assoc, offDiagMk_mul_offDiagMk', zero_mul]
    have hpn : offDiagMk A B M p * (offDiagMk A B M n * diagRight A B M b) = 0 := by
      rw [← mul_assoc, offDiagMk_mul_offDiagMk', zero_mul]
    have h316 : T (offDiagMk A B M p *
          (offDiagMk A B M m * diagRight A B M b + offDiagMk A B M n * diagRight A B M b)) =
        offDiagMk A B M p * T (offDiagMk A B M m * diagRight A B M b) +
          offDiagMk A B M p * T (offDiagMk A B M n * diagRight A B M b) := by
      rw [mul_add, ← hT.map_mul_right (offDiagMk A B M p),
        ← hT.map_mul_right (offDiagMk A B M p), hpm, hpn, add_zero, hT.map_zero, add_zero]
    rw [mul_sub, mul_add, ← h315, h316, sub_self]

/-- **Lemma 3.5 (`\label{lem3.5}`, `main.tex` lines 718–785)**: for $m, n \in \mathcal{T}_{12}$,
$T(m + n) = T(m) + T(n)$. -/
theorem lem3_5 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing B]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (m n : M) :
    T (offDiagMk A B M m + offDiagMk A B M n) =
      T (offDiagMk A B M m) + T (offDiagMk A B M n) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_diagRight_and_mul_offDiagMk (fun b ↦ ?_) (fun p ↦ ?_)
  · have h319 : T ((offDiagMk A B M m + offDiagMk A B M n) * diagRight A B M b) =
        T (offDiagMk A B M m + offDiagMk A B M n) * diagRight A B M b :=
      hT.map_mul_left _ _
    have h320 : T ((offDiagMk A B M m + offDiagMk A B M n) * diagRight A B M b) =
        T (offDiagMk A B M m) * diagRight A B M b +
          T (offDiagMk A B M n) * diagRight A B M b := by
      rw [add_mul, lem3_4 hT b m n, hT.map_mul_left, hT.map_mul_left]
    rw [sub_mul, add_mul, ← h319, h320, sub_self]
  · have h322 : T ((offDiagMk A B M m + offDiagMk A B M n) * offDiagMk A B M p) =
        T (offDiagMk A B M m + offDiagMk A B M n) * offDiagMk A B M p :=
      hT.map_mul_left _ _
    have h323 : T ((offDiagMk A B M m + offDiagMk A B M n) * offDiagMk A B M p) =
        T (offDiagMk A B M m) * offDiagMk A B M p +
          T (offDiagMk A B M n) * offDiagMk A B M p := by
      rw [add_mul, ← hT.map_mul_left (offDiagMk A B M m), ← hT.map_mul_left (offDiagMk A B M n),
        offDiagMk_mul_offDiagMk', offDiagMk_mul_offDiagMk', add_zero, hT.map_zero, add_zero]
    rw [sub_mul, add_mul, ← h322, h323, sub_self]

/-- **Lemma 3.6(i) (`\label{lem3.6}`, `main.tex` lines 787–854)**: for
$a_1, a_2 \in \mathcal{T}_{11}$, $T(a_1 + a_2) = T(a_1) + T(a_2)$. -/
theorem lem3_6_left [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing B]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (a₁ a₂ : A) :
    T (diagLeft A B M a₁ + diagLeft A B M a₂) =
      T (diagLeft A B M a₁) + T (diagLeft A B M a₂) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_diagRight_and_mul_offDiagMk (fun t₂ ↦ ?_) (fun m ↦ ?_)
  · have h326 : T ((diagLeft A B M a₁ + diagLeft A B M a₂) * diagRight A B M t₂) =
        T (diagLeft A B M a₁ + diagLeft A B M a₂) * diagRight A B M t₂ :=
      hT.map_mul_left _ _
    have h327 : T ((diagLeft A B M a₁ + diagLeft A B M a₂) * diagRight A B M t₂) =
        T (diagLeft A B M a₁) * diagRight A B M t₂ +
          T (diagLeft A B M a₂) * diagRight A B M t₂ := by
      rw [add_mul, ← hT.map_mul_left (diagLeft A B M a₁), ← hT.map_mul_left (diagLeft A B M a₂),
        diagLeft_mul_diagRight', diagLeft_mul_diagRight', add_zero, hT.map_zero, add_zero]
    rw [sub_mul, add_mul, ← h326, h327, sub_self]
  · have h329 : T ((diagLeft A B M a₁ + diagLeft A B M a₂) * offDiagMk A B M m) =
        T (diagLeft A B M a₁ + diagLeft A B M a₂) * offDiagMk A B M m :=
      hT.map_mul_left _ _
    have h330 : T ((diagLeft A B M a₁ + diagLeft A B M a₂) * offDiagMk A B M m) =
        T (diagLeft A B M a₁) * offDiagMk A B M m +
          T (diagLeft A B M a₂) * offDiagMk A B M m := by
      rw [add_mul, diagLeft_mul_offDiagMk' a₁ m, diagLeft_mul_offDiagMk' a₂ m,
        lem3_5 hT (a₁ • m) (a₂ • m), ← diagLeft_mul_offDiagMk' a₁ m,
        ← diagLeft_mul_offDiagMk' a₂ m, hT.map_mul_left, hT.map_mul_left]
    rw [sub_mul, add_mul, ← h329, h330, sub_self]

/-- **Lemma 3.6(ii) (`\label{lem3.6}`, `main.tex` lines 787–854)**: for
$b_1, b_2 \in \mathcal{T}_{22}$, $T(b_1 + b_2) = T(b_1) + T(b_2)$. -/
theorem lem3_6_right [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing B]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (b₁ b₂ : B) :
    T (diagRight A B M b₁ + diagRight A B M b₂) =
      T (diagRight A B M b₁) + T (diagRight A B M b₂) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_diagLeft_mul_and_offDiagMk_mul (fun a ↦ ?_) (fun m ↦ ?_)
  · have h1 : T (diagLeft A B M a * (diagRight A B M b₁ + diagRight A B M b₂)) =
        diagLeft A B M a * T (diagRight A B M b₁ + diagRight A B M b₂) :=
      hT.map_mul_right _ _
    have h2 : T (diagLeft A B M a * (diagRight A B M b₁ + diagRight A B M b₂)) =
        diagLeft A B M a * T (diagRight A B M b₁) +
          diagLeft A B M a * T (diagRight A B M b₂) := by
      rw [mul_add, ← hT.map_mul_right (diagLeft A B M a), ← hT.map_mul_right (diagLeft A B M a),
        diagLeft_mul_diagRight', diagLeft_mul_diagRight', add_zero, hT.map_zero, add_zero]
    rw [mul_sub, mul_add, ← h1, h2, sub_self]
  · have h1 : T (offDiagMk A B M m * (diagRight A B M b₁ + diagRight A B M b₂)) =
        offDiagMk A B M m * T (diagRight A B M b₁ + diagRight A B M b₂) :=
      hT.map_mul_right _ _
    have h2 : T (offDiagMk A B M m * (diagRight A B M b₁ + diagRight A B M b₂)) =
        offDiagMk A B M m * T (diagRight A B M b₁) +
          offDiagMk A B M m * T (diagRight A B M b₂) := by
      rw [mul_add, offDiagMk_mul_diagRight' m b₁, offDiagMk_mul_diagRight' m b₂,
        lem3_5 hT (op b₁ • m) (op b₂ • m), ← offDiagMk_mul_diagRight' m b₁,
        ← offDiagMk_mul_diagRight' m b₂, hT.map_mul_right, hT.map_mul_right]
    rw [mul_sub, mul_add, ← h1, h2, sub_self]

/-- **Lemma 3.6 (`\label{lem3.6}`, `main.tex` lines 787–854)**: combined statement of
Lemma 3.6(i) and (ii). -/
theorem lem3_6 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing B]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (a₁ a₂ : A) (b₁ b₂ : B) :
    T (diagLeft A B M a₁ + diagLeft A B M a₂) =
        T (diagLeft A B M a₁) + T (diagLeft A B M a₂) ∧
      T (diagRight A B M b₁ + diagRight A B M b₂) =
        T (diagRight A B M b₁) + T (diagRight A B M b₂) :=
  ⟨lem3_6_left hT a₁ a₂, lem3_6_right hT b₁ b₂⟩

/-- **Lemma 3.7 (`\label{lem3.7}`, `main.tex` lines 859–935)**: for $a \in \mathcal{T}_{11}$,
$b \in \mathcal{T}_{22}$, and $m \in \mathcal{T}_{12}$,
$T(a + m + b) = T(a) + T(m) + T(b)$. -/
theorem lem3_7 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing A]
    [IsRightFaithfulRing B]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T)
    (a : A) (m : M) (b : B) :
    T (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) =
      T (diagLeft A B M a) + T (offDiagMk A B M m) + T (diagRight A B M b) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_diagRight_and_mul_diagLeft (fun t₂ ↦ ?_) (fun a₁ ↦ ?_)
  · have h336 : T ((diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) *
          diagRight A B M t₂) =
        T (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) * diagRight A B M t₂ :=
      hT.map_mul_left _ _
    have h337 : T ((diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) *
          diagRight A B M t₂) =
        T (diagLeft A B M a) * diagRight A B M t₂ +
          T (offDiagMk A B M m) * diagRight A B M t₂ +
          T (diagRight A B M b) * diagRight A B M t₂ := by
      have hat₂ : T (diagLeft A B M a) * diagRight A B M t₂ = 0 := by
        rw [← hT.map_mul_left, diagLeft_mul_diagRight', hT.map_zero]
      rw [add_mul, add_mul, diagLeft_mul_diagRight', zero_add, offDiagMk_mul_diagRight',
        diagRight_mul_diagRight', add_comm, lem3_2_right hT (b * t₂) (op t₂ • m),
        ← diagRight_mul_diagRight', ← offDiagMk_mul_diagRight', hT.map_mul_left, hT.map_mul_left,
        hat₂, zero_add, add_comm]
    rw [sub_mul, add_mul, add_mul, ← h336, h337, sub_self]
  · have h333 : T ((diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) *
          diagLeft A B M a₁) =
        T (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) * diagLeft A B M a₁ :=
      hT.map_mul_left _ _
    have h334 : T ((diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) *
          diagLeft A B M a₁) =
        T (diagLeft A B M a) * diagLeft A B M a₁ +
          T (offDiagMk A B M m) * diagLeft A B M a₁ +
          T (diagRight A B M b) * diagLeft A B M a₁ := by
      have hma₁ : T (offDiagMk A B M m) * diagLeft A B M a₁ = 0 := by
        rw [← hT.map_mul_left, offDiagMk_mul_diagLeft', hT.map_zero]
      have hba₁ : T (diagRight A B M b) * diagLeft A B M a₁ = 0 := by
        rw [← hT.map_mul_left, diagRight_mul_diagLeft', hT.map_zero]
      rw [add_mul, add_mul, offDiagMk_mul_diagLeft', diagRight_mul_diagLeft', add_zero, add_zero,
        hT.map_mul_left, hma₁, hba₁, add_zero, add_zero]
    rw [sub_mul, add_mul, add_mul, ← h333, h334, sub_self]

/-- **Theorem 3.1 (`\label{thm3.1}`, `main.tex` lines 517–534 & 940–957)**: let
$\mathcal{T} = \mathrm{Tri}(A, M, B)$ be a triangular ring satisfying:
- (i) $A a = 0 \implies a = 0$ (`[IsLeftFaithfulRing A]`),
- (ii) $b B = 0 \implies b = 0$ (`[IsRightFaithfulRing B]`),
- (iii) $a A = 0 \implies a = 0$ (`[IsRightFaithfulRing A]`).

If $T : \mathcal{T} \to \mathcal{T}$ satisfies $T(a b) = T(a) b = a T(b)$ for all
$a, b \in \mathcal{T}$, then $T$ is additive and $T$ is a two-sided centralizer. -/
theorem thm3_1 [IsTriangularBimodule A B M] [IsLeftFaithfulRing A] [IsRightFaithfulRing B]
    [IsRightFaithfulRing A]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T) :
    IsAdditiveMap T ∧ IsTwoSidedCentralizerMap T := by
  have hadd : IsAdditiveMap T := by
    rw [isAdditiveMap_iff]
    intro t u
    have htu := eq_diagLeft_add_offDiagMk_add_diagRight (t + u)
    have ht := eq_diagLeft_add_offDiagMk_add_diagRight t
    have hu := eq_diagLeft_add_offDiagMk_add_diagRight u
    calc
      T (t + u) =
          T (diagLeft A B M (t.fst + u.fst)) +
            T (offDiagMk A B M (t.offDiag + u.offDiag)) +
            T (diagRight A B M (t.snd + u.snd)) := by
        rw [htu, add_fst, add_offDiag, add_snd, lem3_7 hT]
      _ = (T (diagLeft A B M t.fst) + T (diagLeft A B M u.fst)) +
            (T (offDiagMk A B M t.offDiag) + T (offDiagMk A B M u.offDiag)) +
            (T (diagRight A B M t.snd) + T (diagRight A B M u.snd)) := by
        rw [diagLeft_add, offDiagMk_add, diagRight_add, lem3_6_left hT, lem3_5 hT, lem3_6_right hT]
      _ = (T (diagLeft A B M t.fst) + T (offDiagMk A B M t.offDiag) +
            T (diagRight A B M t.snd)) +
          (T (diagLeft A B M u.fst) + T (offDiagMk A B M u.offDiag) +
            T (diagRight A B M u.snd)) := by
        abel
      _ = T t + T u := by
        rw [← lem3_7 hT t.fst t.offDiag t.snd, ← lem3_7 hT u.fst u.offDiag u.snd, ← ht, ← hu]
  exact ⟨hadd, hT.toIsTwoSidedCentralizerMap hadd⟩

/-- Bundled `AddMonoidHom` corollary of Theorem 3.1: any map `T` satisfying
`IsMulTwoSidedCentralizer T` bundles into an additive endomorphism satisfying
`Ring.IsCentralizer`. -/
theorem thm3_1_isCentralizer [IsTriangularBimodule A B M] [IsLeftFaithfulRing A]
    [IsRightFaithfulRing B] [IsRightFaithfulRing A]
    {T : FormalTriangular A B M → FormalTriangular A B M} (hT : IsMulTwoSidedCentralizer T) :
    Ring.IsCentralizer ((thm3_1 hT).1.toAddMonoidHom T) :=
  (thm3_1 hT).2.toIsCentralizer

end TriangularTwoSidedCentralizers

/-! ### 3. Non-vacuity on $\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ and Example 3.8 -/

/-- Non-vacuity witness for Theorem 3.1 on the genuinely non-unital triangular
ring $\mathcal{T} = \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$: for any integer
`c : ℤ`, integer scaling `T x = c • x` satisfies `IsMulTwoSidedCentralizer` and all hypotheses
of `thm3_1`, hence is an additive two-sided centralizer. -/
theorem thm3_1_evenThreeInt_scale (c : ℤ) :
    IsMulTwoSidedCentralizer (fun x : FormalTriangular EvenInt ThreeInt ℤ ↦ c • x) ∧
      IsAdditiveMap (fun x : FormalTriangular EvenInt ThreeInt ℤ ↦ c • x) ∧
      IsTwoSidedCentralizerMap (fun x : FormalTriangular EvenInt ThreeInt ℤ ↦ c • x) := by
  have hmul : IsMulTwoSidedCentralizer (fun x : FormalTriangular EvenInt ThreeInt ℤ ↦ c • x) :=
    fun a b ↦ ⟨((AddMonoidHom.mulRight b).map_zsmul c a).symm,
      ((AddMonoidHom.mulLeft a).map_zsmul c b).symm⟩
  exact ⟨hmul, thm3_1 hmul⟩

/-- The off-diagonal element $e_{12} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ in
$\mathcal{T} = \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ from Example 3.8
(`main.tex` lines 960–982). -/
def ex3_8_elem : FormalTriangular EvenInt ThreeInt ℤ :=
  offDiagMk EvenInt ThreeInt ℤ 1

/-- Definitional unfolding of `ex3_8_elem`. -/
theorem ex3_8_elem_def :
    ex3_8_elem = offDiagMk EvenInt ThreeInt ℤ 1 := by rfl

/-- In Example 3.8 (`main.tex` lines 964–975),
$\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} t \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} = 0$
for every $t \in \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$. -/
theorem ex3_8_mul_mul_eq_zero (t : FormalTriangular EvenInt ThreeInt ℤ) :
    ex3_8_elem * t * ex3_8_elem = 0 := by
  rw [ex3_8_elem_def]
  ext <;> simp

/-- In Example 3.8 (`main.tex` lines 977–981),
$\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \ne 0$. -/
theorem ex3_8_ne_zero : ex3_8_elem ≠ 0 := by
  intro h
  have h1 : (1 : ℤ) = 0 := by simpa [ex3_8_elem_def] using congrArg offDiag h
  exact one_ne_zero h1

/-- **Example 3.8 (`main.tex` lines 960–982)**: the triangular ring
$\mathcal{T} = \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ is not a semi-prime ring
(`IsElementwiseSemiprimeRing`). -/
theorem ex3_8_not_isElementwiseSemiprimeRing :
    ¬ IsElementwiseSemiprimeRing (FormalTriangular EvenInt ThreeInt ℤ) := by
  rw [isElementwiseSemiprimeRing_iff]
  exact fun h ↦ ex3_8_ne_zero (h ex3_8_elem ex3_8_mul_mul_eq_zero)

/-- **Example 3.8 (`main.tex` lines 960–982)**: the triangular ring
$\mathcal{T} = \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ does not satisfy
`IsSemiprimeRing`. -/
theorem ex3_8_not_isSemiprimeRing :
    ¬ IsSemiprimeRing (FormalTriangular EvenInt ThreeInt ℤ) := by
  rw [← isElementwiseSemiprimeRing_iff_isSemiprimeRing]
  exact ex3_8_not_isElementwiseSemiprimeRing

/-- **Example 3.8 (`main.tex` lines 960–982)**: the triangular ring
$\mathcal{T} = \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ is not a prime ring
(`IsElementwisePrimeRing`). -/
theorem ex3_8_not_isElementwisePrimeRing :
    ¬ IsElementwisePrimeRing (FormalTriangular EvenInt ThreeInt ℤ) :=
  fun h ↦ ex3_8_not_isElementwiseSemiprimeRing h.isElementwiseSemiprimeRing

end Papers.arxiv_2301_08093
