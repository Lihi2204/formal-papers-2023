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

public import Papers.arxiv_2305_08871.FreeProbability
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.NonAssoc.PreLie.Basic

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Planar Algebraic Calculus on Noncommutative Formal Power Series

This module formalizes Section 3 of Ebrahimi-Fard and Patras, *Effective Action in Free
Probability* (`arXiv:2305.08871v1`), over the canonical noncommutative formal word-series carrier
`TauCeti.WordSeries ι K`.

## Main declarations

- `Papers.arxiv_2305_08871.G1`, `G0`, `Gc`, `IsFiniteFunctional`, `substFinite`:
  canonical subsets of `TauCeti.WordSeries ι K` and finite-functional substitution.
- `Papers.arxiv_2305_08871.shiftedComp`, `leftPrec`, `rightSucc`: shifted composition `f • g`,
  left product `f ≺ g`, and right product `f ≻ g`, together with the univariate isomorphism
  `muUnivar` intertwining `shiftedComp` with formal series substitution.
- `Papers.arxiv_2305_08871.shiftedComp_assoc`, `ShiftedGroup`,
  `exists_shiftedGroup_noncomm`, `leftPrec_leftPrec`, `mul_shiftedComp`, `mul_leftPrec`,
  `mul_rightSucc`: associativity of shifted composition, the noncommutative `Group` structure on
  `G1`, the right module law `(f ≺ g) ≺ h = f ≺ (g • h)`, and Cauchy distributivity identities.
- `Papers.arxiv_2305_08871.preLieMul`, `TangentPreLie`, `preLieBracket`: the tangent right
  pre-Lie algebra structure on `G0` with explicit word insertion formula, `RightPreLieRing` /
  `RightPreLieAlgebra` instances, Lie bracket Jacobi identity, and univariate polynomial formulas.

## Source correspondence

- `1PI_final-arXiv-1.tex`:
  - Section `\label{sec:series}`: subsets `G^1_X`, `G^0_X`, `G^c_X`, finite functionals,
    `\label{monoprod}` (`shiftedComp`), `muUnivar`, associativity Proposition, `ShiftedGroup`
    non-commutativity Proposition, right pre-Lie algebra (`preLieMul`, `TangentPreLie`,
    `preLieBracket`, univariate specialization), `\label{leftprod,rightprod}` (`leftPrec`,
    `rightSucc`), Speicher Example, right module Lemma, and Cauchy distributivity Lemma.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_08871

open Finset TauCeti

/-! ### Subsets of `WordSeries` and finite functionals -/

section PlanarAlgebraSubsets

variable {ι K : Type*}

/-- Subset `G^1_X` of series with constant term `1`. -/
def G1 [Semiring K] : Set (WordSeries ι K) :=
  {f | WordSeries.constantCoeff f = 1}

/-- Subset `G^0_X` of series with constant term `0`. -/
def G0 [Semiring K] : Set (WordSeries ι K) :=
  {f | WordSeries.constantCoeff f = 0}

/-- Subset `G^c_X` of tangent-to-identity series (`f_0 = 0` and `f_i = 1` for all `i`). -/
def Gc [Semiring K] : Set (WordSeries ι K) :=
  {f | WordSeries.constantCoeff f = 0 ∧ ∀ i : ι, WordSeries.coeff (FreeMonoid.of i) f = 1}

/-- Finite functional predicate: a series viewed as a function on words has finite support. -/
@[expose] def IsFiniteFunctional [Zero K] (f : WordSeries ι K) : Prop :=
  (Function.support fun w => WordSeries.coeff w f).Finite

theorem mem_G1_iff [Semiring K] {f : WordSeries ι K} :
    f ∈ (G1 : Set (WordSeries ι K)) ↔ WordSeries.constantCoeff f = 1 :=
  Iff.rfl

theorem mem_G0_iff [Semiring K] {f : WordSeries ι K} :
    f ∈ (G0 : Set (WordSeries ι K)) ↔ WordSeries.constantCoeff f = 0 :=
  Iff.rfl

theorem mem_Gc_iff [Semiring K] {f : WordSeries ι K} :
    f ∈ (Gc : Set (WordSeries ι K)) ↔
      WordSeries.constantCoeff f = 0 ∧ ∀ i : ι, WordSeries.coeff (FreeMonoid.of i) f = 1 :=
  Iff.rfl

theorem G1_eq_one_add_G0 [Ring K] (f : WordSeries ι K) :
    f ∈ (G1 : Set (WordSeries ι K)) ↔ ∃ g ∈ (G0 : Set (WordSeries ι K)), f = 1 + g := by
  rw [mem_G1_iff]
  refine ⟨fun hf => ⟨f - 1, ?_, by abel⟩, ?_⟩
  · simp [mem_G0_iff, hf]
  · rintro ⟨g, hg, rfl⟩
    simp [mem_G0_iff] at hg
    simp [hg]

/-- Substitution `f ∘ g` of a finite functional `f` at an arbitrary field `g : ι → WordSeries κ K`
without requiring `constantCoeff (g i) = 0`. -/
def substFinite {κ : Type*} [CommSemiring K] (f : WordSeries ι K)
    (hf : IsFiniteFunctional f) (g : ι → WordSeries κ K) : WordSeries κ K :=
  ∑ w ∈ Set.Finite.toFinset hf, WordSeries.coeff w f • FreeMonoid.lift g w

theorem substFinite_def {κ : Type*} [CommSemiring K] (f : WordSeries ι K)
    (hf : IsFiniteFunctional f) (g : ι → WordSeries κ K) :
    substFinite f hf g =
      ∑ w ∈ Set.Finite.toFinset hf, WordSeries.coeff w f • FreeMonoid.lift g w := by
  rfl

private lemma coeff_finset_sum {κ α R : Type*} [AddCommMonoid R] (w : FreeMonoid κ)
    (s : Finset α) (f : α → WordSeries κ R) :
    WordSeries.coeff w (∑ a ∈ s, f a) = ∑ a ∈ s, WordSeries.coeff w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [sum_insert ha, ih]

/-- For constant-free fields `g`, `substFinite f hf g` agrees with `WordSeries.subst f g`. -/
theorem substFinite_eq_subst {κ : Type*} [Fintype ι] [CommSemiring K] (f : WordSeries ι K)
    (hf : IsFiniteFunctional f) {g : ι → WordSeries κ K}
    (hg : ∀ i, WordSeries.constantCoeff (g i) = 0) :
    substFinite f hf g = WordSeries.subst f g := by
  classical
  ext v
  rw [substFinite_def, coeff_finset_sum]
  let S := Set.Finite.toFinset hf
  let N := max v.toList.length (S.sup fun w => w.toList.length)
  have hNv : v.toList.length ≤ N := le_max_left _ _
  have hNsub : S ⊆ WordSeries.wordsOfLengthLe (ι := ι) N := by
    intro w hw
    rw [WordSeries.mem_wordsOfLengthLe]
    exact le_trans (Finset.le_sup (f := fun u : FreeMonoid ι => u.toList.length) hw)
      (le_max_right _ _)
  rw [WordSeries.coeff_subst_eq_sum_of_le f hg hNv, ← sum_subset hNsub]
  · refine sum_congr rfl fun w _ => ?_
    simp [smul_eq_mul]
  · intro w _ hw
    have hcoeff0 : WordSeries.coeff w f = 0 := by
      by_contra hne
      exact hw (Set.Finite.mem_toFinset hf |>.mpr hne)
    simp [hcoeff0]

end PlanarAlgebraSubsets

/-! ### Shifted composition, left/right products, and group structure -/

section ShiftedComposition

variable {ι K : Type*} [CommSemiring K]

/-- Shifted composition `(f • g)(x) := g(x) f(x g(x))` on `TauCeti.WordSeries ι K`. -/
def shiftedComp [Fintype ι] (f g : WordSeries ι K) : WordSeries ι K :=
  g * WordSeries.substRight f g

theorem shiftedComp_def [Fintype ι] (f g : WordSeries ι K) :
    shiftedComp f g = g * WordSeries.substRight f g := by
  rfl

/-- Left product `(f ≺ g)(x) := f(x g(x))`. -/
def leftPrec [Fintype ι] (f g : WordSeries ι K) : WordSeries ι K :=
  WordSeries.substRight f g

theorem leftPrec_def [Fintype ι] (f g : WordSeries ι K) :
    leftPrec f g = WordSeries.substRight f g := by
  rfl

@[simp]
theorem constantCoeff_shiftedComp [Fintype ι] (f g : WordSeries ι K) :
    WordSeries.constantCoeff (shiftedComp f g) =
      WordSeries.constantCoeff g * WordSeries.constantCoeff f := by
  simp [shiftedComp_def]

@[simp]
theorem constantCoeff_leftPrec [Fintype ι] (f g : WordSeries ι K) :
    WordSeries.constantCoeff (leftPrec f g) = WordSeries.constantCoeff f := by
  simp [leftPrec_def]

@[simp]
theorem shiftedComp_one_left [Fintype ι] (g : WordSeries ι K) :
    shiftedComp (1 : WordSeries ι K) g = g := by
  simp [shiftedComp_def]

@[simp]
theorem shiftedComp_one_right [Fintype ι] (f : WordSeries ι K) :
    shiftedComp f (1 : WordSeries ι K) = f := by
  simp [shiftedComp_def]

@[simp]
theorem shiftedComp_zero_left [Fintype ι] (g : WordSeries ι K) :
    shiftedComp (0 : WordSeries ι K) g = 0 := by
  simp [shiftedComp_def]

/-- Associativity of shifted composition `(f • g) • h = f • (g • h)`. -/
theorem shiftedComp_assoc [Fintype ι] (f g h : WordSeries ι K) :
    shiftedComp (shiftedComp f g) h = shiftedComp f (shiftedComp g h) := by
  simp only [shiftedComp_def, WordSeries.substRight_mul, WordSeries.substRight_substRight,
    mul_assoc]

/-- Right module law `(f ≺ g) ≺ h = f ≺ (g • h)`. -/
theorem leftPrec_leftPrec [Fintype ι] (f g h : WordSeries ι K) :
    leftPrec (leftPrec f g) h = leftPrec f (shiftedComp g h) := by
  simp only [leftPrec_def, shiftedComp_def, WordSeries.substRight_substRight]

/-- Cauchy product distributivity for shifted composition: `(f g) • h = (f • h) (g ≺ h)`. -/
theorem mul_shiftedComp [Fintype ι] (f g h : WordSeries ι K) :
    shiftedComp (f * g) h = shiftedComp f h * leftPrec g h := by
  simp only [shiftedComp_def, leftPrec_def, WordSeries.substRight_mul, mul_assoc]

/-- Cauchy product distributivity for `leftPrec`: `(f g) ≺ h = (f ≺ h) (g ≺ h)`. -/
theorem mul_leftPrec [Fintype ι] (f g h : WordSeries ι K) :
    leftPrec (f * g) h = leftPrec f h * leftPrec g h := by
  simp only [leftPrec_def, WordSeries.substRight_mul]

/-- Single-letter embedding `μ(f) = x f` mapping `G^1` bijectively onto `G^c` and
intertwining `shiftedComp` with formal series substitution. -/
def muUnivar [Unique ι] (f : WordSeries ι K) : WordSeries ι K :=
  WordSeries.X default * f

theorem muUnivar_def [Unique ι] (f : WordSeries ι K) :
    muUnivar f = WordSeries.X default * f := by
  rfl

theorem muUnivar_injective [Unique ι] : Function.Injective (muUnivar (ι := ι) (K := K)) := by
  intro f g h
  ext w
  have hw := congrArg (WordSeries.coeff (FreeMonoid.of default * w)) h
  have hX : (WordSeries.X (default : ι) : WordSeries ι K) =
      WordSeries.monomial (FreeMonoid.of default) 1 := by
    ext v; classical simp
  simpa only [muUnivar_def, hX, WordSeries.coeff_monomial_mul, one_mul] using hw

theorem muUnivar_mem_Gc_iff [Unique ι] (f : WordSeries ι K) :
    muUnivar f ∈ (Gc : Set (WordSeries ι K)) ↔ f ∈ (G1 : Set (WordSeries ι K)) := by
  have hX : (WordSeries.X (default : ι) : WordSeries ι K) =
      WordSeries.monomial (FreeMonoid.of default) 1 := by
    ext w; classical simp
  have hcoeff : WordSeries.coeff (FreeMonoid.of default) (muUnivar f) =
      WordSeries.constantCoeff f := by
    rw [muUnivar_def, hX]
    simpa [WordSeries.constantCoeff_apply] using
      WordSeries.coeff_monomial_mul (FreeMonoid.of (default : ι)) (1 : FreeMonoid ι) (1 : K) f
  rw [mem_Gc_iff, mem_G1_iff]
  refine ⟨fun h => by rw [← hcoeff]; exact h.2 default, fun hf => ⟨by simp [muUnivar_def], ?_⟩⟩
  intro i
  rw [Subsingleton.elim i default, hcoeff, hf]

theorem muUnivar_shiftedComp [Unique ι] (f g : WordSeries ι K) :
    muUnivar (shiftedComp f g) =
      WordSeries.subst (muUnivar f) (fun _ => muUnivar g) := by
  have h0 : WordSeries.constantCoeff (muUnivar g) = 0 := by simp [muUnivar_def]
  rw [muUnivar_def (shiftedComp f g), shiftedComp_def, ← mul_assoc,
    muUnivar_def f, WordSeries.subst_mul (fun _ => h0),
    WordSeries.subst_X (fun _ => h0), muUnivar_def g, WordSeries.substRight_def]
  congr 2
  funext i
  rw [Subsingleton.elim i default]

/-- Single-letter embedding `μ(f) = x f` as a `K`-linear map on formal word series. -/
def muUnivarLinearMap [Unique ι] : WordSeries ι K →ₗ[K] WordSeries ι K where
  toFun := muUnivar
  map_add' f g := by simp [muUnivar_def, mul_add]
  map_smul' r f := by simp [muUnivar_def]

@[simp]
theorem muUnivarLinearMap_apply [Unique ι] (f : WordSeries ι K) :
    muUnivarLinearMap f = muUnivar f := by
  rfl

/-- In the single-letter case, `μ(f) = x f` maps `G^1_X` bijectively onto `G^c_X`. -/
theorem muUnivar_bijOn_G1_Gc [Unique ι] :
    Set.BijOn (muUnivar (ι := ι) (K := K)) G1 Gc := by
  refine ⟨fun f hf => (muUnivar_mem_Gc_iff f).mpr hf, ?_, ?_⟩
  · intro f _ g _ hfg
    exact muUnivar_injective hfg
  · intro h hh
    rw [mem_Gc_iff] at hh
    let f : WordSeries ι K :=
      WordSeries.mk fun w => WordSeries.coeff (FreeMonoid.of (default : ι) * w) h
    refine ⟨f, ?_, ?_⟩
    · rw [mem_G1_iff, WordSeries.constantCoeff_apply, WordSeries.coeff_mk, mul_one]
      exact hh.2 default
    · have hX : (WordSeries.X (default : ι) : WordSeries ι K) =
          WordSeries.monomial (FreeMonoid.of default) 1 := by
        ext v; classical simp
      ext w
      cases hl : w.toList with
      | nil =>
        have hw1 : w = 1 := FreeMonoid.ext hl
        subst hw1
        rw [← WordSeries.constantCoeff_apply, ← WordSeries.constantCoeff_apply, muUnivar_def]
        simp [hh.1]
      | cons j xs =>
        have hj : j = default := Subsingleton.elim j default
        subst hj
        have hw : w = FreeMonoid.of (default : ι) * FreeMonoid.ofList xs :=
          FreeMonoid.ext (by simp [hl])
        rw [hw, muUnivar_def, hX, WordSeries.coeff_monomial_mul, one_mul, WordSeries.coeff_mk]

end ShiftedComposition

section ShiftedRingLaws

variable {ι K : Type*}

/-- Right product `(f ≻ g)(x) := (g(x) - 1) f(x g(x))`. -/
def rightSucc [Fintype ι] [CommRing K] (f g : WordSeries ι K) : WordSeries ι K :=
  (g - 1) * WordSeries.substRight f g

theorem rightSucc_def [Fintype ι] [CommRing K] (f g : WordSeries ι K) :
    rightSucc f g = (g - 1) * WordSeries.substRight f g := by
  rfl

@[simp]
theorem constantCoeff_rightSucc [Fintype ι] [CommRing K] (f g : WordSeries ι K) :
    WordSeries.constantCoeff (rightSucc f g) =
      (WordSeries.constantCoeff g - 1) * WordSeries.constantCoeff f := by
  simp [rightSucc_def]

/-- Decomposition `f • g = f ≺ g + f ≻ g`. -/
theorem shiftedComp_eq_leftPrec_add_rightSucc [Fintype ι] [CommRing K] (f g : WordSeries ι K) :
    shiftedComp f g = leftPrec f g + rightSucc f g := by
  rw [shiftedComp_def, leftPrec_def, rightSucc_def]
  noncomm_ring

/-- Cauchy product distributivity for `rightSucc`: `(f g) ≻ h = (f ≻ h) (g ≺ h)`. -/
theorem mul_rightSucc [Fintype ι] [CommRing K] (f g h : WordSeries ι K) :
    rightSucc (f * g) h = rightSucc f h * leftPrec g h := by
  simp only [rightSucc_def, leftPrec_def, WordSeries.substRight_mul, mul_assoc]

/-- Closure of `G^0` under `leftPrec`, `rightSucc`, and `shiftedComp`. -/
theorem mem_G0_of_mem_G0 [Fintype ι] [CommRing K] {f g : WordSeries ι K}
    (hf : f ∈ (G0 : Set (WordSeries ι K))) :
    leftPrec f g ∈ (G0 : Set (WordSeries ι K)) ∧
      rightSucc f g ∈ (G0 : Set (WordSeries ι K)) ∧
      shiftedComp f g ∈ (G0 : Set (WordSeries ι K)) := by
  rw [mem_G0_iff] at hf
  simp [mem_G0_iff, hf]

/-- Free cumulant-moment functional equation written in terms of `leftPrec`:
`M(x) = 1 + (K ≺ M)(x)`. -/
theorem jointMomentSeries_eq_one_add_leftPrec {A : Type*} [Fintype ι] [CommRing K] [Monoid A]
    (φ : A → K) (hφ : φ 1 = 1) (a : ι → A) :
    jointMomentSeries φ a = 1 + leftPrec (jointRSeries φ a) (jointMomentSeries φ a) :=
  jointMomentSeries_eq_one_add_substRight_jointRSeries φ hφ a

/-- The group `G^• := (G^1_X, •)` of formal power series with constant coefficient `1` under
shifted composition. -/
@[ext]
structure ShiftedGroup (ι K : Type*) [Semiring K] where
  /-- Underlying formal word series with constant coefficient `1`. -/
  val : WordSeries ι K
  /-- Constant term equals `1`. -/
  constantCoeff_eq_one : WordSeries.constantCoeff val = 1

namespace ShiftedGroup

@[simp]
lemma constantCoeff_val [Semiring K] (f : ShiftedGroup ι K) :
    WordSeries.constantCoeff f.val = 1 :=
  f.constantCoeff_eq_one

instance [Semiring K] : One (ShiftedGroup ι K) :=
  ⟨⟨1, map_one _⟩⟩

@[simp]
lemma one_val [Semiring K] : (1 : ShiftedGroup ι K).val = 1 := by
  rfl

instance [Fintype ι] [CommSemiring K] : Mul (ShiftedGroup ι K) :=
  ⟨fun f g => ⟨shiftedComp f.val g.val, by simp⟩⟩

@[simp]
lemma mul_val [Fintype ι] [CommSemiring K] (f g : ShiftedGroup ι K) :
    (f * g).val = shiftedComp f.val g.val := by
  rfl

instance [Fintype ι] [CommRing K] : Inv (ShiftedGroup ι K) :=
  ⟨fun f => ⟨WordSeries.invRight f.val, WordSeries.constantCoeff_invRight f.val⟩⟩

@[simp]
lemma inv_val [Fintype ι] [CommRing K] (f : ShiftedGroup ι K) :
    (f⁻¹ : ShiftedGroup ι K).val = WordSeries.invRight f.val := by
  rfl

instance [Fintype ι] [CommRing K] : Group (ShiftedGroup ι K) where
  mul_assoc f g h := by
    ext w
    simp [shiftedComp_assoc]
  one_mul f := by
    ext w
    simp
  mul_one f := by
    ext w
    simp
  inv_mul_cancel f := by
    apply ShiftedGroup.ext
    rw [mul_val, inv_val, shiftedComp_def]
    have h := WordSeries.invRight_mul_substRight (WordSeries.constantCoeff_invRight f.val)
    rwa [WordSeries.invRight_invRight f.constantCoeff_eq_one] at h

end ShiftedGroup

/-- Subset `G^1_X` is closed under unit, Cauchy multiplication, and Cauchy inversion. -/
theorem mem_G1_one [Semiring K] : (1 : WordSeries ι K) ∈ (G1 : Set (WordSeries ι K)) := by
  simp [mem_G1_iff]

theorem mem_G1_mul [Semiring K] {f g : WordSeries ι K}
    (hf : f ∈ (G1 : Set (WordSeries ι K))) (hg : g ∈ (G1 : Set (WordSeries ι K))) :
    f * g ∈ (G1 : Set (WordSeries ι K)) := by
  rw [mem_G1_iff] at hf hg ⊢
  simp [hf, hg]

theorem mem_G1_invUnit [Ring K] (f : WordSeries ι K) :
    WordSeries.invUnit f ∈ (G1 : Set (WordSeries ι K)) := by
  rw [mem_G1_iff]
  exact WordSeries.constantCoeff_invUnit f

theorem mul_invUnit_of_mem_G1 [Ring K] {f : WordSeries ι K}
    (hf : f ∈ (G1 : Set (WordSeries ι K))) :
    f * WordSeries.invUnit f = 1 :=
  WordSeries.mul_invUnit hf

theorem invUnit_mul_of_mem_G1 [Ring K] {f : WordSeries ι K}
    (hf : f ∈ (G1 : Set (WordSeries ι K))) :
    WordSeries.invUnit f * f = 1 :=
  WordSeries.invUnit_mul hf

/-- The subset `G^1_X` equipped with the Cauchy product as a noncommutative group. -/
@[ext]
structure CauchyGroup (ι K : Type*) [Ring K] where
  /-- Underlying formal word series with constant coefficient `1`. -/
  val : WordSeries ι K
  /-- Constant term equals `1`. -/
  constantCoeff_eq_one : WordSeries.constantCoeff val = 1

namespace CauchyGroup

variable [Ring K]

@[simp]
lemma constantCoeff_val (f : CauchyGroup ι K) :
    WordSeries.constantCoeff f.val = 1 :=
  f.constantCoeff_eq_one

instance : One (CauchyGroup ι K) :=
  ⟨⟨1, map_one _⟩⟩

@[simp]
lemma one_val : (1 : CauchyGroup ι K).val = 1 := by
  rfl

instance : Mul (CauchyGroup ι K) :=
  ⟨fun f g => ⟨f.val * g.val, by simp⟩⟩

@[simp]
lemma mul_val (f g : CauchyGroup ι K) : (f * g).val = f.val * g.val := by
  rfl

instance : Inv (CauchyGroup ι K) :=
  ⟨fun f => ⟨WordSeries.invUnit f.val, WordSeries.constantCoeff_invUnit f.val⟩⟩

@[simp]
lemma inv_val (f : CauchyGroup ι K) : (f⁻¹ : CauchyGroup ι K).val = WordSeries.invUnit f.val := by
  rfl

instance : Group (CauchyGroup ι K) where
  mul_assoc f g h := by ext w; simp [mul_assoc]
  one_mul f := by ext w; simp
  mul_one f := by ext w; simp
  inv_mul_cancel f := by
    apply CauchyGroup.ext
    rw [mul_val, inv_val, one_val]
    exact WordSeries.invUnit_mul f.constantCoeff_eq_one

end CauchyGroup

/-- For any nonempty alphabet over a nontrivial commutative ring, `(G^1_X, •)` is genuinely
noncommutative. -/
theorem exists_shiftedGroup_noncomm [Fintype ι] [CommRing K] [Nonempty ι] [Nontrivial K] :
    ∃ f g : ShiftedGroup ι K, f * g ≠ g * f := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let f : ShiftedGroup ι K := ⟨1 + WordSeries.X i, by simp⟩
  let g : ShiftedGroup ι K := ⟨1 + (WordSeries.X i) ^ 2, by simp⟩
  refine ⟨f, g, ?_⟩
  intro h
  have hc := congrArg (fun x : ShiftedGroup ι K =>
    WordSeries.coeff (FreeMonoid.ofList [i, i, i]) x.val) h
  have h13 : (WordSeries.X i : WordSeries ι K) * WordSeries.X i * WordSeries.X i =
      WordSeries.monomial (FreeMonoid.ofList [i, i, i]) 1 := by
    simpa [List.map_cons, List.prod_cons, mul_assoc] using
      WordSeries.list_prod_X (R := K) [i, i, i]
  have h12 : (WordSeries.X i : WordSeries ι K) ^ 2 =
      WordSeries.monomial (FreeMonoid.ofList [i, i]) 1 := by
    simpa [pow_two, List.map_cons, List.prod_cons] using
      WordSeries.list_prod_X (R := K) [i, i]
  have hf_val : (f * g).val =
      (1 + (WordSeries.X i) ^ 2) * (1 + WordSeries.X i * (1 + (WordSeries.X i) ^ 2)) := by
    rw [ShiftedGroup.mul_val, shiftedComp_def]
    simp only [f, g, WordSeries.substRight_add, WordSeries.substRight_one, WordSeries.substRight_X]
  have hg_val : (g * f).val =
      (1 + WordSeries.X i) * (1 + (WordSeries.X i * (1 + WordSeries.X i)) ^ 2) := by
    rw [ShiftedGroup.mul_val, shiftedComp_def]
    simp only [f, g, WordSeries.substRight_add, WordSeries.substRight_one, pow_two,
      WordSeries.substRight_mul, WordSeries.substRight_X]
  classical
  have hne0 : FreeMonoid.ofList [i, i, i] ≠ (1 : FreeMonoid ι) := fun e => by
    have := congrArg (fun w : FreeMonoid ι => w.toList.length) e; simp at this
  have hne1 : FreeMonoid.ofList [i, i, i] ≠ FreeMonoid.of i := fun e => by
    have := congrArg (fun w : FreeMonoid ι => w.toList.length) e; simp at this
  have hne2 : FreeMonoid.ofList [i, i, i] ≠ FreeMonoid.ofList [i, i] := fun e => by
    have := congrArg (fun w : FreeMonoid ι => w.toList.length) e; simp at this
  have hX : (WordSeries.X i : WordSeries ι K) ∈ WordSeries.filtration 1 := by
    rw [WordSeries.filtration_one, RingHom.mem_ker]; simp
  have h2 := WordSeries.pow_mem_filtration hX 2
  have hdeg5 : WordSeries.coeff (FreeMonoid.ofList [i, i, i])
      ((WordSeries.X i : WordSeries ι K) ^ 2 * (WordSeries.X i ^ 2 * WordSeries.X i)) = 0 := by
    have h3 := WordSeries.mul_mem_filtration h2 hX
    have hmem : (WordSeries.X i : WordSeries ι K) ^ 2 * (WordSeries.X i ^ 2 * WordSeries.X i) ∈
        WordSeries.filtration 5 := by
      simpa using WordSeries.mul_mem_filtration h2 h3
    exact (WordSeries.mem_filtration _ 5).mp hmem _ (by simp)
  have hdeg4 : WordSeries.coeff (FreeMonoid.ofList [i, i, i])
      (WordSeries.C (3 : K) * ((WordSeries.X i : WordSeries ι K) ^ 2 * (WordSeries.X i) ^ 2)) =
      0 := by
    have hm : WordSeries.C (3 : K) *
        ((WordSeries.X i : WordSeries ι K) ^ 2 * (WordSeries.X i) ^ 2) ∈
        WordSeries.filtration 4 :=
      Ideal.mul_mem_left _ _ (by simpa using WordSeries.mul_mem_filtration h2 h2)
    exact (WordSeries.mem_filtration _ 4).mp hm _ (by simp)
  have hC_smul : ∀ (c : K) (x : WordSeries ι K),
      c • x = WordSeries.C c * x := fun c x => by
    rw [Algebra.smul_def, WordSeries.algebraMap_eq_C]
  have h3_lhs : WordSeries.coeff (FreeMonoid.ofList [i, i, i]) (f * g).val = 2 := by
    have hexp : (f * g).val =
        1 + WordSeries.X i + WordSeries.X i ^ 2 +
          WordSeries.C (2 : K) * (WordSeries.X i * WordSeries.X i * WordSeries.X i) +
          WordSeries.X i ^ 2 * (WordSeries.X i ^ 2 * WordSeries.X i) := by
      have h2C : (2 : K) • (WordSeries.X i * WordSeries.X i * WordSeries.X i : WordSeries ι K) =
          WordSeries.C (2 : K) * (WordSeries.X i * WordSeries.X i * WordSeries.X i) :=
        hC_smul 2 _
      rw [hf_val, ← h2C, two_smul]
      noncomm_ring
    rw [hexp, WordSeries.coeff_add, hdeg5, add_zero]
    simp only [WordSeries.coeff_add, WordSeries.coeff_one, hne0, ↓reduceIte,
      WordSeries.coeff_X, hne1, h12, WordSeries.coeff_monomial, hne2,
      WordSeries.coeff_C_mul, h13, zero_add, add_zero, mul_one]
  have h3_rhs : WordSeries.coeff (FreeMonoid.ofList [i, i, i]) (g * f).val = 3 := by
    have hexp : (g * f).val =
        1 + WordSeries.X i + WordSeries.X i ^ 2 +
          WordSeries.C (3 : K) * (WordSeries.X i * WordSeries.X i * WordSeries.X i) +
          WordSeries.C (3 : K) * ((WordSeries.X i ^ 2) * (WordSeries.X i) ^ 2) +
          (WordSeries.X i ^ 2) * (WordSeries.X i ^ 2 * WordSeries.X i) := by
      have h3a : (3 : K) • (WordSeries.X i * WordSeries.X i * WordSeries.X i : WordSeries ι K) =
          WordSeries.C (3 : K) * (WordSeries.X i * WordSeries.X i * WordSeries.X i) :=
        hC_smul 3 _
      have h3b : (3 : K) • ((WordSeries.X i ^ 2) * (WordSeries.X i) ^ 2 : WordSeries ι K) =
          WordSeries.C (3 : K) * ((WordSeries.X i ^ 2) * (WordSeries.X i) ^ 2) :=
        hC_smul 3 _
      rw [hg_val, ← h3a, ← h3b]
      simp only [show (3 : K) = 1 + 1 + 1 by ring, add_smul, one_smul]
      noncomm_ring
    rw [hexp, WordSeries.coeff_add, hdeg5, add_zero, WordSeries.coeff_add, hdeg4, add_zero]
    simp only [WordSeries.coeff_add, WordSeries.coeff_one, hne0, ↓reduceIte,
      WordSeries.coeff_X, hne1, h12, WordSeries.coeff_monomial, hne2,
      WordSeries.coeff_C_mul, h13, zero_add, add_zero, mul_one]
  rw [h3_lhs, h3_rhs] at hc
  have h10 : (1 : K) = 0 := by
    calc (1 : K) = 3 - 2 := by ring
      _ = 0 := sub_eq_zero.mpr hc.symm
  exact one_ne_zero h10

end ShiftedRingLaws

/-! ### Tangent right pre-Lie algebra on `G^0_X` -/

section PreLieAlgebra

variable {ι K : Type*}

private def wordSplice {α : Type*} (L : List α) (k m : ℕ) : List α :=
  L.take k ++ L.drop (k + m)

private def wordSeg {α : Type*} (L : List α) (k m : ℕ) : List α :=
  (L.drop k).take m

private def wordSplice2 {α : Type*} (L : List α) (p₁ m₁ p₂ m₂ : ℕ) : List α :=
  L.take p₁ ++ (L.drop (p₁ + m₁)).take (p₂ - (p₁ + m₁)) ++ L.drop (p₂ + m₂)

/-- Right pre-Lie insertion product `a ◁ b` on `TauCeti.WordSeries ι K`, summing over all ways
to insert subwords of `b` into words of `a`. On monomials:
`x_u ◁ x_v = ∑_{k=0}^{|u|} x_{u_{<k}} x_v x_{u_{≥k}}`. -/
def preLieMul [CommSemiring K] (a b : WordSeries ι K) : WordSeries ι K :=
  WordSeries.mk fun w =>
    ∑ k ∈ range (w.toList.length + 1),
      ∑ m ∈ range (w.toList.length - k + 1),
        WordSeries.coeff (FreeMonoid.ofList (wordSplice w.toList k m)) a *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList k m)) b

theorem preLieMul_def [CommSemiring K] (a b : WordSeries ι K) :
    preLieMul a b = WordSeries.mk fun w =>
      ∑ k ∈ range (w.toList.length + 1),
        ∑ m ∈ range (w.toList.length - k + 1),
          WordSeries.coeff (FreeMonoid.ofList (w.toList.take k ++ w.toList.drop (k + m))) a *
            WordSeries.coeff (FreeMonoid.ofList ((w.toList.drop k).take m)) b := by
  rfl

theorem coeff_preLieMul [CommSemiring K] (a b : WordSeries ι K) (w : FreeMonoid ι) :
    WordSeries.coeff w (preLieMul a b) =
      ∑ k ∈ range (w.toList.length + 1),
        ∑ m ∈ range (w.toList.length - k + 1),
          WordSeries.coeff (FreeMonoid.ofList (w.toList.take k ++ w.toList.drop (k + m))) a *
            WordSeries.coeff (FreeMonoid.ofList ((w.toList.drop k).take m)) b :=
  WordSeries.coeff_mk _ w

private lemma coeff_preLieMul_private [CommSemiring K] (a b : WordSeries ι K) (w : FreeMonoid ι) :
    WordSeries.coeff w (preLieMul a b) =
      ∑ k ∈ range (w.toList.length + 1),
        ∑ m ∈ range (w.toList.length - k + 1),
          WordSeries.coeff (FreeMonoid.ofList (wordSplice w.toList k m)) a *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList k m)) b :=
  WordSeries.coeff_mk _ w

@[simp]
theorem constantCoeff_preLieMul [CommSemiring K] (a b : WordSeries ι K) :
    WordSeries.constantCoeff (preLieMul a b) =
      WordSeries.constantCoeff a * WordSeries.constantCoeff b := by
  rw [WordSeries.constantCoeff_apply, coeff_preLieMul]
  simp [WordSeries.constantCoeff_apply]

@[simp]
theorem zero_preLieMul [CommSemiring K] (b : WordSeries ι K) : preLieMul 0 b = 0 := by
  ext w; simp [coeff_preLieMul]

@[simp]
theorem preLieMul_zero [CommSemiring K] (a : WordSeries ι K) : preLieMul a 0 = 0 := by
  ext w; simp [coeff_preLieMul]

theorem add_preLieMul [CommSemiring K] (a₁ a₂ b : WordSeries ι K) :
    preLieMul (a₁ + a₂) b = preLieMul a₁ b + preLieMul a₂ b := by
  ext w
  simp only [coeff_preLieMul, WordSeries.coeff_add, add_mul, sum_add_distrib]

theorem preLieMul_add [CommSemiring K] (a b₁ b₂ : WordSeries ι K) :
    preLieMul a (b₁ + b₂) = preLieMul a b₁ + preLieMul a b₂ := by
  ext w
  simp only [coeff_preLieMul, WordSeries.coeff_add, mul_add, sum_add_distrib]

theorem smul_preLieMul [CommSemiring K] (r : K) (a b : WordSeries ι K) :
    preLieMul (r • a) b = r • preLieMul a b := by
  ext w
  simp only [coeff_preLieMul, WordSeries.coeff_smul, smul_eq_mul, mul_sum, mul_assoc]

theorem preLieMul_smul [CommSemiring K] (r : K) (a b : WordSeries ι K) :
    preLieMul a (r • b) = r • preLieMul a b := by
  ext w
  simp only [coeff_preLieMul, WordSeries.coeff_smul, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => by ring

theorem neg_preLieMul [CommRing K] (a b : WordSeries ι K) :
    preLieMul (-a) b = -preLieMul a b := by
  ext w
  simp [coeff_preLieMul]

theorem preLieMul_neg [CommRing K] (a b : WordSeries ι K) :
    preLieMul a (-b) = -preLieMul a b := by
  ext w
  simp [coeff_preLieMul]

/-- Explicit word-insertion formula on monomials:
`x_u ◁ x_v = ∑_{k=0}^{|u|} x_{u_{<k}} x_v x_{u_{≥k}}`. -/
theorem preLieMul_monomial [CommSemiring K] (u v : FreeMonoid ι) (r s : K) :
    preLieMul (WordSeries.monomial u r) (WordSeries.monomial v s) =
      ∑ k ∈ range (u.toList.length + 1),
        WordSeries.monomial
          (FreeMonoid.ofList (u.toList.take k ++ v.toList ++ u.toList.drop k)) (r * s) := by
  classical
  ext w
  rw [coeff_preLieMul_private, coeff_finset_sum]
  by_cases hlen : w.toList.length = u.toList.length + v.toList.length
  · have hm : ∀ k ∈ range (w.toList.length + 1),
        (∑ m ∈ range (w.toList.length - k + 1),
          WordSeries.coeff (FreeMonoid.ofList (wordSplice w.toList k m))
              (WordSeries.monomial u r) *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList k m))
              (WordSeries.monomial v s)) =
        if k ≤ u.toList.length then
          WordSeries.coeff (FreeMonoid.ofList (wordSplice w.toList k v.toList.length))
              (WordSeries.monomial u r) *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList k v.toList.length))
              (WordSeries.monomial v s)
        else 0 := by
      intro k hk
      rw [mem_range] at hk
      by_cases hku : k ≤ u.toList.length
      · simp only [hku, ↓reduceIte]
        rw [sum_eq_single v.toList.length]
        · intro m hm_mem hm_ne
          rw [mem_range] at hm_mem
          have hne_v : FreeMonoid.ofList (wordSeg w.toList k m) ≠ v := by
            intro heq
            have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) heq
            simp only [wordSeg, List.length_take, List.length_drop] at hl
            omega
          simp [hne_v]
        · intro hnot
          exfalso; apply hnot
          rw [mem_range]; omega
      · simp only [hku, ↓reduceIte]
        refine sum_eq_zero fun m hm => ?_
        rw [mem_range] at hm
        have hne : FreeMonoid.ofList (wordSeg w.toList k m) ≠ v := by
          intro heq
          have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) heq
          simp only [wordSeg, List.length_take, List.length_drop] at hl
          omega
        simp [hne]
    have hsplit : (∑ k ∈ range (w.toList.length + 1),
        ∑ m ∈ range (w.toList.length - k + 1),
          WordSeries.coeff (FreeMonoid.ofList (wordSplice w.toList k m))
              (WordSeries.monomial u r) *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList k m))
              (WordSeries.monomial v s)) =
        ∑ k ∈ range (u.toList.length + 1),
          WordSeries.coeff (FreeMonoid.ofList (wordSplice w.toList k v.toList.length))
              (WordSeries.monomial u r) *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList k v.toList.length))
              (WordSeries.monomial v s) := by
      trans ∑ k ∈ range (w.toList.length + 1),
          if k ≤ u.toList.length then
            WordSeries.coeff (FreeMonoid.ofList (wordSplice w.toList k v.toList.length))
                (WordSeries.monomial u r) *
              WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList k v.toList.length))
                (WordSeries.monomial v s)
          else 0
      · exact sum_congr rfl hm
      · rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext k; simp only [mem_filter, mem_range]; omega
    rw [hsplit]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    simp only [WordSeries.coeff_monomial]
    have hcond : (FreeMonoid.ofList (wordSplice w.toList k v.toList.length) = u ∧
        FreeMonoid.ofList (wordSeg w.toList k v.toList.length) = v) ↔
        w = FreeMonoid.ofList (u.toList.take k ++ v.toList ++ u.toList.drop k) := by
      constructor
      · rintro ⟨hu', hv'⟩
        have h1 := congrArg FreeMonoid.toList hu'
        have h2 := congrArg FreeMonoid.toList hv'
        simp only [wordSplice, wordSeg] at h1 h2
        apply FreeMonoid.ext
        have hw_split : w.toList =
            w.toList.take k ++ (w.toList.drop k).take v.toList.length ++
              w.toList.drop (k + v.toList.length) := by
          have hd := List.take_append_drop v.toList.length (w.toList.drop k)
          rw [List.drop_drop, Nat.add_comm k v.toList.length] at hd
          have hd2 : List.take v.toList.length (List.drop k w.toList) ++
              List.drop (k + v.toList.length) w.toList = List.drop k w.toList := by
            simp
          rw [List.append_assoc, hd2, List.take_append_drop]
        have htk : (w.toList.take k).length = k := List.length_take_of_le (by omega)
        have hu_tk : u.toList.take k = w.toList.take k := by
          have := congrArg (List.take k) h1
          rw [List.take_append, htk, Nat.sub_self, List.take_zero, List.append_nil,
            List.take_take, min_self] at this
          simpa [htk] using this.symm
        have hu_dr : u.toList.drop k = w.toList.drop (k + v.toList.length) := by
          have := congrArg (List.drop k) h1
          rw [List.drop_append, htk, Nat.sub_self, List.drop_zero,
            List.drop_eq_nil_of_le htk.le, List.nil_append] at this
          exact this.symm
        rw [hw_split, h2, hu_tk, hu_dr]
      · intro hw'
        have hwl := congrArg FreeMonoid.toList hw'
        have htk_u : (u.toList.take k).length = k := List.length_take_of_le (by omega)
        refine ⟨FreeMonoid.ext ?_, FreeMonoid.ext ?_⟩
        · simp only [wordSplice, hwl, List.append_assoc]
          rw [List.take_append, List.take_take, min_self, htk_u, Nat.sub_self, List.take_zero,
            List.append_nil, List.drop_append, htk_u,
            List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_append,
            show k + v.toList.length - k = v.toList.length by omega,
            List.drop_eq_nil_of_le le_rfl, Nat.sub_self, List.drop_zero, List.nil_append,
            List.take_append_drop]
        · simp only [wordSeg, hwl, List.append_assoc]
          rw [List.drop_append, List.drop_eq_nil_of_le htk_u.le, htk_u, Nat.sub_self,
            List.drop_zero, List.nil_append, List.take_append,
            List.take_of_length_le le_rfl, Nat.sub_self, List.take_zero, List.append_nil]
    by_cases hA : FreeMonoid.ofList (wordSplice w.toList k v.toList.length) = u
    · by_cases hB : FreeMonoid.ofList (wordSeg w.toList k v.toList.length) = v
      · have hR := hcond.mp ⟨hA, hB⟩
        simp only [hA, hB, ↓reduceIte]
        have hR' : w = { toList := u.toList.take k } * (v * { toList := u.toList.drop k }) := by
          simpa [List.append_assoc] using hR
        simp [hR']
      · have hR : w ≠ FreeMonoid.ofList (u.toList.take k ++ v.toList ++ u.toList.drop k) :=
          fun h => hB (hcond.mpr h).2
        simp [hB, show w ≠ { toList := u.toList.take k } * (v * { toList := u.toList.drop k }) by
          simpa [List.append_assoc] using hR]
    · have hR : w ≠ FreeMonoid.ofList (u.toList.take k ++ v.toList ++ u.toList.drop k) :=
        fun h => hA (hcond.mpr h).1
      simp [hA, show w ≠ { toList := u.toList.take k } * (v * { toList := u.toList.drop k }) by
        simpa [List.append_assoc] using hR]
  · have hL0 : (∑ k ∈ range (w.toList.length + 1),
        ∑ m ∈ range (w.toList.length - k + 1),
          WordSeries.coeff (FreeMonoid.ofList (wordSplice w.toList k m))
              (WordSeries.monomial u r) *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList k m))
              (WordSeries.monomial v s)) = 0 := by
      refine sum_eq_zero fun k hk => sum_eq_zero fun m hm => ?_
      rw [mem_range] at hk hm
      by_cases hm_eq : m = v.toList.length
      · subst hm_eq
        have hne_u : FreeMonoid.ofList (wordSplice w.toList k v.toList.length) ≠ u := by
          intro heq
          have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) heq
          simp only [wordSplice, List.length_append, List.length_take, List.length_drop] at hl
          omega
        simp [hne_u]
      · have hne_v : FreeMonoid.ofList (wordSeg w.toList k m) ≠ v := by
          intro heq
          have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) heq
          simp only [wordSeg, List.length_take, List.length_drop] at hl
          omega
        simp [hne_v]
    have hR0 : (∑ k ∈ range (u.toList.length + 1),
        WordSeries.coeff w (WordSeries.monomial
          (FreeMonoid.ofList (u.toList.take k ++ v.toList ++ u.toList.drop k)) (r * s))) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk
      have hne : w ≠ FreeMonoid.ofList (u.toList.take k ++ v.toList ++ u.toList.drop k) := by
        intro heq
        have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) heq
        simp only [List.length_append, List.length_take, List.length_drop] at hl
        omega
      simp only [WordSeries.coeff_monomial, hne, ↓reduceIte]
    rw [hL0, hR0]

/-! #### Right pre-Lie identity via three-region decomposition -/

private lemma wordSplice_length {α : Type*} (L : List α) {k m : ℕ} (hkm : k + m ≤ L.length) :
    (wordSplice L k m).length = L.length - m := by
  simp only [wordSplice, List.length_append, List.length_take, List.length_drop]
  omega

private lemma take_append_left {α : Type*} (xs ys : List α) {n : ℕ} (h : n ≤ xs.length) :
    (xs ++ ys).take n = xs.take n := by
  rw [List.take_append, Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]

private lemma take_append_right {α : Type*} (xs ys : List α) {n : ℕ} (h : xs.length ≤ n) :
    (xs ++ ys).take n = xs ++ ys.take (n - xs.length) := by
  rw [List.take_append, List.take_of_length_le h]

private lemma drop_append_left {α : Type*} (xs ys : List α) {n : ℕ} (h : n ≤ xs.length) :
    (xs ++ ys).drop n = xs.drop n ++ ys := by
  rw [List.drop_append, Nat.sub_eq_zero_of_le h, List.drop_zero]

private lemma drop_append_right {α : Type*} (xs ys : List α) {n : ℕ} (h : xs.length ≤ n) :
    (xs ++ ys).drop n = ys.drop (n - xs.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private lemma wordSeg_nested {α : Type*} (L : List α) {p M q r : ℕ}
    (_h1 : p + M ≤ L.length) (h2 : q + r ≤ M) :
    wordSeg (wordSeg L p M) q r = wordSeg L (p + q) r := by
  simp only [wordSeg, List.drop_take, List.drop_drop, List.take_take]
  rw [add_comm p q]
  congr 1
  omega

private lemma wordSeg_wordSplice_nested {α : Type*} (L : List α) {p M q r : ℕ}
    (h1 : p + M ≤ L.length) (h2 : q + r ≤ M) :
    wordSeg (wordSplice L (p + q) r) p (M - r) = wordSplice (wordSeg L p M) q r := by
  have h1' : (L.take (p + q)).length = p + q := List.length_take_of_le (by omega)
  have h2' : (List.take q (L.drop p)).length = q := by
    simp only [List.length_take, List.length_drop]; omega
  simp only [wordSeg, wordSplice]
  rw [drop_append_left _ _ (by omega), List.drop_take]
  have h3' : (List.take (p + q - p) (List.drop p L)).length = q := by
    rw [show p + q - p = q by omega]; exact h2'
  rw [take_append_right _ _ (by omega), show p + q - p = q by omega, List.drop_take,
    List.drop_drop, List.take_take, min_eq_left (by omega), h2']
  congr 2
  · omega
  · congr 1; omega

private lemma wordSplice_wordSplice_nested {α : Type*} (L : List α) {p M q r : ℕ}
    (h1 : p + M ≤ L.length) (h2 : q + r ≤ M) :
    wordSplice (wordSplice L (p + q) r) p (M - r) = wordSplice L p M := by
  have htk : (L.take (p + q)).length = p + q := List.length_take_of_le (by omega)
  simp only [wordSplice]
  rw [take_append_left _ _ (by omega), List.take_take, min_eq_left (by omega),
    drop_append_right _ _ (by omega), List.drop_drop]
  congr 2; omega

private lemma wordSeg_wordSplice_left {α : Type*} (L : List α) {p₁ m₁ p₂ m₂ : ℕ}
    (h1 : p₁ + m₁ < p₂) (h2 : p₂ + m₂ ≤ L.length) :
    wordSeg (wordSplice L p₁ m₁) (p₂ - m₁) m₂ = wordSeg L p₂ m₂ := by
  have htk : (L.take p₁).length = p₁ := List.length_take_of_le (by omega)
  simp only [wordSeg, wordSplice]
  rw [drop_append_right _ _ (by omega), List.drop_drop]
  congr 2; omega

private lemma wordSplice_wordSplice_left {α : Type*} (L : List α) {p₁ m₁ p₂ m₂ : ℕ}
    (h1 : p₁ + m₁ < p₂) (h2 : p₂ + m₂ ≤ L.length) :
    wordSplice (wordSplice L p₁ m₁) (p₂ - m₁) m₂ = wordSplice2 L p₁ m₁ p₂ m₂ := by
  have htk : (L.take p₁).length = p₁ := List.length_take_of_le (by omega)
  simp only [wordSplice, wordSplice2]
  rw [take_append_right _ _ (by omega), htk, drop_append_right _ _ (by omega), htk,
    List.drop_drop]
  rw [show p₁ + m₁ + (p₂ - m₁ + m₂ - p₁) = p₂ + m₂ by omega,
    show p₂ - m₁ - p₁ = p₂ - (p₁ + m₁) by omega]

private lemma wordSeg_wordSplice_right {α : Type*} (L : List α) {p₁ m₁ p₂ m₂ : ℕ}
    (h1 : p₁ + m₁ < p₂) (h2 : p₂ + m₂ ≤ L.length) :
    wordSeg (wordSplice L p₂ m₂) p₁ m₁ = wordSeg L p₁ m₁ := by
  have htk : (L.take p₂).length = p₂ := List.length_take_of_le (by omega)
  have hsub : ((L.take p₂).drop p₁).length = p₂ - p₁ := by
    simp only [List.length_drop, htk]
  simp only [wordSeg, wordSplice]
  rw [drop_append_left _ _ (by omega), take_append_left _ _ (by omega),
    List.drop_take, List.take_take, min_eq_left (by omega)]

private lemma wordSplice_wordSplice_right {α : Type*} (L : List α) {p₁ m₁ p₂ m₂ : ℕ}
    (h1 : p₁ + m₁ < p₂) (h2 : p₂ + m₂ ≤ L.length) :
    wordSplice (wordSplice L p₂ m₂) p₁ m₁ = wordSplice2 L p₁ m₁ p₂ m₂ := by
  have htk : (L.take p₂).length = p₂ := List.length_take_of_le (by omega)
  simp only [wordSplice, wordSplice2]
  rw [take_append_left _ _ (by omega), List.take_take, min_eq_left (by omega),
    drop_append_left _ _ (by omega), List.drop_take, List.append_assoc]

private def idx2 (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 + p.2 ≤ n

private lemma mem_idx2 {n : ℕ} {p : ℕ × ℕ} : p ∈ idx2 n ↔ p.1 + p.2 ≤ n := by
  simp only [idx2, mem_filter, mem_product, mem_range]
  omega

private lemma sum_range_idx2 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ range (n + 1), ∑ m ∈ range (n - k + 1), f k m = ∑ p ∈ idx2 n, f p.1 p.2 := by
  rw [idx2, sum_filter, Finset.sum_product]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext m; simp only [mem_filter, mem_range]; omega

private def idx4 (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (idx2 n ×ˢ idx2 n).filter fun x => x.2.1 + x.2.2 ≤ n - x.1.2

private lemma mem_idx4 {n : ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)} :
    x ∈ idx4 n ↔ x.1.1 + x.1.2 ≤ n ∧ x.2.1 + x.2.2 ≤ n - x.1.2 := by
  simp only [idx4, mem_filter, mem_product, mem_idx2]
  omega

private def idxNest (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (idx2 n ×ˢ idx2 n).filter fun x => x.1.1 + x.1.2 ≤ n ∧ x.2.1 + x.2.2 ≤ x.1.2

private def idxDisj (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (idx2 n ×ˢ idx2 n).filter fun x => x.1.1 + x.1.2 < x.2.1 ∧ x.2.1 + x.2.2 ≤ n

private lemma mem_idxNest {n : ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)} :
    x ∈ idxNest n ↔ x.1.1 + x.1.2 ≤ n ∧ x.2.1 + x.2.2 ≤ x.1.2 := by
  simp only [idxNest, mem_filter, mem_product, mem_idx2]
  omega

private lemma mem_idxDisj {n : ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)} :
    x ∈ idxDisj n ↔ x.1.1 + x.1.2 < x.2.1 ∧ x.2.1 + x.2.2 ≤ n := by
  simp only [idxDisj, mem_filter, mem_product, mem_idx2]
  omega

private lemma coeff_preLieMul_assoc_left [CommSemiring K] (a b c : WordSeries ι K)
    (w : FreeMonoid ι) :
    WordSeries.coeff w (preLieMul (preLieMul a b) c) =
      WordSeries.coeff w (preLieMul a (preLieMul b c)) +
        ∑ x ∈ idxDisj w.toList.length,
          WordSeries.coeff (FreeMonoid.ofList (wordSplice2 w.toList x.1.1 x.1.2 x.2.1 x.2.2)) a *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.2.1 x.2.2)) b *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.1.1 x.1.2)) c +
        ∑ x ∈ idxDisj w.toList.length,
          WordSeries.coeff (FreeMonoid.ofList (wordSplice2 w.toList x.1.1 x.1.2 x.2.1 x.2.2)) a *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.1.1 x.1.2)) b *
            WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.2.1 x.2.2)) c := by
  classical
  set L := w.toList
  set N := L.length
  let g : (ℕ × ℕ) × (ℕ × ℕ) → K := fun x =>
    let u := wordSplice L x.1.1 x.1.2
    WordSeries.coeff (FreeMonoid.ofList (wordSplice u x.2.1 x.2.2)) a *
      WordSeries.coeff (FreeMonoid.ofList (wordSeg u x.2.1 x.2.2)) b *
      WordSeries.coeff (FreeMonoid.ofList (wordSeg L x.1.1 x.1.2)) c
  have hLHS : WordSeries.coeff w (preLieMul (preLieMul a b) c) = ∑ x ∈ idx4 N, g x := by
    rw [coeff_preLieMul_private, sum_range_idx2]
    trans ∑ jc ∈ idx2 N, ∑ ib ∈ idx2 (N - jc.2), g (jc, ib)
    · refine sum_congr rfl fun jc hjc => ?_
      have hlen : (wordSplice L jc.1 jc.2).length = N - jc.2 :=
        wordSplice_length L (mem_idx2.mp hjc)
      rw [coeff_preLieMul_private, hlen, sum_range_idx2, sum_mul]
    · rw [idx4, sum_filter, Finset.sum_product]
      refine sum_congr rfl fun jc hjc => ?_
      rw [mem_idx2] at hjc
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext ib; simp only [mem_filter, mem_idx2]; omega
  let A := (idx4 N).filter fun x => x.2.1 ≤ x.1.1 ∧ x.1.1 ≤ x.2.1 + x.2.2
  let B := (idx4 N).filter fun x => x.1.1 < x.2.1
  let C := (idx4 N).filter fun x => x.2.1 + x.2.2 < x.1.1
  have hAB : Disjoint A B := disjoint_left.mpr fun x hxA hxB => by
    simp only [A, B, mem_filter] at hxA hxB; omega
  have hAC : Disjoint A C := disjoint_left.mpr fun x hxA hxC => by
    simp only [A, C, mem_filter] at hxA hxC; omega
  have hBC : Disjoint B C := disjoint_left.mpr fun x hxB hxC => by
    simp only [B, C, mem_filter] at hxB hxC; omega
  have hU : idx4 N = A ∪ B ∪ C := by
    ext x
    simp only [A, B, C, mem_union, mem_filter, mem_idx4]
    omega
  have hSplit : ∑ x ∈ idx4 N, g x = (∑ x ∈ A, g x) + (∑ x ∈ B, g x) + (∑ x ∈ C, g x) := by
    rw [hU, sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), sum_union hAB]
  have hA : ∑ x ∈ A, g x = WordSeries.coeff w (preLieMul a (preLieMul b c)) := by
    rw [coeff_preLieMul_private, sum_range_idx2]
    have hRHS : (∑ p ∈ idx2 N,
        WordSeries.coeff (FreeMonoid.ofList (wordSplice L p.1 p.2)) a *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg L p.1 p.2)) (preLieMul b c)) =
        ∑ y ∈ idxNest N,
          WordSeries.coeff (FreeMonoid.ofList (wordSplice L y.1.1 y.1.2)) a *
            (WordSeries.coeff
                (FreeMonoid.ofList (wordSplice (wordSeg L y.1.1 y.1.2) y.2.1 y.2.2)) b *
              WordSeries.coeff
                (FreeMonoid.ofList (wordSeg (wordSeg L y.1.1 y.1.2) y.2.1 y.2.2)) c) := by
      rw [idxNest, sum_filter, Finset.sum_product]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_idx2] at hp
      have hseg_len : (wordSeg L p.1 p.2).length = p.2 := by
        simp only [wordSeg, List.length_take, List.length_drop]; omega
      rw [coeff_preLieMul_private, hseg_len, sum_range_idx2, mul_sum, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext q; simp only [mem_filter, mem_idx2]; omega
    rw [hRHS]
    refine sum_nbij' (fun x => ((x.2.1, x.2.2 + x.1.2), (x.1.1 - x.2.1, x.1.2)))
      (fun y => ((y.1.1 + y.2.1, y.2.2), (y.1.1, y.1.2 - y.2.2))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [A, mem_filter, mem_idx4, mem_idxNest] at hx ⊢
      omega
    · intro y hy
      simp only [mem_idxNest, A, mem_filter, mem_idx4] at hy ⊢
      omega
    · intro x hx
      simp only [A, mem_filter, mem_idx4] at hx
      apply Prod.ext <;> apply Prod.ext <;> simp; omega
    · intro y hy
      simp only [mem_idxNest] at hy
      apply Prod.ext <;> apply Prod.ext <;> simp; omega
    · intro x hx
      simp only [A, mem_filter, mem_idx4] at hx
      dsimp [g]
      have h1 : x.2.1 + (x.2.2 + x.1.2) ≤ L.length := by omega
      have h2 : (x.1.1 - x.2.1) + x.1.2 ≤ x.2.2 + x.1.2 := by omega
      have hk : x.2.1 + (x.1.1 - x.2.1) = x.1.1 := by omega
      have hm : x.2.2 + x.1.2 - x.1.2 = x.2.2 := by omega
      have hs1 := wordSplice_wordSplice_nested L h1 h2
      have hs2 := wordSeg_wordSplice_nested L h1 h2
      have hs3 := wordSeg_nested L h1 h2
      rw [hk, hm] at hs1 hs2
      rw [hk] at hs3
      rw [hs1, hs2, hs3, mul_assoc]
  have hB : ∑ x ∈ B, g x = ∑ x ∈ idxDisj N,
      WordSeries.coeff (FreeMonoid.ofList (wordSplice2 L x.1.1 x.1.2 x.2.1 x.2.2)) a *
        WordSeries.coeff (FreeMonoid.ofList (wordSeg L x.2.1 x.2.2)) b *
        WordSeries.coeff (FreeMonoid.ofList (wordSeg L x.1.1 x.1.2)) c := by
    refine sum_nbij' (fun x => ((x.1.1, x.1.2), (x.2.1 + x.1.2, x.2.2)))
      (fun y => ((y.1.1, y.1.2), (y.2.1 - y.1.2, y.2.2))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [B, mem_filter, mem_idx4, mem_idxDisj] at hx ⊢
      omega
    · intro y hy
      simp only [mem_idxDisj, B, mem_filter, mem_idx4] at hy ⊢
      omega
    · intro x hx
      simp only [B, mem_filter, mem_idx4] at hx
      apply Prod.ext <;> apply Prod.ext <;> simp
    · intro y hy
      simp only [mem_idxDisj] at hy
      apply Prod.ext <;> apply Prod.ext <;> simp; omega
    · intro x hx
      simp only [B, mem_filter, mem_idx4] at hx
      dsimp [g]
      have h1 : x.1.1 + x.1.2 < x.2.1 + x.1.2 := by omega
      have h2 : x.2.1 + x.1.2 + x.2.2 ≤ L.length := by omega
      have hs1 := wordSplice_wordSplice_left L h1 h2
      have hs2 := wordSeg_wordSplice_left L h1 h2
      rw [show x.2.1 + x.1.2 - x.1.2 = x.2.1 by omega] at hs1 hs2
      rw [hs1, hs2]
  have hC : ∑ x ∈ C, g x = ∑ x ∈ idxDisj N,
      WordSeries.coeff (FreeMonoid.ofList (wordSplice2 L x.1.1 x.1.2 x.2.1 x.2.2)) a *
        WordSeries.coeff (FreeMonoid.ofList (wordSeg L x.1.1 x.1.2)) b *
        WordSeries.coeff (FreeMonoid.ofList (wordSeg L x.2.1 x.2.2)) c := by
    refine sum_nbij' (fun x => ((x.2.1, x.2.2), (x.1.1, x.1.2)))
      (fun y => ((y.2.1, y.2.2), (y.1.1, y.1.2))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [C, mem_filter, mem_idx4, mem_idxDisj] at hx ⊢
      omega
    · intro y hy
      simp only [mem_idxDisj, C, mem_filter, mem_idx4] at hy ⊢
      omega
    · intro _ _; rfl
    · intro _ _; rfl
    · intro x hx
      simp only [C, mem_filter, mem_idx4] at hx
      dsimp [g]
      rw [wordSplice_wordSplice_right L hx.2 (by omega),
        wordSeg_wordSplice_right L hx.2 (by omega)]
  rw [hLHS, hSplit, hA, hB, hC]

/-- Right pre-Lie identity on `WordSeries`:
`(a ◁ b) ◁ c - a ◁ (b ◁ c) = (a ◁ c) ◁ b - a ◁ (c ◁ b)`. -/
theorem preLieMul_assoc_symm [CommRing K] (a b c : WordSeries ι K) :
    preLieMul (preLieMul a b) c - preLieMul a (preLieMul b c) =
      preLieMul (preLieMul a c) b - preLieMul a (preLieMul c b) := by
  ext w
  simp only [sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg,
    coeff_preLieMul_assoc_left]
  have hswap : (∑ x ∈ idxDisj w.toList.length,
        WordSeries.coeff (FreeMonoid.ofList (wordSplice2 w.toList x.1.1 x.1.2 x.2.1 x.2.2)) a *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.2.1 x.2.2)) c *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.1.1 x.1.2)) b) =
      ∑ x ∈ idxDisj w.toList.length,
        WordSeries.coeff (FreeMonoid.ofList (wordSplice2 w.toList x.1.1 x.1.2 x.2.1 x.2.2)) a *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.1.1 x.1.2)) b *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.2.1 x.2.2)) c :=
    sum_congr rfl fun _ _ => by ring
  have hswap2 : (∑ x ∈ idxDisj w.toList.length,
        WordSeries.coeff (FreeMonoid.ofList (wordSplice2 w.toList x.1.1 x.1.2 x.2.1 x.2.2)) a *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.1.1 x.1.2)) c *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.2.1 x.2.2)) b) =
      ∑ x ∈ idxDisj w.toList.length,
        WordSeries.coeff (FreeMonoid.ofList (wordSplice2 w.toList x.1.1 x.1.2 x.2.1 x.2.2)) a *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.2.1 x.2.2)) b *
          WordSeries.coeff (FreeMonoid.ofList (wordSeg w.toList x.1.1 x.1.2)) c :=
    sum_congr rfl fun _ _ => by ring
  rw [hswap, hswap2]
  ring

/-- The tangent space `TangentPreLie ι K := G^0_X` equipped with the right pre-Lie insertion
product `◁`. -/
@[ext]
structure TangentPreLie (ι K : Type*) [CommRing K] where
  /-- Underlying constant-free formal word series. -/
  val : WordSeries ι K
  /-- Constant term equals `0`. -/
  constantCoeff_eq_zero : WordSeries.constantCoeff val = 0

namespace TangentPreLie

variable [CommRing K]

@[simp]
lemma constantCoeff_val (f : TangentPreLie ι K) :
    WordSeries.constantCoeff f.val = 0 :=
  f.constantCoeff_eq_zero

instance : Zero (TangentPreLie ι K) :=
  ⟨⟨0, map_zero _⟩⟩

@[simp]
lemma zero_val : (0 : TangentPreLie ι K).val = 0 := by rfl

instance : Add (TangentPreLie ι K) :=
  ⟨fun f g => ⟨f.val + g.val, by simp⟩⟩

@[simp]
lemma add_val (f g : TangentPreLie ι K) : (f + g).val = f.val + g.val := by rfl

instance : Neg (TangentPreLie ι K) :=
  ⟨fun f => ⟨-f.val, by simp⟩⟩

@[simp]
lemma neg_val (f : TangentPreLie ι K) : (-f).val = -f.val := by rfl

instance : Sub (TangentPreLie ι K) :=
  ⟨fun f g => ⟨f.val - g.val, by simp⟩⟩

@[simp]
lemma sub_val (f g : TangentPreLie ι K) : (f - g).val = f.val - g.val := by rfl

instance : SMul ℕ (TangentPreLie ι K) :=
  ⟨fun n f => ⟨n • f.val, by simp⟩⟩

@[simp]
lemma nsmul_val (n : ℕ) (f : TangentPreLie ι K) : (n • f).val = n • f.val := by rfl

instance : SMul ℤ (TangentPreLie ι K) :=
  ⟨fun z f => ⟨z • f.val, by simp⟩⟩

@[simp]
lemma zsmul_val (z : ℤ) (f : TangentPreLie ι K) : (z • f).val = z • f.val := by rfl

instance : AddCommGroup (TangentPreLie ι K) where
  add_assoc a b c := by ext w; simp [add_assoc]
  zero_add a := by ext w; simp
  add_zero a := by ext w; simp
  sub_eq_add_neg a b := by ext w; simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero a := by ext w; simp
  nsmul_succ n a := by
    apply TangentPreLie.ext
    rw [nsmul_val, add_val, nsmul_val, add_nsmul, one_nsmul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext w; simp
  zsmul_succ' n a := by
    apply TangentPreLie.ext
    rw [zsmul_val, add_val, zsmul_val, Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    apply TangentPreLie.ext
    rw [zsmul_val, neg_val, zsmul_val, Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel a := by ext w; simp
  add_comm a b := by ext w; simp [add_comm]

instance : Mul (TangentPreLie ι K) :=
  ⟨fun f g => ⟨preLieMul f.val g.val, by simp⟩⟩

@[simp]
lemma mul_val (f g : TangentPreLie ι K) : (f * g).val = preLieMul f.val g.val := by rfl

instance : NonUnitalNonAssocRing (TangentPreLie ι K) where
  left_distrib a b c := by apply TangentPreLie.ext; simp [preLieMul_add]
  right_distrib a b c := by apply TangentPreLie.ext; simp [add_preLieMul]
  zero_mul a := by apply TangentPreLie.ext; simp
  mul_zero a := by apply TangentPreLie.ext; simp

instance : RightPreLieRing (TangentPreLie ι K) where
  assoc_symm' a b c := by
    apply TangentPreLie.ext
    simpa [associator] using preLieMul_assoc_symm a.val b.val c.val

instance : SMul K (TangentPreLie ι K) :=
  ⟨fun r f => ⟨r • f.val, by
    rw [WordSeries.constantCoeff_apply, WordSeries.coeff_smul, ← WordSeries.constantCoeff_apply,
      f.constantCoeff_eq_zero, smul_zero]⟩⟩

@[simp]
lemma smul_val (r : K) (f : TangentPreLie ι K) : (r • f).val = r • f.val := by rfl

instance : Module K (TangentPreLie ι K) where
  one_smul f := by ext w; simp
  mul_smul r s f := by ext w; simp [mul_smul]
  smul_zero r := by ext w; simp
  smul_add r f g := by ext w; simp [smul_add]
  add_smul r s f := by ext w; simp [add_smul]
  zero_smul f := by ext w; simp

instance : RightPreLieAlgebra K (TangentPreLie ι K) where
  smul_assoc r a b := by apply TangentPreLie.ext; simp [smul_preLieMul]
  smul_comm r a b := by apply TangentPreLie.ext; simp [preLieMul_smul]

end TangentPreLie

/-- Commutator Lie bracket `[a, b]_◁ := a ◁ b - b ◁ a` on `WordSeries ι K`. -/
def preLieBracket [CommRing K] (a b : WordSeries ι K) : WordSeries ι K :=
  preLieMul a b - preLieMul b a

theorem preLieBracket_def [CommRing K] (a b : WordSeries ι K) :
    preLieBracket a b = preLieMul a b - preLieMul b a := by
  rfl

@[simp]
theorem constantCoeff_preLieBracket [CommRing K] (a b : WordSeries ι K) :
    WordSeries.constantCoeff (preLieBracket a b) = 0 := by
  simp only [preLieBracket_def, map_sub, constantCoeff_preLieMul]
  ring

@[simp]
theorem preLieBracket_self [CommRing K] (a : WordSeries ι K) :
    preLieBracket a a = 0 := by
  simp [preLieBracket_def]

theorem preLieBracket_antisymm [CommRing K] (a b : WordSeries ι K) :
    preLieBracket a b = -preLieBracket b a := by
  simp [preLieBracket_def]

theorem preLieBracket_jacobi [CommRing K] (a b c : WordSeries ι K) :
    preLieBracket (preLieBracket a b) c + preLieBracket (preLieBracket b c) a +
      preLieBracket (preLieBracket c a) b = 0 := by
  have h1 := preLieMul_assoc_symm a b c
  have h2 := preLieMul_assoc_symm b c a
  have h3 := preLieMul_assoc_symm c a b
  simp only [preLieBracket_def, add_preLieMul, preLieMul_add, neg_preLieMul, preLieMul_neg,
    sub_eq_add_neg]
  calc
    preLieMul (preLieMul a b) c + -preLieMul (preLieMul b a) c +
          -(preLieMul c (preLieMul a b) + -preLieMul c (preLieMul b a)) +
        (preLieMul (preLieMul b c) a + -preLieMul (preLieMul c b) a +
          -(preLieMul a (preLieMul b c) + -preLieMul a (preLieMul c b))) +
        (preLieMul (preLieMul c a) b + -preLieMul (preLieMul a c) b +
          -(preLieMul b (preLieMul c a) + -preLieMul b (preLieMul a c)))
      = (preLieMul (preLieMul a b) c - preLieMul a (preLieMul b c) -
          (preLieMul (preLieMul a c) b - preLieMul a (preLieMul c b))) +
        (preLieMul (preLieMul b c) a - preLieMul b (preLieMul c a) -
          (preLieMul (preLieMul b a) c - preLieMul b (preLieMul a c))) +
        (preLieMul (preLieMul c a) b - preLieMul c (preLieMul a b) -
          (preLieMul (preLieMul c b) a - preLieMul c (preLieMul b a))) := by
        abel
    _ = 0 := by
        rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3, add_zero, add_zero]

/-- Associated Lie ring on `TangentPreLie ι K` with bracket `[a, b]_◁`. -/
scoped instance tangentLieRing [CommRing K] : LieRing (TangentPreLie ι K) where
  bracket a b := ⟨preLieBracket a.val b.val, constantCoeff_preLieBracket a.val b.val⟩
  add_lie a b c := by
    apply TangentPreLie.ext
    change preLieBracket (a.val + b.val) c.val =
      preLieBracket a.val c.val + preLieBracket b.val c.val
    simp [preLieBracket_def, add_preLieMul, preLieMul_add]
    abel
  lie_add a b c := by
    apply TangentPreLie.ext
    change preLieBracket a.val (b.val + c.val) =
      preLieBracket a.val b.val + preLieBracket a.val c.val
    simp [preLieBracket_def, add_preLieMul, preLieMul_add]
    abel
  lie_self a := by
    apply TangentPreLie.ext
    change preLieBracket a.val a.val = 0
    simp
  leibniz_lie a b c := by
    apply TangentPreLie.ext
    have hj := preLieBracket_jacobi a.val b.val c.val
    have hs1 : preLieBracket c.val a.val = -preLieBracket a.val c.val :=
      preLieBracket_antisymm c.val a.val
    have hs2 : preLieBracket (preLieBracket b.val c.val) a.val =
        -preLieBracket a.val (preLieBracket b.val c.val) :=
      preLieBracket_antisymm _ _
    have hneg2 : preLieBracket (-preLieBracket a.val c.val) b.val =
        -preLieBracket (preLieBracket a.val c.val) b.val := by
      simp only [preLieBracket_def, neg_preLieMul, preLieMul_neg]
      abel
    have hs3 : preLieBracket (preLieBracket a.val c.val) b.val =
        -preLieBracket b.val (preLieBracket a.val c.val) :=
      preLieBracket_antisymm _ _
    rw [hs1, hs2, hneg2, hs3, neg_neg] at hj
    change preLieBracket a.val (preLieBracket b.val c.val) =
      preLieBracket (preLieBracket a.val b.val) c.val +
        preLieBracket b.val (preLieBracket a.val c.val)
    rw [← sub_eq_zero]
    calc preLieBracket a.val (preLieBracket b.val c.val) -
          (preLieBracket (preLieBracket a.val b.val) c.val +
            preLieBracket b.val (preLieBracket a.val c.val))
        = -(preLieBracket (preLieBracket a.val b.val) c.val +
            -preLieBracket a.val (preLieBracket b.val c.val) +
            preLieBracket b.val (preLieBracket a.val c.val)) := by abel
      _ = -0 := congrArg Neg.neg hj
      _ = 0 := neg_zero

/-- Right action of `G^1_X` on `G^0_X` via `leftPrec`: `(f ≺ g) ≺ h = f ≺ (g • h)`. -/
def rightModuleAction [Fintype ι] [CommRing K] (f : TangentPreLie ι K) (g : ShiftedGroup ι K) :
    TangentPreLie ι K :=
  ⟨leftPrec f.val g.val, by simp⟩

@[simp]
lemma rightModuleAction_val [Fintype ι] [CommRing K] (f : TangentPreLie ι K)
    (g : ShiftedGroup ι K) :
    (rightModuleAction f g).val = leftPrec f.val g.val := by
  rfl

theorem rightModuleAction_one [Fintype ι] [CommRing K] (f : TangentPreLie ι K) :
    rightModuleAction f 1 = f := by
  ext w; simp [leftPrec_def]

theorem rightModuleAction_mul [Fintype ι] [CommRing K] (f : TangentPreLie ι K)
    (g h : ShiftedGroup ι K) :
    rightModuleAction (rightModuleAction f g) h = rightModuleAction f (g * h) := by
  ext w; simp [leftPrec_leftPrec]

private lemma X_pow_eq_monomial [Unique ι] [Semiring K] (n : ℕ) :
    (WordSeries.X (default : ι) : WordSeries ι K) ^ n =
      WordSeries.monomial (FreeMonoid.ofList (List.replicate n (default : ι))) 1 := by
  induction n with
  | zero =>
    ext w; classical simp
  | succ n ih =>
    rw [pow_succ, ih,
      show (WordSeries.X (default : ι) : WordSeries ι K) =
        WordSeries.monomial (FreeMonoid.of default) 1 by ext w; classical simp,
      WordSeries.monomial_mul_monomial, mul_one]
    congr 1
    apply FreeMonoid.ext
    simp [List.replicate_succ']

/-- Single-letter pre-Lie formula `x^n ◁ x^m = (n + 1) x^{n + m}`. -/
theorem preLieMul_X_pow [Unique ι] [CommSemiring K] (n m : ℕ) :
    preLieMul ((WordSeries.X (default : ι) : WordSeries ι K) ^ n)
        ((WordSeries.X (default : ι) : WordSeries ι K) ^ m) =
      ((n + 1 : ℕ) : K) • ((WordSeries.X (default : ι) : WordSeries ι K) ^ (n + m)) := by
  rw [X_pow_eq_monomial n, X_pow_eq_monomial m, preLieMul_monomial, one_mul]
  have hlen : (FreeMonoid.ofList (List.replicate n (default : ι))).toList.length = n := by simp
  rw [hlen]
  have hterm : ∀ k ∈ range (n + 1),
      WordSeries.monomial (FreeMonoid.ofList
        ((List.replicate n (default : ι)).take k ++ List.replicate m (default : ι) ++
          (List.replicate n (default : ι)).drop k)) (1 : K) =
      (WordSeries.X (default : ι) : WordSeries ι K) ^ (n + m) := fun k hk => by
    rw [mem_range] at hk
    rw [X_pow_eq_monomial (n + m)]
    congr 1
    apply FreeMonoid.ext
    simp only [List.take_replicate, List.drop_replicate]
    rw [min_eq_left (by omega), ← List.replicate_add, ← List.replicate_add,
      show k + m + (n - k) = n + m by omega]
  rw [sum_congr rfl hterm, sum_const, card_range, ← Nat.cast_smul_eq_nsmul K (n + 1)]

/-- Single-letter Lie bracket formula `[x^n, x^m]_◁ = (n - m) x^{n + m}`. -/
theorem preLieBracket_X_pow [Unique ι] [CommRing K] (n m : ℕ) :
    preLieBracket ((WordSeries.X (default : ι) : WordSeries ι K) ^ n)
        ((WordSeries.X (default : ι) : WordSeries ι K) ^ m) =
      ((n : K) - m) • ((WordSeries.X (default : ι) : WordSeries ι K) ^ (n + m)) := by
  rw [preLieBracket_def, preLieMul_X_pow n m, preLieMul_X_pow m n, add_comm m n, ← sub_smul]
  congr 1
  push_cast
  ring

end PreLieAlgebra

end Papers.arxiv_2305_08871
