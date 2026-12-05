module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, Nicolás Ciancaglini,
   Guido Bellomo, Santiago Figueira, Ariel Bendersky, "Towards exact algorithmic proofs of
   maximal mutually unbiased bases sets in arbitrary integer dimension", arXiv:2309.12399,
   https://arxiv.org/abs/2309.12399. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.FieldTheory.RealClosure.Sqrt
public import TauCeti.FieldTheory.RealClosure.Complexification
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutually Unbiased Bases over `ℂ` and Complexifications of Real Closed Fields

This module formalizes Section 2 (`\label{sec:MUB}`, equation `eq:mubs`), the symmetry reduction
of Section 4 and the Appendix, the Wootters–Fields upper bound `k ≤ d + 1`,
the maximum number of MUBs `maxMUB d`, and the concrete dimension-2 sharpness results
(`maxMUB 2 = 3`, including the nonexistence of 4 MUBs in dimension 2) from `arXiv:2309.12399`.

## Main definitions

- `Papers.arxiv_2309_12399.IsMutuallyUnbiasedBases`: eq. `(2)` (`eq:mubs`) for a family of `k`
  orthonormal bases of `EuclideanSpace ℂ (Fin d)`.
- `Papers.arxiv_2309_12399.ExistsMUB`: existence of `k` mutually unbiased bases in `ℂ^d`.
- `Papers.arxiv_2309_12399.hermInner`: Hermitian inner product `⟨v | w⟩ = ∑ r, v r * star (w r)`
  on `(QuadraticAlgebra R (-1) 0)^d` (`R[i]^d`).
- `Papers.arxiv_2309_12399.IsMUBFamilyOver`, `Papers.arxiv_2309_12399.ExistsMUBOver`:
  mutually unbiased bases over `R[i]` for any commutative ring (in particular any real closed field)
  `R`.
- `Papers.arxiv_2309_12399.maxMUB`, `Papers.arxiv_2309_12399.maxMUBOver`: maximum cardinality
  of a set of MUBs in dimension `d ≥ 2`.

## Main results

- `Papers.arxiv_2309_12399.existsMUBOver_real_iff`: exact equivalence between
  `ExistsMUBOver ℝ d k` and `ExistsMUB d k` for `0 < d`.
- `Papers.arxiv_2309_12399.le_succ_of_existsMUBOver` and
  `Papers.arxiv_2309_12399.le_succ_of_existsMUB`: Wootters–Fields bound `k ≤ d + 1` for `2 ≤ d`
  over any ordered field `R` and over `ℂ`.
- `Papers.arxiv_2309_12399.existsMUBOver_iff_symmetryReduced` and
  `Papers.arxiv_2309_12399.symmetryReduced_varCount_four_six`: fixing the first basis to the
  canonical basis and fixing every remaining vector's first coordinate to `1 / √d` leaves
  `2 * (k - 1) * d * (d - 1)` free real parameters (`180` for `k = 4, d = 6`, down from `288`).
- `Papers.arxiv_2309_12399.existsMUB_two_three`,
  `Papers.arxiv_2309_12399.not_existsMUB_two_four`, and
  `Papers.arxiv_2309_12399.maxMUB_two`: in dimension `2`, `3` MUBs exist and `4` do not.
-/

public section

namespace Papers.arxiv_2309_12399

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
open TauCeti.RealClosure

section ComplexMUB

/-- A family of `k` orthonormal bases of `ℂ^d` is mutually unbiased (`eq:mubs`, `main.tex:88-93`)
whenever `‖⟪B m i, B n j⟫_ℂ‖ ^ 2 = 1 / d` for `m ≠ n` and `δ_{ij}` for `m = n`. -/
@[expose] def IsMutuallyUnbiasedBases {d k : ℕ}
    (B : Fin k → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) : Prop :=
  ∀ m n : Fin k, ∀ i j : Fin d,
    ‖⟪B m i, B n j⟫_ℂ‖ ^ 2 = if m ≠ n then (1 : ℝ) / d else if i = j then 1 else 0

/-- Since each `B m` is already an orthonormal basis, mutual unbiasedness reduces to the
cross-basis overlap condition `‖⟪B m i, B n j⟫_ℂ‖ ^ 2 = 1 / d` for `m ≠ n`. -/
theorem isMutuallyUnbiasedBases_iff_pairwise {d k : ℕ}
    (B : Fin k → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
    IsMutuallyUnbiasedBases B ↔
      ∀ m n : Fin k, m ≠ n → ∀ i j : Fin d, ‖⟪B m i, B n j⟫_ℂ‖ ^ 2 = (1 : ℝ) / d := by
  constructor
  · intro h m n hmn i j
    simpa [hmn] using h m n i j
  · intro h m n i j
    by_cases hmn : m ≠ n
    · simpa [hmn] using h m n hmn i j
    · push Not at hmn
      subst hmn
      rw [ite_eq_right (not_not.mpr rfl), (orthonormal_iff_ite.mp (B m).orthonormal) i j]
      split_ifs <;> simp

/-- Existence of a set of `k` mutually unbiased bases in `ℂ^d`. -/
@[expose] def ExistsMUB (d k : ℕ) : Prop :=
  ∃ B : Fin k → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
    IsMutuallyUnbiasedBases B

/-- Any `d`-element family of orthonormal vectors in `ℂ^d` forms an orthonormal basis, so
`ExistsMUB` is equivalent to existence of `k` tuples of `d` vectors in `ℂ^d` satisfying
`eq:mubs`. -/
theorem existsMUB_iff_exists_vec {d k : ℕ} :
    ExistsMUB d k ↔
      ∃ ψ : Fin k → Fin d → EuclideanSpace ℂ (Fin d),
        (∀ m, Orthonormal ℂ (ψ m)) ∧
        (∀ m n, m ≠ n → ∀ i j, ‖⟪ψ m i, ψ n j⟫_ℂ‖ ^ 2 = (1 : ℝ) / d) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨fun m i => B m i, fun m => (B m).orthonormal, ?_⟩
    exact (isMutuallyUnbiasedBases_iff_pairwise B).mp hB
  · rintro ⟨ψ, horth, hmub⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨fun _ => EuclideanSpace.basisFun (Fin 0) ℂ, ?_⟩
      rw [isMutuallyUnbiasedBases_iff_pairwise]
      intro _ _ _ i
      exact Fin.elim0 i
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have hcard : Fintype.card (Fin d) = Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := by
        simp
      refine ⟨fun m => (basisOfOrthonormalOfCardEqFinrank (horth m) hcard).toOrthonormalBasis
        (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using horth m), ?_⟩
      rw [isMutuallyUnbiasedBases_iff_pairwise]
      intro m n hmn i j
      simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hmub m n hmn i j

/-- There always exist `0` MUBs in any dimension `d`. -/
theorem existsMUB_zero (d : ℕ) : ExistsMUB d 0 :=
  ⟨Fin.elim0, fun m => Fin.elim0 m⟩

/-- The canonical basis witnesses `ExistsMUB d 1` in every dimension `d`. -/
theorem existsMUB_one (d : ℕ) : ExistsMUB d 1 := by
  refine ⟨fun _ => EuclideanSpace.basisFun (Fin d) ℂ, ?_⟩
  rw [isMutuallyUnbiasedBases_iff_pairwise]
  intro m n hmn
  exact absurd (Subsingleton.elim m n) hmn

/-- Existence of MUBs is downward closed in the number of bases `k`. -/
theorem existsMUB_of_le {d k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : ExistsMUB d k₂) : ExistsMUB d k₁ := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun m => B (Fin.castLE hle m), ?_⟩
  intro m n i j
  have := hB (Fin.castLE hle m) (Fin.castLE hle n) i j
  simpa [(Fin.castLE_injective hle).ne_iff] using this

end ComplexMUB

section OverRCF

/-- Additive homomorphism extracting the real part of `QuadraticAlgebra R (-1) 0`. -/
private def qaReHom (R : Type*) [CommRing R] : QuadraticAlgebra R (-1) 0 →+ R where
  toFun := QuadraticAlgebra.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Additive homomorphism extracting the imaginary part of `QuadraticAlgebra R (-1) 0`. -/
private def qaImHom (R : Type*) [CommRing R] : QuadraticAlgebra R (-1) 0 →+ R where
  toFun := QuadraticAlgebra.im
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem qa_re_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → QuadraticAlgebra R (-1) 0) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (qaReHom R) f s

private theorem qa_im_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → QuadraticAlgebra R (-1) 0) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum (qaImHom R) f s

private theorem qa_re_smul {R : Type*} [CommRing R] (c : R) (z : QuadraticAlgebra R (-1) 0) :
    (c • z).re = c * z.re := rfl

private theorem qa_im_smul {R : Type*} [CommRing R] (c : R) (z : QuadraticAlgebra R (-1) 0) :
    (c • z).im = c * z.im := rfl

private theorem qa_re_algebraMap {R : Type*} [CommRing R] (c : R) :
    (algebraMap R (QuadraticAlgebra R (-1) 0) c).re = c := rfl

private theorem qa_im_algebraMap {R : Type*} [CommRing R] (c : R) :
    (algebraMap R (QuadraticAlgebra R (-1) 0) c).im = 0 := rfl

/-- Ring homomorphism `R[i] →+* S[i]` induced componentwise by `f : R →+* S`. -/
def mapComplexRCF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    QuadraticAlgebra R (-1) 0 →+* QuadraticAlgebra S (-1) 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one f
    · exact map_zero f
  map_mul' z w := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, map_add, map_mul, map_neg, map_one]
    · simp only [QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero]
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_add' z w := by
    apply QuadraticAlgebra.ext <;> simp

/-- Real part of `mapComplexRCF f z`. -/
@[simp] theorem re_mapComplexRCF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : QuadraticAlgebra R (-1) 0) : (mapComplexRCF f z).re = f z.re := by
  rfl

/-- Imaginary part of `mapComplexRCF f z`. -/
@[simp] theorem im_mapComplexRCF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : QuadraticAlgebra R (-1) 0) : (mapComplexRCF f z).im = f z.im := by
  rfl

/-- `mapComplexRCF` commutes with `QuadraticAlgebra.norm`. -/
theorem norm_mapComplexRCF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : QuadraticAlgebra R (-1) 0) : (mapComplexRCF f z).norm = f z.norm := by
  simp only [QuadraticAlgebra.norm_def, re_mapComplexRCF, im_mapComplexRCF, map_sub, map_add,
    map_mul, map_zero, map_neg, map_one]

/-- The Hermitian inner product `⟨v | w⟩ = ∑ r, v r * star (w r)` (`main.tex:172`) on
`(QuadraticAlgebra R (-1) 0)^d`, linear in the first argument and conjugate-linear in the
second. -/
@[expose] def hermInner {R : Type*} [CommRing R] {d : ℕ}
    (v w : Fin d → QuadraticAlgebra R (-1) 0) : QuadraticAlgebra R (-1) 0 :=
  ∑ r : Fin d, v r * star (w r)

/-- Real and imaginary part formula for `QuadraticAlgebra.norm` in `R[i]`. -/
theorem norm_eq_re_sq_add_im_sq {R : Type*} [CommRing R] (z : QuadraticAlgebra R (-1) 0) :
    z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- Real part of `z * star w` in `R[i]`. -/
theorem re_mul_star {R : Type*} [CommRing R] (z w : QuadraticAlgebra R (-1) 0) :
    (z * star w).re = z.re * w.re + z.im * w.im := by
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

/-- Imaginary part of `z * star w` in `R[i]`. -/
theorem im_mul_star {R : Type*} [CommRing R] (z w : QuadraticAlgebra R (-1) 0) :
    (z * star w).im = z.im * w.re - z.re * w.im := by
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

/-- Real part of `hermInner v w`. -/
theorem re_hermInner {R : Type*} [CommRing R] {d : ℕ}
    (v w : Fin d → QuadraticAlgebra R (-1) 0) :
    (hermInner v w).re = ∑ r : Fin d, ((v r).re * (w r).re + (v r).im * (w r).im) := by
  unfold hermInner
  rw [qa_re_sum]
  exact Finset.sum_congr rfl fun r _ => re_mul_star (v r) (w r)

/-- Imaginary part of `hermInner v w`. -/
theorem im_hermInner {R : Type*} [CommRing R] {d : ℕ}
    (v w : Fin d → QuadraticAlgebra R (-1) 0) :
    (hermInner v w).im = ∑ r : Fin d, ((v r).im * (w r).re - (v r).re * (w r).im) := by
  unfold hermInner
  rw [qa_im_sum]
  exact Finset.sum_congr rfl fun r _ => im_mul_star (v r) (w r)

/-- `hermInner v v` has real part `∑ r, ((v r).re ^ 2 + (v r).im ^ 2)`. -/
theorem hermInner_self_re {R : Type*} [CommRing R] {d : ℕ}
    (v : Fin d → QuadraticAlgebra R (-1) 0) :
    (hermInner v v).re = ∑ r : Fin d, ((v r).re ^ 2 + (v r).im ^ 2) := by
  rw [re_hermInner]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- `hermInner v v` has imaginary part `0`. -/
theorem hermInner_self_im {R : Type*} [CommRing R] {d : ℕ}
    (v : Fin d → QuadraticAlgebra R (-1) 0) :
    (hermInner v v).im = 0 := by
  rw [im_hermInner]
  exact Finset.sum_eq_zero fun r _ => by ring

/-- Conjugate symmetry of `hermInner`. -/
theorem hermInner_symm {R : Type*} [CommRing R] {d : ℕ}
    (v w : Fin d → QuadraticAlgebra R (-1) 0) :
    hermInner w v = star (hermInner v w) := by
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_star, zero_mul, add_zero, re_hermInner, re_hermInner]
    exact Finset.sum_congr rfl fun r _ => by ring
  · rw [QuadraticAlgebra.im_star, im_hermInner, im_hermInner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring

/-- Squared modulus of `hermInner` is symmetric. -/
theorem norm_hermInner_symm {R : Type*} [CommRing R] {d : ℕ}
    (v w : Fin d → QuadraticAlgebra R (-1) 0) :
    (hermInner w v).norm = (hermInner v w).norm := by
  rw [hermInner_symm, norm_eq_re_sq_add_im_sq, norm_eq_re_sq_add_im_sq,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero, neg_sq]

/-- Ring homomorphisms commute with `hermInner`. -/
theorem mapComplexRCF_hermInner {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (v w : Fin d → QuadraticAlgebra R (-1) 0) :
    mapComplexRCF f (hermInner v w) =
      hermInner (fun r => mapComplexRCF f (v r)) (fun r => mapComplexRCF f (w r)) := by
  apply QuadraticAlgebra.ext
  · simp only [re_mapComplexRCF, re_hermInner, map_sum, map_add, map_mul, im_mapComplexRCF]
  · simp only [im_mapComplexRCF, im_hermInner, map_sum, map_sub, map_mul, re_mapComplexRCF]

/-- A family of `k` collections of `d` vectors in `(R[i])^d` is mutually unbiased over `R` when
each collection is Hermitian-orthonormal and every cross-collection pair satisfies
`d * |⟨ψ m i | ψ n j⟩|^2 = 1` (denominator-cleared form of `eq:mubs`). -/
@[expose] def IsMUBFamilyOver (R : Type*) [CommRing R] {d k : ℕ}
    (ψ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0) : Prop :=
  (∀ m : Fin k, ∀ i j : Fin d, hermInner (ψ m i) (ψ m j) = if i = j then 1 else 0) ∧
  (∀ m n : Fin k, m ≠ n → ∀ i j : Fin d, (d : R) * (hermInner (ψ m i) (ψ n j)).norm = 1)

/-- Existence of `k` mutually unbiased bases in dimension `d` with real and imaginary parts in
`R`. -/
@[expose] def ExistsMUBOver (R : Type*) [CommRing R] (d k : ℕ) : Prop :=
  ∃ ψ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0, IsMUBFamilyOver R ψ

/-- Any ring homomorphism `f : R →+* S` transports an MUB family from `R[i]^d` to `S[i]^d`. -/
theorem IsMUBFamilyOver.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d k : ℕ}
    {ψ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0} (hψ : IsMUBFamilyOver R ψ) :
    IsMUBFamilyOver S (fun m i r => mapComplexRCF f (ψ m i r)) := by
  refine ⟨fun m i j => ?_, fun m n hmn i j => ?_⟩
  · rw [← mapComplexRCF_hermInner, hψ.1 m i j]
    split_ifs <;> simp
  · rw [← mapComplexRCF_hermInner, norm_mapComplexRCF, ← map_natCast f, ← map_mul,
      hψ.2 m n hmn i j, map_one]

/-- Transport of `ExistsMUBOver` along any ring homomorphism `f : R →+* S`. -/
theorem ExistsMUBOver.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d k : ℕ}
    (h : ExistsMUBOver R d k) : ExistsMUBOver S d k :=
  let ⟨_, hψ⟩ := h
  ⟨_, hψ.map f⟩

/-- Over any ordered ring `R`, `IsMUBFamilyOver R ψ` is equivalent to the pure squared-modulus
equations `|⟨ψ m i | ψ n j⟩|^2` matching `eq:mubs` (with `d` cleared on cross-basis pairs). -/
theorem isMUBFamilyOver_iff_norm_eq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d k : ℕ}
    (ψ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0) :
    IsMUBFamilyOver R ψ ↔
      (∀ m i, (hermInner (ψ m i) (ψ m i)).norm = 1) ∧
      (∀ m i j, i ≠ j → (hermInner (ψ m i) (ψ m j)).norm = 0) ∧
      (∀ m n, m ≠ n → ∀ i j, (d : R) * (hermInner (ψ m i) (ψ n j)).norm = 1) := by
  constructor
  · rintro ⟨horth, hmub⟩
    refine ⟨fun m i => ?_, fun m i j hij => ?_, hmub⟩
    · rw [horth m i i, ite_eq_left rfl, map_one]
    · rw [horth m i j, ite_eq_right hij, norm_eq_re_sq_add_im_sq]
      simp
  · rintro ⟨hnorm, hzero, hmub⟩
    refine ⟨fun m i j => ?_, hmub⟩
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have him := hermInner_self_im (ψ m i)
      have hre_nonneg : 0 ≤ (hermInner (ψ m i) (ψ m i)).re := by
        rw [hermInner_self_re]
        exact Finset.sum_nonneg fun r _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsq : (hermInner (ψ m i) (ψ m i)).re ^ 2 = 1 := by
        have h := hnorm m i
        rw [norm_eq_re_sq_add_im_sq, him] at h
        simpa using h
      have hre : (hermInner (ψ m i) (ψ m i)).re = 1 := by
        have h1 : ((hermInner (ψ m i) (ψ m i)).re - 1) *
            ((hermInner (ψ m i) (ψ m i)).re + 1) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp h1 with h | h
        · exact sub_eq_zero.mp h
        · linarith
      exact QuadraticAlgebra.ext hre him
    · rw [ite_eq_right hij]
      have h := hzero m i j hij
      rw [norm_eq_re_sq_add_im_sq] at h
      have hre : (hermInner (ψ m i) (ψ m j)).re = 0 := by
        have h0 : (hermInner (ψ m i) (ψ m j)).re ^ 2 = 0 := by
          nlinarith [sq_nonneg (hermInner (ψ m i) (ψ m j)).re,
            sq_nonneg (hermInner (ψ m i) (ψ m j)).im]
        exact sq_eq_zero_iff.mp h0
      have him : (hermInner (ψ m i) (ψ m j)).im = 0 := by
        have h0 : (hermInner (ψ m i) (ψ m j)).im ^ 2 = 0 := by
          nlinarith [sq_nonneg (hermInner (ψ m i) (ψ m j)).re,
            sq_nonneg (hermInner (ψ m i) (ψ m j)).im]
        exact sq_eq_zero_iff.mp h0
      exact QuadraticAlgebra.ext hre him

/-- Under `QuadraticAlgebra.equivComplex`, `hermInner` corresponds to the complex inner product
(conjugate-reversed to match Mathlib's `⟪w, v⟫_ℂ = ∑ r, conj (w r) * v r`). -/
theorem equivComplex_hermInner {d : ℕ} (v w : Fin d → QuadraticAlgebra ℝ (-1) 0) :
    QuadraticAlgebra.equivComplex (hermInner v w) =
      ⟪WithLp.toLp 2 (fun r => QuadraticAlgebra.equivComplex (w r)),
       WithLp.toLp 2 (fun r => QuadraticAlgebra.equivComplex (v r))⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Complex.ext
  · simp only [QuadraticAlgebra.re_equivComplex, re_hermInner, Complex.re_sum,
      Complex.mul_re, Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
      QuadraticAlgebra.im_equivComplex]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · simp only [QuadraticAlgebra.im_equivComplex, im_hermInner, Complex.im_sum,
      Complex.mul_im, Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
      QuadraticAlgebra.re_equivComplex]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- Over `ℝ`, `QuadraticAlgebra.norm z` equals `‖QuadraticAlgebra.equivComplex z‖ ^ 2`. -/
theorem norm_eq_norm_sq_equivComplex (z : QuadraticAlgebra ℝ (-1) 0) :
    z.norm = ‖QuadraticAlgebra.equivComplex z‖ ^ 2 := by
  rw [norm_eq_re_sq_add_im_sq, Complex.sq_norm, Complex.normSq_apply,
    QuadraticAlgebra.re_equivComplex, QuadraticAlgebra.im_equivComplex]
  ring

/-- Over `ℝ`, `ExistsMUBOver ℝ d k` is equivalent to `ExistsMUB d k` for every positive dimension
`d > 0`. -/
theorem existsMUBOver_real_iff {d k : ℕ} (hd : 0 < d) :
    ExistsMUBOver ℝ d k ↔ ExistsMUB d k := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [existsMUB_iff_exists_vec]
  constructor
  · rintro ⟨ψ, horth, hmub⟩
    refine ⟨fun m i => WithLp.toLp 2 (fun r => QuadraticAlgebra.equivComplex (ψ m i r)),
      fun m => ?_, fun m n hmn i j => ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      have h := congrArg QuadraticAlgebra.equivComplex (horth m j i)
      rw [equivComplex_hermInner] at h
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hji : j ≠ i := Ne.symm hij
        simpa [hij, hji] using h
    · have h := hmub n m hmn.symm j i
      rw [norm_eq_norm_sq_equivComplex, equivComplex_hermInner] at h
      exact eq_div_of_mul_eq hdR (by linarith)
  · rintro ⟨ψ, horth, hmub⟩
    let φ : Fin k → Fin d → Fin d → QuadraticAlgebra ℝ (-1) 0 :=
      fun m i r => QuadraticAlgebra.equivComplex.symm (ψ m i r)
    refine ⟨φ, fun m i j => ?_, fun m n hmn i j => ?_⟩
    · apply QuadraticAlgebra.equivComplex.injective
      rw [equivComplex_hermInner]
      have hvec : ∀ a b,
          WithLp.toLp 2 (fun r => QuadraticAlgebra.equivComplex (φ a b r)) = ψ a b := by
        intro a b
        ext r
        simp [φ]
      rw [hvec, hvec, (orthonormal_iff_ite.mp (horth m)) j i]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · have hvec : ∀ a b,
          WithLp.toLp 2 (fun r => QuadraticAlgebra.equivComplex (φ a b r)) = ψ a b := by
        intro a b
        ext r
        simp [φ]
      rw [norm_eq_norm_sq_equivComplex, equivComplex_hermInner, hvec, hvec,
        hmub n m hmn.symm j i]
      field_simp [hdR]

end OverRCF

section WoottersFieldsBound

/-- Real-coordinate encoding of `d × d` matrices over `R[i]`, sending upper-triangular entries
`(a ≤ b)` to their real parts and strictly lower-triangular entries `(b < a)` to their imaginary
parts. This linear map is injective on Hermitian matrices. -/
private def hermCoordMap (R : Type*) [CommRing R] (d : ℕ) :
    Matrix (Fin d) (Fin d) (QuadraticAlgebra R (-1) 0) →ₗ[R] (Fin d × Fin d → R) where
  toFun A p := if p.1 ≤ p.2 then (A p.1 p.2).re else (A p.1 p.2).im
  map_add' A B := by
    ext ⟨a, b⟩
    by_cases h : a ≤ b <;> simp [h]
  map_smul' c A := by
    ext ⟨a, b⟩
    by_cases h : a ≤ b <;> simp [h]

private theorem hermCoordMap_eq_zero_of_isHermitian {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {A : Matrix (Fin d) (Fin d) (QuadraticAlgebra R (-1) 0)}
    (hH : A.IsHermitian) (h0 : hermCoordMap R d A = 0) : A = 0 := by
  refine Matrix.ext fun a b => ?_
  have hcoord : ∀ x y : Fin d,
      (if x ≤ y then (A x y).re else (A x y).im) = 0 := fun x y => congrFun h0 (x, y)
  have hsym : ∀ x y : Fin d, star (A y x) = A x y := fun x y => by
    have := congrFun (congrFun hH x) y
    simpa [Matrix.conjTranspose_apply] using this
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hre : (A a b).re = 0 := by simpa [hab.le] using hcoord a b
    have him' : (A b a).im = 0 := by simpa [not_le.mpr hab] using hcoord b a
    have him : (A a b).im = 0 := by
      have := congrArg QuadraticAlgebra.im (hsym a b)
      rw [QuadraticAlgebra.im_star, him', neg_zero] at this
      exact this.symm
    exact QuadraticAlgebra.ext hre him
  · have hre : (A a a).re = 0 := by simpa using hcoord a a
    have him_eq : -(A a a).im = (A a a).im := by
      have := congrArg QuadraticAlgebra.im (hsym a a)
      rwa [QuadraticAlgebra.im_star] at this
    have him : (A a a).im = 0 := by linarith
    exact QuadraticAlgebra.ext hre him
  · have hre' : (A b a).re = 0 := by simpa [hba.le] using hcoord b a
    have him : (A a b).im = 0 := by simpa [not_le.mpr hba] using hcoord a b
    have hre : (A a b).re = 0 := by
      have := congrArg QuadraticAlgebra.re (hsym a b)
      rw [QuadraticAlgebra.re_star, zero_mul, add_zero, hre'] at this
      exact this.symm
    exact QuadraticAlgebra.ext hre him

/-- Rank-one projector `|v⟩⟨v|` associated to a vector `v : Fin d → R[i]`. -/
private def rankOneProj {R : Type*} [CommRing R] {d : ℕ}
    (v : Fin d → QuadraticAlgebra R (-1) 0) :
    Matrix (Fin d) (Fin d) (QuadraticAlgebra R (-1) 0) :=
  Matrix.of fun a b => v a * star (v b)

private theorem rankOneProj_isHermitian {R : Type*} [CommRing R] {d : ℕ}
    (v : Fin d → QuadraticAlgebra R (-1) 0) : (rankOneProj v).IsHermitian := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.conjTranspose_apply, rankOneProj, Matrix.of_apply, star_mul, star_star]

private theorem trace_rankOneProj {R : Type*} [CommRing R] {d : ℕ}
    (v : Fin d → QuadraticAlgebra R (-1) 0) :
    (rankOneProj v).trace = hermInner v v := rfl

private theorem trace_rankOneProj_mul {R : Type*} [CommRing R] {d : ℕ}
    (v w : Fin d → QuadraticAlgebra R (-1) 0) :
    (rankOneProj v * rankOneProj w).trace =
      algebraMap R (QuadraticAlgebra R (-1) 0) (hermInner v w).norm := by
  have hmul : (rankOneProj v * rankOneProj w).trace = hermInner v w * star (hermInner v w) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneProj, Matrix.of_apply,
      hermInner, star_sum, star_mul, star_star]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hmul]
  apply QuadraticAlgebra.ext
  · rw [re_mul_star, qa_re_algebraMap, norm_eq_re_sq_add_im_sq]
    ring
  · rw [im_mul_star, qa_im_algebraMap]
    ring

private theorem star_smul_qa {R : Type*} [CommRing R] (c : R) (z : QuadraticAlgebra R (-1) 0) :
    star (c • z) = c • star z := by
  apply QuadraticAlgebra.ext
  · simp [QuadraticAlgebra.re_star]
  · simp [QuadraticAlgebra.im_star]

/-- **Wootters–Fields Upper Bound over an arbitrary ordered field** (`main.tex:70,97`):
if `d ≥ 2` and there exist `k` mutually unbiased bases in `(R[i])^d`, then `k ≤ d + 1`. -/
theorem le_succ_of_existsMUBOver {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {d k : ℕ} (hd : 2 ≤ d) (h : ExistsMUBOver R d k) : k ≤ d + 1 := by
  obtain ⟨ψ, horth, hmub⟩ := h
  have hd0 : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let invD : R := (d : R)⁻¹
  let P : Fin k → Fin d → Matrix (Fin d) (Fin d) (QuadraticAlgebra R (-1) 0) :=
    fun m i => rankOneProj (ψ m i) - invD • (1 : Matrix (Fin d) (Fin d) _)
  have hP_herm : ∀ m i, (P m i).IsHermitian := by
    intro m i
    refine Matrix.ext fun a b => ?_
    have hH := congrFun (congrFun (rankOneProj_isHermitian (ψ m i)) a) b
    simp only [Matrix.conjTranspose_apply] at hH
    simp only [P, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, star_sub,
      star_smul_qa, hH]
    congr 1
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  have hP_trace : ∀ m i, (P m i).trace = 0 := by
    intro m i
    have h1 : (1 : Matrix (Fin d) (Fin d) (QuadraticAlgebra R (-1) 0)).trace =
        algebraMap R (QuadraticAlgebra R (-1) 0) (d : R) := by
      simp [Matrix.trace]
    have htr : (P m i).trace =
        (rankOneProj (ψ m i)).trace - invD • (1 : Matrix (Fin d) (Fin d) _).trace := by
      simp [P]
    rw [htr, trace_rankOneProj, horth m i i, ite_eq_left rfl, h1]
    apply QuadraticAlgebra.ext
    · change (1 : R) - invD * (d : R) = 0
      simp [invD, inv_mul_cancel₀ hd0]
    · change (0 : R) - invD * 0 = 0
      ring
  have hP_mul_trace : ∀ m n i j,
      (P m i * P n j).trace =
        algebraMap R (QuadraticAlgebra R (-1) 0)
          ((hermInner (ψ m i) (ψ n j)).norm - invD) := by
    intro m n i j
    have hmul : P m i * P n j =
        rankOneProj (ψ m i) * rankOneProj (ψ n j) -
        invD • rankOneProj (ψ m i) - invD • rankOneProj (ψ n j) +
        (invD * invD) • (1 : Matrix (Fin d) (Fin d) _) := by
      dsimp only [P]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, smul_smul]
      abel
    have h1 : (1 : Matrix (Fin d) (Fin d) (QuadraticAlgebra R (-1) 0)).trace =
        algebraMap R (QuadraticAlgebra R (-1) 0) (d : R) := by
      simp [Matrix.trace]
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_rankOneProj_mul, trace_rankOneProj, trace_rankOneProj,
      horth m i i, horth n j j, ite_eq_left rfl, ite_eq_left rfl, h1]
    apply QuadraticAlgebra.ext
    · change (hermInner (ψ m i) (ψ n j)).norm - invD * 1 - invD * 1 + invD * invD * (d : R) =
        (hermInner (ψ m i) (ψ n j)).norm - invD
      have hcancel : invD * invD * (d : R) = invD := by
        simp [invD, mul_assoc, inv_mul_cancel₀ hd0]
      linarith
    · change (0 : R) - invD * 0 - invD * 0 + invD * invD * 0 = 0
      ring
  -- Assemble the `1 + k * (d - 1)` Hermitian matrices: `I_d` and `P m i` for `i < d - 1`.
  let ι := Unit ⊕ (Fin k × Fin (d - 1))
  let emb : Fin (d - 1) → Fin d := fun i => ⟨i.1, by omega⟩
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  have hemb_ne_last : ∀ i : Fin (d - 1), emb i ≠ lastIdx := by
    intro i h
    have := congrArg Fin.val h
    dsimp [emb, lastIdx] at this
    omega
  let mats : ι → Matrix (Fin d) (Fin d) (QuadraticAlgebra R (-1) 0) :=
    Sum.elim (fun _ => (1 : Matrix (Fin d) (Fin d) _)) (fun p => P p.1 (emb p.2))
  let vecs : ι → (Fin d × Fin d → R) := fun idx => hermCoordMap R d (mats idx)
  have hli : LinearIndependent R vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_herm : (∑ idx : ι, c idx • mats idx).IsHermitian := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, star_sum,
        star_smul_qa]
      refine Finset.sum_congr rfl fun idx _ => ?_
      cases idx with
      | inl _ =>
        simp only [mats, Sum.elim_inl]
        congr 1
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Ne.symm hab]
      | inr p =>
        simp only [mats, Sum.elim_inr]
        have hH := congrFun (congrFun (hP_herm p.1 (emb p.2)) a) b
        simpa [Matrix.conjTranspose_apply] using congrArg (c (Sum.inr p) • ·) hH
    have hmat_zero : ∑ idx : ι, c idx • mats idx = 0 := by
      apply hermCoordMap_eq_zero_of_isHermitian hsum_herm
      rw [map_sum]
      simpa only [map_smul, vecs] using hc
    -- Step 1: Taking trace forces `c (Sum.inl ()) = 0`.
    have hc0 : c (Sum.inl ()) = 0 := by
      have htr := congrArg Matrix.trace hmat_zero
      rw [Matrix.trace_zero, Matrix.trace_sum, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton] at htr
      have htr_right : ∑ p : Fin k × Fin (d - 1), (c (Sum.inr p) • mats (Sum.inr p)).trace = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [mats, hP_trace]
      rw [htr_right, add_zero] at htr
      have hre := congrArg QuadraticAlgebra.re htr
      simp only [mats, Sum.elim_inl, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        qa_re_smul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero] at hre
      exact (mul_eq_zero.mp hre).resolve_right hd0
    -- Step 2: For each basis `m₀`, multiplying by `P m₀ lastIdx` forces `∑ i, c (m₀, i) = 0`.
    have hsum_m : ∀ m₀ : Fin k, ∑ i : Fin (d - 1), c (Sum.inr (m₀, i)) = 0 := by
      intro m₀
      have htr := congrArg (fun M => (M * P m₀ lastIdx).trace) hmat_zero
      rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.trace_sum,
        Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hc0, zero_smul,
        Matrix.zero_mul, Matrix.trace_zero, zero_add, Fintype.sum_prod_type] at htr
      have hre := congrArg QuadraticAlgebra.re htr
      simp only [qa_re_sum, Matrix.smul_mul, Matrix.trace_smul, qa_re_smul,
        QuadraticAlgebra.re_zero, mats, Sum.elim_inr, hP_mul_trace, qa_re_algebraMap] at hre
      have hterm : ∀ m : Fin k, ∀ i : Fin (d - 1),
          (hermInner (ψ m (emb i)) (ψ m₀ lastIdx)).norm - invD =
            if m = m₀ then -invD else 0 := by
        intro m i
        by_cases hm : m = m₀
        · subst hm
          rw [ite_eq_left rfl, horth m (emb i) lastIdx, ite_eq_right (hemb_ne_last i),
            norm_eq_re_sq_add_im_sq]
          simp
        · rw [ite_eq_right hm]
          have h1 := hmub m m₀ hm (emb i) lastIdx
          have hnorm : (hermInner (ψ m (emb i)) (ψ m₀ lastIdx)).norm = invD := by
            have := congrArg (invD * ·) h1
            simp only [invD, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul, mul_one] at this
            exact this
          linarith
      simp_rw [hterm] at hre
      have hcollapse :
          ∑ m : Fin k, ∑ i : Fin (d - 1), c (Sum.inr (m, i)) * (if m = m₀ then -invD else 0) =
            (∑ i : Fin (d - 1), c (Sum.inr (m₀, i))) * (-invD) := by
        rw [Finset.sum_eq_single m₀]
        · simp [Finset.sum_mul]
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      rw [hcollapse] at hre
      have hneg_inv : -invD ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hd0)
      exact (mul_eq_zero.mp hre).resolve_right hneg_inv
    -- Step 3: Multiplying by `P m₀ (emb j₀)` forces `c (m₀, j₀) = 0`.
    intro idx
    cases idx with
    | inl u => cases u; exact hc0
    | inr p =>
      rcases p with ⟨m₀, j₀⟩
      have htr := congrArg (fun M => (M * P m₀ (emb j₀)).trace) hmat_zero
      rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.trace_sum,
        Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hc0, zero_smul,
        Matrix.zero_mul, Matrix.trace_zero, zero_add, Fintype.sum_prod_type] at htr
      have hre := congrArg QuadraticAlgebra.re htr
      simp only [qa_re_sum, Matrix.smul_mul, Matrix.trace_smul, qa_re_smul,
        QuadraticAlgebra.re_zero, mats, Sum.elim_inr, hP_mul_trace, qa_re_algebraMap] at hre
      have hterm : ∀ m : Fin k, ∀ i : Fin (d - 1),
          (hermInner (ψ m (emb i)) (ψ m₀ (emb j₀))).norm - invD =
            if m = m₀ then (if i = j₀ then 1 else 0) - invD else 0 := by
        intro m i
        by_cases hm : m = m₀
        · subst hm
          rw [ite_eq_left rfl, horth m (emb i) (emb j₀)]
          by_cases hij : i = j₀
          · subst hij; simp
          · have hne : emb i ≠ emb j₀ := fun heq =>
              hij (Fin.ext (by simpa [emb] using congrArg Fin.val heq))
            simp [hij, hne]
        · rw [ite_eq_right hm]
          have h1 := hmub m m₀ hm (emb i) (emb j₀)
          have hnorm : (hermInner (ψ m (emb i)) (ψ m₀ (emb j₀))).norm = invD := by
            have := congrArg (invD * ·) h1
            simp only [invD, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul, mul_one] at this
            exact this
          linarith
      simp_rw [hterm] at hre
      have hcollapse :
          ∑ m : Fin k, ∑ i : Fin (d - 1),
              c (Sum.inr (m, i)) * (if m = m₀ then (if i = j₀ then 1 else 0) - invD else 0) =
            c (Sum.inr (m₀, j₀)) - (∑ i : Fin (d - 1), c (Sum.inr (m₀, i))) * invD := by
        rw [Finset.sum_eq_single m₀]
        · simp only [↓reduceIte, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      rw [hcollapse, hsum_m m₀, zero_mul, sub_zero] at hre
      exact hre
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_pi] at hcard
  simp only [ι, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin] at hcard
  have hmul : k * (d - 1) ≤ (d + 1) * (d - 1) := by
    have hsq : (d + 1) * (d - 1) + 1 = d * d := by
      zify [show 1 ≤ d by omega]
      ring
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- **Wootters–Fields Upper Bound over `ℂ`** (`main.tex:70,97`):
in any dimension `d ≥ 2`, there are at most `d + 1` mutually unbiased bases in `ℂ^d`. -/
theorem le_succ_of_existsMUB {d k : ℕ} (hd : 2 ≤ d) (h : ExistsMUB d k) : k ≤ d + 1 :=
  le_succ_of_existsMUBOver (R := ℝ) hd ((existsMUBOver_real_iff (by omega)).mpr h)

end WoottersFieldsBound

section MaxMUB

/-- The maximum number of mutually unbiased bases in `ℂ^d`. Well-defined as an achieved maximum
for all `d ≥ 2` by the Wootters–Fields upper bound `le_succ_of_existsMUB`. -/
@[expose] noncomputable def maxMUB (d : ℕ) : ℕ :=
  sSup {k : ℕ | ExistsMUB d k}

/-- The maximum number of mutually unbiased bases in `(R[i])^d`. -/
@[expose] noncomputable def maxMUBOver (R : Type*) [CommRing R] (d : ℕ) : ℕ :=
  sSup {k : ℕ | ExistsMUBOver R d k}

/-- In any dimension `d ≥ 2`, the set `{k | ExistsMUB d k}` is bounded above by `d + 1`. -/
theorem bddAbove_existsMUB {d : ℕ} (hd : 2 ≤ d) : BddAbove {k : ℕ | ExistsMUB d k} :=
  ⟨d + 1, fun _ hk => le_succ_of_existsMUB hd hk⟩

/-- Over any ordered field `R` and dimension `d ≥ 2`, `{k | ExistsMUBOver R d k}` is bounded above
by `d + 1`. -/
theorem bddAbove_existsMUBOver {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : ℕ} (hd : 2 ≤ d) : BddAbove {k : ℕ | ExistsMUBOver R d k} :=
  ⟨d + 1, fun _ hk => le_succ_of_existsMUBOver hd hk⟩

/-- For `d ≥ 2`, the maximum `maxMUB d` is achieved: there exist `maxMUB d` MUBs in `ℂ^d`. -/
theorem existsMUB_maxMUB {d : ℕ} (hd : 2 ≤ d) : ExistsMUB d (maxMUB d) :=
  Nat.sSup_mem ⟨1, existsMUB_one d⟩ (bddAbove_existsMUB hd)

/-- For `d ≥ 2`, every `k` with `ExistsMUB d k` satisfies `k ≤ maxMUB d`. -/
theorem le_maxMUB {d k : ℕ} (hd : 2 ≤ d) (h : ExistsMUB d k) : k ≤ maxMUB d :=
  le_csSup (bddAbove_existsMUB hd) h

/-- For `d ≥ 2`, `maxMUB d ≤ d + 1`. -/
theorem maxMUB_le_succ {d : ℕ} (hd : 2 ≤ d) : maxMUB d ≤ d + 1 :=
  le_succ_of_existsMUB hd (existsMUB_maxMUB hd)

/-- Over any commutative ring `R`, `ExistsMUBOver R d 1` holds via the canonical basis. -/
theorem existsMUBOver_one (R : Type*) [CommRing R] (d : ℕ) : ExistsMUBOver R d 1 := by
  refine ⟨fun _ i r => if i = r then 1 else 0, fun _ i j => ?_, fun m n hmn =>
    absurd (Subsingleton.elim m n) hmn⟩
  unfold hermInner
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro r _ hri; simp [Ne.symm hri]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Over any ordered field `R` and `d ≥ 2`, `maxMUBOver R d` is achieved. -/
theorem existsMUBOver_maxMUBOver {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : ℕ} (hd : 2 ≤ d) : ExistsMUBOver R d (maxMUBOver R d) :=
  Nat.sSup_mem ⟨1, existsMUBOver_one R d⟩ (bddAbove_existsMUBOver hd)

/-- Over any ordered field `R` and `d ≥ 2`, every `k` with `ExistsMUBOver R d k` satisfies
`k ≤ maxMUBOver R d`. -/
theorem le_maxMUBOver {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {d k : ℕ} (hd : 2 ≤ d) (h : ExistsMUBOver R d k) : k ≤ maxMUBOver R d :=
  le_csSup (bddAbove_existsMUBOver hd) h

/-- Over `ℝ`, `maxMUBOver ℝ d = maxMUB d` for every `d ≥ 2`. -/
theorem maxMUBOver_real_eq {d : ℕ} (hd : 2 ≤ d) : maxMUBOver ℝ d = maxMUB d := by
  unfold maxMUBOver maxMUB
  congr 1
  ext k
  exact existsMUBOver_real_iff (by omega)

end MaxMUB

section SymmetryReduction

/-- A symmetry-reduced MUB family (`main.tex:181,283,305`) over an ordered real closed field `R`:
the first basis (`m = 0`) is the canonical basis, and every vector in the remaining bases
(`m ≠ 0`) has first coordinate equal to `(1 / √d, 0)` (purely real and positive). -/
@[expose] def IsSymmetryReducedMUB {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (ψ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0) : Prop :=
  IsMUBFamilyOver R ψ ∧
  (∀ i r : Fin d, ψ ⟨0, hk⟩ i r = if i = r then 1 else 0) ∧
  (∀ m : Fin k, m ≠ ⟨0, hk⟩ → ∀ i : Fin d,
    ψ m i ⟨0, hd⟩ = ⟨(nonnegSqrt (Nat.cast_nonneg (α := R) d))⁻¹, 0⟩)

/-- **Symmetry Reduction** (`main.tex:181,283,305`): over any ordered real closed field `R`, for
`d ≥ 1` and `k ≥ 1`, `k` MUBs exist iff a symmetry-reduced MUB family exists (fixing basis `0` to
the canonical basis and every vector's 0-th coordinate in bases `m ≥ 1` to `1 / √d`), leaving
`2 * (k - 1) * d * (d - 1)` free real parameters (`180` for `k = 4, d = 6`). -/
theorem existsMUBOver_iff_symmetryReduced {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    ExistsMUBOver R d k ↔
      ∃ ψ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0,
        IsSymmetryReducedMUB hd hk ψ := by
  constructor
  · rintro ⟨ψ, horth, hmub⟩
    -- Step 1: Change basis by the unitary matrix `U*` sending `ψ 0 i` to the `i`-th basis vector.
    let φ₁ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0 :=
      fun m i r => hermInner (ψ m i) (ψ ⟨0, hk⟩ r)
    let U : Matrix (Fin d) (Fin d) (QuadraticAlgebra R (-1) 0) :=
      Matrix.of fun r c => ψ ⟨0, hk⟩ c r
    have hUU : Uᴴ * U = 1 := by
      ext i j
      · have h := congrArg QuadraticAlgebra.re (horth ⟨0, hk⟩ j i)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
          Matrix.one_apply]
        have hsym : ∑ r : Fin d, star (ψ ⟨0, hk⟩ i r) * ψ ⟨0, hk⟩ j r =
            hermInner (ψ ⟨0, hk⟩ j) (ψ ⟨0, hk⟩ i) := by
          unfold hermInner
          exact Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [hsym, horth ⟨0, hk⟩ j i]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
          Matrix.one_apply]
        have hsym : ∑ r : Fin d, star (ψ ⟨0, hk⟩ i r) * ψ ⟨0, hk⟩ j r =
            hermInner (ψ ⟨0, hk⟩ j) (ψ ⟨0, hk⟩ i) := by
          unfold hermInner
          exact Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [hsym, horth ⟨0, hk⟩ j i]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
    have hUU' : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUU
    have hφ₁_inner : ∀ m n i j, hermInner (φ₁ m i) (φ₁ n j) = hermInner (ψ m i) (ψ n j) := by
      intro m n i j
      have h1 : hermInner (φ₁ m i) (φ₁ n j) =
          ∑ a : Fin d, ∑ b : Fin d, ψ m i a * star (ψ n j b) * (U * Uᴴ) b a := by
        simp only [hermInner, φ₁, star_sum, star_mul, star_star, Matrix.mul_apply,
          Matrix.conjTranspose_apply, U, Matrix.of_apply]
        calc
          ∑ r : Fin d, (∑ a : Fin d, ψ m i a * star (ψ ⟨0, hk⟩ r a)) *
              ∑ b : Fin d, ψ ⟨0, hk⟩ r b * star (ψ n j b)
            = ∑ r : Fin d, ∑ a : Fin d, ∑ b : Fin d,
                ψ m i a * star (ψ n j b) * (ψ ⟨0, hk⟩ r b * star (ψ ⟨0, hk⟩ r a)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              refine Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ a : Fin d, ∑ r : Fin d, ∑ b : Fin d,
                ψ m i a * star (ψ n j b) * (ψ ⟨0, hk⟩ r b * star (ψ ⟨0, hk⟩ r a)) :=
              Finset.sum_comm
          _ = ∑ a : Fin d, ∑ b : Fin d, ∑ r : Fin d,
                ψ m i a * star (ψ n j b) * (ψ ⟨0, hk⟩ r b * star (ψ ⟨0, hk⟩ r a)) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : Fin d, ∑ b : Fin d,
                ψ m i a * star (ψ n j b) *
                  ∑ r : Fin d, ψ ⟨0, hk⟩ r b * star (ψ ⟨0, hk⟩ r a) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
      rw [h1, hUU']
      unfold hermInner
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    -- Step 2: Phase-rotate every vector `φ₁ m i` for `m ≠ 0` by `√d * star (φ₁ m i 0)` so its
    -- 0-th coordinate becomes `(1 / √d, 0)`.
    let s : R := nonnegSqrt (Nat.cast_nonneg (α := R) d)
    have hs_sq : s ^ 2 = (d : R) := sq_nonnegSqrt _
    have hs_pos : 0 < s := by
      have h0 : 0 ≤ s := nonnegSqrt_nonneg _
      have hne : s ≠ 0 := by
        intro h
        have : (d : R) = 0 := by rw [← hs_sq, h, zero_pow two_ne_zero]
        exact Nat.cast_ne_zero.mpr hd.ne' this
      exact lt_of_le_of_ne h0 hne.symm
    let phase : Fin k → Fin d → QuadraticAlgebra R (-1) 0 := fun m i =>
      if m = ⟨0, hk⟩ then 1 else algebraMap R _ s * star (φ₁ m i ⟨0, hd⟩)
    have hphase_norm : ∀ m i, (phase m i).norm = 1 := by
      intro m i
      by_cases hm : m = ⟨0, hk⟩
      · simp [phase, hm]
      · simp only [phase, hm, ↓reduceIte, map_mul, QuadraticAlgebra.norm_algebraMap, hs_sq]
        have hst : (star (φ₁ m i ⟨0, hd⟩)).norm = (φ₁ m i ⟨0, hd⟩).norm := by
          rw [norm_eq_re_sq_add_im_sq, norm_eq_re_sq_add_im_sq,
            QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero, neg_sq]
        rw [hst]
        exact hmub m ⟨0, hk⟩ hm i ⟨0, hd⟩
    let φ₂ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0 :=
      fun m i r => phase m i * φ₁ m i r
    refine ⟨φ₂, ⟨fun m i j => ?_, fun m n hmn i j => ?_⟩, fun i r => ?_, fun m hm i => ?_⟩
    · have hinner : hermInner (φ₂ m i) (φ₂ m j) =
          phase m i * star (phase m j) * hermInner (φ₁ m i) (φ₁ m j) := by
        unfold hermInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [φ₂, star_mul]
        ring
      rw [hinner, hφ₁_inner, horth m i j]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, mul_one]
        apply QuadraticAlgebra.ext
        · rw [re_mul_star, QuadraticAlgebra.re_one]
          have h := hphase_norm m i
          rw [norm_eq_re_sq_add_im_sq] at h
          linarith
        · rw [im_mul_star, QuadraticAlgebra.im_one]
          ring
      · rw [ite_eq_right hij, mul_zero]
    · have hinner : hermInner (φ₂ m i) (φ₂ n j) =
          phase m i * star (phase n j) * hermInner (φ₁ m i) (φ₁ n j) := by
        unfold hermInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [φ₂, star_mul]
        ring
      rw [hinner, hφ₁_inner, map_mul, map_mul]
      have hst : (star (phase n j)).norm = (phase n j).norm := by
        rw [norm_eq_re_sq_add_im_sq, norm_eq_re_sq_add_im_sq,
          QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero, neg_sq]
      rw [hst, hphase_norm m i, hphase_norm n j, one_mul, one_mul]
      exact hmub m n hmn i j
    · simp only [φ₂, phase, ↓reduceIte, one_mul, φ₁]
      exact horth ⟨0, hk⟩ i r
    · simp only [φ₂, phase, hm, ↓reduceIte]
      have hnorm : (φ₁ m i ⟨0, hd⟩).norm = (d : R)⁻¹ := by
        have h1 := hmub m ⟨0, hk⟩ hm i ⟨0, hd⟩
        have hd0 : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have := congrArg ((d : R)⁻¹ * ·) h1
        simp only [← mul_assoc, inv_mul_cancel₀ hd0, one_mul, mul_one] at this
        exact this
      have hprod : star (φ₁ m i ⟨0, hd⟩) * φ₁ m i ⟨0, hd⟩ =
          algebraMap R _ (φ₁ m i ⟨0, hd⟩).norm := by
        apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
            qa_re_algebraMap, norm_eq_re_sq_add_im_sq]
          ring
        · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
            qa_im_algebraMap]
          ring
      rw [mul_assoc, hprod, hnorm, ← map_mul]
      have hs_eq : s * (d : R)⁻¹ = s⁻¹ := by
        rw [← hs_sq, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      rw [hs_eq]
      rfl
  · rintro ⟨ψ, hψ, -, -⟩
    exact ⟨ψ, hψ⟩

/-- Free real-variable count after symmetry reduction (`main.tex:181`): for `k = 4, d = 6`,
`2 * (k - 1) * d * (d - 1) = 180`, compared to `2 * k * d ^ 2 = 288` unreduced. -/
theorem symmetryReduced_varCount_four_six :
    2 * (4 - 1) * 6 * (6 - 1) = 180 ∧ 2 * 4 * 6 ^ 2 = 288 := by
  omega

end SymmetryReduction

section DimensionTwo

/-- **Nonexistence of 4 MUBs in dimension 2** (`main.tex:226,274`): direct consequence of the
Wootters–Fields bound `4 ≤ 2 + 1`. -/
theorem not_existsMUB_two_four : ¬ ExistsMUB 2 4 := fun h => by
  have := le_succ_of_existsMUB (by decide : 2 ≤ 2) h
  omega

/-- Concrete construction of 3 mutually unbiased bases in `ℂ^2` (computational, Pauli-`X`, and
Pauli-`Y` eigenbases), witnessing both sharpness of `maxMUB 2 = 3` and non-vacuity of
`IsMutuallyUnbiasedBases` on a non-degenerate intended-domain object. -/
theorem existsMUB_two_three : ExistsMUB 2 3 := by
  rw [← existsMUBOver_real_iff (by decide : 0 < 2)]
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s * s = (2 : ℝ)⁻¹ := by
    rw [← sq]
    simp [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let v : Fin 3 → Fin 2 → Fin 2 → QuadraticAlgebra ℝ (-1) 0 := fun m i r =>
    match m, i, r with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨1, 0⟩
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨1, 0⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨s, 0⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨s, 0⟩
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨s, 0⟩
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨-s, 0⟩
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨s, 0⟩
    | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨0, s⟩
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨s, 0⟩
    | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨0, -s⟩
  have hinner_eval : ∀ (a b : Fin 2 → QuadraticAlgebra ℝ (-1) 0),
      (hermInner a b).re = (a 0).re * (b 0).re + (a 0).im * (b 0).im +
        ((a 1).re * (b 1).re + (a 1).im * (b 1).im) ∧
      (hermInner a b).im = (a 0).im * (b 0).re - (a 0).re * (b 0).im +
        ((a 1).im * (b 1).re - (a 1).re * (b 1).im) := fun a b =>
    ⟨by rw [re_hermInner, Fin.sum_univ_two], by rw [im_hermInner, Fin.sum_univ_two]⟩
  have h10 : ∀ a b : Fin 2 → QuadraticAlgebra ℝ (-1) 0,
      ((a 0).re * (b 0).re + (a 0).im * (b 0).im +
        ((a 1).re * (b 1).re + (a 1).im * (b 1).im) = 1) →
      ((a 0).im * (b 0).re - (a 0).re * (b 0).im +
        ((a 1).im * (b 1).re - (a 1).re * (b 1).im) = 0) →
      hermInner a b = 1 := fun a b hre him => by
    apply QuadraticAlgebra.ext
    · rw [(hinner_eval a b).1, hre]; rfl
    · rw [(hinner_eval a b).2, him]; rfl
  have h00 : ∀ a b : Fin 2 → QuadraticAlgebra ℝ (-1) 0,
      ((a 0).re * (b 0).re + (a 0).im * (b 0).im +
        ((a 1).re * (b 1).re + (a 1).im * (b 1).im) = 0) →
      ((a 0).im * (b 0).re - (a 0).re * (b 0).im +
        ((a 1).im * (b 1).re - (a 1).re * (b 1).im) = 0) →
      hermInner a b = 0 := fun a b hre him => by
    apply QuadraticAlgebra.ext
    · rw [(hinner_eval a b).1, hre]; rfl
    · rw [(hinner_eval a b).2, him]; rfl
  have hhalf : ∀ a b : Fin 2 → QuadraticAlgebra ℝ (-1) 0,
      2 * (((a 0).re * (b 0).re + (a 0).im * (b 0).im +
              ((a 1).re * (b 1).re + (a 1).im * (b 1).im)) ^ 2 +
           ((a 0).im * (b 0).re - (a 0).re * (b 0).im +
              ((a 1).im * (b 1).re - (a 1).re * (b 1).im)) ^ 2) = 1 →
      (2 : ℝ) * (hermInner a b).norm = 1 := fun a b h => by
    rw [norm_eq_re_sq_add_im_sq, (hinner_eval a b).1, (hinner_eval a b).2]; exact h
  refine ⟨v, fun m i j => ?_, fun m n hmn i j => ?_⟩
  · fin_cases m <;> fin_cases i <;> fin_cases j
    all_goals
      first
      | (rw [ite_eq_left rfl]; exact h10 _ _
          (by dsimp only [v]; nlinarith [hs2]) (by dsimp only [v]; nlinarith [hs2]))
      | (rw [ite_eq_right (by decide)]; exact h00 _ _
          (by dsimp only [v]; nlinarith [hs2]) (by dsimp only [v]; nlinarith [hs2]))
  · fin_cases m <;> fin_cases n
    · exact absurd rfl hmn
    · fin_cases i <;> fin_cases j <;> exact hhalf _ _ (by dsimp only [v]; nlinarith [hs2])
    · fin_cases i <;> fin_cases j <;> exact hhalf _ _ (by dsimp only [v]; nlinarith [hs2])
    · fin_cases i <;> fin_cases j <;> exact hhalf _ _ (by dsimp only [v]; nlinarith [hs2])
    · exact absurd rfl hmn
    · fin_cases i <;> fin_cases j <;> exact hhalf _ _ (by dsimp only [v]; nlinarith [hs2])
    · fin_cases i <;> fin_cases j <;> exact hhalf _ _ (by dsimp only [v]; nlinarith [hs2])
    · fin_cases i <;> fin_cases j <;> exact hhalf _ _ (by dsimp only [v]; nlinarith [hs2])
    · exact absurd rfl hmn

/-- The maximum number of mutually unbiased bases in dimension `2` is `3`. -/
theorem maxMUB_two : maxMUB 2 = 3 :=
  le_antisymm (maxMUB_le_succ (by decide : 2 ≤ 2))
    (le_maxMUB (by decide : 2 ≤ 2) existsMUB_two_three)

end DimensionTwo

end Papers.arxiv_2309_12399
